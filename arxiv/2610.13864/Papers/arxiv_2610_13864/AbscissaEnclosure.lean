module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.SumSystemAbscissa

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Six-Digit Euler–Maclaurin Enclosure of the Two-Part Sum-System Abscissa

This module establishes the six-digit numerical enclosure $1.728647 < r_2 < 1.728648$ for the
unique real root $r_2 > 1$ of $\zeta(r_2) = 2$ in Theorem 5.3 (`\label{thm:DN}`) of Martin N.
Huxley, Matthew C. Lettington, and Karl Michael Schmidt, *On Divisor Function Polynomials and
Dirichlet Series* (`arXiv:2610.13864v1`), under standard Lean axioms.

## Main declarations

* `sumSystemAbscissa_two_gt`: lower bound $1.728647 < r_2$.
* `sumSystemAbscissa_two_lt`: upper bound $r_2 < 1.728648$.
* `sumSystemAbscissa_two_lt_paper_approx`, `abs_sumSystemAbscissa_two_sub_lt`: comparison
  $r_2 < 1.728649$ and error bound $|r_2 - 1.728649| < 3 \times 10^{-6}$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 5
  (`\label{sec:DN}`), Theorem 5.3 (`\label{thm:DN}`, line 856): `sumSystemAbscissa_two_gt`,
  `sumSystemAbscissa_two_lt`, `sumSystemAbscissa_two_lt_paper_approx`,
  `abs_sumSystemAbscissa_two_sub_lt`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Filter Nat
open scoped Topology

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ L ∈ Finset.Icc 1 N, f L = ∑ k ∈ Finset.range N, f (k + 1) :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun L hL ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hL; omega))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun L hL ↦ by have := (Finset.mem_Icc.mp hL).1; omega)
    (fun _ _ ↦ rfl)
    (fun L hL ↦ congrArg f (Nat.sub_add_cancel (Finset.mem_Icc.mp hL).1).symm)

/-! ### Six-digit enclosure $1.728647 < r_2 < 1.728648$ -/

section EnclosureTwo

private noncomputable def emTail (n : ℝ) (s : ℝ) : ℝ :=
  n ^ (1 - s) / (s - 1) + 1 / 2 * n ^ (-s) + s / 12 * n ^ (-s - 1)

private lemma emTail_step_bounds {s : ℝ} (hs : 1 < s) {n : ℝ} (hn : 1 ≤ n) :
    emTail n s - emTail (n + 1) s -
        s * (s + 1) * (s + 2) / 384 * (n ^ (-s - 3) - (n + 1) ^ (-s - 3)) ≤ n ^ (-s) ∧
      n ^ (-s) ≤ emTail n s - emTail (n + 1) s := by
  let H : ℝ → ℝ := fun u ↦
    (n + u) ^ (1 - s) / (s - 1) +
      (u - 1 / 2) * (n + u) ^ (-s) +
      (1 - 6 * u + 6 * u ^ 2) / 12 * (s * (n + u) ^ (-s - 1)) +
      (u - 3 * u ^ 2 + 2 * u ^ 3) / 12 * (s * (s + 1) * (n + u) ^ (-s - 2)) +
      (u ^ 2 * (1 - u) ^ 2 / 24) * (s * (s + 1) * (s + 2) * (n + u) ^ (-s - 3))
  let c₄ : ℝ := s * (s + 1) * (s + 2) * (s + 3)
  have hderivH : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt H (-(u ^ 2 * (1 - u) ^ 2 / 24) * (c₄ * (n + u) ^ (-s - 4))) u := by
    intro u hu
    have hnu : n + u ≠ 0 := by linarith
    have hs1 : s - 1 ≠ 0 := by linarith
    have hdu : HasDerivAt (fun x : ℝ ↦ n + x) 1 u := by
      simpa using (hasDerivAt_id' u).const_add n
    have hrp (p : ℝ) : HasDerivAt (fun x : ℝ ↦ (n + x) ^ p) (p * (n + u) ^ (p - 1)) u := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_rpow_const (x := n + u) (p := p) (Or.inl hnu)).comp u hdu
    have hd0 : HasDerivAt (fun x : ℝ ↦ (n + x) ^ (1 - s) / (s - 1)) (-((n + u) ^ (-s))) u := by
      convert (hrp (1 - s)).div_const (s - 1) using 1
      rw [show 1 - s - 1 = -s by ring]
      field_simp [hs1]; ring
    have hp1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 u := by
      simpa using (hasDerivAt_id' u).sub_const (1 / 2 : ℝ)
    have hd1 := hp1.fun_mul (hrp (-s))
    have hp2 : HasDerivAt (fun x : ℝ ↦ (1 - 6 * x + 6 * x ^ 2) / 12) ((-6 + 12 * u) / 12) u := by
      have hq1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - 6 * x) (-6) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul 6)
      have hq2 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 2) (12 * u) u := by
        convert ((hasDerivAt_id' u).fun_pow 2).const_mul 6 using 1; norm_num; ring
      exact (hq1.fun_add hq2).div_const 12
    have hd2 := hp2.fun_mul ((hrp (-s - 1)).const_mul s)
    have hp3 : HasDerivAt (fun x : ℝ ↦ (x - 3 * x ^ 2 + 2 * x ^ 3) / 12)
        ((1 - 6 * u + 6 * u ^ 2) / 12) u := by
      have hq1 : HasDerivAt (fun x : ℝ ↦ x - 3 * x ^ 2) (1 - 6 * u) u := by
        have hsq : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * u) u := by
          convert ((hasDerivAt_id' u).fun_pow 2).const_mul 3 using 1; norm_num; ring
        exact (hasDerivAt_id' u).fun_sub hsq
      have hq2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (6 * u ^ 2) u := by
        convert ((hasDerivAt_id' u).fun_pow 3).const_mul 2 using 1; norm_num; ring
      exact (hq1.fun_add hq2).div_const 12
    have hd3 := hp3.fun_mul ((hrp (-s - 2)).const_mul (s * (s + 1)))
    have hp4 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2 / 24)
        ((2 * u - 6 * u ^ 2 + 4 * u ^ 3) / 24) u := by
      have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        convert (hasDerivAt_id' u).fun_pow 2 using 1; norm_num
      have hb : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - u) * (-1)) u := by
        have hsub : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
        convert hsub.fun_pow 2 using 1; norm_num
      convert (ha.fun_mul hb).div_const 24 using 1; ring
    have hd4 := hp4.fun_mul ((hrp (-s - 3)).const_mul (s * (s + 1) * (s + 2)))
    convert (((hd0.fun_add hd1).fun_add hd2).fun_add hd3).fun_add hd4 using 1
    simp only [c₄, show -s - 1 - 1 = -s - 2 by ring, show -s - 2 - 1 = -s - 3 by ring,
      show -s - 3 - 1 = -s - 4 by ring]
    ring
  have hH0 : H 0 = emTail n s - n ^ (-s) := by
    simp only [H, emTail, add_zero]; ring
  have hH1 : H 1 = emTail (n + 1) s := by
    simp only [H, emTail]; ring
  have hant : AntitoneOn H (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun u hu ↦ (hderivH u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderivH u (interior_subset hu).1).hasDerivWithinAt)
      fun u hu ↦ ?_
    have hu' := interior_subset hu
    have hnu_pos : 0 < n + u := by linarith [hu'.1]
    have hc4_pos : 0 ≤ c₄ * (n + u) ^ (-s - 4) := by positivity
    have hphi_pos : 0 ≤ u ^ 2 * (1 - u) ^ 2 / 24 := by positivity
    nlinarith
  have hub : H 1 ≤ H 0 := hant ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  let K : ℝ → ℝ := fun u ↦ H u - s * (s + 1) * (s + 2) / 384 * (n + u) ^ (-s - 3)
  have hderivK : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt K ((1 / 384 - u ^ 2 * (1 - u) ^ 2 / 24) * (c₄ * (n + u) ^ (-s - 4))) u := by
    intro u hu
    have hnu : n + u ≠ 0 := by linarith
    have hdu : HasDerivAt (fun x : ℝ ↦ n + x) 1 u := by
      simpa using (hasDerivAt_id' u).const_add n
    have hrp : HasDerivAt (fun x : ℝ ↦ s * (s + 1) * (s + 2) / 384 * (n + x) ^ (-s - 3))
        (s * (s + 1) * (s + 2) / 384 * ((-s - 3) * (n + u) ^ (-s - 3 - 1) * 1)) u :=
      ((Real.hasDerivAt_rpow_const (x := n + u) (p := -s - 3)
        (Or.inl hnu)).comp u hdu).const_mul (s * (s + 1) * (s + 2) / 384)
    convert (hderivH u hu).fun_sub hrp using 1
    rw [show -s - 3 - 1 = -s - 4 by ring]
    dsimp [c₄]; ring
  have hmonoK : MonotoneOn K (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun u hu ↦ (hderivK u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderivK u (interior_subset hu).1).hasDerivWithinAt)
      fun u hu ↦ ?_
    have hu' := interior_subset hu
    have hnu_pos : 0 < n + u := by linarith [hu'.1]
    have hdiff : 1 / 384 - u ^ 2 * (1 - u) ^ 2 / 24 =
        (1 / 24) * ((1 / 4 + u * (1 - u)) * (u - 1 / 2) ^ 2) := by ring
    have hu_prod : 0 ≤ u * (1 - u) := mul_nonneg hu'.1 (by linarith [hu'.2])
    have h1 : 0 ≤ 1 / 384 - u ^ 2 * (1 - u) ^ 2 / 24 := by rw [hdiff]; positivity
    have h2 : 0 ≤ c₄ * (n + u) ^ (-s - 4) := by positivity
    exact mul_nonneg h1 h2
  have hlbK : K 0 ≤ K 1 := hmonoK ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [K, hH0, hH1, add_zero] at hlbK
  exact ⟨by linarith, by linarith [hH0, hH1, hub]⟩

private lemma riemannZeta_re_em_enclosure {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-s)) + emTail (N : ℝ) s -
        s * (s + 1) * (s + 2) / 384 * (N : ℝ) ^ (-s - 3) ≤ (riemannZeta (s : ℂ)).re ∧
      (riemannZeta (s : ℂ)).re ≤
        (∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-s)) + emTail (N : ℝ) s := by
  have hfull := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hshift := (hasSum_nat_add_iff' (N - 1)).mpr hfull
  have hhead : ∑ i ∈ Finset.range (N - 1), ((i : ℝ) + 1) ^ (-s) =
      ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-s) := by
    rw [sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have htail : HasSum (fun k : ℕ ↦ ((N + k : ℕ) : ℝ) ^ (-s))
      ((riemannZeta (s : ℂ)).re - ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-s)) := by
    rw [← hhead]
    refine hshift.congr_fun fun k ↦ ?_
    congr 1
    have : k + (N - 1) + 1 = N + k := by omega
    exact_mod_cast this.symm
  have hub_part : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((N + k : ℕ) : ℝ) ^ (-s) ≤ emTail (N : ℝ) s := fun M ↦ by
    have hstep : ∑ k ∈ Finset.range M, ((N + k : ℕ) : ℝ) ^ (-s) ≤
        ∑ k ∈ Finset.range M, (emTail ((N + k : ℕ) : ℝ) s - emTail ((N + (k + 1) : ℕ) : ℝ) s) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h := (emTail_step_bounds hs (n := ((N + k : ℕ) : ℝ)) (by exact_mod_cast (by omega))).2
      rwa [show ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 by push_cast; ring]
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ emTail ((N + k : ℕ) : ℝ) s) M
    simp only [Nat.add_zero] at htel
    have hpos_M : 0 ≤ emTail ((N + M : ℕ) : ℝ) s := by
      unfold emTail
      have : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + M)
      have : 0 < s - 1 := by linarith
      positivity
    linarith
  have hub_tsum : (∑' k : ℕ, ((N + k : ℕ) : ℝ) ^ (-s)) ≤ emTail (N : ℝ) s :=
    htail.summable.tsum_le_of_sum_range_le hub_part
  have htend_rpow : ∀ p : ℝ, p < 0 →
      Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ) ^ p) atTop (𝓝 0) := fun p hp ↦ by
    have hle : ∀ M : ℕ, ((N + M : ℕ) : ℝ) ^ p ≤ ((M : ℝ) + 1) ^ p := fun M ↦ by
      have hm1 : 0 < (M : ℝ) + 1 := by positivity
      have hge : (M : ℝ) + 1 ≤ ((N + M : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      exact Real.rpow_le_rpow_of_nonpos hm1 hge hp.le
    have h0 : ∀ M : ℕ, 0 ≤ ((N + M : ℕ) : ℝ) ^ p := fun M ↦ by positivity
    have ht : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) ^ p) atTop (𝓝 0) := by
      have hneg := tendsto_rpow_neg_atTop (y := -p) (by linarith)
      have hcast : Tendsto (fun M : ℕ ↦ (M : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      exact (hneg.comp hcast).congr fun M ↦ by simp
    exact squeeze_zero h0 hle ht
  have htend_em : Tendsto (fun M : ℕ ↦ emTail ((N + M : ℕ) : ℝ) s) atTop (𝓝 0) := by
    unfold emTail
    have h1 := (htend_rpow (1 - s) (by linarith)).div_const (s - 1)
    have h2 := (htend_rpow (-s) (by linarith)).const_mul (1 / 2 : ℝ)
    have h3 := (htend_rpow (-s - 1) (by linarith)).const_mul (s / 12)
    simpa using (h1.add h2).add h3
  have hlb_part : ∀ M : ℕ,
      emTail (N : ℝ) s - emTail ((N + M : ℕ) : ℝ) s -
        s * (s + 1) * (s + 2) / 384 * (N : ℝ) ^ (-s - 3) ≤
          ∑' k : ℕ, ((N + k : ℕ) : ℝ) ^ (-s) := fun M ↦ by
    have hstep : ∑ k ∈ Finset.range M,
        (emTail ((N + k : ℕ) : ℝ) s - emTail ((N + (k + 1) : ℕ) : ℝ) s -
          s * (s + 1) * (s + 2) / 384 *
            (((N + k : ℕ) : ℝ) ^ (-s - 3) - ((N + (k + 1) : ℕ) : ℝ) ^ (-s - 3))) ≤
          ∑ k ∈ Finset.range M, ((N + k : ℕ) : ℝ) ^ (-s) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h := (emTail_step_bounds hs (n := ((N + k : ℕ) : ℝ)) (by exact_mod_cast (by omega))).1
      rwa [show ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 by push_cast; ring]
    have htel1 := Finset.sum_range_sub' (fun k : ℕ ↦ emTail ((N + k : ℕ) : ℝ) s) M
    have htel2 := Finset.sum_range_sub'
      (fun k : ℕ ↦ s * (s + 1) * (s + 2) / 384 * ((N + k : ℕ) : ℝ) ^ (-s - 3)) M
    simp only [Nat.add_zero] at htel1 htel2
    have hsum_eq : ∑ k ∈ Finset.range M,
          (emTail ((N + k : ℕ) : ℝ) s - emTail ((N + (k + 1) : ℕ) : ℝ) s -
            s * (s + 1) * (s + 2) / 384 *
              (((N + k : ℕ) : ℝ) ^ (-s - 3) - ((N + (k + 1) : ℕ) : ℝ) ^ (-s - 3))) =
        (emTail (N : ℝ) s - emTail ((N + M : ℕ) : ℝ) s) -
          (s * (s + 1) * (s + 2) / 384 * (N : ℝ) ^ (-s - 3) -
            s * (s + 1) * (s + 2) / 384 * ((N + M : ℕ) : ℝ) ^ (-s - 3)) := by
      rw [Finset.sum_sub_distrib, htel1, ← htel2]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have herr_pos : 0 ≤ s * (s + 1) * (s + 2) / 384 * ((N + M : ℕ) : ℝ) ^ (-s - 3) := by positivity
    have hpart_le_tsum : ∑ k ∈ Finset.range M, ((N + k : ℕ) : ℝ) ^ (-s) ≤
        ∑' k : ℕ, ((N + k : ℕ) : ℝ) ^ (-s) :=
      htail.summable.sum_le_tsum (Finset.range M) fun k _ ↦ by positivity
    linarith
  have htend_lhs : Tendsto (fun M : ℕ ↦ emTail (N : ℝ) s - emTail ((N + M : ℕ) : ℝ) s -
      s * (s + 1) * (s + 2) / 384 * (N : ℝ) ^ (-s - 3)) atTop
      (𝓝 (emTail (N : ℝ) s - s * (s + 1) * (s + 2) / 384 * (N : ℝ) ^ (-s - 3))) := by
    simpa using ((tendsto_const_nhds.sub htend_em).sub tendsto_const_nhds)
  have hlb_tsum := le_of_tendsto htend_lhs (Eventually.of_forall hlb_part)
  exact ⟨by linarith [htail.tsum_eq], by linarith [htail.tsum_eq]⟩

private lemma log_seven_bounds :
    (19459101486 / 10000000000 : ℝ) < Real.log 7 ∧
      Real.log 7 < (19459101496 / 10000000000 : ℝ) := by
  have hdiv : (7 / 6 : ℝ) = (1 + (1 / 13 : ℝ)) / (1 - (1 / 13 : ℝ)) := by norm_num
  have hlo_div := Real.sum_range_le_log_div (x := 1 / 13) (by norm_num) (by norm_num) 4
  have hhi_div := Real.log_div_le_sum_range_add (x := 1 / 13) (by norm_num) (by norm_num) 4
  rw [← hdiv] at hlo_div hhi_div
  have hsplit : Real.log (7 : ℝ) = Real.log 2 + Real.log 3 + Real.log (7 / 6 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9
  have hl3_hi := Real.log_three_lt_d9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo_div hhi_div
  norm_num at hlo_div hhi_div hl2_lo hl2_hi hl3_lo hl3_hi
  exact ⟨by linarith, by linarith⟩

private lemma log_eleven_bounds :
    (23978952724 / 10000000000 : ℝ) < Real.log 11 ∧
      Real.log 11 < (23978952733 / 10000000000 : ℝ) := by
  have hdiv : (11 / 10 : ℝ) = (1 + (1 / 21 : ℝ)) / (1 - (1 / 21 : ℝ)) := by norm_num
  have hlo_div := Real.sum_range_le_log_div (x := 1 / 21) (by norm_num) (by norm_num) 4
  have hhi_div := Real.log_div_le_sum_range_add (x := 1 / 21) (by norm_num) (by norm_num) 4
  rw [← hdiv] at hlo_div hhi_div
  have hsplit : Real.log (11 : ℝ) = Real.log 2 + Real.log 5 + Real.log (11 / 10 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hl5_lo := Real.log_five_gt_d9
  have hl5_hi := Real.log_five_lt_d9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo_div hhi_div
  norm_num at hlo_div hhi_div hl2_lo hl2_hi hl5_lo hl5_hi
  exact ⟨by linarith, by linarith⟩

private lemma rpow_neg_gt_of_log_lt {p s b u c d : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hlog : Real.log p < b)
    (hu : u ≤ -s * b / 8) (hu1 : |u| ≤ 1) (hc0 : 0 ≤ c)
    (hc : c + |u| ^ 9 * (10 / (Nat.factorial 9 * 9 : ℝ)) ≤
      ∑ m ∈ Finset.range 9, u ^ m / (m.factorial : ℝ))
    (hd : d < c ^ 8) :
    d < p ^ (-s) := by
  have hexp_u := (abs_sub_le_iff.mp (Real.exp_bound hu1 (n := 9) (by decide))).2
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hexp_u
  have hc_le : c ≤ Real.exp u := by linarith
  have hu_lt : u < -s * Real.log p / 8 := by
    have : -s * b < -s * Real.log p := by nlinarith
    linarith
  have hc_lt : c < Real.exp (-s * Real.log p / 8) :=
    lt_of_le_of_lt hc_le (Real.exp_lt_exp.mpr hu_lt)
  have hpow8 : c ^ 8 < (Real.exp (-s * Real.log p / 8)) ^ 8 :=
    pow_lt_pow_left₀ hc_lt hc0 (by decide)
  rw [← Real.exp_nat_mul, show (8 : ℕ) * (-s * Real.log p / 8) = Real.log p * (-s) by
    push_cast; ring, ← Real.rpow_def_of_pos hp] at hpow8
  exact hd.trans hpow8

private lemma rpow_neg_lt_of_log_gt {p s a u c d : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hlog : a < Real.log p)
    (hu : -s * a / 8 ≤ u) (hu1 : |u| ≤ 1)
    (hc : (∑ m ∈ Finset.range 9, u ^ m / (m.factorial : ℝ)) +
      |u| ^ 9 * (10 / (Nat.factorial 9 * 9 : ℝ)) ≤ c)
    (hd : c ^ 8 < d) :
    p ^ (-s) < d := by
  have hexp_u := (abs_sub_le_iff.mp (Real.exp_bound hu1 (n := 9) (by decide))).1
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hexp_u
  have hc_ge : Real.exp u ≤ c := by linarith
  have hu_gt : -s * Real.log p / 8 < u := by
    have : -s * Real.log p < -s * a := by nlinarith
    linarith
  have hc_gt : Real.exp (-s * Real.log p / 8) < c :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr hu_gt) hc_ge
  have hpow8 : (Real.exp (-s * Real.log p / 8)) ^ 8 < c ^ 8 :=
    pow_lt_pow_left₀ hc_gt (Real.exp_pos _).le (by decide)
  rw [← Real.exp_nat_mul, show (8 : ℕ) * (-s * Real.log p / 8) = Real.log p * (-s) by
    push_cast; ring, ← Real.rpow_def_of_pos hp] at hpow8
  exact hpow8.trans hd

private lemma sum_Icc_eleven_rpow (s : ℝ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 11, (k : ℝ) ^ (-s) =
      1 + (2 : ℝ) ^ (-s) + (3 : ℝ) ^ (-s) + ((2 : ℝ) ^ (-s)) ^ 2 + (5 : ℝ) ^ (-s) +
        (2 : ℝ) ^ (-s) * (3 : ℝ) ^ (-s) + (7 : ℝ) ^ (-s) + ((2 : ℝ) ^ (-s)) ^ 3 +
        ((3 : ℝ) ^ (-s)) ^ 2 + (2 : ℝ) ^ (-s) * (5 : ℝ) ^ (-s) + (11 : ℝ) ^ (-s) := by
  have h4 : (4 : ℝ) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two, sq]
  have h6 : (6 : ℝ) ^ (-s) = (2 : ℝ) ^ (-s) * (3 : ℝ) ^ (-s) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow zero_le_two (by norm_num)]
  have h8 : (8 : ℝ) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ 3 := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.mul_rpow zero_le_two (by norm_num), h4]; ring
  have h9 : (9 : ℝ) ^ (-s) = ((3 : ℝ) ^ (-s)) ^ 2 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
  have h10 : (10 : ℝ) ^ (-s) = (2 : ℝ) ^ (-s) * (5 : ℝ) ^ (-s) := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.mul_rpow zero_le_two (by norm_num)]
  rw [sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  rw [h4, h6, h8, h9, h10]

private lemma twelve_rpow_identities (s : ℝ) :
    (12 : ℝ) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ 2 * (3 : ℝ) ^ (-s) ∧
      (12 : ℝ) ^ (1 - s) = 12 * (12 : ℝ) ^ (-s) ∧
      (12 : ℝ) ^ (-s - 1) = (12 : ℝ) ^ (-s) / 12 := by
  have h4 : (4 : ℝ) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two, sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h4]
  · rw [show 1 - s = (1 : ℝ) + (-s) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  · rw [show -s - 1 = -s + (-1 : ℝ) by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, div_eq_mul_inv]

/-- Six-digit lower bound $1.728647 < r_2$ on the $2$-part sum-system abscissa. -/
theorem sumSystemAbscissa_two_gt : (1728647 / 1000000 : ℝ) < sumSystemAbscissa 2 := by
  set s₁ : ℝ := 1728647 / 1000000
  have hs₁ : 1 < s₁ := by norm_num [s₁]
  have hp2 : (301734792 / 1000000000 : ℝ) < (2 : ℝ) ^ (-s₁) :=
    rpow_neg_gt_of_log_lt zero_lt_two (by positivity)
      (by linarith [Real.log_two_lt_d9] : Real.log 2 < 6931471808 / 10000000000)
      (u := -149775850 / 1000000000) (c := 860900924 / 1000000000)
      (by norm_num [s₁]) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp3 : (149701366 / 1000000000 : ℝ) < (3 : ℝ) ^ (-s₁) :=
    rpow_neg_gt_of_log_lt (by norm_num) (by positivity)
      (by linarith [Real.log_three_lt_d9] : Real.log 3 < 10986122888 / 10000000000)
      (u := -237389105 / 1000000000) (c := 788684346 / 1000000000)
      (by norm_num [s₁]) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp5 : (61905264 / 1000000000 : ℝ) < (5 : ℝ) ^ (-s₁) :=
    rpow_neg_gt_of_log_lt (by norm_num) (by positivity)
      (by linarith [Real.log_five_lt_d9] : Real.log 5 < 16094379126 / 10000000000)
      (u := -347768753 / 1000000000) (c := 706262177 / 1000000000)
      (by norm_num [s₁]) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp7 : (34603799 / 1000000000 : ℝ) < (7 : ℝ) ^ (-s₁) :=
    rpow_neg_gt_of_log_lt (by norm_num) (by positivity) log_seven_bounds.2
      (u := -420473968 / 1000000000) (c := 656735473 / 1000000000)
      (by norm_num [s₁]) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp11 : (15841620 / 1000000000 : ℝ) < (11 : ℝ) ^ (-s₁) :=
    rpow_neg_gt_of_log_lt (by norm_num) (by positivity) log_eleven_bounds.2
      (u := -518139309 / 1000000000) (c := 595627794 / 1000000000)
      (by norm_num [s₁]) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have h12_err : (12 : ℝ) ^ (-s₁ - 3) < 1 / (62 * 1728 : ℝ) := by
    have h62 : (62 : ℝ) < (12 : ℝ) ^ s₁ := by
      have hcube : (62 : ℝ) ^ (3 : ℕ) < ((12 : ℝ) ^ s₁) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((12 : ℝ) ^ s₁), ← Real.rpow_mul (by norm_num)]
        have hgt : (12 : ℝ) ^ (5 : ℝ) < (12 : ℝ) ^ (s₁ * (3 : ℕ)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num [s₁])
        exact lt_trans (by norm_num) hgt
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube
    have hinv : (12 : ℝ) ^ (-s₁) < 1 / 62 := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_strictAnti₀ (by norm_num) h62
    rw [show -s₁ - 3 = -s₁ + (-3 : ℝ) by ring, Real.rpow_add (by norm_num),
      show (12 : ℝ) ^ (-3 : ℝ) = 1 / 1728 by norm_num]
    nlinarith
  have hem := (riemannZeta_re_em_enclosure hs₁ (N := 12) (by decide)).1
  simp only [show 12 - 1 = 11 from rfl, Nat.cast_ofNat] at hem
  obtain ⟨hc12, hc12_1, hc12_m1⟩ := twelve_rpow_identities s₁
  have h4 : (301734792 / 1000000000 : ℝ) ^ 2 < ((2 : ℝ) ^ (-s₁)) ^ 2 :=
    pow_lt_pow_left₀ hp2 (by norm_num) (by decide)
  have h8 : (301734792 / 1000000000 : ℝ) ^ 3 < ((2 : ℝ) ^ (-s₁)) ^ 3 :=
    pow_lt_pow_left₀ hp2 (by norm_num) (by decide)
  have h9 : (149701366 / 1000000000 : ℝ) ^ 2 < ((3 : ℝ) ^ (-s₁)) ^ 2 :=
    pow_lt_pow_left₀ hp3 (by norm_num) (by decide)
  have h6 : (301734792 / 1000000000 : ℝ) * (149701366 / 1000000000) <
      (2 : ℝ) ^ (-s₁) * (3 : ℝ) ^ (-s₁) :=
    mul_lt_mul'' hp2 hp3 (by norm_num) (by norm_num)
  have h10 : (301734792 / 1000000000 : ℝ) * (61905264 / 1000000000) <
      (2 : ℝ) ^ (-s₁) * (5 : ℝ) ^ (-s₁) :=
    mul_lt_mul'' hp2 hp5 (by norm_num) (by norm_num)
  have h12 : (301734792 / 1000000000 : ℝ) ^ 2 * (149701366 / 1000000000) < (12 : ℝ) ^ (-s₁) := by
    rw [hc12]; exact mul_lt_mul'' h4 hp3 (by norm_num) (by norm_num)
  rw [sum_Icc_eleven_rpow s₁, emTail, hc12_1, hc12_m1] at hem
  have hζ_gt : (2 : ℝ) < (riemannZeta (s₁ : ℂ)).re := by
    dsimp only [s₁] at hp2 hp3 hp5 hp7 hp11 h4 h6 h8 h9 h10 h12 h12_err hem ⊢
    norm_num at h4 h6 h8 h9 h10 h12 h12_err
    ring_nf at hem
    linarith
  have hζ_r2 := riemannZeta_sumSystemAbscissa_re (m := 2) le_rfl
  norm_num at hζ_r2
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hζ_r2; linarith
  · have := strictAntiOn_riemannZeta_re_Ioi (one_lt_sumSystemAbscissa (m := 2) le_rfl) hs₁ hlt
    linarith

/-- Six-digit upper bound $r_2 < 1.728648$ on the $2$-part sum-system abscissa. -/
theorem sumSystemAbscissa_two_lt : sumSystemAbscissa 2 < (1728648 / 1000000 : ℝ) := by
  set s₂ : ℝ := 1728648 / 1000000
  have hs₂ : 1 < s₂ := by norm_num [s₂]
  have hp2 : (2 : ℝ) ^ (-s₂) < (301734598 / 1000000000 : ℝ) :=
    rpow_neg_lt_of_log_gt zero_lt_two (by positivity)
      (by linarith [Real.log_two_gt_d9] : (6931471803 / 10000000000 : ℝ) < Real.log 2)
      (u := -149775935 / 1000000000) (c := 860900854 / 1000000000)
      (by norm_num [s₂]) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp3 : (3 : ℝ) ^ (-s₂) < (149701211 / 1000000000 : ℝ) :=
    rpow_neg_lt_of_log_gt (by norm_num) (by positivity)
      (by linarith [Real.log_three_gt_d9] : (10986122885 / 10000000000 : ℝ) < Real.log 3)
      (u := -237389241 / 1000000000) (c := 788684242 / 1000000000)
      (by norm_num [s₂]) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp5 : (5 : ℝ) ^ (-s₂) < (61905170 / 1000000000 : ℝ) :=
    rpow_neg_lt_of_log_gt (by norm_num) (by positivity)
      (by linarith [Real.log_five_gt_d9] : (16094379123 / 10000000000 : ℝ) < Real.log 5)
      (u := -347768953 / 1000000000) (c := 706262039 / 1000000000)
      (by norm_num [s₂]) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp7 : (7 : ℝ) ^ (-s₂) < (34603737 / 1000000000 : ℝ) :=
    rpow_neg_lt_of_log_gt (by norm_num) (by positivity) log_seven_bounds.1
      (u := -420474210 / 1000000000) (c := 656735319 / 1000000000)
      (by norm_num [s₂]) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hp11 : (11 : ℝ) ^ (-s₂) < (15841590 / 1000000000 : ℝ) :=
    rpow_neg_lt_of_log_gt (by norm_num) (by positivity) log_eleven_bounds.1
      (u := -518139608 / 1000000000) (c := 595627636 / 1000000000)
      (by norm_num [s₂]) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
      (by norm_num)
  have hem := (riemannZeta_re_em_enclosure hs₂ (N := 12) (by decide)).2
  simp only [show 12 - 1 = 11 from rfl, Nat.cast_ofNat] at hem
  obtain ⟨hc12, hc12_1, hc12_m1⟩ := twelve_rpow_identities s₂
  have hp2_pos : 0 ≤ (2 : ℝ) ^ (-s₂) := by positivity
  have hp3_pos : 0 ≤ (3 : ℝ) ^ (-s₂) := by positivity
  have hp5_pos : 0 ≤ (5 : ℝ) ^ (-s₂) := by positivity
  have h4 : ((2 : ℝ) ^ (-s₂)) ^ 2 < (301734598 / 1000000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hp2 hp2_pos (by decide)
  have h8 : ((2 : ℝ) ^ (-s₂)) ^ 3 < (301734598 / 1000000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hp2 hp2_pos (by decide)
  have h9 : ((3 : ℝ) ^ (-s₂)) ^ 2 < (149701211 / 1000000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hp3 hp3_pos (by decide)
  have h6 : (2 : ℝ) ^ (-s₂) * (3 : ℝ) ^ (-s₂) <
      (301734598 / 1000000000 : ℝ) * (149701211 / 1000000000) :=
    mul_lt_mul'' hp2 hp3 hp2_pos hp3_pos
  have h10 : (2 : ℝ) ^ (-s₂) * (5 : ℝ) ^ (-s₂) <
      (301734598 / 1000000000 : ℝ) * (61905170 / 1000000000) :=
    mul_lt_mul'' hp2 hp5 hp2_pos hp5_pos
  have h12 : (12 : ℝ) ^ (-s₂) <
      (301734598 / 1000000000 : ℝ) ^ 2 * (149701211 / 1000000000) := by
    rw [hc12]; exact mul_lt_mul'' h4 hp3 (by positivity) hp3_pos
  rw [sum_Icc_eleven_rpow s₂, emTail, hc12_1, hc12_m1] at hem
  have hζ_lt : (riemannZeta (s₂ : ℂ)).re < (2 : ℝ) / ((2 : ℝ) - 1) := by
    have htail_eq : 12 * (12 : ℝ) ^ (-s₂) / (s₂ - 1) + 1 / 2 * (12 : ℝ) ^ (-s₂) +
        s₂ / 12 * ((12 : ℝ) ^ (-s₂) / 12) =
        (3093267763729 / 182162000000 : ℝ) * (12 : ℝ) ^ (-s₂) := by
      dsimp only [s₂]; ring
    rw [htail_eq] at hem
    have h4' : ((2 : ℝ) ^ (-s₂)) ^ 2 < 91043768 / 1000000000 :=
      lt_of_lt_of_le h4 (by norm_num)
    have h6' : (2 : ℝ) ^ (-s₂) * (3 : ℝ) ^ (-s₂) < 45170035 / 1000000000 :=
      lt_of_lt_of_le h6 (by norm_num)
    have h8' : ((2 : ℝ) ^ (-s₂)) ^ 3 < 27471058 / 1000000000 :=
      lt_of_lt_of_le h8 (by norm_num)
    have h9' : ((3 : ℝ) ^ (-s₂)) ^ 2 < 22410453 / 1000000000 :=
      lt_of_lt_of_le h9 (by norm_num)
    have h10' : (2 : ℝ) ^ (-s₂) * (5 : ℝ) ^ (-s₂) < 18678933 / 1000000000 :=
      lt_of_lt_of_le h10 (by norm_num)
    have h12' : (12 : ℝ) ^ (-s₂) < 13629363 / 1000000000 :=
      lt_of_lt_of_le h12 (by norm_num)
    have hsum_bd : 1 + (2 : ℝ) ^ (-s₂) + (3 : ℝ) ^ (-s₂) + ((2 : ℝ) ^ (-s₂)) ^ 2 +
        (5 : ℝ) ^ (-s₂) + (2 : ℝ) ^ (-s₂) * (3 : ℝ) ^ (-s₂) + (7 : ℝ) ^ (-s₂) +
        ((2 : ℝ) ^ (-s₂)) ^ 3 + ((3 : ℝ) ^ (-s₂)) ^ 2 + (2 : ℝ) ^ (-s₂) * (5 : ℝ) ^ (-s₂) +
        (11 : ℝ) ^ (-s₂) + (3093267763729 / 182162000000 : ℝ) * (12 : ℝ) ^ (-s₂) < 2 := by
      have hc12_pos : (0 : ℝ) ≤ 3093267763729 / 182162000000 := by norm_num
      have hterm12 :=
        mul_lt_mul_of_pos_left h12' (by norm_num : (0 : ℝ) < 3093267763729 / 182162000000)
      calc
        1 + (2 : ℝ) ^ (-s₂) + (3 : ℝ) ^ (-s₂) + ((2 : ℝ) ^ (-s₂)) ^ 2 +
            (5 : ℝ) ^ (-s₂) + (2 : ℝ) ^ (-s₂) * (3 : ℝ) ^ (-s₂) + (7 : ℝ) ^ (-s₂) +
            ((2 : ℝ) ^ (-s₂)) ^ 3 + ((3 : ℝ) ^ (-s₂)) ^ 2 + (2 : ℝ) ^ (-s₂) * (5 : ℝ) ^ (-s₂) +
            (11 : ℝ) ^ (-s₂) + (3093267763729 / 182162000000 : ℝ) * (12 : ℝ) ^ (-s₂)
          < 1 + (301734598 / 1000000000 : ℝ) + (149701211 / 1000000000 : ℝ) +
              (91043768 / 1000000000 : ℝ) + (61905170 / 1000000000 : ℝ) +
              (45170035 / 1000000000 : ℝ) + (34603737 / 1000000000 : ℝ) +
              (27471058 / 1000000000 : ℝ) + (22410453 / 1000000000 : ℝ) +
              (18678933 / 1000000000 : ℝ) + (15841590 / 1000000000 : ℝ) +
              (3093267763729 / 182162000000 : ℝ) * (13629363 / 1000000000 : ℝ) := by
            gcongr
        _ < 2 := by norm_num
    have htwo : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num
    rw [htwo]
    exact lt_of_le_of_lt hem hsum_bd
  exact (riemannZeta_re_lt_div_iff (m := 2) le_rfl hs₂).mp hζ_lt

/-- Comparison with the decimal $1.728649$: $r_2 < 1.728649$. -/
theorem sumSystemAbscissa_two_lt_paper_approx :
    sumSystemAbscissa 2 < (1728649 / 1000000 : ℝ) :=
  lt_trans sumSystemAbscissa_two_lt (by norm_num)

/-- Error bound $\lvert r_2 - 1.728649 \rvert < 3 \times 10^{-6}$. -/
theorem abs_sumSystemAbscissa_two_sub_lt :
    |sumSystemAbscissa 2 - 1728649 / 1000000| < (3 / 1000000 : ℝ) := by
  rw [abs_lt]
  exact ⟨by linarith [sumSystemAbscissa_two_gt], by linarith [sumSystemAbscissa_two_lt]⟩

end EnclosureTwo


end Papers.arxiv_2610_13864
