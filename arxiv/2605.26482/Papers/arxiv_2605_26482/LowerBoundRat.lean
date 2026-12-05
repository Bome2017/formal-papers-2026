module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2605_26482.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Lower bound on connected components over the rationals

This module proves tail bounds for negative real powers over consecutive integers and odd
integers, and establishes the exponential lower bound on the number of connected components of
the closure of the range of `\sigma_{r,\Q,\chi}` for `r \ge 3` and any Dirichlet character
`\chi` of modulus `m`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_26482.rpow_inv_gt_tsum_tail`: for `r > 1` and `0 < d \le r - 1`,
  `\sum_{k=0}^\infty (d + 1 + k)^{-r} < d^{-r}`.
* `Papers.arxiv_2605_26482.odd_rpow_inv_gt_tsum_tail`: for `r > 1` and odd `0 < d \le 2r - 2`,
  `\sum_{k=0}^\infty (d + 2 + 2k)^{-r} < d^{-r}`.
* `Papers.arxiv_2605_26482.two_pow_primeCountingCoprime_le_connectedComponentCount_rat`: for
  `r \ge 3` and any Dirichlet character `\chi` of modulus `m`,
  `2^{\pi_m(2r - 2) - \delta_m} \le C_{r,\Q,\chi}` where `\delta_m = 0` for even `m` and `1`
  for odd `m`.

## Source correspondence

* Section 4 (`arXiv:2605.26482`, `tail`): `rpow_inv_gt_tsum_tail`, `rpow_inv_gt_tsum_Ioi`,
  `odd_rpow_inv_gt_tsum_tail`, `odd_rpow_inv_gt_tsum_odd_ge`.
* Section 1 and Section 4 (`arXiv:2605.26482`, `lowerbound1`):
  `two_pow_primeCountingCoprime_le_connectedComponentCount_rat`.
-/

public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2605_26482

/-! ### Analytic tail estimates -/

private lemma lt_intervalIntegral_add_one_of_strictAntiOn {g : ℝ → ℝ} {a : ℝ}
    (hg : StrictAntiOn g (Set.Icc a (a + 1))) :
    g (a + 1) < ∫ x in a..(a + 1), g x := by
  have h1 : IntervalIntegrable g volume a (a + 1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (hg.antitoneOn.integrableOn_isCompact isCompact_Icc).mono_set
      (Set.Icc_subset_Icc le_rfl (by linarith))
  have h2 : IntervalIntegrable g volume (a + 1 / 2) (a + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (hg.antitoneOn.integrableOn_isCompact isCompact_Icc).mono_set
      (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hI1 : (1 / 2 : ℝ) * g (a + 1 / 2) ≤ ∫ x in a..(a + 1 / 2), g x := by
    have hc : ∫ _ in a..(a + 1 / 2), g (a + 1 / 2) = (1 / 2 : ℝ) * g (a + 1 / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const h1 fun x hx ↦ ?_
    exact hg.antitoneOn ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith, by linarith⟩ hx.2
  have hI2 : (1 / 2 : ℝ) * g (a + 1) ≤ ∫ x in (a + 1 / 2)..(a + 1), g x := by
    have hc : ∫ _ in (a + 1 / 2)..(a + 1), g (a + 1) = (1 / 2 : ℝ) * g (a + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const h2 fun x hx ↦ ?_
    exact hg.antitoneOn ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith, by linarith⟩ hx.2
  have hlt : g (a + 1) < g (a + 1 / 2) :=
    hg ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  linarith

/-- The series `\sum_{k=0}^\infty (d + 1 + k)^{-r}` converges whenever `r > 1`. -/
theorem summable_rpow_inv_tail {r : ℝ} (hr : 1 < r) (d : ℕ) :
    Summable (fun k : ℕ ↦ ((d + 1 + k : ℕ) : ℝ) ^ (-r)) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := Real.summable_nat_rpow.mpr (by linarith)
  simpa only [add_comm (d + 1)] using (summable_nat_add_iff (d + 1)).mpr hs

/-- For `r > 1` and a positive integer `d \le r - 1`, `d^{-r}` strictly exceeds the tail sum
`\sum_{k=0}^\infty (d + 1 + k)^{-r}`. -/
theorem rpow_inv_gt_tsum_tail {r : ℝ} (hr : 1 < r) {d : ℕ} (hd0 : 0 < d)
    (hdr : (d : ℝ) ≤ r - 1) :
    ∑' k : ℕ, ((d + 1 + k : ℕ) : ℝ) ^ (-r) < (d : ℝ) ^ (-r) := by
  have hs := summable_rpow_inv_tail hr d
  rw [hs.tsum_eq_zero_add]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  let f : ℝ → ℝ := fun x ↦ x ^ (-r)
  have hanti : AntitoneOn f (Set.Ici ((d + 1 : ℕ) : ℝ)) := fun x hx y hy hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hd1_pos hx) hxy (by linarith)
  have hint : IntegrableOn f (Set.Ioi ((d + 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hd1_pos
  have hnonneg : ∀ t ∈ Set.Ioi ((d + 1 : ℕ) : ℝ), 0 ≤ f t := fun t ht ↦
    Real.rpow_nonneg (le_of_lt (lt_trans hd1_pos ht)) _
  have htail : ∑' k : ℕ, ((k + (d + 1) + 1 : ℕ) : ℝ) ^ (-r) ≤
      ∫ x in Set.Ioi ((d + 1 : ℕ) : ℝ), f x := by
    simpa only [f] using hanti.tsum_comp_add_le_integral (d + 1) hint hnonneg
  have hstrict_anti : StrictAntiOn f (Set.Icc (d : ℝ) ((d : ℝ) + 1)) := fun x hx y hy hxy ↦
    Real.rpow_lt_rpow_of_neg (lt_of_lt_of_le hd_pos hx.1) hxy (by linarith)
  have hstep : ((d + 1 : ℕ) : ℝ) ^ (-r) < ∫ x in (d : ℝ)..((d : ℝ) + 1), f x := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using
      lt_intervalIntegral_add_one_of_strictAntiOn hstrict_anti
  have hint1 : ∫ x in (d : ℝ)..((d : ℝ) + 1), f x =
      (d : ℝ) ^ (1 - r) / (r - 1) - ((d + 1 : ℕ) : ℝ) ^ (1 - r) / (r - 1) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc (d : ℝ) ((d : ℝ) + 1) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro hmem
      linarith [hmem.1]
    rw [show ∫ x in (d : ℝ)..((d : ℝ) + 1), f x =
        (((d : ℝ) + 1) ^ (-r + 1) - (d : ℝ) ^ (-r + 1)) / (-r + 1) from
      integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have hexp : -r + 1 = 1 - r := by ring
    rw [hexp, Nat.cast_add, Nat.cast_one, show (1 - r : ℝ) = -(r - 1) by ring, div_neg, sub_div]
    ring
  have hint2 : ∫ x in Set.Ioi ((d + 1 : ℕ) : ℝ), f x =
      ((d + 1 : ℕ) : ℝ) ^ (1 - r) / (r - 1) := by
    rw [show ∫ x in Set.Ioi ((d + 1 : ℕ) : ℝ), f x =
        -((d + 1 : ℕ) : ℝ) ^ (-r + 1) / (-r + 1) from
      integral_Ioi_rpow_of_lt (by linarith) hd1_pos]
    have hexp : -r + 1 = 1 - r := by ring
    rw [hexp, show (1 - r : ℝ) = -(r - 1) by ring, div_neg, neg_div, neg_neg]
  have hsum_eq :
      ∑' k : ℕ, ((d + 1 + (k + 1) : ℕ) : ℝ) ^ (-r) =
        ∑' k : ℕ, ((k + (d + 1) + 1 : ℕ) : ℝ) ^ (-r) := by
    refine tsum_congr fun k ↦ ?_
    congr 2
    omega
  have hpow : (d : ℝ) ^ (1 - r) = (d : ℝ) * (d : ℝ) ^ (-r) := by
    rw [show 1 - r = 1 + (-r) by ring, Real.rpow_add hd_pos, Real.rpow_one]
  have hbound : (d : ℝ) ^ (1 - r) / (r - 1) ≤ (d : ℝ) ^ (-r) := by
    rw [hpow, div_le_iff₀ (by linarith)]
    calc (d : ℝ) * (d : ℝ) ^ (-r)
        ≤ (r - 1) * (d : ℝ) ^ (-r) :=
          mul_le_mul_of_nonneg_right hdr (Real.rpow_nonneg hd_pos.le _)
      _ = (d : ℝ) ^ (-r) * (r - 1) := mul_comm _ _
  have hadd0 : d + 1 + 0 = d + 1 := by omega
  rw [hadd0, hsum_eq]
  linarith

/-- Subtype form of `rpow_inv_gt_tsum_tail` over `Set.Ioi d`. -/
theorem rpow_inv_gt_tsum_Ioi {r : ℝ} (hr : 1 < r) {d : ℕ} (hd0 : 0 < d)
    (hdr : (d : ℝ) ≤ r - 1) :
    ∑' n : Set.Ioi d, ((n : ℕ) : ℝ) ^ (-r) < (d : ℝ) ^ (-r) := by
  let e : ℕ ≃ Set.Ioi d :=
    { toFun := fun k ↦ ⟨d + 1 + k, Set.mem_Ioi.mpr (by omega)⟩
      invFun := fun n ↦ n.1 - (d + 1)
      left_inv := fun k ↦ by
        dsimp only
        omega
      right_inv := fun n ↦ Subtype.ext (by
        have hn := Set.mem_Ioi.mp n.2
        dsimp only
        omega) }
  rw [← e.tsum_eq]
  exact rpow_inv_gt_tsum_tail hr hd0 hdr

/-- The series `\sum_{k=0}^\infty (d + 2 + 2k)^{-r}` converges whenever `r > 1`. -/
theorem summable_odd_rpow_inv_tail {r : ℝ} (hr : 1 < r) (d : ℕ) :
    Summable (fun k : ℕ ↦ ((d + 2 + 2 * k : ℕ) : ℝ) ^ (-r)) := by
  have hinj : Function.Injective (fun k : ℕ ↦ d + 2 + 2 * k) := fun a b hab ↦ by
    dsimp only at hab
    omega
  exact (Real.summable_nat_rpow.mpr (by linarith)).comp_injective hinj

/-- For `r > 1` and an odd positive integer `d \le 2r - 2`, `d^{-r}` strictly exceeds the odd tail
sum `\sum_{k=0}^\infty (d + 2 + 2k)^{-r}`. -/
theorem odd_rpow_inv_gt_tsum_tail {r : ℝ} (hr : 1 < r) {d : ℕ} (hd_pos : 0 < d)
    (hd_odd : Odd d) (hdr : (d : ℝ) ≤ 2 * r - 2) :
    ∑' k : ℕ, ((d + 2 + 2 * k : ℕ) : ℝ) ^ (-r) < (d : ℝ) ^ (-r) := by
  have hd_pos_real0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rcases hd_odd with ⟨m, rfl⟩
  have hs := summable_odd_rpow_inv_tail hr (2 * m + 1)
  rw [hs.tsum_eq_zero_add]
  let g : ℝ → ℝ := fun x ↦ (2 * x + 1) ^ (-r)
  have hbase_pos : ∀ x : ℝ, 0 ≤ x → 0 < 2 * x + 1 := fun x hx ↦ by linarith
  have hanti : AntitoneOn g (Set.Ici ((m + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos
      (hbase_pos x (le_trans (by positivity) hx)) (by linarith) (by linarith)
  let G : ℝ → ℝ := fun x ↦ (2 * x + 1) ^ (1 - r) / (2 * (1 - r))
  have hr1_ne : 1 - r ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Ici ((m + 1 : ℕ) : ℝ), HasDerivAt G (g x) x := by
    intro x hx
    have hpos : 2 * x + 1 ≠ 0 := (hbase_pos x (le_trans (by positivity) hx)).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x := by
      have h1 := ((hasDerivAt_id' x).const_mul 2).add_const 1
      convert h1 using 1
      ring
    have hpow := (hlin.rpow_const (p := 1 - r) (Or.inl hpos)).div_const (2 * (1 - r))
    convert hpow using 1
    have hexp : 1 - r - 1 = -r := by ring
    dsimp only [g]
    rw [hexp]
    field_simp
  have hg_nonneg : ∀ t ∈ Set.Ioi ((m + 1 : ℕ) : ℝ), 0 ≤ g t := fun t ht ↦
    Real.rpow_nonneg (hbase_pos t (le_trans (by positivity) (le_of_lt ht))).le _
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ 2 * t + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_id.const_mul_atTop zero_lt_two)
    have ht2 : Tendsto (fun t : ℝ ↦ (2 * t + 1) ^ (-(r - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < r - 1)).comp ht1
    have ht3 : Tendsto G atTop (𝓝 (0 / (2 * (1 - r)))) := by
      simpa only [G, show -(r - 1) = 1 - r by ring] using ht2.div_const (2 * (1 - r))
    simpa only [zero_div] using ht3
  have hint_g : IntegrableOn g (Set.Ioi ((m + 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg_nonneg hG_tend
  have hint2 : ∫ x in Set.Ioi ((m + 1 : ℕ) : ℝ), g x =
      ((2 * (m : ℝ) + 3) ^ (1 - r)) / (2 * (r - 1)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg_nonneg hG_tend, zero_sub]
    dsimp only [G]
    have hm1 : 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 := by
      push_cast
      ring
    rw [hm1]
    have hr1 : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  have htail : ∑' k : ℕ, g ((k + (m + 1) + 1 : ℕ) : ℝ) ≤
      ∫ x in Set.Ioi ((m + 1 : ℕ) : ℝ), g x :=
    hanti.tsum_comp_add_le_integral (m + 1) hint_g hg_nonneg
  have hstrict_anti : StrictAntiOn g (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro x hx y hy hxy
    exact Real.rpow_lt_rpow_of_neg
      (hbase_pos x (le_trans (Nat.cast_nonneg m) hx.1)) (by linarith) (by linarith)
  have hstep : g ((m : ℝ) + 1) < ∫ x in (m : ℝ)..((m : ℝ) + 1), g x :=
    lt_intervalIntegral_add_one_of_strictAntiOn hstrict_anti
  have hint1 : ∫ x in (m : ℝ)..((m : ℝ) + 1), g x =
      (2 * (m : ℝ) + 1) ^ (1 - r) / (2 * (r - 1)) -
        (2 * (m : ℝ) + 3) ^ (1 - r) / (2 * (r - 1)) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (fun y : ℝ ↦ y ^ (-r))
      (a := (m : ℝ)) (b := (m : ℝ) + 1) (c := 2) (by norm_num) 1
    have h0 : (0 : ℝ) ∉ Set.uIcc (2 * (m : ℝ) + 1) (2 * ((m : ℝ) + 1) + 1) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro hmem
      linarith [hmem.1, Nat.cast_nonneg (α := ℝ) m]
    have hirpow := integral_rpow (a := 2 * (m : ℝ) + 1)
      (b := 2 * ((m : ℝ) + 1) + 1) (r := -r) (Or.inr ⟨by linarith, h0⟩)
    dsimp only [g]
    rw [hcomp, hirpow, smul_eq_mul]
    have hb : 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 := by ring
    have hexp : -r + 1 = 1 - r := by ring
    have hr1 : r - 1 ≠ 0 := by linarith
    have h1r : -r + 1 ≠ 0 := by linarith
    rw [hb, hexp]
    field_simp
    ring
  have h0_eq : ((2 * m + 1 + 2 + 2 * 0 : ℕ) : ℝ) ^ (-r) = g ((m : ℝ) + 1) := by
    dsimp only [g]
    congr 1
    push_cast
    ring
  have htail_eq : ∑' k : ℕ, ((2 * m + 1 + 2 + 2 * (k + 1) : ℕ) : ℝ) ^ (-r) =
      ∑' k : ℕ, g ((k + (m + 1) + 1 : ℕ) : ℝ) := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    congr 1
    push_cast
    ring
  have hd_pos_real : (0 : ℝ) < 2 * (m : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hd_pos_real0
  have hpow : (2 * (m : ℝ) + 1) ^ (1 - r) =
      (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (-r) := by
    rw [show 1 - r = 1 + (-r) by ring, Real.rpow_add hd_pos_real, Real.rpow_one]
  have hbound : (2 * (m : ℝ) + 1) ^ (1 - r) / (2 * (r - 1)) ≤
      ((2 * m + 1 : ℕ) : ℝ) ^ (-r) := by
    have hdr' : 2 * (m : ℝ) + 1 ≤ 2 * (r - 1) := by
      push_cast at hdr
      linarith
    have hle : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (-r) / (2 * (r - 1)) ≤
        (2 * (m : ℝ) + 1) ^ (-r) := by
      rw [div_le_iff₀ (by linarith)]
      calc (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (-r)
          ≤ (2 * (r - 1)) * (2 * (m : ℝ) + 1) ^ (-r) :=
            mul_le_mul_of_nonneg_right hdr' (Real.rpow_nonneg hd_pos_real.le _)
        _ = (2 * (m : ℝ) + 1) ^ (-r) * (2 * (r - 1)) := mul_comm _ _
    rw [hpow]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hle
  rw [h0_eq, htail_eq]
  linarith

/-- Subtype form of `odd_rpow_inv_gt_tsum_tail` over `{n : ℕ // d + 2 ≤ n ∧ Odd n}`. -/
theorem odd_rpow_inv_gt_tsum_odd_ge {r : ℝ} (hr : 1 < r) {d : ℕ} (hd_pos : 0 < d)
    (hd_odd : Odd d) (hdr : (d : ℝ) ≤ 2 * r - 2) :
    ∑' n : {n : ℕ // d + 2 ≤ n ∧ Odd n}, ((n : ℕ) : ℝ) ^ (-r) < (d : ℝ) ^ (-r) := by
  let e : ℕ ≃ {n : ℕ // d + 2 ≤ n ∧ Odd n} :=
    { toFun := fun k ↦ ⟨d + 2 + 2 * k, by omega, by
        rcases hd_odd with ⟨m, hm⟩
        exact ⟨m + 1 + k, by omega⟩⟩
      invFun := fun n ↦ (n.1 - (d + 2)) / 2
      left_inv := fun k ↦ by
        dsimp only
        omega
      right_inv := fun n ↦ Subtype.ext (by
        rcases hd_odd with ⟨m, hm⟩
        rcases n.2.2 with ⟨j, hj⟩
        have hle := n.2.1
        dsimp only
        omega) }
  rw [← e.tsum_eq]
  exact odd_rpow_inv_gt_tsum_tail hr hd_pos hd_odd hdr

/-! ### Disjoint-closure partition for `ℚ` -/

private noncomputable def lowDivisors (r : ℝ) (m : ℕ) (n : ℕ+) : Finset ℕ :=
  (Finset.Icc 1 ⌊r - 1⌋₊).filter (fun d ↦ d ∣ (n : ℕ) ∧ Nat.Coprime d m)

private noncomputable def midOddDivisors (r : ℝ) (m : ℕ) (n : ℕ+) : Finset ℕ :=
  if 2 ∈ lowDivisors r m n then ∅
  else (Finset.Icc ⌈r - 1⌉₊ ⌊2 * r - 2⌋₊).filter
    (fun d ↦ d ∣ (n : ℕ) ∧ Nat.Coprime d (2 * m))

private noncomputable def divisorSignature (r : ℝ) (m : ℕ) (n : ℕ+) : Finset ℕ × Finset ℕ :=
  (lowDivisors r m n, midOddDivisors r m n)

private lemma mem_lowDivisors {r : ℝ} {m d : ℕ} {n : ℕ+} :
    d ∈ lowDivisors r m n ↔ 1 ≤ d ∧ d ≤ ⌊r - 1⌋₊ ∧ d ∣ (n : ℕ) ∧ Nat.Coprime d m := by
  simp only [lowDivisors, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma mem_midOddDivisors {r : ℝ} {m d : ℕ} {n : ℕ+} :
    d ∈ midOddDivisors r m n ↔
      2 ∉ lowDivisors r m n ∧ ⌈r - 1⌉₊ ≤ d ∧ d ≤ ⌊2 * r - 2⌋₊ ∧
        d ∣ (n : ℕ) ∧ Nat.Coprime d (2 * m) := by
  dsimp only [midOddDivisors]
  split_ifs with h2
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hn, _⟩
    exact hn h2
  · simp only [Finset.mem_filter, Finset.mem_Icc, h2, not_false_eq_true, true_and, and_assoc]

private lemma finite_range_divisorSignature {r : ℝ} (hr : 3 ≤ r) (m : ℕ) :
    (Set.range (divisorSignature r m)).Finite := by
  let K : Finset ℕ := Finset.Icc 1 ⌊2 * r - 2⌋₊
  refine ((K.powerset ×ˢ K.powerset).finite_toSet).subset ?_
  rintro _ ⟨n, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, divisorSignature]
  have hfloor : ⌊r - 1⌋₊ ≤ ⌊2 * r - 2⌋₊ := Nat.floor_mono (by linarith)
  have hceil : 1 ≤ ⌈r - 1⌉₊ := by
    rw [Nat.one_le_ceil_iff]
    linarith
  constructor
  · intro d hd
    rw [mem_lowDivisors] at hd
    exact Finset.mem_Icc.mpr ⟨hd.1, hd.2.1.trans hfloor⟩
  · intro d hd
    rw [mem_midOddDivisors] at hd
    exact Finset.mem_Icc.mpr ⟨hceil.trans hd.2.1, hd.2.2.1⟩

private lemma norm_dirichletChar_eq_one_of_coprime {m d : ℕ} (χ : DirichletCharacter ℂ m)
    (hcop : Nat.Coprime d m) : ‖χ d‖ = 1 := by
  have hne : χ d ≠ 0 := by
    simpa only [Int.cast_natCast] using
      (DirichletCharacter.apply_ne_zero_iff χ (d : ℤ)).mpr (Nat.isCoprime_iff_coprime.mpr hcop)
  have hunit : IsUnit (d : ZMod m) := by
    by_contra hnu
    exact hne (χ.map_nonunit hnu)
  simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one hunit.unit

private lemma dirichletChar_eq_zero_of_not_coprime {m d : ℕ} (χ : DirichletCharacter ℂ m)
    (hncop : ¬ Nat.Coprime d m) : χ d = 0 := by
  simpa only [Int.cast_natCast] using
    (DirichletCharacter.apply_eq_zero_iff χ (d : ℤ)).mpr
      (mt Nat.isCoprime_iff_coprime.mp hncop)

private lemma natDivisorSum_eq_sum_Icc {r : ℝ} {m : ℕ} (χ : DirichletCharacter ℂ m)
    {n : ℕ+} {N : ℕ} (hN : (n : ℕ) ≤ N) :
    natDivisorSum (r : ℂ) χ n =
      ∑ d ∈ Finset.Icc 1 N,
        (((d : ℝ) ^ (-r) : ℝ) : ℂ) * (if d ∣ (n : ℕ) then χ d else 0) := by
  classical
  rw [natDivisorSum_def]
  have hdiv : (n : ℕ).divisors = (Finset.Icc 1 N).filter (· ∣ (n : ℕ)) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd n.pos
      exact ⟨⟨hpos, (Nat.le_of_dvd n.pos hdvd).trans hN⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, n.ne_zero⟩
  rw [hdiv, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcast : ((d : ℝ) : ℂ) ^ (-(r : ℂ)) = (((d : ℝ) ^ (-r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg d)]
  rw [hcast]
  split_ifs
  · rfl
  · simp only [mul_zero]

private lemma natDivisorSum_sub_eq_sum_Icc {r : ℝ} {m : ℕ} (χ : DirichletCharacter ℂ m)
    (x y : ℕ+) :
    natDivisorSum (r : ℂ) χ x - natDivisorSum (r : ℂ) χ y =
      ∑ d ∈ Finset.Icc 1 (max (x : ℕ) (y : ℕ)),
        (((d : ℝ) ^ (-r) : ℝ) : ℂ) *
          ((if d ∣ (x : ℕ) then χ d else 0) - (if d ∣ (y : ℕ) then χ d else 0)) := by
  rw [natDivisorSum_eq_sum_Icc χ (le_max_left (x : ℕ) (y : ℕ)),
    natDivisorSum_eq_sum_Icc χ (le_max_right (x : ℕ) (y : ℕ)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

private lemma re_div_coeff_ge_neg_one {θ : ℂ} (hθ : ‖θ‖ = 1) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    -1 ≤ (c / θ).re := by
  have hnorm : ‖c / θ‖ ≤ 1 := by
    rw [norm_div, hθ, div_one]
    exact hc
  have habs : |(c / θ).re| ≤ 1 := (Complex.abs_re_le_norm (c / θ)).trans hnorm
  exact (abs_le.mp habs).1

private lemma disjoint_closure_of_sep {A B : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    Disjoint (closure A) (closure B) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  obtain ⟨a, haA, hza⟩ := Metric.mem_closure_iff.mp hzA (δ / 2) (half_pos hδ)
  obtain ⟨b, hbB, hzb⟩ := Metric.mem_closure_iff.mp hzB (δ / 2) (half_pos hδ)
  have hle := hsep a haA b hbB
  have htri : dist a b ≤ dist z a + dist z b := by
    rw [dist_comm z a]
    exact dist_triangle a z b
  linarith

private lemma re_sub_div_le_dist {a b θ : ℂ} (hθ : ‖θ‖ = 1) :
    ((a - b) / θ).re ≤ dist a b := by
  rw [Complex.dist_eq]
  have hnorm : ‖(a - b) / θ‖ = ‖a - b‖ := by
    rw [norm_div, hθ, div_one]
  exact hnorm ▸ Complex.re_le_norm _

private lemma sum_Icc_split_at {f : ℕ → ℝ} {d₀ N : ℕ} (hd₀ : 1 ≤ d₀) (hN : d₀ ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, f d =
      (∑ d ∈ Finset.Ico 1 d₀, f d) + f d₀ + ∑ d ∈ Finset.Ioc d₀ N, f d := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 d₀ ∪ insert d₀ (Finset.Ioc d₀ N) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_Ioc]
    omega
  have hdisj1 : Disjoint (Finset.Ico 1 d₀) (insert d₀ (Finset.Ioc d₀ N)) :=
    Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1
      rw [Finset.mem_insert, Finset.mem_Ioc] at h2
      omega
  have hd₀_nmem : d₀ ∉ Finset.Ioc d₀ N := by simp
  rw [hIcc, Finset.sum_union hdisj1, Finset.sum_insert hd₀_nmem]
  ring

private lemma disjoint_closure_of_lowDivisors_diff {r : ℝ} (hr : 3 ≤ r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {x₀ y₀ : ℕ+} {d₀ : ℕ}
    (hd₀_s₁ : d₀ ∈ lowDivisors r m x₀) (hd₀_ns₂ : d₀ ∉ lowDivisors r m y₀)
    (hd₀_min : ∀ d ∈ symmDiff (lowDivisors r m x₀) (lowDivisors r m y₀), d₀ ≤ d) :
    Disjoint
      (closure {z | ∃ n : ℕ+,
        divisorSignature r m n = divisorSignature r m x₀ ∧ natDivisorSum (r : ℂ) χ n = z})
      (closure {z | ∃ n : ℕ+,
        divisorSignature r m n = divisorSignature r m y₀ ∧ natDivisorSum (r : ℂ) χ n = z}) := by
  classical
  have hd₀_props := mem_lowDivisors.mp hd₀_s₁
  have hd₀_pos : 0 < d₀ := hd₀_props.1
  have hd₀_le_floor : d₀ ≤ ⌊r - 1⌋₊ := hd₀_props.2.1
  have hd₀_cop : Nat.Coprime d₀ m := hd₀_props.2.2.2
  have hd₀_le_real : (d₀ : ℝ) ≤ r - 1 :=
    le_trans (Nat.cast_le.mpr hd₀_le_floor) (Nat.floor_le (by linarith))
  let θ : ℂ := χ d₀
  have hθ_norm : ‖θ‖ = 1 := norm_dirichletChar_eq_one_of_coprime χ hd₀_cop
  have hθ_ne : θ ≠ 0 := fun h ↦ by simp [h] at hθ_norm
  let δ : ℝ := (d₀ : ℝ) ^ (-r) - ∑' k : ℕ, ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r)
  have hδ_pos : 0 < δ := sub_pos.mpr (rpow_inv_gt_tsum_tail (by linarith) hd₀_pos hd₀_le_real)
  refine disjoint_closure_of_sep hδ_pos fun a ha b hb ↦ ?_
  rcases ha with ⟨x, hx_sig, rfl⟩
  rcases hb with ⟨y, hy_sig, rfl⟩
  have hx1 : lowDivisors r m x = lowDivisors r m x₀ := congrArg Prod.fst hx_sig
  have hy1 : lowDivisors r m y = lowDivisors r m y₀ := congrArg Prod.fst hy_sig
  have hd₀_x : d₀ ∣ (x : ℕ) := (mem_lowDivisors.mp (hx1 ▸ hd₀_s₁)).2.2.1
  have hd₀_ny : ¬ d₀ ∣ (y : ℕ) := fun hdvd ↦
    hd₀_ns₂ (hy1 ▸ mem_lowDivisors.mpr ⟨hd₀_pos, hd₀_le_floor, hdvd, hd₀_cop⟩)
  let N : ℕ := max (x : ℕ) (y : ℕ)
  have hd₀_N : d₀ ≤ N := (Nat.le_of_dvd x.pos hd₀_x).trans (le_max_left _ _)
  let coeff : ℕ → ℂ := fun d ↦
    (if d ∣ (x : ℕ) then χ d else 0) - (if d ∣ (y : ℕ) then χ d else 0)
  have hdiff : ((natDivisorSum (r : ℂ) χ x - natDivisorSum (r : ℂ) χ y) / θ).re =
      ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-r) * (coeff d / θ).re := by
    rw [natDivisorSum_sub_eq_sum_Icc χ x y, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_div_assoc, Complex.re_ofReal_mul]
  have hsplit := sum_Icc_split_at (f := fun d ↦ (d : ℝ) ^ (-r) * (coeff d / θ).re)
    hd₀_pos hd₀_N
  have hlow : ∑ d ∈ Finset.Ico 1 d₀, (d : ℝ) ^ (-r) * (coeff d / θ).re = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Finset.mem_Ico] at hd
    have hc0 : coeff d = 0 := by
      dsimp only [coeff]
      by_cases hcop : Nat.Coprime d m
      · have hd_nsymm : d ∉ symmDiff (lowDivisors r m x₀) (lowDivisors r m y₀) := fun hmem ↦
          Nat.not_lt_of_ge (hd₀_min d hmem) hd.2
        have hd_iff : d ∈ lowDivisors r m x ↔ d ∈ lowDivisors r m y := by
          rw [hx1, hy1]
          by_contra hneq
          exact hd_nsymm (Finset.mem_symmDiff.mpr (by tauto))
        have hle_fl : d ≤ ⌊r - 1⌋₊ := le_trans (le_of_lt hd.2) hd₀_le_floor
        have hdvd_iff : d ∣ (x : ℕ) ↔ d ∣ (y : ℕ) :=
          ⟨fun hdx ↦ (mem_lowDivisors.mp (hd_iff.mp (mem_lowDivisors.mpr
            ⟨hd.1, hle_fl, hdx, hcop⟩))).2.2.1,
           fun hdy ↦ (mem_lowDivisors.mp (hd_iff.mpr (mem_lowDivisors.mpr
            ⟨hd.1, hle_fl, hdy, hcop⟩))).2.2.1⟩
        by_cases hdx : d ∣ (x : ℕ)
        · have hdy : d ∣ (y : ℕ) := hdvd_iff.mp hdx
          simp only [hdx, hdy, ↓reduceIte, sub_self]
        · have hdy : ¬ d ∣ (y : ℕ) := mt hdvd_iff.mpr hdx
          simp only [hdx, hdy, ↓reduceIte, sub_self]
      · have hzero := dirichletChar_eq_zero_of_not_coprime χ hcop
        simp only [hzero, ite_self, sub_self]
    rw [hc0, zero_div, Complex.zero_re, mul_zero]
  have hmid : (d₀ : ℝ) ^ (-r) * (coeff d₀ / θ).re = (d₀ : ℝ) ^ (-r) := by
    have hc : coeff d₀ = θ := by
      dsimp only [coeff, θ]
      simp only [hd₀_x, hd₀_ny, ↓reduceIte, sub_zero]
    rw [hc, div_self hθ_ne, Complex.one_re, mul_one]
  have htail_ge : -(∑' k : ℕ, ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r)) ≤
      ∑ d ∈ Finset.Ioc d₀ N, (d : ℝ) ^ (-r) * (coeff d / θ).re := by
    have hpoint : ∀ d ∈ Finset.Ioc d₀ N, -((d : ℝ) ^ (-r)) ≤
        (d : ℝ) ^ (-r) * (coeff d / θ).re := by
      intro d _
      have hnorm_c : ‖coeff d‖ ≤ 1 := by
        dsimp only [coeff]
        split_ifs
        · simp only [sub_self, norm_zero, zero_le_one]
        · rw [sub_zero]
          exact DirichletCharacter.norm_le_one χ d
        · rw [zero_sub, norm_neg]
          exact DirichletCharacter.norm_le_one χ d
        · simp only [sub_self, norm_zero, zero_le_one]
      have hre := re_div_coeff_ge_neg_one hθ_norm (coeff d) hnorm_c
      have hnonneg : 0 ≤ (d : ℝ) ^ (-r) := Real.rpow_nonneg (Nat.cast_nonneg d) _
      nlinarith
    have hsum1 : -(∑ d ∈ Finset.Ioc d₀ N, (d : ℝ) ^ (-r)) ≤
        ∑ d ∈ Finset.Ioc d₀ N, (d : ℝ) ^ (-r) * (coeff d / θ).re := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hpoint
    have hsub : Finset.Ioc d₀ N = (Finset.range (N - d₀)).image (fun k ↦ d₀ + 1 + k) := by
      ext d
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨d - (d₀ + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    have hinj : ∀ a ∈ Finset.range (N - d₀), ∀ b ∈ Finset.range (N - d₀),
        d₀ + 1 + a = d₀ + 1 + b → a = b := fun a _ b _ hab ↦ by omega
    have hsum2 : ∑ d ∈ Finset.Ioc d₀ N, (d : ℝ) ^ (-r) ≤
        ∑' k : ℕ, ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r) := by
      rw [hsub, Finset.sum_image hinj]
      exact (summable_rpow_inv_tail (by linarith) d₀).sum_le_tsum (Finset.range (N - d₀))
        fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hre_ge : δ ≤ ((natDivisorSum (r : ℂ) χ x - natDivisorSum (r : ℂ) χ y) / θ).re := by
    rw [hdiff, hsplit, hlow, zero_add, hmid]
    dsimp only [δ]
    linarith
  exact hre_ge.trans (re_sub_div_le_dist hθ_norm)

private lemma disjoint_closure_of_lowDivisors_ne {r : ℝ} (hr : 3 ≤ r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {s₁ s₂ : Finset ℕ × Finset ℕ}
    (hs₁ : ∃ x : ℕ+, divisorSignature r m x = s₁)
    (hs₂ : ∃ y : ℕ+, divisorSignature r m y = s₂) (hne : s₁.1 ≠ s₂.1) :
    Disjoint
      (closure {z | ∃ n : ℕ+, divisorSignature r m n = s₁ ∧ natDivisorSum (r : ℂ) χ n = z})
      (closure {z | ∃ n : ℕ+, divisorSignature r m n = s₂ ∧ natDivisorSum (r : ℂ) χ n = z}) := by
  classical
  obtain ⟨x₀, rfl⟩ := hs₁
  obtain ⟨y₀, rfl⟩ := hs₂
  dsimp only [divisorSignature] at hne ⊢
  have hsymm_ne : (symmDiff (lowDivisors r m x₀) (lowDivisors r m y₀)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne (symmDiff_eq_bot.mp h)
  let d₀ : ℕ := (symmDiff (lowDivisors r m x₀) (lowDivisors r m y₀)).min' hsymm_ne
  have hd₀_mem : d₀ ∈ symmDiff (lowDivisors r m x₀) (lowDivisors r m y₀) :=
    Finset.min'_mem _ hsymm_ne
  have hd₀_min : ∀ d ∈ symmDiff (lowDivisors r m x₀) (lowDivisors r m y₀), d₀ ≤ d :=
    fun d hd ↦ Finset.min'_le _ d hd
  rcases Finset.mem_symmDiff.mp hd₀_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact disjoint_closure_of_lowDivisors_diff hr χ h1 h2 hd₀_min
  · have hd₀_min' : ∀ d ∈ symmDiff (lowDivisors r m y₀) (lowDivisors r m x₀), d₀ ≤ d :=
      fun d hd ↦ hd₀_min d (by rwa [symmDiff_comm])
    exact (disjoint_closure_of_lowDivisors_diff hr χ h1 h2 hd₀_min').symm

private lemma disjoint_closure_of_midOddDivisors_diff {r : ℝ} (hr : 3 ≤ r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {x₀ y₀ : ℕ+} {d₀ : ℕ}
    (heq : lowDivisors r m x₀ = lowDivisors r m y₀)
    (hd₀_s₁ : d₀ ∈ midOddDivisors r m x₀) (hd₀_ns₂ : d₀ ∉ midOddDivisors r m y₀)
    (hd₀_min : ∀ d ∈ symmDiff (midOddDivisors r m x₀) (midOddDivisors r m y₀), d₀ ≤ d) :
    Disjoint
      (closure {z | ∃ n : ℕ+,
        divisorSignature r m n = divisorSignature r m x₀ ∧ natDivisorSum (r : ℂ) χ n = z})
      (closure {z | ∃ n : ℕ+,
        divisorSignature r m n = divisorSignature r m y₀ ∧ natDivisorSum (r : ℂ) χ n = z}) := by
  classical
  have hd₀_props := mem_midOddDivisors.mp hd₀_s₁
  have h2_nx₀ : 2 ∉ lowDivisors r m x₀ := hd₀_props.1
  have h2_ny₀ : 2 ∉ lowDivisors r m y₀ := heq ▸ h2_nx₀
  have hd₀_ge_ceil : ⌈r - 1⌉₊ ≤ d₀ := hd₀_props.2.1
  have hd₀_le_floor : d₀ ≤ ⌊2 * r - 2⌋₊ := hd₀_props.2.2.1
  have hd₀_cop2m : Nat.Coprime d₀ (2 * m) := hd₀_props.2.2.2.2
  have hd₀_cop2 : Nat.Coprime d₀ 2 := hd₀_cop2m.coprime_dvd_right (dvd_mul_right 2 m)
  have hd₀_copm : Nat.Coprime d₀ m := hd₀_cop2m.coprime_dvd_right (dvd_mul_left m 2)
  have hd₀_odd : Odd d₀ := Nat.coprime_two_right.mp hd₀_cop2
  have hd₀_pos : 0 < d₀ := Nat.lt_of_lt_of_le (by
    rw [Nat.lt_iff_add_one_le, zero_add, Nat.one_le_ceil_iff]
    linarith) hd₀_ge_ceil
  have hd₀_le_real : (d₀ : ℝ) ≤ 2 * r - 2 :=
    le_trans (Nat.cast_le.mpr hd₀_le_floor) (Nat.floor_le (by linarith))
  let θ : ℂ := χ d₀
  have hθ_norm : ‖θ‖ = 1 := norm_dirichletChar_eq_one_of_coprime χ hd₀_copm
  have hθ_ne : θ ≠ 0 := fun h ↦ by simp [h] at hθ_norm
  let δ : ℝ := (d₀ : ℝ) ^ (-r) - ∑' k : ℕ, ((d₀ + 2 + 2 * k : ℕ) : ℝ) ^ (-r)
  have hδ_pos : 0 < δ :=
    sub_pos.mpr (odd_rpow_inv_gt_tsum_tail (by linarith) hd₀_pos hd₀_odd hd₀_le_real)
  refine disjoint_closure_of_sep hδ_pos fun a ha b hb ↦ ?_
  rcases ha with ⟨x, hx_sig, rfl⟩
  rcases hb with ⟨y, hy_sig, rfl⟩
  have hx1 : lowDivisors r m x = lowDivisors r m x₀ := congrArg Prod.fst hx_sig
  have hx2 : midOddDivisors r m x = midOddDivisors r m x₀ := congrArg Prod.snd hx_sig
  have hy1 : lowDivisors r m y = lowDivisors r m y₀ := congrArg Prod.fst hy_sig
  have hy2 : midOddDivisors r m y = midOddDivisors r m y₀ := congrArg Prod.snd hy_sig
  have h2_nx : 2 ∉ lowDivisors r m x := hx1 ▸ h2_nx₀
  have h2_ny : 2 ∉ lowDivisors r m y := hy1 ▸ h2_ny₀
  have hd₀_x : d₀ ∣ (x : ℕ) := (mem_midOddDivisors.mp (hx2 ▸ hd₀_s₁)).2.2.2.1
  have hd₀_ny : ¬ d₀ ∣ (y : ℕ) := fun hdvd ↦
    hd₀_ns₂ (hy2 ▸ mem_midOddDivisors.mpr
      ⟨h2_ny, hd₀_ge_ceil, hd₀_le_floor, hdvd, hd₀_cop2m⟩)
  let N : ℕ := max (x : ℕ) (y : ℕ)
  have hd₀_N : d₀ ≤ N := (Nat.le_of_dvd x.pos hd₀_x).trans (le_max_left _ _)
  let coeff : ℕ → ℂ := fun d ↦
    (if d ∣ (x : ℕ) then χ d else 0) - (if d ∣ (y : ℕ) then χ d else 0)
  have heven_zero : ∀ d : ℕ, Even d → coeff d = 0 := by
    intro d hd_even
    dsimp only [coeff]
    by_cases h2m : 2 ∣ m
    · have hncop : ¬ Nat.Coprime d m := fun hcop ↦ by
        have h2d : 2 ∣ d := even_iff_two_dvd.mp hd_even
        have hg : 2 ∣ Nat.gcd d m := Nat.dvd_gcd h2d h2m
        rw [hcop.gcd_eq_one] at hg
        omega
      have hzero := dirichletChar_eq_zero_of_not_coprime χ hncop
      simp only [hzero, ite_self, sub_self]
    · have h2cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr h2m
      have h2le : 2 ≤ ⌊r - 1⌋₊ := Nat.le_floor (by norm_num; linarith)
      have h2nx : ¬ 2 ∣ (x : ℕ) := fun hdvd ↦
        h2_nx (mem_lowDivisors.mpr ⟨by omega, h2le, hdvd, h2cop⟩)
      have h2ny : ¬ 2 ∣ (y : ℕ) := fun hdvd ↦
        h2_ny (mem_lowDivisors.mpr ⟨by omega, h2le, hdvd, h2cop⟩)
      have h2d : 2 ∣ d := even_iff_two_dvd.mp hd_even
      have hndx : ¬ d ∣ (x : ℕ) := fun h ↦ h2nx (h2d.trans h)
      have hndy : ¬ d ∣ (y : ℕ) := fun h ↦ h2ny (h2d.trans h)
      simp only [hndx, hndy, ↓reduceIte, sub_self]
  have hdiff : ((natDivisorSum (r : ℂ) χ x - natDivisorSum (r : ℂ) χ y) / θ).re =
      ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-r) * (coeff d / θ).re := by
    rw [natDivisorSum_sub_eq_sum_Icc χ x y, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_div_assoc, Complex.re_ofReal_mul]
  have hsplit := sum_Icc_split_at (f := fun d ↦ (d : ℝ) ^ (-r) * (coeff d / θ).re)
    hd₀_pos hd₀_N
  have hlow : ∑ d ∈ Finset.Ico 1 d₀, (d : ℝ) ^ (-r) * (coeff d / θ).re = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Finset.mem_Ico] at hd
    have hc0 : coeff d = 0 := by
      by_cases hd_even : Even d
      · exact heven_zero d hd_even
      · have hd_odd : Odd d := Nat.not_even_iff_odd.mp hd_even
        by_cases hcop : Nat.Coprime d m
        · have hd_cop2 : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hd_odd
          have hd_cop2m : Nat.Coprime d (2 * m) := Nat.Coprime.mul_right hd_cop2 hcop
          have hdvd_iff : d ∣ (x : ℕ) ↔ d ∣ (y : ℕ) := by
            by_cases hle : d ≤ ⌊r - 1⌋₊
            · have hmem_iff : d ∈ lowDivisors r m x ↔ d ∈ lowDivisors r m y := by
                rw [hx1, hy1, heq]
              exact ⟨fun hdx ↦ (mem_lowDivisors.mp (hmem_iff.mp (mem_lowDivisors.mpr
                ⟨hd.1, hle, hdx, hcop⟩))).2.2.1,
               fun hdy ↦ (mem_lowDivisors.mp (hmem_iff.mpr (mem_lowDivisors.mpr
                ⟨hd.1, hle, hdy, hcop⟩))).2.2.1⟩
            · have hgt : ⌊r - 1⌋₊ < d := Nat.lt_of_not_ge hle
              have hreal_gt : r - 1 < (d : ℝ) := by
                have h1 : r - 1 < (⌊r - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (r - 1)
                have h2 : ((⌊r - 1⌋₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hgt
                push_cast at h2
                linarith
              have hceil_le : ⌈r - 1⌉₊ ≤ d := Nat.ceil_le.mpr hreal_gt.le
              have hle_fl2 : d ≤ ⌊2 * r - 2⌋₊ := (le_of_lt hd.2).trans hd₀_le_floor
              have hnsymm : d ∉ symmDiff (midOddDivisors r m x₀) (midOddDivisors r m y₀) :=
                fun hmem ↦ Nat.not_lt_of_ge (hd₀_min d hmem) hd.2
              have hmem_iff : d ∈ midOddDivisors r m x ↔ d ∈ midOddDivisors r m y := by
                rw [hx2, hy2]
                by_contra hneq
                exact hnsymm (Finset.mem_symmDiff.mpr (by tauto))
              exact ⟨fun hdx ↦ (mem_midOddDivisors.mp (hmem_iff.mp (mem_midOddDivisors.mpr
                ⟨h2_nx, hceil_le, hle_fl2, hdx, hd_cop2m⟩))).2.2.2.1,
               fun hdy ↦ (mem_midOddDivisors.mp (hmem_iff.mpr (mem_midOddDivisors.mpr
                ⟨h2_ny, hceil_le, hle_fl2, hdy, hd_cop2m⟩))).2.2.2.1⟩
          dsimp only [coeff]
          by_cases hdx : d ∣ (x : ℕ)
          · have hdy : d ∣ (y : ℕ) := hdvd_iff.mp hdx
            simp only [hdx, hdy, ↓reduceIte, sub_self]
          · have hdy : ¬ d ∣ (y : ℕ) := mt hdvd_iff.mpr hdx
            simp only [hdx, hdy, ↓reduceIte, sub_self]
        · dsimp only [coeff]
          have hzero := dirichletChar_eq_zero_of_not_coprime χ hcop
          simp only [hzero, ite_self, sub_self]
    rw [hc0, zero_div, Complex.zero_re, mul_zero]
  have hmid : (d₀ : ℝ) ^ (-r) * (coeff d₀ / θ).re = (d₀ : ℝ) ^ (-r) := by
    have hc : coeff d₀ = θ := by
      dsimp only [coeff, θ]
      simp only [hd₀_x, hd₀_ny, ↓reduceIte, sub_zero]
    rw [hc, div_self hθ_ne, Complex.one_re, mul_one]
  have htail_ge : -(∑' k : ℕ, ((d₀ + 2 + 2 * k : ℕ) : ℝ) ^ (-r)) ≤
      ∑ d ∈ Finset.Ioc d₀ N, (d : ℝ) ^ (-r) * (coeff d / θ).re := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc d₀ N) Odd]
    have heven_tail :
        ∑ d ∈ (Finset.Ioc d₀ N).filter (fun d ↦ ¬ Odd d),
          (d : ℝ) ^ (-r) * (coeff d / θ).re = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      rw [heven_zero d (Nat.not_odd_iff_even.mp hd.2), zero_div, Complex.zero_re, mul_zero]
    rw [heven_tail, add_zero]
    have hpoint : ∀ d ∈ (Finset.Ioc d₀ N).filter Odd,
        -((d : ℝ) ^ (-r)) ≤ (d : ℝ) ^ (-r) * (coeff d / θ).re := by
      intro d _
      have hnorm_c : ‖coeff d‖ ≤ 1 := by
        dsimp only [coeff]
        split_ifs
        · simp only [sub_self, norm_zero, zero_le_one]
        · rw [sub_zero]
          exact DirichletCharacter.norm_le_one χ d
        · rw [zero_sub, norm_neg]
          exact DirichletCharacter.norm_le_one χ d
        · simp only [sub_self, norm_zero, zero_le_one]
      have hre := re_div_coeff_ge_neg_one hθ_norm (coeff d) hnorm_c
      have hnonneg : 0 ≤ (d : ℝ) ^ (-r) := Real.rpow_nonneg (Nat.cast_nonneg d) _
      nlinarith
    have hsum1 : -(∑ d ∈ (Finset.Ioc d₀ N).filter Odd, (d : ℝ) ^ (-r)) ≤
        ∑ d ∈ (Finset.Ioc d₀ N).filter Odd, (d : ℝ) ^ (-r) * (coeff d / θ).re := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hpoint
    have hsub : (Finset.Ioc d₀ N).filter Odd ⊆
        (Finset.range N).image (fun k ↦ d₀ + 2 + 2 * k) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Ioc] at hd
      rw [Finset.mem_image]
      rcases hd₀_odd with ⟨m₀, hm₀⟩
      rcases hd.2 with ⟨j, hj⟩
      refine ⟨(d - (d₀ + 2)) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
        d₀ + 2 + 2 * a = d₀ + 2 + 2 * b → a = b := fun a _ b _ hab ↦ by omega
    have hsum2 : ∑ d ∈ (Finset.Ioc d₀ N).filter Odd, (d : ℝ) ^ (-r) ≤
        ∑' k : ℕ, ((d₀ + 2 + 2 * k : ℕ) : ℝ) ^ (-r) := by
      calc ∑ d ∈ (Finset.Ioc d₀ N).filter Odd, (d : ℝ) ^ (-r)
          ≤ ∑ d ∈ (Finset.range N).image (fun k ↦ d₀ + 2 + 2 * k), (d : ℝ) ^ (-r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg d) _
        _ = ∑ k ∈ Finset.range N, ((d₀ + 2 + 2 * k : ℕ) : ℝ) ^ (-r) := Finset.sum_image hinj
        _ ≤ ∑' k : ℕ, ((d₀ + 2 + 2 * k : ℕ) : ℝ) ^ (-r) :=
            (summable_odd_rpow_inv_tail (by linarith) d₀).sum_le_tsum (Finset.range N)
              fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hre_ge : δ ≤ ((natDivisorSum (r : ℂ) χ x - natDivisorSum (r : ℂ) χ y) / θ).re := by
    rw [hdiff, hsplit, hlow, zero_add, hmid]
    dsimp only [δ]
    linarith
  exact hre_ge.trans (re_sub_div_le_dist hθ_norm)

private lemma disjoint_closure_of_midOddDivisors_ne {r : ℝ} (hr : 3 ≤ r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {s₁ s₂ : Finset ℕ × Finset ℕ}
    (hs₁ : ∃ x : ℕ+, divisorSignature r m x = s₁)
    (hs₂ : ∃ y : ℕ+, divisorSignature r m y = s₂) (heq : s₁.1 = s₂.1) (hne : s₁.2 ≠ s₂.2) :
    Disjoint
      (closure {z | ∃ n : ℕ+, divisorSignature r m n = s₁ ∧ natDivisorSum (r : ℂ) χ n = z})
      (closure {z | ∃ n : ℕ+, divisorSignature r m n = s₂ ∧ natDivisorSum (r : ℂ) χ n = z}) := by
  classical
  obtain ⟨x₀, rfl⟩ := hs₁
  obtain ⟨y₀, rfl⟩ := hs₂
  dsimp only [divisorSignature] at heq hne ⊢
  have hsymm_ne : (symmDiff (midOddDivisors r m x₀) (midOddDivisors r m y₀)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne (symmDiff_eq_bot.mp h)
  let d₀ : ℕ := (symmDiff (midOddDivisors r m x₀) (midOddDivisors r m y₀)).min' hsymm_ne
  have hd₀_mem : d₀ ∈ symmDiff (midOddDivisors r m x₀) (midOddDivisors r m y₀) :=
    Finset.min'_mem _ hsymm_ne
  have hd₀_min : ∀ d ∈ symmDiff (midOddDivisors r m x₀) (midOddDivisors r m y₀), d₀ ≤ d :=
    fun d hd ↦ Finset.min'_le _ d hd
  rcases Finset.mem_symmDiff.mp hd₀_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact disjoint_closure_of_midOddDivisors_diff hr χ heq h1 h2 hd₀_min
  · have hd₀_min' : ∀ d ∈ symmDiff (midOddDivisors r m y₀) (midOddDivisors r m x₀), d₀ ≤ d :=
      fun d hd ↦ hd₀_min d (by rwa [symmDiff_comm])
    exact (disjoint_closure_of_midOddDivisors_diff hr χ heq.symm h1 h2 hd₀_min').symm

/-! ### Main lower bound over `ℚ` -/

/-- For `r \ge 3` and any Dirichlet character `\chi` of modulus `m`, the connected component
count `C_{r,\Q,\chi}` is at least `2^{\pi_m(2r - 2) - \delta_m}`, where `\delta_m = 0` if `m` is
even and `\delta_m = 1` otherwise. -/
theorem two_pow_primeCountingCoprime_le_connectedComponentCount_rat
    {r : ℝ} (hr : 3 ≤ r) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ((2 ^ (primeCountingCoprime m (2 * r - 2) - if Even m then 0 else 1) : ℕ) : ℕ∞) ≤
      connectedComponentCount (r : ℂ) ℚ χ := by
  classical
  rw [connectedComponentCount_rat]
  let ι : Type := Set.range (divisorSignature r m)
  have hι_fin : Finite ι := (finite_range_divisorSignature hr m).to_subtype
  let U : ι → Set ℂ := fun i ↦
    {z | ∃ n : ℕ+, divisorSignature r m n = i.1 ∧ natDivisorSum (r : ℂ) χ n = z}
  have hcov : Set.range (natDivisorSum (r : ℂ) χ) = ⋃ i : ι, U i := by
    ext z
    simp only [Set.mem_range, Set.mem_iUnion, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨⟨divisorSignature r m n, n, rfl⟩, n, rfl, rfl⟩
    · rintro ⟨_, n, _, rfl⟩
      exact ⟨n, rfl⟩
  have hne : ∀ i : ι, (U i).Nonempty := by
    rintro ⟨s, ⟨n, rfl⟩⟩
    exact ⟨natDivisorSum (r : ℂ) χ n, n, rfl, rfl⟩
  have hdisj : Pairwise fun i j : ι ↦ Disjoint (closure (U i)) (closure (U j)) := by
    intro i j hij
    have hval_ne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    by_cases h1 : i.1.1 = j.1.1
    · have h2 : i.1.2 ≠ j.1.2 := fun h2eq ↦ hval_ne (Prod.ext h1 h2eq)
      exact disjoint_closure_of_midOddDivisors_ne hr χ i.2 j.2 h1 h2
    · exact disjoint_closure_of_lowDivisors_ne hr χ i.2 j.2 h1
  have hpart := @enatCard_connectedComponents_ge_of_finite_partition ℂ _
    (Set.range (natDivisorSum (r : ℂ) χ)) ι hι_fin U hcov hne hdisj
  let P : Finset ℕ :=
    (Finset.Icc 1 ⌊2 * r - 2⌋₊).filter (fun p ↦ Nat.Prime p ∧ ¬ p ∣ m ∧ p ≠ 2)
  have hP_card : P.card = primeCountingCoprime m (2 * r - 2) - if Even m then 0 else 1 := by
    let Q : Finset ℕ := (Finset.Icc 1 ⌊2 * r - 2⌋₊).filter (fun p ↦ Nat.Prime p ∧ ¬ p ∣ m)
    have hPQ : P = Q.erase 2 := by
      ext p
      simp only [P, Q, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, ne_eq]
      tauto
    have hQ_card : Q.card = primeCountingCoprime m (2 * r - 2) :=
      (primeCountingCoprime_def m (2 * r - 2)).symm
    rw [hPQ, ← hQ_card]
    split_ifs with hm
    · have h2nQ : 2 ∉ Q := by
        simp only [Q, Finset.mem_filter, not_and]
        intro _ _ hnd
        exact hnd (even_iff_two_dvd.mp hm)
      rw [Nat.sub_zero, Finset.erase_eq_of_notMem h2nQ]
    · have h2Q : 2 ∈ Q := by
        simp only [Q, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two, ?_⟩
        exact mt even_iff_two_dvd.mpr hm
      rw [Finset.card_erase_of_mem h2Q]
  let nOf : P.powerset → ℕ+ := fun S ↦
    ⟨∏ p ∈ S.1, p, Finset.prod_pos fun p hp ↦
      ((Finset.mem_filter.mp (Finset.mem_powerset.mp S.2 hp)).2.1).pos⟩
  let f : P.powerset → ι := fun S ↦ ⟨divisorSignature r m (nOf S), ⟨nOf S, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro S₁ S₂ hfeq
    have hsig : divisorSignature r m (nOf S₁) = divisorSignature r m (nOf S₂) :=
      congrArg Subtype.val hfeq
    have hrecover : ∀ S : P.powerset,
        S.1 = P.filter (fun p ↦ p ∈ lowDivisors r m (nOf S) ∪ midOddDivisors r m (nOf S)) := by
      intro S
      have h2_nmem : 2 ∉ lowDivisors r m (nOf S) := by
        intro h2
        rw [mem_lowDivisors] at h2
        have h2dvd : 2 ∣ ∏ p ∈ S.1, p := h2.2.2.1
        obtain ⟨q, hqS, h2q⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h2dvd
        have hqP := Finset.mem_filter.mp (Finset.mem_powerset.mp S.2 hqS)
        have h2eq : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP.2.1).mp h2q
        exact hqP.2.2.2 h2eq.symm
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hpS
        have hpP := Finset.mem_powerset.mp S.2 hpS
        have hp_info := Finset.mem_filter.mp hpP
        have hp_icc := Finset.mem_Icc.mp hp_info.1
        have hp_prime : Nat.Prime p := hp_info.2.1
        have hp_ndvd : ¬ p ∣ m := hp_info.2.2.1
        have hp_ne2 : p ≠ 2 := hp_info.2.2.2
        have hp_copm : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hp_ndvd
        have hp_cop2 : Nat.Coprime p 2 := hp_prime.coprime_iff_not_dvd.mpr fun h ↦
          hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp_prime.ne_one)
        have hp_cop2m : Nat.Coprime p (2 * m) := Nat.Coprime.mul_right hp_cop2 hp_copm
        have hp_dvd : p ∣ (nOf S : ℕ) := Finset.dvd_prod_of_mem _ hpS
        refine ⟨hpP, ?_⟩
        by_cases hle : p ≤ ⌊r - 1⌋₊
        · exact Or.inl (mem_lowDivisors.mpr ⟨hp_icc.1, hle, hp_dvd, hp_copm⟩)
        · have hgt : ⌊r - 1⌋₊ < p := Nat.lt_of_not_ge hle
          have hreal_gt : r - 1 < (p : ℝ) := by
            have h1 : r - 1 < (⌊r - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (r - 1)
            have h2 : ((⌊r - 1⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hgt
            push_cast at h2
            linarith
          have hceil : ⌈r - 1⌉₊ ≤ p := Nat.ceil_le.mpr hreal_gt.le
          exact Or.inr (mem_midOddDivisors.mpr ⟨h2_nmem, hceil, hp_icc.2, hp_dvd, hp_cop2m⟩)
      · rintro ⟨hpP, hmem⟩
        have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hpP).2.1
        have hp_dvd : p ∣ (nOf S : ℕ) := by
          rcases hmem with h1 | h2
          · exact (mem_lowDivisors.mp h1).2.2.1
          · exact (mem_midOddDivisors.mp h2).2.2.2.1
        obtain ⟨q, hqS, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff id).mp hp_dvd
        have hq_prime : Nat.Prime q :=
          (Finset.mem_filter.mp (Finset.mem_powerset.mp S.2 hqS)).2.1
        have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
        exact hp_eq_q ▸ hqS
    apply Subtype.ext
    rw [hrecover S₁, hrecover S₂]
    have h1 : lowDivisors r m (nOf S₁) = lowDivisors r m (nOf S₂) := congrArg Prod.fst hsig
    have h2 : midOddDivisors r m (nOf S₁) = midOddDivisors r m (nOf S₂) := congrArg Prod.snd hsig
    rw [h1, h2]
  have hcard : ((2 ^ P.card : ℕ) : ℕ∞) ≤ (Nat.card ι : ℕ∞) := by
    have hle := ENat.card_le_card_of_injective hf_inj
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_coe, Finset.card_powerset,
      ENat.card_eq_coe_natCard] using hle
  rw [← hP_card]
  exact le_trans hcard hpart

end Papers.arxiv_2605_26482
