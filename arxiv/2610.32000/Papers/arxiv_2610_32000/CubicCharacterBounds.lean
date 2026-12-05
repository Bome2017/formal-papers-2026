module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonbin Kim, "Polychromatic blocks and
   explicit lower bounds for multicolour van der Waerden numbers", arXiv:2610.32000v1,
   https://arxiv.org/abs/2610.32000v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32000.CubicWindowBounds

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Bounds for the Largest Cubic Polychromatic Prime `q_3(k)`

Formalization of the asymptotic conclusion `k^{4 - ε} ≪ q_3(k) < k^2 4^k` of Proposition
`\label{prop:cubic}` from Section 6 of Seonbin Kim, *Polychromatic blocks and explicit lower bounds
for multicolour van der Waerden numbers* (`main.tex`).

## Main declarations

- `IsCubicPolychromaticPrime`, `isCubicPolychromaticPrime_def`, `isCubicPolychromaticPrime_iff`
- `IsCubicPolychromaticPrimeWithZero`, `isCubicPolychromaticPrimeWithZero_def`
- `largestCubicPolychromaticPrime`, `largestCubicPolychromaticPrime_def`
- `largestCubicPolychromaticPrimeWithZero`, `largestCubicPolychromaticPrimeWithZero_def`
- `largestCubicPolychromaticPrime_lt`, `largestCubicPolychromaticPrime_mem`
- `exists_prime_mod_three_in_half_Ioc`, `eventually_half_rpow_le_largestCubicPolychromaticPrime`
- `rpow_isBigO_largestCubicPolychromaticPrime`,
  `rpow_isBigO_largestCubicPolychromaticPrimeWithZero`
- `nonvacuity_cubic_mod_seven_bounds`, `cubic_ninety_seven_le_largest`

## Source correspondence

`main.tex`, Section 6 (`\label{prop:cubic}`):
- Asymptotics `k^{4 - \varepsilon} \ll q_3(k) < k^2 4^k`:
  `rpow_isBigO_largestCubicPolychromaticPrime` and
  `rpow_isBigO_largestCubicPolychromaticPrimeWithZero`.
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2610_32000

/-! ### 1. Asymptotic bounds for the largest cubic polychromatic prime `q_3(k)` -/

/-- Predicate asserting that `q` is a prime with `3 ∣ q - 1` whose cubic-residue colouring (with
`m(0) = 0`) is `k`-polychromatic. -/
@[expose] def IsCubicPolychromaticPrime (k q : ℕ) : Prop :=
  ∃ (hq : q.Prime) (h3 : 3 ∣ q - 1) (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g),
    let _ : Fact q.Prime := ⟨hq⟩
    IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id 0)

/-- Definitional equality for `IsCubicPolychromaticPrime`. -/
theorem isCubicPolychromaticPrime_def (k q : ℕ) :
    IsCubicPolychromaticPrime k q =
      (∃ (hq : q.Prime) (h3 : 3 ∣ q - 1) (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g),
        let _ : Fact q.Prime := ⟨hq⟩
        IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id 0)) := rfl

/-- Characterization of `IsCubicPolychromaticPrime` using `q ≡ 1 [MOD 3]`. -/
@[simp] theorem isCubicPolychromaticPrime_iff (k q : ℕ) :
    IsCubicPolychromaticPrime k q ↔
      q.Prime ∧ q ≡ 1 [MOD 3] ∧ ∀ [Fact q.Prime] (h3 : 3 ∣ q - 1) (g : (ZMod q)ˣ)
        (hg : ∀ x, x ∈ Subgroup.zpowers g),
        IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id 0) := by
  refine ⟨fun ⟨hq, h3, g, hg, hm⟩ ↦ ⟨hq, (prime_modEq_one_three_iff_dvd hq).mpr h3, ?_⟩,
    fun ⟨hq, hmod, hall⟩ ↦ ?_⟩
  · intro _ h3' g' hg'
    let _ : Fact q.Prime := ⟨hq⟩
    exact (isKPolychromatic_cubic_iff_forall_primRoot h3').mp ⟨g, hg, hm⟩ g' hg'
  · let _ : Fact q.Prime := ⟨hq⟩
    have h3 := (prime_modEq_one_three_iff_dvd hq).mp hmod
    obtain ⟨g, hg⟩ := exists_primitive_root_zmod_prime q
    exact ⟨hq, h3, g, hg, hall h3 g hg⟩

/-- Variant of `IsCubicPolychromaticPrime` allowing a specified colour `z = m(0)`. -/
@[expose] def IsCubicPolychromaticPrimeWithZero (z : Fin 3) (k q : ℕ) : Prop :=
  ∃ (hq : q.Prime) (h3 : 3 ∣ q - 1) (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g),
    let _ : Fact q.Prime := ⟨hq⟩
    IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id z)

/-- Definitional equality for `IsCubicPolychromaticPrimeWithZero`. -/
theorem isCubicPolychromaticPrimeWithZero_def (z : Fin 3) (k q : ℕ) :
    IsCubicPolychromaticPrimeWithZero z k q =
      (∃ (hq : q.Prime) (h3 : 3 ∣ q - 1) (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g),
        let _ : Fact q.Prime := ⟨hq⟩
        IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id z)) := rfl

/-- The largest prime `q_3(k)` for which the cubic-residue colouring (`m(0) = 0`) is
`k`-polychromatic (defaulting to `0` when no such prime exists). -/
@[expose] noncomputable def largestCubicPolychromaticPrime (k : ℕ) : ℕ :=
  sSup {q : ℕ | IsCubicPolychromaticPrime k q}

/-- Definitional formula for `largestCubicPolychromaticPrime`. -/
theorem largestCubicPolychromaticPrime_def (k : ℕ) :
    largestCubicPolychromaticPrime k = sSup {q : ℕ | IsCubicPolychromaticPrime k q} := rfl

/-- Variant of `largestCubicPolychromaticPrime` with a specified value `m(0) = z`. -/
@[expose] noncomputable def largestCubicPolychromaticPrimeWithZero (z : Fin 3) (k : ℕ) : ℕ :=
  sSup {q : ℕ | IsCubicPolychromaticPrimeWithZero z k q}

/-- Definitional formula for `largestCubicPolychromaticPrimeWithZero`. -/
theorem largestCubicPolychromaticPrimeWithZero_def (z : Fin 3) (k : ℕ) :
    largestCubicPolychromaticPrimeWithZero z k =
      sSup {q : ℕ | IsCubicPolychromaticPrimeWithZero z k q} := rfl

private lemma bddAbove_cubicPolychromatic_set {k : ℕ} :
    BddAbove {q : ℕ | IsCubicPolychromaticPrime k q} := by
  refine ⟨k ^ 2 * 4 ^ k, fun q ⟨hq, h3, g, hg, hm⟩ ↦ ?_⟩
  let _ : Fact q.Prime := ⟨hq⟩
  by_contra hlt
  push Not at hlt
  exact not_isKPolychromatic_cubic_of_le h3 hlt.le g hg 0 hm

private lemma bddAbove_cubicPolychromaticWithZero_set (z : Fin 3) {k : ℕ} :
    BddAbove {q : ℕ | IsCubicPolychromaticPrimeWithZero z k q} := by
  refine ⟨k ^ 2 * 4 ^ k, fun q ⟨hq, h3, g, hg, hm⟩ ↦ ?_⟩
  let _ : Fact q.Prime := ⟨hq⟩
  by_contra hlt
  push Not at hlt
  exact not_isKPolychromatic_cubic_of_le h3 hlt.le g hg z hm

/-- **Upper bound on `q_3(k)`**: for every `k ≥ 1`,
`largestCubicPolychromaticPrime k < k ^ 2 * 4 ^ k`. -/
theorem largestCubicPolychromaticPrime_lt {k : ℕ} (hk : 1 ≤ k) :
    largestCubicPolychromaticPrime k < k ^ 2 * 4 ^ k := by
  rw [largestCubicPolychromaticPrime_def]
  set S : Set ℕ := {q : ℕ | IsCubicPolychromaticPrime k q}
  by_cases hne : S.Nonempty
  · have hmem := Nat.sSup_mem hne bddAbove_cubicPolychromatic_set
    obtain ⟨hq, h3, g, hg, hm⟩ := hmem
    let _ : Fact (sSup S).Prime := ⟨hq⟩
    by_contra hge
    push Not at hge
    exact not_isKPolychromatic_cubic_of_le h3 hge g hg 0 hm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero]
    exact Nat.mul_pos (pow_pos hk 2) (pow_pos (by decide) k)

/-- For every `k ≥ 7`, the set of cubic `k`-polychromatic primes is nonempty (containing `7`), so
`largestCubicPolychromaticPrime k` itself achieves the property. -/
theorem largestCubicPolychromaticPrime_mem {k : ℕ} (hk : 7 ≤ k) :
    IsCubicPolychromaticPrime k (largestCubicPolychromaticPrime k) := by
  have hne : {q : ℕ | IsCubicPolychromaticPrime k q}.Nonempty := by
    refine ⟨7, by decide, ⟨2, rfl⟩, ?_⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    obtain ⟨g, hg⟩ := exists_primitive_root_zmod_prime 7
    refine ⟨g, hg, ?_⟩
    have hm := isKPolychromatic_powerResidue_of_le (q := 7) (e := 3) (k := k) g hg
      (by decide : 3 ∣ 7 - 1) hk 0
    rw [show zmodToFin (Nat.pos_of_dvd_of_pos (by decide : 3 ∣ 7 - 1)
      (Nat.sub_pos_of_lt (Fact.out : (7 : ℕ).Prime).one_lt)) = id from
      funext fun _ ↦ Fin.ext rfl] at hm
    exact hm
  exact Nat.sSup_mem hne bddAbove_cubicPolychromatic_set

/-- Siegel–Walfisz existence of primes `q ≡ 1 [MOD 3]` in `(X / 2, X]` for all sufficiently large
`X`. -/
theorem exists_prime_mod_three_in_half_Ioc :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD 3] ∧ X / 2 < (q : ℝ) ∧ (q : ℝ) ≤ X := by
  obtain ⟨C, hC_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_psiMod 1 one_pos
  have hev1 : ∀ᶠ X : ℝ in atTop, C / Real.log X < 1 / 16 := by
    have h0 : Tendsto (fun X : ℝ ↦ C * (Real.log X)⁻¹) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul Real.tendsto_log_atTop.inv_tendsto_atTop
    rw [mul_zero] at h0
    exact ((tendsto_order.mp h0).2 (1 / 16) (by norm_num)).mono fun X hX ↦ by
      simpa [div_eq_mul_inv] using hX
  have hev2 : ∀ᶠ X : ℝ in atTop, C / Real.log (X / 2) < 1 / 16 := by
    have hdiv2 : Tendsto (fun X : ℝ ↦ X / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun X hX ↦ by linarith⟩
    have h0 : Tendsto (fun X : ℝ ↦ C * (Real.log (X / 2))⁻¹) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_log_atTop.comp hdiv2).inv_tendsto_atTop
    rw [mul_zero] at h0
    exact ((tendsto_order.mp h0).2 (1 / 16) (by norm_num)).mono fun X hX ↦ by
      simpa [div_eq_mul_inv] using hX
  have hev3 : ∀ᶠ X : ℝ in atTop, 2 * Real.sqrt X * Real.log X < X / 16 := by
    have h0 : Tendsto (fun X : ℝ ↦ 2 * (Real.log X / X ^ (1 / 2 : ℝ))) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    rw [mul_zero] at h0
    exact (((tendsto_order.mp h0).2 (1 / 16) (by norm_num)).and (eventually_gt_atTop (0 : ℝ))).mono
      fun X ⟨hX, hX0⟩ ↦ by
        have hmul := mul_lt_mul_of_pos_right hX hX0
        have hsqrt : Real.sqrt X = X / X ^ (1 / 2 : ℝ) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos hX0 _).ne', Real.sqrt_eq_rpow,
            ← Real.rpow_add hX0]; norm_num
        rw [hsqrt]
        linarith [show 2 * (X / X ^ (1 / 2 : ℝ)) * Real.log X =
          2 * (Real.log X / X ^ (1 / 2 : ℝ)) * X by ring]
  have hev4 : ∀ᶠ X : ℝ in atTop, 2 * Real.exp 3 ≤ X := eventually_ge_atTop _
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hev4.and (hev1.and (hev2.and hev3)))
  refine ⟨max X₀ 1, fun X hX ↦ ?_⟩
  obtain ⟨hexp, hc1, hc2, hsqrt⟩ := hX₀ X ((le_max_left _ _).trans hX)
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hX)
  have hX2_ge : Real.exp 3 ≤ X / 2 := by linarith
  have hlogX2 : 3 ≤ Real.log (X / 2) := by
    have := Real.log_le_log (Real.exp_pos 3) hX2_ge
    simpa [Real.log_exp] using this
  have hlogX : 3 ≤ Real.log X :=
    hlogX2.trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 3) hX2_ge) (by linarith))
  have hX2_ge3 : 3 ≤ X / 2 := (by linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)] :
    (3 : ℝ) ≤ Real.exp 3).trans hX2_ge
  have hX_ge3 : 3 ≤ X := by linarith
  have htot : (Nat.totient 3 : ℝ) = 2 := by norm_num [show Nat.totient 3 = 2 by decide]
  have hsw1 := hSW X hX_ge3 3 (by simpa using hlogX) (1 : ZMod 3) isUnit_one
  have hsw2 := hSW (X / 2) hX2_ge3 3 (by simpa using hlogX2) (1 : ZMod 3) isUnit_one
  rw [htot, Real.rpow_one] at hsw1 hsw2
  have herr1 : C * X / Real.log X ≤ X / 16 := by
    rw [show C * X / Real.log X = (C / Real.log X) * X by ring]
    linarith [mul_le_mul_of_nonneg_right hc1.le hX_pos.le]
  have herr2 : C * (X / 2) / Real.log (X / 2) ≤ X / 32 := by
    rw [show C * (X / 2) / Real.log (X / 2) = (C / Real.log (X / 2)) * (X / 2) by ring]
    linarith [mul_le_mul_of_nonneg_right hc2.le (by linarith : 0 ≤ X / 2)]
  have hpsi1_lb : X / 2 - X / 16 ≤ Chebyshev.psiMod 3 1 X := by
    linarith [(abs_le.mp hsw1).1]
  have hpsi2_ub : Chebyshev.psiMod 3 1 (X / 2) ≤ X / 4 + X / 32 := by
    linarith [(abs_le.mp hsw2).2]
  have hdiff_lb : (5 : ℝ) / 32 * X ≤
      Chebyshev.psiMod 3 1 X - Chebyshev.psiMod 3 1 (X / 2) := by linarith
  let S := (Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter fun n ↦ ((n : ℕ) : ZMod 3) = 1
  have hS_eq : Chebyshev.psiMod 3 1 X - Chebyshev.psiMod 3 1 (X / 2) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psiMod_def, Chebyshev.psiMod_def]
    have hfl : ⌊X / 2⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by linarith)
    have hpart : (Ioc 0 ⌊X⌋₊).filter (fun n ↦ ((n : ℕ) : ZMod 3) = 1) =
        (Ioc 0 ⌊X / 2⌋₊).filter (fun n ↦ ((n : ℕ) : ZMod 3) = 1) ∪ S := by
      ext n
      simp only [S, mem_union, mem_filter, mem_Ioc]
      by_cases hmod : ((n : ℕ) : ZMod 3) = 1
      · simp only [hmod, and_true]; omega
      · simp [hmod]
    have hdisj : Disjoint ((Ioc 0 ⌊X / 2⌋₊).filter fun n ↦ ((n : ℕ) : ZMod 3) = 1) S :=
      disjoint_left.mpr fun n hn1 hn2 ↦ by
        simp only [S, mem_filter, mem_Ioc] at hn1 hn2; omega
    rw [hpart, sum_union hdisj]; ring
  have hnonprime : ∑ n ∈ S.filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    simp only [S, mem_filter, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
  have hprime_sum_pos : 0 < ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
    have hsp := (sum_filter_add_sum_filter_not S Nat.Prime
      (fun n ↦ ArithmeticFunction.vonMangoldt n)).symm
    have htheta := Chebyshev.psi_sub_theta_le (by linarith : (1 : ℝ) ≤ X)
    linarith
  have hne : (S.filter Nat.Prime).Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty.mp hE, sum_empty] at hprime_sum_pos
    exact lt_irrefl 0 hprime_sum_pos
  obtain ⟨q, hq_mem⟩ := hne
  simp only [S, mem_filter, mem_Ioc] at hq_mem
  refine ⟨q, hq_mem.2, ?_, (Nat.floor_lt (by linarith : 0 ≤ X / 2)).mp hq_mem.1.1.1,
    (Nat.le_floor_iff hX_pos.le).mp hq_mem.1.1.2⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  have hval := congrArg ZMod.val hq_mem.1.2
  rw [ZMod.val_natCast, show ZMod.val (1 : ZMod 3) = 1 by decide] at hval
  exact hval

/-- Lower-bound witness construction for `q_3^{(z)}(k)` via Burgess and Siegel–Walfisz. -/
private theorem eventually_half_rpow_le_largestCubicPolychromaticPrimeWithZero (z : Fin 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (1 / 2 : ℝ) * (k : ℝ) ^ (4 - ε) < (largestCubicPolychromaticPrimeWithZero z k : ℝ) := by
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right ε 1
  obtain ⟨k₁, hk₁⟩ := isKPolychromatic_cubic_of_le_rpow hε₁_pos
  obtain ⟨X₀, hX₀⟩ := exists_prime_mod_three_in_half_Ioc
  refine ⟨max (max k₁ 7) (max ⌈X₀⌉₊ 2), fun k hk ↦ ?_⟩
  have hk_k₁ : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_X₀ : X₀ ≤ k := (Nat.le_ceil X₀).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hk))
  have hk_ge2 : (2 : ℝ) ≤ k := by
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk_ge1 : (1 : ℝ) ≤ k := by linarith
  have hexp3 : (3 : ℝ) ≤ 4 - ε₁ := by dsimp only [ε₁]; linarith
  let X : ℝ := (k : ℝ) ^ (4 - ε₁)
  have hX_ge_k3 : (k : ℝ) ^ (3 : ℕ) ≤ X := by
    rw [← Real.rpow_natCast (k : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hk_ge1 hexp3
  have hk2_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
  have hk3_ge4k : 4 * (k : ℝ) ≤ (k : ℝ) ^ (3 : ℕ) := by nlinarith
  obtain ⟨q, hq_prime, hq_mod, hq_lo, hq_hi⟩ := hX₀ X (hk_X₀.trans (by linarith))
  let _ : Fact q.Prime := ⟨hq_prime⟩
  have h3 : 3 ∣ q - 1 := (prime_modEq_one_three_iff_dvd hq_prime).mp hq_mod
  have hkq : k < q := by exact_mod_cast (by linarith : (k : ℝ) < X / 2).trans hq_lo
  obtain ⟨g, hg⟩ := exists_primitive_root_zmod_prime q
  have hpoly := hk₁ hk_k₁ hkq h3 hq_hi g hg z
  have hq_mem : q ∈ {p : ℕ | IsCubicPolychromaticPrimeWithZero z k p} :=
    ⟨hq_prime, h3, g, hg, hpoly⟩
  have hq_le_sup : q ≤ largestCubicPolychromaticPrimeWithZero z k :=
    le_csSup (bddAbove_cubicPolychromaticWithZero_set z) hq_mem
  have hrpow_mono : (k : ℝ) ^ (4 - ε) ≤ X :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by dsimp only [ε₁]; linarith [min_le_left ε 1])
  have hq_le_R : (q : ℝ) ≤ largestCubicPolychromaticPrimeWithZero z k := by exact_mod_cast hq_le_sup
  linarith

/-- **Lower bound on `q_3(k)`**: for every `ε > 0`, `(1 / 2) * k ^ (4 - ε) < q_3(k)` for all
sufficiently large `k`. -/
theorem eventually_half_rpow_le_largestCubicPolychromaticPrime {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (1 / 2 : ℝ) * (k : ℝ) ^ (4 - ε) < (largestCubicPolychromaticPrime k : ℝ) :=
  eventually_half_rpow_le_largestCubicPolychromaticPrimeWithZero 0 hε

/-- **Asymptotic bounds for `q_3(k)`**: for every `ε > 0`, there exist `c > 0` and `k₀` such that
for all `k ≥ k₀`, `c * k ^ (4 - ε) ≤ q_3(k) < k ^ 2 * 4 ^ k`. -/
theorem rpow_isBigO_largestCubicPolychromaticPrime {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      c * (k : ℝ) ^ (4 - ε) ≤ (largestCubicPolychromaticPrime k : ℝ) ∧
        largestCubicPolychromaticPrime k < k ^ 2 * 4 ^ k := by
  obtain ⟨k₀, hk₀⟩ := eventually_half_rpow_le_largestCubicPolychromaticPrime hε
  refine ⟨1 / 2, by norm_num, max k₀ 1, fun k hk ↦
    ⟨(hk₀ k ((le_max_left _ _).trans hk)).le,
      largestCubicPolychromaticPrime_lt ((le_max_right _ _).trans hk)⟩⟩

/-- **Arbitrary-`m(0)` version of the `q_3(k)` bounds**: for every `z : Fin 3` and `ε > 0`, there
exist `c > 0` and `k₀` such that for all `k ≥ k₀`,
`c * k ^ (4 - ε) ≤ q_3^{(z)}(k) < k ^ 2 * 4 ^ k`. -/
theorem rpow_isBigO_largestCubicPolychromaticPrimeWithZero (z : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      c * (k : ℝ) ^ (4 - ε) ≤ (largestCubicPolychromaticPrimeWithZero z k : ℝ) ∧
        largestCubicPolychromaticPrimeWithZero z k < k ^ 2 * 4 ^ k := by
  obtain ⟨k₀, hk₀⟩ := eventually_half_rpow_le_largestCubicPolychromaticPrimeWithZero z hε
  refine ⟨1 / 2, by norm_num, max k₀ 7, fun k hk ↦ ?_⟩
  refine ⟨(hk₀ k ((le_max_left _ _).trans hk)).le, ?_⟩
  rw [largestCubicPolychromaticPrimeWithZero_def]
  set S : Set ℕ := {p : ℕ | IsCubicPolychromaticPrimeWithZero z k p}
  have hne : S.Nonempty := by
    refine ⟨7, by decide, ⟨2, rfl⟩, ?_⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    obtain ⟨g, hg⟩ := exists_primitive_root_zmod_prime 7
    refine ⟨g, hg, ?_⟩
    have hm := isKPolychromatic_powerResidue_of_le (q := 7) (e := 3) (k := k) g hg
      (by decide : 3 ∣ 7 - 1) ((le_max_right _ _).trans hk) z
    rw [show zmodToFin (Nat.pos_of_dvd_of_pos (by decide : 3 ∣ 7 - 1)
      (Nat.sub_pos_of_lt (Fact.out : (7 : ℕ).Prime).one_lt)) = id from
      funext fun _ ↦ Fin.ext rfl] at hm
    exact hm
  have hmem := Nat.sSup_mem hne (bddAbove_cubicPolychromaticWithZero_set z)
  obtain ⟨hq', h3', g', hg', hm'⟩ := hmem
  let _ : Fact (sSup S).Prime := ⟨hq'⟩
  by_contra hge
  push Not at hge
  exact not_isKPolychromatic_cubic_of_le h3' hge g' hg' z hm'

/-! ### 2. Non-vacuity and certificate-regime witnesses -/

/-- Non-vacuity witness showing the cubic-block hypotheses are jointly satisfied at `q = 7`, where
the cubic-residue colouring is `7`-polychromatic and fails to be `3`-polychromatic (since `-1` and
`1` are both cubes modulo `7`). -/
theorem nonvacuity_cubic_mod_seven_bounds :
    Nat.Prime 7 ∧ 3 ∣ 7 - 1 ∧
      ∃ (g : (ZMod 7)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (χ : MulChar (ZMod 7) ℂ),
        orderOf χ = 3 ∧
          (∀ z : Fin 3,
            let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
            IsKPolychromatic (k := 7) (powerResidueColoring g hg (by decide : 3 ∣ 7 - 1) id z)) ∧
          (∀ z : Fin 3,
            let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
            ¬ IsKPolychromatic (k := 3)
              (powerResidueColoring g hg (by decide : 3 ∣ 7 - 1) id z)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨g, hg⟩ := exists_primitive_root_zmod_prime 7
  obtain ⟨χ, hχ⟩ := exists_cubic_mulChar (q := 7) (by decide : 3 ∣ 7 - 1)
  refine ⟨by decide, by decide, g, hg, χ, hχ, fun z ↦ ?_, fun z hm ↦ ?_⟩
  · dsimp only
    have hm' := isKPolychromatic_powerResidue_of_le (q := 7) (e := 3) (k := 7) g hg
      (by decide : 3 ∣ 7 - 1) le_rfl z
    rw [show zmodToFin (Nat.pos_of_dvd_of_pos (by decide : 3 ∣ 7 - 1)
      (Nat.sub_pos_of_lt (Fact.out : (7 : ℕ).Prime).one_lt)) = id from
      funext fun _ ↦ Fin.ext rfl] at hm'
    exact hm'
  · dsimp only at hm
    have hzid : (id : ZMod 3 → Fin 3) = zmodToFin (by decide) := funext fun _ ↦ Fin.ext rfl
    rw [hzid] at hm
    have hneg1_ne : (-1 : ZMod 7) ≠ 0 := by decide
    have hidx_neg1 : discreteIndex g hg 3 (by decide : 3 ∣ 7 - 1) (-1) = 0 := by
      have hsq : (-1 : ZMod 7) * (-1) = 1 := by ring
      have h2 := discreteIndex_mul g hg 3 (by decide : 3 ∣ 7 - 1) hneg1_ne hneg1_ne
      rw [hsq, discreteIndex_one] at h2
      have h3z : ∀ y : ZMod 3, y + y + y = 0 := by decide
      have hy := h3z (discreteIndex g hg 3 (by decide : 3 ∣ 7 - 1) (-1))
      linear_combination hy - h2.symm
    let c : Fin 3 := if z = 1 then 2 else 1
    have hc0 : c ≠ 0 := by fin_cases z <;> decide
    have hcz : c ≠ z := by fin_cases z <;> decide
    obtain ⟨i, hi⟩ := hm (-1 : ZMod 7) 1 (by decide : (1 : ZMod 7) ≠ 0) c
    fin_cases i <;> dsimp only at hi
    · have hm0 : powerResidueColoring g hg (by decide : 3 ∣ 7 - 1) (zmodToFin (by decide)) z
          (-1) = 0 := by
        rw [powerResidueColoring_of_ne_zero g hg _ _ z hneg1_ne, hidx_neg1]; rfl
      rw [show (-1 : ZMod 7) + ((0 : ℕ) : ZMod 7) * 1 = -1 by decide, hm0] at hi
      exact hc0 hi.symm
    · have hm1 : powerResidueColoring g hg (by decide : 3 ∣ 7 - 1) (zmodToFin (by decide)) z
          0 = z := powerResidueColoring_zero g hg _ _ z
      rw [show (-1 : ZMod 7) + ((1 : ℕ) : ZMod 7) * 1 = 0 by decide, hm1] at hi
      exact hcz hi.symm
    · have h1_ne : (1 : ZMod 7) ≠ 0 := by decide
      have hm2 : powerResidueColoring g hg (by decide : 3 ∣ 7 - 1) (zmodToFin (by decide)) z
          1 = 0 := by
        rw [powerResidueColoring_of_ne_zero g hg _ _ z h1_ne, discreteIndex_one]; rfl
      rw [show (-1 : ZMod 7) + ((2 : ℕ) : ZMod 7) * 1 = 1 by decide, hm2] at hi
      exact hc0 hi.symm

/-- Combining the verified `q = 97` cubic certificate at `k = 9` with the Weil upper bound shows
`97 ≤ largestCubicPolychromaticPrime 9 < 9 ^ 2 * 4 ^ 9`. -/
theorem cubic_ninety_seven_le_largest :
    97 ≤ largestCubicPolychromaticPrime 9 ∧ largestCubicPolychromaticPrime 9 < 9 ^ 2 * 4 ^ 9 := by
  let _ : Fact (Nat.Prime 97) := ⟨by decide⟩
  obtain ⟨g, hg, hm⟩ := exists_isKPolychromatic_cubic_97_9
  have hmem : 97 ∈ {q : ℕ | IsCubicPolychromaticPrime 9 q} :=
    ⟨by decide, ⟨32, rfl⟩, g, hg, hm⟩
  exact ⟨le_csSup bddAbove_cubicPolychromatic_set hmem,
    largestCubicPolychromaticPrime_lt (by decide)⟩

end Papers.arxiv_2610_32000
