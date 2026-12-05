module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.HypergeometricIdentities
public import Papers.arxiv_2606_23750.CubicHelpers
public import Papers.arxiv_2606_23750.DiscriminantSeriesOne
public import Papers.arxiv_2606_23750.DiscriminantSeriesTwo
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Fuss–Catalan Root Series, `_{n-1}F_{n-2}`, and Section 6 Relations (Sections 5 & 6)

This module formalizes Sections 5 and 6 (`CC26_4.tex:862-955`) of S. R. Mane, *Power series for
roots of a trinomial and Kummer-like identities for higher order hypergeometric series*
(`arXiv:2606.23750`), under standard Lean axioms:

1. **Section 5 — Fuss–Catalan series (`eq:rootFC`)**: `fcArg n p q = (-1)^n q^(n-1)/p^n`,
   `fcSeries K n = (PowerSeries.raneyCatalanSeries n).map (Nat.castRingHom K)`, exact binomial
   majorant `raneyCatalan n k * discCoeff n ^ k ≤ n / (n - 1)` giving open-disc convergence on
   `|fcParam n p q| < 1` (`|fcArg n p q| < discCoeff n`), real and complex trinomial root
   theorems for all `n ≥ 2`, and the sharp non-negative enclosure `|evalAt u - 1| ≤ 1 / (n - 1)`.
2. **Section 5 — Hypergeometric representation (`eq:roothyp`)**: uniform parameters `fcUpper` and
   `fcLower` for `n ≥ 3`, explicit specializations `n = 3, 4, 5` (`₂F₁(1/3,2/3;3/2;z)`,
   `₃F₂(1/4,2/4,3/4;2/3,4/3;z)`, `₄F₃(1/5,2/5,3/5,4/5;2/4,3/4,5/4;z)`), exact termwise equality
   with `Hypergeometric.generalizedCoeff` via Pochhammer products, `HasSum` and root theorem on
   `|fcParam n p q| < 1`, parameter symmetries, and certified 6-decimal enclosures plus
   cross-method discriminant-series convergence/equality (`rEff1`, `rEff2`, `seriesG1`) for
   `(p, q) = (-5, 7/2)` and `(p, q) = (6, 2)` at `n = 3, 4, 5`.
3. **Section 6 — Kummer-like Moebius transforms (`CC26_4.tex:911-955`)**: the four parameter
   identities linking `fcParam`, `chiHatParam`, `etaParam`, `chiParam`, and `etaHatParam`, plus
   the `n = 3` Pfaff/connection specializations linking `₂F₁(1/3,2/3;3/2;z)` to `η` and `χ̂`.
-/

public section

namespace Papers.arxiv_2606_23750

open scoped BigOperators Nat PowerSeries

/-! ### Section 5.1: Fuss–Catalan Series (`eq:rootFC`) and Open-Disc Convergence -/

section FussCatalanSeries

/-- Argument `u = (-1)^n * q^(n - 1) / p^n` of the Fuss–Catalan series `B(n; 1; u)`
(`eq:rootFC`, `CC26_4.tex:870`). -/
def fcArg {K : Type*} [Field K] (n : ℕ) (p q : K) : K :=
  (-1 : K) ^ n * q ^ (n - 1) / p ^ n

/-- Definitional expansion of `fcArg`. -/
theorem fcArg_def {K : Type*} [Field K] (n : ℕ) (p q : K) :
    fcArg n p q = (-1 : K) ^ n * q ^ (n - 1) / p ^ n := by
  rfl

/-- Relating `fcParam n p q` to `fcArg n p q / discCoeff n` (`CC26_4.tex:870,875`). -/
theorem fcParam_eq_fcArg_div_discCoeff {K : Type*} [Field K] {n : ℕ}
    (hn0 : (n : K) ≠ 0) (hn1 : ((n - 1 : ℕ) : K) ≠ 0) {p q : K} :
    fcParam n p q = fcArg n p q / discCoeff n := by
  have h1 : ((n - 1 : ℕ) : K) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hn1
  have h2 : (n : K) ^ n ≠ 0 := pow_ne_zero n hn0
  rw [fcParam_def, fcArg_def, discCoeff_def]
  field_simp [h1, h2]

/-- Norm equivalence `‖fcArg n p q‖ < discCoeff n ↔ ‖fcParam n p q‖ < 1` over `ℝ` (`2 ≤ n`). -/
theorem abs_fcArg_lt_discCoeff_iff {n : ℕ} (hn : 2 ≤ n) (p q : ℝ) :
    |fcArg n p q| < discCoeff (K := ℝ) n ↔ |fcParam n p q| < 1 := by
  have hd : 0 < discCoeff (K := ℝ) n := discCoeff_pos hn
  rw [fcParam_eq_fcArg_div_discCoeff (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega)), abs_div, abs_of_pos hd, div_lt_one hd]

/-- Norm equivalence `‖fcArg n p q‖ < discCoeff n ↔ ‖fcParam n p q‖ < 1` over `ℂ` (`2 ≤ n`). -/
theorem norm_fcArg_lt_discCoeff_iff {n : ℕ} (hn : 2 ≤ n) (p q : ℂ) :
    ‖fcArg n p q‖ < discCoeff (K := ℝ) n ↔ ‖fcParam n p q‖ < 1 := by
  have hd_pos : 0 < discCoeff (K := ℝ) n := discCoeff_pos hn
  have hcast : ((discCoeff (K := ℝ) n : ℝ) : ℂ) = discCoeff (K := ℂ) n := by
    rw [discCoeff_def, discCoeff_def]
    push_cast
    rfl
  have hnorm : ‖discCoeff (K := ℂ) n‖ = discCoeff (K := ℝ) n := by
    rw [← hcast, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  rw [fcParam_eq_fcArg_div_discCoeff (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega)), norm_div, hnorm, div_lt_one hd_pos]

/-- Scalar cast of `PowerSeries.raneyCatalanSeries n` into `K⟦X⟧`. -/
noncomputable def fcSeries (K : Type*) [CommRing K] (n : ℕ) : K⟦X⟧ :=
  (PowerSeries.raneyCatalanSeries n).map (Nat.castRingHom K)

/-- Definitional expansion of `fcSeries`. -/
theorem fcSeries_def (K : Type*) [CommRing K] (n : ℕ) :
    fcSeries K n = (PowerSeries.raneyCatalanSeries n).map (Nat.castRingHom K) := by
  rfl

/-- Coefficient of `X^k` in `fcSeries K n` equals `Nat.raneyCatalan n k`. -/
@[simp] theorem coeff_fcSeries (K : Type*) [CommRing K] (n k : ℕ) :
    PowerSeries.coeff k (fcSeries K n) = (Nat.raneyCatalan n k : K) := by
  rw [fcSeries_def, PowerSeries.coeff_map, PowerSeries.coeff_raneyCatalanSeries]
  simp

/-- Constant term of `fcSeries K n` is `1`. -/
@[simp] theorem constantCoeff_fcSeries (K : Type*) [CommRing K] (n : ℕ) :
    PowerSeries.constantCoeff (fcSeries K n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fcSeries,
    Nat.raneyCatalan_zero_right, Nat.cast_one]

/-- Functional equation `G = 1 + X * G ^ n` for `fcSeries K n`. -/
theorem fcSeries_eq_one_add_X_mul_pow (K : Type*) [CommRing K] (n : ℕ) :
    fcSeries K n = 1 + PowerSeries.X * fcSeries K n ^ n :=
  (PowerSeries.eq_map_raneyCatalanSeries_iff n).mp rfl

/-- Binomial upper bound `(Nat.raneyCatalan n k : ℝ) * discCoeff n ^ k ≤ n / (n - 1)` for
all `n ≥ 2` and `k : ℕ`. -/
theorem raneyCatalan_mul_discCoeff_pow_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (Nat.raneyCatalan n k : ℝ) * discCoeff (K := ℝ) n ^ k ≤
      (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hp : ((n - 1 : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 1 := by
    have hsum : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [← add_div, hsum, div_self hn_pos.ne']
  have hk_lt : k < n * k + 1 + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_mul_of_pos_left k (by omega)) (Nat.le_succ _))
  have hbin :
      (((n * k + 1).choose k : ℕ) : ℝ) * (1 / (n : ℝ)) ^ k *
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n * k + 1 - k) ≤ 1 := by
    have hpow :
        (1 / (n : ℝ) + ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n * k + 1) = 1 := by
      rw [add_comm, hp, one_pow]
    rw [add_pow] at hpow
    have hterm := Finset.single_le_sum (f := fun j ↦ (1 / (n : ℝ)) ^ j *
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n * k + 1 - j) *
        (((n * k + 1).choose j : ℕ) : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr hk_lt)
    rw [hpow] at hterm
    linarith
  have hsub : n * k + 1 - k = (n - 1) * k + 1 := by
    have : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
    rw [Nat.sub_mul, one_mul]
    omega
  have hdisc_pow :
      (1 / (n : ℝ)) ^ k * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((n - 1) * k + 1) =
        discCoeff (K := ℝ) n ^ k * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hmul : k + (n - 1) * k = n * k := by
      rw [Nat.sub_mul, one_mul]
      have : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
      omega
    rw [pow_succ (((n - 1 : ℕ) : ℝ) / (n : ℝ)), discCoeff_def, div_pow, div_pow, div_pow,
      ← pow_mul, ← pow_mul, one_pow]
    field_simp [hn_pos.ne']
    rw [← pow_add, hmul]
  rw [hsub, mul_assoc, hdisc_pow] at hbin
  have hran_le : (Nat.raneyCatalan n k : ℝ) ≤ (((n * k + 1).choose k : ℕ) : ℝ) := by
    have hnat := Nat.mul_raneyCatalan_eq_choose n k
    have hle : Nat.raneyCatalan n k ≤ (n * k + 1).choose k := by
      rw [← hnat]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact_mod_cast hle
  have hstep :
      (Nat.raneyCatalan n k : ℝ) * discCoeff (K := ℝ) n ^ k * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        1 := by
    calc
      (Nat.raneyCatalan n k : ℝ) * discCoeff (K := ℝ) n ^ k * (((n - 1 : ℕ) : ℝ) / (n : ℝ))
        ≤ (((n * k + 1).choose k : ℕ) : ℝ) * discCoeff (K := ℝ) n ^ k *
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hran_le (pow_nonneg (discCoeff_pos hn).le k))
            (by positivity)
      _ ≤ 1 := by rw [mul_assoc]; exact hbin
  rw [le_div_iff₀ hn1_pos]
  calc
    (Nat.raneyCatalan n k : ℝ) * discCoeff (K := ℝ) n ^ k * ((n - 1 : ℕ) : ℝ)
      = (Nat.raneyCatalan n k : ℝ) * discCoeff (K := ℝ) n ^ k *
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) := by
        field_simp [hn_pos.ne']
    _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hstep hn_pos.le
    _ = (n : ℝ) := one_mul _

/-- `fcSeries ℝ n` and its complexification lie on the open disc of radius `discCoeff n`. -/
theorem fcSeries_onOpenDisc {n : ℕ} (hn : 2 ≤ n) :
    (fcSeries ℝ n).OnOpenDisc (discCoeff (K := ℝ) n) ∧
      (PowerSeries.map Complex.ofRealHom (fcSeries ℝ n)).OnOpenDisc (discCoeff (K := ℝ) n) := by
  have hR : (fcSeries ℝ n).OnOpenDisc (discCoeff (K := ℝ) n) := by
    refine PowerSeries.HasGaussNorm.onOpenDisc ⟨(n : ℝ) / ((n - 1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [coeff_fcSeries, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact raneyCatalan_mul_discCoeff_pow_le hn k
  exact ⟨hR, hR.map Complex.ofRealHom (C := 1) fun x ↦ by simp [Complex.norm_real]⟩

/-- Open-disc functional equation `y = 1 + u * y ^ n` for `fcSeries ℝ n` over `ℝ`. -/
theorem fcSeries_evalAt_eq_one_add {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : |u| < discCoeff (K := ℝ) n) :
    (fcSeries ℝ n).evalAt u = 1 + u * (fcSeries ℝ n).evalAt u ^ n := by
  obtain ⟨hdisc, _⟩ := fcSeries_onOpenDisc hn
  have hu' : ‖u‖ < discCoeff (K := ℝ) n := by simpa [Real.norm_eq_abs] using hu
  let ev := PowerSeries.OnOpenDisc.evalAtHom ℝ hu'
  let gSub : PowerSeries.OnOpenDisc.subring ℝ (discCoeff (K := ℝ) n) :=
    ⟨fcSeries ℝ n, PowerSeries.OnOpenDisc.mem_subring.mpr hdisc⟩
  let xSub : PowerSeries.OnOpenDisc.subring ℝ (discCoeff (K := ℝ) n) :=
    ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩
  have heq : gSub = 1 + xSub * gSub ^ n := Subtype.ext (fcSeries_eq_one_add_X_mul_pow ℝ n)
  have hev := congrArg ev heq
  rw [map_add, map_one, map_mul, map_pow] at hev
  simpa [ev, gSub, xSub, PowerSeries.evalAt_X] using hev

/-- Real trinomial root theorem for `eq:rootFC` (`CC26_4.tex:870`): whenever `2 ≤ n`, `p ≠ 0`,
and `|fcParam n p q| < 1`, `-(q/p) * B(n; 1; fcArg n p q)` solves `x^n + p x + q = 0`. -/
theorem fcSeries_eval_trinomial_real {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : p ≠ 0)
    (hz : |fcParam n p q| < 1) :
    (trinomialPoly n p q).eval (-(q / p) * (fcSeries ℝ n).evalAt (fcArg n p q)) = 0 := by
  have hu : |fcArg n p q| < discCoeff (K := ℝ) n := (abs_fcArg_lt_discCoeff_iff hn p q).mpr hz
  have hy := fcSeries_evalAt_eq_one_add hn hu
  set y : ℝ := (fcSeries ℝ n).evalAt (fcArg n p q)
  have hmul : (-(q / p) * y) ^ n = (-1 : ℝ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  have hqpow : (-1 : ℝ) ^ n * q ^ n / p ^ n = q * fcArg n p q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [fcArg_def, Nat.add_sub_cancel, pow_succ']
    field_simp [hp]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  calc
    q * fcArg n p q * y ^ n + p * (-(q / p) * y) + q
      = q * (1 + fcArg n p q * y ^ n - y) := by field_simp [hp]; ring
    _ = q * (y - y) := by rw [← hy]
    _ = 0 := by ring

/-- Complex trinomial root theorem for `eq:rootFC` (`CC26_4.tex:870`). -/
theorem fcSeries_eval_trinomial_complex {n : ℕ} (hn : 2 ≤ n) {p q : ℂ} (hp : p ≠ 0)
    (hz : ‖fcParam n p q‖ < 1) :
    (trinomialPoly n p q).eval
      (-(q / p) * (PowerSeries.map Complex.ofRealHom (fcSeries ℝ n)).evalAt (fcArg n p q)) =
        0 := by
  obtain ⟨_, hCdisc⟩ := fcSeries_onOpenDisc hn
  have hu : ‖fcArg n p q‖ < discCoeff (K := ℝ) n := (norm_fcArg_lt_discCoeff_iff hn p q).mpr hz
  have hmap : PowerSeries.map Complex.ofRealHom (fcSeries ℝ n) = fcSeries ℂ n := by
    ext k
    simp
  let ev := PowerSeries.OnOpenDisc.evalAtHom ℂ hu
  let gSub : PowerSeries.OnOpenDisc.subring ℂ (discCoeff (K := ℝ) n) :=
    ⟨fcSeries ℂ n, PowerSeries.OnOpenDisc.mem_subring.mpr (hmap ▸ hCdisc)⟩
  let xSub : PowerSeries.OnOpenDisc.subring ℂ (discCoeff (K := ℝ) n) :=
    ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩
  have hy' : (fcSeries ℂ n).evalAt (fcArg n p q) =
      1 + fcArg n p q * (fcSeries ℂ n).evalAt (fcArg n p q) ^ n := by
    have heq : gSub = 1 + xSub * gSub ^ n := Subtype.ext (fcSeries_eq_one_add_X_mul_pow ℂ n)
    have hev := congrArg ev heq
    rw [map_add, map_one, map_mul, map_pow] at hev
    simpa [ev, gSub, xSub, PowerSeries.evalAt_X] using hev
  rw [← hmap] at hy'
  set y : ℂ := (PowerSeries.map Complex.ofRealHom (fcSeries ℝ n)).evalAt (fcArg n p q)
  have hmul : (-(q / p) * y) ^ n = (-1 : ℂ) ^ n * q ^ n / p ^ n * y ^ n := by
    rw [mul_pow, neg_eq_neg_one_mul (q / p), mul_pow, div_pow]
    ring
  have hqpow : (-1 : ℂ) ^ n * q ^ n / p ^ n = q * fcArg n p q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [fcArg_def, Nat.add_sub_cancel, pow_succ']
    field_simp [hp]
    ring
  rw [trinomialPoly_eval, hmul, hqpow]
  calc
    q * fcArg n p q * y ^ n + p * (-(q / p) * y) + q
      = q * (1 + fcArg n p q * y ^ n - y) := by field_simp [hp]; ring
    _ = q * (y - y) := by rw [← hy']
    _ = 0 := by ring

/-- Coefficient-wise partial sum bound: for `0 ≤ u ≤ discCoeff n`, every partial sum
`∑_{k ≤ N} raneyCatalan n k * u^k` lies in `[1, n / (n - 1)]`, hence
`|(fcSeries ℝ n).evalAt u - 1| ≤ 1 / (n - 1)` for all `|u| < discCoeff n`. -/
theorem abs_evalAt_fcSeries_sub_one_le {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : |u| < discCoeff (K := ℝ) n) :
    |(fcSeries ℝ n).evalAt u - 1| ≤ 1 / ((n - 1 : ℕ) : ℝ) ∧
      (0 ≤ u → 1 ≤ (fcSeries ℝ n).evalAt u ∧
        (fcSeries ℝ n).evalAt u ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hd_pos : 0 < discCoeff (K := ℝ) n := discCoeff_pos hn
  have hsum_abs :
      ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), (Nat.raneyCatalan n k : ℝ) * |u| ^ k ≤
        (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.raneyCatalan_zero_right, Nat.cast_one,
        pow_zero, mul_one]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
      exact (one_le_div hn1_pos).mpr hle
    | succ N ih =>
      have hG : fcSeries ℝ n ^ n =
          PowerSeries.mk (fun k ↦ PowerSeries.coeff k (fcSeries ℝ n ^ n)) := by
        ext k; simp
      have hpow_le :
          ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k (fcSeries ℝ n ^ n) * |u| ^ k ≤
            (∑ k ∈ Finset.range (N + 1), (Nat.raneyCatalan n k : ℝ) * |u| ^ k) ^ n := by
        let P : Polynomial ℝ := ∑ k ∈ Finset.range (N + 1),
          Polynomial.C (Nat.raneyCatalan n k : ℝ) * Polynomial.X ^ k
        have hPcoe : ∀ k ≤ N, PowerSeries.coeff k (P : ℝ⟦X⟧) = (Nat.raneyCatalan n k : ℝ) := by
          intro k hk
          rw [Polynomial.coeff_coe, ← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj
            simp [hj.symm]
          · intro hk_mem
            exact absurd (Finset.mem_range.mpr (by omega)) hk_mem
        have hPpow : ∀ k ≤ N,
            PowerSeries.coeff k (fcSeries ℝ n ^ n) = (P ^ n).coeff k := by
          intro k hk
          rw [← Polynomial.coeff_coe, Polynomial.coe_pow]
          have hR_coeff : ∀ j ≤ N, PowerSeries.coeff j (fcSeries ℝ n) =
              PowerSeries.coeff j (P : ℝ⟦X⟧) := fun j hj ↦ by
            rw [coeff_fcSeries, hPcoe j hj]
          have hdvd : PowerSeries.X ^ (N + 1) ∣ fcSeries ℝ n - (P : ℝ⟦X⟧) := by
            rw [PowerSeries.X_pow_dvd_iff]
            intro d hd
            rw [map_sub, hR_coeff d (by omega), sub_self]
          have hpow_sub :
              PowerSeries.X ^ (N + 1) ∣ fcSeries ℝ n ^ n - (P : ℝ⟦X⟧) ^ n := by
            have hd_pow := sub_dvd_pow_sub_pow (fcSeries ℝ n) (P : ℝ⟦X⟧) n
            exact hdvd.trans hd_pow
          rw [PowerSeries.X_pow_dvd_iff] at hpow_sub
          have h0 := hpow_sub k (by omega)
          rw [map_sub, sub_eq_zero] at h0
          exact h0
        have hPnn : ∀ j : ℕ, 0 ≤ (P ^ n).coeff j := by
          have hc_nn : ∀ j : ℕ, 0 ≤ P.coeff j := by
            intro j
            dsimp [P]
            rw [← Polynomial.lcoeff_apply, map_sum]
            refine Finset.sum_nonneg fun m _ ↦ ?_
            simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            split_ifs <;> positivity
          have hpow_nn : ∀ m j : ℕ, 0 ≤ (P ^ m).coeff j := by
            intro m
            induction m with
            | zero =>
              intro j
              rw [pow_zero, Polynomial.coeff_one]
              split_ifs <;> positivity
            | succ m ih_m =>
              intro j
              rw [pow_succ, Polynomial.coeff_mul]
              exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih_m x.1) (hc_nn x.2)
          exact hpow_nn n
        have hPeval : P.eval |u| =
            ∑ k ∈ Finset.range (N + 1), (Nat.raneyCatalan n k : ℝ) * |u| ^ k := by
          let evp := Polynomial.evalRingHom |u|
          change evp P = _
          dsimp [P]
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [evp]
        rw [← hPeval, ← Polynomial.eval_pow]
        let D : ℕ := max ((P ^ n).natDegree + 1) (N + 1)
        have hP_eval : (P ^ n).eval |u| = ∑ k ∈ Finset.range D, (P ^ n).coeff k * |u| ^ k :=
          Polynomial.eval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
            |u|
        rw [hP_eval]
        have hcong :
            ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k (fcSeries ℝ n ^ n) * |u| ^ k =
              ∑ k ∈ Finset.range (N + 1), (P ^ n).coeff k * |u| ^ k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hPpow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        rw [hcong]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
          fun k _ _ ↦ mul_nonneg (hPnn k) (pow_nonneg (abs_nonneg u) k)
      have hstep :
          ∑ k ∈ Finset.range (N + 1 + 1), (Nat.raneyCatalan n k : ℝ) * |u| ^ k =
            1 + |u| * ∑ k ∈ Finset.range (N + 1),
              PowerSeries.coeff k (fcSeries ℝ n ^ n) * |u| ^ k := by
        rw [Finset.sum_range_succ', Nat.raneyCatalan_zero_right, Nat.cast_one, pow_zero, mul_one,
          add_comm _ 1]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrec := congrArg (PowerSeries.coeff (k + 1)) (fcSeries_eq_one_add_X_mul_pow ℝ n)
        rw [coeff_fcSeries, map_add, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_add,
          ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul] at hrec
        rw [hrec, pow_succ']
        ring
      rw [hstep]
      have hsum_nn :
          0 ≤ ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k (fcSeries ℝ n ^ n) * |u| ^ k := by
        refine Finset.sum_nonneg fun k _ ↦ ?_
        have hcoeff_nn : 0 ≤ PowerSeries.coeff k (fcSeries ℝ n ^ n) := by
          rw [fcSeries_def, ← map_pow, PowerSeries.coeff_map]
          simp
        exact mul_nonneg hcoeff_nn (pow_nonneg (abs_nonneg u) k)
      have hprod_le :
          1 + |u| * ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k (fcSeries ℝ n ^ n) * |u| ^ k ≤
            1 + discCoeff (K := ℝ) n * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ n :=
        add_le_add le_rfl
          (mul_le_mul hu.le
            (hpow_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ by positivity) ih n))
            hsum_nn hd_pos.le)
      have hlim_eq :
          1 + discCoeff (K := ℝ) n * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ n =
            (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [discCoeff_def, Nat.add_sub_cancel, div_pow, pow_succ (m : ℝ) m]
        have hmnz : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hm1nz : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
        field_simp [hmnz, hm1nz]
        push_cast
        ring
      exact hprod_le.trans_eq hlim_eq
  obtain ⟨hdisc, _⟩ := fcSeries_onOpenDisc hn
  have hhas :
      HasSum (fun k ↦ (Nat.raneyCatalan n k : ℝ) * u ^ k) ((fcSeries ℝ n).evalAt u) := by
    simpa [coeff_fcSeries] using PowerSeries.OnOpenDisc.hasSum_evalAt hdisc
      (by simpa [Real.norm_eq_abs] using hu : ‖u‖ < discCoeff (K := ℝ) n)
  have hhas_abs :
      HasSum (fun k ↦ (Nat.raneyCatalan n k : ℝ) * |u| ^ k) ((fcSeries ℝ n).evalAt |u|) := by
    simpa [coeff_fcSeries] using PowerSeries.OnOpenDisc.hasSum_evalAt hdisc
      (by simpa [Real.norm_eq_abs, abs_abs] using hu : ‖|u|‖ < discCoeff (K := ℝ) n)
  have hle_abs : (fcSeries ℝ n).evalAt |u| ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    refine le_of_tendsto hhas_abs.tendsto_sum_nat ?_
    refine Filter.Eventually.of_forall fun N ↦ ?_
    rcases N with _ | N
    · simp only [Finset.sum_range_zero]
      positivity
    · exact hsum_abs N
  have hhas1 :
      HasSum (fun k ↦ (Nat.raneyCatalan n k : ℝ) * u ^ k - if k = 0 then (1 : ℝ) else 0)
        ((fcSeries ℝ n).evalAt u - 1) :=
    hhas.sub (hasSum_ite_eq 0 (1 : ℝ))
  have hhas1_abs :
      HasSum (fun k ↦ (Nat.raneyCatalan n k : ℝ) * |u| ^ k - if k = 0 then (1 : ℝ) else 0)
        ((fcSeries ℝ n).evalAt |u| - 1) :=
    hhas_abs.sub (hasSum_ite_eq 0 (1 : ℝ))
  have htail_abs :
      |(fcSeries ℝ n).evalAt u - 1| ≤ (fcSeries ℝ n).evalAt |u| - 1 := by
    rw [← hhas1.tsum_eq, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hhas1.summable.norm).trans ?_
    refine hasSum_le (fun k ↦ ?_) hhas1.summable.norm.hasSum hhas1_abs
    rcases k with _ | k
    · simp
    · simp [Real.norm_eq_abs]
  have hfrac : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
    have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [← Nat.cast_sub (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega, Nat.cast_one]
    field_simp [hn1_pos.ne']
    linarith
  refine ⟨by linarith, fun hu0 ↦ ?_⟩
  have hge1 : 1 ≤ (fcSeries ℝ n).evalAt u := by
    have hnn : ∀ k : ℕ, 0 ≤ (Nat.raneyCatalan n k : ℝ) * u ^ k :=
      fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 k)
    have h0 := hhas.summable.le_tsum 0 (fun k _ ↦ hnn k)
    rw [hhas.tsum_eq] at h0
    simpa [Nat.raneyCatalan_zero_right] using h0
  rw [abs_of_nonneg hu0] at hle_abs
  exact ⟨hge1, hle_abs⟩

end FussCatalanSeries

/-! ### Section 5.2: Hypergeometric Representation (`eq:roothyp`) and Numeric Witnesses -/

section FussCatalanHypergeometric

/-- Upper parameter vector `(1/n, 2/n, ..., (n-1)/n)` for the `_{n-1}F_{n-2}` representation
(`CC26_4.tex:875`). -/
def fcUpper {K : Type*} [Field K] (n : ℕ) : Fin (n - 1) → K :=
  fun i ↦ ((i.1 + 1 : ℕ) : K) / (n : K)

/-- Lower parameter vector `(2/(n-1), ..., (n-2)/(n-1), n/(n-1))` omitting `1 = (n-1)/(n-1)`
for `_{n-1}F_{n-2}` (`CC26_4.tex:875`). -/
def fcLower {K : Type*} [Field K] (n : ℕ) : Fin (n - 2) → K :=
  fun j ↦ ((if j.1 + 2 < n - 1 then j.1 + 2 else j.1 + 3 : ℕ) : K) / ((n - 1 : ℕ) : K)

/-- Specialization of `fcUpper` and `fcLower` at `n = 3` (`CC26_4.tex:881`). -/
theorem fcParams_three {K : Type*} [Field K] :
    fcUpper (K := K) 3 = ![1 / 3, 2 / 3] ∧ fcLower (K := K) 3 = ![3 / 2] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [fcUpper, fcLower]

/-- Specialization of `fcUpper` and `fcLower` at `n = 4` (`CC26_4.tex:883`). -/
theorem fcParams_four {K : Type*} [Field K] :
    fcUpper (K := K) 4 = ![1 / 4, 2 / 4, 3 / 4] ∧ fcLower (K := K) 4 = ![2 / 3, 4 / 3] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [fcUpper, fcLower]

/-- Specialization of `fcUpper` and `fcLower` at `n = 5` (`CC26_4.tex:885`). -/
theorem fcParams_five {K : Type*} [Field K] :
    fcUpper (K := K) 5 = ![1 / 5, 2 / 5, 3 / 5, 4 / 5] ∧
      fcLower (K := K) 5 = ![2 / 4, 3 / 4, 5 / 4] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [fcUpper, fcLower]

/-- Every lower parameter of `fcLower (K := ℂ) n` is strictly positive real, hence non-resonant
for `n ≥ 3`. -/
theorem fcLower_nonResonantLower {n : ℕ} (hn : 3 ≤ n) :
    Hypergeometric.NonResonantLower (fcLower (K := ℂ) n) := by
  intro j m h0
  have h_eq : fcLower (K := ℂ) n j + (m : ℂ) =
      ((fcLower (K := ℝ) n j + (m : ℝ) : ℝ) : ℂ) := by
    dsimp [fcLower]
    split_ifs <;> push_cast <;> rfl
  rw [h_eq, Complex.ofReal_eq_zero] at h0
  have hpos : (0 : ℝ) < fcLower (K := ℝ) n j + (m : ℝ) := by
    have hnum : 0 < if j.1 + 2 < n - 1 then j.1 + 2 else j.1 + 3 := by split_ifs <;> omega
    have hden : 0 < n - 1 := by omega
    dsimp [fcLower]
    positivity
  exact hpos.ne' h0

/-- Combinatorial identity `Nat.raneyCatalan n k * (k! * ((n - 1) * k + 1)!) = (n * k)!` for
all `1 ≤ n` and `k : ℕ`. -/
theorem nat_raneyCatalan_mul_factorial {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Nat.raneyCatalan n k * (k ! * ((n - 1) * k + 1)!) = (n * k)! := by
  have h1 : (n * k + 1) * (Nat.raneyCatalan n k * (k ! * ((n - 1) * k + 1)!)) =
      (n * k + 1) * (n * k)! := by
    have hch := Nat.choose_mul_factorial_mul_factorial (n := n * k + 1) (k := k)
      (by exact Nat.le_trans (Nat.le_mul_of_pos_left k hn) (Nat.le_succ _))
    have hsub : n * k + 1 - k = (n - 1) * k + 1 := by
      have hk_le : k ≤ n * k := Nat.le_mul_of_pos_left k hn
      rw [Nat.sub_mul, one_mul]
      omega
    rw [hsub] at hch
    calc
      (n * k + 1) * (Nat.raneyCatalan n k * (k ! * ((n - 1) * k + 1)!))
        = ((n * k + 1) * Nat.raneyCatalan n k) * (k ! * ((n - 1) * k + 1)!) := by ring
      _ = (n * k + 1).choose k * k ! * ((n - 1) * k + 1)! := by
        rw [Nat.mul_raneyCatalan_eq_choose]; ring
      _ = (n * k + 1)! := hch
      _ = (n * k + 1) * (n * k)! := Nat.factorial_succ (n * k)
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h1

private lemma prod_natCast_add_range (a b : ℕ) :
    (a ! : ℚ) * ∏ i ∈ Finset.range b, ((a + i + 1 : ℕ) : ℚ) = ((a + b)! : ℚ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc a b 1, Nat.factorial_succ (a + b)]
    push_cast
    ring

/-- Upper Pochhammer product for `fcUpper n` over `ℚ` (`1 ≤ n`). -/
theorem prod_ascPochhammer_fcUpper {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℚ) ^ (n * k) * ∏ i : Fin (n - 1), (ascPochhammer ℚ k).eval (fcUpper n i) =
      ((n * k)! : ℚ) / (k ! : ℚ) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkp1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hstep :
        ∏ i : Fin (n - 1), (ascPochhammer ℚ (k + 1)).eval (fcUpper n i) =
          (∏ i : Fin (n - 1), (ascPochhammer ℚ k).eval (fcUpper n i)) *
            ∏ i : Fin (n - 1), (fcUpper n i + (k : ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ascPochhammer_succ_eval]
    have hpow : (n : ℚ) ^ (n * (k + 1)) = (n : ℚ) ^ (n * k) * ((n : ℚ) * (n : ℚ) ^ (n - 1)) := by
      rw [mul_add, mul_one, pow_add, ← pow_succ']
      congr 2
      omega
    have hprod_step :
        (n : ℚ) ^ (n - 1) * ∏ i : Fin (n - 1), (fcUpper n i + (k : ℚ)) =
          ∏ i ∈ Finset.range (n - 1), ((n * k + i + 1 : ℕ) : ℚ) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ ((n * k + i + 1 : ℕ) : ℚ)) (n - 1),
        show (n : ℚ) ^ (n - 1) = ∏ _i : Fin (n - 1), (n : ℚ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [fcUpper]
      field_simp [hn0]
      push_cast
      ring
    have hprod_n :
        ((n : ℚ) * ((k + 1 : ℕ) : ℚ)) *
            ∏ i ∈ Finset.range (n - 1), ((n * k + i + 1 : ℕ) : ℚ) =
          ∏ i ∈ Finset.range n, ((n * k + i + 1 : ℕ) : ℚ) := by
      have hn_eq : (n - 1) + 1 = n := by omega
      have hmul : n * k + (n - 1) + 1 = n * (k + 1) := by
        rw [mul_add_one, add_assoc, hn_eq]
      calc
        ((n : ℚ) * ((k + 1 : ℕ) : ℚ)) *
            ∏ i ∈ Finset.range (n - 1), ((n * k + i + 1 : ℕ) : ℚ)
          = (∏ i ∈ Finset.range (n - 1), ((n * k + i + 1 : ℕ) : ℚ)) *
              ((n * k + (n - 1) + 1 : ℕ) : ℚ) := by
            rw [hmul, mul_comm]
            push_cast
            ring
        _ = ∏ i ∈ Finset.range ((n - 1) + 1), ((n * k + i + 1 : ℕ) : ℚ) :=
            (Finset.prod_range_succ _ (n - 1)).symm
        _ = ∏ i ∈ Finset.range n, ((n * k + i + 1 : ℕ) : ℚ) := by rw [hn_eq]
    rw [hstep, hpow]
    calc
      (n : ℚ) ^ (n * k) * ((n : ℚ) * (n : ℚ) ^ (n - 1)) *
          ((∏ i : Fin (n - 1), (ascPochhammer ℚ k).eval (fcUpper n i)) *
            ∏ i : Fin (n - 1), (fcUpper n i + (k : ℚ)))
        = ((n : ℚ) ^ (n * k) *
            ∏ i : Fin (n - 1), (ascPochhammer ℚ k).eval (fcUpper n i)) *
            ((n : ℚ) * ((n : ℚ) ^ (n - 1) * ∏ i : Fin (n - 1), (fcUpper n i + (k : ℚ)))) := by
          ring
      _ = (((n * k)! : ℚ) / (k ! : ℚ)) *
            ((n : ℚ) * ∏ i ∈ Finset.range (n - 1), ((n * k + i + 1 : ℕ) : ℚ)) := by
          rw [ih, hprod_step]
      _ = ((n * k)! : ℚ) * (((n : ℚ) * ((k + 1 : ℕ) : ℚ)) *
            ∏ i ∈ Finset.range (n - 1), ((n * k + i + 1 : ℕ) : ℚ)) /
            ((k ! : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
          field_simp [hfac, hkp1]
      _ = (((n * k)! : ℚ) * ∏ i ∈ Finset.range n, ((n * k + i + 1 : ℕ) : ℚ)) /
            ((k + 1)! : ℚ) := by
          rw [hprod_n, Nat.factorial_succ]
          push_cast
          ring
      _ = ((n * (k + 1))! : ℚ) / ((k + 1)! : ℚ) := by
          rw [prod_natCast_add_range (n * k) n, mul_add, mul_one]

private lemma prod_ascPochhammer_fcLower_aux (m k : ℕ) :
    ((m + 2 : ℕ) : ℚ) ^ ((m + 2) * k) *
        ((k ! : ℚ) * ∏ j : Fin (m + 1), (ascPochhammer ℚ k).eval (fcLower (m + 3) j)) =
      (((m + 2) * k + 1)! : ℚ) := by
  have hm0 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        ∏ j : Fin (m + 1), (ascPochhammer ℚ (k + 1)).eval (fcLower (m + 3) j) =
          (∏ j : Fin (m + 1), (ascPochhammer ℚ k).eval (fcLower (m + 3) j)) *
            ∏ j : Fin (m + 1), (fcLower (m + 3) j + (k : ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ascPochhammer_succ_eval]
    have hpow :
        ((m + 2 : ℕ) : ℚ) ^ ((m + 2) * (k + 1)) =
          ((m + 2 : ℕ) : ℚ) ^ ((m + 2) * k) *
            (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) ^ (m + 1)) := by
      rw [mul_add, mul_one, pow_add, ← pow_succ']
    have hprod_step :
        ((m + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) *
            (((m + 2 : ℕ) : ℚ) ^ (m + 1) *
              ∏ j : Fin (m + 1), (fcLower (m + 3) j + (k : ℚ))) =
          ∏ i ∈ Finset.range (m + 2), (((m + 2) * k + 1 + i + 1 : ℕ) : ℚ) := by
      have hfactor :
          ((m + 2 : ℕ) : ℚ) ^ (m + 1) *
              ∏ j : Fin (m + 1), (fcLower (m + 3) j + (k : ℚ)) =
            ∏ j : Fin (m + 1),
              (((m + 2) * k + (if j.1 + 2 < m + 2 then j.1 + 2 else j.1 + 3) : ℕ) : ℚ) := by
        rw [show ((m + 2 : ℕ) : ℚ) ^ (m + 1) = ∏ _j : Fin (m + 1), ((m + 2 : ℕ) : ℚ) by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp [fcLower]
        field_simp [hm0]
        push_cast
        ring
      have hLHS_mul :
          ((m + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) = (((m + 2) * k + 1 + m + 1 : ℕ) : ℚ) := by
        have h : (m + 2) * (k + 1) = (m + 2) * k + 1 + m + 1 := by ring
        rw [← Nat.cast_mul, h]
      have hsplit_lhs :
          ∏ j : Fin (m + 1),
              (((m + 2) * k + (if j.1 + 2 < m + 2 then j.1 + 2 else j.1 + 3) : ℕ) : ℚ) =
            (∏ i ∈ Finset.range m, (((m + 2) * k + 1 + i + 1 : ℕ) : ℚ)) *
              (((m + 2) * k + 1 + (m + 1) + 1 : ℕ) : ℚ) := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (((m + 2) * k + 1 + i + 1 : ℕ) : ℚ)) m]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_castSucc]
          split_ifs with hj
          · push_cast; ring
          · exfalso; have := j.2; omega
        · simp only [Fin.val_last]
          split_ifs with hlast
          · exfalso; omega
          · push_cast; ring
      rw [hfactor, hsplit_lhs, hLHS_mul, Finset.prod_range_succ _ (m + 1),
        Finset.prod_range_succ _ m]
      ring
    rw [hpow, hstep]
    have hfac_cast : (((k + 1)! : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) * (k ! : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    calc
      ((m + 2 : ℕ) : ℚ) ^ ((m + 2) * k) *
          (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) ^ (m + 1)) *
          ((((k + 1)! : ℕ) : ℚ) *
            ((∏ j : Fin (m + 1), (ascPochhammer ℚ k).eval (fcLower (m + 3) j)) *
              ∏ j : Fin (m + 1), (fcLower (m + 3) j + (k : ℚ))))
        = (((m + 2 : ℕ) : ℚ) ^ ((m + 2) * k) *
            ((k ! : ℚ) *
              ∏ j : Fin (m + 1), (ascPochhammer ℚ k).eval (fcLower (m + 3) j))) *
            (((m + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) *
              (((m + 2 : ℕ) : ℚ) ^ (m + 1) *
                ∏ j : Fin (m + 1), (fcLower (m + 3) j + (k : ℚ)))) := by
          rw [hfac_cast]
          ring
      _ = (((m + 2) * k + 1)! : ℚ) *
            ∏ i ∈ Finset.range (m + 2), (((m + 2) * k + 1 + i + 1 : ℕ) : ℚ) := by
          rw [ih, hprod_step]
      _ = (((m + 2) * (k + 1) + 1)! : ℚ) := by
          rw [prod_natCast_add_range ((m + 2) * k + 1) (m + 2)]
          congr 2
          ring

/-- Lower Pochhammer product for `fcLower n` over `ℚ` (`3 ≤ n`). -/
theorem prod_ascPochhammer_fcLower {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ((n - 1 : ℕ) : ℚ) ^ ((n - 1) * k) *
        ((k ! : ℚ) * ∏ j : Fin (n - 2), (ascPochhammer ℚ k).eval (fcLower n j)) =
      (((n - 1) * k + 1)! : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact prod_ascPochhammer_fcLower_aux m k

/-- Termwise equality between `Hypergeometric.generalizedCoeff (fcUpper n) (fcLower n)
(u / discCoeff n) k` and `(Nat.raneyCatalan n k : K) * u ^ k` for all `3 ≤ n` over any
characteristic-zero field `K`. -/
theorem generalizedCoeff_fc_eq_raneyCatalan {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 3 ≤ n) (u : K) (k : ℕ) :
    Hypergeometric.generalizedCoeff (fcUpper n) (fcLower n) (u / discCoeff n) k =
      (Nat.raneyCatalan n k : K) * u ^ k := by
  have hQ_coeff :
      Hypergeometric.generalizedCoeff (fcUpper (K := ℚ) n) (fcLower (K := ℚ) n)
          (1 / discCoeff (K := ℚ) n) k =
        (Nat.raneyCatalan n k : ℚ) := by
    rw [Hypergeometric.generalizedCoeff_def, one_div, discCoeff_def, inv_div, div_pow, ← pow_mul,
      ← pow_mul]
    have hn1_nz : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_l : ((n - 1 : ℕ) : ℚ) ^ ((n - 1) * k) ≠ 0 := pow_ne_zero _ hn1_nz
    have hden_nz :
        (k ! : ℚ) * ∏ j : Fin (n - 2), (ascPochhammer ℚ k).eval (fcLower n j) ≠ 0 := by
      intro h0
      have hprod := prod_ascPochhammer_fcLower hn k
      rw [h0, mul_zero] at hprod
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) hprod.symm
    have hfac_nz : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnum := prod_ascPochhammer_fcUpper (by omega : 1 ≤ n) k
    have hden := prod_ascPochhammer_fcLower hn k
    have hnat : ((Nat.raneyCatalan n k : ℚ) * ((k ! : ℚ) * (((n - 1) * k + 1)! : ℚ))) =
        ((n * k)! : ℚ) := by
      exact_mod_cast nat_raneyCatalan_mul_factorial (by omega : 1 ≤ n) k
    rw [div_eq_iff hden_nz]
    calc
      (∏ i : Fin (n - 1), (ascPochhammer ℚ k).eval (fcUpper n i)) *
          ((n : ℚ) ^ (n * k) / ((n - 1 : ℕ) : ℚ) ^ ((n - 1) * k))
        = ((n : ℚ) ^ (n * k) *
              ∏ i : Fin (n - 1), (ascPochhammer ℚ k).eval (fcUpper n i)) /
            ((n - 1 : ℕ) : ℚ) ^ ((n - 1) * k) := by ring
      _ = (((n * k)! : ℚ) / (k ! : ℚ)) / ((n - 1 : ℕ) : ℚ) ^ ((n - 1) * k) := by rw [hnum]
      _ = (Nat.raneyCatalan n k : ℚ) * (((n - 1) * k + 1)! : ℚ) /
            ((n - 1 : ℕ) : ℚ) ^ ((n - 1) * k) := by
          rw [← hnat]
          field_simp [hfac_nz]
      _ = (Nat.raneyCatalan n k : ℚ) *
            ((k ! : ℚ) * ∏ j : Fin (n - 2), (ascPochhammer ℚ k).eval (fcLower n j)) := by
          rw [← hden]
          field_simp [hpow_l]
  have hK_one :
      Hypergeometric.generalizedCoeff (fcUpper (K := K) n) (fcLower (K := K) n)
          (1 / discCoeff (K := K) n) k =
        (Nat.raneyCatalan n k : K) := by
    have hf := Hypergeometric.map_generalizedCoeff (algebraMap ℚ K) (fcUpper (K := ℚ) n)
      (fcLower (K := ℚ) n) (1 / discCoeff (K := ℚ) n) k
    have hu_map : algebraMap ℚ K ∘ fcUpper (K := ℚ) n = fcUpper (K := K) n := by
      funext i; simp [fcUpper]
    have hl_map : algebraMap ℚ K ∘ fcLower (K := ℚ) n = fcLower (K := K) n := by
      funext j; simp [fcLower]; split_ifs <;> simp
    have hd_map : algebraMap ℚ K (1 / discCoeff (K := ℚ) n) = 1 / discCoeff (K := K) n := by
      rw [discCoeff_def, discCoeff_def]
      simp
    rw [hQ_coeff, hu_map, hl_map, hd_map, map_natCast] at hf
    exact hf.symm
  calc
    Hypergeometric.generalizedCoeff (fcUpper n) (fcLower n) (u / discCoeff n) k
      = Hypergeometric.generalizedCoeff (fcUpper n) (fcLower n) (1 / discCoeff n * u) k := by
          congr 1; ring
    _ = Hypergeometric.generalizedCoeff (fcUpper n) (fcLower n) (1 / discCoeff n) k * u ^ k := by
          rw [Hypergeometric.generalizedCoeff_eq_mul_pow,
            Hypergeometric.generalizedCoeff_eq_mul_pow (z := 1 / discCoeff n), mul_pow,
            ← mul_assoc]
    _ = (Nat.raneyCatalan n k : K) * u ^ k := by rw [hK_one]

/-- Exact equality between `Hypergeometric.generalized (fcUpper n) (fcLower n) (fcParam n p q)`
and `(fcSeries ℝ n).evalAt (fcArg n p q)` on `|fcParam n p q| < 1` (`n ≥ 3`). -/
theorem fcHypergeometric_eq_evalAt_fcSeries {n : ℕ} (hn : 3 ≤ n) {p q : ℝ}
    (hz : |fcParam n p q| < 1) :
    Hypergeometric.generalized (fcUpper (K := ℝ) n) (fcLower (K := ℝ) n) (fcParam n p q) =
      (fcSeries ℝ n).evalAt (fcArg n p q) := by
  have hu : |fcArg n p q| < discCoeff (K := ℝ) n :=
    (abs_fcArg_lt_discCoeff_iff (by omega : 2 ≤ n) p q).mpr hz
  obtain ⟨hdisc, _⟩ := fcSeries_onOpenDisc (by omega : 2 ≤ n)
  have hhas :
      HasSum (fun k ↦ (Nat.raneyCatalan n k : ℝ) * fcArg n p q ^ k)
        ((fcSeries ℝ n).evalAt (fcArg n p q)) := by
    simpa [coeff_fcSeries] using PowerSeries.OnOpenDisc.hasSum_evalAt hdisc
      (by simpa [Real.norm_eq_abs] using hu : ‖fcArg n p q‖ < discCoeff (K := ℝ) n)
  have hterm :
      (fun k ↦ Hypergeometric.generalizedCoeff (fcUpper (K := ℝ) n) (fcLower (K := ℝ) n)
          (fcParam n p q) k) =
        fun k ↦ (Nat.raneyCatalan n k : ℝ) * fcArg n p q ^ k := by
    ext k
    rw [fcParam_eq_fcArg_div_discCoeff (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega)), generalizedCoeff_fc_eq_raneyCatalan hn]
  rw [Hypergeometric.generalized_def, hterm, hhas.tsum_eq]

/-- Complex equality between `Hypergeometric.generalized` and `fcSeries` on `‖fcParam n p q‖ < 1`
(`n ≥ 3`). -/
theorem fcHypergeometric_complex_eq_evalAt_fcSeries {n : ℕ} (hn : 3 ≤ n) {p q : ℂ}
    (hz : ‖fcParam n p q‖ < 1) :
    Hypergeometric.generalized (fcUpper (K := ℂ) n) (fcLower (K := ℂ) n) (fcParam n p q) =
      (PowerSeries.map Complex.ofRealHom (fcSeries ℝ n)).evalAt (fcArg n p q) := by
  have hu : ‖fcArg n p q‖ < discCoeff (K := ℝ) n :=
    (norm_fcArg_lt_discCoeff_iff (by omega : 2 ≤ n) p q).mpr hz
  obtain ⟨_, hCdisc⟩ := fcSeries_onOpenDisc (by omega : 2 ≤ n)
  have hhas :
      HasSum (fun k ↦ (Nat.raneyCatalan n k : ℂ) * fcArg n p q ^ k)
        ((PowerSeries.map Complex.ofRealHom (fcSeries ℝ n)).evalAt (fcArg n p q)) := by
    simpa [coeff_fcSeries] using PowerSeries.OnOpenDisc.hasSum_evalAt hCdisc hu
  have hterm :
      (fun k ↦ Hypergeometric.generalizedCoeff (fcUpper (K := ℂ) n) (fcLower (K := ℂ) n)
          (fcParam n p q) k) =
        fun k ↦ (Nat.raneyCatalan n k : ℂ) * fcArg n p q ^ k := by
    ext k
    rw [fcParam_eq_fcArg_div_discCoeff (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega)), generalizedCoeff_fc_eq_raneyCatalan hn]
  rw [Hypergeometric.generalized_def, hterm, hhas.tsum_eq]

/-- Hypergeometric trinomial root theorem (`eq:roothyp`, `CC26_4.tex:875`): for all `n ≥ 3`,
`p ≠ 0`, and `|fcParam n p q| < 1`, `-(q/p) * _{n-1}F_{n-2}(fcUpper n; fcLower n; fcParam n p q)`
is a root of `x^n + p x + q = 0`. -/
theorem fcHypergeometric_eval_trinomial_real {n : ℕ} (hn : 3 ≤ n) {p q : ℝ} (hp : p ≠ 0)
    (hz : |fcParam n p q| < 1) :
    (trinomialPoly n p q).eval
      (-(q / p) * Hypergeometric.generalized (fcUpper n) (fcLower n) (fcParam n p q)) = 0 := by
  rw [fcHypergeometric_eq_evalAt_fcSeries hn hz]
  exact fcSeries_eval_trinomial_real (by omega : 2 ≤ n) hp hz

/-- Specializations for `n = 3, 4, 5` (`eq:roothyp`, `CC26_4.tex:881-886`) equating `eq:rootFC`
and the explicit hypergeometric series. -/
theorem fcHypergeometric_three_four_five_eq (p q : ℝ) :
    Hypergeometric.generalized (fcUpper (K := ℝ) 3) (fcLower (K := ℝ) 3) (fcParam 3 p q) =
        ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) (-27 * q ^ 2 / (4 * p ^ 3)) ∧
      Hypergeometric.generalized (fcUpper (K := ℝ) 4) (fcLower (K := ℝ) 4) (fcParam 4 p q) =
        Hypergeometric.generalized ![1 / 4, 2 / 4, 3 / 4] ![2 / 3, 4 / 3]
          (256 * q ^ 3 / (27 * p ^ 4)) ∧
      Hypergeometric.generalized (fcUpper (K := ℝ) 5) (fcLower (K := ℝ) 5) (fcParam 5 p q) =
        Hypergeometric.generalized ![1 / 5, 2 / 5, 3 / 5, 4 / 5] ![2 / 4, 3 / 4, 5 / 4]
          (-3125 * q ^ 4 / (256 * p ^ 5)) := by
  have hz3 : fcParam (K := ℝ) 3 p q = -27 * q ^ 2 / (4 * p ^ 3) := by
    rw [fcParam_def]; norm_num
  have hz4 : fcParam (K := ℝ) 4 p q = 256 * q ^ 3 / (27 * p ^ 4) := by
    rw [fcParam_def]; norm_num
  have hz5 : fcParam (K := ℝ) 5 p q = -3125 * q ^ 4 / (256 * p ^ 5) := by
    rw [fcParam_def]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [fcParams_three.1, fcParams_three.2, hz3,
      Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
  · rw [fcParams_four.1, fcParams_four.2, hz4]
  · rw [fcParams_five.1, fcParams_five.2, hz5]

/-- Root symmetries of `eq:rootFC` and `eq:roothyp` (`CC26_4.tex:893-895,904-906`): when `n` is
even, reversing `p ↦ -p` negates the root; when `n` is odd, reversing `q ↦ -q` negates it. -/
theorem fcRoot_symmetries (n : ℕ) (p q : ℝ) :
    (Even n →
      -(q / (-p)) * (fcSeries ℝ n).evalAt (fcArg n (-p) q) =
        -(-(q / p) * (fcSeries ℝ n).evalAt (fcArg n p q)) ∧
      -(q / (-p)) * Hypergeometric.generalized (fcUpper n) (fcLower n) (fcParam n (-p) q) =
        -(-(q / p) * Hypergeometric.generalized (fcUpper n) (fcLower n) (fcParam n p q))) ∧
    (Odd n →
      -((-q) / p) * (fcSeries ℝ n).evalAt (fcArg n p (-q)) =
        -(-(q / p) * (fcSeries ℝ n).evalAt (fcArg n p q)) ∧
      -((-q) / p) * Hypergeometric.generalized (fcUpper n) (fcLower n) (fcParam n p (-q)) =
        -(-(q / p) * Hypergeometric.generalized (fcUpper n) (fcLower n) (fcParam n p q))) := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have harg : fcArg n (-p) q = fcArg n p q := by rw [fcArg_def, fcArg_def, hn.neg_pow p]
    rw [harg, fcParam_even_neg_p hn]
    exact ⟨by ring, by ring⟩
  · have harg : fcArg n p (-q) = fcArg n p q := by
      rcases hn with ⟨k, rfl⟩
      have heven : Even (2 * k + 1 - 1) := by simp
      rw [fcArg_def, fcArg_def, heven.neg_pow q]
    rw [harg, fcParam_odd_neg_q hn]
    exact ⟨by ring, by ring⟩

private lemma root_iso_of_strictAnti {n : ℕ} {p q A B lo hi r : ℝ}
    (hAB : r ∈ Set.Icc A B) (hloA : A ≤ lo) (hlo_hi : lo ≤ hi) (hhiB : hi ≤ B)
    (hanti : StrictAntiOn (fun x ↦ (trinomialPoly n p q).eval x) (Set.Icc A B))
    (hlo : 0 < (trinomialPoly n p q).eval lo) (hhi : (trinomialPoly n p q).eval hi < 0)
    (hr : (trinomialPoly n p q).eval r = 0) :
    lo < r ∧ r < hi := by
  have hlo_lt : lo < r := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | rfl
    · have hle := hanti hAB ⟨hloA, hlo_hi.trans hhiB⟩ hlt
      dsimp only at hle
      linarith
    · linarith
  have hr_lt : r < hi := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | rfl
    · have hle := hanti ⟨hloA.trans hlo_hi, hhiB⟩ hAB hlt
      dsimp only at hle
      linarith
    · linarith
  exact ⟨hlo_lt, hr_lt⟩

private lemma root_iso_of_strictMono {n : ℕ} {p q A B lo hi r : ℝ}
    (hAB : r ∈ Set.Icc A B) (hloA : A ≤ lo) (hlo_hi : lo ≤ hi) (hhiB : hi ≤ B)
    (hmono : StrictMonoOn (fun x ↦ (trinomialPoly n p q).eval x) (Set.Icc A B))
    (hlo : (trinomialPoly n p q).eval lo < 0) (hhi : 0 < (trinomialPoly n p q).eval hi)
    (hr : (trinomialPoly n p q).eval r = 0) :
    lo < r ∧ r < hi := by
  have hlo_lt : lo < r := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | rfl
    · have hle := hmono hAB ⟨hloA, hlo_hi.trans hhiB⟩ hlt
      dsimp only at hle
      linarith
    · linarith
  have hr_lt : r < hi := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | rfl
    · have hle := hmono ⟨hloA.trans hlo_hi, hhiB⟩ hAB hlt
      dsimp only at hle
      linarith
    · linarith
  exact ⟨hlo_lt, hr_lt⟩

private lemma trinomial_strictAntiOn_pos {n : ℕ} {p q A B : ℝ}
    (hA : 0 ≤ A) (hderiv : (n : ℝ) * B ^ (n - 1) + p < 0) :
    StrictAntiOn (fun x ↦ (trinomialPoly n p q).eval x) (Set.Icc A B) := by
  intro x hx y hy hxy
  dsimp only
  rw [trinomialPoly_eval, trinomialPoly_eval]
  have hpow : y ^ n - x ^ n ≤ (y - x) * ((n : ℝ) * B ^ (n - 1)) := by
    have hx_nn : 0 ≤ x := hA.trans hx.1
    have hy_nn : 0 ≤ y := hA.trans hy.1
    have hyd : y ^ n - x ^ n = (y - x) * ∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i) := by
      have h1 := geom_sum₂_mul y x n
      have hsum : (∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i)) * (y - x) = y ^ n - x ^ n := by
        simpa [mul_comm] using h1
      linarith
    have hsum_le : ∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i) ≤ (n : ℝ) * B ^ (n - 1) := by
      have hterm : ∀ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i) ≤ B ^ (n - 1) := by
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        calc
          y ^ i * x ^ (n - 1 - i) ≤ B ^ i * B ^ (n - 1 - i) :=
            mul_le_mul (pow_le_pow_left₀ hy_nn hy.2 i) (pow_le_pow_left₀ hx_nn hx.2 _)
              (pow_nonneg hx_nn _) (pow_nonneg ((hA.trans hy.1).trans hy.2) i)
          _ = B ^ (i + (n - 1 - i)) := (pow_add B i (n - 1 - i)).symm
          _ = B ^ (n - 1) := by congr 1; omega
      calc
        ∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i)
          ≤ ∑ _i ∈ Finset.range n, B ^ (n - 1) := Finset.sum_le_sum hterm
        _ = (n : ℝ) * B ^ (n - 1) := by simp
    rw [hyd]
    exact mul_le_mul_of_nonneg_left hsum_le (by linarith)
  have hsub : 0 < y - x := by linarith
  nlinarith

private lemma trinomial_strictMonoOn_nonpos {n : ℕ} {p q A B : ℝ}
    (hB : B ≤ 0) (hp : (n : ℝ) * |A| ^ (n - 1) < p) :
    StrictMonoOn (fun x ↦ (trinomialPoly n p q).eval x) (Set.Icc A B) := by
  intro x hx y hy hxy
  dsimp only
  rw [trinomialPoly_eval, trinomialPoly_eval]
  have hx_abs : |x| ≤ |A| := by
    rw [abs_le]
    have hA_neg : -|A| ≤ A := neg_abs_le A
    have hB_le : B ≤ |A| := hB.trans (abs_nonneg A)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_abs : |y| ≤ |A| := by
    rw [abs_le]
    have hA_neg : -|A| ≤ A := neg_abs_le A
    have hB_le : B ≤ |A| := hB.trans (abs_nonneg A)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpow : |y ^ n - x ^ n| ≤ (y - x) * ((n : ℝ) * |A| ^ (n - 1)) := by
    have hyd : y ^ n - x ^ n = (y - x) * ∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i) := by
      have h1 := geom_sum₂_mul y x n
      linarith
    rw [hyd, abs_mul, abs_of_pos (by linarith : 0 < y - x)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range n, |y ^ i * x ^ (n - 1 - i)| ≤ |A| ^ (n - 1) := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      rw [abs_mul, abs_pow, abs_pow]
      calc
        |y| ^ i * |x| ^ (n - 1 - i) ≤ |A| ^ i * |A| ^ (n - 1 - i) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy_abs i)
            (pow_le_pow_left₀ (abs_nonneg x) hx_abs _) (pow_nonneg (abs_nonneg x) _)
            (pow_nonneg (abs_nonneg A) i)
        _ = |A| ^ (i + (n - 1 - i)) := (pow_add |A| i (n - 1 - i)).symm
        _ = |A| ^ (n - 1) := by congr 1; omega
    calc
      ∑ i ∈ Finset.range n, |y ^ i * x ^ (n - 1 - i)|
        ≤ ∑ _i ∈ Finset.range n, |A| ^ (n - 1) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * |A| ^ (n - 1) := by simp
  have hneg := (abs_le.mp hpow).1
  have hsub : 0 < y - x := by linarith
  nlinarith

private lemma rEff1_eq_of_strictAnti {n : ℕ} (hn : 2 ≤ n) {p q R B r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hmaj :
      (discCoeff n / betaDenom n) * R + (1 / betaDenom n) * R * (1 / 10) +
          (discCoeff n / betaDenom n) * ((1 + 1 / 10 : ℝ) ^ n - 1 - (n : ℝ) * (1 / 10)) ≤
        1 / 10)
    (hχ : |chiParam n p (qEff1 n q)| < R)
    (hpref_nn : 0 ≤ -(qEff1 n q / p)) (hpref_hi : -(qEff1 n q / p) * (11 / 10) ≤ B)
    (hanti : StrictAntiOn (fun x ↦ (trinomialPoly n p q).eval x) (Set.Icc 0 B))
    (hr_mem : r ∈ Set.Icc (0 : ℝ) B) (hr_eval : (trinomialPoly n p q).eval r = 0) :
    (seriesG3 ℝ n).OnOpenDisc R ∧ rEff1 n p q = r := by
  obtain ⟨hdisc, hbd, hroot⟩ := rEff1_eval_trinomial_real_of_majorant hn hR (by norm_num) hmaj
  have h1m : 1 - chiParam n p (qEff1 n q) ≠ 0 := by
    rcases abs_lt.mp hχ with ⟨_, hlt⟩
    linarith
  have heval : (trinomialPoly n p q).eval (rEff1 n p q) = 0 := hroot hp hq h1m hχ
  have hy : 9 / 10 ≤ (seriesG3 ℝ n).evalAt (chiParam n p (qEff1 n q)) ∧
      (seriesG3 ℝ n).evalAt (chiParam n p (qEff1 n q)) ≤ 11 / 10 := by
    rcases abs_sub_le_iff.mp (hbd _ hχ) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hmem : rEff1 n p q ∈ Set.Icc (0 : ℝ) B := by
    rw [rEff1_def]
    refine ⟨mul_nonneg hpref_nn (by linarith [hy.1]), ?_⟩
    exact (mul_le_mul_of_nonneg_left hy.2 hpref_nn).trans hpref_hi
  exact ⟨hdisc, hanti.injOn hmem hr_mem (heval.trans hr_eval.symm)⟩

private lemma rEff2_eq_of_strictAnti {n : ℕ} (hn : 2 ≤ n) {p q R B r : ℝ}
    (hp : p ≠ 0) (hR : 0 ≤ R)
    (hmaj :
      (discCoeff n / betaDenom n) * R + ((n : ℝ) * discCoeff n / betaDenom n) * R * (1 / 10) +
          (discCoeff n / betaDenom n + (discCoeff n / betaDenom n) * R) *
            ((1 + 1 / 10 : ℝ) ^ n - 1 - (n : ℝ) * (1 / 10)) ≤ 1 / 10)
    (hχ : |chiHatParam n p (qEff2 n q)| < R)
    (hpref_nn : 0 ≤ -(qEff2 n q / p)) (hpref_hi : -(qEff2 n q / p) * (11 / 10) ≤ B)
    (hanti : StrictAntiOn (fun x ↦ (trinomialPoly n p q).eval x) (Set.Icc 0 B))
    (hr_mem : r ∈ Set.Icc (0 : ℝ) B) (hr_eval : (trinomialPoly n p q).eval r = 0) :
    (seriesG6 ℝ n).OnOpenDisc R ∧ rEff2 n p q = r := by
  obtain ⟨hdisc, hbd, hroot⟩ := rEff2_eval_trinomial_real_of_majorant hn hR (by norm_num) hmaj
  have heval : (trinomialPoly n p q).eval (rEff2 n p q) = 0 := hroot hp hχ
  have hy : 9 / 10 ≤ (seriesG6 ℝ n).evalAt (chiHatParam n p (qEff2 n q)) ∧
      (seriesG6 ℝ n).evalAt (chiHatParam n p (qEff2 n q)) ≤ 11 / 10 := by
    rcases abs_sub_le_iff.mp (hbd _ hχ) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hmem : rEff2 n p q ∈ Set.Icc (0 : ℝ) B := by
    rw [rEff2_def]
    refine ⟨mul_nonneg hpref_nn (by linarith [hy.1]), ?_⟩
    exact (mul_le_mul_of_nonneg_left hy.2 hpref_nn).trans hpref_hi
  exact ⟨hdisc, hanti.injOn hmem hr_mem (heval.trans hr_eval.symm)⟩

private lemma seriesG1_eq_of_strictMono {n : ℕ} (hn : 1 ≤ n) {p q R r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hD : trinomialDiscriminant n p q ≠ 0) (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hmaj :
      discCoeff n * R + |1 - (n : ℝ) * discCoeff n| * R * (1 / 10) +
          discCoeff n * R * ((1 + 1 / 10 : ℝ) ^ n - 1 - (n : ℝ) * (1 / 10)) ≤ 1 / 10)
    (hη : |etaParam n p q| < R) (hpref : -(q / p) = -1 / 3)
    (hmono : StrictMonoOn (fun x ↦ (trinomialPoly n p q).eval x) (Set.Icc (-1 / 2) 0))
    (hr_mem : r ∈ Set.Icc (-1 / 2 : ℝ) 0) (hr_eval : (trinomialPoly n p q).eval r = 0) :
    (seriesG1 ℝ n).OnOpenDisc R ∧ -(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q) = r := by
  obtain ⟨hdisc, hbd, hroot⟩ := seriesG1_eval_trinomial_real_of_majorant hn hR (by norm_num) hmaj
  have h1m : 1 - etaParam n p q ≠ 0 := by
    rcases abs_lt.mp hη with ⟨_, hlt⟩
    linarith
  have heval : (trinomialPoly n p q).eval (-(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q)) = 0 :=
    hroot hp hq hD h1m hη
  have hy : 9 / 10 ≤ (seriesG1 ℝ n).evalAt (etaParam n p q) ∧
      (seriesG1 ℝ n).evalAt (etaParam n p q) ≤ 11 / 10 := by
    rcases abs_sub_le_iff.mp (hbd _ hη) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hmem : -(q / p) * (seriesG1 ℝ n).evalAt (etaParam n p q) ∈ Set.Icc (-1 / 2 : ℝ) 0 := by
    rw [hpref]
    exact ⟨by linarith, by linarith⟩
  exact ⟨hdisc, hmono.injOn hmem hr_mem (heval.trans hr_eval.symm)⟩

/-- First Section 5 numerical example (`CC26_4.tex:888-892`): for `(p, q) = (-5, 7/2)` and
`n = 3, 4, 5`, eqs. (3.26) (`rEff1`), (4.11) (`rEff2`), (5.1) (`fcSeries`), and (5.3)
(`Hypergeometric.generalized`) all converge on open discs containing their arguments and equal the
same trinomial root matching `0.803908`, `0.770482`, `0.746303` within `5 × 10⁻⁷`. -/
theorem fc_example_neg_five_seven_halves :
    let p : ℝ := -5
    let q : ℝ := 7 / 2
    let r3 := -(q / p) * Hypergeometric.generalized (fcUpper 3) (fcLower 3) (fcParam 3 p q)
    let r4 := -(q / p) * Hypergeometric.generalized (fcUpper 4) (fcLower 4) (fcParam 4 p q)
    let r5 := -(q / p) * Hypergeometric.generalized (fcUpper 5) (fcLower 5) (fcParam 5 p q)
    |fcParam 3 p q| < 1 ∧ |fcParam 4 p q| < 1 ∧ |fcParam 5 p q| < 1 ∧
      (fcSeries ℝ 3).OnOpenDisc (discCoeff 3) ∧ |fcArg 3 p q| < discCoeff (K := ℝ) 3 ∧
      (fcSeries ℝ 4).OnOpenDisc (discCoeff 4) ∧ |fcArg 4 p q| < discCoeff (K := ℝ) 4 ∧
      (fcSeries ℝ 5).OnOpenDisc (discCoeff 5) ∧ |fcArg 5 p q| < discCoeff (K := ℝ) 5 ∧
      r3 = -(q / p) * (fcSeries ℝ 3).evalAt (fcArg 3 p q) ∧
      r4 = -(q / p) * (fcSeries ℝ 4).evalAt (fcArg 4 p q) ∧
      r5 = -(q / p) * (fcSeries ℝ 5).evalAt (fcArg 5 p q) ∧
      (seriesG3 ℝ 3).OnOpenDisc (1 / 10) ∧ |chiParam 3 p (qEff1 3 q)| < 1 / 10 ∧
      (seriesG3 ℝ 4).OnOpenDisc (1 / 8) ∧ |chiParam 4 p (qEff1 4 q)| < 1 / 8 ∧
      (seriesG3 ℝ 5).OnOpenDisc (11 / 50) ∧ |chiParam 5 p (qEff1 5 q)| < 11 / 50 ∧
      rEff1 3 p q = r3 ∧ rEff1 4 p q = r4 ∧ rEff1 5 p q = r5 ∧
      (seriesG6 ℝ 3).OnOpenDisc (1 / 10) ∧ |chiHatParam 3 p (qEff2 3 q)| < 1 / 10 ∧
      (seriesG6 ℝ 4).OnOpenDisc (1 / 10) ∧ |chiHatParam 4 p (qEff2 4 q)| < 1 / 10 ∧
      (seriesG6 ℝ 5).OnOpenDisc (1 / 5) ∧ |chiHatParam 5 p (qEff2 5 q)| < 1 / 5 ∧
      rEff2 3 p q = r3 ∧ rEff2 4 p q = r4 ∧ rEff2 5 p q = r5 ∧
      (trinomialPoly 3 p q).eval r3 = 0 ∧
      (trinomialPoly 4 p q).eval r4 = 0 ∧
      (trinomialPoly 5 p q).eval r5 = 0 ∧
      |r3 - 803908 / 1000000| < 1 / 2000000 ∧
      |r4 - 770482 / 1000000| < 1 / 2000000 ∧
      |r5 - 746303 / 1000000| < 1 / 2000000 := by
  intro p q r3 r4 r5
  have hz3 : |fcParam 3 p q| < 1 := by rw [fcParam_def]; norm_num
  have hz4 : |fcParam 4 p q| < 1 := by rw [fcParam_def]; norm_num
  have hz5 : |fcParam 5 p q| < 1 := by rw [fcParam_def]; norm_num
  have heq3 : r3 = -(q / p) * (fcSeries ℝ 3).evalAt (fcArg 3 p q) := by
    dsimp only [r3]; rw [fcHypergeometric_eq_evalAt_fcSeries (by norm_num) hz3]
  have heq4 : r4 = -(q / p) * (fcSeries ℝ 4).evalAt (fcArg 4 p q) := by
    dsimp only [r4]; rw [fcHypergeometric_eq_evalAt_fcSeries (by norm_num) hz4]
  have heq5 : r5 = -(q / p) * (fcSeries ℝ 5).evalAt (fcArg 5 p q) := by
    dsimp only [r5]; rw [fcHypergeometric_eq_evalAt_fcSeries (by norm_num) hz5]
  have hroot3 : (trinomialPoly 3 p q).eval r3 = 0 :=
    fcHypergeometric_eval_trinomial_real (by norm_num) (by norm_num) hz3
  have hroot4 : (trinomialPoly 4 p q).eval r4 = 0 :=
    fcHypergeometric_eval_trinomial_real (by norm_num) (by norm_num) hz4
  have hroot5 : (trinomialPoly 5 p q).eval r5 = 0 :=
    fcHypergeometric_eval_trinomial_real (by norm_num) (by norm_num) hz5
  have hu3 : 0 ≤ fcArg 3 p q ∧ |fcArg 3 p q| < discCoeff (K := ℝ) 3 :=
    ⟨by rw [fcArg_def]; norm_num, (abs_fcArg_lt_discCoeff_iff (by norm_num) p q).mpr hz3⟩
  have hu4 : 0 ≤ fcArg 4 p q ∧ |fcArg 4 p q| < discCoeff (K := ℝ) 4 :=
    ⟨by rw [fcArg_def]; norm_num, (abs_fcArg_lt_discCoeff_iff (by norm_num) p q).mpr hz4⟩
  have hu5 : 0 ≤ fcArg 5 p q ∧ |fcArg 5 p q| < discCoeff (K := ℝ) 5 :=
    ⟨by rw [fcArg_def]; norm_num, (abs_fcArg_lt_discCoeff_iff (by norm_num) p q).mpr hz5⟩
  have hb3 := (abs_evalAt_fcSeries_sub_one_le (by norm_num) hu3.2).2 hu3.1
  have hb4 := (abs_evalAt_fcSeries_sub_one_le (by norm_num) hu4.2).2 hu4.1
  have hb5 := (abs_evalAt_fcSeries_sub_one_le (by norm_num) hu5.2).2 hu5.1
  have hr3_mem : r3 ∈ Set.Icc (7 / 10 : ℝ) (21 / 20) := by
    rw [heq3, show -(q / p) = (7 / 10 : ℝ) by norm_num]
    norm_num at hb3; exact ⟨by linarith, by linarith⟩
  have hr4_mem : r4 ∈ Set.Icc (7 / 10 : ℝ) (21 / 20) := by
    rw [heq4, show -(q / p) = (7 / 10 : ℝ) by norm_num]
    norm_num at hb4; exact ⟨by linarith, by linarith⟩
  have hr5_mem : r5 ∈ Set.Icc (7 / 10 : ℝ) (7 / 8) := by
    rw [heq5, show -(q / p) = (7 / 10 : ℝ) by norm_num]
    norm_num at hb5; exact ⟨by linarith, by linarith⟩
  have hanti3 := trinomial_strictAntiOn_pos (n := 3) (p := p) (q := q) (A := 0)
    (B := 21 / 20) (le_refl 0) (by norm_num)
  have hanti4 := trinomial_strictAntiOn_pos (n := 4) (p := p) (q := q) (A := 0)
    (B := 21 / 20) (le_refl 0) (by norm_num)
  have hanti5 := trinomial_strictAntiOn_pos (n := 5) (p := p) (q := q) (A := 0)
    (B := 7 / 8) (le_refl 0) (by norm_num)
  have hr3_mem0 : r3 ∈ Set.Icc (0 : ℝ) (21 / 20) := ⟨by linarith [hr3_mem.1], hr3_mem.2⟩
  have hr4_mem0 : r4 ∈ Set.Icc (0 : ℝ) (21 / 20) := ⟨by linarith [hr4_mem.1], hr4_mem.2⟩
  have hr5_mem0 : r5 ∈ Set.Icc (0 : ℝ) (7 / 8) := ⟨by linarith [hr5_mem.1], hr5_mem.2⟩
  have hiso3 := root_iso_of_strictAnti hr3_mem0
    (by norm_num : (0 : ℝ) ≤ 803908 / 1000000 - 1 / 2000000)
    (by norm_num) (by norm_num : (803908 / 1000000 + 1 / 2000000 : ℝ) ≤ 21 / 20) hanti3
    (by rw [trinomialPoly_eval]; norm_num) (by rw [trinomialPoly_eval]; norm_num) hroot3
  have hiso4 := root_iso_of_strictAnti hr4_mem0
    (by norm_num : (0 : ℝ) ≤ 770482 / 1000000 - 1 / 2000000)
    (by norm_num) (by norm_num : (770482 / 1000000 + 1 / 2000000 : ℝ) ≤ 21 / 20) hanti4
    (by rw [trinomialPoly_eval]; norm_num) (by rw [trinomialPoly_eval]; norm_num) hroot4
  have hiso5 := root_iso_of_strictAnti hr5_mem0
    (by norm_num : (0 : ℝ) ≤ 746303 / 1000000 - 1 / 2000000)
    (by norm_num) (by norm_num : (746303 / 1000000 + 1 / 2000000 : ℝ) ≤ 7 / 8) hanti5
    (by rw [trinomialPoly_eval]; norm_num) (by rw [trinomialPoly_eval]; norm_num) hroot5
  have hc3 : |chiParam 3 p (qEff1 3 q)| < 1 / 10 := by
    rw [chiParam_def, trinomialDiscriminant_def, qEff1_def, discCoeff_def]; norm_num
  have hc4 : |chiParam 4 p (qEff1 4 q)| < 1 / 8 := by
    rw [chiParam_def, trinomialDiscriminant_def, qEff1_def, discCoeff_def]; norm_num
  have hc5 : |chiParam 5 p (qEff1 5 q)| < 11 / 50 := by
    rw [chiParam_def, trinomialDiscriminant_def, qEff1_def, discCoeff_def]; norm_num
  have hch3 : |chiHatParam 3 p (qEff2 3 q)| < 1 / 10 := by
    rw [chiHatParam_def, trinomialDiscriminant_def, qEff2_def, discCoeff_def]; norm_num
  have hch4 : |chiHatParam 4 p (qEff2 4 q)| < 1 / 10 := by
    rw [chiHatParam_def, trinomialDiscriminant_def, qEff2_def, discCoeff_def]; norm_num
  have hch5 : |chiHatParam 5 p (qEff2 5 q)| < 1 / 5 := by
    rw [chiHatParam_def, trinomialDiscriminant_def, qEff2_def, discCoeff_def]; norm_num
  obtain ⟨hg3_3, heff1_3⟩ := rEff1_eq_of_strictAnti (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num : q ≠ 0) (by norm_num) (by norm_num)
    (by rw [betaDenom_def, discCoeff_def]; norm_num) hc3
    (by rw [qEff1_def, discCoeff_def]; norm_num) (by rw [qEff1_def, discCoeff_def]; norm_num)
    hanti3 hr3_mem0 hroot3
  obtain ⟨hg3_4, heff1_4⟩ := rEff1_eq_of_strictAnti (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num : q ≠ 0) (by norm_num) (by norm_num)
    (by rw [betaDenom_def, discCoeff_def]; norm_num) hc4
    (by rw [qEff1_def, discCoeff_def]; norm_num) (by rw [qEff1_def, discCoeff_def]; norm_num)
    hanti4 hr4_mem0 hroot4
  obtain ⟨hg3_5, heff1_5⟩ := rEff1_eq_of_strictAnti (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num : q ≠ 0) (by norm_num) (by norm_num)
    (by rw [betaDenom_def, discCoeff_def]; norm_num) hc5
    (by rw [qEff1_def, discCoeff_def]; norm_num) (by rw [qEff1_def, discCoeff_def]; norm_num)
    hanti5 hr5_mem0 hroot5
  obtain ⟨hg6_3, heff2_3⟩ := rEff2_eq_of_strictAnti (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num) (by rw [betaDenom_def, discCoeff_def]; norm_num) hch3
    (by rw [qEff2_def, discCoeff_def]; norm_num) (by rw [qEff2_def, discCoeff_def]; norm_num)
    hanti3 hr3_mem0 hroot3
  obtain ⟨hg6_4, heff2_4⟩ := rEff2_eq_of_strictAnti (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num) (by rw [betaDenom_def, discCoeff_def]; norm_num) hch4
    (by rw [qEff2_def, discCoeff_def]; norm_num) (by rw [qEff2_def, discCoeff_def]; norm_num)
    hanti4 hr4_mem0 hroot4
  obtain ⟨hg6_5, heff2_5⟩ := rEff2_eq_of_strictAnti (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num) (by rw [betaDenom_def, discCoeff_def]; norm_num) hch5
    (by rw [qEff2_def, discCoeff_def]; norm_num) (by rw [qEff2_def, discCoeff_def]; norm_num)
    hanti5 hr5_mem0 hroot5
  exact ⟨hz3, hz4, hz5, (fcSeries_onOpenDisc (by norm_num : 2 ≤ 3)).1, hu3.2,
    (fcSeries_onOpenDisc (by norm_num : 2 ≤ 4)).1, hu4.2,
    (fcSeries_onOpenDisc (by norm_num : 2 ≤ 5)).1, hu5.2, heq3, heq4, heq5, hg3_3, hc3, hg3_4,
    hc4, hg3_5, hc5, heff1_3, heff1_4, heff1_5, hg6_3, hch3, hg6_4, hch4, hg6_5, hch5,
    heff2_3, heff2_4, heff2_5, hroot3, hroot4, hroot5,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- Second Section 5 numerical example (`CC26_4.tex:897-903`): for `(p, q) = (6, 2)` and
`n = 3, 4, 5`, eqs. (3.2) (`-(q / p) * G₁(η)`), (5.1) (`fcSeries`), and (5.3)
(`Hypergeometric.generalized`) all converge on open discs containing their arguments and equal the
same trinomial root matching `-0.327480`, `-0.335444`, `-0.332654` within `5 × 10⁻⁷`. -/
theorem fc_example_six_two :
    let p : ℝ := 6
    let q : ℝ := 2
    let r3 := -(q / p) * Hypergeometric.generalized (fcUpper 3) (fcLower 3) (fcParam 3 p q)
    let r4 := -(q / p) * Hypergeometric.generalized (fcUpper 4) (fcLower 4) (fcParam 4 p q)
    let r5 := -(q / p) * Hypergeometric.generalized (fcUpper 5) (fcLower 5) (fcParam 5 p q)
    |fcParam 3 p q| < 1 ∧ |fcParam 4 p q| < 1 ∧ |fcParam 5 p q| < 1 ∧
      (fcSeries ℝ 3).OnOpenDisc (discCoeff 3) ∧ |fcArg 3 p q| < discCoeff (K := ℝ) 3 ∧
      (fcSeries ℝ 4).OnOpenDisc (discCoeff 4) ∧ |fcArg 4 p q| < discCoeff (K := ℝ) 4 ∧
      (fcSeries ℝ 5).OnOpenDisc (discCoeff 5) ∧ |fcArg 5 p q| < discCoeff (K := ℝ) 5 ∧
      r3 = -(q / p) * (fcSeries ℝ 3).evalAt (fcArg 3 p q) ∧
      r4 = -(q / p) * (fcSeries ℝ 4).evalAt (fcArg 4 p q) ∧
      r5 = -(q / p) * (fcSeries ℝ 5).evalAt (fcArg 5 p q) ∧
      (seriesG1 ℝ 3).OnOpenDisc (1 / 8) ∧ |etaParam 3 p q| < 1 / 8 ∧
      (seriesG1 ℝ 4).OnOpenDisc (1 / 8) ∧ |etaParam 4 p q| < 1 / 8 ∧
      (seriesG1 ℝ 5).OnOpenDisc (1 / 8) ∧ |etaParam 5 p q| < 1 / 8 ∧
      -(q / p) * (seriesG1 ℝ 3).evalAt (etaParam 3 p q) = r3 ∧
      -(q / p) * (seriesG1 ℝ 4).evalAt (etaParam 4 p q) = r4 ∧
      -(q / p) * (seriesG1 ℝ 5).evalAt (etaParam 5 p q) = r5 ∧
      (trinomialPoly 3 p q).eval r3 = 0 ∧
      (trinomialPoly 4 p q).eval r4 = 0 ∧
      (trinomialPoly 5 p q).eval r5 = 0 ∧
      |r3 - (-327480 / 1000000)| < 1 / 2000000 ∧
      |r4 - (-335444 / 1000000)| < 1 / 2000000 ∧
      |r5 - (-332654 / 1000000)| < 1 / 2000000 := by
  intro p q r3 r4 r5
  have hz3 : |fcParam 3 p q| < 1 := by rw [fcParam_def]; norm_num
  have hz4 : |fcParam 4 p q| < 1 := by rw [fcParam_def]; norm_num
  have hz5 : |fcParam 5 p q| < 1 := by rw [fcParam_def]; norm_num
  have heq3 : r3 = -(q / p) * (fcSeries ℝ 3).evalAt (fcArg 3 p q) := by
    dsimp only [r3]; rw [fcHypergeometric_eq_evalAt_fcSeries (by norm_num) hz3]
  have heq4 : r4 = -(q / p) * (fcSeries ℝ 4).evalAt (fcArg 4 p q) := by
    dsimp only [r4]; rw [fcHypergeometric_eq_evalAt_fcSeries (by norm_num) hz4]
  have heq5 : r5 = -(q / p) * (fcSeries ℝ 5).evalAt (fcArg 5 p q) := by
    dsimp only [r5]; rw [fcHypergeometric_eq_evalAt_fcSeries (by norm_num) hz5]
  have hroot3 : (trinomialPoly 3 p q).eval r3 = 0 :=
    fcHypergeometric_eval_trinomial_real (by norm_num) (by norm_num) hz3
  have hroot4 : (trinomialPoly 4 p q).eval r4 = 0 :=
    fcHypergeometric_eval_trinomial_real (by norm_num) (by norm_num) hz4
  have hroot5 : (trinomialPoly 5 p q).eval r5 = 0 :=
    fcHypergeometric_eval_trinomial_real (by norm_num) (by norm_num) hz5
  have hu3 := (abs_fcArg_lt_discCoeff_iff (by norm_num) p q).mpr hz3
  have hu4 := (abs_fcArg_lt_discCoeff_iff (by norm_num) p q).mpr hz4
  have hu5 := (abs_fcArg_lt_discCoeff_iff (by norm_num) p q).mpr hz5
  have hb3 := (abs_evalAt_fcSeries_sub_one_le (by norm_num) hu3).1
  have hb4 := (abs_evalAt_fcSeries_sub_one_le (by norm_num) hu4).1
  have hb5 := (abs_evalAt_fcSeries_sub_one_le (by norm_num) hu5).1
  have hr3_mem : r3 ∈ Set.Icc (-1 / 2 : ℝ) 0 := by
    rw [heq3, show -(q / p) = (-1 / 3 : ℝ) by norm_num]
    norm_num at hb3
    rcases abs_sub_le_iff.mp hb3 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hr4_mem : r4 ∈ Set.Icc (-1 / 2 : ℝ) 0 := by
    rw [heq4, show -(q / p) = (-1 / 3 : ℝ) by norm_num]
    norm_num at hb4
    rcases abs_sub_le_iff.mp hb4 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hr5_mem : r5 ∈ Set.Icc (-1 / 2 : ℝ) 0 := by
    rw [heq5, show -(q / p) = (-1 / 3 : ℝ) by norm_num]
    norm_num at hb5
    rcases abs_sub_le_iff.mp hb5 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hmono3 := trinomial_strictMonoOn_nonpos (n := 3) (p := p) (q := q) (A := -1 / 2)
    (B := 0) (by norm_num) (by norm_num)
  have hmono4 := trinomial_strictMonoOn_nonpos (n := 4) (p := p) (q := q) (A := -1 / 2)
    (B := 0) (by norm_num) (by norm_num)
  have hmono5 := trinomial_strictMonoOn_nonpos (n := 5) (p := p) (q := q) (A := -1 / 2)
    (B := 0) (by norm_num) (by norm_num)
  have hiso3 := root_iso_of_strictMono hr3_mem
    (by norm_num : (-1 / 2 : ℝ) ≤ -327480 / 1000000 - 1 / 2000000)
    (by norm_num) (by norm_num : (-327480 / 1000000 + 1 / 2000000 : ℝ) ≤ 0) hmono3
    (by rw [trinomialPoly_eval]; norm_num) (by rw [trinomialPoly_eval]; norm_num) hroot3
  have hiso4 := root_iso_of_strictMono hr4_mem
    (by norm_num : (-1 / 2 : ℝ) ≤ -335444 / 1000000 - 1 / 2000000)
    (by norm_num) (by norm_num : (-335444 / 1000000 + 1 / 2000000 : ℝ) ≤ 0) hmono4
    (by rw [trinomialPoly_eval]; norm_num) (by rw [trinomialPoly_eval]; norm_num) hroot4
  have hiso5 := root_iso_of_strictMono hr5_mem
    (by norm_num : (-1 / 2 : ℝ) ≤ -332654 / 1000000 - 1 / 2000000)
    (by norm_num) (by norm_num : (-332654 / 1000000 + 1 / 2000000 : ℝ) ≤ 0) hmono5
    (by rw [trinomialPoly_eval]; norm_num) (by rw [trinomialPoly_eval]; norm_num) hroot5
  have het3 : |etaParam 3 p q| < 1 / 8 := by
    rw [etaParam_def, trinomialDiscriminant_def]; norm_num
  have het4 : |etaParam 4 p q| < 1 / 8 := by
    rw [etaParam_def, trinomialDiscriminant_def]; norm_num
  have het5 : |etaParam 5 p q| < 1 / 8 := by
    rw [etaParam_def, trinomialDiscriminant_def]; norm_num
  obtain ⟨hg1_3, heqG1_3⟩ := seriesG1_eq_of_strictMono (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num : q ≠ 0) (by rw [trinomialDiscriminant_def]; norm_num)
    (by norm_num) (by norm_num) (by rw [discCoeff_def]; norm_num) het3
    (by norm_num) hmono3 hr3_mem hroot3
  obtain ⟨hg1_4, heqG1_4⟩ := seriesG1_eq_of_strictMono (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num : q ≠ 0) (by rw [trinomialDiscriminant_def]; norm_num)
    (by norm_num) (by norm_num) (by rw [discCoeff_def]; norm_num) het4
    (by norm_num) hmono4 hr4_mem hroot4
  obtain ⟨hg1_5, heqG1_5⟩ := seriesG1_eq_of_strictMono (by norm_num) (by norm_num : p ≠ 0)
    (by norm_num : q ≠ 0) (by rw [trinomialDiscriminant_def]; norm_num)
    (by norm_num) (by norm_num) (by rw [discCoeff_def]; norm_num) het5
    (by norm_num) hmono5 hr5_mem hroot5
  exact ⟨hz3, hz4, hz5, (fcSeries_onOpenDisc (by norm_num : 2 ≤ 3)).1, hu3,
    (fcSeries_onOpenDisc (by norm_num : 2 ≤ 4)).1, hu4,
    (fcSeries_onOpenDisc (by norm_num : 2 ≤ 5)).1, hu5, heq3, heq4, heq5, hg1_3, het3, hg1_4,
    het4, hg1_5, het5, heqG1_3, heqG1_4, heqG1_5, hroot3, hroot4, hroot5,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

end FussCatalanHypergeometric

/-! ### Section 6: Moebius Parameter Relations and `n = 3` Kummer Transforms -/

section Section6Comments

/-- Section 6 Moebius parameter relations (`CC26_4.tex:933-950`) linking the Fuss–Catalan
argument `z = fcParam n p q`, the discriminant parameters `χ, χ̂`, and the inverse-discriminant
parameters `η, η̂`. -/
theorem section6_moebius_relations {K : Type*} [Field K] {n : ℕ} {p q : K}
    (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0)
    (hB : (n : K) ^ n * q ^ (n - 1) ≠ 0)
    (hD : trinomialDiscriminant n p q ≠ 0) :
    1 - fcParam n p q = chiHatParam n p q ∧
      fcParam n p q / (fcParam n p q - 1) = etaParam n p q ∧
      chiParam n p q / (chiParam n p q - 1) = chiHatParam n p q ∧
      1 - etaParam n p q = etaHatParam n p q :=
  ⟨one_sub_fcParam_eq_chiHatParam hden,
   fcParam_div_sub_one_eq_etaParam hden hD,
   chiParam_div_sub_one_eq_chiHatParam hden hB,
   one_sub_etaParam_eq_etaHatParam hD⟩

/-- Section 6 Kummer–Pfaff relation (`CC26_4.tex:917-925`) at `n = 3`: transforming the
Fuss–Catalan series `₂F₁(1/3, 2/3; 3/2; z)` by `z ↦ z/(z - 1) = η` produces the inverse
discriminant hypergeometric series in `η = etaParam 3 p q`. -/
theorem section6_cubic_kummer_pfaff {p q : ℝ} (hp : p ≠ 0)
    (hD : trinomialDiscriminant 3 p q ≠ 0)
    (hz1 : -1 < fcParam 3 p q) (hz2 : fcParam 3 p q < 1 / 2) :
    -(q / p) * Hypergeometric.generalized (fcUpper 3) (fcLower 3) (fcParam 3 p q) =
      -(q / p) * (chiHatParam 3 p q) ^ (-(1 / 3 : ℝ)) *
        ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) (etaParam 3 p q) := by
  have hden : ((3 - 1 : ℕ) : ℝ) ^ (3 - 1) * p ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)
  have hc : ∀ k : ℕ, (3 / 2 : ℝ) + k ≠ 0 := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpf := real_kummer_pfaff_left (1 / 3 : ℝ) (2 / 3) hc hz1 hz2
  rw [show (3 / 2 : ℝ) - 2 / 3 = 5 / 6 by norm_num,
    fcParam_div_sub_one_eq_etaParam hden hD, one_sub_fcParam_eq_chiHatParam hden] at hpf
  rw [(fcHypergeometric_three_four_five_eq p q).1]
  have hz3 : fcParam (K := ℝ) 3 p q = -27 * q ^ 2 / (4 * p ^ 3) := by
    rw [fcParam_def]; norm_num
  rw [← hz3, hpf]
  ring

/-- Section 6 Kummer connection identity (`CC26_4.tex:913-916,924`) at `n = 3`: transforming the
Fuss–Catalan series `₂F₁(1/3, 2/3; 3/2; z)` into `1 - z = chiHatParam 3 p q` yields the
exact Birkeland discriminant branch linear combination on `z ∈ (0, 1)`. -/
theorem section6_cubic_kummer_connection {p q : ℝ} (hp : p ≠ 0)
    (hz : fcParam 3 p q ∈ Set.Ioo (0 : ℝ) 1) :
    -(q / p) * Hypergeometric.generalized (fcUpper 3) (fcLower 3) (fcParam 3 p q) =
      -(q / p) * ((3 / 2 : ℝ) *
          ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) (chiHatParam 3 p q) -
        (Real.sqrt 3 / 2 : ℝ) * (chiHatParam 3 p q) ^ ((1 / 2 : ℝ)) *
          ordinaryHypergeometric (7 / 6 : ℝ) (5 / 6) (3 / 2) (chiHatParam 3 p q)) := by
  have hden : ((3 - 1 : ℕ) : ℝ) ^ (3 - 1) * p ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)
  have hc : ∀ k : ℕ, (3 / 2 : ℝ) + k ≠ 0 := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcab : ∀ k : ℤ, (3 / 2 : ℝ) - 1 / 3 - 2 / 3 ≠ k := by
    intro k hk
    have hk' : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have hk_int : (1 : ℤ) = 2 * k := by exact_mod_cast hk'
    omega
  have hconn := real_kummer_connection_one_sub hc hcab hz
  rw [show (1 / 3 : ℝ) + 2 / 3 - 3 / 2 + 1 = 1 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 / 3 - 2 / 3 = 1 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 / 3 = 7 / 6 by norm_num,
    show (3 / 2 : ℝ) - 2 / 3 = 5 / 6 by norm_num,
    show (1 / 3 : ℝ) + 2 / 3 - 3 / 2 = -(1 / 2) by norm_num,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    gamma_ratio_birk_one_first, gamma_ratio_birk_one_second,
    one_sub_fcParam_eq_chiHatParam hden] at hconn
  rw [(fcHypergeometric_three_four_five_eq p q).1]
  have hz3 : fcParam (K := ℝ) 3 p q = -27 * q ^ 2 / (4 * p ^ 3) := by
    rw [fcParam_def]; norm_num
  rw [← hz3, hconn]
  ring

end Section6Comments

end Papers.arxiv_2606_23750
