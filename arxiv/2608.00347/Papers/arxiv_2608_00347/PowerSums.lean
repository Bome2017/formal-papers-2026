module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, "Ljunggren--Jacobsthal and
   Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients", arXiv:2608.00347,
   https://arxiv.org/abs/2608.00347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00347.Kalinin
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Unit-Block Reciprocal Power Sums and $p$-Adic Recursion

Formalization of unit-block reciprocal power sums, the $p$-adic recursion, and power-sum
supercongruences from Section 3 of Kevin Calderon's
*Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*
(`arXiv:2608.00347`, `reccongruencestex.tex`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_00347.unitBlock`, `Papers.arxiv_2608_00347.unitBlockProd`,
  `Papers.arxiv_2608_00347.recipPowerSum`, `Papers.arxiv_2608_00347.recipPowerSumPadic`
* `Papers.arxiv_2608_00347.recipPowerSum_isModIntegral`,
  `Papers.arxiv_2608_00347.coe_re_recipPowerSumPadic`,
  `Papers.arxiv_2608_00347.coe_im_recipPowerSumPadic`,
  `Papers.arxiv_2608_00347.recipPowerSum_tsum_recursion`,
  `Papers.arxiv_2608_00347.powerSums_modEq`
* Shared helpers: `isUnit_padicInt_unitBlock`, `qModEq_zero_iff_dvd_recip`,
  `prod_Icc_mul_eq_prod_range`, `sum_Icc_mul_eq_sum_range`

## Source correspondence

* `reccongruencestex.tex`: `\label{eq:def-Uk}`,
  `\label{eq:H-recursion}`.

## Formalization Notes

None.
-/

public section

open QuadraticAlgebra
open scoped Finset QuadraticAlgebra

namespace Papers.arxiv_2608_00347

/-! ### 2. Unit-Block Reciprocal Power Sums and $p$-Adic Recursion -/

section PowerSums

/-- Unit block $\mathcal{U}_k = \{x + iy : 1 \le x, y \le p^k,\ \neg(p \mid x \land p \mid y)\}$
in `QuadraticAlgebra ℤ (-1) 0`. -/
@[expose] def unitBlock (p k : ℕ) : Finset (QuadraticAlgebra ℤ (-1) 0) :=
  ((Finset.Icc 1 (p ^ k) ×ˢ Finset.Icc 1 (p ^ k)).filter
    (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2))).image (fun xy ↦ ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩)

/-- Definitional unfolding of `unitBlock`. -/
theorem unitBlock_def (p k : ℕ) : unitBlock p k =
    ((Finset.Icc 1 (p ^ k) ×ˢ Finset.Icc 1 (p ^ k)).filter
      (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2))).image (fun xy ↦ ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩) := rfl

/-- Membership characterization for `unitBlock p k`. -/
theorem mem_unitBlock_iff {p k : ℕ} {z : QuadraticAlgebra ℤ (-1) 0} :
    z ∈ unitBlock p k ↔ ∃ x ∈ Finset.Icc 1 (p ^ k), ∃ y ∈ Finset.Icc 1 (p ^ k),
      ¬ (p ∣ x ∧ p ∣ y) ∧ z = ⟨(x : ℤ), (y : ℤ)⟩ := by
  rw [unitBlock_def, Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩; simp only [Finset.mem_filter, Finset.mem_product] at hxy
    exact ⟨x, hxy.1.1, y, hxy.1.2, hxy.2, rfl⟩
  · rintro ⟨x, hx, y, hy, hnd, rfl⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hnd⟩, rfl⟩

/-- Unit-block product $G_k = \prod_{z \in \mathcal{U}_k} z$ in `QuadraticAlgebra ℤ (-1) 0`. -/
@[expose] def unitBlockProd (p k : ℕ) : QuadraticAlgebra ℤ (-1) 0 := ∏ z ∈ unitBlock p k, z

/-- Definitional unfolding of `unitBlockProd`. -/
theorem unitBlockProd_def (p k : ℕ) : unitBlockProd p k = ∏ z ∈ unitBlock p k, z := rfl

/-- Reciprocal power sum $H_j(k) = \sum_{z \in \mathcal{U}_k} z^{-j}$ in
`QuadraticAlgebra ℚ (-1) 0`. -/
@[expose] def recipPowerSum (p k j : ℕ) : QuadraticAlgebra ℚ (-1) 0 :=
  ∑ z ∈ unitBlock p k, (rectToRat z)⁻¹ ^ j

/-- Definitional unfolding of `recipPowerSum`. -/
theorem recipPowerSum_def (p k j : ℕ) :
    recipPowerSum p k j = ∑ z ∈ unitBlock p k, (rectToRat z)⁻¹ ^ j := rfl

/-- $p$-adic reciprocal power sum $H_j(k)$ in `QuadraticAlgebra ℤ_[p] (-1) 0`. -/
@[expose] noncomputable def recipPowerSumPadic (p k j : ℕ) [Fact p.Prime] :
    QuadraticAlgebra ℤ_[p] (-1) 0 :=
  ∑ z ∈ unitBlock p k,
    Ring.inverse (⟨(z.re : ℤ_[p]), (z.im : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] (-1) 0) ^ j

/-- Definitional unfolding of `recipPowerSumPadic`. -/
theorem recipPowerSumPadic_def (p k j : ℕ) [Fact p.Prime] :
    recipPowerSumPadic p k j = ∑ z ∈ unitBlock p k,
      Ring.inverse (⟨(z.re : ℤ_[p]), (z.im : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] (-1) 0) ^ j := rfl

/-- Every element of `unitBlock p k` maps to a unit in `QuadraticAlgebra ℤ_[p] (-1) 0` when
`p % 4 = 3`. -/
theorem isUnit_padicInt_unitBlock {p k : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) {z : QuadraticAlgebra ℤ (-1) 0} (hz : z ∈ unitBlock p k) :
    IsUnit (rectToPadicInt p z) := by
  obtain ⟨_, _, _, _, hnd, rfl⟩ := mem_unitBlock_iff.mp hz
  exact isUnit_padicInt_nat (not_dvd_sq_add_sq hp.out hp4 hnd)

private lemma toPadicI_recipPowerSum {p k j : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    toPadicI p (recipPowerSum p k j) = padicCoeHom p (recipPowerSumPadic p k j) := by
  rw [recipPowerSum_def, recipPowerSumPadic_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [map_pow, map_pow, ← padicCoeHom_inv_rect (isUnit_padicInt_unitBlock hp4 hz)]; rfl

/-- For every prime `p % 4 = 3` and `k, j : ℕ`, `recipPowerSum p k j` is $p$-integral. -/
theorem recipPowerSum_isModIntegral {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (k j : ℕ) :
    IsModIntegral p (recipPowerSum p k j) := by
  have : Fact p.Prime := ⟨hp⟩; exact isModInt_of_toPadicI_eq (toPadicI_recipPowerSum hp4)

/-- Real coordinate compatibility between `recipPowerSumPadic` and `recipPowerSum`. -/
theorem coe_re_recipPowerSumPadic {p k j : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ((recipPowerSumPadic p k j).re : ℚ_[p]) = ((recipPowerSum p k j).re : ℚ_[p]) :=
  (congrArg re (toPadicI_recipPowerSum hp4)).symm

/-- Imaginary coordinate compatibility between `recipPowerSumPadic` and `recipPowerSum`. -/
theorem coe_im_recipPowerSumPadic {p k j : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ((recipPowerSumPadic p k j).im : ℚ_[p]) = ((recipPowerSum p k j).im : ℚ_[p]) :=
  (congrArg im (toPadicI_recipPowerSum hp4)).symm

/-- `QModEq (p ^ r) (recipPowerSum p k j) 0` holds iff `(p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ r`
divides `recipPowerSumPadic p k j`. -/
theorem qModEq_zero_iff_dvd_recip {p r k j : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    QModEq (p ^ r) (recipPowerSum p k j) 0 ↔
      (p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ r ∣ recipPowerSumPadic p k j := by
  simpa only [sub_zero] using qModEq_ppow_iff_dvd_padicI (toPadicI_recipPowerSum hp4)
    ((map_zero (toPadicI p)).trans (map_zero (padicCoeHom p)).symm)

private noncomputable def blockShiftSum (p l : ℕ) [Fact p.Prime] :
    QuadraticAlgebra ℤ_[p] (-1) 0 :=
  ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
    (⟨(a : ℤ_[p]), (b : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] (-1) 0) ^ l

private lemma pow_p_dvd_sum_range_pow {p m : ℕ} [Fact p.Prime] (hm : m < p - 1) :
    (p : ℤ_[p]) ∣ ∑ a ∈ Finset.range p, (a : ℤ_[p]) ^ m := by
  have hz : (∑ a ∈ Finset.range p, (a : ZMod p) ^ m) = 0 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have h1 : ∑ a ∈ Finset.range p, (a : ZMod p) ^ m = ∑ x : ZMod p, x ^ m :=
        Finset.sum_bij (fun a _ ↦ (a : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ ha₁ _ ha₂ h ↦ by
            rw [Finset.mem_range] at ha₁ ha₂
            simpa [ZMod.val_natCast_of_lt ha₁, ZMod.val_natCast_of_lt ha₂]
              using congrArg ZMod.val h)
          (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
          fun _ _ ↦ rfl
      have h2 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ m = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m :=
        (Finset.sum_bij (fun (u : (ZMod p)ˣ) _ ↦ (u : ZMod p))
          (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Units.ext h) (fun x hx ↦ ⟨Units.mk0 x
            (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl).symm
      rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), zero_pow hm0,
        zero_add, h2, sum_units_pow_zero (F := ZMod p) (d := m) (Nat.pos_of_ne_zero hm0)
          (by rw [ZMod.card]; omega)]
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (∑ a ∈ Finset.range p, a ^ m) p).mp
    (by simpa only [Nat.cast_sum, Nat.cast_pow] using hz)
  refine ⟨(c : ℤ_[p]), ?_⟩
  simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℤ_[p]) hc

private lemma pow_p_sq_dvd_blockShiftSum {p l : ℕ} [Fact p.Prime] (hl : l < p - 1) :
    (p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ 2 ∣ blockShiftSum p l := by
  let R := QuadraticAlgebra ℤ_[p] (-1) 0
  have hpow (a b : ℕ) : (⟨(a : ℤ_[p]), (b : ℤ_[p])⟩ : R) ^ l = ∑ r ∈ Finset.range (l + 1),
      (l.choose r : R) * ω ^ (l - r) * (a : R) ^ r * (b : R) ^ (l - r) := by
    rw [show (⟨(a : ℤ_[p]), (b : ℤ_[p])⟩ : R) = algebraMap ℤ_[p] R a + ω * algebraMap ℤ_[p] R b
      from QuadraticAlgebra.ext (by dsimp [R]; ring) (by dsimp [R]; ring), add_pow]
    simp only [map_natCast]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  rw [blockShiftSum]
  simp_rw [hpow, Finset.sum_comm (s := Finset.range p) (t := Finset.range (l + 1))]
  refine Finset.dvd_sum fun r hr ↦ ?_; have hrl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hdvd (m : ℕ) (hm : m < p - 1) : (p : R) ∣ ∑ a ∈ Finset.range p, (a : R) ^ m := by
    obtain ⟨c, hc⟩ := pow_p_dvd_sum_range_pow (p := p) hm
    exact ⟨algebraMap ℤ_[p] R c, by
      simpa only [map_sum, map_pow, map_mul, map_natCast] using congrArg (algebraMap ℤ_[p] R) hc⟩
  rw [show (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
      (l.choose r : R) * ω ^ (l - r) * (a : R) ^ r * (b : R) ^ (l - r)) =
      (l.choose r : R) * ω ^ (l - r) *
        ((∑ a ∈ Finset.range p, (a : R) ^ r) * (∑ b ∈ Finset.range p, (b : R) ^ (l - r))) by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul], sq]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (hdvd r (by omega)) (hdvd (l - r) (by omega))) _

private lemma ringInverse_pow_sub_taylor_dvd {R : Type*} [CommRing R] {u v : Rˣ} {d : R}
    (hvu : (v : R) = (u : R) + d) {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    d ^ (N + 1) ∣ ((v⁻¹ : Rˣ) : R) ^ j - ∑ l ∈ Finset.range (N + 1),
      (-1 : R) ^ l * (((j + l - 1).choose l : ℕ) : R) * d ^ l * ((u⁻¹ : Rˣ) : R) ^ (j + l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let a : R := ((u⁻¹ : Rˣ) : R); let b : R := ((v⁻¹ : Rˣ) : R)
  let ξ : R := -d * a; let c : R := (u : R) * b
  have hau : a * (u : R) = 1 := by simp [a]
  have hc1 : (1 - ξ) * c = 1 := by
    calc (1 - ξ) * c = ((u : R) + d * (a * (u : R))) * b := by simp [ξ, c]; ring
      _ = 1 := by rw [hau, mul_one, ← hvu]; simp [b]
  have hStep (k n : ℕ) : (1 - ξ) * ∑ l ∈ Finset.range (n + 1),
      (((k + 1 + l).choose l : ℕ) : R) * ξ ^ l = ∑ l ∈ Finset.range (n + 1),
      (((k + l).choose l : ℕ) : R) * ξ ^ l - (((k + 1 + n).choose n : ℕ) : R) * ξ ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hch : (((k + 1 + (n + 1)).choose (n + 1) : ℕ) : R) =
          (((k + 1 + n).choose n : ℕ) : R) + (((k + (n + 1)).choose (n + 1) : ℕ) : R) := by
        have hcN : (k + 1 + (n + 1)).choose (n + 1) =
            (k + 1 + n).choose n + (k + (n + 1)).choose (n + 1) := by
          simpa [add_assoc, add_comm, add_left_comm] using Nat.choose_succ_succ (k + n + 1) n
        rw [hcN, Nat.cast_add]
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ (n + 1), hch]; ring
  have hξ_dvd (k : ℕ) : ξ ^ (N + 1) ∣
      c ^ (k + 1) - ∑ l ∈ Finset.range (N + 1), (((k + l).choose l : ℕ) : R) * ξ ^ l := by
    induction k with
    | zero =>
      refine ⟨c, ?_⟩
      calc c ^ 1 - ∑ l ∈ Finset.range (N + 1), (((0 + l).choose l : ℕ) : R) * ξ ^ l
          = c * (1 - (1 - ξ) * ∑ l ∈ Finset.range (N + 1), ξ ^ l) := by
              simp; linear_combination (∑ l ∈ Finset.range (N + 1), ξ ^ l) * hc1
        _ = ξ ^ (N + 1) * c := by rw [show (1 - ξ) * ∑ l ∈ Finset.range (N + 1), ξ ^ l =
              1 - ξ ^ (N + 1) by simpa [mul_comm] using geom_sum_mul_neg ξ (N + 1)]; ring
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      set S := ∑ l ∈ Finset.range (N + 1), (((k + 1 + l).choose l : ℕ) : R) * ξ ^ l
      set S' := ∑ l ∈ Finset.range (N + 1), (((k + l).choose l : ℕ) : R) * ξ ^ l
      have hmul : (1 - ξ) * (c ^ (k + 2) - S) =
          (c ^ (k + 1) - S') + (((k + 1 + N).choose N : ℕ) : R) * ξ ^ (N + 1) := by
        calc (1 - ξ) * (c ^ (k + 2) - S) = ((1 - ξ) * c) * c ^ (k + 1) - (1 - ξ) * S := by ring
          _ = _ := by rw [hc1, one_mul, hStep k N]; ring
      refine ⟨c * (r + (((k + 1 + N).choose N : ℕ) : R)), ?_⟩
      calc c ^ (k + 1 + 1) - S = c * ((1 - ξ) * (c ^ (k + 2) - S)) := by
            linear_combination -(c ^ (k + 2) - S) * hc1
        _ = ξ ^ (N + 1) * (c * (r + (((k + 1 + N).choose N : ℕ) : R))) := by rw [hmul, hr]; ring
  obtain ⟨r, hr⟩ := hξ_dvd m
  have hac : a * c = b := by dsimp only [c]; rw [← mul_assoc, hau, one_mul]
  have hScaled := congrArg (a ^ (m + 1) * ·) hr
  have hξp (n : ℕ) : ξ ^ n = (-1 : R) ^ n * d ^ n * a ^ n := by
    simp only [ξ, show -d * a = (-1 : R) * d * a by ring, mul_pow]
  rw [mul_sub, ← mul_pow, hac, Finset.mul_sum,
    show ∑ l ∈ Finset.range (N + 1), a ^ (m + 1) * ((((m + l).choose l : ℕ) : R) * ξ ^ l) =
      ∑ l ∈ Finset.range (N + 1), (-1 : R) ^ l * (((m + 1 + l - 1).choose l : ℕ) : R) * d ^ l *
        a ^ (m + 1 + l) from Finset.sum_congr rfl fun l _ ↦ by
        rw [show m + 1 + l - 1 = m + l by omega, hξp l, pow_add]; ring,
    show a ^ (m + 1) * (ξ ^ (N + 1) * r) = d ^ (N + 1) * ((-1 : R) ^ (N + 1) *
      a ^ (m + 1 + (N + 1)) * r) by rw [hξp (N + 1), pow_add]; ring] at hScaled
  exact ⟨_, hScaled⟩

/-- Product decomposition over `Finset.Icc 1 (m * X)` into `X` blocks of length `m`. -/
@[to_additive sum_Icc_mul_eq_sum_range
  /-- Sum decomposition over `Finset.Icc 1 (m * X)` into `X` blocks of length `m`. -/]
theorem prod_Icc_mul_eq_prod_range {M : Type*} [CommMonoid M] (m X : ℕ) (f : ℕ → M) :
    ∏ x ∈ Finset.Icc 1 (m * X), f x =
      ∏ r ∈ Finset.range X, ∏ x₀ ∈ Finset.Icc 1 m, f (r * m + x₀) := by
  induction X with
  | zero => simp
  | succ X ih =>
    have hcomm : X * m = m * X := Nat.mul_comm X m
    rw [Finset.prod_range_succ, ← ih, Nat.mul_succ,
      show Finset.Icc 1 (m * X + m) = Finset.Icc 1 (m * X) ∪ Finset.Icc (m * X + 1) (m * X + m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    exact congrArg _ (Finset.prod_bij (fun x₀ _ ↦ X * m + x₀)
      (fun _ hx₀ ↦ by simp only [Finset.mem_Icc] at hx₀ ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun x hx ↦ by simp only [Finset.mem_Icc] at hx
                     exact ⟨x - X * m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun _ _ ↦ rfl).symm

private lemma unitBlock_succ_bij {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (f : QuadraticAlgebra ℤ (-1) 0 → QuadraticAlgebra ℤ_[p] (-1) 0) :
    ∑ z ∈ unitBlock p k, f z =
      ∑ u ∈ unitBlock p (k - 1), ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
        f (u + (p : QuadraticAlgebra ℤ (-1) 0) ^ (k - 1) * ⟨(a : ℤ), (b : ℤ)⟩) := by
  have hpk_eq : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
  have hdp : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
  have hBlock (m : ℕ) (g : QuadraticAlgebra ℤ (-1) 0 → QuadraticAlgebra ℤ_[p] (-1) 0) :
      ∑ z ∈ unitBlock p m, g z = ∑ x ∈ Finset.Icc 1 (p ^ m), ∑ y ∈ Finset.Icc 1 (p ^ m),
        if ¬ (p ∣ x ∧ p ∣ y) then g ⟨(x : ℤ), (y : ℤ)⟩ else 0 := by
    rw [unitBlock_def, Finset.sum_image (injOn_mk_int _), Finset.sum_filter, Finset.sum_product]
  rw [hBlock k, hpk_eq, sum_Icc_mul_eq_sum_range]
  simp_rw [sum_Icc_mul_eq_sum_range (p ^ (k - 1)) p]
  rw [Finset.sum_comm, show (∑ x₀ ∈ Finset.Icc 1 (p ^ (k - 1)), ∑ a ∈ Finset.range p,
      ∑ b ∈ Finset.range p, ∑ y₀ ∈ Finset.Icc 1 (p ^ (k - 1)),
        if ¬ (p ∣ a * p ^ (k - 1) + x₀ ∧ p ∣ b * p ^ (k - 1) + y₀) then
          f ⟨((a * p ^ (k - 1) + x₀ : ℕ) : ℤ), ((b * p ^ (k - 1) + y₀ : ℕ) : ℤ)⟩ else 0) =
      ∑ x₀ ∈ Finset.Icc 1 (p ^ (k - 1)), ∑ y₀ ∈ Finset.Icc 1 (p ^ (k - 1)),
        ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
          if ¬ (p ∣ a * p ^ (k - 1) + x₀ ∧ p ∣ b * p ^ (k - 1) + y₀) then
            f ⟨((a * p ^ (k - 1) + x₀ : ℕ) : ℤ), ((b * p ^ (k - 1) + y₀ : ℕ) : ℤ)⟩ else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm], hBlock (k - 1)]
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
  simp_rw [not_congr (and_congr (Nat.dvd_add_right (dvd_mul_of_dvd_right hdp _))
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hdp _)))]
  by_cases hnd : p ∣ x₀ ∧ p ∣ y₀
  · simp [hnd]
  · simp only [hnd, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; rw [natCast_pow_qa]; exact QuadraticAlgebra.ext (by dsimp; ring) (by dsimp; ring)

private lemma recipPowerSumPadic_sub_taylor_dvd {p k j N : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) (hk : 2 ≤ k) (hj : 1 ≤ j) :
    (p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ ((k - 1) * (N + 1)) ∣
      recipPowerSumPadic p k j - ∑ l ∈ Finset.range (N + 1),
        (-1 : QuadraticAlgebra ℤ_[p] (-1) 0) ^ l *
          (((j + l - 1).choose l : ℕ) : QuadraticAlgebra ℤ_[p] (-1) 0) *
          (p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ ((k - 1) * l) *
          blockShiftSum p l * recipPowerSumPadic p (k - 1) (j + l) := by
  let R := QuadraticAlgebra ℤ_[p] (-1) 0
  rw [show recipPowerSumPadic p k j = ∑ z ∈ unitBlock p k, Ring.inverse (rectToPadicInt p z) ^ j
    from rfl, unitBlock_succ_bij hk]
  have hShift : ∀ u ∈ unitBlock p (k - 1), ∀ a < p, ∀ b < p,
      u + (p : QuadraticAlgebra ℤ (-1) 0) ^ (k - 1) * ⟨(a : ℤ), (b : ℤ)⟩ ∈ unitBlock p k := by
    intro u hu a ha b hb; obtain ⟨x₀, hx₀, y₀, hy₀, hnd₀, rfl⟩ := mem_unitBlock_iff.mp hu
    simp only [Finset.mem_Icc] at hx₀ hy₀
    have hpk_eq : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    have hdp : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
    have hBd {z c : ℕ} (hz : z ≤ p ^ (k - 1)) (hc : c < p) : z + p ^ (k - 1) * c ≤ p ^ k :=
      calc z + p ^ (k - 1) * c ≤ p ^ (k - 1) + p ^ (k - 1) * (p - 1) :=
            Nat.add_le_add hz (Nat.mul_le_mul_left _ (by omega))
        _ = p ^ k := by rw [hpk_eq]; zify [hp.out.one_lt.le]; ring
    exact mem_unitBlock_iff.mpr ⟨x₀ + p ^ (k - 1) * a,
      Finset.mem_Icc.mpr ⟨by omega, hBd hx₀.2 ha⟩, y₀ + p ^ (k - 1) * b,
      Finset.mem_Icc.mpr ⟨by omega, hBd hy₀.2 hb⟩, fun ⟨hdx, hdy⟩ ↦ hnd₀
        ⟨(Nat.dvd_add_left (dvd_mul_of_dvd_left hdp a)).mp hdx,
         (Nat.dvd_add_left (dvd_mul_of_dvd_left hdp b)).mp hdy⟩, by
      rw [natCast_pow_qa]; exact QuadraticAlgebra.ext (by dsimp; ring) (by dsimp; ring)⟩
  have hTerm (u : QuadraticAlgebra ℤ (-1) 0) (hu : u ∈ unitBlock p (k - 1))
      (a : ℕ) (ha : a ∈ Finset.range p) (b : ℕ) (hb : b ∈ Finset.range p) :
      (p : R) ^ ((k - 1) * (N + 1)) ∣ Ring.inverse (rectToPadicInt p
          (u + (p : QuadraticAlgebra ℤ (-1) 0) ^ (k - 1) * ⟨(a : ℤ), (b : ℤ)⟩)) ^ j -
        ∑ l ∈ Finset.range (N + 1), (-1 : R) ^ l * (((j + l - 1).choose l : ℕ) : R) *
          (p : R) ^ ((k - 1) * l) * (⟨(a : ℤ_[p]), (b : ℤ_[p])⟩ : R) ^ l *
          Ring.inverse (rectToPadicInt p u) ^ (j + l) := by
    have huU := isUnit_padicInt_unitBlock hp4 hu
    have hzuU := isUnit_padicInt_unitBlock hp4
      (hShift u hu a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb))
    let w : R := ⟨(a : ℤ_[p]), (b : ℤ_[p])⟩
    have hvu : (hzuU.unit : R) = (huU.unit : R) + (p : R) ^ (k - 1) * w := by
      simp only [IsUnit.unit_spec, map_add, map_mul, map_pow, map_natCast]; congr 1
    have hTay := ringInverse_pow_sub_taylor_dvd hvu hj N
    rw [show ((p : R) ^ (k - 1) * w) ^ (N + 1) = (p : R) ^ ((k - 1) * (N + 1)) * w ^ (N + 1) by
      rw [mul_pow, pow_mul]] at hTay
    refine (dvd_mul_right _ (w ^ (N + 1))).trans ?_
    rw [(Ring.inverse_unit hzuU.unit).symm.trans (congrArg Ring.inverse hzuU.unit_spec),
      (Ring.inverse_unit huU.unit).symm.trans (congrArg Ring.inverse huU.unit_spec)] at hTay
    refine Eq.mp (congrArg _ (congrArg (_ - ·) (Finset.sum_congr rfl fun l _ ↦ ?_))) hTay
    rw [mul_pow, ← pow_mul]; ring
  rw [show (∑ l ∈ Finset.range (N + 1), (-1 : R) ^ l * (((j + l - 1).choose l : ℕ) : R) *
        (p : R) ^ ((k - 1) * l) * blockShiftSum p l * recipPowerSumPadic p (k - 1) (j + l)) =
      ∑ u ∈ unitBlock p (k - 1), ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
        ∑ l ∈ Finset.range (N + 1), (-1 : R) ^ l * (((j + l - 1).choose l : ℕ) : R) *
          (p : R) ^ ((k - 1) * l) * (⟨(a : ℤ_[p]), (b : ℤ_[p])⟩ : R) ^ l *
          Ring.inverse (rectToPadicInt p u) ^ (j + l) by
      have hExpand (l : ℕ) : (-1 : R) ^ l * (((j + l - 1).choose l : ℕ) : R) *
          (p : R) ^ ((k - 1) * l) * blockShiftSum p l * recipPowerSumPadic p (k - 1) (j + l) =
          ∑ u ∈ unitBlock p (k - 1), ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
            (-1 : R) ^ l * (((j + l - 1).choose l : ℕ) : R) * (p : R) ^ ((k - 1) * l) *
              (⟨(a : ℤ_[p]), (b : ℤ_[p])⟩ : R) ^ l *
              Ring.inverse (rectToPadicInt p u) ^ (j + l) := by
        rw [blockShiftSum, show recipPowerSumPadic p (k - 1) (j + l) =
          ∑ u ∈ unitBlock p (k - 1), Ring.inverse (rectToPadicInt p u) ^ (j + l) from rfl,
          Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hExpand]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
  simp_rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun u hu ↦ Finset.dvd_sum fun a ha ↦ Finset.dvd_sum fun b hb ↦
    hTerm u hu a ha b hb

/-- $p$-adic recursion for `recipPowerSum`: for every prime
$p \equiv 3 \pmod 4$, $k \ge 2$, and $j \ge 1$, the series
$\sum_{\ell \ge 0} (-1)^\ell \binom{j + \ell - 1}{\ell} p^{(k-1)\ell} M_\ell H_{j+\ell}(k-1)$
converges to $H_j(k)$ in `QuadraticAlgebra ℤ_[p] (-1) 0`. -/
theorem recipPowerSum_tsum_recursion {p k j : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3)
    (hk : 2 ≤ k) (hj : 1 ≤ j) :
    let term : ℕ → QuadraticAlgebra ℤ_[p] (-1) 0 := fun l ↦
      (-1 : QuadraticAlgebra ℤ_[p] (-1) 0) ^ l *
        (((j + l - 1).choose l : ℕ) : QuadraticAlgebra ℤ_[p] (-1) 0) *
        (p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ ((k - 1) * l) *
        (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
          (⟨(a : ℤ_[p]), (b : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] (-1) 0) ^ l) *
        recipPowerSumPadic p (k - 1) (j + l)
    HasSum term (recipPowerSumPadic p k j) ∧ recipPowerSumPadic p k j = ∑' l, term l := by
  intro term; let R := QuadraticAlgebra ℤ_[p] (-1) 0
  let c : ℕ → R := fun l ↦ (-1 : R) ^ l * (((j + l - 1).choose l : ℕ) : R) *
    (p : R) ^ ((k - 1) * l - l) * blockShiftSum p l * recipPowerSumPadic p (k - 1) (j + l)
  have hc (l : ℕ) : term l = (p : R) ^ l * c l := by
    dsimp only [term, c, blockShiftSum]
    rw [show (p : R) ^ ((k - 1) * l) = (p : R) ^ l * (p : R) ^ ((k - 1) * l - l) by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left l (by omega))]]; ring
  have hp_re_im (l : ℕ) : ((p : R) ^ l).re = (p : ℤ_[p]) ^ l ∧ ((p : R) ^ l).im = 0 := by
    rw [show (p : R) ^ l = algebraMap ℤ_[p] R (((p ^ l : ℕ) : ℤ_[p])) by
      rw [map_natCast, Nat.cast_pow], algebraMap_re, algebraMap_im, Nat.cast_pow]
    exact ⟨rfl, rfl⟩
  have hre_sum : Summable (fun l ↦ (term l).re) := by
    rw [show (fun l ↦ (term l).re) = fun l ↦ (p : ℤ_[p]) ^ l * (c l).re by
      ext l; rw [hc l, QuadraticAlgebra.re_mul, (hp_re_im l).1, (hp_re_im l).2]; simp]
    exact PadicInt.summable_pow_mul fun l ↦ (c l).re
  have him_sum : Summable (fun l ↦ (term l).im) := by
    rw [show (fun l ↦ (term l).im) = fun l ↦ (p : ℤ_[p]) ^ l * (c l).im by
      ext l; rw [hc l, QuadraticAlgebra.im_mul, (hp_re_im l).1, (hp_re_im l).2]; simp]
    exact PadicInt.summable_pow_mul fun l ↦ (c l).im
  let mkRe : ℤ_[p] →+ R :=
    { toFun := fun a ↦ ⟨a, 0⟩, map_zero' := rfl
      map_add' := fun _ _ ↦ QuadraticAlgebra.ext rfl (add_zero 0).symm }
  let mkIm : ℤ_[p] →+ R :=
    { toFun := fun b ↦ ⟨0, b⟩, map_zero' := rfl
      map_add' := fun _ _ ↦ QuadraticAlgebra.ext (add_zero 0).symm rfl }
  have hSum : Summable term := by
    rw [show term = fun l ↦ mkRe (term l).re + mkIm (term l).im from funext fun l ↦
      QuadraticAlgebra.ext (add_zero (term l).re).symm (zero_add (term l).im).symm]
    exact (hre_sum.hasSum.map mkRe (continuous_mk_padicInt.comp
      (continuous_id.prodMk continuous_const))).summable.add (him_sum.hasSum.map mkIm
      (continuous_mk_padicInt.comp (continuous_const.prodMk continuous_id))).summable
  have htend : Filter.Tendsto (fun N ↦ ∑ l ∈ Finset.range N, term l) Filter.atTop
      (nhds (recipPowerSumPadic p k j)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (g := fun N : ℕ ↦ (p : ℝ) ^ (-(((k - 1) * N : ℕ) : ℤ)))
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) ?_
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      obtain ⟨hre, him⟩ := (pow_p_dvd_padicInt_iff _ _).mp
        (recipPowerSumPadic_sub_taylor_dvd (p := p) hp4 hk hj (N := M))
      rw [re_sub] at hre; rw [im_sub] at him; rw [dist_padicInt_def, dist_eq_norm, dist_eq_norm]
      exact max_le ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr
        (dvd_sub_comm.mp hre))) ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr
        (Ideal.mem_span_singleton.mpr (dvd_sub_comm.mp him)))
    · rw [show (fun N : ℕ ↦ (p : ℝ) ^ (-(((k - 1) * N : ℕ) : ℤ))) =
          fun N ↦ ((p : ℝ)⁻¹ ^ (k - 1)) ^ N by
        ext N; rw [zpow_neg, zpow_natCast, pow_mul, ← inv_pow, ← inv_pow]]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
          (by omega))
  have hEqTsum := tendsto_nhds_unique htend hSum.hasSum.tendsto_sum_nat
  exact ⟨hEqTsum ▸ hSum.hasSum, hEqTsum⟩

/-- Reciprocal power-sum valuations:
for any prime $p > 5$ with $p \equiv 3 \pmod 4$ and $k \ge 1$,
$H_1(k) \equiv 0 \pmod{p^{2k}}$ and $H_2(k) \equiv 0 \pmod{p^k}$. -/
theorem powerSums_modEq {p k : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hp4 : p % 4 = 3)
    (hk : 1 ≤ k) :
    QModEq (p ^ (2 * k)) (recipPowerSum p k 1) 0 ∧ QModEq (p ^ k) (recipPowerSum p k 2) 0 := by
  have : Fact p.Prime := ⟨hp⟩; have := fact_neg_one_rat
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [mul_one, pow_one]; let Q := QuadraticAlgebra ℚ (-1) 0
    have hSplit1 : recipPowerSum p 1 1 = kalininPowerSum p 1 +
        (∑ x ∈ Finset.Icc 1 (p - 1), (⟨(x : ℚ), (p : ℚ)⟩ : Q)⁻¹) +
        (∑ y ∈ Finset.Icc 1 (p - 1), (⟨(p : ℚ), (y : ℚ)⟩ : Q)⁻¹) := by
      rw [recipPowerSum_def, unitBlock_def, pow_one, Finset.sum_image (injOn_mk_int _),
        Finset.sum_filter, Finset.sum_product]; dsimp only
      rw [sum_Icc_one_succ hp.pos (fun x ↦ ∑ y ∈ Finset.Icc 1 p, if ¬(p ∣ x ∧ p ∣ y) then
            (rectToRat ⟨(x : ℤ), (y : ℤ)⟩)⁻¹ ^ 1 else 0),
        sum_Icc_one_succ hp.pos (fun y ↦ if ¬(p ∣ p ∧ p ∣ y) then
            (rectToRat ⟨(p : ℤ), (y : ℤ)⟩)⁻¹ ^ 1 else 0),
        Finset.sum_congr rfl fun x _ ↦ sum_Icc_one_succ hp.pos (fun y ↦ if ¬(p ∣ x ∧ p ∣ y) then
          (rectToRat ⟨(x : ℤ), (y : ℤ)⟩)⁻¹ ^ 1 else 0)]
      simp only [dvd_refl, and_self, not_true_eq_false, ↓reduceIte, zero_add, true_and, and_true]
      have hX : ∑ x ∈ Finset.Icc 1 (p - 1), ((if ¬ p ∣ x then
          (rectToRat ⟨(x : ℤ), (p : ℤ)⟩)⁻¹ ^ 1 else 0) + ∑ y ∈ Finset.Icc 1 (p - 1),
          if ¬ (p ∣ x ∧ p ∣ y) then (rectToRat ⟨(x : ℤ), (y : ℤ)⟩)⁻¹ ^ 1 else 0) =
          (∑ x ∈ Finset.Icc 1 (p - 1), (⟨(x : ℚ), (p : ℚ)⟩ : Q)⁻¹) + kalininPowerSum p 1 := by
        rw [Finset.sum_add_distrib, kalininPowerSum_def,
          admissibleSquare_eq_full_of_mod_four_eq_three hp hp4, Finset.sum_image (injOn_mk_int _),
          Finset.sum_product]; congr 1
        · exact Finset.sum_congr rfl fun x hx ↦ by
            simp only [not_dvd_Icc hx, not_false_eq_true, ↓reduceIte, pow_one]; rfl
        · exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ by
            simp only [not_dvd_Icc hx, false_and, not_false_eq_true, ↓reduceIte]
      have hY : ∑ y ∈ Finset.Icc 1 (p - 1), (if ¬ p ∣ y then
          (rectToRat ⟨(p : ℤ), (y : ℤ)⟩)⁻¹ ^ 1 else 0) =
          ∑ y ∈ Finset.Icc 1 (p - 1), (⟨(p : ℚ), (y : ℚ)⟩ : Q)⁻¹ :=
        Finset.sum_congr rfl fun y hy ↦ by
          simp only [not_dvd_Icc hy, not_false_eq_true, ↓reduceIte, pow_one]; rfl
      rw [hY, hX]; ring
    have hK1 : QModEq (p ^ 2) (kalininPowerSum p 1) 0 :=
      (kalininPowerSum_modEq hp hp5).1.of_dvd (pow_dvd_pow p (by decide))
    have hHarmQ : QModEq (p ^ 2) ((harmonic (p - 1) : ℚ) : Q) 0 := by
      rw [qModEq_iff, show ((harmonic (p - 1) : ℚ) : Q) =
          algebraMap ℚ Q (harmonic (p - 1)) from rfl, algebraMap_re, algebraMap_im, re_zero,
        im_zero]
      exact ⟨NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero (by omega),
        Rat.QModEq.refl _ _⟩
    have hQuadQ : QModEq (p ^ 2)
        ((p : Q) * ((NumberTheory.quadraticHarmonic (p - 1) : ℚ) : Q)) 0 := by
      have h1 : Rat.QModEq (p ^ 1) (NumberTheory.quadraticHarmonic (p - 1)) 0 := by
        simpa only [pow_one] using NumberTheory.quadraticHarmonic_pred_prime_modEq_zero (by omega)
      have h2 := h1.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)
      rw [pow_one, mul_zero] at h2
      rw [qModEq_iff, show (p : Q) * ((NumberTheory.quadraticHarmonic (p - 1) : ℚ) : Q) =
          algebraMap ℚ Q ((p : ℚ) * NumberTheory.quadraticHarmonic (p - 1)) by
          rw [map_mul, map_natCast]; rfl, algebraMap_re, algebraMap_im, re_zero, im_zero]
      exact ⟨h2, Rat.QModEq.refl _ _⟩
    have hSumH : (∑ x ∈ Finset.Icc 1 (p - 1), (x : Q)⁻¹) = ((harmonic (p - 1) : ℚ) : Q) := by
      have h (n : ℕ) : ∑ x ∈ Finset.Icc 1 n, ((x : ℚ)⁻¹) = harmonic n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
      rw [← h (p - 1)]; push_cast; rfl
    have hSumQ : (∑ x ∈ Finset.Icc 1 (p - 1), (x : Q)⁻¹ ^ 2) =
        ((NumberTheory.quadraticHarmonic (p - 1) : ℚ) : Q) := by
      have h (n : ℕ) : ∑ x ∈ Finset.Icc 1 n, (((x : ℚ) ^ 2)⁻¹) =
          NumberTheory.quadraticHarmonic n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, NumberTheory.quadraticHarmonic_succ]
      rw [← h (p - 1)]; push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hAxis (c : ℤ) (hc : c = (p : ℤ) ∨ c = -(p : ℤ)) : QModEq (p ^ 2)
        (∑ x ∈ Finset.Icc 1 (p - 1), (⟨(x : ℚ), (c : ℚ)⟩ : Q)⁻¹) 0 := by
      have hcsq : (c : Q) ^ 2 = (p : Q) ^ 2 := by rcases hc with rfl | rfl <;> simp
      have hId (x : ℕ) (hx : x ∈ Finset.Icc 1 (p - 1)) : (⟨(x : ℚ), (c : ℚ)⟩ : Q)⁻¹ =
          ((x : Q)⁻¹ - ω * (c : Q) * (x : Q)⁻¹ ^ 2) -
            (p : Q) ^ 2 * ((x : Q)⁻¹ ^ 2 * (⟨(x : ℚ), (c : ℚ)⟩ : Q)⁻¹) := by
        have hx1 := (Finset.mem_Icc.mp hx).1
        have hξ : (⟨(x : ℚ), (c : ℚ)⟩ : Q) = (x : Q) + ω * (c : Q) := by
          change rectToRat ⟨(x : ℤ), c⟩ = (x : Q) + ω * (c : Q)
          rw [show (⟨(x : ℤ), c⟩ : QuadraticAlgebra ℤ (-1) 0) =
              (x : QuadraticAlgebra ℤ (-1) 0) + ω * (c : QuadraticAlgebra ℤ (-1) 0) by
              ext <;> simp, map_add, map_mul, map_natCast, map_intCast]; rfl
        have hxa : (x : Q) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne : (x : Q) + ω * (c : Q) ≠ 0 := by
          rw [← hξ]; intro h0; exact (by omega : x ≠ 0) (by simpa using congrArg re h0)
        rw [hξ, ← hcsq, eq_sub_iff_add_eq]; apply mul_right_cancel₀ hne
        rw [add_mul, inv_mul_cancel₀ hne, show (c : Q) ^ 2 * ((x : Q)⁻¹ ^ 2 * ((x : Q) +
          ω * (c : Q))⁻¹) * ((x : Q) + ω * (c : Q)) = (c : Q) ^ 2 * (x : Q)⁻¹ ^ 2 by
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hne, mul_one]]
        linear_combination (-(1 - ω * (c : Q) * (x : Q)⁻¹)) * inv_mul_cancel₀ hxa +
          ((c : Q) ^ 2 * (x : Q)⁻¹ ^ 2) * omega_sq_rat
      have hInt : IsModIntegral p (∑ x ∈ Finset.Icc 1 (p - 1),
          (x : Q)⁻¹ ^ 2 * (⟨(x : ℚ), (c : ℚ)⟩ : Q)⁻¹) := by
        refine isModIntegral_sum _ _ fun x hx ↦ ?_; have hnd1 := not_dvd_Icc hx
        have habs : ((x : ℤ) ^ 2 + c ^ 2).natAbs = x ^ 2 + c.natAbs ^ 2 := by
          rw [Int.natAbs_add_of_nonneg (sq_nonneg _) (sq_nonneg _)]; simp
        exact isModInt_mul (isModInt_pow (by
            rw [show (x : Q) = rectToRat ⟨(x : ℤ), 0⟩ from QuadraticAlgebra.ext rfl rfl]
            exact rectToRat_inv_isModInt hp (not_dvd_abs_sq fun hd ↦
              hnd1 (hp.dvd_of_dvd_pow (by simpa using hd)))) 2)
          (rectToRat_inv_isModInt hp (z := ⟨(x : ℤ), c⟩)
            (habs ▸ not_dvd_sq_add_sq hp hp4 fun ⟨hd, _⟩ ↦ hnd1 hd))
      rw [Finset.sum_congr rfl hId]; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hSumH,
        hSumQ]
      have h2nd : QModEq (p ^ 2)
          (ω * (c : Q) * ((NumberTheory.quadraticHarmonic (p - 1) : ℚ) : Q)) 0 := by
        rcases hc with rfl | rfl
        · rw [Int.cast_natCast, mul_assoc]
          exact qModEq_mul_zero_l (isModInt_pow_r (r := 2) (isModIntegral_omega p)) hQuadQ
        · rw [show ω * ((-(p : ℤ) : ℤ) : Q) * ((NumberTheory.quadraticHarmonic (p - 1) : ℚ) : Q) =
              (-ω) * ((p : Q) * ((NumberTheory.quadraticHarmonic (p - 1) : ℚ) : Q)) by
            push_cast; ring]
          exact qModEq_mul_zero_l (isModInt_pow_r (r := 2) (isModIntegral_omega p).neg) hQuadQ
      exact ((hHarmQ.sub h2nd).sub (qModEq_mul_ppow_zero hInt (le_refl 2))).congr rfl (by simp)
    have hSum3 : QModEq (p ^ 2) (∑ y ∈ Finset.Icc 1 (p - 1), (⟨(p : ℚ), (y : ℚ)⟩ : Q)⁻¹) 0 := by
      have hRot (y : ℕ) :
          (⟨(p : ℚ), (y : ℚ)⟩ : Q)⁻¹ = -ω * (⟨(y : ℚ), ((-p : ℤ) : ℚ)⟩ : Q)⁻¹ := by
        have h1 :
            (⟨(p : ℚ), (y : ℚ)⟩ : Q) = ω * (⟨(y : ℚ), ((-p : ℤ) : ℚ)⟩ : Q) := by ext <;> simp
        by_cases hy0 : (⟨(y : ℚ), ((-p : ℤ) : ℚ)⟩ : Q) = 0
        · rw [hy0, inv_zero, mul_zero, h1, hy0, mul_zero, inv_zero]
        · apply inv_eq_of_mul_eq_one_left; rw [h1]
          linear_combination -((⟨(y : ℚ), ((-p : ℤ) : ℚ)⟩ : Q)⁻¹ *
            (⟨(y : ℚ), ((-p : ℤ) : ℚ)⟩ : Q)) * omega_sq_rat + mul_inv_cancel₀ hy0
      rw [Finset.sum_congr rfl fun y _ ↦ hRot y, ← Finset.mul_sum]
      exact qModEq_mul_zero_l (isModInt_pow_r (r := 2) (isModIntegral_omega p).neg)
        (hAxis (-p) (Or.inr rfl))
    refine ⟨?_, ?_⟩
    · rw [hSplit1]; exact ((hK1.add (hAxis p (Or.inl rfl))).add hSum3).congr rfl (by simp)
    · have hnd : ∀ z ∈ unitBlock p 1, ¬ p ∣ (z.re ^ 2 + z.im ^ 2).natAbs := fun z hz ↦ by
        obtain ⟨_, _, _, _, h, rfl⟩ := mem_unitBlock_iff.mp hz
        exact not_dvd_abs_sq (not_dvd_sq_add_sq hp hp4 h)
      rw [recipPowerSum_def, qModEq_prime_sum_rectToRat_inv_pow _ hnd, unitBlock_def, pow_one,
        Finset.sum_image (injOn_mk_int _)]
      have hFilt : (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun nm ↦ ¬ (p ∣ nm.1 ∧ p ∣ nm.2)) =
          (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun nm ↦ ¬ p ∣ (nm.1 ^ 2 + nm.2 ^ 2)) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦ ⟨fun h ↦ not_dvd_sq_add_sq hp hp4 h,
          fun h ⟨hx, hy⟩ ↦ h (dvd_add (dvd_pow hx two_ne_zero) (dvd_pow hy two_ne_zero))⟩
      rw [hFilt]
      simpa only [Int.cast_natCast] using
        sum_Icc_qa_inv_pow_eq_zero (p := p) (d := 2) (by decide) (by omega)
  | succ k hk ih =>
    obtain ⟨ih1, ih2⟩ := ih; let R := QuadraticAlgebra ℤ_[p] (-1) 0
    obtain ⟨c₁, hc₁⟩ := (qModEq_zero_iff_dvd_recip hp4).mp ih1
    obtain ⟨c₂, hc₂⟩ := (qModEq_zero_iff_dvd_recip hp4).mp ih2
    obtain ⟨d₀, hd₀⟩ := pow_p_sq_dvd_blockShiftSum (p := p) (l := 0) (by omega)
    obtain ⟨d₁, hd₁⟩ := pow_p_sq_dvd_blockShiftSum (p := p) (l := 1) (by omega)
    obtain ⟨d₂, hd₂⟩ := pow_p_sq_dvd_blockShiftSum (p := p) (l := 2) (by omega)
    obtain ⟨d₃, hd₃⟩ := pow_p_sq_dvd_blockShiftSum (p := p) (l := 3) (by omega)
    have h2 : (p : R) ^ (k + 1) ∣ recipPowerSumPadic p (k + 1) 2 := by
      have hTay := recipPowerSumPadic_sub_taylor_dvd (p := p) (k := k + 1) (j := 2) (N := 1)
        hp4 (by omega) (by decide)
      simp only [Nat.add_sub_cancel] at hTay
      have hS2 : (p : R) ^ (k + 1) ∣ ∑ l ∈ Finset.range (1 + 1), (-1 : R) ^ l *
          (((2 + l - 1).choose l : ℕ) : R) * (p : R) ^ (k * l) * blockShiftSum p l *
          recipPowerSumPadic p k (2 + l) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
          mul_zero, one_mul, mul_one, add_zero, hd₀, hd₁, hc₂]
        exact ⟨(p : R) * d₀ * c₂ - 2 * (p : R) * d₁ * recipPowerSumPadic p k 3,
          by rw [pow_succ (p : R) k]; ring⟩
      simpa only [sub_add_cancel] using dvd_add ((pow_dvd_pow (p : R) (by omega)).trans hTay) hS2
    have h1 : (p : R) ^ (2 * (k + 1)) ∣ recipPowerSumPadic p (k + 1) 1 := by
      have hTay := recipPowerSumPadic_sub_taylor_dvd (p := p) (k := k + 1) (j := 1) (N := 3)
        hp4 (by omega) (by decide)
      simp only [Nat.add_sub_cancel] at hTay
      have hS1 : (p : R) ^ (2 * (k + 1)) ∣ ∑ l ∈ Finset.range (3 + 1), (-1 : R) ^ l *
          (((1 + l - 1).choose l : ℕ) : R) * (p : R) ^ (k * l) * blockShiftSum p l *
          recipPowerSumPadic p k (1 + l) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [pow_zero, Nat.choose_self, Nat.cast_one, mul_zero,
          one_mul, mul_one, add_zero, hd₀, hd₁, hd₂, hd₃, hc₁, hc₂]
        have hp_2k2 : (p : R) ^ (2 * (k + 1)) = (p : R) ^ (2 * k) * (p : R) ^ 2 := by
          rw [← pow_add]; congr 1
        have hp_3k2 : (p : R) ^ (k * 3) * (p : R) ^ 2 = (p : R) ^ (2 * (k + 1)) * (p : R) ^ k :=
          by rw [← pow_add, ← pow_add]; congr 1; omega
        refine ⟨d₀ * c₁ - d₁ * c₂ + d₂ * recipPowerSumPadic p k 3 -
          (p : R) ^ k * d₃ * recipPowerSumPadic p k 4, ?_⟩
        linear_combination (-(p : R) ^ 2 * d₀ * c₁ + (p : R) ^ 2 * d₁ * c₂ -
          (p : R) ^ 2 * d₂ * recipPowerSumPadic p k 3) * hp_2k2 +
          (-(d₃ * recipPowerSumPadic p k 4)) * hp_3k2
      simpa only [sub_add_cancel] using dvd_add ((pow_dvd_pow (p : R) (by omega)).trans hTay) hS1
    exact ⟨(qModEq_zero_iff_dvd_recip hp4).mpr h1, (qModEq_zero_iff_dvd_recip hp4).mpr h2⟩

end PowerSums

end Papers.arxiv_2608_00347
