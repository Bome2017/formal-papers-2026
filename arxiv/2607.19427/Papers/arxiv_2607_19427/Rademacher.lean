module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import Papers.arxiv_2607_19427.CMLipschitz
public import Papers.arxiv_2607_19427.RademacherKernel
public import Papers.arxiv_2607_19427.VectorForms

import PaperLib.NumberTheory.Farey.Dissection
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.GCD.Basic
import Papers.arxiv_2607_19427.RademacherBounds

/-!
# Rademacher–Kloosterman Expansion of Mock Theta Coefficients

Section 6 analytic engine of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM
theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), proving the exact
Rademacher–Ramanujan series expansion for vector-valued mock modular forms of weight $-3/2$ for
$\rho_2$ via Kloosterman-to-Ramanujan sum reduction, Farey dissection, Ford-circle remainder bounds,
and vertical contour shifting, proved under standard Lean axioms.

## Main declarations

* `rademacherRamanujanTerm`, `rademacherRamanujanTerm_def`: the $c$-th term of the
  Rademacher–Ramanujan series and its definitional unfolding.
* `summable_norm_rademacherRamanujanTerm`: absolute summability of the Rademacher–Ramanujan
  series for every $s$.
* `hasSum_rademacher_of_mockVec`, `hasSum_rademacher_a0Coeff`, `hasSum_rademacher_a2Coeff`: exact
  convergent Rademacher–Ramanujan expansions for the $s^2$-th Fourier coefficients of general
  weight-$-3/2$ vector-valued mock modular forms for $\rho_2$ and specifically $\mathcal P_0,
  \mathcal P_2$.

## Source correspondence

* `arXiv:2607.19427v1`, Section 6 (`\label{prop:lift-formula}`, `\label{eq:F-first-from-P}`, and
  the Rademacher expansion underlying `\label{prop:Pexplicit}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset MeasureTheory Metric Real Set Topology
open UpperHalfPlane hiding I
open PaperLib
open scoped FourierTransform Manifold MatrixGroups

public section

/-! ### 1. Rademacher–Ramanujan Term and Absolute Summability -/

/-- The `c`-th Rademacher–Ramanujan term for principal part `(m₀, r₀)` at Fourier index `s`. -/
noncomputable def rademacherRamanujanTerm (m₀ : ℕ) (r₀ : ZMod 4) (s c : ℕ) : ℂ :=
  (-4 * (m₀ : ℂ) / ((s : ℂ) ^ 3 * (c : ℂ))) *
    (∑ u ∈ Finset.range c,
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
        (2 * (c : ℂ))) *
      (Nat.ramanujanSum c
        ((((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat : ℂ)) *
    (besselFactor (Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (c : ℝ))) : ℂ)

/-- Explicit formula for `rademacherRamanujanTerm`. -/
theorem rademacherRamanujanTerm_def (m₀ : ℕ) (r₀ : ZMod 4) (s c : ℕ) :
    rademacherRamanujanTerm m₀ r₀ s c =
      (-4 * (m₀ : ℂ) / ((s : ℂ) ^ 3 * (c : ℂ))) *
        (∑ u ∈ Finset.range c,
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
            (2 * (c : ℂ))) *
          (Nat.ramanujanSum c
            ((((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat : ℂ)) *
        (besselFactor (Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (c : ℝ))) : ℂ) := by
  rw [rademacherRamanujanTerm]

/-- At `c = 0`, `rademacherRamanujanTerm` vanishes. -/
@[simp] theorem rademacherRamanujanTerm_zero_right (m₀ : ℕ) (r₀ : ZMod 4) (s : ℕ) :
    rademacherRamanujanTerm m₀ r₀ s 0 = 0 := by
  simp [rademacherRamanujanTerm]

/-- At `s = 0`, `rademacherRamanujanTerm` vanishes. -/
@[simp] theorem rademacherRamanujanTerm_zero_s (m₀ : ℕ) (r₀ : ZMod 4) (c : ℕ) :
    rademacherRamanujanTerm m₀ r₀ 0 c = 0 := by
  simp [rademacherRamanujanTerm]

private lemma norm_ramanujanSum_le (c M : ℕ) : ‖(Nat.ramanujanSum c M : ℂ)‖ ≤ (c : ℝ) := by
  rw [← Complex.ramanujanExpSum_eq_ramanujanSum, Complex.ramanujanExpSum_def]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ (1 : ℝ)) fun a _ ↦ ?_).trans ?_
  · rw [← Complex.exp_nat_mul,
      show ((a * M : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (c : ℂ)) =
        ((((a * M : ℕ) : ℝ) * (2 * Real.pi / (c : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))

/-- Absolute summability of the Rademacher–Ramanujan series for all `m₀`, `r₀`, `s`. -/
theorem summable_norm_rademacherRamanujanTerm (m₀ : ℕ) (r₀ : ZMod 4) (s : ℕ) :
    Summable (fun c : ℕ ↦ ‖rademacherRamanujanTerm m₀ r₀ s (c + 1)‖) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have h0 : ∀ c : ℕ, ‖rademacherRamanujanTerm m₀ r₀ 0 (c + 1)‖ = 0 := fun c ↦ by simp
    simp_rw [h0]; exact summable_zero
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
  have hsum2 : Summable (fun c : ℕ ↦ (((c : ℝ) + 1) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
      fun _ ↦ by push_cast; rfl
  set X : ℝ := Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / 2
  have hX : 0 ≤ X := by positivity
  refine (hsum2.mul_left (4 * (m₀ : ℝ) / (s : ℝ) ^ 3 * (Real.exp X / 15 * X ^ 3))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun c ↦ ?_
  set c' : ℝ := (c : ℝ) + 1
  have hc'_pos : 0 < c' := by positivity
  have hc'_ge : 1 ≤ c' := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hpre : ‖-4 * (m₀ : ℂ) / ((s : ℂ) ^ 3 * ((c + 1 : ℕ) : ℂ))‖ =
      4 * (m₀ : ℝ) / ((s : ℝ) ^ 3 * c') := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast, norm_mul,
      norm_pow, Complex.norm_natCast, Complex.norm_natCast]; push_cast; rfl
  set S : ℂ := ∑ u ∈ Finset.range (c + 1),
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
      (2 * ((c + 1 : ℕ) : ℂ))) *
    (Nat.ramanujanSum (c + 1)
      ((((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat : ℂ)
  have hc'C : ((c + 1 : ℕ) : ℂ) = (c' : ℂ) := by dsimp [c']; push_cast; rfl
  have hsum_le : ‖S‖ ≤ c' ^ 2 := by
    refine (norm_sum_le_of_le _ (n := fun _ ↦ c') fun u _ ↦ ?_).trans ?_
    · rw [norm_mul, hc'C, show -(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) +
          4 * (u : ℂ)) / (2 * (c' : ℂ)) =
          (((-Real.pi * (s : ℝ) * ((r₀.val : ℝ) + 4 * (u : ℝ)) / (2 * c') : ℝ) : ℂ) *
            Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_ramanujanSum_le (c + 1) _).trans_eq (by dsimp [c']; push_cast; rfl)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact le_of_eq (by dsimp [c']; push_cast; ring)
  have hbf : |besselFactor (Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * ((c + 1 : ℕ) : ℝ)))| ≤
      Real.exp X / 15 * (X / c') ^ 3 := by
    rw [show Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * ((c + 1 : ℕ) : ℝ)) = X / c' by
      dsimp [X, c']; push_cast; field_simp [hc'_pos.ne']]
    exact abs_besselFactor_le_mul_cube (by positivity) (div_le_self hX hc'_ge)
  rw [rademacherRamanujanTerm_def, norm_mul, norm_mul, hpre, Complex.norm_real, Real.norm_eq_abs]
  calc (4 * (m₀ : ℝ) / ((s : ℝ) ^ 3 * c')) * ‖S‖ *
        |besselFactor (Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * ((c + 1 : ℕ) : ℝ)))|
      ≤ (4 * (m₀ : ℝ) / ((s : ℝ) ^ 3 * c')) * c' ^ 2 * (Real.exp X / 15 * (X / c') ^ 3) := by
        gcongr
    _ = 4 * (m₀ : ℝ) / (s : ℝ) ^ 3 * (Real.exp X / 15 * X ^ 3) * (c' ^ 2)⁻¹ := by
        field_simp [hs_pos.ne', hc'_pos.ne']

/-! ### 2. `SL₂(ℤ)` Orbit Representatives, Weil Matrix Bounds, and Kloosterman Reduction -/

private noncomputable def ep8 (z : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * z / 4)

private lemma ep8_add (x y : ℂ) : ep8 (x + y) = ep8 x * ep8 y := by
  simp only [ep8, ← Complex.exp_add]; congr 1; ring

private lemma ep8_add_eight_int (z : ℂ) (k : ℤ) : ep8 (z + 8 * (k : ℂ)) = ep8 z := by
  have h1 : ep8 (8 * (k : ℂ)) = 1 := by
    rw [ep8, show (Real.pi : ℂ) * Complex.I * (8 * (k : ℂ)) / 4 =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [ep8_add, h1, mul_one]

private lemma sum_range_per {c : ℕ} (hc : 0 < c) (f : ℤ → ℂ)
    (hf : ∀ l k : ℤ, f (l + (c : ℤ) * k) = f l) (g : ℤ → ℤ) (e : ZMod c ≃ ZMod c)
    (hg : ∀ l : ℕ, (g (l : ℤ) : ZMod c) = e (l : ZMod c)) :
    ∑ l ∈ Finset.range c, f (g (l : ℤ)) = ∑ l ∈ Finset.range c, f (l : ℤ) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hval (x : ℤ) : f ((x : ZMod c).val : ℤ) = f x := by
    obtain ⟨k, hk⟩ : ((c : ℕ) : ℤ) ∣ (x - ((x : ZMod c).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    conv_rhs => rw [show x = ((x : ZMod c).val : ℤ) + (c : ℤ) * k by linarith]
    rw [hf]
  have hbij (h : ZMod c → ℂ) : ∑ l ∈ Finset.range c, h (l : ZMod c) = ∑ x : ZMod c, h x :=
    Finset.sum_nbij (fun l : ℕ ↦ (l : ZMod c)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this)
      (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr x.val_lt, by simp⟩) (fun _ _ ↦ rfl)
  calc ∑ l ∈ Finset.range c, f (g (l : ℤ))
      = ∑ x : ZMod c, f ((e x).val : ℤ) :=
        (Finset.sum_congr rfl fun l _ ↦ by rw [← hg l, hval]).trans (hbij _)
    _ = ∑ x : ZMod c, f (x.val : ℤ) := Equiv.sum_comp e (fun x : ZMod c ↦ f (x.val : ℤ))
    _ = ∑ l ∈ Finset.range c, f (l : ℤ) := (hbij _).symm.trans <|
        Finset.sum_congr rfl fun l hl ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hl)]

private def sl2TopLeft (c h : ℕ) : ℤ := -Nat.gcdA h c

private def sl2TopRight (c h : ℕ) : ℤ := -Nat.gcdB h c

private def sl2OfCoprime {c h : ℕ} (hcop : Nat.Coprime h c) : SL(2, ℤ) :=
  ⟨!![sl2TopLeft c h, sl2TopRight c h; (c : ℤ), -(h : ℤ)], by
    have hbez := Nat.gcd_eq_gcd_ab h c
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      sl2TopLeft, sl2TopRight]
    linear_combination -hbez⟩

private lemma sl2OfCoprime_spec {c h : ℕ} (hcop : Nat.Coprime h c) :
    (sl2OfCoprime hcop) 0 0 = sl2TopLeft c h ∧
    (sl2OfCoprime hcop) 0 1 = sl2TopRight c h ∧
    (sl2OfCoprime hcop) 1 0 = (c : ℤ) ∧
    (sl2OfCoprime hcop) 1 1 = -(h : ℤ) ∧
    sl2TopLeft c h * (-(h : ℤ)) - sl2TopRight c h * (c : ℤ) = 1 ∧
    (sl2OfCoprime hcop)⁻¹ 0 0 = -(h : ℤ) ∧
    (sl2OfCoprime hcop)⁻¹ 0 1 = -sl2TopRight c h ∧
    (sl2OfCoprime hcop)⁻¹ 1 0 = -(c : ℤ) ∧
    (sl2OfCoprime hcop)⁻¹ 1 1 = sl2TopLeft c h := by
  have hdet : sl2TopLeft c h * (-(h : ℤ)) - sl2TopRight c h * (c : ℤ) = 1 := by
    have hd := (sl2OfCoprime hcop).2
    rw [Matrix.det_fin_two] at hd; exact hd
  have hinv : (sl2OfCoprime hcop)⁻¹ =
      ⟨!![-(h : ℤ), -sl2TopRight c h; -(c : ℤ), sl2TopLeft c h], by
        rw [Matrix.det_fin_two]; simp; linear_combination hdet⟩ := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    change !![sl2TopLeft c h, sl2TopRight c h; (c : ℤ), -(h : ℤ)] *
        !![-(h : ℤ), -sl2TopRight c h; -(c : ℤ), sl2TopLeft c h] = 1
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
  refine ⟨rfl, rfl, rfl, rfl, hdet, ?_, ?_, ?_, ?_⟩ <;> simp [hinv]

private lemma weilMatrix_sl2OfCoprime_inv {c h : ℕ} (hc : 1 ≤ c) (hcop : Nat.Coprime h c)
    (r t : ZMod 4) :
    weilMatrix (sl2OfCoprime hcop)⁻¹ r t =
      Complex.I * (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) /
        (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ)) *
        weilGaussSum (h : ℤ) (-sl2TopLeft c h) c (r.val : ℤ) ((-t).val : ℤ)) := by
  obtain ⟨_, _, _, _, _, hi00, _, hi10, hi11⟩ := sl2OfCoprime_spec hcop
  have hneg : ¬ (0 < (sl2OfCoprime hcop)⁻¹ 1 0) := by rw [hi10]; omega
  have hne : (sl2OfCoprime hcop)⁻¹ 1 0 ≠ 0 := by rw [hi10]; omega
  rw [weilMatrix_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hneg,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, hi10, hi00, hi11, neg_neg, neg_neg,
    Int.toNat_natCast]

private lemma norm_weilMatrix_sl2OfCoprime_inv_le {c h : ℕ} (hc : 1 ≤ c) (hcop : Nat.Coprime h c)
    (r t : ZMod 4) : ‖weilMatrix (sl2OfCoprime hcop)⁻¹ r t‖ ≤ Real.sqrt (c : ℝ) / 2 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  rw [weilMatrix_sl2OfCoprime_inv hc hcop, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_div,
    show -(Real.pi : ℂ) * Complex.I / 4 = (((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hc_pos)]
  have hg : ‖weilGaussSum (h : ℤ) (-sl2TopLeft c h) c (r.val : ℤ) ((-t).val : ℤ)‖ ≤ (c : ℝ) := by
    rw [weilGaussSum_def]
    refine (norm_sum_le_of_le _ (n := fun _ ↦ (1 : ℝ)) fun l _ ↦ ?_).trans ?_
    · rw [show (Real.pi : ℂ) * Complex.I / (4 * (c : ℂ)) *
          (((h : ℤ) : ℂ) * (((r.val : ℤ) : ℂ) + 4 * (l : ℂ)) ^ 2 -
            2 * (((-t).val : ℤ) : ℂ) * (((r.val : ℤ) : ℂ) + 4 * (l : ℂ)) +
            ((-sl2TopLeft c h : ℤ) : ℂ) * (((-t).val : ℤ) : ℂ) ^ 2) =
          (((Real.pi / (4 * (c : ℝ)) * ((h : ℝ) * ((r.val : ℝ) + 4 * (l : ℝ)) ^ 2 -
            2 * ((-t).val : ℝ) * ((r.val : ℝ) + 4 * (l : ℝ)) +
            (-sl2TopLeft c h : ℝ) * ((-t).val : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; rfl
  calc 1 / (2 * Real.sqrt (c : ℝ)) *
        ‖weilGaussSum (h : ℤ) (-sl2TopLeft c h) c (r.val : ℤ) ((-t).val : ℤ)‖
      ≤ 1 / (2 * Real.sqrt (c : ℝ)) * (c : ℝ) := by gcongr
    _ = Real.sqrt (c : ℝ) / 2 := by
        have hsq : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = (c : ℝ) := Real.mul_self_sqrt hc_pos.le
        have hne : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        field_simp [hne]; linarith

private lemma kloosterman_sum_eq_ramanujan {m₀ c s : ℕ} (hc : 1 ≤ c) {r₀ : ZMod 4}
    (hm₀_sum : m₀ + r₀.val ^ 2 = 8) :
    ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ))) *
        weilGaussSum (h : ℤ) (-sl2TopLeft c h) c ((s : ZMod 4).val : ℤ) (r₀.val : ℤ) =
    ∑ u ∈ Finset.range c,
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
        (2 * (c : ℂ))) *
        (Nat.ramanujanSum c
          ((((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat : ℂ) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : NeZero c := ⟨by omega⟩
  let r_s : ZMod 4 := (s : ZMod 4); let q_s : ℤ := ((s / 4 : ℕ) : ℤ)
  have hs_eq : (r_s.val : ℤ) + 4 * q_s = (s : ℤ) := by
    dsimp [r_s, q_s]; rw [ZMod.val_natCast]; exact_mod_cast Nat.mod_add_div s 4
  let M : ℕ → ℕ := fun u ↦ ((((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat
  have hM_mul : ∀ u : ℕ, 8 * (M u : ℤ) = ((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ) := fun u ↦ by
    have hm0 : (m₀ : ℤ) + (r₀.val : ℤ) ^ 2 = 8 := by exact_mod_cast hm₀_sum
    have hdiv : ((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ) =
        8 * (1 + (r₀.val : ℤ) * (u : ℤ) + 2 * (u : ℤ) ^ 2) := by linear_combination hm0
    have hnonneg : 0 ≤ (((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8 := by
      rw [hdiv]; positivity
    dsimp [M]; rw [Int.toNat_of_nonneg hnonneg]; omega
  let S₁ : Finset ℕ := (Finset.range c).filter (fun h ↦ Nat.Coprime h c)
  let S₂ : Finset ℕ := (Finset.Icc 1 c).filter (·.Coprime c)
  have h_inner : ∀ h ∈ S₁,
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ))) *
        weilGaussSum (h : ℤ) (-sl2TopLeft c h) c (r_s.val : ℤ) (r₀.val : ℤ) =
      ∑ u ∈ Finset.range c,
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
          (2 * (c : ℂ))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-sl2TopLeft c h : ℤ) : ℂ) *
          (M u : ℂ) / (c : ℂ)) := fun h hh ↦ by
    have hcop : Nat.Coprime h c := (Finset.mem_filter.mp hh).2
    have hdet := (sl2OfCoprime_spec hcop).2.2.2.2.1
    let a : ℤ := sl2TopLeft c h; let b : ℤ := sl2TopRight c h
    let F : ℤ → ℂ := fun l ↦ ep8 ((((h : ℤ) * ((r_s.val : ℤ) + 4 * l) ^ 2 -
      2 * (r₀.val : ℤ) * ((r_s.val : ℤ) + 4 * l) - a * (r₀.val : ℤ) ^ 2 -
      (m₀ : ℤ) * a - (s : ℤ) ^ 2 * (h : ℤ) : ℤ) : ℂ) / (c : ℂ))
    have hF_sum : Complex.exp (-(Real.pi : ℂ) * Complex.I *
        ((m₀ : ℂ) * (a : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ))) *
        weilGaussSum (h : ℤ) (-a) c (r_s.val : ℤ) (r₀.val : ℤ) =
        ∑ l ∈ Finset.range c, F (l : ℤ) := by
      rw [weilGaussSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_add]; dsimp only [F, ep8]; congr 1; push_cast; field_simp [hcC]; ring
    have hF_per : ∀ l k : ℤ, F (l + (c : ℤ) * k) = F l := fun l k ↦ by
      dsimp only [F]
      rw [show (((h : ℤ) * ((r_s.val : ℤ) + 4 * (l + (c : ℤ) * k)) ^ 2 -
          2 * (r₀.val : ℤ) * ((r_s.val : ℤ) + 4 * (l + (c : ℤ) * k)) - a * (r₀.val : ℤ) ^ 2 -
          (m₀ : ℤ) * a - (s : ℤ) ^ 2 * (h : ℤ) : ℤ) : ℂ) / (c : ℂ) =
          (((h : ℤ) * ((r_s.val : ℤ) + 4 * l) ^ 2 -
          2 * (r₀.val : ℤ) * ((r_s.val : ℤ) + 4 * l) - a * (r₀.val : ℤ) ^ 2 -
          (m₀ : ℤ) * a - (s : ℤ) ^ 2 * (h : ℤ) : ℤ) : ℂ) / (c : ℂ) +
          8 * ((k * ((h : ℤ) * ((r_s.val : ℤ) + 4 * l) + 2 * (h : ℤ) * (c : ℤ) * k -
            (r₀.val : ℤ)) : ℤ) : ℂ) by push_cast; field_simp [hcC]; ring,
        ep8_add_eight_int]
    have hdetC : (a : ZMod c) * (-(h : ZMod c)) = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod c) hdet
      simpa [a, b, show ((c : ℤ) : ZMod c) = 0 by simp] using this
    let ua : (ZMod c)ˣ := ⟨(a : ZMod c), -(h : ZMod c), hdetC, by rw [mul_comm, hdetC]⟩
    let e : ZMod c ≃ ZMod c := (Units.mulLeft ua).trans (Equiv.addLeft (q_s : ZMod c))
    rw [hF_sum, ← sum_range_per hc F hF_per (fun l ↦ q_s + a * l) e
      (fun l ↦ by simp [e, Units.mulLeft_apply, ua])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hid : (h : ℤ) * ((r_s.val : ℤ) + 4 * (q_s + a * (u : ℤ))) ^ 2 -
        2 * (r₀.val : ℤ) * ((r_s.val : ℤ) + 4 * (q_s + a * (u : ℤ))) -
        a * (r₀.val : ℤ) ^ 2 - (m₀ : ℤ) * a - (s : ℤ) ^ 2 * (h : ℤ) =
        -2 * (s : ℤ) * ((r₀.val : ℤ) + 4 * (u : ℤ)) + 8 * ((-a) * (M u : ℤ)) +
          8 * ((c : ℤ) * (-b * (u : ℤ) * ((s : ℤ) + 2 * a * (u : ℤ)))) := by
      rw [show (r_s.val : ℤ) + 4 * (q_s + a * (u : ℤ)) = (s : ℤ) + 4 * a * (u : ℤ) by
        linear_combination hs_eq]
      have hdet' : a * (-(h : ℤ)) - b * (c : ℤ) = 1 := hdet
      linear_combination (-8 * (u : ℤ) * ((s : ℤ) + 2 * a * (u : ℤ))) * hdet' + a * hM_mul u
    have hidC : (((h : ℤ) * ((r_s.val : ℤ) + 4 * (q_s + a * (u : ℤ))) ^ 2 -
        2 * (r₀.val : ℤ) * ((r_s.val : ℤ) + 4 * (q_s + a * (u : ℤ))) -
        a * (r₀.val : ℤ) ^ 2 - (m₀ : ℤ) * a - (s : ℤ) ^ 2 * (h : ℤ) : ℤ) : ℂ) / (c : ℂ) =
        (-2 * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) +
          8 * (((-a : ℤ) : ℂ) * (M u : ℂ))) / (c : ℂ) +
        8 * (((-b * (u : ℤ) * ((s : ℤ) + 2 * a * (u : ℤ)) : ℤ) : ℂ)) := by
      have hc0 := congrArg (Int.cast : ℤ → ℂ) hid
      rw [hc0]; push_cast; field_simp [hcC]
    dsimp only [F]; rw [hidC, ep8_add_eight_int]
    simp only [ep8, ← Complex.exp_add]; congr 1; field_simp [hcC]; ring
  rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [← Complex.ramanujanExpSum_eq_ramanujanSum, Complex.ramanujanExpSum_def]
  let φ : ℕ → ℕ := fun h ↦ 1 + ((-sl2TopLeft c h - 1 : ZMod c).val)
  have hφ_mod : ∀ h : ℕ, (φ h : ZMod c) = (-sl2TopLeft c h : ZMod c) := fun h ↦ by
    simp only [φ, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, add_sub_cancel]
  have hφ_dvd : ∀ h : ℕ, ∃ k : ℤ, (φ h : ℤ) = -sl2TopLeft c h + (c : ℤ) * k := fun h ↦ by
    obtain ⟨k, hk⟩ : ((c : ℕ) : ℤ) ∣ ((φ h : ℤ) - (-sl2TopLeft c h)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hφ_mod h]
    exact ⟨k, by linarith⟩
  have hφ_mem : ∀ h ∈ S₁, φ h ∈ S₂ := fun h hh ↦ by
    have hcop : Nat.Coprime h c := (Finset.mem_filter.mp hh).2
    have hdet := (sl2OfCoprime_spec hcop).2.2.2.2.1
    obtain ⟨k, hk⟩ := hφ_dvd h
    have hbez : (φ h : ℤ) * (h : ℤ) + (-sl2TopRight c h - k * (h : ℤ)) * (c : ℤ) = 1 := by
      rw [hk]; linear_combination hdet
    have hgcd1 : Nat.gcd (φ h) c = 1 := by
      have hdvd : ((Nat.gcd (φ h) c : ℕ) : ℤ) ∣ 1 := by
        rw [← hbez]; exact dvd_add
          (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
          (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
      exact Nat.dvd_one.mp (Int.natCast_dvd.mp hdvd)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, ?_⟩, hgcd1⟩
    have hv := ZMod.val_lt (-sl2TopLeft c h - 1 : ZMod c); dsimp [φ]; omega
  have hφ_inj : ∀ h₁ ∈ S₁, ∀ h₂ ∈ S₁, φ h₁ = φ h₂ → h₁ = h₂ := fun h₁ hh₁ h₂ hh₂ heq ↦ by
    have hcop₁ : Nat.Coprime h₁ c := (Finset.mem_filter.mp hh₁).2
    have hcop₂ : Nat.Coprime h₂ c := (Finset.mem_filter.mp hh₂).2
    have h1 : (-sl2TopLeft c h₁ : ZMod c) * (h₁ : ZMod c) = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod c) (sl2OfCoprime_spec hcop₁).2.2.2.2.1
      simpa [show ((c : ℤ) : ZMod c) = 0 by simp] using this
    have h2 : (-sl2TopLeft c h₂ : ZMod c) * (h₂ : ZMod c) = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod c) (sl2OfCoprime_spec hcop₂).2.2.2.2.1
      simpa [show ((c : ℤ) : ZMod c) = 0 by simp] using this
    have hmod_eq : (-sl2TopLeft c h₁ : ZMod c) = (-sl2TopLeft c h₂ : ZMod c) := by
      rw [← hφ_mod h₁, ← hφ_mod h₂, heq]
    have hcast_eq : (h₁ : ZMod c) = (h₂ : ZMod c) := by
      calc (h₁ : ZMod c) = ((-sl2TopLeft c h₂ : ZMod c) * (h₂ : ZMod c)) * (h₁ : ZMod c) := by
            rw [h2, one_mul]
        _ = (h₂ : ZMod c) * ((-sl2TopLeft c h₁ : ZMod c) * (h₁ : ZMod c)) := by
            rw [← hmod_eq]; ring
        _ = (h₂ : ZMod c) := by rw [h1, mul_one]
    have hval := congrArg ZMod.val hcast_eq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hh₁).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hh₂).1)] at hval
  have hcard : S₂.card ≤ S₁.card := by
    rcases eq_or_lt_of_le hc with rfl | hc1
    · decide
    · have hset : S₁ = S₂ := by
        ext x; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        refine ⟨fun ⟨hxc, hcop⟩ ↦ ⟨⟨?_, hxc.le⟩, hcop⟩, fun ⟨⟨_, hxc⟩, hcop⟩ ↦ ⟨?_, hcop⟩⟩
        · rcases eq_or_ne x 0 with rfl | hx0
          · rw [Nat.coprime_zero_left] at hcop; omega
          · omega
        · rcases eq_or_lt_of_le hxc with rfl | hlt
          · rw [Nat.coprime_self] at hcop; omega
          · exact hlt
      rw [hset]
  refine Finset.sum_bij (fun h _ ↦ φ h) hφ_mem hφ_inj (fun b hb ↦
      let ⟨a, ha, hba⟩ := Finset.surj_on_of_inj_on_of_card_le (fun h _ ↦ φ h) hφ_mem
        (fun a₁ a₂ ha₁ ha₂ heq ↦ hφ_inj a₁ ha₁ a₂ ha₂ heq) hcard b hb
      ⟨a, ha, hba.symm⟩)
    fun h _ ↦ ?_
  obtain ⟨k, hk⟩ := hφ_dvd h
  rw [← Complex.exp_nat_mul]
  have hkC : ((-sl2TopLeft c h : ℤ) : ℂ) = ((φ h : ℕ) : ℂ) - (c : ℂ) * (k : ℂ) := by
    have hk' : (-sl2TopLeft c h : ℤ) = (φ h : ℤ) - (c : ℤ) * k := by omega
    rw [hk']; push_cast; ring
  rw [hkC, show 2 * (Real.pi : ℂ) * Complex.I * (((φ h : ℕ) : ℂ) - (c : ℂ) * (k : ℂ)) *
      (M u : ℂ) / (c : ℂ) =
      (((φ h * M u : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (c : ℂ))) +
        ((-k * (M u : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; field_simp [hcC]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 3. Farey Dissection Assembly and Main Rademacher Expansion -/

private lemma sum_fareyHalfOpenFinset {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℚ → α) :
    ∑ q ∈ Rat.fareyHalfOpenFinset N, f q =
      ∑ c ∈ Finset.Icc 1 N, ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
        f ((h : ℚ) / (c : ℚ)) := by
  rw [Rat.fareyHalfOpenFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_image fun h₁ _ h₂ _ heq ↦ ?_
    have hc0 : (c : ℚ) ≠ 0 := by
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      exact_mod_cast (by omega : c ≠ 0)
    exact_mod_cast (div_left_inj₀ hc0).mp heq
  · intro c₁ hc₁ c₂ hc₂ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    rintro _ ⟨h₁, ⟨_, hcop₁⟩, rfl⟩ ⟨h₂, ⟨_, hcop₂⟩, heq⟩
    have hd₁ : (((h₁ : ℤ) / (c₁ : ℤ) : ℚ).den : ℤ) = (c₁ : ℤ) :=
      Rat.den_div_eq_of_coprime (by exact_mod_cast (Finset.mem_Icc.mp hc₁).1) (by simpa using hcop₁)
    have hd₂ : (((h₂ : ℤ) / (c₂ : ℤ) : ℚ).den : ℤ) = (c₂ : ℤ) :=
      Rat.den_div_eq_of_coprime (by exact_mod_cast (Finset.mem_Icc.mp hc₂).1) (by simpa using hcop₂)
    have h1 : ((h₁ : ℚ) / (c₁ : ℚ)).den = c₁ := Int.ofNat_inj.mp (by simpa using hd₁)
    have h2 : ((h₂ : ℚ) / (c₂ : ℚ)).den = c₂ := Int.ofNat_inj.mp (by simpa using hd₂)
    exact hne (h1 ▸ h2 ▸ (congrArg Rat.den heq).symm)

private lemma den_rat_div_eq {c h : ℕ} (hc : 1 ≤ c) (hcop : Nat.Coprime h c) :
    ((h : ℚ) / (c : ℚ)).den = c := by
  have hd : (((h : ℤ) / (c : ℤ) : ℚ).den : ℤ) = (c : ℤ) :=
    Rat.den_div_eq_of_coprime (by exact_mod_cast hc) (by simpa using hcop)
  exact Int.ofNat_inj.mp (by simpa using hd)

private lemma rat_div_mem_fareyHalfOpenFinset {N c h : ℕ} (hc : c ∈ Finset.Icc 1 N)
    (hh : h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c)) :
    ((h : ℚ) / (c : ℚ)) ∈ Rat.fareyHalfOpenFinset N := by
  rw [Rat.fareyHalfOpenFinset_def, Finset.mem_biUnion]
  exact ⟨c, hc, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩

private lemma arc_principal_eq (m₀ : ℕ) (r₀ : ZMod 4) {N c h s : ℕ} (_hN : 1 ≤ N) (hc : 1 ≤ c)
    (hcop : Nat.Coprime h c) (u : ℝ) :
    let y : ℝ := 1 / (N : ℝ) ^ 2
    have hy : 0 < y := by positivity
    let q : ℚ := (h : ℚ) / (c : ℚ)
    let τ : ℍ := uhpPt ((q : ℝ) + u) y hy
    let γ : SL(2, ℤ) := sl2OfCoprime hcop
    let w : ℂ := fordT c N u
    let A : ℝ := Real.pi * (m₀ : ℝ) / (4 * (c : ℝ))
    let B : ℝ := Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ))
    (γ • τ).im = w.re / (c : ℝ) ∧
    denom γ⁻¹ ((γ • τ : ℍ) : ℂ) = -Complex.I * w ∧
    (denom γ⁻¹ ((γ • τ : ℍ) : ℂ) ^ (-2 : ℤ) *
        Complex.sqrt (denom γ⁻¹ ((γ • τ : ℍ) : ℂ))) *
      (2 * weilMatrix γ⁻¹ (s : ZMod 4) r₀ * (q8 (γ • τ) ^ m₀)⁻¹) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4) =
    (2 * weilMatrix γ⁻¹ (s : ZMod 4) r₀ *
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ))) *
      (Complex.I * Complex.exp (-(Real.pi : ℂ) * Complex.I / 4))) *
      ((1 / (c : ℂ)) * (rademacherKernel A B w * (Complex.I * (c : ℂ) * w ^ 2))) := by
  intro y hy q τ γ w A B
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨h00, h01, h10, h11, hdet, hi00, _, hi10, hi11⟩ := sl2OfCoprime_spec hcop
  let D₀ : ℂ := (c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ))
  have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ by
    have hre : (c : ℝ) * y = 0 := by simpa [D₀] using congrArg Complex.re h0
    linarith [mul_pos hc_pos hy]
  have hw_eq : w = D₀⁻¹ := by dsimp only [w]; rw [fordT_def]
  have hDw : D₀ * w = 1 := by rw [hw_eq, mul_inv_cancel₀ hD₀_ne]
  have hτ_coe : (τ : ℂ) = (h : ℂ) / (c : ℂ) + (u : ℂ) + (y : ℂ) * Complex.I := by
    simp only [τ, uhpPt_coe, q, Complex.ofReal_add, Rat.cast_div, Rat.cast_natCast,
      Complex.ofReal_div, Complex.ofReal_natCast]
  have hden_γ : (c : ℂ) * (τ : ℂ) - (h : ℂ) = Complex.I * D₀ := by
    rw [hτ_coe]; dsimp [D₀]; field_simp [hcC]; ring_nf; rw [Complex.I_sq]; ring
  have hγτ_coe : ((γ • τ : ℍ) : ℂ) = (sl2TopLeft c h : ℂ) / (c : ℂ) + Complex.I * w / (c : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast]
    change ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) = _
    rw [h00, h01, h10, h11]; push_cast
    rw [show (c : ℂ) * (τ : ℂ) + -(h : ℂ) = Complex.I * D₀ by linear_combination hden_γ,
      ← add_div, div_eq_div_iff (mul_ne_zero Complex.I_ne_zero hD₀_ne) hcC, hτ_coe]
    have hdetC : (sl2TopLeft c h : ℂ) * (-(h : ℂ)) - (sl2TopRight c h : ℂ) * (c : ℂ) = 1 := by
      exact_mod_cast hdet
    calc ((sl2TopLeft c h : ℂ) * ((h : ℂ) / (c : ℂ) + (u : ℂ) + (y : ℂ) * Complex.I) +
          (sl2TopRight c h : ℂ)) * (c : ℂ)
        = (sl2TopLeft c h : ℂ) * (h : ℂ) + (sl2TopRight c h : ℂ) * (c : ℂ) +
            (sl2TopLeft c h : ℂ) * (c : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) := by
          field_simp [hcC]; ring
      _ = -1 + (sl2TopLeft c h : ℂ) * (c : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) := by
          linear_combination -hdetC
      _ = Complex.I ^ 2 * (D₀ * w) + (sl2TopLeft c h : ℂ) * (Complex.I * D₀) := by
          rw [Complex.I_sq, hDw]; dsimp [D₀]; ring_nf; rw [Complex.I_sq]; ring
      _ = ((sl2TopLeft c h : ℂ) + Complex.I * w) * (Complex.I * D₀) := by ring
  have hγτ_im : (γ • τ).im = w.re / (c : ℝ) := by
    change ((γ • τ : ℍ) : ℂ).im = w.re / (c : ℝ)
    have h1 : ((sl2TopLeft c h : ℂ) / (c : ℂ)).im = 0 := by
      rw [show (sl2TopLeft c h : ℂ) / (c : ℂ) =
          (((sl2TopLeft c h : ℝ) / (c : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
    have h2 : (Complex.I * w / (c : ℂ)).im = w.re / (c : ℝ) := by
      rw [show Complex.I * w / (c : ℂ) = (Complex.I * w) * (((c : ℝ)⁻¹ : ℝ) : ℂ) by
        push_cast; rw [div_eq_mul_inv], Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_mul_im, mul_zero, zero_add, div_eq_mul_inv]
    rw [hγτ_coe, Complex.add_im, h1, h2, zero_add]
  have hinv_gl :
      (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ))⁻¹ =
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹) := by
    simp
  have hdenom_inv : denom γ⁻¹ ((γ • τ : ℍ) : ℂ) = -Complex.I * w := by
    rw [hinv_gl, ModularGroup.denom_apply]
    simp only [γ, hi10, hi11, Int.cast_neg, Int.cast_natCast, hγτ_coe]
    field_simp [hcC]; ring
  refine ⟨hγτ_im, hdenom_inv, ?_⟩
  have hw_re : 0 < w.re := by rw [(fordT_re_im c N u).1]; positivity
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  have hD_pow : (-Complex.I * w) ^ (-2 : ℤ) * Complex.sqrt (-Complex.I * w) =
      (Complex.I * Complex.exp (-(Real.pi : ℂ) * Complex.I / 4)) *
        ((1 / (c : ℂ)) * (w ^ (-(7 / 2 : ℂ)) * (Complex.I * (c : ℂ) * w ^ 2))) := by
    rw [sqrt_neg_I_mul_of_re_pos hw_re, zpow_neg, zpow_ofNat, mul_pow,
      show (-Complex.I) ^ 2 = -1 by ring_nf; exact Complex.I_sq, neg_one_mul, inv_neg]
    have hcp : (w ^ 2)⁻¹ * w ^ (1 / 2 : ℂ) = w ^ (-(7 / 2 : ℂ)) * w ^ 2 := by
      rw [← Complex.cpow_natCast w 2, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hw0,
        ← Complex.cpow_add _ _ hw0]; congr 1; ring
    calc -((w ^ 2)⁻¹) * (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) * w ^ (1 / 2 : ℂ))
        = -Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) * ((w ^ 2)⁻¹ * w ^ (1 / 2 : ℂ)) := by ring
      _ = Complex.I ^ 2 * Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) *
            (w ^ (-(7 / 2 : ℂ)) * w ^ 2) := by rw [Complex.I_sq, hcp]; ring
      _ = _ := by field_simp [hcC]
  have hexp_prod : (q8 (γ • τ) ^ m₀)⁻¹ *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ))) *
        Complex.exp ((A : ℂ) * w + (B : ℂ) / w) := by
    have hτ_w : (τ : ℂ) = (h : ℂ) / (c : ℂ) + Complex.I / ((c : ℂ) * w) := by
      have hcw : ((c : ℂ) * w)⁻¹ = (y : ℂ) - Complex.I * (u : ℂ) := by
        rw [hw_eq]; dsimp [D₀]; rw [mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hcC, one_mul]
      rw [hτ_coe, div_eq_mul_inv _ ((c : ℂ) * w), hcw]; ring_nf; rw [Complex.I_sq]; ring
    rw [q8_pow_inv_eq, ← Complex.exp_add, ← Complex.exp_add, hγτ_coe, hτ_w]
    congr 1; dsimp [A, B]; push_cast; field_simp [hcC, hw0]; ring_nf; rw [Complex.I_sq]; ring
  rw [hdenom_inv, hD_pow, rademacherKernel_def]
  calc (Complex.I * Complex.exp (-(Real.pi : ℂ) * Complex.I / 4)) *
        ((1 / (c : ℂ)) * (w ^ (-(7 / 2 : ℂ)) * (Complex.I * (c : ℂ) * w ^ 2))) *
        (2 * weilMatrix γ⁻¹ (s : ZMod 4) r₀ * (q8 (γ • τ) ^ m₀)⁻¹) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4)
      = (2 * weilMatrix γ⁻¹ (s : ZMod 4) r₀ *
          (Complex.I * Complex.exp (-(Real.pi : ℂ) * Complex.I / 4))) *
          ((q8 (γ • τ) ^ m₀)⁻¹ *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4)) *
          ((1 / (c : ℂ)) * (w ^ (-(7 / 2 : ℂ)) * (Complex.I * (c : ℂ) * w ^ 2))) := by ring
    _ = _ := by rw [hexp_prod]; ring

private lemma norm_complex_sqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [Complex.sqrt, Complex.norm_cpow_of_ne_zero hz,
      show (2⁻¹ : ℂ).re = (1 / 2 : ℝ) by norm_num,
      show (2⁻¹ : ℂ).im = 0 by norm_num, mul_zero, Real.exp_zero, div_one, Real.sqrt_eq_rpow]

private lemma arc_remainder_bound (m₀ : ℕ) (r₀ : ZMod 4) (P : ZMod 4 → ℍ → ℂ)
    {C₀ : ℝ} (hC₀_nonneg : 0 ≤ C₀)
    (hC₀ : ∀ (t : ZMod 4) (τ : ℍ), 1 / 2 ≤ τ.im →
      ‖P t τ - if t = r₀ then 2 * (q8 τ ^ m₀)⁻¹ else 0‖ ≤ C₀)
    {N c h s : ℕ} (hN : 1 ≤ N) (hc : 1 ≤ c) (hcN : c ≤ N) (hh : h < c) (hcop : Nat.Coprime h c) :
    let y : ℝ := 1 / (N : ℝ) ^ 2
    have hy : 0 < y := by positivity
    let q : ℚ := (h : ℚ) / (c : ℚ)
    let θ₁ : ℝ := fareyThetaLeft N q
    let θ₂ : ℝ := fareyThetaRight N q
    let γ : SL(2, ℤ) := sl2OfCoprime hcop
    let R_arc : ℝ → ℂ := fun u ↦
      (denom γ⁻¹ ((γ • uhpPt ((q : ℝ) + u) y hy : ℍ) : ℂ) ^ (-2 : ℤ) *
        Complex.sqrt (denom γ⁻¹ ((γ • uhpPt ((q : ℝ) + u) y hy : ℍ) : ℂ))) *
        (∑ t : ZMod 4, weilMatrix γ⁻¹ (s : ZMod 4) t *
          (P t (γ • uhpPt ((q : ℝ) + u) y hy) -
            if t = r₀ then 2 * (q8 (γ • uhpPt ((q : ℝ) + u) y hy) ^ m₀)⁻¹ else 0)) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 *
          (uhpPt ((q : ℝ) + u) y hy : ℂ) / 4)
    ∀ u ∈ Set.uIcc (-θ₁) θ₂,
      ‖R_arc u‖ ≤ (4 * C₀ * Real.exp (Real.pi * (s : ℝ) ^ 2 / 4)) * (N : ℝ)⁻¹ := by
  intro y hy q θ₁ θ₂ γ R_arc u hu
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hq_mem : q ∈ Rat.fareyHalfOpenFinset N := rat_div_mem_fareyHalfOpenFinset
    (Finset.mem_Icc.mpr ⟨hc, hcN⟩) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hcop⟩)
  obtain ⟨hθ₁_lo, hθ₁_hi, hθ₂_lo, hθ₂_hi⟩ := fareyTheta_bounds hN hq_mem
  have hq_den : q.den = c := den_rat_div_eq hc hcop
  rw [hq_den] at hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le (by positivity) hθ₁_lo
  have hθ₂_pos : 0 < θ₂ := lt_of_lt_of_le (by positivity) hθ₂_lo
  rw [Set.uIcc_of_le (le_trans (neg_nonpos.mpr hθ₁_pos.le) hθ₂_pos.le)] at hu
  have hu_abs : |u| ≤ 1 / ((c : ℝ) * ((N : ℝ) + 1)) :=
    abs_le.mpr ⟨(neg_le_neg hθ₁_hi).trans hu.1, hu.2.trans hθ₂_hi⟩
  obtain ⟨hD_sq, him_div, _⟩ := fordT_small_u hc hcN hu_abs
  obtain ⟨hγ_im, hdenom_inv, _⟩ := arc_principal_eq m₀ r₀ (s := s) hN hc hcop u
  let τ : ℍ := uhpPt ((q : ℝ) + u) y hy
  let w : ℂ := fordT c N u
  let D₀ : ℂ := (c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ))
  have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ by
    have hre : (c : ℝ) * y = 0 := by simpa [D₀] using congrArg Complex.re h0
    linarith [mul_pos hc_pos hy]
  have hw_eq : w = D₀⁻¹ := by dsimp only [w]; rw [fordT_def]
  have hw_norm : ‖w‖ = ‖D₀‖⁻¹ := by rw [hw_eq, norm_inv]
  have hr_pos : 0 < ‖D₀‖ := norm_pos_iff.mpr hD₀_ne
  have h_fac1 : ‖denom γ⁻¹ ((γ • τ : ℍ) : ℂ) ^ (-2 : ℤ) *
        Complex.sqrt (denom γ⁻¹ ((γ • τ : ℍ) : ℂ))‖ ≤
      2 / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
    rw [hdenom_inv, norm_mul, norm_zpow, norm_complex_sqrt, norm_mul, norm_neg, Complex.norm_I,
      one_mul, hw_norm, zpow_neg, zpow_ofNat, inv_pow, inv_inv]
    have hsq_le :
        (‖D₀‖ ^ 2 * Real.sqrt (‖D₀‖⁻¹)) ^ 2 ≤ (2 / ((N : ℝ) * Real.sqrt (N : ℝ))) ^ 2 := by
      have h1 : (‖D₀‖ ^ 2 * Real.sqrt (‖D₀‖⁻¹)) ^ 2 = ‖D₀‖ ^ 3 := by
        rw [mul_pow, ← pow_mul, Real.sq_sqrt (inv_nonneg.mpr hr_pos.le)]; field_simp [hr_pos.ne']
      have h2 : (2 / ((N : ℝ) * Real.sqrt (N : ℝ))) ^ 2 = 4 / (N : ℝ) ^ 3 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
      have hr_le : ‖D₀‖ ≤ 2 / (N : ℝ) := by
        rw [← sq_le_sq₀ hr_pos.le (by positivity), div_pow]
        exact hD_sq.trans (by gcongr; norm_num)
      rw [h1, h2, show ‖D₀‖ ^ 3 = ‖D₀‖ ^ 2 * ‖D₀‖ by ring, show (4 : ℝ) / (N : ℝ) ^ 3 =
        (2 / (N : ℝ) ^ 2) * (2 / (N : ℝ)) by ring]
      exact mul_le_mul hD_sq hr_le hr_pos.le (by positivity)
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
  have h_fac2 : ‖∑ t : ZMod 4, weilMatrix γ⁻¹ (s : ZMod 4) t *
        (P t (γ • τ) - if t = r₀ then 2 * (q8 (γ • τ) ^ m₀)⁻¹ else 0)‖ ≤
      2 * C₀ * Real.sqrt (N : ℝ) := by
    have hcN' : Real.sqrt (c : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hcN)
    refine (norm_sum_le_of_le _ (n := fun _ ↦ (Real.sqrt (c : ℝ) / 2) * C₀)
      fun t _ ↦ ?_).trans ?_
    · rw [norm_mul]
      exact mul_le_mul (norm_weilMatrix_sl2OfCoprime_inv_le hc hcop _ t)
        (hC₀ t (γ • τ) (by linarith [hγ_im, him_div])) (norm_nonneg _) (by positivity)
    · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast
      calc (4 : ℝ) * (Real.sqrt (c : ℝ) / 2 * C₀) = 2 * C₀ * Real.sqrt (c : ℝ) := by ring
        _ ≤ 2 * C₀ * Real.sqrt (N : ℝ) := by gcongr
  have h_fac3 : ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4)‖ ≤
      Real.exp (Real.pi * (s : ℝ) ^ 2 / 4) := by
    have hre : (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4).re =
        Real.pi * (s : ℝ) ^ 2 * y / 4 := by
      have hτcoe : (τ : ℂ) = (((q : ℝ) + u : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        simp [τ, uhpPt_coe]
      rw [hτcoe, show -(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 *
          ((((q : ℝ) + u : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 4 =
          ((Real.pi * (s : ℝ) ^ 2 * y / 4 : ℝ) : ℂ) +
            ((-(Real.pi * (s : ℝ) ^ 2 * ((q : ℝ) + u) / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring_nf; rw [Complex.I_sq]; ring,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr ?_
    have hy1 : y ≤ 1 := by
      dsimp [y]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 N hN
    calc Real.pi * (s : ℝ) ^ 2 * y / 4 ≤ Real.pi * (s : ℝ) ^ 2 * 1 / 4 := by gcongr
      _ = Real.pi * (s : ℝ) ^ 2 / 4 := by ring
  dsimp only [R_arc]
  rw [norm_mul, norm_mul]
  have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  calc ‖denom γ⁻¹ ((γ • τ : ℍ) : ℂ) ^ (-2 : ℤ) *
          Complex.sqrt (denom γ⁻¹ ((γ • τ : ℍ) : ℂ))‖ *
        ‖∑ t : ZMod 4, weilMatrix γ⁻¹ (s : ZMod 4) t *
          (P t (γ • τ) - if t = r₀ then 2 * (q8 (γ • τ) ^ m₀)⁻¹ else 0)‖ *
        ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4)‖
      ≤ (2 / ((N : ℝ) * Real.sqrt (N : ℝ))) * (2 * C₀ * Real.sqrt (N : ℝ)) *
          Real.exp (Real.pi * (s : ℝ) ^ 2 / 4) := by gcongr
    _ = (4 * C₀ * Real.exp (Real.pi * (s : ℝ) ^ 2 / 4)) * (N : ℝ)⁻¹ := by
        field_simp [hN_pos.ne', hsqrtN]; ring

private noncomputable def arcConst (m₀ s c h : ℕ) (r₀ : ZMod 4) : ℂ :=
  if hcop : Nat.Coprime h c then
    2 * weilMatrix (sl2OfCoprime hcop)⁻¹ (s : ZMod 4) r₀ *
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ))) *
      (Complex.I * Complex.exp (-(Real.pi : ℂ) * Complex.I / 4))
  else 0

private lemma norm_arcConst_le {m₀ s c h : ℕ} (hc : 1 ≤ c) (r₀ : ZMod 4) :
    ‖arcConst m₀ s c h r₀‖ ≤ Real.sqrt (c : ℝ) := by
  dsimp only [arcConst]
  split_ifs with hcop
  · have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have he1 : ‖Complex.exp (-(Real.pi : ℂ) * Complex.I *
        ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ)))‖ = 1 := by
      rw [show -(Real.pi : ℂ) * Complex.I *
          ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ)) =
          (((-Real.pi * ((m₀ : ℝ) * (sl2TopLeft c h : ℝ) + (s : ℝ) ^ 2 * (h : ℝ)) /
            (4 * (c : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.I * Complex.exp (-(Real.pi : ℂ) * Complex.I / 4)‖ = 1 := by
      rw [norm_mul, Complex.norm_I, one_mul,
        show -(Real.pi : ℂ) * Complex.I / 4 = (((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, he1, he2, mul_one, mul_one]
    exact (mul_le_mul_of_nonneg_left (norm_weilMatrix_sl2OfCoprime_inv_le hc hcop _ r₀)
      zero_le_two).trans_eq (by ring)
  · rw [norm_zero]; positivity

private lemma arcConst_sum_eq {m₀ s c : ℕ} (hc : 1 ≤ c) {r₀ : ZMod 4}
    (hm₀_sum : m₀ + r₀.val ^ 2 = 8) (hr₀_neg : -r₀ = r₀) :
    ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c), arcConst m₀ s c h r₀ =
      (Complex.I / (Real.sqrt (c : ℝ) : ℂ)) *
        (∑ u ∈ Finset.range c,
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
            (2 * (c : ℂ))) *
          (Nat.ramanujanSum c
            ((((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat : ℂ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hsqcC : ((Real.sqrt (c : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
  have hexp_half : Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) = -Complex.I := by
    rw [← Complex.exp_add, show -(Real.pi : ℂ) * Complex.I / 4 + -(Real.pi : ℂ) * Complex.I / 4 =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp
  rw [← kloosterman_sum_eq_ramanujan hc hm₀_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hcop : Nat.Coprime h c := (Finset.mem_filter.mp hh).2
  dsimp only [arcConst]
  rw [dite_eq_left_of_eq_true (eq_true hcop), weilMatrix_sl2OfCoprime_inv hc hcop, hr₀_neg]
  set G : ℂ := weilGaussSum (h : ℤ) (-sl2TopLeft c h) c ((s : ZMod 4).val : ℤ) (r₀.val : ℤ)
  set E : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I *
    ((m₀ : ℂ) * (sl2TopLeft c h : ℂ) + (s : ℂ) ^ 2 * (h : ℂ)) / (4 * (c : ℂ)))
  set ζ : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I / 4)
  calc 2 * (Complex.I * (ζ / (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ)) * G)) * E * (Complex.I * ζ)
      = (Complex.I ^ 2 * (ζ * ζ) / (Real.sqrt (c : ℝ) : ℂ)) * (E * G) := by
          field_simp [hsqcC]
    _ = _ := by rw [hexp_half, Complex.I_sq]; ring

private lemma rademacherTerm_eq_kloosterman_vertical {m₀ s c : ℕ} (hm₀ : 0 < m₀) (hs : 1 ≤ s)
    (hc : 1 ≤ c) {r₀ : ZMod 4} (hm₀_sum : m₀ + r₀.val ^ 2 = 8) (hr₀_neg : -r₀ = r₀) :
    let A : ℝ := Real.pi * (m₀ : ℝ) / (4 * (c : ℝ))
    let B : ℝ := Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ))
    (∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c), arcConst m₀ s c h r₀) *
      ((Complex.I / (c : ℂ)) *
        ∫ v : ℝ, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) =
      rademacherRamanujanTerm m₀ r₀ s c := by
  intro A B
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hsqc_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
  have hsqcC : ((Real.sqrt (c : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqc_pos.ne'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_sum := arcConst_sum_eq (s := s) hc hm₀_sum hr₀_neg
  have h_vert := integral_rademacherKernel_vertical (by norm_num : (0 : ℝ) < 1 / 2) hA_pos hB_pos
  have h_arg : 2 * Real.sqrt (A * B) =
      Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (c : ℝ)) := by
    have hAB : A * B = (Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (4 * (c : ℝ))) ^ 2 := by
      dsimp [A, B]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm₀_pos.le]; ring
    rw [hAB, Real.sqrt_sq (by positivity)]; ring
  have h_pre : 2 * Real.pi * A / (B ^ (3 / 2 : ℝ) * Real.sqrt Real.pi) =
      4 * (m₀ : ℝ) * Real.sqrt (c : ℝ) / (s : ℝ) ^ 3 := by
    have hB_rpow : B ^ (3 / 2 : ℝ) = B * Real.sqrt B := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hB_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hB_pi : Real.sqrt B * Real.sqrt Real.pi =
        Real.pi * (s : ℝ) / (2 * Real.sqrt (c : ℝ)) := by
      rw [← Real.sqrt_mul hB_pos.le, show B * Real.pi =
          (Real.pi * (s : ℝ) / (2 * Real.sqrt (c : ℝ))) ^ 2 by
        dsimp [B]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hc_pos.le]; ring,
        Real.sqrt_sq (by positivity)]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hB_rpow, mul_assoc B, hB_pi]
    dsimp [A, B]
    field_simp [hpi_ne, hc_pos.ne', hs_pos.ne', hsqc_pos.ne']; ring
  rw [h_arg, h_pre] at h_vert
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h_vert
  rw [h_sum, h_vert, rademacherRamanujanTerm_def]
  set S : ℂ := ∑ u ∈ Finset.range c,
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
      (2 * (c : ℂ))) *
    (Nat.ramanujanSum c
      ((((r₀.val : ℤ) + 4 * (u : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat : ℂ)
  set Bes : ℂ := (besselFactor (Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (c : ℝ))) : ℂ)
  push_cast
  calc (Complex.I / (Real.sqrt (c : ℝ) : ℂ)) * S *
        ((Complex.I / (c : ℂ)) * ((4 * (m₀ : ℂ) * (Real.sqrt (c : ℝ) : ℂ) / (s : ℂ) ^ 3) * Bes))
      = ((Complex.I * Complex.I) * (4 * (m₀ : ℂ)) *
          ((Real.sqrt (c : ℝ) : ℂ) / (Real.sqrt (c : ℝ) : ℂ)) / ((s : ℂ) ^ 3 * (c : ℂ))) *
          S * Bes := by field_simp [hsqcC, hcC, hsC]
    _ = _ := by rw [Complex.I_mul_I, div_self hsqcC]; ring

/-- Exact convergent Rademacher–Ramanujan expansion for the `s^2`-th Fourier coefficient of any
weight-`-3/2` vector-valued mock modular form for `ρ₂` with principal part `2 e_{r₀} q^{-m₀/8}`. -/
theorem hasSum_rademacher_of_mockVec {m₀ : ℕ} (hm₀_pos : 0 < m₀) {r₀ : ZMod 4}
    (hm₀_sum : m₀ + r₀.val ^ 2 = 8) (hr₀_neg : -r₀ = r₀)
    (P : ZMod 4 → ℍ → ℂ) (a : ℤ → ZMod 4 → ℚ)
    (hP_mdiff : ∀ r, MDiff (P r))
    (hP_trans : ∀ (γ : SL(2, ℤ)) r τ, P r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) * ∑ t : ZMod 4, weilMatrix γ r t * P t τ)
    (hP_hasSum : ∀ r τ, HasSum (fun m : ℕ ↦ (a ((m : ℤ) - 8) r : ℂ) * q8 τ ^ m)
      (Function.Periodic.qParam 1 τ * P r τ))
    (ha_mod : ∀ (n : ℤ) (r : ZMod 4),
      (n : ZMod 8) ≠ ((r.val ^ 2 : ℕ) : ZMod 8) → a n r = 0)
    (hP_bdd : ∀ t, IsBoundedAtImInfty (fun τ ↦
      P t τ - if t = r₀ then 2 * (q8 τ ^ m₀)⁻¹ else 0))
    {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun c₀ : ℕ ↦ rademacherRamanujanTerm m₀ r₀ s (c₀ + 1))
      (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := uniform_bound_Psub m₀ r₀ P hP_mdiff hP_trans hP_bdd
  let T : ℂ := ∑' c₀ : ℕ, rademacherRamanujanTerm m₀ r₀ s (c₀ + 1)
  have hT_hasSum : HasSum (fun c₀ : ℕ ↦ rademacherRamanujanTerm m₀ r₀ s (c₀ + 1)) T :=
    (summable_norm_rademacherRamanujanTerm m₀ r₀ s).of_norm.hasSum
  have h_partial : ∀ N : ℕ,
      ∑ c ∈ Finset.Icc 1 N, rademacherRamanujanTerm m₀ r₀ s c =
        ∑ c₀ ∈ Finset.range N, rademacherRamanujanTerm m₀ r₀ s (c₀ + 1) := fun N ↦
    Finset.sum_nbij (fun c ↦ c - 1)
      (fun c hc ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hc; omega))
      (fun a ha b hb hab ↦ by
        dsimp only at hab
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun c₀ hc₀ ↦ ⟨c₀ + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hc₀; omega⟩, by simp⟩)
      (fun c hc ↦ by
        have := Finset.mem_Icc.mp hc; rw [Nat.sub_add_cancel (by omega)])
  have ht_T : Tendsto (fun N : ℕ ↦ ∑ c ∈ Finset.Icc 1 N, rademacherRamanujanTerm m₀ r₀ s c)
      atTop (𝓝 T) := by
    simp_rw [h_partial]; exact hT_hasSum.tendsto_sum_nat
  let K_rem : ℝ := 4 * C₀ * Real.exp (Real.pi * (s : ℝ) ^ 2 / 4)
  let K₁ : ℝ :=
    8 * Real.exp (Real.pi * (m₀ : ℝ) + 25 * Real.pi * (s : ℝ) ^ 2) * 5 ^ (7 / 2 : ℝ)
  let K₂ : ℝ :=
    4 / 5 * Real.exp (Real.pi * (m₀ : ℝ) / 8 + Real.pi * (s : ℝ) ^ 2 / 2) * 5 ^ (5 / 2 : ℝ)
  have hK_rem : 0 ≤ K_rem := by dsimp [K_rem]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have h_err : ∀ N : ℕ, 1 ≤ N →
      ‖(a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) -
          ∑ c ∈ Finset.Icc 1 N, rademacherRamanujanTerm m₀ r₀ s c‖ ≤
        (K_rem + K₁ + K₂) * (N : ℝ)⁻¹ := by
    intro N hN
    let y : ℝ := 1 / (N : ℝ) ^ 2
    have hy : 0 < y := by positivity
    let f : ℝ → ℂ := fun x ↦ P (s : ZMod 4) (uhpPt x y hy) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4)
    have hf_cont : Continuous f := by
      have hP_cont : Continuous (fun x : ℝ ↦ P (s : ZMod 4) (uhpPt x y hy)) := by
        have hcomp : (fun x : ℝ ↦ P (s : ZMod 4) (uhpPt x y hy)) =
            fun x : ℝ ↦ (P (s : ZMod 4) ∘ UpperHalfPlane.ofComplex)
              ((x : ℂ) + (y : ℂ) * Complex.I) := by
          ext x
          apply congrArg (P (s : ZMod 4))
          apply UpperHalfPlane.ext
          have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
          rw [uhpPt_coe, UpperHalfPlane.ofComplex_apply_of_im_pos him]
        rw [hcomp]
        exact continuous_iff_continuousAt.mpr fun x ↦
          ((UpperHalfPlane.mdifferentiable_iff.mp (hP_mdiff (s : ZMod 4)) _
            (by simp [hy])).differentiableAt
              (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [hy]))).continuousAt.comp
            (by fun_prop)
      refine hP_cont.mul (Complex.continuous_exp.comp ?_)
      have hcoe_cont : Continuous (fun x : ℝ ↦ (uhpPt x y hy : ℂ)) := by
        simp_rw [uhpPt_coe]; fun_prop
      exact continuous_const.mul hcoe_cont |>.div_const _
    have hf_per : Function.Periodic f 1 := fourier_integrand_periodic P hP_trans s hy
    have ha_eq : (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) =
        ∑ c ∈ Finset.Icc 1 N, ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
          ∫ u in (-fareyThetaLeft N ((h : ℚ) / (c : ℚ)))..
              (fareyThetaRight N ((h : ℚ) / (c : ℚ))),
            f (((h : ℚ) / (c : ℚ) : ℝ) + u) := by
      rw [← integral_mock_fourier P a hP_hasSum ha_mod s hy,
        fareyDissect_intervalIntegral hN hf_cont hf_per, sum_fareyHalfOpenFinset]
      push_cast; rfl
    let R_int : ℕ → ℕ → ℂ := fun c h ↦
      if hcop : Nat.Coprime h c then
        let q : ℚ := (h : ℚ) / (c : ℚ)
        let θ₁ : ℝ := fareyThetaLeft N q
        let θ₂ : ℝ := fareyThetaRight N q
        let γ : SL(2, ℤ) := sl2OfCoprime hcop
        ∫ u in (-θ₁)..θ₂,
          (denom γ⁻¹ ((γ • uhpPt ((q : ℝ) + u) y hy : ℍ) : ℂ) ^ (-2 : ℤ) *
            Complex.sqrt (denom γ⁻¹ ((γ • uhpPt ((q : ℝ) + u) y hy : ℍ) : ℂ))) *
            (∑ t : ZMod 4, weilMatrix γ⁻¹ (s : ZMod 4) t *
              (P t (γ • uhpPt ((q : ℝ) + u) y hy) -
                if t = r₀ then 2 * (q8 (γ • uhpPt ((q : ℝ) + u) y hy) ^ m₀)⁻¹ else 0)) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 *
              (uhpPt ((q : ℝ) + u) y hy : ℂ) / 4)
      else 0
    let I_shift : ℕ → ℕ → ℂ := fun c h ↦
      if hcop : Nat.Coprime h c then
        let q : ℚ := (h : ℚ) / (c : ℚ)
        let θ₁ : ℝ := fareyThetaLeft N q
        let θ₂ : ℝ := fareyThetaRight N q
        let A : ℝ := Real.pi * (m₀ : ℝ) / (4 * (c : ℝ))
        let B : ℝ := Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ))
        (1 / (c : ℂ)) * (∫ u in (-θ₁)..θ₂,
          rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)) -
        (Complex.I / (c : ℂ)) *
          ∫ v : ℝ, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)
      else 0
    have h_diff_eq : (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) -
          ∑ c ∈ Finset.Icc 1 N, rademacherRamanujanTerm m₀ r₀ s c =
        (∑ c ∈ Finset.Icc 1 N, ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
          arcConst m₀ s c h r₀ * I_shift c h) +
        (∑ c ∈ Finset.Icc 1 N, ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
          R_int c h) := by
      rw [ha_eq, sub_eq_iff_eq_add', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      rw [← rademacherTerm_eq_kloosterman_vertical hm₀_pos hs hc1 hm₀_sum hr₀_neg,
        Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hcop : Nat.Coprime h c := (Finset.mem_filter.mp hh).2
      let q : ℚ := (h : ℚ) / (c : ℚ)
      let θ₁ : ℝ := fareyThetaLeft N q
      let θ₂ : ℝ := fareyThetaRight N q
      let γ : SL(2, ℤ) := sl2OfCoprime hcop
      let A : ℝ := Real.pi * (m₀ : ℝ) / (4 * (c : ℝ))
      let B : ℝ := Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ))
      let g_princ : ℝ → ℂ := fun u ↦ arcConst m₀ s c h r₀ *
        ((1 / (c : ℂ)) * (rademacherKernel A B (fordT c N u) *
          (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)))
      let g_rem : ℝ → ℂ := fun u ↦
        (denom γ⁻¹ ((γ • uhpPt ((q : ℝ) + u) y hy : ℍ) : ℂ) ^ (-2 : ℤ) *
          Complex.sqrt (denom γ⁻¹ ((γ • uhpPt ((q : ℝ) + u) y hy : ℍ) : ℂ))) *
          (∑ t : ZMod 4, weilMatrix γ⁻¹ (s : ZMod 4) t *
            (P t (γ • uhpPt ((q : ℝ) + u) y hy) -
              if t = r₀ then 2 * (q8 (γ • uhpPt ((q : ℝ) + u) y hy) ^ m₀)⁻¹ else 0)) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 *
            (uhpPt ((q : ℝ) + u) y hy : ℂ) / 4)
      have h_pt : ∀ u : ℝ, f ((q : ℝ) + u) = g_princ u + g_rem u := fun u ↦ by
        let τ : ℍ := uhpPt ((q : ℝ) + u) y hy
        have hP_inv := hP_trans γ⁻¹ (s : ZMod 4) (γ • τ)
        rw [inv_smul_smul] at hP_inv
        have hinv_gl :
            Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹) =
              (Matrix.SpecialLinearGroup.toGL
                (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ))⁻¹ := by
          simp
        rw [hinv_gl] at hP_inv
        have hsplit : (∑ t : ZMod 4, weilMatrix γ⁻¹ (s : ZMod 4) t * P t (γ • τ)) =
            weilMatrix γ⁻¹ (s : ZMod 4) r₀ * (2 * (q8 (γ • τ) ^ m₀)⁻¹) +
            ∑ t : ZMod 4, weilMatrix γ⁻¹ (s : ZMod 4) t *
              (P t (γ • τ) - if t = r₀ then 2 * (q8 (γ • τ) ^ m₀)⁻¹ else 0) := by
          have hite : (∑ t : ZMod 4, (if t = r₀ then
                weilMatrix γ⁻¹ (s : ZMod 4) t * (2 * (q8 (γ • τ) ^ m₀)⁻¹) else 0)) =
              weilMatrix γ⁻¹ (s : ZMod 4) r₀ * (2 * (q8 (γ • τ) ^ m₀)⁻¹) :=
            (Finset.sum_eq_single r₀ (fun t _ ht ↦ by simp [ht]) (by simp)).trans (by simp)
          rw [← hite, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases ht : t = r₀
          · rw [ht]; simp; ring
          · simp [ht]
        have h_eq1 : f ((q : ℝ) + u) =
            ((denom γ⁻¹ ((γ • τ : ℍ) : ℂ) ^ (-2 : ℤ) *
                Complex.sqrt (denom γ⁻¹ ((γ • τ : ℍ) : ℂ))) *
              (2 * weilMatrix γ⁻¹ (s : ZMod 4) r₀ * (q8 (γ • τ) ^ m₀)⁻¹) *
              Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (τ : ℂ) / 4)) +
            g_rem u := by
          dsimp only [f, g_rem, τ]; rw [hP_inv, hsplit]; ring
        have hp_eq := (arc_principal_eq m₀ r₀ (s := s) hN hc1 hcop u).2.2
        dsimp only [g_princ]; rw [h_eq1, hp_eq]; dsimp only [arcConst]
        rw [dite_eq_left_of_eq_true (eq_true hcop)]
      have hg_princ_cont : Continuous g_princ := by
        have hford_cont : Continuous (fordT c N) := by
          have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hy0 : ∀ u : ℝ, (c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ)) ≠ 0 := fun u h0 ↦ by
            have hre : (c : ℝ) * y = 0 := by simpa using congrArg Complex.re h0
            linarith [mul_pos (by positivity : (0 : ℝ) < c) hy]
          have hford :
              fordT c N = fun u : ℝ ↦ ((c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ)))⁻¹ := by
            ext u; dsimp [y]; rw [fordT_def]
          rw [hford]
          exact ((continuous_const.mul (continuous_const.sub
            (continuous_const.mul Complex.continuous_ofReal))).inv₀ hy0)
        have hrad_cont : Continuous (fun u : ℝ ↦ rademacherKernel A B (fordT c N u)) := by
          refine continuous_iff_continuousAt.mpr fun u ↦ ?_
          have hw_re : 0 < (fordT c N u).re := by rw [(fordT_re_im c N u).1]; positivity
          have hw0 : fordT c N u ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
          have hcp : ContinuousAt (fun w : ℂ ↦ w ^ (-(7 / 2 : ℂ))) (fordT c N u) :=
            continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re))
          have hexp : ContinuousAt (fun w : ℂ ↦ Complex.exp ((A : ℂ) * w + (B : ℂ) / w))
              (fordT c N u) :=
            ((continuousAt_const.mul continuousAt_id).add
              (continuousAt_const.div continuousAt_id hw0)).cexp
          have hcomp : ContinuousAt (fun w : ℂ ↦ rademacherKernel A B w) (fordT c N u) := by
            simp only [rademacherKernel_def]
            exact hcp.mul hexp
          exact hcomp.comp hford_cont.continuousAt
        exact continuous_const.mul (continuous_const.mul
          (hrad_cont.mul (continuous_const.mul (hford_cont.pow 2))))
      have hf_q_cont : Continuous (fun u : ℝ ↦ f ((q : ℝ) + u)) :=
        hf_cont.comp (continuous_const.add continuous_id)
      have hg_rem_cont : Continuous g_rem := by
        have hsub : g_rem = fun u ↦ f ((q : ℝ) + u) - g_princ u := funext fun u ↦ by
          rw [h_pt u]; ring
        rw [hsub]; exact hf_q_cont.sub hg_princ_cont
      have h_int_split : ∫ u in (-θ₁)..θ₂, f ((q : ℝ) + u) =
          (∫ u in (-θ₁)..θ₂, g_princ u) + ∫ u in (-θ₁)..θ₂, g_rem u := by
        simp_rw [h_pt]
        exact intervalIntegral.integral_add (hg_princ_cont.intervalIntegrable _ _)
          (hg_rem_cont.intervalIntegrable _ _)
      have h_princ_eval : ∫ u in (-θ₁)..θ₂, g_princ u =
          arcConst m₀ s c h r₀ * ((1 / (c : ℂ)) * (∫ u in (-θ₁)..θ₂,
            rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2))) := by
        dsimp only [g_princ]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hR_eval : R_int c h = ∫ u in (-θ₁)..θ₂, g_rem u := by
        dsimp only [R_int]; rw [dite_eq_left_of_eq_true (eq_true hcop)]
      have hI_eval : I_shift c h =
          (1 / (c : ℂ)) * (∫ u in (-θ₁)..θ₂, rademacherKernel A B (fordT c N u) *
            (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)) -
          (Complex.I / (c : ℂ)) *
            ∫ v : ℝ, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) := by
        dsimp only [I_shift]; rw [dite_eq_left_of_eq_true (eq_true hcop)]
      dsimp only [q, θ₁, θ₂, A, B] at h_int_split h_princ_eval hR_eval hI_eval
      simp only [Rat.cast_div, Rat.cast_natCast] at h_int_split ⊢
      rw [h_int_split, h_princ_eval, ← hR_eval, hI_eval]; ring
    have h_rem_bd :
        ‖∑ c ∈ Finset.Icc 1 N, ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
          R_int c h‖ ≤ K_rem * (N : ℝ)⁻¹ := by
      refine (norm_sum_le _ _).trans ?_
      have h_inner : ∀ c ∈ Finset.Icc 1 N,
          ‖∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c), R_int c h‖ ≤
            (K_rem * (N : ℝ)⁻¹) * ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
              (fareyThetaLeft N ((h : ℚ) / (c : ℚ)) + fareyThetaRight N ((h : ℚ) / (c : ℚ))) := by
        intro c hc
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        have hcN : c ≤ N := (Finset.mem_Icc.mp hc).2
        rw [Finset.mul_sum]
        refine norm_sum_le_of_le _ fun h hh ↦ ?_
        obtain ⟨hh_lt, hcop⟩ := Finset.mem_filter.mp hh
        rw [Finset.mem_range] at hh_lt
        let q : ℚ := (h : ℚ) / (c : ℚ)
        have hq_mem : q ∈ Rat.fareyHalfOpenFinset N :=
          rat_div_mem_fareyHalfOpenFinset hc hh
        obtain ⟨hθ₁_lo, _, hθ₂_lo, _⟩ := fareyTheta_bounds hN hq_mem
        have hθ₁_pos : 0 < fareyThetaLeft N q := lt_of_lt_of_le (by positivity) hθ₁_lo
        have hθ₂_pos : 0 < fareyThetaRight N q := lt_of_lt_of_le (by positivity) hθ₂_lo
        have hle_u : -fareyThetaLeft N q ≤ fareyThetaRight N q := by linarith
        dsimp only [R_int]; rw [dite_eq_left_of_eq_true (eq_true hcop)]
        have hbd := arc_remainder_bound m₀ r₀ P hC₀_nonneg hC₀ (s := s) hN hc1 hcN hh_lt hcop
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun u hu ↦ hbd u (Set.uIoc_subset_uIcc hu))
        rwa [abs_of_nonneg (by linarith : 0 ≤ fareyThetaRight N q - -fareyThetaLeft N q),
          sub_neg_eq_add, add_comm] at hint
      refine (Finset.sum_le_sum h_inner).trans ?_
      rw [← Finset.mul_sum, ← sum_fareyHalfOpenFinset N (fun q ↦ fareyThetaLeft N q +
        fareyThetaRight N q), sum_fareyTheta hN, mul_one]
    have h_shift_bd :
        ‖∑ c ∈ Finset.Icc 1 N, ∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
          arcConst m₀ s c h r₀ * I_shift c h‖ ≤ (K₁ + K₂) * (N : ℝ)⁻¹ := by
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have h_inner : ∀ c ∈ Finset.Icc 1 N,
          ‖∑ h ∈ (Finset.range c).filter (fun h ↦ Nat.Coprime h c),
            arcConst m₀ s c h r₀ * I_shift c h‖ ≤
            ((N : ℝ) * Real.sqrt (N : ℝ)) * K₁ * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
              Real.sqrt (N : ℝ) * K₂ * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) := by
        intro c hc
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        have hcN : c ≤ N := (Finset.mem_Icc.mp hc).2
        have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
        have hc_le : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcN
        have hsqc_le : Real.sqrt (c : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hc_le
        have hcard : ((Finset.range c).filter (fun h ↦ Nat.Coprime h c)).card ≤ c :=
          (Finset.card_filter_le _ _).trans (by simp)
        refine (norm_sum_le_of_le _ (n := fun _ ↦ Real.sqrt (c : ℝ) *
            (K₁ * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
              (1 / (c : ℝ)) * K₂ * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ))) fun h hh ↦ ?_).trans ?_
        · have hcop : Nat.Coprime h c := (Finset.mem_filter.mp hh).2
          have hq_mem : ((h : ℚ) / (c : ℚ)) ∈ Rat.fareyHalfOpenFinset N :=
            rat_div_mem_fareyHalfOpenFinset hc hh
          obtain ⟨hθ₁_lo, hθ₁_hi, hθ₂_lo, hθ₂_hi⟩ := fareyTheta_bounds hN hq_mem
          rw [den_rat_div_eq hc1 hcop] at hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi
          have hcs := rademacherKernel_contour_shift (m₀ := m₀) hs hc1 hcN
            hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi
          rw [norm_mul]
          refine mul_le_mul (norm_arcConst_le hc1 r₀) ?_ (norm_nonneg _) (by positivity)
          dsimp only [I_shift]; rw [dite_eq_left_of_eq_true (eq_true hcop)]
          simpa [K₁, K₂, mul_assoc] using hcs
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hcard' : (((Finset.range c).filter (fun h ↦ Nat.Coprime h c)).card : ℝ) ≤ (c : ℝ) :=
            by exact_mod_cast hcard
          calc (((Finset.range c).filter (fun h ↦ Nat.Coprime h c)).card : ℝ) *
                (Real.sqrt (c : ℝ) * (K₁ * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
                  1 / (c : ℝ) * K₂ * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ)))
              ≤ (c : ℝ) * (Real.sqrt (c : ℝ) * (K₁ * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
                  1 / (c : ℝ) * K₂ * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ))) := by gcongr
            _ = (c : ℝ) * Real.sqrt (c : ℝ) * K₁ * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
                  Real.sqrt (c : ℝ) * K₂ * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) := by
                field_simp [hc_pos.ne']
            _ ≤ (N : ℝ) * Real.sqrt (N : ℝ) * K₁ * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
                  Real.sqrt (N : ℝ) * K₂ * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) := by gcongr
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h_inner).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hsq_rpow : Real.sqrt (N : ℝ) ≤ ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
      have hN_le1 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
      have ht1 : (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) ≤
          ((N : ℝ) + 1)⁻¹ := by
        have hpow52 : (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ ((N : ℝ) + 1) ^ (5 / 2 : ℝ) := by
          calc (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ))
              ≤ ((N : ℝ) + 1) * (((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (1 / 2 : ℝ)) := by gcongr
            _ = ((N : ℝ) + 1) ^ (1 : ℝ) * (((N : ℝ) + 1) ^ (1 : ℝ) *
                  ((N : ℝ) + 1) ^ (1 / 2 : ℝ)) := by simp
            _ = ((N : ℝ) + 1) ^ (5 / 2 : ℝ) := by
                rw [← Real.rpow_add hN1_pos, ← Real.rpow_add hN1_pos]; norm_num
        calc (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ)
            ≤ ((N : ℝ) + 1) ^ (5 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) := by gcongr
          _ = ((N : ℝ) + 1) ^ (-1 : ℝ) := by rw [← Real.rpow_add hN1_pos]; norm_num
          _ = ((N : ℝ) + 1)⁻¹ := Real.rpow_neg_one _
      have ht2 : (N : ℝ) * Real.sqrt (N : ℝ) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by
        have hpow32 : (N : ℝ) * Real.sqrt (N : ℝ) ≤ ((N : ℝ) + 1) ^ (3 / 2 : ℝ) := by
          calc (N : ℝ) * Real.sqrt (N : ℝ)
              ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by gcongr
            _ = ((N : ℝ) + 1) ^ (1 : ℝ) * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) := by simp
            _ = ((N : ℝ) + 1) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hN1_pos]; norm_num
        calc (N : ℝ) * Real.sqrt (N : ℝ) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ)
            ≤ ((N : ℝ) + 1) ^ (3 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) := by gcongr
          _ = ((N : ℝ) + 1) ^ (-1 : ℝ) := by rw [← Real.rpow_add hN1_pos]; norm_num
          _ = ((N : ℝ) + 1)⁻¹ := Real.rpow_neg_one _
      have hinv_le : ((N : ℝ) + 1)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos hN_le1
      calc (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) * K₁ * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
              Real.sqrt (N : ℝ) * K₂ * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ))
          = K₁ * ((N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ)) +
              K₂ * ((N : ℝ) * Real.sqrt (N : ℝ) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ)) := by ring
        _ ≤ K₁ * ((N : ℝ) + 1)⁻¹ + K₂ * ((N : ℝ) + 1)⁻¹ := by gcongr
        _ ≤ K₁ * (N : ℝ)⁻¹ + K₂ * (N : ℝ)⁻¹ := by gcongr
        _ = (K₁ + K₂) * (N : ℝ)⁻¹ := by ring
    rw [h_diff_eq]
    exact (norm_add_le _ _).trans (by linarith [h_shift_bd, h_rem_bd])
  have ht_a : Tendsto (fun N : ℕ ↦ ∑ c ∈ Finset.Icc 1 N, rademacherRamanujanTerm m₀ r₀ s c)
      atTop (𝓝 (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht_zero : Tendsto (fun N : ℕ ↦ (K_rem + K₁ + K₂) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (K_rem + K₁ + K₂)
    have hN₁ := (Metric.tendsto_nhds.mp ht_zero) ε hε
    rw [Filter.eventually_atTop] at hN₁ ⊢
    obtain ⟨N₁, hN₁⟩ := hN₁
    refine ⟨max 1 N₁, fun N hN ↦ ?_⟩
    have h1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have h2 : N₁ ≤ N := le_trans (le_max_right _ _) hN
    have hb1 := hN₁ N h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb1
    rw [dist_comm, Complex.dist_eq]
    exact (h_err N h1).trans_lt hb1
  rwa [tendsto_nhds_unique ht_T ht_a] at hT_hasSum

/-- Exact Rademacher–Ramanujan expansion for `a₀(s², s)`. -/
theorem hasSum_rademacher_a0Coeff {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun c₀ : ℕ ↦ rademacherRamanujanTerm 8 0 s (c₀ + 1))
      (a0Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) :=
  hasSum_rademacher_of_mockVec (by decide) (by decide) (by decide) Pcal0Vec a0Coeff
    mdifferentiable_Pcal0Vec Pcal0Vec_transform hasSum_q8_Pcal0Vec
    (fun _ _ h ↦ a0Coeff_eq_zero_of_mod_eight_ne h)
    (fun t ↦ by simpa [q8_pow_eight] using isBoundedAtImInfty_Pcal0Vec_sub t) hs

/-- Exact Rademacher–Ramanujan expansion for `a₂(s², s)`. -/
theorem hasSum_rademacher_a2Coeff {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun c₀ : ℕ ↦ rademacherRamanujanTerm 4 2 s (c₀ + 1))
      (a2Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) :=
  hasSum_rademacher_of_mockVec (by decide) (by decide) (by decide) Pcal2Vec a2Coeff
    mdifferentiable_Pcal2Vec Pcal2Vec_transform hasSum_q8_Pcal2Vec
    (fun _ _ h ↦ a2Coeff_eq_zero_of_mod_eight_ne h) isBoundedAtImInfty_Pcal2Vec_sub hs

end

end Papers.arxiv_2607_19427
