module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified Fixed-Point Interval Arithmetic for Exponentials

This module specializes canonical `ScaledInterval` (`PaperLib.Data.Rat.Interval`) to `10⁻¹²`
resolution (`fpScaleN = 10 ^ 12`) and proves sound enclosures for `Real.exp`, `Real.sinh`, and
`Real.cosh` at rational arguments under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_13074.fpScaleN`, `Papers.arxiv_2609_13074.fpScale`,
  `Papers.arxiv_2609_13074.fpScaleR` — `10¹²` fixed-point scaling denominator and casts.
* `Papers.arxiv_2609_13074.fpRat`, `Papers.arxiv_2609_13074.mem_fpRat` — outward-rounded
  rational `ScaledInterval` constructor built via `ScaledInterval.floorDiv`/`ceilDiv`.
* `Papers.arxiv_2609_13074.fpExp`, `Papers.arxiv_2609_13074.fpSinh`,
  `Papers.arxiv_2609_13074.fpCosh`, `Papers.arxiv_2609_13074.mem_fpExp`,
  `Papers.arxiv_2609_13074.mem_fpSinh`, `Papers.arxiv_2609_13074.mem_fpCosh` — certified
  enclosures for `Real.exp`, `Real.sinh`, and `Real.cosh` at rational inputs.
* `Papers.arxiv_2609_13074.abs_sub_lt_of_mem` — proximity criterion from `ScaledInterval.mem`.

## Source correspondence

* Certified numerical verification engine supporting Section 2 (Figure 1C), Section 3, and
  Section 5 (Figures 4 and 6) of `arXiv:2609.13074`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13074

/-- Fixed-point scaling denominator `10¹²` for `ScaledInterval` certification. -/
def fpScaleN : ℕ := 10 ^ 12

/-- Unfolds `fpScaleN`. -/
theorem fpScaleN_def : fpScaleN = 10 ^ 12 := by rfl

/-- `fpScaleN` is strictly positive. -/
theorem fpScaleN_pos : 0 < fpScaleN := by decide

/-- Signed integer cast `(fpScaleN : ℤ)` (`10¹²`) for integer-scaled interval operations. -/
def fpScale : ℤ := (fpScaleN : ℤ)

/-- Unfolds `fpScale`. -/
theorem fpScale_def : fpScale = 10 ^ 12 := by rfl

/-- Real cast `(fpScaleN : ℝ)` of the fixed-point scaling denominator `10¹²`. -/
noncomputable def fpScaleR : ℝ := (fpScaleN : ℝ)

/-- Unfolds `fpScaleR`. -/
theorem fpScaleR_def : fpScaleR = (10 ^ 12 : ℝ) := by norm_num [fpScaleR, fpScaleN]

/-- Outward-rounded `10¹²`-scaled interval enclosing `p / q` (`0 < q`), built directly from
`ScaledInterval.floorDiv` and `ScaledInterval.ceilDiv`. -/
def fpRat (p : ℤ) (q : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (p * fpScale) q, ScaledInterval.ceilDiv (p * fpScale) q⟩

/-- Soundness of outward-rounded rational interval construction `fpRat p q` for `0 < q`. -/
theorem mem_fpRat (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (fpRat p q).mem fpScaleN ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hSR : (0 : ℝ) < (fpScaleN : ℝ) := Nat.cast_pos.mpr fpScaleN_pos
  have hlo := ScaledInterval.floorDiv_le_div (a := p * fpScale) hq
  have hhi := ScaledInterval.div_le_ceilDiv (a := p * fpScale) hq
  have hsc : ((p * fpScale : ℤ) : ℝ) / (q : ℝ) / (fpScaleN : ℝ) = (p : ℝ) / (q : ℝ) := by
    have hsf : (fpScale : ℝ) = (fpScaleN : ℝ) := by norm_num [fpScale, fpScaleN]
    push_cast
    rw [hsf]
    field_simp
  rw [ScaledInterval.mem_def, fpRat]
  refine ⟨?_, ?_⟩
  · calc ((ScaledInterval.floorDiv (p * fpScale) q : ℤ) : ℝ) / fpScaleN
        ≤ ((p * fpScale : ℤ) : ℝ) / q / fpScaleN := div_le_div_of_nonneg_right hlo hSR.le
      _ = (p : ℝ) / q := hsc
  · calc (p : ℝ) / q
        = ((p * fpScale : ℤ) : ℝ) / q / fpScaleN := hsc.symm
      _ ≤ ((ScaledInterval.ceilDiv (p * fpScale) q : ℤ) : ℝ) / fpScaleN :=
          div_le_div_of_nonneg_right hhi hSR.le

private lemma mem_fpRat_one : (fpRat 1 1).mem fpScaleN (1 : ℝ) := by
  simpa only [Int.cast_one, Nat.cast_one, div_one] using mem_fpRat 1 one_pos

private lemma mem_fpRat_half : (fpRat 1 2).mem fpScaleN (1 / 2 : ℝ) := by
  simpa using mem_fpRat 1 (by decide : 0 < 2)

/-- Certified `10⁻¹²`-scaled enclosure of `Real.exp 1`. -/
def fpE1 : ScaledInterval := ⟨2718281828459, 2718281828460⟩

/-- Certified `10⁻¹²`-scaled enclosure of `Real.exp (-1)`. -/
def fpEM1 : ScaledInterval := ⟨367879441171, 367879441172⟩

private lemma mem_fpE1_exp_one : fpE1.mem fpScaleN (Real.exp 1) := by
  have h20 := abs_sub_le_iff.mp Real.exp_one_near_20
  have hS : (0 : ℝ) < (fpScaleN : ℝ) := Nat.cast_pos.mpr fpScaleN_pos
  rw [ScaledInterval.mem_def, div_le_iff₀ hS, le_div_iff₀ hS]
  dsimp [fpE1]
  refine ⟨?_, ?_⟩
  · have := h20.2; norm_num [fpScaleN] at *; linarith
  · have := h20.1; norm_num [fpScaleN] at *; linarith

private lemma mem_fpEM1_exp_neg_one : fpEM1.mem fpScaleN (Real.exp (-1)) := by
  have he := mem_fpE1_exp_one
  have hS : (0 : ℝ) < (fpScaleN : ℝ) := Nat.cast_pos.mpr fpScaleN_pos
  rw [ScaledInterval.mem_def, div_le_iff₀ hS, le_div_iff₀ hS] at he
  dsimp [fpE1] at he
  rw [ScaledInterval.mem_def, div_le_iff₀ hS, le_div_iff₀ hS]
  dsimp [fpEM1]
  simp only [Int.cast_ofNat] at he ⊢
  have hmul : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod : (Real.exp (-1) * (fpScaleN : ℝ)) * (Real.exp 1 * (fpScaleN : ℝ)) =
      (fpScaleN : ℝ) ^ 2 := by
    calc (Real.exp (-1) * (fpScaleN : ℝ)) * (Real.exp 1 * (fpScaleN : ℝ))
        = (fpScaleN : ℝ) ^ 2 * (Real.exp (-1) * Real.exp 1) := by ring
      _ = (fpScaleN : ℝ) ^ 2 := by rw [hmul, mul_one]
  have hnonneg : 0 ≤ Real.exp (-1) * (fpScaleN : ℝ) := mul_nonneg (Real.exp_nonneg _) hS.le
  refine ⟨?_, ?_⟩
  · have hnum : (367879441171 : ℝ) * (2718281828460 : ℝ) ≤ (fpScaleN : ℝ) ^ 2 := by
      norm_num [fpScaleN]
    nlinarith [he.2]
  · have hnum : (fpScaleN : ℝ) ^ 2 ≤ (367879441172 : ℝ) * (2718281828459 : ℝ) := by
      norm_num [fpScaleN]
    nlinarith [he.1]

/-- Certified `10⁻¹²`-scaled interval enclosing `Real.exp (p / q)` via integer argument reduction
and degree-11 Horner Taylor evaluation with remainder padding. -/
def fpExp (p : ℤ) (q : ℕ) : ScaledInterval :=
  if p = 0 then ScaledInterval.ofInt fpScaleN 1
  else
    let qz : ℤ := (q : ℤ)
    let k : ℤ := (2 * p + qz) / (2 * qz)
    let f : ScaledInterval := fpRat (p - k * qz) q
    let poly : ScaledInterval :=
      (fpRat 1 1).add <|
        f.mul fpScaleN <| (fpRat 1 1).add <|
        f.mul fpScaleN <| (fpRat 1 2).add <|
        f.mul fpScaleN <| (fpRat 1 6).add <|
        f.mul fpScaleN <| (fpRat 1 24).add <|
        f.mul fpScaleN <| (fpRat 1 120).add <|
        f.mul fpScaleN <| (fpRat 1 720).add <|
        f.mul fpScaleN <| (fpRat 1 5040).add <|
        f.mul fpScaleN <| (fpRat 1 40320).add <|
        f.mul fpScaleN <| (fpRat 1 362880).add <|
        f.mul fpScaleN <| (fpRat 1 3628800).add <|
        f.mul fpScaleN (fpRat 1 39916800)
    let polyPad : ScaledInterval := ⟨poly.lo - 1, poly.hi + 1⟩
    let intPart : ScaledInterval :=
      if 0 ≤ k then fpE1.pow fpScaleN k.natAbs else fpEM1.pow fpScaleN k.natAbs
    intPart.mul fpScaleN polyPad

/-- Soundness of `fpExp p q` for `0 < q`: `(fpExp p q).mem fpScaleN (Real.exp (p / q))`. -/
theorem mem_fpExp (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (fpExp p q).mem fpScaleN (Real.exp ((p : ℝ) / (q : ℝ))) := by
  by_cases hp0 : p = 0
  · subst hp0
    simpa [fpExp] using ScaledInterval.mem_ofInt fpScaleN_pos 1
  · rw [fpExp, ite_eq_right hp0]
    set qz : ℤ := (q : ℤ)
    set k : ℤ := (2 * p + qz) / (2 * qz)
    have hdiv_mod : 2 * qz * k + (2 * p + qz) % (2 * qz) = 2 * p + qz :=
      Int.mul_ediv_add_emod (2 * p + qz) (2 * qz)
    have hrem : 2 * (p - k * qz) = (2 * p + qz) % (2 * qz) - qz := by linarith
    have hmod0 : 0 ≤ (2 * p + qz) % (2 * qz) := Int.emod_nonneg _ (by omega)
    have hmod1 : (2 * p + qz) % (2 * qz) < 2 * qz := Int.emod_lt_of_pos _ (by omega)
    let fR : ℝ := ((p - k * qz : ℤ) : ℝ) / (q : ℝ)
    have hf_iv : (fpRat (p - k * qz) q).mem fpScaleN fR := mem_fpRat (p - k * qz) hq
    have hf_abs : |fR| ≤ 1 / 2 := by
      rw [abs_le]
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hlo : -(q : ℝ) ≤ 2 * ((p - k * qz : ℤ) : ℝ) := by
        exact_mod_cast (by omega : -qz ≤ 2 * (p - k * qz))
      have hhi : 2 * ((p - k * qz : ℤ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : 2 * (p - k * qz) ≤ qz)
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hqR]; linarith
      · rw [div_le_iff₀ hqR]; linarith
    have hpoly_val : (∑ m ∈ Finset.range 12, fR ^ m / (Nat.factorial m : ℝ)) =
        1 + fR * (1 + fR * (1 / 2 + fR * (1 / 6 + fR * (1 / 24 + fR * (1 / 120 +
          fR * (1 / 720 + fR * (1 / 5040 + fR * (1 / 40320 + fR * (1 / 362880 +
            fR * (1 / 3628800 + fR * (1 / 39916800))))))))))) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
      ring
    let fIv : ScaledInterval := fpRat (p - k * qz) q
    let poly : ScaledInterval :=
      (fpRat 1 1).add <|
        fIv.mul fpScaleN <| (fpRat 1 1).add <|
        fIv.mul fpScaleN <| (fpRat 1 2).add <|
        fIv.mul fpScaleN <| (fpRat 1 6).add <|
        fIv.mul fpScaleN <| (fpRat 1 24).add <|
        fIv.mul fpScaleN <| (fpRat 1 120).add <|
        fIv.mul fpScaleN <| (fpRat 1 720).add <|
        fIv.mul fpScaleN <| (fpRat 1 5040).add <|
        fIv.mul fpScaleN <| (fpRat 1 40320).add <|
        fIv.mul fpScaleN <| (fpRat 1 362880).add <|
        fIv.mul fpScaleN <| (fpRat 1 3628800).add <|
        fIv.mul fpScaleN (fpRat 1 39916800)
    have hpoly_iv :
        poly.mem fpScaleN (∑ m ∈ Finset.range 12, fR ^ m / (Nat.factorial m : ℝ)) := by
      rw [hpoly_val]
      have hr (d : ℕ) (hd : 0 < d) : (fpRat 1 d).mem fpScaleN (1 / (d : ℝ)) := by
        simpa only [Int.cast_one] using mem_fpRat 1 hd
      refine ScaledInterval.mem_add mem_fpRat_one <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add mem_fpRat_one <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 2 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 6 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 24 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 120 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 720 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 5040 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 40320 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 362880 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv <| ScaledInterval.mem_add
          (by simpa using hr 3628800 (by decide)) <|
        ScaledInterval.mem_mul fpScaleN_pos hf_iv (by simpa using hr 39916800 (by decide))
    have hb := Real.exp_bound (hf_abs.trans (by norm_num)) (n := 12) (by decide)
    have herr : |fR| ^ 12 * ((Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * (12 : ℝ))) ≤
        1 / (fpScaleN : ℝ) := by
      have hpow : |fR| ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ (abs_nonneg fR) hf_abs 12
      have hfac : ((Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * (12 : ℝ))) =
          13 / 5748019200 := by
        norm_num [Nat.factorial]
      rw [hfac]
      have hnum : (1 / 2 : ℝ) ^ 12 * (13 / 5748019200 : ℝ) ≤ 1 / (fpScaleN : ℝ) := by
        norm_num [fpScaleN]
      nlinarith
    have hpolyPad : (ScaledInterval.mk (poly.lo - 1) (poly.hi + 1)).mem fpScaleN (Real.exp fR) := by
      rcases abs_sub_le_iff.mp (hb.trans herr) with ⟨hup, hlo⟩
      have hS : (0 : ℝ) < (fpScaleN : ℝ) := Nat.cast_pos.mpr fpScaleN_pos
      rw [ScaledInterval.mem_def] at hpoly_iv ⊢
      push_cast
      constructor
      · rw [sub_div]
        linarith [hpoly_iv.1, hlo]
      · rw [add_div]
        linarith [hpoly_iv.2, hup]
    have hint : (if 0 ≤ k then fpE1.pow fpScaleN k.natAbs else fpEM1.pow fpScaleN k.natAbs).mem
        fpScaleN (Real.exp (k : ℝ)) := by
      by_cases hk : 0 ≤ k
      · obtain ⟨n, hkn⟩ := Int.eq_ofNat_of_zero_le hk
        rw [hkn]
        simp only [Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, Int.cast_natCast]
        have he : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
        rw [he]
        exact ScaledInterval.mem_pow fpScaleN_pos mem_fpE1_exp_one n
      · push Not at hk
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
        have hkeq : k = -(n : ℤ) := by omega
        rw [hkeq]
        simp only [show ¬ (0 ≤ -(n : ℤ)) by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
          Int.cast_neg, Int.cast_natCast]
        have he : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
          rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
        rw [he]
        exact ScaledInterval.mem_pow fpScaleN_pos mem_fpEM1_exp_neg_one n
    have hsplit : (p : ℝ) / (q : ℝ) = (k : ℝ) + fR := by
      dsimp [fR, qz]
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      field_simp
      push_cast
      ring
    rw [hsplit, Real.exp_add]
    exact ScaledInterval.mem_mul fpScaleN_pos hint hpolyPad

/-- Soundness of `fpExp (-p) q` for `Real.exp (-p / q)`. -/
theorem mem_fpExp_neg (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (fpExp (-p) q).mem fpScaleN (Real.exp (-(p : ℝ) / (q : ℝ))) := by
  simpa only [Int.cast_neg, neg_div] using mem_fpExp (-p) hq

/-- Certified `10⁻¹²`-scaled interval enclosing `Real.sinh (p / q)`. -/
def fpSinh (p : ℤ) (q : ℕ) : ScaledInterval :=
  (fpRat 1 2).mul fpScaleN ((fpExp p q).sub (fpExp (-p) q))

/-- Soundness of `fpSinh p q` for `0 < q`. -/
theorem mem_fpSinh (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (fpSinh p q).mem fpScaleN (Real.sinh ((p : ℝ) / (q : ℝ))) := by
  rw [Real.sinh_eq, show -((p : ℝ) / (q : ℝ)) = ((-p : ℤ) : ℝ) / (q : ℝ) by push_cast; ring,
    div_eq_mul_inv, mul_comm, ← one_div]
  exact ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_half
    (ScaledInterval.mem_sub (mem_fpExp p hq) (mem_fpExp (-p) hq))

/-- Certified `10⁻¹²`-scaled interval enclosing `Real.cosh (p / q)`. -/
def fpCosh (p : ℤ) (q : ℕ) : ScaledInterval :=
  (fpRat 1 2).mul fpScaleN ((fpExp p q).add (fpExp (-p) q))

/-- Soundness of `fpCosh p q` for `0 < q`. -/
theorem mem_fpCosh (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (fpCosh p q).mem fpScaleN (Real.cosh ((p : ℝ) / (q : ℝ))) := by
  rw [Real.cosh_eq, show -((p : ℝ) / (q : ℝ)) = ((-p : ℤ) : ℝ) / (q : ℝ) by push_cast; ring,
    div_eq_mul_inv, mul_comm, ← one_div]
  exact ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_half
    (ScaledInterval.mem_add (mem_fpExp p hq) (mem_fpExp (-p) hq))

/-- If `iv` encloses `x` at scale `fpScaleN` and `(iv.lo, iv.hi)` lies strictly inside
`10¹² * (c ± ε)`, then `|x - c| < ε`. -/
theorem abs_sub_lt_of_mem {iv : ScaledInterval} {x c ε : ℝ} (hx : iv.mem fpScaleN x)
    (hc : fpScaleR * (c - ε) < (iv.lo : ℝ)) (hd : (iv.hi : ℝ) < fpScaleR * (c + ε)) :
    |x - c| < ε := by
  have hS : (0 : ℝ) < (fpScaleN : ℝ) := Nat.cast_pos.mpr fpScaleN_pos
  have hSR : fpScaleR = (fpScaleN : ℝ) := rfl
  rw [hSR] at hc hd
  rw [ScaledInterval.mem_def] at hx
  have hc' : c - ε < (iv.lo : ℝ) / fpScaleN := (lt_div_iff₀ hS).mpr (by linarith)
  have hd' : (iv.hi : ℝ) / fpScaleN < c + ε := (div_lt_iff₀ hS).mpr (by linarith)
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

end Papers.arxiv_2609_13074
