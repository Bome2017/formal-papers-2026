module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import Papers.arxiv_2607_27961.Defs
public import Papers.arxiv_2607_27961.Pairwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete `#EO` Grid Encoding, Gaussian Rationals, and Executable Pairing Finder

This module defines the discrete Gaussian-rational (`ℚ[i]`) encoding `EncodedEOGrid` of finite
`#EO` signature grids, proves polynomial-time exact Gaussian-rational list products (`grProd`),
and implements the executable Lemma 2.13 perfect-pairing finder (`findPairingList`) and grid
restriction (`restrictGridByPairings`).

## Main definitions

- `Papers.arxiv_2607_27961.GaussRat`, `grToComplex`, `grAdd`, `grMul`, `grDiv`, `grProd`:
  exact Gaussian-rational arithmetic over `ℚ × ℚ`.
- `Papers.arxiv_2607_27961.EncodedEOGrid`, `encEncodedEOGrid`, `EncodedEOGrid.Represents`:
  concrete discrete encoding of a finite `#EO` signature grid `Ω`.
- `Papers.arxiv_2607_27961.findPairingList`, `inPairingBool`, `restrictGridByPairings`:
  executable polynomial-time Lemma 2.13 perfect-pairing finder and grid restriction.

## Main results

- `Papers.arxiv_2607_27961.list_getD_eq_getElem`: in-bounds `List.getD` equals `List.getElem`.
- `Papers.arxiv_2607_27961.computableInPolyTime_grProd`: exact Gaussian-rational list products
  run in polynomial time.
- `Papers.arxiv_2607_27961.findPairingList_spec`: exact agreement between `findPairingList`
  and `Pairwise.findPerfectPairing` on nonempty affine subsets of `HW^=`.
- `Papers.arxiv_2607_27961.computableInPolyTime_findPairingList`,
  `Papers.arxiv_2607_27961.computableInPolyTime_restrictGridByPairings`.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset Cslib Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Gaussian rationals `ℚ[i]` and polynomial-time products -/

/-- Gaussian rational `(re, im)` representing `re + im * I ∈ ℚ[i]`. -/
abbrev GaussRat := ℚ × ℚ

/-- Multi-tape TM encoding of `GaussRat`. -/
abbrev encGaussRat : GaussRat ↪ List Bool := encPair encRat encRat

/-- Embed `GaussRat` into `ℂ`. -/
@[expose] noncomputable def grToComplex (q : GaussRat) : ℂ :=
  (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

lemma grToComplex_re (q : GaussRat) : (grToComplex q).re = (q.1 : ℝ) := by
  simp [grToComplex]

lemma grToComplex_im (q : GaussRat) : (grToComplex q).im = (q.2 : ℝ) := by
  simp [grToComplex]

/-- Addition in `GaussRat`. -/
@[expose] def grAdd (a b : GaussRat) : GaussRat := (a.1 + b.1, a.2 + b.2)

/-- Multiplication in `GaussRat`. -/
@[expose] def grMul (a b : GaussRat) : GaussRat :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Division in `GaussRat` (`(0, 0)` when `b = (0, 0)`). -/
@[expose] def grDiv (a b : GaussRat) : GaussRat :=
  let d := b.1 * b.1 + b.2 * b.2
  ((a.1 * b.1 + a.2 * b.2) / d, (a.2 * b.1 - a.1 * b.2) / d)

/-- Cast a Gaussian integer `ℤ × ℤ` into `GaussRat`. -/
@[expose] def grOfInt (z : ℤ × ℤ) : GaussRat := ((z.1 : ℚ), (z.2 : ℚ))

/-- Exact product of a list of Gaussian rationals. -/
def grProd (l : List GaussRat) : GaussRat := l.foldl grMul (1, 0)

lemma grToComplex_zero : grToComplex (0, 0) = 0 := by simp [grToComplex]

lemma grToComplex_one : grToComplex (1, 0) = 1 := by simp [grToComplex]

lemma grToComplex_eq_zero_iff (a : GaussRat) : grToComplex a = 0 ↔ a = (0, 0) := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [grToComplex, Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    ext
    · exact_mod_cast hre
    · exact_mod_cast him
  · rintro rfl; exact grToComplex_zero

lemma grToComplex_grAdd (a b : GaussRat) :
    grToComplex (grAdd a b) = grToComplex a + grToComplex b := by
  simp only [grToComplex, grAdd, Rat.cast_add]; ring

lemma grToComplex_grMul (a b : GaussRat) :
    grToComplex (grMul a b) = grToComplex a * grToComplex b := by
  simp only [grToComplex, grMul, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  ring_nf; simp only [Complex.I_sq]; ring

lemma grToComplex_grDiv (a b : GaussRat) (hb : b ≠ (0, 0)) :
    grToComplex (grDiv a b) = grToComplex a / grToComplex b := by
  have hd : b.1 * b.1 + b.2 * b.2 ≠ 0 := by
    intro h0
    have h1 : 0 ≤ b.1 * b.1 := mul_self_nonneg b.1
    have h2 : 0 ≤ b.2 * b.2 := mul_self_nonneg b.2
    have hb1 : b.1 = 0 := mul_self_eq_zero.mp (by linarith)
    have hb2 : b.2 = 0 := mul_self_eq_zero.mp (by linarith)
    exact hb (Prod.ext hb1 hb2)
  have hbc : grToComplex b ≠ 0 := fun h ↦ hb ((grToComplex_eq_zero_iff b).mp h)
  rw [eq_div_iff hbc]
  have hdC : (b.1 : ℂ) * (b.1 : ℂ) + (b.2 : ℂ) * (b.2 : ℂ) ≠ 0 := by exact_mod_cast hd
  set D : ℂ := (b.1 : ℂ) * (b.1 : ℂ) + (b.2 : ℂ) * (b.2 : ℂ)
  have hnum :
      (((a.1 : ℂ) * (b.1 : ℂ) + (a.2 : ℂ) * (b.2 : ℂ)) +
        ((a.2 : ℂ) * (b.1 : ℂ) - (a.1 : ℂ) * (b.2 : ℂ)) * Complex.I) *
        ((b.1 : ℂ) + (b.2 : ℂ) * Complex.I) =
      ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) * D := by
    dsimp only [D]; ring_nf; simp only [Complex.I_sq]; ring
  calc grToComplex (grDiv a b) * grToComplex b
      = ((((a.1 : ℂ) * (b.1 : ℂ) + (a.2 : ℂ) * (b.2 : ℂ)) +
          ((a.2 : ℂ) * (b.1 : ℂ) - (a.1 : ℂ) * (b.2 : ℂ)) * Complex.I) *
          ((b.1 : ℂ) + (b.2 : ℂ) * Complex.I)) / D := by
        dsimp only [grToComplex, grDiv, D]; push_cast; ring
    _ = (((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) * D) / D := by rw [hnum]
    _ = grToComplex a := mul_div_cancel_right₀ _ hdC

lemma grToComplex_grOfInt (z : ℤ × ℤ) :
    grToComplex (grOfInt z) = (z.1 : ℂ) + (z.2 : ℂ) * Complex.I := by
  simp [grToComplex, grOfInt]

lemma grToComplex_foldl_grMul (acc : GaussRat) (l : List GaussRat) :
    grToComplex (l.foldl grMul acc) = grToComplex acc * (l.map grToComplex).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, grToComplex_grMul, mul_assoc]

lemma grToComplex_grProd (l : List GaussRat) :
    grToComplex (grProd l) = (l.map grToComplex).prod := by
  simp [grProd, grToComplex_foldl_grMul, grToComplex_one]

theorem computableInPolyTime_grAdd :
    ComputableInPolyTime (fun p : GaussRat × GaussRat ↦ grAdd p.1 p.2)
      (encPair encGaussRat encGaussRat) encGaussRat := by
  unfold grAdd
  exact (rat_add' (fst _ _).fst' (snd _ _).fst').prod (rat_add' (fst _ _).snd' (snd _ _).snd')

theorem computableInPolyTime_grMul :
    ComputableInPolyTime (fun p : GaussRat × GaussRat ↦ grMul p.1 p.2)
      (encPair encGaussRat encGaussRat) encGaussRat := by
  unfold grMul
  have a1 := (fst encGaussRat encGaussRat).fst'
  have a2 := (fst encGaussRat encGaussRat).snd'
  have b1 := (snd encGaussRat encGaussRat).fst'
  have b2 := (snd encGaussRat encGaussRat).snd'
  exact (rat_sub' (rat_mul' a1 b1) (rat_mul' a2 b2)).prod
    (rat_add' (rat_mul' a1 b2) (rat_mul' a2 b1))

theorem computableInPolyTime_grDiv :
    ComputableInPolyTime (fun p : GaussRat × GaussRat ↦ grDiv p.1 p.2)
      (encPair encGaussRat encGaussRat) encGaussRat := by
  unfold grDiv
  have a1 := (fst encGaussRat encGaussRat).fst'
  have a2 := (fst encGaussRat encGaussRat).snd'
  have b1 := (snd encGaussRat encGaussRat).fst'
  have b2 := (snd encGaussRat encGaussRat).snd'
  have hd := rat_add' (rat_mul' b1 b1) (rat_mul' b2 b2)
  exact (rat_div' (rat_add' (rat_mul' a1 b1) (rat_mul' a2 b2)) hd).prod
    (rat_div' (rat_sub' (rat_mul' a2 b1) (rat_mul' a1 b2)) hd)

theorem computableInPolyTime_grOfInt :
    ComputableInPolyTime grOfInt (encPair encIntBin encIntBin) encGaussRat := by
  unfold grOfInt
  exact (rat_intCast.comp (fst _ _)).prod (rat_intCast.comp (snd _ _))

private lemma rat_common_den_bound {q : ℚ} {N : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hq : q = (N : ℚ) / (d : ℚ)) :
    q.den ∣ d ∧ q.num.natAbs * (d / q.den) = N.natAbs := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (d : ℚ) := by
    rw [← hq]; exact Rat.num_div_den q
  have h2 : q.num * (d : ℤ) = N * (q.den : ℤ) := by
    have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hcross : (q.num : ℚ) * (d : ℚ) = (N : ℚ) * (q.den : ℚ) := by
      rwa [div_eq_div_iff hq0 hd0] at h1
    exact_mod_cast hcross
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hdvd : q.den ∣ d := by
    have hmul : (q.den : ℤ) ∣ q.num * (d : ℤ) := ⟨N, by linarith⟩
    have hnat : q.den ∣ q.num.natAbs * d := by
      have := Int.natAbs_dvd_natAbs.mpr hmul
      simpa [Int.natAbs_mul] using this
    exact hcop.dvd_of_dvd_mul_left hnat
  refine ⟨hdvd, ?_⟩
  have hnat_eq : q.num.natAbs * d = N.natAbs * q.den := by
    have := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul] using this
  have hmul : q.num.natAbs * (d / q.den) * q.den = N.natAbs * q.den := by
    rw [mul_assoc, Nat.div_mul_cancel hdvd, hnat_eq]
  exact Nat.eq_of_mul_eq_mul_right q.den_pos hmul

private lemma length_encRat_le_of_bounds {q : ℚ} {B : ℕ}
    (hnum : q.num.natAbs ≤ 2 ^ B) (hden : q.den ≤ 2 ^ B) :
    (encRat q).length ≤ 3 * B + 6 := by
  rw [length_encRat]
  have h1 : q.num.natAbs.size ≤ B + 1 :=
    Nat.size_le.mpr (hnum.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have h2 : q.den.size ≤ B + 1 :=
    Nat.size_le.mpr (hden.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private lemma rat_bounds_of_encRat (q : ℚ) :
    q.num.natAbs < 2 ^ (encRat q).length ∧ q.den < 2 ^ (encRat q).length := by
  have hlen := length_encRat q
  have h1 : q.num.natAbs < 2 ^ q.num.natAbs.size := Nat.lt_size_self _
  have h2 : q.den < 2 ^ q.den.size := Nat.lt_size_self _
  exact ⟨h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
    h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

private lemma length_enc_le_encList_mem {α : Type*} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  rw [length_encList]
  have hmem : 2 * (enc x).length + 1 ∈ l.map fun a ↦ 2 * (enc a).length + 1 :=
    List.mem_map.mpr ⟨x, hx, rfl⟩
  have hle := List.le_sum_of_mem hmem
  omega

private def grProdInv (l consumed : List GaussRat) (acc : GaussRat) : Prop :=
  let L := (encList encGaussRat l).length
  let k := consumed.length
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ (2 ^ (2 * L)) ^ k ∧
    acc.1.den ∣ d ∧ acc.2.den ∣ d ∧
    acc.1.num.natAbs * (d / acc.1.den) ≤ (2 ^ (2 * L + 1)) ^ k ∧
    acc.2.num.natAbs * (d / acc.2.den) ≤ (2 ^ (2 * L + 1)) ^ k

private lemma grProdInv_step {l consumed : List GaussRat} {acc b : GaussRat}
    (hpref : consumed ++ [b] <+: l) (hinv : grProdInv l consumed acc) :
    grProdInv l (consumed ++ [b]) (grMul acc b) := by
  set L := (encList encGaussRat l).length
  set k := consumed.length
  obtain ⟨d, hd1, hd_le, hda1, hda2, ha1_le, ha2_le⟩ := hinv
  have hb_mem : b ∈ l := hpref.subset (by simp)
  have hb_len : (encGaussRat b).length ≤ L := length_enc_le_encList_mem encGaussRat hb_mem
  have hb1_len : (encRat b.1).length ≤ L := by
    simp only [encGaussRat, length_encPair] at hb_len; omega
  have hb2_len : (encRat b.2).length ≤ L := by
    simp only [encGaussRat, length_encPair] at hb_len; omega
  have hb1n : b.1.num.natAbs ≤ 2 ^ L :=
    (rat_bounds_of_encRat b.1).1.le.trans (Nat.pow_le_pow_right (by norm_num) hb1_len)
  have hb1d : b.1.den ≤ 2 ^ L :=
    (rat_bounds_of_encRat b.1).2.le.trans (Nat.pow_le_pow_right (by norm_num) hb1_len)
  have hb2n : b.2.num.natAbs ≤ 2 ^ L :=
    (rat_bounds_of_encRat b.2).1.le.trans (Nat.pow_le_pow_right (by norm_num) hb2_len)
  have hb2d : b.2.den ≤ 2 ^ L :=
    (rat_bounds_of_encRat b.2).2.le.trans (Nat.pow_le_pow_right (by norm_num) hb2_len)
  set e := b.1.den * b.2.den
  have he1 : 1 ≤ e := Nat.mul_pos b.1.den_pos b.2.den_pos
  have he_le : e ≤ 2 ^ (2 * L) := by
    calc b.1.den * b.2.den ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hb1d hb2d
      _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  set A1 : ℤ := acc.1.num * ((d / acc.1.den : ℕ) : ℤ)
  set A2 : ℤ := acc.2.num * ((d / acc.2.den : ℕ) : ℤ)
  set B1 : ℤ := b.1.num * (b.2.den : ℤ)
  set B2 : ℤ := b.2.num * (b.1.den : ℤ)
  have hA1_nat : A1.natAbs ≤ (2 ^ (2 * L + 1)) ^ k := by
    simpa only [A1, Int.natAbs_mul, Int.natAbs_natCast] using ha1_le
  have hA2_nat : A2.natAbs ≤ (2 ^ (2 * L + 1)) ^ k := by
    simpa only [A2, Int.natAbs_mul, Int.natAbs_natCast] using ha2_le
  have hB1_nat : B1.natAbs ≤ 2 ^ (2 * L) := by
    simp only [B1, Int.natAbs_mul, Int.natAbs_natCast]
    calc b.1.num.natAbs * b.2.den ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hb1n hb2d
      _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have hB2_nat : B2.natAbs ≤ 2 ^ (2 * L) := by
    simp only [B2, Int.natAbs_mul, Int.natAbs_natCast]
    calc b.2.num.natAbs * b.1.den ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hb2n hb1d
      _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have ha1_eq : acc.1 = (A1 : ℚ) / (d : ℚ) := by
    have hmul : (acc.1.den : ℚ) * ((d / acc.1.den : ℕ) : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hda1
    rw [← Rat.num_div_den acc.1]
    have hq0 : (acc.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr acc.1.den_nz
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [A1, Int.cast_mul, Int.cast_natCast]
    rw [div_eq_div_iff hq0 hd0, ← hmul]; ring
  have ha2_eq : acc.2 = (A2 : ℚ) / (d : ℚ) := by
    have hmul : (acc.2.den : ℚ) * ((d / acc.2.den : ℕ) : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hda2
    rw [← Rat.num_div_den acc.2]
    have hq0 : (acc.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr acc.2.den_nz
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [A2, Int.cast_mul, Int.cast_natCast]
    rw [div_eq_div_iff hq0 hd0, ← hmul]; ring
  have hb1_eq : b.1 = (B1 : ℚ) / (e : ℚ) := by
    rw [← Rat.num_div_den b.1]
    have h1 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
    have h2 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_div_iff h1 h2]
    simp only [B1, e, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; ring
  have hb2_eq : b.2 = (B2 : ℚ) / (e : ℚ) := by
    rw [← Rat.num_div_den b.2]
    have h1 : (b.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.2.den_nz
    have h2 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_div_iff h1 h2]
    simp only [B2, e, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; ring
  have hm1 : (grMul acc b).1 = ((A1 * B1 - A2 * B2 : ℤ) : ℚ) / ((d * e : ℕ) : ℚ) := by
    dsimp only [grMul]; rw [ha1_eq, ha2_eq, hb1_eq, hb2_eq]
    push_cast; field_simp
  have hm2 : (grMul acc b).2 = ((A1 * B2 + A2 * B1 : ℤ) : ℚ) / ((d * e : ℕ) : ℚ) := by
    dsimp only [grMul]; rw [ha1_eq, ha2_eq, hb1_eq, hb2_eq]
    push_cast; field_simp
  have hde1 : 1 ≤ d * e := Nat.mul_pos hd1 he1
  obtain ⟨hd1', hn1'⟩ := rat_common_den_bound hde1 hm1
  obtain ⟨hd2', hn2'⟩ := rat_common_den_bound hde1 hm2
  have hbound_prod : ∀ X Y : ℤ,
      X.natAbs ≤ (2 ^ (2 * L + 1)) ^ k * 2 ^ (2 * L) →
      Y.natAbs ≤ (2 ^ (2 * L + 1)) ^ k * 2 ^ (2 * L) →
      (X - Y).natAbs ≤ (2 ^ (2 * L + 1)) ^ (k + 1) ∧
      (X + Y).natAbs ≤ (2 ^ (2 * L + 1)) ^ (k + 1) := fun X Y hX hY ↦ by
    have h2 : 2 * ((2 ^ (2 * L + 1)) ^ k * 2 ^ (2 * L)) = (2 ^ (2 * L + 1)) ^ (k + 1) := by
      rw [pow_succ, pow_succ]; ring
    have hsub : (X - Y).natAbs ≤ X.natAbs + Y.natAbs := by
      have := Int.natAbs_add_le X (-Y); simpa [sub_eq_add_neg] using this
    have hadd : (X + Y).natAbs ≤ X.natAbs + Y.natAbs := Int.natAbs_add_le X Y
    exact ⟨by omega, by omega⟩
  have hAB11 : (A1 * B1).natAbs ≤ (2 ^ (2 * L + 1)) ^ k * 2 ^ (2 * L) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hA1_nat hB1_nat
  have hAB22 : (A2 * B2).natAbs ≤ (2 ^ (2 * L + 1)) ^ k * 2 ^ (2 * L) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hA2_nat hB2_nat
  have hAB12 : (A1 * B2).natAbs ≤ (2 ^ (2 * L + 1)) ^ k * 2 ^ (2 * L) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hA1_nat hB2_nat
  have hAB21 : (A2 * B1).natAbs ≤ (2 ^ (2 * L + 1)) ^ k * 2 ^ (2 * L) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hA2_nat hB1_nat
  refine ⟨d * e, hde1, ?_, hd1', hd2', ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, pow_succ]
    exact Nat.mul_le_mul hd_le he_le
  · rw [hn1']; simp only [List.length_append, List.length_singleton]
    exact (hbound_prod _ _ hAB11 hAB22).1
  · rw [hn2']; simp only [List.length_append, List.length_singleton]
    exact (hbound_prod _ _ hAB12 hAB21).2

private lemma grProdInv_size_bound {l consumed : List GaussRat} {acc : GaussRat}
    (hpref : consumed <+: l) (hinv : grProdInv l consumed acc) :
    (encGaussRat acc).length ≤
      19 + 18 * (encList encGaussRat l).length * (encList encGaussRat l).length +
        9 * (encList encGaussRat l).length := by
  set L := (encList encGaussRat l).length
  set k := consumed.length
  have hkL : k ≤ L := hpref.length_le.trans (length_le_length_encList encGaussRat l)
  obtain ⟨d, hd1, hd_le, hda1, hda2, ha1_le, ha2_le⟩ := hinv
  have hden1 : acc.1.den ≤ 2 ^ ((2 * L + 1) * L) := by
    calc acc.1.den ≤ d := Nat.le_of_dvd (by omega) hda1
      _ ≤ (2 ^ (2 * L)) ^ k := hd_le
      _ = 2 ^ (2 * L * k) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ ((2 * L + 1) * L) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hden2 : acc.2.den ≤ 2 ^ ((2 * L + 1) * L) := by
    calc acc.2.den ≤ d := Nat.le_of_dvd (by omega) hda2
      _ ≤ (2 ^ (2 * L)) ^ k := hd_le
      _ = 2 ^ (2 * L * k) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ ((2 * L + 1) * L) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hpos1 : 1 ≤ d / acc.1.den := Nat.div_pos (Nat.le_of_dvd (by omega) hda1) acc.1.den_pos
  have hpos2 : 1 ≤ d / acc.2.den := Nat.div_pos (Nat.le_of_dvd (by omega) hda2) acc.2.den_pos
  have hnum1 : acc.1.num.natAbs ≤ 2 ^ ((2 * L + 1) * L) := by
    calc acc.1.num.natAbs ≤ acc.1.num.natAbs * (d / acc.1.den) := Nat.le_mul_of_pos_right _ hpos1
      _ ≤ (2 ^ (2 * L + 1)) ^ k := ha1_le
      _ = 2 ^ ((2 * L + 1) * k) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ ((2 * L + 1) * L) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hkL)
  have hnum2 : acc.2.num.natAbs ≤ 2 ^ ((2 * L + 1) * L) := by
    calc acc.2.num.natAbs ≤ acc.2.num.natAbs * (d / acc.2.den) := Nat.le_mul_of_pos_right _ hpos2
      _ ≤ (2 ^ (2 * L + 1)) ^ k := ha2_le
      _ = 2 ^ ((2 * L + 1) * k) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ ((2 * L + 1) * L) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hkL)
  have hr1 := length_encRat_le_of_bounds hnum1 hden1
  have hr2 := length_encRat_le_of_bounds hnum2 hden2
  have hlen_acc : (encGaussRat acc).length =
      2 * (encRat acc.1).length + 1 + (encRat acc.2).length := by
    simp only [encGaussRat, length_encPair]
  have hrhs : 19 + 18 * L * L + 9 * L = 2 * (3 * ((2 * L + 1) * L) + 6) + 1 +
      (3 * ((2 * L + 1) * L) + 6) := by ring
  rw [hlen_acc, hrhs]
  linarith only [hr1, hr2]

/-- Polynomial-time computability of exact Gaussian-rational list products (`grProd`). -/
theorem computableInPolyTime_grProd :
    ComputableInPolyTime grProd (encList encGaussRat) encGaussRat := by
  have hlen : ComputableInPolyTime (fun l : List GaussRat ↦ (encList encGaussRat l).length)
      (encList encGaussRat) encUnary := encoding_length (encList encGaussRat)
  have hsize : ComputableInPolyTime (fun l : List GaussRat ↦
      let L := (encList encGaussRat l).length
      19 + 18 * L * L + 9 * L) (encList encGaussRat) encUnary :=
    unary_add' (unary_add' (const 19) (unary_mul' (unary_mul' (const 18) hlen) hlen))
      (unary_mul' (const 9) hlen)
  have hfold := (foldl_spec
    (encA := encGaussRat) (encL := encList encGaussRat) (encB := encGaussRat)
    (list := fun l : List GaussRat ↦ l)
    (init := fun _ : List GaussRat ↦ ((1, 0) : GaussRat))
    (step := grMul)
    id' (const (encOut := encGaussRat) (1, 0)) computableInPolyTime_grMul
    grProdInv
    (fun _ ↦ ⟨1, le_rfl, by simp, one_dvd _, one_dvd _, by simp, by simp⟩)
    (fun _ _ _ _ hpref hinv ↦ grProdInv_step hpref hinv)
    hsize.polyBounded
    (fun _ _ _ hpref hinv ↦ grProdInv_size_bound hpref hinv)).1
  exact hfold.of_enc_eq fun l ↦ congrArg encGaussRat (by unfold grProd; rfl)

/-! ### Part 2: Discrete `EncodedEOGrid` representation of `SignatureGrid` -/

/-- Explicit nonzero truth table of a Gaussian-rational signature. -/
abbrev EncodedSupport := List (List Bool × GaussRat)

/-- Discrete encoding of an `#EO` signature grid `Ω`:
`((n, halfArities), (edgePorts, supports))` where `edgePorts[e] = ((v₀, p₀), (v₁, p₁))` encodes
the two half-edge ports of edge `e`, and `supports[v]` lists the nonzero `(α, f_v(α))` pairs. -/
abbrev EncodedEOGrid :=
  (ℕ × List ℕ) × (List ((ℕ × ℕ) × (ℕ × ℕ)) × List EncodedSupport)

/-- Encoding of an `EncodedSupport` list. -/
abbrev encEncodedSupport : EncodedSupport ↪ List Bool :=
  encList (encPair encBits encGaussRat)

/-- Encoding of an edge incidence pair `((v₀, p₀), (v₁, p₁))`. -/
abbrev encEdgePort : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

/-- Standard binary/unary multi-tape TM encoding of `EncodedEOGrid`. -/
abbrev encEncodedEOGrid : EncodedEOGrid ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair (encList encEdgePort) (encList encEncodedSupport))

/-- Convert a `ZMod 2` bit vector `Fin r → ZMod 2` to a `List Bool` of length `r`. -/
@[expose] def bitsOfFin {r : ℕ} (α : Fin r → ZMod 2) : List Bool :=
  List.ofFn fun i ↦ decide (α i = 1)

/-- Convert a `List Bool` to `Fin r → ZMod 2` (padding missing coordinates with `0`). -/
@[expose] def finOfBits (r : ℕ) (bs : List Bool) : Fin r → ZMod 2 :=
  fun i ↦ if bs.getD i.1 false then 1 else 0

/-- In-bounds `List.getD` equals `List.getElem`. -/
theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {n : ℕ} (h : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

lemma bitsOfFin_length {r : ℕ} (α : Fin r → ZMod 2) : (bitsOfFin α).length = r := by
  simp [bitsOfFin]

lemma bitsOfFin_getElem {r : ℕ} (α : Fin r → ZMod 2) {i : ℕ} (hi : i < (bitsOfFin α).length) :
    (bitsOfFin α)[i] = decide (α ⟨i, by rw [bitsOfFin_length] at hi; exact hi⟩ = 1) := by
  simp [bitsOfFin]

lemma bitsOfFin_four (α : Fin 4 → ZMod 2) :
    bitsOfFin α = [decide (α 0 = 1), decide (α 1 = 1), decide (α 2 = 1), decide (α 3 = 1)] := by
  simp [bitsOfFin]

lemma finOfBits_apply {r : ℕ} (bs : List Bool) (i : Fin r) :
    finOfBits r bs i = if bs.getD i.1 false then 1 else 0 := rfl

lemma bitsOfFin_getD {r : ℕ} (α : Fin r → ZMod 2) (i : Fin r) :
    (bitsOfFin α).getD i.1 false = decide (α i = 1) := by
  rw [list_getD_eq_getElem _ _ (by simp [bitsOfFin, i.2])]
  simp [bitsOfFin]

lemma finOfBits_bitsOfFin {r : ℕ} (α : Fin r → ZMod 2) :
    finOfBits r (bitsOfFin α) = α := by
  funext i
  simp only [finOfBits, bitsOfFin_getD]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]

lemma bitsOfFin_finOfBits {r : ℕ} {bs : List Bool} (hbs : bs.length = r) :
    bitsOfFin (finOfBits r bs) = bs := by
  apply List.ext_getElem (by simp [bitsOfFin, hbs])
  intro i h1 h2
  simp only [bitsOfFin, List.getElem_ofFn, finOfBits, list_getD_eq_getElem _ _ h2]
  cases bs[i] <;> decide

lemma bitsOfFin_injective {r : ℕ} : Function.Injective (@bitsOfFin r) := fun α β h ↦ by
  have := congrArg (finOfBits r) h
  rwa [finOfBits_bitsOfFin, finOfBits_bitsOfFin] at this

/-- Predicate stating that `G : EncodedEOGrid` is an exact discrete representation of the
`SignatureGrid (Fin n) (Fin m)` `Ω`. -/
structure EncodedEOGrid.Represents (G : EncodedEOGrid) {n m : ℕ}
    (Ω : SignatureGrid (Fin n) (Fin m)) : Prop where
  /-- Number of vertices matches `n`. -/
  numVertices : G.1.1 = n
  /-- Half-arity list has length `n`. -/
  halfArities_length : G.1.2.length = n
  /-- Edge-port incidence list has length `m`. -/
  edgePorts_length : G.2.1.length = m
  /-- Support list has length `n`. -/
  supports_length : G.2.2.length = n
  /-- Half-arity of every vertex matches `Ω.halfArity`. -/
  halfArity_eq : ∀ v : Fin n, G.1.2.getD v.1 0 = Ω.halfArity v
  /-- Edge incidences match `Ω.halfEdgeEquiv`. -/
  edgePort_eq : ∀ e : Fin m,
    G.2.1.getD e.1 ((0, 0), (0, 0)) =
      (((Ω.halfEdgeEquiv (e, 0)).1.1, (Ω.halfEdgeEquiv (e, 0)).2.1),
       ((Ω.halfEdgeEquiv (e, 1)).1.1, (Ω.halfEdgeEquiv (e, 1)).2.1))
  /-- Support strings at each vertex are duplicate-free. -/
  support_nodup : ∀ v : Fin n, ((G.2.2.getD v.1 []).map Prod.fst).Nodup
  /-- Every entry in `supports[v]` has length `2 * d_v` and nonzero Gaussian-rational value. -/
  support_wf : ∀ v : Fin n, ∀ p ∈ G.2.2.getD v.1 [],
    p.1.length = 2 * Ω.halfArity v ∧ p.2 ≠ (0, 0)
  /-- `supports[v]` matches `Function.support (Ω.sig v)` and agrees with `Ω.sig v` on it. -/
  support_spec : ∀ v : Fin n, ∀ α : Fin (2 * Ω.halfArity v) → ZMod 2,
    (α ∈ Function.support (Ω.sig v) ↔ ∃ w, (bitsOfFin α, w) ∈ G.2.2.getD v.1 []) ∧
    (∀ w, (bitsOfFin α, w) ∈ G.2.2.getD v.1 [] → Ω.sig v α = grToComplex w)

/-! ### Part 4: Executable Lemma 2.13 pairing finder and grid restriction -/

/-- Executable Lemma 2.13 pairing mate of column `i < 2 * d` for a bitstring list `S`. -/
@[expose] def findPairingMateList (d : ℕ) (S : List (List Bool)) (i : ℕ) : ℕ :=
  let same := (List.range (2 * d)).filter fun j ↦ S.all fun α ↦ α.getD j false == α.getD i false
  let opp := (List.range (2 * d)).filter fun j ↦ S.all fun α ↦ α.getD j false != α.getD i false
  let rank := (same.filter fun j ↦ decide (j < i)).length
  opp.getD rank 0

/-- Executable Lemma 2.13 perfect pairing represented as a length-`2d` mate list. -/
@[expose] def findPairingList (d : ℕ) (S : List (List Bool)) : List ℕ :=
  (List.range (2 * d)).map (findPairingMateList d S)

/-- Boolean test checking whether bitstring `α` belongs to `{0, 1}^M` for mate list `mate`. -/
@[expose] def inPairingBool (mate : List ℕ) (α : List Bool) : Bool :=
  (List.range mate.length).all fun i ↦ α.getD (mate.getD i 0) false != α.getD i false

/-- Restrict every vertex support of `G` to `{0, 1}^{M_v}` given per-vertex mate lists. -/
@[expose] def restrictGridByPairings (G : EncodedEOGrid) (pairings : List (List ℕ)) :
    EncodedEOGrid :=
  (G.1, (G.2.1, (List.range G.1.1).map fun v ↦
    (G.2.2.getD v []).filter fun p ↦ inPairingBool (pairings.getD v []) p.1))

lemma restrictGridByPairings_supports_length (G : EncodedEOGrid) (pairings : List (List ℕ)) :
    (restrictGridByPairings G pairings).2.2.length = G.1.1 := by
  simp [restrictGridByPairings]

lemma restrictGridByPairings_supports_getD (G : EncodedEOGrid) (pairings : List (List ℕ))
    {v : ℕ} (hv : v < G.1.1) :
    (restrictGridByPairings G pairings).2.2.getD v [] =
      (G.2.2.getD v []).filter fun p ↦ inPairingBool (pairings.getD v []) p.1 := by
  rw [list_getD_eq_getElem _ _ (by rw [restrictGridByPairings_supports_length]; exact hv)]
  simp [restrictGridByPairings]

private lemma filter_finRange_idxOf_eq_length_filter_lt {n : ℕ} (p : Fin n → Bool)
    {i : Fin n} (hi : i ∈ (List.finRange n).filter p) :
    ((List.finRange n).filter p).idxOf i =
      (((List.finRange n).filter p).filter fun j ↦ decide (j < i)).length := by
  have hgen : ∀ (l : List (Fin n)), l.Pairwise (· < ·) → i ∈ l →
      l.idxOf i = (l.filter fun j ↦ decide (j < i)).length := by
    intro l hpw hmem
    induction l with
    | nil => cases hmem
    | cons a l ih =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hfilt : (l.filter fun j ↦ decide (j < i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj
          have hlt := hpw.1 j hj
          simp [not_lt.mpr hlt.le]
        simp [List.idxOf_cons_self, hfilt]
      · have hlt : a < i := hpw.1 i hmem'
        have hne : a ≠ i := ne_of_lt hlt
        simp only [List.idxOf_cons_ne _ hne, List.filter_cons, decide_eq_true hlt, ↓reduceIte,
          List.length_cons, ih hpw.2 hmem']
  exact hgen _ ((List.pairwise_lt_finRange n).filter p) hi

/-- Exact agreement between `findPairingList` and `Pairwise.findPerfectPairing` on any list `S`
encoding a nonempty affine subset `T ⊆ hwEq d`. -/
theorem findPairingList_spec {d : ℕ} {T : Set (Fin (2 * d) → ZMod 2)}
    (hT_ne : T.Nonempty) (hT_aff : IsAffineSet T) (hT_hw : T ⊆ hwEq d)
    {S : List (List Bool)}
    (hS : ∀ α : Fin (2 * d) → ZMod 2, α ∈ T ↔ bitsOfFin α ∈ S)
    (hSwf : ∀ bs ∈ S, bs.length = 2 * d) :
    ∃ M : PerfectPairing d,
      T ⊆ pairingSet M ∧
      (findPairingList d S).length = 2 * d ∧
      (∀ i : Fin (2 * d), (findPairingList d S).getD i.1 0 = (M.mate i).1) ∧
      (∀ α : Fin (2 * d) → ZMod 2,
        inPairingBool (findPairingList d S) (bitsOfFin α) = true ↔ α ∈ pairingSet M) := by
  obtain ⟨α₀, hα₀⟩ := hT_ne
  let rows : List (Fin (2 * d) → ZMod 2) := S.map (finOfBits (2 * d))
  have hrows_set : {r | r ∈ rows} = T := by
    ext α
    simp only [Set.mem_ofPred_eq, rows, List.mem_map]
    constructor
    · rintro ⟨bs, hbs, rfl⟩
      exact (hS _).mpr (by rwa [bitsOfFin_finOfBits (hSwf bs hbs)])
    · intro hα
      exact ⟨bitsOfFin α, (hS α).mp hα, finOfBits_bitsOfFin α⟩
  have haff_rows : IsAffineSet {r | r ∈ rows} := by rwa [hrows_set]
  have hhw_rows : {r | r ∈ rows} ⊆ hwEq d := by rwa [hrows_set]
  have hα₀_rows : α₀ ∈ rows := by
    change α₀ ∈ {r | r ∈ rows}; rwa [hrows_set]
  let M := findPerfectPairing rows α₀ haff_rows hhw_rows hα₀_rows
  have hT_sub : T ⊆ pairingSet M := by
    intro α hα
    have hα_rows : α ∈ rows := by change α ∈ {r | r ∈ rows}; rwa [hrows_set]
    exact findPerfectPairing_spec rows α₀ haff_rows hhw_rows hα₀_rows α hα_rows
  have hlen : (findPairingList d S).length = 2 * d := by simp [findPairingList]
  have hmate : ∀ i : Fin (2 * d), (findPairingList d S).getD i.1 0 = (M.mate i).1 := by
    intro i
    rw [list_getD_eq_getElem _ _ (by simp [findPairingList, i.2])]
    simp only [findPairingList, List.getElem_map, List.getElem_range]
    have hM : M.mate i = findPairingMate rows α₀ i :=
      findPerfectPairing_mate rows α₀ haff_rows hhw_rows hα₀_rows i
    rw [hM]
    have hsame_iff : ∀ j : Fin (2 * d),
        (S.all fun α ↦ α.getD j.1 false == α.getD i.1 false) = true ↔
          ∀ α ∈ T, α j = α i := fun j ↦ by
      simp only [List.all_eq_true, beq_iff_eq]
      constructor
      · intro h α hα
        have h1 := h (bitsOfFin α) ((hS α).mp hα)
        simp only [bitsOfFin_getD, decide_eq_decide] at h1
        rcases zmod2_eq_zero_or_one (α j) with hj | hj <;>
          rcases zmod2_eq_zero_or_one (α i) with hi | hi <;> simp_all
      · intro h bs hbs
        have hmem : finOfBits (2 * d) bs ∈ T :=
          (hS _).mpr (by rwa [bitsOfFin_finOfBits (hSwf bs hbs)])
        have h1 := h _ hmem
        simp only [finOfBits] at h1
        cases hbj : bs.getD j.1 false <;> cases hbi : bs.getD i.1 false <;> simp_all
    have hopp_iff : ∀ j : Fin (2 * d),
        (S.all fun α ↦ α.getD j.1 false != α.getD i.1 false) = true ↔
          ∀ α ∈ T, α j ≠ α i := fun j ↦ by
      simp only [List.all_eq_true, bne_iff_ne, ne_eq]
      constructor
      · intro h α hα
        have h1 := h (bitsOfFin α) ((hS α).mp hα)
        simp only [bitsOfFin_getD] at h1
        rcases zmod2_eq_zero_or_one (α j) with hj | hj <;>
          rcases zmod2_eq_zero_or_one (α i) with hi | hi <;> simp_all
      · intro h bs hbs
        have hmem : finOfBits (2 * d) bs ∈ T :=
          (hS _).mpr (by rwa [bitsOfFin_finOfBits (hSwf bs hbs)])
        have h1 := h _ hmem
        simp only [finOfBits] at h1
        cases hbj : bs.getD j.1 false <;> cases hbi : bs.getD i.1 false <;> simp_all
    have hconv : ∀ (l : List (Fin (2 * d))) (p : Fin (2 * d) → Bool) (q : ℕ → Bool),
        (∀ j : Fin (2 * d), q j.1 = p j) →
        (l.map Fin.val).filter q = (l.filter p).map Fin.val := by
      intro l p q hpq
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.filter_cons, hpq a]
        cases p a <;> simp [ih]
    have hfinRange : (List.finRange (2 * d)).map Fin.val = List.range (2 * d) :=
      List.ext_getElem (by simp) fun k h1 h2 ↦ by simp
    have hsame_eq :
        ((List.range (2 * d)).filter fun j ↦ S.all fun α ↦ α.getD j false == α.getD i.1 false) =
        (colClassWithBit rows α₀ i (α₀ i)).map Fin.val := by
      rw [← hfinRange, colClassWithBit_eq]
      refine hconv (List.finRange (2 * d)) _ _ fun j ↦ ?_
      rw [Bool.eq_iff_iff, hsame_iff j, Bool.and_eq_true, sameCol_eq_true_iff, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨fun r hr ↦ ?_, h α₀ hα₀⟩
        have hrT : r ∈ T := by rw [← hrows_set]; exact hr
        rw [h r hrT, h α₀ hα₀]
      · rintro ⟨hsc, h0⟩ α hα
        have hr : α ∈ rows := by change α ∈ {r | r ∈ rows}; rwa [hrows_set]
        have h1 := hsc α hr
        rw [h0] at h1
        exact add_right_cancel h1
    have hopp_eq :
        ((List.range (2 * d)).filter fun j ↦ S.all fun α ↦ α.getD j false != α.getD i.1 false) =
        (colClassWithBit rows α₀ i (α₀ i + 1)).map Fin.val := by
      rw [← hfinRange, colClassWithBit_eq]
      refine hconv (List.finRange (2 * d)) _ _ fun j ↦ ?_
      rw [Bool.eq_iff_iff, hopp_iff j, Bool.and_eq_true, sameCol_eq_true_iff, decide_eq_true_eq]
      constructor
      · intro h
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h0 : α₀ j = α₀ i + 1 := by
          have hne := h α₀ hα₀
          rcases zmod2_eq_zero_or_one (α₀ j) with hj | hj <;>
            rcases zmod2_eq_zero_or_one (α₀ i) with hi | hi <;> simp_all
        refine ⟨fun r hr ↦ ?_, h0⟩
        have hrT : r ∈ T := by rw [← hrows_set]; exact hr
        have hne := h r hrT
        rcases zmod2_eq_zero_or_one (r j) with hrj | hrj <;>
          rcases zmod2_eq_zero_or_one (r i) with hri | hri <;>
          rcases zmod2_eq_zero_or_one (α₀ i) with hi | hi <;> simp_all
      · rintro ⟨hsc, h0⟩ α hα
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hr : α ∈ rows := by change α ∈ {r | r ∈ rows}; rwa [hrows_set]
        have h1 := hsc α hr
        rcases zmod2_eq_zero_or_one (α j) with hj | hj <;>
          rcases zmod2_eq_zero_or_one (α i) with hi | hi <;>
          rcases zmod2_eq_zero_or_one (α₀ i) with h0i | h0i <;> simp_all
    unfold findPairingMateList
    rw [findPairingMate_eq]
    dsimp only
    rw [hsame_eq, hopp_eq]
    have hrank_eq :
        (((colClassWithBit rows α₀ i (α₀ i)).map Fin.val).filter fun j ↦ decide (j < i.1)).length =
        ((colClassWithBit rows α₀ i (α₀ i)).filter fun j ↦ decide (j < i)).length := by
      induction colClassWithBit rows α₀ i (α₀ i) with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.filter_cons]
        have hlt : decide (a.1 < i.1) = decide (a < i) := rfl
        rw [hlt]; cases decide (a < i) <;> simp [ih]
    rw [hrank_eq]
    have hi_mem : i ∈ colClassWithBit rows α₀ i (α₀ i) := by
      rw [colClassWithBit_eq]
      simp [sameCol_eq_true_iff]
    have hidx_eq : ((colClassWithBit rows α₀ i (α₀ i)).filter fun j ↦ decide (j < i)).length =
        (colClassWithBit rows α₀ i (α₀ i)).idxOf i := by
      rw [colClassWithBit_eq] at hi_mem ⊢
      exact (filter_finRange_idxOf_eq_length_filter_lt _ hi_mem).symm
    rw [hidx_eq]
    have hlen_eq := length_colClassWithBit_zero_eq_one haff_rows hhw_rows hα₀_rows i
    rcases zmod2_eq_zero_or_one (α₀ i) with h0 | h1
    · rw [h0]
      simp only [zero_add, ↓reduceIte]
      have hlt : (colClassWithBit rows α₀ i 0).idxOf i < (colClassWithBit rows α₀ i 1).length := by
        rw [← hlen_eq]; exact List.idxOf_lt_length_of_mem (h0 ▸ hi_mem)
      rw [list_getD_eq_getElem _ _ (by simp [hlt]), list_getD_eq_getElem _ _ hlt, List.getElem_map]
    · have hne0 : α₀ i ≠ 0 := by rw [h1]; exact one_ne_zero
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h1, h11]
      simp only [one_ne_zero, ↓reduceIte]
      have hlt : (colClassWithBit rows α₀ i 1).idxOf i < (colClassWithBit rows α₀ i 0).length := by
        rw [hlen_eq]; exact List.idxOf_lt_length_of_mem (h1 ▸ hi_mem)
      rw [list_getD_eq_getElem _ _ (by simp [hlt]), list_getD_eq_getElem _ _ hlt, List.getElem_map]
  refine ⟨M, hT_sub, hlen, hmate, fun α ↦ ?_⟩
  simp only [inPairingBool, hlen, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq,
    mem_pairingSet_iff]
  constructor
  · intro h i
    have h1 := h i.1 i.2
    rw [hmate i, bitsOfFin_getD, bitsOfFin_getD] at h1
    rcases zmod2_eq_zero_or_one (α (M.mate i)) with h2 | h2 <;>
      rcases zmod2_eq_zero_or_one (α i) with h3 | h3 <;> simp_all
  · intro h i hi
    have h1 := h ⟨i, hi⟩
    rw [hmate ⟨i, hi⟩, bitsOfFin_getD, bitsOfFin_getD α ⟨i, hi⟩]
    rcases zmod2_eq_zero_or_one (α (M.mate ⟨i, hi⟩)) with h2 | h2 <;>
      rcases zmod2_eq_zero_or_one (α ⟨i, hi⟩) with h3 | h3 <;> simp_all

/-! ### Part 5: Polynomial-time certificates for pairing finder and grid restriction -/

section PolyTimePairingOps

/-- Computing the Lemma 2.13 pairing mate `findPairingMateList` runs in polynomial time. -/
theorem computableInPolyTime_findPairingMateList :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ ↦
      findPairingMateList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) encUnary) encUnary := by
  let encIn := encPair (encPair encUnary (encList encBits)) encUnary
  have hd := (fst (encPair encUnary (encList encBits)) encUnary).fst'
  have hS := (fst (encPair encUnary (encList encBits)) encUnary).snd'
  have hi := snd (encPair encUnary (encList encBits)) encUnary
  have h2d := range.comp (unary_mul' (const 2) hd)
  have hsame : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ ↦
      (List.range (2 * p.1.1)).filter fun j ↦
        p.1.2.all fun α ↦ α.getD j false == α.getD p.2 false) encIn (encList encUnary) := by
    apply filterWithInput h2d
    apply allWithInput (hS.comp (fst _ _))
    have hα := snd (encPair encIn encUnary) encBits
    have hj := snd encIn encUnary
    have hp := fst encIn encUnary
    exact bool_eq'.comp ((bitsGetDWithInput hα (hj.comp (fst _ _)) false).prod
      (bitsGetDWithInput hα (hi.comp (hp.comp (fst _ _))) false))
  have hopp : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ ↦
      (List.range (2 * p.1.1)).filter fun j ↦
        p.1.2.all fun α ↦ α.getD j false != α.getD p.2 false) encIn (encList encUnary) := by
    apply filterWithInput h2d
    apply allWithInput (hS.comp (fst _ _))
    have hα := snd (encPair encIn encUnary) encBits
    have hj := snd encIn encUnary
    have hp := fst encIn encUnary
    exact bool_bne'.comp ((bitsGetDWithInput hα (hj.comp (fst _ _)) false).prod
      (bitsGetDWithInput hα (hi.comp (hp.comp (fst _ _))) false))
  have hrank : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ ↦
      (((List.range (2 * p.1.1)).filter fun j ↦
        p.1.2.all fun α ↦ α.getD j false == α.getD p.2 false).filter
        fun j ↦ decide (j < p.2)).length) encIn encUnary := by
    apply (length_list encUnary).comp
    apply filterWithInput hsame
    exact unary_lt.comp ((snd _ _).prod (hi.comp (fst _ _)))
  unfold findPairingMateList
  exact listGetDWithInput hopp hrank 0
where
  bool_eq' : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 == p.2)
      (encPair encBool encBool) encBool := by fun_prop
  bool_bne' : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 != p.2)
      (encPair encBool encBool) encBool := by fun_prop

/-- Computing the Lemma 2.13 perfect pairing `findPairingList` runs in polynomial time. -/
theorem computableInPolyTime_findPairingList :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ findPairingList p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encUnary) := by
  unfold findPairingList
  exact mapWithInput (range.comp (unary_mul' (const 2) (fst _ _)))
    computableInPolyTime_findPairingMateList

/-- Testing membership in `{0, 1}^M` (`inPairingBool`) runs in polynomial time. -/
theorem computableInPolyTime_inPairingBool :
    ComputableInPolyTime (fun p : List ℕ × List Bool ↦ inPairingBool p.1 p.2)
      (encPair (encList encUnary) encBits) encBool := by
  unfold inPairingBool
  apply allWithInput (range.comp ((length_list encUnary).comp (fst _ _)))
  have hmate := (fst (encPair (encList encUnary) encBits) encUnary).fst'
  have hα := (fst (encPair (encList encUnary) encBits) encUnary).snd'
  have hi := snd (encPair (encList encUnary) encBits) encUnary
  have hbne : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 != p.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact hbne.comp ((bitsGetDWithInput hα (listGetDWithInput hmate hi 0) false).prod
    (bitsGetDWithInput hα hi false))

/-- Restricting an encoded EO grid by per-vertex pairings runs in polynomial time. -/
theorem computableInPolyTime_restrictGridByPairings :
    ComputableInPolyTime (fun p : EncodedEOGrid × List (List ℕ) ↦
      restrictGridByPairings p.1 p.2)
      (encPair encEncodedEOGrid (encList (encList encUnary))) encEncodedEOGrid := by
  let encIn := encPair encEncodedEOGrid (encList (encList encUnary))
  have hG := fst encEncodedEOGrid (encList (encList encUnary))
  have hP := snd encEncodedEOGrid (encList (encList encUnary))
  have hsupps : ComputableInPolyTime (fun p : EncodedEOGrid × List (List ℕ) ↦
      (List.range p.1.1.1).map fun v ↦
        (p.1.2.2.getD v []).filter fun q ↦ inPairingBool (p.2.getD v []) q.1)
      encIn (encList encEncodedSupport) := by
    apply mapWithInput (range.comp hG.fst'.fst')
    have hp := fst encIn encUnary
    have hv := snd encIn encUnary
    apply filterWithInput (listGetDWithInput ((hG.comp hp).snd'.snd') hv [])
    have houter := fst (encPair encIn encUnary) (encPair encBits encGaussRat)
    have hq := snd (encPair encIn encUnary) (encPair encBits encGaussRat)
    have hmate := listGetDWithInput ((hP.comp hp).comp houter) (hv.comp houter) []
    exact computableInPolyTime_inPairingBool.comp (hmate.prod hq.fst')
  unfold restrictGridByPairings
  exact hG.fst'.prod (hG.snd'.fst'.prod hsupps)


end PolyTimePairingOps

end Papers.arxiv_2607_27961
