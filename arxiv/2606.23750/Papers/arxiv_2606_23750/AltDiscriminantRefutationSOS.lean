module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750v2, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Algebraic Two-Square Positivity Certificate for the Appendix C `n = 5` Refutation

This internal helper module isolates the pure real-polynomial elimination and two-square positivity
certificate used by `Papers.«arxiv-2606.23750».AltDiscriminantRefutation`
(`erratum_six_n5_no_real_params`) under minimal imports (`Mathlib.Basic.Real.Basic`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_23750

section AltDiscriminantRefutationSOS

private lemma poly4_mul_poly4 {R : Type*} [CommRing R]
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 a : R) :
    (u0 + u1 * a + u2 * a ^ 2 + u3 * a ^ 3 + u4 * a ^ 4) *
        (v0 + v1 * a + v2 * a ^ 2 + v3 * a ^ 3 + v4 * a ^ 4) =
      (u0 * v0) +
        (u0 * v1 + u1 * v0) * a +
        (u0 * v2 + u1 * v1 + u2 * v0) * a ^ 2 +
        (u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0) * a ^ 3 +
        (u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0) * a ^ 4 +
        (u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1) * a ^ 5 +
        (u2 * v4 + u3 * v3 + u4 * v2) * a ^ 6 +
        (u3 * v4 + u4 * v3) * a ^ 7 +
        (u4 * v4) * a ^ 8 := by
  ring

private lemma quad_mul_poly8 {R : Type*} [CommRing R]
    (c0 c1 c2 w0 w1 w2 w3 w4 w5 w6 w7 w8 a : R) :
    (c0 + c1 * a + c2 * a ^ 2) *
        (w0 + w1 * a + w2 * a ^ 2 + w3 * a ^ 3 + w4 * a ^ 4 +
          w5 * a ^ 5 + w6 * a ^ 6 + w7 * a ^ 7 + w8 * a ^ 8) =
      (c0 * w0) +
        (c0 * w1 + c1 * w0) * a +
        (c0 * w2 + c1 * w1 + c2 * w0) * a ^ 2 +
        (c0 * w3 + c1 * w2 + c2 * w1) * a ^ 3 +
        (c0 * w4 + c1 * w3 + c2 * w2) * a ^ 4 +
        (c0 * w5 + c1 * w4 + c2 * w3) * a ^ 5 +
        (c0 * w6 + c1 * w5 + c2 * w4) * a ^ 6 +
        (c0 * w7 + c1 * w6 + c2 * w5) * a ^ 7 +
        (c0 * w8 + c1 * w7 + c2 * w6) * a ^ 8 +
        (c1 * w8 + c2 * w7) * a ^ 9 +
        (c2 * w8) * a ^ 10 := by
  ring

private lemma quad_monotone_inc {α β γ s a b L U : ℝ} (ha : a < s) (hb : s < b)
    (hα : 0 < α) (hd : 0 ≤ 2 * α * a + β)
    (hL : L ≤ α * a ^ 2 + β * a + γ) (hU : α * b ^ 2 + β * b + γ ≤ U) :
    L < α * s ^ 2 + β * s + γ ∧ α * s ^ 2 + β * s + γ < U := by
  have h1 : α * s ^ 2 + β * s + γ - (α * a ^ 2 + β * a + γ) = (s - a) * (α * (s + a) + β) := by
    ring
  have h2 : α * b ^ 2 + β * b + γ - (α * s ^ 2 + β * s + γ) = (b - s) * (α * (b + s) + β) := by
    ring
  have hd1 : 0 < α * (s + a) + β := by nlinarith
  have hd2 : 0 < α * (b + s) + β := by nlinarith
  have hp1 : 0 < (s - a) * (α * (s + a) + β) := mul_pos (sub_pos.mpr ha) hd1
  have hp2 : 0 < (b - s) * (α * (b + s) + β) := mul_pos (sub_pos.mpr hb) hd2
  exact ⟨by linarith, by linarith⟩

private lemma quad_monotone_dec {α β γ s a b L U : ℝ} (ha : a < s) (hb : s < b)
    (hα : α < 0) (hd : 2 * α * a + β ≤ 0)
    (hL : L ≤ α * b ^ 2 + β * b + γ) (hU : α * a ^ 2 + β * a + γ ≤ U) :
    L < α * s ^ 2 + β * s + γ ∧ α * s ^ 2 + β * s + γ < U := by
  have h1 : α * a ^ 2 + β * a + γ - (α * s ^ 2 + β * s + γ) =
      (s - a) * (-(α * (s + a) + β)) := by
    ring
  have h2 : α * s ^ 2 + β * s + γ - (α * b ^ 2 + β * b + γ) =
      (b - s) * (-(α * (b + s) + β)) := by
    ring
  have hd1 : 0 < -(α * (s + a) + β) := by nlinarith
  have hd2 : 0 < -(α * (b + s) + β) := by nlinarith
  have hp1 : 0 < (s - a) * (-(α * (s + a) + β)) := mul_pos (sub_pos.mpr ha) hd1
  have hp2 : 0 < (b - s) * (-(α * (b + s) + β)) := mul_pos (sub_pos.mpr hb) hd2
  exact ⟨by linarith, by linarith⟩

private def minp5 (s : ℝ) : ℝ := 16 * s ^ 3 - 40 * s ^ 2 + 75 * s - 125
private def rC1 (s : ℝ) : ℝ := 1277 * s ^ 2 - 934 * s + 3165
private def rC0_0 (s : ℝ) : ℝ := -9330 * s ^ 2 + 7060 * s - 22975
private def rC0_1 (s : ℝ) : ℝ := 374400 * s ^ 2 - 274000 * s + 928750
private def rC0_2 (s : ℝ) : ℝ := 117600 * s ^ 2 - 91000 * s + 293125
private def rC0_3 (s : ℝ) : ℝ := -684000 * s ^ 2 + 490000 * s - 1693750
private def rC0_4 (s : ℝ) : ℝ := 1427040 * s ^ 2 - 924600 * s + 3432000
private def rC2_0 (s : ℝ) : ℝ := 870 * s ^ 2 - 620 * s + 2075
private def rC2_1 (s : ℝ) : ℝ := -33600 * s ^ 2 + 26000 * s - 83750
private def rC2_2 (s : ℝ) : ℝ := 478800 * s ^ 2 - 343000 * s + 1185625
private def rC2_3 (s : ℝ) : ℝ := 1110000 * s ^ 2 - 800000 * s + 2750000
private def rC2_4 (s : ℝ) : ℝ := -2304720 * s ^ 2 + 1504500 * s - 5554500

private def rem0 (s : ℝ) : ℝ := 583603376386 * s ^ 2 - 156625343745 * s - 2160323087300
private def rem1 (s : ℝ) : ℝ := -31782913534400 * s ^ 2 + 6797308194000 * s + 121279873170040
private def rem2 (s : ℝ) : ℝ := 1102581484877600 * s ^ 2 - 213914830926000 * s - 4252389071000590
private def rem3 (s : ℝ) : ℝ :=
  -21875864597312000 * s ^ 2 + 4457518476120000 * s + 83931727706254524
private def rem4 (s : ℝ) : ℝ :=
  211039472282759360 * s ^ 2 - 44473763643008400 * s - 806663814115338347
private def rem5 (s : ℝ) : ℝ :=
  -805030661835200000 * s ^ 2 + 170166783380400000 * s + 3076034366644262402
private def rem6 (s : ℝ) : ℝ :=
  128747209796800000 * s ^ 2 - 22753298103600000 * s - 501139763008817571
private def rem7 (s : ℝ) : ℝ :=
  3465067048608000000 * s ^ 2 - 729143845128000000 * s - 13246881483361982848
private def rem8 (s : ℝ) : ℝ :=
  4053371686061644800 * s ^ 2 - 852935621201088000 * s - 15495865351200535518
private def rem9 (s : ℝ) : ℝ :=
  -13959542066688000000 * s ^ 2 + 2937701810880000000 * s + 53366559941408722806
private def rem10 (s : ℝ) : ℝ :=
  11598790090752000000 * s ^ 2 - 2434626443520000000 * s - 44353470581960167249

private def pc0 (s : ℝ) : ℝ := -(s + 1) * (rC0_0 s * rC2_0 s)
private def pc1 (s : ℝ) : ℝ := -(s + 1) * (rC0_0 s * rC2_1 s + rC0_1 s * rC2_0 s)
private def pc2 (s : ℝ) : ℝ :=
  -(s + 1) * (rC0_0 s * rC2_2 s + rC0_1 s * rC2_1 s + rC0_2 s * rC2_0 s)
private def pc3 (s : ℝ) : ℝ :=
  -(s + 1) * (rC0_0 s * rC2_3 s + rC0_1 s * rC2_2 s + rC0_2 s * rC2_1 s + rC0_3 s * rC2_0 s)
private def pc4 (s : ℝ) : ℝ :=
  4 * (4 * s + 5) * (180 * 165 * rC1 s ^ 2) -
    (s + 1) * (rC0_0 s * rC2_4 s + rC0_1 s * rC2_3 s + rC0_2 s * rC2_2 s +
      rC0_3 s * rC2_1 s + rC0_4 s * rC2_0 s)
private def pc5 (s : ℝ) : ℝ :=
  -(s + 1) * (rC0_1 s * rC2_4 s + rC0_2 s * rC2_3 s + rC0_3 s * rC2_2 s + rC0_4 s * rC2_1 s)
private def pc6 (s : ℝ) : ℝ :=
  -(s + 1) * (rC0_2 s * rC2_4 s + rC0_3 s * rC2_3 s + rC0_4 s * rC2_2 s)
private def pc7 (s : ℝ) : ℝ := -(s + 1) * (rC0_3 s * rC2_4 s + rC0_4 s * rC2_3 s)
private def pc8 (s : ℝ) : ℝ := -(s + 1) * (rC0_4 s * rC2_4 s)

private def pa0 (s : ℝ) : ℝ :=
  110 * (s + 1) * (2 * s + 3) * (rC0_0 s * rC0_0 s) +
    180 * (60 * (s + 1) * (2 * s + 3)) * rC1 s * rC0_0 s +
    180 ^ 2 * (10 * (s + 1) * (2 * s + 3) - (4 * s + 5) ^ 2) * rC1 s ^ 2
private def pa1 (s : ℝ) : ℝ :=
  110 * (s + 1) * (2 * s + 3) * (rC0_0 s * rC0_1 s + rC0_1 s * rC0_0 s) +
    180 * (60 * (s + 1) * (2 * s + 3)) * rC1 s * rC0_1 s +
    180 ^ 2 * (-10 * (4 * s + 5) ^ 2) * rC1 s ^ 2
private def pa2 (s : ℝ) : ℝ :=
  110 * (s + 1) * (2 * s + 3) * (rC0_0 s * rC0_2 s + rC0_1 s * rC0_1 s + rC0_2 s * rC0_0 s) +
    180 * (60 * (s + 1) * (2 * s + 3)) * rC1 s * rC0_2 s +
    180 ^ 2 * (-35 * (4 * s + 5) ^ 2) * rC1 s ^ 2
private def pa3 (s : ℝ) : ℝ :=
  110 * (s + 1) * (2 * s + 3) *
      (rC0_0 s * rC0_3 s + rC0_1 s * rC0_2 s + rC0_2 s * rC0_1 s + rC0_3 s * rC0_0 s) +
    180 * (60 * (s + 1) * (2 * s + 3)) * rC1 s * rC0_3 s +
    180 ^ 2 * (-50 * (4 * s + 5) ^ 2) * rC1 s ^ 2
private def pa4 (s : ℝ) : ℝ :=
  110 * (s + 1) * (2 * s + 3) *
      (rC0_0 s * rC0_4 s + rC0_1 s * rC0_3 s + rC0_2 s * rC0_2 s +
        rC0_3 s * rC0_1 s + rC0_4 s * rC0_0 s) +
    180 * (60 * (s + 1) * (2 * s + 3)) * rC1 s * rC0_4 s +
    180 ^ 2 * (240 * (2 * s + 3) * (4 * s + 5) - 24 * (4 * s + 5) ^ 2) * rC1 s ^ 2
private def pa5 (s : ℝ) : ℝ :=
  110 * (s + 1) * (2 * s + 3) *
    (rC0_1 s * rC0_4 s + rC0_2 s * rC0_3 s + rC0_3 s * rC0_2 s + rC0_4 s * rC0_1 s)
private def pa6 (s : ℝ) : ℝ :=
  110 * (s + 1) * (2 * s + 3) * (rC0_2 s * rC0_4 s + rC0_3 s * rC0_3 s + rC0_4 s * rC0_2 s)
private def pa7 (s : ℝ) : ℝ := 110 * (s + 1) * (2 * s + 3) * (rC0_3 s * rC0_4 s + rC0_4 s * rC0_3 s)
private def pa8 (s : ℝ) : ℝ := 110 * (s + 1) * (2 * s + 3) * (rC0_4 s * rC0_4 s)

private lemma sos_sum_eq (a : ℝ) :
    (286655 - 69936844 * a + 1150143561 * a ^ 2 - 3480448694 * a ^ 3 -
        5609440221 * a ^ 4 + 9364173943 * a ^ 5) ^ 2 +
      (2038600 - 48029112 * a + 95601384 * a ^ 2 + 2158461583 * a ^ 3 -
        8002719331 * a ^ 4) ^ 2 =
      4238061049025 - 235919787480040 * a + 8247132515990590 * a ^ 2 -
        163253017240054524 * a ^ 3 + 1575610408592376347 * a ^ 4 -
        6034618808302262402 * a ^ 5 + 1029212782762817571 * a ^ 6 +
        26039902040761982848 * a ^ 7 + 30326282343127255518 * a ^ 8 -
        105055547904608722806 * a ^ 9 + 87687753634760167249 * a ^ 10 := by
  ring

private lemma coeff_id_0 (s : ℝ) :
    32 * (12000 * pc0 s - pa0 s) =
      (53716039200 * s ^ 3 + 373731943200 * s ^ 2 + 849284927050 * s + 1788178744125) *
        minp5 s + 125 * (4238061049025 + rem0 s) := by
  dsimp only [pc0, pa0, rem0, minp5, rC1, rC0_0, rC2_0]; ring

private lemma coeff_id_1 (s : ℝ) :
    32 * (12000 * (pc1 s + (-25) * pc0 s) - pa1 s) =
      (-672928128000 * s ^ 3 - 22661822688000 * s ^ 2 - 45146910152000 * s - 99143040870000) *
        minp5 s + 125 * (-235919787480040 + rem1 s) := by
  dsimp only [pc0, pc1, pa1, rem1, minp5, rC1, rC0_0, rC0_1, rC2_0, rC2_1]; ring

private lemma coeff_id_2 (s : ℝ) :
    32 * (12000 * (pc2 s + (-25) * pc1 s + 100 * pc0 s) - pa2 s) =
      (-8023290048000 * s ^ 3 + 781567773792000 * s ^ 2 + 1570592376068000 * s +
        3370283331630000) * minp5 s + 125 * (8247132515990590 + rem2 s) := by
  dsimp only [pc0, pc1, pc2, pa2, rem2, minp5, rC1, rC0_0, rC0_1, rC0_2, rC2_0, rC2_1, rC2_2]; ring

private lemma coeff_id_3 (s : ℝ) :
    32 * (12000 * (pc3 s + (-25) * pc2 s + 100 * pc1 s) - pa3 s) =
      (77908988160000 * s ^ 3 - 15367732981440000 * s ^ 2 - 30963065202560000 * s -
        67112471370600000) * minp5 s + 125 * (-163253017240054524 + rem3 s) := by
  dsimp only [pc1, pc2, pc3, pa3, rem3, minp5, rC1,
    rC0_0, rC0_1, rC0_2, rC0_3, rC2_0, rC2_1, rC2_2, rC2_3]
  ring

private lemma coeff_id_4 (s : ℝ) :
    32 * (12000 * (pc4 s + (-25) * pc3 s + 100 * pc2 s) - pa4 s) =
      (-10045360051200 * s ^ 3 + 145370313813868800 * s ^ 2 + 301142432576523200 * s +
        650861657686998000) * minp5 s + 125 * (1575610408592376347 + rem4 s) := by
  dsimp only [pc2, pc3, pc4, pa4, rem4, minp5, rC1,
    rC0_0, rC0_1, rC0_2, rC0_3, rC0_4, rC2_0, rC2_1, rC2_2, rC2_3, rC2_4]
  ring

private lemma coeff_id_5 (s : ℝ) :
    32 * (12000 * (pc5 s + (-25) * pc4 s + 100 * pc3 s) - pa5 s) =
      (-399383930880000 * s ^ 3 - 523713210950400000 * s ^ 2 - 1186695007176320000 * s -
        2455417487026800000) * minp5 s + 125 * (-6034618808302262402 + rem5 s) := by
  dsimp only [pc3, pc4, pc5, pa5, rem5, minp5, rC1,
    rC0_0, rC0_1, rC0_2, rC0_3, rC0_4, rC2_0, rC2_1, rC2_2, rC2_3, rC2_4]
  ring

private lemma coeff_id_6 (s : ℝ) :
    32 * (12000 * (pc6 s + (-25) * pc5 s + 100 * pc4 s) - pa6 s) =
      (-353538155520000 * s ^ 3 - 40082946969600000 * s ^ 2 + 324156908974720000 * s +
        180686809018800000) * minp5 s + 125 * (1029212782762817571 + rem6 s) := by
  dsimp only [pc4, pc5, pc6, pa6, rem6, minp5, rC1,
    rC0_0, rC0_1, rC0_2, rC0_3, rC0_4, rC2_0, rC2_1, rC2_2, rC2_3, rC2_4]
  ring

private lemma coeff_id_7 (s : ℝ) :
    32 * (12000 * (pc7 s + (-25) * pc6 s + 100 * pc5 s) - pa7 s) =
      (858963916800000 * s ^ 3 + 2377784712384000000 * s ^ 2 + 5060234565235200000 * s +
        10977855423768000000) * minp5 s + 125 * (26039902040761982848 + rem7 s) := by
  dsimp only [pc5, pc6, pc7, pa7, rem7, minp5, rC1,
    rC0_0, rC0_1, rC0_2, rC0_3, rC0_4, rC2_0, rC2_1, rC2_2, rC2_3, rC2_4]
  ring

private lemma coeff_id_8 (s : ℝ) :
    32 * (12000 * (pc8 s + (-25) * pc7 s + 100 * pc6 s) - pa8 s) =
      (-896034991104000 * s ^ 3 + 2804700892377600000 * s ^ 2 + 5812972286569344000 * s +
        12644447770914240000) * minp5 s + 125 * (30326282343127255518 + rem8 s) := by
  dsimp only [pc6, pc7, pc8, pa8, rem8, minp5, rC1,
    rC0_0, rC0_1, rC0_2, rC0_3, rC0_4, rC2_0, rC2_1, rC2_2, rC2_3, rC2_4]
  ring

private lemma coeff_id_9 (s : ℝ) :
    32 * (12000 * ((-25) * pc8 s + 100 * pc7 s)) =
      (-9558419489280000000 * s ^ 2 - 20504523617280000000 * s - 44435475144000000000) *
        minp5 s + 125 * (-105055547904608722806 + rem9 s) := by
  dsimp only [pc7, pc8, rem9, minp5, rC0_3, rC0_4, rC2_3, rC2_4]; ring

private lemma coeff_id_10 (s : ℝ) :
    32 * (12000 * (100 * pc8 s)) =
      (7893426309120000000 * s ^ 2 + 17359970181120000000 * s + 37478115936000000000) *
        minp5 s + 125 * (87687753634760167249 + rem10 s) := by
  dsimp only [pc8, rem10, minp5, rC0_4, rC2_4]; ring

private lemma remC_bounds {s : ℝ} (hs_lo : 2063286489 / 10 ^ 9 < s)
    (hs_hi : s < 2063286490 / 10 ^ 9) :
    10 ^ 9 < rem0 s ∧ |rem1 s| < 10 ^ 6 ∧ 9 * 10 ^ 10 < rem2 s ∧
      |rem3 s| < 4 * 10 ^ 9 ∧ 9 * 10 ^ 11 < rem4 s ∧ |rem5 s| < 8 * 10 ^ 9 ∧
      9 * 10 ^ 12 < rem6 s ∧ |rem7 s| < 8 * 10 ^ 9 ∧ 9 * 10 ^ 13 < rem8 s ∧
      |rem9 s| < 4 * 10 ^ 10 ∧ 9 * 10 ^ 14 < rem10 s := by
  have h0 : 10 ^ 9 < rem0 s := by
    have h := (quad_monotone_inc (α := 583603376386) (β := -156625343745)
      (γ := -2160323087300) (L := 10 ^ 9) hs_lo hs_hi (by norm_num) (by norm_num)
      (by norm_num) (le_refl _)).1
    dsimp only [rem0]; linarith only [h]
  have h1 : |rem1 s| < 10 ^ 6 := by
    have h := quad_monotone_dec (α := -31782913534400) (β := 6797308194000)
      (γ := 121279873170040) (L := -(10 ^ 6)) (U := 10 ^ 6) hs_lo hs_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only [rem1]
    exact abs_lt.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have h2 : 9 * 10 ^ 10 < rem2 s := by
    have h := (quad_monotone_inc (α := 1102581484877600) (β := -213914830926000)
      (γ := -4252389071000590) (L := 9 * 10 ^ 10) hs_lo hs_hi (by norm_num) (by norm_num)
      (by norm_num) (le_refl _)).1
    dsimp only [rem2]; linarith only [h]
  have h3 : |rem3 s| < 4 * 10 ^ 9 := by
    have h := quad_monotone_dec (α := -21875864597312000) (β := 4457518476120000)
      (γ := 83931727706254524) (L := -(4 * 10 ^ 9)) (U := 4 * 10 ^ 9) hs_lo hs_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only [rem3]
    exact abs_lt.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have h4 : 9 * 10 ^ 11 < rem4 s := by
    have h := (quad_monotone_inc (α := 211039472282759360) (β := -44473763643008400)
      (γ := -806663814115338347) (L := 9 * 10 ^ 11) hs_lo hs_hi (by norm_num) (by norm_num)
      (by norm_num) (le_refl _)).1
    dsimp only [rem4]; linarith only [h]
  have h5 : |rem5 s| < 8 * 10 ^ 9 := by
    have h := quad_monotone_dec (α := -805030661835200000) (β := 170166783380400000)
      (γ := 3076034366644262402) (L := -(8 * 10 ^ 9)) (U := 8 * 10 ^ 9) hs_lo hs_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only [rem5]
    exact abs_lt.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have h6 : 9 * 10 ^ 12 < rem6 s := by
    have h := (quad_monotone_inc (α := 128747209796800000) (β := -22753298103600000)
      (γ := -501139763008817571) (L := 9 * 10 ^ 12) hs_lo hs_hi (by norm_num) (by norm_num)
      (by norm_num) (le_refl _)).1
    dsimp only [rem6]; linarith only [h]
  have h7 : |rem7 s| < 8 * 10 ^ 9 := by
    have h := quad_monotone_inc (α := 3465067048608000000) (β := -729143845128000000)
      (γ := -13246881483361982848) (L := -(8 * 10 ^ 9)) (U := 8 * 10 ^ 9) hs_lo hs_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only [rem7]
    exact abs_lt.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have h8 : 9 * 10 ^ 13 < rem8 s := by
    have h := (quad_monotone_inc (α := 4053371686061644800) (β := -852935621201088000)
      (γ := -15495865351200535518) (L := 9 * 10 ^ 13) hs_lo hs_hi (by norm_num) (by norm_num)
      (by norm_num) (le_refl _)).1
    dsimp only [rem8]; linarith only [h]
  have h9 : |rem9 s| < 4 * 10 ^ 10 := by
    have h := quad_monotone_dec (α := -13959542066688000000) (β := 2937701810880000000)
      (γ := 53366559941408722806) (L := -(4 * 10 ^ 10)) (U := 4 * 10 ^ 10) hs_lo hs_hi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only [rem9]
    exact abs_lt.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have h10 : 9 * 10 ^ 14 < rem10 s := by
    have h := (quad_monotone_inc (α := 11598790090752000000) (β := -2434626443520000000)
      (γ := -44353470581960167249) (L := 9 * 10 ^ 14) hs_lo hs_hi (by norm_num) (by norm_num)
      (by norm_num) (le_refl _)).1
    dsimp only [rem10]; linarith only [h]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private lemma pair_quad_strict_pos {A B C x : ℝ} (hC : 0 < C)
    (hdisc : B ^ 2 < 4 * A * C) : 0 < A + B * x + C * x ^ 2 := by
  have hsq : 0 ≤ (2 * C * x + B) ^ 2 := sq_nonneg _
  have hid : 4 * C * (A + B * x + C * x ^ 2) = (2 * C * x + B) ^ 2 + (4 * A * C - B ^ 2) := by
    ring
  have hpos : 0 < 4 * C * (A + B * x + C * x ^ 2) := by linarith only [hsq, hdisc, hid]
  exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos


/-- Pure real-algebraic two-square positivity contradiction for the eliminated Appendix C `n = 5`
polynomial system (`CC26_4.tex:1408-1438`): no real `(a, c)` satisfies the eliminated equations
along the unique positive root `s ∈ (2.063286489, 2.063286490)` of `16 s^3 - 40 s^2 + 75 s - 125`.
-/
theorem n5_sos_contradiction {a c s : ℝ}
    (hminp' : 16 * s ^ 3 - 40 * s ^ 2 + 75 * s - 125 = 0)
    (hs_lo : 2063286489 / 10 ^ 9 < s) (hs_hi : s < 2063286490 / 10 ^ 9)
    (hc_eq :
      180 * (1277 * s ^ 2 - 934 * s + 3165) * c =
        (-9330 * s ^ 2 + 7060 * s - 22975) +
          (374400 * s ^ 2 - 274000 * s + 928750) * a +
          (117600 * s ^ 2 - 91000 * s + 293125) * a ^ 2 +
          (-684000 * s ^ 2 + 490000 * s - 1693750) * a ^ 3 +
          (1427040 * s ^ 2 - 924600 * s + 3432000) * a ^ 4)
    (hc2_eq :
      165 * (1277 * s ^ 2 - 934 * s + 3165) * c ^ 2 =
        (870 * s ^ 2 - 620 * s + 2075) +
          (-33600 * s ^ 2 + 26000 * s - 83750) * a +
          (478800 * s ^ 2 - 343000 * s + 1185625) * a ^ 2 +
          (1110000 * s ^ 2 - 800000 * s + 2750000) * a ^ 3 +
          (-2304720 * s ^ 2 + 1504500 * s - 5554500) * a ^ 4)
    (heq0 : (s + 1) * c ^ 3 - 4 * (4 * s + 5) * a ^ 4 = 0)
    (heq1 :
      110 * (s + 1) * (2 * s + 3) * c ^ 2 + 60 * (s + 1) * (2 * s + 3) * c +
        (10 * (s + 1) * (2 * s + 3) + 240 * (2 * s + 3) * (4 * s + 5) * a ^ 4 -
          (4 * s + 5) ^ 2 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1))) = 0) :
    False := by
  change minp5 s = 0 at hminp'
  set rC0 : ℝ := rC0_0 s + rC0_1 s * a + rC0_2 s * a ^ 2 + rC0_3 s * a ^ 3 + rC0_4 s * a ^ 4
  set rC2 : ℝ := rC2_0 s + rC2_1 s * a + rC2_2 s * a ^ 2 + rC2_3 s * a ^ 3 + rC2_4 s * a ^ 4
  change 180 * rC1 s * c = rC0 at hc_eq
  change 165 * rC1 s * c ^ 2 = rC2 at hc2_eq
  have hPA :
      pa0 s + pa1 s * a + pa2 s * a ^ 2 + pa3 s * a ^ 3 + pa4 s * a ^ 4 +
        pa5 s * a ^ 5 + pa6 s * a ^ 6 + pa7 s * a ^ 7 + pa8 s * a ^ 8 = 0 := by
    set k2 : ℝ := 110 * (s + 1) * (2 * s + 3)
    set k1 : ℝ := 60 * (s + 1) * (2 * s + 3)
    set d : ℝ := 4 * s + 5
    set k0 : ℝ :=
      10 * (s + 1) * (2 * s + 3) + 240 * (2 * s + 3) * d * a ^ 4 -
        d ^ 2 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1))
    have hPA_eq :
        k2 * rC0 ^ 2 + 180 * k1 * rC1 s * rC0 + 180 ^ 2 * k0 * rC1 s ^ 2 = 0 := by
      calc
        k2 * rC0 ^ 2 + 180 * k1 * rC1 s * rC0 + 180 ^ 2 * k0 * rC1 s ^ 2
          = k2 * (180 * rC1 s * c) ^ 2 + 180 * k1 * rC1 s * (180 * rC1 s * c) +
              180 ^ 2 * k0 * rC1 s ^ 2 := by rw [hc_eq]
        _ = (180 * rC1 s) ^ 2 * (k2 * c ^ 2 + k1 * c + k0) := by ring
        _ = 0 := by rw [heq1, mul_zero]
    have hsq := poly4_mul_poly4
      (rC0_0 s) (rC0_1 s) (rC0_2 s) (rC0_3 s) (rC0_4 s)
      (rC0_0 s) (rC0_1 s) (rC0_2 s) (rC0_3 s) (rC0_4 s) a
    have hk0_exp :
        k0 = (10 * (s + 1) * (2 * s + 3) - d ^ 2) + (-10 * d ^ 2) * a +
          (-35 * d ^ 2) * a ^ 2 + (-50 * d ^ 2) * a ^ 3 +
          (240 * (2 * s + 3) * d - 24 * d ^ 2) * a ^ 4 := by
      dsimp only [k0]; ring
    have hr2 :
        rC0 ^ 2 =
          rC0_0 s * rC0_0 s + (rC0_0 s * rC0_1 s + rC0_1 s * rC0_0 s) * a +
            (rC0_0 s * rC0_2 s + rC0_1 s * rC0_1 s + rC0_2 s * rC0_0 s) * a ^ 2 +
            (rC0_0 s * rC0_3 s + rC0_1 s * rC0_2 s + rC0_2 s * rC0_1 s + rC0_3 s * rC0_0 s) *
              a ^ 3 +
            (rC0_0 s * rC0_4 s + rC0_1 s * rC0_3 s + rC0_2 s * rC0_2 s + rC0_3 s * rC0_1 s +
              rC0_4 s * rC0_0 s) * a ^ 4 +
            (rC0_1 s * rC0_4 s + rC0_2 s * rC0_3 s + rC0_3 s * rC0_2 s + rC0_4 s * rC0_1 s) *
              a ^ 5 +
            (rC0_2 s * rC0_4 s + rC0_3 s * rC0_3 s + rC0_4 s * rC0_2 s) * a ^ 6 +
            (rC0_3 s * rC0_4 s + rC0_4 s * rC0_3 s) * a ^ 7 +
            rC0_4 s * rC0_4 s * a ^ 8 := by
      rw [sq]
      dsimp only [rC0]
      exact hsq
    rw [← hPA_eq, hr2, hk0_exp]
    dsimp only [pa0, pa1, pa2, pa3, pa4, pa5, pa6, pa7, pa8, rC0, k2, k1, d]
    ring
  have hPC :
      pc0 s + pc1 s * a + pc2 s * a ^ 2 + pc3 s * a ^ 3 + pc4 s * a ^ 4 +
        pc5 s * a ^ 5 + pc6 s * a ^ 6 + pc7 s * a ^ 7 + pc8 s * a ^ 8 = 0 := by
    have hPC_eq : 4 * (4 * s + 5) * a ^ 4 * (180 * 165 * rC1 s ^ 2) - (s + 1) * rC0 * rC2 = 0 := by
      calc
        4 * (4 * s + 5) * a ^ 4 * (180 * 165 * rC1 s ^ 2) - (s + 1) * rC0 * rC2
          = 4 * (4 * s + 5) * a ^ 4 * (180 * 165 * rC1 s ^ 2) -
              (s + 1) * (180 * rC1 s * c) * (165 * rC1 s * c ^ 2) := by rw [hc_eq, hc2_eq]
        _ = -(180 * 165 * rC1 s ^ 2) * ((s + 1) * c ^ 3 - 4 * (4 * s + 5) * a ^ 4) := by ring
        _ = 0 := by rw [heq0, mul_zero]
    have hmul := poly4_mul_poly4
      (rC0_0 s) (rC0_1 s) (rC0_2 s) (rC0_3 s) (rC0_4 s)
      (rC2_0 s) (rC2_1 s) (rC2_2 s) (rC2_3 s) (rC2_4 s) a
    rw [← hPC_eq, show (s + 1) * rC0 * rC2 = (s + 1) * (rC0 * rC2) by ring]
    dsimp only [rC0, rC2]
    rw [hmul]
    dsimp only [pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8]
    ring
  have hQ :
      12000 * (1 - 25 * a + 100 * a ^ 2) *
          (pc0 s + pc1 s * a + pc2 s * a ^ 2 + pc3 s * a ^ 3 + pc4 s * a ^ 4 +
            pc5 s * a ^ 5 + pc6 s * a ^ 6 + pc7 s * a ^ 7 + pc8 s * a ^ 8) -
        (pa0 s + pa1 s * a + pa2 s * a ^ 2 + pa3 s * a ^ 3 + pa4 s * a ^ 4 +
          pa5 s * a ^ 5 + pa6 s * a ^ 6 + pa7 s * a ^ 7 + pa8 s * a ^ 8) = 0 := by
    rw [hPC, hPA]; ring
  have hconv := quad_mul_poly8 1 (-25) 100
    (pc0 s) (pc1 s) (pc2 s) (pc3 s) (pc4 s) (pc5 s) (pc6 s) (pc7 s) (pc8 s) a
  have hQ_comb :
      (32 * (12000 * pc0 s - pa0 s)) +
        (32 * (12000 * (pc1 s + (-25) * pc0 s) - pa1 s)) * a +
        (32 * (12000 * (pc2 s + (-25) * pc1 s + 100 * pc0 s) - pa2 s)) * a ^ 2 +
        (32 * (12000 * (pc3 s + (-25) * pc2 s + 100 * pc1 s) - pa3 s)) * a ^ 3 +
        (32 * (12000 * (pc4 s + (-25) * pc3 s + 100 * pc2 s) - pa4 s)) * a ^ 4 +
        (32 * (12000 * (pc5 s + (-25) * pc4 s + 100 * pc3 s) - pa5 s)) * a ^ 5 +
        (32 * (12000 * (pc6 s + (-25) * pc5 s + 100 * pc4 s) - pa6 s)) * a ^ 6 +
        (32 * (12000 * (pc7 s + (-25) * pc6 s + 100 * pc5 s) - pa7 s)) * a ^ 7 +
        (32 * (12000 * (pc8 s + (-25) * pc7 s + 100 * pc6 s) - pa8 s)) * a ^ 8 +
        (32 * (12000 * ((-25) * pc8 s + 100 * pc7 s))) * a ^ 9 +
        (32 * (12000 * (100 * pc8 s))) * a ^ 10 = 0 := by
    have h32 :
        32 * (12000 * ((1 + (-25) * a + 100 * a ^ 2) *
            (pc0 s + pc1 s * a + pc2 s * a ^ 2 + pc3 s * a ^ 3 + pc4 s * a ^ 4 +
              pc5 s * a ^ 5 + pc6 s * a ^ 6 + pc7 s * a ^ 7 + pc8 s * a ^ 8)) -
          (pa0 s + pa1 s * a + pa2 s * a ^ 2 + pa3 s * a ^ 3 + pa4 s * a ^ 4 +
            pa5 s * a ^ 5 + pa6 s * a ^ 6 + pa7 s * a ^ 7 + pa8 s * a ^ 8)) = 0 := by
      linear_combination 32 * hQ
    rw [hconv] at h32
    linear_combination h32
  rw [coeff_id_0, coeff_id_1, coeff_id_2, coeff_id_3, coeff_id_4, coeff_id_5, coeff_id_6,
    coeff_id_7, coeff_id_8, coeff_id_9, coeff_id_10, hminp'] at hQ_comb
  have hr_zero :
      (4238061049025 - 235919787480040 * a + 8247132515990590 * a ^ 2 -
        163253017240054524 * a ^ 3 + 1575610408592376347 * a ^ 4 -
        6034618808302262402 * a ^ 5 + 1029212782762817571 * a ^ 6 +
        26039902040761982848 * a ^ 7 + 30326282343127255518 * a ^ 8 -
        105055547904608722806 * a ^ 9 + 87687753634760167249 * a ^ 10) +
        (rem0 s + rem1 s * a + rem2 s * a ^ 2 + rem3 s * a ^ 3 + rem4 s * a ^ 4 +
          rem5 s * a ^ 5 + rem6 s * a ^ 6 + rem7 s * a ^ 7 + rem8 s * a ^ 8 +
          rem9 s * a ^ 9 + rem10 s * a ^ 10) = 0 := by
    linear_combination hQ_comb / 125
  rw [← sos_sum_eq] at hr_zero
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := remC_bounds hs_lo hs_hi
  have hp0 : 0 < 10 ^ 9 + rem1 s * a + (9 * 10 ^ 10 / 2) * a ^ 2 := by
    have h1 := abs_lt.mp hb1
    exact pair_quad_strict_pos (by norm_num) (by nlinarith only [h1.1, h1.2])
  have hp1 : 0 < (9 * 10 ^ 10 / 2) + rem3 s * a + (9 * 10 ^ 11 / 2) * a ^ 2 := by
    have h3 := abs_lt.mp hb3
    exact pair_quad_strict_pos (by norm_num) (by nlinarith only [h3.1, h3.2])
  have hp2 : 0 < (9 * 10 ^ 11 / 2) + rem5 s * a + (9 * 10 ^ 12 / 2) * a ^ 2 := by
    have h5 := abs_lt.mp hb5
    exact pair_quad_strict_pos (by norm_num) (by nlinarith only [h5.1, h5.2])
  have hp3 : 0 < (9 * 10 ^ 12 / 2) + rem7 s * a + (9 * 10 ^ 13 / 2) * a ^ 2 := by
    have h7 := abs_lt.mp hb7
    exact pair_quad_strict_pos (by norm_num) (by nlinarith only [h7.1, h7.2])
  have hp4 : 0 < (9 * 10 ^ 13 / 2) + rem9 s * a + 9 * 10 ^ 14 * a ^ 2 := by
    have h9 := abs_lt.mp hb9
    exact pair_quad_strict_pos (by norm_num) (by nlinarith only [h9.1, h9.2])
  have hrem_pos :
      0 < rem0 s + rem1 s * a + rem2 s * a ^ 2 + rem3 s * a ^ 3 + rem4 s * a ^ 4 +
        rem5 s * a ^ 5 + rem6 s * a ^ 6 + rem7 s * a ^ 7 + rem8 s * a ^ 8 +
        rem9 s * a ^ 9 + rem10 s * a ^ 10 := by
    have hsplit :
        rem0 s + rem1 s * a + rem2 s * a ^ 2 + rem3 s * a ^ 3 + rem4 s * a ^ 4 +
          rem5 s * a ^ 5 + rem6 s * a ^ 6 + rem7 s * a ^ 7 + rem8 s * a ^ 8 +
          rem9 s * a ^ 9 + rem10 s * a ^ 10 =
          (rem0 s - 10 ^ 9) + (rem2 s - 9 * 10 ^ 10) * a ^ 2 +
            (rem4 s - 9 * 10 ^ 11) * a ^ 4 + (rem6 s - 9 * 10 ^ 12) * a ^ 6 +
            (rem8 s - 9 * 10 ^ 13) * a ^ 8 + (rem10 s - 9 * 10 ^ 14) * a ^ 10 +
            (10 ^ 9 + rem1 s * a + (9 * 10 ^ 10 / 2) * a ^ 2) +
            ((9 * 10 ^ 10 / 2) + rem3 s * a + (9 * 10 ^ 11 / 2) * a ^ 2) * a ^ 2 +
            ((9 * 10 ^ 11 / 2) + rem5 s * a + (9 * 10 ^ 12 / 2) * a ^ 2) * a ^ 4 +
            ((9 * 10 ^ 12 / 2) + rem7 s * a + (9 * 10 ^ 13 / 2) * a ^ 2) * a ^ 6 +
            ((9 * 10 ^ 13 / 2) + rem9 s * a + 9 * 10 ^ 14 * a ^ 2) * a ^ 8 := by
      ring
    rw [hsplit]
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have ha4 : 0 ≤ a ^ 4 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; exact sq_nonneg _
    have ha6 : 0 ≤ a ^ 6 := by rw [show a ^ 6 = a ^ 4 * a ^ 2 by ring]; exact mul_nonneg ha4 ha2
    have ha8 : 0 ≤ a ^ 8 := by rw [show a ^ 8 = (a ^ 4) ^ 2 by ring]; exact sq_nonneg _
    have ha10 : 0 ≤ a ^ 10 := by
      rw [show a ^ 10 = a ^ 8 * a ^ 2 by ring]; exact mul_nonneg ha8 ha2
    have t0 : 0 ≤ rem0 s - 10 ^ 9 := sub_nonneg.mpr hb0.le
    have t2 : 0 ≤ (rem2 s - 9 * 10 ^ 10) * a ^ 2 := mul_nonneg (sub_nonneg.mpr hb2.le) ha2
    have t4 : 0 ≤ (rem4 s - 9 * 10 ^ 11) * a ^ 4 := mul_nonneg (sub_nonneg.mpr hb4.le) ha4
    have t6 : 0 ≤ (rem6 s - 9 * 10 ^ 12) * a ^ 6 := mul_nonneg (sub_nonneg.mpr hb6.le) ha6
    have t8 : 0 ≤ (rem8 s - 9 * 10 ^ 13) * a ^ 8 := mul_nonneg (sub_nonneg.mpr hb8.le) ha8
    have t10 : 0 ≤ (rem10 s - 9 * 10 ^ 14) * a ^ 10 := mul_nonneg (sub_nonneg.mpr hb10.le) ha10
    have q1 : 0 ≤ ((9 * 10 ^ 10 / 2) + rem3 s * a + (9 * 10 ^ 11 / 2) * a ^ 2) * a ^ 2 :=
      mul_nonneg hp1.le ha2
    have q2 : 0 ≤ ((9 * 10 ^ 11 / 2) + rem5 s * a + (9 * 10 ^ 12 / 2) * a ^ 2) * a ^ 4 :=
      mul_nonneg hp2.le ha4
    have q3 : 0 ≤ ((9 * 10 ^ 12 / 2) + rem7 s * a + (9 * 10 ^ 13 / 2) * a ^ 2) * a ^ 6 :=
      mul_nonneg hp3.le ha6
    have q4 : 0 ≤ ((9 * 10 ^ 13 / 2) + rem9 s * a + 9 * 10 ^ 14 * a ^ 2) * a ^ 8 :=
      mul_nonneg hp4.le ha8
    linarith only [t0, t2, t4, t6, t8, t10, hp0, q1, q2, q3, q4]
  have hsos_nn :
      0 ≤ (286655 - 69936844 * a + 1150143561 * a ^ 2 - 3480448694 * a ^ 3 -
        5609440221 * a ^ 4 + 9364173943 * a ^ 5) ^ 2 +
        (2038600 - 48029112 * a + 95601384 * a ^ 2 + 2158461583 * a ^ 3 -
          8002719331 * a ^ 4) ^ 2 := by
    positivity
  linarith only [hr_zero, hrem_pos, hsos_nn]


end AltDiscriminantRefutationSOS

end Papers.arxiv_2606_23750
