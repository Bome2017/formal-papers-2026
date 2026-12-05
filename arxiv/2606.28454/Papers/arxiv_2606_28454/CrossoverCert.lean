module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2606_28454.ClosedForm
public import Papers.arxiv_2606_28454.Model
public import Papers.arxiv_2606_28454.Regimes

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Verified Equal-Aperture Crossover Certificate and Asymmetry Map

Formalization under standard Lean axioms of Theorem 2(d) (`thm:regions`(d), `eq:NFstar`) and
Corollary 1(b) (`cor:map`(b)) of Marouan Mizmizi and Sanzhar Yergaliev, *From Focusing to
Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO* (`arXiv:2606.28454v1`).

## Proof strategy

All numerical inequalities are verified in the Lean kernel under standard Lean axioms via integer
fixed-point interval arithmetic on the entire alternating power series of `focusingAmp`,
`Real.sinc`, `steeringPhi`, and $F(\sqrt{2\nu}) / \sqrt{2\nu}$:

1. **Alternating-series interval engine**: A pure-`ℕ` pair-stepping recurrence encloses partial
   sums and tails for any nonnegative alternating series whose terms decrease beyond `2 * K`.
2. **Equal-aperture crossover window (`[1.94698, 1.94742]`)**: Direct interval evaluation of the
   exact derivative of `focusingGain - steeringGain · 1` proves strict monotonicity throughout
   `[194698 / 100000, 194742 / 100000]`, while sign checks at `194718 / 100000` and
   `194720 / 100000` isolate the unique crossing `NFs` and bracket `focusingGain NFs` inside
   `(36615 / 100000, 36618 / 100000)` (`0.3662...`).
3. **Global sign separation on `(0, ∞)`**: Combined with the analytic small- and
   large-$N_{\mathrm{F}}$ theorems from `Regimes.lean` (covering `(0, 0.157]` and `[6.02, ∞)`), an
   adaptive partition of `[0.157, 1.94698]` (76 subintervals) and `[1.94742, 6.02]` (34
   subintervals) paired with the global Lipschitz bound `‖φ(b) - φ(a)‖ ≤ (π / 6) |b - a|`
   certifies that no other zeros exist.
4. **Asymmetry map (`cor:map`(b))**: Every positive crossing for $\rho \in [0.1, 1]$ lies in the
   explicit window $[0.157 / \sigma(\rho), 13.9 / \rho] \subseteq [157 / 5050, 139]$, and at
   $\rho = 19 / 100$ (in the $\rho \approx 0.20$ lobe-jump band) four certified alternating-sign
   points yield at least three distinct crossings.

## Main declarations

- `crossoverEqual`, `theorem_regions_part_d`: uniqueness, bounds, gain bracket, and global
  dominance regions for the equal-aperture crossover $N_{\mathrm{F}}^\star = 1.947\ldots$.
- `corollary_map_part_b_equal`: specialization of the operational boundary `crossoverNF 1`.
- `corollary_map_part_b_window`: explicit crossing window for every $\rho \in [1/10, 1]$.
- `corollary_map_part_b_multi_crossing`: certified existence of at least three distinct crossings
  at $\rho = 19 / 100$ (near $\rho \approx 0.20$).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Computable Fixed-Point Interval Arithmetic Engine -/

private def divCeil (a b : ℕ) : ℕ := (a + b - 1) / b

private def sqNatIv (S lo hi : ℕ) : ℕ × ℕ := (lo * lo / S, divCeil (hi * hi) S)

private def sqIntIv (S : ℕ) (lo hi : ℤ) : ℕ × ℕ :=
  if 0 ≤ lo then (lo.toNat * lo.toNat / S, divCeil (hi.toNat * hi.toNat) S)
  else if hi ≤ 0 then (hi.toNat * hi.toNat / S, divCeil ((-lo).toNat * (-lo).toNat) S)
  else let m := max (-lo).toNat hi.toNat; (0, divCeil (m * m) S)

private def mulRatIv (lo hi : ℤ) (num den : ℕ) : ℤ × ℤ :=
  (Int.fdiv (lo * (num : ℤ)) (den : ℤ), -Int.fdiv ((-hi) * (num : ℤ)) (den : ℤ))

private def piLo20 : ℕ := 314159265358979323846
private def piHi20 : ℕ := 314159265358979323847
private def piDen20 : ℕ := 10 ^ 20

private def piMulIv (S a b den : ℕ) : ℕ × ℕ :=
  (S * piLo20 * a / (piDen20 * den), divCeil (S * piHi20 * b) (piDen20 * den))

/-- Pure-`ℕ` pair-stepping alternating-series loop accumulating positive/negative sums. -/
private def altPairLoop (S t2Lo t2Hi shift : ℕ) (denom : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ × ℤ
  | 0, k, _uLo, uHi, pLo, pHi, nLo, nHi =>
      let tailHi := divCeil uHi (denom (2 * k))
      ((pLo : ℤ) - (nHi : ℤ), (pHi + tailHi : ℤ) - (nLo : ℤ))
  | r + 1, k, uLo, uHi, pLo, pHi, nLo, nHi =>
      let me := 2 * k
      let de := denom me
      let pLo1 := pLo + uLo / de
      let pHi1 := pHi + divCeil uHi de
      let f1 := (2 * me + shift) * (2 * me + shift + 1)
      let uLo1 := uLo * t2Lo / (S * f1)
      let uHi1 := divCeil (uHi * t2Hi) (S * f1)
      let mo := me + 1
      let do_ := denom mo
      let nLo1 := nLo + uLo1 / do_
      let nHi1 := nHi + divCeil uHi1 do_
      let f2 := (2 * mo + shift) * (2 * mo + shift + 1)
      let uLo2 := uLo1 * t2Lo / (S * f2)
      let uHi2 := divCeil (uHi1 * t2Hi) (S * f2)
      altPairLoop S t2Lo t2Hi shift denom r (k + 1) uLo2 uHi2 pLo1 pHi1 nLo1 nHi1

private def altSeriesIv (S K t2Lo t2Hi u0Lo u0Hi shift : ℕ) (denom : ℕ → ℕ) : ℤ × ℤ :=
  altPairLoop S t2Lo t2Hi shift denom K 0 u0Lo u0Hi 0 0 0 0

private def focusingAmpIv (S K a b den : ℕ) : ℤ × ℤ :=
  let (tLo, tHi) := piMulIv S a b (2 * den)
  let (t2Lo, t2Hi) := sqNatIv S tLo tHi
  altSeriesIv S K t2Lo t2Hi S S 2 (fun m ↦ 2 * m + 1)

private def sincHalfPiIv (S K a b den : ℕ) : ℤ × ℤ :=
  let (tLo, tHi) := piMulIv S a b (2 * den)
  let (t2Lo, t2Hi) := sqNatIv S tLo tHi
  altSeriesIv S K t2Lo t2Hi S S 2 (fun _ ↦ 1)

private def steeringPhiIv (S K a b den : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let (tLo, tHi) := piMulIv S a b den
  let (t2Lo, t2Hi) := sqNatIv S tLo tHi
  (altSeriesIv S K t2Lo t2Hi S S 1 (fun m ↦ (2 * m + 1) * (4 * m + 1)),
   altSeriesIv S K t2Lo t2Hi tLo tHi 2 (fun m ↦ (2 * m + 2) * (4 * m + 3)))

private def fresnelDivSqrtIv (S K a b den : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let (tLo, tHi) := piMulIv S a b den
  let (t2Lo, t2Hi) := sqNatIv S tLo tHi
  (altSeriesIv S K t2Lo t2Hi S S 1 (fun m ↦ 4 * m + 1),
   altSeriesIv S K t2Lo t2Hi tLo tHi 2 (fun m ↦ 4 * m + 3))

private def focusingGainIv (S K a b den : ℕ) : ℕ × ℕ :=
  let (lo, hi) := focusingAmpIv S K a b den; sqIntIv S lo hi

private def steeringGain1Iv (S K a b den : ℕ) : ℕ × ℕ :=
  let ((reLo, reHi), (imLo, imHi)) := steeringPhiIv S K a b den
  let (r2Lo, r2Hi) := sqIntIv S reLo reHi
  let (i2Lo, i2Hi) := sqIntIv S imLo imHi
  (r2Lo + i2Lo, r2Hi + i2Hi)

private def checkGridStep (isLeft : Bool) (S Kf Ks den a b : ℕ) : Bool :=
  let delta := divCeil (53 * S * (b - a)) (200 * den)
  if isLeft then
    let (faLo, _) := focusingAmpIv S Kf b b den
    let (_, sgAHi) := steeringGain1Iv S Ks a a den
    let (_, sgBHi) := steeringGain1Iv S Ks b b den
    decide ((delta : ℤ) < faLo) &&
      let d := (faLo - (delta : ℤ)).toNat
      decide (S * sgAHi < d * d) && decide (S * sgBHi < d * d)
  else
    let (_, faHi) := focusingAmpIv S Kf a a den
    let (sgALo, _) := steeringGain1Iv S Ks a a den
    let (sgBLo, _) := steeringGain1Iv S Ks b b den
    decide (0 ≤ faHi) &&
      let u := faHi.toNat + delta
      decide (u * u < S * sgALo) && decide (u * u < S * sgBLo)

/-- Unified grid checker (`isLeft = true` certifies `steeringGain · 1 < focusingGain`;
`false` certifies `focusingGain < steeringGain · 1`) using the global Lipschitz bound `53/100`. -/
private def checkGrid (isLeft : Bool) (S Kf Ks den : ℕ) : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest =>
      let focPt := if isLeft then b else a
      let (_, tf2Hi) := sqNatIv S 0 (piMulIv S focPt focPt (2 * den)).2
      let (_, ts2Hi) := sqNatIv S 0 (piMulIv S a b den).2
      decide (a ≤ b) &&
      decide (tf2Hi ≤ S * (4 * Kf + 2) * (4 * Kf + 3)) &&
      decide (ts2Hi ≤ S * (4 * Ks + 1) * (4 * Ks + 2)) &&
      checkGridStep isLeft S Kf Ks den a b && checkGrid isLeft S Kf Ks den (b :: rest)

private def asymPointBounds (S Kf Kp Km nfN nfD npN npD nmN nmD : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let (faLo, faHi) := focusingAmpIv S Kf nfN nfN nfD
  let (nfaLo, nfaHi) := mulRatIv faLo faHi nfN nfD
  let nfg := sqIntIv S nfaLo nfaHi
  let ((repLo, repHi), (nimpLo, nimpHi)) := steeringPhiIv S Kp npN npN npD
  let ((remLo, remHi), (nimmLo, nimmHi)) := steeringPhiIv S Km nmN nmN nmD
  let (preLo, preHi) := mulRatIv repLo repHi npN npD
  let (mreLo, mreHi) := mulRatIv remLo remHi nmN nmD
  let (pnimLo, pnimHi) := mulRatIv nimpLo nimpHi npN npD
  let (mnimLo, mnimHi) := mulRatIv nimmLo nimmHi nmN nmD
  let (r2Lo, r2Hi) := sqIntIv S (preLo - mreHi) (preHi - mreLo)
  let (i2Lo, i2Hi) := sqIntIv S (pnimLo - mnimHi) (pnimHi - mnimLo)
  (nfg, (r2Lo + i2Lo, r2Hi + i2Hi))

private def checkAsymPoint (S Kf Kp Km nfN nfD npN npD nmN nmD : ℕ) (wantPos : Bool) : Bool :=
  let (_, tf2Hi) := sqNatIv S 0 (piMulIv S nfN nfN (2 * nfD)).2
  let (_, tp2Hi) := sqNatIv S 0 (piMulIv S npN npN npD).2
  let (_, tm2Hi) := sqNatIv S 0 (piMulIv S nmN nmN nmD).2
  let ((nfgLo, nfgHi), (nsgLo, nsgHi)) := asymPointBounds S Kf Kp Km nfN nfD npN npD nmN nmD
  decide (tf2Hi ≤ S * (4 * Kf + 2) * (4 * Kf + 3)) &&
  decide (tp2Hi ≤ S * (4 * Kp + 1) * (4 * Kp + 2)) &&
  decide (tm2Hi ≤ S * (4 * Km + 1) * (4 * Km + 2)) &&
  if wantPos then decide (nsgHi < nfgLo) else decide (nfgHi < nsgLo)

private def checkDerivWindow : Bool :=
  let S : ℕ := 10 ^ 10
  let (_, tf2Hi) := sqNatIv S 0 (piMulIv S 194698 194742 (2 * 100000)).2
  let (_, ts2Hi) := sqNatIv S 0 (piMulIv S 194698 194742 100000).2
  let (faLo, faHi) := focusingAmpIv S 8 194698 194742 100000
  let (scLo, scHi) := sincHalfPiIv S 8 194698 194742 100000
  let ((reLo, reHi), (nimLo, nimHi)) := steeringPhiIv S 12 194698 194742 100000
  let ((qreLo, _), (qnimLo, _)) := fresnelDivSqrtIv S 12 194698 194742 100000
  decide (tf2Hi ≤ S * (4 * 8 + 2) * (4 * 8 + 3)) &&
  decide (ts2Hi ≤ S * (4 * 12 + 1) * (4 * 12 + 2)) &&
  decide (0 < faLo) && decide (0 < scLo) && decide (0 < reLo) &&
  decide (0 < nimLo) && decide (0 < qreLo) && decide (0 < qnimLo) &&
  decide (faHi * scHi + reHi * reHi + nimHi * nimHi <
    faLo * faLo + reLo * qreLo + nimLo * qnimLo)

private def checkWindowEndpoints : Bool :=
  let S : ℕ := 10 ^ 10
  let (_, tf2Hi) := sqNatIv S 0 (piMulIv S 194720 194720 (2 * 100000)).2
  let (_, ts2Hi) := sqNatIv S 0 (piMulIv S 194720 194720 100000).2
  let (fgLLo, fgLHi) := focusingGainIv S 8 194718 194718 100000
  let (_, sgLHi) := steeringGain1Iv S 12 194718 194718 100000
  let (fgRLo, fgRHi) := focusingGainIv S 8 194720 194720 100000
  let (sgRLo, _) := steeringGain1Iv S 12 194720 194720 100000
  decide (tf2Hi ≤ S * (4 * 8 + 2) * (4 * 8 + 3)) &&
  decide (ts2Hi ≤ S * (4 * 12 + 1) * (4 * 12 + 2)) &&
  decide (sgLHi < fgLLo) && decide (fgRHi < sgRLo) &&
  decide (36615 * S < 100000 * fgRLo) && decide (100000 * fgLHi < 36618 * S)

private def leftGridPts : List ℕ :=
  [15700, 16134, 16590, 17070, 17576, 18110, 18674, 19270, 19901, 20569, 21278, 22032, 22834,
   23689, 24601, 25576, 26619, 27737, 28938, 30230, 31621, 33122, 34745, 36502, 38408, 40478,
   42731, 45186, 47864, 50790, 53989, 57489, 61319, 65510, 70091, 75091, 80533, 86435, 92801,
   99621, 106861, 114459, 122321, 130319, 138292, 146059, 153436, 160255, 166388, 171758, 176344,
   180173, 183309, 185835, 187844, 189424, 190656, 191610, 192345, 192910, 193342, 193672, 193923,
   194114, 194259, 194370, 194454, 194518, 194566, 194603, 194631, 194652, 194668, 194680, 194689,
   194696, 194698]

private def rightGrid1Pts : List ℕ :=
  [194742, 194749, 194758, 194770, 194786, 194807, 194835, 194872, 194920, 194984, 195068, 195180,
   195328, 195524, 195784, 196129, 196588, 197200, 198018, 199117, 200603, 202628, 205418, 209319,
   214885, 223045, 235428, 254904, 285797, 331626, 350000]

private def rightGrid2Pts : List ℕ := [350000, 414293, 486719, 557007, 602000]

private theorem cert_derivWindow : checkDerivWindow = true := by decide
private theorem cert_windowEndpoints : checkWindowEndpoints = true := by decide
private theorem cert_leftGrid : checkGrid true (10 ^ 10) 8 12 100000 leftGridPts = true := by decide
private theorem cert_rightGrid1 :
    checkGrid false (10 ^ 11) 11 18 100000 rightGrid1Pts = true := by decide
private theorem cert_rightGrid2 :
    checkGrid false (10 ^ 13) 14 25 100000 rightGrid2Pts = true := by decide

private theorem cert_multi1 :
    checkAsymPoint (10 ^ 16) 14 34 20 9 2 (9 * 14161) (2 * 7600) (9 * 6561) (2 * 7600) true =
      true := by decide
private theorem cert_multi2 :
    checkAsymPoint (10 ^ 16) 14 36 20 24 5 (24 * 14161) (5 * 7600) (24 * 6561) (5 * 7600) false =
      true := by decide
private theorem cert_multi3 :
    checkAsymPoint (10 ^ 16) 16 40 22 11 2 (11 * 14161) (2 * 7600) (11 * 6561) (2 * 7600) true =
      true := by decide
private theorem cert_multi4 :
    checkAsymPoint (10 ^ 16) 18 45 24 31 5 (31 * 14161) (5 * 7600) (31 * 6561) (5 * 7600) false =
      true := by decide

/-! ### Part 2: Soundness of Fixed-Point Interval Arithmetic -/

noncomputable section

private theorem nat_div_le_div_real {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

private theorem div_le_divCeil_real {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : ℕ) : ℝ) := by
  refine (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr ?_
  have h : a ≤ divCeil a b * b := by
    dsimp only [divCeil]
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h

private theorem int_toNat_cast_real {z : ℤ} (hz : 0 ≤ z) : (z.toNat : ℝ) = (z : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]

private theorem sqNatIv_sound {S lo hi : ℕ} (hS : 0 < S) {x : ℝ}
    (hlo : (lo : ℝ) ≤ (S : ℝ) * x) (hhi : (S : ℝ) * x ≤ (hi : ℝ)) :
    ((sqNatIv S lo hi).1 : ℝ) ≤ (S : ℝ) * x ^ 2 ∧
      (S : ℝ) * x ^ 2 ≤ ((sqNatIv S lo hi).2 : ℝ) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hx0 : 0 ≤ x := by nlinarith [Nat.cast_nonneg (α := ℝ) lo]
  have hsq_lo : ((lo * lo : ℕ) : ℝ) ≤ (S : ℝ) ^ 2 * x ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) lo]
  have hsq_hi : (S : ℝ) ^ 2 * x ^ 2 ≤ ((hi * hi : ℕ) : ℝ) := by push_cast; nlinarith
  dsimp only [sqNatIv]
  exact ⟨(nat_div_le_div_real hS).trans ((div_le_iff₀ hSr).mpr (by linarith)),
    ((le_div_iff₀ hSr).mpr (by linarith)).trans (div_le_divCeil_real hS)⟩

private theorem sqIntIv_sound {S : ℕ} (hS : 0 < S) {lo hi : ℤ} {x : ℝ}
    (hlo : (lo : ℝ) ≤ (S : ℝ) * x) (hhi : (S : ℝ) * x ≤ (hi : ℝ)) :
    ((sqIntIv S lo hi).1 : ℝ) ≤ (S : ℝ) * x ^ 2 ∧
      (S : ℝ) * x ^ 2 ≤ ((sqIntIv S lo hi).2 : ℝ) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  dsimp only [sqIntIv]
  split_ifs with h1 h2
  · have hhi0 : 0 ≤ hi := by
      exact_mod_cast (show (0 : ℝ) ≤ (lo : ℝ) by exact_mod_cast h1).trans (hlo.trans hhi)
    exact sqNatIv_sound hS (by rw [int_toNat_cast_real h1]; exact hlo)
      (by rw [int_toNat_cast_real hhi0]; exact hhi)
  · have hlo0 : 0 ≤ -lo := by
      have hlo_r : (lo : ℝ) ≤ (0 : ℤ) := (hlo.trans hhi).trans (Int.cast_le.mpr h2)
      have hlo_z : lo ≤ 0 := Int.cast_le.mp hlo_r
      omega
    have hhi_nn : 0 ≤ -hi := by omega
    have hsq := sqNatIv_sound hS (x := -x)
      (by rw [int_toNat_cast_real hhi_nn]; push_cast; linarith)
      (by rw [int_toNat_cast_real hlo0]; push_cast; linarith)
    have hneg_hi : hi.toNat = 0 := by omega
    exact ⟨by simp only [hneg_hi, mul_zero, Nat.zero_div, Nat.cast_zero]; positivity,
      by simpa [sqNatIv, neg_sq] using hsq.2⟩
  · push Not at h1 h2
    have hlo_nn : 0 ≤ -lo := by omega
    have hhi_nn : 0 ≤ hi := by omega
    set m : ℕ := max (-lo).toNat hi.toNat
    have habs : (S : ℝ) * |x| ≤ (m : ℝ) := by
      rw [← abs_of_pos hSr, ← abs_mul, abs_le]
      have hm1 : ((-lo).toNat : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left _ _
      have hm2 : (hi.toNat : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
      rw [int_toNat_cast_real hlo_nn] at hm1; rw [int_toNat_cast_real hhi_nn] at hm2
      push_cast at hm1; exact ⟨by linarith, by linarith⟩
    have hsq := sqNatIv_sound hS (lo := 0) (hi := m) (x := |x|)
      (by simp only [Nat.cast_zero]; positivity) habs
    exact ⟨by simp only [Nat.cast_zero]; positivity, by simpa [sqNatIv, sq_abs] using hsq.2⟩

private theorem mulRatIv_sound {lo hi : ℤ} {num den : ℕ} (hden : 0 < den) {y : ℝ}
    (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ (hi : ℝ)) :
    ((mulRatIv lo hi num den).1 : ℝ) ≤ y * ((num : ℝ) / (den : ℝ)) ∧
      y * ((num : ℝ) / (den : ℝ)) ≤ ((mulRatIv lo hi num den).2 : ℝ) := by
  have hd_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnum_nn : (0 : ℝ) ≤ (num : ℝ) := Nat.cast_nonneg num
  have hfdiv_le : ∀ z : ℤ, (Int.fdiv z (den : ℤ) : ℝ) * (den : ℝ) ≤ (z : ℝ) := fun z ↦ by
    have h1 : Int.fdiv z (den : ℤ) * (den : ℤ) ≤ z := by
      have h2 := Int.mul_fdiv_add_fmod z (den : ℤ)
      have h3 := Int.fmod_nonneg_of_pos z (Int.natCast_pos.mpr hden)
      linarith
    exact_mod_cast h1
  dsimp only [mulRatIv]
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hd_pos]
    exact (hfdiv_le (lo * (num : ℤ))).trans (by push_cast; nlinarith)
  · rw [Int.cast_neg, ← mul_div_assoc, div_le_iff₀ hd_pos]
    have h := hfdiv_le ((-hi) * (num : ℤ)); push_cast at h; nlinarith

private theorem piMulIv_sound {S a b den : ℕ} (hS : 0 < S) (hden : 0 < den) {x : ℝ}
    (ha : (a : ℝ) / (den : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (den : ℝ)) :
    ((piMulIv S a b den).1 : ℝ) ≤ (S : ℝ) * (Real.pi * x) ∧
      (S : ℝ) * (Real.pi * x) ≤ ((piMulIv S a b den).2 : ℝ) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hpd_pos : 0 < piDen20 * den := by dsimp only [piDen20]; positivity
  have hpi_lo : (piLo20 : ℝ) / (piDen20 : ℝ) ≤ Real.pi := by
    dsimp only [piLo20, piDen20]; linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi ≤ (piHi20 : ℝ) / (piDen20 : ℝ) := by
    dsimp only [piHi20, piDen20]; linarith [Real.pi_lt_d20]
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg a) hdenr.le).trans ha
  dsimp only [piMulIv]
  refine ⟨(nat_div_le_div_real hpd_pos).trans ?_, le_trans ?_ (div_le_divCeil_real hpd_pos)⟩
  · push_cast
    rw [show (S : ℝ) * (piLo20 : ℝ) * (a : ℝ) / ((piDen20 : ℝ) * (den : ℝ)) =
        (S : ℝ) * (((piLo20 : ℝ) / (piDen20 : ℝ)) * ((a : ℝ) / (den : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hpi_lo ha (div_nonneg (Nat.cast_nonneg a) hdenr.le) Real.pi_pos.le) hSr.le
  · push_cast
    rw [show (S : ℝ) * (piHi20 : ℝ) * (b : ℝ) / ((piDen20 : ℝ) * (den : ℝ)) =
        (S : ℝ) * (((piHi20 : ℝ) / (piDen20 : ℝ)) * ((b : ℝ) / (den : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hpi_hi hb hx0 (div_nonneg (Nat.cast_nonneg piHi20) (Nat.cast_nonneg piDen20)))
      hSr.le

/-! ### Part 3: Alternating-Series Tail Bounds and Soundness of `altSeriesIv` -/

private theorem alt_tail_bounds {a : ℕ → ℝ} {V : ℝ} {N : ℕ}
    (hsum : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * a m) V)
    (hanti : ∀ m ≥ N, a (m + 1) ≤ a m) (hN : Even N) :
    ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * a m ≤ V ∧
      V ≤ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * a m + a N := by
  set P := ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * a m
  have hshift : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a (j + N)) (V - P) := by
    have h1 := (hasSum_nat_add_iff N).mpr (by
      simpa [sub_add_cancel] using hsum : HasSum (fun m ↦ (-1 : ℝ) ^ m * a m) ((V - P) + P))
    obtain ⟨K, rfl⟩ := hN
    refine h1.congr_fun fun j ↦ ?_
    rw [pow_add, show (-1 : ℝ) ^ (K + K) = 1 by rw [← two_mul, pow_mul]; norm_num, mul_one]
  have hpair_ge : ∀ r : ℕ, 0 ≤ ∑ j ∈ Finset.range (2 * r), (-1 : ℝ) ^ j * a (j + N) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        show (-1 : ℝ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num,
        show (-1 : ℝ) ^ (2 * r + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
        show 2 * r + 1 + N = (2 * r + N) + 1 by omega]
      linarith [hanti (2 * r + N) (by omega)]
  have hpair_le : ∀ r : ℕ,
      ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * a (j + N) ≤ a N := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ,
        show (-1 : ℝ) ^ (2 * r + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
        show (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num,
        show 2 * r + 1 + 1 + N = (2 * r + 1 + N) + 1 by omega]
      linarith [hanti (2 * r + 1 + N) (by omega)]
  have hlo : 0 ≤ V - P := ge_of_tendsto (hshift.tendsto_sum_nat.comp
    (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun r hr ↦ by omega⟩))
    (Eventually.of_forall hpair_ge)
  have hhi : V - P ≤ a N := le_of_tendsto (hshift.tendsto_sum_nat.comp
    (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun r hr ↦ by omega⟩))
    (Eventually.of_forall hpair_le)
  exact ⟨by linarith, by linarith⟩

private theorem altPairLoop_sound {S t2Lo t2Hi shift : ℕ} {denom : ℕ → ℕ}
    (hS : 0 < S) (hshift : 0 < shift) (hdenom_pos : ∀ m, 0 < denom m)
    {t : ℝ} (ht2_lo : (t2Lo : ℝ) ≤ (S : ℝ) * t ^ 2) (ht2_hi : (S : ℝ) * t ^ 2 ≤ (t2Hi : ℝ))
    {u : ℕ → ℝ} (hu_nn : ∀ m, 0 ≤ u m)
    (hu_rec : ∀ m, u (m + 1) = u m * t ^ 2 / (((2 * m + shift) * (2 * m + shift + 1) : ℕ) : ℝ))
    {V : ℝ} (hsum : HasSum (fun m ↦ (-1 : ℝ) ^ m * (u m / (denom m : ℝ))) V)
    (r k uLo uHi pLo pHi nLo nHi : ℕ)
    (htail_anti : ∀ m ≥ 2 * (k + r), u (m + 1) / (denom (m + 1) : ℝ) ≤ u m / (denom m : ℝ))
    (hu_lo : (uLo : ℝ) ≤ (S : ℝ) * u (2 * k)) (hu_hi : (S : ℝ) * u (2 * k) ≤ (uHi : ℝ))
    (hsum_lo : (pLo : ℝ) - (nHi : ℝ) ≤
      (S : ℝ) * ∑ m ∈ Finset.range (2 * k), (-1 : ℝ) ^ m * (u m / (denom m : ℝ)))
    (hsum_hi : (S : ℝ) * ∑ m ∈ Finset.range (2 * k), (-1 : ℝ) ^ m * (u m / (denom m : ℝ)) ≤
      (pHi : ℝ) - (nLo : ℝ)) :
    ((altPairLoop S t2Lo t2Hi shift denom r k uLo uHi pLo pHi nLo nHi).1 : ℝ) ≤ (S : ℝ) * V ∧
      (S : ℝ) * V ≤
        ((altPairLoop S t2Lo t2Hi shift denom r k uLo uHi pLo pHi nLo nHi).2 : ℝ) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  induction r generalizing k uLo uHi pLo pHi nLo nHi with
  | zero =>
    dsimp only [altPairLoop]
    have htail := alt_tail_bounds (N := 2 * k) hsum (by simpa using htail_anti) (even_two_mul k)
    have hdiv_hi : (S : ℝ) * (u (2 * k) / (denom (2 * k) : ℝ)) ≤
        ((divCeil uHi (denom (2 * k)) : ℕ) : ℝ) := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hu_hi (Nat.cast_nonneg _)).trans
        (div_le_divCeil_real (hdenom_pos (2 * k)))
    have h2 : (S : ℝ) * V ≤
        (S : ℝ) * ∑ m ∈ Finset.range (2 * k), (-1 : ℝ) ^ m * (u m / (denom m : ℝ)) +
          (S : ℝ) * (u (2 * k) / (denom (2 * k) : ℝ)) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left htail.2 hSr.le
    exact ⟨by push_cast; exact hsum_lo.trans (mul_le_mul_of_nonneg_left htail.1 hSr.le),
      by push_cast; linarith⟩
  | succ r ih =>
    have step_u : ∀ (m cLo cHi : ℕ),
        (cLo : ℝ) ≤ (S : ℝ) * u m → (S : ℝ) * u m ≤ (cHi : ℝ) →
        ((cLo * t2Lo / (S * ((2 * m + shift) * (2 * m + shift + 1))) : ℕ) : ℝ) ≤
          (S : ℝ) * u (m + 1) ∧
        (S : ℝ) * u (m + 1) ≤
          ((divCeil (cHi * t2Hi) (S * ((2 * m + shift) * (2 * m + shift + 1))) : ℕ) : ℝ) := by
      intro m cLo cHi hcLo hcHi
      set f := (2 * m + shift) * (2 * m + shift + 1)
      have hf_pos : 0 < f := by positivity
      have hSf_pos : 0 < S * f := Nat.mul_pos hS hf_pos
      have hrew : (S : ℝ) * u (m + 1) =
          ((S : ℝ) * u m) * ((S : ℝ) * t ^ 2) / ((S * f : ℕ) : ℝ) := by
        rw [hu_rec m]; push_cast [f]; field_simp [hSr.ne', (Nat.cast_pos.mpr hf_pos).ne']
      rw [hrew]
      refine ⟨(nat_div_le_div_real hSf_pos).trans
          (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)),
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans (div_le_divCeil_real hSf_pos)⟩
      · push_cast
        exact mul_le_mul hcLo ht2_lo (Nat.cast_nonneg _) (mul_nonneg hSr.le (hu_nn m))
      · push_cast
        exact mul_le_mul hcHi ht2_hi (mul_nonneg hSr.le (sq_nonneg t)) (Nat.cast_nonneg _)
    have ha_b : ∀ (m cLo cHi : ℕ),
        (cLo : ℝ) ≤ (S : ℝ) * u m → (S : ℝ) * u m ≤ (cHi : ℝ) →
        ((cLo / denom m : ℕ) : ℝ) ≤ (S : ℝ) * (u m / (denom m : ℝ)) ∧
        (S : ℝ) * (u m / (denom m : ℝ)) ≤ ((divCeil cHi (denom m) : ℕ) : ℝ) := by
      intro m cLo cHi hcLo hcHi
      rw [← mul_div_assoc]
      exact ⟨(nat_div_le_div_real (hdenom_pos m)).trans
          (div_le_div_of_nonneg_right hcLo (Nat.cast_nonneg _)),
        (div_le_div_of_nonneg_right hcHi (Nat.cast_nonneg _)).trans
          (div_le_divCeil_real (hdenom_pos m))⟩
    have hae := ha_b (2 * k) uLo uHi hu_lo hu_hi
    have hu1 := step_u (2 * k) uLo uHi hu_lo hu_hi
    have hao := ha_b (2 * k + 1) _ _ hu1.1 hu1.2
    have hu2 := step_u (2 * k + 1) _ _ hu1.1 hu1.2
    have hsum_step : (S : ℝ) *
        ∑ m ∈ Finset.range (2 * (k + 1)), (-1 : ℝ) ^ m * (u m / (denom m : ℝ)) =
        (S : ℝ) * ∑ m ∈ Finset.range (2 * k), (-1 : ℝ) ^ m * (u m / (denom m : ℝ)) +
          (S : ℝ) * (u (2 * k) / (denom (2 * k) : ℝ)) -
          (S : ℝ) * (u (2 * k + 1) / (denom (2 * k + 1) : ℝ)) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num,
        show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; ring
    dsimp only [altPairLoop]
    refine ih (k + 1) _ _ _ _ _ _ (fun m hm ↦ htail_anti m (by omega))
      (by simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using hu2.1)
      (by simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using hu2.2)
      (by rw [hsum_step]; push_cast; linarith [hae.1, hao.2])
      (by rw [hsum_step]; push_cast; linarith [hae.2, hao.1])

private theorem altSeriesIv_sound {S K t2Lo t2Hi u0Lo u0Hi shift : ℕ} {denom : ℕ → ℕ}
    (hS : 0 < S) (hshift : 0 < shift) (hdenom_pos : ∀ m, 0 < denom m)
    (hdenom_mono : ∀ m, denom m ≤ denom (m + 1))
    {t : ℝ} (ht2_lo : (t2Lo : ℝ) ≤ (S : ℝ) * t ^ 2) (ht2_hi : (S : ℝ) * t ^ 2 ≤ (t2Hi : ℝ))
    (htail : t2Hi ≤ S * (4 * K + shift) * (4 * K + shift + 1))
    {u : ℕ → ℝ} (hu_nn : ∀ m, 0 ≤ u m)
    (hu_rec : ∀ m, u (m + 1) = u m * t ^ 2 / (((2 * m + shift) * (2 * m + shift + 1) : ℕ) : ℝ))
    (hu0_lo : (u0Lo : ℝ) ≤ (S : ℝ) * u 0) (hu0_hi : (S : ℝ) * u 0 ≤ (u0Hi : ℝ))
    {V : ℝ} (hsum : HasSum (fun m ↦ (-1 : ℝ) ^ m * (u m / (denom m : ℝ))) V) :
    ((altSeriesIv S K t2Lo t2Hi u0Lo u0Hi shift denom).1 : ℝ) ≤ (S : ℝ) * V ∧
      (S : ℝ) * V ≤ ((altSeriesIv S K t2Lo t2Hi u0Lo u0Hi shift denom).2 : ℝ) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  refine altPairLoop_sound hS hshift hdenom_pos ht2_lo ht2_hi hu_nn hu_rec hsum
    K 0 u0Lo u0Hi 0 0 0 0 ?_ hu0_lo hu0_hi (by simp) (by simp)
  intro m hm
  have hfac_ge : (4 * K + shift) * (4 * K + shift + 1) ≤ (2 * m + shift) * (2 * m + shift + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hnat : t2Hi ≤ S * ((2 * m + shift) * (2 * m + shift + 1)) := by
    have h1 : S * (4 * K + shift) * (4 * K + shift + 1) =
        S * ((4 * K + shift) * (4 * K + shift + 1)) := Nat.mul_assoc _ _ _
    exact htail.trans (h1 ▸ Nat.mul_le_mul_left S hfac_ge)
  have ht2_le : t ^ 2 ≤ (((2 * m + shift) * (2 * m + shift + 1) : ℕ) : ℝ) :=
    le_of_mul_le_mul_left (ht2_hi.trans (by exact_mod_cast hnat)) hSr
  have hu_le : u (m + 1) ≤ u m := by
    rw [hu_rec m]
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left ht2_le (hu_nn m))
  exact div_le_div₀ (hu_nn m) hu_le (Nat.cast_pos.mpr (hdenom_pos m))
    (Nat.cast_le.mpr (hdenom_mono m))

/-! ### Part 4: Series Enclosures for `focusingAmp`, `sinc`, `steeringPhi`, and `F / √` -/

private theorem hasSum_sinc_series (x : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (x ^ (2 * m) / ((2 * m + 1).factorial : ℝ)))
      (Real.sinc x) := by
  by_cases hx : x = 0
  · subst hx; rw [Real.sinc_zero]
    convert hasSum_single (0 : ℕ) (f := fun m : ℕ ↦
      (-1 : ℝ) ^ m * ((0 : ℝ) ^ (2 * m) / ((2 * m + 1).factorial : ℝ))) fun m hm ↦ by
      rw [zero_pow (by omega : 2 * m ≠ 0), zero_div, mul_zero]
    simp
  · rw [Real.sinc_of_ne_zero hx]
    exact ((Real.hasSum_sin x).div_const x).congr_fun fun m ↦ by rw [pow_succ]; field_simp [hx]

private theorem hasSum_fresnelDivSqrt {ν : ℝ} (hν : 0 < ν) :
    HasSum
      (fun k : ℕ ↦
        (-Complex.I * ((Real.pi * ν : ℝ) : ℂ)) ^ k /
          ((k.factorial : ℂ) * ((2 * k + 1 : ℕ) : ℂ)))
      (fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)) := by
  set z := Real.sqrt (2 * ν)
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos two_pos hν)
  have hrep : fresnelF z / (z : ℂ) =
      ∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ Complex.exp (-Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ)))
      (a := (0 : ℝ)) (b := 1) hz.ne'
    rw [mul_zero, mul_one, Complex.real_smul, ← fresnelF_eq_integral] at hcomp
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hz.ne'), mul_comm _ (z : ℂ)]; symm
    calc (z : ℂ) * ∫ u in (0 : ℝ)..1,
            Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ))
        = (z : ℂ) * ∫ u in (0 : ℝ)..1,
            Complex.exp (-Complex.I * ((Real.pi / 2 * (z * u) ^ 2 : ℝ) : ℂ)) := by
          congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
          congr 3; rw [mul_pow, Real.sq_sqrt (mul_pos two_pos hν).le]; ring
      _ = fresnelF z := by
          rw [hcomp, ← mul_assoc, show (z : ℂ) * ((z⁻¹ : ℝ) : ℂ) = 1 by
            exact_mod_cast mul_inv_cancel₀ hz.ne', one_mul]
  rw [hrep]
  let w : ℂ := -Complex.I * ((Real.pi * ν : ℝ) : ℂ)
  let F : ℕ → ℝ → ℂ := fun k u ↦ (w * ((u ^ 2 : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ ‖w‖ ^ k / (k.factorial : ℝ))
    (fun k ↦ (by dsimp only [F]; fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k ↦ by
      filter_upwards with u hu
      rw [uIoc_of_le zero_le_one] at hu; dsimp only [F]
      have hu2 : ‖((u ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg u)]; nlinarith [hu.1, hu.2]
      rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hu2 (norm_nonneg w)).trans_eq
          (mul_one _)) k) (Nat.cast_nonneg _))
    (by filter_upwards with _ _; exact Real.summable_pow_div_factorial ‖w‖)
    (intervalIntegrable_const (μ := volume))
    (by
      filter_upwards with u _
      have hexp : HasSum (fun k : ℕ ↦ (w * ((u ^ 2 : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))
          (Complex.exp (w * ((u ^ 2 : ℝ) : ℂ))) := by
        rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
      rwa [show Complex.exp (w * ((u ^ 2 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) by
        congr 1; dsimp only [w]; push_cast; ring] at hexp)
  refine hdom.congr_fun fun k ↦ ?_
  have hint : ∫ u in (0 : ℝ)..1, (u : ℝ) ^ (2 * k) = 1 / ((2 * k + 1 : ℕ) : ℝ) := by
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring
  simp_rw [show ∀ u : ℝ, F k u = (w ^ k / (k.factorial : ℂ)) * (((u ^ (2 * k) : ℝ) : ℂ)) from
      fun u ↦ by dsimp only [F]; rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul]; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hint]
  dsimp only [w]; push_cast; rw [mul_one_div, div_div]

private theorem hasSum_fresnelDivSqrt_re_im {ν : ℝ} (hν : 0 < ν) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℝ) ^ m * ((Real.pi * ν) ^ (2 * m) / ((2 * m).factorial : ℝ) / ((4 * m + 1 : ℕ) : ℝ)))
      (fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)).re ∧
    HasSum
      (fun m : ℕ ↦
        (-1 : ℝ) ^ m *
          ((Real.pi * ν) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) / ((4 * m + 3 : ℕ) : ℝ)))
      (-(fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)).im) := by
  have heven : ∀ m : ℕ, (-Complex.I * ((Real.pi * ν : ℝ) : ℂ)) ^ (2 * m) /
      (((2 * m).factorial : ℂ) * ((2 * (2 * m) + 1 : ℕ) : ℂ)) =
      ((((-1 : ℝ) ^ m * ((Real.pi * ν) ^ (2 * m) / ((2 * m).factorial : ℝ) /
        ((4 * m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := fun m ↦ by
    rw [mul_pow, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp, div_div]; push_cast; ring
  have hodd : ∀ m : ℕ, (-Complex.I * ((Real.pi * ν : ℝ) : ℂ)) ^ (2 * m + 1) /
      (((2 * m + 1).factorial : ℂ) * ((2 * (2 * m + 1) + 1 : ℕ) : ℂ)) =
      Complex.I * (((-((-1 : ℝ) ^ m * ((Real.pi * ν) ^ (2 * m + 1) /
        ((2 * m + 1).factorial : ℝ) / ((4 * m + 3 : ℕ) : ℝ))) : ℝ) : ℂ)) := fun m ↦ by
    rw [mul_pow, pow_succ, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp, div_div]
    push_cast; ring
  constructor
  · have hf := Complex.reCLM.hasSum (hasSum_fresnelDivSqrt hν)
    simp only [Complex.reCLM_apply] at hf
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
    rw [← hinj.hasSum_iff (fun k hk ↦ by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · exact (hk ⟨m, rfl⟩).elim
        · rw [hodd, Complex.I_mul_re, Complex.ofReal_im, neg_zero])] at hf
    exact hf.congr_fun fun m ↦ by simp only [Function.comp_apply, heven, Complex.ofReal_re]
  · have hf := (Complex.imCLM.hasSum (hasSum_fresnelDivSqrt hν)).neg
    simp only [Complex.imCLM_apply] at hf
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
    rw [← hinj.hasSum_iff (fun k hk ↦ by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · rw [heven, Complex.ofReal_im, neg_zero]
        · exact (hk ⟨m, rfl⟩).elim)] at hf
    exact hf.congr_fun fun m ↦ by
      simp only [Function.comp_apply, hodd, Complex.I_mul_im, Complex.ofReal_re, neg_neg]

private theorem u_fac_rec (t : ℝ) {s : ℕ} (hs : 0 < s) (m : ℕ) :
    t ^ (2 * (m + 1) + (s - 1)) / ((2 * (m + 1) + (s - 1)).factorial : ℝ) =
      (t ^ (2 * m + (s - 1)) / ((2 * m + (s - 1)).factorial : ℝ)) * t ^ 2 /
        (((2 * m + s) * (2 * m + s + 1) : ℕ) : ℝ) := by
  have hfac : ((2 * (m + 1) + (s - 1)).factorial : ℝ) =
      (((2 * m + s) * (2 * m + s + 1) : ℕ) : ℝ) * ((2 * m + (s - 1)).factorial : ℝ) := by
    rw [show 2 * (m + 1) + (s - 1) = (2 * m + s) + 1 by omega, Nat.factorial_succ,
      show 2 * m + s = (2 * m + (s - 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [hfac, show 2 * (m + 1) + (s - 1) = (2 * m + (s - 1)) + 2 by omega, pow_add]; ring

private theorem u_odd_fac_rec (t : ℝ) (m : ℕ) :
    t ^ (2 * (m + 1)) / ((2 * (m + 1) + 1).factorial : ℝ) =
      (t ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) * t ^ 2 /
        (((2 * m + 2) * (2 * m + 2 + 1) : ℕ) : ℝ) := by
  have hfac : ((2 * (m + 1) + 1).factorial : ℝ) =
      (((2 * m + 2) * (2 * m + 2 + 1) : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [hfac, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring

private theorem focusingAmpIv_sound {S K a b den : ℕ} (hS : 0 < S) (hden : 0 < den)
    (htail : (sqNatIv S 0 (piMulIv S a b (2 * den)).2).2 ≤ S * (4 * K + 2) * (4 * K + 3))
    {x : ℝ} (ha : (a : ℝ) / (den : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (den : ℝ)) :
    ((focusingAmpIv S K a b den).1 : ℝ) ≤ (S : ℝ) * focusingAmp x ∧
      (S : ℝ) * focusingAmp x ≤ ((focusingAmpIv S K a b den).2 : ℝ) := by
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg den)).trans ha
  have ht := piMulIv_sound hS (Nat.mul_pos two_pos hden) (x := x / 2)
    (by push_cast; rw [div_mul_eq_div_div_swap]; exact div_le_div_of_nonneg_right ha zero_le_two)
    (by push_cast; rw [div_mul_eq_div_div_swap]; exact div_le_div_of_nonneg_right hb zero_le_two)
  rw [show Real.pi * (x / 2) = Real.pi * x / 2 by ring] at ht
  have ht2 := sqNatIv_sound hS ht.1 ht.2
  dsimp only [focusingAmpIv]
  exact altSeriesIv_sound hS two_pos (fun m ↦ by omega) (fun m ↦ by omega) ht2.1 ht2.2
    (by simpa [sqNatIv] using htail)
    (u := fun m ↦ (Real.pi * x / 2) ^ (2 * m) / ((2 * m + 1).factorial : ℝ))
    (fun m ↦ by positivity) (u_odd_fac_rec _) (by simp) (by simp)
    ((hasSum_focusingAmp x).congr_fun fun m ↦ by rw [div_div]; ring)

private theorem sincHalfPiIv_sound {S K a b den : ℕ} (hS : 0 < S) (hden : 0 < den)
    (htail : (sqNatIv S 0 (piMulIv S a b (2 * den)).2).2 ≤ S * (4 * K + 2) * (4 * K + 3))
    {x : ℝ} (ha : (a : ℝ) / (den : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (den : ℝ)) :
    ((sincHalfPiIv S K a b den).1 : ℝ) ≤ (S : ℝ) * Real.sinc (Real.pi * x / 2) ∧
      (S : ℝ) * Real.sinc (Real.pi * x / 2) ≤ ((sincHalfPiIv S K a b den).2 : ℝ) := by
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg den)).trans ha
  have ht := piMulIv_sound hS (Nat.mul_pos two_pos hden) (x := x / 2)
    (by push_cast; rw [div_mul_eq_div_div_swap]; exact div_le_div_of_nonneg_right ha zero_le_two)
    (by push_cast; rw [div_mul_eq_div_div_swap]; exact div_le_div_of_nonneg_right hb zero_le_two)
  rw [show Real.pi * (x / 2) = Real.pi * x / 2 by ring] at ht
  have ht2 := sqNatIv_sound hS ht.1 ht.2
  dsimp only [sincHalfPiIv]
  exact altSeriesIv_sound hS two_pos (fun _ ↦ one_pos) (fun _ ↦ le_rfl) ht2.1 ht2.2
    (by simpa [sqNatIv] using htail)
    (u := fun m ↦ (Real.pi * x / 2) ^ (2 * m) / ((2 * m + 1).factorial : ℝ))
    (fun m ↦ by positivity) (u_odd_fac_rec _) (by simp) (by simp)
    ((hasSum_sinc_series (Real.pi * x / 2)).congr_fun fun m ↦ by simp)

private theorem steeringPhiIv_sound {S K a b den : ℕ} (hS : 0 < S) (hden : 0 < den)
    (htail : (sqNatIv S 0 (piMulIv S a b den).2).2 ≤ S * (4 * K + 1) * (4 * K + 2))
    {x : ℝ} (ha : (a : ℝ) / (den : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (den : ℝ)) :
    (((steeringPhiIv S K a b den).1.1 : ℝ) ≤ (S : ℝ) * (steeringPhi x).re ∧
      (S : ℝ) * (steeringPhi x).re ≤ ((steeringPhiIv S K a b den).1.2 : ℝ)) ∧
    (((steeringPhiIv S K a b den).2.1 : ℝ) ≤ (S : ℝ) * (-(steeringPhi x).im) ∧
      (S : ℝ) * (-(steeringPhi x).im) ≤ ((steeringPhiIv S K a b den).2.2 : ℝ)) := by
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg den)).trans ha
  have ht := piMulIv_sound hS hden ha hb
  have ht2 := sqNatIv_sound hS ht.1 ht.2
  have htail2 : (sqNatIv S (piMulIv S a b den).1 (piMulIv S a b den).2).2 ≤
      S * (4 * K + 2) * (4 * K + 3) := by
    have : S * (4 * K + 1) * (4 * K + 2) ≤ S * (4 * K + 2) * (4 * K + 3) := by nlinarith
    simpa [sqNatIv] using htail.trans this
  dsimp only [steeringPhiIv]
  exact ⟨altSeriesIv_sound hS one_pos (fun m ↦ by positivity)
      (fun m ↦ Nat.mul_le_mul (by omega) (by omega)) ht2.1 ht2.2
      (by simpa [sqNatIv] using htail)
      (u := fun m ↦ (Real.pi * x) ^ (2 * m) / ((2 * m).factorial : ℝ))
      (fun m ↦ by positivity) (by simpa using u_fac_rec (Real.pi * x) one_pos) (by simp) (by simp)
      ((hasSum_steeringPhi_re hx0).congr_fun fun m ↦ by rw [div_div, mul_assoc]; push_cast; ring),
    altSeriesIv_sound hS two_pos (fun m ↦ by positivity)
      (fun m ↦ Nat.mul_le_mul (by omega) (by omega)) ht2.1 ht2.2 htail2
      (u := fun m ↦ (Real.pi * x) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))
      (fun m ↦ by positivity) (by simpa using u_fac_rec (Real.pi * x) two_pos)
      (by simpa using ht.1) (by simpa using ht.2)
      ((hasSum_steeringPhi_im hx0).neg.congr_fun fun m ↦ by
        rw [pow_succ, div_div, mul_assoc]; push_cast; ring)⟩

private theorem fresnelDivSqrtIv_sound {S K a b den : ℕ} (hS : 0 < S) (hden : 0 < den)
    (htail : (sqNatIv S 0 (piMulIv S a b den).2).2 ≤ S * (4 * K + 1) * (4 * K + 2))
    {x : ℝ} (hx : 0 < x) (ha : (a : ℝ) / (den : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (den : ℝ)) :
    (((fresnelDivSqrtIv S K a b den).1.1 : ℝ) ≤
        (S : ℝ) * (fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).re ∧
      (S : ℝ) * (fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).re ≤
        ((fresnelDivSqrtIv S K a b den).1.2 : ℝ)) ∧
    (((fresnelDivSqrtIv S K a b den).2.1 : ℝ) ≤
        (S : ℝ) * (-(fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).im) ∧
      (S : ℝ) * (-(fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).im) ≤
        ((fresnelDivSqrtIv S K a b den).2.2 : ℝ)) := by
  have ht := piMulIv_sound hS hden ha hb
  have ht2 := sqNatIv_sound hS ht.1 ht.2
  have htail2 : (sqNatIv S (piMulIv S a b den).1 (piMulIv S a b den).2).2 ≤
      S * (4 * K + 2) * (4 * K + 3) := by
    have : S * (4 * K + 1) * (4 * K + 2) ≤ S * (4 * K + 2) * (4 * K + 3) := by nlinarith
    simpa [sqNatIv] using htail.trans this
  dsimp only [fresnelDivSqrtIv]
  exact ⟨altSeriesIv_sound hS one_pos (fun m ↦ by omega) (fun m ↦ by omega) ht2.1 ht2.2
      (by simpa [sqNatIv] using htail)
      (u := fun m ↦ (Real.pi * x) ^ (2 * m) / ((2 * m).factorial : ℝ))
      (fun m ↦ by positivity) (by simpa using u_fac_rec (Real.pi * x) one_pos) (by simp) (by simp)
      (hasSum_fresnelDivSqrt_re_im hx).1,
    altSeriesIv_sound hS two_pos (fun m ↦ by omega) (fun m ↦ by omega) ht2.1 ht2.2 htail2
      (u := fun m ↦ (Real.pi * x) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))
      (fun m ↦ by positivity) (by simpa using u_fac_rec (Real.pi * x) two_pos)
      (by simpa using ht.1) (by simpa using ht.2) (hasSum_fresnelDivSqrt_re_im hx).2⟩

private theorem focusingGainIv_sound {S K a b den : ℕ} (hS : 0 < S) (hden : 0 < den)
    (htail : (sqNatIv S 0 (piMulIv S a b (2 * den)).2).2 ≤ S * (4 * K + 2) * (4 * K + 3))
    {x : ℝ} (ha : (a : ℝ) / (den : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (den : ℝ)) :
    ((focusingGainIv S K a b den).1 : ℝ) ≤ (S : ℝ) * focusingGain x ∧
      (S : ℝ) * focusingGain x ≤ ((focusingGainIv S K a b den).2 : ℝ) := by
  have h := focusingAmpIv_sound hS hden htail ha hb
  rw [focusingGain_def]; exact sqIntIv_sound hS h.1 h.2

private theorem steeringGain1Iv_sound {S K a b den : ℕ} (hS : 0 < S) (hden : 0 < den)
    (htail : (sqNatIv S 0 (piMulIv S a b den).2).2 ≤ S * (4 * K + 1) * (4 * K + 2))
    {x : ℝ} (ha : (a : ℝ) / (den : ℝ) ≤ x) (hb : x ≤ (b : ℝ) / (den : ℝ)) :
    ((steeringGain1Iv S K a b den).1 : ℝ) ≤ (S : ℝ) * steeringGain x 1 ∧
      (S : ℝ) * steeringGain x 1 ≤ ((steeringGain1Iv S K a b den).2 : ℝ) := by
  have ⟨hre, him⟩ := steeringPhiIv_sound hS hden htail ha hb
  have hr2 := sqIntIv_sound hS hre.1 hre.2
  have hi2 := sqIntIv_sound hS him.1 him.2
  have hsg : steeringGain x 1 = (steeringPhi x).re ^ 2 + (-(steeringPhi x).im) ^ 2 := by
    rw [steeringGain_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  dsimp only [steeringGain1Iv]
  rw [hsg, mul_add]
  exact ⟨by push_cast; linarith [hr2.1, hi2.1], by push_cast; linarith [hr2.2, hi2.2]⟩

/-! ### Part 5: Global Lipschitz Bound for `steeringPhi` and Grid Soundness -/

private theorem norm_steeringPhi_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖steeringPhi b - steeringPhi a‖ ≤ 53 / 100 * |b - a| := by
  have hdiff : steeringPhi b - steeringPhi a =
      2 * ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.pi * b * u ^ 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((Real.pi * a * u ^ 2 : ℝ) : ℂ))) := by
    rw [steeringPhi_eq_integral hb, steeringPhi_eq_integral ha, ← mul_sub,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi * b * u ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi * a * u ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 1)]
    exact congrArg (2 * ·) (intervalIntegral.integral_congr fun u _ ↦ by ring)
  have hexp_diff : ∀ α β : ℝ,
      ‖Complex.exp (-Complex.I * (α : ℂ)) - Complex.exp (-Complex.I * (β : ℂ))‖ ≤ |α - β| := by
    intro α β
    have hfac : Complex.exp (-Complex.I * (α : ℂ)) - Complex.exp (-Complex.I * (β : ℂ)) =
        Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-(α - β) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    have hsq : ‖Complex.exp (Complex.I * ((-(α - β) : ℝ) : ℂ)) - 1‖ ^ 2 ≤ |α - β| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show Complex.I * ((-(α - β) : ℝ) : ℂ) = ((-(α - β) : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.sub_re, Complex.add_re, Complex.mul_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_im, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq (-(α - β)),
        Real.one_sub_sq_div_two_le_cos (x := -(α - β))]
    nlinarith [norm_nonneg (Complex.exp (Complex.I * ((-(α - β) : ℝ) : ℂ)) - 1), abs_nonneg (α - β)]
  have hpi : ‖steeringPhi b - steeringPhi a‖ ≤ Real.pi / 6 * |b - a| := by
    rw [hdiff, norm_mul, Complex.norm_ofNat]
    refine ((mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
      zero_le_two).trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun u : ℝ ↦ ‖((1 - u : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ((Real.pi * b * u ^ 2 : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * ((Real.pi * a * u ^ 2 : ℝ) : ℂ)))‖).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun u : ℝ ↦
          (1 - u) * (Real.pi * |b - a| * u ^ 2)).intervalIntegrable 0 1) fun u hu ↦ ?_)
        zero_le_two)).trans_eq ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
      refine mul_le_mul_of_nonneg_left ((hexp_diff _ _).trans_eq ?_) (sub_nonneg.mpr hu.2)
      rw [show Real.pi * b * u ^ 2 - Real.pi * a * u ^ 2 = Real.pi * (b - a) * u ^ 2 by ring,
        abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg u)]
    · rw [show (fun u : ℝ ↦ (1 - u) * (Real.pi * |b - a| * u ^ 2)) =
          fun u : ℝ ↦ (Real.pi * |b - a|) * u ^ 2 - (Real.pi * |b - a|) * u ^ 3 by ext u; ring,
        intervalIntegral.integral_sub (((continuous_pow 2).const_mul _).intervalIntegrable 0 1)
          (((continuous_pow 3).const_mul _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]
      norm_num; ring
  exact hpi.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (abs_nonneg _))

private theorem checkGridStep_sound {isLeft : Bool} {S Kf Ks den a b : ℕ} (hS : 0 < S)
    (hden : 0 < den) (hab : a ≤ b)
    (htf : (sqNatIv S 0 (piMulIv S (if isLeft then b else a) (if isLeft then b else a)
      (2 * den)).2).2 ≤ S * (4 * Kf + 2) * (4 * Kf + 3))
    (hts : (sqNatIv S 0 (piMulIv S a b den).2).2 ≤ S * (4 * Ks + 1) * (4 * Ks + 2))
    (hstep : checkGridStep isLeft S Kf Ks den a b = true)
    {x : ℝ} (hxa : (a : ℝ) / (den : ℝ) ≤ x) (hxb : x ≤ (b : ℝ) / (den : ℝ)) :
    if isLeft then steeringGain x 1 < focusingGain x
    else focusingGain x < steeringGain x 1 := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg a) hdenr.le).trans hxa
  have hts_a : (sqNatIv S 0 (piMulIv S a a den).2).2 ≤ S * (4 * Ks + 1) * (4 * Ks + 2) := by
    refine le_trans ?_ hts; dsimp only [sqNatIv, piMulIv, divCeil]; gcongr
  have hts_b : (sqNatIv S 0 (piMulIv S b b den).2).2 ≤ S * (4 * Ks + 1) * (4 * Ks + 2) := by
    refine le_trans ?_ hts; dsimp only [sqNatIv, piMulIv, divCeil]; gcongr
  have hsg_a := steeringGain1Iv_sound hS hden hts_a le_rfl le_rfl
  have hsg_b := steeringGain1Iv_sound hS hden hts_b le_rfl le_rfl
  set delta := divCeil (53 * S * (b - a)) (200 * den)
  have hdelta_ge : 53 / 100 * (((b : ℝ) / (den : ℝ) - (a : ℝ) / (den : ℝ)) / 2) ≤
      (delta : ℝ) / (S : ℝ) := by
    have h1 := div_le_divCeil_real (a := 53 * S * (b - a)) (b := 200 * den) (by positivity)
    have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
    rw [le_div_iff₀ hSr]
    calc 53 / 100 * (((b : ℝ) / (den : ℝ) - (a : ℝ) / (den : ℝ)) / 2) * (S : ℝ)
        = ((53 * S * (b - a) : ℕ) : ℝ) / ((200 * den : ℕ) : ℝ) := by
          push_cast [hsub]; field_simp [hdenr.ne']; ring
      _ ≤ (delta : ℝ) := h1
  have hlip_half :
      |‖steeringPhi x‖ - ‖steeringPhi ((a : ℝ) / (den : ℝ))‖| ≤ (delta : ℝ) / (S : ℝ) ∨
      |‖steeringPhi x‖ - ‖steeringPhi ((b : ℝ) / (den : ℝ))‖| ≤ (delta : ℝ) / (S : ℝ) := by
    rcases le_or_gt (x - (a : ℝ) / (den : ℝ)) ((b : ℝ) / (den : ℝ) - x) with hmid | hmid
    · left
      have habs : |x - (a : ℝ) / (den : ℝ)| ≤ ((b : ℝ) / (den : ℝ) - (a : ℝ) / (den : ℝ)) / 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxa)]; linarith
      exact (abs_norm_sub_norm_le _ _).trans
        ((norm_steeringPhi_sub_le (div_nonneg (Nat.cast_nonneg a) hdenr.le) hx0).trans
          ((mul_le_mul_of_nonneg_left habs (by norm_num)).trans hdelta_ge))
    · right
      have habs : |(b : ℝ) / (den : ℝ) - x| ≤ ((b : ℝ) / (den : ℝ) - (a : ℝ) / (den : ℝ)) / 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxb)]; linarith
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans
        ((norm_steeringPhi_sub_le hx0 (div_nonneg (Nat.cast_nonneg b) hdenr.le)).trans
          ((mul_le_mul_of_nonneg_left habs (by norm_num)).trans hdelta_ge))
  cases isLeft
  · simp only [checkGridStep, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at htf hstep ⊢
    obtain ⟨hfa_nn, hsgA, hsgB⟩ := hstep
    have hfa_a := (focusingAmpIv_sound hS hden htf le_rfl le_rfl).2
    set u := (focusingAmpIv S Kf a a den).2.toNat + delta
    have hfa_x : focusingAmp x ≤ focusingAmp ((a : ℝ) / (den : ℝ)) :=
      strictAntiOn_focusingAmp.antitoneOn (div_nonneg (Nat.cast_nonneg a) hdenr.le) hx0 hxa
    have hfa_le_div : focusingAmp ((a : ℝ) / (den : ℝ)) ≤
        ((focusingAmpIv S Kf a a den).2 : ℝ) / (S : ℝ) :=
      (le_div_iff₀ hSr).mpr (by linarith [hfa_a])
    have hu_ge : focusingAmp x + (delta : ℝ) / (S : ℝ) ≤ (u : ℝ) / (S : ℝ) := by
      have hcast : (u : ℝ) = ((focusingAmpIv S Kf a a den).2 : ℝ) + (delta : ℝ) := by
        push_cast [u]; rw [int_toNat_cast_real hfa_nn]
      rw [hcast, add_div]; linarith
    have hlt_amp : focusingAmp x < ‖steeringPhi x‖ := by
      have haux : ∀ {c : ℕ}, u * u < S * (steeringGain1Iv S Ks c c den).1 →
          ((steeringGain1Iv S Ks c c den).1 : ℝ) ≤ (S : ℝ) * steeringGain ((c : ℝ) / (den : ℝ)) 1 →
          |‖steeringPhi x‖ - ‖steeringPhi ((c : ℝ) / (den : ℝ))‖| ≤ (delta : ℝ) / (S : ℝ) →
          focusingAmp x < ‖steeringPhi x‖ := by
        intro c hlt hsg_c hcc
        have hsq_lt : ((u : ℝ) / (S : ℝ)) ^ 2 < steeringGain ((c : ℝ) / (den : ℝ)) 1 := by
          rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hSr)]
          have hc : ((u * u : ℕ) : ℝ) <
              ((S * (steeringGain1Iv S Ks c c den).1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
          push_cast at hc; nlinarith
        rw [steeringGain_one] at hsq_lt
        have hng : (u : ℝ) / (S : ℝ) < ‖steeringPhi ((c : ℝ) / (den : ℝ))‖ := by
          nlinarith [norm_nonneg (steeringPhi ((c : ℝ) / (den : ℝ))),
            div_nonneg (Nat.cast_nonneg u) hSr.le]
        linarith [(abs_le.mp hcc).1]
      rcases hlip_half with hca | hcb
      · exact haux hsgA hsg_a.1 hca
      · exact haux hsgB hsg_b.1 hcb
    have hfa_nn_x : 0 ≤ focusingAmp x := by
      rcases hx0.eq_or_lt with rfl | hxp
      · simp
      · exact (focusingAmp_pos_of_pos hxp).le
    rw [focusingGain_def, steeringGain_one]; nlinarith [norm_nonneg (steeringPhi x)]
  · simp only [checkGridStep, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htf hstep ⊢
    obtain ⟨hfa_gt, hsgA, hsgB⟩ := hstep
    have hfa_b := (focusingAmpIv_sound hS hden htf le_rfl le_rfl).1
    set d := ((focusingAmpIv S Kf b b den).1 - (delta : ℤ)).toNat
    have hfa_x : focusingAmp ((b : ℝ) / (den : ℝ)) ≤ focusingAmp x :=
      strictAntiOn_focusingAmp.antitoneOn hx0 (div_nonneg (Nat.cast_nonneg b) hdenr.le) hxb
    have hdiv_le_fa : ((focusingAmpIv S Kf b b den).1 : ℝ) / (S : ℝ) ≤
        focusingAmp ((b : ℝ) / (den : ℝ)) :=
      (div_le_iff₀ hSr).mpr (by linarith [hfa_b])
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_le : (d : ℝ) / (S : ℝ) ≤ focusingAmp x - (delta : ℝ) / (S : ℝ) := by
      have hcast : (d : ℝ) = ((focusingAmpIv S Kf b b den).1 : ℝ) - (delta : ℝ) := by
        rw [int_toNat_cast_real (by omega)]; push_cast; rfl
      rw [hcast, sub_div]; linarith
    have hlt_amp : ‖steeringPhi x‖ < focusingAmp x := by
      have haux : ∀ {c : ℕ}, S * (steeringGain1Iv S Ks c c den).2 < d * d →
          (S : ℝ) * steeringGain ((c : ℝ) / (den : ℝ)) 1 ≤ ((steeringGain1Iv S Ks c c den).2 : ℝ) →
          |‖steeringPhi x‖ - ‖steeringPhi ((c : ℝ) / (den : ℝ))‖| ≤ (delta : ℝ) / (S : ℝ) →
          ‖steeringPhi x‖ < focusingAmp x := by
        intro c hlt hsg_c hcc
        have hsq_lt : steeringGain ((c : ℝ) / (den : ℝ)) 1 < ((d : ℝ) / (S : ℝ)) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hSr)]
          have hc : ((S * (steeringGain1Iv S Ks c c den).2 : ℕ) : ℝ) <
              ((d * d : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
          push_cast at hc; nlinarith
        rw [steeringGain_one] at hsq_lt
        have hnl : ‖steeringPhi ((c : ℝ) / (den : ℝ))‖ < (d : ℝ) / (S : ℝ) := by
          nlinarith [norm_nonneg (steeringPhi ((c : ℝ) / (den : ℝ))), div_pos hd_pos hSr]
        linarith [(abs_le.mp hcc).2]
      rcases hlip_half with hca | hcb
      · exact haux hsgA hsg_a.2 hca
      · exact haux hsgB hsg_b.2 hcb
    rw [steeringGain_one, focusingGain_def]; nlinarith [norm_nonneg (steeringPhi x)]

private theorem checkGrid_sound {isLeft : Bool} {S Kf Ks den : ℕ} (hS : 0 < S) (hden : 0 < den)
    (pts : List ℕ) (hlen : 2 ≤ pts.length) (hcert : checkGrid isLeft S Kf Ks den pts = true) :
    ∀ {a b : ℕ}, pts.head? = some a → pts.getLast? = some b →
      ∀ x : ℝ, (a : ℝ) / (den : ℝ) ≤ x → x ≤ (b : ℝ) / (den : ℝ) →
        if isLeft then steeringGain x 1 < focusingGain x
        else focusingGain x < steeringGain x 1 := by
  induction pts with
  | nil => simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons b tail =>
      intro a' e' ha' he' x hxa hxe
      simp only [List.head?_cons, Option.some.injEq] at ha'; subst ha'
      simp only [checkGrid, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨⟨⟨⟨hab, htf⟩, hts⟩, hstep⟩, hrest⟩ := hcert
      rcases le_or_gt x ((b : ℝ) / (den : ℝ)) with hxb | hxb
      · exact checkGridStep_sound hS hden hab htf hts hstep hxa hxb
      · cases tail with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at he'
          subst he'; linarith
        | cons c tail' =>
          exact ih (by simp) hrest rfl (by simpa [List.getLast?_cons_cons] using he') x hxb.le hxe

/-! ### Part 6: Strict Monotonicity on the Crossover Window `[1.94698, 1.94742]` -/

private theorem hasDerivAt_focusingGain_diff_steeringGain_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ focusingGain t - steeringGain t 1)
      (2 / x *
        (focusingAmp x * (Real.sinc (Real.pi * x / 2) - focusingAmp x) -
          ((steeringPhi x).re *
              (fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).re +
            (-(steeringPhi x).im) *
              (-(fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).im) -
            ((steeringPhi x).re ^ 2 + (-(steeringPhi x).im) ^ 2)))) x := by
  have hz_pos : 0 < Real.pi * x / 2 := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x :=
    (((hasDerivAt_id x).const_mul Real.pi).div_const 2).congr_deriv (by ring)
  have hfa : HasDerivAt focusingAmp ((Real.sinc (Real.pi * x / 2) - focusingAmp x) / x) x := by
    have hd : HasDerivAt focusingAmp
        ((Real.sinc (Real.pi * x / 2) * (Real.pi / 2) * (Real.pi * x / 2) -
          Real.sineIntegral (Real.pi * x / 2) * (Real.pi / 2)) / (Real.pi * x / 2) ^ 2) x :=
      (((Real.hasDerivAt_sineIntegral (Real.pi * x / 2)).comp x hlin).fun_div hlin
        hz_pos.ne').congr_of_eventuallyEq (by
          filter_upwards [eventually_gt_nhds hx] with t ht
          dsimp only [Function.comp_apply]; rw [focusingAmp_of_ne_zero ht.ne']; ring)
    refine hd.congr_deriv ?_
    rw [focusingAmp_of_ne_zero hx.ne']; field_simp [hx.ne', Real.pi_pos.ne']
  have hfg : HasDerivAt focusingGain
      (2 / x * (focusingAmp x * (Real.sinc (Real.pi * x / 2) - focusingAmp x))) x :=
    ((hfa.pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (focusingGain_def t).symm)).congr_deriv (by ring)
  set q : ℂ := fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)
  have hphi : HasDerivAt steeringPhi ((q - steeringPhi x) / (x : ℂ)) x := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hdiv : HasDerivAt steeringPhi
        ((q * (x : ℂ) - ((x : ℂ) * steeringPhi x) * 1) / (x : ℂ) ^ 2) x :=
      ((hasDerivAt_mul_steeringPhi hx).fun_div hid hx_ne).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hx] with t ht
        exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')).symm)
    refine hdiv.congr_deriv ?_; field_simp [hx_ne]
  have hre : HasDerivAt (fun t : ℝ ↦ (steeringPhi t).re) ((q.re - (steeringPhi x).re) / x) x := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hphi).congr_deriv ?_
    simp only [Complex.reCLM_apply]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, ← div_eq_inv_mul]
  have him : HasDerivAt (fun t : ℝ ↦ (steeringPhi t).im) ((q.im - (steeringPhi x).im) / x) x := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hphi).congr_deriv ?_
    simp only [Complex.imCLM_apply]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, ← div_eq_inv_mul]
  have hsg : HasDerivAt (fun t : ℝ ↦ steeringGain t 1)
      (2 / x * ((steeringPhi x).re * q.re + (-(steeringPhi x).im) * (-q.im) -
        ((steeringPhi x).re ^ 2 + (-(steeringPhi x).im) ^ 2))) x := by
    have hsum_d : HasDerivAt (fun t : ℝ ↦ (steeringPhi t).re ^ 2 + (steeringPhi t).im ^ 2) _ x :=
      (hre.pow 2).fun_add (him.pow 2)
    have hd : HasDerivAt (fun t : ℝ ↦ steeringGain t 1) _ x :=
      hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [steeringGain_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)
    refine hd.congr_deriv ?_; ring
  exact (hfg.fun_sub hsg).congr_deriv (by ring)

private theorem strictAntiOn_gainDiff_window :
    StrictAntiOn (fun t : ℝ ↦ focusingGain t - steeringGain t 1)
      (Icc (194698 / 100000 : ℝ) (194742 / 100000)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ focusingGain t - steeringGain t 1)
      (Icc (194698 / 100000 : ℝ) (194742 / 100000)) :=
    ((by rw [funext focusingGain_def]; exact continuous_focusingAmp.pow 2 :
        Continuous focusingGain).continuousOn).sub
      ((continuousOn_steeringGain_Ioi zero_lt_one).mono fun t ht ↦
        lt_of_lt_of_le (by norm_num) ht.1)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_pos : 0 < x := lt_trans (by norm_num) hx.1
  rw [(hasDerivAt_focusingGain_diff_steeringGain_one hx_pos).deriv]
  have hc := cert_derivWindow
  simp only [checkDerivWindow, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨htf, hts⟩, hfa_pos⟩, hsc_pos⟩, hre_pos⟩, hnim_pos⟩, hqre_pos⟩, hqnim_pos⟩,
    hineq⟩ := hc
  set S : ℕ := 10 ^ 10
  have hS : 0 < S := by positivity
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hden : (0 : ℕ) < 100000 := by norm_num
  have hxa : ((194698 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) ≤ x := by push_cast; exact hx.1.le
  have hxb : x ≤ ((194742 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) := by push_cast; exact hx.2.le
  have hfa := focusingAmpIv_sound hS hden htf hxa hxb
  have hsc := sincHalfPiIv_sound hS hden htf hxa hxb
  have ⟨hre, hnim⟩ := steeringPhiIv_sound hS hden hts hxa hxb
  have ⟨hqre, hqnim⟩ := fresnelDivSqrtIv_sound hS hden hts hx_pos hxa hxb
  have hfa_p : (0 : ℝ) < (focusingAmpIv S 8 194698 194742 100000).1 := Int.cast_pos.mpr hfa_pos
  have hsc_p : (0 : ℝ) < (sincHalfPiIv S 8 194698 194742 100000).1 := Int.cast_pos.mpr hsc_pos
  have hre_p : (0 : ℝ) < (steeringPhiIv S 12 194698 194742 100000).1.1 := Int.cast_pos.mpr hre_pos
  have hnim_p : (0 : ℝ) < (steeringPhiIv S 12 194698 194742 100000).2.1 :=
    Int.cast_pos.mpr hnim_pos
  have hqre_p : (0 : ℝ) < (fresnelDivSqrtIv S 12 194698 194742 100000).1.1 :=
    Int.cast_pos.mpr hqre_pos
  have hqnim_p : (0 : ℝ) < (fresnelDivSqrtIv S 12 194698 194742 100000).2.1 :=
    Int.cast_pos.mpr hqnim_pos
  have hineq_r : _ < _ := Int.cast_lt (R := ℝ).mpr hineq
  push_cast at hineq_r
  have hp1 := mul_le_mul hfa.2 hsc.2 (hsc_p.le.trans hsc.1) (hfa_p.le.trans (hfa.1.trans hfa.2))
  have hp2 := mul_le_mul hre.2 hre.2 (hre_p.le.trans hre.1) (hre_p.le.trans (hre.1.trans hre.2))
  have hp3 := mul_le_mul hnim.2 hnim.2 (hnim_p.le.trans hnim.1)
    (hnim_p.le.trans (hnim.1.trans hnim.2))
  have hp4 := mul_le_mul hfa.1 hfa.1 hfa_p.le (hfa_p.le.trans hfa.1)
  have hp5 := mul_le_mul hre.1 hqre.1 hqre_p.le (hre_p.le.trans hre.1)
  have hp6 := mul_le_mul hnim.1 hqnim.1 hqnim_p.le (hnim_p.le.trans hnim.1)
  have hS2_neg : (S : ℝ) ^ 2 *
      (focusingAmp x * (Real.sinc (Real.pi * x / 2) - focusingAmp x) -
        ((steeringPhi x).re *
            (fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).re +
          (-(steeringPhi x).im) *
            (-(fresnelF (Real.sqrt (2 * x)) / ((Real.sqrt (2 * x) : ℝ) : ℂ)).im) -
          ((steeringPhi x).re ^ 2 + (-(steeringPhi x).im) ^ 2))) < 0 := by
    have hcomb := sub_neg.mpr
      ((add_le_add (add_le_add hp1 hp2) hp3).trans_lt
        (hineq_r.trans_le (add_le_add (add_le_add hp4 hp5) hp6)))
    exact lt_of_eq_of_lt (by ring) hcomb
  exact mul_neg_of_pos_of_neg (div_pos two_pos hx_pos)
    (lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hS2_neg) (sq_nonneg (S : ℝ)))

private theorem window_endpoint_bounds :
    steeringGain (194718 / 100000 : ℝ) 1 < focusingGain (194718 / 100000 : ℝ) ∧
    focusingGain (194720 / 100000 : ℝ) < steeringGain (194720 / 100000 : ℝ) 1 ∧
    36615 / 100000 < focusingGain (194720 / 100000 : ℝ) ∧
    focusingGain (194718 / 100000 : ℝ) < 36618 / 100000 := by
  have hc := cert_windowEndpoints
  simp only [checkWindowEndpoints, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨htf, hts⟩, hL⟩, hR⟩, hlo⟩, hhi⟩ := hc
  set S : ℕ := 10 ^ 10
  have hS : 0 < S := by positivity
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hden : (0 : ℕ) < 100000 := by norm_num
  have htfL : (sqNatIv S 0 (piMulIv S 194718 194718 (2 * 100000)).2).2 ≤
      S * (4 * 8 + 2) * (4 * 8 + 3) := by
    refine le_trans ?_ htf; dsimp only [sqNatIv, piMulIv, divCeil]; gcongr <;> norm_num
  have htsL : (sqNatIv S 0 (piMulIv S 194718 194718 100000).2).2 ≤
      S * (4 * 12 + 1) * (4 * 12 + 2) := by
    refine le_trans ?_ hts; dsimp only [sqNatIv, piMulIv, divCeil]; gcongr <;> norm_num
  have hfgL := focusingGainIv_sound hS hden htfL (x := 194718 / 100000) (by norm_num) (by norm_num)
  have hsgL := steeringGain1Iv_sound hS hden htsL (x := 194718 / 100000) (by norm_num) (by norm_num)
  have hfgR := focusingGainIv_sound hS hden htf (x := 194720 / 100000) (by norm_num) (by norm_num)
  have hsgR := steeringGain1Iv_sound hS hden hts (x := 194720 / 100000) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_mul_lt_mul_left
      (hsgL.2.trans_lt ((Nat.cast_lt.mpr hL).trans_le hfgL.1)) hSr.le
  · exact lt_of_mul_lt_mul_left
      (hfgR.2.trans_lt ((Nat.cast_lt.mpr hR).trans_le hsgR.1)) hSr.le
  · have hcast : ((36615 * S : ℕ) : ℝ) <
        ((100000 * (focusingGainIv S 8 194720 194720 100000).1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlo
    push_cast at hcast
    have hmul : (S : ℝ) * (36615 / 100000 : ℝ) <
        ((focusingGainIv S 8 194720 194720 100000).1 : ℝ) := by
      rw [← mul_div_assoc, div_lt_iff₀ (by norm_num : (0 : ℝ) < 100000)]; linarith
    exact lt_of_mul_lt_mul_left (hmul.trans_le hfgR.1) hSr.le
  · have hcast : ((100000 * (focusingGainIv S 8 194718 194718 100000).2 : ℕ) : ℝ) <
        ((36618 * S : ℕ) : ℝ) := Nat.cast_lt.mpr hhi
    push_cast at hcast
    have hmul : ((focusingGainIv S 8 194718 194718 100000).2 : ℝ) <
        (S : ℝ) * (36618 / 100000 : ℝ) := by
      rw [← mul_div_assoc, lt_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]; linarith
    exact lt_of_mul_lt_mul_left (hfgL.2.trans_lt hmul) hSr.le

private theorem steeringGain_lt_focusingGain_one_of_le_194698 {NF : ℝ} (hNF : 0 < NF)
    (hle : NF ≤ 194698 / 100000) : steeringGain NF 1 < focusingGain NF := by
  rcases le_or_gt NF (157 / 1000) with hsmall | hmid
  · exact steeringGain_lt_focusingGain_of_small hNF zero_lt_one (by
      rw [symRatio_def]; norm_num; linarith)
  · simpa using checkGrid_sound (by positivity) (by norm_num) leftGridPts (by decide) cert_leftGrid
      rfl rfl NF (by norm_num; linarith) (by norm_num; linarith)

private theorem focusingGain_lt_steeringGain_one_of_ge_194742 {NF : ℝ}
    (hge : 194742 / 100000 ≤ NF) : focusingGain NF < steeringGain NF 1 := by
  rcases le_or_gt (602 / 100 : ℝ) NF with hlarge | hlt
  · exact focusingGain_lt_steeringGain_one_of_ge hlarge
  · rcases le_or_gt NF (350000 / 100000 : ℝ) with hmid | hhi
    · simpa using checkGrid_sound (by positivity) (by norm_num) rightGrid1Pts (by decide)
        cert_rightGrid1 rfl rfl NF (by norm_num; linarith) (by norm_num; linarith)
    · simpa using checkGrid_sound (by positivity) (by norm_num) rightGrid2Pts (by decide)
        cert_rightGrid2 rfl rfl NF (by norm_num; linarith) (by norm_num; linarith)

/-! ### Part 7: Theorem 2(d) and Corollary 1(b) — Equal-Aperture Crossover and Window -/

/-- Equal-aperture crossover Fresnel number $N_{\mathrm{F}}^\star = N_{\mathrm{F}}^\star(1)$
(`thm:regions`(d), `eq:NFstar`). -/
def crossoverEqual : ℝ := crossoverNF 1

theorem crossoverEqual_def : crossoverEqual = crossoverNF 1 := rfl

private theorem exists_unique_crossoverEqual_aux :
    ∃! NFs : ℝ, 0 < NFs ∧ focusingGain NFs = steeringGain NFs 1 := by
  obtain ⟨hL, hR, _, _⟩ := window_endpoint_bounds
  let g : ℝ → ℝ := fun t ↦ focusingGain t - steeringGain t 1
  have hg_cont : ContinuousOn g (Icc (194718 / 100000 : ℝ) (194720 / 100000)) :=
    ((by rw [funext focusingGain_def]; exact continuous_focusingAmp.pow 2 :
        Continuous focusingGain).continuousOn).sub
      ((continuousOn_steeringGain_Ioi zero_lt_one).mono fun t ht ↦
        lt_of_lt_of_le (by norm_num) ht.1)
  have hzero_mem : (0 : ℝ) ∈ Icc (g (194720 / 100000)) (g (194718 / 100000)) :=
    ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩
  obtain ⟨NFs, hNFs_mem, hNFs_zero⟩ := intermediate_value_Icc' (by norm_num) hg_cont hzero_mem
  refine ⟨NFs, ⟨lt_of_lt_of_le (by norm_num) hNFs_mem.1, sub_eq_zero.mp hNFs_zero⟩, ?_⟩
  intro y ⟨hy_pos, hy_eq⟩
  have hNFs_win : NFs ∈ Icc (194698 / 100000 : ℝ) (194742 / 100000) :=
    ⟨by linarith [hNFs_mem.1], by linarith [hNFs_mem.2]⟩
  have hy_win : y ∈ Icc (194698 / 100000 : ℝ) (194742 / 100000) :=
    ⟨by by_contra! hlt
        exact (steeringGain_lt_focusingGain_one_of_le_194698 hy_pos hlt.le).ne' hy_eq,
     by by_contra! hgt
        exact (focusingGain_lt_steeringGain_one_of_ge_194742 hgt.le).ne hy_eq⟩
  exact strictAntiOn_gainDiff_window.injOn hy_win hNFs_win
    (by dsimp only [g] at hNFs_zero; rw [sub_eq_zero.mpr hy_eq, hNFs_zero])

/-- Theorem 2(d) (`thm:regions`(d), `eq:NFstar`): for equal apertures ($\rho = 1$),
$G_{\mathrm{foc}} - G_{\mathrm{FF}}$ has a unique positive zero $N_{\mathrm{F}}^\star =
\mathrm{crossoverEqual}$, which satisfies $1.94718 < N_{\mathrm{F}}^\star < 1.94720$
(in particular $1.94698 < N_{\mathrm{F}}^\star < 1.94742$ and $1.947 < N_{\mathrm{F}}^\star <
1.948$), $0.36615 < G_{\mathrm{foc}}(N_{\mathrm{F}}^\star) = G_{\mathrm{FF}}(N_{\mathrm{F}}^\star,
1) < 0.36618$ (in particular $0.3661 < G_{\mathrm{foc}}(N_{\mathrm{F}}^\star) < 0.3663$),
$G_{\mathrm{FF}}(N_{\mathrm{F}}, 1) < G_{\mathrm{foc}}(N_{\mathrm{F}})$ for all
$0 < N_{\mathrm{F}} < N_{\mathrm{F}}^\star$, and
$G_{\mathrm{foc}}(N_{\mathrm{F}}) < G_{\mathrm{FF}}(N_{\mathrm{F}}, 1)$ for all
$N_{\mathrm{F}} > N_{\mathrm{F}}^\star$. -/
theorem theorem_regions_part_d :
    (∃! NFs : ℝ, 0 < NFs ∧ focusingGain NFs = steeringGain NFs 1) ∧
    (0 < crossoverEqual ∧ focusingGain crossoverEqual = steeringGain crossoverEqual 1) ∧
    (194718 / 100000 < crossoverEqual ∧ crossoverEqual < 194720 / 100000) ∧
    (194698 / 100000 < crossoverEqual ∧ crossoverEqual < 194742 / 100000) ∧
    (1947 / 1000 < crossoverEqual ∧ crossoverEqual < 1948 / 1000) ∧
    (36615 / 100000 < focusingGain crossoverEqual ∧
      focusingGain crossoverEqual < 36618 / 100000) ∧
    (3661 / 10000 < focusingGain crossoverEqual ∧ focusingGain crossoverEqual < 3663 / 10000) ∧
    (∀ NF : ℝ, 0 < NF → NF < crossoverEqual → steeringGain NF 1 < focusingGain NF) ∧
    (∀ NF : ℝ, crossoverEqual < NF → focusingGain NF < steeringGain NF 1) := by
  have huniq := exists_unique_crossoverEqual_aux
  have hce_pos : 0 < crossoverEqual := by
    have hmap := (corollary_map_part_a zero_lt_one le_rfl).2.2.1.1
    rw [crossoverEqual_def]; exact lt_of_lt_of_le (by rw [symRatio_def]; norm_num) hmap
  have hce_eq : focusingGain crossoverEqual = steeringGain crossoverEqual 1 :=
    focusingGain_crossoverNF_eq zero_lt_one le_rfl
  obtain ⟨hL, hR, hfg_lo, hfg_hi⟩ := window_endpoint_bounds
  have hce_win : crossoverEqual ∈ Icc (194698 / 100000 : ℝ) (194742 / 100000) :=
    ⟨by by_contra! hlt
        exact (steeringGain_lt_focusingGain_one_of_le_194698 hce_pos hlt.le).ne' hce_eq,
     by by_contra! hgt
        exact (focusingGain_lt_steeringGain_one_of_ge_194742 hgt.le).ne hce_eq⟩
  have hce_gt_L : 194718 / 100000 < crossoverEqual := by
    by_contra! hle
    have h1 := strictAntiOn_gainDiff_window.antitoneOn hce_win ⟨by norm_num, by norm_num⟩ hle
    linarith
  have hce_lt_R : crossoverEqual < 194720 / 100000 := by
    by_contra! hge
    have h1 := strictAntiOn_gainDiff_window.antitoneOn ⟨by norm_num, by norm_num⟩ hce_win hge
    linarith
  have hgain_lo : 36615 / 100000 < focusingGain crossoverEqual :=
    hfg_lo.trans (strictAntiOn_focusingGain hce_pos.le (by norm_num) hce_lt_R)
  have hgain_hi : focusingGain crossoverEqual < 36618 / 100000 :=
    (strictAntiOn_focusingGain (by norm_num) hce_pos.le hce_gt_L).trans hfg_hi
  have hdom_left :
      ∀ NF : ℝ, 0 < NF → NF < crossoverEqual → steeringGain NF 1 < focusingGain NF := by
    intro NF hNF hlt
    rcases le_or_gt NF (194698 / 100000 : ℝ) with hle | hgt
    · exact steeringGain_lt_focusingGain_one_of_le_194698 hNF hle
    · have h1 := strictAntiOn_gainDiff_window ⟨hgt.le, hlt.le.trans hce_win.2⟩ hce_win hlt
      linarith
  exact ⟨huniq, ⟨hce_pos, hce_eq⟩, ⟨hce_gt_L, hce_lt_R⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨hgain_lo, hgain_hi⟩, ⟨by linarith, by linarith⟩,
    hdom_left, (corollary_map_part_a zero_lt_one le_rfl).2.2.2⟩

/-- Corollary 1(b), equal-aperture clause (`cor:map`(b)): `crossoverNF 1 = crossoverEqual` is the
unique positive crossing at $\rho = 1$, satisfying $1.94698 < N_{\mathrm{F}}^\star(1) < 1.94742$
and $0.36615 < G_{\mathrm{foc}}(N_{\mathrm{F}}^\star(1)) < 0.36618$. -/
theorem corollary_map_part_b_equal :
    crossoverNF 1 = crossoverEqual ∧
    (∃! NFs : ℝ, 0 < NFs ∧ focusingGain NFs = steeringGain NFs 1) ∧
    (194698 / 100000 < crossoverNF 1 ∧ crossoverNF 1 < 194742 / 100000) ∧
    (36615 / 100000 < focusingGain (crossoverNF 1) ∧
      focusingGain (crossoverNF 1) < 36618 / 100000) := by
  have ht := theorem_regions_part_d
  exact ⟨rfl, ht.1, ht.2.2.2.1, ht.2.2.2.2.2.1⟩

/-- Corollary 1(b), crossing confinement window (`cor:map`(b)): for every $\rho \in [1/10, 1]$,
every positive crossing of $G_{\mathrm{foc}} - G_{\mathrm{FF}}(\cdot, \rho)$ — and in particular
the operational boundary $N_{\mathrm{F}}^\star(\rho)$ — lies in the explicit window
$[0.157 / \sigma(\rho), 13.9 / \rho] \subseteq [157 / 5050, 139]$. -/
theorem corollary_map_part_b_window {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 10 : ℝ) 1) :
    (∀ NF : ℝ, 0 < NF → focusingGain NF = steeringGain NF ρ →
      NF ∈ Icc (157 / (1000 * symRatio ρ)) (139 / (10 * ρ)) ∧
      NF ∈ Icc (157 / 5050 : ℝ) 139) ∧
    crossoverNF ρ ∈ Icc (157 / (1000 * symRatio ρ)) (139 / (10 * ρ)) ∧
    crossoverNF ρ ∈ Icc (157 / 5050 : ℝ) 139 := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ.1
  have hs_pos : 0 < symRatio ρ := symRatio_pos hρ0
  have hs_le : symRatio ρ ≤ 101 / 20 := by
    rw [symRatio_def, div_le_iff₀ (by positivity)]; nlinarith [hρ.1, hρ.2]
  have hsub : Icc (157 / (1000 * symRatio ρ)) (139 / (10 * ρ)) ⊆ Icc (157 / 5050 : ℝ) 139 := by
    intro x hx
    exact ⟨((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)).trans hx.1,
      hx.2.trans ((div_le_iff₀ (by positivity)).mpr (by linarith [hρ.1]))⟩
  have hmap := corollary_map_part_a hρ0 hρ.2
  have hcross : ∀ NF : ℝ, 0 < NF → focusingGain NF = steeringGain NF ρ →
      NF ∈ Icc (157 / (1000 * symRatio ρ)) (139 / (10 * ρ)) := fun NF hNF heq ↦
    ⟨by by_contra! hlt; exact (hmap.1 NF hNF hlt.le).ne' heq,
     by by_contra! hgt; exact (hmap.2.1 NF hgt.le).ne heq⟩
  exact ⟨fun NF hNF heq ↦ ⟨hcross NF hNF heq, hsub (hcross NF hNF heq)⟩,
    hmap.2.2.1, hsub hmap.2.2.1⟩

/-! ### Part 8: Certified Multiple Crossings Near $\rho \approx 0.20$ -/

private theorem asymPointBounds_sound {S Kf Kp Km nfN nfD npN npD nmN nmD : ℕ}
    (hS : 0 < S) (hnfN : 0 < nfN) (hnfD : 0 < nfD) (hnpD : 0 < npD) (hnmD : 0 < nmD)
    (htf : (sqNatIv S 0 (piMulIv S nfN nfN (2 * nfD)).2).2 ≤ S * (4 * Kf + 2) * (4 * Kf + 3))
    (htp : (sqNatIv S 0 (piMulIv S npN npN npD).2).2 ≤ S * (4 * Kp + 1) * (4 * Kp + 2))
    (htm : (sqNatIv S 0 (piMulIv S nmN nmN nmD).2).2 ≤ S * (4 * Km + 1) * (4 * Km + 2))
    {ρ : ℝ}
    (hnp : nuPlusParam ((nfN : ℝ) / (nfD : ℝ)) ρ = (npN : ℝ) / (npD : ℝ))
    (hnm : nuMinusParam ((nfN : ℝ) / (nfD : ℝ)) ρ = (nmN : ℝ) / (nmD : ℝ)) :
    let NF : ℝ := (nfN : ℝ) / (nfD : ℝ)
    let ((nfgLo, nfgHi), (nsgLo, nsgHi)) := asymPointBounds S Kf Kp Km nfN nfD npN npD nmN nmD
    ((nfgLo : ℝ) ≤ (S : ℝ) * (NF ^ 2 * focusingGain NF) ∧
      (S : ℝ) * (NF ^ 2 * focusingGain NF) ≤ (nfgHi : ℝ)) ∧
    ((nsgLo : ℝ) ≤ (S : ℝ) * (NF ^ 2 * steeringGain NF ρ) ∧
      (S : ℝ) * (NF ^ 2 * steeringGain NF ρ) ≤ (nsgHi : ℝ)) := by
  dsimp only [asymPointBounds]
  set NF : ℝ := (nfN : ℝ) / (nfD : ℝ)
  have hNF_pos : 0 < NF := div_pos (Nat.cast_pos.mpr hnfN) (Nat.cast_pos.mpr hnfD)
  have hfa := focusingAmpIv_sound hS hnfD htf (x := NF) le_rfl le_rfl
  have hnfa := mulRatIv_sound (num := nfN) hnfD hfa.1 hfa.2
  rw [mul_assoc] at hnfa
  have hnfg := sqIntIv_sound hS (x := focusingAmp NF * NF) hnfa.1 hnfa.2
  set pp := steeringPhiIv S Kp npN npN npD
  set pm := steeringPhiIv S Km nmN nmN nmD
  have ⟨hrep, hnimp⟩ := steeringPhiIv_sound hS hnpD htp (x := nuPlusParam NF ρ) hnp.ge hnp.le
  have ⟨hrem, hnimm⟩ := steeringPhiIv_sound hS hnmD htm (x := nuMinusParam NF ρ) hnm.ge hnm.le
  set pre := mulRatIv pp.1.1 pp.1.2 npN npD
  set mre := mulRatIv pm.1.1 pm.1.2 nmN nmD
  set pnim := mulRatIv pp.2.1 pp.2.2 npN npD
  set mnim := mulRatIv pm.2.1 pm.2.2 nmN nmD
  have hpre := mulRatIv_sound (num := npN) hnpD hrep.1 hrep.2
  have hmre := mulRatIv_sound (num := nmN) hnmD hrem.1 hrem.2
  have hpnim := mulRatIv_sound (num := npN) hnpD hnimp.1 hnimp.2
  have hmnim := mulRatIv_sound (num := nmN) hnmD hnimm.1 hnimm.2
  rw [mul_assoc, ← hnp] at hpre hpnim; rw [mul_assoc, ← hnm] at hmre hmnim
  set z : ℂ := ((nuPlusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuPlusParam NF ρ) -
    ((nuMinusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuMinusParam NF ρ)
  have hz_re : z.re =
      (steeringPhi (nuPlusParam NF ρ)).re * nuPlusParam NF ρ -
        (steeringPhi (nuMinusParam NF ρ)).re * nuMinusParam NF ρ := by
    dsimp only [z]
    rw [Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hz_nim : -z.im =
      (-(steeringPhi (nuPlusParam NF ρ)).im) * nuPlusParam NF ρ -
        (-(steeringPhi (nuMinusParam NF ρ)).im) * nuMinusParam NF ρ := by
    dsimp only [z]
    rw [Complex.sub_im, Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hr2 := sqIntIv_sound hS (lo := pre.1 - mre.2) (hi := pre.2 - mre.1) (x := z.re)
    (by rw [hz_re, mul_sub]; push_cast; linarith [hpre.1, hmre.2])
    (by rw [hz_re, mul_sub]; push_cast; linarith [hpre.2, hmre.1])
  have hi2 := sqIntIv_sound hS (lo := pnim.1 - mnim.2) (hi := pnim.2 - mnim.1) (x := -z.im)
    (by rw [hz_nim, mul_sub]; push_cast; linarith [hpnim.1, hmnim.2])
    (by rw [hz_nim, mul_sub]; push_cast; linarith [hpnim.2, hmnim.1])
  have hnsg_eq : NF ^ 2 * steeringGain NF ρ = z.re ^ 2 + (-z.im) ^ 2 := by
    rw [steeringGain_eq_div_sq hNF_pos ρ, mul_div_cancel₀ _ (sq_pos_of_pos hNF_pos).ne',
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnfg_eq : NF ^ 2 * focusingGain NF = (focusingAmp NF * NF) ^ 2 := by
    rw [focusingGain_def]; ring
  rw [hnfg_eq, hnsg_eq, mul_add]
  exact ⟨hnfg, ⟨by push_cast; linarith [hr2.1, hi2.1], by push_cast; linarith [hr2.2, hi2.2]⟩⟩

private theorem checkAsymPoint_sound {S Kf Kp Km nfN nfD npN npD nmN nmD : ℕ}
    (hS : 0 < S) (hnfN : 0 < nfN) (hnfD : 0 < nfD) (hnpD : 0 < npD) (hnmD : 0 < nmD)
    {ρ : ℝ}
    (hnp : nuPlusParam ((nfN : ℝ) / (nfD : ℝ)) ρ = (npN : ℝ) / (npD : ℝ))
    (hnm : nuMinusParam ((nfN : ℝ) / (nfD : ℝ)) ρ = (nmN : ℝ) / (nmD : ℝ))
    {wantPos : Bool}
    (hcert : checkAsymPoint S Kf Kp Km nfN nfD npN npD nmN nmD wantPos = true) :
    if wantPos then
      steeringGain ((nfN : ℝ) / (nfD : ℝ)) ρ < focusingGain ((nfN : ℝ) / (nfD : ℝ))
    else
      focusingGain ((nfN : ℝ) / (nfD : ℝ)) < steeringGain ((nfN : ℝ) / (nfD : ℝ)) ρ := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  simp only [checkAsymPoint, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨htf, htp⟩, htm⟩, hcmp⟩ := hcert
  have ⟨hnfg, hnsg⟩ := asymPointBounds_sound hS hnfN hnfD hnpD hnmD htf htp htm hnp hnm
  cases wantPos
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp ⊢
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left
      (hnfg.2.trans_lt ((Nat.cast_lt.mpr hcmp).trans_le hnsg.1)) hSr.le) (sq_nonneg _)
  · simp only [↓reduceIte, decide_eq_true_eq] at hcmp ⊢
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left
      (hnsg.2.trans_lt ((Nat.cast_lt.mpr hcmp).trans_le hnfg.1)) hSr.le) (sq_nonneg _)

/-- Corollary 1(b), multi-crossing witness near $\rho \approx 0.20$ (`cor:map`(b)):
at $\rho = 19 / 100$ ($0.19$), four certified alternating-sign points
$9/2 < 24/5 < 11/2 < 31/5$ yield at least three distinct positive crossings
$0 < x_1 < x_2 < x_3$ where $G_{\mathrm{foc}}(x_i) = G_{\mathrm{FF}}(x_i, 19/100)$. -/
theorem corollary_map_part_b_multi_crossing :
    ∃ x₁ x₂ x₃ : ℝ,
      0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      focusingGain x₁ = steeringGain x₁ (19 / 100) ∧
      focusingGain x₂ = steeringGain x₂ (19 / 100) ∧
      focusingGain x₃ = steeringGain x₃ (19 / 100) := by
  have hρ : (0 : ℝ) < 19 / 100 := by norm_num
  have hsym : symRatio (19 / 100 : ℝ) = 10361 / 3800 := by rw [symRatio_def]; norm_num
  have hpt : ∀ {Kf Kp Km nfN nfD : ℕ} {wantPos : Bool}, 0 < nfN → 0 < nfD →
      checkAsymPoint (10 ^ 16) Kf Kp Km nfN nfD (nfN * 14161) (nfD * 7600)
        (nfN * 6561) (nfD * 7600) wantPos = true →
      if wantPos then steeringGain ((nfN : ℝ) / (nfD : ℝ)) (19 / 100) <
          focusingGain ((nfN : ℝ) / (nfD : ℝ))
      else focusingGain ((nfN : ℝ) / (nfD : ℝ)) <
          steeringGain ((nfN : ℝ) / (nfD : ℝ)) (19 / 100) := by
    intro Kf Kp Km nfN nfD wantPos hN hD hc
    exact checkAsymPoint_sound (by positivity) hN hD (by positivity) (by positivity)
      (by rw [nuPlusParam_def, hsym]; push_cast; ring)
      (by rw [nuMinusParam_def, hsym]; push_cast; ring) hc
  have h1 : steeringGain (9 / 2 : ℝ) (19 / 100) < focusingGain (9 / 2 : ℝ) := by
    simpa using hpt (by norm_num) (by norm_num) cert_multi1
  have h2 : focusingGain (24 / 5 : ℝ) < steeringGain (24 / 5 : ℝ) (19 / 100) := by
    simpa using hpt (by norm_num) (by norm_num) cert_multi2
  have h3 : steeringGain (11 / 2 : ℝ) (19 / 100) < focusingGain (11 / 2 : ℝ) := by
    simpa using hpt (by norm_num) (by norm_num) cert_multi3
  have h4 : focusingGain (31 / 5 : ℝ) < steeringGain (31 / 5 : ℝ) (19 / 100) := by
    simpa using hpt (by norm_num) (by norm_num) cert_multi4
  let g : ℝ → ℝ := fun t ↦ focusingGain t - steeringGain t (19 / 100)
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((by rw [funext focusingGain_def]; exact continuous_focusingAmp.pow 2 :
        Continuous focusingGain).continuousOn).sub (continuousOn_steeringGain_Ioi hρ)
  have hroot : ∀ {a b : ℝ}, 0 < a → a < b → (0 < g a ∧ g b < 0 ∨ g a < 0 ∧ 0 < g b) →
      ∃ x ∈ Ioo a b, focusingGain x = steeringGain x (19 / 100) := by
    intro a b ha hab hsign
    have hc : ContinuousOn g (Icc a b) := hg_cont.mono fun t ht ↦ lt_of_lt_of_le ha ht.1
    rcases hsign with ⟨hga, hgb⟩ | ⟨hga, hgb⟩
    · obtain ⟨x, hx, hzx⟩ := intermediate_value_Icc' hab.le hc ⟨hgb.le, hga.le⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ by subst h; linarith,
        lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith⟩, sub_eq_zero.mp hzx⟩
    · obtain ⟨x, hx, hzx⟩ := intermediate_value_Icc hab.le hc ⟨hga.le, hgb.le⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ by subst h; linarith,
        lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith⟩, sub_eq_zero.mp hzx⟩
  obtain ⟨x₁, hx₁, heq₁⟩ := hroot (a := 9 / 2) (b := 24 / 5) (by norm_num) (by norm_num)
    (Or.inl ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩)
  obtain ⟨x₂, hx₂, heq₂⟩ := hroot (a := 24 / 5) (b := 11 / 2) (by norm_num) (by norm_num)
    (Or.inr ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩)
  obtain ⟨x₃, hx₃, heq₃⟩ := hroot (a := 11 / 2) (b := 31 / 5) (by norm_num) (by norm_num)
    (Or.inl ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩)
  exact ⟨x₁, x₂, x₃, lt_trans (by norm_num) hx₁.1, hx₁.2.trans hx₂.1, hx₂.2.trans hx₃.1,
    heq₁, heq₂, heq₃⟩

end

end Papers.arxiv_2606_28454
