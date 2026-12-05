module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance

/-!
# Higher-Dimensional Counterexamples to the Volume-Ratio Bound (`arXiv:2602.12868v1`, Section 3)

Formalization of Remark 3.2 of Tomasz Kobos and Marin Varivoda,
*A Complex Analogue of Spencer's Six Standard Deviations Theorem and the Complex Banach--Mazur
Distance* (`arXiv:2602.12868v1`, `PaperArxiv.tex`,
lines 306–333): for every integer `n ≥ 3`, there exists a complex `n × n` matrix `A` with
`‖A.det‖ = 1` and `‖Matrix.piLpCLM ℂ ⊤ 1 A‖ < n` (hence `‖A‖_{∞ → 1} < n * |det A|^(1/n)`),
showing that the `n = 2` volume inequality `‖A‖_{∞ → 1} ≥ 2 √|det A|` does not extend to
dimensions `n ≥ 3`.

## Main declarations

- `Papers.arxiv_2602_12868.A₃Raw`, `Papers.arxiv_2602_12868.A₃Raw_def`,
  `Papers.arxiv_2602_12868.A₃Raw_apply`.
- `Papers.arxiv_2602_12868.one_lt_norm_det_A₃Raw`.
- `Papers.arxiv_2602_12868.norm_piLpCLM_top_one_A₃Raw_le`.
- `Papers.arxiv_2602_12868.exists_matrix_norm_top_one_lt_card_mul_det`.
- `Papers.arxiv_2602_12868.exists_matrix_norm_top_one_lt_card_mul_det_rpow`.

## Source correspondence

Corresponds to `PaperArxiv.tex`, Section 3,
Remark 3.2 (lines 306–333).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12868

open Complex Real
open scoped ENNReal Matrix

/-- Explicit four-decimal-digit `3 × 3` complex matrix satisfying `1 < ‖A₃Raw.det‖` and
`‖Matrix.piLpCLM ℂ ⊤ 1 A₃Raw‖ ≤ 29999 / 10000 < 3`. -/
noncomputable def A₃Raw : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (-3857 / 10000 : ℂ) - 5131 / 10000 * Complex.I
    | 0, 1 => (1795 / 10000 : ℂ) - 5142 / 10000 * Complex.I
    | 0, 2 => (675 / 10000 : ℂ) - 5393 / 10000 * Complex.I
    | 1, 0 => (-179 / 10000 : ℂ) - 6519 / 10000 * Complex.I
    | 1, 1 => (-6798 / 10000 : ℂ) + 2941 / 10000 * Complex.I
    | 1, 2 => (611 / 10000 : ℂ) + 1143 / 10000 * Complex.I
    | 2, 0 => (-3182 / 10000 : ℂ) - 2582 / 10000 * Complex.I
    | 2, 1 => (2765 / 10000 : ℂ) - 2900 / 10000 * Complex.I
    | 2, 2 => (-1519 / 10000 : ℂ) + 8092 / 10000 * Complex.I

/-- Definitional formula for `A₃Raw`. -/
theorem A₃Raw_def :
    A₃Raw = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (-3857 / 10000 : ℂ) - 5131 / 10000 * Complex.I
      | 0, 1 => (1795 / 10000 : ℂ) - 5142 / 10000 * Complex.I
      | 0, 2 => (675 / 10000 : ℂ) - 5393 / 10000 * Complex.I
      | 1, 0 => (-179 / 10000 : ℂ) - 6519 / 10000 * Complex.I
      | 1, 1 => (-6798 / 10000 : ℂ) + 2941 / 10000 * Complex.I
      | 1, 2 => (611 / 10000 : ℂ) + 1143 / 10000 * Complex.I
      | 2, 0 => (-3182 / 10000 : ℂ) - 2582 / 10000 * Complex.I
      | 2, 1 => (2765 / 10000 : ℂ) - 2900 / 10000 * Complex.I
      | 2, 2 => (-1519 / 10000 : ℂ) + 8092 / 10000 * Complex.I :=
  rfl

/-- Entrywise evaluation of `A₃Raw`. -/
@[simp, grind =]
theorem A₃Raw_apply (i j : Fin 3) :
    A₃Raw i j = match i, j with
      | 0, 0 => (-3857 / 10000 : ℂ) - 5131 / 10000 * Complex.I
      | 0, 1 => (1795 / 10000 : ℂ) - 5142 / 10000 * Complex.I
      | 0, 2 => (675 / 10000 : ℂ) - 5393 / 10000 * Complex.I
      | 1, 0 => (-179 / 10000 : ℂ) - 6519 / 10000 * Complex.I
      | 1, 1 => (-6798 / 10000 : ℂ) + 2941 / 10000 * Complex.I
      | 1, 2 => (611 / 10000 : ℂ) + 1143 / 10000 * Complex.I
      | 2, 0 => (-3182 / 10000 : ℂ) - 2582 / 10000 * Complex.I
      | 2, 1 => (2765 / 10000 : ℂ) - 2900 / 10000 * Complex.I
      | 2, 2 => (-1519 / 10000 : ℂ) + 8092 / 10000 * Complex.I :=
  rfl

/-- The explicit matrix `A₃Raw` has determinant strictly exceeding `1` in modulus. -/
theorem one_lt_norm_det_A₃Raw : 1 < ‖A₃Raw.det‖ := by
  have hns : 1 < Complex.normSq A₃Raw.det := by
    rw [Matrix.det_fin_three, Complex.normSq_apply]
    norm_num [A₃Raw_apply]
  rw [Complex.norm_def, Real.lt_sqrt zero_le_one, one_pow]
  exact hns

/-! ### Exact rational certificate arithmetic and stereographic circle parameterization -/

private structure QRat where
  num : ℤ
  denPred : ℕ

private def QRat.den (q : QRat) : ℕ := q.denPred + 1
private def qOfInt (n : ℤ) : QRat := ⟨n, 0⟩
private def qmk (n : ℤ) (dPred : ℕ) : QRat := ⟨n, dPred⟩

private def qNorm (n : ℤ) (d : ℕ) : QRat :=
  let g := Nat.gcd n.natAbs d
  if g = 0 then ⟨0, 0⟩ else ⟨n / (g : ℤ), d / g - 1⟩

private def qAdd (a b : QRat) : QRat := ⟨a.num * b.den + b.num * a.den, a.den * b.den - 1⟩
private def qSub (a b : QRat) : QRat := ⟨a.num * b.den - b.num * a.den, a.den * b.den - 1⟩
private def qMul (a b : QRat) : QRat := ⟨a.num * b.num, a.den * b.den - 1⟩
private def qNeg (a : QRat) : QRat := ⟨-a.num, a.denPred⟩
private def qAbs (a : QRat) : QRat := ⟨(a.num.natAbs : ℤ), a.denPred⟩

private def qDiv (a b : QRat) : QRat :=
  if b.num = 0 then ⟨0, 0⟩
  else if 0 < b.num then ⟨a.num * b.den, a.den * b.num.natAbs - 1⟩
  else ⟨-a.num * b.den, a.den * b.num.natAbs - 1⟩

private def qLe (a b : QRat) : Bool := decide (a.num * b.den ≤ b.num * a.den)
private def qMax (a b : QRat) : QRat := if qLe a b then b else a
private def qReduce (a : QRat) : QRat := qNorm a.num a.den

private def qcAdd (a b : QRat × QRat) : QRat × QRat := (qAdd a.1 b.1, qAdd a.2 b.2)
private def qcMul (a b : QRat × QRat) : QRat × QRat :=
  (qSub (qMul a.1 b.1) (qMul a.2 b.2), qAdd (qMul a.1 b.2) (qMul a.2 b.1))
private def qcConj (a : QRat × QRat) : QRat × QRat := (a.1, qNeg a.2)
private def qcNormSq (a : QRat × QRat) : QRat := qAdd (qMul a.1 a.1) (qMul a.2 a.2)

private def A0Q (i : Nat) : QRat × QRat := match i with
  | 0 => (qmk (-3857) 9999, qmk (-5131) 9999)
  | 1 => (qmk (-179) 9999, qmk (-6519) 9999)
  | _ => (qmk (-3182) 9999, qmk (-2582) 9999)

private def A1Q (i : Nat) : QRat × QRat := match i with
  | 0 => (qmk 1795 9999, qmk (-5142) 9999)
  | 1 => (qmk (-6798) 9999, qmk 2941 9999)
  | _ => (qmk 2765 9999, qmk (-2900) 9999)

private def A2Q (i : Nat) : QRat × QRat := match i with
  | 0 => (qmk 675 9999, qmk (-5393) 9999)
  | 1 => (qmk 611 9999, qmk 1143 9999)
  | _ => (qmk (-1519) 9999, qmk 8092 9999)

private def A1ubQ (i : Nat) : QRat := match i with
  | 0 => qmk 545 999 | 1 => qmk 741 999 | _ => qmk 401 999

private def A2ubQ (i : Nat) : QRat := match i with
  | 0 => qmk 544 999 | 1 => qmk 130 999 | _ => qmk 824 999

private def stereoQ (t : QRat) : QRat × QRat :=
  let n2 := t.num * t.num
  let d2 := (t.den : ℤ) * (t.den : ℤ)
  let den := (d2 + n2).natAbs
  (qNorm (d2 - n2) den, qNorm (2 * t.num * (t.den : ℤ)) den)

private def stereoDerivQ (c : QRat) : QRat × QRat :=
  let n2 := c.num * c.num
  let d2 := (c.den : ℤ) * (c.den : ℤ)
  let sum2 := (d2 + n2).natAbs
  let den := sum2 * sum2
  (qNorm (-4 * c.num * (c.den : ℤ) * d2) den, qNorm (2 * d2 * (d2 - n2)) den)

private def bsearchSqrtAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, lo, _ => lo
  | k + 1, p, q, lo, hi =>
      let mid := (lo + hi + 1) / 2
      if mid * mid * q ≤ p then bsearchSqrtAux k p q mid hi
      else bsearchSqrtAux k p q lo (mid - 1)

private def approxSqrtQ (q : QRat) : QRat :=
  let p := q.num.natAbs * 100000000
  let s := bsearchSqrtAux 16 p q.den 0 32768
  qmk (s : ℤ) 9999

private def stepRow (u1 u2 du1 du2 : QRat × QRat) (rx ry dx dy : QRat) (i : Nat) :
    QRat × QRat × QRat :=
  let z0 := qcAdd (A0Q i) (qcAdd (qcMul (A1Q i) u1) (qcMul (A2Q i) u2))
  let z0n := (qReduce z0.1, qReduce z0.2)
  let ns0 := qReduce (qcNormSq z0n)
  let a := qMax (qmk 1 99) (approxSqrtQ ns0)
  let a2 := qMul a a
  let twoA := qMul (qOfInt 2) a
  let c0 := qReduce (qDiv (qAdd a2 ns0) twoA)
  let lx := qReduce (qDiv (qcMul (qcConj z0n) (qcMul (A1Q i) du1)).1 a)
  let ly := qReduce (qDiv (qcMul (qcConj z0n) (qcMul (A2Q i) du2)).1 a)
  let rem := qReduce (qMul (qDiv (qAdd a2 ns0) (qMul (qOfInt 2) a2))
    (qAdd (qMul (A1ubQ i) rx) (qMul (A2ubQ i) ry)))
  let dsq := qReduce (qDiv (qMul (qOfInt 2)
    (qAdd (qMul (qcNormSq (A1Q i)) dx) (qMul (qcNormSq (A2Q i)) dy))) twoA)
  (qReduce (qAdd c0 (qAdd rem dsq)), lx, ly)

private def checkLeafQ (s1 s2 x0 x1 y0 y1 : QRat) : Bool :=
  let cx := qNorm (x0.num * x1.den + x1.num * x0.den) (2 * x0.den * x1.den)
  let hx := qNorm (x1.num * x0.den - x0.num * x1.den) (2 * x0.den * x1.den)
  let cy := qNorm (y0.num * y1.den + y1.num * y0.den) (2 * y0.den * y1.den)
  let hy := qNorm (y1.num * y0.den - y0.num * y1.den) (2 * y0.den * y1.den)
  let scx := stereoQ cx
  let scy := stereoQ cy
  let u1 := (qMul s1 scx.1, qMul s1 scx.2)
  let u2 := (qMul s2 scy.1, qMul s2 scy.2)
  let dscx := stereoDerivQ cx
  let dscy := stereoDerivQ cy
  let du1 := (qMul s1 dscx.1, qMul s1 dscx.2)
  let du2 := (qMul s2 dscy.1, qMul s2 dscy.2)
  let rx := qReduce (qDiv (qMul (qOfInt 2) (qMul hx hx)) (qAdd (qOfInt 1) (qMul cx cx)))
  let ry := qReduce (qDiv (qMul (qOfInt 2) (qMul hy hy)) (qAdd (qOfInt 1) (qMul cy cy)))
  let dx := qMul (qOfInt 2) rx
  let dy := qMul (qOfInt 2) ry
  let r0 := stepRow u1 u2 du1 du2 rx ry dx dy 0
  let r1 := stepRow u1 u2 du1 du2 rx ry dx dy 1
  let r2 := stepRow u1 u2 du1 du2 rx ry dx dy 2
  let constTot := qAdd r0.1 (qAdd r1.1 r2.1)
  let lxTot := qReduce (qAdd r0.2.1 (qAdd r1.2.1 r2.2.1))
  let lyTot := qReduce (qAdd r0.2.2 (qAdd r1.2.2 r2.2.2))
  qLe (qAdd constTot (qAdd (qMul (qAbs lxTot) hx) (qMul (qAbs lyTot) hy))) (qmk 29999 9999)

private inductive CertTree where
  | leaf : CertTree
  | splitX : CertTree → CertTree → CertTree
  | splitY : CertTree → CertTree → CertTree

private abbrev tL := CertTree.leaf
private abbrev tX := CertTree.splitX
private abbrev tY := CertTree.splitY

private def checkTreeQ (s1 s2 : QRat) : CertTree → QRat → QRat → QRat → QRat → Bool
  | .leaf, x0, x1, y0, y1 => checkLeafQ s1 s2 x0 x1 y0 y1
  | .splitX l r, x0, x1, y0, y1 =>
      let xm := qNorm (x0.num * x1.den + x1.num * x0.den) (2 * x0.den * x1.den)
      checkTreeQ s1 s2 l x0 xm y0 y1 && checkTreeQ s1 s2 r xm x1 y0 y1
  | .splitY l r, x0, x1, y0, y1 =>
      let ym := qNorm (y0.num * y1.den + y1.num * y0.den) (2 * y0.den * y1.den)
      checkTreeQ s1 s2 l x0 x1 y0 ym && checkTreeQ s1 s2 r x0 x1 ym y1

private noncomputable def qToReal (q : QRat) : ℝ := (q.num : ℝ) / (q.den : ℝ)
private noncomputable def qcToComplex (q : QRat × QRat) : ℂ :=
  (qToReal q.1 : ℂ) + (qToReal q.2 : ℂ) * Complex.I

private lemma qDen_pos (q : QRat) : 0 < q.den := Nat.succ_pos q.denPred
private lemma qDen_ne_zero (q : QRat) : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qDen_pos q).ne'

private lemma qToReal_qOfInt (n : ℤ) : qToReal (qOfInt n) = (n : ℝ) := by
  simp [qToReal, qOfInt, QRat.den]

private lemma qToReal_qmk (n : ℤ) (dPred : ℕ) :
    qToReal (qmk n dPred) = (n : ℝ) / ((dPred + 1 : ℕ) : ℝ) := rfl

private lemma qToReal_qNorm (n : ℤ) {d : ℕ} (hd : 0 < d) :
    qToReal (qNorm n d) = (n : ℝ) / (d : ℝ) := by
  dsimp [qNorm]
  set g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg_ne : g ≠ 0 := hg_pos.ne'
  split_ifs with hg0
  · exact (hg_ne hg0).elim
  have hdvd_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hdvd_n : (g : ℤ) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hdiv_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hdvd_d) hg_pos
  have hden : (⟨n / (g : ℤ), d / g - 1⟩ : QRat).den = d / g := by
    dsimp [QRat.den]; exact Nat.sub_add_cancel hdiv_pos
  rw [qToReal, hden]
  obtain ⟨k, hk⟩ := hdvd_n
  have hnk : n / (g : ℤ) = k := by
    rw [hk, Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr hg_ne)]
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [hnk, hk, Nat.cast_div hdvd_d hgR]
  push_cast
  field_simp [hgR, hdR]

private lemma qToReal_qReduce (a : QRat) : qToReal (qReduce a) = qToReal a :=
  qToReal_qNorm a.num (qDen_pos a)

private lemma qToReal_qAdd (a b : QRat) : qToReal (qAdd a b) = qToReal a + qToReal b := by
  have hpos : 0 < a.den * b.den := Nat.mul_pos (qDen_pos a) (qDen_pos b)
  have hden : (qAdd a b).den = a.den * b.den := by
    dsimp [qAdd, QRat.den]; exact Nat.sub_add_cancel hpos
  rw [qToReal, hden]; simp only [qAdd, qToReal, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]; field_simp [qDen_ne_zero a, qDen_ne_zero b]

private lemma qToReal_qSub (a b : QRat) : qToReal (qSub a b) = qToReal a - qToReal b := by
  have hpos : 0 < a.den * b.den := Nat.mul_pos (qDen_pos a) (qDen_pos b)
  have hden : (qSub a b).den = a.den * b.den := by
    dsimp [qSub, QRat.den]; exact Nat.sub_add_cancel hpos
  rw [qToReal, hden]; simp only [qSub, qToReal, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]; field_simp [qDen_ne_zero a, qDen_ne_zero b]

private lemma qToReal_qMul (a b : QRat) : qToReal (qMul a b) = qToReal a * qToReal b := by
  have hpos : 0 < a.den * b.den := Nat.mul_pos (qDen_pos a) (qDen_pos b)
  have hden : (qMul a b).den = a.den * b.den := by
    dsimp [qMul, QRat.den]; exact Nat.sub_add_cancel hpos
  rw [qToReal, hden]; simp only [qMul, qToReal, Int.cast_mul, Nat.cast_mul]
  field_simp [qDen_ne_zero a, qDen_ne_zero b]

private lemma qToReal_qNeg (a : QRat) : qToReal (qNeg a) = -qToReal a := by
  simp [qNeg, qToReal, QRat.den, neg_div]

private lemma qToReal_qAbs (a : QRat) : qToReal (qAbs a) = |qToReal a| := by
  simp only [qAbs, qToReal, QRat.den]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (a.denPred + 1 : ℕ)),
    Int.cast_natCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma qToReal_qDiv {a b : QRat} (hb : b.num ≠ 0) :
    qToReal (qDiv a b) = qToReal a / qToReal b := by
  dsimp [qDiv]
  have hnat_pos : 0 < b.num.natAbs := Int.natAbs_pos.mpr hb
  have hmul_pos : 0 < a.den * b.num.natAbs := Nat.mul_pos (qDen_pos a) hnat_pos
  have hbn : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  split_ifs with hb0 hpos
  · exact (hb hb0).elim
  · have hden : (⟨a.num * ↑b.den, a.den * b.num.natAbs - 1⟩ : QRat).den = a.den * b.num.natAbs := by
      dsimp [QRat.den]; exact Nat.sub_add_cancel hmul_pos
    have hnat : (b.num.natAbs : ℝ) = (b.num : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hpos.le]
    rw [qToReal, hden, qToReal, qToReal]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnat]
    field_simp [qDen_ne_zero a, qDen_ne_zero b, hbn]
  · have hneg : b.num ≤ 0 := le_of_not_gt hpos
    have hden :
        (⟨-a.num * ↑b.den, a.den * b.num.natAbs - 1⟩ : QRat).den = a.den * b.num.natAbs := by
      dsimp [QRat.den]; exact Nat.sub_add_cancel hmul_pos
    have hnat : (b.num.natAbs : ℝ) = -(b.num : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg, Int.cast_neg]
    rw [qToReal, hden, qToReal, qToReal]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, hnat]
    field_simp [qDen_ne_zero a, qDen_ne_zero b, hbn]

private lemma qLe_toReal {a b : QRat} (h : qLe a b = true) : qToReal a ≤ qToReal b := by
  have ha : (0 : ℝ) < a.den := Nat.cast_pos.mpr (qDen_pos a)
  have hb : (0 : ℝ) < b.den := Nat.cast_pos.mpr (qDen_pos b)
  rw [qToReal, qToReal, div_le_div_iff₀ ha hb]
  simp only [qLe, decide_eq_true_eq] at h
  exact_mod_cast h

private lemma qToReal_qMax (a b : QRat) : qToReal (qMax a b) = max (qToReal a) (qToReal b) := by
  dsimp [qMax]
  split_ifs with h
  · exact (max_eq_right (qLe_toReal h)).symm
  · have hlt : qToReal b < qToReal a := by
      by_contra! hle
      apply h
      simp only [qLe, decide_eq_true_eq]
      have ha : (0 : ℝ) < a.den := Nat.cast_pos.mpr (qDen_pos a)
      have hb : (0 : ℝ) < b.den := Nat.cast_pos.mpr (qDen_pos b)
      exact_mod_cast (div_le_div_iff₀ ha hb).mp hle
    exact (max_eq_left hlt.le).symm

private lemma qNum_ne_zero_of_pos {a : QRat} (ha : 0 < qToReal a) : a.num ≠ 0 := by
  intro h0
  have hreal : qToReal a = 0 := by simp [qToReal, h0]
  linarith

private lemma qcToComplex_qcAdd (a b : QRat × QRat) :
    qcToComplex (qcAdd a b) = qcToComplex a + qcToComplex b := by
  simp only [qcToComplex, qcAdd, qToReal_qAdd]; push_cast; ring

private lemma qcToComplex_qcMul (a b : QRat × QRat) :
    qcToComplex (qcMul a b) = qcToComplex a * qcToComplex b := by
  apply Complex.ext <;> simp [qcToComplex, qcMul, qToReal_qSub, qToReal_qAdd, qToReal_qMul]

private lemma qcToComplex_qcConj (a : QRat × QRat) :
    qcToComplex (qcConj a) = star (qcToComplex a) := by
  apply Complex.ext <;> simp [qcToComplex, qcConj, qToReal_qNeg, RCLike.star_def]

private lemma qToReal_qcNormSq (a : QRat × QRat) :
    qToReal (qcNormSq a) = ‖qcToComplex a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [qcToComplex, qcNormSq, qToReal_qAdd, qToReal_qMul]

private lemma qcToComplex_A0Q (i : Fin 3) : qcToComplex (A0Q i.1) = A₃Raw i 0 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [qcToComplex, A0Q, qToReal, qmk, QRat.den, A₃Raw_apply]

private lemma qcToComplex_A1Q (i : Fin 3) : qcToComplex (A1Q i.1) = A₃Raw i 1 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [qcToComplex, A1Q, qToReal, qmk, QRat.den, A₃Raw_apply]

private lemma qcToComplex_A2Q (i : Fin 3) : qcToComplex (A2Q i.1) = A₃Raw i 2 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [qcToComplex, A2Q, qToReal, qmk, QRat.den, A₃Raw_apply]

private lemma norm_A₃Raw_col1_le (i : Fin 3) : ‖A₃Raw i 1‖ ≤ qToReal (A1ubQ i.1) := by
  have hsq : Complex.normSq (A₃Raw i 1) ≤ (qToReal (A1ubQ i.1)) ^ 2 := by
    fin_cases i <;>
      norm_num [A₃Raw_apply, Complex.normSq_apply, A1ubQ, qToReal, qmk, QRat.den]
  have hpos : 0 ≤ qToReal (A1ubQ i.1) := by
    fin_cases i <;> norm_num [A1ubQ, qToReal, qmk, QRat.den]
  rw [Complex.norm_def]
  exact Real.sqrt_le_iff.mpr ⟨hpos, hsq⟩

private lemma norm_A₃Raw_col2_le (i : Fin 3) : ‖A₃Raw i 2‖ ≤ qToReal (A2ubQ i.1) := by
  have hsq : Complex.normSq (A₃Raw i 2) ≤ (qToReal (A2ubQ i.1)) ^ 2 := by
    fin_cases i <;>
      norm_num [A₃Raw_apply, Complex.normSq_apply, A2ubQ, qToReal, qmk, QRat.den]
  have hpos : 0 ≤ qToReal (A2ubQ i.1) := by
    fin_cases i <;> norm_num [A2ubQ, qToReal, qmk, QRat.den]
  rw [Complex.norm_def]
  exact Real.sqrt_le_iff.mpr ⟨hpos, hsq⟩

/-! ### Stereographic circle parameterization and analytic Taylor / AM–GM bounds -/

private noncomputable def stereo (t : ℝ) : ℂ :=
  (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) + (((2 * t) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I

private noncomputable def stereoDeriv (c : ℝ) : ℂ :=
  (((-4 * c) / (1 + c ^ 2) ^ 2 : ℝ) : ℂ) +
    (((2 * (1 - c ^ 2)) / (1 + c ^ 2) ^ 2 : ℝ) : ℂ) * Complex.I

private noncomputable def stereoRem (c h : ℝ) : ℂ :=
  stereo (c + h) - stereo c - stereoDeriv c * (h : ℂ)

private lemma one_sub_mul_I_ne_zero (t : ℝ) : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

private lemma norm_one_sub_mul_I_sq (t : ℝ) :
    ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma one_le_norm_one_sub_mul_I (t : ℝ) :
    1 ≤ ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ := by
  have hsq : (1 : ℝ) ^ 2 ≤ ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [norm_one_sub_mul_I_sq]; nlinarith [sq_nonneg t]
  nlinarith [norm_nonneg ((1 : ℂ) - (t : ℂ) * Complex.I)]

private lemma stereo_eq_div (t : ℝ) :
    stereo t = (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) := by
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff (one_sub_mul_I_ne_zero t)]
  apply Complex.ext
  · dsimp [stereo]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      one_re, one_im]
    field_simp [hd]; ring
  · dsimp [stereo]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      one_re, one_im]
    field_simp [hd]; ring

private lemma stereoDeriv_eq_div (c : ℝ) :
    stereoDeriv c = (2 * Complex.I) / (1 - (c : ℂ) * Complex.I) ^ 2 := by
  have hd : 1 + c ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff (pow_ne_zero 2 (one_sub_mul_I_ne_zero c)), show (2 : ℂ) = 1 + 1 by norm_num]
  apply Complex.ext
  · dsimp [stereoDeriv]
    simp only [pow_two, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, one_re, one_im]
    field_simp [hd]; ring
  · dsimp [stereoDeriv]
    simp only [pow_two, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, one_re, one_im]
    field_simp [hd]; ring

private lemma stereo_sub_stereo (c h : ℝ) :
    stereo (c + h) - stereo c =
      (2 * (h : ℂ) * Complex.I) /
        ((1 - ((c + h : ℝ) : ℂ) * Complex.I) * (1 - (c : ℂ) * Complex.I)) := by
  have h1 := one_sub_mul_I_ne_zero (c + h)
  have h2 := one_sub_mul_I_ne_zero c
  rw [stereo_eq_div, stereo_eq_div, div_sub_div _ _ h1 h2]
  congr 1
  push_cast
  ring

private lemma norm_sq_stereo_sub_le (c h : ℝ) :
    ‖stereo (c + h) - stereo c‖ ^ 2 ≤ 4 * h ^ 2 / (1 + c ^ 2) := by
  rw [stereo_sub_stereo, norm_div, div_pow, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow,
    mul_pow]
  simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_I]
  rw [norm_one_sub_mul_I_sq c]
  have h1 : 1 ≤ ‖(1 : ℂ) - ((c + h : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
    have := one_le_norm_one_sub_mul_I (c + h)
    nlinarith
  have hden_pos : 0 < ‖(1 : ℂ) - ((c + h : ℝ) : ℂ) * Complex.I‖ ^ 2 * (1 + c ^ 2) := by
    positivity
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have hle : 2 ^ 2 * h ^ 2 * 1 ^ 2 ≤ 4 * h ^ 2 * ‖(1 : ℂ) - ((c + h : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
    nlinarith [sq_nonneg h, h1]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + c ^ 2)

private lemma norm_stereoRem_le (c h : ℝ) :
    ‖stereoRem c h‖ ≤ 2 * h ^ 2 / (1 + c ^ 2) := by
  have hrem : stereoRem c h =
      (-2 * (h : ℂ) ^ 2) /
        ((1 - ((c + h : ℝ) : ℂ) * Complex.I) * (1 - (c : ℂ) * Complex.I) ^ 2) := by
    have h1 := one_sub_mul_I_ne_zero (c + h)
    have h2 := one_sub_mul_I_ne_zero c
    have hleft :
        (2 * (h : ℂ) * Complex.I) /
            ((1 - ((c + h : ℝ) : ℂ) * Complex.I) * (1 - (c : ℂ) * Complex.I)) =
          (2 * (h : ℂ) * Complex.I * (1 - (c : ℂ) * Complex.I)) /
            ((1 - ((c + h : ℝ) : ℂ) * Complex.I) * (1 - (c : ℂ) * Complex.I) ^ 2) := by
      rw [div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 (pow_ne_zero 2 h2))]; ring
    have hright :
        (2 * Complex.I) / (1 - (c : ℂ) * Complex.I) ^ 2 * (h : ℂ) =
          (2 * (h : ℂ) * Complex.I * (1 - ((c + h : ℝ) : ℂ) * Complex.I)) /
            ((1 - ((c + h : ℝ) : ℂ) * Complex.I) * (1 - (c : ℂ) * Complex.I) ^ 2) := by
      rw [div_mul_eq_mul_div,
        div_eq_div_iff (pow_ne_zero 2 h2) (mul_ne_zero h1 (pow_ne_zero 2 h2))]
      ring
    dsimp [stereoRem]
    rw [stereo_sub_stereo, stereoDeriv_eq_div, hleft, hright, ← sub_div]
    congr 1
    push_cast
    calc 2 * (h : ℂ) * Complex.I * (1 - (c : ℂ) * Complex.I) -
          2 * (h : ℂ) * Complex.I * (1 - ((c : ℂ) + (h : ℂ)) * Complex.I)
        = 2 * (h : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -2 * (h : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hrem, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_mul, norm_pow, norm_one_sub_mul_I_sq c]
  have h1 := one_le_norm_one_sub_mul_I (c + h)
  have hc_pos : 0 < 1 + c ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hc_pos]
  have hle : 2 * h ^ 2 ≤ 2 * h ^ 2 * ‖(1 : ℂ) - ((c + h : ℝ) : ℂ) * Complex.I‖ := by
    nlinarith [sq_nonneg h, h1]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle hc_pos.le

private lemma exists_sign_stereo_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ t ∈ Set.Icc (-1 : ℝ) 1, z = (s : ℂ) * stereo t := by
  have stereo_of_re_nonneg (w : ℂ) (hw : ‖w‖ = 1) (hwre : 0 ≤ w.re) :
      ∃ t ∈ Set.Icc (-1 : ℝ) 1, w = stereo t := by
    set t : ℝ := w.im / (1 + w.re)
    have hnormSq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [hw, one_pow, Complex.normSq_apply] at this
      linarith [sq w.re, sq w.im]
    have hden_pos : 0 < 1 + w.re := by linarith
    have ht_sq : t ^ 2 ≤ 1 := by
      dsimp [t]; rw [div_pow, div_le_one (by positivity)]; nlinarith
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc]; constructor <;> nlinarith
    refine ⟨t, ht_mem, Complex.ext ?_ ?_⟩
    · simp only [stereo, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      dsimp [t]; field_simp [hden_pos.ne']; nlinarith
    · simp only [stereo, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      dsimp [t]; field_simp [hden_pos.ne']; linear_combination w.im * hnormSq
  by_cases hre : 0 ≤ z.re
  · obtain ⟨t, ht, hzt⟩ := stereo_of_re_nonneg z hz hre
    exact ⟨1, Or.inl rfl, t, ht, by simpa using hzt⟩
  · have hneg_re : 0 ≤ (-z).re := by simp; linarith
    obtain ⟨t, ht, hzt⟩ := stereo_of_re_nonneg (-z) (by simpa using hz) hneg_re
    refine ⟨-1, Or.inr rfl, t, ht, ?_⟩
    rw [show z = -(-z) from (neg_neg z).symm, hzt]; push_cast; ring

private lemma norm_add_le_amgm (z₀ D : ℂ) {a : ℝ} (ha : 0 < a) :
    ‖z₀ + D‖ ≤ (a ^ 2 + ‖z₀‖ ^ 2) / (2 * a) + (star z₀ * D).re / a + ‖D‖ ^ 2 / (2 * a) := by
  have h1 : 2 * a * ‖z₀ + D‖ ≤ a ^ 2 + ‖z₀ + D‖ ^ 2 := by nlinarith [sq_nonneg (a - ‖z₀ + D‖)]
  have hre : (z₀ * star D).re = (star z₀ * D).re := by simp [RCLike.star_def, mul_comm]
  have h2 : ‖z₀ + D‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * (star z₀ * D).re + ‖D‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, ← hre]
    simp [RCLike.star_def]; ring
  have h2a : 0 < 2 * a := by positivity
  have hle : ‖z₀ + D‖ ≤ (a ^ 2 + (‖z₀‖ ^ 2 + 2 * (star z₀ * D).re + ‖D‖ ^ 2)) / (2 * a) := by
    rw [h2] at h1; exact (le_div_iff₀' h2a).mpr h1
  refine hle.trans_eq ?_
  field_simp [ha.ne']
  ring

private lemma qcToComplex_stereoQ (t : QRat) :
    qcToComplex (stereoQ t) = stereo (qToReal t) := by
  dsimp [stereoQ]
  have hden_ge : (1 : ℤ) ≤ (t.den : ℤ) * (t.den : ℤ) + t.num * t.num := by
    have h1 : (1 : ℤ) ≤ (t.den : ℤ) := by exact_mod_cast qDen_pos t
    nlinarith [mul_self_nonneg t.num]
  have hden_pos : 0 < ((t.den : ℤ) * (t.den : ℤ) + t.num * t.num).natAbs :=
    Int.natAbs_pos.mpr (by linarith)
  have hnat : ((((t.den : ℤ) * (t.den : ℤ) + t.num * t.num).natAbs : ℕ) : ℤ) =
      (t.den : ℤ) * (t.den : ℤ) + t.num * t.num := Int.natAbs_of_nonneg (by linarith)
  have hcast : (((((t.den : ℤ) * (t.den : ℤ) + t.num * t.num).natAbs : ℕ) : ℝ)) =
      (t.den : ℝ) ^ 2 + (t.num : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, hnat]; push_cast; ring
  have hden_r : (t.den : ℝ) ≠ 0 := qDen_ne_zero t
  have hsum_r : (t.den : ℝ) ^ 2 + (t.num : ℝ) ^ 2 ≠ 0 := by positivity
  have h1c_r : 1 + qToReal t ^ 2 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [qcToComplex, stereo, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, qToReal_qNorm _ hden_pos, hcast]
    dsimp [qToReal]; push_cast; field_simp [hden_r, hsum_r, h1c_r]
  · simp only [qcToComplex, stereo, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, zero_add, qToReal_qNorm _ hden_pos, hcast]
    dsimp [qToReal]; push_cast; field_simp [hden_r, hsum_r, h1c_r]

private lemma qcToComplex_stereoDerivQ (c : QRat) :
    qcToComplex (stereoDerivQ c) = stereoDeriv (qToReal c) := by
  dsimp [stereoDerivQ]
  have hden_ge : (1 : ℤ) ≤ (c.den : ℤ) * (c.den : ℤ) + c.num * c.num := by
    have h1 : (1 : ℤ) ≤ (c.den : ℤ) := by exact_mod_cast qDen_pos c
    nlinarith [mul_self_nonneg c.num]
  have hsum_pos : 0 < ((c.den : ℤ) * (c.den : ℤ) + c.num * c.num).natAbs :=
    Int.natAbs_pos.mpr (by linarith)
  have hden_pos :
      0 < ((c.den : ℤ) * (c.den : ℤ) + c.num * c.num).natAbs *
        ((c.den : ℤ) * (c.den : ℤ) + c.num * c.num).natAbs := Nat.mul_pos hsum_pos hsum_pos
  have hnat : ((((c.den : ℤ) * (c.den : ℤ) + c.num * c.num).natAbs : ℕ) : ℤ) =
      (c.den : ℤ) * (c.den : ℤ) + c.num * c.num := Int.natAbs_of_nonneg (by linarith)
  have hcast :
      ((((((c.den : ℤ) * (c.den : ℤ) + c.num * c.num).natAbs *
        ((c.den : ℤ) * (c.den : ℤ) + c.num * c.num).natAbs : ℕ) : ℝ))) =
        ((c.den : ℝ) ^ 2 + (c.num : ℝ) ^ 2) ^ 2 := by
    rw [Nat.cast_mul, ← Int.cast_natCast, hnat]; push_cast; ring
  have hden_r : (c.den : ℝ) ≠ 0 := qDen_ne_zero c
  have hsum_r : (c.den : ℝ) ^ 2 + (c.num : ℝ) ^ 2 ≠ 0 := by positivity
  have h1c_r : 1 + qToReal c ^ 2 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [qcToComplex, stereoDeriv, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero, qToReal_qNorm _ hden_pos, hcast]
    dsimp [qToReal]; push_cast; field_simp [hden_r, hsum_r, h1c_r]
  · simp only [qcToComplex, stereoDeriv, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
      I_re, mul_zero, add_zero, zero_add, qToReal_qNorm _ hden_pos, hcast]
    dsimp [qToReal]; push_cast; field_simp [hden_r, hsum_r, h1c_r]

private lemma stepRow_rem_bound (i : Fin 3) {s1 s2 : ℂ} (hs1 : ‖s1‖ = 1) (hs2 : ‖s2‖ = 1)
    {cx hxR cy hyR x y a : ℝ} (ha : 0 < a) {z₀ R : ℂ}
    (hR : R = A₃Raw i 1 * (s1 * stereoRem cx (x - cx)) +
      A₃Raw i 2 * (s2 * stereoRem cy (y - cy)))
    (hz0_le : ‖z₀‖ ≤ (a ^ 2 + ‖z₀‖ ^ 2) / (2 * a))
    (hx : (x - cx) ^ 2 ≤ hxR ^ 2) (hy : (y - cy) ^ 2 ≤ hyR ^ 2)
    {rxQ ryQ : QRat}
    (hrx : qToReal rxQ = 2 * hxR ^ 2 / (1 + cx ^ 2))
    (hry : qToReal ryQ = 2 * hyR ^ 2 / (1 + cy ^ 2)) :
    (star z₀ * R).re / a ≤
      ((a ^ 2 + ‖z₀‖ ^ 2) / (2 * a ^ 2)) *
        (qToReal (A1ubQ i.1) * qToReal rxQ + qToReal (A2ubQ i.1) * qToReal ryQ) := by
  have hrem_norm : ‖R‖ ≤ qToReal (A1ubQ i.1) * qToReal rxQ + qToReal (A2ubQ i.1) * qToReal ryQ := by
    have hr1 : ‖A₃Raw i 1 * (s1 * stereoRem cx (x - cx))‖ ≤ qToReal (A1ubQ i.1) * qToReal rxQ := by
      rw [norm_mul, norm_mul, hs1, one_mul, hrx]
      exact mul_le_mul (norm_A₃Raw_col1_le i) ((norm_stereoRem_le cx (x - cx)).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_A₃Raw_col1_le i))
    have hr2 : ‖A₃Raw i 2 * (s2 * stereoRem cy (y - cy))‖ ≤ qToReal (A2ubQ i.1) * qToReal ryQ := by
      rw [norm_mul, norm_mul, hs2, one_mul, hry]
      exact mul_le_mul (norm_A₃Raw_col2_le i) ((norm_stereoRem_le cy (y - cy)).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_A₃Raw_col2_le i))
    rw [hR]; exact (norm_add_le _ _).trans (add_le_add hr1 hr2)
  have hre_le : (star z₀ * R).re ≤ ‖z₀‖ * ‖R‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  calc (star z₀ * R).re / a ≤ (‖z₀‖ * ‖R‖) / a := div_le_div_of_nonneg_right hre_le ha.le
    _ = (‖z₀‖ / a) * ‖R‖ := by ring
    _ ≤ ((a ^ 2 + ‖z₀‖ ^ 2) / (2 * a ^ 2)) *
          (qToReal (A1ubQ i.1) * qToReal rxQ + qToReal (A2ubQ i.1) * qToReal ryQ) := by
        refine mul_le_mul ?_ hrem_norm (norm_nonneg _) (by positivity)
        calc ‖z₀‖ / a ≤ ((a ^ 2 + ‖z₀‖ ^ 2) / (2 * a)) / a :=
              div_le_div_of_nonneg_right hz0_le ha.le
          _ = (a ^ 2 + ‖z₀‖ ^ 2) / (2 * a ^ 2) := by field_simp [ha.ne']

private lemma stepRow_quad_bound (i : Fin 3) {s1 s2 : ℂ} (hs1 : ‖s1‖ = 1) (hs2 : ‖s2‖ = 1)
    {cx hxR cy hyR x y a : ℝ} (ha : 0 < a) {D : ℂ}
    (hD : D = A₃Raw i 1 * (s1 * (stereo x - stereo cx)) +
      A₃Raw i 2 * (s2 * (stereo y - stereo cy)))
    (hx : (x - cx) ^ 2 ≤ hxR ^ 2) (hy : (y - cy) ^ 2 ≤ hyR ^ 2)
    {dxQ dyQ : QRat}
    (hdx : qToReal dxQ = 4 * hxR ^ 2 / (1 + cx ^ 2))
    (hdy : qToReal dyQ = 4 * hyR ^ 2 / (1 + cy ^ 2)) :
    ‖D‖ ^ 2 / (2 * a) ≤
      (2 * (‖A₃Raw i 1‖ ^ 2 * qToReal dxQ + ‖A₃Raw i 2‖ ^ 2 * qToReal dyQ)) / (2 * a) := by
  set u := ‖A₃Raw i 1 * (s1 * (stereo x - stereo cx))‖
  set v := ‖A₃Raw i 2 * (s2 * (stereo y - stereo cy))‖
  have htri : ‖D‖ ≤ u + v := hD ▸ norm_add_le _ _
  have hD2 : ‖D‖ ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    have hsq : ‖D‖ ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (u - v)]
  have hd1 : u ^ 2 ≤ ‖A₃Raw i 1‖ ^ 2 * qToReal dxQ := by
    dsimp [u]; rw [norm_mul, norm_mul, hs1, one_mul, mul_pow, hdx]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [show x = cx + (x - cx) by ring]
    exact (norm_sq_stereo_sub_le cx (x - cx)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hd2 : v ^ 2 ≤ ‖A₃Raw i 2‖ ^ 2 * qToReal dyQ := by
    dsimp [v]; rw [norm_mul, norm_mul, hs2, one_mul, mul_pow, hdy]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [show y = cy + (y - cy) by ring]
    exact (norm_sq_stereo_sub_le cy (y - cy)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  exact div_le_div_of_nonneg_right (hD2.trans (by linarith)) (by positivity)

private lemma stepRow_sound (i : Fin 3) (s1Q s2Q cxQ hxQ cyQ hyQ rxQ ryQ dxQ dyQ : QRat)
    (hs1 : qToReal s1Q = 1 ∨ qToReal s1Q = -1) (hs2 : qToReal s2Q = 1 ∨ qToReal s2Q = -1)
    (hrx : qToReal rxQ = 2 * qToReal hxQ ^ 2 / (1 + qToReal cxQ ^ 2))
    (hry : qToReal ryQ = 2 * qToReal hyQ ^ 2 / (1 + qToReal cyQ ^ 2))
    (hdx : qToReal dxQ = 4 * qToReal hxQ ^ 2 / (1 + qToReal cxQ ^ 2))
    (hdy : qToReal dyQ = 4 * qToReal hyQ ^ 2 / (1 + qToReal cyQ ^ 2))
    {x y : ℝ} (hx : |x - qToReal cxQ| ≤ qToReal hxQ) (hy : |y - qToReal cyQ| ≤ qToReal hyQ) :
    let u1Q := (qMul s1Q (stereoQ cxQ).1, qMul s1Q (stereoQ cxQ).2)
    let u2Q := (qMul s2Q (stereoQ cyQ).1, qMul s2Q (stereoQ cyQ).2)
    let du1Q := (qMul s1Q (stereoDerivQ cxQ).1, qMul s1Q (stereoDerivQ cxQ).2)
    let du2Q := (qMul s2Q (stereoDerivQ cyQ).1, qMul s2Q (stereoDerivQ cyQ).2)
    let res := stepRow u1Q u2Q du1Q du2Q rxQ ryQ dxQ dyQ i.1
    ‖A₃Raw i 0 + A₃Raw i 1 * ((qToReal s1Q : ℂ) * stereo x) +
        A₃Raw i 2 * ((qToReal s2Q : ℂ) * stereo y)‖ ≤
      qToReal res.1 + qToReal res.2.1 * (x - qToReal cxQ) +
        qToReal res.2.2 * (y - qToReal cyQ) := by
  intro u1Q u2Q du1Q du2Q res
  set cx := qToReal cxQ; set hxR := qToReal hxQ
  set cy := qToReal cyQ; set hyR := qToReal hyQ
  set s1 : ℂ := (qToReal s1Q : ℂ); set s2 : ℂ := (qToReal s2Q : ℂ)
  have hmul_c (q : QRat) (p : QRat × QRat) (w : ℂ) (hp : qcToComplex p = w) :
      qcToComplex (qMul q p.1, qMul q p.2) = (qToReal q : ℂ) * w := by
    rw [← hp]; apply Complex.ext <;> simp [qcToComplex, qToReal_qMul]
  have hu1_eq := hmul_c s1Q (stereoQ cxQ) (stereo cx) (qcToComplex_stereoQ cxQ)
  have hu2_eq := hmul_c s2Q (stereoQ cyQ) (stereo cy) (qcToComplex_stereoQ cyQ)
  have hdu1_eq := hmul_c s1Q (stereoDerivQ cxQ) (stereoDeriv cx) (qcToComplex_stereoDerivQ cxQ)
  have hdu2_eq := hmul_c s2Q (stereoDerivQ cyQ) (stereoDeriv cy) (qcToComplex_stereoDerivQ cyQ)
  set z0Q := qcAdd (A0Q i.1) (qcAdd (qcMul (A1Q i.1) u1Q) (qcMul (A2Q i.1) u2Q))
  set z0nQ := (qReduce z0Q.1, qReduce z0Q.2)
  set ns0Q := qReduce (qcNormSq z0nQ)
  set aQ := qMax (qmk 1 99) (approxSqrtQ ns0Q)
  have hz0_eq : qcToComplex z0nQ =
      A₃Raw i 0 + A₃Raw i 1 * (s1 * stereo cx) + A₃Raw i 2 * (s2 * stereo cy) := by
    have hz0n : qcToComplex z0nQ = qcToComplex z0Q := by simp [z0nQ, qcToComplex, qToReal_qReduce]
    rw [hz0n]; dsimp [z0Q]
    rw [qcToComplex_qcAdd, qcToComplex_qcAdd, qcToComplex_qcMul, qcToComplex_qcMul,
      qcToComplex_A0Q i, qcToComplex_A1Q i, qcToComplex_A2Q i, hu1_eq, hu2_eq]
    dsimp only [s1, s2]; rw [add_assoc]; rfl
  set z₀ := qcToComplex z0nQ
  have hns0_eq : qToReal ns0Q = ‖z₀‖ ^ 2 := by rw [qToReal_qReduce, qToReal_qcNormSq]
  have ha_ge : (1 / 100 : ℝ) ≤ qToReal aQ := by
    rw [qToReal_qMax]; exact le_trans (by norm_num [qToReal, qmk, QRat.den]) (le_max_left _ _)
  set a := qToReal aQ
  have ha_pos : 0 < a := by linarith
  have ha_num_ne : aQ.num ≠ 0 := qNum_ne_zero_of_pos ha_pos
  have h2_eq : qToReal (qOfInt 2) = 2 := by norm_num [qToReal_qOfInt]
  have h2a_num_ne : (qMul (qOfInt 2) aQ).num ≠ 0 :=
    qNum_ne_zero_of_pos (by rw [qToReal_qMul, h2_eq]; positivity)
  have h2a2_num_ne : (qMul (qOfInt 2) (qMul aQ aQ)).num ≠ 0 :=
    qNum_ne_zero_of_pos (by rw [qToReal_qMul, qToReal_qMul, h2_eq]; positivity)
  set dtx := x - cx; set dty := y - cy
  set L : ℂ := A₃Raw i 1 * (s1 * stereoDeriv cx) * (dtx : ℂ) +
    A₃Raw i 2 * (s2 * stereoDeriv cy) * (dty : ℂ)
  set R : ℂ := A₃Raw i 1 * (s1 * stereoRem cx dtx) + A₃Raw i 2 * (s2 * stereoRem cy dty)
  set D : ℂ := A₃Raw i 1 * (s1 * (stereo x - stereo cx)) +
    A₃Raw i 2 * (s2 * (stereo y - stereo cy))
  have hDR : D = L + R := by
    have hrx : stereo x - stereo cx = stereoDeriv cx * (dtx : ℂ) + stereoRem cx dtx := by
      have hx' : cx + dtx = x := by dsimp [dtx]; ring
      dsimp [stereoRem]; rw [hx']; ring
    have hry : stereo y - stereo cy = stereoDeriv cy * (dty : ℂ) + stereoRem cy dty := by
      have hy' : cy + dty = y := by dsimp [dty]; ring
      dsimp [stereoRem]; rw [hy']; ring
    dsimp [D, L, R]; rw [hrx, hry]; ring
  have hz_sum : A₃Raw i 0 + A₃Raw i 1 * (s1 * stereo x) + A₃Raw i 2 * (s2 * stereo y) =
      z₀ + D := by rw [hz0_eq]; dsimp [D]; ring
  have hamgm := norm_add_le_amgm z₀ D ha_pos
  rw [← hz_sum] at hamgm
  have hs1_norm : ‖s1‖ = 1 := by rcases hs1 with h1 | h1 <;> simp [s1, h1]
  have hs2_norm : ‖s2‖ = 1 := by rcases hs2 with h2 | h2 <;> simp [s2, h2]
  have hre_split : (star z₀ * D).re / a = (star z₀ * L).re / a + (star z₀ * R).re / a := by
    rw [hDR, mul_add, add_re, add_div]
  have hlin_eq : (star z₀ * L).re / a = qToReal res.2.1 * dtx + qToReal res.2.2 * dty := by
    have hlx_eq : qToReal res.2.1 =
        (star z₀ * (A₃Raw i 1 * (s1 * stereoDeriv cx))).re / a := by
      change qToReal (qReduce (qDiv (qcMul (qcConj z0nQ) (qcMul (A1Q i.1) du1Q)).1 aQ)) = _
      rw [qToReal_qReduce, qToReal_qDiv ha_num_ne]
      have hprod : qcToComplex (qcMul (qcConj z0nQ) (qcMul (A1Q i.1) du1Q)) =
          star z₀ * (A₃Raw i 1 * (s1 * stereoDeriv cx)) := by
        rw [qcToComplex_qcMul, qcToComplex_qcConj, qcToComplex_qcMul, qcToComplex_A1Q i, hdu1_eq]
      simpa [qcToComplex] using congrArg (· / a) (congrArg Complex.re hprod)
    have hly_eq : qToReal res.2.2 =
        (star z₀ * (A₃Raw i 2 * (s2 * stereoDeriv cy))).re / a := by
      change qToReal (qReduce (qDiv (qcMul (qcConj z0nQ) (qcMul (A2Q i.1) du2Q)).1 aQ)) = _
      rw [qToReal_qReduce, qToReal_qDiv ha_num_ne]
      have hprod : qcToComplex (qcMul (qcConj z0nQ) (qcMul (A2Q i.1) du2Q)) =
          star z₀ * (A₃Raw i 2 * (s2 * stereoDeriv cy)) := by
        rw [qcToComplex_qcMul, qcToComplex_qcConj, qcToComplex_qcMul, qcToComplex_A2Q i, hdu2_eq]
      simpa [qcToComplex] using congrArg (· / a) (congrArg Complex.re hprod)
    rw [hlx_eq, hly_eq]
    have hLm : star z₀ * L =
        (star z₀ * (A₃Raw i 1 * (s1 * stereoDeriv cx))) * (dtx : ℂ) +
        (star z₀ * (A₃Raw i 2 * (s2 * stereoDeriv cy))) * (dty : ℂ) := by dsimp [L]; ring
    rw [hLm, add_re, mul_re, mul_re]; simp [add_div]; ring
  have hz0_le : ‖z₀‖ ≤ (a ^ 2 + ‖z₀‖ ^ 2) / (2 * a) := by
    have : 2 * a * ‖z₀‖ ≤ a ^ 2 + ‖z₀‖ ^ 2 := by nlinarith [sq_nonneg (a - ‖z₀‖)]
    exact (le_div_iff₀' (by positivity : 0 < 2 * a)).mpr this
  have hdtx_sq : dtx ^ 2 ≤ hxR ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg dtx) hx 2; rwa [sq_abs] at this
  have hdty_sq : dty ^ 2 ≤ hyR ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg dty) hy 2; rwa [sq_abs] at this
  have hR_bound := stepRow_rem_bound i hs1_norm hs2_norm ha_pos rfl hz0_le hdtx_sq hdty_sq hrx hry
  have hD_sq_bound := stepRow_quad_bound i hs1_norm hs2_norm ha_pos rfl hdtx_sq hdty_sq hdx hdy
  have hres1_eq : qToReal res.1 = (a ^ 2 + ‖z₀‖ ^ 2) / (2 * a) +
      ((a ^ 2 + ‖z₀‖ ^ 2) / (2 * a ^ 2)) *
        (qToReal (A1ubQ i.1) * qToReal rxQ + qToReal (A2ubQ i.1) * qToReal ryQ) +
      (2 * (‖A₃Raw i 1‖ ^ 2 * qToReal dxQ + ‖A₃Raw i 2‖ ^ 2 * qToReal dyQ)) / (2 * a) := by
    have hres1_def :
        res.1 = qReduce (qAdd (qReduce (qDiv (qAdd (qMul aQ aQ) ns0Q) (qMul (qOfInt 2) aQ)))
          (qAdd (qReduce (qMul (qDiv (qAdd (qMul aQ aQ) ns0Q) (qMul (qOfInt 2) (qMul aQ aQ)))
              (qAdd (qMul (A1ubQ i.1) rxQ) (qMul (A2ubQ i.1) ryQ))))
            (qReduce (qDiv (qMul (qOfInt 2)
              (qAdd (qMul (qcNormSq (A1Q i.1)) dxQ) (qMul (qcNormSq (A2Q i.1)) dyQ)))
              (qMul (qOfInt 2) aQ))))) := rfl
    rw [hres1_def]
    simp only [qToReal_qReduce, qToReal_qAdd, qToReal_qMul, qToReal_qDiv h2a_num_ne,
      qToReal_qDiv h2a2_num_ne, hns0_eq, qToReal_qcNormSq, qcToComplex_A1Q i, qcToComplex_A2Q i,
      h2_eq]
    ring
  linarith [hamgm, hre_split, hlin_eq, hR_bound, hD_sq_bound, hres1_eq]

private lemma one_add_sq_num_ne_zero (c : QRat) : (qAdd (qOfInt 1) (qMul c c)).num ≠ 0 := by
  dsimp [qAdd, qOfInt, qMul, QRat.den]
  have h1 : (1 : ℤ) ≤ ((c.denPred + 1) * (c.denPred + 1) : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos c.denPred) (Nat.succ_pos c.denPred)
  nlinarith [mul_self_nonneg c.num]

private lemma qToReal_midpoint (a b : QRat) :
    qToReal (qNorm (a.num * b.den + b.num * a.den) (2 * a.den * b.den)) =
      (qToReal a + qToReal b) / 2 := by
  have hpos : 0 < 2 * a.den * b.den :=
    Nat.mul_pos (Nat.mul_pos (by decide) (qDen_pos a)) (qDen_pos b)
  rw [qToReal_qNorm _ hpos]
  dsimp [qToReal]; push_cast; field_simp [qDen_ne_zero a, qDen_ne_zero b]

private lemma qToReal_halfdiff (a b : QRat) :
    qToReal (qNorm (b.num * a.den - a.num * b.den) (2 * a.den * b.den)) =
      (qToReal b - qToReal a) / 2 := by
  have hpos : 0 < 2 * a.den * b.den :=
    Nat.mul_pos (Nat.mul_pos (by decide) (qDen_pos a)) (qDen_pos b)
  rw [qToReal_qNorm _ hpos]
  dsimp [qToReal]; push_cast; field_simp [qDen_ne_zero a, qDen_ne_zero b]

private lemma checkLeafQ_sound {s1Q s2Q x0 x1 y0 y1 : QRat}
    (hs1 : qToReal s1Q = 1 ∨ qToReal s1Q = -1) (hs2 : qToReal s2Q = 1 ∨ qToReal s2Q = -1)
    (hcheck : checkLeafQ s1Q s2Q x0 x1 y0 y1 = true) :
    ∀ x ∈ Set.Icc (qToReal x0) (qToReal x1), ∀ y ∈ Set.Icc (qToReal y0) (qToReal y1),
      ∑ i : Fin 3, ‖A₃Raw i 0 + A₃Raw i 1 * ((qToReal s1Q : ℂ) * stereo x) +
        A₃Raw i 2 * ((qToReal s2Q : ℂ) * stereo y)‖ ≤ 29999 / 10000 := by
  intro x hx y hy
  dsimp [checkLeafQ] at hcheck
  set cxQ := qNorm (x0.num * x1.den + x1.num * x0.den) (2 * x0.den * x1.den)
  set hxQ := qNorm (x1.num * x0.den - x0.num * x1.den) (2 * x0.den * x1.den)
  set cyQ := qNorm (y0.num * y1.den + y1.num * y0.den) (2 * y0.den * y1.den)
  set hyQ := qNorm (y1.num * y0.den - y0.num * y1.den) (2 * y0.den * y1.den)
  have hcx_eq := qToReal_midpoint x0 x1
  have hhx_eq := qToReal_halfdiff x0 x1
  have hcy_eq := qToReal_midpoint y0 y1
  have hhy_eq := qToReal_halfdiff y0 y1
  have hdx_abs : |x - qToReal cxQ| ≤ qToReal hxQ := by
    rw [show qToReal cxQ = (qToReal x0 + qToReal x1) / 2 from hcx_eq,
      show qToReal hxQ = (qToReal x1 - qToReal x0) / 2 from hhx_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdy_abs : |y - qToReal cyQ| ≤ qToReal hyQ := by
    rw [show qToReal cyQ = (qToReal y0 + qToReal y1) / 2 from hcy_eq,
      show qToReal hyQ = (qToReal y1 - qToReal y0) / 2 from hhy_eq, abs_le]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  set rxQ := qReduce (qDiv (qMul (qOfInt 2) (qMul hxQ hxQ)) (qAdd (qOfInt 1) (qMul cxQ cxQ)))
  set ryQ := qReduce (qDiv (qMul (qOfInt 2) (qMul hyQ hyQ)) (qAdd (qOfInt 1) (qMul cyQ cyQ)))
  set dxQ := qMul (qOfInt 2) rxQ
  set dyQ := qMul (qOfInt 2) ryQ
  have h2_eq : qToReal (qOfInt 2) = 2 := by norm_num [qToReal_qOfInt]
  have h1_eq : qToReal (qOfInt 1) = 1 := by norm_num [qToReal_qOfInt]
  have hrx_eq : qToReal rxQ = 2 * qToReal hxQ ^ 2 / (1 + qToReal cxQ ^ 2) := by
    rw [qToReal_qReduce, qToReal_qDiv (one_add_sq_num_ne_zero cxQ), qToReal_qMul, qToReal_qMul,
      qToReal_qAdd, qToReal_qMul, h2_eq, h1_eq, sq, sq]
  have hry_eq : qToReal ryQ = 2 * qToReal hyQ ^ 2 / (1 + qToReal cyQ ^ 2) := by
    rw [qToReal_qReduce, qToReal_qDiv (one_add_sq_num_ne_zero cyQ), qToReal_qMul, qToReal_qMul,
      qToReal_qAdd, qToReal_qMul, h2_eq, h1_eq, sq, sq]
  have hdx_eq : qToReal dxQ = 4 * qToReal hxQ ^ 2 / (1 + qToReal cxQ ^ 2) := by
    rw [qToReal_qMul, hrx_eq, h2_eq]; ring
  have hdy_eq : qToReal dyQ = 4 * qToReal hyQ ^ 2 / (1 + qToReal cyQ ^ 2) := by
    rw [qToReal_qMul, hry_eq, h2_eq]; ring
  have hrow (i : Fin 3) :=
    stepRow_sound i s1Q s2Q cxQ hxQ cyQ hyQ rxQ ryQ dxQ dyQ hs1 hs2
      hrx_eq hry_eq hdx_eq hdy_eq hdx_abs hdy_abs
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
  have hle_real := qLe_toReal hcheck
  have hrhs_eq : qToReal (qmk 29999 9999) = 29999 / 10000 := by
    norm_num [qToReal, qmk, QRat.den]
  rw [hrhs_eq] at hle_real
  simp only [qToReal_qAdd, qToReal_qMul, qToReal_qAbs, qToReal_qReduce] at hle_real
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  set u1Q := (qMul s1Q (stereoQ cxQ).1, qMul s1Q (stereoQ cxQ).2)
  set u2Q := (qMul s2Q (stereoQ cyQ).1, qMul s2Q (stereoQ cyQ).2)
  set du1Q := (qMul s1Q (stereoDerivQ cxQ).1, qMul s1Q (stereoDerivQ cxQ).2)
  set du2Q := (qMul s2Q (stereoDerivQ cyQ).1, qMul s2Q (stereoDerivQ cyQ).2)
  set r0 := stepRow u1Q u2Q du1Q du2Q rxQ ryQ dxQ dyQ 0
  set r1 := stepRow u1Q u2Q du1Q du2Q rxQ ryQ dxQ dyQ 1
  set r2 := stepRow u1Q u2Q du1Q du2Q rxQ ryQ dxQ dyQ 2
  set lxTot : ℝ := qToReal r0.2.1 + (qToReal r1.2.1 + qToReal r2.2.1)
  set lyTot : ℝ := qToReal r0.2.2 + (qToReal r1.2.2 + qToReal r2.2.2)
  have hlx : lxTot * (x - qToReal cxQ) ≤ |lxTot| * qToReal hxQ :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_abs (abs_nonneg _))
  have hly : lyTot * (y - qToReal cyQ) ≤ |lyTot| * qToReal hyQ :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_abs (abs_nonneg _))
  dsimp only [lxTot, lyTot, r0, r1, r2, u1Q, u2Q, du1Q, du2Q] at hlx hly
  linarith

private lemma checkTreeQ_sound {s1Q s2Q : QRat}
    (hs1 : qToReal s1Q = 1 ∨ qToReal s1Q = -1) (hs2 : qToReal s2Q = 1 ∨ qToReal s2Q = -1)
    (t : CertTree) :
    ∀ x0 x1 y0 y1 : QRat, checkTreeQ s1Q s2Q t x0 x1 y0 y1 = true →
      ∀ x ∈ Set.Icc (qToReal x0) (qToReal x1), ∀ y ∈ Set.Icc (qToReal y0) (qToReal y1),
        ∑ i : Fin 3, ‖A₃Raw i 0 + A₃Raw i 1 * ((qToReal s1Q : ℂ) * stereo x) +
          A₃Raw i 2 * ((qToReal s2Q : ℂ) * stereo y)‖ ≤ 29999 / 10000 := by
  induction t with
  | leaf =>
      intro x0 x1 y0 y1 hcheck
      exact checkLeafQ_sound hs1 hs2 hcheck
  | splitX l r ihl ihr =>
      intro x0 x1 y0 y1 hcheck x hx y hy
      dsimp [checkTreeQ] at hcheck; rw [Bool.and_eq_true] at hcheck
      rcases le_total x (qToReal (qNorm (x0.num * x1.den + x1.num * x0.den)
          (2 * x0.den * x1.den))) with hxl | hxr
      · exact ihl x0 _ y0 y1 hcheck.1 x ⟨hx.1, hxl⟩ y hy
      · exact ihr _ x1 y0 y1 hcheck.2 x ⟨hxr, hx.2⟩ y hy
  | splitY l r ihl ihr =>
      intro x0 x1 y0 y1 hcheck x hx y hy
      dsimp [checkTreeQ] at hcheck; rw [Bool.and_eq_true] at hcheck
      rcases le_total y (qToReal (qNorm (y0.num * y1.den + y1.num * y0.den)
          (2 * y0.den * y1.den))) with hyl | hyr
      · exact ihl x0 x1 y0 _ hcheck.1 x hx y ⟨hy.1, hyl⟩
      · exact ihr x0 x1 _ y1 hcheck.2 x hx y ⟨hyr, hy.2⟩

/-! ### Verified subdivision certificate trees on `[-1, 1]^2` -/

private def treeMML : CertTree := (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX tL
    tL))) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX tL
    tL))) (tX (tY (tX tL tL) (tX tL (tY tL tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY
    (tX tL tL) (tX tL tL))))))) (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL))) (tY
    (tX (tY (tX tL tL) tL) (tY (tX (tY tL tL) (tY (tX tL tL) tL)) (tX tL (tY tL tL)))) (tX (tY tL
    tL) (tY tL tL)))))
private def treeMMR : CertTree := (tY (tX (tY (tX (tY tL (tX tL tL)) (tY tL tL)) (tX (tY (tX (tY
    tL tL) (tY tL tL)) (tX (tY (tX tL (tY tL tL)) (tX (tY tL tL) (tY tL (tX tL tL)))) (tY (tX (tY
    tL tL) (tY tL tL)) (tX (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX (tY tL
    tL) (tY tL tL))))))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY (tX (tY tL tL) tL) (tX (tY (tX tL
    tL) (tX (tY tL tL) (tY tL tL))) (tY tL (tX tL tL)))) (tY tL (tX (tY tL tL) tL)))))) (tY (tX
    (tY tL tL) tL) (tX (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY tL (tX tL tL))))) (tX (tY
    (tX (tY (tX (tY (tX (tY tL tL) (tY (tX tL tL) tL)) (tX tL (tY tL tL))) (tY (tX (tY (tX (tY tL
    tL) (tY tL tL)) (tX tL (tY tL tL))) (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX tL
    tL))) (tX (tY tL tL) (tY (tX tL tL) tL)))) (tX (tY tL tL) (tY (tX tL (tY tL tL)) tL)))) (tX
    (tY tL tL) (tY (tX tL tL) tL))) (tY (tX (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY tL (tX
    tL tL))) (tX (tY (tX tL tL) tL) (tY (tX tL tL) tL))) (tY (tX (tY tL tL) tL) (tX (tY tL tL)
    tL))) (tX (tY (tX (tY tL tL) (tY tL tL)) tL) (tY (tX (tY tL tL) tL) tL))) (tY (tX (tY tL tL)
    (tY tL tL)) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX (tY tL tL) tL) tL) (tY (tX tL tL) tL))))
    (tX (tY (tX tL tL) tL) (tY (tX tL tL) tL))) (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY tL
    tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX tL tL))) (tX (tY (tX tL tL) tL) (tY tL
    tL)))))
private def treeMPL : CertTree := (tY (tX (tY (tX (tY tL (tX (tY tL tL) tL)) (tY tL (tX tL tL)))
    (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL
    tL))) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL
    (tX tL tL)) (tY tL tL))))) (tY (tX (tY tL (tX tL tL)) (tY (tX tL tL) (tX (tY tL tL) (tY tL
    tL)))) (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY tL tL) (tY
    tL (tX tL (tY tL tL)))) (tX (tY tL tL) (tY (tX tL (tY tL tL)) (tX tL (tY tL tL)))))))) (tX (tY
    (tX (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY tL (tX tL tL))) (tX (tY (tX (tY tL tL) tL)
    (tX (tY tL tL) tL)) (tY (tX tL tL) (tX tL tL)))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL)
    (tY tL tL)))) (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL tL) tL)) (tX (tY tL tL) (tY tL
    tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL))))) (tY (tX (tY (tX (tY tL tL)
    tL) (tX (tY tL tL) tL)) (tY tL tL)) (tX (tY (tX (tY tL tL) tL) (tX tL tL)) (tY tL tL)))) (tX
    (tY (tX (tY (tX (tY tL tL) (tY tL tL)) tL) (tY (tX tL tL) tL)) (tX (tY tL tL) (tY tL tL))) (tY
    (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) tL)))) (tY (tX (tY (tX (tY tL tL) (tY tL tL)) (tX
    (tY tL tL) (tY tL tL))) (tY (tX (tY tL tL) (tY (tX tL tL) tL)) (tX tL (tY tL tL)))) (tX (tY
    (tX (tY tL tL) tL) (tX tL tL)) (tY (tX tL tL) (tX tL (tY tL tL)))))))
private def treeMPR : CertTree := (tY (tX (tY (tX (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY
    (tX tL tL) (tX tL tL))) (tX (tY (tX (tY tL (tX (tY tL tL) (tY tL tL))) (tY tL (tX (tY tL tL)
    (tY tL tL)))) (tX (tY (tX (tY tL (tX tL tL)) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL)))) (tX
    (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL))))) (tY
    (tX (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY tL (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX
    (tY (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX tL tL))) (tX (tY (tX tL tL) tL) (tY (tX tL (tY
    tL tL)) (tX tL tL)))) (tY (tX (tY (tX tL tL) (tX (tY tL tL) tL)) (tY tL (tX tL tL))) (tX (tY
    (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX tL tL)))))))) (tY (tX (tY tL (tX tL tL)) (tY tL tL))
    (tX (tY (tX (tY tL (tX tL tL)) (tY tL tL)) (tX (tY (tX (tY tL tL) tL) (tX (tY tL tL) (tY tL
    tL))) (tY tL (tX tL tL)))) (tY (tX tL tL) (tX (tY tL tL) tL)))))) (tY (tX (tY tL (tX tL tL))
    (tY tL (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX (tY tL tL) tL) (tX (tY tL tL) (tY tL tL))) (tY
    tL (tX tL tL))))) (tX (tY (tX (tY (tX (tY (tX (tY tL tL) (tY (tX tL tL) tL)) (tX tL tL)) (tY
    (tX (tY (tX (tY tL tL) (tY tL tL)) (tX tL tL)) (tY (tX (tY tL tL) (tY tL tL)) (tX tL tL))) (tX
    (tY tL tL) (tY tL tL)))) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY (tX (tY (tX (tY tL tL) (tY tL
    tL)) (tX tL tL)) (tY (tX tL tL) tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY tL tL) tL) (tX tL
    tL))) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX tL tL) tL) (tY (tX tL tL) tL))) (tY (tX (tY (tX
    (tY tL tL) (tY tL tL)) (tX (tY tL tL) tL)) (tY (tX tL tL) (tX tL tL))) (tX (tY tL tL) (tY tL
    tL)))))
private def treePML : CertTree := (tY (tX (tY (tX tL (tY tL tL)) (tX (tY tL tL) (tY tL tL))) (tY
    (tX (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL tL) (tY (tX tL (tY tL tL)) (tX tL tL))) (tX (tY
    tL tL) (tY (tX tL tL) tL)))) (tX (tY tL (tX tL tL)) (tY (tX tL (tY tL tL)) (tX tL tL))))) (tX
    (tY (tX (tY (tX tL tL) tL) (tY (tX tL tL) (tX tL tL))) (tX (tY tL tL) (tY (tX tL tL) (tX tL
    tL)))) (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY
    (tX tL tL) (tX tL tL))))) (tX (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL tL) (tY (tX tL tL) (tX
    tL tL))) (tX tL (tY (tX tL tL) tL)))))))
private def treePMRL : CertTree := (tX (tY (tX (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX
    (tY tL tL) (tY (tX tL tL) tL)) (tX tL (tY tL tL)))) (tX (tY tL tL) (tY (tX tL tL) tL))) (tY
    (tX (tY (tX (tY (tX tL tL) tL) (tY (tX tL tL) tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY tL
    tL) (tY tL tL)) (tX (tY tL tL) tL))) (tX (tY (tX tL tL) tL) (tY (tX tL tL) tL)))) (tX (tY (tX
    tL (tY tL tL)) (tX tL tL)) (tY (tX (tY tL tL) (tY tL tL)) (tX tL tL)))) (tY (tX (tY (tX (tY
    (tX tL tL) (tX tL tL)) (tY tL tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX tL tL))) (tX
    (tY (tX tL tL) tL) (tY tL tL)))) (tX (tY (tX (tY tL tL) (tY tL tL)) (tX tL tL)) (tY (tX (tY tL
    tL) (tY tL tL)) (tX tL tL)))) (tY (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL
    tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX tL tL))) (tX (tY (tX (tY tL tL) tL) (tX tL tL)) (tY
    (tX tL tL) tL))))
private def treePMRR : CertTree := (tX (tY (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY (tX tL tL)
    (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX (tY tL tL) tL)))) (tY (tX (tY tL tL) tL) (tX
    (tY tL (tX tL tL)) (tY tL tL)))) (tX (tY (tX (tY (tX (tY tL tL) (tY tL (tX tL tL))) (tX (tY tL
    tL) (tY (tX tL tL) (tX tL tL)))) (tY (tX (tY tL (tX tL tL)) (tY tL (tX tL tL))) (tX (tY (tX tL
    (tY tL tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL)))))) (tX (tY
    (tX (tY tL tL) (tY (tX tL tL) (tX tL tL))) (tX tL (tY tL tL))) (tY (tX (tY (tX (tY tL tL) (tY
    tL tL)) (tX tL (tY tL tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL)))) (tX
    (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL tL) (tY tL tL)) (tX tL (tY tL tL))))))) (tY (tX (tY
    (tX (tY tL tL) tL) (tX (tY tL (tX tL tL)) (tY tL tL))) (tY tL (tX tL tL))) (tX (tY (tX (tY (tX
    (tY tL tL) tL) (tX (tY tL tL) tL)) (tY tL (tX tL tL))) (tX (tY (tX (tY tL tL) tL) (tX tL tL))
    (tY (tX tL tL) (tX tL tL)))) (tY (tX (tY tL tL) tL) (tX (tY tL tL) tL)))))) (tY (tX (tY (tX tL
    (tY tL tL)) (tX tL tL)) (tY tL tL)) (tX (tY (tX (tY tL tL) tL) (tX (tY tL tL) (tY tL tL))) (tY
    tL (tX tL tL)))))
private def treePPL : CertTree := (tY (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY (tX tL
    tL) tL))) (tY (tX (tY tL tL) (tY (tX tL (tY tL tL)) (tX tL tL))) (tX (tY tL tL) (tY (tX tL tL)
    (tX tL tL))))) (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY (tX
    tL tL) (tX tL tL)) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX tL tL) (tX tL tL))
    (tY (tX (tY tL tL) (tY (tX tL tL) (tX tL (tY tL tL)))) (tX (tY tL tL) (tY (tX tL (tY tL tL))
    (tX tL (tY tL tL)))))))))
private def treePPRL : CertTree := (tX (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL
    tL) (tY (tX tL tL) (tX tL tL))) (tX tL (tY tL tL)))) (tX (tY tL tL) (tY (tX tL tL) (tX tL
    tL)))) (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX tL tL))) (tX (tY (tX tL
    tL) tL) (tY tL tL))) (tY (tX (tY tL tL) tL) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX (tY tL
    tL) (tY tL tL)) (tX tL (tY tL tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL
    tL)))))) (tX (tY (tX (tY tL tL) (tY tL tL)) (tX tL (tY tL tL))) (tY (tX (tY (tX tL tL) tL) (tY
    (tX tL (tY tL tL)) (tX tL tL))) (tX (tY tL tL) (tY (tX tL tL) tL))))) (tY (tX (tY (tX (tY (tX
    tL tL) (tX tL tL)) (tY tL tL)) (tX (tY (tX (tY tL tL) tL) (tX (tY tL tL) tL)) (tY tL (tX tL
    tL)))) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX (tY (tX (tY tL tL) tL) (tX (tY
    tL tL) (tY tL tL))) (tY (tX (tY tL tL) tL) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX tL (tY tL
    tL)) (tX tL (tY tL tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL))))) (tY (tX
    (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY tL (tX tL tL))) (tX (tY (tX (tY tL tL) (tY tL
    tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL
    tL))))))))
private def treePPRRL : CertTree := (tY (tX (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL
    tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL (tX tL tL))))) (tX (tY (tX (tY (tX
    tL tL) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX (tY
    (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX tL tL) (tX tL
    tL)) (tY (tX (tY tL tL) (tY (tX tL tL) (tX tL tL))) (tX (tY tL tL) (tY (tX tL tL) (tX tL
    tL)))))) (tY (tX (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX (tY tL tL)
    tL))) (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL tL) (tX tL tL))) (tX (tY (tX tL tL)
    (tX tL tL)) (tY (tX tL tL) (tX tL tL)))) (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL
    tL))))))) (tY (tX (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX tL tL))) (tX
    (tY (tX (tY tL (tX tL tL)) (tY tL tL)) (tX (tY (tX tL tL) (tX tL tL)) (tY tL tL))) (tY (tX (tY
    tL tL) tL) (tX tL tL))))))
private def treePPRRR : CertTree := (tY (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL tL)
    (tY tL tL)) (tX (tY tL tL) (tY tL tL)))) (tX (tY (tX tL tL) (tX tL tL)) (tY (tX (tY tL tL) (tY
    tL tL)) (tX (tY tL tL) (tY tL tL))))) (tY (tX (tY (tX (tY tL (tX tL tL)) (tY (tX tL tL) (tX tL
    (tY tL tL)))) (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL (tY tL tL)) (tX tL (tY tL tL))))) (tY
    (tX (tY (tX tL tL) (tX (tY tL tL) (tY tL tL))) (tY (tX tL tL) (tX (tY tL tL) (tY tL tL)))) (tX
    (tY (tX (tY tL tL) (tY tL tL)) (tX (tY tL tL) (tY tL tL))) (tY (tX (tY tL tL) (tY tL tL)) (tX
    (tY tL tL) (tY tL tL)))))) (tX (tY (tX (tY tL tL) (tY (tX tL tL) (tX tL tL))) (tX (tY tL tL)
    (tY tL tL))) (tY (tX (tY (tX (tY tL tL) (tY tL tL)) (tX tL tL)) (tY (tX (tY tL tL) (tY tL tL))
    (tX tL tL))) (tX (tY tL tL) (tY tL tL)))))) (tX (tY (tX (tY (tX tL tL) (tX tL tL)) (tY (tX tL
    (tY tL tL)) (tX tL tL))) (tX (tY (tX tL tL) (tX tL tL)) (tY tL tL))) (tY (tX (tY (tX (tY tL
    tL) (tY tL tL)) (tX tL tL)) (tY (tX (tY tL tL) (tY tL tL)) (tX tL tL))) (tX (tY tL tL) (tY tL
    tL)))))
private lemma cert_mm_l : checkTreeQ (qOfInt (-1)) (qOfInt (-1)) treeMML
    (qOfInt (-1)) (qOfInt 0) (qOfInt (-1)) (qOfInt 1) = true := by decide +kernel
private lemma cert_mm_r : checkTreeQ (qOfInt (-1)) (qOfInt (-1)) treeMMR
    (qOfInt 0) (qOfInt 1) (qOfInt (-1)) (qOfInt 1) = true := by decide +kernel
private lemma cert_mp_l : checkTreeQ (qOfInt (-1)) (qOfInt 1) treeMPL
    (qOfInt (-1)) (qOfInt 0) (qOfInt (-1)) (qOfInt 1) = true := by decide +kernel
private lemma cert_mp_r : checkTreeQ (qOfInt (-1)) (qOfInt 1) treeMPR
    (qOfInt 0) (qOfInt 1) (qOfInt (-1)) (qOfInt 1) = true := by decide +kernel
private lemma cert_pm_l : checkTreeQ (qOfInt 1) (qOfInt (-1)) treePML
    (qOfInt (-1)) (qOfInt 0) (qOfInt (-1)) (qOfInt 1) = true := by decide +kernel
private lemma cert_pm_rl : checkTreeQ (qOfInt 1) (qOfInt (-1)) treePMRL
    (qOfInt 0) (qOfInt 1) (qOfInt (-1)) (qOfInt 0) = true := by decide +kernel
private lemma cert_pm_rr : checkTreeQ (qOfInt 1) (qOfInt (-1)) treePMRR
    (qOfInt 0) (qOfInt 1) (qOfInt 0) (qOfInt 1) = true := by decide +kernel
private lemma cert_pp_l : checkTreeQ (qOfInt 1) (qOfInt 1) treePPL
    (qOfInt (-1)) (qOfInt 0) (qOfInt (-1)) (qOfInt 1) = true := by decide +kernel
private lemma cert_pp_rl : checkTreeQ (qOfInt 1) (qOfInt 1) treePPRL
    (qOfInt 0) (qOfInt 1) (qOfInt (-1)) (qOfInt 0) = true := by decide +kernel
private lemma cert_pp_rrl : checkTreeQ (qOfInt 1) (qOfInt 1) treePPRRL
    (qOfInt 0) (qmk 1 1) (qOfInt 0) (qOfInt 1) = true := by decide +kernel
private lemma cert_pp_rrr : checkTreeQ (qOfInt 1) (qOfInt 1) treePPRRR
    (qmk 1 1) (qOfInt 1) (qOfInt 0) (qOfInt 1) = true := by decide +kernel

private lemma norm_sum_A₃Raw_stereo_le {s₁ s₂ : ℝ} (hs1 : s₁ = 1 ∨ s₁ = -1)
    (hs2 : s₂ = 1 ∨ s₂ = -1) {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin 3, ‖A₃Raw i 0 + A₃Raw i 1 * ((s₁ : ℂ) * stereo x) +
      A₃Raw i 2 * ((s₂ : ℂ) * stereo y)‖ ≤ 29999 / 10000 := by
  have hr1 : qToReal (qOfInt 1) = 1 := by norm_num [qToReal_qOfInt]
  have hrm1 : qToReal (qOfInt (-1)) = -1 := by norm_num [qToReal_qOfInt]
  have hr0 : qToReal (qOfInt 0) = 0 := by norm_num [qToReal_qOfInt]
  have hrh : qToReal (qmk 1 1) = 1 / 2 := by norm_num [qToReal_qmk]
  have h1 : qToReal (qOfInt 1) = 1 ∨ qToReal (qOfInt 1) = -1 := Or.inl hr1
  have hm1 : qToReal (qOfInt (-1)) = 1 ∨ qToReal (qOfInt (-1)) = -1 := Or.inr hrm1
  have run {s1Q s2Q x0 x1 y0 y1 : QRat} (hs1Q : qToReal s1Q = 1 ∨ qToReal s1Q = -1)
      (hs2Q : qToReal s2Q = 1 ∨ qToReal s2Q = -1) (t : CertTree)
      (ht : checkTreeQ s1Q s2Q t x0 x1 y0 y1 = true)
      (hx0 : qToReal x0 ≤ x) (hx1 : x ≤ qToReal x1) (hy0 : qToReal y0 ≤ y) (hy1 : y ≤ qToReal y1) :
      ∑ i : Fin 3, ‖A₃Raw i 0 + A₃Raw i 1 * ((qToReal s1Q : ℂ) * stereo x) +
        A₃Raw i 2 * ((qToReal s2Q : ℂ) * stereo y)‖ ≤ 29999 / 10000 :=
    checkTreeQ_sound hs1Q hs2Q t x0 x1 y0 y1 ht x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
  · rcases le_total x 0 with hx0 | hx0
    · simpa only [hr1] using run h1 h1 treePPL cert_pp_l
        (by linarith [hx.1]) (by linarith) (by linarith [hy.1]) (by linarith [hy.2])
    · rcases le_total y 0 with hy0 | hy0
      · simpa only [hr1] using run h1 h1 treePPRL cert_pp_rl
          (by linarith) (by linarith [hx.2]) (by linarith [hy.1]) (by linarith)
      · rcases le_total x (1 / 2) with hxh | hxh
        · simpa only [hr1] using run h1 h1 treePPRRL cert_pp_rrl
            (by linarith) (by linarith) (by linarith) (by linarith [hy.2])
        · simpa only [hr1] using run h1 h1 treePPRRR cert_pp_rrr
            (by linarith) (by linarith [hx.2]) (by linarith) (by linarith [hy.2])
  · rcases le_total x 0 with hx0 | hx0
    · simpa only [hr1, hrm1] using run h1 hm1 treePML cert_pm_l
        (by linarith [hx.1]) (by linarith) (by linarith [hy.1]) (by linarith [hy.2])
    · rcases le_total y 0 with hy0 | hy0
      · simpa only [hr1, hrm1] using run h1 hm1 treePMRL cert_pm_rl
          (by linarith) (by linarith [hx.2]) (by linarith [hy.1]) (by linarith)
      · simpa only [hr1, hrm1] using run h1 hm1 treePMRR cert_pm_rr
          (by linarith) (by linarith [hx.2]) (by linarith) (by linarith [hy.2])
  · rcases le_total x 0 with hx0 | hx0
    · simpa only [hrm1, hr1] using run hm1 h1 treeMPL cert_mp_l
        (by linarith [hx.1]) (by linarith) (by linarith [hy.1]) (by linarith [hy.2])
    · simpa only [hrm1, hr1] using run hm1 h1 treeMPR cert_mp_r
        (by linarith) (by linarith [hx.2]) (by linarith [hy.1]) (by linarith [hy.2])
  · rcases le_total x 0 with hx0 | hx0
    · simpa only [hrm1] using run hm1 hm1 treeMML cert_mm_l
        (by linarith [hx.1]) (by linarith) (by linarith [hy.1]) (by linarith [hy.2])
    · simpa only [hrm1] using run hm1 hm1 treeMMR cert_mm_r
        (by linarith) (by linarith [hx.2]) (by linarith [hy.1]) (by linarith [hy.2])

/-! ### Coordinatewise convexity reduction and inductive dimension lifting -/

private lemma exists_unit_midpoint_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ z = (1 / 2 : ℂ) * u + (1 / 2 : ℂ) * v := by
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨1, -1, by simp, by simp, by ring⟩
  · set r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    set e : ℂ := z / (r : ℂ)
    have he_norm : ‖e‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_pos.le,
        div_self hr_pos.ne']
    set s : ℝ := √(1 - r ^ 2)
    have hsq : r ^ 2 + s ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith [hz])]; ring
    refine ⟨e * ((r : ℂ) + (s : ℂ) * Complex.I), e * ((r : ℂ) - (s : ℂ) * Complex.I), ?_, ?_, ?_⟩
    · rw [norm_mul, he_norm, one_mul, Complex.norm_def, Complex.normSq_apply]
      simp; simpa [sq] using hsq
    · rw [norm_mul, he_norm, one_mul, Complex.norm_def, Complex.normSq_apply]
      simp; simpa [sq] using hsq
    · dsimp [e]; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']; ring

private lemma exists_unit_norm_sum_add_mul_ge (c d : Fin 3 → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∑ i : Fin 3, ‖c i + d i * z‖ ≤ ∑ i : Fin 3, ‖c i + d i * u‖ := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hzw⟩ := exists_unit_midpoint_mem hz
  have hterm (i : Fin 3) :
      ‖c i + d i * z‖ ≤ (1 / 2 : ℝ) * ‖c i + d i * u₁‖ + (1 / 2 : ℝ) * ‖c i + d i * u₂‖ := by
    rw [show c i + d i * z = (1 / 2 : ℂ) * (c i + d i * u₁) + (1 / 2 : ℂ) * (c i + d i * u₂) by
      rw [hzw]; ring]
    exact (norm_add_le _ _).trans_eq (by simp)
  have hsum : ∑ i : Fin 3, ‖c i + d i * z‖ ≤
      (1 / 2 : ℝ) * ∑ i : Fin 3, ‖c i + d i * u₁‖ +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ‖c i + d i * u₂‖ := by
    calc ∑ i : Fin 3, ‖c i + d i * z‖
        ≤ ∑ i : Fin 3, ((1 / 2 : ℝ) * ‖c i + d i * u₁‖ + (1 / 2 : ℝ) * ‖c i + d i * u₂‖) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rcases le_total (∑ i : Fin 3, ‖c i + d i * u₁‖) (∑ i : Fin 3, ‖c i + d i * u₂‖) with h12 | h21
  · exact ⟨u₂, hu₂, by linarith⟩
  · exact ⟨u₁, hu₁, by linarith⟩

/-- The explicit `3 × 3` matrix `A₃Raw` has `ℓ_∞^3(ℂ) → ℓ_1^3(ℂ)` operator norm at most
`29999 / 10000 < 3`. -/
theorem norm_piLpCLM_top_one_A₃Raw_le :
    ‖Matrix.piLpCLM ℂ ⊤ 1 A₃Raw‖ ≤ 29999 / 10000 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set y : Fin 3 → ℂ := fun j ↦ (‖x‖ : ℂ)⁻¹ * x j
  have hy_bound : ∀ j : Fin 3, ‖y j‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx_pos.le]
    calc ‖x‖⁻¹ * ‖x j‖ ≤ ‖x‖⁻¹ * ‖x‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (by positivity)
      _ = 1 := inv_mul_cancel₀ hx_pos.ne'
  obtain ⟨u₀, hu₀, hstep0⟩ := exists_unit_norm_sum_add_mul_ge
    (fun i ↦ A₃Raw i 1 * y 1 + A₃Raw i 2 * y 2) (fun i ↦ A₃Raw i 0) (hy_bound 0)
  obtain ⟨u₁, hu₁, hstep1⟩ := exists_unit_norm_sum_add_mul_ge
    (fun i ↦ A₃Raw i 0 * u₀ + A₃Raw i 2 * y 2) (fun i ↦ A₃Raw i 1) (hy_bound 1)
  obtain ⟨u₂, hu₂, hstep2⟩ := exists_unit_norm_sum_add_mul_ge
    (fun i ↦ A₃Raw i 0 * u₀ + A₃Raw i 1 * u₁) (fun i ↦ A₃Raw i 2) (hy_bound 2)
  have hy_sum_le : ∑ i : Fin 3, ‖∑ j : Fin 3, A₃Raw i j * y j‖ ≤
      ∑ i : Fin 3, ‖A₃Raw i 0 * u₀ + A₃Raw i 1 * u₁ + A₃Raw i 2 * u₂‖ := by
    have h0' : ∑ i : Fin 3, ‖∑ j : Fin 3, A₃Raw i j * y j‖ =
        ∑ i : Fin 3, ‖(A₃Raw i 1 * y 1 + A₃Raw i 2 * y 2) + A₃Raw i 0 * y 0‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_three]; ring_nf
    have h1' : ∑ i : Fin 3, ‖(A₃Raw i 1 * y 1 + A₃Raw i 2 * y 2) + A₃Raw i 0 * u₀‖ =
        ∑ i : Fin 3, ‖(A₃Raw i 0 * u₀ + A₃Raw i 2 * y 2) + A₃Raw i 1 * y 1‖ :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    have h2' : ∑ i : Fin 3, ‖(A₃Raw i 0 * u₀ + A₃Raw i 2 * y 2) + A₃Raw i 1 * u₁‖ =
        ∑ i : Fin 3, ‖(A₃Raw i 0 * u₀ + A₃Raw i 1 * u₁) + A₃Raw i 2 * y 2‖ :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    linarith
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)
  set v₁ : ℂ := u₀⁻¹ * u₁; set v₂ : ℂ := u₀⁻¹ * u₂
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁, hu₀, hu₁]
  have hv₂ : ‖v₂‖ = 1 := by simp [v₂, hu₀, hu₂]
  have hrot : ∑ i : Fin 3, ‖A₃Raw i 0 * u₀ + A₃Raw i 1 * u₁ + A₃Raw i 2 * u₂‖ =
      ∑ i : Fin 3, ‖A₃Raw i 0 + A₃Raw i 1 * v₁ + A₃Raw i 2 * v₂‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : A₃Raw i 0 * u₀ + A₃Raw i 1 * u₁ + A₃Raw i 2 * u₂ =
        u₀ * (A₃Raw i 0 + A₃Raw i 1 * v₁ + A₃Raw i 2 * v₂) := by
      dsimp [v₁, v₂]; field_simp [hu₀_ne]
    rw [heq, norm_mul, hu₀, one_mul]
  obtain ⟨s₁, hs₁, t₁, ht₁, hv₁_eq⟩ := exists_sign_stereo_of_norm_eq_one hv₁
  obtain ⟨s₂, hs₂, t₂, ht₂, hv₂_eq⟩ := exists_sign_stereo_of_norm_eq_one hv₂
  have hv_le : ∑ i : Fin 3, ‖A₃Raw i 0 + A₃Raw i 1 * v₁ + A₃Raw i 2 * v₂‖ ≤ 29999 / 10000 := by
    rw [hv₁_eq, hv₂_eq]; exact norm_sum_A₃Raw_stereo_le hs₁ hs₂ ht₁ ht₂
  have hx_eq : ‖Matrix.piLpCLM ℂ ⊤ 1 A₃Raw x‖ =
      ‖x‖ * ∑ i : Fin 3, ‖∑ j : Fin 3, A₃Raw i j * y j‖ := by
    rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.piLpCLM_apply]
    have hsum_eq : ∑ j : Fin 3, A₃Raw i j * x j =
        (‖x‖ : ℂ) * ∑ j : Fin 3, A₃Raw i j * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [y]; field_simp [Complex.ofReal_ne_zero.mpr hx_pos.ne']
    rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx_pos.le]
  rw [hx_eq, mul_comm (29999 / 10000 : ℝ) ‖x‖]
  exact mul_le_mul_of_nonneg_left (hy_sum_le.trans (hrot.le.trans hv_le)) hx_pos.le

/-- For every integer `n ≥ 3`, there exists an `n × n` complex matrix `A` with unit determinant
(`‖A.det‖ = 1`) and `‖Matrix.piLpCLM ℂ ⊤ 1 A‖ < n`. -/
theorem exists_matrix_norm_top_one_lt_card_mul_det {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, ‖A.det‖ = 1 ∧ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ < n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
      simp only [zero_add, Nat.cast_ofNat]
      set d : ℝ := ‖A₃Raw.det‖
      have hd_gt : 1 < d := one_lt_norm_det_A₃Raw
      have hd_pos : 0 < d := by linarith
      set r : ℝ := (d ^ ((3 : ℝ)⁻¹))⁻¹
      have hr_pos : 0 < r := by positivity
      have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hd_gt (by norm_num))
      refine ⟨(r : ℂ) • A₃Raw, ?_, ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr_pos.le]
        have hr3 : r ^ 3 = d⁻¹ := by
          dsimp [r]; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
        rw [hr3, inv_mul_cancel₀ hd_pos.ne']
      · have hclm : Matrix.piLpCLM ℂ ⊤ 1 ((r : ℂ) • A₃Raw) =
            (r : ℂ) • Matrix.piLpCLM ℂ ⊤ 1 A₃Raw := by
          ext x i
          simp only [Matrix.piLpCLM_apply, Matrix.smul_apply, smul_eq_mul, smul_apply,
            PiLp.smul_apply, mul_assoc]
          rw [← Finset.mul_sum]
        rw [hclm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_pos.le]
        calc r * ‖Matrix.piLpCLM ℂ ⊤ 1 A₃Raw‖
            ≤ 1 * (29999 / 10000) :=
              mul_le_mul hr_lt.le norm_piLpCLM_top_one_A₃Raw_le (norm_nonneg _) zero_le_one
          _ < 3 := by norm_num
  | succ k ih =>
      obtain ⟨A, hdetA, hnormA⟩ := ih (by omega)
      let e : Fin (k + 1 + 3) ≃ Fin 1 ⊕ Fin (k + 3) :=
        (finCongr (show k + 1 + 3 = 1 + (k + 3) by omega)).trans finSumFinEquiv.symm
      let B : Matrix (Fin (k + 1 + 3)) (Fin (k + 1 + 3)) ℂ :=
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 A).submatrix e e
      refine ⟨B, ?_, ?_⟩
      · have hBdet : B.det = A.det := by
          dsimp [B]
          rw [Matrix.det_submatrix_equiv_self e _, Matrix.det_fromBlocks_zero₂₁,
            Matrix.det_one, one_mul]
        rw [hBdet, hdetA]
      · have hM_nonneg : 0 ≤ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ := norm_nonneg _
        have hB_bound : ‖Matrix.piLpCLM ℂ ⊤ 1 B‖ ≤ 1 + ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
          rw [PiLp.norm_eq_of_L1]
          have hsum_eq : ∑ i : Fin (k + 1 + 3), ‖Matrix.piLpCLM ℂ ⊤ 1 B x i‖ =
              ∑ s : Fin 1 ⊕ Fin (k + 3),
                ‖∑ t : Fin 1 ⊕ Fin (k + 3),
                  Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 A s t * x (e.symm t)‖ := by
            refine Fintype.sum_equiv e _ _ fun i ↦ ?_
            rw [Matrix.piLpCLM_apply]
            congr 1
            refine Fintype.sum_equiv e _ _ fun j ↦ ?_
            simp [B]
          rw [hsum_eq, Fintype.sum_sum_type]
          have hinl : ∑ s : Fin 1, ‖∑ t : Fin 1 ⊕ Fin (k + 3),
              Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 A (Sum.inl s) t *
                x (e.symm t)‖ ≤ ‖x‖ := by
            rw [Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_one]
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, one_mul,
              Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
              add_zero]
            exact PiLp.norm_apply_le x _
          set x' : PiLp ⊤ (fun _ : Fin (k + 3) ↦ ℂ) :=
            WithLp.toLp ⊤ fun j ↦ x (e.symm (Sum.inr j))
          have hx' : ‖x'‖ ≤ ‖x‖ := by
            rw [PiLp.norm_eq_ciSup]
            exact ciSup_le fun j ↦ PiLp.norm_apply_le x _
          have hinr : ∑ i : Fin (k + 3), ‖∑ t : Fin 1 ⊕ Fin (k + 3),
              Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 A (Sum.inr i) t *
                x (e.symm t)‖ ≤ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ * ‖x‖ := by
            have hrewrite : ∑ i : Fin (k + 3), ‖∑ t : Fin 1 ⊕ Fin (k + 3),
                Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 A (Sum.inr i) t *
                  x (e.symm t)‖ =
                ‖Matrix.piLpCLM ℂ ⊤ 1 A x'‖ := by
              rw [PiLp.norm_eq_of_L1]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.piLpCLM_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
              simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, zero_add,
                Matrix.fromBlocks_apply₂₂]
              rfl
            rw [hrewrite]
            exact ((Matrix.piLpCLM ℂ ⊤ 1 A).le_opNorm x').trans
              (mul_le_mul_of_nonneg_left hx' hM_nonneg)
          calc (∑ i : Fin 1, _) + (∑ i : Fin (k + 3), _) ≤ ‖x‖ + ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ * ‖x‖ :=
                add_le_add hinl hinr
            _ = (1 + ‖Matrix.piLpCLM ℂ ⊤ 1 A‖) * ‖x‖ := by ring
        calc ‖Matrix.piLpCLM ℂ ⊤ 1 B‖ ≤ 1 + ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ := hB_bound
          _ < 1 + ((k + 3 : ℕ) : ℝ) := by linarith
          _ = ((k + 1 + 3 : ℕ) : ℝ) := by push_cast; ring

/-- Equivalent root-determinant form of `exists_matrix_norm_top_one_lt_card_mul_det`: for every
`n ≥ 3`, there exists `A : Matrix (Fin n) (Fin n) ℂ` with `0 < ‖A.det‖` and
`‖Matrix.piLpCLM ℂ ⊤ 1 A‖ < n * ‖A.det‖ ^ (1 / n)`. -/
theorem exists_matrix_norm_top_one_lt_card_mul_det_rpow {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ,
      0 < ‖A.det‖ ∧ ‖Matrix.piLpCLM ℂ ⊤ 1 A‖ < (n : ℝ) * ‖A.det‖ ^ ((n : ℝ)⁻¹) := by
  obtain ⟨A, hdet, hnorm⟩ := exists_matrix_norm_top_one_lt_card_mul_det hn
  refine ⟨A, by rw [hdet]; exact zero_lt_one, ?_⟩
  simpa [hdet] using hnorm

end Papers.arxiv_2602_12868
