module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, "On
   Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight", arXiv:2605.28841,
   https://arxiv.org/abs/2605.28841. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanGeneralTheta
public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Ramanujan's $q$-Continued Fractions of Order 34 and 68

Defines the Ramanujan theta functions $\phi(q)$ and $\chi(q)$ on top of the canonical carriers
`QSeries.ramanujanF`, `QSeries.ramanujanPsiAnalytic`, and `TauCeti.qPochhammerInf`, the eight
order-34 continued fractions $X_1, \dots, X_8$ and eight order-68 continued fractions
$Y_1, \dots, Y_8$ (together with their normalized power-series quotients $X_i^*, Y_i^*$ and
generalized continued fraction objects `GenContFract`), and the colored partition counts
$D_1, D_2, D_3, K_1, K_2, K_3$ (both repaired and literal) via `Combinatorics.ColoredPartition`.
-/

public section

namespace Papers.arxiv_2605_28841

open QSeries TauCeti Combinatorics

/-! ### 1. Ramanujan theta-function shorthands (Eqs. (1.4), (1.7)) -/

/-- Ramanujan's theta function $\phi(q) := f(q, q) = \sum_{n=-\infty}^\infty q^{n^2}$
(Eq. (1.4)). -/
noncomputable def ramanujanPhi (q : ℂ) : ℂ :=
  QSeries.ramanujanF q q

lemma ramanujanPhi_def (q : ℂ) : ramanujanPhi q = QSeries.ramanujanF q q := by rfl

/-- Ramanujan's function $\chi(q) := (-q; q^2)_\infty$ (Eq. (1.7)). -/
noncomputable def ramanujanChi (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (-q) (q ^ 2)

lemma ramanujanChi_def (q : ℂ) : ramanujanChi q = TauCeti.qPochhammerInf (-q) (q ^ 2) := by rfl

/-! ### 2. Normalized quotients $X_i^*(q)$ and continued fractions $X_i(q)$ of order 34 -/

/-- Normalized order-34 $q$-product quotient
$X_{i+1}^*(q) = \frac{(q^{8-i}, q^{26+i}; q^{34})_\infty}{(q^{9+i}, q^{25-i}; q^{34})_\infty}$
for `i : Fin 8` (corresponding to $X_1^*, \dots, X_8^*$ in Eqs. (1.10)--(1.17) and Section 3). -/
noncomputable def XStar (i : Fin 8) (q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (q ^ (8 - i.val)) (q ^ 34) *
      TauCeti.qPochhammerInf (q ^ (26 + i.val)) (q ^ 34)) /
    (TauCeti.qPochhammerInf (q ^ (9 + i.val)) (q ^ 34) *
      TauCeti.qPochhammerInf (q ^ (25 - i.val)) (q ^ 34))

lemma XStar_def (i : Fin 8) (q : ℂ) :
    XStar i q =
      (TauCeti.qPochhammerInf (q ^ (8 - i.val)) (q ^ 34) *
          TauCeti.qPochhammerInf (q ^ (26 + i.val)) (q ^ 34)) /
        (TauCeti.qPochhammerInf (q ^ (9 + i.val)) (q ^ 34) *
          TauCeti.qPochhammerInf (q ^ (25 - i.val)) (q ^ 34)) := by rfl

/-- Order-34 function $X_{i+1}(u^4) = u^{2i+1} X_{i+1}^*(u^4)$ parameterized by $u = q^{1/4}$
(Eqs. (1.10)--(1.17)). Using $u = q^{1/4}$ avoids complex branch-cut ambiguity for all
`0 < ‖u‖ < 1`. -/
noncomputable def XVal (i : Fin 8) (u : ℂ) : ℂ :=
  u ^ (2 * i.val + 1) * XStar i (u ^ 4)

lemma XVal_def (i : Fin 8) (u : ℂ) :
    XVal i u = u ^ (2 * i.val + 1) * XStar i (u ^ 4) := by rfl

/-- Named aliases $X_1, \dots, X_8$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X1 (u : ℂ) : ℂ := XVal 0 u
/-- Named alias $X_2$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X2 (u : ℂ) : ℂ := XVal 1 u
/-- Named alias $X_3$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X3 (u : ℂ) : ℂ := XVal 2 u
/-- Named alias $X_4$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X4 (u : ℂ) : ℂ := XVal 3 u
/-- Named alias $X_5$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X5 (u : ℂ) : ℂ := XVal 4 u
/-- Named alias $X_6$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X6 (u : ℂ) : ℂ := XVal 5 u
/-- Named alias $X_7$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X7 (u : ℂ) : ℂ := XVal 6 u
/-- Named alias $X_8$ parameterized by $u = q^{1/4}$. -/
noncomputable abbrev X8 (u : ℂ) : ℂ := XVal 7 u

/-- Fourth power $X_{i+1}(q)^4 = q^{2i+1} (X_{i+1}^*(q))^4$, which is single-valued on the
punctured unit disk $0 < \lVert q \rVert < 1$ without fractional powers. -/
noncomputable def XPowFour (i : Fin 8) (q : ℂ) : ℂ :=
  q ^ (2 * i.val + 1) * XStar i q ^ 4

lemma XPowFour_def (i : Fin 8) (q : ℂ) :
    XPowFour i q = q ^ (2 * i.val + 1) * XStar i q ^ 4 := by rfl

/-- Compatibility of `XPowFour` with `(XVal i u) ^ 4` at $q = u^4$. -/
@[simp] lemma XVal_pow_four (i : Fin 8) (u : ℂ) :
    XVal i u ^ 4 = XPowFour i (u ^ 4) := by
  rw [XVal_def, XPowFour_def, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * i.val + 1) 4]

/-- Real-parameterized order-34 function $X_{i+1}(q) = q^{(2i+1)/4} X_{i+1}^*(q)$ for real
$q \in (0, 1)$, matching the paper's fractional power notation. -/
noncomputable def XReal (i : Fin 8) (q : ℝ) : ℂ :=
  XVal i ((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ)

lemma XReal_def (i : Fin 8) (q : ℝ) :
    XReal i q = XVal i ((q ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by rfl

/-- Generalized continued fraction for $X_{i+1}(u^4)$ in Eqs. (1.10)--(1.17), with $u = q^{1/4}$,
having initial partial quotient $\frac{u^{2i+1}(1 - u^{4(8-i)})}{1 - u^{34}}$ and subsequent
partial numerators $u^{34}(1 - u^{68m + 2(2i+1)})(1 - u^{68m + 2(33-2i)})$ and denominators
$(1 - u^{34})(1 + u^{68(m+1)})$. -/
def XContFract (i : Fin 8) (u : ℂ) : GenContFract ℂ :=
  ⟨0, Stream'.Seq.ofStream fun n ↦ match n with
    | 0 => ⟨u ^ (2 * i.val + 1) * (1 - u ^ (4 * (8 - i.val))), 1 - u ^ 34⟩
    | m + 1 =>
      ⟨u ^ 34 * (1 - u ^ (68 * m + 2 * (2 * i.val + 1))) *
          (1 - u ^ (68 * m + 2 * (33 - 2 * i.val))),
        (1 - u ^ 34) * (1 + u ^ (68 * (m + 1)))⟩⟩

lemma XContFract_h (i : Fin 8) (u : ℂ) : (XContFract i u).h = 0 := by rfl

lemma XContFract_s_zero (i : Fin 8) (u : ℂ) :
    (XContFract i u).s.get? 0 =
      some ⟨u ^ (2 * i.val + 1) * (1 - u ^ (4 * (8 - i.val))), 1 - u ^ 34⟩ := by rfl

lemma XContFract_s_succ (i : Fin 8) (u : ℂ) (m : ℕ) :
    (XContFract i u).s.get? (m + 1) =
      some ⟨u ^ 34 * (1 - u ^ (68 * m + 2 * (2 * i.val + 1))) *
          (1 - u ^ (68 * m + 2 * (33 - 2 * i.val))),
        (1 - u ^ 34) * (1 + u ^ (68 * (m + 1)))⟩ := by rfl

/-! ### 3. Normalized quotients $Y_i^*(q)$ and continued fractions $Y_i(q)$ of order 68 -/

/-- Normalized order-68 $q$-product quotient
$Y_{i+1}^*(q) = \frac{(q^{15-2i}, q^{53+2i}; q^{68})_\infty}{(q^{19+2i}, q^{49-2i}; q^{68})_\infty}$
for `i : Fin 8` (corresponding to $Y_1^*, \dots, Y_8^*$ in Eqs. (1.18)--(1.25) and Section 3). -/
noncomputable def YStar (i : Fin 8) (q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (q ^ (15 - 2 * i.val)) (q ^ 68) *
      TauCeti.qPochhammerInf (q ^ (53 + 2 * i.val)) (q ^ 68)) /
    (TauCeti.qPochhammerInf (q ^ (19 + 2 * i.val)) (q ^ 68) *
      TauCeti.qPochhammerInf (q ^ (49 - 2 * i.val)) (q ^ 68))

lemma YStar_def (i : Fin 8) (q : ℂ) :
    YStar i q =
      (TauCeti.qPochhammerInf (q ^ (15 - 2 * i.val)) (q ^ 68) *
          TauCeti.qPochhammerInf (q ^ (53 + 2 * i.val)) (q ^ 68)) /
        (TauCeti.qPochhammerInf (q ^ (19 + 2 * i.val)) (q ^ 68) *
          TauCeti.qPochhammerInf (q ^ (49 - 2 * i.val)) (q ^ 68)) := by rfl

/-- Order-68 continued fraction value $Y_{i+1}(q) = q^{i+1} Y_{i+1}^*(q)$ for `i : Fin 8`
(Eqs. (1.18)--(1.25)). -/
noncomputable def YVal (i : Fin 8) (q : ℂ) : ℂ :=
  q ^ (i.val + 1) * YStar i q

lemma YVal_def (i : Fin 8) (q : ℂ) :
    YVal i q = q ^ (i.val + 1) * YStar i q := by rfl

/-- Named aliases $Y_1, \dots, Y_8$. -/
noncomputable abbrev Y1 (q : ℂ) : ℂ := YVal 0 q
/-- Named alias $Y_2$. -/
noncomputable abbrev Y2 (q : ℂ) : ℂ := YVal 1 q
/-- Named alias $Y_3$. -/
noncomputable abbrev Y3 (q : ℂ) : ℂ := YVal 2 q
/-- Named alias $Y_4$. -/
noncomputable abbrev Y4 (q : ℂ) : ℂ := YVal 3 q
/-- Named alias $Y_5$. -/
noncomputable abbrev Y5 (q : ℂ) : ℂ := YVal 4 q
/-- Named alias $Y_6$. -/
noncomputable abbrev Y6 (q : ℂ) : ℂ := YVal 5 q
/-- Named alias $Y_7$. -/
noncomputable abbrev Y7 (q : ℂ) : ℂ := YVal 6 q
/-- Named alias $Y_8$. -/
noncomputable abbrev Y8 (q : ℂ) : ℂ := YVal 7 q

/-- Generalized continued fraction for $Y_{i+1}(q)$ in Eqs. (1.18)--(1.25), having initial
partial quotient $\frac{q^{i+1}(1 - q^{15-2i})}{1 - q^{17}}$ and subsequent partial numerators
$q^{17}(1 - q^{34m + 32 - 2i})(1 - q^{34m + 2i + 2})$ and denominators
$(1 - q^{17})(1 + q^{34(m+1)})$. -/
def YContFract (i : Fin 8) (q : ℂ) : GenContFract ℂ :=
  ⟨0, Stream'.Seq.ofStream fun n ↦ match n with
    | 0 => ⟨q ^ (i.val + 1) * (1 - q ^ (15 - 2 * i.val)), 1 - q ^ 17⟩
    | m + 1 =>
      ⟨q ^ 17 * (1 - q ^ (34 * m + (32 - 2 * i.val))) *
          (1 - q ^ (34 * m + (2 * i.val + 2))),
        (1 - q ^ 17) * (1 + q ^ (34 * (m + 1)))⟩⟩

lemma YContFract_h (i : Fin 8) (q : ℂ) : (YContFract i q).h = 0 := by rfl

lemma YContFract_s_zero (i : Fin 8) (q : ℂ) :
    (YContFract i q).s.get? 0 =
      some ⟨q ^ (i.val + 1) * (1 - q ^ (15 - 2 * i.val)), 1 - q ^ 17⟩ := by rfl

lemma YContFract_s_succ (i : Fin 8) (q : ℂ) (m : ℕ) :
    (YContFract i q).s.get? (m + 1) =
      some ⟨q ^ 17 * (1 - q ^ (34 * m + (32 - 2 * i.val))) *
          (1 - q ^ (34 * m + (2 * i.val + 2))),
        (1 - q ^ 17) * (1 + q ^ (34 * (m + 1)))⟩ := by rfl

/-! ### 4. Colored partition weight sequences and counts (Section 4) -/

/-- Repaired color multiplicity for $D_1(n)$ matching Eq. (4.7): parts
$\equiv \pm 1 \pmod{68}$ have 2 colors, parts $\equiv \pm 16, \pm 18 \pmod{68}$ have 1 color,
and parts $\equiv 34 \pmod{68}$ have 4 colors (since $(q^{34\pm}; q^{68})_\infty^2 =
(q^{34}; q^{68})_\infty^4$). -/
@[expose] def alphaD1 (m : ℕ) : ℕ :=
  match m % 68 with
  | 1 | 67 => 2
  | 16 | 52 | 18 | 50 => 1
  | 34 => 4
  | _ => 0

/-- Repaired color multiplicity for $D_2(n)$ matching Eq. (4.7): parts
$\equiv \pm 33 \pmod{68}$ have 2 colors, parts $\equiv \pm 16, \pm 18 \pmod{68}$ have 1 color,
and parts $\equiv 34 \pmod{68}$ have 4 colors. -/
@[expose] def alphaD2 (m : ℕ) : ℕ :=
  match m % 68 with
  | 33 | 35 => 2
  | 16 | 52 | 18 | 50 => 1
  | 34 => 4
  | _ => 0

/-- Color multiplicity for $D_3(n)$ in Theorem 4.1 and Eq. (4.7): parts
$\equiv \pm 1, \pm 17, \pm 33 \pmod{68}$ each have 2 colors. -/
@[expose] def alphaD3 (m : ℕ) : ℕ :=
  match m % 68 with
  | 1 | 67 | 17 | 51 | 33 | 35 => 2
  | _ => 0

/-- Literal-text color multiplicity for $D_1(n)$ (only 2 colors for parts $\equiv 34 \pmod{68}$),
used to state the $n = 34$ counterexample in `README.md#formalization-notes`. -/
@[expose] def alphaD1Literal (m : ℕ) : ℕ :=
  match m % 68 with
  | 1 | 67 | 34 => 2
  | 16 | 52 | 18 | 50 => 1
  | _ => 0

/-- Literal-text color multiplicity for $D_2(n)$ (only 2 colors for parts $\equiv 34 \pmod{68}$),
used to state the $n = 34$ counterexample in `README.md#formalization-notes`. -/
@[expose] def alphaD2Literal (m : ℕ) : ℕ :=
  match m % 68 with
  | 33 | 35 | 34 => 2
  | 16 | 52 | 18 | 50 => 1
  | _ => 0

/-- Repaired color multiplicity for $K_1(n)$ matching Eq. (4.9): parts
$\equiv \pm 1, \pm 17 \pmod{68}$ have 2 colors, parts $\equiv \pm 32 \pmod{68}$ have 1 color,
and parts $\equiv 34 \pmod{68}$ have 2 colors (since $(q^{34\pm}; q^{68})_\infty =
(q^{34}; q^{68})_\infty^2$). -/
@[expose] def alphaK1 (m : ℕ) : ℕ :=
  match m % 68 with
  | 1 | 67 | 17 | 51 | 34 => 2
  | 32 | 36 => 1
  | _ => 0

/-- Repaired color multiplicity for $K_2(n)$ matching Eq. (4.9): parts
$\equiv \pm 17, \pm 33 \pmod{68}$ have 2 colors, parts $\equiv \pm 32 \pmod{68}$ have 1 color,
and parts $\equiv 34 \pmod{68}$ have 2 colors. -/
@[expose] def alphaK2 (m : ℕ) : ℕ :=
  match m % 68 with
  | 17 | 51 | 33 | 35 | 34 => 2
  | 32 | 36 => 1
  | _ => 0

/-- Color multiplicity for $K_3(n)$ in Theorem 4.2 and Eq. (4.9): parts
$\equiv \pm 1, \pm 33 \pmod{68}$ have 2 colors and parts $\equiv \pm 16, \pm 18 \pmod{68}$
have 1 color. -/
@[expose] def alphaK3 (m : ℕ) : ℕ :=
  match m % 68 with
  | 1 | 67 | 33 | 35 => 2
  | 16 | 52 | 18 | 50 => 1
  | _ => 0

/-- Literal-text color multiplicity for $K_1(n)$ (only 1 color for parts $\equiv 34 \pmod{68}$),
used to state the $n = 34$ counterexample in `README.md#formalization-notes`. -/
@[expose] def alphaK1Literal (m : ℕ) : ℕ :=
  match m % 68 with
  | 1 | 67 | 17 | 51 => 2
  | 32 | 36 | 34 => 1
  | _ => 0

/-- Literal-text color multiplicity for $K_2(n)$ (only 1 color for parts $\equiv 34 \pmod{68}$),
used to state the $n = 34$ counterexample in `README.md#formalization-notes`. -/
@[expose] def alphaK2Literal (m : ℕ) : ℕ :=
  match m % 68 with
  | 17 | 51 | 33 | 35 => 2
  | 32 | 36 | 34 => 1
  | _ => 0

/-- Colored partition count $D_1(n)$ (Theorem 4.1, repaired matching Eq. (4.7)). -/
noncomputable def D1 (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaD1 n)
/-- Colored partition count $D_2(n)$ (Theorem 4.1, repaired matching Eq. (4.7)). -/
noncomputable def D2 (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaD2 n)
/-- Colored partition count $D_3(n)$ (Theorem 4.1 and Eq. (4.7)). -/
noncomputable def D3 (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaD3 n)
/-- Literal-text count $D_1^{\mathrm{lit}}(n)$ (2 colors on residue $34 \pmod{68}$). -/
noncomputable def D1Literal (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaD1Literal n)
/-- Literal-text count $D_2^{\mathrm{lit}}(n)$ (2 colors on residue $34 \pmod{68}$). -/
noncomputable def D2Literal (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaD2Literal n)

/-- Colored partition count $K_1(n)$ (Theorem 4.2, repaired matching Eq. (4.9)). -/
noncomputable def K1 (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaK1 n)
/-- Colored partition count $K_2(n)$ (Theorem 4.2, repaired matching Eq. (4.9)). -/
noncomputable def K2 (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaK2 n)
/-- Colored partition count $K_3(n)$ (Theorem 4.2 and Eq. (4.9)). -/
noncomputable def K3 (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaK3 n)
/-- Literal-text count $K_1^{\mathrm{lit}}(n)$ (1 color on residue $34 \pmod{68}$). -/
noncomputable def K1Literal (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaK1Literal n)
/-- Literal-text count $K_2^{\mathrm{lit}}(n)$ (1 color on residue $34 \pmod{68}$). -/
noncomputable def K2Literal (n : ℕ) : ℕ := Fintype.card (ColoredPartition alphaK2Literal n)

lemma D1_eq_weighted (n : ℕ) : D1 n = weightedPartitionCount alphaD1 n :=
  card_coloredPartition alphaD1 n
lemma D2_eq_weighted (n : ℕ) : D2 n = weightedPartitionCount alphaD2 n :=
  card_coloredPartition alphaD2 n
lemma D3_eq_weighted (n : ℕ) : D3 n = weightedPartitionCount alphaD3 n :=
  card_coloredPartition alphaD3 n
lemma D1Literal_eq_weighted (n : ℕ) : D1Literal n = weightedPartitionCount alphaD1Literal n :=
  card_coloredPartition alphaD1Literal n
lemma D2Literal_eq_weighted (n : ℕ) : D2Literal n = weightedPartitionCount alphaD2Literal n :=
  card_coloredPartition alphaD2Literal n
lemma K1_eq_weighted (n : ℕ) : K1 n = weightedPartitionCount alphaK1 n :=
  card_coloredPartition alphaK1 n
lemma K2_eq_weighted (n : ℕ) : K2 n = weightedPartitionCount alphaK2 n :=
  card_coloredPartition alphaK2 n
lemma K3_eq_weighted (n : ℕ) : K3 n = weightedPartitionCount alphaK3 n :=
  card_coloredPartition alphaK3 n
lemma K1Literal_eq_weighted (n : ℕ) : K1Literal n = weightedPartitionCount alphaK1Literal n :=
  card_coloredPartition alphaK1Literal n
lemma K2Literal_eq_weighted (n : ℕ) : K2Literal n = weightedPartitionCount alphaK2Literal n :=
  card_coloredPartition alphaK2Literal n

lemma D1_zero : D1 0 = 1 := by rw [D1_eq_weighted, weightedPartitionCount_zero]
lemma D2_zero : D2 0 = 1 := by rw [D2_eq_weighted, weightedPartitionCount_zero]
lemma D3_zero : D3 0 = 1 := by rw [D3_eq_weighted, weightedPartitionCount_zero]
lemma K1_zero : K1 0 = 1 := by rw [K1_eq_weighted, weightedPartitionCount_zero]
lemma K2_zero : K2 0 = 1 := by rw [K2_eq_weighted, weightedPartitionCount_zero]
lemma K3_zero : K3 0 = 1 := by rw [K3_eq_weighted, weightedPartitionCount_zero]

end Papers.arxiv_2605_28841
