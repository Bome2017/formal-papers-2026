module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Tim Huber, James
   McLaughlin, Dongxi Ye, "Vanishing Coefficients in Products of Quintuple Products",
   arXiv:2606.06701v1, https://arxiv.org/abs/2606.06701v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QuintupleProduct
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Definitions for Vanishing Coefficients in Products of Quintuple Products

Foundational definitions for the formalization of Taylor Daniels, Tim Huber, James McLaughlin,
and Dongxi Ye, *Vanishing coefficients in products of quintuple products* (`arXiv:2606.06701`).

## Main declarations

* `bracketInf`, `quintProd`, `quintProd_eq_div`, `quintProd_eq_bracketInf_mul`:
  the bilateral $q$-Pochhammer bracket $\langle a; q\rangle_\infty$ and the paper's quintuple
  product $Q(z, q)$ (`\eqref{qtpzqdef}`).
* `F1`, `G1`, `vSub`, `subVec`, `F2`, `G2`, `fExpr`, `gExpr`:
  the four-variable lattice exponent/sign functions and residue substitution `\eqref{vsubeq}`–
  `\eqref{F2gsum}`.
* `A_case1`, `b_case1`, `A_case2`, `b_case2`, `A_case3`, `b_case3`, `A_case4`, `b_case4`:
  the integer involution matrices and translation vectors for Cases 1–4.
* `quintExp1`, `quintExp2`, `quintLaurent`, `quintProdLaurent`, `quintProdCoeff`,
  `qPochSelfPowerSeries`, `invQPochSelfPowerSeries`, `corProdLaurent`, `corProdCoeff`,
  `fourfoldLaurent`, `restrictedLaurent`:
  formal `LaurentSeries ℤ` and `PowerSeries ℤ` carriers for $Q(q^a, q^p)$,
  $Q(q^{bm}, q^p) Q(q^{bn}, q^p)$, $(q^d; q^d)_\infty^{\pm 1}$, the fourfold Jacobi sum, and
  the residue-restricted lattice series `\eqref{F2gsum}`.
-/

@[expose] public section

namespace Papers.arxiv_2606_06701

section QuintupleProduct

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The symmetric infinite $q$-Pochhammer bracket
$\langle a; q \rangle_\infty := (a, q/a, q; q)_\infty$. -/
noncomputable def bracketInf (a q : 𝕜) : 𝕜 :=
  TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf q q

theorem bracketInf_def (a q : 𝕜) :
    bracketInf a q =
      TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
        TauCeti.qPochhammerInf q q :=
  rfl

/-- The paper's quintuple product $Q(z, q)$ (`\eqref{qtpzqdef}`), defined via the canonical
`QCalculus.quintupleProduct (-z) q` carrier so it agrees everywhere with the infinite product
$\langle z; q\rangle_\infty (q z^2, q / z^2; q^2)_\infty$ and with
$\langle z^2; q\rangle_\infty / (-z, -q/z; q)_\infty$ wherever the denominator is nonzero. -/
noncomputable def quintProd (z q : 𝕜) : 𝕜 :=
  QCalculus.quintupleProduct (-z) q

theorem quintProd_def (z q : 𝕜) : quintProd z q = QCalculus.quintupleProduct (-z) q :=
  rfl

/-- Single-base product expansion of $Q(z, q)$ matching the middle form of `\eqref{qpideq}`:
$Q(z, q) = \langle z; q\rangle_\infty (q z^2, q/z^2; q^2)_\infty$. -/
theorem quintProd_eq_bracketInf_mul (z q : 𝕜) :
    quintProd z q =
      bracketInf z q *
        (TauCeti.qPochhammerInf (q * z ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2)) := by
  rw [quintProd_def, QCalculus.quintupleProduct_def, bracketInf_def]
  have h1 : -q / (-z) = q / z := neg_div_neg_eq q z
  have h2 : -(-z) = z := neg_neg z
  have h3 : (-z) ^ 2 = z ^ 2 := neg_sq z
  rw [h1, h2, h3]
  ring

/-- Quotient definition `\eqref{qtpzqdef}`:
$Q(z, q) = \langle z^2; q\rangle_\infty / (-z, -q/z; q)_\infty$ for $\lVert q\rVert < 1$, $z \ne 0$,
and nonvanishing denominator factors. -/
theorem quintProd_eq_div [CompleteSpace 𝕜] {z q : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (h1 : TauCeti.qPochhammerInf (-z) q ≠ 0)
    (h2 : TauCeti.qPochhammerInf (-q / z) q ≠ 0) :
    quintProd z q =
      bracketInf (z ^ 2) q /
        (TauCeti.qPochhammerInf (-z) q * TauCeti.qPochhammerInf (-q / z) q) := by
  rw [quintProd_def, bracketInf_def]
  have hdiv := QCalculus.quintupleProduct_eq_div_qPochhammerInf (x := -z) (q := q) hq
    (neg_ne_zero.mpr hz) h1 (by simpa [div_neg, neg_div] using h2)
  rw [hdiv, neg_sq]
  have hqneg : q / (-z) = -q / z := by ring
  rw [hqneg]
  ring

end QuintupleProduct

section LatticeDefinitions

/-- Sign exponent $F_1(r, s, u, v) = r + s + u + v$ on $\mathbb{Z}^4$ (`x = ![r, s, u, v]`). -/
def F1 (x : Fin 4 → ℤ) : ℤ :=
  x 0 + x 1 + x 2 + x 3

theorem F1_def (x : Fin 4 → ℤ) : F1 x = x 0 + x 1 + x 2 + x 3 :=
  rfl

/-- Exponent polynomial $G_1(r, s, u, v)$ in the fourfold Jacobi triple product expansion
(equation following `\eqref{qpideq}`), with `x = ![r, s, u, v]`. -/
def G1 (p b m n : ℤ) (x : Fin 4 → ℤ) : ℤ :=
  b * m * x 2 + p * (x 2 * (x 2 - 1) / 2) +
    b * n * x 3 + p * (x 3 * (x 3 - 1) / 2) +
    x 0 * (p - 2 * b * m) + p * x 0 * (x 0 - 1) +
    x 1 * (p - 2 * b * n) + p * x 1 * (x 1 - 1)

theorem G1_def (p b m n : ℤ) (x : Fin 4 → ℤ) :
    G1 p b m n x =
      b * m * x 2 + p * (x 2 * (x 2 - 1) / 2) +
        b * n * x 3 + p * (x 3 * (x 3 - 1) / 2) +
        x 0 * (p - 2 * b * m) + p * x 0 * (x 0 - 1) +
        x 1 * (p - 2 * b * n) + p * x 1 * (x 1 - 1) :=
  rfl

/-- Linear substitution `\eqref{vsubeq}` for the $v$-coordinate:
$2mr\bar{n} - mu\bar{n} + \tau\bar{n} + 2s + pv$. -/
def vSub (p m nBar tau : ℤ) (x : Fin 4 → ℤ) : ℤ :=
  2 * m * x 0 * nBar - m * x 2 * nBar + tau * nBar + 2 * x 1 + p * x 3

theorem vSub_def (p m nBar tau : ℤ) (x : Fin 4 → ℤ) :
    vSub p m nBar tau x =
      2 * m * x 0 * nBar - m * x 2 * nBar + tau * nBar + 2 * x 1 + p * x 3 :=
  rfl

/-- Substituted vector $(r, s, u, 2mr\bar{n} - mu\bar{n} + \tau\bar{n} + 2s + pv)$. -/
def subVec (p m nBar tau : ℤ) (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0, x 1, x 2, vSub p m nBar tau x]

theorem subVec_def (p m nBar tau : ℤ) (x : Fin 4 → ℤ) :
    subVec p m nBar tau x = ![x 0, x 1, x 2, vSub p m nBar tau x] :=
  rfl

@[simp]
theorem subVec_zero (p m nBar tau : ℤ) (x : Fin 4 → ℤ) : subVec p m nBar tau x 0 = x 0 :=
  rfl

@[simp]
theorem subVec_one (p m nBar tau : ℤ) (x : Fin 4 → ℤ) : subVec p m nBar tau x 1 = x 1 :=
  rfl

@[simp]
theorem subVec_two (p m nBar tau : ℤ) (x : Fin 4 → ℤ) : subVec p m nBar tau x 2 = x 2 :=
  rfl

@[simp]
theorem subVec_three (p m nBar tau : ℤ) (x : Fin 4 → ℤ) :
    subVec p m nBar tau x 3 = vSub p m nBar tau x :=
  rfl

/-- Substituted sign exponent $F_2(\mathbf{x}) = F_1(\text{subVec}(\mathbf{x}))$. -/
def F2 (p m nBar tau : ℤ) (x : Fin 4 → ℤ) : ℤ :=
  F1 (subVec p m nBar tau x)

theorem F2_def (p m nBar tau : ℤ) (x : Fin 4 → ℤ) :
    F2 p m nBar tau x = F1 (subVec p m nBar tau x) :=
  rfl

/-- Substituted $q$-exponent $G_2(\mathbf{x}) = G_1(\text{subVec}(\mathbf{x}))$. -/
def G2 (p b m n nBar tau : ℤ) (x : Fin 4 → ℤ) : ℤ :=
  G1 p b m n (subVec p m nBar tau x)

theorem G2_def (p b m n nBar tau : ℤ) (x : Fin 4 → ℤ) :
    G2 p b m n nBar tau x = G1 p b m n (subVec p m nBar tau x) :=
  rfl

/-- Reduced sign function $f(\mathbf{x}) := F_2(\mathbf{x})$ (`\eqref{F2gsum}`). -/
def fExpr (p m nBar tau : ℤ) (x : Fin 4 → ℤ) : ℤ :=
  F2 p m nBar tau x

theorem fExpr_def (p m nBar tau : ℤ) (x : Fin 4 → ℤ) :
    fExpr p m nBar tau x = F2 p m nBar tau x :=
  rfl

/-- Reduced exponent function $g(\mathbf{x}) := (G_2(\mathbf{x}) - b\tau) / p$
(`\eqref{grsuveq}`). -/
def gExpr (p b m n nBar tau : ℤ) (x : Fin 4 → ℤ) : ℤ :=
  (G2 p b m n nBar tau x - b * tau) / p

theorem gExpr_def (p b m n nBar tau : ℤ) (x : Fin 4 → ℤ) :
    gExpr p b m n nBar tau x = (G2 p b m n nBar tau x - b * tau) / p :=
  rfl

/-- Case 1 matrix $\mathbf{A}$ ($p \equiv 1 \pmod{12}$, $3 \mid m$, $\tau = w$). -/
def A_case1 (p m n nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![ ![(-4 * m ^ 2 * (n * nBar - 1)) / (3 * p) - 1, 0,
          (2 * m ^ 2 * (n * nBar - 1)) / (3 * p), (-(2 * m * n)) / 3],
       ![(4 * m * nBar) / 3 - (4 * m * n * (n * nBar - 1)) / (3 * p), 1,
          (2 * m * n * (n * nBar - 1)) / (3 * p) - (2 * m * nBar) / 3, (2 * m ^ 2) / 3],
       ![(4 * m ^ 2 * (n * nBar - 1)) / (3 * p), 0,
          (-2 * m ^ 2 * (n * nBar - 1)) / (3 * p) - 1, (2 * m * n) / 3],
       ![(4 * m * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) / p ^ 2, 0,
          (-2 * m * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) / p ^ 2,
          (2 * m ^ 2 * (n * nBar - 1)) / p + 1] ]

theorem A_case1_def (p m n nBar : ℤ) :
    A_case1 p m n nBar =
      Matrix.of
        ![ ![(-4 * m ^ 2 * (n * nBar - 1)) / (3 * p) - 1, 0,
              (2 * m ^ 2 * (n * nBar - 1)) / (3 * p), (-(2 * m * n)) / 3],
           ![(4 * m * nBar) / 3 - (4 * m * n * (n * nBar - 1)) / (3 * p), 1,
              (2 * m * n * (n * nBar - 1)) / (3 * p) - (2 * m * nBar) / 3, (2 * m ^ 2) / 3],
           ![(4 * m ^ 2 * (n * nBar - 1)) / (3 * p), 0,
              (-2 * m ^ 2 * (n * nBar - 1)) / (3 * p) - 1, (2 * m * n) / 3],
           ![(4 * m * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) / p ^ 2, 0,
              (-2 * m * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) / p ^ 2,
              (2 * m ^ 2 * (n * nBar - 1)) / p + 1] ] :=
  rfl

/-- Case 1 translation vector $\mathbf{b}$ ($p \equiv 1 \pmod{12}$, $3 \mid m$, $\tau = w$). -/
def b_case1 (p m n nBar w : ℤ) : Fin 4 → ℤ :=
  ![ (m * (-2 * n * w * nBar + m + n)) / (3 * p),
     (m * (2 * m * w * nBar - m + n)) / (3 * p),
     1 - (m * (-2 * n * w * nBar + m + n)) / (3 * p),
     (m * (n * nBar - 1) * (2 * m * w * nBar - m + n)) / p ^ 2 ]

theorem b_case1_def (p m n nBar w : ℤ) :
    b_case1 p m n nBar w =
      ![ (m * (-2 * n * w * nBar + m + n)) / (3 * p),
         (m * (2 * m * w * nBar - m + n)) / (3 * p),
         1 - (m * (-2 * n * w * nBar + m + n)) / (3 * p),
         (m * (n * nBar - 1) * (2 * m * w * nBar - m + n)) / p ^ 2 ] :=
  rfl

/-- Case 2 matrix $\mathbf{A} = -\mathbf{A}_{\text{Case 1}}$
($p \equiv 1 \pmod{12}$, $3 \mid m$, $\tau = w - 3b$). -/
def A_case2 (p m n nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  -A_case1 p m n nBar

theorem A_case2_def (p m n nBar : ℤ) :
    A_case2 p m n nBar = -A_case1 p m n nBar :=
  rfl

/-- Case 2 translation vector $\mathbf{b}$ ($p \equiv 1 \pmod{12}$, $3 \mid m$, $\tau = w - 3b$). -/
def b_case2 (p b m n nBar w : ℤ) : Fin 4 → ℤ :=
  ![ (-(m * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n))) / (3 * p),
     (-(2 * m ^ 2 * nBar * (w - 3 * b) - 6 * b * n - m ^ 2 + m * n)) / (3 * p),
     (m * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n)) / (3 * p),
     (-((m ^ 2 * nBar + n) * (2 * n * nBar * (w - 3 * b) + 6 * b - m - n))) / p ^ 2 ]

theorem b_case2_def (p b m n nBar w : ℤ) :
    b_case2 p b m n nBar w =
      ![ (-(m * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n))) / (3 * p),
         (-(2 * m ^ 2 * nBar * (w - 3 * b) - 6 * b * n - m ^ 2 + m * n)) / (3 * p),
         (m * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n)) / (3 * p),
         (-((m ^ 2 * nBar + n) * (2 * n * nBar * (w - 3 * b) + 6 * b - m - n))) / p ^ 2 ] :=
  rfl

/-- Case 3 matrix $\mathbf{A}$ ($p \equiv 5 \pmod{12}$, $3 \mid (m - n)$,
$\tau = (1 - 3b\bar{m})w$). -/
def A_case3 (p m n nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  let a41 :=
    (-2 * (m ^ 2 * nBar - m * n * nBar + m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
  let a43 :=
    ((m ^ 2 * nBar - m * n * nBar + m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
  Matrix.of
    ![ ![(2 * m * nBar * (m - n) * (m + n) + 4 * m * n + p) / (3 * p), 0,
          (-(m - n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p),
          ((m - n) * (m + n)) / 3],
       ![(-2 * (m - n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p), -1,
          ((m - n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p),
          (-(m - n) ^ 2) / 3],
       ![(-2 * (m - n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p), 0,
          (m * nBar * (m - n) * (m + n) + 2 * m * n + 2 * p) / (3 * p),
          (-(m - n) * (m + n)) / 3],
       ![a41, 0, a43, (-m * (m ^ 2 * nBar - n ^ 2 * nBar + 2 * n)) / p] ]

theorem A_case3_def (p m n nBar : ℤ) :
    A_case3 p m n nBar =
      let a41 :=
        (-2 * (m ^ 2 * nBar - m * n * nBar + m + n) *
          (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
      let a43 :=
        ((m ^ 2 * nBar - m * n * nBar + m + n) *
          (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
      Matrix.of
        ![ ![(2 * m * nBar * (m - n) * (m + n) + 4 * m * n + p) / (3 * p), 0,
              (-(m - n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p),
              ((m - n) * (m + n)) / 3],
           ![(-2 * (m - n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p), -1,
              ((m - n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p),
              (-(m - n) ^ 2) / 3],
           ![(-2 * (m - n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p), 0,
              (m * nBar * (m - n) * (m + n) + 2 * m * n + 2 * p) / (3 * p),
              (-(m - n) * (m + n)) / 3],
           ![a41, 0, a43, (-m * (m ^ 2 * nBar - n ^ 2 * nBar + 2 * n)) / p] ] :=
  rfl

/-- Case 3 translation vector $\mathbf{b}$ ($p \equiv 5 \pmod{12}$, $3 \mid (m - n)$,
$\tau = (1 - 3b\bar{m})w$). -/
def b_case3 (p b m n mBar nBar w : ℤ) : Fin 4 → ℤ :=
  ![ (-(m - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
     (w * nBar * (m - n) ^ 2 * (3 * b * mBar - 1) + 3 * b * (m + n) + n * (n - m)) / (3 * p),
     ((m - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
     ((m * nBar * (m - n) + m + n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) /
       p ^ 2 ]

theorem b_case3_def (p b m n mBar nBar w : ℤ) :
    b_case3 p b m n mBar nBar w =
      ![ (-(m - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
         (w * nBar * (m - n) ^ 2 * (3 * b * mBar - 1) + 3 * b * (m + n) + n * (n - m)) / (3 * p),
         ((m - n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
         ((m * nBar * (m - n) + m + n) *
           (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / p ^ 2 ] :=
  rfl

/-- Case 4 matrix $\mathbf{A}$ ($p \equiv 5 \pmod{12}$, $3 \mid (m + n)$,
$\tau = (1 - 3b\bar{m})w$). -/
def A_case4 (p m n nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  let a41 :=
    (-2 * (m ^ 2 * nBar - m * n * nBar + m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
  let a43 :=
    ((m ^ 2 * nBar - m * n * nBar + m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
  Matrix.of
    ![ ![(2 * m * nBar * (m - n) * (m + n) + 4 * m * n - p) / (3 * p), 0,
          (-(m + n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p),
          ((m - n) * (m + n)) / 3],
       ![(2 * (m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p), 1,
          (-(m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p),
          ((m + n) ^ 2) / 3],
       ![(-2 * (m + n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p), 0,
          (m * nBar * (m - n) * (m + n) + 2 * m * n - 2 * p) / (3 * p),
          (-(m - n) * (m + n)) / 3],
       ![a41, 0, a43, (-m * (m ^ 2 * nBar - n ^ 2 * nBar + 2 * n)) / p] ]

theorem A_case4_def (p m n nBar : ℤ) :
    A_case4 p m n nBar =
      let a41 :=
        (-2 * (m ^ 2 * nBar - m * n * nBar + m + n) *
          (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
      let a43 :=
        ((m ^ 2 * nBar - m * n * nBar + m + n) *
          (m ^ 2 * nBar + m * n * nBar - m + n)) / p ^ 2
      Matrix.of
        ![ ![(2 * m * nBar * (m - n) * (m + n) + 4 * m * n - p) / (3 * p), 0,
              (-(m + n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p),
              ((m - n) * (m + n)) / 3],
           ![(2 * (m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p), 1,
              (-(m + n) * (m ^ 2 * nBar + m * n * nBar - m + n)) / (3 * p),
              ((m + n) ^ 2) / 3],
           ![(-2 * (m + n) * (m ^ 2 * nBar - m * n * nBar + m + n)) / (3 * p), 0,
              (m * nBar * (m - n) * (m + n) + 2 * m * n - 2 * p) / (3 * p),
              (-(m - n) * (m + n)) / 3],
           ![a41, 0, a43, (-m * (m ^ 2 * nBar - n ^ 2 * nBar + 2 * n)) / p] ] :=
  rfl

/-- Case 4 translation vector $\mathbf{b}$ ($p \equiv 5 \pmod{12}$, $3 \mid (m + n)$,
$\tau = (1 - 3b\bar{m})w$). -/
def b_case4 (p b m n mBar nBar w : ℤ) : Fin 4 → ℤ :=
  ![ (w * nBar * (n ^ 2 - m ^ 2) * (3 * b * mBar - 1) + 3 * b * (m - n) + n * (m + n)) / (3 * p),
     (-(m + n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
     (w * nBar * (m - n) * (m + n) * (3 * b * mBar - 1) + 3 * b * (n - m) - n * (m + n) + 3 * p) /
       (3 * p),
     ((m * nBar * (m - n) + m + n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) /
       p ^ 2 ]

theorem b_case4_def (p b m n mBar nBar w : ℤ) :
    b_case4 p b m n mBar nBar w =
      ![ (w * nBar * (n ^ 2 - m ^ 2) * (3 * b * mBar - 1) + 3 * b * (m - n) + n * (m + n)) /
           (3 * p),
         (-(m + n) * (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / (3 * p),
         (w * nBar * (m - n) * (m + n) * (3 * b * mBar - 1) + 3 * b * (n - m) - n * (m + n) +
           3 * p) / (3 * p),
         ((m * nBar * (m - n) + m + n) *
           (w * nBar * (m + n) * (3 * b * mBar - 1) - 3 * b + m)) / p ^ 2 ] :=
  rfl

end LatticeDefinitions

section FormalLaurentCarriers

/-- First branch exponent $p \frac{(3k - 1)k}{2} + 3 a k$ in the Laurent expansion of
$Q(q^a, q^p)$ (`\eqref{qpideq}`). -/
def quintExp1 (a p k : ℤ) : ℤ :=
  p * ((3 * k - 1) * k / 2) + 3 * a * k

theorem quintExp1_def (a p k : ℤ) :
    quintExp1 a p k = p * ((3 * k - 1) * k / 2) + 3 * a * k :=
  rfl

/-- Second branch exponent $p \frac{(3k - 1)k}{2} + 3 a k + (a + p k)$ in the Laurent expansion
of $Q(q^a, q^p)$ (`\eqref{qpideq}`). -/
def quintExp2 (a p k : ℤ) : ℤ :=
  p * ((3 * k - 1) * k / 2) + 3 * a * k + (a + p * k)

theorem quintExp2_def (a p k : ℤ) :
    quintExp2 a p k = p * ((3 * k - 1) * k / 2) + 3 * a * k + (a + p * k) :=
  rfl

lemma two_mul_pentagonal_int (k : ℤ) : 2 * ((3 * k - 1) * k / 2) = (3 * k - 1) * k := by
  have hdvd : 2 ∣ (3 * k - 1) * k := by
    rw [show (3 * k - 1) * k = k * (k - 1) + 2 * k ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
  exact Int.two_mul_ediv_two_of_even (even_iff_two_dvd.mpr hdvd)

lemma quintExp2_eq_quintExp1_neg (a p k : ℤ) :
    quintExp2 a p k = quintExp1 (-a) p (-k) + a := by
  rw [quintExp2_def, quintExp1_def]
  have h1 := two_mul_pentagonal_int k
  have h2 := two_mul_pentagonal_int (-k)
  have h3 : (3 * (-k) - 1) * (-k) = (3 * k - 1) * k + 2 * k := by ring
  have hrel : (3 * (-k) - 1) * (-k) / 2 = (3 * k - 1) * k / 2 + k := by omega
  rw [hrel]
  ring

lemma quintExp1_lower_bound {p : ℤ} (hp : 0 < p) (a k : ℤ) :
    -(9 * a ^ 2) ≤ quintExp1 a p k := by
  rw [quintExp1_def]
  have hpent := two_mul_pentagonal_int k
  have hkk : 0 ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with hk | hk <;> nlinarith
  have hsq : k ^ 2 ≤ (3 * k - 1) * k / 2 := by nlinarith
  have hp_ge : k ^ 2 ≤ p * ((3 * k - 1) * k / 2) := by nlinarith
  nlinarith [sq_nonneg (k + 3 * a), sq_nonneg (k - 3 * a)]

lemma quintExp2_lower_bound {p : ℤ} (hp : 0 < p) (a k : ℤ) :
    a - 9 * a ^ 2 ≤ quintExp2 a p k := by
  rw [quintExp2_eq_quintExp1_neg]
  have h := quintExp1_lower_bound hp (-a) (-k)
  linarith [show (-a) ^ 2 = a ^ 2 by ring]

lemma quintExp1_sublevel_finite {p : ℤ} (hp : 0 < p) (a N : ℤ) :
    {k : ℤ | quintExp1 a p k ≤ N}.Finite := by
  let B : ℤ := |N| + 9 * a ^ 2 + 3 * |a| + 1
  refine (Set.finite_Icc (-B) B).subset fun k hk ↦ ?_
  rw [Set.mem_ofPred, quintExp1_def] at hk
  have hpent := two_mul_pentagonal_int k
  have hkk : 0 ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h <;> nlinarith
  have hsq : k ^ 2 ≤ (3 * k - 1) * k / 2 := by nlinarith
  have hp_ge : k ^ 2 ≤ p * ((3 * k - 1) * k / 2) := by nlinarith
  have hbound : k ^ 2 - 3 * |a| * |k| ≤ N := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 k with hk0 | hk0
    · rw [abs_of_nonneg ha, abs_of_nonneg hk0]
      nlinarith
    · rw [abs_of_nonneg ha, abs_of_nonpos hk0]
      nlinarith
    · rw [abs_of_nonpos ha, abs_of_nonneg hk0]
      nlinarith
    · rw [abs_of_nonpos ha, abs_of_nonpos hk0]
      nlinarith
  have habs_le : |k| ≤ B := by
    by_contra hgt
    have hgt' : B < |k| := not_le.mp hgt
    dsimp only [B] at hgt'
    have hk2 : |k| ^ 2 = k ^ 2 := sq_abs k
    have hN : N ≤ |N| := le_abs_self N
    nlinarith [sq_nonneg a, abs_nonneg a, abs_nonneg N]
  exact abs_le.mp habs_le

lemma quintExp1_fiber_finite {p : ℤ} (hp : 0 < p) (a t : ℤ) :
    {k : ℤ | quintExp1 a p k = t}.Finite :=
  (quintExp1_sublevel_finite hp a t).subset fun _ hk ↦ le_of_eq hk

lemma quintExp2_fiber_finite {p : ℤ} (hp : 0 < p) (a t : ℤ) :
    {k : ℤ | quintExp2 a p k = t}.Finite := by
  have h := (quintExp1_fiber_finite hp (-a) (t - a)).preimage neg_injective.injOn
  refine h.subset fun k hk ↦ ?_
  rw [Set.mem_ofPred] at hk
  rw [Set.mem_preimage, Set.mem_ofPred]
  rw [quintExp2_eq_quintExp1_neg] at hk
  linarith

/-- Coefficient at $q^t$ of the formal Laurent expansion of $Q(q^a, q^p)$ for $p > 0$ (and $0$ for
$p \le 0$). -/
noncomputable def quintRawCoeff (a p t : ℤ) : ℤ :=
  if hp : 0 < p then
    ((quintExp1_fiber_finite hp a t).toFinset.card : ℤ) -
      ((quintExp2_fiber_finite hp a t).toFinset.card : ℤ)
  else 0

theorem quintRawCoeff_def (a p t : ℤ) :
    quintRawCoeff a p t =
      if hp : 0 < p then
        ((quintExp1_fiber_finite hp a t).toFinset.card : ℤ) -
          ((quintExp2_fiber_finite hp a t).toFinset.card : ℤ)
      else 0 :=
  rfl

lemma quintRawCoeff_bddBelow (a p : ℤ) : BddBelow (Function.support (quintRawCoeff a p)) := by
  refine ⟨min (-(9 * a ^ 2)) (a - 9 * a ^ 2), fun t ht ↦ ?_⟩
  rw [Function.mem_support] at ht
  by_cases hp : 0 < p
  · simp only [quintRawCoeff, hp, ↓reduceDIte] at ht
    by_contra hlt
    have hlt' : t < min (-(9 * a ^ 2)) (a - 9 * a ^ 2) := not_le.mp hlt
    have hmin1 : min (-(9 * a ^ 2)) (a - 9 * a ^ 2) ≤ -(9 * a ^ 2) := min_le_left _ _
    have hmin2 : min (-(9 * a ^ 2)) (a - 9 * a ^ 2) ≤ a - 9 * a ^ 2 := min_le_right _ _
    have h1 : (quintExp1_fiber_finite hp a t).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hk
      linarith [quintExp1_lower_bound hp a k]
    have h2 : (quintExp2_fiber_finite hp a t).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hk
      linarith [quintExp2_lower_bound hp a k]
    rw [h1, h2] at ht
    exact ht (by simp)
  · simp [quintRawCoeff, hp] at ht

/-- Formal Laurent series $Q(q^a, q^p) \in \mathbb{Z}\mathopen{(\!(}X\mathclose{)\!)}$
(`LaurentSeries ℤ`). -/
noncomputable def quintLaurent (a p : ℤ) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (quintRawCoeff a p) (quintRawCoeff_bddBelow a p)

@[simp]
theorem coeff_quintLaurent (a p t : ℤ) : (quintLaurent a p).coeff t = quintRawCoeff a p t := by
  change (HahnSeries.ofSuppBddBelow (quintRawCoeff a p) (quintRawCoeff_bddBelow a p)).coeff t = _
  rw [HahnSeries.coeff_ofSuppBddBelow]

/-- Formal Laurent series product
$Q(q^{bm}, q^p) Q(q^{bn}, q^p) \in \mathbb{Z}\mathopen{(\!(}X\mathclose{)\!)}$ (`\eqref{anqn}`,
`\eqref{mainthmeq1}`). -/
noncomputable def quintProdLaurent (p b m n : ℤ) : LaurentSeries ℤ :=
  quintLaurent (b * m) p * quintLaurent (b * n) p

theorem quintProdLaurent_def (p b m n : ℤ) :
    quintProdLaurent p b m n = quintLaurent (b * m) p * quintLaurent (b * n) p :=
  rfl

/-- Formal Laurent coefficient $a_t \in \mathbb{Z}$ of $Q(q^{bm}, q^p) Q(q^{bn}, q^p)$
(`\eqref{mainthmeq1}`). -/
noncomputable def quintProdCoeff (p b m n t : ℤ) : ℤ :=
  (quintProdLaurent p b m n).coeff t

theorem quintProdCoeff_def (p b m n t : ℤ) :
    quintProdCoeff p b m n t = (quintProdLaurent p b m n).coeff t :=
  rfl

/-- Formal power series $(X^d; X^d)_\infty \in \mathbb{Z}\llbracket X \rrbracket$ via Euler's
pentagonal series (and $1$ at $d = 0$). -/
noncomputable def qPochSelfPowerSeries (d : ℕ) : PowerSeries ℤ :=
  if d = 0 then 1
  else PowerSeries.mk fun n ↦ if d ∣ n then (PowerSeries.pentagonalSeries ℤ).coeff (n / d) else 0

theorem qPochSelfPowerSeries_def (d : ℕ) :
    qPochSelfPowerSeries d =
      if d = 0 then 1
      else PowerSeries.mk fun n ↦
        if d ∣ n then (PowerSeries.pentagonalSeries ℤ).coeff (n / d) else 0 :=
  rfl

@[simp]
theorem constantCoeff_qPochSelfPowerSeries (d : ℕ) :
    PowerSeries.constantCoeff (qPochSelfPowerSeries d) = 1 := by
  unfold qPochSelfPowerSeries
  split_ifs with hd
  · simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    have h0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
      simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) 0
    simp [h0]

/-- Formal power series $(X^d; X^d)_\infty^{-1} \in \mathbb{Z}\llbracket X \rrbracket$, defined as
the multiplicative inverse of `qPochSelfPowerSeries d`. -/
noncomputable def invQPochSelfPowerSeries (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (qPochSelfPowerSeries d) 1

theorem qPochSelfPowerSeries_mul_inv (d : ℕ) :
    qPochSelfPowerSeries d * invQPochSelfPowerSeries d = 1 :=
  PowerSeries.mul_invOfUnit (qPochSelfPowerSeries d) 1 (constantCoeff_qPochSelfPowerSeries d)

theorem inv_mul_qPochSelfPowerSeries (d : ℕ) :
    invQPochSelfPowerSeries d * qPochSelfPowerSeries d = 1 := by
  rw [mul_comm, qPochSelfPowerSeries_mul_inv]

/-- Formal Laurent series
$\frac{Q(q^{bm}, q^p) Q(q^{bn}, q^p)}{(q^p; q^p)_\infty^2} \in
\mathbb{Z}\mathopen{(\!(}X\mathclose{)\!)}$ (`\eqref{maincoreq1}`). -/
noncomputable def corProdLaurent (p b m n : ℤ) : LaurentSeries ℤ :=
  quintProdLaurent p b m n *
    HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries p.toNat ^ 2)

theorem corProdLaurent_def (p b m n : ℤ) :
    corProdLaurent p b m n =
      quintProdLaurent p b m n *
        HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries p.toNat ^ 2) :=
  rfl

/-- Formal Laurent coefficient $c_t \in \mathbb{Z}$ of
$\frac{Q(q^{bm}, q^p) Q(q^{bn}, q^p)}{(q^p; q^p)_\infty^2}$ (`\eqref{maincoreq1}`). -/
noncomputable def corProdCoeff (p b m n t : ℤ) : ℤ :=
  (corProdLaurent p b m n).coeff t

theorem corProdCoeff_def (p b m n t : ℤ) :
    corProdCoeff p b m n t = (corProdLaurent p b m n).coeff t :=
  rfl

lemma g1QuadHalf_bounds {p : ℤ} (hp : 0 < p) (c u : ℤ) :
    -((2 * c - p) ^ 2) ≤ c * u + p * (u * (u - 1) / 2) ∧
      ∀ M : ℤ, c * u + p * (u * (u - 1) / 2) ≤ M →
        |u| ≤ |M| + (2 * c - p) ^ 2 + |2 * c - p| + 1 := by
  have htri : 2 * (u * (u - 1) / 2) = u * (u - 1) :=
    Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self u)
  have hp_sq : u ^ 2 ≤ p * u ^ 2 := by nlinarith [sq_nonneg u]
  refine ⟨?_, fun M hM ↦ ?_⟩
  · nlinarith [sq_nonneg (2 * u + (2 * c - p)), sq_nonneg (2 * c - p)]
  · by_contra hgt
    have hgt' : |M| + (2 * c - p) ^ 2 + |2 * c - p| + 1 < |u| := not_le.mp hgt
    have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have hdu : -(|2 * c - p| * |u|) ≤ (2 * c - p) * u := by
      rcases le_total 0 (2 * c - p) with hd | hd <;> rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hd, abs_of_nonneg hu]
        nlinarith
      · rw [abs_of_nonneg hd, abs_of_nonpos hu]
        nlinarith
      · rw [abs_of_nonpos hd, abs_of_nonneg hu]
        nlinarith
      · rw [abs_of_nonpos hd, abs_of_nonpos hu]
        nlinarith
    have h2 : u ^ 2 - |2 * c - p| * |u| ≤ 2 * M := by nlinarith
    have hMabs : M ≤ |M| := le_abs_self M
    nlinarith [sq_nonneg (2 * c - p), abs_nonneg M, abs_nonneg (2 * c - p)]

lemma g1QuadFull_bounds {p : ℤ} (hp : 0 < p) (c r : ℤ) :
    -(c ^ 2) ≤ r * (p - 2 * c) + p * r * (r - 1) ∧
      ∀ M : ℤ, r * (p - 2 * c) + p * r * (r - 1) ≤ M →
        |r| ≤ |M| + c ^ 2 + 2 * |c| + 1 := by
  have hp_sq : r ^ 2 ≤ p * r ^ 2 := by nlinarith [sq_nonneg r]
  refine ⟨by nlinarith [sq_nonneg (r - c)], fun M hM ↦ ?_⟩
  by_contra hgt
  have hgt' : |M| + c ^ 2 + 2 * |c| + 1 < |r| := not_le.mp hgt
  have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
  have hcr : -(2 * |c| * |r|) ≤ -2 * c * r := by
    rcases le_total 0 c with hc | hc <;> rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hc, abs_of_nonneg hr]
      nlinarith
    · rw [abs_of_nonneg hc, abs_of_nonpos hr]
      nlinarith
    · rw [abs_of_nonpos hc, abs_of_nonneg hr]
      nlinarith
    · rw [abs_of_nonpos hc, abs_of_nonpos hr]
      nlinarith
  have hMabs : M ≤ |M| := le_abs_self M
  nlinarith [sq_nonneg c, abs_nonneg M, abs_nonneg c]

lemma G1_lower_bound {p : ℤ} (hp : 0 < p) (b m n : ℤ) (x : Fin 4 → ℤ) :
    -((2 * (b * m) - p) ^ 2 + (2 * (b * n) - p) ^ 2 + (b * m) ^ 2 + (b * n) ^ 2) ≤
      G1 p b m n x := by
  rw [G1_def]
  have hu := (g1QuadHalf_bounds hp (b * m) (x 2)).1
  have hv := (g1QuadHalf_bounds hp (b * n) (x 3)).1
  have hr := (g1QuadFull_bounds hp (b * m) (x 0)).1
  have hs := (g1QuadFull_bounds hp (b * n) (x 1)).1
  rw [mul_assoc 2 b m, mul_assoc 2 b n]
  linarith

lemma G1_fiber_finite {p : ℤ} (hp : 0 < p) (b m n N : ℤ) :
    {x : Fin 4 → ℤ | G1 p b m n x = N}.Finite := by
  let L : ℤ := (2 * (b * m) - p) ^ 2 + (2 * (b * n) - p) ^ 2 + (b * m) ^ 2 + (b * n) ^ 2
  let M : ℤ := N + L
  let B : ℤ := |M| + L + |2 * (b * m) - p| + |2 * (b * n) - p| + 2 * |b * m| + 2 * |b * n| + 1
  have hbox : (Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (-B) B).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  refine hbox.subset fun x hx ↦ ?_
  rw [Set.mem_ofPred, G1_def, mul_assoc 2 b m, mul_assoc 2 b n] at hx
  have hu := g1QuadHalf_bounds hp (b * m) (x 2)
  have hv := g1QuadHalf_bounds hp (b * n) (x 3)
  have hr := g1QuadFull_bounds hp (b * m) (x 0)
  have hs := g1QuadFull_bounds hp (b * n) (x 1)
  intro i _
  rw [Set.mem_Icc, ← abs_le]
  dsimp only [B, L]
  fin_cases i
  · change |x 0| ≤ _
    have hle := hr.2 M (by
      dsimp only [M, L]
      linarith [hu.1, hv.1, hs.1, sq_nonneg (b * m)])
    linarith [sq_nonneg (2 * (b * m) - p), sq_nonneg (2 * (b * n) - p), sq_nonneg (b * n),
      abs_nonneg (2 * (b * m) - p), abs_nonneg (2 * (b * n) - p), abs_nonneg (b * n)]
  · change |x 1| ≤ _
    have hle := hs.2 M (by
      dsimp only [M, L]
      linarith [hu.1, hv.1, hr.1, sq_nonneg (b * n)])
    linarith [sq_nonneg (2 * (b * m) - p), sq_nonneg (2 * (b * n) - p), sq_nonneg (b * m),
      abs_nonneg (2 * (b * m) - p), abs_nonneg (2 * (b * n) - p), abs_nonneg (b * m)]
  · change |x 2| ≤ _
    have hle := hu.2 M (by
      dsimp only [M, L]
      linarith [hv.1, hr.1, hs.1, sq_nonneg (2 * (b * m) - p)])
    linarith [sq_nonneg (2 * (b * n) - p), sq_nonneg (b * m), sq_nonneg (b * n),
      abs_nonneg (2 * (b * n) - p), abs_nonneg (b * m), abs_nonneg (b * n)]
  · change |x 3| ≤ _
    have hle := hv.2 M (by
      dsimp only [M, L]
      linarith [hu.1, hr.1, hs.1, sq_nonneg (2 * (b * n) - p)])
    linarith [sq_nonneg (2 * (b * m) - p), sq_nonneg (b * m), sq_nonneg (b * n),
      abs_nonneg (2 * (b * m) - p), abs_nonneg (b * m), abs_nonneg (b * n)]

/-- Coefficient at $q^N$ of the formal fourfold Jacobi series
$\sum_{r, s, u, v \in \mathbb{Z}} (-1)^{F_1(r, s, u, v)} q^{G_1(r, s, u, v)}$ for $p > 0$. -/
noncomputable def fourfoldRawCoeff (p b m n N : ℤ) : ℤ :=
  if hp : 0 < p then
    ∑ x ∈ (G1_fiber_finite hp b m n N).toFinset, (Int.negOnePow (F1 x) : ℤ)
  else 0

theorem fourfoldRawCoeff_def (p b m n N : ℤ) :
    fourfoldRawCoeff p b m n N =
      if hp : 0 < p then
        ∑ x ∈ (G1_fiber_finite hp b m n N).toFinset, (Int.negOnePow (F1 x) : ℤ)
      else 0 :=
  rfl

lemma fourfoldRawCoeff_bddBelow (p b m n : ℤ) :
    BddBelow (Function.support (fourfoldRawCoeff p b m n)) := by
  refine ⟨-((2 * (b * m) - p) ^ 2 + (2 * (b * n) - p) ^ 2 + (b * m) ^ 2 + (b * n) ^ 2),
    fun N hN ↦ ?_⟩
  rw [Function.mem_support] at hN
  by_cases hp : 0 < p
  · simp only [fourfoldRawCoeff, hp, ↓reduceDIte] at hN
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hemp : (G1_fiber_finite hp b m n N).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hx
      linarith [G1_lower_bound hp b m n x]
    rw [hemp, Finset.sum_empty] at hN
    exact hN rfl
  · simp [fourfoldRawCoeff, hp] at hN

/-- Formal Laurent series
$\sum_{\mathbf{x} \in \mathbb{Z}^4} (-1)^{F_1(\mathbf{x})} q^{G_1(\mathbf{x})} \in
\mathbb{Z}\mathopen{(\!(}X\mathclose{)\!)}$. -/
noncomputable def fourfoldLaurent (p b m n : ℤ) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (fourfoldRawCoeff p b m n) (fourfoldRawCoeff_bddBelow p b m n)

@[simp]
theorem coeff_fourfoldLaurent (p b m n N : ℤ) :
    (fourfoldLaurent p b m n).coeff N = fourfoldRawCoeff p b m n N := by
  change (HahnSeries.ofSuppBddBelow _ _).coeff N = _
  rw [HahnSeries.coeff_ofSuppBddBelow]

lemma subVec_injective {p : ℤ} (hp : p ≠ 0) (m nBar tau : ℤ) :
    Function.Injective (subVec p m nBar tau) := by
  intro x y hxy
  have h0 : x 0 = y 0 := by simpa using congrFun hxy 0
  have h1 : x 1 = y 1 := by simpa using congrFun hxy 1
  have h2 : x 2 = y 2 := by simpa using congrFun hxy 2
  have h3 : vSub p m nBar tau x = vSub p m nBar tau y := by simpa using congrFun hxy 3
  rw [vSub_def, vSub_def, h0, h1, h2] at h3
  have hp3 : p * x 3 = p * y 3 := by linarith
  have h3' : x 3 = y 3 := mul_left_cancel₀ hp hp3
  ext i
  fin_cases i <;> assumption

lemma gExpr_fiber_finite {p : ℤ} (hp : 0 < p) (b m n nBar tau N : ℤ) :
    {x : Fin 4 → ℤ | gExpr p b m n nBar tau x = N}.Finite := by
  have hunion :
      (⋃ r ∈ Finset.Ico (p * N) (p * (N + 1)),
        subVec p m nBar tau ⁻¹' {z : Fin 4 → ℤ | G1 p b m n z = r + b * tau}).Finite :=
    Finset.finite_toSet _ |>.biUnion fun r _ ↦
      (G1_fiber_finite hp b m n (r + b * tau)).preimage (subVec_injective hp.ne' m nBar tau).injOn
  refine hunion.subset fun x hx ↦ ?_
  rw [Set.mem_ofPred, gExpr_def, G2_def] at hx
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_preimage, Set.mem_ofPred]
  let val := G1 p b m n (subVec p m nBar tau x) - b * tau
  refine ⟨val, ?_, by ring⟩
  have hmod : 0 ≤ val % p := Int.emod_nonneg val hp.ne'
  have hlt : val % p < p := Int.emod_lt_of_pos val hp
  have hdiv : p * (val / p) + val % p = val := Int.mul_ediv_add_emod val p
  have hx' : val / p = N := hx
  rw [hx'] at hdiv
  exact ⟨by linarith, by linarith⟩

/-- Coefficient $c_N$ at $q^N$ of the residue-restricted series
$\sum_{\mathbf{x} \in \mathbb{Z}^4} (-1)^{f(\mathbf{x})} q^{g(\mathbf{x})}$ (`\eqref{F2gsum}`). -/
noncomputable def restrictedRawCoeff (p b m n nBar tau N : ℤ) : ℤ :=
  if hp : 0 < p then
    ∑ x ∈ (gExpr_fiber_finite hp b m n nBar tau N).toFinset,
      (Int.negOnePow (fExpr p m nBar tau x) : ℤ)
  else 0

theorem restrictedRawCoeff_def (p b m n nBar tau N : ℤ) :
    restrictedRawCoeff p b m n nBar tau N =
      if hp : 0 < p then
        ∑ x ∈ (gExpr_fiber_finite hp b m n nBar tau N).toFinset,
          (Int.negOnePow (fExpr p m nBar tau x) : ℤ)
      else 0 :=
  rfl

lemma restrictedRawCoeff_bddBelow (p b m n nBar tau : ℤ) :
    BddBelow (Function.support (restrictedRawCoeff p b m n nBar tau)) := by
  let L : ℤ := (2 * (b * m) - p) ^ 2 + (2 * (b * n) - p) ^ 2 + (b * m) ^ 2 + (b * n) ^ 2
  refine ⟨(-L - b * tau) / p - 1, fun N hN ↦ ?_⟩
  rw [Function.mem_support] at hN
  by_cases hp : 0 < p
  · simp only [restrictedRawCoeff, hp, ↓reduceDIte] at hN
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hemp : (gExpr_fiber_finite hp b m n nBar tau N).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred, gExpr_def, G2_def] at hx
      have hge := G1_lower_bound hp b m n (subVec p m nBar tau x)
      have hdiv := Int.ediv_le_ediv hp (show -L - b * tau ≤
          G1 p b m n (subVec p m nBar tau x) - b * tau by
        dsimp only [L]
        linarith)
      omega
    rw [hemp, Finset.sum_empty] at hN
    exact hN rfl
  · simp [restrictedRawCoeff, hp] at hN

/-- Formal Laurent series
$\sum_{\mathbf{x} \in \mathbb{Z}^4} (-1)^{f(\mathbf{x})} q^{g(\mathbf{x})} = \sum_N c_N q^N$
(`\eqref{F2gsum}`). -/
noncomputable def restrictedLaurent (p b m n nBar tau : ℤ) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (restrictedRawCoeff p b m n nBar tau)
    (restrictedRawCoeff_bddBelow p b m n nBar tau)

@[simp]
theorem coeff_restrictedLaurent (p b m n nBar tau N : ℤ) :
    (restrictedLaurent p b m n nBar tau).coeff N = restrictedRawCoeff p b m n nBar tau N := by
  change (HahnSeries.ofSuppBddBelow _ _).coeff N = _
  rw [HahnSeries.coeff_ofSuppBddBelow]

end FormalLaurentCarriers

end Papers.arxiv_2606_06701
