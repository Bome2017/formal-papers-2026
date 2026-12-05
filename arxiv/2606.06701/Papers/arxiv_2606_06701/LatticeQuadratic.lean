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

public import Papers.arxiv_2606_06701.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Quadratic Matrix Form, Cases 1–2 Lattice Involutions, and Table 1

This module establishes the first half of the algebraic lattice machinery of Taylor Daniels,
Tim Huber, James McLaughlin, and Dongxi Ye, *Vanishing coefficients in products of quintuple
products* (`arXiv:2606.06701`):

* Exact divisibility of $G_2(\mathbf{x}) - b\tau$ by $p$ (`dvd_G2_sub_btau`, `\eqref{grsuveq}`).
* Symmetric quadratic-form representation `\eqref{eq:g(x)MatForm}` (`gQuadMat`, `gLinVec`,
  `gConstTerm`, `gExpr_eq_quadMatForm`, `gExpr_eq_of_quadMat_invariance`).
* $\mathbb{Z}/2\mathbb{Z}$ parity reduction helpers (`zmod2_cases`, `zmod2_two`, `zmod2_three`,
  `zmod2_add_eq_one_of_sq_add_sq_odd`, `modEq_two_succ_of_zmod2_sub`).
* Full integrality and involution verification `\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}` for
  **Case 1** and **Case 2** (`case1_integrality`, `case1_involution_props`,
  `A_case2_eq_neg_A_case1`, `case2_integrality`, `case2_involution_props`).
* Exact verification of all six rows of **Table 1** (`\ref{tab1}`, $p = 13, 37, 61, 73, 97, 109$)
  and the numerical $v$-substitution display for $p = 13, \tau = 9$.
-/

@[expose] public section

namespace Papers.arxiv_2606_06701

section DivisibilityHelpers

lemma fin4_eq_or (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

@[simp]
lemma vec4_zero {α : Type*} (a b c d : α) : ![a, b, c, d] (0 : Fin 4) = a :=
  rfl

@[simp]
lemma vec4_one {α : Type*} (a b c d : α) : ![a, b, c, d] (1 : Fin 4) = b :=
  rfl

@[simp]
lemma vec4_two {α : Type*} (a b c d : α) : ![a, b, c, d] (2 : Fin 4) = c :=
  rfl

@[simp]
lemma vec4_three {α : Type*} (a b c d : α) : ![a, b, c, d] (3 : Fin 4) = d :=
  rfl

lemma dvd_of_dvd_mul_of_modEq_one {p a aBar X : ℤ}
    (ha : a * aBar ≡ 1 [ZMOD p]) (hX : p ∣ a * X) : p ∣ X := by
  rw [Int.modEq_iff_dvd] at ha
  obtain ⟨k, hk⟩ := ha
  obtain ⟨q, hq⟩ := hX
  refine ⟨aBar * q + k * X, ?_⟩
  linear_combination aBar * hq + X * hk

lemma odd_of_mod_four_one {p : ℤ} (hp : p ≡ 1 [ZMOD 4]) : Odd p := by
  rw [Int.modEq_iff_dvd] at hp
  obtain ⟨k, hk⟩ := hp
  refine ⟨-(2 * k), ?_⟩
  linarith

lemma dvd_of_dvd_two_mul_of_odd {p X : ℤ} (hp : Odd p) (hX : p ∣ 2 * X) : p ∣ X := by
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨q, hq⟩ := hX
  refine ⟨X - k * q, ?_⟩
  linear_combination -k * hq

lemma isCoprime_three_of_mod_twelve_one {p : ℤ} (hp : p ≡ 1 [ZMOD 12]) :
    IsCoprime (3 : ℤ) p := by
  rw [Int.modEq_iff_dvd] at hp
  obtain ⟨k, hk⟩ := hp
  refine ⟨4 * k, 1, ?_⟩
  linear_combination -hk

lemma isCoprime_three_of_mod_twelve_five {p : ℤ} (hp : p ≡ 5 [ZMOD 12]) :
    IsCoprime (3 : ℤ) p := by
  rw [Int.modEq_iff_dvd] at hp
  obtain ⟨k, hk⟩ := hp
  refine ⟨-4 * k + 2, -1, ?_⟩
  linear_combination hk

lemma dvd_three_mul_of_mod_twelve_one {p X : ℤ} (hp12 : p ≡ 1 [ZMOD 12])
    (h3 : 3 ∣ X) (hp : p ∣ X) : 3 * p ∣ X :=
  (isCoprime_three_of_mod_twelve_one hp12).mul_dvd h3 hp

lemma dvd_three_mul_of_mod_twelve_five {p X : ℤ} (hp12 : p ≡ 5 [ZMOD 12])
    (h3 : 3 ∣ X) (hp : p ∣ X) : 3 * p ∣ X :=
  (isCoprime_three_of_mod_twelve_five hp12).mul_dvd h3 hp

lemma zmod2_cast_ediv_of_dvd_of_odd {D X : ℤ} (hdvd : D ∣ X) (hD : (D : ZMod 2) = 1) :
    ((X / D : ℤ) : ZMod 2) = (X : ZMod 2) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hD
    exact zero_ne_one hD
  rw [Int.mul_ediv_cancel_left q hD0, Int.cast_mul, hD, one_mul]

lemma matrix_cast_rat_injective :
    Function.Injective (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) := by
  intro M N hMN
  ext i j
  exact Int.cast_injective (congrFun (congrFun hMN i) j)

lemma vec_cast_rat_injective :
    Function.Injective (fun v : Fin 4 → ℤ ↦ fun i ↦ (v i : ℚ)) := by
  intro u v huv
  ext i
  exact Int.cast_injective (congrFun huv i)

lemma matrix_cast_sq_sub_one (M : Matrix (Fin 4) (Fin 4) ℤ) :
    (M ^ 2 - 1).map (Int.cast : ℤ → ℚ) = (M.map (Int.cast : ℤ → ℚ)) ^ 2 - 1 := by
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four]

lemma vec_cast_add_one_mulVec (M : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ) :
    (fun i ↦ (((M + 1).mulVec v) i : ℚ)) =
      ((M.map (Int.cast : ℤ → ℚ) + 1).mulVec fun j ↦ (v j : ℚ)) := by
  ext i
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply]

/-- Exact divisibility of $G_2(\mathbf{x}) - b\tau$ by $p$ (`\eqref{grsuveq}`). -/
theorem dvd_G2_sub_btau {p b m n nBar tau : ℤ} (hnBar : n * nBar ≡ 1 [ZMOD p])
    (x : Fin 4 → ℤ) :
    p ∣ G2 p b m n nBar tau x - b * tau := by
  rw [Int.modEq_iff_dvd] at hnBar
  obtain ⟨k, hk⟩ := hnBar
  rw [G2_def, G1_def, subVec_zero, subVec_one, subVec_two, subVec_three, vSub_def]
  set v0 := 2 * m * x 0 * nBar - m * x 2 * nBar + tau * nBar + 2 * x 1 + p * x 3
  refine ⟨(x 2 * (x 2 - 1) / 2) + (v0 * (v0 - 1) / 2) + x 0 + x 0 * (x 0 - 1) +
      x 1 + x 1 * (x 1 - 1) + b * n * x 3 - b * k * (2 * m * x 0 - m * x 2 + tau), ?_⟩
  linear_combination -b * (2 * m * x 0 - m * x 2 + tau) * hk

lemma gExpr_cast_rat {p b m n nBar tau : ℤ} (hnBar : n * nBar ≡ 1 [ZMOD p])
    (x : Fin 4 → ℤ) :
    (gExpr p b m n nBar tau x : ℚ) =
      ((b * m * x 2 : ℚ) + p * (x 2 * (x 2 - 1) / 2) +
        b * n * (vSub p m nBar tau x : ℚ) +
        p * ((vSub p m nBar tau x : ℚ) * ((vSub p m nBar tau x : ℚ) - 1) / 2) +
        x 0 * (p - 2 * b * m) + p * x 0 * (x 0 - 1) +
        x 1 * (p - 2 * b * n) + p * x 1 * (x 1 - 1) - b * tau) / p := by
  rw [gExpr_def, Int.cast_div_charZero (dvd_G2_sub_btau hnBar x)]
  rw [G2_def, G1_def, subVec_zero, subVec_one, subVec_two, subVec_three]
  push_cast
  rw [Int.cast_div_charZero (Int.even_mul_pred_self (x 2)).two_dvd,
    Int.cast_div_charZero (Int.even_mul_pred_self (vSub p m nBar tau x)).two_dvd]
  push_cast
  rfl

end DivisibilityHelpers

section QuadraticMatrixForm

/-- Symmetric $4 \times 4$ rational matrix $\mathbf{Q}$ representing the quadratic part of
$g(\mathbf{x})$ in `\eqref{eq:g(x)MatForm}`. -/
noncomputable def gQuadMat (p m nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  let mQ : ℚ := m
  let nQ : ℚ := nBar
  let pQ : ℚ := p
  Matrix.of
    ![ ![1 + 2 * mQ ^ 2 * nQ ^ 2, 2 * mQ * nQ, -(mQ ^ 2 * nQ ^ 2), mQ * nQ * pQ],
       ![2 * mQ * nQ, 3, -(mQ * nQ), pQ],
       ![-(mQ ^ 2 * nQ ^ 2), -(mQ * nQ), (1 + mQ ^ 2 * nQ ^ 2) / 2, -(mQ * nQ * pQ) / 2],
       ![mQ * nQ * pQ, pQ, -(mQ * nQ * pQ) / 2, pQ ^ 2 / 2] ]

theorem gQuadMat_def (p m nBar : ℤ) :
    gQuadMat p m nBar =
      let mQ : ℚ := m
      let nQ : ℚ := nBar
      let pQ : ℚ := p
      Matrix.of
        ![ ![1 + 2 * mQ ^ 2 * nQ ^ 2, 2 * mQ * nQ, -(mQ ^ 2 * nQ ^ 2), mQ * nQ * pQ],
           ![2 * mQ * nQ, 3, -(mQ * nQ), pQ],
           ![-(mQ ^ 2 * nQ ^ 2), -(mQ * nQ), (1 + mQ ^ 2 * nQ ^ 2) / 2, -(mQ * nQ * pQ) / 2],
           ![mQ * nQ * pQ, pQ, -(mQ * nQ * pQ) / 2, pQ ^ 2 / 2] ] :=
  rfl

/-- Linear coefficient vector $\mathbf{z} \in \mathbb{Q}^4$ in `\eqref{eq:g(x)MatForm}`. -/
noncomputable def gLinVec (p b m n nBar tau : ℤ) : Fin 4 → ℚ :=
  let mQ : ℚ := m
  let nQ : ℚ := n
  let nbQ : ℚ := nBar
  let pQ : ℚ := p
  let bQ : ℚ := b
  let tQ : ℚ := tau
  ![ (-2 * bQ * mQ + 2 * bQ * mQ * nQ * nbQ) / pQ + mQ * nbQ * (2 * tQ * nbQ - 1),
     (-2 * bQ * nQ + 2 * bQ * nQ) / pQ + (2 * tQ * nbQ - 1),
     (bQ * mQ - bQ * mQ * nQ * nbQ) / pQ - (1 + mQ * nbQ * (2 * tQ * nbQ - 1)) / 2,
     bQ * nQ + (2 * tQ * nbQ - 1) * pQ / 2 ]

theorem gLinVec_def (p b m n nBar tau : ℤ) :
    gLinVec p b m n nBar tau =
      let mQ : ℚ := m
      let nQ : ℚ := n
      let nbQ : ℚ := nBar
      let pQ : ℚ := p
      let bQ : ℚ := b
      let tQ : ℚ := tau
      ![ (-2 * bQ * mQ + 2 * bQ * mQ * nQ * nbQ) / pQ + mQ * nbQ * (2 * tQ * nbQ - 1),
         (-2 * bQ * nQ + 2 * bQ * nQ) / pQ + (2 * tQ * nbQ - 1),
         (bQ * mQ - bQ * mQ * nQ * nbQ) / pQ - (1 + mQ * nbQ * (2 * tQ * nbQ - 1)) / 2,
         bQ * nQ + (2 * tQ * nbQ - 1) * pQ / 2 ] :=
  rfl

/-- Constant term $c \in \mathbb{Q}$ in `\eqref{eq:g(x)MatForm}`. -/
noncomputable def gConstTerm (p b n nBar tau : ℤ) : ℚ :=
  ((b : ℚ) * tau * (n * nBar - 1)) / p + (tau : ℚ) * nBar * (tau * nBar - 1) / 2

lemma gQuadMat_transpose (p m nBar : ℤ) :
    (gQuadMat p m nBar).transpose = gQuadMat p m nBar := by
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;>
    simp [gQuadMat]

/-- Explicit symmetric matrix-vector decomposition `\eqref{eq:g(x)MatForm}`:
$g(\mathbf{x}) = \mathbf{x}^{\mathrm{t}} \mathbf{Q} \mathbf{x} + \mathbf{z}^{\mathrm{t}} \mathbf{x}
+ c$, with $\mathbf{Q}^{\mathrm{t}} = \mathbf{Q}$. -/
theorem gExpr_eq_quadMatForm {p b m n nBar tau : ℤ} (hp : p ≠ 0)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (x : Fin 4 → ℤ) :
    (gQuadMat p m nBar).transpose = gQuadMat p m nBar ∧
      (gExpr p b m n nBar tau x : ℚ) =
        dotProduct (fun i ↦ (x i : ℚ)) ((gQuadMat p m nBar).mulVec fun i ↦ (x i : ℚ)) +
          dotProduct (gLinVec p b m n nBar tau) (fun i ↦ (x i : ℚ)) +
          gConstTerm p b n nBar tau := by
  have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  refine ⟨gQuadMat_transpose p m nBar, ?_⟩
  rw [gExpr_cast_rat hnBar x]
  simp only [gQuadMat, gLinVec, gConstTerm, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three, vSub_def]
  push_cast
  field_simp [hpQ]
  ring

/-- Bilinear reduction of $g(\mathbf{A}\mathbf{x} + \mathbf{b}) = g(\mathbf{x})$ to the quadratic
automorphism $\mathbf{A}^{\mathrm{t}} \mathbf{Q} \mathbf{A} = \mathbf{Q}$, the shift relation
$(\mathbf{A} + \mathbf{I})\mathbf{b} = \mathbf{0}$, and the 4-component linear shift identity
$\mathbf{A}^{\mathrm{t}}(2\mathbf{Q}\mathbf{b} + \mathbf{z}) = \mathbf{z}$. -/
lemma gExpr_eq_of_quadMat_invariance {p b m n nBar tau : ℤ} (hp : p ≠ 0)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (A : Matrix (Fin 4) (Fin 4) ℤ) (bVec : Fin 4 → ℤ)
    (hb : (A + 1).mulVec bVec = 0)
    (hQ : (A.map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar *
      A.map (Int.cast : ℤ → ℚ) = gQuadMat p m nBar)
    (hLin : (A.map (Int.cast : ℤ → ℚ)).transpose.mulVec
      (2 • (gQuadMat p m nBar).mulVec (fun i ↦ (bVec i : ℚ)) + gLinVec p b m n nBar tau) =
      gLinVec p b m n nBar tau)
    (x : Fin 4 → ℤ) :
    gExpr p b m n nBar tau (A.mulVec x + bVec) = gExpr p b m n nBar tau x := by
  apply Int.cast_injective (α := ℚ)
  rw [(gExpr_eq_quadMatForm hp hnBar (A.mulVec x + bVec)).2,
    (gExpr_eq_quadMatForm hp hnBar x).2]
  set AQ := A.map (Int.cast : ℤ → ℚ)
  set bQ : Fin 4 → ℚ := fun i ↦ (bVec i : ℚ)
  set xQ : Fin 4 → ℚ := fun i ↦ (x i : ℚ)
  set Q := gQuadMat p m nBar
  set z := gLinVec p b m n nBar tau
  have hbQ_zero : (AQ + 1).mulVec bQ = 0 := by
    rw [← vec_cast_add_one_mulVec, hb]
    ext i
    simp
  have hConst : dotProduct bQ (Q.mulVec bQ) + dotProduct z bQ = 0 := by
    have hdot_rel :
        dotProduct ((AQ + 1).mulVec bQ) (2 • Q.mulVec bQ + z) -
          dotProduct bQ (AQ.transpose.mulVec (2 • Q.mulVec bQ + z)) =
        2 * dotProduct bQ (Q.mulVec bQ) + dotProduct z bQ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.add_apply, two_smul,
        Fin.sum_univ_four]
      ring
    rw [hLin, hbQ_zero] at hdot_rel
    simp only [zero_dotProduct, zero_sub] at hdot_rel
    rw [dotProduct_comm bQ z] at hdot_rel
    linarith
  have hx' : (fun i ↦ ((A.mulVec x + bVec) i : ℚ)) = AQ.mulVec xQ + bQ := by
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      simp [AQ, bQ, xQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hsym : Q.transpose = Q := gQuadMat_transpose p m nBar
  have hsym_entry : ∀ i j : Fin 4, Q j i = Q i j := fun i j ↦
    congrFun (congrFun hsym i) j
  rw [hx']
  have hbilin :
      dotProduct (AQ.mulVec xQ + bQ) (Q.mulVec (AQ.mulVec xQ + bQ)) +
          dotProduct z (AQ.mulVec xQ + bQ) =
        dotProduct xQ ((AQ.transpose * Q * AQ).mulVec xQ) +
          dotProduct xQ (AQ.transpose.mulVec (2 • Q.mulVec bQ + z)) +
          (dotProduct bQ (Q.mulVec bQ) + dotProduct z bQ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.add_apply, two_smul, Fin.sum_univ_four,
      hsym_entry 1 0, hsym_entry 2 0, hsym_entry 2 1,
      hsym_entry 3 0, hsym_entry 3 1, hsym_entry 3 2]
    ring
  rw [hbilin, hQ, hLin, hConst, add_zero, dotProduct_comm xQ z]

end QuadraticMatrixForm

section ParityHelpers

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

lemma zmod2_sq (z : ZMod 2) : z ^ 2 = z := by
  revert z
  decide

lemma zmod2_two : (2 : ZMod 2) = 0 := by decide
lemma zmod2_three : (3 : ZMod 2) = 1 := by decide

lemma zmod2_add_eq_one_of_sq_add_sq_odd {p m n : ℤ} (hp : p = m ^ 2 + n ^ 2) (hodd : Odd p) :
    (p : ZMod 2) = 1 ∧ (m : ZMod 2) + (n : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := hodd
  have hp1 : (p : ZMod 2) = 1 := by
    rw [hk]
    push_cast
    rw [zmod2_two, zero_mul, zero_add]
  refine ⟨hp1, ?_⟩
  have hsq : (m : ZMod 2) ^ 2 + (n : ZMod 2) ^ 2 = 1 := by
    rw [← hp1, hp]
    push_cast
    rfl
  rwa [zmod2_sq, zmod2_sq] at hsq

lemma modEq_two_succ_of_zmod2_sub {u v : ℤ} (h : (u : ZMod 2) - (v : ZMod 2) = 1) :
    u ≡ v + 1 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  have h0 : ((v + 1 - u : ℤ) : ZMod 2) = 0 := by
    push_cast
    linear_combination -h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v + 1 - u) 2).mp h0

end ParityHelpers

section Case1AndCase2

/-- Exact divisibility of all fractional numerators in **Case 1** ($p \equiv 1 \pmod{12}$,
$3 \mid m$, $\tau = w$). -/
theorem case1_integrality {p m n nBar w : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (3 * p ∣ -4 * m ^ 2 * (n * nBar - 1)) ∧
      (3 * p ∣ 2 * m ^ 2 * (n * nBar - 1)) ∧
      (3 ∣ -(2 * m * n)) ∧
      (3 ∣ 4 * m * nBar) ∧
      (3 * p ∣ 4 * m * n * (n * nBar - 1)) ∧
      (3 * p ∣ 2 * m * n * (n * nBar - 1)) ∧
      (3 ∣ 2 * m * nBar) ∧
      (3 ∣ 2 * m ^ 2) ∧
      (3 * p ∣ 4 * m ^ 2 * (n * nBar - 1)) ∧
      (3 * p ∣ -2 * m ^ 2 * (n * nBar - 1)) ∧
      (3 ∣ 2 * m * n) ∧
      (p ^ 2 ∣ 4 * m * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) ∧
      (p ^ 2 ∣ -2 * m * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) ∧
      (p ∣ 2 * m ^ 2 * (n * nBar - 1)) ∧
      (3 * p ∣ m * (-2 * n * w * nBar + m + n)) ∧
      (3 * p ∣ m * (2 * m * w * nBar - m + n)) ∧
      (p ^ 2 ∣ m * (n * nBar - 1) * (2 * m * w * nBar - m + n)) := by
  obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
  obtain ⟨kw, hkw⟩ := Int.modEq_iff_dvd.mp hw
  have hnn : p ∣ n * nBar - 1 := ⟨-kn, by linarith⟩
  have h_w1 : p ∣ -2 * n * w * nBar + m + n :=
    ⟨2 * w * kn + kw, by linear_combination 2 * w * hkn + hkw⟩
  have h_w2 : p ∣ 2 * m * w * nBar - m + n := by
    refine dvd_of_dvd_mul_of_modEq_one hnBar ?_
    exact ⟨-2 * m * w * kn - m * kw + 1, by
      linear_combination -2 * m * w * hkn - m * hkw - hp_sum⟩
  have hp_tail : p ∣ p * nBar - n * (n * nBar - 1) :=
    dvd_sub (dvd_mul_right p nBar) (hnn.mul_left n)
  obtain ⟨qm, rfl⟩ := hm3
  have h3m : ∀ c : ℤ, 3 ∣ 3 * qm * c := fun c ↦ ⟨qm * c, by ring⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dvd_three_mul_of_mod_twelve_one hp12 ⟨-12 * qm ^ 2 * (n * nBar - 1), by ring⟩
      (hnn.mul_left _)
  · exact dvd_three_mul_of_mod_twelve_one hp12 ⟨6 * qm ^ 2 * (n * nBar - 1), by ring⟩
      (hnn.mul_left _)
  · exact ⟨-2 * qm * n, by ring⟩
  · exact ⟨4 * qm * nBar, by ring⟩
  · exact dvd_three_mul_of_mod_twelve_one hp12 ⟨4 * qm * n * (n * nBar - 1), by ring⟩
      (hnn.mul_left _)
  · exact dvd_three_mul_of_mod_twelve_one hp12 ⟨2 * qm * n * (n * nBar - 1), by ring⟩
      (hnn.mul_left _)
  · exact ⟨2 * qm * nBar, by ring⟩
  · exact ⟨6 * qm ^ 2, by ring⟩
  · exact dvd_three_mul_of_mod_twelve_one hp12 ⟨12 * qm ^ 2 * (n * nBar - 1), by ring⟩
      (hnn.mul_left _)
  · exact dvd_three_mul_of_mod_twelve_one hp12 ⟨-6 * qm ^ 2 * (n * nBar - 1), by ring⟩
      (hnn.mul_left _)
  · exact ⟨2 * qm * n, by ring⟩
  · rw [sq]
    exact mul_dvd_mul (hnn.mul_left _) hp_tail
  · rw [sq]
    exact mul_dvd_mul (hnn.mul_left _) hp_tail
  · exact hnn.mul_left _
  · exact dvd_three_mul_of_mod_twelve_one hp12 (h3m _) (h_w1.mul_left _)
  · exact dvd_three_mul_of_mod_twelve_one hp12 (h3m _) (h_w2.mul_left _)
  · rw [sq]
    exact mul_dvd_mul (hnn.mul_left _) h_w2

/-- Rational $4 \times 4$ matrix representation of `A_case1` (shared with **Case 2**). -/
noncomputable def A1_rat (p m n nBar : ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of
    ![ ![(-4 * (m : ℚ) ^ 2 * (n * nBar - 1)) / (3 * p) - 1, 0,
          (2 * (m : ℚ) ^ 2 * (n * nBar - 1)) / (3 * p), (-(2 * (m : ℚ) * n)) / 3],
       ![(4 * (m : ℚ) * nBar) / 3 - (4 * m * n * (n * nBar - 1)) / (3 * p), 1,
          (2 * (m : ℚ) * n * (n * nBar - 1)) / (3 * p) - (2 * m * nBar) / 3,
          (2 * (m : ℚ) ^ 2) / 3],
       ![(4 * (m : ℚ) ^ 2 * (n * nBar - 1)) / (3 * p), 0,
          (-2 * (m : ℚ) ^ 2 * (n * nBar - 1)) / (3 * p) - 1, (2 * (m : ℚ) * n) / 3],
       ![(4 * (m : ℚ) * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) / p ^ 2, 0,
          (-2 * (m : ℚ) * (n * nBar - 1) * (p * nBar - n * (n * nBar - 1))) / p ^ 2,
          (2 * (m : ℚ) ^ 2 * (n * nBar - 1)) / p + 1] ]

lemma A_case1_map_rat {p m n nBar w : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (A_case1 p m n nBar).map (Int.cast : ℤ → ℚ) = A1_rat p m n nBar := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, _, _, _⟩ :=
    case1_integrality hp12 hp_sum hm3 hnBar hw
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;>
    simp only [A_case1_def, A1_rat, Matrix.map_apply, Matrix.of_apply,
      vec4_zero, vec4_one, vec4_two, vec4_three,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_pow,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat,
      Int.cast_div_charZero hd1, Int.cast_div_charZero hd2, Int.cast_div_charZero hd3,
      Int.cast_div_charZero hd4, Int.cast_div_charZero hd5, Int.cast_div_charZero hd6,
      Int.cast_div_charZero hd7, Int.cast_div_charZero hd8, Int.cast_div_charZero hd9,
      Int.cast_div_charZero hd10, Int.cast_div_charZero hd11, Int.cast_div_charZero hd12,
      Int.cast_div_charZero hd13, Int.cast_div_charZero hd14]

lemma b_case1_map_rat {p m n nBar w : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (fun i ↦ (b_case1 p m n nBar w i : ℚ)) =
      ![ ((m : ℚ) * (-2 * n * w * nBar + m + n)) / (3 * p),
         ((m : ℚ) * (2 * m * w * nBar - m + n)) / (3 * p),
         1 - ((m : ℚ) * (-2 * n * w * nBar + m + n)) / (3 * p),
         ((m : ℚ) * (n * nBar - 1) * (2 * m * w * nBar - m + n)) / p ^ 2 ] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hdb0, hdb1, hdb3⟩ :=
    case1_integrality hp12 hp_sum hm3 hnBar hw
  ext i
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl
  · dsimp only [b_case1_def, vec4_zero]
    rw [Int.cast_div_charZero hdb0]
    push_cast
    rfl
  · dsimp only [b_case1_def, vec4_one]
    rw [Int.cast_div_charZero hdb1]
    push_cast
    rfl
  · dsimp only [b_case1_def, vec4_two]
    push_cast
    rw [Int.cast_div_charZero hdb0]
    push_cast
    rfl
  · dsimp only [b_case1_def, vec4_three]
    rw [Int.cast_div_charZero hdb3]
    push_cast
    rfl

lemma A1_rat_sq_eq_one {p m n nBar : ℤ} (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2) :
    (A1_rat p m n nBar) ^ 2 - 1 = 0 := by
  have hp_pos : 0 < p := by nlinarith [sq_nonneg m]
  have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_pos.ne'
  have hp_sumQ : (p : ℚ) = m ^ 2 + n ^ 2 := by exact_mod_cast hp_sum
  have hp_sumQ_ne : (m : ℚ) ^ 2 + (n : ℚ) ^ 2 ≠ 0 := by
    rw [← hp_sumQ]
    exact hpQ
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl
  all_goals
    simp only [A1_rat, sq, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.zero_apply, Fin.sum_univ_four,
      Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    rw [hp_sumQ]
    field_simp [hp_sumQ_ne]
    ring

lemma A1_rat_quadMat {p m n nBar : ℤ} (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2) :
    (A1_rat p m n nBar).transpose * gQuadMat p m nBar * A1_rat p m n nBar =
      gQuadMat p m nBar := by
  have hp_pos : 0 < p := by nlinarith [sq_nonneg m]
  have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_pos.ne'
  have hp_sumQ : (p : ℚ) = m ^ 2 + n ^ 2 := by exact_mod_cast hp_sum
  have hp_sumQ_ne : (m : ℚ) ^ 2 + (n : ℚ) ^ 2 ≠ 0 := by
    rw [← hp_sumQ]
    exact hpQ
  ext i j
  rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or j with rfl | rfl | rfl | rfl
  all_goals
    simp only [A1_rat, gQuadMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    rw [hp_sumQ]
    field_simp [hp_sumQ_ne]
    ring

/-- **Case 1 Involution Theorem** (`\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}` and
`\eqref{eq:g(x)MatForm}`): for $p \equiv 1 \pmod{12}$ with $p = m^2 + n^2$ and $3 \mid m$,
`A_case1` and `b_case1` satisfy all four involution axioms and preserve `gQuadMat`. -/
theorem case1_involution_props {p b m n nBar w : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) :
    let A := A_case1 p m n nBar
    let bVec := b_case1 p m n nBar w
    A ^ 2 - 1 = 0 ∧
      (A + 1).mulVec bVec = 0 ∧
      (A.map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar * A.map (Int.cast : ℤ → ℚ) =
        gQuadMat p m nBar ∧
      (∀ x : Fin 4 → ℤ, gExpr p b m n nBar w (A.mulVec x + bVec) = gExpr p b m n nBar w x) ∧
      (∀ x : Fin 4 → ℤ,
        fExpr p m nBar w (A.mulVec x + bVec) ≡ fExpr p m nBar w x + 1 [ZMOD 2]) := by
  have hp_pos : 0 < p := by nlinarith [sq_nonneg m]
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_ne
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn_pos.ne'
  have hAQ := A_case1_map_rat hp12 hp_sum hm3 hnBar hw
  have hbQ := b_case1_map_rat hp12 hp_sum hm3 hnBar hw
  have hQuad1 :
      ((A_case1 p m n nBar).map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar *
        (A_case1 p m n nBar).map (Int.cast : ℤ → ℚ) = gQuadMat p m nBar := by
    rw [hAQ]
    exact A1_rat_quadMat hn_pos hp_sum
  obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
  obtain ⟨kw, hkw⟩ := Int.modEq_iff_dvd.mp hw
  have hnBarQ : (nBar : ℚ) = (1 - p * kn) / n := by
    have h1 : (n : ℚ) * nBar = 1 - p * kn := by
      have hint : n * nBar = 1 - p * kn := by linarith
      exact_mod_cast hint
    field_simp [hnQ]
    linarith
  have hwQ : (w : ℚ) = (m + n - p * kw) / 2 := by
    have h1 : 2 * (w : ℚ) = m + n - p * kw := by
      have hint : 2 * w = m + n - p * kw := by linarith
      exact_mod_cast hint
    linarith
  have hp_sumQ : (p : ℚ) = m ^ 2 + n ^ 2 := by exact_mod_cast hp_sum
  have hp_sumQ_ne : (m : ℚ) ^ 2 + (n : ℚ) ^ 2 ≠ 0 := by
    rw [← hp_sumQ]
    exact hpQ
  have hb1 : (A_case1 p m n nBar + 1).mulVec (b_case1 p m n nBar w) = 0 := by
    apply vec_cast_rat_injective
    dsimp only
    rw [vec_cast_add_one_mulVec, hAQ, hbQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [A1_rat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply,
        Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three, Pi.zero_apply, Int.cast_zero]
      rw [hnBarQ, hwQ, hp_sumQ]
      field_simp [hnQ, hp_sumQ_ne]
      ring
  refine ⟨?_, hb1, hQuad1, ?_, ?_⟩
  · apply matrix_cast_rat_injective
    dsimp only
    rw [matrix_cast_sq_sub_one, hAQ, A1_rat_sq_eq_one hn_pos hp_sum]
    rfl
  · refine gExpr_eq_of_quadMat_invariance hp_ne hnBar _ _ hb1 hQuad1 ?_
    rw [hAQ, hbQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [A1_rat, gQuadMat, gLinVec, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
        Fin.sum_univ_four, Pi.add_apply, two_smul, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three]
      rw [hnBarQ, hwQ, hp_sumQ]
      field_simp [hnQ, hp_sumQ_ne]
      ring
  · intro x
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14,
      hdb0, hdb1, hdb3⟩ := case1_integrality hp12 hp_sum hm3 hnBar hw
    have hodd : Odd p := odd_of_mod_four_one (hp12.of_dvd (by decide : (4 : ℤ) ∣ 12))
    obtain ⟨hp2, hmn2⟩ := zmod2_add_eq_one_of_sq_add_sq_odd hp_sum hodd
    have h3p_2 : ((3 * p : ℤ) : ZMod 2) = 1 := by
      push_cast
      rw [zmod2_three, hp2, mul_one]
    have hp2_sq : ((p ^ 2 : ℤ) : ZMod 2) = 1 := by
      push_cast
      rw [hp2, one_pow]
    apply modEq_two_succ_of_zmod2_sub
    simp only [fExpr_def, F2_def, F1_def, subVec_zero, subVec_one, subVec_two, subVec_three,
      vSub_def, A_case1_def, b_case1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three, Pi.add_apply]
    push_cast
    rw [zmod2_cast_ediv_of_dvd_of_odd hd1 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd2 h3p_2,
      zmod2_cast_ediv_of_dvd_of_odd hd3 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd4 zmod2_three,
      zmod2_cast_ediv_of_dvd_of_odd hd5 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd6 h3p_2,
      zmod2_cast_ediv_of_dvd_of_odd hd7 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd8 zmod2_three,
      zmod2_cast_ediv_of_dvd_of_odd hd9 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd10 h3p_2,
      zmod2_cast_ediv_of_dvd_of_odd hd11 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd12 hp2_sq,
      zmod2_cast_ediv_of_dvd_of_odd hd13 hp2_sq, zmod2_cast_ediv_of_dvd_of_odd hd14 hp2,
      zmod2_cast_ediv_of_dvd_of_odd hdb0 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hdb1 h3p_2,
      zmod2_cast_ediv_of_dvd_of_odd hdb3 hp2_sq]
    push_cast
    rw [hp2]
    generalize (m : ZMod 2) = m2 at hmn2 ⊢
    generalize (n : ZMod 2) = n2 at hmn2 ⊢
    generalize (nBar : ZMod 2) = nb2
    generalize (w : ZMod 2) = w2
    generalize (x 0 : ZMod 2) = y0
    generalize (x 1 : ZMod 2) = y1
    generalize (x 2 : ZMod 2) = y2
    generalize (x 3 : ZMod 2) = y3
    have hn2 : n2 = 1 - m2 := by linear_combination hmn2
    subst hn2
    ring_nf
    revert m2 nb2 w2 y0 y1 y2 y3
    decide

/-- **Remark 1** (`quintupleprodvanish642026matrixproof.tex:526–528`): the matrix $\mathbf{A}$ in
**Case 2** is the negative of the matrix $\mathbf{A}$ in **Case 1**. -/
theorem A_case2_eq_neg_A_case1 (p m n nBar : ℤ) :
    A_case2 p m n nBar = -A_case1 p m n nBar :=
  A_case2_def p m n nBar

/-- Exact divisibility of all fractional numerators of $\mathbf{b}$ in **Case 2** ($p \equiv 1
\pmod{12}$, $3 \mid m$, $\tau = w - 3b$). -/
theorem case2_integrality {p b m n nBar w : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (3 * p ∣ -(m * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n))) ∧
      (3 * p ∣ -(2 * m ^ 2 * nBar * (w - 3 * b) - 6 * b * n - m ^ 2 + m * n)) ∧
      (3 * p ∣ m * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n)) ∧
      (p ^ 2 ∣ -((m ^ 2 * nBar + n) * (2 * n * nBar * (w - 3 * b) + 6 * b - m - n))) := by
  obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
  obtain ⟨kw, hkw⟩ := Int.modEq_iff_dvd.mp hw
  have hfA : p ∣ -2 * n * nBar * (w - 3 * b) - 6 * b + m + n :=
    ⟨(2 * w - 6 * b) * kn + kw, by linear_combination (2 * w - 6 * b) * hkn + hkw⟩
  have hfB : p ∣ 2 * m ^ 2 * nBar * (w - 3 * b) - 6 * b * n - m ^ 2 + m * n := by
    refine dvd_of_dvd_mul_of_modEq_one hnBar ?_
    exact ⟨-m ^ 2 * (2 * w - 6 * b) * kn - m ^ 2 * kw + (m - 6 * b), by
      linear_combination -m ^ 2 * (2 * w - 6 * b) * hkn - m ^ 2 * hkw - (m - 6 * b) * hp_sum⟩
  have hfC : p ∣ m ^ 2 * nBar + n := by
    refine dvd_of_dvd_mul_of_modEq_one hnBar ?_
    exact ⟨-m ^ 2 * kn + 1, by linear_combination -m ^ 2 * hkn - hp_sum⟩
  obtain ⟨qm, rfl⟩ := hm3
  have h3_0 : 3 ∣ 3 * qm * (-2 * n * nBar * (w - 3 * b) - 6 * b + 3 * qm + n) :=
    ⟨qm * (-2 * n * nBar * (w - 3 * b) - 6 * b + 3 * qm + n), by ring⟩
  have h3_1 : 3 ∣ -(2 * (3 * qm) ^ 2 * nBar * (w - 3 * b) - 6 * b * n - (3 * qm) ^ 2 +
      3 * qm * n) :=
    ⟨-(6 * qm ^ 2 * nBar * (w - 3 * b) - 2 * b * n - 3 * qm ^ 2 + qm * n), by ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (dvd_three_mul_of_mod_twelve_one hp12 h3_0 (hfA.mul_left _)).neg_right
  · exact dvd_three_mul_of_mod_twelve_one hp12 h3_1 hfB.neg_right
  · exact dvd_three_mul_of_mod_twelve_one hp12 h3_0 (hfA.mul_left _)
  · rw [sq]
    refine (mul_dvd_mul hfC ?_).neg_right
    convert hfA.neg_right using 1
    ring

private lemma case2_fExpr_mod2 {p b m n nBar w : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) (x : Fin 4 → ℤ) :
    let A := A_case2 p m n nBar
    let bVec := b_case2 p b m n nBar w
    fExpr p m nBar (w - 3 * b) (A.mulVec x + bVec) ≡
      fExpr p m nBar (w - 3 * b) x + 1 [ZMOD 2] := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, _, _, _⟩ :=
    case1_integrality hp12 hp_sum hm3 hnBar hw
  obtain ⟨hdb0, hdb1, hdb2, hdb3⟩ := case2_integrality (b := b) hp12 hp_sum hm3 hnBar hw
  have hodd : Odd p := odd_of_mod_four_one (hp12.of_dvd (by decide : (4 : ℤ) ∣ 12))
  obtain ⟨hp2, hmn2⟩ := zmod2_add_eq_one_of_sq_add_sq_odd hp_sum hodd
  have h3p_2 : ((3 * p : ℤ) : ZMod 2) = 1 := by
    push_cast
    rw [zmod2_three, hp2, mul_one]
  have hp2_sq : ((p ^ 2 : ℤ) : ZMod 2) = 1 := by
    push_cast
    rw [hp2, one_pow]
  apply modEq_two_succ_of_zmod2_sub
  simp only [fExpr_def, F2_def, F1_def, subVec_zero, subVec_one, subVec_two, subVec_three,
    vSub_def, A_case2_def, A_case1_def, b_case2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.neg_apply, Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three, Pi.add_apply]
  push_cast
  rw [zmod2_cast_ediv_of_dvd_of_odd hd1 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd2 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd3 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd4 zmod2_three,
    zmod2_cast_ediv_of_dvd_of_odd hd5 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd6 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd7 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd8 zmod2_three,
    zmod2_cast_ediv_of_dvd_of_odd hd9 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hd10 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hd11 zmod2_three, zmod2_cast_ediv_of_dvd_of_odd hd12 hp2_sq,
    zmod2_cast_ediv_of_dvd_of_odd hd13 hp2_sq, zmod2_cast_ediv_of_dvd_of_odd hd14 hp2,
    zmod2_cast_ediv_of_dvd_of_odd hdb0 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hdb1 h3p_2,
    zmod2_cast_ediv_of_dvd_of_odd hdb2 h3p_2, zmod2_cast_ediv_of_dvd_of_odd hdb3 hp2_sq]
  push_cast
  rw [hp2]
  generalize (m : ZMod 2) = m2 at hmn2 ⊢
  generalize (n : ZMod 2) = n2 at hmn2 ⊢
  generalize (nBar : ZMod 2) = nb2
  generalize (w : ZMod 2) = w2
  generalize (b : ZMod 2) = b2
  generalize (x 0 : ZMod 2) = y0
  generalize (x 1 : ZMod 2) = y1
  generalize (x 2 : ZMod 2) = y2
  generalize (x 3 : ZMod 2) = y3
  have hn2 : n2 = 1 - m2 := by linear_combination hmn2
  subst hn2
  ring_nf
  rcases zmod2_cases m2 with rfl | rfl <;>
    rcases zmod2_cases b2 with rfl | rfl <;>
    revert nb2 w2 y0 y1 y2 y3 <;>
    decide

/-- **Case 2 Involution Theorem** (`\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}` and
`\eqref{eq:g(x)MatForm}`): for $p \equiv 1 \pmod{12}$ with $p = m^2 + n^2$, $3 \mid m$, and
$\tau = w - 3b$, `A_case2` and `b_case2` satisfy all four involution axioms and preserve
`gQuadMat`. -/
theorem case2_involution_props {p b m n nBar w : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m)
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) :
    let A := A_case2 p m n nBar
    let bVec := b_case2 p b m n nBar w
    A ^ 2 - 1 = 0 ∧
      (A + 1).mulVec bVec = 0 ∧
      (A.map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar * A.map (Int.cast : ℤ → ℚ) =
        gQuadMat p m nBar ∧
      (∀ x : Fin 4 → ℤ,
        gExpr p b m n nBar (w - 3 * b) (A.mulVec x + bVec) = gExpr p b m n nBar (w - 3 * b) x) ∧
      (∀ x : Fin 4 → ℤ,
        fExpr p m nBar (w - 3 * b) (A.mulVec x + bVec) ≡
          fExpr p m nBar (w - 3 * b) x + 1 [ZMOD 2]) := by
  have hp_pos : 0 < p := by nlinarith [sq_nonneg m]
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_ne
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn_pos.ne'
  have hc1 := case1_involution_props (b := b) hp12 hn_pos hp_sum hm3 hnBar hw
  have hAQ : (A_case2 p m n nBar).map (Int.cast : ℤ → ℚ) = -A1_rat p m n nBar := by
    rw [A_case2_def, ← A_case1_map_rat hp12 hp_sum hm3 hnBar hw]
    ext i j
    simp
  obtain ⟨hdb0, hdb1, hdb2, hdb3⟩ := case2_integrality (b := b) hp12 hp_sum hm3 hnBar hw
  have hbQ : (fun i ↦ (b_case2 p b m n nBar w i : ℚ)) =
      ![ (-((m : ℚ) * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n))) / (3 * p),
         (-(2 * (m : ℚ) ^ 2 * nBar * (w - 3 * b) - 6 * b * n - m ^ 2 + m * n)) / (3 * p),
         ((m : ℚ) * (-2 * n * nBar * (w - 3 * b) - 6 * b + m + n)) / (3 * p),
         (-(((m : ℚ) ^ 2 * nBar + n) * (2 * n * nBar * (w - 3 * b) + 6 * b - m - n))) /
           p ^ 2 ] := by
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · dsimp only [b_case2_def, vec4_zero]
      rw [Int.cast_div_charZero hdb0]
      push_cast
      rfl
    · dsimp only [b_case2_def, vec4_one]
      rw [Int.cast_div_charZero hdb1]
      push_cast
      rfl
    · dsimp only [b_case2_def, vec4_two]
      rw [Int.cast_div_charZero hdb2]
      push_cast
      rfl
    · dsimp only [b_case2_def, vec4_three]
      rw [Int.cast_div_charZero hdb3]
      push_cast
      rfl
  obtain ⟨kn, hkn⟩ := Int.modEq_iff_dvd.mp hnBar
  obtain ⟨kw, hkw⟩ := Int.modEq_iff_dvd.mp hw
  have hnBarQ : (nBar : ℚ) = (1 - p * kn) / n := by
    have h1 : (n : ℚ) * nBar = 1 - p * kn := by
      have hint : n * nBar = 1 - p * kn := by linarith
      exact_mod_cast hint
    field_simp [hnQ]
    linarith
  have hwQ : (w : ℚ) = (m + n - p * kw) / 2 := by
    have h1 : 2 * (w : ℚ) = m + n - p * kw := by
      have hint : 2 * w = m + n - p * kw := by linarith
      exact_mod_cast hint
    linarith
  have hp_sumQ : (p : ℚ) = m ^ 2 + n ^ 2 := by exact_mod_cast hp_sum
  have hp_sumQ_ne : (m : ℚ) ^ 2 + (n : ℚ) ^ 2 ≠ 0 := by
    rw [← hp_sumQ]
    exact hpQ
  have hQuad2 : ((A_case2 p m n nBar).map (Int.cast : ℤ → ℚ)).transpose * gQuadMat p m nBar *
      (A_case2 p m n nBar).map (Int.cast : ℤ → ℚ) = gQuadMat p m nBar := by
    rw [hAQ, Matrix.transpose_neg, neg_mul, mul_neg, neg_mul, neg_neg]
    exact A1_rat_quadMat hn_pos hp_sum
  have hb2 : (A_case2 p m n nBar + 1).mulVec (b_case2 p b m n nBar w) = 0 := by
    apply vec_cast_rat_injective
    dsimp only
    rw [vec_cast_add_one_mulVec, hAQ, hbQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [A1_rat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply,
        Matrix.neg_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three, Pi.zero_apply, Int.cast_zero]
      rw [hnBarQ, hwQ, hp_sumQ]
      field_simp [hnQ, hp_sumQ_ne]
      ring
  refine ⟨?_, hb2, hQuad2, ?_, ?_⟩
  · rw [A_case2_def, neg_sq]
    exact hc1.1
  · refine gExpr_eq_of_quadMat_invariance hp_ne hnBar _ _ hb2 hQuad2 ?_
    rw [hAQ, hbQ]
    ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    all_goals
      simp only [A1_rat, gQuadMat, gLinVec, Matrix.mulVec, Matrix.transpose_apply,
        Matrix.neg_apply, dotProduct, Fin.sum_univ_four, Pi.add_apply, two_smul,
        Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      rw [hnBarQ, hwQ, hp_sumQ]
      field_simp [hnQ, hp_sumQ_ne]
      ring
  · exact case2_fExpr_mod2 hp12 hp_sum hm3 hnBar hw

end Case1AndCase2

section Table1Verification

/-- Numerical display in Section 2 (`quintupleprodvanish642026matrixproof.tex:341`): for $p = 13$,
$m = 3$, $n = 2$, $\bar{n} = 7$, and $\tau = 9$,
`vSub 13 3 7 9 x = 42 * x 0 + 2 * x 1 - 21 * x 2 + 13 * x 3 + 63`. -/
theorem vSub_p13_tau9 (x : Fin 4 → ℤ) :
    vSub 13 3 7 9 x = 42 * x 0 + 2 * x 1 - 21 * x 2 + 13 * x 3 + 63 := by
  rw [vSub_def]
  ring

/-- **Table 1 (`\ref{tab1}`), Row 1** ($p = 13$, $m = 3$, $n = 2$, $\bar{n} = 7$, $w = 9$). -/
theorem table1_p13 :
    A_case1 13 3 2 7 =
      Matrix.of ![![-13, 0, 6, -4], ![20, 1, -10, 6], ![12, 0, -7, 4], ![60, 0, -30, 19]] ∧
      b_case1 13 3 2 7 9 = ![-19, 29, 20, 87] := by
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;> decide
  · ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> decide

/-- **Table 1 (`\ref{tab1}`), Row 2** ($p = 37$, $m = 6$, $n = 1$, $\bar{n} = 1$, $w = 22$). -/
theorem table1_p37 :
    A_case1 37 6 1 1 =
      Matrix.of ![![-1, 0, 0, -4], ![8, 1, -4, 24], ![0, 0, -1, 4], ![0, 0, 0, 1]] ∧
      b_case1 37 6 1 1 22 = ![-2, 14, 3, 0] := by
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;> decide
  · ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> decide

/-- **Table 1 (`\ref{tab1}`), Row 3** ($p = 61$, $m = 6$, $n = 5$, $\bar{n} = 49$, $w = 36$). -/
theorem table1_p61 :
    A_case1 61 6 5 49 =
      Matrix.of
        ![![-193, 0, 96, -20], ![232, 1, -116, 24], ![192, 0, -97, 20], ![2784, 0, -1392, 289]] ∧
      b_case1 61 6 5 49 36 = ![-578, 694, 579, 8328] := by
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;> decide
  · ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> decide

/-- **Table 1 (`\ref{tab1}`), Row 4** ($p = 73$, $m = 3$, $n = 8$, $\bar{n} = 64$, $w = 42$). -/
theorem table1_p73 :
    A_case1 73 3 8 64 =
      Matrix.of
        ![![-85, 0, 42, -16], ![32, 1, -16, 6], ![84, 0, -43, 16], ![672, 0, -336, 127]] ∧
      b_case1 73 3 8 64 42 = ![-589, 221, 590, 4641] := by
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;> decide
  · ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> decide

/-- **Table 1 (`\ref{tab1}`), Row 5** ($p = 97$, $m = 9$, $n = 4$, $\bar{n} = 73$, $w = 55$). -/
theorem table1_p97 :
    A_case1 97 9 4 73 =
      Matrix.of
        ![![-325, 0, 162, -24], ![732, 1, -366, 54], ![324, 0, -163, 24], ![6588, 0, -3294, 487]] ∧
      b_case1 97 9 4 73 55 = ![-993, 2235, 994, 20115] := by
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;> decide
  · ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> decide

/-- **Table 1 (`\ref{tab1}`), Row 6** ($p = 109$, $m = 3$, $n = 10$, $\bar{n} = 11$, $w = 61$). -/
theorem table1_p109 :
    A_case1 109 3 10 11 =
      Matrix.of ![![-13, 0, 6, -20], ![4, 1, -2, 6], ![12, 0, -7, 20], ![12, 0, -6, 19]] ∧
      b_case1 109 3 10 11 61 = ![-123, 37, 124, 111] := by
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_or j with rfl | rfl | rfl | rfl <;> decide
  · ext i
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> decide

end Table1Verification

end Papers.arxiv_2606_06701
