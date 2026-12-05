module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a conjecture due
   to Kanade related to Nahm sums", arXiv:2603.00836, https://arxiv.org/abs/2603.00836. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00836.Defs
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-Two Exponent-Matrix Reduction (`arXiv:2603.00836v3`, Section 3)

This module formalizes Section 3 (`\label{sec:matrix}`, `main.tex`)
of Cetin Hakimoglu-Brown, *On a conjecture due to Kanade related to Nahm sums*, under standard Lean
axioms:

* Symmetrization of the rank-$2$ exponent matrix $B = \frac{1}{u}\begin{pmatrix} a & M \\ m & d
  \end{pmatrix}$ by $D = \mathrm{diag}(M, m)$ (`\eqref{eq:symmetrizergeneral}`).
* Lemma 5 (`\label{lem:wedge}`, Wedge cancellation) in
  $\bigwedge^2(F^\times \otimes_{\mathbb{Z}} \mathbb{Q})$ for arbitrary fields $F$ and for real
  solutions to the rational exponent system (`\eqref{eq:exponentsys}`, `\eqref{eq:wedgecancel}`).
* Lemma 6 (`\label{lem:exponentreduce}`, One-variable reduction) when $M = 1$
  (`\eqref{eq:z1eliminate}`, `\eqref{eq:scalarpoly}`), together with the converse characterization
  and unconditional non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2603_00836.rankTwoExponentMatrix_mul_symmetrizerDiag_eq`
* `Papers.arxiv_2603_00836.rankTwoExponentMatrix_mul_symmetrizerDiag_isSymm`
* `Papers.arxiv_2603_00836.unitTensorQ`, `Papers.arxiv_2603_00836.wedgeQ`
* `Papers.arxiv_2603_00836.wedge_cancellation_field`
* `Papers.arxiv_2603_00836.wedge_cancellation_real`
* `Papers.arxiv_2603_00836.wedge_cancellation_real_nonvacuous`
* `Papers.arxiv_2603_00836.one_variable_reduction`
* `Papers.arxiv_2603_00836.isRankTwoExponentSolution_of_one_variable_reduction`
* `Papers.arxiv_2603_00836.one_variable_reduction_nonvacuous`
-/

public section

namespace Papers.arxiv_2603_00836

open Matrix Real

/-! ### Symmetrization of the Rank-$2$ Exponent Matrix (`\eqref{eq:symmetrizergeneral}`) -/

/-- The product of the rank-$2$ exponent matrix $B$ and $D = \mathrm{diag}(M, m)$ equals
$u^{-1} \begin{pmatrix} aM & Mm \\ mM & dm \end{pmatrix}$ (`\eqref{eq:symmetrizergeneral}`). -/
theorem rankTwoExponentMatrix_mul_symmetrizerDiag_eq (u a M m d : ℝ) :
    rankTwoExponentMatrix u a M m d * symmetrizerDiag M m =
      u⁻¹ • Matrix.of ![![a * M, M * m], ![m * M, d * m]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, mul_assoc]

/-- The symmetrized exponent matrix $BD$ is symmetric (`\eqref{eq:symmetrizergeneral}`). -/
theorem rankTwoExponentMatrix_mul_symmetrizerDiag_isSymm (u a M m d : ℝ) :
    (rankTwoExponentMatrix u a M m d * symmetrizerDiag M m).IsSymm := by
  rw [rankTwoExponentMatrix_mul_symmetrizerDiag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-! ### Exterior Square $F^\times \otimes_{\mathbb{Z}} \mathbb{Q}$ and Lemma 5 -/

/-- Canonical embedding of a unit $x \in F^\times$ into $F^\times \otimes_{\mathbb{Z}} \mathbb{Q}$,
realized as `1 ⊗ₜ[ℤ] Additive.ofMul x : TensorProduct ℤ ℚ (Additive Fˣ)`. -/
noncomputable def unitTensorQ {F : Type*} [Field F] (x : Fˣ) :
    TensorProduct ℤ ℚ (Additive Fˣ) :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul x

/-- Definitional formula for `unitTensorQ`. -/
theorem unitTensorQ_def {F : Type*} [Field F] (x : Fˣ) :
    unitTensorQ x = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul x := by rfl

/-- The unit `1 : Fˣ` maps to `0` in `TensorProduct ℤ ℚ (Additive Fˣ)`. -/
@[simp]
theorem unitTensorQ_one {F : Type*} [Field F] : unitTensorQ (1 : Fˣ) = 0 := by
  simp [unitTensorQ_def]

/-- `unitTensorQ` turns multiplication in `Fˣ` into addition. -/
@[simp]
theorem unitTensorQ_mul {F : Type*} [Field F] (x y : Fˣ) :
    unitTensorQ (x * y) = unitTensorQ x + unitTensorQ y := by
  simp [unitTensorQ_def, TensorProduct.tmul_add]

/-- `unitTensorQ` turns inversion in `Fˣ` into negation. -/
@[simp]
theorem unitTensorQ_inv {F : Type*} [Field F] (x : Fˣ) :
    unitTensorQ x⁻¹ = -unitTensorQ x := by
  simp [unitTensorQ_def, TensorProduct.tmul_neg]

/-- `unitTensorQ` turns integer powers in `Fˣ` into `ℚ`-scalar multiplication. -/
@[simp]
theorem unitTensorQ_zpow {F : Type*} [Field F] (x : Fˣ) (n : ℤ) :
    unitTensorQ (x ^ n) = (n : ℚ) • unitTensorQ x := by
  rw [unitTensorQ_def, unitTensorQ_def, ofMul_zpow, TensorProduct.tmul_smul,
    ← Int.cast_smul_eq_zsmul ℚ n]

/-- The wedge product $x \wedge y$ in $\bigwedge^2_{\mathbb{Q}} (F^\times \otimes_{\mathbb{Z}}
\mathbb{Q})$ for units $x, y \in F^\times$. -/
noncomputable def wedgeQ {F : Type*} [Field F] (x y : Fˣ) :
    ⋀[ℚ]^2 (TensorProduct ℤ ℚ (Additive Fˣ)) :=
  exteriorPower.ιMulti ℚ 2 ![unitTensorQ x, unitTensorQ y]

/-- Definitional formula for `wedgeQ`. -/
theorem wedgeQ_def {F : Type*} [Field F] (x y : Fˣ) :
    wedgeQ x y = exteriorPower.ιMulti ℚ 2 ![unitTensorQ x, unitTensorQ y] := by rfl

/-- Alternating property $x \wedge x = 0$ in $\bigwedge^2(F^\times \otimes_{\mathbb{Z}}
\mathbb{Q})$. -/
@[simp]
theorem wedgeQ_self {F : Type*} [Field F] (x : Fˣ) : wedgeQ x x = 0 := by
  rw [wedgeQ_def]
  exact (exteriorPower.ιMulti ℚ 2).map_eq_zero_of_eq ![unitTensorQ x, unitTensorQ x]
    (i := 0) (j := 1) rfl (by decide)

/-- Antisymmetry $x \wedge y = -(y \wedge x)$ in $\bigwedge^2(F^\times \otimes_{\mathbb{Z}}
\mathbb{Q})$. -/
theorem wedgeQ_swap {F : Type*} [Field F] (x y : Fˣ) : wedgeQ x y = -wedgeQ y x := by
  rw [wedgeQ_def, wedgeQ_def]
  have hcomp : ![unitTensorQ x, unitTensorQ y] =
      ![unitTensorQ y, unitTensorQ x] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp]
  exact (exteriorPower.ιMulti ℚ 2).map_swap ![unitTensorQ y, unitTensorQ x] (by decide)

/-- Right multiplicativity of `wedgeQ`. -/
@[simp]
theorem wedgeQ_mul_right {F : Type*} [Field F] (x y z : Fˣ) :
    wedgeQ x (y * z) = wedgeQ x y + wedgeQ x z := by
  rw [wedgeQ_def, wedgeQ_def, wedgeQ_def, unitTensorQ_mul]
  have h1 : ![unitTensorQ x, unitTensorQ y + unitTensorQ z] =
      Function.update ![unitTensorQ x, unitTensorQ y] 1 (unitTensorQ y + unitTensorQ z) := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![unitTensorQ x, unitTensorQ y] 1 (unitTensorQ y) =
      ![unitTensorQ x, unitTensorQ y] := by
    ext i; fin_cases i <;> rfl
  have h3 : Function.update ![unitTensorQ x, unitTensorQ y] 1 (unitTensorQ z) =
      ![unitTensorQ x, unitTensorQ z] := by
    ext i; fin_cases i <;> rfl
  rw [h1, (exteriorPower.ιMulti ℚ 2).map_update_add, h2, h3]

/-- Left multiplicativity of `wedgeQ`. -/
@[simp]
theorem wedgeQ_mul_left {F : Type*} [Field F] (x y z : Fˣ) :
    wedgeQ (x * y) z = wedgeQ x z + wedgeQ y z := by
  rw [wedgeQ_swap (x * y) z, wedgeQ_mul_right, wedgeQ_swap z x, wedgeQ_swap z y]
  abel

/-- Right `ℤ`-power homogeneity of `wedgeQ`. -/
@[simp]
theorem wedgeQ_zpow_right {F : Type*} [Field F] (x y : Fˣ) (n : ℤ) :
    wedgeQ x (y ^ n) = (n : ℚ) • wedgeQ x y := by
  rw [wedgeQ_def, wedgeQ_def, unitTensorQ_zpow]
  have h1 : ![unitTensorQ x, (n : ℚ) • unitTensorQ y] =
      Function.update ![unitTensorQ x, unitTensorQ y] 1 ((n : ℚ) • unitTensorQ y) := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![unitTensorQ x, unitTensorQ y] 1 (unitTensorQ y) =
      ![unitTensorQ x, unitTensorQ y] := by
    ext i; fin_cases i <;> rfl
  rw [h1, (exteriorPower.ιMulti ℚ 2).map_update_smul, h2]

/-- Left `ℤ`-power homogeneity of `wedgeQ`. -/
@[simp]
theorem wedgeQ_zpow_left {F : Type*} [Field F] (x y : Fˣ) (n : ℤ) :
    wedgeQ (x ^ n) y = (n : ℚ) • wedgeQ x y := by
  rw [wedgeQ_swap (x ^ n) y, wedgeQ_zpow_right, wedgeQ_swap y x, smul_neg, neg_neg]

/-- **Lemma 5 (Wedge cancellation, general field version)**:
for any field $F$, units $z_0, z_1 \in F^\times$ with $1 - z_0, 1 - z_1 \ne 0$, and integers
$u \ne 0, a, M, m, d$ satisfying $(1 - z_0)^u = z_0^a z_1^M$ and $(1 - z_1)^u = z_0^m z_1^d$,
writing $w_0 = 1 - z_0$ and $w_1 = 1 - z_1$ gives $z_0 \wedge w_0 = \frac{M}{u} z_0 \wedge z_1$,
$z_1 \wedge w_1 = -\frac{m}{u} z_0 \wedge z_1$, and
$m\, z_0 \wedge w_0 + M\, z_1 \wedge w_1 = 0$ (`\eqref{eq:wedgecancel}`). -/
theorem wedge_cancellation_field {F : Type*} [Field F] {z₀ z₁ : Fˣ}
    (hz₀ : 1 - (z₀ : F) ≠ 0) (hz₁ : 1 - (z₁ : F) ≠ 0)
    {u a M m d : ℤ} (hu : u ≠ 0)
    (h0 : (1 - (z₀ : F)) ^ u = (z₀ : F) ^ a * (z₁ : F) ^ M)
    (h1 : (1 - (z₁ : F)) ^ u = (z₀ : F) ^ m * (z₁ : F) ^ d) :
    wedgeQ z₀ (Units.mk0 (1 - (z₀ : F)) hz₀) = ((M : ℚ) / u) • wedgeQ z₀ z₁ ∧
    wedgeQ z₁ (Units.mk0 (1 - (z₁ : F)) hz₁) = -((m : ℚ) / u) • wedgeQ z₀ z₁ ∧
    (m : ℚ) • wedgeQ z₀ (Units.mk0 (1 - (z₀ : F)) hz₀) +
      (M : ℚ) • wedgeQ z₁ (Units.mk0 (1 - (z₁ : F)) hz₁) = 0 := by
  set w₀ : Fˣ := Units.mk0 (1 - (z₀ : F)) hz₀
  set w₁ : Fˣ := Units.mk0 (1 - (z₁ : F)) hz₁
  have hw₀ : w₀ ^ u = z₀ ^ a * z₁ ^ M := by
    apply Units.ext
    simpa [w₀, Units.val_zpow_eq_zpow_val] using h0
  have hw₁ : w₁ ^ u = z₀ ^ m * z₁ ^ d := by
    apply Units.ext
    simpa [w₁, Units.val_zpow_eq_zpow_val] using h1
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have eq1 : wedgeQ z₀ w₀ = ((M : ℚ) / u) • wedgeQ z₀ z₁ := by
    have h := congrArg (wedgeQ z₀) hw₀
    simp only [wedgeQ_zpow_right, wedgeQ_mul_right, wedgeQ_self, smul_zero, zero_add] at h
    have h' := congrArg ((u : ℚ)⁻¹ • ·) h
    simp only [smul_smul, inv_mul_cancel₀ huq, one_smul] at h'
    simpa [div_eq_inv_mul] using h'
  have eq2 : wedgeQ z₁ w₁ = -((m : ℚ) / u) • wedgeQ z₀ z₁ := by
    have h := congrArg (wedgeQ z₁) hw₁
    simp only [wedgeQ_zpow_right, wedgeQ_mul_right, wedgeQ_self, smul_zero, add_zero] at h
    rw [wedgeQ_swap z₁ z₀, smul_neg] at h
    have h' := congrArg ((u : ℚ)⁻¹ • ·) h
    simp only [smul_smul, inv_mul_cancel₀ huq, one_smul, smul_neg] at h'
    simpa [div_eq_inv_mul] using h'
  refine ⟨eq1, eq2, ?_⟩
  rw [eq1, eq2, smul_smul, smul_smul, ← add_smul]
  have hscalar : (m : ℚ) * ((M : ℚ) / (u : ℚ)) + (M : ℚ) * -((m : ℚ) / (u : ℚ)) = 0 := by
    ring
  rw [hscalar, zero_smul]

private theorem isRankTwoExponentSolution_mem {u a M m d z₀ z₁ : ℝ}
    (hsol : IsRankTwoExponentSolution u a M m d z₀ z₁) :
    z₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ z₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 - z₀ = z₀ ^ (a / u) * z₁ ^ (M / u) ∧
      1 - z₁ = z₀ ^ (m / u) * z₁ ^ (d / u) :=
  (isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol

/-- **Lemma 5 (Wedge cancellation for real rational-exponent solutions)**:
every real solution $(z_0, z_1) \in (0, 1)^2$ of~\eqref{eq:exponentsys} with rational parameters
$u \ne 0, a, M, m, d \in \mathbb{Q}$ satisfies
$z_0 \wedge (1 - z_0) = \frac{M}{u} z_0 \wedge z_1$,
$z_1 \wedge (1 - z_1) = -\frac{m}{u} z_0 \wedge z_1$, and
$m\, z_0 \wedge (1 - z_0) + M\, z_1 \wedge (1 - z_1) = 0$ (`\eqref{eq:wedgecancel}`). -/
theorem wedge_cancellation_real {u a M m d : ℚ} (hu : u ≠ 0) {z₀ z₁ : ℝ}
    (hsol : IsRankTwoExponentSolution u a M m d z₀ z₁) :
    wedgeQ (Units.mk0 z₀ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).1.1.ne')
        (Units.mk0 (1 - z₀)
          (sub_pos.mpr ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).1.2).ne') =
      (M / u) • wedgeQ
        (Units.mk0 z₀ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).1.1.ne')
        (Units.mk0 z₁ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).2.1.1.ne') ∧
    wedgeQ (Units.mk0 z₁ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).2.1.1.ne')
        (Units.mk0 (1 - z₁)
          (sub_pos.mpr ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).2.1.2).ne') =
      -(m / u) • wedgeQ
        (Units.mk0 z₀ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).1.1.ne')
        (Units.mk0 z₁ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).2.1.1.ne') ∧
    m • wedgeQ (Units.mk0 z₀ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).1.1.ne')
        (Units.mk0 (1 - z₀)
          (sub_pos.mpr ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).1.2).ne') +
      M • wedgeQ
        (Units.mk0 z₁ ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).2.1.1.ne')
        (Units.mk0 (1 - z₁)
          (sub_pos.mpr ((isRankTwoExponentSolution_iff u a M m d z₀ z₁).mp hsol).2.1.2).ne') =
        0 := by
  have hmem := isRankTwoExponentSolution_mem hsol
  rcases hmem with ⟨⟨hz₀_pos, hz₀_lt⟩, ⟨hz₁_pos, hz₁_lt⟩, h0, h1⟩
  let q₁ : ℚ := a / u
  let q₂ : ℚ := M / u
  let q₃ : ℚ := m / u
  let q₄ : ℚ := d / u
  let K : ℕ := q₁.den * q₂.den * q₃.den * q₄.den
  have hK_pos : 0 < K := by positivity
  have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  let a' : ℤ := q₁.num * ((q₂.den * q₃.den * q₄.den : ℕ) : ℤ)
  let M' : ℤ := q₂.num * ((q₁.den * q₃.den * q₄.den : ℕ) : ℤ)
  let m' : ℤ := q₃.num * ((q₁.den * q₂.den * q₄.den : ℕ) : ℤ)
  let d' : ℤ := q₄.num * ((q₁.den * q₂.den * q₃.den : ℕ) : ℤ)
  have ha' : (a' : ℚ) = (K : ℚ) * q₁ := by
    simp only [a', K, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hM' : (M' : ℚ) = (K : ℚ) * q₂ := by
    simp only [M', K, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hm' : (m' : ℚ) = (K : ℚ) * q₃ := by
    simp only [m', K, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hd' : (d' : ℚ) = (K : ℚ) * q₄ := by
    simp only [d', K, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have rpow_int_mul {x : ℝ} (hx : 0 < x) {q : ℚ} {n : ℤ}
      (hn : (n : ℚ) = (K : ℚ) * q) :
      (x ^ (q : ℝ)) ^ (K : ℤ) = x ^ n := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast x n, ← Real.rpow_mul hx.le]
    congr 1
    have hreal := congrArg (fun t : ℚ ↦ (t : ℝ)) hn
    simpa [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, mul_comm] using hreal.symm
  have h0_int : (1 - z₀) ^ (K : ℤ) = z₀ ^ a' * z₁ ^ M' := by
    have hpow := congrArg (fun t : ℝ ↦ t ^ (K : ℤ)) h0
    rw [mul_zpow] at hpow
    have hq1 : ((a : ℝ) / (u : ℝ)) = (q₁ : ℝ) := by simp [q₁]
    have hq2 : ((M : ℝ) / (u : ℝ)) = (q₂ : ℝ) := by simp [q₂]
    rw [hq1, hq2, rpow_int_mul hz₀_pos ha', rpow_int_mul hz₁_pos hM'] at hpow
    exact hpow
  have h1_int : (1 - z₁) ^ (K : ℤ) = z₀ ^ m' * z₁ ^ d' := by
    have hpow := congrArg (fun t : ℝ ↦ t ^ (K : ℤ)) h1
    rw [mul_zpow] at hpow
    have hq3 : ((m : ℝ) / (u : ℝ)) = (q₃ : ℝ) := by simp [q₃]
    have hq4 : ((d : ℝ) / (u : ℝ)) = (q₄ : ℝ) := by simp [q₄]
    rw [hq3, hq4, rpow_int_mul hz₀_pos hm', rpow_int_mul hz₁_pos hd'] at hpow
    exact hpow
  have hfield := wedge_cancellation_field (F := ℝ)
    (z₀ := Units.mk0 z₀ hz₀_pos.ne') (z₁ := Units.mk0 z₁ hz₁_pos.ne')
    (sub_pos.mpr hz₀_lt).ne' (sub_pos.mpr hz₁_lt).ne'
    (u := (K : ℤ)) (a := a') (M := M') (m := m') (d := d')
    (Int.natCast_ne_zero.mpr hK_pos.ne') h0_int h1_int
  have hMdiv : (M' : ℚ) / (K : ℚ) = M / u := by
    rw [hM']
    simp only [q₂]
    field_simp [hK_ne]
  have hmdiv : (m' : ℚ) / (K : ℚ) = m / u := by
    rw [hm']
    simp only [q₃]
    field_simp [hK_ne]
  have eq1 : wedgeQ (Units.mk0 z₀ hz₀_pos.ne') (Units.mk0 (1 - z₀) (sub_pos.mpr hz₀_lt).ne') =
      (M / u) • wedgeQ (Units.mk0 z₀ hz₀_pos.ne') (Units.mk0 z₁ hz₁_pos.ne') := by
    simpa [hMdiv] using hfield.1
  have eq2 : wedgeQ (Units.mk0 z₁ hz₁_pos.ne') (Units.mk0 (1 - z₁) (sub_pos.mpr hz₁_lt).ne') =
      -(m / u) • wedgeQ (Units.mk0 z₀ hz₀_pos.ne') (Units.mk0 z₁ hz₁_pos.ne') := by
    simpa [hmdiv] using hfield.2.1
  refine ⟨eq1, eq2, ?_⟩
  rw [eq1, eq2, smul_smul, smul_smul, ← add_smul]
  have hsc : m * (M / u) + M * -(m / u) = 0 := by ring
  rw [hsc, zero_smul]

private theorem kanade_nonvacuous_core :
    IsRankTwoExponentSolution 1 2 1 1 1 (Real.sqrt 2 / 2) (2 - Real.sqrt 2) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    norm_num
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by positivity)]
    norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  rw [isRankTwoExponentSolution_iff]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · norm_num
    rw [div_pow, hsq]
    ring
  · norm_num
    ring_nf
    rw [hsq]
    ring

/-- Unconditional non-vacuity witness for `wedge_cancellation_real`:
$(u, a, M, m, d) = (1, 2, 1, 1, 1)$ and $(z_0, z_1) = (\sqrt{2}/2, 2 - \sqrt{2})$ jointly satisfy
$u \ne 0$ and `IsRankTwoExponentSolution u a M m d z₀ z₁`. -/
theorem wedge_cancellation_real_nonvacuous :
    ∃ (u a M m d : ℚ) (z₀ z₁ : ℝ),
      u ≠ 0 ∧ IsRankTwoExponentSolution u a M m d z₀ z₁ :=
  ⟨1, 2, 1, 1, 1, Real.sqrt 2 / 2, 2 - Real.sqrt 2, one_ne_zero, by
    simpa using kanade_nonvacuous_core⟩

/-- Unconditional non-vacuity witness for `wedge_cancellation_field` over `ℚ`. -/
theorem wedge_cancellation_field_nonvacuous :
    ∃ (z₀ z₁ : ℚˣ) (u a M m d : ℤ),
      1 - (z₀ : ℚ) ≠ 0 ∧ 1 - (z₁ : ℚ) ≠ 0 ∧ u ≠ 0 ∧
        (1 - (z₀ : ℚ)) ^ u = (z₀ : ℚ) ^ a * (z₁ : ℚ) ^ M ∧
        (1 - (z₁ : ℚ)) ^ u = (z₀ : ℚ) ^ m * (z₁ : ℚ) ^ d := by
  refine ⟨Units.mk0 (1 / 3) (by norm_num), Units.mk0 (2 / 3) (by norm_num),
    1, 0, 1, 1, 0, by norm_num, by norm_num, one_ne_zero, ?_, ?_⟩ <;> norm_num

/-! ### Lemma 6 (`\label{lem:exponentreduce}`, One-variable reduction) -/

/-- **Lemma 6 (One-variable reduction)**:
assuming $M = 1$ and $u \ne 0$, every solution $(z_0, z_1) \in (0, 1)^2$ of~\eqref{eq:exponentsys}
satisfies $z_1 = (1 - z_0)^u / z_0^a$ (`\eqref{eq:z1eliminate}`) and
$z_0^a - (1 - z_0)^u - (1 - z_0)^d z_0^{(au + m - da)/u} = 0$ (`\eqref{eq:scalarpoly}`). -/
theorem one_variable_reduction {u a m d z₀ z₁ : ℝ} (hu : u ≠ 0)
    (hsol : IsRankTwoExponentSolution u a 1 m d z₀ z₁) :
    z₁ = (1 - z₀) ^ u / z₀ ^ a ∧
      z₀ ^ a - (1 - z₀) ^ u - (1 - z₀) ^ d * z₀ ^ ((a * u + m - d * a) / u) = 0 := by
  rcases isRankTwoExponentSolution_mem hsol with ⟨⟨hz₀_pos, hz₀_lt⟩, ⟨hz₁_pos, _⟩, h0, h1⟩
  have h1mz₀_pos : 0 < 1 - z₀ := sub_pos.mpr hz₀_lt
  have hz₀a_ne : z₀ ^ a ≠ 0 := (Real.rpow_pos_of_pos hz₀_pos a).ne'
  have hz₁_pow : (1 - z₀) ^ u = z₀ ^ a * z₁ := by
    have hpow := congrArg (fun t : ℝ ↦ t ^ u) h0
    rw [Real.mul_rpow (Real.rpow_nonneg hz₀_pos.le _) (Real.rpow_nonneg hz₁_pos.le _),
      ← Real.rpow_mul hz₀_pos.le, ← Real.rpow_mul hz₁_pos.le,
      div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu, Real.rpow_one] at hpow
    exact hpow
  have hz₁_eq : z₁ = (1 - z₀) ^ u / z₀ ^ a :=
    (eq_div_iff hz₀a_ne).mpr (by linarith)
  refine ⟨hz₁_eq, ?_⟩
  have hz₁_d : z₁ ^ (d / u) = (1 - z₀) ^ d / z₀ ^ (a * d / u) := by
    rw [hz₁_eq, Real.div_rpow (Real.rpow_nonneg h1mz₀_pos.le _) (Real.rpow_nonneg hz₀_pos.le _),
      ← Real.rpow_mul h1mz₀_pos.le, ← Real.rpow_mul hz₀_pos.le,
      mul_div_cancel₀ _ hu, mul_div_assoc]
  rw [hz₁_d, hz₁_eq] at h1
  have hmul := congrArg (fun t : ℝ ↦ z₀ ^ a * t) h1
  have hlhs : z₀ ^ a * (1 - (1 - z₀) ^ u / z₀ ^ a) = z₀ ^ a - (1 - z₀) ^ u := by
    field_simp [hz₀a_ne]
  have hrhs :
      z₀ ^ a * (z₀ ^ (m / u) * ((1 - z₀) ^ d / z₀ ^ (a * d / u))) =
        (1 - z₀) ^ d * z₀ ^ ((a * u + m - d * a) / u) := by
    have hexp : a + m / u - a * d / u = (a * u + m - d * a) / u := by
      field_simp [hu]
    rw [← hexp, Real.rpow_sub hz₀_pos, Real.rpow_add hz₀_pos]
    ring
  rw [hlhs, hrhs] at hmul
  linarith

/-- Converse of Lemma 6: if $u \ne 0$, $z_0, z_1 \in (0, 1)$,
$z_1 = (1 - z_0)^u / z_0^a$, and $z_0^a - (1 - z_0)^u - (1 - z_0)^d z_0^{(au + m - da)/u} = 0$,
then $(z_0, z_1)$ is a solution of~\eqref{eq:exponentsys} with $M = 1$. -/
theorem isRankTwoExponentSolution_of_one_variable_reduction {u a m d z₀ z₁ : ℝ}
    (hu : u ≠ 0) (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1) (hz₁ : z₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₁_eq : z₁ = (1 - z₀) ^ u / z₀ ^ a)
    (hpoly : z₀ ^ a - (1 - z₀) ^ u - (1 - z₀) ^ d * z₀ ^ ((a * u + m - d * a) / u) = 0) :
    IsRankTwoExponentSolution u a 1 m d z₀ z₁ := by
  rcases hz₀ with ⟨hz₀_pos, hz₀_lt⟩
  have h1mz₀_pos : 0 < 1 - z₀ := sub_pos.mpr hz₀_lt
  have hz₀a_ne : z₀ ^ a ≠ 0 := (Real.rpow_pos_of_pos hz₀_pos a).ne'
  rw [isRankTwoExponentSolution_iff]
  refine ⟨⟨hz₀_pos, hz₀_lt⟩, hz₁, ?_, ?_⟩
  · have hmul : (1 - z₀) ^ u = z₀ ^ a * z₁ := by
      rw [hz₁_eq]
      field_simp [hz₀a_ne]
    have hpow := congrArg (fun t : ℝ ↦ t ^ (1 / u)) hmul
    rw [← Real.rpow_mul h1mz₀_pos.le, mul_one_div_cancel hu, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hz₀_pos.le _) hz₁.1.le,
      ← Real.rpow_mul hz₀_pos.le, mul_one_div] at hpow
    exact hpow
  · have hsub : z₀ ^ a - (1 - z₀) ^ u = (1 - z₀) ^ d * z₀ ^ ((a * u + m - d * a) / u) := by
      linarith
    have hdiv := congrArg (fun t : ℝ ↦ t / z₀ ^ a) hsub
    have hlhs : (z₀ ^ a - (1 - z₀) ^ u) / z₀ ^ a = 1 - z₁ := by
      rw [hz₁_eq]
      field_simp [hz₀a_ne]
    have hz₁_d : z₁ ^ (d / u) = (1 - z₀) ^ d / z₀ ^ (a * d / u) := by
      rw [hz₁_eq, Real.div_rpow (Real.rpow_nonneg h1mz₀_pos.le _) (Real.rpow_nonneg hz₀_pos.le _),
        ← Real.rpow_mul h1mz₀_pos.le, ← Real.rpow_mul hz₀_pos.le,
        mul_div_cancel₀ _ hu, mul_div_assoc]
    have hrhs :
        ((1 - z₀) ^ d * z₀ ^ ((a * u + m - d * a) / u)) / z₀ ^ a =
          z₀ ^ (m / u) * z₁ ^ (d / u) := by
      have hexp : (a * u + m - d * a) / u - a = m / u - a * d / u := by
        field_simp [hu]
        ring
      rw [hz₁_d, mul_div_assoc, ← Real.rpow_sub hz₀_pos, hexp, Real.rpow_sub hz₀_pos]
      ring
    rw [hlhs, hrhs] at hdiv
    exact hdiv

/-- Unconditional non-vacuity witness for `one_variable_reduction` at
$(u, a, m, d, z_0, z_1) = (1, 2, 1, 1, \sqrt{2}/2, 2 - \sqrt{2})$. -/
theorem one_variable_reduction_nonvacuous :
    ∃ (u a m d z₀ z₁ : ℝ),
      u ≠ 0 ∧ IsRankTwoExponentSolution u a 1 m d z₀ z₁ :=
  ⟨1, 2, 1, 1, Real.sqrt 2 / 2, 2 - Real.sqrt 2, one_ne_zero, kanade_nonvacuous_core⟩

end Papers.arxiv_2603_00836
