module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.LocalAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Carry-Safe Hensel Solve, Divided Schur Oracle, and Main Algorithm Correctness

This module formalizes Section 6 and Theorem 7.1 of `arXiv:2607.05800` (`main.tex:919-1207`):
* `henselSolve` and `hensel_solve_correct`: Lemma 6.1 (`\label{lem:hensel}`, `main.tex:987-990`),
  proving correctness of the carry-safe two-step Hensel solve `B Y = U mod p^2`.
* `carry_trap_residual` and `carry_trap_counterexample`: Section 6.2 (`main.tex:1010-1035`),
  characterizing the carry term `K` and verifying on `p = 3` that omitting `K` yields the wrong
  second-digit residual.
* `tOracle`, `tOracle_correct`, and `tOracle_lift_independent`: Lemma 6.2 (`\label{lem:Toracle}`,
  `main.tex:1078-1080`), proving correctness and lift-independence of the carry-safe block oracle
  `X ↦ T X`.
* `snfAlgorithmOutput` and `main_algorithm_correctness`: Theorem 7.1 (`\label{thm:correctness}`,
  `main.tex:1181-1186`), proving correctness of Algorithm A1–A9 for computing the Smith
  multiplicities `(r₀, r₁, r₂)` modulo `p^2`.
-/

public section

namespace Papers.arxiv_2607_05800

open Polynomial

section HenselAndTOracle

variable {p a k t : ℕ} {f : ℤ[X]} [Fact p.Prime]

/-- Steps H1–H7 (`main.tex:945-985`): two-step carry-safe Hensel lift solving `B * Y = U` over
`Rhat = GR(p^2, d)` using two calls to a finite-field solver `solveB₀` for `B₀ = B mod p`. -/
@[expose] noncomputable def henselSolve (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (U : Matrix (Fin a) (Fin t) (GaloisRing p 2 f))
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f)) :
    Matrix (Fin a) (Fin t) (GaloisRing p 2 f) :=
  let U₀ := U.map (GaloisRing.residue p 2 f)
  let Y₀ := solveB₀ U₀
  let Y₀_lift := Y₀.map (liftRing p f hf)
  let W := U - B * Y₀_lift
  let W₁ := Matrix.of fun i j => divP p f hf (W i j)
  let Y₁ := solveB₀ W₁
  let Y₁_lift := Y₁.map (liftRing p f hf)
  Y₀_lift + (p : GaloisRing p 2 f) • Y₁_lift

/-- Explicit two-step expansion of `henselSolve`. -/
theorem henselSolve_eq_lifts (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (U : Matrix (Fin a) (Fin t) (GaloisRing p 2 f))
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f)) :
    henselSolve hf B U solveB₀ =
      let Y₀_lift := (solveB₀ (U.map (GaloisRing.residue p 2 f))).map (liftRing p f hf)
      let W₁ := Matrix.of fun i j => divP p f hf ((U - B * Y₀_lift) i j)
      Y₀_lift + (p : GaloisRing p 2 f) • (solveB₀ W₁).map (liftRing p f hf) :=
  rfl

/-- General lift-parameterized version of **Lemma 6.1 (`lem:hensel`, `main.tex:987-990`)**:
for any lifts `Y₀_lift` and `Y₁_lift` of `Y₀` and `Y₁` satisfying `B₀ Y₀ = U₀` and
`B₀ Y₁ = (U - B Y₀_lift) / p mod p`, the matrix `Y = Y₀_lift + p Y₁_lift` satisfies `B Y = U`. -/
theorem hensel_solve_correct_of_lifts (hf : f.Monic)
    {B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f)}
    {U Y₀_lift Y₁_lift : Matrix (Fin a) (Fin t) (GaloisRing p 2 f)}
    (hY₀ : B.map (GaloisRing.residue p 2 f) * Y₀_lift.map (GaloisRing.residue p 2 f) =
      U.map (GaloisRing.residue p 2 f))
    (hY₁ : B.map (GaloisRing.residue p 2 f) * Y₁_lift.map (GaloisRing.residue p 2 f) =
      Matrix.of fun i j => divP p f hf ((U - B * Y₀_lift) i j)) :
    B * (Y₀_lift + (p : GaloisRing p 2 f) • Y₁_lift) = U := by
  have hW_mod : (U - B * Y₀_lift).map (GaloisRing.residue p 2 f) = 0 := by
    have hsub : (U - B * Y₀_lift).map (GaloisRing.residue p 2 f) =
        U.map (GaloisRing.residue p 2 f) - (B * Y₀_lift).map (GaloisRing.residue p 2 f) := by
      ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    rw [hsub, Matrix.map_mul, hY₀, sub_self]
  rw [Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mulP_residue p f hf]
  have hres_mul : GaloisRing.residue p 2 f ((B * Y₁_lift) i j) =
      divP p f hf ((U - B * Y₀_lift) i j) := by
    have hij := congrFun (congrFun hY₁ i) j
    have hmul : (B * Y₁_lift).map (GaloisRing.residue p 2 f) =
        B.map (GaloisRing.residue p 2 f) * Y₁_lift.map (GaloisRing.residue p 2 f) :=
      Matrix.map_mul
    rw [← hmul] at hij
    simpa only [Matrix.map_apply, Matrix.of_apply] using hij
  have hWij : GaloisRing.residue p 2 f ((U - B * Y₀_lift) i j) = 0 := by
    have := congrFun (congrFun hW_mod i) j
    simpa only [Matrix.map_apply, Matrix.zero_apply] using this
  rw [hres_mul, mulP_divP p f hf hWij, Matrix.sub_apply]
  ring

/-- **Lemma 6.1 (`lem:hensel`, Correctness of the Hensel solve, `main.tex:987-990`)**:
if `solveB₀` solves `B₀ X = R` over the residue field `F`, then `Y = henselSolve hf B U solveB₀`
satisfies `B * Y = U` over `Rhat = GR(p^2, d)`. -/
theorem hensel_solve_correct (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (U : Matrix (Fin a) (Fin t) (GaloisRing p 2 f))
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f))
    (hsolve : ∀ R, B.map (GaloisRing.residue p 2 f) * solveB₀ R = R) :
    B * henselSolve hf B U solveB₀ = U := by
  unfold henselSolve
  apply hensel_solve_correct_of_lifts hf
  · have hmap : ((solveB₀ (U.map (GaloisRing.residue p 2 f))).map (liftRing p f hf)).map
        (GaloisRing.residue p 2 f) = solveB₀ (U.map (GaloisRing.residue p 2 f)) := by
      ext i j; simp
    rw [hmap]
    exact hsolve _
  · set W₁ : Matrix (Fin a) (Fin t) (ResField p f) :=
      Matrix.of fun i j => divP p f hf ((U - B *
        (solveB₀ (U.map (GaloisRing.residue p 2 f))).map (liftRing p f hf)) i j)
    have hmap : ((solveB₀ W₁).map (liftRing p f hf)).map (GaloisRing.residue p 2 f) =
        solveB₀ W₁ := by
      ext i j; simp
    rw [hmap]
    exact hsolve W₁

/-- **Section 6.2 (The carry trap, `main.tex:1010-1035`)**:
If `B = B₀_lift + p • B₁_lift`, `U = U₀_lift + p • U₁_lift`, and
`B₀_lift * Y₀_lift = U₀_lift + p • K_lift` in `GR(p^2, d)`, then the true second-digit residual
`(U - B * Y₀_lift) / p mod p` equals `U₁ - B₁ * Y₀ - K`. -/
theorem carry_trap_residual (hf : f.Monic)
    (B B₀_lift B₁_lift : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (U U₀_lift U₁_lift Y₀_lift K_lift : Matrix (Fin a) (Fin t) (GaloisRing p 2 f))
    (hB : B = B₀_lift + (p : GaloisRing p 2 f) • B₁_lift)
    (hU : U = U₀_lift + (p : GaloisRing p 2 f) • U₁_lift)
    (hK : B₀_lift * Y₀_lift = U₀_lift + (p : GaloisRing p 2 f) • K_lift) :
    (Matrix.of fun i j => divP p f hf ((U - B * Y₀_lift) i j)) =
      U₁_lift.map (GaloisRing.residue p 2 f) -
        B₁_lift.map (GaloisRing.residue p 2 f) * Y₀_lift.map (GaloisRing.residue p 2 f) -
        K_lift.map (GaloisRing.residue p 2 f) := by
  have hsub : U - B * Y₀_lift =
      (p : GaloisRing p 2 f) • (U₁_lift - B₁_lift * Y₀_lift - K_lift) := by
    rw [hU, hB, Matrix.add_mul, Matrix.smul_mul, hK]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  ext i j
  rw [Matrix.of_apply, hsub, Matrix.smul_apply, smul_eq_mul, divP_p_mul]
  simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]
  congr 1
  congr 1
  have hmul : (B₁_lift * Y₀_lift).map (GaloisRing.residue p 2 f) =
      B₁_lift.map (GaloisRing.residue p 2 f) * Y₀_lift.map (GaloisRing.residue p 2 f) :=
    Matrix.map_mul
  have := congrFun (congrFun hmul i) j
  simpa only [Matrix.map_apply] using this

/-- Concrete witness for Section 6.2 (`main.tex:1017-1029`): over `ℤ/9ℤ` (`p = 3`, `d = 1`),
taking `B = [2]`, `U = [1]`, `Y₀_lift = [2]`, we have `B₁ = 0`, `U₁ = 0`, so the naive residual
`U₁ - B₁ Y₀ = 0` disagrees with the carry-safe residual `W₁ = (U - B Y₀_lift) / 3 mod 3 = 2 ≠ 0`. -/
theorem carry_trap_counterexample :
    let B : Matrix (Fin 1) (Fin 1) (GaloisRing 3 2 (X : ℤ[X])) := Matrix.of fun _ _ => 2
    let U : Matrix (Fin 1) (Fin 1) (GaloisRing 3 2 (X : ℤ[X])) := Matrix.of fun _ _ => 1
    let Y₀_lift : Matrix (Fin 1) (Fin 1) (GaloisRing 3 2 (X : ℤ[X])) := Matrix.of fun _ _ => 2
    divP 3 (X : ℤ[X]) Polynomial.monic_X ((U - B * Y₀_lift) 0 0) ≠ 0 := by
  intro B U Y₀_lift hzero
  have h9 : (9 : GaloisRing 3 2 (X : ℤ[X])) = 0 := by
    have hsq := galoisRing_p_sq_eq_zero 3 (X : ℤ[X])
    have h3 : (((3 : ℕ) : GaloisRing 3 2 (X : ℤ[X])) ^ 2) = 9 := by norm_num
    rwa [h3] at hsq
  have hcalc : (U - B * Y₀_lift) 0 0 =
      ((3 : ℕ) : GaloisRing 3 2 (X : ℤ[X])) * (2 : GaloisRing 3 2 X) := by
    have hmul : (B * Y₀_lift) 0 0 = (4 : GaloisRing 3 2 (X : ℤ[X])) := by
      simp [B, Y₀_lift, Matrix.mul_apply]; norm_num
    rw [Matrix.sub_apply, hmul]
    change (1 : GaloisRing 3 2 X) - 4 = ((3 : ℕ) : GaloisRing 3 2 X) * 2
    have hsub : ((1 : GaloisRing 3 2 X) - 4) - ((3 : ℕ) : GaloisRing 3 2 X) * 2 =
        -(9 : GaloisRing 3 2 X) := by norm_num
    rw [← sub_eq_zero, hsub, h9, neg_zero]
  rw [hcalc, divP_p_mul] at hzero
  have h2ne : (GaloisRing.residue 3 2 (X : ℤ[X])) (2 : GaloisRing 3 2 X) ≠ 0 := by
    have h25 : (2 : GaloisRing 3 2 X) * 5 = 1 := by
      calc
        (2 : GaloisRing 3 2 X) * 5 = 9 + 1 := by norm_num
        _ = 1 := by rw [h9, zero_add]
    have hunit : IsUnit (2 : GaloisRing 3 2 (X : ℤ[X])) :=
      ⟨⟨2, 5, h25, by rw [mul_comm]; exact h25⟩, rfl⟩
    exact (GaloisRing.isUnit_iff Polynomial.monic_X
      (by simpa using Polynomial.irreducible_X (R := ZMod 3))).mp hunit
  exact h2ne hzero

/-- Steps T1–T5 (`main.tex:1039-1076`): carry-safe block oracle evaluating `X ↦ T * X` for
`X ∈ F^{k × t}` using a lift of `X`, block products by `A' = [[B, C], [D, E]]`, and one
Hensel solve with `B`. -/
@[expose] noncomputable def tOracleWithLift (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f))
    (X_lift : Matrix (Fin k) (Fin t) (GaloisRing p 2 f)) :
    Matrix (Fin k) (Fin t) (ResField p f) :=
  let U := C * X_lift
  let Y := henselSolve hf B U solveB₀
  let Z_bot := E * X_lift - D * Y
  Matrix.of fun i j => divP p f hf (Z_bot i j)

/-- Steps T1–T5 using the canonical lift `liftRing`. -/
@[expose] noncomputable def tOracle (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f))
    (X : Matrix (Fin k) (Fin t) (ResField p f)) :
    Matrix (Fin k) (Fin t) (ResField p f) :=
  tOracleWithLift hf B C D E solveB₀ (X.map (liftRing p f hf))

/-- Explicit expansion of `tOracle` in terms of `henselSolve`. -/
theorem tOracle_eq_hensel (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f))
    (X : Matrix (Fin k) (Fin t) (ResField p f)) :
    tOracle hf B C D E solveB₀ X =
      let X_lift := X.map (liftRing p f hf)
      Matrix.of fun i j =>
        divP p f hf ((E * X_lift - D * henselSolve hf B (C * X_lift) solveB₀) i j) :=
  rfl

/-- **Lemma 6.2 (`lem:Toracle`, lift-independent form, `main.tex:1078-1109`)**:
For ANY lift `X_lift` of `X` to `GR(p^2, d)`, the carry-safe oracle returns `T * X`, where
`T = (E - D B⁻¹ C) / p mod p`. In particular, the result is independent of the chosen lift. -/
theorem tOracle_lift_independent (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
    (hB_ns : (B.map (GaloisRing.residue p 2 f)).det ≠ 0)
    (hrank : have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      ((Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f)).rank = a)
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f))
    (hsolve : ∀ R, B.map (GaloisRing.residue p 2 f) * solveB₀ R = R)
    (X : Matrix (Fin k) (Fin t) (ResField p f))
    (X_lift : Matrix (Fin k) (Fin t) (GaloisRing p 2 f))
    (hX_lift : X_lift.map (GaloisRing.residue p 2 f) = X) :
    tOracleWithLift hf B C D E solveB₀ X_lift = dividedSchur hf B C D E * X := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  obtain ⟨hB_unit, _, hJ_mod⟩ := schur_complement_reduction hf hirr B C D E hB_ns hrank
  have hB_inv_left : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB_unit)
  set U := C * X_lift
  set Y := henselSolve hf B U solveB₀
  have hBY : B * Y = U := hensel_solve_correct hf B U solveB₀ hsolve
  have hY_eq : Y = B⁻¹ * (C * X_lift) := by
    calc
      Y = 1 * Y := (Matrix.one_mul Y).symm
      _ = (B⁻¹ * B) * Y := by rw [hB_inv_left]
      _ = B⁻¹ * (B * Y) := Matrix.mul_assoc _ _ _
      _ = B⁻¹ * (C * X_lift) := by rw [hBY]
  have hZbot : E * X_lift - D * Y = (E - D * B⁻¹ * C) * X_lift := by
    rw [hY_eq, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  change divP p f hf ((E * X_lift - D * Y) i j) = (dividedSchur hf B C D E * X) i j
  rw [hZbot, Matrix.mul_apply, Matrix.mul_apply]
  have hterm0 : ∀ l ∈ Finset.univ,
      GaloisRing.residue p 2 f ((E - D * B⁻¹ * C) i l * X_lift l j) = 0 := by
    intro l _
    have hJl : GaloisRing.residue p 2 f ((E - D * B⁻¹ * C) i l) = 0 := by
      have := congrFun (congrFun hJ_mod i) l
      simpa only [Matrix.map_apply, Matrix.zero_apply] using this
    rw [map_mul, hJl, zero_mul]
  rw [divP_sum p f hf Finset.univ _ hterm0]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hJl : GaloisRing.residue p 2 f ((E - D * B⁻¹ * C) i l) = 0 := by
    have := congrFun (congrFun hJ_mod i) l
    simpa only [Matrix.map_apply, Matrix.zero_apply] using this
  rw [divP_mul_right p f hf hJl]
  have hXlj : GaloisRing.residue p 2 f (X_lift l j) = X l j := by
    have := congrFun (congrFun hX_lift l) j
    simpa only [Matrix.map_apply] using this
  rw [hXlj, dividedSchur_apply]

/-- **Lemma 6.2 (`lem:Toracle`, Correctness of the `T`-oracle, `main.tex:1078-1080`)**:
The carry-safe oracle `tOracle` returns `T * X`, where `T = J / p mod p`. -/
theorem tOracle_correct (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
    (hB_ns : (B.map (GaloisRing.residue p 2 f)).det ≠ 0)
    (hrank : have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      ((Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f)).rank = a)
    (solveB₀ : Matrix (Fin a) (Fin t) (ResField p f) → Matrix (Fin a) (Fin t) (ResField p f))
    (hsolve : ∀ R, B.map (GaloisRing.residue p 2 f) * solveB₀ R = R)
    (X : Matrix (Fin k) (Fin t) (ResField p f)) :
    tOracle hf B C D E solveB₀ X = dividedSchur hf B C D E * X :=
  tOracle_lift_independent hf hirr B C D E hB_ns hrank solveB₀ hsolve X
    (X.map (liftRing p f hf)) (by ext i j; simp)

end HenselAndTOracle

section MainCorrectness

/-- Algorithmic specification of Steps A1–A9 (`main.tex:1120-1177`) returning `(r₀, r₁, r₂)`.
Takes the input matrix `A ∈ (ℤ/p^2ℤ)^{n × n}`, the chosen extension `GR(p^2, d)`, rank oracle
values `a` (Step A2), `r1_zero` (Step A4, when `a = 0`), and `b` (Step A8, when `0 < a < n`). -/
@[expose] def snfAlgorithmOutput (n a r1_zero b : ℕ) : ℕ × ℕ × ℕ :=
  let k := n - a
  if k = 0 then (n, 0, 0)
  else if a = 0 then (0, r1_zero, n - r1_zero)
  else (a, b, k - b)

/-- Branch A3 formula for `snfAlgorithmOutput` when `n - a = 0`. -/
theorem snfAlgorithmOutput_of_sub_eq_zero {n a r1_zero b : ℕ} (h : n - a = 0) :
    snfAlgorithmOutput n a r1_zero b = (n, 0, 0) := by
  simp [snfAlgorithmOutput, h]

/-- Branch A4 formula for `snfAlgorithmOutput` when `n - a ≠ 0` and `a = 0`. -/
theorem snfAlgorithmOutput_of_zero {n a r1_zero b : ℕ} (hk : n - a ≠ 0) (ha : a = 0) :
    snfAlgorithmOutput n a r1_zero b = (0, r1_zero, n - r1_zero) := by
  simp only [snfAlgorithmOutput, ite_eq_right hk, ite_eq_left ha]

/-- Branch A5–A9 formula for `snfAlgorithmOutput` when `n - a ≠ 0` and `a ≠ 0`. -/
theorem snfAlgorithmOutput_of_pos_lt {n a r1_zero b : ℕ} (hk : n - a ≠ 0) (ha : a ≠ 0) :
    snfAlgorithmOutput n a r1_zero b = (a, b, n - a - b) := by
  simp [snfAlgorithmOutput, hk, ha]

/-- **Theorem 7.1 (`thm:correctness`, `main.tex:1181-1186`)**:
Assume the rank computations (Steps A2, A4, A8), sparse-block solves for `B₀` (Step A7), and
the preconditioner `P, Q ∈ GL_n(Rhat)` (Step A5) succeed. Then Algorithm A1–A9 returns the exact
Smith normal form multiplicities `(r₀, r₁, r₂)` of `A ∈ (ℤ/p^2ℤ)^{n × n}` modulo `p^2`. -/
theorem main_algorithm_correctness {p n : ℕ} {f : ℤ[X]} [Fact p.Prime]
    (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2)))
    (a r1_zero b : ℕ)
    (P Q : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f))
    (ha : have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      a = ((A.map (zmodToGaloisRing p f)).map (GaloisRing.residue p 2 f)).rank)
    (hr1_zero : a = 0 →
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      r1_zero = (Matrix.of fun i j => divP p f hf (A.map (zmodToGaloisRing p f) i j)).rank)
    (hprecond : (ha0 : 0 < a) → (han : a < n) →
      let hsum : a + (n - a) = n := by omega
      let A' := (P : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) *
        A.map (zmodToGaloisRing p f) *
        (Q : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
      ((topLeftBlock hsum A').map (GaloisRing.residue p 2 f)).det ≠ 0)
    (hb : (ha0 : 0 < a) → (han : a < n) →
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      let hsum : a + (n - a) = n := by omega
      let A' := (P : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) *
        A.map (zmodToGaloisRing p f) *
        (Q : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
      b = (dividedSchur hf (topLeftBlock hsum A') (topRightBlock hsum A')
        (botLeftBlock hsum A') (botRightBlock hsum A')).rank) :
    let out := snfAlgorithmOutput n a r1_zero b
    HasSNFMultiplicities p A out.1 out.2.1 out.2.2 := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  obtain ⟨r₀, r₁, r₂, hA_snf⟩ := exists_snf_zmod A
  have hA_ext := (snf_extend_scalars hf hd hA_snf).1
  have hr0_eq : r₀ = a := by
    rw [ha]
    exact snf_r0_eq_rank_mod_p hirr hA_ext
  have ha_le : a ≤ n := by
    have := hA_snf.sum_eq; omega
  set A_ext := A.map (zmodToGaloisRing p f)
  -- Show that `snfAlgorithmOutput` produces `(r₀, r₁, r₂)` by checking each branch against `A_ext`
  have hout_ext : HasSNFMultiplicities p A_ext
      (snfAlgorithmOutput n a r1_zero b).1
      (snfAlgorithmOutput n a r1_zero b).2.1
      (snfAlgorithmOutput n a r1_zero b).2.2 := by
    unfold snfAlgorithmOutput
    dsimp only
    split_ifs with hk0 ha0
    · -- Branch A3: k = n - a = 0, so a = n and A_ext is invertible
      have han : a = n := by omega
      have hr0_n : r₀ = n := by omega
      have hr1_0 : r₁ = 0 := by have := hA_snf.sum_eq; omega
      have hr2_0 : r₂ = 0 := by have := hA_snf.sum_eq; omega
      simpa [hr0_n, hr1_0, hr2_0] using hA_ext
    · -- Branch A4: a = 0, so A_ext ≡ 0 mod p and A_ext = p T
      have hsum0 : 0 + n = n := zero_add n
      have hrank0 : ((Matrix.fromBlocks (topLeftBlock hsum0 A_ext) (topRightBlock hsum0 A_ext)
          (botLeftBlock hsum0 A_ext) (botRightBlock hsum0 A_ext)).map
          (GaloisRing.residue p 2 f)).rank = 0 := by
        let e : Fin 0 ⊕ Fin n ≃ Fin n := finSumFinEquiv.trans (finCongr hsum0)
        have hsub : (Matrix.fromBlocks (topLeftBlock hsum0 A_ext) (topRightBlock hsum0 A_ext)
            (botLeftBlock hsum0 A_ext) (botRightBlock hsum0 A_ext)).map
            (GaloisRing.residue p 2 f) =
            (A_ext.map (GaloisRing.residue p 2 f)).submatrix e e := by
          ext i j
          have h1 := congrFun (congrFun (reindexBlocks_fromBlocks_eq hsum0 A_ext) (e i)) (e j)
          rw [reindexBlocks_apply] at h1
          change GaloisRing.residue p 2 f _ = GaloisRing.residue p 2 f (A_ext (e i) (e j))
          simpa [e] using congrArg (GaloisRing.residue p 2 f) h1
        rw [hsub, rank_submatrix_equiv, ← ha, ha0]
      have hB_ns : ((topLeftBlock hsum0 A_ext).map (GaloisRing.residue p 2 f)).det ≠ 0 := by
        rw [Matrix.det_isEmpty]; exact one_ne_zero
      have hsnf0 := divided_schur_rank hf hirr hsum0
        (topLeftBlock hsum0 A_ext) (topRightBlock hsum0 A_ext)
        (botLeftBlock hsum0 A_ext) (botRightBlock hsum0 A_ext) hB_ns hrank0
      rw [reindexBlocks_fromBlocks_eq hsum0 A_ext] at hsnf0
      have hT_eq : dividedSchur hf (topLeftBlock hsum0 A_ext) (topRightBlock hsum0 A_ext)
          (botLeftBlock hsum0 A_ext) (botRightBlock hsum0 A_ext) =
          Matrix.of fun i j => divP p f hf (A_ext i j) := by
        ext i j
        rw [dividedSchur_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
          Finset.univ_eq_empty, Finset.sum_empty, sub_zero, botRightBlock_apply]
        congr 1
        have he : (finSumFinEquiv.trans (finCongr hsum0)) (Sum.inr i) = i := by
          ext; simp [finSumFinEquiv]
        have hej : (finSumFinEquiv.trans (finCongr hsum0)) (Sum.inr j) = j := by
          ext; simp [finSumFinEquiv]
        rw [he, hej]
      have hr1 := hr1_zero ha0
      dsimp only at hsnf0 hr1
      rw [hT_eq, ← hr1] at hsnf0
      exact hsnf0
    · -- Branch A5–A9: 0 < a < n
      have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have ha_lt : a < n := by omega
      have hsum : a + (n - a) = n := by omega
      let A' := (P : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) * A_ext *
        (Q : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
      have hB_ns : ((topLeftBlock hsum A').map (GaloisRing.residue p 2 f)).det ≠ 0 :=
        hprecond ha_pos ha_lt
      have hrank' : ((Matrix.fromBlocks (topLeftBlock hsum A') (topRightBlock hsum A')
          (botLeftBlock hsum A') (botRightBlock hsum A')).map
          (GaloisRing.residue p 2 f)).rank = a := by
        let e : Fin a ⊕ Fin (n - a) ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
        have hsub : (Matrix.fromBlocks (topLeftBlock hsum A') (topRightBlock hsum A')
            (botLeftBlock hsum A') (botRightBlock hsum A')).map (GaloisRing.residue p 2 f) =
            (A'.map (GaloisRing.residue p 2 f)).submatrix e e := by
          ext i j
          have h1 := congrFun (congrFun (reindexBlocks_fromBlocks_eq hsum A') (e i)) (e j)
          rw [reindexBlocks_apply] at h1
          change GaloisRing.residue p 2 f _ = GaloisRing.residue p 2 f (A' (e i) (e j))
          simpa [e] using congrArg (GaloisRing.residue p 2 f) h1
        rw [hsub, rank_submatrix_equiv]
        have hP_u : IsUnit ((P : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)).map
            (GaloisRing.residue p 2 f)) :=
          (Matrix.GeneralLinearGroup.map (GaloisRing.residue p 2 f) P).isUnit
        have hQ_u : IsUnit ((Q : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)).map
            (GaloisRing.residue p 2 f)) :=
          (Matrix.GeneralLinearGroup.map (GaloisRing.residue p 2 f) Q).isUnit
        simp only [A', Matrix.map_mul]
        rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u),
          Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_u)]
        exact ha.symm
      have hsnf' := divided_schur_rank hf hirr hsum
        (topLeftBlock hsum A') (topRightBlock hsum A')
        (botLeftBlock hsum A') (botRightBlock hsum A') hB_ns hrank'
      have hb' := hb ha_pos ha_lt
      dsimp only at hsnf' hb'
      rw [reindexBlocks_fromBlocks_eq hsum A', ← hb'] at hsnf'
      have hsnfA := hsnf'.mul_equiv P⁻¹ Q⁻¹
      have hcancel :
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) * A' *
          ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) =
          A_ext := by
        have hPinv : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) *
            (P : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) = 1 := by exact_mod_cast Units.inv_mul P
        have hQinv : (Q : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) *
            ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) = 1 := by
          exact_mod_cast Units.mul_inv Q
        calc
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) * A' *
              ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _)
            = (((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) *
                (P : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))) * A_ext *
              ((Q : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) *
                ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _)) := by
              simp only [A', Matrix.mul_assoc]
          _ = A_ext := by rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
      rw [hcancel] at hsnfA
      exact hsnfA
  have ⟨h1, h2, h3⟩ := (snf_extend_scalars hf hd hA_snf).2 _ _ _ hout_ext
  simpa [h1, h2, h3] using hA_snf

end MainCorrectness

end Papers.arxiv_2607_05800
