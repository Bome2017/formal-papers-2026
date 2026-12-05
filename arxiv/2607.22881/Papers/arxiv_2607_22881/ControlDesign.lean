module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franthiescolly Vieira de Carvalho, Daniel
   Coutinho, Gustavo de Andrade, Christophe Prieur, Mohamed Maghenem, "H$_1$-ISS Analysis and
   Boundary Control Design for Coupled Linear ODEs and Hyperbolic PDEs", arXiv:2607.22881,
   https://arxiv.org/abs/2607.22881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22881.IssLyapunov

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Boundary Control Design (Section 5)

This module formalizes Section 5 (`sec:H1-cd`, Assumption **A2** and Theorem 2, `thm:h1-iss-bcd`)
of `arXiv:2607.22881` under standard Lean axioms. It provides:

1. Assumption **A2** (`HasDiagonalFilter`) and the LMI block matrices (`thm2PsiATilde`,
   repaired `thm2PsiBTilde`, literal printed `thm2PsiBTildeLiteral`, `thm2PsiCTilde`, `thm2LMI`,
   and `thm2LMILiteral`), together with the synthesized controller (`thm2ClosedLoop`) and
   Lyapunov functional (`thm2Lyapunov`).
2. Automatic positivity/invertibility extraction from the LMI (`thm2LMI_q1_pos`, `thm2LMI_q2_pos`,
   `thm2LMI_P3_posDef`, `thm2LMI_g_gt_half`) and the repaired Theorem 2 (`thm2_dissipation`,
   `thm2_h1_iss_bcd`), proving exponential `H₁`-ISS and forward invariance / global attractivity
   of the ultimate-bound region `ℛ = {V ≤ 1}`.
3. Hermiticity and quadratic-form expansion lemmas (`thm2LMI_isHermitian`,
   `thm2LMILiteral_isHermitian`, `thm2LMI_neg_quadForm`, `thm2LMILiteral_neg_quadForm`)
   used by `ControlDesignExamples.lean` for the literal-LMI counterexample and 2D non-vacuity
   witness.

## Source correspondence

Formalizes Section 5 (`sec:H1-cd`, Assumption **A2**, equations (42)–(55), Theorem 2
`thm:h1-iss-bcd`) of `main_-_H1_-_final_-_2column.tex`
(`arXiv:2607.22881`).

## Formalization Notes

In Theorem 2 (`thm:h1-iss-bcd`, lines 600–601), the printed block row `Ψ̃_b` drops `B_v G` from
block 4 (the `v` column) and misplaces `B_w G` in block 5 (the `w` column). Because the boundary
condition (2) depends on `B_v v(t)` and not `B_w w(t)`, the literal LMI fails to enforce
dissipation or forward invariance of `ℛ`, as disproved in `thm2_literal_lmi_counterexample`.
Restoring `B_v G + B_u K_p D_v` in block 4 and `0` in block 5 yields the repaired Theorem 2
(`thm2_h1_iss_bcd`).
-/

public section

namespace Papers.arxiv_2607_22881

open MeasureTheory Matrix

/-! ### 1. Assumption A2 and Block Matrices for Theorem 2 -/

/-- Assumption **A2** (Section 5): the disturbance filter matrices `M`, `B_w`, and `D_v` are
diagonal (with `n_η = n_v = n_w = n_u = n`). -/
def HasDiagonalFilter {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) : Prop :=
  (∃ d : Fin n → ℝ, sys.M = Matrix.diagonal d) ∧
  (∃ d : Fin n → ℝ, sys.B_w = Matrix.diagonal d) ∧
  (∃ d : Fin n → ℝ, sys.D_v = Matrix.diagonal d)

/-- Characterization of `HasDiagonalFilter`. -/
lemma hasDiagonalFilter_iff {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) :
    HasDiagonalFilter sys ↔
      (∃ d : Fin n → ℝ, sys.M = Matrix.diagonal d) ∧
      (∃ d : Fin n → ℝ, sys.B_w = Matrix.diagonal d) ∧
      (∃ d : Fin n → ℝ, sys.D_v = Matrix.diagonal d) := Iff.rfl

/-- Index type for the 7-block augmented vector
`φ = [∂_z ξ(t, 1), ξ(t, 1), η(t), v(t), w(t), η̇(t), ẏ(t)]` in Section 5. -/
abbrev IdxThm2 (n : ℕ) := Fin 7 × Fin n

/-- Outer index type for the Theorem 2 LMI (48). -/
abbrev OuterIdxThm2 (n : ℕ) := IdxThm2 n ⊕ (Fin n ⊕ Fin n)

/-- Block selector for the symmetric `7 × 7`-block matrix `Ψ̃_a` in Theorem 2. -/
noncomputable def thm2PsiABlock {n : ℕ}
    (sys : CoupledHyperbolicODE n n n n n) (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    Fin 7 → Fin 7 → Matrix (Fin n) (Fin n) ℝ :=
  let Q₁ := Matrix.diagonal q₁; let Q₂ := Matrix.diagonal q₂
  let G := Matrix.diagonal g; let ϑ := α + β / 2
  fun bi bj ↦ match bi, bj with
    | 0, 0 => Real.exp (-1) • (sys.Λ * (Q₂ - (2 : ℝ) • G))
    | 1, 1 => Real.exp (-1) • (sys.Λ * (Q₁ - (2 : ℝ) • G))
    | 2, 1 => S_p | 1, 2 => S_pᵀ | 2, 2 => he (R_p + ϑ • P₃)
    | 3, 2 => sys.D_v * S_pᵀ | 2, 3 => (sys.D_v * S_pᵀ)ᵀ
    | 3, 3 => he (P_p * sys.M + ϑ • P_p)
    | 4, 3 => sys.B_w * P_p | 3, 4 => (sys.B_w * P_p)ᵀ
    | 4, 4 => β • ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • G)
    | 5, 1 => S_p | 1, 5 => S_pᵀ | 5, 2 => R_p | 2, 5 => R_pᵀ
    | 5, 3 => S_p * sys.D_v | 3, 5 => (S_p * sys.D_v)ᵀ | 5, 5 => (-2 : ℝ) • P₃
    | 6, 0 => -(L_p * sys.Λ) | 0, 6 => (-(L_p * sys.Λ))ᵀ
    | 6, 3 => L_p * sys.D_v * sys.M | 3, 6 => (L_p * sys.D_v * sys.M)ᵀ
    | 6, 4 => L_p * sys.D_v * sys.B_w | 4, 6 => (L_p * sys.D_v * sys.B_w)ᵀ
    | 6, 6 => -he L_p | _, _ => 0

/-- Unfolding lemma for `thm2PsiABlock`. -/
lemma thm2PsiABlock_def {n : ℕ}
    (sys : CoupledHyperbolicODE n n n n n) (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    thm2PsiABlock sys q₁ q₂ g P₃ P_p R_p S_p L_p α β =
      let Q₁ := Matrix.diagonal q₁; let Q₂ := Matrix.diagonal q₂
      let G := Matrix.diagonal g; let ϑ := α + β / 2
      fun bi bj ↦ match bi, bj with
        | 0, 0 => Real.exp (-1) • (sys.Λ * (Q₂ - (2 : ℝ) • G))
        | 1, 1 => Real.exp (-1) • (sys.Λ * (Q₁ - (2 : ℝ) • G))
        | 2, 1 => S_p | 1, 2 => S_pᵀ | 2, 2 => he (R_p + ϑ • P₃)
        | 3, 2 => sys.D_v * S_pᵀ | 2, 3 => (sys.D_v * S_pᵀ)ᵀ
        | 3, 3 => he (P_p * sys.M + ϑ • P_p)
        | 4, 3 => sys.B_w * P_p | 3, 4 => (sys.B_w * P_p)ᵀ
        | 4, 4 => β • ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • G)
        | 5, 1 => S_p | 1, 5 => S_pᵀ | 5, 2 => R_p | 2, 5 => R_pᵀ
        | 5, 3 => S_p * sys.D_v | 3, 5 => (S_p * sys.D_v)ᵀ | 5, 5 => (-2 : ℝ) • P₃
        | 6, 0 => -(L_p * sys.Λ) | 0, 6 => (-(L_p * sys.Λ))ᵀ
        | 6, 3 => L_p * sys.D_v * sys.M | 3, 6 => (L_p * sys.D_v * sys.M)ᵀ
        | 6, 4 => L_p * sys.D_v * sys.B_w | 4, 6 => (L_p * sys.D_v * sys.B_w)ᵀ
        | 6, 6 => -he L_p | _, _ => 0 := by rfl

/-- The symmetric `7 × 7`-block matrix `Ψ̃_a` of Theorem 2 (`eqn:thm3-not-2`). -/
noncomputable def thm2PsiATilde {n : ℕ}
    (sys : CoupledHyperbolicODE n n n n n) (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    Matrix (IdxThm2 n) (IdxThm2 n) ℝ :=
  Matrix.of fun r c ↦ thm2PsiABlock sys q₁ q₂ g P₃ P_p R_p S_p L_p α β r.1 c.1 r.2 c.2

/-- Unfolding lemma for `thm2PsiATilde`. -/
lemma thm2PsiATilde_def {n : ℕ}
    (sys : CoupledHyperbolicODE n n n n n) (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β =
      Matrix.of fun r c ↦
        thm2PsiABlock sys q₁ q₂ g P₃ P_p R_p S_p L_p α β r.1 c.1 r.2 c.2 := by rfl

/-- Repaired block row `Ψ̃_b` of Theorem 2, restoring `B_v G` in block 3 (`v`) and `0` in
block 4 (`w`): `Λ * [0, H G + B_u K_p, B_u K₁, B_v G + B_u K_p D_v, 0, 0, 0]`. -/
def thm2PsiBTilde {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (IdxThm2 n) ℝ :=
  let G := Matrix.diagonal g
  Matrix.of fun i c ↦ match c.1 with
    | 1 => (sys.Λ * (sys.H * G + sys.B_u * K_p)) i c.2
    | 2 => (sys.Λ * (sys.B_u * K₁)) i c.2
    | 3 => (sys.Λ * (sys.B_v * G + sys.B_u * K_p * sys.D_v)) i c.2
    | _ => 0

/-- Unfolding lemma for `thm2PsiBTilde`. -/
lemma thm2PsiBTilde_def {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) :
    thm2PsiBTilde sys g K₁ K_p =
      let G := Matrix.diagonal g
      Matrix.of fun i c ↦ match c.1 with
        | 1 => (sys.Λ * (sys.H * G + sys.B_u * K_p)) i c.2
        | 2 => (sys.Λ * (sys.B_u * K₁)) i c.2
        | 3 => (sys.Λ * (sys.B_v * G + sys.B_u * K_p * sys.D_v)) i c.2
        | _ => 0 := by rfl

/-- Literal printed block row `Ψ̃_b` of Theorem 2 (lines 600–601):
`Λ * [0, H G + B_u K_p, B_u K₁, B_u K_p D_v, B_w G, 0, 0]`. -/
def thm2PsiBTildeLiteral {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (IdxThm2 n) ℝ :=
  let G := Matrix.diagonal g
  Matrix.of fun i c ↦ match c.1 with
    | 1 => (sys.Λ * (sys.H * G + sys.B_u * K_p)) i c.2
    | 2 => (sys.Λ * (sys.B_u * K₁)) i c.2
    | 3 => (sys.Λ * (sys.B_u * K_p * sys.D_v)) i c.2
    | 4 => (sys.Λ * (sys.B_w * G)) i c.2
    | _ => 0

/-- Unfolding lemma for `thm2PsiBTildeLiteral`. -/
lemma thm2PsiBTildeLiteral_def {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) :
    thm2PsiBTildeLiteral sys g K₁ K_p =
      let G := Matrix.diagonal g
      Matrix.of fun i c ↦ match c.1 with
        | 1 => (sys.Λ * (sys.H * G + sys.B_u * K_p)) i c.2
        | 2 => (sys.Λ * (sys.B_u * K₁)) i c.2
        | 3 => (sys.Λ * (sys.B_u * K_p * sys.D_v)) i c.2
        | 4 => (sys.Λ * (sys.B_w * G)) i c.2
        | _ => 0 := by rfl

/-- Block row `Ψ̃_c` of Theorem 2 (lines 602–603):
`[H Λ G, 0, 0, -B_v M G, -B_v B_w G, -B_u K₁, -B_u K_p]`. -/
def thm2PsiCTilde {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (IdxThm2 n) ℝ :=
  let G := Matrix.diagonal g
  Matrix.of fun i c ↦ match c.1 with
    | 0 => (sys.H * sys.Λ * G) i c.2
    | 3 => (-(sys.B_v * sys.M * G)) i c.2
    | 4 => (-(sys.B_v * sys.B_w * G)) i c.2
    | 5 => (-(sys.B_u * K₁)) i c.2
    | 6 => (-(sys.B_u * K_p)) i c.2
    | _ => 0

/-- Unfolding lemma for `thm2PsiCTilde`. -/
lemma thm2PsiCTilde_def {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) :
    thm2PsiCTilde sys g K₁ K_p =
      let G := Matrix.diagonal g
      Matrix.of fun i c ↦ match c.1 with
        | 0 => (sys.H * sys.Λ * G) i c.2
        | 3 => (-(sys.B_v * sys.M * G)) i c.2
        | 4 => (-(sys.B_v * sys.B_w * G)) i c.2
        | 5 => (-(sys.B_u * K₁)) i c.2
        | 6 => (-(sys.B_u * K_p)) i c.2
        | _ => 0 := by rfl

private def stackRows {n : ℕ} (B C : Matrix (Fin n) (IdxThm2 n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (IdxThm2 n) ℝ :=
  Matrix.of fun r c ↦ Sum.elim (fun i ↦ B i c) (fun i ↦ C i c) r

/-- Repaired Theorem 2 LMI matrix (48):
`[[Ψ̃_a, Ψ̃_bᵀ, Ψ̃_cᵀ], [Ψ̃_b, -Q₁ Λ, 0], [Ψ̃_c, 0, -Q₂ Λ]]`. -/
noncomputable def thm2LMI {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    Matrix (OuterIdxThm2 n) (OuterIdxThm2 n) ℝ :=
  let BC := stackRows (thm2PsiBTilde sys g K₁ K_p) (thm2PsiCTilde sys g K₁ K_p)
  Matrix.fromBlocks (thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β) BCᵀ BC
    (Matrix.fromBlocks (-(Matrix.diagonal q₁ * sys.Λ)) 0 0 (-(Matrix.diagonal q₂ * sys.Λ)))

/-- Unfolding lemma for `thm2LMI`. -/
lemma thm2LMI_def {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β =
      Matrix.fromBlocks (thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β)
        (Matrix.of fun r c ↦
          Sum.elim (fun i ↦ thm2PsiBTilde sys g K₁ K_p i c)
            (fun i ↦ thm2PsiCTilde sys g K₁ K_p i c) r)ᵀ
        (Matrix.of fun r c ↦
          Sum.elim (fun i ↦ thm2PsiBTilde sys g K₁ K_p i c)
            (fun i ↦ thm2PsiCTilde sys g K₁ K_p i c) r)
        (Matrix.fromBlocks
          (-(Matrix.diagonal q₁ * sys.Λ)) 0 0 (-(Matrix.diagonal q₂ * sys.Λ))) := by rfl

/-- Literal printed Theorem 2 LMI matrix using `thm2PsiBTildeLiteral`. -/
noncomputable def thm2LMILiteral {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    Matrix (OuterIdxThm2 n) (OuterIdxThm2 n) ℝ :=
  let BC := stackRows (thm2PsiBTildeLiteral sys g K₁ K_p) (thm2PsiCTilde sys g K₁ K_p)
  Matrix.fromBlocks (thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β) BCᵀ BC
    (Matrix.fromBlocks (-(Matrix.diagonal q₁ * sys.Λ)) 0 0 (-(Matrix.diagonal q₂ * sys.Λ)))

/-- Unfolding lemma for `thm2LMILiteral`. -/
lemma thm2LMILiteral_def {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ) :
    thm2LMILiteral sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β =
      Matrix.fromBlocks (thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β)
        (Matrix.of fun r c ↦
          Sum.elim (fun i ↦ thm2PsiBTildeLiteral sys g K₁ K_p i c)
            (fun i ↦ thm2PsiCTilde sys g K₁ K_p i c) r)ᵀ
        (Matrix.of fun r c ↦
          Sum.elim (fun i ↦ thm2PsiBTildeLiteral sys g K₁ K_p i c)
            (fun i ↦ thm2PsiCTilde sys g K₁ K_p i c) r)
        (Matrix.fromBlocks
          (-(Matrix.diagonal q₁ * sys.Λ)) 0 0 (-(Matrix.diagonal q₂ * sys.Λ))) := by rfl

/-- Closed-loop system synthesized by Theorem 2 (line 622):
`K_1 = K₁`, `K_2 = K_p G⁻¹`, `R = P₃⁻¹ R_p`, `S = P₃⁻¹ S_p G⁻¹`. -/
noncomputable def thm2ClosedLoop {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (P₃ K₁ K_p R_p S_p : Matrix (Fin n) (Fin n) ℝ) : CoupledHyperbolicODE n n n n n where
  lam := sys.lam
  lam_pos := sys.lam_pos
  H := sys.H
  B_u := sys.B_u
  B_v := sys.B_v
  M := sys.M
  B_w := sys.B_w
  D_v := sys.D_v
  K_1 := K₁
  K_2 := K_p * Matrix.diagonal (fun i ↦ (g i)⁻¹)
  R := P₃⁻¹ * R_p
  S := P₃⁻¹ * S_p * Matrix.diagonal (fun i ↦ (g i)⁻¹)

/-- Unfolding lemma for `thm2ClosedLoop`. -/
lemma thm2ClosedLoop_def {n : ℕ} (sys : CoupledHyperbolicODE n n n n n) (g : Fin n → ℝ)
    (P₃ K₁ K_p R_p S_p : Matrix (Fin n) (Fin n) ℝ) :
    thm2ClosedLoop sys g P₃ K₁ K_p R_p S_p =
      { lam := sys.lam, lam_pos := sys.lam_pos, H := sys.H, B_u := sys.B_u, B_v := sys.B_v,
        M := sys.M, B_w := sys.B_w, D_v := sys.D_v, K_1 := K₁,
        K_2 := K_p * Matrix.diagonal (fun i ↦ (g i)⁻¹), R := P₃⁻¹ * R_p,
        S := P₃⁻¹ * S_p * Matrix.diagonal (fun i ↦ (g i)⁻¹) } := by rfl

/-- Quadratic Lyapunov functional associated with Theorem 2 (line 626):
`P₁ = Q₁⁻¹`, `P₂ = Q₂⁻¹`, `P₃`, `P₄ = G⁻¹ P_p G⁻¹`, `μ₁ = μ₂ = 1`. -/
noncomputable def thm2Lyapunov {n : ℕ} (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p : Matrix (Fin n) (Fin n) ℝ) :
    (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
  let GInv := Matrix.diagonal (fun i ↦ (g i)⁻¹)
  quadraticLyapunov 1 1 (fun i ↦ (q₁ i)⁻¹) (fun i ↦ (q₂ i)⁻¹) P₃ (GInv * P_p * GInv)

/-- Unfolding lemma for `thm2Lyapunov`. -/
lemma thm2Lyapunov_def {n : ℕ} (q₁ q₂ g : Fin n → ℝ) (P₃ P_p : Matrix (Fin n) (Fin n) ℝ) :
    thm2Lyapunov q₁ q₂ g P₃ P_p =
      let GInv := Matrix.diagonal (fun i ↦ (g i)⁻¹)
      quadraticLyapunov 1 1 (fun i ↦ (q₁ i)⁻¹) (fun i ↦ (q₂ i)⁻¹) P₃ (GInv * P_p * GInv) := by
  rfl

/-! ### 2. Automatic Positivity Extraction and Repaired Theorem 2 -/

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_neg_quadForm {n : ℕ}
    (A : Matrix (IdxThm2 n) (IdxThm2 n) ℝ) (B C : Matrix (Fin n) (IdxThm2 n) ℝ)
    (D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) (x : IdxThm2 n → ℝ) (y₁ y₂ : Fin n → ℝ) :
    let BC := stackRows B C
    let M := Matrix.fromBlocks A BCᵀ BC (Matrix.fromBlocks D₁ 0 0 D₂)
    Sum.elim x (Sum.elim y₁ y₂) ⬝ᵥ (-M) *ᵥ Sum.elim x (Sum.elim y₁ y₂) =
      -(x ⬝ᵥ A *ᵥ x + 2 * (y₁ ⬝ᵥ B *ᵥ x) + 2 * (y₂ ⬝ᵥ C *ᵥ x) +
        y₁ ⬝ᵥ D₁ *ᵥ y₁ + y₂ ⬝ᵥ D₂ *ᵥ y₂) := by
  intro BC M
  have hBC_mv : BC *ᵥ x = Sum.elim (B *ᵥ x) (C *ᵥ x) := by
    ext r; cases r <;> simp [BC, stackRows, Matrix.mulVec, dotProduct]
  have hBCt : x ⬝ᵥ BCᵀ *ᵥ Sum.elim y₁ y₂ = Sum.elim y₁ y₂ ⬝ᵥ BC *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hD : Sum.elim y₁ y₂ ⬝ᵥ Matrix.fromBlocks D₁ 0 0 D₂ *ᵥ Sum.elim y₁ y₂ =
      y₁ ⬝ᵥ D₁ *ᵥ y₁ + y₂ ⬝ᵥ D₂ *ᵥ y₂ := by
    rw [Matrix.fromBlocks_mulVec]
    simp
  have hM : Sum.elim x (Sum.elim y₁ y₂) ⬝ᵥ M *ᵥ Sum.elim x (Sum.elim y₁ y₂) =
      x ⬝ᵥ A *ᵥ x + 2 * (y₁ ⬝ᵥ B *ᵥ x) + 2 * (y₂ ⬝ᵥ C *ᵥ x) +
        y₁ ⬝ᵥ D₁ *ᵥ y₁ + y₂ ⬝ᵥ D₂ *ᵥ y₂ := by
    dsimp only [M]
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct, dotProduct_add,
      hBCt, hBC_mv, hD]
    ring
  rw [Matrix.neg_mulVec, dotProduct_neg, hM]

/-- Quadratic-form expansion of `thm2PsiATilde` on a 7-block vector `x`. -/
lemma thm2PsiATilde_quadForm {n : ℕ}
    (sys : CoupledHyperbolicODE n n n n n) (q₁ q₂ g : Fin n → ℝ)
    (P₃ P_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ)
    (x : Fin 7 → Fin n → ℝ) :
    let xFlat : IdxThm2 n → ℝ := fun p ↦ x p.1 p.2
    let Q₁ := Matrix.diagonal q₁; let Q₂ := Matrix.diagonal q₂
    let G := Matrix.diagonal g; let ϑ := α + β / 2
    xFlat ⬝ᵥ thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β *ᵥ xFlat =
      Real.exp (-1) * (x 0 ⬝ᵥ (sys.Λ * (Q₂ - (2 : ℝ) • G)) *ᵥ x 0) +
      Real.exp (-1) * (x 1 ⬝ᵥ (sys.Λ * (Q₁ - (2 : ℝ) • G)) *ᵥ x 1) +
      2 * (x 2 ⬝ᵥ S_p *ᵥ x 1) + x 2 ⬝ᵥ he (R_p + ϑ • P₃) *ᵥ x 2 +
      2 * (x 3 ⬝ᵥ (sys.D_v * S_pᵀ) *ᵥ x 2) + x 3 ⬝ᵥ he (P_p * sys.M + ϑ • P_p) *ᵥ x 3 +
      2 * (x 4 ⬝ᵥ (sys.B_w * P_p) *ᵥ x 3) +
      β * (x 4 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • G) *ᵥ x 4) +
      2 * (x 5 ⬝ᵥ S_p *ᵥ x 1) + 2 * (x 5 ⬝ᵥ R_p *ᵥ x 2) +
      2 * (x 5 ⬝ᵥ (S_p * sys.D_v) *ᵥ x 3) + (-2 : ℝ) * (x 5 ⬝ᵥ P₃ *ᵥ x 5) +
      2 * (x 6 ⬝ᵥ (-(L_p * sys.Λ)) *ᵥ x 0) + 2 * (x 6 ⬝ᵥ (L_p * sys.D_v * sys.M) *ᵥ x 3) +
      2 * (x 6 ⬝ᵥ (L_p * sys.D_v * sys.B_w) *ᵥ x 4) + -(x 6 ⬝ᵥ he L_p *ᵥ x 6) := by
  intro xFlat Q₁ Q₂ G ϑ
  have hsum : xFlat ⬝ᵥ thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β *ᵥ xFlat =
      ∑ bi : Fin 7, ∑ bj : Fin 7,
        x bi ⬝ᵥ thm2PsiABlock sys q₁ q₂ g P₃ P_p R_p S_p L_p α β bi bj *ᵥ x bj := by
    simp only [dotProduct, Matrix.mulVec, thm2PsiATilde, Matrix.of_apply, xFlat]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bi _ ↦ ?_
    trans ∑ i : Fin n, ∑ bj : Fin 7, x bi i *
        ∑ j : Fin n, thm2PsiABlock sys q₁ q₂ g P₃ P_p R_p S_p L_p α β bi bj i j * x bj j
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
    · rw [Finset.sum_comm]
  have htr : ∀ (W : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
      u ⬝ᵥ Wᵀ *ᵥ v = v ⬝ᵥ W *ᵥ u := fun W u v ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hsum]
  simp only [Fin.sum_univ_seven, Fin.isValue, thm2PsiABlock, Matrix.zero_mulVec, dotProduct_zero,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg, htr,
    add_zero, zero_add]
  ring

/-- Action of the repaired block row `thm2PsiBTilde` on a 7-block vector `x`. -/
lemma thm2PsiBTilde_mulVec {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (g : Fin n → ℝ) (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) (x : Fin 7 → Fin n → ℝ) :
    thm2PsiBTilde sys g K₁ K_p *ᵥ (fun p : IdxThm2 n ↦ x p.1 p.2) =
      (sys.Λ * (sys.H * Matrix.diagonal g + sys.B_u * K_p)) *ᵥ x 1 +
      (sys.Λ * (sys.B_u * K₁)) *ᵥ x 2 +
      (sys.Λ * (sys.B_v * Matrix.diagonal g + sys.B_u * K_p * sys.D_v)) *ᵥ x 3 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, thm2PsiBTilde, Matrix.of_apply, Pi.add_apply]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_seven, Fin.isValue]

/-- Action of the literal printed block row `thm2PsiBTildeLiteral` on a 7-block vector `x`. -/
lemma thm2PsiBTildeLiteral_mulVec {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (g : Fin n → ℝ) (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) (x : Fin 7 → Fin n → ℝ) :
    thm2PsiBTildeLiteral sys g K₁ K_p *ᵥ (fun p : IdxThm2 n ↦ x p.1 p.2) =
      (sys.Λ * (sys.H * Matrix.diagonal g + sys.B_u * K_p)) *ᵥ x 1 +
      (sys.Λ * (sys.B_u * K₁)) *ᵥ x 2 +
      (sys.Λ * (sys.B_u * K_p * sys.D_v)) *ᵥ x 3 +
      (sys.Λ * (sys.B_w * Matrix.diagonal g)) *ᵥ x 4 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, thm2PsiBTildeLiteral, Matrix.of_apply, Pi.add_apply]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_seven, Fin.isValue]

/-- Action of the block row `thm2PsiCTilde` on a 7-block vector `x`. -/
lemma thm2PsiCTilde_mulVec {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (g : Fin n → ℝ) (K₁ K_p : Matrix (Fin n) (Fin n) ℝ) (x : Fin 7 → Fin n → ℝ) :
    thm2PsiCTilde sys g K₁ K_p *ᵥ (fun p : IdxThm2 n ↦ x p.1 p.2) =
      (sys.H * sys.Λ * Matrix.diagonal g) *ᵥ x 0 +
      (-(sys.B_v * sys.M * Matrix.diagonal g)) *ᵥ x 3 +
      (-(sys.B_v * sys.B_w * Matrix.diagonal g)) *ᵥ x 4 +
      (-(sys.B_u * K₁)) *ᵥ x 5 + (-(sys.B_u * K_p)) *ᵥ x 6 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, thm2PsiCTilde, Matrix.of_apply, Pi.add_apply]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_seven, Fin.isValue]

/-- Positive definiteness of `-(thm2LMI ...)` implies strict positivity of `q₁`. -/
theorem thm2LMI_q1_pos {n : ℕ} {sys : CoupledHyperbolicODE n n n n n} {q₁ q₂ g : Fin n → ℝ}
    {P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hLMI : (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef) :
    ∀ i, 0 < q₁ i := by
  intro i
  let ei : Fin n → ℝ := Pi.single i 1
  let v : OuterIdxThm2 n → ℝ := Sum.elim 0 (Sum.elim ei 0)
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrFun h (Sum.inr (Sum.inl i)); simp [v, ei] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hLMI).2 hv_ne
  simp only [star_trivial] at hpos
  have hq : v ⬝ᵥ (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)) *ᵥ v =
      q₁ i * sys.lam i := by
    dsimp only [v, thm2LMI]
    rw [fromBlocks_neg_quadForm]
    simp [ei, CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
      dotProduct, Pi.single_apply]
  rw [hq] at hpos
  exact pos_of_mul_pos_left hpos (le_of_lt (sys.lam_pos i))

/-- Positive definiteness of `-(thm2LMI ...)` implies strict positivity of `q₂`. -/
theorem thm2LMI_q2_pos {n : ℕ} {sys : CoupledHyperbolicODE n n n n n} {q₁ q₂ g : Fin n → ℝ}
    {P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hLMI : (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef) :
    ∀ i, 0 < q₂ i := by
  intro i
  let ei : Fin n → ℝ := Pi.single i 1
  let v : OuterIdxThm2 n → ℝ := Sum.elim 0 (Sum.elim 0 ei)
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrFun h (Sum.inr (Sum.inr i)); simp [v, ei] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hLMI).2 hv_ne
  simp only [star_trivial] at hpos
  have hq : v ⬝ᵥ (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)) *ᵥ v =
      q₂ i * sys.lam i := by
    dsimp only [v, thm2LMI]
    rw [fromBlocks_neg_quadForm]
    simp [ei, CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
      dotProduct, Pi.single_apply]
  rw [hq] at hpos
  exact pos_of_mul_pos_left hpos (le_of_lt (sys.lam_pos i))

/-- Positive definiteness of `-(thm2LMI ...)` implies `P₃.PosDef`. -/
theorem thm2LMI_P3_posDef {n : ℕ} {sys : CoupledHyperbolicODE n n n n n} {q₁ q₂ g : Fin n → ℝ}
    {P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hLMI : (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef) :
    P₃.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext i j
    have hij := congrFun (congrFun hLMI.isHermitian (Sum.inl (5, i))) (Sum.inl (5, j))
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply, thm2LMI,
      Matrix.fromBlocks_apply₁₁, thm2PsiATilde, Matrix.of_apply, thm2PsiABlock,
      Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  · let x : Fin 7 → Fin n → ℝ := fun b ↦ if b = 5 then u else 0
    let v : OuterIdxThm2 n → ℝ := Sum.elim (fun p ↦ x p.1 p.2) (Sum.elim 0 0)
    have hv_ne : v ≠ 0 := fun h ↦ hu (by
      ext i; simpa [v, x] using congrFun h (Sum.inl (5, i)))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hLMI).2 hv_ne
    simp only [star_trivial] at hpos ⊢
    have hq : v ⬝ᵥ (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)) *ᵥ v =
        2 * (u ⬝ᵥ P₃ *ᵥ u) := by
      dsimp only [v, thm2LMI]
      rw [fromBlocks_neg_quadForm, thm2PsiATilde_quadForm]
      simp [x]
    linarith

/-- Positive definiteness of `-(thm2LMI ...)` with `0 < β` implies `1 / 2 < g i` for every `i`,
hence `0 < g i` and `G = diag(g)` is positive definite and invertible. -/
theorem thm2LMI_g_gt_half {n : ℕ} {sys : CoupledHyperbolicODE n n n n n} {q₁ q₂ g : Fin n → ℝ}
    {P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ} (hβ : 0 < β)
    (hLMI : (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef) :
    ∀ i, (1 : ℝ) / 2 < g i := by
  intro i
  let ei : Fin n → ℝ := Pi.single i 1
  let x : Fin 7 → Fin n → ℝ := fun b ↦ if b = 4 then ei else 0
  let v : OuterIdxThm2 n → ℝ := Sum.elim (fun p ↦ x p.1 p.2) (Sum.elim 0 0)
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrFun h (Sum.inl (4, i)); simp [v, x, ei] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hLMI).2 hv_ne
  simp only [star_trivial] at hpos
  have hq : v ⬝ᵥ (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)) *ᵥ v =
      β * (2 * g i - 1) := by
    dsimp only [v, thm2LMI]
    rw [fromBlocks_neg_quadForm, thm2PsiATilde_quadForm]
    simp only [x, Fin.isValue, show (0 : Fin 7) ≠ 4 by decide, show (1 : Fin 7) ≠ 4 by decide,
      show (2 : Fin 7) ≠ 4 by decide, show (3 : Fin 7) ≠ 4 by decide,
      show (5 : Fin 7) ≠ 4 by decide, show (6 : Fin 7) ≠ 4 by decide, ↓reduceIte,
      Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct, ei]
    simp [Pi.single_apply]
    ring
  rw [hq] at hpos
  have h2g : 0 < 2 * g i - 1 := pos_of_mul_pos_right hpos (le_of_lt hβ)
  linarith

private lemma posDef_isUnit_det {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    IsUnit P.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv, hPv⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hv
  rw [hPv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Positive definiteness of `P₄ = G⁻¹ P_p G⁻¹` whenever `P_p.PosDef` and `∀ i, g i ≠ 0`. -/
theorem thm2_P4_posDef {n : ℕ} {g : Fin n → ℝ} (hg : ∀ i, g i ≠ 0)
    {P_p : Matrix (Fin n) (Fin n) ℝ} (hPp : P_p.PosDef) :
    let GInv := Matrix.diagonal (fun i ↦ (g i)⁻¹)
    (GInv * P_p * GInv).PosDef := by
  intro GInv
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hGt : GInvᵀ = GInv := Matrix.diagonal_transpose _
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hGh : GInv.IsHermitian := by
      ext i j; by_cases h : i = j
      · subst h; simp [GInv]
      · simp [GInv, h, Ne.symm h]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hGh, hPp.isHermitian, Matrix.mul_assoc]
  · have hGx_ne : GInv *ᵥ x ≠ 0 := fun h0 ↦ hx (by
      ext i
      have hi := congrFun h0 i
      simp only [GInv, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (hg i)))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPp).2 hGx_ne
    simp only [star_trivial] at hpos ⊢
    have heq : x ⬝ᵥ (GInv * P_p * GInv) *ᵥ x = (GInv *ᵥ x) ⬝ᵥ P_p *ᵥ (GInv *ᵥ x) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hGt, ← Matrix.mulVec_mulVec]
    rwa [heq]

private lemma mulVec_dotProduct_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ B *ᵥ v = u ⬝ᵥ (Aᵀ * B) *ᵥ v := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, dotProduct_comm]

private lemma diag_comm {n : ℕ} (a b : Fin n → ℝ) :
    Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal b * Matrix.diagonal a := by
  simp only [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring

private lemma diag_mul_diag_inv {n : ℕ} {g : Fin n → ℝ} (hg : ∀ i, g i ≠ 0) :
    Matrix.diagonal g * Matrix.diagonal (fun i ↦ (g i)⁻¹) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (hg i)]
  · simp [h]

private lemma diag_quad_ineq {n : ℕ} {q g lam : Fin n → ℝ}
    (hq : ∀ i, 0 < q i) (hg : ∀ i, g i ≠ 0) (hlam : ∀ i, 0 < lam i) (u : Fin n → ℝ) :
    -(u ⬝ᵥ (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (q i)⁻¹)) *ᵥ u) ≤
      (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) ⬝ᵥ
        (Matrix.diagonal lam * (Matrix.diagonal q - (2 : ℝ) • Matrix.diagonal g)) *ᵥ
        (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) := by
  have h1 : (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) ⬝ᵥ
      (Matrix.diagonal lam * (Matrix.diagonal q - (2 : ℝ) • Matrix.diagonal g)) *ᵥ
      (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) =
      ∑ i : Fin n, lam i * (q i - 2 * g i) * ((g i)⁻¹ * u i) ^ 2 := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, dotProduct, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : -(u ⬝ᵥ (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (q i)⁻¹)) *ᵥ u) =
      ∑ i : Fin n, -(lam i * (q i)⁻¹ * u i ^ 2) := by
    simp only [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, dotProduct,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hqi := hq i; have hgi := hg i; have hli := hlam i
  have hscalar : -(g i ^ 2 / q i) ≤ q i - 2 * g i := by
    have hsq : 0 ≤ (q i - g i) ^ 2 / q i := div_nonneg (sq_nonneg _) (le_of_lt hqi)
    have : q i - 2 * g i - (-(g i ^ 2 / q i)) = (q i - g i) ^ 2 / q i := by
      field_simp [ne_of_gt hqi]; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hscalar
    (mul_nonneg (le_of_lt hli) (sq_nonneg ((g i)⁻¹ * u i)))
  have hlhs : -(g i ^ 2 / q i) * (lam i * ((g i)⁻¹ * u i) ^ 2) = -(lam i * (q i)⁻¹ * u i ^ 2) := by
    field_simp [hgi, ne_of_gt hqi]
  rw [hlhs] at hmul; linarith

private lemma diag_quad_ineq_one {n : ℕ} {g : Fin n → ℝ} (hg : ∀ i, g i ≠ 0) (u : Fin n → ℝ) :
    -(u ⬝ᵥ u) ≤ (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) ⬝ᵥ
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • Matrix.diagonal g) *ᵥ
      (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) := by
  have h1 : (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) ⬝ᵥ
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • Matrix.diagonal g) *ᵥ
      (Matrix.diagonal (fun i ↦ (g i)⁻¹) *ᵥ u) =
      ∑ i : Fin n, (1 - 2 * g i) * ((g i)⁻¹ * u i) ^ 2 := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_diagonal, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : -(u ⬝ᵥ u) = ∑ i : Fin n, -(u i ^ 2) := by
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hgi := hg i
  have hscalar : -(g i ^ 2) ≤ 1 - 2 * g i := by nlinarith [sq_nonneg (1 - g i)]
  have hmul := mul_le_mul_of_nonneg_right hscalar (sq_nonneg ((g i)⁻¹ * u i))
  have hlhs : -(g i ^ 2) * ((g i)⁻¹ * u i) ^ 2 = -(u i ^ 2) := by field_simp [hgi]
  rwa [hlhs] at hmul

private lemma continuousOn_sum_fin' {k : ℕ} {f : Fin k → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i : Fin k, f i x) s := by
  classical
  have h : ∀ t : Finset (Fin k), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := fun t ↦
    Finset.induction_on t (by simpa using continuousOn_const) fun a t' ha ih ↦
      ((hf a).add ih).congr fun x _ ↦ by simp [Finset.sum_insert ha]
  exact h Finset.univ

private lemma integral_dissipation_bound {n : ℕ} {lam p : Fin n → ℝ} {γ : ℝ}
    (hspeed : ∀ i, γ ≤ lam i) (hp : ∀ i, 0 < p i)
    {u : ℝ → Fin n → ℝ} (hu : ContinuousOn u (Set.Icc 0 1)) :
    γ * (∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal p *ᵥ u z)) -
      (∫ z in (0 : ℝ)..1,
        Real.exp (-1 * z) * (u z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u z)) ≤ 0 := by
  have hc : ∀ w : Fin n → ℝ, ContinuousOn
      (fun z ↦ Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal w *ᵥ u z)) (Set.Icc 0 1) := fun w ↦ by
    refine ContinuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
    have hcomp : ∀ i : Fin n, ContinuousOn (fun z ↦ u z i * (w i * u z i)) (Set.Icc 0 1) :=
      fun i ↦ ((continuous_apply i).comp_continuousOn hu).mul
        (continuousOn_const.mul ((continuous_apply i).comp_continuousOn hu))
    simpa [dotProduct, Matrix.mulVec_diagonal] using continuousOn_sum_fin' hcomp
  have hi1 : IntervalIntegrable
      (fun z ↦ Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal p *ᵥ u z)) volume 0 1 :=
    ((hc p).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun z ↦ Real.exp (-1 * z) * (u z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u z))
      volume 0 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    exact ((hc _).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  have hmono := intervalIntegral.integral_mono_on zero_le_one (hi1.const_mul γ) hi2 fun z _ ↦ by
    rw [← mul_assoc, mul_comm γ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
    simp only [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpu : 0 ≤ p i * (u z i * u z i) := mul_nonneg (le_of_lt (hp i)) (mul_self_nonneg _)
    have hli := hspeed i
    nlinarith
  linarith

private lemma schur_diag_term {n : ℕ} {q lam : Fin n → ℝ} (hq : ∀ i, 0 < q i) (u : Fin n → ℝ) :
    let P := Matrix.diagonal (fun i ↦ (q i)⁻¹)
    let Λ := Matrix.diagonal lam
    2 * ((P *ᵥ u) ⬝ᵥ Λ *ᵥ u) + (P *ᵥ u) ⬝ᵥ (-(Matrix.diagonal q * Λ)) *ᵥ (P *ᵥ u) =
      u ⬝ᵥ (Λ * P) *ᵥ u := by
  intro P Λ
  simp only [P, Λ, Matrix.neg_mulVec, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
    dotProduct, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqi : q i ≠ 0 := ne_of_gt (hq i)
  field_simp [hqi]; ring

/-- Repaired Theorem 2 dissipation inequality (13): under Assumption **A2**, `2α + β ≤ e⁻¹ λ_i`,
`P_p > 0`, and the repaired LMI (48), the synthesized closed-loop system satisfies
`V̇(t) + (2α + β) V(t) ≤ β w(t)ᵀ w(t)` along every classical trajectory. -/
theorem thm2_dissipation {n : ℕ} {sys : CoupledHyperbolicODE n n n n n}
    (hA2 : HasDiagonalFilter sys) {q₁ q₂ g : Fin n → ℝ}
    {P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hβ : 0 < β) (hspeed : ∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i)
    (hPp : P_p.PosDef)
    (hLMI : (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef) :
    let sysCL := thm2ClosedLoop sys g P₃ K₁ K_p R_p S_p
    let V := thm2Lyapunov q₁ q₂ g P₃ P_p
    ∀ tr : ClassicalTrajectory sysCL, ∀ t > 0, ∃ dV,
      HasDerivAt (fun s ↦ V (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s)) dV t ∧
      dV + (2 * α + β) * V (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤ β * (tr.w t ⬝ᵥ tr.w t) := by
  intro sysCL V tr t ht
  rcases hA2 with ⟨⟨mDiag, hM⟩, ⟨bwDiag, hBw⟩, ⟨dvDiag, hDv⟩⟩
  have hq₁ := thm2LMI_q1_pos hLMI
  have hq₂ := thm2LMI_q2_pos hLMI
  have hP₃ := thm2LMI_P3_posDef hLMI
  have hg_ne : ∀ i, g i ≠ 0 := fun i ↦ ne_of_gt (by linarith [thm2LMI_g_gt_half hβ hLMI i])
  have hP₃_mul_inv : P₃ * P₃⁻¹ = 1 := Matrix.mul_nonsing_inv P₃ (posDef_isUnit_det hP₃)
  let G := Matrix.diagonal g
  let GInv := Matrix.diagonal (fun i ↦ (g i)⁻¹)
  let p₁ : Fin n → ℝ := fun i ↦ (q₁ i)⁻¹
  let p₂ : Fin n → ℝ := fun i ↦ (q₂ i)⁻¹
  let P₁ := Matrix.diagonal p₁
  let P₂ := Matrix.diagonal p₂
  let P₄ := GInv * P_p * GInv
  have hP₄ : P₄.PosDef := thm2_P4_posDef hg_ne hPp
  have hGGInv : G * GInv = 1 := diag_mul_diag_inv hg_ne
  have hGInv_t : GInvᵀ = GInv := Matrix.diagonal_transpose _
  have hPp_t : P_pᵀ = P_p := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp.isHermitian i) j
  have hDv_GInv : sys.D_v * GInv = GInv * sys.D_v := by rw [hDv]; exact diag_comm dvDiag _
  have hM_GInv : sys.M * GInv = GInv * sys.M := by rw [hM]; exact diag_comm mDiag _
  have hBw_GInv : sys.B_w * GInv = GInv * sys.B_w := by rw [hBw]; exact diag_comm bwDiag _
  have hΛ_GInv : sys.Λ * GInv = GInv * sys.Λ := by
    rw [CoupledHyperbolicODE.Λ_def]; exact diag_comm sys.lam _
  have hDv_t : sys.D_vᵀ = sys.D_v := by rw [hDv]; exact Matrix.diagonal_transpose _
  have hBw_t : sys.B_wᵀ = sys.B_w := by rw [hBw]; exact Matrix.diagonal_transpose _
  have hsysCL_Λ : sysCL.Λ = sys.Λ := by
    rw [CoupledHyperbolicODE.Λ_def, CoupledHyperbolicODE.Λ_def]; rfl
  -- Exact time derivative of V = V₁ + V₂ + V₃ + V₄
  have hdV : HasDerivAt (fun s ↦ V (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s))
      ((-Real.exp (-1) * (tr.ξ t 1 ⬝ᵥ (sys.Λ * P₁) *ᵥ tr.ξ t 1) +
        (tr.ξ t 0 ⬝ᵥ (sys.Λ * P₁) *ᵥ tr.ξ t 0) -
        1 * ∫ z in (0 : ℝ)..1,
          Real.exp (-1 * z) * (tr.ξ t z ⬝ᵥ (P₁ * sys.Λ) *ᵥ tr.ξ t z)) +
       (-Real.exp (-1) * (tr.ξ_z t 1 ⬝ᵥ (sys.Λ * P₂) *ᵥ tr.ξ_z t 1) +
        (tr.ξ_z t 0 ⬝ᵥ (sys.Λ * P₂) *ᵥ tr.ξ_z t 0) -
        1 * ∫ z in (0 : ℝ)..1,
          Real.exp (-1 * z) * (tr.ξ_z t z ⬝ᵥ (P₂ * sys.Λ) *ᵥ tr.ξ_z t z)) +
       2 * (tr.η t ⬝ᵥ P₃ *ᵥ (sysCL.R *ᵥ tr.η t + sysCL.S *ᵥ (tr.ξ t 1 + sysCL.D_v *ᵥ tr.v t))) +
       2 * (tr.v t ⬝ᵥ P₄ *ᵥ (sysCL.M *ᵥ tr.v t + sysCL.B_w *ᵥ tr.w t))) t := by
    have hsum := (((hasDerivAt_lyapunovV1 1 p₁ tr ht).add (hasDerivAt_lyapunovV2 1 p₂ tr ht)).add
      (hasDerivAt_lyapunovV3 hP₃.isHermitian tr ht)).add
      (hasDerivAt_lyapunovV4 hP₄.isHermitian tr ht)
    rw [hsysCL_Λ] at hsum
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [V, thm2Lyapunov_def, quadraticLyapunov_def, P₄, GInv, p₁, p₂]
  refine ⟨_, hdV, ?_⟩
  -- Integral dissipation bounds for V₁ and V₂
  have hspeed_le : ∀ i, 2 * α + β ≤ sys.lam i := fun i ↦ by
    have he1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact le_trans (hspeed i) (by nlinarith [sys.lam_pos i])
  have hint1 := integral_dissipation_bound hspeed_le (fun i ↦ inv_pos.mpr (hq₁ i))
    (tr.ξ_cont_z (le_of_lt ht))
  have hint2 := integral_dissipation_bound hspeed_le (fun i ↦ inv_pos.mpr (hq₂ i))
    (tr.ξ_z_cont_z (le_of_lt ht))
  -- Evaluate the LMI quadratic form at ψ = G_a⁻¹ φ and y₁ = P₁ ξ(t,0), y₂ = P₂ ξ_z(t,0)
  let ηDot : Fin n → ℝ := sysCL.R *ᵥ tr.η t + sysCL.S *ᵥ (tr.ξ t 1 + sysCL.D_v *ᵥ tr.v t)
  let yDot : Fin n → ℝ := -(sys.Λ *ᵥ tr.ξ_z t 1) + sys.D_v *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t)
  let ψ : Fin 7 → Fin n → ℝ := fun b ↦ match b with
    | 0 => GInv *ᵥ tr.ξ_z t 1 | 1 => GInv *ᵥ tr.ξ t 1 | 2 => tr.η t
    | 3 => GInv *ᵥ tr.v t | 4 => GInv *ᵥ tr.w t | 5 => ηDot | 6 => GInv *ᵥ yDot
  let ψFlat : IdxThm2 n → ℝ := fun p ↦ ψ p.1 p.2
  let y₁ : Fin n → ℝ := P₁ *ᵥ tr.ξ t 0
  let y₂ : Fin n → ℝ := P₂ *ᵥ tr.ξ_z t 0
  have hquad_nonneg : 0 ≤ Sum.elim ψFlat (Sum.elim y₁ y₂) ⬝ᵥ
      (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)) *ᵥ
      Sum.elim ψFlat (Sum.elim y₁ y₂) := by
    by_cases hz : Sum.elim ψFlat (Sum.elim y₁ y₂) = 0
    · rw [hz, Matrix.mulVec_zero, dotProduct_zero]
    · simpa only [star_trivial] using le_of_lt ((Matrix.posDef_iff_dotProduct_mulVec.mp hLMI).2 hz)
  have hquad_exp :
      ψFlat ⬝ᵥ thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β *ᵥ ψFlat +
      2 * (y₁ ⬝ᵥ thm2PsiBTilde sys g K₁ K_p *ᵥ ψFlat) +
      2 * (y₂ ⬝ᵥ thm2PsiCTilde sys g K₁ K_p *ᵥ ψFlat) +
      y₁ ⬝ᵥ (-(Matrix.diagonal q₁ * sys.Λ)) *ᵥ y₁ +
      y₂ ⬝ᵥ (-(Matrix.diagonal q₂ * sys.Λ)) *ᵥ y₂ ≤ 0 := by
    dsimp only [thm2LMI] at hquad_nonneg
    rw [fromBlocks_neg_quadForm] at hquad_nonneg
    linarith
  have hBψ : thm2PsiBTilde sys g K₁ K_p *ᵥ ψFlat = sys.Λ *ᵥ tr.ξ t 0 := by
    rw [thm2PsiBTilde_mulVec, tr.bc t (le_of_lt ht)]
    dsimp only [ψ]
    change (sys.Λ * (sys.H * G + sys.B_u * K_p)) *ᵥ (GInv *ᵥ tr.ξ t 1) +
        (sys.Λ * (sys.B_u * K₁)) *ᵥ tr.η t +
        (sys.Λ * (sys.B_v * G + sys.B_u * K_p * sys.D_v)) *ᵥ (GInv *ᵥ tr.v t) =
      sys.Λ *ᵥ (sys.H *ᵥ tr.ξ t 1 +
        sys.B_u *ᵥ (K₁ *ᵥ tr.η t + (K_p * GInv) *ᵥ (tr.ξ t 1 + sys.D_v *ᵥ tr.v t)) +
        sys.B_v *ᵥ tr.v t)
    simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, hGGInv, Matrix.mul_one, hDv_GInv]
    abel
  have hCψ : thm2PsiCTilde sys g K₁ K_p *ᵥ ψFlat = sys.Λ *ᵥ tr.ξ_z t 0 := by
    have hdt := bc_time_deriv tr ht
    rw [hsysCL_Λ] at hdt
    rw [thm2PsiCTilde_mulVec, hdt]
    dsimp only [ψ, ηDot, yDot, sysCL, thm2ClosedLoop]
    change (sys.H * sys.Λ * G) *ᵥ (GInv *ᵥ tr.ξ_z t 1) +
        (-(sys.B_v * sys.M * G)) *ᵥ (GInv *ᵥ tr.v t) +
        (-(sys.B_v * sys.B_w * G)) *ᵥ (GInv *ᵥ tr.w t) +
        (-(sys.B_u * K₁)) *ᵥ _ + (-(sys.B_u * K_p)) *ᵥ (GInv *ᵥ _) = _
    simp only [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, hGGInv, Matrix.mul_one]
    dsimp only [GInv]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  have hy₁_term : 2 * (y₁ ⬝ᵥ thm2PsiBTilde sys g K₁ K_p *ᵥ ψFlat) +
      y₁ ⬝ᵥ (-(Matrix.diagonal q₁ * sys.Λ)) *ᵥ y₁ = tr.ξ t 0 ⬝ᵥ (sys.Λ * P₁) *ᵥ tr.ξ t 0 := by
    rw [hBψ, CoupledHyperbolicODE.Λ_def]; exact schur_diag_term hq₁ (tr.ξ t 0)
  have hy₂_term : 2 * (y₂ ⬝ᵥ thm2PsiCTilde sys g K₁ K_p *ᵥ ψFlat) +
      y₂ ⬝ᵥ (-(Matrix.diagonal q₂ * sys.Λ)) *ᵥ y₂ = tr.ξ_z t 0 ⬝ᵥ (sys.Λ * P₂) *ᵥ tr.ξ_z t 0 := by
    rw [hCψ, CoupledHyperbolicODE.Λ_def]; exact schur_diag_term hq₂ (tr.ξ_z t 0)
  rw [thm2PsiATilde_quadForm] at hquad_exp
  have hdiag0 : -Real.exp (-1) * (tr.ξ_z t 1 ⬝ᵥ (sys.Λ * P₂) *ᵥ tr.ξ_z t 1) ≤
      Real.exp (-1) * (ψ 0 ⬝ᵥ (sys.Λ * (Matrix.diagonal q₂ - (2 : ℝ) • G)) *ᵥ ψ 0) := by
    simpa [ψ, P₂, p₂, G, GInv, CoupledHyperbolicODE.Λ_def, neg_mul] using
      mul_le_mul_of_nonneg_left (diag_quad_ineq hq₂ hg_ne sys.lam_pos (tr.ξ_z t 1))
        (le_of_lt (Real.exp_pos (-1)))
  have hdiag1 : -Real.exp (-1) * (tr.ξ t 1 ⬝ᵥ (sys.Λ * P₁) *ᵥ tr.ξ t 1) ≤
      Real.exp (-1) * (ψ 1 ⬝ᵥ (sys.Λ * (Matrix.diagonal q₁ - (2 : ℝ) • G)) *ᵥ ψ 1) := by
    simpa [ψ, P₁, p₁, G, GInv, CoupledHyperbolicODE.Λ_def, neg_mul] using
      mul_le_mul_of_nonneg_left (diag_quad_ineq hq₁ hg_ne sys.lam_pos (tr.ξ t 1))
        (le_of_lt (Real.exp_pos (-1)))
  have hdiag4 : -(β * (tr.w t ⬝ᵥ tr.w t)) ≤
      β * (ψ 4 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • G) *ᵥ ψ 4) := by
    simpa [ψ, G, GInv, mul_neg] using
      mul_le_mul_of_nonneg_left (diag_quad_ineq_one hg_ne (tr.w t)) (le_of_lt hβ)
  have hP₃R : P₃ * sysCL.R = R_p := by
    simp [sysCL, thm2ClosedLoop, ← Matrix.mul_assoc, hP₃_mul_inv]
  have hP₃S : P₃ * sysCL.S = S_p * GInv := by
    dsimp only [GInv]; simp [sysCL, thm2ClosedLoop, ← Matrix.mul_assoc, hP₃_mul_inv]
  have htr_dot : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
      u ⬝ᵥ A *ᵥ v = v ⬝ᵥ Aᵀ *ᵥ u := fun A u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hblk_eta :
      2 * (ψ 2 ⬝ᵥ S_p *ᵥ ψ 1) + ψ 2 ⬝ᵥ he (R_p + (α + β / 2) • P₃) *ᵥ ψ 2 +
      2 * (ψ 3 ⬝ᵥ (sys.D_v * S_pᵀ) *ᵥ ψ 2) =
      2 * (tr.η t ⬝ᵥ P₃ *ᵥ (sysCL.R *ᵥ tr.η t + sysCL.S *ᵥ (tr.ξ t 1 + sysCL.D_v *ᵥ tr.v t))) +
      (2 * α + β) * (tr.η t ⬝ᵥ P₃ *ᵥ tr.η t) := by
    dsimp only [ψ]
    rw [dotProduct_he_mulVec]
    have ht1 : tr.η t ⬝ᵥ S_p *ᵥ (GInv *ᵥ tr.ξ t 1) =
        tr.η t ⬝ᵥ (P₃ * sysCL.S) *ᵥ tr.ξ t 1 := by rw [Matrix.mulVec_mulVec, hP₃S]
    have ht2 : (GInv *ᵥ tr.v t) ⬝ᵥ (sys.D_v * S_pᵀ) *ᵥ tr.η t =
        tr.η t ⬝ᵥ (P₃ * sysCL.S * sys.D_v) *ᵥ tr.v t := by
      rw [mulVec_dotProduct_mulVec, hGInv_t, htr_dot, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hDv_t, hGInv_t, hP₃S, Matrix.mul_assoc, hDv_GInv,
        ← Matrix.mul_assoc]
    have ht3 : tr.η t ⬝ᵥ (R_p + (α + β / 2) • P₃) *ᵥ tr.η t =
        tr.η t ⬝ᵥ (P₃ * sysCL.R) *ᵥ tr.η t + (α + β / 2) * (tr.η t ⬝ᵥ P₃ *ᵥ tr.η t) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hP₃R]
    rw [ht1, ht2, ht3]
    simp only [sysCL, thm2ClosedLoop, Matrix.mulVec_add, dotProduct_add, ← Matrix.mulVec_mulVec]
    ring
  have hblk_v :
      ψ 3 ⬝ᵥ he (P_p * sys.M + (α + β / 2) • P_p) *ᵥ ψ 3 +
      2 * (ψ 4 ⬝ᵥ (sys.B_w * P_p) *ᵥ ψ 3) =
      2 * (tr.v t ⬝ᵥ P₄ *ᵥ (sysCL.M *ᵥ tr.v t + sysCL.B_w *ᵥ tr.w t)) +
      (2 * α + β) * (tr.v t ⬝ᵥ P₄ *ᵥ tr.v t) := by
    dsimp only [ψ]
    rw [dotProduct_he_mulVec]
    have ht1 : (GInv *ᵥ tr.v t) ⬝ᵥ (P_p * sys.M + (α + β / 2) • P_p) *ᵥ (GInv *ᵥ tr.v t) =
        tr.v t ⬝ᵥ (P₄ * sys.M) *ᵥ tr.v t + (α + β / 2) * (tr.v t ⬝ᵥ P₄ *ᵥ tr.v t) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have ha : (GInv *ᵥ tr.v t) ⬝ᵥ (P_p * sys.M) *ᵥ (GInv *ᵥ tr.v t) =
          tr.v t ⬝ᵥ (P₄ * sys.M) *ᵥ tr.v t := by
        rw [mulVec_dotProduct_mulVec, hGInv_t, Matrix.mulVec_mulVec]
        congr 2
        simp only [P₄, Matrix.mul_assoc, hM_GInv]
      have hb : (GInv *ᵥ tr.v t) ⬝ᵥ P_p *ᵥ (GInv *ᵥ tr.v t) = tr.v t ⬝ᵥ P₄ *ᵥ tr.v t := by
        rw [mulVec_dotProduct_mulVec, hGInv_t, Matrix.mulVec_mulVec]
      rw [ha, hb]
    have ht2 : (GInv *ᵥ tr.w t) ⬝ᵥ (sys.B_w * P_p) *ᵥ (GInv *ᵥ tr.v t) =
        tr.v t ⬝ᵥ (P₄ * sys.B_w) *ᵥ tr.w t := by
      rw [mulVec_dotProduct_mulVec, hGInv_t, Matrix.mulVec_mulVec, htr_dot,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hGInv_t, hPp_t, hBw_t]
      congr 2
      simp only [P₄, Matrix.mul_assoc, hBw_GInv]
    rw [ht1, ht2]
    simp only [sysCL, thm2ClosedLoop, Matrix.mulVec_add, dotProduct_add, ← Matrix.mulVec_mulVec]
    ring
  have hFinsler5 : 2 * (ψ 5 ⬝ᵥ S_p *ᵥ ψ 1) + 2 * (ψ 5 ⬝ᵥ R_p *ᵥ ψ 2) +
      2 * (ψ 5 ⬝ᵥ (S_p * sys.D_v) *ᵥ ψ 3) + (-2 : ℝ) * (ψ 5 ⬝ᵥ P₃ *ᵥ ψ 5) = 0 := by
    dsimp only [ψ]
    have hP₃SDv : P₃ * (sysCL.S * sysCL.D_v) = S_p * (GInv * sys.D_v) := by
      rw [← Matrix.mul_assoc, hP₃S, Matrix.mul_assoc]; rfl
    have hzero : S_p *ᵥ (GInv *ᵥ tr.ξ t 1) + R_p *ᵥ tr.η t +
        (S_p * sys.D_v) *ᵥ (GInv *ᵥ tr.v t) - P₃ *ᵥ ηDot = 0 := by
      dsimp only [ηDot]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hP₃R, hP₃S, hP₃SDv, Matrix.mul_assoc,
        hDv_GInv]
      abel
    have hdot : ηDot ⬝ᵥ (S_p *ᵥ (GInv *ᵥ tr.ξ t 1) + R_p *ᵥ tr.η t +
        (S_p * sys.D_v) *ᵥ (GInv *ᵥ tr.v t) - P₃ *ᵥ ηDot) = 0 := by rw [hzero, dotProduct_zero]
    simp only [dotProduct_sub, dotProduct_add] at hdot; linarith
  have hFinsler6 : 2 * (ψ 6 ⬝ᵥ (-(L_p * sys.Λ)) *ᵥ ψ 0) +
      2 * (ψ 6 ⬝ᵥ (L_p * sys.D_v * sys.M) *ᵥ ψ 3) +
      2 * (ψ 6 ⬝ᵥ (L_p * sys.D_v * sys.B_w) *ᵥ ψ 4) + -(ψ 6 ⬝ᵥ he L_p *ᵥ ψ 6) = 0 := by
    dsimp only [ψ]
    rw [dotProduct_he_mulVec]
    have hzero : (-(L_p * sys.Λ)) *ᵥ (GInv *ᵥ tr.ξ_z t 1) +
        (L_p * sys.D_v * sys.M) *ᵥ (GInv *ᵥ tr.v t) +
        (L_p * sys.D_v * sys.B_w) *ᵥ (GInv *ᵥ tr.w t) - L_p *ᵥ (GInv *ᵥ yDot) = 0 := by
      dsimp only [yDot]
      simp only [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, hM_GInv, hBw_GInv, hΛ_GInv]
      simp only [← Matrix.mul_assoc, hDv_GInv]
      simp only [Matrix.mul_assoc]
      abel
    have hdot : (GInv *ᵥ yDot) ⬝ᵥ ((-(L_p * sys.Λ)) *ᵥ (GInv *ᵥ tr.ξ_z t 1) +
        (L_p * sys.D_v * sys.M) *ᵥ (GInv *ᵥ tr.v t) +
        (L_p * sys.D_v * sys.B_w) *ᵥ (GInv *ᵥ tr.w t) - L_p *ᵥ (GInv *ᵥ yDot)) = 0 := by
      rw [hzero, dotProduct_zero]
    simp only [dotProduct_sub, dotProduct_add] at hdot; linarith
  simp only [V, thm2Lyapunov_def, quadraticLyapunov_def, lyapunovV1_def, lyapunovV2_def,
    lyapunovV3_def, lyapunovV4_def, one_mul]
  rw [CoupledHyperbolicODE.Λ_def] at hquad_exp hdiag0 hdiag1 hy₁_term hy₂_term hFinsler6 ⊢
  change (-Real.exp (-1) * (tr.ξ t 1 ⬝ᵥ (Matrix.diagonal sys.lam * P₁) *ᵥ tr.ξ t 1) +
      tr.ξ t 0 ⬝ᵥ (Matrix.diagonal sys.lam * P₁) *ᵥ tr.ξ t 0 -
      ∫ z in (0 : ℝ)..1,
        Real.exp (-1 * z) * (tr.ξ t z ⬝ᵥ (P₁ * Matrix.diagonal sys.lam) *ᵥ tr.ξ t z)) +
    (-Real.exp (-1) * (tr.ξ_z t 1 ⬝ᵥ (Matrix.diagonal sys.lam * P₂) *ᵥ tr.ξ_z t 1) +
      tr.ξ_z t 0 ⬝ᵥ (Matrix.diagonal sys.lam * P₂) *ᵥ tr.ξ_z t 0 -
      ∫ z in (0 : ℝ)..1,
        Real.exp (-1 * z) * (tr.ξ_z t z ⬝ᵥ (P₂ * Matrix.diagonal sys.lam) *ᵥ tr.ξ_z t z)) +
    2 * (tr.η t ⬝ᵥ P₃ *ᵥ (sysCL.R *ᵥ tr.η t + sysCL.S *ᵥ (tr.ξ t 1 + sysCL.D_v *ᵥ tr.v t))) +
    2 * (tr.v t ⬝ᵥ P₄ *ᵥ (sysCL.M *ᵥ tr.v t + sysCL.B_w *ᵥ tr.w t)) +
    (2 * α + β) * ((∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (tr.ξ t z ⬝ᵥ P₁ *ᵥ tr.ξ t z)) +
      (∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (tr.ξ_z t z ⬝ᵥ P₂ *ᵥ tr.ξ_z t z)) +
      tr.η t ⬝ᵥ P₃ *ᵥ tr.η t + tr.v t ⬝ᵥ P₄ *ᵥ tr.v t) ≤
    β * (tr.w t ⬝ᵥ tr.w t)
  linarith

/-- Repaired Theorem 2 (`thm:h1-iss-bcd`): under Assumption **A2**, `0 < α`, `0 < β`,
`2α + β ≤ e⁻¹ λ_i`, `P_p.PosDef`, and the repaired LMI (48) (which automatically implies
`P₃.PosDef`, `q₁ > 0`, `q₂ > 0`, and `g > 1 / 2`), the synthesized closed-loop system
`sysCL = thm2ClosedLoop sys g P₃ K₁ K_p R_p S_p` satisfies:
1. the Lyapunov dissipation inequality (13) on every classical trajectory,
2. exponential `H₁`-ISS with respect to `𝒲` (`IsExpISS sysCL`),
3. forward invariance of `ℛ = {V ≤ 1}` for every classical trajectory with `w ∈ 𝒲`, and
4. global attractivity of `ℛ = {V ≤ 1}` for every classical trajectory with `w ∈ 𝒲`. -/
theorem thm2_h1_iss_bcd {n : ℕ} {sys : CoupledHyperbolicODE n n n n n}
    (hA2 : HasDiagonalFilter sys) {q₁ q₂ g : Fin n → ℝ}
    {P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hspeed : ∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i)
    (hPp : P_p.PosDef)
    (hLMI : (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).PosDef) :
    let sysCL := thm2ClosedLoop sys g P₃ K₁ K_p R_p S_p
    let V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun _ ↦ thm2Lyapunov q₁ q₂ g P₃ P_p
    (∀ tr : ClassicalTrajectory sysCL, ∀ t > 0, ∃ dV,
      HasDerivAt (fun s ↦ V s (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s)) dV t ∧
      dV + (2 * α + β) * V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
        β * (tr.w t ⬝ᵥ tr.w t)) ∧
    IsExpISS sysCL ∧
    (∀ tr : ClassicalTrajectory sysCL, tr.w ∈ admissibleDisturbance →
      (tr.ξ 0, tr.ξ_z 0, tr.v 0, tr.η 0) ∈ lyapunovSublevel V 0 1 →
      ∀ t ≥ 0, (tr.ξ t, tr.ξ_z t, tr.v t, tr.η t) ∈ lyapunovSublevel V t 1) ∧
    (∀ tr : ClassicalTrajectory sysCL, tr.w ∈ admissibleDisturbance →
      ∃ T ≥ 0, ∀ t ≥ T, (tr.ξ t, tr.ξ_z t, tr.v t, tr.η t) ∈ lyapunovSublevel V t 1) := by
  intro sysCL V
  have hdiss := thm2_dissipation hA2 hβ hspeed hPp hLMI
  have hq₁ := thm2LMI_q1_pos hLMI
  have hq₂ := thm2LMI_q2_pos hLMI
  have hP₃ := thm2LMI_P3_posDef hLMI
  have hg_ne : ∀ i, g i ≠ 0 := fun i ↦ ne_of_gt (by linarith [thm2LMI_g_gt_half hβ hLMI i])
  have hP₄ : (Matrix.diagonal (fun i ↦ (g i)⁻¹) * P_p *
      Matrix.diagonal (fun i ↦ (g i)⁻¹)).PosDef := thm2_P4_posDef hg_ne hPp
  have hcont : ∀ tr : ClassicalTrajectory sysCL,
      ContinuousOn (fun t ↦ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)) (Set.Ici 0) :=
    fun tr ↦ continuousOn_quadraticLyapunov 1 1 (fun i ↦ (q₁ i)⁻¹) (fun i ↦ (q₂ i)⁻¹) P₃
      (Matrix.diagonal (fun i ↦ (g i)⁻¹) * P_p * Matrix.diagonal (fun i ↦ (g i)⁻¹)) tr
  refine ⟨hdiss, ?_, ?_, ?_⟩
  · rcases quadraticLyapunov_bounds (sys := sysCL) zero_lt_one zero_lt_one
      (fun i ↦ inv_pos.mpr (hq₁ i)) (fun i ↦ inv_pos.mpr (hq₂ i)) hP₃ hP₄ with
      ⟨ε₁, hε₁, ε₂, hε₂, hbounds⟩
    exact iss_of_lyapunov V hε₁ hε₂ hα hβ
      (fun tr _ t ht ↦ (hbounds tr t ht).1) (fun tr _ t ht ↦ (hbounds tr t ht).2)
      (fun tr _ ↦ hcont tr) (fun tr _ t ht ↦ hdiss tr t ht)
  · intro tr hw h0
    exact lyapunov_sublevel_invariant hα hβ le_rfl hw (hcont tr) (hdiss tr) h0
  · intro tr hw
    exact lyapunov_sublevel_attracting hα hβ hw (hcont tr) (hdiss tr)


/-! ### 3. Hermiticity and Quadratic-Form Expansion of Theorem 2 LMIs -/

private lemma thm2PsiABlock_transpose {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ)
    (hP₃ : P₃.IsHermitian) (bi bj : Fin 7) :
    (thm2PsiABlock sys q₁ q₂ g P₃ P_p R_p S_p L_p α β bi bj)ᵀ =
      thm2PsiABlock sys q₁ q₂ g P₃ P_p R_p S_p L_p α β bj bi := by
  have hP₃t : P₃ᵀ = P₃ := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP₃ i) j
  have hhe_t : ∀ W : Matrix (Fin n) (Fin n) ℝ, (he W)ᵀ = he W := fun W ↦ by
    rw [he_def, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hdiag_t : ∀ d : Fin n → ℝ, (Matrix.diagonal d)ᵀ = Matrix.diagonal d :=
    Matrix.diagonal_transpose
  have hdiag_combo : ∀ (c : ℝ) (q : Fin n → ℝ),
      (c • (sys.Λ * (Matrix.diagonal q - (2 : ℝ) • Matrix.diagonal g)))ᵀ =
        c • (sys.Λ * (Matrix.diagonal q - (2 : ℝ) • Matrix.diagonal g)) := fun c q ↦ by
    rw [CoupledHyperbolicODE.Λ_def, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_sub, Matrix.transpose_smul, hdiag_t, hdiag_t, hdiag_t,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      diag_comm q sys.lam, diag_comm g sys.lam]
  match bi, bj with
  | ⟨0, _⟩, ⟨0, _⟩ => exact hdiag_combo _ _
  | ⟨1, _⟩, ⟨1, _⟩ => exact hdiag_combo _ _
  | ⟨2, _⟩, ⟨2, _⟩ => exact hhe_t _
  | ⟨3, _⟩, ⟨3, _⟩ => exact hhe_t _
  | ⟨4, _⟩, ⟨4, _⟩ =>
    change (β • (1 - (2 : ℝ) • Matrix.diagonal g))ᵀ = β • (1 - (2 : ℝ) • Matrix.diagonal g)
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hdiag_t]
  | ⟨5, _⟩, ⟨5, _⟩ =>
    change ((-2 : ℝ) • P₃)ᵀ = (-2 : ℝ) • P₃
    simp only [Matrix.transpose_smul, hP₃t]
  | ⟨6, _⟩, ⟨6, _⟩ =>
    change (-he L_p)ᵀ = -he L_p
    simp only [Matrix.transpose_neg, hhe_t]
  | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩
  | ⟨5, _⟩, ⟨3, _⟩ | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨3, _⟩ | ⟨6, _⟩, ⟨4, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨5, _⟩
  | ⟨3, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ | ⟨3, _⟩, ⟨6, _⟩ | ⟨4, _⟩, ⟨6, _⟩ =>
    exact Matrix.transpose_transpose _
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨6, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨6, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨5, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨6, _⟩
  | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨5, _⟩ => exact Matrix.transpose_zero

private lemma thm2LMI_isHermitian_of_P3 {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ)
    (B C : Matrix (Fin n) (IdxThm2 n) ℝ) (α β : ℝ) (hP₃ : P₃.IsHermitian) :
    let BC := stackRows B C
    (-(Matrix.fromBlocks (thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β) BCᵀ BC
      (Matrix.fromBlocks (-(Matrix.diagonal q₁ * sys.Λ)) 0 0
        (-(Matrix.diagonal q₂ * sys.Λ))))).IsHermitian := by
  intro BC; apply Matrix.IsHermitian.neg
  have hA : (thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β).IsHermitian := by
    ext ⟨bi, i⟩ ⟨bj, j⟩
    simpa [Matrix.conjTranspose_apply, thm2PsiATilde, Matrix.of_apply] using
      congrFun (congrFun (thm2PsiABlock_transpose sys q₁ q₂ g P₃ P_p R_p S_p L_p α β hP₃ bj bi) i) j
  have hD : (Matrix.fromBlocks (-(Matrix.diagonal q₁ * sys.Λ)) 0 0
      (-(Matrix.diagonal q₂ * sys.Λ))).IsHermitian := by
    ext (i | i) (j | j)
    · simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₁₁,
        Matrix.neg_apply, CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal]
      by_cases h : i = j <;> simp [h, Ne.symm]
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal]
      by_cases h : i = j <;> simp [h, Ne.symm]
  ext (i | i) (j | j)
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hD i) j

/-- Symmetry (Hermiticity) of `-(thm2LMI ...)` whenever `P₃` is Hermitian. -/
lemma thm2LMI_isHermitian {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ)
    (hP₃ : P₃.IsHermitian) :
    (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).IsHermitian :=
  thm2LMI_isHermitian_of_P3 sys q₁ q₂ g P₃ P_p R_p S_p L_p _ _ α β hP₃

/-- Symmetry (Hermiticity) of `-(thm2LMILiteral ...)` whenever `P₃` is Hermitian. -/
lemma thm2LMILiteral_isHermitian {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ)
    (hP₃ : P₃.IsHermitian) :
    (-(thm2LMILiteral sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)).IsHermitian :=
  thm2LMI_isHermitian_of_P3 sys q₁ q₂ g P₃ P_p R_p S_p L_p _ _ α β hP₃

/-- Block quadratic-form expansion of `-(thm2LMI ...)` on `(x, y₁, y₂)`. -/
lemma thm2LMI_neg_quadForm {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ)
    (x : IdxThm2 n → ℝ) (y₁ y₂ : Fin n → ℝ) :
    Sum.elim x (Sum.elim y₁ y₂) ⬝ᵥ
      (-(thm2LMI sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)) *ᵥ
        Sum.elim x (Sum.elim y₁ y₂) =
      -(x ⬝ᵥ thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β *ᵥ x +
        2 * (y₁ ⬝ᵥ thm2PsiBTilde sys g K₁ K_p *ᵥ x) +
        2 * (y₂ ⬝ᵥ thm2PsiCTilde sys g K₁ K_p *ᵥ x) +
        y₁ ⬝ᵥ (-(Matrix.diagonal q₁ * sys.Λ)) *ᵥ y₁ +
        y₂ ⬝ᵥ (-(Matrix.diagonal q₂ * sys.Λ)) *ᵥ y₂) :=
  fromBlocks_neg_quadForm _ _ _ _ _ x y₁ y₂

/-- Block quadratic-form expansion of `-(thm2LMILiteral ...)` on `(x, y₁, y₂)`. -/
lemma thm2LMILiteral_neg_quadForm {n : ℕ} (sys : CoupledHyperbolicODE n n n n n)
    (q₁ q₂ g : Fin n → ℝ) (P₃ P_p K₁ K_p R_p S_p L_p : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ)
    (x : IdxThm2 n → ℝ) (y₁ y₂ : Fin n → ℝ) :
    Sum.elim x (Sum.elim y₁ y₂) ⬝ᵥ
      (-(thm2LMILiteral sys q₁ q₂ g P₃ P_p K₁ K_p R_p S_p L_p α β)) *ᵥ
        Sum.elim x (Sum.elim y₁ y₂) =
      -(x ⬝ᵥ thm2PsiATilde sys q₁ q₂ g P₃ P_p R_p S_p L_p α β *ᵥ x +
        2 * (y₁ ⬝ᵥ thm2PsiBTildeLiteral sys g K₁ K_p *ᵥ x) +
        2 * (y₂ ⬝ᵥ thm2PsiCTilde sys g K₁ K_p *ᵥ x) +
        y₁ ⬝ᵥ (-(Matrix.diagonal q₁ * sys.Λ)) *ᵥ y₁ +
        y₂ ⬝ᵥ (-(Matrix.diagonal q₂ * sys.Λ)) *ᵥ y₂) :=
  fromBlocks_neg_quadForm _ _ _ _ _ x y₁ y₂

end Papers.arxiv_2607_22881
