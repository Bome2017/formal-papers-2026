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

public import Papers.arxiv_2607_05800.FiniteFieldEngine
public import Papers.arxiv_2607_05800.GaloisRingSim
public import Papers.arxiv_2607_05800.HenselOracle
public import Papers.arxiv_2607_05800.UniformBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Galois-Ring Block Oracles, Carry-Safe Hensel Solver, and Divided Schur Oracle

This module implements the Galois-ring query monad subroutines (`GaloisRingBBQuery p f n`)
underlying Algorithm A1–A9 of `arXiv:2607.05800` (`main.tex:919-1177`):

- `benesGL`: Beneš preconditioner packaged as an element of `GL_n(R)`.
- `compileFieldBBToGR`: structural compiler lifting finite-field block-oracle programs into
  `GaloisRingBBQuery p f n`, with exact evaluation and unconditional worst-case cost bounds.
- `applyA0BlockM`, `applyA1BlockM`, `applyPrecondGRBlockM`, `applyB0BlockM`: block oracles for
  `A₀ = A mod p`, `A₁ = A / p mod p`, `A' = P A Q`, and `B₀ = B mod p`.
- `solveB0M`, `henselSolveM`, `tOracleM`: monadic carry-safe Hensel solver and divided Schur
  complement block oracle `X ↦ T * X`, together with exact evaluation (`eval_tOracleM`) and
  pointwise worst-case cost bound (`cost_tOracleM_le`).
- `snfPolylog`, `snfFailNum`, `mainSnfWorkingCost`: explicit polylogarithmic, failure-probability,
  and working-ring cost envelopes for Theorem 7.3 (`thm:main-complexity`).
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix Polynomial BigOperators

/-! ### Block-index helper lemmas and Beneš GL elements -/

/-- Unimodular Beneš preconditioner packaged as an element of `GL_n(R)`. -/
@[expose] def benesGL {R : Type*} [CommRing R] (n : ℕ) (θ : Fin (benesParamCount n) → R) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨benesMat n θ, benesMat n (benesInvParams n θ), benesMat_mul_inv n θ, benesMat_inv_mul n θ⟩

private theorem topRightBlock_apply' {a k n : ℕ} {R : Type*} (h : a + k = n)
    (A : Matrix (Fin n) (Fin n) R) (i : Fin a) (j : Fin k) :
    topRightBlock h A i j = A ((finSumFinEquiv.trans (finCongr h)) (Sum.inl i))
      ((finSumFinEquiv.trans (finCongr h)) (Sum.inr j)) := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  have h1 := congrFun (congrFun (reindexBlocks_fromBlocks_eq h A) (e (Sum.inl i))) (e (Sum.inr j))
  rw [reindexBlocks_apply] at h1
  simpa [e] using h1

private theorem botLeftBlock_apply' {a k n : ℕ} {R : Type*} (h : a + k = n)
    (A : Matrix (Fin n) (Fin n) R) (i : Fin k) (j : Fin a) :
    botLeftBlock h A i j = A ((finSumFinEquiv.trans (finCongr h)) (Sum.inr i))
      ((finSumFinEquiv.trans (finCongr h)) (Sum.inl j)) := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  have h1 := congrFun (congrFun (reindexBlocks_fromBlocks_eq h A) (e (Sum.inr i))) (e (Sum.inl j))
  rw [reindexBlocks_apply] at h1
  simpa [e] using h1

/-- Top-left block coincides with `leadingBlock`. -/
theorem topLeftBlock_eq_leadingBlock {a k n : ℕ} {R : Type*} (h : a + k = n)
    (A : Matrix (Fin n) (Fin n) R) :
    topLeftBlock h A = leadingBlock a (by omega) A := by
  ext i j
  rw [topLeftBlock_apply, leadingBlock_apply]
  congr 1

/-! ### Compiling `FieldBBQuery (ResField p f)` into `GaloisRingBBQuery p f n` -/

/-- Compile a finite-field block-oracle program `FreeM (FieldBBQuery (ResField p f) m s) α` into
`GaloisRingBBQuery p f n` using an explicit block-product subroutine `applyBlk`. -/
def compileFieldBBToGR {p : ℕ} {f : ℤ[X]} {n m s : ℕ} {α : Type}
    (applyBlk : Matrix (Fin m) (Fin s) (ResField p f) →
      FreeM (GaloisRingBBQuery p f n) (Matrix (Fin m) (Fin s) (ResField p f)))
    (prog : FreeM (FieldBBQuery (ResField p f) m s) α) : FreeM (GaloisRingBBQuery p f n) α :=
  prog.liftM fun
    | .fieldOp q => liftResFieldOp (FreeM.lift q)
    | .matBlock X => applyBlk X

/-- Exact evaluation of `compileFieldBBToGR` when `applyBlk` evaluates to `M * X`. -/
theorem eval_compileFieldBBToGR {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {n m s : ℕ} {α : Type} (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (M : Matrix (Fin m) (Fin m) (ResField p f))
    (applyBlk : Matrix (Fin m) (Fin s) (ResField p f) →
      FreeM (GaloisRingBBQuery p f n) (Matrix (Fin m) (Fin s) (ResField p f)))
    (happly : ∀ X, (applyBlk X).eval (galoisRingBBOracle hf hirr A) = M * X)
    (prog : FreeM (FieldBBQuery (ResField p f) m s) α) :
    (compileFieldBBToGR applyBlk prog).eval (galoisRingBBOracle hf hirr A) =
      prog.eval (fieldBBOracle M) := by
  rw [fieldBBOracle_eq_fun M]
  induction prog with
  | pure a => rfl
  | lift_bind op cont ih =>
      cases op with
      | fieldOp q =>
          have hq : (liftResFieldOp (n := n) (FreeM.lift q)).eval (galoisRingBBOracle hf hirr A) =
              fieldOpOracle q := by
            simpa [eval_lift] using eval_liftResFieldOp hf hirr A (FreeM.lift q)
          simpa only [compileFieldBBToGR, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind,
            eval_lift, hq, fieldBBOracleFun_fieldOp] using ih (fieldOpOracle q)
      | matBlock X =>
          simpa only [compileFieldBBToGR, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind,
            eval_lift, happly, fieldBBOracleFun_matBlock] using ih (M * X)

/-- Unconditional cost bound for `compileFieldBBToGR` against an arbitrary (possibly nonlinear)
block implementation `applyBlk` with worst-case cost at most `C_blk`. -/
theorem cost_compileFieldBBToGR_fun_le {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {n m s : ℕ} {α : Type} (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (L C_blk : ℕ)
    (applyBlk : Matrix (Fin m) (Fin s) (ResField p f) →
      FreeM (GaloisRingBBQuery p f n) (Matrix (Fin m) (Fin s) (ResField p f)))
    (hcost : ∀ X, (applyBlk X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) ≤ C_blk)
    (prog : FreeM (FieldBBQuery (ResField p f) m s) α) :
    (compileFieldBBToGR applyBlk prog).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) ≤
      prog.cost (fieldBBOracleFun fun X => (applyBlk X).eval (galoisRingBBOracle hf hirr A))
        (fieldBBWeight C_blk) := by
  induction prog with
  | pure a => exact le_rfl
  | lift_bind op cont ih =>
      cases op with
      | fieldOp q =>
          have hq : (liftResFieldOp (n := n) (FreeM.lift q)).eval (galoisRingBBOracle hf hirr A) =
              fieldOpOracle q := by
            simpa [eval_lift] using eval_liftResFieldOp hf hirr A (FreeM.lift q)
          have hqc : (liftResFieldOp (n := n) (FreeM.lift q)).cost
              (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) = 1 := by
            simpa [cost_lift, countQueries_eq_cost_one] using
              cost_liftResFieldOp hf hirr A L (FreeM.lift q)
          simp only [compileFieldBBToGR, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, hq, hqc, fieldBBOracleFun_fieldOp, fieldBBWeight_fieldOp]
          exact Nat.add_le_add_left (ih (fieldOpOracle q)) 1
      | matBlock X =>
          simp only [compileFieldBBToGR, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, fieldBBOracleFun_matBlock, fieldBBWeight_matBlock]
          exact Nat.add_le_add (hcost X) (ih ((applyBlk X).eval (galoisRingBBOracle hf hirr A)))

/-! ### Matrix-block and ring primitives in `GaloisRingBBQuery p f n` -/

/-- Apply `A` columnwise to an `n × s` matrix over `GR(p^2, d)` using `s` matrix-vector queries. -/
def applyMatBlockGR {p : ℕ} {f : ℤ[X]} {n s : ℕ}
    (X : Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) := do
  let cols ← seqFinM fun j : Fin s => FreeM.lift (GaloisRingBBQuery.matVec fun i => X i j)
  pure (Matrix.of fun i j => cols j i)

private theorem eval_applyMatBlockGR {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (X : Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) :
    (applyMatBlockGR X).eval (galoisRingBBOracle hf hirr A) = A * X := by
  ext i j
  simp [applyMatBlockGR, eval_seqFinM, Matrix.mulVec, Matrix.mul_apply, dotProduct]

private theorem cost_applyMatBlockGR {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X : Matrix (Fin n) (Fin s) (GaloisRing p 2 f)) :
    (applyMatBlockGR X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) = s * L := by
  simp [applyMatBlockGR, cost_seqFinM]

/-- Entrywise canonical lift `ResField p f → GR(p^2, d)` on an `r × s` matrix. -/
def liftMatrixM {p : ℕ} {f : ℤ[X]} {n r s : ℕ} (X : Matrix (Fin r) (Fin s) (ResField p f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :=
  buildMatrixM fun i j => FreeM.lift (.op (.liftOp (X i j)))

private theorem eval_liftMatrixM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (X : Matrix (Fin r) (Fin s) (ResField p f)) :
    (liftMatrixM (n := n) X).eval (galoisRingBBOracle hf hirr A) = X.map (liftRing p f hf) := by
  ext i j; simp [liftMatrixM, eval_buildMatrixM]

private theorem cost_liftMatrixM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X : Matrix (Fin r) (Fin s) (ResField p f)) :
    (liftMatrixM (n := n) X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) =
      r * s := by
  simp [liftMatrixM, cost_buildMatrixM]

/-- Entrywise reduction modulo `p` on an `r × s` matrix over `GR(p^2, d)`. -/
def residueMatrixM {p : ℕ} {f : ℤ[X]} {n r s : ℕ}
    (X : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin r) (Fin s) (ResField p f)) :=
  buildMatrixM fun i j => FreeM.lift (.op (.residueOp (X i j)))

private theorem eval_residueMatrixM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (X : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (residueMatrixM (n := n) X).eval (galoisRingBBOracle hf hirr A) =
      X.map (GaloisRing.residue p 2 f) := by
  ext i j; simp [residueMatrixM, eval_buildMatrixM]

private theorem cost_residueMatrixM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (residueMatrixM (n := n) X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) =
      r * s := by
  simp [residueMatrixM, cost_buildMatrixM]

/-- Entrywise exact division by `p` modulo `p` on an `r × s` matrix over `GR(p^2, d)`. -/
def divPMatrixM {p : ℕ} {f : ℤ[X]} {n r s : ℕ}
    (X : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin r) (Fin s) (ResField p f)) :=
  buildMatrixM fun i j => FreeM.lift (.op (.divPOp (X i j)))

private theorem eval_divPMatrixM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (X : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (divPMatrixM (n := n) X).eval (galoisRingBBOracle hf hirr A) =
      Matrix.of fun i j => divP p f hf (X i j) := by
  ext i j; simp [divPMatrixM, eval_buildMatrixM]

private theorem cost_divPMatrixM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (divPMatrixM (n := n) X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) =
      r * s := by
  simp [divPMatrixM, cost_buildMatrixM]

/-- Entrywise subtraction over `GR(p^2, d)`. -/
def grMatSubM {p : ℕ} {f : ℤ[X]} {n r s : ℕ}
    (X Y : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :=
  buildMatrixM fun i j => FreeM.lift (.op (.ringSub (X i j) (Y i j)))

private theorem eval_grMatSubM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (X Y : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (grMatSubM (n := n) X Y).eval (galoisRingBBOracle hf hirr A) = X - Y := by
  ext i j; simp [grMatSubM, eval_buildMatrixM]

private theorem cost_grMatSubM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X Y : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (grMatSubM (n := n) X Y).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) =
      r * s := by
  simp [grMatSubM, cost_buildMatrixM]

/-- Compute `X + (p : GR(p^2, d)) • Y` entrywise in `2 * r * s` ring operations. -/
noncomputable def grMatAddMulPM {p : ℕ} {f : ℤ[X]} {n r s : ℕ}
    (X Y : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :=
  buildMatrixM fun i j => do
    let py ← FreeM.lift (.op (.ringMul (p : GaloisRing p 2 f) (Y i j)))
    FreeM.lift (.op (.ringAdd (X i j) py))

private theorem eval_grMatAddMulPM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (X Y : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (grMatAddMulPM (n := n) X Y).eval (galoisRingBBOracle hf hirr A) =
      X + (p : GaloisRing p 2 f) • Y := by
  ext i j; simp [grMatAddMulPM, eval_buildMatrixM, smul_eq_mul]

private theorem cost_grMatAddMulPM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n r s : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X Y : Matrix (Fin r) (Fin s) (GaloisRing p 2 f)) :
    (grMatAddMulPM (n := n) X Y).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) =
      2 * (r * s) := by
  simp only [grMatAddMulPM, cost_buildMatrixM, cost_bind, cost_lift, galoisRingBBWeight_op,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Oracle implementations for `A₀`, `A₁`, `A' = P A Q`, `B₀`, Hensel solve, and `T` -/

/-- Block oracle for `A₀ = A mod p` on `n × 1` columns (`Step A2`). -/
def applyA0BlockM {p : ℕ} {f : ℤ[X]} {n : ℕ}
    (X : Matrix (Fin n) (Fin 1) (ResField p f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin n) (Fin 1) (ResField p f)) := do
  let Xl ← liftMatrixM X
  let AX ← applyMatBlockGR Xl
  residueMatrixM AX

/-- `applyA0BlockM` evaluates to `(A mod p) * X`. -/
theorem eval_applyA0BlockM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (X : Matrix (Fin n) (Fin 1) (ResField p f)) :
    (applyA0BlockM X).eval (galoisRingBBOracle hf hirr A) =
      A.map (GaloisRing.residue p 2 f) * X := by
  simp only [applyA0BlockM, eval_bind, eval_liftMatrixM, eval_applyMatBlockGR, eval_residueMatrixM,
    Matrix.map_mul]
  congr 1
  ext i j; simp

/-- `applyA0BlockM` costs `L + 2 * n` operations in `GaloisRingBBQuery`. -/
theorem cost_applyA0BlockM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X : Matrix (Fin n) (Fin 1) (ResField p f)) :
    (applyA0BlockM X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) = L + 2 * n := by
  simp only [applyA0BlockM, cost_bind, cost_liftMatrixM, cost_applyMatBlockGR, cost_residueMatrixM]
  ring

/-- Block oracle for `A₁ = A / p mod p` on `n × 1` columns when `A ≡ 0 (mod p)` (`Step A4`). -/
def applyA1BlockM {p : ℕ} {f : ℤ[X]} {n : ℕ}
    (X : Matrix (Fin n) (Fin 1) (ResField p f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin n) (Fin 1) (ResField p f)) := do
  let Xl ← liftMatrixM X
  let AX ← applyMatBlockGR Xl
  divPMatrixM AX

/-- `applyA1BlockM` evaluates to `(A / p mod p) * X` whenever `A ≡ 0 (mod p)`. -/
theorem eval_applyA1BlockM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (hA0 : A.map (GaloisRing.residue p 2 f) = 0)
    (X : Matrix (Fin n) (Fin 1) (ResField p f)) :
    (applyA1BlockM X).eval (galoisRingBBOracle hf hirr A) =
      (Matrix.of fun i j => divP p f hf (A i j)) * X := by
  simp only [applyA1BlockM, eval_bind, eval_liftMatrixM, eval_applyMatBlockGR, eval_divPMatrixM]
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  have hres0 : ∀ l : Fin n, GaloisRing.residue p 2 f (A i l) = 0 := fun l => by
    have := congrFun (congrFun hA0 i) l
    simpa [Matrix.map_apply] using this
  rw [divP_sum p f hf Finset.univ _ (fun l _ => by rw [map_mul, hres0 l, zero_mul])]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [divP_mul_right p f hf (hres0 l), Matrix.map_apply, residue_liftRing]

/-- `applyA1BlockM` costs `L + 2 * n` operations in `GaloisRingBBQuery`. -/
theorem cost_applyA1BlockM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (X : Matrix (Fin n) (Fin 1) (ResField p f)) :
    (applyA1BlockM X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) = L + 2 * n := by
  simp only [applyA1BlockM, cost_bind, cost_liftMatrixM, cost_applyMatBlockGR, cost_divPMatrixM]
  ring

/-- Apply the lifted Beneš preconditioner `A' = P * A * Q` to an `n × t` block over `GR(p^2, d)`. -/
def applyPrecondGRBlockM {p : ℕ} {f : ℤ[X]} {n t : ℕ}
    (θ : BenesPair n (GaloisRing p 2 f))
    (X : Matrix (Fin n) (Fin t) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin n) (Fin t) (GaloisRing p 2 f)) := do
  let x1 ← applyBenesGRBlockM n θ.2 X
  let x2 ← applyMatBlockGR x1
  applyBenesGRBlockM n θ.1 x2

private theorem eval_applyPrecondGRBlockM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n t : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (θ : BenesPair n (GaloisRing p 2 f))
    (X : Matrix (Fin n) (Fin t) (GaloisRing p 2 f)) :
    (applyPrecondGRBlockM θ X).eval (galoisRingBBOracle hf hirr A) =
      (benesMat n θ.1 * A * benesMat n θ.2) * X := by
  simp only [applyPrecondGRBlockM, eval_bind, eval_applyBenesGRBlockM, eval_applyMatBlockGR,
    Matrix.mul_assoc]

private theorem cost_applyPrecondGRBlockM_le {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n t : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (θ : BenesPair n (GaloisRing p 2 f))
    (X : Matrix (Fin n) (Fin t) (GaloisRing p 2 f)) :
    (applyPrecondGRBlockM θ X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) ≤
      t * L + 12 * n * t * Nat.clog 2 n := by
  simp only [applyPrecondGRBlockM, cost_bind, cost_applyMatBlockGR]
  have h1 := cost_applyBenesGRBlockM_le hf hirr A L θ.2 X
  have h2 := cost_applyBenesGRBlockM_le hf hirr A L θ.1
    ((applyMatBlockGR ((applyBenesGRBlockM n θ.2 X).eval (galoisRingBBOracle hf hirr A))).eval
      (galoisRingBBOracle hf hirr A))
  have h6 : 6 * n * t * Nat.clog 2 n + 6 * n * t * Nat.clog 2 n = 12 * n * t * Nat.clog 2 n := by
    ring
  omega

/-- Zero-pad an `a × t` matrix into the top `a` rows of an `n × t` matrix (`a + k = n`). -/
private def padTopGR {R : Type*} [Zero R] {a k n t : ℕ} (h : a + k = n)
    (X : Matrix (Fin a) (Fin t) R) : Matrix (Fin n) (Fin t) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  Matrix.of fun r c =>
    match e.symm r with
    | Sum.inl i => X i c
    | Sum.inr _ => 0

/-- Zero-pad a `k × t` matrix into the bottom `k` rows of an `n × t` matrix (`a + k = n`). -/
private def padBotGR {R : Type*} [Zero R] {a k n t : ℕ} (h : a + k = n)
    (X : Matrix (Fin k) (Fin t) R) : Matrix (Fin n) (Fin t) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  Matrix.of fun r c =>
    match e.symm r with
    | Sum.inl _ => 0
    | Sum.inr i => X i c

/-- Extract the top `a` rows of an `n × t` matrix (`a + k = n`). -/
private def sliceTopGR {R : Type*} {a k n t : ℕ} (h : a + k = n)
    (X : Matrix (Fin n) (Fin t) R) : Matrix (Fin a) (Fin t) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  Matrix.of fun i c => X (e (Sum.inl i)) c

/-- Extract the bottom `k` rows of an `n × t` matrix (`a + k = n`). -/
private def sliceBotGR {R : Type*} {a k n t : ℕ} (h : a + k = n)
    (X : Matrix (Fin n) (Fin t) R) : Matrix (Fin k) (Fin t) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  Matrix.of fun i c => X (e (Sum.inr i)) c

private theorem sliceTopGR_mul_padTopGR {R : Type*} [Semiring R] {a k n t : ℕ} (h : a + k = n)
    (M : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin a) (Fin t) R) :
    sliceTopGR h (M * padTopGR h X) = topLeftBlock h M * X := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  ext i c
  simp only [sliceTopGR, Matrix.of_apply, Matrix.mul_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have h0 : (∑ j : Fin k, M (e (Sum.inl i)) (e (Sum.inr j)) *
      padTopGR h X (e (Sum.inr j)) c) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [padTopGR, e]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [padTopGR, topLeftBlock_apply, e]

private theorem sliceBotGR_mul_padTopGR {R : Type*} [Semiring R] {a k n t : ℕ} (h : a + k = n)
    (M : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin a) (Fin t) R) :
    sliceBotGR h (M * padTopGR h X) = botLeftBlock h M * X := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  ext i c
  simp only [sliceBotGR, Matrix.of_apply, Matrix.mul_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have h0 : (∑ j : Fin k, M (e (Sum.inr i)) (e (Sum.inr j)) *
      padTopGR h X (e (Sum.inr j)) c) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [padTopGR, e]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [padTopGR, botLeftBlock_apply', e]

private theorem sliceTopGR_mul_padBotGR {R : Type*} [Semiring R] {a k n t : ℕ} (h : a + k = n)
    (M : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin k) (Fin t) R) :
    sliceTopGR h (M * padBotGR h X) = topRightBlock h M * X := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  ext i c
  simp only [sliceTopGR, Matrix.of_apply, Matrix.mul_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have h0 : (∑ j : Fin a, M (e (Sum.inl i)) (e (Sum.inl j)) *
      padBotGR h X (e (Sum.inl j)) c) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [padBotGR, e]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [padBotGR, topRightBlock_apply', e]

private theorem sliceBotGR_mul_padBotGR {R : Type*} [Semiring R] {a k n t : ℕ} (h : a + k = n)
    (M : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin k) (Fin t) R) :
    sliceBotGR h (M * padBotGR h X) = botRightBlock h M * X := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  ext i c
  simp only [sliceBotGR, Matrix.of_apply, Matrix.mul_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have h0 : (∑ j : Fin a, M (e (Sum.inr i)) (e (Sum.inl j)) *
      padBotGR h X (e (Sum.inl j)) c) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [padBotGR, e]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [padBotGR, botRightBlock_apply, e]

/-- Block oracle for `B₀ = B mod p` on `a × t` blocks in `GaloisRingBBQuery p f n`. -/
noncomputable def applyB0BlockM {p : ℕ} {f : ℤ[X]} {a k n t : ℕ} (h : a + k = n)
    (θ : BenesPair n (GaloisRing p 2 f))
    (X : Matrix (Fin a) (Fin t) (ResField p f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin a) (Fin t) (ResField p f)) := do
  let Xl ← liftMatrixM X
  let Y ← applyPrecondGRBlockM θ (padTopGR h Xl)
  residueMatrixM (sliceTopGR h Y)

private theorem eval_applyB0BlockM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    {a k n t : ℕ} (h : a + k = n) (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (θ : BenesPair n (GaloisRing p 2 f)) (X : Matrix (Fin a) (Fin t) (ResField p f)) :
    (applyB0BlockM h θ X).eval (galoisRingBBOracle hf hirr A) =
      (topLeftBlock h (benesMat n θ.1 * A * benesMat n θ.2)).map (GaloisRing.residue p 2 f) *
        X := by
  simp only [applyB0BlockM, eval_bind, eval_liftMatrixM, eval_applyPrecondGRBlockM,
    eval_residueMatrixM, sliceTopGR_mul_padTopGR, Matrix.map_mul]
  congr 1
  ext i j; simp

private theorem cost_applyB0BlockM_le {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    {a k n t : ℕ} (h : a + k = n) (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (θ : BenesPair n (GaloisRing p 2 f)) (X : Matrix (Fin a) (Fin t) (ResField p f)) :
    (applyB0BlockM h θ X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) ≤
      t * L + 12 * n * t * Nat.clog 2 n + 2 * a * t := by
  simp only [applyB0BlockM, cost_bind, cost_liftMatrixM, cost_residueMatrixM]
  have hp := cost_applyPrecondGRBlockM_le hf hirr A L θ
    (padTopGR h ((liftMatrixM (n := n) X).eval (galoisRingBBOracle hf hirr A)))
  have h2 : a * t + a * t = 2 * a * t := by ring
  omega

/-- Single-sided sparse-block solver `solveB0M` for `B₀ * X = R` compiled into
`GaloisRingBBQuery p f n`. -/
noncomputable def solveB0M {a k n t : ℕ} (h : a + k = n) (ha : 1 ≤ a) (ht : 1 ≤ t)
    {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c : ℝ} (hmm : HasMatMulBound (ResField p f) ω c)
    (θ : BenesPair n (GaloisRing p 2 f))
    (randB : EggsvSolveRand (paddedBlockCount a t) t (ResField p f))
    (R : Matrix (Fin a) (Fin t) (ResField p f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin a) (Fin t) (ResField p f)) := do
  let oX ← compileFieldBBToGR (applyB0BlockM h θ) (eggsvSolveTrialM hmm ha ht R randB)
  pure (oX.getD 0)

/-- Carry-safe two-step Hensel solver (`main.tex:945-985`) in `GaloisRingBBQuery p f n`. -/
noncomputable def henselSolveM {a k n t : ℕ} (h : a + k = n) (ha : 1 ≤ a) (ht : 1 ≤ t)
    {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c : ℝ} (hmm : HasMatMulBound (ResField p f) ω c)
    (θ : BenesPair n (GaloisRing p 2 f))
    (randB : EggsvSolveRand (paddedBlockCount a t) t (ResField p f))
    (U : Matrix (Fin a) (Fin t) (GaloisRing p 2 f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin a) (Fin t) (GaloisRing p 2 f)) := do
  let U₀ ← residueMatrixM U
  let Y₀ ← solveB0M h ha ht hmm θ randB U₀
  let Y₀_lift ← liftMatrixM Y₀
  let AY₀ ← applyPrecondGRBlockM θ (padTopGR h Y₀_lift)
  let W ← grMatSubM U (sliceTopGR h AY₀)
  let W₁ ← divPMatrixM W
  let Y₁ ← solveB0M h ha ht hmm θ randB W₁
  let Y₁_lift ← liftMatrixM Y₁
  grMatAddMulPM Y₀_lift Y₁_lift

/-- Carry-safe divided Schur complement block oracle `X ↦ T * X` (`main.tex:1039-1076`) in
`GaloisRingBBQuery p f n`. -/
noncomputable def tOracleM {a k n t : ℕ} (h : a + k = n) (ha : 1 ≤ a) (ht : 1 ≤ t)
    {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c : ℝ} (hmm : HasMatMulBound (ResField p f) ω c)
    (θ : BenesPair n (GaloisRing p 2 f))
    (randB : EggsvSolveRand (paddedBlockCount a t) t (ResField p f))
    (X : Matrix (Fin k) (Fin t) (ResField p f)) :
    FreeM (GaloisRingBBQuery p f n) (Matrix (Fin k) (Fin t) (ResField p f)) := do
  let X_lift ← liftMatrixM X
  let AX ← applyPrecondGRBlockM θ (padBotGR h X_lift)
  let U := sliceTopGR h AX
  let EX := sliceBotGR h AX
  let Y ← henselSolveM h ha ht hmm θ randB U
  let AY ← applyPrecondGRBlockM θ (padTopGR h Y)
  let DY := sliceBotGR h AY
  let Z_bot ← grMatSubM EX DY
  divPMatrixM Z_bot

/-- `tOracleM` evaluates identically to `tOracle` using `eggsvSolveTrialM` for `B₀`. -/
theorem eval_tOracleM {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c : ℝ} (hmm : HasMatMulBound (ResField p f) ω c)
    {a k n t : ℕ} (h : a + k = n) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
    (θ : BenesPair n (GaloisRing p 2 f))
    (randB : EggsvSolveRand (paddedBlockCount a t) t (ResField p f))
    (X : Matrix (Fin k) (Fin t) (ResField p f)) :
    let A' := benesMat n θ.1 * A * benesMat n θ.2
    let B := topLeftBlock h A'
    let C := topRightBlock h A'
    let D := botLeftBlock h A'
    let E := botRightBlock h A'
    let B₀ := B.map (GaloisRing.residue p 2 f)
    (tOracleM h ha ht hmm θ randB X).eval (galoisRingBBOracle hf hirr A) =
      tOracle hf B C D E
        (fun R => ((eggsvSolveTrialM hmm ha ht R randB).eval (fieldBBOracle B₀)).getD 0) X := by
  intro A' B C D E B₀
  have hsolve_eval : ∀ R,
      (solveB0M h ha ht hmm θ randB R).eval (galoisRingBBOracle hf hirr A) =
        ((eggsvSolveTrialM hmm ha ht R randB).eval (fieldBBOracle B₀)).getD 0 := fun R => by
    simp only [solveB0M, eval_bind, eval_pure,
      eval_compileFieldBBToGR hf hirr A B₀ (applyB0BlockM h θ) (eval_applyB0BlockM hf hirr h A θ)]
  have hhensel_eval : ∀ U,
      (henselSolveM h ha ht hmm θ randB U).eval (galoisRingBBOracle hf hirr A) =
        henselSolve hf B U
          (fun R => ((eggsvSolveTrialM hmm ha ht R randB).eval (fieldBBOracle B₀)).getD 0) :=
    fun U => by
      simp only [henselSolveM, henselSolve_eq_lifts, eval_bind, eval_residueMatrixM, hsolve_eval,
        eval_liftMatrixM, eval_applyPrecondGRBlockM, sliceTopGR_mul_padTopGR, eval_grMatSubM,
        eval_divPMatrixM, eval_grMatAddMulPM]
      rfl
  simp only [tOracleM, tOracle_eq_hensel, eval_bind, eval_liftMatrixM,
    eval_applyPrecondGRBlockM, sliceTopGR_mul_padBotGR, sliceBotGR_mul_padBotGR, hhensel_eval,
    sliceBotGR_mul_padTopGR, eval_grMatSubM, eval_divPMatrixM]
  rfl

/-! ### Explicit polylogarithmic & failure-probability envelopes -/

/-- Inner polylogarithmic factor `((4 + ⌈log₂(2n)⌉)^2 * (⌈log₂(2n+2)⌉ + 1)^3 * (⌈log₂(2n)⌉ + 1))`
shared across the Hensel solver and binary-search complexity bounds. -/
@[expose] def snfInnerPolylog (n : ℕ) : ℝ :=
  ((4 + Nat.clog 2 (2 * n) : ℕ) : ℝ) ^ 2 *
  ((Nat.clog 2 (2 * n + 2) + 1 : ℕ) : ℝ) ^ 3 *
  ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ)

/-- Polylogarithmic factor in `n` appearing in Theorem 7.3 (`thm:main-complexity`). -/
@[expose] def snfPolylog (n : ℕ) : ℝ :=
  ((Nat.log 2 n + 1 : ℕ) : ℝ) * snfInnerPolylog n

/-- Product factorization of `snfPolylog`. -/
theorem snfPolylog_eq (n : ℕ) :
    snfPolylog n = ((Nat.log 2 n + 1 : ℕ) : ℝ) * snfInnerPolylog n :=
  rfl

/-- `snfInnerPolylog n ≥ 1` for every `n`. -/
theorem one_le_snfInnerPolylog (n : ℕ) : 1 ≤ snfInnerPolylog n := by
  unfold snfInnerPolylog
  have h1 : (1 : ℝ) ≤ ((4 + Nat.clog 2 (2 * n) : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((4 + Nat.clog 2 (2 * n) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
    nlinarith
  have h2 : (1 : ℝ) ≤ ((Nat.clog 2 (2 * n + 2) + 1 : ℕ) : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ ((Nat.clog 2 (2 * n + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    exact one_le_pow₀ this
  have h3 : (1 : ℝ) ≤ ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

/-- `Nat.clog 2 m + 1 ≤ snfInnerPolylog n` whenever `m ≤ 2 * n`. -/
theorem clog_le_snfInnerPolylog {m n : ℕ} (hmn : m ≤ 2 * n) :
    ((Nat.clog 2 m + 1 : ℕ) : ℝ) ≤ snfInnerPolylog n := by
  unfold snfInnerPolylog
  have h1 : (1 : ℝ) ≤ ((4 + Nat.clog 2 (2 * n) : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((4 + Nat.clog 2 (2 * n) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
    nlinarith
  have h2 : (1 : ℝ) ≤ ((Nat.clog 2 (2 * n + 2) + 1 : ℕ) : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ ((Nat.clog 2 (2 * n + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    exact one_le_pow₀ this
  have h3 : ((Nat.clog 2 m + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hmn) 1
  have h12 : (1 : ℝ) ≤ ((4 + Nat.clog 2 (2 * n) : ℕ) : ℝ) ^ 2 *
      ((Nat.clog 2 (2 * n + 2) + 1 : ℕ) : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le h1 h2
  have hnn : 0 ≤ ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Monotonicity of the MBA polylogarithmic factor for `q ≤ 2 * n`. -/
theorem polylog_q_le_snfInnerPolylog {q n : ℕ} (hqn : q ≤ 2 * n) :
    ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
      ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
      ((Nat.clog 2 q + 1 : ℕ) : ℝ) ≤ snfInnerPolylog n := by
  unfold snfInnerPolylog
  have h1 : ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 ≤ ((4 + Nat.clog 2 (2 * n) : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_left (Nat.clog_mono_right 2 hqn) 4) 2
  have h2 : ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
      ((Nat.clog 2 (2 * n + 2) + 1 : ℕ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1) 3
  have h3 : ((Nat.clog 2 q + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hqn) 1
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
    (by positivity) (by positivity)

/-- Failure-probability numerator for the full Algorithm A1–A9 (union bound over Steps A2, A4,
A5, A7, and A8), polynomial `O(n^4 (log n)^2)` so `d = O(log n + log(1/ε))`. -/
@[expose] def snfFailNum (n : ℕ) : ℕ :=
  3 * (Nat.log 2 n + 1) * (12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1) +
  12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1

/-- Explicit sum expansion of `snfFailNum`. -/
theorem snfFailNum_eq (n : ℕ) :
    snfFailNum n =
      3 * (Nat.log 2 n + 1) * (12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1) +
      12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1 :=
  rfl

/-- Explicit working-ring cost envelope for Theorem 7.3 (`thm:main-complexity`):
`softO(n^{3 - 1/(ω - 1)})` operations over `Rhat = GR(p^2, d)`. -/
@[expose] noncomputable def mainSnfWorkingCost (ω c L_factor : ℝ) (n : ℕ) : ℝ :=
  7680000 * L_factor * c * snfPolylog n *
    (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω

/-- Explicit product formula for `mainSnfWorkingCost`. -/
theorem mainSnfWorkingCost_eq (ω c L_factor : ℝ) (n : ℕ) :
    mainSnfWorkingCost ω c L_factor n =
      7680000 * L_factor * c * snfPolylog n *
        (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω :=
  rfl

/-- Auxiliary inequality: a product of three factors `≥ 1` dominates `1` and each factor. -/
theorem le_triple_prod {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    1 ≤ x * y * z ∧ x ≤ x * y * z ∧ y ≤ x * y * z ∧ z ≤ x * y * z := by
  have hxy : 1 ≤ x * y := by nlinarith
  have hyz : 1 ≤ y * z := by nlinarith
  have hxz : 1 ≤ x * z := by nlinarith
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Worst-case cost bound of `tOracleM` -/

private theorem alg_solveB0_term1 {Lf c P a n : ℝ}
    (hLf : 1 ≤ Lf) (hc : 1 ≤ c) (hP : 1 ≤ P) (ha : 0 ≤ a) (hn : 0 ≤ n) :
    8 * a * (Lf * n + 12 * n * P + 2 * a) ≤ 120 * (Lf * c * P) * (a * n + a ^ 2) := by
  obtain ⟨h1, hLfM, _, hPM⟩ := le_triple_prod hLf hc hP
  have han : 0 ≤ a * n := mul_nonneg ha hn
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  set M := Lf * c * P
  have h_a : Lf * (a * n) ≤ M * (a * n) := mul_le_mul_of_nonneg_right hLfM han
  have h_b : P * (a * n) ≤ M * (a * n) := mul_le_mul_of_nonneg_right hPM han
  have h_c : a ^ 2 ≤ M * a ^ 2 := by nlinarith
  have h_d : 0 ≤ M * (a * n) := by nlinarith
  have h_e : 0 ≤ M * a ^ 2 := by nlinarith
  linarith

private theorem alg_solveB0_combine {M an a2 atw T1 T2 T3 : ℝ}
    (hM : 0 ≤ M) (han : 0 ≤ an) (ha2 : 0 ≤ a2) (hatw : 0 ≤ atw)
    (h1 : T1 ≤ 120 * M * (an + a2)) (h2 : T2 ≤ 288 * M * a2) (h3 : T3 ≤ 240000 * M * atw) :
    T1 + T2 + T3 ≤ 240000 * M * (an + a2 + atw) := by
  have hMan : 0 ≤ M * an := mul_nonneg hM han
  have hMa2 : 0 ≤ M * a2 := mul_nonneg hM ha2
  have hMatw : 0 ≤ M * atw := mul_nonneg hM hatw
  linarith

private theorem alg_tOracle_combine {M nt an a2 atw s1 s2 p1 p2 p3 kt at_ : ℝ}
    (hM : 1 ≤ M) (hnt : 0 ≤ nt) (hkt : kt ≤ nt) (hat : at_ ≤ nt)
    (hs1 : s1 ≤ 240000 * M * (an + a2 + atw))
    (hs2 : s2 ≤ 240000 * M * (an + a2 + atw))
    (hp1 : p1 ≤ 13 * M * nt) (hp2 : p2 ≤ 13 * M * nt) (hp3 : p3 ≤ 13 * M * nt) :
    kt + p1 + at_ + s1 + at_ + p2 + at_ + at_ + s2 + at_ + 2 * at_ + p3 + kt + kt ≤
      480000 * M * (nt + an + a2 + atw) := by
  have hMnt : nt ≤ M * nt := by nlinarith
  linarith

/-- Pointwise worst-case working-ring cost bound of `tOracleM` for any `θ`, `randB`, and `X`. -/
theorem cost_tOracleM_le {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c L_factor : ℝ} (hmm : HasMatMulBound (ResField p f) ω c)
    (hω : 2 ≤ ω) (hc : 1 ≤ c) (hLf : 1 ≤ L_factor)
    {a k n t : ℕ} (h : a + k = n) (ha : 1 ≤ a) (ht : 1 ≤ t) (hta : t ≤ a)
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (hL : (L : ℝ) ≤ L_factor * (n : ℝ))
    (θ : BenesPair n (GaloisRing p 2 f))
    (randB : EggsvSolveRand (paddedBlockCount a t) t (ResField p f))
    (X : Matrix (Fin k) (Fin t) (ResField p f)) :
    (((tOracleM h ha ht hmm θ randB X).cost (galoisRingBBOracle hf hirr A)
      (galoisRingBBWeight L) : ℕ) : ℝ) ≤
      480000 * L_factor * c * snfInnerPolylog n *
        ((n : ℝ) * (t : ℝ) + (a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (t : ℝ) ^ (ω - 1)) := by
  have hP1 : 1 ≤ snfInnerPolylog n := one_le_snfInnerPolylog n
  have han : a ≤ n := by omega
  have hkn : k ≤ n := by omega
  have haR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
  have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hclog_n : (Nat.clog 2 n : ℝ) ≤ snfInnerPolylog n :=
    (Nat.cast_le.mpr (Nat.le_succ _)).trans (clog_le_snfInnerPolylog (by omega : n ≤ 2 * n))
  -- Step 1: bound `solveB0M` cost uniformly over all RHS `R`
  let C_B0 : ℕ := t * L + 12 * n * t * Nat.clog 2 n + 2 * a * t
  have hsolve_le : ∀ R : Matrix (Fin a) (Fin t) (ResField p f),
      (((solveB0M h ha ht hmm θ randB R).cost (galoisRingBBOracle hf hirr A)
        (galoisRingBBWeight L) : ℕ) : ℝ) ≤
        240000 * (L_factor * c * snfInnerPolylog n) *
          ((a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (t : ℝ) ^ (ω - 1)) := by
    intro R
    simp only [solveB0M, cost_bind, cost_pure, add_zero]
    have hcomp := cost_compileFieldBBToGR_fun_le hf hirr A L C_B0 (applyB0BlockM h θ)
      (cost_applyB0BlockM_le hf hirr h A L θ) (eggsvSolveTrialM hmm ha ht R randB)
    have hcore := cost_eggsvSolveTrialM_fun_le hmm hω hc ha ht
      (fun Z => (applyB0BlockM h θ Z).eval (galoisRingBBOracle hf hirr A)) C_B0 R randB
    rw [eggsvPadCostBound_eq] at hcore
    refine (show (_ : ℝ) ≤ _ by exact_mod_cast hcomp).trans (hcore.trans ?_)
    let qa := paddedBlockCount a t
    have hspec := paddedBlockCount_spec ha ht
    have hqat_le : qa * t ≤ 2 * a := by
      have h2 : qa * t ≤ a + t - 1 := hspec.2.2
      omega
    have hqa_le : qa ≤ 2 * n := (paddedBlockCount_le_self ha ht).trans (by omega)
    have hqatR : ((qa * t : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hqat_le
    have hterm1 : 4 * (qa : ℝ) * (C_B0 : ℝ) ≤
        120 * (L_factor * c * snfInnerPolylog n) * ((a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2) := by
      have hC_B0 : (C_B0 : ℝ) ≤
          L_factor * (n : ℝ) * (t : ℝ) + 12 * (n : ℝ) * (t : ℝ) * snfInnerPolylog n +
            2 * (a : ℝ) * (t : ℝ) := by
        have h1 : (t : ℝ) * (L : ℝ) ≤ L_factor * (n : ℝ) * (t : ℝ) := by
          have := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (t : ℝ) by positivity)
          linarith
        have h2 : 12 * (n : ℝ) * (t : ℝ) * (Nat.clog 2 n : ℝ) ≤
            12 * (n : ℝ) * (t : ℝ) * snfInnerPolylog n := by
          have := mul_le_mul_of_nonneg_left hclog_n
            (show (0 : ℝ) ≤ 12 * (n : ℝ) * (t : ℝ) by positivity)
          linarith
        simp only [C_B0]; push_cast; linarith
      have hmul : 4 * (qa : ℝ) * (C_B0 : ℝ) ≤
          4 * ((qa * t : ℕ) : ℝ) *
            (L_factor * (n : ℝ) + 12 * (n : ℝ) * snfInnerPolylog n + 2 * (a : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hC_B0 (show (0 : ℝ) ≤ 4 * (qa : ℝ) by positivity)
        have h2 : 4 * (qa : ℝ) *
              (L_factor * (n : ℝ) * (t : ℝ) + 12 * (n : ℝ) * (t : ℝ) * snfInnerPolylog n +
                2 * (a : ℝ) * (t : ℝ)) =
            4 * ((qa * t : ℕ) : ℝ) *
              (L_factor * (n : ℝ) + 12 * (n : ℝ) * snfInnerPolylog n + 2 * (a : ℝ)) := by
          push_cast; ring
        linarith
      have hqat_mul : 4 * ((qa * t : ℕ) : ℝ) *
            (L_factor * (n : ℝ) + 12 * (n : ℝ) * snfInnerPolylog n + 2 * (a : ℝ)) ≤
          8 * (a : ℝ) * (L_factor * (n : ℝ) + 12 * (n : ℝ) * snfInnerPolylog n + 2 * (a : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact hmul.trans
        (hqat_mul.trans (alg_solveB0_term1 hLf hc hP1 (by positivity) (by positivity)))
    have hterm2 : 72 * ((qa * t : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (qa * t) + 1 : ℕ) : ℝ) ≤
        288 * (L_factor * c * snfInnerPolylog n) * (a : ℝ) ^ 2 := by
      have hsq : ((qa * t : ℕ) : ℝ) ^ 2 ≤ 4 * (a : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hqatR 2
        linarith
      have hlog : ((Nat.clog 2 (qa * t) + 1 : ℕ) : ℝ) ≤ snfInnerPolylog n :=
        clog_le_snfInnerPolylog (hqat_le.trans (by omega))
      have hmul := mul_le_mul hsq hlog (by positivity) (by positivity)
      have hLc : 1 ≤ L_factor * c := by nlinarith
      have hPa2 : 0 ≤ snfInnerPolylog n * (a : ℝ) ^ 2 := by positivity
      have hscale : snfInnerPolylog n * (a : ℝ) ^ 2 ≤
          L_factor * c * (snfInnerPolylog n * (a : ℝ) ^ 2) := by nlinarith
      have hrhs : 288 * (L_factor * c * (snfInnerPolylog n * (a : ℝ) ^ 2)) =
          288 * (L_factor * c * snfInnerPolylog n) * (a : ℝ) ^ 2 := by ring
      linarith
    have hterm3 : 120000 * (qa : ℝ) * ((4 + Nat.clog 2 qa : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (qa + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 qa + 1 : ℕ) : ℝ) *
        (c * (t : ℝ) ^ ω) ≤
        240000 * (L_factor * c * snfInnerPolylog n) * ((a : ℝ) * (t : ℝ) ^ (ω - 1)) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hpow : (t : ℝ) ^ ω = (t : ℝ) * (t : ℝ) ^ (ω - 1) := by
        conv_lhs => rw [show ω = 1 + (ω - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
      have hq_pow : (qa : ℝ) * (c * (t : ℝ) ^ ω) ≤ 2 * (a : ℝ) * (c * (t : ℝ) ^ (ω - 1)) := by
        rw [hpow]
        have h1 : (qa : ℝ) * (c * ((t : ℝ) * (t : ℝ) ^ (ω - 1))) =
            ((qa * t : ℕ) : ℝ) * (c * (t : ℝ) ^ (ω - 1)) := by push_cast; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hqatR (by positivity)
      have hpoly := polylog_q_le_snfInnerPolylog hqa_le
      have hmul := mul_le_mul hpoly hq_pow (by positivity) (by positivity)
      have hnn : 0 ≤ snfInnerPolylog n * (2 * (a : ℝ) * (c * (t : ℝ) ^ (ω - 1))) := by positivity
      have hscale : snfInnerPolylog n * (2 * (a : ℝ) * (c * (t : ℝ) ^ (ω - 1))) ≤
          L_factor * (snfInnerPolylog n * (2 * (a : ℝ) * (c * (t : ℝ) ^ (ω - 1)))) := by nlinarith
      have hlhs : 120000 * (qa : ℝ) * ((4 + Nat.clog 2 qa : ℕ) : ℝ) ^ 2 *
            ((Nat.clog 2 (qa + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 qa + 1 : ℕ) : ℝ) *
            (c * (t : ℝ) ^ ω) =
          120000 * ((((4 + Nat.clog 2 qa : ℕ) : ℝ) ^ 2 *
            ((Nat.clog 2 (qa + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 qa + 1 : ℕ) : ℝ)) *
            ((qa : ℝ) * (c * (t : ℝ) ^ ω))) := by ring
      have hrhs : 120000 * (L_factor * (snfInnerPolylog n * (2 * (a : ℝ) *
            (c * (t : ℝ) ^ (ω - 1))))) =
          240000 * (L_factor * c * snfInnerPolylog n) * ((a : ℝ) * (t : ℝ) ^ (ω - 1)) := by ring
      linarith
    exact alg_solveB0_combine (by positivity) (by positivity) (by positivity) (by positivity)
      hterm1 hterm2 hterm3
  -- Step 2: sum all operations in `tOracleM` (2 `solveB0M` + 3 `applyPrecondGRBlockM` + linear ops)
  simp only [tOracleM, henselSolveM, cost_bind, eval_bind, cost_liftMatrixM, cost_residueMatrixM,
    cost_grMatSubM, cost_divPMatrixM, cost_grMatAddMulPM]
  set Xl := (liftMatrixM (n := n) X).eval (galoisRingBBOracle hf hirr A)
  set AX := (applyPrecondGRBlockM θ (padBotGR h Xl)).eval (galoisRingBBOracle hf hirr A)
  set U := sliceTopGR h AX
  set U₀ := (residueMatrixM (n := n) U).eval (galoisRingBBOracle hf hirr A)
  set Y₀ := (solveB0M h ha ht hmm θ randB U₀).eval (galoisRingBBOracle hf hirr A)
  set Y₀l := (liftMatrixM (n := n) Y₀).eval (galoisRingBBOracle hf hirr A)
  set AY₀ := (applyPrecondGRBlockM θ (padTopGR h Y₀l)).eval (galoisRingBBOracle hf hirr A)
  set W := (grMatSubM (n := n) U (sliceTopGR h AY₀)).eval (galoisRingBBOracle hf hirr A)
  set W₁ := (divPMatrixM (n := n) W).eval (galoisRingBBOracle hf hirr A)
  set Y₁ := (solveB0M h ha ht hmm θ randB W₁).eval (galoisRingBBOracle hf hirr A)
  set Y₁l := (liftMatrixM (n := n) Y₁).eval (galoisRingBBOracle hf hirr A)
  set Y := (grMatAddMulPM (n := n) Y₀l Y₁l).eval (galoisRingBBOracle hf hirr A)
  have hp1 := cost_applyPrecondGRBlockM_le hf hirr A L θ (padBotGR h Xl)
  have hp2 := cost_applyPrecondGRBlockM_le hf hirr A L θ (padTopGR h Y₀l)
  have hp3 := cost_applyPrecondGRBlockM_le hf hirr A L θ (padTopGR h Y)
  have hs1 := hsolve_le U₀
  have hs2 := hsolve_le W₁
  obtain ⟨hM1, hMLf, _, hMP⟩ := le_triple_prod hLf hc hP1
  have hpR : ((t * L + 12 * n * t * Nat.clog 2 n : ℕ) : ℝ) ≤
      13 * (L_factor * c * snfInnerPolylog n) * ((n : ℝ) * (t : ℝ)) := by
    have h1 : (t : ℝ) * (L : ℝ) ≤ L_factor * ((n : ℝ) * (t : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (t : ℝ) by positivity)
      linarith
    have h2 : 12 * (n : ℝ) * (t : ℝ) * (Nat.clog 2 n : ℝ) ≤
        12 * snfInnerPolylog n * ((n : ℝ) * (t : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hclog_n
        (show (0 : ℝ) ≤ 12 * (n : ℝ) * (t : ℝ) by positivity)
      linarith
    have hnt_nn : 0 ≤ (n : ℝ) * (t : ℝ) := by positivity
    have h1' : L_factor * ((n : ℝ) * (t : ℝ)) ≤
        (L_factor * c * snfInnerPolylog n) * ((n : ℝ) * (t : ℝ)) :=
      mul_le_mul_of_nonneg_right hMLf hnt_nn
    have h2' : snfInnerPolylog n * ((n : ℝ) * (t : ℝ)) ≤
        (L_factor * c * snfInnerPolylog n) * ((n : ℝ) * (t : ℝ)) :=
      mul_le_mul_of_nonneg_right hMP hnt_nn
    push_cast; linarith
  have hp1R : (((applyPrecondGRBlockM θ (padBotGR h Xl)).cost
      (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) : ℕ) : ℝ) ≤
      13 * (L_factor * c * snfInnerPolylog n) * ((n : ℝ) * (t : ℝ)) :=
    (show (_ : ℝ) ≤ _ by exact_mod_cast hp1).trans hpR
  have hp2R : (((applyPrecondGRBlockM θ (padTopGR h Y₀l)).cost
      (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) : ℕ) : ℝ) ≤
      13 * (L_factor * c * snfInnerPolylog n) * ((n : ℝ) * (t : ℝ)) :=
    (show (_ : ℝ) ≤ _ by exact_mod_cast hp2).trans hpR
  have hp3R : (((applyPrecondGRBlockM θ (padTopGR h Y)).cost
      (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) : ℕ) : ℝ) ≤
      13 * (L_factor * c * snfInnerPolylog n) * ((n : ℝ) * (t : ℝ)) :=
    (show (_ : ℝ) ≤ _ by exact_mod_cast hp3).trans hpR
  have hktR : (k : ℝ) * (t : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
    mul_le_mul_of_nonneg_right hkR (by positivity)
  have hatR : (a : ℝ) * (t : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
    mul_le_mul_of_nonneg_right haR (by positivity)
  have hcomb := alg_tOracle_combine hM1 (by positivity) hktR hatR hs1 hs2 hp1R hp2R hp3R
  have hassoc : 480000 * (L_factor * c * snfInnerPolylog n) *
        ((n : ℝ) * (t : ℝ) + (a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (t : ℝ) ^ (ω - 1)) =
      480000 * L_factor * c * snfInnerPolylog n *
        ((n : ℝ) * (t : ℝ) + (a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 + (a : ℝ) * (t : ℝ) ^ (ω - 1)) := by
    ring
  push_cast
  linarith

end Papers.arxiv_2607_05800
