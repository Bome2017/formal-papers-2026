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

public import Papers.arxiv_2607_05800.ArithModel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Galois Ring Query Monad and Simulation over `ℤ/p²ℤ`

This module defines the black-box query monads over the working Galois ring `Rhat = GR(p^2, d)`
(`GaloisRingBBQuery`) and over the base ring `R = ℤ/p²ℤ` (`BaseRingBBQuery`), together with an
explicit structural compiler `compileGaloisRingToBase` simulating every `GR(p^2, d)` and residue
field `𝔽_{p^d}` operation over `ℤ/p²ℤ`:

- polynomial addition/subtraction/negation in `O(d)` base-ring operations;
- polynomial multiplication modulo monic `f` in `O(d^2)` base-ring operations;
- residue-field inversion via binary exponentiation `a ↦ a^(p^d - 2)` in `O(d^3 log p)` base-ring
  operations;
- matrix-vector products `(A.map zmodToGaloisRing) *ᵥ v` in exactly `d` base-ring matrix-vector
  products `A *ᵥ v_k`.

This directly establishes the base-ring complexity transfer in Theorem 7.3 (`thm:main-complexity`,
`main.tex:1367-1372`).
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Polynomial BigOperators

/-! ### Galois ring and base ring (`ℤ/p²ℤ`) query monads -/

/-- Elementary operations in the working Galois ring `Rhat = GR(p^2, d)` and its residue field
`F = ResField p f`, each charged unit cost over `Rhat`. -/
inductive GaloisRingOpQuery (p : ℕ) (f : ℤ[X]) : Type → Type 1 where
  /-- Ring addition in `GR(p^2, d)`. -/
  | ringAdd (a b : GaloisRing p 2 f) : GaloisRingOpQuery p f (GaloisRing p 2 f)
  /-- Ring subtraction in `GR(p^2, d)`. -/
  | ringSub (a b : GaloisRing p 2 f) : GaloisRingOpQuery p f (GaloisRing p 2 f)
  /-- Ring negation in `GR(p^2, d)`. -/
  | ringNeg (a : GaloisRing p 2 f) : GaloisRingOpQuery p f (GaloisRing p 2 f)
  /-- Ring multiplication in `GR(p^2, d)`. -/
  | ringMul (a b : GaloisRing p 2 f) : GaloisRingOpQuery p f (GaloisRing p 2 f)
  /-- Zero test in `GR(p^2, d)`. -/
  | ringIsZero (a : GaloisRing p 2 f) : GaloisRingOpQuery p f Bool
  /-- Elementary field operation in the residue field `ResField p f`. -/
  | fieldOp {ι : Type} (q : FieldOpQuery (ResField p f) ι) : GaloisRingOpQuery p f ι
  /-- Reduction modulo `p`: `GR(p^2, d) → ResField p f`. -/
  | residueOp (a : GaloisRing p 2 f) : GaloisRingOpQuery p f (ResField p f)
  /-- Canonical lift `ResField p f → GR(p^2, d)`. -/
  | liftOp (a : ResField p f) : GaloisRingOpQuery p f (GaloisRing p 2 f)
  /-- Exact division by `p` modulo `p`: `GR(p^2, d) → ResField p f`. -/
  | divPOp (a : GaloisRing p 2 f) : GaloisRingOpQuery p f (ResField p f)

/-- Black-box query type over the working Galois ring `GR(p^2, d)`. -/
inductive GaloisRingBBQuery (p : ℕ) (f : ℤ[X]) (n : ℕ) : Type → Type 2 where
  /-- Elementary operation in `GR(p^2, d)` or its residue field. -/
  | op {ι : Type} (q : GaloisRingOpQuery p f ι) : GaloisRingBBQuery p f n ι
  /-- Matrix-vector product `v ↦ A *ᵥ v` over `GR(p^2, d)`. -/
  | matVec (v : Fin n → GaloisRing p 2 f) :
      GaloisRingBBQuery p f n (Fin n → GaloisRing p 2 f)

/-- Canonical oracle answering `GaloisRingOpQuery p f`. -/
noncomputable def galoisRingOpOracle {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    {ι : Type} → GaloisRingOpQuery p f ι → ι
  | _, .ringAdd a b => a + b
  | _, .ringSub a b => a - b
  | _, .ringNeg a => -a
  | _, .ringMul a b => a * b
  | _, .ringIsZero a => by classical exact decide (a = 0)
  | _, .fieldOp q => by
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      exact fieldOpOracle q
  | _, .residueOp a => GaloisRing.residue p 2 f a
  | _, .liftOp a => liftRing p f hf a
  | _, .divPOp a => divP p f hf a

/-- Canonical oracle answering `GaloisRingBBQuery p f n` for a matrix `A` over `GR(p^2, d)`. -/
noncomputable def galoisRingBBOracle {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) :
    {ι : Type} → GaloisRingBBQuery p f n ι → ι
  | _, .op q => galoisRingOpOracle hf hirr q
  | _, .matVec v => A.mulVec v

/-- Cost weight over the working ring `Rhat = GR(p^2, d)`: unit cost per ring/field op,
`L_ring` per matrix-vector product. -/
def galoisRingBBWeight {p : ℕ} {f : ℤ[X]} {n : ℕ} (L_ring : ℕ) :
    {ι : Type} → GaloisRingBBQuery p f n ι → ℕ
  | _, .op _ => 1
  | _, .matVec _ => L_ring

@[simp]
theorem galoisRingBBOracle_ringAdd {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (a b : GaloisRing p 2 f) :
    galoisRingBBOracle hf hirr A (.op (.ringAdd a b)) = a + b := by
  simp [galoisRingBBOracle, galoisRingOpOracle]

@[simp]
theorem galoisRingBBOracle_ringSub {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (a b : GaloisRing p 2 f) :
    galoisRingBBOracle hf hirr A (.op (.ringSub a b)) = a - b := by
  simp [galoisRingBBOracle, galoisRingOpOracle]

@[simp]
theorem galoisRingBBOracle_ringNeg {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (a : GaloisRing p 2 f) :
    galoisRingBBOracle hf hirr A (.op (.ringNeg a)) = -a := by
  simp [galoisRingBBOracle, galoisRingOpOracle]

@[simp]
theorem galoisRingBBOracle_ringMul {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (a b : GaloisRing p 2 f) :
    galoisRingBBOracle hf hirr A (.op (.ringMul a b)) = a * b := by
  simp [galoisRingBBOracle, galoisRingOpOracle]

@[simp]
theorem galoisRingBBOracle_residueOp {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (a : GaloisRing p 2 f) :
    galoisRingBBOracle hf hirr A (.op (.residueOp a)) = GaloisRing.residue p 2 f a := by
  simp [galoisRingBBOracle, galoisRingOpOracle]

@[simp]
theorem galoisRingBBOracle_liftOp {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (a : ResField p f) :
    galoisRingBBOracle hf hirr A (.op (.liftOp a)) = liftRing p f hf a := by
  simp [galoisRingBBOracle, galoisRingOpOracle]

@[simp]
theorem galoisRingBBOracle_divPOp {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (a : GaloisRing p 2 f) :
    galoisRingBBOracle hf hirr A (.op (.divPOp a)) = divP p f hf a := by
  simp [galoisRingBBOracle, galoisRingOpOracle]

@[simp]
theorem galoisRingBBOracle_matVec {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (v : Fin n → GaloisRing p 2 f) :
    galoisRingBBOracle hf hirr A (.matVec v) = A.mulVec v := by
  simp [galoisRingBBOracle]

@[simp]
theorem galoisRingBBWeight_op {p : ℕ} {f : ℤ[X]} {n : ℕ} (L_ring : ℕ)
    {ι : Type} (q : GaloisRingOpQuery p f ι) :
    galoisRingBBWeight (n := n) L_ring (.op q) = 1 := by
  simp [galoisRingBBWeight]

@[simp]
theorem galoisRingBBWeight_matVec {p : ℕ} {f : ℤ[X]} {n : ℕ} (L_ring : ℕ)
    (v : Fin n → GaloisRing p 2 f) :
    galoisRingBBWeight L_ring (.matVec v) = L_ring := by
  simp [galoisRingBBWeight]

/-- Embed a `FieldOpQuery (ResField p f)` program into `GaloisRingBBQuery p f n`. -/
def liftResFieldOp {p : ℕ} {f : ℤ[X]} {n : ℕ} {α : Type}
    (prog : FreeM (FieldOpQuery (ResField p f)) α) : FreeM (GaloisRingBBQuery p f n) α :=
  prog.liftM fun q => FreeM.lift (.op (.fieldOp q))

/-- Evaluating `liftResFieldOp` agrees with `fieldOpOracle`. -/
theorem eval_liftResFieldOp {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) {α : Type}
    (prog : FreeM (FieldOpQuery (ResField p f)) α) :
    have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
    (liftResFieldOp (n := n) prog).eval (galoisRingBBOracle hf hirr A) =
      prog.eval fieldOpOracle := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  induction prog with
  | pure a => rfl
  | lift_bind op cont ih =>
      simpa only [liftResFieldOp, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind, eval_lift,
        galoisRingBBOracle, galoisRingOpOracle] using ih (fieldOpOracle op)

/-- Cost of `liftResFieldOp` equals the field-operation count. -/
theorem cost_liftResFieldOp {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L_ring : ℕ) {α : Type}
    (prog : FreeM (FieldOpQuery (ResField p f)) α) :
    have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
    (liftResFieldOp (n := n) prog).cost (galoisRingBBOracle hf hirr A)
        (galoisRingBBWeight L_ring) =
      prog.countQueries fieldOpOracle := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  induction prog with
  | pure a => rfl
  | lift_bind op cont ih =>
      simpa only [liftResFieldOp, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind, cost_lift,
        eval_lift, galoisRingBBOracle, galoisRingOpOracle, galoisRingBBWeight,
        countQueries_eq_cost_one] using congrArg (1 + ·) (ih (fieldOpOracle op))

/-- Elementary operations in the base ring `R = ℤ/p²ℤ` and prime field `𝔽_p = ZMod p`. -/
inductive BaseRingOpQuery (p : ℕ) : Type → Type where
  /-- Addition in `ℤ/p²ℤ`. -/
  | add (a b : ZMod (p ^ 2)) : BaseRingOpQuery p (ZMod (p ^ 2))
  /-- Subtraction in `ℤ/p²ℤ`. -/
  | sub (a b : ZMod (p ^ 2)) : BaseRingOpQuery p (ZMod (p ^ 2))
  /-- Negation in `ℤ/p²ℤ`. -/
  | neg (a : ZMod (p ^ 2)) : BaseRingOpQuery p (ZMod (p ^ 2))
  /-- Multiplication in `ℤ/p²ℤ`. -/
  | mul (a b : ZMod (p ^ 2)) : BaseRingOpQuery p (ZMod (p ^ 2))
  /-- Zero test in `ℤ/p²ℤ`. -/
  | isZero (a : ZMod (p ^ 2)) : BaseRingOpQuery p Bool
  /-- Reduction `ℤ/p²ℤ → 𝔽_p`. -/
  | modP (a : ZMod (p ^ 2)) : BaseRingOpQuery p (ZMod p)
  /-- Canonical lift `𝔽_p → ℤ/p²ℤ`. -/
  | liftP (a : ZMod p) : BaseRingOpQuery p (ZMod (p ^ 2))
  /-- Exact division by `p` modulo `p`: `ℤ/p²ℤ → 𝔽_p`. -/
  | divP (a : ZMod (p ^ 2)) : BaseRingOpQuery p (ZMod p)

/-- Black-box query type over the base ring `R = ℤ/p²ℤ`. -/
inductive BaseRingBBQuery (p : ℕ) (n : ℕ) : Type → Type 1 where
  /-- Elementary base-ring operation (unit cost). -/
  | op {ι : Type} (q : BaseRingOpQuery p ι) : BaseRingBBQuery p n ι
  /-- Black-box matrix-vector product `v ↦ A *ᵥ v` over `ℤ/p²ℤ` (charged `L_base`). -/
  | matVec (v : Fin n → ZMod (p ^ 2)) : BaseRingBBQuery p n (Fin n → ZMod (p ^ 2))

/-- Canonical oracle answering `BaseRingOpQuery p`. -/
def baseRingOpOracle {p : ℕ} [Fact p.Prime] : {ι : Type} → BaseRingOpQuery p ι → ι
  | _, .add a b => a + b
  | _, .sub a b => a - b
  | _, .neg a => -a
  | _, .mul a b => a * b
  | _, .isZero a => decide (a = 0)
  | _, .modP a => ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p) a
  | _, .liftP a => (a.val : ZMod (p ^ 2))
  | _, .divP a => ((a.val / p : ℕ) : ZMod p)

/-- Canonical oracle answering `BaseRingBBQuery p n` for `A ∈ (ℤ/p²ℤ)^{n × n}`. -/
def baseRingBBOracle {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) : {ι : Type} → BaseRingBBQuery p n ι → ι
  | _, .op q => baseRingOpOracle q
  | _, .matVec v => A.mulVec v

/-- Cost weight over `R = ℤ/p²ℤ`: unit cost per base-ring op, `L_base` per matrix-vector query. -/
def baseRingBBWeight {p : ℕ} {n : ℕ} (L_base : ℕ) : {ι : Type} → BaseRingBBQuery p n ι → ℕ
  | _, .op _ => 1
  | _, .matVec _ => L_base

/-! ### Polynomial coordinate representation and simulation over `ℤ/p²ℤ` -/

private noncomputable def grCoords {p : ℕ} {f : ℤ[X]} (hf : f.Monic)
    (x : GaloisRing p 2 f) : Fin f.natDegree → ZMod (p ^ 2) :=
  fun i => (AdjoinRoot.modByMonicHom (hf.map (Int.castRingHom (ZMod (p ^ 2)))) x).coeff i.1

private noncomputable def grFromCoords {p : ℕ} {f : ℤ[X]}
    (c : Fin f.natDegree → ZMod (p ^ 2)) : GaloisRing p 2 f :=
  AdjoinRoot.mk _ (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (c i))

private theorem grFromCoords_grCoords {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (x : GaloisRing p 2 f) :
    grFromCoords (grCoords hf x) = x := by
  have hp2 : Nontrivial (ZMod (p ^ 2)) := by
    have : Fact (1 < p ^ 2) := ⟨by
      have hp := (Fact.out : p.Prime).one_lt
      nlinarith⟩
    infer_instance
  set fm := f.map (Int.castRingHom (ZMod (p ^ 2)))
  have hfm : fm.Monic := hf.map _
  set P := AdjoinRoot.modByMonicHom hfm x
  have hPdeg : P.natDegree < f.natDegree ∨ P = 0 := by
    by_cases hP0 : P = 0
    · exact Or.inr hP0
    · left
      obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
      have hQ : P = Q %ₘ fm := AdjoinRoot.modByMonicHom_mk hfm Q
      have hdeg := Polynomial.degree_modByMonic_lt Q hfm
      rw [← hQ] at hdeg
      have hfmdeg : fm.natDegree = f.natDegree := hf.natDegree_map _
      rw [← hfmdeg]
      exact (Polynomial.natDegree_lt_natDegree_iff hP0).mpr hdeg
  have hsum : (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (P.coeff i.1)) = P := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < f.natDegree
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Polynomial.coeff_monomial]
      · intro b _ hne; have : b.1 ≠ k := fun h => hne (Fin.ext h)
        simp [Polynomial.coeff_monomial, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · rcases hPdeg with hlt | h0
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · simp [h0]
      · intro b _; have : b.1 ≠ k := by omega
        simp [Polynomial.coeff_monomial, this]
  change AdjoinRoot.mk fm (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (P.coeff i.1)) = x
  rw [hsum]
  exact AdjoinRoot.mk_leftInverse hfm x

private def baseAddM {p n : ℕ} (a b : ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) (ZMod (p ^ 2)) :=
  FreeM.lift (.op (.add a b))

private def baseSubM {p n : ℕ} (a b : ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) (ZMod (p ^ 2)) :=
  FreeM.lift (.op (.sub a b))

private def baseNegM {p n : ℕ} (a : ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) (ZMod (p ^ 2)) :=
  FreeM.lift (.op (.neg a))

private def baseMulM {p n : ℕ} (a b : ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) (ZMod (p ^ 2)) :=
  FreeM.lift (.op (.mul a b))

private def baseIsZeroM {p n : ℕ} (a : ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) Bool :=
  FreeM.lift (.op (.isZero a))

private def baseModPM {p n : ℕ} (a : ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) (ZMod p) :=
  FreeM.lift (.op (.modP a))

private def baseLiftPM {p n : ℕ} (a : ZMod p) :
    FreeM (BaseRingBBQuery p n) (ZMod (p ^ 2)) :=
  FreeM.lift (.op (.liftP a))

private def baseDivPM {p n : ℕ} (a : ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) (ZMod p) :=
  FreeM.lift (.op (.divP a))

private def baseSumFinM {p n : ℕ} :
    {k : ℕ} → (Fin k → ZMod (p ^ 2)) → FreeM (BaseRingBBQuery p n) (ZMod (p ^ 2))
  | 0, _ => pure 0
  | _ + 1, g => do
      let t ← baseSumFinM fun i => g i.succ
      baseAddM (g 0) t

private theorem eval_baseSumFinM {p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    ∀ {k : ℕ} (g : Fin k → ZMod (p ^ 2)),
      (baseSumFinM (p := p) (n := n) g).eval (baseRingBBOracle A) = ∑ i : Fin k, g i
  | 0, _ => by simp [baseSumFinM]
  | _ + 1, g => by
      simp only [baseSumFinM, eval_bind, baseAddM, eval_lift, baseRingBBOracle,
        baseRingOpOracle, eval_baseSumFinM A, Fin.sum_univ_succ]

private theorem cost_baseSumFinM {p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (L : ℕ) :
    ∀ {k : ℕ} (g : Fin k → ZMod (p ^ 2)),
      (baseSumFinM (p := p) (n := n) g).cost (baseRingBBOracle A) (baseRingBBWeight L) = k
  | 0, _ => rfl
  | _ + 1, g => by
      simp only [baseSumFinM, cost_bind, baseAddM, cost_lift, baseRingBBWeight,
        cost_baseSumFinM A L]

private noncomputable def polyMulModBaseM {p n : ℕ} {f : ℤ[X]}
    (a b : Fin f.natDegree → ZMod (p ^ 2)) :
    FreeM (BaseRingBBQuery p n) (Fin f.natDegree → ZMod (p ^ 2)) := do
  let d := f.natDegree
  let fm := f.map (Int.castRingHom (ZMod (p ^ 2)))
  let raw ← seqFinM fun k : Fin (2 * d) => do
    let terms ← seqFinM fun i : Fin d =>
      if hj : i.1 ≤ k.1 ∧ k.1 - i.1 < d then
        baseMulM (a i) (b ⟨k.1 - i.1, hj.2⟩)
      else
        pure 0
    baseSumFinM terms
  let redCoeffs : Fin (2 * d) → Fin d → ZMod (p ^ 2) :=
    fun k r => ((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm).coeff r.1
  seqFinM fun r : Fin d => do
    let terms ← seqFinM fun k : Fin (2 * d) => baseMulM (raw k) (redCoeffs k r)
    baseSumFinM terms

private theorem eval_polyMulModBaseM {p n : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2)))
    (a b : Fin f.natDegree → ZMod (p ^ 2)) :
    grFromCoords ((polyMulModBaseM (n := n) a b).eval (baseRingBBOracle A)) =
      grFromCoords a * grFromCoords b := by
  have hp2 : Nontrivial (ZMod (p ^ 2)) := by
    have : Fact (1 < p ^ 2) := ⟨by
      have hp := (Fact.out : p.Prime).one_lt
      nlinarith⟩
    infer_instance
  let fm := f.map (Int.castRingHom (ZMod (p ^ 2)))
  have hfm : fm.Monic := hf.map _
  have hfmdeg : fm.natDegree = f.natDegree := hf.natDegree_map _
  set Pa : (ZMod (p ^ 2))[X] := ∑ i : Fin f.natDegree, Polynomial.monomial i.1 (a i)
  set Pb : (ZMod (p ^ 2))[X] := ∑ j : Fin f.natDegree, Polynomial.monomial j.1 (b j)
  have hPaPb : Pa * Pb =
      ∑ i : Fin f.natDegree, ∑ j : Fin f.natDegree,
        Polynomial.monomial (i.1 + j.1) (a i * b j) := by
    simp only [Pa, Pb, Finset.sum_mul, Finset.mul_sum, Polynomial.monomial_mul_monomial]
    exact Finset.sum_comm
  have hraw : ∀ k : Fin (2 * f.natDegree),
      (∑ i : Fin f.natDegree,
        if hj : i.1 ≤ k.1 ∧ k.1 - i.1 < f.natDegree then a i * b ⟨k.1 - i.1, hj.2⟩ else 0) =
      (Pa * Pb).coeff k.1 := by
    intro k
    rw [hPaPb, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : i.1 ≤ k.1 ∧ k.1 - i.1 < f.natDegree
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨k.1 - i.1, hj.2⟩]
      · have heq : i.1 + (k.1 - i.1) = k.1 := by omega
        simp [Polynomial.coeff_monomial, heq]
      · intro j _ hne
        have hne' : i.1 + j.1 ≠ k.1 := by
          intro h
          apply hne
          exact Fin.ext (by dsimp only; omega)
        simp [Polynomial.coeff_monomial, hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hj, Finset.sum_eq_zero]
      intro j _
      have hne' : i.1 + j.1 ≠ k.1 := by omega
      simp [Polynomial.coeff_monomial, hne']
  have hsum_PaPb : (∑ k : Fin (2 * f.natDegree), Polynomial.monomial k.1 ((Pa * Pb).coeff k.1)) =
      Pa * Pb := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m < 2 * f.natDegree
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [Polynomial.coeff_monomial]
      · intro k _ hne; have : k.1 ≠ m := fun h => hne (Fin.ext h)
        simp [Polynomial.coeff_monomial, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · rw [hPaPb, Polynomial.finsetSum_coeff]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : i.1 + j.1 ≠ m := by omega
        simp [Polynomial.coeff_monomial, this]
      · intro k _; have : k.1 ≠ m := by omega
        simp [Polynomial.coeff_monomial, this]
  have hmod_sum : ∀ k : Fin (2 * f.natDegree),
      (∑ r : Fin f.natDegree, Polynomial.monomial r.1
        (((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm).coeff r.1)) =
      (Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm := by
    intro k
    set Q := (Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm
    have hQdeg : Q.natDegree < f.natDegree ∨ Q = 0 := by
      by_cases hQ0 : Q = 0
      · exact Or.inr hQ0
      · left
        have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k.1) hfm
        rw [← hfmdeg]
        exact (Polynomial.natDegree_lt_natDegree_iff hQ0).mpr hlt
    ext m
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m < f.natDegree
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [Polynomial.coeff_monomial]
      · intro r _ hne; have : r.1 ≠ m := fun h => hne (Fin.ext h)
        simp [Polynomial.coeff_monomial, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · rcases hQdeg with hlt | h0
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · simp [h0]
      · intro r _; have : r.1 ≠ m := by omega
        simp [Polynomial.coeff_monomial, this]
  have heval_out :
      (polyMulModBaseM (n := n) a b).eval (baseRingBBOracle A) =
      fun r : Fin f.natDegree => ∑ k : Fin (2 * f.natDegree),
        (Pa * Pb).coeff k.1 * ((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm).coeff r.1 := by
    funext r
    simp only [polyMulModBaseM, eval_bind, eval_seqFinM, eval_baseSumFinM, baseMulM, eval_lift,
      baseRingBBOracle, baseRingOpOracle]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← hraw k]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rw [heval_out]
  unfold grFromCoords
  rw [← map_mul (AdjoinRoot.mk fm)]
  change AdjoinRoot.mk fm (∑ r : Fin f.natDegree, Polynomial.monomial r.1
    (∑ k : Fin (2 * f.natDegree), (Pa * Pb).coeff k.1 *
      ((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm).coeff r.1)) = AdjoinRoot.mk fm (Pa * Pb)
  have hrearr :
      (∑ r : Fin f.natDegree, Polynomial.monomial r.1
        (∑ k : Fin (2 * f.natDegree), (Pa * Pb).coeff k.1 *
          ((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm).coeff r.1)) =
      ∑ k : Fin (2 * f.natDegree), Polynomial.C ((Pa * Pb).coeff k.1) *
        ((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm) := by
    trans (∑ k : Fin (2 * f.natDegree), ∑ r : Fin f.natDegree,
      Polynomial.monomial r.1 ((Pa * Pb).coeff k.1 *
        ((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm).coeff r.1))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact map_sum (Polynomial.monomial (R := ZMod (p ^ 2)) r.1) (fun k : Fin (2 * f.natDegree) =>
        (Pa * Pb).coeff k.1 * ((Polynomial.X ^ k.1 : (ZMod (p ^ 2))[X]) %ₘ fm).coeff r.1)
        Finset.univ
    · refine Finset.sum_congr rfl fun k _ => ?_
      conv_rhs => rw [← hmod_sum k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.C_mul_monomial]
  rw [hrearr, map_sum]
  conv_rhs => rw [← hsum_PaPb]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
  congr 1
  have hmk := AdjoinRoot.mk_leftInverse hfm (AdjoinRoot.mk fm (Polynomial.X ^ k.1))
  rwa [AdjoinRoot.modByMonicHom_mk] at hmk

private theorem cost_polyMulModBaseM_le {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (L : ℕ)
    (a b : Fin f.natDegree → ZMod (p ^ 2)) :
    (polyMulModBaseM (n := n) a b).cost (baseRingBBOracle A) (baseRingBBWeight L) ≤
      8 * f.natDegree ^ 2 := by
  simp only [polyMulModBaseM, cost_bind, cost_seqFinM, cost_baseSumFinM]
  have h1 : ∀ k : Fin (2 * f.natDegree),
      (∑ i : Fin f.natDegree, (if hj : i.1 ≤ k.1 ∧ k.1 - i.1 < f.natDegree then
        baseMulM (p := p) (n := n) (a i) (b ⟨k.1 - i.1, hj.2⟩)
      else pure 0).cost (baseRingBBOracle A) (baseRingBBWeight L)) + f.natDegree ≤
        2 * f.natDegree := by
    intro k
    have hle : (∑ i : Fin f.natDegree, (if hj : i.1 ≤ k.1 ∧ k.1 - i.1 < f.natDegree then
        baseMulM (p := p) (n := n) (a i) (b ⟨k.1 - i.1, hj.2⟩)
      else pure 0).cost (baseRingBBOracle A) (baseRingBBWeight L)) ≤
        ∑ _i : Fin f.natDegree, 1 := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> simp [baseMulM, baseRingBBWeight]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  have hsum1 : (∑ k : Fin (2 * f.natDegree),
      ((∑ i : Fin f.natDegree, (if hj : i.1 ≤ k.1 ∧ k.1 - i.1 < f.natDegree then
        baseMulM (p := p) (n := n) (a i) (b ⟨k.1 - i.1, hj.2⟩)
      else pure 0).cost (baseRingBBOracle A) (baseRingBBWeight L)) + f.natDegree)) ≤
      4 * f.natDegree ^ 2 := by
    calc _ ≤ ∑ _k : Fin (2 * f.natDegree), (2 * f.natDegree) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = 2 * f.natDegree * (2 * f.natDegree) := by simp
      _ = 4 * f.natDegree ^ 2 := by ring
  have hbaseMul : ∀ (x y : ZMod (p ^ 2)),
      (baseMulM (p := p) (n := n) x y).cost (baseRingBBOracle A) (baseRingBBWeight L) = 1 :=
    fun _ _ => rfl
  simp only [hbaseMul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h4 : f.natDegree * (2 * f.natDegree + 2 * f.natDegree) = 4 * f.natDegree ^ 2 := by ring
  omega

private noncomputable def polyPowModBaseM {p n : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic) :
    ℕ → (Fin f.natDegree → ZMod (p ^ 2)) →
      FreeM (BaseRingBBQuery p n) (Fin f.natDegree → ZMod (p ^ 2))
  | 0, _ => pure (grCoords hf 1)
  | e + 1, x =>
      if (e + 1) % 2 = 0 then do
        let sq ← polyMulModBaseM x x
        polyPowModBaseM hf ((e + 1) / 2) sq
      else do
        let sq ← polyMulModBaseM x x
        let half ← polyPowModBaseM hf ((e + 1) / 2) sq
        polyMulModBaseM x half

private theorem eval_polyPowModBaseM {p n : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    ∀ (e : ℕ) (x : Fin f.natDegree → ZMod (p ^ 2)),
      grFromCoords ((polyPowModBaseM (n := n) hf e x).eval (baseRingBBOracle A)) =
        (grFromCoords x) ^ e := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro x
    cases e with
    | zero =>
        simp only [polyPowModBaseM, eval_pure, pow_zero]
        exact grFromCoords_grCoords hf 1
    | succ m =>
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        by_cases heven : (m + 1) % 2 = 0
        · simp only [polyPowModBaseM, ite_eq_left heven, eval_bind]
          rw [ih _ hlt, eval_polyMulModBaseM hf A x x, ← sq, ← pow_mul]
          congr 1; omega
        · simp only [polyPowModBaseM, ite_eq_right heven, eval_bind]
          rw [eval_polyMulModBaseM hf A, ih _ hlt, eval_polyMulModBaseM hf A x x, ← sq, ← pow_mul,
            ← pow_succ']
          congr 1; omega

private theorem cost_polyPowModBaseM_le {p n : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (L : ℕ) :
    ∀ (e : ℕ) (x : Fin f.natDegree → ZMod (p ^ 2)),
      (polyPowModBaseM (n := n) hf e x).cost (baseRingBBOracle A) (baseRingBBWeight L) ≤
        16 * f.natDegree ^ 2 * (Nat.log 2 e + 1) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro x
    cases e with
    | zero =>
        simp only [polyPowModBaseM, cost_pure]
        exact Nat.zero_le _
    | succ m =>
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        by_cases hm0 : m = 0
        · subst hm0
          have hodd : ¬ ((0 + 1) % 2 = 0) := by decide
          simp only [polyPowModBaseM, ite_eq_right hodd, cost_bind]
          have c1 := cost_polyMulModBaseM_le (f := f) A L x x
          have hsq0 : ((0 + 1) / 2) = 0 := rfl
          have c2 := cost_polyMulModBaseM_le (f := f) A L x
            ((polyPowModBaseM (n := n) hf ((0 + 1) / 2)
              ((polyMulModBaseM (n := n) x x).eval (baseRingBBOracle A))).eval
              (baseRingBBOracle A))
          have c0 : (polyPowModBaseM (n := n) hf ((0 + 1) / 2)
              ((polyMulModBaseM (n := n) x x).eval (baseRingBBOracle A))).cost
              (baseRingBBOracle A) (baseRingBBWeight L) = 0 := by
            rw [hsq0]; simp [polyPowModBaseM]
          have hlog : Nat.log 2 1 = 0 := by decide
          rw [c0, hlog]
          omega
        · have hge2 : 2 ≤ m + 1 := by omega
          have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) := by
            have := Nat.log_of_one_lt_of_le (by decide : 1 < 2) hge2
            omega
          by_cases heven : (m + 1) % 2 = 0
          · simp only [polyPowModBaseM, ite_eq_left heven, cost_bind]
            have c1 := cost_polyMulModBaseM_le (f := f) A L x x
            have c2 := ih _ hlt ((polyMulModBaseM (n := n) x x).eval (baseRingBBOracle A))
            rw [hlog] at c2
            have hmul : 16 * f.natDegree ^ 2 * (Nat.log 2 (m + 1) + 1) =
                16 * f.natDegree ^ 2 * Nat.log 2 (m + 1) + 16 * f.natDegree ^ 2 := by ring
            omega
          · simp only [polyPowModBaseM, ite_eq_right heven, cost_bind]
            have c1 := cost_polyMulModBaseM_le (f := f) A L x x
            have c2 := ih _ hlt ((polyMulModBaseM (n := n) x x).eval (baseRingBBOracle A))
            have c3 := cost_polyMulModBaseM_le (f := f) A L x
              ((polyPowModBaseM (n := n) hf ((m + 1) / 2)
                ((polyMulModBaseM (n := n) x x).eval (baseRingBBOracle A))).eval
                (baseRingBBOracle A))
            rw [hlog] at c2
            have hmul : 16 * f.natDegree ^ 2 * (Nat.log 2 (m + 1) + 1) =
                16 * f.natDegree ^ 2 * Nat.log 2 (m + 1) + 16 * f.natDegree ^ 2 := by ring
            omega

/-- Overhead multiplier for simulating one `GaloisRingBBQuery p f n` step over `BaseRingBBQuery`
(for monic `f` of degree `d` irreducible mod `p`): `O(d^3 log p)` base-ring ops per ring/field
op and `d` base-ring matrix-vector products per Galois-ring matrix-vector product. -/
def galoisRingSimFactor (p d : ℕ) : ℕ :=
  16 * d ^ 2 * (d * (Nat.log 2 p + 1) + 2) + 8 * d ^ 2 + 5 * d + 2

private noncomputable def compileGaloisRingOpToBase {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) {ι : Type} : GaloisRingOpQuery p f ι → FreeM (BaseRingBBQuery p n) ι
  | .ringAdd a b => do
      let ca := grCoords hf a
      let cb := grCoords hf b
      let c ← seqFinM fun i => baseAddM (ca i) (cb i)
      pure (grFromCoords c)
  | .ringSub a b => do
      let ca := grCoords hf a
      let cb := grCoords hf b
      let c ← seqFinM fun i => baseSubM (ca i) (cb i)
      pure (grFromCoords c)
  | .ringNeg a => do
      let ca := grCoords hf a
      let c ← seqFinM fun i => baseNegM (ca i)
      pure (grFromCoords c)
  | .ringMul a b => do
      let c ← polyMulModBaseM (grCoords hf a) (grCoords hf b)
      pure (grFromCoords c)
  | .ringIsZero a => do
      let ca := grCoords hf a
      let flags ← seqFinM fun i => baseIsZeroM (ca i)
      pure ((List.finRange f.natDegree).all fun i => flags i)
  | .fieldOp (.add a b) => do
      let ca := grCoords hf (liftRing p f hf a)
      let cb := grCoords hf (liftRing p f hf b)
      let c ← seqFinM fun i => baseAddM (ca i) (cb i)
      pure (GaloisRing.residue p 2 f (grFromCoords c))
  | .fieldOp (.sub a b) => do
      let ca := grCoords hf (liftRing p f hf a)
      let cb := grCoords hf (liftRing p f hf b)
      let c ← seqFinM fun i => baseSubM (ca i) (cb i)
      pure (GaloisRing.residue p 2 f (grFromCoords c))
  | .fieldOp (.neg a) => do
      let ca := grCoords hf (liftRing p f hf a)
      let c ← seqFinM fun i => baseNegM (ca i)
      pure (GaloisRing.residue p 2 f (grFromCoords c))
  | .fieldOp (.mul a b) => do
      let c ← polyMulModBaseM (grCoords hf (liftRing p f hf a))
        (grCoords hf (liftRing p f hf b))
      pure (GaloisRing.residue p 2 f (grFromCoords c))
  | .fieldOp (.inv a) => do
      let ca := grCoords hf (liftRing p f hf a)
      let mods ← seqFinM fun i => baseModPM (ca i)
      let zflags ← seqFinM fun i => do
        let l ← baseLiftPM (mods i)
        baseIsZeroM l
      if (List.finRange f.natDegree).all fun i => zflags i then
        pure 0
      else do
        let c ← polyPowModBaseM hf (p ^ f.natDegree - 2) ca
        pure (GaloisRing.residue p 2 f (grFromCoords c))
  | .fieldOp (.isZero a) => do
      let ca := grCoords hf (liftRing p f hf a)
      let mods ← seqFinM fun i => baseModPM (ca i)
      let zflags ← seqFinM fun i => do
        let l ← baseLiftPM (mods i)
        baseIsZeroM l
      pure ((List.finRange f.natDegree).all fun i => zflags i)
  | .residueOp a => do
      let ca := grCoords hf a
      let mods ← seqFinM fun i => baseModPM (ca i)
      let lifted ← seqFinM fun i => baseLiftPM (mods i)
      pure (GaloisRing.residue p 2 f (grFromCoords lifted))
  | .liftOp a => do
      let ca := grCoords hf (liftRing p f hf a)
      let mods ← seqFinM fun i => baseModPM (ca i)
      let lifted ← seqFinM fun i => baseLiftPM (mods i)
      pure (liftRing p f hf (GaloisRing.residue p 2 f (grFromCoords lifted)))
  | .divPOp a => do
      let ca := grCoords hf a
      let mods ← seqFinM fun i => baseModPM (ca i)
      let zflags ← seqFinM fun i => do
        let l ← baseLiftPM (mods i)
        baseIsZeroM l
      if (List.finRange f.natDegree).all fun i => zflags i then do
        let divs ← seqFinM fun i => baseDivPM (ca i)
        let lifted ← seqFinM fun i => baseLiftPM (divs i)
        pure (divP p f hf ((p : GaloisRing p 2 f) * grFromCoords lifted))
      else
        pure 0

/-- Compile any `GaloisRingBBQuery p f n` program into `BaseRingBBQuery p n` by expanding
polynomial arithmetic over `ℤ/p²ℤ` and decomposing each `GR(p^2, d)` matrix-vector product into
`d = deg f` base-ring `ℤ/p²ℤ` matrix-vector products. -/
noncomputable def compileGaloisRingToBase {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) {α : Type}
    (prog : FreeM (GaloisRingBBQuery p f n) α) : FreeM (BaseRingBBQuery p n) α :=
  prog.liftM fun
    | .op q => compileGaloisRingOpToBase hf q
    | .matVec v => do
        let cols ← seqFinM fun k : Fin f.natDegree =>
          FreeM.lift (BaseRingBBQuery.matVec fun i => grCoords hf (v i) k)
        pure (fun i => grFromCoords fun k => cols k i)

private theorem grFromCoords_add {p : ℕ} {f : ℤ[X]}
    (a b : Fin f.natDegree → ZMod (p ^ 2)) :
    grFromCoords (fun i => a i + b i) = grFromCoords a + grFromCoords b := by
  unfold grFromCoords
  rw [← map_add (AdjoinRoot.mk _), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_add (Polynomial.monomial i.1) (a i) (b i)

private theorem grFromCoords_sub {p : ℕ} {f : ℤ[X]}
    (a b : Fin f.natDegree → ZMod (p ^ 2)) :
    grFromCoords (fun i => a i - b i) = grFromCoords a - grFromCoords b := by
  unfold grFromCoords
  rw [← map_sub (AdjoinRoot.mk _), ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_sub (Polynomial.monomial i.1) (a i) (b i)

private theorem grFromCoords_neg {p : ℕ} {f : ℤ[X]}
    (a : Fin f.natDegree → ZMod (p ^ 2)) :
    grFromCoords (fun i => -a i) = -grFromCoords a := by
  unfold grFromCoords
  rw [← map_neg (AdjoinRoot.mk _), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_neg (Polynomial.monomial i.1) (a i)

private theorem grCoords_eq_zero_iff {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (a : GaloisRing p 2 f) :
    (∀ i : Fin f.natDegree, grCoords hf a i = 0) ↔ a = 0 := by
  constructor
  · intro h
    rw [← grFromCoords_grCoords hf a]
    unfold grFromCoords
    have h0 : (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (grCoords hf a i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h i, Polynomial.monomial_zero_right]
    rw [h0, map_zero]
  · intro h i
    subst h
    simp [grCoords]

private theorem zmod_castHom_val_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ZMod (p ^ 2)) :
    (((ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p) x).val : ℕ) :
      ZMod (p ^ 2)) = 0 ↔
    ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p) x = 0 := by
  set y : ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p) x
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
  have hlt : y.val < p ^ 2 := lt_of_lt_of_le (ZMod.val_lt y) (by nlinarith)
  constructor
  · intro h
    have hdvd : p ^ 2 ∣ y.val := (ZMod.natCast_eq_zero_iff y.val (p ^ 2)).mp h
    exact (ZMod.val_eq_zero y).mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
  · intro h
    rw [h, ZMod.val_zero, Nat.cast_zero]

private theorem residue_grFromCoords_lift_mod {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (x : GaloisRing p 2 f) :
    GaloisRing.residue p 2 f
      (grFromCoords fun i =>
        (((ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
          (grCoords hf x i)).val : ℕ) : ZMod (p ^ 2))) =
      GaloisRing.residue p 2 f x := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  set ψ := ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
  have hcast : ∀ y : ZMod p, ψ ((y.val : ℕ) : ZMod (p ^ 2)) = y := by
    intro y; rw [map_natCast, ZMod.natCast_zmod_val]
  calc GaloisRing.residue p 2 f
        (grFromCoords fun i => ((ψ (grCoords hf x i)).val : ZMod (p ^ 2)))
      = AdjoinRoot.mk _ ((∑ i : Fin f.natDegree,
          Polynomial.monomial i.1 ((ψ (grCoords hf x i)).val : ZMod (p ^ 2))).map ψ) := by
          unfold grFromCoords; exact GaloisRing.residue_mk p 2 f _
    _ = AdjoinRoot.mk _ ((∑ i : Fin f.natDegree,
          Polynomial.monomial i.1 (grCoords hf x i)).map ψ) := by
          congr 1; simp only [Polynomial.map_sum, Polynomial.map_monomial, hcast]
    _ = GaloisRing.residue p 2 f (grFromCoords (grCoords hf x)) := by
          unfold grFromCoords; exact (GaloisRing.residue_mk p 2 f _).symm
    _ = GaloisRing.residue p 2 f x := by rw [grFromCoords_grCoords hf x]

private theorem residue_eq_zero_iff_coords_mod_zero {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (x : GaloisRing p 2 f) :
    GaloisRing.residue p 2 f x = 0 ↔
      ∀ i : Fin f.natDegree,
        ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
          (grCoords hf x i) = 0 := by
  set ψ := ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
  have hfm : (f.map (Int.castRingHom (ZMod (p ^ 2)))).Monic := hf.map _
  have hfp : (f.map (Int.castRingHom (ZMod p))).Monic := hf.map _
  have hres_eq : GaloisRing.residue p 2 f x =
      AdjoinRoot.mk _ ((AdjoinRoot.modByMonicHom hfm x).map ψ) := by
    have hx : x = AdjoinRoot.mk _ (AdjoinRoot.modByMonicHom hfm x) :=
      (AdjoinRoot.mk_leftInverse hfm x).symm
    conv_lhs => rw [hx]
    exact GaloisRing.residue_mk p 2 f _
  have hp2 : Nontrivial (ZMod (p ^ 2)) := by
    have : Fact (1 < p ^ 2) := ⟨by have hp := (Fact.out : p.Prime).one_lt; nlinarith⟩
    infer_instance
  set P := AdjoinRoot.modByMonicHom hfm x
  have hPcoeff : ∀ k, f.natDegree ≤ k → P.coeff k = 0 := by
    intro k hk
    by_cases h0 : P = 0
    · simp [h0]
    · obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
      have hQ : P = Q %ₘ (f.map (Int.castRingHom (ZMod (p ^ 2)))) :=
        AdjoinRoot.modByMonicHom_mk hfm Q
      have hlt := Polynomial.degree_modByMonic_lt Q hfm
      rw [← hQ] at hlt
      have hnd : P.natDegree < f.natDegree := by
        rw [← hf.natDegree_map (Int.castRingHom (ZMod (p ^ 2)))]
        exact (Polynomial.natDegree_lt_natDegree_iff h0).mpr hlt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hdeg_lt : (P.map ψ).degree < (f.map (Int.castRingHom (ZMod p))).degree := by
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
    have hQ : P = Q %ₘ (f.map (Int.castRingHom (ZMod (p ^ 2)))) :=
      AdjoinRoot.modByMonicHom_mk hfm Q
    have hlt : P.degree < (f.map (Int.castRingHom (ZMod (p ^ 2)))).degree := by
      rw [hQ]; exact Polynomial.degree_modByMonic_lt Q hfm
    have hdeg_eq : (f.map (Int.castRingHom (ZMod (p ^ 2)))).degree =
        (f.map (Int.castRingHom (ZMod p))).degree := by
      rw [hf.degree_map, hf.degree_map]
    exact Polynomial.degree_map_le.trans_lt (hdeg_eq ▸ hlt)
  rw [hres_eq, AdjoinRoot.mk_eq_zero]
  constructor
  · intro hdvd i
    have hmap0 : P.map ψ = 0 := by
      by_contra hne
      exact hfp.not_dvd_of_degree_lt hne hdeg_lt hdvd
    have := congrArg (fun q : (ZMod p)[X] => q.coeff i.1) hmap0
    simpa [Polynomial.coeff_map, grCoords, P] using this
  · intro h
    have hmap0 : P.map ψ = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hk : k < f.natDegree
      · exact h ⟨k, hk⟩
      · rw [hPcoeff k (by omega), map_zero]
    rw [hmap0]
    exact dvd_zero _

private theorem resField_pow_sub_two_eq_inv {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (a : ResField p f) (ha : a ≠ 0) :
    have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
    a ^ (p ^ f.natDegree - 2) = a⁻¹ := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have hfin : Finite (ResField p f) := finite_resField p f hf
  let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
  have hcard : Fintype.card (ResField p f) = p ^ f.natDegree := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisRing.natCard_adjoinRoot hf
  have hdeg_pos : 1 ≤ f.natDegree := by
    have h1 := hirr.natDegree_pos
    rwa [hf.natDegree_map] at h1
  have hq2 : 2 ≤ p ^ f.natDegree := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ f.natDegree := Nat.pow_le_pow_right (by omega) hdeg_pos
  have hpow1 : a ^ (p ^ f.natDegree - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hmul : a * a ^ (p ^ f.natDegree - 2) = 1 := by
    rw [← pow_succ']
    have heq : p ^ f.natDegree - 2 + 1 = p ^ f.natDegree - 1 := by omega
    rw [heq, hpow1]
  exact mul_left_cancel₀ ha (hmul.trans (mul_inv_cancel₀ ha).symm)

private theorem eval_compileGaloisRingOpToBase {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) {ι : Type}
    (q : GaloisRingOpQuery p f ι) :
    (compileGaloisRingOpToBase (n := n) hf q).eval (baseRingBBOracle A) =
      galoisRingOpOracle hf hirr q := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  cases q with
  | ringAdd a b =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseAddM,
        eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle]
      rw [grFromCoords_add, grFromCoords_grCoords, grFromCoords_grCoords]
  | ringSub a b =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseSubM,
        eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle]
      rw [grFromCoords_sub, grFromCoords_grCoords, grFromCoords_grCoords]
  | ringNeg a =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseNegM,
        eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle]
      rw [grFromCoords_neg, grFromCoords_grCoords]
  | ringMul a b =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_pure, galoisRingOpOracle]
      rw [eval_polyMulModBaseM hf A, grFromCoords_grCoords, grFromCoords_grCoords]
  | ringIsZero a =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseIsZeroM,
        eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
      exact grCoords_eq_zero_iff hf a
  | residueOp a =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseModPM,
        baseLiftPM, eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle]
      exact residue_grFromCoords_lift_mod hf a
  | liftOp a =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseModPM,
        baseLiftPM, eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle]
      rw [residue_grFromCoords_lift_mod hf (liftRing p f hf a), residue_liftRing]
  | divPOp a =>
      simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, baseModPM,
        baseLiftPM, baseIsZeroM, baseDivPM, eval_lift, baseRingBBOracle, baseRingOpOracle,
        galoisRingOpOracle]
      have hiff : ((List.finRange f.natDegree).all fun i =>
          decide ((((ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
            (grCoords hf a i)).val : ℕ) : ZMod (p ^ 2)) = 0)) = true ↔
          GaloisRing.residue p 2 f a = 0 := by
        simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq,
          zmod_castHom_val_eq_zero_iff]
        exact (residue_eq_zero_iff_coords_mod_zero hf a).symm
      by_cases hres : GaloisRing.residue p 2 f a = 0
      · simp only [hiff.mpr hres, ↓reduceIte, eval_bind, eval_seqFinM, eval_pure,
          eval_lift, baseRingBBOracle, baseRingOpOracle]
        have hp : 0 < p := (Fact.out : p.Prime).pos
        have : NeZero p := ⟨hp.ne'⟩
        have : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
        have hmod := (residue_eq_zero_iff_coords_mod_zero hf a).mp hres
        have heq : (p : GaloisRing p 2 f) *
            grFromCoords (fun i =>
              ((((grCoords hf a i).val / p : ℕ) : ZMod p).val : ZMod (p ^ 2))) = a := by
          conv_rhs => rw [← grFromCoords_grCoords hf a]
          unfold grFromCoords
          have hp_mk : (p : GaloisRing p 2 f) =
              AdjoinRoot.mk _ (Polynomial.C (p : ZMod (p ^ 2))) := by simp
          rw [hp_mk, ← map_mul (AdjoinRoot.mk _), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.C_mul_monomial]
          congr 1
          set c := grCoords hf a i with hc
          have hdiv : p ∣ c.val := by
            have h0 : ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p) c = 0 :=
              hmod i
            have hcast : (c.val : ZMod p) = 0 := by
              rw [← ZMod.natCast_zmod_val c, map_natCast] at h0
              exact h0
            exact (ZMod.natCast_eq_zero_iff c.val p).mp hcast
          have hq_lt : c.val / p < p :=
            Nat.div_lt_of_lt_mul (by rw [← sq]; exact ZMod.val_lt c)
          dsimp only
          rw [← hc, ZMod.val_natCast_of_lt hq_lt]
          calc (p : ZMod (p ^ 2)) * ((c.val / p : ℕ) : ZMod (p ^ 2))
              = ((p * (c.val / p) : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
            _ = (c.val : ZMod (p ^ 2)) := by rw [Nat.mul_div_cancel' hdiv]
            _ = c := ZMod.natCast_zmod_val c
        rw [heq]
      · have hne : ((List.finRange f.natDegree).all fun i =>
            decide ((((ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
              (grCoords hf a i)).val : ℕ) : ZMod (p ^ 2)) = 0)) = false :=
          Bool.eq_false_iff.mpr fun h => hres (hiff.mp h)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, eval_pure]
        exact (divP_eq_zero_of_residue_ne_zero p f hf hres).symm
  | fieldOp fq =>
      cases fq with
      | add a b =>
          simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseAddM,
            eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle, fieldOpOracle_add]
          rw [grFromCoords_add, grFromCoords_grCoords, grFromCoords_grCoords, map_add,
            residue_liftRing, residue_liftRing]
      | sub a b =>
          simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseSubM,
            eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle, fieldOpOracle_sub]
          rw [grFromCoords_sub, grFromCoords_grCoords, grFromCoords_grCoords, map_sub,
            residue_liftRing, residue_liftRing]
      | neg a =>
          simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseNegM,
            eval_lift, baseRingBBOracle, baseRingOpOracle, galoisRingOpOracle, fieldOpOracle_neg]
          rw [grFromCoords_neg, grFromCoords_grCoords, map_neg, residue_liftRing]
      | mul a b =>
          simp only [compileGaloisRingOpToBase, eval_bind, eval_pure, galoisRingOpOracle,
            fieldOpOracle_mul]
          rw [eval_polyMulModBaseM hf A, grFromCoords_grCoords, grFromCoords_grCoords, map_mul,
            residue_liftRing, residue_liftRing]
      | isZero a =>
          simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, eval_pure, baseModPM,
            baseLiftPM, baseIsZeroM, eval_lift, baseRingBBOracle, baseRingOpOracle,
            galoisRingOpOracle, fieldOpOracle_isZero]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq,
            zmod_castHom_val_eq_zero_iff]
          rw [← residue_eq_zero_iff_coords_mod_zero hf (liftRing p f hf a), residue_liftRing]
      | inv a =>
          simp only [compileGaloisRingOpToBase, eval_bind, eval_seqFinM, baseModPM,
            baseLiftPM, baseIsZeroM, eval_lift, baseRingBBOracle, baseRingOpOracle,
            galoisRingOpOracle, fieldOpOracle_inv]
          have hiff : ((List.finRange f.natDegree).all fun i =>
              decide ((((ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
                (grCoords hf (liftRing p f hf a) i)).val : ℕ) : ZMod (p ^ 2)) = 0)) = true ↔
              a = 0 := by
            simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq,
              zmod_castHom_val_eq_zero_iff]
            rw [← residue_eq_zero_iff_coords_mod_zero hf (liftRing p f hf a), residue_liftRing]
          by_cases ha : a = 0
          · rw [hiff.mpr ha]
            simp only [↓reduceIte, eval_pure, ha, inv_zero]
          · have hne : ((List.finRange f.natDegree).all fun i =>
                decide ((((ZMod.castHom (dvd_pow_self p (by norm_num : (2 : ℕ) ≠ 0)) (ZMod p)
                  (grCoords hf (liftRing p f hf a) i)).val : ℕ) : ZMod (p ^ 2)) = 0)) = false :=
              Bool.eq_false_iff.mpr fun h => ha (hiff.mp h)
            simp only [hne, Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure]
            rw [eval_polyPowModBaseM hf A, grFromCoords_grCoords, map_pow, residue_liftRing]
            exact resField_pow_sub_two_eq_inv hf hirr a ha

private theorem cost_compileGaloisRingOpToBase_le {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (L : ℕ) {ι : Type}
    (q : GaloisRingOpQuery p f ι) :
    (compileGaloisRingOpToBase (n := n) hf q).cost (baseRingBBOracle A)
      (baseRingBBWeight L) ≤ galoisRingSimFactor p f.natDegree := by
  have hlog_bound : Nat.log 2 (p ^ f.natDegree - 2) ≤ f.natDegree * (Nat.log 2 p + 1) := by
    by_cases hz : p ^ f.natDegree - 2 = 0
    · rw [hz]; exact Nat.zero_le _
    · have hp_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
      have hpow_lt : p ^ f.natDegree - 2 < 2 ^ (f.natDegree * (Nat.log 2 p + 1)) := by
        have hd1 : 1 ≤ f.natDegree := by
          have := hirr.natDegree_pos
          rwa [hf.natDegree_map] at this
        have h1 : p ^ f.natDegree < (2 ^ (Nat.log 2 p + 1)) ^ f.natDegree :=
          Nat.pow_lt_pow_left hp_lt (by omega)
        rw [← pow_mul, mul_comm] at h1
        omega
      exact le_of_lt (Nat.log_lt_of_lt_pow hz hpow_lt)
  cases q with
  | ringAdd a b =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
        baseAddM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
      omega
  | ringSub a b =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
        baseSubM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
      omega
  | ringNeg a =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
        baseNegM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
      omega
  | ringMul a b =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_pure, add_zero, galoisRingSimFactor]
      exact (cost_polyMulModBaseM_le (f := f) A L _ _).trans (by omega)
  | ringIsZero a =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
        baseIsZeroM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
      omega
  | residueOp a =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
        baseModPM, baseLiftPM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
      omega
  | liftOp a =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
        baseModPM, baseLiftPM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
      omega
  | divPOp a =>
      simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, baseModPM, baseLiftPM,
        baseIsZeroM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
      split_ifs
      · simp only [cost_bind, cost_seqFinM, cost_pure, add_zero, baseDivPM,
          cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        omega
      · simp only [cost_pure]
        omega
  | fieldOp fq =>
      cases fq with
      | add a b =>
          simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
            baseAddM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
          omega
      | sub a b =>
          simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
            baseSubM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
          omega
      | neg a =>
          simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
            baseNegM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
          omega
      | mul a b =>
          simp only [compileGaloisRingOpToBase, cost_bind, cost_pure, add_zero, galoisRingSimFactor]
          exact (cost_polyMulModBaseM_le (f := f) A L _ _).trans (by omega)
      | isZero a =>
          simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, cost_pure, add_zero,
            baseModPM, baseLiftPM, baseIsZeroM, cost_lift, baseRingBBWeight, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
          omega
      | inv a =>
          simp only [compileGaloisRingOpToBase, cost_bind, cost_seqFinM, baseModPM, baseLiftPM,
            baseIsZeroM, cost_lift, baseRingBBWeight, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one, galoisRingSimFactor]
          split_ifs
          · simp only [cost_pure]; omega
          · simp only [cost_bind, cost_pure, add_zero]
            have hpow := cost_polyPowModBaseM_le hf A L (p ^ f.natDegree - 2)
              (grCoords hf (liftRing p f hf a))
            have hle : 16 * f.natDegree ^ 2 * (Nat.log 2 (p ^ f.natDegree - 2) + 1) ≤
                16 * f.natDegree ^ 2 * (f.natDegree * (Nat.log 2 p + 1) + 2) :=
              Nat.mul_le_mul_left _ (by omega)
            omega

private theorem matVec_coord_decomp {p n : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (v : Fin n → GaloisRing p 2 f) :
    (fun i => grFromCoords fun k : Fin f.natDegree =>
      (A.mulVec fun j => grCoords hf (v j) k) i) =
      (A.map (zmodToGaloisRing p f)).mulVec v := by
  funext i
  unfold grFromCoords
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have h1 : (∑ k : Fin f.natDegree,
      Polynomial.monomial k.1 (∑ j : Fin n, A i j * grCoords hf (v j) k)) =
      ∑ j : Fin n, Polynomial.C (A i j) *
        ∑ k : Fin f.natDegree, Polynomial.monomial k.1 (grCoords hf (v j) k) := by
    trans (∑ j : Fin n, ∑ k : Fin f.natDegree,
        Polynomial.monomial k.1 (A i j * grCoords hf (v j) k))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.C_mul_monomial]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, AdjoinRoot.mk_C]
  exact congrArg (zmodToGaloisRing p f (A i j) * ·) (grFromCoords_grCoords hf (v j))

/-- Evaluation soundness of `compileGaloisRingToBase`: simulating any `GaloisRingBBQuery` program
over `BaseRingBBQuery` on `A ∈ (ℤ/p²ℤ)^{n × n}` produces the exact same result as running it
directly over `GR(p^2, d)` on `A.map (zmodToGaloisRing p f)`. -/
theorem eval_compileGaloisRingToBase {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) {α : Type}
    (prog : FreeM (GaloisRingBBQuery p f n) α) :
    (compileGaloisRingToBase hf prog).eval (baseRingBBOracle A) =
      prog.eval (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f))) := by
  induction prog with
  | pure a => rfl
  | lift_bind op cont ih =>
      cases op with
      | op q =>
          simp only [compileGaloisRingToBase, FreeM.bind_eq_bind, FreeM.liftM_lift_bind,
            eval_bind, eval_lift, eval_compileGaloisRingOpToBase hf hirr A q, galoisRingBBOracle]
          exact ih (galoisRingOpOracle hf hirr q)
      | matVec v =>
          have hmv : (do
              let cols ← seqFinM fun k : Fin f.natDegree =>
                FreeM.lift (BaseRingBBQuery.matVec fun i => grCoords hf (v i) k)
              pure (fun i => grFromCoords fun k => cols k i)).eval (baseRingBBOracle A) =
              (A.map (zmodToGaloisRing p f)).mulVec v := by
            simp only [eval_bind, eval_seqFinM, eval_lift, eval_pure, baseRingBBOracle]
            exact matVec_coord_decomp hf A v
          simp only [compileGaloisRingToBase, FreeM.bind_eq_bind, FreeM.liftM_lift_bind,
            eval_bind, eval_lift, hmv, galoisRingBBOracle]
          exact ih ((A.map (zmodToGaloisRing p f)).mulVec v)

/-- Cost bound for `compileGaloisRingToBase`: simulating over `ℤ/p²ℤ` multiplies total cost by at
most `galoisRingSimFactor p (deg f) = O(d^3 log p)`. -/
theorem cost_compileGaloisRingToBase_le {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (L : ℕ) {α : Type}
    (prog : FreeM (GaloisRingBBQuery p f n) α) :
    (compileGaloisRingToBase hf prog).cost (baseRingBBOracle A) (baseRingBBWeight L) ≤
      galoisRingSimFactor p f.natDegree *
        prog.cost (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f)))
          (galoisRingBBWeight L) := by
  induction prog with
  | pure a => simp [compileGaloisRingToBase]
  | lift_bind op cont ih =>
      cases op with
      | op q =>
          simp only [compileGaloisRingToBase, FreeM.bind_eq_bind, FreeM.liftM_lift_bind,
            cost_bind, cost_lift, eval_lift, eval_compileGaloisRingOpToBase hf hirr A q,
            galoisRingBBOracle, galoisRingBBWeight, mul_add, mul_one]
          exact Nat.add_le_add (cost_compileGaloisRingOpToBase_le hf hirr A L q)
            (ih (galoisRingOpOracle hf hirr q))
      | matVec v =>
          have hmv : (do
              let cols ← seqFinM fun k : Fin f.natDegree =>
                FreeM.lift (BaseRingBBQuery.matVec fun i => grCoords hf (v i) k)
              pure (fun i => grFromCoords fun k => cols k i)).eval (baseRingBBOracle A) =
              (A.map (zmodToGaloisRing p f)).mulVec v := by
            simp only [eval_bind, eval_seqFinM, eval_lift, eval_pure, baseRingBBOracle]
            exact matVec_coord_decomp hf A v
          have hcost : (do
              let cols ← seqFinM fun k : Fin f.natDegree =>
                FreeM.lift (BaseRingBBQuery.matVec fun i => grCoords hf (v i) k)
              pure (fun i => grFromCoords fun k => cols k i)).cost (baseRingBBOracle A)
                (baseRingBBWeight L) = f.natDegree * L := by
            simp [cost_seqFinM, baseRingBBWeight]
          simp only [compileGaloisRingToBase, FreeM.bind_eq_bind, FreeM.liftM_lift_bind,
            cost_bind, cost_lift, eval_lift, hmv, hcost, galoisRingBBOracle, galoisRingBBWeight,
            mul_add]
          have hd_le : f.natDegree ≤ galoisRingSimFactor p f.natDegree := by
            unfold galoisRingSimFactor; omega
          exact Nat.add_le_add (Nat.mul_le_mul_right L hd_le)
            (ih ((A.map (zmodToGaloisRing p f)).mulVec v))

end Papers.arxiv_2607_05800
