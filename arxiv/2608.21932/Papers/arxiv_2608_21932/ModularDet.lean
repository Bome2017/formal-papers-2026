module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Reuter, "Computing the Determinant
   via the Generalized Euclidean Algorithm", arXiv:2608.21932, https://arxiv.org/abs/2608.21932.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Papers.arxiv_2608_21932.GeneralizedEuclid
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing Small Determinants and Signs of Unimodular Matrices

Formalizes the shared `Cslib.FreeM` operation signature `DetOp`, Lemma 5 (`lem:det_mod`, §2.3),
and Corollary 4 (`cor:sign_unomodular_complexity`, §2.3) from Janina Reuter, "Computing the
Determinant via the Generalized Euclidean Algorithm" (`arXiv:2608.21932`).

## Main definitions

* `DetOp`: `Cslib.FreeM` operation signature covering the arithmetic and linear-algebraic
  subroutines invoked by Algorithms 2 and 3 and Lemma 5.
* `reconstructSignedDet`: signed integer reconstruction from `r = det(M) mod (2Δ + 1)`.
* `modDetProg`, `unimodularDetProg`: `FreeM DetOp` programs for Lemma 5 and Corollary 4.

## Main results

* `reconstructSignedDet_eq_of_abs_le`, `reconstructSignedDet_eq_det`,
  `reconstructSignedDet_unimodular`: exact algebraic correctness of modular determinant
  reconstruction for `|det M| ≤ Δ` and unimodular matrices `|det U| = 1`.
* `reconstructSignedDet_sharpness_example`: sharpness counterexample when `|det M| = Δ + 1`.
* `modDetProg_eval`, `unimodularDetProg_eval`: exact evaluation of `modDetProg` and
  `unimodularDetProg`.
* `modDetProg_cost`, `modDetProg_bitComplexity`, `lemma_det_mod_omega`,
  `corollary_sign_unimodular_omega`: exact bit-cost formulas and `Õ` complexity reductions for
  Lemma 5 (`Õ(d^ω log Δ + d^2 log ‖M‖)`) and Corollary 4 (`Õ(d^ω + d^2 log ‖U‖)`).
-/

public section

namespace Papers.arxiv_2608_21932

open Matrix Finset Cslib Cslib.Circuits.Arithmetic.MatrixMultiplication
open scoped BigOperators

/-! ### Shared `Cslib.FreeM` Operation Signature for Determinant Algorithms -/

/-- Primitive arithmetic and linear-algebraic operations used by the `Cslib.FreeM` programs
formalizing Algorithms 2 and 3 and Lemma 5. -/
inductive DetOp : Type → Type
  /-- Solve the rational linear system `M X = R` for `M, R ∈ ℤ^{d × d}` (Lemma 2). May return
  `none` or an arbitrary rational matrix when `M` is singular. -/
  | linSys {d : ℕ} (M R : Matrix (Fin d) (Fin d) ℤ) :
      DetOp (Option (Matrix (Fin d) (Fin d) ℚ))
  /-- Multiply two integer matrices `M, N ∈ ℤ^{d × d}` (Lemma 1). -/
  | intMatMul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ) : DetOp (Matrix (Fin d) (Fin d) ℤ)
  /-- Execute the Generalized Euclidean Algorithm (Algorithm 1 / Theorem 1) on `(B, C, X)`. -/
  | genEuclid {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ)
      (X : Matrix (Fin d) (Fin m) ℚ) : DetOp (GEAOutput d)
  /-- Compute the determinant of a matrix over `ℤ / mℤ` (Hafner–McCurley 1991, Lemma 5). -/
  | modDet {d : ℕ} (m : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod m)) : DetOp (ZMod m)
  /-- Reduce a single integer entry modulo `m`. -/
  | modReduceEntry (a : ℤ) (m : ℕ) : DetOp (ZMod m)
  /-- Compute `L = ratMatrixDenLcm X` and `N = clearRatMatrixDen X`, returning `some (L, N)`
  if `L ≤ H` and `‖N‖_∞ ≤ H`, and `none` otherwise (Lemma 3). -/
  | clearDenoms {d : ℕ} (H : ℕ) (X : Matrix (Fin d) (Fin d) ℚ) :
      DetOp (Option (ℕ × Matrix (Fin d) (Fin d) ℤ))
  /-- Test exact equality `P = L · I_d` on integer matrices (Algorithm 2, line 4). -/
  | checkScaledId {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (L : ℕ) : DetOp Bool
  /-- Multiply two integers `a * b` (Algorithm 3, line 12). -/
  | intMul (a b : ℤ) : DetOp ℤ
  /-- Reconstruct signed integer from residue `r` modulo `2Δ + 1` (Lemma 5). -/
  | signedReconstruct (Δ r : ℕ) : DetOp ℤ

/-! ### Exact Signed Reconstruction Modulo `2Δ + 1` -/

/-- Reconstruct a signed integer `x` with `|x| ≤ Δ` from its canonical residue
`r = x mod (2Δ + 1) ∈ {0, ..., 2Δ}` (§2.3, `main.tex:478-484`). -/
@[expose] def reconstructSignedDet (Δ : ℕ) (r : ℕ) : ℤ :=
  if r ≤ Δ then (r : ℤ) else (r : ℤ) - ((2 * Δ + 1 : ℕ) : ℤ)

/-- Exact signed integer reconstruction from `ZMod (2 * Δ + 1)`:
if `|x| ≤ Δ`, then `reconstructSignedDet Δ ((x : ZMod (2 * Δ + 1)).val) = x`. -/
theorem reconstructSignedDet_eq_of_abs_le {Δ : ℕ} {x : ℤ} (hx : |x| ≤ (Δ : ℤ)) :
    reconstructSignedDet Δ ((x : ZMod (2 * Δ + 1)).val) = x := by
  have hm_pos : 0 < 2 * Δ + 1 := Nat.succ_pos _
  have : NeZero (2 * Δ + 1) := ⟨hm_pos.ne'⟩
  rcases le_or_gt 0 x with hx0 | hxneg
  · have hle : x ≤ (Δ : ℤ) := by rwa [abs_of_nonneg hx0] at hx
    let k : ℕ := x.toNat
    have hkx : (k : ℤ) = x := Int.toNat_of_nonneg hx0
    have hkΔ : k ≤ Δ := by omega
    have hkm : k < 2 * Δ + 1 := by omega
    have hval : (x : ZMod (2 * Δ + 1)).val = k := by
      rw [← hkx, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkm]
    simp only [reconstructSignedDet, hval, hkΔ, ↓reduceIte, hkx]
  · have hge : -(Δ : ℤ) ≤ x := by
      have h1 := abs_of_neg hxneg
      linarith
    let k : ℕ := (x + ((2 * Δ + 1 : ℕ) : ℤ)).toNat
    have hk_nonneg : 0 ≤ x + ((2 * Δ + 1 : ℕ) : ℤ) := by omega
    have hkx : (k : ℤ) = x + ((2 * Δ + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hk_nonneg
    have hkgt : Δ < k := by omega
    have hkm : k < 2 * Δ + 1 := by omega
    have hcast : (x : ZMod (2 * Δ + 1)) = (k : ZMod (2 * Δ + 1)) := by
      have h1 : ((k : ℤ) : ZMod (2 * Δ + 1)) =
          ((x + ((2 * Δ + 1 : ℕ) : ℤ) : ℤ) : ZMod (2 * Δ + 1)) := by rw [hkx]
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero] at h1
      exact h1.symm
    have hval : (x : ZMod (2 * Δ + 1)).val = k := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hkm]
    simp only [reconstructSignedDet, hval, not_le.mpr hkgt, ↓reduceIte, hkx]
    ring

/-- **Lemma 5 (Algebraic correctness, §2.3 `main.tex:469-487`)**:
if `|det M| ≤ Δ`, reducing `M` entrywise modulo `2Δ + 1`, taking the determinant in
`ZMod (2Δ + 1)`, and applying `reconstructSignedDet Δ` recovers `det M` exactly. -/
theorem reconstructSignedDet_eq_det {d : ℕ} {Δ : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : |M.det| ≤ (Δ : ℤ)) :
    reconstructSignedDet Δ ((M.map (Int.castRingHom (ZMod (2 * Δ + 1)))).det.val) = M.det := by
  have hdet : (M.map (Int.castRingHom (ZMod (2 * Δ + 1)))).det =
      (M.det : ZMod (2 * Δ + 1)) := by
    simpa using (RingHom.map_det (Int.castRingHom (ZMod (2 * Δ + 1))) M).symm
  rw [hdet]
  exact reconstructSignedDet_eq_of_abs_le hM

/-- **Corollary 4 (Algebraic correctness, §2.3 `main.tex:490-492`)**:
for a unimodular matrix `U ∈ ℤ^{d × d}` (`|det U| = 1`), reducing `U` modulo `3` and applying
`reconstructSignedDet 1` recovers `det U ∈ {-1, 1}` exactly. -/
theorem reconstructSignedDet_unimodular {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ)
    (hU : IsUnimodular U) :
    reconstructSignedDet 1 ((U.map (Int.castRingHom (ZMod 3))).det.val) = U.det := by
  exact reconstructSignedDet_eq_det (Δ := 1) U (le_of_eq hU)

/-- Sharpness of the bound `|det M| ≤ Δ` in Lemma 5: for `Δ = 1` and `M = diag(2, 1)`
(`|det M| = 2 = Δ + 1`), reconstruction modulo `3` returns `-1 ≠ 2`. -/
theorem reconstructSignedDet_sharpness_example :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    M.det = 2 ∧
      reconstructSignedDet 1 ((M.map (Int.castRingHom (ZMod 3))).det.val) = -1 := by
  intro M
  have hdet : M.det = 2 := by
    simp [M, Matrix.det_fin_two]
  refine ⟨hdet, ?_⟩
  have hmod : (M.map (Int.castRingHom (ZMod 3))).det = (2 : ZMod 3) := by
    have h1 := (RingHom.map_det (Int.castRingHom (ZMod 3)) M).symm
    rw [hdet] at h1
    simpa using h1
  rw [hmod]
  decide

/-! ### `FreeM DetOp` Programs and Bit-Complexity Proofs for Lemma 5 and Corollary 4 -/

/-- Monadic map over a list of `FreeM` computations, preserving order and summing costs. -/
@[expose] def freeMapList {F : Type → Type} {α β : Type} (f : α → FreeM F β) :
    List α → FreeM F (List β)
  | [] => pure []
  | a :: as => do
    let b ← f a
    let bs ← freeMapList f as
    pure (b :: bs)

/-- Evaluation of `freeMapList`. -/
theorem freeMapList_eval {F : Type → Type} {α β : Type}
    (eval : {ι : Type} → F ι → ι) (f : α → FreeM F β) (xs : List α) :
    (freeMapList f xs).eval eval = xs.map (fun a ↦ (f a).eval eval) := by
  induction xs with
  | nil => simp [freeMapList, FreeM.eval_pure]
  | cons a as ih =>
    simp [freeMapList, FreeM.eval_bind, ih]

/-- Cost of `freeMapList` equals the sum of element costs. -/
theorem freeMapList_cost {F : Type → Type} {T : Type} [AddCommMonoid T] {α β : Type}
    (eval : {ι : Type} → F ι → ι) (weight : {ι : Type} → F ι → T)
    (f : α → FreeM F β) (xs : List α) :
    (freeMapList f xs).cost eval weight = (xs.map fun a ↦ (f a).cost eval weight).sum := by
  induction xs with
  | nil => simp [freeMapList, FreeM.cost_pure]
  | cons a as ih =>
    simp [freeMapList, FreeM.cost_bind, ih]

/-- Entrywise modular reduction of `M ∈ ℤ^{d × d}` modulo `m` as a `FreeM DetOp` program. -/
@[expose] def reduceMatrixModProg {d : ℕ} (m : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) :
    FreeM DetOp (Matrix (Fin d) (Fin d) (ZMod m)) := do
  let coords : List (Fin d × Fin d) := List.ofFn (fun t : Fin (d * d) ↦ finProdFinEquiv.symm t)
  let vals ← freeMapList (fun p ↦ FreeM.lift (DetOp.modReduceEntry (M p.1 p.2) m)) coords
  pure (Matrix.of fun i j ↦ vals.getD (finProdFinEquiv (i, j)).val 0)

/-- Evaluation of `reduceMatrixModProg` when `eval` faithfully computes `modReduceEntry`. -/
theorem reduceMatrixModProg_eval {d : ℕ} (m : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (eval : {ι : Type} → DetOp ι → ι)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n)) :
    (reduceMatrixModProg m M).eval eval = M.map (Int.castRingHom (ZMod m)) := by
  simp only [reduceMatrixModProg, FreeM.eval_bind, FreeM.eval_pure, freeMapList_eval,
    FreeM.eval_lift, List.map_ofFn]
  ext i j
  have hlt : (finProdFinEquiv (i, j)).val < d * d := (finProdFinEquiv (i, j)).isLt
  rw [Matrix.of_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), Option.getD_some,
    List.getElem_ofFn]
  simp only [Function.comp_apply, Fin.eta, Equiv.symm_apply_apply, hrem, Matrix.map_apply,
    Int.coe_castRingHom]

/-- Exact cost of `reduceMatrixModProg` equals the sum of entrywise reduction costs. -/
theorem reduceMatrixModProg_cost {d : ℕ} {T : Type} [AddCommMonoid T]
    (m : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → T) :
    (reduceMatrixModProg m M).cost eval weight =
      ∑ p : Fin d × Fin d, weight (DetOp.modReduceEntry (M p.1 p.2) m) := by
  simp only [reduceMatrixModProg, FreeM.cost_bind, FreeM.cost_pure, add_zero, freeMapList_cost,
    FreeM.cost_lift, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d × Fin d ↦
    weight (DetOp.modReduceEntry (M p.1 p.2) m))

/-- **Algorithm for Lemma 5 (`lem:det_mod`, §2.3 `main.tex:469-487`)** as a `FreeM DetOp` program:
reduces `M` entrywise modulo `2Δ + 1`, computes the determinant in `ℤ_{2Δ + 1}`, and reconstructs
the signed integer determinant. -/
@[expose] def modDetProg {d : ℕ} (Δ : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) : FreeM DetOp ℤ := do
  let Mmod ← reduceMatrixModProg (2 * Δ + 1) M
  let detMod ← FreeM.lift (DetOp.modDet (2 * Δ + 1) Mmod)
  FreeM.lift (DetOp.signedReconstruct Δ detMod.val)

/-- **Algorithm for Corollary 4 (`cor:sign_unomodular_complexity`, §2.3 `main.tex:490-492`)**:
specializes `modDetProg` to `Δ = 1` (modulus `3`) for unimodular matrices. -/
@[expose] def unimodularDetProg {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) : FreeM DetOp ℤ :=
  modDetProg 1 U

/-- Evaluation correctness of `modDetProg` (Lemma 5). -/
theorem modDetProg_eval {d : ℕ} (Δ : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : |M.det| ≤ (Δ : ℤ))
    (eval : {ι : Type} → DetOp ι → ι)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hdet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    (hrec : ∀ (b r : ℕ), eval (DetOp.signedReconstruct b r) = reconstructSignedDet b r) :
    (modDetProg Δ M).eval eval = M.det := by
  simp only [modDetProg, FreeM.eval_bind, FreeM.eval_lift,
    reduceMatrixModProg_eval (2 * Δ + 1) M eval hrem, hdet, hrec]
  exact reconstructSignedDet_eq_det M hM

/-- Evaluation correctness of `unimodularDetProg` (Corollary 4). -/
theorem unimodularDetProg_eval {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnimodular U)
    (eval : {ι : Type} → DetOp ι → ι)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hdet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    (hrec : ∀ (b r : ℕ), eval (DetOp.signedReconstruct b r) = reconstructSignedDet b r) :
    (unimodularDetProg U).eval eval = U.det :=
  modDetProg_eval 1 U (le_of_eq hU) eval hrem hdet hrec

/-- Exact cost decomposition of `modDetProg` (Lemma 5). -/
theorem modDetProg_cost {d : ℕ} {T : Type} [AddCommMonoid T]
    (Δ : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → T)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hdet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det) :
    (modDetProg Δ M).cost eval weight =
      (∑ p : Fin d × Fin d, weight (DetOp.modReduceEntry (M p.1 p.2) (2 * Δ + 1))) +
        weight (DetOp.modDet (2 * Δ + 1) (M.map (Int.castRingHom (ZMod (2 * Δ + 1))))) +
        weight (DetOp.signedReconstruct Δ
          ((M.map (Int.castRingHom (ZMod (2 * Δ + 1)))).det.val)) := by
  simp only [modDetProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift,
    reduceMatrixModProg_eval (2 * Δ + 1) M eval hrem, reduceMatrixModProg_cost, hdet, add_assoc]

/-- `bitLength (2 * Δ + 1) ≤ 3 * bitLength Δ`. -/
theorem bitLength_two_mul_add_one_le (Δ : ℕ) :
    Cslib.RAM.bitLength (2 * Δ + 1) ≤ 3 * Cslib.RAM.bitLength Δ := by
  by_cases hΔ : Δ < 2
  · interval_cases Δ <;> decide
  · have h1 : Cslib.RAM.bitLength (2 * Δ + 1) ≤
        Cslib.RAM.bitLength (2 * Δ) + Cslib.RAM.bitLength 1 :=
      Cslib.RAM.bitLength_add_le (2 * Δ) 1
    have h2 : Cslib.RAM.bitLength (2 * Δ) ≤
        Cslib.RAM.bitLength 2 + Cslib.RAM.bitLength Δ :=
      Cslib.RAM.bitLength_mul_le 2 Δ
    have h1b : Cslib.RAM.bitLength 1 = 1 := by decide
    have h2b : Cslib.RAM.bitLength 2 = 2 := by decide
    have hge2 : Cslib.RAM.bitLength 2 ≤ Cslib.RAM.bitLength Δ :=
      Cslib.RAM.bitLength_mono (by omega)
    omega

/-- **Lemma 5 (Bit complexity reduction, general exponent `β ≥ 2`, §2.3 `main.tex:469-487`)**:
if determinant over `ZMod m` has bit complexity `Õ(d^β log m)`, entrywise remaindering modulo `m`
has bit complexity `Õ(log |a| + log m)`, and signed reconstruction takes `O(log m)` bit operations,
then `modDetProg Δ M` runs in bit complexity `Õ(d^β log Δ + d^2 log ‖M‖)`. -/
theorem modDetProg_bitComplexity {β : ℝ} (hβ : 2 ≤ β)
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hdet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    {T_mod T_rem : ℕ → ℕ → ℝ} {C_rec : ℝ} (hCrec : 0 ≤ C_rec)
    (hw_mod : ∀ {d : ℕ} (m : ℕ) (A : Matrix (Fin d) (Fin d) (ZMod m)),
      weight (DetOp.modDet m A) ≤ T_mod d (Cslib.RAM.bitLength m))
    (hw_rem : ∀ (a : ℤ) (m : ℕ),
      weight (DetOp.modReduceEntry a m) ≤
        T_rem (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength m))
    (hw_rec : ∀ (Δ r : ℕ),
      weight (DetOp.signedReconstruct Δ r) ≤ C_rec * (Cslib.RAM.bitLength (2 * Δ + 1) : ℝ))
    (hTmod : IsSoftO2 T_mod (fun d b ↦ (d : ℝ) ^ β * (b : ℝ)))
    (hTrem : IsSoftO2 T_rem (fun L b ↦ (L : ℝ) + (b : ℝ)))
    (hTrem_mono : ∀ {L₁ L₂ b : ℕ}, L₁ ≤ L₂ → T_rem L₁ b ≤ T_rem L₂ b) :
    ∃ T : ℕ → ℕ → ℕ → ℝ,
      IsSoftO3 T (fun d L b ↦ (d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) ∧
      ∀ {d : ℕ} (Δ : ℕ) (M : Matrix (Fin d) (Fin d) ℤ),
        1 ≤ d →
        (modDetProg Δ M).cost eval weight ≤ T d (matBitSize M) (Cslib.RAM.bitLength Δ) := by
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hTmod
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hTrem
  let T : ℕ → ℕ → ℕ → ℝ := fun d L b ↦
    (d : ℝ) ^ 2 * (C₂ * ((L : ℝ) + (3 * b : ℝ)) * polylogFactor k₂ (L + 3 * b)) +
    C₁ * ((d : ℝ) ^ β * (3 * b : ℝ)) * polylogFactor k₁ (d + 3 * b) +
    C_rec * (3 * b : ℝ)
  refine ⟨T, ?_, ?_⟩
  · -- Prove `IsSoftO3 T (fun d L b ↦ d^β * b + d^2 * L)`
    have hpf3 : ∀ (k n m : ℕ), n ≤ 3 * m → 1 ≤ m →
        polylogFactor k n ≤ (3 : ℝ) ^ k * polylogFactor k m := fun k n m hnm hm ↦
      (polylogFactor_mono_right k hnm).trans (polylogFactor_three_mul_le k hm)
    let K : ℕ := max k₁ k₂
    let C : ℝ := 3 * C₂ * (3 : ℝ) ^ k₂ + 3 * C₁ * (3 : ℝ) ^ k₁ + 3 * C_rec + 1
    refine ⟨C, K, by positivity, fun d L b hd hL hb ↦ ?_⟩
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hd2_le_β : (d : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ β := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by exact_mod_cast hβ)
    have h1_le_dβ : (1 : ℝ) ≤ (d : ℝ) ^ β := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := one_le_pow₀ hd1
      exact this.trans hd2_le_β
    have hSpos : 1 ≤ d + L + b := by omega
    have hpf_rem : polylogFactor k₂ (L + 3 * b) ≤ (3 : ℝ) ^ k₂ * polylogFactor K (d + L + b) :=
      (hpf3 k₂ (L + 3 * b) (d + L + b) (by omega) hSpos).trans
        (mul_le_mul_of_nonneg_left (polylogFactor_mono_left (le_max_right k₁ k₂) _) (by positivity))
    have hpf_mod : polylogFactor k₁ (d + 3 * b) ≤ (3 : ℝ) ^ k₁ * polylogFactor K (d + L + b) :=
      (hpf3 k₁ (d + 3 * b) (d + L + b) (by omega) hSpos).trans
        (mul_le_mul_of_nonneg_left (polylogFactor_mono_left (le_max_left k₁ k₂) _) (by positivity))
    have hpf1 : (1 : ℝ) ≤ polylogFactor K (d + L + b) := one_le_polylogFactor K (d + L + b)
    have hpf_nonneg : 0 ≤ polylogFactor K (d + L + b) := by linarith
    have hterm1 : (d : ℝ) ^ 2 * (C₂ * ((L : ℝ) + (3 * b : ℝ)) * polylogFactor k₂ (L + 3 * b)) ≤
        3 * C₂ * (3 : ℝ) ^ k₂ * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
          polylogFactor K (d + L + b) := by
      have hdom : (d : ℝ) ^ 2 * ((L : ℝ) + 3 * (b : ℝ)) ≤
          3 * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) := by
        have hm : (d : ℝ) ^ 2 * (b : ℝ) ≤ (d : ℝ) ^ β * (b : ℝ) :=
          mul_le_mul_of_nonneg_right hd2_le_β (by positivity)
        nlinarith
      calc (d : ℝ) ^ 2 * (C₂ * ((L : ℝ) + (3 * b : ℝ)) * polylogFactor k₂ (L + 3 * b))
          = C₂ * ((d : ℝ) ^ 2 * ((L : ℝ) + 3 * (b : ℝ))) * polylogFactor k₂ (L + 3 * b) := by ring
        _ ≤ C₂ * (3 * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ))) *
              ((3 : ℝ) ^ k₂ * polylogFactor K (d + L + b)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hdom hC₂.le) hpf_rem
              (by linarith [one_le_polylogFactor k₂ (L + 3 * b)]) (by positivity)
        _ = 3 * C₂ * (3 : ℝ) ^ k₂ * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
              polylogFactor K (d + L + b) := by ring
    have hterm2 : C₁ * ((d : ℝ) ^ β * (3 * b : ℝ)) * polylogFactor k₁ (d + 3 * b) ≤
        3 * C₁ * (3 : ℝ) ^ k₁ * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
          polylogFactor K (d + L + b) := by
      have hdom : (d : ℝ) ^ β * (b : ℝ) ≤ (d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ) := by
        linarith [show (0 : ℝ) ≤ (d : ℝ) ^ 2 * (L : ℝ) by positivity]
      calc C₁ * ((d : ℝ) ^ β * (3 * b : ℝ)) * polylogFactor k₁ (d + 3 * b)
          = 3 * C₁ * ((d : ℝ) ^ β * (b : ℝ)) * polylogFactor k₁ (d + 3 * b) := by ring
        _ ≤ 3 * C₁ * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
              ((3 : ℝ) ^ k₁ * polylogFactor K (d + L + b)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hdom (by positivity)) hpf_mod
              (by linarith [one_le_polylogFactor k₁ (d + 3 * b)]) (by positivity)
        _ = 3 * C₁ * (3 : ℝ) ^ k₁ * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
              polylogFactor K (d + L + b) := by ring
    have hterm3 : C_rec * (3 * b : ℝ) ≤
        3 * C_rec * ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
          polylogFactor K (d + L + b) := by
      have hb_le : (b : ℝ) ≤ (d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ) := by
        have h1 : (b : ℝ) ≤ (d : ℝ) ^ β * (b : ℝ) := le_mul_of_one_le_left (by positivity) h1_le_dβ
        linarith [show (0 : ℝ) ≤ (d : ℝ) ^ 2 * (L : ℝ) by positivity]
      have h3 : (b : ℝ) ≤ ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
          polylogFactor K (d + L + b) :=
        hb_le.trans (le_mul_of_one_le_right (by positivity) hpf1)
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3 * C_rec by positivity)
      linarith
    have hpos_extra : 0 ≤ ((d : ℝ) ^ β * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) *
        polylogFactor K (d + L + b) := by positivity
    simp only [T, C]
    linarith
  · -- Prove per-instance cost bound `(modDetProg Δ M).cost eval weight ≤ T d L b`
    intro d Δ M hd
    rw [modDetProg_cost Δ M eval weight hrem hdet]
    set m := 2 * Δ + 1
    set b := Cslib.RAM.bitLength Δ
    set bm := Cslib.RAM.bitLength m
    have hbm_pos : 1 ≤ bm := Cslib.RAM.one_le_bitLength m
    have hbm_le : bm ≤ 3 * b := bitLength_two_mul_add_one_le Δ
    have hbm_le_real : (bm : ℝ) ≤ (3 * b : ℝ) := by exact_mod_cast hbm_le
    have hL_pos : 1 ≤ matBitSize M := one_le_matBitSize M
    have hsum_rem :
        (∑ p : Fin d × Fin d, weight (DetOp.modReduceEntry (M p.1 p.2) m)) ≤
          (d : ℝ) ^ 2 * (C₂ * ((matBitSize M : ℝ) + (3 * b : ℝ)) *
            polylogFactor k₂ (matBitSize M + 3 * b)) := by
      have hentry : ∀ p : Fin d × Fin d,
          weight (DetOp.modReduceEntry (M p.1 p.2) m) ≤
            C₂ * ((matBitSize M : ℝ) + (3 * b : ℝ)) *
              polylogFactor k₂ (matBitSize M + 3 * b) := fun p ↦ by
        have hlen : Cslib.RAM.bitLength (M p.1 p.2).natAbs ≤ matBitSize M :=
          Cslib.RAM.bitLength_mono (natAbs_entry_le_matInfNorm M p.1 p.2)
        have h1 := (hw_rem (M p.1 p.2) m).trans (hTrem_mono hlen)
        have h2 := hb₂ (matBitSize M) bm hL_pos hbm_pos
        have hpf := polylogFactor_mono_right k₂ (Nat.add_le_add_left hbm_le (matBitSize M))
        have h3 : C₂ * ((matBitSize M : ℝ) + (bm : ℝ)) * polylogFactor k₂ (matBitSize M + bm) ≤
            C₂ * ((matBitSize M : ℝ) + (3 * b : ℝ)) * polylogFactor k₂ (matBitSize M + 3 * b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC₂.le) hpf
            (by linarith [one_le_polylogFactor k₂ (matBitSize M + bm)]) (by positivity)
        exact h1.trans (h2.trans h3)
      calc (∑ p : Fin d × Fin d, weight (DetOp.modReduceEntry (M p.1 p.2) m))
          ≤ ∑ _p : Fin d × Fin d,
              C₂ * ((matBitSize M : ℝ) + (3 * b : ℝ)) * polylogFactor k₂ (matBitSize M + 3 * b) :=
            Finset.sum_le_sum fun p _ ↦ hentry p
        _ = (d : ℝ) ^ 2 * (C₂ * ((matBitSize M : ℝ) + (3 * b : ℝ)) *
              polylogFactor k₂ (matBitSize M + 3 * b)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]
            ring
    have hmod_le :
        weight (DetOp.modDet m (M.map (Int.castRingHom (ZMod m)))) ≤
          C₁ * ((d : ℝ) ^ β * (3 * b : ℝ)) * polylogFactor k₁ (d + 3 * b) := by
      have h1 := hw_mod m (M.map (Int.castRingHom (ZMod m)))
      have h2 := hb₁ d bm hd hbm_pos
      have hpf := polylogFactor_mono_right k₁ (Nat.add_le_add_left hbm_le d)
      have h3 : C₁ * ((d : ℝ) ^ β * (bm : ℝ)) * polylogFactor k₁ (d + bm) ≤
          C₁ * ((d : ℝ) ^ β * (3 * b : ℝ)) * polylogFactor k₁ (d + 3 * b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbm_le_real (by positivity)) hC₁.le) hpf
          (by linarith [one_le_polylogFactor k₁ (d + bm)]) (by positivity)
      exact h1.trans (h2.trans h3)
    have hrec_le :
        weight (DetOp.signedReconstruct Δ ((M.map (Int.castRingHom (ZMod m))).det.val)) ≤
          C_rec * (3 * b : ℝ) :=
      (hw_rec Δ _).trans (mul_le_mul_of_nonneg_left hbm_le_real hCrec)
    simp only [T]
    linarith

/-- **Lemma 5 (`lem:det_mod`, §2.3 `main.tex:469-487`) at exponent `ω = omega ℚ`**:
computes `det M` (for `|det M| ≤ Δ`) in bit complexity `Õ(d^ω log Δ + d^2 log ‖M‖)`. -/
theorem lemma_det_mod_omega
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hdet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    (hrec : ∀ (b r : ℕ), eval (DetOp.signedReconstruct b r) = reconstructSignedDet b r)
    {T_mod T_rem : ℕ → ℕ → ℝ} {C_rec : ℝ} (hCrec : 0 ≤ C_rec)
    (hw_mod : ∀ {d : ℕ} (m : ℕ) (A : Matrix (Fin d) (Fin d) (ZMod m)),
      weight (DetOp.modDet m A) ≤ T_mod d (Cslib.RAM.bitLength m))
    (hw_rem : ∀ (a : ℤ) (m : ℕ),
      weight (DetOp.modReduceEntry a m) ≤
        T_rem (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength m))
    (hw_rec : ∀ (Δ r : ℕ),
      weight (DetOp.signedReconstruct Δ r) ≤ C_rec * (Cslib.RAM.bitLength (2 * Δ + 1) : ℝ))
    (hTmod : IsSoftO2 T_mod (fun d b ↦ (d : ℝ) ^ (omega ℚ) * (b : ℝ)))
    (hTrem : IsSoftO2 T_rem (fun L b ↦ (L : ℝ) + (b : ℝ)))
    (hTrem_mono : ∀ {L₁ L₂ b : ℕ}, L₁ ≤ L₂ → T_rem L₁ b ≤ T_rem L₂ b) :
    (∀ {d : ℕ} (Δ : ℕ) (M : Matrix (Fin d) (Fin d) ℤ),
      |M.det| ≤ (Δ : ℤ) → (modDetProg Δ M).eval eval = M.det) ∧
    ∃ T : ℕ → ℕ → ℕ → ℝ,
      IsSoftO3 T (fun d L b ↦ (d : ℝ) ^ (omega ℚ) * (b : ℝ) + (d : ℝ) ^ 2 * (L : ℝ)) ∧
      ∀ {d : ℕ} (Δ : ℕ) (M : Matrix (Fin d) (Fin d) ℤ),
        1 ≤ d →
        (modDetProg Δ M).cost eval weight ≤ T d (matBitSize M) (Cslib.RAM.bitLength Δ) :=
  ⟨fun Δ M hM ↦ modDetProg_eval Δ M hM eval hrem hdet hrec,
   modDetProg_bitComplexity (two_le_omega ℚ) eval weight hrem hdet hCrec
     hw_mod hw_rem hw_rec hTmod hTrem hTrem_mono⟩

/-- **Corollary 4 (`cor:sign_unomodular_complexity`, §2.3 `main.tex:490-492`)**:
for a unimodular matrix `U ∈ ℤ^{d × d}`, `unimodularDetProg U` computes `det U ∈ {-1, 1}` in
bit complexity `Õ(d^β + d^2 log ‖U‖)` (and `Õ(d^ω + d^2 log ‖U‖)` at `β = omega ℚ`). -/
theorem unimodularDetProg_bitComplexity {β : ℝ} (hβ : 2 ≤ β)
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hdet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    (hrec : ∀ (b r : ℕ), eval (DetOp.signedReconstruct b r) = reconstructSignedDet b r)
    {T_mod T_rem : ℕ → ℕ → ℝ} {C_rec : ℝ} (hCrec : 0 ≤ C_rec)
    (hw_mod : ∀ {d : ℕ} (m : ℕ) (A : Matrix (Fin d) (Fin d) (ZMod m)),
      weight (DetOp.modDet m A) ≤ T_mod d (Cslib.RAM.bitLength m))
    (hw_rem : ∀ (a : ℤ) (m : ℕ),
      weight (DetOp.modReduceEntry a m) ≤
        T_rem (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength m))
    (hw_rec : ∀ (Δ r : ℕ),
      weight (DetOp.signedReconstruct Δ r) ≤ C_rec * (Cslib.RAM.bitLength (2 * Δ + 1) : ℝ))
    (hTmod : IsSoftO2 T_mod (fun d b ↦ (d : ℝ) ^ β * (b : ℝ)))
    (hTrem : IsSoftO2 T_rem (fun L b ↦ (L : ℝ) + (b : ℝ)))
    (hTrem_mono : ∀ {L₁ L₂ b : ℕ}, L₁ ≤ L₂ → T_rem L₁ b ≤ T_rem L₂ b) :
    (∀ {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ),
      IsUnimodular U → (unimodularDetProg U).eval eval = U.det) ∧
    ∃ T : ℕ → ℕ → ℝ,
      IsSoftO2 T (fun d L ↦ (d : ℝ) ^ β + (d : ℝ) ^ 2 * (L : ℝ)) ∧
      ∀ {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ),
        1 ≤ d →
        (unimodularDetProg U).cost eval weight ≤ T d (matBitSize U) := by
  obtain ⟨T3, hT3soft, hT3cost⟩ :=
    modDetProg_bitComplexity hβ eval weight hrem hdet hCrec hw_mod hw_rem hw_rec
      hTmod hTrem hTrem_mono
  refine ⟨fun U hU ↦ unimodularDetProg_eval U hU eval hrem hdet hrec,
    fun d L ↦ T3 d L 1, ?_, ?_⟩
  · have h2 := isSoftO2_of_isSoftO3_one hT3soft (fun d L _ _ ↦ by positivity)
    simpa only [Nat.cast_one, mul_one] using h2
  · intro d U hd
    have h1 : Cslib.RAM.bitLength 1 = 1 := by decide
    simpa only [unimodularDetProg, h1] using hT3cost 1 U hd

end Papers.arxiv_2608_21932
