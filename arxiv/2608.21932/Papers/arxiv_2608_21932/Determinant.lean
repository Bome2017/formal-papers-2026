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

public import Papers.arxiv_2608_21932.Singularity
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 and Main Theorem: Determinant Computation via the Generalized Euclidean Algorithm

Formalizes Section 2.4 (`sec:analysis`) of Janina Reuter, "Computing the Determinant via the
Generalized Euclidean Algorithm" (`arXiv:2608.21932`):

* **Algorithm 3 (`alg:determinant`, `main.tex:499-520`)** as a `FreeM DetOp` program.
* **Theorem 2 (`main.tex:522-535`)**: correctness (`(determinantProg B).eval eval = B.det`) and
  bit-complexity reduction (`Õ(d^{ω(2)} log ‖B‖)`).
* **Unconditional concrete instantiation (`concreteDetEval`, `computeDeterminant`)** and
  non-degenerate intended-domain witnesses (including Figure 1 `fig:gcd_translate`, a `3 × 3`
  nonsingular negative-determinant matrix, a `3 × 3` singular nonzero matrix under an adversarial
  bogus linear-system solver, and joint non-vacuity of the bit-complexity hypotheses).

## Main definitions

* `prodListAuxProg`, `prodListProg`: monadic integer product computation tracking running
  partial-product bit lengths.
* `determinantProg`: Algorithm 3 (`alg:determinant`) as a `FreeM DetOp ℤ` program.
* `concreteDetEval`, `adversarialDetEval`, `computeDeterminant`: concrete unconditional
  interpreters for `DetOp` and resulting executable determinant algorithm.

## Main results

* `determinantProg_eval_eq_det`: exact correctness of Algorithm 3 for every `B ∈ ℤ^{d × d}`.
* `determinantProg_bitComplexity`, `theorem_determinant_omega`: Theorem 2 (`main.tex:522-535`),
  bounding Algorithm 3's bit complexity by `Õ(d^{ω(2)} log ‖B‖)`.
* `computeDeterminant_eq_det`: unconditional correctness `computeDeterminant B = B.det`.
* `figure1_example`, `nonsingular_finThree_witness`, `singular_finThree_adversarial_witness`,
  `determinant_complexity_nonvacuity`: concrete non-degenerate intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2608_21932

open Matrix Finset Cslib Cslib.Circuits.Arithmetic.MatrixMultiplication
open scoped BigOperators

/-! ### Monadic Product Computation (Algorithm 3, Line 12) -/

/-- Left-accumulating monadic product of a list of integers via `DetOp.intMul`. -/
@[expose] def prodListAuxProg : ℤ → List ℤ → FreeM DetOp ℤ
  | acc, [] => pure acc
  | acc, a :: as => do
    let acc' ← FreeM.lift (DetOp.intMul acc a)
    prodListAuxProg acc' as

/-- Monadic product of a list of integers via `DetOp.intMul`. -/
@[expose] def prodListProg (xs : List ℤ) : FreeM DetOp ℤ :=
  prodListAuxProg 1 xs

/-- Evaluation of `prodListAuxProg`. -/
theorem prodListAuxProg_eval (eval : {ι : Type} → DetOp ι → ι)
    (hmul : ∀ a b : ℤ, eval (DetOp.intMul a b) = a * b) (acc : ℤ) (xs : List ℤ) :
    (prodListAuxProg acc xs).eval eval = acc * xs.prod := by
  induction xs generalizing acc with
  | nil => simp [prodListAuxProg, FreeM.eval_pure]
  | cons a as ih =>
    simp only [prodListAuxProg, FreeM.eval_bind, FreeM.eval_lift, hmul, ih, List.prod_cons]
    ring

/-- Evaluation of `prodListProg`. -/
theorem prodListProg_eval (eval : {ι : Type} → DetOp ι → ι)
    (hmul : ∀ a b : ℤ, eval (DetOp.intMul a b) = a * b) (xs : List ℤ) :
    (prodListProg xs).eval eval = xs.prod := by
  rw [prodListProg, prodListAuxProg_eval eval hmul 1 xs, one_mul]

/-- Cost bound for `prodListAuxProg` when `acc ≥ 1` and all list elements are positive integers
with final product at most `H`: every intermediate multiplication involves integers `≤ H`. -/
theorem prodListAuxProg_cost_le (eval : {ι : Type} → DetOp ι → ι)
    (weight : {ι : Type} → DetOp ι → ℝ)
    (hmul : ∀ a b : ℤ, eval (DetOp.intMul a b) = a * b)
    {H : ℕ} {B_mul : ℝ}
    (hw : ∀ a b : ℤ, a.natAbs ≤ H → b.natAbs ≤ H → weight (DetOp.intMul a b) ≤ B_mul)
    (acc : ℤ) (xs : List ℤ)
    (hacc : 1 ≤ acc) (hxs : ∀ x ∈ xs, 1 ≤ x) (hprod : (acc * xs.prod).natAbs ≤ H) :
    (prodListAuxProg acc xs).cost eval weight ≤ (xs.length : ℝ) * B_mul := by
  induction xs generalizing acc with
  | nil =>
    simp [prodListAuxProg, FreeM.cost_pure]
  | cons a as ih =>
    have ha : 1 ≤ a := hxs a (by simp)
    have has : ∀ x ∈ as, 1 ≤ x := fun x hx ↦ hxs x (by simp [hx])
    have has_prod : 1 ≤ as.prod := by
      revert has
      clear ih hprod hw hxs
      induction as with
      | nil => intro _; simp
      | cons b bs ihb =>
        intro has
        simp only [List.prod_cons]
        have hb : 1 ≤ b := has b (by simp)
        have hbs : 1 ≤ bs.prod := ihb (fun x hx ↦ has x (by simp [hx]))
        nlinarith
    have ha_prod : 1 ≤ a * as.prod := by nlinarith
    have hacc_prod_le : acc.natAbs ≤ H := by
      have h1 : acc ≤ acc * (a * as.prod) := by nlinarith
      have h2 : acc.natAbs ≤ (acc * (a * as.prod)).natAbs := by
        rw [← Int.ofNat_le, ← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs,
          abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
        exact h1
      simpa [List.prod_cons] using h2.trans hprod
    have ha_le : a.natAbs ≤ H := by
      have h1 : a ≤ acc * (a * as.prod) := by nlinarith
      have h2 : a.natAbs ≤ (acc * (a * as.prod)).natAbs := by
        rw [← Int.ofNat_le, ← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs,
          abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
        exact h1
      simpa [List.prod_cons] using h2.trans hprod
    have hstep : weight (DetOp.intMul acc a) ≤ B_mul := hw acc a hacc_prod_le ha_le
    have hnext_prod : ((acc * a) * as.prod).natAbs ≤ H := by
      simpa [List.prod_cons, mul_assoc] using hprod
    have htail := ih (acc * a) (by nlinarith) has hnext_prod
    simp only [prodListAuxProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift, hmul,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ### Algorithm 3 (`alg:determinant`) and Theorem 2 -/

/-- **Algorithm 3 (`alg:determinant`, §2.4 `main.tex:499-520`)**:
computes `det(B)` for `B ∈ ℤ^{d × d}` by:
1. Setting `C = I_d` and testing singularity via Algorithm 2 (`singularityWithInvProg`).
2. Returning `0` if `B` is singular; otherwise continuing with `X = B⁻¹`.
3. Running the Generalized Euclidean Algorithm (`DetOp.genEuclid`) on `(B, I_d, X)` to obtain
   unimodular basis `S` and denominators `z_1, ..., z_d`.
4. Computing `det(S) ∈ {-1, 1}` via Corollary 4 (`unimodularDetProg`).
5. Multiplying `det(S) · ∏_{i=1}^d z_i`. -/
@[expose] def determinantProg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) : FreeM DetOp ℤ := do
  let singRes ← singularityWithInvProg B
  if singRes.1 then
    pure 0
  else
    match singRes.2 with
    | none => pure 0
    | some X =>
      let geaOut ← FreeM.lift (DetOp.genEuclid B (1 : Matrix (Fin d) (Fin d) ℤ) X)
      let detS ← unimodularDetProg geaOut.basis
      let absDet ← prodListProg (List.ofFn fun i : Fin d ↦ (geaOut.denoms i : ℤ))
      FreeM.lift (DetOp.intMul detS absDet)

/-- **Theorem 2 (Correctness, §2.4 `main.tex:522-535`)**:
Algorithm 3 computes `det(B)` for every `B ∈ ℤ^{d × d}` whenever the `DetOp` interpreter
satisfies the Algorithm 1 / Lemma 1 / Lemma 2 / Corollary 4 functional contracts (with zero
assumptions on `linSys` when `B` is singular). -/
theorem determinantProg_eval_eq_det {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (eval : {ι : Type} → DetOp ι → ι)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ))
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hCheck : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (L : ℕ),
      eval (DetOp.checkScaledId P L) =
        decide (P = (L : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ)))
    (hGEA : ∀ {k m : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (C : Matrix (Fin k) (Fin m) ℤ)
      (X : Matrix (Fin k) (Fin m) ℚ),
      (M.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ) →
      (∀ i : Fin k, 0 < (eval (DetOp.genEuclid M C X)).denoms i) ∧
      colLattice (eval (DetOp.genEuclid M C X)).basis = colLattice (colConcat M C) ∧
      M.det = (eval (DetOp.genEuclid M C X)).basis.det *
        ∏ i : Fin k, ((eval (DetOp.genEuclid M C X)).denoms i : ℤ))
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hmodDet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    (hrec : ∀ (b r : ℕ), eval (DetOp.signedReconstruct b r) = reconstructSignedDet b r)
    (hmul : ∀ a b : ℤ, eval (DetOp.intMul a b) = a * b) :
    (determinantProg B).eval eval = B.det := by
  by_cases hB : B.det = 0
  · simp only [determinantProg, FreeM.eval_bind,
      singularityWithInvProg_eval_singular B hB eval hMM hClear hCheck, ↓reduceIte,
      FreeM.eval_pure, hB]
  · have hsing := singularityWithInvProg_eval_nonsingular B hB eval hLS hMM hClear hCheck
    set X : Matrix (Fin d) (Fin d) ℚ := (B.map (Int.cast : ℤ → ℚ))⁻¹
    have hBX : (B.map (Int.cast : ℤ → ℚ)) * X =
        (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℚ) := by
      have hdetQ : (B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
        have h1 : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
          simpa using (RingHom.map_det (Int.castRingHom ℚ) B).symm
        rw [h1]; exact_mod_cast hB
      have h1 : (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℚ) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [h1]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ)
    obtain ⟨_, hlat, hdet_eq⟩ := hGEA B 1 X hBX
    have huni : IsUnimodular (eval (DetOp.genEuclid B 1 X)).basis := by
      refine isUnimodular_of_colLattice_eq_top ?_
      rw [hlat, colLattice_colConcat_one_eq_top]
    simp only [determinantProg, FreeM.eval_bind, hsing, Bool.false_eq_true, ↓reduceIte,
      FreeM.eval_lift, unimodularDetProg_eval _ huni eval hrem hmodDet hrec,
      prodListProg_eval eval hmul, List.prod_ofFn, hmul]
    exact hdet_eq.symm

/-- **Theorem 2 (Bit complexity reduction, general exponents `3 ≤ α` and `2 ≤ β ≤ α`,
§2.4 `main.tex:522-535`)**:
combines Lemma 3 (`singularityWithInvProg`), Theorem 1 (`DetOp.genEuclid` on `B ∪ I_d` in
`Õ(d · d^{α - 1} log ‖B‖) = Õ(d^α log ‖B‖)` with `‖S‖_∞ ≤ d · ‖B‖_∞`), Corollary 4
(`unimodularDetProg` in `Õ(d^β + d^2 log ‖S‖)`), and `Õ(b)` integer multiplication for line 12
to bound Algorithm 3's total bit complexity by `Õ(d^α log ‖B‖)`. -/
theorem determinantProg_bitComplexity {α β : ℝ} (hα : 3 ≤ α) (hβ2 : 2 ≤ β) (hβα : β ≤ α)
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ))
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hCheck : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (L : ℕ),
      eval (DetOp.checkScaledId P L) =
        decide (P = (L : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ)))
    (hGEA : ∀ {k m : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (C : Matrix (Fin k) (Fin m) ℤ)
      (X : Matrix (Fin k) (Fin m) ℚ),
      (M.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ) →
      (∀ i : Fin k, 0 < (eval (DetOp.genEuclid M C X)).denoms i) ∧
      colLattice (eval (DetOp.genEuclid M C X)).basis = colLattice (colConcat M C) ∧
      M.det = (eval (DetOp.genEuclid M C X)).basis.det *
        ∏ i : Fin k, ((eval (DetOp.genEuclid M C X)).denoms i : ℤ) ∧
      matInfNorm (eval (DetOp.genEuclid M C X)).basis ≤ k * matInfNorm M)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hmodDet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    (hrec : ∀ (b r : ℕ), eval (DetOp.signedReconstruct b r) = reconstructSignedDet b r)
    (hmul : ∀ a b : ℤ, eval (DetOp.intMul a b) = a * b)
    {T_LS T_MM T_clr T_chk T_GEA T_mod T_rem : ℕ → ℕ → ℝ} {T_intMul : ℕ → ℝ}
    {C_rec : ℝ} (hCrec : 0 ≤ C_rec)
    (hT_nonneg : ∀ d L, 1 ≤ d → 1 ≤ L →
      0 ≤ T_LS d L ∧ 0 ≤ T_MM d L ∧ 0 ≤ T_clr d L ∧ 0 ≤ T_chk d L ∧
      0 ≤ T_GEA d L ∧ 0 ≤ T_intMul L)
    (hw_LS : ∀ {d : ℕ} (M R : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matBitSize R ≤ d * matBitSize M →
      weight (DetOp.linSys M R) ≤ T_LS d (matBitSize M))
    (hw_MM : ∀ {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matInfNorm N ≤ (d * matInfNorm M) ^ d →
      weight (DetOp.intMatMul M N) ≤ T_MM d (matBitSize M))
    (hw_clr : ∀ {d : ℕ} (H : ℕ) (X : Matrix (Fin d) (Fin d) ℚ),
      1 ≤ d → weight (DetOp.clearDenoms H X) ≤ T_clr d (Cslib.RAM.bitLength H))
    (hw_chk : ∀ {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (L : ℕ),
      1 ≤ d → weight (DetOp.checkScaledId P L) ≤
        T_chk d (max (matBitSize P) (Cslib.RAM.bitLength L)))
    (hw_GEA : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (X : Matrix (Fin d) (Fin d) ℚ),
      1 ≤ d → weight (DetOp.genEuclid M (1 : Matrix (Fin d) (Fin d) ℤ) X) ≤
        T_GEA d (matBitSize M))
    (hw_mod : ∀ {d : ℕ} (m : ℕ) (A : Matrix (Fin d) (Fin d) (ZMod m)),
      weight (DetOp.modDet m A) ≤ T_mod d (Cslib.RAM.bitLength m))
    (hw_rem : ∀ (a : ℤ) (m : ℕ),
      weight (DetOp.modReduceEntry a m) ≤
        T_rem (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength m))
    (hw_rec : ∀ (Δ r : ℕ),
      weight (DetOp.signedReconstruct Δ r) ≤ C_rec * (Cslib.RAM.bitLength (2 * Δ + 1) : ℝ))
    (hw_mul : ∀ a b : ℤ,
      weight (DetOp.intMul a b) ≤
        T_intMul (max (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength b.natAbs)))
    (hTclr_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_clr d b₁ ≤ T_clr d b₂)
    (hTchk_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_chk d b₁ ≤ T_chk d b₂)
    (hTrem_mono : ∀ {L₁ L₂ b : ℕ}, L₁ ≤ L₂ → T_rem L₁ b ≤ T_rem L₂ b)
    (hTintMul_mono : ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_intMul b₁ ≤ T_intMul b₂)
    (hTLS : IsSoftO2 T_LS (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)))
    (hTMM : IsSoftO2 T_MM (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)))
    (hTclr : IsSoftO2 T_clr (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ)))
    (hTchk : IsSoftO2 T_chk (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ)))
    (hTGEA : IsSoftO2 T_GEA (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)))
    (hTmod : IsSoftO2 T_mod (fun d b ↦ (d : ℝ) ^ β * (b : ℝ)))
    (hTrem : IsSoftO2 T_rem (fun L b ↦ (L : ℝ) + (b : ℝ)))
    (hTintMul : ∃ (C_m : ℝ) (k_m : ℕ), 0 < C_m ∧ ∀ b : ℕ, 1 ≤ b →
      T_intMul b ≤ C_m * (b : ℝ) * polylogFactor k_m b) :
    (∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), (determinantProg B).eval eval = B.det) ∧
    ∃ T : ℕ → ℕ → ℝ,
      IsSoftO2 T (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) ∧
      ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), 1 ≤ d →
        (determinantProg B).cost eval weight ≤ T d (matBitSize B) := by
  have hGEA3 : ∀ {k m : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (C : Matrix (Fin k) (Fin m) ℤ)
      (X : Matrix (Fin k) (Fin m) ℚ),
      (M.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ) →
      (∀ i : Fin k, 0 < (eval (DetOp.genEuclid M C X)).denoms i) ∧
      colLattice (eval (DetOp.genEuclid M C X)).basis = colLattice (colConcat M C) ∧
      M.det = (eval (DetOp.genEuclid M C X)).basis.det *
        ∏ i : Fin k, ((eval (DetOp.genEuclid M C X)).denoms i : ℤ) :=
    fun M C X h ↦ let ⟨h1, h2, h3, _⟩ := hGEA M C X h; ⟨h1, h2, h3⟩
  have heval : ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), (determinantProg B).eval eval = B.det :=
    fun B ↦ determinantProg_eval_eq_det B eval hLS hMM hClear hCheck hGEA3 hrem hmodDet hrec hmul
  refine ⟨heval, ?_⟩
  obtain ⟨T_sing, hTsing_soft, hTsing_cost⟩ :=
    singularityWithInvProg_bitComplexity hα eval weight hClear hMM
      (fun d L hd hL ↦ let h := hT_nonneg d L hd hL; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hw_LS hw_MM hw_clr hw_chk hTclr_mono hTchk_mono hTLS hTMM hTclr hTchk
  obtain ⟨_, T_uni, hTuni_soft, hTuni_cost⟩ :=
    unimodularDetProg_bitComplexity hβ2 eval weight hrem hmodDet hrec hCrec
      hw_mod hw_rem hw_rec hTmod hTrem hTrem_mono
  obtain ⟨C_u, k_u, hCu, hbu⟩ := hTuni_soft
  obtain ⟨C_m, k_m, hCm, hbm⟩ := hTintMul
  let bS : ℕ → ℕ → ℕ := fun d L ↦ Cslib.RAM.bitLength d + L
  let bH : ℕ → ℕ → ℕ := fun d L ↦ d * (Cslib.RAM.bitLength d + L) + 1
  let T_sign_bnd : ℕ → ℕ → ℝ := fun d L ↦
    C_u * ((d : ℝ) ^ β + (d : ℝ) ^ 2 * (bS d L : ℝ)) * polylogFactor k_u (d + bS d L)
  let T_prod_bnd : ℕ → ℕ → ℝ := fun d L ↦
    ((d + 1 : ℕ) : ℝ) * (C_m * (bH d L : ℝ) * polylogFactor k_m (bH d L))
  let T : ℕ → ℕ → ℝ := fun d L ↦
    T_sing d L + T_GEA d L + T_sign_bnd d L + T_prod_bnd d L
  refine ⟨T, ?_, ?_⟩
  · -- Prove `IsSoftO2 T (fun d L ↦ d^α * L)`
    have hbitd_le_d : ∀ d : ℕ, 1 ≤ d → Cslib.RAM.bitLength d ≤ d + 1 := by
      intro d _
      have h1 : Nat.log 2 d ≤ d := Nat.log_le_self 2 d
      simp only [Cslib.RAM.bitLength]; omega
    have hsign_soft : IsSoftO2 T_sign_bnd (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) := by
      refine ⟨4 * C_u * (4 : ℝ) ^ k_u, k_u + 1, by positivity, fun d L hd hL ↦ ?_⟩
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hp1 : (1 : ℝ) ≤ polylogFactor 1 (d + L) := one_le_polylogFactor 1 (d + L)
      have hdβ_le : (d : ℝ) ^ β ≤ (d : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le hd1 hβα
      have hd2_le : (d : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ α := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; linarith)
      have hbS_le : (bS d L : ℝ) ≤ 3 * (L : ℝ) * polylogFactor 1 (d + L) := by
        have hbd := bitLength_le_two_mul_polylogFactor_one d L
        simp only [bS, Nat.cast_add]
        nlinarith
      have hsum_le : d + bS d L ≤ 8 * (d + L) ^ 2 := by
        have hbd := hbitd_le_d d hd
        simp only [bS]
        nlinarith
      have hpf : polylogFactor k_u (d + bS d L) ≤ (4 : ℝ) ^ k_u * polylogFactor k_u (d + L) :=
        polylogFactor_le_four_pow_of_sq_bound k_u hd hL hsum_le
      have hmain : (d : ℝ) ^ β + (d : ℝ) ^ 2 * (bS d L : ℝ) ≤
          4 * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor 1 (d + L) := by
        have h1 : (d : ℝ) ^ β ≤ (d : ℝ) ^ α * (L : ℝ) * polylogFactor 1 (d + L) := by
          calc (d : ℝ) ^ β ≤ (d : ℝ) ^ α := hdβ_le
            _ ≤ (d : ℝ) ^ α * (L : ℝ) := le_mul_of_one_le_right (by positivity) hL1
            _ ≤ (d : ℝ) ^ α * (L : ℝ) * polylogFactor 1 (d + L) :=
                le_mul_of_one_le_right (by positivity) hp1
        have h2 : (d : ℝ) ^ 2 * (bS d L : ℝ) ≤
            3 * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor 1 (d + L) := by
          calc (d : ℝ) ^ 2 * (bS d L : ℝ)
              ≤ (d : ℝ) ^ 2 * (3 * (L : ℝ) * polylogFactor 1 (d + L)) :=
                mul_le_mul_of_nonneg_left hbS_le (by positivity)
            _ = 3 * ((d : ℝ) ^ (2 : ℕ) * (L : ℝ)) * polylogFactor 1 (d + L) := by ring
            _ ≤ 3 * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor 1 (d + L) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hd2_le (by positivity)) (by norm_num))
                  (by positivity)
        linarith
      calc T_sign_bnd d L
          ≤ C_u * (4 * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor 1 (d + L)) *
              ((4 : ℝ) ^ k_u * polylogFactor k_u (d + L)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmain hCu.le) hpf
              (by linarith [one_le_polylogFactor k_u (d + bS d L)]) (by positivity)
        _ = 4 * C_u * (4 : ℝ) ^ k_u * ((d : ℝ) ^ α * (L : ℝ)) *
              (polylogFactor k_u (d + L) * polylogFactor 1 (d + L)) := by ring
        _ = 4 * C_u * (4 : ℝ) ^ k_u * ((d : ℝ) ^ α * (L : ℝ)) *
              polylogFactor (k_u + 1) (d + L) := by rw [polylogFactor_mul]
    have hprod_soft : IsSoftO2 T_prod_bnd (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) := by
      refine ⟨8 * C_m * (4 : ℝ) ^ k_m, k_m + 1, by positivity, fun d L hd hL ↦ ?_⟩
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hp1 : (1 : ℝ) ≤ polylogFactor 1 (d + L) := one_le_polylogFactor 1 (d + L)
      have hd2_le : (d : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ α := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; linarith)
      have hbH_le : (bH d L : ℝ) ≤ 4 * (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
        have hbd := bitLength_le_two_mul_polylogFactor_one d L
        have h1 : (d : ℝ) * polylogFactor 1 (d + L) ≤
            (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
          nlinarith [mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ d)]
        have h2 : (d : ℝ) * (L : ℝ) ≤ (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) :=
          le_mul_of_one_le_right (by positivity) hp1
        have h3 : (1 : ℝ) ≤ (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by nlinarith
        simp only [bH, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        nlinarith
      have hsum_le : bH d L ≤ 8 * (d + L) ^ 2 := by
        have hbd := hbitd_le_d d hd
        simp only [bH]
        nlinarith
      have hpf : polylogFactor k_m (bH d L) ≤ (4 : ℝ) ^ k_m * polylogFactor k_m (d + L) :=
        polylogFactor_le_four_pow_of_sq_bound k_m hd hL hsum_le
      have hd_plus : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
      calc T_prod_bnd d L
          ≤ (2 * (d : ℝ)) * (C_m * (4 * (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L)) *
              ((4 : ℝ) ^ k_m * polylogFactor k_m (d + L))) := by
            refine mul_le_mul hd_plus ?_ (by
              have := one_le_polylogFactor k_m (bH d L); positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbH_le hCm.le) hpf
              (by linarith [one_le_polylogFactor k_m (bH d L)]) (by positivity)
        _ = 8 * C_m * (4 : ℝ) ^ k_m * ((d : ℝ) ^ (2 : ℕ) * (L : ℝ)) *
              (polylogFactor k_m (d + L) * polylogFactor 1 (d + L)) := by ring
        _ = 8 * C_m * (4 : ℝ) ^ k_m * ((d : ℝ) ^ (2 : ℕ) * (L : ℝ)) *
              polylogFactor (k_m + 1) (d + L) := by rw [polylogFactor_mul]
        _ ≤ 8 * C_m * (4 : ℝ) ^ k_m * ((d : ℝ) ^ α * (L : ℝ)) *
              polylogFactor (k_m + 1) (d + L) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hd2_le (by positivity)) (by positivity))
              (by linarith [one_le_polylogFactor (k_m + 1) (d + L)])
    have hf0 : ∀ d L : ℕ, 1 ≤ d → 1 ≤ L → (0 : ℝ) ≤ (d : ℝ) ^ α * (L : ℝ) :=
      fun _ _ _ _ ↦ by positivity
    exact isSoftO2_add (isSoftO2_add (isSoftO2_add hTsing_soft hTGEA hf0) hsign_soft hf0)
      hprod_soft hf0
  · -- Prove per-instance cost bound `(determinantProg B).cost eval weight ≤ T d (matBitSize B)`
    intro d B hd
    set L := matBitSize B
    have hL1 : 1 ≤ L := one_le_matBitSize B
    have hsing_cost := hTsing_cost B hd
    have hnn := hT_nonneg d L hd hL1
    have hsign_nn : 0 ≤ T_sign_bnd d L := by
      have := one_le_polylogFactor k_u (d + bS d L); positivity
    have hprod_nn : 0 ≤ T_prod_bnd d L := by
      have := one_le_polylogFactor k_m (bH d L); positivity
    by_cases hB : B.det = 0
    · simp only [determinantProg, FreeM.cost_bind,
        singularityWithInvProg_eval_singular B hB eval hMM hClear hCheck, ↓reduceIte,
        FreeM.cost_pure, add_zero, T]
      linarith [hnn.2.2.2.2.1]
    · have hsing := singularityWithInvProg_eval_nonsingular B hB eval hLS hMM hClear hCheck
      set X : Matrix (Fin d) (Fin d) ℚ := (B.map (Int.cast : ℤ → ℚ))⁻¹
      have hBX : (B.map (Int.cast : ℤ → ℚ)) * X =
          (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℚ) := by
        have hdetQ : (B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
          have h1 : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
            simpa using (RingHom.map_det (Int.castRingHom ℚ) B).symm
          rw [h1]; exact_mod_cast hB
        have h1 : (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℚ) = 1 := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        rw [h1]
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ)
      obtain ⟨hzpos, hlat, hdet_eq, hSnorm⟩ := hGEA B 1 X hBX
      set out := eval (DetOp.genEuclid B 1 X)
      have huni : IsUnimodular out.basis :=
        isUnimodular_of_colLattice_eq_top (hlat.trans (colLattice_colConcat_one_eq_top B))
      have hGEA_cost : weight (DetOp.genEuclid B 1 X) ≤ T_GEA d L := hw_GEA B X hd
      have hSbits : matBitSize out.basis ≤ bS d L := by
        have h1 := matBitSize_le_bitLength_of_infNorm_le out.basis hSnorm
        have h2 := Cslib.RAM.bitLength_mul_le d (matInfNorm B)
        have hL_eq : L = Cslib.RAM.bitLength (matInfNorm B) := matBitSize_eq_bitLength B
        simp only [bS]
        omega
      have huni_cost : (unimodularDetProg out.basis).cost eval weight ≤ T_sign_bnd d L := by
        have h1 := hTuni_cost out.basis hd
        have h2 := hbu d (matBitSize out.basis) hd (one_le_matBitSize out.basis)
        have hpf := polylogFactor_mono_right k_u (Nat.add_le_add_left hSbits d)
        have hSbitsR : (matBitSize out.basis : ℝ) ≤ (bS d L : ℝ) := by exact_mod_cast hSbits
        have h3 : C_u * ((d : ℝ) ^ β + (d : ℝ) ^ 2 * (matBitSize out.basis : ℝ)) *
            polylogFactor k_u (d + matBitSize out.basis) ≤ T_sign_bnd d L := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCu.le) hpf
            (by linarith [one_le_polylogFactor k_u (d + matBitSize out.basis)]) (by positivity)
          linarith [mul_le_mul_of_nonneg_left hSbitsR (show (0 : ℝ) ≤ (d : ℝ) ^ 2 by positivity)]
        exact h1.trans (h2.trans h3)
      set H := (d * matInfNorm B) ^ d
      have hH_bits : Cslib.RAM.bitLength H ≤ bH d L := bitLength_pow_mul_le d (matInfNorm B)
      have hB_mul_bound : ∀ a b : ℤ, a.natAbs ≤ H → b.natAbs ≤ H →
          weight (DetOp.intMul a b) ≤ C_m * (bH d L : ℝ) * polylogFactor k_m (bH d L) := by
        intro a b ha hb
        have h1 := hw_mul a b
        have ha' : Cslib.RAM.bitLength a.natAbs ≤ bH d L :=
          (Cslib.RAM.bitLength_mono ha).trans hH_bits
        have hb' : Cslib.RAM.bitLength b.natAbs ≤ bH d L :=
          (Cslib.RAM.bitLength_mono hb).trans hH_bits
        have h2 := hTintMul_mono (max_le ha' hb')
        exact h1.trans (h2.trans (hbm (bH d L) (by simp [bH])))
      have hprod_natAbs : (∏ i : Fin d, (out.denoms i : ℤ)).natAbs ≤ H := by
        have habs : |B.det| = ∏ i : Fin d, (out.denoms i : ℤ) := by
          rw [hdet_eq, abs_mul, huni, one_mul, abs_of_nonneg]
          exact Finset.prod_nonneg fun i _ ↦ Int.natCast_nonneg _
        have h1 : (∏ i : Fin d, (out.denoms i : ℤ)).natAbs = B.det.natAbs := by
          have : ((∏ i : Fin d, (out.denoms i : ℤ)).natAbs : ℤ) = (B.det.natAbs : ℤ) := by
            rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, ← habs, abs_abs]
          exact_mod_cast this
        rw [h1]
        exact natAbs_det_le_pow_mul_infNorm B
      set zs : List ℤ := List.ofFn fun i : Fin d ↦ (out.denoms i : ℤ)
      have hzs_pos : ∀ x ∈ zs, 1 ≤ x := by
        intro x hx
        simp only [zs, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact_mod_cast hzpos i
      have hzs_prod : (1 * zs.prod).natAbs ≤ H := by
        simpa [zs, List.prod_ofFn] using hprod_natAbs
      have hprod_cost : (prodListProg zs).cost eval weight ≤
          (d : ℝ) * (C_m * (bH d L : ℝ) * polylogFactor k_m (bH d L)) := by
        have h1 := prodListAuxProg_cost_le eval weight hmul hB_mul_bound 1 zs le_rfl hzs_pos
          hzs_prod
        simpa [prodListProg, zs, List.length_ofFn] using h1
      have hfinal_mul_cost :
          weight (DetOp.intMul out.basis.det zs.prod) ≤
            C_m * (bH d L : ℝ) * polylogFactor k_m (bH d L) := by
        refine hB_mul_bound out.basis.det zs.prod ?_ (by simpa using hzs_prod)
        have h1 : out.basis.det.natAbs = 1 := isUnimodular_iff_natAbs_det.mp huni
        rw [h1]
        have hdetpos : 1 ≤ B.det.natAbs := Int.natAbs_pos.mpr hB
        exact hdetpos.trans (natAbs_det_le_pow_mul_infNorm B)
      have huni_eval :
          (unimodularDetProg (eval (DetOp.genEuclid B 1 X)).basis).eval eval =
            (eval (DetOp.genEuclid B 1 X)).basis.det :=
        unimodularDetProg_eval out.basis huni eval hrem hmodDet hrec
      simp only [determinantProg, FreeM.cost_bind, hsing, Bool.false_eq_true, ↓reduceIte,
        FreeM.cost_lift, FreeM.eval_lift, huni_eval, prodListProg_eval eval hmul]
      dsimp only [out, zs] at huni_cost hprod_cost hfinal_mul_cost
      simp only [T, T_prod_bnd, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Theorem 2 (`main.tex:522-535`) at exponents `ω(2) = rectOmega ℚ 2` and `ω = omega ℚ`**:
Algorithm 3 computes `det(B)` for every `B ∈ ℤ^{d × d}` in bit complexity
`Õ(d^{ω(2)} log ‖B‖)`. -/
theorem theorem_determinant_omega
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ))
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hCheck : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (L : ℕ),
      eval (DetOp.checkScaledId P L) =
        decide (P = (L : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ)))
    (hGEA : ∀ {k m : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (C : Matrix (Fin k) (Fin m) ℤ)
      (X : Matrix (Fin k) (Fin m) ℚ),
      (M.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ) →
      (∀ i : Fin k, 0 < (eval (DetOp.genEuclid M C X)).denoms i) ∧
      colLattice (eval (DetOp.genEuclid M C X)).basis = colLattice (colConcat M C) ∧
      M.det = (eval (DetOp.genEuclid M C X)).basis.det *
        ∏ i : Fin k, ((eval (DetOp.genEuclid M C X)).denoms i : ℤ) ∧
      matInfNorm (eval (DetOp.genEuclid M C X)).basis ≤ k * matInfNorm M)
    (hrem : ∀ (a : ℤ) (n : ℕ), eval (DetOp.modReduceEntry a n) = (a : ZMod n))
    (hmodDet : ∀ {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod n)),
      eval (DetOp.modDet n A) = A.det)
    (hrec : ∀ (b r : ℕ), eval (DetOp.signedReconstruct b r) = reconstructSignedDet b r)
    (hmul : ∀ a b : ℤ, eval (DetOp.intMul a b) = a * b)
    {T_LS T_MM T_clr T_chk T_GEA T_mod T_rem : ℕ → ℕ → ℝ} {T_intMul : ℕ → ℝ}
    {C_rec : ℝ} (hCrec : 0 ≤ C_rec)
    (hT_nonneg : ∀ d L, 1 ≤ d → 1 ≤ L →
      0 ≤ T_LS d L ∧ 0 ≤ T_MM d L ∧ 0 ≤ T_clr d L ∧ 0 ≤ T_chk d L ∧
      0 ≤ T_GEA d L ∧ 0 ≤ T_intMul L)
    (hw_LS : ∀ {d : ℕ} (M R : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matBitSize R ≤ d * matBitSize M →
      weight (DetOp.linSys M R) ≤ T_LS d (matBitSize M))
    (hw_MM : ∀ {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matInfNorm N ≤ (d * matInfNorm M) ^ d →
      weight (DetOp.intMatMul M N) ≤ T_MM d (matBitSize M))
    (hw_clr : ∀ {d : ℕ} (H : ℕ) (X : Matrix (Fin d) (Fin d) ℚ),
      1 ≤ d → weight (DetOp.clearDenoms H X) ≤ T_clr d (Cslib.RAM.bitLength H))
    (hw_chk : ∀ {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (L : ℕ),
      1 ≤ d → weight (DetOp.checkScaledId P L) ≤
        T_chk d (max (matBitSize P) (Cslib.RAM.bitLength L)))
    (hw_GEA : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (X : Matrix (Fin d) (Fin d) ℚ),
      1 ≤ d → weight (DetOp.genEuclid M (1 : Matrix (Fin d) (Fin d) ℤ) X) ≤
        T_GEA d (matBitSize M))
    (hw_mod : ∀ {d : ℕ} (m : ℕ) (A : Matrix (Fin d) (Fin d) (ZMod m)),
      weight (DetOp.modDet m A) ≤ T_mod d (Cslib.RAM.bitLength m))
    (hw_rem : ∀ (a : ℤ) (m : ℕ),
      weight (DetOp.modReduceEntry a m) ≤
        T_rem (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength m))
    (hw_rec : ∀ (Δ r : ℕ),
      weight (DetOp.signedReconstruct Δ r) ≤ C_rec * (Cslib.RAM.bitLength (2 * Δ + 1) : ℝ))
    (hw_mul : ∀ a b : ℤ,
      weight (DetOp.intMul a b) ≤
        T_intMul (max (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength b.natAbs)))
    (hTclr_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_clr d b₁ ≤ T_clr d b₂)
    (hTchk_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_chk d b₁ ≤ T_chk d b₂)
    (hTrem_mono : ∀ {L₁ L₂ b : ℕ}, L₁ ≤ L₂ → T_rem L₁ b ≤ T_rem L₂ b)
    (hTintMul_mono : ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_intMul b₁ ≤ T_intMul b₂)
    (hTLS : IsSoftO2 T_LS (fun d L ↦ (d : ℝ) ^ (rectOmega ℚ 2) * (L : ℝ)))
    (hTMM : IsSoftO2 T_MM (fun d L ↦ (d : ℝ) ^ (rectOmega ℚ 2) * (L : ℝ)))
    (hTclr : IsSoftO2 T_clr (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ)))
    (hTchk : IsSoftO2 T_chk (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ)))
    (hTGEA : IsSoftO2 T_GEA (fun d L ↦ (d : ℝ) ^ (rectOmega ℚ 2) * (L : ℝ)))
    (hTmod : IsSoftO2 T_mod (fun d b ↦ (d : ℝ) ^ (omega ℚ) * (b : ℝ)))
    (hTrem : IsSoftO2 T_rem (fun L b ↦ (L : ℝ) + (b : ℝ)))
    (hTintMul : ∃ (C_m : ℝ) (k_m : ℕ), 0 < C_m ∧ ∀ b : ℕ, 1 ≤ b →
      T_intMul b ≤ C_m * (b : ℝ) * polylogFactor k_m b) :
    (∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), (determinantProg B).eval eval = B.det) ∧
    ∃ T : ℕ → ℕ → ℝ,
      IsSoftO2 T (fun d L ↦ (d : ℝ) ^ (rectOmega ℚ 2) * (L : ℝ)) ∧
      ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), 1 ≤ d →
        (determinantProg B).cost eval weight ≤ T d (matBitSize B) :=
  determinantProg_bitComplexity (three_le_rectOmega_two ℚ) (two_le_omega ℚ)
    (omega_le_rectOmega_two ℚ) eval weight hLS hMM hClear hCheck hGEA hrem hmodDet hrec hmul
    hCrec hT_nonneg hw_LS hw_MM hw_clr hw_chk hw_GEA hw_mod hw_rem hw_rec hw_mul
    hTclr_mono hTchk_mono hTrem_mono hTintMul_mono
    hTLS hTMM hTclr hTchk hTGEA hTmod hTrem hTintMul

/-! ### Unconditional Concrete Instantiation and Intended-Domain Witnesses -/

/-- Concrete mathematical interpreter for `DetOp` using exact rational inversion on nonsingular
matrices, our executable Algorithm 1 (`generalizedEuclid`), exact integer multiplication, and
exact `ZMod` determinant computation. -/
noncomputable def concreteDetEval : {ι : Type} → DetOp ι → ι
  | _, DetOp.linSys M R =>
      if M.det = 0 then none else some ((M.map (Int.cast : ℤ → ℚ))⁻¹ * (R.map (Int.cast : ℤ → ℚ)))
  | _, DetOp.intMatMul M N => M * N
  | _, DetOp.genEuclid B C X => generalizedEuclid B C X
  | _, DetOp.modDet _ M => M.det
  | _, DetOp.modReduceEntry a m => (a : ZMod m)
  | _, DetOp.clearDenoms H X =>
      if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
        some (ratMatrixDenLcm X, clearRatMatrixDen X)
      else none
  | _, DetOp.checkScaledId P L =>
      decide (P = (L : ℤ) • (1 : Matrix (Fin _) (Fin _) ℤ))
  | _, DetOp.intMul a b => a * b
  | _, DetOp.signedReconstruct Δ r => reconstructSignedDet Δ r

/-- Adversarial interpreter identical to `concreteDetEval` except that `linSys` returns a bogus
rational matrix `some 1` whenever `M` is singular, testing Algorithm 2's verification step. -/
noncomputable def adversarialDetEval : {ι : Type} → DetOp ι → ι
  | _, DetOp.linSys M R =>
      if M.det = 0 then some 1
      else some ((M.map (Int.cast : ℤ → ℚ))⁻¹ * (R.map (Int.cast : ℤ → ℚ)))
  | _, op => concreteDetEval op

/-- Concrete Algorithm 3 determinant function evaluated under `concreteDetEval`. -/
noncomputable def computeDeterminant {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) : ℤ :=
  (determinantProg B).eval concreteDetEval

private theorem concreteDetEval_linSys {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ) (hM : M.det ≠ 0) :
    ∃ X, concreteDetEval (DetOp.linSys M R) = some X ∧
      (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ) := by
  refine ⟨(M.map (Int.cast : ℤ → ℚ))⁻¹ * (R.map (Int.cast : ℤ → ℚ)), ?_, ?_⟩
  · simp [concreteDetEval, hM]
  · have hdetQ : (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      have h1 : (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℚ) M).symm
      rw [h1]; exact_mod_cast hM
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ), Matrix.one_mul]

private theorem concreteDetEval_genEuclid {k m : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (C : Matrix (Fin k) (Fin m) ℤ) (X : Matrix (Fin k) (Fin m) ℚ)
    (hMX : (M.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    (∀ i : Fin k, 0 < (concreteDetEval (DetOp.genEuclid M C X)).denoms i) ∧
    colLattice (concreteDetEval (DetOp.genEuclid M C X)).basis = colLattice (colConcat M C) ∧
    M.det = (concreteDetEval (DetOp.genEuclid M C X)).basis.det *
      ∏ i : Fin k, ((concreteDetEval (DetOp.genEuclid M C X)).denoms i : ℤ) ∧
    matInfNorm (concreteDetEval (DetOp.genEuclid M C X)).basis ≤ k * matInfNorm M := by
  have ⟨h1, h2⟩ := generalizedEuclid_det_eq_mul_prod M C X hMX
  exact ⟨h1, generalizedEuclid_colLattice_eq M C X hMX, h2, generalizedEuclid_infNorm_le M C X hMX⟩

/-- **Unconditional correctness of Algorithm 3**: `computeDeterminant B = B.det` for every square
integer matrix `B ∈ ℤ^{d × d}` under standard Lean axioms alone. -/
theorem computeDeterminant_eq_det {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    computeDeterminant B = B.det :=
  determinantProg_eval_eq_det B concreteDetEval concreteDetEval_linSys
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun M C X h ↦ let ⟨h1, h2, h3, _⟩ := concreteDetEval_genEuclid M C X h; ⟨h1, h2, h3⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Figure 1 (`fig:gcd_translate`, §1.2 `main.tex:308-315`)** verification:
on `B = (a₁, a₂) = [[2, 4], [4, 0]]` and `C = (a₃) = [[3], [3]]`, Algorithm 1 produces a basis `S`
of `ℒ(B ∪ C)` with `det(B) = -16 = det(S) · ∏ z_i` and `sgn(det B) = sgn(det S) = -1`. -/
theorem figure1_example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 2
      | 0, 1 => 4
      | 1, 0 => 4
      | _, _ => 0
    let C : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 3
    let X : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun i _ ↦
      if i.val = 0 then (3 : ℚ) / 4 else (3 : ℚ) / 8
    B.det = -16 ∧
      colLattice (generalizedEuclid B C X).basis = colLattice (colConcat B C) ∧
      B.det = (generalizedEuclid B C X).basis.det *
        ∏ i : Fin 2, ((generalizedEuclid B C X).denoms i : ℤ) ∧
      Int.sign (generalizedEuclid B C X).basis.det = -1 := by
  intro B C X
  have hdet : B.det = -16 := by simp [B, Matrix.det_fin_two]
  have hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, C, X, Matrix.mul_apply] <;> norm_num
  have hlat := generalizedEuclid_colLattice_eq B C X hBX
  have hmul := (generalizedEuclid_det_eq_mul_prod B C X hBX).2
  have hsgn := generalizedEuclid_sign_det_eq B C X hBX
  have hneg16 : Int.sign (-16 : ℤ) = -1 := by decide
  rw [hdet, hneg16] at hsgn
  exact ⟨hdet, hlat, hmul, hsgn.symm⟩

/-- Non-degenerate `3 × 3` nonsingular negative-determinant witness for Algorithm 3 and
Corollaries 2–3: on `B₃ = [[2, 1, 0], [1, 0, 3], [0, 2, 1]]`, `det(B₃) = -13`, Algorithm 2
returns `false`, Algorithm 1 yields unimodular `S` with `det(S) = -1` and `∏ z_i = 13`, and
Algorithm 3 returns `-13`. -/
theorem nonsingular_finThree_witness :
    let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3
      | 2, 0 => 0 | 2, 1 => 2 | _, _ => 1
    B.det = -13 ∧
      (singularityProg B).eval concreteDetEval = false ∧
      computeDeterminant B = -13 := by
  intro B
  have hdet : B.det = -13 := by
    simp [B, Matrix.det_fin_three]
  have hsing : (singularityProg B).eval concreteDetEval = false := by
    have hiff := singularityProg_eval_iff_det_eq_zero B concreteDetEval
      concreteDetEval_linSys (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    cases h : (singularityProg B).eval concreteDetEval
    · rfl
    · exfalso
      have h0 : B.det = 0 := hiff.mp h
      omega
  refine ⟨hdet, hsing, ?_⟩
  rw [computeDeterminant_eq_det, hdet]

/-- Non-degenerate `3 × 3` singular nonzero witness under the adversarial linear-system solver
`adversarialDetEval` (which returns bogus `some 1` on singular inputs): Algorithm 2 still detects
singularity (`true`) and Algorithm 3 returns `0 = det(B)`. -/
theorem singular_finThree_adversarial_witness :
    let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
      | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 6
      | 2, 0 => 1 | 2, 1 => 0 | _, _ => 1
    B ≠ 0 ∧ B.det = 0 ∧
      (singularityProg B).eval adversarialDetEval = true ∧
      (determinantProg B).eval adversarialDetEval = 0 := by
  intro B
  have hne : B ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp [B] at this
  have hdet : B.det = 0 := by
    simp [B, Matrix.det_fin_three]
  have hadv_linSys : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, adversarialDetEval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ) := by
    intro k M R hM
    simpa [adversarialDetEval, concreteDetEval, hM] using concreteDetEval_linSys M R hM
  have hsing : (singularityProg B).eval adversarialDetEval = true :=
    (singularityProg_eval_iff_det_eq_zero B adversarialDetEval hadv_linSys
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).mpr hdet
  have hres : (determinantProg B).eval adversarialDetEval = 0 := by
    rw [determinantProg_eval_eq_det B adversarialDetEval hadv_linSys
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun M C X h ↦ let ⟨h1, h2, h3, _⟩ := concreteDetEval_genEuclid M C X h; ⟨h1, h2, h3⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), hdet]
  exact ⟨hne, hdet, hsing, hres⟩

/-- Concrete polynomial bit-cost function on `DetOp` (with exponents `α = 4`, `β = 3`) demonstrating
joint non-vacuity of all hypotheses of `determinantProg_bitComplexity`. -/
noncomputable def concreteBitWeight : {ι : Type} → DetOp ι → ℝ
  | _, @DetOp.linSys d M _ => (d : ℝ) ^ (4 : ℝ) * (matBitSize M : ℝ)
  | _, @DetOp.intMatMul d M _ => (d : ℝ) ^ (4 : ℝ) * (matBitSize M : ℝ)
  | _, @DetOp.genEuclid d _ B _ _ => (d : ℝ) ^ (4 : ℝ) * (matBitSize B : ℝ)
  | _, @DetOp.modDet d m _ => (d : ℝ) ^ (3 : ℝ) * (Cslib.RAM.bitLength m : ℝ)
  | _, DetOp.modReduceEntry a m =>
      (Cslib.RAM.bitLength a.natAbs : ℝ) + (Cslib.RAM.bitLength m : ℝ)
  | _, @DetOp.clearDenoms d H _ => (d : ℝ) ^ (2 : ℕ) * (Cslib.RAM.bitLength H : ℝ)
  | _, @DetOp.checkScaledId d P L =>
      (d : ℝ) ^ (2 : ℕ) * (max (matBitSize P) (Cslib.RAM.bitLength L) : ℝ)
  | _, DetOp.intMul a b =>
      (max (Cslib.RAM.bitLength a.natAbs) (Cslib.RAM.bitLength b.natAbs) : ℝ)
  | _, DetOp.signedReconstruct Δ _ => (Cslib.RAM.bitLength (2 * Δ + 1) : ℝ)

/-- Joint non-vacuity witness for `determinantProg_bitComplexity`: `concreteDetEval` and
`concreteBitWeight` simultaneously inhabit all hypotheses of `determinantProg_bitComplexity`
at exponents `α = 4`, `β = 3`. -/
theorem determinant_complexity_nonvacuity :
    ∃ T : ℕ → ℕ → ℝ,
      IsSoftO2 T (fun d L ↦ (d : ℝ) ^ (4 : ℝ) * (L : ℝ)) ∧
      ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), 1 ≤ d →
        (determinantProg B).cost concreteDetEval concreteBitWeight ≤ T d (matBitSize B) := by
  have h := determinantProg_bitComplexity (α := 4) (β := 3) (by norm_num) (by norm_num)
    (by norm_num) concreteDetEval concreteBitWeight
    concreteDetEval_linSys (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    concreteDetEval_genEuclid (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (T_LS := fun d L ↦ (d : ℝ) ^ (4 : ℝ) * (L : ℝ))
    (T_MM := fun d L ↦ (d : ℝ) ^ (4 : ℝ) * (L : ℝ))
    (T_clr := fun d b ↦ (d : ℝ) ^ (2 : ℕ) * (b : ℝ))
    (T_chk := fun d b ↦ (d : ℝ) ^ (2 : ℕ) * (b : ℝ))
    (T_GEA := fun d L ↦ (d : ℝ) ^ (4 : ℝ) * (L : ℝ))
    (T_mod := fun d b ↦ (d : ℝ) ^ (3 : ℝ) * (b : ℝ))
    (T_rem := fun L b ↦ (L : ℝ) + (b : ℝ))
    (T_intMul := fun b ↦ (b : ℝ))
    (C_rec := 1) (by norm_num)
    (fun d L _ _ ↦ ⟨by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩)
    (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ by simp [concreteBitWeight])
    (fun _ _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp [concreteBitWeight])
    (fun _ _ ↦ by simp [concreteBitWeight])
    (fun hb ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity))
    (fun hb ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity))
    (fun hL ↦ by exact_mod_cast Nat.add_le_add_right hL _)
    (fun hb ↦ by exact_mod_cast hb)
    isSoftO2_refl
    isSoftO2_refl
    isSoftO2_refl
    isSoftO2_refl
    isSoftO2_refl
    isSoftO2_refl
    isSoftO2_refl
    ⟨1, 0, one_pos, fun b _ ↦ by rw [polylogFactor_zero, one_mul, mul_one]⟩
  exact h.2

end Papers.arxiv_2608_21932
