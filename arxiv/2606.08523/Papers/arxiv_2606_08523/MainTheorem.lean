module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Brown, Istvan Miklos,
   "Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality", arXiv:2606.08523 (v1),
   https://arxiv.org/abs/2606.08523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BoxEqualityILP.Decider
public import Papers.arxiv_2606_08523.CapacityBounds
public import Papers.arxiv_2606_08523.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality

This module establishes the main algorithmic theorem for compressed $t$-uniform hypergraphicality
parameterized by $(k, t)$ unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), combining the fixed-parameter Turing machine reduction in
`Papers.arxiv-2606.08523.Reduction` with the coefficient bit-length bounds in
`Papers.arxiv-2606.08523.CapacityBounds` and the unconditional box-equality ILP FPT decider
(`Optimization.inFPT_of_fptReducible_boxEqualityILP`):

1. **Encoding bit-length bound**: derives an explicit linear upper bound
   `length_encodeIntHalfspaceProblem_hypergraphIP_le` in terms of `compressedInputBitSize`.
2. **Main FPT theorem and fixed-parameter slices**: proves `compressedHypergraphicality_inFPT`,
   the exact compressed-bit-size runtime bound
   `compressedHypergraphicality_fpt_compressedInputBitSize`,
   the distinct-degree and positive-count restriction `distinctCompressedHypergraphicality_inFPT`,
   and deterministic polynomial-time decidability `compressedHypergraphicalityFixedKT_inP` for
   every fixed parameter pair $(k, t)$.
3. **Intended-domain non-vacuity witness**: proves `exists_compressedHypergraphicality_fpt_witness`,
   bundling `compressedHypergraphicality_inFPT` jointly with positive multi-class realizations and
   a handshaking-divisible capacity-infeasible counter-instance for $3$-uniform hypergraphs.

## Main declarations

- `Papers.arxiv_2606_08523.length_encodeIntHalfspaceProblem_hypergraphIP_le`
- `Papers.arxiv_2606_08523.compressedHypergraphicality_inFPT`
- `Papers.arxiv_2606_08523.compressedHypergraphicality_fpt_compressedInputBitSize`
- `Papers.arxiv_2606_08523.distinctCompressedHypergraphicality_inFPT`
- `Papers.arxiv_2606_08523.compressedHypergraphicalityFixedKT_inP`
- `Papers.arxiv_2606_08523.exists_compressedHypergraphicality_fpt_witness`

## Source correspondence

- `sn-article.tex` (`arXiv:2606.08523v1`, Section 3,
  lines 492–507):
  - Encoding bit-size bound (`sn-article.tex:503–506`):
    `length_encodeIntHalfspaceProblem_hypergraphIP_le`.
  - Theorem 1 (`sn-article.tex:493–495`): `compressedHypergraphicality_inFPT`,
    `compressedHypergraphicality_fpt_compressedInputBitSize`,
    `distinctCompressedHypergraphicality_inFPT`, `compressedHypergraphicalityFixedKT_inP`.

## Formalization notes

See `Papers/arxiv_2606_08523/CapacityBounds.lean` and `Papers/arxiv_2606_08523/README.md` for the
exponent correction ($x_i \le t$ in place of $x_i \le k$) in `sn-article.tex:503`.
-/

public section

namespace Papers.arxiv_2606_08523

open Computability Finset Turing

/-! ### Encoding Size Bound, Theorem 1, Fixed-Parameter Slices, and Non-Vacuity -/

private lemma lt_two_pow_length_encodeBinaryNat' (n : ℕ) :
    n < 2 ^ (encodeBinaryNat n).length := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hbits_len : (encodeBinaryNat n).length = Nat.size n := by
      rw [encodeBinaryNat_def, Nat.size_eq_bits_len]
    rw [hbits_len]
    exact Nat.lt_size_self n

private lemma nat_log_two_le_length_encodeBinaryNat (n : ℕ) :
    Nat.log 2 n ≤ (encodeBinaryNat n).length := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlt := (Nat.pow_log_le_self 2 hn).trans_lt (lt_two_pow_length_encodeBinaryNat' n)
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt).le

private lemma nat_log_two_le_self (n : ℕ) : Nat.log 2 n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlt : 2 ^ Nat.log 2 n < 2 ^ n :=
      (Nat.pow_log_le_self 2 hn).trans_lt Nat.lt_two_pow_self
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt).le

/-- Explicit binary bit-length bound for `Optimization.encodeIntHalfspaceProblem (hypergraphIP q)`:
linear in `compressedInputBitSize q.2` with coefficients depending solely on `(k, t)`. -/
theorem length_encodeIntHalfspaceProblem_hypergraphIP_le (q : ℕ × List (ℕ × ℕ)) :
    (Optimization.encodeIntHalfspaceProblem (hypergraphIP q)).length ≤
      let k := q.2.length
      let t := q.1
      let N := (t + 1) ^ k
      2 * (2 * k + 2 * N + 3) + 2 * (N + 3) +
        (2 * k + 2 * N) *
          (2 * ((t + 1) * compressedInputBitSize q.2 + 4) + N * (2 * (t + 3))) := by
  dsimp only
  let k := q.2.length
  let t := q.1
  let codes := validTypeCodes k t
  let n := codes.length
  let N := (t + 1) ^ k
  let L := compressedInputBitSize q.2
  have hn_le : n ≤ N := by
    change (validTypeCodes k t).length ≤ (t + 1) ^ k
    rw [validTypeCodes_def]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hvars_le : (hypergraphIP q).numVars ≤ N := by
    rw [hypergraphIP_numVars]
    exact hn_le
  have hrows_le : (hypergraphIP q).numRows ≤ 2 * k + 2 * N := by
    rw [hypergraphIP_numRows]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hn_le) _
  let Aeq : Matrix (Fin k) (Fin n) ℤ :=
    Matrix.of fun (i : Fin k) (j : Fin n) ↦ (typeCodeDigit t codes[j] i.1 : ℤ)
  let beq : Fin k → ℤ := fun i : Fin k ↦ ((q.2[i]).2 : ℤ) * ((q.2[i]).1 : ℤ)
  let u : Fin n → ℤ := fun j : Fin n ↦ (hypergraphCodeCapacity t q.2 codes[j] : ℤ)
  let P₀ := Optimization.IntHalfspaceProblem.ofEqAndBox Aeq beq (fun _ : Fin n ↦ 0) u
  have hb_log' : ∀ P : Optimization.IntHalfspaceProblem, P = P₀ →
      ∀ i : Fin P.numRows, Nat.log 2 (P.b i).natAbs ≤ (t + 1) * L + 1 := by
    intro P hP i
    subst hP
    rw [Optimization.IntHalfspaceProblem.ofEqAndBox_b]
    split_ifs with h1 h2 h3
    · let r : Fin k := ⟨i.1, h1⟩
      have hnat : (beq r).natAbs = (q.2[r]).2 * (q.2[r]).1 := by
        dsimp only [beq]
        rw [← Nat.cast_mul, Int.natAbs_natCast]
      rw [hnat]
      have hlen :=
        (nat_log_two_le_length_encodeBinaryNat _).trans
          (length_encodeBinaryNat_classDegRhs_le_compressedInputBitSize q.2 r)
      have hL_le : L ≤ (t + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos t)
      dsimp only [L] at hlen hL_le ⊢
      omega
    · let r : Fin k := ⟨i.1 - k, by omega⟩
      have hnat : (-beq r).natAbs = (q.2[r]).2 * (q.2[r]).1 := by
        dsimp only [beq]
        rw [Int.natAbs_neg, ← Nat.cast_mul, Int.natAbs_natCast]
      rw [hnat]
      have hlen :=
        (nat_log_two_le_length_encodeBinaryNat _).trans
          (length_encodeBinaryNat_classDegRhs_le_compressedInputBitSize q.2 r)
      have hL_le : L ≤ (t + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos t)
      dsimp only [L] at hlen hL_le ⊢
      omega
    · simp
    · set m : Fin n := ⟨i.1 - (2 * k + n), by
        have := i.2.trans_eq (Optimization.IntHalfspaceProblem.ofEqAndBox_numRows Aeq beq _ u)
        omega⟩
      dsimp only [u]
      rw [Int.natAbs_natCast, hypergraphCodeCapacity_eq_typeCapacity]
      have hmem : edgeTypeOfCode k t codes[m] ∈ edgeTypes k t :=
        edgeTypeOfCode_mem_edgeTypes (List.getElem_mem m.isLt)
      have hlen :=
        (nat_log_two_le_length_encodeBinaryNat _).trans
          (length_encodeBinaryNat_typeCapacity_le_compressedInputBitSize q.2 hmem)
      have htL : t * L ≤ (t + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ t)
      dsimp only [k, L] at hlen htL ⊢
      omega
  have hb_log := hb_log' (hypergraphIP q) (hypergraphIP_def q)
  have hA_log' : ∀ P : Optimization.IntHalfspaceProblem, P = P₀ →
      ∀ (i : Fin P.numRows) (j : Fin P.numVars), Nat.log 2 (P.A i j).natAbs ≤ t := by
    intro P hP i j
    subst hP
    rw [Optimization.IntHalfspaceProblem.ofEqAndBox_A]
    split_ifs with h1 h2 h3 h4 h5
    · dsimp only [Aeq]
      rw [Matrix.of_apply, Int.natAbs_natCast]
      exact (nat_log_two_le_self _).trans (typeCodeDigit_le _ _ _)
    · dsimp only [Aeq]
      rw [Matrix.of_apply, Int.natAbs_neg, Int.natAbs_natCast]
      exact (nat_log_two_le_self _).trans (typeCodeDigit_le _ _ _)
    · simp
    · simp
    · simp
    · simp
  have hA_log := hA_log' (hypergraphIP q) (hypergraphIP_def q)
  have hrow_sum : ∀ i : Fin (hypergraphIP q).numRows,
      2 * (Nat.log 2 ((hypergraphIP q).b i).natAbs + 3) +
          ∑ j : Fin (hypergraphIP q).numVars,
            2 * (Nat.log 2 ((hypergraphIP q).A i j).natAbs + 3) ≤
        2 * ((t + 1) * L + 4) + N * (2 * (t + 3)) := by
    intro i
    have hb := hb_log i
    have hA_sum :
        ∑ j : Fin (hypergraphIP q).numVars, 2 * (Nat.log 2 ((hypergraphIP q).A i j).natAbs + 3) ≤
          N * (2 * (t + 3)) := by
      calc
        ∑ j : Fin (hypergraphIP q).numVars,
            2 * (Nat.log 2 ((hypergraphIP q).A i j).natAbs + 3)
          ≤ ∑ _j : Fin (hypergraphIP q).numVars, 2 * (t + 3) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have := hA_log i j
            omega
        _ = (hypergraphIP q).numVars * (2 * (t + 3)) := by
            rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        _ ≤ N * (2 * (t + 3)) := Nat.mul_le_mul_right _ hvars_le
    omega
  have hmain := Optimization.length_encodeIntHalfspaceProblem_le (hypergraphIP q)
  have hrows_log : Nat.log 2 (hypergraphIP q).numRows ≤ 2 * k + 2 * N :=
    (nat_log_two_le_self _).trans hrows_le
  have hvars_log : Nat.log 2 (hypergraphIP q).numVars ≤ N :=
    (nat_log_two_le_self _).trans hvars_le
  have hsum_rows :
      ∑ i : Fin (hypergraphIP q).numRows,
          (2 * (Nat.log 2 ((hypergraphIP q).b i).natAbs + 3) +
            ∑ j : Fin (hypergraphIP q).numVars,
              2 * (Nat.log 2 ((hypergraphIP q).A i j).natAbs + 3)) ≤
        (2 * k + 2 * N) * (2 * ((t + 1) * L + 4) + N * (2 * (t + 3))) := by
    calc
      ∑ i : Fin (hypergraphIP q).numRows,
          (2 * (Nat.log 2 ((hypergraphIP q).b i).natAbs + 3) +
            ∑ j : Fin (hypergraphIP q).numVars,
              2 * (Nat.log 2 ((hypergraphIP q).A i j).natAbs + 3))
        ≤ ∑ _i : Fin (hypergraphIP q).numRows,
            (2 * ((t + 1) * L + 4) + N * (2 * (t + 3))) :=
          Finset.sum_le_sum fun i _ ↦ hrow_sum i
      _ = (hypergraphIP q).numRows * (2 * ((t + 1) * L + 4) + N * (2 * (t + 3))) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ (2 * k + 2 * N) * (2 * ((t + 1) * L + 4) + N * (2 * (t + 3))) :=
          Nat.mul_le_mul_right _ hrows_le
  exact hmain.trans
    (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hrows_log 3))
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hvars_log 3)))
      hsum_rows)

/-- **Theorem 1** (Brown--Miklos, `arXiv:2606.08523v1`): $t$-uniform hypergraphicality on
compressed degree-multiplicity pairs belongs to `Computability.InFPT` parameterized by
`hypergraphicalityParam q = Nat.pair k t`. -/
theorem compressedHypergraphicality_inFPT :
    Computability.InFPT encodeHypergraphicalityInst hypergraphicalityParam
      compressedHypergraphicalityLanguage :=
  Optimization.inFPT_of_fptReducible_boxEqualityILP
    fptReducible_compressedHypergraphicality_boxILP

/-- Compressed-bit-size runtime form of Theorem 1: `compressedHypergraphicalityLanguage` admits a
multi-stack Turing machine decider running in time `F (k, t) * qPoly.eval (compressedInputBitSize
q.2)`, strictly bounded in terms of the compressed pair bit length `L = compressedInputBitSize q.2`.
-/
theorem compressedHypergraphicality_fpt_compressedInputBitSize :
    ∃ (d : ℕ × List (ℕ × ℕ) → Bool)
      (M : Turing.TM2Computable encodeHypergraphicalityInst encodeBool d)
      (F : ℕ × ℕ → ℕ) (qPoly : Polynomial ℕ),
      (∀ q, q ∈ compressedHypergraphicalityLanguage ↔ d q = true) ∧
        ∀ q, Nonempty (Turing.TM2OutputsInTime M.tm
          ((encodeHypergraphicalityInst q).map M.inputAlphabet.invFun)
          (some ((encodeBool (d q)).map M.outputAlphabet.invFun))
          (F (q.2.length, q.1) * qPoly.eval (compressedInputBitSize q.2))) := by
  rcases Computability.inFPT_iff.mp compressedHypergraphicality_inFPT with ⟨d, hd, hcomp⟩
  rcases Computability.computableInFPTTime_iff_exists_poly.mp hcomp with ⟨F₀, p, _, ⟨TM⟩⟩
  have hpoly_mul : ∀ (m n : ℕ), 1 ≤ m → p.eval (m * n) ≤ m ^ p.natDegree * p.eval n := by
    intro m n hm
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow_le : m ^ i ≤ m ^ p.natDegree := Nat.pow_le_pow_right hm hi_le
    calc
      p.coeff i * (m * n) ^ i = p.coeff i * (m ^ i * n ^ i) := by rw [mul_pow]
      _ ≤ p.coeff i * (m ^ p.natDegree * n ^ i) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
      _ = m ^ p.natDegree * (p.coeff i * n ^ i) := by ring
  let B : ℕ → ℕ := fun t ↦ 2 * (encodeBinaryNat t).length + 3
  let F' : ℕ × ℕ → ℕ := fun kt ↦ F₀ (Nat.pair kt.1 kt.2) * (B kt.2) ^ p.natDegree
  let qPoly : Polynomial ℕ := p.comp (Polynomial.X + 1)
  let M : Turing.TM2Computable encodeHypergraphicalityInst encodeBool d :=
    { toTM2ComputableAux := TM.toTM2ComputableAux
      outputsFun := fun q ↦ ⟨(TM.outputsFun q).steps, (TM.outputsFun q).evals_in_steps⟩ }
  refine ⟨d, M, F', qPoly, hd, fun q ↦ ?_⟩
  refine ⟨(TM.outputsFun q).mono ?_⟩
  have hlen : (encodeHypergraphicalityInst q).length ≤
      B q.1 * (compressedInputBitSize q.2 + 1) := by
    rw [length_encodeHypergraphicalityInst_eq]
    dsimp only [B]
    nlinarith
  have hB1 : 1 ≤ B q.1 := by dsimp only [B]; omega
  have hp_le : p.eval (encodeHypergraphicalityInst q).length ≤
      (B q.1) ^ p.natDegree * qPoly.eval (compressedInputBitSize q.2) := by
    calc
      p.eval (encodeHypergraphicalityInst q).length
        ≤ p.eval (B q.1 * (compressedInputBitSize q.2 + 1)) := p.monotone_eval_nat hlen
      _ ≤ (B q.1) ^ p.natDegree * p.eval (compressedInputBitSize q.2 + 1) :=
          hpoly_mul (B q.1) (compressedInputBitSize q.2 + 1) hB1
      _ = (B q.1) ^ p.natDegree * qPoly.eval (compressedInputBitSize q.2) := by
          simp only [qPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_one]
  calc
    F₀ (hypergraphicalityParam q) * p.eval (encodeHypergraphicalityInst q).length
      ≤ F₀ (hypergraphicalityParam q) *
          ((B q.1) ^ p.natDegree * qPoly.eval (compressedInputBitSize q.2)) :=
        Nat.mul_le_mul_left _ hp_le
    _ = F' (q.2.length, q.1) * qPoly.eval (compressedInputBitSize q.2) := by
        dsimp only [F']
        rw [hypergraphicalityParam_apply, numDegreeClasses_apply]
        ring

/-- Theorem 1 restricted to normalized instances satisfying distinct degrees
(`HasDistinctDegrees q.2`) and positive vertex counts (`HasPosCounts q.2`). -/
theorem distinctCompressedHypergraphicality_inFPT :
    Computability.InFPT (encodeHypergraphicalityInst ∘ Subtype.val)
      (hypergraphicalityParam ∘ Subtype.val)
      {q : {q : ℕ × List (ℕ × ℕ) // HasDistinctDegrees q.2 ∧ HasPosCounts q.2} |
        q.1 ∈ compressedHypergraphicalityLanguage} := by
  have hmap : ComputableInPolyTime (encodeHypergraphicalityInst ∘ Subtype.val)
      encodeHypergraphicalityInst
      (Subtype.val :
        {q : ℕ × List (ℕ × ℕ) // HasDistinctDegrees q.2 ∧ HasPosCounts q.2} →
          ℕ × List (ℕ × ℕ)) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact compressedHypergraphicality_inFPT.of_polyTimeMap id Computable.id hmap (fun _ ↦ Iff.rfl)
    (fun _ ↦ le_rfl)

/-- Fixed-parameter slice of Theorem 1: for every fixed class count `k` and uniformity `t`,
compressed `t`-uniform hypergraphicality restricted to instances with `k` classes belongs to
deterministic polynomial time `Computability.InP`. -/
theorem compressedHypergraphicalityFixedKT_inP (k t : ℕ) :
    Computability.InP (encodeHypergraphicalityInst ∘ Subtype.val)
      {q : {q : ℕ × List (ℕ × ℕ) // hypergraphicalityParam q = Nat.pair k t} |
        q.1 ∈ compressedHypergraphicalityLanguage} := by
  classical
  rcases Computability.inFPT_iff.mp compressedHypergraphicality_inFPT with ⟨dec, hdec, hcomp⟩
  rcases Computability.computableInFPTTime_iff_exists_poly.mp hcomp with ⟨F, p, _, ⟨TM⟩⟩
  refine Computability.inP_iff.mpr ⟨dec ∘ Subtype.val, ?_, ?_⟩
  · intro q
    exact hdec q.1
  · refine Computability.computableInPolyTime_iff.mpr
      ⟨{ tm := TM.tm
         inputAlphabet := TM.inputAlphabet
         outputAlphabet := TM.outputAlphabet
         time := Polynomial.C (F (Nat.pair k t)) * p
         outputsFun := fun q ↦ ?_ }⟩
    have hout := TM.outputsFun q.1
    rw [q.2] at hout
    simpa only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C] using hout

/-- Intended-domain non-vacuity witness bundling `compressedHypergraphicality_inFPT` and
`distinctCompressedHypergraphicality_inFPT` jointly with a realized mixed `3`-uniform instance
(`mixedBipartiteClasses`), a handshaking-divisible capacity-infeasible instance
(`overfullTripleClasses`), and the disjoint clique union instance
(`disjointCliqueUnionClasses`). -/
theorem exists_compressedHypergraphicality_fpt_witness :
    Computability.InFPT encodeHypergraphicalityInst hypergraphicalityParam
      compressedHypergraphicalityLanguage ∧
      Computability.InFPT (encodeHypergraphicalityInst ∘ Subtype.val)
        (hypergraphicalityParam ∘ Subtype.val)
        {q : {q : ℕ × List (ℕ × ℕ) // HasDistinctDegrees q.2 ∧ HasPosCounts q.2} |
          q.1 ∈ compressedHypergraphicalityLanguage} ∧
      ((3, mixedBipartiteClasses) ∈ compressedHypergraphicalityLanguage ∧
        HasDistinctDegrees mixedBipartiteClasses ∧ HasPosCounts mixedBipartiteClasses) ∧
      ((3, overfullTripleClasses) ∉ compressedHypergraphicalityLanguage ∧
        HasDistinctDegrees overfullTripleClasses ∧ HasPosCounts overfullTripleClasses ∧
        3 ∣ ∑ v : ClassVertex overfullTripleClasses, prescribedDegree overfullTripleClasses v) ∧
      ((3, disjointCliqueUnionClasses) ∈ compressedHypergraphicalityLanguage ∧
        hypergraphicalityParam (3, disjointCliqueUnionClasses) = Nat.pair 2 3 ∧
        HasDistinctDegrees disjointCliqueUnionClasses ∧
        HasPosCounts disjointCliqueUnionClasses) := by
  refine ⟨compressedHypergraphicality_inFPT, distinctCompressedHypergraphicality_inFPT,
    ⟨mem_compressedHypergraphicalityLanguage_iff.mpr isHypergraphical_mixedBipartiteClasses,
      hasDistinctDegrees_mixedBipartiteClasses, hasPosCounts_mixedBipartiteClasses⟩,
    ⟨mt mem_compressedHypergraphicalityLanguage_iff.mp not_isHypergraphical_overfullTripleClasses,
      hasDistinctDegrees_overfullTripleClasses, hasPosCounts_overfullTripleClasses,
      dvd_sum_prescribedDegree_overfullTripleClasses⟩,
    ⟨mem_compressedHypergraphicalityLanguage_iff.mpr isHypergraphical_disjointCliqueUnionClasses,
      ?_, ?_⟩⟩
  · rw [hypergraphicalityParam_apply, numDegreeClasses_apply, disjointCliqueUnionClasses_def]
    rfl
  · exact ⟨by rw [hasDistinctDegrees_iff, disjointCliqueUnionClasses_def]; decide,
      by simp [disjointCliqueUnionClasses_def]⟩

end Papers.arxiv_2606_08523
