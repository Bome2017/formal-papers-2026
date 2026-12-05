module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19976.Consequences
public import Papers.arxiv_2603_19976.TokenParsers

/-!
# Polynomial-Time Computability of $\textsc{ETR-AMI}$ to Constrained Gram Reductions

Proves polynomial-time computability (`Computability.ComputableInPolyTime`) of:
- `reduceETRAMIToGram2`,
- `reduceETRAMIToGramFixedR r hr` for every fixed `r ≥ 2`.

## Main declarations

- `computableInPolyTime_reduceETRAMIToGram2`
- `computableInPolyTime_reduceETRAMIToGramFixedR`

## Source correspondence

- `04_reduction.tex`.
- `05_consequences.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-! ### Bit-level compilers for `reduceETRAMIToGram2` and `reduceETRAMIToGramFixedR` -/

/-- Number of 4-token constraint blocks starting at offset `n + 1` in `L : List Bool`. -/
def countETRAMIConstraintsBits (L : List Bool) : ℕ :=
  let n := readUnaryToken L 0
  (List.range L.length).countP (fun idx ↦
    decide (skipUnaryTokens L (n + 1) (4 * idx) < L.length))

/-- Encode one 4-token $\textsc{ETR-AMI}$ constraint at offset `p` in `L` into an affine Gram
constraint with anchor `e1 = 0` and variable row offset `varOff` (`2` for rank 2, `r` for
rank `r`). -/
def compileETRAMIConstraintBits (varOff : ℕ) (L : List Bool) (p : ℕ) : List Bool :=
  let tag := readUnaryToken L p
  let i := readNthUnaryToken L p 1
  let j := readNthUnaryToken L p 2
  let k := readNthUnaryToken L p 3
  let r1 := encodeRatTokens 1
  let rm1 := encodeRatTokens (-1)
  let r0 := encodeRatTokens 0
  if decide (tag = 0) then
    encodeUnaryNat 1 ++ (encodeUnaryNat 0 ++ encodeUnaryNat (i + varOff) ++ r1) ++ r1
  else if decide (tag = 1) then
    encodeUnaryNat 3 ++
      (encodeUnaryNat 0 ++ encodeUnaryNat (j + varOff) ++ r1) ++
      (encodeUnaryNat 0 ++ encodeUnaryNat (k + varOff) ++ r1) ++
      (encodeUnaryNat 0 ++ encodeUnaryNat (i + varOff) ++ rm1) ++
      r0
  else
    encodeUnaryNat 2 ++
      (encodeUnaryNat (j + varOff) ++ encodeUnaryNat (k + varOff) ++ r1) ++
      (encodeUnaryNat 0 ++ encodeUnaryNat (i + varOff) ++ rm1) ++
      r1

/-- Bit-level implementation of `reduceETRAMIToGram2`. -/
def reduceETRAMIToGram2Bits (L : List Bool) : List Bool :=
  let n := readUnaryToken L 0
  let m := countETRAMIConstraintsBits L
  let r1 := encodeRatTokens 1
  let r0 := encodeRatTokens 0
  let anchors :=
    (encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ r1) ++
    (encodeUnaryNat 1 ++ encodeUnaryNat 1 ++ r1) ++
    (encodeUnaryNat 0 ++ encodeUnaryNat 1 ++ r0)
  let varEntries :=
    (List.range n).flatMap fun i ↦
      encodeUnaryNat 1 ++ encodeUnaryNat (i + 2) ++ r1
  let affs :=
    (List.range m).flatMap fun idx ↦
      compileETRAMIConstraintBits 2 L (skipUnaryTokens L (n + 1) (4 * idx))
  encodeUnaryNat (n + 2) ++
    encodeUnaryNat (n + 3) ++
    anchors ++ varEntries ++
    encodeUnaryNat m ++
    affs

/-- Bit-level implementation of `reduceETRAMIToGramFixedR r hr` for fixed `r ≥ 2`. -/
def reduceETRAMIToGramFixedRBits (r : ℕ) (L : List Bool) : List Bool :=
  let n := readUnaryToken L 0
  let m := countETRAMIConstraintsBits L
  let r1 := encodeRatTokens 1
  let r0 := encodeRatTokens 0
  let anchorEntries :=
    (List.range r).flatMap fun a ↦
      (List.range r).flatMap fun b ↦
        encodeUnaryNat a ++ encodeUnaryNat b ++ (if decide (a = b) then r1 else r0)
  let varEntries :=
    (List.range n).flatMap fun i ↦
      (encodeUnaryNat 1 ++ encodeUnaryNat (i + r) ++ r1) ++
      ((List.range (r - 2)).flatMap fun d ↦
        encodeUnaryNat (d + 2) ++ encodeUnaryNat (i + r) ++ r0)
  let affs :=
    (List.range m).flatMap fun idx ↦
      compileETRAMIConstraintBits r L (skipUnaryTokens L (n + 1) (4 * idx))
  encodeUnaryNat (n + r) ++
    encodeUnaryNat (r * r + n * (r - 1)) ++
    anchorEntries ++ varEntries ++
    encodeUnaryNat m ++
    affs

/-! ### Semantic agreement with `encodeConstrainedGram` -/

private lemma skipUnaryTokens_four_encodeETRAMIConstraint {n : ℕ}
    (pre : List Bool) (c : ETRAMIConstraint n) (rest : List Bool) :
    skipUnaryTokens (pre ++ (encodeETRAMIConstraint c ++ rest)) pre.length 4 =
      pre.length + (encodeETRAMIConstraint c).length := by
  cases c with
  | one i =>
    rw [encodeETRAMIConstraint_def]
    simp only [List.append_assoc, List.length_append, length_encodeUnaryNat]
    rw [skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show pre.length + 0 + 1 = (pre ++ encodeUnaryNat 0).length by
        simp [length_encodeUnaryNat],
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show (pre ++ encodeUnaryNat 0).length + i.val + 1 =
        (pre ++ encodeUnaryNat 0 ++ encodeUnaryNat i.val).length by
        simp [length_encodeUnaryNat]; omega,
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show (pre ++ encodeUnaryNat 0 ++ encodeUnaryNat i.val).length + 0 + 1 =
        (pre ++ encodeUnaryNat 0 ++ encodeUnaryNat i.val ++ encodeUnaryNat 0).length by
        simp [length_encodeUnaryNat]; omega,
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    simp [skipUnaryTokens_zero]
    omega
  | add i j k =>
    rw [encodeETRAMIConstraint_def]
    simp only [List.append_assoc, List.length_append, length_encodeUnaryNat]
    rw [skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show pre.length + 1 + 1 = (pre ++ encodeUnaryNat 1).length by
        simp [length_encodeUnaryNat],
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show (pre ++ encodeUnaryNat 1).length + i.val + 1 =
        (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val).length by
        simp [length_encodeUnaryNat]; omega,
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val).length + j.val + 1 =
        (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val).length by
        simp [length_encodeUnaryNat]; omega,
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    simp [skipUnaryTokens_zero]
    omega
  | mul i j k =>
    rw [encodeETRAMIConstraint_def]
    simp only [List.append_assoc, List.length_append, length_encodeUnaryNat]
    rw [skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show pre.length + 2 + 1 = (pre ++ encodeUnaryNat 2).length by
        simp [length_encodeUnaryNat],
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show (pre ++ encodeUnaryNat 2).length + i.val + 1 =
        (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val).length by
        simp [length_encodeUnaryNat]; omega,
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    rw [skipUnaryTokens_succ,
      show (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val).length + j.val + 1 =
        (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val).length by
        simp [length_encodeUnaryNat]; omega,
      ← List.append_assoc, readUnaryToken_encodeUnaryNat_append]
    simp [skipUnaryTokens_zero]
    omega

private lemma skipUnaryTokens_prefix_constraints {n : ℕ}
    (pre : List Bool) (cs : List (ETRAMIConstraint n)) (rest : List Bool) :
    skipUnaryTokens (pre ++ (cs.flatMap encodeETRAMIConstraint ++ rest))
      pre.length (4 * cs.length) =
      pre.length + (cs.flatMap encodeETRAMIConstraint).length := by
  induction cs generalizing pre with
  | nil => simp
  | cons c cs ih =>
    have h4 : 4 * (c :: cs).length = 4 * cs.length + 4 := by simp; omega
    rw [h4]
    rw [skipUnaryTokens_def, Function.iterate_add_apply]
    change skipUnaryTokens _ (skipUnaryTokens _ pre.length 4) (4 * cs.length) = _
    simp only [List.flatMap_cons, List.append_assoc, List.length_append]
    rw [skipUnaryTokens_four_encodeETRAMIConstraint]
    have hlen : pre.length + (encodeETRAMIConstraint c).length =
        (pre ++ encodeETRAMIConstraint c).length := by simp
    rw [hlen, ← List.append_assoc, ih (pre ++ encodeETRAMIConstraint c)]
    simp; omega

private lemma countP_range_lt_eq_local (n k : ℕ) (hkn : k ≤ n) :
    (List.range n).countP (fun d ↦ decide (d < k)) = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
        show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.countP_eq_length.mpr (fun d hd ↦ by simp only [List.mem_range] at hd; simp [hd]),
        List.length_range]

private lemma countETRAMIConstraintsBits_encodeETRAMI (I : ETRAMIInstance) :
    countETRAMIConstraintsBits (encodeETRAMI I) = I.constraints.length := by
  dsimp only [countETRAMIConstraintsBits]
  rw [encodeETRAMI_def]
  have hn : readUnaryToken
      (encodeUnaryNat I.numVars ++ I.constraints.flatMap encodeETRAMIConstraint) 0 =
      I.numVars := by
    simpa using readUnaryToken_encodeUnaryNat_append [] I.numVars
      (I.constraints.flatMap encodeETRAMIConstraint)
  rw [hn]
  let L := encodeUnaryNat I.numVars ++ I.constraints.flatMap encodeETRAMIConstraint
  have hm_le : I.constraints.length ≤ L.length := by
    dsimp only [L]
    induction I.constraints with
    | nil => simp
    | cons c cs ih =>
      have hc4 : 4 ≤ (encodeETRAMIConstraint c).length := by
        cases c <;> simp [encodeETRAMIConstraint_def] <;> omega
      simp only [List.length_append, length_encodeUnaryNat, List.length_cons,
        List.flatMap_cons] at ih ⊢
      omega
  have hpred : (fun idx ↦ decide (skipUnaryTokens L (I.numVars + 1) (4 * idx) < L.length)) =
      (fun idx ↦ decide (idx < I.constraints.length)) := by
    funext idx
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    by_cases hidx : idx < I.constraints.length
    · simp only [hidx, iff_true]
      have htake_len : (I.constraints.take idx).length = idx := List.length_take_of_le (by omega)
      have hskip := skipUnaryTokens_prefix_constraints
        (encodeUnaryNat I.numVars) (I.constraints.take idx)
        ((I.constraints.drop idx).flatMap encodeETRAMIConstraint)
      have hL_eq : L = encodeUnaryNat I.numVars ++
          ((I.constraints.take idx).flatMap encodeETRAMIConstraint ++
           (I.constraints.drop idx).flatMap encodeETRAMIConstraint) := by
        simp [L, ← List.flatMap_append]
      rw [htake_len, length_encodeUnaryNat, ← hL_eq] at hskip
      rw [hskip]
      have hdrop_ne : I.constraints.drop idx ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hdrop_pos : 0 < ((I.constraints.drop idx).flatMap encodeETRAMIConstraint).length := by
        rcases List.exists_cons_of_ne_nil hdrop_ne with ⟨c', rest', hdrop⟩
        rw [hdrop]
        cases c' <;> simp [encodeETRAMIConstraint_def]
      have hflat : (I.constraints.flatMap encodeETRAMIConstraint).length =
          ((I.constraints.take idx).flatMap encodeETRAMIConstraint).length +
          ((I.constraints.drop idx).flatMap encodeETRAMIConstraint).length := by
        rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
      simp only [L, List.length_append, length_encodeUnaryNat]
      omega
    · simp only [hidx, iff_false, not_lt]
      have hprefix := skipUnaryTokens_prefix_constraints (encodeUnaryNat I.numVars)
        I.constraints []
      simp only [length_encodeUnaryNat, List.append_nil] at hprefix
      have hmono : ∀ a b : ℕ, a ≤ b →
          skipUnaryTokens L (I.numVars + 1) a ≤ skipUnaryTokens L (I.numVars + 1) b := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc, skipUnaryTokens_succ_right]
          dsimp only
          have := ihd (by omega)
          omega
      have h4_le : 4 * I.constraints.length ≤ 4 * idx := by omega
      have hge := hmono _ _ h4_le
      rw [hprefix] at hge
      simpa [L, List.length_append, length_encodeUnaryNat] using hge
  rw [hpred]
  exact countP_range_lt_eq_local L.length I.constraints.length hm_le

private lemma compileETRAMIConstraintBits_eq {n : ℕ} (varOff : ℕ) (hvar : 0 < varOff)
    (pre : List Bool) (c : ETRAMIConstraint n) (rest : List Bool) :
    compileETRAMIConstraintBits varOff (pre ++ (encodeETRAMIConstraint c ++ rest)) pre.length =
      encodeAffineGramConstraint
        (let e1 : Fin (n + varOff) := ⟨0, by omega⟩
         match c with
         | .one i => ⟨[⟨1, e1, ⟨i.val + varOff, by omega⟩⟩], 1⟩
         | .add i j k =>
             ⟨[⟨1, e1, ⟨j.val + varOff, by omega⟩⟩,
               ⟨1, e1, ⟨k.val + varOff, by omega⟩⟩,
               ⟨-1, e1, ⟨i.val + varOff, by omega⟩⟩], 0⟩
         | .mul i j k =>
             ⟨[⟨1, ⟨j.val + varOff, by omega⟩, ⟨k.val + varOff, by omega⟩⟩,
               ⟨-1, e1, ⟨i.val + varOff, by omega⟩⟩], 1⟩) := by
  cases c with
  | one i =>
    have htag : readUnaryToken
        (pre ++ (encodeETRAMIConstraint (.one i) ++ rest)) pre.length = 0 := by
      simpa [encodeETRAMIConstraint_def, List.append_assoc] using
        readUnaryToken_encodeUnaryNat_append pre 0
          (encodeUnaryNat i.val ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ rest)
    have hi : readNthUnaryToken (pre ++ (encodeETRAMIConstraint (.one i) ++ rest)) pre.length 1 =
        i.val := by
      rw [readNthUnaryToken_def, encodeETRAMIConstraint_def]
      simp only [List.append_assoc]
      rw [skipUnaryTokens_one_encodeUnaryNat]
      have hlen : pre.length + 0 + 1 = (pre ++ encodeUnaryNat 0).length := by simp
      rw [hlen, ← List.append_assoc]
      simpa [List.append_assoc] using readUnaryToken_encodeUnaryNat_append (pre ++ encodeUnaryNat 0)
        i.val (encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ rest)
    simp [compileETRAMIConstraintBits, htag, hi, encodeAffineGramConstraint_def,
      encodeAffineGramTerm_def, List.append_assoc]
  | add i j k =>
    have htag : readUnaryToken
        (pre ++ (encodeETRAMIConstraint (.add i j k) ++ rest)) pre.length = 1 := by
      simpa [encodeETRAMIConstraint_def, List.append_assoc] using
        readUnaryToken_encodeUnaryNat_append pre 1
          (encodeUnaryNat i.val ++ encodeUnaryNat j.val ++ encodeUnaryNat k.val ++ rest)
    have hi : readNthUnaryToken
        (pre ++ (encodeETRAMIConstraint (.add i j k) ++ rest)) pre.length 1 = i.val := by
      rw [readNthUnaryToken_def, encodeETRAMIConstraint_def]
      simp only [List.append_assoc]
      rw [skipUnaryTokens_one_encodeUnaryNat]
      have hlen : pre.length + 1 + 1 = (pre ++ encodeUnaryNat 1).length := by simp
      rw [hlen, ← List.append_assoc]
      simpa [List.append_assoc] using readUnaryToken_encodeUnaryNat_append (pre ++ encodeUnaryNat 1)
        i.val (encodeUnaryNat j.val ++ encodeUnaryNat k.val ++ rest)
    have hj : readNthUnaryToken
        (pre ++ (encodeETRAMIConstraint (.add i j k) ++ rest)) pre.length 2 = j.val := by
      rw [readNthUnaryToken_def, encodeETRAMIConstraint_def]
      simp only [List.append_assoc]
      rw [show (2 : ℕ) = 1 + 1 from rfl, skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append]
      have hlen1 : pre.length + 1 + 1 = (pre ++ encodeUnaryNat 1).length := by simp
      rw [hlen1, ← List.append_assoc, skipUnaryTokens_one_encodeUnaryNat]
      have hlen2 : (pre ++ encodeUnaryNat 1).length + i.val + 1 =
          (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val).length := by simp; omega
      rw [hlen2, ← List.append_assoc]
      simpa [List.append_assoc] using readUnaryToken_encodeUnaryNat_append
        (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val) j.val (encodeUnaryNat k.val ++ rest)
    have hk : readNthUnaryToken
        (pre ++ (encodeETRAMIConstraint (.add i j k) ++ rest)) pre.length 3 = k.val := by
      rw [readNthUnaryToken_def, encodeETRAMIConstraint_def]
      simp only [List.append_assoc]
      rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, skipUnaryTokens_succ,
        readUnaryToken_encodeUnaryNat_append]
      have hlen1 : pre.length + 1 + 1 = (pre ++ encodeUnaryNat 1).length := by simp
      rw [hlen1, ← List.append_assoc, skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append]
      have hlen2 : (pre ++ encodeUnaryNat 1).length + i.val + 1 =
          (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val).length := by simp; omega
      rw [hlen2, ← List.append_assoc, skipUnaryTokens_one_encodeUnaryNat]
      have hlen3 : (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val).length + j.val + 1 =
          (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val).length := by
        simp; omega
      rw [hlen3, ← List.append_assoc]
      simpa [List.append_assoc] using readUnaryToken_encodeUnaryNat_append
        (pre ++ encodeUnaryNat 1 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val) k.val rest
    simp [compileETRAMIConstraintBits, htag, hi, hj, hk, encodeAffineGramConstraint_def,
      encodeAffineGramTerm_def, List.append_assoc]
  | mul i j k =>
    have htag : readUnaryToken
        (pre ++ (encodeETRAMIConstraint (.mul i j k) ++ rest)) pre.length = 2 := by
      simpa [encodeETRAMIConstraint_def, List.append_assoc] using
        readUnaryToken_encodeUnaryNat_append pre 2
          (encodeUnaryNat i.val ++ encodeUnaryNat j.val ++ encodeUnaryNat k.val ++ rest)
    have hi : readNthUnaryToken
        (pre ++ (encodeETRAMIConstraint (.mul i j k) ++ rest)) pre.length 1 = i.val := by
      rw [readNthUnaryToken_def, encodeETRAMIConstraint_def]
      simp only [List.append_assoc]
      rw [skipUnaryTokens_one_encodeUnaryNat]
      have hlen : pre.length + 2 + 1 = (pre ++ encodeUnaryNat 2).length := by simp
      rw [hlen, ← List.append_assoc]
      simpa [List.append_assoc] using readUnaryToken_encodeUnaryNat_append (pre ++ encodeUnaryNat 2)
        i.val (encodeUnaryNat j.val ++ encodeUnaryNat k.val ++ rest)
    have hj : readNthUnaryToken
        (pre ++ (encodeETRAMIConstraint (.mul i j k) ++ rest)) pre.length 2 = j.val := by
      rw [readNthUnaryToken_def, encodeETRAMIConstraint_def]
      simp only [List.append_assoc]
      rw [show (2 : ℕ) = 1 + 1 from rfl, skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append]
      have hlen1 : pre.length + 2 + 1 = (pre ++ encodeUnaryNat 2).length := by simp
      rw [hlen1, ← List.append_assoc, skipUnaryTokens_one_encodeUnaryNat]
      have hlen2 : (pre ++ encodeUnaryNat 2).length + i.val + 1 =
          (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val).length := by simp; omega
      rw [hlen2, ← List.append_assoc]
      simpa [List.append_assoc] using readUnaryToken_encodeUnaryNat_append
        (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val) j.val (encodeUnaryNat k.val ++ rest)
    have hk : readNthUnaryToken
        (pre ++ (encodeETRAMIConstraint (.mul i j k) ++ rest)) pre.length 3 = k.val := by
      rw [readNthUnaryToken_def, encodeETRAMIConstraint_def]
      simp only [List.append_assoc]
      rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, skipUnaryTokens_succ,
        readUnaryToken_encodeUnaryNat_append]
      have hlen1 : pre.length + 2 + 1 = (pre ++ encodeUnaryNat 2).length := by simp
      rw [hlen1, ← List.append_assoc, skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append]
      have hlen2 : (pre ++ encodeUnaryNat 2).length + i.val + 1 =
          (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val).length := by simp; omega
      rw [hlen2, ← List.append_assoc, skipUnaryTokens_one_encodeUnaryNat]
      have hlen3 : (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val).length + j.val + 1 =
          (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val).length := by
        simp; omega
      rw [hlen3, ← List.append_assoc]
      simpa [List.append_assoc] using readUnaryToken_encodeUnaryNat_append
        (pre ++ encodeUnaryNat 2 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val) k.val rest
    simp [compileETRAMIConstraintBits, htag, hi, hj, hk, encodeAffineGramConstraint_def,
      encodeAffineGramTerm_def, List.append_assoc]

/-- `compileETRAMIConstraintBits varOff` is computable in polynomial time for any fixed
`varOff`. -/
theorem compileETRAMIConstraintBits_computableInPolyTime (varOff : ℕ) :
    ComputableInPolyTime PairBitsNat BitsEnc
      (fun p ↦ compileETRAMIConstraintBits varOff p.1 p.2) := by
  have hTag : ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ readUnaryToken p.1 p.2) :=
    readUnaryToken_computableInPolyTime
  have hI : ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ readNthUnaryToken p.1 p.2 1) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 1)).comp
      readNthUnaryToken_computableInPolyTime
  have hJ : ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ readNthUnaryToken p.1 p.2 2) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 2)).comp
      readNthUnaryToken_computableInPolyTime
  have hK : ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ readNthUnaryToken p.1 p.2 3) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 3)).comp
      readNthUnaryToken_computableInPolyTime
  have hAddOff {f : List Bool × ℕ → ℕ}
      (h : ComputableInPolyTime PairBitsNat unaryUnit f) :
      ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ f p + varOff) :=
    (h.prodMk (pconst varOff)).comp computableInPolyTime_add_unary
  let r1 := encodeRatTokens 1
  let rm1 := encodeRatTokens (-1)
  let r0 := encodeRatTokens 0
  have hIOff : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ readNthUnaryToken p.1 p.2 1 + varOff) := hAddOff hI
  have hJOff : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ readNthUnaryToken p.1 p.2 2 + varOff) := hAddOff hJ
  have hKOff : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ readNthUnaryToken p.1 p.2 3 + varOff) := hAddOff hK
  have hBranch0 : ComputableInPolyTime PairBitsNat BitsEnc
      (fun p ↦ encodeUnaryNat 1 ++
        (encodeUnaryNat 0 ++ encodeUnaryNat (readNthUnaryToken p.1 p.2 1 + varOff) ++ r1) ++ r1) :=
    appendBits_computableInPolyTime
      (appendBits_computableInPolyTime (pconst (encodeUnaryNat 1 ++ encodeUnaryNat 0))
        (hIOff.comp encodeUnaryNat_computableInPolyTime))
      (pconst (r1 ++ r1)) |>.of_eq fun _ ↦ by simp [List.append_assoc]
  have hBranch1 : ComputableInPolyTime PairBitsNat BitsEnc
      (fun p ↦ encodeUnaryNat 3 ++
        (encodeUnaryNat 0 ++ encodeUnaryNat (readNthUnaryToken p.1 p.2 2 + varOff) ++ r1) ++
        (encodeUnaryNat 0 ++ encodeUnaryNat (readNthUnaryToken p.1 p.2 3 + varOff) ++ r1) ++
        (encodeUnaryNat 0 ++ encodeUnaryNat (readNthUnaryToken p.1 p.2 1 + varOff) ++ rm1) ++
        r0) :=
    appendBits_computableInPolyTime
      (appendBits_computableInPolyTime
        (appendBits_computableInPolyTime (pconst (encodeUnaryNat 3 ++ encodeUnaryNat 0))
          (hJOff.comp encodeUnaryNat_computableInPolyTime))
        (appendBits_computableInPolyTime (pconst (r1 ++ encodeUnaryNat 0))
          (hKOff.comp encodeUnaryNat_computableInPolyTime)))
      (appendBits_computableInPolyTime (pconst (r1 ++ encodeUnaryNat 0))
        (appendBits_computableInPolyTime (hIOff.comp encodeUnaryNat_computableInPolyTime)
          (pconst (rm1 ++ r0)))) |>.of_eq fun _ ↦ by simp [List.append_assoc]
  have hBranch2 : ComputableInPolyTime PairBitsNat BitsEnc
      (fun p ↦ encodeUnaryNat 2 ++
        (encodeUnaryNat (readNthUnaryToken p.1 p.2 2 + varOff) ++
          encodeUnaryNat (readNthUnaryToken p.1 p.2 3 + varOff) ++ r1) ++
        (encodeUnaryNat 0 ++ encodeUnaryNat (readNthUnaryToken p.1 p.2 1 + varOff) ++ rm1) ++
        r1) :=
    appendBits_computableInPolyTime
      (appendBits_computableInPolyTime
        (appendBits_computableInPolyTime (pconst (encodeUnaryNat 2))
          (hJOff.comp encodeUnaryNat_computableInPolyTime))
        (hKOff.comp encodeUnaryNat_computableInPolyTime))
      (appendBits_computableInPolyTime (pconst (r1 ++ encodeUnaryNat 0))
        (appendBits_computableInPolyTime (hIOff.comp encodeUnaryNat_computableInPolyTime)
          (pconst (rm1 ++ r1)))) |>.of_eq fun _ ↦ by simp [List.append_assoc]
  have hC0 : ComputableInPolyTime PairBitsNat encodeBool
      (fun p ↦ decide (readUnaryToken p.1 p.2 = 0)) :=
    (hTag.prodMk (pconst 0)).comp computableInPolyTime_eq_unary
  have hC1 : ComputableInPolyTime PairBitsNat encodeBool
      (fun p ↦ decide (readUnaryToken p.1 p.2 = 1)) :=
    (hTag.prodMk (pconst 1)).comp computableInPolyTime_eq_unary
  exact ComputableInPolyTime.ite hC0 hBranch0 (ComputableInPolyTime.ite hC1 hBranch1 hBranch2)

/-- `countETRAMIConstraintsBits` is computable in polynomial time. -/
theorem countETRAMIConstraintsBits_computableInPolyTime :
    ComputableInPolyTime BitsEnc unaryUnit countETRAMIConstraintsBits := by
  let enc := encodeProdList BitsEnc unaryUnit
  have hN : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readUnaryToken L 0) :=
    ((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
  have hSkip : ComputableInPolyTime enc unaryUnit
      (fun q : List Bool × ℕ ↦ skipUnaryTokens q.1 (readUnaryToken q.1 0 + 1) (4 * q.2)) :=
    (((pfst.prodMk ((pfst.comp hN).comp computableInPolyTime_succ_unary)).prodMk
      (((pconst 4).prodMk psnd).comp computableInPolyTime_mul_unary))).comp
      skipUnaryTokens_computableInPolyTime
  have hPred : ComputableInPolyTime enc encodeBool
      (fun q : List Bool × ℕ ↦
        decide (skipUnaryTokens q.1 (readUnaryToken q.1 0 + 1) (4 * q.2) < q.1.length)) :=
    (hSkip.prodMk (pfst.comp (computableInPolyTime_length BitsEnc))).comp
      computableInPolyTime_lt_unary
  refine ((computableInPolyTime_length BitsEnc).count_lt hPred).of_eq fun L ↦ ?_
  dsimp only [countETRAMIConstraintsBits]
  rw [bitsEnc_def, List.countP_eq_length_filter]

private lemma reduceETRAMIToGram2_def (I : ETRAMIInstance) :
    reduceETRAMIToGram2 I =
      { numRows := I.numVars + 2
        specifiedEntries :=
          [ ⟨anchorE I.numVars, anchorE I.numVars, 1⟩,
            ⟨anchorF I.numVars, anchorF I.numVars, 1⟩,
            ⟨anchorE I.numVars, anchorF I.numVars, 0⟩ ] ++
          (List.finRange I.numVars).map fun i ↦ ⟨anchorF I.numVars, varRow i, 1⟩
        affineConstraints :=
          I.constraints.map fun c ↦
            match c with
            | .one i => ⟨[⟨1, anchorE I.numVars, varRow i⟩], 1⟩
            | .add i j k =>
                ⟨[⟨1, anchorE I.numVars, varRow j⟩,
                  ⟨1, anchorE I.numVars, varRow k⟩,
                  ⟨-1, anchorE I.numVars, varRow i⟩], 0⟩
            | .mul i j k =>
                ⟨[⟨1, varRow j, varRow k⟩,
                  ⟨-1, anchorE I.numVars, varRow i⟩], 1⟩ } := rfl

/-- Polynomial-time computability of `reduceETRAMIToGram2`. -/
theorem computableInPolyTime_reduceETRAMIToGram2 :
    ComputableInPolyTime encodeETRAMI encodeConstrainedGram reduceETRAMIToGram2 := by
  have hBits : ComputableInPolyTime BitsEnc BitsEnc reduceETRAMIToGram2Bits := by
    let enc := encodeProdList BitsEnc unaryUnit
    have hN : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readUnaryToken L 0) :=
      ((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
    have hM : ComputableInPolyTime BitsEnc unaryUnit countETRAMIConstraintsBits :=
      countETRAMIConstraintsBits_computableInPolyTime
    let r1 := encodeRatTokens 1
    have hVarStep : ComputableInPolyTime enc BitsEnc
        (fun q : List Bool × ℕ ↦ encodeUnaryNat 1 ++ encodeUnaryNat (q.2 + 2) ++ r1) :=
      appendBits_computableInPolyTime
        (appendBits_computableInPolyTime (pconst (encodeUnaryNat 1))
          (((psnd.prodMk (pconst 2)).comp computableInPolyTime_add_unary).comp
            encodeUnaryNat_computableInPolyTime))
        (pconst r1)
    have hVarEntries : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ (List.range (readUnaryToken L 0)).flatMap fun i ↦
          encodeUnaryNat 1 ++ encodeUnaryNat (i + 2) ++ r1) :=
      hN.build_flatMap_bool hVarStep
    have hAffPos : ComputableInPolyTime enc unaryUnit
        (fun q : List Bool × ℕ ↦ skipUnaryTokens q.1 (readUnaryToken q.1 0 + 1) (4 * q.2)) :=
      (((pfst.prodMk ((pfst.comp hN).comp computableInPolyTime_succ_unary)).prodMk
        (((pconst 4).prodMk psnd).comp computableInPolyTime_mul_unary))).comp
        skipUnaryTokens_computableInPolyTime
    have hAffStep : ComputableInPolyTime enc BitsEnc
        (fun q : List Bool × ℕ ↦
          compileETRAMIConstraintBits 2 q.1
            (skipUnaryTokens q.1 (readUnaryToken q.1 0 + 1) (4 * q.2))) :=
      (pfst.prodMk hAffPos).comp (compileETRAMIConstraintBits_computableInPolyTime 2)
    have hAffs : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ (List.range (countETRAMIConstraintsBits L)).flatMap fun idx ↦
          compileETRAMIConstraintBits 2 L
            (skipUnaryTokens L (readUnaryToken L 0 + 1) (4 * idx))) :=
      hM.build_flatMap_bool hAffStep
    let r0 := encodeRatTokens 0
    let anchors :=
      (encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ r1) ++
      (encodeUnaryNat 1 ++ encodeUnaryNat 1 ++ r1) ++
      (encodeUnaryNat 0 ++ encodeUnaryNat 1 ++ r0)
    have hHead1 : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ encodeUnaryNat (readUnaryToken L 0 + 2)) :=
      ((hN.prodMk (pconst 2)).comp computableInPolyTime_add_unary).comp
        encodeUnaryNat_computableInPolyTime
    have hHead2 : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ encodeUnaryNat (readUnaryToken L 0 + 3)) :=
      ((hN.prodMk (pconst 3)).comp computableInPolyTime_add_unary).comp
        encodeUnaryNat_computableInPolyTime
    exact appendBits_computableInPolyTime
      (appendBits_computableInPolyTime
        (appendBits_computableInPolyTime
          (appendBits_computableInPolyTime
            (appendBits_computableInPolyTime hHead1 hHead2)
            (pconst anchors))
          hVarEntries)
        (hM.comp encodeUnaryNat_computableInPolyTime))
      hAffs
  refine hBits.reencode fun I ↦ ?_
  have hflat_eq : ∀ {α : Type} (l : List α) (f : ℕ → List Bool) (g : α → List Bool),
      (∀ idx (hidx : idx < l.length), f idx = g l[idx]) →
      (List.range l.length).flatMap f = l.flatMap g := by
    intro α l
    induction l with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
      intro f g hfg
      simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      congr 1
      · exact hfg 0 (by simp)
      · exact ih (fun i ↦ f (i + 1)) g (fun i hi ↦ hfg (i + 1) (Nat.succ_lt_succ hi))
  rw [encodeConstrainedGram_def, reduceETRAMIToGram2_def]
  dsimp only [reduceETRAMIToGram2Bits]
  have hn : readUnaryToken (encodeETRAMI I) 0 = I.numVars := by
    simpa [encodeETRAMI_def] using readUnaryToken_encodeUnaryNat_append [] I.numVars
      (I.constraints.flatMap encodeETRAMIConstraint)
  have hm : countETRAMIConstraintsBits (encodeETRAMI I) = I.constraints.length :=
    countETRAMIConstraintsBits_encodeETRAMI I
  rw [hn, hm]
  have hvar_eq : ((List.finRange I.numVars).map fun i ↦
      (⟨anchorF I.numVars, varRow i, 1⟩ : SpecifiedGramEntry (I.numVars + 2))).flatMap
        encodeSpecifiedGramEntry =
      (List.range I.numVars).flatMap
        (fun i ↦ encodeUnaryNat 1 ++ encodeUnaryNat (i + 2) ++ encodeRatTokens 1) := by
    rw [List.flatMap_map]
    have h1 := hflat_eq (List.finRange I.numVars)
      (fun i ↦ encodeUnaryNat 1 ++ encodeUnaryNat (i + 2) ++ encodeRatTokens 1)
      (fun i ↦ encodeSpecifiedGramEntry ⟨anchorF I.numVars, varRow i, 1⟩)
      fun idx hidx ↦ by
        simp only [List.length_finRange] at hidx
        rw [List.getElem_finRange]
        simp [encodeSpecifiedGramEntry_def, anchorF_val, varRow_val, List.append_assoc]
    simpa [List.length_finRange] using h1.symm
  have haff_eq : (I.constraints.map fun c ↦
      match c with
      | .one i => ⟨[⟨1, anchorE I.numVars, varRow i⟩], 1⟩
      | .add i j k =>
          ⟨[⟨1, anchorE I.numVars, varRow j⟩,
            ⟨1, anchorE I.numVars, varRow k⟩,
            ⟨-1, anchorE I.numVars, varRow i⟩], 0⟩
      | .mul i j k =>
          ⟨[⟨1, varRow j, varRow k⟩,
            ⟨-1, anchorE I.numVars, varRow i⟩], 1⟩).flatMap encodeAffineGramConstraint =
      (List.range I.constraints.length).flatMap fun idx ↦
        compileETRAMIConstraintBits 2 (encodeETRAMI I)
          (skipUnaryTokens (encodeETRAMI I) (I.numVars + 1) (4 * idx)) := by
    have hidx_eq : ∀ idx (hidx : idx < I.constraints.length),
        compileETRAMIConstraintBits 2 (encodeETRAMI I)
          (skipUnaryTokens (encodeETRAMI I) (I.numVars + 1) (4 * idx)) =
        encodeAffineGramConstraint
          (match I.constraints[idx] with
          | .one i => ⟨[⟨1, anchorE I.numVars, varRow i⟩], 1⟩
          | .add i j k =>
              ⟨[⟨1, anchorE I.numVars, varRow j⟩,
                ⟨1, anchorE I.numVars, varRow k⟩,
                ⟨-1, anchorE I.numVars, varRow i⟩], 0⟩
          | .mul i j k =>
              ⟨[⟨1, varRow j, varRow k⟩,
                ⟨-1, anchorE I.numVars, varRow i⟩], 1⟩) := by
      intro idx hidx
      have htake_len : (I.constraints.take idx).length = idx := List.length_take_of_le (by omega)
      have hskip := skipUnaryTokens_prefix_constraints
        (encodeUnaryNat I.numVars) (I.constraints.take idx)
        ((I.constraints.drop idx).flatMap encodeETRAMIConstraint)
      have hL_eq : encodeETRAMI I = encodeUnaryNat I.numVars ++
          ((I.constraints.take idx).flatMap encodeETRAMIConstraint ++
           (I.constraints.drop idx).flatMap encodeETRAMIConstraint) := by
        simp [encodeETRAMI_def, ← List.flatMap_append]
      rw [htake_len, length_encodeUnaryNat, ← hL_eq] at hskip
      rw [hskip]
      have hdrop_eq : I.constraints.drop idx =
          I.constraints[idx] :: I.constraints.drop (idx + 1) :=
        List.drop_eq_getElem_cons hidx
      have hL_eq2 : encodeETRAMI I =
          (encodeUnaryNat I.numVars ++ (I.constraints.take idx).flatMap encodeETRAMIConstraint) ++
          (encodeETRAMIConstraint I.constraints[idx] ++
            (I.constraints.drop (idx + 1)).flatMap encodeETRAMIConstraint) := by
        rw [hL_eq, hdrop_eq, List.flatMap_cons]
        simp [List.append_assoc]
      have hpre_len :
          I.numVars + 1 + ((I.constraints.take idx).flatMap encodeETRAMIConstraint).length =
          (encodeUnaryNat I.numVars ++
            (I.constraints.take idx).flatMap encodeETRAMIConstraint).length := by
        simp [length_encodeUnaryNat]
      rw [hL_eq2, hpre_len, compileETRAMIConstraintBits_eq 2 (by omega)]
      cases I.constraints[idx] <;> rfl
    rw [List.flatMap_map]
    exact (hflat_eq I.constraints _ _ hidx_eq).symm
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, hvar_eq, haff_eq]
  simp only [encodeSpecifiedGramEntry_def, anchorE_val, anchorF_val,
    List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange,
    List.append_assoc]
  have hlen3 : 0 + 1 + 1 + 1 + I.numVars = I.numVars + 3 := by omega
  rw [hlen3]

/-- Polynomial-time computability of `reduceETRAMIToGramFixedR r hr` for every fixed `r ≥ 2`. -/
theorem computableInPolyTime_reduceETRAMIToGramFixedR (r : ℕ) (hr : 2 ≤ r) :
    ComputableInPolyTime encodeETRAMI encodeConstrainedGram (reduceETRAMIToGramFixedR r hr) := by
  have hBits : ComputableInPolyTime BitsEnc BitsEnc (reduceETRAMIToGramFixedRBits r) := by
    let enc := encodeProdList BitsEnc unaryUnit
    have hN : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readUnaryToken L 0) :=
      ((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
    have hM : ComputableInPolyTime BitsEnc unaryUnit countETRAMIConstraintsBits :=
      countETRAMIConstraintsBits_computableInPolyTime
    let r1 := encodeRatTokens 1
    let r0 := encodeRatTokens 0
    let anchorEntries :=
      (List.range r).flatMap fun a ↦
        (List.range r).flatMap fun b ↦
          encodeUnaryNat a ++ encodeUnaryNat b ++ (if decide (a = b) then r1 else r0)
    have hDropStep : ComputableInPolyTime enc BitsEnc
        (fun q : List Bool × ℕ ↦
          encodeUnaryNat 1 ++ encodeUnaryNat (q.2 + r) ++ r1 ++
            ((List.range (r - 2)).flatMap fun d ↦
              encodeUnaryNat (d + 2) ++ encodeUnaryNat (q.2 + r) ++ r0)) := by
      have hHead : ComputableInPolyTime enc BitsEnc
          (fun q : List Bool × ℕ ↦ encodeUnaryNat 1 ++ encodeUnaryNat (q.2 + r) ++ r1) :=
        appendBits_computableInPolyTime
          (appendBits_computableInPolyTime (pconst (encodeUnaryNat 1))
            (((psnd.prodMk (pconst r)).comp computableInPolyTime_add_unary).comp
              encodeUnaryNat_computableInPolyTime))
          (pconst r1)
      let encInner := encodeProdList enc unaryUnit
      have hInnerStep : ComputableInPolyTime encInner BitsEnc
          (fun w : (List Bool × ℕ) × ℕ ↦
            encodeUnaryNat (w.2 + 2) ++ encodeUnaryNat (w.1.2 + r) ++ r0) :=
        appendBits_computableInPolyTime
          (appendBits_computableInPolyTime
            (((psnd.prodMk (pconst 2)).comp computableInPolyTime_add_unary).comp
              encodeUnaryNat_computableInPolyTime)
            ((((pfst.comp psnd).prodMk (pconst r)).comp computableInPolyTime_add_unary).comp
              encodeUnaryNat_computableInPolyTime))
          (pconst r0)
      have hTail : ComputableInPolyTime enc BitsEnc
          (fun q : List Bool × ℕ ↦
            (List.range (r - 2)).flatMap fun d ↦
              encodeUnaryNat (d + 2) ++ encodeUnaryNat (q.2 + r) ++ r0) :=
        (pconst (r - 2)).build_flatMap_bool hInnerStep
      exact appendBits_computableInPolyTime hHead hTail
    have hVarEntries : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ (List.range (readUnaryToken L 0)).flatMap fun i ↦
          (encodeUnaryNat 1 ++ encodeUnaryNat (i + r) ++ r1) ++
          ((List.range (r - 2)).flatMap fun d ↦
            encodeUnaryNat (d + 2) ++ encodeUnaryNat (i + r) ++ r0)) :=
      hN.build_flatMap_bool hDropStep
    have hAffPos : ComputableInPolyTime enc unaryUnit
        (fun q : List Bool × ℕ ↦ skipUnaryTokens q.1 (readUnaryToken q.1 0 + 1) (4 * q.2)) :=
      (((pfst.prodMk ((pfst.comp hN).comp computableInPolyTime_succ_unary)).prodMk
        (((pconst 4).prodMk psnd).comp computableInPolyTime_mul_unary))).comp
        skipUnaryTokens_computableInPolyTime
    have hAffStep : ComputableInPolyTime enc BitsEnc
        (fun q : List Bool × ℕ ↦
          compileETRAMIConstraintBits r q.1
            (skipUnaryTokens q.1 (readUnaryToken q.1 0 + 1) (4 * q.2))) :=
      (pfst.prodMk hAffPos).comp (compileETRAMIConstraintBits_computableInPolyTime r)
    have hAffs : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ (List.range (countETRAMIConstraintsBits L)).flatMap fun idx ↦
          compileETRAMIConstraintBits r L
            (skipUnaryTokens L (readUnaryToken L 0 + 1) (4 * idx))) :=
      hM.build_flatMap_bool hAffStep
    have hHead1 : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ encodeUnaryNat (readUnaryToken L 0 + r)) :=
      ((hN.prodMk (pconst r)).comp computableInPolyTime_add_unary).comp
        encodeUnaryNat_computableInPolyTime
    have hHead2 : ComputableInPolyTime BitsEnc BitsEnc
        (fun L ↦ encodeUnaryNat (r * r + readUnaryToken L 0 * (r - 1))) :=
      (((pconst (r * r)).prodMk
        ((hN.prodMk (pconst (r - 1))).comp computableInPolyTime_mul_unary)).comp
        computableInPolyTime_add_unary).comp encodeUnaryNat_computableInPolyTime
    exact appendBits_computableInPolyTime
      (appendBits_computableInPolyTime
        (appendBits_computableInPolyTime
          (appendBits_computableInPolyTime
            (appendBits_computableInPolyTime hHead1 hHead2)
            (pconst anchorEntries))
          hVarEntries)
        (hM.comp encodeUnaryNat_computableInPolyTime))
      hAffs
  refine hBits.reencode fun I ↦ ?_
  have hflat_eq : ∀ {α : Type} (l : List α) (f : ℕ → List Bool) (g : α → List Bool),
      (∀ idx (hidx : idx < l.length), f idx = g l[idx]) →
      (List.range l.length).flatMap f = l.flatMap g := by
    intro α l
    induction l with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
      intro f g hfg
      simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      congr 1
      · exact hfg 0 (by simp)
      · exact ih (fun i ↦ f (i + 1)) g (fun i hi ↦ hfg (i + 1) (Nat.succ_lt_succ hi))
  rw [encodeConstrainedGram_def, reduceETRAMIToGramFixedR_def]
  dsimp only [reduceETRAMIToGramFixedRBits]
  have hn : readUnaryToken (encodeETRAMI I) 0 = I.numVars := by
    simpa [encodeETRAMI_def] using readUnaryToken_encodeUnaryNat_append [] I.numVars
      (I.constraints.flatMap encodeETRAMIConstraint)
  have hm : countETRAMIConstraintsBits (encodeETRAMI I) = I.constraints.length :=
    countETRAMIConstraintsBits_encodeETRAMI I
  rw [hn, hm]
  have hspec_len :
      ((((List.finRange r).flatMap fun a ↦
          (List.finRange r).map fun b ↦
            ⟨frameAnchor I.numVars r a, frameAnchor I.numVars r b,
              if a = b then 1 else 0⟩) ++
        ((List.finRange I.numVars).flatMap fun i ↦
          ⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i, 1⟩ ::
          ((List.finRange r).drop 2).map fun t ↦
            ⟨frameAnchor I.numVars r t, frameVarRow r i, 0⟩)) :
        List (SpecifiedGramEntry (I.numVars + r))).length =
      r * r + I.numVars * (r - 1) := by
    simp only [List.length_append, List.length_flatMap, List.map_const', List.sum_replicate,
      List.length_finRange, List.length_cons, List.length_map, List.length_drop, smul_eq_mul]
    have hsub : r - 2 + 1 = r - 1 := by omega
    rw [hsub]
  have hflat_eq_fin : ∀ (k : ℕ) (f : ℕ → List Bool) (g : Fin k → List Bool),
      (∀ idx (hidx : idx < k), f idx = g ⟨idx, hidx⟩) →
      (List.range k).flatMap f = (List.finRange k).flatMap g := by
    intro k f g hfg
    have h1 := hflat_eq (List.finRange k) f g fun idx hidx ↦ by
      simp only [List.length_finRange] at hidx
      rw [List.getElem_finRange]
      exact hfg idx hidx
    simpa [List.length_finRange] using h1
  rw [hspec_len, List.length_map]
  have hanc_eq : ((List.finRange r).flatMap fun a ↦
      (List.finRange r).map fun b ↦
        ⟨frameAnchor I.numVars r a, frameAnchor I.numVars r b,
          if a = b then 1 else 0⟩).flatMap encodeSpecifiedGramEntry =
      (List.range r).flatMap fun a ↦
        (List.range r).flatMap fun b ↦
          encodeUnaryNat a ++ encodeUnaryNat b ++
            (if decide (a = b) then encodeRatTokens 1 else encodeRatTokens 0) := by
    rw [List.flatMap_assoc]
    refine (hflat_eq_fin r _ _ fun a ha ↦ ?_).symm
    rw [List.flatMap_map]
    refine hflat_eq_fin r _ _ fun b hb ↦ ?_
    simp only [encodeSpecifiedGramEntry_def, frameAnchor_def]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, decide_true, List.append_assoc]
    · have hne : (⟨a, ha⟩ : Fin r) ≠ ⟨b, hb⟩ := fun h ↦ hab (Fin.mk.inj h)
      simp only [hab, hne, ↓reduceIte, decide_false, Bool.false_eq_true, List.append_assoc]
  have hvar_eq : ((List.finRange I.numVars).flatMap fun i ↦
      ⟨frameAnchor I.numVars r ⟨1, by omega⟩, frameVarRow r i, 1⟩ ::
      ((List.finRange r).drop 2).map fun t ↦
        ⟨frameAnchor I.numVars r t, frameVarRow r i, 0⟩).flatMap encodeSpecifiedGramEntry =
      (List.range I.numVars).flatMap fun i ↦
        (encodeUnaryNat 1 ++ encodeUnaryNat (i + r) ++ encodeRatTokens 1) ++
        ((List.range (r - 2)).flatMap fun d ↦
          encodeUnaryNat (d + 2) ++ encodeUnaryNat (i + r) ++ encodeRatTokens 0) := by
    rw [List.flatMap_assoc]
    refine (hflat_eq_fin I.numVars _ _ fun i hi ↦ ?_).symm
    simp only [List.flatMap_cons, List.flatMap_map]
    have hinner := hflat_eq ((List.finRange r).drop 2)
      (fun d ↦ encodeUnaryNat (d + 2) ++ encodeUnaryNat (i + r) ++ encodeRatTokens 0)
      (fun t ↦ encodeSpecifiedGramEntry
        ⟨frameAnchor I.numVars r t, frameVarRow r ⟨i, hi⟩, 0⟩)
      fun d hd ↦ ?_
    · simp only [List.length_drop, List.length_finRange] at hinner
      rw [← hinner]
      simp [encodeSpecifiedGramEntry_def, frameAnchor_def, frameVarRow_def, List.append_assoc]
    · simp only [List.length_drop, List.length_finRange] at hd
      rw [List.getElem_drop, List.getElem_finRange]
      simp [encodeSpecifiedGramEntry_def, frameAnchor_def, frameVarRow_def,
        Nat.add_comm 2 d, List.append_assoc]
  have haff_eq : (I.constraints.map fun c ↦
      match c with
      | .one i =>
          ⟨[⟨1, frameAnchor I.numVars r ⟨0, by omega⟩, frameVarRow r i⟩], 1⟩
      | .add i j k =>
          ⟨[⟨1, frameAnchor I.numVars r ⟨0, by omega⟩, frameVarRow r j⟩,
            ⟨1, frameAnchor I.numVars r ⟨0, by omega⟩, frameVarRow r k⟩,
            ⟨-1, frameAnchor I.numVars r ⟨0, by omega⟩, frameVarRow r i⟩], 0⟩
      | .mul i j k =>
          ⟨[⟨1, frameVarRow r j, frameVarRow r k⟩,
            ⟨-1, frameAnchor I.numVars r ⟨0, by omega⟩, frameVarRow r i⟩], 1⟩).flatMap
        encodeAffineGramConstraint =
      (List.range I.constraints.length).flatMap fun idx ↦
        compileETRAMIConstraintBits r (encodeETRAMI I)
          (skipUnaryTokens (encodeETRAMI I) (I.numVars + 1) (4 * idx)) := by
    rw [List.flatMap_map]
    refine (hflat_eq I.constraints _ _ fun idx hidx ↦ ?_).symm
    have htake_len : (I.constraints.take idx).length = idx := List.length_take_of_le (by omega)
    have hskip := skipUnaryTokens_prefix_constraints
      (encodeUnaryNat I.numVars) (I.constraints.take idx)
      ((I.constraints.drop idx).flatMap encodeETRAMIConstraint)
    have hL_eq : encodeETRAMI I = encodeUnaryNat I.numVars ++
        ((I.constraints.take idx).flatMap encodeETRAMIConstraint ++
         (I.constraints.drop idx).flatMap encodeETRAMIConstraint) := by
      simp [encodeETRAMI_def, ← List.flatMap_append]
    rw [htake_len, length_encodeUnaryNat, ← hL_eq] at hskip
    rw [hskip]
    have hdrop_eq :
        I.constraints.drop idx = I.constraints[idx] :: I.constraints.drop (idx + 1) := by
      rw [← List.cons_head_tail (l := I.constraints.drop idx)
        (by intro h; have := congrArg List.length h; simp at this; omega)]
      simp
    have hL_eq2 : encodeETRAMI I =
        (encodeUnaryNat I.numVars ++ (I.constraints.take idx).flatMap encodeETRAMIConstraint) ++
        (encodeETRAMIConstraint I.constraints[idx] ++
          (I.constraints.drop (idx + 1)).flatMap encodeETRAMIConstraint) := by
      rw [hL_eq, hdrop_eq, List.flatMap_cons]
      simp [List.append_assoc]
    have hpre_len :
        I.numVars + 1 + ((I.constraints.take idx).flatMap encodeETRAMIConstraint).length =
        (encodeUnaryNat I.numVars ++
          (I.constraints.take idx).flatMap encodeETRAMIConstraint).length := by
      simp [length_encodeUnaryNat]
    have hstep := compileETRAMIConstraintBits_eq (n := I.numVars) r (by omega)
      (encodeUnaryNat I.numVars ++ (I.constraints.take idx).flatMap encodeETRAMIConstraint)
      I.constraints[idx]
      ((I.constraints.drop (idx + 1)).flatMap encodeETRAMIConstraint)
    rw [hL_eq2, hpre_len, hstep]
    cases I.constraints[idx] <;> rfl
  rw [List.flatMap_append, hanc_eq, hvar_eq]
  simp only [← List.append_assoc]
  exact congrArg (_ ++ ·) haff_eq

end Papers.arxiv_2603_19976
