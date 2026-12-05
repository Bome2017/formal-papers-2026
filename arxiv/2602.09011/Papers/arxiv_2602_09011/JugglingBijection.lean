module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Ashley, Håvard Bakke Bjerkevik,
   Justin Curry, Riley Decker, Robert Green, "Counting Barcodes with the same Betti Curve",
   arXiv:2602.09011, https://arxiv.org/abs/2602.09011v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09011.JugglingSequences
public import Papers.arxiv_2602_09011.TypeAQuivers
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Barcode Juggling Bijection and Type-$A_n$ Kostant Partitions

This module builds on `Papers.arxiv_2602_09011.JugglingSequences` and
`Papers.arxiv_2602_09011.TypeAQuivers` to formalize the main bijections of Sections 2.4 and 3
of *Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`) under standard Lean axioms:
Theorem B, Theorem 2.11, and
Corollary 3.5.

## Main declarations

* `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_isMagicJugglingSeq` and
  `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_mem_fiber`: every barcode maps under `σ` to a
  magic juggling sequence in the fiber determined by its Betti curve.
* `Papers.arxiv_2602_09011.barcodeOfSeq`: inverse barcode reconstruction from a sequence of
  juggling states.
* `Papers.arxiv_2602_09011.barcodeEquivMagicJugglingSeqLe`,
  `Papers.arxiv_2602_09011.bettiCurve_symm_barcodeEquivMagicJugglingSeqLe`,
  `Papers.arxiv_2602_09011.barcFiberEquivMagicJugglingSeq`, and
  `Papers.arxiv_2602_09011.barcFiberEquivMagicJugglingSeq_coe_eq`: Theorem B, giving the
  bijections $\mathbf{Barc}(n) \simeq \mathrm{JS}(\le n+1, \langle 0 \rangle, n)$ and
  $\mathbf{Barc}(\beta) \simeq \mathrm{JS}(\langle \delta(\beta) \rangle, \langle 0 \rangle, n)$
  together with restriction compatibility.
* `Papers.arxiv_2602_09011.zValInt`, `Papers.arxiv_2602_09011.weightToStdBasis`,
  `Papers.arxiv_2602_09011.weightToStdBasis_bettiCurve`,
  `Papers.arxiv_2602_09011.sum_weightToStdBasis`,
  `Papers.arxiv_2602_09011.weightToStdBasis_eq_sum_simple`,
  `Papers.arxiv_2602_09011.weightToStdBasis_pairing_coroot`, and
  `Papers.arxiv_2602_09011.rootLatticeWeight`: translation between root-lattice weights and
  standard-basis juggling vectors.
* `Papers.arxiv_2602_09011.magicJugglingSeqFullEquivTruncated`,
  `Papers.arxiv_2602_09011.kostantPartition_eq_card_magicJugglingSeq`, and
  `Papers.arxiv_2602_09011.card_barcFiber_eq_kostantPartition_via_juggling`: Theorem 2.11 and
  Corollary 3.5 relating the type-$A_n$ Kostant partition function, magic juggling sequences, and
  $\mathbf{Barc}(\beta)$.

## Source correspondence

`arxiv-version-v1.tex`:
* `\label{sec_juggling}`: Theorem 2.11 (`\label{thm:magic_juggling_KPF}`,
  `kostantPartition_eq_card_magicJugglingSeq`), building on Definitions 2.8 and 2.10 and
  Observation 2.9 in `Papers.arxiv_2602_09011.JugglingSequences`.
* `\label{sec:bijection}`: Theorem B (`\label{thm:bijection}`,
  `barcodeEquivMagicJugglingSeqLe`, `barcFiberEquivMagicJugglingSeq`,
  `barcFiberEquivMagicJugglingSeq_coe_eq`) and Corollary 3.5 (`\label{cor_1}`,
  `magicJugglingSeqFullEquivTruncated`, `card_barcFiber_eq_kostantPartition_via_juggling`),
  building on Definitions 3.1–3.3 and Lemma 3.4 in `Papers.arxiv_2602_09011.JugglingSequences`
  and Theorem 2.2 in `Papers.arxiv_2602_09011.TypeAQuivers`.

## Formalization notes

* Index-range note for Lemma 3.4(iii) (`\label{lemma_bijection}` in `arXiv:2602.09011v1`):
  the paper states $s^i_j - s^{i-1}_{j+1} = b_{i, i+j}$ for $i \in \{1, \ldots, n\}$ and all
  $j \ge 0$, using the convention $s^i_k = 0$ for $k < 1$. At $j = 0$, $s^i_0 = 0$ while
  $s^{i-1}_1 = \delta(\barc^{i-1})_1$ counts bars starting at $i$, so
  $s^i_0 - s^{i-1}_1 = -(\text{bars starting at } i) \le 0$ whereas $b_{i, i} = 0$ because
  half-open intervals $[a, b)$ satisfy $a < b$. The identity holds for all $j \ge 1$
  (`jugglingSeqOfBarcode_succ_sub` in `JugglingSequences.lean`), and the $j = 0$ boundary case
  is witnessed by `lemma_bijection_j_zero_counterexample` in `JugglingSequences.lean`. Theorem B
  (`barcodeEquivMagicJugglingSeqLe`, `barcFiberEquivMagicJugglingSeq`) relies only on the
  $j \ge 1$ multiplicity extraction identity `jugglingSeqOfBarcode_succ_sub`.
-/

public section

namespace Papers.arxiv_2602_09011

open Multiset

/-! ### The Bijection Between Barcodes and Magic Juggling Sequences -/

/-- Every barcode maps under `jugglingSeqOfBarcode` to a valid magic juggling sequence. -/
theorem jugglingSeqOfBarcode_isMagicJugglingSeq {n : ℕ} (B : Barcode n) :
    IsMagicJugglingSeq n (jugglingSeqOfBarcode B) := by
  rw [isMagicJugglingSeq_iff]
  have hsum : ∀ r : Fin (n + 1), (jugglingSeqOfBarcode B r).sum (fun _ v ↦ v) = 0 :=
    fun _ ↦ bettiDiffState_sum _
  refine ⟨?_, fun i j ↦ (hsum i).trans (hsum j).symm, fun i k ↦ ?_⟩
  · rw [isJugglingState_def, jugglingSeqOfBarcode_zero, bettiDiffState_sum]
  · have h := jugglingSeqOfBarcode_succ_sub B i k; omega

/-- Membership of `jugglingSeqOfBarcode B` in `MagicJugglingSeq (bettiDiffState β) 0 n` when
`B ∈ BarcFiber β`. -/
theorem jugglingSeqOfBarcode_mem_fiber {n : ℕ} {β : BettiCurve n} (B : BarcFiber β) :
    IsMagicJugglingSeq n (jugglingSeqOfBarcode B.1) ∧
      jugglingSeqOfBarcode B.1 0 = bettiDiffState β ∧
      jugglingSeqOfBarcode B.1 (Fin.last n) = 0 :=
  ⟨jugglingSeqOfBarcode_isMagicJugglingSeq B.1,
    by rw [jugglingSeqOfBarcode_zero, B.2], jugglingSeqOfBarcode_last B.1⟩

private lemma jugglingSeqOfBarcode_eq_zero_of_le {n : ℕ} (B : Barcode n)
    (i : Fin (n + 1)) {k : ℕ} (hk : n + 1 ≤ k) :
    jugglingSeqOfBarcode B i k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [jugglingSeqOfBarcode_apply_succ]
  have h1 : B.filter (fun I ↦ I.birth.val = i.val + m + 1) = 0 :=
    Multiset.filter_eq_nil.mpr fun a _ ↦ by
      have hlt := a.birth_lt_death; have hd := a.death.isLt; omega
  have h2 : B.filter (fun I ↦ i.val ≤ I.birth.val ∧ I.death.val = i.val + m + 1) = 0 :=
    Multiset.filter_eq_nil.mpr fun a _ ↦ by have hd := a.death.isLt; omega
  rw [h1, h2]; simp

private lemma bettiDiffState_eq_zero_of_le {n : ℕ} (β : BettiCurve n)
    {k : ℕ} (hk : n + 1 ≤ k) :
    bettiDiffState β k = 0 := by
  rw [← bettiCurve_unitBarcode β, ← jugglingSeqOfBarcode_zero]
  exact jugglingSeqOfBarcode_eq_zero_of_le (unitBarcode β) 0 hk

/-- Inverse barcode reconstruction `B_S` from a sequence `S : Fin (n + 1) → JugglingState`. -/
@[expose] def barcodeOfSeq {n : ℕ} (S : Fin (n + 1) → JugglingState) : Barcode n :=
  ∑ I : Interval n,
    (S ⟨I.birth.val + 1, by have := I.birth_lt_death; have := I.death.isLt; omega⟩
      (I.death.val - I.birth.val - 1) -
     S I.birth (I.death.val - I.birth.val)).toNat • ({I} : Barcode n)

private lemma count_barcodeOfSeq {n : ℕ} (S : Fin (n + 1) → JugglingState) (I : Interval n) :
    (barcodeOfSeq S).count I =
      (S ⟨I.birth.val + 1, by have := I.birth_lt_death; have := I.death.isLt; omega⟩
        (I.death.val - I.birth.val - 1) -
       S I.birth (I.death.val - I.birth.val)).toNat := by
  classical
  simp only [barcodeOfSeq, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJI; simp [Ne.symm hJI]
  · intro hI; exact absurd (Finset.mem_univ I) hI

private lemma barcodeOfSeq_jugglingSeqOfBarcode {n : ℕ} (B : Barcode n) :
    barcodeOfSeq (jugglingSeqOfBarcode B) = B := by
  ext I
  rw [count_barcodeOfSeq]
  have hsub := jugglingSeqOfBarcode_succ_sub B I.birthFin (I.death.val - I.birth.val - 1)
  have hidx : I.death.val - I.birth.val - 1 + 1 = I.death.val - I.birth.val := by
    have := I.birth_lt_death; omega
  rw [hidx] at hsub
  have hfilt : (B.filter fun J ↦
      J.birth.val = I.birthFin.val ∧
        J.death.val = I.birthFin.val + (I.death.val - I.birth.val - 1) + 1) =
      B.filter (fun J ↦ I = J) := by
    refine Multiset.filter_congr fun J _ ↦ ?_
    have hbd := I.birth_lt_death
    simp only [Interval.val_birthFin, Interval.birth_def, Interval.death_def, Subtype.ext_iff,
      Prod.ext_iff, Fin.ext_iff] at hbd ⊢
    omega
  rw [hfilt, ← Multiset.count_eq_card_filter_eq] at hsub
  have hb1 : I.birthFin.succ =
      ⟨I.birth.val + 1, by have := I.birth_lt_death; have := I.death.isLt; omega⟩ := Fin.ext rfl
  have hb0 : I.birthFin.castSucc = I.birth := Interval.castSucc_birthFin I
  have hsub' : (jugglingSeqOfBarcode B
      ⟨I.birth.val + 1, by have := I.birth_lt_death; have := I.death.isLt; omega⟩)
      (I.death.val - I.birth.val - 1) -
      (jugglingSeqOfBarcode B I.birth) (I.death.val - I.birth.val) = (B.count I : ℤ) := by
    simpa [hb1, hb0] using hsub
  rw [hsub', Int.toNat_natCast]

private lemma jugglingSeqOfBarcode_barcodeOfSeq {n : ℕ} {S : Fin (n + 1) → JugglingState}
    (hS : IsMagicJugglingSeq n S) (h0 : ∀ k : ℕ, n + 1 ≤ k → S 0 k = 0)
    (hn : S (Fin.last n) = 0) :
    jugglingSeqOfBarcode (barcodeOfSeq S) = S := by
  have hle := ((isMagicJugglingSeq_iff S).mp hS).2.2
  have hsuppS : ∀ (i : Fin (n + 1)) (k : ℕ), n + 1 ≤ i.val + k → S i k = 0 := fun i k hk ↦ by
    have hlow : 0 ≤ S i k := by
      have h := le_of_isMagicJugglingSeq_upward hS i k; rwa [h0 (k + i.val) (by omega)] at h
    have hhigh : S i k ≤ 0 := by
      have h := le_of_isMagicJugglingSeq_downward hS (n - i.val) i rfl k (by omega)
      rw [hn, Finsupp.zero_apply] at h; exact h
    omega
  have hsuppT : ∀ (i : Fin (n + 1)) (k : ℕ), n + 1 ≤ k →
      jugglingSeqOfBarcode (barcodeOfSeq S) i k = 0 := fun i _ hk ↦
    jugglingSeqOfBarcode_eq_zero_of_le (barcodeOfSeq S) i hk
  suffices hdown : ∀ (d : ℕ) (i : Fin (n + 1)), n - i.val = d →
      jugglingSeqOfBarcode (barcodeOfSeq S) i = S i from
    funext fun i ↦ hdown (n - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have hilast : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    subst hilast; rw [jugglingSeqOfBarcode_last, hn]
  | succ d ih =>
    intro i hi
    let i' : Fin n := ⟨i.val, by omega⟩
    have hcast : i'.castSucc = i := Fin.ext rfl
    have hih : jugglingSeqOfBarcode (barcodeOfSeq S) i'.succ = S i'.succ :=
      ih i'.succ (by simp [i']; omega)
    have hpos : ∀ k : ℕ, jugglingSeqOfBarcode (barcodeOfSeq S) i (k + 1) = S i (k + 1) := by
      intro k
      by_cases hbound : i.val + k + 1 ≤ n
      · let I : Interval n := Interval.mk' i'.castSucc ⟨i.val + k + 1, Nat.lt_succ_of_le hbound⟩
          (by simp [i', Fin.lt_def])
        have hTsub := jugglingSeqOfBarcode_succ_sub (barcodeOfSeq S) i' k
        have hfilt : ((barcodeOfSeq S).filter fun J ↦
            J.birth.val = i'.val ∧ J.death.val = i'.val + k + 1) =
            (barcodeOfSeq S).filter (fun J ↦ I = J) := by
          refine Multiset.filter_congr fun J _ ↦ ?_
          simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
          change (J.birth.val = i'.val ∧ J.death.val = i'.val + k + 1) ↔
            (i'.castSucc.val = J.birth.val ∧ i.val + k + 1 = J.death.val)
          simp only [Fin.val_castSucc]
          dsimp only [i']
          omega
        rw [hfilt, ← Multiset.count_eq_card_filter_eq, count_barcodeOfSeq] at hTsub
        have hI1 : (⟨I.birth.val + 1, by have := I.birth_lt_death; have := I.death.isLt; omega⟩ :
            Fin (n + 1)) = i'.succ := Fin.ext (by simp [I, i'])
        have hI3 : I.death.val - I.birth.val - 1 = k := by simp [I, i']; omega
        have hI4 : I.death.val - I.birth.val = k + 1 := by simp [I, i']; omega
        have hIbirth : I.birth = i := by simp [I, i', hcast]
        rw [hI1, hI3, hI4, hIbirth] at hTsub
        have hSnonneg : 0 ≤ S i'.succ k - S i'.castSucc (k + 1) := by have := hle i' k; omega
        rw [hcast] at hSnonneg hTsub
        rw [Int.toNat_of_nonneg hSnonneg] at hTsub
        have hTih : jugglingSeqOfBarcode (barcodeOfSeq S) i'.succ k = S i'.succ k :=
          DFunLike.congr_fun hih k
        omega
      · have hS0 : S i (k + 1) = 0 := hsuppS i (k + 1) (by omega)
        have hT0 : jugglingSeqOfBarcode (barcodeOfSeq S) i (k + 1) = 0 := by
          by_cases hk1 : n + 1 ≤ k + 1
          · exact hsuppT i (k + 1) hk1
          · have hTsub := jugglingSeqOfBarcode_succ_sub (barcodeOfSeq S) i' k
            have hTih : jugglingSeqOfBarcode (barcodeOfSeq S) i'.succ k = S i'.succ k :=
              DFunLike.congr_fun hih k
            have hSk0 : S i'.succ k = 0 := hsuppS i'.succ k (by simp [i']; omega)
            have hf0 : (barcodeOfSeq S).filter
                (fun J ↦ J.birth.val = i'.val ∧ J.death.val = i'.val + k + 1) = 0 :=
              Multiset.filter_eq_nil.mpr fun a _ ↦ by
                have hd := a.1.2.isLt; simp only [Interval.death_def, i'] at *; omega
            rw [hf0, Multiset.card_zero, CharP.cast_eq_zero, hTih, hSk0, hcast] at hTsub
            omega
        rw [hT0, hS0]
    have hsumT : ∑ k ∈ Finset.range (n + 1), jugglingSeqOfBarcode (barcodeOfSeq S) i k = 0 := by
      rw [← finsupp_sum_eq_sum_range _ (hsuppT i)]
      exact bettiDiffState_sum _
    have hsumS : ∑ k ∈ Finset.range (n + 1), S i k = 0 := by
      rw [← finsupp_sum_eq_sum_range _ (fun k hk ↦ hsuppS i k (by omega)),
        ((isMagicJugglingSeq_iff S).mp hS).2.1 i (Fin.last n), hn, Finsupp.sum_zero_index]
    rw [Finset.sum_range_succ' _ n] at hsumT hsumS
    have htail : ∑ k ∈ Finset.range n, jugglingSeqOfBarcode (barcodeOfSeq S) i (k + 1) =
        ∑ k ∈ Finset.range n, S i (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ hpos k
    apply Finsupp.ext
    intro m
    cases m with
    | zero => linarith
    | succ k => exact hpos k

/-- Bijection `σ : Barc(n) ≃ JS(≤ n + 1, ⟨0⟩, n)`. -/
def barcodeEquivMagicJugglingSeqLe (n : ℕ) : Barcode n ≃ MagicJugglingSeqLe (n + 1) 0 n where
  toFun B :=
    ⟨jugglingSeqOfBarcode B,
      jugglingSeqOfBarcode_isMagicJugglingSeq B,
      fun _ hk ↦ jugglingSeqOfBarcode_eq_zero_of_le B 0 hk,
      jugglingSeqOfBarcode_last B⟩
  invFun S := barcodeOfSeq S.1
  left_inv := barcodeOfSeq_jugglingSeqOfBarcode
  right_inv S := Subtype.ext (jugglingSeqOfBarcode_barcodeOfSeq S.2.1 S.2.2.1 S.2.2.2)

/-- Commutative-diagram compatibility for `(barcodeEquivMagicJugglingSeqLe n).symm`. -/
theorem bettiCurve_symm_barcodeEquivMagicJugglingSeqLe {n : ℕ} (β : BettiCurve n)
    (S : MagicJugglingSeq (bettiDiffState β) 0 n) :
    bettiCurve ((barcodeEquivMagicJugglingSeqLe n).symm
      ⟨S.1, S.2.1,
        fun _ hk ↦ by rw [S.2.2.1]; exact bettiDiffState_eq_zero_of_le β hk,
        S.2.2.2⟩) = β := by
  apply bettiDiffState_injective n
  have h1 := jugglingSeqOfBarcode_barcodeOfSeq S.2.1
    (fun _ hk ↦ by rw [S.2.2.1]; exact bettiDiffState_eq_zero_of_le β hk)
    S.2.2.2
  have h0 := congrFun h1 0
  rw [jugglingSeqOfBarcode_zero, S.2.2.1] at h0
  exact h0

/-- Bijection `σ_β : Barc(β) ≃ JS(⟨δ(β)⟩, ⟨0⟩, n)`. -/
def barcFiberEquivMagicJugglingSeq {n : ℕ} (β : BettiCurve n) :
    BarcFiber β ≃ MagicJugglingSeq (bettiDiffState β) 0 n where
  toFun B := ⟨jugglingSeqOfBarcode B.1, jugglingSeqOfBarcode_mem_fiber B⟩
  invFun S := ⟨barcodeOfSeq S.1, bettiCurve_symm_barcodeEquivMagicJugglingSeqLe β S⟩
  left_inv B := Subtype.ext (barcodeOfSeq_jugglingSeqOfBarcode B.1)
  right_inv S := Subtype.ext (jugglingSeqOfBarcode_barcodeOfSeq S.2.1
    (fun _ hk ↦ by rw [S.2.2.1]; exact bettiDiffState_eq_zero_of_le β hk)
    S.2.2.2)

/-- Restriction compatibility for Theorem B:
`barcFiberEquivMagicJugglingSeq β` agrees with `barcodeEquivMagicJugglingSeqLe n` on underlying
magic juggling sequences. -/
theorem barcFiberEquivMagicJugglingSeq_coe_eq {n : ℕ} (β : BettiCurve n) (B : BarcFiber β) :
    (barcFiberEquivMagicJugglingSeq β B).1 = (barcodeEquivMagicJugglingSeqLe n B.1).1 := by
  rfl

/-! ### Correspondence with the Kostant Partition Function -/

/-- Auxiliary integer extension of a weight vector `z : Fin n → ℤ` by `0` outside `Fin n`. -/
@[expose] def zValInt {n : ℕ} (z : Fin n → ℤ) (k : ℕ) : ℤ :=
  if hk : k < n then z ⟨k, hk⟩ else 0

/-- Standard-basis coordinates `(z₀, z₁ - z₀, ..., -z_{n-1})` in `ℤ^{n+1}`. -/
@[expose] def weightToStdBasis (n : ℕ) (z : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  fun i ↦ zValInt z i.val - (if i.val = 0 then 0 else zValInt z (i.val - 1))

theorem weightToStdBasis_bettiCurve {n : ℕ} (β : BettiCurve n) :
    weightToStdBasis n (fun i ↦ (β i : ℤ)) = bettiDiff β := by
  funext i
  rw [bettiDiff_def]
  have h1 : zValInt (fun j ↦ (β j : ℤ)) i.val = bettiValNat β i.val := rfl
  have h2 : zValInt (fun j ↦ (β j : ℤ)) (i.val - 1) = bettiValNat β (i.val - 1) := rfl
  simp only [weightToStdBasis, h1, h2]

theorem sum_weightToStdBasis (n : ℕ) (z : Fin n → ℤ) :
    ∑ i : Fin (n + 1), weightToStdBasis n z i = 0 := by
  have hv : ∑ i : Fin (n + 1), weightToStdBasis n z i =
      ∑ i : Fin (n + 1), (if hk : i.val < n + 1 then weightToStdBasis n z ⟨i.val, hk⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hv,
    Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n + 1 then weightToStdBasis n z ⟨k, hk⟩ else 0),
    Finset.sum_range_succ' (fun k ↦ if hk : k < n + 1 then weightToStdBasis n z ⟨k, hk⟩ else 0) n]
  have h0 : (if hk : 0 < n + 1 then weightToStdBasis n z ⟨0, hk⟩ else 0) = zValInt z 0 := by
    simp [weightToStdBasis]
  have htele : ∑ k ∈ Finset.range n,
      (if hk : k + 1 < n + 1 then weightToStdBasis n z ⟨k + 1, hk⟩ else 0) =
      zValInt z n - zValInt z 0 := by
    rw [← Finset.sum_range_sub (fun k ↦ zValInt z k) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k + 1 < n + 1 := by have := Finset.mem_range.mp hk; omega
    simp [hk', weightToStdBasis]
  have hn : zValInt z n = 0 := by simp [zValInt]
  rw [htele, hn, h0]; ring

private lemma partialSum_weightToStdBasis (n : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    ∑ k ∈ Finset.range (i.val + 1),
      (if hk : k < n + 1 then weightToStdBasis n z ⟨k, hk⟩ else 0) = z i := by
  suffices h : ∀ (m : ℕ) (hm : m < n),
      ∑ k ∈ Finset.range (m + 1),
        (if hk : k < n + 1 then weightToStdBasis n z ⟨k, hk⟩ else 0) = z ⟨m, hm⟩ from
    h i.val i.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    simp [weightToStdBasis, zValInt, hm]
  | succ m ih =>
    intro hm
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hm1 : m + 1 < n + 1 := by omega
    rw [Finset.sum_range_succ, ih hm']
    simp only [hm1, ↓reduceDIte, weightToStdBasis, zValInt, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel, hm, hm']
    ring

/-- The element `∑_{i=0}^{n-1} zᵢ αᵢ` in the character lattice `Fin n → ℤ` of type `A_n`. -/
@[expose] def rootLatticeWeight (n : ℕ) (z : Fin n → ℤ) : Fin n → ℤ :=
  ∑ i : Fin n, z i •
    (TauCeti.DynkinType.typeASimplyConnectedRootDatum n).root
      (TauCeti.DynkinType.typeASimpleIndex n i)

/-- In standard basis coordinates `ℤ^{n+1}`, `weightToStdBasis n z` is literally
`∑ i, z i • (eᵢ - eᵢ₊₁)`. -/
theorem weightToStdBasis_eq_sum_simple (n : ℕ) (z : Fin n → ℤ) :
    weightToStdBasis n z =
      ∑ i : Fin n, z i • (Pi.single i.castSucc (1 : ℤ) - Pi.single i.succ (1 : ℤ)) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, weightToStdBasis, zValInt]
  congr 1
  · by_cases hj : j.val < n
    · rw [dite_eq_left hj, eq_comm, Finset.sum_eq_single ⟨j.val, hj⟩]
      · simp
      · intro i _ hi
        have hne : j ≠ i.castSucc := fun h ↦ hi (Fin.ext (by
          simpa using (congrArg Fin.val h).symm))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hj, eq_comm, Finset.sum_eq_zero]
      intro i _
      have hne : j ≠ i.castSucc := fun h ↦ hj (by simp [h])
      simp [hne]
  · by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      rw [eq_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : j ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp [hj] at this
      simp [hne]
    · have hj1 : j.val - 1 < n := by have := j.isLt; omega
      simp only [hj, ↓reduceIte, hj1, ↓reduceDIte]
      rw [eq_comm, Finset.sum_eq_single ⟨j.val - 1, hj1⟩]
      · have hi₀ : (⟨j.val - 1, hj1⟩ : Fin n).succ = j := Fin.ext (by simp; omega)
        simp [hi₀]
      · intro i _ hi
        have hne : j ≠ i.succ := fun h ↦ hi (Fin.ext (by
          have := congrArg Fin.val h; simp at this ⊢; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Pairing the standard-basis vector `weightToStdBasis n z` with the simple coroots
`e_k - e_{k+1}` recovers the fundamental-weight coordinates `rootLatticeWeight n z k`. -/
theorem weightToStdBasis_pairing_coroot (n : ℕ) (z : Fin n → ℤ) (k : Fin n) :
    weightToStdBasis n z k.castSucc - weightToStdBasis n z k.succ = rootLatticeWeight n z k := by
  rw [weightToStdBasis_eq_sum_simple, rootLatticeWeight, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidx : TauCeti.DynkinType.typeAIndexEquiv n ⟨(i.castSucc, i.succ),
      by simp [Fin.ext_iff]⟩ = TauCeti.DynkinType.typeASimpleIndex n i :=
    (TauCeti.DynkinType.typeAIndexEquiv n).symm.injective (by
      rw [Equiv.symm_apply_apply, TauCeti.DynkinType.typeAIndexEquiv_symm_typeASimpleIndex]; rfl)
  rw [← hidx]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
    TauCeti.DynkinType.root_typeAIndexEquiv, eq_comm]
  ring

private noncomputable def shiftLastEntry (c : ℤ) (n : ℕ) (S : Fin (n + 1) → JugglingState) :
    Fin (n + 1) → JugglingState :=
  fun i ↦ S i + Finsupp.single (n - i.val) c

private lemma isMagicJugglingSeq_shiftLastEntry {c : ℤ} {n : ℕ}
    {S : Fin (n + 1) → JugglingState} (hS : IsMagicJugglingSeq n S)
    (h0 : IsJugglingState (shiftLastEntry c n S 0)) :
    IsMagicJugglingSeq n (shiftLastEntry c n S) := by
  rw [isMagicJugglingSeq_iff] at hS ⊢
  have hsum_i : ∀ i : Fin (n + 1),
      (shiftLastEntry c n S i).sum (fun _ v ↦ v) = (S i).sum (fun _ v ↦ v) + c := fun i ↦ by
    simp [shiftLastEntry, Finsupp.sum_add_index']
  refine ⟨h0, fun i j ↦ ?_, fun i k ↦ ?_⟩
  · rw [hsum_i i, hsum_i j, hS.2.1 i j]
  · simp only [shiftLastEntry, Finsupp.add_apply, Finsupp.single_apply, Fin.val_castSucc,
      Fin.val_succ]
    have hidx : (n - i.val = k + 1) ↔ (n - (i.val + 1) = k) := by have := i.isLt; omega
    have hle := hS.2.2 i k
    split_ifs <;> simp_all

/-- Deletion of the `(n + 1)`-st initial entry gives a bijection between
`MagicJugglingSeq (stateOfFin (n + 1) v) 0 n` and
`MagicJugglingSeq (stateOfFin n (fun i ↦ v i.castSucc)) (Finsupp.single 0 (∑ i, v i.castSucc)) n`
whenever `∑ i, v i = 0`. -/
noncomputable def magicJugglingSeqFullEquivTruncated (n : ℕ) (v : Fin (n + 1) → ℤ)
    (hv : ∑ i : Fin (n + 1), v i = 0) :
    MagicJugglingSeq (stateOfFin (n + 1) v) 0 n ≃
      MagicJugglingSeq (stateOfFin n (fun i : Fin n ↦ v i.castSucc))
        (Finsupp.single 0 (∑ i : Fin n, v i.castSucc)) n := by
  let c : ℤ := v (Fin.last n)
  have hsum_split : (∑ i : Fin n, v i.castSucc) + c = 0 := by
    have h := Fin.sum_univ_castSucc v; dsimp only [c]; linarith
  have h0_eq : stateOfFin n (fun i : Fin n ↦ v i.castSucc) + Finsupp.single n c =
      stateOfFin (n + 1) v := by
    apply Finsupp.ext; intro k
    simp only [Finsupp.add_apply, stateOfFin_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h3 <;> try omega
    · simp
    · rw [zero_add]; exact congrArg v (Fin.ext (by simp [Fin.val_last]; omega))
  have hn_eq : Finsupp.single 0 (∑ i : Fin n, v i.castSucc) + Finsupp.single 0 c = 0 := by
    apply Finsupp.ext; intro k
    simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
    split_ifs <;> linarith
  have hbase_sum : (stateOfFin n (fun i : Fin n ↦ v i.castSucc)).sum (fun _ x ↦ x) + c = 0 := by
    rw [stateOfFin_sum]; exact hsum_split
  have h0_shift : ∀ S : MagicJugglingSeq (stateOfFin (n + 1) v) 0 n,
      shiftLastEntry (-c) n S.1 0 = stateOfFin n (fun i : Fin n ↦ v i.castSucc) := fun S ↦ by
    ext k
    simp only [shiftLastEntry, S.2.2.1, ← h0_eq, Finsupp.add_apply, Finsupp.single_apply,
      Fin.val_zero, Nat.sub_zero]
    split_ifs <;> ring
  refine
    { toFun := fun S ↦
        ⟨shiftLastEntry (-c) n S.1,
          isMagicJugglingSeq_shiftLastEntry S.2.1 (by
            rw [isJugglingState_def, h0_shift S, stateOfFin_sum]
            have hc0 : c ≤ 0 := by
              have hdown := le_of_isMagicJugglingSeq_downward S.2.1 n 0 (by simp) n le_rfl
              rw [S.2.2.1, S.2.2.2] at hdown
              simp only [stateOfFin_apply, lt_add_iff_pos_right, Nat.zero_lt_one, ↓reduceDIte,
                Finsupp.zero_apply] at hdown
              exact hdown
            linarith),
          h0_shift S,
          by
            ext k
            simp only [shiftLastEntry, S.2.2.2, zero_add, Fin.val_last, Nat.sub_self,
              Finsupp.single_apply]
            split_ifs <;> linarith⟩
      invFun := fun S ↦
        ⟨shiftLastEntry c n S.1,
          isMagicJugglingSeq_shiftLastEntry S.2.1 (by
            rw [isJugglingState_def]
            have hsum_i : (shiftLastEntry c n S.1 0).sum (fun _ x ↦ x) =
                (S.1 0).sum (fun _ x ↦ x) + c := by
              simp [shiftLastEntry, Finsupp.sum_add_index']
            rw [hsum_i, S.2.2.1, hbase_sum]),
          by rw [← h0_eq]; simp [shiftLastEntry, S.2.2.1],
          by rw [← hn_eq]; simp [shiftLastEntry, S.2.2.2]⟩
      left_inv := fun S ↦ Subtype.ext (by funext i; ext k; simp [shiftLastEntry])
      right_inv := fun S ↦ Subtype.ext (by funext i; ext k; simp [shiftLastEntry]) }

private lemma nonneg_of_nonempty_magicJugglingSeq_stdBasis (n : ℕ) (z : Fin n → ℤ)
    (hne : Nonempty (MagicJugglingSeq (stateOfFin (n + 1) (weightToStdBasis n z)) 0 n)) :
    ∀ i : Fin n, 0 ≤ z i := by
  obtain ⟨S⟩ := hne
  have hle := ((isMagicJugglingSeq_iff S.1).mp S.2.1).2.2
  have hconst := ((isMagicJugglingSeq_iff S.1).mp S.2.1).2.1
  have hS0_large : ∀ k : ℕ, n + 1 ≤ k → S.1 0 k = 0 := fun k hk ↦ by
    have hnot : ¬ (k < n + 1) := by omega
    rw [S.2.2.1, stateOfFin_apply]; simp [hnot]
  have hS_large : ∀ (r : Fin (n + 1)) (k : ℕ), n + 1 ≤ k → S.1 r k = 0 := fun r k hk ↦ by
    have hlow : 0 ≤ S.1 r k := by
      have h := le_of_isMagicJugglingSeq_upward S.2.1 r k
      rwa [hS0_large (k + r.val) (by omega)] at h
    have hhigh : S.1 r k ≤ 0 := by
      have h := le_of_isMagicJugglingSeq_downward S.2.1 (n - r.val) r rfl k (by omega)
      rw [S.2.2.2, Finsupp.zero_apply] at h; exact h
    omega
  let tailSum : Fin (n + 1) → ℕ → ℤ :=
    fun r m ↦ ∑ k ∈ Finset.Ico m (n + 1), S.1 r k
  have hstep : ∀ (r : Fin n) (m : ℕ), tailSum r.castSucc (m + 1) ≤ tailSum r.succ m := by
    intro r m
    by_cases hm : m + 1 ≤ n + 1
    · have h1 : Finset.Ico (m + 1) (n + 2) = (Finset.Ico m (n + 1)).image (· + 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; omega
      have h2 : tailSum r.castSucc (m + 1) =
          ∑ k ∈ Finset.Ico (m + 1) (n + 2), S.1 r.castSucc k := by
        dsimp only [tailSum]
        rw [Finset.sum_Ico_succ_top hm, hS_large r.castSucc (n + 1) le_rfl, add_zero]
      rw [h2, h1, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      exact Finset.sum_le_sum fun k _ ↦ hle r k
    · simp [tailSum, Finset.Ico_eq_empty (by omega : ¬ m + 1 < n + 1),
        Finset.Ico_eq_empty (by omega : ¬ m < n + 1)]
  have hmono : ∀ (d : ℕ) (r : Fin (n + 1)) (m : ℕ) (hrd : r.val + d ≤ n), d ≤ m →
      tailSum r m ≤ tailSum ⟨r.val + d, Nat.lt_succ_of_le hrd⟩ (m - d) := by
    intro d
    induction d with
    | zero => intro r m _ _; simp
    | succ d ih =>
      intro r m hrd hdm
      let r' : Fin n := ⟨r.val, by omega⟩
      have h1 := hstep r' (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at h1
      have h2 := ih r'.succ (m - 1) (by dsimp [r']; omega) (by omega)
      have hidx : r'.succ.val + d = r.val + (d + 1) := by dsimp [r']; omega
      have hidx2 : m - 1 - d = m - (d + 1) := by omega
      have hfin : (⟨r'.succ.val + d, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
          ⟨r.val + (d + 1), Nat.lt_succ_of_le hrd⟩ := Fin.ext hidx
      rw [hfin, hidx2] at h2
      exact h1.trans h2
  intro i
  have h1 := hmono (i.val + 1) 0 (i.val + 1) (by simp only [Fin.val_zero]; omega) le_rfl
  simp only [Fin.val_zero, zero_add, Nat.sub_self] at h1
  have htot0 : tailSum 0 0 = 0 := by
    dsimp only [tailSum]
    rw [← Finset.range_eq_Ico, ← finsupp_sum_eq_sum_range _ (N := n + 1) hS0_large,
      S.2.2.1, stateOfFin_sum, sum_weightToStdBasis]
  have htot_i : tailSum ⟨i.val + 1, Nat.lt_succ_of_le (by omega)⟩ 0 = 0 := by
    dsimp only [tailSum]
    rw [← Finset.range_eq_Ico, ← finsupp_sum_eq_sum_range _ (N := n + 1) (hS_large _),
      hconst _ 0, finsupp_sum_eq_sum_range _ (N := n + 1) hS0_large, Finset.range_eq_Ico]
    exact htot0
  have hsplit : tailSum 0 0 =
      (∑ k ∈ Finset.range (i.val + 1), S.1 0 k) + tailSum 0 (i.val + 1) := by
    dsimp only [tailSum]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (fun k ↦ S.1 0 k)
      (Nat.zero_le (i.val + 1)) (by omega)]
  have hpart : ∑ k ∈ Finset.range (i.val + 1), S.1 0 k = z i := by
    rw [← partialSum_weightToStdBasis n z i]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n + 1 := by have := Finset.mem_range.mp hk; omega
    simp [S.2.2.1, hk']
  linarith

private lemma isKostantPartition_typeA_iff {n : ℕ} (z : Fin n → ℤ)
    (c : Fin (n * (n + 1)) → ℕ) :
    TauCeti.IsKostantPartition
      (TauCeti.DynkinType.typeASimplyConnectedRootDatum n)
      (TauCeti.DynkinType.typeASimplyConnectedBase n)
      (rootLatticeWeight n z) c ↔
    Function.support c ⊆ TauCeti.posRoots
      (TauCeti.DynkinType.typeASimplyConnectedRootDatum n)
      (TauCeti.DynkinType.typeASimplyConnectedBase n) ∧
      ∀ i : Fin n,
        (bettiCurve (∑ I : Interval n,
          c (intervalEquivPosRootsTypeA n I).1 • ({I} : Barcode n)) i : ℤ) = z i := by
  classical
  let P := TauCeti.DynkinType.typeASimplyConnectedRootDatum n
  let b := TauCeti.DynkinType.typeASimplyConnectedBase n
  let B : Barcode n := ∑ I : Interval n,
    c (intervalEquivPosRootsTypeA n I).1 • ({I} : Barcode n)
  have hsum_eq : ∑ k ∈ TauCeti.posRootsFinset P b, c k • P.root k =
      ∑ i : Fin n, (bettiCurve B i : ℤ) • P.root (TauCeti.DynkinType.typeASimpleIndex n i) := by
    have h1 : ∑ k ∈ TauCeti.posRootsFinset P b, c k • P.root k =
        ∑ k : {k : Fin (n * (n + 1)) // k ∈ TauCeti.posRoots P b}, c k.1 • P.root k.1 := by
      rw [← Finset.sum_coe_sort (TauCeti.posRootsFinset P b)]
      refine Finset.sum_nbij (fun x ↦ ⟨x.1, (TauCeti.mem_posRootsFinset P b x.1).mp x.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x _ y _ h ↦ by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h))
        (fun x _ ↦ ⟨⟨x.1, (TauCeti.mem_posRootsFinset P b x.1).mpr x.2⟩,
          Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1]
    have hcomp := Equiv.sum_comp (intervalEquivPosRootsTypeA n)
      (fun k : {k : Fin (n * (n + 1)) // k ∈ TauCeti.posRoots P b} ↦ c k.1 • P.root k.1)
    rw [← hcomp]
    have hroot : ∀ I : Interval n,
        P.root (intervalEquivPosRootsTypeA n I).1 =
          ∑ i : Fin n, (if I.contains i then (1 : ℤ) else 0) •
            P.root (TauCeti.DynkinType.typeASimpleIndex n i) := by
      intro I
      rw [root_intervalEquivPosRootsTypeA_eq_sum_dimVector ℚ I]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dimVector_intervalRepOfInterval]
      dsimp only [P]
      split_ifs <;> simp
    simp_rw [hroot, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : ∀ (a : ℕ) (b : ℤ) (v : Fin n → ℤ),
        a • (b • v) = ((a : ℤ) * b) • v := fun a b v ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℤ a (b • v), smul_smul]
    simp_rw [hsmul, ← Finset.sum_smul]
    congr 1
    simp only [B, bettiCurve_sum, Finset.sum_apply, bettiCurve_nsmul, Pi.smul_apply,
      bettiCurve_singleton, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.contains i <;> simp [hI]
  rw [TauCeti.isKostantPartition_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [hsum_eq, rootLatticeWeight]
  constructor
  · intro h i
    have h0 : ∑ j : Fin n, ((bettiCurve B j : ℤ) - z j) •
        (TauCeti.DynkinType.typeASimplyConnectedRootDatum n).root
          (TauCeti.DynkinType.typeASimpleIndex n j) = 0 := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      dsimp only [P] at h
      simpa only [sub_smul] using h
    exact sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp (linearIndependent_typeASimpleIndex_root n) _ h0 i)
  · intro h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h i]

/-- For every `z : Fin n → ℤ`, the type `A_n` Kostant partition function at
`∑_{i=0}^{n-1} zᵢ αᵢ` equals the cardinality of `MagicJugglingSeq` from
`⟨z₀, z₁ - z₀, ..., z_{n-1} - z_{n-2}⟩` to `⟨z_{n-1}⟩` of length `n`. -/
theorem kostantPartition_eq_card_magicJugglingSeq (n : ℕ) (z : Fin n → ℤ) :
    TauCeti.kostantPartition
      (TauCeti.DynkinType.typeASimplyConnectedRootDatum n)
      (TauCeti.DynkinType.typeASimplyConnectedBase n)
      (rootLatticeWeight n z) =
    Fintype.card
      (MagicJugglingSeq
        (stateOfFin n (fun i ↦ weightToStdBasis n z i.castSucc))
        (Finsupp.single 0 (∑ i : Fin n, weightToStdBasis n z i.castSucc))
        n) := by
  classical
  let P := TauCeti.DynkinType.typeASimplyConnectedRootDatum n
  let b := TauCeti.DynkinType.typeASimplyConnectedBase n
  by_cases hz : ∀ i : Fin n, 0 ≤ z i
  · let β : BettiCurve n := fun i ↦ (z i).toNat
    have hβz : (fun i : Fin n ↦ (β i : ℤ)) = z :=
      funext fun i ↦ Int.toNat_of_nonneg (hz i)
    have hdiff : bettiDiffState β = stateOfFin (n + 1) (weightToStdBasis n z) := by
      rw [← hβz, weightToStdBasis_bettiCurve]; rfl
    let eK : {c : Fin (n * (n + 1)) → ℕ //
        TauCeti.IsKostantPartition P b (rootLatticeWeight n z) c} ≃ BarcFiber β :=
      { toFun := fun c ↦
          ⟨∑ I : Interval n, c.1 (intervalEquivPosRootsTypeA n I).1 • ({I} : Barcode n),
            by
              ext i
              have h := ((isKostantPartition_typeA_iff z c.1).mp c.2).2 i
              have h' : (bettiCurve (∑ I : Interval n,
                  c.1 (intervalEquivPosRootsTypeA n I).1 • ({I} : Barcode n)) i : ℤ) =
                  (β i : ℤ) := by rw [h, ← hβz]
              exact_mod_cast h'⟩
        invFun := fun B ↦
          ⟨fun k ↦ if hk : k ∈ TauCeti.posRoots P b then
              B.1.count ((intervalEquivPosRootsTypeA n).symm ⟨k, hk⟩) else 0,
            by
              rw [isKostantPartition_typeA_iff]
              refine ⟨fun k hk ↦ ?_, fun i ↦ ?_⟩
              · by_contra hnot
                rw [Function.mem_support] at hk
                have h0 : (if h : k ∈ TauCeti.posRoots P b then
                    B.1.count ((intervalEquivPosRootsTypeA n).symm ⟨k, h⟩) else 0) = 0 := by
                  split_ifs with h
                  · exact absurd h hnot
                  · rfl
                exact hk h0
              · have hB : (∑ I : Interval n,
                    (if hk : (intervalEquivPosRootsTypeA n I).1 ∈ TauCeti.posRoots P b then
                      B.1.count ((intervalEquivPosRootsTypeA n).symm
                        ⟨(intervalEquivPosRootsTypeA n I).1, hk⟩)
                    else 0) • ({I} : Barcode n)) = B.1 := by
                  ext J
                  simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
                  rw [Finset.sum_eq_single J]
                  · simp
                  · intro I _ hIJ; simp [Ne.symm hIJ]
                  · intro hJ; exact absurd (Finset.mem_univ J) hJ
                rw [hB, B.2]; exact congrFun hβz i⟩
        left_inv := fun c ↦ by
          apply Subtype.ext; funext k
          by_cases hk : k ∈ TauCeti.posRoots P b
          · simp only [hk, ↓reduceDIte, Multiset.count_sum', Multiset.count_nsmul,
              Multiset.count_singleton]
            rw [Finset.sum_eq_single ((intervalEquivPosRootsTypeA n).symm ⟨k, hk⟩)]
            · simp
            · intro I _ hI; simp [Ne.symm hI]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [hk, ↓reduceDIte]
            by_contra hne
            exact hk (((isKostantPartition_typeA_iff z c.1).mp c.2).1
              (Function.mem_support.mpr (Ne.symm hne)))
        right_inv := fun B ↦ by
          apply Subtype.ext; ext J
          simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
          rw [Finset.sum_eq_single J]
          · simp
          · intro I _ hIJ; simp [Ne.symm hIJ]
          · intro hJ; exact absurd (Finset.mem_univ J) hJ }
    rw [TauCeti.kostantPartition_def, Nat.card_congr eK, Nat.card_eq_fintype_card,
      Fintype.card_congr (barcFiberEquivMagicJugglingSeq β), hdiff,
      Fintype.card_congr (magicJugglingSeqFullEquivTruncated n
        (weightToStdBasis n z) (sum_weightToStdBasis n z))]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, z i < 0 := by push Not at hz; exact hz
    have hL0 : TauCeti.kostantPartition P b (rootLatticeWeight n z) = 0 := by
      rw [TauCeti.kostantPartition_eq_zero_iff]
      rintro ⟨c, hc⟩
      have h := ((isKostantPartition_typeA_iff z c).mp hc).2 i₀; omega
    have hR0 : Fintype.card
        (MagicJugglingSeq
          (stateOfFin n (fun i ↦ weightToStdBasis n z i.castSucc))
          (Finsupp.single 0 (∑ i : Fin n, weightToStdBasis n z i.castSucc))
          n) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun S ↦ ?_⟩
      have hnonneg := nonneg_of_nonempty_magicJugglingSeq_stdBasis n z
        ⟨(magicJugglingSeqFullEquivTruncated n
          (weightToStdBasis n z) (sum_weightToStdBasis n z)).symm S⟩ i₀
      omega
    rw [hL0, hR0]

/-- Corollary combining the juggling bijection with the type `A_n` Kostant partition theorem:
the cardinality of `BarcFiber β` equals the Kostant partition function at
`∑_{i=0}^{n-1} βᵢ αᵢ`. -/
theorem card_barcFiber_eq_kostantPartition_via_juggling {n : ℕ} (β : BettiCurve n) :
    Fintype.card (BarcFiber β) =
      TauCeti.kostantPartition
        (TauCeti.DynkinType.typeASimplyConnectedRootDatum n)
        (TauCeti.DynkinType.typeASimplyConnectedBase n)
        (rootLatticeWeight n (fun i ↦ (β i : ℤ))) := by
  have hst : bettiDiffState β =
      stateOfFin (n + 1) (weightToStdBasis n (fun i ↦ (β i : ℤ))) := by
    rw [weightToStdBasis_bettiCurve]; rfl
  rw [Fintype.card_congr (barcFiberEquivMagicJugglingSeq β), hst,
    Fintype.card_congr (magicJugglingSeqFullEquivTruncated n
      (weightToStdBasis n (fun i ↦ (β i : ℤ)))
      (sum_weightToStdBasis n (fun i ↦ (β i : ℤ)))),
    kostantPartition_eq_card_magicJugglingSeq]

end Papers.arxiv_2602_09011
