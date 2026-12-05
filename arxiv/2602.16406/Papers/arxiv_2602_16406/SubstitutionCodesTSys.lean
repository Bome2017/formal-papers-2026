module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_16406.Defs
public import Papers.arxiv_2602_16406.DeletionCodes
public import Papers.arxiv_2602_16406.SubstitutionCodes1
public import Papers.arxiv_2602_16406.SubstitutionCodesT
public import Papers.arxiv_2602_16406.VandermondeSchur

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Systematic $t$-$(1, \ldots, 1)$-Composite-Error Correcting Codes

Formalization of the second half of Section 6.3 (`Construction 6.2` and `Theorem 6.4`) of
*Bounds and Constructions of Codes for Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`),
verified under standard Lean axioms:
1. **Repaired systematic $t$-$(1, \ldots, 1)$-CECC encoder (`Construction 6.2`)**: codeword length
   `sysT1CECCLen`, syndrome block `phiTwoSBlock`, systematic encoder `phiTwoS` (replacing the
   erroneous check-position offset `jt` by `jk`), code `codePhiTwoS`, systematicity `phiTwoS_msg`,
   and injectivity `phiTwoS_injective`.
2. **Explicit systematic decoder and repaired `Theorem 6.4`**: explicit decoder `decPhiTwoS`
   implementing row-parity error detection, block-parity syndrome filtering, Vandermonde submatrix
   inversion over `ZMod p`, and single-substitution row decoding via `qarySingleSubDecode`; exact
   recovery theorem `decPhiTwoS_phiTwoS_eq_of_subError`, `IsTChannelSubCECC` soundness
   `isTChannelSubCECC_codePhiTwoS`, and exact redundancy `codeRedundancy_codePhiTwoS`
   ($t \lceil \log_{Q_{q,k}}(p) \rceil + 2k + tk$).
3. **Compiled-source discrepancies and counterexamples**:
   * `construction62_literalCheckPos_collision_and_gap`,
     `construction62_no_simultaneous_witness_2_4_3_2_7`, and
     `codePhiTwoSLiteral_not_subCECC_2_4_3_2_7`: for all $2 \le t < k$ and $\Delta \ge 1$, the
     literal check index $m + 2k + (j+1)\Delta + jt + i$ in `Construction 6.2` collides with the
     syndrome block $I_1$ and leaves trailing codeword positions unassigned; at
     $(q, k, m, t, p) = (2, 4, 3, 2, 7)$, no sequence satisfies both clauses simultaneously and
     sequential assignment fails `IsTChannelSubCECC (fun _ ↦ 1)` for every unassigned-tail fill.
   * `codeRedundancy_codePhiTwoS_ne_paperFormula_3_2_1_2_5`: for $q \ge 3$, the redundancy of
     `codePhiTwoS` uses base $Q_{q,k}$ rather than the hardcoded $Q_{2,k}$ written in `Theorem 6.4`
     (at $(q, k, m, t, p) = (3, 2, 1, 2, 5)$, true redundancy is $10 \ne 12$).

## Main declarations

* `sysT1CECCLen`, `phiTwoSSynVal`, `phiTwoSBlock`, `phiTwoS`, `codePhiTwoS`, `phiTwoS_msg`,
  `phiTwoS_injective`: repaired `Construction 6.2`.
* `decPhiTwoS`, `decPhiTwoS_phiTwoS_eq_of_subError`, `isTChannelSubCECC_codePhiTwoS`,
  `codeRedundancy_codePhiTwoS`, `codeRedundancy_codePhiTwoS_two`: explicit decoder and repaired
  `Theorem 6.4`.
* `sysT1LiteralBlock`, `sysT1LiteralCheckPos`, `construction62_literalCheckPos_collision_and_gap`,
  `phiTwoSLiteral`, `codePhiTwoSLiteral`, `construction62_no_simultaneous_witness_2_4_3_2_7`,
  `codePhiTwoSLiteral_not_subCECC_2_4_3_2_7`,
  `codeRedundancy_codePhiTwoS_ne_paperFormula_3_2_1_2_5`: Errata #3a and #3b.

## Source correspondence

* `main.tex`, Section 6.3 (`\label{construction_t1CECC}` and
  unlabelled `Theorem 6.4`, lines 1672–1737).

## Formalization notes

* **Erratum #3a (`arXiv:2602.16406v1`, Sec. 6.3, `Construction 6.2` line 1689 & proof line 1705)**:
  the block check index is written $m + 2k + (j + 1)\Delta + jt + i$ instead of
  $m + 2k + (j + 1)\Delta + jk + i = m + 2k + j(\Delta + k) + \Delta + i$. Whenever $2 \le t < k$
  and $\Delta \ge 1$, the $j = 1, i = k - t$ check index equals $m + 2k + 2\Delta + k \in I_1$,
  colliding with $I_1$ and leaving $(t - 1)(k - t) \ge 1$ positions at the end of $[1, n]$
  unassigned; at $(q, k, m, t, p) = (2, 4, 3, 2, 7)$, the literal equations are inconsistent and
  sequential overwrite fails `IsTChannelSubCECC (fun _ ↦ 1)`.
* **Erratum #3b (`arXiv:2602.16406v1`, Sec. 6.3, `Theorem 6.4` line 1698)**: the redundancy is
  stated as $t \lceil \log_{Q_{2,k}}(p) \rceil + 2k + tk$ with subscript $2$ instead of $q$; the
  true redundancy of $\mathcal{C}_2^S$ is $t \lceil \log_{Q_{q,k}}(p) \rceil + 2k + tk$ (at
  $(q, k, m, t, p) = (3, 2, 1, 2, 5)$, true redundancy is $10$ whereas the $Q_{2,k}$ formula gives
  $12$).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset
open scoped Matrix

/-! ### 1. Repaired systematic $t$-$(1, \ldots, 1)$-CECC encoder (`Construction 6.2`) -/

section Construction62

/-- Codeword length $n = m + 2k + t(\Delta + k)$ of the systematic $t$-$(1, \ldots, 1)$-CECC,
where $\Delta = \lceil \log_{Q_{q,k}}(p) \rceil = \mathrm{Nat.clog}\, Q_{q,k}\, p$. -/
def sysT1CECCLen (q k m t p : ℕ) : ℕ :=
  m + 2 * k + t * (Nat.clog (alphabetSize q k) p + k)

/-- Explicit formula for `sysT1CECCLen`. -/
theorem sysT1CECCLen_def (q k m t p : ℕ) :
    sysT1CECCLen q k m t p = m + 2 * k + t * (Nat.clog (alphabetSize q k) p + k) := rfl

/-- Power-weighted truncated-VT syndrome residue
$\sum_{s=1}^k s^j \overline{\mathrm{vt}(\mathbf{x}_s)} \bmod p \in [0, p)$ for block `j`. -/
def phiTwoSSynVal (q k m p : ℕ) (x : OrderedSeq q k m) (j : ℕ) : ℕ :=
  (∑ s : Fin k, ((s.val + 1 : ℕ) : ZMod p) ^ j * (overlineVT q m (seqRow x s) : ZMod p)).val

/-- Explicit formula for `phiTwoSSynVal`. -/
theorem phiTwoSSynVal_def (q k m p : ℕ) (x : OrderedSeq q k m) (j : ℕ) :
    phiTwoSSynVal q k m p x j =
      (∑ s : Fin k, ((s.val + 1 : ℕ) : ZMod p) ^ j *
        (overlineVT q m (seqRow x s) : ZMod p)).val := rfl

/-- Modulo-`p` cast of `phiTwoSSynVal` when `1 ≤ p`. -/
@[simp]
theorem phiTwoSSynVal_cast_zmod {q k m p : ℕ} (hp : 1 ≤ p) (x : OrderedSeq q k m) (j : ℕ) :
    (phiTwoSSynVal q k m p x j : ZMod p) =
      ∑ s : Fin k, ((s.val + 1 : ℕ) : ZMod p) ^ j * (overlineVT q m (seqRow x s) : ZMod p) := by
  have : NeZero p := ⟨by omega⟩; exact ZMod.natCast_zmod_val _

/-- Strict upper bound `phiTwoSSynVal < p` whenever `1 ≤ p`. -/
theorem phiTwoSSynVal_lt {q k m p : ℕ} (hp : 1 ≤ p) (x : OrderedSeq q k m) (j : ℕ) :
    phiTwoSSynVal q k m p x j < p := by
  have : NeZero p := ⟨by omega⟩; exact ZMod.val_lt _

/-- Base-$Q_{q,k}$ expansion block $\mathbf{c}|_{I_j} \in \Phi_{q,k}^\Delta$ encoding
`phiTwoSSynVal q k m p x j`. -/
noncomputable def phiTwoSBlock (q k m p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) (j : ℕ) :
    OrderedSeq q k (Nat.clog (alphabetSize q k) p) :=
  fun r ↦ (orderedLetterEquivFin q k (by omega)).symm
    (expanSeq (alphabetSize q k) (Nat.clog (alphabetSize q k) p)
      (alphabetSize_pos (by omega)) (phiTwoSSynVal q k m p x j) r)

/-- Explicit formula for `phiTwoSBlock`. -/
theorem phiTwoSBlock_def (q k m p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) (j : ℕ) :
    phiTwoSBlock q k m p hq x j = fun r ↦ (orderedLetterEquivFin q k (by omega)).symm
      (expanSeq (alphabetSize q k) (Nat.clog (alphabetSize q k) p)
        (alphabetSize_pos (by omega)) (phiTwoSSynVal q k m p x j) r) := rfl

/-- Coordinate evaluation of `phiTwoSBlock`. -/
@[simp]
theorem phiTwoSBlock_apply (q k m p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) (j : ℕ)
    (r : Fin (Nat.clog (alphabetSize q k) p)) :
    phiTwoSBlock q k m p hq x j r = (orderedLetterEquivFin q k (by omega)).symm
      (expanSeq (alphabetSize q k) (Nat.clog (alphabetSize q k) p)
        (alphabetSize_pos (by omega)) (phiTwoSSynVal q k m p x j) r) := rfl

/-- Message coordinate bound `u < sysT1CECCLen`. -/
theorem sysT1_msg_lt {q k m t p : ℕ} (u : Fin m) : u.val < sysT1CECCLen q k m t p := by
  have := u.isLt; rw [sysT1CECCLen_def]; omega

/-- First row-sum parity coordinate bound `m + 2i < sysT1CECCLen`. -/
theorem sysT1_par0_lt {q k m t p : ℕ} (i : Fin k) : m + 2 * i.val < sysT1CECCLen q k m t p := by
  have := i.isLt; rw [sysT1CECCLen_def]; omega

/-- Second row-sum parity coordinate bound `m + 2i + 1 < sysT1CECCLen`. -/
theorem sysT1_par1_lt {q k m t p : ℕ} (i : Fin k) :
    m + 2 * i.val + 1 < sysT1CECCLen q k m t p := by
  have := i.isLt; rw [sysT1CECCLen_def]; omega

/-- Syndrome-block coordinate bound `m + 2k + j(Δ + k) + r < sysT1CECCLen`. -/
theorem sysT1_block_lt {q k m t p : ℕ} (j : Fin t) (r : Fin (Nat.clog (alphabetSize q k) p)) :
    m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) + r.val <
      sysT1CECCLen q k m t p := by
  have := Nat.mul_le_mul_right (Nat.clog (alphabetSize q k) p + k) j.isLt
  have := r.isLt; rw [Nat.succ_mul] at *; rw [sysT1CECCLen_def]; omega

/-- Block check coordinate bound `m + 2k + j(Δ + k) + Δ + i < sysT1CECCLen`. -/
theorem sysT1_check_lt {q k m t p : ℕ} (j : Fin t) (i : Fin k) :
    m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) +
      Nat.clog (alphabetSize q k) p + i.val < sysT1CECCLen q k m t p := by
  have := Nat.mul_le_mul_right (Nat.clog (alphabetSize q k) p + k) j.isLt
  have := i.isLt; rw [Nat.succ_mul] at *; rw [sysT1CECCLen_def]; omega

/-- Repaired systematic encoding map $\varphi_2^S : \Phi_{q,k}^m \to \Phi_{q,k}^n$ placing the
message in $[0, m)$, duplicated row-sum parities in $[m, m + 2k)$, and $t$ blocks of length
$\Delta + k$ consisting of `phiTwoSBlock` followed by its $k$ row-sum check columns. -/
noncomputable def phiTwoS (q k m t p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) :
    OrderedSeq q k (sysT1CECCLen q k m t p) :=
  have : NeZero q := ⟨by omega⟩
  let Δ := Nat.clog (alphabetSize q k) p
  fun col ↦
    if h1 : col.val < m then x ⟨col.val, h1⟩
    else if h2 : col.val < m + 2 * k then
      constLetter q k
        ⟨(finSum (seqRow x ⟨(col.val - m) / 2, by omega⟩) : ZMod q).val, ZMod.val_lt _⟩
    else
      have hpos_len : 0 < Δ + k := by
        by_contra h0; have hcol : col.val < m + 2 * k + t * (Δ + k) := col.isLt
        rw [show Δ + k = 0 by omega, mul_zero] at hcol; omega
      let off := col.val - (m + 2 * k)
      if hpos : off % (Δ + k) < Δ then phiTwoSBlock q k m p hq x (off / (Δ + k)) ⟨_, hpos⟩
      else
        have : off % (Δ + k) < Δ + k := Nat.mod_lt _ hpos_len
        constLetter q k
          ⟨(finSum (seqRow (phiTwoSBlock q k m p hq x (off / (Δ + k)))
            ⟨off % (Δ + k) - Δ, by omega⟩) : ZMod q).val, ZMod.val_lt _⟩

/-- Explicit formula for `phiTwoS`. -/
theorem phiTwoS_def (q k m t p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) :
    phiTwoS q k m t p hq x =
      have : NeZero q := ⟨by omega⟩
      let Δ := Nat.clog (alphabetSize q k) p
      fun col : Fin (sysT1CECCLen q k m t p) ↦
        if h1 : col.val < m then x ⟨col.val, h1⟩
        else if h2 : col.val < m + 2 * k then
          constLetter q k
            ⟨(finSum (seqRow x ⟨(col.val - m) / 2, by omega⟩) : ZMod q).val, ZMod.val_lt _⟩
        else
          have hpos_len : 0 < Δ + k := by
            by_contra h0; have hcol : col.val < m + 2 * k + t * (Δ + k) := col.isLt
            rw [show Δ + k = 0 by omega, mul_zero] at hcol; omega
          let off := col.val - (m + 2 * k)
          if hpos : off % (Δ + k) < Δ then phiTwoSBlock q k m p hq x (off / (Δ + k)) ⟨_, hpos⟩
          else
            have : off % (Δ + k) < Δ + k := Nat.mod_lt _ hpos_len
            constLetter q k
              ⟨(finSum (seqRow (phiTwoSBlock q k m p hq x (off / (Δ + k)))
                ⟨off % (Δ + k) - Δ, by omega⟩) : ZMod q).val, ZMod.val_lt _⟩ := rfl

/-- Repaired systematic $t$-$(1, \ldots, 1)$-CECC $\mathcal{C}_2^S = \mathrm{im}(\varphi_2^S)$. -/
noncomputable def codePhiTwoS (q k m t p : ℕ) (hq : 2 ≤ q) :
    Finset (OrderedSeq q k (sysT1CECCLen q k m t p)) :=
  Finset.univ.image (phiTwoS q k m t p hq)

/-- Explicit formula for `codePhiTwoS`. -/
theorem codePhiTwoS_def (q k m t p : ℕ) (hq : 2 ≤ q) :
    codePhiTwoS q k m t p hq = Finset.univ.image (phiTwoS q k m t p hq) := rfl

/-- Membership characterization for `codePhiTwoS`. -/
@[simp]
theorem mem_codePhiTwoS_iff {q k m t p : ℕ} (hq : 2 ≤ q)
    {c : OrderedSeq q k (sysT1CECCLen q k m t p)} :
    c ∈ codePhiTwoS q k m t p hq ↔ ∃ x : OrderedSeq q k m, phiTwoS q k m t p hq x = c := by
  simp [codePhiTwoS]

/-- Systematicity of `phiTwoS` on the message prefix $[0, m)$. -/
@[simp]
theorem phiTwoS_msg (q k m t p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) (u : Fin m) :
    phiTwoS q k m t p hq x ⟨u.val, sysT1_msg_lt u⟩ = x u := by
  simp [phiTwoS, u.isLt]

/-- First copy of the $i$-th message row-sum parity column at $m + 2i$. -/
@[simp]
theorem phiTwoS_par0 (q k m t p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) (i : Fin k) :
    phiTwoS q k m t p hq x ⟨m + 2 * i.val, sysT1_par0_lt i⟩ =
      have : NeZero q := ⟨by omega⟩
      constLetter q k ⟨(finSum (seqRow x i) : ZMod q).val, ZMod.val_lt _⟩ := by
  have h1 : ¬ m + 2 * i.val < m := by omega
  have h2 : m + 2 * i.val < m + 2 * k := by have := i.isLt; omega
  have hi : (⟨(m + 2 * i.val - m) / 2, by have := i.isLt; omega⟩ : Fin k) = i :=
    Fin.ext (show (m + 2 * i.val - m) / 2 = i.val by omega)
  simp only [phiTwoS, h1, h2, ↓reduceDIte, hi]

/-- Second copy of the $i$-th message row-sum parity column at $m + 2i + 1$. -/
@[simp]
theorem phiTwoS_par1 (q k m t p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) (i : Fin k) :
    phiTwoS q k m t p hq x ⟨m + 2 * i.val + 1, sysT1_par1_lt i⟩ =
      have : NeZero q := ⟨by omega⟩
      constLetter q k ⟨(finSum (seqRow x i) : ZMod q).val, ZMod.val_lt _⟩ := by
  have h1 : ¬ m + 2 * i.val + 1 < m := by omega
  have h2 : m + 2 * i.val + 1 < m + 2 * k := by have := i.isLt; omega
  have hi : (⟨(m + 2 * i.val + 1 - m) / 2, by have := i.isLt; omega⟩ : Fin k) = i :=
    Fin.ext (show (m + 2 * i.val + 1 - m) / 2 = i.val by omega)
  simp only [phiTwoS, h1, h2, ↓reduceDIte, hi]

/-- Syndrome expansion entries of `phiTwoS` on block $I_j$. -/
@[simp]
theorem phiTwoS_block (q k m t p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m) (j : Fin t)
    (r : Fin (Nat.clog (alphabetSize q k) p)) :
    phiTwoS q k m t p hq x
        ⟨m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) + r.val, sysT1_block_lt j r⟩ =
      phiTwoSBlock q k m p hq x j.val r := by
  have hr : r.val < Nat.clog (alphabetSize q k) p := r.isLt
  have h1 : ¬ m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) + r.val < m := by omega
  have h2 : ¬ m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) + r.val < m + 2 * k := by
    omega
  have hsub : m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) + r.val - (m + 2 * k) =
      r.val + j.val * (Nat.clog (alphabetSize q k) p + k) := by omega
  have hdiv : (r.val + j.val * (Nat.clog (alphabetSize q k) p + k)) /
      (Nat.clog (alphabetSize q k) p + k) = j.val := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (r.val + j.val * (Nat.clog (alphabetSize q k) p + k)) %
      (Nat.clog (alphabetSize q k) p + k) = r.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [phiTwoS, h1, h2, ↓reduceDIte, hsub, hdiv, hmod, hr]

/-- Block check column of `phiTwoS` at $m + 2k + j(\Delta + k) + \Delta + i$. -/
@[simp]
theorem phiTwoS_blockCheck (q k m t p : ℕ) (hq : 2 ≤ q) (x : OrderedSeq q k m)
    (j : Fin t) (i : Fin k) :
    phiTwoS q k m t p hq x
        ⟨m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) +
          Nat.clog (alphabetSize q k) p + i.val, sysT1_check_lt j i⟩ =
      have : NeZero q := ⟨by omega⟩
      constLetter q k
        ⟨(finSum (seqRow (phiTwoSBlock q k m p hq x j.val) i) : ZMod q).val, ZMod.val_lt _⟩ := by
  have hi : i.val < k := i.isLt
  have h1 : ¬ m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) +
      Nat.clog (alphabetSize q k) p + i.val < m := by omega
  have h2 : ¬ m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) +
      Nat.clog (alphabetSize q k) p + i.val < m + 2 * k := by omega
  have hsub : m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) +
      Nat.clog (alphabetSize q k) p + i.val - (m + 2 * k) =
      (Nat.clog (alphabetSize q k) p + i.val) +
        j.val * (Nat.clog (alphabetSize q k) p + k) := by omega
  have hdiv : ((Nat.clog (alphabetSize q k) p + i.val) +
      j.val * (Nat.clog (alphabetSize q k) p + k)) /
      (Nat.clog (alphabetSize q k) p + k) = j.val := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : ((Nat.clog (alphabetSize q k) p + i.val) +
      j.val * (Nat.clog (alphabetSize q k) p + k)) %
      (Nat.clog (alphabetSize q k) p + k) = Nat.clog (alphabetSize q k) p + i.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hnot : ¬ Nat.clog (alphabetSize q k) p + i.val < Nat.clog (alphabetSize q k) p := by omega
  have hi_eq : (⟨Nat.clog (alphabetSize q k) p + i.val - Nat.clog (alphabetSize q k) p,
      by omega⟩ : Fin k) = i :=
    Fin.ext (show Nat.clog (alphabetSize q k) p + i.val - Nat.clog (alphabetSize q k) p = i.val
      by omega)
  simp only [phiTwoS, h1, h2, ↓reduceDIte, hsub, hdiv, hmod, hnot, hi_eq]

/-- Injectivity of the systematic encoder `phiTwoS`. -/
theorem phiTwoS_injective {q k m t p : ℕ} (hq : 2 ≤ q) :
    Function.Injective (phiTwoS q k m t p hq) := fun _ _ heq ↦ funext fun u ↦ by
  have hcol := congrFun heq ⟨u.val, sysT1_msg_lt u⟩; rwa [phiTwoS_msg, phiTwoS_msg] at hcol

end Construction62

/-! ### 2. Explicit systematic decoder `decPhiTwoS` and repaired `Theorem 6.4` -/

section Theorem64

/-- Detected set of corrupted message rows for a received channel matrix `y`: rows whose message
prefix sum modulo `q` disagrees with both parity columns at `m + 2i` and `m + 2i + 1`. -/
def decPhiTwoSErrRows {q k m t p : ℕ}
    (y : Fin k → Fin (sysT1CECCLen q k m t p) → Fin q) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦
    (finSum (fun u : Fin m ↦ y i ⟨u.val, sysT1_msg_lt u⟩) : ZMod q) ≠
      ((y i ⟨m + 2 * i.val, sysT1_par0_lt i⟩).val : ZMod q) ∧
    (finSum (fun u : Fin m ↦ y i ⟨u.val, sysT1_msg_lt u⟩) : ZMod q) ≠
      ((y i ⟨m + 2 * i.val + 1, sysT1_par1_lt i⟩).val : ZMod q)

/-- Syndrome blocks $j \in \mathrm{Fin}\, t$ whose row-sum checks hold on all message-error-free
rows $i \notin \mathrm{decPhiTwoSErrRows}\, y$. -/
def decPhiTwoSGoodBlocks {q k m t p : ℕ}
    (y : Fin k → Fin (sysT1CECCLen q k m t p) → Fin q) : Finset (Fin t) :=
  let I := decPhiTwoSErrRows y
  Finset.univ.filter fun j : Fin t ↦
    ∀ i : Fin k, i ∉ I →
      (finSum (fun r : Fin (Nat.clog (alphabetSize q k) p) ↦
        y i ⟨m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) + r.val,
          sysT1_block_lt j r⟩) : ZMod q) =
      ((y i ⟨m + 2 * k + j.val * (Nat.clog (alphabetSize q k) p + k) +
        Nat.clog (alphabetSize q k) p + i.val, sysT1_check_lt j i⟩).val : ZMod q)

/-- Decoded modulo-`p` syndrome extracted from block `j` of channel matrix `y`. -/
noncomputable def decPhiTwoSBlockSyn {q k m t p : ℕ} (hq : 2 ≤ q)
    (y : Fin k → Fin (sysT1CECCLen q k m t p) → Fin q) (j : Fin t) : ZMod p :=
  let Q := alphabetSize q k
  let Δ := Nat.clog Q p
  let blkSeq : OrderedSeq q k Δ := seqFromRows (by omega) fun i r ↦
    y i ⟨m + 2 * k + j.val * (Δ + k) + r.val, sysT1_block_lt j r⟩
  (expanDecode Q Δ (fun r ↦ orderedLetterEquivFin q k (by omega) (blkSeq r)) : ZMod p)

/-- Explicit systematic decoder for `codePhiTwoS` following the proof of `Theorem 6.4`:
1. Detect the set $I$ of message rows differing from both parity copies at $m + 2i, m + 2i + 1$.
2. Filter the syndrome blocks $I_j$ passing all row-sum checks on $[k] \setminus I$, and select the
   first $s = |I|$ good blocks $j_1 < \cdots < j_s$.
3. Invert `subVandermondeMatrix (ZMod p) jOrd iOrd` to recover
   $\overline{\mathrm{vt}(\mathbf{x}_i)}$ for $i \in I$, then apply `qarySingleSubDecode`
   row-by-row. -/
noncomputable def decPhiTwoS (q k m t p : ℕ) (hq : 2 ≤ q)
    (y : Fin k → Fin (sysT1CECCLen q k m t p) → Fin q) : OrderedSeq q k m :=
  let I := decPhiTwoSErrRows y
  let s := I.card
  let J := decPhiTwoSGoodBlocks y
  let yMsg : Fin k → Fin m → Fin q := fun i u ↦ y i ⟨u.val, sysT1_msg_lt u⟩
  if hs : 1 ≤ s ∧ s ≤ J.card then
    let takeS : Fin s ↪o Fin J.card :=
      ⟨⟨fun l ↦ ⟨l.val, lt_of_lt_of_le l.isLt hs.2⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩,
        Iff.rfl⟩
    let jOrd : Fin s ↪o Fin t := takeS.trans (J.orderEmbOfFin rfl)
    let iOrd : Fin s ↪o Fin k := I.orderEmbOfFin rfl
    let rhs : Fin s → ZMod p := fun l ↦
      decPhiTwoSBlockSyn hq y (jOrd l) -
        ∑ i ∈ Finset.univ \ I,
          ((i.val + 1 : ℕ) : ZMod p) ^ (jOrd l).val * (overlineVT q m (yMsg i) : ZMod p)
    let sol : Fin s → ZMod p := (subVandermondeMatrix (ZMod p) jOrd iOrd)⁻¹.mulVec rhs
    seqFromRows (by omega) fun i ↦
      if hi : i ∈ I then
        qarySingleSubDecode q m ((y i ⟨m + 2 * i.val, sysT1_par0_lt i⟩).val : ZMod q)
          ((sol ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val : ZMod (2 * m * (q - 1))) (yMsg i)
      else yMsg i
  else seqFromRows (by omega) yMsg

private lemma unique_err_col_of_hammingDist_le_one {α : Type*} [DecidableEq α] {n : ℕ}
    {f g : Fin n → α} (hd : hammingDist f g ≤ 1) {c₁ c₂ : Fin n}
    (h1 : f c₁ ≠ g c₁) (h2 : f c₂ ≠ g c₂) : c₁ = c₂ :=
  Finset.card_le_one.mp hd c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h1⟩)
    c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, h2⟩)

private lemma image_orderEmbOfFin_eq_self {α : Type*} [LinearOrder α] (S : Finset α) :
    Finset.univ.image (S.orderEmbOfFin rfl) = S := by
  ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Finset.orderEmbOfFin_mem S rfl u,
    fun ha ↦ ⟨(S.orderIsoOfFin rfl).symm ⟨a, ha⟩,
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)⟩⟩

/-- Exact systematic decoding guarantee: `decPhiTwoS` recovers every message `x` from any channel
matrix `y` suffering at most `1` substitution in each of at most `t` rows. -/
theorem decPhiTwoS_phiTwoS_eq_of_subError {q k m t p : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (htk : t ≤ k) (hp : p.Prime) (hpm : max (2 * m * (q - 1)) (subvanBound k t) < p)
    (x : OrderedSeq q k m) (y : Fin k → Fin (sysT1CECCLen q k m t p) → Fin q)
    (hcard : (Finset.univ.filter fun i : Fin k ↦
      seqRow (phiTwoS q k m t p hq x) i ≠ y i).card ≤ t)
    (hd : ∀ i : Fin k, hammingDist (seqRow (phiTwoS q k m t p hq x) i) (y i) ≤ 1) :
    decPhiTwoS q k m t p hq y = x := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact funext fun u ↦ Fin.elim0 u
  have : NeZero q := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have hk1 : 1 ≤ k := by omega
  have h2m_lt : 2 * m * (q - 1) < p := lt_of_le_of_lt (le_max_left _ _) hpm
  have hpf : subvanBound k t < p := lt_of_le_of_lt (le_max_right _ _) hpm
  set Δ := Nat.clog (alphabetSize q k) p
  let yMsg : Fin k → Fin m → Fin q := fun i u ↦ y i ⟨u.val, sysT1_msg_lt u⟩
  let yBlk : Fin t → Fin k → Fin Δ → Fin q := fun j i r ↦
    y i ⟨m + 2 * k + j.val * (Δ + k) + r.val, sysT1_block_lt j r⟩
  let c := phiTwoS q k m t p hq x
  set I := decPhiTwoSErrRows y
  set J := decPhiTwoSGoodBlocks y
  -- Step 1: Characterize `I = decPhiTwoSErrRows y` and row behavior on `[m, n)`.
  have hc_msg : ∀ (i : Fin k) (u : Fin m), seqRow c i ⟨u.val, sysT1_msg_lt u⟩ = seqRow x i u :=
    fun i u ↦ by dsimp only [c]; rw [seqRow_apply, phiTwoS_msg, seqRow_apply]
  have hc_par0 : ∀ i : Fin k, ((seqRow c i ⟨m + 2 * i.val, sysT1_par0_lt i⟩).val : ZMod q) =
      (finSum (seqRow x i) : ZMod q) := fun i ↦ by
    dsimp only [c]; rw [seqRow_apply, phiTwoS_par0, constLetter_vec, ZMod.natCast_zmod_val]
  have hc_par1 : ∀ i : Fin k, ((seqRow c i ⟨m + 2 * i.val + 1, sysT1_par1_lt i⟩).val : ZMod q) =
      (finSum (seqRow x i) : ZMod q) := fun i ↦ by
    dsimp only [c]; rw [seqRow_apply, phiTwoS_par1, constLetter_vec, ZMod.natCast_zmod_val]
  have hc_blk : ∀ (j : Fin t) (i : Fin k) (r : Fin Δ),
      seqRow c i ⟨m + 2 * k + j.val * (Δ + k) + r.val, sysT1_block_lt j r⟩ =
        seqRow (phiTwoSBlock q k m p hq x j.val) i r :=
    fun j i r ↦ by dsimp only [c]; rw [seqRow_apply, phiTwoS_block, seqRow_apply]
  have hc_chk : ∀ (j : Fin t) (i : Fin k),
      ((seqRow c i ⟨m + 2 * k + j.val * (Δ + k) + Δ + i.val, sysT1_check_lt j i⟩).val : ZMod q) =
        (finSum (seqRow (phiTwoSBlock q k m p hq x j.val) i) : ZMod q) := fun j i ↦ by
    dsimp only [c]; rw [seqRow_apply, phiTwoS_blockCheck, constLetter_vec, ZMod.natCast_zmod_val]
  have hhd_msg : ∀ i : Fin k, hammingDist (seqRow x i) (yMsg i) ≤ 1 := fun i ↦
    Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ Fin.ext <| Fin.mk.inj <|
      unique_err_col_of_hammingDist_le_one (hd i)
        (by rw [hc_msg]; exact (Finset.mem_filter.mp hu₁).2)
        (by rw [hc_msg]; exact (Finset.mem_filter.mp hu₂).2)
  have htail_of_msg_err : ∀ {i : Fin k}, seqRow x i ≠ yMsg i →
      ∀ col : Fin (sysT1CECCLen q k m t p), m ≤ col.val → y i col = seqRow c i col := by
    intro i hne col hge
    obtain ⟨u₀, hu₀⟩ : ∃ u : Fin m, seqRow x i u ≠ yMsg i u := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    by_contra hcol_ne
    have := Fin.mk.inj <| unique_err_col_of_hammingDist_le_one (hd i)
      (by rwa [hc_msg]) (Ne.symm hcol_ne)
    have := u₀.isLt; omega
  have hmem_I_iff : ∀ i : Fin k, i ∈ I ↔ seqRow x i ≠ yMsg i := by
    intro i
    simp only [I, decPhiTwoSErrRows, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne0, hne1⟩ h_eq
      dsimp only [yMsg] at h_eq; rw [← h_eq] at hne0 hne1
      have : m + 2 * i.val = m + 2 * i.val + 1 := Fin.mk.inj <|
        unique_err_col_of_hammingDist_le_one (hd i)
          (fun h ↦ by apply hne0; rw [← h, hc_par0])
          (fun h ↦ by apply hne1; rw [← h, hc_par1])
      omega
    · intro hne
      have hd1 : hammingDist (seqRow x i) (yMsg i) = 1 := by
        have := Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp hne); have := hhd_msg i; omega
      have hsum_ne : (finSum (yMsg i) : ZMod q) ≠ (finSum (seqRow x i) : ZMod q) := fun hs ↦
        hammingDist_ne_one_of_finSum_zmod_eq (by omega) hs.symm hd1
      have ht0 := htail_of_msg_err hne ⟨m + 2 * i.val, sysT1_par0_lt i⟩ (Nat.le_add_right m _)
      have ht1 := htail_of_msg_err hne ⟨m + 2 * i.val + 1, sysT1_par1_lt i⟩
        (Nat.le_trans (Nat.le_add_right m _) (Nat.le_succ _))
      exact ⟨by rwa [ht0, hc_par0], by rwa [ht1, hc_par1]⟩
  -- Step 2: Good blocks `J` have exact syndromes and cardinality `≥ I.card`.
  have hgood_blk : ∀ j ∈ J, ∀ i : Fin k,
      yBlk j i = seqRow (phiTwoSBlock q k m p hq x j.val) i := by
    intro j hj i
    by_cases hi : i ∈ I
    · funext r; dsimp only [yBlk]
      rw [htail_of_msg_err ((hmem_I_iff i).mp hi) _ (by dsimp; omega), hc_blk]
    · have hj_eq := (Finset.mem_filter.mp hj).2 i hi
      by_contra hne
      obtain ⟨r₀, hr₀⟩ : ∃ r : Fin Δ,
          seqRow (phiTwoSBlock q k m p hq x j.val) i r ≠ yBlk j i r := by
        by_contra hall; push Not at hall; exact hne (funext hall).symm
      have hhd_blk : hammingDist (seqRow (phiTwoSBlock q k m p hq x j.val) i) (yBlk j i) = 1 := by
        have hle : hammingDist (seqRow (phiTwoSBlock q k m p hq x j.val) i) (yBlk j i) ≤ 1 :=
          Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ by
            have := Fin.mk.inj <| unique_err_col_of_hammingDist_le_one (hd i)
              (by rw [hc_blk]; exact (Finset.mem_filter.mp hr₁).2)
              (by rw [hc_blk]; exact (Finset.mem_filter.mp hr₂).2)
            exact Fin.ext (by omega)
        have := Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp (Ne.symm hne)); omega
      have hchk_eq : y i ⟨m + 2 * k + j.val * (Δ + k) + Δ + i.val, sysT1_check_lt j i⟩ =
          seqRow c i ⟨m + 2 * k + j.val * (Δ + k) + Δ + i.val, sysT1_check_lt j i⟩ := by
        by_contra hchk_ne
        have := Fin.mk.inj <| unique_err_col_of_hammingDist_le_one (hd i)
          (by rwa [hc_blk]) (Ne.symm hchk_ne)
        have := r₀.isLt; omega
      rw [hchk_eq, hc_chk] at hj_eq
      exact hammingDist_ne_one_of_finSum_zmod_eq (by omega) hj_eq.symm hhd_blk
  have hgood_syn : ∀ j ∈ J, decPhiTwoSBlockSyn hq y j =
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val *
        (overlineVT q m (seqRow x i) : ZMod p) := by
    intro j hj
    dsimp only [decPhiTwoSBlockSyn]
    rw [show (fun i r ↦ y i ⟨m + 2 * k + j.val * (Δ + k) + r.val, sysT1_block_lt j r⟩) =
        seqRow (phiTwoSBlock q k m p hq x j.val) from funext (hgood_blk j hj), seqFromRows_seqRow]
    have hexp : (fun r : Fin Δ ↦ orderedLetterEquivFin q k (by omega)
        (phiTwoSBlock q k m p hq x j.val r)) =
        expanSeq (alphabetSize q k) Δ (alphabetSize_pos (by omega))
          (phiTwoSSynVal q k m p x j.val) :=
      funext fun r ↦ by rw [phiTwoSBlock_apply, Equiv.apply_symm_apply]
    have hv_lt : phiTwoSSynVal q k m p x j.val < alphabetSize q k ^ Δ :=
      lt_of_lt_of_le (phiTwoSSynVal_lt hp.pos x j.val)
        (Nat.le_pow_clog (two_le_alphabetSize_of_ge hq hk1) p)
    rw [hexp, expanDecode_expanSeq (alphabetSize_pos (by omega)) _ _ hv_lt,
      phiTwoSSynVal_cast_zmod hp.pos]
  set Serr := Finset.univ.filter fun i : Fin k ↦ seqRow c i ≠ y i
  have hI_sub_Serr : I ⊆ Serr := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hceq ↦ (hmem_I_iff i).mp hi
      (funext fun u ↦ by dsimp only [yMsg]; rw [← hc_msg, hceq])⟩
  have hI_le_J : I.card ≤ J.card := by
    let badRowBlocks (i : Fin k) : Finset (Fin t) := Finset.univ.filter fun j : Fin t ↦
      (finSum (yBlk j i) : ZMod q) ≠
        ((y i ⟨m + 2 * k + j.val * (Δ + k) + Δ + i.val, sysT1_check_lt j i⟩).val : ZMod q)
    have hbad_exists_col : ∀ (i : Fin k) (j : Fin t), j ∈ badRowBlocks i →
        ∃ col : Fin (sysT1CECCLen q k m t p), seqRow c i col ≠ y i col ∧
          (col.val - (m + 2 * k)) / (Δ + k) = j.val := by
      intro i j hj
      have hj_ne := (Finset.mem_filter.mp hj).2
      by_cases hblk : ∀ r : Fin Δ, yBlk j i r = seqRow (phiTwoSBlock q k m p hq x j.val) i r
      · refine ⟨⟨m + 2 * k + j.val * (Δ + k) + Δ + i.val, sysT1_check_lt j i⟩,
          fun hchk_eq ↦ hj_ne (by rw [funext hblk, ← hchk_eq, hc_chk]), ?_⟩
        have hsub : m + 2 * k + j.val * (Δ + k) + Δ + i.val - (m + 2 * k) =
            (Δ + i.val) + j.val * (Δ + k) := by omega
        dsimp only; rw [hsub, Nat.add_mul_div_right _ _ (by have := i.isLt; omega),
          Nat.div_eq_of_lt (by have := i.isLt; omega), zero_add]
      · push Not at hblk; obtain ⟨r₀, hr₀⟩ := hblk
        refine ⟨⟨m + 2 * k + j.val * (Δ + k) + r₀.val, sysT1_block_lt j r₀⟩,
          by rw [hc_blk]; exact Ne.symm hr₀, ?_⟩
        have hsub : m + 2 * k + j.val * (Δ + k) + r₀.val - (m + 2 * k) =
            r₀.val + j.val * (Δ + k) := by omega
        dsimp only; rw [hsub, Nat.add_mul_div_right _ _ (by have := r₀.isLt; omega),
          Nat.div_eq_of_lt (by have := r₀.isLt; omega), zero_add]
    have hbad_le_one : ∀ i : Fin k, (badRowBlocks i).card ≤ 1 := fun i ↦
      Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
        obtain ⟨c₁, hc₁, hd₁⟩ := hbad_exists_col i j₁ hj₁
        obtain ⟨c₂, hc₂, hd₂⟩ := hbad_exists_col i j₂ hj₂
        exact Fin.ext (hd₁.symm.trans ((unique_err_col_of_hammingDist_le_one (hd i) hc₁ hc₂) ▸ hd₂))
    have hcomp_sub : Finset.univ \ J ⊆ (Serr \ I).biUnion badRowBlocks := fun j hj ↦ by
      have hnotJ := (Finset.mem_sdiff.mp hj).2
      simp only [J, decPhiTwoSGoodBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
        not_forall] at hnotJ
      rcases hnotJ with ⟨i, hi_notI, hj_ne⟩
      have hj_bad : j ∈ badRowBlocks i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩
      obtain ⟨col, hcol_ne, _⟩ := hbad_exists_col i j hj_bad
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hcol_ne (congrFun h col)⟩, hi_notI⟩,
        hj_bad⟩
    have hcomp_le : (Finset.univ \ J).card ≤ (Serr \ I).card :=
      (Finset.card_le_card hcomp_sub).trans <| Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun i _ ↦ hbad_le_one i).trans (by simp)
    have := Finset.card_sdiff_of_subset hI_sub_Serr
    have := Finset.card_sdiff_of_subset (Finset.subset_univ J)
    have : J.card ≤ t := (Finset.card_le_univ J).trans_eq (Fintype.card_fin t)
    have : I.card ≤ Serr.card := Finset.card_le_card hI_sub_Serr
    simp only [Finset.card_univ, Fintype.card_fin] at *; omega
  -- Step 3: Split on `I.card = 0` vs `1 ≤ I.card`, invert Vandermonde, and decode rows.
  by_cases hI0 : I.card = 0
  · have hnot : ¬ (1 ≤ (decPhiTwoSErrRows y).card ∧
        (decPhiTwoSErrRows y).card ≤ (decPhiTwoSGoodBlocks y).card) := by
      change ¬ (1 ≤ I.card ∧ I.card ≤ J.card); omega
    have hrows : yMsg = seqRow x := funext fun i ↦
      (not_ne_iff.mp ((hmem_I_iff i).not.mp
        (by rw [Finset.card_eq_zero.mp hI0]; exact Finset.notMem_empty i))).symm
    rw [show decPhiTwoS q k m t p hq y = seqFromRows (by omega) yMsg by
      simp only [decPhiTwoS, hnot, ↓reduceDIte]; rfl, hrows, seqFromRows_seqRow]
  · have hs1 : 1 ≤ I.card := Nat.pos_of_ne_zero hI0
    have hs_cond : 1 ≤ I.card ∧ I.card ≤ J.card := ⟨hs1, hI_le_J⟩
    have hst : I.card ≤ t := (Finset.card_le_card hI_sub_Serr).trans hcard
    set s := I.card
    let takeS : Fin s ↪o Fin J.card :=
      ⟨⟨fun l ↦ ⟨l.val, lt_of_lt_of_le l.isLt hs_cond.2⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, Iff.rfl⟩
    let jOrd : Fin s ↪o Fin t := takeS.trans (J.orderEmbOfFin rfl)
    let iOrd : Fin s ↪o Fin k := I.orderEmbOfFin rfl
    let rhs : Fin s → ZMod p := fun l ↦
      decPhiTwoSBlockSyn hq y (jOrd l) -
        ∑ i ∈ Finset.univ \ I,
          ((i.val + 1 : ℕ) : ZMod p) ^ (jOrd l).val * (overlineVT q m (yMsg i) : ZMod p)
    let M : Matrix (Fin s) (Fin s) (ZMod p) := subVandermondeMatrix (ZMod p) jOrd iOrd
    let uTrue : Fin s → ZMod p := fun r ↦ (overlineVT q m (seqRow x (iOrd r)) : ZMod p)
    have hMu : M.mulVec uTrue = rhs := by
      ext l
      dsimp only [rhs]
      rw [hgood_syn (jOrd l) (Finset.orderEmbOfFin_mem J rfl (takeS l)),
        ← Finset.sum_sdiff (Finset.subset_univ I)]
      have hout_eq :
          (∑ i ∈ Finset.univ \ I,
            ((i.val + 1 : ℕ) : ZMod p) ^ (jOrd l).val * (overlineVT q m (seqRow x i) : ZMod p)) =
          ∑ i ∈ Finset.univ \ I,
            ((i.val + 1 : ℕ) : ZMod p) ^ (jOrd l).val * (overlineVT q m (yMsg i) : ZMod p) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [not_ne_iff.mp ((hmem_I_iff i).not.mp (Finset.mem_sdiff.mp hi).2)]
      rw [hout_eq, add_sub_cancel_left, ← image_orderEmbOfFin_eq_self I,
        Finset.sum_image (fun r₁ _ r₂ _ h ↦ iOrd.injective h)]
      simp [Matrix.mulVec, dotProduct, M, uTrue]
    have hsol : M⁻¹.mulVec rhs = uTrue := by
      rw [← hMu, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M (isUnit_det_subVandermondeMatrix ht htk hp hpf hs1 hst jOrd iOrd),
        Matrix.one_mulVec]
    let recRows : Fin k → Fin m → Fin q := fun i ↦
      if hi : i ∈ I then
        qarySingleSubDecode q m ((y i ⟨m + 2 * i.val, sysT1_par0_lt i⟩).val : ZMod q)
          (((M⁻¹.mulVec rhs) ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val : ZMod (2 * m * (q - 1)))
          (yMsg i)
      else yMsg i
    have hrec_eq : recRows = seqRow x := funext fun i ↦ by
      dsimp only [recRows]; split_ifs with hi
      · let idx : Fin s := (I.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have hiOrd : iOrd idx = i :=
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        have hval_eq : ((M⁻¹.mulVec rhs) idx).val = overlineVT q m (seqRow x i) := by
          rw [hsol]; dsimp only [uTrue]
          rw [hiOrd, ZMod.val_natCast_of_lt (lt_trans (overlineVT_lt hq hm (seqRow x i)) h2m_lt)]
        have : NeZero (2 * m * (q - 1)) :=
          ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)⟩
        rw [htail_of_msg_err ((hmem_I_iff i).mp hi) ⟨m + 2 * i.val, sysT1_par0_lt i⟩
            (Nat.le_add_right m _), hc_par0, hval_eq, overlineVT_def, ZMod.natCast_zmod_val]
        exact qarySingleSubDecode_eq hq (hhd_msg i)
      · exact (not_ne_iff.mp ((hmem_I_iff i).not.mp hi)).symm
    have hs_raw : 1 ≤ (decPhiTwoSErrRows y).card ∧
        (decPhiTwoSErrRows y).card ≤ (decPhiTwoSGoodBlocks y).card := hs_cond
    rw [show decPhiTwoS q k m t p hq y = seqFromRows (by omega) recRows by
      simp only [decPhiTwoS, hs_raw, and_self, ↓reduceDIte]; rfl, hrec_eq, seqFromRows_seqRow]

/-- Repaired error-correction part of `Theorem 6.4`: for $q \ge 2$, $2 \le t \le k$, and prime
$p > \max\{2m(q - 1), f(k, t)\}$, `codePhiTwoS q k m t p hq` is a $t$-$(1, \ldots, 1)$-CECC. -/
theorem isTChannelSubCECC_codePhiTwoS {q k m t p : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (htk : t ≤ k) (hp : p.Prime) (hpm : max (2 * m * (q - 1)) (subvanBound k t) < p) :
    IsTChannelSubCECC (fun _ : Fin t ↦ 1) (codePhiTwoS q k m t p hq) := by
  rw [isTChannelSubCECC_ones_iff]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard₁, hd₁⟩ ⟨hcard₂, hd₂⟩
  rcases (mem_codePhiTwoS_iff hq).mp hc₁ with ⟨x₁, rfl⟩
  rcases (mem_codePhiTwoS_iff hq).mp hc₂ with ⟨x₂, rfl⟩
  rw [← decPhiTwoS_phiTwoS_eq_of_subError hq ht htk hp hpm x₁ y hcard₁ hd₁,
    decPhiTwoS_phiTwoS_eq_of_subError hq ht htk hp hpm x₂ y hcard₂ hd₂]

/-- Repaired redundancy part of `Theorem 6.4`: `codePhiTwoS q k m t p hq` has exact redundancy
$t \lceil \log_{Q_{q,k}}(p) \rceil + 2k + tk$ (with base $Q_{q,k}$ rather than $Q_{2,k}$). -/
theorem codeRedundancy_codePhiTwoS {q k m t p : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hp : 1 ≤ p) :
    codeRedundancy q k (sysT1CECCLen q k m t p) (codePhiTwoS q k m t p hq) =
      (t : ℝ) * (Nat.ceil (Real.logb (alphabetSize q k : ℝ) (p : ℝ)) : ℝ) +
        2 * (k : ℝ) + (t : ℝ) * (k : ℝ) := by
  set Q := alphabetSize q k
  have hQ2 : 2 ≤ Q := two_le_alphabetSize_of_ge hq hk
  have hQ1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
  have hcard : (codePhiTwoS q k m t p hq).card = Q ^ m := by
    rw [codePhiTwoS_def, Finset.card_image_of_injective _ (phiTwoS_injective hq),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_orderedLetter q k (by omega)]
  rw [codeRedundancy_def, hcard, sysT1CECCLen_def]
  change Real.logb (Q : ℝ)
      ((Q : ℝ) ^ (m + 2 * k + t * (Nat.clog Q p + k)) / ((Q ^ m : ℕ) : ℝ)) =
    (t : ℝ) * (Nat.ceil (Real.logb (Q : ℝ) (p : ℝ)) : ℝ) + 2 * (k : ℝ) + (t : ℝ) * (k : ℝ)
  rw [show m + 2 * k + t * (Nat.clog Q p + k) = m + (2 * k + t * (Nat.clog Q p + k)) by ring,
    pow_add, Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity), Real.logb_pow,
    Real.logb_self_eq_one hQ1, mul_one, ← natCeil_logb_eq_clog hQ2 hp]
  push_cast; ring

/-- In the binary case $q = 2$, `codeRedundancy_codePhiTwoS` matches the $Q_{2,k}$ expression
written in `Theorem 6.4`. -/
theorem codeRedundancy_codePhiTwoS_two {k m t p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    codeRedundancy 2 k (sysT1CECCLen 2 k m t p) (codePhiTwoS 2 k m t p (by decide)) =
      (t : ℝ) * (Nat.ceil (Real.logb (alphabetSize 2 k : ℝ) (p : ℝ)) : ℝ) +
        2 * (k : ℝ) + (t : ℝ) * (k : ℝ) :=
  codeRedundancy_codePhiTwoS (by decide) hk hp

end Theorem64

/-! ### 3. Compiled-source discrepancies and counterexamples (Section 6.3) -/

section Errata63

/-- Zero-based interval $I_j = [m + 2k + j(\Delta + k),\, m + 2k + j(\Delta + k) + \Delta)$ in
`Construction 6.2`. -/
def sysT1LiteralBlock (k m Δ j : ℕ) : Finset ℕ :=
  Finset.Ico (m + 2 * k + j * (Δ + k)) (m + 2 * k + j * (Δ + k) + Δ)

/-- Explicit formula for `sysT1LiteralBlock`. -/
theorem sysT1LiteralBlock_def (k m Δ j : ℕ) :
    sysT1LiteralBlock k m Δ j =
      Finset.Ico (m + 2 * k + j * (Δ + k)) (m + 2 * k + j * (Δ + k) + Δ) := rfl

/-- Membership characterization for `sysT1LiteralBlock`. -/
@[simp]
theorem mem_sysT1LiteralBlock_iff {k m Δ j pos : ℕ} :
    pos ∈ sysT1LiteralBlock k m Δ j ↔
      m + 2 * k + j * (Δ + k) ≤ pos ∧ pos < m + 2 * k + j * (Δ + k) + Δ := Finset.mem_Ico

/-- Zero-based literal check index $m + 2k + (j + 1)\Delta + jt + i$ ($0 \le j < t,\, 0 \le i < k$)
corresponding to 1-based $m + 2k + (j + 1)\Delta + jt + (i + 1)$ in `Construction 6.2`. -/
def sysT1LiteralCheckPos (k m t Δ j i : ℕ) : ℕ :=
  m + 2 * k + (j + 1) * Δ + j * t + i

/-- Explicit formula for `sysT1LiteralCheckPos`. -/
theorem sysT1LiteralCheckPos_def (k m t Δ j i : ℕ) :
    sysT1LiteralCheckPos k m t Δ j i = m + 2 * k + (j + 1) * Δ + j * t + i := rfl

/-- **Erratum #3a (general index collision and unassigned tail)**: for every $2 \le t < k$ and
$\Delta \ge 1$:
1. The literal check index at $j = 1$, $i = k - t - 1$ (1-based $i + 1 = k - t \in [1, k - 1]$)
   belongs to $I_1$, colliding with the last coordinate of `sysT1LiteralBlock k m Δ 1`.
2. The final coordinate $n - 1 = m + 2k + t(\Delta + k) - 1$ is strictly larger than every message,
   row-sum parity, syndrome-block, and literal check position, leaving at least $(t - 1)(k - t)$
   trailing positions of $[0, n)$ unassigned. -/
theorem construction62_literalCheckPos_collision_and_gap {k m t Δ : ℕ}
    (ht : 2 ≤ t) (htk : t < k) (hΔ : 1 ≤ Δ) :
    (1 < t ∧ k - t - 1 < k ∧
      sysT1LiteralCheckPos k m t Δ 1 (k - t - 1) ∈ sysT1LiteralBlock k m Δ 1) ∧
    (m + 2 * k + t * Δ + (t - 1) * t + k + (t - 1) * (k - t) = m + 2 * k + t * (Δ + k)) ∧
    (∀ j < t, ∀ pos ∈ sysT1LiteralBlock k m Δ j, pos < m + 2 * k + t * (Δ + k) - 1) ∧
    (∀ j < t, ∀ i < k, sysT1LiteralCheckPos k m t Δ j i < m + 2 * k + t * (Δ + k) - 1) := by
  refine ⟨⟨by omega, by omega, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_sysT1LiteralBlock_iff, sysT1LiteralCheckPos_def]; omega
  · zify [show 1 ≤ t by omega, htk.le]; ring
  · intro j hj pos hpos
    rw [mem_sysT1LiteralBlock_iff] at hpos
    have hstep : (j + 1) * (Δ + k) ≤ t * (Δ + k) := Nat.mul_le_mul_right _ hj
    have h1 : (j + 1) * (Δ + k) = j * (Δ + k) + Δ + k := by ring
    omega
  · intro j hj i hi
    rw [sysT1LiteralCheckPos_def]
    have hjΔ : (j + 1) * Δ ≤ t * Δ := Nat.mul_le_mul_right Δ hj
    have hj_le : j * t ≤ (t - 1) * t := Nat.mul_le_mul_right t (by omega)
    have hgap : 1 ≤ (t - 1) * (k - t) := Nat.mul_pos (by omega) (by omega)
    have hid : t * Δ + (t - 1) * t + k + (t - 1) * (k - t) = t * (Δ + k) := by
      zify [show 1 ≤ t by omega, htk.le]; ring
    omega

/-- Literal sequential interpretation of `Construction 6.2` applying the three bullet assignments
in order (with `sysT1LiteralCheckPos` overwriting colliding positions and `fill` supplying any
unassigned coordinates). -/
noncomputable def phiTwoSLiteral (q k m t p : ℕ) (hq : 2 ≤ q)
    (fill : Fin (sysT1CECCLen q k m t p) → OrderedLetter q k) (x : OrderedSeq q k m) :
    OrderedSeq q k (sysT1CECCLen q k m t p) :=
  have : NeZero q := ⟨by omega⟩
  let Δ := Nat.clog (alphabetSize q k) p
  fun col ↦
    if h1 : col.val < m then x ⟨col.val, h1⟩
    else if h2 : col.val < m + 2 * k then
      constLetter q k
        ⟨(finSum (seqRow x ⟨(col.val - m) / 2, by omega⟩) : ZMod q).val, ZMod.val_lt _⟩
    else
      let chkPred : Fin (t * k) → Prop := fun idx ↦
        sysT1LiteralCheckPos k m t Δ (idx.val / k) (idx.val % k) = col.val
      if hchk : ∃ idx : Fin (t * k), chkPred idx then
        let idx := Fin.find chkPred hchk
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with hkz | hkp
          · exact False.elim (Nat.not_lt_zero idx.val (by simpa [hkz] using idx.isLt))
          · exact hkp
        constLetter q k
          ⟨(finSum (seqRow (phiTwoSBlock q k m p hq x (idx.val / k))
              ⟨idx.val % k, Nat.mod_lt _ hk0⟩) : ZMod q).val, ZMod.val_lt _⟩
      else
        let blkPred : Fin t → Prop := fun j ↦ col.val ∈ sysT1LiteralBlock k m Δ j.val
        if hblk : ∃ j : Fin t, blkPred j then
          let j := Fin.find blkPred hblk
          have hmem : col.val ∈ sysT1LiteralBlock k m Δ j.val := Fin.find_spec hblk
          phiTwoSBlock q k m p hq x j.val
            ⟨col.val - (m + 2 * k + j.val * (Δ + k)), by
              have := mem_sysT1LiteralBlock_iff.mp hmem; omega⟩
        else fill col

/-- Code generated by the literal sequential encoder `phiTwoSLiteral`. -/
noncomputable def codePhiTwoSLiteral (q k m t p : ℕ) (hq : 2 ≤ q)
    (fill : Fin (sysT1CECCLen q k m t p) → OrderedLetter q k) :
    Finset (OrderedSeq q k (sysT1CECCLen q k m t p)) :=
  (Set.toFinite (Set.range (phiTwoSLiteral q k m t p hq fill))).toFinset

/-- Explicit formula for `codePhiTwoSLiteral`. -/
theorem codePhiTwoSLiteral_def (q k m t p : ℕ) (hq : 2 ≤ q)
    (fill : Fin (sysT1CECCLen q k m t p) → OrderedLetter q k) :
    codePhiTwoSLiteral q k m t p hq fill =
      (Set.toFinite (Set.range (phiTwoSLiteral q k m t p hq fill))).toFinset := rfl

/-- Membership characterization for `codePhiTwoSLiteral`. -/
@[simp]
theorem mem_codePhiTwoSLiteral_iff {q k m t p : ℕ} (hq : 2 ≤ q)
    {fill : Fin (sysT1CECCLen q k m t p) → OrderedLetter q k}
    {c : OrderedSeq q k (sysT1CECCLen q k m t p)} :
    c ∈ codePhiTwoSLiteral q k m t p hq fill ↔
      ∃ x : OrderedSeq q k m, phiTwoSLiteral q k m t p hq fill x = c := by
  simp [codePhiTwoSLiteral]

private lemma phiTwoSLiteral_lt {q k m t p : ℕ} (hq : 2 ≤ q)
    (fill : Fin (sysT1CECCLen q k m t p) → OrderedLetter q k) (x : OrderedSeq q k m)
    (col : Fin (sysT1CECCLen q k m t p)) (hlt : col.val < m) :
    phiTwoSLiteral q k m t p hq fill x col = x ⟨col.val, hlt⟩ := by
  simp only [phiTwoSLiteral, hlt, ↓reduceDIte]

private def xLit1 : OrderedSeq 2 4 3 :=
  ![⟨![0, 0, 1, 1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩,
    zeroLetter 2 4 (by decide), zeroLetter 2 4 (by decide)]

private def xLit2 : OrderedSeq 2 4 3 :=
  ![⟨![0, 0, 0, 1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩,
    ⟨![0, 0, 1, 1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩,
    ⟨![0, 0, 0, 1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩]

private lemma xLit_props :
    (∀ i : Fin 4, (finSum (seqRow xLit1 i) : ZMod 2) = (finSum (seqRow xLit2 i) : ZMod 2)) ∧
    phiTwoSSynVal 2 4 3 7 xLit1 0 = 2 ∧ phiTwoSSynVal 2 4 3 7 xLit2 0 = 2 ∧
    phiTwoSSynVal 2 4 3 7 xLit1 1 = 0 ∧ phiTwoSSynVal 2 4 3 7 xLit2 1 = 6 := by decide

private lemma finSum_pair_self_zmod2 (a : Fin 2) : (finSum ![a, a] : ZMod 2) = 0 := by
  fin_cases a <;> decide

private lemma block1_rowSum_zero_of_repDigit (x : OrderedSeq 2 4 3) (d : Fin (alphabetSize 2 4))
    (hd0 : expanSeq (alphabetSize 2 4) (Nat.clog (alphabetSize 2 4) 7)
      (alphabetSize_pos (by decide)) (phiTwoSSynVal 2 4 3 7 x 1) ⟨0, by decide⟩ = d)
    (hd1 : expanSeq (alphabetSize 2 4) (Nat.clog (alphabetSize 2 4) 7)
      (alphabetSize_pos (by decide)) (phiTwoSSynVal 2 4 3 7 x 1) ⟨1, by decide⟩ = d)
    (i : Fin 4) : (finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl x 1) i) : ZMod 2) = 0 := by
  have hlen : Nat.clog (alphabetSize 2 4) 7 = 2 := by decide
  set σ := (orderedLetterEquivFin 2 4 (by decide)).symm d
  have hr0 : seqRow (phiTwoSBlock 2 4 3 7 le_rfl x 1) i ⟨0, by decide⟩ = σ.vec i := by
    rw [seqRow_apply, phiTwoSBlock_apply, hd0]
  have hr1 : seqRow (phiTwoSBlock 2 4 3 7 le_rfl x 1) i ⟨1, by decide⟩ = σ.vec i := by
    rw [seqRow_apply, phiTwoSBlock_apply, hd1]
  have hsum : finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl x 1) i) = finSum ![σ.vec i, σ.vec i] := by
    rw [finSum_def, finSum_def, Fin.sum_univ_two]
    let e : Fin 2 ≃ Fin (Nat.clog (alphabetSize 2 4) 7) := finCongr hlen.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    change (seqRow (phiTwoSBlock 2 4 3 7 le_rfl x 1) i ⟨0, by decide⟩).val +
      (seqRow (phiTwoSBlock 2 4 3 7 le_rfl x 1) i ⟨1, by decide⟩).val = _
    rw [hr0, hr1]; simp
  rw [hsum, finSum_pair_self_zmod2]

private lemma block1_rowSum_zero_xLit1 (i : Fin 4) :
    (finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl xLit1 1) i) : ZMod 2) = 0 :=
  block1_rowSum_zero_of_repDigit xLit1 ⟨0, by decide⟩
    (by rw [xLit_props.2.2.2.1]; decide) (by rw [xLit_props.2.2.2.1]; decide) i

private lemma block1_rowSum_zero_xLit2 (i : Fin 4) :
    (finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl xLit2 1) i) : ZMod 2) = 0 :=
  block1_rowSum_zero_of_repDigit xLit2 ⟨1, by decide⟩
    (by rw [xLit_props.2.2.2.2]; decide) (by rw [xLit_props.2.2.2.2]; decide) i

/-- **Erratum #3a (inconsistency of simultaneous equations)**: at valid parameters
$(q, k, m, t, p) = (2, 4, 3, 2, 7)$, there exists a message $\mathbf{x} \in \Phi_{2,4}^3$ for which
no codeword $\mathbf{c} \in \Phi_{2,4}^{23}$ can simultaneously satisfy the syndrome-block clause
$\mathbf{c}|_{I_1} = \mathrm{Expan}_{Q_{2,4}}(\cdot)$ and the literal check clause at $j = 1,
i = 0$ (position $17$). -/
theorem construction62_no_simultaneous_witness_2_4_3_2_7 :
    let q := 2; let k := 4; let m := 3; let t := 2; let p := 7
    let Δ := Nat.clog (alphabetSize q k) p
    (2 ≤ q ∧ 2 ≤ t ∧ t ≤ k ∧ 1 ≤ m ∧ p.Prime ∧ max (2 * m * (q - 1)) (subvanBound k t) < p) ∧
    ∃ x : OrderedSeq q k m, ¬ ∃ c : OrderedSeq q k (sysT1CECCLen q k m t p),
      (∀ r : Fin Δ,
        c ⟨m + 2 * k + 1 * (Δ + k) + r.val, sysT1_block_lt ⟨1, by decide⟩ r⟩ =
          phiTwoSBlock q k m p le_rfl x 1 r) ∧
      c ⟨sysT1LiteralCheckPos k m t Δ 1 0, by decide⟩ =
        constLetter q k ⟨(finSum (seqRow (phiTwoSBlock q k m p le_rfl x 1) 0) : ZMod q).val, by
          have : NeZero q := ⟨by decide⟩; exact ZMod.val_lt _⟩ := by
  refine ⟨⟨le_rfl, le_rfl, by decide, by decide, by decide, by simp⟩, xLit2, ?_⟩
  rintro ⟨c, hblk, hchk⟩
  have h17_blk := hblk ⟨0, by decide⟩
  have hidx_eq : (⟨3 + 2 * 4 + 1 * (Nat.clog (alphabetSize 2 4) 7 + 4) + 0,
      sysT1_block_lt ⟨1, by decide⟩ ⟨0, by decide⟩⟩ : Fin (sysT1CECCLen 2 4 3 2 7)) =
      ⟨sysT1LiteralCheckPos 4 3 2 (Nat.clog (alphabetSize 2 4) 7) 1 0, by decide⟩ := by decide
  have hexp0 : expanSeq (alphabetSize 2 4) (Nat.clog (alphabetSize 2 4) 7)
      (alphabetSize_pos (by decide)) (phiTwoSSynVal 2 4 3 7 xLit2 1) ⟨0, by decide⟩ =
      ⟨1, by decide⟩ := by rw [xLit_props.2.2.2.2]; decide
  rw [hidx_eq, hchk, phiTwoSBlock_apply, hexp0] at h17_blk
  have hwt_lhs : letterWeight 1
      (constLetter 2 4 ⟨(finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl xLit2 1) 0) :
        ZMod 2).val, ZMod.val_lt _⟩).vec = 0 := by
    rw [show (⟨(finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl xLit2 1) 0) : ZMod 2).val,
      ZMod.val_lt _⟩ : Fin 2) = 0 from Fin.ext (by rw [block1_rowSum_zero_xLit2 0]; rfl)]; decide
  have hwt_rhs : letterWeight 1
      ((orderedLetterEquivFin 2 4 (by decide)).symm ⟨1, by decide⟩).vec = 1 := by
    rw [← orderedLetterEquivFin_two, Equiv.apply_symm_apply]
  have := congrArg (fun σ : OrderedLetter 2 4 ↦ letterWeight 1 σ.vec) h17_blk; omega

private lemma phiTwoSLiteral_tail_agree
    (fill : Fin (sysT1CECCLen 2 4 3 2 7) → OrderedLetter 2 4)
    (col : Fin (sysT1CECCLen 2 4 3 2 7)) (hge : 3 ≤ col.val) :
    phiTwoSLiteral 2 4 3 2 7 le_rfl fill xLit1 col =
      phiTwoSLiteral 2 4 3 2 7 le_rfl fill xLit2 col := by
  have hnot1 : ¬ col.val < 3 := by omega
  by_cases h2 : col.val < 3 + 2 * 4
  · simp only [phiTwoSLiteral, hnot1, h2, ↓reduceDIte]
    exact congrArg (constLetter 2 4) (Fin.ext
      (congrArg ZMod.val (xLit_props.1 ⟨(col.val - 3) / 2, by omega⟩)))
  · have hblk0_eq : phiTwoSBlock 2 4 3 7 le_rfl xLit1 0 = phiTwoSBlock 2 4 3 7 le_rfl xLit2 0 :=
      funext fun r ↦ by simp only [phiTwoSBlock_apply, xLit_props.2.1, xLit_props.2.2.1]
    simp only [phiTwoSLiteral, hnot1, h2, ↓reduceDIte]
    split_ifs with hchk hblk
    · set idx := Fin.find (fun idx : Fin (2 * 4) ↦ sysT1LiteralCheckPos 4 3 2
        (Nat.clog (alphabetSize 2 4) 7) (idx.val / 4) (idx.val % 4) = col.val) hchk
      have hj_lt : idx.val / 4 < 2 := Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)
      refine congrArg (constLetter 2 4) (Fin.ext ?_); dsimp only; refine congrArg ZMod.val ?_
      change (finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl xLit1 (idx.val / 4))
          ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩) : ZMod 2) =
        (finSum (seqRow (phiTwoSBlock 2 4 3 7 le_rfl xLit2 (idx.val / 4))
          ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩) : ZMod 2)
      rcases Nat.eq_zero_or_pos (idx.val / 4) with hj0 | hjpos
      · rw [hj0, hblk0_eq]
      · rw [show idx.val / 4 = 1 by omega, block1_rowSum_zero_xLit1, block1_rowSum_zero_xLit2]
    · set j := Fin.find
        (fun j : Fin 2 ↦ col.val ∈ sysT1LiteralBlock 4 3 (Nat.clog (alphabetSize 2 4) 7) j.val)
        hblk
      have hmem : col.val ∈ sysT1LiteralBlock 4 3 (Nat.clog (alphabetSize 2 4) 7) j.val :=
        Fin.find_spec hblk
      by_cases hj0 : j.val = 0
      · change phiTwoSBlock 2 4 3 7 le_rfl xLit1 j.val _ =
          phiTwoSBlock 2 4 3 7 le_rfl xLit2 j.val _
        simp only [hj0, hblk0_eq]
      · exfalso
        rw [show j.val = 1 by have := j.isLt; omega, mem_sysT1LiteralBlock_iff,
          show Nat.clog (alphabetSize 2 4) 7 = 2 by decide] at hmem
        rcases (show col.val = 17 ∨ col.val = 18 by omega) with h17 | h18
        · exact hchk ⟨⟨4, by decide⟩, by rw [h17]; decide⟩
        · exact hchk ⟨⟨5, by decide⟩, by rw [h18]; decide⟩
    · rfl

private lemma err_witness_of_prefix_agree {n : ℕ} (hn : 3 ≤ n)
    (c : OrderedSeq 2 4 n) (x : OrderedSeq 2 4 3) (yPre : Fin 4 → Fin 3 → Fin 2)
    (y : Fin 4 → Fin n → Fin 2)
    (hc_lt : ∀ (i : Fin 4) (col : Fin n) (hlt : col.val < 3),
      seqRow c i col = seqRow x i ⟨col.val, hlt⟩)
    (hy_lt : ∀ (i : Fin 4) (col : Fin n) (hlt : col.val < 3),
      y i col = yPre i ⟨col.val, hlt⟩)
    (hy_ge : ∀ (i : Fin 4) (col : Fin n), ¬ col.val < 3 → seqRow c i col = y i col)
    (hpre : seqRow x 0 = yPre 0 ∧ seqRow x 1 = yPre 1 ∧
      hammingDist (seqRow x 2) (yPre 2) ≤ 1 ∧ hammingDist (seqRow x 3) (yPre 3) ≤ 1) :
    ∃ (r : ℕ) (_ : r ≤ 2) (π : Fin r ↪ Fin 4),
      (∀ i : Fin 4, i ∉ Set.range π → y i = seqRow c i) ∧
      (∀ j : Fin r, hammingDist (seqRow c (π j)) (y (π j)) ≤ 1) := by
  let π : Fin 2 ↪ Fin 4 :=
    ⟨fun j ↦ ⟨j.val + 2, by have := j.isLt; omega⟩,
      fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  refine ⟨2, le_rfl, π, fun i hi ↦ funext fun col ↦ ?_, fun j ↦ ?_⟩
  · by_cases hlt : col.val < 3
    · fin_cases i
      · change y 0 col = seqRow c 0 col; rw [hc_lt 0 col hlt, hy_lt 0 col hlt, hpre.1]
      · change y 1 col = seqRow c 1 col; rw [hc_lt 1 col hlt, hy_lt 1 col hlt, hpre.2.1]
      · exact False.elim (hi ⟨0, rfl⟩)
      · exact False.elim (hi ⟨1, rfl⟩)
    · exact (hy_ge i col hlt).symm
  · let emb : Fin 3 ↪ Fin n :=
      ⟨fun u ↦ ⟨u.val, by have := u.isLt; omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have himg : (Finset.univ.filter fun u : Fin 3 ↦ seqRow x (π j) u ≠ yPre (π j) u).map emb =
        Finset.univ.filter fun col : Fin n ↦ seqRow c (π j) col ≠ y (π j) col := by
      ext col; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by rwa [hc_lt _ _ u.isLt, hy_lt _ _ u.isLt], fun hcol ↦ ?_⟩
      by_cases hlt : col.val < 3
      · rw [hc_lt _ col hlt, hy_lt _ col hlt] at hcol; exact ⟨⟨col.val, hlt⟩, hcol, Fin.ext rfl⟩
      · exact absurd (hy_ge _ col hlt) hcol
    rw [show hammingDist (seqRow c (π j)) (y (π j)) = hammingDist (seqRow x (π j)) (yPre (π j)) by
      rw [hammingDist, hammingDist, ← himg, Finset.card_map]]
    fin_cases j
    · exact hpre.2.2.1
    · exact hpre.2.2.2

private lemma hammingDist_le_one_of_eq_except {f g : Fin 3 → Fin 2} (u₀ : Fin 3)
    (heq : ∀ u : Fin 3, u ≠ u₀ → f u = g u) : hammingDist f g ≤ 1 := by
  have hsub : Finset.univ.filter (fun u : Fin 3 ↦ f u ≠ g u) ⊆ {u₀} := fun u hu ↦ by
    rw [Finset.mem_singleton]; by_contra hne; exact (Finset.mem_filter.mp hu).2 (heq u hne)
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma not_subCECC_of_prefix_tail_pair {n : ℕ} (hn : 3 ≤ n)
    (C : Finset (OrderedSeq 2 4 n)) (c₁ c₂ : OrderedSeq 2 4 n) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h1_lt : ∀ (col : Fin n) (hlt : col.val < 3), c₁ col = xLit1 ⟨col.val, hlt⟩)
    (h2_lt : ∀ (col : Fin n) (hlt : col.val < 3), c₂ col = xLit2 ⟨col.val, hlt⟩)
    (htail : ∀ col : Fin n, 3 ≤ col.val → c₁ col = c₂ col) :
    ¬ IsTChannelSubCECC (fun _ : Fin 2 ↦ 1) C := by
  intro hC
  have hne : c₁ ≠ c₂ := fun heq ↦ by
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [h1_lt _ (show (0 : ℕ) < 3 by decide), h2_lt _ (show (0 : ℕ) < 3 by decide)] at h0
    have hv := congrArg (fun σ : OrderedLetter 2 4 ↦ (σ.vec ⟨2, by decide⟩).val) h0
    simp [xLit1, xLit2] at hv
  let yPre : Fin 4 → Fin 3 → Fin 2 := fun i ↦ if i.val = 3 then ![1, 1, 0] else ![0, 0, 0]
  let y : Fin 4 → Fin n → Fin 2 := fun i col ↦
    if hlt : col.val < 3 then yPre i ⟨col.val, hlt⟩ else seqRow c₁ i col
  have hy_lt : ∀ (i : Fin 4) (col : Fin n) (hlt : col.val < 3),
      y i col = yPre i ⟨col.val, hlt⟩ := fun i col hlt ↦ by simp only [y, hlt, ↓reduceDIte]
  have hpre1 : seqRow xLit1 0 = yPre 0 ∧ seqRow xLit1 1 = yPre 1 ∧
      hammingDist (seqRow xLit1 2) (yPre 2) ≤ 1 ∧ hammingDist (seqRow xLit1 3) (yPre 3) ≤ 1 :=
    ⟨funext fun u ↦ by fin_cases u <;> rfl, funext fun u ↦ by fin_cases u <;> rfl,
      hammingDist_le_one_of_eq_except 0 fun u hu ↦ by
        fin_cases u <;> simp_all [xLit1, yPre, seqRow_apply],
      hammingDist_le_one_of_eq_except 1 fun u hu ↦ by
        fin_cases u <;> simp_all [xLit1, yPre, seqRow_apply]⟩
  have hpre2 : seqRow xLit2 0 = yPre 0 ∧ seqRow xLit2 1 = yPre 1 ∧
      hammingDist (seqRow xLit2 2) (yPre 2) ≤ 1 ∧ hammingDist (seqRow xLit2 3) (yPre 3) ≤ 1 :=
    ⟨funext fun u ↦ by fin_cases u <;> rfl, funext fun u ↦ by fin_cases u <;> rfl,
      hammingDist_le_one_of_eq_except 1 fun u hu ↦ by
        fin_cases u <;> simp_all [xLit2, yPre, seqRow_apply],
      hammingDist_le_one_of_eq_except 2 fun u hu ↦ by
        fin_cases u <;> simp_all [xLit2, yPre, seqRow_apply]⟩
  exact hne (hC c₁ hc₁ c₂ hc₂ y
    (err_witness_of_prefix_agree hn c₁ xLit1 yPre y
      (fun i col hlt ↦ by rw [seqRow_apply, h1_lt col hlt, seqRow_apply])
      hy_lt (fun i col hnot ↦ by simp only [y, hnot, ↓reduceDIte]) hpre1)
    (err_witness_of_prefix_agree hn c₂ xLit2 yPre y
      (fun i col hlt ↦ by rw [seqRow_apply, h2_lt col hlt, seqRow_apply])
      hy_lt (fun i col hnot ↦ by
        simp only [y, hnot, ↓reduceDIte, seqRow_apply]; rw [htail col (by omega)]) hpre2))

/-- **Erratum #3a (failure of `IsTChannelSubCECC` on `OrderedSeq`)**: at valid parameters
$(q, k, m, t, p) = (2, 4, 3, 2, 7)$, for every unassigned-tail fill `fill`, the literal sequential
code `codePhiTwoSLiteral 2 4 3 2 7 _ fill` is **not** a $2$-$(1, 1)$-CECC. -/
theorem codePhiTwoSLiteral_not_subCECC_2_4_3_2_7 :
    let q := 2; let k := 4; let m := 3; let t := 2; let p := 7
    (2 ≤ q ∧ 2 ≤ t ∧ t ≤ k ∧ 1 ≤ m ∧ p.Prime ∧ max (2 * m * (q - 1)) (subvanBound k t) < p) ∧
    ∀ fill : Fin (sysT1CECCLen q k m t p) → OrderedLetter q k,
      ¬ IsTChannelSubCECC (fun _ : Fin t ↦ 1) (codePhiTwoSLiteral q k m t p le_rfl fill) :=
  ⟨⟨le_rfl, le_rfl, by decide, by decide, by decide, by rw [subvanBound_two]; decide⟩, fun fill ↦
    not_subCECC_of_prefix_tail_pair (by rw [sysT1CECCLen_def]; omega)
      (codePhiTwoSLiteral 2 4 3 2 7 le_rfl fill)
      (phiTwoSLiteral 2 4 3 2 7 le_rfl fill xLit1)
      (phiTwoSLiteral 2 4 3 2 7 le_rfl fill xLit2)
      ((mem_codePhiTwoSLiteral_iff le_rfl).mpr ⟨xLit1, rfl⟩)
      ((mem_codePhiTwoSLiteral_iff le_rfl).mpr ⟨xLit2, rfl⟩)
      (fun col hlt ↦ phiTwoSLiteral_lt le_rfl fill xLit1 col hlt)
      (fun col hlt ↦ phiTwoSLiteral_lt le_rfl fill xLit2 col hlt)
      (fun col hge ↦ phiTwoSLiteral_tail_agree fill col hge)⟩

/-- **Erratum #3b (`Q_{2,k}` vs `Q_{q,k}` redundancy discrepancy for $q \ge 3$)**: at valid
parameters $(q, k, m, t, p) = (3, 2, 1, 2, 5)$, `codePhiTwoS` has exact redundancy $10$, whereas
the formula $t \lceil \log_{Q_{2,k}}(p) \rceil + 2k + tk$ printed in `Theorem 6.4` evaluates to
$12$. -/
theorem codeRedundancy_codePhiTwoS_ne_paperFormula_3_2_1_2_5 :
    let q := 3; let k := 2; let m := 1; let t := 2; let p := 5
    (3 ≤ q ∧ 2 ≤ t ∧ t ≤ k ∧ 1 ≤ m ∧ p.Prime ∧ max (2 * m * (q - 1)) (subvanBound k t) < p) ∧
    codeRedundancy q k (sysT1CECCLen q k m t p) (codePhiTwoS q k m t p (by decide)) = 10 ∧
    (t : ℝ) * (Nat.ceil (Real.logb (alphabetSize 2 k : ℝ) (p : ℝ)) : ℝ) +
        2 * (k : ℝ) + (t : ℝ) * (k : ℝ) = 12 ∧
    codeRedundancy q k (sysT1CECCLen q k m t p) (codePhiTwoS q k m t p (by decide)) ≠
      (t : ℝ) * (Nat.ceil (Real.logb (alphabetSize 2 k : ℝ) (p : ℝ)) : ℝ) +
        2 * (k : ℝ) + (t : ℝ) * (k : ℝ) := by
  have hceil6 : Nat.ceil (Real.logb ((alphabetSize 3 2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)) = 1 := by
    rw [show alphabetSize 3 2 = 6 by decide]
    exact (natCeil_logb_eq_clog (b := 6) (m := 5) (by decide) (by decide)).trans (by decide)
  have hceil3 : Nat.ceil (Real.logb ((alphabetSize 2 2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)) = 2 := by
    rw [show alphabetSize 2 2 = 3 by decide]
    exact (natCeil_logb_eq_clog (b := 3) (m := 5) (by decide) (by decide)).trans (by decide)
  have hred :
      codeRedundancy 3 2 (sysT1CECCLen 3 2 1 2 5) (codePhiTwoS 3 2 1 2 5 (by decide)) = 10 := by
    rw [codeRedundancy_codePhiTwoS (by decide) (by decide) (by decide), hceil6]; norm_num
  have hpaper :
      ((2 : ℕ) : ℝ) * (Nat.ceil (Real.logb ((alphabetSize 2 2 : ℕ) : ℝ) ((5 : ℕ) : ℝ)) : ℝ) +
        2 * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 12 := by rw [hceil3]; norm_num
  refine ⟨⟨le_rfl, le_rfl, le_rfl, by decide, by decide, by simp⟩, hred, hpaper, ?_⟩
  rw [hred, hpaper]; norm_num

end Errata63

end Papers.arxiv_2602_16406
