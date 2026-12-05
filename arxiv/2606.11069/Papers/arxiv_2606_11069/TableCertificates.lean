module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu,
   Xiamiao Zhao, "Adjacent comparison bounds and extremal sets for Ruzsa numbers",
   arXiv:2606.11069, https://arxiv.org/abs/2606.11069. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.RuzsaNumber
public import Papers.arxiv_2606_11069.Comparison

import Papers.arxiv_2606_11069.LevSarkozy

/-!
# Certificate Verification, Algebraic Obstructions, and Exact Modular Ruzsa Numbers

This module formalizes, under standard Lean axioms, the certificate-based upper bounds on the
modular Ruzsa numbers $R_m$ across $2 \le m \le 100$, the exact determination $R_m = 6$ for all
$46 \le m \le 100$, reusable algebraic multiplicity-profile, linear-envelope, and parity-split
lower-bound obstructions for small and intermediate moduli, exact values including $R_m$ for
$2 \le m \le 15$, $R_{19} = 4$, $R_{36} = 6$, $R_{37} = 4$, $R_{40} = 6$, and
$R_{42} = R_{43} = R_{44} = 6$, and the unconditional disproof of Ding--Zhao's uniform adjacent
difference claim $\neg\,\text{`DingZhaoUniformAdjacentClaim`}$ at $m = 36$.

1. **Certificate table data and fast kernel-safe verification ($2 \le m \le 100$)**:
   - Explicit representation of all $99$ certificate rows $(m, |\mathcal{A}|, \mathcal{A}, R_m)$
     (`tableCertificateList`, `tableCertificate`, `tableCardValue`, `tableRuzsaValue`).
   - Binary radix-trie convolution counting (`fullSumsTrie`, `trieLookup`, `checkCertRow`), proved
     sound via `trieLookup_fullSumsTrie` and modular residue bijection to establish
     `card_tableCertificate`, `isBoundedAddBasis_tableCertificate`, and
     `ruzsaNumber_le_tableRuzsaValue`.
2. **Exact Ruzsa numbers on $46 \le m \le 100$**:
   - Combining `six_le_ruzsaNumber_of_gt_45` with the verified $6$-bounded certificates yields
     `ruzsaNumber_eq_six_of_Icc_46_100` and `tableCertificate_mem_extremalBases_of_Icc_46_100`.
3. **Algebraic obstructions and exact values in $2 \le m \le 45$**:
   - Cleared-denominator Lev--Sárközy multiplicity-profile necessary conditions
     (`exists_levSarkozy_profile_of_isBoundedAddBasis`) and the general obstruction criterion
     `not_exists_isBoundedAddBasis_of_profileObstruction`.
   - Universal non-existence of $3$-bounded additive bases for $m = 6$ and all $m \ge 8$, yielding
     `four_le_ruzsaNumber_six`, `four_le_ruzsaNumber_of_ge_eight`,
     `ruzsaNumber_eq_tableRuzsaValue_of_le_15`, `ruzsaNumber_19`, and the key exception
     `ruzsaNumber_37` ($R_{37} = 4$).
   - Linear-envelope obstructions establishing `ruzsaNumber_42`, `ruzsaNumber_43`, and
     `ruzsaNumber_44`, together with a doubly-even parity and half-period difference decomposition
     on $\mathbb{Z}_{4u}$ establishing `ruzsaNumber_36`, `ruzsaNumber_40`, and
     `not_dingZhaoUniformAdjacentClaim` ($|R_{37} - R_{36}| = 2 > 1$).

## Main declarations

* `Papers.arxiv_2606_11069.tableCertificateList`
* `Papers.arxiv_2606_11069.tableCertificate`
* `Papers.arxiv_2606_11069.tableCardValue`
* `Papers.arxiv_2606_11069.tableRuzsaValue`
* `Papers.arxiv_2606_11069.card_tableCertificate`
* `Papers.arxiv_2606_11069.isBoundedAddBasis_tableCertificate`
* `Papers.arxiv_2606_11069.ruzsaNumber_le_tableRuzsaValue`
* `Papers.arxiv_2606_11069.ruzsaNumber_eq_six_of_Icc_46_100`
* `Papers.arxiv_2606_11069.tableCertificate_mem_extremalBases_of_Icc_46_100`
* `Papers.arxiv_2606_11069.exists_levSarkozy_profile_of_isBoundedAddBasis`
* `Papers.arxiv_2606_11069.not_exists_isBoundedAddBasis_of_profileObstruction`
* `Papers.arxiv_2606_11069.four_le_ruzsaNumber_of_ge_eight`
* `Papers.arxiv_2606_11069.ruzsaNumber_eq_tableRuzsaValue_of_le_15`
* `Papers.arxiv_2606_11069.ruzsaNumber_19`
* `Papers.arxiv_2606_11069.ruzsaNumber_36`
* `Papers.arxiv_2606_11069.ruzsaNumber_37`
* `Papers.arxiv_2606_11069.ruzsaNumber_40`
* `Papers.arxiv_2606_11069.ruzsaNumber_42`
* `Papers.arxiv_2606_11069.ruzsaNumber_43`
* `Papers.arxiv_2606_11069.ruzsaNumber_44`
* `Papers.arxiv_2606_11069.not_dingZhaoUniformAdjacentClaim`

## Source correspondence

Corresponds to Section 1 (lines 183--201) and Section 2.2 (lines 408--621) of
`Version-2-revisited.tex` (`arXiv:2606.11069`):

* `\label{conj:1}` counterexample at $m = 36$ ($R_{36} = 6$, $R_{37} = 4$, lines 187--190):
  `ruzsaNumber_36`, `ruzsaNumber_37`, `not_dingZhaoUniformAdjacentClaim`.
* Section 2.1, eqs. `\label{eq:dist1}`--`\label{eq:sharp-variance}` and
  `\label{proposition-Sandor-Yang}`: `exists_levSarkozy_profile_of_isBoundedAddBasis`,
  `not_exists_isBoundedAddBasis_of_profileObstruction`, `four_le_ruzsaNumber_six`,
  `four_le_ruzsaNumber_of_ge_eight`.
* Section 2.2, certificate verification procedure and verified table for $2 \le m \le 100$
  (lines 409--614): `tableCertificateList`, `tableCertificate`, `tableCardValue`,
  `tableRuzsaValue`, `card_tableCertificate`, `isBoundedAddBasis_tableCertificate`,
  `ruzsaNumber_le_tableRuzsaValue`, `ruzsaNumber_eq_six_of_Icc_46_100`,
  `tableCertificate_mem_extremalBases_of_Icc_46_100`, `ruzsaNumber_eq_tableRuzsaValue_of_le_15`,
  `ruzsaNumber_19`, `ruzsaNumber_40`, `ruzsaNumber_42`, `ruzsaNumber_43`, `ruzsaNumber_44`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2606_11069

/-! ### 1. Certificate Table Data for $1 \le m \le 100$ -/

/-- Strictly increasing list of integer representatives in `[0, m - 1]` for the certificate subset
$\mathcal{A} \subseteq \mathbb{Z}_m$ (`2 ≤ m ≤ 100`, with `[0]` at `m = 1` and `[]` outside
`1 ≤ m ≤ 100`). -/
@[expose] def tableCertificateList (m : ℕ) : List ℕ :=
  ([[], [0], [0, 1], [0, 1], [0, 1, 2], [0, 1, 2], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5],
    [0, 1, 3, 4], [0, 1, 3, 4, 5], [0, 1, 7, 8, 9], [0, 1, 2, 3, 7, 10], [0, 2, 6, 8, 11, 12],
    [0, 2, 5, 10, 11, 12], [0, 1, 2, 4, 10, 12], [0, 1, 2, 3, 6, 10, 12],
    [0, 1, 2, 4, 8, 12, 14], [0, 1, 2, 3, 5, 8, 12], [0, 1, 3, 4, 9, 13, 15],
    [0, 1, 2, 5, 6, 13, 16], [0, 1, 2, 3, 6, 10, 15, 20], [0, 1, 2, 5, 8, 9, 14, 20],
    [0, 1, 2, 4, 8, 13, 17, 18], [0, 1, 2, 6, 9, 10, 12, 17], [0, 1, 2, 4, 9, 12, 20, 22],
    [0, 1, 2, 6, 8, 9, 13, 23], [0, 1, 6, 7, 10, 14, 22, 23, 25],
    [0, 2, 3, 7, 10, 11, 12, 22, 24], [0, 1, 2, 3, 4, 6, 10, 17, 22],
    [0, 1, 2, 3, 7, 8, 17, 21, 26], [0, 1, 2, 3, 7, 17, 21, 23, 26],
    [0, 1, 2, 3, 4, 5, 8, 15, 20, 26], [0, 1, 2, 4, 7, 11, 19, 24, 25],
    [0, 1, 2, 3, 4, 6, 13, 19, 26, 29], [0, 1, 2, 5, 6, 11, 13, 17, 20, 27],
    [0, 1, 2, 3, 5, 10, 16, 25, 29, 30], [0, 1, 3, 7, 17, 24, 25, 28, 29, 35],
    [0, 1, 2, 3, 7, 10, 18, 21, 27, 32], [0, 1, 2, 3, 5, 9, 13, 16, 22, 27, 32],
    [0, 1, 2, 3, 4, 6, 7, 14, 23, 31, 36], [0, 1, 2, 3, 4, 8, 9, 19, 24, 28, 31],
    [0, 1, 2, 3, 5, 15, 23, 28, 31, 32, 38], [0, 1, 2, 3, 5, 9, 14, 20, 21, 30, 35],
    [0, 1, 2, 8, 11, 15, 18, 23, 27, 38, 43], [0, 1, 2, 4, 7, 9, 13, 21, 22, 32, 36],
    [0, 2, 7, 16, 17, 18, 21, 28, 31, 34, 36, 39, 40],
    [0, 6, 10, 12, 15, 17, 22, 23, 25, 26, 38, 39, 43],
    [0, 1, 12, 19, 21, 26, 27, 32, 36, 38, 44, 45, 46],
    [0, 3, 11, 13, 17, 18, 21, 23, 24, 27, 39, 40, 41, 47],
    [0, 3, 8, 9, 10, 12, 14, 20, 23, 25, 27, 39, 41, 49],
    [0, 6, 7, 9, 10, 12, 20, 21, 25, 27, 29, 30, 35, 47],
    [0, 4, 12, 15, 19, 20, 25, 29, 30, 32, 41, 43, 49, 50],
    [0, 4, 6, 7, 9, 11, 17, 23, 25, 32, 33, 36, 44, 48],
    [0, 2, 5, 14, 16, 19, 26, 27, 31, 37, 46, 50, 51, 52],
    [0, 2, 10, 15, 17, 22, 23, 25, 26, 35, 38, 39, 43, 49],
    [0, 2, 10, 22, 25, 31, 35, 36, 38, 41, 43, 49, 53, 54],
    [0, 7, 9, 10, 15, 21, 25, 26, 33, 34, 44, 47, 48, 51, 53],
    [0, 8, 11, 18, 22, 25, 30, 31, 34, 35, 37, 41, 42, 43, 56],
    [0, 13, 14, 23, 24, 26, 30, 31, 36, 39, 40, 42, 44, 50, 51],
    [0, 12, 15, 17, 23, 28, 31, 32, 34, 38, 39, 41, 43, 53, 59],
    [0, 6, 10, 12, 16, 25, 27, 28, 30, 34, 35, 37, 41, 42, 45],
    [0, 2, 3, 8, 15, 17, 18, 25, 29, 38, 40, 46, 52, 57, 61],
    [0, 1, 2, 5, 7, 8, 10, 16, 20, 34, 37, 46, 47, 48, 59],
    [0, 9, 11, 17, 25, 26, 27, 29, 30, 36, 40, 42, 47, 48, 49],
    [0, 3, 5, 9, 16, 19, 21, 22, 24, 28, 30, 31, 38, 50, 63, 64],
    [0, 2, 5, 6, 13, 18, 19, 23, 39, 41, 47, 49, 50, 54, 56, 65],
    [0, 4, 7, 11, 12, 23, 25, 26, 28, 29, 34, 36, 38, 44, 54, 58],
    [0, 3, 4, 15, 18, 19, 20, 21, 28, 29, 32, 41, 52, 60, 62, 67],
    [0, 1, 10, 15, 17, 18, 23, 25, 27, 34, 38, 39, 43, 49, 57, 67],
    [0, 1, 10, 26, 30, 37, 38, 39, 43, 45, 49, 56, 59, 61, 62, 66],
    [0, 1, 17, 18, 21, 23, 27, 34, 38, 41, 43, 49, 52, 57, 59, 62],
    [0, 1, 3, 4, 9, 11, 17, 20, 32, 41, 47, 50, 52, 54, 59, 69],
    [0, 3, 13, 17, 19, 28, 29, 40, 47, 48, 50, 53, 55, 62, 68, 72],
    [0, 6, 10, 13, 15, 22, 23, 25, 38, 39, 43, 49, 53, 54, 57, 60, 62],
    [0, 1, 3, 7, 8, 10, 16, 18, 24, 34, 45, 51, 54, 56, 59, 63, 70],
    [0, 9, 12, 26, 28, 31, 38, 39, 41, 42, 43, 48, 49, 61, 63, 67, 72],
    [0, 1, 3, 4, 8, 10, 12, 20, 22, 38, 49, 52, 53, 56, 58, 62, 64],
    [0, 3, 9, 12, 14, 17, 20, 22, 23, 27, 30, 42, 49, 61, 65, 66, 67],
    [0, 3, 12, 13, 17, 19, 20, 27, 28, 30, 32, 42, 48, 53, 68, 70, 74],
    [0, 13, 14, 17, 19, 23, 28, 29, 32, 40, 48, 50, 55, 62, 73, 75, 79],
    [0, 1, 4, 5, 16, 25, 26, 31, 33, 44, 46, 49, 60, 68, 72, 74, 80],
    [0, 1, 7, 11, 12, 23, 24, 26, 28, 31, 39, 40, 46, 49, 53, 63, 74],
    [0, 1, 3, 7, 8, 9, 11, 12, 25, 29, 31, 41, 45, 52, 60, 65, 67, 77],
    [0, 2, 12, 15, 17, 23, 25, 26, 33, 38, 39, 42, 47, 53, 67, 68, 72, 79],
    [0, 2, 3, 6, 8, 15, 18, 20, 44, 49, 54, 55, 62, 63, 65, 68, 72, 76],
    [0, 2, 11, 17, 27, 28, 31, 33, 40, 41, 46, 48, 50, 52, 61, 78, 83, 85],
    [0, 1, 6, 8, 17, 19, 20, 24, 27, 42, 45, 49, 55, 58, 59, 64, 75, 79],
    [0, 2, 9, 17, 29, 30, 46, 49, 50, 52, 56, 64, 74, 75, 80, 81, 83, 85],
    [0, 6, 7, 10, 20, 27, 28, 47, 48, 52, 55, 60, 64, 66, 70, 71, 86, 87],
    [0, 12, 18, 21, 27, 29, 31, 32, 34, 46, 49, 52, 53, 57, 65, 76, 81, 82],
    [0, 1, 5, 17, 22, 30, 31, 36, 46, 48, 51, 58, 64, 73, 81, 83, 84, 85],
    [0, 10, 17, 28, 32, 38, 40, 43, 45, 47, 63, 68, 69, 71, 72, 82, 83, 88],
    [0, 4, 5, 7, 11, 12, 25, 28, 34, 35, 36, 38, 44, 49, 50, 53, 70, 75, 85],
    [0, 20, 22, 27, 30, 33, 37, 38, 45, 55, 59, 61, 64, 65, 78, 80, 85, 87],
    [0, 3, 9, 10, 20, 22, 23, 25, 33, 37, 38, 42, 49, 54, 61, 63, 67, 69, 94],
    [0, 8, 15, 17, 35, 37, 38, 39, 42, 62, 66, 71, 72, 78, 83, 85, 93, 94],
    [0, 10, 13, 14, 21, 23, 27, 30, 35, 38, 39, 45, 50, 56, 58, 76, 88, 91, 92],
    [0, 1, 21, 25, 28, 30, 43, 46, 51, 60, 66, 70, 79, 80, 82, 85, 91, 92, 93],
    [0, 3, 10, 12, 30, 32, 38, 42, 45, 47, 61, 63, 68, 69, 74, 82, 83, 85, 86],
    [0, 4, 5, 9, 12, 28, 31, 33, 39, 42, 46, 48, 58, 59, 60, 67, 83, 90, 99]][m]?).getD []

/-- Certificate subset `tableCertificate m ⊆ ZMod m` obtained by casting `tableCertificateList m`
into `ZMod m`. -/
@[expose] def tableCertificate (m : ℕ) : Finset (ZMod m) :=
  (tableCertificateList m).toFinset.image (Nat.cast : ℕ → ZMod m)

/-- Definitional unfolding of `tableCertificate`. -/
theorem tableCertificate_def (m : ℕ) :
    tableCertificate m = (tableCertificateList m).toFinset.image (Nat.cast : ℕ → ZMod m) :=
  rfl

/-- Displayed certificate cardinality $|\mathcal{A}|$ for $1 \le m \le 100$ (`0` outside
`1 ≤ m ≤ 100`). -/
@[expose] def tableCardValue (m : ℕ) : ℕ :=
  ([0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9,
    9, 10, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 14, 14, 14, 14, 14,
    14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17,
    17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 18, 19, 18, 19, 19, 19,
    19][m]?).getD 0

/-- Displayed modular Ruzsa bound $R_m$ for $1 \le m \le 100$ (`1` at `m = 1` and `0` outside
`1 ≤ m ≤ 100`). -/
@[expose] def tableRuzsaValue (m : ℕ) : ℕ :=
  ([0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 6,
    6, 6, 6, 6, 5, 6, 4, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 6, 6][m]?).getD 0

/-! ### 2. Fast Kernel-Safe Certificate Verifier and Soundness (`2 ≤ m ≤ 100`) -/

private def isStrictlyIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyIncreasing (b :: rest)

private lemma forall_gt_of_isStrictlyIncreasing :
    ∀ {a : ℕ} {xs : List ℕ}, isStrictlyIncreasing (a :: xs) = true → ∀ x ∈ xs, a < x
  | _, [], _, _, hx => by simp at hx
  | a, b :: rest, h, x, hx => by
    simp only [isStrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (forall_gt_of_isStrictlyIncreasing h.2 x hx')

private lemma nodup_of_isStrictlyIncreasing :
    ∀ {L : List ℕ}, isStrictlyIncreasing L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have hgt := forall_gt_of_isStrictlyIncreasing h
    simp only [isStrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun ha ↦ lt_irrefl a (hgt a ha), nodup_of_isStrictlyIncreasing h.2⟩

private inductive RadTrie where
  | empty : RadTrie
  | node : ℕ → RadTrie → RadTrie → RadTrie

private def trieLookup : ℕ → RadTrie → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .node c _ _, _ => c
  | d + 1, .node _ l r, k =>
    if k % 2 = 0 then trieLookup d l (k / 2) else trieLookup d r (k / 2)

private def trieInc : ℕ → RadTrie → ℕ → RadTrie
  | 0, .empty, _ => .node 1 .empty .empty
  | 0, .node c l r, _ => .node (c + 1) l r
  | d + 1, .empty, k =>
    if k % 2 = 0 then .node 0 (trieInc d .empty (k / 2)) .empty
    else .node 0 .empty (trieInc d .empty (k / 2))
  | d + 1, .node c l r, k =>
    if k % 2 = 0 then .node c (trieInc d l (k / 2)) r
    else .node c l (trieInc d r (k / 2))

private def trieMerge : RadTrie → RadTrie → RadTrie
  | .empty, t₂ => t₂
  | t₁, .empty => t₁
  | .node c₁ l₁ r₁, .node c₂ l₂ r₂ =>
    .node (c₁ + c₂) (trieMerge l₁ l₂) (trieMerge r₁ r₂)

private lemma trieLookup_trieInc :
    ∀ (d : ℕ) (t : RadTrie) (k q : ℕ), k < 2 ^ d → q < 2 ^ d →
      trieLookup d (trieInc d t k) q = trieLookup d t q + if q = k then 1 else 0
  | 0, t, k, q, hk, hq => by
    have hk0 : k = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hk0; subst hq0
    cases t <;> simp [trieInc, trieLookup]
  | d + 1, t, k, q, hk, hq => by
    have hk' : k / 2 < 2 ^ d := by rw [pow_succ'] at hk; omega
    have hq' : q / 2 < 2 ^ d := by rw [pow_succ'] at hq; omega
    cases t with
    | empty =>
      simp only [trieInc, trieLookup, zero_add]
      by_cases hk2 : k % 2 = 0 <;> by_cases hq2 : q % 2 = 0
      · have heq : (q = k) ↔ (q / 2 = k / 2) := ⟨fun h ↦ by rw [h], fun h ↦ by omega⟩
        simp [hk2, hq2, trieLookup, trieLookup_trieInc d .empty _ _ hk' hq', heq]
      · have hne : q ≠ k := by omega
        simp [hk2, hq2, trieLookup, hne]
      · have hne : q ≠ k := by omega
        simp [hk2, hq2, trieLookup, hne]
      · have heq : (q = k) ↔ (q / 2 = k / 2) := ⟨fun h ↦ by rw [h], fun h ↦ by omega⟩
        simp [hk2, hq2, trieLookup, trieLookup_trieInc d .empty _ _ hk' hq', heq]
    | node c l r =>
      simp only [trieInc, trieLookup]
      by_cases hk2 : k % 2 = 0 <;> by_cases hq2 : q % 2 = 0
      · have heq : (q = k) ↔ (q / 2 = k / 2) := ⟨fun h ↦ by rw [h], fun h ↦ by omega⟩
        simp [hk2, hq2, trieLookup, trieLookup_trieInc d l _ _ hk' hq', heq]
      · have hne : q ≠ k := by omega
        simp [hk2, hq2, trieLookup, hne]
      · have hne : q ≠ k := by omega
        simp [hk2, hq2, trieLookup, hne]
      · have heq : (q = k) ↔ (q / 2 = k / 2) := ⟨fun h ↦ by rw [h], fun h ↦ by omega⟩
        simp [hk2, hq2, trieLookup, trieLookup_trieInc d r _ _ hk' hq', heq]

private lemma trieLookup_trieMerge :
    ∀ (d : ℕ) (t₁ t₂ : RadTrie) (q : ℕ),
      trieLookup d (trieMerge t₁ t₂) q = trieLookup d t₁ q + trieLookup d t₂ q
  | _, .empty, t₂, _ => by simp [trieMerge, trieLookup]
  | _, .node _ _ _, .empty, _ => by simp [trieMerge, trieLookup]
  | 0, .node c₁ l₁ r₁, .node c₂ l₂ r₂, _ => by simp [trieMerge, trieLookup]
  | d + 1, .node c₁ l₁ r₁, .node c₂ l₂ r₂, q => by
    simp only [trieMerge, trieLookup]
    split_ifs
    · exact trieLookup_trieMerge d l₁ l₂ (q / 2)
    · exact trieLookup_trieMerge d r₁ r₂ (q / 2)

private def sumsModList (m : ℕ) (L : List ℕ) : List ℕ :=
  L.flatMap fun a ↦ L.map fun b ↦ (a + b) % m

private def rowSumsTrie (m a : ℕ) (L : List ℕ) : RadTrie :=
  L.foldr (fun b acc ↦ trieInc 7 acc ((a + b) % m)) .empty

private def fullSumsTrie (m : ℕ) (L : List ℕ) : RadTrie :=
  L.foldr (fun a acc ↦ trieMerge (rowSumsTrie m a L) acc) .empty

private lemma trieLookup_rowSumsTrie {m a v : ℕ} (hm0 : 0 < m) (hm128 : m ≤ 128) (hv : v < 128)
    (L : List ℕ) :
    trieLookup 7 (rowSumsTrie m a L) v = (L.map fun b ↦ (a + b) % m).count v := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    have hmod : (a + b) % m < 2 ^ 7 := (Nat.mod_lt _ hm0).trans_le hm128
    have hv' : v < 2 ^ 7 := hv
    rw [rowSumsTrie, List.foldr_cons, trieLookup_trieInc 7 _ _ v hmod hv', ← rowSumsTrie, ih,
      List.map_cons]
    by_cases heq : (a + b) % m = v
    · simp [heq, List.count_cons_self]
    · have hne : v ≠ (a + b) % m := Ne.symm heq
      simp [hne, List.count_cons_of_ne heq]

private lemma trieLookup_foldr_rowSumsTrie {m v : ℕ} (hm0 : 0 < m) (hm128 : m ≤ 128)
    (hv : v < 128) (L₁ L₂ : List ℕ) :
    trieLookup 7 (L₁.foldr (fun a acc ↦ trieMerge (rowSumsTrie m a L₂) acc) .empty) v =
      (L₁.flatMap fun a ↦ L₂.map fun b ↦ (a + b) % m).count v := by
  induction L₁ with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldr_cons, trieLookup_trieMerge, trieLookup_rowSumsTrie hm0 hm128 hv L₂, ih,
      List.flatMap_cons, List.count_append]

private lemma trieLookup_fullSumsTrie {m v : ℕ} (hm0 : 0 < m) (hm128 : m ≤ 128) (hv : v < 128)
    (L : List ℕ) :
    trieLookup 7 (fullSumsTrie m L) v = (sumsModList m L).count v :=
  trieLookup_foldr_rowSumsTrie hm0 hm128 hv L L

private lemma count_map_eq_card_filter_toFinset {L : List ℕ} (hnd : L.Nodup) (g : ℕ → ℕ) (v : ℕ) :
    (L.map g).count v = #(L.toFinset.filter fun b ↦ g b = v) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hnd
    have hb_fin : b ∉ bs.toFinset := by simpa using hb
    rw [List.toFinset_cons, Finset.filter_insert]
    by_cases hgb : g b = v
    · simp only [List.map_cons, hgb, List.count_cons_self, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hb_fin]), ih hbs]
    · simp only [List.map_cons, List.count_cons_of_ne hgb, hgb, ↓reduceIte]
      exact ih hbs

private lemma count_flatMap_map_eq_card_filter_product {L₁ L₂ : List ℕ} (hnd₁ : L₁.Nodup)
    (hnd₂ : L₂.Nodup) (f : ℕ → ℕ → ℕ) (v : ℕ) :
    (L₁.flatMap fun a ↦ L₂.map fun b ↦ f a b).count v =
      #((L₁.toFinset ×ˢ L₂.toFinset).filter fun p ↦ f p.1 p.2 = v) := by
  induction L₁ with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd₁
    have ha_fin : a ∉ as.toFinset := by simpa using ha
    rw [List.flatMap_cons, List.count_append, count_map_eq_card_filter_toFinset hnd₂ (f a) v,
      ih has]
    have hsplit : ((a :: as).toFinset ×ˢ L₂.toFinset).filter (fun p ↦ f p.1 p.2 = v) =
        (({a} ×ˢ L₂.toFinset).filter fun p ↦ f p.1 p.2 = v) ∪
          ((as.toFinset ×ˢ L₂.toFinset).filter fun p ↦ f p.1 p.2 = v) := by
      ext ⟨x, y⟩
      simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton]
      tauto
    have hdisj : Disjoint (({a} ×ˢ L₂.toFinset).filter fun p ↦ f p.1 p.2 = v)
        ((as.toFinset ×ˢ L₂.toFinset).filter fun p ↦ f p.1 p.2 = v) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
      exact ha_fin (hp1.1.1 ▸ hp2.1.1)
    have hcard_left : #(L₂.toFinset.filter fun b ↦ f a b = v) =
        #(({a} ×ˢ L₂.toFinset).filter fun p ↦ f p.1 p.2 = v) := by
      refine Finset.card_nbij' (fun b ↦ (a, b)) Prod.snd ?_ ?_ (fun _ _ ↦ rfl) ?_
      · intro b hb; simpa using hb
      · rintro ⟨x, y⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton] at hp ⊢
        exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
      · rintro ⟨x, y⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton] at hp
        exact Prod.ext hp.1.1.symm rfl
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_left]

private lemma addConvolution_image_natCast_eq_sumsModList_count {m : ℕ} [NeZero m] {L : List ℕ}
    (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < m) (y : ZMod m) :
    (L.toFinset.image (Nat.cast : ℕ → ZMod m)).addConvolution
        (L.toFinset.image (Nat.cast : ℕ → ZMod m)) y =
      (sumsModList m L).count y.val := by
  let S := L.toFinset
  let A := S.image (Nat.cast : ℕ → ZMod m)
  change A.addConvolution A y = (sumsModList m L).count y.val
  rw [sumsModList, count_flatMap_map_eq_card_filter_product hnd hnd (fun a b ↦ (a + b) % m) y.val,
    ← Finset.card_add_eq]
  refine Finset.card_nbij' (fun q ↦ (q.1.val, q.2.val))
      (fun p ↦ ((p.1 : ZMod m), (p.2 : ZMod m))) ?_ ?_
      (fun q _ ↦ Prod.ext (ZMod.natCast_zmod_val q.1) (ZMod.natCast_zmod_val q.2)) ?_
  · rintro ⟨q₁, q₂⟩ hq
    simp only [A, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, List.mem_toFinset] at hq ⊢
    obtain ⟨⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩, hsum⟩ := hq
    rw [ZMod.val_natCast_of_lt (hlt a₁ ha₁), ZMod.val_natCast_of_lt (hlt a₂ ha₂)]
    have hval := congrArg ZMod.val hsum
    rw [← Nat.cast_add, ZMod.val_natCast] at hval
    exact ⟨⟨ha₁, ha₂⟩, hval⟩
  · rintro ⟨p₁, p₂⟩ hp
    simp only [A, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, List.mem_toFinset] at hp ⊢
    refine ⟨⟨⟨p₁, hp.1.1, rfl⟩, ⟨p₂, hp.1.2, rfl⟩⟩, ?_⟩
    calc
      (p₁ : ZMod m) + (p₂ : ZMod m) = ((p₁ + p₂ : ℕ) : ZMod m) := (Nat.cast_add p₁ p₂).symm
      _ = (((p₁ + p₂) % m : ℕ) : ZMod m) := (ZMod.natCast_mod (p₁ + p₂) m).symm
      _ = (y.val : ZMod m) := by rw [hp.2]
      _ = y := ZMod.natCast_zmod_val y
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hp
    exact Prod.ext (ZMod.val_natCast_of_lt (hlt p₁ hp.1.1))
      (ZMod.val_natCast_of_lt (hlt p₂ hp.1.2))

private def checkCertRow (m card r : ℕ) (L : List ℕ) : Bool :=
  let t := fullSumsTrie m L
  isStrictlyIncreasing L &&
    decide (L.length = card) &&
    L.all (fun a ↦ decide (a < m)) &&
    (List.range m).all (fun v ↦ let c := trieLookup 7 t v; decide (1 ≤ c ∧ c ≤ r))

private lemma checkCertRow_sound {m card r : ℕ} [NeZero m] (hm128 : m ≤ 128) {L : List ℕ}
    (h : checkCertRow m card r L = true) :
    #(L.toFinset.image (Nat.cast : ℕ → ZMod m)) = card ∧
      ((L.toFinset.image (Nat.cast : ℕ → ZMod m) : Finset (ZMod m)) :
        Set (ZMod m)).IsBoundedAddBasis r := by
  simp only [checkCertRow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hinc, hlen⟩, hlt⟩, hsums⟩ := h
  have hnd : L.Nodup := nodup_of_isStrictlyIncreasing hinc
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod m) (L.toFinset : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, List.mem_toFinset] at ha hb
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] at hval
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd, hlen]
  · rw [Set.isBoundedAddBasis_coe_iff]
    intro y
    have hy_lt : y.val < m := ZMod.val_lt y
    rw [addConvolution_image_natCast_eq_sumsModList_count hnd hlt y,
      ← trieLookup_fullSumsTrie (NeZero.pos m) hm128 (hy_lt.trans_le hm128) L]
    exact hsums y.val hy_lt

private def checkTableRow (m : ℕ) : Bool :=
  checkCertRow m (tableCardValue m) (tableRuzsaValue m) (tableCertificateList m)

private lemma checkTableRow_2_20 : ∀ m ∈ Finset.Icc 2 20, checkTableRow m = true := by decide
private lemma checkTableRow_21_40 : ∀ m ∈ Finset.Icc 21 40, checkTableRow m = true := by decide
private lemma checkTableRow_41_60 : ∀ m ∈ Finset.Icc 41 60, checkTableRow m = true := by decide
private lemma checkTableRow_61_80 : ∀ m ∈ Finset.Icc 61 80, checkTableRow m = true := by decide
private lemma checkTableRow_81_100 : ∀ m ∈ Finset.Icc 81 100, checkTableRow m = true := by decide

private lemma checkTableRow_of_Icc_2_100 {m : ℕ} (hm2 : 2 ≤ m) (hm100 : m ≤ 100) :
    checkTableRow m = true := by
  rcases le_or_gt m 20 with h20 | h20
  · exact checkTableRow_2_20 m (Finset.mem_Icc.mpr ⟨hm2, h20⟩)
  · rcases le_or_gt m 40 with h40 | h40
    · exact checkTableRow_21_40 m (Finset.mem_Icc.mpr ⟨by omega, h40⟩)
    · rcases le_or_gt m 60 with h60 | h60
      · exact checkTableRow_41_60 m (Finset.mem_Icc.mpr ⟨by omega, h60⟩)
      · rcases le_or_gt m 80 with h80 | h80
        · exact checkTableRow_61_80 m (Finset.mem_Icc.mpr ⟨by omega, h80⟩)
        · exact checkTableRow_81_100 m (Finset.mem_Icc.mpr ⟨by omega, hm100⟩)

/-- For every modulus `2 ≤ m ≤ 100`, the modular certificate subset `tableCertificate m ⊆ ZMod m`
has cardinality equal to `tableCardValue m`. -/
theorem card_tableCertificate {m : ℕ} (hm2 : 2 ≤ m) (hm100 : m ≤ 100) :
    #(tableCertificate m) = tableCardValue m := by
  have : NeZero m := ⟨by omega⟩
  exact (checkCertRow_sound (by omega) (checkTableRow_of_Icc_2_100 hm2 hm100)).1

/-- For every modulus `2 ≤ m ≤ 100`, `tableCertificate m ⊆ ZMod m` is a `tableRuzsaValue m`-bounded
additive basis of `ZMod m`. -/
theorem isBoundedAddBasis_tableCertificate {m : ℕ} (hm2 : 2 ≤ m) (hm100 : m ≤ 100) :
    ((tableCertificate m : Finset (ZMod m)) : Set (ZMod m)).IsBoundedAddBasis
      (tableRuzsaValue m) := by
  have : NeZero m := ⟨by omega⟩
  exact (checkCertRow_sound (by omega) (checkTableRow_of_Icc_2_100 hm2 hm100)).2

/-- For every modulus `2 ≤ m ≤ 100`, the modular Ruzsa number `ZMod.ruzsaNumber m` is bounded above
by `tableRuzsaValue m`. -/
theorem ruzsaNumber_le_tableRuzsaValue {m : ℕ} [NeZero m] (hm2 : 2 ≤ m) (hm100 : m ≤ 100) :
    ZMod.ruzsaNumber m ≤ tableRuzsaValue m :=
  (isBoundedAddBasis_tableCertificate hm2 hm100).ruzsaNumber_le

/-! ### 3. Exact Ruzsa Numbers for All `46 ≤ m ≤ 100` -/

private lemma tableRuzsaValue_eq_six_of_Icc_46_100 {m : ℕ} (hm46 : 46 ≤ m) (hm100 : m ≤ 100) :
    tableRuzsaValue m = 6 := by
  have h : ∀ n ∈ Finset.Icc 46 100, tableRuzsaValue n = 6 := by decide
  exact h m (Finset.mem_Icc.mpr ⟨hm46, hm100⟩)

/-- For every modulus `46 ≤ m ≤ 100`, the modular Ruzsa number `ZMod.ruzsaNumber m` is exactly
`6`. -/
theorem ruzsaNumber_eq_six_of_Icc_46_100 {m : ℕ} [NeZero m] (hm46 : 46 ≤ m) (hm100 : m ≤ 100) :
    ZMod.ruzsaNumber m = 6 := by
  have hlow : 6 ≤ ZMod.ruzsaNumber m := six_le_ruzsaNumber_of_gt_45 (by omega)
  have hhigh : ZMod.ruzsaNumber m ≤ 6 := by
    rw [← tableRuzsaValue_eq_six_of_Icc_46_100 hm46 hm100]
    exact ruzsaNumber_le_tableRuzsaValue (by omega) hm100
  omega

/-- For every modulus `46 ≤ m ≤ 100`, the verified certificate `tableCertificate m` belongs to the
extremal Ruzsa basis family `extremalBases m`. -/
theorem tableCertificate_mem_extremalBases_of_Icc_46_100 {m : ℕ} [NeZero m] (hm46 : 46 ≤ m)
    (hm100 : m ≤ 100) :
    tableCertificate m ∈ extremalBases m := by
  rw [mem_extremalBases, ruzsaNumber_eq_six_of_Icc_46_100 hm46 hm100,
    ← tableRuzsaValue_eq_six_of_Icc_46_100 hm46 hm100]
  exact isBoundedAddBasis_tableCertificate (by omega) hm100

/-! ### 4. Multiplicity-Profile Obstructions, `4 ≤ R_m` for `m ≥ 8`, and Exact Values (`r ≤ 4`) -/

/-- Strengthened multiplicity-profile necessary conditions for an `r`-bounded additive basis
`A ⊆ ZMod m` (`m ≥ 2`), combining partition, mean, parity, Euclidean quotient-remainder energy,
and the cleared-denominator Lev--Sárközy variance inequality
`(m - 1) * #A ^ 4 + #A ^ 2 * (m - #A) ^ 2 ≤ m * (m - 1) * ∑ i ∈ Icc 1 r, i ^ 2 * f i`. -/
theorem exists_levSarkozy_profile_of_isBoundedAddBasis {m r : ℕ} [NeZero m] (hm : 2 ≤ m)
    {A : Finset (ZMod m)} (hA : (A : Set (ZMod m)).IsBoundedAddBasis r) :
    2 * m ≤ #A * (#A + 1) ∧
      #A ^ 2 ≤ r * m ∧
      ∃ f : ℕ → ℕ,
        (∑ i ∈ Finset.Icc 1 r, f i = m) ∧
        (∑ i ∈ Finset.Icc 1 r, i * f i = #A ^ 2) ∧
        (∑ i ∈ (Finset.Icc 1 r).filter Odd, f i ≤ #A) ∧
        (Odd m → ∑ i ∈ (Finset.Icc 1 r).filter Odd, f i = #A) ∧
        #A ^ 2 + ((#A ^ 2 - #A) / (m - 1)) ^ 2 * (m - 1) +
            (2 * ((#A ^ 2 - #A) / (m - 1)) + 1) * ((#A ^ 2 - #A) % (m - 1)) ≤
          ∑ i ∈ Finset.Icc 1 r, i ^ 2 * f i ∧
        (m - 1) * #A ^ 4 + #A ^ 2 * (m - #A) ^ 2 ≤
          m * (m - 1) * ∑ i ∈ Finset.Icc 1 r, i ^ 2 * f i := by
  have h1lt : Fact (1 < m) := ⟨by omega⟩
  have hcard1 : 2 * m ≤ #A * (#A + 1) := by
    simpa [ZMod.card] using two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA
  have hcard2 : #A ^ 2 ≤ r * m := by
    simpa [ZMod.card] using card_sq_le_mul_card_of_isBoundedAddBasis hA
  have hA_le_m : #A ≤ m := by simpa [ZMod.card] using Finset.card_le_univ A
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  let f : ℕ → ℕ := fun i ↦ #(Finset.univ.filter fun n : ZMod m ↦ A.addConvolution A n = i)
  have hmem_Icc : ∀ n : ZMod m, A.addConvolution A n ∈ Finset.Icc 1 r :=
    fun n ↦ Finset.mem_Icc.mpr (hA n)
  have hsum_f : ∑ i ∈ Finset.Icc 1 r, f i = m := by
    dsimp [f]
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_eq_self.mpr fun n _ ↦ hmem_Icc n, Finset.card_univ, ZMod.card]
  have hsum_weight : ∀ g : ℕ → ℕ,
      ∑ i ∈ Finset.Icc 1 r, g i * f i = ∑ n : ZMod m, g (A.addConvolution A n) := fun g ↦
    calc
      ∑ i ∈ Finset.Icc 1 r, g i * f i
        = ∑ i ∈ Finset.Icc 1 r, ∑ n ∈ Finset.univ.filter (fun n ↦ A.addConvolution A n = i),
            g (A.addConvolution A n) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_congr rfl fun n hn ↦ congrArg g (Finset.mem_filter.mp hn).2,
            Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ n : ZMod m, g (A.addConvolution A n) :=
          Finset.sum_fiberwise_of_maps_to (fun n _ ↦ hmem_Icc n) (fun n ↦ g (A.addConvolution A n))
  have hsum_odd_eq : ∑ i ∈ (Finset.Icc 1 r).filter Odd, f i =
      #(Finset.univ.filter fun n : ZMod m ↦ Odd (A.addConvolution A n)) := by
    dsimp [f]; rw [Finset.sum_card_fiberwise_eq_card_filter]; congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmem_Icc n, h⟩⟩
  let E : ℕ := ∑ i ∈ Finset.Icc 1 r, i ^ 2 * f i
  have hsum_sq : E = ∑ n : ZMod m, (A.addConvolution A n) ^ 2 := hsum_weight fun i ↦ i ^ 2
  have hls : (m - 1) * #A ^ 4 + #A ^ 2 * (m - #A) ^ 2 ≤ m * (m - 1) * E := by
    have hms := lev_sarkozy_mean_shift A ((#A : ℝ) ^ 2 / Fintype.card (ZMod m))
    rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero, sum_addConvolution_sub_mean_sq_eq,
      ZMod.card] at hms
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left hms
      (show (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) by positivity)
    have hE_cast : (∑ n : ZMod m, (A.addConvolution A n : ℝ) ^ 2) = (E : ℝ) := by
      exact_mod_cast hsum_sq.symm
    have hL : (m : ℝ) * ((m : ℝ) - 1) *
        ((#A : ℝ) ^ 2 * ((m : ℝ) - #A) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) =
        (#A : ℝ) ^ 2 * ((m : ℝ) - #A) ^ 2 := by field_simp
    have hR : (m : ℝ) * ((m : ℝ) - 1) * ((E : ℝ) - (#A : ℝ) ^ 4 / (m : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) * (E : ℝ) - ((m : ℝ) - 1) * (#A : ℝ) ^ 4 := by field_simp
    rw [hE_cast, hL, hR] at hmul
    have hreal : (((m - 1) * #A ^ 4 + #A ^ 2 * (m - #A) ^ 2 : ℕ) : ℝ) ≤
        ((m * (m - 1) * E : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub hA_le_m]
      linarith
    exact_mod_cast hreal
  refine ⟨hcard1, hcard2, f, hsum_f,
    (hsum_weight fun i ↦ i).trans (card_sq_eq_sum_addConvolution A).symm, ?_, ?_, ?_, hls⟩
  · rw [hsum_odd_eq]; exact card_filter_odd_addConvolution_le_card A
  · intro hodd_m; rw [hsum_odd_eq]; exact card_filter_odd_addConvolution_eq_card_of_odd hodd_m A
  · change _ ≤ E; rw [hsum_sq]; simpa [ZMod.card] using sum_sq_addConvolution_ge_quot_rem A

/-- Decidable multiplicity-profile obstruction criterion: if `2 ≤ m` and no cardinality
`k ∈ Icc 1 m` and bounded multiplicity histogram `g : Fin r → Fin (m + 1)` (representing
`f (j + 1) = (g j).val` on `1 ≤ i ≤ r`) satisfy the partition, mean, parity, quotient-remainder,
and cleared-denominator Lev--Sárközy variance conditions, then `ZMod m` admits no `r`-bounded
additive basis. -/
theorem not_exists_isBoundedAddBasis_of_profileObstruction {m r : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hobs : ∀ k ∈ Finset.Icc 1 m, 2 * m ≤ k * (k + 1) → k ^ 2 ≤ r * m →
      ∀ g : Fin r → Fin (m + 1),
        ∑ j : Fin r, (g j).val = m →
        ∑ j : Fin r, (j.val + 1) * (g j).val = k ^ 2 →
        ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ Odd (j.val + 1)), (g j).val ≤ k →
        (Odd m → ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ Odd (j.val + 1)), (g j).val = k) →
        k ^ 2 + ((k ^ 2 - k) / (m - 1)) ^ 2 * (m - 1) +
            (2 * ((k ^ 2 - k) / (m - 1)) + 1) * ((k ^ 2 - k) % (m - 1)) ≤
          ∑ j : Fin r, (j.val + 1) ^ 2 * (g j).val →
        (m - 1) * k ^ 4 + k ^ 2 * (m - k) ^ 2 ≤
          m * (m - 1) * ∑ j : Fin r, (j.val + 1) ^ 2 * (g j).val → False) :
    ¬ ∃ A : Finset (ZMod m), (A : Set (ZMod m)).IsBoundedAddBasis r := by
  rintro ⟨A, hA⟩
  obtain ⟨hk1, hk2, f, hf1, hf2, hf3, hf4, hf5, hf6⟩ :=
    exists_levSarkozy_profile_of_isBoundedAddBasis hm hA
  have hk_pos : 1 ≤ #A := by
    by_contra h0
    have : #A = 0 := by omega
    nlinarith
  have hk_le : #A ≤ m := by simpa [ZMod.card] using Finset.card_le_univ A
  have hf_le : ∀ j : Fin r, f (j.val + 1) < m + 1 := fun j ↦ by
    have hj_mem : j.val + 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle := Finset.single_le_sum (f := f) (fun i _ ↦ Nat.zero_le (f i)) hj_mem
    omega
  let g : Fin r → Fin (m + 1) := fun j ↦ ⟨f (j.val + 1), hf_le j⟩
  have hsum_eq : ∀ w : ℕ → ℕ,
      ∑ j : Fin r, w (j.val + 1) * (g j).val = ∑ i ∈ Finset.Icc 1 r, w i * f i := fun w ↦
    Finset.sum_bij (fun (j : Fin r) _ ↦ j.val + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ ⟨⟨i - 1, by rw [Finset.mem_Icc] at hi; omega⟩, Finset.mem_univ _,
        Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1⟩)
      (fun _ _ ↦ rfl)
  have hsum1 : ∑ j : Fin r, (g j).val = m := by
    simpa using (hsum_eq fun _ ↦ 1).trans (by simpa using hf1)
  have hodd_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ Odd (j.val + 1)), (g j).val =
      ∑ i ∈ (Finset.Icc 1 r).filter Odd, f i :=
    Finset.sum_bij (fun (j : Fin r) _ ↦ j.val + 1)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ by
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
        rw [Finset.mem_Icc] at hi1
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Nat.sub_add_cancel hi1.1] using hi2⟩, Nat.sub_add_cancel hi1.1⟩)
      (fun _ _ ↦ rfl)
  exact hobs #A (Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩) hk1 hk2 g hsum1
    ((hsum_eq id).trans hf2) (hodd_eq.trans_le hf3) (fun ho ↦ hodd_eq.trans (hf4 ho))
    (hf5.trans_eq (hsum_eq fun i ↦ i ^ 2).symm)
    (hf6.trans_eq (congrArg (m * (m - 1) * ·) (hsum_eq fun i ↦ i ^ 2).symm))

private lemma not_exists_isBoundedAddBasis_three_of_six_or_ge_eight {m : ℕ} [NeZero m]
    (hm : m = 6 ∨ 8 ≤ m) :
    ¬ ∃ A : Finset (ZMod m), (A : Set (ZMod m)).IsBoundedAddBasis 3 := by
  rintro ⟨A, hA⟩
  have hk_sq : (#A : ℤ) ^ 2 ≤ 3 * (m : ℤ) := by
    have h := card_sq_le_mul_card_of_isBoundedAddBasis hA
    rw [ZMod.card] at h; exact_mod_cast h
  have hU : ∑ n : ZMod m, (A.addConvolution A n : ℤ) ^ 2 ≤
      4 * (#A : ℤ) ^ 2 - 4 * (m : ℤ) + (#A : ℤ) := by
    have h := sum_sq_addConvolution_le_linear_of_isBoundedAddBasis hA
      (t := 4) (bEven := -4) (bOdd := -3) (by decide) (by decide)
    rw [ZMod.card] at h; linarith
  have hL1 : 4 * (#A : ℤ) ^ 2 - 3 * (#A : ℤ) - 2 * (m : ℤ) + 2 ≤
      ∑ n : ZMod m, (A.addConvolution A n : ℤ) ^ 2 := by
    have h := sum_sq_addConvolution_ge_linear A 1
    rw [ZMod.card] at h; linarith
  have hL2 : 6 * (#A : ℤ) ^ 2 - 5 * (#A : ℤ) - 6 * (m : ℤ) + 6 ≤
      ∑ n : ZMod m, (A.addConvolution A n : ℤ) ^ 2 := by
    have h := sum_sq_addConvolution_ge_linear A 2
    rw [ZMod.card] at h; linarith
  have hm_lt_two_k : m < 2 * #A := by
    have hz : (m : ℤ) < 2 * (#A : ℤ) := by linarith
    exact_mod_cast hz
  have hm_lt_12 : m < 12 := by
    have h12 : (m : ℤ) ^ 2 < 12 * (m : ℤ) := by
      have hz : (m : ℤ) < 2 * (#A : ℤ) := by exact_mod_cast hm_lt_two_k
      nlinarith
    have hm_pos : (0 : ℤ) < (m : ℤ) := by rcases hm with rfl | hm8 <;> omega
    exact_mod_cast (show (m : ℤ) < 12 by nlinarith)
  have hk_low : ((m / 2 + 1 : ℕ) : ℤ) ≤ (#A : ℤ) := by
    exact_mod_cast (show m / 2 + 1 ≤ #A by omega)
  have hcases : m = 6 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hk_low hk_sq hU hL2 <;> nlinarith

/-- Lower bound `4 ≤ ZMod.ruzsaNumber 6`. -/
theorem four_le_ruzsaNumber_six : 4 ≤ ZMod.ruzsaNumber 6 := by
  by_contra hlt
  obtain ⟨A, hA⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber 6
  exact not_exists_isBoundedAddBasis_three_of_six_or_ge_eight (Or.inl rfl)
    ⟨A, hA.mono_bound (by omega)⟩

/-- For every modulus `m ≥ 8`, no `3`-bounded additive basis exists in `ZMod m`, so
`4 ≤ ZMod.ruzsaNumber m`. -/
theorem four_le_ruzsaNumber_of_ge_eight {m : ℕ} [NeZero m] (hm : 8 ≤ m) :
    4 ≤ ZMod.ruzsaNumber m := by
  by_contra hlt
  obtain ⟨A, hA⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m
  exact not_exists_isBoundedAddBasis_three_of_six_or_ge_eight (Or.inr hm)
    ⟨A, hA.mono_bound (by omega)⟩

/-- For every modulus `2 ≤ m ≤ 15`, `ZMod.ruzsaNumber m` equals the displayed table value
`tableRuzsaValue m`. -/
theorem ruzsaNumber_eq_tableRuzsaValue_of_le_15 {m : ℕ} [NeZero m] (hm2 : 2 ≤ m)
    (hm15 : m ≤ 15) :
    ZMod.ruzsaNumber m = tableRuzsaValue m := by
  have hub := ruzsaNumber_le_tableRuzsaValue hm2 (by omega)
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m) with
    rfl | rfl | rfl | rfl | rfl | rfl | hm8
  · exact ZMod.ruzsaNumber_two
  · exact ZMod.ruzsaNumber_three
  · exact ZMod.ruzsaNumber_four
  · have hlb := three_le_ruzsaNumber (m := 5) (by decide)
    have hval : tableRuzsaValue 5 = 3 := rfl
    omega
  · have hlb := four_le_ruzsaNumber_six
    have hval : tableRuzsaValue 6 = 4 := rfl
    omega
  · have hlb := three_le_ruzsaNumber (m := 7) (by decide)
    have hval : tableRuzsaValue 7 = 3 := rfl
    omega
  · have hlb := four_le_ruzsaNumber_of_ge_eight hm8
    have htab : ∀ n ∈ Finset.Icc 8 15, tableRuzsaValue n = 4 := by decide
    have hval := htab m (Finset.mem_Icc.mpr ⟨hm8, hm15⟩)
    omega

/-- Exact value `ZMod.ruzsaNumber 19 = 4`. -/
theorem ruzsaNumber_19 : ZMod.ruzsaNumber 19 = 4 := by
  have hlb := four_le_ruzsaNumber_of_ge_eight (m := 19) (by decide)
  have hub := ruzsaNumber_le_tableRuzsaValue (m := 19) (by decide) (by decide)
  have hval : tableRuzsaValue 19 = 4 := rfl
  omega

/-- Exact value `ZMod.ruzsaNumber 37 = 4`. -/
theorem ruzsaNumber_37 : ZMod.ruzsaNumber 37 = 4 := by
  have hlb := four_le_ruzsaNumber_of_ge_eight (m := 37) (by decide)
  have hub := ruzsaNumber_le_tableRuzsaValue (m := 37) (by decide) (by decide)
  have hval : tableRuzsaValue 37 = 4 := rfl
  omega

/-! ### 5. Linear-Envelope Obstructions (`m = 42, 43, 44`) and Doubly-Even Parity Split
(`m = 36, 40`) -/

private def LinearFiveObstruction (m k : ℕ) : Prop :=
  2 * m ≤ k * (k + 1) → k ^ 2 ≤ 5 * m →
    let mz : ℤ := m
    let kz : ℤ := k
    min (6 * kz ^ 2 - 8 * mz + 3 * kz)
        (min (5 * kz ^ 2 - 4 * mz + 4 * kz) (7 * kz ^ 2 - 10 * mz + 4 * kz)) <
      max (max (kz ^ 2 + 3 * (kz ^ 2 - kz) - 2 * (mz - 1))
               (kz ^ 2 + 5 * (kz ^ 2 - kz) - 6 * (mz - 1)))
          (max (kz ^ 2 + 7 * (kz ^ 2 - kz) - 12 * (mz - 1))
               (kz ^ 2 + 9 * (kz ^ 2 - kz) - 20 * (mz - 1)))

private instance instDecidableLinearFiveObstruction (m k : ℕ) :
    Decidable (LinearFiveObstruction m k) := by
  unfold LinearFiveObstruction; infer_instance

private lemma not_isBoundedAddBasis_five_of_linearObstruction {m : ℕ} [NeZero m]
    {A : Finset (ZMod m)} (hA : (A : Set (ZMod m)).IsBoundedAddBasis 5)
    (hobs : LinearFiveObstruction m #A) : False := by
  let k : ℕ := #A
  have hlow : 2 * m ≤ k * (k + 1) := by
    simpa [k, ZMod.card] using two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA
  have hhigh : k ^ 2 ≤ 5 * m := by
    simpa [k, ZMod.card] using card_sq_le_mul_card_of_isBoundedAddBasis hA
  let E : ℤ := ∑ n : ZMod m, (A.addConvolution A n : ℤ) ^ 2
  let kz : ℤ := k
  let mz : ℤ := m
  have hU1 : E ≤ 6 * kz ^ 2 - 8 * mz + 3 * kz := by
    have h := sum_sq_addConvolution_le_linear_of_isBoundedAddBasis hA
      (t := 6) (bEven := -8) (bOdd := -5) (by decide) (by decide)
    rw [ZMod.card] at h; dsimp [E, kz, mz, k] at h ⊢; linarith
  have hU2 : E ≤ 5 * kz ^ 2 - 4 * mz + 4 * kz := by
    have h := sum_sq_addConvolution_le_linear_of_isBoundedAddBasis hA
      (t := 5) (bEven := -4) (bOdd := 0) (by decide) (by decide)
    rw [ZMod.card] at h; dsimp [E, kz, mz, k] at h ⊢; linarith
  have hU3 : E ≤ 7 * kz ^ 2 - 10 * mz + 4 * kz := by
    have h := sum_sq_addConvolution_le_linear_of_isBoundedAddBasis hA
      (t := 7) (bEven := -10) (bOdd := -6) (by decide) (by decide)
    rw [ZMod.card] at h; dsimp [E, kz, mz, k] at h ⊢; linarith
  have hL : ∀ q : ℤ, kz ^ 2 + (2 * q + 1) * (kz ^ 2 - kz) - q * (q + 1) * (mz - 1) ≤ E :=
    fun q ↦ by simpa [E, kz, mz, k, ZMod.card] using sum_sq_addConvolution_ge_linear A q
  have hstrict := hobs hlow hhigh
  dsimp only at hstrict
  have hE_le := le_min hU1 (le_min hU2 hU3)
  have hE_ge :
      max (max (kz ^ 2 + 3 * (kz ^ 2 - kz) - 2 * (mz - 1))
               (kz ^ 2 + 5 * (kz ^ 2 - kz) - 6 * (mz - 1)))
          (max (kz ^ 2 + 7 * (kz ^ 2 - kz) - 12 * (mz - 1))
               (kz ^ 2 + 9 * (kz ^ 2 - kz) - 20 * (mz - 1))) ≤ E :=
    max_le (max_le (by linarith [hL 1]) (by linarith [hL 2]))
      (max_le (by linarith [hL 3]) (by linarith [hL 4]))
  exact lt_irrefl E ((hE_le.trans_lt hstrict).trans_le hE_ge)

private lemma linearFiveObstruction_42_44 :
    ∀ m ∈ Finset.Icc 42 44, ∀ k ∈ Finset.Icc 9 14, LinearFiveObstruction m k := by decide

private lemma six_le_ruzsaNumber_of_Icc_42_44 {m : ℕ} [NeZero m] (hm42 : 42 ≤ m) (hm44 : m ≤ 44) :
    6 ≤ ZMod.ruzsaNumber m := by
  by_contra hlt
  obtain ⟨A, hA0⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m
  have hA : (A : Set (ZMod m)).IsBoundedAddBasis 5 := hA0.mono_bound (by omega)
  have hlow : 2 * m ≤ #A * (#A + 1) := by
    simpa [ZMod.card] using two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA
  have hhigh : #A ^ 2 ≤ 5 * m := by
    simpa [ZMod.card] using card_sq_le_mul_card_of_isBoundedAddBasis hA
  have hk9 : 9 ≤ #A := by
    by_contra h8
    have : #A ≤ 8 := by omega
    nlinarith
  have hk14 : #A ≤ 14 := by
    by_contra h15
    have : 15 ≤ #A := by omega
    nlinarith
  exact not_isBoundedAddBasis_five_of_linearObstruction hA
    (linearFiveObstruction_42_44 m (Finset.mem_Icc.mpr ⟨hm42, hm44⟩) #A
      (Finset.mem_Icc.mpr ⟨hk9, hk14⟩))

/-- Exact value `ZMod.ruzsaNumber 42 = 6`. -/
theorem ruzsaNumber_42 : ZMod.ruzsaNumber 42 = 6 := by
  have hlb := six_le_ruzsaNumber_of_Icc_42_44 (m := 42) le_rfl (by decide)
  have hub := ruzsaNumber_le_tableRuzsaValue (m := 42) (by decide) (by decide)
  have hval : tableRuzsaValue 42 = 6 := rfl
  omega

/-- Exact value `ZMod.ruzsaNumber 43 = 6`. -/
theorem ruzsaNumber_43 : ZMod.ruzsaNumber 43 = 6 := by
  have hlb := six_le_ruzsaNumber_of_Icc_42_44 (m := 43) (by decide) (by decide)
  have hub := ruzsaNumber_le_tableRuzsaValue (m := 43) (by decide) (by decide)
  have hval : tableRuzsaValue 43 = 6 := rfl
  omega

/-- Exact value `ZMod.ruzsaNumber 44 = 6`. -/
theorem ruzsaNumber_44 : ZMod.ruzsaNumber 44 = 6 := by
  have hlb := six_le_ruzsaNumber_of_Icc_42_44 (m := 44) (by decide) le_rfl
  have hub := ruzsaNumber_le_tableRuzsaValue (m := 44) (by decide) (by decide)
  have hval : tableRuzsaValue 44 = 6 := rfl
  omega

/-! #### Doubly-even modulus (`m = 4 * u`) parity and half-period shift decomposition -/

section DoublyEvenParity

private def parityCast (t : ℕ) : ZMod (2 * t) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 t) (ZMod 2)

private lemma zmod_two_dichotomy (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_ne_zero_iff (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by
  rcases zmod_two_dichotomy z with rfl | rfl
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (zero_ne_one h).elim⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

private lemma card_parity_fibers (t : ℕ) [NeZero t] :
    have _ : NeZero (2 * t) := ⟨by have := NeZero.pos t; omega⟩
    #(Finset.univ.filter fun x : ZMod (2 * t) ↦ parityCast t x = 0) = t ∧
      #(Finset.univ.filter fun x : ZMod (2 * t) ↦ parityCast t x = 1) = t := by
  have _ : NeZero (2 * t) := ⟨by have := NeZero.pos t; omega⟩
  let Ev := Finset.univ.filter fun x : ZMod (2 * t) ↦ parityCast t x = 0
  let Od := Finset.univ.filter fun x : ZMod (2 * t) ↦ parityCast t x = 1
  have hOd_eq : Od = Finset.univ.filter (fun x : ZMod (2 * t) ↦ ¬ parityCast t x = 0) := by
    ext x; simp [Od, zmod_two_ne_zero_iff]
  have hsum : #Ev + #Od = 2 * t := by
    dsimp [Ev]; rw [hOd_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have hbij : #Ev = #Od := by
    refine Finset.card_nbij' (fun x ↦ x + 1) (fun y ↦ y - 1) ?_ ?_
      (fun x _ ↦ add_sub_cancel_right x 1) (fun y _ ↦ sub_add_cancel y 1)
    · intro x hx
      simp only [Ev, Od, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        map_add, map_one] at hx ⊢
      rw [hx, zero_add]
    · intro y hy
      simp only [Ev, Od, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        map_sub, map_one] at hy ⊢
      rw [hy, sub_self]
  change #Ev = t ∧ #Od = t
  exact ⟨by omega, by omega⟩

private lemma sum_addConvolution_parity_filter {t : ℕ} [NeZero (2 * t)]
    (A B : Finset (ZMod (2 * t))) :
    (∑ g ∈ Finset.univ.filter (fun x : ZMod (2 * t) ↦ parityCast t x = 0), A.addConvolution B g =
        #(A.filter fun x ↦ parityCast t x = 0) * #(B.filter fun y ↦ parityCast t y = 0) +
          #(A.filter fun x ↦ parityCast t x = 1) * #(B.filter fun y ↦ parityCast t y = 1)) ∧
      (∑ g ∈ Finset.univ.filter (fun x : ZMod (2 * t) ↦ parityCast t x = 1), A.addConvolution B g =
        #(A.filter fun x ↦ parityCast t x = 0) * #(B.filter fun y ↦ parityCast t y = 1) +
          #(A.filter fun x ↦ parityCast t x = 1) * #(B.filter fun y ↦ parityCast t y = 0)) := by
  let A₀ := A.filter fun x ↦ parityCast t x = 0
  let A₁ := A.filter fun x ↦ parityCast t x = 1
  let B₀ := B.filter fun y ↦ parityCast t y = 0
  let B₁ := B.filter fun y ↦ parityCast t y = 1
  have hfib : ∀ c : ZMod 2,
      ∑ g ∈ Finset.univ.filter (fun x : ZMod (2 * t) ↦ parityCast t x = c), A.addConvolution B g =
        #((A ×ˢ B).filter fun p ↦ parityCast t (p.1 + p.2) = c) := fun c ↦ by
    simp_rw [← Finset.card_add_eq]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1; ext ⟨x, y⟩; simp
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h0 : ((A ×ˢ B).filter fun p ↦ parityCast t (p.1 + p.2) = 0) =
      (A₀ ×ˢ B₀) ∪ (A₁ ×ˢ B₁) := by
    ext ⟨x, y⟩
    simp only [A₀, A₁, B₀, B₁, Finset.mem_filter, Finset.mem_product, Finset.mem_union, map_add]
    rcases zmod_two_dichotomy (parityCast t x) with hx | hx <;>
      rcases zmod_two_dichotomy (parityCast t y) with hy | hy <;>
      simp [hx, hy, h11, h10, h01]
  have h1 : ((A ×ˢ B).filter fun p ↦ parityCast t (p.1 + p.2) = 1) =
      (A₀ ×ˢ B₁) ∪ (A₁ ×ˢ B₀) := by
    ext ⟨x, y⟩
    simp only [A₀, A₁, B₀, B₁, Finset.mem_filter, Finset.mem_product, Finset.mem_union, map_add]
    rcases zmod_two_dichotomy (parityCast t x) with hx | hx <;>
      rcases zmod_two_dichotomy (parityCast t y) with hy | hy <;>
      simp [hx, hy, h11, h10, h01]
  have hdisj0 : Disjoint (A₀ ×ˢ B₀) (A₁ ×ˢ B₁) := Finset.disjoint_left.mpr fun ⟨x, _⟩ hp1 hp2 ↦
    zero_ne_one ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2)
  have hdisj1 : Disjoint (A₀ ×ˢ B₁) (A₁ ×ˢ B₀) := Finset.disjoint_left.mpr fun ⟨x, _⟩ hp1 hp2 ↦
    zero_ne_one ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2)
  exact ⟨by rw [hfib 0, h0, Finset.card_union_of_disjoint hdisj0, Finset.card_product,
      Finset.card_product],
    by rw [hfib 1, h1, Finset.card_union_of_disjoint hdisj1, Finset.card_product,
      Finset.card_product]⟩

private lemma card_neg_parity_filter {t : ℕ} (A : Finset (ZMod (2 * t))) (c : ZMod 2) :
    #((-A).filter fun x ↦ parityCast t x = c) = #(A.filter fun x ↦ parityCast t x = c) := by
  refine Finset.card_nbij' Neg.neg Neg.neg ?_ ?_ (fun x _ ↦ neg_neg x) (fun x _ ↦ neg_neg x)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_neg, map_neg] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx.1
    rw [neg_neg]
    exact ⟨hy, by rcases zmod_two_dichotomy c with rfl | rfl <;> simpa using hx.2⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_neg, map_neg] at hx ⊢
    exact ⟨⟨x, hx.1, rfl⟩, by rcases zmod_two_dichotomy c with rfl | rfl <;> simpa using hx.2⟩

private lemma two_torsion_zmod_two_mul {t : ℕ} [NeZero t] (z : ZMod (2 * t)) :
    z + z = 0 ↔ z = 0 ∨ z = (t : ZMod (2 * t)) := by
  have _ : NeZero (2 * t) := ⟨by have := NeZero.pos t; omega⟩
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz_lt : z.val < 2 * t := ZMod.val_lt z
    have hcast : ((z.val + z.val : ℕ) : ZMod (2 * t)) = 0 := by
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hz
    have hmod : (z.val + z.val) % (2 * t) = 0 := by
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    have hdiv := Nat.div_add_mod (z.val + z.val) (2 * t)
    have hlt2 : (z.val + z.val) / (2 * t) < 2 := Nat.div_lt_of_lt_mul (by omega)
    generalize (z.val + z.val) / (2 * t) = q at hlt2 hdiv
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · left; exact (ZMod.natCast_zmod_val z).symm.trans (by simp [show z.val = 0 by omega])
    · right; exact (ZMod.natCast_zmod_val z).symm.trans (by simp [show z.val = t by omega])
  · rintro (rfl | rfl)
    · exact add_zero 0
    · exact (show (t : ZMod (2 * t)) + (t : ZMod (2 * t)) = ((2 * t : ℕ) : ZMod (2 * t)) by
        push_cast; ring).trans (ZMod.natCast_self (2 * t))

private lemma card_odd_add_halfPeriod_diff {t : ℕ} [NeZero t] [NeZero (2 * t)]
    (A : Finset (ZMod (2 * t))) :
    #(Finset.univ.filter fun n : ZMod (2 * t) ↦ Odd (A.addConvolution A n)) +
        A.addConvolution (-A) (t : ZMod (2 * t)) = #A := by
  let h : ZMod (2 * t) := (t : ZMod (2 * t))
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (show t < 2 * t by have := NeZero.pos t; omega),
      ZMod.val_zero] at hv
    exact NeZero.ne t hv
  have hh_two : h + h = 0 := (two_torsion_zmod_two_mul h).mpr (Or.inr rfl)
  have hh_neg : -h = h := (eq_neg_of_add_eq_zero_left hh_two).symm
  let S_pair := A.filter fun x ↦ x + h ∈ A
  let S_single := A.filter fun x ↦ ¬ x + h ∈ A
  have hpart : #S_pair + #S_single = #A := Finset.card_filter_add_card_filter_not _
  have hpair_eq : #S_pair = A.addConvolution (-A) h := by
    rw [← Finset.card_add_eq]
    refine Finset.card_nbij' (fun x ↦ (x, -(x + h))) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
    · intro x hx
      simp only [S_pair, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_neg] at hx ⊢
      exact ⟨⟨hx.1, ⟨x + h, hx.2, rfl⟩⟩, (by abel : x + -(x + h) = -h).trans hh_neg⟩
    · rintro ⟨x, y⟩ hp
      simp only [S_pair, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_neg] at hp ⊢
      obtain ⟨⟨hx, ⟨z, hz, rfl⟩⟩, hsum⟩ := hp
      have hzx : z = x + h := by
        calc
          z = x - (x + -z) := by abel
          _ = x + -h := by rw [hsum, sub_eq_add_neg]
          _ = x + h := by rw [hh_neg]
      exact ⟨hx, hzx ▸ hz⟩
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      refine Prod.ext rfl ?_
      dsimp
      calc
        -(x + h) = y - ((x + y) + (x + y)) := by rw [← hp.2]; abel
        _ = y := by rw [hp.2, hh_two, sub_zero]
  have hsingle_eq : #S_single =
      #(Finset.univ.filter fun n : ZMod (2 * t) ↦ Odd (A.addConvolution A n)) := by
    have hset : (Finset.univ.filter fun n : ZMod (2 * t) ↦ Odd (A.addConvolution A n)) =
        S_single.image (fun x ↦ x + x) := by
      ext n
      simp only [S_single, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        odd_addConvolution_iff]
      refine ⟨fun hodd ↦ ?_, ?_⟩
      · obtain ⟨u, hu⟩ := hodd
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(A.filter fun a ↦ a + a = n))
        rw [Finset.mem_filter] at hx
        refine ⟨x, ⟨hx.1, fun hxh ↦ ?_⟩, hx.2⟩
        have hfib : (A.filter fun a ↦ a + a = n) = {x, x + h} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ha ↦ ?_, ?_⟩
          · have hdiff : (a - x) + (a - x) = 0 := by
              calc
                (a - x) + (a - x) = (a + a) - (x + x) := by abel
                _ = 0 := by rw [ha.2, hx.2, sub_self]
            rcases (two_torsion_zmod_two_mul (a - x)).mp hdiff with h0 | hh'
            · exact Or.inl (sub_eq_zero.mp h0)
            · exact Or.inr (eq_add_of_sub_eq' hh')
          · rintro (rfl | rfl)
            · exact hx
            · exact ⟨hxh, (by abel : (x + h) + (x + h) = (x + x) + (h + h)).trans
                (by rw [hx.2, hh_two, add_zero])⟩
        have hne : x ≠ x + h := fun heq ↦ hh_ne (add_eq_left.mp heq.symm)
        rw [hfib, Finset.card_pair hne] at hu
        omega
      · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
        have hfib : (A.filter fun a ↦ a + a = x + x) = {x} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ha ↦ ?_, fun ha ↦ ⟨ha ▸ hx, congrArg (fun z ↦ z + z) ha⟩⟩
          have hdiff : (a - x) + (a - x) = 0 :=
            (by abel : (a - x) + (a - x) = (a + a) - (x + x)).trans (by rw [ha.2, sub_self])
          rcases (two_torsion_zmod_two_mul (a - x)).mp hdiff with h0 | hh'
          · exact sub_eq_zero.mp h0
          · exfalso; exact hnot (eq_add_of_sub_eq' hh' ▸ ha.1)
        rw [hfib, Finset.card_singleton]; exact odd_one
    have hinj : Set.InjOn (fun x : ZMod (2 * t) ↦ x + x) (S_single : Set (ZMod (2 * t))) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      have hdiff : (x₂ - x₁) + (x₂ - x₁) = 0 :=
        (by abel : (x₂ - x₁) + (x₂ - x₁) = (x₂ + x₂) - (x₁ + x₁)).trans (by rw [heq, sub_self])
      rcases (two_torsion_zmod_two_mul (x₂ - x₁)).mp hdiff with h0 | hh'
      · exact (sub_eq_zero.mp h0).symm
      · exfalso; exact hx₁.2 (eq_add_of_sub_eq' hh' ▸ hx₂.1)
    rw [hset, Finset.card_image_of_injOn hinj]
  dsimp [h] at hpair_eq
  omega

private lemma sum_sq_ge_quot_rem_on_finset {α : Type*} (S : Finset α) (g : α → ℕ) :
    ((∑ x ∈ S, g x) / #S) ^ 2 * #S +
        (2 * ((∑ x ∈ S, g x) / #S) + 1) * ((∑ x ∈ S, g x) % #S) ≤
      ∑ x ∈ S, (g x) ^ 2 := by
  let M : ℕ := ∑ x ∈ S, g x
  let D : ℕ := #S
  let q : ℕ := M / D
  let rem : ℕ := M % D
  have hpt : ∀ x ∈ S, (2 * (q : ℤ) + 1) * (g x : ℤ) - (q : ℤ) * ((q : ℤ) + 1) ≤ (g x : ℤ) ^ 2 := by
    intro x _
    have hprod : 0 ≤ ((g x : ℤ) - q) * ((g x : ℤ) - q - 1) := by
      rcases le_or_gt ((g x : ℤ) - q) 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith [show ((g x : ℤ) - q) * ((g x : ℤ) - q - 1) =
      (g x : ℤ) ^ 2 - ((2 * (q : ℤ) + 1) * (g x : ℤ) - (q : ℤ) * ((q : ℤ) + 1)) by ring]
  have hsum : (2 * (q : ℤ) + 1) * (M : ℤ) - (q : ℤ) * ((q : ℤ) + 1) * (D : ℤ) ≤
      ∑ x ∈ S, (g x : ℤ) ^ 2 := by
    calc
      (2 * (q : ℤ) + 1) * (M : ℤ) - (q : ℤ) * ((q : ℤ) + 1) * (D : ℤ)
        = ∑ x ∈ S, ((2 * (q : ℤ) + 1) * (g x : ℤ) - (q : ℤ) * ((q : ℤ) + 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          dsimp [M, D]; push_cast; ring
      _ ≤ ∑ x ∈ S, (g x : ℤ) ^ 2 := Finset.sum_le_sum hpt
  have hdiv : (D : ℤ) * (q : ℤ) + (rem : ℤ) = (M : ℤ) := by exact_mod_cast Nat.div_add_mod M D
  have hident : (2 * (q : ℤ) + 1) * (M : ℤ) - (q : ℤ) * ((q : ℤ) + 1) * (D : ℤ) =
      (q : ℤ) ^ 2 * (D : ℤ) + (2 * (q : ℤ) + 1) * (rem : ℤ) := by
    rw [← hdiv]; ring
  rw [hident] at hsum
  exact_mod_cast hsum

private def DoublyEvenFiveObstruction (u k a dh : ℕ) : Prop :=
  let t : ℕ := 2 * u
  a ≤ k → t ≤ a * (k - a) → a * (k - a) ≤ 2 * t → dh ≤ k → k - dh ≤ t →
    k + dh ≤ a ^ 2 + (k - a) ^ 2 →
    let tz : ℤ := t
    let az : ℤ := a
    let bz : ℤ := (k - a : ℕ)
    let Sev : ℤ := az ^ 2 + bz ^ 2
    let oddCnt : ℤ := (k - dh : ℕ)
    let Eodd : ℤ := 12 * az * bz - 8 * tz
    let Uev : ℤ :=
      min (6 * Sev - 8 * tz + 3 * oddCnt)
        (min (5 * Sev - 4 * tz + 4 * oddCnt) (7 * Sev - 10 * tz + 4 * oddCnt))
    let qo : ℕ := (2 * a * (k - a)) / t
    let ro : ℕ := (2 * a * (k - a)) % t
    let remEv : ℕ := a ^ 2 + (k - a) ^ 2 - k - dh
    let qe : ℕ := remEv / (t - 2)
    let re : ℕ := remEv % (t - 2)
    let Lod : ℤ := (qo ^ 2 * t + (2 * qo + 1) * ro : ℕ)
    let Lev : ℤ := (dh ^ 2 + qe ^ 2 * (t - 2) + (2 * qe + 1) * re : ℕ)
    Eodd + Uev < (k : ℤ) ^ 2 + Lod + Lev

private instance instDecidableDoublyEvenFiveObstruction (u k a dh : ℕ) :
    Decidable (DoublyEvenFiveObstruction u k a dh) := by
  unfold DoublyEvenFiveObstruction; infer_instance

private lemma not_odd_addConvolution_of_parity_one {t : ℕ}
    (A : Finset (ZMod (2 * t))) {n : ZMod (2 * t)} (hn1 : parityCast t n = 1) :
    ¬ Odd (A.addConvolution A n) := by
  intro hodd
  rw [odd_addConvolution_iff] at hodd
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (show 0 < #{a ∈ A | a + a = n} by obtain ⟨w, hw⟩ := hodd; omega)
  have hx_eq : x + x = n := (Finset.mem_filter.mp hx).2
  have h0 : parityCast t (x + x) = 0 := by
    rw [map_add]
    rcases zmod_two_dichotomy (parityCast t x) with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
  rw [hx_eq, hn1] at h0
  exact one_ne_zero h0

private lemma sum_sq_even_parity_le_linear {t : ℕ} [NeZero t] [NeZero (2 * t)]
    {A : Finset (ZMod (2 * t))} (hA : ∀ n : ZMod (2 * t), 1 ≤ A.addConvolution A n ∧
      A.addConvolution A n ≤ 5) (sl bEv bOd : ℤ)
    (hpt : ∀ i ∈ Finset.Icc (1 : ℕ) 5, (i : ℤ) ^ 2 ≤ sl * (i : ℤ) + if Odd i then bOd else bEv) :
    let Ev := Finset.univ.filter fun x : ZMod (2 * t) ↦ parityCast t x = 0
    let OddSet := Finset.univ.filter fun n : ZMod (2 * t) ↦ Odd (A.addConvolution A n)
    ∑ n ∈ Ev, (A.addConvolution A n : ℤ) ^ 2 ≤
      sl * (∑ n ∈ Ev, (A.addConvolution A n : ℤ)) + bEv * (t : ℤ) +
        (bOd - bEv) * (#OddSet : ℤ) := by
  intro Ev OddSet
  obtain ⟨hcard_Ev, _⟩ := card_parity_fibers t
  have hOdd_sub_Ev : OddSet ⊆ Ev := fun n hn ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ n, ?_⟩
    rcases zmod_two_dichotomy (parityCast t n) with h0 | h1
    · exact h0
    · exfalso; exact not_odd_addConvolution_of_parity_one A h1 (Finset.mem_filter.mp hn).2
  have hinter : Ev.filter (fun n ↦ n ∈ OddSet) = OddSet :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hOdd_sub_Ev)
  have hterm : ∀ n ∈ Ev, (A.addConvolution A n : ℤ) ^ 2 ≤
      sl * (A.addConvolution A n : ℤ) + bEv +
        (if n ∈ OddSet then (1 : ℤ) else 0) * (bOd - bEv) := fun n _ ↦ by
    have hbnd := hpt (A.addConvolution A n) (Finset.mem_Icc.mpr (hA n))
    by_cases ho : Odd (A.addConvolution A n)
    · simp only [ho, ↓reduceIte] at hbnd
      rw [ite_eq_left_iff.mpr fun (hm : n ∉ OddSet) ↦
        (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ n, ho⟩)).elim]
      linarith
    · simp only [ho, ↓reduceIte] at hbnd
      rw [ite_eq_right_iff.mpr fun (hm : n ∈ OddSet) ↦ (ho (Finset.mem_filter.mp hm).2).elim]
      linarith
  calc
    ∑ n ∈ Ev, (A.addConvolution A n : ℤ) ^ 2
      ≤ ∑ n ∈ Ev, (sl * (A.addConvolution A n : ℤ) + bEv +
          (if n ∈ OddSet then (1 : ℤ) else 0) * (bOd - bEv)) := Finset.sum_le_sum hterm
    _ = sl * (∑ n ∈ Ev, (A.addConvolution A n : ℤ)) + bEv * (t : ℤ) +
          (bOd - bEv) * (#OddSet : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          hcard_Ev, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_boole, hinter]; ring

private lemma not_isBoundedAddBasis_five_doublyEven_of_obstruction {u : ℕ} (hu : 2 ≤ u)
    {A : Finset (ZMod (2 * (2 * u)))}
    (hA : (A : Set (ZMod (2 * (2 * u)))).IsBoundedAddBasis 5)
    (hobs : ∀ a ∈ Finset.Icc 0 #A, ∀ dh ∈ Finset.Icc 0 #A,
      DoublyEvenFiveObstruction u #A a dh) : False := by
  let t : ℕ := 2 * u
  have _ : NeZero t := ⟨by omega⟩
  have _ : NeZero (2 * t) := ⟨by omega⟩
  let Ev := Finset.univ.filter fun x : ZMod (2 * t) ↦ parityCast t x = 0
  let Od := Finset.univ.filter fun x : ZMod (2 * t) ↦ parityCast t x = 1
  let OddSet := Finset.univ.filter fun n : ZMod (2 * t) ↦ Odd (A.addConvolution A n)
  obtain ⟨hcard_Ev, hcard_Od⟩ := card_parity_fibers t
  let k : ℕ := #A
  let a : ℕ := #(A.filter fun x ↦ parityCast t x = 0)
  let b : ℕ := #(A.filter fun x ↦ parityCast t x = 1)
  have hab : a + b = k := by
    have hb_eq : (A.filter fun x ↦ parityCast t x = 1) =
        A.filter (fun x ↦ ¬ parityCast t x = 0) := by ext x; simp [zmod_two_ne_zero_iff]
    dsimp [a, b, k]; rw [hb_eq, Finset.card_filter_add_card_filter_not]
  have hb_sub : b = k - a := by omega
  have ha_le : a ≤ k := by omega
  let h : ZMod (2 * t) := (t : ZMod (2 * t))
  let dh : ℕ := A.addConvolution (-A) h
  have hodd_dh : #OddSet + dh = k := card_odd_add_halfPeriod_diff A
  have hdh_le : dh ≤ k := by omega
  obtain ⟨hsum_ev, hsum_od⟩ := sum_addConvolution_parity_filter A A
  change ∑ g ∈ Ev, A.addConvolution A g = a * a + b * b at hsum_ev
  change ∑ g ∈ Od, A.addConvolution A g = a * b + b * a at hsum_od
  have hsum_ev' : ∑ g ∈ Ev, A.addConvolution A g = a ^ 2 + b ^ 2 := by rw [hsum_ev]; ring
  have hsum_od' : ∑ g ∈ Od, A.addConvolution A g = 2 * a * b := by rw [hsum_od]; ring
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  have hOd_two_four : ∀ n ∈ Od, A.addConvolution A n = 2 ∨ A.addConvolution A n = 4 := fun n hn ↦ by
    obtain ⟨w, hw⟩ := Nat.not_odd_iff_even.mp
      (not_odd_addConvolution_of_parity_one A (Finset.mem_filter.mp hn).2)
    have hbnd := hA n; omega
  have hOd_bounds : t ≤ a * b ∧ a * b ≤ 2 * t := by
    have hmin : ∑ _n ∈ Od, 2 ≤ ∑ n ∈ Od, A.addConvolution A n :=
      Finset.sum_le_sum fun n hn ↦ by rcases hOd_two_four n hn with h2 | h4 <;> omega
    have hmax : ∑ n ∈ Od, A.addConvolution A n ≤ ∑ _n ∈ Od, 4 :=
      Finset.sum_le_sum fun n hn ↦ by rcases hOd_two_four n hn with h2 | h4 <;> omega
    rw [Finset.sum_const, hcard_Od, smul_eq_mul, hsum_od'] at hmin hmax
    have h2ab : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
    rw [h2ab] at hmin hmax
    exact ⟨by omega, by omega⟩
  have hE_od : ∑ n ∈ Od, (A.addConvolution A n : ℤ) ^ 2 =
      12 * (a : ℤ) * ((k - a : ℕ) : ℤ) - 8 * (t : ℤ) := by
    have hpt : ∀ n ∈ Od, (A.addConvolution A n : ℤ) ^ 2 =
        6 * (A.addConvolution A n : ℤ) - 8 := fun n hn ↦ by
      rcases hOd_two_four n hn with h2 | h4 <;> [rw [h2]; rw [h4]] <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      hcard_Od, nsmul_eq_mul]
    have hso : ∑ g ∈ Od, (A.addConvolution A g : ℤ) = 2 * (a : ℤ) * (b : ℤ) := by
      exact_mod_cast hsum_od'
    rw [hso, hb_sub]; ring
  have hk_dh_le_t : k - dh ≤ t := by
    have hsub : OddSet ⊆ Ev := fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ n, by
      rcases zmod_two_dichotomy (parityCast t n) with h0 | h1
      · exact h0
      · exfalso; exact not_odd_addConvolution_of_parity_one A h1 (Finset.mem_filter.mp hn).2⟩
    have hle := (Finset.card_le_card hsub).trans_eq hcard_Ev
    omega
  obtain ⟨hd_ev0, hd_od0⟩ := sum_addConvolution_parity_filter A (-A)
  rw [card_neg_parity_filter A 0, card_neg_parity_filter A 1] at hd_ev0 hd_od0
  have hd_ev : ∑ g ∈ Ev, A.addConvolution (-A) g = a ^ 2 + b ^ 2 := by
    change ∑ g ∈ Ev, A.addConvolution (-A) g = a * a + b * b at hd_ev0
    rw [hd_ev0]; ring
  have hsum_Od_diff : ∑ d ∈ Od, A.addConvolution (-A) d = 2 * a * b := by
    change ∑ g ∈ Od, A.addConvolution (-A) g = a * b + b * a at hd_od0
    rw [hd_od0]; ring
  have hd0 : A.addConvolution (-A) 0 = k := by
    rw [← Finset.card_inter_vadd, zero_vadd, Finset.inter_self]
  have h0_mem_Ev : (0 : ZMod (2 * t)) ∈ Ev := by simp [Ev]
  have hh_mem_Ev : h ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
    change parityCast t ((2 * u : ℕ) : ZMod (2 * t)) = 0
    rw [map_natCast]; exact ZMod.natCast_eq_zero_iff_even.mpr ⟨u, by ring⟩⟩
  have hh_ne_0 : h ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (show t < 2 * t by omega), ZMod.val_zero] at hv; omega
  let EvRem := (Ev.erase 0).erase h
  have hh_mem_er : h ∈ Ev.erase 0 := Finset.mem_erase.mpr ⟨hh_ne_0, hh_mem_Ev⟩
  have hcard_EvRem : #EvRem = t - 2 := by
    rw [Finset.card_erase_of_mem hh_mem_er, Finset.card_erase_of_mem h0_mem_Ev, hcard_Ev]; omega
  have hsum_EvRem_add : (∑ d ∈ EvRem, A.addConvolution (-A) d) + dh + k = a ^ 2 + b ^ 2 := by
    have h1 := Finset.sum_erase_add Ev (fun d ↦ A.addConvolution (-A) d) h0_mem_Ev
    have h2 := Finset.sum_erase_add (Ev.erase 0) (fun d ↦ A.addConvolution (-A) d) hh_mem_er
    rw [hd0, hd_ev] at h1
    change (∑ d ∈ EvRem, A.addConvolution (-A) d) + dh = ∑ x ∈ Ev.erase 0, A.addConvolution (-A) x
      at h2
    omega
  have hk_dh_le_Sev : k + dh ≤ a ^ 2 + b ^ 2 := by omega
  have hsum_EvRem : ∑ d ∈ EvRem, A.addConvolution (-A) d = a ^ 2 + b ^ 2 - k - dh := by omega
  have hqr_Od := sum_sq_ge_quot_rem_on_finset Od (fun d ↦ A.addConvolution (-A) d)
  rw [hcard_Od, hsum_Od_diff] at hqr_Od
  have hqr_EvRem := sum_sq_ge_quot_rem_on_finset EvRem (fun d ↦ A.addConvolution (-A) d)
  rw [hcard_EvRem, hsum_EvRem] at hqr_EvRem
  have hpart_univ : Disjoint Ev Od ∧ Ev ∪ Od = Finset.univ :=
    ⟨Finset.disjoint_left.mpr fun x hx0 hx1 ↦
        zero_ne_one ((Finset.mem_filter.mp hx0).2.symm.trans (Finset.mem_filter.mp hx1).2),
      Finset.ext fun x ↦ by
        simp only [Ev, Od, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact zmod_two_dichotomy (parityCast t x)⟩
  have hE_split : ∑ n : ZMod (2 * t), (A.addConvolution A n : ℤ) ^ 2 =
      (∑ n ∈ Ev, (A.addConvolution A n : ℤ) ^ 2) +
        (∑ n ∈ Od, (A.addConvolution A n : ℤ) ^ 2) := by
    rw [← hpart_univ.2, Finset.sum_union hpart_univ.1]
  have hDiff_split : ∑ d : ZMod (2 * t), (A.addConvolution (-A) d) ^ 2 =
      k ^ 2 + (∑ d ∈ Od, (A.addConvolution (-A) d) ^ 2) +
        (dh ^ 2 + ∑ d ∈ EvRem, (A.addConvolution (-A) d) ^ 2) := by
    rw [← hpart_univ.2, Finset.sum_union hpart_univ.1]
    have h1 := Finset.sum_erase_add Ev (fun d ↦ (A.addConvolution (-A) d) ^ 2) h0_mem_Ev
    have h2 := Finset.sum_erase_add (Ev.erase 0) (fun d ↦ (A.addConvolution (-A) d) ^ 2) hh_mem_er
    rw [hd0] at h1
    change (∑ d ∈ EvRem, (A.addConvolution (-A) d) ^ 2) + dh ^ 2 =
      ∑ x ∈ Ev.erase 0, (A.addConvolution (-A) x) ^ 2 at h2
    omega
  have hE_lb_nat : k ^ 2 +
      (((2 * a * b) / t) ^ 2 * t + (2 * ((2 * a * b) / t) + 1) * ((2 * a * b) % t)) +
      (dh ^ 2 + ((a ^ 2 + b ^ 2 - k - dh) / (t - 2)) ^ 2 * (t - 2) +
        (2 * ((a ^ 2 + b ^ 2 - k - dh) / (t - 2)) + 1) * ((a ^ 2 + b ^ 2 - k - dh) % (t - 2))) ≤
      ∑ n : ZMod (2 * t), (A.addConvolution A n) ^ 2 := by
    rw [sum_sq_addConvolution_eq_sum_sq_sub A, hDiff_split]; omega
  have hE_lb : (k : ℤ) ^ 2 +
      ((((2 * a * (k - a)) / t) ^ 2 * t +
        (2 * ((2 * a * (k - a)) / t) + 1) * ((2 * a * (k - a)) % t) : ℕ) : ℤ) +
      ((dh ^ 2 + ((a ^ 2 + (k - a) ^ 2 - k - dh) / (t - 2)) ^ 2 * (t - 2) +
        (2 * ((a ^ 2 + (k - a) ^ 2 - k - dh) / (t - 2)) + 1) *
          ((a ^ 2 + (k - a) ^ 2 - k - dh) % (t - 2)) : ℕ) : ℤ) ≤
      ∑ n : ZMod (2 * t), (A.addConvolution A n : ℤ) ^ 2 := by
    rw [← hb_sub]; exact_mod_cast hE_lb_nat
  have hsev_z : ∑ n ∈ Ev, (A.addConvolution A n : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    exact_mod_cast hsum_ev'
  have hcard_odd_z : (#OddSet : ℤ) = ((k - dh : ℕ) : ℤ) := by
    exact_mod_cast (show #OddSet = k - dh by omega)
  have hU1 := sum_sq_even_parity_le_linear (t := t) hA 6 (-8) (-5) (by decide)
  have hU2 := sum_sq_even_parity_le_linear (t := t) hA 5 (-4) 0 (by decide)
  have hU3 := sum_sq_even_parity_le_linear (t := t) hA 7 (-10) (-6) (by decide)
  change ∑ n ∈ Ev, (A.addConvolution A n : ℤ) ^ 2 ≤ _ at hU1 hU2 hU3
  rw [hsev_z, hcard_odd_z] at hU1 hU2 hU3
  let Uev : ℤ :=
    min (6 * ((a : ℤ) ^ 2 + ((k - a : ℕ) : ℤ) ^ 2) - 8 * (t : ℤ) + 3 * ((k - dh : ℕ) : ℤ))
      (min (5 * ((a : ℤ) ^ 2 + ((k - a : ℕ) : ℤ) ^ 2) - 4 * (t : ℤ) + 4 * ((k - dh : ℕ) : ℤ))
        (7 * ((a : ℤ) ^ 2 + ((k - a : ℕ) : ℤ) ^ 2) - 10 * (t : ℤ) + 4 * ((k - dh : ℕ) : ℤ)))
  have hU_ev : ∑ n ∈ Ev, (A.addConvolution A n : ℤ) ^ 2 ≤ Uev := by
    dsimp only [Uev]; rw [← hb_sub]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  have hstrict :
      12 * (a : ℤ) * ((k - a : ℕ) : ℤ) - 8 * (t : ℤ) + Uev <
        (k : ℤ) ^ 2 +
          ((((2 * a * (k - a)) / t) ^ 2 * t +
            (2 * ((2 * a * (k - a)) / t) + 1) * ((2 * a * (k - a)) % t) : ℕ) : ℤ) +
          ((dh ^ 2 + ((a ^ 2 + (k - a) ^ 2 - k - dh) / (t - 2)) ^ 2 * (t - 2) +
            (2 * ((a ^ 2 + (k - a) ^ 2 - k - dh) / (t - 2)) + 1) *
              ((a ^ 2 + (k - a) ^ 2 - k - dh) % (t - 2)) : ℕ) : ℤ) :=
    hobs a (Finset.mem_Icc.mpr ⟨Nat.zero_le a, ha_le⟩)
      dh (Finset.mem_Icc.mpr ⟨Nat.zero_le dh, hdh_le⟩)
      ha_le (hb_sub ▸ hOd_bounds.1) (hb_sub ▸ hOd_bounds.2) hdh_le hk_dh_le_t
      (hb_sub ▸ hk_dh_le_Sev)
  linarith [hE_split, hE_od, hU_ev, hE_lb, hstrict]

private lemma doublyEven_36_k10 :
    ∀ a ∈ Finset.Icc 0 10, ∀ dh ∈ Finset.Icc 0 10, DoublyEvenFiveObstruction 9 10 a dh := by
  decide

private lemma doublyEven_36_k11 :
    ∀ a ∈ Finset.Icc 0 11, ∀ dh ∈ Finset.Icc 0 11, DoublyEvenFiveObstruction 9 11 a dh := by
  decide

private lemma doublyEven_40_k11 :
    ∀ a ∈ Finset.Icc 0 11, ∀ dh ∈ Finset.Icc 0 11, DoublyEvenFiveObstruction 10 11 a dh := by
  decide

private lemma linearFiveObstruction_36 :
    ∀ k ∈ ({8, 9, 12, 13} : Finset ℕ), LinearFiveObstruction 36 k := by decide

private lemma linearFiveObstruction_40 :
    ∀ k ∈ ({9, 10, 12, 13, 14} : Finset ℕ), LinearFiveObstruction 40 k := by decide

end DoublyEvenParity

/-- Exact value `ZMod.ruzsaNumber 36 = 6`. -/
theorem ruzsaNumber_36 : ZMod.ruzsaNumber 36 = 6 := by
  have hub := ruzsaNumber_le_tableRuzsaValue (m := 36) (by decide) (by decide)
  have hval : tableRuzsaValue 36 = 6 := rfl
  have hlb : 6 ≤ ZMod.ruzsaNumber 36 := by
    by_contra hlt
    obtain ⟨A, hA0⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber 36
    have hA : (A : Set (ZMod 36)).IsBoundedAddBasis 5 := hA0.mono_bound (by omega)
    have hlow : 2 * 36 ≤ #A * (#A + 1) := by
      simpa [ZMod.card] using two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA
    have hhigh : #A ^ 2 ≤ 5 * 36 := by
      simpa [ZMod.card] using card_sq_le_mul_card_of_isBoundedAddBasis hA
    have hk8 : 8 ≤ #A := by
      by_contra h7
      have : #A ≤ 7 := by omega
      nlinarith
    have hk13 : #A ≤ 13 := by
      by_contra h14
      have : 14 ≤ #A := by omega
      nlinarith
    have hk_cases : #A ∈ ({8, 9, 12, 13} : Finset ℕ) ∨ #A = 10 ∨ #A = 11 := by
      rcases (by omega : #A = 8 ∨ #A = 9 ∨ #A = 10 ∨ #A = 11 ∨ #A = 12 ∨ #A = 13) with
        h | h | h | h | h | h <;> simp [h]
    rcases hk_cases with hlin | hk10 | hk11
    · exact not_isBoundedAddBasis_five_of_linearObstruction hA (linearFiveObstruction_36 #A hlin)
    · exact not_isBoundedAddBasis_five_doublyEven_of_obstruction (u := 9) (by decide) hA
        (hk10 ▸ doublyEven_36_k10)
    · exact not_isBoundedAddBasis_five_doublyEven_of_obstruction (u := 9) (by decide) hA
        (hk11 ▸ doublyEven_36_k11)
  omega

/-- Exact value `ZMod.ruzsaNumber 40 = 6`. -/
theorem ruzsaNumber_40 : ZMod.ruzsaNumber 40 = 6 := by
  have hub := ruzsaNumber_le_tableRuzsaValue (m := 40) (by decide) (by decide)
  have hval : tableRuzsaValue 40 = 6 := rfl
  have hlb : 6 ≤ ZMod.ruzsaNumber 40 := by
    by_contra hlt
    obtain ⟨A, hA0⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber 40
    have hA : (A : Set (ZMod 40)).IsBoundedAddBasis 5 := hA0.mono_bound (by omega)
    have hlow : 2 * 40 ≤ #A * (#A + 1) := by
      simpa [ZMod.card] using two_mul_card_le_card_mul_succ_of_isBoundedAddBasis hA
    have hhigh : #A ^ 2 ≤ 5 * 40 := by
      simpa [ZMod.card] using card_sq_le_mul_card_of_isBoundedAddBasis hA
    have hk9 : 9 ≤ #A := by
      by_contra h8
      have : #A ≤ 8 := by omega
      nlinarith
    have hk14 : #A ≤ 14 := by
      by_contra h15
      have : 15 ≤ #A := by omega
      nlinarith
    have hk_cases : #A ∈ ({9, 10, 12, 13, 14} : Finset ℕ) ∨ #A = 11 := by
      rcases (by omega : #A = 9 ∨ #A = 10 ∨ #A = 11 ∨ #A = 12 ∨ #A = 13 ∨ #A = 14) with
        h | h | h | h | h | h <;> simp [h]
    rcases hk_cases with hlin | hk11
    · exact not_isBoundedAddBasis_five_of_linearObstruction hA (linearFiveObstruction_40 #A hlin)
    · exact not_isBoundedAddBasis_five_doublyEven_of_obstruction (u := 10) (by decide) hA
        (hk11 ▸ doublyEven_40_k11)
  omega

/-- Unconditional disproof of Ding--Zhao's uniform adjacent-difference claim: at `m = 36`,
`ZMod.ruzsaNumber 36 = 6` while `ZMod.ruzsaNumber 37 = 4`, so `|R_{37} - R_{36}| = 2 > 1`. -/
theorem not_dingZhaoUniformAdjacentClaim : ¬ DingZhaoUniformAdjacentClaim := by
  intro h
  have h36 := dingZhaoUniformAdjacentClaim_iff.mp h 36
  change |(ZMod.ruzsaNumber 37 : ℤ) - (ZMod.ruzsaNumber 36 : ℤ)| ≤ 1 at h36
  rw [ruzsaNumber_37, ruzsaNumber_36] at h36
  norm_num at h36

end Papers.arxiv_2606_11069
