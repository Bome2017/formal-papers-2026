module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, Xiangneng Zeng, "Inverse
   Zero-Sum Problems of Erdős--Ginzburg--Ziv constant: Property C and Property D conjectures",
   arXiv:2610.25271, https://arxiv.org/abs/2610.25271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2610_25271.Defs

import Mathlib.Tactic.Ring

/-!
# Rank-4 Eighteen-Point CRT Construction Avoiding $n$-Term Zero Sums

This module constructs the rank-4 eighteen-point sequence over $C_n^4$ (`Fin 4 → ZMod n`) for even
exponents $n = k m$ ($k = 2^a \ge 2$, $m \ge 3$ odd) and proves that it contains no zero-sum
subsequence of length $n$, formalized under standard Lean axioms for `arXiv:2610.25271` (*Inverse
Zero-Sum Problems of Erdős--Ginzburg--Ziv constant: Property C and Property D conjectures*, by
Guoqing Wang and Xiangneng Zeng).

Starting from the nine integer triples $P = (x, y, z) \in \mathbb{Z}^3$ of Harborth's configuration
used by Elsholtz, sixteen pairs $(P, t) \in \mathcal{H}$ (`highMultPairs`) are assigned multiplicity
$n - 1$ and two shifted pairs $(P, t) \in \mathcal{L}$ (`lowMultPairs k`) are assigned multiplicity
$m - 1$. The third coordinate $q(P, t) \in \{0, \dots, n - 1\}$ (`qCoord`) is defined via the
Chinese remainder theorem so that $q(P, t) \equiv x \pmod m$ and $q(P, t) \equiv b(P, t) \pmod k$,
producing eighteen pairwise distinct elements $g(P, t) = (y, x - z, q(P, t), t) \in C_n^4$
(`tablePoint`) whose weighted multiset `constructionSeq` has length $16(n - 1) + 2(m - 1)$ and no
$n$-term zero-sum subsequence.

## Main declarations

* `Papers.arxiv_2610_25271.highMultPairs`, `Papers.arxiv_2610_25271.lowMultPairs`: the finite
  sets $\mathcal{H}$ ($|\mathcal{H}| = 16$) and $\mathcal{L}$ ($|\mathcal{L}| = 2$) of pairs
  $(P, t) \in (\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}) \times \mathbb{Z}$ assigned
  multiplicities $n - 1$ and $m - 1$, together with `card_highMultPairs`, `card_lowMultPairs`, and
  `disjoint_highMultPairs_lowMultPairs`.
* `Papers.arxiv_2610_25271.bVal`: the auxiliary residue specification $b(P, t) \in \mathbb{Z}$
  modulo $k$, along with `@[simp]` evaluations on all nine integer triples.
* `Papers.arxiv_2610_25271.qCoord`: the Chinese remainder coordinate $q(P, t) \in \mathbb{N}$,
  with range bound `qCoord_lt`, congruences `qCoord_modEq_m` and `qCoord_modEq_k`, and uniqueness
  `qCoord_unique`.
* `Papers.arxiv_2610_25271.tablePoint`, `Papers.arxiv_2610_25271.constructionSeq`: the rank-4
  group elements $g(P, t) \in C_n^4$ and the sequence $S$ of length $16(n - 1) + 2(m - 1)$.
* `Papers.arxiv_2610_25271.injOn_tablePoint`, `Papers.arxiv_2610_25271.card_constructionSeq`,
  `Papers.arxiv_2610_25271.seqMult_constructionSeq_of_mem_highMultPairs`,
  `Papers.arxiv_2610_25271.seqMult_constructionSeq_of_mem_lowMultPairs`,
  `Papers.arxiv_2610_25271.exists_mem_seqMult_constructionSeq_eq_pred`: injectivity of the
  eighteen points, exact length, and exact multiplicities in `constructionSeq`.
* `Papers.arxiv_2610_25271.not_hasZeroSumSubseq_constructionSeq`,
  `Papers.arxiv_2610_25271.not_hasZeroSumSubseq_constructionSeq_two_pow`: absence of $n$-term
  zero-sum subsequences in `constructionSeq` for $n = 2^a m$ ($a \ge 1$, $m \ge 3$ odd).

## Source correspondence

* Section 3, Table 1 (, lines 340--377): `highMultPairs`,
  `lowMultPairs`, `bVal`, `qCoord`, `qCoord_lt`, `qCoord_modEq_m`, `qCoord_modEq_k`,
  `qCoord_unique`, `tablePoint`, `constructionSeq`.
* Section 3, eighteen-point distinctness and length (lines 378--386): `injOn_tablePoint`,
  `card_constructionSeq`, `seqMult_constructionSeq_of_mem_highMultPairs`,
  `seqMult_constructionSeq_of_mem_lowMultPairs`, `exists_mem_seqMult_constructionSeq_eq_pred`.
* Proposition 3.5 (, lines 389--469):
  `not_hasZeroSumSubseq_constructionSeq`, `not_hasZeroSumSubseq_constructionSeq_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25271

/-! ### Harborth label pairs, residue specification, and Chinese remainder coordinate -/

/-- The finite set $\mathcal{H}$ of sixteen pairs `(P, t)` in `(ℤ × ℤ × ℤ) × ℤ` assigned
multiplicity `n - 1` in the rank-4 construction. -/
def highMultPairs : Finset ((ℤ × ℤ × ℤ) × ℤ) :=
  {((0, 0, 0), 0), ((0, 0, 0), 1),
   ((1, 0, 0), 2),
   ((0, 1, 0), 0), ((0, 1, 0), 1),
   ((0, 0, 1), 1),
   ((1, 0, 1), 0), ((1, 0, 1), 1),
   ((0, 1, 1), 0), ((0, 1, 1), 1),
   ((1, 1, 2), 0), ((1, 1, 2), 1),
   ((1, 2, 2), 0), ((1, 2, 2), 1),
   ((2, 1, 2), 0), ((2, 1, 2), 1)}

/-- Definitional expansion of `highMultPairs`. -/
theorem highMultPairs_def :
    highMultPairs =
      {((0, 0, 0), 0), ((0, 0, 0), 1),
       ((1, 0, 0), 2),
       ((0, 1, 0), 0), ((0, 1, 0), 1),
       ((0, 0, 1), 1),
       ((1, 0, 1), 0), ((1, 0, 1), 1),
       ((0, 1, 1), 0), ((0, 1, 1), 1),
       ((1, 1, 2), 0), ((1, 1, 2), 1),
       ((1, 2, 2), 0), ((1, 2, 2), 1),
       ((2, 1, 2), 0), ((2, 1, 2), 1)} := by rfl

/-- The high-multiplicity index set `highMultPairs` contains exactly `16` pairs. -/
@[simp]
theorem card_highMultPairs : highMultPairs.card = 16 := by decide

/-- The finite set $\mathcal{L}$ of two shifted pairs `(P, t)` in `(ℤ × ℤ × ℤ) × ℤ` assigned
multiplicity `m - 1` in the rank-4 construction. -/
def lowMultPairs (k : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ) :=
  {((1, 0, 0), 2 + (k : ℤ)), ((0, 0, 1), 1 + (k : ℤ))}

/-- Definitional expansion of `lowMultPairs`. -/
theorem lowMultPairs_def (k : ℕ) :
    lowMultPairs k = {((1, 0, 0), 2 + (k : ℤ)), ((0, 0, 1), 1 + (k : ℤ))} := by rfl

/-- For every `k`, the low-multiplicity index set `lowMultPairs k` contains `2` distinct pairs. -/
@[simp]
theorem card_lowMultPairs (k : ℕ) : (lowMultPairs k).card = 2 := by
  rw [lowMultPairs_def, Finset.card_pair]
  intro h
  have h1 : (1 : ℤ) = 0 := congrArg (fun p ↦ p.1.1) h
  omega

/-- Whenever `1 ≤ k`, `highMultPairs` and `lowMultPairs k` are disjoint. -/
theorem disjoint_highMultPairs_lowMultPairs {k : ℕ} (hk : 1 ≤ k) :
    Disjoint highMultPairs (lowMultPairs k) := by
  rw [Finset.disjoint_right]
  intro pt hpt
  rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hpt
  rcases hpt with rfl | rfl
  · intro hmem
    have h2 : ∀ p ∈ highMultPairs, p.1 = (1, 0, 0) → p.2 = 2 := by decide
    have heq := h2 _ hmem rfl
    omega
  · intro hmem
    have h1 : ∀ p ∈ highMultPairs, p.1 = (0, 0, 1) → p.2 = 1 := by decide
    have heq := h1 _ hmem rfl
    omega

/-- The auxiliary integer target `b(P, t)` specifying the modulo-`k` residue of the third
coordinate in the rank-4 construction. -/
def bVal (P : ℤ × ℤ × ℤ) (t : ℤ) : ℤ :=
  if P = (0, 0, 0) then -t
  else if P = (1, 0, 1) then 1 - t
  else if P = (1, 0, 0) ∨ P = (0, 1, 0) ∨ P = (0, 0, 1) ∨ P = (0, 1, 1) then -1
  else 0

/-- Definitional expansion of `bVal`. -/
theorem bVal_def (P : ℤ × ℤ × ℤ) (t : ℤ) :
    bVal P t =
      if P = (0, 0, 0) then -t
      else if P = (1, 0, 1) then 1 - t
      else if P = (1, 0, 0) ∨ P = (0, 1, 0) ∨ P = (0, 0, 1) ∨ P = (0, 1, 1) then -1
      else 0 := by rfl

/-- Evaluation of `bVal` at `(0, 0, 0)`. -/
@[simp, grind =]
theorem bVal_zero_zero_zero (t : ℤ) : bVal (0, 0, 0) t = -t := by rfl

/-- Evaluation of `bVal` at `(1, 0, 0)`. -/
@[simp, grind =]
theorem bVal_one_zero_zero (t : ℤ) : bVal (1, 0, 0) t = -1 := by rfl

/-- Evaluation of `bVal` at `(0, 1, 0)`. -/
@[simp, grind =]
theorem bVal_zero_one_zero (t : ℤ) : bVal (0, 1, 0) t = -1 := by rfl

/-- Evaluation of `bVal` at `(0, 0, 1)`. -/
@[simp, grind =]
theorem bVal_zero_zero_one (t : ℤ) : bVal (0, 0, 1) t = -1 := by rfl

/-- Evaluation of `bVal` at `(1, 0, 1)`. -/
@[simp, grind =]
theorem bVal_one_zero_one (t : ℤ) : bVal (1, 0, 1) t = 1 - t := by rfl

/-- Evaluation of `bVal` at `(0, 1, 1)`. -/
@[simp, grind =]
theorem bVal_zero_one_one (t : ℤ) : bVal (0, 1, 1) t = -1 := by rfl

/-- Evaluation of `bVal` at `(1, 1, 2)`. -/
@[simp, grind =]
theorem bVal_one_one_two (t : ℤ) : bVal (1, 1, 2) t = 0 := by rfl

/-- Evaluation of `bVal` at `(1, 2, 2)`. -/
@[simp, grind =]
theorem bVal_one_two_two (t : ℤ) : bVal (1, 2, 2) t = 0 := by rfl

/-- Evaluation of `bVal` at `(2, 1, 2)`. -/
@[simp, grind =]
theorem bVal_two_one_two (t : ℤ) : bVal (2, 1, 2) t = 0 := by rfl

/-- The Chinese remainder coordinate $q(P, t) \in \{0, \dots, k m - 1\}$ satisfying
$q(P, t) \equiv x \pmod m$ and $q(P, t) \equiv b(P, t) \pmod k$ when $\gcd(k, m) = 1$, defaulting
to `0` when `k` and `m` are not coprime. -/
def qCoord (k m : ℕ) (P : ℤ × ℤ × ℤ) (t : ℤ) : ℕ :=
  if hcop : Nat.Coprime k m then
    (Nat.chineseRemainder hcop (bVal P t % (k : ℤ)).toNat (P.1 % (m : ℤ)).toNat).1
  else 0

/-- Definitional expansion of `qCoord`. -/
theorem qCoord_def (k m : ℕ) (P : ℤ × ℤ × ℤ) (t : ℤ) :
    qCoord k m P t =
      if hcop : Nat.Coprime k m then
        (Nat.chineseRemainder hcop (bVal P t % (k : ℤ)).toNat (P.1 % (m : ℤ)).toNat).1
      else 0 := by rfl

/-- For coprime positive moduli `1 ≤ k` and `1 ≤ m`, `qCoord k m P t < k * m`. -/
theorem qCoord_lt {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hcop : Nat.Coprime k m)
    (P : ℤ × ℤ × ℤ) (t : ℤ) :
    qCoord k m P t < k * m := by
  rw [qCoord_def]
  split_ifs
  exact Nat.chineseRemainder_lt_mul hcop _ _ (by omega) (by omega)

/-- For `1 ≤ m` and `Nat.Coprime k m`, `qCoord k m P t` is congruent to `P.1` modulo `m`. -/
theorem qCoord_modEq_m {k m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime k m)
    (P : ℤ × ℤ × ℤ) (t : ℤ) :
    (qCoord k m P t : ℤ) ≡ P.1 [ZMOD m] := by
  rw [qCoord_def]
  split_ifs
  have hmod :
      (Nat.chineseRemainder hcop (bVal P t % (k : ℤ)).toNat (P.1 % (m : ℤ)).toNat).1 ≡
        (P.1 % (m : ℤ)).toNat [MOD m] :=
    (Nat.chineseRemainder hcop _ _).2.2
  have hcast : ((P.1 % (m : ℤ)).toNat : ℤ) = P.1 % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg P.1 (by omega))
  exact (Int.natCast_modEq_iff.mpr hmod).trans (hcast ▸ Int.mod_modEq P.1 m)

/-- For `1 ≤ k` and `Nat.Coprime k m`, `qCoord k m P t` is congruent to `bVal P t` modulo `k`. -/
theorem qCoord_modEq_k {k m : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime k m)
    (P : ℤ × ℤ × ℤ) (t : ℤ) :
    (qCoord k m P t : ℤ) ≡ bVal P t [ZMOD k] := by
  rw [qCoord_def]
  split_ifs
  have hmod :
      (Nat.chineseRemainder hcop (bVal P t % (k : ℤ)).toNat (P.1 % (m : ℤ)).toNat).1 ≡
        (bVal P t % (k : ℤ)).toNat [MOD k] :=
    (Nat.chineseRemainder hcop _ _).2.1
  have hcast : ((bVal P t % (k : ℤ)).toNat : ℤ) = bVal P t % (k : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (bVal P t) (by omega))
  exact (Int.natCast_modEq_iff.mpr hmod).trans (hcast ▸ Int.mod_modEq (bVal P t) k)

/-- Uniqueness of `qCoord`: any natural number `q' < k * m` congruent to `P.1` modulo `m` and to
`bVal P t` modulo `k` equals `qCoord k m P t`. -/
theorem qCoord_unique {k m q' : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hcop : Nat.Coprime k m)
    {P : ℤ × ℤ × ℤ} {t : ℤ} (hq' : q' < k * m) (hm_eq : (q' : ℤ) ≡ P.1 [ZMOD m])
    (hk_eq : (q' : ℤ) ≡ bVal P t [ZMOD k]) :
    q' = qCoord k m P t := by
  have h1 : (q' : ℤ) ≡ (qCoord k m P t : ℤ) [ZMOD k] :=
    hk_eq.trans (qCoord_modEq_k hk hcop P t).symm
  have h2 : (q' : ℤ) ≡ (qCoord k m P t : ℤ) [ZMOD m] :=
    hm_eq.trans (qCoord_modEq_m hm hcop P t).symm
  have hmul : (q' : ℤ) ≡ (qCoord k m P t : ℤ) [ZMOD (k : ℤ) * (m : ℤ)] :=
    (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)).mp ⟨h1, h2⟩
  rw [← Nat.cast_mul, Int.natCast_modEq_iff] at hmul
  exact hmul.eq_of_lt_of_lt hq' (qCoord_lt hk hm hcop P t)

/-! ### Rank-4 points, construction sequence, distinctness, and multiplicities -/

/-- The rank-4 group element $g(P, t) = (y, x - z, q(P, t), t) \in C_n^4$ (`Fin 4 → ZMod n`)
associated with a pair `pt = ((x, y, z), t)`. -/
def tablePoint (k m n : ℕ) (pt : (ℤ × ℤ × ℤ) × ℤ) : Fin 4 → ZMod n :=
  fun i ↦ match i with
    | ⟨0, _⟩ => (pt.1.2.1 : ZMod n)
    | ⟨1, _⟩ => (pt.1.1 - pt.1.2.2 : ZMod n)
    | ⟨2, _⟩ => (qCoord k m pt.1 pt.2 : ZMod n)
    | ⟨3, _⟩ => (pt.2 : ZMod n)

/-- Definitional expansion of `tablePoint`. -/
theorem tablePoint_def (k m n : ℕ) (pt : (ℤ × ℤ × ℤ) × ℤ) :
    tablePoint k m n pt =
      fun i ↦ match i with
        | ⟨0, _⟩ => (pt.1.2.1 : ZMod n)
        | ⟨1, _⟩ => (pt.1.1 - pt.1.2.2 : ZMod n)
        | ⟨2, _⟩ => (qCoord k m pt.1 pt.2 : ZMod n)
        | ⟨3, _⟩ => (pt.2 : ZMod n) := by rfl

/-- Coordinate `0` of `tablePoint k m n pt` is `(y : ZMod n)`. -/
@[simp, grind =]
theorem tablePoint_zero (k m n : ℕ) (pt : (ℤ × ℤ × ℤ) × ℤ) :
    tablePoint k m n pt 0 = (pt.1.2.1 : ZMod n) := by rfl

/-- Coordinate `1` of `tablePoint k m n pt` is `(x - z : ZMod n)`. -/
@[simp, grind =]
theorem tablePoint_one (k m n : ℕ) (pt : (ℤ × ℤ × ℤ) × ℤ) :
    tablePoint k m n pt 1 = (pt.1.1 - pt.1.2.2 : ZMod n) := by rfl

/-- Coordinate `2` of `tablePoint k m n pt` is `(qCoord k m pt.1 pt.2 : ZMod n)`. -/
@[simp, grind =]
theorem tablePoint_two (k m n : ℕ) (pt : (ℤ × ℤ × ℤ) × ℤ) :
    tablePoint k m n pt 2 = (qCoord k m pt.1 pt.2 : ZMod n) := by rfl

/-- Coordinate `3` of `tablePoint k m n pt` is `(t : ZMod n)`. -/
@[simp, grind =]
theorem tablePoint_three (k m n : ℕ) (pt : (ℤ × ℤ × ℤ) × ℤ) :
    tablePoint k m n pt 3 = (pt.2 : ZMod n) := by rfl

/-- The eighteen-point sequence $S$ over `Fin 4 → ZMod n`, assigning multiplicity `n - 1` to each
pair in `highMultPairs` and multiplicity `m - 1` to each pair in `lowMultPairs k`. -/
def constructionSeq (k m n : ℕ) : Multiset (Fin 4 → ZMod n) :=
  (n - 1) • (highMultPairs.val.map (tablePoint k m n)) +
    (m - 1) • ((lowMultPairs k).val.map (tablePoint k m n))

/-- Definitional expansion of `constructionSeq`. -/
theorem constructionSeq_def (k m n : ℕ) :
    constructionSeq k m n =
      (n - 1) • (highMultPairs.val.map (tablePoint k m n)) +
        (m - 1) • ((lowMultPairs k).val.map (tablePoint k m n)) := by rfl

/-- Coordinate bounds satisfied by every label `P = (x, y, z)` occurring in
`highMultPairs ∪ lowMultPairs k`. -/
private lemma coord_bounds_of_mem_union {k : ℕ} {pt : (ℤ × ℤ × ℤ) × ℤ}
    (hpt : pt ∈ highMultPairs ∪ lowMultPairs k) :
    0 ≤ pt.1.1 ∧ pt.1.1 ≤ 2 ∧
      0 ≤ pt.1.2.1 ∧ pt.1.2.1 ≤ 2 ∧
      -1 ≤ pt.1.1 - pt.1.2.2 ∧ pt.1.1 - pt.1.2.2 ≤ 1 ∧
      pt.1.2.1 + (pt.1.1 - pt.1.2.2) ≤ 1 := by
  rcases Finset.mem_union.mp hpt with hH | hL
  · have hbase :
        ∀ p ∈ highMultPairs,
          0 ≤ p.1.1 ∧ p.1.1 ≤ 2 ∧ 0 ≤ p.1.2.1 ∧ p.1.2.1 ≤ 2 ∧
            -1 ≤ p.1.1 - p.1.2.2 ∧ p.1.1 - p.1.2.2 ≤ 1 ∧
            p.1.2.1 + (p.1.1 - p.1.2.2) ≤ 1 := by decide
    exact hbase pt hH
  · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl <;> (dsimp; omega)

private lemma eq_of_dvd_sub_of_lt {a b d : ℤ} (hdvd : d ∣ b - a) (hlo : -d < b - a)
    (hhi : b - a < d) : a = b := by
  have h0 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨hlo, hhi⟩)
  omega

private lemma eq_of_zmod_eq_of_lt {n : ℕ} {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n))
    (hlo : -(n : ℤ) < b - a) (hhi : b - a < (n : ℤ)) : a = b :=
  eq_of_dvd_sub_of_lt ((ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h) hlo hhi

private lemma snd_sub_bounds_of_fst_eq {k : ℕ} (hk : 1 ≤ k) {pt₁ pt₂ : (ℤ × ℤ × ℤ) × ℤ}
    (h₁ : pt₁ ∈ highMultPairs ∪ lowMultPairs k) (h₂ : pt₂ ∈ highMultPairs ∪ lowMultPairs k)
    (hP : pt₁.1 = pt₂.1) :
    -(k : ℤ) ≤ pt₂.2 - pt₁.2 ∧ pt₂.2 - pt₁.2 ≤ (k : ℤ) := by
  have hB : ∀ p ∈ highMultPairs, p.1 = (1, 0, 0) → p.2 = 2 := by decide
  have hD : ∀ p ∈ highMultPairs, p.1 = (0, 0, 1) → p.2 = 1 := by decide
  rcases Finset.mem_union.mp h₁ with h1H | h1L <;> rcases Finset.mem_union.mp h₂ with h2H | h2L
  · have hHH :
        ∀ p₁ ∈ highMultPairs, ∀ p₂ ∈ highMultPairs, p₁.1 = p₂.1 →
          -1 ≤ p₂.2 - p₁.2 ∧ p₂.2 - p₁.2 ≤ 1 := by decide
    have hb := hHH pt₁ h1H pt₂ h2H hP
    omega
  · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at h2L
    rcases h2L with rfl | rfl
    · have ht1 := hB pt₁ h1H hP
      dsimp at *; omega
    · have ht1 := hD pt₁ h1H hP
      dsimp at *; omega
  · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at h1L
    rcases h1L with rfl | rfl
    · have ht2 := hB pt₂ h2H hP.symm
      dsimp at *; omega
    · have ht2 := hD pt₂ h2H hP.symm
      dsimp at *; omega
  · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at h1L h2L
    rcases h1L with rfl | rfl <;> rcases h2L with rfl | rfl <;> (dsimp at *; omega)

/-- For `2 ≤ k`, `3 ≤ m`, `Nat.Coprime k m`, and `n = k * m`, the eighteen points
`tablePoint k m n pt` for `pt ∈ highMultPairs ∪ lowMultPairs k` are pairwise distinct. -/
theorem injOn_tablePoint {k m n : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m) (hcop : Nat.Coprime k m)
    (hn : n = k * m) :
    Set.InjOn (tablePoint k m n) ↑(highMultPairs ∪ lowMultPairs k) := by
  have hn6 : 6 ≤ n := by
    rw [hn]
    exact Nat.mul_le_mul hk hm
  intro pt₁ h₁ pt₂ h₂ heq
  rw [Finset.mem_coe] at h₁ h₂
  have hb₁ := coord_bounds_of_mem_union h₁
  have hb₂ := coord_bounds_of_mem_union h₂
  have hy : pt₁.1.2.1 = pt₂.1.2.1 := by
    have h0 : (pt₁.1.2.1 : ZMod n) = (pt₂.1.2.1 : ZMod n) := by simpa using congrFun heq 0
    exact eq_of_zmod_eq_of_lt h0 (by omega) (by omega)
  have hxz : pt₁.1.1 - pt₁.1.2.2 = pt₂.1.1 - pt₂.1.2.2 := by
    have h1 : ((pt₁.1.1 - pt₁.1.2.2 : ℤ) : ZMod n) = ((pt₂.1.1 - pt₂.1.2.2 : ℤ) : ZMod n) := by
      simpa using congrFun heq 1
    exact eq_of_zmod_eq_of_lt h1 (by omega) (by omega)
  have hx : pt₁.1.1 = pt₂.1.1 := by
    have h2 : ((qCoord k m pt₁.1 pt₁.2 : ℤ) : ZMod n) =
        ((qCoord k m pt₂.1 pt₂.2 : ℤ) : ZMod n) := by simpa using congrFun heq 2
    have hq_mod_n : (qCoord k m pt₁.1 pt₁.2 : ℤ) ≡ (qCoord k m pt₂.1 pt₂.2 : ℤ) [ZMOD n] :=
      (ZMod.intCast_eq_intCast_iff _ _ n).mp h2
    have hmn_dvd : (m : ℤ) ∣ (n : ℤ) := by rw [hn, Nat.cast_mul]; exact dvd_mul_left _ _
    have hx_mod_m : pt₁.1.1 ≡ pt₂.1.1 [ZMOD m] :=
      (qCoord_modEq_m (by omega) hcop pt₁.1 pt₁.2).symm.trans
        ((hq_mod_n.of_dvd hmn_dvd).trans (qCoord_modEq_m (by omega) hcop pt₂.1 pt₂.2))
    exact eq_of_dvd_sub_of_lt hx_mod_m.dvd (by omega) (by omega)
  have hP : pt₁.1 = pt₂.1 := by
    ext
    · exact hx
    · exact hy
    · omega
  have ht : pt₁.2 = pt₂.2 := by
    have h3 : (pt₁.2 : ZMod n) = (pt₂.2 : ZMod n) := by simpa using congrFun heq 3
    have hbnd := snd_sub_bounds_of_fst_eq (by omega) h₁ h₂ hP
    have hk_lt_n : (k : ℤ) < (n : ℤ) := by
      have hkm : k * 1 < k * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    exact eq_of_zmod_eq_of_lt h3 (by omega) (by omega)
  exact Prod.ext hP ht

/-- The sequence `constructionSeq k m n` has length `16 * (n - 1) + 2 * (m - 1)`. -/
@[simp]
theorem card_constructionSeq (k m n : ℕ) :
    (constructionSeq k m n).card = 16 * (n - 1) + 2 * (m - 1) := by
  rw [constructionSeq_def, Multiset.card_add, Multiset.card_nsmul, Multiset.card_nsmul,
    Multiset.card_map, Multiset.card_map, ← Finset.card_def, ← Finset.card_def,
    card_highMultPairs, card_lowMultPairs]
  ring

private lemma nodup_map_tablePoint_of_subset {k m n : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    (hcop : Nat.Coprime k m) (hn : n = k * m) {s : Finset ((ℤ × ℤ × ℤ) × ℤ)}
    (hs : s ⊆ highMultPairs ∪ lowMultPairs k) :
    (s.val.map (tablePoint k m n)).Nodup := by
  refine s.nodup.map_on fun x hx y hy hxy ↦ ?_
  exact injOn_tablePoint hk hm hcop hn (Finset.mem_coe.mpr (hs hx))
    (Finset.mem_coe.mpr (hs hy)) hxy

/-- Every pair `pt ∈ highMultPairs` produces an element of multiplicity `n - 1` in
`constructionSeq k m n`. -/
theorem seqMult_constructionSeq_of_mem_highMultPairs {k m n : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    (hcop : Nat.Coprime k m) (hn : n = k * m) {pt : (ℤ × ℤ × ℤ) × ℤ}
    (hpt : pt ∈ highMultPairs) :
    seqMult (tablePoint k m n pt) (constructionSeq k m n) = n - 1 := by
  have hndH : (highMultPairs.val.map (tablePoint k m n)).Nodup :=
    nodup_map_tablePoint_of_subset hk hm hcop hn Finset.subset_union_left
  have hmemH : tablePoint k m n pt ∈ highMultPairs.val.map (tablePoint k m n) :=
    Multiset.mem_map_of_mem _ hpt
  have hmultH :
      seqMult (tablePoint k m n pt) (highMultPairs.val.map (tablePoint k m n)) = 1 :=
    seqMult_eq_one_of_mem_of_nodup hndH hmemH
  have hdisj := disjoint_highMultPairs_lowMultPairs (k := k) (by omega)
  have hinj := injOn_tablePoint hk hm hcop hn
  have hmultL :
      seqMult (tablePoint k m n pt) ((lowMultPairs k).val.map (tablePoint k m n)) = 0 := by
    refine seqMult_map_eq_zero_of_forall_ne (tablePoint k m n) fun q hq hqp ↦ ?_
    have hq_ne : q ≠ pt := fun h ↦ Finset.disjoint_left.mp hdisj hpt (h ▸ hq)
    exact hq_ne (hinj (Finset.mem_coe.mpr (Finset.mem_union_right _ hq))
      (Finset.mem_coe.mpr (Finset.mem_union_left _ hpt)) hqp)
  rw [constructionSeq_def, seqMult_add, seqMult_nsmul, seqMult_nsmul, hmultH, hmultL]
  omega

/-- Every pair `pt ∈ lowMultPairs k` produces an element of multiplicity `m - 1` in
`constructionSeq k m n`. -/
theorem seqMult_constructionSeq_of_mem_lowMultPairs {k m n : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    (hcop : Nat.Coprime k m) (hn : n = k * m) {pt : (ℤ × ℤ × ℤ) × ℤ}
    (hpt : pt ∈ lowMultPairs k) :
    seqMult (tablePoint k m n pt) (constructionSeq k m n) = m - 1 := by
  have hndL : ((lowMultPairs k).val.map (tablePoint k m n)).Nodup :=
    nodup_map_tablePoint_of_subset hk hm hcop hn Finset.subset_union_right
  have hmemL : tablePoint k m n pt ∈ (lowMultPairs k).val.map (tablePoint k m n) :=
    Multiset.mem_map_of_mem _ hpt
  have hmultL :
      seqMult (tablePoint k m n pt) ((lowMultPairs k).val.map (tablePoint k m n)) = 1 :=
    seqMult_eq_one_of_mem_of_nodup hndL hmemL
  have hdisj := disjoint_highMultPairs_lowMultPairs (k := k) (by omega)
  have hinj := injOn_tablePoint hk hm hcop hn
  have hmultH :
      seqMult (tablePoint k m n pt) (highMultPairs.val.map (tablePoint k m n)) = 0 := by
    refine seqMult_map_eq_zero_of_forall_ne (tablePoint k m n) fun q hq hqp ↦ ?_
    have hq_ne : q ≠ pt := fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hq) hpt
    exact hq_ne (hinj (Finset.mem_coe.mpr (Finset.mem_union_left _ hq))
      (Finset.mem_coe.mpr (Finset.mem_union_right _ hpt)) hqp)
  rw [constructionSeq_def, seqMult_add, seqMult_nsmul, seqMult_nsmul, hmultH, hmultL]
  omega

/-- For `2 ≤ k`, `3 ≤ m`, `Nat.Coprime k m`, and `n = k * m`, `constructionSeq k m n` contains an
element of multiplicity `n - 1`. -/
theorem exists_mem_seqMult_constructionSeq_eq_pred {k m n : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    (hcop : Nat.Coprime k m) (hn : n = k * m) :
    ∃ g ∈ constructionSeq k m n, seqMult g (constructionSeq k m n) = n - 1 := by
  have hn6 : 6 ≤ n := by
    rw [hn]
    exact Nat.mul_le_mul hk hm
  have hmem0 : (((0, 0, 0), 0) : (ℤ × ℤ × ℤ) × ℤ) ∈ highMultPairs := by decide
  have hmult := seqMult_constructionSeq_of_mem_highMultPairs hk hm hcop hn hmem0
  refine ⟨tablePoint k m n ((0, 0, 0), 0), ?_, hmult⟩
  rw [← seqMult_pos_iff, hmult]
  omega

/-! ### Absence of $n$-term zero-sum subsequences in `constructionSeq` -/

private lemma sum_count_eq_card_of_subset {α : Type*} [DecidableEq α] {A : Finset α}
    {U : Multiset α} (hU : ∀ x ∈ U, x ∈ A) :
    ∑ x ∈ A, Multiset.count x U = U.card := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a U ih =>
    have ha : a ∈ A := hU a (Multiset.mem_cons_self a U)
    have hU' : ∀ x ∈ U, x ∈ A := fun x hx ↦ hU x (Multiset.mem_cons_of_mem hx)
    have hcongr :
        ∑ x ∈ A, Multiset.count x (a ::ₘ U) =
          ∑ x ∈ A, (Multiset.count x U + if x = a then 1 else 0) :=
      Finset.sum_congr rfl fun x _ ↦ Multiset.count_cons x a U
    rw [hcongr, Finset.sum_add_distrib, ih hU', Finset.sum_ite_eq' A a]
    simp [ha]

private lemma sum_map_eq_sum_count_nsmul {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {A : Finset α} {U : Multiset α} (hU : ∀ x ∈ U, x ∈ A) (f : α → M) :
    (U.map f).sum = ∑ x ∈ A, Multiset.count x U • f x := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a U ih =>
    have ha : a ∈ A := hU a (Multiset.mem_cons_self a U)
    have hU' : ∀ x ∈ U, x ∈ A := fun x hx ↦ hU x (Multiset.mem_cons_of_mem hx)
    have hcongr :
        ∑ x ∈ A, Multiset.count x (a ::ₘ U) • f x =
          ∑ x ∈ A, (Multiset.count x U • f x + if x = a then f x else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Multiset.count_cons, add_nsmul]
      split_ifs <;> simp
    rw [Multiset.map_cons, Multiset.sum_cons, ih hU', hcongr, Finset.sum_add_distrib,
      Finset.sum_ite_eq' A a]
    simp [ha, add_comm]

private lemma dvd_sum_int_of_zmod_sum_eq_zero {α : Type*} {n : ℕ} {A : Finset α} (c : α → ℕ)
    (w : α → ℤ) (h : ∑ x ∈ A, c x • (w x : ZMod n) = 0) :
    (n : ℤ) ∣ ∑ x ∈ A, (c x : ℤ) * w x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simpa [nsmul_eq_mul] using h

private lemma sum_modEq_of_forall_modEq {α : Type*} {d : ℤ} {A : Finset α} {f g : α → ℤ}
    (h : ∀ x ∈ A, f x ≡ g x [ZMOD d]) :
    ∑ x ∈ A, f x ≡ ∑ x ∈ A, g x [ZMOD d] := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma mul_dvd_of_coprime {k m : ℕ} (hcop : Nat.Coprime k m) {S : ℤ}
    (hk : (k : ℤ) ∣ S) (hm : (m : ℤ) ∣ S) : ((k * m : ℕ) : ℤ) ∣ S := by
  rw [Nat.cast_mul, ← Int.modEq_zero_iff_dvd,
    ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)]
  exact ⟨Int.modEq_zero_iff_dvd.mpr hk, Int.modEq_zero_iff_dvd.mpr hm⟩

private lemma dvd_of_odd_of_dvd_two_mul {m : ℕ} (hodd : Odd m) {S : ℤ}
    (h : (m : ℤ) ∣ 2 * S) : (m : ℤ) ∣ S := by
  rcases hodd with ⟨d, rfl⟩
  have hid : S = ((2 * d + 1 : ℕ) : ℤ) * S - (d : ℤ) * (2 * S) := by
    push_cast
    ring
  rw [hid]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

private lemma coprime_two_pow_of_odd (a : ℕ) {m : ℕ} (hodd : Odd m) :
    Nat.Coprime (2 ^ a) m := by
  have hcop2 : Nat.Coprime 2 m := by
    rcases hodd with ⟨d, rfl⟩
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    simp
  exact hcop2.pow_left a

/-- Nonnegative weighted integer sum vanishing helper: if `f x ≥ 0` on the support of `c`, then
`∑ x ∈ A, c x * f x ≥ 0`, with equality forcing `f x = 0` wherever `c x ≠ 0`. -/
private lemma weighted_sum_nonneg_and_eq_zero {α : Type*} {A : Finset α} {c : α → ℕ} {f : α → ℤ}
    (hf : ∀ x ∈ A, c x ≠ 0 → 0 ≤ f x) :
    (0 ≤ ∑ x ∈ A, (c x : ℤ) * f x) ∧
      (∑ x ∈ A, (c x : ℤ) * f x = 0 → ∀ x ∈ A, c x ≠ 0 → f x = 0) := by
  have hterm : ∀ x ∈ A, 0 ≤ (c x : ℤ) * f x := fun x hx ↦ by
    by_cases hcx : c x = 0
    · simp [hcx]
    · exact mul_nonneg (Nat.cast_nonneg _) (hf x hx hcx)
  refine ⟨Finset.sum_nonneg hterm, fun hsum x hx hcx ↦ ?_⟩
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum x hx
  rcases mul_eq_zero.mp hzero with hc0 | hf0
  · exact absurd (Nat.cast_eq_zero.mp hc0) hcx
  · exact hf0

/-- Step 1 of the zero-sum exclusion argument: since the lattice triangle
`{(Y, V) : Y ≥ 0, V ≥ -1, Y + V ≤ 1}` has no interior integer point, all active pairs lie on one
of its three boundary sides (`y = 0`, `x - z = -1`, or `y + (x - z) = 1`). -/
private lemma step1_three_sides {k n : ℕ} (hn : 1 ≤ n)
    {c : ((ℤ × ℤ × ℤ) × ℤ) → ℕ}
    (hsum_c : ∑ pt ∈ highMultPairs ∪ lowMultPairs k, c pt = n)
    (hy_dvd : (n : ℤ) ∣ ∑ pt ∈ highMultPairs ∪ lowMultPairs k, (c pt : ℤ) * pt.1.2.1)
    (hxz_dvd :
      (n : ℤ) ∣ ∑ pt ∈ highMultPairs ∪ lowMultPairs k, (c pt : ℤ) * (pt.1.1 - pt.1.2.2)) :
    (∀ pt ∈ highMultPairs ∪ lowMultPairs k, c pt ≠ 0 → pt.1.2.1 = 0) ∨
      (∀ pt ∈ highMultPairs ∪ lowMultPairs k, c pt ≠ 0 → pt.1.1 - pt.1.2.2 = -1) ∨
      (∀ pt ∈ highMultPairs ∪ lowMultPairs k, c pt ≠ 0 →
        pt.1.2.1 + (pt.1.1 - pt.1.2.2) = 1) := by
  let A := highMultPairs ∪ lowMultPairs k
  have hsum_int : ∑ pt ∈ A, (c pt : ℤ) = (n : ℤ) := by exact_mod_cast hsum_c
  rcases hy_dvd with ⟨Y, hY⟩
  rcases hxz_dvd with ⟨V, hV⟩
  have hw1 := weighted_sum_nonneg_and_eq_zero (A := A) (c := c) (f := fun pt ↦ pt.1.2.1)
    fun pt hpt _ ↦ (coord_bounds_of_mem_union hpt).2.2.1
  have hw2 := weighted_sum_nonneg_and_eq_zero (A := A) (c := c)
    (f := fun pt ↦ pt.1.1 - pt.1.2.2 + 1)
    fun pt hpt _ ↦ by
      have hb := coord_bounds_of_mem_union hpt
      omega
  have hw3 := weighted_sum_nonneg_and_eq_zero (A := A) (c := c)
    (f := fun pt ↦ 1 - (pt.1.2.1 + (pt.1.1 - pt.1.2.2)))
    fun pt hpt _ ↦ by
      have hb := coord_bounds_of_mem_union hpt
      omega
  have hsum2 : ∑ pt ∈ A, (c pt : ℤ) * (pt.1.1 - pt.1.2.2 + 1) = (n : ℤ) * (V + 1) := by
    calc
      ∑ pt ∈ A, (c pt : ℤ) * (pt.1.1 - pt.1.2.2 + 1) =
          (∑ pt ∈ A, (c pt : ℤ) * (pt.1.1 - pt.1.2.2)) + ∑ pt ∈ A, (c pt : ℤ) := by
        simp [mul_add, Finset.sum_add_distrib]
      _ = (n : ℤ) * V + (n : ℤ) := by rw [hV, hsum_int]
      _ = (n : ℤ) * (V + 1) := by ring
  have hsum3 :
      ∑ pt ∈ A, (c pt : ℤ) * (1 - (pt.1.2.1 + (pt.1.1 - pt.1.2.2))) =
        (n : ℤ) * (1 - Y - V) := by
    calc
      ∑ pt ∈ A, (c pt : ℤ) * (1 - (pt.1.2.1 + (pt.1.1 - pt.1.2.2))) =
          (∑ pt ∈ A, (c pt : ℤ)) -
            ((∑ pt ∈ A, (c pt : ℤ) * pt.1.2.1) +
              ∑ pt ∈ A, (c pt : ℤ) * (pt.1.1 - pt.1.2.2)) := by
        simp [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (n : ℤ) - ((n : ℤ) * Y + (n : ℤ) * V) := by rw [hsum_int, hY, hV]
      _ = (n : ℤ) * (1 - Y - V) := by ring
  have hnpos : (0 : ℤ) < (n : ℤ) := by omega
  have hY_nonneg : 0 ≤ Y := nonneg_of_mul_nonneg_right (hY ▸ hw1.1) hnpos
  have hV1_nonneg : 0 ≤ V + 1 := nonneg_of_mul_nonneg_right (hsum2 ▸ hw2.1) hnpos
  have hYV_le : 0 ≤ 1 - Y - V := nonneg_of_mul_nonneg_right (hsum3 ▸ hw3.1) hnpos
  have htri : Y = 0 ∨ V = -1 ∨ Y + V = 1 := by omega
  rcases htri with rfl | rfl | hYV
  · refine Or.inl (hw1.2 ?_)
    simpa [A] using hY
  · refine Or.inr (Or.inl fun pt hpt hc ↦ ?_)
    have h0 := hw2.2 (by simp [hsum2]) pt hpt hc
    omega
  · refine Or.inr (Or.inr fun pt hpt hc ↦ ?_)
    have h1YV : 1 - Y - V = 0 := by omega
    have h0 := hw3.2 (by simp [hsum3, h1YV]) pt hpt hc
    omega

/-- Binary-coordinate constancy: if `u` takes values in `{0, 1}` on the support of `c`,
`∑ x ∈ A, c x = n ≥ 1`, and `n ∣ ∑ x ∈ A, c x * u x`, then `u` is constant across all `x ∈ A` with
`c x ≠ 0`. -/
private lemma binary_coord_const_of_dvd {α : Type*} {n : ℕ} (hn : 1 ≤ n) {A : Finset α}
    {c : α → ℕ} (hsum_c : ∑ x ∈ A, c x = n) {u : α → ℤ}
    (hu : ∀ x ∈ A, c x ≠ 0 → u x = 0 ∨ u x = 1)
    (hdvd : (n : ℤ) ∣ ∑ x ∈ A, (c x : ℤ) * u x) :
    ∀ x₁ ∈ A, c x₁ ≠ 0 → ∀ x₂ ∈ A, c x₂ ≠ 0 → u x₁ = u x₂ := by
  have hsum_int : ∑ x ∈ A, (c x : ℤ) = (n : ℤ) := by exact_mod_cast hsum_c
  rcases hdvd with ⟨U₀, hU₀⟩
  have hw0 := weighted_sum_nonneg_and_eq_zero (A := A) (c := c) (f := u) fun x hx hcx ↦ by
    rcases hu x hx hcx with h0 | h1 <;> omega
  have hw1 := weighted_sum_nonneg_and_eq_zero (A := A) (c := c) (f := fun x ↦ 1 - u x)
    fun x hx hcx ↦ by
      rcases hu x hx hcx with h0 | h1 <;> omega
  have hsum1 : ∑ x ∈ A, (c x : ℤ) * (1 - u x) = (n : ℤ) * (1 - U₀) := by
    calc
      ∑ x ∈ A, (c x : ℤ) * (1 - u x) =
          (∑ x ∈ A, (c x : ℤ)) - ∑ x ∈ A, (c x : ℤ) * u x := by
        simp [mul_sub, Finset.sum_sub_distrib]
      _ = (n : ℤ) - (n : ℤ) * U₀ := by rw [hsum_int, hU₀]
      _ = (n : ℤ) * (1 - U₀) := by ring
  have hnpos : (0 : ℤ) < (n : ℤ) := by omega
  have hU_nonneg : 0 ≤ U₀ := nonneg_of_mul_nonneg_right (hU₀ ▸ hw0.1) hnpos
  have hU_le_one : 0 ≤ 1 - U₀ := nonneg_of_mul_nonneg_right (hsum1 ▸ hw1.1) hnpos
  have hU01 : U₀ = 0 ∨ U₀ = 1 := by omega
  intro x₁ hx₁ hc₁ x₂ hx₂ hc₂
  rcases hU01 with rfl | rfl
  · rw [hw0.2 (by simp [hU₀]) x₁ hx₁ hc₁, hw0.2 (by simp [hU₀]) x₂ hx₂ hc₂]
  · have h1 := hw1.2 (by simp [hsum1]) x₁ hx₁ hc₁
    have h2 := hw1.2 (by simp [hsum1]) x₂ hx₂ hc₂
    omega

/-- Unified binary-pair constancy helper for Step 2: if binary functions `u, v` have `n`-divisible
weighted sums and separate labels on the support of `c`, then all active pairs share the same
label `pt.1`. -/
private lemma fst_const_of_binary_pair {n : ℕ} (hn : 1 ≤ n) {A : Finset ((ℤ × ℤ × ℤ) × ℤ)}
    {c : ((ℤ × ℤ × ℤ) × ℤ) → ℕ} (hsum_c : ∑ pt ∈ A, c pt = n)
    {u v : ((ℤ × ℤ × ℤ) × ℤ) → ℤ}
    (hu : ∀ pt ∈ A, c pt ≠ 0 → u pt = 0 ∨ u pt = 1)
    (hv : ∀ pt ∈ A, c pt ≠ 0 → v pt = 0 ∨ v pt = 1)
    (hu_dvd : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * u pt)
    (hv_dvd : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * v pt)
    (hsep : ∀ pt₁ ∈ A, c pt₁ ≠ 0 → ∀ pt₂ ∈ A, c pt₂ ≠ 0 →
      u pt₁ = u pt₂ → v pt₁ = v pt₂ → pt₁.1 = pt₂.1) :
    ∀ pt₁ ∈ A, c pt₁ ≠ 0 → ∀ pt₂ ∈ A, c pt₂ ≠ 0 → pt₁.1 = pt₂.1 := by
  have hu_const := binary_coord_const_of_dvd hn hsum_c hu hu_dvd
  have hv_const := binary_coord_const_of_dvd hn hsum_c hv hv_dvd
  intro pt₁ h₁ hc₁ pt₂ h₂ hc₂
  exact hsep pt₁ h₁ hc₁ pt₂ h₂ hc₂ (hu_const pt₁ h₁ hc₁ pt₂ h₂ hc₂)
    (hv_const pt₁ h₁ hc₁ pt₂ h₂ hc₂)

private lemma side1_props {k : ℕ} {pt : (ℤ × ℤ × ℤ) × ℤ}
    (hpt : pt ∈ highMultPairs ∪ lowMultPairs k) (hy : pt.1.2.1 = 0) :
    (pt.1.1 = 0 ∨ pt.1.1 = 1) ∧ (pt.1.2.2 = 0 ∨ pt.1.2.2 = 1) ∧
      pt.1.1 ≡ bVal pt.1 pt.2 + pt.2 [ZMOD k] := by
  rcases Finset.mem_union.mp hpt with hH | hL
  · have hbase :
        ∀ p ∈ highMultPairs, p.1.2.1 = 0 →
          (p.1.1 = 0 ∨ p.1.1 = 1) ∧ (p.1.2.2 = 0 ∨ p.1.2.2 = 1) ∧
            p.1.1 = bVal p.1 p.2 + p.2 := by decide
    rcases hbase pt hH hy with ⟨hx, hz, heq⟩
    exact ⟨hx, hz, heq ▸ Int.ModEq.rfl⟩
  · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · refine ⟨Or.inr rfl, Or.inl rfl, ?_⟩
      change (1 : ℤ) ≡ -1 + (2 + (k : ℤ)) [ZMOD k]
      have hrew : (-1 : ℤ) + (2 + (k : ℤ)) = 1 + (k : ℤ) := by ring
      rw [hrew]
      simp
    · refine ⟨Or.inl rfl, Or.inr rfl, ?_⟩
      change (0 : ℤ) ≡ -1 + (1 + (k : ℤ)) [ZMOD k]
      have hrew : (-1 : ℤ) + (1 + (k : ℤ)) = (k : ℤ) := by ring
      rw [hrew]
      exact Int.modulus_modEq_zero.symm

private lemma side2_props {k : ℕ} {pt : (ℤ × ℤ × ℤ) × ℤ}
    (hpt : pt ∈ highMultPairs ∪ lowMultPairs k) (hxz : pt.1.1 - pt.1.2.2 = -1) :
    (pt.1.1 = 0 ∨ pt.1.1 = 1) ∧ (pt.1.2.1 - pt.1.1 = 0 ∨ pt.1.2.1 - pt.1.1 = 1) ∧
      bVal pt.1 pt.2 = pt.1.1 - 1 := by
  rcases Finset.mem_union.mp hpt with hH | hL
  · have hbase :
        ∀ p ∈ highMultPairs, p.1.1 - p.1.2.2 = -1 →
          (p.1.1 = 0 ∨ p.1.1 = 1) ∧ (p.1.2.1 - p.1.1 = 0 ∨ p.1.2.1 - p.1.1 = 1) ∧
            bVal p.1 p.2 = p.1.1 - 1 := by decide
    exact hbase pt hH hxz
  · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · dsimp at hxz; omega
    · exact ⟨Or.inl rfl, Or.inl rfl, rfl⟩

private lemma side3_props {k : ℕ} {pt : (ℤ × ℤ × ℤ) × ℤ}
    (hpt : pt ∈ highMultPairs ∪ lowMultPairs k)
    (hyxz : pt.1.2.1 + (pt.1.1 - pt.1.2.2) = 1) :
    (pt.1.2.2 / 2 = 0 ∨ pt.1.2.2 / 2 = 1) ∧
      (pt.1.2.1 - pt.1.2.2 / 2 = 0 ∨ pt.1.2.1 - pt.1.2.2 / 2 = 1) ∧
      pt.1.2.2 = 2 * (pt.1.2.2 / 2) ∧
      bVal pt.1 pt.2 = pt.1.2.2 / 2 - 1 := by
  rcases Finset.mem_union.mp hpt with hH | hL
  · have hbase :
        ∀ p ∈ highMultPairs, p.1.2.1 + (p.1.1 - p.1.2.2) = 1 →
          (p.1.2.2 / 2 = 0 ∨ p.1.2.2 / 2 = 1) ∧
            (p.1.2.1 - p.1.2.2 / 2 = 0 ∨ p.1.2.1 - p.1.2.2 / 2 = 1) ∧
            p.1.2.2 = 2 * (p.1.2.2 / 2) ∧ bVal p.1 p.2 = p.1.2.2 / 2 - 1 := by decide
    exact hbase pt hH hyxz
  · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl⟩
    · dsimp at hyxz; omega

/-- Step 2 of the zero-sum exclusion argument: in each of the three boundary cases from Step 1,
every pair `pt` occurring with positive weight `c pt ≠ 0` has the same triple `pt.1`. -/
private lemma step2_labels_coincide {k m n : ℕ} (hn_pos : 1 ≤ n) (hodd : Odd m)
    (hcop : Nat.Coprime k m) (hn : n = k * m)
    {c : ((ℤ × ℤ × ℤ) × ℤ) → ℕ}
    (hsum_c : ∑ pt ∈ highMultPairs ∪ lowMultPairs k, c pt = n)
    (hy_dvd : (n : ℤ) ∣ ∑ pt ∈ highMultPairs ∪ lowMultPairs k, (c pt : ℤ) * pt.1.2.1)
    (hxz_dvd :
      (n : ℤ) ∣ ∑ pt ∈ highMultPairs ∪ lowMultPairs k, (c pt : ℤ) * (pt.1.1 - pt.1.2.2))
    (ht_dvd : (n : ℤ) ∣ ∑ pt ∈ highMultPairs ∪ lowMultPairs k, (c pt : ℤ) * pt.2)
    (hx_dvd_m : (m : ℤ) ∣ ∑ pt ∈ highMultPairs ∪ lowMultPairs k, (c pt : ℤ) * pt.1.1)
    (hb_dvd_k :
      (k : ℤ) ∣ ∑ pt ∈ highMultPairs ∪ lowMultPairs k, (c pt : ℤ) * bVal pt.1 pt.2) :
    ∀ pt₁ ∈ highMultPairs ∪ lowMultPairs k, c pt₁ ≠ 0 →
      ∀ pt₂ ∈ highMultPairs ∪ lowMultPairs k, c pt₂ ≠ 0 → pt₁.1 = pt₂.1 := by
  let A := highMultPairs ∪ lowMultPairs k
  have hsum_int : ∑ pt ∈ A, (c pt : ℤ) = (n : ℤ) := by exact_mod_cast hsum_c
  have hk_dvd_n : (k : ℤ) ∣ (n : ℤ) := by rw [hn, Nat.cast_mul]; exact dvd_mul_right _ _
  have hm_dvd_n : (m : ℤ) ∣ (n : ℤ) := by rw [hn, Nat.cast_mul]; exact dvd_mul_left _ _
  rcases step1_three_sides hn_pos hsum_c hy_dvd hxz_dvd with hP1 | hP2 | hP3
  · -- Case `𝒫₁`: `y = 0`, binary pair `(u, v) = (x, z)`
    have hx_dvd_k : (k : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 := by
      have hmod :
          ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 ≡
            ∑ pt ∈ A, ((c pt : ℤ) * bVal pt.1 pt.2 + (c pt : ℤ) * pt.2) [ZMOD k] := by
        refine sum_modEq_of_forall_modEq fun pt hpt ↦ ?_
        by_cases hc : c pt = 0
        · simp [hc]
        · rw [← mul_add]
          exact (side1_props hpt (hP1 pt hpt hc)).2.2.mul_left (c pt : ℤ)
      rw [Finset.sum_add_distrib] at hmod
      exact hmod.symm.dvd_iff.mp (dvd_add hb_dvd_k (hk_dvd_n.trans ht_dvd))
    have hx_dvd_n : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 :=
      hn ▸ mul_dvd_of_coprime hcop hx_dvd_k hx_dvd_m
    have hz_dvd_n : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.1.2.2 := by
      have hid :
          ∑ pt ∈ A, (c pt : ℤ) * pt.1.2.2 =
            (∑ pt ∈ A, (c pt : ℤ) * pt.1.1) - ∑ pt ∈ A, (c pt : ℤ) * (pt.1.1 - pt.1.2.2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hid]
      exact dvd_sub hx_dvd_n hxz_dvd
    refine fst_const_of_binary_pair hn_pos hsum_c
      (u := fun pt ↦ pt.1.1) (v := fun pt ↦ pt.1.2.2)
      (fun pt hpt hc ↦ (side1_props hpt (hP1 pt hpt hc)).1)
      (fun pt hpt hc ↦ (side1_props hpt (hP1 pt hpt hc)).2.1)
      hx_dvd_n hz_dvd_n fun pt₁ h₁ hc₁ pt₂ h₂ hc₂ hx hz ↦ ?_
    have hy₁ := hP1 pt₁ h₁ hc₁
    have hy₂ := hP1 pt₂ h₂ hc₂
    ext <;> omega
  · -- Case `𝒫₂`: `x - z = -1`, binary pair `(u, v) = (x, y - x)`
    have hx_dvd_k : (k : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 := by
      have hid :
          ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 =
            (∑ pt ∈ A, (c pt : ℤ) * bVal pt.1 pt.2) + (n : ℤ) := by
        rw [← hsum_int, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun pt hpt ↦ ?_
        by_cases hc : c pt = 0
        · simp [hc]
        · rw [(side2_props hpt (hP2 pt hpt hc)).2.2]; ring
      rw [hid]
      exact dvd_add hb_dvd_k hk_dvd_n
    have hx_dvd_n : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 :=
      hn ▸ mul_dvd_of_coprime hcop hx_dvd_k hx_dvd_m
    have hv_dvd_n : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.1 - pt.1.1) := by
      have hid :
          ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.1 - pt.1.1) =
            (∑ pt ∈ A, (c pt : ℤ) * pt.1.2.1) - ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [hid]
      exact dvd_sub hy_dvd hx_dvd_n
    refine fst_const_of_binary_pair hn_pos hsum_c
      (u := fun pt ↦ pt.1.1) (v := fun pt ↦ pt.1.2.1 - pt.1.1)
      (fun pt hpt hc ↦ (side2_props hpt (hP2 pt hpt hc)).1)
      (fun pt hpt hc ↦ (side2_props hpt (hP2 pt hpt hc)).2.1)
      hx_dvd_n hv_dvd_n fun pt₁ h₁ hc₁ pt₂ h₂ hc₂ hx hyx ↦ ?_
    have hxz₁ := hP2 pt₁ h₁ hc₁
    have hxz₂ := hP2 pt₂ h₂ hc₂
    ext <;> omega
  · -- Case `𝒫₃`: `y + (x - z) = 1`, binary pair `(u, v) = (z / 2, y - z / 2)`
    have hu_dvd_k : (k : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.2 / 2) := by
      have hid :
          ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.2 / 2) =
            (∑ pt ∈ A, (c pt : ℤ) * bVal pt.1 pt.2) + (n : ℤ) := by
        rw [← hsum_int, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun pt hpt ↦ ?_
        by_cases hc : c pt = 0
        · simp [hc]
        · rw [(side3_props hpt (hP3 pt hpt hc)).2.2.2]; ring
      rw [hid]
      exact dvd_add hb_dvd_k hk_dvd_n
    have hu_dvd_m : (m : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.2 / 2) := by
      refine dvd_of_odd_of_dvd_two_mul hodd ?_
      have hid :
          2 * ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.2 / 2) =
            (∑ pt ∈ A, (c pt : ℤ) * pt.1.1) -
              ∑ pt ∈ A, (c pt : ℤ) * (pt.1.1 - pt.1.2.2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun pt hpt ↦ ?_
        by_cases hc : c pt = 0
        · simp [hc]
        · have hz2 := (side3_props hpt (hP3 pt hpt hc)).2.2.1
          calc
            2 * ((c pt : ℤ) * (pt.1.2.2 / 2)) = (c pt : ℤ) * (2 * (pt.1.2.2 / 2)) := by ring
            _ = (c pt : ℤ) * pt.1.2.2 := by rw [← hz2]
            _ = (c pt : ℤ) * pt.1.1 - (c pt : ℤ) * (pt.1.1 - pt.1.2.2) := by ring
      rw [hid]
      exact dvd_sub hx_dvd_m (hm_dvd_n.trans hxz_dvd)
    have hu_dvd_n : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.2 / 2) :=
      hn ▸ mul_dvd_of_coprime hcop hu_dvd_k hu_dvd_m
    have hv_dvd_n : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.1 - pt.1.2.2 / 2) := by
      have hid :
          ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.1 - pt.1.2.2 / 2) =
            (∑ pt ∈ A, (c pt : ℤ) * pt.1.2.1) -
              ∑ pt ∈ A, (c pt : ℤ) * (pt.1.2.2 / 2) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [hid]
      exact dvd_sub hy_dvd hu_dvd_n
    refine fst_const_of_binary_pair hn_pos hsum_c
      (u := fun pt ↦ pt.1.2.2 / 2) (v := fun pt ↦ pt.1.2.1 - pt.1.2.2 / 2)
      (fun pt hpt hc ↦ (side3_props hpt (hP3 pt hpt hc)).1)
      (fun pt hpt hc ↦ (side3_props hpt (hP3 pt hpt hc)).2.1)
      hu_dvd_n hv_dvd_n fun pt₁ h₁ hc₁ pt₂ h₂ hc₂ hu hv ↦ ?_
    have hs₁ := hP3 pt₁ h₁ hc₁
    have hs₂ := hP3 pt₂ h₂ hc₂
    have hz₁ := (side3_props h₁ hs₁).2.2.1
    have hz₂ := (side3_props h₂ hs₂).2.2.1
    ext <;> omega

private lemma sum_eq_add_of_support_subset_pair {α M : Type*} [AddCommMonoid M]
    {A : Finset α} {p₁ p₂ : α} (hp₁ : p₁ ∈ A) (hp₂ : p₂ ∈ A) (hne : p₁ ≠ p₂) {f : α → M}
    (hz : ∀ x ∈ A, x ≠ p₁ → x ≠ p₂ → f x = 0) :
    ∑ x ∈ A, f x = f p₁ + f p₂ := by
  classical
  have hsub : ({p₁, p₂} : Finset α) ⊆ A := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
  intro x hx hnot
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact hz x hx hnot.1 hnot.2

private lemma row_pair_sums {A : Finset ((ℤ × ℤ × ℤ) × ℤ)} {c : ((ℤ × ℤ × ℤ) × ℤ) → ℕ}
    {P₀ : ℤ × ℤ × ℤ} {t₁ t₂ : ℤ} (ht : t₁ ≠ t₂)
    (hp₁ : (P₀, t₁) ∈ A) (hp₂ : (P₀, t₂) ∈ A)
    (hoff : ∀ pt ∈ A, pt.1 ≠ P₀ → c pt = 0)
    (hrow : ∀ pt ∈ A, pt.1 = P₀ → pt = (P₀, t₁) ∨ pt = (P₀, t₂)) :
    c (P₀, t₁) + c (P₀, t₂) = ∑ pt ∈ A, c pt ∧
      ∑ pt ∈ A, (c pt : ℤ) * pt.2 = (c (P₀, t₁) : ℤ) * t₁ + (c (P₀, t₂) : ℤ) * t₂ := by
  have hne : (P₀, t₁) ≠ (P₀, t₂) := fun h ↦ ht (congrArg Prod.snd h)
  have hsupp : ∀ pt ∈ A, pt ≠ (P₀, t₁) → pt ≠ (P₀, t₂) → c pt = 0 := fun pt hpt h1 h2 ↦ by
    by_cases hP : pt.1 = P₀
    · rcases hrow pt hpt hP with rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
    · exact hoff pt hpt hP
  refine ⟨(sum_eq_add_of_support_subset_pair hp₁ hp₂ hne hsupp).symm, ?_⟩
  exact sum_eq_add_of_support_subset_pair hp₁ hp₂ hne fun pt hpt h1 h2 ↦ by
    simp [hsupp pt hpt h1 h2]

/-- Classification of the two available fourth coordinates in any single row of
`highMultPairs ∪ lowMultPairs k`. -/
private lemma mem_table_row_cases {k : ℕ} {pt₀ : (ℤ × ℤ × ℤ) × ℤ}
    (hpt₀ : pt₀ ∈ highMultPairs ∪ lowMultPairs k) :
    ((pt₀.1, 0) ∈ highMultPairs ∧ (pt₀.1, 1) ∈ highMultPairs ∧
      ∀ pt ∈ highMultPairs ∪ lowMultPairs k, pt.1 = pt₀.1 →
        pt = (pt₀.1, 0) ∨ pt = (pt₀.1, 1)) ∨
    (∃ t₀ : ℤ, (pt₀.1, t₀) ∈ highMultPairs ∧ (pt₀.1, t₀ + (k : ℤ)) ∈ lowMultPairs k ∧
      ∀ pt ∈ highMultPairs ∪ lowMultPairs k, pt.1 = pt₀.1 →
        pt = (pt₀.1, t₀) ∨ pt = (pt₀.1, t₀ + (k : ℤ))) := by
  by_cases hB : pt₀.1 = (1, 0, 0)
  · refine Or.inr ⟨2, by rw [hB]; decide, by rw [hB, lowMultPairs_def]; simp, fun pt hpt hP ↦ ?_⟩
    rw [hB] at hP ⊢
    rcases Finset.mem_union.mp hpt with hH | hL
    · have h2 : ∀ p ∈ highMultPairs, p.1 = (1, 0, 0) → p.2 = 2 := by decide
      exact Or.inl (Prod.ext hP (h2 pt hH hP))
    · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact Or.inr rfl
      · exact absurd (congrArg Prod.fst hP) (by dsimp; omega)
  · by_cases hD : pt₀.1 = (0, 0, 1)
    · refine Or.inr ⟨1, by rw [hD]; decide, by rw [hD, lowMultPairs_def]; simp, fun pt hpt hP ↦ ?_⟩
      rw [hD] at hP ⊢
      rcases Finset.mem_union.mp hpt with hH | hL
      · have h1 : ∀ p ∈ highMultPairs, p.1 = (0, 0, 1) → p.2 = 1 := by decide
        exact Or.inl (Prod.ext hP (h1 pt hH hP))
      · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl
        · exact absurd (congrArg Prod.fst hP) (by dsimp; omega)
        · exact Or.inr rfl
    · have hpt₀H : pt₀ ∈ highMultPairs := by
        rcases Finset.mem_union.mp hpt₀ with hH | hL
        · exact hH
        · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl
          · exact absurd rfl hB
          · exact absurd rfl hD
      have h01_mem :
          ∀ p ∈ highMultPairs, p.1 ≠ (1, 0, 0) → p.1 ≠ (0, 0, 1) →
            (p.1, 0) ∈ highMultPairs ∧ (p.1, 1) ∈ highMultPairs := by decide
      have h01_val :
          ∀ p ∈ highMultPairs, p.1 ≠ (1, 0, 0) → p.1 ≠ (0, 0, 1) →
            p.2 = 0 ∨ p.2 = 1 := by decide
      rcases h01_mem pt₀ hpt₀H hB hD with ⟨hm0, hm1⟩
      refine Or.inl ⟨hm0, hm1, fun pt hpt hP ↦ ?_⟩
      rcases Finset.mem_union.mp hpt with hH | hL
      · rcases h01_val pt hH (hP ▸ hB) (hP ▸ hD) with ht0 | ht1
        · exact Or.inl (Prod.ext hP ht0)
        · exact Or.inr (Prod.ext hP ht1)
      · rw [lowMultPairs_def, Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl
        · exact absurd hP.symm hB
        · exact absurd hP.symm hD

/-- For every `a ≥ 1` and odd `m ≥ 3`, with `k = 2 ^ a` and `n = k * m`, the eighteen-point
sequence `constructionSeq k m n` over `Fin 4 → ZMod n` has no zero-sum subsequence of length
`n`. -/
theorem not_hasZeroSumSubseq_constructionSeq {a k m n : ℕ} (ha : 1 ≤ a) (hk : k = 2 ^ a)
    (hm : 3 ≤ m) (hodd : Odd m) (hn : n = k * m) :
    ¬ HasZeroSumSubseq n (constructionSeq k m n) := by
  have hk2 : 2 ≤ k := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
      _ = k := hk.symm
  have hcop : Nat.Coprime k m := hk ▸ coprime_two_pow_of_odd a hodd
  have hn6 : 6 ≤ n := by
    rw [hn]
    exact Nat.mul_le_mul hk2 hm
  intro hzero
  rcases hasZeroSumSubseq_iff.mp hzero with ⟨W, hWle, hWcard, hWsum⟩
  let base : Multiset ((ℤ × ℤ × ℤ) × ℤ) :=
    (n - 1) • highMultPairs.val + (m - 1) • (lowMultPairs k).val
  have hmap_base : base.map (tablePoint k m n) = constructionSeq k m n := by
    rw [constructionSeq_def, Multiset.map_add, Multiset.map_nsmul, Multiset.map_nsmul]
  rcases exists_le_of_le_map (tablePoint k m n) (hmap_base.symm ▸ hWle) with ⟨U, hUbase, hUmap⟩
  let A := highMultPairs ∪ lowMultPairs k
  have hUA : ∀ pt ∈ U, pt ∈ A := fun pt hpt ↦ by
    rcases Multiset.mem_add.mp (Multiset.mem_of_le hUbase hpt) with hH | hL
    · exact Finset.mem_union_left _ (Multiset.mem_of_mem_nsmul hH)
    · exact Finset.mem_union_right _ (Multiset.mem_of_mem_nsmul hL)
  let c : ((ℤ × ℤ × ℤ) × ℤ) → ℕ := fun pt ↦ Multiset.count pt U
  have hdisj := disjoint_highMultPairs_lowMultPairs (k := k) (by omega)
  have hc_high : ∀ pt ∈ highMultPairs, c pt ≤ n - 1 := fun pt hpt ↦ by
    have hle := Multiset.count_le_of_le pt hUbase
    have hcH : Multiset.count pt highMultPairs.val = 1 :=
      Multiset.count_eq_one_of_mem highMultPairs.nodup hpt
    have hcL : Multiset.count pt (lowMultPairs k).val = 0 :=
      Multiset.count_eq_zero.mpr (Finset.disjoint_left.mp hdisj hpt)
    simpa [base, hcH, hcL] using hle
  have hc_low : ∀ pt ∈ lowMultPairs k, c pt ≤ m - 1 := fun pt hpt ↦ by
    have hle := Multiset.count_le_of_le pt hUbase
    have hcH : Multiset.count pt highMultPairs.val = 0 :=
      Multiset.count_eq_zero.mpr (Finset.disjoint_right.mp hdisj hpt)
    have hcL : Multiset.count pt (lowMultPairs k).val = 1 :=
      Multiset.count_eq_one_of_mem (lowMultPairs k).nodup hpt
    simpa [base, hcH, hcL] using hle
  have hsum_c : ∑ pt ∈ A, c pt = n :=
    (sum_count_eq_card_of_subset hUA).trans (by simpa [← hUmap] using hWcard)
  have hsum_pt : ∑ pt ∈ A, c pt • tablePoint k m n pt = 0 := by
    rw [← sum_map_eq_sum_count_nsmul hUA (tablePoint k m n), hUmap, hWsum]
  have hcoord : ∀ i : Fin 4, ∑ pt ∈ A, c pt • tablePoint k m n pt i = 0 := fun i ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hsum_pt i
  have hy_dvd : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.1.2.1 :=
    dvd_sum_int_of_zmod_sum_eq_zero c _ (by simpa using hcoord 0)
  have hxz_dvd : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * (pt.1.1 - pt.1.2.2) :=
    dvd_sum_int_of_zmod_sum_eq_zero c _ (by simpa using hcoord 1)
  have hq_dvd : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * (qCoord k m pt.1 pt.2 : ℤ) :=
    dvd_sum_int_of_zmod_sum_eq_zero c _ (by simpa using hcoord 2)
  have ht_dvd : (n : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.2 :=
    dvd_sum_int_of_zmod_sum_eq_zero c _ (by simpa using hcoord 3)
  have hx_dvd_m : (m : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * pt.1.1 := by
    have hmn : (m : ℤ) ∣ (n : ℤ) := by rw [hn, Nat.cast_mul]; exact dvd_mul_left _ _
    have hmod := sum_modEq_of_forall_modEq (A := A) fun pt _ ↦
      (qCoord_modEq_m (by omega) hcop pt.1 pt.2).mul_left (c pt : ℤ)
    exact hmod.dvd_iff.mp (hmn.trans hq_dvd)
  have hb_dvd_k : (k : ℤ) ∣ ∑ pt ∈ A, (c pt : ℤ) * bVal pt.1 pt.2 := by
    have hkn : (k : ℤ) ∣ (n : ℤ) := by rw [hn, Nat.cast_mul]; exact dvd_mul_right _ _
    have hmod := sum_modEq_of_forall_modEq (A := A) fun pt _ ↦
      (qCoord_modEq_k (by omega) hcop pt.1 pt.2).mul_left (c pt : ℤ)
    exact hmod.dvd_iff.mp (hkn.trans hq_dvd)
  have hall_const :=
    step2_labels_coincide (by omega) hodd hcop hn hsum_c hy_dvd hxz_dvd ht_dvd hx_dvd_m hb_dvd_k
  have hex_active : ∃ pt₀ ∈ A, c pt₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hz : ∑ pt ∈ A, c pt = 0 := Finset.sum_eq_zero hnone
    omega
  rcases hex_active with ⟨pt₀, hpt₀, hc₀_ne⟩
  have hzero_off : ∀ pt ∈ A, pt.1 ≠ pt₀.1 → c pt = 0 := fun pt hpt hne ↦ by
    by_contra hc
    exact hne (hall_const pt hpt hc pt₀ hpt₀ hc₀_ne)
  -- Step 3: fourth-coordinate contradiction on the unique active row `pt₀.1`
  rcases mem_table_row_cases hpt₀ with ⟨hm0, hm1, hrow⟩ | ⟨t₀, hm0, hmL, hrow⟩
  · rcases row_pair_sums (by omega) (Finset.mem_union_left _ hm0) (Finset.mem_union_left _ hm1)
        hzero_off hrow with ⟨hcard_pair, ht_pair⟩
    rw [hsum_c] at hcard_pair
    simp only [mul_zero, mul_one, zero_add] at ht_pair
    rw [ht_pair] at ht_dvd
    have hdvd_nat : n ∣ c (pt₀.1, 1) := Int.natCast_dvd_natCast.mp ht_dvd
    have hle0 : c (pt₀.1, 0) ≤ n - 1 := hc_high _ hm0
    have hle1 : c (pt₀.1, 1) ≤ n - 1 := hc_high _ hm1
    have hc1_zero : c (pt₀.1, 1) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat (by omega)
    omega
  · rcases row_pair_sums (by omega) (Finset.mem_union_left _ hm0) (Finset.mem_union_right _ hmL)
        hzero_off hrow with ⟨hcard_pair, ht_pair⟩
    rw [hsum_c] at hcard_pair
    have hcard_int :
        (c (pt₀.1, t₀) : ℤ) + (c (pt₀.1, t₀ + (k : ℤ)) : ℤ) = (n : ℤ) := by
      exact_mod_cast hcard_pair
    have ht_rew :
        ∑ pt ∈ A, (c pt : ℤ) * pt.2 =
          (n : ℤ) * t₀ + (k : ℤ) * (c (pt₀.1, t₀ + (k : ℤ)) : ℤ) := by
      calc
        ∑ pt ∈ A, (c pt : ℤ) * pt.2 =
            ((c (pt₀.1, t₀) : ℤ) + (c (pt₀.1, t₀ + (k : ℤ)) : ℤ)) * t₀ +
              (k : ℤ) * (c (pt₀.1, t₀ + (k : ℤ)) : ℤ) := by
          rw [ht_pair]; ring
        _ = (n : ℤ) * t₀ + (k : ℤ) * (c (pt₀.1, t₀ + (k : ℤ)) : ℤ) := by rw [hcard_int]
    rw [ht_rew] at ht_dvd
    have hkj_dvd : (n : ℤ) ∣ (k : ℤ) * (c (pt₀.1, t₀ + (k : ℤ)) : ℤ) := by
      simpa using dvd_sub ht_dvd (dvd_mul_right (n : ℤ) t₀)
    rw [hn, Nat.cast_mul] at hkj_dvd
    have hmj_dvd : (m : ℤ) ∣ (c (pt₀.1, t₀ + (k : ℤ)) : ℤ) :=
      Int.dvd_of_mul_dvd_mul_left (by omega) hkj_dvd
    have hdvd_nat : m ∣ c (pt₀.1, t₀ + (k : ℤ)) := Int.natCast_dvd_natCast.mp hmj_dvd
    have hle0 : c (pt₀.1, t₀) ≤ n - 1 := hc_high _ hm0
    have hlej : c (pt₀.1, t₀ + (k : ℤ)) ≤ m - 1 := hc_low _ hmL
    have hj_zero : c (pt₀.1, t₀ + (k : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat (by omega)
    omega

/-- Direct specialization of `not_hasZeroSumSubseq_constructionSeq` to `n = 2 ^ a * m` for `1 ≤ a`
and odd `3 ≤ m`. -/
theorem not_hasZeroSumSubseq_constructionSeq_two_pow {a m : ℕ} (ha : 1 ≤ a) (hm : 3 ≤ m)
    (hodd : Odd m) :
    ¬ HasZeroSumSubseq (2 ^ a * m) (constructionSeq (2 ^ a) m (2 ^ a * m)) :=
  not_hasZeroSumSubseq_constructionSeq ha rfl hm hodd rfl

end Papers.arxiv_2610_25271
