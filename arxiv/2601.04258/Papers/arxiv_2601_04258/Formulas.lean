module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Maniyar, "Enumeration of $n$-plexes",
   arXiv:2601.04258v1, https://arxiv.org/abs/2601.04258. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04258.Defs
public import PaperLib.Combinatorics.Enumerative.CycleIndex.Symmetric

/-!
# Explicit Cycle-Index Formulas for $S_p^{(r)}$ ($p \le 9$)

This module formalizes every explicit cycle-index formula from Section 4
of Arjun Maniyar, *Enumeration of $n$-plexes* (`arXiv:2601.04258v1`), under standard Lean axioms:

1. **Unmerged 11-term cycle index for $S_6^{(3)}$**: `palmerTermWeights_S6_3_length` verifies that
   `MulAction.palmerTermWeights 6 3` has `11` entries (one per integer partition of `6`),
   `palmerTermWeights_S6_3_unmerged_perm` verifies that those `11` weighted monomials form an exact
   permutation of the `11` displayed unmerged summands (before collecting duplicates), and
   `cycleIndex_S6_3_unmerged` proves the explicit unmerged 11-term formula for
   `MulAction.cycleIndex (symRGroup 6 3) (Set.powersetCard (Fin 6) 3)`.
2. **All six merged explicit cycle-index formulas**: `cycleIndex_S6_3` (9 terms),
   `cycleIndex_S7_3` (14 terms), `cycleIndex_S8_3` (22 terms), `cycleIndex_S9_3` (28 terms),
   `cycleIndex_S8_4` (18 terms, with the repaired factor $a_{12}^4$ in the eighth term), and
   `cycleIndex_S9_4` (30 terms), stated directly as `MvPolynomial ℕ+ ℚ` equalities on
   `MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r)`.
3. **Source-errata disproof for $Z(S_8^{(4)})$**: `zS8_4_printed` records the literal printed
   expression (omitting $a_{12}^4$ from the eighth term), `cycleIndex_S8_4_ne_printed` disproves
   equality with `MulAction.cycleIndex (symRGroup 8 4) (Set.powersetCard (Fin 8) 4)` by evaluating
   at $a_{12} = 0$, $a_k = 1$ ($k \ne 12$), and `eval_two_zS8_4_printed` /
   `eval_two_zS8_4_printed_ne` show that evaluating `zS8_4_printed` at $a_k = 2$ gives
   `29281354514767088 ≠ 29281354514767168` (off by `80` from Table 1).
4. **Complement-symmetry completion for $p \le 9$**: `cycleIndex_S7_4`, `cycleIndex_S8_5`,
   `cycleIndex_S9_5`, and `cycleIndex_S9_6` deduce the remaining $r \in \{4, 5, 6\}$ formulas for
   $p \le 9$ via `cycleIndex_symRGroup_compl`.

## Main declarations

- `Papers.arxiv_2601_04258.palmerTermWeights_S6_3_length`,
  `Papers.arxiv_2601_04258.palmerTermWeights_S6_3_unmerged_perm`,
  `Papers.arxiv_2601_04258.cycleIndex_S6_3_unmerged`
- `Papers.arxiv_2601_04258.cycleIndex_S6_3`, `Papers.arxiv_2601_04258.cycleIndex_S7_3`,
  `Papers.arxiv_2601_04258.cycleIndex_S8_3`, `Papers.arxiv_2601_04258.cycleIndex_S9_3`,
  `Papers.arxiv_2601_04258.cycleIndex_S8_4`, `Papers.arxiv_2601_04258.cycleIndex_S9_4`
- `Papers.arxiv_2601_04258.zS8_4_printed`, `Papers.arxiv_2601_04258.zS8_4_printed_def`,
  `Papers.arxiv_2601_04258.cycleIndex_S8_4_ne_printed`,
  `Papers.arxiv_2601_04258.eval_two_zS8_4_printed`,
  `Papers.arxiv_2601_04258.eval_two_zS8_4_printed_ne`
- `Papers.arxiv_2601_04258.cycleIndex_S7_4`, `Papers.arxiv_2601_04258.cycleIndex_S8_5`,
  `Papers.arxiv_2601_04258.cycleIndex_S9_5`, `Papers.arxiv_2601_04258.cycleIndex_S9_6`

## Source correspondence

Source file: `main.tex` (`arXiv:2601.04258v1`), Section 4
(`\label{sec:formulas}`, `main.tex:155–214`):

- `main.tex:157` (completing $Z(S_p^{(r)})$ for $p \le 9$ via Equation (2)): `cycleIndex_S7_4`,
  `cycleIndex_S8_5`, `cycleIndex_S9_5`, `cycleIndex_S9_6`.
- `main.tex:160–163` (unmerged 11-term $Z(S_6^{(3)})$): `palmerTermWeights_S6_3_length`,
  `palmerTermWeights_S6_3_unmerged_perm`, `cycleIndex_S6_3_unmerged`.
- `main.tex:166–169` (merged 9-term $Z(S_6^{(3)})$): `cycleIndex_S6_3`.
- `main.tex:171–175` (merged 14-term $Z(S_7^{(3)})$): `cycleIndex_S7_3`.
- `main.tex:177–183` (merged 22-term $Z(S_8^{(3)})$): `cycleIndex_S8_3`.
- `main.tex:185–194` (merged 28-term $Z(S_9^{(3)})$): `cycleIndex_S9_3`.
- `main.tex:196–201` (merged 18-term $Z(S_8^{(4)})$): `cycleIndex_S8_4` (repaired),
  `zS8_4_printed`, `cycleIndex_S8_4_ne_printed`, `eval_two_zS8_4_printed`,
  `eval_two_zS8_4_printed_ne`.
- `main.tex:203–213` (merged 30-term $Z(S_9^{(4)})$): `cycleIndex_S9_4`.

## Formalization Notes

- In `main.tex:198` (displayed formula for $Z(S_8^{(4)})$ in Section 4),
  the eighth term is printed as $3360\, a_1^2 a_4^2 a_6^2$, omitting the factor $a_{12}^4$ arising
  from the cycle type $(4, 3, 1)$ of $S_8$ (whose induced action on $4$-subsets has weighted degree
  $1 \cdot 2 + 4 \cdot 2 + 6 \cdot 2 + 12 \cdot 4 = 70 = \binom{8}{4}$, whereas the printed
  monomial has weighted degree $22$). `cycleIndex_S8_4` proves the corrected formula with
  $3360\, a_1^2 a_4^2 a_6^2 a_{12}^4$, `cycleIndex_S8_4_ne_printed` disproves the printed formula
  on `symRGroup 8 4`, and `eval_two_zS8_4_printed_ne` confirms that the printed formula evaluates
  at $a_k = 2$ to $29281354514767088 \ne 29281354514767168$ (the true value $s_8^3$ in Table 1).
-/

public section

namespace Papers.arxiv_2601_04258

open MvPolynomial (X)

/-- Local shorthand `a(k)` for the cycle-index indeterminate `(MvPolynomial.X (k : ℕ+) :
MvPolynomial ℕ+ ℚ)`. Expands directly to `MvPolynomial.X` during elaboration. -/
local notation:max "a(" k ")" => (MvPolynomial.X (k : ℕ+) : MvPolynomial ℕ+ ℚ)

/-! ### 1. Computable sparse-polynomial reflection for Palmer cycle indices -/

section SparseReflection

/-- Interpret a single sparse factor `(k, e)` as `X k ^ e` (with `X k` for `e = 1` and `1` if
`k = 0` or `e = 0`). -/
private noncomputable def sparseFactor (k e : ℕ) : MvPolynomial ℕ+ ℚ :=
  if hk : 0 < k then
    if e = 0 then 1
    else if e = 1 then (X (Nat.toPNat k hk) : MvPolynomial ℕ+ ℚ)
    else (X (Nat.toPNat k hk) : MvPolynomial ℕ+ ℚ) ^ e
  else 1

/-- Left-associative accumulator for `sparseMonomial`. -/
private noncomputable def sparseMonomialGo (acc : MvPolynomial ℕ+ ℚ) :
    List (ℕ × ℕ) → MvPolynomial ℕ+ ℚ
  | [] => acc
  | (k, e) :: rest => sparseMonomialGo (acc * sparseFactor k e) rest

/-- Interpret a sparse cycle monomial `[(k₁, e₁), ..., (kₘ, eₘ)]` as the left-associated product
`X k₁ ^ e₁ * ... * X kₘ ^ eₘ` in `MvPolynomial ℕ+ ℚ`. -/
private noncomputable def sparseMonomial : List (ℕ × ℕ) → MvPolynomial ℕ+ ℚ
  | [] => 1
  | (k, e) :: rest => sparseMonomialGo (sparseFactor k e) rest

/-- Interpret a weighted sparse term `(w, m)` as `sparseMonomial m` if `w = 1` and
`w • sparseMonomial m` otherwise. -/
private noncomputable def sparseTerm (w : ℕ) (m : List (ℕ × ℕ)) : MvPolynomial ℕ+ ℚ :=
  if w = 1 then sparseMonomial m else w • sparseMonomial m

/-- Left-associative accumulator for `sparsePoly`. -/
private noncomputable def sparsePolyGo (acc : MvPolynomial ℕ+ ℚ) :
    List (ℕ × List (ℕ × ℕ)) → MvPolynomial ℕ+ ℚ
  | [] => acc
  | (w, m) :: rest => sparsePolyGo (acc + sparseTerm w m) rest

/-- Interpret a list of weighted sparse terms as a left-associated sum in `MvPolynomial ℕ+ ℚ`. -/
private noncomputable def sparsePoly : List (ℕ × List (ℕ × ℕ)) → MvPolynomial ℕ+ ℚ
  | [] => 0
  | (w, m) :: rest => sparsePolyGo (sparseTerm w m) rest

private theorem sparseFactor_eq_pow (k e : ℕ) :
    sparseFactor k e =
      if hk : 0 < k then (X (Nat.toPNat k hk) : MvPolynomial ℕ+ ℚ) ^ e else 1 := by
  unfold sparseFactor
  split_ifs with hk h0 h1
  · subst h0; simp
  · subst h1; simp
  · rfl
  · rfl

private theorem sparseMonomialGo_eq (acc : MvPolynomial ℕ+ ℚ) (ms : List (ℕ × ℕ)) :
    sparseMonomialGo acc ms = acc * (ms.map fun p ↦ sparseFactor p.1 p.2).prod := by
  induction ms generalizing acc with
  | nil => simp [sparseMonomialGo]
  | cons p rest ih =>
    rcases p with ⟨k, e⟩
    simp only [sparseMonomialGo, List.map_cons, List.prod_cons, ih, mul_assoc]

private theorem sparseMonomial_eq_prod (ms : List (ℕ × ℕ)) :
    sparseMonomial ms = (ms.map fun p ↦ sparseFactor p.1 p.2).prod := by
  cases ms with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨k, e⟩
    simp [sparseMonomial, sparseMonomialGo_eq]

private theorem sparseTerm_eq_nsmul (w : ℕ) (m : List (ℕ × ℕ)) :
    sparseTerm w m = w • sparseMonomial m := by
  unfold sparseTerm
  split_ifs with h
  · subst h; simp
  · rfl

private theorem sparsePolyGo_eq (acc : MvPolynomial ℕ+ ℚ) (ts : List (ℕ × List (ℕ × ℕ))) :
    sparsePolyGo acc ts = acc + (ts.map fun t ↦ t.1 • sparseMonomial t.2).sum := by
  induction ts generalizing acc with
  | nil => simp [sparsePolyGo]
  | cons t rest ih =>
    rcases t with ⟨w, m⟩
    simp only [sparsePolyGo, List.map_cons, List.sum_cons, ih, sparseTerm_eq_nsmul, add_assoc]

private theorem sparsePoly_eq_sum (ts : List (ℕ × List (ℕ × ℕ))) :
    sparsePoly ts = (ts.map fun t ↦ t.1 • sparseMonomial t.2).sum := by
  cases ts with
  | nil => rfl
  | cons t rest =>
    rcases t with ⟨w, m⟩
    simp [sparsePoly, sparsePolyGo_eq, sparseTerm_eq_nsmul]

/-- Strip zero exponents from a Palmer cycle-count list `[j₁, ..., j_N]`, returning `[(k, j_k)]`. -/
private def toSparseMonomial (js : List ℕ) : List (ℕ × ℕ) :=
  ((js.zipIdx 1).filter fun p ↦ p.1 != 0).map fun p ↦ (p.2, p.1)

/-- Convert `MulAction.palmerTermWeights p r` into sparse weighted terms. -/
private def palmerSparseTerms (p r : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  (MulAction.palmerTermWeights p r).map fun t ↦ (t.1, toSparseMonomial t.2)

private theorem listCycleMonomial_eq_sparseMonomial (js : List ℕ) :
    MulAction.listCycleMonomial ℚ js = sparseMonomial (toSparseMonomial js) := by
  rw [MulAction.listCycleMonomial_def, sparseMonomial_eq_prod, toSparseMonomial]
  suffices ∀ l : List (ℕ × ℕ),
      (l.map fun p ↦
        if hk : 0 < p.2 then (X (Nat.toPNat p.2 hk) : MvPolynomial ℕ+ ℚ) ^ p.1 else 1).prod =
      (((l.filter fun p ↦ p.1 != 0).map fun p ↦ (p.2, p.1)).map
        fun p ↦ sparseFactor p.1 p.2).prod from this (js.zipIdx 1)
  intro l
  induction l with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨e, k⟩
    by_cases he : e = 0
    · subst he
      simp [ih]
    · have hne : (e != 0) = true := bne_iff_ne.mpr he
      simp only [List.map_cons, List.prod_cons, List.filter_cons, hne, ite_true,
        sparseFactor_eq_pow, ih]

/-- Canonical sorting comparison on monomials (lexicographic on `List (ℕ × ℕ)`). -/
private def monLE : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | (k₁, e₁) :: t₁, (k₂, e₂) :: t₂ =>
    if k₁ < k₂ then true
    else if k₁ > k₂ then false
    else if e₁ < e₂ then true
    else if e₁ > e₂ then false
    else monLE t₁ t₂

/-- Insert a weighted term into a sorted accumulator, merging identical monomials. -/
private def insertSorted (w : ℕ) (m : List (ℕ × ℕ)) :
    List (ℕ × List (ℕ × ℕ)) → List (ℕ × List (ℕ × ℕ))
  | [] => [(w, m)]
  | (w', m') :: rest =>
    if m == m' then (w + w', m') :: rest
    else if monLE m m' then (w, m) :: (w', m') :: rest
    else (w', m') :: insertSorted w m rest

/-- Normalize a weighted sparse polynomial into canonical merged-and-sorted form. -/
private def normSparse : List (ℕ × List (ℕ × ℕ)) → List (ℕ × List (ℕ × ℕ))
  | [] => []
  | (w, m) :: rest => insertSorted w m (normSparse rest)

private theorem sparsePoly_insertSorted (w : ℕ) (m : List (ℕ × ℕ))
    (acc : List (ℕ × List (ℕ × ℕ))) :
    sparsePoly (insertSorted w m acc) = w • sparseMonomial m + sparsePoly acc := by
  rw [sparsePoly_eq_sum, sparsePoly_eq_sum]
  induction acc with
  | nil => simp [insertSorted]
  | cons t rest ih =>
    rcases t with ⟨w', m'⟩
    by_cases hm : m = m'
    · subst hm
      simp only [insertSorted, beq_self_eq_true, ite_true, List.map_cons, List.sum_cons,
        add_nsmul, add_assoc]
    · have hbeq : (m == m') = false := beq_false_of_ne hm
      by_cases hle : monLE m m' = true
      · simp only [insertSorted, hbeq, Bool.false_eq_true, ite_false, hle, ite_true,
          List.map_cons, List.sum_cons]
      · have hle' : monLE m m' = false := Bool.eq_false_iff.mpr hle
        simp only [insertSorted, hbeq, Bool.false_eq_true, ite_false, hle', List.map_cons,
          List.sum_cons, ih]
        rw [add_left_comm]

private theorem sparsePoly_normSparse (ts : List (ℕ × List (ℕ × ℕ))) :
    sparsePoly (normSparse ts) = sparsePoly ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨w, m⟩
    rw [normSparse, sparsePoly_insertSorted, ih, sparsePoly_eq_sum, sparsePoly_eq_sum,
      List.map_cons, List.sum_cons]

/-- Bridge from `MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r)` to any
explicit sparse list `target` whose canonicalized merged form matches `palmerSparseTerms p r` and
whose denominator `d` satisfies `p! = d`. -/
private theorem cycleIndex_symRGroup_eq_sparsePoly (p r d : ℕ) (hd : p.factorial = d)
    (target : List (ℕ × List (ℕ × ℕ)))
    (h : normSparse (palmerSparseTerms p r) = normSparse target) :
    MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r) =
      (1 / (d : ℚ)) • sparsePoly target := by
  rw [cycleIndex_symRGroup_eq,
    MulAction.cycleIndex_perm_powersetCard_eq_palmer (Fin p) (Fintype.card_fin p) r,
    MulAction.palmerCycleIndex_def, hd, one_div]
  congr 1
  have hsum :
      ((MulAction.palmerTermWeights p r).map fun t ↦
          (t.1 : ℚ) • MulAction.listCycleMonomial ℚ t.2).sum =
        sparsePoly (palmerSparseTerms p r) := by
    rw [sparsePoly_eq_sum, palmerSparseTerms, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply, listCycleMonomial_eq_sparseMonomial, Nat.cast_smul_eq_nsmul]
  rw [hsum, ← sparsePoly_normSparse, h, sparsePoly_normSparse]

end SparseReflection

/-! ### 2. Unmerged 11-term cycle index for $S_6^{(3)}$ -/

section Unmerged

/-- The Palmer partition table `MulAction.palmerTermWeights 6 3` has exactly `11` terms, one for
each of the `11` integer partitions of `6`. -/
theorem palmerTermWeights_S6_3_length : (MulAction.palmerTermWeights 6 3).length = 11 := by
  decide

/-- The `11` partition-level weighted monomials produced by `MulAction.palmerTermWeights 6 3`
form an exact permutation of the `11` unmerged summands of $Z(S_6^{(3)})$ (including both
duplicated pairs $40\, a_1^2 a_3^6$ and $90\, a_2^2 a_4^4$). -/
theorem palmerTermWeights_S6_3_unmerged_perm :
    ((MulAction.palmerTermWeights 6 3).map fun t ↦
        (t.1 : ℚ) • MulAction.listCycleMonomial ℚ t.2).Perm
      [a(1) ^ (20 : ℕ), (15 : ℕ) • (a(1) ^ (8 : ℕ) * a(2) ^ (6 : ℕ)),
        (45 : ℕ) • (a(1) ^ (4 : ℕ) * a(2) ^ (8 : ℕ)),
        (40 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (6 : ℕ)),
        (40 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (6 : ℕ)),
        (120 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (2 : ℕ)),
        (15 : ℕ) • a(2) ^ (10 : ℕ), (90 : ℕ) • (a(2) ^ (2 : ℕ) * a(4) ^ (4 : ℕ)),
        (90 : ℕ) • (a(2) ^ (2 : ℕ) * a(4) ^ (4 : ℕ)),
        (120 : ℕ) • (a(2) * a(6) ^ (3 : ℕ)), (144 : ℕ) • a(5) ^ (4 : ℕ)] := by
  have hmap :
      ((MulAction.palmerTermWeights 6 3).map fun t ↦
          (t.1 : ℚ) • MulAction.listCycleMonomial ℚ t.2) =
        (palmerSparseTerms 6 3).map fun t ↦ sparseTerm t.1 t.2 := by
    rw [palmerSparseTerms, List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply, listCycleMonomial_eq_sparseMonomial, sparseTerm_eq_nsmul,
      Nat.cast_smul_eq_nsmul]
  rw [hmap]
  have hperm :
      (palmerSparseTerms 6 3).Perm
        [(1, [(1, 20)]), (15, [(1, 8), (2, 6)]), (45, [(1, 4), (2, 8)]), (40, [(1, 2), (3, 6)]),
          (40, [(1, 2), (3, 6)]), (120, [(1, 2), (3, 2), (6, 2)]), (15, [(2, 10)]),
          (90, [(2, 2), (4, 4)]), (90, [(2, 2), (4, 4)]), (120, [(2, 1), (6, 3)]),
          (144, [(5, 4)])] := by
    decide
  exact hperm.map fun t ↦ sparseTerm t.1 t.2

/-- Unmerged 11-term cycle index $Z(S_6^{(3)})$ showing the two duplicated monomials
$40\, a_1^2 a_3^6$ (each arising twice) and $90\, a_2^2 a_4^4$ (each arising twice) before
collecting like terms. -/
theorem cycleIndex_S6_3_unmerged :
    MulAction.cycleIndex (symRGroup 6 3) (Set.powersetCard (Fin 6) 3) =
      (1 / 720 : ℚ) •
          (a(1) ^ (20 : ℕ) + (15 : ℕ) • (a(1) ^ (8 : ℕ) * a(2) ^ (6 : ℕ)) +
            (45 : ℕ) • (a(1) ^ (4 : ℕ) * a(2) ^ (8 : ℕ)) +
            (40 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (6 : ℕ)) +
            (40 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (6 : ℕ)) +
            (120 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (2 : ℕ)) +
            (15 : ℕ) • a(2) ^ (10 : ℕ) + (90 : ℕ) • (a(2) ^ (2 : ℕ) * a(4) ^ (4 : ℕ)) +
            (90 : ℕ) • (a(2) ^ (2 : ℕ) * a(4) ^ (4 : ℕ)) + (120 : ℕ) • (a(2) * a(6) ^ (3 : ℕ)) +
            (144 : ℕ) • a(5) ^ (4 : ℕ)) := by
  have h := cycleIndex_symRGroup_eq_sparsePoly 6 3 720 rfl
      [(1, [(1, 20)]), (15, [(1, 8), (2, 6)]), (45, [(1, 4), (2, 8)]), (40, [(1, 2), (3, 6)]),
        (40, [(1, 2), (3, 6)]), (120, [(1, 2), (3, 2), (6, 2)]), (15, [(2, 10)]),
        (90, [(2, 2), (4, 4)]), (90, [(2, 2), (4, 4)]), (120, [(2, 1), (6, 3)]), (144, [(5, 4)])]
      (by decide)
  exact h

end Unmerged

/-! ### 3. Explicit merged cycle-index formulas for $S_p^{(r)}$ ($p \le 9$, $r \in \{3, 4\}$) -/

section MergedFormulas

/-- Merged 9-term cycle index $Z(S_6^{(3)})$ on `Set.powersetCard (Fin 6) 3`. -/
theorem cycleIndex_S6_3 :
    MulAction.cycleIndex (symRGroup 6 3) (Set.powersetCard (Fin 6) 3) =
      (1 / 720 : ℚ) •
          (a(1) ^ (20 : ℕ) + (15 : ℕ) • (a(1) ^ (8 : ℕ) * a(2) ^ (6 : ℕ)) +
            (45 : ℕ) • (a(1) ^ (4 : ℕ) * a(2) ^ (8 : ℕ)) +
            (80 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (6 : ℕ)) +
            (120 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (2 : ℕ)) +
            (15 : ℕ) • a(2) ^ (10 : ℕ) + (180 : ℕ) • (a(2) ^ (2 : ℕ) * a(4) ^ (4 : ℕ)) +
            (120 : ℕ) • (a(2) * a(6) ^ (3 : ℕ)) + (144 : ℕ) • a(5) ^ (4 : ℕ)) := by
  have h := cycleIndex_symRGroup_eq_sparsePoly 6 3 720 rfl
      [(1, [(1, 20)]), (15, [(1, 8), (2, 6)]), (45, [(1, 4), (2, 8)]), (80, [(1, 2), (3, 6)]),
        (120, [(1, 2), (3, 2), (6, 2)]), (15, [(2, 10)]), (180, [(2, 2), (4, 4)]),
        (120, [(2, 1), (6, 3)]), (144, [(5, 4)])]
      (by decide)
  exact h

/-- Merged 14-term cycle index $Z(S_7^{(3)})$ on `Set.powersetCard (Fin 7) 3`. -/
theorem cycleIndex_S7_3 :
    MulAction.cycleIndex (symRGroup 7 3) (Set.powersetCard (Fin 7) 3) =
      (1 / 5040 : ℚ) •
          (a(1) ^ (35 : ℕ) + (21 : ℕ) • (a(1) ^ (15 : ℕ) * a(2) ^ (10 : ℕ)) +
            (105 : ℕ) • (a(1) ^ (7 : ℕ) * a(2) ^ (14 : ℕ)) +
            (70 : ℕ) • (a(1) ^ (5 : ℕ) * a(3) ^ (10 : ℕ)) +
            (105 : ℕ) • (a(1) ^ (3 : ℕ) * a(2) ^ (16 : ℕ)) +
            (420 : ℕ) • (a(1) ^ (3 : ℕ) * a(2) * a(3) ^ (4 : ℕ) * a(6) ^ (3 : ℕ)) +
            (280 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (11 : ℕ)) +
            (420 : ℕ) • (a(1) * a(4) * a(6) * a(12) ^ (2 : ℕ)) +
            (840 : ℕ) • (a(1) * a(2) ^ (3 : ℕ) * a(4) ^ (7 : ℕ)) +
            (210 : ℕ) • (a(1) * a(2) ^ (2 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (4 : ℕ)) +
            (504 : ℕ) • (a(5) ^ (3 : ℕ) * a(10) ^ (2 : ℕ)) +
            (840 : ℕ) • (a(2) * a(3) * a(6) ^ (5 : ℕ)) + (504 : ℕ) • a(5) ^ (7 : ℕ) +
            (720 : ℕ) • a(7) ^ (5 : ℕ)) := by
  have h := cycleIndex_symRGroup_eq_sparsePoly 7 3 5040 rfl
      [(1, [(1, 35)]), (21, [(1, 15), (2, 10)]), (105, [(1, 7), (2, 14)]),
        (70, [(1, 5), (3, 10)]), (105, [(1, 3), (2, 16)]),
        (420, [(1, 3), (2, 1), (3, 4), (6, 3)]), (280, [(1, 2), (3, 11)]),
        (420, [(1, 1), (4, 1), (6, 1), (12, 2)]), (840, [(1, 1), (2, 3), (4, 7)]),
        (210, [(1, 1), (2, 2), (3, 2), (6, 4)]), (504, [(5, 3), (10, 2)]),
        (840, [(2, 1), (3, 1), (6, 5)]), (504, [(5, 7)]), (720, [(7, 5)])]
      (by decide)
  exact h

/-- Merged 22-term cycle index $Z(S_8^{(3)})$ on `Set.powersetCard (Fin 8) 3`. -/
theorem cycleIndex_S8_3 :
    MulAction.cycleIndex (symRGroup 8 3) (Set.powersetCard (Fin 8) 3) =
      (1 / 40320 : ℚ) •
          (a(1) ^ (56 : ℕ) + (28 : ℕ) • (a(1) ^ (26 : ℕ) * a(2) ^ (15 : ℕ)) +
            (210 : ℕ) • (a(1) ^ (12 : ℕ) * a(2) ^ (22 : ℕ)) +
            (112 : ℕ) • (a(1) ^ (11 : ℕ) * a(3) ^ (15 : ℕ)) +
            (420 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (25 : ℕ)) +
            (1120 : ℕ) • (a(1) ^ (5 : ℕ) * a(2) ^ (3 : ℕ) * a(3) ^ (7 : ℕ) * a(6) ^ (4 : ℕ)) +
            (420 : ℕ) • (a(1) ^ (4 : ℕ) * a(2) ^ (4 : ℕ) * a(4) ^ (11 : ℕ)) +
            (1680 : ℕ) • (a(1) ^ (3 : ℕ) * a(2) ^ (4 : ℕ) * a(3) ^ (3 : ℕ) * a(6) ^ (6 : ℕ)) +
            (2520 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (5 : ℕ) * a(4) ^ (11 : ℕ)) +
            (1120 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (18 : ℕ)) +
            (1120 : ℕ) • (a(1) ^ (2 : ℕ) * a(3) ^ (8 : ℕ) * a(6) ^ (5 : ℕ)) +
            (4032 : ℕ) • (a(1) * a(5) ^ (5 : ℕ) * a(10) ^ (3 : ℕ)) +
            (3360 : ℕ) • (a(1) * a(2) * a(3) * a(4) ^ (2 : ℕ) * a(6) * a(12) ^ (3 : ℕ)) +
            (2688 : ℕ) • (a(1) * a(5) ^ (2 : ℕ) * a(15) ^ (3 : ℕ)) +
            (1344 : ℕ) • (a(1) * a(5) ^ (11 : ℕ)) + (105 : ℕ) • a(2) ^ (28 : ℕ) +
            (1260 : ℕ) • (a(2) ^ (6 : ℕ) * a(4) ^ (11 : ℕ)) +
            (3360 : ℕ) • (a(2) * a(3) ^ (2 : ℕ) * a(6) ^ (8 : ℕ)) +
            (3360 : ℕ) • (a(2) * a(6) ^ (9 : ℕ)) + (1260 : ℕ) • a(4) ^ (14 : ℕ) +
            (5760 : ℕ) • a(7) ^ (8 : ℕ) + (5040 : ℕ) • a(8) ^ (7 : ℕ)) := by
  have h := cycleIndex_symRGroup_eq_sparsePoly 8 3 40320 rfl
      [(1, [(1, 56)]), (28, [(1, 26), (2, 15)]), (210, [(1, 12), (2, 22)]),
        (112, [(1, 11), (3, 15)]), (420, [(1, 6), (2, 25)]),
        (1120, [(1, 5), (2, 3), (3, 7), (6, 4)]), (420, [(1, 4), (2, 4), (4, 11)]),
        (1680, [(1, 3), (2, 4), (3, 3), (6, 6)]), (2520, [(1, 2), (2, 5), (4, 11)]),
        (1120, [(1, 2), (3, 18)]), (1120, [(1, 2), (3, 8), (6, 5)]),
        (4032, [(1, 1), (5, 5), (10, 3)]),
        (3360, [(1, 1), (2, 1), (3, 1), (4, 2), (6, 1), (12, 3)]),
        (2688, [(1, 1), (5, 2), (15, 3)]), (1344, [(1, 1), (5, 11)]), (105, [(2, 28)]),
        (1260, [(2, 6), (4, 11)]), (3360, [(2, 1), (3, 2), (6, 8)]), (3360, [(2, 1), (6, 9)]),
        (1260, [(4, 14)]), (5760, [(7, 8)]), (5040, [(8, 7)])]
      (by decide)
  exact h

/-- Merged 28-term cycle index $Z(S_9^{(3)})$ on `Set.powersetCard (Fin 9) 3`. -/
theorem cycleIndex_S9_3 :
    MulAction.cycleIndex (symRGroup 9 3) (Set.powersetCard (Fin 9) 3) =
      (1 / 362880 : ℚ) •
          (a(1) ^ (84 : ℕ) + (36 : ℕ) • (a(1) ^ (42 : ℕ) * a(2) ^ (21 : ℕ)) +
            (168 : ℕ) • (a(1) ^ (21 : ℕ) * a(3) ^ (21 : ℕ)) +
            (378 : ℕ) • (a(1) ^ (20 : ℕ) * a(2) ^ (32 : ℕ)) +
            (1260 : ℕ) • (a(1) ^ (10 : ℕ) * a(2) ^ (37 : ℕ)) +
            (756 : ℕ) • (a(1) ^ (10 : ℕ) * a(2) ^ (5 : ℕ) * a(4) ^ (16 : ℕ)) +
            (2520 : ℕ) • (a(1) ^ (9 : ℕ) * a(2) ^ (6 : ℕ) * a(3) ^ (11 : ℕ) * a(6) ^ (5 : ℕ)) +
            (7560 : ℕ) • (a(1) ^ (5 : ℕ) * a(2) ^ (8 : ℕ) * a(3) ^ (5 : ℕ) * a(6) ^ (8 : ℕ)) +
            (945 : ℕ) • (a(1) ^ (4 : ℕ) * a(2) ^ (40 : ℕ)) +
            (7560 : ℕ) • (a(1) ^ (4 : ℕ) * a(2) ^ (8 : ℕ) * a(4) ^ (16 : ℕ)) +
            (3024 : ℕ) • (a(1) ^ (4 : ℕ) * a(5) ^ (16 : ℕ)) +
            (5600 : ℕ) • (a(1) ^ (3 : ℕ) * a(3) ^ (27 : ℕ)) +
            (10080 : ℕ) • (a(1) ^ (3 : ℕ) * a(3) ^ (13 : ℕ) * a(6) ^ (7 : ℕ)) +
            (18144 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) * a(5) ^ (8 : ℕ) * a(10) ^ (4 : ℕ)) +
            (11340 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (9 : ℕ) * a(4) ^ (16 : ℕ)) +
            (15120 : ℕ) • (a(1) * a(2) ^ (2 : ℕ) * a(3) ^ (3 : ℕ) * a(4) ^ (4 : ℕ) * a(6) *
              a(12) ^ (4 : ℕ)) +
            (15120 : ℕ) • (a(1) * a(2) ^ (2 : ℕ) * a(3) * a(4) ^ (4 : ℕ) * a(6) ^ (2 : ℕ) *
              a(12) ^ (4 : ℕ)) + (24192 : ℕ) • (a(1) * a(3) * a(5) ^ (4 : ℕ) * a(15) ^ (4 : ℕ)) +
            (2520 : ℕ) • (a(1) * a(2) ^ (10 : ℕ) * a(3) ^ (3 : ℕ) * a(6) ^ (9 : ℕ)) +
            (30240 : ℕ) • (a(1) * a(2) * a(3) ^ (3 : ℕ) * a(6) ^ (12 : ℕ)) +
            (30240 : ℕ) • (a(1) * a(2) * a(3) * a(6) ^ (13 : ℕ)) +
            (9072 : ℕ) • (a(2) ^ (2 : ℕ) * a(5) ^ (4 : ℕ) * a(10) ^ (6 : ℕ)) +
            (18144 : ℕ) • (a(4) * a(5) ^ (2 : ℕ) * a(10) * a(20) ^ (3 : ℕ)) +
            (25920 : ℕ) • (a(7) ^ (6 : ℕ) * a(14) ^ (3 : ℕ)) +
            (11340 : ℕ) • (a(2) ^ (2 : ℕ) * a(4) ^ (20 : ℕ)) +
            (40320 : ℕ) • (a(3) * a(9) ^ (9 : ℕ)) + (45360 : ℕ) • (a(4) * a(8) ^ (10 : ℕ)) +
            (25920 : ℕ) • a(7) ^ (12 : ℕ)) := by
  have h := cycleIndex_symRGroup_eq_sparsePoly 9 3 362880 rfl
      [(1, [(1, 84)]), (36, [(1, 42), (2, 21)]), (168, [(1, 21), (3, 21)]),
        (378, [(1, 20), (2, 32)]), (1260, [(1, 10), (2, 37)]), (756, [(1, 10), (2, 5), (4, 16)]),
        (2520, [(1, 9), (2, 6), (3, 11), (6, 5)]), (7560, [(1, 5), (2, 8), (3, 5), (6, 8)]),
        (945, [(1, 4), (2, 40)]), (7560, [(1, 4), (2, 8), (4, 16)]), (3024, [(1, 4), (5, 16)]),
        (5600, [(1, 3), (3, 27)]), (10080, [(1, 3), (3, 13), (6, 7)]),
        (18144, [(1, 2), (2, 1), (5, 8), (10, 4)]), (11340, [(1, 2), (2, 9), (4, 16)]),
        (15120, [(1, 1), (2, 2), (3, 3), (4, 4), (6, 1), (12, 4)]),
        (15120, [(1, 1), (2, 2), (3, 1), (4, 4), (6, 2), (12, 4)]),
        (24192, [(1, 1), (3, 1), (5, 4), (15, 4)]), (2520, [(1, 1), (2, 10), (3, 3), (6, 9)]),
        (30240, [(1, 1), (2, 1), (3, 3), (6, 12)]), (30240, [(1, 1), (2, 1), (3, 1), (6, 13)]),
        (9072, [(2, 2), (5, 4), (10, 6)]), (18144, [(4, 1), (5, 2), (10, 1), (20, 3)]),
        (25920, [(7, 6), (14, 3)]), (11340, [(2, 2), (4, 20)]), (40320, [(3, 1), (9, 9)]),
        (45360, [(4, 1), (8, 10)]), (25920, [(7, 12)])]
      (by decide)
  exact h

/-- Merged 18-term cycle index $Z(S_8^{(4)})$ on `Set.powersetCard (Fin 8) 4`, with the repaired
eighth term $3360\, a_1^2 a_4^2 a_6^2 a_{12}^4$ (restoring the $a_{12}^4$ factor omitted in the
printed display). -/
theorem cycleIndex_S8_4 :
    MulAction.cycleIndex (symRGroup 8 4) (Set.powersetCard (Fin 8) 4) =
      (1 / 40320 : ℚ) •
          (a(1) ^ (70 : ℕ) + (28 : ℕ) • (a(1) ^ (30 : ℕ) * a(2) ^ (20 : ℕ)) +
            (210 : ℕ) • (a(1) ^ (14 : ℕ) * a(2) ^ (28 : ℕ)) +
            (112 : ℕ) • (a(1) ^ (10 : ℕ) * a(3) ^ (20 : ℕ)) +
            (525 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (32 : ℕ)) +
            (1120 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (2 : ℕ) * a(3) ^ (8 : ℕ) * a(6) ^ (6 : ℕ)) +
            (1120 : ℕ) • (a(1) ^ (4 : ℕ) * a(3) ^ (22 : ℕ)) +
            (3360 : ℕ) • (a(1) ^ (2 : ℕ) * a(4) ^ (2 : ℕ) * a(6) ^ (2 : ℕ) * a(12) ^ (4 : ℕ)) +
            (4200 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (6 : ℕ) * a(4) ^ (14 : ℕ)) +
            (1680 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (4 : ℕ) * a(3) ^ (4 : ℕ) * a(6) ^ (8 : ℕ)) +
            (1260 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (2 : ℕ) * a(4) ^ (16 : ℕ)) +
            (4032 : ℕ) • (a(5) ^ (6 : ℕ) * a(10) ^ (4 : ℕ)) +
            (2688 : ℕ) • (a(5) ^ (2 : ℕ) * a(15) ^ (4 : ℕ)) +
            (1120 : ℕ) • (a(2) ^ (2 : ℕ) * a(3) ^ (10 : ℕ) * a(6) ^ (6 : ℕ)) +
            (6720 : ℕ) • (a(2) ^ (2 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (10 : ℕ)) +
            (5040 : ℕ) • (a(2) * a(4) * a(8) ^ (8 : ℕ)) + (1344 : ℕ) • a(5) ^ (14 : ℕ) +
            (5760 : ℕ) • a(7) ^ (10 : ℕ)) := by
  have h := cycleIndex_symRGroup_eq_sparsePoly 8 4 40320 rfl
      [(1, [(1, 70)]), (28, [(1, 30), (2, 20)]), (210, [(1, 14), (2, 28)]),
        (112, [(1, 10), (3, 20)]), (525, [(1, 6), (2, 32)]),
        (1120, [(1, 6), (2, 2), (3, 8), (6, 6)]), (1120, [(1, 4), (3, 22)]),
        (3360, [(1, 2), (4, 2), (6, 2), (12, 4)]), (4200, [(1, 2), (2, 6), (4, 14)]),
        (1680, [(1, 2), (2, 4), (3, 4), (6, 8)]), (1260, [(1, 2), (2, 2), (4, 16)]),
        (4032, [(5, 6), (10, 4)]), (2688, [(5, 2), (15, 4)]), (1120, [(2, 2), (3, 10), (6, 6)]),
        (6720, [(2, 2), (3, 2), (6, 10)]), (5040, [(2, 1), (4, 1), (8, 8)]), (1344, [(5, 14)]),
        (5760, [(7, 10)])]
      (by decide)
  exact h

/-- Merged 30-term cycle index $Z(S_9^{(4)})$ on `Set.powersetCard (Fin 9) 4`. -/
theorem cycleIndex_S9_4 :
    MulAction.cycleIndex (symRGroup 9 4) (Set.powersetCard (Fin 9) 4) =
      (1 / 362880 : ℚ) •
          (a(1) ^ (126 : ℕ) + (36 : ℕ) • (a(1) ^ (56 : ℕ) * a(2) ^ (35 : ℕ)) +
            (378 : ℕ) • (a(1) ^ (26 : ℕ) * a(2) ^ (50 : ℕ)) +
            (168 : ℕ) • (a(1) ^ (21 : ℕ) * a(3) ^ (35 : ℕ)) +
            (1260 : ℕ) • (a(1) ^ (12 : ℕ) * a(2) ^ (57 : ℕ)) +
            (2520 : ℕ) • (a(1) ^ (11 : ℕ) * a(2) ^ (5 : ℕ) * a(3) ^ (15 : ℕ) * a(6) ^ (10 : ℕ)) +
            (945 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (60 : ℕ)) +
            (756 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (10 : ℕ) * a(4) ^ (25 : ℕ)) +
            (3360 : ℕ) • (a(1) ^ (6 : ℕ) * a(3) ^ (40 : ℕ)) +
            (7560 : ℕ) • (a(1) ^ (5 : ℕ) * a(2) ^ (8 : ℕ) * a(3) ^ (7 : ℕ) * a(6) ^ (14 : ℕ)) +
            (7560 : ℕ) • (a(1) ^ (4 : ℕ) * a(2) ^ (11 : ℕ) * a(4) ^ (25 : ℕ)) +
            (15120 : ℕ) • (a(1) ^ (3 : ℕ) * a(2) * a(3) * a(4) ^ (4 : ℕ) * a(6) ^ (3 : ℕ) *
              a(12) ^ (7 : ℕ)) +
            (2520 : ℕ) • (a(1) ^ (3 : ℕ) * a(2) ^ (9 : ℕ) * a(3) ^ (3 : ℕ) * a(6) ^ (16 : ℕ)) +
            (11340 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (12 : ℕ) * a(4) ^ (25 : ℕ)) +
            (10080 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (2 : ℕ) * a(3) ^ (18 : ℕ) * a(6) ^ (11 : ℕ)) +
            (11340 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (2 : ℕ) * a(4) ^ (30 : ℕ)) +
            (9072 : ℕ) • (a(1) * a(5) ^ (5 : ℕ) * a(10) ^ (10 : ℕ)) +
            (18144 : ℕ) • (a(1) * a(5) ^ (11 : ℕ) * a(10) ^ (7 : ℕ)) +
            (18144 : ℕ) • (a(1) * a(5) * a(10) ^ (2 : ℕ) * a(20) ^ (5 : ℕ)) +
            (15120 : ℕ) • (a(1) * a(2) ^ (2 : ℕ) * a(3) * a(4) ^ (4 : ℕ) * a(6) ^ (3 : ℕ) *
              a(12) ^ (7 : ℕ)) + (24192 : ℕ) • (a(1) * a(5) ^ (4 : ℕ) * a(15) ^ (7 : ℕ)) +
            (3024 : ℕ) • (a(1) * a(5) ^ (25 : ℕ)) +
            (25920 : ℕ) • (a(7) ^ (8 : ℕ) * a(14) ^ (5 : ℕ)) +
            (10080 : ℕ) • (a(2) ^ (3 : ℕ) * a(3) ^ (4 : ℕ) * a(6) ^ (18 : ℕ)) +
            (30240 : ℕ) • (a(2) ^ (3 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (19 : ℕ)) +
            (45360 : ℕ) • (a(2) * a(4) * a(8) ^ (15 : ℕ)) + (2240 : ℕ) • a(3) ^ (42 : ℕ) +
            (20160 : ℕ) • (a(3) ^ (4 : ℕ) * a(6) ^ (19 : ℕ)) + (25920 : ℕ) • a(7) ^ (18 : ℕ) +
            (40320 : ℕ) • a(9) ^ (14 : ℕ)) := by
  have h := cycleIndex_symRGroup_eq_sparsePoly 9 4 362880 rfl
      [(1, [(1, 126)]), (36, [(1, 56), (2, 35)]), (378, [(1, 26), (2, 50)]),
        (168, [(1, 21), (3, 35)]), (1260, [(1, 12), (2, 57)]),
        (2520, [(1, 11), (2, 5), (3, 15), (6, 10)]), (945, [(1, 6), (2, 60)]),
        (756, [(1, 6), (2, 10), (4, 25)]), (3360, [(1, 6), (3, 40)]),
        (7560, [(1, 5), (2, 8), (3, 7), (6, 14)]), (7560, [(1, 4), (2, 11), (4, 25)]),
        (15120, [(1, 3), (2, 1), (3, 1), (4, 4), (6, 3), (12, 7)]),
        (2520, [(1, 3), (2, 9), (3, 3), (6, 16)]), (11340, [(1, 2), (2, 12), (4, 25)]),
        (10080, [(1, 2), (2, 2), (3, 18), (6, 11)]), (11340, [(1, 2), (2, 2), (4, 30)]),
        (9072, [(1, 1), (5, 5), (10, 10)]), (18144, [(1, 1), (5, 11), (10, 7)]),
        (18144, [(1, 1), (5, 1), (10, 2), (20, 5)]),
        (15120, [(1, 1), (2, 2), (3, 1), (4, 4), (6, 3), (12, 7)]),
        (24192, [(1, 1), (5, 4), (15, 7)]), (3024, [(1, 1), (5, 25)]), (25920, [(7, 8), (14, 5)]),
        (10080, [(2, 3), (3, 4), (6, 18)]), (30240, [(2, 3), (3, 2), (6, 19)]),
        (45360, [(2, 1), (4, 1), (8, 15)]), (2240, [(3, 42)]), (20160, [(3, 4), (6, 19)]),
        (25920, [(7, 18)]), (40320, [(9, 14)])]
      (by decide)
  exact h

end MergedFormulas

/-! ### 4. Source-errata disproof for the printed $Z(S_8^{(4)})$ formula -/

section ErrataWitness

/-- The literal polynomial printed for $Z(S_8^{(4)})$, in which the eighth term is written
$3360\, a_1^2 a_4^2 a_6^2$ without the required factor $a_{12}^4$. -/
noncomputable def zS8_4_printed : MvPolynomial ℕ+ ℚ :=
  (1 / 40320 : ℚ) •
    (a(1) ^ (70 : ℕ) + (28 : ℕ) • (a(1) ^ (30 : ℕ) * a(2) ^ (20 : ℕ)) +
      (210 : ℕ) • (a(1) ^ (14 : ℕ) * a(2) ^ (28 : ℕ)) +
      (112 : ℕ) • (a(1) ^ (10 : ℕ) * a(3) ^ (20 : ℕ)) +
      (525 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (32 : ℕ)) +
      (1120 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (2 : ℕ) * a(3) ^ (8 : ℕ) * a(6) ^ (6 : ℕ)) +
      (1120 : ℕ) • (a(1) ^ (4 : ℕ) * a(3) ^ (22 : ℕ)) +
      (3360 : ℕ) • (a(1) ^ (2 : ℕ) * a(4) ^ (2 : ℕ) * a(6) ^ (2 : ℕ)) +
      (4200 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (6 : ℕ) * a(4) ^ (14 : ℕ)) +
      (1680 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (4 : ℕ) * a(3) ^ (4 : ℕ) * a(6) ^ (8 : ℕ)) +
      (1260 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (2 : ℕ) * a(4) ^ (16 : ℕ)) +
      (4032 : ℕ) • (a(5) ^ (6 : ℕ) * a(10) ^ (4 : ℕ)) +
      (2688 : ℕ) • (a(5) ^ (2 : ℕ) * a(15) ^ (4 : ℕ)) +
      (1120 : ℕ) • (a(2) ^ (2 : ℕ) * a(3) ^ (10 : ℕ) * a(6) ^ (6 : ℕ)) +
      (6720 : ℕ) • (a(2) ^ (2 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (10 : ℕ)) +
      (5040 : ℕ) • (a(2) * a(4) * a(8) ^ (8 : ℕ)) + (1344 : ℕ) • a(5) ^ (14 : ℕ) +
      (5760 : ℕ) • a(7) ^ (10 : ℕ))

/-- Definitional unfolding of `zS8_4_printed`. -/
theorem zS8_4_printed_def :
    zS8_4_printed =
      (1 / 40320 : ℚ) •
          (a(1) ^ (70 : ℕ) + (28 : ℕ) • (a(1) ^ (30 : ℕ) * a(2) ^ (20 : ℕ)) +
            (210 : ℕ) • (a(1) ^ (14 : ℕ) * a(2) ^ (28 : ℕ)) +
            (112 : ℕ) • (a(1) ^ (10 : ℕ) * a(3) ^ (20 : ℕ)) +
            (525 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (32 : ℕ)) +
            (1120 : ℕ) • (a(1) ^ (6 : ℕ) * a(2) ^ (2 : ℕ) * a(3) ^ (8 : ℕ) * a(6) ^ (6 : ℕ)) +
            (1120 : ℕ) • (a(1) ^ (4 : ℕ) * a(3) ^ (22 : ℕ)) +
            (3360 : ℕ) • (a(1) ^ (2 : ℕ) * a(4) ^ (2 : ℕ) * a(6) ^ (2 : ℕ)) +
            (4200 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (6 : ℕ) * a(4) ^ (14 : ℕ)) +
            (1680 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (4 : ℕ) * a(3) ^ (4 : ℕ) * a(6) ^ (8 : ℕ)) +
            (1260 : ℕ) • (a(1) ^ (2 : ℕ) * a(2) ^ (2 : ℕ) * a(4) ^ (16 : ℕ)) +
            (4032 : ℕ) • (a(5) ^ (6 : ℕ) * a(10) ^ (4 : ℕ)) +
            (2688 : ℕ) • (a(5) ^ (2 : ℕ) * a(15) ^ (4 : ℕ)) +
            (1120 : ℕ) • (a(2) ^ (2 : ℕ) * a(3) ^ (10 : ℕ) * a(6) ^ (6 : ℕ)) +
            (6720 : ℕ) • (a(2) ^ (2 : ℕ) * a(3) ^ (2 : ℕ) * a(6) ^ (10 : ℕ)) +
            (5040 : ℕ) • (a(2) * a(4) * a(8) ^ (8 : ℕ)) + (1344 : ℕ) • a(5) ^ (14 : ℕ) +
            (5760 : ℕ) • a(7) ^ (10 : ℕ)) := by rfl

/-- Genuine-carrier disproof of the printed formula for $Z(S_8^{(4)})$: evaluating at
$a_{12} = 0$ and $a_k = 1$ ($k \ne 12$) yields $11/12$ for the true cycle index on
`symRGroup 8 4`, whereas `zS8_4_printed` evaluates to `1`. -/
theorem cycleIndex_S8_4_ne_printed :
    MulAction.cycleIndex (symRGroup 8 4) (Set.powersetCard (Fin 8) 4) ≠ zS8_4_printed := by
  intro heq
  let ev : ℕ+ → ℚ := fun k ↦ if k = 12 then 0 else 1
  have hval := congrArg (MvPolynomial.eval ev) heq
  rw [cycleIndex_S8_4, zS8_4_printed_def] at hval
  simp only [MvPolynomial.smul_eval, map_add, map_mul, map_pow, map_nsmul, MvPolynomial.eval_X,
    ev] at hval
  norm_num at hval

/-- Evaluating the printed polynomial `zS8_4_printed` at $a_k = 2$ yields `29281354514767088`,
falling short of the true $3$-plex count $s_8^3 = 29281354514767168$ by `80`. -/
theorem eval_two_zS8_4_printed :
    MvPolynomial.eval (fun _ ↦ (2 : ℚ)) zS8_4_printed = 29281354514767088 := by
  rw [zS8_4_printed_def]
  simp only [MvPolynomial.smul_eval, map_add, map_mul, map_pow, map_nsmul, MvPolynomial.eval_X]
  norm_num

/-- Evaluating `zS8_4_printed` at $a_k = 2$ disagrees with the true $3$-plex count
$29281354514767168$. -/
theorem eval_two_zS8_4_printed_ne :
    MvPolynomial.eval (fun _ ↦ (2 : ℚ)) zS8_4_printed ≠ 29281354514767168 := by
  rw [eval_two_zS8_4_printed]
  norm_num

end ErrataWitness

/-! ### 5. Complement-symmetry completion for $p \le 9$ -/

section ComplementSymmetry

/-- Complement symmetry $Z(S_7^{(4)}) = Z(S_7^{(3)})$ on `Set.powersetCard (Fin 7)`. -/
theorem cycleIndex_S7_4 :
    MulAction.cycleIndex (symRGroup 7 4) (Set.powersetCard (Fin 7) 4) =
      MulAction.cycleIndex (symRGroup 7 3) (Set.powersetCard (Fin 7) 3) :=
  cycleIndex_symRGroup_compl (p := 7) (r := 4) (by decide)

/-- Complement symmetry $Z(S_8^{(5)}) = Z(S_8^{(3)})$ on `Set.powersetCard (Fin 8)`. -/
theorem cycleIndex_S8_5 :
    MulAction.cycleIndex (symRGroup 8 5) (Set.powersetCard (Fin 8) 5) =
      MulAction.cycleIndex (symRGroup 8 3) (Set.powersetCard (Fin 8) 3) :=
  cycleIndex_symRGroup_compl (p := 8) (r := 5) (by decide)

/-- Complement symmetry $Z(S_9^{(5)}) = Z(S_9^{(4)})$ on `Set.powersetCard (Fin 9)`. -/
theorem cycleIndex_S9_5 :
    MulAction.cycleIndex (symRGroup 9 5) (Set.powersetCard (Fin 9) 5) =
      MulAction.cycleIndex (symRGroup 9 4) (Set.powersetCard (Fin 9) 4) :=
  cycleIndex_symRGroup_compl (p := 9) (r := 5) (by decide)

/-- Complement symmetry $Z(S_9^{(6)}) = Z(S_9^{(3)})$ on `Set.powersetCard (Fin 9)`. -/
theorem cycleIndex_S9_6 :
    MulAction.cycleIndex (symRGroup 9 6) (Set.powersetCard (Fin 9) 6) =
      MulAction.cycleIndex (symRGroup 9 3) (Set.powersetCard (Fin 9) 3) :=
  cycleIndex_symRGroup_compl (p := 9) (r := 6) (by decide)

end ComplementSymmetry

end Papers.arxiv_2601_04258
