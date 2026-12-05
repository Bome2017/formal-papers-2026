module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, "Super-linear Lower Bounds for CSP
   Non-Redundancy via Shrinking Instances", arXiv:2605.19055 (v2),
   https://arxiv.org/abs/2605.19055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19055.Defs
public import Papers.arxiv_2605_19055.LinearExamples
public import Papers.arxiv_2605_19055.Shrinking
public import Papers.arxiv_2605_19055.GirthAndBoxProduct

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
# Non-Redundancy Lower Bounds for Projections of BoolBCK

Formalization of Section 1 and Section 4.2 of Joshua Brakensiek, Venkatesan Guruswami,
Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *"Super-linear Lower Bounds for CSP
Non-Redundancy via Shrinking Instances"* (`arXiv:2605.19055v2`).

## Main declarations

- `permMatrixTuple`, `boolBCKpPred`, `boolBCKPred`, `mem_boolBCKpPred_iff`,
  `mem_boolBCKPred_iff`: $3 \times 3$ permutation matrices in row-major order, the $6$-tuple
  predicate $\mathrm{BoolBCK}^+$, and the $5$-tuple predicate $\mathrm{BoolBCK}$.
- `isBalancedBoolean_boolBCKpPred`, `not_isBalancedBoolean_boolBCKPred`,
  `boolBCKPred_closed_three_alt_sum`, `nrd_boolBCKpPred_le`,
  `nrd_boolBCKPred_le_condNrd_add`, `div_nine_le_condNrd_boolBCK`, `condNrd_boolBCK_le_nrd`,
  `nrd_boolBCKPred_theta`:
  balancedness and linear upper bound $\mathrm{NRD}(\mathrm{BoolBCK}^+, n) \le n$,
  non-balancedness of $\mathrm{BoolBCK}$ via a $5$-term alternating sum together with closure
  under $3$-term alternating sums, and asymptotic equivalence
  $\mathrm{NRD}(\mathrm{BoolBCK}, n) = \Theta(\mathrm{NRD}(\mathrm{BoolBCK} \mid
  \mathrm{BoolBCK}^+, n))$.
- `jSet`, `j1Set`, `j2Set`, `condNrd_projPred_boolBCK_erase`, `condNrd_projPred_boolBCK_sym`:
  coordinate-symmetry reduction of $8$-coordinate projections of
  $\mathrm{BoolBCK} \mid \mathrm{BoolBCK}^+$ to $J_1 = [9] \setminus \{1\}$ and
  $J_2 = [9] \setminus \{2\}$.
- `j1IndexFamily`, `j2IndexFamily`, `isSubstructure_r2_s2_proj_j1`,
  `exists_isSubstructure_r2_s2_proj_j1`, `isSubstructure_r2_s2_proj_j2`,
  `exists_isSubstructure_r2_s2_proj_j2`: $3$-coordinate $\mathcal{I}$-substructure embeddings of
  $R_2 \mid S_2 = (C_6^* \mid C_6) \boxtimes (C_6^* \mid C_6)$ into the $J_1$- and
  $J_2$-projections of $\mathrm{BoolBCK} \mid \mathrm{BoolBCK}^+$.
- `condNrd_lower_bound_of_r2_s2_substructure`, `condNrd_projPred_boolBCK_lower_bound`:
  $\Omega(n^{6/5})$ lower-bound transfer from $R_2 \mid S_2$ substructures via a Bertrand prime
  tower of affine-plane girth-$6$ graphs, establishing $\mathrm{NRD}(\pi_J \mathrm{BoolBCK} \mid
  \pi_J \mathrm{BoolBCK}^+, n) = \Omega(n^{6/5})$ for every nontrivial proper projection $J$.

## Source correspondence

- `\label{def:balance}`, Section 1 (`ipec26-full.tex:441-452`), and Section 4.2
  (`ipec26-full.tex:862-870`): `permMatrixTuple`, `boolBCKpPred`, `boolBCKPred`,
  `isBalancedBoolean_boolBCKpPred`, `not_isBalancedBoolean_boolBCKPred`,
  `boolBCKPred_closed_three_alt_sum` (`ipec26-full.tex:451-452`), `nrd_boolBCKpPred_le`,
  `nrd_boolBCKPred_le_condNrd_add`, `div_nine_le_condNrd_boolBCK`, `condNrd_boolBCK_le_nrd`,
  `nrd_boolBCKPred_theta` (`ipec26-full.tex:869`)
- `\label{lem:J-sym}` (Section 4.2): `jSet`, `j1Set`, `j2Set`,
  `condNrd_projPred_boolBCK_erase`, `condNrd_projPred_boolBCK_sym`
- `\label{lem:J1}` (Section 4.2): `j1IndexFamily`, `isSubstructure_r2_s2_proj_j1`,
  `exists_isSubstructure_r2_s2_proj_j1`
- `\label{lem:J2}` (Section 4.2): `j2IndexFamily`, `isSubstructure_r2_s2_proj_j2`,
  `exists_isSubstructure_r2_s2_proj_j2`
- `\label{thm:BoolBCK-projections}` (Section 4.2) and `\label{thm:boolbck-intro}` (Section 1.1):
  `condNrd_lower_bound_of_r2_s2_substructure`, `condNrd_projPred_boolBCK_lower_bound`

## Formalization notes

1. **Lemma 4.7 (`\label{lem:J-sym}`, `ipec26-full.tex:919-929`, row $\sigma_6$ at line 924,
   `arXiv:2605.19055v2`, Section 4.2)**:
   In the table of coordinate bijections $\sigma_i : J_i \to J_k$, the entry for $\sigma_6(7)$ is
   printed as $8$, colliding with $\sigma_6(4) = 8$ and omitting $7 \in J_2$ (so the tabulated map
   is neither injective nor surjective onto $J_2$, and maps $\pi_{J_2}(t^{(23)})$ to
   $(0, 1, 0, 1, 0, 1, 0, 1) \notin \pi_{J_6}(\mathrm{BoolBCK}^+)$). Replacing $\sigma_6(7) = 8$
   by $\sigma_6(7) = 7$ (`6 ↦ 6` in `0`-indexed coordinates, corresponding to anti-diagonal matrix
   reflection $(r, c) \mapsto (4 - c, 4 - r)$) yields a valid bijection $J_6 \to J_2$ satisfying
   $(\pi_{J_2}\mathrm{BoolBCK})^{\sigma_6} \mid (\pi_{J_2}\mathrm{BoolBCK}^+)^{\sigma_6} =
   \pi_{J_6}\mathrm{BoolBCK} \mid \pi_{J_6}\mathrm{BoolBCK}^+$. (In addition, the illustrative
   equations below the table print $\pi_{J_1}$ instead of $\pi_{J_3}$ on the right-hand side for
   $\sigma_3$, and the prose proofs of Theorem 4.6, Lemma 4.8, and Lemma 4.9 contain minor
   typographical swaps between $\mathrm{BoolBCK}$ and $\mathrm{BoolBCK}^+$.)
-/

public section

namespace Papers.arxiv_2605_19055

/-! ### $3 \times 3$ Permutation Matrices, $\mathrm{BoolBCK}^+$, and $\mathrm{BoolBCK}$ -/

/-- Row-major flattening of the $3 \times 3$ permutation matrix associated with `σ : Perm (Fin 3)`,
having `1` at `(r, σ r)` (index `3 * r + σ r`) and `0` elsewhere. -/
@[expose] def permMatrixTuple (σ : Equiv.Perm (Fin 3)) : Fin 9 → Fin 2 :=
  fun i ↦ if σ ⟨i.val / 3, by omega⟩ = ⟨i.val % 3, by omega⟩ then 1 else 0

/-- Definitional unfolding of `permMatrixTuple`. -/
theorem permMatrixTuple_def (σ : Equiv.Perm (Fin 3)) :
    permMatrixTuple σ =
      fun i : Fin 9 ↦ if σ ⟨i.val / 3, by omega⟩ = ⟨i.val % 3, by omega⟩ then 1 else 0 := rfl

/-- Coordinate evaluation of `permMatrixTuple`. -/
@[simp]
theorem permMatrixTuple_apply (σ : Equiv.Perm (Fin 3)) (i : Fin 9) :
    permMatrixTuple σ i =
      if σ ⟨i.val / 3, by omega⟩ = ⟨i.val % 3, by omega⟩ then 1 else 0 := rfl

/-- The $9$-ary Boolean predicate $\mathrm{BoolBCK}^+ \subseteq \{0, 1\}^9$ consisting of all six
$3 \times 3$ permutation matrices in row-major order. -/
@[expose] def boolBCKpPred : Set (Fin 9 → Fin 2) := Set.range permMatrixTuple

/-- Definitional unfolding of `boolBCKpPred`. -/
theorem boolBCKpPred_def : boolBCKpPred = Set.range permMatrixTuple := rfl

/-- The $9$-ary Boolean predicate $\mathrm{BoolBCK} = \mathrm{BoolBCK}^+ \setminus \{I_3\}$
consisting of the five non-identity $3 \times 3$ permutation matrices in row-major order. -/
@[expose] def boolBCKPred : Set (Fin 9 → Fin 2) := boolBCKpPred \ {permMatrixTuple 1}

/-- Definitional unfolding of `boolBCKPred`. -/
theorem boolBCKPred_def : boolBCKPred = boolBCKpPred \ {permMatrixTuple 1} := rfl

private lemma permMatrixTuple_one_eq :
    permMatrixTuple 1 = ![1, 0, 0, 0, 1, 0, 0, 0, 1] := by
  funext i; fin_cases i <;> rfl

private noncomputable def permOfVec (v : Fin 3 → Fin 3) (hv : Function.Injective v) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, rfl⟩)

/-- Explicit $6$-tuple membership characterization of `boolBCKpPred`. -/
@[simp]
theorem mem_boolBCKpPred_iff {x : Fin 9 → Fin 2} :
    x ∈ boolBCKpPred ↔
      x = ![1, 0, 0, 0, 1, 0, 0, 0, 1] ∨
      x = ![0, 1, 0, 1, 0, 0, 0, 0, 1] ∨
      x = ![0, 0, 1, 0, 1, 0, 1, 0, 0] ∨
      x = ![1, 0, 0, 0, 0, 1, 0, 1, 0] ∨
      x = ![0, 0, 1, 1, 0, 0, 0, 1, 0] ∨
      x = ![0, 1, 0, 0, 0, 1, 1, 0, 0] := by
  rw [boolBCKpPred_def, Set.mem_range]
  constructor
  · rintro ⟨σ, rfl⟩
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 (σ 0) with h0 | h0 | h0 <;>
      rcases hfin3 (σ 1) with h1 | h1 | h1 <;>
      rcases hfin3 (σ 2) with h2 | h2 | h2
    all_goals
      try exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      try exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
      try exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
    · left; funext i; fin_cases i <;> simp [permMatrixTuple, h0, h1, h2]
    · right; right; right; left; funext i; fin_cases i <;> simp [permMatrixTuple, h0, h1, h2]
    · right; left; funext i; fin_cases i <;> simp [permMatrixTuple, h0, h1, h2]
    · right; right; right; right; right
      funext i; fin_cases i <;> simp [permMatrixTuple, h0, h1, h2]
    · right; right; right; right; left
      funext i; fin_cases i <;> simp [permMatrixTuple, h0, h1, h2]
    · right; right; left; funext i; fin_cases i <;> simp [permMatrixTuple, h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, permMatrixTuple_one_eq⟩
    · refine ⟨permOfVec ![1, 0, 2] (by decide), ?_⟩
      funext i; fin_cases i <;> rfl
    · refine ⟨permOfVec ![2, 1, 0] (by decide), ?_⟩
      funext i; fin_cases i <;> rfl
    · refine ⟨permOfVec ![0, 2, 1] (by decide), ?_⟩
      funext i; fin_cases i <;> rfl
    · refine ⟨permOfVec ![2, 0, 1] (by decide), ?_⟩
      funext i; fin_cases i <;> rfl
    · refine ⟨permOfVec ![1, 2, 0] (by decide), ?_⟩
      funext i; fin_cases i <;> rfl

/-- Explicit $5$-tuple membership characterization of `boolBCKPred`. -/
@[simp]
theorem mem_boolBCKPred_iff {x : Fin 9 → Fin 2} :
    x ∈ boolBCKPred ↔
      x = ![0, 1, 0, 1, 0, 0, 0, 0, 1] ∨
      x = ![0, 0, 1, 0, 1, 0, 1, 0, 0] ∨
      x = ![1, 0, 0, 0, 0, 1, 0, 1, 0] ∨
      x = ![0, 0, 1, 1, 0, 0, 0, 1, 0] ∨
      x = ![0, 1, 0, 0, 0, 1, 1, 0, 0] := by
  rw [boolBCKPred_def, Set.mem_sdiff, mem_boolBCKpPred_iff, Set.mem_singleton_iff,
    permMatrixTuple_one_eq]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩

/-- `boolBCKPred` is contained in `boolBCKpPred`. -/
theorem boolBCKPred_subset_boolBCKpPred : boolBCKPred ⊆ boolBCKpPred := Set.sdiff_subset

/-- The identity permutation matrix `permMatrixTuple 1` belongs to `boolBCKpPred`. -/
theorem permMatrixTuple_one_mem_boolBCKpPred : permMatrixTuple 1 ∈ boolBCKpPred := ⟨1, rfl⟩

/-- The identity permutation matrix `permMatrixTuple 1` does not belong to `boolBCKPred`. -/
theorem permMatrixTuple_one_notMem_boolBCKPred : permMatrixTuple 1 ∉ boolBCKPred := fun h ↦ h.2 rfl

/-- `boolBCKPred` is strictly contained in `boolBCKpPred`. -/
theorem boolBCKPred_ssubset_boolBCKpPred : boolBCKPred ⊂ boolBCKpPred :=
  ⟨boolBCKPred_subset_boolBCKpPred, fun h ↦
    permMatrixTuple_one_notMem_boolBCKPred (h permMatrixTuple_one_mem_boolBCKpPred)⟩

/-- `boolBCKPred` is nonempty. -/
theorem boolBCKPred_nonempty : boolBCKPred.Nonempty :=
  ⟨![0, 1, 0, 1, 0, 0, 0, 0, 1], mem_boolBCKPred_iff.mpr (Or.inl rfl)⟩

/-! ### Balancedness and Linear Upper Bound for $\mathrm{BoolBCK}^+$ -/

private def rowColLines : Fin 6 → Fin 3 → Fin 9
  | ⟨0, _⟩ => ![0, 1, 2]
  | ⟨1, _⟩ => ![3, 4, 5]
  | ⟨2, _⟩ => ![6, 7, 8]
  | ⟨3, _⟩ => ![0, 3, 6]
  | ⟨4, _⟩ => ![1, 4, 7]
  | ⟨5, _⟩ => ![2, 5, 8]

private lemma rowColLines_row (r c : Fin 3) :
    rowColLines ⟨r.val, by omega⟩ c = ⟨3 * r.val + c.val, by omega⟩ := by
  fin_cases r <;> fin_cases c <;> rfl

private lemma rowColLines_col (r c : Fin 3) :
    rowColLines ⟨c.val + 3, by omega⟩ r = ⟨3 * r.val + c.val, by omega⟩ := by
  fin_cases r <;> fin_cases c <;> rfl

private lemma line_sum_int_of_mem_boolBCKpPred {x : Fin 9 → Fin 2} (hx : x ∈ boolBCKpPred)
    (l : Fin 6) :
    ((x (rowColLines l 0)).val : ℤ) + ((x (rowColLines l 1)).val : ℤ) +
      ((x (rowColLines l 2)).val : ℤ) = 1 := by
  rcases mem_boolBCKpPred_iff.mp hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals fin_cases l <;> decide

private lemma unique_one_of_three_fin2 {a b c : Fin 2}
    (h : (a.val : ℤ) + (b.val : ℤ) + (c.val : ℤ) = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma row_spec_of_sum_one (s : Fin 9 → Fin 2) (r : Fin 3)
    (h : ((s (rowColLines ⟨r.val, by omega⟩ 0)).val : ℤ) +
         ((s (rowColLines ⟨r.val, by omega⟩ 1)).val : ℤ) +
         ((s (rowColLines ⟨r.val, by omega⟩ 2)).val : ℤ) = 1) :
    ∃ c : Fin 3, ∀ c' : Fin 3,
      s ⟨3 * r.val + c'.val, by omega⟩ = if c = c' then 1 else 0 := by
  rw [rowColLines_row r 0, rowColLines_row r 1, rowColLines_row r 2] at h
  rcases unique_one_of_three_fin2 h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine ⟨0, fun c' ↦ ?_⟩
    fin_cases c'
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · refine ⟨1, fun c' ↦ ?_⟩
    fin_cases c'
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · refine ⟨2, fun c' ↦ ?_⟩
    fin_cases c'
    · simpa using h0
    · simpa using h1
    · simpa using h2

private lemma mem_boolBCKpPred_of_line_sums {s : Fin 9 → Fin 2}
    (hsum : ∀ l : Fin 6,
      ((s (rowColLines l 0)).val : ℤ) + ((s (rowColLines l 1)).val : ℤ) +
        ((s (rowColLines l 2)).val : ℤ) = 1) :
    s ∈ boolBCKpPred := by
  have hrow : ∀ r : Fin 3, ∃ c : Fin 3,
      ∀ c' : Fin 3, s ⟨3 * r.val + c'.val, by omega⟩ = if c = c' then 1 else 0 :=
    fun r ↦ row_spec_of_sum_one s r (hsum ⟨r.val, by omega⟩)
  let f : Fin 3 → Fin 3 := fun r ↦ (hrow r).choose
  have hf_spec : ∀ r c : Fin 3, s ⟨3 * r.val + c.val, by omega⟩ = if f r = c then 1 else 0 :=
    fun r c ↦ (hrow r).choose_spec c
  have hcol : ∀ c : Fin 3,
      ((if f 0 = c then (1 : ℤ) else 0) + (if f 1 = c then 1 else 0) +
        (if f 2 = c then 1 else 0)) = 1 := by
    intro c
    have hc := hsum ⟨c.val + 3, by omega⟩
    have hite : ∀ (p : Prop) [Decidable p],
        ((if p then (1 : Fin 2) else 0).val : ℤ) = if p then 1 else 0 :=
      fun p _ ↦ by split_ifs <;> rfl
    rw [rowColLines_col 0 c, rowColLines_col 1 c, rowColLines_col 2 c,
      hf_spec 0 c, hf_spec 1 c, hf_spec 2 c] at hc
    simpa only [hite] using hc
  have hf_inj : Function.Injective f := by
    intro r₁ r₂
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 r₁ with rfl | rfl | rfl <;> rcases hfin3 r₂ with rfl | rfl | rfl <;> intro heq
    · rfl
    · exfalso; have hc := hcol (f 0); rw [← heq] at hc; split_ifs at hc <;> omega
    · exfalso; have hc := hcol (f 0); rw [← heq] at hc; split_ifs at hc <;> omega
    · exfalso; have hc := hcol (f 1); rw [← heq] at hc; split_ifs at hc <;> omega
    · rfl
    · exfalso; have hc := hcol (f 1); rw [← heq] at hc; split_ifs at hc <;> omega
    · exfalso; have hc := hcol (f 2); rw [← heq] at hc; split_ifs at hc <;> omega
    · exfalso; have hc := hcol (f 2); rw [← heq] at hc; split_ifs at hc <;> omega
    · rfl
  refine ⟨permOfVec f hf_inj, funext fun i ↦ ?_⟩
  have hi : i = ⟨3 * (i.val / 3) + i.val % 3, by omega⟩ := Fin.ext (Nat.div_add_mod i.val 3).symm
  conv_rhs => rw [hi]
  rw [hf_spec ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩]
  rfl

private lemma sum_neg_one_pow_odd_int (k : ℕ) :
    (∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have heven : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, hodd]; norm_num
    linarith

/-- The $6$-tuple permutation-matrix predicate `boolBCKpPred` is balanced. -/
theorem isBalancedBoolean_boolBCKpPred : IsBalancedBoolean boolBCKpPred := by
  rw [isBalancedBoolean_def]
  intro k t ht s hs
  refine mem_boolBCKpPred_of_line_sums fun l ↦ ?_
  have h1 : ∀ i : Fin (2 * k + 1),
      ((t i (rowColLines l 0)).val : ℤ) + ((t i (rowColLines l 1)).val : ℤ) +
        ((t i (rowColLines l 2)).val : ℤ) = 1 :=
    fun i ↦ line_sum_int_of_mem_boolBCKpPred (ht i) l
  calc
    ((s (rowColLines l 0)).val : ℤ) + ((s (rowColLines l 1)).val : ℤ) +
        ((s (rowColLines l 2)).val : ℤ)
        = (∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * ((t i (rowColLines l 0)).val : ℤ)) +
          (∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * ((t i (rowColLines l 1)).val : ℤ)) +
          (∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * ((t i (rowColLines l 2)).val : ℤ)) := by
            rw [hs (rowColLines l 0), hs (rowColLines l 1), hs (rowColLines l 2)]
    _ = ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val *
          (((t i (rowColLines l 0)).val : ℤ) + ((t i (rowColLines l 1)).val : ℤ) +
            ((t i (rowColLines l 2)).val : ℤ)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val :=
          Finset.sum_congr rfl fun i _ ↦ by rw [h1 i, mul_one]
    _ = 1 := sum_neg_one_pow_odd_int k

/-- The $5$-tuple predicate `boolBCKPred` is not balanced, as witnessed by the alternating sum
`010100001 - 001100010 + 001010100 - 010001100 + 100001010 = 100010001`. -/
theorem not_isBalancedBoolean_boolBCKPred : ¬ IsBalancedBoolean boolBCKPred := by
  rw [isBalancedBoolean_def]
  intro hbal
  let t : Fin 5 → Fin 9 → Fin 2 := ![
    ![0, 1, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 1, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 1, 0]
  ]
  let s : Fin 9 → Fin 2 := ![1, 0, 0, 0, 1, 0, 0, 0, 1]
  have ht : ∀ i : Fin 5, t i ∈ boolBCKPred := by
    intro i; fin_cases i <;> rw [mem_boolBCKPred_iff] <;> decide
  have hs : ∀ j : Fin 9,
      ((s j).val : ℤ) = ∑ i : Fin (2 * 2 + 1), (-1 : ℤ) ^ i.val * ((t i j).val : ℤ) := by
    decide
  have hmem : s ∈ boolBCKPred := hbal 2 t ht s hs
  have hs_eq : s = permMatrixTuple 1 := permMatrixTuple_one_eq.symm
  rw [hs_eq] at hmem
  exact permMatrixTuple_one_notMem_boolBCKPred hmem

/-- Every $3$-term alternating sum $t_0 - t_1 + t_2$ of tuples in `boolBCKPred` that lies in
$\{0, 1\}^9$ remains in `boolBCKPred`. -/
theorem boolBCKPred_closed_three_alt_sum (t : Fin 3 → Fin 9 → Fin 2)
    (ht : ∀ i, t i ∈ boolBCKPred) (s : Fin 9 → Fin 2)
    (hs : ∀ j, ((s j).val : ℤ) = ∑ i : Fin 3, (-1 : ℤ) ^ i.val * ((t i j).val : ℤ)) :
    s ∈ boolBCKPred := by
  refine ⟨isBalancedBoolean_boolBCKpPred 1 t
    (fun i ↦ boolBCKPred_subset_boolBCKpPred (ht i)) s hs, ?_⟩
  intro hs_eq
  rw [Set.mem_singleton_iff, permMatrixTuple_one_eq] at hs_eq
  have hdiag_le : ∀ x ∈ boolBCKPred,
      ((x 0).val : ℤ) + ((x 4).val : ℤ) + ((x 8).val : ℤ) ≤ 1 := by
    intro x hx
    rcases mem_boolBCKPred_iff.mp hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hs_diag : ((s 0).val : ℤ) + ((s 4).val : ℤ) + ((s 8).val : ℤ) = 3 := by
    rw [hs_eq]; decide
  have h0 := hs 0
  have h4 := hs 4
  have h8 := hs 8
  rw [Fin.sum_univ_three] at h0 h4 h8
  have hle0 := hdiag_le (t 0) (ht 0)
  have hle2 := hdiag_le (t 2) (ht 2)
  have ht1_nonneg : 0 ≤ ((t 1 0).val : ℤ) + ((t 1 4).val : ℤ) + ((t 1 8).val : ℤ) := by
    positivity
  norm_num at h0 h4 h8
  linarith

private lemma fin2_three_zmod3_eq_one_iff (a b c : Fin 2) :
    ((a.val : ZMod 3) + (b.val : ZMod 3) + (c.val : ZMod 3) = 1) ↔
      ((a.val : ℤ) + (b.val : ℤ) + (c.val : ℤ) = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Embedding `{0, 1}` into `ZMod 3` realizes `boolBCKpPred` inside the $6$-equation mod-$3$
row/column-sum affine subspace, yielding `nrd boolBCKpPred n ≤ n`. -/
theorem nrd_boolBCKpPred_le (n : ℕ) : nrd boolBCKpPred n ≤ n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let A : Matrix (Fin 6) (Fin 9) (ZMod 3) :=
    fun l j ↦ if j = rowColLines l 0 ∨ j = rowColLines l 1 ∨ j = rowColLines l 2 then 1 else 0
  let b : Fin 6 → ZMod 3 := fun _ ↦ 1
  let emb : Fin 2 → ZMod 3 := fun a ↦ (a.val : ZMod 3)
  have hrow_mul : ∀ (x : Fin 9 → Fin 2) (l : Fin 6),
      A.mulVec (emb ∘ x) l =
        ((x (rowColLines l 0)).val : ZMod 3) + ((x (rowColLines l 1)).val : ZMod 3) +
          ((x (rowColLines l 2)).val : ZMod 3) := by
    intro x l
    fin_cases l <;>
      simp [A, emb, rowColLines, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]
  have hemb : ∀ x : Fin 9 → Fin 2, emb ∘ x ∈ affineSubspacePred A b ↔ x ∈ boolBCKpPred := by
    intro x
    rw [mem_affineSubspacePred_iff]
    constructor
    · intro hmul
      refine mem_boolBCKpPred_of_line_sums fun l ↦ ?_
      have hl : A.mulVec (emb ∘ x) l = 1 := congr_fun hmul l
      rw [hrow_mul] at hl
      exact (fin2_three_zmod3_eq_one_iff _ _ _).mp hl
    · intro hx
      funext l
      rw [hrow_mul]
      exact (fin2_three_zmod3_eq_one_iff _ _ _).mpr (line_sum_int_of_mem_boolBCKpPred hx l)
  exact (nrd_le_of_preimage emb hemb n).trans
    (nrd_affineSubspacePred_le_of_arity_pos (by decide : 1 ≤ 9) A b n)

/-- Triangle-inequality upper bound
`nrd boolBCKPred n ≤ condNrd boolBCKPred boolBCKpPred n + n`. -/
theorem nrd_boolBCKPred_le_condNrd_add (n : ℕ) :
    nrd boolBCKPred n ≤ condNrd boolBCKPred boolBCKpPred n + n :=
  (nrd_le_condNrd_add_nrd boolBCKPred_subset_boolBCKpPred n).trans
    (Nat.add_le_add_left (nrd_boolBCKpPred_le n) _)

/-- Baseline linear lower bound `n / 9 ≤ condNrd boolBCKPred boolBCKpPred n`. -/
theorem div_nine_le_condNrd_boolBCK (n : ℕ) :
    n / 9 ≤ condNrd boolBCKPred boolBCKpPred n := by
  simpa using div_card_le_condNrd boolBCKPred_nonempty
    ⟨permMatrixTuple 1, permMatrixTuple_one_mem_boolBCKpPred,
      permMatrixTuple_one_notMem_boolBCKPred⟩ n

/-- Conditional non-redundancy of `boolBCKPred | boolBCKpPred` is at most `nrd boolBCKPred n`. -/
theorem condNrd_boolBCK_le_nrd (n : ℕ) :
    condNrd boolBCKPred boolBCKpPred n ≤ nrd boolBCKPred n :=
  condNrd_le_nrd boolBCKPred boolBCKpPred n

/-- Asymptotic equivalence `nrd boolBCKPred n = Θ(condNrd boolBCKPred boolBCKpPred n)`:
for every `n ≥ 9`, `condNrd boolBCKPred boolBCKpPred n ≤ nrd boolBCKPred n` and
`nrd boolBCKPred n ≤ 19 * condNrd boolBCKPred boolBCKpPred n`. -/
theorem nrd_boolBCKPred_theta :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c₁ * (condNrd boolBCKPred boolBCKpPred n : ℝ) ≤ (nrd boolBCKPred n : ℝ) ∧
        (nrd boolBCKPred n : ℝ) ≤ c₂ * (condNrd boolBCKPred boolBCKpPred n : ℝ) := by
  refine ⟨1, by norm_num, 19, by norm_num, 9, fun n hn ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul]
    exact_mod_cast condNrd_boolBCK_le_nrd n
  · have hdiv_ge : 1 ≤ n / 9 := Nat.div_pos hn (by decide)
    have hdiv_le : n / 9 ≤ condNrd boolBCKPred boolBCKpPred n := div_nine_le_condNrd_boolBCK n
    have hmod : n = 9 * (n / 9) + n % 9 := (Nat.div_add_mod n 9).symm
    have hmod_lt : n % 9 < 9 := Nat.mod_lt n (by decide)
    have hle_nat : nrd boolBCKPred n ≤ 19 * condNrd boolBCKPred boolBCKpPred n :=
      (nrd_boolBCKPred_le_condNrd_add n).trans (by omega)
    exact_mod_cast hle_nat

/-! ### Coordinate Symmetry of $8$-Element Projections -/

/-- The $8$-element coordinate subset `[9] \ {i}` (in `0`-indexed `Fin 9`). -/
@[expose] def jSet (i : Fin 9) : Finset (Fin 9) := Finset.univ.erase i

/-- Definitional unfolding of `jSet`. -/
theorem jSet_def (i : Fin 9) : jSet i = Finset.univ.erase i := rfl

/-- Membership characterization for `jSet`. -/
@[simp]
theorem mem_jSet_iff {i x : Fin 9} : x ∈ jSet i ↔ x ≠ i := by
  simp [jSet_def]

/-- The $8$-element coordinate subset $J_1 = [9] \setminus \{1\}$ (`Finset.univ.erase 0`). -/
@[expose] def j1Set : Finset (Fin 9) := jSet 0

/-- Definitional unfolding of `j1Set`. -/
theorem j1Set_def : j1Set = jSet 0 := rfl

/-- The $8$-element coordinate subset $J_2 = [9] \setminus \{2\}$ (`Finset.univ.erase 1`). -/
@[expose] def j2Set : Finset (Fin 9) := jSet 1

/-- Definitional unfolding of `j2Set`. -/
theorem j2Set_def : j2Set = jSet 1 := rfl

private def perm9OfVec (f g : Fin 9 → Fin 9)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) : Fin 9 ≃ Fin 9 where
  toFun := f
  invFun := g
  left_inv := hgf
  right_inv := hfg

private lemma condNrd_projPred_boolBCK_eq_of_perm (i k : Fin 9) (τ : Fin 9 ≃ Fin 9)
    (hτ_ik : τ i = k)
    (hτ_one : permMatrixTuple 1 ∘ τ = permMatrixTuple 1)
    (hτ_fwd : ∀ t ∈ boolBCKpPred, t ∘ τ ∈ boolBCKpPred)
    (hτ_bwd : ∀ t ∈ boolBCKpPred, t ∘ τ.symm ∈ boolBCKpPred)
    (n : ℕ) :
    condNrd (projPred (jSet i) boolBCKPred) (projPred (jSet i) boolBCKpPred) n =
      condNrd (projPred (jSet k) boolBCKPred) (projPred (jSet k) boolBCKpPred) n := by
  have hτ_one_symm : permMatrixTuple 1 ∘ τ.symm = permMatrixTuple 1 := by
    funext x; conv_lhs => rw [← hτ_one]
    simp
  have hτ_fwd_k : ∀ t ∈ boolBCKPred, t ∘ τ ∈ boolBCKPred := by
    intro t ht
    refine ⟨hτ_fwd t (boolBCKPred_subset_boolBCKpPred ht), fun heq ↦ ?_⟩
    have ht1 : t = permMatrixTuple 1 := by
      funext x
      calc t x = (t ∘ τ) (τ.symm x) := by simp
        _ = permMatrixTuple 1 (τ.symm x) := by rw [heq]
        _ = (permMatrixTuple 1 ∘ τ.symm) x := rfl
        _ = permMatrixTuple 1 x := by rw [hτ_one_symm]
    exact permMatrixTuple_one_notMem_boolBCKPred (ht1 ▸ ht)
  have hτ_bwd_k : ∀ t ∈ boolBCKPred, t ∘ τ.symm ∈ boolBCKPred := by
    intro t ht
    refine ⟨hτ_bwd t (boolBCKPred_subset_boolBCKpPred ht), fun heq ↦ ?_⟩
    have ht1 : t = permMatrixTuple 1 := by
      funext x
      calc t x = (t ∘ τ.symm) (τ x) := by simp
        _ = permMatrixTuple 1 (τ x) := by rw [heq]
        _ = (permMatrixTuple 1 ∘ τ) x := rfl
        _ = permMatrixTuple 1 x := by rw [hτ_one]
    exact permMatrixTuple_one_notMem_boolBCKPred (ht1 ▸ ht)
  let e : ↥(jSet k) ≃ ↥(jSet i) := {
    toFun := fun u ↦ ⟨τ.symm u.1, by
      rw [mem_jSet_iff]
      intro h
      exact (mem_jSet_iff.mp u.2) ((τ.symm_apply_eq.mp h).trans hτ_ik)⟩
    invFun := fun v ↦ ⟨τ v.1, by
      rw [mem_jSet_iff]
      intro h
      exact (mem_jSet_iff.mp v.2) (τ.injective (h.trans hτ_ik.symm))⟩
    left_inv := fun u ↦ Subtype.ext (τ.apply_symm_apply u.1)
    right_inv := fun v ↦ Subtype.ext (τ.symm_apply_apply v.1)
  }
  have hproj_e : ∀ t : Fin 9 → Fin 2, projTuple (jSet i) t ∘ e = projTuple (jSet k) (t ∘ τ.symm) :=
    fun t ↦ funext fun u ↦ rfl
  have hproj_esymm : ∀ t : Fin 9 → Fin 2,
      projTuple (jSet k) t ∘ e.symm = projTuple (jSet i) (t ∘ τ) :=
    fun t ↦ funext fun v ↦ rfl
  have hcongr_set : ∀ (P : Set (Fin 9 → Fin 2)),
      (∀ t ∈ P, t ∘ τ ∈ P) → (∀ t ∈ P, t ∘ τ.symm ∈ P) →
      ∀ y : ↥(jSet i) → Fin 2, y ∘ e ∈ projPred (jSet k) P ↔ y ∈ projPred (jSet i) P := by
    intro P hfwd hbwd y
    constructor
    · rintro ⟨t, htP, hteq⟩
      have hy : y = projTuple (jSet i) (t ∘ τ) := by
        rw [← hproj_esymm t, hteq]
        ext v; simp
      exact hy ▸ projTuple_mem_projPred (hfwd t htP)
    · rintro ⟨t, htP, rfl⟩
      rw [hproj_e t]
      exact projTuple_mem_projPred (hbwd t htP)
  symm
  exact condNrd_congr_arity e (hcongr_set boolBCKPred hτ_fwd_k hτ_bwd_k)
    (hcongr_set boolBCKpPred hτ_fwd hτ_bwd) n

private lemma perm9_check_bckp (τ : Fin 9 ≃ Fin 9)
    (h0 : ![1, 0, 0, 0, 1, 0, 0, 0, 1] ∘ τ ∈ boolBCKpPred ∧
      ![1, 0, 0, 0, 1, 0, 0, 0, 1] ∘ τ.symm ∈ boolBCKpPred)
    (h1 : ![0, 1, 0, 1, 0, 0, 0, 0, 1] ∘ τ ∈ boolBCKpPred ∧
      ![0, 1, 0, 1, 0, 0, 0, 0, 1] ∘ τ.symm ∈ boolBCKpPred)
    (h2 : ![0, 0, 1, 0, 1, 0, 1, 0, 0] ∘ τ ∈ boolBCKpPred ∧
      ![0, 0, 1, 0, 1, 0, 1, 0, 0] ∘ τ.symm ∈ boolBCKpPred)
    (h3 : ![1, 0, 0, 0, 0, 1, 0, 1, 0] ∘ τ ∈ boolBCKpPred ∧
      ![1, 0, 0, 0, 0, 1, 0, 1, 0] ∘ τ.symm ∈ boolBCKpPred)
    (h4 : ![0, 0, 1, 1, 0, 0, 0, 1, 0] ∘ τ ∈ boolBCKpPred ∧
      ![0, 0, 1, 1, 0, 0, 0, 1, 0] ∘ τ.symm ∈ boolBCKpPred)
    (h5 : ![0, 1, 0, 0, 0, 1, 1, 0, 0] ∘ τ ∈ boolBCKpPred ∧
      ![0, 1, 0, 0, 0, 1, 1, 0, 0] ∘ τ.symm ∈ boolBCKpPred) :
    (∀ t ∈ boolBCKpPred, t ∘ τ ∈ boolBCKpPred) ∧
      (∀ t ∈ boolBCKpPred, t ∘ τ.symm ∈ boolBCKpPred) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases mem_boolBCKpPred_iff.mp ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1]
  · rcases mem_boolBCKpPred_iff.mp ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]

private lemma condNrd_projPred_boolBCK_eq_of_vec (i k : Fin 9) (f g : Fin 9 → Fin 9)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hik : f i = k)
    (hone : ∀ x : Fin 9,
      (![1, 0, 0, 0, 1, 0, 0, 0, 1] : Fin 9 → Fin 2) (f x) = ![1, 0, 0, 0, 1, 0, 0, 0, 1] x)
    (h0 : (![1, 0, 0, 0, 1, 0, 0, 0, 1] : Fin 9 → Fin 2) ∘ f ∈ boolBCKpPred ∧
      (![1, 0, 0, 0, 1, 0, 0, 0, 1] : Fin 9 → Fin 2) ∘ g ∈ boolBCKpPred)
    (h1 : (![0, 1, 0, 1, 0, 0, 0, 0, 1] : Fin 9 → Fin 2) ∘ f ∈ boolBCKpPred ∧
      (![0, 1, 0, 1, 0, 0, 0, 0, 1] : Fin 9 → Fin 2) ∘ g ∈ boolBCKpPred)
    (h2 : (![0, 0, 1, 0, 1, 0, 1, 0, 0] : Fin 9 → Fin 2) ∘ f ∈ boolBCKpPred ∧
      (![0, 0, 1, 0, 1, 0, 1, 0, 0] : Fin 9 → Fin 2) ∘ g ∈ boolBCKpPred)
    (h3 : (![1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 9 → Fin 2) ∘ f ∈ boolBCKpPred ∧
      (![1, 0, 0, 0, 0, 1, 0, 1, 0] : Fin 9 → Fin 2) ∘ g ∈ boolBCKpPred)
    (h4 : (![0, 0, 1, 1, 0, 0, 0, 1, 0] : Fin 9 → Fin 2) ∘ f ∈ boolBCKpPred ∧
      (![0, 0, 1, 1, 0, 0, 0, 1, 0] : Fin 9 → Fin 2) ∘ g ∈ boolBCKpPred)
    (h5 : (![0, 1, 0, 0, 0, 1, 1, 0, 0] : Fin 9 → Fin 2) ∘ f ∈ boolBCKpPred ∧
      (![0, 1, 0, 0, 0, 1, 1, 0, 0] : Fin 9 → Fin 2) ∘ g ∈ boolBCKpPred)
    (n : ℕ) :
    condNrd (projPred (jSet i) boolBCKPred) (projPred (jSet i) boolBCKpPred) n =
      condNrd (projPred (jSet k) boolBCKPred) (projPred (jSet k) boolBCKpPred) n := by
  let τ : Fin 9 ≃ Fin 9 := perm9OfVec f g hfg hgf
  have hτ_one : permMatrixTuple 1 ∘ τ = permMatrixTuple 1 := by
    rw [permMatrixTuple_one_eq]; exact funext hone
  obtain ⟨hfwd, hbwd⟩ := perm9_check_bckp τ h0 h1 h2 h3 h4 h5
  exact condNrd_projPred_boolBCK_eq_of_perm i k τ hik hτ_one hfwd hbwd n

/-- Every $8$-coordinate projection `jSet i = Finset.univ.erase i` of
`boolBCKPred | boolBCKpPred` has the same conditional non-redundancy as either `j1Set` or
`j2Set`. -/
theorem condNrd_projPred_boolBCK_erase (i : Fin 9) (n : ℕ) :
    condNrd (projPred (jSet i) boolBCKPred) (projPred (jSet i) boolBCKpPred) n =
      condNrd (projPred j1Set boolBCKPred) (projPred j1Set boolBCKpPred) n ∨
    condNrd (projPred (jSet i) boolBCKPred) (projPred (jSet i) boolBCKpPred) n =
      condNrd (projPred j2Set boolBCKPred) (projPred j2Set boolBCKpPred) n := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · right
    exact condNrd_projPred_boolBCK_eq_of_vec 2 1
      ![0, 2, 1, 6, 8, 7, 3, 5, 4] ![0, 2, 1, 6, 8, 7, 3, 5, 4]
      (by decide) (by decide) rfl (by decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide) n
  · right
    exact condNrd_projPred_boolBCK_eq_of_vec 3 1
      ![0, 3, 6, 1, 4, 7, 2, 5, 8] ![0, 3, 6, 1, 4, 7, 2, 5, 8]
      (by decide) (by decide) rfl (by decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide) n
  · left
    exact condNrd_projPred_boolBCK_eq_of_vec 4 0
      ![4, 1, 7, 3, 0, 6, 5, 2, 8] ![4, 1, 7, 3, 0, 6, 5, 2, 8]
      (by decide) (by decide) rfl (by decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide) n
  · right
    exact condNrd_projPred_boolBCK_eq_of_vec 5 1
      ![8, 5, 2, 7, 4, 1, 6, 3, 0] ![8, 5, 2, 7, 4, 1, 6, 3, 0]
      (by decide) (by decide) rfl (by decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide) n
  · right
    exact condNrd_projPred_boolBCK_eq_of_vec 6 1
      ![0, 6, 3, 2, 8, 5, 1, 7, 4] ![0, 6, 3, 2, 8, 5, 1, 7, 4]
      (by decide) (by decide) rfl (by decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide) n
  · right
    exact condNrd_projPred_boolBCK_eq_of_vec 7 1
      ![8, 2, 5, 6, 0, 3, 7, 1, 4] ![4, 7, 1, 5, 8, 2, 3, 6, 0]
      (by decide) (by decide) rfl (by decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide) n
  · left
    exact condNrd_projPred_boolBCK_eq_of_vec 8 0
      ![4, 5, 3, 7, 8, 6, 1, 2, 0] ![8, 6, 7, 2, 0, 1, 5, 3, 4]
      (by decide) (by decide) rfl (by decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide)
      (by simp only [mem_boolBCKpPred_iff]; decide) n

/-- For every $8$-element subset `J : Finset (Fin 9)`, the conditional non-redundancy of
`projPred J boolBCKPred | projPred J boolBCKpPred` equals that of `j1Set` or `j2Set`. -/
theorem condNrd_projPred_boolBCK_sym (J : Finset (Fin 9)) (hJ : J.card = 8) (n : ℕ) :
    condNrd (projPred J boolBCKPred) (projPred J boolBCKpPred) n =
      condNrd (projPred j1Set boolBCKPred) (projPred j1Set boolBCKpPred) n ∨
    condNrd (projPred J boolBCKPred) (projPred J boolBCKpPred) n =
      condNrd (projPred j2Set boolBCKPred) (projPred j2Set boolBCKpPred) n := by
  have hcomp_card : (Finset.univ \ J).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcomp_card
  have hJ_eq : J = jSet i := by
    ext x
    rw [mem_jSet_iff]
    constructor
    · intro hxJ hxi
      subst hxi
      have hx_mem : x ∈ ({x} : Finset (Fin 9)) := Finset.mem_singleton_self x
      rw [← hi, Finset.mem_sdiff] at hx_mem
      exact hx_mem.2 hxJ
    · intro hne
      by_contra hxJ
      have hx_mem : x ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxJ⟩
      rw [hi, Finset.mem_singleton] at hx_mem
      exact hne hx_mem
  rw [hJ_eq]
  exact condNrd_projPred_boolBCK_erase i n

/-! ### Substructure Embeddings of $R_2 \mid S_2$ on $J_1$ and $J_2$ -/

/-- The $3$-element input-coordinate subset `I j ⊆ Fin 4` for each output coordinate `j ∈ j1Set`,
omitting `(1, 2, 3, 1, 2, 4, 1, 2)` in `1`-indexed notation. -/
@[expose] def j1IndexFamily (j : ↥j1Set) : Finset (Fin 4) :=
  Finset.univ.erase ((![0, 0, 1, 2, 0, 1, 3, 0, 1] : Fin 9 → Fin 4) j.1)

/-- Definitional unfolding of `j1IndexFamily`. -/
theorem j1IndexFamily_def (j : ↥j1Set) :
    j1IndexFamily j = Finset.univ.erase ((![0, 0, 1, 2, 0, 1, 3, 0, 1] : Fin 9 → Fin 4) j.1) :=
  rfl

/-- Evaluation of `j1IndexFamily` at `j : ↥j1Set`. -/
@[simp]
theorem j1IndexFamily_apply (j : ↥j1Set) :
    j1IndexFamily j = Finset.univ.erase ((![0, 0, 1, 2, 0, 1, 3, 0, 1] : Fin 9 → Fin 4) j.1) :=
  rfl

/-- Each subset in `j1IndexFamily` has cardinality `3`. -/
theorem card_j1IndexFamily (j : ↥j1Set) : (j1IndexFamily j).card = 3 := by
  rw [j1IndexFamily_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- The $3$-element input-coordinate subset `I j ⊆ Fin 4` for each output coordinate `j ∈ j2Set`,
omitting `(1, 2, 1, 3, 2, 1, 4, 2)` in `1`-indexed notation. -/
@[expose] def j2IndexFamily (j : ↥j2Set) : Finset (Fin 4) :=
  Finset.univ.erase ((![0, 0, 1, 0, 2, 1, 0, 3, 1] : Fin 9 → Fin 4) j.1)

/-- Definitional unfolding of `j2IndexFamily`. -/
theorem j2IndexFamily_def (j : ↥j2Set) :
    j2IndexFamily j = Finset.univ.erase ((![0, 0, 1, 0, 2, 1, 0, 3, 1] : Fin 9 → Fin 4) j.1) :=
  rfl

/-- Evaluation of `j2IndexFamily` at `j : ↥j2Set`. -/
@[simp]
theorem j2IndexFamily_apply (j : ↥j2Set) :
    j2IndexFamily j = Finset.univ.erase ((![0, 0, 1, 0, 2, 1, 0, 3, 1] : Fin 9 → Fin 4) j.1) :=
  rfl

/-- Each subset in `j2IndexFamily` has cardinality `3`. -/
theorem card_j2IndexFamily (j : ↥j2Set) : (j2IndexFamily j).card = 3 := by
  rw [j2IndexFamily_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

private def bckpTupleOfTag : Fin 6 → Fin 9 → Fin 2
  | ⟨0, _⟩ => ![1, 0, 0, 0, 1, 0, 0, 0, 1]
  | ⟨1, _⟩ => ![0, 1, 0, 1, 0, 0, 0, 0, 1]
  | ⟨2, _⟩ => ![0, 0, 1, 0, 1, 0, 1, 0, 0]
  | ⟨3, _⟩ => ![1, 0, 0, 0, 0, 1, 0, 1, 0]
  | ⟨4, _⟩ => ![0, 0, 1, 1, 0, 0, 0, 1, 0]
  | ⟨5, _⟩ => ![0, 1, 0, 0, 0, 1, 1, 0, 0]

private lemma bckpTupleOfTag_zero : bckpTupleOfTag 0 = permMatrixTuple 1 :=
  permMatrixTuple_one_eq.symm

private lemma bckpTupleOfTag_mem_boolBCKpPred (k : Fin 6) :
    bckpTupleOfTag k ∈ boolBCKpPred := by
  rw [mem_boolBCKpPred_iff]
  fin_cases k <;> simp [bckpTupleOfTag]

private lemma bckpTupleOfTag_mem_boolBCKPred {k : Fin 6} (hk : k ≠ 0) :
    bckpTupleOfTag k ∈ boolBCKPred := by
  rw [mem_boolBCKPred_iff]
  fin_cases k
  · exact absurd rfl hk
  all_goals simp [bckpTupleOfTag]

private def sigmaJ1Tag (x : Fin 4 → Fin 3) : Fin 6 :=
  match (x 0).val, (x 1).val, (x 2).val, (x 3).val with
  | 0, 0, 0, 0 => 0
  | 0, 1, 0, 0 => 1
  | 1, 0, 0, 0 => 2
  | 1, 2, 0, 0 => 4
  | 2, 1, 0, 0 => 5
  | 2, 2, 0, 0 => 3
  | 0, 0, 0, 1 => 1
  | 0, 1, 0, 1 => 1
  | 1, 0, 0, 1 => 5
  | 1, 2, 0, 1 => 3
  | 2, 1, 0, 1 => 5
  | 2, 2, 0, 1 => 3
  | 0, 0, 1, 0 => 2
  | 0, 1, 1, 0 => 4
  | 1, 0, 1, 0 => 2
  | 1, 2, 1, 0 => 4
  | 2, 1, 1, 0 => 3
  | 2, 2, 1, 0 => 3
  | 0, 0, 1, 2 => 5
  | 0, 1, 1, 2 => 3
  | 1, 0, 1, 2 => 5
  | 1, 2, 1, 2 => 3
  | 2, 1, 1, 2 => 4
  | 2, 2, 1, 2 => 4
  | 0, 0, 2, 1 => 4
  | 0, 1, 2, 1 => 4
  | 1, 0, 2, 1 => 3
  | 1, 2, 2, 1 => 3
  | 2, 1, 2, 1 => 3
  | 2, 2, 2, 1 => 3
  | 0, 0, 2, 2 => 3
  | 0, 1, 2, 2 => 3
  | 1, 0, 2, 2 => 3
  | 1, 2, 2, 2 => 3
  | 2, 1, 2, 2 => 4
  | 2, 2, 2, 2 => 4
  | _, _, _, _ => 0

private def sigmaJ2Tag (x : Fin 4 → Fin 3) : Fin 6 :=
  match (x 0).val, (x 1).val, (x 2).val, (x 3).val with
  | 0, 0, 0, 0 => 0
  | 0, 1, 0, 0 => 1
  | 1, 0, 0, 0 => 3
  | 1, 2, 0, 0 => 5
  | 2, 1, 0, 0 => 4
  | 2, 2, 0, 0 => 2
  | 0, 0, 0, 1 => 1
  | 0, 1, 0, 1 => 1
  | 1, 0, 0, 1 => 4
  | 1, 2, 0, 1 => 2
  | 2, 1, 0, 1 => 4
  | 2, 2, 0, 1 => 2
  | 0, 0, 1, 0 => 2
  | 0, 1, 1, 0 => 4
  | 1, 0, 1, 0 => 5
  | 1, 2, 1, 0 => 5
  | 2, 1, 1, 0 => 4
  | 2, 2, 1, 0 => 2
  | 0, 0, 1, 2 => 5
  | 0, 1, 1, 2 => 3
  | 1, 0, 1, 2 => 5
  | 1, 2, 1, 2 => 5
  | 2, 1, 1, 2 => 3
  | 2, 2, 1, 2 => 5
  | 0, 0, 2, 1 => 4
  | 0, 1, 2, 1 => 4
  | 1, 0, 2, 1 => 4
  | 1, 2, 2, 1 => 2
  | 2, 1, 2, 1 => 4
  | 2, 2, 2, 1 => 2
  | 0, 0, 2, 2 => 3
  | 0, 1, 2, 2 => 3
  | 1, 0, 2, 2 => 3
  | 1, 2, 2, 2 => 5
  | 2, 1, 2, 2 => 3
  | 2, 2, 2, 2 => 5
  | _, _, _, _ => 0

private def inC6 (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2)

private instance : DecidableRel inC6 := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def inC6Star (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2)

private instance : DecidableRel inC6Star := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def inS2 (x : Fin 4 → Fin 3) : Prop := inC6 (x 0) (x 1) ∧ inC6 (x 2) (x 3)

private instance : DecidablePred inS2 := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private def inR2 (x : Fin 4 → Fin 3) : Prop :=
  (inC6Star (x 0) (x 1) ∧ inC6 (x 2) (x 3)) ∨ (inC6 (x 0) (x 1) ∧ inC6Star (x 2) (x 3))

private instance : DecidablePred inR2 := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma mem_c6Pred_iff_inC6 (a b : Fin 3) :
    (![a, b] : Fin 2 → Fin 3) ∈ c6Pred ↔ inC6 a b := by
  fin_cases a <;> fin_cases b <;> simp [mem_c6Pred_iff, inC6]

private lemma mem_c6StarPred_iff_inC6Star (a b : Fin 3) :
    (![a, b] : Fin 2 → Fin 3) ∈ c6StarPred ↔ inC6Star a b := by
  fin_cases a <;> fin_cases b <;> simp [mem_c6StarPred_iff, inC6Star]

private lemma mem_s2Pred_iff_inS2 (x : Fin 4 → Fin 3) : x ∈ s2Pred ↔ inS2 x := by
  rw [mem_s2Pred_iff, mem_c6Pred_iff_inC6, mem_c6Pred_iff_inC6]; rfl

private lemma mem_r2Pred_iff_inR2 (x : Fin 4 → Fin 3) : x ∈ r2Pred ↔ inR2 x := by
  rw [mem_r2Pred_iff, mem_c6StarPred_iff_inC6Star, mem_c6Pred_iff_inC6,
    mem_c6Pred_iff_inC6, mem_c6StarPred_iff_inC6Star]; rfl

private lemma projTuple_jSet_one_notMem (i : Fin 9) :
    projTuple (jSet i) (permMatrixTuple 1) ∉ projPred (jSet i) boolBCKPred := by
  rintro ⟨t, ht, hproj⟩
  rw [permMatrixTuple_one_eq] at hproj
  rcases mem_boolBCKPred_iff.mp ht with rfl | rfl | rfl | rfl | rfl
  all_goals
    fin_cases i
    all_goals
      revert hproj
      decide

private lemma isSubstructure_r2_s2_proj_of_tag (J : Finset (Fin 9))
    (I : ↥J → Finset (Fin 4)) (ignore : Fin 9 → Fin 4)
    (hI_eq : ∀ j : ↥J, I j = Finset.univ.erase (ignore j.1))
    (tag : (Fin 4 → Fin 3) → Fin 6)
    (hnot_mem : projTuple J (permMatrixTuple 1) ∉ projPred J boolBCKPred)
    (hnonzero : ∀ x : Fin 4 → Fin 3, inR2 x → tag x ≠ 0)
    (hzero : ∀ x : Fin 4 → Fin 3, inS2 x → ¬ inR2 x → tag x = 0)
    (hfiber : ∀ (j : ↥J) (x : Fin 4 → Fin 3) (c : Fin 3),
      inS2 x → inS2 (Function.update x (ignore j.1) c) →
      bckpTupleOfTag (tag x) j.1 = bckpTupleOfTag (tag (Function.update x (ignore j.1) c)) j.1) :
    IsSubstructure r2Pred s2Pred (projPred J boolBCKPred) (projPred J boolBCKpPred) I := by
  have hRS : projPred J boolBCKPred ⊆ projPred J boolBCKpPred :=
    fun _ ⟨t, ht, h⟩ ↦ ⟨t, boolBCKPred_subset_boolBCKpPred ht, h⟩
  rw [isSubstructure_iff_exists_map r2Pred_subset_s2Pred hRS I]
  refine ⟨fun x ↦ ⟨projTuple J (bckpTupleOfTag (tag x.1)),
      projTuple_mem_projPred (bckpTupleOfTag_mem_boolBCKpPred (tag x.1))⟩,
    fun x hx ↦ projTuple_mem_projPred (bckpTupleOfTag_mem_boolBCKPred
      (hnonzero x.1 ((mem_r2Pred_iff_inR2 x.1).mp hx))),
    fun x hx ↦ ?_,
    fun j x y hproj ↦ ?_⟩
  · have htag0 : tag x.1 = 0 :=
      hzero x.1 ((mem_s2Pred_iff_inS2 x.1).mp x.2) (fun hr ↦ hx ((mem_r2Pred_iff_inR2 x.1).mpr hr))
    change projTuple J (bckpTupleOfTag (tag x.1)) ∉ projPred J boolBCKPred
    rw [htag0, bckpTupleOfTag_zero]
    exact hnot_mem
  · have hy_eq : Function.update x.1 (ignore j.1) (y.1 (ignore j.1)) = y.1 := by
      funext k
      by_cases hk : k = ignore j.1
      · subst hk; simp
      · simp only [Function.update_of_ne hk]
        simpa [projTuple_apply] using
          congr_fun hproj ⟨k, (hI_eq j).symm ▸ Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    have hupd_s2 : inS2 (Function.update x.1 (ignore j.1) (y.1 (ignore j.1))) := by
      rw [hy_eq]; exact (mem_s2Pred_iff_inS2 y.1).mp y.2
    have hstep := hfiber j x.1 (y.1 (ignore j.1)) ((mem_s2Pred_iff_inS2 x.1).mp x.2) hupd_s2
    simpa [hy_eq] using hstep

/-- `(C₆* | C₆) ☒ (C₆* | C₆)` (`r2Pred | s2Pred`) is a `j1IndexFamily`-substructure of
`projPred j1Set boolBCKPred | projPred j1Set boolBCKpPred`. -/
theorem isSubstructure_r2_s2_proj_j1 :
    IsSubstructure r2Pred s2Pred (projPred j1Set boolBCKPred) (projPred j1Set boolBCKpPred)
      j1IndexFamily := by
  refine isSubstructure_r2_s2_proj_of_tag j1Set j1IndexFamily ![0, 0, 1, 2, 0, 1, 3, 0, 1]
    j1IndexFamily_def sigmaJ1Tag (projTuple_jSet_one_notMem 0) (by decide) (by decide) fun j ↦ ?_
  fin_cases j <;> decide

/-- There exists a family `I : ↥j1Set → Finset (Fin 4)` of `3`-element subsets exhibiting
`r2Pred | s2Pred` as an `I`-substructure of
`projPred j1Set boolBCKPred | projPred j1Set boolBCKpPred`. -/
theorem exists_isSubstructure_r2_s2_proj_j1 :
    ∃ I : ↥j1Set → Finset (Fin 4),
      (∀ j, (I j).card = 3) ∧
      IsSubstructure r2Pred s2Pred (projPred j1Set boolBCKPred) (projPred j1Set boolBCKpPred) I :=
  ⟨j1IndexFamily, card_j1IndexFamily, isSubstructure_r2_s2_proj_j1⟩

/-- `(C₆* | C₆) ☒ (C₆* | C₆)` (`r2Pred | s2Pred`) is a `j2IndexFamily`-substructure of
`projPred j2Set boolBCKPred | projPred j2Set boolBCKpPred`. -/
theorem isSubstructure_r2_s2_proj_j2 :
    IsSubstructure r2Pred s2Pred (projPred j2Set boolBCKPred) (projPred j2Set boolBCKpPred)
      j2IndexFamily := by
  refine isSubstructure_r2_s2_proj_of_tag j2Set j2IndexFamily ![0, 0, 1, 0, 2, 1, 0, 3, 1]
    j2IndexFamily_def sigmaJ2Tag (projTuple_jSet_one_notMem 1) (by decide) (by decide) fun j ↦ ?_
  fin_cases j <;> decide

/-- There exists a family `I : ↥j2Set → Finset (Fin 4)` of `3`-element subsets exhibiting
`r2Pred | s2Pred` as an `I`-substructure of
`projPred j2Set boolBCKPred | projPred j2Set boolBCKpPred`. -/
theorem exists_isSubstructure_r2_s2_proj_j2 :
    ∃ I : ↥j2Set → Finset (Fin 4),
      (∀ j, (I j).card = 3) ∧
      IsSubstructure r2Pred s2Pred (projPred j2Set boolBCKPred) (projPred j2Set boolBCKpPred) I :=
  ⟨j2IndexFamily, card_j2IndexFamily, isSubstructure_r2_s2_proj_j2⟩

/-! ### Super-Linear Lower-Bound Transfer and Main Theorem for Projections of $\mathrm{BoolBCK}$ -/

private noncomputable def nextPrime (n : ℕ) : ℕ :=
  if hn : n ≠ 0 then (Nat.exists_prime_lt_and_le_two_mul n hn).choose else 2

private lemma nextPrime_spec (n : ℕ) (hn : n ≠ 0) :
    (nextPrime n).Prime ∧ n < nextPrime n ∧ nextPrime n ≤ 2 * n := by
  unfold nextPrime
  split_ifs
  exact (Nat.exists_prime_lt_and_le_two_mul n hn).choose_spec

private noncomputable def bertrandPrime : ℕ → ℕ
  | 0 => 2
  | i + 1 => nextPrime (bertrandPrime i)

private lemma bertrandPrime_prime : ∀ i : ℕ, (bertrandPrime i).Prime
  | 0 => Nat.prime_two
  | i + 1 => (nextPrime_spec (bertrandPrime i) (bertrandPrime_prime i).ne_zero).1

private lemma bertrandPrime_lt_succ (i : ℕ) : bertrandPrime i < bertrandPrime (i + 1) :=
  (nextPrime_spec (bertrandPrime i) (bertrandPrime_prime i).ne_zero).2.1

private lemma bertrandPrime_le_two_mul (i : ℕ) : bertrandPrime (i + 1) ≤ 2 * bertrandPrime i :=
  (nextPrime_spec (bertrandPrime i) (bertrandPrime_prime i).ne_zero).2.2

private lemma succ_succ_le_bertrandPrime : ∀ i : ℕ, i + 2 ≤ bertrandPrime i
  | 0 => le_rfl
  | i + 1 => by
    have h1 := succ_succ_le_bertrandPrime i
    have h2 := bertrandPrime_lt_succ i
    omega

private lemma not_both_preimage_univ_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {I : Finset (ι₁ ⊕ ι₂)} (hI : I ≠ Finset.univ) :
    I.preimage Sum.inl Sum.inl_injective.injOn ≠ Finset.univ ∨
      I.preimage Sum.inr Sum.inr_injective.injOn ≠ Finset.univ := by
  by_contra hboth; push Not at hboth; apply hI; ext k
  simp only [Finset.mem_univ, iff_true]
  cases k with
  | inl i => exact Finset.mem_preimage.mp (by rw [hboth.1]; exact Finset.mem_univ i)
  | inr j => exact Finset.mem_preimage.mp (by rw [hboth.2]; exact Finset.mem_univ j)

private lemma map_equiv_symm_ne_univ_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) {I : Finset ι₂} (hI : I ≠ Finset.univ) :
    I.map e.symm.toEmbedding ≠ Finset.univ := by
  intro heq; apply hI; ext j
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨j', _, hjj⟩ := Finset.mem_map.mp (by rw [heq]; exact Finset.mem_univ (e.symm j))
  rwa [← e.symm.injective hjj]

/-- Any conditional predicate `R | S` admitting `(C₆* | C₆) ☒ (C₆* | C₆)` (`r2Pred | s2Pred`)
as a proper-subset `I`-substructure (`I j ≠ Finset.univ` for all `j`) satisfies
`condNrd R S n ≥ c * n^(6/5)` for all sufficiently large `n`. -/
theorem condNrd_lower_bound_of_r2_s2_substructure {ι₂ D₂ : Type*} [Finite ι₂]
    {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset (Fin 4)}
    (hI : ∀ j : ι₂, I j ≠ Finset.univ)
    (hsub : IsSubstructure r2Pred s2Pred R S I) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ ((6 : ℝ) / 5) ≤ (condNrd R S n : ℝ) := by
  let e_idx : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
  let V : ℕ → Fin 4 → Type := fun i k ↦
    Sum.elim (Fin.cases (ZMod (bertrandPrime i) × ZMod (bertrandPrime i))
        (fun _ ↦ ZMod (bertrandPrime i) × ZMod (bertrandPrime i)))
      (Fin.cases (ZMod (bertrandPrime i) × ZMod (bertrandPrime i))
        (fun _ ↦ ZMod (bertrandPrime i) × ZMod (bertrandPrime i)))
      (e_idx.symm k)
  let H : ∀ i : ℕ, PartiteHypergraph (Fin 4) (V i) := fun i ↦
    ((bipartiteToPartite (affinePlaneBipartite (bertrandPrime i))
        (affinePlaneBipartite_edgeSet_finite (bertrandPrime i))).boxProd
      (bipartiteToPartite (affinePlaneBipartite (bertrandPrime i))
        (affinePlaneBipartite_edgeSet_finite (bertrandPrime i)))).reindex e_idx
  have hH_card : ∀ i : ℕ, (H i).edges.card = (bertrandPrime i) ^ 6 := by
    intro i
    have : NeZero (bertrandPrime i) := ⟨(bertrandPrime_prime i).ne_zero⟩
    dsimp only [H]
    rw [PartiteHypergraph.card_reindex_edges, PartiteHypergraph.card_boxProd_edges,
      card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]
    ring
  have hH_nr : ∀ i : ℕ, IsCondNonRedundant r2Pred s2Pred (H i).toUniform := by
    intro i
    have : Fact (bertrandPrime i).Prime := ⟨bertrandPrime_prime i⟩
    have h₁ := (six_le_egirth_iff_isCondNonRedundant (affinePlaneBipartite (bertrandPrime i))
      (affinePlaneBipartite_edgeSet_finite (bertrandPrime i))).mp
      (six_le_egirth_affinePlaneBipartite (bertrandPrime i))
    exact (h₁.boxProd c6StarPred_subset_c6Pred h₁).reindex e_idx
  have hcard_pos : ∀ i : ℕ, 1 ≤ (H i).edges.card := by
    intro i
    rw [hH_card i]
    exact Nat.one_le_pow 6 (bertrandPrime i) (bertrandPrime_prime i).pos
  have hshrink : ∀ (i : ℕ) (j : ι₂),
      (((H i).proj (I j)).edges.card : ℝ) ≤ 1 * ((H i).edges.card : ℝ) ^ (1 - (1 : ℝ) / 6) := by
    intro i j
    let p := bertrandPrime i
    have : NeZero p := ⟨(bertrandPrime_prime i).ne_zero⟩
    let G := affinePlaneBipartite p
    let H₁ := bipartiteToPartite G (affinePlaneBipartite_edgeSet_finite p)
    let I' := (I j).map e_idx.symm.toEmbedding
    have hI' : I' ≠ Finset.univ := map_equiv_symm_ne_univ_prod e_idx (hI j)
    have hb : ∀ I₁ ≠ Finset.univ, (H₁.proj I₁).edges.card ≤ p * p := fun I₁ hI₁ ↦ by
      simpa only [Fintype.card_prod, ZMod.card, max_self] using
        card_proj_bipartiteToPartite_le G (affinePlaneBipartite_edgeSet_finite p) hI₁
    have hproj_le : ((H i).proj (I j)).edges.card ≤ p ^ 5 := by
      refine ((H₁.boxProd H₁).card_proj_reindex_edges_le e_idx (I j)).trans ?_
      refine (H₁.card_proj_boxProd_edges_le H₁ I').trans ?_
      rcases not_both_preimage_univ_prod hI' with hL | hR
      · refine (Nat.mul_le_mul (hb _ hL) (H₁.card_proj_edges_le _)).trans ?_
        rw [card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]
        exact le_of_eq (by ring)
      · refine (Nat.mul_le_mul (H₁.card_proj_edges_le _) (hb _ hR)).trans ?_
        rw [card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]
        exact le_of_eq (by ring)
    have hproj_real : (((H i).proj (I j)).edges.card : ℝ) ≤ (p : ℝ) ^ (5 : ℕ) := by
      exact_mod_cast hproj_le
    have hcard_real : ((H i).edges.card : ℝ) = (p : ℝ) ^ (6 : ℕ) := by
      rw [hH_card i]; push_cast; rfl
    have hrpow_eq : ((H i).edges.card : ℝ) ^ (1 - (1 : ℝ) / 6) = (p : ℝ) ^ (5 : ℕ) := by
      rw [hcard_real, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      norm_num
    rw [one_mul, hrpow_eq]
    exact hproj_real
  have hgrowth : ∀ i : ℕ,
      ((H i).edges.card : ℝ) ≤ ((H (i + 1)).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) ≤ 64 * ((H i).edges.card : ℝ) := by
    intro i
    rw [hH_card i, hH_card (i + 1)]
    have hle1 : (bertrandPrime i) ^ 6 ≤ (bertrandPrime (i + 1)) ^ 6 :=
      Nat.pow_le_pow_left (bertrandPrime_lt_succ i).le 6
    have hle2 : (bertrandPrime (i + 1)) ^ 6 ≤ 64 * (bertrandPrime i) ^ 6 := by
      calc (bertrandPrime (i + 1)) ^ 6
          ≤ (2 * bertrandPrime i) ^ 6 := Nat.pow_le_pow_left (bertrandPrime_le_two_mul i) 6
        _ = 64 * (bertrandPrime i) ^ 6 := by ring
    exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
  have htend : Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun i ↦ ?_) Filter.tendsto_id
    rw [hH_card i]
    exact (succ_succ_le_bertrandPrime i).trans' (Nat.le_add_right i 2) |>.trans
      (Nat.le_self_pow (by omega) (bertrandPrime i))
  obtain ⟨c, hc, N₀, hbound⟩ := condNrd_lower_bound_of_shrinking hsub H hH_nr
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (1 : ℝ) / 6 < 1) hcard_pos hshrink hgrowth htend
  have hexp : (1 : ℝ) / (1 - (1 : ℝ) / 6) = (6 : ℝ) / 5 := by norm_num
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  simpa only [hexp] using hbound n hn

/-- Every nontrivial proper projection `J ≠ Finset.univ` with
`projPred J boolBCKpPred ≠ projPred J boolBCKPred` satisfies
`condNrd (projPred J boolBCKPred) (projPred J boolBCKpPred) n ≥ c * n^(6/5)` for all
sufficiently large `n`. -/
theorem condNrd_projPred_boolBCK_lower_bound (J : Finset (Fin 9))
    (hJ : J ≠ Finset.univ)
    (hne : projPred J boolBCKpPred ≠ projPred J boolBCKPred) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ ((6 : ℝ) / 5) ≤
        (condNrd (projPred J boolBCKPred) (projPred J boolBCKpPred) n : ℝ) := by
  have hj1_ne : ∀ j : ↥j1Set, j1IndexFamily j ≠ Finset.univ := by
    intro j h
    have hmem : (![0, 0, 1, 2, 0, 1, 3, 0, 1] : Fin 9 → Fin 4) j.1 ∈ j1IndexFamily j := by
      rw [h]; exact Finset.mem_univ _
    rw [j1IndexFamily_def] at hmem
    exact Finset.notMem_erase _ Finset.univ hmem
  have hj2_ne : ∀ j : ↥j2Set, j2IndexFamily j ≠ Finset.univ := by
    intro j h
    have hmem : (![0, 0, 1, 0, 2, 1, 0, 3, 1] : Fin 9 → Fin 4) j.1 ∈ j2IndexFamily j := by
      rw [h]; exact Finset.mem_univ _
    rw [j2IndexFamily_def] at hmem
    exact Finset.notMem_erase _ Finset.univ hmem
  obtain ⟨c₁, hc₁, N₁, hb₁⟩ :=
    condNrd_lower_bound_of_r2_s2_substructure hj1_ne isSubstructure_r2_s2_proj_j1
  obtain ⟨c₂, hc₂, N₂, hb₂⟩ :=
    condNrd_lower_bound_of_r2_s2_substructure hj2_ne isSubstructure_r2_s2_proj_j2
  have herase_lb : ∀ (i : Fin 9) (n : ℕ), max N₁ N₂ ≤ n →
      min c₁ c₂ * (n : ℝ) ^ ((6 : ℝ) / 5) ≤
        (condNrd (projPred (jSet i) boolBCKPred) (projPred (jSet i) boolBCKpPred) n : ℝ) := by
    intro i n hn
    have hpow_nonneg : 0 ≤ (n : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rcases condNrd_projPred_boolBCK_erase i n with heq | heq <;> rw [heq]
    · exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hpow_nonneg).trans
        (hb₁ n ((le_max_left N₁ N₂).trans hn))
    · exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hpow_nonneg).trans
        (hb₂ n ((le_max_right N₁ N₂).trans hn))
  have hi_exists : ∃ i : Fin 9, i ∉ J := by
    by_contra hall; push Not at hall; exact hJ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi⟩ := hi_exists
  have hJ_sub : J ⊆ jSet i := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxi ↦ hi (hxi ▸ hx), Finset.mem_univ x⟩
  have hsep : ∀ x ∈ boolBCKPred, ∀ y ∈ boolBCKpPred \ boolBCKPred,
      projTuple J x ≠ projTuple J y := by
    intro x hx y hy hproj
    have hy1 : y = permMatrixTuple 1 := by
      have hy_not : ¬ (y ∈ boolBCKpPred ∧ y ≠ permMatrixTuple 1) := by
        simpa [boolBCKPred_def] using hy.2
      by_contra hne1
      exact hy_not ⟨hy.1, hne1⟩
    apply hne
    refine Set.Subset.antisymm ?_ (Set.image_mono boolBCKPred_subset_boolBCKpPred)
    rintro z ⟨w, hw, rfl⟩
    by_cases hw1 : w = permMatrixTuple 1
    · rw [hw1, ← hy1, ← hproj]
      exact projTuple_mem_projPred hx
    · exact projTuple_mem_projPred ⟨hw, hw1⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have hmono : (condNrd (projPred (jSet i) boolBCKPred) (projPred (jSet i) boolBCKpPred) n : ℝ) ≤
      (condNrd (projPred J boolBCKPred) (projPred J boolBCKpPred) n : ℝ) := by
    exact_mod_cast condNrd_projPred_le_of_subset hJ_sub hsep n
  exact (herase_lb i n hn).trans hmono

end Papers.arxiv_2605_19055
