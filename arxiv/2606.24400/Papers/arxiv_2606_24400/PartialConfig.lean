module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Møller Nielsen, "Improved asymptotic
   upper bound on the $n$-queens completion threshold", arXiv:2606.24400 (v1),
   https://arxiv.org/abs/2606.24400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.LineWeighting

/-!
# Centered Partial $n$-Queens Configuration, Antidiagonal Identifiers, and Unattacked Squares

Formalization of the foundational setup in Hugo Møller Nielsen, *Improved asymptotic upper bound
on the $n$-queens completion threshold* (`arXiv:2606.24400v1`, `qc_ub.tex`), under standard Lean
axioms.

## Main declarations

- **Line-weighting criterion**: `proposition_weighting_method`, `weighting_method_threshold_lt`,
  `weighting_method_threshold_lt_of_nonneg`.
- **Centered partial configuration $Q'$**: `nielsenPartialConfig`,
  `nielsenPartialConfig_eq_union`, `isPartialNQueens_nielsenPartialConfig`,
  `ncard_nielsenPartialConfig`.
- **Antidiagonal identifier set $A$**: `nielsenAntidiagSet`, `nielsenAntidiagSet_subset_Icc`,
  `nielsenAntidiagSet_disjoint`, `nielsenAntidiagFinset`, `ncard_nielsenAntidiagSet`,
  `mem_nielsenAntidiagSet_iff_exists_queen`.
- **Unattacked-square characterizations & witness**:
  `mem_unattackedSquares_nielsenPartialConfig_iff`, `diag_ratio_le_half_iff`,
  `mem_unattackedSquares_nielsenPartialConfig_real`, `nielsenPartialConfig_31_7_eq`,
  `isPartialNQueens_nielsenPartialConfig_31_7`, `ncard_nielsenPartialConfig_31_7`.

## Source correspondence

- `\label{prop:weighting_method}`: `proposition_weighting_method`,
  `weighting_method_threshold_lt`.
- `\label{eq:partial_grock}`: `nielsenPartialConfig`, `nielsenPartialConfig_eq_union`,
  `isPartialNQueens_nielsenPartialConfig`, `ncard_nielsenPartialConfig`.
- `\label{eq:anti_diagonal_Q_prime_identifiers}`: `nielsenAntidiagSet`,
  `nielsenAntidiagSet_subset_Icc`, `nielsenAntidiagSet_disjoint`,
  `nielsenAntidiagFinset`, `ncard_nielsenAntidiagSet`,
  `mem_nielsenAntidiagSet_iff_exists_queen`.
- Section 3.2 diagonal/antidiagonal attack characterization:
  `mem_unattackedSquares_nielsenPartialConfig_iff`, `diag_ratio_le_half_iff`,
  `mem_unattackedSquares_nielsenPartialConfig_real`.
- `\label{fig:partial_n31_m7}`: `nielsenPartialConfig_31_7_eq`,
  `isPartialNQueens_nielsenPartialConfig_31_7`, `ncard_nielsenPartialConfig_31_7`.

## Formalization Notes

None for the constructions in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_24400

open Combinatorics.Chessboard

/-! ### 1. Line-Weighting Non-Completability Criterion -/

section WeightingMethod

/-- **Line-weighting non-completability criterion** (Glock–Munhá Correia–Sudakov): if `Q'` is a
partial $n$-queens configuration and a `[0, 1]`-valued line weighting `w : QueenLine n → ℝ`
covers `unattackedSquares n Q'` with `lineWeightSum w < n - Q'.ncard`, then `Q'` cannot be
completed to an $n$-queens configuration. -/
theorem proposition_weighting_method {n : ℕ} {Q' : Set (squareBoard n)} {w : QueenLine n → ℝ}
    (hQ' : IsPartialNQueens n Q') (hw : ∀ L, w L ∈ Set.Icc (0 : ℝ) 1)
    (hcov : CoversSet w (unattackedSquares n Q'))
    (hlt : lineWeightSum w < (n : ℝ) - (Q'.ncard : ℝ)) : ¬ IsCompletableNQueens n Q' :=
  not_isCompletableNQueens_of_lineWeight hQ' hw hcov hlt

/-- For $n \ge 4$, a `[0, 1]`-valued line weighting `w` covering `unattackedSquares n Q'` with
`lineWeightSum w < n - Q'.ncard` certifies `completionThreshold n < Q'.ncard`. -/
theorem weighting_method_threshold_lt {n : ℕ} (hn : 4 ≤ n) {Q' : Set (squareBoard n)}
    {w : QueenLine n → ℝ} (hQ' : IsPartialNQueens n Q') (hw : ∀ L, w L ∈ Set.Icc (0 : ℝ) 1)
    (hcov : CoversSet w (unattackedSquares n Q'))
    (hlt : lineWeightSum w < (n : ℝ) - (Q'.ncard : ℝ)) : completionThreshold n < Q'.ncard :=
  completionThreshold_lt_of_lineWeight hn hQ' hw hcov hlt

/-- Nonnegative variant of `weighting_method_threshold_lt`: for $n \ge 4$, any nonnegative
`w : QueenLine n → ℝ` covering `unattackedSquares n Q'` with `lineWeightSum w < n - Q'.ncard`
certifies `completionThreshold n < Q'.ncard`. -/
theorem weighting_method_threshold_lt_of_nonneg {n : ℕ} (hn : 4 ≤ n) {Q' : Set (squareBoard n)}
    {w : QueenLine n → ℝ} (hQ' : IsPartialNQueens n Q') (hw : ∀ L, 0 ≤ w L)
    (hcov : CoversSet w (unattackedSquares n Q'))
    (hlt : lineWeightSum w < (n : ℝ) - (Q'.ncard : ℝ)) : completionThreshold n < Q'.ncard :=
  completionThreshold_lt_of_nonneg_lineWeight hn hQ' hw hcov hlt

end WeightingMethod

/-! ### 2. Centered Partial $n$-Queens Configuration -/

section PartialConfig

/-- Centered embedding of the modular $m$-queens construction into `squareBoard n`, placing
queens at `(i + (n - m)/2, 2i + (n - m)/2)` for $1 \le i \le \lfloor m/2 \rfloor$ and
`(i + (n - m)/2, 2(i - \lfloor m/2 \rfloor) - 1 + (n - m)/2)` for
$\lfloor m/2 \rfloor + 1 \le i \le m$. -/
def nielsenPartialConfig (n m : ℕ) : Set (squareBoard n) :=
  {v : squareBoard n | ∃ i ∈ Set.Icc (1 : ℤ) m,
    v.1.1 = i + ((n : ℤ) - m) / 2 ∧
      v.1.2 = (if i ≤ (m : ℤ) / 2 then 2 * i else 2 * (i - (m : ℤ) / 2) - 1) +
        ((n : ℤ) - m) / 2}

/-- Definitional unfolding of `nielsenPartialConfig`. -/
lemma nielsenPartialConfig_def (n m : ℕ) :
    nielsenPartialConfig n m =
      {v : squareBoard n | ∃ i ∈ Set.Icc (1 : ℤ) m,
        v.1.1 = i + ((n : ℤ) - m) / 2 ∧
          v.1.2 = (if i ≤ (m : ℤ) / 2 then 2 * i else 2 * (i - (m : ℤ) / 2) - 1) +
            ((n : ℤ) - m) / 2} := (rfl)

/-- Membership characterization of `nielsenPartialConfig`. -/
@[simp, grind =]
lemma mem_nielsenPartialConfig_iff {n m : ℕ} {v : squareBoard n} :
    v ∈ nielsenPartialConfig n m ↔
      ∃ i, 1 ≤ i ∧ i ≤ (m : ℤ) ∧ v.1.1 = i + ((n : ℤ) - m) / 2 ∧
        v.1.2 = (if i ≤ (m : ℤ) / 2 then 2 * i else 2 * (i - (m : ℤ) / 2) - 1) +
          ((n : ℤ) - m) / 2 := by
  simp [nielsenPartialConfig_def, Set.mem_Icc, and_assoc]

/-- Two-piece union decomposition of `nielsenPartialConfig n m` over $1 \le i \le \lfloor m/2
\rfloor$ and $\lfloor m/2 \rfloor + 1 \le i \le m$. -/
theorem nielsenPartialConfig_eq_union (n m : ℕ) :
    nielsenPartialConfig n m =
      {v : squareBoard n | ∃ i ∈ Set.Icc (1 : ℤ) ((m : ℤ) / 2),
        v.1.1 = i + ((n : ℤ) - m) / 2 ∧ v.1.2 = 2 * i + ((n : ℤ) - m) / 2} ∪
      {v : squareBoard n | ∃ i ∈ Set.Icc ((m : ℤ) / 2 + 1) m,
        v.1.1 = i + ((n : ℤ) - m) / 2 ∧
          v.1.2 = 2 * (i - (m : ℤ) / 2) - 1 + ((n : ℤ) - m) / 2} := by
  ext v
  simp only [mem_nielsenPartialConfig_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi1, him, h1, h2⟩
    by_cases hhalf : i ≤ (m : ℤ) / 2
    · left; refine ⟨i, ⟨hi1, hhalf⟩, h1, ?_⟩; simpa [hhalf] using h2
    · right; refine ⟨i, ⟨by omega, him⟩, h1, ?_⟩; simpa [hhalf] using h2
  · rintro (⟨i, ⟨hi1, hhalf⟩, h1, h2⟩ | ⟨i, ⟨hhalf, him⟩, h1, h2⟩)
    · refine ⟨i, hi1, by omega, h1, ?_⟩; simp [hhalf, h2]
    · refine ⟨i, by omega, him, h1, ?_⟩
      have hnot : ¬ i ≤ (m : ℤ) / 2 := by omega
      simp [hnot, h2]

private def nielsenCol (m i : ℤ) : ℤ :=
  if i ≤ m / 2 then 2 * i else 2 * (i - m / 2) - 1

private lemma nielsenCol_mem_Icc {m : ℕ} (hm_mod : m % 6 = 1) {i : ℤ}
    (hi1 : 1 ≤ i) (him : i ≤ m) :
    1 ≤ nielsenCol m i ∧ nielsenCol m i ≤ m := by
  dsimp [nielsenCol]
  split_ifs <;> omega

private lemma nielsenCol_nonattack {m : ℕ} (hm_mod : m % 6 = 1) {i₁ i₂ : ℤ}
    (hi₁1 : 1 ≤ i₁) (hi₁m : i₁ ≤ m) (hi₂1 : 1 ≤ i₂) (hi₂m : i₂ ≤ m) (hne : i₁ ≠ i₂) :
    nielsenCol m i₁ ≠ nielsenCol m i₂ ∧
      i₁ - nielsenCol m i₁ ≠ i₂ - nielsenCol m i₂ ∧
      i₁ + nielsenCol m i₁ ≠ i₂ + nielsenCol m i₂ := by
  have hm3 : (m : ℤ) / 2 % 3 = 0 := by omega
  dsimp [nielsenCol]
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

/-- For odd $n$, $m \le n$, and $m \equiv 1 \pmod 6$, `nielsenPartialConfig n m` is a partial
$n$-queens configuration on `squareBoard n`. -/
theorem isPartialNQueens_nielsenPartialConfig {n m : ℕ} (hn_odd : n % 2 = 1) (hm_le : m ≤ n)
    (hm_mod : m % 6 = 1) : IsPartialNQueens n (nielsenPartialConfig n m) := by
  have _ : 0 ≤ ((n : ℤ) - m) / 2 ∧ 2 * (((n : ℤ) - m) / 2) = (n : ℤ) - m := by omega
  rw [isPartialNQueens_iff]
  rintro q₁ hq₁ q₂ hq₂ hne
  obtain ⟨i₁, hi₁1, hi₁m, h11, h12⟩ := mem_nielsenPartialConfig_iff.mp hq₁
  obtain ⟨i₂, hi₂1, hi₂m, h21, h22⟩ := mem_nielsenPartialConfig_iff.mp hq₂
  have hi_ne : i₁ ≠ i₂ := by
    intro heq
    apply hne
    exact Subtype.ext (Prod.ext (by rw [h11, h21, heq]) (by rw [h12, h22, heq]))
  have hcol := nielsenCol_nonattack hm_mod hi₁1 hi₁m hi₂1 hi₂m hi_ne
  change q₁.1.2 = nielsenCol m i₁ + ((n : ℤ) - m) / 2 at h12
  change q₂.1.2 = nielsenCol m i₂ + ((n : ℤ) - m) / 2 at h22
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- For odd $n$, $m \le n$, and $m \equiv 1 \pmod 6$, `nielsenPartialConfig n m` has cardinality
`m`. -/
theorem ncard_nielsenPartialConfig {n m : ℕ} (hn_odd : n % 2 = 1) (hm_le : m ≤ n)
    (hm_mod : m % 6 = 1) : (nielsenPartialConfig n m).ncard = m := by
  let s : ℤ := ((n : ℤ) - m) / 2
  have hs2 : 2 * s = (n : ℤ) - m := by dsimp [s]; omega
  let g : Set.Icc (1 : ℤ) m → squareBoard n := fun i ↦
    ⟨(i.1 + s, nielsenCol m i.1 + s), by
      have hi := Set.mem_Icc.mp i.2
      have hcol := nielsenCol_mem_Icc hm_mod hi.1 hi.2
      rw [mem_squareBoard_iff]
      exact ⟨by omega, by omega, by omega, by omega⟩⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ by
    have hfst := congrArg (fun v : squareBoard n ↦ v.1.1) heq
    dsimp [g] at hfst
    exact Subtype.ext (by omega)
  have hg_range : Set.range g = nielsenPartialConfig n m := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      have hi := Set.mem_Icc.mp i.2
      exact mem_nielsenPartialConfig_iff.mpr ⟨i.1, hi.1, hi.2, rfl, rfl⟩
    · intro hv
      obtain ⟨i, hi1, him, hv1, hv2⟩ := mem_nielsenPartialConfig_iff.mp hv
      refine ⟨⟨i, hi1, him⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact hv1.symm
      · exact hv2.symm
  have hIcc : (Set.Icc (1 : ℤ) m).ncard = m := by
    have hfin : (Set.Icc (1 : ℤ) m).Finite := Set.finite_Icc (1 : ℤ) m
    rw [Set.ncard_eq_toFinset_card _ hfin,
      show hfin.toFinset = Finset.Icc (1 : ℤ) m by ext; simp, Int.card_Icc]
    omega
  rw [← hg_range, Set.ncard_range_of_injective hg_inj, Nat.card_coe_set_eq, hIcc]

end PartialConfig

/-! ### 3. Antidiagonal Identifier Set $A$ -/

section AntidiagSet

/-- The set $A$ of antidiagonal indices $k = i + j - 1$ attacked by `nielsenPartialConfig n m`. -/
def nielsenAntidiagSet (n m : ℕ) : Set ℤ :=
  {k : ℤ |
    (∃ l ∈ Set.Icc (1 : ℤ) ((m : ℤ) / 2), k = 3 * l + (n : ℤ) - m - 1) ∨
    (∃ l ∈ Set.Icc ((m : ℤ) / 2 + 1) m, k = 3 * l + (n : ℤ) - 2 * m - 1)}

/-- Definitional unfolding of `nielsenAntidiagSet`. -/
lemma nielsenAntidiagSet_def (n m : ℕ) :
    nielsenAntidiagSet n m =
      {k : ℤ |
        (∃ l ∈ Set.Icc (1 : ℤ) ((m : ℤ) / 2), k = 3 * l + (n : ℤ) - m - 1) ∨
        (∃ l ∈ Set.Icc ((m : ℤ) / 2 + 1) m, k = 3 * l + (n : ℤ) - 2 * m - 1)} := (rfl)

/-- Membership characterization of `nielsenAntidiagSet`. -/
@[simp, grind =]
lemma mem_nielsenAntidiagSet_iff {n m : ℕ} {k : ℤ} :
    k ∈ nielsenAntidiagSet n m ↔
      (∃ l, 1 ≤ l ∧ l ≤ (m : ℤ) / 2 ∧ k = 3 * l + (n : ℤ) - m - 1) ∨
      (∃ l, (m : ℤ) / 2 + 1 ≤ l ∧ l ≤ m ∧ k = 3 * l + (n : ℤ) - 2 * m - 1) := by
  simp [nielsenAntidiagSet_def, Set.mem_Icc, and_assoc]

/-- For $1 \le m \le n$, every index in `nielsenAntidiagSet n m` lies in `[1, 2n - 1]`. -/
theorem nielsenAntidiagSet_subset_Icc {n m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ n) :
    nielsenAntidiagSet n m ⊆ Set.Icc 1 (2 * (n : ℤ) - 1) := by
  intro k hk
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm_pos
  rcases mem_nielsenAntidiagSet_iff.mp hk with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩ <;>
    exact ⟨by omega, by omega⟩

/-- Under $m \equiv 1 \pmod 6$, the two arithmetic-progression branches defining
`nielsenAntidiagSet n m` are disjoint (since they lie in distinct residue classes modulo $3$). -/
theorem nielsenAntidiagSet_disjoint {n m : ℕ} (hm_mod : m % 6 = 1) :
    Disjoint
      {k : ℤ | ∃ l ∈ Set.Icc (1 : ℤ) ((m : ℤ) / 2), k = 3 * l + (n : ℤ) - m - 1}
      {k : ℤ | ∃ l ∈ Set.Icc ((m : ℤ) / 2 + 1) m, k = 3 * l + (n : ℤ) - 2 * m - 1} := by
  rw [Set.disjoint_left]
  rintro k ⟨l₁, _, rfl⟩ ⟨l₂, _, h2⟩
  omega

/-- Explicit `Finset ℤ` realizing `nielsenAntidiagSet n m`. -/
def nielsenAntidiagFinset (n m : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) ((m : ℤ) / 2)).image (fun l ↦ 3 * l + (n : ℤ) - m - 1) ∪
    (Finset.Icc ((m : ℤ) / 2 + 1) m).image (fun l ↦ 3 * l + (n : ℤ) - 2 * m - 1)

/-- Definitional unfolding of `nielsenAntidiagFinset`. -/
lemma nielsenAntidiagFinset_def (n m : ℕ) :
    nielsenAntidiagFinset n m =
      (Finset.Icc (1 : ℤ) ((m : ℤ) / 2)).image (fun l ↦ 3 * l + (n : ℤ) - m - 1) ∪
        (Finset.Icc ((m : ℤ) / 2 + 1) m).image (fun l ↦ 3 * l + (n : ℤ) - 2 * m - 1) := (rfl)

/-- Membership in `nielsenAntidiagFinset` coincides with membership in `nielsenAntidiagSet`. -/
@[simp, grind =]
lemma mem_nielsenAntidiagFinset_iff {n m : ℕ} {k : ℤ} :
    k ∈ nielsenAntidiagFinset n m ↔ k ∈ nielsenAntidiagSet n m := by
  simp only [nielsenAntidiagFinset_def, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    mem_nielsenAntidiagSet_iff]
  constructor
  · rintro (⟨l, ⟨hl1, hl2⟩, rfl⟩ | ⟨l, ⟨hl1, hl2⟩, rfl⟩)
    · exact Or.inl ⟨l, hl1, hl2, rfl⟩
    · exact Or.inr ⟨l, hl1, hl2, rfl⟩
  · rintro (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩)
    · exact Or.inl ⟨l, ⟨hl1, hl2⟩, rfl⟩
    · exact Or.inr ⟨l, ⟨hl1, hl2⟩, rfl⟩

/-- Coercion of `nielsenAntidiagFinset n m` to `Set ℤ` equals `nielsenAntidiagSet n m`. -/
theorem finset_nielsenAntidiagSet (n m : ℕ) :
    (nielsenAntidiagFinset n m : Set ℤ) = nielsenAntidiagSet n m := by
  ext k
  exact mem_nielsenAntidiagFinset_iff

/-- Finiteness of `nielsenAntidiagSet n m`. -/
theorem finite_nielsenAntidiagSet (n m : ℕ) : (nielsenAntidiagSet n m).Finite := by
  rw [← finset_nielsenAntidiagSet]
  exact Finset.finite_toSet _

/-- Under $m \equiv 1 \pmod 6$, the two `Finset` branches of `nielsenAntidiagFinset n m` are
disjoint. -/
theorem disjoint_nielsenAntidiagFinset_branches {n m : ℕ} (hm_mod : m % 6 = 1) :
    Disjoint
      ((Finset.Icc (1 : ℤ) ((m : ℤ) / 2)).image (fun l ↦ 3 * l + (n : ℤ) - m - 1))
      ((Finset.Icc ((m : ℤ) / 2 + 1) m).image (fun l ↦ 3 * l + (n : ℤ) - 2 * m - 1)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rw [Finset.mem_image] at hk1 hk2
  rcases hk1 with ⟨l₁, _, rfl⟩
  rcases hk2 with ⟨l₂, _, h2⟩
  omega

/-- Summation formula over `nielsenAntidiagFinset n m` for $m \equiv 1 \pmod 6$. -/
theorem sum_nielsenAntidiagFinset {α : Type*} [AddCommMonoid α] {n m : ℕ} (hm_mod : m % 6 = 1)
    (f : ℤ → α) :
    ∑ k ∈ nielsenAntidiagFinset n m, f k =
      (∑ l ∈ Finset.Icc (1 : ℤ) ((m : ℤ) / 2), f (3 * l + (n : ℤ) - m - 1)) +
        ∑ l ∈ Finset.Icc ((m : ℤ) / 2 + 1) m, f (3 * l + (n : ℤ) - 2 * m - 1) := by
  rw [nielsenAntidiagFinset_def,
    Finset.sum_union (disjoint_nielsenAntidiagFinset_branches hm_mod),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Under $m \equiv 1 \pmod 6$, `nielsenAntidiagFinset n m` has cardinality `m`. -/
theorem card_nielsenAntidiagFinset {n m : ℕ} (hm_mod : m % 6 = 1) :
    (nielsenAntidiagFinset n m).card = m := by
  rw [nielsenAntidiagFinset_def, Finset.card_union_of_disjoint
      (disjoint_nielsenAntidiagFinset_branches hm_mod),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Int.card_Icc, Int.card_Icc]
  omega

/-- Under $m \equiv 1 \pmod 6$, `nielsenAntidiagSet n m` has cardinality `m`. -/
theorem ncard_nielsenAntidiagSet {n m : ℕ} (hm_mod : m % 6 = 1) :
    (nielsenAntidiagSet n m).ncard = m := by
  rw [← finset_nielsenAntidiagSet, Set.ncard_coe_finset, card_nielsenAntidiagFinset hm_mod]

/-- Under odd $n$, $m \le n$, and $m \equiv 1 \pmod 6$, `k ∈ nielsenAntidiagSet n m` iff some
queen `q ∈ nielsenPartialConfig n m` lies on the `k`-th antidiagonal $q_1 + q_2 - 1 = k$. -/
theorem mem_nielsenAntidiagSet_iff_exists_queen {n m : ℕ} (hn_odd : n % 2 = 1) (hm_le : m ≤ n)
    (hm_mod : m % 6 = 1) {k : ℤ} :
    k ∈ nielsenAntidiagSet n m ↔
      ∃ q ∈ nielsenPartialConfig n m, q.1.1 + q.1.2 - 1 = k := by
  let s : ℤ := ((n : ℤ) - m) / 2
  have hs2 : 2 * s = (n : ℤ) - m := by dsimp [s]; omega
  have hm2 : 2 * ((m : ℤ) / 2) = m - 1 := by omega
  refine ⟨?_, ?_⟩
  · intro hk
    rcases mem_nielsenAntidiagSet_iff.mp hk with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩
    · have hmem : (l + s, 2 * l + s) ∈ squareBoard n := by
        rw [mem_squareBoard_iff]; omega
      refine ⟨⟨(l + s, 2 * l + s), hmem⟩, ?_, ?_⟩
      · exact mem_nielsenPartialConfig_iff.mpr
          ⟨l, hl1, by omega, by dsimp [s], by dsimp [s]; simp [hl2]⟩
      · dsimp; omega
    · have hnot : ¬ l ≤ (m : ℤ) / 2 := by omega
      have hmem : (l + s, 2 * (l - (m : ℤ) / 2) - 1 + s) ∈ squareBoard n := by
        rw [mem_squareBoard_iff]; omega
      refine ⟨⟨(l + s, 2 * (l - (m : ℤ) / 2) - 1 + s), hmem⟩, ?_, ?_⟩
      · exact mem_nielsenPartialConfig_iff.mpr
          ⟨l, by omega, hl2, by dsimp [s], by dsimp [s]; simp [hnot]⟩
      · dsimp; omega
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi1, him, h1, h2⟩ := mem_nielsenPartialConfig_iff.mp hq
    rw [mem_nielsenAntidiagSet_iff]
    by_cases hhalf : i ≤ (m : ℤ) / 2
    · left
      refine ⟨i, hi1, hhalf, ?_⟩
      simp only [hhalf, ↓reduceIte] at h2
      omega
    · right
      refine ⟨i, by omega, him, ?_⟩
      simp only [hhalf, ↓reduceIte] at h2
      omega

end AntidiagSet

/-! ### 4. Unattacked Squares Characterization -/

section UnattackedSquares

private lemma exists_queen_fst_iff {n m : ℕ} (hn_odd : n % 2 = 1) (hm_le : m ≤ n)
    (hm_mod : m % 6 = 1) (x : ℤ) :
    (∃ q ∈ nielsenPartialConfig n m, q.1.1 = x) ↔
      ((n : ℤ) - m) / 2 + 1 ≤ x ∧ x ≤ ((n : ℤ) - m) / 2 + m := by
  let s : ℤ := ((n : ℤ) - m) / 2
  have hs2 : 2 * s = (n : ℤ) - m := by dsimp [s]; omega
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi1, him, h1, _⟩ := mem_nielsenPartialConfig_iff.mp hq
    exact ⟨by omega, by omega⟩
  · rintro ⟨hx1, hx2⟩
    let i : ℤ := x - s
    have hcol := nielsenCol_mem_Icc hm_mod (i := i) (by omega) (by omega)
    have hmem : (x, nielsenCol m i + s) ∈ squareBoard n := by
      rw [mem_squareBoard_iff]; omega
    refine ⟨⟨(x, nielsenCol m i + s), hmem⟩, ?_, rfl⟩
    exact mem_nielsenPartialConfig_iff.mpr
      ⟨i, by omega, by omega, by dsimp [s, i]; omega, by dsimp [s]; rfl⟩

private lemma exists_queen_snd_iff {n m : ℕ} (hn_odd : n % 2 = 1) (hm_le : m ≤ n)
    (hm_mod : m % 6 = 1) (y : ℤ) :
    (∃ q ∈ nielsenPartialConfig n m, q.1.2 = y) ↔
      ((n : ℤ) - m) / 2 + 1 ≤ y ∧ y ≤ ((n : ℤ) - m) / 2 + m := by
  let s : ℤ := ((n : ℤ) - m) / 2
  have hs2 : 2 * s = (n : ℤ) - m := by dsimp [s]; omega
  have hm2 : 2 * ((m : ℤ) / 2) = m - 1 := by omega
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi1, him, _, h2⟩ := mem_nielsenPartialConfig_iff.mp hq
    have hcol := nielsenCol_mem_Icc hm_mod hi1 him
    change q.1.2 = nielsenCol m i + s at h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨hy1, hy2⟩
    let z : ℤ := y - s
    by_cases hz : z % 2 = 0
    · let i : ℤ := z / 2
      have hi1 : 1 ≤ i := by omega
      have hhalf : i ≤ (m : ℤ) / 2 := by omega
      have him : i ≤ m := by omega
      have hmem : (i + s, y) ∈ squareBoard n := by
        rw [mem_squareBoard_iff]; omega
      refine ⟨⟨(i + s, y), hmem⟩, ?_, rfl⟩
      refine mem_nielsenPartialConfig_iff.mpr ⟨i, hi1, him, by dsimp [s], ?_⟩
      dsimp [s]; simp only [hhalf, ↓reduceIte]; omega
    · let i : ℤ := (m : ℤ) / 2 + (z + 1) / 2
      have hi1 : 1 ≤ i := by omega
      have hnot : ¬ i ≤ (m : ℤ) / 2 := by omega
      have him : i ≤ m := by omega
      have hmem : (i + s, y) ∈ squareBoard n := by
        rw [mem_squareBoard_iff]; omega
      refine ⟨⟨(i + s, y), hmem⟩, ?_, rfl⟩
      refine mem_nielsenPartialConfig_iff.mpr ⟨i, hi1, him, by dsimp [s], ?_⟩
      dsimp [s]; simp only [hnot, ↓reduceIte]; omega

private lemma exists_queen_sub_iff {n m : ℕ} (hn_odd : n % 2 = 1) (hm_le : m ≤ n)
    (hm_mod : m % 6 = 1) (d : ℤ) :
    (∃ q ∈ nielsenPartialConfig n m, q.1.1 - q.1.2 = d) ↔
      |d| ≤ ((m : ℤ) - 1) / 2 := by
  let s : ℤ := ((n : ℤ) - m) / 2
  have hs2 : 2 * s = (n : ℤ) - m := by dsimp [s]; omega
  have hm2 : 2 * ((m : ℤ) / 2) = m - 1 := by omega
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi1, him, h1, h2⟩ := mem_nielsenPartialConfig_iff.mp hq
    rw [abs_le]
    split_ifs at h2 <;> exact ⟨by omega, by omega⟩
  · intro hd
    have hd' := abs_le.mp hd
    rcases le_or_gt 0 d with hd0 | hd0
    · let i : ℤ := m - d
      have hnot : ¬ i ≤ (m : ℤ) / 2 := by omega
      have hmem : (i + s, 2 * (i - (m : ℤ) / 2) - 1 + s) ∈ squareBoard n := by
        rw [mem_squareBoard_iff]; omega
      refine ⟨⟨(i + s, 2 * (i - (m : ℤ) / 2) - 1 + s), hmem⟩, ?_, ?_⟩
      · exact mem_nielsenPartialConfig_iff.mpr
          ⟨i, by omega, by omega, by dsimp [s], by dsimp [s]; simp [hnot]⟩
      · dsimp; omega
    · let i : ℤ := -d
      have hhalf : i ≤ (m : ℤ) / 2 := by omega
      have hmem : (i + s, 2 * i + s) ∈ squareBoard n := by
        rw [mem_squareBoard_iff]; omega
      refine ⟨⟨(i + s, 2 * i + s), hmem⟩, ?_, ?_⟩
      · exact mem_nielsenPartialConfig_iff.mpr
          ⟨i, by omega, by omega, by dsimp [s], by dsimp [s]; simp [hhalf]⟩
      · dsimp; omega

/-- Exact integer characterization of the unattacked squares of `nielsenPartialConfig n m` for
odd $n$, $m \le n$, and $m \equiv 1 \pmod 6$. -/
theorem mem_unattackedSquares_nielsenPartialConfig_iff {n m : ℕ} (hn_odd : n % 2 = 1)
    (hm_le : m ≤ n) (hm_mod : m % 6 = 1) {v : squareBoard n} :
    v ∈ unattackedSquares n (nielsenPartialConfig n m) ↔
      (v.1.1 ≤ ((n : ℤ) - m) / 2 ∨ ((n : ℤ) - m) / 2 + m < v.1.1) ∧
      (v.1.2 ≤ ((n : ℤ) - m) / 2 ∨ ((n : ℤ) - m) / 2 + m < v.1.2) ∧
      ((m : ℤ) - 1) / 2 < |v.1.1 - v.1.2| ∧
      v.1.1 + v.1.2 - 1 ∉ nielsenAntidiagSet n m := by
  rw [mem_unattackedSquares_iff_lines]
  have hfst : (∀ q ∈ nielsenPartialConfig n m, v.1.1 ≠ q.1.1) ↔
      v.1.1 ≤ ((n : ℤ) - m) / 2 ∨ ((n : ℤ) - m) / 2 + m < v.1.1 := by
    rw [← not_iff_not]
    push Not
    rw [show (∃ q ∈ nielsenPartialConfig n m, v.1.1 = q.1.1) ↔
        (∃ q ∈ nielsenPartialConfig n m, q.1.1 = v.1.1) by
      simp only [eq_comm]]
    rw [exists_queen_fst_iff hn_odd hm_le hm_mod]
    omega
  have hsnd : (∀ q ∈ nielsenPartialConfig n m, v.1.2 ≠ q.1.2) ↔
      v.1.2 ≤ ((n : ℤ) - m) / 2 ∨ ((n : ℤ) - m) / 2 + m < v.1.2 := by
    rw [← not_iff_not]
    push Not
    rw [show (∃ q ∈ nielsenPartialConfig n m, v.1.2 = q.1.2) ↔
        (∃ q ∈ nielsenPartialConfig n m, q.1.2 = v.1.2) by
      simp only [eq_comm]]
    rw [exists_queen_snd_iff hn_odd hm_le hm_mod]
    omega
  have hdiag : (∀ q ∈ nielsenPartialConfig n m, v.1.1 - v.1.2 ≠ q.1.1 - q.1.2) ↔
      ((m : ℤ) - 1) / 2 < |v.1.1 - v.1.2| := by
    rw [← not_iff_not]
    push Not
    rw [show (∃ q ∈ nielsenPartialConfig n m, v.1.1 - v.1.2 = q.1.1 - q.1.2) ↔
        (∃ q ∈ nielsenPartialConfig n m, q.1.1 - q.1.2 = v.1.1 - v.1.2) by
      simp only [eq_comm]]
    rw [exists_queen_sub_iff hn_odd hm_le hm_mod]
  have hanti : (∀ q ∈ nielsenPartialConfig n m, v.1.1 + v.1.2 ≠ q.1.1 + q.1.2) ↔
      v.1.1 + v.1.2 - 1 ∉ nielsenAntidiagSet n m := by
    rw [mem_nielsenAntidiagSet_iff_exists_queen hn_odd hm_le hm_mod]
    constructor
    · rintro h ⟨q, hq, heq⟩
      exact h q hq (by omega)
    · intro h q hq heq
      exact h ⟨q, hq, by omega⟩
  constructor
  · intro h
    exact ⟨hfst.mp fun q hq ↦ (h q hq).1, hsnd.mp fun q hq ↦ (h q hq).2.1,
      hdiag.mp fun q hq ↦ (h q hq).2.2.1, hanti.mp fun q hq ↦ (h q hq).2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ q hq
    exact ⟨hfst.mpr h1 q hq, hsnd.mpr h2 q hq, hdiag.mpr h3 q hq, hanti.mpr h4 q hq⟩

/-- Exact equivalence between `|(i - j) / (n - 1)| ≤ (m / n) / 2` and `|i - j| ≤ (m - 1) / 2`
for odd $n > 1$, $m \le n$, and $m \equiv 1 \pmod 6$. -/
theorem diag_ratio_le_half_iff {n m : ℕ} (hn_gt : 1 < n) (hn_odd : n % 2 = 1) (hm_le : m ≤ n)
    (hm_mod : m % 6 = 1) {v : squareBoard n} :
    |((v.1.1 : ℝ) - v.1.2) / ((n : ℝ) - 1)| ≤ ((m : ℝ) / n) / 2 ↔
      |v.1.1 - v.1.2| ≤ ((m : ℤ) - 1) / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hdiv_eq : ((m : ℝ) / n) / 2 = (m : ℝ) / (2 * n) := by ring
  rw [abs_div, abs_of_pos hnm1_pos, hdiv_eq, div_le_div_iff₀ hnm1_pos (by positivity)]
  have hz : (2 * (n : ℤ) * |v.1.1 - v.1.2| ≤ (m : ℤ) * ((n : ℤ) - 1)) ↔
      |v.1.1 - v.1.2| ≤ ((m : ℤ) - 1) / 2 := by
    have hr : (m : ℤ) = 2 * (((m : ℤ) - 1) / 2) + 1 := by omega
    set r : ℤ := ((m : ℤ) - 1) / 2
    have hmn : 2 * r + 1 ≤ n := by omega
    constructor
    · intro hle
      by_contra hgt
      push Not at hgt
      nlinarith
    · intro hle
      nlinarith
  rw [← hz]
  have hcast : (|(v.1.1 : ℝ) - v.1.2| * (2 * (n : ℝ)) ≤ (m : ℝ) * ((n : ℝ) - 1)) ↔
      2 * (n : ℤ) * |v.1.1 - v.1.2| ≤ (m : ℤ) * ((n : ℤ) - 1) := by
    have h1 : (|(v.1.1 : ℝ) - v.1.2| * (2 * (n : ℝ))) =
        ((2 * (n : ℤ) * |v.1.1 - v.1.2| : ℤ) : ℝ) := by
      push_cast; ring
    have h2 : ((m : ℝ) * ((n : ℝ) - 1)) = (((m : ℤ) * ((n : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, h2]
    exact Int.cast_le
  exact hcast

private lemma coord_norm_mem_Icc {n : ℕ} (hn_gt : 1 < n) {c : ℤ} (hc1 : 1 ≤ c) (hc2 : c ≤ n) :
    0 ≤ ((c : ℝ) - 1) / ((n : ℝ) - 1) ∧ ((c : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 := by
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hc1R : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hc2R : (c : ℝ) ≤ n := by exact_mod_cast hc2
  exact ⟨div_nonneg (by linarith) hnm1.le, (div_le_one hnm1).mpr (by linarith)⟩

private lemma coord_norm_lt_half_complement_iff {n m : ℕ} (hn_gt : 1 < n) (hn_odd : n % 2 = 1)
    (hm_le : m ≤ n) (hm_mod : m % 6 = 1) (c : ℤ) :
    ((c : ℝ) - 1) / ((n : ℝ) - 1) < (1 - (m : ℝ) / (n : ℝ)) / 2 ↔ c ≤ ((n : ℤ) - m) / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have h1 : (1 - (m : ℝ) / (n : ℝ)) / 2 = ((n : ℝ) - m) / (2 * n) := by
    field_simp
  rw [h1, div_lt_div_iff₀ hnm1_pos (by positivity)]
  set s : ℤ := ((n : ℤ) - m) / 2
  have hs2 : 2 * s = (n : ℤ) - m := by dsimp [s]; omega
  have hz : (2 * (n : ℤ) * (c - 1) < ((n : ℤ) - m) * ((n : ℤ) - 1)) ↔ c ≤ s := by
    have hm_pos : (1 : ℤ) ≤ m := by omega
    have hs_nonneg : 0 ≤ s := by omega
    have hn_eq : (n : ℤ) = 2 * s + m := by omega
    constructor
    · intro hlt
      by_contra hgt
      push Not at hgt
      nlinarith
    · intro hle
      nlinarith
  rw [← hz]
  have hcast : (((c : ℝ) - 1) * (2 * (n : ℝ)) < ((n : ℝ) - m) * ((n : ℝ) - 1)) ↔
      2 * (n : ℤ) * (c - 1) < ((n : ℤ) - m) * ((n : ℤ) - 1) := by
    have hl : (((c : ℝ) - 1) * (2 * (n : ℝ))) = ((2 * (n : ℤ) * (c - 1) : ℤ) : ℝ) := by
      push_cast; ring
    have hr : (((n : ℝ) - m) * ((n : ℝ) - 1)) =
        ((((n : ℤ) - m) * ((n : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hl, hr]
    exact Int.cast_lt
  exact hcast

private lemma half_complement_lt_coord_norm_iff {n m : ℕ} (hn_gt : 1 < n) (hn_odd : n % 2 = 1)
    (hm_le : m ≤ n) (hm_mod : m % 6 = 1) (c : ℤ) :
    1 - (1 - (m : ℝ) / (n : ℝ)) / 2 < ((c : ℝ) - 1) / ((n : ℝ) - 1) ↔
      ((n : ℤ) - m) / 2 + m < c := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have h1 : 1 - (1 - (m : ℝ) / (n : ℝ)) / 2 = ((n : ℝ) + m) / (2 * n) := by
    field_simp; ring
  rw [h1, div_lt_div_iff₀ (by positivity) hnm1_pos]
  set s : ℤ := ((n : ℤ) - m) / 2
  have hs2 : 2 * s = (n : ℤ) - m := by dsimp [s]; omega
  have hz : (((n : ℤ) + m) * ((n : ℤ) - 1) < 2 * (n : ℤ) * (c - 1)) ↔ s + m < c := by
    have hm_pos : (1 : ℤ) ≤ m := by omega
    have hs_lt : s < n := by omega
    have hn_eq : (n : ℤ) = 2 * s + m := by omega
    constructor
    · intro hlt
      by_contra hle
      push Not at hle
      nlinarith
    · intro hlt
      nlinarith
  rw [← hz]
  have hcast : (((n : ℝ) + m) * ((n : ℝ) - 1) < ((c : ℝ) - 1) * (2 * (n : ℝ))) ↔
      ((n : ℤ) + m) * ((n : ℤ) - 1) < 2 * (n : ℤ) * (c - 1) := by
    have hl : (((n : ℝ) + m) * ((n : ℝ) - 1)) =
        ((((n : ℤ) + m) * ((n : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast; ring
    have hr : (((c : ℝ) - 1) * (2 * (n : ℝ))) = ((2 * (n : ℤ) * (c - 1) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hl, hr]
    exact Int.cast_lt
  exact hcast

/-- Normalized real-coordinate consequences for any unattacked square
`v ∈ unattackedSquares n (nielsenPartialConfig n m)` when $1 < n$, $n$ is odd, $m \le n$, and
$m \equiv 1 \pmod 6$. -/
theorem mem_unattackedSquares_nielsenPartialConfig_real {n m : ℕ} (hn_gt : 1 < n)
    (hn_odd : n % 2 = 1) (hm_le : m ≤ n) (hm_mod : m % 6 = 1) {v : squareBoard n}
    (hv : v ∈ unattackedSquares n (nielsenPartialConfig n m)) :
    0 ≤ ((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) ∧
    ((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 ∧
    (((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) < (1 - (m : ℝ) / (n : ℝ)) / 2 ∨
      1 - (1 - (m : ℝ) / (n : ℝ)) / 2 < ((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1)) ∧
    0 ≤ ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1) ∧
    ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 ∧
    (((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1) < (1 - (m : ℝ) / (n : ℝ)) / 2 ∨
      1 - (1 - (m : ℝ) / (n : ℝ)) / 2 < ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1)) ∧
    ((m : ℝ) / (n : ℝ)) / 2 <
      |((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) - ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1)| ∧
    v.1.1 + v.1.2 - 1 ∉ nielsenAntidiagSet n m := by
  have hv_board := mem_squareBoard_iff.mp v.2
  obtain ⟨hx0, hx1⟩ := coord_norm_mem_Icc hn_gt hv_board.1 hv_board.2.1
  obtain ⟨hy0, hy1⟩ := coord_norm_mem_Icc hn_gt hv_board.2.2.1 hv_board.2.2.2
  obtain ⟨hv_row, hv_col, hv_diag, hv_anti⟩ :=
    (mem_unattackedSquares_nielsenPartialConfig_iff hn_odd hm_le hm_mod).mp hv
  have hx_out :
      ((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) < (1 - (m : ℝ) / (n : ℝ)) / 2 ∨
        1 - (1 - (m : ℝ) / (n : ℝ)) / 2 < ((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) := by
    rcases hv_row with h | h
    · exact Or.inl ((coord_norm_lt_half_complement_iff hn_gt hn_odd hm_le hm_mod v.1.1).mpr h)
    · exact Or.inr ((half_complement_lt_coord_norm_iff hn_gt hn_odd hm_le hm_mod v.1.1).mpr h)
  have hy_out :
      ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1) < (1 - (m : ℝ) / (n : ℝ)) / 2 ∨
        1 - (1 - (m : ℝ) / (n : ℝ)) / 2 < ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1) := by
    rcases hv_col with h | h
    · exact Or.inl ((coord_norm_lt_half_complement_iff hn_gt hn_odd hm_le hm_mod v.1.2).mpr h)
    · exact Or.inr ((half_complement_lt_coord_norm_iff hn_gt hn_odd hm_le hm_mod v.1.2).mpr h)
  have hdiag :
      ((m : ℝ) / (n : ℝ)) / 2 <
        |((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) - ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1)| := by
    have hdiff :
        ((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) - ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1) =
          ((v.1.1 : ℝ) - v.1.2) / ((n : ℝ) - 1) := by ring
    rw [hdiff, ← not_le, diag_ratio_le_half_iff hn_gt hn_odd hm_le hm_mod]
    omega
  exact ⟨hx0, hx1, hx_out, hy0, hy1, hy_out, hdiag, hv_anti⟩

end UnattackedSquares

/-! ### 5. Concrete $n = 31$, $m = 7$ Witness -/

section Witness31

/-- Explicit 7-queen witness `nielsenPartialConfig 31 7` on `squareBoard 31`, matching
`{(13, 14), (14, 16), (15, 18), (16, 13), (17, 15), (18, 17), (19, 19)}`. -/
theorem nielsenPartialConfig_31_7_eq :
    nielsenPartialConfig 31 7 =
      {⟨(13, 14), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(14, 16), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(15, 18), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(16, 13), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(17, 15), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(18, 17), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(19, 19), by rw [mem_squareBoard_iff]; omega⟩} := by
  ext ⟨⟨a, b⟩, hv⟩
  simp only [mem_nielsenPartialConfig_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Subtype.mk.injEq, Prod.mk.injEq]
  norm_num
  constructor
  · rintro ⟨i, hi1, hi7, rfl, rfl⟩
    have hi_cases :
        i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨7, by decide⟩

/-- The concrete $31 \times 31$ configuration `nielsenPartialConfig 31 7` is a partial
$31$-queens configuration. -/
theorem isPartialNQueens_nielsenPartialConfig_31_7 :
    IsPartialNQueens 31 (nielsenPartialConfig 31 7) :=
  isPartialNQueens_nielsenPartialConfig (by decide) (by decide) (by decide)

/-- The concrete $31 \times 31$ configuration `nielsenPartialConfig 31 7` has cardinality $7$. -/
theorem ncard_nielsenPartialConfig_31_7 :
    (nielsenPartialConfig 31 7).ncard = 7 :=
  ncard_nielsenPartialConfig (by decide) (by decide) (by decide)

end Witness31

end Papers.arxiv_2606_24400
