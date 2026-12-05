module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Bean,
   "A counting proof for the smallest critical set in a Latin square", arXiv:2610.18199 (v1),
   https://arxiv.org/abs/2610.18199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.CriticalSet

import Mathlib.Tactic.Ring

/-!
# Cyclic Latin Squares and Corner Defining Sets

Construction and unique-completion theory for the cyclic Latin square $B_n$ of order $n$ on
`Fin n` and its two-triangle corner partial Latin square $C_n$ (`cornerSet n`):
agreement with `LatinSquare.add (Fin n)` for positive orders, diagonal cardinality formulas and
explicit bijection between `filledCells (cornerSet n)` and `Fin (n / 2) × Fin (n - n / 2)`
yielding `filledCellCount (cornerSet n) = n ^ 2 / 4`, unique completion of `cornerSet n` to
`cyclicSquare n` by top-to-bottom right-to-left row-column elimination (`IsDefiningSet` and
`completionCount (cornerSet n) = 1`), and specializations at orders `1` and `3`.

## Main declarations

- `Papers.arxiv_2610_18199.cyclicSquare`, `Papers.arxiv_2610_18199.cyclicSquare_def`,
  `Papers.arxiv_2610_18199.val_cyclicSquare_apply`, `Papers.arxiv_2610_18199.cyclicSquare_eq_add`:
  the cyclic Latin square $B_n$ on `Fin n` with entry `(r + c) % n` for all `n : ℕ`.
- `Papers.arxiv_2610_18199.cornerSet`, `Papers.arxiv_2610_18199.cornerSet_def`,
  `Papers.arxiv_2610_18199.cornerSet_apply`,
  `Papers.arxiv_2610_18199.mem_filledCells_cornerSet_iff`,
  `Papers.arxiv_2610_18199.partialExtends_cornerSet_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_cornerSet`: the corner partial Latin square $C_n$
  retaining entries where `r + c < n / 2` or `n + n / 2 ≤ r + c`.
- `Papers.arxiv_2610_18199.div_two_mul_sub_div_two_eq_sq_div_four`,
  `Papers.arxiv_2610_18199.card_upperDiag_fin`, `Papers.arxiv_2610_18199.card_lowerDiag_fin`,
  `Papers.arxiv_2610_18199.filledCellsCornerSetEquiv`,
  `Papers.arxiv_2610_18199.filledCellCount_cornerSet`: threshold identity
  `(n / 2) * (n - n / 2) = n ^ 2 / 4`, upper and lower anti-diagonal counts, and exact filled-cell
  count `n ^ 2 / 4`.
- `Papers.arxiv_2610_18199.isDefiningSet_cornerSet`,
  `Papers.arxiv_2610_18199.completionCount_cornerSet`,
  `Papers.arxiv_2610_18199.cornerSet_one_eq_none`,
  `Papers.arxiv_2610_18199.cornerSet_three_eq_criticalWitnessFinThree`: unique completion of $C_n$
  to $B_n$ for every `n : ℕ` and small-order identifications.

## Source correspondence

`qu2.tex`:
- Section 1 (cyclic square $B_n$): `Papers.arxiv_2610_18199.cyclicSquare`,
  `Papers.arxiv_2610_18199.cyclicSquare_def`, `Papers.arxiv_2610_18199.val_cyclicSquare_apply`,
  `Papers.arxiv_2610_18199.cyclicSquare_eq_add`.
- Section 10 (threshold identity $k(n - k) = \lfloor n^2 / 4 \rfloor$):
  `Papers.arxiv_2610_18199.div_two_mul_sub_div_two_eq_sq_div_four`.
- Section 11 (corner partial Latin square $C_n$, unique completion to $B_n$, and filled-cell count):
  `Papers.arxiv_2610_18199.cornerSet`, `Papers.arxiv_2610_18199.cornerSet_def`,
  `Papers.arxiv_2610_18199.cornerSet_apply`,
  `Papers.arxiv_2610_18199.mem_filledCells_cornerSet_iff`,
  `Papers.arxiv_2610_18199.partialExtends_cornerSet_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_cornerSet`,
  `Papers.arxiv_2610_18199.card_upperDiag_fin`, `Papers.arxiv_2610_18199.card_lowerDiag_fin`,
  `Papers.arxiv_2610_18199.filledCellsCornerSetEquiv`,
  `Papers.arxiv_2610_18199.filledCellsCornerSetEquiv_def`,
  `Papers.arxiv_2610_18199.filledCellsCornerSetEquiv_apply`,
  `Papers.arxiv_2610_18199.filledCellsCornerSetEquiv_symm_apply`,
  `Papers.arxiv_2610_18199.filledCellCount_cornerSet`,
  `Papers.arxiv_2610_18199.isDefiningSet_cornerSet`,
  `Papers.arxiv_2610_18199.completionCount_cornerSet`,
  `Papers.arxiv_2610_18199.cornerSet_one_eq_none`,
  `Papers.arxiv_2610_18199.cornerSet_three_eq_criticalWitnessFinThree`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18199

open LatinSquare

/-! ### Cyclic Latin square $B_n$ -/

/-- The cyclic Latin square of order `n` on `Fin n`, whose `(r, c)`-entry has value
`(r.val + c.val) % n` for every `n : ℕ`. -/
def cyclicSquare (n : ℕ) : LatinSquare (Fin n) where
  toFun r c := ⟨(r.val + c.val) % n, Nat.mod_lt _ r.pos⟩
  row_bijective r := by
    have hne : NeZero n := ⟨r.pos.ne'⟩
    have hfun : (fun c : Fin n ↦ (⟨(r.val + c.val) % n, Nat.mod_lt _ r.pos⟩ : Fin n)) = (r + ·) :=
      funext fun c ↦ Fin.ext (Fin.val_add r c).symm
    rw [hfun]
    exact (Equiv.addLeft r).bijective
  col_bijective c := by
    have hne : NeZero n := ⟨c.pos.ne'⟩
    have hfun : (fun r : Fin n ↦ (⟨(r.val + c.val) % n, Nat.mod_lt _ r.pos⟩ : Fin n)) = (· + c) :=
      funext fun r ↦ Fin.ext (Fin.val_add r c).symm
    rw [hfun]
    exact (Equiv.addRight c).bijective

/-- Definitional unfolding of `cyclicSquare`. -/
lemma cyclicSquare_def (n : ℕ) :
    cyclicSquare n =
      ⟨fun r c ↦ ⟨(r.val + c.val) % n, Nat.mod_lt _ r.pos⟩,
        (cyclicSquare n).row_bijective, (cyclicSquare n).col_bijective⟩ := rfl

/-- The underlying natural-number value of `cyclicSquare n r c` is `(r.val + c.val) % n`. -/
@[simp, grind =]
lemma val_cyclicSquare_apply {n : ℕ} (r c : Fin n) :
    (cyclicSquare n r c).val = (r.val + c.val) % n := rfl

/-- For every nonzero order `n`, `cyclicSquare n` agrees with the additive group Cayley table
`LatinSquare.add (Fin n)`. -/
theorem cyclicSquare_eq_add (n : ℕ) [NeZero n] :
    cyclicSquare n = LatinSquare.add (Fin n) := by
  ext r c
  simp [Fin.val_add]

/-! ### Corner partial Latin square $C_n$ -/

/-- The corner partial Latin square of order `n` on `Fin n`, keeping the entry of `cyclicSquare n`
at cell `(r, c)` whenever `r.val + c.val < n / 2` or `n + n / 2 ≤ r.val + c.val`. -/
def cornerSet (n : ℕ) : Fin n → Fin n → Option (Fin n) :=
  fun r c ↦
    if r.val + c.val < n / 2 ∨ n + n / 2 ≤ r.val + c.val then some (cyclicSquare n r c) else none

/-- Definitional unfolding of `cornerSet`. -/
lemma cornerSet_def (n : ℕ) :
    cornerSet n = fun r c ↦
      if r.val + c.val < n / 2 ∨ n + n / 2 ≤ r.val + c.val then
        some (cyclicSquare n r c)
      else none := rfl

/-- Evaluating `cornerSet n` at `(r, c)`. -/
@[simp, grind =]
lemma cornerSet_apply {n : ℕ} (r c : Fin n) :
    cornerSet n r c =
      if r.val + c.val < n / 2 ∨ n + n / 2 ≤ r.val + c.val then
        some (cyclicSquare n r c)
      else none := rfl

/-- A cell `p : Fin n × Fin n` belongs to `filledCells (cornerSet n)` if and only if
`p.1.val + p.2.val < n / 2` or `n + n / 2 ≤ p.1.val + p.2.val`. -/
@[grind =]
lemma mem_filledCells_cornerSet_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ filledCells (cornerSet n) ↔
      p.1.val + p.2.val < n / 2 ∨ n + n / 2 ≤ p.1.val + p.2.val := by
  rw [mem_filledCells_iff, cornerSet_apply]
  split_ifs with h <;> simp [h]

/-- The cyclic Latin square `cyclicSquare n` extends `cornerSet n` on every filled cell. -/
theorem partialExtends_cornerSet_cyclicSquare (n : ℕ) :
    PartialExtends (cornerSet n) (cyclicSquare n) := by
  rw [partialExtends_iff]
  intro r c s h
  rw [cornerSet_apply] at h
  split_ifs at h
  exact Option.some.inj h

/-- For every `n : ℕ`, `cornerSet n` is a partial Latin square. -/
theorem isPartialLatinSquare_cornerSet (n : ℕ) : IsPartialLatinSquare (cornerSet n) :=
  (cyclicSquare n).isPartialLatinSquare_of_partialExtends (partialExtends_cornerSet_cyclicSquare n)

/-! ### Threshold identity and filled-cell counts -/

/-- For every natural number `n`, `(n / 2) * (n - n / 2) = n ^ 2 / 4`. -/
theorem div_two_mul_sub_div_two_eq_sq_div_four (n : ℕ) :
    (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  set k := n / 2
  have hmod : n = 2 * k ∨ n = 2 * k + 1 := by omega
  rcases hmod with hn | hn
  · have hsub : n - k = k := by omega
    have hsq : n ^ 2 = (k * k) * 4 := by rw [hn]; ring
    rw [hsub, hsq, Nat.mul_div_cancel _ (by decide : 0 < 4)]
  · have hsub : n - k = k + 1 := by omega
    have hsq : n ^ 2 = 1 + (k * (k + 1)) * 4 := by rw [hn]; ring
    rw [hsub, hsq, Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
    simp

/-- For `u < n / 2`, the upper-left anti-diagonal `{p : Fin n × Fin n | p.1.val + p.2.val = u}`
has cardinality `u + 1`. -/
theorem card_upperDiag_fin {n u : ℕ} (hu : u < n / 2) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val + p.2.val = u).card = u + 1 := by
  symm
  rw [← Finset.card_fin (u + 1)]
  refine Finset.card_bij (fun (i : Fin (u + 1)) _ ↦ (⟨i.val, by omega⟩, ⟨u - i.val, by omega⟩))
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · exact Fin.ext (congrArg (fun q : Fin n × Fin n ↦ q.1.val) h)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨⟨p.1.val, by omega⟩, Finset.mem_univ _,
      Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩

/-- For `n + n / 2 ≤ u` and `u + 2 ≤ 2 * n`, the lower-right anti-diagonal
`{p : Fin n × Fin n | p.1.val + p.2.val = u}` has cardinality `2 * n - 1 - u`. -/
theorem card_lowerDiag_fin {n u : ℕ} (hlo : n + n / 2 ≤ u) (hhi : u + 2 ≤ 2 * n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val + p.2.val = u).card = 2 * n - 1 - u := by
  symm
  rw [← Finset.card_fin (2 * n - 1 - u)]
  refine Finset.card_bij
    (fun (i : Fin (2 * n - 1 - u)) _ ↦
      (⟨u + 1 - n + i.val, by omega⟩, ⟨n - 1 - i.val, by omega⟩))
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have h1 := congrArg (fun q : Fin n × Fin n ↦ q.1.val) h
    dsimp at h1
    exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hp1 := p.1.isLt
    have hp2 := p.2.isLt
    refine ⟨⟨n - 1 - p.2.val, by omega⟩, Finset.mem_univ _, ?_⟩
    ext <;> dsimp <;> omega

/-- Explicit bijection between `filledCells (cornerSet n)` and `Fin (n / 2) × Fin (n - n / 2)`,
assembling the upper-left and translated lower-right corner triangles into a `(n / 2)` by
`(n - n / 2)` rectangle. -/
def filledCellsCornerSetEquiv (n : ℕ) :
    ↥(filledCells (cornerSet n)) ≃ Fin (n / 2) × Fin (n - n / 2) where
  toFun x :=
    if h : x.1.1.val + x.1.2.val < n / 2 then
      (⟨x.1.1.val, by omega⟩, ⟨x.1.2.val, by omega⟩)
    else
      (⟨x.1.1.val - (n - n / 2), by
          have hge := (mem_filledCells_cornerSet_iff.mp x.2).resolve_left h; omega⟩,
        ⟨x.1.2.val - n / 2, by
          have hge := (mem_filledCells_cornerSet_iff.mp x.2).resolve_left h; omega⟩)
  invFun q :=
    if h : q.1.val + q.2.val < n / 2 then
      ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩),
        mem_filledCells_cornerSet_iff.mpr (Or.inl h)⟩
    else
      ⟨(⟨n - n / 2 + q.1.val, by omega⟩, ⟨n / 2 + q.2.val, by omega⟩),
        mem_filledCells_cornerSet_iff.mpr (Or.inr (by dsimp; omega))⟩
  left_inv x := by
    rcases x with ⟨⟨r, c⟩, hx⟩
    have hmem : r.val + c.val < n / 2 ∨ n + n / 2 ≤ r.val + c.val :=
      mem_filledCells_cornerSet_iff.mp hx
    by_cases h : r.val + c.val < n / 2
    · simp only [h, ↓reduceDIte]
    · have hge : n + n / 2 ≤ r.val + c.val := hmem.resolve_left h
      have h' : ¬ ((r.val - (n - n / 2)) + (c.val - n / 2) < n / 2) := by omega
      simp only [h, h', ↓reduceDIte]
      ext <;> dsimp <;> omega
  right_inv q := by
    rcases q with ⟨a, b⟩
    by_cases h : a.val + b.val < n / 2
    · simp only [h, ↓reduceDIte]
    · have h' : ¬ ((n - n / 2 + a.val) + (n / 2 + b.val) < n / 2) := by omega
      simp only [h, h', ↓reduceDIte]
      ext <;> dsimp <;> omega

/-- Definitional unfolding of `filledCellsCornerSetEquiv`. -/
lemma filledCellsCornerSetEquiv_def (n : ℕ) :
    filledCellsCornerSetEquiv n =
      ⟨(filledCellsCornerSetEquiv n).toFun, (filledCellsCornerSetEquiv n).invFun,
        (filledCellsCornerSetEquiv n).left_inv, (filledCellsCornerSetEquiv n).right_inv⟩ := rfl

/-- Evaluating `filledCellsCornerSetEquiv n` on a filled cell `x`. -/
@[simp, grind =]
lemma filledCellsCornerSetEquiv_apply {n : ℕ} (x : ↥(filledCells (cornerSet n))) :
    filledCellsCornerSetEquiv n x =
      if h : x.1.1.val + x.1.2.val < n / 2 then
        (⟨x.1.1.val, by omega⟩, ⟨x.1.2.val, by omega⟩)
      else
        (⟨x.1.1.val - (n - n / 2), by
            have hge := (mem_filledCells_cornerSet_iff.mp x.2).resolve_left h; omega⟩,
          ⟨x.1.2.val - n / 2, by
            have hge := (mem_filledCells_cornerSet_iff.mp x.2).resolve_left h; omega⟩) := rfl

/-- Evaluating `(filledCellsCornerSetEquiv n).symm` on `q : Fin (n / 2) × Fin (n - n / 2)`. -/
@[simp, grind =]
lemma filledCellsCornerSetEquiv_symm_apply {n : ℕ} (q : Fin (n / 2) × Fin (n - n / 2)) :
    ((filledCellsCornerSetEquiv n).symm q : Fin n × Fin n) =
      if q.1.val + q.2.val < n / 2 then
        (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
      else
        (⟨n - n / 2 + q.1.val, by omega⟩, ⟨n / 2 + q.2.val, by omega⟩) := by
  dsimp [filledCellsCornerSetEquiv]
  split_ifs <;> rfl

/-- For every order `n`, `cornerSet n` has exactly `n ^ 2 / 4` filled cells. -/
@[simp, grind =]
theorem filledCellCount_cornerSet (n : ℕ) : filledCellCount (cornerSet n) = n ^ 2 / 4 := by
  rw [filledCellCount_def, ← Fintype.card_coe, Fintype.card_congr (filledCellsCornerSetEquiv n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    div_two_mul_sub_div_two_eq_sq_div_four]

/-! ### Unique completion and defining-set property of $C_n$ -/

/-- For every `n : ℕ`, `cornerSet n` is a defining set of `cyclicSquare n`. -/
theorem isDefiningSet_cornerSet (n : ℕ) : IsDefiningSet (cornerSet n) (cyclicSquare n) := by
  rw [isDefiningSet_iff_partialExtends]
  refine ⟨partialExtends_cornerSet_cyclicSquare n, fun L' hExt ↦ ?_⟩
  have hFilled : ∀ r c : Fin n,
      (r.val + c.val < n / 2 ∨ n + n / 2 ≤ r.val + c.val) → L' r c = cyclicSquare n r c := by
    intro r c hrc
    exact partialExtends_iff.mp hExt r c (cyclicSquare n r c) (by simp [hrc])
  suffices hStep : ∀ m : ℕ, ∀ r c : Fin n,
      r.val * n + (n - 1 - c.val) = m → L' r c = cyclicSquare n r c by
    ext r c
    exact congrArg Fin.val (hStep _ r c rfl)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r c hm
    by_cases hrc : r.val + c.val < n / 2 ∨ n + n / 2 ≤ r.val + c.val
    · exact hFilled r c hrc
    · have ih_right : ∀ j : Fin n, c.val < j.val → L' r j = cyclicSquare n r j := by
        intro j hj
        have hlt : r.val * n + (n - 1 - j.val) < m := by
          rw [← hm]
          exact Nat.add_lt_add_left (by omega) (r.val * n)
        exact ih _ hlt r j rfl
      have ih_above : ∀ i : Fin n, i.val < r.val → L' i c = cyclicSquare n i c := by
        intro i hi
        have hlt1 : i.val * n + (n - 1 - c.val) < (i.val + 1) * n := by
          have hsub : n - 1 - c.val < n := by omega
          calc i.val * n + (n - 1 - c.val)
              < i.val * n + n := Nat.add_lt_add_left hsub (i.val * n)
            _ = (i.val + 1) * n := by ring
        have hle2 : (i.val + 1) * n ≤ r.val * n := Nat.mul_le_mul_right n (by omega)
        exact ih _ (by omega) i c rfl
      by_contra hne
      obtain ⟨j, hj⟩ := (cyclicSquare n).row_surjective r (L' r c)
      have hjne : j.val ≠ c.val := fun heq ↦ hne (Fin.ext heq ▸ hj.symm)
      by_cases hjgt : c.val < j.val
      · have hrow : L' r j = L' r c := (ih_right j hjgt).trans hj
        exact hjne (congrArg Fin.val (L'.row_injective r hrow))
      · have hjlt : j.val < c.val := by omega
        by_cases hrj : r.val + j.val < n / 2 ∨ n + n / 2 ≤ r.val + j.val
        · have hrow : L' r j = L' r c := (hFilled r j hrj).trans hj
          exact hjne (congrArg Fin.val (L'.row_injective r hrow))
        · set u := r.val + j.val
          by_cases hcu : c.val ≤ u
          · let i : Fin n := ⟨u - c.val, by omega⟩
            have hi_lt : i.val < r.val := by dsimp [i]; omega
            have hcyc : cyclicSquare n i c = cyclicSquare n r j := by
              ext
              simp only [val_cyclicSquare_apply, i]
              have hsum : u - c.val + c.val = r.val + j.val := by omega
              rw [hsum]
            have hcol : L' i c = L' r c := (ih_above i hi_lt).trans (hcyc.trans hj)
            have hir : i = r := L'.col_injective c hcol
            exact absurd (congrArg Fin.val hir) (by omega)
          · let i : Fin n := ⟨u + n - c.val, by omega⟩
            have hisum : i.val + c.val = u + n := by dsimp [i]; omega
            have hifilled : n + n / 2 ≤ i.val + c.val := by omega
            have hcyc : cyclicSquare n i c = cyclicSquare n r j := by
              ext
              simp only [val_cyclicSquare_apply]
              rw [hisum, Nat.add_mod_right]
            have hcol : L' i c = L' r c :=
              (hFilled i c (Or.inr hifilled)).trans (hcyc.trans hj)
            have hir : i.val = r.val := congrArg Fin.val (L'.col_injective c hcol)
            omega

/-- For every `n : ℕ`, `cornerSet n` has completion count `1`. -/
theorem completionCount_cornerSet (n : ℕ) : completionCount (cornerSet n) = 1 :=
  (isDefiningSet_iff_completionCount_eq_one.mp (isDefiningSet_cornerSet n)).2

/-- At order `1`, `cornerSet 1` is the empty partial Latin square with no filled cells. -/
theorem cornerSet_one_eq_none : cornerSet 1 = fun _ _ ↦ none := by
  funext r c
  rw [cornerSet_apply, ite_eq_right_iff]
  omega

/-- At order `3`, `cornerSet 3` coincides with the `2`-cell witness `criticalWitnessFinThree`. -/
theorem cornerSet_three_eq_criticalWitnessFinThree :
    cornerSet 3 = criticalWitnessFinThree := by
  funext r c
  rw [cornerSet_apply, criticalWitnessFinThree_apply]
  revert r c
  decide

end Papers.arxiv_2610_18199
