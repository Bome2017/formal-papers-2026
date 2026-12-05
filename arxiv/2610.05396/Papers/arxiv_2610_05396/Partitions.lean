/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05396.Strata

import Mathlib.Tactic.FinCases

/-!
# Section 3 Partitions `X_{n,r}`, `Z_{n,r}`, and `Y_{n,r}` for `\mathbb{B}_n`

Formalization of the Section 3 partitions (lines 703–995) of Reginald Koo and Zhenheng Li,
*Enumeration of Upper Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

We partition `\mathbb{B}_{n,r}` into `X_{n,r}` (`0 ∉ R(f)`) and `Y_{n,r}` (`0 ∈ R(f)`), further
decomposing `X_{n,r} = X_{n,r}^1 ⊔ Z_{n,r} ⊔ X_{n,r}^3` and
`Y_{n,r} = Y_{n,r}^1 ⊔ Y_{n,r}^2 ⊔ Y_{n,r}^3 ⊔ Y_{n,r}^4`. We establish the interior-shift
bijections for `X_{n,r}^1`, `X_{n,r}^3`, and `Z_{n,r}`,
yielding the cardinality formula `|X_{n,r}| = b_{n-1, r} + (2n - 2r + 1) b_{n-1, r-1}`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Symplectic domain/range boundary helpers**:
  `RookMonoid.apply_eq_none_iff_notMem_dom`, `rev_notMem_dom_of_mem_dom`,
  `rev_notMem_ran_of_mem_ran`.
- **Subsets of `\mathbb{B}_{n,r}`**: `xRank`, `xRank1`, `zRank`, `xRank3`, `yRank`, `yRank1`,
  `yRank2`, `yRank3`, `yRank4`, together with their `_def` and `mem_*_iff` characterizations.
- **Disjoint cardinality decompositions**:
  `card_upperTriangularSymplecticRank_eq_xRank_add_yRank`, `card_xRank_eq`, `card_yRank_eq`.
- **Bijections and counts for `X_{n,r}`**:
  `xRank1Equiv`, `xRank1_eq_empty_self`, `xRank1_two_two_not_equiv`, `card_xRank1`,
  `xRank3Equiv`, `card_xRank3`, `zFiber`, `zFiber_def`, `mem_zFiber_iff`, `card_zFiber_of_mem`,
  `card_zFiber`, `zRankEquiv`, `zRank_eq_empty_self`, `zRank_zero`, `card_zRank`,
  `card_xRank_eq_rec`.

## Source correspondence

Corresponds to Section 3 (lines 703–995) of
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`:
- Lemma `\label{lemma-Xnr1}` (lines 703–745): `xRank1`, `xRank1Equiv`,
  `xRank1_eq_empty_self`, `xRank1_two_two_not_equiv`, `card_xRank1`.
- Lemma `\label{prop-Xnr2}` (lines 781–868): `zRank`, `zFiber`, `zRankEquiv`,
  `zRank_eq_empty_self`, `zRank_zero`, `card_zRank`.
- Proof of `\label{mainTheorem}` part 1 (`X_{n,r}` and `Y_{n,r}` splits, lines 900–995):
  `xRank`, `xRank3`, `yRank`, `yRank1`, `yRank2`, `yRank3`, `yRank4`, `card_xRank_eq`,
  `card_yRank_eq`, `xRank3Equiv`, `card_xRank3`, `card_xRank_eq_rec`.

## Formalization Notes

Statement discrepancy in `\label{lemma-Xnr1}` (line 709 of the compiled `.tex`): the bijection
`X_{n,r}^1 ≃ \mathbb{B}_{n-1, r}` is stated for all `n ≥ 1` and `0 ≤ r ≤ n`, whereas
`\mathbb{B}_{n, 2n} = {1}` (`|\mathbb{B}_{1, 2}| = 1`) while `X_{2, 2}^1 = ∅` (so no bijection
exists at `n = 2, r = 2`, formalized in `xRank1_two_two_not_equiv`), and `n = 1` references
`\mathbb{B}_{0, r}` outside the `n ≥ 1` definition of `\mathbb{B}_{n, r}`. The equivalence holds
for `1 ≤ n` and `r ≤ n - 1` (`xRank1Equiv`), and the numerical identity `|X_{n,r}^1| = b_{n-1, r}`
holds for all `1 ≤ n` and `r ≤ n` under the `b_{m, k} = 0` (`m < k`) convention (`card_xRank1`).
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open scoped Nat RookMonoid

/-! ### 1. Domain/range boundary helpers for proper elements -/

/-- Pointwise application yields `none` iff the argument lies outside the domain. -/
theorem RookMonoid.apply_eq_none_iff_notMem_dom {m : ℕ} {f : RookMonoid m} {j : Fin m} :
    f.apply j = none ↔ j ∉ f.dom := by
  cases h : f.apply j <;> simp [RookMonoid.mem_dom_iff, h]

/-- If `f ∈ \mathbb{B}_{n,r}` (`1 ≤ n`, `r ≤ n`) has `x ∈ f.dom`, then `Fin.rev x ∉ f.dom`. -/
theorem rev_notMem_dom_of_mem_dom {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {f : RookMonoid (2 * n)} (hf : f ∈ upperTriangularSymplecticRank n r)
    {x : Fin (2 * n)} (hx : x ∈ f.dom) : Fin.rev x ∉ f.dom := by
  have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn hr hf
  have hdad := ((mem_upperTriangularSymplecticMonoid_of_isProper_iff hprop).mp
    (mem_upperTriangularSymplecticRank_iff.mp hf).1).1
  exact hdad.rev_notMem hx

/-- If `f ∈ \mathbb{B}_{n,r}` (`1 ≤ n`, `r ≤ n`) has `x ∈ f.ran`, then `Fin.rev x ∉ f.ran`. -/
theorem rev_notMem_ran_of_mem_ran {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {f : RookMonoid (2 * n)} (hf : f ∈ upperTriangularSymplecticRank n r)
    {x : Fin (2 * n)} (hx : x ∈ f.ran) : Fin.rev x ∉ f.ran := by
  have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn hr hf
  have hrad := ((mem_upperTriangularSymplecticMonoid_of_isProper_iff hprop).mp
    (mem_upperTriangularSymplecticRank_iff.mp hf).1).2.1
  exact hrad.rev_notMem hx

/-! ### 2. The `X_{n,r}`, `Z_{n,r}`, and `Y_{n,r}` partitions -/

/-- `X_{n,r} = {f ∈ \mathbb{B}_{n,r} | 0 ∉ R(f)}` (`l.902`). -/
def xRank {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦ (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran

/-- Definitional characterization of `xRank`. -/
theorem xRank_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    xRank hn r =
      (upperTriangularSymplecticRank n r).filter fun f ↦ (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran :=
  rfl

/-- Membership characterization for `xRank`. -/
@[simp, grind =]
theorem mem_xRank_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ xRank hn r ↔
      f ∈ upperTriangularSymplecticRank n r ∧ (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran := by
  simp [xRank_def]

/-- `X_{n,r}^1 = {f ∈ \mathbb{B}_{n,r} | 0 ∉ R(f) ∧ Fin.rev 0 ∉ D(f)}` (`l.705, 922`). -/
def xRank1 {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦
    (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom

/-- Definitional characterization of `xRank1`. -/
theorem xRank1_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    xRank1 hn r = (upperTriangularSymplecticRank n r).filter fun f ↦
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom :=
  rfl

/-- Membership characterization for `xRank1`. -/
@[simp, grind =]
theorem mem_xRank1_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ xRank1 hn r ↔ f ∈ upperTriangularSymplecticRank n r ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := by
  simp [xRank1_def]

/-- `Z_{n,r} = X_{n,r}^2 = {f ∈ \mathbb{B}_{n,r} | 0 ∉ R(f) ∧ ∃ j ∉ {0, Fin.rev 0}, f(rev 0) = j}`
(`l.784, 923`). -/
def zRank {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦
    (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
      ∃ j : Fin (2 * n), j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
        f.apply (Fin.rev ⟨0, by omega⟩) = some j

/-- Definitional characterization of `zRank`. -/
theorem zRank_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    zRank hn r = (upperTriangularSymplecticRank n r).filter fun f ↦
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
        ∃ j : Fin (2 * n), j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
          f.apply (Fin.rev ⟨0, by omega⟩) = some j :=
  rfl

/-- Membership characterization for `zRank`. -/
@[simp, grind =]
theorem mem_zRank_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ zRank hn r ↔ f ∈ upperTriangularSymplecticRank n r ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
      ∃ j : Fin (2 * n), j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
        f.apply (Fin.rev ⟨0, by omega⟩) = some j := by
  simp [zRank_def]

/-- `X_{n,r}^3 = {f ∈ \mathbb{B}_{n,r} | 0 ∉ R(f) ∧ f(rev 0) = rev 0}` (`l.924`). -/
def xRank3 {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦
    (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
      f.apply (Fin.rev ⟨0, by omega⟩) = some (Fin.rev ⟨0, by omega⟩)

/-- Definitional characterization of `xRank3`. -/
theorem xRank3_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    xRank3 hn r = (upperTriangularSymplecticRank n r).filter fun f ↦
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
        f.apply (Fin.rev ⟨0, by omega⟩) = some (Fin.rev ⟨0, by omega⟩) :=
  rfl

/-- Membership characterization for `xRank3`. -/
@[simp, grind =]
theorem mem_xRank3_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ xRank3 hn r ↔ f ∈ upperTriangularSymplecticRank n r ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
      f.apply (Fin.rev ⟨0, by omega⟩) = some (Fin.rev ⟨0, by omega⟩) := by
  simp [xRank3_def]

/-- `Y_{n,r} = {f ∈ \mathbb{B}_{n,r} | 0 ∈ R(f)}` (`l.903`). -/
def yRank {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦ (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran

/-- Definitional characterization of `yRank`. -/
theorem yRank_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    yRank hn r =
      (upperTriangularSymplecticRank n r).filter fun f ↦ (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran :=
  rfl

/-- Membership characterization for `yRank`. -/
@[simp, grind =]
theorem mem_yRank_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ yRank hn r ↔
      f ∈ upperTriangularSymplecticRank n r ∧ (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran := by
  simp [yRank_def]

/-- `Y_{n,r}^1 = {f ∈ \mathbb{B}_{n,r} | f(0) = 0}` (`l.989`). -/
def yRank1 {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦
    f.apply (⟨0, by omega⟩ : Fin (2 * n)) = some ⟨0, by omega⟩

/-- Definitional characterization of `yRank1`. -/
theorem yRank1_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    yRank1 hn r = (upperTriangularSymplecticRank n r).filter fun f ↦
      f.apply (⟨0, by omega⟩ : Fin (2 * n)) = some ⟨0, by omega⟩ :=
  rfl

/-- Membership characterization for `yRank1`. -/
@[simp, grind =]
theorem mem_yRank1_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ yRank1 hn r ↔ f ∈ upperTriangularSymplecticRank n r ∧
      f.apply (⟨0, by omega⟩ : Fin (2 * n)) = some ⟨0, by omega⟩ := by
  simp [yRank1_def]

/-- `Y_{n,r}^2 = {f ∈ \mathbb{B}_{n,r} | (∃ i ∉ {0, rev 0}, f(i) = 0) ∧ rev 0 ∉ D(f)}`
(`l.990`). -/
def yRank2 {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦
    (∃ i : Fin (2 * n), i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
        f.apply i = some ⟨0, by omega⟩) ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom

/-- Definitional characterization of `yRank2`. -/
theorem yRank2_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    yRank2 hn r = (upperTriangularSymplecticRank n r).filter fun f ↦
      (∃ i : Fin (2 * n), i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
          f.apply i = some ⟨0, by omega⟩) ∧
        Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom :=
  rfl

/-- Membership characterization for `yRank2`. -/
@[simp, grind =]
theorem mem_yRank2_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ yRank2 hn r ↔ f ∈ upperTriangularSymplecticRank n r ∧
      (∃ i : Fin (2 * n), i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
        f.apply i = some ⟨0, by omega⟩) ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := by
  simp [yRank2_def]

/-- `Y_{n,r}^3 = {f ∈ \mathbb{B}_{n,r} | f(rev 0) = 0}` (`l.991`). -/
def yRank3 {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦
    f.apply (Fin.rev ⟨0, by omega⟩) = some ⟨0, by omega⟩

/-- Definitional characterization of `yRank3`. -/
theorem yRank3_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    yRank3 hn r = (upperTriangularSymplecticRank n r).filter fun f ↦
      f.apply (Fin.rev ⟨0, by omega⟩) = some ⟨0, by omega⟩ :=
  rfl

/-- Membership characterization for `yRank3`. -/
@[simp, grind =]
theorem mem_yRank3_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ yRank3 hn r ↔ f ∈ upperTriangularSymplecticRank n r ∧
      f.apply (Fin.rev ⟨0, by omega⟩) = some ⟨0, by omega⟩ := by
  simp [yRank3_def]

/-- `Y_{n,r}^4 = {f ∈ \mathbb{B}_{n,r} | ∃ i j ∉ {0, rev 0}, f(i) = 0 ∧ f(rev 0) = j}`
(`l.992`). -/
def yRank4 {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticRank n r).filter fun f ↦
    ∃ i j : Fin (2 * n), i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
      j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
      f.apply i = some ⟨0, by omega⟩ ∧ f.apply (Fin.rev ⟨0, by omega⟩) = some j

/-- Definitional characterization of `yRank4`. -/
theorem yRank4_def {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    yRank4 hn r = (upperTriangularSymplecticRank n r).filter fun f ↦
      ∃ i j : Fin (2 * n), i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
        j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
        f.apply i = some ⟨0, by omega⟩ ∧ f.apply (Fin.rev ⟨0, by omega⟩) = some j :=
  rfl

/-- Membership characterization for `yRank4`. -/
@[simp, grind =]
theorem mem_yRank4_iff {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)} :
    f ∈ yRank4 hn r ↔ f ∈ upperTriangularSymplecticRank n r ∧
      ∃ i j : Fin (2 * n), i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
        j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
        f.apply i = some ⟨0, by omega⟩ ∧ f.apply (Fin.rev ⟨0, by omega⟩) = some j := by
  simp [yRank4_def]

/-! ### 3. Disjoint cardinality splits for `\mathbb{B}_{n,r}`, `X_{n,r}`, and `Y_{n,r}` -/

/-- Cardinality split `|\mathbb{B}_{n,r}| = |X_{n,r}| + |Y_{n,r}|`. -/
theorem card_upperTriangularSymplecticRank_eq_xRank_add_yRank {n r : ℕ} (hn : 1 ≤ n) :
    (upperTriangularSymplecticRank n r).card = (xRank hn r).card + (yRank hn r).card := by
  have hun : upperTriangularSymplecticRank n r = xRank hn r ∪ yRank hn r := by
    ext f; simp only [Finset.mem_union, mem_xRank_iff, mem_yRank_iff]; tauto
  have hdisj : Disjoint (xRank hn r) (yRank hn r) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact (mem_xRank_iff hn).mp h1 |>.2 ((mem_yRank_iff hn).mp h2).2
  rw [hun, Finset.card_union_of_disjoint hdisj]

/-- Cardinality split `|X_{n,r}| = |X_{n,r}^1| + |Z_{n,r}| + |X_{n,r}^3|`. -/
theorem card_xRank_eq {n r : ℕ} (hn : 1 ≤ n) :
    (xRank hn r).card = (xRank1 hn r).card + (zRank hn r).card + (xRank3 hn r).card := by
  have hun : xRank hn r = xRank1 hn r ∪ zRank hn r ∪ xRank3 hn r := by
    ext f
    simp only [Finset.mem_union, mem_xRank_iff, mem_xRank1_iff, mem_zRank_iff, mem_xRank3_iff]
    constructor
    · rintro ⟨hf, h0r⟩
      by_cases hld : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom
      · rcases RookMonoid.mem_dom_iff.mp hld with ⟨j, hj⟩
        have hj0 : j ≠ ⟨0, by omega⟩ := fun hc ↦ h0r (RookMonoid.mem_ran_iff.mpr ⟨_, hc ▸ hj⟩)
        by_cases hjlast : j = Fin.rev ⟨0, by omega⟩
        · exact Or.inr ⟨hf, h0r, hjlast ▸ hj⟩
        · exact Or.inl (Or.inr ⟨hf, h0r, ⟨j, hj0, hjlast, hj⟩⟩)
      · exact Or.inl (Or.inl ⟨hf, h0r, hld⟩)
    · rintro ((⟨hf, h0r, _⟩ | ⟨hf, h0r, _⟩) | ⟨hf, h0r, _⟩) <;> exact ⟨hf, h0r⟩
  have hd12 : Disjoint (xRank1 hn r) (zRank hn r) := by
    rw [Finset.disjoint_left]
    rintro f h1 h2
    obtain ⟨_, _, hnd⟩ := (mem_xRank1_iff hn).mp h1
    obtain ⟨_, _, j, _, _, hj⟩ := (mem_zRank_iff hn).mp h2
    exact hnd (RookMonoid.mem_dom_iff.mpr ⟨j, hj⟩)
  have hd123 : Disjoint (xRank1 hn r ∪ zRank hn r) (xRank3 hn r) := by
    rw [Finset.disjoint_left]
    rintro f h12 h3
    obtain ⟨_, _, hlast⟩ := (mem_xRank3_iff hn).mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact ((mem_xRank1_iff hn).mp h1).2.2 (RookMonoid.mem_dom_iff.mpr ⟨_, hlast⟩)
    · obtain ⟨_, _, j, _, hjne, hj⟩ := (mem_zRank_iff hn).mp h2
      rw [hlast, Option.some.injEq] at hj
      exact hjne hj.symm
  rw [hun, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]

/-- Cardinality split `|Y_{n,r}| = |Y_{n,r}^1| + |Y_{n,r}^2| + |Y_{n,r}^3| + |Y_{n,r}^4|`
when `r ≤ n`. -/
theorem card_yRank_eq {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (yRank hn r).card =
      (yRank1 hn r).card + (yRank2 hn r).card + (yRank3 hn r).card + (yRank4 hn r).card := by
  have hun : yRank hn r = yRank1 hn r ∪ yRank2 hn r ∪ yRank3 hn r ∪ yRank4 hn r := by
    ext f
    simp only [Finset.mem_union, mem_yRank_iff, mem_yRank1_iff, mem_yRank2_iff, mem_yRank3_iff,
      mem_yRank4_iff]
    constructor
    · rintro ⟨hf, h0r⟩
      rcases RookMonoid.mem_ran_iff.mp h0r with ⟨i, hi⟩
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hf, hi0 ▸ hi⟩))
      · by_cases hilast : i = Fin.rev ⟨0, by omega⟩
        · exact Or.inl (Or.inr ⟨hf, hilast ▸ hi⟩)
        · by_cases hld : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom
          · rcases RookMonoid.mem_dom_iff.mp hld with ⟨j, hj⟩
            have hj0 : j ≠ ⟨0, by omega⟩ := fun hc ↦ hilast (RookMonoid.apply_inj hi (hc ▸ hj))
            have hjlast : j ≠ Fin.rev ⟨0, by omega⟩ := fun hc ↦
              rev_notMem_ran_of_mem_ran hn hr hf h0r (RookMonoid.mem_ran_iff.mpr ⟨_, hc ▸ hj⟩)
            exact Or.inr ⟨hf, i, j, hi0, hilast, hj0, hjlast, hi, hj⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hf, ⟨i, hi0, hilast, hi⟩, hld⟩))
    · rintro (((⟨hf, h0⟩ | ⟨hf, ⟨i, _, _, hi⟩, _⟩) | ⟨hf, hl⟩) |
          ⟨hf, i, _, _, _, _, _, hi, _⟩)
      · exact ⟨hf, RookMonoid.mem_ran_iff.mpr ⟨_, h0⟩⟩
      · exact ⟨hf, RookMonoid.mem_ran_iff.mpr ⟨i, hi⟩⟩
      · exact ⟨hf, RookMonoid.mem_ran_iff.mpr ⟨_, hl⟩⟩
      · exact ⟨hf, RookMonoid.mem_ran_iff.mpr ⟨i, hi⟩⟩
  have h1_not_last : ∀ {f : RookMonoid (2 * n)},
      f ∈ yRank1 hn r → Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := by
    intro f h1
    obtain ⟨hf, h0⟩ := (mem_yRank1_iff hn).mp h1
    exact rev_notMem_dom_of_mem_dom hn hr hf (RookMonoid.mem_dom_iff.mpr ⟨_, h0⟩)
  have hd12 : Disjoint (yRank1 hn r) (yRank2 hn r) := by
    rw [Finset.disjoint_left]
    rintro f h1 h2
    obtain ⟨_, h0⟩ := (mem_yRank1_iff hn).mp h1
    obtain ⟨_, ⟨i, hi0, _, hi⟩, _⟩ := (mem_yRank2_iff hn).mp h2
    exact hi0 (RookMonoid.apply_inj hi h0)
  have hd123 : Disjoint (yRank1 hn r ∪ yRank2 hn r) (yRank3 hn r) := by
    rw [Finset.disjoint_left]
    rintro f h12 h3
    obtain ⟨_, hl⟩ := (mem_yRank3_iff hn).mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact h1_not_last h1 (RookMonoid.mem_dom_iff.mpr ⟨_, hl⟩)
    · exact ((mem_yRank2_iff hn).mp h2).2.2 (RookMonoid.mem_dom_iff.mpr ⟨_, hl⟩)
  have hd1234 : Disjoint (yRank1 hn r ∪ yRank2 hn r ∪ yRank3 hn r) (yRank4 hn r) := by
    rw [Finset.disjoint_left]
    rintro f h123 h4
    obtain ⟨_, _, j, _, _, hj0, _, _, hj⟩ := (mem_yRank4_iff hn).mp h4
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact h1_not_last h1 (RookMonoid.mem_dom_iff.mpr ⟨j, hj⟩)
      · exact ((mem_yRank2_iff hn).mp h2).2.2 (RookMonoid.mem_dom_iff.mpr ⟨j, hj⟩)
    · obtain ⟨_, hl⟩ := (mem_yRank3_iff hn).mp h3
      rw [hj, Option.some.injEq] at hl
      exact hj0 hl
  rw [hun, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]

/-! ### 4. Bijections and cardinalities for `X_{n,r}` -/

/-! #### 4a. Bijection `X_{n,r}^1 ≃ \mathbb{B}_{n-1, r}` -/

private theorem mem_xRank1_interior_lifts {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)}
    (hf : f ∈ xRank1 hn r) :
    (restrictInterior hn f).dom = tauMap hn f.dom ∧
      (restrictInterior hn f).ran = tauMap hn f.ran ∧
      tauLift hn (restrictInterior hn f).dom = f.dom ∧
      tauLift hn (restrictInterior hn f).ran = f.ran ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran := by
  obtain ⟨hfr, h0r, hlastd⟩ := (mem_xRank1_iff hn).mp hf
  have hmem := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
  have hut := (mem_upperTriangularSymplecticMonoid_iff.mp hmem).2
  have h0d : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := fun h ↦
    h0r (hut.zero_mem_ran_of_mem_dom (by omega) h)
  have hlastr : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran := fun h ↦
    hlastd (hut.rev_zero_mem_dom_of_mem_ran (by omega) h)
  have hdom : (restrictInterior hn f).dom = tauMap hn f.dom := by
    ext x
    rw [mem_dom_restrictInterior_iff hn hut, mem_tauMap]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun heq ↦ h0r (RookMonoid.mem_ran_iff.mpr ⟨_, heq⟩)⟩⟩
  have hran : (restrictInterior hn f).ran = tauMap hn f.ran := by
    ext y
    rw [mem_ran_restrictInterior_iff hn hut, mem_tauMap]
    exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun heq ↦ hlastd (RookMonoid.mem_dom_iff.mpr ⟨_, heq⟩)⟩⟩
  exact ⟨hdom, hran, hdom ▸ tauLift_tauMap_of_subset hn h0d hlastd,
    hran ▸ tauLift_tauMap_of_subset hn h0r hlastr, h0d, hlastr⟩

/-- Equivalence `X_{n,r}^1 ≃ \mathbb{B}_{n-1, r}` for `1 ≤ n` and `r ≤ n - 1`. -/
def xRank1Equiv {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n - 1) :
    xRank1 hn r ≃ upperTriangularSymplecticRank (n - 1) r where
  toFun f := ⟨restrictInterior hn f.1, by
    obtain ⟨_, _, hDl, hRl, h0d, hlastr⟩ := mem_xRank1_interior_lifts hn f.2
    obtain ⟨hfr, h0r, hlastd⟩ := (mem_xRank1_iff hn).mp f.2
    have hm := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
    have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
    have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn (by omega) hfr
    exact restrictInterior_mem_rank_of_lifts hn (mem_upperTriangularSymplecticMonoid_iff.mp hm).2
      hprop (mem_upperTriangularSymplecticMonoid_iff.mp hm).1 Finset.Subset.rfl Finset.Subset.rfl
      hcard hDl hRl h0d hlastd h0r hlastr⟩
  invFun g := ⟨embedInterior hn g.1, by
    have hD_adm := isProperAdmissible_tauLift_dom_of_le hn hr g.2
    have hR_adm := isProperAdmissible_tauLift_ran_of_le hn hr g.2
    have hut : g.1.IsUpperTriangular :=
      (mem_upperTriangularSymplecticMonoid_iff.mp
        (mem_upperTriangularSymplecticRank_iff.mp g.2).1).2
    have hcard : (embedInterior hn g.1).dom.card = r := by
      rw [dom_embedInterior, card_tauLift]
      exact (mem_upperTriangularSymplecticRank_iff.mp g.2).2
    have hmem : embedInterior hn g.1 ∈ upperTriangularSymplecticRank n r :=
      mem_upperTriangularSymplecticRank_of_boundary
        ((isUpperTriangular_embedInterior_iff hn g.1).mpr hut)
        (by simpa [dom_embedInterior] using hD_adm)
        (by simpa [ran_embedInterior] using hR_adm) hcard
    rw [mem_xRank1_iff]
    refine ⟨hmem, ?_, ?_⟩
    · rw [ran_embedInterior]; exact zero_notMem_tauLift hn g.1.ran
    · rw [dom_embedInterior]; exact rev_zero_notMem_tauLift hn g.1.dom⟩
  left_inv f := by
    obtain ⟨_, _, _, _, h0d, hlastr⟩ := mem_xRank1_interior_lifts hn f.2
    obtain ⟨_, h0r, hlastd⟩ := (mem_xRank1_iff hn).mp f.2
    apply Subtype.ext
    apply RookMonoid.ext
    intro col
    by_cases hc0 : col = ⟨0, by omega⟩
    · subst hc0
      rw [apply_embedInterior_zero]
      exact (RookMonoid.apply_eq_none_iff_notMem_dom.mpr h0d).symm
    · by_cases hclast : col = Fin.rev ⟨0, by omega⟩
      · subst hclast
        rw [apply_embedInterior_rev_zero]
        exact (RookMonoid.apply_eq_none_iff_notMem_dom.mpr hlastd).symm
      · exact apply_embedInterior_restrictInterior_eq hn f.1 col hc0 hclast fun row hrow ↦
          ⟨fun h ↦ h0r (RookMonoid.mem_ran_iff.mpr ⟨col, h ▸ hrow⟩),
           fun h ↦ hlastr (RookMonoid.mem_ran_iff.mpr ⟨col, h ▸ hrow⟩)⟩
  right_inv g := Subtype.ext (restrictInterior_embedInterior hn g.1)

/-- Vanishing of `X_{n, n}^1` for `1 ≤ n` (`l.715, 735`). -/
theorem xRank1_eq_empty_self {n : ℕ} (hn : 1 ≤ n) : xRank1 hn n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨_, _, _, _, h0d, _⟩ := mem_xRank1_interior_lifts hn hf
  obtain ⟨hfr, _, hlastd⟩ := (mem_xRank1_iff hn).mp hf
  have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have he : f.dom = ∅ := by
      ext j; fin_cases j
      · exact iff_of_false h0d (Finset.notMem_empty _)
      · exact iff_of_false hlastd (Finset.notMem_empty _)
    rw [he, Finset.card_empty] at hcard; omega
  · have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn le_rfl hfr
    have hdad := ((mem_upperTriangularSymplecticMonoid_of_isProper_iff hprop).mp
      (mem_upperTriangularSymplecticRank_iff.mp hfr).1).1
    have hmap := (isProperAdmissible_tauMap_of_avoid hn2 hdad h0d hlastd).1
    have hle := card_le_half_of_isProperAdmissible (even_two_mul (n - 1)) hmap
    have heq : (tauMap hn f.dom).card = f.dom.card := by
      rw [← card_tauLift hn, tauLift_tauMap_of_subset hn h0d hlastd]
    omega

/-- Counterexample witnessing why `\label{lemma-Xnr1}` requires `r ≤ n - 1` for a bijection
`X_{n,r}^1 ≃ \mathbb{B}_{n-1, r}`: at `n = 2, r = 2`, `X_{2,2}^1 = ∅` while
`\mathbb{B}_{1,2} = {1}` has cardinality `1`. -/
theorem xRank1_two_two_not_equiv :
    (xRank1 (by omega : 1 ≤ 2) 2).card = 0 ∧
      (upperTriangularSymplecticRank 1 2).card = 1 ∧
      IsEmpty (xRank1 (by omega : 1 ≤ 2) 2 ≃ upperTriangularSymplecticRank 1 2) := by
  have h0 : (xRank1 (by omega : 1 ≤ 2) 2).card = 0 := by
    rw [xRank1_eq_empty_self (by omega : 1 ≤ 2), Finset.card_empty]
  have h1 : (upperTriangularSymplecticRank 1 2).card = 1 :=
    card_upperTriangularSymplecticRank_two_mul 1
  refine ⟨h0, h1, ⟨fun e ↦ ?_⟩⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_coe, h0, h1] at hc
  omega

/-- Cardinality `|X_{n,r}^1| = b_{n-1, r}` for `1 ≤ n` and `r ≤ n`. -/
theorem card_xRank1 {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (xRank1 hn r).card = sympRankCount (n - 1) r := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [xRank1_eq_empty_self hn, Finset.card_empty, sympRankCount_eq_zero_of_lt (by omega)]
  · have hr1 : r ≤ n - 1 := by omega
    rw [← Fintype.card_coe (xRank1 hn r), Fintype.card_congr (xRank1Equiv hn hr1),
      Fintype.card_coe, sympRankCount_of_le hr1]

/-! #### 4b. Bijection `X_{n,r}^3 ≃ \mathbb{B}_{n-1, r-1}` -/

private theorem mem_xRank3_interior_lifts {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)}
    (hf : f ∈ xRank3 hn r) :
    (restrictInterior hn f).dom = tauMap hn (f.dom.erase (Fin.rev ⟨0, by omega⟩)) ∧
      (restrictInterior hn f).ran = tauMap hn (f.ran.erase (Fin.rev ⟨0, by omega⟩)) ∧
      tauLift hn (restrictInterior hn f).dom = f.dom.erase (Fin.rev ⟨0, by omega⟩) ∧
      tauLift hn (restrictInterior hn f).ran = f.ran.erase (Fin.rev ⟨0, by omega⟩) ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom.erase (Fin.rev ⟨0, by omega⟩) ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran.erase (Fin.rev ⟨0, by omega⟩) ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran := by
  obtain ⟨hfr, h0r, hlast⟩ := (mem_xRank3_iff hn).mp hf
  have hmem := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
  have hut := (mem_upperTriangularSymplecticMonoid_iff.mp hmem).2
  have h0d : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := fun h ↦
    h0r (hut.zero_mem_ran_of_mem_dom (by omega) h)
  have hlast_dom : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom :=
    RookMonoid.mem_dom_iff.mpr ⟨_, hlast⟩
  have hlast_ran : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran :=
    RookMonoid.mem_ran_iff.mpr ⟨_, hlast⟩
  have hdom : (restrictInterior hn f).dom =
      tauMap hn (f.dom.erase (Fin.rev ⟨0, by omega⟩)) := by
    ext x
    rw [mem_dom_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase]
    exact ⟨fun ⟨hxd, _⟩ ↦ ⟨interiorEmbed_ne_rev_zero hn x, hxd⟩,
      fun ⟨_, hxd⟩ ↦ ⟨hxd, fun heq ↦ h0r (RookMonoid.mem_ran_iff.mpr ⟨_, heq⟩)⟩⟩
  have hran : (restrictInterior hn f).ran =
      tauMap hn (f.ran.erase (Fin.rev ⟨0, by omega⟩)) := by
    ext y
    rw [mem_ran_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase]
    exact ⟨fun ⟨hyr, _⟩ ↦ ⟨interiorEmbed_ne_rev_zero hn y, hyr⟩,
      fun ⟨_, hyr⟩ ↦
        ⟨hyr, fun heq ↦ interiorEmbed_ne_rev_zero hn y (Option.some.inj (heq.symm.trans hlast))⟩⟩
  have h0de : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom.erase (Fin.rev ⟨0, by omega⟩) :=
    fun h ↦ h0d (Finset.mem_of_mem_erase h)
  have h0re : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran.erase (Fin.rev ⟨0, by omega⟩) :=
    fun h ↦ h0r (Finset.mem_of_mem_erase h)
  exact ⟨hdom, hran,
    hdom ▸ tauLift_tauMap_of_subset hn h0de (Finset.notMem_erase _ _),
    hran ▸ tauLift_tauMap_of_subset hn h0re (Finset.notMem_erase _ _),
    h0de, h0re, hlast_dom, hlast_ran⟩

/-- Equivalence `X_{n,r}^3 ≃ \mathbb{B}_{n-1, r-1}` for `1 ≤ n` and `1 ≤ r ≤ n`
(Section 3, lines 924, 931–945). -/
def xRank3Equiv {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    xRank3 hn r ≃ upperTriangularSymplecticRank (n - 1) (r - 1) where
  toFun f := ⟨restrictInterior hn f.1, by
    obtain ⟨_, _, hDl, hRl, h0de, h0re, hlastd, _⟩ := mem_xRank3_interior_lifts hn f.2
    obtain ⟨hfr, _, _⟩ := (mem_xRank3_iff hn).mp f.2
    have hm := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
    have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
    have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn hrn hfr
    have hcd : (f.1.dom.erase (Fin.rev ⟨0, by omega⟩)).card = r - 1 := by
      rw [Finset.card_erase_of_mem hlastd, hcard]
    exact restrictInterior_mem_rank_of_lifts hn (mem_upperTriangularSymplecticMonoid_iff.mp hm).2
      hprop (mem_upperTriangularSymplecticMonoid_iff.mp hm).1
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      hcd hDl hRl h0de (Finset.notMem_erase _ _) h0re (Finset.notMem_erase _ _)⟩
  invFun g :=
    let base := embedInterior hn g.1
    let row : Fin (2 * n) := Fin.rev ⟨0, by omega⟩
    let col : Fin (2 * n) := Fin.rev ⟨0, by omega⟩
    have hrow : row ∉ base.ran := by rw [ran_embedInterior]; exact rev_zero_notMem_tauLift hn _
    have hcol : col ∉ base.dom := by rw [dom_embedInterior]; exact rev_zero_notMem_tauLift hn _
    ⟨base.insertPair row col hrow hcol, by
      have hk : r - 1 ≤ n - 1 := by omega
      have hD_adm := isProperAdmissible_tauLift_dom_of_le hn hk g.2
      have hR_adm := isProperAdmissible_tauLift_ran_of_le hn hk g.2
      have hut : g.1.IsUpperTriangular :=
        (mem_upperTriangularSymplecticMonoid_iff.mp
          (mem_upperTriangularSymplecticRank_iff.mp g.2).1).2
      have hut' : (base.insertPair row col hrow hcol).IsUpperTriangular :=
        (isUpperTriangular_insertPair_iff base row col hrow hcol).mpr
          ⟨le_rfl, (isUpperTriangular_embedInterior_iff hn g.1).mpr hut⟩
      have hD' : IsProperAdmissible (base.insertPair row col hrow hcol).dom := by
        rw [dom_insertPair, dom_embedInterior]
        exact hD_adm.insert (even_two_mul n) (by rw [Fin.rev_rev]; exact zero_notMem_tauLift hn _)
      have hR' : IsProperAdmissible (base.insertPair row col hrow hcol).ran := by
        rw [ran_insertPair, ran_embedInterior]
        exact hR_adm.insert (even_two_mul n) (by rw [Fin.rev_rev]; exact zero_notMem_tauLift hn _)
      have hcard : (base.insertPair row col hrow hcol).dom.card = r := by
        rw [dom_insertPair, Finset.card_insert_of_notMem hcol, dom_embedInterior, card_tauLift,
          (mem_upperTriangularSymplecticRank_iff.mp g.2).2]
        omega
      have hmem := mem_upperTriangularSymplecticRank_of_boundary hut' hD' hR' hcard
      rw [mem_xRank3_iff]
      refine ⟨hmem, ?_, ?_⟩
      · rw [ran_insertPair, ran_embedInterior, Finset.mem_insert]
        rintro (h | h)
        · exact (rev_ne_self_of_even (even_two_mul n) (⟨0, by omega⟩ : Fin (2 * n))).symm h
        · exact zero_notMem_tauLift hn _ h
      · simp [row, col]⟩
  left_inv f := by
    obtain ⟨_, _, _, _, h0de, _, _, _⟩ := mem_xRank3_interior_lifts hn f.2
    obtain ⟨_, h0r, hlast⟩ := (mem_xRank3_iff hn).mp f.2
    have h0d : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.dom := fun h ↦
      h0de (Finset.mem_erase.mpr ⟨(rev_ne_self_of_even (even_two_mul n) _).symm, h⟩)
    apply Subtype.ext
    apply RookMonoid.ext
    intro col
    dsimp only
    rw [apply_insertPair]
    split_ifs with hcl
    · exact hcl ▸ hlast.symm
    · by_cases hc0 : col = ⟨0, by omega⟩
      · subst hc0
        rw [apply_embedInterior_zero]
        exact (RookMonoid.apply_eq_none_iff_notMem_dom.mpr h0d).symm
      · exact apply_embedInterior_restrictInterior_eq hn f.1 col hc0 hcl fun row hrow ↦
          ⟨fun h ↦ h0r (RookMonoid.mem_ran_iff.mpr ⟨col, h ▸ hrow⟩),
           fun h ↦ hcl (RookMonoid.apply_inj hrow (h ▸ hlast))⟩
  right_inv g := by
    ext1
    dsimp only
    rw [restrictInterior_insertPair hn _ _ _ _ _ (Or.inl (Or.inr rfl)),
      restrictInterior_embedInterior]

/-- Cardinality `|X_{n,r}^3| = b_{n-1, r-1}` (`0` at `r = 0`) for `1 ≤ n`, `r ≤ n`
(line 944). -/
theorem card_xRank3 {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (xRank3 hn r).card = if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0 := by
  split_ifs with hr1
  · rw [← Fintype.card_coe (xRank3 hn r), Fintype.card_congr (xRank3Equiv hn hr1 hr),
      Fintype.card_coe, sympRankCount_of_le (by omega)]
  · obtain rfl : r = 0 := by omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hfr, _, hlast⟩ := (mem_xRank3_iff hn).mp hf
    have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
    have hpos : 0 < f.dom.card := Finset.card_pos.mpr ⟨_, RookMonoid.mem_dom_iff.mpr ⟨_, hlast⟩⟩
    omega

/-! #### 4c. Bijection for `Z_{n,r}` and cardinality of `X_{n,r}` -/

/-- Available interior row choices `E(g)` (`F(g)` for `Y_{n,r}^4`) for
`g : RookMonoid (2 * (n - 1))` avoiding `0`, `Fin.rev 0`, `tauLift hn g.ran`, and its reflection
(`l.844, 1085`). -/
def zFiber {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun j ↦
    j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
      j ∉ tauLift hn g.ran ∧ Fin.rev j ∉ tauLift hn g.ran

/-- Definitional characterization of `zFiber`. -/
theorem zFiber_def {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) :
    zFiber hn g = Finset.univ.filter fun j ↦
      j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
        j ∉ tauLift hn g.ran ∧ Fin.rev j ∉ tauLift hn g.ran :=
  rfl

/-- Membership characterization for `zFiber`. -/
@[simp, grind =]
theorem mem_zFiber_iff {n : ℕ} (hn : 1 ≤ n) {g : RookMonoid (2 * (n - 1))} {j : Fin (2 * n)} :
    j ∈ zFiber hn g ↔
      j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
        j ∉ tauLift hn g.ran ∧ Fin.rev j ∉ tauLift hn g.ran := by
  simp [zFiber_def]

/-- Cardinality of `zFiber hn g` equals `2 * n - 2 - 2 * k` for any `g ∈ \mathbb{B}_{n-1, k}`
with `k ≤ n - 1` (`2 ≤ n`). -/
theorem card_zFiber_of_mem {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1)
    {g : RookMonoid (2 * (n - 1))} (hg : g ∈ upperTriangularSymplecticRank (n - 1) k) :
    (zFiber (by omega : 1 ≤ n) g).card = 2 * n - 2 - 2 * k := by
  have hprop := isProper_of_mem_upperTriangularSymplecticRank_le (by omega) hk hg
  have hg_ran : IsProperAdmissible g.ran := ((mem_upperTriangularSymplecticMonoid_of_isProper_iff
    hprop).mp (mem_upperTriangularSymplecticRank_iff.mp hg).1).2.1
  have hcard : g.ran.card = k := by
    rw [← RookMonoid.card_dom_eq_card_ran, (mem_upperTriangularSymplecticRank_iff.mp hg).2]
  rw [zFiber_def]
  exact card_interior_sdiff_tauLift hn hg_ran hcard

/-- Cardinality of `zFiber hn g` is `2 * n - 2 * r` when `2 ≤ n` and `g ∈ \mathbb{B}_{n-1, r-1}`
(`1 ≤ r ≤ n - 1`). -/
theorem card_zFiber {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    {g : RookMonoid (2 * (n - 1))} (hg : g ∈ upperTriangularSymplecticRank (n - 1) (r - 1)) :
    (zFiber (by omega : 1 ≤ n) g).card = 2 * n - 2 * r := by
  rw [card_zFiber_of_mem hn (by omega : r - 1 ≤ n - 1) hg]
  omega

private lemma subtype_heq_of_pred_eq {α : Type*} {P Q : α → Prop} (hPQ : P = Q)
    {a : {x // P x}} {b : {x // Q x}} (hab : a.1 = b.1) : HEq a b := by
  subst hPQ
  exact heq_of_eq (Subtype.ext hab)

private theorem mem_zRank_interior_lifts {n r : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)}
    (hf : f ∈ zRank hn r) :
    ∃ j : Fin (2 * n), j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
      f.apply (Fin.rev ⟨0, by omega⟩) = some j ∧
      (restrictInterior hn f).dom = tauMap hn (f.dom.erase (Fin.rev ⟨0, by omega⟩)) ∧
      (restrictInterior hn f).ran = tauMap hn (f.ran.erase j) ∧
      tauLift hn (restrictInterior hn f).dom = f.dom.erase (Fin.rev ⟨0, by omega⟩) ∧
      tauLift hn (restrictInterior hn f).ran = f.ran.erase j ∧
      j ∈ zFiber hn (restrictInterior hn f) ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran := by
  obtain ⟨hfr, h0r, j, hj0, hjlast, hj⟩ := (mem_zRank_iff hn).mp hf
  have hmem := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
  have hut := (mem_upperTriangularSymplecticMonoid_iff.mp hmem).2
  have h0d : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := fun h ↦
    h0r (hut.zero_mem_ran_of_mem_dom (by omega) h)
  have hlastd : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom :=
    RookMonoid.mem_dom_iff.mpr ⟨j, hj⟩
  have hlastr : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran := by
    intro h
    have heq := hut.apply_rev_zero_of_mem_ran (by omega) h
    rw [hj, Option.some.injEq] at heq
    exact hjlast heq
  have hdom : (restrictInterior hn f).dom =
      tauMap hn (f.dom.erase (Fin.rev ⟨0, by omega⟩)) := by
    ext x
    rw [mem_dom_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase]
    exact ⟨fun ⟨hxd, _⟩ ↦ ⟨interiorEmbed_ne_rev_zero hn x, hxd⟩,
      fun ⟨_, hxd⟩ ↦ ⟨hxd, fun heq ↦ h0r (RookMonoid.mem_ran_iff.mpr ⟨_, heq⟩)⟩⟩
  have hran : (restrictInterior hn f).ran = tauMap hn (f.ran.erase j) := by
    ext y
    rw [mem_ran_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase]
    exact ⟨fun ⟨hyr, hne⟩ ↦ ⟨fun hy ↦ hne (hy ▸ hj), hyr⟩,
      fun ⟨hne, hyr⟩ ↦ ⟨hyr, fun heq ↦ hne (Option.some.inj (hj.symm.trans heq)).symm⟩⟩
  have h0de : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom.erase (Fin.rev ⟨0, by omega⟩) :=
    fun h ↦ h0d (Finset.mem_of_mem_erase h)
  have h0re : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran.erase j :=
    fun h ↦ h0r (Finset.mem_of_mem_erase h)
  have hlastre : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran.erase j :=
    fun h ↦ hlastr (Finset.mem_of_mem_erase h)
  have hD_lift : tauLift hn (restrictInterior hn f).dom = f.dom.erase (Fin.rev ⟨0, by omega⟩) :=
    hdom ▸ tauLift_tauMap_of_subset hn h0de (Finset.notMem_erase _ _)
  have hR_lift : tauLift hn (restrictInterior hn f).ran = f.ran.erase j :=
    hran ▸ tauLift_tauMap_of_subset hn h0re hlastre
  have hj_z : j ∈ zFiber hn (restrictInterior hn f) := by
    rw [mem_zFiber_iff, hR_lift]
    refine ⟨hj0, hjlast, Finset.notMem_erase _ _, fun hrev ↦ ?_⟩
    have hj_ran : j ∈ f.ran := RookMonoid.mem_ran_iff.mpr ⟨_, hj⟩
    have hrev_ran : Fin.rev j ∈ f.ran := Finset.mem_of_mem_erase hrev
    have hle_n : r ≤ n := by
      have hprop : f.IsProper := by
        rw [RookMonoid.isProper_iff]
        intro hu
        have h1 : f = 1 :=
          RookMonoid.eq_one_of_isUpperTriangular_of_isFull hut (RookMonoid.isFull_iff.mpr hu)
        rw [h1, RookMonoid.apply_one, Option.some.injEq] at hj
        exact hjlast hj.symm
      exact (mem_upperTriangularSymplecticRank_iff.mp hfr).2 ▸
        RookMonoid.card_dom_le_of_isProper_of_isSymplectic hprop
          (mem_upperTriangularSymplecticMonoid_iff.mp hmem).1
    exact rev_notMem_ran_of_mem_ran hn hle_n hfr hj_ran hrev_ran
  exact ⟨j, hj0, hjlast, hj, hdom, hran, hD_lift, hR_lift, hj_z, hlastd, hlastr⟩

/-- Equivalence `Z_{n,r} ≃ Σ g : \mathbb{B}_{n-1, r-1}, zFiber hn g` for `2 ≤ n` and
`1 ≤ r ≤ n - 1`. -/
def zRankEquiv {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    zRank (by omega : 1 ≤ n) r ≃
      Σ g : upperTriangularSymplecticRank (n - 1) (r - 1), zFiber (by omega : 1 ≤ n) g.1 where
  toFun f :=
    have hn1 : 1 ≤ n := by omega
    let g := restrictInterior hn1 f.1
    let hg : g ∈ upperTriangularSymplecticRank (n - 1) (r - 1) := by
      rcases mem_zRank_interior_lifts hn1 f.2 with ⟨_, _, _, _, _, _, hDl, hRl, _, hlastd, hlastr⟩
      obtain ⟨hfr, h0r, _⟩ := (mem_zRank_iff hn1).mp f.2
      have hm := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
      have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
      have h0d : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.dom := fun h ↦
        h0r ((mem_upperTriangularSymplecticMonoid_iff.mp hm).2.zero_mem_ran_of_mem_dom (by omega) h)
      have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn1 (by omega) hfr
      exact restrictInterior_mem_rank_of_lifts hn1 (mem_upperTriangularSymplecticMonoid_iff.mp hm).2
        hprop (mem_upperTriangularSymplecticMonoid_iff.mp hm).1
        (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        (by rw [Finset.card_erase_of_mem hlastd, hcard])
        hDl hRl (fun h ↦ h0d (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
        (fun h ↦ h0r (Finset.mem_of_mem_erase h)) (fun h ↦ hlastr (Finset.mem_of_mem_erase h))
    ⟨⟨g, hg⟩,
      ⟨(f.1.apply (Fin.rev ⟨0, by omega⟩)).get (by
        rcases mem_zRank_interior_lifts hn1 f.2 with ⟨j, _, _, hj, _⟩
        simp [hj]),
      by
        rcases mem_zRank_interior_lifts hn1 f.2 with ⟨j, _, _, hj, _, _, _, _, hjz, _⟩
        have hget : (f.1.apply (Fin.rev ⟨0, by omega⟩)).get (by simp [hj]) = j := by simp [hj]
        exact hget ▸ hjz⟩⟩
  invFun p :=
    let hn1 : 1 ≤ n := by omega
    let g := p.1.1
    let j := p.2.1
    let hj := (mem_zFiber_iff hn1).mp p.2.2
    let base := embedInterior hn1 g
    let hrow : j ∉ base.ran := by rw [ran_embedInterior]; exact hj.2.2.1
    let hcol : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ base.dom := by
      rw [dom_embedInterior]; exact rev_zero_notMem_tauLift hn1 _
    ⟨base.insertPair j (Fin.rev ⟨0, by omega⟩) hrow hcol, by
      have hk : r - 1 ≤ n - 1 := by omega
      have hD_adm := isProperAdmissible_tauLift_dom_of_le hn1 hk p.1.2
      have hR_adm := isProperAdmissible_tauLift_ran_of_le hn1 hk p.1.2
      have hut : g.IsUpperTriangular :=
        (mem_upperTriangularSymplecticMonoid_iff.mp
          (mem_upperTriangularSymplecticRank_iff.mp p.1.2).1).2
      have hle_last : j ≤ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) := by
        change j.1 ≤ (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))).1
        have := j.isLt
        simp only [Fin.val_rev]
        omega
      have hut' : (base.insertPair j (Fin.rev ⟨0, by omega⟩) hrow hcol).IsUpperTriangular :=
        (isUpperTriangular_insertPair_iff base j (Fin.rev ⟨0, by omega⟩) hrow hcol).mpr
          ⟨hle_last, (isUpperTriangular_embedInterior_iff hn1 g).mpr hut⟩
      have hD' : IsProperAdmissible (base.insertPair j (Fin.rev ⟨0, by omega⟩) hrow hcol).dom := by
        rw [dom_insertPair, dom_embedInterior]
        exact hD_adm.insert (even_two_mul n)
          (by rw [Fin.rev_rev]; exact zero_notMem_tauLift hn1 _)
      have hR' : IsProperAdmissible (base.insertPair j (Fin.rev ⟨0, by omega⟩) hrow hcol).ran := by
        rw [ran_insertPair, ran_embedInterior]
        exact hR_adm.insert (even_two_mul n) hj.2.2.2
      have hcard : (base.insertPair j (Fin.rev ⟨0, by omega⟩) hrow hcol).dom.card = r := by
        rw [dom_insertPair, Finset.card_insert_of_notMem hcol, dom_embedInterior, card_tauLift,
          (mem_upperTriangularSymplecticRank_iff.mp p.1.2).2]
        omega
      have hmem := mem_upperTriangularSymplecticRank_of_boundary hut' hD' hR' hcard
      rw [mem_zRank_iff]
      refine ⟨hmem, ?_, ⟨j, hj.1, hj.2.1, by simp⟩⟩
      rw [ran_insertPair, ran_embedInterior, Finset.mem_insert]
      rintro (h0 | h0)
      · exact hj.1 h0.symm
      · exact zero_notMem_tauLift hn1 _ h0⟩
  left_inv f := by
    have hn1 : 1 ≤ n := by omega
    rcases mem_zRank_interior_lifts hn1 f.2 with ⟨j, _, hjlast, hj, _⟩
    obtain ⟨hfr, h0r, _⟩ := (mem_zRank_iff hn1).mp f.2
    have hmem := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
    have hut := (mem_upperTriangularSymplecticMonoid_iff.mp hmem).2
    have h0d : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.dom := fun h ↦
      h0r (hut.zero_mem_ran_of_mem_dom (by omega) h)
    have hget : (f.1.apply (Fin.rev ⟨0, by omega⟩)).get (by simp [hj]) = j := by simp [hj]
    apply Subtype.ext
    apply RookMonoid.ext
    intro col
    dsimp only
    rw [apply_insertPair, hget]
    split_ifs with hcol
    · exact hcol ▸ hj.symm
    · by_cases hc0 : col = ⟨0, by omega⟩
      · subst hc0
        rw [apply_embedInterior_zero]
        exact (RookMonoid.apply_eq_none_iff_notMem_dom.mpr h0d).symm
      · exact apply_embedInterior_restrictInterior_eq hn1 f.1 col hc0 hcol fun row hrow ↦
          ⟨fun h ↦ h0r (RookMonoid.mem_ran_iff.mpr ⟨col, h ▸ hrow⟩), fun h ↦ hjlast
            (Option.some.inj (hj.symm.trans (hut.apply_rev_zero_of_mem_ran (by omega)
              (RookMonoid.mem_ran_iff.mpr ⟨col, h ▸ hrow⟩))))⟩
  right_inv p := by
    have hn1 : 1 ≤ n := by omega
    rcases p with ⟨⟨g, hg⟩, ⟨j, hj⟩⟩
    have hg_eq : restrictInterior hn1 ((embedInterior hn1 g).insertPair j (Fin.rev ⟨0, by omega⟩)
        (by rw [ran_embedInterior]; exact ((mem_zFiber_iff hn1).mp hj).2.2.1)
        (by rw [dom_embedInterior]; exact rev_zero_notMem_tauLift hn1 _)) = g := by
      rw [restrictInterior_insertPair hn1 _ _ _ _ _ (Or.inr (Or.inr rfl)),
        restrictInterior_embedInterior]
    refine Sigma.ext (Subtype.ext hg_eq) ?_
    refine subtype_heq_of_pred_eq (congrArg (fun g' x ↦ x ∈ zFiber hn1 g') hg_eq) ?_
    dsimp only
    simp only [apply_insertPair, ↓reduceIte, Option.get_some]

/-- Vanishing of `Z_{n, n}` for `1 ≤ n` (`l.806`). -/
theorem zRank_eq_empty_self {n : ℕ} (hn : 1 ≤ n) : zRank hn n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rcases mem_zRank_interior_lifts hn hf with ⟨j, hj0, hjlast, _, _, _, _, _, _, _, hlastr⟩
  obtain ⟨hfr, h0r, _⟩ := (mem_zRank_iff hn).mp hf
  have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hpos0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    have hpos1 : j.1 + 1 < 2 * 1 := by
      by_contra hge
      have hjt := j.isLt
      exact hjlast (Fin.ext (by simp only [Fin.val_rev]; omega))
    omega
  · have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn le_rfl hfr
    have hrad := ((mem_upperTriangularSymplecticMonoid_of_isProper_iff hprop).mp
      (mem_upperTriangularSymplecticRank_iff.mp hfr).1).2.1
    have hmap := (isProperAdmissible_tauMap_of_avoid hn2 hrad h0r hlastr).1
    have hle := card_le_half_of_isProperAdmissible (even_two_mul (n - 1)) hmap
    have heq : (tauMap hn f.ran).card = f.ran.card := by
      rw [← card_tauLift hn, tauLift_tauMap_of_subset hn h0r hlastr]
    rw [← RookMonoid.card_dom_eq_card_ran, hcard] at heq
    omega

/-- Vanishing of `Z_{n, 0}` for `1 ≤ n` (`l.805`). -/
theorem zRank_zero {n : ℕ} (hn : 1 ≤ n) : zRank hn 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rcases mem_zRank_interior_lifts hn hf with ⟨_, _, _, _, _, _, _, _, _, hlastd, _⟩
  have hcard := (mem_upperTriangularSymplecticRank_iff.mp ((mem_zRank_iff hn).mp hf).1).2
  have hpos : 0 < f.dom.card := Finset.card_pos.mpr ⟨_, hlastd⟩
  omega

/-- Cardinality `|Z_{n,r}| = (2n - 2r) b_{n-1, r-1}`. -/
theorem card_zRank {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (zRank hn r).card =
      (2 * n - 2 * r) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [zRank_zero hn]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    rcases Nat.eq_or_lt_of_le hr with rfl | hrn
    · simp [zRank_eq_empty_self hn]
    · have hn2 : 2 ≤ n := by omega
      have hrn1 : r ≤ n - 1 := by omega
      simp only [hr1, ↓reduceIte, sympRankCount_of_le (by omega : r - 1 ≤ n - 1)]
      rw [← Fintype.card_coe (zRank hn r), Fintype.card_congr (zRankEquiv hn2 hr1 hrn1),
        Fintype.card_sigma]
      have hsum :
          ∑ g : upperTriangularSymplecticRank (n - 1) (r - 1),
              Fintype.card (zFiber (by omega : 1 ≤ n) g.1) =
            ∑ _ : upperTriangularSymplecticRank (n - 1) (r - 1), (2 * n - 2 * r) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Fintype.card_coe, card_zFiber hn2 hr1 hrn1 g.2]
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

/-- Cardinality `|X_{n,r}| = b_{n-1, r} + (2n - 2r + 1) b_{n-1, r-1}` (`0` term at `r = 0`) for
`1 ≤ n` and `r ≤ n` (`\label{mainTheorem}` equation `(1)`, `l.948`). -/
theorem card_xRank_eq_rec {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (xRank hn r).card =
      sympRankCount (n - 1) r +
        (2 * n - 2 * r + 1) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) := by
  rw [card_xRank_eq hn, card_xRank1 hn hr, card_zRank hn hr, card_xRank3 hn hr]
  ring

end Papers.arxiv_2610_05396
