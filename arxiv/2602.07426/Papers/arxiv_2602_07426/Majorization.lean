module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Convex.StrictMajorization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Majorization, Strict Schur-Convexity, and Logarithmic Sum Inequalities

This module formalizes Section 4 (`\label{app:majorization}`) of Emily H. Dickey and Noah A.
Rosenberg, *"Maximally probable tree topologies with $r$-furcation"* (`arXiv:2602.07426`), on top
of `PaperLib.Analysis.Convex.Majorization` (`TauCeti.MajorizedBy`,
`TauCeti.WeaklySupermajorizedBy`), `PaperLib.Analysis.Convex.SchurConcave`
(`TauCeti.IsSchurConvexOn`, `TauCeti.IsSymmetricSet`, `TauCeti.IsPermInvariantOn`), and
`PaperLib.Analysis.Convex.StrictMajorization`, in Lean with standard axioms.

## Main declarations

- `IsStrictSchurConvexOn` (Definition 4): strict Schur-convexity on a subset of `Fin n → ℝ`.
- `majorizedBy_iff_decSort_sum_eq` (Definition 3): characterization of `TauCeti.MajorizedBy` via
  `k`-prefix sums of `TauCeti.decSort` and equal total sums.
- `strictSchurConvexOn_sum` (Proposition 5): separable sums of strictly convex functions are
  strictly Schur-convex on `{x : Fin n → ℝ | ∀ i, x i ∈ I}`.
- `ListWeakSupermajorizedBy`, `listWeakSupermajorizedBy_iff_weaklySupermajorizedBy` (Definition 6):
  list-based weak supermajorization `x ≺^w y` bridged to `TauCeti.WeaklySupermajorizedBy`.
- `strictMonoOn_iff_le_ne`, `strictAntiOn_iff_le_ne`, `strictAntiOn_iff_neg_strictMonoOn`
  (Definition 7): coordinatewise strict monotonicity/antitonicity on `Fin n → ℝ`.
- `lt_of_weaklySupermajorizedBy_of_strictAntiOn_of_isStrictSchurConvexOn`,
  `weaklySupermajorizedBy_lt_iff_strictAntiOn_and_isStrictSchurConvexOn` (Lemma 8): weak
  supermajorization transfer and characterization for strictly decreasing, strictly Schur-convex
  functions on convex symmetric sets.
- `sum_log_lt_of_weaklySupermajorizedBy`, `list_sum_log_lt_of_listWeakSupermajorizedBy`,
  `sum_log_sub_one_lt_of_listWeakSupermajorizedBy` (Lemma 9): strict logarithmic sum inequality for
  positive vectors and internal node leaf-count lists `m(v) - 1`.
- `lemma8_backward_counterexample_nonconvex_nonsymmetric`,
  `lemma8_forward_counterexample_nonperm_invariant`: counterexamples demonstrating why convexity/
  symmetry of `s` and permutation-invariance of `φ` are required in Lemma 8.

## Source correspondence

- `appendix_paper.tex`:
  - Section 4 (`\label{app:majorization}`): Definition 3 (`\label{def:majorize}` via
    `TauCeti.MajorizedBy`), Definition 4 (`\label{def:Schur_convex}` via
    `TauCeti.IsSchurConvexOn` and `IsStrictSchurConvexOn`), Proposition 5
    (`\label{prop:strict_Schur}`), Definition 6 (`\label{def:supermajorization}` via
    `TauCeti.WeaklySupermajorizedBy` and `ListWeakSupermajorizedBy`), Definition 7
    (`\label{def:multi_increasing_1}` via `MonotoneOn`, `StrictMonoOn`, `AntitoneOn`,
    `StrictAntiOn`), Lemma 8 (`\label{lemma:Schur_weakly_maj}`), and Lemma 9
    (`\label{lemma:log_sum}`).

## Formalization notes

In Lemma 8 (`\label{lemma:Schur_weakly_maj}`, lines 176–179), the source states the equivalence for
an arbitrary subset $\mathcal{A} \subset \mathbb{R}^n$ and arbitrary function $\phi$ without
stating that $\mathcal{A}$ is convex and symmetric (for `←`) or that $\phi$ is permutation-invariant
(for `→` of non-strict Schur-convexity). Both `lt_of_weaklySupermajorizedBy_of_strictAntiOn_\
of_isStrictSchurConvexOn` and `weaklySupermajorizedBy_lt_iff_strictAntiOn_and_isStrictSchurConvexOn`
explicitly include the needed domain/symmetry hypotheses (`Convex ℝ s`, `TauCeti.IsSymmetricSet s`,
`TauCeti.IsPermInvariantOn s φ`), and the two counterexample theorems show these hypotheses cannot
be omitted.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2602_07426

/-! ### 1. Strict Schur-Convexity (Definition 4 & Proposition 5) -/

section StrictSchur

variable {n : ℕ}

/-- **Strict Schur-convexity on `s` (Definition 4):** `φ` is Schur-convex on `s`, and `φ x < φ y`
whenever `x, y ∈ s`, `x ≺ y`, and `x` is not a permutation of `y`. -/
def IsStrictSchurConvexOn (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConvexOn s φ ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → TauCeti.MajorizedBy x y →
      (¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y

theorem isStrictSchurConvexOn_def {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsStrictSchurConvexOn s φ ↔
      TauCeti.IsSchurConvexOn s φ ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → TauCeti.MajorizedBy x y →
          (¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y := Iff.rfl

@[simp, grind =]
theorem isStrictSchurConvexOn_iff {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsStrictSchurConvexOn s φ ↔
      TauCeti.IsSchurConvexOn s φ ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → TauCeti.MajorizedBy x y →
          (¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y := Iff.rfl

/-- **Proposition 5 (`\label{prop:strict_Schur}`):** if `g : ℝ → ℝ` is strictly convex on `I`,
then `x ↦ ∑ i, g (x i)` is strictly Schur-convex on `{x : Fin n → ℝ | ∀ i, x i ∈ I}`. -/
theorem strictSchurConvexOn_sum {I : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ I g) :
    IsStrictSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, g (x i)) := by
  refine ⟨hg.convexOn.isSchurConvexOn_sum, fun x _ y hy hxy hperm ↦ ?_⟩
  have hdec : TauCeti.decSort x ≠ TauCeti.decSort y := by
    rwa [ne_eq, TauCeti.decSort_eq_iff_exists_perm]
  exact hxy.sum_comp_lt_of_strictConvexOn hg hy hdec

end StrictSchur

/-! ### 2. Coordinatewise Monotonicity (Definition 7) and Weak Supermajorization (Lemma 8) -/

section WeakSupermajorization

variable {n : ℕ}

/-- Coordinatewise form of `StrictMonoOn` on `Fin n → ℝ` (Definition 7). -/
theorem strictMonoOn_iff_le_ne {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    StrictMonoOn φ s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≤ y → x ≠ y → φ x < φ y :=
  ⟨fun h _ hx _ hy hle hne ↦ h hx hy (lt_of_le_of_ne hle hne),
    fun h _ hx _ hy hlt ↦ h hx hy hlt.le hlt.ne⟩

/-- Coordinatewise form of `StrictAntiOn` on `Fin n → ℝ` (Definition 7). -/
theorem strictAntiOn_iff_le_ne {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    StrictAntiOn φ s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≤ y → x ≠ y → φ y < φ x :=
  ⟨fun h _ hx _ hy hle hne ↦ h hx hy (lt_of_le_of_ne hle hne),
    fun h _ hx _ hy hlt ↦ h hx hy hlt.le hlt.ne⟩

/-- Definition 7 duality: `φ` is strictly decreasing on `s` iff `-φ` is strictly increasing on
`s`. -/
theorem strictAntiOn_iff_neg_strictMonoOn {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    StrictAntiOn φ s ↔ StrictMonoOn (-φ) s := by
  simp only [strictAntiOn_iff_le_ne, strictMonoOn_iff_le_ne, Pi.neg_apply, neg_lt_neg_iff]

/-- Helper for Definition 3 (`\label{def:majorize}`): `TauCeti.MajorizedBy x y` holds iff the
non-increasing rearrangements satisfy `k`-prefix inequalities (`WeaklySubmajorizedBy`) and equal
total sums. -/
theorem majorizedBy_iff_decSort_sum_eq {x y : Fin n → ℝ} :
    TauCeti.MajorizedBy x y ↔
      (∀ k : ℕ, TauCeti.prefixSum k (TauCeti.decSort x) ≤
        TauCeti.prefixSum k (TauCeti.decSort y)) ∧
      ∑ i, x i = ∑ i, y i := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]

/-- **Lemma 8 forward transfer (`\label{lemma:Schur_weakly_maj}`):** on a convex symmetric set
`s ⊆ Fin n → ℝ`, if `φ` is strictly decreasing (`StrictAntiOn φ s`) and strictly Schur-convex on
`s`, `x ≺^w y` in `s`, and `x` is not a permutation of `y`, then `φ x < φ y`. -/
theorem lt_of_weaklySupermajorizedBy_of_strictAntiOn_of_isStrictSchurConvexOn
    {s : Set (Fin n → ℝ)} (hs_conv : Convex ℝ s) (hs_symm : TauCeti.IsSymmetricSet s)
    {φ : (Fin n → ℝ) → ℝ} (hanti : StrictAntiOn φ s) (hschur : IsStrictSchurConvexOn s φ)
    {x y : Fin n → ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : TauCeti.WeaklySupermajorizedBy x y) (hperm : ¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) :
    φ x < φ y := by
  by_cases hsum : ∑ i, x i = ∑ i, y i
  · exact hschur.2 hx hy (TauCeti.majorizedBy_def.mpr ⟨hxy, hsum⟩) hperm
  · obtain ⟨u, hux, huy⟩ := hxy.exists_ge_majorizedBy
    have hu : u ∈ s := huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy
    have hne : u ≠ x := fun heq ↦ hsum (by simpa [heq] using huy.sum_eq)
    exact (hanti hu hx (lt_of_le_of_ne hux hne)).trans_le
      (TauCeti.isSchurConvexOn_iff.mp hschur.1 hu hy huy)

/-- **Lemma 8 equivalence (`\label{lemma:Schur_weakly_maj}`):** on a convex symmetric set
`s ⊆ Fin n → ℝ`, for a permutation-invariant function `φ`, `(StrictAntiOn φ s ∧
IsStrictSchurConvexOn s φ)` holds iff `x ≺^w y` on `s` with `x` not a permutation of `y` implies
`φ x < φ y`. -/
theorem weaklySupermajorizedBy_lt_iff_strictAntiOn_and_isStrictSchurConvexOn
    {s : Set (Fin n → ℝ)} (hs_conv : Convex ℝ s) (hs_symm : TauCeti.IsSymmetricSet s)
    {φ : (Fin n → ℝ) → ℝ} (hperm_inv : TauCeti.IsPermInvariantOn s φ) :
    (StrictAntiOn φ s ∧ IsStrictSchurConvexOn s φ) ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → TauCeti.WeaklySupermajorizedBy x y →
        (¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y := by
  refine ⟨fun ⟨hanti, hschur⟩ x hx y hy hxy hp ↦
      lt_of_weaklySupermajorizedBy_of_strictAntiOn_of_isStrictSchurConvexOn
        hs_conv hs_symm hanti hschur hx hy hxy hp,
    fun h ↦ ⟨strictAntiOn_iff_le_ne.mpr fun x hx y hy hle hne ↦ ?_, ⟨?_, ?_⟩⟩⟩
  · refine h hy hx (TauCeti.WeaklySupermajorizedBy.of_le hle) fun ⟨σ, hσ⟩ ↦ hne ?_
    have hsum : ∑ i, x i = ∑ i, y i := by
      have hy_sum : ∑ i, y i = ∑ i, (x ∘ σ) i := by rw [hσ]
      simpa [Function.comp_apply, Equiv.sum_comp σ x] using hy_sum.symm
    have heq : ∀ i ∈ (univ : Finset (Fin n)), x i = y i :=
      (sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum
    exact funext fun i ↦ heq i (mem_univ i)
  · rw [TauCeti.isSchurConvexOn_iff]
    intro x hx y hy hmaj
    by_cases hp : ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ
    · rcases hp with ⟨σ, rfl⟩
      exact (TauCeti.isPermInvariantOn_iff.mp hperm_inv hy σ).le
    · exact (h hx hy hmaj.weaklySupermajorizedBy hp).le
  · intro x hx y hy hmaj hp
    exact h hx hy hmaj.weaklySupermajorizedBy hp

end WeakSupermajorization

/-! ### 3. Logarithmic Sum Inequality (Lemma 9) and List Bridge -/

section LogarithmicSum

variable {n : ℕ}

/-- **Lemma 9 (`\label{lemma:log_sum}`):** if `x, y : Fin n → ℝ` have strictly positive
coordinates, `x ≺^w y`, and `x` is not a permutation of `y`, then
`∑ i, Real.log (y i) < ∑ i, Real.log (x i)`. -/
theorem sum_log_lt_of_weaklySupermajorizedBy {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : TauCeti.WeaklySupermajorizedBy x y)
    (hperm : ¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) :
    ∑ i, Real.log (y i) < ∑ i, Real.log (x i) := by
  let s : Set (Fin n → ℝ) := {z | ∀ i, 0 < z i}
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i, -Real.log (z i)
  have hs_conv : Convex ℝ s := fun _ hu _ hv _ _ ha hb hab i ↦
    (convex_Ioi (0 : ℝ)) (hu i) (hv i) ha hb hab
  have hanti : StrictAntiOn φ s := by
    rw [strictAntiOn_iff_le_ne]
    intro u hu v hv huv hne
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i < v i := by
      by_contra! hall
      exact hne (funext fun i ↦ le_antisymm (huv i) (hall i))
    dsimp only [φ]
    rw [sum_neg_distrib, sum_neg_distrib, neg_lt_neg_iff]
    exact sum_lt_sum (fun i _ ↦ Real.log_le_log (hu i) (huv i))
      ⟨i₀, mem_univ i₀, Real.log_lt_log (hu i₀) hi₀⟩
  have hschur : IsStrictSchurConvexOn s φ := strictSchurConvexOn_sum strictConcaveOn_log_Ioi.neg
  have hlt := lt_of_weaklySupermajorizedBy_of_strictAntiOn_of_isStrictSchurConvexOn
    hs_conv TauCeti.isSymmetricSet_pos hanti hschur hx hy hxy hperm
  simpa only [φ, sum_neg_distrib, neg_lt_neg_iff] using hlt

/-- **List-based weak supermajorization (Definition 6 on `List ℝ`):** `l₁ ≺^w l₂` holds when `l₁`
and `l₂` have the same length and every prefix sum of the non-decreasing rearrangement of `l₂` is
at most the corresponding prefix sum of the non-decreasing rearrangement of `l₁`. -/
def ListWeakSupermajorizedBy (l₁ l₂ : List ℝ) : Prop :=
  l₁.length = l₂.length ∧
    ∀ k : ℕ, ((l₂.mergeSort (· ≤ ·)).take k).sum ≤ ((l₁.mergeSort (· ≤ ·)).take k).sum

theorem listWeakSupermajorizedBy_def {l₁ l₂ : List ℝ} :
    ListWeakSupermajorizedBy l₁ l₂ ↔
      l₁.length = l₂.length ∧
        ∀ k : ℕ, ((l₂.mergeSort (· ≤ ·)).take k).sum ≤ ((l₁.mergeSort (· ≤ ·)).take k).sum :=
  Iff.rfl

@[simp, grind =]
theorem listWeakSupermajorizedBy_iff {l₁ l₂ : List ℝ} :
    ListWeakSupermajorizedBy l₁ l₂ ↔
      l₁.length = l₂.length ∧
        ∀ k : ℕ, ((l₂.mergeSort (· ≤ ·)).take k).sum ≤ ((l₁.mergeSort (· ≤ ·)).take k).sum :=
  Iff.rfl

private theorem sum_take_mergeSort_ofFn (k : ℕ) (x : Fin n → ℝ) :
    (((List.ofFn x).mergeSort (· ≤ ·)).take k).sum = TauCeti.prefixSum k (TauCeti.incSort x) := by
  have hpair₁ : (List.ofFn (TauCeti.incSort x)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun {i j} hij ↦ TauCeti.incSort_monotone x hij.le
  have hperm₁ : (List.ofFn (TauCeti.incSort x)).Perm (List.ofFn x) := by
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort x
    rw [hσ]
    exact σ.ofFn_comp_perm x
  have heq : (List.ofFn x).mergeSort (· ≤ ·) = List.ofFn (TauCeti.incSort x) :=
    ((List.mergeSort_perm _ _).trans hperm₁.symm).eq_of_pairwise'
      (List.pairwise_mergeSort' (· ≤ ·) _) hpair₁
  rw [heq, ← TauCeti.prefixSum_min k (TauCeti.incSort x),
    TauCeti.prefixSum_eq_sum_castLE (min_le_right k n)]
  have htake : (List.ofFn (TauCeti.incSort x)).take k =
      List.ofFn (fun j : Fin (min k n) ↦
        TauCeti.incSort x (Fin.castLE (min_le_right k n) j)) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [htake, List.sum_ofFn]

/-- Exact equivalence between `TauCeti.WeaklySupermajorizedBy` on `Fin n → ℝ` and
`ListWeakSupermajorizedBy` on `List.ofFn`. -/
theorem weaklySupermajorizedBy_iff_listWeakSupermajorizedBy (x y : Fin n → ℝ) :
    TauCeti.WeaklySupermajorizedBy x y ↔
      ListWeakSupermajorizedBy (List.ofFn x) (List.ofFn y) := by
  rw [TauCeti.weaklySupermajorizedBy_def, listWeakSupermajorizedBy_def]
  simp only [List.length_ofFn, sum_take_mergeSort_ofFn, true_and]

/-- **Strict logarithmic sum inequality for positive real lists (Lemma 9 on `List ℝ`):**
if `l₁, l₂ : List ℝ` have positive entries, satisfy `ListWeakSupermajorizedBy l₁ l₂`, and are not
permutations of one another, then `(l₂.map Real.log).sum < (l₁.map Real.log).sum`. -/
theorem list_sum_log_lt_of_listWeakSupermajorizedBy {l₁ l₂ : List ℝ}
    (hl₁ : ∀ a ∈ l₁, 0 < a) (hl₂ : ∀ a ∈ l₂, 0 < a)
    (hxy : ListWeakSupermajorizedBy l₁ l₂) (hperm : ¬ l₁.Perm l₂) :
    (l₂.map Real.log).sum < (l₁.map Real.log).sum := by
  let x : Fin l₁.length → ℝ := fun i ↦ l₁[i]
  let y : Fin l₁.length → ℝ := fun i ↦ l₂[i.cast hxy.1]
  have hx_ofFn : List.ofFn x = l₁ := List.ofFn_getElem
  have hy_ofFn : List.ofFn y = l₂ :=
    List.ext_getElem (by simp [hxy.1]) fun i hi₁ hi₂ ↦ by simp [y]
  have hweak : TauCeti.WeaklySupermajorizedBy x y :=
    (weaklySupermajorizedBy_iff_listWeakSupermajorizedBy x y).mpr
      (by simpa [hx_ofFn, hy_ofFn] using hxy)
  have hperm' : ¬ ∃ σ : Equiv.Perm (Fin l₁.length), x = y ∘ σ := by
    rintro ⟨σ, hσ⟩
    rw [← hx_ofFn, ← hy_ofFn, hσ] at hperm
    exact hperm (σ.ofFn_comp_perm y)
  have hlt := sum_log_lt_of_weaklySupermajorizedBy
    (fun i ↦ hl₁ _ (List.getElem_mem i.isLt))
    (fun i ↦ hl₂ _ (List.getElem_mem (i.cast hxy.1).isLt)) hweak hperm'
  rwa [← hx_ofFn, ← hy_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]

private theorem list_take_map_sub (l : List ℝ) (c : ℝ) (k : ℕ) :
    ((l.map (· - c)).take k).sum = (l.take k).sum - ((min k l.length : ℕ) : ℝ) * c := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.length_cons]
      rw [ih k, Nat.succ_min_succ, Nat.cast_succ]
      ring

private theorem mergeSort_map_sub (l : List ℝ) (c : ℝ) :
    (l.map (· - c)).mergeSort (· ≤ ·) = (l.mergeSort (· ≤ ·)).map (· - c) := by
  have hp : ((l.map (· - c)).mergeSort (· ≤ ·)).Perm ((l.mergeSort (· ≤ ·)).map (· - c)) :=
    (List.mergeSort_perm (l.map (· - c)) _).trans ((List.mergeSort_perm l _).symm.map (· - c))
  have hs₁ : ((l.map (· - c)).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) _
  have hs₂ : ((l.mergeSort (· ≤ ·)).map (· - c)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr
      ((List.pairwise_mergeSort' (· ≤ ·) l).imp fun {a b} h ↦ sub_le_sub_right h c)
  exact hp.eq_of_pairwise' hs₁ hs₂

/-- Subtracting the same constant from every entry of two equal-length real lists preserves
`ListWeakSupermajorizedBy`. -/
theorem listWeakSupermajorizedBy_sub_const {l₁ l₂ : List ℝ}
    (h : ListWeakSupermajorizedBy l₁ l₂) (c : ℝ) :
    ListWeakSupermajorizedBy (l₁.map (· - c)) (l₂.map (· - c)) := by
  rw [listWeakSupermajorizedBy_def] at h ⊢
  refine ⟨by simpa using h.1, fun k ↦ ?_⟩
  rw [mergeSort_map_sub, mergeSort_map_sub, list_take_map_sub, list_take_map_sub,
    List.length_mergeSort, List.length_mergeSort, ← h.1]
  linarith [h.2 k]

/-- Shifted logarithmic sum inequality (Lemma 9 applied to `m(v) - 1`): if `m₁, m₂ : List ℕ`
have all entries `≥ 2`, satisfy `ListWeakSupermajorizedBy (m₁.map Nat.cast) (m₂.map Nat.cast)`,
and are not permutations of one another, then
`∑ a ∈ m₂, log (a - 1) < ∑ a ∈ m₁, log (a - 1)`. -/
theorem sum_log_sub_one_lt_of_listWeakSupermajorizedBy {m₁ m₂ : List ℕ}
    (hm₁ : ∀ a ∈ m₁, 2 ≤ a) (hm₂ : ∀ a ∈ m₂, 2 ≤ a)
    (hweak : ListWeakSupermajorizedBy (m₁.map (· : ℕ → ℝ)) (m₂.map (· : ℕ → ℝ)))
    (hperm : ¬ m₁.Perm m₂) :
    (m₂.map fun a : ℕ ↦ Real.log ((a : ℝ) - 1)).sum <
      (m₁.map fun a : ℕ ↦ Real.log ((a : ℝ) - 1)).sum := by
  let l₁ : List ℝ := (m₁.map (· : ℕ → ℝ)).map (· - 1)
  let l₂ : List ℝ := (m₂.map (· : ℕ → ℝ)).map (· - 1)
  have hl₁ : ∀ x ∈ l₁, 0 < x := by
    intro x hx; simp only [l₁, List.mem_map] at hx
    rcases hx with ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (hm₁ a ha)
    linarith
  have hl₂ : ∀ x ∈ l₂, 0 < x := by
    intro x hx; simp only [l₂, List.mem_map] at hx
    rcases hx with ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (hm₂ a ha)
    linarith
  have hnotperm : ¬ l₁.Perm l₂ := by
    intro hp; apply hperm
    let g : ℕ → ℝ := fun a ↦ (a : ℝ) - 1
    have hp' : (m₁.map g).Perm (m₂.map g) := by
      simpa only [l₁, l₂, List.map_map, Function.comp_def, g] using hp
    have hfn : (fun x : ℝ ↦ Nat.floor (x + 1)) ∘ g = id := funext fun a ↦ by simp [g]
    have hinv₁ : (m₁.map g).map (fun x : ℝ ↦ Nat.floor (x + 1)) = m₁ := by
      rw [List.map_map, hfn, List.map_id]
    have hinv₂ : (m₂.map g).map (fun x : ℝ ↦ Nat.floor (x + 1)) = m₂ := by
      rw [List.map_map, hfn, List.map_id]
    exact hinv₁ ▸ hinv₂ ▸ hp'.map (fun x : ℝ ↦ Nat.floor (x + 1))
  have hlt := list_sum_log_lt_of_listWeakSupermajorizedBy hl₁ hl₂
    (listWeakSupermajorizedBy_sub_const hweak 1) hnotperm
  simpa only [l₁, l₂, List.map_map, Function.comp_def] using hlt

end LogarithmicSum

/-! ### 4. Lemma 8 Hypothesis-Sharpness Counterexamples -/

section Lemma8Counterexamples

/-- Counterexample showing that the backward direction of Lemma 8 fails if `s` is not assumed
convex and symmetric: on `s = {![1, 2], ![2, 0]}`, `φ` is strictly decreasing and strictly
Schur-convex, `![1, 2] ≺^w ![2, 0]`, yet `¬ φ ![1, 2] < φ ![2, 0]`. -/
theorem lemma8_backward_counterexample_nonconvex_nonsymmetric :
    ∃ (s : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ),
      StrictAntiOn φ s ∧ IsStrictSchurConvexOn s φ ∧ x ∈ s ∧ y ∈ s ∧
        TauCeti.WeaklySupermajorizedBy x y ∧
        (¬ ∃ σ : Equiv.Perm (Fin 2), x = y ∘ σ) ∧ ¬ φ x < φ y := by
  let x : Fin 2 → ℝ := ![1, 2]
  let y : Fin 2 → ℝ := ![2, 0]
  let s : Set (Fin 2 → ℝ) := {x, y}
  let φ : (Fin 2 → ℝ) → ℝ := fun z ↦ if z 0 = 1 then 10 else 0
  have hxy_nle : ¬ x ≤ y := fun h ↦ by have := h 1; simp [x, y] at this; norm_num at this
  have hyx_nle : ¬ y ≤ x := fun h ↦ by have := h 0; simp [x, y] at this
  have hsum_ne : ∑ i, x i ≠ ∑ i, y i := by
    simp [x, y, Fin.sum_univ_two]
  have hanti : StrictAntiOn φ s := by
    rw [strictAntiOn_iff_le_ne]
    intro a ha b hb hle hne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hne rfl)
    · exact False.elim (hxy_nle hle)
    · exact False.elim (hyx_nle hle)
    · exact False.elim (hne rfl)
  have hschur : IsStrictSchurConvexOn s φ := by
    refine ⟨?_, ?_⟩
    · rw [TauCeti.isSchurConvexOn_iff]
      intro a ha b hb hmaj
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact le_rfl
      · exact False.elim (hsum_ne hmaj.sum_eq)
      · exact False.elim (hsum_ne hmaj.sum_eq.symm)
      · exact le_rfl
    · intro a ha b hb hmaj hperm
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hperm ⟨Equiv.refl _, rfl⟩)
      · exact False.elim (hsum_ne hmaj.sum_eq)
      · exact False.elim (hsum_ne hmaj.sum_eq.symm)
      · exact False.elim (hperm ⟨Equiv.refl _, rfl⟩)
  have hweak : TauCeti.WeaklySupermajorizedBy x y := by
    rw [TauCeti.weaklySupermajorizedBy_iff_forall_fin]
    have hx_mono : Monotone x := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
    have hy_sort : TauCeti.incSort y = ![0, 2] := by
      have hp : List.Perm (List.ofFn (TauCeti.incSort y)) (List.ofFn (![0, 2] : Fin 2 → ℝ)) := by
        obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort y
        rw [hσ]
        refine (σ.ofFn_comp_perm y).trans ?_
        have hswap : List.Perm (List.ofFn y) (List.ofFn (![0, 2] : Fin 2 → ℝ)) := by
          simpa [y] using List.Perm.swap (0 : ℝ) (2 : ℝ) []
        exact hswap
      have hpw1 : (List.ofFn (TauCeti.incSort y)).Pairwise (· ≤ ·) :=
        List.pairwise_ofFn.mpr fun {i j} hij ↦ TauCeti.incSort_monotone y hij.le
      have hpw2 : (List.ofFn (![0, 2] : Fin 2 → ℝ)).Pairwise (· ≤ ·) :=
        List.pairwise_ofFn.mpr fun {i j} hij ↦ by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
      have heq := hp.eq_of_pairwise' hpw1 hpw2
      have h0 := congrArg (fun l : List ℝ ↦ l[0]?) heq
      have h1 := congrArg (fun l : List ℝ ↦ l[1]?) heq
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    rw [TauCeti.incSort_eq_self_of_monotone hx_mono, hy_sort]
    have hiic0 : Finset.Iic (0 : Fin 2) = {0} := by decide
    have hiic1 : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
    intro k
    fin_cases k
    · change ∑ i ∈ Finset.Iic (0 : Fin 2), ![0, 2] i ≤ ∑ i ∈ Finset.Iic (0 : Fin 2), x i
      rw [hiic0, Finset.sum_singleton, Finset.sum_singleton]; simp [x]
    · change ∑ i ∈ Finset.Iic (1 : Fin 2), ![0, 2] i ≤ ∑ i ∈ Finset.Iic (1 : Fin 2), x i
      rw [hiic1, Fin.sum_univ_two, Fin.sum_univ_two]; simp [x]
  have hnotperm : ¬ ∃ σ : Equiv.Perm (Fin 2), x = y ∘ σ := by
    rintro ⟨σ, hσ⟩
    apply hsum_ne
    have h1 := congrArg (fun f : Fin 2 → ℝ ↦ ∑ i, f i) hσ
    simpa [Function.comp_apply, Equiv.sum_comp σ y] using h1
  have hnlt : ¬ φ x < φ y := by
    simp [φ, x, y]
  exact ⟨s, φ, x, y, hanti, hschur, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl,
    hweak, hnotperm, hnlt⟩

/-- Counterexample showing that the forward direction of Lemma 8 fails even on `s = Set.univ` if
`φ` is not assumed permutation-invariant: `φ` satisfies the strict weak-supermajorization
implication for all non-permutation pairs on `ℝ^2`, yet `φ` is not Schur-convex. -/
theorem lemma8_forward_counterexample_nonperm_invariant :
    ∃ φ : (Fin 2 → ℝ) → ℝ,
      (∀ ⦃x y : Fin 2 → ℝ⦄, TauCeti.WeaklySupermajorizedBy x y →
        (¬ ∃ σ : Equiv.Perm (Fin 2), x = y ∘ σ) → φ x < φ y) ∧
      ¬ TauCeti.IsSchurConvexOn Set.univ φ := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hg_conv : StrictConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have hneg : -u ≠ -v := fun h ↦ huv (neg_inj.mp h)
    have h1 := strictConvexOn_exp.2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) hneg ha hb hab
    simpa [g, smul_eq_mul, neg_add, mul_neg, add_comm] using h1
  have hg_anti : StrictAnti g := fun a b hab ↦ Real.exp_lt_exp.mpr (neg_lt_neg hab)
  let ψ : (Fin 2 → ℝ) → ℝ := fun z ↦ g (z 0) + g (z 1)
  have hψ_anti : StrictAntiOn ψ Set.univ := by
    rw [strictAntiOn_iff_le_ne]
    intro x _ y _ hle hne
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2, x i < y i := by
      by_contra! hall
      exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
    have h0 : g (y 0) ≤ g (x 0) := hg_anti.antitone (hle 0)
    have h1 : g (y 1) ≤ g (x 1) := hg_anti.antitone (hle 1)
    fin_cases i₀
    · exact add_lt_add_of_lt_of_le (hg_anti hi₀) h1
    · exact add_lt_add_of_le_of_lt h0 (hg_anti hi₀)
  have hψ_schur : IsStrictSchurConvexOn Set.univ ψ := by
    have hset : {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ (Set.univ : Set ℝ)} = Set.univ :=
      Set.ext fun _ ↦ by simp
    simpa only [ψ, Fin.sum_univ_two, hset] using strictSchurConvexOn_sum (n := 2) hg_conv
  let t₀ : ℝ := g 1 + g 2
  let φ : (Fin 2 → ℝ) → ℝ := fun z ↦
    if ψ z < t₀ then ψ z
    else if t₀ < ψ z then ψ z + 1
    else if z 0 ≤ z 1 then t₀ else t₀ + 1
  refine ⟨φ, fun x y hweak hperm ↦ ?_, fun hschur ↦ ?_⟩
  · have hψ_lt : ψ x < ψ y :=
      lt_of_weaklySupermajorizedBy_of_strictAntiOn_of_isStrictSchurConvexOn
        convex_univ TauCeti.isSymmetricSet_univ hψ_anti hψ_schur (Set.mem_univ x) (Set.mem_univ y)
        hweak hperm
    dsimp only [φ]
    split_ifs with hx1 hy1 hx2 hy2 hx3 hy3 <;> linarith
  · rw [TauCeti.isSchurConvexOn_iff] at hschur
    let x : Fin 2 → ℝ := ![2, 1]
    let y : Fin 2 → ℝ := ![1, 2]
    have hxy_perm : x = y ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> rfl
    have hmaj : TauCeti.MajorizedBy x y := by
      rw [hxy_perm]
      exact (TauCeti.MajorizedBy.refl y).comp_perm_left (Equiv.swap 0 1)
    have hle := hschur (Set.mem_univ x) (Set.mem_univ y) hmaj
    have hψx : ψ x = t₀ := by simp [ψ, t₀, x, g, add_comm]
    have hψy : ψ y = t₀ := by simp [ψ, t₀, y, g]
    have hx_le : ¬ x 0 ≤ x 1 := by simp [x]
    have hy_le : y 0 ≤ y 1 := by simp [y]
    simp only [φ, hψx, hψy, lt_irrefl, ↓reduceIte, hx_le, hy_le] at hle
    linarith

end Lemma8Counterexamples

end Papers.arxiv_2602_07426
