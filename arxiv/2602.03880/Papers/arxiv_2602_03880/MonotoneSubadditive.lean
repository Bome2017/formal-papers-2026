module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, Mahmood K. Shihab,
   "Some Stability Results on Graphs", arXiv:2602.03880 (v1), https://arxiv.org/abs/2602.03880v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03880.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Stability of Monotone and Subadditive Weighted Graphs

This module formalizes the Hyers--Ulam-type stability results for approximately monotone and
approximately subadditive weighted graphs in Goswami and Shihab (`arXiv:2602.03880v1`,
Section 2).

## Main declarations

- `monotoneApproxWeight`: the explicit monotone approximation
  $\widetilde{w}(H) := \inf \{ w(H') \mid H \subseteq H' \} + \varepsilon/2$.
- `exists_monotone_close_iff_isApproxMonotone`: Proposition 1.1, characterizing
  `ε`-approximate monotonicity by the existence of a monotone weight within `ε / 2` in uniform
  norm.
- `isSubadditiveWeight_of_antitone`: proof that every non-negative decreasing (antitone)
  weighted graph is subadditive.
- `subadditiveMinorant`: the greatest subadditive minorant
  $\overline{w}(H) := \inf \{ \sum_{i=0}^n w(H_i) \mid \bigcup_{i=0}^n H_i = H \}$.
- `subadditiveMinorant_isSubadditive`: First Step of Theorem 1.2, showing
  `subadditiveMinorant w` is a subadditive minorant of `w`.
- `subadditive_sandwich`: Second Step of Theorem 1.2, sandwiching a subadditive weight between
  `w₁` and `w₂`.
- `exists_subadditive_minorant_close`, `exists_subadditive_strict_close`: Third Step and main
  conclusion of Theorem 1.2, establishing both the minorant bound
  `‖w - wBar‖ ≤ ε` and the strict bound `‖w - wBar‖ < ε`.

## Source correspondence

- Proposition 1.1 (`\label{Pp}`, `Ulam_Graph__1_.tex` lines 156--189):
  `monotoneApproxWeight`, `abs_sub_monotoneApproxWeight_le`, `monotoneApproxWeight_isMonotone`,
  `isApproxMonotone_of_monotone_close`, `exists_monotone_close_iff_isApproxMonotone`.
- Decreasing implies subadditive (lines 191--200): `isSubadditiveWeight_of_antitone`.
- Theorem 1.2 (`\label{Tq}`, lines 201--268): `subadditiveMinorant`,
  `subadditiveMinorant_isSubadditive` (First Step), `subadditive_sandwich` (Second Step),
  `exists_subadditive_minorant_close`, `exists_subadditive_strict_close` (Third Step).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_03880

open SimpleGraph
open scoped Papers.arxiv_2602_03880

section MonotoneStability

variable {V : Type*} {G : SimpleGraph V}

/-- The monotone approximation $\widetilde{w}(H) := \inf \{ w(H') \mid H \le H' \} + \varepsilon/2$
constructed in Proposition 1.1. -/
noncomputable def monotoneApproxWeight (w : NonemptySubgraph G → ℝ) (ε : ℝ)
    (H : NonemptySubgraph G) : ℝ :=
  sInf { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r } + ε / 2

theorem monotoneApproxWeight_def (w : NonemptySubgraph G → ℝ) (ε : ℝ)
    (H : NonemptySubgraph G) :
    monotoneApproxWeight w ε H =
      sInf { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r } + ε / 2 := by
  unfold monotoneApproxWeight
  rfl

private lemma upperSet_nonempty (w : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) :
    { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r }.Nonempty :=
  ⟨w H, H, le_rfl, rfl⟩

private lemma upperSet_bddBelow_of_approx {w : NonemptySubgraph G → ℝ} {ε : ℝ}
    (hw : IsApproxMonotone w ε) (H : NonemptySubgraph G) :
    BddBelow { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r } := by
  refine ⟨w H - ε, ?_⟩
  rintro _ ⟨H', hle, rfl⟩
  linarith [isApproxMonotone_iff.mp hw H H' hle]

/-- Non-negativity of `monotoneApproxWeight` when `w ≥ 0` and `ε ≥ 0`. -/
theorem monotoneApproxWeight_nonneg {w : NonemptySubgraph G → ℝ} {ε : ℝ}
    (hw : IsNonnegWeight w) (hε : 0 ≤ ε) :
    IsNonnegWeight (monotoneApproxWeight w ε) := by
  rw [isNonnegWeight_iff]
  intro H
  rw [monotoneApproxWeight_def]
  have h0 : 0 ≤ sInf { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r } := by
    refine le_csInf (upperSet_nonempty w H) ?_
    rintro _ ⟨H', _, rfl⟩
    exact isNonnegWeight_iff.mp hw H'
  linarith

/-- Strict positivity of `monotoneApproxWeight` when `w ≥ 0` and `ε > 0`. -/
theorem monotoneApproxWeight_pos {w : NonemptySubgraph G → ℝ} {ε : ℝ}
    (hw : IsNonnegWeight w) (hε : 0 < ε) :
    IsPosWeight (monotoneApproxWeight w ε) := by
  rw [isPosWeight_iff]
  intro H
  rw [monotoneApproxWeight_def]
  have h0 : 0 ≤ sInf { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r } := by
    refine le_csInf (upperSet_nonempty w H) ?_
    rintro _ ⟨H', _, rfl⟩
    exact isNonnegWeight_iff.mp hw H'
  linarith

/-- Pointwise closeness `|w(H) - monotoneApproxWeight w ε H| ≤ ε / 2` for an `ε`-approximately
monotone weight. -/
theorem abs_sub_monotoneApproxWeight_le {w : NonemptySubgraph G → ℝ} {ε : ℝ}
    (hw : IsApproxMonotone w ε) (H : NonemptySubgraph G) :
    |w H - monotoneApproxWeight w ε H| ≤ ε / 2 := by
  rw [monotoneApproxWeight_def, abs_sub_le_iff]
  have hle_self : sInf { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r } ≤ w H :=
    csInf_le (upperSet_bddBelow_of_approx hw H) ⟨H, le_rfl, rfl⟩
  have hge_sub : w H - ε ≤ sInf { r : ℝ | ∃ H' : NonemptySubgraph G, H ≤ H' ∧ w H' = r } := by
    refine le_csInf (upperSet_nonempty w H) ?_
    rintro _ ⟨H', hle, rfl⟩
    linarith [isApproxMonotone_iff.mp hw H H' hle]
  constructor <;> linarith

/-- Uniform supremum norm bound `weightSupNorm (w - monotoneApproxWeight w ε) ≤ ε / 2`. -/
theorem weightSupNorm_sub_monotoneApproxWeight_le [Nonempty V] {w : NonemptySubgraph G → ℝ} {ε : ℝ}
    (hw : IsApproxMonotone w ε) :
    weightSupNorm (fun H ↦ w H - monotoneApproxWeight w ε H) ≤ ε / 2 :=
  weightSupNorm_le_of_forall_abs_le (abs_sub_monotoneApproxWeight_le hw)

/-- Exact monotonicity of `monotoneApproxWeight w ε`. -/
theorem monotoneApproxWeight_isMonotone {w : NonemptySubgraph G → ℝ} {ε : ℝ}
    (hw : IsApproxMonotone w ε) :
    IsMonotoneWeight (monotoneApproxWeight w ε) := by
  rw [isMonotoneWeight_iff]
  intro H₁ H₂ h12
  rw [monotoneApproxWeight_def, monotoneApproxWeight_def]
  have hsub :
      { r : ℝ | ∃ H' : NonemptySubgraph G, H₂ ≤ H' ∧ w H' = r } ⊆
        { r : ℝ | ∃ H' : NonemptySubgraph G, H₁ ≤ H' ∧ w H' = r } := by
    rintro r ⟨H', h2', rfl⟩
    exact ⟨H', h12.trans h2', rfl⟩
  have hinf := csInf_le_csInf (upperSet_bddBelow_of_approx hw H₁) (upperSet_nonempty w H₂) hsub
  linarith

/-- Converse of Proposition 1.1: if `w'` is monotone and within `ε / 2` of `w`
pointwise, then `w` is `ε`-approximately monotone. -/
theorem isApproxMonotone_of_monotone_close {w w' : NonemptySubgraph G → ℝ} {ε : ℝ}
    (hw' : IsMonotoneWeight w') (hclose : ∀ H : NonemptySubgraph G, |w H - w' H| ≤ ε / 2) :
    IsApproxMonotone w ε := by
  rw [isApproxMonotone_iff]
  intro H H' hle
  have h1 : w H ≤ w' H + ε / 2 := by linarith [(abs_sub_le_iff.mp (hclose H)).1]
  have h2 : w' H ≤ w' H' := isMonotoneWeight_iff.mp hw' H H' hle
  have h3 : w' H' ≤ w H' + ε / 2 := by linarith [(abs_sub_le_iff.mp (hclose H')).2]
  linarith

/-- **Proposition 1.1**: for `0 < ε` and a non-negative weight `w`, `w` is
`ε`-approximately monotone if and only if there exists a positive monotone weight `w'` within
`ε / 2` of `w` in the uniform norm. -/
theorem exists_monotone_close_iff_isApproxMonotone [Nonempty V] {w : NonemptySubgraph G → ℝ}
    (hw : IsNonnegWeight w) {ε : ℝ} (hε : 0 < ε) :
    IsApproxMonotone w ε ↔
      ∃ w' : NonemptySubgraph G → ℝ,
        IsPosWeight w' ∧ IsMonotoneWeight w' ∧
          (∀ H : NonemptySubgraph G, |w H - w' H| ≤ ε / 2) ∧
          weightSupNorm (fun H ↦ w H - w' H) ≤ ε / 2 := by
  refine ⟨fun happrox ↦ ?_, fun ⟨w', _, hw', hclose, _⟩ ↦
    isApproxMonotone_of_monotone_close hw' hclose⟩
  refine ⟨monotoneApproxWeight w ε, monotoneApproxWeight_pos hw hε,
    monotoneApproxWeight_isMonotone happrox,
    abs_sub_monotoneApproxWeight_le happrox,
    weightSupNorm_sub_monotoneApproxWeight_le happrox⟩

end MonotoneStability

section SubadditiveStability

variable {V : Type*} {G : SimpleGraph V}

/-- Every non-negative decreasing (antitone) weighted graph is subadditive (lines 191--200). -/
theorem isSubadditiveWeight_of_antitone {w : NonemptySubgraph G → ℝ}
    (hant : Antitone w) (hw : IsNonnegWeight w) :
    IsSubadditiveWeight w := by
  rw [isSubadditiveWeight_iff_binary]
  intro H₁ H₂
  have h1 : w (H₁.sup H₂) ≤ w H₁ := hant (NonemptySubgraph.left_le_sup H₁ H₂)
  have h2 : 0 ≤ w H₂ := isNonnegWeight_iff.mp hw H₂
  linarith

/-- The subadditive minorant
$\overline{w}(H) := \inf \{ \sum_{i=0}^n w(H_i) \mid \bigcup_{i=0}^n H_i = H \}$
defined in Theorem 1.2. -/
noncomputable def subadditiveMinorant (w : NonemptySubgraph G → ℝ)
    (H : NonemptySubgraph G) : ℝ :=
  sInf { r : ℝ | ∃ (n : ℕ) (F : Fin (n + 1) → NonemptySubgraph G),
    NonemptySubgraph.iSup F = H ∧ (∑ i, w (F i)) = r }

theorem subadditiveMinorant_def (w : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) :
    subadditiveMinorant w H =
      sInf { r : ℝ | ∃ (n : ℕ) (F : Fin (n + 1) → NonemptySubgraph G),
        NonemptySubgraph.iSup F = H ∧ (∑ i, w (F i)) = r } := by
  unfold subadditiveMinorant
  rfl

private lemma coverSet_nonempty (w : NonemptySubgraph G → ℝ) (H : NonemptySubgraph G) :
    { r : ℝ | ∃ (n : ℕ) (F : Fin (n + 1) → NonemptySubgraph G),
      NonemptySubgraph.iSup F = H ∧ (∑ i, w (F i)) = r }.Nonempty :=
  ⟨w H, 0, fun _ ↦ H, by simp, by simp⟩

private lemma coverSet_bddBelow {w : NonemptySubgraph G → ℝ} (hw : IsNonnegWeight w)
    (H : NonemptySubgraph G) :
    BddBelow { r : ℝ | ∃ (n : ℕ) (F : Fin (n + 1) → NonemptySubgraph G),
      NonemptySubgraph.iSup F = H ∧ (∑ i, w (F i)) = r } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, F, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ isNonnegWeight_iff.mp hw (F i)

/-- Non-negativity of `subadditiveMinorant w` when `w ≥ 0`. -/
theorem subadditiveMinorant_nonneg {w : NonemptySubgraph G → ℝ} (hw : IsNonnegWeight w) :
    IsNonnegWeight (subadditiveMinorant w) := by
  rw [isNonnegWeight_iff]
  intro H
  rw [subadditiveMinorant_def]
  refine le_csInf (coverSet_nonempty w H) ?_
  rintro _ ⟨n, F, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ isNonnegWeight_iff.mp hw (F i)

/-- `subadditiveMinorant w` is a minorant of `w` (`subadditiveMinorant w H ≤ w H`). -/
theorem subadditiveMinorant_le {w : NonemptySubgraph G → ℝ} (hw : IsNonnegWeight w)
    (H : NonemptySubgraph G) :
    subadditiveMinorant w H ≤ w H := by
  rw [subadditiveMinorant_def]
  exact csInf_le (coverSet_bddBelow hw H) ⟨0, fun _ ↦ H, by simp, by simp⟩

private lemma iSup_fin_append {m n : ℕ}
    (F₁ : Fin (m + 1) → NonemptySubgraph G) (F₂ : Fin (n + 1) → NonemptySubgraph G) :
    NonemptySubgraph.iSup
        (fun k : Fin ((m + n + 1) + 1) ↦ Fin.append F₁ F₂ (k.cast (by omega))) =
      (NonemptySubgraph.iSup F₁).sup (NonemptySubgraph.iSup F₂) := by
  refine le_antisymm ?_ ?_
  · refine NonemptySubgraph.iSup_le fun k ↦ ?_
    refine Fin.addCases (m := m + 1) (n := n + 1) (fun i ↦ ?_) (fun j ↦ ?_) (k.cast (by omega))
    · rw [Fin.append_left]
      exact (NonemptySubgraph.le_iSup F₁ i).trans (NonemptySubgraph.left_le_sup _ _)
    · rw [Fin.append_right]
      exact (NonemptySubgraph.le_iSup F₂ j).trans (NonemptySubgraph.right_le_sup _ _)
  · refine NonemptySubgraph.sup_le ?_ ?_
    · refine NonemptySubgraph.iSup_le fun i ↦ ?_
      have h := NonemptySubgraph.le_iSup
        (fun k : Fin ((m + n + 1) + 1) ↦ Fin.append F₁ F₂ (k.cast (by omega)))
        ((Fin.castAdd (n + 1) i).cast (by omega))
      simpa using h
    · refine NonemptySubgraph.iSup_le fun j ↦ ?_
      have h := NonemptySubgraph.le_iSup
        (fun k : Fin ((m + n + 1) + 1) ↦ Fin.append F₁ F₂ (k.cast (by omega)))
        ((Fin.natAdd (m + 1) j).cast (by omega))
      simpa using h

private lemma sum_fin_append (w : NonemptySubgraph G → ℝ) {m n : ℕ}
    (F₁ : Fin (m + 1) → NonemptySubgraph G) (F₂ : Fin (n + 1) → NonemptySubgraph G) :
    (∑ k : Fin ((m + n + 1) + 1), w (Fin.append F₁ F₂ (k.cast (by omega)))) =
      (∑ i, w (F₁ i)) + (∑ j, w (F₂ j)) := by
  have hcast :
      (∑ k : Fin ((m + n + 1) + 1), w (Fin.append F₁ F₂ (k.cast (by omega)))) =
        ∑ k : Fin ((m + 1) + (n + 1)), w (Fin.append F₁ F₂ k) := by
    refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun k ↦ ?_
    rfl
  rw [hcast, Fin.sum_univ_add]
  simp

/-- **Theorem 1.2 (First Step)** (`\label{Tq}`, lines 207--235): `subadditiveMinorant w` is a
subadditive minorant of `w`. -/
theorem subadditiveMinorant_isSubadditive {w : NonemptySubgraph G → ℝ} (hw : IsNonnegWeight w) :
    IsSubadditiveWeight (subadditiveMinorant w) := by
  rw [isSubadditiveWeight_iff_binary]
  intro H₁ H₂
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h1 : subadditiveMinorant w H₁ < subadditiveMinorant w H₁ + δ / 2 := by linarith
  have h2 : subadditiveMinorant w H₂ < subadditiveMinorant w H₂ + δ / 2 := by linarith
  rw [subadditiveMinorant_def] at h1 h2
  obtain ⟨r₁, ⟨m, F₁, hsup₁, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt (coverSet_nonempty w H₁) h1
  obtain ⟨r₂, ⟨n, F₂, hsup₂, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt (coverSet_nonempty w H₂) h2
  have hmem :
      (∑ k : Fin ((m + n + 1) + 1), w (Fin.append F₁ F₂ (k.cast (by omega)))) ∈
        { r : ℝ | ∃ (N : ℕ) (F : Fin (N + 1) → NonemptySubgraph G),
          NonemptySubgraph.iSup F = H₁.sup H₂ ∧ (∑ i, w (F i)) = r } := by
    refine ⟨m + n + 1, fun k ↦ Fin.append F₁ F₂ (k.cast (by omega)), ?_, rfl⟩
    rw [iSup_fin_append, hsup₁, hsup₂]
  have hle :
      subadditiveMinorant w (H₁.sup H₂) ≤
        ∑ k : Fin ((m + n + 1) + 1), w (Fin.append F₁ F₂ (k.cast (by omega))) := by
    rw [subadditiveMinorant_def]
    exact csInf_le (coverSet_bddBelow hw (H₁.sup H₂)) hmem
  rw [sum_fin_append] at hle
  simp only [subadditiveMinorant_def] at *
  linarith

/-- **Theorem 1.2 (Second Step)** (`\label{Tq}`, lines 237--249): if `w₁(⋃_{i=0}^n H_i) ≤
∑_{i=0}^n w₂(H_i)` for every finite non-empty family, then there exists a non-negative
subadditive weight `wBar` sandwiched between `w₁` and `w₂`. -/
theorem subadditive_sandwich {w₁ w₂ : NonemptySubgraph G → ℝ}
    (hw₂ : IsNonnegWeight w₂)
    (hsand : ∀ (n : ℕ) (F : Fin (n + 1) → NonemptySubgraph G),
      w₁ (NonemptySubgraph.iSup F) ≤ ∑ i, w₂ (F i)) :
    ∃ wBar : NonemptySubgraph G → ℝ,
      IsNonnegWeight wBar ∧ IsSubadditiveWeight wBar ∧
        ∀ H : NonemptySubgraph G, w₁ H ≤ wBar H ∧ wBar H ≤ w₂ H := by
  refine ⟨subadditiveMinorant w₂, subadditiveMinorant_nonneg hw₂,
    subadditiveMinorant_isSubadditive hw₂, fun H ↦ ⟨?_, subadditiveMinorant_le hw₂ H⟩⟩
  rw [subadditiveMinorant_def]
  refine le_csInf (coverSet_nonempty w₂ H) ?_
  rintro _ ⟨n, F, rfl, rfl⟩
  exact hsand n F

/-- **Theorem 1.2 (Third Step, minorant bound)** (`\label{Tq}`, lines 251--267): for an
`ε`-approximately subadditive non-negative weight `w` (`0 ≤ ε`), there exists a non-negative
subadditive minorant `wBar` satisfying `w(H) - ε ≤ wBar(H) ≤ w(H)` for all `H` and
`weightSupNorm (w - wBar) ≤ ε`. -/
theorem exists_subadditive_minorant_close [Nonempty V] {w : NonemptySubgraph G → ℝ}
    (hw : IsNonnegWeight w) {ε : ℝ} (happrox : IsApproxSubadditive w ε) (hε : 0 ≤ ε) :
    ∃ wBar : NonemptySubgraph G → ℝ,
      IsNonnegWeight wBar ∧ IsSubadditiveWeight wBar ∧
        (∀ H : NonemptySubgraph G, w H - ε ≤ wBar H ∧ wBar H ≤ w H) ∧
        weightSupNorm (fun H ↦ w H - wBar H) ≤ ε := by
  let w₁ : NonemptySubgraph G → ℝ := fun H ↦ max 0 (w H - ε)
  have hsand : ∀ (n : ℕ) (F : Fin (n + 1) → NonemptySubgraph G),
      w₁ (NonemptySubgraph.iSup F) ≤ ∑ i, w (F i) := by
    intro n F
    refine max_le (Finset.sum_nonneg fun i _ ↦ isNonnegWeight_iff.mp hw (F i)) ?_
    linarith [isApproxSubadditive_iff.mp happrox n F]
  obtain ⟨wBar, hwBar_nonneg, hwBar_sub, hbetween⟩ := subadditive_sandwich hw hsand
  refine ⟨wBar, hwBar_nonneg, hwBar_sub, fun H ↦ ?_, ?_⟩
  · exact ⟨(le_max_right 0 (w H - ε)).trans (hbetween H).1, (hbetween H).2⟩
  · refine weightSupNorm_le_of_forall_abs_le fun H ↦ ?_
    rw [abs_sub_le_iff]
    have hlo : w H - ε ≤ wBar H := (le_max_right 0 (w H - ε)).trans (hbetween H).1
    have hhi : wBar H ≤ w H := (hbetween H).2
    constructor <;> linarith

/-- **Theorem 1.2** (`\label{Tq}`, line 203): for an `ε`-approximately subadditive non-negative
weight `w` (`0 < ε`), shifting the subadditive minorant by `ε / 2` yields a strictly positive
subadditive weight `wBar` satisfying `weightSupNorm (w - wBar) < ε` (in fact `≤ ε / 2`). -/
theorem exists_subadditive_strict_close [Nonempty V] {w : NonemptySubgraph G → ℝ}
    (hw : IsNonnegWeight w) {ε : ℝ} (happrox : IsApproxSubadditive w ε) (hε : 0 < ε) :
    ∃ wBar : NonemptySubgraph G → ℝ,
      IsPosWeight wBar ∧ IsSubadditiveWeight wBar ∧
        (∀ H : NonemptySubgraph G, |w H - wBar H| ≤ ε / 2) ∧
        weightSupNorm (fun H ↦ w H - wBar H) < ε := by
  obtain ⟨w₀, hw₀_nonneg, hw₀_sub, hbounds, _⟩ :=
    exists_subadditive_minorant_close hw happrox (le_of_lt hε)
  let wBar : NonemptySubgraph G → ℝ := fun H ↦ w₀ H + ε / 2
  have hwBar_pos : IsPosWeight wBar := by
    rw [isPosWeight_iff]
    intro H
    have h0 : 0 ≤ w₀ H := isNonnegWeight_iff.mp hw₀_nonneg H
    dsimp [wBar]
    linarith
  have hwBar_sub : IsSubadditiveWeight wBar := by
    rw [isSubadditiveWeight_iff_binary]
    intro H₁ H₂
    have hsub := hw₀_sub.sup_le H₁ H₂
    dsimp [wBar]
    linarith
  have habs : ∀ H : NonemptySubgraph G, |w H - wBar H| ≤ ε / 2 := by
    intro H
    rw [abs_sub_le_iff]
    obtain ⟨hlo, hhi⟩ := hbounds H
    dsimp [wBar]
    constructor <;> linarith
  refine ⟨wBar, hwBar_pos, hwBar_sub, habs, ?_⟩
  exact (weightSupNorm_le_of_forall_abs_le habs).trans_lt (by linarith)

end SubadditiveStability

end Papers.arxiv_2602_03880
