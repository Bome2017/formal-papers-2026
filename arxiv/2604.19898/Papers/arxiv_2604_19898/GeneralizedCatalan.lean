module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Narayana
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2604_19898.SecondaryStructures

import PaperLib.Combinatorics.Analytic.LagrangeInversion

/-!
# Generalized Catalan Numbers, Generating Series, `P`-Recurrence, and Narayana Sums

Formalizes the enumerative and algebraic properties of the generalized Catalan numbers `a_l`
(`OEIS A004148`) from Section 1 of `arXiv:2604.19898v2`: equality with the cardinality of
Waterman RNA secondary structures, the convolution recurrence (`\eqref{conv-A}`), initial
values `a_0, ..., a_{10}`, the quadratic functional equation and radical generating function
for `A(q)`, the `5`-term `P`-recurrence (`\eqref{Prec-A}`), the Narayana/binomial closed
formulas (`\eqref{al}`, `\eqref{narayana}`), and concrete counterexamples for the index-shift
and prefactor typos in `\eqref{al}` and `\eqref{narayana}`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_19898.rnaCount`, `Papers.arxiv_2604_19898.rnaSeries`: generalized
  Catalan sequence `a_l` (`OEIS A004148`) and its formal generating series `A(q) ∈ ℤ⟦q⟧`.
* `Papers.arxiv_2604_19898.card_rnaSecondaryStructure_eq_rnaCount`,
  `Papers.arxiv_2604_19898.nat_card_rnaSecondaryStructure_eq_rnaCount`,
  `Papers.arxiv_2604_19898.rnaCount_succ`,
  `Papers.arxiv_2604_19898.rnaCount_initial_values`: enumeration of Waterman RNA secondary
  structures, convolution recurrence `\eqref{conv-A}`, positivity, and values `a_0, ..., a_{10}`.
* `Papers.arxiv_2604_19898.rnaSeries_quadratic_eq`,
  `Papers.arxiv_2604_19898.two_mul_X_sq_mul_rnaSeries_eq_sub_posSqrt`,
  `Papers.arxiv_2604_19898.rnaCount_pRecurrence`: quadratic functional equation, radical
  generating function formula over `ℚ⟦X⟧`, and `5`-term `P`-recurrence `\eqref{Prec-A}`.
* `Papers.arxiv_2604_19898.sum_narayanaNumber_eq_catalan`,
  `Papers.arxiv_2604_19898.rnaCount_cast_rat_eq_sum_choose`,
  `Papers.arxiv_2604_19898.rnaCount_eq_sum_narayanaNumber`,
  `Papers.arxiv_2604_19898.rnaCount_sub_one_cast_rat_eq_sum_choose`,
  `Papers.arxiv_2604_19898.rnaCount_sub_one_eq_sum_narayanaNumber`: Narayana row-sum
  identity and shifted/unshifted binomial and Narayana closed formulas.
* `Papers.arxiv_2604_19898.rnaCount_three_ne_unshifted_sum`,
  `Papers.arxiv_2604_19898.narayanaNumber_three_two_ne_div_k`: concrete discrepancy witnesses
  for `\eqref{al}` and `\eqref{narayana}`.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\label{prop-conv}` & `\eqref{conv-A}` (L279–287, L351–359): `rnaCount`, `rnaSeries`,
    `rnaCount_succ`, `rnaCount_initial_values`, `rnaSeries_quadratic_eq`,
    `two_mul_X_sq_mul_rnaSeries_eq_sub_posSqrt`.
  - `\label{prop-rec}` & `\eqref{Prec-A}` (L360–363): `rnaCount_pRecurrence`.
  - `\label{prop-expl}`, `\eqref{al}`, & `\eqref{narayana}` (L364–371):
    `sum_narayanaNumber_eq_catalan`, `rnaCount_eq_sum_narayanaNumber`,
    `rnaCount_cast_rat_eq_sum_choose`, `rnaCount_sub_one_cast_rat_eq_sum_choose`,
    `rnaCount_sub_one_eq_sum_narayanaNumber`.
  - `\label{prop-enum}` (L377): `card_rnaSecondaryStructure_eq_rnaCount`,
    `nat_card_rnaSecondaryStructure_eq_rnaCount`.

## Formalization notes

* Equation `\eqref{al}` (`q-metallic_AX_2026-09-24.tex:366`, still retained in `v2`, and
  `q-metallic_AX_2026-04-21.tex:372` in `v1`) writes `\sum_{k=1}^{\lfloor l/2 \rfloor}`
  `N(l - k, k)` with an extra `(-1)^l` sign for `a_l`, whereas that sum equals `a_{l - 1}` for
  `l ≥ 2` (`a_l` has `l + 1` in place of `l`, witnessed at `l = 3` by
  `rnaCount_three_ne_unshifted_sum`).
* In `arXiv:2604.19898v1` (`q-metallic_AX_2026-04-21.tex:375-376`), `\eqref{narayana}` printed
  `N(j, k) = (1 / k) C(j, k) C(j, k - 1)` instead of `(1 / j) C(j, k) C(j, k - 1)` (and
  `\eqref{Prec-A}` at `q-metallic_AX_2026-04-21.tex:369` omitted `= 0`). Both were fixed in
  toplevel `arXiv:2604.19898v2` (`q-metallic_AX_2026-09-24.tex:362, 370`);
  `narayanaNumber_three_two_ne_div_k` is retained as a verified witness of the `v1` slip.
-/

public section

open Finset
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2604_19898

open scoped Papers.arxiv_2604_19898

/-! ### Generalized Catalan sequence `a_l` and convolution recurrence -/

/-- The generalized Catalan number `a_l` (`OEIS A004148`), defined as the number of peakless
Motzkin paths of length `l`. -/
def rnaCount (l : ℕ) : ℕ :=
  Fintype.card (PeaklessMotzkinPath l)

/-- Definitional expansion of `rnaCount`. -/
theorem rnaCount_def (l : ℕ) : rnaCount l = Fintype.card (PeaklessMotzkinPath l) := by
  rfl

/-- Enumerative interpretation: `rnaCount l` equals the number of Waterman RNA secondary
structures of size `l`. -/
theorem card_rnaSecondaryStructure_eq_rnaCount (l : ℕ) [Fintype (RNASecondaryStructure l)] :
    Fintype.card (RNASecondaryStructure l) = rnaCount l := by
  rw [rnaCount_def]
  exact Fintype.card_congr (rnaToPeaklessMotzkinEquiv l)

/-- Enumerative interpretation via `Nat.card`: `Nat.card (RNASecondaryStructure l)` equals
`rnaCount l` without requiring a `Fintype` instance on `RNASecondaryStructure l`. -/
theorem nat_card_rnaSecondaryStructure_eq_rnaCount (l : ℕ) :
    Nat.card (RNASecondaryStructure l) = rnaCount l := by
  rw [rnaCount_def, Nat.card_congr (rnaToPeaklessMotzkinEquiv l), Nat.card_eq_fintype_card]

@[simp, grind =]
theorem rnaCount_zero : rnaCount 0 = 1 := by
  rw [rnaCount_def]
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨.nil 0, by rw [isPeaklessPath_iff]; intro t; exact t.elim0⟩,
    fun ⟨ω, _⟩ ↦ Subtype.ext (Combinatorics.MotzkinPath.step_injective (funext fun t ↦ t.elim0))⟩

@[simp, grind =]
theorem rnaCount_one : rnaCount 1 = 1 := by
  rw [rnaCount_def]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨.cons .level rfl (.nil 0), by decide⟩, fun ⟨ω, _⟩ ↦ ?_⟩
  apply Subtype.ext; apply Combinatorics.MotzkinPath.step_injective; funext i
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  have h0 : ω.height (0 : Fin 1).castSucc = 0 := ω.height_zero
  have h1 : ω.height (0 : Fin 1).succ = 0 := ω.height_last
  have hs := step_height_eq ω 0
  cases h : ω.step 0 with
  | level => rfl
  | up => have := hs.1 h; omega
  | down => have := hs.2.2 h; omega

private def firstReturnLevel {l : ℕ} (ω : PeaklessMotzkinPath (l + 1))
    (hs0 : ω.1.step 0 = .level) : PeaklessMotzkinPath l :=
  have h0 : ω.1.height (0 : Fin (l + 1)).castSucc = 0 := ω.1.height_zero
  have h1 : ω.1.height (0 : Fin (l + 1)).succ = 0 := by
    have := (step_height_eq ω.1 0).2.1 hs0; omega
  ⟨motzkinOfStepHeight (fun i ↦ ω.1.step i.succ) (fun i ↦ ω.1.height i.succ)
    h1 ω.1.height_last (fun i ↦ ω.1.nextHeight?_height_castSucc i.succ), by
      rw [isPeaklessPath_iff]; intro t ht ⟨hu, hd⟩
      rw [step_motzkinOfStepHeight] at hu hd
      exact (isPeaklessPath_iff ω.1).mp ω.2 t.succ (Nat.succ_lt_succ ht) ⟨hu, hd⟩⟩

private theorem step_firstReturnLevel {l : ℕ} (ω : PeaklessMotzkinPath (l + 1))
    (hs0 : ω.1.step 0 = .level) (i : Fin l) :
    (firstReturnLevel ω hs0).1.step i = ω.1.step i.succ := by
  exact step_motzkinOfStepHeight _ _ _ _ _ i

private def firstReturnOut {l : ℕ} (ω : PeaklessMotzkinPath (l + 1)) (hs0 : ω.1.step 0 = .up)
    (b : Fin (l + 1)) (hb : IsMatchedPair ω.1 0 b) :
    PeaklessMotzkinPath (l - b.1) :=
  have hbl : b.1 ≤ l := Nat.le_of_lt_succ b.2
  have hstep_b : ω.1.step b = .down := ((isMatchedPair_iff ω.1 0 b).mp hb).2.2.1
  ⟨motzkinOfStepHeight (fun i ↦ ω.1.step ⟨b.1 + 1 + i.1, by omega⟩)
    (fun i ↦ ω.1.height ⟨b.1 + 1 + i.1, by omega⟩)
    (by
      have hdn := (step_height_eq ω.1 b).2.2 hstep_b
      have h1 : ω.1.height (0 : Fin (l + 1)).succ = 1 := by
        have h0 : ω.1.height (0 : Fin (l + 1)).castSucc = 0 := ω.1.height_zero
        have := (step_height_eq ω.1 0).1 hs0; omega
      have heq_b : ω.1.height (0 : Fin (l + 1)).succ = ω.1.height b.castSucc :=
        ((isMatchedPair_iff ω.1 0 b).mp hb).2.2.2.1
      have hb_idx : (⟨b.1 + 1 + (0 : Fin (l - b.1 + 1)).1, by omega⟩ : Fin (l + 2)) = b.succ :=
        Fin.ext (by simp)
      rw [hb_idx]; omega)
    (by
      have hl_idx : (⟨b.1 + 1 + (Fin.last (l - b.1)).1, by omega⟩ : Fin (l + 2)) =
          Fin.last (l + 1) := Fin.ext (by simp; omega)
      rw [hl_idx]; exact ω.1.height_last)
    (fun i ↦ ω.1.nextHeight?_height_castSucc ⟨b.1 + 1 + i.1, by omega⟩), by
      rw [isPeaklessPath_iff]; intro t ht ⟨hu, hd⟩
      rw [step_motzkinOfStepHeight] at hu hd
      have ht' : b.1 + 1 + t.1 + 1 < l + 1 := by omega
      have heq : (⟨b.1 + 1 + (⟨t.1 + 1, ht⟩ : Fin (l - b.1)).1, by omega⟩ : Fin (l + 1)) =
          ⟨b.1 + 1 + t.1 + 1, ht'⟩ := Fin.ext (by dsimp; omega)
      exact (isPeaklessPath_iff ω.1).mp ω.2 ⟨b.1 + 1 + t.1, by omega⟩ ht' ⟨hu, heq ▸ hd⟩⟩

private theorem step_firstReturnOut {l : ℕ} (ω : PeaklessMotzkinPath (l + 1))
    (hs0 : ω.1.step 0 = .up) (b : Fin (l + 1)) (hb : IsMatchedPair ω.1 0 b)
    (i : Fin (l - b.1)) :
    (firstReturnOut ω hs0 b hb).1.step i =
      ω.1.step ⟨b.1 + 1 + i.1, by have := Nat.le_of_lt_succ b.2; omega⟩ := by
  exact step_motzkinOfStepHeight _ _ _ _ _ i

private def firstReturnIn {l : ℕ} (ω : PeaklessMotzkinPath (l + 1)) (hs0 : ω.1.step 0 = .up)
    (b : Fin (l + 1)) (hb : IsMatchedPair ω.1 0 b) :
    PeaklessMotzkinPath (l - 1 - (l - b.1)) :=
  have hb2 : 2 ≤ b.1 := matchedPair_dist_two_le ω hb
  have hbl : b.1 ≤ l := Nat.le_of_lt_succ b.2
  have heq_b : ω.1.height (0 : Fin (l + 1)).succ = ω.1.height b.castSucc :=
    ((isMatchedPair_iff ω.1 0 b).mp hb).2.2.2.1
  have hmin_b : ∀ k : Fin (l + 2), (0 : Fin (l + 1)).succ ≤ k → k ≤ b.castSucc →
      ω.1.height (0 : Fin (l + 1)).succ ≤ ω.1.height k :=
    ((isMatchedPair_iff ω.1 0 b).mp hb).2.2.2.2
  have h1_eq : ω.1.height (0 : Fin (l + 1)).succ = 1 := by
    have h0 : ω.1.height (0 : Fin (l + 1)).castSucc = 0 := ω.1.height_zero
    have := (step_height_eq ω.1 0).1 hs0; omega
  ⟨motzkinOfStepHeight (fun i ↦ ω.1.step ⟨1 + i.1, by omega⟩)
    (fun i ↦ ω.1.height ⟨1 + i.1, by omega⟩ - 1)
    (by
      have hidx : (⟨1 + (0 : Fin (l - 1 - (l - b.1) + 1)).1, by omega⟩ : Fin (l + 2)) =
          (0 : Fin (l + 1)).succ := Fin.ext (by simp)
      rw [hidx]; omega)
    (by
      have hidx : (⟨1 + (Fin.last (l - 1 - (l - b.1))).1, by omega⟩ : Fin (l + 2)) =
          b.castSucc := Fin.ext (by simp; omega)
      rw [hidx]; omega)
    (fun i ↦ by
      have hi_lt : i.1 < l - 1 - (l - b.1) := i.isLt
      have h0s : ((0 : Fin (l + 1)).succ : ℕ) = 1 := rfl
      have hbc : (b.castSucc : ℕ) = b.1 := rfl
      let t' : Fin (l + 1) := ⟨1 + i.1, by omega⟩
      have hge1 : 1 ≤ ω.1.height t'.castSucc := by
        have := hmin_b t'.castSucc (Fin.le_def.mpr (by rw [h0s]; simp [t']))
          (Fin.le_def.mpr (by rw [hbc]; simp [t']; omega)); omega
      have hge2 : 1 ≤ ω.1.height t'.succ := by
        have := hmin_b t'.succ (Fin.le_def.mpr (by rw [h0s]; dsimp [t']; omega))
          (Fin.le_def.mpr (by rw [hbc]; simp [t']; omega)); omega
      have hsh := step_height_eq ω.1 t'
      have hcs : (⟨1 + i.castSucc.1, by omega⟩ : Fin (l + 2)) = t'.castSucc :=
        Fin.ext (by simp [t'])
      have hsc : (⟨1 + i.succ.1, by omega⟩ : Fin (l + 2)) = t'.succ :=
        Fin.ext (by simp [t']; omega)
      have hst_idx : (⟨1 + i.1, by omega⟩ : Fin (l + 1)) = t' := rfl
      rw [hcs, hsc, hst_idx]
      cases hst : ω.1.step t' with
      | up => have h := hsh.1 hst; rw [Combinatorics.MotzkinStep.nextHeight?_up]; congr 1; omega
      | level =>
        have h := hsh.2.1 hst; rw [Combinatorics.MotzkinStep.nextHeight?_level]; congr 1; omega
      | down =>
        have h := hsh.2.2 hst
        rw [Combinatorics.MotzkinStep.nextHeight?_down, ite_eq_right_iff.mpr (by omega)]
        congr 1; omega), by
      rw [isPeaklessPath_iff]; intro t ht ⟨hu, hd⟩
      rw [step_motzkinOfStepHeight] at hu hd
      have ht' : 1 + t.1 + 1 < l + 1 := by omega
      have heq : (⟨1 + (⟨t.1 + 1, ht⟩ : Fin (l - 1 - (l - b.1))).1, by omega⟩ : Fin (l + 1)) =
          ⟨1 + t.1 + 1, ht'⟩ := Fin.ext (by dsimp; omega)
      exact (isPeaklessPath_iff ω.1).mp ω.2 ⟨1 + t.1, by omega⟩ ht' ⟨hu, heq ▸ hd⟩⟩

private theorem step_firstReturnIn {l : ℕ} (ω : PeaklessMotzkinPath (l + 1))
    (hs0 : ω.1.step 0 = .up) (b : Fin (l + 1)) (hb : IsMatchedPair ω.1 0 b)
    (i : Fin (l - 1 - (l - b.1))) :
    (firstReturnIn ω hs0 b hb).1.step i =
      ω.1.step ⟨1 + i.1, by have := Nat.le_of_lt_succ b.2; omega⟩ := by
  exact step_motzkinOfStepHeight _ _ _ _ _ i

private noncomputable def firstReturnFwd {l : ℕ}
    (ω : PeaklessMotzkinPath (l + 1)) :
    PeaklessMotzkinPath l ⊕
      Σ j : Fin (l - 1), PeaklessMotzkinPath j × PeaklessMotzkinPath (l - 1 - j) :=
  match hs0 : ω.1.step 0 with
  | .down => by
    exfalso
    have h0 : ω.1.height (0 : Fin (l + 1)).castSucc = 0 := ω.1.height_zero
    have := (step_height_eq ω.1 0).2.2 hs0; omega
  | .level => Sum.inl (firstReturnLevel ω hs0)
  | .up => by
    let b := Classical.choose (exists_matchedPair_of_step_up ω.1 hs0)
    have hb : IsMatchedPair ω.1 0 b :=
      Classical.choose_spec (exists_matchedPair_of_step_up ω.1 hs0)
    have hb2 : 2 ≤ b.1 := matchedPair_dist_two_le ω hb
    have hbl : b.1 ≤ l := Nat.le_of_lt_succ b.2
    exact Sum.inr ⟨⟨l - b.1, by omega⟩, firstReturnOut ω hs0 b hb, firstReturnIn ω hs0 b hb⟩

private def spliceStep {l : ℕ} (j : Fin (l - 1))
    (ω_out : PeaklessMotzkinPath j) (ω_in : PeaklessMotzkinPath (l - 1 - j))
    (t : Fin (l + 1)) : Combinatorics.MotzkinStep :=
  if ht0 : t.1 = 0 then .up
  else if htb : t.1 < l - j.1 then ω_in.1.step ⟨t.1 - 1, by omega⟩
  else if hteq : t.1 = l - j.1 then .down
  else ω_out.1.step ⟨t.1 - (l - j.1) - 1, by
    have hj : j.1 < l - 1 := j.isLt
    have ht : t.1 < l + 1 := t.isLt
    omega⟩

private def spliceHeight {l : ℕ} (j : Fin (l - 1))
    (ω_out : PeaklessMotzkinPath j) (ω_in : PeaklessMotzkinPath (l - 1 - j))
    (k : Fin (l + 2)) : ℕ :=
  if hk0 : k.1 = 0 then 0
  else if hkb : k.1 ≤ l - j.1 then ω_in.1.height ⟨k.1 - 1, by omega⟩ + 1
  else ω_out.1.height ⟨k.1 - (l - j.1) - 1, by
    have hj : j.1 < l - 1 := j.isLt
    have hk : k.1 < l + 2 := k.isLt
    omega⟩

private theorem spliceHeight_zero {l : ℕ} (j : Fin (l - 1))
    (ω_out : PeaklessMotzkinPath j) (ω_in : PeaklessMotzkinPath (l - 1 - j)) :
    spliceHeight j ω_out ω_in 0 = 0 := by
  simp [spliceHeight]

private theorem sigma_pair_eq {m n : ℕ} {j₁ j₂ : Fin m}
    {a₁ : PeaklessMotzkinPath j₁} {b₁ : PeaklessMotzkinPath (n - j₁)}
    {a₂ : PeaklessMotzkinPath j₂} {b₂ : PeaklessMotzkinPath (n - j₂)}
    (hj : j₁ = j₂)
    (ha : ∀ i : Fin j₂.1, a₁.1.step ⟨i.1, hj ▸ i.2⟩ = a₂.1.step i)
    (hb : ∀ i : Fin (n - j₂.1),
      b₁.1.step ⟨i.1, by subst hj; exact i.2⟩ = b₂.1.step i) :
    (⟨j₁, a₁, b₁⟩ : Σ k : Fin m, PeaklessMotzkinPath k × PeaklessMotzkinPath (n - k)) =
      ⟨j₂, a₂, b₂⟩ := by
  subst hj
  congr 2
  · exact Subtype.ext (Combinatorics.MotzkinPath.step_injective (funext ha))
  · exact Subtype.ext (Combinatorics.MotzkinPath.step_injective (funext hb))

private def splicePath {l : ℕ} (j : Fin (l - 1))
    (ω_out : PeaklessMotzkinPath j) (ω_in : PeaklessMotzkinPath (l - 1 - j)) :
    PeaklessMotzkinPath (l + 1) := by
  have hj_lt : j.1 < l - 1 := j.isLt
  have hb2 : 2 ≤ l - j.1 := by omega
  refine ⟨motzkinOfStepHeight (spliceStep j ω_out ω_in) (spliceHeight j ω_out ω_in)
    (spliceHeight_zero j ω_out ω_in) ?_ ?_, ?_⟩
  · simp only [spliceHeight, Fin.val_last]
    rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega)]
    have hidx : (⟨l + 1 - (l - j.1) - 1, by omega⟩ : Fin (j.1 + 1)) = Fin.last j :=
      Fin.ext (by simp; omega)
    rw [hidx]; exact ω_out.1.height_last
  · intro t
    have ht_lt : t.1 < l + 1 := t.isLt
    simp only [spliceStep, spliceHeight, Fin.val_castSucc, Fin.val_succ]
    by_cases ht0 : t.1 = 0
    · rw [dite_eq_left ht0, dite_eq_left ht0, dite_eq_right (by omega : ¬ t.1 + 1 = 0),
        dite_eq_left (by omega : t.1 + 1 ≤ l - j.1)]
      have hidx : (⟨t.1 + 1 - 1, by omega⟩ : Fin (l - 1 - j.1 + 1)) = 0 :=
        Fin.ext (by simp [ht0])
      rw [hidx, ω_in.1.height_zero]; rfl
    · by_cases htb : t.1 < l - j.1
      · rw [dite_eq_right ht0, dite_eq_right ht0, dite_eq_right (by omega : ¬ t.1 + 1 = 0),
          dite_eq_left htb, dite_eq_left (by omega : t.1 ≤ l - j.1),
          dite_eq_left (by omega : t.1 + 1 ≤ l - j.1)]
        let idx : Fin (l - 1 - j.1) := ⟨t.1 - 1, by omega⟩
        have hsh := step_height_eq ω_in.1 idx
        have hc : (⟨t.1 - 1, by omega⟩ : Fin (l - 1 - j.1 + 1)) = idx.castSucc :=
          Fin.ext (by simp [idx])
        have hs' : (⟨t.1 + 1 - 1, by omega⟩ : Fin (l - 1 - j.1 + 1)) = idx.succ :=
          Fin.ext (by simp [idx]; omega)
        have hst_idx : (⟨t.1 - 1, by omega⟩ : Fin (l - 1 - j.1)) = idx := rfl
        rw [hc, hs', hst_idx]
        cases hst : ω_in.1.step idx with
        | up => simp [hsh.1 hst]
        | level => simp [hsh.2.1 hst]
        | down => simp [← hsh.2.2 hst]
      · by_cases hteq : t.1 = l - j.1
        · rw [dite_eq_right ht0, dite_eq_right ht0, dite_eq_right (by omega : ¬ t.1 + 1 = 0),
            dite_eq_right htb, dite_eq_left (by omega : t.1 ≤ l - j.1),
            dite_eq_left hteq, dite_eq_right (by omega : ¬ t.1 + 1 ≤ l - j.1)]
          have h1 : (⟨t.1 - 1, by omega⟩ : Fin (l - 1 - j.1 + 1)) =
              Fin.last (l - 1 - j.1) := Fin.ext (by simp; omega)
          have h2 : (⟨t.1 + 1 - (l - j.1) - 1, by omega⟩ : Fin (j.1 + 1)) = 0 :=
            Fin.ext (by simp; omega)
          rw [h1, ω_in.1.height_last, h2, ω_out.1.height_zero]; rfl
        · rw [dite_eq_right ht0, dite_eq_right ht0, dite_eq_right (by omega : ¬ t.1 + 1 = 0),
            dite_eq_right htb, dite_eq_right (by omega : ¬ t.1 ≤ l - j.1),
            dite_eq_right hteq, dite_eq_right (by omega : ¬ t.1 + 1 ≤ l - j.1)]
          let idx : Fin j.1 := ⟨t.1 - (l - j.1) - 1, by omega⟩
          have hc : (⟨t.1 - (l - j.1) - 1, by omega⟩ : Fin (j.1 + 1)) = idx.castSucc :=
            Fin.ext (by simp [idx])
          have hs' : (⟨t.1 + 1 - (l - j.1) - 1, by omega⟩ : Fin (j.1 + 1)) = idx.succ :=
            Fin.ext (by simp [idx]; omega)
          have hst_idx : (⟨t.1 - (l - j.1) - 1, by omega⟩ : Fin j.1) = idx := rfl
          rw [hc, hs', hst_idx]; exact ω_out.1.nextHeight?_height_castSucc idx
  · rw [isPeaklessPath_iff]; intro t ht ⟨hu, hd⟩
    have ht_lt : t.1 < l + 1 := t.isLt
    rw [step_motzkinOfStepHeight] at hu hd
    simp only [spliceStep] at hu hd
    by_cases ht0 : t.1 = 0
    · rw [dite_eq_right (by omega : ¬ t.1 + 1 = 0),
        dite_eq_left (by omega : t.1 + 1 < l - j.1)] at hd
      have h0 : ω_in.1.height (⟨0, by omega⟩ : Fin (l - 1 - j.1)).castSucc = 0 :=
        ω_in.1.height_zero
      have heq : (⟨t.1 + 1 - 1, by omega⟩ : Fin (l - 1 - j.1)) =
          ⟨0, by omega⟩ := Fin.ext (by simp [ht0])
      rw [heq] at hd
      have := (step_height_eq ω_in.1 ⟨0, by omega⟩).2.2 hd; omega
    · by_cases htb1 : t.1 + 1 < l - j.1
      · rw [dite_eq_right ht0, dite_eq_left (by omega : t.1 < l - j.1)] at hu
        rw [dite_eq_right (by omega : ¬ t.1 + 1 = 0), dite_eq_left htb1] at hd
        have heq : (⟨t.1 + 1 - 1, by omega⟩ : Fin (l - 1 - j.1)) =
            ⟨(t.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        exact (isPeaklessPath_iff ω_in.1).mp ω_in.2 ⟨t.1 - 1, by omega⟩ (by dsimp; omega)
          ⟨hu, heq ▸ hd⟩
      · by_cases htb : t.1 < l - j.1
        · rw [dite_eq_right ht0, dite_eq_left htb] at hu
          let idx : Fin (l - 1 - j.1) := ⟨t.1 - 1, by omega⟩
          have hup := (step_height_eq ω_in.1 idx).1 hu
          have hlast : idx.succ = Fin.last (l - 1 - j.1) := Fin.ext (by simp [idx]; omega)
          rw [hlast, ω_in.1.height_last] at hup; omega
        · by_cases hteq : t.1 = l - j.1
          · rw [dite_eq_right ht0, dite_eq_right htb, dite_eq_left hteq] at hu
            cases hu
          · rw [dite_eq_right ht0, dite_eq_right htb, dite_eq_right hteq] at hu
            rw [dite_eq_right (by omega : ¬ t.1 + 1 = 0),
              dite_eq_right htb1, dite_eq_right (by omega : ¬ t.1 + 1 = l - j.1)] at hd
            have heq : (⟨t.1 + 1 - (l - j.1) - 1, by omega⟩ : Fin j.1) =
                ⟨(t.1 - (l - j.1) - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
            exact (isPeaklessPath_iff ω_out.1).mp ω_out.2
              ⟨t.1 - (l - j.1) - 1, by omega⟩ (by dsimp; omega) ⟨hu, heq ▸ hd⟩

private theorem step_splicePath {l : ℕ} (j : Fin (l - 1))
    (ω_out : PeaklessMotzkinPath j) (ω_in : PeaklessMotzkinPath (l - 1 - j)) (t : Fin (l + 1)) :
    (splicePath j ω_out ω_in).1.step t = spliceStep j ω_out ω_in t := by
  exact step_motzkinOfStepHeight _ _ _ _ _ t

private theorem height_splicePath {l : ℕ} (j : Fin (l - 1))
    (ω_out : PeaklessMotzkinPath j) (ω_in : PeaklessMotzkinPath (l - 1 - j)) (k : Fin (l + 2)) :
    (splicePath j ω_out ω_in).1.height k = spliceHeight j ω_out ω_in k := by
  exact height_motzkinOfStepHeight _ _ _ _ _ k

private def firstReturnBwd {l : ℕ} :
    PeaklessMotzkinPath l ⊕
      (Σ j : Fin (l - 1), PeaklessMotzkinPath j × PeaklessMotzkinPath (l - 1 - j)) →
    PeaklessMotzkinPath (l + 1)
  | Sum.inl ω₀ =>
    ⟨.cons .level rfl ω₀.1, by
      rw [isPeaklessPath_iff]; intro t ht ⟨hu, hd⟩
      cases t using Fin.cases with
      | zero => cases hu
      | succ i => exact (isPeaklessPath_iff ω₀.1).mp ω₀.2 i (Nat.lt_of_succ_lt_succ ht) ⟨hu, hd⟩⟩
  | Sum.inr ⟨j, ω_out, ω_in⟩ => splicePath j ω_out ω_in

/-- Convolution recurrence for `rnaCount`: for all `l ≥ 1`,
`a_{l + 1} = a_l + ∑_{j = 0}^{l - 2} a_j * a_{l - 1 - j}`. -/
theorem rnaCount_succ {l : ℕ} (hl : 1 ≤ l) :
    rnaCount (l + 1) =
      rnaCount l + ∑ j ∈ Finset.range (l - 1), rnaCount j * rnaCount (l - 1 - j) := by
  have heq : PeaklessMotzkinPath (l + 1) ≃
      PeaklessMotzkinPath l ⊕
        Σ j : Fin (l - 1), PeaklessMotzkinPath j × PeaklessMotzkinPath (l - 1 - j) :=
    { toFun := firstReturnFwd
      invFun := firstReturnBwd
      left_inv := fun ω ↦ by
        apply Subtype.ext; apply Combinatorics.MotzkinPath.step_injective; funext i
        unfold firstReturnFwd
        split
        · rename_i hs0; exfalso
          have h0 : ω.1.height (0 : Fin (l + 1)).castSucc = 0 := ω.1.height_zero
          have := (step_height_eq ω.1 0).2.2 hs0; omega
        · rename_i hs0
          cases i using Fin.cases with
          | zero => exact hs0.symm
          | succ k =>
            have hcons := Combinatorics.MotzkinPath.step_cons_succ .level
              (show Combinatorics.MotzkinStep.nextHeight? 0 .level = some 0 from rfl)
              (firstReturnLevel ω hs0).1 k
            change (Combinatorics.MotzkinPath.cons .level
              (show Combinatorics.MotzkinStep.nextHeight? 0 .level = some 0 from rfl)
              (firstReturnLevel ω hs0).1).step k.succ = ω.1.step k.succ
            rw [hcons, step_firstReturnLevel]
        · rename_i hs0
          let b := Classical.choose (exists_matchedPair_of_step_up ω.1 hs0)
          have hb : IsMatchedPair ω.1 0 b :=
            Classical.choose_spec (exists_matchedPair_of_step_up ω.1 hs0)
          obtain ⟨_, _, hstep_b, _, _⟩ := (isMatchedPair_iff ω.1 0 b).mp hb
          have hb2 : 2 ≤ b.1 := matchedPair_dist_two_le ω hb
          have hbl : b.1 ≤ l := Nat.le_of_lt_succ b.2
          have hi_lt : i.1 < l + 1 := i.isLt
          change (splicePath ⟨l - b.1, by omega⟩ (firstReturnOut ω hs0 b hb)
            (firstReturnIn ω hs0 b hb)).1.step i = ω.1.step i
          rw [step_splicePath]
          dsimp only [spliceStep]
          split_ifs with h1 h2 h3
          · have hi : i = 0 := Fin.ext h1; subst hi; exact hs0.symm
          · rw [step_firstReturnIn]; congr 1; ext; simp; omega
          · have hib : i = b := Fin.ext (by omega); rw [hib, hstep_b]
          · rw [step_firstReturnOut]; congr 1; ext; simp; omega
      right_inv := by
        rintro (ω₀ | ⟨j, ω_out, ω_in⟩)
        · let ω := firstReturnBwd (Sum.inl ω₀)
          have hs0 : ω.1.step 0 = .level :=
            Combinatorics.MotzkinPath.step_cons_zero .level rfl ω₀.1
          change firstReturnFwd ω = Sum.inl ω₀
          unfold firstReturnFwd
          split
          · rename_i hbad; rw [hs0] at hbad; cases hbad
          · refine congrArg Sum.inl (Subtype.ext (Combinatorics.MotzkinPath.step_injective ?_))
            funext i
            rw [step_firstReturnLevel]
            exact Combinatorics.MotzkinPath.step_cons_succ .level
              (show Combinatorics.MotzkinStep.nextHeight? 0 .level = some 0 from rfl) ω₀.1 i
          · rename_i hbad; rw [hs0] at hbad; cases hbad
        · let ω := firstReturnBwd (Sum.inr ⟨j, ω_out, ω_in⟩)
          have hj_lt : j.1 < l - 1 := j.isLt
          have hs0 : ω.1.step 0 = .up := by
            change (splicePath j ω_out ω_in).1.step 0 = .up
            rw [step_splicePath]; simp [spliceStep]
          let b_idx : Fin (l + 1) := ⟨l - j.1, by omega⟩
          have hmp : IsMatchedPair ω.1 0 b_idx := by
            rw [isMatchedPair_iff]
            refine ⟨Fin.lt_def.mpr (by simp [b_idx]; omega), hs0, ?_, ?_, ?_⟩
            · change (splicePath j ω_out ω_in).1.step b_idx = .down
              rw [step_splicePath]; simp only [spliceStep, b_idx]
              split_ifs <;> first | omega | rfl
            · change (splicePath j ω_out ω_in).1.height (0 : Fin (l + 1)).succ =
                (splicePath j ω_out ω_in).1.height b_idx.castSucc
              rw [height_splicePath, height_splicePath]
              simp only [spliceHeight, b_idx]
              have h0s : ((0 : Fin (l + 1)).succ : ℕ) = 1 := rfl
              have hbc : (⟨l - j.1, by omega⟩ : Fin (l + 1)).castSucc.1 = l - j.1 := rfl
              rw [dite_eq_right (by rw [h0s]; omega),
                dite_eq_left (by rw [h0s]; omega),
                dite_eq_right (by rw [hbc]; omega),
                dite_eq_left (by rw [hbc])]
              have h1 : (⟨((0 : Fin (l + 1)).succ : ℕ) - 1, by omega⟩ : Fin (l - 1 - j.1 + 1)) =
                  0 := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
              have h2 : (⟨(⟨l - j.1, by omega⟩ : Fin (l + 1)).castSucc.1 - 1, by omega⟩ :
                  Fin (l - 1 - j.1 + 1)) = Fin.last (l - 1 - j.1) :=
                Fin.ext (by dsimp; omega)
              rw [h1, h2, ω_in.1.height_zero, ω_in.1.height_last]
            · intro k hk1 hkb
              have hk1' : 1 ≤ k.1 := hk1
              have hkb' : k.1 ≤ l - j.1 := hkb
              change (splicePath j ω_out ω_in).1.height (0 : Fin (l + 1)).succ ≤
                (splicePath j ω_out ω_in).1.height k
              rw [height_splicePath, height_splicePath]
              simp only [spliceHeight]
              have h0s : ((0 : Fin (l + 1)).succ : ℕ) = 1 := rfl
              rw [dite_eq_right (by rw [h0s]; omega),
                dite_eq_left (by rw [h0s]; omega),
                dite_eq_right (by omega : ¬ k.1 = 0),
                dite_eq_left (by omega : k.1 ≤ l - j.1)]
              have h1 : (⟨((0 : Fin (l + 1)).succ : ℕ) - 1, by omega⟩ : Fin (l - 1 - j.1 + 1)) =
                  0 := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
              rw [h1, ω_in.1.height_zero]; omega
          change firstReturnFwd ω = Sum.inr ⟨j, ω_out, ω_in⟩
          unfold firstReturnFwd
          split
          · rename_i hbad; rw [hs0] at hbad; cases hbad
          · rename_i hbad; rw [hs0] at hbad; cases hbad
          · rename_i hs0'
            let b' := Classical.choose (exists_matchedPair_of_step_up ω.1 hs0')
            have hb' : IsMatchedPair ω.1 0 b' :=
              Classical.choose_spec (exists_matchedPair_of_step_up ω.1 hs0')
            have hbeq : b' = b_idx := matchedPair_right_unique hb' hmp
            have hjeq : (⟨l - b'.1, by
                have := matchedPair_dist_two_le ω hb'; omega⟩ : Fin (l - 1)) = j :=
              Fin.ext (by dsimp; rw [hbeq]; simp [b_idx]; omega)
            refine congrArg Sum.inr ?_
            refine sigma_pair_eq (n := l - 1) hjeq (fun i ↦ ?_) (fun i ↦ ?_)
            · have hi_lt : i.1 < j.1 := i.isLt
              have hbn : b'.1 = l - j.1 := by rw [hbeq]
              change (firstReturnOut ω hs0' b' hb').1.step _ = _
              rw [step_firstReturnOut]
              change (splicePath j ω_out ω_in).1.step _ = _
              rw [step_splicePath]; simp only [spliceStep]
              split_ifs <;> try omega
              congr 1; ext; dsimp; omega
            · have hi_lt : i.1 < l - 1 - j.1 := i.isLt
              have hbn : b'.1 = l - j.1 := by rw [hbeq]
              change (firstReturnIn ω hs0' b' hb').1.step _ = _
              rw [step_firstReturnIn]
              change (splicePath j ω_out ω_in).1.step _ = _
              rw [step_splicePath]; simp only [spliceStep]
              split_ifs <;> try omega
              congr 1; ext; dsimp; omega }
  simp only [rnaCount_def]
  rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    Fintype.card (PeaklessMotzkinPath j) * Fintype.card (PeaklessMotzkinPath (l - 1 - j)))]

@[simp, grind =]
theorem rnaCount_two : rnaCount 2 = 1 := by
  rw [rnaCount_succ le_rfl]; simp

/-- Positivity of `rnaCount l` for all `l : ℕ`. -/
theorem rnaCount_pos (l : ℕ) : 0 < rnaCount l := by
  induction l with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k => rw [rnaCount_succ (Nat.succ_pos k)]; exact Nat.add_pos_left ih _

/-- Explicit values `a_0, ..., a_{10}` = `[1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423]`. -/
theorem rnaCount_initial_values :
    List.map rnaCount [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423] := by
  have h3 : rnaCount 3 = 2 := by rw [rnaCount_succ (by decide : 1 ≤ 2)]; simp
  have h4 : rnaCount 4 = 4 := by
    rw [rnaCount_succ (by decide : 1 ≤ 3)]; simp [Finset.sum_range_succ, h3]
  have h5 : rnaCount 5 = 8 := by
    rw [rnaCount_succ (by decide : 1 ≤ 4)]; simp [Finset.sum_range_succ, h3, h4]
  have h6 : rnaCount 6 = 17 := by
    rw [rnaCount_succ (by decide : 1 ≤ 5)]; simp [Finset.sum_range_succ, h3, h4, h5]
  have h7 : rnaCount 7 = 37 := by
    rw [rnaCount_succ (by decide : 1 ≤ 6)]; simp [Finset.sum_range_succ, h3, h4, h5, h6]
  have h8 : rnaCount 8 = 82 := by
    rw [rnaCount_succ (by decide : 1 ≤ 7)]; simp [Finset.sum_range_succ, h3, h4, h5, h6, h7]
  have h9 : rnaCount 9 = 185 := by
    rw [rnaCount_succ (by decide : 1 ≤ 8)]; simp [Finset.sum_range_succ, h3, h4, h5, h6, h7, h8]
  have h10 : rnaCount 10 = 423 := by
    rw [rnaCount_succ (by decide : 1 ≤ 9)]
    simp [Finset.sum_range_succ, h3, h4, h5, h6, h7, h8, h9]
  simp [h3, h4, h5, h6, h7, h8, h9, h10]

/-! ### Generating function, quadratic equation, and `P`-recurrence -/

/-- Formal generating series `A(q) = ∑_{l ≥ 0} a_l q^l` over `ℤ`. -/
def rnaSeries : PowerSeries ℤ :=
  PowerSeries.mk fun l ↦ (rnaCount l : ℤ)

/-- Definitional expansion of `rnaSeries`. -/
theorem rnaSeries_def : rnaSeries = PowerSeries.mk fun l ↦ (rnaCount l : ℤ) := by
  rfl

@[simp, grind =]
theorem coeff_rnaSeries (l : ℕ) : PowerSeries.coeff l rnaSeries = (rnaCount l : ℤ) := by
  rw [rnaSeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_rnaSeries : PowerSeries.constantCoeff rnaSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rnaSeries, rnaCount_zero, Nat.cast_one]

/-- Quadratic functional equation `q^2 A(q)^2 - (q^2 - q + 1) A(q) + 1 = 0` for `rnaSeries`. -/
theorem rnaSeries_quadratic_eq :
    PowerSeries.X ^ 2 * rnaSeries ^ 2 - (PowerSeries.X ^ 2 - PowerSeries.X + 1) * rnaSeries + 1 =
      0 := by
  have hexp :
      PowerSeries.X ^ 2 * rnaSeries ^ 2 -
          (PowerSeries.X ^ 2 - PowerSeries.X + 1) * rnaSeries + 1 =
        PowerSeries.X * (PowerSeries.X * (rnaSeries * rnaSeries)) -
          PowerSeries.X * (PowerSeries.X * rnaSeries) + PowerSeries.X * rnaSeries -
          rnaSeries + 1 := by ring
  rw [hexp]
  ext k
  rcases k with _ | _ | _ | m
  · simp
  · simp
  · simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      reduceCtorEq, ↓reduceIte, add_zero]
    simp
  · simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ (by omega : m + 3 ≠ 0) h |>.elim), add_zero, map_zero]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i rnaSeries * PowerSeries.coeff j rnaSeries)]
    simp only [coeff_rnaSeries]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, rnaCount_zero, Nat.cast_one, mul_one]
    have hrec := congrArg (Nat.cast (R := ℤ)) (rnaCount_succ (l := m + 2) (by omega))
    push_cast at hrec
    rw [show m + 1 + 1 + 1 = m + 2 + 1 by omega]
    linear_combination -hrec

/-- Explicit radical formula
`2 q^2 A(q) = 1 - q + q^2 - √((1 + q + q^2)(1 - 3q + q^2))` over `ℚ⟦X⟧`. -/
theorem two_mul_X_sq_mul_rnaSeries_eq_sub_posSqrt :
    2 * PowerSeries.X ^ 2 * rnaSeries.map (Int.castRingHom ℚ) =
      1 - PowerSeries.X + PowerSeries.X ^ 2 -
        PowerSeries.posSqrt
          ((1 + PowerSeries.X + PowerSeries.X ^ 2) *
            (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2)) := by
  let AQ : ℚ⟦X⟧ := rnaSeries.map (Int.castRingHom ℚ)
  have hquad : PowerSeries.X ^ 2 * AQ ^ 2 -
      (PowerSeries.X ^ 2 - PowerSeries.X + 1) * AQ + 1 = 0 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) rnaSeries_quadratic_eq
    simpa [AQ, map_add, map_sub, map_mul, map_pow] using h
  have hsq : (1 - PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 2 * AQ) ^ 2 =
      (1 + PowerSeries.X + PowerSeries.X ^ 2) * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) := by
    linear_combination 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2 * hquad
  have hc0 : PowerSeries.constantCoeff
      (1 - PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 2 * AQ) = 1 := by
    simp [pow_two]
  linear_combination -PowerSeries.eq_posSqrt_of_sq_eq hc0 hsq

/-- Five-term `P`-recurrence for `rnaCount` (`l ≥ 4`):
`(l + 2) a_l - (2l + 1) a_{l - 1} - (l - 1) a_{l - 2} - (2l - 5) a_{l - 3} + (l - 4) a_{l - 4}
= 0`. -/
theorem rnaCount_pRecurrence {l : ℕ} (hl : 4 ≤ l) :
    ((l : ℤ) + 2) * (rnaCount l : ℤ) - (2 * (l : ℤ) + 1) * (rnaCount (l - 1) : ℤ) -
        ((l : ℤ) - 1) * (rnaCount (l - 2) : ℤ) -
        (2 * (l : ℤ) - 5) * (rnaCount (l - 3) : ℤ) +
        ((l : ℤ) - 4) * (rnaCount (l - 4) : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hq : (PowerSeries.X : ℤ⟦X⟧) ^ 2 * rnaSeries ^ 2 +
      (-(PowerSeries.X ^ 2 - PowerSeries.X + 1)) * rnaSeries + 1 = 0 := by
    linear_combination rnaSeries_quadratic_eq
  have hode := PowerSeries.linearODE_of_quadratic_eq hq
  have hdX2 : d⁄dX ((PowerSeries.X : ℤ⟦X⟧) ^ 2) = 2 * PowerSeries.X := by
    simp [pow_two]; ring
  have hdQ : d⁄dX (-(PowerSeries.X ^ 2 - PowerSeries.X + 1 : ℤ⟦X⟧)) =
      -2 * PowerSeries.X + 1 := by
    simp [pow_two]; ring
  rw [hdX2, hdQ, PowerSeries.derivative_one, show d⁄dX ((PowerSeries.X : ℤ⟦X⟧) ^ 2 * 1) =
    2 * PowerSeries.X by simp [hdX2]] at hode
  let D := d⁄dX rnaSeries
  let A := rnaSeries
  let X : ℤ⟦X⟧ := PowerSeries.X
  have hode' :
      X * (X * D) - PowerSeries.C 2 * (X * (X * (X * D))) - X * (X * (X * (X * D))) -
          PowerSeries.C 2 * (X * (X * (X * (X * (X * D))))) +
          X * (X * (X * (X * (X * (X * D))))) +
          PowerSeries.C 2 * (X * A) - PowerSeries.C 3 * (X * (X * A)) -
          X * (X * (X * A)) - X * (X * (X * (X * A))) -
          (PowerSeries.C 2 * (X * 1) - PowerSeries.C 2 * (X * (X * (X * 1)))) = 0 := by
    change X * (X * D) - 2 * (X * (X * (X * D))) - X * (X * (X * (X * D))) -
        2 * (X * (X * (X * (X * (X * D))))) + X * (X * (X * (X * (X * (X * D))))) +
        2 * (X * A) - 3 * (X * (X * A)) - X * (X * (X * A)) - X * (X * (X * (X * A))) -
        (2 * (X * 1) - 2 * (X * (X * (X * 1)))) = 0
    linear_combination hode
  have hc := congrArg (PowerSeries.coeff (m + 5)) hode'
  cases m with
  | zero =>
    simp only [Nat.zero_add, X, D, A, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one,
      PowerSeries.coeff_derivative, coeff_rnaSeries, map_zero] at hc
    simp only [Nat.add_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      Nat.sub_self, Nat.cast_ofNat]
    push_cast at hc; linear_combination hc
  | succ r =>
    have hidx : r + 1 + 5 = r + 6 := by omega
    rw [hidx] at hc
    simp only [X, D, A, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one, PowerSeries.coeff_derivative, coeff_rnaSeries, map_zero] at hc
    have h1 : 4 + (r + 1) - 1 = r + 4 := by omega
    have h2 : 4 + (r + 1) - 2 = r + 3 := by omega
    have h3 : 4 + (r + 1) - 3 = r + 2 := by omega
    have h4 : 4 + (r + 1) - 4 = r + 1 := by omega
    have h5 : 4 + (r + 1) = r + 5 := by omega
    rw [h1, h2, h3, h4, h5]
    push_cast at hc ⊢; linear_combination hc

/-! ### Narayana row sums, Lagrange inversion formula, and discrepancy witnesses -/

/-- Row sum of Narayana numbers: `∑_{k = 1}^j N(j, k) = C_j` for `1 ≤ j`. -/
theorem sum_narayanaNumber_eq_catalan {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 j, PaperLib.Nat.narayanaNumber j k = catalan j := by
  let U : Finset (Fin j) := Finset.univ
  have hU : U.card = j := by simp [U]
  have htot := TauCeti.NoncrossingPartition.sum_comp_card_parts_eq_sum_range U (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at htot
  have hcat : Fintype.card (TauCeti.NoncrossingPartition U) = catalan j := by
    simpa [U] using TauCeti.NoncrossingPartition.card_fin_eq_catalan j
  change Fintype.card (TauCeti.NoncrossingPartition U) = _ at htot
  rw [hcat, hU] at htot
  rw [htot, Finset.sum_range_eq_add_Ico _ (by omega : 0 < j + 1),
    TauCeti.NoncrossingPartition.card_filter_card_parts_eq_zero, hU,
    ite_eq_right_iff.mpr (fun h ↦ (by omega : j ≠ 0) h |>.elim), zero_add,
    ← Finset.Ico_succ_right_eq_Icc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [U, hU] using PaperLib.Nat.narayanaNumber_eq_card_noncrossingPartition U k

private noncomputable def diagEval (F : (ℚ[X])⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun l ↦ ∑ p ∈ Finset.antidiagonal l, (PowerSeries.coeff p.1 F).coeff p.2

private theorem diagEval_add (F G : (ℚ[X])⟦X⟧) :
    diagEval (F + G) = diagEval F + diagEval G := by
  ext l; simp [diagEval, Finset.sum_add_distrib]

private theorem diagEval_mul (F G : (ℚ[X])⟦X⟧) :
    diagEval (F * G) = diagEval F * diagEval G := by
  ext l
  simp only [diagEval, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hexp : ∀ p : ℕ × ℕ,
      (∑ q ∈ Finset.antidiagonal p.1, PowerSeries.coeff q.1 F * PowerSeries.coeff q.2 G).coeff
          p.2 =
        ∑ q ∈ Finset.antidiagonal p.1, ∑ r ∈ Finset.antidiagonal p.2,
          (PowerSeries.coeff q.1 F).coeff r.1 * (PowerSeries.coeff q.2 G).coeff r.2 := by
    intro p
    rw [← Polynomial.lcoeff_apply (R := ℚ) p.2, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul]
  have hrhs : ∀ a : ℕ × ℕ,
      (∑ q ∈ Finset.antidiagonal a.1, (PowerSeries.coeff q.1 F).coeff q.2) *
          (∑ r ∈ Finset.antidiagonal a.2, (PowerSeries.coeff r.1 G).coeff r.2) =
        ∑ q ∈ Finset.antidiagonal a.1, ∑ r ∈ Finset.antidiagonal a.2,
          (PowerSeries.coeff q.1 F).coeff q.2 * (PowerSeries.coeff r.1 G).coeff r.2 :=
    fun a ↦ Finset.sum_mul_sum _ _ _ _
  simp_rw [hexp, hrhs, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun ⟨⟨_, _⟩, ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩⟩ ↦ ⟨⟨q₁ + r₁, q₂ + r₂⟩, ⟨⟨q₁, r₁⟩, ⟨q₂, r₂⟩⟩⟩)
    (fun ⟨⟨_, _⟩, ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩⟩ ↦ ⟨⟨i₁ + j₁, i₂ + j₂⟩, ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩⟩)
    ?_ ?_ ?_ ?_ fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ _ ↦ rfl
  · rintro ⟨⟨p₁, p₂⟩, ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a₁, a₂⟩, ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨p₁, p₂⟩, ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    rcases h with ⟨hp, hq, hr⟩
    ext <;> simp [hq, hr]
  · rintro ⟨⟨a₁, a₂⟩, ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    rcases h with ⟨ha, hq, hr⟩
    ext <;> simp [hq, hr]

private theorem eq_of_rna_lagrange_eq {F₁ F₂ : ℚ⟦X⟧}
    (h₁ : F₁ = PowerSeries.X * (1 + F₁) * (1 + PowerSeries.X * F₁))
    (h₂ : F₂ = PowerSeries.X * (1 + F₂) * (1 + PowerSeries.X * F₂)) : F₁ = F₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have c1 := congrArg (PowerSeries.coeff 0) h₁
      have c2 := congrArg (PowerSeries.coeff 0) h₂
      rw [mul_assoc, PowerSeries.coeff_zero_X_mul] at c1 c2
      exact c1.trans c2.symm
    | succ m =>
      have c1 := congrArg (PowerSeries.coeff (m + 1)) (mul_assoc (PowerSeries.X : ℚ⟦X⟧) _ _ ▸ h₁)
      have c2 := congrArg (PowerSeries.coeff (m + 1)) (mul_assoc (PowerSeries.X : ℚ⟦X⟧) _ _ ▸ h₂)
      rw [PowerSeries.coeff_succ_X_mul] at c1 c2
      rw [c1, c2, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      have hab' : a + b = m := Finset.mem_antidiagonal.mp hab
      congr 1
      · rw [map_add, map_add]; congr 1; exact ih a (by omega)
      · rw [map_add, map_add]; congr 1
        cases b with
        | zero => simp
        | succ r =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
          exact ih r (by omega)

private theorem coeff_one_add_C_mul_X_pow (c : ℚ[X]) (j s : ℕ) :
    PowerSeries.coeff s ((1 + PowerSeries.C c * PowerSeries.X : (ℚ[X])⟦X⟧) ^ j) =
      (j.choose s : ℚ[X]) * c ^ s := by
  induction j generalizing s with
  | zero =>
    cases s with
    | zero => simp
    | succ s' => simp [PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, show (1 + PowerSeries.C c * PowerSeries.X) ^ m *
        (1 + PowerSeries.C c * PowerSeries.X) =
      (1 + PowerSeries.C c * PowerSeries.X) ^ m +
        PowerSeries.C c * (PowerSeries.X * (1 + PowerSeries.C c * PowerSeries.X) ^ m) by ring,
      map_add, PowerSeries.coeff_C_mul]
    cases s with
    | zero => simp [ih 0]
    | succ s' =>
      rw [PowerSeries.coeff_succ_X_mul, ih (s' + 1), ih s', Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Binomial closed formula over `ℚ` for `rnaCount l` (`l ≥ 1`):
`a_l = ∑_{k = 1}^{⌊(l + 1) / 2⌋} (1 / (l + 1 - k)) C(l + 1 - k, k) C(l + 1 - k, k - 1)`. -/
theorem rnaCount_cast_rat_eq_sum_choose {l : ℕ} (hl : 1 ≤ l) :
    (rnaCount l : ℚ) =
      ∑ k ∈ Finset.Icc 1 ((l + 1) / 2),
        ((l + 1 - k : ℚ))⁻¹ * ((l + 1 - k).choose k : ℚ) * ((l + 1 - k).choose (k - 1) : ℚ) := by
  let t : ℚ[X] := Polynomial.X
  let u : (ℚ[X])⟦X⟧ := PowerSeries.X
  let φ : (ℚ[X])⟦X⟧ := (1 + u) * (1 + PowerSeries.C t * u)
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ, u]
  let W : (ℚ[X])⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
  have hW_has : PowerSeries.HasSubst W := PowerSeries.hasSubst_lagrangeSeries φ hφ
  have hW_eq : W = u * ((1 + W) * (1 + PowerSeries.C t * W)) := by
    have h := PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ
    have h1 : (1 : (ℚ[X])⟦X⟧) = PowerSeries.C 1 := rfl
    have hsub : φ.subst W = (1 + W) * (1 + PowerSeries.C t * W) := by
      rw [show φ = (PowerSeries.C 1 + u) * (PowerSeries.C 1 + PowerSeries.C t * u) from rfl,
        PowerSeries.subst_mul hW_has, PowerSeries.subst_add hW_has,
        PowerSeries.subst_add hW_has, PowerSeries.subst_mul hW_has,
        PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_X hW_has]
      rfl
    simpa [W, u, hsub] using h
  have hdu : diagEval u = PowerSeries.X := by
    ext n; simp only [diagEval, u, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases n with _ | _ | n
    · simp
    · simp [Finset.Nat.antidiagonal_succ]
    · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      by_cases ha : a = 1
      · subst ha; have hb : b ≠ 0 := by simp at hab; omega
        simp [Polynomial.coeff_one, hb]
      · simp [ha]
  have hdCt : diagEval (PowerSeries.C t) = PowerSeries.X := by
    ext n; simp only [diagEval, t, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases n with _ | _ | n
    · simp
    · simp [Finset.Nat.antidiagonal_succ]
    · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      by_cases ha : a = 0
      · subst ha; have hb : b ≠ 1 := by simp at hab; omega
        simp [Polynomial.coeff_X, hb.symm]
      · simp [ha]
  have hd1 : diagEval 1 = 1 := by
    ext n; simp only [diagEval, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      by_cases ha : a = 0
      · subst ha; have hb : b ≠ 0 := by simp at hab; omega
        simp [Polynomial.coeff_one, hb]
      · simp [ha]
  have hdW : diagEval W =
      PowerSeries.X * (1 + diagEval W) * (1 + PowerSeries.X * diagEval W) := by
    have h := congrArg diagEval hW_eq
    rw [diagEval_mul, diagEval_mul, diagEval_add, diagEval_add, diagEval_mul, hdu, hdCt, hd1,
      ← mul_assoc] at h
    exact h
  let U : ℚ⟦X⟧ := rnaSeries.map (Int.castRingHom ℚ) - 1
  have hU : U = PowerSeries.X * (1 + U) * (1 + PowerSeries.X * U) := by
    have hquad : PowerSeries.X ^ 2 * (1 + U) ^ 2 -
        (PowerSeries.X ^ 2 - PowerSeries.X + 1) * (1 + U) + 1 = 0 := by
      have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) rnaSeries_quadratic_eq
      have h1U : 1 + U = rnaSeries.map (Int.castRingHom ℚ) := by simp [U]
      rw [h1U]; simpa [map_add, map_sub, map_mul, map_pow] using h
    linear_combination -hquad
  have hUW : U = diagEval W := eq_of_rna_lagrange_eq hU hdW
  have hcoeffU : PowerSeries.coeff l U = (rnaCount l : ℚ) := by
    simp [U, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ (by omega : l ≠ 0) h |>.elim)]
  have hcoeffW : ∀ (m r : ℕ),
      (PowerSeries.coeff (m + 1) W).coeff r =
        ((m + 1 : ℚ))⁻¹ * ((m + 1).choose (r + 1) : ℚ) * ((m + 1).choose r : ℚ) := by
    intro m r
    rw [PowerSeries.coeff_succ_lagrangeSeries φ hφ m]
    have halg : algebraMap ℚ (ℚ[X]) (1 / (m + 1 : ℚ)) = Polynomial.C ((m + 1 : ℚ))⁻¹ := by
      rw [one_div]; rfl
    rw [halg, Polynomial.coeff_C_mul, mul_assoc]
    congr 1
    have hphi_pow : φ ^ (m + 1) =
        (1 + PowerSeries.C 1 * PowerSeries.X) ^ (m + 1) *
          (1 + PowerSeries.C t * PowerSeries.X) ^ (m + 1) := by
      simp [φ, u, mul_pow]
    rw [hphi_pow, PowerSeries.coeff_mul, ← Polynomial.lcoeff_apply (R := ℚ) r, map_sum]
    simp_rw [Polynomial.lcoeff_apply, coeff_one_add_C_mul_X_pow, one_pow, mul_one, ← mul_assoc,
      ← Nat.cast_mul, Polynomial.coeff_natCast_mul]
    have hcoeff_pow : ∀ k : ℕ, (t ^ k).coeff r = if r = k then 1 else 0 := by
      intro k; simp [t, Polynomial.coeff_X_pow]
    simp_rw [hcoeff_pow, mul_ite, mul_one, mul_zero]
    by_cases hrm : r ≤ m
    · rw [Finset.sum_eq_single (m - r, r)]
      · simp only [↓reduceIte, Nat.cast_mul]
        have hsymm : (m + 1).choose (m - r) = (m + 1).choose (r + 1) := by
          rw [← Nat.choose_symm (by omega : r + 1 ≤ m + 1)]; congr 1; omega
        rw [hsymm]
      · rintro ⟨a, b⟩ hab hne
        have hbr : r ≠ b := fun hrb ↦ hne (by subst hrb; ext <;> simp at hab ⊢; omega)
        simp [hbr]
      · intro hnot; exact (hnot (by simp; omega)).elim
    · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega : m + 1 < r + 1),
        zero_mul, Nat.cast_zero]
      rintro ⟨a, b⟩ hab
      have hbr : r ≠ b := by simp at hab; omega
      simp [hbr]
  rw [← hcoeffU, hUW]
  simp only [diagEval, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (PowerSeries.coeff i W).coeff j)]
  have hW0 : PowerSeries.coeff 0 W = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_lagrangeSeries φ hφ
  rw [Finset.sum_range_succ', hW0, Polynomial.coeff_zero, add_zero]
  have hreindex : ∑ x ∈ Finset.range l, (PowerSeries.coeff (x + 1) W).coeff (l - (x + 1)) =
      ∑ k ∈ Finset.Icc 1 l, (PowerSeries.coeff (l + 1 - k) W).coeff (k - 1) := by
    refine Finset.sum_nbij' (fun x ↦ l - x) (fun k ↦ l - k) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp at hx ⊢; omega
    · intro k hk; simp at hk ⊢; omega
    · intro x hx; simp at hx; omega
    · intro k hk; simp at hk; omega
    · intro x hx
      simp only [Finset.mem_range] at hx
      have heq1 : l + 1 - (l - x) = x + 1 := by omega
      have heq2 : l - x - 1 = l - (x + 1) := by omega
      rw [heq1, heq2]
  rw [hreindex]
  have hterm : ∀ k ∈ Finset.Icc 1 l,
      (PowerSeries.coeff (l + 1 - k) W).coeff (k - 1) =
        ((l + 1 - k : ℚ))⁻¹ * ((l + 1 - k).choose k : ℚ) *
          ((l + 1 - k).choose (k - 1) : ℚ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have h1 : l + 1 - k = (l - k) + 1 := by omega
    have h2 : k = (k - 1) + 1 := by omega
    rw [h1, hcoeffW (l - k) (k - 1), ← h1, ← h2]
    have hc : ((l - k : ℕ) : ℚ) + 1 = (l : ℚ) + 1 - (k : ℚ) := by
      rw [Nat.cast_sub hk.2]; ring
    rw [hc]
  rw [Finset.sum_congr rfl hterm]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_).symm
  intro k hk hnot
  simp only [Finset.mem_Icc] at hk hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : l + 1 - k < k), Nat.cast_zero, mul_zero, zero_mul]

/-- Closed Narayana formula for `rnaCount l` (`l ≥ 1`):
`a_l = ∑_{k = 1}^{⌊(l + 1) / 2⌋} N(l + 1 - k, k)`. -/
theorem rnaCount_eq_sum_narayanaNumber {l : ℕ} (hl : 1 ≤ l) :
    rnaCount l =
      ∑ k ∈ Finset.Icc 1 ((l + 1) / 2), PaperLib.Nat.narayanaNumber (l + 1 - k) k := by
  apply Nat.cast_injective (R := ℚ)
  rw [rnaCount_cast_rat_eq_sum_choose hl, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  have hmul := congrArg (Nat.cast (R := ℚ))
    (PaperLib.Nat.mul_narayanaNumber (n := l + 1 - k) (k := k) hk.1)
  push_cast at hmul
  have hne : ((l + 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((l : ℚ) + 1 - (k : ℚ)) = ((l + 1 - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ l + 1), Nat.cast_add, Nat.cast_one]
  rw [hcast, mul_assoc, ← hmul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Binomial closed formula for `a_{l - 1}` (`l ≥ 2`):
`a_{l - 1} = ∑_{k = 1}^{⌊l / 2⌋} (1 / (l - k)) C(l - k, k) C(l - k, k - 1)`. -/
theorem rnaCount_sub_one_cast_rat_eq_sum_choose {l : ℕ} (hl : 2 ≤ l) :
    (rnaCount (l - 1) : ℚ) =
      ∑ k ∈ Finset.Icc 1 (l / 2),
        ((l - k : ℚ))⁻¹ * ((l - k).choose k : ℚ) * ((l - k).choose (k - 1) : ℚ) := by
  have h := rnaCount_cast_rat_eq_sum_choose (l := l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hc : ((l - 1 : ℕ) : ℚ) + 1 - (k : ℚ) = (l : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one, sub_add_cancel]
  rw [hc]

/-- Narayana closed formula for `a_{l - 1}` (`l ≥ 2`):
`a_{l - 1} = ∑_{k = 1}^{⌊l / 2⌋} N(l - k, k)`. -/
theorem rnaCount_sub_one_eq_sum_narayanaNumber {l : ℕ} (hl : 2 ≤ l) :
    rnaCount (l - 1) = ∑ k ∈ Finset.Icc 1 (l / 2), PaperLib.Nat.narayanaNumber (l - k) k := by
  have h := rnaCount_eq_sum_narayanaNumber (l := l - 1) (by omega)
  rwa [show l - 1 + 1 = l by omega] at h

/-- Discrepancy witness at `l = 3` for the unshifted `l - k` index and `(-1)^l` sign:
`a_3 = 2`, whereas `∑_{k = 1}^{⌊3 / 2⌋} (1 / (3 - k)) C(3 - k, k) C(3 - k, k - 1) = 1`. -/
theorem rnaCount_three_ne_unshifted_sum :
    (rnaCount 3 : ℚ) = 2 ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) (3 / 2),
          ((3 - (k : ℚ)))⁻¹ * ((3 - k).choose k : ℚ) * ((3 - k).choose (k - 1) : ℚ) = 1 ∧
      (rnaCount 3 : ℚ) ≠
        ∑ k ∈ Finset.Icc (1 : ℕ) (3 / 2),
          ((3 - (k : ℚ)))⁻¹ * ((3 - k).choose k : ℚ) * ((3 - k).choose (k - 1) : ℚ) ∧
      (rnaCount 3 : ℚ) ≠
        (-1 : ℚ) ^ 3 *
          ∑ k ∈ Finset.Icc (1 : ℕ) (3 / 2), (PaperLib.Nat.narayanaNumber (3 - k) k : ℚ) := by
  have h3 : rnaCount 3 = 2 := by
    have hinit : List.map rnaCount [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
        [1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423] := rnaCount_initial_values
    simp only [List.map_cons, List.cons.injEq] at hinit
    exact hinit.2.2.2.1
  have hIcc : Finset.Icc (1 : ℕ) (3 / 2) = {1} := by decide
  rw [h3, hIcc]; norm_num [PaperLib.Nat.narayanaNumber_one]

/-- Discrepancy witness at `(j, k) = (3, 2)` for the `1 / k` prefactor in the `arXiv:2604.19898v1`
(`q-metallic_AX_2026-04-21.tex:375-376`) display of `\eqref{narayana}`:
`(1 / 2) C(3, 2) C(3, 1) = 9 / 2 ≠ 3 = N(3, 2)`, and summing over `1 ≤ k ≤ 3` gives
`17 / 2 ≠ 5 = C_3`. Fixed to `1 / j` in `arXiv:2604.19898v2`
(`q-metallic_AX_2026-09-24.tex:370`); retained as a verified witness of the `v1` slip. -/
theorem narayanaNumber_three_two_ne_div_k :
    (1 / (2 : ℚ)) * (Nat.choose 3 2 : ℚ) * (Nat.choose 3 1 : ℚ) = 9 / 2 ∧
      (1 / (2 : ℚ)) * (Nat.choose 3 2 : ℚ) * (Nat.choose 3 1 : ℚ) ≠
        (PaperLib.Nat.narayanaNumber 3 2 : ℚ) ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 3,
          (1 / (k : ℚ)) * (Nat.choose 3 k : ℚ) * (Nat.choose 3 (k - 1) : ℚ) =
        17 / 2 ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 3,
          (1 / (k : ℚ)) * (Nat.choose 3 k : ℚ) * (Nat.choose 3 (k - 1) : ℚ) ≠
        (catalan 3 : ℚ) := by
  have hn32 : PaperLib.Nat.narayanaNumber 3 2 = 3 := by decide
  have hc3 : catalan 3 = 5 := catalan_three
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hn32, hc3, hIcc]; norm_num [Nat.choose]

end Papers.arxiv_2604_19898
