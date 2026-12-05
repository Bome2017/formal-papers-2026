module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Papers.arxiv_2606_28420.Example16

import Mathlib.Tactic.FinCases

/-!
# Example `\ref{ejemploTree}`: Computing $\mathcal{ST}(E_{13})$ up to Genus 6 and Order Dependence

Formalizes Example `\ref{ejemploTree}` (`Strong_arXiv.tex`, lines 301–332) and the companion
figures (`RE.pdf`, `tree1.pdf`, `tree2.pdf`):

1. `multSet (bigSemigroup E13) = E13`, `extraGensSet (bigSemigroup E13) = A13`, and
   `msgSet (bigSemigroup E13) = E13 ∪ A13` for $A_{13} = \{(5,2), (5,3), (9,6), (13,2)\}$.
2. `ord1 : MonomialOrder (Fin 2)` realizing $\preceq_1$ via
   `MonomialOrder.ofGlobalMonomialOrder (matrixMonomialLT M₁)`.
3. Exact enumeration of `computeStrongTree m E13 6`: cardinality `35`
   (`1 + 4 + 10 + 20`), independent of `m`, while `StrongTreeEdge MonomialOrder.degLex E13 ≠
   StrongTreeEdge ord1 E13`.
4. Counterexamples documenting Erratum #3 (`Algorithm \ref{AlgoritmoStrongTree}` line 282 loop
   bound `i ≤ g`) and Erratum #4 (Example `\ref{ejemploTree}` line 317 and `tree1.pdf`
   mislabeling `(13, 2)` as `(3, 2)`, while `tree1.pdf`/`tree2.pdf` omit depth-3 nodes).

## Source correspondence

- `Strong_arXiv.tex`, Section 4, Algorithm `\ref{AlgoritmoStrongTree}` (line 282) and Example
  `\ref{ejemploTree}` (lines 301–332, Figures `RE.pdf`, `tree1.pdf`, `tree2.pdf`).

## Formalization Notes

- Erratum #3 (line 282): `i ≤ g` generates genus-$4$ nodes when $g = 3$ and genus-$7$ nodes
  (level 4 of `ST E13`, e.g. removing `{(5,2), (5,3), (9,6), (13,2)}`) when $g = 6$.
- Erratum #4 (line 317, `tree1.pdf`, `tree2.pdf`): `(3, 2)` is a gap of $R(E_{13})$ rather than a
  minimal generator, $R(E_{13}) \setminus \{(20, 3)\}$ is not additively closed, depth-1 `(13, 2)`
  is mislabeled as `(3, 2)` in line 317 and `tree1.pdf` (`tree2.pdf` labels `(13, 2)` correctly),
  and `tree1.pdf`/`tree2.pdf` show only levels 0–2 (15 nodes), omitting levels ≥ 3.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone
open scoped MonomialOrder

private def e13PairsList : List (ℕ × ℕ) :=
  [(2, 1), (4, 1), (5, 1), (6, 4), (7, 1)]

private def a13PairsList : List (ℕ × ℕ) :=
  [(5, 2), (5, 3), (9, 6), (13, 2)]

/-- The four non-multiplicity minimal generators $A_{13} = \{(5,2), (5,3), (9,6), (13,2)\}$
of $R(E_{13})$ (`Strong_arXiv.tex`, line 302). -/
def A13 : Set (Fin 2 → ℕ) := {x | (x 0, x 1) ∈ a13PairsList}

theorem mem_A13_iff (x : Fin 2 → ℕ) :
    x ∈ A13 ↔ (x 0, x 1) ∈ [(5, 2), (5, 3), (9, 6), (13, 2)] := by
  rw [A13, a13PairsList]; rfl

private lemma mem_E13_of_pair {a b : ℕ} (h : (a, b) ∈ e13PairsList) : ![a, b] ∈ E13 :=
  (mem_E13_iff _).mpr (by simpa [e13PairsList] using h)

private def isR13Bool (p : ℕ × ℕ) : Bool :=
  (p == (0, 0)) ||
    (decide (3 * p.2 ≤ 2 * p.1 ∧ p.1 ≤ 7 * p.2) &&
      !(p ∈ [(3, 1), (3, 2), (6, 1)]))

private lemma isR13Bool_eq_true_iff (x : Fin 2 → ℕ) :
    isR13Bool (x 0, x 1) = true ↔ x ∈ bigSemigroup E13 := by
  rw [mem_bigSemigroup_E13_iff]
  simp only [isR13Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not]
  constructor
  · rintro (h0 | ⟨⟨h1, h2⟩, h3⟩)
    · left; ext i; fin_cases i <;> [exact congrArg Prod.fst h0; exact congrArg Prod.snd h0]
    · right; refine ⟨h1, h2, fun h ↦ h3 (Or.inl ?_), fun h ↦ h3 (Or.inr (Or.inl ?_)),
        fun h ↦ h3 (Or.inr (Or.inr ?_))⟩ <;>
        exact Prod.ext (congrFun h 0) (congrFun h 1)
  · rintro (rfl | ⟨h1, h2, hn1, hn2, hn3⟩)
    · exact Or.inl rfl
    · right; refine ⟨⟨h1, h2⟩, ?_⟩
      rintro (h | h | h)
      · exact hn1 (by ext i; fin_cases i <;>
          [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      · exact hn2 (by ext i; fin_cases i <;>
          [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      · exact hn3 (by ext i; fin_cases i <;>
          [exact congrArg Prod.fst h; exact congrArg Prod.snd h])

private lemma extraGen_E13_small {x : Fin 2 → ℕ} (hx_msg : x ∈ msgSet (bigSemigroup E13))
    (hx_not_E : x ∉ E13) : x 0 ≤ 13 ∧ x 1 ≤ 6 := by
  have hx_m := mem_msgSet_iff.mp hx_msg
  have h1 : 3 * x 1 ≤ 2 * x 0 ∧ x 0 ≤ 7 * x 1 := by
    rw [mem_bigSemigroup_E13_iff] at hx_m
    rcases hx_m.1 with rfl | ⟨h1, h2, _⟩
    · exact (hx_m.2.1 rfl).elim
    · exact ⟨h1, h2⟩
  by_contra hbig
  have hex : ∃ e ∈ e13PairsList,
      e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧ x 0 - e.1 + (x 1 - e.2) > 0 ∧
      isR13Bool (x 0 - e.1, x 1 - e.2) = true := by
    by_cases h14 : 14 ≤ x 0
    · by_cases h71 : 1 ≤ x 1 ∧ 3 * (x 1 - 1) ≤ 2 * (x 0 - 7) ∧
          x 0 - 7 ≤ 7 * (x 1 - 1)
      · refine ⟨(7, 1), by decide, by omega, h71.1, by omega, ?_⟩
        simp only [isR13Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_false_iff_not, not_or, Prod.ext_iff]
        right; refine ⟨⟨h71.2.1, h71.2.2⟩, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨(6, 4), by decide, by omega, by omega, by omega, ?_⟩
        simp only [isR13Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_false_iff_not, Prod.ext_iff]
        right; refine ⟨⟨by omega, by omega⟩, ?_⟩; omega
    · refine ⟨(6, 4), by decide, by omega, by omega, by omega, ?_⟩
      simp only [isR13Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_false_iff_not, Prod.ext_iff]
      right; refine ⟨⟨by omega, by omega⟩, ?_⟩; omega
  obtain ⟨e, heE, _, _, hpos, hrem⟩ := hex
  have heR : ![e.1, e.2] ∈ bigSemigroup E13 :=
    closure_le_bigSemigroup E13 (AddSubmonoid.subset_closure (mem_E13_of_pair heE))
  have he0 : ![e.1, e.2] ≠ 0 := fun h0 ↦ by
    have : ∀ p ∈ e13PairsList, p ≠ (0, 0) := by decide
    exact this e heE (Prod.ext (congrFun h0 0) (congrFun h0 1))
  have hremR : ![x 0 - e.1, x 1 - e.2] ∈ bigSemigroup E13 :=
    (isR13Bool_eq_true_iff _).mp hrem
  have hsum : ![e.1, e.2] + ![x 0 - e.1, x 1 - e.2] = x := by
    ext i; fin_cases i <;> simp <;> omega
  have heq := hx_m.2.2 ![e.1, e.2] heR he0 (leMonoid_iff.mpr ⟨_, hremR, hsum⟩)
  have h0 : x 0 = e.1 := (congrFun heq 0).symm
  have h1 : x 1 = e.2 := (congrFun heq 1).symm
  have hbnd : e.1 ≤ 7 ∧ e.2 ≤ 4 := by
    have : ∀ p ∈ e13PairsList, p.1 ≤ 7 ∧ p.2 ≤ 4 := by decide
    exact this e heE
  omega

/-- Minimal and multiplicity generator sets of $R(E_{13})$ (`Strong_arXiv.tex`, line 302). -/
theorem multSet_and_extraGensSet_bigSemigroup_E13 :
    multSet (bigSemigroup E13) = E13 ∧
      extraGensSet (bigSemigroup E13) = A13 ∧
      msgSet (bigSemigroup E13) = E13 ∪ A13 := by
  have hmult : multSet (bigSemigroup E13) = E13 := multSet_bigSemigroup isIncomparable_E13
  have hextra : extraGensSet (bigSemigroup E13) = A13 := by
    ext x
    rw [mem_extraGensSet_iff, hmult]
    constructor
    · rintro ⟨hx_msg, hx_not_E⟩
      have hx_m := mem_msgSet_iff.mp hx_msg
      have hsmall := extraGen_E13_small hx_msg hx_not_E
      have hbox : ∀ a ≤ 13, ∀ b ≤ 6,
          (!(isR13Bool (a, b) && !(a == 0 && b == 0) &&
            !( (a, b) ∈ e13PairsList ) && !( (a, b) ∈ a13PairsList )) ||
            (e13PairsList ++ a13PairsList).any (fun e ↦
              decide (e.1 ≤ a ∧ e.2 ≤ b ∧ (e.1 < a ∨ e.2 < b)) &&
                isR13Bool (a - e.1, b - e.2))) = true := by
        decide
      have hchk := hbox (x 0) hsmall.1 (x 1) hsmall.2
      have hR : isR13Bool (x 0, x 1) = true := (isR13Bool_eq_true_iff x).mpr hx_m.1
      have h0 : (x 0 == 0 && x 1 == 0) = false := by
        by_cases hx0 : x 0 = 0
        · have hx1 : x 1 ≠ 0 := fun h ↦ hx_m.2.1 (by ext i; fin_cases i <;> simp [hx0, h])
          rw [Bool.and_eq_false_iff]; right; simp [hx1]
        · simp [hx0]
      by_contra hnA
      change (!(isR13Bool (x 0, x 1) && !(x 0 == 0 && x 1 == 0) &&
          !decide ((x 0, x 1) ∈ e13PairsList) &&
          !decide ((x 0, x 1) ∈ a13PairsList)) ||
        (e13PairsList ++ a13PairsList).any (fun e ↦
          decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧ (e.1 < x 0 ∨ e.2 < x 1)) &&
            isR13Bool (x 0 - e.1, x 1 - e.2))) = true at hchk
      rw [hR, h0] at hchk
      have h1e : decide ((x 0, x 1) ∈ e13PairsList) = false :=
        decide_eq_false (fun h ↦ hx_not_E ((mem_E13_iff x).mpr h))
      have h1a : decide ((x 0, x 1) ∈ a13PairsList) = false :=
        decide_eq_false (fun h ↦ hnA ((mem_A13_iff x).mpr h))
      have hchk' : (e13PairsList ++ a13PairsList).any (fun e ↦
          decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧ (e.1 < x 0 ∨ e.2 < x 1)) &&
            isR13Bool (x 0 - e.1, x 1 - e.2)) = true := by
        simpa [h1e, h1a] using hchk
      rw [List.any_eq_true] at hchk'
      obtain ⟨g, hg, hcond⟩ := hchk'
      rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hg1, hg2, hg_lt⟩, hrem⟩ := hcond
      have hgR : ![g.1, g.2] ∈ bigSemigroup E13 :=
        (isR13Bool_eq_true_iff _).mp (by
          have : ∀ p ∈ e13PairsList ++ a13PairsList, isR13Bool p = true := by decide
          exact this g hg)
      have hg0 : ![g.1, g.2] ≠ 0 := fun h0' ↦ by
        have : ∀ p ∈ e13PairsList ++ a13PairsList, p ≠ (0, 0) := by decide
        exact this g hg (Prod.ext (congrFun h0' 0) (congrFun h0' 1))
      have hremR : ![x 0 - g.1, x 1 - g.2] ∈ bigSemigroup E13 :=
        (isR13Bool_eq_true_iff _).mp hrem
      have heq := hx_m.2.2 ![g.1, g.2] hgR hg0 (leMonoid_iff.mpr ⟨_, hremR, by
        ext i; fin_cases i <;> simp <;> omega⟩)
      have hgx0 := congrFun heq 0
      have hgx1 := congrFun heq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgx0 hgx1
      omega
    · intro hxA
      rw [mem_A13_iff] at hxA
      have hxR : x ∈ bigSemigroup E13 := (isR13Bool_eq_true_iff x).mp (by
        have : ∀ p ∈ a13PairsList, isR13Bool p = true := by decide
        exact this (x 0, x 1) hxA)
      have hx0 : x ≠ 0 := fun h0 ↦ by
        have : ∀ p ∈ a13PairsList, p ≠ (0, 0) := by decide
        exact this (x 0, x 1) hxA (Prod.ext (congrFun h0 0) (congrFun h0 1))
      have hx_notE : x ∉ E13 := by
        have : ∀ p ∈ a13PairsList, p ∉ e13PairsList := by decide
        rw [mem_E13_iff]
        exact this (x 0, x 1) hxA
      refine ⟨mem_msgSet_of_mem_fin2 x hxR hx0 ?_, hx_notE⟩
      intro a ha b hb habR hab0 habrem
      have hxbnd : x 0 ≤ 13 ∧ x 1 ≤ 6 := by
        have : ∀ p ∈ a13PairsList, p.1 ≤ 13 ∧ p.2 ≤ 6 := by decide
        exact this (x 0, x 1) hxA
      have hchk_b : ∀ p ∈ a13PairsList, ∀ a ≤ 13, ∀ b ≤ 6,
          (!(a ≤ p.1 && b ≤ p.2 && isR13Bool (a, b) && !(a == 0 && b == 0) &&
            isR13Bool (p.1 - a, p.2 - b)) || (a == p.1 && b == p.2)) = true := by
        decide
      have hpre_a : isR13Bool (a, b) = true := (isR13Bool_eq_true_iff ![a, b]).mpr habR
      have hpre_r : isR13Bool (x 0 - a, x 1 - b) = true :=
        (isR13Bool_eq_true_iff ![x 0 - a, x 1 - b]).mpr habrem
      have h00 : (a == 0 && b == 0) = false := by
        by_cases ha0 : a = 0
        · have hb0 : b ≠ 0 := fun hb0 ↦ hab0 (by ext i; fin_cases i <;> simp [ha0, hb0])
          simp [ha0, hb0]
        · simp [ha0]
      have hcb := hchk_b (x 0, x 1) hxA a (by omega) b (by omega)
      simp only at hcb
      rw [decide_eq_true ha, decide_eq_true hb, hpre_a, hpre_r, h00] at hcb
      simp only [Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at hcb
      ext i; fin_cases i <;> [exact hcb.1; exact hcb.2]
  have hmsg : msgSet (bigSemigroup E13) = E13 ∪ A13 := by
    ext x
    rw [Set.mem_union]
    refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
    · by_cases hm : x ∈ E13
      · exact Or.inl hm
      · refine Or.inr ?_
        rw [← hextra, mem_extraGensSet_iff, hmult]
        exact ⟨hx, hm⟩
    · rcases h with hm | ha'
      · refine multSet_subset_msgSet _ ?_
        rwa [hmult]
      · rw [← hextra, mem_extraGensSet_iff] at ha'
        exact ha'.1
  exact ⟨hmult, hextra, hmsg⟩

/-! ### Monomial Orders `degLex` and `ord1` -/

private noncomputable def ord1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 7 else if i = j then 1 else 0

private lemma isUnit_det_ord1Matrix : IsUnit ord1Matrix.det := by
  have hdet : ord1Matrix.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [ord1Matrix]
  rw [hdet]; exact isUnit_one

private lemma isGlobal_ord1Matrix : IsGlobalMonomialOrder (matrixMonomialLT ord1Matrix) := by
  refine (isGlobalMonomialOrder_matrixMonomialLT_iff isUnit_det_ord1Matrix).mpr ?_
  rw [isMatrixColumnFirstNonzeroPos_iff]
  intro j; fin_cases j
  · refine ⟨0, fun k hk ↦ False.elim (Fin.not_lt_zero k hk), by simp [ord1Matrix]⟩
  · refine ⟨0, fun k hk ↦ False.elim (Fin.not_lt_zero k hk), by simp [ord1Matrix]⟩

/-- The monomial order $\preceq_1$ on $\mathbb{N}^2$ defined in Example `\ref{ejemploTree}`
(`Strong_arXiv.tex`, lines 313–315): $x \prec_1 y$ iff $x_1 + 7 x_2 < y_1 + 7 y_2$, or
$x_1 + 7 x_2 = y_1 + 7 y_2$ and $x_2 < y_2$. -/
noncomputable def ord1 : MonomialOrder (Fin 2) :=
  @MonomialOrder.ofGlobalMonomialOrder (Fin 2) _ (matrixMonomialLT ord1Matrix) isGlobal_ord1Matrix

private lemma ord1_eq :
    ord1 = @MonomialOrder.ofGlobalMonomialOrder (Fin 2) _
      (matrixMonomialLT ord1Matrix) isGlobal_ord1Matrix := rfl

theorem monoLT_ord1_iff (x y : Fin 2 → ℕ) :
    monoLT ord1 x y ↔
      x 0 + 7 * x 1 < y 0 + 7 * y 1 ∨
        (x 0 + 7 * x 1 = y 0 + 7 * y 1 ∧ x 1 < y 1) := by
  rw [monoLT_def, ord1_eq]
  rw [@MonomialOrder.ofGlobalMonomialOrder_lt_iff (Fin 2) _ (matrixMonomialLT ord1Matrix)
    isGlobal_ord1Matrix, matrixMonomialLT_iff_exists_row]
  have h0 : ∀ z : Fin 2 → ℕ,
      ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm z j : ℕ) : ℝ)) 0 =
        ((z 0 + 7 * z 1 : ℕ) : ℝ) := fun z ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ord1Matrix]
  have h1 : ∀ z : Fin 2 → ℕ,
      ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm z j : ℕ) : ℝ)) 1 =
        ((z 1 : ℕ) : ℝ) := fun z ↦ by
    simp [Matrix.mulVec, dotProduct, ord1Matrix]
  constructor
  · rintro ⟨i, hlt, hgt⟩
    fin_cases i
    · change ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm x j : ℕ) : ℝ)) 0 <
          ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm y j : ℕ) : ℝ)) 0 at hgt
      rw [h0 x, h0 y] at hgt
      left; exact_mod_cast hgt
    · have heq := hlt 0 (by decide)
      change ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm x j : ℕ) : ℝ)) 0 =
          ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm y j : ℕ) : ℝ)) 0 at heq
      change ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm x j : ℕ) : ℝ)) 1 <
          ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm y j : ℕ) : ℝ)) 1 at hgt
      rw [h0 x, h0 y] at heq
      rw [h1 x, h1 y] at hgt
      right; exact ⟨by exact_mod_cast heq, by exact_mod_cast hgt⟩
  · rintro (h | ⟨heq, h⟩)
    · refine ⟨0, fun k hk ↦ False.elim (Fin.not_lt_zero k hk), ?_⟩
      rw [h0 x, h0 y]; exact_mod_cast h
    · refine ⟨1, fun k hk ↦ ?_, ?_⟩
      · fin_cases k
        · change ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm x j : ℕ) : ℝ)) 0 =
              ord1Matrix.mulVec (fun j ↦ ((Finsupp.equivFunOnFinite.symm y j : ℕ) : ℝ)) 0
          rw [h0 x, h0 y]; exact_mod_cast heq
        · simp at hk
      · rw [h1 x, h1 y]; exact_mod_cast h

theorem monoLT_degLex_iff (x y : Fin 2 → ℕ) :
    monoLT MonomialOrder.degLex x y ↔
      x 0 + x 1 < y 0 + y 1 ∨ (x 0 + x 1 = y 0 + y 1 ∧ x 0 < y 0) := by
  rw [monoLT_def, MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff, ofDegLex_toDegLex,
    ofDegLex_toDegLex]
  have hdeg : ∀ z : Fin 2 → ℕ, (Finsupp.equivFunOnFinite.symm z).degree = z 0 + z 1 := fun z ↦ by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
        simpa using Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_two]
    rfl
  have hlex : toLex (Finsupp.equivFunOnFinite.symm x) < toLex (Finsupp.equivFunOnFinite.symm y) ↔
      x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 < y 1) := by
    rw [Finsupp.Lex.lt_iff]
    constructor
    · rintro ⟨i, hlt, hgt⟩
      fin_cases i
      · exact Or.inl (by simpa using hgt)
      · exact Or.inr ⟨by simpa using hlt 0 (by decide), by simpa using hgt⟩
    · rintro (h0 | ⟨h0eq, h1⟩)
      · exact ⟨0, fun j hj ↦ False.elim (Fin.not_lt_zero j hj), by simpa using h0⟩
      · refine ⟨1, fun j hj ↦ ?_, by simpa using h1⟩
        fin_cases j
        · simpa using h0eq
        · simp at hj
  rw [hdeg x, hdeg y, hlex]
  omega

/-! ### Decidable Enumeration of $\mathcal{ST}(E_{13})$ up to Genus 6 (`EjemploTree`) -/

private def insertSorted (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs =>
    if p = q then q :: qs
    else if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) then p :: q :: qs
    else q :: insertSorted p qs

private def sortDedup : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

private lemma mem_insertSorted (p : ℕ × ℕ) (l : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    x ∈ insertSorted p l ↔ x = p ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons q qs ih =>
    unfold insertSorted
    split_ifs with h1 h2
    · subst h1; constructor <;> [intro hx; rintro (rfl | hx)] <;> simp_all [List.mem_cons]
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

private lemma mem_sortDedup (xs : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    x ∈ sortDedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortDedup]
  | cons a t ih =>
    simp only [sortDedup] at ih ⊢
    rw [mem_insertSorted, List.mem_cons, ih]

private def pairLT (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private instance instDecidablePairLT (p q : ℕ × ℕ) : Decidable (pairLT p q) := by
  unfold pairLT; infer_instance

private lemma pairLT_trans {a b c : ℕ × ℕ} (hab : pairLT a b) (hbc : pairLT b c) :
    pairLT a c := by
  rcases hab with h | ⟨h1, h2⟩ <;> rcases hbc with h' | ⟨h1', h2'⟩ <;>
    simp only [pairLT] at * <;> omega

private lemma pairLT_irrefl (a : ℕ × ℕ) : ¬ pairLT a a := by
  simp [pairLT]

private lemma pairLT_total_ne {p q : ℕ × ℕ} (hne : p ≠ q) (hnot : ¬ pairLT p q) :
    pairLT q p := by
  simp only [pairLT] at hnot ⊢
  by_cases h1 : q.1 < p.1; · exact Or.inl h1
  by_cases h1' : p.1 < q.1; · exact (hnot (Or.inl h1')).elim
  have heq1 : p.1 = q.1 := by omega
  have hne2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext heq1 h2)
  right; refine ⟨heq1.symm, by omega⟩

private lemma pairLT_sorted_insertSorted (p : ℕ × ℕ) {l : List (ℕ × ℕ)}
    (hl : l.Pairwise pairLT) : (insertSorted p l).Pairwise pairLT := by
  induction l with
  | nil => simp [insertSorted]
  | cons q qs ih =>
    unfold insertSorted
    split_ifs with h1 h2
    · exact hl
    · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hl⟩
      rcases List.mem_cons.mp hr with rfl | hr_qs
      · exact h2
      · exact pairLT_trans h2 ((List.pairwise_cons.mp hl).1 r hr_qs)
    · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ih (List.pairwise_cons.mp hl).2⟩
      rw [mem_insertSorted] at hr
      rcases hr with rfl | hr_qs
      · exact pairLT_total_ne h1 h2
      · exact (List.pairwise_cons.mp hl).1 r hr_qs

private lemma pairLT_sorted_sortDedup (xs : List (ℕ × ℕ)) :
    (sortDedup xs).Pairwise pairLT := by
  induction xs with
  | nil => simp [sortDedup]
  | cons a t ih => exact pairLT_sorted_insertSorted a ih

private lemma eq_of_pairwise_perm {l₁ l₂ : List (ℕ × ℕ)} (h₁ : l₁.Pairwise pairLT)
    (h₂ : l₂.Pairwise pairLT) (hperm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exfalso; exact List.not_mem_nil ((hperm b).mpr List.mem_cons_self)
  | cons a as ih =>
    cases l₂ with
    | nil => exfalso; exact List.not_mem_nil ((hperm a).mp List.mem_cons_self)
    | cons b bs =>
      have hab : a = b := by
        by_contra hne
        have ha_in : a ∈ b :: bs := (hperm a).mp List.mem_cons_self
        have hb_in : b ∈ a :: as := (hperm b).mpr List.mem_cons_self
        have ha_bs : a ∈ bs := (List.mem_cons.mp ha_in).resolve_left hne
        have hb_as : b ∈ as := (List.mem_cons.mp hb_in).resolve_left (Ne.symm hne)
        have hba := (List.pairwise_cons.mp h₂).1 a ha_bs
        have hab' := (List.pairwise_cons.mp h₁).1 b hb_as
        exact pairLT_irrefl a (pairLT_trans hab' hba)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x ↦ ?_
      have hx := hperm x
      have hxa : x ∈ as → x ≠ a := fun h heq ↦
        pairLT_irrefl a (heq ▸ (List.pairwise_cons.mp h₁).1 x h)
      have hxb : x ∈ bs → x ≠ a := fun h heq ↦
        pairLT_irrefl a (heq ▸ (List.pairwise_cons.mp h₂).1 x h)
      simp only [List.mem_cons] at hx
      exact ⟨fun h ↦ (hx.mp (Or.inr h)).resolve_left (hxa h),
        fun h ↦ (hx.mpr (Or.inr h)).resolve_left (hxb h)⟩

private def inRemBool (rem : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  isR13Bool p && !(p ∈ rem)

private def isExtraGenBool (rem cands : List (ℕ × ℕ)) (x : ℕ × ℕ) : Bool :=
  let allG := e13PairsList ++ cands
  inRemBool rem x && !(x ∈ e13PairsList) &&
    allG.all fun g ↦
      !(decide (g ≠ (0, 0) ∧ g ≠ x ∧ g.1 ≤ x.1 ∧ g.2 ≤ x.2) &&
        inRemBool rem g && inRemBool rem (x.1 - g.1, x.2 - g.2))

private def isStrongRemBool (rem A : List (ℕ × ℕ)) (a : ℕ × ℕ) : Bool :=
  e13PairsList.all fun e ↦
    let c1Ok := A.all fun a₁ ↦ A.all fun a₂ ↦
      if a₁ ≠ a₂ ∧ (a.1 + e.1, a.2 + e.2) = (a₁.1 + a₂.1, a₁.2 + a₂.2) then
        e13PairsList.any fun e₁ ↦
          decide (e₁ ≠ e ∧ e₁.1 ≤ a.1 + e.1 ∧ e₁.2 ≤ a.2 + e.2) &&
            inRemBool rem (a.1 + e.1 - e₁.1, a.2 + e.2 - e₁.2)
      else true
    let c2Ok := A.all fun a₁ ↦
      if (a.1 + e.1, a.2 + e.2) = (3 * a₁.1, 3 * a₁.2) then
        e13PairsList.any fun e₁ ↦
          decide (e₁ ≠ e ∧ e₁.1 ≤ a.1 + e.1 ∧ e₁.2 ≤ a.2 + e.2) &&
            inRemBool rem (a.1 + e.1 - e₁.1, a.2 + e.2 - e₁.2)
      else true
    c1Ok && c2Ok

private def nextCands (A : List (ℕ × ℕ)) (a : ℕ × ℕ) : List (ℕ × ℕ) :=
  sortDedup ((A.erase a) ++ [(2 * a.1, 2 * a.2)] ++
    e13PairsList.map fun e ↦ (a.1 + e.1, a.2 + e.2))

private def nodeLevels0 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([], [(5, 2), (5, 3), (9, 6), (13, 2)])]

private def nodeLevels1 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [ ([(5, 2)], [(5, 3), (7, 3), (9, 6), (13, 2)]),
    ([(5, 3)], [(5, 2), (7, 4), (9, 6), (13, 2)]),
    ([(9, 6)], [(5, 2), (5, 3), (13, 2), (15, 10)]),
    ([(13, 2)], [(5, 2), (5, 3), (9, 6), (20, 3)]) ]

private def nodeLevels2 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [ ([(5, 2), (5, 3)], [(7, 3), (7, 4), (9, 6), (13, 2)]),
    ([(5, 2), (7, 3)], [(5, 3), (9, 6), (13, 2)]),
    ([(5, 2), (9, 6)], [(5, 3), (7, 3), (13, 2), (15, 10)]),
    ([(5, 2), (13, 2)], [(5, 3), (7, 3), (9, 6), (20, 3)]),
    ([(5, 3), (7, 4)], [(5, 2), (9, 5), (9, 6), (13, 2)]),
    ([(5, 3), (9, 6)], [(5, 2), (7, 4), (11, 7), (13, 2), (15, 10)]),
    ([(5, 3), (13, 2)], [(5, 2), (7, 4), (9, 6), (20, 3)]),
    ([(9, 6), (13, 2)], [(5, 2), (5, 3), (15, 10), (20, 3)]),
    ([(9, 6), (15, 10)], [(5, 2), (5, 3), (13, 2), (21, 14)]),
    ([(13, 2), (20, 3)], [(5, 2), (5, 3), (9, 6), (27, 4)]) ]

private def nodeLevels3 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [ ([(5, 2), (5, 3), (7, 3)], [(7, 4), (9, 4), (9, 6), (13, 2)]),
    ([(5, 2), (5, 3), (7, 4)], [(7, 3), (9, 5), (9, 6), (13, 2)]),
    ([(5, 2), (5, 3), (9, 6)], [(7, 3), (7, 4), (11, 7), (13, 2), (15, 10)]),
    ([(5, 2), (5, 3), (13, 2)], [(7, 3), (7, 4), (9, 6), (20, 3)]),
    ([(5, 2), (7, 3), (9, 6)], [(5, 3), (13, 2), (15, 10)]),
    ([(5, 2), (7, 3), (13, 2)], [(5, 3), (9, 6), (20, 3)]),
    ([(5, 2), (9, 6), (13, 2)], [(5, 3), (7, 3), (15, 10), (20, 3)]),
    ([(5, 2), (9, 6), (15, 10)], [(5, 3), (7, 3), (13, 2), (21, 14)]),
    ([(5, 2), (13, 2), (20, 3)], [(5, 3), (7, 3), (9, 6), (27, 4)]),
    ([(5, 3), (7, 4), (9, 5)], [(5, 2), (9, 6), (13, 2)]),
    ([(5, 3), (7, 4), (9, 6)], [(5, 2), (9, 5), (11, 7), (13, 2), (15, 10)]),
    ([(5, 3), (7, 4), (13, 2)], [(5, 2), (9, 5), (9, 6), (20, 3)]),
    ([(5, 3), (9, 6), (11, 7)], [(5, 2), (7, 4), (13, 2), (15, 10)]),
    ([(5, 3), (9, 6), (13, 2)], [(5, 2), (7, 4), (11, 7), (15, 10), (20, 3)]),
    ([(5, 3), (9, 6), (15, 10)], [(5, 2), (7, 4), (11, 7), (13, 2), (21, 14)]),
    ([(5, 3), (13, 2), (20, 3)], [(5, 2), (7, 4), (9, 6), (27, 4)]),
    ([(9, 6), (13, 2), (15, 10)], [(5, 2), (5, 3), (20, 3), (21, 14)]),
    ([(9, 6), (13, 2), (20, 3)], [(5, 2), (5, 3), (15, 10), (27, 4)]),
    ([(9, 6), (15, 10), (21, 14)], [(5, 2), (5, 3), (13, 2), (27, 18)]),
    ([(13, 2), (20, 3), (27, 4)], [(5, 2), (5, 3), (9, 6), (34, 5)]) ]

private lemma nodeLevels_counts :
    nodeLevels0.length = 1 ∧ nodeLevels1.length = 4 ∧
      nodeLevels2.length = 10 ∧ nodeLevels3.length = 20 := by
  decide

private lemma nodeLevels_sorted_nodup :
    (nodeLevels0 ++ nodeLevels1 ++ nodeLevels2 ++ nodeLevels3).all (fun (rem, A) ↦
      decide (rem.Pairwise pairLT) &&
      rem.all isR13Bool &&
      decide (A.Pairwise (fun p q ↦ p ≠ q))) = true := by
  decide

private lemma nodeLevels_step_complete :
    ∀ (lvl : ℕ) (cur next : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
      (lvl = 0 ∧ cur = nodeLevels0 ∧ next = nodeLevels1) ∨
      (lvl = 1 ∧ cur = nodeLevels1 ∧ next = nodeLevels2) ∨
      (lvl = 2 ∧ cur = nodeLevels2 ∧ next = nodeLevels3) →
      ∀ (rem A : List (ℕ × ℕ)), (rem, A) ∈ cur →
        ∀ a ∈ A, isStrongRemBool rem A a = true →
          ∃ A', (insertSorted a rem, A') ∈ next := by
  rintro lvl cur next (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · intro rem A hcur a ha hstrong
    have hchk : nodeLevels0.all (fun (r, As) ↦
        As.all fun x ↦ !isStrongRemBool r As x ||
          nodeLevels1.any (fun p ↦ p.1 == insertSorted x r)) = true := by
      decide
    rw [List.all_eq_true] at hchk
    have hp := hchk (rem, A) hcur
    rw [List.all_eq_true] at hp
    have hx := hp a ha
    simp only [hstrong, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨r', A'⟩, hmem, hr'⟩ := hx
    exact ⟨A', hr' ▸ hmem⟩
  · intro rem A hcur a ha hstrong
    have hchk : nodeLevels1.all (fun (r, As) ↦
        As.all fun x ↦ !isStrongRemBool r As x ||
          nodeLevels2.any (fun p ↦ p.1 == insertSorted x r)) = true := by
      decide
    rw [List.all_eq_true] at hchk
    have hp := hchk (rem, A) hcur
    rw [List.all_eq_true] at hp
    have hx := hp a ha
    simp only [hstrong, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨r', A'⟩, hmem, hr'⟩ := hx
    exact ⟨A', hr' ▸ hmem⟩
  · intro rem A hcur a ha hstrong
    have hchk : nodeLevels2.all (fun (r, As) ↦
        As.all fun x ↦ !isStrongRemBool r As x ||
          nodeLevels3.any (fun p ↦ p.1 == insertSorted x r)) = true := by
      decide
    rw [List.all_eq_true] at hchk
    have hp := hchk (rem, A) hcur
    rw [List.all_eq_true] at hp
    have hx := hp a ha
    simp only [hstrong, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨r', A'⟩, hmem, hr'⟩ := hx
    exact ⟨A', hr' ▸ hmem⟩

private lemma nodeLevels_pred_complete :
    ∀ (lvl : ℕ) (cur next : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
      (lvl = 0 ∧ cur = nodeLevels0 ∧ next = nodeLevels1) ∨
      (lvl = 1 ∧ cur = nodeLevels1 ∧ next = nodeLevels2) ∨
      (lvl = 2 ∧ cur = nodeLevels2 ∧ next = nodeLevels3) →
      ∀ (rem' A' : List (ℕ × ℕ)), (rem', A') ∈ next →
        ∃ (rem A : List (ℕ × ℕ)) (a : ℕ × ℕ),
          (rem, A) ∈ cur ∧ a ∈ A ∧ isStrongRemBool rem A a = true ∧
          rem' = insertSorted a rem ∧
          A' = (nextCands A a).filter (isExtraGenBool rem' (nextCands A a)) := by
  rintro lvl cur next (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · intro rem' A' hmem
    have hchk : ∀ q ∈ nodeLevels1, ∃ p ∈ nodeLevels0, ∃ a ∈ p.2,
        isStrongRemBool p.1 p.2 a = true ∧ q.1 = insertSorted a p.1 ∧
        q.2 = (nextCands p.2 a).filter (isExtraGenBool q.1 (nextCands p.2 a)) := by
      decide
    obtain ⟨⟨rem, A⟩, hcur, a, ha, hstr, hrem, hA'⟩ := hchk (rem', A') hmem
    exact ⟨rem, A, a, hcur, ha, hstr, hrem, hA'⟩
  · intro rem' A' hmem
    have hchk : ∀ q ∈ nodeLevels2, ∃ p ∈ nodeLevels1, ∃ a ∈ p.2,
        isStrongRemBool p.1 p.2 a = true ∧ q.1 = insertSorted a p.1 ∧
        q.2 = (nextCands p.2 a).filter (isExtraGenBool q.1 (nextCands p.2 a)) := by
      decide
    obtain ⟨⟨rem, A⟩, hcur, a, ha, hstr, hrem, hA'⟩ := hchk (rem', A') hmem
    exact ⟨rem, A, a, hcur, ha, hstr, hrem, hA'⟩
  · intro rem' A' hmem
    have hchk : ∀ q ∈ nodeLevels3, ∃ p ∈ nodeLevels2, ∃ a ∈ p.2,
        isStrongRemBool p.1 p.2 a = true ∧ q.1 = insertSorted a p.1 ∧
        q.2 = (nextCands p.2 a).filter (isExtraGenBool q.1 (nextCands p.2 a)) := by
      decide
    obtain ⟨⟨rem, A⟩, hcur, a, ha, hstr, hrem, hA'⟩ := hchk (rem', A') hmem
    exact ⟨rem, A, a, hcur, ha, hstr, hrem, hA'⟩

/-- Subset of `R(E13)` obtained by removing the lattice points in `rem`. -/
def remToSet (rem : List (ℕ × ℕ)) : Set (Fin 2 → ℕ) :=
  {x : Fin 2 → ℕ | x ∈ bigSemigroup E13 ∧ (x 0, x 1) ∉ rem}

private lemma mem_remToSet_iff (rem : List (ℕ × ℕ)) (x : Fin 2 → ℕ) :
    x ∈ remToSet rem ↔ inRemBool rem (x 0, x 1) = true := by
  rw [remToSet, Set.mem_ofPred_eq, inRemBool, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, isR13Bool_eq_true_iff]

private def vecOfPair (p : ℕ × ℕ) : Fin 2 → ℕ := ![p.1, p.2]

private lemma vecOfPair_eq_iff (p : ℕ × ℕ) (x : Fin 2 → ℕ) :
    vecOfPair p = x ↔ p = (x 0, x 1) := by
  constructor
  · intro h; exact Prod.ext (congrFun h 0) (congrFun h 1)
  · intro h; subst h; ext i; fin_cases i <;> rfl

private lemma extraGenBool_sound_and_complete
    (S : AddSubmonoid (Fin 2 → ℕ)) (hmult : multSet S = E13)
    (rem cands : List (ℕ × ℕ))
    (hcarrier : (S : Set (Fin 2 → ℕ)) = remToSet rem)
    (hcands : extraGensSet S ⊆ vecOfPair '' {p | p ∈ cands})
    (hcands_ne0 : (0, 0) ∉ cands) :
    extraGensSet S = vecOfPair '' {p | p ∈ cands.filter (isExtraGenBool rem cands)} := by
  have hmemS : ∀ x : Fin 2 → ℕ, x ∈ S ↔ inRemBool rem (x 0, x 1) = true := fun x ↦ by
    rw [← SetLike.mem_coe, hcarrier, mem_remToSet_iff]
  have hmem_msg : ∀ g ∈ S, g ≠ 0 → g ∈ msgSet S →
      (g 0, g 1) ∈ e13PairsList ++ cands := by
    intro g _ _ hg_msg
    rw [List.mem_append]
    by_cases hgE : g ∈ E13
    · rw [mem_E13_iff] at hgE
      exact Or.inl hgE
    · have hgA : g ∈ extraGensSet S := mem_extraGensSet_iff.mpr ⟨hg_msg, hmult ▸ hgE⟩
      obtain ⟨p, hp, hpg⟩ := hcands hgA
      rw [vecOfPair_eq_iff] at hpg
      exact Or.inr (hpg ▸ hp)
  have hmin_iff : ∀ x : Fin 2 → ℕ, x ∈ S → x ≠ 0 → x ∉ E13 →
      (x ∈ extraGensSet S ↔
        (e13PairsList ++ cands).all (fun g ↦
          !(decide (g ≠ (0, 0) ∧ g ≠ (x 0, x 1) ∧ g.1 ≤ x 0 ∧ g.2 ≤ x 1) &&
            inRemBool rem g && inRemBool rem (x 0 - g.1, x 1 - g.2))) = true) := by
    intro x hxS hx0 hxE
    rw [mem_extraGensSet_iff, hmult]
    refine and_iff_left hxE |>.trans ?_
    rw [List.all_eq_true]
    constructor
    · intro hx_msg g hg
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra hbad
      push Not at hbad
      rcases hbad with ⟨⟨⟨hg0, hgx, hg1, hg2⟩, hg_in⟩, hrem_in⟩
      have hgS : vecOfPair g ∈ S := (hmemS _).mpr (by simpa [vecOfPair] using hg_in)
      have hg_ne0 : vecOfPair g ≠ 0 := fun h0 ↦ hg0 (Prod.ext (congrFun h0 0) (congrFun h0 1))
      have hremS : ![x 0 - g.1, x 1 - g.2] ∈ S :=
        (hmemS _).mpr (by simpa using hrem_in)
      have heq := (mem_msgSet_iff.mp hx_msg).2.2 (vecOfPair g) hgS hg_ne0
        (leMonoid_iff.mpr ⟨![x 0 - g.1, x 1 - g.2], hremS, by
          ext i; fin_cases i <;> simp [vecOfPair] <;> omega⟩)
      exact hgx (Prod.ext (congrFun heq 0) (congrFun heq 1))
    · intro hall
      rw [mem_msgSet_iff]
      refine ⟨hxS, hx0, fun y hyS hy0 hyx ↦ ?_⟩
      by_contra hyne
      have hnot_msg : ∃ g ∈ msgSet S, g ≠ x ∧ leMonoid S g x := by
        have hsum_ind : ∀ n : ℕ, ∀ z : Fin 2 → ℕ, coordSum z = n → z ∈ S → z ≠ 0 →
            leMonoid S z x → z ≠ x → ∃ g ∈ msgSet S, g ≠ x ∧ leMonoid S g x := by
          intro n
          induction n using Nat.strong_induction_on with
          | ind n ih =>
            intro z hzn hzS hz0 hzx hzne
            by_cases hz_msg : z ∈ msgSet S
            · exact ⟨z, hz_msg, hzne, hzx⟩
            · rw [mem_msgSet_iff] at hz_msg
              push Not at hz_msg
              obtain ⟨u, huS, hu0, huz, hune⟩ := hz_msg hzS hz0
              obtain ⟨v, hvS, huv⟩ := leMonoid_iff.mp huz
              have hv0 : v ≠ 0 := fun h0 ↦ hune (by simpa [h0] using huv)
              have hu_lt : coordSum u < n := by
                have := congrArg coordSum huv
                rw [coordSum_add, hzn] at this
                have := coordSum_pos_iff.mpr hv0
                omega
              have hux : leMonoid S u x := leMonoid_trans huz hzx
              have hux_ne : u ≠ x := by
                intro hux_eq; subst hux_eq
                obtain ⟨w, _, huw⟩ := leMonoid_iff.mp hzx
                have heq_w : u + (v + w) = u := by
                  calc u + (v + w) = (u + v) + w := (add_assoc u v w).symm
                    _ = z + w := by rw [huv]
                    _ = u := huw
                have hsumw := congrArg coordSum heq_w
                rw [coordSum_add, coordSum_add] at hsumw
                have := coordSum_pos_iff.mpr hv0
                omega
              exact ih (coordSum u) hu_lt u rfl huS hu0 hux hux_ne
        exact hsum_ind (coordSum y) y rfl hyS hy0 hyx hyne
      obtain ⟨g, hg_msg, hg_ne_x, hgx⟩ := hnot_msg
      have hg_m := mem_msgSet_iff.mp hg_msg
      have hg_pair := hmem_msg g hg_m.1 hg_m.2.1 hg_msg
      obtain ⟨r, hrS, hgr⟩ := leMonoid_iff.mp hgx
      have hg0 : (g 0, g 1) ≠ (0, 0) := fun h0 ↦ hg_m.2.1
        (by ext i; fin_cases i <;> [exact congrArg Prod.fst h0; exact congrArg Prod.snd h0])
      have hg_ne : (g 0, g 1) ≠ (x 0, x 1) := fun h ↦ hg_ne_x
        (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      have hg1 : g 0 ≤ x 0 := by have := congrFun hgr 0; simp at this; omega
      have hg2 : g 1 ≤ x 1 := by have := congrFun hgr 1; simp at this; omega
      have hr_eq : (x 0 - g 0, x 1 - g 1) = (r 0, r 1) := by
        have h0 := congrFun hgr 0; have h1 := congrFun hgr 1
        simp only [Pi.add_apply] at h0 h1; ext <;> omega
      have hchk := hall (g 0, g 1) hg_pair
      have hg_in := (hmemS g).mp hg_m.1
      have hr_in := hr_eq ▸ (hmemS r).mp hrS
      simp [hg0, hg_ne, hg1, hg2, hg_in, hr_in] at hchk
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_filter]
  constructor
  · intro hxA
    obtain ⟨p, hp, hpx⟩ := hcands hxA
    refine ⟨p, ?_, hpx⟩
    rw [vecOfPair_eq_iff] at hpx; subst hpx
    have hx_msg := (mem_extraGensSet_iff.mp hxA).1
    have hx_m := mem_msgSet_iff.mp hx_msg
    have hx_notE' : x ∉ E13 := by rw [← hmult]; exact (mem_extraGensSet_iff.mp hxA).2
    have hx_notE : (x 0, x 1) ∉ e13PairsList := fun h ↦ hx_notE' ((mem_E13_iff x).mpr h)
    have hcond := (hmin_iff x hx_m.1 hx_m.2.1 hx_notE').mp hxA
    simp only [isExtraGenBool, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, (hmemS x).mp hx_m.1]
    exact ⟨hp, ⟨⟨trivial, hx_notE⟩, by simpa [decide_eq_false_iff_not] using hcond⟩⟩
  · rintro ⟨p, ⟨hp, hbool⟩, rfl⟩
    simp only [isExtraGenBool, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hbool
    have hxS : vecOfPair p ∈ S := (hmemS _).mpr (by simpa [vecOfPair] using hbool.1.1)
    have hx_notE : vecOfPair p ∉ E13 := fun h ↦ hbool.1.2 <| by
      rw [mem_E13_iff] at h
      exact h
    have hx0 : vecOfPair p ≠ 0 := fun h ↦ hcands_ne0 <|
      (show p = (0, 0) from Prod.ext (congrFun h 0) (congrFun h 1)) ▸ hp
    exact (hmin_iff _ hxS hx0 hx_notE).mpr (by simpa [vecOfPair] using hbool.2)

private lemma satisfiesStrongRemovalConds_iff_bool
    (S : AddSubmonoid (Fin 2 → ℕ)) (hmult : multSet S = E13)
    (rem A : List (ℕ × ℕ)) (hcarrier : (S : Set (Fin 2 → ℕ)) = remToSet rem)
    (hA : extraGensSet S = vecOfPair '' {p | p ∈ A})
    (a : ℕ × ℕ) :
    SatisfiesStrongRemovalConds S (vecOfPair a) ↔ isStrongRemBool rem A a = true := by
  have hmemS : ∀ x : Fin 2 → ℕ, x ∈ S ↔ inRemBool rem (x 0, x 1) = true := fun x ↦ by
    rw [← SetLike.mem_coe, hcarrier, mem_remToSet_iff]
  have hmemE : ∀ e : Fin 2 → ℕ, e ∈ multSet S ↔ (e 0, e 1) ∈ e13PairsList := fun e ↦ by
    rw [hmult, mem_E13_iff, e13PairsList]
  have hmemA : ∀ x : Fin 2 → ℕ, x ∈ extraGensSet S ↔ (x 0, x 1) ∈ A := fun x ↦ by
    rw [hA]
    constructor
    · rintro ⟨p, hp, hpx⟩; rw [vecOfPair_eq_iff] at hpx; exact hpx ▸ hp
    · intro hx; exact ⟨(x 0, x 1), hx, by ext i; fin_cases i <;> rfl⟩
  rw [satisfiesStrongRemovalConds_iff, isStrongRemBool]
  simp only [List.all_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨hc1, hc2⟩ e he
    refine ⟨fun a₁ ha₁ a₂ ha₂ ↦ ?_, fun a₁ ha₁ ↦ ?_⟩
    · split_ifs with hcond
      · have he_m : vecOfPair e ∈ multSet S := (hmemE _).mpr (by simpa [vecOfPair] using he)
        have ha1_m : vecOfPair a₁ ∈ extraGensSet S :=
          (hmemA _).mpr (by simpa [vecOfPair] using ha₁)
        have ha2_m : vecOfPair a₂ ∈ extraGensSet S :=
          (hmemA _).mpr (by simpa [vecOfPair] using ha₂)
        have hne : vecOfPair a₁ ≠ vecOfPair a₂ := fun h ↦
          hcond.1 (Prod.ext (congrFun h 0) (congrFun h 1))
        have heq : vecOfPair a + vecOfPair e = vecOfPair a₁ + vecOfPair a₂ := by
          ext i; fin_cases i <;> simp only [Pi.add_apply, vecOfPair]
          · exact congrArg Prod.fst hcond.2
          · exact congrArg Prod.snd hcond.2
        obtain ⟨e₁, he₁_m, he₁_ne, hle⟩ :=
          hc1 (vecOfPair e) he_m (vecOfPair a₁) ha1_m (vecOfPair a₂) ha2_m hne heq
        obtain ⟨r, hrS, hr_eq⟩ := leMonoid_iff.mp hle
        rw [List.any_eq_true]
        refine ⟨(e₁ 0, e₁ 1), (hmemE e₁).mp he₁_m,
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ?_, ?_⟩⟩
        · have he1_ne' : (e₁ 0, e₁ 1) ≠ e := fun h ↦ he₁_ne (by
            ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
          have h0 := congrFun hr_eq 0; have h1 := congrFun hr_eq 1
          simp [vecOfPair] at h0 h1
          exact ⟨he1_ne', by omega, by omega⟩
        · have h0 := congrFun hr_eq 0; have h1 := congrFun hr_eq 1
          simp [vecOfPair] at h0 h1
          have hreq : (a.1 + e.1 - e₁ 0, a.2 + e.2 - e₁ 1) = (r 0, r 1) := by ext <;> omega
          exact hreq ▸ (hmemS r).mp hrS
      · rfl
    · split_ifs with hcond
      · have he_m : vecOfPair e ∈ multSet S := (hmemE _).mpr (by simpa [vecOfPair] using he)
        have ha1_m : vecOfPair a₁ ∈ extraGensSet S :=
          (hmemA _).mpr (by simpa [vecOfPair] using ha₁)
        have heq : vecOfPair a + vecOfPair e = 3 • vecOfPair a₁ := by
          ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecOfPair]
          · exact congrArg Prod.fst hcond
          · exact congrArg Prod.snd hcond
        obtain ⟨e₁, he₁_m, he₁_ne, hle⟩ := hc2 (vecOfPair e) he_m (vecOfPair a₁) ha1_m heq
        obtain ⟨r, hrS, hr_eq⟩ := leMonoid_iff.mp hle
        rw [List.any_eq_true]
        refine ⟨(e₁ 0, e₁ 1), (hmemE e₁).mp he₁_m,
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ?_, ?_⟩⟩
        · have he1_ne' : (e₁ 0, e₁ 1) ≠ e := fun h ↦ he₁_ne (by
            ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
          have h0 := congrFun hr_eq 0; have h1 := congrFun hr_eq 1
          simp [vecOfPair] at h0 h1
          exact ⟨he1_ne', by omega, by omega⟩
        · have h0 := congrFun hr_eq 0; have h1 := congrFun hr_eq 1
          simp [vecOfPair] at h0 h1
          have hreq : (a.1 + e.1 - e₁ 0, a.2 + e.2 - e₁ 1) = (r 0, r 1) := by ext <;> omega
          exact hreq ▸ (hmemS r).mp hrS
      · rfl
  · intro hall
    refine ⟨fun e he a₁ ha₁ a₂ ha₂ hne heq ↦ ?_, fun e he a₁ ha₁ heq ↦ ?_⟩
    · have hc1 := (hall (e 0, e 1) ((hmemE e).mp he)).1 (a₁ 0, a₁ 1) ((hmemA a₁).mp ha₁)
        (a₂ 0, a₂ 1) ((hmemA a₂).mp ha₂)
      have hne' : (a₁ 0, a₁ 1) ≠ (a₂ 0, a₂ 1) := fun h ↦ hne
        (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      have h0 := congrFun heq 0; have h1 := congrFun heq 1
      simp only [vecOfPair, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rw [ite_eq_left ⟨hne', Prod.ext h0 h1⟩, List.any_eq_true] at hc1
      obtain ⟨e₁, he₁E, hchk⟩ := hc1
      rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
      refine ⟨vecOfPair e₁, (hmemE _).mpr (by simpa [vecOfPair] using he₁E), ?_, ?_⟩
      · intro heq'
        exact hchk.1.1 (Prod.ext (congrFun heq' 0) (congrFun heq' 1))
      · refine leMonoid_iff.mpr ⟨![a.1 + e 0 - e₁.1, a.2 + e 1 - e₁.2],
          (hmemS _).mpr (by simpa using hchk.2), ?_⟩
        ext i; fin_cases i <;> simp [vecOfPair] <;> omega
    · have hc2 := (hall (e 0, e 1) ((hmemE e).mp he)).2 (a₁ 0, a₁ 1) ((hmemA a₁).mp ha₁)
      have h0 := congrFun heq 0; have h1 := congrFun heq 1
      simp only [vecOfPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      rw [ite_eq_left (Prod.ext h0 h1), List.any_eq_true] at hc2
      obtain ⟨e₁, he₁E, hchk⟩ := hc2
      rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
      refine ⟨vecOfPair e₁, (hmemE _).mpr (by simpa [vecOfPair] using he₁E), ?_, ?_⟩
      · intro heq'
        exact hchk.1.1 (Prod.ext (congrFun heq' 0) (congrFun heq' 1))
      · refine leMonoid_iff.mpr ⟨![a.1 + e 0 - e₁.1, a.2 + e 1 - e₁.2],
          (hmemS _).mpr (by simpa using hchk.2), ?_⟩
        ext i; fin_cases i <;> simp [vecOfPair] <;> omega

private def nodeLevels : ℕ → List (List (ℕ × ℕ) × List (ℕ × ℕ))
  | 0 => nodeLevels0
  | 1 => nodeLevels1
  | 2 => nodeLevels2
  | 3 => nodeLevels3
  | _ + 4 => []

private lemma nodeLevels_step (k : ℕ) (hk : k ≤ 2) (rem A : List (ℕ × ℕ))
    (hcur : (rem, A) ∈ nodeLevels k) (a : ℕ × ℕ) (ha : a ∈ A)
    (hstr : isStrongRemBool rem A a = true) :
    ∃ A', (insertSorted a rem, A') ∈ nodeLevels (k + 1) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact nodeLevels_step_complete 0 nodeLevels0 nodeLevels1 (Or.inl ⟨rfl, rfl, rfl⟩)
      rem A hcur a ha hstr
  · exact nodeLevels_step_complete 1 nodeLevels1 nodeLevels2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      rem A hcur a ha hstr
  · exact nodeLevels_step_complete 2 nodeLevels2 nodeLevels3 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      rem A hcur a ha hstr

private lemma nodeLevels_pred (k : ℕ) (hk : k ≤ 2) (rem' A' : List (ℕ × ℕ))
    (hp : (rem', A') ∈ nodeLevels (k + 1)) :
    ∃ (rem A : List (ℕ × ℕ)) (a : ℕ × ℕ),
      (rem, A) ∈ nodeLevels k ∧ a ∈ A ∧ isStrongRemBool rem A a = true ∧
      rem' = insertSorted a rem ∧
      A' = (nextCands A a).filter (isExtraGenBool rem' (nextCands A a)) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact nodeLevels_pred_complete 0 nodeLevels0 nodeLevels1 (Or.inl ⟨rfl, rfl, rfl⟩) rem' A' hp
  · exact nodeLevels_pred_complete 1 nodeLevels1 nodeLevels2
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) rem' A' hp
  · exact nodeLevels_pred_complete 2 nodeLevels2 nodeLevels3 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      rem' A' hp

private lemma remToSet_nil : remToSet [] = (bigSemigroup E13 : Set (Fin 2 → ℕ)) := by
  ext x
  rw [mem_remToSet_iff, inRemBool]
  simp [isR13Bool_eq_true_iff]

private lemma remToSet_insertSorted (a : ℕ × ℕ) (rem : List (ℕ × ℕ)) :
    remToSet (insertSorted a rem) = remToSet rem \ {vecOfPair a} := by
  ext x
  have hveq : (x 0, x 1) = a ↔ x = vecOfPair a := by
    rw [eq_comm, ← vecOfPair_eq_iff, eq_comm]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_remToSet_iff, inRemBool,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, mem_insertSorted, not_or, hveq]
  tauto

private lemma node_sound : ∀ d ≤ 3, ∀ p ∈ nodeLevels d,
    ∃ S : AddSubmonoid (Fin 2 → ℕ), S ∈ ST E13 ∧ genus S = 3 + d ∧
      (S : Set (Fin 2 → ℕ)) = remToSet p.1 ∧
      extraGensSet S = vecOfPair '' {q | q ∈ p.2} ∧
      (0, 0) ∉ p.2 := by
  intro d
  induction d with
  | zero =>
    intro _ p hp
    have hp_eq : p = ([], [(5, 2), (5, 3), (9, 6), (13, 2)]) := by
      simpa [nodeLevels, nodeLevels0] using hp
    subst hp_eq
    refine ⟨bigSemigroup E13, bigSemigroup_mem_ST isIncomparable_E13, genus_bigSemigroup_E13,
      remToSet_nil.symm, ?_, by decide⟩
    rw [multSet_and_extraGensSet_bigSemigroup_E13.2.1]
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_A13_iff]
    constructor
    · intro hx; exact ⟨(x 0, x 1), hx, by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact hq
  | succ k ih =>
    intro hk ⟨rem', A'⟩ hp
    obtain ⟨rem, A, a, hcur, ha_A, hstr, hrem', hA'⟩ := nodeLevels_pred k (by omega) rem' A' hp
    obtain ⟨S, hS_ST, hS_gen, hS_car, hS_A, hS_ne0⟩ := ih (by omega) (rem, A) hcur
    have hva_ex : vecOfPair a ∈ extraGensSet S := hS_A.symm ▸ ⟨a, ha_A, rfl⟩
    have ha_msg := (mem_extraGensSet_iff.mp hva_ex).1
    have hS_st := mem_ST_iff.mp hS_ST
    have hcond : SatisfiesStrongRemovalConds S (vecOfPair a) :=
      (satisfiesStrongRemovalConds_iff_bool S hS_st.2.2 rem A hS_car hS_A a).mpr hstr
    let S' := sdiffGenSubmonoid S ha_msg
    have hS'_ST : S' ∈ ST E13 := (sdiffGenSubmonoid_mem_ST_iff hS_ST hva_ex).mpr hcond
    have hS'_gen : genus S' = 3 + (k + 1) := by
      rw [genus_sdiffGenSubmonoid hS_st.1 ha_msg, hS_gen]; omega
    have hS'_car : (S' : Set (Fin 2 → ℕ)) = remToSet rem' := by
      rw [sdiffGenSubmonoid_def, hS_car, hrem', remToSet_insertSorted]
    have hcands_sub : extraGensSet S' ⊆ vecOfPair '' {p | p ∈ nextCands A a} := by
      have hsub := extraGensSet_sdiffGenSubmonoid_subset (isCSemigroup_iff.mp hS_st.1).1
        hS_st.2.1 hva_ex
      intro x hx
      rcases hsub hx with (⟨hxA, hne⟩ | rfl) | ⟨e, he_mult, rfl⟩
      · have hxA' : x ∈ vecOfPair '' {p | p ∈ A} := hS_A ▸ hxA
        obtain ⟨q, hqA, rfl⟩ := hxA'
        have hqa : q ≠ a := fun h ↦ hne (h ▸ rfl)
        refine ⟨q, ?_, rfl⟩
        change q ∈ nextCands A a
        rw [nextCands, mem_sortDedup, List.mem_append, List.mem_append]
        exact Or.inl (Or.inl ((List.mem_erase_of_ne hqa).mpr hqA))
      · refine ⟨(2 * a.1, 2 * a.2), ?_, ?_⟩
        · change (2 * a.1, 2 * a.2) ∈ nextCands A a
          rw [nextCands, mem_sortDedup, List.mem_append, List.mem_append]
          exact Or.inl (Or.inr List.mem_cons_self)
        · ext i; fin_cases i <;> simp [vecOfPair, two_mul]
      · rw [hS_st.2.2, mem_E13_iff] at he_mult
        refine ⟨(a.1 + e 0, a.2 + e 1), ?_, ?_⟩
        · change (a.1 + e 0, a.2 + e 1) ∈ nextCands A a
          rw [nextCands, mem_sortDedup, List.mem_append, List.mem_append]
          exact Or.inr (List.mem_map.mpr ⟨(e 0, e 1), he_mult, rfl⟩)
        · ext i; fin_cases i <;> rfl
    have hcands_ne0 : (0, 0) ∉ nextCands A a := by
      rw [nextCands, mem_sortDedup]
      simp only [List.mem_append, List.mem_singleton, List.mem_map]
      rintro ((h0 | h0) | ⟨e, heE, he0⟩)
      · exact hS_ne0 (List.mem_of_mem_erase h0)
      · have ha0 : a = (0, 0) := Prod.ext (by have := congrArg Prod.fst h0; omega)
          (by have := congrArg Prod.snd h0; omega)
        exact hS_ne0 (ha0 ▸ ha_A)
      · have : ∀ p ∈ e13PairsList, p ≠ (0, 0) := by decide
        exact this e heE (Prod.ext (by have := congrArg Prod.fst he0; omega)
          (by have := congrArg Prod.snd he0; omega))
    have hS'_A : extraGensSet S' = vecOfPair '' {p | p ∈ A'} := by
      rw [hA']
      exact extraGenBool_sound_and_complete S' (mem_ST_iff.mp hS'_ST).2.2 rem' (nextCands A a)
        hS'_car hcands_sub hcands_ne0
    have hA'_ne0 : (0, 0) ∉ A' := fun h ↦ hcands_ne0 (by
      rw [hA'] at h
      exact (List.mem_filter.mp h).1)
    exact ⟨S', hS'_ST, hS'_gen, hS'_car, hS'_A, hA'_ne0⟩

private lemma node_complete : ∀ d ≤ 3, ∀ S : AddSubmonoid (Fin 2 → ℕ),
    S ∈ ST E13 → genus S = 3 + d →
    ∃ p ∈ nodeLevels d, (S : Set (Fin 2 → ℕ)) = remToSet p.1 := by
  intro d
  induction d with
  | zero =>
    intro _ S hS hgen
    have hEq : S = bigSemigroup E13 :=
      eq_bigSemigroup_of_mem_ST_of_genus_le hS (by rw [hgen, genus_bigSemigroup_E13])
    refine ⟨([], [(5, 2), (5, 3), (9, 6), (13, 2)]), by simp [nodeLevels, nodeLevels0], ?_⟩
    rw [hEq, remToSet_nil]
  | succ k ih =>
    intro hk S hS hgen
    have hne : S ≠ bigSemigroup E13 := fun h ↦ by
      rw [h, genus_bigSemigroup_E13] at hgen; omega
    let P := adjoinFrob MonomialOrder.degLex E13 S
    have hP_ST : P ∈ ST E13 := adjoinFrob_mem_ST MonomialOrder.degLex hS hne
    have hP_gen : genus P = 3 + k := by
      have h1 := genus_adjoinFrob_add_one MonomialOrder.degLex hS hne
      dsimp only [P]
      omega
    obtain ⟨⟨rem, A⟩, hmem_k, hP_car⟩ := ih (by omega) P hP_ST hP_gen
    obtain ⟨P', _, _, hP'_car, hP'_A, _⟩ := node_sound k (by omega) (rem, A) hmem_k
    have hPP' : P = P' := SetLike.coe_injective (hP_car.trans hP'_car.symm)
    rw [← hPP'] at hP'_car hP'_A
    have hfb_ex : fbVal MonomialOrder.degLex E13 S ∈ extraGensSet P :=
      fbVal_mem_extraGensSet_adjoinFrob MonomialOrder.degLex hS hne
    obtain ⟨a, ha_A, ha_eq⟩ := (hP'_A ▸ hfb_ex)
    have hfb_ex' : vecOfPair a ∈ extraGensSet P := ha_eq ▸ hfb_ex
    have ha_msg : vecOfPair a ∈ msgSet P := (mem_extraGensSet_iff.mp hfb_ex').1
    have hS_eq : sdiffGenSubmonoid P ha_msg = S := by
      have hadj := adjoinFrob_sdiff_fbVal MonomialOrder.degLex hS hne
      refine SetLike.ext fun x ↦ ?_
      have hx := SetLike.ext_iff.mp hadj x
      simp only [mem_sdiffGenSubmonoid_iff] at hx ⊢
      rwa [ha_eq]
    have hcond : SatisfiesStrongRemovalConds P (vecOfPair a) :=
      (sdiffGenSubmonoid_mem_ST_iff hP_ST hfb_ex').mp (hS_eq.symm ▸ hS)
    have hbool : isStrongRemBool rem A a = true :=
      (satisfiesStrongRemovalConds_iff_bool P (mem_ST_iff.mp hP_ST).2.2 rem A hP'_car
        hP'_A a).mp hcond
    obtain ⟨A', hmem_next⟩ := nodeLevels_step k (by omega) rem A hmem_k a ha_A hbool
    refine ⟨(insertSorted a rem, A'), hmem_next, ?_⟩
    rw [← hS_eq, sdiffGenSubmonoid_def, hP'_car, remToSet_insertSorted]

private lemma nodeLevels_fst_pairwise_ne (d : ℕ) (hd : d ≤ 3) :
    ((nodeLevels d).map Prod.fst).Pairwise (fun r₁ r₂ ↦ r₁ ≠ r₂) := by
  have hchk :
      (nodeLevels0.map Prod.fst).Pairwise (fun a b ↦ (a != b) = true) ∧
      (nodeLevels1.map Prod.fst).Pairwise (fun a b ↦ (a != b) = true) ∧
      (nodeLevels2.map Prod.fst).Pairwise (fun a b ↦ (a != b) = true) ∧
      (nodeLevels3.map Prod.fst).Pairwise (fun a b ↦ (a != b) = true) := by
    decide
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
  · exact hchk.1.imp (fun h ↦ bne_iff_ne.mp h)
  · exact hchk.2.1.imp (fun h ↦ bne_iff_ne.mp h)
  · exact hchk.2.2.1.imp (fun h ↦ bne_iff_ne.mp h)
  · exact hchk.2.2.2.imp (fun h ↦ bne_iff_ne.mp h)

private lemma strongTreeLevel_card (m : MonomialOrder (Fin 2)) {d : ℕ} (hd : d ≤ 3) :
    (strongTreeLevel m E13 d).card = (nodeLevels d).length := by
  classical
  have hS_ex : ∀ p ∈ nodeLevels d,
      ∃ S ∈ strongTreeLevel m E13 d,
        (S : Set (Fin 2 → ℕ)) = remToSet p.1 := by
    intro p hp
    obtain ⟨S, hS_ST, hS_gen, hS_car, _, _⟩ := node_sound d hd p hp
    exact ⟨S, (mem_strongTreeLevel_iff isIncomparable_E13 d S).mpr
      ⟨hS_ST, by rw [hS_gen, genus_bigSemigroup_E13]⟩, hS_car⟩
  choose nodeSub hnode_mem hnode_car using hS_ex
  refine Finset.card_eq_of_bijective
    (fun i hi ↦ nodeSub ((nodeLevels d)[i]'hi) (List.getElem_mem hi))
    (fun S hS ↦ ?_) (fun i hi ↦ hnode_mem _ (List.getElem_mem hi)) (fun i j hi hj heq ↦ ?_)
  · rw [mem_strongTreeLevel_iff isIncomparable_E13] at hS
    rw [genus_bigSemigroup_E13] at hS
    obtain ⟨p, hp, hcar⟩ := node_complete d hd S hS.1 hS.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨i, hi, SetLike.coe_injective ((hnode_car _ hp).trans hcar.symm)⟩
  · by_contra hij
    have hpw := nodeLevels_fst_pairwise_ne d hd
    rw [List.pairwise_iff_getElem] at hpw
    have hneq_list : (nodeLevels d)[i].1 ≠ (nodeLevels d)[j].1 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 := hpw i j (by simpa using hi) (by simpa using hj) hlt
        simpa only [List.getElem_map] using h1
      · have h1 := hpw j i (by simpa using hj) (by simpa using hi) hgt
        simpa only [List.getElem_map] using h1.symm
    have hsorted : ∀ q ∈ nodeLevels d, q.1.Pairwise pairLT ∧ ∀ r ∈ q.1, isR13Bool r = true := by
      have hchk := nodeLevels_sorted_nodup
      rw [List.all_eq_true] at hchk
      intro q hq
      have hq_all : q ∈ nodeLevels0 ++ nodeLevels1 ++ nodeLevels2 ++ nodeLevels3 := by
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [List.mem_append] <;> tauto
      have hq' := hchk q hq_all
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq'
      exact ⟨hq'.1.1, hq'.1.2⟩
    have hi_mem := List.getElem_mem hi
    have hj_mem := List.getElem_mem hj
    have hcar_eq : remToSet ((nodeLevels d)[i]).1 = remToSet ((nodeLevels d)[j]).1 := by
      rw [← hnode_car _ hi_mem, ← hnode_car _ hj_mem, heq]
    apply hneq_list
    refine eq_of_pairwise_perm (hsorted _ hi_mem).1 (hsorted _ hj_mem).1 fun x ↦ ?_
    have hiff_in : ∀ r ∈ nodeLevels d, ∀ z : ℕ × ℕ,
        (z ∈ r.1) ↔ vecOfPair z ∈ bigSemigroup E13 ∧ vecOfPair z ∉ remToSet r.1 := by
      intro r hr z
      rw [mem_remToSet_iff, inRemBool, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      simp only [vecOfPair, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun hz ↦ ⟨(isR13Bool_eq_true_iff _).mp ((hsorted r hr).2 z hz),
        fun ⟨_, hnot⟩ ↦ hnot hz⟩, fun ⟨hzR, hnot⟩ ↦
          by_contra fun hzn ↦ hnot ⟨(isR13Bool_eq_true_iff _).mpr hzR, hzn⟩⟩
    rw [hiff_in _ hi_mem, hiff_in _ hj_mem, hcar_eq]

/-- Example `\ref{ejemploTree}` (`Strong_arXiv.tex`, lines 311–316): for every monomial order `m`,
`computeStrongTree m E13 6` has cardinality `35` (`1 + 4 + 10 + 20`), while the per-level counts
for `0, 1, 2, 3` are `1, 4, 10, 20`. -/
theorem exampleTree_computeStrongTree_card (m : MonomialOrder (Fin 2)) :
    (computeStrongTree m E13 6).card = 35 ∧
      ((strongTreeLevel m E13 0).card = 1 ∧
       (strongTreeLevel m E13 1).card = 4 ∧
       (strongTreeLevel m E13 2).card = 10 ∧
       (strongTreeLevel m E13 3).card = 20) := by
  classical
  have hc0 : (strongTreeLevel m E13 0).card = 1 :=
    (strongTreeLevel_card m (by omega)).trans nodeLevels_counts.1
  have hc1 : (strongTreeLevel m E13 1).card = 4 :=
    (strongTreeLevel_card m (by omega)).trans nodeLevels_counts.2.1
  have hc2 : (strongTreeLevel m E13 2).card = 10 :=
    (strongTreeLevel_card m (by omega)).trans nodeLevels_counts.2.2.1
  have hc3 : (strongTreeLevel m E13 3).card = 20 :=
    (strongTreeLevel_card m (by omega)).trans nodeLevels_counts.2.2.2
  refine ⟨?_, hc0, hc1, hc2, hc3⟩
  rw [computeStrongTree_def, ite_eq_right (by rw [genus_bigSemigroup_E13]; omega),
    genus_bigSemigroup_E13, show 6 - 3 + 1 = 4 by omega, Finset.card_biUnion]
  · simp [Finset.sum_range_succ, hc0, hc1, hc2, hc3]
  · intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    change Disjoint (strongTreeLevel m E13 i) (strongTreeLevel m E13 j)
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [mem_strongTreeLevel_iff isIncomparable_E13] at hSi hSj
    exact hij (by omega)

private lemma eq_of_mem_sdiff_rem913 (x : Fin 2 → ℕ)
    (hx : x ∈ (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ remToSet [(9, 6), (13, 2)]) :
    x = ![9, 6] ∨ x = ![13, 2] := by
  rw [Set.mem_sdiff, SetLike.mem_coe, mem_remToSet_iff, inRemBool] at hx
  have hxR : isR13Bool (x 0, x 1) = true := (isR13Bool_eq_true_iff x).mpr hx.1
  have hnot := hx.2
  simp only [hxR, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
    List.mem_cons, List.not_mem_nil, or_false] at hnot
  rcases hnot with h | h <;> [left; right] <;>
    (ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])

/-- Order dependence of the strong tree (`Strong_arXiv.tex`, line 316): the edge relations
`StrongTreeEdge MonomialOrder.degLex E13` and `StrongTreeEdge ord1 E13` are distinct, witnessed
by $T = R(E_{13}) \setminus \{(9, 6), (13, 2)\} \in \mathcal{ST}(E_{13})$ whose parent under
`degLex` is $R(E_{13}) \setminus \{(9, 6)\}$ whereas its parent under `ord1` is
$R(E_{13}) \setminus \{(13, 2)\}$. -/
theorem exampleTree_strongTreeEdge_ne :
    StrongTreeEdge MonomialOrder.degLex E13 ≠ StrongTreeEdge ord1 E13 := by
  have hmem2 : ([(9, 6), (13, 2)], [(5, 2), (5, 3), (15, 10), (20, 3)]) ∈ nodeLevels 2 := by
    change ([(9, 6), (13, 2)], [(5, 2), (5, 3), (15, 10), (20, 3)]) ∈ nodeLevels2
    decide
  obtain ⟨T, hT_ST, _, hT_car, _, _⟩ := node_sound 2 (by omega) _ hmem2
  have hmem9 : ([(9, 6)], [(5, 2), (5, 3), (13, 2), (15, 10)]) ∈ nodeLevels 1 := by
    change ([(9, 6)], [(5, 2), (5, 3), (13, 2), (15, 10)]) ∈ nodeLevels1
    decide
  obtain ⟨S9, hS9_ST, _, hS9_car, _, _⟩ := node_sound 1 (by omega) _ hmem9
  have hT_ne : T ≠ bigSemigroup E13 := by
    intro h
    have h1 : (![9, 6] : Fin 2 → ℕ) ∈ bigSemigroup E13 :=
      (isR13Bool_eq_true_iff _).mp (by decide)
    have h2 : (![9, 6] : Fin 2 → ℕ) ∉ T := by
      rw [← SetLike.mem_coe, hT_car]; change (![9, 6] : Fin 2 → ℕ) ∉ remToSet [(9, 6), (13, 2)]
      rw [mem_remToSet_iff]; decide
    exact h2 (h ▸ h1)
  have hsdiff_T :
      (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ (T : Set (Fin 2 → ℕ)) =
        (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ remToSet [(9, 6), (13, 2)] := by
    rw [hT_car]
  have hfin_T : ((bigSemigroup E13 : Set (Fin 2 → ℕ)) \ (T : Set (Fin 2 → ℕ))).Finite :=
    (isCSemigroup_iff.mp (mem_ST_iff.mp hT_ST).1).2.subset fun x ⟨hxR, hxT⟩ ↦
      mem_gaps_iff.mpr ⟨by rw [← intCone_multSet_eq (isCSemigroup_iff.mp (mem_ST_iff.mp hT_ST).1).1,
        (mem_ST_iff.mp hT_ST).2.2]; exact bigSemigroup_le_intCone E13 hxR, hxT⟩
  have h9_sdiff : (![9, 6] : Fin 2 → ℕ) ∈
      (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ (T : Set (Fin 2 → ℕ)) := by
    refine ⟨(isR13Bool_eq_true_iff _).mp (by decide), fun hmem ↦ ?_⟩
    change (![9, 6] : Fin 2 → ℕ) ∈ (T : Set (Fin 2 → ℕ)) at hmem
    rw [hT_car, mem_remToSet_iff] at hmem; simp [inRemBool] at hmem
  have h13_sdiff : (![13, 2] : Fin 2 → ℕ) ∈
      (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ (T : Set (Fin 2 → ℕ)) := by
    refine ⟨(isR13Bool_eq_true_iff _).mp (by decide), fun hmem ↦ ?_⟩
    change (![13, 2] : Fin 2 → ℕ) ∈ (T : Set (Fin 2 → ℕ)) at hmem
    rw [hT_car, mem_remToSet_iff] at hmem; simp [inRemBool] at hmem
  have hfb_degLex : fbVal MonomialOrder.degLex E13 T = ![13, 2] := by
    have hfb := fbVal_mem_sdiff MonomialOrder.degLex hfin_T ⟨_, h9_sdiff⟩
    rw [hsdiff_T] at hfb
    rcases eq_of_mem_sdiff_rem913 _ hfb with h | h
    · exfalso
      have hle := monoLE_fbVal_of_mem_sdiff MonomialOrder.degLex hfin_T h13_sdiff
      rw [h] at hle
      have hlt : monoLT MonomialOrder.degLex ![9, 6] ![13, 2] :=
        (monoLT_degLex_iff _ _).mpr (by decide)
      exact (monoLT_iff_not_monoLE MonomialOrder.degLex).mp hlt hle
    · exact h
  have hfb_ord1 : fbVal ord1 E13 T = ![9, 6] := by
    have hfb := fbVal_mem_sdiff ord1 hfin_T ⟨_, h9_sdiff⟩
    rw [hsdiff_T] at hfb
    rcases eq_of_mem_sdiff_rem913 _ hfb with h | h
    · exact h
    · exfalso
      have hle := monoLE_fbVal_of_mem_sdiff ord1 hfin_T h9_sdiff
      rw [h] at hle
      have hlt : monoLT ord1 ![13, 2] ![9, 6] := (monoLT_ord1_iff _ _).mpr (by decide)
      exact (monoLT_iff_not_monoLE ord1).mp hlt hle
  have hedge_degLex : StrongTreeEdge MonomialOrder.degLex E13 S9 T := by
    have hpar_eq : adjoinFrob MonomialOrder.degLex E13 T = S9 := by
      refine SetLike.coe_injective ?_
      rw [coe_adjoinFrob_of_mem_ST MonomialOrder.degLex hT_ST hT_ne, hfb_degLex, hT_car, hS9_car]
      ext x
      rw [Set.mem_union, Set.mem_singleton_iff, mem_remToSet_iff, mem_remToSet_iff]
      simp only [inRemBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · rintro (⟨hxR, h9, h13⟩ | rfl)
        · exact ⟨hxR, h9⟩
        · exact ⟨by decide, fun h ↦ by have := congrArg Prod.fst h; simp at this⟩
      · rintro ⟨hxR, h9⟩
        by_cases h13 : (x 0, x 1) = (13, 2)
        · right; ext i; fin_cases i <;> [exact congrArg Prod.fst h13; exact congrArg Prod.snd h13]
        · left; exact ⟨hxR, h9, h13⟩
    exact strongTreeEdge_iff.mpr ⟨hS9_ST, hT_ST, hT_ne, hpar_eq.symm⟩
  intro heq
  have hedge_ord1 : StrongTreeEdge ord1 E13 S9 T := heq ▸ hedge_degLex
  have hS9_eq := (strongTreeEdge_iff.mp hedge_ord1).2.2.2
  have h9_in_ord1 : (![9, 6] : Fin 2 → ℕ) ∈ S9 := by
    rw [hS9_eq, mem_adjoinFrob_iff ord1 hT_ST hT_ne, hfb_ord1]
    exact Or.inr rfl
  rw [← SetLike.mem_coe, hS9_car, mem_remToSet_iff] at h9_in_ord1
  simp [inRemBool] at h9_in_ord1

/-! ### Source Discrepancy Counterexamples (#3 and #4) -/

/-- Erratum #3 (`Algorithm \ref{AlgoritmoStrongTree}`, line 282): the loop guard `i ≤ g` runs
one extra iteration beyond genus `g`, so at `g = 3` (respectively `g = 6`) it would include
genus-`4` (respectively genus-`7`) semigroups such as removing `[(5,2), (5,3), (9,6), (13,2)]`
from `R(E13)`, which lies in `ST E13` with genus `7 > 6`. -/
theorem erratum3_level4_genus7_mem_ST :
    ∃ T ∈ ST E13, genus T = 7 ∧
      (T : Set (Fin 2 → ℕ)) = remToSet [(5, 2), (5, 3), (9, 6), (13, 2)] := by
  let rem3 : List (ℕ × ℕ) := [(5, 2), (5, 3), (9, 6)]
  let A3 : List (ℕ × ℕ) := [(7, 3), (7, 4), (11, 7), (13, 2), (15, 10)]
  have hmem3 : (rem3, A3) ∈ nodeLevels 3 := by
    change (rem3, A3) ∈ nodeLevels3
    decide
  obtain ⟨S3, hS3_ST, hS3_gen, hS3_car, hS3_A, _⟩ := node_sound 3 (by omega) _ hmem3
  have h13_ex : ![13, 2] ∈ extraGensSet S3 := by
    rw [hS3_A]
    exact ⟨(13, 2), by decide, rfl⟩
  have h13_msg := (mem_extraGensSet_iff.mp h13_ex).1
  have h13_cond : SatisfiesStrongRemovalConds S3 ![13, 2] := by
    have hst := mem_ST_iff.mp hS3_ST
    change SatisfiesStrongRemovalConds S3 (vecOfPair (13, 2))
    rw [satisfiesStrongRemovalConds_iff_bool S3 hst.2.2 rem3 A3 hS3_car hS3_A (13, 2)]
    decide
  refine ⟨sdiffGenSubmonoid S3 h13_msg,
    (sdiffGenSubmonoid_mem_ST_iff hS3_ST h13_ex).mpr h13_cond, ?_, ?_⟩
  · rw [genus_sdiffGenSubmonoid (mem_ST_iff.mp hS3_ST).1 h13_msg, hS3_gen]
  · ext x
    change x ∈ sdiffGenSubmonoid S3 h13_msg ↔ _
    rw [mem_sdiffGenSubmonoid_iff, ← SetLike.mem_coe, hS3_car, mem_remToSet_iff,
      mem_remToSet_iff]
    simp only [inRemBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      rem3, List.mem_cons, List.not_mem_nil, or_false, not_or]
    constructor
    · rintro ⟨⟨hxR, h52, h53, h96⟩, hne13⟩
      refine ⟨hxR, h52, h53, h96, fun h ↦ hne13 ?_⟩
      ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
    · rintro ⟨hxR, h52, h53, h96, h132⟩
      exact ⟨⟨hxR, h52, h53, h96⟩, fun h ↦ h132 (Prod.ext (congrFun h 0) (congrFun h 1))⟩

/-- Erratum #4 (`Strong_arXiv.tex`, line 317 and `tree1.pdf`/`tree2.pdf`): `(3, 2)` is a gap of
`R(E13)`, `R(E13) \ {(20, 3)}` is not closed under addition (`(7, 1) + (13, 2) = (20, 3)`),
so `R(E13) \ {(3, 2), (20, 3)} ≠ R(E13) \ {(13, 2), (20, 3)}` (the true strong semigroup shown at
that leaf has `13, 2` removed alongside `20, 3`; `tree1.pdf` mislabels `(13, 2)` as `(3, 2)`,
while `tree2.pdf` labels `(13, 2)` correctly), and `tree1.pdf`/`tree2.pdf` display only 15 nodes
(levels 0–2), omitting all 20 genus-`6` nodes of level 3. -/
theorem erratum4_tree_labels_and_counts :
    ![3, 2] ∈ gaps (bigSemigroup E13) ∧
    (![7, 1] ∈ (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![20, 3]} ∧
     ![13, 2] ∈ (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![20, 3]} ∧
     ![7, 1] + ![13, 2] ∉ (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![20, 3]}) ∧
    (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![3, 2], ![20, 3]} ≠
      (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![13, 2], ![20, 3]} ∧
    ((strongTreeLevel MonomialOrder.degLex E13 0).card +
     (strongTreeLevel MonomialOrder.degLex E13 1).card +
     (strongTreeLevel MonomialOrder.degLex E13 2).card = 15 ∧
     (strongTreeLevel MonomialOrder.degLex E13 3).card = 20) := by
  have h32_gap : (![3, 2] : Fin 2 → ℕ) ∈ gaps (bigSemigroup E13) := by
    rw [gaps_bigSemigroup_E13]; simp
  have h71_in : (![7, 1] : Fin 2 → ℕ) ∈ bigSemigroup E13 :=
    (isR13Bool_eq_true_iff _).mp (by decide)
  have h132_in : (![13, 2] : Fin 2 → ℕ) ∈ bigSemigroup E13 :=
    (isR13Bool_eq_true_iff _).mp (by decide)
  have h71_ne : (![7, 1] : Fin 2 → ℕ) ≠ ![20, 3] := fun h ↦ by
    have := congrFun h 0; simp at this
  have h132_ne : (![13, 2] : Fin 2 → ℕ) ≠ ![20, 3] := fun h ↦ by
    have := congrFun h 0; simp at this
  have hsum_eq : (![7, 1] : Fin 2 → ℕ) + ![13, 2] = ![20, 3] := by
    ext i; fin_cases i <;> rfl
  have hset_ne : (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![3, 2], ![20, 3]} ≠
      (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![13, 2], ![20, 3]} := by
    intro heq
    have hmem : (![13, 2] : Fin 2 → ℕ) ∈
        (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![3, 2], ![20, 3]} :=
      ⟨h132_in, by rintro (h | h) <;> have := congrFun h 0 <;> simp at this⟩
    rw [heq] at hmem
    exact hmem.2 (Or.inl rfl)
  have hc := (exampleTree_computeStrongTree_card MonomialOrder.degLex).2
  refine ⟨h32_gap, ⟨⟨h71_in, h71_ne⟩, ⟨h132_in, h132_ne⟩, fun h ↦ h.2 (hsum_eq ▸ rfl)⟩,
    hset_ne, ?_, hc.2.2.2⟩
  rw [hc.1, hc.2.1, hc.2.2.1]

end Papers.arxiv_2606_28420
