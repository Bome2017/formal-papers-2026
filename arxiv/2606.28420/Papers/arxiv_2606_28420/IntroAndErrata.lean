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

public import Papers.arxiv_2606_28420.Example11

import Mathlib.Tactic.FinCases

/-!
# Introduction Claims and Counterexample to the Converse of `\ref{lemaAperys}`

Formalizes the Section 1 claims (`Strong_arXiv.tex`, line 75) and the Erratum #1 counterexample
to the converse of Lemma `\ref{lemaAperys}` (`Strong_arXiv.tex`, lines 143–156):

1. **Section 1 (`Strong_arXiv.tex`, line 75)**:
   - Every affine semigroup `S` with `msgSet S = multSet S` (equivalently `extraGensSet S = ∅`)
     is strong (`isStrong_of_msgSet_eq_multSet`, `isStrong_of_extraGensSet_eq_empty`).
   - Unlike the numerical case, the intersection `S₁ ⊓ S₂` of two strong affine semigroups with
     the same multiplicity set `ESym = {(2,1), (1,2)}` need not be strong
     (`intro_inf_strong_not_isStrong`).
2. **Erratum #1 (`Strong_arXiv.tex`, lines 143–156, Lemma `\ref{lemaAperys}`)**:
   - The converse of Lemma `\ref{lemaAperys}` fails on `S = ⟨5, 6, 9⟩ ≤ Fin 1 → ℕ`:
     `apSet S (multSet S) = extraGensSet S ∪ {![12], ![18]} ∪ {0}`, yet `¬ IsStrong S`
     (`erratum1_apery_converse_false`).

## Source correspondence

- `Strong_arXiv.tex`, Section 1 (line 75) and Section 3 (lines 143–156).

## Formalization Notes

- Verified Lean counterexample for Erratum #1 (`erratum1_apery_converse_false`).
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

/-! ### Section 1: Abundancy (`msgSet = multSet`) and Non-Closure Under Intersection -/

section IntroductionClaims

/-- Section 1 (`Strong_arXiv.tex`, line 75): every affine semigroup with `msgSet S = multSet S`
is strong. -/
theorem isStrong_of_msgSet_eq_multSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (heq : msgSet S = multSet S) : IsStrong S := by
  have hA : extraGensSet S = ∅ := by simp [extraGensSet_def, heq]
  rw [isStrong_iff_forall_extraGens hS]
  exact ⟨fun _ ha ↦ (hA ▸ ha).elim, fun _ ha ↦ (hA ▸ ha).elim⟩

/-- Section 1 (`Strong_arXiv.tex`, line 75): every affine semigroup with `extraGensSet S = ∅`
is strong. -/
theorem isStrong_of_extraGensSet_eq_empty {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (heq : extraGensSet S = ∅) : IsStrong S := by
  rw [isStrong_iff_forall_extraGens hS]
  exact ⟨fun _ ha ↦ (heq ▸ ha).elim, fun _ ha ↦ (heq ▸ ha).elim⟩

private def esymPairs : List (ℕ × ℕ) := [(2, 1), (1, 2)]

/-- Symmetric two-ray multiplicity set `E_sym = {(2, 1), (1, 2)}` in `ℕ^2`. -/
def ESym : Set (Fin 2 → ℕ) := {x | (x 0, x 1) ∈ esymPairs}

theorem mem_ESym_iff (x : Fin 2 → ℕ) : x ∈ ESym ↔ (x 0, x 1) ∈ [(2, 1), (1, 2)] := by
  rw [ESym, esymPairs]; rfl

/-- Integer-cone membership characterization for `ESym`. -/
theorem mem_intCone_ESym_iff (x : Fin 2 → ℕ) :
    x ∈ intCone ESym ↔ x 1 ≤ 2 * x 0 ∧ x 0 ≤ 2 * x 1 := by
  have hiff := mem_intCone_twoRay_iff (r₀ := ![2, 1]) (r₁ := ![1, 2])
    (a₀ := 1) (b₀ := 2) (a₁ := 1) (b₁ := 2) (D := 3)
    ((mem_ESym_iff _).mpr (by decide)) ((mem_ESym_iff _).mpr (by decide)) (by decide)
    (fun e he ↦ by
      rw [mem_ESym_iff, List.mem_cons, List.mem_singleton] at he
      rcases he with h | h <;>
        (have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h; omega))
    (fun y h0 h1 ↦ by ext i; fin_cases i <;> simp <;> omega) x
  simpa only [one_mul] using hiff

private def isRSymBool (p : ℕ × ℕ) : Bool :=
  (p == (0, 0)) ||
    (decide (p.2 ≤ 2 * p.1 ∧ p.1 ≤ 2 * p.2) && !(p ∈ [(1, 1), (2, 2)]))

/-- Explicit membership characterization for `bigSemigroup ESym`. -/
theorem mem_bigSemigroup_ESym_iff (x : Fin 2 → ℕ) :
    x ∈ bigSemigroup ESym ↔
      x = 0 ∨ (x 1 ≤ 2 * x 0 ∧ x 0 ≤ 2 * x 1 ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2]) := by
  constructor
  · intro hx
    rcases mem_bigSemigroup_iff.mp hx with rfl | ⟨e, he, c, hc, rfl⟩
    · exact Or.inl rfl
    · rw [mem_intCone_ESym_iff] at hc
      rw [mem_ESym_iff, List.mem_cons, List.mem_singleton] at he
      right
      rcases he with h | h
      · have he0 := congrArg Prod.fst h; have he1 := congrArg Prod.snd h
        simp only at he0 he1
        refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩ <;> intro hbad
        · have := congrFun hbad 0; simp at this; omega
        · have h0 := congrFun hbad 0; have h1 := congrFun hbad 1; simp at h0 h1; omega
      · have he0 := congrArg Prod.fst h; have he1 := congrArg Prod.snd h
        simp only at he0 he1
        refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩ <;> intro hbad
        · have := congrFun hbad 1; simp at this; omega
        · have h0 := congrFun hbad 0; have h1 := congrFun hbad 1; simp at h0 h1; omega
  · rintro (rfl | ⟨h1, h2, hn1, hn2⟩)
    · exact (bigSemigroup ESym).zero_mem
    · by_cases h21 : 2 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 1 - 1 ≤ 2 * (x 0 - 2) ∧ x 0 - 2 ≤ 2 * (x 1 - 1)
      · refine mem_bigSemigroup_iff.mpr (Or.inr ⟨![2, 1], (mem_ESym_iff _).mpr (by decide),
          ![x 0 - 2, x 1 - 1], (mem_intCone_ESym_iff _).mpr ⟨h21.2.2.1, h21.2.2.2⟩, ?_⟩)
        ext i; fin_cases i <;> simp <;> omega
      · by_cases h12 : 1 ≤ x 0 ∧ 2 ≤ x 1 ∧ x 1 - 2 ≤ 2 * (x 0 - 1) ∧ x 0 - 1 ≤ 2 * (x 1 - 2)
        · refine mem_bigSemigroup_iff.mpr (Or.inr ⟨![1, 2], (mem_ESym_iff _).mpr (by decide),
            ![x 0 - 1, x 1 - 2], (mem_intCone_ESym_iff _).mpr ⟨h12.2.2.1, h12.2.2.2⟩, ?_⟩)
          ext i; fin_cases i <;> simp <;> omega
        · by_cases hx0 : x = 0
          · subst hx0; exact (bigSemigroup ESym).zero_mem
          · exfalso
            have hx0_nz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
              by_contra hno; push Not at hno
              exact hx0 (by ext i; fin_cases i <;> [exact hno.1; exact hno.2])
            have hne11 : (x 0, x 1) ≠ (1, 1) := fun h ↦ hn1
              (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
            have hne22 : (x 0, x 1) ≠ (2, 2) := fun h ↦ hn2
              (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
            have h11' : ¬ (x 0 = 1 ∧ x 1 = 1) := fun ⟨a, b⟩ ↦ hne11 (Prod.ext a b)
            have h22' : ¬ (x 0 = 2 ∧ x 1 = 2) := fun ⟨a, b⟩ ↦ hne22 (Prod.ext a b)
            omega

private lemma isRSymBool_eq_true_iff (x : Fin 2 → ℕ) :
    isRSymBool (x 0, x 1) = true ↔ x ∈ bigSemigroup ESym := by
  rw [mem_bigSemigroup_ESym_iff]
  simp only [isRSymBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not]
  constructor
  · rintro (h0 | ⟨⟨h1, h2⟩, h3⟩)
    · left; ext i; fin_cases i <;> [exact congrArg Prod.fst h0; exact congrArg Prod.snd h0]
    · right; refine ⟨h1, h2, fun h ↦ h3 (Or.inl ?_), fun h ↦ h3 (Or.inr ?_)⟩ <;>
        exact Prod.ext (congrFun h 0) (congrFun h 1)
  · rintro (rfl | ⟨h1, h2, hn1, hn2⟩)
    · exact Or.inl rfl
    · right; refine ⟨⟨h1, h2⟩, fun h ↦ h.elim (fun h' ↦ hn1 ?_) (fun h' ↦ hn2 ?_)⟩ <;>
        (ext i; fin_cases i <;> [exact congrArg Prod.fst h'; exact congrArg Prod.snd h'])

/-- `ESym = {(2, 1), (1, 2)}` is `C(ESym)`-incomparable. -/
theorem isIncomparable_ESym : IsIncomparable ESym := by
  refine isIncomparable_iff.mpr ⟨?_, fun e he h0 ↦ ?_, fun e₁ he₁ e₂ he₂ hle ↦ ?_⟩
  · have hsub : ESym ⊆ (fun p : ℕ × ℕ ↦ ![p.1, p.2]) '' (esymPairs.toFinset : Set (ℕ × ℕ)) :=
      fun x hx ↦ ⟨(x 0, x 1), List.mem_toFinset.mpr hx, by ext i; fin_cases i <;> rfl⟩
    exact ((esymPairs.toFinset).finite_toSet.image _).subset hsub
  · rw [mem_ESym_iff, List.mem_cons, List.mem_singleton] at he
    rcases he with h | h <;>
      (have h00 := congrFun h0 0; have hp := congrArg Prod.fst h; simp at h00 hp; omega)
  · rw [mem_ESym_iff, List.mem_cons, List.mem_singleton] at he₁ he₂
    obtain ⟨c, _, hsum⟩ := leMonoid_iff.mp hle
    have h0 := congrFun hsum 0; have h1 := congrFun hsum 1; simp at h0 h1
    rcases he₁ with h₁ | h₁ <;> rcases he₂ with h₂ | h₂ <;>
      (have a0 := congrArg Prod.fst h₁; have a1 := congrArg Prod.snd h₁;
       have b0 := congrArg Prod.fst h₂; have b1 := congrArg Prod.snd h₂;
       simp only at a0 a1 b0 b1)
    · ext i; fin_cases i <;> simp <;> omega
    · exfalso; omega
    · exfalso; omega
    · ext i; fin_cases i <;> simp <;> omega

private lemma extraGensSet_bigSemigroup_ESym :
    extraGensSet (bigSemigroup ESym) =
      {x : Fin 2 → ℕ | (x 0, x 1) ∈ [(2, 3), (3, 2), (3, 4), (4, 3)]} := by
  have hmult : multSet (bigSemigroup ESym) = ESym := multSet_bigSemigroup isIncomparable_ESym
  let aSymPairs : List (ℕ × ℕ) := [(2, 3), (3, 2), (3, 4), (4, 3)]
  ext x
  rw [mem_extraGensSet_iff, hmult]
  constructor
  · rintro ⟨hx_msg, hx_not_E⟩
    have hx_m := mem_msgSet_iff.mp hx_msg
    have hx_cone : x 1 ≤ 2 * x 0 ∧ x 0 ≤ 2 * x 1 := by
      rw [mem_bigSemigroup_ESym_iff] at hx_m
      rcases hx_m.1 with rfl | ⟨h1, h2, _⟩
      · exact (hx_m.2.1 rfl).elim
      · exact ⟨h1, h2⟩
    have hsmall : x 0 ≤ 4 ∧ x 1 ≤ 4 := by
      by_contra hbig
      have hex : ∃ e ∈ esymPairs, e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
          x 0 - e.1 + (x 1 - e.2) > 0 ∧ isRSymBool (x 0 - e.1, x 1 - e.2) = true := by
        by_cases h21 : 2 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 1 - 1 ≤ 2 * (x 0 - 2) ∧ x 0 - 2 ≤ 2 * (x 1 - 1) ∧
            ¬ (x 0 - 2 = 1 ∧ x 1 - 1 = 1) ∧ ¬ (x 0 - 2 = 2 ∧ x 1 - 1 = 2)
        · refine ⟨(2, 1), by decide, h21.1, h21.2.1, by omega, ?_⟩
          simp only [isRSymBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
            decide_eq_false_iff_not, not_or, Prod.ext_iff]
          right; exact ⟨⟨h21.2.2.1, h21.2.2.2.1⟩, h21.2.2.2.2.1, h21.2.2.2.2.2⟩
        · refine ⟨(1, 2), by decide, by omega, by omega, by omega, ?_⟩
          simp only [isRSymBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
            decide_eq_false_iff_not, not_or, Prod.ext_iff]
          right; omega
      obtain ⟨e, heE, _, _, hpos, hrem⟩ := hex
      have heR : ![e.1, e.2] ∈ bigSemigroup ESym := closure_le_bigSemigroup ESym
        (AddSubmonoid.subset_closure ((mem_ESym_iff _).mpr (by simpa [esymPairs] using heE)))
      have he0 : ![e.1, e.2] ≠ 0 := fun h0 ↦ by
        have : ∀ p ∈ esymPairs, p ≠ (0, 0) := by decide
        exact this e heE (Prod.ext (congrFun h0 0) (congrFun h0 1))
      have hremR : ![x 0 - e.1, x 1 - e.2] ∈ bigSemigroup ESym :=
        (isRSymBool_eq_true_iff _).mp hrem
      have heq := hx_m.2.2 ![e.1, e.2] heR he0 (leMonoid_iff.mpr ⟨_, hremR, by
        ext i; fin_cases i <;> simp <;> omega⟩)
      have h0 := congrFun heq 0; have h1 := congrFun heq 1
      have hbnd : e.1 ≤ 2 ∧ e.2 ≤ 2 := by
        have : ∀ p ∈ esymPairs, p.1 ≤ 2 ∧ p.2 ≤ 2 := by decide
        exact this e heE
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      omega
    have hbox : ∀ a ≤ 4, ∀ b ≤ 4,
        (!(isRSymBool (a, b) && !(a == 0 && b == 0) &&
          !((a, b) ∈ esymPairs) && !((a, b) ∈ aSymPairs)) ||
          (esymPairs ++ aSymPairs).any (fun e ↦
            decide (e.1 ≤ a ∧ e.2 ≤ b ∧ (e.1 < a ∨ e.2 < b)) &&
              isRSymBool (a - e.1, b - e.2))) = true := by
      decide
    have hchk := hbox (x 0) hsmall.1 (x 1) hsmall.2
    have hR : isRSymBool (x 0, x 1) = true := (isRSymBool_eq_true_iff x).mpr hx_m.1
    have h0 : (x 0 == 0 && x 1 == 0) = false := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h ↦ hx_m.2.1 (by ext i; fin_cases i <;> simp [hx0, h])
        rw [Bool.and_eq_false_iff]; right; simp [hx1]
      · simp [hx0]
    by_contra hnA
    have h1e : decide ((x 0, x 1) ∈ esymPairs) = false :=
      decide_eq_false fun h ↦ hx_not_E ((mem_ESym_iff x).mpr h)
    have h1a : decide ((x 0, x 1) ∈ aSymPairs) = false := decide_eq_false hnA
    have hchk' : (esymPairs ++ aSymPairs).any (fun e ↦
        decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧ (e.1 < x 0 ∨ e.2 < x 1)) &&
          isRSymBool (x 0 - e.1, x 1 - e.2)) = true := by
      simpa [hR, h0, h1e, h1a] using hchk
    rw [List.any_eq_true] at hchk'
    obtain ⟨g, hg, hcond⟩ := hchk'
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hgR : ![g.1, g.2] ∈ bigSemigroup ESym := (isRSymBool_eq_true_iff _).mp (by
      have : ∀ p ∈ esymPairs ++ aSymPairs, isRSymBool p = true := by decide
      exact this g hg)
    have hg0 : ![g.1, g.2] ≠ 0 := fun h0' ↦ by
      have : ∀ p ∈ esymPairs ++ aSymPairs, p ≠ (0, 0) := by decide
      exact this g hg (Prod.ext (congrFun h0' 0) (congrFun h0' 1))
    have hremR : ![x 0 - g.1, x 1 - g.2] ∈ bigSemigroup ESym :=
      (isRSymBool_eq_true_iff _).mp hcond.2
    have heq := hx_m.2.2 ![g.1, g.2] hgR hg0 (leMonoid_iff.mpr ⟨_, hremR, by
      ext i; fin_cases i <;> simp <;> omega⟩)
    have hgx0 := congrFun heq 0; have hgx1 := congrFun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgx0 hgx1
    omega
  · intro hxA
    change (x 0, x 1) ∈ aSymPairs at hxA
    have hxR : x ∈ bigSemigroup ESym := (isRSymBool_eq_true_iff x).mp (by
      have : ∀ p ∈ aSymPairs, isRSymBool p = true := by decide
      exact this (x 0, x 1) hxA)
    have hx0 : x ≠ 0 := fun h0 ↦ by
      have : ∀ p ∈ aSymPairs, p ≠ (0, 0) := by decide
      exact this (x 0, x 1) hxA (Prod.ext (congrFun h0 0) (congrFun h0 1))
    have hx_notE : x ∉ ESym := by
      have : ∀ p ∈ aSymPairs, p ∉ esymPairs := by decide
      rw [mem_ESym_iff]; exact this (x 0, x 1) hxA
    refine ⟨mem_msgSet_of_mem_fin2 x hxR hx0 ?_, hx_notE⟩
    intro a ha b hb habR hab0 habrem
    have hxbnd : x 0 ≤ 4 ∧ x 1 ≤ 4 := by
      have : ∀ p ∈ aSymPairs, p.1 ≤ 4 ∧ p.2 ≤ 4 := by decide
      exact this (x 0, x 1) hxA
    have hchk_b : ∀ p ∈ aSymPairs, ∀ a ≤ 4, ∀ b ≤ 4,
        (!(a ≤ p.1 && b ≤ p.2 && isRSymBool (a, b) && !(a == 0 && b == 0) &&
          isRSymBool (p.1 - a, p.2 - b)) || (a == p.1 && b == p.2)) = true := by
      decide
    have hpre_a : isRSymBool (a, b) = true := (isRSymBool_eq_true_iff ![a, b]).mpr habR
    have hpre_r : isRSymBool (x 0 - a, x 1 - b) = true :=
      (isRSymBool_eq_true_iff ![x 0 - a, x 1 - b]).mpr habrem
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

private lemma strong_sdiff_ESym (p : ℕ × ℕ) (hp : p = (3, 4) ∨ p = (4, 3))
    (hp_ex : ![p.1, p.2] ∈ extraGensSet (bigSemigroup ESym)) :
    let S := sdiffGenSubmonoid (bigSemigroup ESym) (mem_extraGensSet_iff.mp hp_ex).1
    S ∈ ST ESym ∧
      (S : Set (Fin 2 → ℕ)) = (bigSemigroup ESym : Set (Fin 2 → ℕ)) \ {![p.1, p.2]} := by
  intro S
  refine ⟨?_, sdiffGenSubmonoid_def _ _⟩
  rw [sdiffGenSubmonoid_mem_ST_iff (bigSemigroup_mem_ST isIncomparable_ESym) hp_ex,
    satisfiesStrongRemovalConds_iff]
  have hmult : multSet (bigSemigroup ESym) = ESym := multSet_bigSemigroup isIncomparable_ESym
  rw [hmult, extraGensSet_bigSemigroup_ESym]
  have hchk1 : ∀ p ∈ [(3, 4), (4, 3)], ∀ e ∈ esymPairs,
      ∀ a₁ ∈ [(2, 3), (3, 2), (3, 4), (4, 3)], ∀ a₂ ∈ [(2, 3), (3, 2), (3, 4), (4, 3)],
      a₁ ≠ a₂ → (p.1 + e.1, p.2 + e.2) = (a₁.1 + a₂.1, a₁.2 + a₂.2) →
      ∃ e₁ ∈ esymPairs, e₁ ≠ e ∧ e₁.1 ≤ p.1 + e.1 ∧ e₁.2 ≤ p.2 + e.2 ∧
        isRSymBool (p.1 + e.1 - e₁.1, p.2 + e.2 - e₁.2) = true := by
    decide
  have hchk2 : ∀ p ∈ [(3, 4), (4, 3)], ∀ e ∈ esymPairs,
      ∀ a₁ ∈ [(2, 3), (3, 2), (3, 4), (4, 3)],
      (p.1 + e.1, p.2 + e.2) ≠ (3 * a₁.1, 3 * a₁.2) := by
    decide
  have hpm : p ∈ [(3, 4), (4, 3)] := by rcases hp with rfl | rfl <;> decide
  constructor
  · intro e he a₁ ha₁ a₂ ha₂ hne heq
    rw [mem_ESym_iff] at he
    have hne' : (a₁ 0, a₁ 1) ≠ (a₂ 0, a₂ 1) := fun h ↦ hne
      (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
    have heq' : (p.1 + e 0, p.2 + e 1) = (a₁ 0 + a₂ 0, a₁ 1 + a₂ 1) := by
      have h0 := congrFun heq 0; have h1 := congrFun heq 1
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext h0 h1
    obtain ⟨e₁, he₁E, he₁_ne, hle1, hle2, hrem⟩ :=
      hchk1 p hpm (e 0, e 1) he (a₁ 0, a₁ 1) ha₁ (a₂ 0, a₂ 1) ha₂ hne' heq'
    refine ⟨![e₁.1, e₁.2], (mem_ESym_iff _).mpr (by simpa [esymPairs] using he₁E), ?_,
      leMonoid_iff.mpr ⟨![p.1 + e 0 - e₁.1, p.2 + e 1 - e₁.2],
        (isRSymBool_eq_true_iff _).mp hrem, ?_⟩⟩
    · intro h0; exact he₁_ne (Prod.ext (congrFun h0 0) (congrFun h0 1))
    · ext i; fin_cases i <;> simp <;> omega
  · intro e he a₁ ha₁ heq
    rw [mem_ESym_iff] at he
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact (hchk2 p hpm (e 0, e 1) he (a₁ 0, a₁ 1) ha₁ (Prod.ext h0 h1)).elim

/-- Section 1 (`Strong_arXiv.tex`, line 75): the intersection of two strong affine semigroups with
the same multiplicity set `ESym` need not be strong. Specifically, `S₁ = R(ESym) \ {(3,4)}` and
`S₂ = R(ESym) \ {(4,3)}` both belong to `ST ESym`, yet `S₁ ⊓ S₂` has `(S₁ ⊓ S₂).FG` and
`multSet (S₁ ⊓ S₂) = ESym` while `¬ IsStrong (S₁ ⊓ S₂)`. -/
theorem intro_inf_strong_not_isStrong :
    ∃ S₁ S₂ : AddSubmonoid (Fin 2 → ℕ),
      S₁ ∈ ST ESym ∧ S₂ ∈ ST ESym ∧
      (S₁ ⊓ S₂).FG ∧ multSet (S₁ ⊓ S₂) = ESym ∧ ¬ IsStrong (S₁ ⊓ S₂) := by
  have h34_ex : ![3, 4] ∈ extraGensSet (bigSemigroup ESym) := by
    rw [extraGensSet_bigSemigroup_ESym]; decide
  have h43_ex : ![4, 3] ∈ extraGensSet (bigSemigroup ESym) := by
    rw [extraGensSet_bigSemigroup_ESym]; decide
  obtain ⟨hS1_ST, hS1_car⟩ := strong_sdiff_ESym (3, 4) (Or.inl rfl) h34_ex
  obtain ⟨hS2_ST, hS2_car⟩ := strong_sdiff_ESym (4, 3) (Or.inr rfl) h43_ex
  let S₁ := sdiffGenSubmonoid (bigSemigroup ESym) (mem_extraGensSet_iff.mp h34_ex).1
  let S₂ := sdiffGenSubmonoid (bigSemigroup ESym) (mem_extraGensSet_iff.mp h43_ex).1
  have hle_big : S₁ ⊓ S₂ ≤ bigSemigroup ESym :=
    inf_le_left.trans (le_bigSemigroup_of_mem_ST hS1_ST)
  have hfin_big : ((bigSemigroup ESym : Set (Fin 2 → ℕ)) \
      ((S₁ ⊓ S₂ : AddSubmonoid (Fin 2 → ℕ)) : Set (Fin 2 → ℕ))).Finite := by
    have hsub : ((bigSemigroup ESym : Set (Fin 2 → ℕ)) \
        ((S₁ ⊓ S₂ : AddSubmonoid (Fin 2 → ℕ)) : Set (Fin 2 → ℕ))) ⊆ {![3, 4], ![4, 3]} := by
      intro x ⟨hxR, hx12⟩
      change x ∉ S₁ ⊓ S₂ at hx12
      rw [AddSubmonoid.mem_inf, not_and_or] at hx12
      rcases hx12 with hx1 | hx2
      · have : x ∈ (bigSemigroup ESym : Set (Fin 2 → ℕ)) \ (S₁ : Set (Fin 2 → ℕ)) := ⟨hxR, hx1⟩
        rw [hS1_car] at this; exact Or.inl (by_contra fun h ↦ this.2 ⟨hxR, h⟩)
      · have : x ∈ (bigSemigroup ESym : Set (Fin 2 → ℕ)) \ (S₂ : Set (Fin 2 → ℕ)) := ⟨hxR, hx2⟩
        rw [hS2_car] at this; exact Or.inr (by_contra fun h ↦ this.2 ⟨hxR, h⟩)
    exact (Set.toFinite {![3, 4], ![4, 3]}).subset hsub
  have hfg12 : (S₁ ⊓ S₂).FG := fg_of_le_of_finite_sdiff hle_big
    (fg_bigSemigroup (isIncomparable_iff.mp isIncomparable_ESym).1) hfin_big
  have hE_sub : ESym ⊆ ((S₁ ⊓ S₂ : AddSubmonoid (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) := fun e he ↦ by
    have he1 := (mem_ST_iff.mp hS1_ST).2.2 ▸ multSet_subset S₁
    have he2 := (mem_ST_iff.mp hS2_ST).2.2 ▸ multSet_subset S₂
    exact ⟨he1 he, he2 he⟩
  have hmult12 : multSet (S₁ ⊓ S₂) = ESym := by
    have hint : intCone ((S₁ ⊓ S₂ : AddSubmonoid (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) = intCone ESym :=
      le_antisymm (intCone_bigSemigroup (E := ESym) ▸
        intCone_mono (SetLike.coe_subset_coe.mpr hle_big)) (intCone_mono hE_sub)
    ext x; rw [mem_multSet_iff, hint]
    constructor
    · rintro ⟨hx12, hx0, hmin⟩
      obtain ⟨e, heE, hex⟩ := exists_mult_le_of_mem (hle_big hx12) hx0
      rw [multSet_bigSemigroup isIncomparable_ESym] at heE; rw [intCone_bigSemigroup] at hex
      exact (hmin e (hE_sub heE) ((isIncomparable_iff.mp isIncomparable_ESym).2.1 e heE) hex) ▸ heE
    · intro hxE
      refine ⟨hE_sub hxE, (isIncomparable_iff.mp isIncomparable_ESym).2.1 x hxE,
        fun y hy hy0 hyx ↦ ?_⟩
      obtain ⟨e, heE, hey⟩ := exists_mult_le_of_mem (hle_big hy) hy0
      rw [multSet_bigSemigroup isIncomparable_ESym] at heE; rw [intCone_bigSemigroup] at hey
      have := (isIncomparable_iff.mp isIncomparable_ESym).2.2 e heE x hxE (leMonoid_trans hey hyx)
      subst this; exact leMonoid_antisymm hyx hey
  refine ⟨S₁, S₂, hS1_ST, hS2_ST, hfg12, hmult12, fun hstr ↦ ?_⟩
  have h23_in : ![2, 3] ∈ S₁ ⊓ S₂ := by
    refine AddSubmonoid.mem_inf.mpr ⟨?_, ?_⟩ <;>
      [change ![2, 3] ∈ (S₁ : Set (Fin 2 → ℕ)); change ![2, 3] ∈ (S₂ : Set (Fin 2 → ℕ))]
    · rw [hS1_car]; refine ⟨(isRSymBool_eq_true_iff _).mp (by decide), fun h ↦ ?_⟩
      have := congrFun h 0; simp at this
    · rw [hS2_car]; refine ⟨(isRSymBool_eq_true_iff _).mp (by decide), fun h ↦ ?_⟩
      have := congrFun h 0; simp at this
  have h32_in : ![3, 2] ∈ S₁ ⊓ S₂ := by
    refine AddSubmonoid.mem_inf.mpr ⟨?_, ?_⟩ <;>
      [change ![3, 2] ∈ (S₁ : Set (Fin 2 → ℕ)); change ![3, 2] ∈ (S₂ : Set (Fin 2 → ℕ))]
    · rw [hS1_car]; refine ⟨(isRSymBool_eq_true_iff _).mp (by decide), fun h ↦ ?_⟩
      have := congrFun h 1; simp at this
    · rw [hS2_car]; refine ⟨(isRSymBool_eq_true_iff _).mp (by decide), fun h ↦ ?_⟩
      have := congrFun h 0; simp at this
  obtain ⟨e, he_m, hle⟩ := (isStrong_iff.mp hstr) ![2, 3] h23_in
    (fun h ↦ by have := congrFun h 0; simp at this)
    ![3, 2] h32_in (fun h ↦ by have := congrFun h 0; simp at this)
    (fun h ↦ by have := congrFun h 0; simp at this)
  rw [hmult12, mem_ESym_iff, List.mem_cons, List.mem_singleton] at he_m
  obtain ⟨r, hr12, hr_eq⟩ := leMonoid_iff.mp hle
  have hr0 := congrFun hr_eq 0; have hr1 := congrFun hr_eq 1
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hr0 hr1
  rcases he_m with he | he <;>
    (have ha0 := congrArg Prod.fst he; have ha1 := congrArg Prod.snd he)
  · have hr_val : r = ![3, 4] := by ext i; fin_cases i <;> simp <;> omega
    have hrS1 : r ∈ (S₁ : Set (Fin 2 → ℕ)) := (AddSubmonoid.mem_inf.mp hr12).1
    rw [hS1_car, hr_val] at hrS1; exact hrS1.2 rfl
  · have hr_val : r = ![4, 3] := by ext i; fin_cases i <;> simp <;> omega
    have hrS2 : r ∈ (S₂ : Set (Fin 2 → ℕ)) := (AddSubmonoid.mem_inf.mp hr12).2
    rw [hS2_car, hr_val] at hrS2; exact hrS2.2 rfl

end IntroductionClaims

/-! ### Erratum #1: Counterexample to the Converse of Lemma `\ref{lemaAperys}` -/

section Erratum1

private def aperyExGens : Set (Fin 1 → ℕ) := {![5], ![6], ![9]}

/-- Numerical affine semigroup `⟨5, 6, 9⟩ ≤ Fin 1 → ℕ` refuting the converse of Lemma
`\ref{lemaAperys}` (`Strong_arXiv.tex`, lines 143–156). -/
def aperyCounterSemigroup : AddSubmonoid (Fin 1 → ℕ) :=
  AddSubmonoid.closure aperyExGens

private lemma mem_aperyCounterSemigroup_iff (x : Fin 1 → ℕ) :
    x ∈ aperyCounterSemigroup ↔
      (x 0 ∈ [0, 5, 6, 9, 10, 11, 12] ∨ 14 ≤ x 0) := by
  have h1 : ∀ n : ℕ, (n ∈ [0, 5, 6, 9, 10, 11, 12] ∨ 14 ≤ n) ↔
      ∃ a b c : ℕ, n = 5 * a + 6 * b + 9 * c := by
    intro n; constructor
    · rintro (h | hn)
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, 0, 0, rfl⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨1, 0, 0, rfl⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, 1, 0, rfl⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, 0, 1, rfl⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨2, 0, 0, rfl⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨1, 1, 0, rfl⟩
        have hn12 : n = 12 := by simpa using h
        subst hn12; exact ⟨0, 2, 0, rfl⟩
      · have hmod : (n - 14) % 5 < 5 := Nat.mod_lt _ (by decide)
        have hq : (n - 14) = 5 * ((n - 14) / 5) + (n - 14) % 5 := (Nat.div_add_mod _ _).symm
        rcases (show (n - 14) % 5 = 0 ∨ (n - 14) % 5 = 1 ∨ (n - 14) % 5 = 2 ∨
            (n - 14) % 5 = 3 ∨ (n - 14) % 5 = 4 by omega) with h0 | h1 | h2 | h3 | h4
        · exact ⟨(n - 14) / 5 + 1, 0, 1, by omega⟩
        · exact ⟨(n - 14) / 5 + 0, 1, 1, by omega⟩
        · exact ⟨(n - 14) / 5 + 2, 1, 0, by omega⟩
        · exact ⟨(n - 14) / 5 + 1, 2, 0, by omega⟩
        · exact ⟨(n - 14) / 5 + 0, 3, 0, by omega⟩
    · rintro ⟨a, b, c, rfl⟩
      by_cases hb : 14 ≤ 5 * a + 6 * b + 9 * c
      · exact Or.inr hb
      · left
        have ha : a ≤ 2 := by omega
        have hb' : b ≤ 2 := by omega
        have hc : c ≤ 1 := by omega
        interval_cases a <;> interval_cases b <;> interval_cases c <;>
          first | exact (hb (by decide)).elim | decide
  have hx_vec : ∀ x : Fin 1 → ℕ, (x ∈ aperyCounterSemigroup ↔
      ∃ a b c : ℕ, x 0 = 5 * a + 6 * b + 9 * c) := by
    intro x; constructor
    · intro hx
      change x ∈ AddSubmonoid.closure aperyExGens at hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, rfl⟩
        · exact ⟨0, 1, 0, rfl⟩
        · exact ⟨0, 0, 1, rfl⟩
      | zero => exact ⟨0, 0, 0, rfl⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨a₁, b₁, c₁, ha₁⟩ := ha; obtain ⟨a₂, b₂, c₂, hb₂⟩ := hb
        exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by simp only [Pi.add_apply]; omega⟩
    · rintro ⟨a, b, c, hx0⟩
      have hvec : x = a • ![5] + b • ![6] + c • ![9] := by ext i; fin_cases i; simp [hx0]; omega
      rw [hvec]; change _ ∈ AddSubmonoid.closure aperyExGens
      refine (AddSubmonoid.closure aperyExGens).add_mem
        ((AddSubmonoid.closure aperyExGens).add_mem
          ((AddSubmonoid.closure aperyExGens).nsmul_mem
            (AddSubmonoid.subset_closure (Or.inl rfl)) a)
          ((AddSubmonoid.closure aperyExGens).nsmul_mem
            (AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))) b))
        ((AddSubmonoid.closure aperyExGens).nsmul_mem
          (AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))) c)
  exact (hx_vec x).trans (h1 (x 0)).symm

private lemma mem_intCone_apery_eq_univ (x : Fin 1 → ℕ) :
    x ∈ intCone (aperyCounterSemigroup : Set (Fin 1 → ℕ)) := by
  have h5 : ![5] ∈ (aperyCounterSemigroup : Set (Fin 1 → ℕ)) :=
    (mem_aperyCounterSemigroup_iff _).mpr (Or.inl (by decide))
  rw [mem_intCone_iff_exists_pos_nsmul]
  refine ⟨5, by decide, ?_⟩
  have hvec : 5 • x = x 0 • ![5] := by ext i; fin_cases i; simp; ring
  rw [hvec]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure h5) _

/-- Erratum #1 (`Strong_arXiv.tex`, lines 143–156, Lemma `\ref{lemaAperys}`): the converse
implication fails on `S = ⟨5, 6, 9⟩ ≤ Fin 1 → ℕ`: `S.FG`, `multSet S = {![5]}`,
`extraGensSet S = {![6], ![9]}`, and `apSet S (multSet S) = extraGensSet S ∪ {![12], ![18]} ∪ {0}`
with `{![12], ![18]} ⊆ (2 • ·) '' extraGensSet S`, yet `¬ IsStrong S`
(witnessed by `![6], ![12] ∈ S` since `![6] + ![12] - ![5] = ![13] ∉ S`, while
`![18] = ![6] + ![12] = 2 • ![9]` breaks unique expression in `Ap(S, E)`). -/
theorem erratum1_apery_converse_false :
    let S := aperyCounterSemigroup
    S.FG ∧ multSet S = {![5]} ∧ extraGensSet S = {![6], ![9]} ∧
      (∃ B : Set (Fin 1 → ℕ), B ⊆ (fun a ↦ 2 • a) '' extraGensSet S ∧
        apSet S (multSet S) = extraGensSet S ∪ B ∪ {0}) ∧
      ¬ IsStrong S := by
  intro S
  have hfg : S.FG := by
    let L : Finset (Fin 1 → ℕ) := {![5], ![6], ![9]}
    refine AddSubmonoid.isAddFG_iff.mpr ⟨L, ?_⟩
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]; rfl
  have h5_mem : ![5] ∈ S := (mem_aperyCounterSemigroup_iff _).mpr (Or.inl (by decide))
  have h6_mem : ![6] ∈ S := (mem_aperyCounterSemigroup_iff _).mpr (Or.inl (by decide))
  have h9_mem : ![9] ∈ S := (mem_aperyCounterSemigroup_iff _).mpr (Or.inl (by decide))
  have h12_mem : ![12] ∈ S := (mem_aperyCounterSemigroup_iff _).mpr (Or.inl (by decide))
  have h18_mem : ![18] ∈ S := (mem_aperyCounterSemigroup_iff _).mpr (Or.inr (by decide))
  have hge5 : ∀ y ∈ S, y ≠ 0 → 5 ≤ y 0 := by
    intro y hyS hy0
    rw [mem_aperyCounterSemigroup_iff] at hyS
    rcases hyS with h | h
    · have hynz : y 0 ≠ 0 := fun h0 ↦ hy0 (by ext i; fin_cases i; exact h0)
      rcases List.mem_cons.mp h with h0 | h
      · exact (hynz h0).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h <;> omega
    · omega
  have hmult : multSet S = {![5]} := by
    ext x; rw [mem_multSet_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hxS, hx0, hmin⟩
      have hx5 := hge5 x hxS hx0
      have hle : leMonoid (intCone (S : Set (Fin 1 → ℕ))) ![5] x := leMonoid_iff.mpr
        ⟨![x 0 - 5], mem_intCone_apery_eq_univ _, by ext i; fin_cases i; simp; omega⟩
      exact (hmin ![5] h5_mem (fun h ↦ by have := congrFun h 0; simp at this) hle).symm
    · rintro rfl
      refine ⟨h5_mem, fun h ↦ by have := congrFun h 0; simp at this, fun y hyS hy0 hy5 ↦ ?_⟩
      obtain ⟨c, _, hcy⟩ := leMonoid_iff.mp hy5
      have hc0 := congrFun hcy 0; simp at hc0
      have hy5_le := hge5 y hyS hy0
      ext i; fin_cases i; simp; omega
  have hap : apSet S {![5]} = {![0], ![6], ![9], ![12], ![18]} := by
    ext x
    rw [mem_apSet_iff]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨hxS, hnot⟩
      have hx_le : x 0 ≤ 18 := by
        by_contra h19
        have hrem : ![x 0 - 5] ∈ S :=
          (mem_aperyCounterSemigroup_iff _).mpr (Or.inr (by simp; omega))
        exact hnot (leMonoid_iff.mpr ⟨![x 0 - 5], hrem, by ext i; fin_cases i; simp; omega⟩)
      have hx_mem : x 0 ∈ [0, 5, 6, 9, 10, 11, 12] ∨ 14 ≤ x 0 :=
        (mem_aperyCounterSemigroup_iff x).mp hxS
      have hnot5 : x 0 < 5 ∨ (x 0 - 5 ∉ [0, 5, 6, 9, 10, 11, 12] ∧ x 0 - 5 < 14) := by
        by_cases h5x : 5 ≤ x 0
        · right
          have h5n : ![x 0 - 5] ∉ S := fun hs ↦
            hnot (leMonoid_iff.mpr ⟨![x 0 - 5], hs, by ext i; fin_cases i; simp; omega⟩)
          have hmt := mt (mem_aperyCounterSemigroup_iff ![x 0 - 5]).mpr h5n
          simp only [Matrix.cons_val_zero, not_or, not_le] at hmt
          exact hmt
        · exact Or.inl (by omega)
      have hchk : ∀ n ≤ 18, (n ∈ [0, 5, 6, 9, 10, 11, 12] ∨ 14 ≤ n) →
          (n < 5 ∨ (n - 5 ∉ [0, 5, 6, 9, 10, 11, 12] ∧ n - 5 < 14)) →
          n ∈ [0, 6, 9, 12, 18] := by
        intro n hn hm h5; interval_cases n <;> simp at hm h5 <;> decide
      have hvals := hchk (x 0) hx_le hx_mem hnot5
      rcases List.mem_cons.mp hvals with h | h
      · left; ext i; fin_cases i; exact h
      rcases List.mem_cons.mp h with h | h
      · right; left; ext i; fin_cases i; exact h
      rcases List.mem_cons.mp h with h | h
      · right; right; left; ext i; fin_cases i; exact h
      rcases List.mem_cons.mp h with h | h
      · right; right; right; left; ext i; fin_cases i; exact h
      · right; right; right; right; have : x 0 = 18 := by simpa using h
        ext i; fin_cases i; exact this
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨(show (![0] : Fin 1 → ℕ) = 0 by ext i; simp) ▸ S.zero_mem, fun h ↦ by
          obtain ⟨c, _, hc⟩ := leMonoid_iff.mp h; have := congrFun hc 0; simp at this⟩
      · refine ⟨h6_mem, fun h ↦ ?_⟩
        obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp h
        have h0 : c 0 = 1 := by have := congrFun hc 0; simp at this; omega
        have hc_mem := (mem_aperyCounterSemigroup_iff c).mp hcS
        rw [h0] at hc_mem; simp at hc_mem
      · refine ⟨h9_mem, fun h ↦ ?_⟩
        obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp h
        have h0 : c 0 = 4 := by have := congrFun hc 0; simp at this; omega
        have hc_mem := (mem_aperyCounterSemigroup_iff c).mp hcS
        rw [h0] at hc_mem; simp at hc_mem
      · refine ⟨h12_mem, fun h ↦ ?_⟩
        obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp h
        have h0 : c 0 = 7 := by have := congrFun hc 0; simp at this; omega
        have hc_mem := (mem_aperyCounterSemigroup_iff c).mp hcS
        rw [h0] at hc_mem; simp at hc_mem
      · refine ⟨h18_mem, fun h ↦ ?_⟩
        obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp h
        have h0 : c 0 = 13 := by have := congrFun hc 0; simp at this; omega
        have hc_mem := (mem_aperyCounterSemigroup_iff c).mp hcS
        rw [h0] at hc_mem; simp at hc_mem
  have hextra : extraGensSet S = {![6], ![9]} := by
    have h6_msg : ![6] ∈ msgSet S := mem_msgSet_iff.mpr
      ⟨h6_mem, fun h ↦ by have := congrFun h 0; simp at this, fun y hyS hy0 hle ↦ by
        obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp hle
        have hc0 := congrFun hc 0; simp at hc0
        have hy5 := hge5 y hyS hy0
        by_cases hc0z : c 0 = 0
        · ext i; fin_cases i; simp; omega
        · have hc5 := hge5 c hcS (fun h ↦ hc0z (by simp [h]))
          exfalso; omega⟩
    have h9_msg : ![9] ∈ msgSet S := mem_msgSet_iff.mpr
      ⟨h9_mem, fun h ↦ by have := congrFun h 0; simp at this, fun y hyS hy0 hle ↦ by
        obtain ⟨c, hcS, hc⟩ := leMonoid_iff.mp hle
        have hc0 := congrFun hc 0; simp at hc0
        have hy5 := hge5 y hyS hy0
        by_cases hc0z : c 0 = 0
        · ext i; fin_cases i; simp; omega
        · have hc5 := hge5 c hcS (fun h ↦ hc0z (by simp [h]))
          exfalso; omega⟩
    have hsub : msgSet S ⊆ {![5], ![6], ![9]} := by
      have hcl : AddSubmonoid.closure ({![5], ![6], ![9]} : Set (Fin 1 → ℕ)) = S := rfl
      exact msgSet_subset_of_closure_eq hcl
    ext x; rw [mem_extraGensSet_iff, hmult, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx_msg, hx5⟩
      have hx_in := hsub hx_msg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_in
      rcases hx_in with rfl | rfl | rfl
      · exact (hx5 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h6_msg, fun h ↦ by have := congrFun h 0; simp at this⟩
      · exact ⟨h9_msg, fun h ↦ by have := congrFun h 0; simp at this⟩
  refine ⟨hfg, hmult, hextra, ⟨{![12], ![18]}, fun b hb ↦ ?_, ?_⟩, fun hstr ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rw [hextra]
    rcases hb with rfl | rfl
    · exact ⟨![6], Or.inl rfl, by ext i; fin_cases i; decide⟩
    · exact ⟨![9], Or.inr rfl, by ext i; fin_cases i; decide⟩
  · rw [hmult, hap, hextra]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show (![0] : Fin 1 → ℕ) = 0 by ext i; simp]
    tauto
  · have h6_ne0 : (![6] : Fin 1 → ℕ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
    have h12_ne0 : (![12] : Fin 1 → ℕ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
    have h6_ne_12 : (![6] : Fin 1 → ℕ) ≠ ![12] := fun h ↦ by have := congrFun h 0; simp at this
    obtain ⟨e, he_mult, hle⟩ := (isStrong_iff.mp hstr) ![6] h6_mem h6_ne0 ![12] h12_mem h12_ne0
      h6_ne_12
    rw [hmult, Set.mem_singleton_iff] at he_mult; subst he_mult
    obtain ⟨c, hcS, hsum⟩ := leMonoid_iff.mp hle
    have hc0 : c 0 = 13 := by have := congrFun hsum 0; simp at this; omega
    have hc_mem := (mem_aperyCounterSemigroup_iff c).mp hcS
    rw [hc0] at hc_mem; simp at hc_mem

end Erratum1

end Papers.arxiv_2606_28420
