module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea C. Burgess, David A. Pike, Shahriyar
   Pourakbar-Saffar, "Uniquely 2-colourable 4-cycle decompositions", arXiv:2605.14804,
   https://arxiv.org/abs/2605.14804. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14804.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Alternating Colourings and Bipartite Decompositions of `BG`

This module formalizes the foundational properties of alternating colourings on `LPoint l`, the
three canonical `4`-cycle decompositions `alphaDecomp`, `betaDecomp`, and `gammaDecomp` of
`BG l₁ l₂`, their specializations to `MG ![l₁, l₂]`, and the illustrative small examples from
Figures 1 and 2 of the paper.

## Main declarations

* `alphaTwinCount_add_betaTwinCount`: double-counting relation
  `a₀ + b₁ = a₁ + b₀` between `α`- and `β`-twin-pairs of `LPoint l`.
* `lpoint_alt_tfae` and pairwise iff lemmas: equivalence of consecutive alternation, cyclic
  successor alternation, `(IsAlphaFree ∧ IsBetaFree)`, and third-coordinate parity colour classes,
  together with `γ`-pair monochromaticity (`lpoint_gamma_monochromatic_of_alt`).
* `isHDecomposition_alphaDecomp`, `isHDecomposition_betaDecomp`, `isHDecomposition_gammaDecomp`:
  `4`-cycle decomposition proofs for `BG l₁ l₂`.
* `isWeakDecompColoring_bipartiteDecomps_of_alt` (and part-wise `_of_inl`/`_of_inr` lemmas),
  together with `bgIsoMg` specializations to `MG ![l₁, l₂]`.
* `gammaDecomp_alt_inr_of_inl`, `gammaDecomp_mg_isAltColoring_of_zero_alt`: `γ`-decomposition
  exclusivizing lemmas (`1 < l₁`).
* Symmetric `α`/`β`-freeness and twin-pair propagation lemmas for `alphaDecomp` and `betaDecomp`.
* `fig1Decomp`, `fig1AltColoring`, `fig1SuperAltColoring` on `K_{4,4,4,4}`
  (`MG (fun _ : Fin 4 ↦ 1)`), and `fig2Decomp`, `fig2Coloring` on `K_{2,2,2}`
  (`completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 2)`).

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 1 (lines 186–301, Figure 1 `fig:Alt-colouring`): `fig1Decomp`, `fig1AltColoring`,
  `fig1SuperAltColoring`, `exists_fig1_alt_and_superAlt`.
* Section 1 (lines 187, 303–346, Figure 2 `fig:E-Alt-colouring`): `fig2Decomp`,
  `isHDecomposition_fig2Decomp`, `isExclusivelyPartiallyAltColorable_fig2Decomp`,
  `fig2Coloring`, `isPartiallyAlt_and_not_alt_fig2Coloring`.
* Section 2 (lines 395–405, `lem: a b TPT`): `alphaTwinCount_add_betaTwinCount`.
* Section 2 (lines 409–429, `lem: a b g alt`): `lpoint_alt_tfae`, pairwise iff lemmas,
  `lpoint_gamma_monochromatic_of_alt`.
* Section 2 (lines 433–441, `rem: a b g alt`): `isHDecomposition_alphaDecomp`,
  `isHDecomposition_betaDecomp`, `isHDecomposition_gammaDecomp`,
  `isWeakDecompColoring_bipartiteDecomps_of_alt`, `bgIsoMg`, and `MG ![l₁, l₂]` alt/super-alt
  specializations.
* Section 2 (lines 443–450, `lem: g dec`): `gammaDecomp_alt_inr_of_inl`,
  `gammaDecomp_mg_isAltColoring_of_zero_alt`.
* Section 2 (lines 476–484, Consequences (I)–(III)):
  `alphaDecomp_isAlphaFree_inr_of_isBetaFree_inl` (and symmetric),
  `alphaDecomp_not_isBetaFree_of_not_isAlphaFree`,
  `alphaDecomp_betaTwinCount_pos_inl` (and symmetric), plus `betaDecomp` counterparts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section TwinCountAndAlt

private def flip2 (c : Fin 2) : Fin 2 := if c = 0 then 1 else 0

private lemma flip2_zero : flip2 0 = 1 := rfl
private lemma flip2_one : flip2 1 = 0 := rfl

private lemma flip2_ne (c : Fin 2) : flip2 c ≠ c := by fin_cases c <;> decide

private lemma flip2_inj : Function.Injective flip2 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [flip2]

private lemma fin2_eq_or_eq (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp

private lemma fin2_ne_iff_eq_flip2 (a b : Fin 2) : a ≠ b ↔ a = flip2 b := by
  fin_cases a <;> fin_cases b <;> decide

private def pairTwinCount {l : ℕ} (e : (Fin l × Fin 2) × Fin 2 ≃ LPoint l)
    (φ : LPoint l → Fin 2) (c : Fin 2) : ℕ :=
  (Finset.univ.filter fun p : Fin l × Fin 2 ↦
    φ (e (p, 0)) = c ∧ φ (e (p, 1)) = c).card

private def IsPairFree {l : ℕ} (e : (Fin l × Fin 2) × Fin 2 ≃ LPoint l)
    (φ : LPoint l → Fin 2) : Prop :=
  ∀ p : Fin l × Fin 2, φ (e (p, 0)) ≠ φ (e (p, 1))

private lemma isPairFree_iff_pairTwinCount_eq_zero {l : ℕ}
    (e : (Fin l × Fin 2) × Fin 2 ≃ LPoint l) (φ : LPoint l → Fin 2) :
    IsPairFree e φ ↔ pairTwinCount e φ 0 = 0 ∧ pairTwinCount e φ 1 = 0 := by
  simp only [IsPairFree, pairTwinCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_and]
  refine ⟨fun h ↦ ⟨fun p h0 h1 ↦ h p (h0.trans h1.symm), fun p h0 h1 ↦ h p (h0.trans h1.symm)⟩,
    fun ⟨h0, h1⟩ p heq ↦ ?_⟩
  rcases fin2_eq_or_eq (φ (e (p, 0))) with hc | hc
  · exact h0 (x := p) hc (heq.symm.trans hc)
  · exact h1 (x := p) hc (heq.symm.trans hc)

private lemma not_isPairFree_iff_exists_pos {l : ℕ}
    (e : (Fin l × Fin 2) × Fin 2 ≃ LPoint l) (φ : LPoint l → Fin 2) :
    ¬ IsPairFree e φ ↔ ∃ c : Fin 2, 0 < pairTwinCount e φ c := by
  rw [isPairFree_iff_pairTwinCount_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ⟨h0, h1⟩ ↦ by fin_cases c <;> simp_all⟩
  by_cases h0 : pairTwinCount e φ 0 = 0
  · exact ⟨1, Nat.pos_of_ne_zero fun h1 ↦ h ⟨h0, h1⟩⟩
  · exact ⟨0, Nat.pos_of_ne_zero h0⟩

private lemma pairTwinCount_pos_iff {l : ℕ} (e : (Fin l × Fin 2) × Fin 2 ≃ LPoint l)
    (φ : LPoint l → Fin 2) (c : Fin 2) :
    0 < pairTwinCount e φ c ↔
      ∃ p : Fin l × Fin 2, φ (e (p, 0)) = c ∧ φ (e (p, 1)) = c := by
  simp [pairTwinCount, Finset.card_pos, Finset.Nonempty]

private lemma sum_pairTwinCount_eq {l : ℕ} (e : (Fin l × Fin 2) × Fin 2 ≃ LPoint l)
    (φ : LPoint l → Fin 2) :
    (Finset.univ.filter fun x : LPoint l ↦ φ x = 0).card + pairTwinCount e φ 1 =
      2 * l + pairTwinCount e φ 0 := by
  have hcard : (Finset.univ.filter fun x : LPoint l ↦ φ x = 0).card =
      ∑ p : Fin l × Fin 2,
        ((if φ (e (p, 0)) = 0 then 1 else 0) + (if φ (e (p, 1)) = 0 then 1 else 0)) := by
    rw [Finset.card_filter, ← Fintype.sum_equiv e (fun q ↦ if φ (e q) = 0 then 1 else 0)
      (fun x ↦ if φ x = 0 then 1 else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Fin.sum_univ_two]
  have ht1 : pairTwinCount e φ 1 =
      ∑ p : Fin l × Fin 2, if φ (e (p, 0)) = 1 ∧ φ (e (p, 1)) = 1 then 1 else 0 := by
    rw [pairTwinCount, Finset.card_filter]
  have ht0 : pairTwinCount e φ 0 =
      ∑ p : Fin l × Fin 2, if φ (e (p, 0)) = 0 ∧ φ (e (p, 1)) = 0 then 1 else 0 := by
    rw [pairTwinCount, Finset.card_filter]
  have h2l : (2 * l : ℕ) = ∑ _p : Fin l × Fin 2, 1 := by
    simp [Finset.sum_const, Fintype.card_prod, Nat.mul_comm]
  rw [hcard, ht1, ht0, h2l, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases fin2_eq_or_eq (φ (e (p, 0))) with ha | ha <;>
    rcases fin2_eq_or_eq (φ (e (p, 1))) with hb | hb <;> simp [ha, hb]

private lemma pairTwinCount_add_eq {l : ℕ} (e₁ e₂ : (Fin l × Fin 2) × Fin 2 ≃ LPoint l)
    (φ : LPoint l → Fin 2) :
    pairTwinCount e₁ φ 0 + pairTwinCount e₂ φ 1 =
      pairTwinCount e₁ φ 1 + pairTwinCount e₂ φ 0 := by
  have h₁ := sum_pairTwinCount_eq e₁ φ; have h₂ := sum_pairTwinCount_eq e₂ φ; omega

private lemma alphaTwinCount_eq_pairTwinCount {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) :
    alphaTwinCount φ c = pairTwinCount (LPoint.alphaEquiv l) φ c := by
  rw [alphaTwinCount_def, pairTwinCount]

private lemma betaTwinCount_eq_pairTwinCount {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) :
    betaTwinCount φ c = pairTwinCount (LPoint.betaEquiv l) φ c := by
  rw [betaTwinCount_def, pairTwinCount]

/-- Double-counting equality relating `α`- and `β`-twin-pairs of `LPoint l`. -/
theorem alphaTwinCount_add_betaTwinCount {l : ℕ} (φ : LPoint l → Fin 2) :
    alphaTwinCount φ 0 + betaTwinCount φ 1 = alphaTwinCount φ 1 + betaTwinCount φ 0 := by
  rw [alphaTwinCount_eq_pairTwinCount, alphaTwinCount_eq_pairTwinCount,
    betaTwinCount_eq_pairTwinCount, betaTwinCount_eq_pairTwinCount]
  exact pairTwinCount_add_eq (LPoint.alphaEquiv l) (LPoint.betaEquiv l) φ

private lemma isAlphaFree_iff_isPairFree {l : ℕ} (φ : LPoint l → Fin 2) :
    IsAlphaFree φ ↔ IsPairFree (LPoint.alphaEquiv l) φ := by
  simp only [isAlphaFree_iff, IsPairFree, LPoint.alphaEquiv_apply, Prod.forall]

private lemma isBetaFree_iff_isPairFree {l : ℕ} (φ : LPoint l → Fin 2) :
    IsBetaFree φ ↔ IsPairFree (LPoint.betaEquiv l) φ := by
  simp only [isBetaFree_iff, IsPairFree, LPoint.betaEquiv_zero, LPoint.betaEquiv_one, Prod.forall]

/-- A `2`-colouring of `LPoint l` is `α`-free iff it has zero `α`-twin-pairs of each colour. -/
theorem isAlphaFree_iff_alphaTwinCount_eq_zero {l : ℕ} (φ : LPoint l → Fin 2) :
    IsAlphaFree φ ↔ alphaTwinCount φ 0 = 0 ∧ alphaTwinCount φ 1 = 0 := by
  rw [isAlphaFree_iff_isPairFree, isPairFree_iff_pairTwinCount_eq_zero,
    alphaTwinCount_eq_pairTwinCount, alphaTwinCount_eq_pairTwinCount]

/-- A `2`-colouring of `LPoint l` is `β`-free iff it has zero `β`-twin-pairs of each colour. -/
theorem isBetaFree_iff_betaTwinCount_eq_zero {l : ℕ} (φ : LPoint l → Fin 2) :
    IsBetaFree φ ↔ betaTwinCount φ 0 = 0 ∧ betaTwinCount φ 1 = 0 := by
  rw [isBetaFree_iff_isPairFree, isPairFree_iff_pairTwinCount_eq_zero,
    betaTwinCount_eq_pairTwinCount, betaTwinCount_eq_pairTwinCount]

/-- Positive `α`-twin-pair count characterizes existence of an `α`-twin-pair of colour `c`. -/
theorem alphaTwinCount_pos_iff {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) :
    0 < alphaTwinCount φ c ↔
      ∃ i : Fin l, ∃ j : Fin 2, φ ⟨i, j, 0⟩ = c ∧ φ ⟨i, j, 1⟩ = c := by
  simp only [alphaTwinCount_def, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists, LPoint.alphaEquiv_apply]

/-- Positive `β`-twin-pair count characterizes existence of a `β`-twin-pair of colour `c`. -/
theorem betaTwinCount_pos_iff {l : ℕ} (φ : LPoint l → Fin 2) (c : Fin 2) :
    0 < betaTwinCount φ c ↔
      ∃ i : Fin l, ∃ j : Fin 2, φ ⟨i, j, 1⟩ = c ∧ φ (LPoint.succ ⟨i, j, 1⟩) = c := by
  simp only [betaTwinCount_def, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists, LPoint.betaEquiv_zero, LPoint.betaEquiv_one]

private lemma lpoint_trd_val {l : ℕ} (x : LPoint l) :
    x.trd.val = (LPoint.equivFin l x).val % 2 := by
  rw [LPoint.equivFin_apply]; omega

private lemma lpoint_succ_of_trd_zero {l : ℕ} {x : LPoint l} (hx : x.trd = 0) :
    x.succ = ⟨x.fst, x.snd, 1⟩ := by
  apply (LPoint.equivFin l).injective; ext
  rw [LPoint.equivFin_succ, LPoint.equivFin_apply, LPoint.equivFin_apply]
  have h1 := x.fst.isLt; have h2 := x.snd.isLt
  have h3 : x.trd.val = 0 := congrArg Fin.val hx
  have h4 : (1 : Fin 2).val = 1 := rfl
  dsimp only; rw [h3, h4, Nat.mod_eq_of_lt (by omega)]

private lemma lpoint_covBy_alpha {l : ℕ} (i : Fin l) (j : Fin 2) :
    (⟨i, j, 0⟩ : LPoint l) ⋖ ⟨i, j, 1⟩ := by
  rw [LPoint.covBy_iff, LPoint.equivFin_apply, LPoint.equivFin_apply]
  dsimp only; have h0 : (0 : Fin 2).val = 0 := rfl; have h1 : (1 : Fin 2).val = 1 := rfl
  rw [h0, h1]

private lemma lpoint_covBy_beta_of_ne {l : ℕ} (i : Fin l) (j : Fin 2)
    (h : ¬ (i.val + 1 = l ∧ j = 1)) :
    (⟨i, j, 1⟩ : LPoint l) ⋖ LPoint.succ ⟨i, j, 1⟩ := by
  apply LPoint.covBy_succ_of_lt
  rw [LPoint.equivFin_apply]; dsimp only
  have hi := i.isLt; have h1 : (1 : Fin 2).val = 1 := rfl; rw [h1]
  rcases fin2_eq_or_eq j with rfl | rfl
  · have h0 : (0 : Fin 2).val = 0 := rfl; rw [h0]; omega
  · have hne : i.val + 1 ≠ l := fun hil ↦ h ⟨hil, rfl⟩; rw [h1]; omega

private lemma lpoint_alt_step12 {l : ℕ} {φ : LPoint l → Fin 2}
    (h1 : ∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y) :
    IsAlphaFree φ ∧ IsBetaFree φ := by
  have halpha : IsAlphaFree φ := isAlphaFree_iff.mpr fun i j ↦ h1 _ _ (lpoint_covBy_alpha i j)
  refine ⟨halpha, isBetaFree_iff.mpr fun i j ↦ ?_⟩
  by_cases hwrap : i.val + 1 = l ∧ j = 1
  · rcases hwrap with ⟨hil, rfl⟩
    have htpt := alphaTwinCount_add_betaTwinCount φ
    have ha := (isAlphaFree_iff_alphaTwinCount_eq_zero φ).mp halpha
    rw [ha.1, ha.2, zero_add, zero_add] at htpt
    have hnot : ∀ (p : Fin l × Fin 2), p ≠ (i, 1) →
        φ (LPoint.betaEquiv l (p, 0)) ≠ φ (LPoint.betaEquiv l (p, 1)) := by
      rintro ⟨i', j'⟩ hp
      simp only [LPoint.betaEquiv_zero, LPoint.betaEquiv_one]
      refine h1 _ _ (lpoint_covBy_beta_of_ne i' j' ?_)
      rintro ⟨hi', rfl⟩
      have heq : i' = i := Fin.ext (by omega)
      exact hp (by rw [heq])
    intro heq
    have hpos : 0 < betaTwinCount φ (φ ⟨i, 1, 1⟩) :=
      (betaTwinCount_pos_iff φ _).mpr ⟨i, 1, rfl, heq.symm⟩
    have hzero : betaTwinCount φ (flip2 (φ ⟨i, 1, 1⟩)) = 0 := by
      rw [betaTwinCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨hp0, hp1⟩
      by_cases hp : p = (i, 1)
      · subst hp; simp only [LPoint.betaEquiv_zero] at hp0; exact flip2_ne _ hp0.symm
      · exact hnot p hp (hp0.trans hp1.symm)
    rcases fin2_eq_or_eq (φ ⟨i, 1, 1⟩) with hc | hc
    · rw [hc] at hpos; rw [hc, flip2_zero] at hzero; omega
    · rw [hc] at hpos; rw [hc, flip2_one] at hzero; omega
  · exact h1 _ _ (lpoint_covBy_beta_of_ne i j hwrap)

private lemma lpoint_alt_step32 {l : ℕ} {φ : LPoint l → Fin 2}
    (h3 : IsAlphaFree φ ∧ IsBetaFree φ) : ∀ x : LPoint l, φ x ≠ φ x.succ := by
  intro x
  rcases fin2_eq_or_eq x.trd with hx | hx
  · rw [lpoint_succ_of_trd_zero hx]
    have hx' : (⟨x.fst, x.snd, 0⟩ : LPoint l) = x := by ext <;> simp [hx]
    simpa [hx'] using (isAlphaFree_iff.mp h3.1) x.fst x.snd
  · have hx' : (⟨x.fst, x.snd, 1⟩ : LPoint l) = x := by ext <;> simp [hx]
    simpa [hx'] using (isBetaFree_iff.mp h3.2) x.fst x.snd

private lemma lpoint_alt_step2_to_trd {l : ℕ} {φ : LPoint l → Fin 2}
    (h2 : ∀ x : LPoint l, φ x ≠ φ x.succ) :
    ∃ c₀ : Fin 2, ∀ x : LPoint l, φ x = c₀ ↔ x.trd = 0 := by
  by_cases hl : l = 0
  · subst hl; exact ⟨0, fun x ↦ Fin.elim0 x.fst⟩
  · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
    let x₀ : LPoint l := ⟨⟨0, hlpos⟩, 0, 0⟩
    let c₀ : Fin 2 := φ x₀
    let c₁ : Fin 2 := flip2 c₀
    have hc_ne : c₁ ≠ c₀ := flip2_ne c₀
    have hstep : ∀ (k : ℕ) (hk : k < 4 * l),
        φ ((LPoint.equivFin l).symm ⟨k, hk⟩) = if k % 2 = 0 then c₀ else c₁ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (LPoint.equivFin l).symm ⟨0, hk⟩ = x₀ := by
          apply (LPoint.equivFin l).injective; ext
          rw [Equiv.apply_symm_apply, LPoint.equivFin_apply]; simp [x₀]
        simp [h0, c₀]
      | succ k ih =>
        intro hk
        have hk' : k < 4 * l := by omega
        let x := (LPoint.equivFin l).symm ⟨k, hk'⟩
        have hsucc : x.succ = (LPoint.equivFin l).symm ⟨k + 1, hk⟩ := by
          apply (LPoint.equivFin l).injective; ext
          rw [LPoint.equivFin_succ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact Nat.mod_eq_of_lt hk
        have hne := h2 x; rw [hsucc, ih hk'] at hne
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have hk2 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk0, ↓reduceIte, hk2] at hne ⊢
          exact (fin2_ne_iff_eq_flip2 _ _).mp hne.symm
        · have hk2 : (k + 1) % 2 = 0 := by omega
          simp only [hk1, one_ne_zero, ↓reduceIte, hk2] at hne ⊢
          rcases fin2_eq_or_eq (φ ((LPoint.equivFin l).symm ⟨k + 1, hk⟩)) with h0 | h1 <;>
            rcases fin2_eq_or_eq c₀ with hc0 | hc0 <;> simp_all [c₁, flip2]
    refine ⟨c₀, fun x ↦ ?_⟩
    have hx := hstep (LPoint.equivFin l x).val (LPoint.equivFin l x).isLt
    have hsymm :
        (LPoint.equivFin l).symm ⟨(LPoint.equivFin l x).val, (LPoint.equivFin l x).isLt⟩ =
          x := by apply (LPoint.equivFin l).injective; ext; simp
    rw [hsymm] at hx
    have htrd : x.trd = 0 ↔ (LPoint.equivFin l x).val % 2 = 0 := by
      rw [Fin.ext_iff, lpoint_trd_val]; rfl
    rw [hx, htrd]
    split_ifs with hmod <;> simp [hmod, hc_ne]

private lemma lpoint_trd_iff_preimage {l : ℕ} (φ : LPoint l → Fin 2) :
    (∃ c₀ : Fin 2, ∀ x : LPoint l, φ x = c₀ ↔ x.trd = 0) ↔
      (φ ⁻¹' {0} = {x : LPoint l | x.trd = 0} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 1}) ∨
      (φ ⁻¹' {0} = {x : LPoint l | x.trd = 1} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 0}) := by
  constructor
  · rintro ⟨c₀, hc⟩
    have h1 : ∀ x : LPoint l, φ x ≠ c₀ ↔ x.trd = 1 := fun x ↦ by
      rw [ne_eq, hc x]; rcases fin2_eq_or_eq x.trd with ht | ht <;> simp [ht]
    rcases fin2_eq_or_eq c₀ with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩ <;> ext x
      · simpa using hc x
      · have hne : φ x = 1 ↔ φ x ≠ 0 := by rcases fin2_eq_or_eq (φ x) with h | h <;> simp [h]
        simpa [hne] using h1 x
    · refine Or.inr ⟨?_, ?_⟩ <;> ext x
      · have hne : φ x = 0 ↔ φ x ≠ 1 := by rcases fin2_eq_or_eq (φ x) with h | h <;> simp [h]
        simpa [hne] using h1 x
      · simpa using hc x
  · rintro (⟨h0, _⟩ | ⟨_, h1⟩)
    · exact ⟨0, fun x ↦ by simpa using Set.ext_iff.mp h0 x⟩
    · exact ⟨1, fun x ↦ by simpa using Set.ext_iff.mp h1 x⟩

private lemma lpoint_preimage_to_covBy {l : ℕ} {φ : LPoint l → Fin 2}
    (h4 : (φ ⁻¹' {0} = {x : LPoint l | x.trd = 0} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 1}) ∨
      (φ ⁻¹' {0} = {x : LPoint l | x.trd = 1} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 0})) :
    ∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y := by
  obtain ⟨c₀, hc⟩ := (lpoint_trd_iff_preimage φ).mpr h4
  intro x y hxy heq
  rw [LPoint.covBy_iff] at hxy
  have htrd : x.trd.val ≠ y.trd.val := by rw [lpoint_trd_val, lpoint_trd_val]; omega
  by_cases hx : x.trd = 0
  · exact (fun h ↦ htrd (by simp [hx, h])) ((hc y).mp (heq.symm.trans ((hc x).mpr hx)))
  · have hy : y.trd = 0 := Fin.ext (by have := x.trd.isLt; have := y.trd.isLt; omega)
    exact hx ((hc x).mp (heq.trans ((hc y).mpr hy)))

/-- Four-way equivalence characterizing alternating `2`-colourings of `LPoint l`. -/
theorem lpoint_alt_tfae {l : ℕ} (φ : LPoint l → Fin 2) :
    List.TFAE [
      ∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y,
      ∀ x : LPoint l, φ x ≠ φ x.succ,
      IsAlphaFree φ ∧ IsBetaFree φ,
      (φ ⁻¹' {0} = {x : LPoint l | x.trd = 0} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 1}) ∨
        (φ ⁻¹' {0} = {x : LPoint l | x.trd = 1} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 0})
    ] := by
  tfae_have 1 → 3 := lpoint_alt_step12
  tfae_have 3 → 2 := lpoint_alt_step32
  tfae_have 2 → 4 := fun h ↦ (lpoint_trd_iff_preimage φ).mp (lpoint_alt_step2_to_trd h)
  tfae_have 4 → 1 := lpoint_preimage_to_covBy
  tfae_finish

/-- Consecutive alternation on `LPoint l` iff cyclic successor alternation. -/
theorem lpoint_covBy_ne_iff_succ_ne {l : ℕ} (φ : LPoint l → Fin 2) :
    (∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y) ↔ ∀ x : LPoint l, φ x ≠ φ x.succ :=
  (lpoint_alt_tfae φ).out 1 2

/-- Consecutive alternation on `LPoint l` iff `IsAlphaFree φ ∧ IsBetaFree φ`. -/
theorem lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree {l : ℕ} (φ : LPoint l → Fin 2) :
    (∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y) ↔ IsAlphaFree φ ∧ IsBetaFree φ :=
  (lpoint_alt_tfae φ).out 1 3

/-- Consecutive alternation on `LPoint l` iff colour classes equal third-coordinate fibres. -/
theorem lpoint_covBy_ne_iff_preimage_trd {l : ℕ} (φ : LPoint l → Fin 2) :
    (∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y) ↔
      (φ ⁻¹' {0} = {x : LPoint l | x.trd = 0} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 1}) ∨
        (φ ⁻¹' {0} = {x : LPoint l | x.trd = 1} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 0}) :=
  (lpoint_alt_tfae φ).out 1 4

/-- Cyclic successor alternation on `LPoint l` iff `IsAlphaFree φ ∧ IsBetaFree φ`. -/
theorem lpoint_succ_ne_iff_isAlphaFree_and_isBetaFree {l : ℕ} (φ : LPoint l → Fin 2) :
    (∀ x : LPoint l, φ x ≠ φ x.succ) ↔ IsAlphaFree φ ∧ IsBetaFree φ :=
  (lpoint_alt_tfae φ).out 2 3

/-- Cyclic successor alternation on `LPoint l` iff colour classes equal third-coordinate
fibres. -/
theorem lpoint_succ_ne_iff_preimage_trd {l : ℕ} (φ : LPoint l → Fin 2) :
    (∀ x : LPoint l, φ x ≠ φ x.succ) ↔
      (φ ⁻¹' {0} = {x : LPoint l | x.trd = 0} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 1}) ∨
        (φ ⁻¹' {0} = {x : LPoint l | x.trd = 1} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 0}) :=
  (lpoint_alt_tfae φ).out 2 4

/-- `IsAlphaFree φ ∧ IsBetaFree φ` iff colour classes equal third-coordinate fibres. -/
theorem isAlphaFree_and_isBetaFree_iff_preimage_trd {l : ℕ} (φ : LPoint l → Fin 2) :
    (IsAlphaFree φ ∧ IsBetaFree φ) ↔
      (φ ⁻¹' {0} = {x : LPoint l | x.trd = 0} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 1}) ∨
        (φ ⁻¹' {0} = {x : LPoint l | x.trd = 1} ∧ φ ⁻¹' {1} = {x : LPoint l | x.trd = 0}) :=
  (lpoint_alt_tfae φ).out 3 4

/-- Consecutive alternation on `LPoint l` iff `φ` depends on third coordinate alone via a fixed
colour for `trd = 0`. -/
theorem lpoint_covBy_ne_iff_exists_color_trd {l : ℕ} (φ : LPoint l → Fin 2) :
    (∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y) ↔
      ∃ c₀ : Fin 2, ∀ x : LPoint l, φ x = c₀ ↔ x.trd = 0 := by
  rw [lpoint_covBy_ne_iff_preimage_trd, lpoint_trd_iff_preimage]

/-- In any alternating `2`-colouring of `LPoint l`, every `γ`-pair is monochromatic and
`Γ_{i, 0}`, `Γ_{i, 1}` receive opposite colours. -/
theorem lpoint_gamma_monochromatic_of_alt {l : ℕ} {φ : LPoint l → Fin 2}
    (h : ∀ x y : LPoint l, x ⋖ y → φ x ≠ φ y) :
    (∀ (i : Fin l) (c : Fin 2), φ ⟨i, 0, c⟩ = φ ⟨i, 1, c⟩) ∧
      ∀ i : Fin l, φ ⟨i, 0, 0⟩ ≠ φ ⟨i, 0, 1⟩ := by
  obtain ⟨c₀, hc⟩ := (lpoint_covBy_ne_iff_exists_color_trd φ).mp h
  refine ⟨fun i c ↦ ?_, fun i heq ↦ ?_⟩
  · rcases fin2_eq_or_eq c with rfl | rfl
    · rw [(hc ⟨i, 0, 0⟩).mpr rfl, (hc ⟨i, 1, 0⟩).mpr rfl]
    · have h0 : φ ⟨i, 0, 1⟩ = flip2 c₀ := (fin2_ne_iff_eq_flip2 _ _).mp fun eq0 ↦ by
        have ht : ((⟨i, 0, 1⟩ : LPoint l).trd) = 0 := (hc _).mp eq0; simp at ht
      have h1 : φ ⟨i, 1, 1⟩ = flip2 c₀ := (fin2_ne_iff_eq_flip2 _ _).mp fun eq1 ↦ by
        have ht : ((⟨i, 1, 1⟩ : LPoint l).trd) = 0 := (hc _).mp eq1; simp at ht
      exact h0.trans h1.symm
  · have ht : ((⟨i, 0, 1⟩ : LPoint l).trd) = 0 :=
      (hc _).mp (heq.symm.trans ((hc ⟨i, 0, 0⟩).mpr rfl))
    simp at ht

end TwinCountAndAlt

section BipartiteDecompositions

/-- The `α`-decomposition `alphaDecomp l₁ l₂` is a `4`-cycle decomposition of `BG l₁ l₂`. -/
theorem isHDecomposition_alphaDecomp (l₁ l₂ : ℕ) :
    (BG l₁ l₂).IsHDecomposition (cycleGraph 4) (alphaDecomp l₁ l₂) := by
  have h : alphaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂) :=
    funext (alphaDecomp_def l₁ l₂)
  rw [h]
  exact isHDecomposition_bipartitePairFourCycle (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂)

/-- The `β`-decomposition `betaDecomp l₁ l₂` is a `4`-cycle decomposition of `BG l₁ l₂`. -/
theorem isHDecomposition_betaDecomp (l₁ l₂ : ℕ) :
    (BG l₁ l₂).IsHDecomposition (cycleGraph 4) (betaDecomp l₁ l₂) := by
  have h : betaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂) :=
    funext (betaDecomp_def l₁ l₂)
  rw [h]
  exact isHDecomposition_bipartitePairFourCycle (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂)

private lemma mem_verts_gamma_inl_fst {l₁ l₂ : ℕ}
    (e₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂)
    {q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)} {a : LPoint l₁}
    (ha : Sum.inl a ∈ (bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) e₂ q).verts) :
    a.fst = q.1.1 := by
  rw [mem_verts_bipartitePairFourCycleDecomp] at ha
  rcases ha with ha | ha | ha | ha
  · obtain rfl := Sum.inl.inj ha; rcases q with ⟨⟨i, c⟩, _⟩; simp [LPoint.gammaEquiv_apply]
  · obtain rfl := Sum.inl.inj ha; rcases q with ⟨⟨i, c⟩, _⟩; simp [LPoint.gammaEquiv_apply]
  · exact absurd ha Sum.inl_ne_inr
  · exact absurd ha Sum.inl_ne_inr

private lemma gamma_piece_inl_fst {l₁ l₂ : ℕ}
    (e₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂)
    {q : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)} {u v : LPoint l₁ ⊕ LPoint l₂}
    (huv : (bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) e₂ q).spanningCoe.Adj u v) :
    (∃ a b, u = .inl a ∧ v = .inr b ∧ a.fst = q.1.1) ∨
      (∃ a b, u = .inr b ∧ v = .inl a ∧ a.fst = q.1.1) := by
  let K := bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) e₂ q
  have hadj : K.Adj u v := huv
  have hbg : (BG l₁ l₂).Adj u v := Subgraph.adj_sub _ hadj
  rcases u with a | b <;> rcases v with a' | b'
  · simp at hbg
  · exact Or.inl ⟨a, b', rfl, rfl, mem_verts_gamma_inl_fst e₂ (Subgraph.edge_vert K hadj)⟩
  · exact Or.inr ⟨a', b, rfl, rfl, mem_verts_gamma_inl_fst e₂ (Subgraph.edge_vert K hadj.symm)⟩
  · simp at hbg

private lemma gamma_piece_disjoint_of_ne {l₁ l₂ : ℕ}
    {q₁ q₂ : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2)}
    (h1 : q₁.1.1.val = 0) (h2 : q₂.1.1.val ≠ 0) :
    Disjoint (gammaDecomp l₁ l₂ q₁).spanningCoe (gammaDecomp l₁ l₂ q₂).spanningCoe := by
  rw [gammaDecomp_eq_alpha l₁ l₂ h1, gammaDecomp_eq_beta l₁ l₂ h2, SimpleGraph.disjoint_left]
  intro u v hu1 hv2
  rcases gamma_piece_inl_fst (LPoint.alphaEquiv l₂) hu1 with
    ⟨a, b, rfl, rfl, ha1⟩ | ⟨a, b, rfl, rfl, ha1⟩ <;>
  rcases gamma_piece_inl_fst (LPoint.betaEquiv l₂) hv2 with
    ⟨a', b', h1', h2', ha2⟩ | ⟨a', b', h1', h2', ha2⟩
  · cases h1'; exact h2 (by rw [← ha2, ha1, h1])
  · exact absurd h1' Sum.inl_ne_inr
  · exact absurd h1' Sum.inr_ne_inl
  · cases h2'; exact h2 (by rw [← ha2, ha1, h1])

/-- The `γ`-decomposition `gammaDecomp l₁ l₂` is a `4`-cycle decomposition of `BG l₁ l₂`. -/
theorem isHDecomposition_gammaDecomp (l₁ l₂ : ℕ) :
    (BG l₁ l₂).IsHDecomposition (cycleGraph 4) (gammaDecomp l₁ l₂) := by
  let Bα := bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) (LPoint.alphaEquiv l₂)
  let Bβ := bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) (LPoint.betaEquiv l₂)
  have hα := isHDecomposition_bipartitePairFourCycle (LPoint.gammaEquiv l₁) (LPoint.alphaEquiv l₂)
  have hβ := isHDecomposition_bipartitePairFourCycle (LPoint.gammaEquiv l₁) (LPoint.betaEquiv l₂)
  rw [isHDecomposition_iff]
  refine ⟨fun q ↦ ?_, fun q₁ q₂ hne ↦ ?_,
    le_antisymm (iSup_le fun q ↦ (gammaDecomp l₁ l₂ q).spanningCoe_le) fun u v huv ↦ ?_⟩
  · by_cases hq : q.1.1.val = 0
    · rw [gammaDecomp_eq_alpha l₁ l₂ hq]; exact hα.iso q
    · rw [gammaDecomp_eq_beta l₁ l₂ hq]; exact hβ.iso q
  · dsimp only
    by_cases h1 : q₁.1.1.val = 0 <;> by_cases h2 : q₂.1.1.val = 0
    · rw [gammaDecomp_eq_alpha l₁ l₂ h1, gammaDecomp_eq_alpha l₁ l₂ h2]
      exact hα.pairwise_disjoint hne
    · exact gamma_piece_disjoint_of_ne h1 h2
    · exact (gamma_piece_disjoint_of_ne h2 h1).symm
    · rw [gammaDecomp_eq_beta l₁ l₂ h1, gammaDecomp_eq_beta l₁ l₂ h2]
      exact hβ.pairwise_disjoint hne
  · rw [iSup_adj]
    rcases u with a | b <;> rcases v with a' | b'
    · simp at huv
    · by_cases ha : a.fst.val = 0
      · obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [hα.iSup_eq]; exact huv :
          (⨆ q, (Bα q).spanningCoe).Adj (.inl a) (.inr b'))
        rcases gamma_piece_inl_fst (LPoint.alphaEquiv l₂) hq with
          ⟨_, _, heq, _, ha₀⟩ | ⟨_, _, hne, _, _⟩
        · cases heq; exact ⟨q, by rwa [gammaDecomp_eq_alpha l₁ l₂ (by rw [← ha₀, ha])]⟩
        · exact absurd hne Sum.inl_ne_inr
      · obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [hβ.iSup_eq]; exact huv :
          (⨆ q, (Bβ q).spanningCoe).Adj (.inl a) (.inr b'))
        rcases gamma_piece_inl_fst (LPoint.betaEquiv l₂) hq with
          ⟨_, _, heq, _, ha₀⟩ | ⟨_, _, hne, _, _⟩
        · cases heq; exact ⟨q, by rwa [gammaDecomp_eq_beta l₁ l₂ (by rw [← ha₀]; exact ha)]⟩
        · exact absurd hne Sum.inl_ne_inr
    · by_cases ha : a'.fst.val = 0
      · obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [hα.iSup_eq]; exact huv :
          (⨆ q, (Bα q).spanningCoe).Adj (.inr b) (.inl a'))
        rcases gamma_piece_inl_fst (LPoint.alphaEquiv l₂) hq with
          ⟨_, _, hne, _, _⟩ | ⟨_, _, _, heq, ha₀⟩
        · exact absurd hne Sum.inr_ne_inl
        · cases heq; exact ⟨q, by rwa [gammaDecomp_eq_alpha l₁ l₂ (by rw [← ha₀, ha])]⟩
      · obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [hβ.iSup_eq]; exact huv :
          (⨆ q, (Bβ q).spanningCoe).Adj (.inr b) (.inl a'))
        rcases gamma_piece_inl_fst (LPoint.betaEquiv l₂) hq with
          ⟨_, _, hne, _, _⟩ | ⟨_, _, _, heq, ha₀⟩
        · exact absurd hne Sum.inr_ne_inl
        · cases heq; exact ⟨q, by rwa [gammaDecomp_eq_beta l₁ l₂ (by rw [← ha₀]; exact ha)]⟩
    · simp at huv

private lemma isWeakDecompColoring_of_inl_pairFree {l₁ l₂ : ℕ}
    (e₁ : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁)
    (e₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂)
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} (hinl : IsPairFree e₁ (φ ∘ Sum.inl)) :
    IsWeakDecompColoring (bipartitePairFourCycleDecomp e₁ e₂) φ := by
  rw [isWeakDecompColoring_bipartitePairFourCycle_iff]
  exact fun i _ ⟨hA, _, _⟩ ↦ hinl i hA

private lemma isWeakDecompColoring_of_inr_pairFree {l₁ l₂ : ℕ}
    (e₁ : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁)
    (e₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂)
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} (hinr : IsPairFree e₂ (φ ∘ Sum.inr)) :
    IsWeakDecompColoring (bipartitePairFourCycleDecomp e₁ e₂) φ := by
  rw [isWeakDecompColoring_bipartitePairFourCycle_iff]
  exact fun _ j ⟨_, hB, _⟩ ↦ hinr j hB

/-- Any `2`-colouring of `BG l₁ l₂` alternating on the left part is a weak colouring of
`alphaDecomp l₁ l₂`. -/
theorem isWeakDecompColoring_alphaDecomp_of_inl {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hinl : ∀ x y : LPoint l₁, x ⋖ y → φ (.inl x) ≠ φ (.inl y)) :
    IsWeakDecompColoring (alphaDecomp l₁ l₂) φ := by
  have h : alphaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂) :=
    funext (alphaDecomp_def l₁ l₂)
  rw [h]
  refine isWeakDecompColoring_of_inl_pairFree _ _ ?_
  rw [← isAlphaFree_iff_isPairFree]
  exact ((lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree (φ ∘ Sum.inl)).mp hinl).1

/-- Any `2`-colouring of `BG l₁ l₂` alternating on the right part is a weak colouring of
`alphaDecomp l₁ l₂`. -/
theorem isWeakDecompColoring_alphaDecomp_of_inr {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hinr : ∀ x y : LPoint l₂, x ⋖ y → φ (.inr x) ≠ φ (.inr y)) :
    IsWeakDecompColoring (alphaDecomp l₁ l₂) φ := by
  have h : alphaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂) :=
    funext (alphaDecomp_def l₁ l₂)
  rw [h]
  refine isWeakDecompColoring_of_inr_pairFree _ _ ?_
  rw [← isAlphaFree_iff_isPairFree]
  exact ((lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree (φ ∘ Sum.inr)).mp hinr).1

/-- Any `2`-colouring of `BG l₁ l₂` alternating on the left part is a weak colouring of
`betaDecomp l₁ l₂`. -/
theorem isWeakDecompColoring_betaDecomp_of_inl {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hinl : ∀ x y : LPoint l₁, x ⋖ y → φ (.inl x) ≠ φ (.inl y)) :
    IsWeakDecompColoring (betaDecomp l₁ l₂) φ := by
  have h : betaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂) :=
    funext (betaDecomp_def l₁ l₂)
  rw [h]
  refine isWeakDecompColoring_of_inl_pairFree _ _ ?_
  rw [← isBetaFree_iff_isPairFree]
  exact ((lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree (φ ∘ Sum.inl)).mp hinl).2

/-- Any `2`-colouring of `BG l₁ l₂` alternating on the right part is a weak colouring of
`betaDecomp l₁ l₂`. -/
theorem isWeakDecompColoring_betaDecomp_of_inr {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hinr : ∀ x y : LPoint l₂, x ⋖ y → φ (.inr x) ≠ φ (.inr y)) :
    IsWeakDecompColoring (betaDecomp l₁ l₂) φ := by
  have h : betaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂) :=
    funext (betaDecomp_def l₁ l₂)
  rw [h]
  refine isWeakDecompColoring_of_inr_pairFree _ _ ?_
  rw [← isBetaFree_iff_isPairFree]
  exact ((lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree (φ ∘ Sum.inr)).mp hinr).2

/-- Any `2`-colouring of `BG l₁ l₂` alternating on the right part is a weak colouring of
`gammaDecomp l₁ l₂`. -/
theorem isWeakDecompColoring_gammaDecomp_of_inr {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hinr : ∀ x y : LPoint l₂, x ⋖ y → φ (.inr x) ≠ φ (.inr y)) :
    IsWeakDecompColoring (gammaDecomp l₁ l₂) φ := by
  have hab := (lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree (φ ∘ Sum.inr)).mp hinr
  rw [isWeakDecompColoring_iff]
  rintro ⟨⟨i₁, c₁⟩, ⟨i₂, j₂⟩⟩
  by_cases hq : i₁.val = 0
  · rw [gammaDecomp_eq_alpha l₁ l₂ hq]
    refine ⟨.inr (LPoint.alphaEquiv l₂ ((i₂, j₂), 0)), ?_,
      .inr (LPoint.alphaEquiv l₂ ((i₂, j₂), 1)), ?_, ?_⟩
    · simp [mem_verts_bipartitePairFourCycleDecomp]
    · simp [mem_verts_bipartitePairFourCycleDecomp]
    · rw [LPoint.alphaEquiv_apply, LPoint.alphaEquiv_apply]
      exact (isAlphaFree_iff.mp hab.1) i₂ j₂
  · rw [gammaDecomp_eq_beta l₁ l₂ hq]
    refine ⟨.inr (LPoint.betaEquiv l₂ ((i₂, j₂), 0)), ?_,
      .inr (LPoint.betaEquiv l₂ ((i₂, j₂), 1)), ?_, ?_⟩
    · simp [mem_verts_bipartitePairFourCycleDecomp]
    · simp [mem_verts_bipartitePairFourCycleDecomp]
    · rw [LPoint.betaEquiv_zero, LPoint.betaEquiv_one]; exact (isBetaFree_iff.mp hab.2) i₂ j₂

/-- Any `2`-colouring of `BG l₁ l₂` alternating on both parts is a weak colouring of
`alphaDecomp l₁ l₂`, `betaDecomp l₁ l₂`, and `gammaDecomp l₁ l₂`. -/
theorem isWeakDecompColoring_bipartiteDecomps_of_alt {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (halt : (∀ x y : LPoint l₁, x ⋖ y → φ (.inl x) ≠ φ (.inl y)) ∧
      (∀ x y : LPoint l₂, x ⋖ y → φ (.inr x) ≠ φ (.inr y))) :
    IsWeakDecompColoring (alphaDecomp l₁ l₂) φ ∧
      IsWeakDecompColoring (betaDecomp l₁ l₂) φ ∧
      IsWeakDecompColoring (gammaDecomp l₁ l₂) φ :=
  ⟨isWeakDecompColoring_alphaDecomp_of_inl halt.1,
   isWeakDecompColoring_betaDecomp_of_inl halt.1,
   isWeakDecompColoring_gammaDecomp_of_inr halt.2⟩

/-- Canonical graph isomorphism between `BG l₁ l₂` and `MG ![l₁, l₂]`. -/
def bgIsoMg (l₁ l₂ : ℕ) : BG l₁ l₂ ≃g MG ![l₁, l₂] where
  toFun := Sum.elim (fun x ↦ ⟨0, x⟩) (fun y ↦ ⟨1, y⟩)
  invFun := fun ⟨i, z⟩ ↦ match i with
    | ⟨0, _⟩ => .inl z
    | ⟨1, _⟩ => .inr z
  left_inv x := by cases x <;> rfl
  right_inv v := by rcases v with ⟨i, z⟩; fin_cases i <;> rfl
  map_rel_iff' := by
    intro u v
    rcases u with x | y <;> rcases v with x' | y' <;> simp

@[simp]
theorem bgIsoMg_inl (l₁ l₂ : ℕ) (x : LPoint l₁) : bgIsoMg l₁ l₂ (.inl x) = ⟨0, x⟩ := by rfl

@[simp]
theorem bgIsoMg_inr (l₁ l₂ : ℕ) (y : LPoint l₂) : bgIsoMg l₁ l₂ (.inr y) = ⟨1, y⟩ := by rfl

@[simp]
theorem bgIsoMg_symm_zero (l₁ l₂ : ℕ) (x : LPoint l₁) :
    (bgIsoMg l₁ l₂).symm ⟨0, x⟩ = .inl x := by rfl

@[simp]
theorem bgIsoMg_symm_one (l₁ l₂ : ℕ) (y : LPoint l₂) :
    (bgIsoMg l₁ l₂).symm ⟨1, y⟩ = .inr y := by rfl

private lemma isMax_lpoint_trd {l : ℕ} {u : LPoint l} (hu : IsMax u) : u.trd = 1 := by
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 u.fst)
  let topPt : LPoint l := ⟨⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩, 1, 1⟩
  have hle : topPt ≤ u := (le_total topPt u).elim id (fun h ↦ hu h)
  rw [LPoint.le_iff] at hle
  have hval : (LPoint.equivFin l topPt).val ≤ (LPoint.equivFin l u).val := hle
  have htop : (LPoint.equivFin l topPt).val = 4 * l - 1 := by
    rw [LPoint.equivFin_apply]; simp [topPt]; omega
  have ult := (LPoint.equivFin l u).isLt
  have htrd := lpoint_trd_val u
  ext; exact by change u.trd.val = 1; omega

private lemma isMin_lpoint_trd {l : ℕ} {v : LPoint l} (hv : IsMin v) : v.trd = 0 := by
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 v.fst)
  let botPt : LPoint l := ⟨⟨0, hl⟩, 0, 0⟩
  have hle : v ≤ botPt := (le_total v botPt).elim id (fun h ↦ hv h)
  rw [LPoint.le_iff] at hle
  have hval : (LPoint.equivFin l v).val ≤ (LPoint.equivFin l botPt).val := hle
  have hbot : (LPoint.equivFin l botPt).val = 0 := by
    rw [LPoint.equivFin_apply]; simp [botPt]
  have htrd := lpoint_trd_val v
  ext; exact by change v.trd.val = 0; omega

private lemma isAltColoring_bgMap_of_alt {l₁ l₂ : ℕ}
    {B : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2) → (BG l₁ l₂).Subgraph}
    (hB : ∀ φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2,
      (∀ x y : LPoint l₂, x ⋖ y → φ (.inr x) ≠ φ (.inr y)) →
      IsWeakDecompColoring B φ)
    {φ : (Σ i : Fin 2, LPoint (![l₁, l₂] i)) → Fin 2}
    (halt : ∀ (i : Fin 2) (x y : LPoint (![l₁, l₂] i)), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩) :
    IsAltColoring (fun q ↦ (B q).map (bgIsoMg l₁ l₂).toHom) φ := by
  rw [isAltColoring_iff, isWeakDecompColoring_map_iff]
  exact ⟨hB (φ ∘ bgIsoMg l₁ l₂) (fun x y hxy ↦ halt 1 x y hxy), halt⟩

private lemma isSuperAltColoring_bgMap_trd {l₁ l₂ : ℕ}
    {B : (Fin l₁ × Fin 2) × (Fin l₂ × Fin 2) → (BG l₁ l₂).Subgraph}
    (hB : ∀ φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2,
      (∀ x y : LPoint l₂, x ⋖ y → φ (.inr x) ≠ φ (.inr y)) →
      IsWeakDecompColoring B φ) :
    IsSuperAltColoring (fun q ↦ (B q).map (bgIsoMg l₁ l₂).toHom) (fun ⟨_, x⟩ ↦ x.trd) := by
  rw [isSuperAltColoring_iff]
  refine ⟨isAltColoring_bgMap_of_alt hB fun i x y hxy ↦ ?_, fun i hi u v hu hv ↦ ?_⟩
  · rw [LPoint.covBy_iff] at hxy
    have hx := lpoint_trd_val x; have hy := lpoint_trd_val y
    dsimp only; intro heq; have hval := congrArg Fin.val heq; omega
  · have hui : i = 0 := by fin_cases i <;> [rfl; exact absurd hi (by decide)]
    subst hui; change u.trd ≠ v.trd; rw [isMax_lpoint_trd hu, isMin_lpoint_trd hv]; decide

/-- Transported `alphaDecomp` on `MG ![l₁, l₂]` is a `4`-cycle decomposition. -/
theorem isHDecomposition_alphaDecomp_mg (l₁ l₂ : ℕ) :
    (MG ![l₁, l₂]).IsHDecomposition (cycleGraph 4)
      (fun q ↦ (alphaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) :=
  (isHDecomposition_alphaDecomp l₁ l₂).congr (bgIsoMg l₁ l₂) (SimpleGraph.Iso.refl)

/-- Transported `betaDecomp` on `MG ![l₁, l₂]` is a `4`-cycle decomposition. -/
theorem isHDecomposition_betaDecomp_mg (l₁ l₂ : ℕ) :
    (MG ![l₁, l₂]).IsHDecomposition (cycleGraph 4)
      (fun q ↦ (betaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) :=
  (isHDecomposition_betaDecomp l₁ l₂).congr (bgIsoMg l₁ l₂) (SimpleGraph.Iso.refl)

/-- Transported `gammaDecomp` on `MG ![l₁, l₂]` is a `4`-cycle decomposition. -/
theorem isHDecomposition_gammaDecomp_mg (l₁ l₂ : ℕ) :
    (MG ![l₁, l₂]).IsHDecomposition (cycleGraph 4)
      (fun q ↦ (gammaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) :=
  (isHDecomposition_gammaDecomp l₁ l₂).congr (bgIsoMg l₁ l₂) (SimpleGraph.Iso.refl)

/-- Every part-alternating `2`-colouring of `MG ![l₁, l₂]` is an alt-colouring of transported
`alphaDecomp`, `betaDecomp`, and `gammaDecomp`. -/
theorem isAltColoring_bgDecomps_mg {l₁ l₂ : ℕ}
    {φ : (Σ i : Fin 2, LPoint (![l₁, l₂] i)) → Fin 2}
    (halt : ∀ (i : Fin 2) (x y : LPoint (![l₁, l₂] i)), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩) :
    IsAltColoring (fun q ↦ (alphaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ ∧
      IsAltColoring (fun q ↦ (betaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ ∧
      IsAltColoring (fun q ↦ (gammaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ :=
  ⟨isAltColoring_bgMap_of_alt (fun _ ↦ isWeakDecompColoring_alphaDecomp_of_inr) halt,
   isAltColoring_bgMap_of_alt (fun _ ↦ isWeakDecompColoring_betaDecomp_of_inr) halt,
   isAltColoring_bgMap_of_alt (fun _ ↦ isWeakDecompColoring_gammaDecomp_of_inr) halt⟩

/-- Third-coordinate colouring is a super-alt-colouring of transported `alphaDecomp`,
`betaDecomp`, and `gammaDecomp` on `MG ![l₁, l₂]`. -/
theorem isSuperAltColoring_bgDecomps_mg (l₁ l₂ : ℕ) :
    let φ : (Σ i : Fin 2, LPoint (![l₁, l₂] i)) → Fin 2 := fun ⟨_, x⟩ ↦ x.trd
    IsSuperAltColoring (fun q ↦ (alphaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ ∧
      IsSuperAltColoring (fun q ↦ (betaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ ∧
      IsSuperAltColoring (fun q ↦ (gammaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ :=
  ⟨isSuperAltColoring_bgMap_trd (fun _ ↦ isWeakDecompColoring_alphaDecomp_of_inr),
   isSuperAltColoring_bgMap_trd (fun _ ↦ isWeakDecompColoring_betaDecomp_of_inr),
   isSuperAltColoring_bgMap_trd (fun _ ↦ isWeakDecompColoring_gammaDecomp_of_inr)⟩

/-- Any super-alt boundary-respecting alternating `2`-colouring of `MG ![l₁, l₂]` is a
super-alt-colouring of transported `alphaDecomp`, `betaDecomp`, and `gammaDecomp`. -/
theorem isSuperAltColoring_bgDecomps_mg_of_alt {l₁ l₂ : ℕ}
    {φ : (Σ i : Fin 2, LPoint (![l₁, l₂] i)) → Fin 2}
    (halt : ∀ (i : Fin 2) (x y : LPoint (![l₁, l₂] i)), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩)
    (hbd : ∀ (i : Fin 2) (hi : i.val + 1 < 2) (u : LPoint (![l₁, l₂] i))
      (v : LPoint (![l₁, l₂] ⟨i.val + 1, hi⟩)),
      IsMax u → IsMin v → φ ⟨i, u⟩ ≠ φ ⟨⟨i.val + 1, hi⟩, v⟩) :
    IsSuperAltColoring (fun q ↦ (alphaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ ∧
      IsSuperAltColoring (fun q ↦ (betaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ ∧
      IsSuperAltColoring (fun q ↦ (gammaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ :=
  have ha := isAltColoring_bgDecomps_mg halt
  ⟨isSuperAltColoring_iff.mpr ⟨ha.1, hbd⟩,
   isSuperAltColoring_iff.mpr ⟨ha.2.1, hbd⟩,
   isSuperAltColoring_iff.mpr ⟨ha.2.2, hbd⟩⟩

end BipartiteDecompositions

section GammaAndConsequences

private lemma exists_fin2_eq_of_ne {a b d : Fin 2} (hne : a ≠ b) : a = d ∨ b = d := by
  rcases fin2_eq_or_eq a with rfl | rfl <;> rcases fin2_eq_or_eq b with rfl | rfl <;>
    rcases fin2_eq_or_eq d with rfl | rfl <;> simp_all

private lemma gamma_piece_pair_ne {l₁ l₂ : ℕ} {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (gammaDecomp l₁ l₂) φ)
    (hmono : ∀ (i : Fin l₁) (c : Fin 2), φ (.inl ⟨i, 0, c⟩) = φ (.inl ⟨i, 1, c⟩))
    (hopp : ∀ i : Fin l₁, φ (.inl ⟨i, 0, 0⟩) ≠ φ (.inl ⟨i, 0, 1⟩))
    {e₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {i₁ : Fin l₁} (j : Fin l₂ × Fin 2)
    (hpiece : ∀ c : Fin 2,
      gammaDecomp l₁ l₂ ((i₁, c), j) =
        bipartitePairFourCycleDecomp (LPoint.gammaEquiv l₁) e₂ ((i₁, c), j)) :
    φ (.inr (e₂ (j, 0))) ≠ φ (.inr (e₂ (j, 1))) := by
  intro heq
  let d := φ (.inr (e₂ (j, 0)))
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, φ (.inl ⟨i₁, 0, c⟩) = d := by
    rcases exists_fin2_eq_of_ne (hopp i₁) (d := d) with h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩]
  have hweak := (isWeakDecompColoring_iff.mp hφ) ((i₁, c), j)
  rw [hpiece c] at hweak
  obtain ⟨u, hu, v, hv, huv⟩ := hweak
  rw [mem_verts_bipartitePairFourCycleDecomp] at hu hv
  have hcol : ∀ w, w = .inl (LPoint.gammaEquiv l₁ ((i₁, c), 0)) ∨
      w = .inl (LPoint.gammaEquiv l₁ ((i₁, c), 1)) ∨
      w = .inr (e₂ (j, 0)) ∨ w = .inr (e₂ (j, 1)) → φ w = d := by
    rintro w (rfl | rfl | rfl | rfl)
    · rw [LPoint.gammaEquiv_apply]; exact hc
    · rw [LPoint.gammaEquiv_apply, ← hmono i₁ c]; exact hc
    · rfl
    · exact heq.symm
  exact huv ((hcol u hu).trans (hcol v hv).symm)

/-- For `1 < l₁`, a weak `2`-colouring of `gammaDecomp l₁ l₂` alternating on the left part
also alternates on the right part. -/
theorem gammaDecomp_alt_inr_of_inl {l₁ l₂ : ℕ} (hl₁ : 1 < l₁)
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (gammaDecomp l₁ l₂) φ)
    (hinl : ∀ x y : LPoint l₁, x ⋖ y → φ (.inl x) ≠ φ (.inl y)) :
    ∀ x y : LPoint l₂, x ⋖ y → φ (.inr x) ≠ φ (.inr y) := by
  obtain ⟨hmono, hopp⟩ := lpoint_gamma_monochromatic_of_alt hinl
  rw [lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree]
  refine ⟨isAlphaFree_iff.mpr fun j₁ j₂ ↦ ?_, isBetaFree_iff.mpr fun j₁ j₂ ↦ ?_⟩
  · simpa only [LPoint.alphaEquiv_apply] using
      gamma_piece_pair_ne hφ hmono hopp (e₂ := LPoint.alphaEquiv l₂) (i₁ := ⟨0, by omega⟩)
        (j₁, j₂) fun c ↦ gammaDecomp_eq_alpha l₁ l₂ (by rfl)
  · simpa only [LPoint.betaEquiv_zero, LPoint.betaEquiv_one] using
      gamma_piece_pair_ne hφ hmono hopp (e₂ := LPoint.betaEquiv l₂) (i₁ := ⟨1, hl₁⟩)
        (j₁, j₂) fun c ↦ gammaDecomp_eq_beta l₁ l₂ (by dsimp only; exact Nat.one_ne_zero)

/-- For `1 < l₁`, a weak `2`-colouring of transported `gammaDecomp l₁ l₂` on `MG ![l₁, l₂]`
alternating on part `0` is an alt-colouring. -/
theorem gammaDecomp_mg_isAltColoring_of_zero_alt {l₁ l₂ : ℕ} (hl₁ : 1 < l₁)
    {φ : (Σ i : Fin 2, LPoint (![l₁, l₂] i)) → Fin 2}
    (hφ : IsWeakDecompColoring (fun q ↦ (gammaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ)
    (h0 : ∀ x y : LPoint l₁, x ⋖ y → φ ⟨0, x⟩ ≠ φ ⟨0, y⟩) :
    IsAltColoring (fun q ↦ (gammaDecomp l₁ l₂ q).map (bgIsoMg l₁ l₂).toHom) φ := by
  rw [isAltColoring_iff]
  refine ⟨hφ, fun i x y hxy ↦ ?_⟩
  rw [isWeakDecompColoring_map_iff] at hφ
  fin_cases i
  · exact h0 x y hxy
  · exact gammaDecomp_alt_inr_of_inl hl₁ hφ h0 x y hxy

private lemma not_twin_both_of_weak {l₁ l₂ : ℕ}
    {e₁ : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁}
    {e₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (bipartitePairFourCycleDecomp e₁ e₂) φ) (c : Fin 2) :
    ¬ (0 < pairTwinCount e₁ (φ ∘ Sum.inl) c ∧ 0 < pairTwinCount e₂ (φ ∘ Sum.inr) c) := by
  rintro ⟨h1, h2⟩
  rw [pairTwinCount_pos_iff] at h1 h2
  obtain ⟨i, hi0, hi1⟩ := h1; obtain ⟨j, hj0, hj1⟩ := h2
  rw [isWeakDecompColoring_bipartitePairFourCycle_iff] at hφ
  exact hφ i j ⟨hi0.trans hi1.symm, hj0.trans hj1.symm, hi0.trans hj0.symm⟩

private lemma pair_consequence_I_inl {l₁ l₂ : ℕ}
    {eA₁ eA₂ : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁}
    {eB : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (bipartitePairFourCycleDecomp eA₁ eB) φ)
    (hfree : IsPairFree eA₂ (φ ∘ Sum.inl))
    (hnfree : ¬ IsPairFree eA₁ (φ ∘ Sum.inl)) :
    IsPairFree eB (φ ∘ Sum.inr) := by
  obtain ⟨c₀, hc₀⟩ := (not_isPairFree_iff_exists_pos eA₁ (φ ∘ Sum.inl)).mp hnfree
  have hzero := (isPairFree_iff_pairTwinCount_eq_zero eA₂ (φ ∘ Sum.inl)).mp hfree
  have htpt := pairTwinCount_add_eq eA₁ eA₂ (φ ∘ Sum.inl)
  rw [hzero.1, hzero.2, add_zero, add_zero] at htpt
  have hpos0 : 0 < pairTwinCount eA₁ (φ ∘ Sum.inl) 0 := by
    rcases fin2_eq_or_eq c₀ with rfl | rfl <;> omega
  have hpos1 : 0 < pairTwinCount eA₁ (φ ∘ Sum.inl) 1 := by omega
  rw [isPairFree_iff_pairTwinCount_eq_zero]
  refine ⟨?_, ?_⟩ <;> by_contra hz
  · exact not_twin_both_of_weak hφ 0 ⟨hpos0, Nat.pos_of_ne_zero hz⟩
  · exact not_twin_both_of_weak hφ 1 ⟨hpos1, Nat.pos_of_ne_zero hz⟩

private lemma isWeakDecompColoring_bipartite_swap {l₁ l₂ : ℕ}
    {e₁ : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁}
    {e₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (bipartitePairFourCycleDecomp e₁ e₂) φ) :
    IsWeakDecompColoring (bipartitePairFourCycleDecomp e₂ e₁) (φ ∘ Sum.swap) := by
  rw [isWeakDecompColoring_bipartitePairFourCycle_iff] at hφ ⊢
  intro j i ⟨hB, hA, hBA⟩
  exact hφ i j ⟨hA, hB, hBA.symm⟩

private lemma pair_consequence_I_inr {l₁ l₂ : ℕ}
    {eA : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁}
    {eB₁ eB₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (bipartitePairFourCycleDecomp eA eB₁) φ)
    (hfree : IsPairFree eB₂ (φ ∘ Sum.inr))
    (hnfree : ¬ IsPairFree eB₁ (φ ∘ Sum.inr)) :
    IsPairFree eA (φ ∘ Sum.inl) :=
  pair_consequence_I_inl (isWeakDecompColoring_bipartite_swap hφ) hfree hnfree

private lemma pair_consequence_II {l₁ l₂ : ℕ}
    {eA₁ eA₂ : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁}
    {eB₁ eB₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (bipartitePairFourCycleDecomp eA₁ eB₁) φ)
    (hn1 : ¬ IsPairFree eA₁ (φ ∘ Sum.inl))
    (hn2 : ¬ IsPairFree eB₁ (φ ∘ Sum.inr)) :
    ¬ IsPairFree eA₂ (φ ∘ Sum.inl) ∧ ¬ IsPairFree eB₂ (φ ∘ Sum.inr) :=
  ⟨fun hfree ↦ hn2 (pair_consequence_I_inl hφ hfree hn1),
   fun hfree ↦ hn1 (pair_consequence_I_inr hφ hfree hn2)⟩

private lemma pair_consequence_III_inl {l₁ l₂ : ℕ}
    {eA₁ eA₂ : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁}
    {eB : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} {c : Fin 2}
    (hφ : IsWeakDecompColoring (bipartitePairFourCycleDecomp eA₁ eB) φ)
    (hc : 0 < pairTwinCount eA₁ (φ ∘ Sum.inl) c)
    (hnr : ¬ IsPairFree eB (φ ∘ Sum.inr)) :
    0 < pairTwinCount eA₂ (φ ∘ Sum.inl) c := by
  obtain ⟨d, hd⟩ := (not_isPairFree_iff_exists_pos eB (φ ∘ Sum.inr)).mp hnr
  have hdc : d ≠ c := by rintro rfl; exact not_twin_both_of_weak hφ d ⟨hc, hd⟩
  have hzero_opp : pairTwinCount eA₁ (φ ∘ Sum.inl) d = 0 := by
    by_contra hnz; exact not_twin_both_of_weak hφ d ⟨Nat.pos_of_ne_zero hnz, hd⟩
  have htpt := pairTwinCount_add_eq eA₁ eA₂ (φ ∘ Sum.inl)
  rcases fin2_eq_or_eq c with rfl | rfl <;> rcases fin2_eq_or_eq d with rfl | rfl
  · exact absurd rfl hdc
  · omega
  · omega
  · exact absurd rfl hdc

private lemma pair_consequence_III_inr {l₁ l₂ : ℕ}
    {eA : (Fin l₁ × Fin 2) × Fin 2 ≃ LPoint l₁}
    {eB₁ eB₂ : (Fin l₂ × Fin 2) × Fin 2 ≃ LPoint l₂}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} {c : Fin 2}
    (hφ : IsWeakDecompColoring (bipartitePairFourCycleDecomp eA eB₁) φ)
    (hc : 0 < pairTwinCount eB₁ (φ ∘ Sum.inr) c)
    (hnl : ¬ IsPairFree eA (φ ∘ Sum.inl)) :
    0 < pairTwinCount eB₂ (φ ∘ Sum.inr) c :=
  pair_consequence_III_inl (isWeakDecompColoring_bipartite_swap hφ) hc hnl

private lemma alphaDecomp_weak_iff {l₁ l₂ : ℕ} (φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2) :
    IsWeakDecompColoring (alphaDecomp l₁ l₂) φ ↔
      IsWeakDecompColoring
        (bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂)) φ := by
  have h : alphaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂) :=
    funext (alphaDecomp_def l₁ l₂)
  rw [h]

private lemma betaDecomp_weak_iff {l₁ l₂ : ℕ} (φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2) :
    IsWeakDecompColoring (betaDecomp l₁ l₂) φ ↔
      IsWeakDecompColoring
        (bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂)) φ := by
  have h : betaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂) :=
    funext (betaDecomp_def l₁ l₂)
  rw [h]

/-- Left-to-right propagation of `α`-freeness for `alphaDecomp`. -/
theorem alphaDecomp_isAlphaFree_inr_of_isBetaFree_inl {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (alphaDecomp l₁ l₂) φ)
    (hbeta : IsBetaFree (φ ∘ Sum.inl)) (hnalpha : ¬ IsAlphaFree (φ ∘ Sum.inl)) :
    IsAlphaFree (φ ∘ Sum.inr) := by
  rw [isAlphaFree_iff_isPairFree] at hnalpha ⊢; rw [isBetaFree_iff_isPairFree] at hbeta
  exact pair_consequence_I_inl ((alphaDecomp_weak_iff φ).mp hφ) hbeta hnalpha

/-- Right-to-left propagation of `α`-freeness for `alphaDecomp`. -/
theorem alphaDecomp_isAlphaFree_inl_of_isBetaFree_inr {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (alphaDecomp l₁ l₂) φ)
    (hbeta : IsBetaFree (φ ∘ Sum.inr)) (hnalpha : ¬ IsAlphaFree (φ ∘ Sum.inr)) :
    IsAlphaFree (φ ∘ Sum.inl) := by
  rw [isAlphaFree_iff_isPairFree] at hnalpha ⊢; rw [isBetaFree_iff_isPairFree] at hbeta
  exact pair_consequence_I_inr ((alphaDecomp_weak_iff φ).mp hφ) hbeta hnalpha

/-- Left-to-right propagation of `β`-freeness for `betaDecomp`. -/
theorem betaDecomp_isBetaFree_inr_of_isAlphaFree_inl {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (betaDecomp l₁ l₂) φ)
    (halpha : IsAlphaFree (φ ∘ Sum.inl)) (hnbeta : ¬ IsBetaFree (φ ∘ Sum.inl)) :
    IsBetaFree (φ ∘ Sum.inr) := by
  rw [isBetaFree_iff_isPairFree] at hnbeta ⊢; rw [isAlphaFree_iff_isPairFree] at halpha
  exact pair_consequence_I_inl ((betaDecomp_weak_iff φ).mp hφ) halpha hnbeta

/-- Right-to-left propagation of `β`-freeness for `betaDecomp`. -/
theorem betaDecomp_isBetaFree_inl_of_isAlphaFree_inr {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (betaDecomp l₁ l₂) φ)
    (halpha : IsAlphaFree (φ ∘ Sum.inr)) (hnbeta : ¬ IsBetaFree (φ ∘ Sum.inr)) :
    IsBetaFree (φ ∘ Sum.inl) := by
  rw [isBetaFree_iff_isPairFree] at hnbeta ⊢; rw [isAlphaFree_iff_isPairFree] at halpha
  exact pair_consequence_I_inr ((betaDecomp_weak_iff φ).mp hφ) halpha hnbeta

/-- For `alphaDecomp`, if both parts have `α`-twin-pairs, both parts also have `β`-twin-pairs. -/
theorem alphaDecomp_not_isBetaFree_of_not_isAlphaFree {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (alphaDecomp l₁ l₂) φ)
    (hn1 : ¬ IsAlphaFree (φ ∘ Sum.inl)) (hn2 : ¬ IsAlphaFree (φ ∘ Sum.inr)) :
    ¬ IsBetaFree (φ ∘ Sum.inl) ∧ ¬ IsBetaFree (φ ∘ Sum.inr) := by
  rw [isBetaFree_iff_isPairFree, isBetaFree_iff_isPairFree]
  rw [isAlphaFree_iff_isPairFree] at hn1 hn2
  exact pair_consequence_II ((alphaDecomp_weak_iff φ).mp hφ) hn1 hn2

/-- For `betaDecomp`, if both parts have `β`-twin-pairs, both parts also have `α`-twin-pairs. -/
theorem betaDecomp_not_isAlphaFree_of_not_isBetaFree {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2}
    (hφ : IsWeakDecompColoring (betaDecomp l₁ l₂) φ)
    (hn1 : ¬ IsBetaFree (φ ∘ Sum.inl)) (hn2 : ¬ IsBetaFree (φ ∘ Sum.inr)) :
    ¬ IsAlphaFree (φ ∘ Sum.inl) ∧ ¬ IsAlphaFree (φ ∘ Sum.inr) := by
  rw [isAlphaFree_iff_isPairFree, isAlphaFree_iff_isPairFree]
  rw [isBetaFree_iff_isPairFree] at hn1 hn2
  exact pair_consequence_II ((betaDecomp_weak_iff φ).mp hφ) hn1 hn2

/-- Left-part `α`-twin-pair propagation to `β`-twin-pairs under `alphaDecomp`. -/
theorem alphaDecomp_betaTwinCount_pos_inl {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} {c : Fin 2}
    (hφ : IsWeakDecompColoring (alphaDecomp l₁ l₂) φ)
    (hc : 0 < alphaTwinCount (φ ∘ Sum.inl) c) (hnr : ¬ IsAlphaFree (φ ∘ Sum.inr)) :
    0 < betaTwinCount (φ ∘ Sum.inl) c := by
  rw [alphaTwinCount_eq_pairTwinCount] at hc; rw [isAlphaFree_iff_isPairFree] at hnr
  rw [betaTwinCount_eq_pairTwinCount]
  exact pair_consequence_III_inl ((alphaDecomp_weak_iff φ).mp hφ) hc hnr

/-- Right-part `α`-twin-pair propagation to `β`-twin-pairs under `alphaDecomp`. -/
theorem alphaDecomp_betaTwinCount_pos_inr {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} {c : Fin 2}
    (hφ : IsWeakDecompColoring (alphaDecomp l₁ l₂) φ)
    (hc : 0 < alphaTwinCount (φ ∘ Sum.inr) c) (hnl : ¬ IsAlphaFree (φ ∘ Sum.inl)) :
    0 < betaTwinCount (φ ∘ Sum.inr) c := by
  rw [alphaTwinCount_eq_pairTwinCount] at hc; rw [isAlphaFree_iff_isPairFree] at hnl
  rw [betaTwinCount_eq_pairTwinCount]
  exact pair_consequence_III_inr ((alphaDecomp_weak_iff φ).mp hφ) hc hnl

/-- Left-part `β`-twin-pair propagation to `α`-twin-pairs under `betaDecomp`. -/
theorem betaDecomp_alphaTwinCount_pos_inl {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} {c : Fin 2}
    (hφ : IsWeakDecompColoring (betaDecomp l₁ l₂) φ)
    (hc : 0 < betaTwinCount (φ ∘ Sum.inl) c) (hnr : ¬ IsBetaFree (φ ∘ Sum.inr)) :
    0 < alphaTwinCount (φ ∘ Sum.inl) c := by
  rw [betaTwinCount_eq_pairTwinCount] at hc; rw [isBetaFree_iff_isPairFree] at hnr
  rw [alphaTwinCount_eq_pairTwinCount]
  exact pair_consequence_III_inl ((betaDecomp_weak_iff φ).mp hφ) hc hnr

/-- Right-part `β`-twin-pair propagation to `α`-twin-pairs under `betaDecomp`. -/
theorem betaDecomp_alphaTwinCount_pos_inr {l₁ l₂ : ℕ}
    {φ : LPoint l₁ ⊕ LPoint l₂ → Fin 2} {c : Fin 2}
    (hφ : IsWeakDecompColoring (betaDecomp l₁ l₂) φ)
    (hc : 0 < betaTwinCount (φ ∘ Sum.inr) c) (hnl : ¬ IsBetaFree (φ ∘ Sum.inl)) :
    0 < alphaTwinCount (φ ∘ Sum.inr) c := by
  rw [betaTwinCount_eq_pairTwinCount] at hc; rw [isBetaFree_iff_isPairFree] at hnl
  rw [alphaTwinCount_eq_pairTwinCount]
  exact pair_consequence_III_inr ((betaDecomp_weak_iff φ).mp hφ) hc hnl

end GammaAndConsequences

section Figures

private def bgToMgEmb {h : ℕ} (ls : Fin h → ℕ) {i j : Fin h} (hij : i ≠ j) :
    BG (ls i) (ls j) ↪g MG ls where
  toFun := Sum.elim (fun x ↦ ⟨i, x⟩) (fun y ↦ ⟨j, y⟩)
  inj' := by
    intro a b hab
    rcases a with x | y <;> rcases b with x' | y'
    · simp only [Sum.elim_inl, Sigma.mk.injEq, heq_eq_eq, true_and] at hab; rw [hab]
    · simp only [Sum.elim_inl, Sum.elim_inr, Sigma.mk.injEq] at hab; exact absurd hab.1 hij
    · simp only [Sum.elim_inr, Sum.elim_inl, Sigma.mk.injEq] at hab; exact absurd hab.1.symm hij
    · simp only [Sum.elim_inr, Sigma.mk.injEq, heq_eq_eq, true_and] at hab; rw [hab]
  map_rel_iff' := by
    intro a b
    change (MG ls).Adj (Sum.elim (fun x ↦ ⟨i, x⟩) (fun y ↦ ⟨j, y⟩) a)
      (Sum.elim (fun x ↦ ⟨i, x⟩) (fun y ↦ ⟨j, y⟩) b) ↔ (BG (ls i) (ls j)).Adj a b
    rcases a with x | y <;> rcases b with x' | y'
    · simp
    · simp [hij]
    · simp [hij.symm]
    · simp

/-- A `4`-cycle decomposition of `K_{4,4,4,4}` (`MG (fun _ : Fin 4 ↦ 1)`) obtained by placing
`alphaDecomp 1 1` on each ordered pair of parts. -/
def fig1Decomp :
    {p : Fin 4 × Fin 4 // p.1 < p.2} × ((Fin 1 × Fin 2) × (Fin 1 × Fin 2)) →
      (MG (fun _ : Fin 4 ↦ 1)).Subgraph :=
  fun ⟨p, q⟩ ↦ (alphaDecomp 1 1 q).map (bgToMgEmb (fun _ : Fin 4 ↦ 1) p.2.ne).toHom

private lemma spanningCoe_map_emb {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ↪g G') (K : G.Subgraph) :
    (K.map f.toHom).spanningCoe = K.spanningCoe.map f.toEmbedding := by
  ext x y
  have lhs : (K.map f.toHom).spanningCoe.Adj x y ↔ ∃ a b, K.Adj a b ∧ f a = x ∧ f b = y :=
    Iff.rfl
  rw [lhs, K.spanningCoe.map_adj f.toEmbedding x y]; rfl

private lemma mem_fig1_part {p : {p : Fin 4 × Fin 4 // p.1 < p.2}}
    {q : (Fin 1 × Fin 2) × (Fin 1 × Fin 2)} {u v : Σ _ : Fin 4, LPoint 1}
    (huv : (fig1Decomp (p, q)).spanningCoe.Adj u v) :
    (u.1 = p.1.1 ∧ v.1 = p.1.2) ∨ (u.1 = p.1.2 ∧ v.1 = p.1.1) := by
  have hadj : (fig1Decomp (p, q)).Adj u v := huv
  rcases hadj with ⟨a, b, hab, rfl, rfl⟩
  have hbg : (BG 1 1).Adj a b := Subgraph.adj_sub _ hab
  rcases a with x | y <;> rcases b with x' | y'
  · simp at hbg
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · simp at hbg

/-- `fig1Decomp` is a `4`-cycle decomposition of `K_{4,4,4,4}` (`MG (fun _ : Fin 4 ↦ 1)`). -/
theorem isHDecomposition_fig1Decomp :
    (MG (fun _ : Fin 4 ↦ 1)).IsHDecomposition (cycleGraph 4) fig1Decomp := by
  have hbg := isHDecomposition_alphaDecomp 1 1
  rw [isHDecomposition_iff]
  refine ⟨fun ⟨p, q⟩ ↦ ?_, fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ hne ↦ ?_,
    le_antisymm (iSup_le fun x ↦ (fig1Decomp x).spanningCoe_le) fun u v huv ↦ ?_⟩
  · obtain ⟨ei⟩ := hbg.iso q
    exact ⟨((bgToMgEmb (fun _ : Fin 4 ↦ 1) p.2.ne).toCopy.isoSubgraphMap
      (alphaDecomp 1 1 q)).symm.trans ei⟩
  · dsimp only; rw [SimpleGraph.disjoint_left]
    intro u v hu1 hv2
    by_cases hp : p₁ = p₂
    · subst hp
      have hq : q₁ ≠ q₂ := fun hq ↦ hne (by rw [hq])
      let f := bgToMgEmb (fun _ : Fin 4 ↦ 1) p₁.2.ne
      change ((alphaDecomp 1 1 q₁).map f.toHom).spanningCoe.Adj u v at hu1
      change ((alphaDecomp 1 1 q₂).map f.toHom).spanningCoe.Adj u v at hv2
      rw [spanningCoe_map_emb, SimpleGraph.map_adj] at hu1 hv2
      rcases hu1 with ⟨a₁, b₁, h₁, rfl, rfl⟩
      rcases hv2 with ⟨a₂, b₂, h₂, ha, hb⟩
      have ha' := f.injective ha; have hb' := f.injective hb
      subst ha'; subst hb'
      exact SimpleGraph.disjoint_left.mp (hbg.pairwise_disjoint hq) a₂ b₂ h₁ h₂
    · rcases mem_fig1_part hu1 with ⟨hu1', hv1'⟩ | ⟨hu1', hv1'⟩ <;>
      rcases mem_fig1_part hv2 with ⟨hu2', hv2'⟩ | ⟨hu2', hv2'⟩
      · exact hp (Subtype.ext (Prod.ext (hu1'.symm.trans hu2') (hv1'.symm.trans hv2')))
      · exact absurd (hu1'.symm.trans hu2' ▸ hv1'.symm.trans hv2' ▸ p₁.2) (lt_asymm p₂.2)
      · exact absurd (hu2'.symm.trans hu1' ▸ hv2'.symm.trans hv1' ▸ p₂.2) (lt_asymm p₁.2)
      · exact hp (Subtype.ext (Prod.ext (hv1'.symm.trans hv2') (hu1'.symm.trans hu2')))
  · rw [iSup_adj]; rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
    rcases lt_or_gt_of_ne (huv : i ≠ j) with hlt | hlt
    · let p : {p : Fin 4 × Fin 4 // p.1 < p.2} := ⟨(i, j), hlt⟩
      obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [hbg.iSup_eq]; simp :
        (⨆ q, (alphaDecomp 1 1 q).spanningCoe).Adj (.inl x) (.inr y))
      refine ⟨(p, q), ?_⟩
      change ((alphaDecomp 1 1 q).map
        (bgToMgEmb (fun _ : Fin 4 ↦ 1) p.2.ne).toHom).spanningCoe.Adj ⟨i, x⟩ ⟨j, y⟩
      rw [spanningCoe_map_emb, SimpleGraph.map_adj]; exact ⟨.inl x, .inr y, hq, rfl, rfl⟩
    · let p : {p : Fin 4 × Fin 4 // p.1 < p.2} := ⟨(j, i), hlt⟩
      obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [hbg.iSup_eq]; simp :
        (⨆ q, (alphaDecomp 1 1 q).spanningCoe).Adj (.inr x) (.inl y))
      refine ⟨(p, q), ?_⟩
      change ((alphaDecomp 1 1 q).map
        (bgToMgEmb (fun _ : Fin 4 ↦ 1) p.2.ne).toHom).spanningCoe.Adj ⟨i, x⟩ ⟨j, y⟩
      rw [spanningCoe_map_emb, SimpleGraph.map_adj]; exact ⟨.inr x, .inl y, hq, rfl, rfl⟩

/-- An alt-colouring (not super-alt) of `K_{4,4,4,4}` (`MG (fun _ : Fin 4 ↦ 1)`). -/
def fig1AltColoring : (Σ _ : Fin 4, LPoint 1) → Fin 2 :=
  fun ⟨i, x⟩ ↦ if i = 2 then flip2 x.trd else x.trd

/-- A super-alt-colouring of `K_{4,4,4,4}` (`MG (fun _ : Fin 4 ↦ 1)`). -/
def fig1SuperAltColoring : (Σ _ : Fin 4, LPoint 1) → Fin 2 :=
  fun ⟨_, x⟩ ↦ flip2 x.trd

private lemma isWeakDecompColoring_fig1_of_alt {φ : (Σ _ : Fin 4, LPoint 1) → Fin 2}
    (halt : ∀ (i : Fin 4) (x y : LPoint 1), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩) :
    IsWeakDecompColoring fig1Decomp φ := by
  rw [isWeakDecompColoring_iff]
  rintro ⟨p, ⟨⟨i₁, j₁⟩, q₂⟩⟩
  let f := bgToMgEmb (fun _ : Fin 4 ↦ 1) p.2.ne
  have hal : IsAlphaFree (fun x ↦ φ ⟨p.1.1, x⟩) :=
    ((lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree _).mp (halt p.1.1)).1
  have hmem : ∀ a : LPoint 1,
      .inl a ∈ (alphaDecomp 1 1 ((i₁, j₁), q₂)).verts →
      f (.inl a) ∈ (fig1Decomp (p, ((i₁, j₁), q₂))).verts := fun a ha ↦ ⟨.inl a, ha, rfl⟩
  have ha_def := alphaDecomp_def 1 1 ((i₁, j₁), q₂)
  refine ⟨⟨p.1.1, ⟨i₁, j₁, 0⟩⟩, ?_, ⟨p.1.1, ⟨i₁, j₁, 1⟩⟩, ?_,
    (isAlphaFree_iff.mp hal) i₁ j₁⟩
  · apply hmem; rw [ha_def, mem_verts_bipartitePairFourCycleDecomp]; dsimp only
    left; rw [LPoint.alphaEquiv_apply]
  · apply hmem; rw [ha_def, mem_verts_bipartitePairFourCycleDecomp]; dsimp only
    right; left; rw [LPoint.alphaEquiv_apply]

/-- `fig1AltColoring` is an alt-colouring of `fig1Decomp` that is not super-alt. -/
theorem isAltColoring_fig1AltColoring :
    IsAltColoring fig1Decomp fig1AltColoring ∧
      ¬ IsSuperAltColoring fig1Decomp fig1AltColoring := by
  have halt : ∀ (i : Fin 4) (x y : LPoint 1), x ⋖ y →
      fig1AltColoring ⟨i, x⟩ ≠ fig1AltColoring ⟨i, y⟩ := by
    intro i x y hxy
    rw [LPoint.covBy_iff] at hxy
    have hx := lpoint_trd_val x; have hy := lpoint_trd_val y
    have htrd : x.trd ≠ y.trd := fun h ↦ by have := congrArg Fin.val h; omega
    simp only [fig1AltColoring]; split_ifs
    · exact flip2_inj.ne htrd
    · exact htrd
  refine ⟨isAltColoring_iff.mpr ⟨isWeakDecompColoring_fig1_of_alt halt, halt⟩, fun hsuper ↦ ?_⟩
  have hbd := (isSuperAltColoring_iff.mp hsuper).2 1 (by decide : (1 : Fin 4).val + 1 < 4)
    ⟨0, 1, 1⟩ ⟨0, 0, 0⟩
  have hmax : IsMax (⟨0, 1, 1⟩ : LPoint 1) := fun y hy ↦ by
    rw [LPoint.le_iff] at hy ⊢; have hlt := (LPoint.equivFin 1 y).isLt
    have htop : (LPoint.equivFin 1 ⟨0, 1, 1⟩).val = 3 := by rw [LPoint.equivFin_apply]; decide
    change (LPoint.equivFin 1 y).val ≤ (LPoint.equivFin 1 ⟨0, 1, 1⟩).val; omega
  have hmin : IsMin (⟨0, 0, 0⟩ : LPoint 1) := fun y hy ↦ by
    rw [LPoint.le_iff] at hy ⊢
    have hbot : (LPoint.equivFin 1 ⟨0, 0, 0⟩).val = 0 := by rw [LPoint.equivFin_apply]; decide
    change (LPoint.equivFin 1 ⟨0, 0, 0⟩).val ≤ (LPoint.equivFin 1 y).val; omega
  exact hbd hmax hmin (by decide)

/-- `fig1SuperAltColoring` is a super-alt-colouring of `fig1Decomp`. -/
theorem isSuperAltColoring_fig1SuperAltColoring :
    IsSuperAltColoring fig1Decomp fig1SuperAltColoring := by
  have halt : ∀ (i : Fin 4) (x y : LPoint 1), x ⋖ y →
      fig1SuperAltColoring ⟨i, x⟩ ≠ fig1SuperAltColoring ⟨i, y⟩ := by
    intro i x y hxy; rw [LPoint.covBy_iff] at hxy
    have hx := lpoint_trd_val x; have hy := lpoint_trd_val y
    exact flip2_inj.ne fun h ↦ by have := congrArg Fin.val h; omega
  rw [isSuperAltColoring_iff]
  refine ⟨isAltColoring_iff.mpr ⟨isWeakDecompColoring_fig1_of_alt halt, halt⟩,
    fun i hi u v hu hv ↦ ?_⟩
  simp only [fig1SuperAltColoring]; rw [isMax_lpoint_trd hu, isMin_lpoint_trd hv]; decide

/-- `K_{4,4,4,4}` has a `4`-cycle decomposition admitting both an alt-colouring that is not
super-alt and a super-alt-colouring. -/
theorem exists_fig1_alt_and_superAlt :
    ∃ D : {p : Fin 4 × Fin 4 // p.1 < p.2} × ((Fin 1 × Fin 2) × (Fin 1 × Fin 2)) →
        (MG (fun _ : Fin 4 ↦ 1)).Subgraph,
      (MG (fun _ : Fin 4 ↦ 1)).IsHDecomposition (cycleGraph 4) D ∧
      (∃ φ : (Σ _ : Fin 4, LPoint 1) → Fin 2,
        IsAltColoring D φ ∧ ¬ IsSuperAltColoring D φ) ∧
      (∃ ψ : (Σ _ : Fin 4, LPoint 1) → Fin 2, IsSuperAltColoring D ψ) :=
  ⟨fig1Decomp, isHDecomposition_fig1Decomp,
   ⟨fig1AltColoring, isAltColoring_fig1AltColoring⟩,
   ⟨fig1SuperAltColoring, isSuperAltColoring_fig1SuperAltColoring⟩⟩

private def fig2Fun : Fin 3 → Fin 4 → (Σ _ : Fin 3, Fin 2)
  | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨2, 1⟩ | 0, 2 => ⟨1, 1⟩ | 0, 3 => ⟨2, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨0, 1⟩ | 1, 2 => ⟨1, 1⟩ | 1, 3 => ⟨0, 0⟩
  | 2, 0 => ⟨0, 0⟩ | 2, 1 => ⟨2, 1⟩ | 2, 2 => ⟨0, 1⟩ | 2, 3 => ⟨2, 0⟩

private def fig2Copy (k : Fin 3) :
    Copy (cycleGraph 4) (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 2)) where
  toHom :=
    { toFun := fig2Fun k
      map_rel' := fun {x y} hxy ↦ by
        fin_cases k <;> fin_cases x <;> fin_cases y <;> revert hxy <;> decide }
  injective' := fun {x y} hxy ↦ by
    fin_cases k <;> fin_cases x <;> fin_cases y <;> simp_all [fig2Fun]

/-- Explicit `3`-cycle `4`-cycle decomposition of `K_{2,2,2}`. -/
def fig2Decomp : Fin 3 → (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 2)).Subgraph :=
  fun k ↦ (fig2Copy k).toSubgraph

private lemma mem_verts_fig2Decomp (k : Fin 3) (v : Σ _ : Fin 3, Fin 2) :
    v ∈ (fig2Decomp k).verts ↔ ∃ x : Fin 4, fig2Fun k x = v := by
  change v ∈ (fig2Copy k).toSubgraph.verts ↔ _
  exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, trivial, hx⟩⟩

/-- `fig2Decomp` is a `4`-cycle decomposition of `K_{2,2,2}`. -/
theorem isHDecomposition_fig2Decomp :
    (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 2)).IsHDecomposition
      (cycleGraph 4) fig2Decomp := by
  refine IsHDecomposition.of_copy fig2Copy (fun k₁ k₂ hne ↦ ?_) (fun u v huv ↦ ?_)
  · dsimp only; rw [SimpleGraph.disjoint_left]; intro u v h₁ h₂
    rw [(cycleGraph 4).map_adj] at h₁ h₂
    rcases h₁ with ⟨x₁, y₁, hx₁, rfl, rfl⟩; rcases h₂ with ⟨x₂, y₂, hx₂, ha, hb⟩
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne |
      (fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
        revert hx₁ hx₂ ha hb <;> decide)
  · rcases u with ⟨i, a⟩; rcases v with ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl huv |
      (fin_cases a <;> fin_cases b <;>
        first
        | exact ⟨0, ((cycleGraph 4).map_adj _ _ _).mpr (by decide)⟩
        | exact ⟨1, ((cycleGraph 4).map_adj _ _ _).mpr (by decide)⟩
        | exact ⟨2, ((cycleGraph 4).map_adj _ _ _).mpr (by decide)⟩)

/-- `fig2Decomp` on `K_{2,2,2}` is exclusively partially alt-colourable. -/
theorem isExclusivelyPartiallyAltColorable_fig2Decomp :
    IsExclusivelyPartiallyAltColorable fig2Decomp := by
  rw [isExclusivelyPartiallyAltColorable_iff]
  intro φ hφ; rw [isPartiallyAltColoring_iff]; refine ⟨hφ, ?_⟩
  by_contra hnone; push Not at hnone
  have hmono : ∀ i : Fin 3, φ ⟨i, 0⟩ = φ ⟨i, 1⟩ := fun i ↦ by
    obtain ⟨x, y, hxy, hne⟩ := hnone i (by decide : 2 ≤ Fintype.card (Fin 2))
    fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | exact hne
  have hcontra : ∀ (k i₁ i₂ : Fin 3),
      (∀ x : Fin 4, (fig2Fun k x).1 = i₁ ∨ (fig2Fun k x).1 = i₂) →
      φ ⟨i₁, 0⟩ = φ ⟨i₂, 0⟩ → False := by
    intro k i₁ i₂ hmem heq
    obtain ⟨u, hu, v, hv, huv⟩ := (isWeakDecompColoring_iff.mp hφ) k
    rw [mem_verts_fig2Decomp] at hu hv
    rcases hu with ⟨x, rfl⟩; rcases hv with ⟨y, rfl⟩
    have hval : ∀ z : Fin 4, φ (fig2Fun k z) = φ ⟨i₁, 0⟩ := fun z ↦ by
      rcases hfz : fig2Fun k z with ⟨a, b⟩
      have ha : a = i₁ ∨ a = i₂ := by simpa [hfz] using hmem z
      rcases fin2_eq_or_eq b with rfl | rfl
      · rcases ha with rfl | rfl <;> [rfl; exact heq.symm]
      · rw [← hmono a]; rcases ha with rfl | rfl <;> [rfl; exact heq.symm]
    exact huv ((hval x).trans (hval y).symm)
  rcases fin2_eq_or_eq (φ ⟨0, 0⟩) with h0 | h0 <;>
    rcases fin2_eq_or_eq (φ ⟨1, 0⟩) with h1 | h1 <;>
    rcases fin2_eq_or_eq (φ ⟨2, 0⟩) with h2 | h2
  · exact hcontra 1 0 1 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h0.trans h1.symm)
  · exact hcontra 1 0 1 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h0.trans h1.symm)
  · exact hcontra 2 0 2 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h0.trans h2.symm)
  · exact hcontra 0 1 2 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h1.trans h2.symm)
  · exact hcontra 0 1 2 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h1.trans h2.symm)
  · exact hcontra 2 0 2 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h0.trans h2.symm)
  · exact hcontra 1 0 1 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h0.trans h1.symm)
  · exact hcontra 1 0 1 (fun x ↦ by fin_cases x <;> simp [fig2Fun]) (h0.trans h1.symm)

/-- A partially alt (but not alt) `2`-colouring of `K_{2,2,2}`. -/
def fig2Coloring : (Σ _ : Fin 3, Fin 2) → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, 0⟩ => 1
  | ⟨1, 1⟩ => 0
  | ⟨2, _⟩ => 1

/-- `fig2Coloring` is a partially alt-colouring of `fig2Decomp` that is not an alt-colouring. -/
theorem isPartiallyAlt_and_not_alt_fig2Coloring :
    IsPartiallyAltColoring fig2Decomp fig2Coloring ∧ ¬ IsAltColoring fig2Decomp fig2Coloring := by
  have hweak : IsWeakDecompColoring fig2Decomp fig2Coloring := by
    rw [isWeakDecompColoring_iff]; intro k; fin_cases k
    · exact ⟨⟨1, 0⟩, (mem_verts_fig2Decomp 0 _).mpr ⟨0, rfl⟩,
        ⟨1, 1⟩, (mem_verts_fig2Decomp 0 _).mpr ⟨2, rfl⟩, by decide⟩
    · exact ⟨⟨1, 0⟩, (mem_verts_fig2Decomp 1 _).mpr ⟨0, rfl⟩,
        ⟨1, 1⟩, (mem_verts_fig2Decomp 1 _).mpr ⟨2, rfl⟩, by decide⟩
    · exact ⟨⟨0, 0⟩, (mem_verts_fig2Decomp 2 _).mpr ⟨0, rfl⟩,
        ⟨2, 1⟩, (mem_verts_fig2Decomp 2 _).mpr ⟨1, rfl⟩, by decide⟩
  refine ⟨isPartiallyAltColoring_iff.mpr ⟨hweak, 1, by decide, fun x y hxy ↦ ?_⟩, fun halt ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | decide
  · exact (isAltColoring_iff.mp halt).2 0 0 1 (by decide) (by decide)

/-- `fig2Decomp` on `K_{2,2,2}` is not exclusively alt-colourable. -/
theorem not_isExclusivelyAltColorable_fig2Decomp :
    ¬ IsExclusivelyAltColorable fig2Decomp := by
  intro h
  have hp := isPartiallyAlt_and_not_alt_fig2Coloring
  exact hp.2 ((isExclusivelyAltColorable_iff.mp h).2 fig2Coloring
    (isPartiallyAltColoring_iff.mp hp.1).1)

end Figures

end Papers.arxiv_2605_14804
