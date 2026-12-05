module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.StraightLineArrangements
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Perturbation Helpers for Block-Colored Straight-Line Arrangements

This module isolates the Vandermonde slope-intercept perturbation (`exists_perturbed_arrangement`)
used to turn possibly parallel or concurrent 2D Gale-dual slope-intercept data into a simple
non-parallel `BlockStraightLineArrangement r b` while preserving all crossing-order inequalities,
supporting **Theorem 1 (Part 2)** of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Source correspondence

* Section 2, line 144:
  `PerturbedLineData`, `exists_perturbed_arrangement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

lemma exists_sort_strictMono {n : ℕ} {m g : Fin n → ℝ}
    (hinj : ∀ i j : Fin n, m i = m j → g i = g j → i = j) :
    ∃ π : Equiv.Perm (Fin n),
      ∀ i j : Fin n, i < j →
        m (π i) < m (π j) ∨ (m (π i) = m (π j) ∧ g (π i) < g (π j)) := by
  let lex : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex (m i, g i)
  refine ⟨Tuple.sort lex, fun i j hij ↦ ?_⟩
  have hne : lex (Tuple.sort lex i) ≠ lex (Tuple.sort lex j) := fun hEq ↦ by
    have h1 := congrArg Prod.fst (ofLex.injective.eq_iff.mpr hEq)
    have h2 := congrArg Prod.snd (ofLex.injective.eq_iff.mpr hEq)
    exact hij.ne ((Tuple.sort lex).injective (hinj _ _ h1 h2))
  have hle : lex (Tuple.sort lex i) ≤ lex (Tuple.sort lex j) :=
    Tuple.monotone_sort lex hij.le
  rcases Prod.Lex.lt_iff.mp (lt_of_le_of_ne hle hne) with hlt | ⟨heq, hlt⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hlt⟩

private lemma quad_pert_ne_zero_on_small {a₀ a₁ a₂ : ℝ} (hpos : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ 0 < a₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → a₀ + a₁ * ε + a₂ * ε ^ 2 ≠ 0 := by
  by_cases ha₀ : a₀ ≠ 0
  · refine ⟨min 1 (|a₀| / (2 * (|a₁| + |a₂| + 1))), by positivity, fun ε hε0 hεle heq ↦ ?_⟩
    have hden : 0 < 2 * (|a₁| + |a₂| + 1) := by positivity
    have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
    have hεsq : ε ^ 2 ≤ ε := by nlinarith
    have h1 : |a₁ * ε| ≤ |a₁| * ε := by rw [abs_mul, abs_of_pos hε0]
    have h2 : |a₂ * ε ^ 2| ≤ |a₂| * ε := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hε0)]
      exact mul_le_mul_of_nonneg_left hεsq (abs_nonneg a₂)
    have hsum : ε * (2 * (|a₁| + |a₂| + 1)) ≤ |a₀| :=
      (le_div_iff₀ hden).mp (hεle.trans (min_le_right _ _))
    have hstrict : (|a₁| + |a₂|) * ε < |a₀| := by nlinarith
    have habs : |a₁ * ε + a₂ * ε ^ 2| ≤ (|a₁| + |a₂|) * ε :=
      (abs_add_le _ _).trans (by linarith)
    have htri : |a₀| ≤ |a₀ + (a₁ * ε + a₂ * ε ^ 2)| + |a₁ * ε + a₂ * ε ^ 2| := by
      simpa using abs_sub_le a₀ (-(a₁ * ε + a₂ * ε ^ 2)) 0
    have h0 : a₀ + (a₁ * ε + a₂ * ε ^ 2) = 0 := by linarith
    rw [h0, abs_zero, zero_add] at htri; linarith
  · push Not at ha₀; subst ha₀
    by_cases ha₁ : a₁ ≠ 0
    · refine ⟨|a₁| / (2 * (|a₂| + 1)), by positivity, fun ε hε0 hεle heq ↦ ?_⟩
      have hden : 0 < 2 * (|a₂| + 1) := by positivity
      have hfac : a₁ + a₂ * ε = 0 :=
        (mul_eq_zero.mp (by linarith : ε * (a₁ + a₂ * ε) = 0)).resolve_left hε0.ne'
      have hle : ε * (2 * (|a₂| + 1)) ≤ |a₁| := (le_div_iff₀ hden).mp hεle
      have h2 : |a₁| = |a₂| * ε := by
        have : a₁ = -(a₂ * ε) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos hε0]
      nlinarith [abs_nonneg a₂]
    · push Not at ha₁; subst ha₁
      have ha₂ : 0 < a₂ :=
        hpos.elim (fun h ↦ False.elim (h rfl)) (fun h ↦ h.elim (fun h ↦ False.elim (h rfl)) id)
      exact ⟨1, one_pos, fun ε hε0 _ heq ↦ by
        have : 0 < 0 + 0 * ε + a₂ * ε ^ 2 := by positivity
        linarith⟩

/-- Pre-perturbation slope-intercept data for `r` red lines and `b` blue lines ordered so slopes
satisfy `mR p < mB q` and each color block is sorted lexicographically by `(slope, intercept)`. -/
structure PerturbedLineData (r b : ℕ) where
  /-- At least one red line. -/
  hr : 1 ≤ r
  /-- At least one blue line. -/
  hb : 1 ≤ b
  /-- Red slopes. -/
  mR : Fin r → ℝ
  /-- Red intercepts. -/
  gR : Fin r → ℝ
  /-- Blue slopes. -/
  mB : Fin b → ℝ
  /-- Blue intercepts. -/
  gB : Fin b → ℝ
  /-- Permutation sorting red lines by `(mR, gR)`. -/
  πR : Equiv.Perm (Fin r)
  /-- Permutation sorting blue lines by `(mB, gB)`. -/
  πB : Equiv.Perm (Fin b)
  /-- Every red slope is strictly less than every blue slope. -/
  hm_lt : ∀ p q, mR p < mB q
  /-- Red lines are strictly increasing lexicographically under `πR`. -/
  hπR : ∀ i j : Fin r, i < j →
    mR (πR i) < mR (πR j) ∨ (mR (πR i) = mR (πR j) ∧ gR (πR i) < gR (πR j))
  /-- Blue lines are strictly increasing lexicographically under `πB`. -/
  hπB : ∀ i j : Fin b, i < j →
    mB (πB i) < mB (πB j) ∨ (mB (πB i) = mB (πB j) ∧ gB (πB i) < gB (πB j))

/-- Sorted slope vector of length `r + b` before perturbation. -/
def PerturbedLineData.m0 {r b : ℕ} (D : PerturbedLineData r b) : Fin (r + b) → ℝ :=
  Fin.addCases (fun p ↦ D.mR (D.πR p)) (fun q ↦ D.mB (D.πB q))

/-- Sorted intercept vector of length `r + b` before perturbation. -/
def PerturbedLineData.g0 {r b : ℕ} (D : PerturbedLineData r b) : Fin (r + b) → ℝ :=
  Fin.addCases (fun p ↦ D.gR (D.πR p)) (fun q ↦ D.gB (D.πB q))

lemma PerturbedLineData.m0_castAdd {r b : ℕ} (D : PerturbedLineData r b) (p : Fin r) :
    D.m0 (Fin.castAdd b p) = D.mR (D.πR p) := Fin.addCases_left p

lemma PerturbedLineData.m0_natAdd {r b : ℕ} (D : PerturbedLineData r b) (q : Fin b) :
    D.m0 (Fin.natAdd r q) = D.mB (D.πB q) := Fin.addCases_right q

lemma PerturbedLineData.g0_castAdd {r b : ℕ} (D : PerturbedLineData r b) (p : Fin r) :
    D.g0 (Fin.castAdd b p) = D.gR (D.πR p) := Fin.addCases_left p

lemma PerturbedLineData.g0_natAdd {r b : ℕ} (D : PerturbedLineData r b) (q : Fin b) :
    D.g0 (Fin.natAdd r q) = D.gB (D.πB q) := Fin.addCases_right q

private lemma PerturbedLineData.hm0_mono {r b : ℕ} (D : PerturbedLineData r b)
    (i j : Fin (r + b)) (hij : i < j) :
    D.m0 i < D.m0 j ∨ (D.m0 i = D.m0 j ∧ D.g0 i < D.g0 j) := by
  cases i using Fin.addCases with
  | left p₁ =>
    cases j using Fin.addCases with
    | left p₂ =>
      rw [D.m0_castAdd, D.m0_castAdd, D.g0_castAdd, D.g0_castAdd]
      exact D.hπR p₁ p₂ (Fin.mk_lt_mk.mp hij)
    | right q₂ =>
      rw [D.m0_castAdd, D.m0_natAdd]
      exact Or.inl (D.hm_lt (D.πR p₁) (D.πB q₂))
  | right q₁ =>
    cases j using Fin.addCases with
    | left p₂ =>
      have h1 : (Fin.natAdd r q₁).1 < (Fin.castAdd b p₂).1 := hij
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    | right q₂ =>
      rw [D.m0_natAdd, D.m0_natAdd, D.g0_natAdd, D.g0_natAdd]
      have hlt : q₁ < q₂ := Fin.mk_lt_mk.mp (by simpa [Fin.val_natAdd] using hij)
      exact D.hπB q₁ q₂ hlt

/-- Perturb `D : PerturbedLineData r b` along `(i + 1, (i + 1)^2)` for sufficiently small `ε > 0`
to obtain a simple non-parallel `BlockStraightLineArrangement r b` preserving all strict
crossing-$x$ inequalities. -/
theorem exists_perturbed_arrangement {r b : ℕ} (D : PerturbedLineData r b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : BlockStraightLineArrangement r b,
      (∀ (q : Fin b) (p : Fin r),
        L.crossX ⟨(D.πR.symm p).1, by have := (D.πR.symm p).2; omega⟩
          ⟨r + (D.πB.symm q).1, by have := (D.πB.symm q).2; omega⟩ =
          ((D.gR p + ε * (((D.πR.symm p).1 : ℝ) + 1) ^ 2) -
            (D.gB q + ε * ((r + (D.πB.symm q).1 : ℝ) + 1) ^ 2)) /
          ((D.mB q + ε * ((r + (D.πB.symm q).1 : ℝ) + 1)) -
            (D.mR p + ε * (((D.πR.symm p).1 : ℝ) + 1)))) ∧
      (∀ ab₁ ab₂ : Fin b × Fin r,
        (D.gR ab₁.2 - D.gB ab₁.1) / (D.mB ab₁.1 - D.mR ab₁.2) <
          (D.gR ab₂.2 - D.gB ab₂.1) / (D.mB ab₂.1 - D.mR ab₂.2) →
        ((D.gR ab₁.2 + ε * (((D.πR.symm ab₁.2).1 : ℝ) + 1) ^ 2) -
          (D.gB ab₁.1 + ε * ((r + (D.πB.symm ab₁.1).1 : ℝ) + 1) ^ 2)) /
        ((D.mB ab₁.1 + ε * ((r + (D.πB.symm ab₁.1).1 : ℝ) + 1)) -
          (D.mR ab₁.2 + ε * (((D.πR.symm ab₁.2).1 : ℝ) + 1))) <
        ((D.gR ab₂.2 + ε * (((D.πR.symm ab₂.2).1 : ℝ) + 1) ^ 2) -
          (D.gB ab₂.1 + ε * ((r + (D.πB.symm ab₂.1).1 : ℝ) + 1) ^ 2)) /
        ((D.mB ab₂.1 + ε * ((r + (D.πB.symm ab₂.1).1 : ℝ) + 1)) -
          (D.mR ab₂.2 + ε * (((D.πR.symm ab₂.2).1 : ℝ) + 1)))) := by
  classical
  have hr0 := D.hr
  have hb0 := D.hb
  have hex_eps_triple : ∀ i j k : Fin (r + b), i < j → j < k →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        ((D.m0 j + ε * (j.1 + 1 : ℝ)) - (D.m0 i + ε * (i.1 + 1 : ℝ))) *
          ((D.g0 k + ε * (k.1 + 1 : ℝ) ^ 2) - (D.g0 i + ε * (i.1 + 1 : ℝ) ^ 2)) -
        ((D.m0 k + ε * (k.1 + 1 : ℝ)) - (D.m0 i + ε * (i.1 + 1 : ℝ))) *
          ((D.g0 j + ε * (j.1 + 1 : ℝ) ^ 2) - (D.g0 i + ε * (i.1 + 1 : ℝ) ^ 2)) ≠ 0 := by
    intro i j k hij hjk
    let D₀ := (D.m0 j - D.m0 i) * (D.g0 k - D.g0 i) - (D.m0 k - D.m0 i) * (D.g0 j - D.g0 i)
    let D₁ := (D.m0 j - D.m0 i) * ((k.1 + 1 : ℝ) ^ 2 - (i.1 + 1 : ℝ) ^ 2) +
      ((j.1 : ℝ) - i.1) * (D.g0 k - D.g0 i) -
      (D.m0 k - D.m0 i) * ((j.1 + 1 : ℝ) ^ 2 - (i.1 + 1 : ℝ) ^ 2) -
      ((k.1 : ℝ) - i.1) * (D.g0 j - D.g0 i)
    let D₂ := ((j.1 : ℝ) - i.1) * ((k.1 + 1 : ℝ) ^ 2 - (i.1 + 1 : ℝ) ^ 2) -
      ((k.1 : ℝ) - i.1) * ((j.1 + 1 : ℝ) ^ 2 - (i.1 + 1 : ℝ) ^ 2)
    have hD₂_pos : 0 < D₂ := by
      have hi1 : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr hij
      have hj1 : (j.1 : ℝ) < k.1 := Nat.cast_lt.mpr hjk
      have hid : D₂ = ((j.1 : ℝ) - i.1) * ((k.1 : ℝ) - i.1) * ((k.1 : ℝ) - j.1) := by
        dsimp [D₂]; ring
      rw [hid]
      exact mul_pos (mul_pos (sub_pos.mpr hi1) (sub_pos.mpr (hi1.trans hj1))) (sub_pos.mpr hj1)
    obtain ⟨δ, hδ0, hδ⟩ := quad_pert_ne_zero_on_small (a₀ := D₀) (a₁ := D₁) (a₂ := D₂)
      (Or.inr (Or.inr hD₂_pos))
    refine ⟨δ, hδ0, fun ε hε0 hεle heq ↦ hδ ε hε0 hεle ?_⟩
    have hid : D₀ + D₁ * ε + D₂ * ε ^ 2 =
        ((D.m0 j + ε * (j.1 + 1 : ℝ)) - (D.m0 i + ε * (i.1 + 1 : ℝ))) *
          ((D.g0 k + ε * (k.1 + 1 : ℝ) ^ 2) - (D.g0 i + ε * (i.1 + 1 : ℝ) ^ 2)) -
        ((D.m0 k + ε * (k.1 + 1 : ℝ)) - (D.m0 i + ε * (i.1 + 1 : ℝ))) *
          ((D.g0 j + ε * (j.1 + 1 : ℝ) ^ 2) - (D.g0 i + ε * (i.1 + 1 : ℝ) ^ 2)) := by
      dsimp [D₀, D₁, D₂]; ring
    linarith
  let δTriple (t : Fin (r + b) × Fin (r + b) × Fin (r + b)) : ℝ :=
    if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then (hex_eps_triple t.1 t.2.1 t.2.2 h.1 h.2).choose
    else 1
  have hδTriple_pos : ∀ t, 0 < δTriple t := fun t ↦ by
    dsimp [δTriple]; split_ifs with h
    · exact (hex_eps_triple t.1 t.2.1 t.2.2 h.1 h.2).choose_spec.1
    · exact one_pos
  have hm0_gap_pos : ∃ δ_m : ℝ, 0 < δ_m ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ_m →
      ∀ i j : Fin (r + b), i < j →
        D.m0 i + ε * (i.1 + 1 : ℝ) < D.m0 j + ε * (j.1 + 1 : ℝ) := by
    let δPair (ab : Fin (r + b) × Fin (r + b)) : ℝ :=
      if ab.1 < ab.2 ∧ D.m0 ab.1 < D.m0 ab.2 then
        (D.m0 ab.2 - D.m0 ab.1) / (2 * (r + b + 1 : ℝ))
      else 1
    have hδPair_pos : ∀ ab, 0 < δPair ab := fun ab ↦ by
      dsimp [δPair]; split_ifs with h
      · exact div_pos (sub_pos.mpr h.2) (by positivity)
      · exact one_pos
    have hne : (Finset.univ : Finset (Fin (r + b) × Fin (r + b))).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δPair, (Finset.lt_inf'_iff hne).mpr fun ab _ ↦ hδPair_pos ab,
      fun ε hε0 hεle i j hij ↦ ?_⟩
    rcases D.hm0_mono i j hij with hlt | ⟨heq, _⟩
    · have hle : ε ≤ δPair (i, j) := hεle.trans (Finset.inf'_le δPair (Finset.mem_univ (i, j)))
      have hd : δPair (i, j) = (D.m0 j - D.m0 i) / (2 * (r + b + 1 : ℝ)) := by
        dsimp [δPair]; simp [hij, hlt]
      rw [hd] at hle
      have hden : (0 : ℝ) < 2 * (r + b + 1 : ℝ) := by positivity
      have h1 : ε * (2 * (r + b + 1 : ℝ)) ≤ D.m0 j - D.m0 i := (le_div_iff₀ hden).mp hle
      have hi1 : (i.1 : ℝ) + 1 ≤ r + b := by
        have := i.2; exact_mod_cast Nat.succ_le_of_lt this
      have hj1 : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
      nlinarith
    · have hij' : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr hij
      nlinarith
  obtain ⟨δ_m, hδm_pos, hδm⟩ := hm0_gap_pos
  let X0 (q : Fin b) (p : Fin r) : ℝ := (D.gR p - D.gB q) / (D.mB q - D.mR p)
  let Xeps (ε : ℝ) (q : Fin b) (p : Fin r) : ℝ :=
    ((D.gR p + ε * (((D.πR.symm p).1 : ℝ) + 1) ^ 2) -
      (D.gB q + ε * ((r + (D.πB.symm q).1 : ℝ) + 1) ^ 2)) /
    ((D.mB q + ε * ((r + (D.πB.symm q).1 : ℝ) + 1)) -
      (D.mR p + ε * (((D.πR.symm p).1 : ℝ) + 1)))
  have hXeps_cont : ∀ q p, ContinuousAt (fun ε : ℝ ↦ Xeps ε q p) 0 := fun q p ↦ by
    have hden_ne : (D.mB q + 0 * ((r + (D.πB.symm q).1 : ℝ) + 1)) -
        (D.mR p + 0 * (((D.πR.symm p).1 : ℝ) + 1)) ≠ 0 := by
      simpa using (sub_pos.mpr (D.hm_lt p q)).ne'
    dsimp [Xeps]
    refine ContinuousAt.div ?_ ?_ hden_ne <;> fun_prop
  have hex_eps_X : ∀ (ab₁ ab₂ : Fin b × Fin r), X0 ab₁.1 ab₁.2 < X0 ab₂.1 ab₂.2 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        Xeps ε ab₁.1 ab₁.2 < Xeps ε ab₂.1 ab₂.2 := by
    intro ab₁ ab₂ hlt
    have hcont : ContinuousAt (fun ε : ℝ ↦ Xeps ε ab₂.1 ab₂.2 - Xeps ε ab₁.1 ab₁.2) 0 :=
      (hXeps_cont ab₂.1 ab₂.2).sub (hXeps_cont ab₁.1 ab₁.2)
    have hval0 : Xeps 0 ab₂.1 ab₂.2 - Xeps 0 ab₁.1 ab₁.2 = X0 ab₂.1 ab₂.2 - X0 ab₁.1 ab₁.2 := by
      simp [Xeps, X0]
    have hpos0 : 0 < Xeps 0 ab₂.1 ab₂.2 - Xeps 0 ab₁.1 ab₁.2 := by linarith
    obtain ⟨δ, hδ0, hball⟩ := Metric.continuousAt_iff.mp hcont
      (Xeps 0 ab₂.1 ab₂.2 - Xeps 0 ab₁.1 ab₁.2) hpos0
    refine ⟨δ / 2, by positivity, fun ε hε0 hεle ↦ ?_⟩
    have hdist : dist ε 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; linarith
    have hlt_abs := hball hdist
    rw [Real.dist_eq, abs_lt] at hlt_abs
    linarith
  let δX (pair : (Fin b × Fin r) × (Fin b × Fin r)) : ℝ :=
    if h : X0 pair.1.1 pair.1.2 < X0 pair.2.1 pair.2.2 then
      (hex_eps_X pair.1 pair.2 h).choose
    else 1
  have hδX_pos : ∀ pair, 0 < δX pair := fun pair ↦ by
    dsimp [δX]; split_ifs with h
    · exact (hex_eps_X pair.1 pair.2 h).choose_spec.1
    · exact one_pos
  have hneT : (Finset.univ : Finset (Fin (r + b) × Fin (r + b) × Fin (r + b))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have hneX : (Finset.univ : Finset ((Fin b × Fin r) × (Fin b × Fin r))).Nonempty :=
    ⟨((⟨0, hb0⟩, ⟨0, hr0⟩), (⟨0, hb0⟩, ⟨0, hr0⟩)), Finset.mem_univ _⟩
  let ε : ℝ := min δ_m (min (Finset.univ.inf' hneT δTriple) (Finset.univ.inf' hneX δX))
  have hε_pos : 0 < ε := lt_min hδm_pos (lt_min
    ((Finset.lt_inf'_iff hneT).mpr fun t _ ↦ hδTriple_pos t)
    ((Finset.lt_inf'_iff hneX).mpr fun p _ ↦ hδX_pos p))
  have hε_le_m : ε ≤ δ_m := min_le_left _ _
  have hε_le_T : ∀ (i j k : Fin (r + b)) (hij : i < j) (hjk : j < k),
      ε ≤ (hex_eps_triple i j k hij hjk).choose := fun i j k hij hjk ↦ by
    have h1 : ε ≤ δTriple (i, j, k) := (min_le_right _ _).trans <|
      (min_le_left _ _).trans (Finset.inf'_le δTriple (Finset.mem_univ (i, j, k)))
    simpa [δTriple, hij, hjk] using h1
  have hε_le_X : ∀ ab₁ ab₂ : Fin b × Fin r, (h : X0 ab₁.1 ab₁.2 < X0 ab₂.1 ab₂.2) →
      ε ≤ (hex_eps_X ab₁ ab₂ h).choose := fun ab₁ ab₂ h ↦ by
    have h1 : ε ≤ δX (ab₁, ab₂) := (min_le_right _ _).trans <|
      (min_le_right _ _).trans (Finset.inf'_le δX (Finset.mem_univ (ab₁, ab₂)))
    simpa [δX, h] using h1
  let m' : Fin (r + b) → ℝ := fun i ↦ D.m0 i + ε * (i.1 + 1 : ℝ)
  let g' : Fin (r + b) → ℝ := fun i ↦ D.g0 i + ε * (i.1 + 1 : ℝ) ^ 2
  let L : BlockStraightLineArrangement r b :=
    { hr := D.hr
      hb := D.hb
      lines := fun k ↦ affineLineOfSlope (m' k) (g' k)
      nonzero := (HyperplaneArrangement.isNonzeroAffine_def _).mpr fun k ↦
        affineLineOfSlope_ne_zero _ _
      frame := LinearEquiv.refl ℝ (Fin 2 → ℝ)
      slope := m'
      intercept := g'
      scale := fun _ ↦ 1
      scale_pos := fun _ ↦ one_pos
      lines_eq := fun i x ↦ by simp [affineLineOfSlope_eval]
      slope_strictMono := fun i j hij ↦ hδm ε hε_pos hε_le_m i j hij
      noThreeConcurrent := fun i j k hij hjk ⟨x, hxi, hxj, hxk⟩ ↦ by
        simp only [affineLineOfSlope_eval] at hxi hxj hxk
        have hdet :
            (m' j - m' i) * (g' k - g' i) - (m' k - m' i) * (g' j - g' i) = 0 := by
          linear_combination (m' j - m' i) * (hxk - hxi) - (m' k - m' i) * (hxj - hxi)
        exact (hex_eps_triple i j k hij hjk).choose_spec.2 ε hε_pos
          (hε_le_T i j k hij hjk) hdet }
  refine ⟨ε, hε_pos, L, fun q p ↦ ?_, fun ab₁ ab₂ h ↦
    (hex_eps_X ab₁ ab₂ h).choose_spec.2 ε hε_pos (hε_le_X ab₁ ab₂ h)⟩
  rw [BlockStraightLineArrangement.crossX_def]
  have hleft : (⟨(D.πR.symm p).1, by have := (D.πR.symm p).2; omega⟩ : Fin (r + b)) =
      Fin.castAdd b (D.πR.symm p) := Fin.ext rfl
  have hright : (⟨r + (D.πB.symm q).1, by have := (D.πB.symm q).2; omega⟩ : Fin (r + b)) =
      Fin.natAdd r (D.πB.symm q) := Fin.ext rfl
  change (g' ⟨(D.πR.symm p).1, _⟩ - g' ⟨r + (D.πB.symm q).1, _⟩) /
    (m' ⟨r + (D.πB.symm q).1, _⟩ - m' ⟨(D.πR.symm p).1, _⟩) = _
  rw [hleft, hright]
  dsimp [m', g']
  rw [D.m0_castAdd, D.m0_natAdd, D.g0_castAdd, D.g0_natAdd, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  push_cast
  ring_nf

end Papers.arxiv_2604_04097
