module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Risto Korhonen, Chengliang Tan, "n-th Tropical Nevanlinna Theory", arXiv:2602.03500,
https://arxiv.org/abs/2602.03500. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_03500.PiecewisePoly

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Foundations of $n$-th Tropical Nevanlinna Theory

Local polynomial representations, multiplicity jumps `\tau_f^{(j)}` and `\omega_f^{(j)}`, matrix
multiplicity identities, tropical entire functions, and nowhere-vanishing entire functions for
Section 2 of *n-th Tropical Nevanlinna Theory* (`arXiv:2602.03500`), re-exporting
`Papers.arxiv_2602_03500.PiecewisePoly`.

## Main declarations

* `Papers.arxiv_2602_03500.rightPoly`, `Papers.arxiv_2602_03500.leftPoly`,
  `Papers.arxiv_2602_03500.HasExactTropDegree`,
  `Papers.arxiv_2602_03500.finite_rightPoly_ne_leftPoly`:
  local right/left polynomials, algebraic closure, `HasDerivWithinAt`, exact tropical degree,
  and locally finite singularity set.
* `Papers.arxiv_2602_03500.polyDerivJump`, `Papers.arxiv_2602_03500.tropJump`,
  `Papers.arxiv_2602_03500.tropJump_fin_eq_mulVec`,
  `Papers.arxiv_2602_03500.finite_tropJump_ne_zero`:
  multiplicity jumps `\tau_f^{(j)}` and `\omega_f^{(j)}` (Eq. `2a2`, `2a3`), linearity, symmetry,
  shift invariance, and locally finite support.
* `Papers.arxiv_2602_03500.IsTropicalEntire`,
  `Papers.arxiv_2602_03500.IsTropicalNowhereVanishingEntire`:
  tropical entire functions (closed under `+`, nonneg `smul`, and `max` for `n = 1`) and
  nowhere-vanishing tropical entire functions.

## Source correspondence

* Section 2 of `tropical_tan.tex`
  (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Local Right and Left Polynomials -/

private lemma poly_eq_of_eqOn_Icc {P Q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hP : Set.EqOn P.eval Q.eval (Set.Icc a b)) : P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q ((Set.Icc_infinite hab).mono hP)

/-- Unique polynomial agreeing with `f` on `[x, x + δ]` for some `δ > 0`, or `0` if none. -/
def rightPoly (f : ℝ → ℝ) (x : ℝ) : ℝ[X] := by
  classical
  exact if h : ∃ δ > 0, ∃ P : ℝ[X], Set.EqOn f P.eval (Set.Icc x (x + δ)) then
    h.choose_spec.2.choose else 0

theorem rightPoly_def (f : ℝ → ℝ) (x : ℝ) :
    rightPoly f x = by
      classical
      exact if h : ∃ δ > 0, ∃ P : ℝ[X], Set.EqOn f P.eval (Set.Icc x (x + δ)) then
        h.choose_spec.2.choose else 0 := rfl

theorem rightPoly_eq_of_eqOn {f : ℝ → ℝ} {x δ : ℝ} {P : ℝ[X]} (hδ : 0 < δ)
    (hEq : Set.EqOn f P.eval (Set.Icc x (x + δ))) : rightPoly f x = P := by
  classical
  have hex : ∃ δ' > 0, ∃ Q : ℝ[X], Set.EqOn f Q.eval (Set.Icc x (x + δ')) := ⟨δ, hδ, P, hEq⟩
  rw [rightPoly_def, dite_eq_left hex]
  refine poly_eq_of_eqOn_Icc (lt_add_of_pos_right x (lt_min hex.choose_spec.1 hδ)) fun t ht ↦ ?_
  rw [← hex.choose_spec.2.choose_spec ⟨ht.1, le_trans ht.2 (by gcongr; exact min_le_left _ _)⟩,
    hEq ⟨ht.1, le_trans ht.2 (by gcongr; exact min_le_right _ _)⟩]

theorem rightPoly_eq_of_eqOn_Ico {f : ℝ → ℝ} {x δ : ℝ} {P : ℝ[X]} (hδ : 0 < δ)
    (hEq : Set.EqOn f P.eval (Set.Ico x (x + δ))) : rightPoly f x = P :=
  rightPoly_eq_of_eqOn (half_pos hδ) fun _ ht ↦ hEq ⟨ht.1, by linarith [ht.2]⟩

/-- Unique polynomial agreeing with `f` on `[x - δ, x]` for some `δ > 0`, or `0` if none. -/
def leftPoly (f : ℝ → ℝ) (x : ℝ) : ℝ[X] := by
  classical
  exact if h : ∃ δ > 0, ∃ P : ℝ[X], Set.EqOn f P.eval (Set.Icc (x - δ) x) then
    h.choose_spec.2.choose else 0

theorem leftPoly_def (f : ℝ → ℝ) (x : ℝ) :
    leftPoly f x = by
      classical
      exact if h : ∃ δ > 0, ∃ P : ℝ[X], Set.EqOn f P.eval (Set.Icc (x - δ) x) then
        h.choose_spec.2.choose else 0 := rfl

theorem leftPoly_eq_of_eqOn {f : ℝ → ℝ} {x δ : ℝ} {P : ℝ[X]} (hδ : 0 < δ)
    (hEq : Set.EqOn f P.eval (Set.Icc (x - δ) x)) : leftPoly f x = P := by
  classical
  have hex : ∃ δ' > 0, ∃ Q : ℝ[X], Set.EqOn f Q.eval (Set.Icc (x - δ') x) := ⟨δ, hδ, P, hEq⟩
  rw [leftPoly_def, dite_eq_left hex]
  refine poly_eq_of_eqOn_Icc (sub_lt_self x (lt_min hex.choose_spec.1 hδ)) fun t ht ↦ ?_
  rw [← hex.choose_spec.2.choose_spec ⟨le_trans (by gcongr; exact min_le_left _ _) ht.1, ht.2⟩,
    hEq ⟨le_trans (by gcongr; exact min_le_right _ _) ht.1, ht.2⟩]

theorem leftPoly_eq_of_eqOn_Ioc {f : ℝ → ℝ} {x δ : ℝ} {P : ℝ[X]} (hδ : 0 < δ)
    (hEq : Set.EqOn f P.eval (Set.Ioc (x - δ) x)) : leftPoly f x = P :=
  leftPoly_eq_of_eqOn (half_pos hδ) fun _ ht ↦ hEq ⟨by linarith [ht.1], ht.2⟩

private lemma rightPoly_map_eq {f g : ℝ → ℝ} {x y : ℝ} {φ : ℝ[X] → ℝ[X]} (h0 : φ 0 = 0)
    (hpos : ∀ δ : ℝ, ∀ P : ℝ[X], 0 < δ → Set.EqOn f P.eval (Set.Icc y (y + δ)) →
      ∃ δ' > 0, Set.EqOn g (φ P).eval (Set.Icc x (x + δ')))
    (hneg : ∀ δ : ℝ, ∀ Q : ℝ[X], 0 < δ → Set.EqOn g Q.eval (Set.Icc x (x + δ)) →
      ∃ δ' > 0, ∃ P : ℝ[X], Set.EqOn f P.eval (Set.Icc y (y + δ'))) :
    rightPoly g x = φ (rightPoly f y) := by
  classical
  by_cases h : ∃ δ > 0, ∃ P : ℝ[X], Set.EqOn f P.eval (Set.Icc y (y + δ))
  · rcases h with ⟨δ, hδ, P, hP⟩
    obtain ⟨δ', hδ', hQ⟩ := hpos δ P hδ hP
    rw [rightPoly_eq_of_eqOn hδ hP, rightPoly_eq_of_eqOn hδ' hQ]
  · have h' : ¬ ∃ δ > 0, ∃ Q : ℝ[X], Set.EqOn g Q.eval (Set.Icc x (x + δ)) := by
      rintro ⟨δ, hδ, Q, hQ⟩; exact h (hneg δ Q hδ hQ)
    rw [rightPoly_def, dite_eq_right h', rightPoly_def, dite_eq_right h, h0]

theorem rightPoly_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    rightPoly (fun t ↦ f (-t)) x = (leftPoly f (-x)).comp (-Polynomial.X) := by
  classical
  by_cases h : ∃ δ > 0, ∃ P : ℝ[X], Set.EqOn f P.eval (Set.Icc (-x - δ) (-x))
  · rcases h with ⟨δ, hδ, P, hP⟩
    rw [leftPoly_eq_of_eqOn hδ hP]
    exact rightPoly_eq_of_eqOn hδ fun t ht ↦ by
      simpa using hP (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have h' : ¬ ∃ δ > 0, ∃ Q : ℝ[X], Set.EqOn (fun t ↦ f (-t)) Q.eval (Set.Icc x (x + δ)) := by
      rintro ⟨δ, hδ, Q, hQ⟩
      exact h ⟨δ, hδ, Q.comp (-Polynomial.X), fun t ht ↦ by
        simpa using hQ (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    rw [rightPoly_def, dite_eq_right h', leftPoly_def, dite_eq_right h, Polynomial.zero_comp]

theorem leftPoly_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    leftPoly (fun t ↦ f (-t)) x = (rightPoly f (-x)).comp (-Polynomial.X) := by
  have h := rightPoly_comp_neg (fun t ↦ f (-t)) (-x)
  simp only [neg_neg] at h
  simpa [Polynomial.comp_assoc] using (congr_arg (fun p : ℝ[X] ↦ p.comp (-Polynomial.X)) h).symm

private lemma leftPoly_eq_rightPoly_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    leftPoly f x = (rightPoly (fun t ↦ f (-t)) (-x)).comp (-Polynomial.X) := by
  simpa using leftPoly_comp_neg (fun t ↦ f (-t)) x

private lemma exists_eqOn_rightPoly_of_isPiecewisePolyOn {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    ∃ δ > 0, x + δ ≤ b ∧ (rightPoly f x).natDegree ≤ n ∧
      Set.EqOn f (rightPoly f x).eval (Set.Icc x (x + δ)) := by
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := (hf.mono hx.1 le_rfl).2 hx.2
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    subst hk0; exact absurd (h0.symm.trans hk) (ne_of_lt hx.2)
  let i₀ : Fin k := ⟨0, hk_pos⟩
  have hδ : 0 < pts i₀.succ - x := sub_pos.mpr (h0 ▸ hmono (Nat.lt_succ_self 0))
  have hEq : Set.EqOn f (polys i₀).eval (Set.Icc x (x + (pts i₀.succ - x))) :=
    fun t ht ↦ (hpolys i₀).2 t ⟨h0 ▸ ht.1, by linarith [ht.2]⟩
  have hr : rightPoly f x = polys i₀ := rightPoly_eq_of_eqOn hδ hEq
  have hle : pts i₀.succ ≤ b := hk ▸ hmono.monotone (Fin.le_last i₀.succ)
  exact ⟨pts i₀.succ - x, hδ, by linarith, hr ▸ (hpolys i₀).1, hr ▸ hEq⟩

theorem exists_eqOn_rightPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    ∃ δ > 0, Set.EqOn f (rightPoly f x).eval (Set.Icc x (x + δ)) :=
  let ⟨δ, hδ, _, _, hEq⟩ := exists_eqOn_rightPoly_of_isPiecewisePolyOn
    (hf.isPiecewisePolyOn (le_add_of_nonneg_right zero_le_one)) ⟨le_rfl, lt_add_one x⟩
  ⟨δ, hδ, hEq⟩

theorem exists_eqOn_leftPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    ∃ δ > 0, Set.EqOn f (leftPoly f x).eval (Set.Icc (x - δ) x) := by
  obtain ⟨δ, hδ, hEq⟩ := exists_eqOn_rightPoly hf.comp_neg (-x)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  change f t = (leftPoly f x).eval t
  rw [leftPoly_eq_rightPoly_comp_neg, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  simpa using hEq (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem rightPoly_natDegree_le {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    (rightPoly f x).natDegree ≤ n :=
  (exists_eqOn_rightPoly_of_isPiecewisePolyOn (hf.isPiecewisePolyOn
    (le_add_of_nonneg_right zero_le_one)) ⟨le_rfl, lt_add_one x⟩).choose_spec.2.2.1

theorem leftPoly_natDegree_le {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    (leftPoly f x).natDegree ≤ n := by
  rw [leftPoly_eq_rightPoly_comp_neg]
  exact (Polynomial.natDegree_comp_le.trans (by simp)).trans
    (rightPoly_natDegree_le hf.comp_neg (-x))

theorem rightPoly_eval {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    (rightPoly f x).eval x = f x :=
  ((exists_eqOn_rightPoly hf x).choose_spec.2
    ⟨le_rfl, le_add_of_nonneg_right (exists_eqOn_rightPoly hf x).choose_spec.1.le⟩).symm

theorem leftPoly_eval {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    (leftPoly f x).eval x = f x := by
  rw [leftPoly_eq_rightPoly_comp_neg, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    rightPoly_eval hf.comp_neg (-x), neg_neg]

@[simp] theorem rightPoly_poly (P : ℝ[X]) (x : ℝ) : rightPoly (fun t ↦ P.eval t) x = P :=
  rightPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ rfl
@[simp] theorem leftPoly_poly (P : ℝ[X]) (x : ℝ) : leftPoly (fun t ↦ P.eval t) x = P :=
  leftPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ rfl

theorem rightPoly_add {n m : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic m g) (x : ℝ) :
    rightPoly (f + g) x = rightPoly f x + rightPoly g x := by
  obtain ⟨δ₁, hδ₁, hEq₁⟩ := exists_eqOn_rightPoly hf x
  obtain ⟨δ₂, hδ₂, hEq₂⟩ := exists_eqOn_rightPoly hg x
  refine rightPoly_eq_of_eqOn (lt_min hδ₁ hδ₂) fun t ht ↦ ?_
  simp [hEq₁ ⟨ht.1, le_trans ht.2 (by gcongr; exact min_le_left _ _)⟩,
    hEq₂ ⟨ht.1, le_trans ht.2 (by gcongr; exact min_le_right _ _)⟩]

theorem leftPoly_add {n m : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic m g) (x : ℝ) :
    leftPoly (f + g) x = leftPoly f x + leftPoly g x := by
  rw [leftPoly_eq_rightPoly_comp_neg, show (fun t ↦ (f + g) (-t)) =
    (fun t ↦ f (-t)) + (fun t ↦ g (-t)) from rfl, rightPoly_add hf.comp_neg hg.comp_neg,
    Polynomial.add_comp, ← leftPoly_eq_rightPoly_comp_neg, ← leftPoly_eq_rightPoly_comp_neg]

theorem rightPoly_neg (f : ℝ → ℝ) (x : ℝ) : rightPoly (-f) x = -rightPoly f x :=
  rightPoly_map_eq neg_zero
    (fun δ _ hδ hP ↦ ⟨δ, hδ, fun t ht ↦ by simp [hP ht]⟩)
    (fun δ Q hδ hQ ↦ ⟨δ, hδ, -Q, fun t ht ↦ by have := hQ ht; simp at this ⊢; linarith⟩)

theorem leftPoly_neg (f : ℝ → ℝ) (x : ℝ) : leftPoly (-f) x = -leftPoly f x := by
  rw [leftPoly_eq_rightPoly_comp_neg, show (fun t ↦ (-f) (-t)) = -(fun t ↦ f (-t)) from rfl,
    rightPoly_neg, Polynomial.neg_comp, ← leftPoly_eq_rightPoly_comp_neg]

theorem rightPoly_sub {n m : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic m g) (x : ℝ) :
    rightPoly (f - g) x = rightPoly f x - rightPoly g x := by
  rw [sub_eq_add_neg, rightPoly_add hf hg.neg, rightPoly_neg, sub_eq_add_neg]

theorem leftPoly_sub {n m : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic m g) (x : ℝ) :
    leftPoly (f - g) x = leftPoly f x - leftPoly g x := by
  rw [sub_eq_add_neg, leftPoly_add hf hg.neg, leftPoly_neg, sub_eq_add_neg]

theorem rightPoly_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightPoly (c • f) x = c • rightPoly f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul]; exact rightPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
  · exact rightPoly_map_eq (smul_zero c) (fun δ _ hδ hP ↦ ⟨δ, hδ, fun t ht ↦ by simp [hP ht]⟩)
      (fun δ Q hδ hQ ↦ ⟨δ, hδ, c⁻¹ • Q, fun t ht ↦ by
        simpa [smul_eq_mul, inv_mul_cancel_left₀ hc] using congr_arg (c⁻¹ * ·) (hQ ht)⟩)

theorem leftPoly_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : leftPoly (c • f) x = c • leftPoly f x := by
  rw [leftPoly_eq_rightPoly_comp_neg, show (fun t ↦ (c • f) (-t)) = c • (fun t ↦ f (-t)) from rfl,
    rightPoly_smul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
    ← Polynomial.smul_eq_C_mul, ← leftPoly_eq_rightPoly_comp_neg]

theorem rightPoly_tropShift (f : ℝ → ℝ) (c x : ℝ) :
    rightPoly (tropShift f c) x = (rightPoly f (x + c)).comp (Polynomial.X + Polynomial.C c) :=
  rightPoly_map_eq Polynomial.zero_comp
    (fun δ P hδ hP ↦ ⟨δ, hδ, fun t ht ↦ by
      calc tropShift f c t = f (t + c) := rfl
        _ = P.eval (t + c) := hP ⟨by linarith [ht.1], by linarith [ht.2]⟩
        _ = (P.comp (Polynomial.X + Polynomial.C c)).eval t := by
          rw [Polynomial.eval_comp]; simp⟩)
    (fun δ Q hδ hQ ↦ ⟨δ, hδ, Q.comp (Polynomial.X - Polynomial.C c), fun t ht ↦ by
      simpa [tropShift_apply, sub_add_cancel] using
        hQ (x := t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)

theorem leftPoly_tropShift (f : ℝ → ℝ) (c x : ℝ) :
    leftPoly (tropShift f c) x = (leftPoly f (x + c)).comp (Polynomial.X + Polynomial.C c) := by
  have h1 := rightPoly_tropShift (fun t ↦ f (-t)) (-c) (-x)
  have hsh : (fun t ↦ tropShift f c (-t)) = tropShift (fun t ↦ f (-t)) (-c) := by
    ext t; simp [tropShift_apply]; ring_nf
  rw [leftPoly_eq_rightPoly_comp_neg, hsh, h1, Polynomial.comp_assoc]
  have h2 := leftPoly_eq_rightPoly_comp_neg f (x + c)
  rw [show -(x + c) = -x + -c by ring] at h2
  have hlin : (Polynomial.X + Polynomial.C (-c)).comp (-Polynomial.X) =
      (-Polynomial.X).comp (Polynomial.X + Polynomial.C c) := by
    simp [Polynomial.C_neg]; ring
  rw [hlin, ← Polynomial.comp_assoc, ← h2]

theorem hasDerivWithinAt_rightPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    HasDerivWithinAt f ((rightPoly f x).derivative.eval x) (Set.Ici x) x := by
  obtain ⟨δ, hδ, hEq⟩ := exists_eqOn_rightPoly hf x
  refine ((rightPoly f x).hasDerivAt x).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (hEq ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩)
  rw [Filter.eventuallyEq_iff_exists_mem]
  exact ⟨Set.Icc x (x + δ), mem_nhdsWithin.mpr ⟨Set.Ioo (x - δ) (x + δ), isOpen_Ioo,
    ⟨by linarith, by linarith⟩, fun _ ⟨ht₁, ht₂⟩ ↦ ⟨ht₂, ht₁.2.le⟩⟩, fun _ ht ↦ hEq ht⟩

theorem hasDerivWithinAt_leftPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x : ℝ) :
    HasDerivWithinAt f ((leftPoly f x).derivative.eval x) (Set.Iic x) x := by
  obtain ⟨δ, hδ, hEq⟩ := exists_eqOn_leftPoly hf x
  refine ((leftPoly f x).hasDerivAt x).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (hEq ⟨sub_le_self x hδ.le, le_rfl⟩)
  rw [Filter.eventuallyEq_iff_exists_mem]
  exact ⟨Set.Icc (x - δ) x, mem_nhdsWithin.mpr ⟨Set.Ioo (x - δ) (x + δ), isOpen_Ioo,
    ⟨by linarith, by linarith⟩, fun _ ⟨ht₁, ht₂⟩ ↦ ⟨ht₁.1.le, ht₂⟩⟩, fun _ ht ↦ hEq ht⟩

/-- On any bounded interval `[a, b]`, a tropical meromorphic function has only finitely many
points where `rightPoly f x ≠ leftPoly f x`. -/
theorem finite_rightPoly_ne_leftPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (a b : ℝ) : {x ∈ Set.Icc a b | rightPoly f x ≠ leftPoly f x}.Finite := by
  rcases lt_or_ge b a with hba | hab
  · simp [Set.Icc_eq_empty (not_le.mpr hba)]
  obtain ⟨k, pts, polys, h0_eq, hk_eq, hmono, hpolys⟩ :=
    (hf.isPiecewisePolyOn (by linarith : a - 1 ≤ b + 1)).2 (by linarith)
  refine ((Finset.univ.image pts).finite_toSet).subset fun x ⟨hx, hne⟩ ↦ ?_
  by_contra hnot
  have hmem : a - 1 ≤ x ∧ x ≤ b + 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : pts 0 < x := lt_of_le_of_ne (h0_eq ▸ hmem.1) fun he ↦
    hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, he⟩))
  let S_lt := Finset.univ.filter (fun i : Fin (k + 1) ↦ pts i < x)
  have hSne : S_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  let i := S_lt.max' hSne
  have hi_lt : pts i < x := (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
  have hik : i.1 < k := by
    by_contra hge
    have hi_val : i.1 = k := Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (not_lt.mp hge)
    have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi_val
    exact absurd (hieq ▸ hi_lt) (not_lt.mpr (hk_eq ▸ hmem.2))
  let idx : Fin k := ⟨i.1, hik⟩
  have hnot_lt : ¬ pts idx.succ < x := fun hlt ↦
    absurd (Finset.le_max' S_lt idx.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      (not_le.mpr (Nat.lt_succ_self i.1))
  have hne_suc : x ≠ pts idx.succ := fun he ↦
    hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨idx.succ, Finset.mem_univ _, he.symm⟩))
  have hi2 : x < pts idx.succ := lt_of_le_of_ne (not_lt.mp hnot_lt) hne_suc
  have hi1 : pts idx.castSucc < x := hi_lt
  exact hne ((rightPoly_eq_of_eqOn (sub_pos.mpr hi2)
      fun t ht ↦ (hpolys idx).2 t ⟨le_trans hi1.le ht.1, by linarith [ht.2]⟩).trans
    (leftPoly_eq_of_eqOn (sub_pos.mpr hi1)
      fun t ht ↦ (hpolys idx).2 t ⟨by linarith [ht.1], le_trans ht.2 hi2.le⟩).symm)

/-- Lowering the tropical degree bound when every local right polynomial has `natDegree ≤ n`. -/
theorem isTropicalMeromorphic_of_rightPoly_natDegree_le {n m : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic m f) (hdeg : ∀ x : ℝ, (rightPoly f x).natDegree ≤ n) :
    IsTropicalMeromorphic n f := by
  refine ⟨hf.continuous, fun a b hab ↦ ⟨hf.continuous.continuousOn, fun hlt ↦ ?_⟩⟩
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := (hf.isPiecewisePolyOn hab).2 hlt
  refine ⟨k, pts, polys, h0, hk, hmono, fun i ↦ ⟨?_, (hpolys i).2⟩⟩
  have hr : rightPoly f (pts i.castSucc) = polys i :=
    rightPoly_eq_of_eqOn (x := pts i.castSucc)
      (sub_pos.mpr (hmono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)))
      fun t ht ↦ (hpolys i).2 t ⟨ht.1, by linarith [ht.2]⟩
  exact hr ▸ hdeg (pts i.castSucc)

/-- An `n`-th tropical meromorphic function has exact tropical degree `n` if some local
polynomial attains `natDegree = n`. -/
def HasExactTropDegree (n : ℕ) (f : ℝ → ℝ) : Prop :=
  IsTropicalMeromorphic n f ∧ ∃ x : ℝ, (rightPoly f x).natDegree = n
theorem hasExactTropDegree_def (n : ℕ) (f : ℝ → ℝ) :
    HasExactTropDegree n f ↔ IsTropicalMeromorphic n f ∧ ∃ x : ℝ, (rightPoly f x).natDegree = n :=
  Iff.rfl

/-! ### 2. Multiplicity Jumps and Tropical Entire Functions -/

/-- Pure polynomial derivative jump `\tau_f^{(j)}(x) = (f^{(j)}(x^+) - f^{(j)}(x^-)) / j!`. -/
def polyDerivJump (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.derivative^[j] (rightPoly f x)).eval x -
    (Polynomial.derivative^[j] (leftPoly f x)).eval x) / (j.factorial : ℝ)
theorem polyDerivJump_def (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    polyDerivJump f j x = ((Polynomial.derivative^[j] (rightPoly f x)).eval x -
      (Polynomial.derivative^[j] (leftPoly f x)).eval x) / (j.factorial : ℝ) := rfl
theorem polyDerivJump_eq_zero_of_eq {f : ℝ → ℝ} {j : ℕ} {x : ℝ}
    (h : rightPoly f x = leftPoly f x) : polyDerivJump f j x = 0 := by simp [polyDerivJump_def, h]
theorem polyDerivJump_eq_zero_of_gt {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : n < j) (x : ℝ) : polyDerivJump f j x = 0 := by
  rw [polyDerivJump_def,
    Polynomial.iterate_derivative_eq_zero ((rightPoly_natDegree_le hf x).trans_lt hj),
    Polynomial.iterate_derivative_eq_zero ((leftPoly_natDegree_le hf x).trans_lt hj)]
  simp

/-- Tropical multiplicity jump `\omega_f^{(j)}(x)` (Eq. `2a2`). -/
def tropJump (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (sgnRight x ^ (j + 1) * (Polynomial.derivative^[j] (rightPoly f x)).eval x -
    sgnLeft x ^ (j + 1) * (Polynomial.derivative^[j] (leftPoly f x)).eval x) / (j.factorial : ℝ)
theorem tropJump_def (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    tropJump f j x = (sgnRight x ^ (j + 1) *
      (Polynomial.derivative^[j] (rightPoly f x)).eval x -
      sgnLeft x ^ (j + 1) * (Polynomial.derivative^[j] (leftPoly f x)).eval x) /
      (j.factorial : ℝ) := rfl
theorem tropJump_eq_polyDerivJump_of_ne_zero (f : ℝ → ℝ) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    tropJump f j x = sgnRight x ^ (j + 1) * polyDerivJump f j x := by
  rw [tropJump_def, polyDerivJump_def, sgnRight_eq_sgnLeft_of_ne_zero hx]; ring

theorem tropJump_add {n m : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic m g) (j : ℕ) (x : ℝ) :
    tropJump (f + g) j x = tropJump f j x + tropJump g j x := by
  simp only [tropJump_def, rightPoly_add hf hg, leftPoly_add hf hg,
    iterate_map_add Polynomial.derivative, Polynomial.eval_add]; ring

theorem tropJump_neg (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : tropJump (-f) j x = -tropJump f j x := by
  simp only [tropJump_def, rightPoly_neg, leftPoly_neg, Polynomial.iterate_derivative_neg,
    Polynomial.eval_neg]; ring

theorem tropJump_sub {n m : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic m g) (j : ℕ) (x : ℝ) :
    tropJump (f - g) j x = tropJump f j x - tropJump g j x := by
  rw [sub_eq_add_neg, tropJump_add hf hg.neg, tropJump_neg, sub_eq_add_neg]

theorem tropJump_smul (c : ℝ) (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    tropJump (c • f) j x = c * tropJump f j x := by
  simp only [tropJump_def, rightPoly_smul, leftPoly_smul, Polynomial.iterate_derivative_smul,
    Polynomial.eval_smul]; ring

theorem tropJump_eq_zero_of_gt {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {j : ℕ}
    (hj : n < j) (x : ℝ) : tropJump f j x = 0 := by
  rw [tropJump_def,
    Polynomial.iterate_derivative_eq_zero ((rightPoly_natDegree_le hf x).trans_lt hj),
    Polynomial.iterate_derivative_eq_zero ((leftPoly_natDegree_le hf x).trans_lt hj)]
  simp

private lemma iterate_derivative_comp_neg (P : ℝ[X]) (j : ℕ) :
    Polynomial.derivative^[j] (P.comp (-Polynomial.X)) =
      (-1 : ℝ) ^ j • (Polynomial.derivative^[j] P).comp (-Polynomial.X) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, Polynomial.derivative_comp,
      Polynomial.derivative_neg, Polynomial.derivative_X, neg_one_mul, smul_neg,
      ← neg_one_smul ℝ, smul_smul, Function.iterate_succ_apply', ← pow_succ']

private lemma iterate_derivative_comp_add_C (P : ℝ[X]) (c : ℝ) (j : ℕ) :
    Polynomial.derivative^[j] (P.comp (Polynomial.X + Polynomial.C c)) =
      (Polynomial.derivative^[j] P).comp (Polynomial.X + Polynomial.C c) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_comp, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul,
      Function.iterate_succ_apply']

/-- Symmetry of `\omega_f^{(j)}` under spatial reflection `t ↦ f (-t)`. -/
theorem tropJump_neg_arg (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    tropJump (fun t ↦ f (-t)) j (-x) = tropJump f j x := by
  rw [tropJump_def, rightPoly_comp_neg, leftPoly_comp_neg, iterate_derivative_comp_neg,
    iterate_derivative_comp_neg, sgnRight_neg_arg, sgnLeft_neg_arg]
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    neg_neg, smul_eq_mul]
  rw [neg_eq_neg_one_mul (sgnLeft x), mul_pow, neg_eq_neg_one_mul (sgnRight x), mul_pow]
  have hpow : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
    rw [← pow_add, show j + 1 + j = 2 * j + 1 by omega, pow_add, pow_mul]; norm_num
  rw [tropJump_def]
  calc ((-1) ^ (j + 1) * sgnLeft x ^ (j + 1) *
          ((-1) ^ j * (Polynomial.derivative^[j] (leftPoly f x)).eval x) -
        (-1) ^ (j + 1) * sgnRight x ^ (j + 1) *
          ((-1) ^ j * (Polynomial.derivative^[j] (rightPoly f x)).eval x)) / (j.factorial : ℝ)
      = (((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j) * sgnLeft x ^ (j + 1) *
          (Polynomial.derivative^[j] (leftPoly f x)).eval x -
        ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j) * sgnRight x ^ (j + 1) *
          (Polynomial.derivative^[j] (rightPoly f x)).eval x) / (j.factorial : ℝ) := by ring
    _ = _ := by rw [hpow]; ring

theorem tropJump_tropShift_of_odd (f : ℝ → ℝ) {j : ℕ} (hj : Odd j) (c x : ℝ) :
    tropJump (tropShift f c) j x = tropJump f j (x + c) := by
  have heven : Even (j + 1) := hj.add_one
  rw [tropJump_def, rightPoly_tropShift, leftPoly_tropShift, iterate_derivative_comp_add_C,
    iterate_derivative_comp_add_C, sgnRight_pow_even heven, sgnLeft_pow_even heven,
    tropJump_def, sgnRight_pow_even heven, sgnLeft_pow_even heven]
  simp

theorem tropJump_tropShift_of_mul_pos (f : ℝ → ℝ) (j : ℕ) {c x : ℝ} (hsign : 0 < x * (x + c)) :
    tropJump (tropShift f c) j x = tropJump f j (x + c) := by
  have h1 : sgnRight x = sgnRight (x + c) := by
    rcases mul_pos_iff.mp hsign with ⟨hx, hxc⟩ | ⟨hx, hxc⟩
    · rw [sgnRight_pos hx, sgnRight_pos hxc]
    · rw [sgnRight_neg hx, sgnRight_neg hxc]
  have h2 : sgnLeft x = sgnLeft (x + c) := by
    rcases mul_pos_iff.mp hsign with ⟨hx, hxc⟩ | ⟨hx, hxc⟩
    · rw [sgnLeft_pos hx, sgnLeft_pos hxc]
    · rw [sgnLeft_neg hx, sgnLeft_neg hxc]
  rw [tropJump_def, rightPoly_tropShift, leftPoly_tropShift, iterate_derivative_comp_add_C,
    iterate_derivative_comp_add_C, h1, h2, tropJump_def]
  simp [Polynomial.eval_comp]

/-- Matrix formula (Eq. `2a3`) expressing `(\omega_f^{(1)}, ..., \omega_f^{(n)})` via
`\mathcal{D}_n(x_0^+)` and `\mathcal{D}_n(x_0^-)`. -/
theorem tropJump_fin_eq_mulVec {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (x₀ : ℝ)
    (i : Fin n) :
    tropJump f (i.1 + 1) x₀ =
      (signedTaylorMatrixRight n x₀).mulVec (fun j ↦ (rightPoly f x₀).coeff (j.1 + 1)) i -
        (signedTaylorMatrixLeft n x₀).mulVec (fun j ↦ (leftPoly f x₀).coeff (j.1 + 1)) i := by
  rw [tropJump_def, Matrix.mulVec, Matrix.mulVec]
  simp only [dotProduct, signedTaylorMatrixRight_apply, signedTaylorMatrixLeft_apply, mul_assoc,
    ← Finset.mul_sum, ← eval_iterate_derivative_div_factorial_eq_mulVec
      (rightPoly_natDegree_le hf x₀), ← eval_iterate_derivative_div_factorial_eq_mulVec
      (leftPoly_natDegree_le hf x₀)]
  ring

/-- Local finiteness of the singularity set `{x ∈ [a, b] | ∃ j ∈ [1, n], \omega_f^{(j)}(x) ≠ 0}`. -/
theorem finite_tropJump_ne_zero {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) (a b : ℝ) :
    {x ∈ Set.Icc a b | ∃ j ∈ Set.Icc 1 n, tropJump f j x ≠ 0}.Finite := by
  refine ((finite_rightPoly_ne_leftPoly hf a b).union (Set.finite_singleton 0)).subset ?_
  intro x ⟨hx, j, _, hjne⟩
  by_cases hx0 : x = 0
  · exact Or.inr hx0
  · refine Or.inl ⟨hx, fun heq ↦ hjne ?_⟩
    rw [tropJump_eq_polyDerivJump_of_ne_zero f j hx0, polyDerivJump_eq_zero_of_eq heq, mul_zero]

/-- An `n`-th tropical meromorphic function is `n`-th tropical entire if it has no `j`-th poles
for `1 ≤ j ≤ n` (i.e., `0 ≤ tropJump f j x` everywhere). -/
def IsTropicalEntire (n : ℕ) (f : ℝ → ℝ) : Prop :=
  IsTropicalMeromorphic n f ∧ ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, 0 ≤ tropJump f j x
theorem isTropicalEntire_def (n : ℕ) (f : ℝ → ℝ) :
    IsTropicalEntire n f ↔
      IsTropicalMeromorphic n f ∧ ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, 0 ≤ tropJump f j x := Iff.rfl
theorem IsTropicalEntire.isTropicalMeromorphic {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalEntire n f) :
    IsTropicalMeromorphic n f := hf.1
theorem IsTropicalEntire.tropJump_nonneg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalEntire n f)
    (x : ℝ) {j : ℕ} (hj : j ∈ Set.Icc 1 n) : 0 ≤ tropJump f j x := hf.2 x j hj

theorem IsTropicalEntire.add {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalEntire n f)
    (hg : IsTropicalEntire n g) : IsTropicalEntire n (f + g) :=
  ⟨hf.isTropicalMeromorphic.add hg.isTropicalMeromorphic, fun x j hj ↦ by
    rw [tropJump_add hf.isTropicalMeromorphic hg.isTropicalMeromorphic]
    exact add_nonneg (hf.tropJump_nonneg x hj) (hg.tropJump_nonneg x hj)⟩

theorem IsTropicalEntire.smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : IsTropicalEntire n f) : IsTropicalEntire n (c • f) :=
  ⟨hf.isTropicalMeromorphic.smul c, fun x j hj ↦ by
    rw [tropJump_smul]; exact mul_nonneg hc (hf.tropJump_nonneg x hj)⟩

theorem isTropicalEntire_const (n : ℕ) (c : ℝ) : IsTropicalEntire n (fun _ ↦ c) :=
  ⟨isTropicalMeromorphic_const n c, fun x j hj ↦ by
    have hr : rightPoly (fun _ ↦ c) x = Polynomial.C c :=
      rightPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
    have hl : leftPoly (fun _ ↦ c) x = Polynomial.C c :=
      leftPoly_eq_of_eqOn zero_lt_one fun _ _ ↦ by simp
    simp [tropJump_def, hr, hl, Polynomial.iterate_derivative_C hj.1]⟩

theorem isTropicalEntire_tropOne (n : ℕ) : IsTropicalEntire n tropOne := isTropicalEntire_const n 0

private lemma tropJump_max_one_of_lt {f g : ℝ → ℝ} (hf : IsTropicalEntire 1 f)
    (hg : IsTropicalEntire 1 g) {x : ℝ} (hfg : f x < g x) :
    0 ≤ tropJump (fun t ↦ max (f t) (g t)) 1 x := by
  obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp
    (hg.isTropicalMeromorphic.continuous.sub hf.isTropicalMeromorphic.continuous).continuousAt
    ((g x - f x) / 2) (by linarith)
  have heq : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2), max (f t) (g t) = g t := fun t ht ↦ by
    have hsub := hlt (show dist t x < δ by
      rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2])
    rw [Real.dist_eq, abs_lt] at hsub
    exact max_eq_right (by simp at hsub; linarith)
  obtain ⟨δgR, hδgR, hgR⟩ := exists_eqOn_rightPoly hg.isTropicalMeromorphic x
  obtain ⟨δgL, hδgL, hgL⟩ := exists_eqOn_leftPoly hg.isTropicalMeromorphic x
  have hr := rightPoly_eq_of_eqOn (x := x) (lt_min (half_pos hδ) hδgR) fun t ht ↦
    (heq t ⟨by linarith [ht.1, hδ], le_trans ht.2 (by gcongr; exact min_le_left _ _)⟩).trans
      (hgR ⟨ht.1, le_trans ht.2 (by gcongr; exact min_le_right _ _)⟩)
  have hl := leftPoly_eq_of_eqOn (x := x) (lt_min (half_pos hδ) hδgL) fun t ht ↦
    (heq t ⟨le_trans (by gcongr; exact min_le_left _ _) ht.1, by linarith [ht.2, hδ]⟩).trans
      (hgL ⟨le_trans (by gcongr; exact min_le_right _ _) ht.1, ht.2⟩)
  have hjump : tropJump (fun t ↦ max (f t) (g t)) 1 x = tropJump g 1 x := by
    simp [tropJump_def, hr, hl]
  exact hjump ▸ hg.tropJump_nonneg x ⟨le_rfl, le_rfl⟩

/-- Closure of `IsTropicalEntire 1` under pointwise `max` (classical `1`-st tropical addition). -/
theorem IsTropicalEntire.max_one {f g : ℝ → ℝ} (hf : IsTropicalEntire 1 f)
    (hg : IsTropicalEntire 1 g) : IsTropicalEntire 1 (fun x ↦ max (f x) (g x)) := by
  have hm := hf.isTropicalMeromorphic.max hg.isTropicalMeromorphic
  refine ⟨hm, fun x j hj ↦ ?_⟩
  obtain rfl : j = 1 := le_antisymm hj.2 hj.1
  rcases lt_trichotomy (f x) (g x) with hfg | hfg | hfg
  · exact tropJump_max_one_of_lt hf hg hfg
  · let h := fun t ↦ max (f t) (g t)
    obtain ⟨δhR, hδhR, hhR⟩ := exists_eqOn_rightPoly hm x
    obtain ⟨δhL, hδhL, hhL⟩ := exists_eqOn_leftPoly hm x
    obtain ⟨δfR, hδfR, hfR⟩ := exists_eqOn_rightPoly hf.isTropicalMeromorphic x
    obtain ⟨δfL, hδfL, hfL⟩ := exists_eqOn_leftPoly hf.isTropicalMeromorphic x
    let δR := min δhR δfR; let δL := min δhL δfL
    have hδR : 0 < δR := lt_min hδhR hδfR; have hδL : 0 < δL := lt_min hδhL hδfL
    have hRf : (rightPoly f x).derivative.eval x ≤ (rightPoly h x).derivative.eval x := by
      have h1 : f (x + δR) - f x ≤ h (x + δR) - h x := by
        have hfx : h x = f x := max_eq_left hfg.ge; linarith [le_max_left (f (x + δR)) (g (x + δR))]
      dsimp only [h] at h1
      have hhx : max (f x) (g x) = (rightPoly h x).eval x :=
        hhR ⟨le_rfl, le_add_of_nonneg_right hδhR.le⟩
      have hhxR : max (f (x + δR)) (g (x + δR)) = (rightPoly h x).eval (x + δR) :=
        hhR ⟨le_add_of_nonneg_right hδR.le, by dsimp [δR]; linarith [min_le_left δhR δfR]⟩
      have hfx : f x = (rightPoly f x).eval x := hfR ⟨le_rfl, le_add_of_nonneg_right hδfR.le⟩
      have hfxR : f (x + δR) = (rightPoly f x).eval (x + δR) :=
        hfR ⟨le_add_of_nonneg_right hδR.le, by dsimp [δR]; linarith [min_le_right δhR δfR]⟩
      rw [hhx, hhxR, hfx, hfxR] at h1
      have hRf_eq := poly_eval_sub_eq_sum_Icc (rightPoly_natDegree_le hf.isTropicalMeromorphic x) x
        (x + δR)
      have hRh_eq := poly_eval_sub_eq_sum_Icc (rightPoly_natDegree_le hm x) x (x + δR)
      simp only [Finset.Icc_self, Finset.sum_singleton, Function.iterate_one, Nat.factorial_one,
        Nat.cast_one, div_one, pow_one, add_sub_cancel_left] at hRf_eq hRh_eq
      exact le_of_mul_le_mul_right (by linarith) hδR
    have hLf : (leftPoly h x).derivative.eval x ≤ (leftPoly f x).derivative.eval x := by
      have h1 : h x - h (x - δL) ≤ f x - f (x - δL) := by
        have hfx : h x = f x := max_eq_left hfg.ge; linarith [le_max_left (f (x - δL)) (g (x - δL))]
      dsimp only [h] at h1
      have hhx : max (f x) (g x) = (leftPoly h x).eval x := hhL ⟨sub_le_self _ hδhL.le, le_rfl⟩
      have hhxL : max (f (x - δL)) (g (x - δL)) = (leftPoly h x).eval (x - δL) :=
        hhL ⟨by dsimp [δL]; linarith [min_le_left δhL δfL], sub_le_self x hδL.le⟩
      have hfx : f x = (leftPoly f x).eval x := hfL ⟨sub_le_self _ hδfL.le, le_rfl⟩
      have hfxL : f (x - δL) = (leftPoly f x).eval (x - δL) :=
        hfL ⟨by dsimp [δL]; linarith [min_le_right δhL δfL], sub_le_self x hδL.le⟩
      rw [hhx, hhxL, hfx, hfxL] at h1
      have hLf_eq := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hf.isTropicalMeromorphic x)
        x (x - δL)
      have hLh_eq := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hm x) x (x - δL)
      simp only [Finset.Icc_self, Finset.sum_singleton, Function.iterate_one, Nat.factorial_one,
        Nat.cast_one, div_one, pow_one, sub_sub_cancel_left] at hLf_eq hLh_eq
      exact le_of_mul_le_mul_right (by linarith) hδL
    have hf_jump := hf.tropJump_nonneg x ⟨le_rfl, le_rfl⟩
    simp only [tropJump_def, Function.iterate_one, Nat.factorial_one, Nat.cast_one, div_one]
      at hf_jump ⊢
    rw [show (1 + 1 : ℕ) = 2 by rfl, sgnRight_sq, sgnLeft_sq, one_mul, one_mul] at hf_jump ⊢
    linarith
  · simpa only [max_comm] using tropJump_max_one_of_lt hg hf hfg

theorem IsTropicalEntire.tropAdd_one {f g : ℝ → ℝ} (hf : IsTropicalEntire 1 f)
    (hg : IsTropicalEntire 1 g) : IsTropicalEntire 1 (tropAdd f g) := hf.max_one hg

/-- An `n`-th tropical entire function is nowhere-vanishing entire if it also has no `j`-th roots
for `1 ≤ j ≤ n` (i.e., `tropJump f j x = 0` everywhere). -/
def IsTropicalNowhereVanishingEntire (n : ℕ) (f : ℝ → ℝ) : Prop :=
  IsTropicalEntire n f ∧ ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, tropJump f j x = 0
theorem isTropicalNowhereVanishingEntire_def (n : ℕ) (f : ℝ → ℝ) :
    IsTropicalNowhereVanishingEntire n f ↔
      IsTropicalEntire n f ∧ ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, tropJump f j x = 0 := Iff.rfl
theorem IsTropicalNowhereVanishingEntire.isTropicalEntire {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalNowhereVanishingEntire n f) : IsTropicalEntire n f := hf.1
theorem IsTropicalNowhereVanishingEntire.tropJump_eq_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalNowhereVanishingEntire n f) (x : ℝ) {j : ℕ} (hj : j ∈ Set.Icc 1 n) :
    tropJump f j x = 0 := hf.2 x j hj

end Papers.arxiv_2602_03500
