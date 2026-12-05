module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hermite–Biehler Polynomials and Weighted Circle Inner Product

This module formalizes the Hermite–Biehler condition on the unit disk (`IsRKHSPoly`), its
root-localization characterization (`rem:hermite-biehler-condition-for-zeros`), and the weighted
`L²` polynomial inner product `rkhsInner` on the circle, following Section 3.1.1 of Tolibjon
Ismoilov, *Sharp sign uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».IsRKHSPoly`: standing Hermite–Biehler hypothesis for polynomials `P`
  of degree `n + 1` with no zeros on `Circle`.
* `Papers.«arxiv-2606.02299».hermiteBiehler_iff_no_zeros_ball_exists_ext`: characterization of
  `|P^*(z)| < |P(z)|` on `𝔻` as having no zeros in `𝔻` and at least one zero in
  `ℂ \ closedBall 0 1`.
* `Papers.«arxiv-2606.02299».rkhsInner`: the weighted inner product `⟨Q, R⟩_{H_n(P)}`, with
  `Real.circleAverage` and `AddCircle (1 : ℝ)` integral representations and full sesquilinear API.

## Source correspondence

* Hermite–Biehler condition and Remark `\ref{rem:hermite-biehler-condition-for-zeros}` (Section
  3.1.1 of `arXiv:2606.02299v1`): `IsRKHSPoly`, `hermiteBiehler_iff_no_zeros_ball_exists_ext`,
  `IsRKHSPoly.eval_ne_zero_closedBall`, `IsRKHSPoly.norm_gt_on_ext`.
* Weighted inner product (Section 3.1.1, line 695): `rkhsInner`, `rkhsInner_eq_circleAverage`,
  `rkhsInner_eq_integral_addCircle`, `rkhsInner_self_re_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02299

open Polynomial Finset MeasureTheory Set

/-! ### Section 1: Hermite–Biehler Condition and `IsRKHSPoly` -/

private lemma circleStar_mul {d₁ d₂ : ℕ} {f g : ℂ[X]}
    (hf : f.degree ≤ (d₁ : WithBot ℕ)) (hg : g.degree ≤ (d₂ : WithBot ℕ)) :
    Polynomial.circleStar (d₁ + d₂) (f * g) =
      Polynomial.circleStar d₁ f * Polynomial.circleStar d₂ g := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hsub : Set.univ \ {(0 : ℂ)} ⊆
      {z : ℂ | (Polynomial.circleStar (d₁ + d₂) (f * g)).eval z =
        (Polynomial.circleStar d₁ f * Polynomial.circleStar d₂ g).eval z} := by
    intro z hz
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_ofPred_eq]
      at hz ⊢
    have hfg : (f * g).degree ≤ ((d₁ + d₂ : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_mul_le f g).trans (by simpa using add_le_add hf hg)
    rw [Polynomial.eval_circleStar_eq_pow_mul_conj_eval (d₁ + d₂) hfg hz, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_circleStar_eq_pow_mul_conj_eval d₁ hf hz,
      Polynomial.eval_circleStar_eq_pow_mul_conj_eval d₂ hg hz, map_mul, pow_add]
    ring
  have hinf : (Set.univ \ {(0 : ℂ)}).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton 0)
  exact hinf.mono hsub

private lemma circleStar_prod_linear (s : Multiset ℂ) :
    Polynomial.circleStar s.card (s.map fun w : ℂ ↦ X - C w).prod =
      (s.map fun w : ℂ ↦ 1 - C (starRingEnd ℂ w) * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons w s ih =>
    have hdeg_lin : (X - C w).degree ≤ (1 : WithBot ℕ) :=
      (Polynomial.degree_X_sub_C w).le
    have hdeg_prod : (s.map fun u : ℂ ↦ X - C u).prod.degree ≤ (s.card : WithBot ℕ) := by
      calc
        (s.map fun u : ℂ ↦ X - C u).prod.degree
            ≤ ((s.map fun u : ℂ ↦ X - C u).map Polynomial.degree).sum :=
              Polynomial.degree_multiset_prod_le _
        _ ≤ (s.map fun _ : ℂ ↦ (1 : WithBot ℕ)).sum := by
              rw [Multiset.map_map]
              exact Multiset.sum_map_le_sum_map _ _ fun u _ ↦ (Polynomial.degree_X_sub_C u).le
        _ = (s.card : WithBot ℕ) := by simp
    have hlin : Polynomial.circleStar 1 (X - C w) = 1 - C (starRingEnd ℂ w) * X := by
      ext k
      rw [Polynomial.coeff_circleStar]
      rcases k with _ | _ | k <;> simp [Polynomial.coeff_one]
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, Nat.add_comm, circleStar_mul (d₁ := 1) (d₂ := s.card) hdeg_lin hdeg_prod,
      hlin, ih]

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih]

private lemma norm_sq_sub_norm_sq_one_sub_conj_mul (w z : ℂ) :
    ‖z - w‖ ^ 2 - ‖1 - starRingEnd ℂ w * z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (‖w‖ ^ 2 - 1) := by
  have hsq (u : ℂ) : (‖u‖ : ℂ) ^ 2 = u * starRingEnd ℂ u := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      mul_comm]
  apply Complex.ofReal_injective
  push_cast
  rw [hsq (z - w), hsq (1 - starRingEnd ℂ w * z), hsq z, hsq w]
  simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Standing predicate for polynomials `P : ℂ[X]` defining a reproducing kernel Hilbert space
`H_n(P)`: `P` has `natDegree = n + 1`, satisfies the strict Hermite–Biehler inequality
`‖P^*(z)‖ < ‖P(z)‖` on the open unit disk `‖z‖ < 1`, and has no zeros on `Circle`. -/
@[expose] def IsRKHSPoly (n : ℕ) (P : ℂ[X]) : Prop :=
  P.natDegree = n + 1 ∧
    (∀ z : ℂ, ‖z‖ < 1 → ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖) ∧
    (∀ z : Circle, P.eval (z : ℂ) ≠ 0)

theorem isRKHSPoly_def (n : ℕ) (P : ℂ[X]) :
    IsRKHSPoly n P =
      (P.natDegree = n + 1 ∧
        (∀ z : ℂ, ‖z‖ < 1 → ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖) ∧
        (∀ z : Circle, P.eval (z : ℂ) ≠ 0)) :=
  rfl

@[simp, grind =]
theorem isRKHSPoly_iff {n : ℕ} {P : ℂ[X]} :
    IsRKHSPoly n P ↔
      P.natDegree = n + 1 ∧
        (∀ z : ℂ, ‖z‖ < 1 → ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖) ∧
        (∀ z : Circle, P.eval (z : ℂ) ≠ 0) :=
  Iff.rfl

theorem IsRKHSPoly.natDegree_eq {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) :
    P.natDegree = n + 1 :=
  hP.1

theorem IsRKHSPoly.ne_zero {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) : P ≠ 0 := by
  intro h0
  have h1 := hP.1
  rw [h0, Polynomial.natDegree_zero] at h1
  omega

theorem IsRKHSPoly.degree_eq {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) :
    P.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree hP.ne_zero, hP.natDegree_eq]

theorem IsRKHSPoly.hermiteBiehler {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖ :=
  hP.2.1 z hz

theorem IsRKHSPoly.eval_circle_ne_zero {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (z : Circle) :
    P.eval (z : ℂ) ≠ 0 :=
  hP.2.2 z

private lemma multiset_prod_map_le {ι : Type*} (s : Multiset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg a (Multiset.mem_cons_self a s))
      (ih (fun i hi ↦ hf i (Multiset.mem_cons_of_mem hi))
        (fun i hi ↦ hfg i (Multiset.mem_cons_of_mem hi)))
      (Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact hf i (Multiset.mem_cons_of_mem hi))
      ((hf a (Multiset.mem_cons_self a s)).trans (hfg a (Multiset.mem_cons_self a s)))

private lemma multiset_prod_lt_prod {ι : Type*} (s : Multiset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hpos : ∀ i ∈ s, 0 < g i) (hstrict : ∃ i ∈ s, f i < g i) :
    (s.map f).prod < (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => rcases hstrict with ⟨_, hi, _⟩; simp at hi
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have ha_mem : a ∈ a ::ₘ s := Multiset.mem_cons_self a s
    have hle_tail : (s.map f).prod ≤ (s.map g).prod :=
      multiset_prod_map_le s (fun i hi ↦ hf i (Multiset.mem_cons_of_mem hi))
        (fun i hi ↦ hfg i (Multiset.mem_cons_of_mem hi))
    have hprod_pos : 0 < (s.map g).prod :=
      Multiset.prod_pos fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact hpos i (Multiset.mem_cons_of_mem hi)
    rcases hstrict with ⟨b, hb, hlt⟩
    rcases Multiset.mem_cons.mp hb with rfl | hb_tail
    · calc
        f b * (s.map f).prod ≤ f b * (s.map g).prod :=
          mul_le_mul_of_nonneg_left hle_tail (hf b ha_mem)
        _ < g b * (s.map g).prod := mul_lt_mul_of_pos_right hlt hprod_pos
    · have ih_lt : (s.map f).prod < (s.map g).prod :=
        ih (fun i hi ↦ hf i (Multiset.mem_cons_of_mem hi))
          (fun i hi ↦ hfg i (Multiset.mem_cons_of_mem hi))
          (fun i hi ↦ hpos i (Multiset.mem_cons_of_mem hi)) ⟨b, hb_tail, hlt⟩
      calc
        f a * (s.map f).prod ≤ g a * (s.map f).prod :=
          mul_le_mul_of_nonneg_right (hfg a ha_mem)
            (Multiset.prod_nonneg fun x hx ↦ by
              rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
              exact hf i (Multiset.mem_cons_of_mem hi))
        _ < g a * (s.map g).prod := mul_lt_mul_of_pos_left ih_lt (hpos a ha_mem)

/-- Characterization of the Hermite–Biehler condition on the open unit disk: for `P` of degree
`n + 1`, `‖P^*(z)‖ < ‖P(z)‖` for all `‖z‖ < 1` if and only if `P` has no zeros in `‖z‖ < 1` and at
least one zero in `1 < ‖z‖`. -/
theorem hermiteBiehler_iff_no_zeros_ball_exists_ext {n : ℕ} {P : ℂ[X]}
    (hdeg : P.natDegree = n + 1) :
    (∀ z : ℂ, ‖z‖ < 1 → ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖) ↔
      (∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) ∧ (∃ z : ℂ, 1 < ‖z‖ ∧ P.eval z = 0) := by
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = n + 1 := by rw [← hsplit.natDegree_eq_card_roots, hdeg]
  have hfac : P = C P.leadingCoeff * (P.roots.map fun w : ℂ ↦ X - C w).prod :=
    hsplit.eq_prod_roots
  refine ⟨fun hHB ↦ ⟨fun z hz h0 ↦ ?_, ?_⟩, fun ⟨hno, hex⟩ z hz ↦ ?_⟩
  · have hlt := hHB z hz
    rw [h0, norm_zero] at hlt
    exact absurd hlt (not_lt_of_ge (norm_nonneg _))
  · by_contra! hall
    have hnorm_eq_one : ∀ w ∈ P.roots, ‖w‖ = 1 := fun w hw ↦ by
      have hroot : P.eval w = 0 := (Polynomial.mem_roots hP_ne).mp hw
      have hge : 1 ≤ ‖w‖ := by
        by_contra! hlt
        have := hHB w hlt
        rw [hroot, norm_zero] at this
        exact (norm_nonneg _).not_gt this
      have hle : ‖w‖ ≤ 1 := by
        by_contra! hgt
        exact hall w hgt hroot
      exact le_antisymm hle hge
    have heval0 : ‖P.eval 0‖ = ‖P.leadingCoeff‖ := by
      conv_lhs => rw [hfac]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        norm_mul, norm_multiset_prod_eq]
      simp only [Multiset.map_map, Function.comp_def]
      have hconst : (P.roots.map fun w : ℂ ↦ ‖(X - C w).eval 0‖) = P.roots.map fun _ ↦ (1 : ℝ) :=
        Multiset.map_congr rfl fun w hw ↦ by simp [hnorm_eq_one w hw]
      rw [hconst, Multiset.prod_map_one, mul_one]
    have hstar0 : ‖(Polynomial.circleStar (n + 1) P).eval 0‖ = ‖P.leadingCoeff‖ := by
      rw [Polynomial.eval_circleStar_zero, Complex.norm_conj, ← hdeg, Polynomial.leadingCoeff]
    have hlt0 := hHB 0 (by simp)
    rw [hstar0, heval0] at hlt0
    exact lt_irrefl _ hlt0
  · have hstar_fac : Polynomial.circleStar (n + 1) P =
        C (starRingEnd ℂ P.leadingCoeff) *
          (P.roots.map fun w : ℂ ↦ 1 - C (starRingEnd ℂ w) * X).prod := by
      conv_lhs => rw [hfac]
      rw [Polynomial.circleStar_C_mul, ← hcard, circleStar_prod_linear]
    have hpos_lc : 0 < ‖P.leadingCoeff‖ :=
      norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
    have hpos_den : ∀ w ∈ P.roots, 0 < ‖z - w‖ := fun w hw ↦ by
      have hw_ge : 1 ≤ ‖w‖ := by
        by_contra! hlt
        exact hno w hlt ((Polynomial.mem_roots hP_ne).mp hw)
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by linarith [heq ▸ hz])
    have hle_fac : ∀ w ∈ P.roots, ‖1 - starRingEnd ℂ w * z‖ ≤ ‖z - w‖ := fun w hw ↦ by
      have hw_ge : 1 ≤ ‖w‖ := by
        by_contra! hlt
        exact hno w hlt ((Polynomial.mem_roots hP_ne).mp hw)
      have hdiff := norm_sq_sub_norm_sq_one_sub_conj_mul w z
      have hnonneg : 0 ≤ (1 - ‖z‖ ^ 2) * (‖w‖ ^ 2 - 1) :=
        mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith)
      exact le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (norm_nonneg _) (by linarith)
    rcases hex with ⟨w₀, hw₀_gt, hw₀_root⟩
    have hw₀_mem : w₀ ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr hw₀_root
    have hlt_w₀ : ‖1 - starRingEnd ℂ w₀ * z‖ < ‖z - w₀‖ := by
      have hdiff := norm_sq_sub_norm_sq_one_sub_conj_mul w₀ z
      have hpos : 0 < (1 - ‖z‖ ^ 2) * (‖w₀‖ ^ 2 - 1) :=
        mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith)
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    have hprod_lt : (P.roots.map fun w : ℂ ↦ ‖1 - starRingEnd ℂ w * z‖).prod <
        (P.roots.map fun w : ℂ ↦ ‖z - w‖).prod :=
      multiset_prod_lt_prod P.roots (fun _ _ ↦ norm_nonneg _) hle_fac hpos_den
        ⟨w₀, hw₀_mem, hlt_w₀⟩
    have hmap1 : (P.roots.map fun w : ℂ ↦ ‖(1 - C (starRingEnd ℂ w) * X).eval z‖).prod =
        (P.roots.map fun w : ℂ ↦ ‖1 - starRingEnd ℂ w * z‖).prod :=
      congrArg Multiset.prod (Multiset.map_congr rfl fun w _ ↦ by simp)
    have hmap2 : (P.roots.map fun w : ℂ ↦ ‖(X - C w).eval z‖).prod =
        (P.roots.map fun w : ℂ ↦ ‖z - w‖).prod :=
      congrArg Multiset.prod (Multiset.map_congr rfl fun w _ ↦ by simp)
    calc
      ‖(Polynomial.circleStar (n + 1) P).eval z‖
          = ‖P.leadingCoeff‖ * (P.roots.map fun w : ℂ ↦ ‖1 - starRingEnd ℂ w * z‖).prod := by
            rw [hstar_fac, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_multiset_prod, norm_mul, Complex.norm_conj, norm_multiset_prod_eq]
            simp only [Multiset.map_map, Function.comp_def, hmap1]
      _ < ‖P.leadingCoeff‖ * (P.roots.map fun w : ℂ ↦ ‖z - w‖).prod :=
          mul_lt_mul_of_pos_left hprod_lt hpos_lc
      _ = ‖P.eval z‖ := by
          conv_rhs => rw [hfac]
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, norm_mul,
            norm_multiset_prod_eq]
          simp only [Multiset.map_map, Function.comp_def, hmap2]

theorem IsRKHSPoly.eval_ne_zero_of_norm_lt_one {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P)
    {z : ℂ} (hz : ‖z‖ < 1) : P.eval z ≠ 0 :=
  ((hermiteBiehler_iff_no_zeros_ball_exists_ext hP.natDegree_eq).mp hP.2.1).1 z hz

theorem IsRKHSPoly.eval_ne_zero_closedBall {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : P.eval z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact hP.eval_ne_zero_of_norm_lt_one hlt
  · exact hP.eval_circle_ne_zero ⟨z, mem_sphere_zero_iff_norm.mpr heq⟩

theorem IsRKHSPoly.exists_root_ext {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) :
    ∃ z : ℂ, 1 < ‖z‖ ∧ P.eval z = 0 :=
  ((hermiteBiehler_iff_no_zeros_ball_exists_ext hP.natDegree_eq).mp hP.2.1).2

theorem IsRKHSPoly.norm_gt_on_ext {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) {z : ℂ}
    (hz : 1 < ‖z‖) :
    ‖P.eval z‖ < ‖(Polynomial.circleStar (n + 1) P).eval z‖ := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let w : ℂ := (starRingEnd ℂ z)⁻¹
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_inv, Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ hz
  have hstar_eq : (Polynomial.circleStar (n + 1) P).eval z =
      z ^ (n + 1) * starRingEnd ℂ (P.eval w) :=
    Polynomial.eval_circleStar_eq_pow_mul_conj_eval (n + 1) hP.degree_eq.le hz_ne
  have hdouble_eq : P.eval z =
      z ^ (n + 1) * starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) := by
    have hdeg_star : (Polynomial.circleStar (n + 1) P).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_circleStar_le (n + 1) P
    calc
      P.eval z = (Polynomial.circleStar (n + 1) (Polynomial.circleStar (n + 1) P)).eval z := by
        rw [Polynomial.circleStar_circleStar hP.degree_eq.le]
      _ = z ^ (n + 1) * starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) :=
        Polynomial.eval_circleStar_eq_pow_mul_conj_eval (n + 1) hdeg_star hz_ne
  rw [hdouble_eq, hstar_eq, norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj]
  exact mul_lt_mul_of_pos_left (hP.hermiteBiehler hw_lt) (pow_pos (norm_pos_iff.mpr hz_ne) (n + 1))

theorem IsRKHSPoly.norm_eval_circleStar_circle {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P)
    (z : Circle) :
    ‖(Polynomial.circleStar (n + 1) P).eval (z : ℂ)‖ = ‖P.eval (z : ℂ)‖ := by
  rw [Polynomial.eval_circleStar_circle (n + 1) hP.degree_eq.le z, norm_mul, norm_pow,
    Circle.norm_coe, one_pow, one_mul, Complex.norm_conj]

theorem IsRKHSPoly.circleStar_eval_ne_zero_of_one_le_norm {n : ℕ} {P : ℂ[X]}
    (hP : IsRKHSPoly n P) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (Polynomial.circleStar (n + 1) P).eval z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact norm_ne_zero_iff.mp ((norm_nonneg _).trans_lt (hP.norm_gt_on_ext hlt)).ne'
  · have hzc : ‖(Polynomial.circleStar (n + 1) P).eval z‖ = ‖P.eval z‖ :=
      hP.norm_eval_circleStar_circle ⟨z, mem_sphere_zero_iff_norm.mpr heq.symm⟩
    exact norm_ne_zero_iff.mp (hzc ▸ norm_ne_zero_iff.mpr (hP.eval_ne_zero_closedBall heq.ge))

theorem IsRKHSPoly.smul_unit {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (θ : ℝ) :
    IsRKHSPoly n (C (Complex.exp (Complex.I * θ)) * P) := by
  let α : ℂ := Complex.exp (Complex.I * θ)
  have hα_norm : ‖α‖ = 1 := by simp [α]
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  refine ⟨?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · rw [Polynomial.natDegree_C_mul hα_ne, hP.natDegree_eq]
  · rw [Polynomial.circleStar_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, norm_mul, norm_mul, Complex.norm_conj, hα_norm,
      one_mul, one_mul]
    exact hP.hermiteBiehler hz
  · rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hα_ne (hP.eval_circle_ne_zero z)

/-- Concrete non-degenerate witness showing `IsRKHSPoly n` is inhabited for every `n : ℕ`. -/
theorem isRKHSPoly_C_two_add_X_pow (n : ℕ) : IsRKHSPoly n (C 2 + X ^ (n + 1)) := by
  let P : ℂ[X] := C 2 + X ^ (n + 1)
  have hdeg : P.natDegree = n + 1 := by
    have hlt : (C (2 : ℂ)).degree < (X ^ (n + 1) : ℂ[X]).degree :=
      Polynomial.degree_C_le.trans_lt
        (by rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.succ_pos n)
    rw [show P = X ^ (n + 1) + C 2 by ring, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hstar : Polynomial.circleStar (n + 1) P = 1 + C 2 * X ^ (n + 1) := by
    ext k
    rw [Polynomial.coeff_circleStar]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [P, Polynomial.coeff_X_pow, map_ofNat]
    · rcases eq_or_ne k (n + 1) with rfl | hkn
      · simp [P, Polynomial.coeff_one, map_ofNat]
      · simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
          Polynomial.coeff_one, Polynomial.coeff_C_mul]
        split_ifs with h1 <;> simp_all [Nat.sub_eq_iff_eq_add]
  refine ⟨hdeg, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · let w : ℂ := z ^ (n + 1)
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero n)
    have hdiff : ‖(2 : ℂ) + w‖ ^ 2 - ‖(1 : ℂ) + 2 * w‖ ^ 2 = 3 * (1 - ‖w‖ ^ 2) := by
      have hsq : ∀ u : ℂ, ((‖u‖ ^ 2 : ℝ) : ℂ) = u * starRingEnd ℂ u := fun u ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one,
        hsq (2 + w), hsq (1 + 2 * w), hsq w, map_add, map_mul, map_ofNat, map_one]
      ring
    have hpos : 0 < 3 * (1 - ‖w‖ ^ 2) := by nlinarith [norm_nonneg w]
    have hlt_sq : ‖(1 : ℂ) + 2 * w‖ ^ 2 < ‖(2 : ℂ) + w‖ ^ 2 := by linarith
    have hlt : ‖(1 : ℂ) + 2 * w‖ < ‖(2 : ℂ) + w‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt_sq
    simpa [P, hstar, w] using hlt
  · intro h0
    have heq : (z : ℂ) ^ (n + 1) = -2 := by
      have h1 : (2 : ℂ) + (z : ℂ) ^ (n + 1) = 0 := by simpa [P] using h0
      exact eq_neg_of_add_eq_zero_right h1
    have hnorm := congrArg norm heq
    rw [norm_pow, Circle.norm_coe, one_pow, norm_neg] at hnorm
    norm_num at hnorm

/-! ### Section 2: The Weighted Inner Product `rkhsInner` -/

/-- Weighted `L²` inner product on the unit circle with density `|P(e^{2πit})|⁻²`. -/
@[expose] noncomputable def rkhsInner (P Q R : ℂ[X]) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
      starRingEnd ℂ (R.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
      ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)

theorem rkhsInner_def (P Q R : ℂ[X]) :
    rkhsInner P Q R =
      ∫ t in (0 : ℝ)..1,
        Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
          starRingEnd ℂ (R.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
          ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ) :=
  rfl

private lemma circleMap_zero_one_eq_exp (θ : ℝ) :
    circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by
  simp [circleMap_zero]

/-- `Real.circleAverage` representation of `rkhsInner`. -/
theorem rkhsInner_eq_circleAverage (P Q R : ℂ[X]) :
    rkhsInner P Q R =
      Real.circleAverage (fun z : ℂ ↦
        Q.eval z * starRingEnd ℂ (R.eval z) / ((‖P.eval z‖ ^ 2 : ℝ) : ℂ)) 0 1 := by
  rw [rkhsInner_def, Real.circleAverage_def]
  have harg : ∀ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
      circleMap 0 1 (2 * Real.pi * t) := fun t ↦ by
    rw [circleMap_zero_one_eq_exp]
    congr 1
    push_cast
    ring
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_left (f := fun θ : ℝ ↦
      Q.eval (circleMap 0 1 θ) * starRingEnd ℂ (R.eval (circleMap 0 1 θ)) /
        ((‖P.eval (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ)) Real.two_pi_pos.ne']
  simp

/-- `AddCircle (1 : ℝ)` integral representation of `rkhsInner`. -/
theorem rkhsInner_eq_integral_addCircle (P Q R : ℂ[X]) :
    rkhsInner P Q R =
      ∫ x : AddCircle (1 : ℝ),
        Q.eval (AddCircle.toCircle x : ℂ) *
          starRingEnd ℂ (R.eval (AddCircle.toCircle x : ℂ)) /
          ((‖P.eval (AddCircle.toCircle x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [rkhsInner_def, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [← coe_toCircle_coe_eq_exp]
  simpa only [zero_add] using AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ)
    (fun x : AddCircle (1 : ℝ) ↦
      Q.eval (AddCircle.toCircle x : ℂ) *
        starRingEnd ℂ (R.eval (AddCircle.toCircle x : ℂ)) /
        ((‖P.eval (AddCircle.toCircle x : ℂ)‖ ^ 2 : ℝ) : ℂ))

private lemma rkhsInner_integrable {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (Q R : ℂ[X]) :
    IntervalIntegrable (fun t : ℝ ↦
      Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
        starRingEnd ℂ (R.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
        ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)) volume 0 1 := by
  have hcont_exp : Continuous (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t)) := by
    fun_prop
  have hcont_den : Continuous (fun t : ℝ ↦
      ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)) := by
    fun_prop
  have hden_ne : ∀ t : ℝ,
      ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro t
    have hz : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hpe : P.eval (Complex.exp (2 * Real.pi * Complex.I * t)) ≠ 0 :=
      hP ⟨_, mem_sphere_zero_iff_norm.mpr hz⟩
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hpe))
  exact (((Q.continuous.comp hcont_exp).mul
    (continuous_star.comp (R.continuous.comp hcont_exp))).div hcont_den hden_ne).intervalIntegrable
    0 1

@[simp, grind =]
theorem rkhsInner_zero_left (P R : ℂ[X]) : rkhsInner P 0 R = 0 := by
  simp [rkhsInner_def]

@[simp, grind =]
theorem rkhsInner_zero_right (P Q : ℂ[X]) : rkhsInner P Q 0 = 0 := by
  simp [rkhsInner_def]

@[simp, grind =]
theorem rkhsInner_neg_left (P Q R : ℂ[X]) : rkhsInner P (-Q) R = -rkhsInner P Q R := by
  simp [rkhsInner_def, neg_mul, neg_div, intervalIntegral.integral_neg]

@[simp, grind =]
theorem rkhsInner_neg_right (P Q R : ℂ[X]) : rkhsInner P Q (-R) = -rkhsInner P Q R := by
  simp [rkhsInner_def, mul_neg, neg_div, intervalIntegral.integral_neg]

@[simp, grind =]
theorem rkhsInner_C_mul_left (P : ℂ[X]) (c : ℂ) (Q R : ℂ[X]) :
    rkhsInner P (C c * Q) R = c * rkhsInner P Q R := by
  simp only [rkhsInner_def, Polynomial.eval_mul, Polynomial.eval_C]
  have hfun : (fun t : ℝ ↦
      c * Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
        starRingEnd ℂ (R.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
        ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)) =
      fun t : ℝ ↦
        c * (Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
          starRingEnd ℂ (R.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
          ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)) := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]

@[simp, grind =]
theorem rkhsInner_C_mul_right (P : ℂ[X]) (c : ℂ) (Q R : ℂ[X]) :
    rkhsInner P Q (C c * R) = starRingEnd ℂ c * rkhsInner P Q R := by
  simp only [rkhsInner_def, Polynomial.eval_mul, Polynomial.eval_C, map_mul]
  have hfun : (fun t : ℝ ↦
      Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
        (starRingEnd ℂ c * starRingEnd ℂ (R.eval (Complex.exp (2 * Real.pi * Complex.I * t)))) /
        ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)) =
      fun t : ℝ ↦
        starRingEnd ℂ c *
          (Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
            starRingEnd ℂ (R.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
            ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)) := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]

@[simp, grind =]
theorem rkhsInner_smul_left (P : ℂ[X]) (c : ℂ) (Q R : ℂ[X]) :
    rkhsInner P (c • Q) R = c * rkhsInner P Q R := by
  rw [Polynomial.smul_eq_C_mul, rkhsInner_C_mul_left]

@[simp, grind =]
theorem rkhsInner_smul_right (P : ℂ[X]) (c : ℂ) (Q R : ℂ[X]) :
    rkhsInner P Q (c • R) = starRingEnd ℂ c * rkhsInner P Q R := by
  rw [Polynomial.smul_eq_C_mul, rkhsInner_C_mul_right]

theorem rkhsInner_conj_symm (P Q R : ℂ[X]) :
    starRingEnd ℂ (rkhsInner P Q R) = rkhsInner P R Q := by
  rw [rkhsInner_def, rkhsInner_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [map_div₀, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

theorem rkhsInner_add_left {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (Q₁ Q₂ R : ℂ[X]) :
    rkhsInner P (Q₁ + Q₂) R = rkhsInner P Q₁ R + rkhsInner P Q₂ R := by
  simp only [rkhsInner_def, Polynomial.eval_add, add_mul, add_div]
  exact intervalIntegral.integral_add (rkhsInner_integrable hP Q₁ R)
    (rkhsInner_integrable hP Q₂ R)

theorem rkhsInner_add_right {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (Q R₁ R₂ : ℂ[X]) :
    rkhsInner P Q (R₁ + R₂) = rkhsInner P Q R₁ + rkhsInner P Q R₂ := by
  simp only [rkhsInner_def, Polynomial.eval_add, map_add, mul_add, add_div]
  exact intervalIntegral.integral_add (rkhsInner_integrable hP Q R₁)
    (rkhsInner_integrable hP Q R₂)

theorem rkhsInner_sub_left {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (Q₁ Q₂ R : ℂ[X]) :
    rkhsInner P (Q₁ - Q₂) R = rkhsInner P Q₁ R - rkhsInner P Q₂ R := by
  rw [sub_eq_add_neg, rkhsInner_add_left hP, rkhsInner_neg_left, ← sub_eq_add_neg]

theorem rkhsInner_sub_right {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (Q R₁ R₂ : ℂ[X]) :
    rkhsInner P Q (R₁ - R₂) = rkhsInner P Q R₁ - rkhsInner P Q R₂ := by
  rw [sub_eq_add_neg, rkhsInner_add_right hP, rkhsInner_neg_right, ← sub_eq_add_neg]

theorem rkhsInner_sum_left {ι : Type*} {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (s : Finset ι) (Q : ι → ℂ[X]) (R : ℂ[X]) :
    rkhsInner P (∑ i ∈ s, Q i) R = ∑ i ∈ s, rkhsInner P (Q i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, rkhsInner_add_left hP, ih]

theorem rkhsInner_sum_right {ι : Type*} {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (s : Finset ι) (Q : ℂ[X]) (R : ι → ℂ[X]) :
    rkhsInner P Q (∑ i ∈ s, R i) = ∑ i ∈ s, rkhsInner P Q (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, rkhsInner_add_right hP, ih]

theorem rkhsInner_C_exp_mul (P Q R : ℂ[X]) (θ : ℝ) :
    rkhsInner (C (Complex.exp (Complex.I * θ)) * P) Q R = rkhsInner P Q R := by
  simp only [rkhsInner_def, Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
  congr 1; ext t
  have hnorm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by simp
  rw [hnorm, one_mul]

theorem rkhsInner_self_im {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0) (Q : ℂ[X]) :
    (rkhsInner P Q Q).im = 0 := by
  have hint := rkhsInner_integrable hP Q Q
  rw [rkhsInner_def]
  have him := (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  simp only [Complex.imCLM_apply] at him
  rw [him]
  have hzero : ∀ t : ℝ,
      (Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
        starRingEnd ℂ (Q.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
        ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)).im = 0 := fun t ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_im]
  simp_rw [hzero]
  simp

theorem rkhsInner_self_re_nonneg {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (Q : ℂ[X]) :
    0 ≤ (rkhsInner P Q Q).re := by
  have hint := rkhsInner_integrable hP Q Q
  rw [rkhsInner_def]
  have hre := (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  simp only [Complex.reCLM_apply] at hre
  rw [hre]
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
  positivity

theorem rkhsInner_self_re_pos {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0) {Q : ℂ[X]}
    (hQ : Q ≠ 0) :
    0 < (rkhsInner P Q Q).re := by
  have hint := rkhsInner_integrable hP Q Q
  rw [rkhsInner_def]
  have hre := (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  simp only [Complex.reCLM_apply] at hre
  rw [hre]
  let g : ℝ → ℝ := fun t ↦
    ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 /
      ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2
  have hg_eq : (fun t : ℝ ↦
      (Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
        starRingEnd ℂ (Q.eval (Complex.exp (2 * Real.pi * Complex.I * t))) /
        ((‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 : ℝ) : ℂ)).re) = g := by
    ext t
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
  have hcont_exp : Continuous (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t)) := by
    fun_prop
  have hden_ne : ∀ t : ℝ, ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 ≠ 0 := by
    intro t
    have hz : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hP ⟨_, mem_sphere_zero_iff_norm.mpr hz⟩))
  have hg_cont : Continuous g := by
    have hnum : Continuous (fun t : ℝ ↦ ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) :=
      ((Q.continuous.comp hcont_exp).norm).pow 2
    have hden : Continuous (fun t : ℝ ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) :=
      ((P.continuous.comp hcont_exp).norm).pow 2
    exact hnum.div hden hden_ne
  have hpos_pt : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, 0 < g t₀ := by
    have hinj : InjOn (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t)) (Set.Ico 0 1) := by
      intro a ha b hb hab
      dsimp only at hab
      have hcoe := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
        ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩).mp
      apply hcoe
      apply AddCircle.injective_toCircle one_ne_zero
      ext1
      rw [coe_toCircle_coe_eq_exp, coe_toCircle_coe_eq_exp, hab]
    have hinf : ((fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t)) '' Set.Ico 0 1).Infinite :=
      (Set.Ico_infinite zero_lt_one).image hinj
    obtain ⟨z₀, ⟨t₀, ht₀, rfl⟩, hz₀⟩ :=
      (hinf.sdiff (Q.roots.toFinset.finite_toSet)).nonempty
    have hQ_ne : Q.eval (Complex.exp (2 * Real.pi * Complex.I * t₀)) ≠ 0 := fun h0 ↦
      hz₀ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr h0)))
    refine ⟨t₀, ⟨ht₀.1, ht₀.2.le⟩, div_pos (sq_pos_of_pos (norm_pos_iff.mpr hQ_ne)) ?_⟩
    exact lt_of_le_of_ne (sq_nonneg _) (hden_ne t₀).symm
  rcases hpos_pt with ⟨t₀, ht₀, hgt₀⟩
  rw [hg_eq]
  exact intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn
    (fun t _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨t₀, ht₀, hgt₀⟩

theorem rkhsInner_self_eq_zero_iff {P : ℂ[X]} (hP : ∀ z : Circle, P.eval (z : ℂ) ≠ 0)
    (Q : ℂ[X]) :
    rkhsInner P Q Q = 0 ↔ Q = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hQ ↦ by simp [hQ]⟩
  by_contra hQ
  have hpos := rkhsInner_self_re_pos hP hQ
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2606_02299
