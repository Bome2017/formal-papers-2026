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

public import Papers.arxiv_2606_02299.OPUCFiniteSupport

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# OPUC Reality, Hermite–Biehler Bound, Termination Sign, and Christoffel–Darboux

This module establishes the general properties of orthogonal polynomials on the unit circle
used in the sign-uncertainty proof: real coefficients under conjugation invariance, the
Hermite–Biehler inequality on the open unit disk, the exact termination reversal identity
together with the `dirac (-1)` counterexample to `\Phi_m^* = (-1)^m \Phi_m`, and orthonormal
polynomials `opucVarphi` / `opucVarphiStar` with the OPUC Christoffel–Darboux identity.

## Main declarations

* Conjugation-symmetry reality:
  `Papers.«arxiv-2606.02299».circlePolyInner_map_conj`,
  `Papers.«arxiv-2606.02299».opucPhi_map_starRingEnd_eq`,
  `Papers.«arxiv-2606.02299».opucPhi_coeff_im_eq_zero`,
  `Papers.«arxiv-2606.02299».opucPhiStar_map_starRingEnd_eq`,
  `Papers.«arxiv-2606.02299».opucPhiStar_coeff_im_eq_zero`,
  `Papers.«arxiv-2606.02299».verblunskyAlpha_im_eq_zero`.
* Hermite–Biehler inequality:
  `Papers.«arxiv-2606.02299».circleStar_mul`,
  `Papers.«arxiv-2606.02299».norm_eval_lt_circleStar_of_roots_lt_one`,
  `Papers.«arxiv-2606.02299».norm_opucPhi_eval_lt_norm_opucPhiStar_eval`.
* Exact termination reversal identity and counterexample:
  `Papers.«arxiv-2606.02299».opucPhiStar_eq_conj_eval_zero_mul_opucPhi_of_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_eq_neg_one_pow_ncard_of_map_inv_of_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_eq_neg_one_pow_sub_ncard_of_map_inv_of_encard`,
  `Papers.«arxiv-2606.02299».opucPhiStar_dirac_neg_one`.
* Orthonormal polynomials and Christoffel–Darboux identity:
  `Papers.«arxiv-2606.02299».opucVarphi`, `Papers.«arxiv-2606.02299».opucVarphiStar`,
  `Papers.«arxiv-2606.02299».opucVarphi_orthonormal`,
  `Papers.«arxiv-2606.02299».norm_opucVarphi_eval_lt_norm_opucVarphiStar_eval`,
  `Papers.«arxiv-2606.02299».opucVarphiStar_eval_ne_zero_of_norm_le_one`,
  `Papers.«arxiv-2606.02299».opucVarphi_map_starRingEnd_eq`,
  `Papers.«arxiv-2606.02299».opucVarphiStar_map_starRingEnd_eq`,
  `Papers.«arxiv-2606.02299».opuc_christoffel_darboux`.

## Source correspondence

* Lemma `\ref{lem:properties of orthogonal polynomials}` parts (i)–(iii) (`arXiv:2606.02299v1`):
  conjugation-symmetry reality, Hermite–Biehler inequality on the unit disk, and OPUC
  Christoffel–Darboux identity.
* Remark `\ref{rem:properties-of-opuc-for-trivial-measures}` (`arXiv:2606.02299v1`): range of
  validity under finite support `#supp(μ) = m` and exact reversal formula at `n = m`.

## Formalization Notes

* Remark `\ref{rem:properties-of-opuc-for-trivial-measures}` (`arXiv:2606.02299v1`, lines 853–855)
  claims `\Phi_m^*(z) = (-1)^m \Phi_m(z)` under `d\mu(z) = d\mu(\overline{z})` and
  `#\supp(\mu) = m`. That sign fails whenever `-1 \in \supp(\mu)`: the exact sign is
  `(-1)^{|\{1\} \cap \supp(\mu)|} = (-1)^{m - |\{-1\} \cap \supp(\mu)|}`
  (`opucPhiStar_eq_neg_one_pow_ncard_of_map_inv_of_encard`,
  `opucPhiStar_eq_neg_one_pow_sub_ncard_of_map_inv_of_encard`), with minimal counterexample
  `μ = Measure.dirac (-1 : Circle)` (`opucPhiStar_dirac_neg_one`).
-/

public section

namespace Papers.arxiv_2606_02299

open Finset MeasureTheory Polynomial
open scoped ComplexOrder ComplexConjugate

/-! ### Conjugation-symmetry reality -/

/-- For an inversion-invariant finite measure on `Circle`, `circlePolyInner` commutes with
coefficientwise complex conjugation up to complex conjugation of the scalar result. -/
theorem circlePolyInner_map_conj {μ : Measure Circle}
    (hinv : μ.map Inv.inv = μ) (p q : ℂ[X]) :
    circlePolyInner μ (p.map (starRingEnd ℂ)) (q.map (starRingEnd ℂ)) =
      starRingEnd ℂ (circlePolyInner μ p q) := by
  have : μ.IsInvInvariant := ⟨hinv⟩
  rw [circlePolyInner_def, circlePolyInner_def, ← integral_conj]
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [← MeasureTheory.integral_inv_eq_self _ μ]
  congr 1; ext z
  have hconj : ((z⁻¹ : Circle) : ℂ) = starRingEnd ℂ (z : ℂ) := Circle.coe_inv_eq_conj z
  rw [hconj, eval_map_apply, eval_map_apply, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm]

/-- If `μ.map Inv.inv = μ` and `(n : ℕ∞) ≤ μ.support.encard`, then `opucPhi μ n` is fixed by
coefficientwise complex conjugation. -/
theorem opucPhi_map_starRingEnd_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (opucPhi μ n).map (starRingEnd ℂ) = opucPhi μ n := by
  refine opucPhi_unique_of_le_encard hn ((opucPhi_monic μ n).map _) ?_ ?_
  · rw [degree_map_eq_of_leadingCoeff_ne_zero]
    · exact degree_opucPhi μ n
    · rw [(opucPhi_monic μ n).leadingCoeff, map_one]; exact one_ne_zero
  · intro k hk
    have hxk : (X ^ k : ℂ[X]).map (starRingEnd ℂ) = X ^ k := by simp
    rw [← hxk, circlePolyInner_map_conj hinv, opucPhi_orthog_X_pow_of_le_encard hn hk, map_zero]

/-- If `μ.map Inv.inv = μ` and `(n : ℕ∞) ≤ μ.support.encard`, every coefficient of `opucPhi μ n`
is real. -/
theorem opucPhi_coeff_im_eq_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (k : ℕ) :
    ((opucPhi μ n).coeff k).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff k) (opucPhi_map_starRingEnd_eq hinv hn)
  simpa [coeff_map] using h

/-- If `μ.map Inv.inv = μ` and `(n : ℕ∞) ≤ μ.support.encard`, `opucPhiStar μ n` is fixed by
coefficientwise complex conjugation. -/
theorem opucPhiStar_map_starRingEnd_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (opucPhiStar μ n).map (starRingEnd ℂ) = opucPhiStar μ n := by
  ext k
  simp only [coeff_map, opucPhiStar_def, coeff_circleStar]
  split_ifs with hk
  · rw [RingHomCompTriple.comp_apply, RingHom.id_apply, ← coeff_map,
      opucPhi_map_starRingEnd_eq hinv hn]
  · simp

/-- If `μ.map Inv.inv = μ` and `(n : ℕ∞) ≤ μ.support.encard`, every coefficient of `opucPhiStar μ n`
is real. -/
theorem opucPhiStar_coeff_im_eq_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (k : ℕ) :
    ((opucPhiStar μ n).coeff k).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff k) (opucPhiStar_map_starRingEnd_eq hinv hn)
  simpa [coeff_map] using h

/-- If `μ.map Inv.inv = μ` and `(n : ℕ∞) ≤ μ.support.encard`, `verblunskyAlpha μ n` is real. -/
theorem verblunskyAlpha_im_eq_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (verblunskyAlpha μ n).im = 0 := by
  rw [verblunskyAlpha_def, ← coeff_zero_eq_eval_zero]
  exact opucPhi_coeff_im_eq_zero hinv hn 0

/-! ### Multiplicativity of `circleStar` and Hermite–Biehler inequality -/

private lemma eq_of_eval_nat_eq {p q : ℂ[X]}
    (h : ∀ k : ℕ, p.eval ((k + 1 : ℕ) : ℂ) = q.eval ((k + 1 : ℕ) : ℂ)) : p = q := by
  by_contra hne
  let r : ℂ[X] := p - q
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset ℂ := (Finset.range (r.natDegree + 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ))
  have hs_card : s.card = r.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ fun a b hab ↦ by
      have : a + 1 = b + 1 := Nat.cast_injective hab
      omega, Finset.card_range]
  have hs_sub : s ⊆ r.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hr_ne, IsRoot.def]
    have hk := h k
    push_cast at hk
    simp [r, hk]
  have hle : r.natDegree + 1 ≤ r.natDegree := by
    calc
      r.natDegree + 1 = s.card := hs_card.symm
      _ ≤ r.roots.toFinset.card := Finset.card_le_card hs_sub
      _ ≤ r.roots.card := Multiset.toFinset_card_le _
      _ ≤ r.natDegree := Polynomial.card_roots' r
  omega

/-- Multiplicativity of `circleStar` with respect to polynomial degree bounds. -/
theorem circleStar_mul {d₁ d₂ : ℕ} {p q : ℂ[X]}
    (hp : p.degree ≤ (d₁ : WithBot ℕ)) (hq : q.degree ≤ (d₂ : WithBot ℕ)) :
    circleStar (d₁ + d₂) (p * q) = circleStar d₁ p * circleStar d₂ q := by
  refine eq_of_eval_nat_eq fun k ↦ ?_
  have hw : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hpq : (p * q).degree ≤ ((d₁ + d₂ : ℕ) : WithBot ℕ) :=
    (degree_mul_le p q).trans (by simpa [Nat.cast_add] using add_le_add hp hq)
  rw [eval_circleStar_eq_pow_mul_conj_eval (d₁ + d₂) hpq hw]
  simp only [eval_mul]
  rw [eval_circleStar_eq_pow_mul_conj_eval d₁ hp hw,
    eval_circleStar_eq_pow_mul_conj_eval d₂ hq hw, map_mul, pow_add]
  ring

private lemma circleStar_multiset_prod_X_sub_C (s : Multiset ℂ) :
    circleStar s.card (s.map (fun w ↦ X - C w)).prod =
      (s.map (fun w ↦ 1 - C (starRingEnd ℂ w) * X)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons w s ih =>
    have hdeg1 : (X - C w : ℂ[X]).degree ≤ (1 : WithBot ℕ) := by rw [degree_X_sub_C]
    have hdeg2 : (s.map (fun a ↦ X - C a)).prod.degree ≤ (s.card : WithBot ℕ) := by
      refine (degree_multiset_prod_le _).trans ?_
      rw [Multiset.map_map]
      have hcongr : Multiset.map (degree ∘ fun a ↦ X - C a) s = s.map (fun _ ↦ (1 : WithBot ℕ)) :=
        Multiset.map_congr rfl fun a _ ↦ by simp [degree_X_sub_C]
      rw [hcongr]
      simp
    have h1 : circleStar 1 (X - C w) = 1 - C (starRingEnd ℂ w) * X := by
      ext k; rw [coeff_circleStar]; rcases k with _ | _ | k <;> simp [coeff_one]
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, add_comm s.card 1,
      circleStar_mul (d₁ := 1) (d₂ := s.card) hdeg1 hdeg2, h1, ih]

private lemma normSq_one_sub_conj_mul_sub_normSq_sub (w z : ℂ) :
    ‖1 - starRingEnd ℂ w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma multiset_prod_norm_sub_lt_prod {r : Multiset ℂ} (hr0 : r ≠ 0) {z : ℂ}
    (hpos_prod : ∀ w ∈ r, ‖z - w‖ < ‖1 - starRingEnd ℂ w * z‖) :
    (r.map (fun w ↦ ‖z - w‖)).prod < (r.map (fun w ↦ ‖1 - starRingEnd ℂ w * z‖)).prod := by
  induction r using Multiset.induction_on with
  | empty => exact absurd rfl hr0
  | @cons w s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have h1 : ‖z - w‖ < ‖1 - starRingEnd ℂ w * z‖ := hpos_prod w (Multiset.mem_cons_self w s)
    by_cases hs0 : s = 0
    · subst hs0; simpa using h1
    · have ih' := ih hs0 (fun x hx ↦ hpos_prod x (Multiset.mem_cons_of_mem hx))
      have hs_nonneg : 0 ≤ (s.map (fun a ↦ ‖z - a‖)).prod :=
        Multiset.prod_nonneg fun t ht ↦ by
          rcases Multiset.mem_map.mp ht with ⟨a, _, rfl⟩; exact norm_nonneg _
      calc
        ‖z - w‖ * (s.map (fun a ↦ ‖z - a‖)).prod
            ≤ ‖1 - starRingEnd ℂ w * z‖ * (s.map (fun a ↦ ‖z - a‖)).prod :=
              mul_le_mul_of_nonneg_right h1.le hs_nonneg
        _ < ‖1 - starRingEnd ℂ w * z‖ * (s.map (fun a ↦ ‖1 - starRingEnd ℂ a * z‖)).prod :=
              mul_lt_mul_of_pos_left ih' ((norm_nonneg _).trans_lt h1)

/-- Hermite–Biehler inequality for any monic polynomial `p : ℂ[X]` of positive degree whose roots
all lie strictly inside the open unit disk. -/
theorem norm_eval_lt_circleStar_of_roots_lt_one {p : ℂ[X]} (hpm : p.Monic) (hp0 : 1 ≤ p.natDegree)
    (hroots : ∀ w : ℂ, p.eval w = 0 → ‖w‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖p.eval z‖ < ‖(circleStar p.natDegree p).eval z‖ := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hp_eq : p = (p.roots.map (fun w ↦ X - C w)).prod := hsplits.eq_prod_roots_of_monic hpm
  have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hroots_ne : p.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hcard; omega
  have hstar_eq : circleStar p.natDegree p =
      (p.roots.map (fun w ↦ 1 - C (starRingEnd ℂ w) * X)).prod := by
    have hcs := circleStar_multiset_prod_X_sub_C p.roots
    rwa [hcard, ← hp_eq] at hcs
  have heval_p : ‖p.eval z‖ = (p.roots.map (fun w ↦ ‖z - w‖)).prod := by
    conv_lhs => rw [hp_eq, eval_multiset_prod, Multiset.map_map]; simp
  have heval_star : ‖(circleStar p.natDegree p).eval z‖ =
      (p.roots.map (fun w ↦ ‖1 - starRingEnd ℂ w * z‖)).prod := by
    rw [hstar_eq, eval_multiset_prod, Multiset.map_map]; simp
  rw [heval_p, heval_star]
  refine multiset_prod_norm_sub_lt_prod hroots_ne fun w hw ↦ ?_
  have hw_lt : ‖w‖ < 1 := hroots w (isRoot_of_mem_roots hw)
  have hsq_z : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hsq_w : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hdiff : 0 < ‖1 - starRingEnd ℂ w * z‖ ^ 2 - ‖z - w‖ ^ 2 := by
    rw [normSq_one_sub_conj_mul_sub_normSq_sub]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- Hermite–Biehler inequality for `opucPhi μ n`: if `1 ≤ n` and `(n : ℕ∞) < μ.support.encard`,
then `‖(opucPhi μ n).eval z‖ < ‖(opucPhiStar μ n).eval z‖` for all `‖z‖ < 1`. -/
theorem norm_opucPhi_eval_lt_norm_opucPhiStar_eval {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℕ∞) < μ.support.encard) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(opucPhi μ n).eval z‖ < ‖(opucPhiStar μ n).eval z‖ := by
  have hnd : (opucPhi μ n).natDegree = n :=
    natDegree_eq_of_degree_eq_some (degree_opucPhi μ n)
  have hstar : opucPhiStar μ n = circleStar (opucPhi μ n).natDegree (opucPhi μ n) := by
    rw [opucPhiStar_def, hnd]
  rw [hstar]
  exact norm_eval_lt_circleStar_of_roots_lt_one (opucPhi_monic μ n) (by simpa [hnd] using hn1)
    (fun w hw ↦ opucPhi_eval_root_norm_lt_one_of_lt_encard hn hw) hz

/-! ### Exact reversal identity at termination and `dirac (-1)` counterexample -/

/-- Exact reversal identity at termination for any finite-support measure:
`opucPhiStar μ m = C (starRingEnd ℂ (verblunskyAlpha μ m)) * opucPhi μ m`. -/
theorem opucPhiStar_eq_conj_eval_zero_mul_opucPhi_of_encard {μ : Measure Circle}
    [IsFiniteMeasure μ] {m : ℕ} (hm : μ.support.encard = (m : ℕ∞)) :
    opucPhiStar μ m = C (starRingEnd ℂ (verblunskyAlpha μ m)) * opucPhi μ m := by
  classical
  have hfin : μ.support.Finite := Set.encard_lt_top_iff.mp (hm ▸ ENat.natCast_lt_top m)
  let S : Finset Circle := hfin.toFinset
  have hS : (S : Set Circle) = μ.support := hfin.coe_toFinset
  have hcard : S.card = m := Nat.cast_injective (hm ▸ hfin.encard_eq_coe_toFinset_card).symm
  have hphi : opucPhi μ m = ∏ w ∈ S, (X - C (w : ℂ)) :=
    opucPhi_eq_prod_support_of_encard hS hcard
  have halpha : verblunskyAlpha μ m = ∏ w ∈ S, (-(w : ℂ)) := by
    rw [verblunskyAlpha_def, hphi, Polynomial.eval_prod]; simp [sub_eq_neg_add]
  have hstar_lin : ∀ w : Circle,
      circleStar 1 (X - C (w : ℂ)) = C (-starRingEnd ℂ (w : ℂ)) * (X - C (w : ℂ)) := fun w ↦ by
    have hcw : starRingEnd ℂ (w : ℂ) * (w : ℂ) = 1 := by rw [Complex.conj_mul']; simp
    ext k; rw [coeff_circleStar]; rcases k with _ | _ | k <;> simp [hcw, coeff_X]
  have hprod_star : ∀ T : Finset Circle,
      circleStar T.card (∏ w ∈ T, (X - C (w : ℂ))) =
        ∏ w ∈ T, C (-starRingEnd ℂ (w : ℂ)) * (X - C (w : ℂ)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert w T hw ih =>
      have hdeg1 : (X - C (w : ℂ)).degree ≤ (1 : WithBot ℕ) := by rw [degree_X_sub_C]
      have hdeg2 : (∏ u ∈ T, (X - C (u : ℂ))).degree ≤ (T.card : WithBot ℕ) := by
        rw [Polynomial.degree_prod_of_monic (f := fun u : Circle ↦ X - C (u : ℂ)) (s := T)
          fun u _ ↦ monic_X_sub_C (u : ℂ)]
        simp [degree_X_sub_C]
      rw [Finset.card_insert_of_notMem hw, Finset.prod_insert hw, Finset.prod_insert hw,
        add_comm T.card 1, circleStar_mul (d₁ := 1) (d₂ := T.card) hdeg1 hdeg2, hstar_lin w, ih]
  have hc : ∏ w ∈ S, C (-starRingEnd ℂ (w : ℂ)) = C (starRingEnd ℂ (∏ w ∈ S, -(w : ℂ))) := by
    simp [map_prod]
  conv_lhs => rw [opucPhiStar_def, hphi, ← hcard]
  rw [hprod_star S, Finset.prod_mul_distrib, hc, ← hphi, ← halpha]

private lemma inv_support_split_of_map_inv {μ : Measure Circle}
    (hinv : μ.map Inv.inv = μ) {m : ℕ}
    {S : Finset Circle} (hS : (S : Set Circle) = μ.support) (hcard : S.card = m) :
    (∏ w ∈ S, (-(w : ℂ))) = (-1 : ℂ) ^ ({(1 : Circle)} ∩ μ.support).ncard ∧
      ∃ k : ℕ, m = ({(1 : Circle)} ∩ μ.support).ncard +
        ({(-1 : Circle)} ∩ μ.support).ncard + 2 * k := by
  classical
  have hmemS : ∀ c : Circle, c ∈ S ↔ c ∈ μ.support := fun c ↦ by rw [← Finset.mem_coe, hS]
  have hS_inv : ∀ w ∈ S, w⁻¹ ∈ S := fun w hw ↦ by
    have hw_inv : w⁻¹ ∈ (μ.map (Homeomorph.inv Circle)).support := by
      rw [Measure.support_map_homeomorph μ (Homeomorph.inv Circle)]
      exact ⟨w, (hmemS w).mp hw, rfl⟩
    change w⁻¹ ∈ (μ.map Inv.inv).support at hw_inv
    rw [hinv] at hw_inv
    exact (hmemS _).mpr hw_inv
  let S_nc : Finset Circle := S.filter (fun w ↦ w ≠ 1 ∧ w ≠ -1)
  let S_pos : Finset Circle := S_nc.filter (fun w ↦ 0 < (w : ℂ).im)
  let S_neg : Finset Circle := S_nc.filter (fun w ↦ (w : ℂ).im < 0)
  have h_im_ne : ∀ w ∈ S_nc, (w : ℂ).im ≠ 0 := fun w hw him ↦ by
    have hw_mem := (Finset.mem_filter.mp hw).2
    have hn : Complex.normSq (w : ℂ) = 1 := Circle.normSq_coe w
    rw [Complex.normSq_apply, ← sq, ← sq, him] at hn
    rcases sq_eq_one_iff.mp (by linarith : (w : ℂ).re ^ 2 = 1) with h1 | hm1
    · exact hw_mem.1 (Circle.ext (Complex.ext h1 him))
    · exact hw_mem.2 (Circle.ext (Complex.ext (by simpa using hm1) (by simpa using him)))
  have h_inv_nc : ∀ w ∈ S_nc, w⁻¹ ∈ S_nc := fun w hw ↦ by
    rcases Finset.mem_filter.mp hw with ⟨hwS, hw1, hwm1⟩
    refine Finset.mem_filter.mpr ⟨hS_inv w hwS, fun h ↦ hw1 (inv_eq_one.mp h), fun h ↦ hwm1 ?_⟩
    simpa using congrArg Inv.inv h
  have hpart : S_nc = S_pos ∪ S_neg := by
    ext w; simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_or_gt_of_ne (h_im_ne w hw) with hlt | hgt
    exacts [Or.inr ⟨hw, hlt⟩, Or.inl ⟨hw, hgt⟩]
  have hdisj_pn : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun w hp hn ↦ by
    linarith [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hn).2]
  have hbij_cond : ∀ w ∈ S_neg, w⁻¹ ∈ S_pos := fun w hw ↦ Finset.mem_filter.mpr
    ⟨h_inv_nc w (Finset.mem_filter.mp hw).1,
      by rw [Circle.coe_inv_eq_conj, Complex.conj_im]; linarith [(Finset.mem_filter.mp hw).2]⟩
  have hbij_surj : ∀ w ∈ S_pos, w⁻¹ ∈ S_neg := fun w hw ↦ Finset.mem_filter.mpr
    ⟨h_inv_nc w (Finset.mem_filter.mp hw).1,
      by rw [Circle.coe_inv_eq_conj, Complex.conj_im]; linarith [(Finset.mem_filter.mp hw).2]⟩
  have hprod_neg : ∏ w ∈ S_neg, (-(w : ℂ)) = ∏ w ∈ S_pos, (-(w⁻¹ : Circle) : ℂ) :=
    Finset.prod_bij (fun w _ ↦ w⁻¹) hbij_cond (fun _ _ _ _ h ↦ inv_inj.mp h)
      (fun w hw ↦ ⟨w⁻¹, hbij_surj w hw, inv_inv w⟩) (fun w _ ↦ by rw [inv_inv])
  have hcard_pn : S_neg.card = S_pos.card :=
    Finset.card_bij (fun w _ ↦ w⁻¹) hbij_cond (fun _ _ _ _ h ↦ inv_inj.mp h)
      (fun w hw ↦ ⟨w⁻¹, hbij_surj w hw, inv_inv w⟩)
  have hprod_nc : ∏ w ∈ S_nc, (-(w : ℂ)) = 1 := by
    rw [hpart, Finset.prod_union hdisj_pn, hprod_neg, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    rw [Circle.coe_inv_eq_conj]
    calc
      -(w : ℂ) * -(starRingEnd ℂ (w : ℂ)) = (w : ℂ) * starRingEnd ℂ (w : ℂ) := by ring
      _ = 1 := by rw [Complex.mul_conj]; simp
  let S_real : Finset Circle := S.filter (fun w ↦ w = 1 ∨ w = -1)
  have hdisj_rn : Disjoint S_real S_nc := Finset.disjoint_left.mpr fun w hr hnc ↦ by
    rcases (Finset.mem_filter.mp hr).2 with h1 | hm1
    exacts [(Finset.mem_filter.mp hnc).2.1 h1, (Finset.mem_filter.mp hnc).2.2 hm1]
  have hsplit : S = S_real ∪ S_nc := by
    ext w; simp only [S_real, S_nc, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj1 : Disjoint (S.filter (· = (1 : Circle))) (S.filter (· = (-1 : Circle))) :=
    Finset.disjoint_left.mpr fun w h1 hm1 ↦ by
      have hc := congrArg ((↑) : Circle → ℂ)
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hm1).2)
      norm_num at hc
  have hreal_eq : S_real = S.filter (· = (1 : Circle)) ∪ S.filter (· = (-1 : Circle)) := by
    ext w; simp only [S_real, Finset.mem_union, Finset.mem_filter]; tauto
  have hfilt_eq : ∀ c : Circle, S.filter (· = c) = if c ∈ μ.support then {c} else ∅ := fun c ↦ by
    split_ifs with hc
    · ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (hmemS c).mpr hc, h⟩⟩
    · ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hwS, rfl⟩; exact hc ((hmemS _).mp hwS)
  have hncard_c : ∀ c : Circle,
      ({c} ∩ μ.support).ncard = if c ∈ μ.support then 1 else 0 := fun c ↦ by
    split_ifs with hc
    · rw [Set.singleton_inter_of_mem hc, Set.ncard_singleton]
    · rw [Set.singleton_inter_eq_empty.mpr hc, Set.ncard_empty]
  have hprod_m1 : ∏ w ∈ S.filter (· = (-1 : Circle)), (-(w : ℂ)) = 1 :=
    Finset.prod_eq_one fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]; simp
  have hprod_1 : ∏ w ∈ S.filter (· = (1 : Circle)), (-(w : ℂ)) =
      (-1 : ℂ) ^ ({(1 : Circle)} ∩ μ.support).ncard := by
    rw [hfilt_eq 1, hncard_c 1]; split_ifs <;> simp
  have hcard_c : ∀ c : Circle, (S.filter (· = c)).card = ({c} ∩ μ.support).ncard := fun c ↦ by
    rw [hfilt_eq c, hncard_c c]; split_ifs <;> simp
  refine ⟨?_, S_pos.card, ?_⟩
  · rw [hsplit, Finset.prod_union hdisj_rn, hprod_nc, mul_one, hreal_eq,
      Finset.prod_union hdisj1, hprod_1, hprod_m1, mul_one]
  · rw [← hcard, hsplit, Finset.card_union_of_disjoint hdisj_rn, hreal_eq,
      Finset.card_union_of_disjoint hdisj1, hcard_c 1, hcard_c (-1), hpart,
      Finset.card_union_of_disjoint hdisj_pn, hcard_pn, two_mul]

/-- Exact reversal identity at termination under conjugation invariance `μ.map Inv.inv = μ`:
`opucPhiStar μ m = C ((-1 : ℂ) ^ ({(1 : Circle)} ∩ μ.support).ncard) * opucPhi μ m`. -/
theorem opucPhiStar_eq_neg_one_pow_ncard_of_map_inv_of_encard {μ : Measure Circle}
    [IsFiniteMeasure μ] (hinv : μ.map Inv.inv = μ) {m : ℕ} (hm : μ.support.encard = (m : ℕ∞)) :
    opucPhiStar μ m =
      C ((-1 : ℂ) ^ ({(1 : Circle)} ∩ μ.support).ncard) * opucPhi μ m := by
  have hfin : μ.support.Finite := Set.encard_lt_top_iff.mp (hm ▸ ENat.natCast_lt_top m)
  let S : Finset Circle := hfin.toFinset
  have hS : (S : Set Circle) = μ.support := hfin.coe_toFinset
  have hcard : S.card = m := Nat.cast_injective (hm ▸ hfin.encard_eq_coe_toFinset_card).symm
  have hphi : opucPhi μ m = ∏ w ∈ S, (X - C (w : ℂ)) :=
    opucPhi_eq_prod_support_of_encard hS hcard
  have halpha : verblunskyAlpha μ m = ∏ w ∈ S, (-(w : ℂ)) := by
    rw [verblunskyAlpha_def, hphi, Polynomial.eval_prod]; simp [sub_eq_neg_add]
  have hsplit := (inv_support_split_of_map_inv hinv hS hcard).1
  rw [opucPhiStar_eq_conj_eval_zero_mul_opucPhi_of_encard hm, halpha, hsplit, map_pow, map_neg,
    map_one]

/-- Explicit parity form of the exact reversal identity at termination under `μ.map Inv.inv = μ`:
`opucPhiStar μ m = C ((-1 : ℂ) ^ (m - ({(-1 : Circle)} ∩ μ.support).ncard)) * opucPhi μ m`. -/
theorem opucPhiStar_eq_neg_one_pow_sub_ncard_of_map_inv_of_encard {μ : Measure Circle}
    [IsFiniteMeasure μ] (hinv : μ.map Inv.inv = μ) {m : ℕ} (hm : μ.support.encard = (m : ℕ∞)) :
    opucPhiStar μ m =
      C ((-1 : ℂ) ^ (m - ({(-1 : Circle)} ∩ μ.support).ncard)) * opucPhi μ m := by
  have hfin : μ.support.Finite := Set.encard_lt_top_iff.mp (hm ▸ ENat.natCast_lt_top m)
  let S : Finset Circle := hfin.toFinset
  have hS : (S : Set Circle) = μ.support := hfin.coe_toFinset
  have hcard : S.card = m := Nat.cast_injective (hm ▸ hfin.encard_eq_coe_toFinset_card).symm
  obtain ⟨k, hk⟩ := (inv_support_split_of_map_inv hinv hS hcard).2
  have hsub : m - ({(-1 : Circle)} ∩ μ.support).ncard =
      ({(1 : Circle)} ∩ μ.support).ncard + 2 * k := by omega
  rw [opucPhiStar_eq_neg_one_pow_ncard_of_map_inv_of_encard hinv hm, hsub, pow_add, pow_mul]
  norm_num

/-- Counterexample to the remark `\Phi_m^* = (-1)^m \Phi_m` in `arXiv:2606.02299v1`:
for the conjugation-invariant Dirac probability measure `μ = Measure.dirac (-1 : Circle)` (`m = 1`),
`opucPhi μ 1 = X + 1` and `opucPhiStar μ 1 = X + 1 ≠ (-1 : ℂ[X]) ^ 1 * opucPhi μ 1`. -/
theorem opucPhiStar_dirac_neg_one :
    let μ := Measure.dirac (-1 : Circle)
    IsProbabilityMeasure μ ∧ μ.map Inv.inv = μ ∧ μ.support.encard = (1 : ℕ∞) ∧
      opucPhi μ 1 = X + 1 ∧ opucPhiStar μ 1 = X + 1 ∧
      opucPhiStar μ 1 ≠ (-1 : ℂ[X]) ^ 1 * opucPhi μ 1 := by
  let μ := Measure.dirac (-1 : Circle)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hinv : μ.map Inv.inv = μ := by
    rw [Measure.map_dirac' continuous_inv.measurable, inv_neg, inv_one]
  have hsupp : μ.support = {(-1 : Circle)} := by
    rw [Measure.support_dirac, closure_singleton]
  have hencard : μ.support.encard = (1 : ℕ∞) := by rw [hsupp, Set.encard_singleton]
  have hS : (({(-1 : Circle)} : Finset Circle) : Set Circle) = μ.support := by
    rw [hsupp, Finset.coe_singleton]
  have hphi : opucPhi μ 1 = X + 1 := by
    have hprod := opucPhi_eq_prod_support_of_encard (μ := μ) (m := 1) hS (Finset.card_singleton _)
    rw [hprod, Finset.prod_singleton]
    simp [sub_eq_add_neg]
  have hstar : opucPhiStar μ 1 = X + 1 := by
    have h1not : (1 : Circle) ∉ μ.support := by
      rw [hsupp, Set.mem_singleton_iff]
      intro h
      have hc := congrArg ((↑) : Circle → ℂ) h
      norm_num at hc
    have hinter : ({(1 : Circle)} ∩ μ.support) = ∅ := Set.singleton_inter_eq_empty.mpr h1not
    rw [opucPhiStar_eq_neg_one_pow_ncard_of_map_inv_of_encard hinv hencard, hinter,
      Set.ncard_empty, pow_zero, map_one, one_mul, hphi]
  have hne : opucPhiStar μ 1 ≠ (-1 : ℂ[X]) ^ 1 * opucPhi μ 1 := by
    intro heq
    have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) heq
    rw [hstar, hphi] at h0
    norm_num at h0
  exact ⟨hprob, hinv, hencard, hphi, hstar, hne⟩

/-! ### Orthonormal polynomials and Christoffel–Darboux identity -/

/-- The `n`-th orthonormal polynomial on the unit circle, defined by
`φ_n(μ) = (opucNormSq μ n)^(-1/2) * Φ_n(μ)`. -/
noncomputable def opucVarphi (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  C (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * opucPhi μ n

/-- The `n`-th reversed orthonormal polynomial `φ_n^*(μ) = circleStar n (opucVarphi μ n)`. -/
noncomputable def opucVarphiStar (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  circleStar n (opucVarphi μ n)

/-- Definitional unfolding of `opucVarphi`. -/
theorem opucVarphi_def (μ : Measure Circle) (n : ℕ) :
    opucVarphi μ n = C (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * opucPhi μ n := by
  rfl

/-- Definitional unfolding of `opucVarphiStar`. -/
theorem opucVarphiStar_def (μ : Measure Circle) (n : ℕ) :
    opucVarphiStar μ n = circleStar n (opucVarphi μ n) := by
  rfl

/-- `opucVarphiStar μ n` equals `(opucNormSq μ n)^(-1/2) * opucPhiStar μ n`. -/
theorem opucVarphiStar_eq_mul_opucPhiStar (μ : Measure Circle) (n : ℕ) :
    opucVarphiStar μ n = C (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * opucPhiStar μ n := by
  rw [opucVarphiStar_def, opucVarphi_def, circleStar_C_mul, Complex.conj_ofReal, opucPhiStar_def]

@[simp, grind =]
theorem opucVarphi_eval (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    (opucVarphi μ n).eval z =
      (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * (opucPhi μ n).eval z := by
  simp [opucVarphi_def]

@[simp, grind =]
theorem opucVarphiStar_eval (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    (opucVarphiStar μ n).eval z =
      (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * (opucPhiStar μ n).eval z := by
  simp [opucVarphiStar_eq_mul_opucPhiStar]

/-- When `(n : ℕ∞) < μ.support.encard`, `opucVarphi μ n` has exact degree `n`. -/
theorem degree_opucVarphi_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (opucVarphi μ n).degree = (n : WithBot ℕ) := by
  have hpos : 0 < opucNormSq μ n := opucNormSq_pos_of_lt_encard hn
  have hc : (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  rw [opucVarphi_def, degree_C_mul hc, degree_opucPhi]

/-- When `(n : ℕ∞) < μ.support.encard`, `opucVarphi μ n` has `natDegree = n`. -/
theorem natDegree_opucVarphi_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (opucVarphi μ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_opucVarphi_of_lt_encard hn)

/-- When `(n : ℕ∞) < μ.support.encard`, `opucVarphi μ n` is nonzero. -/
theorem opucVarphi_ne_zero_of_lt_encard {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    opucVarphi μ n ≠ 0 := by
  intro h0
  have hdeg := degree_opucVarphi_of_lt_encard hn
  rw [h0, degree_zero] at hdeg
  exact absurd hdeg (by simp)

/-- `opucVarphiStar μ n` has degree at most `n`. -/
theorem degree_opucVarphiStar_le (μ : Measure Circle) (n : ℕ) :
    (opucVarphiStar μ n).degree ≤ (n : WithBot ℕ) := by
  rw [opucVarphiStar_def]
  exact degree_circleStar_le n _

/-- Leading coefficient `coeff n` of `opucVarphi μ n` is positive real
`(opucNormSq μ n)^(-1/2)`. -/
theorem coeff_opucVarphi_self (μ : Measure Circle) (n : ℕ) :
    (opucVarphi μ n).coeff n = (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) := by
  have hc : (opucPhi μ n).coeff n = 1 := by
    have hlc := (opucPhi_monic μ n).coeff_natDegree
    rwa [natDegree_eq_of_degree_eq_some (degree_opucPhi μ n)] at hlc
  rw [opucVarphi_def, coeff_C_mul, hc, mul_one]

/-- Orthonormality of `opucVarphi μ j` for `(j : ℕ∞), (k : ℕ∞) < μ.support.encard`. -/
theorem opucVarphi_orthonormal {μ : Measure Circle} [IsFiniteMeasure μ]
    {j k : ℕ} (hj : (j : ℕ∞) < μ.support.encard) (hk : (k : ℕ∞) < μ.support.encard) :
    circlePolyInner μ (opucVarphi μ j) (opucVarphi μ k) = if j = k then 1 else 0 := by
  rw [opucVarphi_def, opucVarphi_def, circlePolyInner_C_mul_left, circlePolyInner_C_mul_right,
    Complex.conj_ofReal]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hjk.ne)]
    have hdeg : (opucPhi μ j).degree < (k : WithBot ℕ) := by
      rw [degree_opucPhi]; exact WithBot.coe_lt_coe.mpr hjk
    rw [← circlePolyInner_conj_symm, opucPhi_orthog_of_degree_lt_of_le_encard hk.le hdeg]
    simp
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), ← coe_opucNormSq]
    have hpos : 0 < opucNormSq μ j := opucNormSq_pos_of_lt_encard hj
    norm_cast
    have hsqrt : Real.sqrt (opucNormSq μ j) ^ 2 = opucNormSq μ j := Real.sq_sqrt hpos.le
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    exact hsqrt.symm
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hkj.ne')]
    have hdeg : (opucPhi μ k).degree < (j : WithBot ℕ) := by
      rw [degree_opucPhi]; exact WithBot.coe_lt_coe.mpr hkj
    rw [opucPhi_orthog_of_degree_lt_of_le_encard hj.le hdeg]
    simp

/-- Whenever `1 ≤ n` and `(n : ℕ∞) < μ.support.encard`, `‖φ_n(z)‖ < ‖φ_n^*(z)‖` for `‖z‖ < 1`. -/
theorem norm_opucVarphi_eval_lt_norm_opucVarphiStar_eval {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℕ∞) < μ.support.encard) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(opucVarphi μ n).eval z‖ < ‖(opucVarphiStar μ n).eval z‖ := by
  have hpos : 0 < (Real.sqrt (opucNormSq μ n))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (opucNormSq_pos_of_lt_encard hn))
  rw [opucVarphi_eval, opucVarphiStar_eval, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hpos.le]
  exact mul_lt_mul_of_pos_left (norm_opucPhi_eval_lt_norm_opucPhiStar_eval hn1 hn hz) hpos

/-- Whenever `(n : ℕ∞) < μ.support.encard`, `opucVarphiStar μ n` has no zeros on `‖w‖ ≤ 1`. -/
theorem opucVarphiStar_eval_ne_zero_of_norm_le_one {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (opucVarphiStar μ n).eval w ≠ 0 := by
  have hpos : (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr (opucNormSq_pos_of_lt_encard hn))).ne'
  rw [opucVarphiStar_eval]
  exact mul_ne_zero hpos (opucPhiStar_eval_ne_zero_of_norm_le_one_of_lt_encard hn hw)

/-- Under `μ.map Inv.inv = μ` and `(n : ℕ∞) < μ.support.encard`, `opucVarphi μ n` has real
coefficients. -/
theorem opucVarphi_map_starRingEnd_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (opucVarphi μ n).map (starRingEnd ℂ) = opucVarphi μ n := by
  rw [opucVarphi_def, Polynomial.map_mul, map_C, Complex.conj_ofReal,
    opucPhi_map_starRingEnd_eq hinv hn.le]

/-- Under `μ.map Inv.inv = μ` and `(n : ℕ∞) < μ.support.encard`, `opucVarphiStar μ n` has real
coefficients. -/
theorem opucVarphiStar_map_starRingEnd_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (opucVarphiStar μ n).map (starRingEnd ℂ) = opucVarphiStar μ n := by
  rw [opucVarphiStar_eq_mul_opucPhiStar, Polynomial.map_mul, map_C, Complex.conj_ofReal,
    opucPhiStar_map_starRingEnd_eq hinv hn.le]

/-- Under `μ.map Inv.inv = μ` and `(n : ℕ∞) < μ.support.encard`, every coefficient of
`opucVarphi μ n` is real. -/
theorem opucVarphi_coeff_im_eq_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) (k : ℕ) :
    ((opucVarphi μ n).coeff k).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa [coeff_map] using
    congrArg (fun p : ℂ[X] ↦ p.coeff k) (opucVarphi_map_starRingEnd_eq hinv hn)

/-- Under `μ.map Inv.inv = μ` and `(n : ℕ∞) < μ.support.encard`, every coefficient of
`opucVarphiStar μ n` is real. -/
theorem opucVarphiStar_coeff_im_eq_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hinv : μ.map Inv.inv = μ) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) (k : ℕ) :
    ((opucVarphiStar μ n).coeff k).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa [coeff_map] using
    congrArg (fun p : ℂ[X] ↦ p.coeff k) (opucVarphiStar_map_starRingEnd_eq hinv hn)

private lemma opucVarphi_cd_step {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) (z w : ℂ) :
    (opucVarphiStar μ (n + 1)).eval z * starRingEnd ℂ ((opucVarphiStar μ (n + 1)).eval w) -
        (opucVarphi μ (n + 1)).eval z * starRingEnd ℂ ((opucVarphi μ (n + 1)).eval w) =
      (opucVarphiStar μ n).eval z * starRingEnd ℂ ((opucVarphiStar μ n).eval w) -
        z * starRingEnd ℂ w *
          ((opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w)) := by
  have hn_lt : (n : ℕ∞) < μ.support.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ n)) hn
  have hn_pos : 0 < opucNormSq μ n := opucNormSq_pos_of_lt_encard hn_lt
  have hρ_pos : 0 < opucRho μ (n + 1) := opucRho_succ_pos_of_succ_lt_encard hn
  let α : ℂ := verblunskyAlpha μ (n + 1)
  let ρ : ℝ := opucRho μ (n + 1)
  let r : ℝ := Real.sqrt ρ
  let s₀ : ℝ := (Real.sqrt (opucNormSq μ n))⁻¹
  let s₁ : ℝ := (Real.sqrt (opucNormSq μ (n + 1)))⁻¹
  have hs_rel : s₁ * r = s₀ := by
    have hsucc : opucNormSq μ (n + 1) = ρ * opucNormSq μ n := by
      simpa [ρ, opucRho_def] using opucNormSq_succ_of_succ_le_encard hn.le
    dsimp [s₀, s₁, r]
    rw [hsucc, Real.sqrt_mul hρ_pos.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hρ_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rfl
  have hρ_sq : (ρ : ℂ) = (r : ℂ) * (r : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hρ_pos.le).symm
  have hs' : (s₁ : ℂ) * (r : ℂ) = (s₀ : ℂ) := by exact_mod_cast hs_rel
  have hrec1 : ∀ u : ℂ, (opucVarphi μ (n + 1)).eval u - α * (opucVarphiStar μ (n + 1)).eval u =
      (r : ℂ) * u * (opucVarphi μ n).eval u := fun u ↦ by
    have hinv := congrArg (fun p : ℂ[X] ↦ p.eval u)
      (opucPhi_succ_eq_inverse_of_succ_le_encard hn.le)
    simp only [eval_add, eval_mul, eval_C, eval_X, opucVarphi_eval, opucVarphiStar_eval] at hinv ⊢
    change (s₁ : ℂ) * _ - α * ((s₁ : ℂ) * _) = (r : ℂ) * u * ((s₀ : ℂ) * _)
    calc
      (s₁ : ℂ) * (opucPhi μ (n + 1)).eval u - α * ((s₁ : ℂ) * (opucPhiStar μ (n + 1)).eval u)
          = (s₁ : ℂ) * ((opucPhi μ (n + 1)).eval u - α * (opucPhiStar μ (n + 1)).eval u) := by ring
      _ = (s₁ : ℂ) * ((ρ : ℂ) * u * (opucPhi μ n).eval u) := by rw [hinv]; ring
      _ = (r : ℂ) * u * (((s₁ : ℂ) * (r : ℂ)) * (opucPhi μ n).eval u) := by rw [hρ_sq]; ring
      _ = (r : ℂ) * u * ((s₀ : ℂ) * (opucPhi μ n).eval u) := by rw [hs']
  have hrec2 : ∀ u : ℂ,
      (opucVarphiStar μ (n + 1)).eval u - starRingEnd ℂ α * (opucVarphi μ (n + 1)).eval u =
        (r : ℂ) * (opucVarphiStar μ n).eval u := fun u ↦ by
    have hinv := congrArg (fun p : ℂ[X] ↦ p.eval u)
      (opucPhiStar_succ_eq_inverse_of_succ_le_encard hn.le)
    simp only [eval_add, eval_mul, eval_C, opucVarphiStar_eval, opucVarphi_eval] at hinv ⊢
    change (s₁ : ℂ) * _ - starRingEnd ℂ α * ((s₁ : ℂ) * _) = (r : ℂ) * ((s₀ : ℂ) * _)
    calc
      (s₁ : ℂ) * (opucPhiStar μ (n + 1)).eval u -
          starRingEnd ℂ α * ((s₁ : ℂ) * (opucPhi μ (n + 1)).eval u)
          = (s₁ : ℂ) * ((opucPhiStar μ (n + 1)).eval u -
              starRingEnd ℂ α * (opucPhi μ (n + 1)).eval u) := by ring
      _ = (s₁ : ℂ) * ((ρ : ℂ) * (opucPhiStar μ n).eval u) := by rw [hinv]; ring
      _ = (r : ℂ) * (((s₁ : ℂ) * (r : ℂ)) * (opucPhiStar μ n).eval u) := by rw [hρ_sq]; ring
      _ = (r : ℂ) * ((s₀ : ℂ) * (opucPhiStar μ n).eval u) := by rw [hs']
  have hρ_alg : (ρ : ℂ) = 1 - α * starRingEnd ℂ α := by
    have hmul : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [ρ, opucRho_def, α]
    rw [hmul]; push_cast; rfl
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hquad :
      (ρ : ℂ) * ((opucVarphiStar μ n).eval z * starRingEnd ℂ ((opucVarphiStar μ n).eval w) -
          z * starRingEnd ℂ w *
            ((opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w))) =
        ((r : ℂ) * (opucVarphiStar μ n).eval z) *
            starRingEnd ℂ ((r : ℂ) * (opucVarphiStar μ n).eval w) -
          ((r : ℂ) * z * (opucVarphi μ n).eval z) *
            starRingEnd ℂ ((r : ℂ) * w * (opucVarphi μ n).eval w) := by
    simp only [map_mul, Complex.conj_ofReal]
    rw [hρ_sq]; ring
  rw [← hrec2 z, ← hrec2 w, ← hrec1 z, ← hrec1 w] at hquad
  have halg :
      ((opucVarphiStar μ (n + 1)).eval z - starRingEnd ℂ α * (opucVarphi μ (n + 1)).eval z) *
          starRingEnd ℂ ((opucVarphiStar μ (n + 1)).eval w -
            starRingEnd ℂ α * (opucVarphi μ (n + 1)).eval w) -
        ((opucVarphi μ (n + 1)).eval z - α * (opucVarphiStar μ (n + 1)).eval z) *
          starRingEnd ℂ ((opucVarphi μ (n + 1)).eval w -
            α * (opucVarphiStar μ (n + 1)).eval w) =
      (ρ : ℂ) * ((opucVarphiStar μ (n + 1)).eval z *
          starRingEnd ℂ ((opucVarphiStar μ (n + 1)).eval w) -
        (opucVarphi μ (n + 1)).eval z * starRingEnd ℂ ((opucVarphi μ (n + 1)).eval w)) := by
    simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hρ_alg]; ring
  rw [halg] at hquad
  exact mul_left_cancel₀ hρ_ne hquad.symm

/-- OPUC Christoffel–Darboux identity: for `(n : ℕ∞) < μ.support.encard` and `z, w : ℂ`,
`(1 - conj(w) * z) * ∑ j < n, φ_j(z) conj(φ_j(w))` equals
`φ_n^*(z) conj(φ_n^*(w)) - φ_n(z) conj(φ_n(w))`. -/
theorem opuc_christoffel_darboux {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) (z w : ℂ) :
    (1 - starRingEnd ℂ w * z) *
        ∑ j ∈ Finset.range n,
          (opucVarphi μ j).eval z * starRingEnd ℂ ((opucVarphi μ j).eval w) =
      (opucVarphiStar μ n).eval z * starRingEnd ℂ ((opucVarphiStar μ n).eval w) -
        (opucVarphi μ n).eval z * starRingEnd ℂ ((opucVarphi μ n).eval w) := by
  induction n with
  | zero =>
    have h0 : opucVarphiStar μ 0 = opucVarphi μ 0 := by
      rw [opucVarphiStar_eq_mul_opucPhiStar, opucPhiStar_zero, opucVarphi_def, opucPhi_zero]
    simp [h0]
  | succ k ih =>
    have hk : (k : ℕ∞) < μ.support.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) hn
    rw [Finset.sum_range_succ, mul_add, ih hk, opucVarphi_cd_step hn z w]
    ring

end Papers.arxiv_2606_02299
