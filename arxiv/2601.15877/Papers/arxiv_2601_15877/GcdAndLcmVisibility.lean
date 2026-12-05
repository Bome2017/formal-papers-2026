module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Papers.arxiv_2601_15877.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GCD and LCM Visibility Criteria and Inclusion-Exclusion Counting

Formalizes the visibility criteria and exact inclusion-exclusion counting formulas from
`main.tex` (`arXiv:2601.15877v1`), Section 3:
the polynomial gcd sufficient condition, the LCM visibility criterion, the strictness comparison
between the two criteria, the general inclusion-exclusion formula for visible lattice points, and
its quadratic specialization.

## Main declarations

- `Papers.arxiv_2601_15877.isPolyVisible_of_polyGcd_eq_one`,
  `Papers.arxiv_2601_15877.isPolyVisible_polyFromCoeffs_of_polyGcd_eq_one`:
  sufficient condition `polyGcd P a b = 1` for polynomial lattice-point visibility.
- `Papers.arxiv_2601_15877.lcmStep_dvd_iff_dvd_mul`,
  `Papers.arxiv_2601_15877.isPolyVisible_of_coprime_lcmCrit`,
  `Papers.arxiv_2601_15877.not_rat_int_of_coprime_lcmCrit`:
  sufficient condition `Nat.Coprime b (lcmCrit P a)` for polynomial visibility.
- `Papers.arxiv_2601_15877.coprime_lcmCrit_of_polyGcd_eq_one`,
  `Papers.arxiv_2601_15877.exists_coprime_lcmCrit_and_one_lt_polyGcd`:
  implication from `polyGcd P a b = 1` to `Nat.Coprime b (lcmCrit P a)` and strictness witness
  `P(x) = x^2 + x` at `(2, 2)`.
- `Papers.arxiv_2601_15877.card_Icc_filter_not_dvd_eq_ie`,
  `Papers.arxiv_2601_15877.ieDoubleSum`,
  `Papers.arxiv_2601_15877.polyCount_visibleSet_eq_ie`,
  `Papers.arxiv_2601_15877.hasPolyDensity_visibleSet_iff_ie`:
  exact inclusion-exclusion counting formula and asymptotic density equivalence for `visibleSet P`.
- `Papers.arxiv_2601_15877.quadStep`,
  `Papers.arxiv_2601_15877.quadStep_eq_lcmStep`,
  `Papers.arxiv_2601_15877.quadratic_visible_count_eq_ie`:
  exact inclusion-exclusion formula for the quadratic family `s x^2 + r x`.

## Source correspondence

- `main.tex:316–323`: `isPolyVisible_of_polyGcd_eq_one`,
  `isPolyVisible_polyFromCoeffs_of_polyGcd_eq_one` (Lemma 3.2).
- `main.tex:384–391`, `394–418`: `not_rat_int_of_coprime_lcmCrit`,
  `isPolyVisible_of_coprime_lcmCrit` (Theorem 3.6).
- `main.tex:421–430`: `coprime_lcmCrit_of_polyGcd_eq_one`,
  `exists_coprime_lcmCrit_and_one_lt_polyGcd` (comparison between Lemma 3.2 and Theorem 3.6;
  note that `main.tex:421, 429` states the implication arrow in reverse even though the containment
  of prime divisors on `main.tex:425` gives `polyGcd P a b = 1 → Nat.Coprime b (lcmCrit P a)`).
- `main.tex:488–513`, `515–564`: `quadStep`, `quadStep_eq_lcmStep`,
  `quadratic_visible_count_eq_ie` (Theorem 3.8).
- `main.tex:566–590`: `ieDoubleSum`, `polyCount_visibleSet_eq_ie`,
  `hasPolyDensity_visibleSet_iff_ie`, `hasPolyDensity_visibleSet_polyFromCoeffs_iff_ie`
  (Lemma 3.9).
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Polynomial
open scoped Topology

section GcdCriterion

/-- If `P : ℕ[X]` has positive degree and `polyGcd P a b = 1` for positive `a, b`, then `(a, b)`
is visible along the polynomial family of `P`. -/
theorem isPolyVisible_of_polyGcd_eq_one {P : ℕ[X]} (hdeg : 0 < P.natDegree) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hgcd : polyGcd P a b = 1) :
    IsPolyVisible P a b := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  rw [isPolyVisible_iff_not_dvd hP]
  refine ⟨ha, hb, fun t ht hta hdvd ↦ ?_⟩
  have hcop : Nat.Coprime (P.eval a) b := by
    rw [polyGcd_def] at hgcd
    exact hgcd
  have hdvd_t : P.eval a ∣ P.eval t := hcop.dvd_of_dvd_mul_left hdvd
  exact Nat.not_dvd_of_pos_of_lt (eval_pos_of_pos hP ht) (eval_lt_eval_of_lt hdeg hta) hdvd_t

/-- Explicit coefficient-sequence specialization of the polynomial gcd visibility criterion for
`P(x) = ∑_{i=1}^n a_i x^i` with `1 < n` and `a_n ≠ 0`. -/
theorem isPolyVisible_polyFromCoeffs_of_polyGcd_eq_one {a : ℕ → ℕ} {n x y : ℕ}
    (hn : 1 < n) (han : a n ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (hgcd : polyGcd (polyFromCoeffs a n) x y = 1) :
    IsPolyVisible (polyFromCoeffs a n) x y := by
  have hdeg : 0 < (polyFromCoeffs a n).natDegree := by
    rw [polyFromCoeffs_natDegree_eq (by omega) han]
    omega
  exact isPolyVisible_of_polyGcd_eq_one hdeg hx hy hgcd

end GcdCriterion

section LcmCriterion

/-- When `0 < P(a)`, divisibility `lcmStep P a t ∣ b` is equivalent to `P(a) ∣ b * P(t)`. -/
theorem lcmStep_dvd_iff_dvd_mul {P : ℕ[X]} {a : ℕ} (ha : 0 < P.eval a) (t b : ℕ) :
    lcmStep P a t ∣ b ↔ P.eval a ∣ b * P.eval t := by
  rw [lcmStep_def]
  set d := P.eval a
  set k := P.eval t
  set g := Nat.gcd d k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k ha
  have hg_d : g ∣ d := Nat.gcd_dvd_left d k
  have hg_k : g ∣ k := Nat.gcd_dvd_right d k
  have hcop : Nat.Coprime (d / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd_eq : d / g * g = d := Nat.div_mul_cancel hg_d
  have hk_eq : k / g * g = k := Nat.div_mul_cancel hg_k
  constructor
  · intro h
    calc
      d = d / g * g := hd_eq.symm
      _ ∣ b * (k / g) * g := Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left h (k / g)) g
      _ = b * (k / g * g) := by ring
      _ = b * k := by rw [hk_eq]
  · intro h
    have hmul : d / g * g ∣ b * (k / g) * g := by
      have h' : d ∣ b * (k / g * g) := by rwa [hk_eq]
      calc
        d / g * g = d := hd_eq
        _ ∣ b * (k / g * g) := h'
        _ = b * (k / g) * g := by ring
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right hg_pos).mp hmul)

/-- If `P : ℕ[X]` has positive degree, `0 < a`, `0 < b`, and `Nat.Coprime b (lcmCrit P a)`,
then `(a, b)` is `P`-visible. -/
theorem isPolyVisible_of_coprime_lcmCrit {P : ℕ[X]} (hdeg : 0 < P.natDegree) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime b (lcmCrit P a)) :
    IsPolyVisible P a b := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hPa : 0 < P.eval a := eval_pos_of_pos hP ha
  rw [isPolyVisible_iff_not_dvd hP]
  refine ⟨ha, hb, fun t ht hta hdvd ↦ ?_⟩
  have hstep_b : lcmStep P a t ∣ b := (lcmStep_dvd_iff_dvd_mul hPa t b).mpr hdvd
  have hstep_crit : lcmStep P a t ∣ lcmCrit P a := lcmStep_dvd_lcmCrit ht hta
  have hdvd_one : lcmStep P a t ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hstep_b hstep_crit
  have hgt : 1 < lcmStep P a t :=
    one_lt_lcmStep (eval_pos_of_pos hP ht) (eval_lt_eval_of_lt hdeg hta)
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hgt hdvd_one

/-- Under `Nat.Coprime b (lcmCrit P a)` with `0 < P.natDegree` and `0 < a, b`, no transformed
product `b * P(t) / P(a)` for `0 < t < a` is an integer. -/
theorem not_rat_int_of_coprime_lcmCrit {P : ℕ[X]} (hdeg : 0 < P.natDegree) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime b (lcmCrit P a)) {t : ℕ}
    (ht : 0 < t) (hta : t < a) :
    ¬ ∃ m : ℤ, ((b * P.eval t : ℕ) : ℚ) / ((P.eval a : ℕ) : ℚ) = m := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  exact ((isPolyVisible_iff_not_rat_int hP a b).mp
    (isPolyVisible_of_coprime_lcmCrit hdeg ha hb hcop)).2.2 t ht hta

/-- Since `lcmCrit P a ∣ P.eval a`, the polynomial gcd condition `polyGcd P a b = 1` implies
`Nat.Coprime b (lcmCrit P a)`. -/
theorem coprime_lcmCrit_of_polyGcd_eq_one {P : ℕ[X]} {a b : ℕ}
    (hgcd : polyGcd P a b = 1) :
    Nat.Coprime b (lcmCrit P a) := by
  have hcop : Nat.Coprime b (P.eval a) := by
    rw [polyGcd_def] at hgcd
    exact Nat.coprime_comm.mp hgcd
  exact hcop.coprime_dvd_right (lcmCrit_dvd_eval P a)

private lemma lcmCrit_quadraticPoly_one_one_two :
    lcmCrit (quadraticPoly 1 1) 2 = 3 := by
  have hico : Finset.Ico 1 2 = ({1} : Finset ℕ) := Nat.Ico_succ_singleton 1
  rw [lcmCrit_def, hico, Finset.lcm_singleton, lcmStep_def,
    quadraticPoly_eval, quadraticPoly_eval]
  norm_num

/-- Strictness witness: for `P(x) = x^2 + x` (`quadraticPoly 1 1`) and `(a, b) = (2, 2)`,
`Nat.Coprime 2 (lcmCrit P 2)` holds and `(2, 2)` is `P`-visible, whereas `polyGcd P 2 2 = 2 > 1`. -/
theorem exists_coprime_lcmCrit_and_one_lt_polyGcd :
    ∃ (P : ℕ[X]) (a b : ℕ), 0 < P.natDegree ∧ 0 < a ∧ 0 < b ∧
      Nat.Coprime b (lcmCrit P a) ∧ IsPolyVisible P a b ∧ 1 < polyGcd P a b := by
  have hdeg : 0 < (quadraticPoly 1 1).natDegree := by
    rw [quadraticPoly_natDegree_eq Nat.one_pos]
    decide
  refine ⟨quadraticPoly 1 1, 2, 2, hdeg, by decide, by decide, ?_, ?_, ?_⟩
  · rw [lcmCrit_quadraticPoly_one_one_two]
    decide
  · refine isPolyVisible_of_coprime_lcmCrit hdeg (by decide) (by decide) ?_
    rw [lcmCrit_quadraticPoly_one_one_two]
    decide
  · rw [polyGcd_def, quadraticPoly_eval]
    norm_num

end LcmCriterion

section InclusionExclusion

private lemma sum_powerset_neg_one_pow (B : Finset ℕ) :
    ∑ J ∈ B.powerset, (-1 : ℤ) ^ J.card = if B = ∅ then 1 else 0 := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
    have hdisj : Disjoint B.powerset (B.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro J hJ hJimg
      rcases Finset.mem_image.mp hJimg with ⟨J', _, rfl⟩
      exact hx (Finset.mem_powerset.mp hJ (Finset.mem_insert_self x J'))
    rw [Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_)]
    · have hcard : ∀ J ∈ B.powerset, (-1 : ℤ) ^ (insert x J).card = -((-1 : ℤ) ^ J.card) := by
        intro J hJ
        have hxJ : x ∉ J := fun h ↦ hx (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem hxJ, pow_succ]
        ring
      rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.insert_ne_empty x B))]
    · have hx₁ : x ∉ J₁ := fun h ↦ hx (Finset.mem_powerset.mp hJ₁ h)
      have hx₂ : x ∉ J₂ := fun h ↦ hx (Finset.mem_powerset.mp hJ₂ h)
      have h1 : (insert x J₁).erase x = J₁ := Finset.erase_insert hx₁
      have h2 : (insert x J₂).erase x = J₂ := Finset.erase_insert hx₂
      rw [← h1, ← h2, heq]

private lemma card_Icc_filter_dvd (N d : ℕ) :
    ((Finset.Icc 1 N).filter fun b ↦ d ∣ b).card = N / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.zero_dvd, Nat.div_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    omega
  · have hset : (Finset.Icc 1 N).filter (fun b ↦ d ∣ b) =
        (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hb1, hbN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          omega
        · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega))
        · exact le_trans (Nat.mul_le_mul_left d hkN) (Nat.mul_div_le N d)
    rw [hset, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Nat.eq_of_mul_eq_mul_left hd h),
      Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_Icc_filter_forall_dvd (N : ℕ) (J : Finset ℕ) (m : ℕ → ℕ)
    [DecidablePred fun b ↦ ∀ t ∈ J, m t ∣ b] :
    ((Finset.Icc 1 N).filter fun b ↦ ∀ t ∈ J, m t ∣ b).card = N / J.lcm m := by
  have heq : (Finset.Icc 1 N).filter (fun b ↦ ∀ t ∈ J, m t ∣ b) =
      (Finset.Icc 1 N).filter (fun b ↦ J.lcm m ∣ b) := by
    ext b
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ Finset.lcm_dvd h, fun h t ht ↦ dvd_trans (Finset.dvd_lcm ht) h⟩
  rw [heq, card_Icc_filter_dvd]

/-- Principle of inclusion-exclusion on `Finset.Icc 1 N` for integers avoiding all multiples
`m t` (`t ∈ S`). -/
theorem card_Icc_filter_not_dvd_eq_ie (N : ℕ) (S : Finset ℕ) (m : ℕ → ℕ)
    [DecidablePred fun b ↦ ∀ t ∈ S, ¬ (m t ∣ b)] :
    (((Finset.Icc 1 N).filter fun b ↦ ∀ t ∈ S, ¬ (m t ∣ b)).card : ℤ) =
      ∑ J ∈ S.powerset, (-1 : ℤ) ^ J.card * ((N / J.lcm m : ℕ) : ℤ) := by
  classical
  have h_each : ∀ J ∈ S.powerset,
      ((N / J.lcm m : ℕ) : ℤ) =
        ∑ b ∈ Finset.Icc 1 N, if ∀ t ∈ J, m t ∣ b then (1 : ℤ) else 0 := by
    intro J _
    rw [← card_Icc_filter_forall_dvd N J m, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  calc
    (((Finset.Icc 1 N).filter fun b ↦ ∀ t ∈ S, ¬ (m t ∣ b)).card : ℤ)
        = ∑ b ∈ Finset.Icc 1 N, if ∀ t ∈ S, ¬ (m t ∣ b) then (1 : ℤ) else 0 := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            split_ifs <;> simp
    _ = ∑ b ∈ Finset.Icc 1 N, ∑ J ∈ (S.filter fun t ↦ m t ∣ b).powerset, (-1 : ℤ) ^ J.card := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sum_powerset_neg_one_pow]
          have hiff : (S.filter fun t ↦ m t ∣ b) = ∅ ↔ ∀ t ∈ S, ¬ (m t ∣ b) := by
            rw [Finset.filter_eq_empty_iff]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mpr h1) h2
          · exact absurd (hiff.mp h2) h1
          · rfl
    _ = ∑ b ∈ Finset.Icc 1 N, ∑ J ∈ S.powerset,
          if ∀ t ∈ J, m t ∣ b then (-1 : ℤ) ^ J.card else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext J
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h ↦ ⟨fun t ht ↦ (Finset.mem_filter.mp (h ht)).1,
            fun t ht ↦ (Finset.mem_filter.mp (h ht)).2⟩,
            fun ⟨h1, h2⟩ t ht ↦ Finset.mem_filter.mpr ⟨h1 ht, h2 t ht⟩⟩
    _ = ∑ J ∈ S.powerset, ∑ b ∈ Finset.Icc 1 N,
          if ∀ t ∈ J, m t ∣ b then (-1 : ℤ) ^ J.card else 0 := Finset.sum_comm
    _ = ∑ J ∈ S.powerset, (-1 : ℤ) ^ J.card * ((N / J.lcm m : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          rw [h_each J hJ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> ring

/-- Double inclusion-exclusion sum counting `P`-visible lattice points in `{1, ..., N}^2`. -/
def ieDoubleSum (P : ℕ[X]) (N : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ J ∈ (Finset.Ico 1 a).powerset,
    (-1 : ℤ) ^ J.card * ((N / J.lcm (lcmStep P a) : ℕ) : ℤ)

theorem ieDoubleSum_def (P : ℕ[X]) (N : ℕ) :
    ieDoubleSum P N =
      ∑ a ∈ Finset.Icc 1 N, ∑ J ∈ (Finset.Ico 1 a).powerset,
        (-1 : ℤ) ^ J.card * ((N / J.lcm (lcmStep P a) : ℕ) : ℤ) := rfl

/-- For any nonzero `P : ℕ[X]` and `N : ℕ`, the count of `P`-visible lattice points in
`{1, ..., N}^2` equals `ieDoubleSum P N`. -/
theorem polyCount_visibleSet_eq_ie {P : ℕ[X]} (hP : P ≠ 0) (N : ℕ) :
    ((polyCount (visibleSet P) N : ℕ) : ℤ) = ieDoubleSum P N := by
  classical
  rw [polyCount_eq_sum_filter (visibleSet P) N, Nat.cast_sum, ieDoubleSum_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have ha_pos : 0 < a := by omega
  have hPa : 0 < P.eval a := eval_pos_of_pos hP ha_pos
  have hfilt : (Finset.Icc 1 N).filter (fun b ↦ (a, b) ∈ visibleSet P) =
      (Finset.Icc 1 N).filter (fun b ↦ ∀ t ∈ Finset.Ico 1 a, ¬ (lcmStep P a t ∣ b)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, mem_visibleSet_iff]
    refine and_congr_right fun ⟨hb1, _⟩ ↦ ?_
    rw [isPolyVisible_iff_not_dvd hP]
    refine ⟨fun ⟨_, _, h⟩ t ⟨ht1, hta⟩ hdvd ↦
      h t (by omega) hta ((lcmStep_dvd_iff_dvd_mul hPa t b).mp hdvd),
      fun h ↦ ⟨ha_pos, by omega, fun t ht hta hdvd ↦
        h t ⟨by omega, hta⟩ ((lcmStep_dvd_iff_dvd_mul hPa t b).mpr hdvd)⟩⟩
  rw [hfilt, card_Icc_filter_not_dvd_eq_ie]

/-- Asymptotic box density of `visibleSet P` equals `d` if and only if `ieDoubleSum P N / N^2`
tends to `d` as `N → ∞`. -/
theorem hasPolyDensity_visibleSet_iff_ie {P : ℕ[X]} (hP : P ≠ 0) (d : ℝ) :
    HasPolyDensity (visibleSet P) d ↔
      Filter.Tendsto (fun N : ℕ ↦ (ieDoubleSum P N : ℝ) / (N : ℝ) ^ 2)
        Filter.atTop (nhds d) := by
  rw [hasPolyDensity_def]
  have hcast : ∀ N : ℕ, ((polyCount (visibleSet P) N : ℕ) : ℝ) = (ieDoubleSum P N : ℝ) := by
    intro N
    exact_mod_cast polyCount_visibleSet_eq_ie hP N
  simp_rw [hcast]

/-- Coefficient-sequence specialization of `hasPolyDensity_visibleSet_iff_ie` for
`P(x) = ∑_{i=1}^n a_i x^i` with `1 ≤ n` and `a_n ≠ 0`. -/
theorem hasPolyDensity_visibleSet_polyFromCoeffs_iff_ie {a : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (han : a n ≠ 0) (d : ℝ) :
    HasPolyDensity (visibleSet (polyFromCoeffs a n)) d ↔
      Filter.Tendsto (fun N : ℕ ↦ (ieDoubleSum (polyFromCoeffs a n) N : ℝ) / (N : ℝ) ^ 2)
        Filter.atTop (nhds d) := by
  have hdeg : 0 < (polyFromCoeffs a n).natDegree := by
    rw [polyFromCoeffs_natDegree_eq hn han]
    omega
  exact hasPolyDensity_visibleSet_iff_ie (ne_zero_of_natDegree_gt hdeg) d

/-- Quadratic step modulus `m_{a, t} = a(sa + r) / gcd(a(sa + r), t(st + r))` for the family
`s x^2 + r x`. -/
def quadStep (s r a t : ℕ) : ℕ :=
  a * (s * a + r) / Nat.gcd (a * (s * a + r)) (t * (s * t + r))

theorem quadStep_def (s r a t : ℕ) :
    quadStep s r a t =
      a * (s * a + r) / Nat.gcd (a * (s * a + r)) (t * (s * t + r)) := rfl

/-- `quadStep s r a t` coincides with `lcmStep (quadraticPoly s r) a t`. -/
theorem quadStep_eq_lcmStep (s r a t : ℕ) :
    quadStep s r a t = lcmStep (quadraticPoly s r) a t := by
  rw [quadStep_def, lcmStep_def, quadraticPoly_eval, quadraticPoly_eval]
  have ha : s * a ^ 2 + r * a = a * (s * a + r) := by ring
  have ht : s * t ^ 2 + r * t = t * (s * t + r) := by ring
  rw [ha, ht]

/-- Exact inclusion-exclusion count of `quadraticVisibleSet s r` in `{1, ..., N}^2` for any
non-degenerate quadratic family `s x^2 + r x` (`0 < s + r`). -/
theorem quadratic_visible_count_eq_ie {s r : ℕ} (hsr : 0 < s + r) (N : ℕ) :
    ((polyCount (quadraticVisibleSet s r) N : ℕ) : ℤ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ J ∈ (Finset.Ico 1 a).powerset,
        (-1 : ℤ) ^ J.card * ((N / J.lcm (quadStep s r a) : ℕ) : ℤ) := by
  have hP : quadraticPoly s r ≠ 0 := by
    intro h0
    have hev : (quadraticPoly s r).eval 1 = 0 := by rw [h0, eval_zero]
    rw [quadraticPoly_eval] at hev
    omega
  rw [quadraticVisibleSet_def, polyCount_visibleSet_eq_ie hP N, ieDoubleSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  have hlcm : J.lcm (quadStep s r a) = J.lcm (lcmStep (quadraticPoly s r) a) :=
    Finset.lcm_congr rfl fun t _ ↦ quadStep_eq_lcmStep s r a t
  rw [hlcm]

end InclusionExclusion

end Papers.arxiv_2601_15877
