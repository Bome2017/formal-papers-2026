module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Junyu Ren,
   "Pierce-Birkhoff conjecture is false", arXiv:2609.10420, https://arxiv.org/abs/2609.10420.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10420.Defs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Order.Basic

/-!
# Section 2: Separation by Quadratic Polynomials

This module formalizes Section 2 (`Lemma 4`) of `arXiv:2609.10420`: if a positively degree-2
homogeneous function `g : (Fin n → ℝ) → ℝ` has a finite lattice expression in arbitrary real
polynomials, then there exists a finite family `S` of real polynomials of total degree at most `2`
whose signs determine `SignType.sign (g x)`.

## Main declarations

* `Papers.arxiv_2609_10420.exists_quadratic_family_sign_determined`: Lemma 4 (separation by
  quadratic polynomials) of `arXiv:2609.10420`.

## Source correspondence

* Section 2 (`Lemma 4`) in `arXiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Set Topology

namespace Papers.arxiv_2609_10420

private def homComp {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ) : MvPolynomial (Fin n) ℝ :=
  p.homogeneousComponent d

private lemma eval_homComp_smul {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (t : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (t • x) (homComp p d) = t ^ d * MvPolynomial.eval x (homComp p d) := by
  have hhom : (homComp p d).IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d p
  simp only [MvPolynomial.eval_eq', Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i : Fin n, m i = d := by
    rw [← Finset.sum_subset (Finset.subset_univ m.support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
    simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (MvPolynomial.mem_support_iff.mp hm)
  rw [hdeg]
  ring

private lemma totalDegree_homComp_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ) :
    (homComp p d).totalDegree ≤ d :=
  (MvPolynomial.homogeneousComponent_isHomogeneous d p).totalDegree_le

private def polyTail {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 3 p.totalDegree, t ^ (d - 3) * MvPolynomial.eval x (homComp p d)

private lemma eval_smul_decomp {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (t • x) p =
      MvPolynomial.eval x (homComp p 0) +
        t * MvPolynomial.eval x (homComp p 1) +
        t ^ 2 * MvPolynomial.eval x (homComp p 2) +
        t ^ 3 * polyTail p x t := by
  have hdecomp : p = ∑ d ∈ Finset.range (p.totalDegree + 1), homComp p d :=
    (MvPolynomial.sum_homogeneousComponent p).symm
  have heval : MvPolynomial.eval (t • x) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * MvPolynomial.eval x (homComp p d) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ eval_homComp_smul p d t x
  rw [heval]
  rcases le_or_gt p.totalDegree 2 with hdeg | hdeg
  · have htail : polyTail p x t = 0 := by
      have hempty : Finset.Icc 3 p.totalDegree = ∅ :=
        Finset.Icc_eq_empty_of_lt (Nat.lt_of_le_of_lt hdeg (by decide))
      simp [polyTail, hempty]
    rw [htail, mul_zero, add_zero]
    have hzero : ∀ d : ℕ, p.totalDegree < d → homComp p d = 0 := by
      intro d hd
      ext m
      rw [homComp, MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hmd
      · refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
        have hmd' : ∑ i ∈ m.support, m i = d := hmd
        rw [hmd']
        exact hd
      · rfl
    have hsum3 : ∑ d ∈ Finset.range 3, t ^ d * MvPolynomial.eval x (homComp p d) =
        MvPolynomial.eval x (homComp p 0) +
          t * MvPolynomial.eval x (homComp p 1) +
          t ^ 2 * MvPolynomial.eval x (homComp p 2) := by
      simp [Finset.sum_range_succ, add_assoc]
    rw [← hsum3]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun d _ hdnot ↦ ?_
    have hd_gt : p.totalDegree < d := by
      rw [Finset.mem_range] at hdnot
      exact Nat.lt_of_not_ge fun h ↦ hdnot (Nat.lt_succ_of_le h)
    rw [hzero d hd_gt, map_zero, mul_zero]
  · have hsplit : Finset.range (p.totalDegree + 1) =
        Finset.range 3 ∪ Finset.Icc 3 p.totalDegree := by
      ext d
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 p.totalDegree) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_range, Finset.mem_Icc] at hd1 hd2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsum3 : ∑ d ∈ Finset.range 3, t ^ d * MvPolynomial.eval x (homComp p d) =
        MvPolynomial.eval x (homComp p 0) +
          t * MvPolynomial.eval x (homComp p 1) +
          t ^ 2 * MvPolynomial.eval x (homComp p 2) := by
      simp [Finset.sum_range_succ, add_assoc]
    rw [hsum3, polyTail, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd3]

private lemma continuous_polyTail {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Continuous (polyTail p x) := by
  unfold polyTail
  induction Finset.Icc 3 p.totalDegree using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert d s hd ih =>
    have heq : (fun t : ℝ ↦ ∑ k ∈ insert d s, t ^ (k - 3) * MvPolynomial.eval x (homComp p k)) =
        fun t : ℝ ↦ t ^ (d - 3) * MvPolynomial.eval x (homComp p d) +
          ∑ k ∈ s, t ^ (k - 3) * MvPolynomial.eval x (homComp p k) := by
      funext t
      exact Finset.sum_insert hd
    rw [heq]
    exact ((continuous_pow _).mul continuous_const).add ih

private def coeffTriple {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (MvPolynomial.eval x (homComp p 0),
    toLex (MvPolynomial.eval x (homComp p 1), MvPolynomial.eval x (homComp p 2)))

private lemma eventually_lt_div_sq_of_triple_lt {n : ℕ} (p₁ p₂ : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (hlt : coeffTriple p₁ x < coeffTriple p₂ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      MvPolynomial.eval (t • x) p₁ / t ^ 2 < MvPolynomial.eval (t • x) p₂ / t ^ 2 := by
  set c₁ := MvPolynomial.eval x (homComp p₁ 0)
  set c₂ := MvPolynomial.eval x (homComp p₂ 0)
  set l₁ := MvPolynomial.eval x (homComp p₁ 1)
  set l₂ := MvPolynomial.eval x (homComp p₂ 1)
  set q₁ := MvPolynomial.eval x (homComp p₁ 2)
  set q₂ := MvPolynomial.eval x (homComp p₂ 2)
  have hdiff : ∀ {t : ℝ}, 0 < t →
      MvPolynomial.eval (t • x) p₂ / t ^ 2 - MvPolynomial.eval (t • x) p₁ / t ^ 2 =
        ((c₂ - c₁) + t * ((l₂ - l₁) + t * ((q₂ - q₁) +
          t * (polyTail p₂ x t - polyTail p₁ x t)))) / t ^ 2 := by
    intro t _
    rw [eval_smul_decomp p₁ t x, eval_smul_decomp p₂ t x]
    ring
  have hcont_rem : Continuous (fun t ↦ (q₂ - q₁) + t * (polyTail p₂ x t - polyTail p₁ x t)) :=
    continuous_const.add
      (continuous_id.mul ((continuous_polyTail p₂ x).sub (continuous_polyTail p₁ x)))
  rw [coeffTriple, coeffTriple, Prod.Lex.lt_iff] at hlt
  dsimp only [ofLex_toLex] at hlt
  rcases hlt with hc | ⟨hc, hrest⟩
  · have hcont : Continuous (fun t ↦ (c₂ - c₁) + t * ((l₂ - l₁) +
        t * ((q₂ - q₁) + t * (polyTail p₂ x t - polyTail p₁ x t)))) :=
      continuous_const.add (continuous_id.mul (continuous_const.add (continuous_id.mul hcont_rem)))
    have h0 : 0 < (c₂ - c₁) + 0 * ((l₂ - l₁) +
        0 * ((q₂ - q₁) + 0 * (polyTail p₂ x 0 - polyTail p₁ x 0))) := by
      simpa using sub_pos.mpr hc
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (c₂ - c₁) + t * ((l₂ - l₁) +
        t * ((q₂ - q₁) + t * (polyTail p₂ x t - polyTail p₁ x t))) :=
      (isOpen_lt continuous_const hcont).mem_nhds h0
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
    rw [← sub_pos, hdiff ht0]
    exact div_pos ht (sq_pos_of_pos ht0)
  · rw [Prod.Lex.lt_iff] at hrest
    dsimp only [ofLex_toLex] at hrest
    have hc' : c₁ = c₂ := hc
    rcases hrest with hl | ⟨hl, hq⟩
    · have hcont : Continuous (fun t ↦ (l₂ - l₁) +
          t * ((q₂ - q₁) + t * (polyTail p₂ x t - polyTail p₁ x t))) :=
        continuous_const.add (continuous_id.mul hcont_rem)
      have h0 : 0 < (l₂ - l₁) +
          0 * ((q₂ - q₁) + 0 * (polyTail p₂ x 0 - polyTail p₁ x 0)) := by
        simpa using sub_pos.mpr hl
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (l₂ - l₁) +
          t * ((q₂ - q₁) + t * (polyTail p₂ x t - polyTail p₁ x t)) :=
        (isOpen_lt continuous_const hcont).mem_nhds h0
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
      rw [← sub_pos, hdiff ht0, hc', sub_self, zero_add]
      exact div_pos (mul_pos ht0 ht) (sq_pos_of_pos ht0)
    · have hl' : l₁ = l₂ := hl
      have h0 : 0 < (q₂ - q₁) + 0 * (polyTail p₂ x 0 - polyTail p₁ x 0) := by
        simpa using sub_pos.mpr hq
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
          0 < (q₂ - q₁) + t * (polyTail p₂ x t - polyTail p₁ x t) :=
        (isOpen_lt continuous_const hcont_rem).mem_nhds h0
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
      rw [← sub_pos, hdiff ht0, hc', hl', sub_self, sub_self, zero_add, zero_add,
        ← mul_assoc, ← sq, mul_div_cancel_left₀ _ (sq_pos_of_pos ht0).ne']
      exact ht

private def rowInfTriple {n q : ℕ} (P : Fin (q + 1) → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ ×ₗ ℝ ×ₗ ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ coeffTriple (P j) x

private def gridMinimaxTriple {n p q : ℕ}
    (P : Fin (p + 1) → Fin (q + 1) → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ ×ₗ ℝ ×ₗ ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ rowInfTriple (P i) x

private lemma minimax_eq_third_coord {n p q : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ∀ {t : ℝ}, 0 < t → ∀ x, g (t • x) = t ^ 2 * g x)
    (P : Fin (p + 1) → Fin (q + 1) → MvPolynomial (Fin n) ℝ)
    (hlat : ∀ x, g x = ⨆ i, ⨅ j, MvPolynomial.eval x (P i j))
    (x : Fin n → ℝ) :
    gridMinimaxTriple P x = toLex ((0 : ℝ), toLex ((0 : ℝ), g x)) := by
  let M : ℝ ×ₗ ℝ ×ₗ ℝ := gridMinimaxTriple P x
  have hall_ord : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ a b : Fin (p + 1) × Fin (q + 1),
        coeffTriple (P a.1 a.2) x < coeffTriple (P b.1 b.2) x →
          MvPolynomial.eval (t • x) (P a.1 a.2) / t ^ 2 <
            MvPolynomial.eval (t • x) (P b.1 b.2) / t ^ 2 := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    by_cases hlt : coeffTriple (P a.1 a.2) x < coeffTriple (P b.1 b.2) x
    · filter_upwards [eventually_lt_div_sq_of_triple_lt (P a.1 a.2) (P b.1 b.2) x hlt] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h ↦ absurd h hlt
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin (p + 1) ↦ rowInfTriple (P i) x)
  have hi₀_ge : ∀ j, M ≤ coeffTriple (P i₀ j) x := fun j ↦
    hi₀.le.trans (Finset.inf'_le (fun k ↦ coeffTriple (P i₀ k) x) (Finset.mem_univ j))
  have hj_le : ∀ i, ∃ j, coeffTriple (P i j) x ≤ M := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (q + 1) ↦ coeffTriple (P i j) x)
    exact ⟨j, hj.symm.le.trans (Finset.le_sup' (fun k ↦ rowInfTriple (P k) x) (Finset.mem_univ i))⟩
  choose jOf hjOf using hj_le
  let T : Finset (Fin (p + 1) × Fin (q + 1)) :=
    Finset.univ.filter fun ab ↦ coeffTriple (P ab.1 ab.2) x = M
  have hsandwich : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ ab ∈ T, MvPolynomial.eval (t • x) (P ab.1 ab.2) / t ^ 2 = g x := by
    filter_upwards [hall_ord, self_mem_nhdsWithin] with t hord ht0
    have hgx : g x = ⨆ i, ⨅ j, MvPolynomial.eval (t • x) (P i j) / t ^ 2 := by
      have h1 : g x = g (t • x) / t ^ 2 := by
        rw [hg ht0 x, mul_div_cancel_left₀ _ (sq_pos_of_pos ht0).ne']
      rw [h1, hlat (t • x)]
      have hsup :
          (⨆ i : Fin (p + 1), ⨅ j : Fin (q + 1), MvPolynomial.eval (t • x) (P i j)) / t ^ 2 =
          ⨆ i : Fin (p + 1), (⨅ j : Fin (q + 1), MvPolynomial.eval (t • x) (P i j)) / t ^ 2 := by
        obtain ⟨i', hi'⟩ := exists_eq_ciSup_of_finite
          (f := fun i : Fin (p + 1) ↦ ⨅ j : Fin (q + 1), MvPolynomial.eval (t • x) (P i j))
        apply le_antisymm
        · rw [← hi']
          exact le_ciSup
            (f := fun i : Fin (p + 1) ↦
              (⨅ j : Fin (q + 1), MvPolynomial.eval (t • x) (P i j)) / t ^ 2)
            (Set.toFinite _).bddAbove i'
        · refine ciSup_le fun i ↦ ?_
          exact div_le_div_of_nonneg_right
            (le_ciSup
              (f := fun k : Fin (p + 1) ↦ ⨅ j : Fin (q + 1), MvPolynomial.eval (t • x) (P k j))
              (Set.toFinite _).bddAbove i) (sq_nonneg t)
      rw [hsup]
      refine iSup_congr fun i ↦ ?_
      obtain ⟨j', hj'⟩ := exists_eq_ciInf_of_finite
        (f := fun j : Fin (q + 1) ↦ MvPolynomial.eval (t • x) (P i j))
      apply le_antisymm
      · refine le_ciInf fun j ↦ ?_
        exact div_le_div_of_nonneg_right
          (ciInf_le (f := fun k : Fin (q + 1) ↦ MvPolynomial.eval (t • x) (P i k))
            (Set.toFinite _).bddBelow j) (sq_nonneg t)
      · rw [← hj']
        exact ciInf_le (f := fun k : Fin (q + 1) ↦ MvPolynomial.eval (t • x) (P i k) / t ^ 2)
          (Set.toFinite _).bddBelow j'
    obtain ⟨i_t, hi_t⟩ := exists_eq_ciSup_of_finite
      (f := fun i : Fin (p + 1) ↦ ⨅ j : Fin (q + 1), MvPolynomial.eval (t • x) (P i j) / t ^ 2)
    obtain ⟨j_t, hj_t⟩ := exists_eq_ciInf_of_finite
      (f := fun j : Fin (q + 1) ↦ MvPolynomial.eval (t • x) (P i_t j) / t ^ 2)
    have hval : MvPolynomial.eval (t • x) (P i_t j_t) / t ^ 2 = g x := by
      rw [hj_t, hi_t, ← hgx]
    refine ⟨(i_t, j_t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hval⟩
    apply le_antisymm
    · by_contra hnotle
      have hgt : M < coeffTriple (P i_t j_t) x := not_le.mp hnotle
      have hlt' : coeffTriple (P i_t (jOf i_t)) x < coeffTriple (P i_t j_t) x :=
        lt_of_le_of_lt (hjOf i_t) hgt
      have hcontra := hord (i_t, jOf i_t) (i_t, j_t) hlt'
      have hmin_le : MvPolynomial.eval (t • x) (P i_t j_t) / t ^ 2 ≤
          MvPolynomial.eval (t • x) (P i_t (jOf i_t)) / t ^ 2 := by
        rw [hj_t]
        exact ciInf_le (Set.toFinite _).bddBelow (jOf i_t)
      linarith
    · by_contra hnotge
      have hlt : coeffTriple (P i_t j_t) x < M := not_le.mp hnotge
      have hle_row : ∀ j, MvPolynomial.eval (t • x) (P i_t j_t) / t ^ 2 <
          MvPolynomial.eval (t • x) (P i₀ j) / t ^ 2 := fun j ↦
        hord (i_t, j_t) (i₀, j) (lt_of_lt_of_le hlt (hi₀_ge j))
      obtain ⟨j', hj'⟩ := exists_eq_ciInf_of_finite
        (f := fun j : Fin (q + 1) ↦ MvPolynomial.eval (t • x) (P i₀ j) / t ^ 2)
      have hrow_ge : MvPolynomial.eval (t • x) (P i₀ j') / t ^ 2 ≤
          MvPolynomial.eval (t • x) (P i_t j_t) / t ^ 2 := by
        rw [hj', hj_t, hi_t]
        exact le_ciSup
          (f := fun i : Fin (p + 1) ↦ ⨅ j : Fin (q + 1), MvPolynomial.eval (t • x) (P i j) / t ^ 2)
          (Set.toFinite _).bddAbove i₀
      linarith [hle_row j']
  have hex_ab : ∃ ab ∈ T, ∃ᶠ t in 𝓝[>] (0 : ℝ),
      MvPolynomial.eval (t • x) (P ab.1 ab.2) / t ^ 2 = g x := by
    by_contra hall_not
    push Not at hall_not
    have hnot_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ ab ∈ T, MvPolynomial.eval (t • x) (P ab.1 ab.2) / t ^ 2 ≠ g x := by
      revert hall_not
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact Eventually.of_forall fun _ _ hab ↦ absurd hab (Finset.notMem_empty _)
      | @insert a s _ ih =>
        intro hall_not
        have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            MvPolynomial.eval (t • x) (P a.1 a.2) / t ^ 2 ≠ g x :=
          hall_not a (Finset.mem_insert_self a s)
        have hs := ih fun b hb ↦ hall_not b (Finset.mem_insert_of_mem hb)
        filter_upwards [ha, hs] with t hat hst b hb
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hat
        · exact hst b hbs
    obtain ⟨t, ⟨ab, hab, heq⟩, hne⟩ := (hsandwich.and hnot_ev).exists
    exact hne ab hab heq
  obtain ⟨⟨iStar, jStar⟩, habT, hfreq⟩ := hex_ab
  have hM_eq : M = coeffTriple (P iStar jStar) x := (Finset.mem_filter.mp habT).2.symm
  set c := MvPolynomial.eval x (homComp (P iStar jStar) 0)
  set l := MvPolynomial.eval x (homComp (P iStar jStar) 1)
  set qv := MvPolynomial.eval x (homComp (P iStar jStar) 2)
  have hlim2 : Tendsto (fun t : ℝ ↦ t ^ 2 * (MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2))
      (𝓝[>] 0) (𝓝 c) := by
    have heq : (fun t : ℝ ↦ t ^ 2 * (MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ c + t * l + t ^ 2 * qv + t ^ 3 * polyTail (P iStar jStar) x t := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      rw [mul_div_cancel₀ _ (sq_pos_of_pos ht0).ne', eval_smul_decomp]
    refine Tendsto.congr' heq.symm ?_
    have hcont : Continuous (fun t : ℝ ↦
        c + t * l + t ^ 2 * qv + t ^ 3 * polyTail (P iStar jStar) x t) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).add
        ((continuous_pow 2).mul continuous_const)).add
        ((continuous_pow 3).mul (continuous_polyTail (P iStar jStar) x))
    have h0 : c + 0 * l + 0 ^ 2 * qv + 0 ^ 3 * polyTail (P iStar jStar) x 0 = c := by ring
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at hlim
  have hc0 : c = 0 := by
    have hlim2' : Tendsto (fun t : ℝ ↦ t ^ 2 * g x) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * g x) :=
        (continuous_pow 2).mul continuous_const
      have h0 : (0 : ℝ) ^ 2 * g x = 0 := by ring
      have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0] at hlim
    have hfreq2 : ∃ᶠ t in 𝓝[>] (0 : ℝ),
        t ^ 2 * (MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2) = t ^ 2 * g x :=
      hfreq.mono fun t ht ↦ by
        dsimp only at ht
        rw [ht]
    exact tendsto_nhds_unique_of_frequently_eq hlim2 hlim2' hfreq2
  have hlim1 : Tendsto (fun t : ℝ ↦ t * (MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2))
      (𝓝[>] 0) (𝓝 l) := by
    have heq : (fun t : ℝ ↦ t * (MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ l + t * qv + t ^ 2 * polyTail (P iStar jStar) x t := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      rw [eval_smul_decomp]
      change t * ((c + t * l + t ^ 2 * qv + t ^ 3 * polyTail (P iStar jStar) x t) / t ^ 2) = _
      rw [hc0, zero_add]
      field_simp [ht0.ne']
    refine Tendsto.congr' heq.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ l + t * qv + t ^ 2 * polyTail (P iStar jStar) x t) :=
      (continuous_const.add (continuous_id.mul continuous_const)).add
        ((continuous_pow 2).mul (continuous_polyTail (P iStar jStar) x))
    have h0 : l + 0 * qv + 0 ^ 2 * polyTail (P iStar jStar) x 0 = l := by ring
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at hlim
  have hl0 : l = 0 := by
    have hlim1' : Tendsto (fun t : ℝ ↦ t * g x) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t * g x) := continuous_id.mul continuous_const
      have h0 : (0 : ℝ) * g x = 0 := by ring
      have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0] at hlim
    have hfreq1 : ∃ᶠ t in 𝓝[>] (0 : ℝ),
        t * (MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2) = t * g x :=
      hfreq.mono fun t ht ↦ by
        dsimp only at ht
        rw [ht]
    exact tendsto_nhds_unique_of_frequently_eq hlim1 hlim1' hfreq1
  have hlim0 : Tendsto (fun t : ℝ ↦ MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2)
      (𝓝[>] 0) (𝓝 qv) := by
    have heq : (fun t : ℝ ↦ MvPolynomial.eval (t • x) (P iStar jStar) / t ^ 2) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ qv + t * polyTail (P iStar jStar) x t := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      rw [eval_smul_decomp]
      change (c + t * l + t ^ 2 * qv + t ^ 3 * polyTail (P iStar jStar) x t) / t ^ 2 = _
      rw [hc0, hl0, zero_add, mul_zero, zero_add]
      field_simp [ht0.ne']
    refine Tendsto.congr' heq.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ qv + t * polyTail (P iStar jStar) x t) :=
      continuous_const.add (continuous_id.mul (continuous_polyTail (P iStar jStar) x))
    have h0 : qv + 0 * polyTail (P iStar jStar) x 0 = qv := by ring
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at hlim
  have hqv : qv = g x :=
    tendsto_nhds_unique_of_frequently_eq hlim0 tendsto_const_nhds hfreq
  change M = _
  rw [hM_eq, coeffTriple]
  change toLex (c, toLex (l, qv)) = _
  rw [hc0, hl0, hqv]

private lemma totalDegree_sub_le_of_le {n d : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p - q).totalDegree ≤ d := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add p (-q)).trans (max_le hp ?_)
  have hsupp : (-q).support = q.support := by
    ext m
    simp
  simp only [MvPolynomial.totalDegree, hsupp]
  exact hq

/-- **Lemma 4 (`arXiv:2609.10420`, Separation by quadratic polynomials)**:
If `g : (Fin n → ℝ) → ℝ` is positively homogeneous of degree `2` and admits a finite lattice
expression in arbitrary real polynomials, then there exists a finite family `S` of real
polynomials of total degree at most `2` whose signs determine `SignType.sign (g x)`. -/
theorem exists_quadratic_family_sign_determined {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ∀ {t : ℝ}, 0 < t → ∀ x, g (t • x) = t ^ 2 * g x)
    (hlat : IsPolyLatticeCombination g) :
    ∃ S : Finset (MvPolynomial (Fin n) ℝ),
      (∀ q ∈ S, q.totalDegree ≤ 2) ∧
      ∀ x y : Fin n → ℝ,
        (∀ q ∈ S, SignType.sign (MvPolynomial.eval x q) = SignType.sign (MvPolynomial.eval y q)) →
        SignType.sign (g x) = SignType.sign (g y) := by
  classical
  obtain ⟨p, q, P, hP⟩ := hlat
  let idxSet : Finset (Fin (p + 1) × Fin (q + 1)) := Finset.univ
  let S₁ : Finset (MvPolynomial (Fin n) ℝ) := idxSet.image fun ab ↦ homComp (P ab.1 ab.2) 1
  let S₂ : Finset (MvPolynomial (Fin n) ℝ) := idxSet.image fun ab ↦ homComp (P ab.1 ab.2) 2
  let S₃ : Finset (MvPolynomial (Fin n) ℝ) :=
    (idxSet ×ˢ idxSet).image fun abcd ↦
      homComp (P abcd.1.1 abcd.1.2) 1 - homComp (P abcd.2.1 abcd.2.2) 1
  let S₄ : Finset (MvPolynomial (Fin n) ℝ) :=
    (idxSet ×ˢ idxSet).image fun abcd ↦
      homComp (P abcd.1.1 abcd.1.2) 2 - homComp (P abcd.2.1 abcd.2.2) 2
  refine ⟨S₁ ∪ (S₂ ∪ (S₃ ∪ S₄)), ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      true_and, S₁, S₂, S₃, S₄, idxSet] at hr
    rcases hr with ⟨ab, rfl⟩ | ⟨ab, rfl⟩ | ⟨abcd, rfl⟩ | ⟨abcd, rfl⟩
    · exact (totalDegree_homComp_le _ 1).trans (by decide)
    · exact totalDegree_homComp_le _ 2
    · exact totalDegree_sub_le_of_le
        ((totalDegree_homComp_le _ 1).trans (by decide))
        ((totalDegree_homComp_le _ 1).trans (by decide))
    · exact totalDegree_sub_le_of_le (totalDegree_homComp_le _ 2) (totalDegree_homComp_le _ 2)
  · intro x y hsigns
    have hcoeff0 : ∀ a b, MvPolynomial.eval x (homComp (P a b) 0) =
        MvPolynomial.eval y (homComp (P a b) 0) := by
      intro a b
      rw [homComp, MvPolynomial.homogeneousComponent_zero, eval_C, eval_C]
    have hord_iff : ∀ a b : Fin (p + 1) × Fin (q + 1),
        coeffTriple (P a.1 a.2) x ≤ coeffTriple (P b.1 b.2) x ↔
          coeffTriple (P a.1 a.2) y ≤ coeffTriple (P b.1 b.2) y := by
      intro a b
      have hl_sign : SignType.sign
          (MvPolynomial.eval x (homComp (P a.1 a.2) 1) -
            MvPolynomial.eval x (homComp (P b.1 b.2) 1)) =
          SignType.sign
          (MvPolynomial.eval y (homComp (P a.1 a.2) 1) -
            MvPolynomial.eval y (homComp (P b.1 b.2) 1)) := by
        simpa using hsigns (homComp (P a.1 a.2) 1 - homComp (P b.1 b.2) 1) (by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
            true_and, S₃, idxSet]
          exact Or.inr (Or.inr (Or.inl ⟨(a, b), rfl⟩)))
      have hq_sign : SignType.sign
          (MvPolynomial.eval x (homComp (P a.1 a.2) 2) -
            MvPolynomial.eval x (homComp (P b.1 b.2) 2)) =
          SignType.sign
          (MvPolynomial.eval y (homComp (P a.1 a.2) 2) -
            MvPolynomial.eval y (homComp (P b.1 b.2) 2)) := by
        simpa using hsigns (homComp (P a.1 a.2) 2 - homComp (P b.1 b.2) 2) (by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
            true_and, S₄, idxSet]
          exact Or.inr (Or.inr (Or.inr ⟨(a, b), rfl⟩)))
      have hl_lt : MvPolynomial.eval x (homComp (P a.1 a.2) 1) <
          MvPolynomial.eval x (homComp (P b.1 b.2) 1) ↔
          MvPolynomial.eval y (homComp (P a.1 a.2) 1) <
            MvPolynomial.eval y (homComp (P b.1 b.2) 1) := by
        rw [← sub_neg, ← sign_eq_neg_one_iff, hl_sign, sign_eq_neg_one_iff, sub_neg]
      have hl_eq : MvPolynomial.eval x (homComp (P a.1 a.2) 1) =
          MvPolynomial.eval x (homComp (P b.1 b.2) 1) ↔
          MvPolynomial.eval y (homComp (P a.1 a.2) 1) =
            MvPolynomial.eval y (homComp (P b.1 b.2) 1) := by
        rw [← sub_eq_zero, ← sign_eq_zero_iff, hl_sign, sign_eq_zero_iff, sub_eq_zero]
      have hq_le : MvPolynomial.eval x (homComp (P a.1 a.2) 2) ≤
          MvPolynomial.eval x (homComp (P b.1 b.2) 2) ↔
          MvPolynomial.eval y (homComp (P a.1 a.2) 2) ≤
            MvPolynomial.eval y (homComp (P b.1 b.2) 2) := by
        rw [← sub_nonpos, ← not_lt, ← sign_eq_one_iff, hq_sign, sign_eq_one_iff, not_lt, sub_nonpos]
      simp only [coeffTriple, Prod.Lex.le_iff, hcoeff0]
      constructor
      · rintro (hc | ⟨hc, hl | ⟨hl, hq⟩⟩)
        · exact Or.inl hc
        · exact Or.inr ⟨hc, Or.inl (hl_lt.mp hl)⟩
        · exact Or.inr ⟨hc, Or.inr ⟨hl_eq.mp hl, hq_le.mp hq⟩⟩
      · rintro (hc | ⟨hc, hl | ⟨hl, hq⟩⟩)
        · exact Or.inl hc
        · exact Or.inr ⟨hc, Or.inl (hl_lt.mpr hl)⟩
        · exact Or.inr ⟨hc, Or.inr ⟨hl_eq.mpr hl, hq_le.mpr hq⟩⟩
    obtain ⟨i_x, _, hi_x⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (p + 1) ↦ rowInfTriple (P i) x)
    obtain ⟨j_x, _, hj_x⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (q + 1) ↦ coeffTriple (P i_x j) x)
    have hx_minimax : gridMinimaxTriple P x = coeffTriple (P i_x j_x) x := by
      change (Finset.univ.sup' Finset.univ_nonempty fun i ↦ rowInfTriple (P i) x) = _
      rw [hi_x, rowInfTriple, hj_x]
    have hy_minimax : gridMinimaxTriple P y = coeffTriple (P i_x j_x) y := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin (q + 1) ↦ coeffTriple (P i j) x)
        have hle_x : coeffTriple (P i j) x ≤ coeffTriple (P i_x j_x) x := by
          rw [← hj, ← hx_minimax]
          exact Finset.le_sup' (fun k ↦ rowInfTriple (P k) x) (Finset.mem_univ i)
        exact (Finset.inf'_le (fun j' ↦ coeffTriple (P i j') y) (Finset.mem_univ j)).trans
          ((hord_iff (i, j) (i_x, j_x)).mp hle_x)
      · refine le_trans ?_ (Finset.le_sup' (fun k ↦ rowInfTriple (P k) y) (Finset.mem_univ i_x))
        refine Finset.le_inf' _ _ fun j _ ↦ ?_
        have hle_x : coeffTriple (P i_x j_x) x ≤ coeffTriple (P i_x j) x := by
          rw [← hj_x]
          exact Finset.inf'_le (fun j' ↦ coeffTriple (P i_x j') x) (Finset.mem_univ j)
        exact (hord_iff (i_x, j_x) (i_x, j)).mp hle_x
    have hx_eq := hx_minimax.symm.trans (minimax_eq_third_coord hg P hP x)
    have hy_eq := hy_minimax.symm.trans (minimax_eq_third_coord hg P hP y)
    have hqx : MvPolynomial.eval x (homComp (P i_x j_x) 2) = g x := by
      have h := congrArg (fun z : ℝ ×ₗ ℝ ×ₗ ℝ ↦ (ofLex (ofLex z).2).2) hx_eq
      simpa [coeffTriple] using h
    have hqy : MvPolynomial.eval y (homComp (P i_x j_x) 2) = g y := by
      have h := congrArg (fun z : ℝ ×ₗ ℝ ×ₗ ℝ ↦ (ofLex (ofLex z).2).2) hy_eq
      simpa [coeffTriple] using h
    rw [← hqx, ← hqy]
    exact hsigns (homComp (P i_x j_x) 2) (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S₂, idxSet]
      exact Or.inr (Or.inl ⟨(i_x, j_x), rfl⟩))

end Papers.arxiv_2609_10420
