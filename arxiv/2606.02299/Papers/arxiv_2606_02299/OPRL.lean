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

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import Papers.arxiv_2606_02299.OPRLRecurrence

import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal Polynomials on the Real Line: Zeros, Interlacing, and Gauss Quadrature

This module formalizes parts (ii)–(iv) of Lemma
`lem:basic-facts-about-orthogonal-polynomials-on-real-line` from Section 5.2 of Tolibjon Ismoilov,
*Sharp sign uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`), building on
`Papers.«arxiv-2606.02299».OPRLRecurrence`.

## Main declarations

* `Papers.«arxiv-2606.02299».card_roots_oprlPsi`, `Papers.«arxiv-2606.02299».nodup_roots_oprlPsi`,
  `Papers.«arxiv-2606.02299».splits_oprlPsi`, `Papers.«arxiv-2606.02299».oprlZero`,
  `Papers.«arxiv-2606.02299».oprlSmallestZero`: the `n` distinct simple zeros of `oprlPsi μ n`
  in `(0, 1)` and their strict monotonicity.
* `Papers.«arxiv-2606.02299».oprlZero_interlace`: strict interlacing of zeros between
  consecutive degrees `n` and `n + 1`.
* `Papers.«arxiv-2606.02299».oprlIntegralLinearMap`,
  `Papers.«arxiv-2606.02299».oprlQuadratureWeight`,
  `Papers.«arxiv-2606.02299».integral_eq_sum_oprlQuadratureWeight`: `n`-point Gauss quadrature
  with positive weights, exact for polynomials of degree at most `2 * n - 1`.

## Source correspondence

* Lemma `lem:basic-facts-about-orthogonal-polynomials-on-real-line` (Section 5.2, lines
  1259–1280 of `arXiv:2606.02299v1`):
  - part (ii): `card_roots_oprlPsi`, `nodup_roots_oprlPsi`, `oprlZero`, `oprlZero_mem_Ioo`,
    `strictMono_oprlZero`, `oprlSmallestZero`;
  - part (iii): `oprlZero_interlace`;
  - part (iv): `oprlQuadratureWeight_pos`, `integral_eq_sum_oprlQuadratureWeight`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Finset MeasureTheory Polynomial
open scoped ENNReal

/-! ### Real simple zeros in `(0, 1)` -/

private lemma eval_constant_sign_on_Ioo_of_no_roots {R : ℝ[X]}
    (hR : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R.eval x ≠ 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < R.eval x) ∨ (∀ x ∈ Set.Ioo (0 : ℝ) 1, R.eval x < 0) := by
  have hhalf : R.eval (1 / 2) ≠ 0 := hR (1 / 2) ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne hhalf with hneg | hpos
  · right
    intro x hx
    by_contra hge
    push Not at hge
    have hlt : 0 < R.eval x := lt_of_le_of_ne hge (hR x hx).symm
    rcases le_total x (1 / 2) with hx0 | hx0
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx0 R.continuous.continuousOn
        ⟨hneg.le, hlt.le⟩
      exact hR c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 (by norm_num)⟩ hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx0 R.continuous.continuousOn
        ⟨hneg.le, hlt.le⟩
      exact hR c ⟨lt_of_lt_of_le (by norm_num) hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hce
  · left
    intro x hx
    by_contra hle
    push Not at hle
    have hlt : R.eval x < 0 := lt_of_le_of_ne hle (hR x hx)
    rcases le_total x (1 / 2) with hx0 | hx0
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx0 R.continuous.continuousOn
        ⟨hlt.le, hpos.le⟩
      exact hR c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 (by norm_num)⟩ hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx0 R.continuous.continuousOn
        ⟨hlt.le, hpos.le⟩
      exact hR c ⟨lt_of_lt_of_le (by norm_num) hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hce

private lemma oprlPsi_odd_roots_in_Ioo_card_ge {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    n ≤ ((oprlPsi μ n).roots.toFinset.filter
      (fun r ↦ r ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd ((oprlPsi μ n).rootMultiplicity r))).card := by
  classical
  set P := oprlPsi μ n
  have hPne : P ≠ 0 := oprlPsi_ne_zero μ n
  set S : Finset ℝ :=
    P.roots.toFinset.filter (fun r ↦ r ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd (P.rootMultiplicity r))
  by_contra hlt
  push Not at hlt
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQmon : Q.Monic := monic_prod_X_sub_C id S
  have hQdeg : Q.degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree hQmon.ne_zero,
      natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
    simpa using hlt
  have horth : ∫ x, (Q * P).eval x ∂μ = 0 := by
    have h := oprlPsi_orthog hμ hsupp n hQdeg
    rw [polyInner_def] at h
    simpa [eval_mul, mul_comm] using h
  obtain ⟨q, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hPfac : P = (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hPne (by rw [hPfac, hq0, mul_zero])
  set A : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∈ Set.Ioo (0 : ℝ) 1)
  set B : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∉ Set.Ioo (0 : ℝ) 1)
  have hsplit : P.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hSA : S ⊆ A := fun r hr ↦ by
    simp only [S, A, mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.1⟩
  let R : ℝ[X] := (∏ r ∈ B, (X - C r) ^ P.rootMultiplicity r) * q
  have hRno : ∀ x ∈ Set.Ioo (0 : ℝ) 1, R.eval x ≠ 0 := by
    intro x hx hRx
    rw [eval_mul, eval_prod] at hRx
    rcases mul_eq_zero.mp hRx with hB0 | hq0
    · rw [Finset.prod_eq_zero_iff] at hB0
      rcases hB0 with ⟨r, hrB, hr0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      have hxr : x = r := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)
      subst hxr
      exact (mem_filter.mp hrB).2 hx
    · have hmem : x ∈ q.roots := (mem_roots hqne).mpr hq0
      rw [hqroots] at hmem
      exact Multiset.notMem_zero x hmem
  have hQPeval : ∀ x : ℝ, (Q * P).eval x =
      (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) * R.eval x := by
    intro x
    have hPev : P.eval x = (∏ r ∈ A, (x - r) ^ P.rootMultiplicity r) * R.eval x := by
      conv_lhs => rw [hPfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp only [R, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hQev : Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [eval_mul, hQev, hPev, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, add_comm]
  have heven_exp : ∀ r ∈ A, Even (P.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    intro r hr
    by_cases hodd : Odd (P.rootMultiplicity r)
    · have hrS : r ∈ S := by
        simp only [S, A, mem_filter] at hr ⊢
        exact ⟨hr.1, hr.2, hodd⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrS h]
      exact hodd.add_odd odd_one
    · have hrS : r ∉ S := fun h ↦ hodd (mem_filter.mp h).2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS, add_zero]
      exact Nat.not_odd_iff_even.mp hodd
  have hprod_nonneg : ∀ x : ℝ,
      0 ≤ ∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven_exp r hr).pow_nonneg (x - r)
  have hQPne : Q * P ≠ 0 := mul_ne_zero hQmon.ne_zero hPne
  rcases eval_constant_sign_on_Ioo_of_no_roots hRno with hRpos | hRneg
  · have hpos := hμ.integral_eval_pos_of_nonneg_Ioo hsupp hQPne fun x hx ↦ by
      rw [hQPeval x]
      exact mul_nonneg (hprod_nonneg x) (hRpos x hx).le
    linarith
  · have hpos := hμ.integral_eval_pos_of_nonneg_Ioo hsupp (neg_ne_zero.mpr hQPne) fun x hx ↦ by
      rw [eval_neg, hQPeval x]
      have hle := mul_nonpos_of_nonneg_of_nonpos (hprod_nonneg x) (hRneg x hx).le
      linarith
    have hneg_int : ∫ x, (-(Q * P)).eval x ∂μ = -∫ x, (Q * P).eval x ∂μ := by
      simp [eval_neg, integral_neg]
    rw [hneg_int, horth, neg_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Total root count with multiplicity: `(oprlPsi μ n).roots.card = n`. -/
theorem card_roots_oprlPsi {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (oprlPsi μ n).roots.card = n := by
  classical
  have hodd := oprlPsi_odd_roots_in_Ioo_card_ge hμ hsupp n
  have h1 := Finset.card_filter_le (oprlPsi μ n).roots.toFinset
    (fun r ↦ r ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd ((oprlPsi μ n).rootMultiplicity r))
  have h2 := Multiset.toFinset_card_le (oprlPsi μ n).roots
  have h3 : (oprlPsi μ n).roots.card ≤ n := by
    simpa [natDegree_oprlPsi] using card_roots' (oprlPsi μ n)
  omega

/-- Distinct root count: `(oprlPsi μ n).roots.toFinset.card = n`. -/
theorem card_roots_toFinset_oprlPsi {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (oprlPsi μ n).roots.toFinset.card = n := by
  classical
  have hodd := oprlPsi_odd_roots_in_Ioo_card_ge hμ hsupp n
  have h1 := Finset.card_filter_le (oprlPsi μ n).roots.toFinset
    (fun r ↦ r ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd ((oprlPsi μ n).rootMultiplicity r))
  have h2 := Multiset.toFinset_card_le (oprlPsi μ n).roots
  rw [card_roots_oprlPsi hμ hsupp n] at h2
  omega

/-- Every monic OPRL `oprlPsi μ n` splits over `ℝ`. -/
theorem splits_oprlPsi {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite)
    (n : ℕ) :
    (oprlPsi μ n).Splits := by
  rw [splits_iff_card_roots, card_roots_oprlPsi hμ hsupp n, natDegree_oprlPsi]

/-- All roots of `oprlPsi μ n` are simple (`Nodup`). -/
theorem nodup_roots_oprlPsi {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (oprlPsi μ n).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, card_roots_toFinset_oprlPsi hμ hsupp n,
    card_roots_oprlPsi hμ hsupp n]

/-- Every `oprlPsi μ n` is separable over `ℝ`. -/
theorem separable_oprlPsi {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (oprlPsi μ n).Separable :=
  (nodup_roots_iff_of_splits (oprlPsi_ne_zero μ n) (splits_oprlPsi hμ hsupp n)).mp
    (nodup_roots_oprlPsi hμ hsupp n)

/-- Every root of `oprlPsi μ n` lies strictly inside `(0, 1)`. -/
theorem mem_Ioo_of_mem_roots_oprlPsi {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} {r : ℝ} (hr : r ∈ (oprlPsi μ n).roots) :
    r ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  set S := (oprlPsi μ n).roots.toFinset.filter
    (fun x ↦ x ∈ Set.Ioo (0 : ℝ) 1 ∧ Odd ((oprlPsi μ n).rootMultiplicity x))
  have hsub : S ⊆ (oprlPsi μ n).roots.toFinset := Finset.filter_subset _ _
  have hcard : S.card = (oprlPsi μ n).roots.toFinset.card := by
    have hle := Finset.card_le_card hsub
    have hge : n ≤ S.card := by convert oprlPsi_odd_roots_in_Ioo_card_ge hμ hsupp n
    have htot : (oprlPsi μ n).roots.toFinset.card = n := by
      convert card_roots_toFinset_oprlPsi hμ hsupp n
    omega
  have heq : S = (oprlPsi μ n).roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hrS : r ∈ S := by rw [heq]; exact Multiset.mem_toFinset.mpr hr
  exact (Finset.mem_filter.mp hrS).2.1

/-- The `k`-th smallest zero of `oprlPsi μ n` (for `k : Fin n`), defaulting to `0` if the
distinct root set does not have cardinality `n`. -/
def oprlZero (μ : Measure ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  if h : (oprlPsi μ n).roots.toFinset.card = n then
    (oprlPsi μ n).roots.toFinset.orderEmbOfFin h k
  else 0

theorem oprlZero_def (μ : Measure ℝ) (n : ℕ) (k : Fin n) :
    oprlZero μ n k =
      if h : (oprlPsi μ n).roots.toFinset.card = n then
        (oprlPsi μ n).roots.toFinset.orderEmbOfFin h k
      else 0 := by
  rfl

/-- The smallest zero of `oprlPsi μ n` for `0 < n`, defaulting to `0` at `n = 0`. -/
def oprlSmallestZero (μ : Measure ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then oprlZero μ n ⟨0, h⟩ else 0

theorem oprlSmallestZero_def (μ : Measure ℝ) (n : ℕ) :
    oprlSmallestZero μ n = if h : 0 < n then oprlZero μ n ⟨0, h⟩ else 0 := by
  rfl

private lemma oprlZero_eq_orderEmbOfFin {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (k : Fin n) :
    oprlZero μ n k =
      (oprlPsi μ n).roots.toFinset.orderEmbOfFin (card_roots_toFinset_oprlPsi hμ hsupp n) k := by
  simp only [oprlZero_def, card_roots_toFinset_oprlPsi hμ hsupp n, ↓reduceDIte]

/-- The zeros `oprlZero μ n` are strictly increasing in `k : Fin n`. -/
theorem strictMono_oprlZero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    StrictMono (oprlZero μ n) := by
  intro i j hij
  rw [oprlZero_eq_orderEmbOfFin hμ hsupp n i, oprlZero_eq_orderEmbOfFin hμ hsupp n j]
  exact ((oprlPsi μ n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_oprlPsi hμ hsupp n)).strictMono hij

/-- Every `oprlZero μ n k` belongs to `(oprlPsi μ n).roots`. -/
theorem oprlZero_mem_roots {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (k : Fin n) :
    oprlZero μ n k ∈ (oprlPsi μ n).roots := by
  rw [oprlZero_eq_orderEmbOfFin hμ hsupp n k]
  exact Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ k)

/-- Every `oprlZero μ n k` is a root of `oprlPsi μ n`. -/
theorem eval_oprlZero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite)
    (n : ℕ) (k : Fin n) :
    (oprlPsi μ n).eval (oprlZero μ n k) = 0 :=
  ((mem_roots (oprlPsi_ne_zero μ n)).mp (oprlZero_mem_roots hμ hsupp n k)).eq_zero

/-- Every `oprlZero μ n k` lies in `(0, 1)`. -/
theorem oprlZero_mem_Ioo {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite)
    (n : ℕ) (k : Fin n) :
    oprlZero μ n k ∈ Set.Ioo (0 : ℝ) 1 :=
  mem_Ioo_of_mem_roots_oprlPsi hμ hsupp (oprlZero_mem_roots hμ hsupp n k)

/-- Membership in `(oprlPsi μ n).roots` is equivalent to being `oprlZero μ n k` for some
`k : Fin n`. -/
theorem mem_roots_oprlPsi_iff_exists_oprlZero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} {x : ℝ} :
    x ∈ (oprlPsi μ n).roots ↔ ∃ k : Fin n, oprlZero μ n k = x := by
  constructor
  · intro hx
    have hx' : x ∈ ((oprlPsi μ n).roots.toFinset : Set ℝ) := Multiset.mem_toFinset.mpr hx
    rw [← Finset.range_orderEmbOfFin _ (card_roots_toFinset_oprlPsi hμ hsupp n)] at hx'
    rcases hx' with ⟨k, rfl⟩
    exact ⟨k, oprlZero_eq_orderEmbOfFin hμ hsupp n k⟩
  · rintro ⟨k, rfl⟩
    exact oprlZero_mem_roots hμ hsupp n k

/-- `oprlSmallestZero μ n` lies in `(0, 1)` for `0 < n`. -/
theorem oprlSmallestZero_mem_Ioo {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 0 < n) :
    oprlSmallestZero μ n ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [oprlSmallestZero_def, hn, ↓reduceDIte]
  exact oprlZero_mem_Ioo hμ hsupp n ⟨0, hn⟩

/-- `oprlSmallestZero μ n` is a root of `oprlPsi μ n` for `0 < n`. -/
theorem eval_oprlSmallestZero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 0 < n) :
    (oprlPsi μ n).eval (oprlSmallestZero μ n) = 0 := by
  simp only [oprlSmallestZero_def, hn, ↓reduceDIte]
  exact eval_oprlZero hμ hsupp n ⟨0, hn⟩

/-- `oprlSmallestZero μ n ≤ oprlZero μ n k` for all `k : Fin n`. -/
theorem oprlSmallestZero_le_oprlZero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (k : Fin n) :
    oprlSmallestZero μ n ≤ oprlZero μ n k := by
  have hn : 0 < n := Fin.pos k
  simp only [oprlSmallestZero_def, hn, ↓reduceDIte]
  exact (strictMono_oprlZero hμ hsupp n).monotone (Nat.zero_le k.1)

/-- Strict extremity: `oprlSmallestZero μ n < oprlZero μ n k` whenever `0 < k.1`. -/
theorem oprlSmallestZero_lt_oprlZero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} {k : Fin n} (hk : 0 < k.1) :
    oprlSmallestZero μ n < oprlZero μ n k := by
  have hn : 0 < n := Fin.pos k
  simp only [oprlSmallestZero_def, hn, ↓reduceDIte]
  exact strictMono_oprlZero hμ hsupp n hk

/-- Factorization of `oprlPsi μ n` as `Lagrange.nodal Finset.univ (oprlZero μ n)`. -/
theorem oprlPsi_eq_nodal {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite)
    (n : ℕ) :
    oprlPsi μ n = Lagrange.nodal Finset.univ (oprlZero μ n) := by
  classical
  have hsplits := splits_oprlPsi hμ hsupp n
  have hnodup := nodup_roots_oprlPsi hμ hsupp n
  have hval : (oprlPsi μ n).roots.toFinset.val = (oprlPsi μ n).roots :=
    Multiset.dedup_eq_self.mpr hnodup
  have himg : Finset.univ.image (oprlZero μ n) = (oprlPsi μ n).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr (oprlZero_mem_roots hμ hsupp n k)
    · rw [Finset.card_image_of_injective _ (strictMono_oprlZero hμ hsupp n).injective,
        Finset.card_univ, Fintype.card_fin]
      convert (card_roots_toFinset_oprlPsi hμ hsupp n).le
  conv_lhs => rw [hsplits.eq_prod_roots_of_monic (oprlPsi_monic μ n), ← hval, ← himg]
  change ∏ x ∈ Finset.univ.image (oprlZero μ n), (X - C x) =
    Lagrange.nodal Finset.univ (oprlZero μ n)
  rw [Lagrange.nodal, Finset.prod_image fun i _ j _ hij ↦
    (strictMono_oprlZero hμ hsupp n).injective hij]

/-! ### Strict interlacing of zeros -/

private lemma deriv_oprlPsi_at_oprlZero_sign {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j.1) * (oprlPsi μ n).derivative.eval (oprlZero μ n j) := by
  classical
  let r : Fin n → ℝ := oprlZero μ n
  have hmono : StrictMono r := strictMono_oprlZero hμ hsupp n
  have hderiv : (oprlPsi μ n).derivative.eval (r j) =
      ∏ i ∈ Finset.univ.erase j, (r j - r i) := by
    have hnw := congrArg Inv.inv
      (Lagrange.nodalWeight_eq_eval_derivative_nodal (v := r) (Finset.mem_univ j))
    simpa [oprlPsi_eq_nodal hμ hsupp n, r, Lagrange.nodalWeight] using hnw.symm
  let L : Finset (Fin n) := Finset.univ.filter (· < j)
  let R : Finset (Fin n) := Finset.univ.filter (j < ·)
  have hsplit : Finset.univ.erase j = L ∪ R := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, L, R]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun i hiL hiR ↦ by
    simp only [Finset.mem_filter, L, R] at hiL hiR
    exact lt_asymm hiL.2 hiR.2
  have hRcard : R.card = n - 1 - j.1 := by
    have heq : R.card = (Finset.Ioc j.1 (n - 1)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ioc.mpr ⟨hi, by omega⟩
      · rw [Finset.mem_Ioc] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [heq, Nat.card_Ioc]
  rw [hderiv, hsplit, Finset.prod_union hdisj, ← hRcard]
  have hLpos : 0 < ∏ i ∈ L, (r j - r i) := Finset.prod_pos fun i hi ↦ by
    rw [Finset.mem_filter] at hi
    exact sub_pos.mpr (hmono hi.2)
  have hRpos : 0 < (-1 : ℝ) ^ R.card * ∏ i ∈ R, (r j - r i) := by
    have hprod : (-1 : ℝ) ^ R.card * ∏ i ∈ R, (r j - r i) = ∏ i ∈ R, (r i - r j) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hprod]
    exact Finset.prod_pos fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      exact sub_pos.mpr (hmono hi.2)
  have hcalc : (-1 : ℝ) ^ R.card * ((∏ i ∈ L, (r j - r i)) * ∏ i ∈ R, (r j - r i)) =
      (∏ i ∈ L, (r j - r i)) * ((-1 : ℝ) ^ R.card * ∏ i ∈ R, (r j - r i)) := by ring
  rw [hcalc]
  exact mul_pos hLpos hRpos

private lemma deriv_oprlPsi_at_oprlZero_mul_pred_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (j : Fin (n + 1)) :
    0 < (oprlPsi μ (n + 1)).derivative.eval (oprlZero μ (n + 1) j) *
      (oprlPsi μ n).eval (oprlZero μ (n + 1) j) := by
  have hcd := oprl_christoffelDarboux_confluent hμ hsupp (Nat.le_add_left 1 n)
    (oprlZero μ (n + 1) j)
  simp only [eval_oprlZero hμ hsupp (n + 1) j, zero_mul, sub_zero, Nat.add_sub_cancel] at hcd
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1),
      (oprlPsi μ k).eval (oprlZero μ (n + 1) j) ^ 2 / oprlNormSq μ k := by
    have h0 : 0 < (oprlPsi μ 0).eval (oprlZero μ (n + 1) j) ^ 2 / oprlNormSq μ 0 := by
      simp [oprlPsi_zero, oprlNormSq_pos hμ hsupp 0]
    have hle : (oprlPsi μ 0).eval (oprlZero μ (n + 1) j) ^ 2 / oprlNormSq μ 0 ≤
        ∑ k ∈ Finset.range (n + 1),
          (oprlPsi μ k).eval (oprlZero μ (n + 1) j) ^ 2 / oprlNormSq μ k :=
      Finset.single_le_sum (f := fun k ↦
        (oprlPsi μ k).eval (oprlZero μ (n + 1) j) ^ 2 / oprlNormSq μ k)
        (fun k _ ↦ div_nonneg (sq_nonneg _) (oprlNormSq_pos hμ hsupp k).le)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    exact lt_of_lt_of_le h0 hle
  rw [hcd] at hsum_pos
  exact (div_pos_iff_of_pos_right (oprlNormSq_pos hμ hsupp n)).mp hsum_pos

/-- **Strict interlacing of zeros**: for `k : Fin n`, the `k`-th zero of `oprlPsi μ n` lies
strictly between the `k`-th and `(k + 1)`-th zeros of `oprlPsi μ (n + 1)`. -/
theorem oprlZero_interlace {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (k : Fin n) :
    oprlZero μ (n + 1) k.castSucc < oprlZero μ n k ∧
      oprlZero μ n k < oprlZero μ (n + 1) k.succ := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let r : Fin (m + 2) → ℝ := oprlZero μ (m + 2)
    have hmid : ∀ j : Fin (m + 1),
        ∃ c ∈ Set.Ioo (r j.castSucc) (r j.succ), (oprlPsi μ (m + 1)).eval c = 0 := by
      intro j
      have h1 := deriv_oprlPsi_at_oprlZero_sign hμ hsupp (m + 2) j.castSucc
      have h2 := deriv_oprlPsi_at_oprlZero_sign hμ hsupp (m + 2) j.succ
      have h3 := deriv_oprlPsi_at_oprlZero_mul_pred_pos hμ hsupp (m + 1) j.castSucc
      have h4 := deriv_oprlPsi_at_oprlZero_mul_pred_pos hμ hsupp (m + 1) j.succ
      have hpow : (-1 : ℝ) ^ (m + 2 - 1 - j.castSucc.1) *
          (-1 : ℝ) ^ (m + 2 - 1 - j.succ.1) = -1 := by
        have hjp : j.1 + 1 ≤ m + 1 := j.isLt
        rw [Fin.val_castSucc, Fin.val_succ,
          show m + 2 - 1 - j.1 = (m + 2 - 1 - (j.1 + 1)) + 1 by omega, pow_succ]
        have hsq : (-1 : ℝ) ^ (m + 2 - 1 - (j.1 + 1)) *
            (-1 : ℝ) ^ (m + 2 - 1 - (j.1 + 1)) = 1 := by
          rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
        linarith [hsq]
      have hd_neg : (oprlPsi μ (m + 2)).derivative.eval (r j.castSucc) *
          (oprlPsi μ (m + 2)).derivative.eval (r j.succ) < 0 := by
        have hpos := mul_pos h1 h2
        have hrew : ((-1 : ℝ) ^ (m + 2 - 1 - j.castSucc.1) *
              (oprlPsi μ (m + 2)).derivative.eval (r j.castSucc)) *
            ((-1 : ℝ) ^ (m + 2 - 1 - j.succ.1) *
              (oprlPsi μ (m + 2)).derivative.eval (r j.succ)) =
            ((-1 : ℝ) ^ (m + 2 - 1 - j.castSucc.1) *
              (-1 : ℝ) ^ (m + 2 - 1 - j.succ.1)) *
            ((oprlPsi μ (m + 2)).derivative.eval (r j.castSucc) *
              (oprlPsi μ (m + 2)).derivative.eval (r j.succ)) := by ring
        rw [hrew, hpow] at hpos
        linarith
      have hp_neg : (oprlPsi μ (m + 1)).eval (r j.castSucc) *
          (oprlPsi μ (m + 1)).eval (r j.succ) < 0 := by
        have hprod := mul_pos h3 h4
        have hrew : ((oprlPsi μ (m + 2)).derivative.eval (r j.castSucc) *
              (oprlPsi μ (m + 1)).eval (r j.castSucc)) *
            ((oprlPsi μ (m + 2)).derivative.eval (r j.succ) *
              (oprlPsi μ (m + 1)).eval (r j.succ)) =
            ((oprlPsi μ (m + 2)).derivative.eval (r j.castSucc) *
              (oprlPsi μ (m + 2)).derivative.eval (r j.succ)) *
            ((oprlPsi μ (m + 1)).eval (r j.castSucc) *
              (oprlPsi μ (m + 1)).eval (r j.succ)) := by ring
        rw [hrew] at hprod
        have hp_cases := (mul_pos_iff.mp hprod).resolve_left
          (not_and.mpr fun h ↦ absurd hd_neg (not_lt.mpr h.le))
        exact hp_cases.2
      have hab : r j.castSucc < r j.succ :=
        strictMono_oprlZero hμ hsupp (m + 2) j.castSucc_lt_succ
      rcases (mul_neg_iff.mp hp_neg) with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hab.le
          (oprlPsi μ (m + 1)).continuous.continuousOn ⟨hb_neg.le, ha_pos.le⟩
        have hca : r j.castSucc < c := lt_of_le_of_ne hc.1 fun h ↦ by linarith [h ▸ hce]
        have hcb : c < r j.succ := lt_of_le_of_ne hc.2 fun h ↦ by linarith [h ▸ hce]
        exact ⟨c, ⟨hca, hcb⟩, hce⟩
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hab.le
          (oprlPsi μ (m + 1)).continuous.continuousOn ⟨ha_neg.le, hb_pos.le⟩
        have hca : r j.castSucc < c := lt_of_le_of_ne hc.1 fun h ↦ by linarith [h ▸ hce]
        have hcb : c < r j.succ := lt_of_le_of_ne hc.2 fun h ↦ by linarith [h ▸ hce]
        exact ⟨c, ⟨hca, hcb⟩, hce⟩
    choose c hc_Ioo hc_root using hmid
    have hc_mono : StrictMono c := fun i j hij ↦ by
      have h1 : c i < r i.succ := (hc_Ioo i).2
      have h2 : r i.succ ≤ r j.castSucc :=
        (strictMono_oprlZero hμ hsupp (m + 2)).monotone (by change i.1 + 1 ≤ j.1; omega)
      have h3 : r j.castSucc < c j := (hc_Ioo j).1
      linarith
    have hc_mem : ∀ j : Fin (m + 1), c j ∈ (oprlPsi μ (m + 1)).roots.toFinset := fun j ↦
      Multiset.mem_toFinset.mpr ((mem_roots (oprlPsi_ne_zero μ (m + 1))).mpr (hc_root j))
    have hc_eq : c = oprlZero μ (m + 1) := by
      ext j
      rw [oprlZero_eq_orderEmbOfFin hμ hsupp (m + 1) j]
      exact congrFun
        (Finset.orderEmbOfFin_unique (card_roots_toFinset_oprlPsi hμ hsupp (m + 1)) hc_mem hc_mono)
        j
    have hck := hc_Ioo k
    rwa [hc_eq] at hck

/-! ### Gauss quadrature -/

/-- The integration linear functional `p ↦ ∫ x, p.eval x ∂μ` on `ℝ[X]`. -/
def oprlIntegralLinearMap (μ : Measure ℝ) (hμ : HasFiniteMoments μ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂μ
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (integrable_eval_of_hasFiniteMoments hμ p)
      (integrable_eval_of_hasFiniteMoments hμ q)
  map_smul' r p := by
    simp [integral_const_mul]

@[simp, grind =]
theorem oprlIntegralLinearMap_apply (μ : Measure ℝ) (hμ : HasFiniteMoments μ) (p : ℝ[X]) :
    oprlIntegralLinearMap μ hμ p = ∫ x, p.eval x ∂μ := by
  rfl

/-- The `k`-th `n`-point Gauss quadrature weight `λ_{n, k}` associated with `μ` and the zeros
`oprlZero μ n`. -/
def oprlQuadratureWeight (μ : Measure ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  ∫ x, (christoffelBasisPoly (oprlZero μ n) k).eval x ∂μ

theorem oprlQuadratureWeight_def (μ : Measure ℝ) (n : ℕ) (k : Fin n) :
    oprlQuadratureWeight μ n k = ∫ x, (christoffelBasisPoly (oprlZero μ n) k).eval x ∂μ := by
  rfl

theorem oprlQuadratureWeight_eq_christoffelNumber {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (n : ℕ) (k : Fin n) :
    oprlQuadratureWeight μ n k =
      christoffelNumber (oprlIntegralLinearMap μ hμ.hasFiniteMoments) (oprlZero μ n) k := by
  rfl

private lemma oprlPsi_orthog_mul {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) {Q : ℝ[X]} (hQ : Q.degree < (n : WithBot ℕ)) :
    oprlIntegralLinearMap μ hμ.hasFiniteMoments (oprlPsi μ n * Q) = 0 := by
  have h := oprlPsi_orthog hμ hsupp n hQ
  simpa [polyInner_def, eval_mul] using h

/-- Strict positivity of every Gauss quadrature weight `oprlQuadratureWeight μ n k > 0`. -/
theorem oprlQuadratureWeight_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (k : Fin n) :
    0 < oprlQuadratureWeight μ n k := by
  rw [oprlQuadratureWeight_eq_christoffelNumber hμ n k]
  refine christoffelNumber_pos (one_ne_zero (α := ℝ)) (strictMono_oprlZero hμ hsupp n).injective
    (by simpa [map_one, one_mul] using oprlPsi_eq_nodal hμ hsupp n)
    (fun Q hQ ↦ oprlPsi_orthog_mul hμ hsupp n hQ) (fun q hq ↦ ?_) k
  simpa [oprlIntegralLinearMap_apply, eval_pow, sq, polyInner_def] using
    hμ.polyInner_self_pos hsupp hq

/-- **Gauss quadrature exactness**: for any polynomial `q : ℝ[X]` of degree `< 2 * n`,
`∫ x, q.eval x ∂μ = ∑ k : Fin n, oprlQuadratureWeight μ n k * q.eval (oprlZero μ n k)`. -/
theorem integral_eq_sum_oprlQuadratureWeight {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) {q : ℝ[X]} (hq : q.degree < ((2 * n : ℕ) : WithBot ℕ)) :
    ∫ x, q.eval x ∂μ =
      ∑ k : Fin n, oprlQuadratureWeight μ n k * q.eval (oprlZero μ n k) := by
  simpa [oprlQuadratureWeight_eq_christoffelNumber hμ n] using
    quadrature_exact_of_degree_lt_two_mul (one_ne_zero (α := ℝ))
      (strictMono_oprlZero hμ hsupp n).injective
      (by simpa [map_one, one_mul] using oprlPsi_eq_nodal hμ hsupp n)
      (fun Q hQ ↦ oprlPsi_orthog_mul hμ hsupp n hQ) hq

/-- Gauss quadrature exactness phrased with `q.natDegree < 2 * n`. -/
theorem integral_eq_sum_oprlQuadratureWeight_of_natDegree_lt {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂μ =
      ∑ k : Fin n, oprlQuadratureWeight μ n k * q.eval (oprlZero μ n k) :=
  integral_eq_sum_oprlQuadratureWeight hμ hsupp n
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq))

/-- Gauss quadrature exactness for `1 ≤ n` and `q.natDegree ≤ 2 * n - 1`. -/
theorem integral_eq_sum_oprlQuadratureWeight_of_natDegree_le {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {q : ℝ[X]}
    (hq : q.natDegree ≤ 2 * n - 1) :
    ∫ x, q.eval x ∂μ =
      ∑ k : Fin n, oprlQuadratureWeight μ n k * q.eval (oprlZero μ n k) :=
  integral_eq_sum_oprlQuadratureWeight_of_natDegree_lt hμ hsupp (by omega)

end Papers.arxiv_2606_02299
