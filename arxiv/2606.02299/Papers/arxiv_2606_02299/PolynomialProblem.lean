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

public import Papers.arxiv_2606_02299.Lukacs
public import Papers.arxiv_2606_02299.OPRLZeros
public import Papers.arxiv_2606_02299.PolynomialReduction

/-!
# Sharp Sign Uncertainty for Polynomials on `[0, 1]` (Theorem 3)

This module formalizes Theorem 3 (`thm:sign uncertainty for polynomials`) from Section 1.5 and
Section 5.3 of Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric polynomials*
(`arXiv:2606.02299v1`), determining the exact extremal radius `Ω(μ, N)` and characterizing all
extremizers in both odd degree `N = 2n - 1` and even degree `N = 2n`.

## Main declarations

* `Papers.«arxiv-2606.02299».polyExtremizerOdd`: the odd-degree extremizer
  `(oprlPsi μ n)^2 /ₘ (X - C (oprlSmallestZero μ n))`.
* `Papers.«arxiv-2606.02299».polyExtremizerEven`: the even-degree extremizer
  `(1 - X) * ((oprlPsi (muMulOneSubX μ) n)^2 /ₘ (X - C (oprlSmallestZero (muMulOneSubX μ) n)))`.
* `Papers.«arxiv-2606.02299».polyBestSignRadius_two_mul_sub_one`: Theorem 3 part (i), proving
  `Ω(μ, 2n - 1) = x_{n, 1}` and uniqueness of extremizers up to positive scaling.
* `Papers.«arxiv-2606.02299».polyBestSignRadius_two_mul`: Theorem 3 part (ii), proving
  `Ω(μ, 2n) = ξ_{n, 1}` and uniqueness of extremizers up to positive scaling.

## Source correspondence

* Theorem `thm:sign uncertainty for polynomials` (Section 1.5, lines 401–413, and Section 5.3,
  lines 1285–1299 and 1381–1404 of `arXiv:2606.02299v1`):
  `polyExtremizerOdd`, `polyExtremizerEven`, `polyBestSignRadius_two_mul_sub_one`,
  `polyBestSignRadius_two_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Finset MeasureTheory Polynomial
open scoped ENNReal

/-! ### Extremizer polynomials and their basic properties -/

/-- The canonical odd-degree (`2n - 1`) extremizer polynomial
`Ψ_n(x; dμ)^2 / (x - x_{n, 1})`. -/
def polyExtremizerOdd (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  oprlPsi μ n ^ 2 /ₘ (X - C (oprlSmallestZero μ n))

theorem polyExtremizerOdd_def (μ : Measure ℝ) (n : ℕ) :
    polyExtremizerOdd μ n = oprlPsi μ n ^ 2 /ₘ (X - C (oprlSmallestZero μ n)) := by
  unfold polyExtremizerOdd; rfl

/-- The canonical even-degree (`2n`) extremizer polynomial
`(1 - x) Ψ_n(x; dμ₁)^2 / (x - ξ_{n, 1})` where `dμ₁ = (1 - x) dμ`. -/
def polyExtremizerEven (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  (1 - X) * polyExtremizerOdd (muMulOneSubX μ) n

theorem polyExtremizerEven_def (μ : Measure ℝ) (n : ℕ) :
    polyExtremizerEven μ n = (1 - X) * polyExtremizerOdd (muMulOneSubX μ) n := by
  unfold polyExtremizerEven; rfl

/-- Factorization `polyExtremizerOdd μ n = (X - C (oprlSmallestZero μ n)) * Q ^ 2` where
`Q = oprlPsi μ n /ₘ (X - C (oprlSmallestZero μ n))` is monic of degree `n - 1`. -/
theorem polyExtremizerOdd_eq_mul_sq {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q.natDegree = n - 1 ∧
      oprlPsi μ n = (X - C (oprlSmallestZero μ n)) * Q ∧
      polyExtremizerOdd μ n = (X - C (oprlSmallestZero μ n)) * Q ^ 2 := by
  let r : ℝ := oprlSmallestZero μ n
  let Q : ℝ[X] := oprlPsi μ n /ₘ (X - C r)
  have hQ_eq : (X - C r) * Q = oprlPsi μ n :=
    mul_divByMonic_eq_iff_isRoot.mpr (eval_oprlSmallestZero hμ hsupp hn)
  have hQ_mon : Q.Monic := (monic_X_sub_C r).of_mul_monic_left (hQ_eq.symm ▸ oprlPsi_monic μ n)
  have hQ_deg : Q.natDegree = n - 1 := by
    have hmul : (oprlPsi μ n).natDegree = 1 + Q.natDegree := by
      rw [← hQ_eq, natDegree_mul (X_sub_C_ne_zero r) hQ_mon.ne_zero, natDegree_X_sub_C]
    rw [natDegree_oprlPsi] at hmul; omega
  have hsq : oprlPsi μ n ^ 2 = (X - C r) * ((X - C r) * Q ^ 2) := by rw [← hQ_eq]; ring
  have hext : polyExtremizerOdd μ n = (X - C r) * Q ^ 2 := by
    rw [polyExtremizerOdd_def, hsq]; exact mul_divByMonic_cancel_left _ (monic_X_sub_C r)
  exact ⟨Q, hQ_mon, hQ_deg, hQ_eq.symm, hext⟩

theorem X_sub_C_mul_polyExtremizerOdd {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    (X - C (oprlSmallestZero μ n)) * polyExtremizerOdd μ n = oprlPsi μ n ^ 2 := by
  obtain ⟨Q, _, _, hΨ, hE⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn; rw [hE, hΨ]; ring

theorem polyExtremizerOdd_ne_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) : polyExtremizerOdd μ n ≠ 0 := by
  obtain ⟨Q, hQ_mon, _, _, hE⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn
  rw [hE]; exact mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero 2 hQ_mon.ne_zero)

theorem natDegree_polyExtremizerOdd {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    (polyExtremizerOdd μ n).natDegree = 2 * n - 1 := by
  obtain ⟨Q, hQ_mon, hQ_deg, _, hE⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn
  rw [hE, natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero 2 hQ_mon.ne_zero),
    natDegree_X_sub_C, natDegree_pow, hQ_deg]; omega

theorem unitIntervalRadius_polyExtremizerOdd {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    unitIntervalRadius (polyExtremizerOdd μ n) = oprlSmallestZero μ n := by
  obtain ⟨Q, hQ_mon, _, _, hE⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn
  have hr_Ioo := oprlSmallestZero_mem_Ioo hμ hsupp hn
  rw [hE]; exact unitIntervalRadius_X_sub_C_mul_nonneg ⟨hr_Ioo.1.le, hr_Ioo.2.le⟩
    (pow_ne_zero 2 hQ_mon.ne_zero) (fun _ _ ↦ by simp [eval_pow, sq_nonneg])

theorem integral_polyExtremizerOdd {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, (polyExtremizerOdd μ n).eval x ∂μ = 0 := by
  rw [integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ hsupp hn
    (natDegree_polyExtremizerOdd hμ hsupp hn).le]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmul_ev := congrArg (eval (oprlZero μ n k)) (X_sub_C_mul_polyExtremizerOdd hμ hsupp hn)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_oprlZero hμ hsupp n k] at hmul_ev
  rcases eq_or_lt_of_le (Nat.zero_le k.1) with hk0 | hk_pos
  · obtain ⟨Q, _, _, _, hE⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn
    have hz_eq : oprlZero μ n k = oprlSmallestZero μ n := by
      rw [oprlSmallestZero_def, dite_eq_left (Nat.pos_of_ne_zero (by omega))]
      congr 1; exact Fin.ext hk0.symm
    rw [hE, hz_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero]
  · have hne : oprlZero μ n k - oprlSmallestZero μ n ≠ 0 :=
      sub_ne_zero.mpr (oprlSmallestZero_lt_oprlZero hμ hsupp hk_pos).ne'
    have hmul0 : (oprlZero μ n k - oprlSmallestZero μ n) *
        (polyExtremizerOdd μ n).eval (oprlZero μ n k) = 0 := by
      simpa using hmul_ev
    rw [(mul_eq_zero.mp hmul0).resolve_left hne, mul_zero]

theorem polyExtremizerOdd_mem_polySignUncertaintyClass {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    polyExtremizerOdd μ n ∈ polySignUncertaintyClass μ (2 * n - 1) :=
  mem_polySignUncertaintyClass_iff_of_unitInterval.mpr
    ⟨(natDegree_polyExtremizerOdd hμ hsupp hn).le, (integral_polyExtremizerOdd hμ hsupp hn).le⟩

theorem polyExtremizerEven_ne_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) : polyExtremizerEven μ n ≠ 0 := by
  have h1X : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  exact mul_ne_zero h1X
    (polyExtremizerOdd_ne_zero hμ.muMulOneSubX (hμ.support_infinite_muMulOneSubX hsupp) hn)

theorem natDegree_polyExtremizerEven {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    (polyExtremizerEven μ n).natDegree = 2 * n := by
  have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  have h1X_deg : (1 - X : ℝ[X]).natDegree = 1 := by compute_degree!
  have hμ₁ := hμ.muMulOneSubX; have hsupp₁ := hμ.support_infinite_muMulOneSubX hsupp
  rw [polyExtremizerEven_def, natDegree_mul h1X_ne (polyExtremizerOdd_ne_zero hμ₁ hsupp₁ hn),
    h1X_deg, natDegree_polyExtremizerOdd hμ₁ hsupp₁ hn]
  omega

theorem unitIntervalRadius_polyExtremizerEven {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    unitIntervalRadius (polyExtremizerEven μ n) = oprlSmallestZero (muMulOneSubX μ) n := by
  have hμ₁ := hμ.muMulOneSubX; have hsupp₁ := hμ.support_infinite_muMulOneSubX hsupp
  obtain ⟨Q₁, hQ₁_mon, _, _, hE₁⟩ := polyExtremizerOdd_eq_mul_sq hμ₁ hsupp₁ hn
  have hrew : polyExtremizerEven μ n =
      (X - C (oprlSmallestZero (muMulOneSubX μ) n)) * ((1 - X) * Q₁ ^ 2) := by
    rw [polyExtremizerEven_def, hE₁]; ring
  have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  have hr_Ioo := oprlSmallestZero_mem_Ioo hμ₁ hsupp₁ hn
  rw [hrew]; exact unitIntervalRadius_X_sub_C_mul_nonneg ⟨hr_Ioo.1.le, hr_Ioo.2.le⟩
    (mul_ne_zero h1X_ne (pow_ne_zero 2 hQ₁_mon.ne_zero))
    (fun _ hx ↦ by
      simp only [eval_mul, eval_sub, eval_one, eval_X, eval_pow]
      exact mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _))

theorem integral_polyExtremizerEven {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, (polyExtremizerEven μ n).eval x ∂μ = 0 := by
  have hfun : (fun x ↦ (polyExtremizerEven μ n).eval x) =
      fun x ↦ (1 - x) * (polyExtremizerOdd (muMulOneSubX μ) n).eval x := by
    ext x; simp [polyExtremizerEven_def]
  rw [hfun, ← hμ.integral_muMulOneSubX]
  exact integral_polyExtremizerOdd hμ.muMulOneSubX (hμ.support_infinite_muMulOneSubX hsupp) hn

theorem polyExtremizerEven_mem_polySignUncertaintyClass {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    polyExtremizerEven μ n ∈ polySignUncertaintyClass μ (2 * n) :=
  mem_polySignUncertaintyClass_iff_of_unitInterval.mpr
    ⟨(natDegree_polyExtremizerEven hμ hsupp hn).le, (integral_polyExtremizerEven hμ hsupp hn).le⟩

/-! ### Private uniqueness helpers for Gauss quadrature equality cases -/

private lemma oprlPsi_div_smallestZero_eq_prod {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    oprlPsi μ n /ₘ (X - C (oprlSmallestZero μ n)) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < k.1), (X - C (oprlZero μ n k)) := by
  obtain ⟨Q, _, _, hΨ, _⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn
  have hnodal := oprlPsi_eq_nodal hμ hsupp n
  rw [Lagrange.nodal] at hnodal
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert ⟨0, hn⟩ (Finset.univ.filter (fun k : Fin n ↦ 0 < k.1)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    rcases eq_or_lt_of_le (Nat.zero_le k.1) with hk0 | hk_pos
    · exact Or.inl (Fin.ext hk0.symm)
    · exact Or.inr hk_pos
  rw [hsplit, Finset.prod_insert (by simp)] at hnodal
  have hr0 : oprlZero μ n ⟨0, hn⟩ = oprlSmallestZero μ n := by
    rw [oprlSmallestZero_def, dite_eq_left (by omega : 0 < n)]
  rw [hr0, hΨ] at hnodal
  have hQ_eq : Q = ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < k.1), (X - C (oprlZero μ n k)) :=
    mul_left_cancel₀ (X_sub_C_ne_zero _) hnodal
  rw [← hQ_eq]
  apply mul_left_cancel₀ (X_sub_C_ne_zero (oprlSmallestZero μ n))
  rw [mul_divByMonic_eq_iff_isRoot.mpr (eval_oprlSmallestZero hμ hsupp hn), hΨ]

private lemma eq_C_mul_sq_of_nonneg_Icc_of_vanish_oprlZero_pos {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ[X]} (hs_ne : s ≠ 0) (hs_deg : s.natDegree ≤ 2 * n - 2)
    (hs_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.eval x)
    (hvan : ∀ k : Fin n, 0 < k.1 → s.eval (oprlZero μ n k) = 0) :
    ∃ c : ℝ, 0 < c ∧ (X - C (oprlSmallestZero μ n)) * s = c • polyExtremizerOdd μ n := by
  obtain ⟨Q, hQ_mon, hQ_deg, hΨ, hE⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn
  have hQ_prod : Q = ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < k.1),
      (X - C (oprlZero μ n k)) := by
    have hdiv := oprlPsi_div_smallestZero_eq_prod hμ hsupp hn
    have hquot : oprlPsi μ n /ₘ (X - C (oprlSmallestZero μ n)) = Q := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero _)
      rw [mul_divByMonic_eq_iff_isRoot.mpr (eval_oprlSmallestZero hμ hsupp hn), hΨ]
    rwa [hquot] at hdiv
  have hQ_dvd_s : Q ^ 2 ∣ s := by
    rw [hQ_prod, ← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((strictMono_oprlZero hμ hsupp n).injective.ne hij)).isUnit).pow)
      fun k hk ↦ ?_
    have hk_pos : 0 < k.1 := (Finset.mem_filter.mp hk).2
    have hpos_m := (rootMultiplicity_pos hs_ne).mpr (hvan k hk_pos)
    obtain ⟨m, hm⟩ := even_rootMultiplicity_of_nonneg_on_Ioo hs_ne
      (fun x hx ↦ hs_nn x ⟨hx.1.le, hx.2.le⟩) (oprlZero_mem_Ioo hμ hsupp n k)
    exact (pow_dvd_pow _ (by omega : 2 ≤ s.rootMultiplicity (oprlZero μ n k))).trans
      (pow_rootMultiplicity_dvd s (oprlZero μ n k))
  obtain ⟨u, hsu⟩ := hQ_dvd_s
  have hu_ne : u ≠ 0 := fun h0 ↦ hs_ne (by rw [hsu, h0, mul_zero])
  have hu_deg0 : u.natDegree = 0 := by
    have hmul : s.natDegree = (Q ^ 2).natDegree + u.natDegree := by
      rw [hsu, natDegree_mul (pow_ne_zero 2 hQ_mon.ne_zero) hu_ne]
    rw [natDegree_pow, hQ_deg] at hmul; omega
  let c : ℝ := u.coeff 0
  have hu_eq : u = C c := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
  have hc_ne : c ≠ 0 := fun h0 ↦ hu_ne (by rw [hu_eq, h0, map_zero])
  obtain ⟨x₀, hx₀_Ioo, hx₀_not⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hQ_ne0 : Q.eval x₀ ≠ 0 := fun h0 ↦
    hx₀_not (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hQ_mon.ne_zero).mpr h0)))
  have hsnn := hs_nn x₀ ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
  rw [hsu, hu_eq, eval_mul, eval_pow, eval_C] at hsnn
  refine ⟨c, lt_of_le_of_ne (nonneg_of_mul_nonneg_right hsnn (sq_pos_of_ne_zero hQ_ne0))
    hc_ne.symm, ?_⟩
  rw [hE, hsu, hu_eq, Polynomial.smul_eq_C_mul]; ring

private lemma eq_zero_of_natDegree_lt_of_vanish_oprlZero {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {n : ℕ} {a : ℝ[X]}
    (ha_deg : a.natDegree < n) (hvan : ∀ k : Fin n, a.eval (oprlZero μ n k) = 0) : a = 0 := by
  by_contra ha_ne
  have hsub : Finset.univ.image (oprlZero μ n) ⊆ a.roots.toFinset := fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots ha_ne).mpr (hvan k))
  have hcard1 : (Finset.univ.image (oprlZero μ n)).card = n := by
    rw [Finset.card_image_of_injective _ (strictMono_oprlZero hμ hsupp n).injective,
      Finset.card_univ, Fintype.card_fin]
  have hle := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le a.roots).trans (card_roots' a))
  omega

private lemma eq_C_mul_quot_of_natDegree_le_of_vanish_oprlZero_pos {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {b : ℝ[X]} (hb_ne : b ≠ 0) (hb_deg : b.natDegree ≤ n - 1)
    (hvan : ∀ k : Fin n, 0 < k.1 → b.eval (oprlZero μ n k) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ b = C c * (oprlPsi μ n /ₘ (X - C (oprlSmallestZero μ n))) := by
  obtain ⟨Q, hQ_mon, hQ_deg, hΨ, _⟩ := polyExtremizerOdd_eq_mul_sq hμ hsupp hn
  have hQ_quot : oprlPsi μ n /ₘ (X - C (oprlSmallestZero μ n)) = Q := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero _)
    rw [mul_divByMonic_eq_iff_isRoot.mpr (eval_oprlSmallestZero hμ hsupp hn), hΨ]
  have hQ_dvd_b : Q ∣ b := by
    rw [← hQ_quot, oprlPsi_div_smallestZero_eq_prod hμ hsupp hn]
    exact Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr ((strictMono_oprlZero hμ hsupp n).injective.ne hij)).isUnit)
      (fun k hk ↦ dvd_iff_isRoot.mpr (hvan k (Finset.mem_filter.mp hk).2))
  obtain ⟨u, hbu⟩ := hQ_dvd_b
  have hu_ne : u ≠ 0 := fun h0 ↦ hb_ne (by rw [hbu, h0, mul_zero])
  have hu_deg0 : u.natDegree = 0 := by
    have hmul : b.natDegree = Q.natDegree + u.natDegree := by
      rw [hbu, natDegree_mul hQ_mon.ne_zero hu_ne]
    rw [hQ_deg] at hmul; omega
  let c : ℝ := u.coeff 0
  have hu_eq : u = C c := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
  refine ⟨c, fun h0 ↦ hu_ne (by rw [hu_eq, h0, map_zero]), ?_⟩
  rw [hbu, hu_eq, hQ_quot, mul_comm]

private lemma eq_single_sign_change_of_extremizer {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {N : ℕ} {p : ℝ[X]} (hp : p ∈ polySignUncertaintyClass μ N)
    (hp_ne : p ≠ 0) {r : ℝ} (hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1) (hrad_p : unitIntervalRadius p = r)
    (hlower : ∀ q : ℝ[X], q.natDegree ≤ N - 1 →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) → r * ∫ x, q.eval x ∂μ ≤ ∫ x, x * q.eval x ∂μ) :
    ∃ s₀ : ℝ[X], s₀ ≠ 0 ∧ s₀.natDegree ≤ N - 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s₀.eval x) ∧ p = (X - C r) * s₀ ∧
      ∫ x, ((X - C r) * s₀).eval x ∂μ = 0 := by
  have hp' := mem_polySignUncertaintyClass_iff_of_unitInterval.mp hp
  obtain ⟨s₀, hs₀_ne, hs₀_nn, hdeg_le, hpt_le⟩ :=
    factor_single_sign_change_of_unitIntervalRadius_lt_one hp_ne
      (by rw [hrad_p]; exact hr_Ioo.1) (by rw [hrad_p]; exact hr_Ioo.2)
  rw [hrad_p] at hdeg_le hpt_le
  have hs₀_deg : s₀.natDegree ≤ N - 1 := by
    have hmul : ((X - C r) * s₀).natDegree = 1 + s₀.natDegree := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hs₀_ne, natDegree_X_sub_C]
    have := hdeg_le.trans hp'.1; omega
  have hint_s₀ : 0 ≤ ∫ x, ((X - C r) * s₀).eval x ∂μ := by
    have hXs : (fun x ↦ x * s₀.eval x) = fun x ↦ (X * s₀).eval x := by ext x; simp
    have hev_eq : (fun x ↦ ((X - C r) * s₀).eval x) =
        fun x ↦ (X * s₀).eval x - r * s₀.eval x := by
      ext x; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
    rw [hev_eq, integral_sub (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments (X * s₀))
      ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments s₀).const_mul r),
      integral_const_mul, ← hXs]
    linarith [hlower s₀ hs₀_deg hs₀_nn]
  have hint_p_le : ∫ x, ((X - C r) * s₀).eval x ∂μ ≤ ∫ x, p.eval x ∂μ := by
    refine integral_mono_ae (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments _)
      (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments p) ?_
    filter_upwards [hμ.ae_mem_Icc] with x hx; exact hpt_le x hx
  have hp_eq_mul : p = (X - C r) * s₀ := by
    by_contra hne_diff
    let diff : ℝ[X] := p - (X - C r) * s₀
    have hdiff_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ diff.eval x := fun x hx ↦ by
      simp only [diff, eval_sub]; linarith [hpt_le x hx]
    have hdiff_pos := hμ.integral_eval_pos_of_nonneg hsupp (sub_ne_zero.mpr hne_diff) hdiff_nn
    have hdiff_int : ∫ x, diff.eval x ∂μ =
        ∫ x, p.eval x ∂μ - ∫ x, ((X - C r) * s₀).eval x ∂μ := by
      have hdiff_fun : (fun x ↦ diff.eval x) = fun x ↦ p.eval x - ((X - C r) * s₀).eval x := by
        ext x; simp [diff]
      rw [hdiff_fun]
      exact integral_sub (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments p)
        (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments ((X - C r) * s₀))
    linarith [hp'.2]
  exact ⟨s₀, hs₀_ne, hs₀_deg, hs₀_nn, hp_eq_mul, by linarith [hp'.2]⟩

private lemma sum_quadrature_X_sub_C_mul_sq_eq_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} {r : ℝ} (hr : r ≤ oprlSmallestZero μ n)
    {e : ℕ} {f : ℝ[X]}
    (hsum : ∑ k : Fin n, oprlQuadratureWeight μ n k *
      ((X - C r) * (X ^ e * f ^ 2)).eval (oprlZero μ n k) = 0)
    {k : Fin n} (hk : r < oprlZero μ n k) : f.eval (oprlZero μ n k) = 0 := by
  have hk_term := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
    exact mul_nonneg (oprlQuadratureWeight_pos hμ hsupp n j).le
      (mul_nonneg (sub_nonneg.mpr (hr.trans (oprlSmallestZero_le_oprlZero hμ hsupp j)))
        (mul_nonneg (pow_nonneg (oprlZero_mem_Ioo hμ hsupp n j).1.le e) (sq_nonneg _)))).mp
    hsum k (Finset.mem_univ k)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hk_term
  have hw_ne := (oprlQuadratureWeight_pos hμ hsupp n k).ne'
  have hsub_ne := (sub_pos.mpr hk).ne'
  have hpow_ne := (pow_pos (oprlZero_mem_Ioo hμ hsupp n k).1 e).ne'
  have h1 : (oprlZero μ n k - r) * (oprlZero μ n k ^ e * f.eval (oprlZero μ n k) ^ 2) = 0 :=
    (mul_eq_zero.mp hk_term).resolve_left hw_ne
  have h2 : oprlZero μ n k ^ e * f.eval (oprlZero μ n k) ^ 2 = 0 :=
    (mul_eq_zero.mp h1).resolve_left hsub_ne
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hpow_ne)

/-! ### Theorem 3: Sharp sign uncertainty for polynomials on `[0, 1]` -/

/-- **Theorem 3, part (i)** (`thm:sign uncertainty for polynomials`): for a finite Borel measure
`μ` supported on `[0, 1]` with infinite support and `n ≥ 1`, `Ω(μ, 2n - 1) = x_{n, 1}`, the
polynomial `p(x) = Ψ_n(x; dμ)^2 / (x - x_{n, 1})` is an extremizer, and every nonzero extremizer is
a positive scalar multiple of this polynomial. -/
theorem polyBestSignRadius_two_mul_sub_one {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    polyBestSignRadius μ (2 * n - 1) = oprlSmallestZero μ n ∧
      polyExtremizerOdd μ n ∈ polySignUncertaintyClass μ (2 * n - 1) ∧
      polyExtremizerOdd μ n ≠ 0 ∧
      unitIntervalRadius (polyExtremizerOdd μ n) = oprlSmallestZero μ n ∧
      ∀ p ∈ polySignUncertaintyClass μ (2 * n - 1), p ≠ 0 →
        unitIntervalRadius p = oprlSmallestZero μ n →
          ∃ C : ℝ, 0 < C ∧ p = C • polyExtremizerOdd μ n := by
  let r : ℝ := oprlSmallestZero μ n
  have hlower : ∀ q : ℝ[X], q.natDegree ≤ (2 * n - 1) - 1 →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) →
      r * ∫ x, q.eval x ∂μ ≤ ∫ x, x * q.eval x ∂μ := by
    intro q hq_deg hq_nn
    have hXq_deg : (X * q).natDegree ≤ 2 * n - 1 :=
      natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    have hXq_fun : (fun x ↦ x * q.eval x) = fun x ↦ (X * q).eval x := by ext x; simp
    rw [hXq_fun, integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ hsupp hn hXq_deg,
      integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ hsupp hn (hq_deg.trans (by omega)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [eval_mul, eval_X]
    have hw_pos := oprlQuadratureWeight_pos hμ hsupp n k
    have hxk_Ioo := oprlZero_mem_Ioo hμ hsupp n k
    have hq_ev_nn := hq_nn _ ⟨hxk_Ioo.1.le, hxk_Ioo.2.le⟩
    have hr_le : r ≤ oprlZero μ n k := by
      dsimp only [r]; exact oprlSmallestZero_le_oprlZero hμ hsupp k
    have h1 : r * q.eval (oprlZero μ n k) ≤ oprlZero μ n k * q.eval (oprlZero μ n k) :=
      mul_le_mul_of_nonneg_right hr_le hq_ev_nn
    calc r * (oprlQuadratureWeight μ n k * q.eval (oprlZero μ n k))
        = oprlQuadratureWeight μ n k * (r * q.eval (oprlZero μ n k)) := by ring
      _ ≤ oprlQuadratureWeight μ n k * (oprlZero μ n k * q.eval (oprlZero μ n k)) :=
          mul_le_mul_of_nonneg_left h1 hw_pos.le
  have hval : polyBestSignRadius μ (2 * n - 1) = r := by
    refine le_antisymm ?_ ?_
    · dsimp only [r]; rw [← unitIntervalRadius_polyExtremizerOdd hμ hsupp hn]
      exact polyBestSignRadius_le (polyExtremizerOdd_mem_polySignUncertaintyClass hμ hsupp hn)
        (polyExtremizerOdd_ne_zero hμ hsupp hn)
    · rw [polyBestSignRadius_eq_sInf_mul_div hμ hsupp (by omega)]
      refine le_csInf ⟨_, ⟨X ^ (2 * n - 2), ⟨by
        rw [degree_X_pow, show 2 * n - 2 = 2 * n - 1 - 1 by omega],
        fun x hx ↦ by simp only [eval_pow, eval_X]; exact pow_nonneg hx.1 _⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, ⟨hq_deg, hq_nn⟩, rfl⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg
      have hq_ndeg : q.natDegree = (2 * n - 1) - 1 := by
        rw [degree_eq_natDegree hq_ne] at hq_deg; exact WithBot.coe_inj.mp hq_deg
      exact (le_div_iff₀ (hμ.integral_eval_pos_of_nonneg hsupp hq_ne hq_nn)).mpr
        (hlower q hq_ndeg.le hq_nn)
  refine ⟨hval, polyExtremizerOdd_mem_polySignUncertaintyClass hμ hsupp hn,
    polyExtremizerOdd_ne_zero hμ hsupp hn, unitIntervalRadius_polyExtremizerOdd hμ hsupp hn, ?_⟩
  intro p hp hp_ne hrad_p
  obtain ⟨s₀, hs₀_ne, hs₀_deg, hs₀_nn, hp_eq_mul, hint_zero⟩ :=
    eq_single_sign_change_of_extremizer hμ hsupp hp hp_ne
      (oprlSmallestZero_mem_Ioo hμ hsupp hn) hrad_p hlower
  have hp' := mem_polySignUncertaintyClass_iff_of_unitInterval.mp hp
  rw [integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ hsupp hn
    (hp_eq_mul ▸ hp'.1)] at hint_zero
  have hvan : ∀ k : Fin n, 0 < k.1 → s₀.eval (oprlZero μ n k) = 0 := by
    intro k hk_pos
    have hk_term := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_nonneg (oprlQuadratureWeight_pos hμ hsupp n j).le
        (mul_nonneg (sub_nonneg.mpr (oprlSmallestZero_le_oprlZero hμ hsupp j))
          (hs₀_nn _ ⟨(oprlZero_mem_Ioo hμ hsupp n j).1.le,
            (oprlZero_mem_Ioo hμ hsupp n j).2.le⟩))).mp hint_zero k (Finset.mem_univ k)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hk_term
    have h1 : (oprlZero μ n k - oprlSmallestZero μ n) * s₀.eval (oprlZero μ n k) = 0 :=
      (mul_eq_zero.mp hk_term).resolve_left (oprlQuadratureWeight_pos hμ hsupp n k).ne'
    exact (mul_eq_zero.mp h1).resolve_left
      (sub_pos.mpr (oprlSmallestZero_lt_oprlZero hμ hsupp hk_pos)).ne'
  obtain ⟨C, hC_pos, hC_eq⟩ := eq_C_mul_sq_of_nonneg_Icc_of_vanish_oprlZero_pos hμ hsupp hn
    hs₀_ne (by omega) hs₀_nn hvan
  exact ⟨C, hC_pos, by rw [hp_eq_mul]; exact hC_eq⟩

/-- **Theorem 3, part (ii)** (`thm:sign uncertainty for polynomials`): for a finite Borel measure
`μ` supported on `[0, 1]` with infinite support, `n ≥ 1`, and `dμ₁(x) = (1 - x) dμ(x)`,
`Ω(μ, 2n) = ξ_{n, 1}`, the polynomial `p(x) = (1 - x) Ψ_n(x; dμ₁)^2 / (x - ξ_{n, 1})` is an
extremizer, and every nonzero extremizer is a positive scalar multiple of this polynomial. -/
theorem polyBestSignRadius_two_mul {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    polyBestSignRadius μ (2 * n) = oprlSmallestZero (muMulOneSubX μ) n ∧
      polyExtremizerEven μ n ∈ polySignUncertaintyClass μ (2 * n) ∧
      polyExtremizerEven μ n ≠ 0 ∧
      unitIntervalRadius (polyExtremizerEven μ n) = oprlSmallestZero (muMulOneSubX μ) n ∧
      ∀ p ∈ polySignUncertaintyClass μ (2 * n), p ≠ 0 →
        unitIntervalRadius p = oprlSmallestZero (muMulOneSubX μ) n →
          ∃ C : ℝ, 0 < C ∧ p = C • polyExtremizerEven μ n := by
  let μ₁ : Measure ℝ := muMulOneSubX μ; let μ₀ : Measure ℝ := muMulX μ
  have hμ₁ := hμ.muMulOneSubX; have hsupp₁ := hμ.support_infinite_muMulOneSubX hsupp
  have hμ₀ := hμ.muMulX; have hsupp₀ := hμ.support_infinite_muMulX hsupp
  let ξ₁ : ℝ := oprlSmallestZero μ₁ n
  have hξ₁_lt_x₁ : ξ₁ < oprlSmallestZero μ n := by
    dsimp only [ξ₁, μ₁]
    rw [oprlSmallestZero_def, dite_eq_left (by omega : 0 < n),
      oprlSmallestZero_def, dite_eq_left (by omega : 0 < n)]
    exact (oprlZero_comparison hμ hsupp n ⟨0, hn⟩).1
  have hξ₁_lt_ζ₁ : ξ₁ < oprlSmallestZero μ₀ n := hξ₁_lt_x₁.trans (by
    dsimp only [μ₀]
    rw [oprlSmallestZero_def, dite_eq_left (by omega : 0 < n),
      oprlSmallestZero_def, dite_eq_left (by omega : 0 < n)]
    exact (oprlZero_comparison hμ hsupp n ⟨0, hn⟩).2)
  have h1X_deg : (1 - X : ℝ[X]).natDegree = 1 := by compute_degree!
  have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  have hlower : ∀ q : ℝ[X], q.natDegree ≤ (2 * n) - 1 →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) →
      ξ₁ * ∫ x, q.eval x ∂μ ≤ ∫ x, x * q.eval x ∂μ := by
    intro q hq_deg hq_nn
    by_cases hq_odd : Odd q.natDegree
    · obtain ⟨a, b, hq_rep, ha_deg, hb_deg⟩ := lukacs_odd hq_odd hq_nn
      have ha_d : a.natDegree ≤ n - 1 := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [natDegree_mul X_ne_zero (pow_ne_zero 2 ha0), natDegree_X, natDegree_pow] at ha_deg
          omega
      have hb_d : b.natDegree ≤ n - 1 := by
        by_cases hb0 : b = 0
        · simp [hb0]
        · rw [natDegree_mul h1X_ne (pow_ne_zero 2 hb0), h1X_deg, natDegree_pow] at hb_deg
          omega
      have hint_num : ∫ x, x * q.eval x ∂μ =
          ∫ x, (X * a ^ 2).eval x ∂μ₀ + ∫ x, (X * b ^ 2).eval x ∂μ₁ := by
        have h1 : (fun x ↦ x * q.eval x) =
            fun x ↦ x * (X * a ^ 2).eval x + (1 - x) * (X * b ^ 2).eval x := by
          ext x; rw [hq_rep]
          simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_pow]; ring
        rw [h1, integral_add
          ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments (X * (X * a ^ 2))).congr
            (Filter.Eventually.of_forall fun x ↦ by simp))
          ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments
            ((1 - X) * (X * b ^ 2))).congr (Filter.Eventually.of_forall fun x ↦ by simp)),
          ← hμ.integral_muMulX, ← hμ.integral_muMulOneSubX]
      have hint_den : ∫ x, q.eval x ∂μ =
          ∫ x, (a ^ 2).eval x ∂μ₀ + ∫ x, (b ^ 2).eval x ∂μ₁ := by
        have h1 : (fun x ↦ q.eval x) =
            fun x ↦ x * (a ^ 2).eval x + (1 - x) * (b ^ 2).eval x := by
          ext x; rw [hq_rep]
          simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
        rw [h1, integral_add
          ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments (X * a ^ 2)).congr
            (Filter.Eventually.of_forall fun x ↦ by simp))
          ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments ((1 - X) * b ^ 2)).congr
            (Filter.Eventually.of_forall fun x ↦ by simp)),
          ← hμ.integral_muMulX, ← hμ.integral_muMulOneSubX]
      have hXa2 : (X * a ^ 2).natDegree ≤ 2 * n - 1 :=
        natDegree_mul_le.trans (by rw [natDegree_X, natDegree_pow]; omega)
      have hXb2 : (X * b ^ 2).natDegree ≤ 2 * n - 1 :=
        natDegree_mul_le.trans (by rw [natDegree_X, natDegree_pow]; omega)
      have ha2 : (a ^ 2).natDegree ≤ 2 * n - 1 := by rw [natDegree_pow]; omega
      have hb2 : (b ^ 2).natDegree ≤ 2 * n - 1 := by rw [natDegree_pow]; omega
      rw [hint_num, hint_den,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₀ hsupp₀ hn hXa2,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₁ hsupp₁ hn hXb2,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₀ hsupp₀ hn ha2,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₁ hsupp₁ hn hb2,
        mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
      · simp only [eval_mul, eval_X, eval_pow]
        have hw := oprlQuadratureWeight_pos hμ₀ hsupp₀ n k
        have hle := hξ₁_lt_ζ₁.le.trans (oprlSmallestZero_le_oprlZero hμ₀ hsupp₀ k)
        have h1 : ξ₁ * a.eval (oprlZero μ₀ n k) ^ 2 ≤
            oprlZero μ₀ n k * a.eval (oprlZero μ₀ n k) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        calc ξ₁ * (oprlQuadratureWeight μ₀ n k * a.eval (oprlZero μ₀ n k) ^ 2)
            = oprlQuadratureWeight μ₀ n k * (ξ₁ * a.eval (oprlZero μ₀ n k) ^ 2) := by ring
          _ ≤ oprlQuadratureWeight μ₀ n k *
                (oprlZero μ₀ n k * a.eval (oprlZero μ₀ n k) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hw.le
      · simp only [eval_mul, eval_X, eval_pow]
        have hw := oprlQuadratureWeight_pos hμ₁ hsupp₁ n k
        have hle : ξ₁ ≤ oprlZero μ₁ n k := by
          dsimp only [ξ₁]; exact oprlSmallestZero_le_oprlZero hμ₁ hsupp₁ k
        have h1 : ξ₁ * b.eval (oprlZero μ₁ n k) ^ 2 ≤
            oprlZero μ₁ n k * b.eval (oprlZero μ₁ n k) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        calc ξ₁ * (oprlQuadratureWeight μ₁ n k * b.eval (oprlZero μ₁ n k) ^ 2)
            = oprlQuadratureWeight μ₁ n k * (ξ₁ * b.eval (oprlZero μ₁ n k) ^ 2) := by ring
          _ ≤ oprlQuadratureWeight μ₁ n k *
                (oprlZero μ₁ n k * b.eval (oprlZero μ₁ n k) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hw.le
    · have hq_even := Nat.not_odd_iff_even.mp hq_odd
      obtain ⟨c, d, hq_rep, hc_deg, hd_deg⟩ := lukacs_even hq_even hq_nn
      obtain ⟨m, hm⟩ := hq_even
      have hc_d : c.natDegree ≤ n - 1 := by
        by_cases hc0 : c = 0
        · simp [hc0]
        · rw [natDegree_pow] at hc_deg; omega
      have hint_num : ∫ x, x * q.eval x ∂μ =
          ∫ x, (X * c ^ 2).eval x ∂μ + ∫ x, (X ^ 2 * d ^ 2).eval x ∂μ₁ := by
        have h1 : (fun x ↦ x * q.eval x) =
            fun x ↦ (X * c ^ 2).eval x + (1 - x) * (X ^ 2 * d ^ 2).eval x := by
          ext x; rw [hq_rep]
          simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_pow]; ring
        rw [h1, integral_add (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments _)
          ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments
            ((1 - X) * (X ^ 2 * d ^ 2))).congr (Filter.Eventually.of_forall fun x ↦ by simp)),
          ← hμ.integral_muMulOneSubX]
      have hint_den : ∫ x, q.eval x ∂μ =
          ∫ x, (c ^ 2).eval x ∂μ + ∫ x, (X * d ^ 2).eval x ∂μ₁ := by
        have h1 : (fun x ↦ q.eval x) =
            fun x ↦ (c ^ 2).eval x + (1 - x) * (X * d ^ 2).eval x := by
          ext x; rw [hq_rep]
          simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_pow]; ring
        rw [h1, integral_add (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments _)
          ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments
            ((1 - X) * (X * d ^ 2))).congr (Filter.Eventually.of_forall fun x ↦ by simp)),
          ← hμ.integral_muMulOneSubX]
      have hXc2 : (X * c ^ 2).natDegree ≤ 2 * n - 1 :=
        natDegree_mul_le.trans (by rw [natDegree_X, natDegree_pow]; omega)
      have hc2 : (c ^ 2).natDegree ≤ 2 * n - 1 := by rw [natDegree_pow]; omega
      have hX2d2 : (X ^ 2 * d ^ 2).natDegree ≤ 2 * n - 1 := by
        by_cases hd0 : d = 0
        · simp [hd0]
        · have hX1Xd : (X * (1 - X) * d ^ 2).natDegree = 2 + 2 * d.natDegree := by
            rw [natDegree_mul (mul_ne_zero X_ne_zero h1X_ne) (pow_ne_zero 2 hd0),
              natDegree_mul X_ne_zero h1X_ne, natDegree_X, h1X_deg, natDegree_pow]
          rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (pow_ne_zero 2 hd0),
            natDegree_X_pow, natDegree_pow]
          omega
      have hXd2 : (X * d ^ 2).natDegree ≤ 2 * n - 1 := by
        by_cases hd0 : d = 0
        · simp [hd0]
        · have hX1Xd : (X * (1 - X) * d ^ 2).natDegree = 2 + 2 * d.natDegree := by
            rw [natDegree_mul (mul_ne_zero X_ne_zero h1X_ne) (pow_ne_zero 2 hd0),
              natDegree_mul X_ne_zero h1X_ne, natDegree_X, h1X_deg, natDegree_pow]
          rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hd0), natDegree_X, natDegree_pow]
          omega
      rw [hint_num, hint_den,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ hsupp hn hXc2,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₁ hsupp₁ hn hX2d2,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ hsupp hn hc2,
        integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₁ hsupp₁ hn hXd2,
        mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
      · simp only [eval_mul, eval_X, eval_pow]
        have hw := oprlQuadratureWeight_pos hμ hsupp n k
        have hle := hξ₁_lt_x₁.le.trans (oprlSmallestZero_le_oprlZero hμ hsupp k)
        have h1 : ξ₁ * c.eval (oprlZero μ n k) ^ 2 ≤
            oprlZero μ n k * c.eval (oprlZero μ n k) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        calc ξ₁ * (oprlQuadratureWeight μ n k * c.eval (oprlZero μ n k) ^ 2)
            = oprlQuadratureWeight μ n k * (ξ₁ * c.eval (oprlZero μ n k) ^ 2) := by ring
          _ ≤ oprlQuadratureWeight μ n k *
                (oprlZero μ n k * c.eval (oprlZero μ n k) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hw.le
      · simp only [eval_mul, eval_X, eval_pow]
        have hw := oprlQuadratureWeight_pos hμ₁ hsupp₁ n k
        have hle : ξ₁ ≤ oprlZero μ₁ n k := by
          dsimp only [ξ₁]; exact oprlSmallestZero_le_oprlZero hμ₁ hsupp₁ k
        have h0 := (oprlZero_mem_Ioo hμ₁ hsupp₁ n k).1
        have h1 : ξ₁ * (oprlZero μ₁ n k * d.eval (oprlZero μ₁ n k) ^ 2) ≤
            oprlZero μ₁ n k * (oprlZero μ₁ n k * d.eval (oprlZero μ₁ n k) ^ 2) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg h0.le (sq_nonneg _))
        calc ξ₁ * (oprlQuadratureWeight μ₁ n k *
                (oprlZero μ₁ n k * d.eval (oprlZero μ₁ n k) ^ 2))
            = oprlQuadratureWeight μ₁ n k *
                (ξ₁ * (oprlZero μ₁ n k * d.eval (oprlZero μ₁ n k) ^ 2)) := by ring
          _ ≤ oprlQuadratureWeight μ₁ n k *
                (oprlZero μ₁ n k ^ 2 * d.eval (oprlZero μ₁ n k) ^ 2) := by
              have h2 := mul_le_mul_of_nonneg_left h1 hw.le
              have hsq : oprlZero μ₁ n k * (oprlZero μ₁ n k * d.eval (oprlZero μ₁ n k) ^ 2) =
                  oprlZero μ₁ n k ^ 2 * d.eval (oprlZero μ₁ n k) ^ 2 := by ring
              rwa [hsq] at h2
  have hval : polyBestSignRadius μ (2 * n) = ξ₁ := by
    refine le_antisymm ?_ ?_
    · dsimp only [ξ₁, μ₁]; rw [← unitIntervalRadius_polyExtremizerEven hμ hsupp hn]
      exact polyBestSignRadius_le (polyExtremizerEven_mem_polySignUncertaintyClass hμ hsupp hn)
        (polyExtremizerEven_ne_zero hμ hsupp hn)
    · rw [polyBestSignRadius_eq_sInf_mul_div hμ hsupp (by omega)]
      refine le_csInf ⟨_, ⟨X ^ (2 * n - 1), ⟨by rw [degree_X_pow],
        fun x hx ↦ by simp only [eval_pow, eval_X]; exact pow_nonneg hx.1 _⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, ⟨hq_deg, hq_nn⟩, rfl⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg
      have hq_ndeg : q.natDegree = (2 * n) - 1 := by
        rw [degree_eq_natDegree hq_ne] at hq_deg; exact WithBot.coe_inj.mp hq_deg
      exact (le_div_iff₀ (hμ.integral_eval_pos_of_nonneg hsupp hq_ne hq_nn)).mpr
        (hlower q hq_ndeg.le hq_nn)
  refine ⟨hval, polyExtremizerEven_mem_polySignUncertaintyClass hμ hsupp hn,
    polyExtremizerEven_ne_zero hμ hsupp hn, unitIntervalRadius_polyExtremizerEven hμ hsupp hn, ?_⟩
  intro p hp hp_ne hrad_p
  obtain ⟨s₀, hs₀_ne, hs₀_deg, hs₀_nn, hp_eq_mul, hint_zero⟩ :=
    eq_single_sign_change_of_extremizer hμ hsupp hp hp_ne
      (oprlSmallestZero_mem_Ioo hμ₁ hsupp₁ hn) hrad_p hlower
  by_cases hs₀_odd : Odd s₀.natDegree
  · obtain ⟨a, b, hs₀_rep, ha_deg, hb_deg⟩ := lukacs_odd hs₀_odd hs₀_nn
    have ha_d : a.natDegree ≤ n - 1 := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · rw [natDegree_mul X_ne_zero (pow_ne_zero 2 ha0), natDegree_X, natDegree_pow] at ha_deg
        omega
    have hb_d : b.natDegree ≤ n - 1 := by
      by_cases hb0 : b = 0
      · simp [hb0]
      · rw [natDegree_mul h1X_ne (pow_ne_zero 2 hb0), h1X_deg, natDegree_pow] at hb_deg
        omega
    have hint_split : ∫ x, ((X - C ξ₁) * s₀).eval x ∂μ =
        ∫ x, ((X - C ξ₁) * (X ^ 0 * a ^ 2)).eval x ∂μ₀ +
          ∫ x, ((X - C ξ₁) * (X ^ 0 * b ^ 2)).eval x ∂μ₁ := by
      have h1 : (fun x ↦ ((X - C ξ₁) * s₀).eval x) =
          fun x ↦ x * ((X - C ξ₁) * (X ^ 0 * a ^ 2)).eval x +
            (1 - x) * ((X - C ξ₁) * (X ^ 0 * b ^ 2)).eval x := by
        ext x; rw [hs₀_rep]
        simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_pow]; ring
      rw [h1, integral_add
        ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments
          (X * ((X - C ξ₁) * (X ^ 0 * a ^ 2)))).congr (Filter.Eventually.of_forall fun x ↦ by simp))
        ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments
          ((1 - X) * ((X - C ξ₁) * (X ^ 0 * b ^ 2)))).congr
            (Filter.Eventually.of_forall fun x ↦ by simp)),
        ← hμ.integral_muMulX, ← hμ.integral_muMulOneSubX]
    have ha_deg2 : ((X - C ξ₁) * (X ^ 0 * a ^ 2)).natDegree ≤ 2 * n - 1 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C, pow_zero, one_mul, natDegree_pow]; omega
    have hb_deg2 : ((X - C ξ₁) * (X ^ 0 * b ^ 2)).natDegree ≤ 2 * n - 1 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C, pow_zero, one_mul, natDegree_pow]; omega
    rw [hint_split,
      integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₀ hsupp₀ hn ha_deg2,
      integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₁ hsupp₁ hn hb_deg2]
      at hint_zero
    have hsumA_nn : 0 ≤ ∑ k : Fin n, oprlQuadratureWeight μ₀ n k *
        ((X - C ξ₁) * (X ^ 0 * a ^ 2)).eval (oprlZero μ₀ n k) :=
      Finset.sum_nonneg fun k _ ↦ by
        simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_nonneg (oprlQuadratureWeight_pos hμ₀ hsupp₀ n k).le (mul_nonneg
          (sub_nonneg.mpr (hξ₁_lt_ζ₁.le.trans (oprlSmallestZero_le_oprlZero hμ₀ hsupp₀ k)))
          (by positivity))
    have hsumB_nn : 0 ≤ ∑ k : Fin n, oprlQuadratureWeight μ₁ n k *
        ((X - C ξ₁) * (X ^ 0 * b ^ 2)).eval (oprlZero μ₁ n k) :=
      Finset.sum_nonneg fun k _ ↦ by
        simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_nonneg (oprlQuadratureWeight_pos hμ₁ hsupp₁ n k).le (mul_nonneg
          (sub_nonneg.mpr (oprlSmallestZero_le_oprlZero hμ₁ hsupp₁ k)) (by positivity))
    have ha_zero : a = 0 := eq_zero_of_natDegree_lt_of_vanish_oprlZero hμ₀ hsupp₀ (by omega) fun k ↦
      sum_quadrature_X_sub_C_mul_sq_eq_zero hμ₀ hsupp₀ hξ₁_lt_ζ₁.le (by linarith)
        (hξ₁_lt_ζ₁.trans_le (oprlSmallestZero_le_oprlZero hμ₀ hsupp₀ k))
    have hb_ne : b ≠ 0 := fun hb0 ↦ hs₀_ne (by rw [hs₀_rep, ha_zero, hb0]; simp)
    obtain ⟨c, hc_ne, hb_eq⟩ := eq_C_mul_quot_of_natDegree_le_of_vanish_oprlZero_pos hμ₁ hsupp₁ hn
      hb_ne hb_d fun k hk_pos ↦ sum_quadrature_X_sub_C_mul_sq_eq_zero hμ₁ hsupp₁ le_rfl
        (by linarith) (oprlSmallestZero_lt_oprlZero hμ₁ hsupp₁ hk_pos)
    obtain ⟨Q₁, _, _, hΨ₁, hE₁⟩ := polyExtremizerOdd_eq_mul_sq hμ₁ hsupp₁ hn
    have hquot_eq : oprlPsi μ₁ n /ₘ (X - C ξ₁) = Q₁ := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero ξ₁)
      rw [mul_divByMonic_eq_iff_isRoot.mpr (eval_oprlSmallestZero hμ₁ hsupp₁ hn), hΨ₁]
    refine ⟨c ^ 2, sq_pos_of_ne_zero hc_ne, ?_⟩
    rw [hp_eq_mul, hs₀_rep, ha_zero, hb_eq, hquot_eq, polyExtremizerEven_def, hE₁,
      Polynomial.smul_eq_C_mul]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, map_pow]
    ring
  · exfalso
    have hs₀_even := Nat.not_odd_iff_even.mp hs₀_odd
    obtain ⟨c, d, hs₀_rep, hc_deg, hd_deg⟩ := lukacs_even hs₀_even hs₀_nn
    obtain ⟨m, hm⟩ := hs₀_even
    have hc_d : c.natDegree ≤ n - 1 := by
      by_cases hc0 : c = 0
      · simp [hc0]
      · rw [natDegree_pow] at hc_deg; omega
    have hd_d : d.natDegree ≤ n - 2 := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · rw [natDegree_mul (mul_ne_zero X_ne_zero h1X_ne) (pow_ne_zero 2 hd0),
          natDegree_mul X_ne_zero h1X_ne, natDegree_X, h1X_deg, natDegree_pow] at hd_deg; omega
    have hint_split : ∫ x, ((X - C ξ₁) * s₀).eval x ∂μ =
        ∫ x, ((X - C ξ₁) * (X ^ 0 * c ^ 2)).eval x ∂μ +
          ∫ x, ((X - C ξ₁) * (X ^ 1 * d ^ 2)).eval x ∂μ₁ := by
      have h1 : (fun x ↦ ((X - C ξ₁) * s₀).eval x) =
          fun x ↦ ((X - C ξ₁) * (X ^ 0 * c ^ 2)).eval x +
            (1 - x) * ((X - C ξ₁) * (X ^ 1 * d ^ 2)).eval x := by
        ext x; rw [hs₀_rep]
        simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_pow]; ring
      rw [h1, integral_add (integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments _)
        ((integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments
          ((1 - X) * ((X - C ξ₁) * (X ^ 1 * d ^ 2)))).congr
            (Filter.Eventually.of_forall fun x ↦ by simp)),
        ← hμ.integral_muMulOneSubX]
    have hc_deg2 : ((X - C ξ₁) * (X ^ 0 * c ^ 2)).natDegree ≤ 2 * n - 1 := by
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hmul : ((X - C ξ₁) * (X ^ 0 * c ^ 2)).natDegree ≤
            1 + (0 + (c ^ 2).natDegree) := by
          refine natDegree_mul_le.trans ?_
          rw [natDegree_X_sub_C]
          exact Nat.add_le_add_left (natDegree_mul_le.trans (by simp)) _
        omega
    have hd_deg2 : ((X - C ξ₁) * (X ^ 1 * d ^ 2)).natDegree ≤ 2 * n - 1 := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hX1Xd : (X * (1 - X) * d ^ 2).natDegree = 2 + 2 * d.natDegree := by
          rw [natDegree_mul (mul_ne_zero X_ne_zero h1X_ne) (pow_ne_zero 2 hd0),
            natDegree_mul X_ne_zero h1X_ne, natDegree_X, h1X_deg, natDegree_pow]
        have hmul : ((X - C ξ₁) * (X ^ 1 * d ^ 2)).natDegree ≤
            1 + (1 + 2 * d.natDegree) := by
          refine natDegree_mul_le.trans ?_
          rw [natDegree_X_sub_C]
          refine Nat.add_le_add_left (natDegree_mul_le.trans ?_) _
          rw [pow_one, natDegree_X, natDegree_pow]
        omega
    rw [hint_split,
      integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ hsupp hn hc_deg2,
      integral_eq_sum_oprlQuadratureWeight_of_natDegree_le hμ₁ hsupp₁ hn hd_deg2]
      at hint_zero
    have hsumC_nn : 0 ≤ ∑ k : Fin n, oprlQuadratureWeight μ n k *
        ((X - C ξ₁) * (X ^ 0 * c ^ 2)).eval (oprlZero μ n k) :=
      Finset.sum_nonneg fun k _ ↦ by
        simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_nonneg (oprlQuadratureWeight_pos hμ hsupp n k).le (mul_nonneg
          (sub_nonneg.mpr (hξ₁_lt_x₁.le.trans (oprlSmallestZero_le_oprlZero hμ hsupp k)))
          (by positivity))
    have hsumD_nn : 0 ≤ ∑ k : Fin n, oprlQuadratureWeight μ₁ n k *
        ((X - C ξ₁) * (X ^ 1 * d ^ 2)).eval (oprlZero μ₁ n k) :=
      Finset.sum_nonneg fun k _ ↦ by
        simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_nonneg (oprlQuadratureWeight_pos hμ₁ hsupp₁ n k).le (mul_nonneg
          (sub_nonneg.mpr (oprlSmallestZero_le_oprlZero hμ₁ hsupp₁ k))
          (mul_nonneg (pow_nonneg (oprlZero_mem_Ioo hμ₁ hsupp₁ n k).1.le 1) (sq_nonneg _)))
    have hc_zero : c = 0 := eq_zero_of_natDegree_lt_of_vanish_oprlZero hμ hsupp (by omega) fun k ↦
      sum_quadrature_X_sub_C_mul_sq_eq_zero hμ hsupp hξ₁_lt_x₁.le (by linarith)
        (hξ₁_lt_x₁.trans_le (oprlSmallestZero_le_oprlZero hμ hsupp k))
    have hd_zero : d = 0 := by
      by_cases hn1 : n = 1
      · subst hn1
        have hd_const := Polynomial.eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)
        have hs₀_const : s₀ = C (d.coeff 0 ^ 2) * (X * (1 - X)) := by
          rw [hs₀_rep, hc_zero, hd_const]; simp; ring
        have hd_c_ne : d.coeff 0 ≠ 0 := fun h0 ↦ hs₀_ne (by rw [hs₀_const, h0]; simp)
        have hΨ1_eq : oprlPsi μ₁ 1 = X - C ξ₁ := by
          obtain ⟨Q₁, hQ₁_mon, hQ₁_deg, hΨ₁, _⟩ := polyExtremizerOdd_eq_mul_sq hμ₁ hsupp₁ le_rfl
          rw [hΨ₁, Polynomial.eq_one_of_monic_natDegree_zero hQ₁_mon (by omega), mul_one]
        have hdeg1 : (1 : ℝ[X]).degree < (1 : WithBot ℕ) := by
          rw [degree_one]; exact WithBot.coe_lt_coe.mpr zero_lt_one
        have horth' : ∫ x, (X - C ξ₁).eval x ∂μ₁ = 0 := by
          have h := oprlPsi_orthog hμ₁ hsupp₁ 1 hdeg1
          change polyInner μ₁ (oprlPsi μ₁ 1) 1 = 0 at h
          rw [hΨ1_eq, polyInner_def] at h
          simpa only [eval_one, mul_one] using h
        have hint_x_sub : ∫ x, ((X - C ξ₁) * X).eval x ∂μ₁ =
            polyInner μ₁ (oprlPsi μ₁ 1) (oprlPsi μ₁ 1) := by
          rw [hΨ1_eq, polyInner_def]
          have hdiff : (fun x ↦ ((X - C ξ₁) * X).eval x) =
              fun x ↦ ((X - C ξ₁) * (X - C ξ₁)).eval x + ξ₁ * (X - C ξ₁).eval x := by
            ext x; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
          have hsq_ev : (fun x ↦ (X - C ξ₁).eval x * (X - C ξ₁).eval x) =
              fun x ↦ ((X - C ξ₁) * (X - C ξ₁)).eval x := by
            ext x; simp only [eval_mul]
          rw [hdiff, hsq_ev, integral_add
            (integrable_eval_of_hasFiniteMoments hμ₁.hasFiniteMoments ((X - C ξ₁) * (X - C ξ₁)))
            ((integrable_eval_of_hasFiniteMoments hμ₁.hasFiniteMoments (X - C ξ₁)).const_mul ξ₁),
            integral_const_mul, horth', mul_zero, add_zero]
        have hint_pos : 0 < ∫ x, ((X - C ξ₁) * s₀).eval x ∂μ := by
          have h1 : (fun x ↦ ((X - C ξ₁) * s₀).eval x) =
              fun x ↦ (1 - x) * (d.coeff 0 ^ 2 * ((X - C ξ₁) * X).eval x) := by
            ext x; rw [hs₀_const]
            simp only [eval_mul, eval_sub, eval_one, eval_X, eval_C]; ring
          rw [h1, ← hμ.integral_muMulOneSubX, integral_const_mul, hint_x_sub]
          exact mul_pos (sq_pos_of_ne_zero hd_c_ne)
            (hμ₁.polyInner_self_pos hsupp₁ (oprlPsi_ne_zero μ₁ 1))
        have hp' := mem_polySignUncertaintyClass_iff_of_unitInterval.mp hp
        have hint_p : ∫ x, p.eval x ∂μ = ∫ x, ((X - C ξ₁) * s₀).eval x ∂μ := by
          rw [hp_eq_mul]
        linarith [hp'.2]
      · by_contra hd_ne
        have hsub : (Finset.univ.filter (fun k : Fin n ↦ 0 < k.1)).image (oprlZero μ₁ n) ⊆
            d.roots.toFinset := fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          exact Multiset.mem_toFinset.mpr ((mem_roots hd_ne).mpr
            (sum_quadrature_X_sub_C_mul_sq_eq_zero hμ₁ hsupp₁ le_rfl (by linarith)
              (oprlSmallestZero_lt_oprlZero hμ₁ hsupp₁ (Finset.mem_filter.mp hk).2)))
        have hcard1 : ((Finset.univ.filter (fun k : Fin n ↦ 0 < k.1)).image (oprlZero μ₁ n)).card =
            n - 1 := by
          rw [Finset.card_image_of_injective _ (strictMono_oprlZero hμ₁ hsupp₁ n).injective]
          have hcompl : Finset.univ.filter (fun k : Fin n ↦ 0 < k.1) =
              Finset.univ.erase ⟨0, hn⟩ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
              ne_eq, Fin.ext_iff]
            exact Nat.pos_iff_ne_zero
          rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
        have hle := (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le d.roots).trans (card_roots' d))
        omega
    exact hs₀_ne (by rw [hs₀_rep, hc_zero, hd_zero]; simp)

end Papers.arxiv_2606_02299
