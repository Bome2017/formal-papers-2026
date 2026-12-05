module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dragomir Grozev, Nikolai Nikolov, "A Note on the Converse Sendov Problem", arXiv:2608.30284
(2026-08-31), https://arxiv.org/abs/2608.30284. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2608_30284.EvenAndBoundary

/-!
# Converse Sendov Problem: Odd Degrees

Formalization of the odd-degree sharp converse Sendov bound
$O_n(r) = (1 + r)\sqrt{\frac{(n - 1)(1 - r)}{(n - 1) + (n + 1)r}}$, the extremal polynomial
$(z + 1)(z - e^{i\theta})^m(z - e^{-i\theta})^m$, its equality characterization, and the
odd-degree converse Sendov radius $R_n(r) = O_n(r)$ from Dragomir Grozev and Nikolai Nikolov,
*A Note on the Converse Sendov Problem* (`arXiv:2608.30284`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_30284`:

- **Odd-degree sharp bound and extremal polynomial**:
  - `infDist_rootSet_le_converseSendovOddBound`
  - `converseSendovOddExtremal_rootSet_subset`
  - `isRoot_derivative_converseSendovOddExtremal`
  - `infDist_converseSendovOddExtremal`
  - `infDist_rootSet_eq_converseSendovOddBound_iff`
- **Odd-degree converse Sendov radius**:
  - `converseSendovRadius_odd`

## Source correspondence

All references are to `Sendov_converse_problem.tex` (`arXiv:2608.30284`):
- Theorem 1, equation (2):
  `infDist_rootSet_le_converseSendovOddBound`, `converseSendovRadius_odd`.
- Odd-degree extremal polynomial and equality characterization (Section 1; Section 3):
  `converseSendovOddExtremal_rootSet_subset`,
  `isRoot_derivative_converseSendovOddExtremal`,
  `infDist_converseSendovOddExtremal`,
  `infDist_rootSet_eq_converseSendovOddBound_iff`.
- Fractional-inversion slope inequality (equation (7)), upper-half envelope bound, and
  extremal-sum bound (equation (8)) (Section 3):
  proved via the private helpers supporting
  `infDist_rootSet_le_converseSendovOddBound` and
  `infDist_rootSet_eq_converseSendovOddBound_iff`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2608_30284

private lemma monic_eq_prod_roots {p : ℂ[X]} (hp : p.Monic) :
    p = (p.roots.map fun z ↦ X - C z).prod := by
  have h := (IsAlgClosed.splits p).eq_prod_roots
  rwa [hp.leadingCoeff, C_1, one_mul] at h

private lemma norm_sub_ofReal_sq (x : ℂ) (a : ℝ) :
    ‖x - (a : ℂ)‖ ^ 2 = (x.re - a) ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

private lemma multiset_map_sum_le_sum {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith [h a (Multiset.mem_cons_self _ _), ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)]

private lemma multiset_map_sum_eq_iff_of_le {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) (hsum : (s.map f).sum = (s.map g).sum) :
    ∀ a ∈ s, f a = g a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons] at hsum ⊢
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := multiset_map_sum_le_sum t f g fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
    rintro b (rfl | hb)
    · linarith
    · exact ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)) (by linarith) b hb

private lemma multiset_map_affine_sum (s : Multiset ℝ) (c d : ℝ) :
    (s.map fun y ↦ c + d * y).sum = (s.card : ℝ) * c + d * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

private lemma multiset_sum_nonneg (s : Multiset ℝ) (hs : ∀ y ∈ s, 0 ≤ y) : 0 ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.sum_cons]
    linarith [hs a (Multiset.mem_cons_self _ _), ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]

private lemma multiset_sum_le_card_mul (s : Multiset ℝ) (R : ℝ) (hs : ∀ y ∈ s, y ≤ R) :
    s.sum ≤ (s.card : ℝ) * R := by
  simpa [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using
    multiset_map_sum_le_sum s (fun y : ℝ ↦ y) (fun _ : ℝ ↦ R) hs

private lemma multiset_eq_const_of_le_of_sum_eq (s : Multiset ℝ) (R : ℝ) (hs : ∀ y ∈ s, y ≤ R)
    (hsum : s.sum = (s.card : ℝ) * R) : ∀ y ∈ s, y = R :=
  multiset_map_sum_eq_iff_of_le s (fun y ↦ y) (fun _ ↦ R) hs (by
    simpa [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using hsum)

private lemma multiset_filter_card_le_of_imp {α : Type*} (s : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a → q a) :
    (s.filter p).card ≤ (s.filter q).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    by_cases hp : p a
    · simp only [Multiset.filter_cons_of_pos _ hp, Multiset.filter_cons_of_pos _ (h a hp),
        Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg _ hp]
      by_cases hq : q a
      · rw [Multiset.filter_cons_of_pos _ hq, Multiset.card_cons]; omega
      · rw [Multiset.filter_cons_of_neg _ hq]; exact ih

private lemma sum_inv_sub_eq_zero_of_isRoot_derivative {p : ℂ[X]} (hp : p.Monic) {w : ℂ}
    (hpw : p.eval w ≠ 0) (hw : p.derivative.IsRoot w) :
    (p.roots.map fun z ↦ (z - w)⁻¹).sum = 0 := by
  have hinv := (isRoot_derivative_iff_sum_inv_eq_zero hp hpw).mp hw
  have hcongr : p.roots.map (fun z ↦ (w - z)⁻¹) = p.roots.map (fun z ↦ -(z - w)⁻¹) :=
    Multiset.map_congr rfl fun z _ ↦ by rw [← neg_sub z w, inv_neg]
  rw [hcongr, Multiset.sum_map_neg, neg_eq_zero] at hinv
  exact hinv

/-! ### Odd-Degree Extremal Polynomial Properties -/

private lemma norm_exp_I_mul_real (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ)‖ = 1 ∧ ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
  rw [mul_comm Complex.I (θ : ℂ), show -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) by
    push_cast; ring]
  exact ⟨Complex.norm_exp_ofReal_mul_I θ, Complex.norm_exp_ofReal_mul_I (-θ)⟩

private lemma exp_I_mul_real_eq (θ : ℝ) :
    Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I ∧
      Complex.exp (-Complex.I * θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have h1 : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.sin θ * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I (θ : ℂ)
  have h2 : Complex.exp (-Complex.I * θ) = Complex.cos θ - Complex.sin θ * Complex.I := by
    simpa [mul_comm, Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg] using
      Complex.exp_mul_I ((-θ : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1 h2
  exact ⟨h1, h2⟩

private lemma norm_sq_exp_mul_I_sub_real (r θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - (r : ℂ)‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 ∧
      ‖Complex.exp (-Complex.I * θ) - (r : ℂ)‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
  obtain ⟨hpos, hneg⟩ := exp_I_mul_real_eq θ
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  constructor
  · rw [hpos, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, mul_one, add_zero]
    nlinarith [htrig]
  · rw [hneg, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, add_zero]
    nlinarith [htrig]

private lemma converseSendovOddBound_odd_sq {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    converseSendovOddBound (2 * m + 1) r ^ 2 =
      (1 + r) ^ 2 * ((m : ℝ) * (1 - r) / ((m : ℝ) + ((m : ℝ) + 1) * r)) := by
  have hnum : (((2 * m + 1 : ℕ) : ℝ) - 1) * (1 - r) = 2 * ((m : ℝ) * (1 - r)) := by
    push_cast; ring
  have hden2 : (((2 * m + 1 : ℕ) : ℝ) - 1) + (((2 * m + 1 : ℕ) : ℝ) + 1) * r =
      2 * ((m : ℝ) + ((m : ℝ) + 1) * r) := by push_cast; ring
  rw [converseSendovOddBound_sq (by omega) hr0 hr1, hnum, hden2, mul_div_mul_left _ _ two_ne_zero]

private lemma one_sub_two_mul_cos_add_sq_eq {m : ℕ} (hm : 1 ≤ m) {r θ : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hcos : Real.cos θ = converseSendovOddCos m r) :
    1 - 2 * r * Real.cos θ + r ^ 2 = converseSendovOddBound (2 * m + 1) r ^ 2 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) + ((m : ℝ) + 1) * r := by positivity
  rw [hcos, converseSendovOddCos_def, converseSendovOddBound_odd_sq hm hr0.le hr1.le]
  field_simp [hden.ne']; ring

private lemma converseSendovOddBound_lt_one_add {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : converseSendovOddBound (2 * m + 1) r < 1 + r := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) + ((m : ℝ) + 1) * r := by positivity
  have hfrac : (m : ℝ) * (1 - r) / ((m : ℝ) + ((m : ℝ) + 1) * r) < 1 := by
    rw [div_lt_one hden]; nlinarith only [hm', hr0]
  have hsq : converseSendovOddBound (2 * m + 1) r ^ 2 < (1 + r) ^ 2 := by
    rw [converseSendovOddBound_odd_sq hm hr0.le hr1.le]
    exact mul_lt_of_lt_one_right (by positivity) hfrac
  nlinarith only [hsq, converseSendovOddBound_nonneg (2 * m + 1) hr0.le, hr0]

/-- Every zero of `converseSendovOddExtremal m θ` lies in the closed unit disk. -/
theorem converseSendovOddExtremal_rootSet_subset (m : ℕ) (θ : ℝ) :
    (converseSendovOddExtremal m θ).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨hpos, hneg⟩ := norm_exp_I_mul_real θ
  intro z hz
  have hz_roots := (mem_roots_iff_mem_rootSet (monic_converseSendovOddExtremal m θ).ne_zero).mpr hz
  rw [roots_converseSendovOddExtremal, Multiset.mem_add, Multiset.mem_add,
    Multiset.mem_singleton] at hz_roots
  rcases hz_roots with (rfl | hz1) | hz2
  · simp [Metric.mem_closedBall]
  · obtain ⟨_, hmem⟩ := Multiset.mem_nsmul.mp hz1
    rw [Multiset.mem_singleton.mp hmem, Metric.mem_closedBall, dist_zero_right]; exact hpos.le
  · obtain ⟨_, hmem⟩ := Multiset.mem_nsmul.mp hz2
    rw [Multiset.mem_singleton.mp hmem, Metric.mem_closedBall, dist_zero_right]; exact hneg.le

/-- For `1 ≤ m`, `0 < r < 1`, and `Real.cos θ = converseSendovOddCos m r`, `(r : ℂ)` is a
critical point of `converseSendovOddExtremal m θ`. -/
theorem isRoot_derivative_converseSendovOddExtremal {m : ℕ} (hm : 1 ≤ m) {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hcos : Real.cos θ = converseSendovOddCos m r) :
    (converseSendovOddExtremal m θ).derivative.IsRoot (r : ℂ) := by
  have hp := monic_converseSendovOddExtremal m θ
  have heval : (converseSendovOddExtremal m θ).eval (r : ℂ) ≠ 0 := fun hev ↦ by
    have hr_roots := (mem_roots hp.ne_zero).mpr hev
    obtain ⟨hpos, hneg⟩ := norm_exp_I_mul_real θ
    have hr_norm : ‖(r : ℂ)‖ = 1 := by
      rw [roots_converseSendovOddExtremal, Multiset.mem_add, Multiset.mem_add,
        Multiset.mem_singleton] at hr_roots
      rcases hr_roots with (h | h) | h
      · simp [h]
      · obtain ⟨_, hmem⟩ := Multiset.mem_nsmul.mp h; rwa [Multiset.mem_singleton.mp hmem]
      · obtain ⟨_, hmem⟩ := Multiset.mem_nsmul.mp h; rwa [Multiset.mem_singleton.mp hmem]
    have : r = 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr_norm
    linarith
  rw [isRoot_derivative_iff_sum_inv_eq_zero hp heval]
  have hcongr :
      (converseSendovOddExtremal m θ).roots.map (fun z ↦ ((r : ℂ) - z)⁻¹) =
        (converseSendovOddExtremal m θ).roots.map (fun z ↦ -(z - (r : ℂ))⁻¹) :=
    Multiset.map_congr rfl fun z _ ↦ by rw [← neg_sub z (r : ℂ), inv_neg]
  rw [hcongr, Multiset.sum_map_neg, neg_eq_zero, roots_converseSendovOddExtremal,
    Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
    Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul, nsmul_eq_mul,
    add_assoc, ← mul_add]
  set u₁ : ℂ := Complex.exp (Complex.I * θ)
  set u₂ : ℂ := Complex.exp (-Complex.I * θ)
  have hd0_pos := converseSendovOddBound_pos (n := 2 * m + 1) (by omega) hr0.le hr1
  have hsq_eq := one_sub_two_mul_cos_add_sq_eq hm hr0 hr1 hcos
  obtain ⟨hn1, hn2⟩ := norm_sq_exp_mul_I_sub_real r θ
  have hu₁ : u₁ - (r : ℂ) ≠ 0 := fun h ↦ by
    nlinarith only [show ‖u₁ - (r : ℂ)‖ ^ 2 = 0 by simp [h], hn1, hsq_eq, hd0_pos]
  have hu₂ : u₂ - (r : ℂ) ≠ 0 := fun h ↦ by
    nlinarith only [show ‖u₂ - (r : ℂ)‖ ^ 2 = 0 by simp [h], hn2, hsq_eq, hd0_pos]
  obtain ⟨hpos_e, hneg_e⟩ := exp_I_mul_real_eq θ
  have hsum_u : u₁ + u₂ = 2 * (Real.cos θ : ℂ) := by dsimp [u₁, u₂]; rw [hpos_e, hneg_e]; ring
  have hprod_u : u₁ * u₂ = 1 := by simp only [u₁, u₂, ← Complex.exp_add]; simp
  have hpair : (u₁ - (r : ℂ))⁻¹ + (u₂ - (r : ℂ))⁻¹ =
      ((2 * Real.cos θ - 2 * r : ℝ) : ℂ) / ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by
    rw [inv_add_inv hu₁ hu₂, show (u₁ - (r : ℂ)) * (u₂ - (r : ℂ)) =
      ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) by
        calc _ = u₁ * u₂ - (r : ℂ) * (u₁ + u₂) + (r : ℂ) ^ 2 := by ring
          _ = _ := by rw [hprod_u, hsum_u]; push_cast; ring]
    congr 1
    calc (u₁ - (r : ℂ)) + (u₂ - (r : ℂ)) = (u₁ + u₂) - 2 * (r : ℂ) := by ring
      _ = _ := by rw [hsum_u]; push_cast; ring
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden1 : 0 < (m : ℝ) + ((m : ℝ) + 1) * r := by positivity
  have hcos_num : 2 * Real.cos θ - 2 * r = (1 - r ^ 2) / ((m : ℝ) + ((m : ℝ) + 1) * r) := by
    rw [hcos, converseSendovOddCos_def]; field_simp [hden1.ne']; ring
  have hcos_den : 1 - 2 * r * Real.cos θ + r ^ 2 =
      (m : ℝ) * (1 - r ^ 2) * (1 + r) / ((m : ℝ) + ((m : ℝ) + 1) * r) := by
    rw [hcos, converseSendovOddCos_def]; field_simp [hden1.ne']; ring
  have hreal : -(1 + r)⁻¹ + (m : ℝ) * ((2 * Real.cos θ - 2 * r) /
      (1 - 2 * r * Real.cos θ + r ^ 2)) = 0 := by
    rw [hcos_num, hcos_den]
    field_simp [(show (m : ℝ) ≠ 0 by positivity), (show 1 - r ^ 2 ≠ 0 by nlinarith),
      (show 1 + r ≠ 0 by linarith), hden1.ne']
    ring
  rw [hpair, show (-1 : ℂ) - (r : ℂ) = -((1 + r : ℝ) : ℂ) by push_cast; ring, inv_neg]
  have hcast :
      -((1 + r : ℝ) : ℂ)⁻¹ + (m : ℂ) * (((2 * Real.cos θ - 2 * r : ℝ) : ℂ) /
        ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ)) =
        ((-(1 + r)⁻¹ + (m : ℝ) * ((2 * Real.cos θ - 2 * r) /
          (1 - 2 * r * Real.cos θ + r ^ 2)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, hreal, Complex.ofReal_zero]

/-- For `1 ≤ m`, `0 < r < 1`, and `Real.cos θ = converseSendovOddCos m r`, the distance from
`(r : ℂ)` to the zero set of `converseSendovOddExtremal m θ` equals
`converseSendovOddBound (2 * m + 1) r`. -/
theorem infDist_converseSendovOddExtremal {m : ℕ} (hm : 1 ≤ m) {r θ : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hcos : Real.cos θ = converseSendovOddCos m r) :
    Metric.infDist (r : ℂ) ((converseSendovOddExtremal m θ).rootSet ℂ) =
      converseSendovOddBound (2 * m + 1) r := by
  have hm0 : m ≠ 0 := by omega
  have hp := monic_converseSendovOddExtremal m θ
  have hdeg_pos : 0 < (converseSendovOddExtremal m θ).natDegree := by
    rw [natDegree_converseSendovOddExtremal]; omega
  set d₀ : ℝ := converseSendovOddBound (2 * m + 1) r
  have hd0_nonneg : 0 ≤ d₀ := converseSendovOddBound_nonneg (2 * m + 1) hr0.le
  have hsq_eq := one_sub_two_mul_cos_add_sq_eq hm hr0 hr1 hcos
  obtain ⟨hn1, hn2⟩ := norm_sq_exp_mul_I_sub_real r θ
  have hnorm1 : ‖Complex.exp (Complex.I * θ) - (r : ℂ)‖ = d₀ := by
    nlinarith only [hn1, hsq_eq, hd0_nonneg, norm_nonneg (Complex.exp (Complex.I * θ) - (r : ℂ))]
  have hnorm2 : ‖Complex.exp (-Complex.I * θ) - (r : ℂ)‖ = d₀ := by
    nlinarith only [hn2, hsq_eq, hd0_nonneg, norm_nonneg (Complex.exp (-Complex.I * θ) - (r : ℂ))]
  have hnorm_neg1 : ‖(-1 : ℂ) - (r : ℂ)‖ = 1 + r := by
    rw [show (-1 : ℂ) - (r : ℂ) = -((1 + r : ℝ) : ℂ) by push_cast; ring, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hge : d₀ ≤ Metric.infDist (r : ℂ) ((converseSendovOddExtremal m θ).rootSet ℂ) := by
    refine (le_infDist_rootSet_iff hdeg_pos).mpr fun z hz ↦ ?_
    rw [roots_converseSendovOddExtremal, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_singleton] at hz
    rcases hz with (rfl | hz1) | hz2
    · rw [hnorm_neg1]; exact (converseSendovOddBound_lt_one_add hm hr0 hr1).le
    · obtain ⟨_, hmem⟩ := Multiset.mem_nsmul.mp hz1; rw [Multiset.mem_singleton.mp hmem, hnorm1]
    · obtain ⟨_, hmem⟩ := Multiset.mem_nsmul.mp hz2; rw [Multiset.mem_singleton.mp hmem, hnorm2]
  have hmem_exp : Complex.exp (Complex.I * θ) ∈ (converseSendovOddExtremal m θ).roots := by
    rw [roots_converseSendovOddExtremal, Multiset.mem_add, Multiset.mem_add]
    exact Or.inl (Or.inr ((Multiset.mem_nsmul_of_ne_zero hm0).mpr (Multiset.mem_singleton_self _)))
  exact le_antisymm
    ((infDist_rootSet_le_norm_sub_of_mem_roots hp.ne_zero hmem_exp).trans_eq hnorm1) hge

/-! ### Upper-Half Envelope and Chord/Circle Geometry -/

private noncomputable def oddCap (a b R lam y : ℝ) : ℝ :=
  min (a - b + lam * y) (Real.sqrt (R ^ 2 - y ^ 2))

private lemma oddCap_le_line (a b R lam y : ℝ) : oddCap a b R lam y ≤ a - b + lam * y :=
  min_le_left _ _

private lemma oddCap_le_sqrt (a b R lam y : ℝ) : oddCap a b R lam y ≤ Real.sqrt (R ^ 2 - y ^ 2) :=
  min_le_right _ _

private lemma oddCap_eq_line {a b R α β lam y : ℝ} (hβ : 0 < β)
    (hlam_pt : a - b + lam * β = α) (hcirc : α ^ 2 + β ^ 2 = R ^ 2) (habR : (a - b) ^ 2 < R ^ 2)
    (hy0 : 0 ≤ y) (hyβ : y ≤ β) : oddCap a b R lam y = a - b + lam * y := by
  refine min_eq_left ?_
  by_cases hneg : a - b + lam * y ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  set s : ℝ := y / β
  have hs0 : 0 ≤ s := div_nonneg hy0 hβ.le
  have hs1 : s ≤ 1 := (div_le_one hβ).mpr hyβ
  have hys : y = s * β := (div_mul_cancel₀ y hβ.ne').symm
  have hline_s : a - b + lam * y = (1 - s) * (a - b) + s * α := by
    rw [show lam * y = s * (lam * β) by rw [hys]; ring, show lam * β = α - (a - b) by linarith]
    ring
  have hconv : ((1 - s) * (a - b) + s * α) ^ 2 + (s * β) ^ 2 =
      (1 - s) * (a - b) ^ 2 + s * (α ^ 2 + β ^ 2) -
        s * (1 - s) * ((a - b - α) ^ 2 + β ^ 2) := by
    ring
  have hrem : 0 ≤ s * (1 - s) * ((a - b - α) ^ 2 + β ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left habR.le (sub_nonneg.mpr hs1)
  have hbound : (a - b + lam * y) ^ 2 + y ^ 2 ≤ R ^ 2 := by
    rw [hline_s, hys, hconv, hcirc]
    linarith
  linarith

private lemma oddCap_lt_line {a b R α β lam y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (hlam_pt : a - b + lam * β = α) (hcirc : α ^ 2 + β ^ 2 = R ^ 2) (hyβ : β < y) :
    oddCap a b R lam y < a - b + lam * y := by
  have hpos : 0 < a - b + lam * y := by
    rw [show a - b + lam * y = α + lam * (y - β) by linarith]
    linarith [mul_pos hlam (sub_pos.mpr hyβ)]
  have hdiff : (a - b + lam * y) ^ 2 + y ^ 2 - R ^ 2 =
      (y - β) * (y + β + 2 * α * lam + lam ^ 2 * (y - β)) := by
    rw [← hcirc, show a - b = α - lam * β by linarith]; ring
  have hfac : 0 < y + β + 2 * α * lam + lam ^ 2 * (y - β) := by
    linarith [mul_pos (mul_pos two_pos hα) hlam, mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hyβ.le)]
  exact (oddCap_le_sqrt a b R lam y).trans_lt
    ((Real.sqrt_lt' hpos).mpr (by linarith [mul_pos (sub_pos.mpr hyβ) hfac]))

private lemma oddCap_le_alpha {a b R α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (hlam_pt : a - b + lam * β = α) (hcirc : α ^ 2 + β ^ 2 = R ^ 2) (y : ℝ) :
    oddCap a b R lam y ≤ α := by
  by_cases hy : y ≤ β
  · calc oddCap a b R lam y ≤ a - b + lam * y := oddCap_le_line a b R lam y
      _ ≤ a - b + lam * β := by linarith [mul_le_mul_of_nonneg_left hy hlam.le]
      _ = α := hlam_pt
  · have hyβ : β < y := lt_of_not_ge hy
    exact (oddCap_le_sqrt a b R lam y).trans
      (Real.sqrt_le_iff.mpr ⟨hα.le, by nlinarith only [hyβ, hβ, hcirc]⟩)

private lemma eq_beta_of_oddCap_eq_alpha {a b R α β lam y : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α) (hcirc : α ^ 2 + β ^ 2 = R ^ 2)
    (heq : oddCap a b R lam y = α) : y = β := by
  have hle1 : α ≤ a - b + lam * y := heq ▸ oddCap_le_line a b R lam y
  have hle2 : α ≤ Real.sqrt (R ^ 2 - y ^ 2) := heq ▸ oddCap_le_sqrt a b R lam y
  have hβy : β ≤ y := (mul_le_mul_iff_right₀ hlam).mp (by linarith)
  have hnn : 0 ≤ R ^ 2 - y ^ 2 := by
    by_contra! hneg; rw [Real.sqrt_eq_zero'.mpr hneg.le] at hle2; linarith
  have hsq : α ^ 2 ≤ R ^ 2 - y ^ 2 := by nlinarith only [hle2, hα, Real.sq_sqrt hnn]
  exact le_antisymm (by nlinarith only [hsq, hcirc, hβy, hβ]) hβy

private lemma chord_disk_neg {a b α β y : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2) (hbaα : 0 < b + α - a) (hy0 : 0 < y) (hyβ : y < β) :
    (a - b + (α + b - a) / β * y - a) ^ 2 + y ^ 2 < b ^ 2 := by
  set s : ℝ := y / β
  have hs0 : 0 < s := div_pos hy0 hβ
  have hs1 : s < 1 := (div_lt_one hβ).mpr hyβ
  have hy_s : y = s * β := (div_mul_cancel₀ y hβ.ne').symm
  have hu_s : a - b + (α + b - a) / β * y - a = -b + s * (α + b - a) := by
    rw [hy_s]; field_simp [hβ.ne']; ring
  have hid : (-b + s * (α + b - a)) ^ 2 + (s * β) ^ 2 - b ^ 2 =
      s ^ 2 * ((α - a) ^ 2 + β ^ 2 - b ^ 2) -
        2 * s * (1 - s) * b * (b + α - a) := by ring
  have hpos : 0 < 2 * s * (1 - s) * b * (b + α - a) :=
    mul_pos (mul_pos (mul_pos (mul_pos two_pos hs0) (sub_pos.mpr hs1)) hb) hbaα
  rw [hu_s, hy_s]
  have h1 : (-b + s * (α + b - a)) ^ 2 + (s * β) ^ 2 - b ^ 2 =
      -(2 * s * (1 - s) * b * (b + α - a)) := by rw [hid, hcirc2]; ring
  linarith

private lemma re_le_oddCap_of_mem_X {a b R α β lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hβ : 0 < β) (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α)
    (hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2) (hbaα : 0 < b + α - a)
    (halpha_eq : (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = α) {x : ℂ} (hxR : ‖x‖ ≤ R)
    (hxb : b ≤ ‖x - (a : ℂ)‖) :
    |x.im| ≤ R ∧ x.re ≤ oddCap a b R lam |x.im| := by
  have hx_sq : x.re ^ 2 + x.im ^ 2 ≤ R ^ 2 := by
    have hnorm : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith only [hxR, hR, norm_nonneg x, hnorm]
  have himR : |x.im| ≤ R := by
    have him_sq : |x.im| ^ 2 ≤ R ^ 2 := by rw [sq_abs]; nlinarith only [hx_sq, sq_nonneg x.re]
    nlinarith only [him_sq, abs_nonneg x.im, hR]
  have hre_sqrt : x.re ≤ Real.sqrt (R ^ 2 - |x.im| ^ 2) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hre_le_alpha : x.re ≤ α := by
    simpa [halpha_eq] using re_le_of_norm_le_and_norm_sub_ge ha hb hR hxR hxb
  have hre_line : x.re ≤ a - b + lam * |x.im| := by
    by_cases hyβ : β ≤ |x.im|
    · calc x.re ≤ α := hre_le_alpha
        _ = a - b + lam * β := hlam_pt.symm
        _ ≤ a - b + lam * |x.im| := by linarith [mul_le_mul_of_nonneg_left hyβ hlam.le]
    have hyβ' : |x.im| < β := lt_of_not_ge hyβ
    by_contra! hgt
    set y : ℝ := |x.im|
    have hxb_sq : b ^ 2 ≤ (x.re - a) ^ 2 + y ^ 2 := by
      rw [sq_abs, ← norm_sub_ofReal_sq]; nlinarith only [hxb, hb, norm_nonneg (x - (a : ℂ))]
    by_cases hy0 : y = 0
    · have hα_lt : (α - a) ^ 2 < b ^ 2 := by nlinarith only [hcirc2, hβ]
      have hα_sub : α - a < b := by nlinarith only [hα_lt, hb]
      have hxa1 : -b < x.re - a := by simp only [hy0, mul_zero, add_zero] at hgt; linarith
      have : (x.re - a) ^ 2 < b ^ 2 := by nlinarith only [hxa1, show x.re - a < b by linarith]
      rw [hy0] at hxb_sq; linarith
    · have hy_pos : 0 < y := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy0)
      have hlam_eq : lam = (α + b - a) / β := by field_simp [hβ.ne']; linarith
      have hu0_lt : (a - b + lam * y - a) ^ 2 + y ^ 2 < b ^ 2 := by
        rw [hlam_eq]; exact chord_disk_neg hb hβ hcirc2 hbaα hy_pos hyβ'
      have hα_lt : (α - a) ^ 2 + y ^ 2 < b ^ 2 := by
        have hy2 : y ^ 2 < β ^ 2 := by nlinarith only [hy_pos, hyβ']
        linarith [hcirc2]
      by_cases hxa : 0 ≤ x.re - a
      · linarith [show (x.re - a) ^ 2 ≤ (α - a) ^ 2 by nlinarith only [hxa, hre_le_alpha]]
      · linarith [show (x.re - a) ^ 2 < (a - b + lam * y - a) ^ 2 by nlinarith only [hxa, hgt]]
  exact ⟨himR, le_min hre_line hre_sqrt⟩

private lemma eq_extremal_of_re_eq_line {a b α β lam : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hlam_pt : a - b + lam * β = α) (hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2)
    (hbaα : 0 < b + α - a) {x : ℂ} (hxb : b ≤ ‖x - (a : ℂ)‖)
    (hyβ : |x.im| ≤ β) (hxeq : x.re = a - b + lam * |x.im|) :
    (|x.im| = 0 ∧ x.re = a - b) ∨ (|x.im| = β ∧ x.re = α) := by
  set y : ℝ := |x.im|
  by_cases hy0 : y = 0
  · exact Or.inl ⟨hy0, by simpa [y, hy0] using hxeq⟩
  · by_cases hy_eq : y = β
    · exact Or.inr ⟨hy_eq, by rw [hxeq, hy_eq, hlam_pt]⟩
    · exfalso
      have hy_pos : 0 < y := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy0)
      have hlam_eq : lam = (α + b - a) / β := by field_simp [hβ.ne']; linarith
      have hxb_sq : b ^ 2 ≤ (x.re - a) ^ 2 + y ^ 2 := by
        rw [sq_abs, ← norm_sub_ofReal_sq]; nlinarith only [hxb, hb, norm_nonneg (x - (a : ℂ))]
      have hlt : (x.re - a) ^ 2 + y ^ 2 < b ^ 2 := by
        rw [hxeq, hlam_eq]; exact chord_disk_neg hb hβ hcirc2 hbaα hy_pos (lt_of_le_of_ne hyβ hy_eq)
      linarith

private lemma oddCap_sum_le {a b R α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α) (hcirc : α ^ 2 + β ^ 2 = R ^ 2)
    (habR : (a - b) ^ 2 < R ^ 2) (s : Multiset ℝ) (hs : ∀ y ∈ s, 0 ≤ y ∧ y ≤ R)
    (hcard : s.card ≠ 0) :
    (s.map (oddCap a b R lam)).sum ≤ (s.card : ℝ) * oddCap a b R lam (s.sum / (s.card : ℝ)) := by
  set k : ℝ := (s.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  set yBar : ℝ := s.sum / k
  have hyBar0 : 0 ≤ yBar := div_nonneg (multiset_sum_nonneg s fun y hy ↦ (hs y hy).1) hk_pos.le
  have hyBarR : yBar ≤ R := (div_le_iff₀ hk_pos).mpr
    (by simpa [mul_comm] using multiset_sum_le_card_mul s R fun y hy ↦ (hs y hy).2)
  by_cases hyBarβ : yBar ≤ β
  · rw [oddCap_eq_line hβ hlam_pt hcirc habR hyBar0 hyBarβ]
    have hle := multiset_map_sum_le_sum s (oddCap a b R lam) (fun y ↦ a - b + lam * y)
      fun y _ ↦ oddCap_le_line a b R lam y
    have hlin : (s.map fun y ↦ a - b + lam * y).sum = k * (a - b + lam * yBar) := by
      rw [multiset_map_affine_sum]; simp only [yBar]; field_simp [hk_pos.ne']; ring
    linarith
  · have hyBar_gt : β < yBar := lt_of_not_ge hyBarβ
    have hlt_line := oddCap_lt_line hα hβ hlam hlam_pt hcirc hyBar_gt
    have hcap_yBar : oddCap a b R lam yBar = Real.sqrt (R ^ 2 - yBar ^ 2) := by
      refine min_eq_right ?_; by_contra! hgt
      linarith [show oddCap a b R lam yBar = a - b + lam * yBar from min_eq_left hgt.le]
    rw [hcap_yBar]
    by_cases hyBar_eq : yBar = R
    · have hsum_eq : s.sum = k * R := by
        rw [← hyBar_eq]; exact mul_comm k yBar ▸ (div_mul_cancel₀ s.sum hk_pos.ne').symm
      have hy_eq := multiset_eq_const_of_le_of_sum_eq s R (fun y hy ↦ (hs y hy).2) hsum_eq
      have hmap_eq : s.map (oddCap a b R lam) = s.map fun _ ↦ oddCap a b R lam R :=
        Multiset.map_congr rfl fun y hy ↦ by rw [hy_eq y hy]
      have hcap_R : oddCap a b R lam R = Real.sqrt (R ^ 2 - R ^ 2) := by rwa [hyBar_eq] at hcap_yBar
      rw [hmap_eq, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcap_R, hyBar_eq]
    · have hrad_pos : 0 < R ^ 2 - yBar ^ 2 := by
        nlinarith only [hyBar0, lt_of_le_of_ne hyBarR hyBar_eq]
      set uBar : ℝ := Real.sqrt (R ^ 2 - yBar ^ 2)
      have huBar_pos : 0 < uBar := Real.sqrt_pos.mpr hrad_pos
      have huBar_sq : uBar ^ 2 + yBar ^ 2 = R ^ 2 := by rw [Real.sq_sqrt hrad_pos.le]; ring
      have htan : ∀ y ∈ s, oddCap a b R lam y ≤ R ^ 2 / uBar + (-yBar / uBar) * y := by
        intro y hy
        obtain ⟨hy0, hyR⟩ := hs y hy
        have hid : (uBar * Real.sqrt (R ^ 2 - y ^ 2) + yBar * y) ^ 2 +
            (uBar * y - yBar * Real.sqrt (R ^ 2 - y ^ 2)) ^ 2 = (R ^ 2) ^ 2 := by
          have h1 : Real.sqrt (R ^ 2 - y ^ 2) ^ 2 = R ^ 2 - y ^ 2 :=
            Real.sq_sqrt (by nlinarith only [hy0, hyR])
          nlinarith only [huBar_sq, h1]
        have hsqrt_le : uBar * Real.sqrt (R ^ 2 - y ^ 2) + yBar * y ≤ R ^ 2 := by
          have hsq : (uBar * Real.sqrt (R ^ 2 - y ^ 2) + yBar * y) ^ 2 ≤ (R ^ 2) ^ 2 := by
            nlinarith only [hid, sq_nonneg (uBar * y - yBar * Real.sqrt (R ^ 2 - y ^ 2))]
          nlinarith only [hsq, sq_nonneg R]
        refine (oddCap_le_sqrt _ _ _ _ _).trans ?_
        rw [← sub_le_iff_le_add]
        calc Real.sqrt (R ^ 2 - y ^ 2) - (-yBar / uBar) * y
              = (uBar * Real.sqrt (R ^ 2 - y ^ 2) + yBar * y) / uBar := by
                  field_simp [huBar_pos.ne']; ring
          _ ≤ R ^ 2 / uBar := div_le_div_of_nonneg_right hsqrt_le huBar_pos.le
      have hsum_tan := multiset_map_sum_le_sum s (oddCap a b R lam) _ htan
      rw [multiset_map_affine_sum] at hsum_tan
      have hrhs : k * (R ^ 2 / uBar) + (-yBar / uBar) * s.sum = k * uBar := by
        have hsum_eq : s.sum = k * yBar := by dsimp [yBar]; field_simp [hk_pos.ne']
        rw [hsum_eq,
          show k * (R ^ 2 / uBar) + (-yBar / uBar) * (k * yBar) =
            k * ((R ^ 2 - yBar ^ 2) / uBar) by ring, ← Real.sq_sqrt hrad_pos.le]
        change k * (uBar ^ 2 / uBar) = k * uBar; field_simp [huBar_pos.ne']
      linarith

private noncomputable def oddPairSum (a b R lam : ℝ) (p q : ℕ) (t : ℝ) : ℝ :=
  (p : ℝ) * oddCap a b R lam t + (q : ℝ) * oddCap a b R lam (((p : ℝ) / (q : ℝ)) * t)

private lemma oddPairSum_eval_beta {a b R α β lam : ℝ} (hβ : 0 < β) (hlam_pt : a - b + lam * β = α)
    (hcirc : α ^ 2 + β ^ 2 = R ^ 2) (habR : (a - b) ^ 2 < R ^ 2) {p q : ℕ} (hpq : p ≤ q)
    (hq : 1 ≤ q) :
    oddPairSum a b R lam p q β = 2 * (p : ℝ) * α + ((q : ℝ) - (p : ℝ)) * (a - b) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have htβ : ((p : ℝ) / (q : ℝ)) * β ≤ β :=
    mul_le_of_le_one_left hβ.le ((div_le_one hq_pos).mpr (by exact_mod_cast hpq))
  rw [oddPairSum, oddCap_eq_line hβ hlam_pt hcirc habR hβ.le le_rfl, hlam_pt,
    oddCap_eq_line hβ hlam_pt hcirc habR (by positivity) htβ]
  have hmul : (q : ℝ) * (lam * (((p : ℝ) / (q : ℝ)) * β)) = (p : ℝ) * (lam * β) := by
    field_simp [hq_pos.ne']
  calc (p : ℝ) * α + (q : ℝ) * (a - b + lam * (((p : ℝ) / (q : ℝ)) * β))
      = (p : ℝ) * α + (q : ℝ) * (a - b) + (q : ℝ) * (lam * (((p : ℝ) / (q : ℝ)) * β)) := by ring
    _ = (p : ℝ) * α + (q : ℝ) * (a - b) + (p : ℝ) * (α - (a - b)) := by
          rw [hmul, show lam * β = α - (a - b) by linarith]
    _ = 2 * (p : ℝ) * α + ((q : ℝ) - (p : ℝ)) * (a - b) := by ring

private lemma oddPairSum_le_eval_beta {a b R α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α) (hcirc : α ^ 2 + β ^ 2 = R ^ 2)
    (habR : (a - b) ^ 2 < R ^ 2) (hslope : lam < β / α) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) :
    oddPairSum a b R lam p q t ≤ oddPairSum a b R lam p q β ∧
      (oddPairSum a b R lam p q t = oddPairSum a b R lam p q β → t = β) := by
  have hq : 1 ≤ q := hp.trans hpq
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have heval := oddPairSum_eval_beta hβ hlam_pt hcirc habR hpq hq
  by_cases htβ : t ≤ β
  · have htqβ : ((p : ℝ) / (q : ℝ)) * t ≤ β :=
      (mul_le_of_le_one_left ht0 ((div_le_one hq_pos).mpr (by exact_mod_cast hpq))).trans htβ
    have hform : oddPairSum a b R lam p q t =
        ((p : ℝ) + (q : ℝ)) * (a - b) + 2 * (p : ℝ) * lam * t := by
      rw [oddPairSum, oddCap_eq_line hβ hlam_pt hcirc habR ht0 htβ,
        oddCap_eq_line hβ hlam_pt hcirc habR (by positivity) htqβ]
      field_simp [hq_pos.ne']; ring
    have hform_β : oddPairSum a b R lam p q β =
        ((p : ℝ) + (q : ℝ)) * (a - b) + 2 * (p : ℝ) * lam * β := by
      rw [heval, show α = a - b + lam * β by linarith]; ring
    have h2plam : 0 < 2 * (p : ℝ) * lam := mul_pos (mul_pos two_pos hp_pos) hlam
    rw [hform, hform_β]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left htβ h2plam.le],
      fun heq ↦ by nlinarith only [heq, h2plam]⟩
  · have htβ' : β < t := lt_of_not_ge htβ
    have ht_rad : 0 ≤ R ^ 2 - t ^ 2 := by nlinarith only [ht0, htR]
    have hsqrt_t : Real.sqrt (R ^ 2 - t ^ 2) ≤ α :=
      Real.sqrt_le_iff.mpr ⟨hα.le, by nlinarith only [htβ', hβ, hcirc]⟩
    have hdiff_pos : 0 < α * t - β * Real.sqrt (R ^ 2 - t ^ 2) := by
      linarith [mul_lt_mul_of_pos_left htβ' hα, mul_le_mul_of_nonneg_left hsqrt_t hβ.le]
    have hid : (α * Real.sqrt (R ^ 2 - t ^ 2) + β * t) ^ 2 +
        (α * t - β * Real.sqrt (R ^ 2 - t ^ 2)) ^ 2 = (R ^ 2) ^ 2 := by
      have h1 : Real.sqrt (R ^ 2 - t ^ 2) ^ 2 = R ^ 2 - t ^ 2 := Real.sq_sqrt ht_rad
      nlinarith only [hcirc, h1]
    have hcs : α * Real.sqrt (R ^ 2 - t ^ 2) + β * t < R ^ 2 := by
      have hsq_lt : (α * Real.sqrt (R ^ 2 - t ^ 2) + β * t) ^ 2 < (R ^ 2) ^ 2 := by
        nlinarith only [hid, sq_pos_iff.mpr hdiff_pos.ne']
      nlinarith only [hsq_lt, sq_nonneg R]
    have h2 : Real.sqrt (R ^ 2 - t ^ 2) < α - (β / α) * (t - β) := by
      rw [lt_sub_iff_add_lt]
      have hnum : α * Real.sqrt (R ^ 2 - t ^ 2) + β * (t - β) < α ^ 2 := by linarith [hcirc]
      calc Real.sqrt (R ^ 2 - t ^ 2) + (β / α) * (t - β)
            = (α * Real.sqrt (R ^ 2 - t ^ 2) + β * (t - β)) / α := by field_simp [hα.ne']
        _ < α ^ 2 / α := div_lt_div_of_pos_right hnum hα
        _ = α := by field_simp [hα.ne']
    have hmul_slope := mul_lt_mul_of_pos_right hslope (sub_pos.mpr htβ')
    have hcap1 : oddCap a b R lam t < α - lam * (t - β) :=
      (oddCap_le_sqrt a b R lam t).trans_lt (by linarith)
    have hcap2 := oddCap_le_line a b R lam (((p : ℝ) / (q : ℝ)) * t)
    have hlt : oddPairSum a b R lam p q t < oddPairSum a b R lam p q β := by
      have hp_lt := mul_lt_mul_of_pos_left hcap1 hp_pos
      have hq_le := mul_le_mul_of_nonneg_left hcap2 hq_pos.le
      have hsum_eq :
          (p : ℝ) * (α - lam * (t - β)) + (q : ℝ) * (a - b + lam * (((p : ℝ) / (q : ℝ)) * t)) =
            oddPairSum a b R lam p q β := by
        rw [heval, show α = a - b + lam * β by linarith]; field_simp [hq_pos.ne']; ring
      rw [oddPairSum]; linarith
    exact ⟨hlt.le, fun heq ↦ False.elim (hlt.ne heq)⟩

/-! ### Multiset Sum Optimization and Core `r ∈ (0, 1)` Theorem -/

private lemma multiset_sPos_eq_nsmul {a b R α β lam : ℝ} {m : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α) (hcirc1 : α ^ 2 + β ^ 2 = R ^ 2)
    (habR : (a - b) ^ 2 < R ^ 2) (sPos : Multiset ℂ) (hm_card : sPos.card = m)
    (hre_pos : ∀ x ∈ sPos, x.re ≤ oddCap a b R lam x.im)
    (hsum_cap : (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum = (m : ℝ) * oddCap a b R lam β)
    (hre_eq : (sPos.map Complex.re).sum = (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum) :
    sPos = m • {(α : ℂ) + Complex.I * β} := by
  have hcap_beta : oddCap a b R lam β = α := by
    rw [oddCap_eq_line hβ hlam_pt hcirc1 habR hβ.le le_rfl, hlam_pt]
  have hsum_alpha : (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum =
      (sPos.map fun _ : ℂ ↦ α).sum := by
    rw [hsum_cap, hcap_beta, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hm_card]
  have hcap_all := multiset_map_sum_eq_iff_of_le sPos _ _
    (fun x _ ↦ oddCap_le_alpha hα hβ hlam hlam_pt hcirc1 x.im) hsum_alpha
  have hre_all := multiset_map_sum_eq_iff_of_le sPos _ _ hre_pos hre_eq
  have hall_eq : ∀ x ∈ sPos, x = (α : ℂ) + Complex.I * β := fun x hx ↦ by
    have hcap := hcap_all x hx
    have him := eq_beta_of_oddCap_eq_alpha hα hβ hlam hlam_pt hcirc1 hcap
    exact Complex.ext (by simp [hre_all x hx, hcap]) (by simp [him])
  have hmap : sPos = sPos.map (fun _ ↦ (α : ℂ) + Complex.I * β) := by
    nth_rw 1 [← Multiset.map_id sPos]; exact Multiset.map_congr rfl hall_eq
  rw [hmap, Multiset.map_const', hm_card, Multiset.nsmul_singleton]

private lemma multiset_sNonpos_eq_add {a b R α β lam : ℝ} {m : ℕ} (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α)
    (hcirc1 : α ^ 2 + β ^ 2 = R ^ 2) (hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2)
    (hbaα : 0 < b + α - a) (habR : (a - b) ^ 2 < R ^ 2) (hm : 1 ≤ m) (sNonpos : Multiset ℂ)
    (hq_card : sNonpos.card = m + 1) (hsNonpos_im : ∀ x ∈ sNonpos, x.im ≤ 0)
    (hsNonpos_xb : ∀ x ∈ sNonpos, b ≤ ‖x - (a : ℂ)‖)
    (hre_nonpos : ∀ x ∈ sNonpos, x.re ≤ oddCap a b R lam (-x.im))
    (hsum_im : (sNonpos.map Complex.im).sum = -(m : ℝ) * β)
    (ht_avg : (sNonpos.map fun x : ℂ ↦ -x.im).sum = (m : ℝ) * β)
    (hsum_cap : (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum =
      ((m + 1 : ℕ) : ℝ) * oddCap a b R lam (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * β))
    (hre_eq : (sNonpos.map Complex.re).sum =
      (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum) :
    sNonpos = {((a - b : ℝ) : ℂ)} + m • {(α : ℂ) - Complex.I * β} := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hq1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have havg_lt : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * β < β :=
    mul_lt_of_lt_one_left hβ (by rw [div_lt_one hq1]; push_cast; linarith)
  have hcap_avg := oddCap_eq_line hβ hlam_pt hcirc1 habR (by positivity) havg_lt.le
  have hsum_line :
      (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum =
        (sNonpos.map fun x : ℂ ↦ a - b + lam * (-x.im)).sum := by
    set lIm : Multiset ℝ := sNonpos.map fun x : ℂ ↦ -x.im
    have hmap_eq : (sNonpos.map fun x : ℂ ↦ a - b + lam * (-x.im)) =
        lIm.map (fun y ↦ a - b + lam * y) := by simp [lIm, Multiset.map_map]
    have haff : (sNonpos.map fun x : ℂ ↦ a - b + lam * (-x.im)).sum =
        ((m + 1 : ℕ) : ℝ) * (a - b + lam * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * β)) := by
      rw [hmap_eq, multiset_map_affine_sum, show lIm.card = m + 1 by simp [lIm, hq_card], ht_avg]
      field_simp [hq1.ne']
    rw [hsum_cap, hcap_avg, haff]
  have hcap_line := multiset_map_sum_eq_iff_of_le sNonpos _ _
    (fun x _ ↦ oddCap_le_line a b R lam (-x.im)) hsum_line
  have hre_all := multiset_map_sum_eq_iff_of_le sNonpos _ _ hre_nonpos hre_eq
  set z₀ : ℂ := ((a - b : ℝ) : ℂ)
  set z₂ : ℂ := (α : ℂ) - Complex.I * β
  have hmem_pair : ∀ x ∈ sNonpos, x = z₀ ∨ x = z₂ := fun x hx ↦ by
    have hxim := hsNonpos_im x hx
    have hcap := hcap_line x hx
    have hle_beta : -x.im ≤ β := by
      by_contra! hgt; linarith [oddCap_lt_line hα hβ hlam hlam_pt hcirc1 hgt]
    have hy_abs : |x.im| = -x.im := abs_of_nonpos hxim
    have hxeq : x.re = a - b + lam * |x.im| := by rw [hy_abs, hre_all x hx, hcap]
    rcases eq_extremal_of_re_eq_line hb hβ hlam_pt hcirc2 hbaα (hsNonpos_xb x hx)
        (by rwa [hy_abs]) hxeq with ⟨him0, hre0⟩ | ⟨him_b, hre_a⟩
    · exact Or.inl (Complex.ext (by simp [z₀, hre0]) (by simp [z₀, show x.im = 0 by linarith]))
    · exact Or.inr (Complex.ext (by simp [z₂, hre_a]) (by simp [z₂, show x.im = -β by linarith]))
  have hz02 : z₀ ≠ z₂ := fun h ↦ by
    have him := congr_arg Complex.im h
    simp only [z₀, z₂, Complex.ofReal_im, Complex.sub_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re, zero_sub] at him
    linarith
  set k₀ : ℕ := sNonpos.count z₀
  set k₂ : ℕ := sNonpos.count z₂
  have hsNonpos_eq : sNonpos = k₀ • {z₀} + k₂ • {z₂} := by
    classical
    ext x
    rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
      Multiset.count_singleton, Multiset.count_singleton]
    by_cases hxz0 : x = z₀
    · subst hxz0; simp [hz02, k₀]
    · by_cases hxz2 : x = z₂
      · subst hxz2; simp [hz02.symm, k₂]
      · simp [Multiset.count_eq_zero.mpr (fun hx ↦ (hmem_pair x hx).elim hxz0 hxz2), hxz0, hxz2]
  have hk_sum : k₀ + k₂ = m + 1 := by
    have h1 := congr_arg Multiset.card hsNonpos_eq
    simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton, mul_one] at h1
    omega
  have hk2_eq : k₂ = m := by
    have hIm := hsum_im
    rw [hsNonpos_eq, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.sum_singleton, nsmul_eq_mul, nsmul_eq_mul] at hIm
    have him_eq : ((m : ℝ) - (k₂ : ℝ)) * β = 0 := by
      simp only [z₀, z₂, Complex.ofReal_im, Complex.sub_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, one_mul, zero_add, Complex.ofReal_re, mul_zero] at hIm
      linarith
    exact_mod_cast (by linarith [(mul_eq_zero.mp him_eq).resolve_right hβ.ne'] : (k₂ : ℝ) = m)
  rw [hsNonpos_eq, show k₀ = 1 by omega, hk2_eq, one_nsmul]

private lemma multiset_im_split_eq_aux {a b R α β lam : ℝ} {m p q : ℕ} (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α)
    (hcirc1 : α ^ 2 + β ^ 2 = R ^ 2) (hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2)
    (hbaα : 0 < b + α - a) (habR : (a - b) ^ 2 < R ^ 2) (hm : 1 ≤ m)
    {s sPos sNonpos : Multiset ℂ} (hs_split : sPos + sNonpos = s)
    (hs_bd : ∀ x ∈ s, ‖x‖ ≤ R ∧ b ≤ ‖x - (a : ℂ)‖)
    (hsNonpos_mem : ∀ x ∈ sNonpos, x ∈ s ∧ x.im ≤ 0)
    (hp_card : sPos.card = p) (hq_card : sNonpos.card = q) (hpq_sum : p + q = 2 * m + 1)
    (hp_ge : 1 ≤ p) (hsum_im : (sPos.map Complex.im).sum + (sNonpos.map Complex.im).sum = 0)
    (hT_eq : (sPos.map Complex.im).sum = (sNonpos.map fun x : ℂ ↦ -x.im).sum)
    (hre_pos : ∀ x ∈ sPos, x.re ≤ oddCap a b R lam x.im)
    (hre_nonpos : ∀ x ∈ sNonpos, x.re ≤ oddCap a b R lam (-x.im))
    (hre_sum0 : (sPos.map Complex.re).sum + (sNonpos.map Complex.re).sum = 0)
    {t : ℝ} (ht_def : t = (sPos.map Complex.im).sum / (p : ℝ))
    (hj_u : (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum ≤ (p : ℝ) * oddCap a b R lam t)
    (hj_l : (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum ≤
      (q : ℝ) * oddCap a b R lam (((p : ℝ) / (q : ℝ)) * t))
    (heval_beta : oddPairSum a b R lam p q β = 2 * (p : ℝ) * α + ((q : ℝ) - (p : ℝ)) * (a - b))
    (hpair_le : oddPairSum a b R lam p q t ≤ oddPairSum a b R lam p q β)
    (hpair_eq : oddPairSum a b R lam p q t = oddPairSum a b R lam p q β → t = β)
    (hbeta_le : oddPairSum a b R lam p q β ≤ 2 * (m : ℝ) * α + (a - b))
    (hzero : 2 * (m : ℝ) * α + (a - b) = 0) :
    s = {((a - b : ℝ) : ℂ)} + m • {(α : ℂ) + Complex.I * β} +
      m • {(α : ℂ) - Complex.I * β} := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_ge
  have h1 := multiset_map_sum_le_sum sPos _ _ hre_pos
  have h2 := multiset_map_sum_le_sum sNonpos _ _ hre_nonpos
  have hstep2 : (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum +
      (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum ≤ oddPairSum a b R lam p q t := by
    rw [oddPairSum]; linarith
  have h4_eq : oddPairSum a b R lam p q β = 2 * (m : ℝ) * α + (a - b) := by linarith
  have hp_eq_m : p = m := by
    have hq_r : (q : ℝ) = 2 * (m : ℝ) + 1 - (p : ℝ) := by
      have : (p : ℝ) + (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hpq_sum
      linarith
    have hdiff : 2 * ((m : ℝ) - (p : ℝ)) * (α + b - a) = 0 := by
      rw [heval_beta, hq_r] at h4_eq; linarith
    have hmp : (m : ℝ) - (p : ℝ) = 0 := by rcases mul_eq_zero.mp hdiff with h0 | h0 <;> linarith
    exact_mod_cast (by linarith : (p : ℝ) = (m : ℝ))
  have hq_eq : q = m + 1 := by omega
  have ht_eq_beta : t = β := hpair_eq (by linarith)
  have hpair_t : oddPairSum a b R lam p q t = 0 := by linarith
  rw [oddPairSum] at hpair_t
  have hj_u_eq :
      (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum = (p : ℝ) * oddCap a b R lam t := by
    linarith
  have hj_l_eq : (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum =
      (q : ℝ) * oddCap a b R lam (((p : ℝ) / (q : ℝ)) * t) := by linarith
  have hre_pos_eq :
      (sPos.map Complex.re).sum = (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum := by linarith
  have hre_nonpos_eq : (sNonpos.map Complex.re).sum =
      (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum := by linarith
  have hsPos_eq := multiset_sPos_eq_nsmul hα hβ hlam hlam_pt hcirc1 habR sPos
    (hp_card.trans hp_eq_m) hre_pos (by simpa [hp_eq_m, ht_eq_beta] using hj_u_eq) hre_pos_eq
  have hT_eq_m : (sPos.map Complex.im).sum = (m : ℝ) * β := by
    have : t * (p : ℝ) = (sPos.map Complex.im).sum := by rw [ht_def, div_mul_cancel₀ _ hp_pos.ne']
    rw [ht_eq_beta, hp_eq_m] at this; linarith
  have hsNonpos_im_sum : (sNonpos.map Complex.im).sum = -(m : ℝ) * β := by linarith
  have hlIm_sum : (sNonpos.map fun x : ℂ ↦ -x.im).sum = (m : ℝ) * β := by linarith
  have hsNonpos_eq := multiset_sNonpos_eq_add hb hα hβ hlam hlam_pt hcirc1 hcirc2 hbaα habR hm
    sNonpos (hq_card.trans hq_eq) (fun x hx ↦ (hsNonpos_mem x hx).2)
    (fun x hx ↦ (hs_bd x (hsNonpos_mem x hx).1).2) hre_nonpos hsNonpos_im_sum hlIm_sum
    (by simpa [hp_eq_m, hq_eq, ht_eq_beta] using hj_l_eq) hre_nonpos_eq
  rw [← hs_split, hsPos_eq, hsNonpos_eq]; abel

private lemma multiset_im_split_bound {a b R α β lam : ℝ} {m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α)
    (hcirc1 : α ^ 2 + β ^ 2 = R ^ 2) (hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2)
    (hab : a < b) (hbaα : 0 < b + α - a) (habR : (a - b) ^ 2 < R ^ 2) (hslope : lam < β / α)
    (halpha_eq : (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = α) (hm : 1 ≤ m) {s : Multiset ℂ}
    (hcard : s.card = 2 * m + 1) (hsum : s.sum = 0)
    (hs_bd : ∀ x ∈ s, ‖x‖ ≤ R ∧ b ≤ ‖x - (a : ℂ)‖)
    (hpq : (s.filter fun x : ℂ ↦ 0 < x.im).card ≤ (s.filter fun x : ℂ ↦ x.im ≤ 0).card) :
    0 ≤ 2 * (m : ℝ) * α + (a - b) ∧
      (2 * (m : ℝ) * α + (a - b) = 0 →
        s = {((a - b : ℝ) : ℂ)} + m • {(α : ℂ) + Complex.I * β} +
          m • {(α : ℂ) - Complex.I * β}) := by
  classical
  set sPos : Multiset ℂ := s.filter fun x : ℂ ↦ 0 < x.im
  set sNonpos : Multiset ℂ := s.filter fun x : ℂ ↦ x.im ≤ 0
  have hs_split : sPos + sNonpos = s := by
    have hf : s.filter (fun x : ℂ ↦ ¬ (0 < x.im)) = sNonpos :=
      Multiset.filter_congr fun x _ ↦ not_lt
    simpa [sPos, hf] using Multiset.filter_add_not (fun x : ℂ ↦ 0 < x.im) s
  set p : ℕ := sPos.card
  set q : ℕ := sNonpos.card
  have hpq_sum : p + q = 2 * m + 1 := by rw [← Multiset.card_add, hs_split, hcard]
  have hp_le_m : p ≤ m := by omega
  have hsum_re : (sPos.map Complex.re).sum + (sNonpos.map Complex.re).sum = 0 := by
    have h1 : (sPos.map Complex.re).sum + (sNonpos.map Complex.re).sum = (s.sum).re := by
      rw [← Multiset.sum_add, ← Multiset.map_add, hs_split]
      simpa using (map_multiset_sum Complex.reAddGroupHom s).symm
    rw [h1, hsum, Complex.zero_re]
  have hsum_im : (sPos.map Complex.im).sum + (sNonpos.map Complex.im).sum = 0 := by
    have h1 : (sPos.map Complex.im).sum + (sNonpos.map Complex.im).sum = (s.sum).im := by
      rw [← Multiset.sum_add, ← Multiset.map_add, hs_split]
      simpa using (map_multiset_sum Complex.imAddGroupHom s).symm
    rw [h1, hsum, Complex.zero_im]
  have hbd_s : ∀ x ∈ s, |x.im| ≤ R ∧ x.re ≤ oddCap a b R lam |x.im| := fun x hx ↦
    re_le_oddCap_of_mem_X ha hb hR hβ hlam hlam_pt hcirc2 hbaα halpha_eq
      (hs_bd x hx).1 (hs_bd x hx).2
  have hsPos_mem : ∀ x ∈ sPos, x ∈ s ∧ 0 < x.im := fun x hx ↦ Multiset.mem_filter.mp hx
  have hsNonpos_mem : ∀ x ∈ sNonpos, x ∈ s ∧ x.im ≤ 0 := fun x hx ↦ Multiset.mem_filter.mp hx
  have hre_pos : ∀ x ∈ sPos, x.re ≤ oddCap a b R lam x.im := fun x hx ↦ by
    obtain ⟨hxs, hxim⟩ := hsPos_mem x hx; simpa [abs_of_pos hxim] using (hbd_s x hxs).2
  have hre_nonpos : ∀ x ∈ sNonpos, x.re ≤ oddCap a b R lam (-x.im) := fun x hx ↦ by
    obtain ⟨hxs, hxim⟩ := hsNonpos_mem x hx; simpa [abs_of_nonpos hxim] using (hbd_s x hxs).2
  have hlIm_bd : ∀ y ∈ sNonpos.map (fun x : ℂ ↦ -x.im), 0 ≤ y ∧ y ≤ R := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨hxs, hxim⟩ := hsNonpos_mem x hx
    exact ⟨by linarith, by simpa [abs_of_nonpos hxim] using (hbd_s x hxs).1⟩
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hsPos_empty : sPos = 0 := Multiset.card_eq_zero.mp hp0
    have hq_eq : q = 2 * m + 1 := by omega
    have hT0 : (sNonpos.map fun x : ℂ ↦ -x.im).sum = 0 := by
      have h0 : (sNonpos.map Complex.im).sum = 0 := by simpa [hsPos_empty] using hsum_im
      have hneg : (sNonpos.map fun x : ℂ ↦ -x.im).sum = -(sNonpos.map Complex.im).sum :=
        Multiset.sum_map_neg
      rw [h0, neg_zero] at hneg; exact hneg
    have hcard_nz : (sNonpos.map fun x : ℂ ↦ -x.im).card ≠ 0 := by
      simp only [Multiset.card_map]; change q ≠ 0; omega
    have hj := oddCap_sum_le hα hβ hlam hlam_pt hcirc1 habR
      (sNonpos.map fun x : ℂ ↦ -x.im) hlIm_bd hcard_nz
    simp only [Multiset.card_map, hT0, zero_div, Multiset.map_map, Function.comp_def] at hj
    have hcap0 : oddCap a b R lam 0 = a - b := by
      simpa using oddCap_eq_line hβ hlam_pt hcirc1 habR le_rfl hβ.le
    rw [hcap0] at hj
    have hsum_nonpos_re := (multiset_map_sum_le_sum sNonpos _ _ hre_nonpos).trans hj
    have hsum_re0 : (sNonpos.map Complex.re).sum = 0 := by simpa [hsPos_empty] using hsum_re
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith only [hsum_nonpos_re, hsum_re0, hq_pos, hab]
  have hp_ge : 1 ≤ p := Nat.pos_of_ne_zero hp_ne
  set uIm : Multiset ℝ := sPos.map Complex.im
  set lIm : Multiset ℝ := sNonpos.map fun x : ℂ ↦ -x.im
  have huIm_bd : ∀ y ∈ uIm, 0 ≤ y ∧ y ≤ R := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨hxs, hxim⟩ := hsPos_mem x hx
    exact ⟨hxim.le, by simpa [abs_of_pos hxim] using (hbd_s x hxs).1⟩
  have hT_eq : uIm.sum = lIm.sum := by
    have hl_neg : lIm.sum = -(sNonpos.map Complex.im).sum := Multiset.sum_map_neg
    linarith [hsum_im]
  set T : ℝ := uIm.sum
  set t : ℝ := T / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0 : 0 ≤ T := multiset_sum_nonneg uIm fun y hy ↦ (huIm_bd y hy).1
  have hTR : T ≤ (p : ℝ) * R := by
    simpa [uIm, Multiset.card_map, p] using
      multiset_sum_le_card_mul uIm R fun y hy ↦ (huIm_bd y hy).2
  have ht0 : 0 ≤ t := div_nonneg hT0 hp_pos.le
  have htR : t ≤ R := (div_le_iff₀ hp_pos).mpr (by simpa [mul_comm] using hTR)
  have hl_avg : lIm.sum / (q : ℝ) = ((p : ℝ) / (q : ℝ)) * t := by
    rw [← hT_eq]; change T / (q : ℝ) = ((p : ℝ) / (q : ℝ)) * (T / (p : ℝ))
    field_simp [hp_pos.ne', hq_pos.ne']
  have hj_u :
      (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum ≤ (p : ℝ) * oddCap a b R lam t := by
    have hj := oddCap_sum_le hα hβ hlam hlam_pt hcirc1 habR uIm huIm_bd
      (by simpa [uIm, p] using hp_ne)
    rw [show uIm.sum / (uIm.card : ℝ) = t by simp [uIm, p, T, t]] at hj
    rw [show (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im) = uIm.map (oddCap a b R lam) by
      simp [uIm, Multiset.map_map], show p = uIm.card by simp [uIm, p]]
    exact hj
  have hj_l : (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum ≤
      (q : ℝ) * oddCap a b R lam (((p : ℝ) / (q : ℝ)) * t) := by
    have hcard_nz : lIm.card ≠ 0 := by simp only [lIm, Multiset.card_map]; change q ≠ 0; omega
    have hj := oddCap_sum_le hα hβ hlam hlam_pt hcirc1 habR lIm hlIm_bd hcard_nz
    rw [show lIm.card = q by simp [lIm, q], hl_avg] at hj
    rw [show (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)) = lIm.map (oddCap a b R lam) by
      simp [lIm, Multiset.map_map]]
    exact hj
  have hstep1 : 0 ≤ (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum +
      (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum := by
    linarith [multiset_map_sum_le_sum sPos _ _ hre_pos,
      multiset_map_sum_le_sum sNonpos _ _ hre_nonpos]
  have hstep2 : (sPos.map fun x : ℂ ↦ oddCap a b R lam x.im).sum +
      (sNonpos.map fun x : ℂ ↦ oddCap a b R lam (-x.im)).sum ≤ oddPairSum a b R lam p q t := by
    rw [oddPairSum]; linarith
  have hstep3 := oddPairSum_le_eval_beta hα hβ hlam hlam_pt hcirc1 habR hslope hp_ge hpq ht0 htR
  have heval_beta := oddPairSum_eval_beta hβ hlam_pt hcirc1 habR hpq (by omega)
  have hstep4 : oddPairSum a b R lam p q β ≤ 2 * (m : ℝ) * α + (a - b) := by
    rw [heval_beta]
    have hq_r : (q : ℝ) = 2 * (m : ℝ) + 1 - (p : ℝ) := by
      have : (p : ℝ) + (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hpq_sum
      linarith
    have hdiff : 2 * (m : ℝ) * α + (a - b) - (2 * (p : ℝ) * α + ((q : ℝ) - (p : ℝ)) * (a - b)) =
        2 * ((m : ℝ) - (p : ℝ)) * (α + b - a) := by rw [hq_r]; ring
    have hm_sub : (0 : ℝ) ≤ (m : ℝ) - (p : ℝ) := by
      have : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp_le_m
      linarith
    linarith [mul_nonneg (mul_nonneg two_pos.le hm_sub) hbaα.le]
  exact ⟨by linarith [hstep3.1], fun hzero ↦
    multiset_im_split_eq_aux hb hα hβ hlam hlam_pt hcirc1 hcirc2 hbaα habR hm hs_split hs_bd
      hsNonpos_mem rfl rfl hpq_sum hp_ge hsum_im hT_eq hre_pos hre_nonpos hsum_re rfl
      hj_u hj_l heval_beta hstep3.1 hstep3.2 hstep4 hzero⟩

private lemma multiset_im_core {a b R α β lam : ℝ} {m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hlam_pt : a - b + lam * β = α)
    (hcirc1 : α ^ 2 + β ^ 2 = R ^ 2) (hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2)
    (hab : a < b) (hbaα : 0 < b + α - a) (habR : (a - b) ^ 2 < R ^ 2) (hslope : lam < β / α)
    (halpha_eq : (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = α) (hm : 1 ≤ m) {s : Multiset ℂ}
    (hcard : s.card = 2 * m + 1) (hsum : s.sum = 0)
    (hs_bd : ∀ x ∈ s, ‖x‖ ≤ R ∧ b ≤ ‖x - (a : ℂ)‖) :
    0 ≤ 2 * (m : ℝ) * α + (a - b) ∧
      (2 * (m : ℝ) * α + (a - b) = 0 →
        s = {((a - b : ℝ) : ℂ)} + m • {(α : ℂ) + Complex.I * β} +
          m • {(α : ℂ) - Complex.I * β}) := by
  classical
  by_cases hpq : (s.filter fun x : ℂ ↦ 0 < x.im).card ≤ (s.filter fun x : ℂ ↦ x.im ≤ 0).card
  · exact multiset_im_split_bound ha hb hR hα hβ hlam hlam_pt hcirc1 hcirc2 hab hbaα habR
      hslope halpha_eq hm hcard hsum hs_bd hpq
  · set s' : Multiset ℂ := s.map (starRingEnd ℂ)
    have hs'_card : s'.card = 2 * m + 1 := by simp [s', hcard]
    have hs'_sum : s'.sum = 0 := by simp [s', ← map_multiset_sum (starRingEnd ℂ), hsum]
    have hs'_mem : ∀ x ∈ s', ‖x‖ ≤ R ∧ b ≤ ‖x - (a : ℂ)‖ := fun x hx' ↦ by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx'
      refine ⟨by simpa using (hs_bd y hy).1, ?_⟩
      rw [show starRingEnd ℂ y - (a : ℂ) = starRingEnd ℂ (y - (a : ℂ)) by simp [map_sub],
        Complex.norm_conj]
      exact (hs_bd y hy).2
    have hs'_split : (s'.filter fun x : ℂ ↦ 0 < x.im).card ≤
        (s'.filter fun x : ℂ ↦ x.im ≤ 0).card := by
      have hf_s : s.filter (fun x : ℂ ↦ ¬ (0 < x.im)) = s.filter (fun x : ℂ ↦ x.im ≤ 0) :=
        Multiset.filter_congr fun x _ ↦ not_lt
      have hsum_s : (s.filter fun x : ℂ ↦ 0 < x.im).card +
          (s.filter fun x : ℂ ↦ x.im ≤ 0).card = 2 * m + 1 := by
        rw [← hf_s, ← Multiset.card_add, Multiset.filter_add_not, hcard]
      have hf_s' : s'.filter (fun x : ℂ ↦ ¬ (0 < x.im)) = s'.filter (fun x : ℂ ↦ x.im ≤ 0) :=
        Multiset.filter_congr fun x _ ↦ not_lt
      have hsum_s' : (s'.filter fun x : ℂ ↦ 0 < x.im).card +
          (s'.filter fun x : ℂ ↦ x.im ≤ 0).card = 2 * m + 1 := by
        rw [← hf_s', ← Multiset.card_add, Multiset.filter_add_not, hs'_card]
      have hs'_pos_le :
          (s'.filter fun x : ℂ ↦ 0 < x.im).card ≤ (s.filter fun x : ℂ ↦ x.im ≤ 0).card := by
        rw [Multiset.filter_map, Multiset.card_map]
        exact multiset_filter_card_le_of_imp s _ _ fun x h ↦ by
          simpa [Complex.conj_im] using h.le
      omega
    obtain ⟨hge, heq⟩ := multiset_im_split_bound ha hb hR hα hβ hlam hlam_pt hcirc1 hcirc2
      hab hbaα habR hslope halpha_eq hm hs'_card hs'_sum hs'_mem hs'_split
    refine ⟨hge, fun hzero ↦ ?_⟩
    have hs_inv : s = s'.map (starRingEnd ℂ) := by simp [s', Multiset.map_map]
    rw [hs_inv, heq hzero, Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
      Multiset.map_nsmul, Multiset.map_nsmul, Multiset.map_singleton, Multiset.map_singleton,
      Complex.conj_ofReal]
    have hc1 : (starRingEnd ℂ) ((α : ℂ) + Complex.I * β) = (α : ℂ) - Complex.I * β := by
      simp [map_add, map_mul, Complex.conj_ofReal, sub_eq_add_neg]
    have hc2 : (starRingEnd ℂ) ((α : ℂ) - Complex.I * β) = (α : ℂ) + Complex.I * β := by
      simp [map_mul, Complex.conj_ofReal, sub_eq_add_neg]
    rw [hc1, hc2]; abel

private lemma int_sum_sub_card_even (t : Multiset ℤ) (ht : ∀ u ∈ t, u = 1 ∨ u = -1) :
    Even (t.sum - (t.card : ℤ)) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a u ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha := ht a (Multiset.mem_cons_self _ _)
    have hu := ih fun b hb ↦ ht b (Multiset.mem_cons_of_mem hb)
    rw [show a + u.sum - ((u.card : ℤ) + 1) = (a - 1) + (u.sum - (u.card : ℤ)) by ring]
    rcases ha with rfl | rfl
    · simpa using hu
    · exact Even.add ⟨-1, by ring⟩ hu

private lemma odd_parity_contradiction {R : ℝ} {m : ℕ} (hR : 0 < R) {s : Multiset ℂ}
    (hcard : s.card = 2 * m + 1) (hsum : s.sum = 0)
    (hvals : ∀ x ∈ s, x = Complex.I * R ∨ x = -Complex.I * R) : False := by
  set t : Multiset ℤ := s.map fun x ↦ if x = Complex.I * R then 1 else -1
  have ht_even : Even (t.sum - (t.card : ℤ)) :=
    int_sum_sub_card_even t fun u hu ↦ by
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hu; split_ifs <;> simp
  have hs_map : s.map
      (fun x ↦ ((if x = Complex.I * R then (1 : ℤ) else -1 : ℤ) : ℂ) * (Complex.I * R)) = s := by
    nth_rw 2 [← Multiset.map_id s]
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    rcases hvals x hx with rfl | rfl
    · simp
    · have hne : -(Complex.I * (R : ℂ)) ≠ Complex.I * R := fun h ↦ by
        have him := congr_arg Complex.im h
        simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul] at him
        linarith
      simp [hne]
  have hcast : (t.sum : ℂ) = (t.map fun u : ℤ ↦ (u : ℂ)).sum := by
    induction t using Multiset.induction_on <;> simp [*]
  have htsum_c : (t.sum : ℂ) * (Complex.I * R) = 0 := by
    calc (t.sum : ℂ) * (Complex.I * R) = (t.map fun u : ℤ ↦ (u : ℂ)).sum * (Complex.I * R) := by
          rw [hcast]
      _ = (s.map fun x ↦
          ((if x = Complex.I * R then (1 : ℤ) else -1 : ℤ) : ℂ) * (Complex.I * R)).sum := by
          rw [Multiset.sum_map_mul_right]; simp [t, Multiset.map_map]
      _ = s.sum := by rw [hs_map]
      _ = 0 := hsum
  have hIR_ne : Complex.I * (R : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
  have ht_sum0 : t.sum = 0 := by exact_mod_cast (mul_eq_zero.mp htsum_c).resolve_right hIR_ne
  rw [ht_sum0, zero_sub, even_neg] at ht_even
  have ht_card : t.card = 2 * m + 1 := by simp [t, hcard]
  rw [ht_card] at ht_even
  obtain ⟨k, hk⟩ := ht_even
  omega

private lemma odd_r_Ioo_inv_extremal {m : ℕ} (hm : 1 ≤ m) {r θ R α β : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hcos : Real.cos θ = converseSendovOddCos m r)
    (hα : 0 < α) (hcirc1 : α ^ 2 + β ^ 2 = R ^ 2)
    (hcirc2 : (α - r / (1 - r ^ 2)) ^ 2 + β ^ 2 = (1 / (1 - r ^ 2)) ^ 2)
    (hR_val : R ^ 2 = ((m : ℝ) + ((m : ℝ) + 1) * r) / ((m : ℝ) * (1 - r ^ 2) * (1 + r)))
    (hα_val : α = 1 / (2 * (m : ℝ) * (1 + r)))
    {p : ℂ[X]} (hp : p.Monic)
    (hs_eq : p.roots.map (fun z ↦ (z - (r : ℂ))⁻¹) =
      {((r / (1 - r ^ 2) - 1 / (1 - r ^ 2) : ℝ) : ℂ)} +
        m • {(α : ℂ) + Complex.I * β} + m • {(α : ℂ) - Complex.I * β}) :
    p = converseSendovOddExtremal m θ := by
  have hdenom_pos : 0 < 1 - r ^ 2 := by nlinarith only [hr0, hr1]
  set s : Multiset ℂ := p.roots.map fun z ↦ (z - (r : ℂ))⁻¹
  have hp_roots_inv : p.roots = s.map fun x ↦ (r : ℂ) + x⁻¹ := by
    dsimp [s]; rw [Multiset.map_map, Function.comp_def]
    nth_rw 1 [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    simp
  set z₀ : ℂ := (r : ℂ) + (((r / (1 - r ^ 2) - 1 / (1 - r ^ 2) : ℝ) : ℂ))⁻¹
  set z₁ : ℂ := (r : ℂ) + ((α : ℂ) + Complex.I * β)⁻¹
  set z₂ : ℂ := (r : ℂ) + ((α : ℂ) - Complex.I * β)⁻¹
  have hz₀ : z₀ = -1 := by
    have hab_eq : r / (1 - r ^ 2) - 1 / (1 - r ^ 2) = -1 / (1 + r) := by
      field_simp [hdenom_pos.ne', (show 1 + r ≠ 0 by linarith)]; ring
    dsimp [z₀]; rw [hab_eq]; push_cast
    field_simp [(show (1 : ℂ) + (r : ℂ) ≠ 0 by exact_mod_cast (show 1 + r ≠ 0 by linarith))]
    ring
  have hz₂ : z₂ = starRingEnd ℂ z₁ := by
    dsimp [z₁, z₂]
    simp only [map_add, map_inv₀, Complex.conj_ofReal, map_mul, Complex.conj_I]
    ring_nf
  have hz₁_ne_r : z₁ ≠ (r : ℂ) := by
    dsimp [z₁]; intro h
    have h1 : (α : ℂ) + Complex.I * β = 0 := inv_eq_zero.mp (by simpa using sub_eq_zero.mpr h)
    have hre := congr_arg Complex.re h1; simp at hre; linarith
  have hz₁_norm : ‖z₁‖ = 1 := by
    rw [norm_eq_one_iff_norm_inv_sub_eq hr0 hr1 hz₁_ne_r,
      show (z₁ - (r : ℂ))⁻¹ = (α : ℂ) + Complex.I * β by simp [z₁]]
    have hsq : ‖(α : ℂ) + Complex.I * β - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ ^ 2 =
        (1 / (1 - r ^ 2)) ^ 2 := by
      rw [norm_sub_ofReal_sq]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, one_mul]
      nlinarith only [hcirc2]
    have hb_pos : 0 < 1 / (1 - r ^ 2) := div_pos zero_lt_one hdenom_pos
    nlinarith only [hsq, hb_pos,
      norm_nonneg ((α : ℂ) + Complex.I * β - ((r / (1 - r ^ 2) : ℝ) : ℂ))]
  have hz₁_re : z₁.re = Real.cos θ := by
    have hnsq : Complex.normSq ((α : ℂ) + Complex.I * β) = R ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, one_mul]
      nlinarith only [hcirc1]
    have hre_inv : (((α : ℂ) + Complex.I * β)⁻¹).re = α / R ^ 2 := by
      rw [Complex.inv_re, hnsq]; simp
    have hre1 : z₁.re = r + α / R ^ 2 := by dsimp [z₁]; simp only [hre_inv]
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hden_cos : 0 < 2 * ((m : ℝ) + ((m : ℝ) + 1) * r) := by positivity
    rw [hre1, hcos, converseSendovOddCos_def, hR_val, hα_val]
    field_simp [hdenom_pos.ne', (show 1 + r ≠ 0 by linarith), hm_pos.ne', hden_cos.ne']
    ring
  have him_sq : z₁.im ^ 2 = Real.sin θ ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re z₁
    rw [hz₁_norm, one_pow, hz₁_re] at hsq
    nlinarith only [hsq, Real.cos_sq_add_sin_sq θ]
  obtain ⟨hpos_exp, hneg_exp⟩ := exp_I_mul_real_eq θ
  have hpair_eq :
      (m • ({z₁} : Multiset ℂ) + m • {z₂} : Multiset ℂ) =
        m • {Complex.exp (Complex.I * θ)} + m • {Complex.exp (-Complex.I * θ)} := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · have hz1_eq : z₁ = Complex.exp (Complex.I * θ) := by
        rw [hpos_exp]
        exact Complex.ext (by simp [hz₁_re, -Complex.ofReal_cos])
          (by simp [him, -Complex.ofReal_sin])
      have hz2_eq : z₂ = Complex.exp (-Complex.I * θ) := by
        rw [hz₂, hz1_eq, hpos_exp, hneg_exp]
        simp [sub_eq_add_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [hz1_eq, hz2_eq]
    · have hz1_eq : z₁ = Complex.exp (-Complex.I * θ) := by
        rw [hneg_exp]
        exact Complex.ext (by simp [hz₁_re, -Complex.ofReal_cos])
          (by simp [him, -Complex.ofReal_sin])
      have hz2_eq : z₂ = Complex.exp (Complex.I * θ) := by
        rw [hz₂, hz1_eq, hneg_exp, hpos_exp]
        simp [sub_eq_add_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [hz1_eq, hz2_eq, add_comm]
  have hp_roots_eq : p.roots = (converseSendovOddExtremal m θ).roots := by
    rw [hp_roots_inv, hs_eq, Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
      Multiset.map_nsmul, Multiset.map_nsmul, Multiset.map_singleton, Multiset.map_singleton]
    change {z₀} + m • {z₁} + m • {z₂} = _
    rw [hz₀, add_assoc, hpair_eq, roots_converseSendovOddExtremal]; abel
  rw [monic_eq_prod_roots hp, monic_eq_prod_roots (monic_converseSendovOddExtremal m θ),
    hp_roots_eq]

private lemma odd_r_Ioo_lt_even {r d a b R : ℝ} {m : ℕ} (hr1 : r < 1) (hr_ge : -1 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hR_eq : R = 1 / d)
    (hb_eq : b = 1 / (1 - r ^ 2)) (hba_sq : b ^ 2 - a ^ 2 = b)
    (hd_le : d ≤ converseSendovEvenBound r) {s : Multiset ℂ} (hcard : s.card = 2 * m + 1)
    (hsum : s.sum = 0) (hs_mem : ∀ x ∈ s, ‖x‖ ≤ R ∧ b ≤ ‖x - (a : ℂ)‖) :
    d < converseSendovEvenBound r := by
  refine lt_of_le_of_ne hd_le fun hdeq ↦ ?_
  have hdeq_sq : d ^ 2 = 1 - r ^ 2 := by
    rw [hdeq, converseSendovEvenBound_sq (abs_le.mpr ⟨hr_ge, hr1.le⟩)]
  have hR_sq : R ^ 2 = b := by rw [hR_eq, hb_eq, div_pow, one_pow, hdeq_sq]
  have halpha0 : (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = 0 := by
    rw [hR_sq, show b + a ^ 2 - b ^ 2 = 0 by linarith, zero_div]
  have hre_nonpos : ∀ x ∈ s, x.re ≤ 0 := fun x hx ↦ by
    have := re_le_of_norm_le_and_norm_sub_ge ha hb hR (hs_mem x hx).1 (hs_mem x hx).2
    rwa [halpha0] at this
  have hre_sum0 : (s.map Complex.re).sum = 0 := by
    have h1 : (s.map Complex.re).sum = (s.sum).re := by
      simpa using (map_multiset_sum Complex.reAddGroupHom s).symm
    rw [h1, hsum, Complex.zero_re]
  have hre_zero : ∀ x ∈ s, x.re = 0 :=
    multiset_map_sum_eq_iff_of_le s Complex.re (fun _ ↦ 0) hre_nonpos (by simpa using hre_sum0)
  have hvals : ∀ x ∈ s, x = Complex.I * R ∨ x = -Complex.I * R := fun x hx ↦ by
    have hxeq : x.re = (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) := by rw [halpha0]; exact hre_zero x hx
    have hxnorm : ‖x‖ = R :=
      ((re_eq_iff_of_norm_le_and_norm_sub_ge ha hb hR (hs_mem x hx).1 (hs_mem x hx).2).mp hxeq).1
    have him_sq : x.im ^ 2 = R ^ 2 := by
      have hsq := Complex.sq_norm_sub_sq_re x
      rw [hxnorm, hre_zero x hx, zero_pow two_ne_zero, sub_zero] at hsq; exact hsq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · exact Or.inl (Complex.ext (by simp [hre_zero x hx]) (by simp [him]))
    · exact Or.inr (Complex.ext (by simp [hre_zero x hx]) (by simp [him]))
  exact odd_parity_contradiction hR hcard hsum hvals

private lemma odd_slope_lt {a b R α β lam : ℝ} (ha : 0 < a) (hab : a < b) (hα : 0 < α)
    (hβ : 0 < β) (hlam_eq : lam = (α + b - a) / β) (hα_half : α ≤ (b - a) / 2)
    (hba_sq : b ^ 2 - a ^ 2 = b) (hcirc1 : α ^ 2 + β ^ 2 = R ^ 2) (hR2_α : R ^ 2 = 2 * a * α + b) :
    lam < β / α := by
  have hquad : 2 * α ^ 2 + (b - 3 * a) * α - b < 0 := by
    have h1 : 2 * α ^ 2 + (b - 3 * a) * α - b = α * (2 * α + b - 3 * a) - b := by ring
    have h2 : α * (2 * α + b - 3 * a) - b ≤ 2 * α * (b - 2 * a) - b := by
      nlinarith only [hα, hα_half]
    by_cases hb2a : b - 2 * a ≤ 0
    · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * α) hb2a]
    · have hb2a' : 0 < b - 2 * a := lt_of_not_ge hb2a
      have h3 : 2 * α * (b - 2 * a) - b ≤ (b - a) * (b - 2 * a) - b := by
        nlinarith only [hα_half, hb2a']
      have h4 : (b - a) * (b - 2 * a) - b = -3 * a * (b - a) := by
        calc (b - a) * (b - 2 * a) - b = (b ^ 2 - a ^ 2) - b + 3 * a ^ 2 - 3 * a * b := by ring
          _ = -3 * a * (b - a) := by rw [hba_sq]; ring
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) ha) (sub_pos.mpr hab)]
  have hβ2 : α * (α + b - a) < β ^ 2 := by nlinarith only [hquad, hcirc1, hR2_α]
  rw [hlam_eq, div_lt_div_iff₀ hβ hα]; nlinarith only [hβ2]

private lemma odd_core_r_Ioo {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = 2 * m + 1)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hw : p.derivative.IsRoot (r : ℂ))
    (hd_ge : converseSendovOddBound (2 * m + 1) r ≤ Metric.infDist (r : ℂ) (p.rootSet ℂ)) :
    Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovOddBound (2 * m + 1) r ∧
      ∀ θ : ℝ, Real.cos θ = converseSendovOddCos m r → p = converseSendovOddExtremal m θ := by
  set d₀ : ℝ := converseSendovOddBound (2 * m + 1) r
  set d : ℝ := Metric.infDist (r : ℂ) (p.rootSet ℂ)
  have hd0_pos : 0 < d₀ := converseSendovOddBound_pos (by omega) hr0.le hr1
  have hd_pos : 0 < d := hd0_pos.trans_le hd_ge
  have hp_pos : 0 < p.natDegree := by omega
  have hp_eval_ne : p.eval (r : ℂ) ≠ 0 := fun hev ↦ by
    have hr_mem : (r : ℂ) ∈ p.rootSet ℂ := (mem_rootSet_of_ne hp.ne_zero).mpr (by simpa using hev)
    linarith [Metric.infDist_zero_of_mem hr_mem]
  have hd_le_even : d ≤ converseSendovEvenBound r := by
    have h := infDist_rootSet_le_converseSendovEvenBound hp (by omega) hroots hw
    simpa [d, Complex.norm_real, Real.norm_of_nonneg hr0.le] using h
  have hdenom_pos : 0 < 1 - r ^ 2 := by nlinarith only [hr0, hr1]
  set a : ℝ := r / (1 - r ^ 2)
  set b : ℝ := 1 / (1 - r ^ 2)
  have ha : 0 < a := div_pos hr0 hdenom_pos
  have hb : 0 < b := div_pos zero_lt_one hdenom_pos
  have hab : a < b := div_lt_div_of_pos_right hr1 hdenom_pos
  have hba_sq : b ^ 2 - a ^ 2 = b := by dsimp [a, b]; field_simp [hdenom_pos.ne']
  set s : Multiset ℂ := p.roots.map fun z ↦ (z - (r : ℂ))⁻¹
  have hs_card : s.card = 2 * m + 1 := by
    dsimp [s]; rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hdeg]
  have hs_sum : s.sum = 0 := sum_inv_sub_eq_zero_of_isRoot_derivative hp hp_eval_ne hw
  set R : ℝ := 1 / d
  have hR : 0 < R := div_pos zero_lt_one hd_pos
  have hs_mem : ∀ x ∈ s, ‖x‖ ≤ R ∧ b ≤ ‖x - (a : ℂ)‖ := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have hz_ne : z ≠ (r : ℂ) := by rintro rfl; exact hp_eval_ne ((mem_roots hp.ne_zero).mp hz)
    have hd_le : d ≤ ‖z - (r : ℂ)‖ := (le_infDist_rootSet_iff hp_pos).mp le_rfl z hz
    have hxR : ‖(z - (r : ℂ))⁻¹‖ ≤ R := by
      rw [norm_inv, show R = d⁻¹ by simp [R]]; exact inv_anti₀ hd_pos hd_le
    have hz_ball : ‖z‖ ≤ 1 := by simpa using hroots ((mem_roots_iff_mem_rootSet hp.ne_zero).mp hz)
    exact ⟨hxR, (norm_le_one_iff_norm_inv_sub_ge hr0 hr1 hz_ne).mp hz_ball⟩
  have hd_lt_even := odd_r_Ioo_lt_even hr1 (by linarith) ha hb hR rfl rfl hba_sq
    hd_le_even hs_card hs_sum hs_mem
  have hb_lt_R2 : b < R ^ 2 := by
    have hd_sq : d ^ 2 < 1 - r ^ 2 := by
      have h1 : d ^ 2 < converseSendovEvenBound r ^ 2 := by
        nlinarith only [hd_lt_even, hd_pos, converseSendovEvenBound_nonneg r]
      rwa [converseSendovEvenBound_sq (abs_le.mpr ⟨by linarith, hr1.le⟩)] at h1
    dsimp [R, b]; rw [div_pow, one_pow]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hd_pos) hd_sq
  set R₀ : ℝ := 1 / d₀
  have hR₀ : 0 < R₀ := div_pos zero_lt_one hd0_pos
  have hR_le_R₀ : R ≤ R₀ := one_div_le_one_div_of_le hd0_pos hd_ge
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hR0_val : R₀ ^ 2 = ((m : ℝ) + ((m : ℝ) + 1) * r) / ((m : ℝ) * (1 - r ^ 2) * (1 + r)) := by
    have hd0_sq := converseSendovOddBound_odd_sq hm hr0.le hr1.le
    have hden_odd : 0 < (m : ℝ) + ((m : ℝ) + 1) * r := by positivity
    dsimp [R₀, d₀]; rw [div_pow, one_pow, hd0_sq]
    field_simp [hdenom_pos.ne', hden_odd.ne', (show 1 + r ≠ 0 by linarith),
      (show 1 - r ≠ 0 by linarith), hm_pos.ne']; ring
  have hR0_sq_eq : (R₀ ^ 2 - b) / (2 * a) = (b - a) / (2 * (m : ℝ)) := by
    dsimp [a, b]; rw [hR0_val]
    field_simp [hdenom_pos.ne', hr0.ne', hm_pos.ne', (show 1 + r ≠ 0 by linarith)]; ring
  set α : ℝ := (R ^ 2 - b) / (2 * a)
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hR2_α : R ^ 2 = 2 * a * α + b := by dsimp [α]; field_simp [ha.ne']; ring
  have hα_le_m : α ≤ (b - a) / (2 * (m : ℝ)) := by
    rw [← hR0_sq_eq]
    exact div_le_div_of_nonneg_right (by nlinarith only [hR_le_R₀, hR]) (by linarith)
  have hα_le_half : α ≤ (b - a) / 2 :=
    hα_le_m.trans (div_le_div_of_nonneg_left (by linarith) zero_lt_two (by linarith))
  have hrad_eq : R ^ 2 - α ^ 2 = (b - α + a) * (b + α - a) := by nlinarith only [hR2_α, hba_sq]
  have hbaα : 0 < b + α - a := by linarith
  have hrad_pos : 0 < R ^ 2 - α ^ 2 := by rw [hrad_eq]; exact mul_pos (by linarith) hbaα
  set β : ℝ := Real.sqrt (R ^ 2 - α ^ 2)
  have hβ : 0 < β := Real.sqrt_pos.mpr hrad_pos
  have hcirc1 : α ^ 2 + β ^ 2 = R ^ 2 := by rw [Real.sq_sqrt hrad_pos.le]; ring
  have hcirc2 : (α - a) ^ 2 + β ^ 2 = b ^ 2 := by nlinarith only [hcirc1, hR2_α, hba_sq]
  set lam : ℝ := (α + b - a) / β
  have hlam : 0 < lam := div_pos (by linarith) hβ
  have hlam_pt : a - b + lam * β = α := by dsimp [lam]; field_simp [hβ.ne']; ring
  have habR : (a - b) ^ 2 < R ^ 2 := by
    have hab_sq : (a - b) ^ 2 = b - 2 * a * (b - a) := by
      calc (a - b) ^ 2 = b ^ 2 - a ^ 2 + 2 * a ^ 2 - 2 * a * b := by ring
        _ = b - 2 * a * (b - a) := by rw [hba_sq]; ring
    linarith [mul_pos (mul_pos two_pos ha) (sub_pos.mpr hab)]
  have hslope : lam < β / α := odd_slope_lt ha hab hα hβ rfl hα_le_half hba_sq hcirc1 hR2_α
  have halpha_eq : (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = α := by
    dsimp [α]; rw [show R ^ 2 + a ^ 2 - b ^ 2 = R ^ 2 - b by linarith [hba_sq]]
  obtain ⟨hsum_ge, hsum_eq⟩ := multiset_im_core ha hb hR hα hβ hlam hlam_pt hcirc1 hcirc2 hab
    hbaα habR hslope halpha_eq hm hs_card hs_sum hs_mem
  have hR_ge_R₀ : R₀ ≤ R := by
    have heq_m : 2 * (m : ℝ) * ((R₀ ^ 2 - b) / (2 * a)) + (a - b) = 0 := by
      rw [hR0_sq_eq]; field_simp [hm_pos.ne']; ring
    have hdiff : 0 ≤ (2 * (m : ℝ) * α + (a - b)) -
        (2 * (m : ℝ) * ((R₀ ^ 2 - b) / (2 * a)) + (a - b)) := by linarith
    have hfac : (2 * (m : ℝ) * α + (a - b)) - (2 * (m : ℝ) * ((R₀ ^ 2 - b) / (2 * a)) + (a - b)) =
        ((m : ℝ) / a) * (R ^ 2 - R₀ ^ 2) := by dsimp [α]; field_simp [ha.ne']; ring
    rw [hfac] at hdiff
    nlinarith only [nonneg_of_mul_nonneg_right hdiff (div_pos hm_pos ha), hR, hR₀]
  have hd_le : d ≤ d₀ := by
    change 1 / d₀ ≤ 1 / d at hR_ge_R₀
    exact (one_div_le_one_div hd0_pos hd_pos).mp hR_ge_R₀
  have hd_eq : d = d₀ := le_antisymm hd_le hd_ge
  refine ⟨hd_eq, fun θ hcos ↦ ?_⟩
  have hR_eq : R = R₀ := by simp [R, R₀, hd_eq]
  have hzero : 2 * (m : ℝ) * α + (a - b) = 0 := by
    dsimp [α]; rw [hR_eq, hR0_sq_eq]; field_simp [hm_pos.ne']; ring
  have hα_val : α = 1 / (2 * (m : ℝ) * (1 + r)) := by
    dsimp [α]; rw [hR_eq, hR0_sq_eq]; dsimp [a, b]
    field_simp [hdenom_pos.ne', (show 1 + r ≠ 0 by linarith), hm_pos.ne']; ring
  exact odd_r_Ioo_inv_extremal hm hr0 hr1 hcos hα hcirc1 hcirc2 (hR_eq ▸ hR0_val) hα_val hp
    (hsum_eq hzero)

/-! ### Main Odd-Degree Theorems and Converse Sendov Radius -/

/-- For an odd degree `n ≥ 2`, if `p` is a monic complex polynomial of degree `n` with all
zeros in the closed unit disk and `w` is a critical point of `p`, then the distance from `w` to
`p.rootSet ℂ` is at most `converseSendovOddBound n ‖w‖`. -/
theorem infDist_rootSet_le_converseSendovOddBound {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ}
    (hw : p.derivative.IsRoot w) :
    Metric.infDist w (p.rootSet ℂ) ≤ converseSendovOddBound n ‖w‖ := by
  have hw_le : ‖w‖ ≤ 1 := norm_le_one_of_isRoot_derivative hp (by omega) hroots hw
  by_cases hw0 : w = 0
  · subst hw0; rw [norm_zero, converseSendovOddBound_zero hn]
    exact infDist_zero_le_one hp (by omega) hroots
  · have hr0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    by_cases hw1 : ‖w‖ = 1
    · rw [hw1, converseSendovOddBound_one]
      exact (infDist_eq_zero_and_two_le_rootMultiplicity_of_norm_eq_one hp (by omega) hroots hw1
        hw).1.le
    · have hr1 : ‖w‖ < 1 := lt_of_le_of_ne hw_le hw1
      obtain ⟨m, rfl⟩ := hodd
      have hm : 1 ≤ m := by omega
      set r : ℝ := ‖w‖
      set u : ℂ := w / (r : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne']
      have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
      have hu_mul : u⁻¹ * w = (r : ℂ) := by dsimp [u]; rw [inv_div, div_mul_cancel₀ _ hw0]
      set q : ℂ[X] := rotatePoly p u
      have hq_roots : q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
        rw [rootSet_rotatePoly hu0] at hz; obtain ⟨z₀, hz₀, rfl⟩ := hz
        simpa [Metric.mem_closedBall, norm_mul, norm_inv, hu_norm] using
          (by simpa using hroots hz₀ : ‖z₀‖ ≤ 1)
      have hdist_eq : Metric.infDist (r : ℂ) (q.rootSet ℂ) = Metric.infDist w (p.rootSet ℂ) := by
        rw [← hu_mul]; exact infDist_rootSet_rotatePoly hu_norm (by omega) w
      rw [← hdist_eq]; by_contra! hgt
      linarith [(odd_core_r_Ioo hm hr0 hr1 (monic_rotatePoly hp hu0)
        ((natDegree_rotatePoly p hu0).trans hdeg) hq_roots
        (by rw [← hu_mul]; exact (isRoot_derivative_rotatePoly hu0).mpr hw) hgt.le).1]

/-- For `1 ≤ m`, `0 < r < 1`, and `Real.cos θ = converseSendovOddCos m r`, a monic complex
polynomial `p` of degree `2 * m + 1` with all zeros in the closed unit disk and critical point
`(r : ℂ)` satisfies `Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovOddBound (2 * m + 1) r`
if and only if `p = converseSendovOddExtremal m θ`. -/
theorem infDist_rootSet_eq_converseSendovOddBound_iff {m : ℕ} (hm : 1 ≤ m) {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hcos : Real.cos θ = converseSendovOddCos m r)
    {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = 2 * m + 1)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hw : p.derivative.IsRoot (r : ℂ)) :
    Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovOddBound (2 * m + 1) r ↔
      p = converseSendovOddExtremal m θ :=
  ⟨fun hdist ↦ (odd_core_r_Ioo hm hr0 hr1 hp hdeg hroots hw hdist.ge).2 θ hcos,
    fun h ↦ h ▸ infDist_converseSendovOddExtremal hm hr0 hr1 hcos⟩

/-- For odd `n ≥ 2` and `r ∈ [0, 1]`, the converse Sendov radius `converseSendovRadius n r`
equals `converseSendovOddBound n r`. -/
theorem converseSendovRadius_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    converseSendovRadius n r = converseSendovOddBound n r := by
  rw [converseSendovRadius_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_converseSendovRadiusSet hn hr0 hr1) ?_
    rintro d ⟨p, w, hp, hdeg, hroots, hw_deriv, hw_norm, rfl⟩
    have hle := infDist_rootSet_le_converseSendovOddBound hn hodd hp hdeg hroots hw_deriv
    rwa [hw_norm] at hle
  · refine le_csSup (bddAbove_converseSendovRadiusSet (by omega) r) ?_
    by_cases hr_zero : r = 0
    · subst hr_zero; rw [converseSendovOddBound_zero hn]
      set p : ℂ[X] := X ^ n - 1
      have hp_monic : p.Monic := by simpa [p] using monic_X_pow_sub_C (1 : ℂ) (by omega : n ≠ 0)
      have hp_deg : p.natDegree = n := by simpa [p] using natDegree_X_pow_sub_C (n := n) (1 : ℂ)
      have hp_norm_eq : ∀ z ∈ p.rootSet ℂ, ‖z‖ = 1 := fun z hz ↦ by
        rw [mem_rootSet_of_ne hp_monic.ne_zero, coe_aeval_eq_eval] at hz
        have hz_norm_pow : ‖z‖ ^ n = 1 := by
          rw [← norm_pow, show z ^ n = 1 by simpa [p, sub_eq_zero] using hz, norm_one]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [show ‖z‖ ^ n < 1 by simpa using pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega)]
        · linarith [show 1 < ‖z‖ ^ n by simpa using pow_lt_pow_left₀ hgt zero_le_one (by omega)]
      have hp_roots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
        simpa [Metric.mem_closedBall] using (hp_norm_eq z hz).le
      have hp_deriv : p.derivative.IsRoot (0 : ℂ) := by
        have hder : p.derivative = C (n : ℂ) * X ^ (n - 1) := by
          dsimp [p]; rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]
        rw [IsRoot, hder, eval_mul, eval_pow, eval_X, zero_pow (by omega : n - 1 ≠ 0), mul_zero]
      have hp_dist : Metric.infDist (0 : ℂ) (p.rootSet ℂ) = 1 := by
        refine le_antisymm (infDist_zero_le_one hp_monic (by omega) hp_roots) ?_
        rw [Metric.le_infDist (rootSet_nonempty_of_natDegree_pos (by omega))]
        exact fun z hz ↦ by simpa [dist_eq_norm] using (hp_norm_eq z hz).ge
      exact ⟨p, 0, hp_monic, hp_deg, hp_roots, hp_deriv, by simp, hp_dist.symm⟩
    · have hr0_lt : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      by_cases hr_one : r = 1
      · subst hr_one; rw [converseSendovOddBound_one]
        have hn0 : n ≠ 0 := by omega
        have hn1 : n - 1 ≠ 0 := by omega
        refine ⟨(X - 1) ^ n, 1, (monic_X_sub_C 1).pow n, ?_, ?_, ?_, by simp, ?_⟩
        · rw [natDegree_pow, show (X - 1 : ℂ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
        · intro z hz
          have hp0 : ((X - 1 : ℂ[X]) ^ n) ≠ 0 := ((monic_X_sub_C (1 : ℂ)).pow n).ne_zero
          rw [mem_rootSet_of_ne hp0, map_pow, map_sub, aeval_X, aeval_one, pow_eq_zero_iff hn0,
            sub_eq_zero] at hz
          subst hz; simp
        · rw [IsRoot, derivative_pow, derivative_sub, derivative_X, derivative_one]
          simp [zero_pow hn1]
        · have hp0 : ((X - 1 : ℂ[X]) ^ n) ≠ 0 := ((monic_X_sub_C (1 : ℂ)).pow n).ne_zero
          exact (Metric.infDist_zero_of_mem
            ((mem_rootSet_of_ne hp0).mpr (by simp [zero_pow hn0]))).symm
      · have hr1_lt : r < 1 := lt_of_le_of_ne hr1 hr_one
        obtain ⟨m, rfl⟩ := hodd
        have hm : 1 ≤ m := by omega
        obtain ⟨θ, _, hcos⟩ := exists_cos_eq_converseSendovOddCos hm hr0_lt hr1_lt
        exact ⟨converseSendovOddExtremal m θ, (r : ℂ), monic_converseSendovOddExtremal m θ,
          natDegree_converseSendovOddExtremal m θ, converseSendovOddExtremal_rootSet_subset m θ,
          isRoot_derivative_converseSendovOddExtremal hm hr0_lt hr1_lt hcos,
          by simpa [Complex.norm_real] using hr0,
          (infDist_converseSendovOddExtremal hm hr0_lt hr1_lt hcos).symm⟩

end Papers.arxiv_2608_30284
