module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier Gutiérrez, Lorenzo Laneve, Mikel
   Sanz, "Quantum Eigenvalue Transformations for Arbitrary Matrices", arXiv:2604.19688,
   https://arxiv.org/abs/2604.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Maximum Modulus Equivalence and Fejér–Riesz Polynomial Factorization

This module establishes the unit-disk / unit-circle maximum-modulus principle (`main.tex:392`)
and proves the complex Fejér–Riesz polynomial complement theorem under standard Lean axioms,
providing the analytic foundation for the GQSP theorem in `Papers.arxiv_2604_19688.GQSP`.

## Main definitions

* `recipConjPoly`: the degree-`n` reciprocal-conjugate polynomial
  `P*(z) = ∑_{k=0}^n conj(p_{n-k}) z^k`.

## Main results

* `norm_le_one_on_disk_of_circle` and `poly_norm_le_one_on_disk_iff_circle`: maximum-modulus
  equivalence between bounds on `𝕋` and `𝔻` (`main.tex:392`).
* `exists_fejerRiesz_complement`: for any complex polynomial `P` of degree at most `n` with
  `|P(z)| ≤ 1` on `𝕋`, there exists a complex polynomial `Q` of degree at most `n` such that
  `|P(z)|² + |Q(z)|² = 1` on `𝕋`.
-/

public section

namespace Papers.arxiv_2604_19688

open scoped BigOperators

/-! ### Maximum modulus principle on the unit disk (`main.tex:392`) -/

/-- Maximum modulus principle on the unit disk (`main.tex:392`): any function analytic on `𝔻` and
continuous on `closedBall 0 1` bounded by `1` on `𝕋` is bounded by `1` on `closedBall 0 1`. -/
theorem norm_le_one_on_disk_of_circle {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1))
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z‖ ≤ 1 := by
  have hmem : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    exact hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf ?_ hmem
  intro w hw
  rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
  exact hcircle w hw

/-- For a complex polynomial `P`, being bounded by `1` on the open unit disk `𝔻` is equivalent
to being bounded by `1` on the unit circle `𝕋` (`main.tex:392`). -/
theorem poly_norm_le_one_on_disk_iff_circle (P : Polynomial ℂ) :
    (∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) ↔ (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) := by
  constructor
  · intro hdisk z hz
    have hcont : Continuous (fun r : ℝ ↦ ‖P.eval ((r : ℂ) * z)‖) :=
      continuous_norm.comp (P.continuous.comp (by fun_prop))
    have htend : Filter.Tendsto (fun r : ℝ ↦ ‖P.eval ((r : ℂ) * z)‖)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ‖P.eval z‖) := by
      have h1 : Filter.Tendsto (fun r : ℝ ↦ ‖P.eval ((r : ℂ) * z)‖)
          (nhds (1 : ℝ)) (nhds ‖P.eval ((1 : ℂ) * z)‖) := hcont.continuousAt
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), ‖P.eval ((r : ℂ) * z)‖ ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      apply hdisk
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hz, mul_one]
      exact hr.2
    exact le_of_tendsto htend hev
  · intro hcircle z hz
    exact norm_le_one_on_disk_of_circle P.differentiable.diffContOnCl hcircle hz.le

/-! ### Unit-circle polynomial identity and reciprocal-conjugate polynomials -/

private lemma infinite_unit_circle : ({z : ℂ | ‖z‖ = 1}).Infinite := by
  let θ : ℕ → ℝ := fun n ↦ Real.pi / (2 * ((n : ℝ) + 2))
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ Complex.exp ((θ n : ℂ) * Complex.I)) ?_ ?_
  · intro m n hmn
    have him : Real.sin (θ m) = Real.sin (θ n) := by
      have h := congrArg Complex.im hmn
      simpa [Complex.exp_ofReal_mul_I_im] using h
    have hbound : ∀ k : ℕ, θ k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun k ↦ by
      have hpi := Real.pi_pos
      have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < θ k := by positivity
      have hle : Real.pi / (2 * ((k : ℝ) + 2)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact ⟨by linarith, hle⟩
    have heq := Real.injOn_sin (hbound m) (hbound n) him
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmul : 2 * ((m : ℝ) + 2) = 2 * ((n : ℝ) + 2) := by
      have h1 := (div_eq_div_iff (by positivity : (2 * ((m : ℝ) + 2)) ≠ 0)
        (by positivity : (2 * ((n : ℝ) + 2)) ≠ 0)).mp heq
      exact (mul_left_cancel₀ hpi_ne h1).symm
    have hmn_r : (m : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast hmn_r
  · intro n
    rw [Set.mem_ofPred_eq]
    exact Complex.norm_exp_ofReal_mul_I (θ n)

/-- Two complex polynomials agreeing on the unit circle `𝕋` are equal. -/
theorem poly_eq_of_eq_on_unit_circle {P Q : Polynomial ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = Q.eval z) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_roots : ({z : ℂ | ‖z‖ = 1}) ⊆ (P - Q).roots.toFinset := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h z hz, sub_self]
  exact infinite_unit_circle ((P - Q).roots.toFinset.finite_toSet.subset hsub_roots)

private lemma exists_unit_circle_eval_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ P.eval z ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : P = 0 := poly_eq_of_eq_on_unit_circle fun z hz ↦ by
    simp [hall z hz]
  exact hP hzero

private lemma multiset_prod_map_eq_finset_prod_pow {α M : Type*} [DecidableEq α] [CommMonoid M]
    (s : Multiset α) (f : α → M) :
    (s.map f).prod = ∏ a ∈ s.toFinset, f a ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ ha) id, Or.inr⟩
      rw [hfin]
      have ha_mem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.mul_prod_erase _ _ ha_mem, ← Finset.mul_prod_erase _ _ ha_mem,
        ← mul_assoc, ← pow_succ', Multiset.count_cons_self]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx) s]
    · have ha_not : a ∉ s.toFinset := by simpa using ha
      rw [Multiset.toFinset_cons, Finset.prod_insert ha_not, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx)
      rw [Multiset.count_cons_of_ne hxa s]

private lemma multiset_card_eq_sum_count {α : Type*} [DecidableEq α] (s : Multiset α) :
    s.card = ∑ a ∈ s.toFinset, s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, ih]
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ ha) id, Or.inr⟩
      rw [hfin]
      have ha_mem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ ha_mem,
        Multiset.count_cons_self]
      have hrest : ∑ x ∈ s.toFinset.erase a, Multiset.count x (a ::ₘ s) =
          ∑ x ∈ s.toFinset.erase a, Multiset.count x s :=
        Finset.sum_congr rfl fun x hx ↦ Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx) s
      rw [hrest]
      omega
    · have ha_not : a ∉ s.toFinset := by simpa using ha
      rw [Multiset.toFinset_cons, Finset.sum_insert ha_not, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha]
      have hrest : ∑ x ∈ s.toFinset, Multiset.count x (a ::ₘ s) =
          ∑ x ∈ s.toFinset, Multiset.count x s := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx)
        exact Multiset.count_cons_of_ne hxa s
      rw [hrest]
      omega

private lemma mul_conj_ofReal_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, Complex.mul_conj']

private lemma conj_mul_ofReal_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_ofReal_sq]

/-- The degree-`n` reciprocal-conjugate polynomial `P*(z) = ∑_{k=0}^n conj(p_{n-k}) z^k`. -/
noncomputable def recipConjPoly (n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (starRingEnd ℂ (P.coeff (n - k))) * Polynomial.X ^ k

/-- Coefficient formula for `recipConjPoly`. -/
theorem recipConjPoly_coeff (n : ℕ) (P : Polynomial ℂ) (k : ℕ) :
    (recipConjPoly n P).coeff k =
      if k ≤ n then starRingEnd ℂ (P.coeff (n - k)) else 0 := by
  have hsum : (recipConjPoly n P).coeff k =
      ∑ j ∈ Finset.range (n + 1),
        (Polynomial.C (starRingEnd ℂ (P.coeff (n - j))) * Polynomial.X ^ j).coeff k := by
    change (Polynomial.lcoeff ℂ k) (recipConjPoly n P) = _
    rw [recipConjPoly, map_sum]
    rfl
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Ne.symm hbk]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : k ≠ b := by omega
    simp [hne]

/-- Degree bound for `recipConjPoly`. -/
theorem recipConjPoly_natDegree_le (n : ℕ) (P : Polynomial ℂ) :
    (recipConjPoly n P).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [recipConjPoly_coeff]
  have hle : ¬ k ≤ n := by omega
  simp [hle]

private lemma recipConjPoly_eval_of_ne_zero {n : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    (recipConjPoly n P).eval z = z ^ n * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹) := by
  have heval : (recipConjPoly n P).eval z =
      ∑ k ∈ Finset.range (n + 1), starRingEnd ℂ (P.coeff (n - k)) * z ^ k := by
    change (Polynomial.evalRingHom z) (recipConjPoly n P) = _
    rw [recipConjPoly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  rw [heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦ starRingEnd ℂ (P.coeff (n - k)) * z ^ k) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub1 : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := by omega
  rw [hsub1, hsub2, map_mul, map_pow, map_inv₀, Complex.conj_conj]
  have hzpow : z ^ (n - j) = z ^ n * (z⁻¹) ^ j := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero j hz), ← pow_add, Nat.sub_add_cancel hjn]
  rw [hzpow]
  ring

/-- Evaluation of `recipConjPoly n P` on the unit circle `𝕋`. -/
theorem recipConjPoly_eval_of_norm_eq_one {n : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (recipConjPoly n P).eval z = z ^ n * starRingEnd ℂ (P.eval z) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hmul : starRingEnd ℂ z * z = 1 := by
    rw [conj_mul_ofReal_sq, hz]
    norm_num
  have hinv : (starRingEnd ℂ z)⁻¹ = z := inv_eq_of_mul_eq_one_right hmul
  rw [recipConjPoly_eval_of_ne_zero hdeg hz0, hinv]

private lemma recipConjPoly_mul {a b : ℕ} {A B : Polynomial ℂ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    recipConjPoly (a + b) (A * B) = recipConjPoly a A * recipConjPoly b B := by
  refine poly_eq_of_eq_on_unit_circle fun z hz ↦ ?_
  have hAB : (A * B).natDegree ≤ a + b := (Polynomial.natDegree_mul_le).trans (add_le_add hA hB)
  rw [recipConjPoly_eval_of_norm_eq_one hAB hz, Polynomial.eval_mul, Polynomial.eval_mul,
    recipConjPoly_eval_of_norm_eq_one hA hz, recipConjPoly_eval_of_norm_eq_one hB hz,
    map_mul, pow_add]
  ring

private lemma recipConjPoly_pow {k : ℕ} {A : Polynomial ℂ} (hA : A.natDegree ≤ 1) :
    recipConjPoly k (A ^ k) = (recipConjPoly 1 A) ^ k := by
  induction k with
  | zero =>
    ext j
    simp [recipConjPoly_coeff, Polynomial.coeff_one]
  | succ k ih =>
    have hpow : (A ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left k hA)
    rw [pow_succ, pow_succ, recipConjPoly_mul hpow hA, ih]

private lemma recipConjPoly_X_sub_C {r : ℂ} (hr : r ≠ 0) :
    recipConjPoly 1 (Polynomial.X - Polynomial.C r) =
      Polynomial.C (-starRingEnd ℂ r) * (Polynomial.X - Polynomial.C (starRingEnd ℂ r)⁻¹) := by
  have hstar : starRingEnd ℂ r ≠ 0 := by
    intro h
    have h1 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_zero] at h1
    exact hr h1
  ext k
  rw [recipConjPoly_coeff]
  rcases k with _ | _ | k
  · simp [mul_inv_cancel₀ hstar]
  · simp
  · simp [Polynomial.coeff_X]

private lemma even_rootMultiplicity_on_circle {n : ℕ} {P F : Polynomial ℂ}
    (hFne : F ≠ 0) (hFval : ∀ z : ℂ, ‖z‖ = 1 → F.eval z = z ^ n * ((1 - ‖P.eval z‖ ^ 2 : ℝ) : ℂ))
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) {r : ℂ} (hr : ‖r‖ = 1) :
    Even (F.rootMultiplicity r) := by
  by_contra hnot
  have hodd : Odd (F.rootMultiplicity r) := Nat.not_even_iff_odd.mp hnot
  set k := F.rootMultiplicity r
  obtain ⟨G, hFG⟩ := Polynomial.pow_rootMultiplicity_dvd F r
  have hGr : G.eval r ≠ 0 := by
    intro hG0
    obtain ⟨H, hGH⟩ := Polynomial.dvd_iff_isRoot.mpr hG0
    have hdvd : (Polynomial.X - Polynomial.C r) ^ (k + 1) ∣ F := by
      refine ⟨H, ?_⟩
      rw [hFG, hGH, pow_succ]
      ring
    have hle := (Polynomial.le_rootMultiplicity_iff hFne).mpr hdvd
    omega
  let θ₀ : ℝ := Complex.arg r
  have hr_eq : Complex.exp ((θ₀ : ℂ) * Complex.I) = r := by
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul] at h
    exact h
  have hr_ne : r ≠ 0 := by
    intro h; rw [h, norm_zero] at hr; exact zero_ne_one hr
  let z : ℝ → ℂ := fun t ↦ Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)
  let ψ : ℝ → ℂ := fun t ↦
    (z t)⁻¹ ^ n * (Complex.exp (((θ₀ + t / 2 : ℝ) : ℂ) * Complex.I) * (2 * Complex.I)) ^ k *
      G.eval (z t)
  have hz_norm : ∀ t : ℝ, ‖z t‖ = 1 := fun t ↦ Complex.norm_exp_ofReal_mul_I (θ₀ + t)
  have hz_ne : ∀ t : ℝ, z t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  have hdiff : ∀ t : ℝ, z t - r =
      Complex.exp (((θ₀ + t / 2 : ℝ) : ℂ) * Complex.I) * (2 * Complex.I) *
        (Real.sin (t / 2) : ℂ) := by
    intro t
    rw [← hr_eq]
    have hsin : (2 * Complex.I) * (Real.sin (t / 2) : ℂ) =
        Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((t / 2 : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      field_simp [Complex.I_ne_zero]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [mul_assoc, hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · simp only [z]; congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hkey : ∀ t : ℝ,
      ((1 - ‖P.eval (z t)‖ ^ 2 : ℝ) : ℂ) = ((Real.sin (t / 2) : ℝ) ^ k : ℂ) * ψ t := by
    intro t
    have h1 := hFval (z t) (hz_norm t)
    have h2 : F.eval (z t) = (z t - r) ^ k * G.eval (z t) := by
      rw [hFG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [h2, hdiff t, mul_pow] at h1
    have hmul := congrArg ((z t)⁻¹ ^ n * ·) h1
    have hcancel : (z t)⁻¹ ^ n * (z t) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (hz_ne t), one_pow]
    have hmul' : (z t)⁻¹ ^ n * ((Complex.exp (((θ₀ + t / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I)) ^ k * (Real.sin (t / 2) : ℂ) ^ k * G.eval (z t)) =
        ((1 - ‖P.eval (z t)‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = (z t)⁻¹ ^ n * ((z t) ^ n * ((1 - ‖P.eval (z t)‖ ^ 2 : ℝ) : ℂ)) := hmul
        _ = ((z t)⁻¹ ^ n * (z t) ^ n) * ((1 - ‖P.eval (z t)‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = ((1 - ‖P.eval (z t)‖ ^ 2 : ℝ) : ℂ) := by rw [hcancel, one_mul]
    rw [← hmul']
    simp only [ψ]
    push_cast
    ring
  have hψ_cont : Continuous ψ := by
    have hz_cont : Continuous z := by fun_prop
    have hG_cont : Continuous (fun t ↦ G.eval (z t)) := G.continuous.comp hz_cont
    have h1 : Continuous (fun t ↦ (z t)⁻¹ ^ n) := (hz_cont.inv₀ hz_ne).pow n
    have h2 : Continuous (fun t ↦
        (Complex.exp (((θ₀ + t / 2 : ℝ) : ℂ) * Complex.I) * (2 * Complex.I)) ^ k) := by fun_prop
    exact (h1.mul h2).mul hG_cont
  have hψ0_ne : ψ 0 ≠ 0 := by
    simp only [ψ, z, add_zero, zero_div, hr_eq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero n (inv_ne_zero hr_ne))
      (pow_ne_zero k (mul_ne_zero hr_ne (mul_ne_zero two_ne_zero Complex.I_ne_zero)))) hGr
  have hψ_re_pos : 0 ≤ (ψ 0).re := by
    have htend : Filter.Tendsto (fun t : ℝ ↦ (ψ t).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 0).re) :=
      (Complex.continuous_re.comp hψ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ (ψ t).re := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      have hsin_pos : 0 < Real.sin (t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
      have hre := congrArg Complex.re (hkey t)
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.ofReal_pow] at hre
      have hnn : 0 ≤ 1 - ‖P.eval (z t)‖ ^ 2 := by
        have hp := hP (z t) (hz_norm t)
        nlinarith [norm_nonneg (P.eval (z t))]
      have hpow_pos : 0 < (Real.sin (t / 2)) ^ k := pow_pos hsin_pos k
      nlinarith
    exact ge_of_tendsto htend hev
  have hψ_re_neg : (ψ 0).re ≤ 0 := by
    have htend : Filter.Tendsto (fun t : ℝ ↦ (ψ t).re)
        (nhdsWithin 0 (Set.Iio 0)) (nhds (ψ 0).re) :=
      (Complex.continuous_re.comp hψ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio 0), (ψ t).re ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with t ht
      have hsin_neg : Real.sin (t / 2) < 0 := by
        have hpos : 0 < Real.sin (-(t / 2)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, Real.pi_pos])
        rw [Real.sin_neg] at hpos
        linarith
      have hre := congrArg Complex.re (hkey t)
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.ofReal_pow] at hre
      have hnn : 0 ≤ 1 - ‖P.eval (z t)‖ ^ 2 := by
        have hp := hP (z t) (hz_norm t)
        nlinarith [norm_nonneg (P.eval (z t))]
      have hpow_neg : (Real.sin (t / 2)) ^ k < 0 := hodd.pow_neg hsin_neg
      nlinarith
    exact le_of_tendsto htend hev
  have hψ_im : (ψ 0).im = 0 := by
    have htend : Filter.Tendsto (fun t : ℝ ↦ (ψ t).im)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 0).im) :=
      (Complex.continuous_im.comp hψ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (ψ t).im = 0 := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      have hsin_pos : 0 < Real.sin (t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
      have him := congrArg Complex.im (hkey t)
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero,
        ← Complex.ofReal_pow] at him
      have hpow_ne : (Real.sin (t / 2)) ^ k ≠ 0 := (pow_pos hsin_pos k).ne'
      exact (mul_eq_zero.mp him.symm).resolve_left hpow_ne
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact hψ0_ne (Complex.ext (le_antisymm hψ_re_neg hψ_re_pos) hψ_im)

/-- **Fejér–Riesz complement theorem**: for any complex polynomial `P` of degree at most `n`
satisfying `|P(z)| ≤ 1` on the unit circle `𝕋`, there exists a complex polynomial `Q` of degree
at most `n` such that `|P(z)|² + |Q(z)|² = 1` for every `z ∈ 𝕋`. -/
theorem exists_fejerRiesz_complement {n : ℕ} {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ n ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1 := by
  classical
  let F : Polynomial ℂ := Polynomial.X ^ n - P * recipConjPoly n P
  have hFdeg : F.natDegree ≤ 2 * n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_X_pow_le n).trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans
        (by linarith [recipConjPoly_natDegree_le n P])
  have hFval : ∀ z : ℂ, ‖z‖ = 1 → F.eval z = z ^ n * ((1 - ‖P.eval z‖ ^ 2 : ℝ) : ℂ) := by
    intro z hz
    simp only [F, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, recipConjPoly_eval_of_norm_eq_one hdeg hz]
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← mul_conj_ofReal_sq]
    ring
  by_cases hF0 : F = 0
  · refine ⟨0, by simp, fun z hz ↦ ?_⟩
    have hval := hFval z hz
    rw [hF0, Polynomial.eval_zero] at hval
    have hzn : z ^ n ≠ 0 :=
      pow_ne_zero n (by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz)
    have h1 : ((1 - ‖P.eval z‖ ^ 2 : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hval.symm).resolve_left hzn
    have h2 : 1 - ‖P.eval z‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
    simp only [Polynomial.eval_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    linarith
  have hF_self : recipConjPoly (2 * n) F = F := by
    refine poly_eq_of_eq_on_unit_circle fun z hz ↦ ?_
    rw [recipConjPoly_eval_of_norm_eq_one hFdeg hz, hFval z hz, map_mul, map_pow,
      Complex.conj_ofReal]
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [mul_conj_ofReal_sq, hz]; norm_num
    have hpow : z ^ (2 * n) * (starRingEnd ℂ z) ^ n = z ^ n := by
      rw [two_mul, pow_add, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]
    rw [← mul_assoc, hpow]
  -- Step 1: Multiplicity of `0` and degree relation `F.natDegree + m = 2 * n`.
  set m := F.rootMultiplicity 0 with hm_def
  have hcoeff_symm : ∀ j ≤ 2 * n, F.coeff j = starRingEnd ℂ (F.coeff (2 * n - j)) := by
    intro j hj
    have h := congrArg (fun q ↦ q.coeff j) hF_self
    rw [recipConjPoly_coeff] at h
    simp only [hj, ↓reduceIte] at h
    exact h.symm
  have hcoeff_lt_m : ∀ j < m, F.coeff j = 0 := by
    intro j hj
    obtain ⟨G, hFG⟩ := Polynomial.pow_rootMultiplicity_dvd F 0
    simp only [map_zero, sub_zero, ← hm_def] at hFG
    rw [hFG, Polynomial.coeff_X_pow_mul']
    have hnot : ¬ m ≤ j := by omega
    simp [hnot]
  have hcoeff_m_ne : F.coeff m ≠ 0 := by
    intro h0
    obtain ⟨G, hFG⟩ := Polynomial.pow_rootMultiplicity_dvd F 0
    simp only [map_zero, sub_zero, ← hm_def] at hFG
    have hGm : G.coeff 0 = 0 := by
      have hc := congrArg (fun q ↦ q.coeff m) hFG
      rw [Polynomial.coeff_X_pow_mul'] at hc
      simp only [le_refl, ↓reduceIte, Nat.sub_self] at hc
      exact hc.symm.trans h0
    have hGroot : G.IsRoot 0 := by
      rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hGm]
    obtain ⟨H, hGH⟩ := Polynomial.dvd_iff_isRoot.mpr hGroot
    simp only [map_zero, sub_zero] at hGH
    have hdvd : (Polynomial.X - Polynomial.C 0) ^ (m + 1) ∣ F := by
      refine ⟨H, ?_⟩
      simp only [map_zero, sub_zero]
      rw [hFG, hGH, pow_succ]
      ring
    have hle := (Polynomial.le_rootMultiplicity_iff hF0).mpr hdvd
    omega
  have hm_le_deg : m ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_m_ne
  have hdeg_add_m : F.natDegree + m = 2 * n := by
    have hle1 : 2 * n - m ≤ F.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      intro h0
      have h1 := hcoeff_symm m (by omega)
      rw [h0, map_zero] at h1
      exact hcoeff_m_ne h1
    have hle2 : F.natDegree ≤ 2 * n - m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hk2 : k ≤ 2 * n
      · rw [hcoeff_symm k hk2, hcoeff_lt_m (2 * n - k) (by omega), map_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    omega
  -- Step 2: Symmetry of nonzero root multiplicities under `r ↦ (star r)⁻¹`.
  have hmult_inv : ∀ r : ℂ, r ≠ 0 →
      F.rootMultiplicity (starRingEnd ℂ r)⁻¹ = F.rootMultiplicity r := by
    have hle_inv : ∀ r : ℂ, r ≠ 0 →
        F.rootMultiplicity r ≤ F.rootMultiplicity (starRingEnd ℂ r)⁻¹ := by
      intro r hr
      set k := F.rootMultiplicity r
      obtain ⟨G, hFG⟩ := Polynomial.pow_rootMultiplicity_dvd F r
      have hG0 : G ≠ 0 := by
        intro h
        rw [h, mul_zero] at hFG
        exact hF0 hFG
      have hX_ne : (Polynomial.X - Polynomial.C r) ^ k ≠ 0 :=
        pow_ne_zero k (Polynomial.X_sub_C_ne_zero r)
      have hdeg_sum : k + G.natDegree = F.natDegree := by
        have h1 := congrArg Polynomial.natDegree hFG
        rw [Polynomial.natDegree_mul hX_ne hG0, Polynomial.natDegree_pow,
          Polynomial.natDegree_X_sub_C, mul_one] at h1
        exact h1.symm
      have hGdeg : G.natDegree ≤ 2 * n - k := by omega
      have hrec : F = recipConjPoly k ((Polynomial.X - Polynomial.C r) ^ k) *
          recipConjPoly (2 * n - k) G := by
        have hadd : k + (2 * n - k) = 2 * n := by omega
        calc
          F = recipConjPoly (2 * n) F := hF_self.symm
          _ = recipConjPoly (k + (2 * n - k)) ((Polynomial.X - Polynomial.C r) ^ k * G) := by
                rw [hadd, hFG]
          _ = recipConjPoly k ((Polynomial.X - Polynomial.C r) ^ k) *
                recipConjPoly (2 * n - k) G := by
                refine recipConjPoly_mul ?_ hGdeg
                rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hdvd : (Polynomial.X - Polynomial.C (starRingEnd ℂ r)⁻¹) ^ k ∣ F := by
        rw [hrec, recipConjPoly_pow (by simp), recipConjPoly_X_sub_C hr, mul_pow]
        refine ⟨Polynomial.C (-starRingEnd ℂ r) ^ k * recipConjPoly (2 * n - k) G, ?_⟩
        ring
      exact (Polynomial.le_rootMultiplicity_iff hF0).mpr hdvd
    intro r hr
    have hinv_ne : (starRingEnd ℂ r)⁻¹ ≠ 0 := inv_ne_zero (by
      intro h; have h1 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_zero] at h1; exact hr h1)
    have hinv_inv : (starRingEnd ℂ (starRingEnd ℂ r)⁻¹)⁻¹ = r := by simp
    refine le_antisymm ?_ (hle_inv r hr)
    have h := hle_inv (starRingEnd ℂ r)⁻¹ hinv_ne
    rwa [hinv_inv] at h
  -- Step 3: Split `F` over `ℂ` and partition its roots.
  have hsplit : F.Splits := by
    simpa [Polynomial.map_id] using IsAlgClosed.splits_domain (f := RingHom.id ℂ) F
  let S_in : Finset ℂ := F.roots.toFinset.filter (fun r ↦ r ≠ 0 ∧ ‖r‖ < 1)
  let S_eq : Finset ℂ := F.roots.toFinset.filter (fun r ↦ ‖r‖ = 1)
  let S_out : Finset ℂ := F.roots.toFinset.filter (fun r ↦ 1 < ‖r‖)
  let Q₀ : Polynomial ℂ :=
    (∏ r ∈ S_in, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r) *
      (∏ r ∈ S_eq, (Polynomial.X - Polynomial.C r) ^ (F.rootMultiplicity r / 2))
  have hbij : Finset.image (fun r : ℂ ↦ (starRingEnd ℂ r)⁻¹) S_in = S_out := by
    ext w
    simp only [Finset.mem_image, S_in, S_out, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hF0, ← Polynomial.rootMultiplicity_pos hF0]
    constructor
    · rintro ⟨r, ⟨hr_pos, hr0, hr_lt⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rwa [hmult_inv r hr0]
      · rw [norm_inv, Complex.norm_conj]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hr0)).mpr hr_lt
    · rintro ⟨hw_pos, hw_gt⟩
      have hw0 : w ≠ 0 := by
        intro h; rw [h, norm_zero] at hw_gt; linarith
      refine ⟨(starRingEnd ℂ w)⁻¹, ⟨?_, ?_, ?_⟩, by simp⟩
      · rwa [hmult_inv w hw0]
      · exact inv_ne_zero (by
          intro h; have h1 := congrArg (starRingEnd ℂ) h
          simp only [Complex.conj_conj, map_zero] at h1; exact hw0 h1)
      · rw [norm_inv, Complex.norm_conj]
        exact inv_lt_one_of_one_lt₀ hw_gt
  have hinj : Set.InjOn (fun r : ℂ ↦ (starRingEnd ℂ r)⁻¹) (S_in : Set ℂ) := by
    intro a _ b _ hab
    have h1 := congrArg (fun x : ℂ ↦ (starRingEnd ℂ x)⁻¹) hab
    simpa using h1
  have hprod_roots : (F.roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod =
      ∏ r ∈ F.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r := by
    rw [multiset_prod_map_eq_finset_prod_pow]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Polynomial.count_roots]
  have hpart : F.roots.toFinset =
      (F.roots.toFinset.filter (· = 0)) ∪ S_in ∪ S_eq ∪ S_out := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, S_in, S_eq, S_out]
    constructor
    · intro hr
      by_cases h0 : r = 0
      · exact Or.inl (Or.inl (Or.inl ⟨hr, h0⟩))
      · rcases lt_trichotomy ‖r‖ 1 with hlt | heq | hgt
        · exact Or.inl (Or.inl (Or.inr ⟨hr, h0, hlt⟩))
        · exact Or.inl (Or.inr ⟨hr, heq⟩)
        · exact Or.inr ⟨hr, hgt⟩
    · rintro (((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
  have hdisj1 : Disjoint (F.roots.toFinset.filter (· = 0)) S_in := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter, S_in] at h1 h2
    exact h2.2.1 h1.2
  have hdisj2 : Disjoint ((F.roots.toFinset.filter (· = 0)) ∪ S_in) S_eq := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, S_in, S_eq] at h1 h2
    rcases h1 with ⟨_, rfl⟩ | ⟨_, _, hlt⟩
    · norm_num at h2
    · linarith
  have hdisj3 : Disjoint ((F.roots.toFinset.filter (· = 0)) ∪ S_in ∪ S_eq) S_out := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, S_in, S_eq, S_out] at h1 h2
    rcases h1 with (⟨_, rfl⟩ | ⟨_, _, hlt⟩) | ⟨_, heq⟩
    · norm_num at h2
    · linarith
    · linarith
  have hprod_zero :
      ∏ r ∈ F.roots.toFinset.filter (· = 0),
        (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r = Polynomial.X ^ m := by
    by_cases hm0 : m = 0
    · have hemp : F.roots.toFinset.filter (· = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hF0,
          ← Polynomial.rootMultiplicity_pos hF0] at hr
        rw [hr.2, ← hm_def] at hr
        omega
      rw [hemp, hm0, Finset.prod_empty, pow_zero]
    · have hsing : F.roots.toFinset.filter (· = 0) = {0} := by
        ext r
        simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hF0,
          ← Polynomial.rootMultiplicity_pos hF0, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.2
        · rintro rfl
          exact ⟨Nat.pos_of_ne_zero hm0, rfl⟩
      rw [hsing, Finset.prod_singleton, map_zero, sub_zero]
  have hcard_zero :
      ∑ r ∈ F.roots.toFinset.filter (· = 0), F.rootMultiplicity r = m := by
    by_cases hm0 : m = 0
    · have hemp : F.roots.toFinset.filter (· = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hF0,
          ← Polynomial.rootMultiplicity_pos hF0] at hr
        rw [hr.2, ← hm_def] at hr
        omega
      rw [hemp, hm0, Finset.sum_empty]
    · have hsing : F.roots.toFinset.filter (· = 0) = {0} := by
        ext r
        simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hF0,
          ← Polynomial.rootMultiplicity_pos hF0, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.2
        · rintro rfl
          exact ⟨Nat.pos_of_ne_zero hm0, rfl⟩
      rw [hsing, Finset.sum_singleton]
  have hsum_out : ∑ r ∈ S_out, F.rootMultiplicity r = ∑ r ∈ S_in, F.rootMultiplicity r := by
    rw [← hbij, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [S_in, Finset.mem_filter] at hr
    exact hmult_inv r hr.2.1
  have hsum_eq : ∑ r ∈ S_eq, F.rootMultiplicity r =
      2 * ∑ r ∈ S_eq, (F.rootMultiplicity r / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [S_eq, Finset.mem_filter] at hr
    obtain ⟨t, ht⟩ := even_rootMultiplicity_on_circle hF0 hFval hP hr.2
    omega
  have hsum_all : ∑ r ∈ F.roots.toFinset, F.rootMultiplicity r = F.natDegree := by
    rw [hsplit.natDegree_eq_card_roots, multiset_card_eq_sum_count]
    refine Finset.sum_congr rfl fun r _ ↦ (Polynomial.count_roots F).symm
  have hdeg_Q₀_sum :
      (∑ r ∈ S_in, F.rootMultiplicity r) + (∑ r ∈ S_eq, (F.rootMultiplicity r / 2)) = n - m := by
    have htot := hsum_all
    rw [hpart, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      hcard_zero, hsum_out, hsum_eq] at htot
    omega
  have hQ₀_monic : Q₀.Monic :=
    (Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _).mul
      (Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)
  have hQ₀_ne : Q₀ ≠ 0 := hQ₀_monic.ne_zero
  have hQ₀_deg : Q₀.natDegree = n - m := by
    have hdeg1 : (∏ r ∈ S_in, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r).natDegree =
        ∑ r ∈ S_in, F.rootMultiplicity r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hdeg2 : (∏ r ∈ S_eq,
        (Polynomial.X - Polynomial.C r) ^ (F.rootMultiplicity r / 2)).natDegree =
        ∑ r ∈ S_eq, (F.rootMultiplicity r / 2) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hm1 : (∏ r ∈ S_in, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
    have hm2 : (∏ r ∈ S_eq, (Polynomial.X - Polynomial.C r) ^ (F.rootMultiplicity r / 2)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, hdeg1, hdeg2, hdeg_Q₀_sum]
  -- Step 4: Evaluate `F` on `𝕋` in terms of `‖Q₀.eval z‖²`.
  let cConst : ℂ :=
    F.leadingCoeff *
      (∏ r ∈ S_in, (-(starRingEnd ℂ r)⁻¹) ^ F.rootMultiplicity r) *
      (∏ r ∈ S_eq, (-r) ^ (F.rootMultiplicity r / 2))
  have hpair_in : ∀ {z r : ℂ}, ‖z‖ = 1 → r ≠ 0 →
      (z - r) * (z - (starRingEnd ℂ r)⁻¹) =
        (-(starRingEnd ℂ r)⁻¹) * z * ((‖z - r‖ ^ 2 : ℝ) : ℂ) := by
    intro z r hz hr0
    have hstar_r : starRingEnd ℂ r ≠ 0 := by
      intro h; have h1 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_zero] at h1; exact hr0 h1
    have hz_mul : z * starRingEnd ℂ z = 1 := by rw [mul_conj_ofReal_sq, hz]; norm_num
    rw [← mul_conj_ofReal_sq, map_sub]
    field_simp [hstar_r]
    calc
      (z - r) * (z * starRingEnd ℂ r - 1)
        = z ^ 2 * starRingEnd ℂ r - z - r * z * starRingEnd ℂ r + r := by ring
      _ = z ^ 2 * starRingEnd ℂ r - z * (z * starRingEnd ℂ z) -
            r * z * starRingEnd ℂ r + r * (z * starRingEnd ℂ z) := by rw [hz_mul]; ring
      _ = -(z * (z - r) * (starRingEnd ℂ z - starRingEnd ℂ r)) := by ring
  have hpair_eq : ∀ {z r : ℂ}, ‖z‖ = 1 → ‖r‖ = 1 →
      (z - r) ^ 2 = (-r) * z * ((‖z - r‖ ^ 2 : ℝ) : ℂ) := by
    intro z r hz hr
    have hz_mul : z * starRingEnd ℂ z = 1 := by rw [mul_conj_ofReal_sq, hz]; norm_num
    have hr_mul : r * starRingEnd ℂ r = 1 := by rw [mul_conj_ofReal_sq, hr]; norm_num
    rw [← mul_conj_ofReal_sq, map_sub]
    calc
      (z - r) ^ 2 = z ^ 2 * 1 - 2 * z * r + r ^ 2 * 1 := by ring
      _ = z ^ 2 * (r * starRingEnd ℂ r) - 2 * z * r + r ^ 2 * (z * starRingEnd ℂ z) := by
            rw [hz_mul, hr_mul]
      _ = z ^ 2 * (r * starRingEnd ℂ r) - z * r * (z * starRingEnd ℂ z) -
            z * r * (r * starRingEnd ℂ r) + r ^ 2 * (z * starRingEnd ℂ z) := by
            rw [hz_mul, hr_mul]; ring
      _ = -r * z * ((z - r) * (starRingEnd ℂ z - starRingEnd ℂ r)) := by ring
  have hF_eq_cQ : ∀ z : ℂ, ‖z‖ = 1 →
      ((1 - ‖P.eval z‖ ^ 2 : ℝ) : ℂ) = cConst * ((‖Q₀.eval z‖ ^ 2 : ℝ) : ℂ) := by
    intro z hz
    have hF_fact : F = Polynomial.C F.leadingCoeff *
        (Polynomial.X ^ m *
          (∏ r ∈ S_in, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r) *
          (∏ r ∈ S_eq, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r) *
          (∏ r ∈ S_out, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r)) := by
      conv_lhs => rw [hsplit.eq_prod_roots]
      rw [hprod_roots, hpart, Finset.prod_union hdisj3, Finset.prod_union hdisj2,
        Finset.prod_union hdisj1, hprod_zero]
    have hF_eval := congrArg (fun q ↦ q.eval z) hF_fact
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub] at hF_eval
    have hprod_out : ∏ r ∈ S_out, (z - r) ^ F.rootMultiplicity r =
        ∏ r ∈ S_in, (z - (starRingEnd ℂ r)⁻¹) ^ F.rootMultiplicity r := by
      rw [← hbij, Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [S_in, Finset.mem_filter] at hr
      rw [hmult_inv r hr.2.1]
    rw [hprod_out] at hF_eval
    have hcomb_in :
        (∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r) *
          (∏ r ∈ S_in, (z - (starRingEnd ℂ r)⁻¹) ^ F.rootMultiplicity r) =
        (∏ r ∈ S_in, (-(starRingEnd ℂ r)⁻¹) ^ F.rootMultiplicity r) *
          z ^ (∑ r ∈ S_in, F.rootMultiplicity r) *
          ((‖∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, norm_prod, ← Finset.prod_pow,
        Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [S_in, Finset.mem_filter] at hr
      rw [← mul_pow, hpair_in hz hr.2.1, mul_pow, mul_pow, norm_pow]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm 2]
    have hcomb_eq :
        (∏ r ∈ S_eq, (z - r) ^ F.rootMultiplicity r) =
        (∏ r ∈ S_eq, (-r) ^ (F.rootMultiplicity r / 2)) *
          z ^ (∑ r ∈ S_eq, (F.rootMultiplicity r / 2)) *
          ((‖∏ r ∈ S_eq, (z - r) ^ (F.rootMultiplicity r / 2)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.prod_pow_eq_pow_sum, norm_prod, ← Finset.prod_pow,
        Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [S_eq, Finset.mem_filter] at hr
      have h2k : F.rootMultiplicity r = 2 * (F.rootMultiplicity r / 2) := by
        obtain ⟨t, ht⟩ := even_rootMultiplicity_on_circle hF0 hFval hP hr.2; omega
      conv_lhs => rw [h2k, pow_mul]
      rw [hpair_eq hz hr.2, mul_pow, mul_pow, norm_pow]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm 2]
    have hQ₀_norm :
        ((‖Q₀.eval z‖ ^ 2 : ℝ) : ℂ) =
          ((‖∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r‖ ^ 2 : ℝ) : ℂ) *
            ((‖∏ r ∈ S_eq, (z - r) ^ (F.rootMultiplicity r / 2)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Q₀, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, mul_pow,
        Complex.ofReal_mul]
    have hF_eval' : F.eval z = z ^ n * (cConst * ((‖Q₀.eval z‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hF_eval]
      have hrearr :
          F.leadingCoeff *
            (z ^ m * (∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r) *
              (∏ r ∈ S_eq, (z - r) ^ F.rootMultiplicity r) *
              (∏ r ∈ S_in, (z - (starRingEnd ℂ r)⁻¹) ^ F.rootMultiplicity r)) =
          F.leadingCoeff * z ^ m *
            ((∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r) *
              (∏ r ∈ S_in, (z - (starRingEnd ℂ r)⁻¹) ^ F.rootMultiplicity r)) *
            (∏ r ∈ S_eq, (z - r) ^ F.rootMultiplicity r) := by ring
      rw [hrearr, hcomb_in, hcomb_eq, hQ₀_norm]
      have hpow_n : z ^ m * z ^ (∑ r ∈ S_in, F.rootMultiplicity r) *
          z ^ (∑ r ∈ S_eq, (F.rootMultiplicity r / 2)) = z ^ n := by
        rw [← pow_add, ← pow_add, add_assoc, hdeg_Q₀_sum, Nat.add_sub_of_le (by omega)]
      calc
        F.leadingCoeff * z ^ m *
            ((∏ r ∈ S_in, (-(starRingEnd ℂ r)⁻¹) ^ F.rootMultiplicity r) *
              z ^ (∑ r ∈ S_in, F.rootMultiplicity r) *
              ((‖∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r‖ ^ 2 : ℝ) : ℂ)) *
            ((∏ r ∈ S_eq, (-r) ^ (F.rootMultiplicity r / 2)) *
              z ^ (∑ r ∈ S_eq, (F.rootMultiplicity r / 2)) *
              ((‖∏ r ∈ S_eq, (z - r) ^ (F.rootMultiplicity r / 2)‖ ^ 2 : ℝ) : ℂ))
          = (z ^ m * z ^ (∑ r ∈ S_in, F.rootMultiplicity r) *
              z ^ (∑ r ∈ S_eq, (F.rootMultiplicity r / 2))) *
              (cConst * (((‖∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r‖ ^ 2 : ℝ) : ℂ) *
                ((‖∏ r ∈ S_eq, (z - r) ^ (F.rootMultiplicity r / 2)‖ ^ 2 : ℝ) : ℂ))) := by
              simp only [cConst]; ring
        _ = z ^ n * (cConst * (((‖∏ r ∈ S_in, (z - r) ^ F.rootMultiplicity r‖ ^ 2 : ℝ) : ℂ) *
              ((‖∏ r ∈ S_eq, (z - r) ^ (F.rootMultiplicity r / 2)‖ ^ 2 : ℝ) : ℂ))) := by
              rw [hpow_n]
    have hzn : z ^ n ≠ 0 :=
      pow_ne_zero n (by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz)
    exact mul_left_cancel₀ hzn ((hFval z hz).symm.trans hF_eval')
  -- Step 5: Determine `cConst ≥ 0` by evaluating at a non-root of `Q₀` on `𝕋`.
  obtain ⟨z₀, hz₀_norm, hz₀_ne⟩ := exists_unit_circle_eval_ne_zero hQ₀_ne
  have hQ₀_pos : 0 < ‖Q₀.eval z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz₀_ne)
  have hQ₀_neC : ((‖Q₀.eval z₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ₀_pos.ne'
  have hc_eq : cConst = (((1 - ‖P.eval z₀‖ ^ 2) / ‖Q₀.eval z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff hQ₀_neC]
    exact (hF_eq_cQ z₀ hz₀_norm).symm
  have hc_nonneg : 0 ≤ (1 - ‖P.eval z₀‖ ^ 2) / ‖Q₀.eval z₀‖ ^ 2 := by
    refine div_nonneg ?_ hQ₀_pos.le
    have hp := hP z₀ hz₀_norm
    nlinarith [norm_nonneg (P.eval z₀)]
  set cR : ℝ := (1 - ‖P.eval z₀‖ ^ 2) / ‖Q₀.eval z₀‖ ^ 2
  refine ⟨Polynomial.C ((Real.sqrt cR : ℝ) : ℂ) * Q₀, ?_, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
  · intro z hz
    have h1 := hF_eq_cQ z hz
    rw [hc_eq, ← Complex.ofReal_mul] at h1
    have h2 : 1 - ‖P.eval z‖ ^ 2 = cR * ‖Q₀.eval z‖ ^ 2 := Complex.ofReal_injective h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg cR), mul_pow, Real.sq_sqrt hc_nonneg]
    linarith

end Papers.arxiv_2604_19688
