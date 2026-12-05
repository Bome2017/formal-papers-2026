module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24752.Defs
public import Papers.arxiv_2610_24752.Prelims
public import Papers.arxiv_2610_24752.Hardy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Combinatorial Power, Geometric Series, and Discrete Hardy Helpers

Paper-local `ℝ`, `ℝ≥0∞`, Hölder, and discrete weighted Hardy helper estimates used in the
iterative dyadic fat-annuli capacity upper bound (`Theorem 3.8`, `thm0_1.9`,
`main.tex:1346-1359`) of `arxiv-2610.24752`, under standard Lean axioms. Shared coercion/scaling
helpers (`coe_pow_eq_ofReal`, `two_pow_mul_split`) are factored here for the split dyadic files.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section IterativeHardyHelpers

theorem coe_pow_eq_ofReal {c : ℝ≥0} (k : ℕ) :
    (c : ℝ≥0∞) ^ k = ENNReal.ofReal ((c : ℝ) ^ k) := by
  rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]

theorem one_le_cD_at {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X) : 1 ≤ cD :=
  hD.one_le_of_exists_closedBall_pos_ne_top ⟨O, 1, one_pos,
    (measure_ball_pos_of_openPos μ O one_pos).trans_le (measure_mono ball_subset_closedBall),
    measure_closedBall_ne_top_of_bounded⟩

theorem ennreal_mul_inv_le_one (a : ℝ≥0∞) : a * a⁻¹ ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  · by_cases ht : a = ⊤ <;> [simp [ht]; rw [ENNReal.mul_inv_cancel h0 ht]]

theorem two_pow_mul_split {i j : ℕ} (hij : i ≤ j) (r : ℝ) :
    (2 : ℝ) ^ j * r = (2 : ℝ) ^ ((j - i : ℕ) : ℝ) * ((2 : ℝ) ^ i * r) := by
  rw [Real.rpow_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]

theorem two_pow_mul_split_neg {i j : ℕ} (hij : i ≤ j) (r : ℝ) :
    (2 : ℝ) ^ i * r = (2 : ℝ) ^ (-((j - i : ℕ) : ℝ)) * ((2 : ℝ) ^ j * r) := by
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_mul_eq_div,
    eq_div_iff (by positivity), mul_right_comm, ← pow_add, Nat.add_sub_of_le hij]

theorem sum_Icc_add_shift (i n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (i + 1) n, f j = ∑ l ∈ Finset.Icc 1 (n - i), f (i + l) := by
  by_cases hi : i ≤ n
  · exact Finset.sum_bij (fun j _ ↦ j - i)
      (fun _ hj ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hj; Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ ha _ hb h ↦ by
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
      (fun l hl ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hl
        ⟨i + l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun j hj ↦ by congr 1; have := (Finset.mem_Icc.mp hj).1; omega
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]; simp

theorem real_sum_two_pow_inj_le {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hf : Set.InjOn f (s : Set ι)) {α : ℝ} (hα : 0 < α) :
    ∑ k ∈ s, (2 : ℝ) ^ (-(f k : ℝ) * α) ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := by
  let ρ : ℝ := (2 : ℝ) ^ (-α)
  rw [show ∑ k ∈ s, (2 : ℝ) ^ (-(f k : ℝ) * α) = ∑ m ∈ s.image f, ρ ^ m by
    rw [Finset.sum_image (f := fun m ↦ ρ ^ m) hf]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [ρ]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul zero_le_two]
    congr 1; ring]
  exact sum_le_hasSum _ (fun _ _ ↦ pow_nonneg (by positivity) _) (hasSum_geometric_of_lt_one
    (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)))

theorem ennreal_rpow_sum_le_card_rpow {ι : Type*} (s : Finset ι) {N : ℕ}
    (hcard : s.card ≤ N) (f : ι → ℝ≥0∞) {θ : ℝ} (hθ : 0 < θ) :
    (∑ i ∈ s, f i) ^ θ ≤ ENNReal.ofReal ((N : ℝ) ^ θ) * ∑ i ∈ s, f i ^ θ := by
  rcases s.eq_empty_or_nonempty with rfl | _
  · simp [ENNReal.zero_rpow_of_pos hθ]
  have hle : ∀ i ∈ s, f i ≤ (∑ j ∈ s, f j ^ θ) ^ (1 / θ) := fun i hi ↦ by
    rw [show f i = (f i ^ θ) ^ (1 / θ) by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ.ne', ENNReal.rpow_one]]
    exact ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j ↦ f j ^ θ)
      (fun _ _ ↦ zero_le) hi) (one_div_nonneg.mpr hθ.le)
  refine ((ENNReal.rpow_le_rpow ((Finset.sum_le_sum hle).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])) hθ.le).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (Nat.cast_nonneg _) (by exact_mod_cast hcard) hθ.le)) zero_le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul, one_div_mul_cancel hθ.ne',
    ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hθ.le]

theorem ennreal_rpow_add_le_two_rpow {θ : ℝ} (hθ : 0 < θ) (a b : ℝ≥0∞) :
    (a + b) ^ θ ≤ ENNReal.ofReal ((2 : ℝ) ^ θ) * (a ^ θ + b ^ θ) := by
  simpa only [Nat.cast_ofNat, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm] using
    ennreal_rpow_sum_le_card_rpow (Finset.univ : Finset Bool)
      (by decide : (Finset.univ : Finset Bool).card ≤ 2) (fun t ↦ if t then a else b) hθ

theorem real_rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑ i ∈ s, f i) ^ θ ≤ ∑ i ∈ s, f i ^ θ := by
  have h := ennreal_rpow_sum_le_sum_rpow s (fun i ↦ ENNReal.ofReal (f i)) hθ0 hθ1
  rw [← ENNReal.ofReal_sum_of_nonneg hf, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg hf)
    hθ0.le, show ∑ i ∈ s, ENNReal.ofReal (f i) ^ θ = ENNReal.ofReal (∑ i ∈ s, f i ^ θ) by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) _]
      exact Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_rpow_of_nonneg (hf i hi) hθ0.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i hi ↦
    Real.rpow_nonneg (hf i hi) _)).mp h

theorem real_rpow_add_le_two_rpow {θ : ℝ} (hθ : 0 < θ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (a + b) ^ θ ≤ (2 : ℝ) ^ θ * (a ^ θ + b ^ θ) := by
  have h := ennreal_rpow_add_le_two_rpow hθ (ENNReal.ofReal a) (ENNReal.ofReal b)
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) hθ.le,
    ENNReal.ofReal_rpow_of_nonneg ha hθ.le, ENNReal.ofReal_rpow_of_nonneg hb hθ.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

theorem real_sup'_rpow_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 0 < p) :
    (s.sup' hs f) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  have hS : 0 ≤ ∑ i ∈ s, f i ^ p := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) _
  refine (Real.rpow_le_rpow (le_trans (hf _ hs.choose_spec) (Finset.le_sup' f hs.choose_spec))
    (Finset.sup'_le hs f fun i hi ↦ ?_) hp.le).trans_eq
    (by rw [← Real.rpow_mul hS, one_div_mul_cancel hp.ne', Real.rpow_one])
  rw [show f i = (f i ^ p) ^ (1 / p) by
    rw [← Real.rpow_mul (hf i hi), mul_one_div_cancel hp.ne', Real.rpow_one]]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (hf i hi) _) (Finset.single_le_sum
    (f := fun j ↦ f j ^ p) (fun j hj ↦ Real.rpow_nonneg (hf j hj) _) hi) (one_div_nonneg.mpr hp.le)

theorem ennreal_tsum_Sidx_two_pow_le (i₀ : ℕ) {α : ℝ} (hα : 0 < α) (P : ℕ → Prop) :
    ∑' m : {m : ℕ // i₀ ≤ m ∧ P m},
        ENNReal.ofReal ((2 : ℝ) ^ (-((m.1 - i₀ : ℕ) : ℝ) * α)) ≤
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-α))⁻¹ := by
  let ρ : ℝ := (2 : ℝ) ^ (-α)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg zero_le_two _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hs := hasSum_geometric_of_lt_one hρ0 hρ1
  have hinj : Function.Injective (fun m : {m : ℕ // i₀ ≤ m ∧ P m} ↦ m.1 - i₀) :=
    fun a b hab ↦ Subtype.ext (by have := a.2.1; have := b.2.1; dsimp only at hab; omega)
  calc _ = ∑' m : {m : ℕ // i₀ ≤ m ∧ P m}, ENNReal.ofReal (ρ ^ (m.1 - i₀)) :=
        tsum_congr fun m ↦ by
          congr 1; dsimp [ρ]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul zero_le_two]; ring_nf
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (ρ ^ k) :=
        tsum_comp_le_tsum_of_injective hinj (fun k ↦ ENNReal.ofReal (ρ ^ k))
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hρ0 k) hs.summable, hs.tsum_eq]

theorem real_holder_Icc_weight_rpow {r δ : ℝ} (hr1 : 1 < r) (hδ : 0 < δ) (j i : ℕ)
    (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.Icc j i, 0 ≤ f k) :
    (∑ k ∈ Finset.Icc j i, f k) ^ r ≤
      (1 - (2 : ℝ) ^ (-(δ * (r / (r - 1)))))⁻¹ ^ (r - 1) * (2 : ℝ) ^ (-(j : ℝ) * δ * r) *
        ∑ k ∈ Finset.Icc j i, (2 : ℝ) ^ ((k : ℝ) * δ * r) * f k ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr1; have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  let r' : ℝ := r / (r - 1); have hr'0 : 0 < r' := div_pos hr0 hr_sub
  have hconj : Real.HolderConjugate r' r := (Real.holderConjugate_iff.mpr ⟨hr1, by
    dsimp [r']; field_simp [hr0.ne', hr_sub.ne']; ring⟩).symm
  let u : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ) * δ)
  let v : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ ((k : ℝ) * δ) * f k
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by positivity
  have hv0 : ∀ k ∈ Finset.Icc j i, 0 ≤ v k := fun k hk ↦ mul_nonneg (by positivity) (hf k hk)
  have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hu0 k) (hv0 k hk))
    (Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.Icc j i) hconj (fun k _ ↦ hu0 k) hv0) hr0.le
  have hus0 : 0 ≤ ∑ k ∈ Finset.Icc j i, u k ^ r' := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hvs0 : 0 ≤ ∑ k ∈ Finset.Icc j i, v k ^ r :=
    Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (hv0 k hk) _
  have huv_eq : ∑ k ∈ Finset.Icc j i, u k * v k = ∑ k ∈ Finset.Icc j i, f k :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [u, v]
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two,
        show -(k : ℝ) * δ + (k : ℝ) * δ = 0 by ring, Real.rpow_zero, one_mul]
  have hv_sum : ∑ k ∈ Finset.Icc j i, v k ^ r =
      ∑ k ∈ Finset.Icc j i, (2 : ℝ) ^ ((k : ℝ) * δ * r) * f k ^ r :=
    Finset.sum_congr rfl fun k hk ↦ by
      dsimp [v]; rw [Real.mul_rpow (by positivity) (hf k hk), ← Real.rpow_mul zero_le_two]
  rw [huv_eq, Real.mul_rpow (Real.rpow_nonneg hus0 _) (Real.rpow_nonneg hvs0 _),
    ← Real.rpow_mul hus0, ← Real.rpow_mul hvs0, one_div_mul_cancel hr0.ne', Real.rpow_one,
    show 1 / r' * r = r - 1 by dsimp [r']; field_simp [hr0.ne', hr_sub.ne'], hv_sum] at hpow
  have hu_sum : ∑ k ∈ Finset.Icc j i, u k ^ r' ≤
      (1 - (2 : ℝ) ^ (-(δ * r')))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * δ * r') := by
    rw [show ∑ k ∈ Finset.Icc j i, u k ^ r' = (2 : ℝ) ^ (-(j : ℝ) * δ * r') *
        ∑ k ∈ Finset.Icc j i, (2 : ℝ) ^ (-((k - j : ℕ) : ℝ) * (δ * r')) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : (k : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1).symm
      dsimp [u]; rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; rw [hkj]; ring, mul_comm]
    exact mul_le_mul_of_nonneg_right (real_sum_two_pow_inj_le (fun a ha b hb h ↦ by
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
      (mul_pos hδ hr'0)) (by positivity)
  have hu_pow : (∑ k ∈ Finset.Icc j i, u k ^ r') ^ (r - 1) ≤
      (1 - (2 : ℝ) ^ (-(δ * r')))⁻¹ ^ (r - 1) * (2 : ℝ) ^ (-(j : ℝ) * δ * r) := by
    refine (Real.rpow_le_rpow hus0 hu_sum hr_sub.le).trans_eq ?_
    rw [Real.mul_rpow (inv_nonneg.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
        one_lt_two (neg_lt_zero.mpr (mul_pos hδ hr'0)))).le) (by positivity),
      ← Real.rpow_mul zero_le_two]; congr 2; dsimp [r']; field_simp [hr_sub.ne']
  exact hpow.trans (mul_le_mul_of_nonneg_right hu_pow (Finset.sum_nonneg fun k hk ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (hf k hk) _)))

theorem hardy_real_of_tail_and_head {r C₁ C₂ : ℝ} (hr : 1 < r) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (N : ℕ) (u a : ℕ → ℝ) (hu : ∀ n ∈ Finset.Icc 1 N, 0 < u n)
    (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n)
    (htail : ∀ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc k N, u n ≤ C₁ * u k)
    (hhead : ∀ k ∈ Finset.Icc 1 N,
      ∑ n ∈ Finset.Icc 1 k, u n ^ (1 - r / (r - 1)) ≤ C₂ * u k ^ (1 - r / (r - 1))) :
    ∑ n ∈ Finset.Icc 1 N, u n * (∑ k ∈ Finset.Icc 1 n, a k) ^ r ≤
      (r ^ (r - 1) * (r / (r - 1)) * C₁ * C₂ ^ (r - 1)) * ∑ n ∈ Finset.Icc 1 N, u n * a n ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hr_sub : 0 < r - 1 := sub_pos.mpr hr
  let r' : ℝ := r / (r - 1); let A : ℝ := C₁ ^ (1 / r) * C₂ ^ (1 / r')
  rw [mul_assoc _ C₁ _, show C₁ * C₂ ^ (r - 1) = A ^ r by
    dsimp [A]; rw [Real.mul_rpow (Real.rpow_nonneg hC₁.le _) (Real.rpow_nonneg hC₂.le _),
      ← Real.rpow_mul hC₁.le, ← Real.rpow_mul hC₂.le, one_div_mul_cancel hr0.ne', Real.rpow_one,
      show 1 / r' * r = r - 1 by dsimp [r']; field_simp [hr0.ne', hr_sub.ne']]]
  refine discrete_weighted_hardy_fin hr (by positivity) N u u a (fun n hn ↦ (hu n hn).le) hu ha
    fun k hk ↦ ?_
  have huk : 0 < u k := hu k hk
  have hs1 : 0 ≤ ∑ n ∈ Finset.Icc k N, u n := Finset.sum_nonneg fun n hn ↦ (hu n (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩)).le
  have hs2 : 0 ≤ ∑ n ∈ Finset.Icc 1 k, u n ^ (1 - r') := Finset.sum_nonneg fun n hn ↦
    Real.rpow_nonneg (hu n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Finset.mem_Icc.mp hk).2⟩)).le _
  have h1 := (Real.rpow_le_rpow hs1 (htail k hk) (one_div_nonneg.mpr hr0.le)).trans_eq
    (Real.mul_rpow hC₁.le huk.le)
  have h2 := (Real.rpow_le_rpow hs2 (hhead k hk) (one_div_nonneg.mpr
    (div_pos hr0 hr_sub).le)).trans_eq (Real.mul_rpow hC₂.le (Real.rpow_nonneg huk.le _))
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg hs2 _) (by positivity)).trans_eq ?_
  rw [show (C₁ ^ (1 / r) * u k ^ (1 / r)) * (C₂ ^ (1 / r') * (u k ^ (1 - r')) ^ (1 / r')) =
      A * (u k ^ (1 / r) * (u k ^ (1 - r')) ^ (1 / r')) by dsimp [A]; ring,
    ← Real.rpow_mul huk.le, ← Real.rpow_add huk, show 1 / r + (1 - r') * (1 / r') = 0 by
      dsimp [r']; field_simp [hr0.ne', hr_sub.ne']; ring, Real.rpow_zero, mul_one]

theorem hardy_real_of_geom_bounds {r α β : ℝ} (hr : 1 < r) (hα : 0 < α) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (u a : ℕ → ℝ),
      (∀ n ∈ Finset.Icc 1 N, 0 < u n) → (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) →
      (∀ k n, 1 ≤ k → k ≤ n → n ≤ N → u n ≤ u k * (2 : ℝ) ^ (-((n - k : ℕ) : ℝ) * α)) →
      (∀ n k, 1 ≤ n → n ≤ k → k ≤ N → u n ^ (1 - r / (r - 1)) ≤
        u k ^ (1 - r / (r - 1)) * (2 : ℝ) ^ (-((k - n : ℕ) : ℝ) * β)) →
      ∑ n ∈ Finset.Icc 1 N, u n * (∑ k ∈ Finset.Icc 1 n, a k) ^ r ≤
        C * ∑ n ∈ Finset.Icc 1 N, u n * a n ^ r := by
  let C₁ : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹; let C₂ : ℝ := (1 - (2 : ℝ) ^ (-β))⁻¹
  have hC₁ : 0 < C₁ := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_lt_zero.mpr hα)))
  have hC₂ : 0 < C₂ := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_lt_zero.mpr hβ)))
  refine ⟨r ^ (r - 1) * (r / (r - 1)) * C₁ * C₂ ^ (r - 1), by positivity,
    fun N u a hu ha hup hdn ↦ hardy_real_of_tail_and_head hr hC₁ hC₂ N u a hu ha
      (fun k hk ↦ ((Finset.sum_le_sum fun n hn ↦ hup k n (Finset.mem_Icc.mp hk).1
        (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).trans_eq
        (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left (real_sum_two_pow_inj_le
        (fun a ha b hb h ↦ by have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1
                              omega) hα) (hu k hk).le).trans_eq (mul_comm _ _)))
      (fun k hk ↦ ((Finset.sum_le_sum fun n hn ↦ hdn n k (Finset.mem_Icc.mp hn).1
        (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hk).2).trans_eq
        (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left (real_sum_two_pow_inj_le
        (fun a ha b hb h ↦ by have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2
                              omega) hβ) (Real.rpow_nonneg (hu k hk).le _)).trans_eq
        (mul_comm _ _)))⟩

theorem hardy_real_of_geom_decay {p α : ℝ} (hp1 : 1 < p) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) →
      ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(n : ℝ) * α) * (∑ k ∈ Finset.Icc 1 n, a k) ^ p ≤
        C * ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(n : ℝ) * α) * a n ^ p := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨C, hC, hH⟩ := hardy_real_of_geom_bounds hp1 hα (div_pos hα hp_sub)
  refine ⟨C, hC, fun N a ha ↦ hH N (fun n ↦ (2 : ℝ) ^ (-(n : ℝ) * α)) a (fun _ _ ↦ by positivity)
    ha (fun k n _ hkn _ ↦ le_of_eq (by
      have h : (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hkn).symm
      rw [← Real.rpow_add zero_lt_two]; congr 1; rw [h]; ring))
    (fun n k _ hnk _ ↦ by
      have h : (k : ℝ) = (n : ℝ) + ((k - n : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hnk).symm
      have hfn : ∀ m : ℕ, ((2 : ℝ) ^ (-(m : ℝ) * α)) ^ (1 - p / (p - 1)) =
          (2 : ℝ) ^ ((m : ℝ) * (α / (p - 1))) := fun m ↦ by
        rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp [hp_sub.ne']; ring
      rw [hfn, hfn]; refine le_of_eq ?_; rw [← Real.rpow_add zero_lt_two]; congr 1; rw [h]; ring)⟩

theorem hardy_real_of_tail_decay {p C_DT : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (w a : ℕ → ℝ),
      (∀ n ∈ Finset.Icc 1 N, 0 < w n) → (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) →
      (∀ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc k N, w n ≤ C_DT * w k) →
      ∑ n ∈ Finset.Icc 1 N, w n * (∑ k ∈ Finset.Icc 1 n, a k) ^ p ≤
        C * ∑ n ∈ Finset.Icc 1 N, w n * a n ^ p := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; let C' : ℝ := max C_DT 2
  have hC'_pos : 0 < C' := by positivity
  let ρ : ℝ := 1 - C'⁻¹
  have hρ_pos : 0 < ρ := by
    have : C'⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (le_max_right _ _)
    dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [inv_pos.mpr hC'_pos]
  let r₀ : ℝ := ρ ^ (1 / (p - 1))
  have hr₀_pos : 0 ≤ r₀ := Real.rpow_nonneg hρ_pos.le _
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one hρ_pos.le hρ_lt (one_div_pos.mpr hp_sub)
  let C₂ : ℝ := C' ^ (1 / (p - 1)) * (1 - r₀)⁻¹
  refine ⟨p ^ (p - 1) * (p / (p - 1)) * C' * C₂ ^ (p - 1), by positivity,
    fun N w a hw ha htail ↦ hardy_real_of_tail_and_head hp1 hC'_pos
      (mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr₀_lt))) N w a hw ha
      (fun k hk ↦ (htail k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw k hk).le))
      fun k hk ↦ ?_⟩
  let S : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Icc m N, w n
  have hS_tail : ∀ m ∈ Finset.Icc 1 N, S m ≤ C' * w m := fun m hm ↦
    (htail m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw m hm).le)
  have hS_iter : ∀ d i, 1 ≤ i → i + d ≤ N → S (i + d) ≤ ρ ^ d * S i := fun d ↦ by
    induction d with
    | zero => intro _ _ _; simp
    | succ d ih =>
      intro i hi hid
      have hsplit : S (i + d) = w (i + d) + S (i + d + 1) := by
        dsimp [S]; rw [show Finset.Icc (i + d) N = insert (i + d) (Finset.Icc (i + d + 1) N) by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hw_lb : C'⁻¹ * S (i + d) ≤ w (i + d) := by
        rw [inv_mul_eq_div, div_le_iff₀' hC'_pos]
        exact hS_tail (i + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      calc S (i + (d + 1)) = S (i + d + 1) := by rw [Nat.add_assoc]
        _ ≤ ρ * S (i + d) := by dsimp [ρ]; linarith
        _ ≤ ρ * (ρ ^ d * S i) := mul_le_mul_of_nonneg_left (ih i hi (by omega)) hρ_pos.le
        _ = ρ ^ (d + 1) * S i := by rw [pow_succ']; ring
  have hw_neg : ∀ i ∈ Finset.Icc 1 k,
      w i ^ (1 - p / (p - 1)) ≤ C' ^ (1 / (p - 1)) * r₀ ^ (k - i) * w k ^ (1 - p / (p - 1)) := by
    intro i hi; obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    have hi_mem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hi1, hik.trans (Finset.mem_Icc.mp hk).2⟩
    have hwk_le : w k ≤ (C' * ρ ^ (k - i)) * w i := by
      have hwkS : w k ≤ S k := Finset.single_le_sum (f := w) (fun n hn ↦
        (hw n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hn).1,
          (Finset.mem_Icc.mp hn).2⟩)).le) (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hk).2⟩)
      have hiter := hS_iter (k - i) i hi1 (by have := (Finset.mem_Icc.mp hk).2; omega)
      rw [Nat.add_sub_of_le hik] at hiter
      exact hwkS.trans (hiter.trans ((mul_le_mul_of_nonneg_left (hS_tail i hi_mem)
        (pow_nonneg hρ_pos.le _)).trans_eq (by ring)))
    have he : 1 - p / (p - 1) = -(1 / (p - 1)) := by field_simp [hp_sub.ne']; ring
    have hrp := Real.rpow_le_rpow_of_nonpos (z := 1 - p / (p - 1)) (hw k hk) hwk_le
      (by rw [he]; linarith [one_div_pos.mpr hp_sub])
    rw [Real.mul_rpow (by positivity) (hw i hi_mem).le] at hrp
    have hmul := mul_le_mul_of_nonneg_left hrp
      (by positivity : 0 ≤ (C' * ρ ^ (k - i)) ^ (1 / (p - 1)))
    rw [← mul_assoc, ← Real.rpow_add (by positivity), he, add_neg_cancel, Real.rpow_zero, one_mul,
      Real.mul_rpow hC'_pos.le (pow_nonneg hρ_pos.le _), ← Real.rpow_natCast ρ (k - i),
      ← Real.rpow_mul hρ_pos.le, mul_comm ((k - i : ℕ) : ℝ), Real.rpow_mul hρ_pos.le,
      Real.rpow_natCast] at hmul
    rw [he]
    exact hmul.trans_eq (by dsimp [r₀])
  have hsum_r₀ : ∑ i ∈ Finset.Icc 1 k, r₀ ^ (k - i) ≤ (1 - r₀)⁻¹ := by
    rw [← Finset.sum_image (f := fun m ↦ r₀ ^ m) fun a ha b hb h ↦ by
      have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega]
    exact sum_le_hasSum _ (fun _ _ ↦ pow_nonneg hr₀_pos _)
      (hasSum_geometric_of_lt_one hr₀_pos hr₀_lt)
  calc ∑ i ∈ Finset.Icc 1 k, w i ^ (1 - p / (p - 1))
    _ ≤ C' ^ (1 / (p - 1)) * w k ^ (1 - p / (p - 1)) * ∑ i ∈ Finset.Icc 1 k, r₀ ^ (k - i) := by
      refine (Finset.sum_le_sum hw_neg).trans_eq ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C₂ * w k ^ (1 - p / (p - 1)) := (mul_le_mul_of_nonneg_left hsum_r₀
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hw k hk).le _))).trans_eq (by dsimp [C₂]; ring)

theorem hardy_real_of_monotone_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p qR : ℝ} (hs0 : 0 < s) (hp1 : 1 < p) (hq0 : 0 < qR) (hqp : qR < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (N : ℕ) (a : ℕ → ℝ), 0 < r → (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) →
      ∑ n ∈ Finset.Icc 1 N, μ.real (ball O ((2 : ℝ) ^ n * r)) ^ (1 - p / qR) *
          ((2 : ℝ) ^ n * r) ^ (-(s * p)) * (∑ k ∈ Finset.Icc 1 n, a k) ^ (p / qR) ≤
        C * ∑ n ∈ Finset.Icc 1 N, μ.real (ball O ((2 : ℝ) ^ n * r)) ^ (1 - p / qR) *
          ((2 : ℝ) ^ n * r) ^ (-(s * p)) * a n ^ (p / qR) := by
  let rexp : ℝ := p / qR; have hrexp : 1 < rexp := (one_lt_div hq0).mpr hqp
  have hp_sub : 0 < p - qR := sub_pos.mpr hqp; have hsp : 0 < s * p := mul_pos hs0 (by linarith)
  let β : ℝ := s * p * qR / (p - qR)
  obtain ⟨C, hC, hH⟩ := hardy_real_of_geom_bounds hrexp hsp (by positivity : 0 < β)
  refine ⟨C, hC, fun r N a hr ha ↦ ?_⟩
  let B : ℕ → Set X := fun n ↦ ball O ((2 : ℝ) ^ n * r)
  let u : ℕ → ℝ := fun n ↦ μ.real (B n) ^ (1 - p / qR) * ((2 : ℝ) ^ n * r) ^ (-(s * p))
  have hB_pos : ∀ n, 0 < μ.real (B n) := fun n ↦ measureReal_ball_pos μ O (by positivity)
  have hB_mono : ∀ {a b : ℕ}, a ≤ b → μ.real (B a) ≤ μ.real (B b) := fun hab ↦
    measureReal_mono (ball_subset_ball (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two hab) hr.le)) measure_ball_ne_top_of_bounded
  refine hH N u a (fun n _ ↦ mul_pos (Real.rpow_pos_of_pos (hB_pos n) _) (by positivity)) ha
    (fun k n _ hkn _ ↦ ?_) (fun n k _ hnk _ ↦ ?_)
  · have hμ := Real.rpow_le_rpow_of_nonpos (hB_pos k) (hB_mono hkn) (sub_nonpos.mpr hrexp.le)
    dsimp [u]
    rw [show ((2 : ℝ) ^ n * r) ^ (-(s * p)) =
        ((2 : ℝ) ^ k * r) ^ (-(s * p)) * (2 : ℝ) ^ (-((n - k : ℕ) : ℝ) * (s * p)) by
      rw [two_pow_mul_split hkn r, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, mul_neg, neg_mul, mul_comm]]
    exact (mul_le_mul_of_nonneg_right hμ (by positivity)).trans_eq (by ring)
  · have hun_pow : ∀ m, u m ^ (1 - rexp / (rexp - 1)) = μ.real (B m) * ((2 : ℝ) ^ m * r) ^ β :=
      fun m ↦ by
        have h1r' : 1 - rexp / (rexp - 1) = -(qR / (p - qR)) := by
          dsimp [rexp]; field_simp [hq0.ne', hp_sub.ne']; ring
        dsimp [u]; rw [Real.mul_rpow (Real.rpow_nonneg (hB_pos m).le _) (by positivity),
          ← Real.rpow_mul (hB_pos m).le, show (1 - p / qR) * (1 - rexp / (rexp - 1)) = 1 by
            rw [h1r']; field_simp [hq0.ne', hp_sub.ne']; ring, Real.rpow_one,
          ← Real.rpow_mul (by positivity), show -(s * p) * (1 - rexp / (rexp - 1)) = β by
            rw [h1r']; dsimp [β]; field_simp [hp_sub.ne']]
    rw [hun_pow n, hun_pow k, two_pow_mul_split_neg hnk r,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two]
    exact (mul_le_mul_of_nonneg_right (hB_mono hnk) (by positivity)).trans_eq (by ring)

end IterativeHardyHelpers

end Papers.arxiv_2610_24752

end
