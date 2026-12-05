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
public import Papers.arxiv_2610_24752.Lipschitz
public import Papers.arxiv_2610_24752.FatAnnuliUpper
public import Papers.arxiv_2610_24752.ThinAnnuli

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Fractional Sobolev Energy Bounds for Ball Indicator Functions

This module formalizes `Lemma 4.6` (`lem0_6.10`, `main.tex:1851-1893`) of `arxiv-2610.24752` under
standard Lean axioms: under upper `η`-annular decay with `s * p < η` (and the dyadic tail condition
`(D2)` when `p < q ≤ ∞`), the indicator function of every ball `ball O r` (`r > 0`) satisfies
`[1_{ball O r}]_{W^s_{p,q}(X)}^p ≲ μ (ball O r) / r ^ (s * p)`, and in particular belongs to
`Ẇ^s_{p,q}(X)`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section IndicatorEnergy

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma one_le_cD_ind {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (x₀ : X) : 1 ≤ cD :=
  hD.one_le_of_exists_closedBall_pos_ne_top ⟨x₀, 1, one_pos, (measure_ball_pos_of_openPos μ x₀
    one_pos).trans_le (measure_mono ball_subset_closedBall), measure_closedBall_ne_top_of_bounded⟩

private lemma coe_pow_eq_ofReal_ind (c : ℝ≥0) (k : ℕ) :
    (c : ℝ≥0∞) ^ k = ENNReal.ofReal ((c : ℝ) ^ k) := by
  rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]

private lemma ofReal_rpow_inv_ind {x y : ℝ} (hx : 0 < x) :
    (ENNReal.ofReal (x ^ y))⁻¹ = ENNReal.ofReal (x ^ (-y)) := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx _), Real.rpow_neg hx.le]

private lemma ofReal_half_mul_rpow_inv_ind {R : ℝ} (hR : 0 < R) (α : ℝ) :
    (ENNReal.ofReal (((1 / 2 : ℝ) * R) ^ α))⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ α) * ENNReal.ofReal R ^ (-α) := by
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [Real.mul_rpow (by positivity) hR.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    Real.inv_rpow zero_le_two, mul_inv, inv_inv, ← Real.rpow_neg hR.le]

private lemma two_pow_rpow_comm_ind (a : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := by
  rw [← Real.rpow_natCast 2, ← Real.rpow_natCast ((2 : ℝ) ^ a), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul zero_le_two, mul_comm]

omit [PseudoMetricSpace X] in
private lemma setLIntegral_le_mul_const_ind {μ : Measure X} {S : Set X} {g : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hpt : ∀ x ∈ S, g x ≤ c) : ∫⁻ x in S, g x ∂μ ≤ c * μ S :=
  (setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hpt)).trans_eq
    (setLIntegral_const _ _)

private lemma exists_dyadic_compl_index_ind {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    ∃ j : ℕ, (2 : ℝ) ^ j * R ≤ t ∧ t < (2 : ℝ) ^ (j + 1) * R := by
  classical
  have hex : ∃ m : ℕ, t < (2 : ℝ) ^ m * R :=
    let ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / R) one_lt_two; ⟨m, (div_lt_iff₀ hR).mp hm⟩
  let k := Nat.find hex; have hk_lt : t < (2 : ℝ) ^ k * R := Nat.find_spec hex
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) fun h0 ↦ by
    rw [h0, pow_zero, one_mul] at hk_lt; linarith
  exact ⟨j, not_lt.mp fun hlt ↦ Nat.find_min hex (by change j < k; omega) hlt,
    by simpa [hj] using hk_lt⟩

private lemma exists_half_pow_mul_lt_ind {R t : ℝ} (ht0 : 0 < t) :
    ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * R < t := by
  rcases le_or_gt R 0 with hR | hR; · exact ⟨0, by nlinarith⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / t) one_lt_two
  have hlt : (1 / 2 : ℝ) ^ m * R < t := by
    rw [one_div, inv_pow, inv_mul_lt_iff₀ (by positivity)]; exact (div_lt_iff₀ ht0).mp hm
  exact ⟨m, by rw [pow_succ']; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]⟩

private lemma exists_half_pow_lt_le_ind {R t : ℝ} (ht0 : 0 < t) (htR : t ≤ R) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * R < t ∧ t ≤ (1 / 2 : ℝ) ^ j * R := by
  classical
  have hex := exists_half_pow_mul_lt_ind (R := R) ht0; let j := Nat.find hex
  refine ⟨j, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hj; · simpa [hj0] using htR
  have hmin : ¬ (1 / 2 : ℝ) ^ (j - 1 + 1) * R < t := Nat.find_min hex (by omega)
  rwa [Nat.sub_add_cancel hj, not_lt] at hmin

private lemma exists_half_pow_le_lt_ind {R t : ℝ} (ht0 : 0 < t) (htR : t < R) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * R ≤ t ∧ t < (1 / 2 : ℝ) ^ j * R := by
  classical
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * R ≤ t :=
    (exists_half_pow_mul_lt_ind (R := R) ht0).imp fun _ hm ↦ hm.le
  let j := Nat.find hex; refine ⟨j, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hj; · simpa [hj0] using htR
  have hmin : ¬ (1 / 2 : ℝ) ^ (j - 1 + 1) * R ≤ t := Nat.find_min hex (by omega)
  rwa [Nat.sub_add_cancel hj, not_le] at hmin

private lemma half_pow_sub_eq_rpow_neg_ind (η : ℝ) (j : ℕ) :
    ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1)) ^ η = ((2 : ℝ) ^ (-η)) ^ (j + 1) := by
  rw [show (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1))⁻¹ by
    simp only [one_div, inv_pow]; rw [pow_succ']; ring,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), two_pow_rpow_comm_ind]

private lemma fracInner_rpow_le_of_dist_ge_ind [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : X → ℝ} {A : Set X} {x : X} {d : ℝ}, 0 < d →
      (∀ y ∉ A, u y = u x) → (∀ y, |u x - u y| ≤ 1) → (∀ y ∈ A, d ≤ dist x y) →
      (fracInner μ s q u x) ^ p ≤ ENNReal.ofReal (C * d ^ (-(s * p))) := by
  obtain ⟨C_Lip, hC_Lip, hLip⟩ := exists_fracInner_le_of_lipschitz hD hs0 hs1 hq
  refine ⟨C_Lip ^ p, Real.rpow_pos_of_pos hC_Lip _, fun {u A x d} hd hu_eq hu_bd hd_ge ↦ ?_⟩
  let w : X → ℝ := fun y ↦ min 1 (d⁻¹ * dist x y)
  have hdiff : ∀ y, |u x - u y| ≤ |w x - w y| := fun y ↦ by
    by_cases hyA : y ∈ A
    · have h1 : 1 ≤ d⁻¹ * dist x y := by rw [← div_eq_inv_mul, one_le_div hd]; exact hd_ge y hyA
      simpa [w, min_eq_left h1] using hu_bd y
    · simp [hu_eq y hyA]
  have hinner : fracInner μ s q u x ≤ fracInner μ s q w x := by
    by_cases htop : q = ⊤
    · subst htop; rw [fracInner_top, fracInner_top]
      refine essSup_mono_ae (Eventually.of_forall fun y ↦ ?_); dsimp only; split_ifs
      · exact le_rfl
      · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hdiff y) (by positivity))
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      rw [fracInner_of_ne_top _ _ htop, fracInner_of_ne_top _ _ htop]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (one_div_nonneg.mpr hqr.le)
      by_cases hxy : dist x y = 0; · simp [fracKernel_def, hxy]
      have hdp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      rw [fracKernel_of_dist_pos hqr hdp, fracKernel_of_dist_pos hqr hdp]
      exact ENNReal.div_le_div_right
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hdiff y) hqr.le)) _
  have hw_lip : ∀ y z, |w y - w z| ≤ d⁻¹ * dist y z := fun y z ↦
    (by simpa using abs_min_sub_min_le_max 1 (d⁻¹ * dist x y) 1 (d⁻¹ * dist x z) :
      |w y - w z| ≤ |d⁻¹ * dist x y - d⁻¹ * dist x z|).trans (by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_comm] using abs_dist_sub_le y z x)
        (inv_pos.mpr hd).le)
  refine (ENNReal.rpow_le_rpow (hinner.trans (hLip (inv_pos.mpr hd).le hw_lip
    (fun y ↦ ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩) x)) hp0.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hC_Lip.le (by positivity),
    ← Real.rpow_mul (by positivity), Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]

private lemma fracInner_rpow_half_pow_le_ind {μ : Measure X} {s p : ℝ} {q : ℝ≥0∞} {C_d r : ℝ}
    (hC_d : 0 < C_d) (hr : 0 < r) {u : X → ℝ} (A : Set X) {x : X} {j : ℕ}
    (hdist_bd : ∀ {u : X → ℝ} {A : Set X} {x : X} {d : ℝ}, 0 < d →
      (∀ y ∉ A, u y = u x) → (∀ y, |u x - u y| ≤ 1) → (∀ y ∈ A, d ≤ dist x y) →
      (fracInner μ s q u x) ^ p ≤ ENNReal.ofReal (C_d * d ^ (-(s * p))))
    (hu_eq : ∀ y ∉ A, u y = u x) (hu_bd : ∀ y, |u x - u y| ≤ 1)
    (hd_ge : ∀ y ∈ A, (1 / 2 : ℝ) ^ (j + 1) * r ≤ dist x y) :
    (fracInner μ s q u x) ^ p ≤ ENNReal.ofReal
      (C_d * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) * (ENNReal.ofReal (r ^ (s * p)))⁻¹ := by
  let d : ℝ := (1 / 2 : ℝ) ^ (j + 1) * r
  have hd_pos : 0 < d := by positivity
  refine (hdist_bd hd_pos hu_eq hu_bd hd_ge).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _), ← ENNReal.ofReal_mul (by positivity)]
  have hpow_eq : d ^ (-(s * p)) = ((2 : ℝ) ^ (s * p)) ^ (j + 1) * (r ^ (s * p))⁻¹ := by
    dsimp [d]; rw [Real.rpow_neg hd_pos.le, Real.mul_rpow (by positivity) hr.le, mul_inv,
      show (1 / 2 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1))⁻¹ by simp only [one_div, inv_pow],
      Real.inv_rpow (by positivity), inv_inv, two_pow_rpow_comm_ind, mul_comm]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); rw [hpow_eq]; ring

private lemma lintegral_dyadic_decay_sum_ind {μ : Measure X} {O : X} {s p η r A₀ B₀ : ℝ}
    (hη : s * p < η) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) {U : Set X} {S : ℕ → Set X} {g : X → ℝ≥0∞}
    (hcov : U ⊆ ⋃ j : ℕ, S j)
    (hμ_S : ∀ j : ℕ, μ (S j) ≤ ENNReal.ofReal (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1)) * μ (ball O r))
    (hpt : ∀ j : ℕ, ∀ x ∈ S j, g x ≤
      ENNReal.ofReal (B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) * (ENNReal.ofReal (r ^ (s * p)))⁻¹) :
    ∫⁻ x in U, g x ∂μ ≤ ENNReal.ofReal
      (B₀ * A₀ * (2 : ℝ) ^ (s * p - η) * (1 - (2 : ℝ) ^ (s * p - η))⁻¹) *
        (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  have h2_lt : (2 : ℝ) ^ (s * p - η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hη)
  have h1_pos : 0 < 1 - (2 : ℝ) ^ (s * p - η) := sub_pos.mpr h2_lt
  have hsumb := hasSum_geometric_of_lt_one (by positivity) h2_lt
  have htsum_eq : ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (s * p - η)) ^ j) =
      ENNReal.ofReal (1 - (2 : ℝ) ^ (s * p - η))⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by positivity) k) hsumb.summable,
      hsumb.tsum_eq]
  have hterm : ∀ j : ℕ, ∫⁻ x in S j, g x ∂μ ≤
      (ENNReal.ofReal (B₀ * A₀ * (2 : ℝ) ^ (s * p - η)) *
        (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) *
        ENNReal.ofReal (((2 : ℝ) ^ (s * p - η)) ^ j) := fun j ↦ by
    have hcomb : B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1) * (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1)) =
        B₀ * A₀ * (2 : ℝ) ^ (s * p - η) * ((2 : ℝ) ^ (s * p - η)) ^ j := by
      rw [pow_succ', pow_succ', show B₀ * ((2 : ℝ) ^ (s * p) * ((2 : ℝ) ^ (s * p)) ^ j) *
          (A₀ * ((2 : ℝ) ^ (-η) * ((2 : ℝ) ^ (-η)) ^ j)) = B₀ * A₀ * ((2 : ℝ) ^ (s * p) *
          (2 : ℝ) ^ (-η)) * (((2 : ℝ) ^ (s * p) * (2 : ℝ) ^ (-η)) ^ j) by ring,
        ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
    refine ((setLIntegral_le_mul_const_ind (hpt j)).trans (mul_le_mul_right (hμ_S j) _)).trans_eq
      ?_
    rw [div_eq_mul_inv (μ (ball O r)), show ENNReal.ofReal (B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) *
        (ENNReal.ofReal (r ^ (s * p)))⁻¹ * (ENNReal.ofReal (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1)) *
        μ (ball O r)) = (ENNReal.ofReal (B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) *
        ENNReal.ofReal (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1))) *
        (μ (ball O r) * (ENNReal.ofReal (r ^ (s * p)))⁻¹) by ring,
      ← ENNReal.ofReal_mul (by positivity), hcomb, ENNReal.ofReal_mul (by positivity)]; ring
  refine ((lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans
    (tsum_le_tsum hterm))).trans_eq ?_
  rw [ENNReal.tsum_mul_left, htsum_eq, mul_comm _ (ENNReal.ofReal _⁻¹), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h1_pos.le)]; congr 2; ring

private lemma indicator_ball_inner_le [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {η : ℝ} (c_A : ℝ) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞}
    (hq : 0 < q) (hη : s * p < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X), HasUpperAnnularDecay μ O η c_A → ∀ {r : ℝ}, 0 < r →
      ∫⁻ x in ball O r, (fracInner μ s q ((ball O r).indicator fun _ ↦ (1 : ℝ)) x) ^ p ∂μ ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  obtain ⟨C_d, hC_d, hdist_bd⟩ := fracInner_rpow_le_of_dist_ge_ind hD hs0 hs1 hp0 hq
  let c_A' : ℝ := max c_A 1
  have hcA' : 0 < c_A' := zero_lt_one.trans_le (le_max_right _ _)
  let K_geo : ℝ := (2 : ℝ) ^ (s * p - η) * (1 - (2 : ℝ) ^ (s * p - η))⁻¹
  have hK_geo : 0 < K_geo := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hη))))
  refine ⟨C_d * c_A' * K_geo, by positivity, fun O hA {r} hr ↦ ?_⟩
  obtain ⟨_, _, hA_dec⟩ := hasUpperAnnularDecay_iff.mp hA
  let u : X → ℝ := (ball O r).indicator fun _ ↦ (1 : ℝ)
  let S : ℕ → Set X := fun j ↦
    ball O (r - (1 / 2 : ℝ) ^ (j + 1) * r) \ ball O (r - (1 / 2 : ℝ) ^ j * r)
  have hcov : ball O r ⊆ ⋃ j : ℕ, S j := fun x hx ↦ by
    obtain ⟨j, _, _⟩ := exists_half_pow_lt_le_ind (R := r)
      (sub_pos.mpr (by simpa [mem_ball, dist_comm] using hx)) (sub_le_self r dist_nonneg)
    exact mem_iUnion.mpr ⟨j, by
      rw [Set.mem_sdiff, mem_ball, mem_ball, dist_comm]; exact ⟨by linarith, by linarith⟩⟩
  have hμ_S : ∀ j : ℕ, μ (S j) ≤ ENNReal.ofReal (c_A' * ((2 : ℝ) ^ (-η)) ^ (j + 1)) *
      μ (ball O r) := fun j ↦ by
    have hdec := hA_dec hr (δ₁ := (1 / 2 : ℝ) ^ (j + 1)) (δ₂ := (1 / 2 : ℝ) ^ j) (by positivity)
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j))
      (pow_le_one₀ (by positivity) (by norm_num))
    rw [half_pow_sub_eq_rpow_neg_ind] at hdec
    exact hdec.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left c_A 1)
        (pow_nonneg (Real.rpow_nonneg zero_le_two _) _))) _)
  have hpt : ∀ j : ℕ, ∀ x ∈ S j, (fracInner μ s q u x) ^ p ≤
      ENNReal.ofReal (C_d * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) * (ENNReal.ofReal (r ^ (s * p)))⁻¹ :=
    fun j x hx ↦ by
      have hx_lt : dist O x < r - (1 / 2 : ℝ) ^ (j + 1) * r := by
        simpa [S, mem_ball, dist_comm] using hx.1
      have hx_B : x ∈ ball O r := by
        rw [mem_ball, dist_comm]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) * r by positivity]
      have hux : u x = 1 := indicator_of_mem hx_B _
      refine fracInner_rpow_half_pow_le_ind hC_d hr (ball O r)ᶜ hdist_bd
        (fun y hy ↦ by rw [hux]; exact indicator_of_mem (not_not.mp hy) _)
        (fun y ↦ by
          rw [hux]
          by_cases hy : y ∈ ball O r
          · simp [u, indicator_of_mem hy]
          · simp [u, indicator_of_notMem hy])
        (fun y hy ↦ by
          have hy_ge : r ≤ dist O y := by simpa [mem_ball, dist_comm] using hy
          linarith [dist_triangle O x y])
  exact (lintegral_dyadic_decay_sum_ind hη hcA' hC_d hcov hμ_S hpt).trans_eq
    (by dsimp [K_geo]; ring_nf)

private lemma indicator_ball_mid_le [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {η : ℝ} (c_A : ℝ) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞}
    (hq : 0 < q) (hη : s * p < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X), HasUpperAnnularDecay μ O η c_A → ∀ {r : ℝ}, 0 < r →
      ∫⁻ x in ball O (2 * r) \ closedBall O r,
          (fracInner μ s q ((ball O r).indicator fun _ ↦ (1 : ℝ)) x) ^ p ∂μ ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hEmpty O⟩
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_ind hD x₀)
  obtain ⟨C_d, hC_d, hdist_bd⟩ := fracInner_rpow_le_of_dist_ge_ind hD hs0 hs1 hp0 hq
  let c_A' : ℝ := max c_A 1
  have hcA' : 0 < c_A' := zero_lt_one.trans_le (le_max_right _ _)
  let K_geo : ℝ := (2 : ℝ) ^ (s * p - η) * (1 - (2 : ℝ) ^ (s * p - η))⁻¹
  have hK_geo : 0 < K_geo := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hη))))
  refine ⟨C_d * (c_A' * (cD : ℝ) ^ 2) * K_geo, by positivity, fun O hA {r} hr ↦ ?_⟩
  let u : X → ℝ := (ball O r).indicator fun _ ↦ (1 : ℝ)
  let T : ℕ → Set X := fun j ↦
    ball O (r + (1 / 2 : ℝ) ^ j * r) \ ball O (r + (1 / 2 : ℝ) ^ (j + 1) * r)
  have hcov : ball O (2 * r) \ closedBall O r ⊆ ⋃ j : ℕ, T j := fun x hx ↦ by
    have hx_ub : dist O x < 2 * r := by simpa [mem_ball, dist_comm] using hx.1
    have hx_lb : r < dist O x := by simpa [mem_closedBall, dist_comm] using hx.2
    obtain ⟨j, _, _⟩ := exists_half_pow_le_lt_ind (R := r) (sub_pos.mpr hx_lb) (by linarith)
    exact mem_iUnion.mpr ⟨j, by
      rw [Set.mem_sdiff, mem_ball, mem_ball, dist_comm]; exact ⟨by linarith, by linarith⟩⟩
  have hμ_T : ∀ j : ℕ, μ (T j) ≤
      ENNReal.ofReal (c_A' * (cD : ℝ) ^ 2 * ((2 : ℝ) ^ (-η)) ^ (j + 1)) * μ (ball O r) :=
    fun j ↦ by
      have hdec := hA.measure_ball_add_diff_le hD hr (δ₁ := (1 / 2 : ℝ) ^ (j + 1))
        (δ₂ := (1 / 2 : ℝ) ^ j) (by positivity)
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j))
        (pow_le_one₀ (by positivity) (by norm_num))
      have hcA0 : 0 ≤ c_A := zero_le_one.trans (hasUpperAnnularDecay_iff.mp hA).2.1
      rw [half_pow_sub_eq_rpow_neg_ind, coe_pow_eq_ofReal_ind cD 2, ← ENNReal.ofReal_mul
        (mul_nonneg hcA0 (pow_nonneg (Real.rpow_nonneg zero_le_two _) _))] at hdec
      refine hdec.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      calc c_A * ((2 : ℝ) ^ (-η)) ^ (j + 1) * (cD : ℝ) ^ 2
        _ ≤ c_A' * ((2 : ℝ) ^ (-η)) ^ (j + 1) * (cD : ℝ) ^ 2 := by
          gcongr; exact le_max_left c_A 1
        _ = c_A' * (cD : ℝ) ^ 2 * ((2 : ℝ) ^ (-η)) ^ (j + 1) := by ring
  have hpt : ∀ j : ℕ, ∀ x ∈ T j, (fracInner μ s q u x) ^ p ≤
      ENNReal.ofReal (C_d * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) * (ENNReal.ofReal (r ^ (s * p)))⁻¹ :=
    fun j x hx ↦ by
      have hx_lb : r + (1 / 2 : ℝ) ^ (j + 1) * r ≤ dist O x := by
        simpa [T, mem_ball, dist_comm] using hx.2
      have hx_not : x ∉ ball O r := fun hxB ↦ by
        have : dist O x < r := by simpa [mem_ball, dist_comm] using hxB
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) * r by positivity]
      have hux : u x = 0 := indicator_of_notMem hx_not _
      refine fracInner_rpow_half_pow_le_ind hC_d hr (ball O r) hdist_bd
        (fun y hy ↦ by rw [hux]; exact indicator_of_notMem hy _)
        (fun y ↦ by
          rw [hux]
          by_cases hy : y ∈ ball O r
          · simp [u, indicator_of_mem hy]
          · simp [u, indicator_of_notMem hy])
        (fun y hy ↦ by
          have hyO : dist O y < r := by simpa [mem_ball, dist_comm] using hy
          linarith [dist_triangle O y x, dist_comm x y])
  exact (lintegral_dyadic_decay_sum_ind hη (mul_pos hcA' (pow_pos hcD_pos 2)) hC_d
    hcov hμ_T hpt).trans_eq (by dsimp [K_geo]; ring_nf)

private lemma indicator_ball_outer_tail_le [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X) {C_DT : ℝ}, HasDyadicTail μ O s p q C_DT → ∀ {r : ℝ}, 0 < r →
      ∫⁻ x in (ball O (2 * r))ᶜ,
          (fracInner μ s q ((ball O r).indicator fun _ ↦ (1 : ℝ)) x) ^ p ∂μ ≤
        ENNReal.ofReal (C * C_DT) * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hEmpty O⟩
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_ind hD x₀)
  obtain ⟨k₀, hk₀⟩ := measure_ball_mul_le_of_pos hD 6
  let K₀ : ℝ := ((cD : ℝ) ^ (2 * k₀)) ^ (divQ p q) * (2 : ℝ) ^ (s * p) * (cD : ℝ) ^ 2
  let C_tail : ℝ := ((cD : ℝ) ^ (2 * k₀)) ^ (divQ p q) * (cD : ℝ) ^ 4
  refine ⟨C_tail, by positivity, fun O {C_DT} hDT {r} hr ↦ ?_⟩
  let u : X → ℝ := (ball O r).indicator fun _ ↦ (1 : ℝ)
  by_cases hcompl : ((ball O (2 * r))ᶜ).Nonempty; swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hcompl]
  obtain ⟨y₀, hy₀⟩ := hcompl
  have hdiam_1 : ENNReal.ofReal ((2 : ℝ) ^ 1 * r) ≤ ediam (univ : Set X) :=
    (ENNReal.ofReal_le_ofReal (by simpa [pow_one, mem_ball, dist_comm] using hy₀)).trans
      ((edist_dist O y₀).symm.trans_le (Metric.edist_le_ediam_of_mem (mem_univ O) (mem_univ y₀)))
  let S := {j : ℕ // 1 ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)}
  let A : ℕ → Set X := fun j ↦ ball O ((2 : ℝ) ^ (j + 1) * r) \ ball O ((2 : ℝ) ^ j * r)
  have hcov : (ball O (2 * r))ᶜ ⊆ ⋃ j : S, A j.1 := fun x hx ↦ by
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_compl_index_ind (by positivity : 0 < (2 : ℝ) ^ 1 * r)
      (by simpa [pow_one, mem_ball, dist_comm] using hx)
    rw [← mul_assoc, ← pow_add] at hk1 hk2
    exact mem_iUnion.mpr ⟨⟨k + 1, Nat.le_add_left 1 k, (ENNReal.ofReal_le_ofReal hk1).trans
      ((edist_dist O x).symm.trans_le (Metric.edist_le_ediam_of_mem (mem_univ O) (mem_univ x)))⟩,
      by rw [Set.mem_sdiff, mem_ball, mem_ball, dist_comm]
         exact ⟨hk2, not_lt.mpr hk1⟩⟩
  have hshell : ∀ j : S, ∫⁻ x in A j.1, (fracInner μ s q u x) ^ p ∂μ ≤
      (ENNReal.ofReal K₀ * (μ (ball O r)) ^ (divQ p q)) *
        (ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q)) := fun j ↦ by
    let Rj : ℝ := (2 : ℝ) ^ j.1 * r; have hRj : 0 < Rj := by positivity
    have h2r_le : 2 * r ≤ Rj := by
      simpa [Rj, pow_one] using
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two j.2.1) hr.le
    have hμ_A : μ (A j.1) ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball O Rj) := (measure_mono fun x hx ↦ by
      simpa [Rj, pow_succ', mul_assoc, mem_ball] using mem_ball.mp hx.1).trans
      (hD.measure_ball_two_mul_le O hRj)
    have hgeom : ∀ x ∈ A j.1, u x = 0 ∧
        ∀ y ∈ ball O r, (1 / 2 : ℝ) * Rj < dist x y := fun x hx ↦ by
      have hx_lb : Rj ≤ dist O x := by simpa [A, Rj, mem_ball, dist_comm] using hx.2
      refine ⟨indicator_of_notMem (fun hxB ↦ by
          have : dist O x < r := by simpa [mem_ball, dist_comm] using hxB
          linarith) _, fun y hyB ↦ ?_⟩
      have hy_ub : dist O y < r := by simpa [mem_ball, dist_comm] using hyB
      linarith [dist_triangle O y x, dist_comm x y]
    by_cases htop : q = ⊤
    · subst htop
      refine (setLIntegral_le_mul_const_ind (c := ENNReal.ofReal ((2 : ℝ) ^ (s * p)) *
          ENNReal.ofReal Rj ^ (-(s * p))) fun x hx ↦ ?_).trans
        ((mul_le_mul_right hμ_A _).trans_eq ?_)
      · obtain ⟨hx0, hdist⟩ := hgeom x hx
        have hess : fracInner μ s ⊤ u x ≤ ENNReal.ofReal (((1 / 2 : ℝ) * Rj) ^ (-s)) := by
          rw [fracInner_top]; refine essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ ?_)
          dsimp only; split_ifs with hd; · exact zero_le
          by_cases hyB : y ∈ ball O r
          · rw [Real.rpow_neg (by positivity), ← one_div]
            have hxy1 : |u x - u y| ≤ 1 := by
              rw [hx0, show u y = 1 from indicator_of_mem hyB _]; norm_num
            exact ENNReal.ofReal_le_ofReal (div_le_div₀ zero_le_one hxy1 (by positivity)
              (Real.rpow_le_rpow (by positivity) (hdist y hyB).le hs0.le))
          · simp [u, hx0, indicator_of_notMem hyB]
        refine (ENNReal.rpow_le_rpow hess hp0.le).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity),
          show (-s) * p = -(s * p) by ring, Real.mul_rpow (by positivity) hRj.le,
          show (1 / 2 : ℝ) ^ (-(s * p)) = (2 : ℝ) ^ (s * p) by
            rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv],
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hRj]
      · dsimp [K₀, Rj]; rw [divQ_top, Real.rpow_zero, one_mul, coe_pow_eq_ofReal_ind cD 2,
          oneSubDivQ_top, ENNReal.rpow_zero, ENNReal.rpow_one,
          ENNReal.ofReal_mul (p := (2 : ℝ) ^ (s * p)) (by positivity)]
        ring
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      have hcD2k : (cD : ℝ≥0∞) ^ (2 * k₀) ≠ 0 := by exact_mod_cast (pow_pos hcD_pos (2 * k₀)).ne'
      let M : ℝ≥0∞ := (cD : ℝ≥0∞) ^ (2 * k₀) * ENNReal.ofReal ((2 : ℝ) ^ (s * q.toReal)) *
        ENNReal.ofReal Rj ^ (-(s * q.toReal)) * (μ (ball O Rj))⁻¹
      refine (setLIntegral_le_mul_const_ind (c := ((cD : ℝ≥0∞) ^ (2 * k₀)) ^ (p / q.toReal) *
          ENNReal.ofReal ((2 : ℝ) ^ (s * p)) * ENNReal.ofReal Rj ^ (-(s * p)) *
          (μ (ball O r)) ^ (p / q.toReal) * (μ (ball O Rj)) ^ (-(p / q.toReal)))
          fun x hx ↦ ?_).trans ((mul_le_mul_right hμ_A _).trans_eq ?_)
      · obtain ⟨hx0, hdist⟩ := hgeom x hx
        have hx_ub : dist O x < 2 * Rj := by
          simpa [A, Rj, pow_succ', mul_assoc, mem_ball, dist_comm] using hx.1
        have hsub : ball O Rj ⊆ ball x (3 * Rj) := fun z hz ↦ by
          rw [mem_ball]; linarith [mem_ball.mp hz, dist_triangle z O x]
        have hker : ∀ y ∈ ball O r, fracKernel μ s q.toReal u x y ≤ M := fun y hyB ↦ by
          have hd_lb := hdist y hyB; have hd_pos : 0 < dist x y := lt_trans (by positivity) hd_lb
          have hinv := ENNReal.inv_le_inv.mpr ((measure_mono (hsub.trans (ball_subset_ball
            (by linarith : 3 * Rj ≤ 6 * dist x y)))).trans (hk₀ x hd_pos))
          rw [ENNReal.mul_inv (Or.inl hcD2k) (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))]
            at hinv
          have hμ_inv : (μ (ball x (dist x y)))⁻¹ ≤ (cD : ℝ≥0∞) ^ (2 * k₀) * (μ (ball O Rj))⁻¹ :=
            (mul_le_mul_right hinv _).trans_eq' (by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hcD2k
                (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul])
          have hu_le : |u x - u y| ^ q.toReal ≤ 1 := by
            rw [hx0, show u y = 1 from indicator_of_mem hyB _]; norm_num
          rw [fracKernel_of_dist_pos hqr hd_pos, div_eq_mul_inv, ENNReal.mul_inv (Or.inl
            (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd_pos _)).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
          refine (mul_le_mul (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hu_le)
            (mul_le_mul ((ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
              (by positivity) hd_lb.le (mul_pos hs0 hqr).le))).trans_eq
              (ofReal_half_mul_rpow_inv_ind hRj _)) hμ_inv zero_le zero_le) zero_le zero_le)
            |>.trans_eq (by dsimp [M]; ring)
        have hint : ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ ≤ M * μ (ball O r) := by
          rw [show (fun y ↦ fracKernel μ s q.toReal u x y) =
              (ball O r).indicator (fracKernel μ s q.toReal u x) by
            ext y; by_cases hy : y ∈ ball O r; · simp [hy]
            simp [u, hy, fracKernel_def, hx0],
            lintegral_indicator measurableSet_ball]
          exact setLIntegral_le_mul_const_ind hker
        have hpq0 : 0 ≤ p / q.toReal := (div_pos hp0 hqr).le
        rw [fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
        refine (ENNReal.rpow_le_rpow hint hpq0).trans_eq ?_; dsimp [M]
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hpq0]
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul zero_le_two,
          ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          show -(s * q.toReal) * (p / q.toReal) = -(s * p) by field_simp [hqr.ne'],
          show s * q.toReal * (p / q.toReal) = s * p by field_simp [hqr.ne']]; ring
      · have hcomb : (μ (ball O Rj)) ^ (-(p / q.toReal)) * μ (ball O Rj) =
            (μ (ball O Rj)) ^ (oneSubDivQ p q) := by
          nth_rw 2 [← ENNReal.rpow_one (μ (ball O Rj))]
          rw [← ENNReal.rpow_add (-(p / q.toReal)) 1 (measure_ball_pos_of_openPos μ O hRj).ne'
            measure_ball_ne_top_of_bounded, oneSubDivQ_of_ne_top htop]; ring_nf
        have hK₀_eq : ((cD : ℝ≥0∞) ^ (2 * k₀)) ^ (p / q.toReal) *
            ENNReal.ofReal ((2 : ℝ) ^ (s * p)) * (cD : ℝ≥0∞) ^ 2 = ENNReal.ofReal K₀ := by
          dsimp [K₀]; rw [divQ_of_ne_top htop, coe_pow_eq_ofReal_ind cD (2 * k₀),
            ENNReal.ofReal_rpow_of_pos (pow_pos hcD_pos _), coe_pow_eq_ofReal_ind cD 2,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        rw [← hK₀_eq, ← hcomb, divQ_of_ne_top htop]; dsimp only [Rj]; ring
  have hμ_comb : (μ (ball O r)) ^ (divQ p q) *
      (μ (ball O ((2 : ℝ) ^ 1 * r))) ^ (oneSubDivQ p q) ≤
      (cD : ℝ≥0∞) ^ 2 * μ (ball O r) := by
    rw [pow_one]
    have hμ_le : μ (ball O r) ≤ μ (ball O (2 * r)) :=
      measure_mono (ball_subset_ball (by linarith))
    refine le_trans ?_ (hD.measure_ball_two_mul_le O hr)
    by_cases htop : q = ⊤; · subst htop; simp [divQ_top, oneSubDivQ_top]
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop; rw [divQ_of_ne_top htop]
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow hμ_le (div_pos hp0 hqr).le) _).trans_eq ?_
    rw [← ENNReal.rpow_add (p / q.toReal) (oneSubDivQ p q)
      (measure_ball_pos_of_openPos μ O (by positivity)).ne' measure_ball_ne_top_of_bounded,
      oneSubDivQ_of_ne_top htop, add_sub_cancel, ENNReal.rpow_one]
  have hsum : ∫⁻ x in (ball O (2 * r))ᶜ, (fracInner μ s q u x) ^ p ∂μ ≤
      (ENNReal.ofReal K₀ * (μ (ball O r)) ^ (divQ p q)) * ∑' j : S,
        ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q) := by
    rw [← ENNReal.tsum_mul_left]
    exact (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell))
  refine hsum.trans ((mul_le_mul_right ((hasDyadicTail_iff.mp hDT).2 hr hdiam_1) _).trans
    ((le_of_eq (by ring)).trans ((mul_le_mul_right hμ_comb
      (ENNReal.ofReal K₀ * ENNReal.ofReal C_DT *
        ENNReal.ofReal ((2 : ℝ) ^ 1 * r) ^ (-(s * p)))).trans_eq ?_)))
  have h2_cancel : K₀ * C_DT * (2 : ℝ) ^ (-(s * p)) * (cD : ℝ) ^ 2 = C_tail * C_DT := by
    dsimp [K₀, C_tail]
    rw [show ((cD : ℝ) ^ (2 * k₀)) ^ (divQ p q) * (2 : ℝ) ^ (s * p) * (cD : ℝ) ^ 2 * C_DT *
        (2 : ℝ) ^ (-(s * p)) * (cD : ℝ) ^ 2 = ((cD : ℝ) ^ (2 * k₀)) ^ (divQ p q) *
        ((2 : ℝ) ^ (s * p) * (2 : ℝ) ^ (-(s * p))) * (cD : ℝ) ^ 4 * C_DT by ring,
      ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, mul_one]
  have hr_pow : ENNReal.ofReal ((2 : ℝ) ^ 1 * r) ^ (-(s * p)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(s * p))) * (ENNReal.ofReal (r ^ (s * p)))⁻¹ := by
    rw [pow_one, ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow zero_le_two hr.le,
      ENNReal.ofReal_mul (by positivity), Real.rpow_neg zero_le_two, ofReal_rpow_inv_ind hr]
  have h_coeff : ENNReal.ofReal K₀ * ENNReal.ofReal C_DT * ENNReal.ofReal ((2 : ℝ) ^ (-(s * p))) *
      (cD : ℝ≥0∞) ^ 2 = ENNReal.ofReal (C_tail * C_DT) := by
    have hK₀_nonneg : 0 ≤ K₀ := by dsimp [K₀]; positivity
    have hC_DT_nonneg : 0 ≤ C_DT := zero_le_one.trans (hasDyadicTail_iff.mp hDT).1
    rw [coe_pow_eq_ofReal_ind cD 2, ← ENNReal.ofReal_mul hK₀_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg hK₀_nonneg hC_DT_nonneg),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK₀_nonneg hC_DT_nonneg)
        (Real.rpow_nonneg zero_le_two _)), h2_cancel]
  rw [hr_pow, div_eq_mul_inv (μ (ball O r)), ← h_coeff]; ring

/-- Uniform constant version of `Lemma 4.6`: the indicator energy comparison constant depends
only on `cD`, `η`, `c_A`, `s`, `p`, `q`, and linearly on `C_DT` (not on `O` or `r`). -/
theorem exists_const_fracEnergy_indicator_ball_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {η : ℝ} (c_A : ℝ)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hη : s * p < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X) {C_DT : ℝ}, HasUpperAnnularDecay μ O η c_A →
      HasDyadicTail μ O s p q C_DT → ∀ {r : ℝ}, 0 < r →
        fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
          ENNReal.ofReal (C * C_DT) * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  obtain ⟨C_in, hC_in, hin⟩ := indicator_ball_inner_le hD c_A hs0 hs1 hp0 hq hη
  obtain ⟨C_mid, hC_mid, hmid⟩ := indicator_ball_mid_le hD c_A hs0 hs1 hp0 hq hη
  obtain ⟨C_tail, hC_tail, htail⟩ := indicator_ball_outer_tail_le hD hs0 hp0 hq
  refine ⟨C_in + C_mid + C_tail, by positivity, fun O {C_DT} hA hDT {r} hr ↦ ?_⟩
  have hC_DT1 : 1 ≤ C_DT := (hasDyadicTail_iff.mp hDT).1
  have hcov : (univ : Set X) ⊆ ((ball O r ∪ sphere O r) ∪
      (ball O (2 * r) \ closedBall O r)) ∪ (ball O (2 * r))ᶜ := fun x _ ↦ by
    rcases lt_trichotomy (dist x O) r with hx1 | hx1 | hx1
    · exact Or.inl (Or.inl (Or.inl hx1))
    · exact Or.inl (Or.inl (Or.inr hx1))
    · by_cases hx2 : dist x O < 2 * r
      · exact Or.inl (Or.inr ⟨hx2, not_le_of_gt hx1⟩)
      · exact Or.inr hx2
  let u : X → ℝ := (ball O r).indicator fun _ ↦ (1 : ℝ)
  have hsplit : fracEnergy μ s p q u ≤
      (∫⁻ x in ball O r, (fracInner μ s q u x) ^ p ∂μ +
        ∫⁻ x in sphere O r, (fracInner μ s q u x) ^ p ∂μ) +
        ∫⁻ x in ball O (2 * r) \ closedBall O r, (fracInner μ s q u x) ^ p ∂μ +
        ∫⁻ x in (ball O (2 * r))ᶜ, (fracInner μ s q u x) ^ p ∂μ := by
    rw [fracEnergy_def, ← setLIntegral_univ]
    exact (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
      (add_le_add ((lintegral_union_le _ _ _).trans
        (add_le_add (lintegral_union_le _ _ _) le_rfl)) le_rfl))
  rw [setLIntegral_measure_zero _ _ (measure_sphere_eq_zero_of_upperAnnularDecay hA hD hr),
    add_zero] at hsplit
  refine hsplit.trans ((add_le_add (add_le_add (hin O hA hr) (hmid O hA hr))
    (htail O hDT hr)).trans ?_)
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hC_in.le hC_mid.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hle : C_in + C_mid ≤ (C_in + C_mid) * C_DT :=
    le_mul_of_one_le_right (add_pos hC_in hC_mid).le hC_DT1
  linarith

/-- Fractional Sobolev energy upper bound for ball indicator functions under the dyadic tail
condition `(D2)` (`Lemma 4.6`). -/
theorem fracEnergy_indicator_ball_le_of_hasDyadicTail [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hDT : HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r →
      fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) :=
  let ⟨C₀, hC₀, hb⟩ := exists_const_fracEnergy_indicator_ball_le hD c_A hs0 hs1 hp0 hq hη
  ⟨C₀ * C_DT, mul_pos hC₀ (zero_lt_one.trans_le (hasDyadicTail_iff.mp hDT).1),
    fun hr ↦ hb O hA hDT hr⟩

/-- Fractional Sobolev energy upper bound for ball indicator functions when `0 < q ≤ p < ∞`,
with constant independent of `O` and `r` (`Lemma 4.6`). -/
theorem fracEnergy_indicator_ball_le_of_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {η : ℝ} (c_A : ℝ)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hη : s * p < η) (hqp : q ≤ ENNReal.ofReal p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X), HasUpperAnnularDecay μ O η c_A → ∀ {r : ℝ}, 0 < r →
      fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_const_fracEnergy_indicator_ball_le hD c_A hs0 hs1 hp0 hq hη
  let C_DT : ℝ := (1 - (2 : ℝ) ^ (-(s * p)))⁻¹
  have hC_DT : 0 < C_DT := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos hs0 hp0))))
  exact ⟨C₀ * C_DT, mul_pos hC₀ hC_DT,
    fun O hA {_} hr ↦ hb O hA (hasDyadicTail_inv_one_sub_of_ge μ O hs0 hq hqp) hr⟩

/-- Unified fractional Sobolev energy upper bound for ball indicator functions (`Lemma 4.6`),
covering both `0 < q ≤ p < ∞` and `0 < p < q ≤ ∞` under `HasDyadicTail`. -/
theorem fracEnergy_indicator_ball_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r →
      fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) :=
  hTail.elim (fun hqp ↦
    let ⟨C, hC, hb⟩ := fracEnergy_indicator_ball_le_of_le hD c_A hs0 hs1 hp0 hq hη hqp
    ⟨C, hC, fun hr ↦ hb O hA hr⟩)
    (fracEnergy_indicator_ball_le_of_hasDyadicTail hD hA hs0 hs1 hp0 hq hη)

/-- Indicator functions of open balls `ball O r` (`r > 0`) belong to `Ẇ^s_{p,q}(X)` under
upper `η`-annular decay with `s * p < η` (and `HasDyadicTail` when `p < q ≤ ∞`). -/
theorem inWspq_indicator_ball [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) {r : ℝ} (hr : 0 < r) :
    inWspq μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) := by
  obtain ⟨_, _, hb⟩ := fracEnergy_indicator_ball_le hD hA hs0 hs1 hp0 hq hη hTail
  exact inWspq_iff.mpr ⟨measurable_const.indicator measurableSet_ball,
    (hb hr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top measure_ball_ne_top_of_bounded
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'))⟩

end IndicatorEnergy

end Papers.arxiv_2610_24752

end
