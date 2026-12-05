module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.MonomialGeometry

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Monomial Energy--Sum Equivalence and Sharp Radius Comparison

This module formalizes Propositions `prop:energy-sum-monomial` and `prop:radius-comparison-monomial`
of Section 4 (`40_monomial_RGM-EN.tex`, §§4.3–4.4) of `arXiv:2609.20643`.

## Main declarations

- `monomialSigma_eq_sum_caps`: decomposition of `monomialSigma k` across canonical caps.
- `energy_sum_monomial`: Proposition `prop:energy-sum-monomial` (energy--sum equivalence).
- `radius_comparison_monomial`: Proposition `prop:radius-comparison-monomial` (sharp radius
  comparison with exponent $(k - 1) / k$).

## Source correspondence

- `40_monomial_RGM-EN.tex`.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-- `monomialSigma k` is a finite measure for `k ≥ 3`. -/
lemma isFiniteMeasure_monomialSigma {k : ℝ} (hk : 3 ≤ k) :
    IsFiniteMeasure (monomialSigma k) := by
  constructor
  rw [monomialSigma_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (monomialSpeed k) (Set.Icc 0 1) volume :=
    (continuous_monomialSpeed hk).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change 0 ≤ monomialSpeed k t
    linarith [(monomialSpeed_bounds hk ht).1]

/-- Decomposition of `monomialSigma k` into the finite sum of restrictions to canonical caps. -/
lemma monomialSigma_eq_sum_caps {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) :
    monomialSigma k =
      ∑ j ∈ Finset.range (monomialCapCount k R),
        (monomialSigma k).restrict (monomialCap k R j) := by
  set n := monomialCapCount k R
  have hn : 1 ≤ n := one_le_monomialCapCount hk hR
  have hRpos : 0 < R := by linarith
  let halfCap : ℕ → Set ℝ := fun j ↦
    if j + 1 < n then Set.Ico (monomialCapLeft k R j) (monomialCapRight k R j)
    else Set.Icc (monomialCapLeft k R j) (monomialCapRight k R j)
  have hmeas_half : ∀ j, MeasurableSet (halfCap j) := fun j ↦ by
    dsimp only [halfCap]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint halfCap := by
    intro i hi j hj hne
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    have hi' : i < n := Finset.mem_range.mp hi
    have hj' : j < n := Finset.mem_range.mp hj
    have hle_case : ∀ a b : ℕ, a < b → b < n → t ∈ halfCap a → t ∈ halfCap b → False := by
      intro a b hab hb hta htb
      have ha1 : a + 1 < monomialCapCount k R := by omega
      dsimp only [halfCap, n] at hta htb
      simp only [ha1, ↓reduceIte] at hta
      have hba : monomialCapRight k R a = monomialCapLeft k R (a + 1) := by
        rw [monomialCapRight_def, monomialCapLeft_def]; simp only [ha1, ↓reduceIte]
      have hmono : monomialCapLeft k R (a + 1) ≤ monomialCapLeft k R b := by
        rw [monomialCapLeft_def, monomialCapLeft_def]
        exact (strictMonoOn_monomialXiInv hk hRpos).monotoneOn
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hab)
      have htb1 : monomialCapLeft k R b ≤ t := by split_ifs at htb <;> exact htb.1
      linarith [hta.2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hle_case i j hlt hj' hti htj
    · exact hle_case j i hgt hi' htj hti
  have hunion : ⋃ j ∈ Finset.range n, halfCap j = Set.Icc 0 1 := by
    ext t
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨j, hj, ht⟩
      refine monomialCap_subset_Icc hk hR hj ?_
      rw [monomialCap_def]
      dsimp only [halfCap] at ht
      split_ifs at ht
      · exact ⟨ht.1, ht.2.le⟩
      · exact ht
    · intro ht
      set j := min (Nat.floor (monomialXi k R t)) (n - 1)
      have hj : j < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)
      refine ⟨j, hj, ?_⟩
      have hxt0 : 0 ≤ monomialXi k R t := by
        rw [← monomialXi_zero k R]
        exact (strictMonoOn_monomialXi hk hRpos).monotoneOn le_rfl ht.1 ht.1
      dsimp only [halfCap]
      split_ifs with hlt
      · have hlt' : j + 1 < monomialCapCount k R := hlt
        have hjeq : j = Nat.floor (monomialXi k R t) := by
          have : Nat.floor (monomialXi k R t) < n - 1 := by omega
          exact min_eq_left this.le
        have h1 : (j : ℝ) ≤ monomialXi k R t := by rw [hjeq]; exact Nat.floor_le hxt0
        have h2 : monomialXi k R t < ((j + 1 : ℕ) : ℝ) := by
          rw [hjeq]; push_cast; exact Nat.lt_floor_add_one _
        refine ⟨?_, ?_⟩
        · rw [monomialCapLeft_def, ← monomialXiInv_monomialXi hk hRpos ht.1]
          exact (strictMonoOn_monomialXiInv hk hRpos).monotoneOn (Nat.cast_nonneg j) hxt0 h1
        · rw [monomialCapRight_def]
          simp only [hlt', ↓reduceIte]
          rw [← monomialXiInv_monomialXi hk hRpos ht.1]
          exact strictMonoOn_monomialXiInv hk hRpos hxt0 (Nat.cast_nonneg (j + 1)) h2
      · have hlt' : ¬ j + 1 < monomialCapCount k R := hlt
        have hjeq : j = n - 1 := by omega
        have hfl_ge : n - 1 ≤ Nat.floor (monomialXi k R t) := by omega
        have h1 : (j : ℝ) ≤ monomialXi k R t := by
          have hcast : (j : ℝ) ≤ (Nat.floor (monomialXi k R t) : ℝ) := by
            exact_mod_cast hjeq.le.trans hfl_ge
          exact hcast.trans (Nat.floor_le hxt0)
        refine ⟨?_, ?_⟩
        · rw [monomialCapLeft_def, ← monomialXiInv_monomialXi hk hRpos ht.1]
          exact (strictMonoOn_monomialXiInv hk hRpos).monotoneOn (Nat.cast_nonneg j) hxt0 h1
        · rw [monomialCapRight_def]; simp only [hlt', ↓reduceIte]; exact ht.2
  have hrest_eq : ∀ j ∈ Finset.range n,
      (monomialSigma k).restrict (halfCap j) = (monomialSigma k).restrict (monomialCap k R j) := by
    intro j _
    refine Measure.restrict_congr_set ?_
    dsimp only [halfCap]
    rw [monomialCap_def]
    split_ifs
    · have hvol0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) {monomialCapRight k R j} = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) bot_le
      have h0 : monomialSigma k {monomialCapRight k R j} = 0 := by
        rw [monomialSigma_def]
        exact (withDensity_absolutelyContinuous _ _) hvol0
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun t ht ↦ absurd ⟨ht.1.1, ht.1.2.le⟩ ht.2) h0,
        measure_mono_null (fun t ht ↦ ?_) h0⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact ht.2 ⟨ht.1.1, lt_of_le_of_ne ht.1.2 hne⟩
    · exact Filter.Eventually.of_forall fun _ ↦ Iff.rfl
  have hself : monomialSigma k = (monomialSigma k).restrict (Set.Icc 0 1) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.restrict_apply hS, monomialSigma_def, withDensity_apply _ hS,
      withDensity_apply _ (hS.inter measurableSet_Icc), Measure.restrict_restrict hS,
      Measure.restrict_restrict (hS.inter measurableSet_Icc), Set.inter_assoc, Set.inter_self]
  have hsum : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint halfCap →
      (monomialSigma k).restrict (⋃ j ∈ s, halfCap j) =
        ∑ j ∈ s, (monomialSigma k).restrict (halfCap j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hpd
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hdisj_as : Disjoint (halfCap a) (⋃ j ∈ s, halfCap j) := by
        rw [Set.disjoint_iUnion₂_right]
        intro j hj
        exact hpd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ ha (h ▸ hj))
      have hmeas_s : MeasurableSet (⋃ j ∈ s, halfCap j) :=
        Finset.measurableSet_biUnion s fun j _ ↦ hmeas_half j
      rw [Measure.restrict_union hdisj_as hmeas_s,
        ih (hpd.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))]
  calc monomialSigma k = (monomialSigma k).restrict (Set.Icc 0 1) := hself
    _ = (monomialSigma k).restrict (⋃ j ∈ Finset.range n, halfCap j) := by rw [hunion]
    _ = ∑ j ∈ Finset.range n, (monomialSigma k).restrict (halfCap j) := hsum _ hdisj
    _ = ∑ j ∈ Finset.range n, (monomialSigma k).restrict (monomialCap k R j) :=
        Finset.sum_congr rfl hrest_eq

private lemma lintegral_finset_sum_measure_local {ι : Type*} (s : Finset ι)
    (ν : ι → Measure ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, g x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_fn_local {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) (μ : Measure ℝ) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_meas : Measurable (fun x ↦ ∑ i ∈ s, f i x) :=
      Finset.measurable_sum s hfs
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

private lemma ennreal_mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

/-- Proposition `prop:energy-sum-monomial` (Energy--sum equivalence): for real $k \ge 3$,
uniformly for $R \ge 1$ and $\sigma$-measurable $f : \mathbb{R} \to \mathbb{C}$, the adapted
monomial energy $\mathcal{E}_{R, k}(f)$ is comparable to the diagonal cap sum plus the separated
off-diagonal normal-direction energy. -/
theorem energy_sum_monomial {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ R : ℝ, 1 ≤ R → ∀ f : ℝ → ℂ, AEStronglyMeasurable f (monomialSigma k) →
        let n := monomialCapCount k R
        let n_nb := monomialNbCount k
        let cap := monomialCap k R
        let τ := fun j ↦ Metric.diam (monomialNormal k '' cap j)
        let rhs :=
          (∑ j ∈ Finset.range n,
            (∫⁻ t in cap j, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ^ 2 /
              ENNReal.ofReal (τ j)) +
          ∑ i ∈ Finset.range n,
            ∑ j ∈ (Finset.range n).filter (fun j : ℕ ↦ n_nb < Int.natAbs ((i : ℤ) - (j : ℤ))),
              ∫⁻ u in cap i, ∫⁻ v in cap j,
                ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 / ‖monomialNormal k u - monomialNormal k v‖)
                ∂monomialSigma k ∂monomialSigma k
        ENNReal.ofReal c₁ * rhs ≤ monomialEnergy k R f ∧
          monomialEnergy k R f ≤ ENNReal.ofReal c₂ * rhs := by
  obtain ⟨_, _, c₃, c₄, C_adj, _, _, hc₃, hc₄, hC1, hcap, hadj⟩ := cap_gauss_diameter_monomial hk
  obtain ⟨c_sep, hc_sep, hsep⟩ := monomialCap_angular_separation hk
  set α := (2 : ℝ) ^ (-(k - 2) / 2)
  have hα : 0 < α := by positivity
  have hCpos : 0 < C_adj := by linarith
  set A_lo := α * c₄⁻¹
  set A_hi := 4 * C_adj ^ 3 + c₃⁻¹ * C_adj ^ 3
  set B_hi := 1 + (c₃ * c_sep)⁻¹
  have hAlo : 0 < A_lo := by positivity
  have hAhi : 0 < A_hi := by positivity
  have hBhi : 0 < B_hi := by positivity
  set c₁ := min A_hi⁻¹ B_hi⁻¹
  set c₂ := max (7 * (1 + C_adj ^ 3) * A_lo⁻¹) 1
  refine ⟨c₁, c₂, by positivity, by positivity, fun R hR f hf ↦ ?_⟩
  dsimp only
  have hfin_sig : IsFiniteMeasure (monomialSigma k) := isFiniteMeasure_monomialSigma hk
  set n := monomialCapCount k R
  set n_nb := monomialNbCount k
  set cap := monomialCap k R
  set τ := fun j ↦ Metric.diam (monomialNormal k '' cap j)
  set M := fun j ↦ ∫⁻ t in cap j, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k
  set diagSum := ∑ j ∈ Finset.range n, M j ^ 2 / ENNReal.ofReal (τ j)
  set farSum := ∑ i ∈ Finset.range n,
    ∑ j ∈ (Finset.range n).filter (fun j : ℕ ↦ n_nb < Int.natAbs ((i : ℤ) - (j : ℤ))),
      ∫⁻ u in cap i, ∫⁻ v in cap j,
        ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 / ‖monomialNormal k u - monomialNormal k v‖)
        ∂monomialSigma k ∂monomialSigma k
  have hRpos : 0 < R := by linarith
  have hn_nb3 : n_nb = 3 := monomialNbCount_def k
  have hτ_pos : ∀ j < n, 0 < τ j := fun j hj ↦ by
    have hmem : monomialCapLeft k R j ∈ cap j := by
      dsimp only [cap]; rw [monomialCap_def]
      exact ⟨le_rfl, (monomialCapLeft_lt_right hk hR hj).le⟩
    exact lt_of_lt_of_le (mul_pos hc₃ (monomialTau_pos (k := k) hRpos
      (monomialCapLeft_nonneg hk hR j))) (hcap R hR j hj _ hmem).2.1
  have hadj_iter : ∀ i j : ℕ, i < n → j < n → Int.natAbs ((i : ℤ) - j) ≤ 3 →
      C_adj⁻¹ ^ 3 * τ i ≤ τ j ∧ τ j ≤ C_adj ^ 3 * τ i := by
    have hstep : ∀ a b : ℕ, a ≤ b → b < n → b - a ≤ 3 →
        C_adj⁻¹ ^ (b - a) * τ a ≤ τ b ∧ τ b ≤ C_adj ^ (b - a) * τ a := by
      intro a b hab hb _
      induction b with
      | zero => rcases Nat.eq_zero_of_le_zero hab with rfl; simp
      | succ m ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · have ham : a ≤ m := by omega
          have hm1 : m + 1 < n := hb
          have hprev := ih ham (by omega) (by omega)
          have h1 := (hadj R hR m hm1).2
          have hsub : m + 1 - a = (m - a) + 1 := by omega
          rw [hsub, pow_succ, pow_succ]
          constructor
          · have hinv : C_adj⁻¹ * τ m ≤ τ (m + 1) := by
              have := mul_le_mul_of_nonneg_left h1.2 (inv_nonneg.mpr hCpos.le)
              rwa [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul] at this
            calc C_adj⁻¹ ^ (m - a) * C_adj⁻¹ * τ a
                = C_adj⁻¹ * (C_adj⁻¹ ^ (m - a) * τ a) := by ring
              _ ≤ C_adj⁻¹ * τ m := by gcongr; exact hprev.1
              _ ≤ τ (m + 1) := hinv
          · have hmul : τ (m + 1) ≤ C_adj * τ m := by
              have := mul_le_mul_of_nonneg_left h1.1 hCpos.le
              rwa [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at this
            calc τ (m + 1) ≤ C_adj * τ m := hmul
              _ ≤ C_adj * (C_adj ^ (m - a) * τ a) := by gcongr; exact hprev.2
              _ = C_adj ^ (m - a) * C_adj * τ a := by ring
    intro i j hi hj hdist
    have hpow_le : ∀ d ≤ 3, C_adj ^ d ≤ C_adj ^ 3 ∧ C_adj⁻¹ ^ 3 ≤ C_adj⁻¹ ^ d := fun d hd ↦ by
      refine ⟨pow_le_pow_right₀ hC1 hd, ?_⟩
      rw [inv_pow, inv_pow]
      exact inv_anti₀ (pow_pos hCpos d) (pow_le_pow_right₀ hC1 hd)
    rcases le_total i j with hij | hji
    · have h := hstep i j hij hj (by omega)
      have hp := hpow_le (j - i) (by omega)
      have hτi : 0 ≤ τ i := (hτ_pos i hi).le
      exact ⟨(mul_le_mul_of_nonneg_right hp.2 hτi).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right hp.1 hτi)⟩
    · have h := hstep j i hji hi (by omega)
      have hp := hpow_le (i - j) (by omega)
      have hτj : 0 ≤ τ j := (hτ_pos j hj).le
      have h1 : τ i ≤ C_adj ^ 3 * τ j := h.2.trans (mul_le_mul_of_nonneg_right hp.1 hτj)
      have h2 : C_adj⁻¹ ^ 3 * τ j ≤ τ i := (mul_le_mul_of_nonneg_right hp.2 hτj).trans h.1
      constructor
      · have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_pos hCpos 3).le)
        rwa [← mul_assoc, inv_mul_cancel₀ (pow_pos hCpos 3).ne', one_mul, ← inv_pow] at this
      · have := mul_le_mul_of_nonneg_left h2 (pow_pos hCpos 3).le
        rwa [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_pos hCpos 3).ne', one_mul] at this
  have hnb_denom : ∀ i j : ℕ, i < n → j < n → Int.natAbs ((i : ℤ) - j) ≤ n_nb →
      ∀ u ∈ cap i, ∀ v ∈ cap j,
        A_lo * τ i ≤
            ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2) ∧
          ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2) ≤
            A_hi * τ i := by
    intro i j hi hj hnear u hu v hv
    have hnear3 : Int.natAbs ((i : ℤ) - j) ≤ 3 := hn_nb3 ▸ hnear
    have hmid := monomialTau_midpoint_asymp hk hR
      (monomialCap_subset_Icc hk hR hi hu) (monomialCap_subset_Icc hk hR hj hv)
    have hcu := (hcap R hR i hi u hu).2
    have hcv := (hcap R hR j hj v hv).2
    have hij := hadj_iter i j hi hj hnear3
    constructor
    · have hτu : c₄⁻¹ * τ i ≤ monomialTau k R u := by
        have := mul_le_mul_of_nonneg_left hcu.2 (inv_nonneg.mpr hc₄.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc₄.ne', one_mul] at this
      have h1 : A_lo * τ i ≤ α * max (monomialTau k R u) (monomialTau k R v) := by
        dsimp only [A_lo]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hτu.trans (le_max_left _ _)) hα.le
      linarith [hmid.1, norm_nonneg (monomialNormal k u - monomialNormal k v)]
    · have hchain : ∀ a b : ℕ, a ≤ b → b < n → b - a ≤ 3 →
          ∀ x ∈ cap a, ∀ y ∈ cap b,
            dist (monomialNormal k x) (monomialNormal k y) ≤
              ∑ m ∈ Finset.Icc a b, τ m := by
        intro a b hab hb _
        induction b with
        | zero =>
          intro x hx y hy
          have ha0 : a = 0 := by omega
          subst ha0
          rw [Finset.Icc_self, Finset.sum_singleton]
          have hbdd : Bornology.IsBounded (monomialNormal k '' cap 0) :=
            (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, by
              rintro _ ⟨w, hw, rfl⟩
              rw [Metric.mem_closedBall, dist_zero_right,
                monomialNormal_eq_normalVec (monomialCap_subset_Icc hk hR hb hw).1, norm_normalVec]⟩
          exact Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        | succ m ih =>
          intro x hx y hy
          rcases eq_or_lt_of_le hab with rfl | hlt
          · rw [Finset.Icc_self, Finset.sum_singleton]
            have hbdd : Bornology.IsBounded (monomialNormal k '' cap (m + 1)) :=
              (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, by
                rintro _ ⟨w, hw, rfl⟩
                rw [Metric.mem_closedBall, dist_zero_right,
                  monomialNormal_eq_normalVec (monomialCap_subset_Icc hk hR hb hw).1,
                  norm_normalVec]⟩
            exact Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          · set z := monomialCapRight k R m
            have hb' : m + 1 < monomialCapCount k R := hb
            have hz_m : z ∈ cap m := by
              dsimp only [cap]; rw [monomialCap_def]
              exact ⟨(monomialCapLeft_lt_right hk hR (by omega)).le, le_rfl⟩
            have hz_m1 : z ∈ cap (m + 1) := by
              have hsh : z = monomialCapLeft k R (m + 1) := by
                dsimp only [z]
                rw [monomialCapRight_def, monomialCapLeft_def]
                simp only [hb', ↓reduceIte]
              dsimp only [cap]; rw [monomialCap_def]
              exact ⟨hsh.ge, hsh.le.trans (monomialCapLeft_lt_right hk hR hb).le⟩
            have h1 := ih (by omega) (by omega) (by omega) x hx z hz_m
            have hbdd : Bornology.IsBounded (monomialNormal k '' cap (m + 1)) :=
              (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, by
                rintro _ ⟨w, hw, rfl⟩
                rw [Metric.mem_closedBall, dist_zero_right,
                  monomialNormal_eq_normalVec (monomialCap_subset_Icc hk hR hb hw).1,
                  norm_normalVec]⟩
            have h2 := Metric.dist_le_diam_of_mem hbdd ⟨z, hz_m1, rfl⟩ ⟨y, hy, rfl⟩
            have hsum_ins : ∑ r ∈ Finset.Icc a (m + 1), τ r =
                (∑ r ∈ Finset.Icc a m, τ r) + τ (m + 1) := by
              rw [Finset.sum_Icc_succ_top (by omega)]
            rw [hsum_ins]
            exact (dist_triangle _ (monomialNormal k z) _).trans (add_le_add h1 h2)
      have hdist_le : ‖monomialNormal k u - monomialNormal k v‖ ≤ 4 * C_adj ^ 3 * τ i := by
        rw [← dist_eq_norm]
        have hsum_le : ∀ a b : ℕ, a ≤ b → b < n → b - a ≤ 3 → (a = i ∨ b = i) →
            ∑ m ∈ Finset.Icc a b, τ m ≤ 4 * C_adj ^ 3 * τ i := by
          intro a b _ _ _ _
          have hterm : ∀ m ∈ Finset.Icc a b, τ m ≤ C_adj ^ 3 * τ i := fun m hm ↦ by
            have hm' := Finset.mem_Icc.mp hm
            exact (hadj_iter i m hi (by omega) (by omega)).2
          calc ∑ m ∈ Finset.Icc a b, τ m
              ≤ ∑ _m ∈ Finset.Icc a b, C_adj ^ 3 * τ i := Finset.sum_le_sum hterm
            _ = ((Finset.Icc a b).card : ℝ) * (C_adj ^ 3 * τ i) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 4 * (C_adj ^ 3 * τ i) := by
                have hc : ((Finset.Icc a b).card : ℝ) ≤ 4 := by
                  rw [Nat.card_Icc]; exact_mod_cast (by omega : b + 1 - a ≤ 4)
                exact mul_le_mul_of_nonneg_right hc
                  (mul_nonneg (pow_nonneg hCpos.le 3) (hτ_pos i hi).le)
            _ = 4 * C_adj ^ 3 * τ i := by ring
        rcases le_total i j with hle | hge
        · exact (hchain i j hle hj (by omega) u hu v hv).trans
            (hsum_le i j hle hj (by omega) (Or.inl rfl))
        · rw [dist_comm]
          exact (hchain j i hge hi (by omega) v hv u hu).trans
            (hsum_le j i hge hi (by omega) (Or.inr rfl))
      have hτu_le : monomialTau k R u ≤ c₃⁻¹ * C_adj ^ 3 * τ i := by
        have h1 : monomialTau k R u ≤ c₃⁻¹ * τ i := by
          have := mul_le_mul_of_nonneg_left hcu.1 (inv_nonneg.mpr hc₃.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc₃.ne', one_mul] at this
        have hC3 : 1 ≤ C_adj ^ 3 := one_le_pow₀ hC1
        calc monomialTau k R u ≤ c₃⁻¹ * τ i := h1
          _ ≤ c₃⁻¹ * (C_adj ^ 3 * τ i) := by
              gcongr; exact le_mul_of_one_le_left (hτ_pos i hi).le hC3
          _ = c₃⁻¹ * C_adj ^ 3 * τ i := by ring
      have hτv_le : monomialTau k R v ≤ c₃⁻¹ * C_adj ^ 3 * τ i := by
        have h1 : monomialTau k R v ≤ c₃⁻¹ * τ j := by
          have := mul_le_mul_of_nonneg_left hcv.1 (inv_nonneg.mpr hc₃.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc₃.ne', one_mul] at this
        calc monomialTau k R v ≤ c₃⁻¹ * τ j := h1
          _ ≤ c₃⁻¹ * (C_adj ^ 3 * τ i) := by gcongr; exact hij.2
          _ = c₃⁻¹ * C_adj ^ 3 * τ i := by ring
      have hmid_le : monomialTau k R ((u + v) / 2) ≤ c₃⁻¹ * C_adj ^ 3 * τ i :=
        hmid.2.trans (max_le hτu_le hτv_le)
      dsimp only [A_hi]; linarith
  have hfar_denom : ∀ i j : ℕ, i < n → j < n → n_nb < Int.natAbs ((i : ℤ) - j) →
      ∀ u ∈ cap i, ∀ v ∈ cap j,
        ‖monomialNormal k u - monomialNormal k v‖ ≤
            ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2) ∧
          ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2) ≤
            B_hi * ‖monomialNormal k u - monomialNormal k v‖ := by
    intro i j hi hj hfar u hu v hv
    have hτnn : 0 ≤ monomialTau k R ((u + v) / 2) :=
      (monomialTau_pos (k := k) hRpos (by linarith [(monomialCap_subset_Icc hk hR hi hu).1,
        (monomialCap_subset_Icc hk hR hj hv).1])).le
    refine ⟨by linarith, ?_⟩
    have hmid := (monomialTau_midpoint_asymp hk hR
      (monomialCap_subset_Icc hk hR hi hu) (monomialCap_subset_Icc hk hR hj hv)).2
    have hcu := (hcap R hR i hi u hu).2.1
    have hcv := (hcap R hR j hj v hv).2.1
    have hsep' := hsep R hR i j hi hj hfar u hu v hv
    rw [dist_eq_norm] at hsep'
    have hmax : max (monomialTau k R u) (monomialTau k R v) ≤ c₃⁻¹ * (τ i + τ j) := by
      refine max_le ?_ ?_
      · have := mul_le_mul_of_nonneg_left hcu (inv_nonneg.mpr hc₃.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc₃.ne', one_mul] at this
        exact this.trans
          (mul_le_mul_of_nonneg_left (by linarith [hτ_pos j hj]) (inv_nonneg.mpr hc₃.le))
      · have := mul_le_mul_of_nonneg_left hcv (inv_nonneg.mpr hc₃.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc₃.ne', one_mul] at this
        exact this.trans
          (mul_le_mul_of_nonneg_left (by linarith [hτ_pos i hi]) (inv_nonneg.mpr hc₃.le))
    have hτ_le : monomialTau k R ((u + v) / 2) ≤
        (c₃ * c_sep)⁻¹ * ‖monomialNormal k u - monomialNormal k v‖ := by
      have h1 : τ i + τ j ≤ c_sep⁻¹ * ‖monomialNormal k u - monomialNormal k v‖ := by
        have := mul_le_mul_of_nonneg_left hsep' (inv_nonneg.mpr hc_sep.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_sep.ne', one_mul] at this
      calc monomialTau k R ((u + v) / 2) ≤ c₃⁻¹ * (τ i + τ j) := hmid.trans hmax
        _ ≤ c₃⁻¹ * (c_sep⁻¹ * ‖monomialNormal k u - monomialNormal k v‖) := by gcongr
        _ = (c₃ * c_sep)⁻¹ * ‖monomialNormal k u - monomialNormal k v‖ := by rw [mul_inv]; ring
    dsimp only [B_hi]; linarith
  -- Replace `f` by its measurable representative `fm` and clamp coordinates to `[0, 1]`.
  let fm : ℝ → ℂ := hf.mk f
  have hfm_meas : Measurable fm := hf.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[monomialSigma k] fm := hf.ae_eq_mk
  let gm : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖fm t‖ ^ 2)
  have hgm_meas : Measurable gm := (hfm_meas.norm.pow_const 2).ennreal_ofReal
  have hsupp : ∀ᵐ t ∂monomialSigma k, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change monomialSigma k (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [monomialSigma_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_nn : ∀ t, 0 ≤ clamp t := fun _ ↦ le_max_left _ _
  have hclamp_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp t = t := fun t ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let Nc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ normalVec (Real.arctan (k * (clamp t) ^ (k - 1)))
  have hNc_cont : Continuous Nc := by
    have hfun : Nc = fun t ↦ (-Real.sin (Real.arctan (k * (clamp t) ^ (k - 1)))) • planeVec 1 0 +
        Real.cos (Real.arctan (k * (clamp t) ^ (k - 1))) • planeVec 0 1 := by
      ext t idx; fin_cases idx <;> simp [Nc, normalVec_def, planeVec_def]
    rw [hfun]
    have hang : Continuous (fun t : ℝ ↦ Real.arctan (k * (clamp t) ^ (k - 1))) :=
      Real.continuous_arctan.comp (continuous_const.mul
        (hclamp_cont.rpow_const (fun _ ↦ Or.inr (by linarith))))
    exact ((Real.continuous_sin.comp hang).neg.smul continuous_const).add
      ((Real.continuous_cos.comp hang).smul continuous_const)
  have hNc_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Nc t = monomialNormal k t := fun t ht ↦ by
    dsimp only [Nc]
    rw [hclamp_eq t ht, monomialNormal_eq_normalVec ht.1]
  let τc : ℝ × ℝ → ℝ := fun p ↦
    R ^ (-(1 / 2 : ℝ)) * ((clamp p.1 + clamp p.2) / 2 + R ^ (-(1 / k))) ^ ((k - 2) / 2)
  have hτc_cont : Continuous τc :=
    continuous_const.mul
      ((((hclamp_cont.comp continuous_fst).add (hclamp_cont.comp continuous_snd)).div_const 2).add
        continuous_const |>.rpow_const fun _ ↦ Or.inr (by linarith))
  have hτc_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      τc (u, v) = monomialTau k R ((u + v) / 2) := fun u hu v hv ↦ by
    dsimp only [τc]
    rw [hclamp_eq u hu, hclamp_eq v hv, ← monomialTau_def]
  let Km : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖fm p.1‖ ^ 2 * ‖fm p.2‖ ^ 2 / (‖Nc p.1 - Nc p.2‖ + τc p))
  have hKm_meas : Measurable Km :=
    ((((hfm_meas.comp measurable_fst).norm.pow_const 2).mul
      ((hfm_meas.comp measurable_snd).norm.pow_const 2)).div
      (((hNc_cont.comp continuous_fst).sub (hNc_cont.comp continuous_snd)).norm.add
        hτc_cont).measurable).ennreal_ofReal
  have hM_gm : ∀ j, M j = ∫⁻ t in cap j, gm t ∂monomialSigma k := fun j ↦ by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hfm_ae] with t ht
    simp [gm, ht]
  have hE_Km : monomialEnergy k R f =
      ∫⁻ u, ∫⁻ v, Km (u, v) ∂monomialSigma k ∂monomialSigma k := by
    rw [monomialEnergy_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_ae, hsupp] with u hu hsu
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_ae, hsupp] with v hv hsv
    dsimp only [Km]
    rw [hu, hv, hNc_eq u hsu, hNc_eq v hsv, hτc_eq u hsu v hsv]
  have _ : IsFiniteMeasure (monomialSigma k) := isFiniteMeasure_monomialSigma hk
  have hE_split : monomialEnergy k R f =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∫⁻ u in cap i, ∫⁻ v in cap j, Km (u, v) ∂monomialSigma k ∂monomialSigma k := by
    rw [hE_Km]
    let inner : ℝ → ℝ≥0∞ := fun u ↦
      ∑ j ∈ Finset.range n, ∫⁻ v in cap j, Km (u, v) ∂monomialSigma k
    have hinner : ∀ u, (∫⁻ v, Km (u, v) ∂monomialSigma k) = inner u := by
      intro u
      have h1 := lintegral_finset_sum_measure_local (Finset.range n)
        (fun j ↦ (monomialSigma k).restrict (cap j)) (fun v ↦ Km (u, v))
      rwa [← monomialSigma_eq_sum_caps hk hR] at h1
    simp_rw [hinner]
    have houter := lintegral_finset_sum_measure_local (Finset.range n)
      (fun i ↦ (monomialSigma k).restrict (cap i)) inner
    rw [← monomialSigma_eq_sum_caps hk hR] at houter
    rw [houter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact lintegral_finset_sum_fn_local (Finset.range n)
      (f := fun j u ↦ ∫⁻ v in cap j, Km (u, v) ∂monomialSigma k)
      (fun j _ ↦ hKm_meas.lintegral_prod_right') ((monomialSigma k).restrict (cap i))
  have hconst_int : ∀ i j : ℕ, ∀ c : ℝ, 0 < c →
      ∫⁻ u in cap i, ∫⁻ v in cap j,
        ENNReal.ofReal (‖fm u‖ ^ 2 * ‖fm v‖ ^ 2 / c) ∂monomialSigma k ∂monomialSigma k =
      (M i * M j) / ENNReal.ofReal c := by
    intro i j c hc
    have hrew : ∀ u v : ℝ,
        ENNReal.ofReal (‖fm u‖ ^ 2 * ‖fm v‖ ^ 2 / c) =
          gm u * (gm v * (ENNReal.ofReal c)⁻¹) := fun u v ↦ by
      rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_mul (sq_nonneg _), div_eq_mul_inv,
        mul_assoc]
    simp_rw [hrew]
    have h1 : ∀ u : ℝ,
        ∫⁻ v in cap j, gm u * (gm v * (ENNReal.ofReal c)⁻¹) ∂monomialSigma k =
          gm u * (M j * (ENNReal.ofReal c)⁻¹) := fun u ↦ by
      rw [lintegral_const_mul _ (hgm_meas.mul_const _), lintegral_mul_const _ hgm_meas, ← hM_gm j]
    simp_rw [h1]
    rw [lintegral_mul_const _ hgm_meas, ← hM_gm i, ← mul_assoc, ← div_eq_mul_inv]
  let near : ℕ → Finset ℕ := fun i ↦
    (Finset.range n).filter (fun j : ℕ ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ n_nb)
  let far : ℕ → Finset ℕ := fun i ↦
    (Finset.range n).filter (fun j : ℕ ↦ n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)))
  let term : ℕ → ℕ → ℝ≥0∞ := fun i j ↦
    ∫⁻ u in cap i, ∫⁻ v in cap j, Km (u, v) ∂monomialSigma k ∂monomialSigma k
  have hsplit_nf : ∀ i, ∑ j ∈ Finset.range n, term i j =
      (∑ j ∈ near i, term i j) + ∑ j ∈ far i, term i j := by
    intro i
    have hfar_eq : far i =
        (Finset.range n).filter (fun j : ℕ ↦ ¬Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ n_nb) := by
      ext j; simp [far]
    rw [hfar_eq]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun j : ℕ ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ n_nb) (term i)).symm
  have hE_nf : monomialEnergy k R f =
      (∑ i ∈ Finset.range n, ∑ j ∈ near i, term i j) +
        ∑ i ∈ Finset.range n, ∑ j ∈ far i, term i j := by
    rw [hE_split, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hsplit_nf i
  have hcap_meas : ∀ j, MeasurableSet (cap j) := fun j ↦ by
    dsimp only [cap]; rw [monomialCap_def]; exact measurableSet_Icc
  have hterm_near_bounds : ∀ i < n, ∀ j < n, Int.natAbs ((i : ℤ) - j) ≤ n_nb →
      (M i * M j) / ENNReal.ofReal (A_hi * τ i) ≤ term i j ∧
        term i j ≤ (M i * M j) / ENNReal.ofReal (A_lo * τ i) := by
    intro i hi j hj hnear
    have hτi := hτ_pos i hi
    have hc_hi : 0 < A_hi * τ i := mul_pos hAhi hτi
    have hc_lo : 0 < A_lo * τ i := mul_pos hAlo hτi
    rw [← hconst_int i j (A_hi * τ i) hc_hi, ← hconst_int i j (A_lo * τ i) hc_lo]
    constructor
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas i)] with u hu
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas j)] with v hv
      have hu01 := monomialCap_subset_Icc hk hR hi hu
      have hv01 := monomialCap_subset_Icc hk hR hj hv
      dsimp only [Km]
      rw [hNc_eq u hu01, hNc_eq v hv01, hτc_eq u hu01 v hv01]
      have hden := hnb_denom i j hi hj hnear u hu v hv
      have hd_pos : 0 < ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2) :=
        lt_of_lt_of_le hc_lo hden.1
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left (by positivity) hd_pos hden.2)
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas i)] with u hu
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas j)] with v hv
      have hu01 := monomialCap_subset_Icc hk hR hi hu
      have hv01 := monomialCap_subset_Icc hk hR hj hv
      dsimp only [Km]
      rw [hNc_eq u hu01, hNc_eq v hv01, hτc_eq u hu01 v hv01]
      have hden := hnb_denom i j hi hj hnear u hu v hv
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left (by positivity) hc_lo hden.1)
  have hterm_far_bounds : ∀ i < n, ∀ j < n, n_nb < Int.natAbs ((i : ℤ) - j) →
      let Fij := ∫⁻ u in cap i, ∫⁻ v in cap j,
        ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 / ‖monomialNormal k u - monomialNormal k v‖)
        ∂monomialSigma k ∂monomialSigma k
      ENNReal.ofReal B_hi⁻¹ * Fij ≤ term i j ∧ term i j ≤ Fij := by
    intro i hi j hj hfar
    dsimp only
    have hFij_fm : (∫⁻ u in cap i, ∫⁻ v in cap j,
        ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 / ‖monomialNormal k u - monomialNormal k v‖)
        ∂monomialSigma k ∂monomialSigma k) =
      ∫⁻ u in cap i, ∫⁻ v in cap j,
        ENNReal.ofReal (‖fm u‖ ^ 2 * ‖fm v‖ ^ 2 / ‖monomialNormal k u - monomialNormal k v‖)
        ∂monomialSigma k ∂monomialSigma k := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfm_ae] with u hu
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfm_ae] with v hv
      rw [hu, hv]
    rw [hFij_fm]
    constructor
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas i)] with u hu
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas j)] with v hv
      have hu01 := monomialCap_subset_Icc hk hR hi hu
      have hv01 := monomialCap_subset_Icc hk hR hj hv
      dsimp only [Km]
      rw [hNc_eq u hu01, hNc_eq v hv01, hτc_eq u hu01 v hv01,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hBhi.le)]
      apply ENNReal.ofReal_le_ofReal
      have hsep_uv := hsep R hR i j hi hj hfar u hu v hv
      rw [dist_eq_norm] at hsep_uv
      have hNpos : 0 < ‖monomialNormal k u - monomialNormal k v‖ :=
        lt_of_lt_of_le (mul_pos hc_sep (add_pos (hτ_pos i hi) (hτ_pos j hj))) hsep_uv
      have hden := (hfar_denom i j hi hj hfar u hu v hv).2
      have hd_pos : 0 < ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2) :=
        lt_of_lt_of_le hNpos (hfar_denom i j hi hj hfar u hu v hv).1
      rw [show B_hi⁻¹ * (‖fm u‖ ^ 2 * ‖fm v‖ ^ 2 / ‖monomialNormal k u - monomialNormal k v‖) =
        ‖fm u‖ ^ 2 * ‖fm v‖ ^ 2 / (B_hi * ‖monomialNormal k u - monomialNormal k v‖) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) hd_pos hden
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas i)] with u hu
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hcap_meas j)] with v hv
      have hu01 := monomialCap_subset_Icc hk hR hi hu
      have hv01 := monomialCap_subset_Icc hk hR hj hv
      dsimp only [Km]
      rw [hNc_eq u hu01, hNc_eq v hv01, hτc_eq u hu01 v hv01]
      have hsep_uv := hsep R hR i j hi hj hfar u hu v hv
      rw [dist_eq_norm] at hsep_uv
      have hNpos : 0 < ‖monomialNormal k u - monomialNormal k v‖ :=
        lt_of_lt_of_le (mul_pos hc_sep (add_pos (hτ_pos i hi) (hτ_pos j hj))) hsep_uv
      have hden := (hfar_denom i j hi hj hfar u hu v hv).1
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hNpos hden)
  -- Lower bound assembly
  have hnear_lo : ENNReal.ofReal A_hi⁻¹ * diagSum ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ near i, term i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hmem_ii : i ∈ near i := by
      simp [near, hi', hn_nb3]
    have hdiag_le : term i i ≤ ∑ j ∈ near i, term i j :=
      Finset.single_le_sum (fun _ _ ↦ bot_le) hmem_ii
    have hbd := (hterm_near_bounds i hi' i hi' (by simp [hn_nb3])).1
    have hrew : ENNReal.ofReal A_hi⁻¹ * (M i ^ 2 / ENNReal.ofReal (τ i)) =
        (M i * M i) / ENNReal.ofReal (A_hi * τ i) := by
      have hτi := hτ_pos i hi'
      rw [sq, ENNReal.ofReal_mul hAhi.le, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hAhi).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos hAhi]
      ring
    exact (hrew ▸ hbd).trans hdiag_le
  have hfar_lo : ENNReal.ofReal B_hi⁻¹ * farSum ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ far i, term i j := by
    dsimp only [farSum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact (hterm_near_bounds 0 (one_le_monomialCapCount hk hR) 0 (one_le_monomialCapCount hk hR)
      (by simp) |>.1 |> fun _ ↦
        (hterm_far_bounds i hi' j (Finset.mem_range.mp hj'.1) hj'.2).1)
  -- Upper bound assembly
  have hcard_near : ∀ i, (near i).card ≤ 7 := fun i ↦ by
    have hsub : near i ⊆ Finset.Icc (i - 3) (i + 3) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      rw [hn_nb3] at hj'
      rw [Finset.mem_Icc]
      omega
    calc (near i).card ≤ (Finset.Icc (i - 3) (i + 3)).card := Finset.card_le_card hsub
      _ = (i + 3) + 1 - (i - 3) := Nat.card_Icc _ _
      _ ≤ 7 := by omega
  have hnear_hi : (∑ i ∈ Finset.range n, ∑ j ∈ near i, term i j) ≤
      ENNReal.ofReal (7 * (1 + C_adj ^ 3) * A_lo⁻¹) * diagSum := by
    set D : ℕ → ℝ≥0∞ := fun i ↦ M i ^ 2 / ENNReal.ofReal (τ i)
    have hpw : ∀ i ∈ Finset.range n, ∀ j ∈ near i,
        term i j ≤ ENNReal.ofReal A_lo⁻¹ * (D i + ENNReal.ofReal (C_adj ^ 3) * D j) := by
      intro i hi j hj
      have hi' : i < n := Finset.mem_range.mp hi
      have hj_f := Finset.mem_filter.mp hj
      have hj' : j < n := Finset.mem_range.mp hj_f.1
      have hnear3 : Int.natAbs ((i : ℤ) - j) ≤ 3 := hn_nb3 ▸ hj_f.2
      have h1 := (hterm_near_bounds i hi' j hj' hj_f.2).2
      have hτi := hτ_pos i hi'
      have hτj := hτ_pos j hj'
      have hrew : (M i * M j) / ENNReal.ofReal (A_lo * τ i) =
          ENNReal.ofReal A_lo⁻¹ * ((M i * M j) * (ENNReal.ofReal (τ i))⁻¹) := by
        rw [ENNReal.ofReal_mul hAlo.le, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hAlo).ne')
            (Or.inl ENNReal.ofReal_ne_top),
          ← ENNReal.ofReal_inv_of_pos hAlo]
        ring
      have hinv_cmp : (ENNReal.ofReal (τ i))⁻¹ ≤
          ENNReal.ofReal (C_adj ^ 3) * (ENNReal.ofReal (τ j))⁻¹ := by
        have hτ_cmp : C_adj⁻¹ ^ 3 * τ j ≤ τ i := (hadj_iter j i hj' hi' (by omega)).1
        have hinv_real : (τ i)⁻¹ ≤ C_adj ^ 3 * (τ j)⁻¹ := by
          have hc3 : 0 < C_adj ^ 3 := pow_pos hCpos 3
          have hmul : (C_adj ^ 3)⁻¹ * τ j ≤ τ i := by rwa [inv_pow] at hτ_cmp
          rw [inv_le_iff_one_le_mul₀ hτi]
          have h2 : 1 ≤ C_adj ^ 3 * (τ j)⁻¹ * ((C_adj ^ 3)⁻¹ * τ j) := by
            field_simp [hc3.ne', hτj.ne']; rfl
          exact h2.trans (mul_le_mul_of_nonneg_left hmul (by positivity))
        rw [← ENNReal.ofReal_inv_of_pos hτi, ← ENNReal.ofReal_inv_of_pos hτj,
          ← ENNReal.ofReal_mul (pow_nonneg hCpos.le 3)]
        exact ENNReal.ofReal_le_ofReal hinv_real
      calc term i j ≤ (M i * M j) / ENNReal.ofReal (A_lo * τ i) := h1
        _ = ENNReal.ofReal A_lo⁻¹ * ((M i * M j) * (ENNReal.ofReal (τ i))⁻¹) := hrew
        _ ≤ ENNReal.ofReal A_lo⁻¹ *
              ((M i ^ 2 + M j ^ 2) * (ENNReal.ofReal (τ i))⁻¹) := by
            gcongr; exact ennreal_mul_le_sq_add_sq _ _
        _ = ENNReal.ofReal A_lo⁻¹ *
              (M i ^ 2 * (ENNReal.ofReal (τ i))⁻¹ + M j ^ 2 * (ENNReal.ofReal (τ i))⁻¹) := by
            rw [add_mul]
        _ ≤ ENNReal.ofReal A_lo⁻¹ *
              (D i + M j ^ 2 * (ENNReal.ofReal (C_adj ^ 3) * (ENNReal.ofReal (τ j))⁻¹)) := by
            dsimp only [D]; rw [div_eq_mul_inv]; gcongr
        _ = ENNReal.ofReal A_lo⁻¹ * (D i + ENNReal.ofReal (C_adj ^ 3) * D j) := by
            dsimp only [D]; simp only [div_eq_mul_inv]; ring
    have hsum1 : (∑ i ∈ Finset.range n, ∑ _j ∈ near i, D i) ≤ 7 * diagSum := by
      have hle : ∀ i ∈ Finset.range n, ∑ _j ∈ near i, D i ≤ 7 * D i := fun i _ ↦ by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc_le : ((near i).card : ℝ≥0∞) ≤ 7 := by exact_mod_cast hcard_near i
        exact mul_le_mul_of_nonneg_right hc_le bot_le
      exact (Finset.sum_le_sum hle).trans_eq (Finset.mul_sum _ _ _).symm
    have hsum2 : (∑ i ∈ Finset.range n, ∑ j ∈ near i, D j) ≤ 7 * diagSum := by
      have hcomm : (∑ i ∈ Finset.range n, ∑ j ∈ near i, D j) =
          ∑ j ∈ Finset.range n, ∑ _i ∈ near j, D j := by
        refine Finset.sum_comm' fun i j ↦ ?_
        simp only [near, Finset.mem_range, Finset.mem_filter]
        have hsym : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by
          rw [← Int.natAbs_neg, neg_sub]
        rw [hsym]; tauto
      rw [hcomm]
      exact hsum1
    calc ∑ i ∈ Finset.range n, ∑ j ∈ near i, term i j
        ≤ ∑ i ∈ Finset.range n, ∑ j ∈ near i,
            ENNReal.ofReal A_lo⁻¹ * (D i + ENNReal.ofReal (C_adj ^ 3) * D j) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpw i hi j hj
      _ = ENNReal.ofReal A_lo⁻¹ *
            ((∑ i ∈ Finset.range n, ∑ _j ∈ near i, D i) +
              ENNReal.ofReal (C_adj ^ 3) * (∑ i ∈ Finset.range n, ∑ j ∈ near i, D j)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal A_lo⁻¹ *
            (7 * diagSum + ENNReal.ofReal (C_adj ^ 3) * (7 * diagSum)) := by
          gcongr
      _ = ENNReal.ofReal (7 * (1 + C_adj ^ 3) * A_lo⁻¹) * diagSum := by
          have h7 : (7 : ℝ≥0∞) = ENNReal.ofReal 7 := by norm_num
          rw [h7, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add zero_le_one (pow_nonneg hCpos.le 3), ENNReal.ofReal_one]
          ring
  have hfar_hi : (∑ i ∈ Finset.range n, ∑ j ∈ far i, term i j) ≤ farSum := by
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact (hterm_far_bounds i hi' j (Finset.mem_range.mp hj'.1) hj'.2).2
  rw [hE_nf]
  constructor
  · have hc1_a : c₁ ≤ A_hi⁻¹ := min_le_left _ _
    have hc1_b : c₁ ≤ B_hi⁻¹ := min_le_right _ _
    calc ENNReal.ofReal c₁ * (diagSum + farSum)
        = ENNReal.ofReal c₁ * diagSum + ENNReal.ofReal c₁ * farSum := mul_add _ _ _
      _ ≤ ENNReal.ofReal A_hi⁻¹ * diagSum + ENNReal.ofReal B_hi⁻¹ * farSum := by gcongr
      _ ≤ (∑ i ∈ Finset.range n, ∑ j ∈ near i, term i j) +
            ∑ i ∈ Finset.range n, ∑ j ∈ far i, term i j := add_le_add hnear_lo hfar_lo
  · have hc2_a : 7 * (1 + C_adj ^ 3) * A_lo⁻¹ ≤ c₂ := le_max_left _ _
    have hc2_b : 1 ≤ c₂ := le_max_right _ _
    calc (∑ i ∈ Finset.range n, ∑ j ∈ near i, term i j) +
            ∑ i ∈ Finset.range n, ∑ j ∈ far i, term i j
        ≤ ENNReal.ofReal (7 * (1 + C_adj ^ 3) * A_lo⁻¹) * diagSum + 1 * farSum := by
          rw [one_mul]; exact add_le_add hnear_hi hfar_hi
      _ = ENNReal.ofReal (7 * (1 + C_adj ^ 3) * A_lo⁻¹) * diagSum +
            ENNReal.ofReal 1 * farSum := by rw [ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal c₂ * diagSum + ENNReal.ofReal c₂ * farSum := by gcongr
      _ = ENNReal.ofReal c₂ * (diagSum + farSum) := (mul_add _ _ _).symm

/-- Proposition `prop:radius-comparison-monomial` (Energy comparison): for real $k \ge 3$,
$R \ge 1$, $\lambda \ge 1$, and any $f : \mathbb{R} \to \mathbb{C}$,
$\mathcal{E}_{\lambda R, k}(f) \le \lambda^{(k - 1) / k} \mathcal{E}_{R, k}(f)$. -/
theorem radius_comparison_monomial {k R lam : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) (hlam : 1 ≤ lam)
    (f : ℝ → ℂ) :
    monomialEnergy k (lam * R) f ≤
      ENNReal.ofReal (lam ^ ((k - 1) / k)) * monomialEnergy k R f := by
  have hRpos : 0 < R := by linarith
  have hlampos : 0 < lam := by linarith
  have hsupp : ∀ᵐ t ∂monomialSigma k, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change monomialSigma k (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [monomialSigma_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  rw [monomialEnergy_def, monomialEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hsupp] with u hu
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hsupp] with v hv
  set t := (u + v) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hu.1, hv.1]
  have hτ_cmp : lam ^ (-((k - 1) / k)) * monomialTau k R t ≤ monomialTau k (lam * R) t := by
    rw [monomialTau_def, monomialTau_def,
      Real.mul_rpow hlampos.le hRpos.le, Real.mul_rpow hlampos.le hRpos.le]
    have hlam_le1 : lam ^ (-(1 / k)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlam (by
        have : (0 : ℝ) < 1 / k := by positivity
        linarith)
    have hbase :
        lam ^ (-(1 / k)) * (t + R ^ (-(1 / k))) ≤ t + lam ^ (-(1 / k)) * R ^ (-(1 / k)) := by
      have : lam ^ (-(1 / k)) * t ≤ t := mul_le_of_le_one_left ht0 hlam_le1
      linarith
    have hpow : (lam ^ (-(1 / k))) ^ ((k - 2) / 2) * (t + R ^ (-(1 / k))) ^ ((k - 2) / 2) ≤
        (t + lam ^ (-(1 / k)) * R ^ (-(1 / k))) ^ ((k - 2) / 2) := by
      rw [← Real.mul_rpow (Real.rpow_nonneg hlampos.le _)
        (add_nonneg ht0 (Real.rpow_nonneg hRpos.le _))]
      exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
    have hexp : lam ^ (-(1 / 2 : ℝ)) * (lam ^ (-(1 / k))) ^ ((k - 2) / 2) =
        lam ^ (-((k - 1) / k)) := by
      rw [← Real.rpow_mul hlampos.le, ← Real.rpow_add hlampos]
      congr 1; field_simp; ring
    have hRhalf : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hRpos.le _
    calc lam ^ (-((k - 1) / k)) * (R ^ (-(1 / 2 : ℝ)) * (t + R ^ (-(1 / k))) ^ ((k - 2) / 2))
        = lam ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) *
            ((lam ^ (-(1 / k))) ^ ((k - 2) / 2) * (t + R ^ (-(1 / k))) ^ ((k - 2) / 2)) := by
            rw [← hexp]; ring
      _ ≤ lam ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) *
            (t + lam ^ (-(1 / k)) * R ^ (-(1 / k))) ^ ((k - 2) / 2) := by gcongr
  have hlam_pow_le1 : lam ^ (-((k - 1) / k)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlam
      (neg_nonpos.mpr (div_nonneg (by linarith) (by linarith)))
  have hN_cmp : lam ^ (-((k - 1) / k)) * ‖monomialNormal k u - monomialNormal k v‖ ≤
      ‖monomialNormal k u - monomialNormal k v‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hlam_pow_le1
  have hD_pos : 0 < ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R t :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (monomialTau_pos (k := k) hRpos ht0)
  have hD_cmp : lam ^ (-((k - 1) / k)) *
        (‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R t) ≤
      ‖monomialNormal k u - monomialNormal k v‖ + monomialTau k (lam * R) t := by linarith
  have hinv_eq : (lam ^ (-((k - 1) / k)))⁻¹ = lam ^ ((k - 1) / k) := by
    rw [Real.rpow_neg hlampos.le, inv_inv]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlampos.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hnum : 0 ≤ ‖f u‖ ^ 2 * ‖f v‖ ^ 2 := by positivity
  have hmul_eq : lam ^ ((k - 1) / k) *
      (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
        (‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R t)) =
      ‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
        (lam ^ (-((k - 1) / k)) *
          (‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R t)) := by
    rw [← hinv_eq]; field_simp
  rw [hmul_eq]
  exact div_le_div_of_nonneg_left hnum
    (mul_pos (Real.rpow_pos_of_pos hlampos _) hD_pos) hD_cmp

end Papers.arxiv_2609_20643
