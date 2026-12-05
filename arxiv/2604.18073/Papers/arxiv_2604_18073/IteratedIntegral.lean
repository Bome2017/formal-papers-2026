module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Caolin, "Pick-up Sticks and the
   General Fibonacci Numbers", arXiv:2604.18073, https://arxiv.org/abs/2604.18073. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18073.FibonacciMatrix
public import Papers.arxiv_2604_18073.OrderStatRepresentation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Iterated Exponential Integration for Polygon Avoidance

This module evaluates the `n`-dimensional Lebesgue integral obtained in
`OrderStatRepresentation.lean` by peeling off the variables `x_{n-1}, ..., x_k` one by one via
Tonelli's theorem (`lintegral_prod_symm`) and evaluating the remaining `k`-dimensional positive
orthant integral into the product formula involving `vecR` and `kStepFib`.

## Main declarations

* `Papers.arxiv_2604_18073.tailIdx`: tail-aligned coordinate projection `Fin m → Fin k`.
* `Papers.arxiv_2604_18073.regionSet`: the nested positive integration domain
  `{x : Fin m → ℝ | (∀ i, 0 < x i) ∧ ∀ j, lowerBound k j x ≤ x j}`.
* `Papers.arxiv_2604_18073.weightedExpIntegral`: the exponential integral weighted by
  `v (tailIdx hk r)` over `regionSet k m`.
* `Papers.arxiv_2604_18073.weightedExpIntegral_base`: exact product evaluation at `m = k`.
* `Papers.arxiv_2604_18073.weightedExpIntegral_succ`: one-step recursive evaluation from `m + 1`
  to `m` with matrix update `matA k *ᵥ v`.
* `Papers.arxiv_2604_18073.lintegral_regionSet_eq_prod_vecR`: evaluation of the unweighted
  integral over `regionSet k n` (`2 ≤ k ≤ n`) in terms of `vecR`.
* `Papers.arxiv_2604_18073.lintegral_regionSet_eq_prod_kStepFib`: evaluation of the unweighted
  integral over `regionSet k n` (`2 ≤ k ≤ n`) in terms of `kStepFib`.

## Source correspondence

* `main.tex`, Section 2, proof of Theorem 1:
  * Inductive evaluation of `I_l^{(k)}` via `A_k`: `weightedExpIntegral`,
    `weightedExpIntegral_succ`, `weightedExpIntegral_eq_prod_vecR`.
  * Final integration over `x_1, ..., x_k` and substitution of Lemma 2:
    `weightedExpIntegral_base`, `lintegral_regionSet_eq_prod_vecR`,
    `lintegral_regionSet_eq_prod_kStepFib`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2604_18073

/-! ### Tail index map and integration domain -/

/-- Tail-aligned index map sending `r : Fin m` to `⟨min (k - 1) (r.1 - (m - k)), _⟩ : Fin k`
(for `k ≤ m`, this equals `r.1 - (m - k)`). -/
@[expose] def tailIdx {k m : ℕ} (_hk : 2 ≤ k) (r : Fin m) : Fin k :=
  ⟨min (k - 1) (r.1 - (m - k)), by omega⟩

/-- Value of `tailIdx` in `ℕ` when `k ≤ m`. -/
@[simp, grind =]
theorem tailIdx_val {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (r : Fin m) :
    (tailIdx hk r).1 = r.1 - (m - k) := by
  dsimp [tailIdx]
  omega

/-- At the base dimension `m = k`, `tailIdx` is the identity on `Fin k`. -/
@[simp]
theorem tailIdx_self {k : ℕ} (hk : 2 ≤ k) (r : Fin k) :
    (tailIdx hk r : Fin k) = r := by
  ext
  simp

/-- At the final coordinate `Fin.last m` of `Fin (m + 1)`, `tailIdx` hits `⟨k - 1, _⟩` when
`k ≤ m`. -/
@[simp]
theorem tailIdx_last {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) :
    tailIdx hk (Fin.last m) = ⟨k - 1, by omega⟩ := by
  ext
  rw [tailIdx_val hk (by omega)]
  dsimp
  omega

/-- Key exponent-update identity for one integration step: combining the `castSucc` weight with
`min (k - 1) (m - 1 - q)` times the last weight yields `(matA k *ᵥ v) (tailIdx hk q)`. -/
theorem tailIdx_castSucc_add_min_mul {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m)
    (v : Fin k → ℝ) (q : Fin m) :
    v (tailIdx hk q.castSucc) +
        ((min (k - 1) (m - 1 - q.1) : ℕ) : ℝ) * v ⟨k - 1, by omega⟩ =
      (matA k *ᵥ v) (tailIdx hk q) := by
  rw [matA_mulVec_apply hk]
  have hidx : (tailIdx hk q.castSucc : Fin k) = ⟨(tailIdx hk q).1 - 1, by omega⟩ := by
    ext
    dsimp
    rw [tailIdx_val hk (by omega : k ≤ m + 1), tailIdx_val hk hm]
    simp only [Fin.val_castSucc]
    omega
  have hnat : min (k - 1) (m - 1 - q.1) = k - 1 - (tailIdx hk q).1 := by
    rw [tailIdx_val hk hm]
    omega
  have hle1 : (tailIdx hk q).1 ≤ k - 1 := by
    have hlt := (tailIdx hk q).isLt
    omega
  have hk1 : 1 ≤ k := by omega
  have hcoeff : ((min (k - 1) (m - 1 - q.1) : ℕ) : ℝ) =
      (k : ℝ) - 1 - ((tailIdx hk q).1 : ℝ) := by
    rw [hnat, Nat.cast_sub hle1, Nat.cast_sub hk1, Nat.cast_one]
  rw [hidx, hcoeff]

/-- The nested positive integration domain
`{x : Fin m → ℝ | (∀ i, 0 < x i) ∧ ∀ j : Fin m, lowerBound k j x ≤ x j}`. -/
@[expose] def regionSet (k m : ℕ) : Set (Fin m → ℝ) :=
  {x : Fin m → ℝ | (∀ i, 0 < x i) ∧ ∀ j : Fin m, lowerBound k j x ≤ x j}

/-- Definitional unfolding of `regionSet`. -/
theorem regionSet_def (k m : ℕ) :
    regionSet k m = {x : Fin m → ℝ | (∀ i, 0 < x i) ∧ ∀ j : Fin m, lowerBound k j x ≤ x j} :=
  rfl

/-- Membership characterization for `regionSet`. -/
@[simp, grind =]
theorem mem_regionSet_iff {k m : ℕ} {x : Fin m → ℝ} :
    x ∈ regionSet k m ↔ (∀ i, 0 < x i) ∧ ∀ j : Fin m, lowerBound k j x ≤ x j :=
  Iff.rfl

/-- `regionSet k m` is measurable. -/
theorem measurableSet_regionSet (k m : ℕ) : MeasurableSet (regionSet k m) := by
  have hsplit : regionSet k m =
      {x : Fin m → ℝ | ∀ i, 0 < x i} ∩ {x : Fin m → ℝ | ∀ j : Fin m, lowerBound k j x ≤ x j} :=
    rfl
  rw [hsplit]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_lowerBound k j) (measurable_pi_apply j)

/-- When `m ≤ k`, `regionSet k m` is the open positive orthant `Set.univ.pi (fun _ ↦ Ioi 0)`. -/
theorem regionSet_eq_pi_Ioi {k m : ℕ} (hmk : m ≤ k) :
    regionSet k m = Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)) := by
  ext x
  simp only [mem_regionSet_iff, Set.mem_univ_pi, Set.mem_Ioi, and_iff_left_iff_imp]
  intro hx j
  rw [lowerBound_of_lt (by omega : j.1 < k)]
  exact (hx j).le

/-- Splitting membership of `Fin.snoc y z` in `regionSet k (m + 1)` when `k ≤ m`. -/
theorem snoc_mem_regionSet_iff {k m : ℕ} (hm : k ≤ m) (y : Fin m → ℝ) (z : ℝ) :
    Fin.snoc y z ∈ regionSet k (m + 1) ↔
      y ∈ regionSet k m ∧ 0 < z ∧
        ∑ r : Fin m, ((min (k - 1) (m - 1 - r.1) : ℕ) : ℝ) * y r ≤ z := by
  simp only [mem_regionSet_iff, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hcast : ∀ r : Fin m, lowerBound k r.castSucc (Fin.snoc y z) = lowerBound k r y := by
    intro r
    rw [lowerBound_castSucc]
    simp
  have hlast : lowerBound k (Fin.last m) (Fin.snoc y z) =
      ∑ r : Fin m, ((min (k - 1) (m - 1 - r.1) : ℕ) : ℝ) * y r := by
    rw [lowerBound_snoc_last, ite_eq_right (not_lt.mpr hm)]
  simp_rw [hcast]
  rw [hlast]
  tauto

/-! ### One-dimensional and iterated exponential integrals -/

private lemma lintegral_Ioi_ofReal_exp_neg_mul (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (Real.exp (-(a * t))) ∂volume =
      ENNReal.ofReal (Real.exp (-(a * c)) / a) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi c) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) c
  have hnonneg : ∀ t : ℝ, 0 ≤ Real.exp (-a * t) := fun t ↦ (Real.exp_pos _).le
  have heq : (∫⁻ t in Ioi c, ENNReal.ofReal (Real.exp (-(a * t))) ∂volume) =
      ∫⁻ t in Ioi c, ENNReal.ofReal (Real.exp (-a * t)) ∂volume := by
    simp_rw [neg_mul]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg),
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha) c]
  simp [neg_div_neg_eq, neg_mul]

/-- Weighted exponential Lebesgue integral over `regionSet k m` (`2 ≤ k`), where coordinate
`r : Fin m` receives weight `v (tailIdx hk r)`. -/
@[expose] def weightedExpIntegral (k m : ℕ) (hk : 2 ≤ k) (v : Fin k → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin m → ℝ in regionSet k m,
    ENNReal.ofReal (Real.exp (- ∑ r : Fin m, v (tailIdx hk r) * x r)) ∂volume

/-- Definitional unfolding of `weightedExpIntegral`. -/
theorem weightedExpIntegral_def (k m : ℕ) (hk : 2 ≤ k) (v : Fin k → ℝ) :
    weightedExpIntegral k m hk v =
      ∫⁻ x : Fin m → ℝ in regionSet k m,
        ENNReal.ofReal (Real.exp (- ∑ r : Fin m, v (tailIdx hk r) * x r)) ∂volume :=
  rfl

/-- Base-case evaluation (`m = k`): for strictly positive weights `v : Fin k → ℝ`, the integral
over the positive orthant `regionSet k k` factors into `∏ i, (v i)⁻¹`. -/
theorem weightedExpIntegral_base {k : ℕ} (hk : 2 ≤ k) {v : Fin k → ℝ} (hv : ∀ i, 0 < v i) :
    weightedExpIntegral k k hk v = ENNReal.ofReal (∏ i : Fin k, (v i)⁻¹) := by
  rw [weightedExpIntegral_def, regionSet_eq_pi_Ioi le_rfl]
  have hpi : (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ : Fin k ↦ Ioi (0 : ℝ)) =
      Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) := by
    rw [volume_pi, ← Measure.restrict_pi_pi]
  rw [hpi]
  have hfun : (fun x : Fin k → ℝ ↦
        ENNReal.ofReal (Real.exp (- ∑ r : Fin k, v (tailIdx hk r) * x r))) =
      fun x : Fin k → ℝ ↦ ∏ i : Fin k, ENNReal.ofReal (Real.exp (-(v i * x i))) := by
    ext x
    simp_rw [tailIdx_self, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)
  rw [hfun, TauCeti.lintegral_fintype_prod_eq_prod
    (μ := fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (f := fun i t ↦ ENNReal.ofReal (Real.exp (-(v i * t)))) (fun i ↦ by fun_prop)]
  have hfac : ∀ i : Fin k,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(v i * t))) ∂volume) =
        ENNReal.ofReal ((v i)⁻¹) := by
    intro i
    rw [lintegral_Ioi_ofReal_exp_neg_mul 0 (hv i), mul_zero, neg_zero, Real.exp_zero, one_div]
  simp_rw [hfac]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (inv_pos.mpr (hv i)).le).symm

/-- Recursive step (`k ≤ m`): integrating out the last coordinate `x_m` multiplies the integral
by `(v ⟨k - 1, _⟩)⁻¹` and updates the weight vector `v` to `matA k *ᵥ v`. -/
theorem weightedExpIntegral_succ {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) {v : Fin k → ℝ}
    (hv : 0 < v ⟨k - 1, by omega⟩) :
    weightedExpIntegral k (m + 1) hk v =
      ENNReal.ofReal ((v ⟨k - 1, by omega⟩)⁻¹) *
        weightedExpIntegral k m hk (matA k *ᵥ v) := by
  let F : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (- ∑ r : Fin (m + 1), v (tailIdx hk r) * x r))
  have hF_meas : Measurable F := by fun_prop
  have hS_meas : MeasurableSet (regionSet k (m + 1)) := measurableSet_regionSet k (m + 1)
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have he_mp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  have he_symm_eq : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.snoc p.2 p.1 := by
    intro p
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hsplit : weightedExpIntegral k (m + 1) hk v =
      ∫⁻ y : Fin m → ℝ, ∫⁻ z : ℝ, (regionSet k (m + 1)).indicator F (Fin.snoc y z)
        ∂volume ∂volume := by
    rw [weightedExpIntegral_def, ← lintegral_indicator hS_meas]
    change ∫⁻ x, (regionSet k (m + 1)).indicator F x ∂volume = _
    rw [← he_mp.lintegral_comp_emb e.symm.measurableEmbedding]
    have hcomp : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        (regionSet k (m + 1)).indicator F (e.symm p)) :=
      (hF_meas.indicator hS_meas).comp e.symm.measurable
    rw [lintegral_prod_symm _ hcomp.aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun z ↦ ?_
    rw [he_symm_eq (z, y)]
  have hinner : ∀ y : Fin m → ℝ,
      (∫⁻ z : ℝ, (regionSet k (m + 1)).indicator F (Fin.snoc y z) ∂volume) =
        (regionSet k m).indicator (fun y ↦
          ENNReal.ofReal ((v ⟨k - 1, by omega⟩)⁻¹) *
            ENNReal.ofReal (Real.exp (- ∑ q : Fin m, (matA k *ᵥ v) (tailIdx hk q) * y q)))
          y := by
    intro y
    by_cases hy : y ∈ regionSet k m
    · rw [indicator_of_mem hy]
      let L : ℝ := ∑ r : Fin m, ((min (k - 1) (m - 1 - r.1) : ℕ) : ℝ) * y r
      have hL_nonneg : 0 ≤ L := by
        refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy.1 r).le
      have hset : {z : ℝ | 0 < z ∧ L ≤ z} =ᵐ[volume] Ioi L := by
        rw [ae_eq_set]
        have hsub1 : Ioi L \ {z : ℝ | 0 < z ∧ L ≤ z} = ∅ := by
          ext z
          simp only [mem_sdiff, mem_Ioi, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hLz, hnot⟩
          exact hnot ⟨lt_of_le_of_lt hL_nonneg hLz, hLz.le⟩
        have hsub2 : {z : ℝ | 0 < z ∧ L ≤ z} \ Ioi L ⊆ {L} := by
          intro z hz
          simp only [mem_sdiff, mem_ofPred_eq, mem_Ioi, not_lt, mem_singleton_iff] at hz ⊢
          exact le_antisymm hz.2 hz.1.2
        refine ⟨measure_mono_null hsub2 (by simp), ?_⟩
        rw [hsub1]
        simp
      have hind_eq : (fun z : ℝ ↦ (regionSet k (m + 1)).indicator F (Fin.snoc y z)) =
          {z : ℝ | 0 < z ∧ L ≤ z}.indicator (fun z ↦ F (Fin.snoc y z)) := by
        ext z
        by_cases hz : 0 < z ∧ L ≤ z
        · have hmem : Fin.snoc y z ∈ regionSet k (m + 1) :=
            (snoc_mem_regionSet_iff hm y z).mpr ⟨hy, hz⟩
          rw [indicator_of_mem hmem, indicator_of_mem hz]
        · have hnot : Fin.snoc y z ∉ regionSet k (m + 1) := by
            rw [snoc_mem_regionSet_iff hm y z]
            exact fun h ↦ hz h.2
          rw [indicator_of_notMem hnot, indicator_of_notMem hz]
      let C : ℝ := ∑ q : Fin m, v (tailIdx hk q.castSucc) * y q
      have hF_snoc : ∀ z : ℝ, F (Fin.snoc y z) =
          ENNReal.ofReal (Real.exp (-C)) *
            ENNReal.ofReal (Real.exp (-(v ⟨k - 1, by omega⟩ * z))) := by
        intro z
        have hsum : ∑ r : Fin (m + 1), v (tailIdx hk r) *
              Fin.snoc (α := fun _ ↦ ℝ) y z r =
            C + v ⟨k - 1, by omega⟩ * z := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, tailIdx_last hk hm]
          rfl
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        dsimp only [F]
        congr 2
        rw [hsum]
        ring
      have hSz_meas : MeasurableSet {z : ℝ | 0 < z ∧ L ≤ z} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_const measurable_id)
      rw [hind_eq, lintegral_indicator hSz_meas, Measure.restrict_congr_set hset]
      simp_rw [hF_snoc]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioi_ofReal_exp_neg_mul L hv,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hcomb : Real.exp (-C) * (Real.exp (-(v ⟨k - 1, by omega⟩ * L)) /
            v ⟨k - 1, by omega⟩) =
          (v ⟨k - 1, by omega⟩)⁻¹ *
            Real.exp (- ∑ q : Fin m, (matA k *ᵥ v) (tailIdx hk q) * y q) := by
        have hexp : Real.exp (-C) * Real.exp (-(v ⟨k - 1, by omega⟩ * L)) =
            Real.exp (- ∑ q : Fin m, (matA k *ᵥ v) (tailIdx hk q) * y q) := by
          rw [← Real.exp_add]
          congr 1
          have hCL : C + v ⟨k - 1, by omega⟩ * L =
              ∑ q : Fin m, (matA k *ᵥ v) (tailIdx hk q) * y q := by
            dsimp only [C, L]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← tailIdx_castSucc_add_min_mul hk hm v q]
            ring
          linarith
        rw [div_eq_mul_inv, ← mul_assoc, hexp, mul_comm]
      rw [hcomb, ENNReal.ofReal_mul (inv_pos.mpr hv).le]
    · rw [indicator_of_notMem hy]
      have hzero : ∀ z : ℝ, (regionSet k (m + 1)).indicator F (Fin.snoc y z) = 0 := by
        intro z
        have hnot : Fin.snoc y z ∉ regionSet k (m + 1) := by
          rw [snoc_mem_regionSet_iff hm y z]
          exact fun h ↦ hy h.1
        exact indicator_of_notMem hnot _
      simp_rw [hzero]
      simp
  rw [hsplit]
  simp_rw [hinner]
  rw [lintegral_indicator (measurableSet_regionSet k m)]
  have hmeas_inner : Measurable fun y : Fin m → ℝ ↦
      ENNReal.ofReal (Real.exp (- ∑ q : Fin m, (matA k *ᵥ v) (tailIdx hk q) * y q)) := by
    fun_prop
  rw [lintegral_const_mul _ hmeas_inner]
  rfl

/-- Iterated `d`-step evaluation starting at `vecR k l` (`1 ≤ l`) in dimension `k + d`. -/
theorem weightedExpIntegral_eq_prod_vecR {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d : ℕ) {l : ℤ}, 1 ≤ l →
      weightedExpIntegral k (k + d) hk (vecR k l) =
        ENNReal.ofReal
          ((∏ t ∈ Finset.Ico 0 d, (vecR k (l + t) ⟨k - 1, by omega⟩)⁻¹) *
            ∏ i : Fin k, (vecR k (l + d) i)⁻¹)
  | 0, l, hl => by
    have hpos : ∀ i : Fin k, 0 < vecR k l i :=
      fun i ↦ lt_of_lt_of_le zero_lt_one (one_le_vecR hk hl i)
    simp [weightedExpIntegral_base hk hpos]
  | d + 1, l, hl => by
    have hpos : 0 < vecR k l ⟨k - 1, by omega⟩ :=
      lt_of_lt_of_le zero_lt_one (one_le_vecR hk hl ⟨k - 1, by omega⟩)
    change weightedExpIntegral k ((k + d) + 1) hk (vecR k l) = _
    rw [weightedExpIntegral_succ hk (by omega : k ≤ k + d) hpos, ← vecR_add_one hl,
      weightedExpIntegral_eq_prod_vecR hk d (by omega)]
    have hnonneg1 : 0 ≤ (vecR k l ⟨k - 1, by omega⟩)⁻¹ := (inv_pos.mpr hpos).le
    rw [← ENNReal.ofReal_mul hnonneg1]
    congr 1
    have hshift : ∏ t ∈ Finset.Ico 0 d, (vecR k (l + 1 + t) ⟨k - 1, by omega⟩)⁻¹ =
        ∏ t ∈ Finset.Ico 1 (d + 1), (vecR k (l + t) ⟨k - 1, by omega⟩)⁻¹ := by
      refine Finset.prod_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Ico] at ht ⊢
        omega
      · intro t₁ _ t₂ _ heq
        omega
      · intro t ht
        rw [Finset.mem_Ico] at ht
        exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _
        have harg : l + 1 + (t : ℤ) = l + ((t + 1 : ℕ) : ℤ) := by omega
        rw [harg]
    have hico : (vecR k l ⟨k - 1, by omega⟩)⁻¹ *
          ∏ t ∈ Finset.Ico 1 (d + 1), (vecR k (l + t) ⟨k - 1, by omega⟩)⁻¹ =
        ∏ t ∈ Finset.Ico 0 (d + 1), (vecR k (l + t) ⟨k - 1, by omega⟩)⁻¹ := by
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < d + 1)]
      simp
    have hargd : l + 1 + (d : ℤ) = l + ((d + 1 : ℕ) : ℤ) := by omega
    rw [← mul_assoc, hshift, hico, hargd]

/-- Unweighted exponential integral over `regionSet k n` (`2 ≤ k ≤ n`) expressed via `vecR`. -/
theorem lintegral_regionSet_eq_prod_vecR {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∫⁻ x : Fin n → ℝ in regionSet k n, ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume =
      ENNReal.ofReal
        ((∏ l ∈ Finset.Icc 1 (n - k), (vecR k l ⟨k - 1, by omega⟩)⁻¹) *
          ∏ i : Fin k, (vecR k ((n : ℤ) - k + 1) i)⁻¹) := by
  have hcast : k + (n - k) = n := by omega
  have hw := weightedExpIntegral_eq_prod_vecR hk (n - k) (l := 1) le_rfl
  rw [hcast] at hw
  have hlhs : weightedExpIntegral k n hk (vecR k 1) =
      ∫⁻ x : Fin n → ℝ in regionSet k n, ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume := by
    rw [weightedExpIntegral_def]
    refine setLIntegral_congr_fun (measurableSet_regionSet k n) fun x _ ↦ ?_
    simp
  rw [← hlhs, hw]
  have hprod : ∏ t ∈ Finset.Ico 0 (n - k), (vecR k (1 + t) ⟨k - 1, by omega⟩)⁻¹ =
      ∏ l ∈ Finset.Icc 1 (n - k), (vecR k l ⟨k - 1, by omega⟩)⁻¹ := by
    refine Finset.prod_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Ico] at ht
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t₁ _ t₂ _ heq
      omega
    · intro l hl
      rw [Finset.mem_Icc] at hl
      exact ⟨l - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t _
      have harg : (1 : ℤ) + (t : ℤ) = ((t + 1 : ℕ) : ℤ) := by omega
      rw [harg]
  have hargn : (1 : ℤ) + ((n - k : ℕ) : ℤ) = (n : ℤ) - k + 1 := by omega
  rw [hprod, hargn]

private lemma prod_fin_split_last_two {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ) :
    (∏ i : Fin k, f i) =
      f ⟨k - 1, by omega⟩ * f ⟨k - 2, by omega⟩ *
        ∏ i ∈ (Finset.Icc 1 (k - 2)).attach, f ⟨i.1 - 1, by
          have hi := (Finset.mem_Icc.mp i.2).2
          omega⟩ := by
  let s₁ : Finset (Fin k) := {⟨k - 1, by omega⟩, ⟨k - 2, by omega⟩}
  let s₂ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 + 2 < k
  have hne : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hi₁
    simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
    rcases hi₁ with rfl | rfl <;> dsimp only at hi₂ <;> omega
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, s₁, s₂, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hi1 : i.1 = k - 1
    · left; left; exact Fin.ext hi1
    · by_cases hi2 : i.1 = k - 2
      · left; right; exact Fin.ext hi2
      · right; omega
  have hs₁ : ∏ i ∈ s₁, f i = f ⟨k - 1, by omega⟩ * f ⟨k - 2, by omega⟩ := by
    simp [s₁, Finset.prod_pair hne]
  have hs₂ : ∏ i ∈ s₂, f i =
      ∏ i ∈ (Finset.Icc 1 (k - 2)).attach, f ⟨i.1 - 1, by
        have hi := (Finset.mem_Icc.mp i.2).2
        omega⟩ := by
    refine Finset.prod_bij (fun i hi ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have hi' := (Finset.mem_filter.mp hi).2
        omega⟩⟩) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_attach _ _
    · intro i₁ _ i₂ _ heq
      have := congrArg Subtype.val heq
      dsimp only at this
      exact Fin.ext (by omega)
    · intro j _
      have hj := Finset.mem_Icc.mp j.2
      refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      apply Subtype.ext
      dsimp
      omega
    · intro i _
      congr 1
  rw [← hunion, Finset.prod_union hdisj, hs₁, hs₂]

/-- Unweighted exponential integral over `regionSet k n` (`2 ≤ k ≤ n`) evaluated into the
`kStepFib` polygon-avoidance product formula. -/
theorem lintegral_regionSet_eq_prod_kStepFib {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∫⁻ x : Fin n → ℝ in regionSet k n, ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume =
      ENNReal.ofReal
        ((∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k l : ℝ)) *
          ∏ i ∈ Finset.Icc 1 (k - 2),
            1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
              ∑ j ∈ Finset.Icc 1 (k - i - 1),
                ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ))) := by
  rw [lintegral_regionSet_eq_prod_vecR hk hkn]
  congr 1
  have hfirst : ∏ l ∈ Finset.Icc 1 (n - k), (vecR k l ⟨k - 1, by omega⟩)⁻¹ =
      ∏ l ∈ Finset.Icc 1 (n - k), 1 / (kStepFib k (l : ℤ) : ℝ) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hl1 : (1 : ℤ) ≤ (l : ℤ) := by
      have := (Finset.mem_Icc.mp hl).1
      omega
    rw [vecR_apply_last hk hl1, one_div]
  have hsecond := prod_fin_split_last_two hk (fun i : Fin k ↦ (vecR k ((n : ℤ) - k + 1) i)⁻¹)
  have hlast : (vecR k ((n : ℤ) - k + 1) ⟨k - 1, by omega⟩)⁻¹ =
      1 / (kStepFib k ((n - k + 1 : ℕ) : ℤ) : ℝ) := by
    rw [vecR_apply_last hk (by omega), one_div]
    have harg : (n : ℤ) - k + 1 = ((n - k + 1 : ℕ) : ℤ) := by omega
    rw [harg]
  have hpred : (vecR k ((n : ℤ) - k + 1) ⟨k - 2, by omega⟩)⁻¹ =
      1 / (kStepFib k ((n - k + 2 : ℕ) : ℤ) : ℝ) := by
    rw [vecR_apply_pred hk (by omega), one_div]
    have harg : (n : ℤ) - k + 1 + 1 = ((n - k + 2 : ℕ) : ℤ) := by omega
    rw [harg]
  have hvec_ext : vecR k ((n : ℤ) - k + 1) = vecRExt k (n - 1) := by
    have hsub : n - 1 = (n - k) + (k - 1) := by omega
    rw [hsub, vecRExt_add_sub_one hk (n - k)]
    have harg : ((n - k : ℕ) : ℤ) + 1 = (n : ℤ) - k + 1 := by omega
    rw [harg]
  have htail :
      (∏ i ∈ (Finset.Icc 1 (k - 2)).attach,
          (vecR k ((n : ℤ) - k + 1) ⟨i.1 - 1, by
            have hi := (Finset.mem_Icc.mp i.2).2
            omega⟩)⁻¹) =
        ∏ i ∈ Finset.Icc 1 (k - 2),
          1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
            ∑ j ∈ Finset.Icc 1 (k - i - 1),
              ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
    rw [← Finset.prod_attach (Finset.Icc 1 (k - 2))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    rw [hvec_ext, ← thm1DenomFactor_eq_vecRExt hk (by omega) hi.1 hi.2, one_div]
  have hcombine :
      (∏ l ∈ Finset.Icc 1 (n - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
          (1 / (kStepFib k ((n - k + 1 : ℕ) : ℤ) : ℝ) *
            (1 / (kStepFib k ((n - k + 2 : ℕ) : ℤ) : ℝ))) =
        ∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ) := by
    have heq : n + 2 - k = n - k + 2 := by omega
    rw [heq]
    have h1 : Finset.Icc 1 (n - k + 1) = insert (n - k + 1) (Finset.Icc 1 (n - k)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : Finset.Icc 1 (n - k + 2) = insert (n - k + 2) (Finset.Icc 1 (n - k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : n - k + 1 ∉ Finset.Icc 1 (n - k) := by simp
    have hmem2 : n - k + 2 ∉ Finset.Icc 1 (n - k + 1) := by simp
    rw [h2, Finset.prod_insert hmem2, h1, Finset.prod_insert hmem1]
    ring
  rw [hfirst, hsecond, hlast, hpred, htail]
  calc
    (∏ l ∈ Finset.Icc 1 (n - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
        (1 / (kStepFib k ((n - k + 1 : ℕ) : ℤ) : ℝ) *
          (1 / (kStepFib k ((n - k + 2 : ℕ) : ℤ) : ℝ)) *
          ∏ i ∈ Finset.Icc 1 (k - 2),
            1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
              ∑ j ∈ Finset.Icc 1 (k - i - 1),
                ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)))
        = ((∏ l ∈ Finset.Icc 1 (n - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
            (1 / (kStepFib k ((n - k + 1 : ℕ) : ℤ) : ℝ) *
              (1 / (kStepFib k ((n - k + 2 : ℕ) : ℤ) : ℝ)))) *
            ∏ i ∈ Finset.Icc 1 (k - 2),
              1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
                ∑ j ∈ Finset.Icc 1 (k - i - 1),
                  ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
          ring
    _ = _ := by rw [hcombine]

end Papers.arxiv_2604_18073
