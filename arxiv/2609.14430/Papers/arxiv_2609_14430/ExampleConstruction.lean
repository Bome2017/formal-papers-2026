module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14430.ExampleState
public import PaperLib.Analysis.DyadicSquareFunction.TwoWeight

/-!
# Dyadic $A_2^d$ Characteristic and Weighted $L^2(w)$ Estimates (Lemmas 2.2 & 2.3)

This module proves the dyadic $A_2^d$ characteristic bounds and weighted $L^2(w)$ energy bound for
Osękowski's constructed weight $w$ (`exampleWeight`) and test function $f$ (`exampleFunc`) from
Section 2.2 of `arXiv:2609.14430`:

1. **Bit-vector / dyadic index correspondence** (`natToBitVec`, `finTwoPowEquivBitVec`) and
   pointwise duality $w(x) \sigma(x) = 1$ on $[0, 1)$ (`exampleWeight_mul_exampleDualWeight_of_mem`,
   `isWeightOn_exampleWeight`).
2. **Lemma 2.2** (`exampleWeight_ap2_bounds`):
   $$\frac{1}{2} \cdot 2^N \le [w]_{A_2^d} \le 6 \cdot 2^N.$$
3. **Lemma 2.3** (`exampleFunc_weightedLpNorm_le`):
   $$\|f\|_{L^2(w)} \le 2^{(N + 3)/2}.$$

## Source correspondence

* `weak_square_example.tex`, Section 2.2, Steps 1–4 (lines 292–321):
  `exampleWeight_mul_exampleDualWeight_of_mem`, `isWeightOn_exampleWeight`.
* `weak_square_example.tex`, Section 2.2, Lemma 2.2 (lines 322–330):
  `exampleWeight_ap2_bounds`.
* `weak_square_example.tex`, Section 2.2, Lemma 2.3 (lines 332–350):
  `exampleFunc_weightedLpNorm_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_14430

/-! ### Bit-Vector / Dyadic Index Bridge and Weight Properties -/

/-- The `M`-bit vector extracted from `j < 2 ^ M` in MSB-to-LSB order. -/
def natToBitVec (M j : ℕ) : Fin M → Bool :=
  fun i ↦ j.testBit (M - 1 - i.1)

theorem natToBitVec_def (M j : ℕ) (i : Fin M) :
    natToBitVec M j i = j.testBit (M - 1 - i.1) := rfl

lemma dyadicPathBits_eq_list_ofFn (M j : ℕ) :
    dyadicPathBits M j = List.ofFn (natToBitVec M j) := by
  refine List.ext_getElem (by simp [dyadicPathBits_def]) fun i hi1 hi2 ↦ ?_
  simp [dyadicPathBits_def, natToBitVec, Nat.testBit_eq_decide_div_mod_eq]

/-- Decode a length-`M` most-significant-bit-first Boolean vector back into a natural number
below `2 ^ M`. -/
def bitVecToNat {M : ℕ} (w : Fin M → Bool) : ℕ :=
  ∑ i : Fin M, (if w i then 1 else 0) * 2 ^ (M - 1 - i.1)

lemma bitVecToNat_lt (M : ℕ) (w : Fin M → Bool) : bitVecToNat w < 2 ^ M := by
  induction M with
  | zero => simp [bitVecToNat]
  | succ m ih =>
    dsimp only [bitVecToNat]
    rw [Fin.sum_univ_succ]
    have h1 : (if w 0 then 1 else 0) * 2 ^ (m + 1 - 1 - (0 : Fin (m + 1)).1) ≤ 2 ^ m := by
      cases w 0 <;> simp
    have h2 : ∑ i : Fin m, (if w i.succ then 1 else 0) * 2 ^ (m + 1 - 1 - i.succ.1) < 2 ^ m := by
      have hexp : ∀ i : Fin m, m + 1 - 1 - i.succ.1 = m - 1 - i.1 := fun i ↦ by simp; omega
      simp_rw [hexp]
      exact ih (fun i ↦ w i.succ)
    rw [pow_succ']
    omega

lemma bitVecToNat_natToBitVec (M j : ℕ) (hj : j < 2 ^ M) :
    bitVecToNat (natToBitVec M j) = j := by
  induction M generalizing j with
  | zero =>
    simp only [pow_zero] at hj
    simp only [bitVecToNat, Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    dsimp only [bitVecToNat, natToBitVec]
    rw [Fin.sum_univ_succ]
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have hhead : (if j.testBit (m + 1 - 1 - (0 : Fin (m + 1)).1) then 1 else 0) *
        2 ^ (m + 1 - 1 - (0 : Fin (m + 1)).1) = (j / 2 ^ m) * 2 ^ m := by
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Nat.testBit_eq_decide_div_mod_eq]
      generalize hqdef : j / 2 ^ m = q
      have hq : q < 2 := by
        rw [← hqdef, Nat.div_lt_iff_lt_mul (by positivity)]
        omega
      by_cases hmod : q % 2 = 1
      · simp only [hmod, decide_true, ↓reduceIte, one_mul]
        have hdiv1 : q = 1 := by omega
        rw [hdiv1, one_mul]
      · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
        have hdiv0 : q = 0 := by omega
        rw [hdiv0, zero_mul]
    have htail : ∑ i : Fin m, (if j.testBit (m + 1 - 1 - i.succ.1) then 1 else 0) *
        2 ^ (m + 1 - 1 - i.succ.1) = j % 2 ^ m := by
      have hcongr :
          (∑ i : Fin m, (if j.testBit (m + 1 - 1 - i.succ.1) then 1 else 0) *
            2 ^ (m + 1 - 1 - i.succ.1)) =
          ∑ i : Fin m, (if (j % 2 ^ m).testBit (m - 1 - i.1) then 1 else 0) *
            2 ^ (m - 1 - i.1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hexp : m + 1 - 1 - i.succ.1 = m - 1 - i.1 := by simp; omega
        have hlt : m - 1 - i.1 < m := by omega
        rw [hexp, Nat.testBit_mod_two_pow]
        simp [hlt]
      rw [hcongr]
      exact ih (j % 2 ^ m) (Nat.mod_lt _ (by positivity))
    exact (congrArg₂ (· + ·) hhead htail).trans (Nat.div_add_mod' j (2 ^ m))

lemma natToBitVec_bitVecToNat (M : ℕ) (w : Fin M → Bool) (k : Fin M) :
    natToBitVec M (bitVecToNat w) k = w k := by
  induction M with
  | zero => exact k.elim0
  | succ m ih =>
    dsimp only [natToBitVec, bitVecToNat]
    rw [Fin.sum_univ_succ]
    have hhead : (if w 0 then 1 else 0) * 2 ^ (m + 1 - 1 - (0 : Fin (m + 1)).1) =
        (if w 0 then 1 else 0) * 2 ^ m := by
      simp
    have htail_eq :
        (∑ i : Fin m, (if w i.succ then 1 else 0) * 2 ^ (m + 1 - 1 - i.succ.1)) =
          bitVecToNat (fun i ↦ w i.succ) := by
      dsimp only [bitVecToNat]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp; omega
    have htail_lt : bitVecToNat (fun i ↦ w i.succ) < 2 ^ m :=
      bitVecToNat_lt m (fun i ↦ w i.succ)
    rw [hhead, htail_eq]
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Nat.testBit_eq_decide_div_mod_eq]
      cases w 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, decide_eq_false_iff_not]
        have hq : bitVecToNat (fun i ↦ w i.succ) / 2 ^ m = 0 := Nat.div_eq_of_lt htail_lt
        omega
      · simp only [↓reduceIte, one_mul, decide_eq_true_eq]
        have hq : (2 ^ m + bitVecToNat (fun i ↦ w i.succ)) / 2 ^ m = 1 := by
          rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt htail_lt]
        omega
    | succ k' =>
      have hexp : m + 1 - 1 - k'.succ.1 = m - 1 - k'.1 := by simp; omega
      have hlt : m - 1 - k'.1 < m := by omega
      rw [hexp]
      have hbit : (((if w 0 then 1 else 0) * 2 ^ m + bitVecToNat (fun i ↦ w i.succ))).testBit
          (m - 1 - k'.1) = (bitVecToNat (fun i ↦ w i.succ)).testBit (m - 1 - k'.1) := by
        simp only [Nat.testBit_eq_decide_div_mod_eq]
        congr 1
        have hsplit : 2 ^ m = 2 ^ (m - (m - 1 - k'.1)) * 2 ^ (m - 1 - k'.1) := by
          rw [← pow_add, show m - (m - 1 - k'.1) + (m - 1 - k'.1) = m by omega]
        have heven : 2 ∣ 2 ^ (m - (m - 1 - k'.1)) := dvd_pow_self 2 (by omega)
        obtain ⟨c, hc⟩ := heven
        rw [hsplit, hc]
        have hquot : ((if w 0 then 1 else 0) * (2 * c * 2 ^ (m - 1 - k'.1)) +
            bitVecToNat (fun i ↦ w i.succ)) / 2 ^ (m - 1 - k'.1) =
          2 * ((if w 0 then 1 else 0) * c) +
            (bitVecToNat (fun i ↦ w i.succ)) / 2 ^ (m - 1 - k'.1) := by
          have hmul : (if w 0 then 1 else 0) * (2 * c * 2 ^ (m - 1 - k'.1)) =
              2 ^ (m - 1 - k'.1) * (2 * ((if w 0 then 1 else 0) * c)) := by ring
          rw [hmul, Nat.mul_add_div (by positivity)]
        rw [hquot, Nat.mul_add_mod_self_left]
      rw [hbit]
      exact ih (fun i ↦ w i.succ) k'

/-- Bijection between `Fin (2 ^ M)` and `Fin M → Bool` via `natToBitVec M`. -/
def finTwoPowEquivBitVec (M : ℕ) : Fin (2 ^ M) ≃ (Fin M → Bool) where
  toFun j := natToBitVec M j.1
  invFun w := ⟨bitVecToNat w, bitVecToNat_lt M w⟩
  left_inv j := Fin.ext (bitVecToNat_natToBitVec M j.1 j.2)
  right_inv w := funext (natToBitVec_bitVecToNat M w)

/-- Almost-sure (in fact pointwise on `[0, 1)`) duality `w(x) * σ(x) = 1`. -/
theorem exampleWeight_mul_exampleDualWeight_of_mem {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ unitIntervalIco) :
    exampleWeight N x * exampleDualWeight N x = 1 := by
  rw [exampleWeight_def, exampleDualWeight_def, dyadicStepEval_of_mem _ _ hx,
    dyadicStepEval_of_mem _ _ hx, multiStep_def, dyadicPathBits_eq_list_ofFn]
  exact multiRun_ofFn_horizon_prod_eq_one hN _

theorem exampleWeight_pos_of_mem {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ unitIntervalIco) :
    0 < exampleWeight N x := by
  rw [exampleWeight_def, dyadicStepEval_of_mem _ _ hx]
  exact (inBlockRegion_multiStep hN _ _).1

theorem exampleDualWeight_pos_of_mem {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ unitIntervalIco) :
    0 < exampleDualWeight N x := by
  rw [exampleDualWeight_def, dyadicStepEval_of_mem _ _ hx]
  exact (inBlockRegion_multiStep hN _ _).2.1

theorem exampleFunc_nonneg_of_mem {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ unitIntervalIco) :
    0 ≤ exampleFunc N x := by
  rw [exampleFunc_def, dyadicStepEval_of_mem _ _ hx]
  exact (inBlockRegion_multiStep hN _ _).2.2.2.2

/-- `exampleWeight N` is a valid weight on `[0, 1)` for every `N ≥ 2`. -/
theorem isWeightOn_exampleWeight {N : ℕ} (hN : 2 ≤ N) :
    IsWeightOn volume (dyadicSubintervals1D unitIntervalIco) unitIntervalIco (exampleWeight N) := by
  refine ⟨(measurable_dyadicStepEval _ _).aestronglyMeasurable, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_unitIntervalIco] with x hx
    exact exampleWeight_pos_of_mem hN hx
  · intro Q _ hQ
    exact (integrableOn_dyadicStepEval _ _).mono_set hQ

/-! ### Lemma 2.2: Dyadic $A_2^d$ Characteristic Bounds -/

/-- Exact identification of `eFamilyApChar` at `p = 2` with `eRealJointApChar` for `exampleWeight N`
and `exampleDualWeight N` on dyadic subintervals of `[0, 1)`. -/
theorem eFamilyApChar_exampleWeight_eq {N : ℕ} (hN : 2 ≤ N) :
    eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
      (fun x ↦ ENNReal.ofReal (exampleWeight N x)) 2 =
    eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
      (exampleWeight N) (exampleDualWeight N) 2 := by
  rw [eFamilyApChar_apply, eRealJointApChar_apply]
  refine iSup_congr fun Q ↦ iSup_congr fun hQ ↦ ?_
  obtain ⟨⟨ℓ, a, rfl⟩, hQsub⟩ := mem_dyadicSubintervals1D_iff.mp hQ
  have hdual : ∀ x ∈ dyadicInterval1D ℓ a,
      dualWeight 2 (fun y ↦ ENNReal.ofReal (exampleWeight N y)) x =
        ENNReal.ofReal (exampleDualWeight N x) := by
    intro x hxQ
    have hxI := hQsub hxQ
    have hw_pos := exampleWeight_pos_of_mem hN hxI
    have hprod := exampleWeight_mul_exampleDualWeight_of_mem hN hxI
    have hσ_eq : exampleDualWeight N x = (exampleWeight N x)⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    rw [dualWeight_apply, show -(1 / ((2 : ℝ) - 1)) = -1 by norm_num, ENNReal.rpow_neg_one,
      hσ_eq, ENNReal.ofReal_inv_of_pos hw_pos]
  rw [eJointApTerm_apply, eJointApTerm_apply]
  congr 2
  exact laverage_congr ((ae_restrict_iff' (measurableSet_dyadicInterval1D ℓ a)).mpr
    (Filter.Eventually.of_forall hdual))

private lemma ofReal_setAverage_eq_laverage_ofReal {f : ℝ → ℝ} {ℓ a : ℤ}
    (hf : IntegrableOn f (dyadicInterval1D ℓ a) volume)
    (hnn : ∀ᵐ x ∂volume.restrict (dyadicInterval1D ℓ a), 0 ≤ f x) :
    ENNReal.ofReal (⨍ x in dyadicInterval1D ℓ a, f x ∂volume) =
      ⨍⁻ x in dyadicInterval1D ℓ a, ENNReal.ofReal (f x) ∂volume := by
  have hvol : volume (dyadicInterval1D ℓ a) =
      ENNReal.ofReal ((2 : ℝ) ^ (-ℓ)) := by
    rw [dyadicInterval1D_def, Real.volume_Ico]
    congr 1
    ring
  rw [setAverage_eq, setLAverage_eq, Measure.real, hvol,
    ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _), smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (zpow_nonneg (by norm_num) _)),
    ENNReal.ofReal_inv_of_pos (zpow_pos (by norm_num) _),
    ofReal_integral_eq_lintegral_ofReal hf hnn, ENNReal.div_eq_inv_mul]

/-- **Lemma 2.2** (`weak_square_example.tex`, lines 322–330):
$$\frac{1}{2} \cdot 2^N \le [w]_{A_2^d} \le 6 \cdot 2^N.$$ -/
theorem exampleWeight_ap2_bounds {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ N ≤
      (eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
        (fun x ↦ ENNReal.ofReal (exampleWeight N x)) 2).toReal ∧
    (eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
        (fun x ↦ ENNReal.ofReal (exampleWeight N x)) 2).toReal ≤
      6 * (2 : ℝ) ^ N ∧
    eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
      (fun x ↦ ENNReal.ofReal (exampleWeight N x)) 2 < ∞ := by
  rw [eFamilyApChar_exampleWeight_eq hN]
  have hle : eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
      (exampleWeight N) (exampleDualWeight N) 2 ≤ ENNReal.ofReal (6 * (2 : ℝ) ^ N) := by
    rw [eRealJointApChar_le_iff]
    intro Q hQ
    obtain ⟨m, hm⟩ := mem_dyadicSubintervals1D_unitIntervalIco_iff.mp hQ
    obtain ⟨j, hj, rfl⟩ := mem_dyadicGen1D_iff.mp hm
    rw [eRealJointApTerm_apply, eJointApTerm_apply, show (2 : ℝ) - 1 = 1 by norm_num,
      ENNReal.rpow_one]
    have hw_int : IntegrableOn (exampleWeight N) (dyadicInterval1D (m : ℤ) (j : ℤ)) volume :=
      (integrableOn_dyadicStepEval _ _).mono_set
        (subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨j, hj, rfl⟩))
    have hσ_int : IntegrableOn (exampleDualWeight N) (dyadicInterval1D (m : ℤ) (j : ℤ)) volume :=
      (integrableOn_dyadicStepEval _ _).mono_set
        (subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨j, hj, rfl⟩))
    have hw_nn :
        ∀ᵐ x ∂volume.restrict (dyadicInterval1D (m : ℤ) (j : ℤ)), 0 ≤ exampleWeight N x := by
      rw [ae_restrict_iff' (measurableSet_dyadicInterval1D _ _)]
      exact Filter.Eventually.of_forall fun x hx ↦ (exampleWeight_pos_of_mem hN
        (subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨j, hj, rfl⟩) hx)).le
    have hσ_nn : ∀ᵐ x ∂volume.restrict (dyadicInterval1D (m : ℤ) (j : ℤ)),
        0 ≤ exampleDualWeight N x := by
      rw [ae_restrict_iff' (measurableSet_dyadicInterval1D _ _)]
      exact Filter.Eventually.of_forall fun x hx ↦ (exampleDualWeight_pos_of_mem hN
        (subset_unitIntervalIco_of_mem_dyadicGen1D (mem_dyadicGen1D_iff.mpr ⟨j, hj, rfl⟩) hx)).le
    rw [← ofReal_setAverage_eq_laverage_ofReal hw_int hw_nn,
      ← ofReal_setAverage_eq_laverage_ofReal hσ_int hσ_nn]
    have hw_avg_nn : 0 ≤ ⨍ x in dyadicInterval1D (m : ℤ) (j : ℤ), exampleWeight N x ∂volume := by
      rw [setAverage_eq]
      exact smul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (setIntegral_nonneg (measurableSet_dyadicInterval1D _ _) fun x hx ↦
          (exampleWeight_pos_of_mem hN (subset_unitIntervalIco_of_mem_dyadicGen1D
            (mem_dyadicGen1D_iff.mpr ⟨j, hj, rfl⟩) hx)).le)
    rw [← ENNReal.ofReal_mul hw_avg_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hm_le : m ≤ exampleHorizon N
    · rw [exampleWeight_def, exampleDualWeight_def,
        setAverage_dyadicStepEval_of_le
          ((isDyadicStepMartingale_prod_iff.mp (isDyadicStepMartingale_multiStep hN)).1) hm_le hj,
        setAverage_dyadicStepEval_of_le
          ((isDyadicStepMartingale_prod_iff.mp
            (isDyadicStepMartingale_prod_iff.mp (isDyadicStepMartingale_multiStep hN)).2).1)
          hm_le hj]
      exact (inBlockRegion_multiStep hN m j).2.2.2.1
    · push Not at hm_le
      have hsub : dyadicInterval1D (m : ℤ) (j : ℤ) ⊆
          dyadicInterval1D ((exampleHorizon N : ℕ) : ℤ)
            ((j / 2 ^ (m - exampleHorizon N) : ℕ) : ℤ) := by
        intro x hx
        have hxI := subset_unitIntervalIco_of_mem_dyadicGen1D
          (mem_dyadicGen1D_iff.mpr ⟨j, hj, rfl⟩) hx
        have hidx : unitDyadicIdx (exampleHorizon N) x = j / 2 ^ (m - exampleHorizon N) := by
          have hxm := unitDyadicIdx_eq_of_mem hj hx
          have hdiv : unitDyadicIdx m x / 2 ^ (m - exampleHorizon N) =
              unitDyadicIdx (exampleHorizon N) x := by
            have heq : m = exampleHorizon N + (m - exampleHorizon N) := by omega
            have hstep : ∀ d k : ℕ, ∀ y ∈ unitIntervalIco,
                unitDyadicIdx (k + d) y / 2 ^ d = unitDyadicIdx k y := by
              intro d
              induction d with
              | zero => intro k y _; simp
              | succ d ihd =>
                intro k y hy
                rw [← add_assoc, unitDyadicIdx_succ hy, pow_succ', ← Nat.div_div_eq_div_mul]
                have h2 : (2 * unitDyadicIdx (k + d) y +
                    (if unitDyadicBit (k + d) y then 1 else 0)) / 2 =
                    unitDyadicIdx (k + d) y := by
                  cases unitDyadicBit (k + d) y <;> simp; omega
                rw [h2, ihd k y hy]
            nth_rw 1 [heq]
            exact hstep (m - exampleHorizon N) (exampleHorizon N) x hxI
          rw [← hdiv, hxm]
        rw [← hidx]
        exact mem_dyadicInterval1D_unitDyadicIdx hxI
      have hdiv_lt : j / 2 ^ (m - exampleHorizon N) < 2 ^ (exampleHorizon N) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
          show exampleHorizon N + (m - exampleHorizon N) = m by omega]
        exact hj
      have hw_const : (⨍ x in dyadicInterval1D (m : ℤ) (j : ℤ), exampleWeight N x ∂volume) =
          (multiStep N (exampleHorizon N) (j / 2 ^ (m - exampleHorizon N))).1 := by
        rw [exampleWeight_def, setAverage_eq,
          setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _) (fun _ hx ↦
            dyadicStepEval_of_mem_dyadicInterval1D _ hdiv_lt (hsub hx)),
          setIntegral_const, smul_smul, volume_real_dyadicInterval1D,
          inv_mul_cancel₀ (zpow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)), one_smul]
      have hσ_const : (⨍ x in dyadicInterval1D (m : ℤ) (j : ℤ), exampleDualWeight N x ∂volume) =
          (multiStep N (exampleHorizon N) (j / 2 ^ (m - exampleHorizon N))).2.1 := by
        rw [exampleDualWeight_def, setAverage_eq,
          setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _) (fun _ hx ↦
            dyadicStepEval_of_mem_dyadicInterval1D _ hdiv_lt (hsub hx)),
          setIntegral_const, smul_smul, volume_real_dyadicInterval1D,
          inv_mul_cancel₀ (zpow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)), one_smul]
      rw [hw_const, hσ_const]
      exact (inBlockRegion_multiStep hN _ _).2.2.2.1
  have hfin : eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
      (exampleWeight N) (exampleDualWeight N) 2 < ∞ :=
    lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hhi : (eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
      (exampleWeight N) (exampleDualWeight N) 2).toReal ≤ 6 * (2 : ℝ) ^ N := by
    calc (eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
            (exampleWeight N) (exampleDualWeight N) 2).toReal
        ≤ (ENNReal.ofReal (6 * (2 : ℝ) ^ N)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = 6 * (2 : ℝ) ^ N := ENNReal.toReal_ofReal (by positivity)
  have hunit_mem : unitIntervalIco ∈ dyadicSubintervals1D unitIntervalIco :=
    mem_dyadicSubintervals1D_unitIntervalIco_iff.mpr ⟨0, by simp⟩
  have hunit_eq : unitIntervalIco = dyadicInterval1D (0 : ℤ) (0 : ℤ) := by
    have h0 := (originDyadicIco_eq_dyadicInterval1D 0).symm.trans originDyadicIco_zero
    simpa using h0.symm
  have hge_term :
      eRealJointApTerm volume unitIntervalIco (exampleWeight N) (exampleDualWeight N) 2 ≤
        eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
          (exampleWeight N) (exampleDualWeight N) 2 := by
    rw [eRealJointApChar_apply]
    exact le_iSup₂ (f := fun Q (_ : Q ∈ dyadicSubintervals1D unitIntervalIco) ↦
      eRealJointApTerm volume Q (exampleWeight N) (exampleDualWeight N) 2) unitIntervalIco hunit_mem
  have hunit_val :
      eRealJointApTerm volume unitIntervalIco (exampleWeight N) (exampleDualWeight N) 2 =
        ENNReal.ofReal (((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N) := by
    rw [hunit_eq, eRealJointApTerm_apply, eJointApTerm_apply, show (2 : ℝ) - 1 = 1 by norm_num,
      ENNReal.rpow_one]
    have hw_int : IntegrableOn (exampleWeight N) (dyadicInterval1D 0 0) volume :=
      (integrableOn_dyadicStepEval _ _).mono_set (by rw [← hunit_eq])
    have hσ_int : IntegrableOn (exampleDualWeight N) (dyadicInterval1D 0 0) volume :=
      (integrableOn_dyadicStepEval _ _).mono_set (by rw [← hunit_eq])
    have hw_nn : ∀ᵐ x ∂volume.restrict (dyadicInterval1D 0 0), 0 ≤ exampleWeight N x := by
      rw [← hunit_eq, ae_restrict_iff' measurableSet_unitIntervalIco]
      exact Filter.Eventually.of_forall fun x hx ↦ (exampleWeight_pos_of_mem hN hx).le
    have hσ_nn : ∀ᵐ x ∂volume.restrict (dyadicInterval1D 0 0), 0 ≤ exampleDualWeight N x := by
      rw [← hunit_eq, ae_restrict_iff' measurableSet_unitIntervalIco]
      exact Filter.Eventually.of_forall fun x hx ↦ (exampleDualWeight_pos_of_mem hN hx).le
    rw [← ofReal_setAverage_eq_laverage_ofReal hw_int hw_nn,
      ← ofReal_setAverage_eq_laverage_ofReal hσ_int hσ_nn]
    change ENNReal.ofReal
        (⨍ x in dyadicInterval1D ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ), exampleWeight N x ∂volume) *
      ENNReal.ofReal
        (⨍ x in dyadicInterval1D ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ), exampleDualWeight N x ∂volume) = _
    rw [exampleWeight_def, exampleDualWeight_def,
      setAverage_dyadicStepEval_of_le
        ((isDyadicStepMartingale_prod_iff.mp (isDyadicStepMartingale_multiStep hN)).1)
        (Nat.zero_le _) zero_lt_one,
      setAverage_dyadicStepEval_of_le
        ((isDyadicStepMartingale_prod_iff.mp
          (isDyadicStepMartingale_prod_iff.mp (isDyadicStepMartingale_multiStep hN)).2).1)
        (Nat.zero_le _) zero_lt_one]
    have hw0 : (multiStep N 0 0).1 = seqX N 0 := by
      simp [multiStep_def, multiRun_def, multiEval_running, multiScaleTriple_def,
        dyadicPathBits_def, blockEval_phase1]
    have hσ0 : (multiStep N 0 0).2.1 = 1 + alphaParam N := by
      simp [multiStep_def, multiRun_def, multiEval_running, multiScaleTriple_def,
        dyadicPathBits_def, blockEval_phase1]
    rw [hw0, hσ0, ← ENNReal.ofReal_mul (seqX_pos (Nat.zero_le N)).le, seqX_zero_mul hN]
  have hlo : (1 / 2 : ℝ) * (2 : ℝ) ^ N ≤
      (eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
        (exampleWeight N) (exampleDualWeight N) 2).toReal := by
    have h1 := ENNReal.toReal_mono hfin.ne (hunit_val ▸ hge_term)
    rw [ENNReal.toReal_ofReal (by have := alphaParam_pos N; positivity)] at h1
    have ha := half_lt_alphaParam hN
    have hainv : 0 < (alphaParam N)⁻¹ := inv_pos.mpr (alphaParam_pos N)
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ N
        ≤ ((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N := by nlinarith
      _ ≤ (eRealJointApChar volume (dyadicSubintervals1D unitIntervalIco)
            (exampleWeight N) (exampleDualWeight N) 2).toReal := h1
  exact ⟨hlo, hhi, hfin⟩

/-! ### Lemma 2.3: Weighted $L^2(w)$ Norm Upper Bound -/

/-- Exact expectation formula for a step function at generation `M` on `unitIntervalIco` in terms of
`M`-bit vectors `w : Fin M → Bool`. -/
theorem setIntegral_dyadicStepEval_eq_sum_bitVec (g : ℕ → ℕ → ℝ) (M : ℕ) :
    ∫ x in unitIntervalIco, dyadicStepEval g M x ∂volume =
      (1 / (2 : ℝ) ^ M) *
        ∑ w : Fin M → Bool, g M ((finTwoPowEquivBitVec M).symm w).1 := by
  have hpart : unitIntervalIco = ⋃ I ∈ dyadicGen1D M, I := (biUnion_dyadicGen1D M).symm
  rw [hpart, integral_biUnion_finset (dyadicGen1D M)
    (fun _ hI ↦ measurableSet_of_mem_dyadicGen1D hI) (pairwiseDisjoint_dyadicGen1D M)
    (fun _ hI ↦ (integrableOn_dyadicStepEval g M).mono_set
      (subset_unitIntervalIco_of_mem_dyadicGen1D hI))]
  rw [dyadicGen1D_def,
    Finset.sum_image (fun a _ b _ h ↦ Int.ofNat_inj.mp (dyadicInterval1D_inj h).2)]
  have hterm :
      ∑ k ∈ Finset.range (2 ^ M),
        ∫ x in dyadicInterval1D (M : ℤ) (k : ℤ), dyadicStepEval g M x ∂volume =
      ∑ k ∈ Finset.range (2 ^ M), (1 / (2 : ℝ) ^ M) * g M k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM := Finset.mem_range.mp hk
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _)
        (fun _ hx ↦ dyadicStepEval_of_mem_dyadicInterval1D g hkM hx),
      setIntegral_const, smul_eq_mul, volume_real_dyadicInterval1D, zpow_neg, zpow_natCast,
      one_div]
  rw [hterm, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Fintype.sum_equiv (finTwoPowEquivBitVec M) _ _ fun j ↦ by
    simp only [Equiv.symm_apply_apply]

/-- Contraction bound `((1 - 4^{-N}) / 3) * exampleScale N ≤ 1` for `N ≥ 2`. -/
lemma continue_prob_mul_exampleScale_le_one {N : ℕ} (hN : 2 ≤ N) :
    ((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N ≤ 1 := by
  have ha_lo : 1 / 2 < alphaParam N := half_lt_alphaParam hN
  have ha_pos : 0 < alphaParam N := alphaParam_pos N
  have h4_nn : 0 ≤ (4 : ℝ)⁻¹ ^ N := by positivity
  have hscale_le : exampleScale N ≤ 3 := by
    rw [exampleScale_def, div_le_iff₀ ha_pos]
    linarith
  have hprob_nn : 0 ≤ (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by
    have : (4 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc ((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N
      ≤ ((1 - (4 : ℝ)⁻¹ ^ N) / 3) * 3 := by gcongr
    _ = 1 - (4 : ℝ)⁻¹ ^ N := by ring
    _ ≤ 1 := by linarith

/-- **Lemma 2.3** (`weak_square_example.tex`, lines 332–350):
$$\|f\|_{L^2(w)} \le \sqrt{8 \cdot 2^N} = 2^{(N + 3)/2}.$$ -/
theorem exampleFunc_weightedLpNorm_le {N : ℕ} (hN : 2 ≤ N) :
    MemWeightedLp volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ∧
    weightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ≤
      Real.sqrt (8 * (2 : ℝ) ^ N) := by
  classical
  let M := exampleHorizon N
  let prodStep : ℕ → ℕ → ℝ := fun n j ↦ (multiStep N n j).2.2 ^ 2 * (multiStep N n j).1
  have hprod_eq : ∀ x ∈ unitIntervalIco,
      |exampleFunc N x| ^ (2 : ℝ) * exampleWeight N x = dyadicStepEval prodStep M x := by
    intro x hx
    rw [Real.rpow_two, sq_abs, exampleFunc_def, exampleWeight_def]
    dsimp only [prodStep]
    rw [dyadicStepEval_of_mem _ _ hx, dyadicStepEval_of_mem _ _ hx, dyadicStepEval_of_mem _ _ hx]
  have hint_prod : IntegrableOn (dyadicStepEval prodStep M) unitIntervalIco volume :=
    integrableOn_dyadicStepEval prodStep M
  have hprod_nn : ∀ᵐ x ∂volume.restrict unitIntervalIco, 0 ≤ dyadicStepEval prodStep M x := by
    rw [ae_restrict_iff' measurableSet_unitIntervalIco]
    exact Filter.Eventually.of_forall fun x hx ↦ by
      dsimp only [prodStep]
      rw [dyadicStepEval_of_mem _ _ hx]
      exact mul_nonneg (sq_nonneg _) (inBlockRegion_multiStep hN _ _).1.le
  -- Bound the integral `∫_{[0, 1)} f^2 w ≤ 8 * 2^N` by decomposing `Fin M → Bool`
  -- into `2^N + 2` stages
  have hint_bound :
      ∫ x in unitIntervalIco, dyadicStepEval prodStep M x ∂volume ≤ 8 * (2 : ℝ) ^ N := by
    rw [setIntegral_dyadicStepEval_eq_sum_bitVec]
    have hval_vec : ∀ w : Fin M → Bool,
        prodStep M ((finTwoPowEquivBitVec M).symm w).1 =
          (multiEval N (multiRun N (List.ofFn w))).2.2 ^ 2 *
            (multiEval N (multiRun N (List.ofFn w))).1 := by
      intro w
      dsimp only [prodStep]
      rw [multiStep_def, dyadicPathBits_eq_list_ofFn]
      have hvec : natToBitVec M ((finTwoPowEquivBitVec M).symm w).1 = w :=
        (finTwoPowEquivBitVec M).apply_symm_apply w
      rw [hvec]
    simp_rw [hval_vec]
    -- Partition `Fin M → Bool` into `J k` (`0 ≤ k ≤ 2^N`) and `J_top` (`k = 2^N + 1`)
    let J (k : ℕ) (hk : k ≤ 2 ^ N) : Finset (Fin M → Bool) :=
      Finset.univ.filter fun w ↦
        (∀ r : ℕ, ∀ hr : r < k, blockContinues N (exampleBlockOf w r (by omega))) ∧
        ¬ blockContinues N (exampleBlockOf w k (by omega))
    let Jtop : Finset (Fin M → Bool) :=
      Finset.univ.filter fun w ↦
        ∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr)
    have huniv_eq : (Finset.univ : Finset (Fin M → Bool)) =
        ((Finset.range (2 ^ N + 1)).attach.biUnion fun ⟨k, hk⟩ ↦
          J k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ∪ Jtop := by
      ext w
      simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_attach, Finset.mem_filter, true_and, J, Jtop]
      rcases multiRun_ofFn_horizon hN w with ⟨k, hk, hprev, hstop, _⟩ | ⟨hall, _⟩
      · exact Or.inl ⟨⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, hprev, hstop⟩
      · exact Or.inr hall
    have hdisj_J : Set.PairwiseDisjoint
        (↑(Finset.range (2 ^ N + 1)).attach : Set {k // k ∈ Finset.range (2 ^ N + 1)})
        (fun k : {k // k ∈ Finset.range (2 ^ N + 1)} ↦
          J k.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))) := by
      intro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      dsimp only [J] at hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      have hne' : k₁ ≠ k₂ := fun h ↦ hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hw1.2.2 (hw2.2.1 k₁ hlt)
      · exact hw2.2.2 (hw1.2.1 k₂ hgt)
    have hdisj_top : Disjoint
        ((Finset.range (2 ^ N + 1)).attach.biUnion fun ⟨k, hk⟩ ↦
          J k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) Jtop := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_biUnion] at hw1
      obtain ⟨⟨k, hk⟩, _, hwk⟩ := hw1
      dsimp only [J, Jtop] at hwk hw2
      rw [Finset.mem_filter] at hwk hw2
      have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact hwk.2.2 (hw2.2 k (by omega))
    -- Factor each stage sum using coordinate equivalence `Fin M ≃ ...`
    have hstage_le : ∀ (k : ℕ) (hk : k ≤ 2 ^ N),
        (1 / (2 : ℝ) ^ M) *
          ∑ w ∈ J k hk,
            (multiEval N (multiRun N (List.ofFn w))).2.2 ^ 2 *
              (multiEval N (multiRun N (List.ofFn w))).1 ≤ 9 / 2 := by
      intro k hk
      -- Every `w ∈ J k hk` stops at stage `k`
      have hterm_J : ∀ w ∈ J k hk,
          (multiEval N (multiRun N (List.ofFn w))).2.2 ^ 2 *
            (multiEval N (multiRun N (List.ofFn w))).1 =
          (exampleScale N) ^ k *
            (let out := blockEval N (blockRun N (List.ofFn (exampleBlockOf w k (by omega))))
             if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) := by
        intro w hw
        dsimp only [J] at hw
        rw [Finset.mem_filter] at hw
        obtain ⟨_, hprev, hstop⟩ := hw
        rcases multiRun_ofFn_horizon hN w with ⟨k', hk', hprev', hstop', hrun⟩ | ⟨hall, _⟩
        · have hkeq : k' = k := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hstop' (hprev k' hlt)
            · exact hstop (hprev' k hgt)
          subst hkeq
          rw [hrun, multiEval_finalAbs, multiScaleTriple_def]
          rw [blockContinues_def] at hstop
          push Not at hstop
          simp only [hstop, ↓reduceIte]
          ring
        · exact False.elim (hstop (hall k (by omega)))
      rw [Finset.sum_congr rfl hterm_J, ← Finset.mul_sum]
      -- Reindex `w : Fin M → Bool` by `(prefixBlocks : Fin k → Fin (2 * N) → Bool,
      -- blockK : Fin (2 * N) → Bool, rest : Fin (M - 2 * N * (k + 1)) → Bool)`
      let L := 2 * N * (k + 1)
      have hLM : L ≤ M := by dsimp only [L, M]; rw [exampleHorizon_def]; nlinarith
      let eqv : (Fin M → Bool) ≃
          ((Fin k → Fin (2 * N) → Bool) × (Fin (2 * N) → Bool) × (Fin (M - L) → Bool)) :=
        { toFun := fun w ↦
            (fun r i ↦ w ⟨2 * N * r.1 + i.1, by
                dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩,
             exampleBlockOf w k (by omega),
             fun j ↦ w ⟨L + j.1, by omega⟩)
          invFun := fun ⟨pre, bk, rest⟩ idx ↦
            if hlt : idx.1 < L then
              if hlt2 : idx.1 < 2 * N * k then
                pre ⟨idx.1 / (2 * N), Nat.div_lt_of_lt_mul hlt2⟩
                    ⟨idx.1 % (2 * N), Nat.mod_lt _ (by omega)⟩
              else bk ⟨idx.1 - 2 * N * k, by
                dsimp only [L] at hlt
                have : 2 * N * (k + 1) = 2 * N * k + 2 * N := by ring
                omega⟩
            else rest ⟨idx.1 - L, by omega⟩
          left_inv := fun w ↦ by
            ext idx
            dsimp only
            split_ifs with hlt hlt2
            · congr 1
              ext
              simp only [Nat.div_add_mod]
            · simp only [exampleBlockOf_def]
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · congr 1
              exact Fin.ext (by dsimp only; omega)
          right_inv := fun ⟨pre, bk, rest⟩ ↦ by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · ext r i
              have h1 : 2 * N * r.1 + i.1 < L := by dsimp only [L]; nlinarith [r.2, i.2]
              have h2 : 2 * N * r.1 + i.1 < 2 * N * k := by nlinarith [r.2, i.2]
              simp only [h1, h2, ↓reduceDIte]
              have hq : (2 * N * r.1 + i.1) / (2 * N) = r.1 := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]
              have hr : (2 * N * r.1 + i.1) % (2 * N) = i.1 := by
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
              congr 1
              · exact Fin.ext hq
              · exact Fin.ext hr
            · ext i
              have h1 : 2 * N * k + i.1 < L := by dsimp only [L]; nlinarith [i.2]
              have h2 : ¬ (2 * N * k + i.1 < 2 * N * k) := by omega
              simp only [exampleBlockOf_def, h1, h2, ↓reduceDIte]
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · ext j
              have h1 : ¬ (L + j.1 < L) := by omega
              simp only [h1, ↓reduceDIte]
              congr 1
              exact Fin.ext (by dsimp only; omega) }
      let C := Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ blockContinues N v
      have hsum_eq :
          (∑ w ∈ J k hk,
            (let out := blockEval N (blockRun N (List.ofFn (exampleBlockOf w k (by omega))))
             if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0)) =
          ((C.card : ℝ) ^ k) * ((2 : ℝ) ^ (M - L)) *
            ∑ v : Fin (2 * N) → Bool,
              (let out := blockEval N (blockRun N (List.ofFn v))
               if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) := by
        dsimp only [J]
        rw [Finset.sum_filter]
        have hrew := Fintype.sum_equiv eqv
          (fun w : Fin M → Bool ↦
            if (∀ r : ℕ, ∀ hr : r < k, blockContinues N (exampleBlockOf w r (by omega))) ∧
                ¬ blockContinues N (exampleBlockOf w k (by omega)) then
              (let out := blockEval N (blockRun N (List.ofFn (exampleBlockOf w k (by omega))))
               if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0)
            else 0)
          (fun t : (Fin k → Fin (2 * N) → Bool) × (Fin (2 * N) → Bool) × (Fin (M - L) → Bool) ↦
            (if ∀ r : Fin k, t.1 r ∈ C then (1 : ℝ) else 0) *
            (let out := blockEval N (blockRun N (List.ofFn t.2.1))
             if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0))
          (fun w ↦ by
            dsimp only [eqv, Equiv.coe_fn_mk, C]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hp_iff :
                (∀ r : ℕ, ∀ hr : r < k, blockContinues N (exampleBlockOf w r (by omega))) ↔
                (∀ r : Fin k, blockContinues N
                  (fun i ↦ w ⟨2 * N * r.1 + i.1, by
                    dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩)) :=
              ⟨fun h r ↦ h r.1 r.2, fun h r hr ↦ h ⟨r, hr⟩⟩
            by_cases h1 : ∀ r : Fin k, blockContinues N
                (fun i ↦ w ⟨2 * N * r.1 + i.1, by
                  dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩)
            · have h1' := hp_iff.mpr h1
              by_cases h2 : ¬ blockContinues N (exampleBlockOf w k (by omega))
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1', h2⟩ h,
                  ite_eq_left_iff.mpr fun h ↦ absurd h1 h, one_mul]
              · have hcont : blockContinues N (exampleBlockOf w k (by omega)) := not_not.mp h2
                rw [blockContinues_def] at hcont
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 h2,
                  ite_eq_left_iff.mpr fun h ↦ absurd h1 h, one_mul,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hcont]
            · have h1' :
                  ¬ ∀ r : ℕ, ∀ hr : r < k, blockContinues N (exampleBlockOf w r (by omega)) :=
                fun h ↦ h1 (hp_iff.mp h)
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1',
                ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul])
        have hcard_pre :
            (∑ pre : Fin k → Fin (2 * N) → Bool, if ∀ r : Fin k, pre r ∈ C then (1 : ℝ) else 0) =
              (C.card : ℝ) ^ k := by
          have hset : (Finset.univ.filter fun pre : Fin k → Fin (2 * N) → Bool ↦
              ∀ r : Fin k, pre r ∈ C) = Fintype.piFinset (fun _ : Fin k ↦ C) := by
            ext pre; simp [Fintype.mem_piFinset]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hset,
            Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Nat.cast_pow]
        calc
          (∑ w : Fin M → Bool,
            if (∀ r : ℕ, ∀ hr : r < k, blockContinues N (exampleBlockOf w r (by omega))) ∧
                ¬ blockContinues N (exampleBlockOf w k (by omega)) then
              (let out := blockEval N (blockRun N (List.ofFn (exampleBlockOf w k (by omega))))
               if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0)
            else 0)
            = ∑ t : (Fin k → Fin (2 * N) → Bool) × (Fin (2 * N) → Bool) × (Fin (M - L) → Bool),
                (if ∀ r : Fin k, t.1 r ∈ C then (1 : ℝ) else 0) *
                (let out := blockEval N (blockRun N (List.ofFn t.2.1))
                 if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) := hrew
          _ = ∑ pre : Fin k → Fin (2 * N) → Bool,
                ∑ y : (Fin (2 * N) → Bool) × (Fin (M - L) → Bool),
                  (if ∀ r : Fin k, pre r ∈ C then (1 : ℝ) else 0) *
                  (let out := blockEval N (blockRun N (List.ofFn y.1))
                   if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) :=
              Fintype.sum_prod_type _
          _ = ∑ pre : Fin k → Fin (2 * N) → Bool,
                (if ∀ r : Fin k, pre r ∈ C then (1 : ℝ) else 0) *
                ∑ y : (Fin (2 * N) → Bool) × (Fin (M - L) → Bool),
                  (let out := blockEval N (blockRun N (List.ofFn y.1))
                   if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) := by
              refine Finset.sum_congr rfl fun pre _ ↦ ?_
              rw [Finset.mul_sum]
          _ = (∑ pre : Fin k → Fin (2 * N) → Bool,
                if ∀ r : Fin k, pre r ∈ C then (1 : ℝ) else 0) *
              (∑ bk : Fin (2 * N) → Bool, ∑ _rest : Fin (M - L) → Bool,
                (let out := blockEval N (blockRun N (List.ofFn bk))
                 if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0)) := by
              rw [← Finset.sum_mul, Fintype.sum_prod_type]
          _ = ((C.card : ℝ) ^ k) * ((2 : ℝ) ^ (M - L)) *
              ∑ v : Fin (2 * N) → Bool,
                (let out := blockEval N (blockRun N (List.ofFn v))
                 if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) := by
              rw [hcard_pre]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
              ring
      rw [hsum_eq]
      have hM_split : (2 : ℝ) ^ M =
          ((2 : ℝ) ^ (2 * N)) ^ k * (2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (M - L) := by
        have hL_eq : L = 2 * N * k + 2 * N := by dsimp only [L]; ring
        have hMeq : M = 2 * N * k + 2 * N + (M - L) := by omega
        nth_rw 1 [hMeq]
        rw [pow_add, pow_add, pow_mul]
      have h2_2N_ne : (2 : ℝ) ^ (2 * N) ≠ 0 := by positivity
      have h2_ML_ne : (2 : ℝ) ^ (M - L) ≠ 0 := by positivity
      have hrearr :
          (1 / (2 : ℝ) ^ M) * ((exampleScale N) ^ k * (((C.card : ℝ) ^ k) * ((2 : ℝ) ^ (M - L)) *
            ∑ v : Fin (2 * N) → Bool,
              (let out := blockEval N (blockRun N (List.ofFn v))
               if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0))) =
          (((C.card : ℝ) / (2 : ℝ) ^ (2 * N)) * exampleScale N) ^ k *
            ((1 / (2 : ℝ) ^ (2 * N)) *
              ∑ v : Fin (2 * N) → Bool,
                (let out := blockEval N (blockRun N (List.ofFn v))
                 if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0)) := by
        rw [hM_split, mul_pow, div_pow]
        set A : ℝ := (2 : ℝ) ^ (2 * N)
        set B : ℝ := (2 : ℝ) ^ (M - L)
        set S : ℝ := ∑ v : Fin (2 * N) → Bool,
          (let out := blockEval N (blockRun N (List.ofFn v))
           if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0)
        set E : ℝ := exampleScale N
        set c : ℝ := (C.card : ℝ)
        have hA : A ≠ 0 := h2_2N_ne
        have hB : B ≠ 0 := h2_ML_ne
        field_simp [hA, hB]
      rw [hrearr]
      have hC_eq : C = Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
          (let out := blockEval N (blockRun N (List.ofFn v))
           out.1 * out.2.1 ≠ 1) := by
        ext v; dsimp only [C]; rw [Finset.mem_filter, Finset.mem_filter, blockContinues_def]
      have hprob_eq : (C.card : ℝ) / (2 : ℝ) ^ (2 * N) = (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by
        rw [hC_eq]; exact singleBlock_continue_prob hN
      rw [hprob_eq]
      have hbase_nn : 0 ≤ ((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N := by
        have : (4 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_nonneg (by linarith) (exampleScale_pos N).le
      have hpow_le : (((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N) ^ k ≤ 1 :=
        pow_le_one₀ hbase_nn (continue_prob_mul_exampleScale_le_one hN)
      have henergy := singleBlock_finished_energy_le hN
      have henergy_nn : 0 ≤ (1 / (2 : ℝ) ^ (2 * N)) *
          ∑ v : Fin (2 * N) → Bool,
            (let out := blockEval N (blockRun N (List.ofFn v))
             if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ by
          dsimp only; split_ifs
          · exact mul_nonneg (sq_nonneg _)
              (inBlockRegion_blockEval hN
                (List.foldlRecOn (List.ofFn v) (blockNext N) BlockReachable.init
                  fun _ hs b _ ↦ BlockReachable.step hs b)).1.le
          · exact le_rfl)
      calc (((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N) ^ k *
            ((1 / (2 : ℝ) ^ (2 * N)) *
              ∑ v : Fin (2 * N) → Bool,
                (let out := blockEval N (blockRun N (List.ofFn v))
                 if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0))
          ≤ 1 * (9 / 2) := by gcongr
        _ = 9 / 2 := one_mul _
    -- Step 4 top stage `Jtop` (`k = 2^N + 1`) contributes `≤ 8`
    have htop_le :
        (1 / (2 : ℝ) ^ M) *
          ∑ w ∈ Jtop,
            (multiEval N (multiRun N (List.ofFn w))).2.2 ^ 2 *
              (multiEval N (multiRun N (List.ofFn w))).1 ≤ 8 := by
      have hterm_top : ∀ w ∈ Jtop,
          (multiEval N (multiRun N (List.ofFn w))).2.2 ^ 2 *
            (multiEval N (multiRun N (List.ofFn w))).1 =
          if exampleFinalBit w then (finalRight N).2.2 ^ 2 * (finalRight N).1
          else (finalLeft N).2.2 ^ 2 * (finalLeft N).1 := by
        intro w hw
        dsimp only [Jtop] at hw
        rw [Finset.mem_filter] at hw
        rcases multiRun_ofFn_horizon hN w with ⟨k, hk, _, hstop, _⟩ | ⟨_, hrun⟩
        · exact False.elim (hstop (hw.2 k (by omega)))
        · rw [hrun]
          cases exampleFinalBit w <;> simp [multiEval_finalAbs]
      rw [Finset.sum_congr rfl hterm_top]
      let eqvTop : (Fin M → Bool) ≃ ((Fin (2 ^ N + 1) → Fin (2 * N) → Bool) × Bool) :=
        { toFun := fun w ↦
            (fun r i ↦ w ⟨2 * N * r.1 + i.1, by
                dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩,
             exampleFinalBit w)
          invFun := fun ⟨pre, fb⟩ idx ↦
            if hlt : idx.1 < 2 * N * (2 ^ N + 1) then
              pre ⟨idx.1 / (2 * N), Nat.div_lt_of_lt_mul hlt⟩
                  ⟨idx.1 % (2 * N), Nat.mod_lt _ (by omega)⟩
            else fb
          left_inv := fun w ↦ by
            ext idx
            simp only [exampleFinalBit_def]
            split_ifs with hlt
            · congr 1
              ext
              simp only [Nat.div_add_mod]
            · have hidx : idx.1 < 2 * N * (2 ^ N + 1) + 1 := idx.2
              have heq : idx.1 = 2 * N * (2 ^ N + 1) := by omega
              congr 1
              exact (Fin.ext heq).symm
          right_inv := fun ⟨pre, fb⟩ ↦ by
            refine Prod.ext ?_ ?_
            · ext r i
              have h1 : 2 * N * r.1 + i.1 < 2 * N * (2 ^ N + 1) := by nlinarith [r.2, i.2]
              simp only [h1, ↓reduceDIte]
              have hq : (2 * N * r.1 + i.1) / (2 * N) = r.1 := by
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]
              have hr : (2 * N * r.1 + i.1) % (2 * N) = i.1 := by
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
              congr 1
              · exact Fin.ext hq
              · exact Fin.ext hr
            · simp only [exampleFinalBit_def]
              have h1 : ¬ (2 * N * (2 ^ N + 1) < 2 * N * (2 ^ N + 1)) := lt_irrefl _
              simp only [h1, ↓reduceDIte] }
      let C := Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ blockContinues N v
      dsimp only [Jtop]
      rw [Finset.sum_filter]
      have hrew := Fintype.sum_equiv eqvTop
        (fun w : Fin M → Bool ↦
          if ∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr) then
            (if exampleFinalBit w then (finalRight N).2.2 ^ 2 * (finalRight N).1
             else (finalLeft N).2.2 ^ 2 * (finalLeft N).1)
          else 0)
        (fun t : (Fin (2 ^ N + 1) → Fin (2 * N) → Bool) × Bool ↦
          (if ∀ r : Fin (2 ^ N + 1), t.1 r ∈ C then (1 : ℝ) else 0) *
          (if t.2 then (finalRight N).2.2 ^ 2 * (finalRight N).1
           else (finalLeft N).2.2 ^ 2 * (finalLeft N).1))
        (fun w ↦ by
          dsimp only [eqvTop, Equiv.coe_fn_mk, C]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hp_iff :
              (∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr)) ↔
              (∀ r : Fin (2 ^ N + 1), blockContinues N
                (fun i ↦ w ⟨2 * N * r.1 + i.1, by
                  dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩)) :=
            ⟨fun h r ↦ h r.1 r.2, fun h r hr ↦ h ⟨r, hr⟩⟩
          by_cases h1 : ∀ r : Fin (2 ^ N + 1), blockContinues N
              (fun i ↦ w ⟨2 * N * r.1 + i.1, by
                dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩)
          · have h1' := hp_iff.mpr h1
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h1' h,
              ite_eq_left_iff.mpr fun h ↦ absurd h1 h, one_mul]
          · have h1' : ¬ ∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr) :=
              fun h ↦ h1 (hp_iff.mp h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1',
              ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul])
      rw [hrew, Fintype.sum_prod_type]
      dsimp only
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← mul_add]
      rw [← Finset.sum_mul]
      have hcard_all :
          (∑ pre : Fin (2 ^ N + 1) → Fin (2 * N) → Bool,
            if ∀ r : Fin (2 ^ N + 1), pre r ∈ C then (1 : ℝ) else 0) =
          (C.card : ℝ) ^ (2 ^ N + 1) := by
        have hboole :
            (∑ pre : Fin (2 ^ N + 1) → Fin (2 * N) → Bool,
              if ∀ r : Fin (2 ^ N + 1), pre r ∈ C then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun pre : Fin (2 ^ N + 1) → Fin (2 * N) → Bool ↦
              ∀ r : Fin (2 ^ N + 1), pre r ∈ C).card : ℝ) := by
          rw [Finset.sum_boole]
        have hset : (Finset.univ.filter fun pre : Fin (2 ^ N + 1) → Fin (2 * N) → Bool ↦
            ∀ r : Fin (2 ^ N + 1), pre r ∈ C) = Fintype.piFinset (fun _ : Fin (2 ^ N + 1) ↦ C) := by
          ext pre; simp [Fintype.mem_piFinset]
        rw [hboole, hset, Fintype.card_piFinset, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      rw [hcard_all]
      have hM_split : (2 : ℝ) ^ M = ((2 : ℝ) ^ (2 * N)) ^ (2 ^ N + 1) * 2 := by
        dsimp only [M]
        rw [exampleHorizon_def, pow_add, pow_mul, pow_one]
      have hfinal_sum :
          (finalRight N).2.2 ^ 2 * (finalRight N).1 + (finalLeft N).2.2 ^ 2 * (finalLeft N).1 =
            8 * (exampleScale N) ^ (2 ^ N) * (alphaParam N)⁻¹ := by
        rw [finalRight_def, finalLeft_def]
        dsimp only
        have halg :
            (2 * (1 - gammaParam N)) ^ 2 *
                ((1 + gammaParam N) *
                  ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹))) +
              (2 * (1 + gammaParam N)) ^ 2 *
                ((1 - gammaParam N) *
                  ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹))) =
            8 * (exampleScale N) ^ (2 ^ N) *
              ((1 - (gammaParam N) ^ 2) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)) := by ring
        rw [halg, one_sub_gammaParam_sq_mul]
      rw [hfinal_sum, hM_split]
      have h2_2N_ne : (2 : ℝ) ^ (2 * N) ≠ 0 := by positivity
      have hrearr :
          (1 / (((2 : ℝ) ^ (2 * N)) ^ (2 ^ N + 1) * 2)) *
            ((C.card : ℝ) ^ (2 ^ N + 1) * (8 * (exampleScale N) ^ (2 ^ N) * (alphaParam N)⁻¹)) =
          ((C.card : ℝ) / (2 : ℝ) ^ (2 * N)) *
            (((C.card : ℝ) / (2 : ℝ) ^ (2 * N)) * exampleScale N) ^ (2 ^ N) *
            (4 * (alphaParam N)⁻¹) := by
        rw [pow_succ', mul_pow, div_pow]
        set A : ℝ := (2 : ℝ) ^ (2 * N)
        have hA : A ≠ 0 := h2_2N_ne
        field_simp [hA]
        ring
      rw [hrearr]
      have hC_eq : C = Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
          (let out := blockEval N (blockRun N (List.ofFn v))
           out.1 * out.2.1 ≠ 1) := by
        ext v
        dsimp only [C]
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [blockContinues_def]
      have hprob_eq : (C.card : ℝ) / (2 : ℝ) ^ (2 * N) = (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by
        rw [hC_eq]; exact singleBlock_continue_prob hN
      rw [hprob_eq]
      have hprob_nn : 0 ≤ (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by
        have : (4 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hprob_le : (1 - (4 : ℝ)⁻¹ ^ N) / 3 ≤ 1 / 3 := by
        have : 0 ≤ (4 : ℝ)⁻¹ ^ N := by positivity
        linarith
      have hpow_nn : 0 ≤ (((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N) ^ (2 ^ N) :=
        pow_nonneg (mul_nonneg hprob_nn (exampleScale_pos N).le) _
      have hpow_le : (((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N) ^ (2 ^ N) ≤ 1 :=
        pow_le_one₀ (mul_nonneg hprob_nn (exampleScale_pos N).le)
          (continue_prob_mul_exampleScale_le_one hN)
      have ha_lo : 1 / 2 < alphaParam N := half_lt_alphaParam hN
      have hainv_le : (alphaParam N)⁻¹ ≤ 2 := by
        have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) ha_lo
        have hhalf : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        linarith
      have hainv_nn : 0 ≤ 4 * (alphaParam N)⁻¹ := by positivity
      calc ((1 - (4 : ℝ)⁻¹ ^ N) / 3) *
            (((1 - (4 : ℝ)⁻¹ ^ N) / 3) * exampleScale N) ^ (2 ^ N) *
            (4 * (alphaParam N)⁻¹)
          ≤ (1 / 3) * 1 * (4 * 2) := by gcongr
        _ = 8 / 3 := by norm_num
        _ ≤ 8 := by norm_num
    rw [huniv_eq, Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_J, mul_add, Finset.mul_sum]
    have hsum_stages :
        (∑ k ∈ (Finset.range (2 ^ N + 1)).attach,
          (1 / (2 : ℝ) ^ M) *
            ∑ w ∈ J k.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)),
              (multiEval N (multiRun N (List.ofFn w))).2.2 ^ 2 *
                (multiEval N (multiRun N (List.ofFn w))).1) ≤
        ((2 : ℝ) ^ N + 1) * (9 / 2) := by
      calc _ ≤ ∑ _k ∈ (Finset.range (2 ^ N + 1)).attach, (9 / 2 : ℝ) :=
            Finset.sum_le_sum fun ⟨k, hk⟩ _ ↦
              hstage_le k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = ((2 : ℝ) ^ N + 1) * (9 / 2) := by
            rw [Finset.sum_const, Finset.card_attach, Finset.card_range, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ N := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
    linarith
  have henorm_sq :
      eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x in unitIntervalIco, dyadicStepEval prodStep M x ∂volume) := by
    rw [eWeightedLpNorm_rpow _ _ _ (by norm_num)]
    have hcongr :
        (∫⁻ x in unitIntervalIco, ENNReal.ofReal (|exampleFunc N x| ^ (2 : ℝ)) *
          ENNReal.ofReal (exampleWeight N x)) =
        ∫⁻ x in unitIntervalIco, ENNReal.ofReal (dyadicStepEval prodStep M x) := by
      refine lintegral_congr_ae ?_
      change ∀ᵐ x ∂volume.restrict unitIntervalIco, _
      rw [ae_restrict_iff' measurableSet_unitIntervalIco]
      exact Filter.Eventually.of_forall fun x hx ↦ by
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), hprod_eq x hx]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_prod hprod_nn]
  have hmem : MemWeightedLp volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) := by
    refine ⟨(measurable_dyadicStepEval _ _).aestronglyMeasurable, ?_⟩
    have hsq_lt :
        eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ^ (2 : ℝ) <
          ∞ := by
      rw [henorm_sq]; exact ENNReal.ofReal_lt_top
    calc eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N)
        = (eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
      _ < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsq_lt.ne
  have hnorm_le : weightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ≤
      Real.sqrt (8 * (2 : ℝ) ^ N) := by
    rw [weightedLpNorm_apply]
    have h1 : eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ≤
        ENNReal.ofReal (Real.sqrt (8 * (2 : ℝ) ^ N)) := by
      calc eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N)
          = (eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N) ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
        _ ≤ (ENNReal.ofReal (8 * (2 : ℝ) ^ N)) ^ (1 / 2 : ℝ) := by
            rw [henorm_sq]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_bound) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (8 * (2 : ℝ) ^ N)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    calc (eWeightedLpNorm volume unitIntervalIco (exampleWeight N) 2 (exampleFunc N)).toReal
        ≤ (ENNReal.ofReal (Real.sqrt (8 * (2 : ℝ) ^ N))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = Real.sqrt (8 * (2 : ℝ) ^ N) := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  exact ⟨hmem, hnorm_le⟩

end Papers.arxiv_2609_14430
