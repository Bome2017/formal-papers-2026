module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.FixedBandEstimate

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weak-Type Bounds for Convolution on the Boolean Hypercube (`thm:main`)

Completion of the main theorem (`thm:main`, Eq. `eq:main-theorem`) from Proposition
`prop:fixed-band` (`FixedBandEstimate.lean`): for every $0 < a < 1$, $u > 1$, and $n \in \mathbb{N}$
(including $n \ge 1$),
$$\psi_{\mu_a}(u) \le C\,\kappa_a^2 \left(\frac{\log \kappa_a}{\kappa_a - 1}\right)^{1/2}
  \frac{1}{\sqrt{\log u}},$$
where $\kappa_a = (1 + a) / (1 - a)$, formalized in Lean with standard Lean axioms.

## Main declarations

- `mainWeakTypeConst`, `mainWeakTypeConst_def`, `mainWeakTypeConst_pos`: explicit universal
  constant $2 \cdot \mathrm{fixedBandConst}$ for Theorem `thm:main`.
- `weak_type_convolution_bound`: Theorem `thm:main` (`eq:main-theorem`) in terms of `constK a`.
- `weak_type_convolution_bound_explicit`, `exists_weak_type_convolution_bound`: expanded
  $\kappa_a^2 \sqrt{\log \kappa_a / (\kappa_a - 1)} / \sqrt{\log u}$ and existential
  universal-constant statements for all $n \in \mathbb{N}$ and $n \ge 1$.
- `weak_type_convolution_nonvacuous_witness`: non-vacuity on $n = 2$, $a = 1 / 2$, $u = 3 / 2$.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Section 1, Theorem `thm:main`, Eq. `eq:main-theorem`, and Section 3,
  Proof of Theorem `thm:main`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open CommunicationComplexity (boolSign_false)

section MainTheorem

/-- Explicit universal constant $2 \cdot \mathrm{fixedBandConst}$ for Theorem `thm:main`. -/
@[expose] def mainWeakTypeConst : ℝ := 2 * fixedBandConst

/-- Definitional unfolding of `mainWeakTypeConst`. -/
lemma mainWeakTypeConst_def : mainWeakTypeConst = 2 * fixedBandConst := rfl

/-- Positivity of `mainWeakTypeConst`. -/
lemma mainWeakTypeConst_pos : 0 < mainWeakTypeConst := by
  rw [mainWeakTypeConst_def]
  exact mul_pos zero_lt_two fixedBandConst_pos

private lemma sum_boolCube_eq_mt {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, g x) =
      @Finset.sum (Fin n → Bool) ℝ _
        (@Finset.univ _ BooleanFunction.instFintypeBoolCube) g := by
  congr 1
  exact congr_arg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)

private lemma cubeExpect_eq_sum_div_mt {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect f = (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n := by
  rw [BooleanFunction.cubeExpect_def, Fintype.card_fin, sum_boolCube_eq_mt]

private lemma cubeExpect_finset_sum_mt {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect (fun x ↦ ∑ i ∈ s, g i x) =
      ∑ i ∈ s, BooleanFunction.cubeExpect (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, BooleanFunction.cubeExpect_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [BooleanFunction.cubeExpect_add, ih]

private lemma sum_exp_neg_nat_range_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (Real.exp (j : ℝ))⁻¹ ≤ 2 := by
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have heq : (fun j : ℕ ↦ (Real.exp (j : ℝ))⁻¹) = fun j ↦ ((Real.exp 1)⁻¹) ^ j := by
    ext j
    rw [← mul_one (j : ℝ), Real.exp_nat_mul, inv_pow]
  have hgeom : Summable (fun j : ℕ ↦ ((Real.exp 1)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
      (inv_lt_one_of_one_lt₀ hexp_gt)
  have htsum : (∑' j : ℕ, ((Real.exp 1)⁻¹) ^ j) ≤ 2 := by
    rw [tsum_geometric_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
      (inv_lt_one_of_one_lt₀ hexp_gt)]
    have hinv_le : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hexp_ge2
    have hpos : 0 < 1 - (Real.exp 1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hexp_gt)
    rw [← one_div, div_le_iff₀ hpos]
    linarith
  simp_rw [heq]
  exact (hgeom.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans htsum

private lemma tail_prob_pos_heatFlow_level_le {n : ℕ} {a v u : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hv1 : 1 < v) (hvu : v < u)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (hf1 : BooleanFunction.cubeExpect f = 1) :
    u * (cubeUniformMeasure n).real {x | u ≤ heatFlow (-Real.log a) f x} ≤
      mainWeakTypeConst * constK a * (u / (v * Real.sqrt (Real.log v))) := by
  classical
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hta_pos : 0 < -Real.log a := neg_pos.mpr hlog_neg
  have hv0 : 0 < v := zero_lt_one.trans hv1
  have hu0 : 0 < u := hv0.trans hvu
  have hK0 : 0 < constK a := zero_lt_one.trans (one_lt_constK ha0 ha1)
  let ℓv : ℝ := Real.log v
  have hℓv_pos : 0 < ℓv := Real.log_pos hv1
  have hsqrt_v_pos : 0 < Real.sqrt ℓv := Real.sqrt_pos.mpr hℓv_pos
  let S_u : Set (Fin n → Bool) := {x | u ≤ heatFlow (-Real.log a) f x}
  let S_v : Set (Fin n → Bool) := {x | v < heatFlow (-Real.log a) f x}
  have hS_sub : S_u ⊆ S_v := fun _ hx ↦ hvu.trans_le hx
  have h_prob_mono : (cubeUniformMeasure n).real S_u ≤ (cubeUniformMeasure n).real S_v :=
    measureReal_mono hS_sub
  let N : ℕ := Nat.ceil (max 0 ((n : ℝ) * Real.log 2 - ℓv)) + 1
  have hN_gt : (n : ℝ) * Real.log 2 < ℓv + (N : ℝ) := by
    have h1 : (n : ℝ) * Real.log 2 - ℓv ≤ (Nat.ceil (max 0 ((n : ℝ) * Real.log 2 - ℓv)) : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    dsimp only [N]
    push_cast
    linarith
  have hpt : ∀ x : Fin n → Bool,
      (if x ∈ S_v then (1 : ℝ) else 0) ≤
        ∑ j ∈ Finset.range N, (v * Real.exp (j : ℝ))⁻¹ *
          (if Real.log (heatFlow (-Real.log a) f x) ∈ Set.Ioc (ℓv + (j : ℝ)) (ℓv + (j : ℝ) + 1)
            then heatFlow (-Real.log a) f x else 0) := by
    intro x
    have hf_pos : 0 < heatFlow (-Real.log a) f x := heatFlow_pos hf hta_pos.le x
    by_cases hx : x ∈ S_v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      have hlt_log : ℓv < Real.log (heatFlow (-Real.log a) f x) := Real.log_lt_log hv0 hx
      have hbd_log : Real.log (heatFlow (-Real.log a) f x) ≤ (n : ℝ) * Real.log 2 := by
        simpa only [revLogDensity_def, sub_zero] using
          revLogDensity_le_mul_log_two (T := -Real.log a) (t := 0) hf hf1 hta_pos.le x
      set w := Real.log (heatFlow (-Real.log a) f x)
      obtain ⟨j, hjN, hj_mem⟩ :
          ∃ j ∈ Finset.range N, w ∈ Set.Ioc (ℓv + (j : ℝ)) (ℓv + (j : ℝ) + 1) := by
        let k := Nat.floor (w - ℓv)
        have hpos : 0 < w - ℓv := sub_pos.mpr hlt_log
        by_cases hint : (k : ℝ) = w - ℓv
        · have hk1 : 1 ≤ k := by
            by_contra h0; have hk0 : k = 0 := by omega
            rw [hk0, Nat.cast_zero] at hint; linarith
          have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
          refine ⟨k - 1, Finset.mem_range.mpr ?_, ⟨by linarith, by linarith⟩⟩
          by_contra hge
          have h1 : (N : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
          linarith
        · have hlt := lt_of_le_of_ne (Nat.floor_le hpos.le) hint
          have hgt := Nat.lt_floor_add_one (w - ℓv)
          refine ⟨k, Finset.mem_range.mpr ?_, ⟨by linarith, by linarith⟩⟩
          by_contra hge
          have h1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
          linarith
      have hterm_ge : 1 ≤ (v * Real.exp (j : ℝ))⁻¹ *
          (if w ∈ Set.Ioc (ℓv + (j : ℝ)) (ℓv + (j : ℝ) + 1)
            then heatFlow (-Real.log a) f x else 0) := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_mem h]
        have hexp_le : v * Real.exp (j : ℝ) ≤ heatFlow (-Real.log a) f x := by
          calc v * Real.exp (j : ℝ) = Real.exp ℓv * Real.exp (j : ℝ) := by
                rw [Real.exp_log hv0]
            _ = Real.exp (ℓv + (j : ℝ)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp w := Real.exp_le_exp.mpr hj_mem.1.le
            _ = heatFlow (-Real.log a) f x := Real.exp_log hf_pos
        rw [← div_eq_inv_mul]
        exact (one_le_div (mul_pos hv0 (Real.exp_pos _))).mpr hexp_le
      refine hterm_ge.trans (Finset.single_le_sum
        (f := fun m : ℕ ↦ (v * Real.exp (m : ℝ))⁻¹ *
          (if Real.log (heatFlow (-Real.log a) f x) ∈ Set.Ioc (ℓv + (m : ℝ)) (ℓv + (m : ℝ) + 1)
            then heatFlow (-Real.log a) f x else 0)) (fun m _ ↦ ?_) hjN)
      refine mul_nonneg (inv_nonneg.mpr (mul_pos hv0 (Real.exp_pos _)).le) ?_
      split_ifs <;> [exact hf_pos.le; exact le_rfl]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      refine Finset.sum_nonneg fun m _ ↦
        mul_nonneg (inv_nonneg.mpr (mul_pos hv0 (Real.exp_pos _)).le) ?_
      split_ifs <;> [exact hf_pos.le; exact le_rfl]
  have hSv_le : (cubeUniformMeasure n).real S_v ≤
      mainWeakTypeConst * constK a / (v * Real.sqrt ℓv) := by
    rw [cubeUniformMeasure_real_eq_cubeExpect]
    calc BooleanFunction.cubeExpect (fun x ↦ if x ∈ S_v then (1 : ℝ) else 0)
        ≤ BooleanFunction.cubeExpect (fun x ↦ ∑ j ∈ Finset.range N, (v * Real.exp (j : ℝ))⁻¹ *
            (if Real.log (heatFlow (-Real.log a) f x) ∈ Set.Ioc (ℓv + (j : ℝ)) (ℓv + (j : ℝ) + 1)
              then heatFlow (-Real.log a) f x else 0)) := BooleanFunction.cubeExpect_mono hpt
      _ = ∑ j ∈ Finset.range N, (v * Real.exp (j : ℝ))⁻¹ *
            logBandMass (-Real.log a) f (Set.Ioc (ℓv + (j : ℝ)) (ℓv + (j : ℝ) + 1)) := by
          rw [cubeExpect_finset_sum_mt]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [BooleanFunction.cubeExpect_smul, logBandMass_apply]
      _ ≤ ∑ j ∈ Finset.range N, (v * Real.exp (j : ℝ))⁻¹ *
            (fixedBandConst * constK a / Real.sqrt ℓv) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
            (inv_nonneg.mpr (mul_pos hv0 (Real.exp_pos _)).le)
          have hj0 : 0 < ℓv + (j : ℝ) := by positivity
          have hband := logBandMass_fixed_band_le ha0 ha1 hj0 hf hf1
          have hsq : Real.sqrt ℓv ≤ Real.sqrt (ℓv + (j : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j])
          exact hband.trans (div_le_div_of_nonneg_left (mul_nonneg fixedBandConst_pos.le hK0.le)
            hsqrt_v_pos hsq)
      _ = (v⁻¹ * (fixedBandConst * constK a / Real.sqrt ℓv)) *
            ∑ j ∈ Finset.range N, (Real.exp (j : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_inv]; ring
      _ ≤ (v⁻¹ * (fixedBandConst * constK a / Real.sqrt ℓv)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_nat_range_le N)
            (mul_nonneg (inv_nonneg.mpr hv0.le)
              (div_nonneg (mul_nonneg fixedBandConst_pos.le hK0.le) hsqrt_v_pos.le))
      _ = mainWeakTypeConst * constK a / (v * Real.sqrt ℓv) := by
          rw [mainWeakTypeConst_def]; ring
  calc u * (cubeUniformMeasure n).real S_u ≤ u * (cubeUniformMeasure n).real S_v :=
        mul_le_mul_of_nonneg_left h_prob_mono hu0.le
    _ ≤ u * (mainWeakTypeConst * constK a / (v * Real.sqrt ℓv)) :=
        mul_le_mul_of_nonneg_left hSv_le hu0.le
    _ = mainWeakTypeConst * constK a * (u / (v * Real.sqrt (Real.log v))) := by ring

private lemma tail_prob_pos_heatFlow_le {n : ℕ} {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu : 1 < u) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hf1 : BooleanFunction.cubeExpect f = 1) :
    u * (cubeUniformMeasure n).real {x | u ≤ heatFlow (-Real.log a) f x} ≤
      mainWeakTypeConst * constK a / Real.sqrt (Real.log u) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlog_u : 0 < Real.log u := Real.log_pos hu
  have hsqrt_u : 0 < Real.sqrt (Real.log u) := Real.sqrt_pos.mpr hlog_u
  let g : ℝ → ℝ := fun v ↦ mainWeakTypeConst * constK a * (u / (v * Real.sqrt (Real.log v)))
  have hg_cont : ContinuousAt g u := by
    have hden_ne : u * Real.sqrt (Real.log u) ≠ 0 := mul_ne_zero hu0.ne' hsqrt_u.ne'
    have hden : ContinuousAt (fun v ↦ v * Real.sqrt (Real.log v)) u :=
      continuousAt_id.mul (Real.continuousAt_log hu0.ne').sqrt
    exact continuousAt_const.mul (continuousAt_const.div hden hden_ne)
  have hg_tend : Tendsto g (nhdsWithin u (Set.Iio u)) (𝓝 (g u)) :=
    hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ v in nhdsWithin u (Set.Iio u),
      u * (cubeUniformMeasure n).real {x | u ≤ heatFlow (-Real.log a) f x} ≤ g v :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Ioi_mem_nhds hu) fun v hv1 hvu ↦
      tail_prob_pos_heatFlow_level_le ha0 ha1 hv1 hvu hf hf1)
  have hle := ge_of_tendsto hg_tend hev
  have hgu : g u = mainWeakTypeConst * constK a / Real.sqrt (Real.log u) := by
    dsimp only [g]
    field_simp [hu0.ne', hsqrt_u.ne']
  rwa [hgu] at hle

/-- **Theorem `thm:main` (`eq:main-theorem`)**: for every $0 < a < 1$, $u > 1$, and
$n \in \mathbb{N}$ (including $n \ge 1$),
$\psi_{\mu_a}(u) \le \mathrm{mainWeakTypeConst} \cdot K_a / \sqrt{\log u}$. -/
theorem weak_type_convolution_bound {n : ℕ} {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu : 1 < u) :
    convWeakType (biasedCoinMeasure n a) u ≤
      mainWeakTypeConst * constK a / Real.sqrt (Real.log u) := by
  have ha_abs : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1.le⟩
  have hprob : (biasedCoinMeasure n a) Set.univ = 1 :=
    (isProbabilityMeasure_biasedCoinMeasure ha_abs).measure_univ
  have hK0 : 0 < constK a := zero_lt_one.trans (one_lt_constK ha0 ha1)
  have hlog_u : 0 < Real.log u := Real.log_pos hu
  have hsqrt_u : 0 < Real.sqrt (Real.log u) := Real.sqrt_pos.mpr hlog_u
  have hB0 : 0 ≤ mainWeakTypeConst * constK a / Real.sqrt (Real.log u) :=
    div_nonneg (mul_nonneg mainWeakTypeConst_pos.le hK0.le) hsqrt_u.le
  refine convWeakType_le_of_forall (biasedCoinMeasure n a) u _ hB0 fun f hf hf1 ↦ ?_
  let p : ℝ := (cubeUniformMeasure n).real {x | u ≤ convOp (biasedCoinMeasure n a) f x}
  let lhs : ℝ → ℝ := fun ε ↦ ((u + ε) / (1 + ε)) * p
  let rhs : ℝ → ℝ := fun ε ↦
    mainWeakTypeConst * constK a / Real.sqrt (Real.log ((u + ε) / (1 + ε)))
  have hev : lhs ≤ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] rhs := by
    refine Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (0 : ℝ) < ε) fun ε hε ↦ ?_
    have h1ε : 0 < 1 + ε := by linarith
    let fε : (Fin n → Bool) → ℝ := fun x ↦ (f x + ε) / (1 + ε)
    let uε : ℝ := (u + ε) / (1 + ε)
    have hfε_pos : ∀ x, 0 < fε x := fun x ↦ div_pos (by linarith [hf x]) h1ε
    have hfε_1 : BooleanFunction.cubeExpect fε = 1 := by
      rw [cubeExpect_eq_sum_div_mt]
      have hsum_eq : (∑ x : Fin n → Bool, fε x) =
          ((∑ x : Fin n → Bool, f x) + ε * (2 : ℝ) ^ n) / (1 + ε) := by
        simp only [fε, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, mul_comm _ ε, Nat.cast_pow, Nat.cast_ofNat]
      have hsum_f : (∑ x : Fin n → Bool, f x) = (2 : ℝ) ^ n := by
        have hce := hf1
        rw [cubeExpect_eq_sum_div_mt] at hce
        exact ((div_eq_iff (by positivity : (2 : ℝ) ^ n ≠ 0)).mp hce).trans (one_mul _)
      rw [hsum_eq, hsum_f]
      field_simp [h1ε.ne', (by positivity : (2 : ℝ) ^ n ≠ 0)]
    have huε : 1 < uε := by
      dsimp only [uε]
      rw [one_lt_div h1ε]
      linarith
    have hset : {x | u ≤ convOp (biasedCoinMeasure n a) f x} =
        {x | uε ≤ heatFlow (-Real.log a) fε x} := by
      ext x
      simp only [Set.mem_ofPred_eq, heatFlow_neg_log_eq_convOp ha0 ha1,
        convOp_affine_rescaled _ hprob h1ε, uε, fε]
      rw [div_le_div_iff_of_pos_right h1ε]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hpos_bd := tail_prob_pos_heatFlow_le ha0 ha1 huε hfε_pos hfε_1
    simpa only [lhs, rhs, p, uε, hset] using hpos_bd
  have hlhs_tend : Tendsto lhs (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (u * p)) := by
    have hc : ContinuousAt lhs 0 :=
      ((continuousAt_const.add continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (by norm_num)).mul continuousAt_const
    simpa only [lhs, add_zero, div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_tend : Tendsto rhs (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (mainWeakTypeConst * constK a / Real.sqrt (Real.log u))) := by
    have huε_cont : ContinuousAt (fun ε : ℝ ↦ (u + ε) / (1 + ε)) 0 :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (by norm_num)
    have hlog_cont : ContinuousAt (fun ε : ℝ ↦ Real.log ((u + ε) / (1 + ε))) 0 :=
      (Real.continuousAt_log (by simpa using (zero_lt_one.trans hu).ne')).comp huε_cont
    have hc : ContinuousAt rhs 0 :=
      continuousAt_const.div hlog_cont.sqrt (by simpa using hsqrt_u.ne')
    simpa only [rhs, add_zero, div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev

/-- Explicit-form Theorem `thm:main` (`eq:main-theorem`):
$\psi_{\mu_a}(u) \le \mathrm{mainWeakTypeConst} \cdot \kappa_a^2
(\log \kappa_a / (\kappa_a - 1))^{1/2} / \sqrt{\log u}$ for every $0 < a < 1$, $u > 1$,
and $n \in \mathbb{N}$. -/
theorem weak_type_convolution_bound_explicit {n : ℕ} {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu : 1 < u) :
    convWeakType (biasedCoinMeasure n a) u ≤
      mainWeakTypeConst *
        (kappa a ^ 2 * (Real.log (kappa a) / (kappa a - 1)) ^ (1 / 2 : ℝ)) /
        Real.sqrt (Real.log u) := by
  have h := weak_type_convolution_bound (n := n) ha0 ha1 hu
  rwa [constK_eq ha0 ha1, Real.sqrt_eq_rpow] at h

/-- Existential universal-constant form of Theorem `thm:main` (`eq:main-theorem`) for all
$n \ge 1$, $0 < a < 1$, and $u > 1$. -/
theorem exists_weak_type_convolution_bound :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {a u : ℝ}, 0 < a → a < 1 → 1 < u →
      convWeakType (biasedCoinMeasure n a) u ≤
        C * (kappa a ^ 2 * (Real.log (kappa a) / (kappa a - 1)) ^ (1 / 2 : ℝ)) /
          Real.sqrt (Real.log u) :=
  ⟨mainWeakTypeConst, mainWeakTypeConst_pos, fun {_} _ {_ _} ha0 ha1 hu ↦
    weak_type_convolution_bound_explicit ha0 ha1 hu⟩

/-- Non-vacuity witness on $(n, a, u) = (2, 1/2, 3/2)$ showing that the hypotheses of
`weak_type_convolution_bound` are jointly inhabited and $0 < \psi_{\mu_{1/2}}(3/2) \le
\mathrm{mainWeakTypeConst} \cdot K_{1/2} / \sqrt{\log(3/2)}$. -/
theorem weak_type_convolution_nonvacuous_witness :
    0 < convWeakType (biasedCoinMeasure 2 (1 / 2)) (3 / 2) ∧
      convWeakType (biasedCoinMeasure 2 (1 / 2)) (3 / 2) ≤
        mainWeakTypeConst * constK (1 / 2) / Real.sqrt (Real.log (3 / 2)) := by
  classical
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  let f₀ : (Fin 2 → Bool) → ℝ := fun x ↦ if x = x₀ then 4 else 0
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun x ↦ by dsimp only [f₀]; split_ifs <;> norm_num
  have hf₀_abs : (fun x ↦ |f₀ x|) = f₀ := funext fun x ↦ abs_of_nonneg (hf₀_nn x)
  have hf₀_exp : BooleanFunction.cubeExpect f₀ = 1 := by
    rw [cubeExpect_eq_sum_div_mt,
      Finset.sum_eq_single x₀ (fun y _ hy ↦ by simp [f₀, hy])
        (fun h ↦ absurd (Finset.mem_univ x₀) h)]
    simp [f₀]; norm_num
  have hf₀_norm : BooleanFunction.cubeExpect (fun x ↦ |f₀ x|) = 1 := by
    rw [hf₀_abs, hf₀_exp]
  have ha_abs : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hconv_val : convOp (biasedCoinMeasure 2 (1 / 2)) f₀ x₀ = 9 / 4 := by
    rw [convOp_def, Finset.sum_eq_single x₀]
    · have hxor : xorCube x₀ x₀ = x₀ := by simp [x₀]
      rw [hxor, biasedCoinMeasure_real_singleton ha_abs x₀, biasedCoinWeight_def]
      simp only [x₀, boolSign_false, mul_one, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, f₀, ↓reduceIte]
      norm_num
    · intro y _ hy
      have hne : xorCube x₀ y ≠ x₀ := by simpa only [x₀, false_xorCube] using hy
      simp [f₀, hne]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  have hx₀_mem : x₀ ∈ {x | (3 / 2 : ℝ) ≤ convOp (biasedCoinMeasure 2 (1 / 2)) f₀ x} := by
    simp only [Set.mem_ofPred_eq, hconv_val]; norm_num
  have hprob_ge : (1 / 4 : ℝ) ≤ (cubeUniformMeasure 2).real
      {x | (3 / 2 : ℝ) ≤ convOp (biasedCoinMeasure 2 (1 / 2)) f₀ x} := by
    have hsing : (cubeUniformMeasure 2).real {x₀} = 1 / 4 := by
      rw [cubeUniformMeasure_real_singleton]; norm_num
    rw [← hsing]
    exact measureReal_mono (Set.singleton_subset_iff.mpr hx₀_mem)
  have hbdd : BddAbove { r : ℝ | ∃ f : (Fin 2 → Bool) → ℝ,
      (∀ x, 0 ≤ f x) ∧ BooleanFunction.cubeExpect (fun x ↦ |f x|) = 1 ∧
        r = (3 / 2 : ℝ) * (cubeUniformMeasure 2).real
          {x | (3 / 2 : ℝ) ≤ convOp (biasedCoinMeasure 2 (1 / 2)) f x} } :=
    ⟨3 / 2, by
      rintro r ⟨_, _, _, rfl⟩
      exact mul_le_of_le_one_right (by norm_num) measureReal_le_one⟩
  have hpos : 0 < convWeakType (biasedCoinMeasure 2 (1 / 2)) (3 / 2) := by
    rw [convWeakType_def]
    have hmem : (3 / 2 : ℝ) * (cubeUniformMeasure 2).real
        {x | (3 / 2 : ℝ) ≤ convOp (biasedCoinMeasure 2 (1 / 2)) f₀ x} ≤
        sSup { r : ℝ | ∃ f : (Fin 2 → Bool) → ℝ,
          (∀ x, 0 ≤ f x) ∧ BooleanFunction.cubeExpect (fun x ↦ |f x|) = 1 ∧
            r = (3 / 2 : ℝ) * (cubeUniformMeasure 2).real
              {x | (3 / 2 : ℝ) ≤ convOp (biasedCoinMeasure 2 (1 / 2)) f x} } :=
      le_csSup hbdd ⟨f₀, hf₀_nn, hf₀_norm, rfl⟩
    linarith
  exact ⟨hpos, weak_type_convolution_bound (by norm_num) (by norm_num) (by norm_num)⟩

end MainTheorem

end Papers.arxiv_2608_15515
