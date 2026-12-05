module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24044.Characterization
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Classical Discrete Hardy Benchmark via the Muckenhoupt–Bradley Characterization

Explicit evaluation of the Muckenhoupt–Bradley testing constant `β` and the resulting upper bounds
under standard Lean axioms on the classical discrete Hardy benchmark of Section 2: `X = ℕ` with
counting measure, `X_n = {n}`, `p = q > 1`, `m ≡ 1`, `b_n ≡ 1`, and `M_n = n + 1`. Proves that
`s_N = (N + 1)^{p-1} ∑_{n ≥ N} (n + 1)^{-p}` is antitone, evaluates `β = ζ(p)^{1/p}`, and deduces
both the measure-level bound and the real series inequality with constant
`(p / (p - 1)) ^ p * (p - 1) * ζ(p)`.

## Main declarations

- `Papers.«arxiv-2606.24044».classicalDiscreteHardySeq`: sequence
  `s_N = (N + 1)^{p-1} ∑_{n ≥ N} (n + 1)^{-p}`.
- `Papers.«arxiv-2606.24044».classicalDiscreteHardySeq_antitone`: proof that `s_N` is antitone.
- `Papers.«arxiv-2606.24044».classical_discrete_hardy_example`: evaluation `β = ζ(p)^{1/p}` and
  measure-level Hardy bound on `ℕ`.
- `Papers.«arxiv-2606.24044».classical_discrete_hardy_series_le`: real series Hardy bound with
  constant `(p / (p - 1)) ^ p * (p - 1) * ζ(p)`.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 2, Example 1 (classical discrete Hardy inequality).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal Topology

private lemma setIntegral_finset_count {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (s : Finset X) (f : X → ℂ) :
    ∫ x in (s : Set X), f x ∂Measure.count = ∑ x ∈ s, f x := by
  have hint : IntegrableOn f (s : Set X) Measure.count := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_finset s (fun x ↦ ‖f x‖ₑ)]
    exact ENNReal.sum_lt_top.mpr fun x _ ↦ by simp [eNorm_lt_top]
  rw [MeasureTheory.setIntegral_finset s hint]
  simp [Measure.real]

private lemma summable_and_tsum_le_of_tsum_ofReal_le {ι : Type*} {g : ι → ℝ} {R : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hR : 0 ≤ R)
    (hle : ∑' i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal R) :
    Summable g ∧ ∑' i, g i ≤ R := by
  have hfin (u : Finset ι) : ∑ i ∈ u, g i ≤ R := by
    refine (ENNReal.ofReal_le_ofReal_iff hR).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hg i]
    exact (sum_le_tsum u).trans hle
  exact ⟨summable_of_sum_le hg hfin, Real.tsum_le_of_sum_le hg hfin⟩

private lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p) := by
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹ :=
    (Real.summable_nat_rpow_inv).mpr hp
  exact ((summable_nat_add_iff 1).mpr hnat).congr fun n ↦
    (Real.rpow_neg (Nat.cast_nonneg (n + 1)) p).symm

private lemma zeta_re_eq_tsum {p : ℝ} (hp : 1 < p) :
    (riemannZeta (p : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-p) := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (p : ℂ)) (by simpa using hp)
  have hterm_eq (n : ℕ) :
      (1 : ℂ) / ((n : ℂ) + 1) ^ (p : ℂ) = ((((n + 1 : ℕ) : ℝ) ^ (-p) : ℝ) : ℂ) := by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_cpow hn.le, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hn.le]
  have hsumm_c : Summable fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (p : ℂ) := by
    refine Summable.of_norm ((summable_nat_add_one_rpow_neg hp).congr fun n ↦ ?_)
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hterm_eq n, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
  rw [hz, Complex.re_tsum hsumm_c]
  refine tsum_congr fun n ↦ ?_
  rw [hterm_eq n, Complex.ofReal_re]

/-! ### Section 2, Example 1: Classical Discrete Hardy Inequality -/

private lemma one_sub_inv_rpow_ge {a y : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    1 + a * y ≤ (1 - y) ^ (-a) := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (-a)
  have hg_cont : ContinuousOn g (Icc 0 y) := by
    refine ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ Or.inl (sub_ne_zero.mpr (ht.2.trans_lt hy1).ne')
  have hg_deriv : ∀ t ∈ Ioo 0 y, HasDerivAt g (a * (1 - t) ^ (-a - 1)) t := by
    intro t ht
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpos : 0 < 1 - t := sub_pos.mpr (ht.2.trans hy1)
    have hp := hsub.rpow_const (p := -a) (Or.inl hpos.ne')
    convert hp using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ a * (1 - t) ^ (-a - 1))
    hypos hg_cont hg_deriv
  have hc_pos : 0 < 1 - c := sub_pos.mpr (hc.2.trans hy1)
  have hc_le : 1 - c ≤ 1 := sub_le_self _ hc.1.le
  have hpow_ge : 1 ≤ (1 - c) ^ (-a - 1) := by
    rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg hc_pos.le, ← Real.inv_rpow hc_pos.le]
    exact Real.one_le_rpow ((one_le_inv₀ hc_pos).mpr hc_le) (by linarith)
  have hge : a ≤ (g y - g 0) / (y - 0) := by
    rw [← hslope]
    exact le_mul_of_one_le_right ha.le hpow_ge
  rw [sub_zero, le_div_iff₀ hypos] at hge
  simp only [g, sub_zero, Real.one_rpow] at hge
  linarith

private lemma phi_mono_on_Ici {a x₁ x₂ : ℝ} (ha : 0 < a) (hx1 : 0 < x₁) (hx12 : x₁ ≤ x₂) :
    x₁ * (1 - (x₁ / (x₁ + 1)) ^ a) ≤ x₂ * (1 - (x₂ / (x₂ + 1)) ^ a) := by
  rcases eq_or_lt_of_le hx12 with rfl | hlt
  · exact le_rfl
  let φ : ℝ → ℝ := fun x ↦ x - x ^ (a + 1) * (x + 1) ^ (-a)
  have hφ_eq (x : ℝ) (hx : 0 < x) : x * (1 - (x / (x + 1)) ^ a) = φ x := by
    have hx1' : 0 < x + 1 := by linarith
    simp only [φ]
    rw [Real.div_rpow hx.le hx1'.le, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hx1'.le]
    ring
  rw [hφ_eq x₁ hx1, hφ_eq x₂ (hx1.trans hlt)]
  have hcont : ContinuousOn φ (Icc x₁ x₂) := by
    refine continuousOn_id.sub (ContinuousOn.mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hx1.trans_le hx.1).ne')
      ((continuousOn_id.add continuousOn_const).rpow_const
        fun x hx ↦ Or.inl fun h0 ↦ by
          simp only [Pi.add_apply, id_eq] at h0
          linarith [hx1.trans_le hx.1]))
  have hderiv : ∀ x ∈ Ioo x₁ x₂,
      HasDerivAt φ (1 - (1 - (x + 1)⁻¹) ^ a * (1 + a * (x + 1)⁻¹)) x := by
    intro x hx
    have hxpos : 0 < x := hx1.trans hx.1
    have hx1pos : 0 < x + 1 := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (a + 1)) ((a + 1) * x ^ a) x := by
      simpa using (hasDerivAt_id' x).rpow_const (p := a + 1) (Or.inl hxpos.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (-a)) ((-a) * (x + 1) ^ (-a - 1)) x := by
      simpa using ((hasDerivAt_id' x).add_const (1 : ℝ)).rpow_const (p := -a) (Or.inl hx1pos.ne')
    have hsub := (hasDerivAt_id' x).sub (h1.mul h2)
    convert hsub using 1
    have hratio : 1 - (x + 1)⁻¹ = x / (x + 1) := by
      field_simp [hx1pos.ne']
      ring
    rw [hratio, Real.div_rpow hxpos.le hx1pos.le,
      show -a - 1 = -(a + 1) by ring, Real.rpow_neg hx1pos.le,
      Real.rpow_neg hx1pos.le, Real.rpow_add hx1pos, Real.rpow_add hxpos]
    simp only [Real.rpow_one]
    field_simp [hx1pos.ne', (Real.rpow_pos_of_pos hx1pos a).ne']
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun x ↦ 1 - (1 - (x + 1)⁻¹) ^ a * (1 + a * (x + 1)⁻¹)) hlt hcont hderiv
  have hy0 : 0 ≤ (c + 1)⁻¹ := by
    have hc1pos : 0 < c + 1 := by linarith [hx1.trans hc.1]
    positivity
  have hy1 : (c + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [hx1.trans hc.1])
  have h1y_pos : 0 < 1 - (c + 1)⁻¹ := sub_pos.mpr hy1
  have hbound : (1 - (c + 1)⁻¹) ^ a * (1 + a * (c + 1)⁻¹) ≤ 1 := by
    have hineq := one_sub_inv_rpow_ge ha hy0 hy1
    rw [Real.rpow_neg h1y_pos.le] at hineq
    calc (1 - (c + 1)⁻¹) ^ a * (1 + a * (c + 1)⁻¹)
        ≤ (1 - (c + 1)⁻¹) ^ a * ((1 - (c + 1)⁻¹) ^ a)⁻¹ :=
          mul_le_mul_of_nonneg_left hineq (Real.rpow_nonneg h1y_pos.le a)
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos h1y_pos a).ne'
  have hnonneg : 0 ≤ (φ x₂ - φ x₁) / (x₂ - x₁) := by
    rw [← hslope]
    linarith
  rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hnonneg
  linarith

/-- Sequence `s_N = (N + 1)^{p-1} ∑_{n ≥ N} (n + 1)^{-p}` governing the Bradley testing constant
for the classical discrete Hardy inequality. -/
noncomputable def classicalDiscreteHardySeq (p : ℝ) (N : ℕ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) ^ (p - 1) * ∑' n : ℕ, if N ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p) else 0

/-- Explicit unfolding formula for `classicalDiscreteHardySeq`. -/
theorem classicalDiscreteHardySeq_def (p : ℝ) (N : ℕ) :
    classicalDiscreteHardySeq p N =
      ((N + 1 : ℕ) : ℝ) ^ (p - 1) * ∑' n : ℕ, if N ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p) else 0 := by
  rfl

/-- For `p > 1`, `N ↦ classicalDiscreteHardySeq p N` is antitone, attaining its supremum at
`N = 0`. -/
theorem classicalDiscreteHardySeq_antitone {p : ℝ} (hp : 1 < p) :
    Antitone (classicalDiscreteHardySeq p) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  have ha : 0 < p - 1 := sub_pos.mpr hp
  have hsumm : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p) :=
    summable_nat_add_one_rpow_neg hp
  have hsumm_tail (M : ℕ) : Summable fun n : ℕ ↦ if M ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p) else 0 :=
    hsumm.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hterm (n : ℕ) :
      (((N + 2 : ℕ) : ℝ) ^ (p - 1) - ((N + 1 : ℕ) : ℝ) ^ (p - 1)) *
        ((n + N + 2 : ℕ) : ℝ) ^ (-p) ≤
      (((N + 2 : ℕ) : ℝ) ^ (p - 1) / ((N + 1 : ℕ) : ℝ)) *
        (((n + N + 2 : ℕ) : ℝ) ^ (-(p - 1)) - ((n + N + 3 : ℕ) : ℝ) ^ (-(p - 1))) := by
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN2pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have hn2pos : (0 : ℝ) < ((n + N + 2 : ℕ) : ℝ) := by positivity
    have hn3pos : (0 : ℝ) < ((n + N + 3 : ℕ) : ℝ) := by positivity
    have hle_Nn : ((N + 1 : ℕ) : ℝ) ≤ ((n + N + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + 1 ≤ n + N + 2)
    have hphi := phi_mono_on_Ici ha hN1 hle_Nn
    have hN2 : (((N + 1 : ℕ) : ℝ) + 1) = ((N + 2 : ℕ) : ℝ) := by push_cast; ring
    have hn3 : (((n + N + 2 : ℕ) : ℝ) + 1) = ((n + N + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hN2, hn3] at hphi
    have hphi_l : ((N + 1 : ℕ) : ℝ) * (1 - (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) ^ (p - 1)) =
        (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) ^ (p - 1)) *
          (((N + 2 : ℕ) : ℝ) ^ (p - 1) - ((N + 1 : ℕ) : ℝ) ^ (p - 1)) := by
      rw [Real.div_rpow hN1.le hN2pos.le]
      field_simp [(Real.rpow_pos_of_pos hN2pos (p - 1)).ne']
    rw [hphi_l] at hphi
    have hmul := mul_le_mul_of_nonneg_left hphi (Real.rpow_nonneg hn2pos.le (-p))
    have hsimp_r : ((n + N + 2 : ℕ) : ℝ) ^ (-p) * (((n + N + 2 : ℕ) : ℝ) *
        (1 - (((n + N + 2 : ℕ) : ℝ) / ((n + N + 3 : ℕ) : ℝ)) ^ (p - 1))) =
        ((n + N + 2 : ℕ) : ℝ) ^ (-(p - 1)) - ((n + N + 3 : ℕ) : ℝ) ^ (-(p - 1)) := by
      have hp_split : ((n + N + 2 : ℕ) : ℝ) ^ p =
          ((n + N + 2 : ℕ) : ℝ) ^ (p - 1) * ((n + N + 2 : ℕ) : ℝ) := by
        rw [← Real.rpow_add_one hn2pos.ne', sub_add_cancel]
      rw [Real.div_rpow hn2pos.le hn3pos.le, Real.rpow_neg hn2pos.le, Real.rpow_neg hn2pos.le,
        Real.rpow_neg hn3pos.le, hp_split]
      field_simp [hn2pos.ne', (Real.rpow_pos_of_pos hn2pos (p - 1)).ne',
        (Real.rpow_pos_of_pos hn3pos (p - 1)).ne']
    rw [hsimp_r] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (div_nonneg (Real.rpow_pos_of_pos hN2pos (p - 1)).le hN1.le)
    calc (((N + 2 : ℕ) : ℝ) ^ (p - 1) - ((N + 1 : ℕ) : ℝ) ^ (p - 1)) *
          ((n + N + 2 : ℕ) : ℝ) ^ (-p)
        = (((N + 2 : ℕ) : ℝ) ^ (p - 1) / ((N + 1 : ℕ) : ℝ)) *
            (((n + N + 2 : ℕ) : ℝ) ^ (-p) *
              ((((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) ^ (p - 1)) *
                (((N + 2 : ℕ) : ℝ) ^ (p - 1) - ((N + 1 : ℕ) : ℝ) ^ (p - 1)))) := by
            field_simp [hN1.ne', (Real.rpow_pos_of_pos hN2pos (p - 1)).ne']
      _ ≤ (((N + 2 : ℕ) : ℝ) ^ (p - 1) / ((N + 1 : ℕ) : ℝ)) *
            (((n + N + 2 : ℕ) : ℝ) ^ (-(p - 1)) - ((n + N + 3 : ℕ) : ℝ) ^ (-(p - 1))) := hmul2
  have hhas_tel : HasSum (fun n : ℕ ↦
      ((n + N + 2 : ℕ) : ℝ) ^ (-(p - 1)) - ((n + N + 3 : ℕ) : ℝ) ^ (-(p - 1)))
      (((N + 2 : ℕ) : ℝ) ^ (-(p - 1))) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _).mpr ?_
    · have hle : ((n + N + 2 : ℕ) : ℝ) ≤ ((n + N + 3 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith))
    · have htend : Tendsto (fun m : ℕ ↦ ((m + N + 2 : ℕ) : ℝ) ^ (-(p - 1))) atTop (𝓝 0) := by
        have hnat : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (p - 1))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop ha |>.comp tendsto_natCast_atTop_atTop)
        refine (hnat.comp (tendsto_add_atTop_nat (N + 2))).congr fun m ↦ ?_
        simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
        congr 2
      have hsub_tend := tendsto_const_nhds (x := ((N + 2 : ℕ) : ℝ) ^ (-(p - 1))).sub htend
      rw [sub_zero] at hsub_tend
      refine hsub_tend.congr fun m ↦ ?_
      have hg := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + N + 2 : ℕ) : ℝ) ^ (-(p - 1))) m
      rw [zero_add] at hg
      refine hg.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hk3 : k + 1 + N + 2 = k + N + 3 := by omega
      rw [hk3]
  have hsum_le : (((N + 2 : ℕ) : ℝ) ^ (p - 1) - ((N + 1 : ℕ) : ℝ) ^ (p - 1)) *
      ∑' n : ℕ, (if N + 1 ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p) else 0) ≤
      ((N + 1 : ℕ) : ℝ)⁻¹ := by
    have hshift : ∑' n : ℕ, (if N + 1 ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p) else 0) =
        ∑' n : ℕ, ((n + N + 2 : ℕ) : ℝ) ^ (-p) := by
      rw [← (hsumm_tail (N + 1)).sum_add_tsum_nat_add (N + 1)]
      rw [Finset.sum_eq_zero (fun k hk ↦ by simp [Nat.not_le_of_gt (Finset.mem_range.mp hk)]),
        zero_add]
      refine tsum_congr fun n ↦ ?_
      have hle : N + 1 ≤ n + (N + 1) := Nat.le_add_left _ _
      simp only [hle, ↓reduceIte]
      ring_nf
    rw [hshift, ← tsum_mul_left]
    have hsumm_l : Summable fun n : ℕ ↦
        (((N + 2 : ℕ) : ℝ) ^ (p - 1) - ((N + 1 : ℕ) : ℝ) ^ (p - 1)) *
          ((n + N + 2 : ℕ) : ℝ) ^ (-p) :=
      ((summable_nat_add_iff (N + 1)).mpr hsumm).congr (fun n ↦ by ring_nf) |>.mul_left _
    have hsumm_r : Summable fun n : ℕ ↦
        (((N + 2 : ℕ) : ℝ) ^ (p - 1) / ((N + 1 : ℕ) : ℝ)) *
          (((n + N + 2 : ℕ) : ℝ) ^ (-(p - 1)) - ((n + N + 3 : ℕ) : ℝ) ^ (-(p - 1))) :=
      hhas_tel.summable.mul_left _
    refine (Summable.tsum_le_tsum hterm hsumm_l hsumm_r).trans_eq ?_
    rw [tsum_mul_left, hhas_tel.tsum_eq]
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg hN2.le]
    field_simp [hN1.ne', (Real.rpow_pos_of_pos hN2 (p - 1)).ne']
  have hsplit_N : ∑' n : ℕ, (if N ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p) else 0) =
      ((N + 1 : ℕ) : ℝ) ^ (-p) +
        ∑' n : ℕ, (if N + 1 ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p) else 0) := by
    rw [← (hsumm_tail N).sum_add_tsum_nat_add N,
      ← (hsumm_tail (N + 1)).sum_add_tsum_nat_add (N + 1)]
    rw [Finset.sum_eq_zero (fun k hk ↦ by simp [Nat.not_le_of_gt (Finset.mem_range.mp hk)]),
      Finset.sum_eq_zero (fun k hk ↦ by simp [Nat.not_le_of_gt (Finset.mem_range.mp hk)]),
      zero_add, zero_add]
    have hshift1 : Summable fun n : ℕ ↦ if N ≤ n + N then ((n + N + 1 : ℕ) : ℝ) ^ (-p) else 0 :=
      (summable_nat_add_iff N).mpr (hsumm_tail N)
    rw [← hshift1.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [zero_add, le_refl, ↓reduceIte]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have h1 : N ≤ n + 1 + N := by omega
    have h2 : N + 1 ≤ n + (N + 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    ring_nf
  rw [classicalDiscreteHardySeq_def, classicalDiscreteHardySeq_def, hsplit_N, mul_add]
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hfirst : ((N + 1 : ℕ) : ℝ) ^ (p - 1) * ((N + 1 : ℕ) : ℝ) ^ (-p) =
      ((N + 1 : ℕ) : ℝ)⁻¹ := by
    rw [← Real.rpow_add hN1, show p - 1 + -p = -1 by ring, Real.rpow_neg_one]
  linarith

/-- For `X = ℕ` with counting measure, singleton partition `X_n = {n}`, `1 < p < ∞`, `q = p`,
`m ≡ 1`, `b_n ≡ 1`, and `M_n = n + 1`, the Muckenhoupt–Bradley constant equals `ζ(p)^{1/p}`, and
the nested-average Hardy bound holds with constant `discreteHardyFactor p p * ζ(p)^{1/p}`. -/
theorem classical_discrete_hardy_example {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let X_set : ℕ → Set ℕ := fun n ↦ {n}
    let M : ℕ → ℝ≥0∞ := fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)
    let m : ℕ → ℂ := fun _ ↦ 1
    weightBradleyConst Measure.count X_set 1 M p p m =
      ENNReal.ofReal ((riemannZeta (p.toReal : ℂ)).re ^ (1 / p.toReal)) ∧
    ∀ f : ℕ → ℂ,
      eHardyMeasureLHS Measure.count X_set 1 M p m f ≤
        discreteHardyFactor p p *
          ENNReal.ofReal ((riemannZeta (p.toReal : ℂ)).re ^ (1 / p.toReal)) *
          eLpNorm f p Measure.count := by
  intro X_set M m
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  set p' := ENNReal.conjExponent p
  have hc : p.HolderConjugate p' := .conjExponent hp1.le
  have hcr : p.toReal.HolderConjugate p'.toReal := hc.toReal hpr
  have hp'0 : 0 < p'.toReal := hcr.symm.pos
  have hzeta_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-p.toReal) = (riemannZeta (p.toReal : ℂ)).re :=
    (zeta_re_eq_tsum hpr).symm
  have hw_eq (k : ℕ) : weightSeq Measure.count X_set m p k = 1 := by
    rw [weightSeq_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hc.symm.ne_zero
      (fun h ↦ hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one)))
      Measurable.of_discrete.aestronglyMeasurable]
    simp [X_set, m, ENNReal.one_rpow]
  have hB_eq : weightBradleyConst Measure.count X_set 1 M p p m =
      ENNReal.ofReal ((riemannZeta (p.toReal : ℂ)).re ^ (1 / p.toReal)) := by
    rw [weightBradleyConst_eq_tsum Measure.count X_set (b := 1) (M := M)
      (fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩) hp1 le_rfl hp_top hp_top m]
    have hN_eq (N : ℕ) :
        (∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) / M n ^ p.toReal else 0) ^ (1 / p.toReal) *
          (∑ k ∈ Finset.Iic N,
            weightSeq Measure.count X_set m p k ^ (ENNReal.conjExponent p).toReal /
              (1 : ℝ≥0∞) ^ ((ENNReal.conjExponent p).toReal / p.toReal)) ^
            (1 / (ENNReal.conjExponent p).toReal) =
        ENNReal.ofReal ((classicalDiscreteHardySeq p.toReal N) ^ (1 / p.toReal)) := by
      simp_rw [hw_eq, ENNReal.one_rpow, div_one, Finset.sum_const, Nat.card_Iic,
        nsmul_eq_mul, mul_one, one_div]
      have hsum_real : ∑' n : ℕ, (if N ≤ n then (M n ^ p.toReal)⁻¹ else 0) =
          ENNReal.ofReal (∑' n : ℕ, if N ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p.toReal) else 0) := by
        have hsumm :
            Summable fun n : ℕ ↦ if N ≤ n then ((n + 1 : ℕ) : ℝ) ^ (-p.toReal) else 0 :=
          (summable_nat_add_one_rpow_neg hpr).of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
            (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity) hsumm]
        refine tsum_congr fun n ↦ ?_
        by_cases hn : N ≤ n
        · simp only [hn, ↓reduceIte, M]
          have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hn1,
            ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hn1 _), ← Real.rpow_neg hn1.le]
        · simp [hn]
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hcard_eq : (((N + 1 : ℕ) : ℝ≥0∞)) ^ (ENNReal.conjExponent p).toReal⁻¹ =
          ENNReal.ofReal (((N + 1 : ℕ) : ℝ) ^ ((p.toReal - 1) * p.toReal⁻¹)) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hN1]
        congr 2
        have hinv := hcr.inv_add_inv_eq_one
        dsimp only [p'] at hinv hp'0
        field_simp [hp0.ne', hp'0.ne'] at hinv ⊢
        linarith
      rw [hsum_real, hcard_eq, ENNReal.ofReal_rpow_of_nonneg
        (tsum_nonneg fun n ↦ by split_ifs <;> positivity) (inv_nonneg.mpr hp0.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg
          (tsum_nonneg fun n ↦ by split_ifs <;> positivity) _)]
      congr 1
      rw [classicalDiscreteHardySeq_def, Real.mul_rpow (Real.rpow_nonneg hN1.le _)
        (tsum_nonneg fun n ↦ by split_ifs <;> positivity), ← Real.rpow_mul hN1.le, mul_comm]
    simp_rw [Pi.one_apply, hN_eq]
    have hsup :
        ⨆ N : ℕ, ENNReal.ofReal ((classicalDiscreteHardySeq p.toReal N) ^ (1 / p.toReal)) =
          ENNReal.ofReal ((classicalDiscreteHardySeq p.toReal 0) ^ (1 / p.toReal)) := by
      refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_) (le_iSup_of_le 0 le_rfl)
      exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (tsum_nonneg fun n ↦ by split_ifs <;> positivity))
        (classicalDiscreteHardySeq_antitone hpr (Nat.zero_le N)) (one_div_pos.mpr hp0).le
    rw [hsup]
    congr 2
    simp only [classicalDiscreteHardySeq_def, zero_add, Nat.cast_one, Real.one_rpow, one_mul,
      zero_le, ↓reduceIte, hzeta_eq]
  refine ⟨hB_eq, fun f ↦ ?_⟩
  rw [← hB_eq]
  refine (cor_charac_b_one Measure.count hp1.le le_rfl
    (fun _ ↦ measurableSet_singleton _) (fun i j hij ↦ by simp [hij])
    (by ext x; simp) M (fun n ↦ ⟨by positivity, by simp [M]⟩)
    Measurable.of_discrete.aestronglyMeasurable).2.2 ?_
    f Measurable.of_discrete.aestronglyMeasurable
  rw [hB_eq]
  exact ENNReal.ofReal_lt_top

/-- Explicit real-series classical discrete Hardy bound deduced from the general characterization:
for `1 < p` and a nonnegative `ℓ^p` sequence `a : ℕ → ℝ`, the Cesàro averages are `ℓ^p`-summable
and satisfy
`∑' n, ((∑ k ≤ n, a k) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p * (p - 1) * Re ζ(p) * ∑' n, a n ^ p`. -/
theorem classical_discrete_hardy_series_le {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsumm : Summable fun n ↦ a n ^ p) :
    Summable (fun n : ℕ ↦ ((∑ k ∈ Finset.Iic n, a k) / ((n + 1 : ℕ) : ℝ)) ^ p) ∧
    ∑' n : ℕ, ((∑ k ∈ Finset.Iic n, a k) / ((n + 1 : ℕ) : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * (p - 1) * (riemannZeta (p : ℂ)).re * ∑' n : ℕ, a n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  set pe : ℝ≥0∞ := ENNReal.ofReal p
  have hpe_toReal : pe.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpe1 : 1 < pe := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  have hpe_top : pe ≠ ∞ := ENNReal.ofReal_ne_top
  have hpe0 : pe ≠ 0 := (zero_lt_one.trans hpe1).ne'
  let X_set : ℕ → Set ℕ := fun n ↦ {n}
  let M : ℕ → ℝ≥0∞ := fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)
  let m : ℕ → ℂ := fun _ ↦ 1
  let f : ℕ → ℂ := fun n ↦ (a n : ℂ)
  have hex := (classical_discrete_hardy_example hpe1 hpe_top).2 f
  have hzeta_nn : 0 ≤ (riemannZeta (p : ℂ)).re := by
    rw [zeta_re_eq_tsum hp]
    exact tsum_nonneg fun n ↦ by positivity
  have hRHS : eLpNorm f pe Measure.count ^ p = ENNReal.ofReal (∑' n : ℕ, a n ^ p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 hpe_top
      Measurable.of_discrete.aestronglyMeasurable, hpe_toReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      MeasureTheory.lintegral_count,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (ha n) p) hsumm]
    refine tsum_congr fun n ↦ ?_
    have hnorm : ‖(a n : ℂ)‖ₑ = ENNReal.ofReal (a n) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (ha n)]
    rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (ha n) hp0.le]
  have hLHS : eHardyMeasureLHS Measure.count X_set 1 M pe m f ^ p =
      ∑' n : ℕ, ENNReal.ofReal (((∑ k ∈ Finset.Iic n, a k) / ((n + 1 : ℕ) : ℝ)) ^ p) := by
    rw [eHardyMeasureLHS_def, weightedSeqELpNorm_of_ne_top _ _ hpe_top, hpe_toReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    refine tsum_congr fun n ↦ ?_
    have hnu : nestedUnion X_set n = (Finset.Iic n : Set ℕ) := by
      ext k
      simp [nestedUnion_def, X_set]
    have hint_eq : ∫ x in nestedUnion X_set n, m x * f x ∂Measure.count =
        ((∑ k ∈ Finset.Iic n, a k : ℝ) : ℂ) := by
      rw [hnu, setIntegral_finset_count]
      simp [m, f, Complex.ofReal_sum]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Iic n, a k := Finset.sum_nonneg fun k _ ↦ ha k
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have henorm : ‖((∑ k ∈ Finset.Iic n, a k : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (∑ k ∈ Finset.Iic n, a k) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    simp only [Pi.one_apply, one_mul, hint_eq, henorm, M]
    rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_inv_of_pos hn1,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hn1.le), inv_mul_eq_div,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hsum_nn hn1.le) hp0.le]
  have hfac_pow : discreteHardyFactor pe pe ^ p =
      ENNReal.ofReal ((p / (p - 1)) ^ p * (p - 1)) := by
    rw [discreteHardyFactor_of_one_lt_of_ne_top pe hpe1 hpe_top, hpe_toReal]
    have hqp_pos : 0 < p / (p - 1) := div_pos hp0 hp_sub
    have hprod_pos : 0 ≤ p ^ (1 / p) * (p / (p - 1)) ^ (1 - 1 / p) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hprod_pos hp0.le]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le,
      ← Real.rpow_mul hqp_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      show (1 - 1 / p) * p = p - 1 by field_simp [hp0.ne']]
    calc p * (p / (p - 1)) ^ (p - 1)
        = (p / (p - 1)) ^ (1 : ℝ) * (p / (p - 1)) ^ (p - 1) * (p - 1) := by
          rw [Real.rpow_one, mul_right_comm, div_mul_cancel₀ _ hp_sub.ne']
      _ = (p / (p - 1)) ^ p * (p - 1) := by
          rw [← Real.rpow_add hqp_pos, show (1 : ℝ) + (p - 1) = p by ring]
  have hpow_le := ENNReal.rpow_le_rpow hex hp0.le
  rw [hLHS, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    hfac_pow, hpe_toReal, hRHS,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hzeta_nn _) hp0.le,
    ← Real.rpow_mul hzeta_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos hp0 hp_sub).le p) hp_sub.le),
    ← ENNReal.ofReal_mul (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (div_pos hp0 hp_sub).le p) hp_sub.le) hzeta_nn)] at hpow_le
  refine summable_and_tsum_le_of_tsum_ofReal_le
    (fun n ↦ Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ ha k) (by positivity)) p)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hp0 hp_sub).le p) hp_sub.le)
      hzeta_nn) (tsum_nonneg fun n ↦ Real.rpow_nonneg (ha n) p)) hpow_le

end Papers.arxiv_2606_24044
