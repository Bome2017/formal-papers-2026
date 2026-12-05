module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22073.AlmostSureWIPBase
public import Papers.arxiv_2610_22073.AlmostSureWIPEmpirical

import PaperLib.Probability.FunctionalLimit.EtemadiMaximal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Probability.Independence.InfinitePi

/-!
# Lacey–Philipp Almost Sure Weak Invariance Principle from `o(√n)` ASIP (Section 1 / Section 2)

Formalizes the definitions of almost sure strong and weak invariance principles (`SatisfiesASIP`,
`SatisfiesASWIP`) and proves Theorem 1 of Lacey–Philipp (1990) unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): every strictly stationary sequence
satisfying the ASIP at rate `o(√n)` satisfies the ASWIP on `C([0, 1], ℝ)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace Papers.arxiv_2610_22073

/-! ### 7. Donsker Walk Approximation to Rescaled Glued Brownian Motion -/

section DonskerBrownianBridge

private lemma tendsto_empiricalProb_of_tendsto_of_dist_tendsto
    {x y : ℕ → C(unitInterval, ℝ)} {μ : ProbabilityMeasure C(unitInterval, ℝ)}
    (hx : Tendsto (empiricalProb x) atTop (𝓝 μ))
    (hdist : Tendsto (fun k ↦ dist (x k) (y k)) atTop (𝓝 0)) :
    Tendsto (empiricalProb y) atTop (𝓝 μ) := by
  let hLP := LevyProkhorov.probabilityMeasureHomeomorph (Ω := C(unitInterval, ℝ))
  suffices h : Tendsto (fun n ↦ dist (hLP (empiricalProb y n)) (hLP (empiricalProb x n)))
      atTop (𝓝 0) by
    have hx' := tendsto_iff_dist_tendsto_zero.mp ((hLP.continuous.tendsto μ).comp hx)
    have hy' := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
      (.of_forall fun n ↦ dist_triangle _ (hLP (empiricalProb x n)) _) (by simpa using h.add hx'))
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      (hLP.symm.continuous.tendsto (hLP μ)).comp hy'
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε₂ : ℝ := min (ε / 2) 1; have hε₂_pos : 0 < ε₂ := lt_min (half_pos hε) zero_lt_one
  obtain ⟨K', hK'⟩ := Metric.tendsto_atTop.mp hdist (ε₂ / 2) (half_pos hε₂_pos)
  let K₀ : ℕ := max K' 1
  have hK₀_bd {k : ℕ} (hk : K₀ ≤ k) : dist (x k) (y k) < ε₂ / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hK' k ((le_max_left _ _).trans hk)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (tendsto_atTop.mp tendsto_harmonicSum_atTop (harmonicSum K₀ / (ε₂ / 2)))
  refine ⟨max N₁ K₀, fun n hn ↦ ?_⟩
  have hn_K₀ : K₀ ≤ n := (le_max_right _ _).trans hn; have hn0 : n ≠ 0 := by omega
  have hH_pos := harmonicSum_pos ((le_max_right K' 1).trans hn_K₀)
  have htail_H : (harmonicSum n)⁻¹ * harmonicSum K₀ ≤ ε₂ / 2 := by
    have := (div_le_iff₀ (half_pos hε₂_pos)).mp (hN₁ n ((le_max_left _ _).trans hn))
    rw [inv_mul_le_iff₀ hH_pos]; linarith
  have hLP_le : levyProkhorovEDist (empiricalProb y n : Measure C(unitInterval, ℝ))
      (empiricalProb x n : Measure C(unitInterval, ℝ)) ≤ ENNReal.ofReal (ε₂ / 2) := by
    refine levyProkhorovEDist_le_of_forall _ _ _ fun η B hη hη_top hB ↦ ?_
    have hη_gt : ε₂ / 2 < η.toReal := by
      simpa [ENNReal.toReal_ofReal (half_pos hε₂_pos).le] using
        ENNReal.toReal_strict_mono hη_top.ne hη
    have hdir (u v : ℕ → C(unitInterval, ℝ)) (huv : ∀ k, K₀ ≤ k → dist (u k) (v k) < η.toReal) :
        (empiricalProb u n : Measure C(unitInterval, ℝ)) B ≤
          (empiricalProb v n : Measure C(unitInterval, ℝ)) (Metric.thickening η.toReal B) + η := by
      simp only [coe_empiricalProb, empiricalProbMeasure_of_ne_zero _ hn0, finsetSum_measure_apply,
        smul_apply, smul_eq_mul]
      let w (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((harmonicSum n)⁻¹ * (k : ℝ)⁻¹)
      refine (Finset.sum_le_sum fun k _ ↦ show w k * Measure.dirac (u k) B ≤
          w k * Measure.dirac (v k) (Metric.thickening η.toReal B) +
            if k < K₀ then w k else 0 by
        rw [Measure.dirac_apply' _ hB,
          Measure.dirac_apply' _ Metric.isOpen_thickening.measurableSet]
        by_cases hk : k < K₀
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          exact ((mul_le_mul_of_nonneg_left (Set.indicator_le' (fun _ _ ↦ le_rfl)
            (fun _ _ ↦ zero_le_one) _) zero_le).trans_eq (mul_one _)).trans le_add_self
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, add_zero]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hu : u k ∈ B
          · have hmem : v k ∈ Metric.thickening η.toReal B := Metric.mem_thickening_iff.mpr
              ⟨u k, hu, dist_comm (v k) (u k) ▸ huv k (not_lt.mp hk)⟩
            simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hmem, Pi.one_apply, le_refl]
          · rw [Set.indicator_of_notMem hu]; exact zero_le).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      refine add_le_add le_rfl ((Finset.sum_le_sum_of_subset (t := Finset.Icc 1 K₀)
        fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hH_pos.le)
        (by positivity)), ← Finset.mul_sum]
      exact (ENNReal.ofReal_le_ofReal htail_H).trans hη.le
    exact ⟨hdir y x fun k hk ↦ by rw [dist_comm]; exact (hK₀_bd hk).trans hη_gt,
      hdir x y fun k hk ↦ (hK₀_bd hk).trans hη_gt⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, LevyProkhorov.dist_probabilityMeasure_def]
  change (levyProkhorovEDist (empiricalProb y n : Measure C(unitInterval, ℝ))
    (empiricalProb x n : Measure C(unitInterval, ℝ))).toReal < ε
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP_le).trans_lt <| by
    rw [ENNReal.toReal_ofReal (half_pos hε₂_pos).le]; linarith [show ε₂ ≤
      ε / 2 from min_le_left _ _]

private def gluedInc (k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  gluedWienerProcess ((k : ℝ≥0) + 1) ω - gluedWienerProcess (k : ℝ≥0) ω

private lemma sum_range_gluedInc (m : ℕ) (ω : ℕ → C(unitInterval, ℝ)) :
    ∑ j ∈ Finset.range m, gluedInc j ω = gluedWienerProcess (m : ℝ≥0) ω := by
  simp only [gluedInc, ← Nat.cast_add_one]
  rw [Finset.sum_range_sub (fun k ↦ gluedWienerProcess (k : ℝ≥0) ω) m,
    Nat.cast_zero, gluedWienerProcess_zero, sub_zero]

private def blockSup (r : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  sSup ((fun u : ℝ ↦ |gluedWienerProcess ((r : ℝ≥0) + u.toNNReal) ω -
    gluedWienerProcess (r : ℝ≥0) ω|) '' Set.Icc 0 1)

private lemma ae_bound_blockSup :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ᶠ r : ℕ in atTop, blockSup r ω ≤ 6 * Real.log (r + 2 : ℝ) := by
  let A (r : ℕ) : Set (ℕ → C(unitInterval, ℝ)) := {ω | 6 * Real.log (r + 2 : ℝ) < blockSup r ω}
  have hmeas (r : ℕ) : stdWienerInfinitePi (A r) ≤
      ENNReal.ofReal (6 * Real.exp (1 / 2) / (r + 2 : ℝ) ^ 2) := by
    let Y : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun u ω ↦
      gluedWienerProcess ((r : ℝ≥0) + u.toNNReal) ω - gluedWienerProcess (r : ℝ≥0) ω
    have hind : HasIndepIncrements (fun u : ℝ≥0 ↦ Y u) stdWienerInfinitePi := fun n t ht ↦ by
      convert hasIndepIncrements_gluedWienerProcess n (fun i ↦ (r : ℝ≥0) + t i)
        (fun _ _ h ↦ add_le_add le_rfl (ht h)) using 1
      ext i ω; simp only [Y, Real.toNNReal_coe]; ring
    have hetem := measureReal_sSup_Icc_gt_three_mul_le_of_isCadlag (P := stdWienerInfinitePi)
      (X := Y) (T := 1) zero_le_one hind (fun _ _ ↦ ((measurable_gluedWienerProcess _).sub
        (measurable_gluedWienerProcess _)).aemeasurable) (fun ω ↦ by simp [Y])
      (fun ω ↦ Continuous.isCadlag <| by
        simpa only [Y, Real.toNNReal_coe, Pi.sub_def, Function.comp_def] using
          ((continuous_gluedWienerProcess ω).comp
            (by fun_prop : Continuous fun t : ℝ≥0 ↦ (r : ℝ≥0) + t)).sub continuous_const)
      (α := 2 * Real.log (r + 2 : ℝ))
      (mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])))
    rw [← MeasureTheory.ofReal_measureReal]; apply ENNReal.ofReal_le_ofReal
    rw [show A r = {ω | 3 * (2 * Real.log (r + 2 : ℝ)) <
        sSup ((fun t : ℝ ↦ ‖Y t ω‖) '' Set.Icc 0 1)} from by
      ext ω; simp only [A, blockSup, Y, Real.norm_eq_abs, Set.mem_ofPred_eq]; ring_nf]
    have hlaw (u : ℝ) : HasLaw (Y u) (gaussianReal 0 u.toNNReal) stdWienerInfinitePi := by
      simpa only [Y, Pi.sub_def, add_tsub_cancel_left] using
        hasLaw_sub_gluedWienerProcess (le_self_add : (r : ℝ≥0) ≤ (r : ℝ≥0) + u.toNNReal)
    refine hetem.trans ((mul_le_mul_of_nonneg_left (Real.iSup_le (fun u ↦ Real.iSup_le (fun hu ↦
      measureReal_abs_ge_two_log_le_of_gaussianReal (by rw [Real.coe_toNNReal u hu.1]; exact hu.2)
        (hlaw u) r) (by positivity)) (by positivity)) zero_le_three).trans_eq (by ring))
  filter_upwards [ae_eventually_not_mem_of_measure_le_div_sq A (6 * Real.exp (1 / 2))
    (by positivity) hmeas] with ω hω; filter_upwards [hω] with r hr using not_lt.mp hr

private lemma ae_tendsto_dist_donskerWalk_brownianScaled :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun k ↦ dist (donskerWalk k gluedInc ω) (brownianScaled k ω)) atTop (𝓝 0) := by
  filter_upwards [ae_bound_blockSup] with ω hω
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hω
  let M : ℝ := ∑ r ∈ Finset.range R₀, blockSup r ω
  have hb_nonneg (r : ℕ) : 0 ≤ blockSup r ω :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ hb_nonneg r
  have hbd_nn (k : ℕ) : 0 ≤ 2 * (M + 6 * Real.log (k + 2 : ℝ)) / Real.sqrt k := div_nonneg
    (mul_nonneg zero_le_two (add_nonneg hM_nn (mul_nonneg (by norm_num) (Real.log_nonneg (by
      linarith))))) (Real.sqrt_nonneg _)
  have hlog_div : Tendsto (fun k : ℕ ↦ 2 * (M + 6 * Real.log (k + 2 : ℝ)) / Real.sqrt k)
      atTop (𝓝 0) := by
    have hlog_sqrt : Tendsto (fun k : ℕ ↦ Real.log k / Real.sqrt k) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
        ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop
    have hinv_sqrt : Tendsto (fun k : ℕ ↦ (Real.sqrt k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun k : ℕ ↦ Real.log (k + 2 : ℝ) / Real.sqrt k) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun k ↦ div_nonneg (Real.log_nonneg (by linarith))
        (Real.sqrt_nonneg _)) ?_
        (by simpa [← div_eq_mul_inv] using (hinv_sqrt.const_mul (Real.log 2)).add hlog_sqrt)
      filter_upwards [Filter.Ici_mem_atTop 2] with k (hk : 2 ≤ k)
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
    rw [show (fun k : ℕ ↦ 2 * (M + 6 * Real.log (k + 2 : ℝ)) / Real.sqrt k) =
        fun k : ℕ ↦ 2 * M * (Real.sqrt k)⁻¹ + 12 * (Real.log (k + 2 : ℝ) / Real.sqrt k) from
      funext fun _ ↦ by rw [div_eq_mul_inv]; ring]
    simpa using (hinv_sqrt.const_mul (2 * M)).add (h1.const_mul 12)
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hlog_div
  filter_upwards [Filter.Ici_mem_atTop 1] with k (hk : 1 ≤ k)
  rw [ContinuousMap.dist_le (hbd_nn k)]; intro t
  rw [Real.dist_eq, donskerWalk_apply, smul_eq_mul, brownianScaled_apply, ← mul_sub,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_mul_inv,
    mul_comm (Real.sqrt k)⁻¹]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rcases eq_or_ne t 1 with rfl | ht1
  · rw [brokenLine_apply_one, sum_range_gluedInc, show (k : ℝ≥0) * unitInterval.toNNReal 1 = k by
      simp, sub_self, abs_zero]
    exact mul_nonneg zero_le_two (add_nonneg hM_nn (mul_nonneg (by norm_num) (Real.log_nonneg (by
      linarith))))
  · let r : ℕ := ⌊(k : ℝ) * (t : ℝ)⌋₊; let θ : ℝ := (k : ℝ) * (t : ℝ) - r
    have hθ_ge : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) t.2.1))
    have hθ_le : θ ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
    have hY_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        |gluedWienerProcess ((r : ℝ≥0) + u.toNNReal) ω - gluedWienerProcess (r : ℝ≥0) ω| ≤
          blockSup r ω :=
      le_csSup (isCompact_Icc.image (((continuous_gluedWienerProcess ω).comp
        (continuous_const.add continuous_real_toNNReal)).sub continuous_const).abs).bddAbove
        ⟨u, hu, rfl⟩
    have hkt : (k : ℝ≥0) * unitInterval.toNNReal t = (r : ℝ≥0) + θ.toNNReal := by
      apply NNReal.eq; push_cast
      rw [unitInterval.coe_toNNReal, Real.coe_toNNReal θ hθ_ge]; dsimp only [θ]; ring
    have hbl : (brokenLine k fun j ↦ gluedInc j ω) t = gluedWienerProcess (r : ℝ≥0) ω +
        θ * (gluedWienerProcess ((r : ℝ≥0) + (1 : ℝ).toNNReal) ω -
          gluedWienerProcess (r : ℝ≥0) ω) := by
      rw [brokenLine_apply, sum_range_gluedInc]; simp only [smul_eq_mul, gluedInc,
        Real.toNNReal_one]; rfl
    have hr_le : r ≤ k := ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg k) t.2.1)).mpr
      (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hk)
        (lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.mpr ht1)))).le
    have hr_bd : blockSup r ω ≤ M + 6 * Real.log (k + 2 : ℝ) := by
      by_cases hR : r < R₀
      · exact (Finset.single_le_sum (fun r' _ ↦ hb_nonneg r') (Finset.mem_range.mpr hR)).trans
          (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
      · exact (hR₀ r (not_lt.mp hR)).trans ((mul_le_mul_of_nonneg_left (Real.log_le_log (by
            positivity) (by exact_mod_cast (by omega : r + 2 ≤ k + 2))) (by norm_num)).trans
          (le_add_of_nonneg_left hM_nn))
    rw [hbl, hkt, show ∀ a b c : ℝ, a + θ * (b - a) - c = θ * (b - a) - (c - a) from
      fun _ _ _ ↦ by ring]
    have h1 : |θ * (gluedWienerProcess ((r : ℝ≥0) + (1 : ℝ).toNNReal) ω -
        gluedWienerProcess (r : ℝ≥0) ω)| ≤ blockSup r ω := by
      rw [abs_mul]; exact (mul_le_mul (by rwa [abs_of_nonneg hθ_ge]) (hY_le ⟨zero_le_one, le_rfl⟩)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_sub _ _).trans ((add_le_add h1 (hY_le ⟨hθ_ge, hθ_le⟩)).trans (by linarith))

private lemma ae_tendsto_gluedIncrements_empiricalProb :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (empiricalProb (fun k ↦ donskerWalk k gluedInc ω)) atTop (𝓝 stdWienerMeasure) := by
  filter_upwards [ae_tendsto_brownianScaled_empiricalProb,
    ae_tendsto_dist_donskerWalk_brownianScaled] with ω hprob hdist
  exact tendsto_empiricalProb_of_tendsto_of_dist_tendsto hprob (hdist.congr fun k ↦ dist_comm _ _)

end DonskerBrownianBridge

/-! ### 8. Lacey–Philipp ASWIP from `o(√n)` ASIP and Non-Vacuity Witness -/

section LaceyPhilippASWIP

private lemma sum_Icc_one_eq_sum_range (y : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, y k = ∑ k ∈ Finset.range n, y (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private def aswipEvent : Set (ℕ → ℝ) :=
  {x | Tendsto (empiricalProb fun k ↦ donskerWalk k (fun i _ ↦ x i) ()) atTop (𝓝 stdWienerMeasure)}

private lemma norm_donskerWalk_le {k : ℕ} (hk : 1 ≤ k) (z : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ m ≤ k, |∑ i ∈ Finset.range m, z i| ≤ B) :
    ‖donskerWalk k (fun i _ ↦ z i) ()‖ ≤ (Real.sqrt k)⁻¹ * B := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hB)]
  intro t; rw [Real.norm_eq_abs, donskerWalk_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rcases eq_or_ne t 1 with rfl | ht1
  · rw [brokenLine_apply_one]; exact hz k le_rfl
  · let r : ℕ := ⌊(k : ℝ) * (t : ℝ)⌋₊; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hr_lt : r < k := (Nat.floor_lt (mul_nonneg hk_pos.le t.2.1)).mpr
      (mul_lt_of_lt_one_right hk_pos (lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.mpr ht1)))
    have ht1_le : (r : ℝ) / k ≤ t :=
      (div_le_iff₀ hk_pos).mpr (by linarith [Nat.floor_le (mul_nonneg hk_pos.le t.2.1)])
    have ht2_le : (t : ℝ) ≤ (r + 1 : ℝ) / k :=
      (le_div_iff₀ hk_pos).mpr (by linarith [Nat.lt_floor_add_one ((k : ℝ) * (t : ℝ))])
    have hdiv := dist_brokenLine_le_max_on_subinterval hr_lt z 0 ht1_le ht2_le
    simp only [Real.dist_eq, sub_zero] at hdiv
    exact hdiv.trans (max_le (hz r hr_lt.le) (hz (r + 1) hr_lt))

private lemma continuous_donskerWalk_pi (k : ℕ) :
    Continuous (fun x : ℕ → ℝ ↦ donskerWalk k (fun i _ ↦ x i) ()) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (continuous_const : Continuous fun _ : ℕ → ℝ ↦ (0 : C(unitInterval, ℝ))).congr
      fun _ ↦ by ext t; simp
  · rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := ε / ((k : ℝ) * (Real.sqrt k)⁻¹ + 1); have hδ_pos : 0 < δ := by positivity
    refine Filter.mem_of_superset ((isOpen_biInter_finset fun j _ ↦ Metric.isOpen_ball.preimage
      (continuous_apply j)).mem_nhds (Set.mem_iInter₂.mpr fun j _ ↦ by simpa using hδ_pos :
        x₀ ∈ ⋂ j ∈ Finset.range k, (fun x : ℕ → ℝ ↦ x j) ⁻¹' Metric.ball (x₀ j) δ)) fun x hx ↦ ?_
    change dist (donskerWalk k (fun i _ ↦ x i) ()) (donskerWalk k (fun i _ ↦ x₀ i) ()) < ε
    rw [dist_eq_norm, (donskerWalk_sub k (fun i _ ↦ x i) (fun i _ ↦ x₀ i) ()).symm]
    have hx_lt : ∀ j ∈ Finset.range k, |x j - x₀ j| < δ := by
      intro j hj
      simpa [Real.dist_eq] using Set.mem_iInter₂.mp hx j hj
    refine (norm_donskerWalk_le (Nat.pos_of_ne_zero hk0) (fun i ↦ x i - x₀ i)
      (mul_nonneg (Nat.cast_nonneg k) hδ_pos.le) fun m hm ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ δ) fun j hj ↦ le_of_lt (hx_lt j
          (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hm)))).trans
          (by simpa [Finset.sum_const, Finset.card_range] using
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hδ_pos.le))).trans_lt ?_
    dsimp only [δ]; rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith [show (Real.sqrt k)⁻¹ * (k : ℝ) * ε = ε * ((k : ℝ) * (Real.sqrt k)⁻¹) from by ring]

private lemma measurableSet_aswipEvent : MeasurableSet aswipEvent := by
  let hLP := LevyProkhorov.probabilityMeasureHomeomorph (Ω := C(unitInterval, ℝ))
  let Ψ (n : ℕ) (x : ℕ → ℝ) := empiricalProb (fun k ↦ donskerWalk k (fun i _ ↦ x i) ()) n
  have hΨ_cont (n : ℕ) : Continuous (Ψ n) := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]; intro f
    rcases eq_or_ne n 0 with rfl | hn
    · rw [show (fun x : ℕ → ℝ ↦ ∫ γ, f γ ∂(Ψ 0 x : Measure C(unitInterval, ℝ))) = fun _ ↦ f 0
        from funext fun x ↦ by simp only [Ψ, coe_empiricalProb, empiricalProbMeasure_zero,
          integral_dirac]]; exact continuous_const
    · rw [show (fun x : ℕ → ℝ ↦ ∫ γ, f γ ∂(Ψ n x : Measure C(unitInterval, ℝ))) = fun x ↦
          (harmonicSum n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * f (donskerWalk k (fun i _ ↦ x i) ())
        from funext fun x ↦ integral_empiricalProb _ (Nat.pos_of_ne_zero hn) f.continuous]
      exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (f.continuous.comp (continuous_donskerWalk_pi k)))
  have heq : aswipEvent = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ∈ Set.Ici N,
      (fun x ↦ hLP (Ψ n x)) ⁻¹' Metric.ball (hLP stdWienerMeasure) (1 / (m + 1 : ℝ)) := by
    ext x; simp only [aswipEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Metric.mem_ball]
    have hiff : Tendsto (fun n ↦ Ψ n x) atTop (𝓝 stdWienerMeasure) ↔
        Tendsto (fun n ↦ hLP (Ψ n x)) atTop (𝓝 (hLP stdWienerMeasure)) :=
      ⟨fun h ↦ (hLP.continuous.tendsto _).comp h, fun h ↦ by
        simpa [Function.comp_def] using (hLP.symm.continuous.tendsto _).comp h⟩
    rw [hiff, Metric.tendsto_atTop]
    refine ⟨fun h m ↦ h (1 / (m + 1 : ℝ)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h m
    exact ⟨N, fun n hn ↦ (hN n hn).trans hm⟩
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter
    (Set.to_countable _) fun n _ ↦
      (Metric.isOpen_ball.preimage (hLP.continuous.comp (hΨ_cont n))).measurableSet

private lemma hasLaw_gluedInc (k : ℕ) : HasLaw (gluedInc k)
    (gaussianReal 0 1) stdWienerInfinitePi :=
  show HasLaw (gluedWienerProcess ((k : ℝ≥0) + 1) - gluedWienerProcess k)
      (gaussianReal 0 1) stdWienerInfinitePi from by
    simpa only [add_tsub_cancel_left] using
      hasLaw_sub_gluedWienerProcess (le_self_add : (k : ℝ≥0) ≤ (k : ℝ≥0) + 1)

private lemma iIndepFun_gluedInc : iIndepFun gluedInc stdWienerInfinitePi := by
  have hev := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)))
  rw [← stdWienerInfinitePi_def] at hev
  have hcomp := hev.comp (fun (_ : ℕ) (γ : C(unitInterval, ℝ)) ↦ γ 1 - γ 0)
    (fun _ ↦ (continuous_eval_const 1).measurable.sub (continuous_eval_const 0).measurable)
  rwa [show (fun k ↦ (fun γ : C(unitInterval, ℝ) ↦ γ 1 - γ 0) ∘ fun ω ↦ ω k) = gluedInc from
    funext fun k ↦ funext fun ω ↦ by simp only [gluedInc, Function.comp_apply, ← Nat.cast_add_one,
      gluedWienerProcess_natCast, Finset.sum_range_succ, add_sub_cancel_left]] at hcomp

private lemma map_gluedInc_eq_infinitePi :
    stdWienerInfinitePi.map (fun ω k ↦ gluedInc k ω) =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
  rw [iIndepFun_gluedInc.map_fun_eq_infinitePi_map (fun (k : ℕ) ↦ show Measurable (gluedInc k)
    from (measurable_gluedWienerProcess ((k : ℝ≥0) + 1)).sub (measurable_gluedWienerProcess k))]
  exact congr_arg Measure.infinitePi (funext fun k ↦ (hasLaw_gluedInc k).map_eq)

private lemma tendsto_donskerWalk_of_asip {x y : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ ↦ |∑ k ∈ Finset.range n, x k - ∑ k ∈ Finset.Icc 1 n, y k| /
      Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (donskerWalk k (fun i _ ↦ x i) ())
      (donskerWalk k (fun i _ ↦ y (i + 1)) ())) atTop (𝓝 0) := by
  let u (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, (x i - y (i + 1))
  have hu_eq (n : ℕ) : |u n| = |∑ k ∈ Finset.range n, x k - ∑ k ∈ Finset.Icc 1 n, y k| := by
    simp only [u, Finset.sum_sub_distrib, sum_Icc_one_eq_sum_range]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M', hM'⟩ := Metric.tendsto_atTop.mp h (ε / 2) (half_pos hε)
  let M : ℕ := max M' 1; let C : ℝ := ∑ m ∈ Finset.range M, |u m|
  obtain ⟨K', hK'⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) ((C + 1) / (ε / 2)))
  refine ⟨max M K', fun k hk ↦ ?_⟩
  have hkM : M ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hkM
  have hk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
  have hC_bd : C / Real.sqrt k < ε / 2 := by
    have := (div_le_iff₀ (half_pos hε)).mp (hK' k ((le_max_right _ _).trans hk))
    dsimp only [Function.comp_apply] at this; rw [div_lt_iff₀ hk_pos]; linarith
  have hu_le (m : ℕ) (hm : m ≤ k) :
      |∑ i ∈ Finset.range m, (x i - y (i + 1))| ≤ (ε / 2) * Real.sqrt k := by
    rw [← div_le_iff₀ hk_pos]; by_cases hmM : m < M
    · exact (div_le_div_of_nonneg_right (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hmM)) hk_pos.le).trans hC_bd.le
    · have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by
        have : 1 ≤ M := le_max_right _ _; have := not_lt.mp hmM; exact_mod_cast (by omega : 0 < m))
      have h1 := hM' m ((le_max_left _ _).trans (not_lt.mp hmM))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← hu_eq] at h1
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hm_pos
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm))).trans h1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm,
    ← donskerWalk_sub k (fun i _ ↦ x i) (fun i _ ↦ y (i + 1)) ()]
  refine (norm_donskerWalk_le hk1 (fun i ↦ x i - y (i + 1)) (mul_nonneg (half_pos hε).le hk_pos.le)
    hu_le).trans_lt ?_
  rw [mul_left_comm, inv_mul_cancel₀ hk_pos.ne', mul_one]; exact half_lt_self hε

/-- **Lacey–Philipp ASWIP from `o(√n)` ASIP** (Theorem 1 of Lacey–Philipp 1990): every strictly
stationary process `(W_k)` satisfying `SatisfiesASIP P W (fun n ↦ √n)` satisfies
`SatisfiesASWIP P W`. -/
theorem lacey_philipp_aswip_of_asip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    (hstat : ∀ k, IdentDistrib (fun ω j ↦ W (k + j) ω) (fun ω j ↦ W j ω) P P)
    (hasip : SatisfiesASIP P W (fun n ↦ Real.sqrt n)) : SatisfiesASWIP P W := by
  rcases hasip with ⟨Ω', _, P', _, W', Y, hW'_meas, hY_meas, hWW', hY_indep, hY_law, hrate⟩
  have hpi_aswip : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1), x ∈ aswipEvent := by
    rw [← map_gluedInc_eq_infinitePi]
    refine (ae_map_iff (measurable_pi_iff.mpr fun (k : ℕ) ↦ show Measurable (gluedInc k) from
      (measurable_gluedWienerProcess ((k : ℝ≥0) + 1)).sub
        (measurable_gluedWienerProcess (k : ℝ≥0))).aemeasurable
      measurableSet_aswipEvent).mpr (ae_tendsto_gluedIncrements_empiricalProb.mono fun ω hω ↦ ?_)
    simpa [aswipEvent, show (fun k ↦ donskerWalk k (fun i _ ↦ gluedInc i ω) ()) =
      fun k ↦ donskerWalk k gluedInc ω from funext fun k ↦ by ext t; simp [donskerWalk_apply]]
      using hω
  have hmap_Y : P'.map (fun ω' j ↦ Y (j + 1) ω') =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
    rw [((hY_indep.precomp Nat.succ_injective).map_fun_eq_infinitePi_map fun j ↦ hY_meas (j + 1))]
    exact congr_arg Measure.infinitePi (funext fun j ↦ hY_law (j + 1))
  have hY_aswip : ∀ᵐ ω' ∂P', (fun j ↦ Y (j + 1) ω') ∈ aswipEvent := (ae_map_iff
    (measurable_pi_iff.mpr fun j ↦ hY_meas (j + 1)).aemeasurable measurableSet_aswipEvent).mp
    (hmap_Y ▸ hpi_aswip)
  have hW'_aswip : ∀ᵐ ω' ∂P', (fun j ↦ W' j ω') ∈ aswipEvent := by
    filter_upwards [hY_aswip, hrate] with ω' hY' hrate'
    exact tendsto_empiricalProb_of_tendsto_of_dist_tendsto hY'
      ((tendsto_donskerWalk_of_asip hrate').congr fun k ↦ dist_comm _ _)
  have hW_shift : P.map (fun ω j ↦ W (j + 1) ω) = P'.map (fun ω' j ↦ W' j ω') := by
    rw [hWW']; convert (hstat 1).map_eq using 2; ext ω j; rw [add_comm]
  have hW_ev : ∀ᵐ ω ∂P, (fun j ↦ W (j + 1) ω) ∈ aswipEvent := (ae_map_iff
    (measurable_pi_iff.mpr fun j ↦ hW_meas (j + 1)).aemeasurable measurableSet_aswipEvent).mp
    (hW_shift ▸ (ae_map_iff (measurable_pi_iff.mpr hW'_meas).aemeasurable
      measurableSet_aswipEvent).mpr hW'_aswip)
  filter_upwards [hW_ev] with ω hω
  have hfin := tendsto_empiricalFinite_of_tendsto_empiricalProb hω
  rw [show (fun k ↦ donskerWalk k (fun i _ ↦ W (i + 1) ω) ()) =
      fun k ↦ donskerWalk k (fun i ω' ↦ W (i + 1) ω') ω from
    funext fun k ↦ by ext t; simp [donskerWalk_apply]] at hfin
  rwa [empiricalFinite_eq] at hfin

/-- **Non-vacuity witness**: the i.i.d. standard normal increments
`gluedWienerProcess (k + 1) ω - gluedWienerProcess k ω` on `stdWienerInfinitePi` satisfy
`SatisfiesASWIP`. -/
theorem exists_iid_gaussian_aswip_witness :
    SatisfiesASWIP stdWienerInfinitePi
      (fun (k : ℕ) ω ↦ gluedWienerProcess (k + 1) ω - gluedWienerProcess k ω) := by
  let W : ℕ → (ℕ → C(unitInterval, ℝ)) → ℝ := gluedInc
  have hW_meas (k : ℕ) : Measurable (W k) :=
    (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)
  have hmap (k : ℕ) : stdWienerInfinitePi.map (fun ω j ↦ W (k + j) ω) =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
    rw [((iIndepFun_gluedInc.precomp (add_right_injective k)).map_fun_eq_infinitePi_map
      fun j ↦ hW_meas (k + j))]
    exact congr_arg Measure.infinitePi (funext fun j ↦ (hasLaw_gluedInc (k + j)).map_eq)
  have hstat (k : ℕ) : IdentDistrib (fun ω j ↦ W (k + j) ω) (fun ω j ↦ W j ω)
      stdWienerInfinitePi stdWienerInfinitePi :=
    ⟨(measurable_pi_iff.mpr fun j ↦ hW_meas (k + j)).aemeasurable,
      (measurable_pi_iff.mpr hW_meas).aemeasurable,
      by rw [hmap k]; simpa only [zero_add] using (hmap 0).symm⟩
  let P' : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hW'_map : P'.map (fun x k ↦ x (k + 1)) = P' := by
    rw [((TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp
      Nat.succ_injective).map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply (k + 1))]
    exact congr_arg Measure.infinitePi (funext fun k ↦ Measure.infinitePi_map_eval _ (k + 1))
  exact lacey_philipp_aswip_of_asip hW_meas hstat
    ⟨ℕ → ℝ, inferInstance, P', inferInstance, (fun k x ↦ x (k + 1)), (fun k x ↦ x k),
      (fun k ↦ measurable_pi_apply _), (fun k ↦ measurable_pi_apply _),
      by dsimp only; rw [hW'_map]; exact map_gluedInc_eq_infinitePi.symm,
      TauCeti.Probability.iIndepFun_eval_infinitePi _, (fun k ↦ Measure.infinitePi_map_eval _ k),
      .of_forall fun x ↦ by
        simp_rw [sum_Icc_one_eq_sum_range, sub_self, abs_zero, zero_div]; exact tendsto_const_nhds⟩

end LaceyPhilippASWIP

end Papers.arxiv_2610_22073
