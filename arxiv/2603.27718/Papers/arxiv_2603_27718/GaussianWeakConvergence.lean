module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Gaussian Weak Convergence, Pólya Uniform CDF, Metric Slutsky, and Double-Limit Transfer

Paper-local weak-convergence bridge theorems on `Mathlib` and `TauCeti` for H. S. Battey and
N. Reid, *Induced replication and the assessment of models* (`arXiv:2603.27718v3`), under standard
Lean axioms: forward Gaussian Pólya uniform CDF convergence, varying-space metric Slutsky
perturbation, Studentized Gaussian scale-ratio convergence, and Billingsley $L^2$ double-limit
Gaussian convergence in distribution.
-/

public section

namespace Papers.arxiv_2603_27718

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Pólya Uniform CDF Convergence for Nondegenerate Gaussian Limits -/

/-- Forward Pólya uniform CDF convergence theorem for nondegenerate Gaussian limits: if `v ≠ 0`,
`HasLaw Z (gaussianReal m v) P'`, and `X i → Z` in distribution along `l`, then
`sSup (Set.range fun x ↦ |(P i).real {ω | X i ω ≤ x} - cdf (gaussianReal m v) x|) → 0`. -/
theorem tendsto_sSup_abs_cdf_gaussianReal_sub_of_tendstoInDistribution
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : HasLaw Z (gaussianReal m v) P') (hXZ : TendstoInDistribution X l Z P P') :
    Tendsto (fun i ↦ sSup (Set.range fun x : ℝ ↦
      |(P i).real {ω | X i ω ≤ x} - cdf (gaussianReal m v) x|)) l (𝓝 0) := by
  have _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have _ : NullSingletonClass (P'.map Z) := hZ.map_eq.symm ▸ inferInstance
  let G : ℝ → ℝ := cdf (gaussianReal m v); let F i x := cdf ((P i).map (X i)) x
  simp_rw [show ∀ i x, (P i).real {ω | X i ω ≤ x} = F i x from
    fun i x ↦ (Measure.cdf_map (P i) (X i) (hX i) x).symm]
  have hG_mono := monotone_cdf (gaussianReal m v)
  have hpt (x : ℝ) : Tendsto (fun i ↦ F i x) l (𝓝 (G x)) := by
    simpa only [F, G, hZ.map_eq] using hXZ.tendsto_cdf x
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal m v)).eventually (gt_mem_nhds hε4)).exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp <|
    (tendsto_cdf_atTop (gaussianReal m v)).eventually (lt_mem_nhds (by linarith : 1 - ε / 4 < 1))
  let b : ℝ := max (a + 1) b₀; have hab : a < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hGa : G a < ε / 4 := ha; have hb : 1 - ε / 4 < G b := hb₀ b (le_max_right _ _)
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc a b)
      (Measure.continuous_cdf_of_noAtoms (gaussianReal m v)).continuousOn) (ε / 4) hε4
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / r)
  have hN_cast : (0 : ℝ) < N := (div_pos (sub_pos.mpr hab) hr_pos).trans hN
  have hNr : (b - a) / (N : ℝ) < r :=
    (div_lt_iff₀ hN_cast).mpr (((div_lt_iff₀ hr_pos).mp hN).trans_eq (mul_comm _ _))
  let g : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / (N : ℝ)
  have hg_mem (k : Fin (N + 1)) : g k ∈ Set.Icc a b := by
    have hk : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have : 0 ≤ (k : ℝ) * (b - a) / N := by positivity
    have : (k : ℝ) * (b - a) / N ≤ b - a := (div_le_iff₀ hN_cast).mpr (by nlinarith)
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hg0 : g 0 = a := by simp [g]
  have hgN : g (Fin.last N) = b := by simp only [g, Fin.val_last]; field_simp [hN_cast.ne']; ring
  have hev : ∀ᶠ i in l, ∀ k : Fin (N + 1), |F i (g k) - G (g k)| < ε / 4 :=
    Filter.eventually_all.mpr fun k ↦ by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hpt (g k)) (ε / 4) hε4
  filter_upwards [hev] with i hi
  have hF_mono := monotone_cdf ((P i).map (X i))
  have hF_le (x : ℝ) : |F i x - G x| ≤ ε / 2 := by
    by_cases hxa : x ≤ a
    · have := abs_lt.mp (hg0 ▸ hi 0)
      exact abs_le.mpr ⟨by linarith [hG_mono hxa, cdf_nonneg ((P i).map (X i)) x],
        by linarith [hF_mono hxa, cdf_nonneg (gaussianReal m v) x]⟩
    · by_cases hbx : b ≤ x
      · have := abs_lt.mp (hgN ▸ hi (Fin.last N))
        exact abs_le.mpr ⟨by linarith [hF_mono hbx, cdf_le_one (gaussianReal m v) x],
          by linarith [hG_mono hbx, cdf_le_one ((P i).map (X i)) x]⟩
      · push Not at hxa hbx
        let t : ℝ := (x - a) * (N : ℝ) / (b - a); have ht_nn : 0 ≤ t := by dsimp [t]; positivity
        have hk_lt : ⌊t⌋₊ < N :=
          (Nat.floor_lt ht_nn).mpr ((div_lt_iff₀ (sub_pos.mpr hab)).mpr (by nlinarith))
        let k₀ : Fin (N + 1) := ⟨⌊t⌋₊, by omega⟩; let k₁ : Fin (N + 1) := ⟨⌊t⌋₊ + 1, by omega⟩
        have hgx0 : g k₀ ≤ x := by
          have := (le_div_iff₀ (sub_pos.mpr hab)).mp (Nat.floor_le ht_nn)
          have := (div_le_iff₀ hN_cast).mpr (by linarith : (⌊t⌋₊ : ℝ) * (b - a) ≤ (x - a) * N)
          dsimp [g, k₀]; linarith
        have hgx1 : x ≤ g k₁ := by
          have := (div_lt_iff₀ (sub_pos.mpr hab)).mp (Nat.lt_floor_add_one t)
          have := (le_div_iff₀ hN_cast).mpr
            (by linarith : (x - a) * N ≤ ((⌊t⌋₊ : ℝ) + 1) * (b - a))
          dsimp [g, k₁]; push_cast; linarith
        have hG_osc : G (g k₁) - G (g k₀) < ε / 4 := by
          have hstep : g k₁ - g k₀ = (b - a) / N := by dsimp [g, k₀, k₁]; push_cast; ring
          have hdist : dist (g k₁) (g k₀) < r := by
            rwa [Real.dist_eq, hstep, abs_of_pos (div_pos (sub_pos.mpr hab) hN_cast)]
          exact (le_abs_self _).trans_lt
            (Real.dist_eq (G (g k₁)) (G (g k₀)) ▸ hr (g k₁) (hg_mem k₁) (g k₀) (hg_mem k₀) hdist)
        have := abs_lt.mp (hi k₀); have := abs_lt.mp (hi k₁)
        exact abs_le.mpr ⟨by linarith [hF_mono hgx0, hG_mono hgx1],
          by linarith [hF_mono hgx1, hG_mono hgx0]⟩
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |F i x - G x|) :=
    ⟨ε / 2, by rintro _ ⟨x, rfl⟩; exact hF_le x⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup_of_le hbdd ⟨0, rfl⟩ (abs_nonneg _))]
  exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hF_le x)).trans_lt
    (half_lt_self hε)

/-! ### 2. Metric Slutsky Perturbation Across Varying Probability Spaces -/

/-- Metric Slutsky perturbation across varying probability spaces (`Measure.real` form): if
`X i → Z` in distribution along `l`, each `Y i` is `(P i)`-a.e. measurable, and
`(P i).real {ω | ε ≤ dist (Y i ω) (X i ω)} → 0` for all `ε > 0`, then `Y i → Z` in distribution. -/
theorem tendstoInDistribution_of_tendsto_measure_dist_ge
    {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [l.IsCountablyGenerated] (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hdist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z P P' := by
  by_cases hE : IsEmpty E
  · exact absurd (by rw [← measure_univ (μ := P'),
      Set.eq_empty_of_forall_notMem (s := (Set.univ : Set Ω')) fun ω' _ ↦ hE.false (Z ω'),
      measure_empty] : (1 : ℝ≥0∞) = 0) one_ne_zero
  · obtain ⟨x₀⟩ : Nonempty E := not_isEmpty_iff.mp hE
    have hX := hXZ.forall_aemeasurable
    refine ⟨hY, hXZ.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hF_cont := hF_lip.continuous
    rcases eq_zero_or_pos L with rfl | hL
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
        ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
      simp_rw [ProbabilityMeasure.coe_mk, funext hc, integral_const, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
      have hXZ_int := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto) F
        ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      rw [Metric.tendsto_nhds]; intro ε hε
      let δ : ℝ := ε / (2 * (L : ℝ)); have hδ_pos : 0 < δ := by positivity
      let S i : Set (Ω i) := {ω | dist (Y i ω) (X i ω) < δ}
      let T i : Set (Ω i) := {ω | δ ≤ dist (Y i ω) (X i ω)}
      have h_le (i : ι) : |∫ x, F x ∂((P i).map (Y i)) - ∫ x, F x ∂(P'.map Z)| ≤
          ε / 2 + M * (P i).real (T i) + |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)| := by
        refine (abs_sub_le _ (∫ x, F x ∂((P i).map (X i))) _).trans (add_le_add ?_ le_rfl)
        have h_int {W : Ω i → E} (hW : AEMeasurable W (P i)) : Integrable (fun ω ↦ F (W ω)) (P i) :=
          Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
            (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
              simp only [Real.norm_eq_abs]
              linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
                abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
        have h_diff := ((h_int (hY i)).sub (h_int (hX i))).norm
        have hS_meas : NullMeasurableSet (S i) (P i) := nullMeasurableSet_lt
          (continuous_dist.measurable.comp_aemeasurable ((hY i).prodMk (hX i))) aemeasurable_const
        rw [integral_map (hY i) hF_cont.aestronglyMeasurable,
          integral_map (hX i) hF_cont.aestronglyMeasurable,
          ← integral_sub (h_int (hY i)) (h_int (hX i)), ← Real.norm_eq_abs]
        calc ‖∫ ω, F (Y i ω) - F (X i ω) ∂(P i)‖ ≤ ∫ ω, |F (Y i ω) - F (X i ω)| ∂(P i) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun ω ↦ F (Y i ω) - F (X i ω))
          _ = (∫ ω in S i, |F (Y i ω) - F (X i ω)| ∂(P i)) +
                ∫ ω in T i, |F (Y i ω) - F (X i ω)| ∂(P i) := by
              rw [show T i = (S i)ᶜ by ext ω; simp [S, T, not_lt]]
              exact (integral_add_compl₀ hS_meas h_diff).symm
          _ ≤ (∫ _ in S i, (ε / 2) ∂(P i)) + ∫ _ in T i, M ∂(P i) := add_le_add
              (setIntegral_mono_on₀ h_diff.integrableOn integrableOn_const hS_meas fun ω hω ↦
                (Real.dist_eq (F (Y i ω)) (F (X i ω)) ▸ hF_lip.dist_le_mul (Y i ω) (X i ω)).trans
                  ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
                    (by dsimp [δ]; field_simp [hL_pos.ne'])))
              (setIntegral_mono h_diff.integrableOn integrableOn_const fun ω ↦ by
                simpa only [Real.dist_eq] using hF_bdd (Y i ω) (X i ω))
          _ = (ε / 2) * (P i).real (S i) + M * (P i).real (T i) := by
              simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
                Set.univ_inter, smul_eq_mul]; ring
          _ ≤ ε / 2 + M * (P i).real (T i) := by
              nlinarith [measureReal_le_one (μ := P i) (s := S i)]
      have h_rem : Tendsto (fun i ↦ M * (P i).real (T i) +
          |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)|) l (𝓝 0) := by
        simpa only [ProbabilityMeasure.coe_mk, Real.norm_eq_abs, add_zero, mul_zero] using
          ((hdist δ hδ_pos).const_mul M).add (tendsto_iff_norm_sub_tendsto_zero.mp hXZ_int)
      filter_upwards [h_rem.eventually (gt_mem_nhds (half_pos hε))] with i hi
      simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]; linarith [h_le i]

/-! ### 3. Studentized Gaussian Scale-Ratio Convergence -/

/-- Studentized Gaussian scale-ratio Slutsky theorem: if `X i → Z` in distribution along `l` with
`HasLaw Z (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) P'` (`0 < c`), `(P i).real {ω | ε ≤ |s i ω - c|}`
tends to `0` for `ε > 0`, and `HasLaw W (gaussianReal 0 1) P''`, then `X i / s i → W`. -/
theorem tendstoInDistribution_div_gaussianReal_std
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X s : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    {c : ℝ} (hc : 0 < c) (hXZ : TendstoInDistribution X l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) P')
    (hW : HasLaw W (gaussianReal 0 1) P'') (hs : ∀ i, AEMeasurable (s i) (P i))
    (hsc : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |s i ω - c|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ X i ω / s i ω) l W P P'' := by
  let ψ (y : ℝ) : ℝ := (max (c / 2) y)⁻¹
  have hψ_cont : Continuous ψ := (continuous_const.max continuous_id).inv₀ fun _ ↦
    (lt_of_lt_of_le (half_pos hc) (le_max_left _ _)).ne'
  have hψ_c : ψ c = c⁻¹ := by dsimp [ψ]; rw [max_eq_right (by linarith : c / 2 ≤ c)]
  have hψ_eq {y : ℝ} (hy : |y - c| < c / 2) : ψ y = y⁻¹ := by
    dsimp [ψ]; rw [max_eq_right (by linarith [(abs_lt.mp hy).1])]
  have hpair : TendstoInDistribution (fun i ω ↦ (X i ω, s i ω)) l (fun ω' ↦ (Z ω', c)) P P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge (X := fun i ω ↦ (X i ω, c))
      (hXZ.continuous_comp (g := fun x : ℝ ↦ (x, c)) (by fun_prop))
      (fun i ↦ (hXZ.forall_aemeasurable i).prodMk (hs i)) fun ε hε ↦ (hsc ε hε).congr fun i ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  have h_clamped : TendstoInDistribution (fun i ω ↦ X i ω * ψ (s i ω)) l
      (fun ω' ↦ Z ω' / c) P P' := by
    simpa only [Function.comp_def, hψ_c, div_eq_mul_inv] using hpair.continuous_comp
      (g := fun p : ℝ × ℝ ↦ p.1 * ψ p.2) (continuous_fst.mul (hψ_cont.comp continuous_snd))
  have hdiv : TendstoInDistribution (fun i ω ↦ X i ω / s i ω) l (fun ω' ↦ Z ω' / c) P P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge h_clamped
      (fun i ↦ (hXZ.forall_aemeasurable i).div (hs i)) fun ε hε ↦
        squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
          (hsc (c / 2) (half_pos hc))
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
    rw [hψ_eq hlt, ← div_eq_mul_inv, dist_self] at hω; exact not_le_of_gt hε hω
  have hZc_law : HasLaw (fun ω' ↦ Z ω' / c) (gaussianReal 0 1) P' :=
    congrArg₂ gaussianReal (zero_div c)
      (div_self (a := NNReal.mk (c ^ 2) (sq_nonneg c))
        (NNReal.coe_ne_zero.mp (sq_pos_of_pos hc).ne')) ▸ gaussianReal_div_const hZ c
  exact ⟨hdiv.forall_aemeasurable, hW.aemeasurable,
    (ProbabilityMeasure.toMeasure_injective (hZc_law.map_eq.trans hW.map_eq.symm) :
      (⟨P'.map (fun ω' ↦ Z ω' / c), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P''.map W, inferInstance⟩) ▸ hdiv.tendsto⟩

/-! ### 4. Billingsley $L^2$ Double-Limit Gaussian CLT via Lévy Continuity -/

private lemma norm_charFun_map_real_sub_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : MemLp (fun ω ↦ Y ω - X ω) 2 P) (t : ℝ) :
    ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤
      |t| * Real.sqrt (∫ ω, (Y ω - X ω) ^ 2 ∂P) := by
  let e (x : ℝ) : ℂ := Complex.exp (⟪x, t⟫ * Complex.I)
  have hcont : Continuous e := by dsimp only [e]; fun_prop
  have h_int {Z : Ω → ℝ} (hZ : AEMeasurable Z P) : Integrable (fun ω ↦ e (Z ω)) P :=
    Integrable.of_bound (hcont.measurable.comp_aemeasurable hZ).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  let g (ω : Ω) : ℝ := |Y ω - X ω|
  have hg_int : Integrable g P := by
    simpa only [g, Real.norm_eq_abs] using hXY.norm.integrable one_le_two
  have hg_sq : Integrable (fun ω ↦ g ω ^ 2) P := by
    simpa only [g, Real.norm_eq_abs] using hXY.norm.integrable_sq
  have hL1 : ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ |t| * ∫ ω, g ω ∂P := by
    rw [charFun_apply, charFun_apply, integral_map hY hcont.aestronglyMeasurable,
      integral_map hX hcont.aestronglyMeasurable, ← integral_sub (h_int hY) (h_int hX)]
    refine (norm_integral_le_of_norm_le (hg_int.const_mul |t|) (ae_of_all _ fun ω ↦ ?_)).trans_eq
      (integral_const_mul |t| _)
    have hexp : e (Y ω) - e (X ω) =
        e (X ω) * (Complex.exp (Complex.I * (⟪Y ω - X ω, t⟫ : ℝ)) - 1) := by
      dsimp only [e]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
      rw [inner_sub_left, Complex.ofReal_sub]; ring
    rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans <| by
      have := abs_real_inner_le_norm (Y ω - X ω) t; simp only [Real.norm_eq_abs] at this ⊢; linarith
  let μg : ℝ := ∫ ω, g ω ∂P
  have h_eq : ∫ ω, (g ω - μg) ^ 2 ∂P = ∫ ω, (Y ω - X ω) ^ 2 ∂P - μg ^ 2 := by
    rw [show (fun ω ↦ (g ω - μg) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * μg * g ω) + μg ^ 2 from by
        ext ω; ring,
      integral_add (f := fun ω ↦ g ω ^ 2 - 2 * μg * g ω) (g := fun _ ↦ μg ^ 2)
        (hg_sq.sub (hg_int.const_mul (2 * μg))) (integrable_const _),
      integral_sub hg_sq (hg_int.const_mul (2 * μg)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul,
      show (fun ω ↦ g ω ^ 2) = fun ω ↦ (Y ω - X ω) ^ 2 from by ext ω; simp [g]]
    change (∫ ω, (Y ω - X ω) ^ 2 ∂P - 2 * μg * μg) + μg ^ 2 = _; ring
  exact hL1.trans <| mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (by linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (g ω - μg)])) (abs_nonneg t)

/-- Billingsley $L^2$ double-limit Gaussian CLT: if `X J n → Z J ~ gaussianReal (m J) (v J)` along
`l_n`, `m J → m₀`, `v J → v₀` (`v₀ = 0` allowed), and `limsup_n ∫ (Y n - X J n)^2 → 0` along `l_J`,
then `Y n → Z₀ ~ gaussianReal m₀ v₀` in distribution along `l_n`. -/
theorem tendstoInDistribution_gaussianReal_of_integral_sq_approx {ι κ Ω' : Type*}
    {Ω : ι → Type*} {Ω_Z : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ J, MeasurableSpace (Ω_Z J)] [MeasurableSpace Ω']
    {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P_Z : (J : κ) → Measure (Ω_Z J)} [∀ J, IsProbabilityMeasure (P_Z J)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l_n : Filter ι} [l_n.IsCountablyGenerated] {l_J : Filter κ} [l_J.NeBot]
    {Y : (n : ι) → Ω n → ℝ} {X : κ → (n : ι) → Ω n → ℝ}
    {Z : (J : κ) → Ω_Z J → ℝ} {Z₀ : Ω' → ℝ} {m : κ → ℝ} {m₀ : ℝ} {v : κ → ℝ≥0} {v₀ : ℝ≥0}
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZJ : ∀ J, HasLaw (Z J) (gaussianReal (m J) (v J)) (P_Z J))
    (hZ₀ : HasLaw Z₀ (gaussianReal m₀ v₀) P') (hm : Tendsto m l_J (𝓝 m₀))
    (hv : Tendsto v l_J (𝓝 v₀))
    (hL2 : ∀ᶠ J in l_J, ∀ᶠ n in l_n, MemLp (fun ω ↦ Y n ω - X J n ω) 2 (P n))
    (hbdd : ∀ᶠ J in l_J, l_n.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ ω, (Y n ω - X J n ω) ^ 2 ∂(P n)))
    (h_lim : Tendsto (fun J ↦ limsup (fun n ↦ ∫ ω, (Y n ω - X J n ω) ^ 2 ∂(P n)) l_n)
      l_J (𝓝 0)) :
    TendstoInDistribution Y l_n Z₀ P P' := by
  rcases l_n.eq_or_neBot with rfl | _
  · exact ⟨hY, hZ₀.aemeasurable, tendsto_bot⟩
  · have hG_tend := (TauCeti.Probability.continuous_gaussianReal.tendsto (m₀, v₀)).comp
      (hm.prodMk_nhds hv)
    refine ⟨hY, hZ₀.aemeasurable, tendsto_iff_seq_tendsto.mpr fun u hu ↦
      ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_⟩
    let dcf J n := ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖
    let sq J n := ∫ ω, (Y n ω - X J n ω) ^ 2 ∂(P n)
    have h_cf_bdd (J : κ) : l_n.IsBoundedUnder (· ≤ ·) (dcf J) :=
      isBoundedUnder_of ⟨2, fun n ↦ by
        have := (Measure.isProbabilityMeasure_map_iff (hY n)).mpr inferInstance
        have := (Measure.isProbabilityMeasure_map_iff ((hXZ J).forall_aemeasurable n)).mpr
          inferInstance
        linarith [norm_sub_le (charFun ((P n).map (Y n)) t) (charFun ((P n).map (X J n)) t),
          norm_charFun_le_one (μ := (P n).map (Y n)) t,
          norm_charFun_le_one (μ := (P n).map (X J n)) t]⟩
    have h_le_ev : ∀ᶠ J in l_J,
        0 ≤ limsup (dcf J) l_n ∧ limsup (dcf J) l_n ≤ |t| * Real.sqrt (limsup (sq J) l_n) := by
      filter_upwards [hL2, hbdd] with J hJ_L2 hJ_bdd
      refine ⟨le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _)
        (h_cf_bdd J), ?_⟩
      let a : ℝ := limsup (sq J) l_n
      have h_add : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝 a) := by
        simpa only [id_eq, add_zero] using (tendsto_const_nhds (x := a)).add
          (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
      refine ge_of_tendsto (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto a).comp h_add))
        (eventually_nhdsWithin_of_forall fun ε hε ↦ limsup_le_of_le
          (isCoboundedUnder_le_of_le l_n fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hJ_L2, eventually_lt_of_limsup_lt (lt_add_of_pos_right a hε) hJ_bdd]
        with n hn_L2 hn_sq
      exact (norm_charFun_map_real_sub_le_sqrt_integral_sq ((hXZ J).forall_aemeasurable n) (hY n)
        hn_L2 t).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_sq.le) (abs_nonneg t))
    have h_approx : Tendsto (fun J ↦ limsup (dcf J) l_n) l_J (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
          (tendsto_const_nhds (x := |t|)).mul ((Real.continuous_sqrt.tendsto 0).comp h_lim))
        (h_le_ev.mono fun _ h ↦ h.1) (h_le_ev.mono fun _ h ↦ h.2)
    have h_cf_t :
        Tendsto (fun n ↦ charFun ((P n).map (Y n)) t) l_n (𝓝 (charFun (P'.map Z₀) t)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hG_cf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hG_tend
        (BoundedContinuousFunction.innerProbChar t)
      have hJ_z : ∀ᶠ J in l_J,
          ‖charFun ((P_Z J).map (Z J)) t - charFun (P'.map Z₀) t‖ < ε / 3 := by
        simp_rw [fun J ↦ (hZJ J).map_eq, hZ₀.map_eq]
        simpa only [Function.comp_apply, dist_eq_norm, Measure.coe_toProbabilityMeasure,
          ← charFun_eq_integral_innerProbChar] using
          Metric.tendsto_nhds.mp hG_cf (ε / 3) (by positivity)
      obtain ⟨J, hJ_ap, hJ_zz⟩ :=
        ((h_approx.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and hJ_z).exists
      have hX_cf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
        (hXZ J).tendsto (BoundedContinuousFunction.innerProbChar t)
      have hn_xz : ∀ᶠ n in l_n,
          ‖charFun ((P n).map (X J n)) t - charFun ((P_Z J).map (Z J)) t‖ < ε / 3 := by
        simpa only [dist_eq_norm, ProbabilityMeasure.coe_mk, ← charFun_eq_integral_innerProbChar]
          using Metric.tendsto_nhds.mp hX_cf (ε / 3) (by positivity)
      filter_upwards [eventually_lt_of_limsup_lt hJ_ap (h_cf_bdd J), hn_xz] with n h1 h2
      rw [dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub (charFun ((P n).map (Y n)) t)
          (charFun ((P n).map (X J n)) t) (charFun (P'.map Z₀) t),
        norm_sub_le_norm_sub_add_norm_sub (charFun ((P n).map (X J n)) t)
          (charFun ((P_Z J).map (Z J)) t) (charFun (P'.map Z₀) t)]
    exact (h_cf_t.comp hu).congr fun _ ↦ rfl

end Papers.arxiv_2603_27718
