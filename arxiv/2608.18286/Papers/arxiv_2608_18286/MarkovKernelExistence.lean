module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.DyadicKernelApprox

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Existence of `(d - 1)`-Markov Kernels and Complete Dependence

This module proves the existence of regular conditional CDF kernels (`IsCopulaMarkovKernel`) for
every copula in the linkage family $\hat{\mathcal{C}}_{m+1}$ via weak-$*$ compactness in
$L^2(\lambda_m)^*$, defines the canonical selector `copulaMarkovKernel`, establishes functional
realization `isCopulaMarkovKernel_of_ae_eq_fun`, and defines complete dependence
`IsCompletelyDependent` from Section 2 of Kokol Bukovšek, Stopar, and Trutschnig
(`arXiv:2608.18286`).

## Main declarations

* `Papers.arxiv_2608_18286.exists_monotone_rat_densities`: rational-slice monotone conditional
  densities for any linkage copula.
* `Papers.arxiv_2608_18286.exists_isCopulaMarkovKernel`: existence of a `(d - 1)`-Markov kernel
  for every copula in $\hat{\mathcal{C}}_{m+1}$.
* `Papers.arxiv_2608_18286.copulaMarkovKernel`,
  `Papers.arxiv_2608_18286.isCopulaMarkovKernel_copulaMarkovKernel`: canonical `(d - 1)`-Markov
  kernel selector.
* `Papers.arxiv_2608_18286.isCopulaMarkovKernel_of_ae_eq_fun`: functional realization of Markov
  kernels when $Y = g(\mathbf{X})$ almost surely.
* `Papers.arxiv_2608_18286.IsCompletelyDependent`,
  `Papers.arxiv_2608_18286.IsCompletelyDependent.isLinkageCopula`: complete dependence on the
  first `m` coordinates.

## Source correspondence

* Section 2 (`\label{sec:2}`, `manuscript.tex`): existence of
  $(d - 1)$-Markov kernels $K_A$ (`\cite{Kallenberg}`) and complete dependence (`\cite{GJT}`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2608_18286

/-! ### 1. Existence of Rational Conditional Densities and `(d - 1)`-Markov Kernels -/

private lemma mapClusterPt_real_eq_of_eventually_eq {a c : ℝ} {u : ℕ → ℝ}
    (hcl : MapClusterPt a atTop u) (hev : ∀ᶠ n in atTop, u n = c) : a = c := by
  by_contra hne
  have hnhds : ({c}ᶜ : Set ℝ) ∈ 𝓝 a := isOpen_compl_singleton.mem_nhds hne
  have hfreq : ∃ᶠ n in atTop, u n ∈ ({c}ᶜ : Set ℝ) :=
    (mapClusterPt_iff_frequently.mp hcl) _ hnhds
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
  exact hn1 hn2

private lemma mapClusterPt_real_nonneg {a : ℝ} {u : ℕ → ℝ}
    (hcl : MapClusterPt a atTop u) (hnonneg : ∀ n, 0 ≤ u n) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.mp hcl _ (Iio_mem_nhds hlt)).exists
  linarith [hnonneg n, mem_Iio.mp hn]

private lemma mapClusterPt_real_le {a M : ℝ} {u : ℕ → ℝ}
    (hcl : MapClusterPt a atTop u) (hle : ∀ n, u n ≤ M) : a ≤ M := by
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.mp hcl _ (Ioi_mem_nhds hgt)).exists
  linarith [hle n, mem_Ioi.mp hn]

private lemma ae_nonneg_of_setIntegral_nonneg {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f (unitCubeMeasure m))
    (hnonneg : ∀ (E : Set (Fin m → ℝ)), MeasurableSet E →
      0 ≤ ∫ z in E, f z ∂(unitCubeMeasure m)) :
    ∀ᵐ z ∂(unitCubeMeasure m), 0 ≤ f z := by
  by_contra hnot
  rw [ae_iff] at hnot
  let E := {z : Fin m → ℝ | ¬ 0 ≤ f z}
  have hE : MeasurableSet E := (measurableSet_le measurable_const hf_meas).compl
  have hge0 := hnonneg E hE
  have hpos : 0 < ∫ z in E, (-f) z ∂(unitCubeMeasure m) := by
    have hae_nonneg : ∀ᵐ z ∂(unitCubeMeasure m).restrict E, 0 ≤ (-f) z := by
      rw [ae_restrict_iff' hE]
      filter_upwards with z hz
      simp only [E, Set.mem_ofPred_eq, not_le] at hz
      simp only [Pi.neg_apply, Left.nonneg_neg_iff]
      exact hz.le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hae_nonneg hf_int.neg.integrableOn]
    have hsub : {a | ¬ 0 ≤ f a} ⊆ Function.support (-f) ∩ E := fun z hz ↦ by
      refine ⟨?_, hz⟩
      simp only [Set.mem_ofPred_eq, not_le] at hz
      simp only [Function.mem_support, Pi.neg_apply, neg_ne_zero]
      linarith
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hnot) (measure_mono hsub)
  have hint_neg :
      (∫ z in E, (-f) z ∂(unitCubeMeasure m)) = -(∫ z in E, f z ∂(unitCubeMeasure m)) :=
    integral_neg f
  linarith

/-- Weak-$*$ compactness construction of rational-slice conditional densities
`ρ : ℚ → (Fin m → ℝ) → ℝ` for any copula `C` in the linkage family $\hat{\mathcal{C}}_{m+1}$. -/
theorem exists_monotone_rat_densities {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : IsLinkageCopula C) :
    ∃ ρ : ℚ → (Fin m → ℝ) → ℝ,
      (∀ q, Measurable (ρ q)) ∧
      (∀ q x, ρ q x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (q : ℚ) (hq : (q : ℝ) ∈ Set.Icc 0 1) (u : Fin m → unitInterval),
        (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)), ρ q x ∂(unitCubeMeasure m)) =
          C (Fin.snoc u ⟨q, hq⟩)) ∧
      (∀ q₁ q₂ : ℚ, q₁ ≤ q₂ → ∀ᵐ x ∂(unitCubeMeasure m), ρ q₁ x ≤ ρ q₂ x) := by
  let μ := unitCubeMeasure m
  let H := Lp ℝ 2 μ
  let qToUnit (q : ℚ) : unitInterval := Set.projIcc 0 1 zero_le_one (q : ℝ)
  have hf_memLp (q : ℚ) (n : ℕ) : MemLp (approxDensity C (qToUnit q) n) 2 μ :=
    MemLp.of_bound (measurable_approxDensity C (qToUnit q) n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (approxDensity_bounds hC (qToUnit q) n x).1]
        exact (approxDensity_bounds hC (qToUnit q) n x).2)
  let xLp (q : ℚ) (n : ℕ) : H := (hf_memLp q n).toLp (approxDensity C (qToUnit q) n)
  let ψ (q : ℚ) (n : ℕ) : WeakDual ℝ H :=
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H (xLp q n))
  let B_ball : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1
  have hψ_mem (q : ℚ) (n : ℕ) : ψ q n ∈ B_ball := by
    simp only [B_ball, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ψ,
      LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    rw [Lp.norm_toLp]
    have hae_bd : ∀ᵐ x ∂μ, ‖approxDensity C (qToUnit q) n x‖ ≤ 1 := by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (approxDensity_bounds hC (qToUnit q) n x).1]
      exact (approxDensity_bounds hC (qToUnit q) n x).2
    have hel : eLpNorm (approxDensity C (qToUnit q) n) 2 μ ≤ 1 := by
      refine (eLpNorm_le_of_ae_bound
        (measurable_approxDensity C (qToUnit q) n).aestronglyMeasurable hae_bd).trans ?_
      simp
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hel)
  let K_prod : Set (ℚ → WeakDual ℝ H) := Set.pi Set.univ (fun _ : ℚ ↦ B_ball)
  have hK_compact : IsCompact K_prod :=
    isCompact_univ_pi fun _ ↦ WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 1
  let Ψ : ℕ → (ℚ → WeakDual ℝ H) := fun n q ↦ ψ q n
  have hΨ_mem : Filter.map Ψ atTop ≤ 𝓟 K_prod :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
      (Filter.Eventually.of_forall fun n q _ ↦ hψ_mem q n))
  obtain ⟨Y', _, hY'_cl⟩ := hK_compact.exists_clusterPt hΨ_mem
  let gLp (q : ℚ) : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual (Y' q))
  have hcl_set (q : ℚ) (E : Set (Fin m → ℝ)) (hE : MeasurableSet E) :
      MapClusterPt (∫ z in E, (gLp q : (Fin m → ℝ) → ℝ) z ∂μ) atTop
        (fun n ↦ ∫ z in E, approxDensity C (qToUnit q) n z ∂μ) := by
    let ind : H := indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ)
    let Φ : (ℚ → WeakDual ℝ H) → ℝ := fun Z ↦ (Z q) ind
    have hΦ_cont : Continuous Φ :=
      (WeakBilin.eval_continuous (topDualPairing ℝ H) ind).comp (continuous_apply q)
    have hcl_Φ : MapClusterPt (Φ Y') atTop (Φ ∘ Ψ) :=
      hΦ_cont.continuousAt.mapClusterPt hY'_cl
    have hΦ_Y : Φ Y' = ∫ z in E, (gLp q : (Fin m → ℝ) → ℝ) z ∂μ := by
      have h1 : Φ Y' = inner ℝ (gLp q) ind := by simp [Φ, gLp]
      rw [h1, real_inner_comm, L2.inner_indicatorConstLp_one]
    have hΦ_Ψ : (Φ ∘ Ψ) = fun n ↦ ∫ z in E, approxDensity C (qToUnit q) n z ∂μ := by
      ext n
      have h1 : (Φ ∘ Ψ) n = inner ℝ (xLp q n) ind := rfl
      rw [h1, real_inner_comm, L2.inner_indicatorConstLp_one]
      refine setIntegral_congr_ae hE ?_
      filter_upwards [(hf_memLp q n).coeFn_toLp] with z hz _
      exact hz
    rwa [hΦ_Y, hΦ_Ψ] at hcl_Φ
  let ρ : ℚ → (Fin m → ℝ) → ℝ :=
    fun q z ↦ max 0 (min ((gLp q : (Fin m → ℝ) → ℝ) z) 1)
  have hρ_meas (q : ℚ) : Measurable (ρ q) :=
    measurable_const.max ((Lp.stronglyMeasurable (gLp q)).measurable.min measurable_const)
  have hρ_bounds (q : ℚ) (z : Fin m → ℝ) : ρ q z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_right _ 1)⟩
  have hρ_ae_gLp (q : ℚ) : ρ q =ᵐ[μ] (gLp q : (Fin m → ℝ) → ℝ) := by
    have hg_meas : Measurable (gLp q : (Fin m → ℝ) → ℝ) :=
      (Lp.stronglyMeasurable (gLp q)).measurable
    have hg_int : Integrable (gLp q : (Fin m → ℝ) → ℝ) μ :=
      (Lp.memLp (gLp q)).integrable (by norm_num)
    have hg_nonneg : ∀ᵐ z ∂μ, 0 ≤ (gLp q : (Fin m → ℝ) → ℝ) z :=
      ae_nonneg_of_setIntegral_nonneg hg_meas hg_int fun E hE ↦
        mapClusterPt_real_nonneg (hcl_set q E hE) fun n ↦
          setIntegral_nonneg hE fun z _ ↦ (approxDensity_bounds hC (qToUnit q) n z).1
    have hg_le_one : ∀ᵐ z ∂μ, (gLp q : (Fin m → ℝ) → ℝ) z ≤ 1 := by
      have h1 : ∀ᵐ z ∂μ, 0 ≤ (fun w : Fin m → ℝ ↦ 1 - (gLp q : (Fin m → ℝ) → ℝ) w) z := by
        refine ae_nonneg_of_setIntegral_nonneg (measurable_const.sub hg_meas)
          ((integrable_const 1).sub hg_int) fun E hE ↦ ?_
        have hle_meas : ∫ z in E, (gLp q : (Fin m → ℝ) → ℝ) z ∂μ ≤ μ.real E :=
          mapClusterPt_real_le (hcl_set q E hE) fun n ↦ by
            calc ∫ z in E, approxDensity C (qToUnit q) n z ∂μ
                ≤ ∫ _ in E, (1 : ℝ) ∂μ :=
                  setIntegral_mono_on ((hf_memLp q n).integrable (by norm_num)).integrableOn
                    (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ E)) hE
                    fun z _ ↦ (approxDensity_bounds hC (qToUnit q) n z).2
              _ = μ.real E := by simp
        rw [integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ E))
          hg_int.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
        linarith
      filter_upwards [h1] with z hz
      linarith
    filter_upwards [hg_nonneg, hg_le_one] with z hz0 hz1
    simp [ρ, min_eq_left hz1, max_eq_right hz0]
  refine ⟨ρ, hρ_meas, hρ_bounds, fun q hq u ↦ ?_, fun q₁ q₂ hq12 ↦ ?_⟩
  · have hq_eq : qToUnit q = ⟨q, hq⟩ := by
      ext; simp [qToUnit, Set.coe_projIcc, min_eq_right hq.2, max_eq_right hq.1]
    by_cases hzero_coord : ∃ i : Fin m, u i = 0
    · obtain ⟨i₀, hi₀⟩ := hzero_coord
      have hnull : μ (Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))) = 0 := by
        have hsub : Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)) ⊆
            (fun z : Fin m → ℝ ↦ z i₀) ⁻¹' Set.Iic 0 := by
          intro z hz
          have hzi := hz i₀ trivial
          simpa [hi₀] using hzi
        refine measure_mono_null hsub ?_
        rw [← Measure.map_apply (measurable_pi_apply i₀) measurableSet_Iic,
          map_eval_unitCubeMeasure m i₀, unitUniformMeasure_def,
          Measure.restrict_apply measurableSet_Iic]
        have hinter : Set.Iic (0 : ℝ) ∩ Set.Icc 0 1 = {0} := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge, h ▸ zero_le_one⟩⟩
        rw [hinter, measure_singleton]
      rw [setIntegral_measure_zero _ hnull,
        C.map_eq_zero_of_apply_eq_zero (i := i₀.castSucc) (by simp [hi₀])]
    · push Not at hzero_coord
      let r_approx (k : ℕ) (i : Fin m) : ℕ :=
        min (2 ^ k) (Nat.floor ((u i : ℝ) * (2 : ℝ) ^ k) + 1)
      have hr1 (k : ℕ) (i : Fin m) : 1 ≤ r_approx k i :=
        le_min Nat.one_le_two_pow (Nat.succ_le_succ (Nat.zero_le _))
      have hr2 (k : ℕ) (i : Fin m) : r_approx k i ≤ 2 ^ k := min_le_left _ _
      let u_approx (k : ℕ) : Fin m → unitInterval :=
        fun i ↦ dyadicGridPt k (r_approx k i) (hr2 k i)
      have hu_ge (k : ℕ) (i : Fin m) : u i ≤ u_approx k i := by
        change (u i : ℝ) ≤ (dyadicGridPt k (r_approx k i) (hr2 k i) : ℝ)
        rw [coe_dyadicGridPt]
        dsimp only [r_approx]
        rcases le_or_gt (2 ^ k) (Nat.floor ((u i : ℝ) * (2 : ℝ) ^ k) + 1) with hmin | hmin
        · rw [min_eq_left hmin]; push_cast; rw [div_self (by positivity)]; exact (u i).2.2
        · rw [min_eq_right hmin.le]; push_cast; rw [le_div_iff₀ (by positivity)]
          exact (Nat.lt_floor_add_one _).le
      have hu_le_add (k : ℕ) (i : Fin m) :
          (u_approx k i : ℝ) ≤ (u i : ℝ) + (1 / (2 : ℝ)) ^ k := by
        change (dyadicGridPt k (r_approx k i) (hr2 k i) : ℝ) ≤ (u i : ℝ) + (1 / (2 : ℝ)) ^ k
        rw [coe_dyadicGridPt]
        dsimp only [r_approx]
        have hmin : ((min (2 ^ k) (Nat.floor ((u i : ℝ) * (2 : ℝ) ^ k) + 1) : ℕ) : ℝ) ≤
            (Nat.floor ((u i : ℝ) * (2 : ℝ) ^ k) + 1 : ℕ) := by exact_mod_cast min_le_right _ _
        calc ((min (2 ^ k) (Nat.floor ((u i : ℝ) * (2 : ℝ) ^ k) + 1) : ℕ) : ℝ) / (2 ^ k : ℝ)
            ≤ ((Nat.floor ((u i : ℝ) * (2 : ℝ) ^ k) + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := by gcongr
          _ ≤ ((u i : ℝ) * (2 ^ k : ℝ) + 1) / (2 ^ k : ℝ) := by
              push_cast; gcongr; exact Nat.floor_le (mul_nonneg (u i).2.1 (by positivity))
          _ = (u i : ℝ) + (1 / (2 : ℝ)) ^ k := by
              simp [add_div, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0), one_div,
                inv_pow]
      have hu_tendsto : Tendsto u_approx atTop (𝓝 u) := by
        rw [tendsto_pi_nhds]
        intro i
        rw [tendsto_subtype_rng]
        have hlim_hi :
            Tendsto (fun k : ℕ ↦ (u i : ℝ) + (1 / (2 : ℝ)) ^ k) atTop (𝓝 (u i : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (u i : ℝ))).add
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / (2 : ℝ)) < 1))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (u i : ℝ)))
          hlim_hi (fun k ↦ hu_ge k i) (fun k ↦ hu_le_add k i)
      have hdyadic_int (k : ℕ) :
          (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u_approx k i : ℝ)), ρ q x ∂μ) =
            C (Fin.snoc (u_approx k) ⟨q, hq⟩) := by
        rw [setIntegral_congr_ae (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)
          ((hρ_ae_gLp q).mono fun z hz _ ↦ hz), ← hq_eq]
        refine mapClusterPt_real_eq_of_eventually_eq
          (hcl_set q (Set.pi Set.univ (fun i ↦ Set.Iic (u_approx k i : ℝ)))
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)) ?_
        filter_upwards [eventually_ge_atTop k] with n hn
        exact setIntegral_approxDensity_dyadic hC (qToUnit q) hn (r_approx k) (hr1 k) (hr2 k)
      have hlim_lhs : Tendsto
          (fun k ↦ ∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u_approx k i : ℝ)), ρ q x ∂μ)
          atTop (𝓝 (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)), ρ q x ∂μ)) := by
        have hrewrite (k : ℕ) :
            (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u_approx k i : ℝ)), ρ q x ∂μ) =
              ∫ x, (Set.pi Set.univ (fun i ↦ Set.Iic (u_approx k i : ℝ))).indicator (ρ q) x ∂μ :=
          (integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)).symm
        simp_rw [hrewrite]
        rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ ((hρ_meas q).indicator
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)).aestronglyMeasurable)
          (integrable_const 1)
          (fun k ↦ Filter.Eventually.of_forall fun z ↦ by
            by_cases hmem : z ∈ Set.pi Set.univ (fun i ↦ Set.Iic (u_approx k i : ℝ))
            · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs,
                abs_of_nonneg (hρ_bounds q z).1]
              exact (hρ_bounds q z).2
            · rw [Set.indicator_of_notMem hmem, norm_zero]
              exact zero_le_one)
          (Filter.Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))
        · have hconst : (fun k ↦
              (Set.pi Set.univ (fun i ↦ Set.Iic (u_approx k i : ℝ))).indicator (ρ q) z) =
              fun _ ↦ ρ q z := by
            ext k
            rw [Set.indicator_of_mem]
            intro i _
            exact (hz i trivial).trans (hu_ge k i)
          rw [hconst, Set.indicator_of_mem hz]
          exact tendsto_const_nhds
        · simp only [Set.mem_univ_pi, Set.mem_Iic, not_forall, not_le] at hz
          obtain ⟨i₀, hi₀⟩ := hz
          have hev : ∀ᶠ k in atTop, (u_approx k i₀ : ℝ) < z i₀ :=
            (tendsto_subtype_rng.mp ((tendsto_pi_nhds.mp hu_tendsto) i₀)).eventually
              (gt_mem_nhds hi₀)
          have hnot_mem : z ∉ Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)) := by
            intro hmem
            have hzi₀ := hmem i₀ trivial
            simp only [Set.mem_Iic] at hzi₀
            linarith
          rw [Set.indicator_of_notMem hnot_mem]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          rw [Set.indicator_of_notMem]
          intro hmem
          have hzi₀ := hmem i₀ trivial
          simp only [Set.mem_Iic] at hzi₀
          linarith
      have hlim_rhs : Tendsto (fun k ↦ C (Fin.snoc (u_approx k) ⟨q, hq⟩)) atTop
          (𝓝 (C (Fin.snoc u ⟨q, hq⟩))) := by
        have hsnoc_cont : Continuous (fun w : Fin m → unitInterval ↦ C (Fin.snoc w ⟨q, hq⟩)) := by
          refine C.continuous.comp (continuous_pi fun l ↦ ?_)
          refine Fin.lastCases ?_ ?_ l
          · simpa using continuous_const
          · intro i; simpa using continuous_apply i
        exact hsnoc_cont.continuousAt.tendsto.comp hu_tendsto
      simp_rw [hdyadic_int] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
  · have hv12 : qToUnit q₁ ≤ qToUnit q₂ :=
      Set.monotone_projIcc zero_le_one (by exact_mod_cast hq12)
    have hint_ρ (q : ℚ) : Integrable (ρ q) μ :=
      Integrable.of_bound (hρ_meas q).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ_bounds q z).1]; exact (hρ_bounds q z).2)
    have hdiff_set (E : Set (Fin m → ℝ)) (hE : MeasurableSet E) :
        0 ≤ ∫ z in E, (ρ q₂ z - ρ q₁ z) ∂μ := by
      have hg_int (q : ℚ) : Integrable (gLp q : (Fin m → ℝ) → ℝ) μ :=
        (Lp.memLp (gLp q)).integrable (by norm_num)
      rw [integral_sub (hint_ρ q₂).integrableOn (hint_ρ q₁).integrableOn,
        setIntegral_congr_ae hE ((hρ_ae_gLp q₂).mono fun z hz _ ↦ hz),
        setIntegral_congr_ae hE ((hρ_ae_gLp q₁).mono fun z hz _ ↦ hz),
        ← integral_sub (hg_int q₂).integrableOn (hg_int q₁).integrableOn]
      let ind : H := indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ)
      let Φ : (ℚ → WeakDual ℝ H) → ℝ := fun Z ↦ (Z q₂) ind - (Z q₁) ind
      have hΦ_cont : Continuous Φ :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ H) ind).comp (continuous_apply q₂)).sub
          ((WeakBilin.eval_continuous (topDualPairing ℝ H) ind).comp (continuous_apply q₁))
      have hcl_Φ : MapClusterPt (Φ Y') atTop (Φ ∘ Ψ) :=
        hΦ_cont.continuousAt.mapClusterPt hY'_cl
      have hΦ_Y : Φ Y' = ∫ z in E, ((gLp q₂ : (Fin m → ℝ) → ℝ) z -
          (gLp q₁ : (Fin m → ℝ) → ℝ) z) ∂μ := by
        have h1 : Φ Y' = inner ℝ (gLp q₂) ind - inner ℝ (gLp q₁) ind := by simp [Φ, gLp]
        rw [h1, real_inner_comm, L2.inner_indicatorConstLp_one,
          real_inner_comm, L2.inner_indicatorConstLp_one,
          ← integral_sub (hg_int q₂).integrableOn (hg_int q₁).integrableOn]
      have hΦ_Ψ : (Φ ∘ Ψ) = fun n ↦
          ∫ z in E, (approxDensity C (qToUnit q₂) n z - approxDensity C (qToUnit q₁) n z) ∂μ := by
        ext n
        have h1 : (Φ ∘ Ψ) n = inner ℝ (xLp q₂ n) ind - inner ℝ (xLp q₁ n) ind := rfl
        rw [h1, real_inner_comm, L2.inner_indicatorConstLp_one,
          real_inner_comm, L2.inner_indicatorConstLp_one,
          ← integral_sub ((Lp.memLp (xLp q₂ n)).integrable (by norm_num)).integrableOn
            ((Lp.memLp (xLp q₁ n)).integrable (by norm_num)).integrableOn]
        refine setIntegral_congr_ae hE ?_
        filter_upwards [(hf_memLp q₂ n).coeFn_toLp, (hf_memLp q₁ n).coeFn_toLp] with z hz2 hz1 _
        rw [hz2, hz1]
      rw [hΦ_Y, hΦ_Ψ] at hcl_Φ
      exact mapClusterPt_real_nonneg hcl_Φ fun n ↦
        setIntegral_nonneg hE fun z _ ↦ sub_nonneg.mpr (approxDensity_mono C hv12 n z)
    have hnonneg_sub : ∀ᵐ z ∂μ, 0 ≤ (fun w : Fin m → ℝ ↦ ρ q₂ w - ρ q₁ w) z :=
      ae_nonneg_of_setIntegral_nonneg ((hρ_meas q₂).sub (hρ_meas q₁))
        ((hint_ρ q₂).sub (hint_ρ q₁)) hdiff_set
    filter_upwards [hnonneg_sub] with z hz
    linarith

/-- **Existence of `(d - 1)`-Markov kernels**: every copula `C : MultivariateCopula (m + 1)` in the
linkage family $\hat{\mathcal{C}}_{m+1}$ (`IsLinkageCopula C`) admits a regular conditional CDF
kernel `K : (Fin m → ℝ) → ℝ → ℝ` with respect to `unitCubeMeasure m`. -/
theorem exists_isCopulaMarkovKernel {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : IsLinkageCopula C) : ∃ K : (Fin m → ℝ) → ℝ → ℝ, IsCopulaMarkovKernel C K := by
  obtain ⟨ρ, hρ_meas, hρ_bounds, hρ_int, hρ_mono⟩ := exists_monotone_rat_densities hC
  let K : (Fin m → ℝ) → ℝ → ℝ := fun x y ↦
    if y < 0 then 0
    else if 1 ≤ y then 1
    else ⨅ q : {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) ≤ 1}, ρ q.1 x
  have hbdd (x : Fin m → ℝ) (y : ℝ) :
      BddBelow (Set.range fun q : {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) ≤ 1} ↦ ρ q.1 x) :=
    ⟨0, fun _ ⟨q, hq⟩ ↦ hq ▸ (hρ_bounds _ x).1⟩
  have hK_mem (x : Fin m → ℝ) (y : ℝ) : K x y ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [K]
    split_ifs with hy0 hy1
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have h1 : y < ((1 : ℚ) : ℝ) ∧ ((1 : ℚ) : ℝ) ≤ 1 :=
        ⟨by exact_mod_cast lt_of_not_ge hy1, by norm_num⟩
      have : Nonempty {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) ≤ 1} := ⟨⟨1, h1⟩⟩
      exact ⟨le_ciInf fun q ↦ (hρ_bounds _ x).1,
        (ciInf_le (hbdd x y) ⟨1, h1⟩).trans (hρ_bounds _ x).2⟩
  have hK_mono (x : Fin m → ℝ) : Monotone (K x) := by
    intro y₁ y₂ h12
    rcases lt_or_ge y₁ 0 with hy1 | hy1
    · dsimp only [K]; simp only [hy1, ↓reduceIte]; exact (hK_mem x y₂).1
    · rcases le_or_gt 1 y₂ with hy2 | hy2
      · dsimp only [K]
        simp only [not_lt.mpr (hy1.trans h12), hy2, ↓reduceIte]
        exact (hK_mem x y₁).2
      · dsimp only [K]
        simp only [not_lt.mpr hy1, not_le.mpr (h12.trans_lt hy2),
          not_lt.mpr (hy1.trans h12), not_le.mpr hy2, ↓reduceIte]
        have : Nonempty {q : ℚ // y₂ < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
          ⟨⟨1, by exact_mod_cast hy2, by norm_num⟩⟩
        exact le_ciInf fun q ↦ ciInf_le (hbdd x y₁) ⟨q.1, h12.trans_lt q.2.1, q.2.2⟩
  refine ⟨K, ?_⟩
  rw [isCopulaMarkovKernel_def]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun u v ↦ ?_⟩
  · rw [isUnitCdf_def]
    refine ⟨hK_mono x, fun y ↦ ?_, fun y hy ↦ by simp [K, hy],
      fun y hy ↦ by simp [K, (by linarith : ¬ y < 0), hy]⟩
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact ((continuousAt_const (x := y) (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hy0) fun z hz ↦ by
          have hz' : z < 0 := mem_Iio.mp hz
          dsimp only [K]; simp only [hz', ↓reduceIte])).continuousWithinAt
    · rcases le_or_gt 1 y with hy1 | hy1
      · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
          (fun z hz ↦ by simp [K, (by linarith [mem_Ici.mp hz] : ¬ z < 0), hy1.trans hz])
          (by simp [K, (by linarith : ¬ y < 0), hy1])
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have : Nonempty {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
          ⟨⟨1, by exact_mod_cast hy1, by norm_num⟩⟩
        have hlt : (⨅ q : {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) ≤ 1}, ρ q.1 x) < K x y + ε := by
          dsimp only [K]
          simp only [not_lt.mpr hy0, not_le.mpr hy1, ↓reduceIte]
          exact lt_add_of_pos_right _ hε
        obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt hlt
        refine ⟨(q : ℝ) - y, sub_pos.mpr q.2.1, fun z hz hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz)] at hdist
        have hzq : z < (q : ℝ) := by linarith
        have hmono : K x y ≤ K x z := hK_mono x hz
        have hupper : K x z ≤ ρ q.1 x := by
          dsimp only [K]
          simp only [not_lt.mpr (hy0.trans hz), not_le.mpr (hzq.trans_le q.2.2), ↓reduceIte]
          exact ciInf_le (hbdd x z) ⟨q.1, hzq, q.2.2⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)]
        linarith
  · by_cases hy0 : y < 0
    · simp [K, hy0]
    · by_cases hy1 : 1 ≤ y
      · simp [K, hy0, hy1]
      · have heq : (fun x ↦ K x y) = fun x ↦
            ⨅ q : {q : ℚ // y < (q : ℝ) ∧ (q : ℝ) ≤ 1}, ρ q.1 x := by
          ext x; simp [K, hy0, hy1]
        rw [heq]
        exact Measurable.iInf fun q ↦ hρ_meas _
  · rcases eq_or_lt_of_le v.2.2 with hv1 | hv1
    · have hone : ∀ x, K x (v : ℝ) = 1 := fun x ↦ by
        simp [K, hv1]
      rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)
        (fun x _ ↦ hone x), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_sublevel_unitCubeMeasure]
      have hv_eq : v = 1 := Subtype.ext hv1
      rw [hv_eq]
      rw [isLinkageCopula_def] at hC
      simpa using (congrArg (fun D : MultivariateCopula m ↦ D u) hC).symm
    · have hq_ex : ∀ n : ℕ, ∃ q : ℚ,
          (v : ℝ) < (q : ℝ) ∧ (q : ℝ) < min 1 ((v : ℝ) + 1 / ((n : ℝ) + 1)) :=
        fun n ↦ exists_rat_btwn (lt_min hv1 (lt_add_of_pos_right (v : ℝ)
          (div_pos one_pos (by positivity))))
      choose q hqv hqlt using hq_ex
      have hq1 : ∀ n : ℕ, (q n : ℝ) ≤ 1 := fun n ↦ (hqlt n).le.trans (min_le_left _ _)
      have hq0 : ∀ n : ℕ, 0 ≤ (q n : ℝ) := fun n ↦ v.2.1.trans (hqv n).le
      let vq (n : ℕ) : unitInterval := ⟨q n, hq0 n, hq1 n⟩
      have h_upper : Tendsto (fun n : ℕ ↦ (v : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (v : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (v : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 (v : ℝ)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (v : ℝ))) h_upper
          (fun n ↦ (hqv n).le) (fun n ↦ (hqlt n).le.trans (min_le_right _ _))
      have hae_mono : ∀ᵐ x ∂(unitCubeMeasure m),
          ∀ r₁ r₂ : ℚ, r₁ ≤ r₂ → ρ r₁ x ≤ ρ r₂ x := by
        rw [ae_all_iff]; intro r₁
        rw [ae_all_iff]; intro r₂
        by_cases h12 : r₁ ≤ r₂
        · filter_upwards [hρ_mono r₁ r₂ h12] with x hx _; exact hx
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h h12
      let B := Set.pi Set.univ (fun i : Fin m ↦ Set.Iic (u i : ℝ))
      have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
      have h_tendsto : ∀ᵐ x ∂((unitCubeMeasure m).restrict B),
          Tendsto (fun n ↦ ρ (q n) x) atTop (𝓝 (K x (v : ℝ))) := by
        filter_upwards [ae_restrict_of_ae hae_mono] with x hx
        rw [Metric.tendsto_atTop]
        intro ε hε
        have : Nonempty {r : ℚ // (v : ℝ) < (r : ℝ) ∧ (r : ℝ) ≤ 1} :=
          ⟨⟨1, by exact_mod_cast hv1, by norm_num⟩⟩
        have hlt : (⨅ r : {r : ℚ // (v : ℝ) < (r : ℝ) ∧ (r : ℝ) ≤ 1}, ρ r.1 x) <
            K x (v : ℝ) + ε := by
          dsimp only [K]
          simp only [not_lt.mpr v.2.1, not_le.mpr hv1, ↓reduceIte]
          exact lt_add_of_pos_right _ hε
        obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt hlt
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hq_lim.eventually (gt_mem_nhds r.2.1))
        refine ⟨N, fun n hn ↦ ?_⟩
        have hle_gn : K x (v : ℝ) ≤ ρ (q n) x := by
          dsimp only [K]
          simp only [not_lt.mpr v.2.1, not_le.mpr hv1, ↓reduceIte]
          exact ciInf_le (hbdd x (v : ℝ)) ⟨q n, hqv n, hq1 n⟩
        have hgn_le : ρ (q n) x ≤ ρ r.1 x :=
          hx (q n) r.1 (by exact_mod_cast (hN n hn).le)
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_gn)]
        linarith
      have hdom := tendsto_integral_of_dominated_convergence
        (μ := (unitCubeMeasure m).restrict B) (F := fun n x ↦ ρ (q n) x) (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hρ_meas (q n)).aestronglyMeasurable)
        (integrableOn_const (hs := measure_ne_top _ B))
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ_bounds (q n) x).1]
          exact (hρ_bounds (q n) x).2)
        h_tendsto
      have hlim_rhs : Tendsto (fun n ↦ C (Fin.snoc u (vq n))) atTop (𝓝 (C (Fin.snoc u v))) := by
        have hvq_tendsto : Tendsto vq atTop (𝓝 v) :=
          tendsto_subtype_rng.mpr hq_lim
        have hcont : Continuous (fun t : unitInterval ↦ C (Fin.snoc u t)) := by
          refine C.continuous.comp (continuous_pi fun l ↦ ?_)
          refine Fin.lastCases ?_ ?_ l
          · simpa using continuous_id'
          · intro i; simpa using continuous_const
        exact hcont.continuousAt.tendsto.comp hvq_tendsto
      have hdom_eq : (fun n ↦ ∫ x in B, ρ (q n) x ∂(unitCubeMeasure m)) =
          fun n ↦ C (Fin.snoc u (vq n)) := funext fun n ↦ hρ_int (q n) ⟨hq0 n, hq1 n⟩ u
      rw [hdom_eq] at hdom
      exact tendsto_nhds_unique hdom hlim_rhs

/-- Canonical `(d - 1)`-Markov kernel `copulaMarkovKernel hC` associated with any copula
`C : MultivariateCopula (m + 1)` in the linkage family $\hat{\mathcal{C}}_{m+1}$. -/
def copulaMarkovKernel {m : ℕ} {C : MultivariateCopula (m + 1)} (hC : IsLinkageCopula C) :
    (Fin m → ℝ) → ℝ → ℝ :=
  Classical.choose (exists_isCopulaMarkovKernel hC)

/-- Definitional unfolding of `copulaMarkovKernel`. -/
theorem copulaMarkovKernel_def {m : ℕ} {C : MultivariateCopula (m + 1)} (hC : IsLinkageCopula C) :
    copulaMarkovKernel hC = Classical.choose (exists_isCopulaMarkovKernel hC) :=
  (rfl)

/-- `copulaMarkovKernel hC` satisfies `IsCopulaMarkovKernel C`. -/
theorem isCopulaMarkovKernel_copulaMarkovKernel {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : IsLinkageCopula C) :
    IsCopulaMarkovKernel C (copulaMarkovKernel hC) :=
  Classical.choose_spec (exists_isCopulaMarkovKernel hC)

/-! ### 2. Functional Realization and Complete Dependence -/

private def indStepCdf {m : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (y : ℝ) : ℝ :=
  if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0

private lemma isUnitCdf_indStepCdf {m : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    IsUnitCdf (indStepCdf g x) := by
  rw [isUnitCdf_def]
  refine ⟨?_, ?_, fun y hy ↦ by simp [indStepCdf, hy],
    fun y hy ↦ by simp [indStepCdf, (by linarith : ¬ y < 0), hy]⟩
  · intro y₁ y₂ h12
    dsimp only [indStepCdf]
    split_ifs <;> linarith
  · intro y
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact ((continuousAt_const (x := y) (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hy0) fun z hz ↦ by
          have hz' : z < 0 := mem_Iio.mp hz
          dsimp only [indStepCdf]
          (split_ifs; linarith))).continuousWithinAt
    · rcases le_or_gt 1 y with hy1 | hy1
      · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
          (fun z hz ↦ by
            have hz' : y ≤ z := mem_Ici.mp hz
            dsimp only [indStepCdf]
            split_ifs <;> linarith)
          (by
            dsimp only [indStepCdf]
            split_ifs <;> linarith)
      · by_cases hgy : g x ≤ y
        · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
            (fun z hz ↦ by
              have hz' : y ≤ z := mem_Ici.mp hz
              dsimp only [indStepCdf]
              split_ifs <;> linarith)
            (by
              dsimp only [indStepCdf]
              split_ifs <;> linarith)
        · push Not at hgy
          have hnhds : Set.Iio (min 1 (g x)) ∈ 𝓝 y :=
            Iio_mem_nhds (lt_min hy1 hgy)
          exact ((continuousAt_const (x := y) (y := (0 : ℝ))).congr
            (Filter.eventually_of_mem hnhds fun z hz ↦ by
              have hz' := mem_Iio.mp hz
              dsimp only [indStepCdf]
              split_ifs
              · rfl
              · linarith [lt_of_lt_of_le hz' (min_le_left 1 (g x))]
              · linarith [lt_of_lt_of_le hz' (min_le_right 1 (g x))]
              · rfl)).continuousWithinAt

private lemma measurable_indStepCdf_left {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : Measurable g)
    (y : ℝ) : Measurable (fun x ↦ indStepCdf g x y) := by
  dsimp only [indStepCdf]
  split_ifs with hy0 hy1
  · exact measurable_const
  · exact measurable_const
  · exact Measurable.ite (measurableSet_le hg measurable_const) measurable_const measurable_const

/-- **Functional realization of Markov kernels**: if `(X, Y)` on a probability space `(Ω, P)`
induces copula `C`, `X` has law `unitCubeMeasure m`, and `Y =ᵐ[P] g ∘ X` for a measurable function
`g : (Fin m → ℝ) → ℝ`, then the indicator step kernel
`x y ↦ if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0` is a `(d - 1)`-Markov
kernel for `C`. -/
theorem isCopulaMarkovKernel_of_ae_eq_fun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} {C : MultivariateCopula (m + 1)}
    (X : Fin m → Ω → ℝ) (Y : Ω → ℝ)
    (hX_pi : P.map (fun ω i ↦ X i ω) = unitCubeMeasure m)
    {g : (Fin m → ℝ) → ℝ} (hg_meas : Measurable g)
    (hY_ae : Y =ᵐ[P] fun ω ↦ g (fun i ↦ X i ω))
    (hXY_meas : ∀ k : Fin (m + 1), Measurable (Fin.snoc (α := fun _ ↦ Ω → ℝ) X Y k))
    (hXY_unif : ∀ k : Fin (m + 1),
      P.map (Fin.snoc (α := fun _ ↦ Ω → ℝ) X Y k) = unitUniformMeasure)
    (hC : C = copulaOfLaw P (Fin.snoc (α := fun _ ↦ Ω → ℝ) X Y) hXY_meas hXY_unif) :
    IsCopulaMarkovKernel C
      (fun x y ↦ if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0) := by
  have hX_meas : ∀ i : Fin m, Measurable (X i) := fun i ↦ by
    simpa using hXY_meas i.castSucc
  have hXvec_meas : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  rw [isCopulaMarkovKernel_def]
  refine ⟨isUnitCdf_indStepCdf g, measurable_indStepCdf_left hg_meas, fun u v ↦ ?_⟩
  rw [hC, copulaOfLaw_apply]
  let B := Set.pi Set.univ (fun i : Fin m ↦ Set.Iic (u i : ℝ))
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  rcases eq_or_lt_of_le v.2.2 with hv1 | hv1
  · have hone : ∀ x, (if (v : ℝ) < 0 then (0 : ℝ)
        else if 1 ≤ (v : ℝ) then 1 else if g x ≤ (v : ℝ) then 1 else 0) = 1 :=
      fun x ↦ by simp [hv1]
    rw [setIntegral_congr_fun hB (fun x _ ↦ hone x), setIntegral_const, smul_eq_mul, mul_one]
    have hY_le_one : ∀ᵐ ω ∂P, Y ω ≤ 1 := by
      have hae1 : ∀ᵐ y ∂(P.map (Fin.snoc (α := fun _ ↦ Ω → ℝ) X Y (Fin.last m))),
          y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hXY_unif (Fin.last m)]
        exact ae_mem_Icc_unitUniformMeasure
      have hae2 :=
        (ae_map_iff (hXY_meas (Fin.last m)).aemeasurable measurableSet_Icc).mp hae1
      filter_upwards [hae2] with ω hω
      simpa using hω.2
    have hev_ae :
        {ω : Ω | ∀ k : Fin (m + 1),
          (Fin.snoc (α := fun _ ↦ Ω → ℝ) X Y k) ω ≤
            (Fin.snoc (α := fun _ ↦ unitInterval) u v k : ℝ)} =ᵐ[P]
          (fun ω i ↦ X i ω) ⁻¹' B := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [hY_le_one] with ω hω
      refine ⟨fun h i _ ↦ by simpa using h i.castSucc, fun h k ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ k
      · simpa [hv1] using hω
      · intro i
        simpa using h i trivial
    rw [measureReal_congr hev_ae, measureReal_def,
      ← hX_pi, Measure.map_apply hXvec_meas hB, ← measureReal_def]
  · have hstep : ∀ x, (if (v : ℝ) < 0 then (0 : ℝ)
        else if 1 ≤ (v : ℝ) then 1 else if g x ≤ (v : ℝ) then 1 else 0) =
        (g ⁻¹' Set.Iic (v : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      simp only [not_lt.mpr v.2.1, not_le.mpr hv1, ↓reduceIte]
      by_cases hgx : g x ≤ (v : ℝ)
      · simp [hgx]
      · simp [hgx]
    simp_rw [hstep]
    rw [setIntegral_indicator (measurableSet_Iic.preimage hg_meas), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, ← hX_pi,
      Measure.map_apply hXvec_meas (hB.inter (measurableSet_Iic.preimage hg_meas)),
      ← measureReal_def]
    have hev_ae :
        {ω : Ω | ∀ k : Fin (m + 1),
          (Fin.snoc (α := fun _ ↦ Ω → ℝ) X Y k) ω ≤
            (Fin.snoc (α := fun _ ↦ unitInterval) u v k : ℝ)} =ᵐ[P]
          (fun ω i ↦ X i ω) ⁻¹' (B ∩ g ⁻¹' Set.Iic (v : ℝ)) := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [hY_ae] with ω hω
      simp only [Set.mem_preimage, Set.mem_inter_iff, B, Set.mem_univ_pi, Set.mem_Iic]
      refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, ?_⟩, fun ⟨hx, hg⟩ k ↦ ?_⟩
      · have hlast := h (Fin.last m)
        simp only [Fin.snoc_last] at hlast
        rwa [← hω]
      · refine Fin.lastCases ?_ ?_ k
        · simpa [hω] using hg
        · intro i
          simpa using hx i
    exact (measureReal_congr hev_ae).symm

/-- A copula `C : MultivariateCopula (m + 1)` is **completely dependent** (on the first `m`
coordinates) if there exists a measurable `unitCubeMeasure m`-`unitUniformMeasure`-preserving map
`g : (Fin m → ℝ) → ℝ` whose indicator step function `x y ↦ 1_{(g x ≤ y)}` is a `(d - 1)`-Markov
kernel for `C`. -/
def IsCompletelyDependent {m : ℕ} (C : MultivariateCopula (m + 1)) : Prop :=
  ∃ g : (Fin m → ℝ) → ℝ, Measurable g ∧
    (unitCubeMeasure m).map g = unitUniformMeasure ∧
    IsCopulaMarkovKernel C
      (fun x y ↦ if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0)

/-- Definitional unfolding of `IsCompletelyDependent`. -/
theorem isCompletelyDependent_def {m : ℕ} {C : MultivariateCopula (m + 1)} :
    IsCompletelyDependent C ↔
      ∃ g : (Fin m → ℝ) → ℝ, Measurable g ∧
        (unitCubeMeasure m).map g = unitUniformMeasure ∧
        IsCopulaMarkovKernel C
          (fun x y ↦ if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0) :=
  Iff.rfl

/-- Simp characterization of `IsCompletelyDependent`. -/
@[simp, grind =]
theorem isCompletelyDependent_iff {m : ℕ} {C : MultivariateCopula (m + 1)} :
    IsCompletelyDependent C ↔
      ∃ g : (Fin m → ℝ) → ℝ, Measurable g ∧
        (unitCubeMeasure m).map g = unitUniformMeasure ∧
        IsCopulaMarkovKernel C
          (fun x y ↦ if y < 0 then 0 else if 1 ≤ y then 1 else if g x ≤ y then 1 else 0) :=
  Iff.rfl

/-- Every completely dependent copula belongs to the linkage family $\hat{\mathcal{C}}_{m+1}$. -/
theorem IsCompletelyDependent.isLinkageCopula {m : ℕ} {C : MultivariateCopula (m + 1)}
    (hC : IsCompletelyDependent C) : IsLinkageCopula C := by
  obtain ⟨_, _, _, hK⟩ := hC
  exact hK.isLinkageCopula

end Papers.arxiv_2608_18286
