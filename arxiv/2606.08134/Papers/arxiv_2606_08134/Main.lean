/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.Liminf
public import Papers.arxiv_2606_08134.Limsup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Sequences

/-!
# Main Compactness and `Γ`-Convergence Theorems at the Critical Fractional Scale

Headline compactness and `Γ`-convergence theorems, heterogeneous free-discontinuity upper bounds,
invariance under periodic heterogeneities in the double-well potential, and concrete
regime-separating domain witnesses under standard Lean axioms for Braides–Komilov
(`arXiv:2606.08134v1`, `arXiv:2606.08134`, Sections 1, 2, and 4).

## Main declarations

* `Papers.arxiv_2606_08134.sub_main_seq`, `Papers.arxiv_2606_08134.sub_main_filter`:
  combined `Γ`-liminf and recovery-sequence `Γ`-limsup characterization (`Theorem \ref{sub-main}`).
* `Papers.arxiv_2606_08134.main_compactness`,
  `Papers.arxiv_2606_08134.main_tendstoGammaFilter`,
  `Papers.arxiv_2606_08134.main_tendstoGamma`,
  `Papers.arxiv_2606_08134.main_theorem`: strong `L²(0, 1)` relative compactness, cluster-point
  membership in `BV((0, 1); {-1, 1})`, and filter/sequential `Γ`-convergence of `criticalEnergy`
  to `sharpInterfaceLimit` (`Theorem \ref{main}`).
* `Papers.arxiv_2606_08134.freeDiscontinuityEnergyFun`,
  `Papers.arxiv_2606_08134.freeDiscontinuityEnergy`,
  `Papers.arxiv_2606_08134.sharpInterfaceLimit_le_freeDiscontinuityEnergy`: heterogeneous
  one-dimensional free-discontinuity functional `F^δ` (`\eqref{fsh}`) and comparison with its
  homogenized sharp-interface limit.
* `Papers.arxiv_2606_08134.IsPotentialHeterogeneity`,
  `Papers.arxiv_2606_08134.potentialHetEnergy`,
  `Papers.arxiv_2606_08134.homogeneousSharpLimit`,
  `Papers.arxiv_2606_08134.tendstoGammaFilter_potentialHetEnergy`,
  `Papers.arxiv_2606_08134.tendstoGamma_potentialHetEnergy`: potential-part heterogeneity
  functional (`Remark 2.2`) and homogeneous Alberti–Bouchitté–Seppecher limit `8 #S(u)`
  (`\eqref{shat}`).
* `Papers.arxiv_2606_08134.standardDoubleWell`,
  `Papers.arxiv_2606_08134.oscillatoryKernel`,
  `Papers.arxiv_2606_08134.powerOscillationScale`,
  `Papers.arxiv_2606_08134.invLogOscillationScale`,
  `Papers.arxiv_2606_08134.midpointStepLp`,
  `Papers.arxiv_2606_08134.intended_domain_joint_witness`: concrete non-degenerate witnesses
  jointly inhabiting all hypotheses of `main_theorem` with strict scale separation
  `a_min = 1 < 2 = ā`.

## Source correspondence

* `2026BK.tex`:
  * Section 1 (`\eqref{shat}`, `\eqref{sht}`, `\eqref{fsh}`, lines 98–140):
    `homogeneousSharpLimit`, `freeDiscontinuityEnergy`,
    `sharpInterfaceLimit_le_freeDiscontinuityEnergy`.
  * Section 2, Theorem `\ref{main}` (lines 196–219): `main_compactness`,
    `main_tendstoGammaFilter`, `main_tendstoGamma`, `main_theorem`.
  * Section 2, Remark (heterogeneities in the potential part, lines 221–227):
    `IsPotentialHeterogeneity`, `potentialHetEnergy`, `tendstoGammaFilter_potentialHetEnergy`,
    `tendstoGamma_potentialHetEnergy`, `compactness_potentialHetEnergy`.
  * Section 4, Theorem `\ref{sub-main}` (lines 511–522): `sub_main_seq`, `sub_main_filter`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Theorem `\ref{sub-main}` and Theorem `\ref{main}` -/

section MainTheorems

/-- **Combined `Γ`-liminf and recovery-sequence theorem (`Theorem \ref{sub-main}`)** along any
sequence `ε_n → 0⁺` in `Lp ℝ 2 (volume.restrict (Ioo 0 1))`:
(i) every `L²(0, 1)`-convergent sequence satisfies `F(u) ≤ liminf_{n → ∞} F_{ε_n}(u_n)`;
(ii) every `u ∈ BV((0, 1); {-1, 1})` admits a sequence `u_n → u` in `L²(0, 1)` with
`lim_{n → ∞} F_{ε_n}(u_n) = F(u)`. -/
theorem sub_main_seq {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ} {α β lam₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
    (∀ (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
        (u_seq : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))),
        Tendsto u_seq atTop (𝓝 u) →
        sharpInterfaceLimit a (effScaleExponent lam₀) u ≤
          liminf (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n) (u_seq n)) atTop) ∧
      (∀ u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        MeasureTheory.MemBinaryBV 0 1 u →
        ∃ u_seq : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
          Tendsto u_seq atTop (𝓝 u) ∧
            Tendsto (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n) (u_seq n)) atTop
              (𝓝 (sharpInterfaceLimit a (effScaleExponent lam₀) u))) :=
  ⟨fun _ _ hu ↦ gamma_liminf_seq hW ha hε hδ hu,
    fun _ hu ↦ gamma_limsup_seq hW ha hδ hε hu⟩

/-- **Filter-indexed `Γ`-liminf and recovery-family theorem (`Theorem \ref{sub-main}`)** as
`ε → 0⁺`. -/
theorem sub_main_filter {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {α β lam₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀) :
    TauCeti.HasGammaLiminf (𝓝[>] (0 : ℝ))
        (fun ε ↦ criticalEnergy W a (δ ε) ε)
        (sharpInterfaceLimit a (effScaleExponent lam₀)) ∧
      (∀ u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        MeasureTheory.MemBinaryBV 0 1 u →
        ∃ u_fam : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
          Tendsto u_fam (𝓝[>] (0 : ℝ)) (𝓝 u) ∧
            Tendsto (fun ε ↦ criticalEnergy W a (δ ε) ε (u_fam ε)) (𝓝[>] (0 : ℝ))
              (𝓝 (sharpInterfaceLimit a (effScaleExponent lam₀) u))) :=
  ⟨gamma_liminf_filter hW ha hδ,
    fun u hu ↦ ⟨fun ε ↦ recoveryProfileLp a lam₀ (δ ε) ε u,
      tendsto_recoveryProfileLp a hδ hu,
      tendsto_criticalEnergy_recoveryProfileLp hW ha hδ hu⟩⟩

private lemma exists_real_upper_bound_of_iSup_lt_top {F : ℕ → EReal}
    (hnn : ∀ n, 0 ≤ F n) (hsup : (⨆ n, F n) < ⊤) :
    ∃ C : ℝ, ∀ n, F n ≤ (C : EReal) := by
  have hge0 : (0 : EReal) ≤ ⨆ n, F n := (hnn 0).trans (le_iSup F 0)
  generalize hs : (⨆ n, F n) = S at hsup hge0
  induction S using EReal.rec with
  | bot => exact absurd hge0 (not_le.mpr (EReal.bot_lt_coe 0))
  | coe C => exact ⟨C, fun n ↦ hs ▸ le_iSup F n⟩
  | top => exact absurd hsup (lt_irrefl ⊤)

private lemma exists_strictMono_of_infinite_set {S : Set ℕ} (hS : S.Infinite) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, ψ m ∈ S := by
  have hex : ∀ m : ℕ, ∃ k ∈ S, m < k := fun m ↦ by
    by_contra! hle
    have hsub : S ⊆ (Finset.range (m + 1) : Set ℕ) := fun k hk ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := hle k hk; omega))
    exact hS ((Finset.finite_toSet _).subset hsub)
  obtain ⟨k₀, hk₀, _⟩ := hex 0
  let next : ℕ → ℕ := fun m ↦ (hex m).choose
  let ψ : ℕ → ℕ := Nat.rec k₀ (fun _ prev ↦ next prev)
  have hmem : ∀ m, ψ m ∈ S := by
    intro m
    induction m with
    | zero => exact hk₀
    | succ m _ => exact (hex (ψ m)).choose_spec.1
  have hmono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun m ↦ (hex (ψ m)).choose_spec.2
  exact ⟨ψ, hmono, hmem⟩

private lemma exists_strictMono_of_infinite_range {idx : ℕ → ℕ}
    (hinf : (Set.range idx).Infinite) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StrictMono (idx ∘ ψ) := by
  have hex : ∀ m M : ℕ, ∃ k : ℕ, m < k ∧ M < idx k := fun m M ↦ by
    by_contra! hle
    have hsub : Set.range idx ⊆
        (idx '' (Finset.range (m + 1) : Set ℕ)) ∪ (Finset.range (M + 1) : Set ℕ) := by
      rintro _ ⟨k, rfl⟩
      rcases le_or_gt k m with hkm | hkm
      · exact Or.inl ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := hle k hkm; omega)))
    have hfin : ((idx '' (Finset.range (m + 1) : Set ℕ)) ∪
        (Finset.range (M + 1) : Set ℕ)).Finite :=
      ((Finset.finite_toSet _).image idx).union (Finset.finite_toSet _)
    exact hinf (hfin.subset hsub)
  let next : ℕ → ℕ := fun k ↦ (hex k (idx k)).choose
  let ψ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  have hstep (j : ℕ) : ψ j < ψ (j + 1) ∧ idx (ψ j) < idx (ψ (j + 1)) :=
    (hex (ψ j) (idx (ψ j))).choose_spec
  exact ⟨ψ, strictMono_nat_of_lt_succ fun j ↦ (hstep j).1,
    strictMono_nat_of_lt_succ fun j ↦ (hstep j).2⟩

private lemma isCompact_closure_range_of_subseq_compact {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ v : X, ∃ ξ : ℕ → ℕ,
      StrictMono ξ ∧ Tendsto (u ∘ ψ ∘ ξ) atTop (𝓝 v)) :
    IsCompact (closure (Set.range u)) := by
  refine IsSeqCompact.isCompact fun x hx ↦ ?_
  have hnear : ∀ k : ℕ, ∃ n : ℕ, dist (x k) (u n) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨y, ⟨n, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hx k)
      (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨n, hdist⟩
  choose idx hidx using hnear
  have hdist0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  by_cases hfin : (Set.range idx).Finite
  · have huniv : (Set.univ : Set ℕ) = ⋃ y ∈ hfin.toFinset, idx ⁻¹' {y} := by
      ext k
      simp only [mem_univ, mem_iUnion, Set.Finite.mem_toFinset, mem_range, mem_preimage,
        mem_singleton_iff, true_iff]
      exact ⟨idx k, ⟨k, rfl⟩, rfl⟩
    have hex_inf : ∃ n₀ ∈ hfin.toFinset, (idx ⁻¹' {n₀}).Infinite := by
      by_contra! hall_fin
      have hfin_univ : (Set.univ : Set ℕ).Finite := by
        rw [huniv]
        exact Finset.finite_toSet _ |>.biUnion fun y hy ↦ hall_fin y hy
      exact Set.infinite_univ hfin_univ
    obtain ⟨n₀, _, hn₀_inf⟩ := hex_inf
    obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite_set hn₀_inf
    refine ⟨u n₀, subset_closure ⟨n₀, rfl⟩, ψ, hψ_mono, ?_⟩
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [(hdist0.comp hψ_mono.tendsto_atTop) (Iio_mem_nhds hr)] with m hm
    have hd := hidx (ψ m)
    have heq : idx (ψ m) = n₀ := hψ_mem m
    rw [heq] at hd
    exact hd.trans (Set.mem_Iio.mp hm)
  · obtain ⟨ψ, hψ_mono, hidx_mono⟩ := exists_strictMono_of_infinite_range hfin
    obtain ⟨v, ξ, hξ_mono, huv⟩ := hsub (idx ∘ ψ) hidx_mono
    have hv_mem : v ∈ closure (Set.range u) :=
      mem_closure_of_tendsto huv (Eventually.of_forall fun m ↦ ⟨idx (ψ (ξ m)), rfl⟩)
    let η : ℕ → ℕ := ψ ∘ ξ
    have hη_mono : StrictMono η := hψ_mono.comp hξ_mono
    refine ⟨v, hv_mem, η, hη_mono, ?_⟩
    have hd_sub : Tendsto (fun m ↦ dist (x (η m)) (u (idx (η m)))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hidx (η m)).le)
        (hdist0.comp hη_mono.tendsto_atTop)
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [Metric.tendsto_nhds.mp huv (r / 2) (half_pos hr),
      hd_sub (Iio_mem_nhds (half_pos hr))] with m hm1 hm2
    calc dist (x (η m)) v
        ≤ dist (x (η m)) (u (idx (η m))) + dist (u (idx (η m))) v := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add (Set.mem_Iio.mp hm2) hm1
      _ = r := add_halves r

/-- **Theorem `\ref{main}(i)` (Compactness)**: along any sequence `ε_n → 0⁺` and arbitrary
oscillation parameters `δ_n`, every sequence `u_n ∈ L²(0, 1)` satisfying
`(⨆ n, criticalEnergy W a (δ n) (ε n) (u n)) < ⊤` is strongly relatively compact in `L²(0, 1)`
(`IsCompact (closure (Set.range u))`), admits a strongly `L²(0, 1)`-convergent subsequence with
limit in `BV((0, 1); {-1, 1})`, and has every `L²(0, 1)` limit point (`MapClusterPt`) in
`BV((0, 1); {-1, 1})`. -/
theorem main_compactness {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε : ℕ → ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {α β : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hsup : (⨆ n, criticalEnergy W a (δ n) (ε n) (u n)) < ⊤) :
    IsCompact (closure (Set.range u)) ∧
      (∃ (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ MeasureTheory.MemBinaryBV 0 1 v) ∧
      (∀ v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        MapClusterPt v atTop u → MeasureTheory.MemBinaryBV 0 1 v) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C, hC⟩ := exists_real_upper_bound_of_iSup_lt_top
    (fun n ↦ criticalEnergy_nonneg W a (δ n) (ε n) (u n)) hsup
  have hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (ξ : ℕ → ℕ),
        StrictMono ξ ∧ MeasureTheory.MemBinaryBV 0 1 v ∧ Tendsto (u ∘ ψ ∘ ξ) atTop (𝓝 v) := by
    intro ψ hψ
    obtain ⟨v, ξ, hξ, hv_bv, hv_lp, _⟩ :=
      compactness (δ := δ ∘ ψ) (ε := ε ∘ ψ) (u := u ∘ ψ) hW ha
        (hε.comp hψ.tendsto_atTop) (fun k ↦ hC (ψ k))
    exact ⟨v, ξ, hξ, hv_bv, hv_lp⟩
  refine ⟨isCompact_closure_range_of_subseq_compact
      (fun ψ hψ ↦ by obtain ⟨v, ξ, hξ, _, hlim⟩ := hsub ψ hψ; exact ⟨v, ξ, hξ, hlim⟩),
    ?_, ?_⟩
  · obtain ⟨v, φ, hφ, hv_bv, hlim⟩ := hsub id strictMono_id
    exact ⟨v, φ, hφ, hlim, hv_bv⟩
  · intro v hcl
    have hne : NeBot (𝓝 v ⊓ map u atTop) := mapClusterPt_def.mp hcl
    obtain ⟨ψ, hψ_mono, hψ_lim⟩ := Filter.subseq_tendsto_of_neBot hne
    obtain ⟨w, ξ, hξ_mono, hw_bv, hw_lim⟩ := hsub ψ hψ_mono
    have hvw : v = w := tendsto_nhds_unique (hψ_lim.comp hξ_mono.tendsto_atTop) hw_lim
    exact hvw ▸ hw_bv

/-- **Theorem `\ref{main}(ii)` (Filter `Γ`-limit)**: as `ε → 0⁺`, `criticalEnergy W a (δ ε) ε`
`Γ`-converges in `Lp ℝ 2 (volume.restrict (Ioo 0 1))` to
`sharpInterfaceLimit a (effScaleExponent lam₀)`. -/
theorem main_tendstoGammaFilter {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {α β lam₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ))
      (fun ε ↦ criticalEnergy W a (δ ε) ε)
      (sharpInterfaceLimit a (effScaleExponent lam₀)) :=
  TauCeti.tendstoGammaFilter_iff.mpr
    ⟨gamma_liminf_filter hW ha hδ, gamma_limsup_filter hW ha hδ⟩

/-- **Theorem `\ref{main}(ii)` (Sequential `Γ`-limit)**: along every sequence `ε_n → 0⁺`,
`criticalEnergy W a (δ (ε n)) (ε n)` `Γ`-converges in `Lp ℝ 2 (volume.restrict (Ioo 0 1))` to
`sharpInterfaceLimit a (effScaleExponent lam₀)`. -/
theorem main_tendstoGamma {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ} {α β lam₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
    TauCeti.TendstoGamma
      (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n))
      (sharpInterfaceLimit a (effScaleExponent lam₀)) := by
  refine TauCeti.tendstoGammaFilter_atTop_iff.mp ?_
  exact TauCeti.tendstoGammaFilter_iff.mpr
    ⟨TauCeti.hasGammaLiminf_iff.mpr fun _ _ hu ↦ gamma_liminf_seq hW ha hε hδ hu,
      gamma_limsup_atTop hW ha hδ hε⟩

/-- **Main Theorem (`Theorem \ref{main}`, Braides–Komilov `arXiv:2606.08134v1`)**:
under assumptions `(A1)`–`(A3)` and critical oscillation scale `δ(ε) → 0⁺` with
`log δ(ε) / log ε → λ₀`:
(i) every sequence with `(⨆ n, criticalEnergy W a (δ (ε n)) (ε n) (u n)) < ⊤` along `ε_n → 0⁺`
is strongly relatively compact in `L²(0, 1)` and every limit point belongs to
`BV((0, 1); {-1, 1})`;
(ii) `sharpInterfaceLimit a (effScaleExponent lam₀)` is the `Γ`-limit of `criticalEnergy` with
respect to strong `L²(0, 1)` convergence (both along the filter `ε → 0⁺` and along every sequence
`ε_n → 0⁺`). -/
theorem main_theorem {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {α β lam₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀) :
    (∀ {ε : ℕ → ℝ} {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))},
      Tendsto ε atTop (𝓝[>] (0 : ℝ)) →
      (⨆ n, criticalEnergy W a (δ (ε n)) (ε n) (u n)) < ⊤ →
      IsCompact (closure (Set.range u)) ∧
        (∃ (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ MeasureTheory.MemBinaryBV 0 1 v) ∧
        (∀ v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
          MapClusterPt v atTop u → MeasureTheory.MemBinaryBV 0 1 v)) ∧
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ))
      (fun ε ↦ criticalEnergy W a (δ ε) ε)
      (sharpInterfaceLimit a (effScaleExponent lam₀)) ∧
    (∀ {ε : ℕ → ℝ}, Tendsto ε atTop (𝓝[>] (0 : ℝ)) →
      TauCeti.TendstoGamma
        (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n))
        (sharpInterfaceLimit a (effScaleExponent lam₀))) :=
  ⟨fun hε hsup ↦ main_compactness hW ha hε hsup,
    main_tendstoGammaFilter hW ha hδ,
    fun hε ↦ main_tendstoGamma hW ha hδ hε⟩

end MainTheorems

/-! ### Heterogeneous free-discontinuity functional `F^δ` (`\eqref{fsh}`) -/

section FreeDiscontinuity

/-- Heterogeneous one-dimensional free-discontinuity functional `F^δ(u)` (`\eqref{fsh}`):
`8 ∑_{t ∈ S(u)} ((1 - λ) a(t / δ, t / δ) + λ ā)` on `BV((0, 1); {-1, 1})`, and `⊤` otherwise. -/
def freeDiscontinuityEnergyFun (a : ℝ → ℝ → ℝ) (lamEff δ : ℝ) (u : ℝ → ℝ) : EReal := by
  classical
  exact if MeasureTheory.MemBinaryBV 0 1 u then
    ((8 * ∑ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
        ((1 - lamEff) * a (t / δ) (t / δ) + lamEff * kernelMean a) : ℝ) : EReal)
  else ⊤

theorem freeDiscontinuityEnergyFun_of_mem {a : ℝ → ℝ → ℝ} {lamEff δ : ℝ} {u : ℝ → ℝ}
    (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    freeDiscontinuityEnergyFun a lamEff δ u =
      ((8 * ∑ t ∈ MeasureTheory.binaryJumpSet 0 1 u,
          ((1 - lamEff) * a (t / δ) (t / δ) + lamEff * kernelMean a) : ℝ) : EReal) := by
  classical
  simp [freeDiscontinuityEnergyFun, hu]

theorem freeDiscontinuityEnergyFun_of_not_mem {a : ℝ → ℝ → ℝ} {lamEff δ : ℝ} {u : ℝ → ℝ}
    (hu : ¬ MeasureTheory.MemBinaryBV 0 1 u) :
    freeDiscontinuityEnergyFun a lamEff δ u = ⊤ := by
  classical
  simp [freeDiscontinuityEnergyFun, hu]

/-- Heterogeneous free-discontinuity functional `F^δ(u)` on `Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
def freeDiscontinuityEnergy (a : ℝ → ℝ → ℝ) (lamEff δ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : EReal :=
  freeDiscontinuityEnergyFun a lamEff δ u

theorem freeDiscontinuityEnergy_def (a : ℝ → ℝ → ℝ) (lamEff δ : ℝ) :
    freeDiscontinuityEnergy a lamEff δ =
      fun u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦
        freeDiscontinuityEnergyFun a lamEff δ u := by
  rfl

@[simp, grind =]
theorem freeDiscontinuityEnergy_apply (a : ℝ → ℝ → ℝ) (lamEff δ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    freeDiscontinuityEnergy a lamEff δ u = freeDiscontinuityEnergyFun a lamEff δ u := by
  rfl

/-- The homogenized sharp-interface limit `F(u)` (`\eqref{sht}`) bounds `F^δ(u)` (`\eqref{fsh}`)
from below pointwise for all `δ : ℝ` and `λ ∈ [0, 1]`. -/
theorem sharpInterfaceLimit_le_freeDiscontinuityEnergy {a : ℝ → ℝ → ℝ} {α β lamEff : ℝ}
    (ha : IsPeriodicKernel a α β) (hlam : lamEff ∈ Icc (0 : ℝ) 1) (δ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    sharpInterfaceLimit a lamEff u ≤ freeDiscontinuityEnergy a lamEff δ u := by
  rw [freeDiscontinuityEnergy_apply]
  by_cases hu : MeasureTheory.MemBinaryBV 0 1 u
  · rw [sharpInterfaceLimit_of_mem hu, freeDiscontinuityEnergyFun_of_mem hu,
      EReal.coe_le_coe_iff, effectiveSurfaceDensity_def]
    let S := MeasureTheory.binaryJumpSet 0 1 (u : ℝ → ℝ)
    have hsum_const :
        8 * ((1 - lamEff) * kernelDiagMin a + lamEff * kernelMean a) * (S.card : ℝ) =
          8 * ∑ _t ∈ S, ((1 - lamEff) * kernelDiagMin a + lamEff * kernelMean a) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum_const]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ha.kernelDiagMin_le (t / δ)) (sub_nonneg.mpr hlam.2))
      le_rfl
  · rw [sharpInterfaceLimit_of_not_mem hu, freeDiscontinuityEnergyFun_of_not_mem hu]

end FreeDiscontinuity

/-! ### Remark 2.2: Heterogeneities in the potential part & homogeneous limit `\eqref{shat}` -/

section PotentialHeterogeneity

/-- Periodic positive coefficient `a_pot : ℝ → [α_p, β_p]` (`α_p > 0`) multiplying the double-well
potential in Remark 2.2 (`2026BK.tex`, lines 221–227). -/
def IsPotentialHeterogeneity (a_pot : ℝ → ℝ) (α_p β_p : ℝ) : Prop :=
  0 < α_p ∧ Continuous a_pot ∧ Function.Periodic a_pot 1 ∧ ∀ t, a_pot t ∈ Icc α_p β_p

@[simp, grind =]
theorem isPotentialHeterogeneity_iff {a_pot : ℝ → ℝ} {α_p β_p : ℝ} :
    IsPotentialHeterogeneity a_pot α_p β_p ↔
      0 < α_p ∧ Continuous a_pot ∧ Function.Periodic a_pot 1 ∧ ∀ t, a_pot t ∈ Icc α_p β_p := by
  rfl

/-- Homogeneous Alberti–Bouchitté–Seppecher sharp-interface limit `8 #S(u)` (`\eqref{shat}`) on raw
functions `u : ℝ → ℝ`. -/
def homogeneousSharpLimitFun (u : ℝ → ℝ) : EReal := by
  classical
  exact if MeasureTheory.MemBinaryBV 0 1 u then
    ((8 * ((MeasureTheory.binaryJumpSet 0 1 u).card : ℝ) : ℝ) : EReal)
  else ⊤

/-- Homogeneous sharp-interface limit `8 #S(u)` (`\eqref{shat}`) on
`Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
def homogeneousSharpLimit (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : EReal :=
  homogeneousSharpLimitFun u

theorem homogeneousSharpLimit_def :
    homogeneousSharpLimit =
      fun u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ homogeneousSharpLimitFun u := by
  rfl

@[simp, grind =]
theorem homogeneousSharpLimit_apply (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    homogeneousSharpLimit u = homogeneousSharpLimitFun u := by
  rfl

private lemma isPeriodicKernel_const_one : IsPeriodicKernel (fun _ _ : ℝ ↦ (1 : ℝ)) 1 1 :=
  ⟨zero_lt_one, continuous_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

private lemma effectiveSurfaceDensity_const_one (lamEff : ℝ) :
    effectiveSurfaceDensity (fun _ _ : ℝ ↦ (1 : ℝ)) lamEff = 8 := by
  have hmin : kernelDiagMin (fun _ _ : ℝ ↦ (1 : ℝ)) = 1 :=
    le_antisymm isPeriodicKernel_const_one.kernelDiagMin_le_beta
      isPeriodicKernel_const_one.alpha_le_kernelDiagMin
  have hmean : kernelMean (fun _ _ : ℝ ↦ (1 : ℝ)) = 1 :=
    le_antisymm isPeriodicKernel_const_one.kernelMean_le_beta
      isPeriodicKernel_const_one.alpha_le_kernelMean
  rw [effectiveSurfaceDensity_def, hmin, hmean]
  ring

/-- For the unit constant kernel `a ≡ 1` and any exponent `lamEff`, `sharpInterfaceLimit` reduces
identically to `homogeneousSharpLimit` (`8 #S(u)`). -/
theorem sharpInterfaceLimit_const_one_eq (lamEff : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    sharpInterfaceLimit (fun _ _ ↦ 1) lamEff u = homogeneousSharpLimit u := by
  rw [homogeneousSharpLimit_apply]
  by_cases hu : MeasureTheory.MemBinaryBV 0 1 u
  · rw [sharpInterfaceLimit_of_mem hu, effectiveSurfaceDensity_const_one]
    classical
    simp [homogeneousSharpLimitFun, hu]
  · rw [sharpInterfaceLimit_of_not_mem hu]
    classical
    simp [homogeneousSharpLimitFun, hu]

/-- Critical-scale phase-transition energy with periodic heterogeneity in the potential part
(`Remark 2.2`, `2026BK.tex`, lines 223–225):
`(ε |log ε|)⁻¹ ∫_0^1 a_pot(t / δ) W(u(t)) dt + |log ε|⁻¹ ∫_0^1 ∫_0^1 |u(s) - u(t)|² / |s - t|²`. -/
def potentialHetEnergyFun (W a_pot : ℝ → ℝ) (δ ε : ℝ) (u : ℝ → ℝ) : EReal :=
  (((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (a_pot (t / δ) * W (u t))) +
    (ENNReal.ofReal |Real.log ε|)⁻¹ *
      MeasureTheory.slobodeckijHalfEnergy 0 1 u : ℝ≥0∞) : EReal)

theorem potentialHetEnergyFun_def (W a_pot : ℝ → ℝ) (δ ε : ℝ) :
    potentialHetEnergyFun W a_pot δ ε = fun u : ℝ → ℝ ↦
      (((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
          (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (a_pot (t / δ) * W (u t))) +
        (ENNReal.ofReal |Real.log ε|)⁻¹ *
          MeasureTheory.slobodeckijHalfEnergy 0 1 u : ℝ≥0∞) : EReal) := by
  rfl

@[simp, grind =]
theorem potentialHetEnergyFun_apply (W a_pot : ℝ → ℝ) (δ ε : ℝ) (u : ℝ → ℝ) :
    potentialHetEnergyFun W a_pot δ ε u =
      (((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
          (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (a_pot (t / δ) * W (u t))) +
        (ENNReal.ofReal |Real.log ε|)⁻¹ *
          MeasureTheory.slobodeckijHalfEnergy 0 1 u : ℝ≥0∞) : EReal) := by
  rfl

/-- Potential-heterogeneous critical-scale functional on `Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
def potentialHetEnergy (W a_pot : ℝ → ℝ) (δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : EReal :=
  potentialHetEnergyFun W a_pot δ ε u

theorem potentialHetEnergy_def (W a_pot : ℝ → ℝ) (δ ε : ℝ) :
    potentialHetEnergy W a_pot δ ε =
      fun u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦
        potentialHetEnergyFun W a_pot δ ε u := by
  rfl

@[simp, grind =]
theorem potentialHetEnergy_apply (W a_pot : ℝ → ℝ) (δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    potentialHetEnergy W a_pot δ ε u = potentialHetEnergyFun W a_pot δ ε u := by
  rfl

private lemma isDoubleWellPotential_const_mul {W : ℝ → ℝ} (hW : IsDoubleWellPotential W)
    {c : ℝ} (hc : 0 < c) :
    IsDoubleWellPotential (fun x ↦ c * W x) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hgrow⟩ := hW.growth
  refine ⟨continuous_const.mul hW.continuous, fun x ↦ mul_nonneg hc.le (hW.nonneg x),
    ⟨c * c₁, mul_pos hc hc₁, c * c₂, mul_pos hc hc₂, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hgrow x) hc.le
    linarith
  · rw [mul_eq_zero, or_iff_right hc.ne']
    exact hW.eq_zero_iff x

private lemma isCriticalOscillationScale_id : IsCriticalOscillationScale id 1 := by
  refine ⟨tendsto_id, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact (div_self (Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne)).symm

private lemma potentialHetEnergy_sandwich {W a_pot : ℝ → ℝ} {α_p β_p : ℝ}
    (ha_pot : IsPotentialHeterogeneity a_pot α_p β_p) (δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    criticalEnergy (fun x ↦ α_p * W x) (fun _ _ ↦ 1) ε ε u ≤
        potentialHetEnergy W a_pot δ ε u ∧
      potentialHetEnergy W a_pot δ ε u ≤
        criticalEnergy (fun x ↦ β_p * W x) (fun _ _ ↦ 1) ε ε u := by
  have hsemi_eq :
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 : ℝ) *
            (‖(u : ℝ → ℝ) t - (u : ℝ → ℝ) s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))) =
        MeasureTheory.slobodeckijHalfEnergy 0 1 u := by
    rw [MeasureTheory.slobodeckijHalfEnergy_def]
    simp only [ENNReal.ofReal_one, one_mul]
  constructor
  · rw [criticalEnergy_def, criticalEnergyFun_def, criticalEnergyOn_def,
      MeasureTheory.slobodeckijTransitionEnergyWeighted_def, hsemi_eq,
      potentialHetEnergy_apply, potentialHetEnergyFun_apply, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine add_le_add (mul_le_mul' le_rfl (lintegral_mono fun t ↦ ?_)) le_rfl
    by_cases hWt : 0 ≤ W (u t)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ha_pot.2.2.2 _).1 hWt)
    · push Not at hWt
      have hα0 : α_p * W (u t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_pot.1.le hWt.le
      rw [ENNReal.ofReal_of_nonpos hα0]
      exact zero_le
  · rw [criticalEnergy_def, criticalEnergyFun_def, criticalEnergyOn_def,
      MeasureTheory.slobodeckijTransitionEnergyWeighted_def, hsemi_eq,
      potentialHetEnergy_apply, potentialHetEnergyFun_apply, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine add_le_add (mul_le_mul' le_rfl (lintegral_mono fun t ↦ ?_)) le_rfl
    by_cases hWt : 0 ≤ W (u t)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ha_pot.2.2.2 _).2 hWt)
    · push Not at hWt
      have ha_nn : 0 ≤ a_pot (t / δ) := ha_pot.1.le.trans (ha_pot.2.2.2 _).1
      have h0 : a_pot (t / δ) * W (u t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_nn hWt.le
      rw [ENNReal.ofReal_of_nonpos h0]
      exact zero_le

/-- **Remark 2.2 (Filter `Γ`-limit for potential heterogeneities)**: for any double-well potential
`W`, any periodic heterogeneity `a_pot : ℝ → [α_p, β_p]` (`α_p > 0`), and **any** oscillation
scale `δ : ℝ → ℝ`, `potentialHetEnergy W a_pot (δ ε) ε` `Γ`-converges as `ε → 0⁺` in `L²(0, 1)` to
the potential- and oscillation-independent homogeneous functional `homogeneousSharpLimit`
(`8 #S(u)`). -/
theorem tendstoGammaFilter_potentialHetEnergy {W a_pot : ℝ → ℝ} {α_p β_p : ℝ}
    (hW : IsDoubleWellPotential W) (ha_pot : IsPotentialHeterogeneity a_pot α_p β_p)
    (δ : ℝ → ℝ) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ))
      (fun ε ↦ potentialHetEnergy W a_pot (δ ε) ε)
      homogeneousSharpLimit := by
  have hβ_pos : 0 < β_p := ha_pot.1.trans_le ((ha_pot.2.2.2 0).1.trans (ha_pot.2.2.2 0).2)
  have hW_lo := isDoubleWellPotential_const_mul hW ha_pot.1
  have hW_hi := isDoubleWellPotential_const_mul hW hβ_pos
  have hinf₀ := gamma_liminf_filter hW_lo isPeriodicKernel_const_one isCriticalOscillationScale_id
  have hsup₀ := gamma_limsup_filter hW_hi isPeriodicKernel_const_one isCriticalOscillationScale_id
  have hlim_eq : sharpInterfaceLimit (fun _ _ ↦ 1) (effScaleExponent 1) = homogeneousSharpLimit :=
    funext (sharpInterfaceLimit_const_one_eq (effScaleExponent 1))
  rw [hlim_eq] at hinf₀ hsup₀
  refine TauCeti.tendstoGammaFilter_iff.mpr ⟨?_, ?_⟩
  · rw [TauCeti.hasGammaLiminf_iff]
    intro u u_fam hu
    exact (hinf₀.le_liminf hu).trans
      (liminf_le_liminf (Eventually.of_forall fun ε ↦
        (potentialHetEnergy_sandwich ha_pot (δ ε) ε (u_fam ε)).1)
        (by isBoundedDefault) (by isBoundedDefault))
  · rw [TauCeti.hasGammaLimsup_iff]
    intro u
    obtain ⟨u_fam, hu_tend, hu_sup⟩ := hsup₀.exists_tendsto_limsup_le u
    refine ⟨u_fam, hu_tend, ?_⟩
    exact (limsup_le_limsup (Eventually.of_forall fun ε ↦
      (potentialHetEnergy_sandwich ha_pot (δ ε) ε (u_fam ε)).2)
      (by isBoundedDefault) (by isBoundedDefault)).trans hu_sup

/-- **Remark 2.2 (Sequential `Γ`-limit for potential heterogeneities)** along any sequence
`ε_n → 0⁺` and arbitrary `δ : ℝ → ℝ`. -/
theorem tendstoGamma_potentialHetEnergy {W a_pot : ℝ → ℝ} {α_p β_p : ℝ} {ε : ℕ → ℝ}
    (hW : IsDoubleWellPotential W) (ha_pot : IsPotentialHeterogeneity a_pot α_p β_p)
    (δ : ℝ → ℝ) (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
    TauCeti.TendstoGamma
      (fun n ↦ potentialHetEnergy W a_pot (δ (ε n)) (ε n))
      homogeneousSharpLimit := by
  have hβ_pos : 0 < β_p := ha_pot.1.trans_le ((ha_pot.2.2.2 0).1.trans (ha_pot.2.2.2 0).2)
  have hW_lo := isDoubleWellPotential_const_mul hW ha_pot.1
  have hW_hi := isDoubleWellPotential_const_mul hW hβ_pos
  have hlim_eq : sharpInterfaceLimit (fun _ _ ↦ 1) (effScaleExponent 1) = homogeneousSharpLimit :=
    funext (sharpInterfaceLimit_const_one_eq (effScaleExponent 1))
  refine TauCeti.tendstoGammaFilter_atTop_iff.mp (TauCeti.tendstoGammaFilter_iff.mpr ⟨?_, ?_⟩)
  · rw [TauCeti.hasGammaLiminf_iff]
    intro u u_seq hu
    have hinf := gamma_liminf_seq hW_lo isPeriodicKernel_const_one hε
      isCriticalOscillationScale_id hu
    rw [hlim_eq] at hinf
    exact hinf.trans (liminf_le_liminf (Eventually.of_forall fun n ↦
      (potentialHetEnergy_sandwich ha_pot (δ (ε n)) (ε n) (u_seq n)).1)
      (by isBoundedDefault) (by isBoundedDefault))
  · rw [TauCeti.hasGammaLimsup_iff]
    intro u
    have hsup := gamma_limsup_atTop hW_hi isPeriodicKernel_const_one
      isCriticalOscillationScale_id hε
    rw [hlim_eq] at hsup
    obtain ⟨u_seq, hu_tend, hu_sup⟩ := hsup.exists_tendsto_limsup_le u
    exact ⟨u_seq, hu_tend, (limsup_le_limsup (Eventually.of_forall fun n ↦
      (potentialHetEnergy_sandwich ha_pot (δ (ε n)) (ε n) (u_seq n)).2)
      (by isBoundedDefault) (by isBoundedDefault)).trans hu_sup⟩

/-- **Compactness for potential-heterogeneous energies (`Remark 2.2`)** along any `ε_n → 0⁺` and
arbitrary `δ_n`. -/
theorem compactness_potentialHetEnergy {W a_pot : ℝ → ℝ} {α_p β_p : ℝ} {δ ε : ℕ → ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hW : IsDoubleWellPotential W) (ha_pot : IsPotentialHeterogeneity a_pot α_p β_p)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hsup : (⨆ n, potentialHetEnergy W a_pot (δ n) (ε n) (u n)) < ⊤) :
    IsCompact (closure (Set.range u)) ∧
      (∃ (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ MeasureTheory.MemBinaryBV 0 1 v) ∧
      (∀ v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        MapClusterPt v atTop u → MeasureTheory.MemBinaryBV 0 1 v) := by
  have hW_lo := isDoubleWellPotential_const_mul hW ha_pot.1
  refine main_compactness (δ := ε) hW_lo isPeriodicKernel_const_one hε ?_
  refine lt_of_le_of_lt (iSup_mono fun n ↦ ?_) hsup
  exact (potentialHetEnergy_sandwich ha_pot (δ n) (ε n) (u n)).1

end PotentialHeterogeneity

/-! ### Intended-domain joint satisfiability and regime-separation witnesses -/

section Witnesses

/-- Prototypical quartic double-well potential `W(x) = (x² - 1)²`. -/
def standardDoubleWell (x : ℝ) : ℝ :=
  (x ^ 2 - 1) ^ 2

theorem standardDoubleWell_def :
    standardDoubleWell = fun x : ℝ ↦ (x ^ 2 - 1) ^ 2 := by
  rfl

@[simp, grind =]
theorem standardDoubleWell_apply (x : ℝ) : standardDoubleWell x = (x ^ 2 - 1) ^ 2 := by
  rfl

/-- `standardDoubleWell` satisfies `(A1)` and `(A2)`. -/
theorem isDoubleWellPotential_standardDoubleWell : IsDoubleWellPotential standardDoubleWell := by
  refine ⟨by rw [standardDoubleWell_def]; fun_prop,
    fun x ↦ by rw [standardDoubleWell_apply]; positivity,
    ⟨1 / 2, by norm_num, 2, by norm_num, fun x ↦ ?_⟩,
    fun x ↦ ?_⟩
  · rw [standardDoubleWell_apply]
    have hsq : 0 ≤ (x ^ 2 - 5 / 4) ^ 2 := sq_nonneg _
    nlinarith
  · rw [standardDoubleWell_apply, sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]
    tauto

/-- Non-constant symmetric `1`-periodic kernel
`a(s, t) = 1 + sin²(π s) + sin²(π t) ∈ [1, 3]`, achieving strict separation between its diagonal
minimum `a_min = 1` and its unit-square mean `ā = 2`. -/
def oscillatoryKernel (s t : ℝ) : ℝ :=
  1 + Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2

theorem oscillatoryKernel_def :
    oscillatoryKernel = fun s t : ℝ ↦
      1 + Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2 := by
  rfl

@[simp, grind =]
theorem oscillatoryKernel_apply (s t : ℝ) :
    oscillatoryKernel s t = 1 + Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2 := by
  rfl

/-- `oscillatoryKernel` satisfies assumption `(A3)` on `[1, 3]`. -/
theorem isPeriodicKernel_oscillatoryKernel : IsPeriodicKernel oscillatoryKernel 1 3 := by
  have hper_sin_sq : Function.Periodic (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ 2) 1 := fun x ↦ by
    dsimp only
    rw [mul_add, mul_one, Real.sin_add_pi, neg_sq]
  refine ⟨zero_lt_one, ?_, fun s t ↦ ?_, fun t s ↦ ?_, fun s t ↦ ?_, fun s t ↦ ⟨?_, ?_⟩⟩
  · have heq : Function.uncurry oscillatoryKernel =
        fun p : ℝ × ℝ ↦ 1 + Real.sin (Real.pi * p.1) ^ 2 + Real.sin (Real.pi * p.2) ^ 2 := by
      ext ⟨s, t⟩; simp [oscillatoryKernel_apply]
    rw [heq]; fun_prop
  · simp only [oscillatoryKernel_apply]; ring
  · simp only [oscillatoryKernel_apply, hper_sin_sq s]
  · simp only [oscillatoryKernel_apply, hper_sin_sq t]
  · simp only [oscillatoryKernel_apply]
    linarith [sq_nonneg (Real.sin (Real.pi * s)), sq_nonneg (Real.sin (Real.pi * t))]
  · simp only [oscillatoryKernel_apply]
    linarith [Real.sin_sq_le_one (Real.pi * s), Real.sin_sq_le_one (Real.pi * t)]

/-- Exact diagonal minimum `kernelDiagMin oscillatoryKernel = 1`. -/
theorem kernelDiagMin_oscillatoryKernel : kernelDiagMin oscillatoryKernel = 1 := by
  apply le_antisymm
  · calc kernelDiagMin oscillatoryKernel
        ≤ oscillatoryKernel 0 0 := isPeriodicKernel_oscillatoryKernel.kernelDiagMin_le 0
      _ = 1 := by simp [oscillatoryKernel_apply]
  · exact isPeriodicKernel_oscillatoryKernel.alpha_le_kernelDiagMin

private lemma integral_sin_pi_sq :
    (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) ^ 2) = 1 / 2 := by
  have hid : ∀ s : ℝ, Real.sin (Real.pi * s) ^ 2 =
      (1 : ℝ) / 2 - (1 / 2) * Real.cos (2 * Real.pi * s) := fun s ↦ by
    have hcos := Real.cos_two_mul (Real.pi * s)
    rw [show 2 * (Real.pi * s) = 2 * Real.pi * s by ring] at hcos
    linarith [Real.sin_sq_add_cos_sq (Real.pi * s)]
  simp_rw [hid]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s / 2 - Real.sin (2 * Real.pi * s) / (4 * Real.pi))
        ((1 : ℝ) / 2 - (1 / 2) * Real.cos (2 * Real.pi * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / 2) ((1 : ℝ) / 2) x := by
      simpa using (hasDerivAt_id' x).div_const 2
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (4 * Real.pi))
        ((1 / 2) * Real.cos (2 * Real.pi * x)) x := by
      have hc : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1)) x :=
        HasDerivAt.sin ((hasDerivAt_id' x).const_mul (2 * Real.pi))
      have hdiv := hc.div_const (4 * Real.pi)
      have heq_d : Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1) / (4 * Real.pi) =
          (1 / 2) * Real.cos (2 * Real.pi * x) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring
      rwa [heq_d] at hdiv
    exact hd1.sub hd2
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (1 : ℝ) / 2 - (1 / 2) * Real.cos (2 * Real.pi * x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_two_pi]

/-- Exact unit-square mean `kernelMean oscillatoryKernel = 2`, strictly larger than
`kernelDiagMin oscillatoryKernel = 1`. -/
theorem kernelMean_oscillatoryKernel : kernelMean oscillatoryKernel = 2 := by
  rw [kernelMean_def]
  have hinner : ∀ s : ℝ, (∫ t in (0 : ℝ)..1, oscillatoryKernel s t) =
      3 / 2 + Real.sin (Real.pi * s) ^ 2 := fun s ↦ by
    simp_rw [oscillatoryKernel_apply]
    have hc : IntervalIntegrable (fun _ : ℝ ↦ 1 + Real.sin (Real.pi * s) ^ 2) volume 0 1 :=
      intervalIntegrable_const
    have hs : IntervalIntegrable (fun t : ℝ ↦ Real.sin (Real.pi * t) ^ 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const, integral_sin_pi_sq]
    simp only [sub_zero, one_smul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, integral_sin_pi_sq]
  simp only [sub_zero, one_smul]
  norm_num

/-- Power oscillation scale `δ(ε) = ε ^ lam₀` (`0` for `ε ≤ 0`). -/
def powerOscillationScale (lam₀ ε : ℝ) : ℝ :=
  if 0 < ε then ε ^ lam₀ else 0

theorem powerOscillationScale_def (lam₀ : ℝ) :
    powerOscillationScale lam₀ = fun ε : ℝ ↦ if 0 < ε then ε ^ lam₀ else 0 := by
  rfl

@[simp, grind =]
theorem powerOscillationScale_apply (lam₀ ε : ℝ) :
    powerOscillationScale lam₀ ε = if 0 < ε then ε ^ lam₀ else 0 := by
  rfl

/-- For every `lam₀ > 0`, `powerOscillationScale lam₀` satisfies `IsCriticalOscillationScale` with
logarithmic exponent `lam₀`. -/
theorem isCriticalOscillationScale_powerOscillationScale {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    IsCriticalOscillationScale (powerOscillationScale lam₀) lam₀ := by
  refine ⟨?_, ?_⟩
  · refine (tendsto_rpow_nhdsGT_zero tendsto_id hlam₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < ε := hε
    rw [powerOscillationScale_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hpos).elim]
    rfl
  · refine (tendsto_log_rpow_div_log (θ := lam₀) tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < ε := hε
    rw [powerOscillationScale_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hpos).elim]
    rfl

/-- Inverse-logarithmic oscillation scale `δ(ε) = 1 / (|log ε| + 1)` witnessing the sub-critical
regime `λ₀ = 0`. -/
def invLogOscillationScale (ε : ℝ) : ℝ :=
  1 / (|Real.log ε| + 1)

theorem invLogOscillationScale_def :
    invLogOscillationScale = fun ε : ℝ ↦ 1 / (|Real.log ε| + 1) := by
  rfl

@[simp, grind =]
theorem invLogOscillationScale_apply (ε : ℝ) :
    invLogOscillationScale ε = 1 / (|Real.log ε| + 1) := by
  rfl

/-- `invLogOscillationScale` satisfies `IsCriticalOscillationScale` with `λ₀ = 0`. -/
theorem isCriticalOscillationScale_invLogOscillationScale :
    IsCriticalOscillationScale invLogOscillationScale 0 := by
  have hatTop : Tendsto (fun ε : ℝ ↦ |Real.log ε| + 1) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_abs_log_atTop tendsto_id).atTop_add tendsto_const_nhds
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨by
        rw [invLogOscillationScale_def]
        exact tendsto_const_nhds.div_atTop hatTop,
      Eventually.of_forall fun ε ↦ by
        rw [mem_Ioi, invLogOscillationScale_apply]; positivity⟩, ?_⟩
  have hzero : Tendsto (fun ε : ℝ ↦ Real.log (|Real.log ε| + 1) / |Real.log ε|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun ε : ℝ ↦ Real.log (|Real.log ε| + 1) / (|Real.log ε| + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := hcomp.comp hatTop
    have h2 : Tendsto (fun ε : ℝ ↦ (|Real.log ε| + 1) / |Real.log ε|)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) := by
      refine (tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_abs_log_atTop tendsto_id))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hne : |Real.log ε| ≠ 0 :=
        abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne)
      simp [add_div, hne]
    simpa using (h1.mul h2).congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hpos : 0 < |Real.log ε| + 1 := by positivity
      field_simp [hpos.ne'])
  refine hzero.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε.2
  rw [invLogOscillationScale_apply, one_div, Real.log_inv, abs_of_neg hlog_neg]
  ring

/-- Midpoint step function `t ↦ if t < 1 / 2 then -1 else 1` as an element of
`Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
def midpointStepLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_of_isBinaryValued
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
    ((MeasureTheory.memBinaryBV_iff 0 1 _).mp
      (MeasureTheory.memBinaryBV_singleStep 0 1 (1 / 2))).2).toLp
    (fun t : ℝ ↦ if t < 1 / 2 then -1 else 1)

/-- `midpointStepLp` belongs to `BV((0, 1); {-1, 1})` and has a single jump at `1 / 2`. -/
theorem memBinaryBV_midpointStepLp :
    MeasureTheory.MemBinaryBV 0 1 midpointStepLp ∧
      MeasureTheory.binaryJumpSet 0 1 midpointStepLp = {1 / 2} := by
  have hae : (midpointStepLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun t : ℝ ↦ if t < 1 / 2 then -1 else 1) :=
    MemLp.coeFn_toLp _
  refine ⟨(MeasureTheory.memBinaryBV_singleStep 0 1 (1 / 2)).congr_ae hae.symm, ?_⟩
  rw [MeasureTheory.binaryJumpSet_congr_ae hae,
    MeasureTheory.binaryJumpSet_singleStep ⟨by norm_num, by norm_num⟩]

/-- **Joint non-vacuity and scale-coexistence witness**: `standardDoubleWell`, `oscillatoryKernel`,
and `midpointStepLp` simultaneously satisfy all hypotheses of `main_theorem` across all three
critical-scale regimes (`λ₀ = 0`, `λ₀ = 1 / 2`, and `λ₀ = 2`), yielding the three strictly
distinct sharp-interface `Γ`-limit energies `8`, `12`, and `16`. -/
theorem intended_domain_joint_witness :
    IsDoubleWellPotential standardDoubleWell ∧
      IsPeriodicKernel oscillatoryKernel 1 3 ∧
      MeasureTheory.MemBinaryBV 0 1 midpointStepLp ∧
      TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ))
        (fun ε ↦ criticalEnergy standardDoubleWell oscillatoryKernel
          (invLogOscillationScale ε) ε)
        (sharpInterfaceLimit oscillatoryKernel (effScaleExponent 0)) ∧
      TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ))
        (fun ε ↦ criticalEnergy standardDoubleWell oscillatoryKernel
          (powerOscillationScale (1 / 2) ε) ε)
        (sharpInterfaceLimit oscillatoryKernel (effScaleExponent (1 / 2))) ∧
      TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ))
        (fun ε ↦ criticalEnergy standardDoubleWell oscillatoryKernel
          (powerOscillationScale 2 ε) ε)
        (sharpInterfaceLimit oscillatoryKernel (effScaleExponent 2)) ∧
      sharpInterfaceLimit oscillatoryKernel (effScaleExponent 0) midpointStepLp = 8 ∧
      sharpInterfaceLimit oscillatoryKernel (effScaleExponent (1 / 2)) midpointStepLp = 12 ∧
      sharpInterfaceLimit oscillatoryKernel (effScaleExponent 2) midpointStepLp = 16 := by
  obtain ⟨hbv, hjump⟩ := memBinaryBV_midpointStepLp
  have hcard : ((MeasureTheory.binaryJumpSet 0 1 midpointStepLp).card : ℝ) = 1 := by
    rw [hjump]; simp
  have heval : ∀ lam₀ : ℝ,
      sharpInterfaceLimit oscillatoryKernel (effScaleExponent lam₀) midpointStepLp =
        ((8 * (1 + min lam₀ 1) : ℝ) : EReal) := fun lam₀ ↦ by
    rw [sharpInterfaceLimit_of_mem hbv, hcard, mul_one, effectiveSurfaceDensity_def,
      effScaleExponent_def, kernelDiagMin_oscillatoryKernel, kernelMean_oscillatoryKernel]
    congr 1; ring
  refine ⟨isDoubleWellPotential_standardDoubleWell,
    isPeriodicKernel_oscillatoryKernel,
    hbv,
    main_tendstoGammaFilter isDoubleWellPotential_standardDoubleWell
      isPeriodicKernel_oscillatoryKernel isCriticalOscillationScale_invLogOscillationScale,
    main_tendstoGammaFilter isDoubleWellPotential_standardDoubleWell
      isPeriodicKernel_oscillatoryKernel
      (isCriticalOscillationScale_powerOscillationScale (by norm_num)),
    main_tendstoGammaFilter isDoubleWellPotential_standardDoubleWell
      isPeriodicKernel_oscillatoryKernel
      (isCriticalOscillationScale_powerOscillationScale (by norm_num)),
    ?_, ?_, ?_⟩
  · rw [heval 0, min_eq_left zero_le_one]; norm_num; rfl
  · rw [heval (1 / 2), min_eq_left (by norm_num)]; norm_num; rfl
  · rw [heval 2, min_eq_right (by norm_num)]; norm_num; rfl

end Witnesses

end Papers.arxiv_2606_08134

end
