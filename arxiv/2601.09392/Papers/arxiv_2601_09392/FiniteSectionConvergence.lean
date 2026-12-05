module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky, "The
   wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
   operator", arXiv:2601.09392, https://arxiv.org/abs/2601.09392. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky,
"The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
operator", arXiv:2601.09392 (v3), https://arxiv.org/abs/2601.09392. Original paper copyright (c)
2026 Albrecht Böttcher, Ilya M. Spitkovsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09392/README.md.
-/

public import Papers.arxiv_2601_09392.OneShiftedOperators
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import PaperLib.Analysis.Fredholm.EssentialSpectrum

/-!
# Finite-Section Hausdorff Spectral Convergence for Self-Adjoint Compact Perturbations

This module establishes the self-adjoint finite-section spectral convergence theorem
`tendsto_hausdorffDist_truncSection_of_compact_pert` used for both **Theorem 4**
(Section 3, convergent-angle one-shifted pairs on arbitrary $n \times n$ truncations) and
**Equation (8)** (Section 4, two-angle one-shifted pairs on $2n \times 2n$
truncations) in Böttcher--Spitkovsky (`arXiv:2601.09392v3`).

## Main declarations

* `Papers.arxiv_2601_09392.tendsto_hausdorffDist_truncSection_of_compact_pert`: Hausdorff
  convergence $\mathrm{hausdorffDist}(\sigma_{\mathbb{R}}(P_{N_n} T P_{N_n}),
  \sigma_{\mathbb{R}}(T) \cup \sigma_{\mathbb{R}}(\widetilde{T}_0)) \to 0$ for a self-adjoint
  compact perturbation $T = T_0 + K$ on `ℓ²(ℕ, ℂ)` whose unperturbed sections satisfy
  $R_n (P_{N_n} T_0 P_{N_n}) R_n = P_{N_n} \widetilde{T}_0 P_{N_n}$ with weakly null reversed
  tails and bounded boundary spillover.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace lp

namespace Papers.arxiv_2601_09392

section Helpers

private lemma mem_spectrum_real_iff_complex_lp'' (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (μ : ℝ) :
    μ ∈ spectrum ℝ T ↔ (μ : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have hsmul : (μ : ℝ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = (μ : ℂ) • 1 := by ext x; rfl
  rw [hsmul]

private lemma exists_norm_sub_lt_of_mem_spectrum_real'' {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hT : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ∈ spectrum ℝ T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℓ²(ℕ, ℂ), v ≠ 0 ∧ ‖(T - (μ : ℂ) • 1) v‖ < δ * ‖v‖ := by
  by_contra! hbound
  set S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := T - (μ : ℂ) • 1
  have hSsa : IsSelfAdjoint S := by
    simp [S, isSelfAdjoint_iff, hT.star_eq]
  have hinj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]; intro v hv
    by_contra hv0; have h1 := hbound v hv0; rw [hv, norm_zero] at h1
    linarith [mul_pos hδ (norm_pos_iff.mpr hv0)]
  have hclosed : IsClosed (Set.range S) := by
    rw [← isSeqClosed_iff_isClosed]; rintro u y hu hlim
    choose x hx using hu
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      by_cases hmn : x m - x n = 0
      · rw [dist_eq_norm, hmn, norm_zero]; exact hε
      · have h1 : δ * dist (x m) (x n) ≤ dist (u m) (u n) := by
          rw [dist_eq_norm, dist_eq_norm, ← hx m, ← hx n, ← map_sub]
          exact hbound (x m - x n) hmn
        exact (mul_lt_mul_iff_of_pos_left hδ).mp (lt_of_le_of_lt h1 (hN m hm n hn))
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨v, tendsto_nhds_unique ((S.continuous.tendsto v).comp hv) ?_⟩
    simpa [Function.comp_def, hx] using hlim
  have horth : (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have h1 : ⟪S (S y), y⟫_ℂ = 0 := hy (S (S y)) ⟨S y, rfl⟩
    have hSy0 : S y = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have h2 : ⟪S y, S y⟫_ℂ = ⟪y, S (S y)⟫_ℂ := by
        calc ⟪S y, S y⟫_ℂ = ⟪y, adjoint S (S y)⟫_ℂ := (adjoint_inner_right S y (S y)).symm
          _ = ⟪y, S (S y)⟫_ℂ := by rw [hSsa.adjoint_eq]
      rw [h2, ← inner_conj_symm, h1, map_zero]
    exact hinj (hSy0.trans (map_zero S).symm)
  have htop : LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ⊤ := by
    have hcl : IsClosed (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) : Set (ℓ²(ℕ, ℂ))) := hclosed
    have : CompleteSpace (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))) := hcl.completeSpace_coe
    have hbot : (⊥ : Submodule ℂ (ℓ²(ℕ, ℂ)))ᗮ = ⊤ := by ext z; simp
    rw [← (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))).orthogonal_orthogonal, horth, hbot]
  have hker : LinearMap.ker (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  let e := ContinuousLinearEquiv.ofBijective S hker htop
  have hunit : IsUnit S :=
    ⟨⟨(e : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)), (e.symm : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)),
      by ext x i; exact congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w i) (e.apply_symm_apply x),
      by ext x i; exact congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w i) (e.symm_apply_apply x)⟩, rfl⟩
  have hunit' : IsUnit ((μ : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) - T) := by
    simpa [S] using hunit.neg
  rw [mem_spectrum_real_iff_complex_lp'', spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ hunit'

private lemma injective_sub_smul_of_not_mem_spectrum_real'' {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    {μ : ℝ} (hμ : μ ∉ spectrum ℝ T) :
    Function.Injective (T - (μ : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))) := by
  have hnot_c : (μ : ℂ) ∉ spectrum ℂ T :=
    fun h ↦ hμ ((mem_spectrum_real_iff_complex_lp'' T μ).mpr h)
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot_c
  have hu' : IsUnit (T - (μ : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))) := by
    have : T - (μ : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = -((μ : ℂ) • 1 - T) := by abel
    rw [this]; exact hnot_c.neg
  obtain ⟨v, hv⟩ := hu'
  have hinv : v.inv * (v : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = 1 := v.inv_mul
  intro x y hxy
  have h1 := congrArg (fun f : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) ↦ (v.inv * f) x) hv
  have h2 := congrArg (fun f : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) ↦ (v.inv * f) y) hv
  rw [hinv] at h1 h2
  change x = (v.inv * (T - (μ : ℂ) • 1)) x at h1
  change y = (v.inv * (T - (μ : ℂ) • 1)) y at h2
  rw [h1, h2]
  exact congrArg (v.inv : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) hxy

private lemma memℓp_two_iff_summable_norm_sq' {f : ℕ → ℂ} :
    Memℓp f 2 ↔ Summable fun i : ℕ ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; norm_cast

private lemma lp_norm_sq_eq_tsum' (x : ℓ²(ℕ, ℂ)) : ‖x‖ ^ 2 = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  exact_mod_cast lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private noncomputable def coordDiagTower' {u : ℕ → ℓ²(ℕ, ℂ)} {C : ℝ}
    (hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (χ : ℕ → ℕ) (z : ℂ), StrictMono χ ∧ z ∈ Metric.closedBall (0 : ℂ) C ∧
        Tendsto (fun k ↦ u (ψ (χ k)) m) atTop (𝓝 z)) :
    ℕ → Σ' (ψ : ℕ → ℕ), StrictMono ψ
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 =>
    let prev := coordDiagTower' hstep m
    let ex := hstep m prev.1 prev.2
    ⟨prev.1 ∘ ex.choose, prev.2.comp ex.choose_spec.choose_spec.1⟩

private lemma exists_subseq_coord_tendsto' {u : ℕ → ℓ²(ℕ, ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ k, ‖u k‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u₀ : ℓ²(ℕ, ℂ)), StrictMono φ ∧ ‖u₀‖ ≤ C ∧
      ∀ i : ℕ, Tendsto (fun k ↦ u (φ k) i) atTop (𝓝 (u₀ i)) := by
  have hcoord_mem (k i : ℕ) : u k i ∈ Metric.closedBall (0 : ℂ) C := by
    rw [mem_closedBall_zero_iff]
    exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u k) i).trans (hbdd k)
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (χ : ℕ → ℕ) (z : ℂ), StrictMono χ ∧ z ∈ Metric.closedBall (0 : ℂ) C ∧
        Tendsto (fun k ↦ u (ψ (χ k)) m) atTop (𝓝 z) := by
    intro m ψ _
    obtain ⟨z, hz_mem, χ, hχ_mono, hχ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) C).tendsto_subseq (fun k ↦ hcoord_mem (ψ k) m)
    exact ⟨χ, z, hχ_mono, hz_mem, hχ_lim⟩
  let tower := coordDiagTower' hstep
  let zlim : ℕ → ℂ := fun m ↦ (hstep m (tower m).1 (tower m).2).choose_spec.choose
  have hzlim_tendsto (m : ℕ) :
      Tendsto (fun k ↦ u ((tower (m + 1)).1 k) m) atTop (𝓝 (zlim m)) :=
    (hstep m (tower m).1 (tower m).2).choose_spec.choose_spec.2.2
  have hsub_le : ∀ (m d : ℕ), ∃ (g : ℕ → ℕ),
      StrictMono g ∧ (tower (m + d)).1 = (tower m).1 ∘ g := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨g, hg_mono, hg_eq⟩ := ih
      let ex := hstep (m + d) (tower (m + d)).1 (tower (m + d)).2
      refine ⟨g ∘ ex.choose, hg_mono.comp ex.choose_spec.choose_spec.1, ?_⟩
      change (coordDiagTower' hstep (m + d + 1)).1 = (tower m).1 ∘ (g ∘ ex.choose)
      rw [coordDiagTower']
      exact congrArg (· ∘ ex.choose) hg_eq
  let φ : ℕ → ℕ := fun k ↦ (tower (k + 1)).1 k
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    obtain ⟨g, hg_mono, hg_eq⟩ := hsub_le (a + 1) (d + 1)
    have hidx : a + 1 + (d + 1) = a + d + 1 + 1 := by omega
    have h1 : φ (a + d + 1) = (tower (a + 1)).1 (g (a + d + 1)) := by
      dsimp [φ]; rw [← hidx, hg_eq]; rfl
    rw [h1]
    exact (tower (a + 1)).2 (lt_of_lt_of_le (by omega : a < a + d + 1) (hg_mono.id_le _))
  have hφ_lim (m : ℕ) : Tendsto (fun k ↦ u (φ k) m) atTop (𝓝 (zlim m)) := by
    have hzm := hzlim_tendsto m
    rw [Metric.tendsto_atTop] at hzm ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hzm ε hε
    refine ⟨max N m, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_max_le_right hk)
    obtain ⟨g, hg_mono, hg_eq⟩ := hsub_le (m + 1) d
    have hidx : m + 1 + d = m + d + 1 := by omega
    have h1 : φ (m + d) = (tower (m + 1)).1 (g (m + d)) := by
      dsimp [φ]; rw [← hidx, hg_eq]; rfl
    rw [h1]
    exact hN (g (m + d)) ((le_of_max_le_left hk).trans (hg_mono.id_le _))
  have hsum_part (M : ℕ) : ∑ i ∈ Finset.range M, ‖zlim i‖ ^ 2 ≤ C ^ 2 := by
    have hlim_sum : Tendsto (fun k ↦ ∑ i ∈ Finset.range M, ‖u (φ k) i‖ ^ 2) atTop
        (𝓝 (∑ i ∈ Finset.range M, ‖zlim i‖ ^ 2)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((continuous_norm.tendsto _).comp (hφ_lim M) |>.pow 2)
    refine le_of_tendsto' hlim_sum fun k ↦ ?_
    have h1 : ∑ i ∈ Finset.range M, ‖u (φ k) i‖ ^ 2 ≤ ∑' i : ℕ, ‖u (φ k) i‖ ^ 2 :=
      (memℓp_two_iff_summable_norm_sq'.mp (lp.memℓp _)).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    have h2 : ∑' i : ℕ, ‖u (φ k) i‖ ^ 2 = ‖u (φ k)‖ ^ 2 := (lp_norm_sq_eq_tsum' (u (φ k))).symm
    exact h1.trans (h2.le.trans (pow_le_pow_left₀ (norm_nonneg _) (hbdd (φ k)) 2))
  have hsummable : Summable fun i : ℕ ↦ ‖zlim i‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_part
  let u₀ : ℓ²(ℕ, ℂ) := ⟨zlim, memℓp_two_iff_summable_norm_sq'.mpr hsummable⟩
  have hu₀_norm : ‖u₀‖ ≤ C := by
    rw [← Real.sqrt_sq (norm_nonneg u₀), ← Real.sqrt_sq hC]
    refine Real.sqrt_le_sqrt ?_
    rw [lp_norm_sq_eq_tsum' u₀]
    exact hsummable.tsum_le_of_sum_range_le hsum_part
  exact ⟨φ, u₀, hφ_mono, hu₀_norm, hφ_lim⟩

private lemma tendsto_inner_zero_of_bounded_coord_tendsto_zero' {u : ℕ → ℓ²(ℕ, ℂ)} {C : ℝ}
    (hC : 0 ≤ C) (hbdd : ∀ k, ‖u k‖ ≤ C) (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u k i) atTop (𝓝 0))
    (z : ℓ²(ℕ, ℂ)) :
    Tendsto (fun k ↦ ⟪u k, z⟫_ℂ) atTop (𝓝 0) := by
  have hfin_lim_all : ∀ M : ℕ, Tendsto
      (fun k ↦ ∑ i ∈ Finset.range M, inner ℂ (u k i) (z i)) atTop (𝓝 0) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      simp only [Finset.sum_range_succ]
      have h0 : (0 : ℂ) = 0 + 0 := by ring
      rw [h0]
      refine ih.add ?_
      have h1 : Tendsto (fun k ↦ starRingEnd ℂ (u k M) * z M) atTop (𝓝 (starRingEnd ℂ 0 * z M)) :=
        ((Complex.continuous_conj.tendsto 0).comp (hcoord M)).mul_const (z M)
      simpa [RCLike.inner_apply, mul_comm] using h1
  have hsum_P_all : ∀ M : ℕ, truncProjection M z = ∑ i ∈ Finset.range M, lp.single 2 i (z i) := by
    intro M
    apply lp.ext; ext j
    rw [truncProjection_apply]
    have hfin : (∑ i ∈ Finset.range M, lp.single (p := 2) i (z i)) j =
        ∑ i ∈ Finset.range M, (lp.single (p := 2) i (z i)) j := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih]
    rw [hfin]
    simp only [lp.single_apply]
    by_cases hj : j < M
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro b hb; rw [Finset.mem_range] at hb
      simp [show b ≠ j by omega]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hPz : Tendsto (fun M : ℕ ↦ ‖truncProjection M z - z‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (tendsto_truncProjection z))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hPz (ε / (2 * (C + 1))) (by positivity)
  have htail_norm : ‖truncProjection M z - z‖ < ε / (2 * (C + 1)) := by
    have h1 := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hfin_lim_all M) (ε / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have hsplit : ⟪u k, z⟫_ℂ = ⟪u k, truncProjection M z⟫_ℂ - ⟪u k, truncProjection M z - z⟫_ℂ := by
    rw [← inner_sub_right]; congr 1; abel
  have hfin_eq : ⟪u k, truncProjection M z⟫_ℂ = ∑ i ∈ Finset.range M, inner ℂ (u k i) (z i) := by
    rw [hsum_P_all M, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lp.inner_single_right]
  rw [hsplit, hfin_eq]
  have h1 : ‖∑ i ∈ Finset.range M, inner ℂ (u k i) (z i)‖ < ε / 2 := by
    have h' := hN k hk
    rwa [dist_zero_right] at h'
  have h2 : ‖⟪u k, truncProjection M z - z⟫_ℂ‖ < ε / 2 := by
    calc
      ‖⟪u k, truncProjection M z - z⟫_ℂ‖ ≤ ‖u k‖ * ‖truncProjection M z - z‖ :=
        norm_inner_le_norm _ _
      _ ≤ C * ‖truncProjection M z - z‖ :=
        mul_le_mul_of_nonneg_right (hbdd k) (norm_nonneg _)
      _ ≤ (C + 1) * ‖truncProjection M z - z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left htail_norm (by linarith)
      _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  exact (norm_sub_le _ _).trans_lt (by linarith)

private lemma tendsto_compact_zero_of_coord_tendsto_zero' {K : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hK : IsCompactOperator K) {u : ℕ → ℓ²(ℕ, ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ k, ‖u k‖ ≤ C) (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ u k i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ K (u k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  by_contra! hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ dist (K (u k)) 0 := by
    rw [Filter.frequently_atTop]
    intro N; obtain ⟨k, hk, hdist⟩ := hfreq N; exact ⟨k, hk, hdist⟩
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := extraction_of_frequently_atTop hfreq'
  have hmem (k : ℕ) : K (u (φ k)) ∈ closure (K '' Metric.closedBall 0 C) :=
    subset_closure ⟨u (φ k), mem_closedBall_zero_iff.mpr (hbdd (φ k)), rfl⟩
  obtain ⟨w, _, ψ, hψ_mono, hψ_lim⟩ :=
    (hK.isCompact_closure_image_closedBall C).tendsto_subseq hmem
  have hw0 : w = 0 := by
    apply lp.ext; ext i
    have hinner1 : Tendsto (fun k ↦ ⟪K (u (φ (ψ k))), lp.single 2 i 1⟫_ℂ) atTop
        (𝓝 ⟪w, lp.single 2 i 1⟫_ℂ) :=
      Filter.Tendsto.inner hψ_lim tendsto_const_nhds
    have hinner2 : Tendsto (fun k ↦ ⟪K (u (φ (ψ k))), lp.single 2 i 1⟫_ℂ) atTop (𝓝 0) := by
      have heq : (fun k ↦ ⟪K (u (φ (ψ k))), lp.single 2 i 1⟫_ℂ) =
          (fun k ↦ ⟪u (φ (ψ k)), adjoint K (lp.single 2 i 1)⟫_ℂ) :=
        funext fun k ↦ (adjoint_inner_right K _ _).symm
      rw [heq]
      exact tendsto_inner_zero_of_bounded_coord_tendsto_zero' hC
        (fun k ↦ hbdd (φ (ψ k)))
        (fun j ↦ (hcoord j).comp (hφ_mono.comp hψ_mono).tendsto_atTop) _
    have hwi : ⟪w, lp.single 2 i 1⟫_ℂ = 0 := tendsto_nhds_unique hinner1 hinner2
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul] at hwi
    exact star_eq_zero.mp hwi
  rw [hw0] at hψ_lim
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  have h1 := hM M le_rfl
  dsimp only [Function.comp_apply] at h1
  have h2 := hφ_dist (ψ M)
  linarith

private lemma hausdorff_partB_of_compact_pert
    {T T₀ TildeT₀ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hK : IsCompactOperator (T - T₀))
    {N : ℕ → ℕ} (hN_mono : StrictMono N)
    (R : ∀ n, EuclideanSpace ℂ (Fin (N n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N n)))
    (hR_inv : ∀ n x, R n (R n x) = x)
    (hconj : ∀ n,
      (R n).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        truncSection T₀ (N n) ∘L
        (R n).toContinuousLinearEquiv.toContinuousLinearMap =
      truncSection TildeT₀ (N n))
    (hspill : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (μ : ℝ) (x : EuclideanSpace ℂ (Fin (N n))),
      ‖(T₀ - (μ : ℂ) • 1) (truncInclusion (N n) x)‖ ≤
        ‖(truncSection T₀ (N n) - (μ : ℂ) • 1) x‖ +
          C * ∑ j : Fin (min k (N n)),
            ‖R n x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ μ ∈ spectrum ℝ (truncSection T (N n)),
      ∃ lam ∈ spectrum ℝ T ∪ spectrum ℝ TildeT₀, dist μ lam ≤ r := by
  let Λ : Set ℝ := spectrum ℝ T ∪ spectrum ℝ TildeT₀
  let S : ℕ → Set ℝ := fun n ↦ spectrum ℝ (truncSection T (N n))
  by_contra! hnotB
  obtain ⟨φ, hφ_mono, hex⟩ := extraction_of_frequently_atTop hnotB
  choose μ_seq hμ_spec hμ_far using hex
  have hμ_bdd (k : ℕ) : μ_seq k ∈ Metric.closedBall (0 : ℝ) ‖T‖ := by
    rw [mem_closedBall_zero_iff, ← Complex.norm_real]
    have hpos_k : 0 < N (φ (k + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hN_mono (hφ_mono (Nat.lt_succ_self k)))
    have hpos : 0 < N (φ k) := by
      rcases Nat.eq_zero_or_pos (N (φ k)) with h0 | hp
      · exfalso
        have hspec := hμ_spec k
        have : Subsingleton (EuclideanSpace ℂ (Fin (N (φ k)))) := by
          rw [h0]; infer_instance
        have h10 : (1 : EuclideanSpace ℂ (Fin (N (φ k))) →L[ℂ]
            EuclideanSpace ℂ (Fin (N (φ k)))) = 0 := Subsingleton.elim _ _
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, h10, smul_zero] at hspec
        exact hspec ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
      · exact hp
    have : Nonempty (Fin (N (φ k))) := ⟨⟨0, hpos⟩⟩
    have hc : (μ_seq k : ℂ) ∈ spectrum ℂ (truncSection T (N (φ k))) := by
      have h := hμ_spec k
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at h
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      have hsmul : (μ_seq k : ℝ) • (1 : EuclideanSpace ℂ (Fin (N (φ k))) →L[ℂ]
          EuclideanSpace ℂ (Fin (N (φ k)))) = (μ_seq k : ℂ) • 1 := by ext y i; rfl
      rwa [← hsmul]
    exact (spectrum.norm_le_norm_of_mem hc).trans (norm_truncSection_le T (N (φ k)))
  obtain ⟨μ_star, _, ψ₁, hψ₁_mono, hμ_lim⟩ :=
    (isCompact_closedBall (0 : ℝ) ‖T‖).tendsto_subseq hμ_bdd
  have hμ_star_not_mem : μ_star ∉ Λ := by
    intro hmem
    have hlim_dist : Tendsto (fun k ↦ dist (μ_seq (ψ₁ k)) μ_star) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hμ_lim
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim_dist r hr
    have h1 := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    have h2 := hμ_far (ψ₁ K₀) μ_star hmem
    linarith
  have heig : ∀ k : ℕ, ∃ x : EuclideanSpace ℂ (Fin (N (φ (ψ₁ k)))),
      ‖x‖ = 1 ∧ (truncSection T (N (φ (ψ₁ k))) - (μ_seq (ψ₁ k) : ℂ) • 1) x = 0 := by
    intro k
    let mk := N (φ (ψ₁ k))
    let Lk : EuclideanSpace ℂ (Fin mk) →L[ℂ] EuclideanSpace ℂ (Fin mk) :=
      truncSection T mk - (μ_seq (ψ₁ k) : ℂ) • 1
    have hnot_inj : ¬ Function.Injective Lk := by
      intro hinj
      have hsurj : Function.Surjective Lk.toLinearMap :=
        LinearMap.injective_iff_surjective.mp hinj
      let ek := ContinuousLinearEquiv.ofBijective Lk
        (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
      have hunit : IsUnit Lk := by
        refine ⟨⟨(ek : EuclideanSpace ℂ (Fin mk) →L[ℂ] EuclideanSpace ℂ (Fin mk)),
          (ek.symm : EuclideanSpace ℂ (Fin mk) →L[ℂ] EuclideanSpace ℂ (Fin mk)), ?_, ?_⟩, rfl⟩
        · ext y i
          exact congrArg (fun v : EuclideanSpace ℂ (Fin mk) ↦ v i) (ek.apply_symm_apply y)
        · ext y i
          exact congrArg (fun v : EuclideanSpace ℂ (Fin mk) ↦ v i) (ek.symm_apply_apply y)
      have hspec := hμ_spec (ψ₁ k)
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hspec
      have hsmul : (μ_seq (ψ₁ k) : ℝ) • (1 : EuclideanSpace ℂ (Fin mk) →L[ℂ]
          EuclideanSpace ℂ (Fin mk)) = (μ_seq (ψ₁ k) : ℂ) • 1 := by ext y i; rfl
      have hneg : IsUnit ((μ_seq (ψ₁ k) : ℝ) • (1 : EuclideanSpace ℂ (Fin mk) →L[ℂ]
          EuclideanSpace ℂ (Fin mk)) - truncSection T mk) := by
        rw [hsmul]
        have : (μ_seq (ψ₁ k) : ℂ) • (1 : EuclideanSpace ℂ (Fin mk) →L[ℂ]
            EuclideanSpace ℂ (Fin mk)) - truncSection T mk = -Lk := by dsimp [Lk]; abel
        rw [this]; exact hunit.neg
      exact hspec hneg
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
    let d := a - b
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hab_ne
    have hd_ker : Lk d = 0 := by dsimp [d]; rw [map_sub, hab_eq, sub_self]
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    refine ⟨((‖d‖⁻¹ : ℝ) : ℂ) • d, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
        inv_mul_cancel₀ hd_pos.ne']
    · rw [map_smul, hd_ker, smul_zero]
  choose x_seq hx_norm hx_ker using heig
  let idx : ℕ → ℕ := fun k ↦ φ (ψ₁ k)
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ₁_mono
  let u_seq : ℕ → ℓ²(ℕ, ℂ) := fun k ↦ truncInclusion (N (idx k)) (x_seq k)
  have hu_norm (k : ℕ) : ‖u_seq k‖ = 1 := by
    rw [LinearIsometry.norm_map, hx_norm k]
  obtain ⟨ψ₂, u_star, hψ₂_mono, hu_star_bdd, hu_coord⟩ :=
    exists_subseq_coord_tendsto' zero_le_one (fun k ↦ (hu_norm k).le)
  have hu_star_zero : u_star = 0 := by
    apply injective_sub_smul_of_not_mem_spectrum_real'' (fun h ↦ hμ_star_not_mem (Or.inl h))
    rw [map_zero]
    apply lp.ext; ext i
    have hinner_lim1 : Tendsto
        (fun k ↦ ⟪(T - (μ_star : ℂ) • 1) (u_seq (ψ₂ k)), lp.single 2 i 1⟫_ℂ)
        atTop (𝓝 ⟪(T - (μ_star : ℂ) • 1) u_star, lp.single 2 i 1⟫_ℂ) := by
      have heq : (fun k ↦ ⟪(T - (μ_star : ℂ) • 1) (u_seq (ψ₂ k)), lp.single 2 i 1⟫_ℂ) =
          (fun k ↦ ⟪u_seq (ψ₂ k), adjoint (T - (μ_star : ℂ) • 1) (lp.single 2 i 1)⟫_ℂ) :=
        funext fun k ↦ (adjoint_inner_right _ _ _).symm
      rw [heq, ← adjoint_inner_right]
      have hinner0 := tendsto_inner_zero_of_bounded_coord_tendsto_zero'
        (u := fun k ↦ u_seq (ψ₂ k) - u_star) (C := 2) (by norm_num)
        (fun k ↦ (norm_sub_le _ _).trans (by linarith [hu_norm (ψ₂ k), hu_star_bdd]))
        (fun j ↦ by
          have hsub_j : Tendsto (fun k ↦ u_seq (ψ₂ k) j - u_star j) atTop (𝓝 0) := by
            have h' := (hu_coord j).sub_const (u_star j)
            rwa [sub_self] at h'
          exact hsub_j)
        (adjoint (T - (μ_star : ℂ) • 1) (lp.single 2 i 1))
      have hadd := hinner0.add_const
        ⟪u_star, adjoint (T - (μ_star : ℂ) • 1) (lp.single 2 i 1)⟫_ℂ
      rw [zero_add] at hadd
      refine hadd.congr fun k ↦ ?_
      rw [inner_sub_left, sub_add_cancel]
    have hinner_lim2 : Tendsto
        (fun k ↦ ⟪(T - (μ_star : ℂ) • 1) (u_seq (ψ₂ k)), lp.single 2 i 1⟫_ℂ)
        atTop (𝓝 0) := by
      have hev : ∀ᶠ k in atTop,
          ⟪(T - (μ_star : ℂ) • 1) (u_seq (ψ₂ k)), lp.single 2 i 1⟫_ℂ =
            ((μ_seq (ψ₁ (ψ₂ k)) - μ_star : ℝ) : ℂ) * starRingEnd ℂ (u_seq (ψ₂ k) i) := by
        have hN_big : ∀ᶠ k in atTop, i < N (idx (ψ₂ k)) :=
          (hN_mono.comp (hidx_mono.comp hψ₂_mono)).tendsto_atTop.eventually_gt_atTop i
        filter_upwards [hN_big] with k hk
        have hsec0 : (truncSection T (N (idx (ψ₂ k))) (x_seq (ψ₂ k)) -
            (μ_seq (ψ₁ (ψ₂ k)) : ℂ) • x_seq (ψ₂ k)) ⟨i, hk⟩ = 0 := by
          have := congrArg (fun v : EuclideanSpace ℂ (Fin (N (idx (ψ₂ k)))) ↦ v ⟨i, hk⟩)
            (hx_ker (ψ₂ k))
          simpa using this
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, truncSection_apply] at hsec0
        have hdiff : T (u_seq (ψ₂ k)) i =
            (μ_seq (ψ₁ (ψ₂ k)) : ℂ) * u_seq (ψ₂ k) i := by
          have heq_u : u_seq (ψ₂ k) i = x_seq (ψ₂ k) ⟨i, hk⟩ := by simp [u_seq, hk]
          rw [heq_u]; exact sub_eq_zero.mp hsec0
        have hcoord_u : (T - (μ_star : ℂ) • 1) (u_seq (ψ₂ k)) i =
            ((μ_seq (ψ₁ (ψ₂ k)) - μ_star : ℝ) : ℂ) * u_seq (ψ₂ k) i := by
          rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdiff, Complex.ofReal_sub]
          ring
        rw [lp.inner_single_right, RCLike.inner_apply, one_mul, hcoord_u, map_mul,
          Complex.conj_ofReal]
      have hlim_rhs : Tendsto
          (fun k ↦ ((μ_seq (ψ₁ (ψ₂ k)) - μ_star : ℝ) : ℂ) * starRingEnd ℂ (u_seq (ψ₂ k) i))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ ((μ_seq (ψ₁ (ψ₂ k)) - μ_star : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h' : Tendsto (fun k ↦ ((μ_seq (ψ₁ (ψ₂ k)) - μ_star : ℝ) : ℂ)) atTop
              (𝓝 ((μ_star - μ_star : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto _).comp
              ((hμ_lim.comp hψ₂_mono.tendsto_atTop).sub_const μ_star)
          rwa [sub_self, Complex.ofReal_zero] at h'
        simpa using h1.mul ((Complex.continuous_conj.tendsto _).comp (hu_coord i))
      exact hlim_rhs.congr' (hev.mono fun _ h ↦ h.symm)
    have hi0 := tendsto_nhds_unique hinner_lim1 hinner_lim2
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul] at hi0
    exact star_eq_zero.mp hi0
  have hK_u : Tendsto (fun k ↦ (T - T₀) (u_seq (ψ₂ k))) atTop (𝓝 0) := by
    rw [hu_star_zero] at hu_coord
    exact tendsto_compact_zero_of_coord_tendsto_zero' hK zero_le_one
      (fun k ↦ (hu_norm (ψ₂ k)).le) hu_coord
  have hsecT₀_lim : Tendsto (fun k ↦
      ‖(truncSection T₀ (N (idx (ψ₂ k))) - (μ_star : ℂ) • 1) (x_seq (ψ₂ k))‖)
      atTop (𝓝 0) := by
    have h_id (k : ℕ) : (truncSection T₀ (N (idx (ψ₂ k))) - (μ_star : ℂ) • 1) (x_seq (ψ₂ k)) =
        ((truncSection T (N (idx (ψ₂ k))) - (μ_seq (ψ₁ (ψ₂ k)) : ℂ) • 1) (x_seq (ψ₂ k)) -
          truncSection (T - T₀) (N (idx (ψ₂ k))) (x_seq (ψ₂ k))) +
          ((μ_seq (ψ₁ (ψ₂ k)) - μ_star : ℝ) : ℂ) • x_seq (ψ₂ k) := by
      ext j; simp [truncSection_sub, Complex.ofReal_sub]; ring
    refine squeeze_zero (g := fun k ↦ ‖(T - T₀) (u_seq (ψ₂ k))‖ + |μ_seq (ψ₁ (ψ₂ k)) - μ_star|)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [h_id k]
      have hK_sec : ‖truncSection (T - T₀) (N (idx (ψ₂ k))) (x_seq (ψ₂ k))‖ ≤
          ‖(T - T₀) (u_seq (ψ₂ k))‖ := by
        rw [truncSection_def, comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        exact (le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_truncCutoff_le _))
      have hker0 : ‖(truncSection T (N (idx (ψ₂ k))) -
          (μ_seq (ψ₁ (ψ₂ k)) : ℂ) • 1) (x_seq (ψ₂ k))‖ = 0 := by
        rw [hx_ker (ψ₂ k), norm_zero]
      have hsmul_n : ‖((μ_seq (ψ₁ (ψ₂ k)) - μ_star : ℝ) : ℂ) • x_seq (ψ₂ k)‖ =
          |μ_seq (ψ₁ (ψ₂ k)) - μ_star| := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hx_norm (ψ₂ k), mul_one]
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (by linarith [hker0, hK_sec])) hsmul_n.le)
    · have h1 : Tendsto (fun k ↦ ‖(T - T₀) (u_seq (ψ₂ k))‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hK_u
      have h2 : Tendsto (fun k ↦ |μ_seq (ψ₁ (ψ₂ k)) - μ_star|) atTop (𝓝 0) := by
        simpa [Real.dist_eq] using
          tendsto_iff_dist_tendsto_zero.mp (hμ_lim.comp hψ₂_mono.tendsto_atTop)
      simpa using h1.add h2
  let y_seq : ∀ k, EuclideanSpace ℂ (Fin (N (idx (ψ₂ k)))) :=
    fun k ↦ R (idx (ψ₂ k)) (x_seq (ψ₂ k))
  let v_seq : ℕ → ℓ²(ℕ, ℂ) := fun k ↦ truncInclusion (N (idx (ψ₂ k))) (y_seq k)
  have hv_norm (k : ℕ) : ‖v_seq k‖ = 1 := by
    rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, hx_norm (ψ₂ k)]
  have hsecTilde_lim : Tendsto (fun k ↦
      ‖(truncSection TildeT₀ (N (idx (ψ₂ k))) - (μ_star : ℂ) • 1) (y_seq k)‖)
      atTop (𝓝 0) := by
    refine hsecT₀_lim.congr fun k ↦ ?_
    have hc : R (idx (ψ₂ k)) (truncSection T₀ (N (idx (ψ₂ k))) (R (idx (ψ₂ k)) (y_seq k))) =
        truncSection TildeT₀ (N (idx (ψ₂ k))) (y_seq k) :=
      congrArg (fun f ↦ f (y_seq k)) (hconj (idx (ψ₂ k)))
    have h1 : (truncSection TildeT₀ (N (idx (ψ₂ k))) - (μ_star : ℂ) • 1) (y_seq k) =
        R (idx (ψ₂ k)) ((truncSection T₀ (N (idx (ψ₂ k))) - (μ_star : ℂ) • 1)
          (x_seq (ψ₂ k))) := by
      have hsmulR : (μ_star : ℂ) • y_seq k = R (idx (ψ₂ k)) ((μ_star : ℂ) • x_seq (ψ₂ k)) :=
        ((R (idx (ψ₂ k))).toLinearEquiv.map_smul (μ_star : ℂ) (x_seq (ψ₂ k))).symm
      calc
        (truncSection TildeT₀ (N (idx (ψ₂ k))) - (μ_star : ℂ) • 1) (y_seq k) =
            truncSection TildeT₀ (N (idx (ψ₂ k))) (y_seq k) -
              (μ_star : ℂ) • y_seq k := rfl
        _ = R (idx (ψ₂ k)) (truncSection T₀ (N (idx (ψ₂ k))) (R (idx (ψ₂ k)) (y_seq k))) -
              R (idx (ψ₂ k)) ((μ_star : ℂ) • x_seq (ψ₂ k)) := by
            rw [← hc, hsmulR]
        _ = R (idx (ψ₂ k)) ((truncSection T₀ (N (idx (ψ₂ k)))) (x_seq (ψ₂ k)) -
              (μ_star : ℂ) • x_seq (ψ₂ k)) := by
            dsimp [y_seq]; rw [hR_inv, ← map_sub]
        _ = R (idx (ψ₂ k)) ((truncSection T₀ (N (idx (ψ₂ k))) - (μ_star : ℂ) • 1)
              (x_seq (ψ₂ k))) := rfl
    rw [h1, LinearIsometryEquiv.norm_map]
  obtain ⟨ψ₃, v_star, hψ₃_mono, hv_star_bdd, hv_coord⟩ :=
    exists_subseq_coord_tendsto' zero_le_one (fun k ↦ (hv_norm k).le)
  have hv_star_zero : v_star = 0 := by
    apply injective_sub_smul_of_not_mem_spectrum_real'' (fun h ↦ hμ_star_not_mem (Or.inr h))
    rw [map_zero]
    apply lp.ext; ext i
    have hinner_lim1 : Tendsto
        (fun k ↦ ⟪(TildeT₀ - (μ_star : ℂ) • 1) (v_seq (ψ₃ k)), lp.single 2 i 1⟫_ℂ)
        atTop (𝓝 ⟪(TildeT₀ - (μ_star : ℂ) • 1) v_star, lp.single 2 i 1⟫_ℂ) := by
      have heq : (fun k ↦ ⟪(TildeT₀ - (μ_star : ℂ) • 1) (v_seq (ψ₃ k)), lp.single 2 i 1⟫_ℂ) =
          (fun k ↦ ⟪v_seq (ψ₃ k), adjoint (TildeT₀ - (μ_star : ℂ) • 1) (lp.single 2 i 1)⟫_ℂ) :=
        funext fun k ↦ (adjoint_inner_right _ _ _).symm
      rw [heq, ← adjoint_inner_right]
      have hinner0 := tendsto_inner_zero_of_bounded_coord_tendsto_zero'
        (u := fun k ↦ v_seq (ψ₃ k) - v_star) (C := 2) (by norm_num)
        (fun k ↦ (norm_sub_le _ _).trans (by linarith [hv_norm (ψ₃ k), hv_star_bdd]))
        (fun j ↦ by
          have hsub_j : Tendsto (fun k ↦ v_seq (ψ₃ k) j - v_star j) atTop (𝓝 0) := by
            have h' := (hv_coord j).sub_const (v_star j)
            rwa [sub_self] at h'
          exact hsub_j)
        (adjoint (TildeT₀ - (μ_star : ℂ) • 1) (lp.single 2 i 1))
      have hadd := hinner0.add_const
        ⟪v_star, adjoint (TildeT₀ - (μ_star : ℂ) • 1) (lp.single 2 i 1)⟫_ℂ
      rw [zero_add] at hadd
      refine hadd.congr fun k ↦ ?_
      rw [inner_sub_left, sub_add_cancel]
    have hinner_lim2 : Tendsto
        (fun k ↦ ⟪(TildeT₀ - (μ_star : ℂ) • 1) (v_seq (ψ₃ k)), lp.single 2 i 1⟫_ℂ)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hN_big : ∀ᶠ k in atTop, i < N (idx (ψ₂ (ψ₃ k))) :=
        (hN_mono.comp (hidx_mono.comp (hψ₂_mono.comp hψ₃_mono))).tendsto_atTop.eventually_gt_atTop i
      have hev : ∀ᶠ k in atTop,
          ‖⟪(TildeT₀ - (μ_star : ℂ) • 1) (v_seq (ψ₃ k)), lp.single 2 i 1⟫_ℂ‖ ≤
            ‖(truncSection TildeT₀ (N (idx (ψ₂ (ψ₃ k)))) - (μ_star : ℂ) • 1) (y_seq (ψ₃ k))‖ := by
        filter_upwards [hN_big] with k hk
        rw [lp.inner_single_right, RCLike.inner_apply, one_mul,
          sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hcoord_eq : TildeT₀ (v_seq (ψ₃ k)) i - (μ_star : ℂ) * v_seq (ψ₃ k) i =
            (truncSection TildeT₀ (N (idx (ψ₂ (ψ₃ k)))) - (μ_star : ℂ) • 1)
              (y_seq (ψ₃ k)) ⟨i, hk⟩ := by
          simp [v_seq, hk]
        rw [hcoord_eq]
        exact (RCLike.norm_conj _).le.trans
          (PiLp.norm_apply_le _ (⟨i, hk⟩ : Fin (N (idx (ψ₂ (ψ₃ k))))))
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev
        (hsecTilde_lim.comp hψ₃_mono.tendsto_atTop)
    have hi0 := tendsto_nhds_unique hinner_lim1 hinner_lim2
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul] at hi0
    exact star_eq_zero.mp hi0
  obtain ⟨k_spill, C_spill, hC_spill, hspill_ineq⟩ := hspill
  have hT₀_u : Tendsto
      (fun k ↦ ‖(T₀ - (μ_star : ℂ) • 1) (u_seq (ψ₂ (ψ₃ k)))‖) atTop (𝓝 0) := by
    have hsum_spill : Tendsto (fun k ↦
        C_spill * ∑ j : Fin (min k_spill (N (idx (ψ₂ (ψ₃ k))))),
          ‖y_seq (ψ₃ k) ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖) atTop (𝓝 0) := by
      have hN_ge : ∀ᶠ k in atTop, k_spill ≤ N (idx (ψ₂ (ψ₃ k))) :=
        (hN_mono.comp (hidx_mono.comp (hψ₂_mono.comp hψ₃_mono))).tendsto_atTop.eventually_ge_atTop
          k_spill
      have hlim_fixed : Tendsto
          (fun k ↦ C_spill * ∑ j : Fin k_spill, ‖v_seq (ψ₃ k) j.1‖) atTop (𝓝 0) := by
        have hsum0 : Tendsto (fun k ↦ ∑ j : Fin k_spill, ‖v_seq (ψ₃ k) j.1‖) atTop (𝓝 0) := by
          clear hspill_ineq hN_ge
          induction k_spill with
          | zero => simp
          | succ m ih =>
            simp only [Fin.sum_univ_castSucc]
            have h0 : (0 : ℝ) = 0 + 0 := by ring
            rw [h0]
            refine ih.add ?_
            have h1 : Tendsto (fun k ↦ ‖v_seq (ψ₃ k) m‖) atTop (𝓝 ‖v_star m‖) :=
              (continuous_norm.tendsto (v_star m)).comp (hv_coord m)
            rw [hv_star_zero] at h1; simpa using h1
        simpa using hsum0.const_mul C_spill
      refine hlim_fixed.congr' ?_
      filter_upwards [hN_ge] with k hk
      congr 1
      refine Finset.sum_bijective
        (fun j : Fin k_spill ↦ (⟨j.1, lt_of_lt_of_le j.2 (le_min le_rfl hk)⟩ :
          Fin (min k_spill (N (idx (ψ₂ (ψ₃ k))))))) ?_ ?_ ?_
      · exact ⟨fun a b h ↦ Fin.ext (Fin.mk.inj h),
          fun b ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 (min_le_left _ _)⟩, Fin.ext rfl⟩⟩
      · intro j; simp
      · intro j _
        have hj : j.1 < N (idx (ψ₂ (ψ₃ k))) := lt_of_lt_of_le j.2 hk
        simp [v_seq, hj]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hspill_ineq _ _ _) ?_
    simpa using (hsecT₀_lim.comp hψ₃_mono.tendsto_atTop).add hsum_spill
  have hT_u : Tendsto
      (fun k ↦ ‖(T - (μ_star : ℂ) • 1) (u_seq (ψ₂ (ψ₃ k)))‖) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun k ↦ ‖(T₀ - (μ_star : ℂ) • 1) (u_seq (ψ₂ (ψ₃ k)))‖ +
        ‖(T - T₀) (u_seq (ψ₂ (ψ₃ k)))‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have hsplit : (T - (μ_star : ℂ) • 1) (u_seq (ψ₂ (ψ₃ k))) =
          (T₀ - (μ_star : ℂ) • 1) (u_seq (ψ₂ (ψ₃ k))) +
            (T - T₀) (u_seq (ψ₂ (ψ₃ k))) := by
        simp [sub_apply]
      rw [hsplit]
      exact norm_add_le _ _
    · simpa using hT₀_u.add
        ((tendsto_zero_iff_norm_tendsto_zero.mp hK_u).comp hψ₃_mono.tendsto_atTop)
  have hlow : ∃ δ₀ > 0, ∀ u : ℓ²(ℕ, ℂ), δ₀ * ‖u‖ ≤ ‖(T - (μ_star : ℂ) • 1) u‖ := by
    by_contra! hno
    have hmem : μ_star ∈ spectrum ℝ T := by
      by_contra hnot
      have hnot_c : (μ_star : ℂ) ∉ spectrum ℂ T :=
        fun h ↦ hnot ((mem_spectrum_real_iff_complex_lp'' T μ_star).mpr h)
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot_c
      have hu' : IsUnit (T - (μ_star : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))) := by
        have : T - (μ_star : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = -((μ_star : ℂ) • 1 - T) := by
          abel
        rw [this]; exact hnot_c.neg
      obtain ⟨v, hv⟩ := hu'
      have hv_pos : 0 < ‖v.inv‖ + 1 := by linarith [norm_nonneg v.inv]
      obtain ⟨u, hu⟩ := hno ((‖v.inv‖ + 1)⁻¹) (inv_pos.mpr hv_pos)
      have h1 : ‖u‖ = ‖v.inv ((T - (μ_star : ℂ) • 1) u)‖ := by
        have hvu : v.inv ((T - (μ_star : ℂ) • 1) u) = u := by
          have := congrArg (fun f : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) ↦ f u) v.inv_mul
          rw [hv] at this
          exact this
        rw [hvu]
      have h2 : ‖u‖ ≤ ‖v.inv‖ * ‖(T - (μ_star : ℂ) • 1) u‖ := by
        rw [h1]; exact le_opNorm _ _
      have h3 : (‖v.inv‖ + 1) * ‖(T - (μ_star : ℂ) • 1) u‖ < ‖u‖ := by
        have := (mul_lt_mul_iff_of_pos_left hv_pos).mpr hu
        rwa [mul_inv_cancel_left₀ hv_pos.ne'] at this
      have hpos_norm : 0 < ‖(T - (μ_star : ℂ) • 1) u‖ := by
        by_contra! h0
        have h0' : ‖(T - (μ_star : ℂ) • 1) u‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [h0', mul_zero] at h2 h3
        linarith
      have h4 : ‖v.inv‖ * ‖(T - (μ_star : ℂ) • 1) u‖ <
          (‖v.inv‖ + 1) * ‖(T - (μ_star : ℂ) • 1) u‖ :=
        mul_lt_mul_of_pos_right (by linarith) hpos_norm
      linarith
    exact hμ_star_not_mem (Or.inl hmem)
  obtain ⟨δ₀, hδ₀, hlow_ineq⟩ := hlow
  have hlow_lim : δ₀ ≤ 0 := by
    have h1 : ∀ k, δ₀ ≤ ‖(T - (μ_star : ℂ) • 1) (u_seq (ψ₂ (ψ₃ k)))‖ := fun k ↦ by
      have := hlow_ineq (u_seq (ψ₂ (ψ₃ k)))
      rwa [hu_norm (ψ₂ (ψ₃ k)), mul_one] at this
    exact ge_of_tendsto' hT_u h1
  linarith

end Helpers

/-- Involutive coordinate-reversal linear isometry $R_n : \mathbb{C}^n \to \mathbb{C}^n$ given by
$(R_n x)_j = x_{n - 1 - j}$. -/
noncomputable def revSectionEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun j : Fin n ↦ x ⟨n - 1 - j.1, by omega⟩
  invFun x := WithLp.toLp 2 fun j : Fin n ↦ x ⟨n - 1 - j.1, by omega⟩
  left_inv x := by ext j; exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv x := by ext j; exact congrArg x (Fin.ext (by dsimp; omega))
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    let σ : Fin n ≃ Fin n :=
      { toFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
        invFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    exact Fintype.sum_equiv σ _ _ fun j ↦ by simp [σ]

@[simp] theorem revSectionEquiv_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    revSectionEquiv n x j = x ⟨n - 1 - j.1, by omega⟩ := (rfl)

@[simp] theorem revSectionEquiv_self (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    revSectionEquiv n (revSectionEquiv n x) = x := (revSectionEquiv n).left_inv x

/-- For any `w : ℓ²(ℕ, ℂ)`, strictly monotone sequence `N : ℕ → ℕ`, and fixed index `i : ℕ`,
the `i`-th coordinate of the reversed finite cutoff $P_{N_n} R_{N_n} P_{N_n} w$ tends to `0`. -/
theorem tendsto_truncInclusion_revSectionEquiv {N : ℕ → ℕ} (hN_mono : StrictMono N)
    (w : ℓ²(ℕ, ℂ)) (i : ℕ) :
    Tendsto (fun n ↦ truncInclusion (N n) (revSectionEquiv (N n) (truncCutoff (N n) w)) i)
      atTop (𝓝 0) := by
  have hw_sum : Summable fun k : ℕ ↦ ‖w k‖ ^ 2 :=
    memℓp_two_iff_summable_norm_sq'.mp (lp.memℓp w)
  have hw_norm_sq : Tendsto (fun k : ℕ ↦ ‖w k‖ ^ 2) atTop (𝓝 0) :=
    hw_sum.tendsto_atTop_zero
  have hw_zero : Tendsto (fun k : ℕ ↦ w k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt (‖w k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hw_norm_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq
  have hshift : Tendsto (fun n : ℕ ↦ N n - 1 - i) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [tendsto_atTop.mp hN_mono.tendsto_atTop (b + i + 1)] with n hn
    omega
  have hlim := hw_zero.comp hshift
  refine hlim.congr' ?_
  filter_upwards [tendsto_atTop.mp hN_mono.tendsto_atTop (i + 1)] with n hn
  have hi : i < N n := by omega
  simp [truncInclusion_apply, hi, revSectionEquiv_apply, truncCutoff_apply]

/-- Single-coordinate boundary spillover bound at index `n` for tridiagonal-type operators on
`ℓ²(ℕ, ℂ)`: if `T₀ (truncInclusion n x)` vanishes for `i > n` and equals
`c * revSectionEquiv n x ⟨0, hn⟩` at `i = n` (`n > 0`), then the spillover norm bound holds with
`k = 1` and `C = ‖c‖`. -/
theorem norm_sub_smul_truncInclusion_le_of_boundary_one
    (T₀ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (c : ℂ)
    (hat_n : ∀ (n : ℕ) (hn : 0 < n) (x : EuclideanSpace ℂ (Fin n)),
      T₀ (truncInclusion n x) n = c * revSectionEquiv n x ⟨0, hn⟩)
    (hgt_n : ∀ (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (i : ℕ), n < i →
      T₀ (truncInclusion n x) i = 0)
    (n : ℕ) (μ : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    ‖(T₀ - (μ : ℂ) • 1) (truncInclusion n x)‖ ≤
      ‖(truncSection T₀ n - (μ : ℂ) • 1) x‖ +
        ‖c‖ * ∑ j : Fin (min 1 n),
          ‖revSectionEquiv n x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖ := by
  let u : ℓ²(ℕ, ℂ) := (T₀ - (μ : ℂ) • 1) (truncInclusion n x)
  let v : ℓ²(ℕ, ℂ) := truncInclusion n ((truncSection T₀ n - (μ : ℂ) • 1) x)
  have htri : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
    calc
      ‖u‖ = ‖v + (u - v)‖ := by congr 1; abel
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le v (u - v)
  have hv_norm : ‖v‖ = ‖(truncSection T₀ n - (μ : ℂ) • 1) x‖ :=
    (truncInclusion n).norm_map _
  rw [hv_norm] at htri
  suffices hdiff : ‖u - v‖ ≤ ‖c‖ * ∑ j : Fin (min 1 n),
      ‖revSectionEquiv n x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖ by
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : truncInclusion 0 x = 0 := by apply lp.ext; ext i; simp
    have hu0 : u = 0 := by simp [u, h0]
    have hv0 : v = 0 := by apply lp.ext; ext i; simp [v]
    rw [hu0, hv0, sub_self, norm_zero]
    positivity
  · have huv : u - v = lp.single 2 n (c * revSectionEquiv n x ⟨0, hn⟩) := by
      apply lp.ext; ext i
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply]
      have hu_i : u i = T₀ (truncInclusion n x) i - (μ : ℂ) * truncInclusion n x i := rfl
      rcases lt_trichotomy i n with hi_lt | rfl | hi_gt
      · have hv_i : v i = T₀ (truncInclusion n x) i - (μ : ℂ) * x ⟨i, hi_lt⟩ := by
          simp [v, truncInclusion_apply, hi_lt, truncSection_apply]
        rw [hu_i, hv_i, truncInclusion_apply, dite_eq_left hi_lt,
          Pi.single_eq_of_ne hi_lt.ne, sub_self]
      · have hnot : ¬ (i < i) := lt_irrefl i
        have hv_i : v i = 0 := by simp [v, truncInclusion_apply]
        rw [hu_i, hv_i, truncInclusion_apply, dite_eq_right hnot,
          hat_n i hn x, Pi.single_eq_same]
        ring
      · have hnot : ¬ (i < n) := not_lt.mpr hi_gt.le
        have hv_i : v i = 0 := by simp [v, truncInclusion_apply, hnot]
        rw [hu_i, hv_i, truncInclusion_apply, dite_eq_right hnot,
          hgt_n n x i hi_gt, Pi.single_eq_of_ne hi_gt.ne']
        ring
    rw [huv, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_mul]
    have h0lt : 0 < min 1 n := lt_min Nat.zero_lt_one hn
    have hsum : (∑ j : Fin (min 1 n),
        ‖revSectionEquiv n x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖) =
        ‖revSectionEquiv n x ⟨0, hn⟩‖ :=
      Finset.sum_eq_single ⟨0, h0lt⟩
        (fun j _ hj ↦ False.elim (hj (Fin.ext (by have := j.2; omega))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [hsum]

/-- **General finite-section Hausdorff spectral convergence for self-adjoint compact
perturbations**: if $T, T_0, \widetilde{T}_0$ are self-adjoint on `ℓ²(ℕ, ℂ)` with $T - T_0$
compact and $P_{N_n} T_0 P_{N_n}$ unitarily equivalent via involutive isometries $R_n$ to
$P_{N_n} \widetilde{T}_0 P_{N_n}$ with bounded boundary spillover and weakly null reversed tails,
then $\sigma_{\mathbb{R}}(P_{N_n} T P_{N_n})$ converges in the Hausdorff metric to
$\sigma_{\mathbb{R}}(T) \cup \sigma_{\mathbb{R}}(\widetilde{T}_0)$. -/
theorem tendsto_hausdorffDist_truncSection_of_compact_pert
    {T T₀ TildeT₀ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hT : IsSelfAdjoint T) (hTildeT₀ : IsSelfAdjoint TildeT₀)
    (hK : IsCompactOperator (T - T₀))
    {N : ℕ → ℕ} (hN_mono : StrictMono N)
    (R : ∀ n, EuclideanSpace ℂ (Fin (N n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N n)))
    (hR_inv : ∀ n x, R n (R n x) = x)
    (hconj : ∀ n,
      (R n).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        truncSection T₀ (N n) ∘L
        (R n).toContinuousLinearEquiv.toContinuousLinearMap =
      truncSection TildeT₀ (N n))
    (hweak_rev : ∀ (w : ℓ²(ℕ, ℂ)) (i : ℕ),
      Tendsto (fun n ↦ truncInclusion (N n) (R n (truncCutoff (N n) w)) i) atTop (𝓝 0))
    (hspill : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (μ : ℝ) (x : EuclideanSpace ℂ (Fin (N n))),
      ‖(T₀ - (μ : ℂ) • 1) (truncInclusion (N n) x)‖ ≤
        ‖(truncSection T₀ (N n) - (μ : ℂ) • 1) x‖ +
          C * ∑ j : Fin (min k (N n)),
            ‖R n x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖) :
    Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist
        (spectrum ℝ (truncSection T (N n)))
        (spectrum ℝ T ∪ spectrum ℝ TildeT₀))
      atTop (𝓝 0) := by
  let Λ : Set ℝ := spectrum ℝ T ∪ spectrum ℝ TildeT₀
  let S : ℕ → Set ℝ := fun n ↦ spectrum ℝ (truncSection T (N n))
  have hΛ_cpt : IsCompact Λ := (spectrum.isCompact T).union (spectrum.isCompact TildeT₀)
  have happrox_T : ∀ μ ∈ spectrum ℝ T, ∀ δ > 0, ∀ᶠ n in atTop, ∃ μn ∈ S n, dist μ μn < δ := by
    intro μ hμ δ hδ
    obtain ⟨v, hv_ne, hv_approx⟩ :=
      exists_norm_sub_lt_of_mem_spectrum_real'' hT hμ (δ := δ / 2) (by positivity)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hPv : Tendsto (fun n ↦ truncProjection (N n) v) atTop (𝓝 v) :=
      (tendsto_truncProjection v).comp hN_mono.tendsto_atTop
    have hTPv : Tendsto (fun n ↦ truncProjection (N n) (T (truncProjection (N n) v)))
        atTop (𝓝 (T v)) := by
      have h1 : Tendsto (fun n ↦ T (truncProjection (N n) v) - T v) atTop (𝓝 0) := by
        simpa using ((T.continuous.tendsto v).comp hPv).sub_const (T v)
      have h2 : Tendsto (fun n ↦
          truncProjection (N n) (T (truncProjection (N n) v)) - truncProjection (N n) (T v))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_zero_iff_norm_tendsto_zero.mp h1)
        rw [← map_sub]
        exact (le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProjection_le _))
      simpa using h2.add ((tendsto_truncProjection (T v)).comp hN_mono.tendsto_atTop)
    have hres := hTPv.sub (hPv.const_smul (μ : ℂ))
    have hev_norm : ∀ᶠ n in atTop, ‖v‖ / 2 ≤ ‖truncProjection (N n) v‖ := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ((continuous_norm.tendsto v).comp hPv)
        (‖v‖ / 2) (by positivity)
      filter_upwards [eventually_ge_atTop M] with n hn
      have h1 := hM n hn; dsimp only [Function.comp_apply] at h1
      rw [Real.dist_eq, abs_lt] at h1; linarith
    have hev_res : ∀ᶠ n in atTop,
        ‖truncProjection (N n) (T (truncProjection (N n) v)) -
          (μ : ℂ) • truncProjection (N n) v‖ < δ * (‖v‖ / 2) := by
      have hTv_eq : ‖T v - (μ : ℂ) • v‖ = ‖(T - (μ : ℂ) • 1) v‖ := rfl
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ((continuous_norm.tendsto _).comp hres)
        (δ * (‖v‖ / 2) - ‖T v - (μ : ℂ) • v‖) (by linarith [hv_approx])
      filter_upwards [eventually_ge_atTop M] with n hn
      have h1 := hM n hn; dsimp only [Function.comp_apply] at h1
      rw [Real.dist_eq, abs_lt] at h1; linarith
    filter_upwards [hev_norm, hev_res] with n hn_norm hn_res
    let vn : EuclideanSpace ℂ (Fin (N n)) := truncCutoff (N n) v
    have hvn_norm : ‖vn‖ = ‖truncProjection (N n) v‖ := by
      rw [truncProjection_def, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        (truncInclusion (N n)).norm_map]
    have hvn_ne : vn ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hvn_norm; linarith
    have hvn_res : ‖(truncSection T (N n) - (μ : ℂ) • 1) vn‖ < δ * ‖vn‖ := by
      have heq : ‖(truncSection T (N n) - (μ : ℂ) • 1) vn‖ =
          ‖truncProjection (N n) (T (truncProjection (N n) v)) -
            (μ : ℂ) • truncProjection (N n) v‖ := by
        rw [← (truncInclusion (N n)).norm_map]; congr 1; apply lp.ext; ext i
        rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, truncProjection_apply]
        by_cases hi : i < N n
        · simp [hi, vn, truncSection_apply, truncProjection_def, truncCutoff_apply]
        · simp [hi, vn, truncProjection_def]
      rw [heq, hvn_norm]; nlinarith [hn_res, hn_norm]
    obtain ⟨μn, hμn_spec, hμn_dist⟩ :=
      (isSelfAdjoint_truncSection hT (N n)).exists_mem_spectrum_real_mul_norm_le (l := μ) hvn_ne
    have hμn_specR : μn ∈ S n := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμn_spec ⊢
      have hsmul : (μn : ℝ) • (1 : EuclideanSpace ℂ (Fin (N n)) →L[ℂ]
          EuclideanSpace ℂ (Fin (N n))) = (μn : ℂ) • 1 := by ext w i; rfl
      rwa [hsmul]
    refine ⟨μn, hμn_specR, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hvn_ne)).mp
      (lt_of_le_of_lt hμn_dist hvn_res)
  have happrox_Tilde : ∀ μ ∈ spectrum ℝ TildeT₀, ∀ δ > 0, ∀ᶠ n in atTop,
      ∃ μn ∈ S n, dist μ μn < δ := by
    intro μ hμ δ hδ
    obtain ⟨w, hw_ne, hw_approx⟩ :=
      exists_norm_sub_lt_of_mem_spectrum_real'' hTildeT₀ hμ (δ := δ / 4) (by positivity)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hPw : Tendsto (fun n ↦ truncProjection (N n) w) atTop (𝓝 w) :=
      (tendsto_truncProjection w).comp hN_mono.tendsto_atTop
    have hTPw : Tendsto (fun n ↦ truncProjection (N n) (TildeT₀ (truncProjection (N n) w)))
        atTop (𝓝 (TildeT₀ w)) := by
      have h1 : Tendsto (fun n ↦ TildeT₀ (truncProjection (N n) w) - TildeT₀ w) atTop (𝓝 0) := by
        simpa using ((TildeT₀.continuous.tendsto w).comp hPw).sub_const (TildeT₀ w)
      have h2 : Tendsto (fun n ↦
          truncProjection (N n) (TildeT₀ (truncProjection (N n) w)) -
            truncProjection (N n) (TildeT₀ w)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_zero_iff_norm_tendsto_zero.mp h1)
        rw [← map_sub]
        exact (le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProjection_le _))
      simpa using h2.add ((tendsto_truncProjection (TildeT₀ w)).comp hN_mono.tendsto_atTop)
    have hres_tilde := hTPw.sub (hPw.const_smul (μ : ℂ))
    let u : ∀ n, EuclideanSpace ℂ (Fin (N n)) := fun n ↦ R n (truncCutoff (N n) w)
    have hu_norm (n : ℕ) : ‖u n‖ = ‖truncProjection (N n) w‖ := by
      rw [LinearIsometryEquiv.norm_map, truncProjection_def, comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, (truncInclusion (N n)).norm_map]
    have hK_lim : Tendsto (fun n ↦ ‖(T - T₀) (truncInclusion (N n) (u n))‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_compact_zero_of_coord_tendsto_zero' hK (norm_nonneg w)
          (fun n ↦ by
            rw [(truncInclusion (N n)).norm_map, hu_norm n]
            exact (le_opNorm _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProjection_le _)))
          (hweak_rev w))
    have hev_norm : ∀ᶠ n in atTop, ‖w‖ / 2 ≤ ‖u n‖ := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ((continuous_norm.tendsto w).comp hPw)
        (‖w‖ / 2) (by positivity)
      filter_upwards [eventually_ge_atTop M] with n hn
      have h1 := hM n hn; dsimp only [Function.comp_apply] at h1
      rw [Real.dist_eq, abs_lt] at h1; rw [hu_norm n]; linarith
    have hev_res_tilde : ∀ᶠ n in atTop,
        ‖truncProjection (N n) (TildeT₀ (truncProjection (N n) w)) -
          (μ : ℂ) • truncProjection (N n) w‖ < (δ / 2) * (‖w‖ / 2) := by
      have hTw_eq : ‖TildeT₀ w - (μ : ℂ) • w‖ = ‖(TildeT₀ - (μ : ℂ) • 1) w‖ := rfl
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ((continuous_norm.tendsto _).comp hres_tilde)
        ((δ / 2) * (‖w‖ / 2) - ‖TildeT₀ w - (μ : ℂ) • w‖) (by linarith [hw_approx])
      filter_upwards [eventually_ge_atTop M] with n hn
      have h1 := hM n hn; dsimp only [Function.comp_apply] at h1
      rw [Real.dist_eq, abs_lt] at h1; linarith
    have hev_K : ∀ᶠ n in atTop,
        ‖(T - T₀) (truncInclusion (N n) (u n))‖ < (δ / 2) * (‖w‖ / 2) := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hK_lim ((δ / 2) * (‖w‖ / 2)) (by positivity)
      filter_upwards [eventually_ge_atTop M] with n hn
      have h1 := hM n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    filter_upwards [hev_norm, hev_res_tilde, hev_K] with n hn_norm hn_res hn_K
    have hu_ne : u n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn_norm; linarith
    have hconj_norm : ‖(truncSection T₀ (N n) - (μ : ℂ) • 1) (u n)‖ =
        ‖truncProjection (N n) (TildeT₀ (truncProjection (N n) w)) -
          (μ : ℂ) • truncProjection (N n) w‖ := by
      have h1 : (truncSection T₀ (N n) - (μ : ℂ) • 1) (u n) =
          R n ((truncSection TildeT₀ (N n) - (μ : ℂ) • 1) (truncCutoff (N n) w)) := by
        have hc : R n (truncSection T₀ (N n) (R n (truncCutoff (N n) w))) =
            truncSection TildeT₀ (N n) (truncCutoff (N n) w) :=
          congrArg (fun f ↦ f (truncCutoff (N n) w)) (hconj n)
        calc
          (truncSection T₀ (N n) - (μ : ℂ) • 1) (u n) =
              truncSection T₀ (N n) (R n (truncCutoff (N n) w)) -
                (μ : ℂ) • R n (truncCutoff (N n) w) := rfl
          _ = R n (R n (truncSection T₀ (N n) (R n (truncCutoff (N n) w)))) -
                R n ((μ : ℂ) • truncCutoff (N n) w) := by
              rw [hR_inv n, map_smul]
          _ = R n (truncSection TildeT₀ (N n) (truncCutoff (N n) w) -
                (μ : ℂ) • truncCutoff (N n) w) := by
              rw [hc, map_sub]
      rw [h1, LinearIsometryEquiv.norm_map, ← (truncInclusion (N n)).norm_map]
      congr 1; apply lp.ext; ext i
      rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, truncProjection_apply]
      by_cases hi : i < N n
      · simp [hi, truncSection_apply, truncProjection_def, truncCutoff_apply]
      · simp [hi, truncProjection_def]
    have hT_decomp : truncSection T (N n) - (μ : ℂ) • 1 =
        (truncSection T₀ (N n) - (μ : ℂ) • 1) + truncSection (T - T₀) (N n) := by
      rw [truncSection_sub]; abel
    have hK_sec : ‖truncSection (T - T₀) (N n) (u n)‖ ≤
        ‖(T - T₀) (truncInclusion (N n) (u n))‖ := by
      rw [truncSection_def, comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      exact (le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_truncCutoff_le (N n)))
    have hu_res : ‖(truncSection T (N n) - (μ : ℂ) • 1) (u n)‖ < δ * ‖u n‖ := by
      rw [hT_decomp, add_apply]
      have htri := (norm_add_le _ _).trans
        (add_le_add (le_of_eq hconj_norm) hK_sec)
      have hsum : (δ / 2) * (‖w‖ / 2) + (δ / 2) * (‖w‖ / 2) = δ * (‖w‖ / 2) := by ring
      nlinarith [htri, hn_res, hn_K, hn_norm, hsum]
    obtain ⟨μn, hμn_spec, hμn_dist⟩ :=
      (isSelfAdjoint_truncSection hT (N n)).exists_mem_spectrum_real_mul_norm_le (l := μ) hu_ne
    have hμn_specR : μn ∈ S n := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμn_spec ⊢
      have hsmul : (μn : ℝ) • (1 : EuclideanSpace ℂ (Fin (N n)) →L[ℂ]
          EuclideanSpace ℂ (Fin (N n))) = (μn : ℂ) • 1 := by ext y i; rfl
      rwa [hsmul]
    refine ⟨μn, hμn_specR, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hu_ne)).mp (lt_of_le_of_lt hμn_dist hu_res)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  have hpartA : ∀ᶠ n in atTop, ∀ lam ∈ Λ, ∃ μ ∈ S n, dist lam μ ≤ r := by
    obtain ⟨F, hF_sub, hF_cov⟩ :=
      hΛ_cpt.elim_nhds_subcover (fun x : ℝ ↦ Metric.ball x (r / 2))
        (fun x _ ↦ Metric.ball_mem_nhds x (by positivity))
    have hF_ev : ∀ᶠ n in atTop, ∀ y ∈ F, ∃ μ ∈ S n, dist y μ < r / 2 := by
      rw [Finset.eventually_all]
      intro y hy
      rcases hF_sub y hy with hyT | hyTilde
      · exact happrox_T y hyT (r / 2) (by positivity)
      · exact happrox_Tilde y hyTilde (r / 2) (by positivity)
    filter_upwards [hF_ev] with n hn lam hlam
    obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hlam)
    obtain ⟨μ, hμS, hμ_lt⟩ := hn y hyF
    refine ⟨μ, hμS, ?_⟩
    have hzy : dist lam y < r / 2 := by simpa [Metric.mem_ball] using hy_ball
    exact (dist_triangle lam y μ).trans (by linarith)
  have hpartB : ∀ᶠ n in atTop, ∀ μ ∈ S n, ∃ lam ∈ Λ, dist μ lam ≤ r :=
    hausdorff_partB_of_compact_pert hK hN_mono R hR_inv hconj hspill hr
  rw [← Filter.eventually_atTop]
  filter_upwards [hpartA, hpartB] with n hnA hnB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact (Metric.hausdorffDist_le_of_mem_dist hr.le hnB hnA).trans_lt (by dsimp [r]; linarith)

end Papers.arxiv_2601_09392

end
