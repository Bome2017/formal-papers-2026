module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Azadi, "Joint q-Numerical Ranges of
   Continuous Operator-Valued Functions", arXiv:2610.32504, https://arxiv.org/abs/2610.32504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32504.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Topological Properties and Spectral Inclusions for Joint $q$-Numerical Ranges

This module formalizes Section 2 (Theorems 2.7 and 2.8, Definition 2.9, Theorem 2.10, Lemma 2.11,
Theorem 2.12, and Corollary 2.13) of `q-JNR.tex`
(`arXiv:2610.32504`):

1. **Theorem 2.7 (`Papers.arxiv_2610_32504.totallyBounded_jointQNumericalRange`)**: for any
   compact space `Ω` and `F : C(Ω, H →L[ℂ] H)`, `jointQNumericalRange F q` is totally bounded in
   `C(Ω, ℂ)` via the Arzelà--Ascoli theorem.
2. **Theorem 2.8 (`Papers.arxiv_2610_32504.jointQNumericalRange_upperSemicontinuous`)**: the
   set-valued map `F ↦ jointQNumericalRange F q` is upper semicontinuous: for every open set `O`
   containing `closure (jointQNumericalRange G q)`, there exists `δ > 0` such that `‖F - G‖ < δ`
   implies `jointQNumericalRange F q ⊆ O`.
3. **Definition 2.9 (`Papers.arxiv_2610_32504.jointPointSpectrum`,
   `Papers.arxiv_2610_32504.jointApproxPointSpectrum`)**: joint point spectrum and joint
   approximate point spectrum of `F`, their boundedness (`isBounded_jointPointSpectrum`,
   `isBounded_jointApproxPointSpectrum`), and the pointwise-vs-uniform equivalence on compact `Ω`
   (`mem_jointApproxPointSpectrum_iff_pointwise`).
4. **Theorem 2.10 (`Papers.arxiv_2610_32504.smul_jointPointSpectrum_subset_jointQNumericalRange`,
   `Papers.arxiv_2610_32504.smul_jointApproxPointSpectrum_subset_closure_jointQNumericalRange`)**:
   spectral inclusions `q • σ_p(F) ⊆ W_q(F)` and `q • σ_{ap}(F) ⊆ closure (W_q(F))`.
5. **Lemma 2.11, Theorem 2.12, and Corollary 2.13**: finite-dimensional compactness of `qPairs H q`
   (`InnerProductSpace.isCompact_qPairs`), of `jointQNumericalRange F q`
   (`isCompact_jointQNumericalRange`), and of the $n$-tuple joint $q$-numerical range
   (`isCompact_tupleQNumericalRange`).

## Main declarations

- `Papers.arxiv_2610_32504.totallyBounded_jointQNumericalRange`
- `Papers.arxiv_2610_32504.isCompact_closure_jointQNumericalRange`
- `Papers.arxiv_2610_32504.jointQNumericalRange_upperSemicontinuous`
- `Papers.arxiv_2610_32504.jointPointSpectrum`,
  `Papers.arxiv_2610_32504.jointApproxPointSpectrum`
- `Papers.arxiv_2610_32504.mem_jointApproxPointSpectrum_iff_pointwise`
- `Papers.arxiv_2610_32504.isBounded_jointPointSpectrum`,
  `Papers.arxiv_2610_32504.isBounded_jointApproxPointSpectrum`
- `Papers.arxiv_2610_32504.smul_jointPointSpectrum_subset_jointQNumericalRange`
- `Papers.arxiv_2610_32504.smul_jointApproxPointSpectrum_subset_closure_jointQNumericalRange`
- `Papers.arxiv_2610_32504.isCompact_jointQNumericalRange`
- `Papers.arxiv_2610_32504.isCompact_tupleQNumericalRange`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_32504

open Filter InnerProductSpace Metric Set Topology ContinuousMap ContinuousLinearMap

section TopologicalProperties

variable {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open BoundedContinuousFunction in
/-- Theorem 2.7: for `F : C(Ω, H →L[ℂ] H)` on a compact space `Ω`, `jointQNumericalRange F q` is
totally bounded in `C(Ω, ℂ)`. -/
theorem totallyBounded_jointQNumericalRange (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    TotallyBounded (jointQNumericalRange F q) := by
  let e : C(Ω, ℂ) ≃ₗᵢ[ℂ] (Ω →ᵇ ℂ) := linearIsometryBoundedOfCompact Ω ℂ ℂ
  let A : Set (Ω →ᵇ ℂ) := e '' jointQNumericalRange F q
  have hin : ∀ (f : Ω →ᵇ ℂ) (s : Ω), f ∈ A → f s ∈ closedBall (0 : ℂ) ‖F‖ := by
    rintro _ s ⟨g, hg, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_apply_le_of_mem_jointQNumericalRange hg s).trans (F.norm_coe_le_norm s)
  have heq : Equicontinuous ((↑) : A → Ω → ℂ) := by
    intro s₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hcont : ∀ᶠ s in 𝓝 s₀, dist (F s₀) (F s) < ε :=
      F.continuous.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (F s₀) hε)
        |>.mono fun s hs ↦ by simpa [dist_comm] using hs
    refine hcont.mono fun s hs ⟨_, g, hg, rfl⟩ ↦ ?_
    obtain ⟨x, y, hxy, rfl⟩ := mem_jointQNumericalRange_iff.mp hg
    rw [mem_qPairs_iff] at hxy
    change dist (jointCoeff F x y s₀) (jointCoeff F x y s) < ε
    rw [Complex.dist_eq, jointCoeff_apply, jointCoeff_apply, ← inner_sub_right]
    calc ‖⟪y, F s₀ x - F s x⟫_ℂ‖
        = ‖⟪y, (F s₀ - F s) x⟫_ℂ‖ := rfl
      _ ≤ ‖y‖ * ‖(F s₀ - F s) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖F s₀ - F s‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((F s₀ - F s).le_opNorm x) (norm_nonneg y)
      _ = ‖F s₀ - F s‖ := by rw [hxy.1, hxy.2.1, one_mul, mul_one]
      _ = dist (F s₀) (F s) := (dist_eq_norm (F s₀) (F s)).symm
      _ < ε := hs
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) ‖F‖)
      (isCompact_closedBall 0 ‖F‖) A hin heq
  have htbA : TotallyBounded A := hcomp.totallyBounded.subset subset_closure
  have himg : TotallyBounded (e.symm '' A) :=
    htbA.image e.symm.isometry.uniformContinuous
  simpa [A, Set.image_image] using himg

/-- The closure of `jointQNumericalRange F q` in `C(Ω, ℂ)` is compact. -/
theorem isCompact_closure_jointQNumericalRange (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    IsCompact (closure (jointQNumericalRange F q)) :=
  (totallyBounded_jointQNumericalRange F q).closure.isCompact_of_isClosed isClosed_closure

/-- Theorem 2.8 (upper semicontinuity): if `O` is an open set in `C(Ω, ℂ)` containing
`closure (jointQNumericalRange G q)`, then there exists `δ > 0` such that `‖F - G‖ < δ`
implies `jointQNumericalRange F q ⊆ O`. -/
theorem jointQNumericalRange_upperSemicontinuous (G : C(Ω, H →L[ℂ] H)) (q : ℂ)
    {O : Set C(Ω, ℂ)} (hO_open : IsOpen O)
    (hO_sub : closure (jointQNumericalRange G q) ⊆ O) :
    ∃ δ > 0, ∀ F : C(Ω, H →L[ℂ] H), ‖F - G‖ < δ → jointQNumericalRange F q ⊆ O := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    (isCompact_closure_jointQNumericalRange G q).exists_thickening_subset_open hO_open hO_sub
  refine ⟨δ, hδ_pos, fun F hFG f hf ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := mem_jointQNumericalRange_iff.mp hf
  let g : C(Ω, ℂ) := jointCoeff G x y
  have hg : g ∈ closure (jointQNumericalRange G q) :=
    subset_closure (mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩)
  have hmem_pairs := mem_qPairs_iff.mp hxy
  have hdist : dist (jointCoeff F x y) g < δ := by
    rw [dist_eq_norm]
    have hnorm : ‖jointCoeff F x y - g‖ ≤ ‖F - G‖ := by
      refine (ContinuousMap.norm_le _ (norm_nonneg (F - G))).mpr fun s ↦ ?_
      rw [ContinuousMap.sub_apply, jointCoeff_apply, jointCoeff_apply, ← inner_sub_right]
      calc ‖⟪y, F s x - G s x⟫_ℂ‖
          = ‖⟪y, (F s - G s) x⟫_ℂ‖ := rfl
        _ ≤ ‖y‖ * ‖(F s - G s) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖F s - G s‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((F s - G s).le_opNorm x) (norm_nonneg y)
        _ = ‖(F - G) s‖ := by
          rw [hmem_pairs.1, hmem_pairs.2.1, one_mul, mul_one, ContinuousMap.sub_apply]
        _ ≤ ‖F - G‖ := (F - G).norm_coe_le_norm s
    exact hnorm.trans_lt hFG
  exact hδ_sub (ball_subset_thickening hg δ hdist)

end TopologicalProperties

section JointSpectraDefs

variable {Ω H : Type*} [TopologicalSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definition 2.9(1): the joint point spectrum `σ_p(F)` of `F : C(Ω, H →L[ℂ] H)`, consisting of
those `f : C(Ω, ℂ)` admitting a unit vector `x` with `F s x = f s • x` for all `s : Ω`. -/
@[expose] def jointPointSpectrum (F : C(Ω, H →L[ℂ] H)) : Set C(Ω, ℂ) :=
  {f : C(Ω, ℂ) | ∃ x : H, ‖x‖ = 1 ∧ ∀ s : Ω, F s x = f s • x}

lemma jointPointSpectrum_def (F : C(Ω, H →L[ℂ] H)) :
    jointPointSpectrum F = {f : C(Ω, ℂ) | ∃ x : H, ‖x‖ = 1 ∧ ∀ s : Ω, F s x = f s • x} := rfl

@[simp, grind =]
lemma mem_jointPointSpectrum_iff {F : C(Ω, H →L[ℂ] H)} {f : C(Ω, ℂ)} :
    f ∈ jointPointSpectrum F ↔ ∃ x : H, ‖x‖ = 1 ∧ ∀ s : Ω, F s x = f s • x :=
  Iff.rfl

/-- Definition 2.9(2): the joint approximate point spectrum `σ_{ap}(F)` of
`F : C(Ω, H →L[ℂ] H)`, consisting of those `f : C(Ω, ℂ)` admitting a sequence `(x k)` of unit
vectors such that `⨆ s : Ω, ‖F s (x k) - f s • x k‖ → 0` as `k → ∞`. -/
@[expose] noncomputable def jointApproxPointSpectrum (F : C(Ω, H →L[ℂ] H)) : Set C(Ω, ℂ) :=
  {f : C(Ω, ℂ) | ∃ x : ℕ → H, (∀ k : ℕ, ‖x k‖ = 1) ∧
    Tendsto (fun k : ℕ ↦ ⨆ s : Ω, ‖F s (x k) - f s • x k‖) atTop (𝓝 0)}

lemma jointApproxPointSpectrum_def (F : C(Ω, H →L[ℂ] H)) :
    jointApproxPointSpectrum F = {f : C(Ω, ℂ) | ∃ x : ℕ → H, (∀ k : ℕ, ‖x k‖ = 1) ∧
      Tendsto (fun k : ℕ ↦ ⨆ s : Ω, ‖F s (x k) - f s • x k‖) atTop (𝓝 0)} := rfl

@[simp, grind =]
lemma mem_jointApproxPointSpectrum_iff {F : C(Ω, H →L[ℂ] H)} {f : C(Ω, ℂ)} :
    f ∈ jointApproxPointSpectrum F ↔ ∃ x : ℕ → H, (∀ k : ℕ, ‖x k‖ = 1) ∧
      Tendsto (fun k : ℕ ↦ ⨆ s : Ω, ‖F s (x k) - f s • x k‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Every element of the joint point spectrum lies in the joint approximate point spectrum. -/
theorem jointPointSpectrum_subset_jointApproxPointSpectrum (F : C(Ω, H →L[ℂ] H)) :
    jointPointSpectrum F ⊆ jointApproxPointSpectrum F := by
  intro f hf
  obtain ⟨x, hx, hFx⟩ := mem_jointPointSpectrum_iff.mp hf
  refine mem_jointApproxPointSpectrum_iff.mpr ⟨fun _ ↦ x, fun _ ↦ hx, ?_⟩
  simp [hFx]

omit Ω in
private lemma exists_mem_qPairs_of_norm_eq_one
    (hH : (2 : Cardinal) ≤ Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1)
    {x : H} (hx : ‖x‖ = 1) : ∃ y : H, (x, y) ∈ qPairs H q := by
  obtain ⟨z, hz, hxz⟩ := exists_norm_eq_one_inner_eq_zero_of_two_le_rank hH hx
  let r : ℝ := Real.sqrt (1 - ‖q‖ ^ 2)
  let y : H := star q • x + (r : ℂ) • z
  have hr2 : r ^ 2 = 1 - ‖q‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [norm_nonneg q]))
  have hx_norm : ‖star q • x‖ = ‖q‖ := by rw [norm_smul, norm_star, hx, mul_one]
  have hz_norm : ‖(r : ℂ) • z‖ = |r| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one]
  have hy_norm : ‖y‖ = 1 := by
    have hy_sq : ‖y‖ ^ 2 = 1 := by
      have hre_xz : RCLike.re ⟪star q • x, (r : ℂ) • z⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hxz, mul_zero, mul_zero, map_zero]
      rw [norm_add_sq (𝕜 := ℂ), hre_xz, mul_zero, add_zero, hx_norm, hz_norm, sq_abs, hr2]
      ring
    rcases sq_eq_one_iff.mp hy_sq with h | h
    · exact h
    · linarith [norm_nonneg y]
  have hyx : ⟪y, x⟫_ℂ = q := by
    have hzx : ⟪z, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxz, map_zero]
    have hyx1 : ⟪star q • x, x⟫_ℂ = q := by
      rw [inner_smul_left, ← RCLike.star_def, star_star, inner_self_eq_norm_sq_to_K, hx,
        RCLike.ofReal_one, one_pow, mul_one]
    have hyx2 : ⟪(r : ℂ) • z, x⟫_ℂ = 0 := by rw [inner_smul_left, hzx, mul_zero]
    rw [inner_add_left, hyx1, hyx2, add_zero]
  exact ⟨y, hx, hy_norm, hyx⟩

/-- Theorem 2.10(1): `q • σ_p(F) ⊆ W_q(F)` whenever `2 ≤ Module.rank ℂ H` and `‖q‖ ≤ 1`. -/
theorem smul_jointPointSpectrum_subset_jointQNumericalRange
    (hH : (2 : Cardinal) ≤ Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (F : C(Ω, H →L[ℂ] H)) :
    (q • ·) '' jointPointSpectrum F ⊆ jointQNumericalRange F q := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨x, hx, hFx⟩ := mem_jointPointSpectrum_iff.mp hf
  obtain ⟨y, hxy⟩ := exists_mem_qPairs_of_norm_eq_one hH hq hx
  have hyx : ⟪y, x⟫_ℂ = q := (mem_qPairs_iff.mp hxy).2.2
  refine mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, ?_⟩
  ext s
  rw [jointCoeff_apply, ContinuousMap.smul_apply, smul_eq_mul, hFx s, inner_smul_right,
    hyx, mul_comm]

end JointSpectraDefs

section JointSpectraCompact

variable {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On a compact space `Ω`, pointwise convergence `∀ s, ‖F s (x k) - f s • x k‖ → 0` for unit
vectors `(x k)` is equivalent to uniform convergence `⨆ s, ‖F s (x k) - f s • x k‖ → 0`
(equicontinuity of `s ↦ F s (x k) - f s • x k`). -/
theorem tendsto_iSup_norm_sub_eq_zero_iff_pointwise (F : C(Ω, H →L[ℂ] H)) (f : C(Ω, ℂ))
    {x : ℕ → H} (hx : ∀ k, ‖x k‖ = 1) :
    Tendsto (fun k : ℕ ↦ ⨆ s : Ω, ‖F s (x k) - f s • x k‖) atTop (𝓝 0) ↔
      ∀ s : Ω, Tendsto (fun k : ℕ ↦ ‖F s (x k) - f s • x k‖) atTop (𝓝 0) := by
  constructor
  · intro hunif s
    have hbdd : ∀ k, BddAbove (Set.range fun t : Ω ↦ ‖F t (x k) - f t • x k‖) := fun k ↦
      ⟨‖F‖ + ‖f‖, fun _ ⟨t, ht⟩ ↦ ht ▸ by
        calc ‖F t (x k) - f t • x k‖ ≤ ‖F t (x k)‖ + ‖f t • x k‖ := norm_sub_le _ _
          _ ≤ ‖F t‖ * ‖x k‖ + ‖f t‖ * ‖x k‖ := by
            rw [norm_smul]
            exact add_le_add ((F t).le_opNorm (x k)) le_rfl
          _ = ‖F t‖ + ‖f t‖ := by rw [hx k, mul_one, mul_one]
          _ ≤ ‖F‖ + ‖f‖ := add_le_add (F.norm_coe_le_norm t) (f.norm_coe_le_norm t)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif
      (fun k ↦ norm_nonneg _) (fun k ↦ le_ciSup (hbdd k) s)
  · intro hpt
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcover : ∀ s₀ : Ω, ∃ U : Set Ω, s₀ ∈ U ∧ IsOpen U ∧
        ∀ s ∈ U, ‖F s - F s₀‖ + ‖f s - f s₀‖ < ε / 3 := by
      intro s₀
      have hcontF : ContinuousAt F s₀ := F.continuous.continuousAt
      have hcontf : ContinuousAt f s₀ := f.continuous.continuousAt
      have hU1 : ∀ᶠ s in 𝓝 s₀, ‖F s - F s₀‖ < ε / 6 :=
        Eventually.mono
          (hcontF.tendsto (Metric.ball_mem_nhds (F s₀) (show 0 < ε / 6 by positivity)))
          fun s hs ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hU2 : ∀ᶠ s in 𝓝 s₀, ‖f s - f s₀‖ < ε / 6 :=
        Eventually.mono
          (hcontf.tendsto (Metric.ball_mem_nhds (f s₀) (show 0 < ε / 6 by positivity)))
          fun s hs ↦ by simpa [Metric.mem_ball, Complex.dist_eq] using hs
      obtain ⟨U, hU_nhds, hU_lt⟩ := (hU1.and hU2).exists_mem
      obtain ⟨V, hVU, hV_open, hs₀V⟩ := _root_.mem_nhds_iff.mp hU_nhds
      exact ⟨V, hs₀V, hV_open, fun s hs ↦ by linarith [hU_lt s (hVU hs)]⟩
    choose U hsU hU_open hU_bound using hcover
    obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open fun s _ ↦
      Set.mem_iUnion.mpr ⟨s, hsU s⟩
    have hpt_all : ∀ᶠ k in atTop, ∀ s₀ ∈ t, ‖F s₀ (x k) - f s₀ • x k‖ < ε / 3 := by
      rw [eventually_all_finset]
      intro s₀ _
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
        (Metric.tendsto_atTop.mp (hpt s₀)) (ε / 3) (by positivity)
    rw [eventually_atTop] at hpt_all
    obtain ⟨N, hN⟩ := hpt_all
    refine ⟨N, fun k hk_ge ↦ ?_⟩
    have hk := hN k hk_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    have hle_sup : ⨆ s : Ω, ‖F s (x k) - f s • x k‖ ≤ (2 * ε / 3) := by
      refine Real.iSup_le (fun s ↦ ?_) (by positivity)
      obtain ⟨s₀, hs₀t, hsU₀⟩ := Set.mem_iUnion₂.mp (ht_cover (Set.mem_univ s))
      have hdiff : ‖(F s (x k) - f s • x k) - (F s₀ (x k) - f s₀ • x k)‖ ≤
          ‖F s - F s₀‖ + ‖f s - f s₀‖ := by
        have hid : (F s (x k) - f s • x k) - (F s₀ (x k) - f s₀ • x k) =
            (F s - F s₀) (x k) - (f s - f s₀) • x k := by
          simp only [_root_.sub_apply, sub_smul]
          abel
        rw [hid]
        calc ‖(F s - F s₀) (x k) - (f s - f s₀) • x k‖
            ≤ ‖(F s - F s₀) (x k)‖ + ‖(f s - f s₀) • x k‖ := norm_sub_le _ _
          _ ≤ ‖F s - F s₀‖ * ‖x k‖ + ‖f s - f s₀‖ * ‖x k‖ := by
            rw [norm_smul]
            exact add_le_add ((F s - F s₀).le_opNorm (x k)) le_rfl
          _ = ‖F s - F s₀‖ + ‖f s - f s₀‖ := by rw [hx k, mul_one, mul_one]
      have htri : ‖F s (x k) - f s • x k‖ ≤
          ‖(F s (x k) - f s • x k) - (F s₀ (x k) - f s₀ • x k)‖ +
            ‖F s₀ (x k) - f s₀ • x k‖ := norm_le_norm_sub_add _ _
      linarith [htri, hdiff, hU_bound s₀ s hsU₀, hk s₀ hs₀t]
    linarith

/-- Pointwise sequential characterization of `jointApproxPointSpectrum F` on compact `Ω`. -/
theorem mem_jointApproxPointSpectrum_iff_pointwise (F : C(Ω, H →L[ℂ] H)) (f : C(Ω, ℂ)) :
    f ∈ jointApproxPointSpectrum F ↔ ∃ x : ℕ → H, (∀ k : ℕ, ‖x k‖ = 1) ∧
      ∀ s : Ω, Tendsto (fun k : ℕ ↦ ‖F s (x k) - f s • x k‖) atTop (𝓝 0) := by
  simp only [mem_jointApproxPointSpectrum_iff]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦
    tendsto_iSup_norm_sub_eq_zero_iff_pointwise F f hx

/-- Definition 2.9 remark: `jointPointSpectrum F` is bounded in `C(Ω, ℂ)` by `‖F‖`. -/
theorem isBounded_jointPointSpectrum (F : C(Ω, H →L[ℂ] H)) :
    Bornology.IsBounded (jointPointSpectrum F) := by
  refine (Metric.isBounded_closedBall (x := (0 : C(Ω, ℂ))) (r := ‖F‖)).subset fun f hf ↦ ?_
  obtain ⟨x, hx, hFx⟩ := mem_jointPointSpectrum_iff.mp hf
  rw [mem_closedBall_zero_iff]
  refine (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun s ↦ ?_
  have h1 : ‖f s‖ = ‖F s x‖ := by
    calc ‖f s‖ = ‖f s‖ * ‖x‖ := by rw [hx, mul_one]
      _ = ‖f s • x‖ := (norm_smul (f s) x).symm
      _ = ‖F s x‖ := by rw [hFx s]
  rw [h1]
  exact ((F s).le_opNorm x).trans (by rw [hx, mul_one]; exact F.norm_coe_le_norm s)

/-- Definition 2.9 remark: `jointApproxPointSpectrum F` is bounded in `C(Ω, ℂ)` by `‖F‖`. -/
theorem isBounded_jointApproxPointSpectrum (F : C(Ω, H →L[ℂ] H)) :
    Bornology.IsBounded (jointApproxPointSpectrum F) := by
  refine (Metric.isBounded_closedBall (x := (0 : C(Ω, ℂ))) (r := ‖F‖)).subset fun f hf ↦ ?_
  obtain ⟨x, hx, hpt⟩ := (mem_jointApproxPointSpectrum_iff_pointwise F f).mp hf
  rw [mem_closedBall_zero_iff]
  refine (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun s ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (hpt s)) ε hε
  have hk_lt : ‖F s (x k) - f s • x k‖ < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk k le_rfl
  calc ‖f s‖ = ‖f s • x k‖ := by rw [norm_smul, hx k, mul_one]
    _ ≤ ‖f s • x k - F s (x k)‖ + ‖F s (x k)‖ := norm_le_norm_sub_add _ _
    _ = ‖F s (x k)‖ + ‖F s (x k) - f s • x k‖ := by rw [add_comm, norm_sub_rev]
    _ ≤ ‖F‖ + ε := by
      refine add_le_add ?_ hk_lt.le
      exact ((F s).le_opNorm (x k)).trans (by rw [hx k, mul_one]; exact F.norm_coe_le_norm s)

/-- Theorem 2.10(2): `q • σ_{ap}(F) ⊆ closure (W_q(F))` whenever `2 ≤ Module.rank ℂ H`,
`‖q‖ ≤ 1`, and `Ω` is compact. -/
theorem smul_jointApproxPointSpectrum_subset_closure_jointQNumericalRange
    (hH : (2 : Cardinal) ≤ Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (F : C(Ω, H →L[ℂ] H)) :
    (q • ·) '' jointApproxPointSpectrum F ⊆ closure (jointQNumericalRange F q) := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨x, hx, hunif⟩ := mem_jointApproxPointSpectrum_iff.mp hf
  have hxy : ∀ k : ℕ, ∃ y : H, (x k, y) ∈ qPairs H q := fun k ↦
    exists_mem_qPairs_of_norm_eq_one hH hq (hx k)
  choose y hy_pair using hxy
  have htend : Tendsto (fun k : ℕ ↦ jointCoeff F (x k) (y k)) atTop (𝓝 (q • f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hunif) ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsup_lt : ⨆ s : Ω, ‖F s (x k) - f s • x k‖ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)] using hN k hk
    rw [dist_eq_norm]
    have hle_sup : ‖jointCoeff F (x k) (y k) - q • f‖ ≤
        ⨆ s : Ω, ‖F s (x k) - f s • x k‖ := by
      have hbdd : BddAbove (Set.range fun s : Ω ↦ ‖F s (x k) - f s • x k‖) :=
        ⟨‖F‖ + ‖f‖, fun _ ⟨s, hs⟩ ↦ hs ▸ by
          calc ‖F s (x k) - f s • x k‖ ≤ ‖F s (x k)‖ + ‖f s • x k‖ := norm_sub_le _ _
            _ ≤ ‖F‖ + ‖f‖ := add_le_add
              (((F s).le_opNorm (x k)).trans (by rw [hx k, mul_one]; exact F.norm_coe_le_norm s))
              (by rw [norm_smul, hx k, mul_one]; exact f.norm_coe_le_norm s)⟩
      refine (ContinuousMap.norm_le _ (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).mpr fun s ↦ ?_
      have hpair := mem_qPairs_iff.mp (hy_pair k)
      have hcoeff : jointCoeff F (x k) (y k) s - (q • f) s =
          ⟪y k, F s (x k) - f s • x k⟫_ℂ := by
        rw [jointCoeff_apply, ContinuousMap.smul_apply, smul_eq_mul, inner_sub_right,
          inner_smul_right, hpair.2.2, mul_comm q (f s)]
      calc ‖(jointCoeff F (x k) (y k) - q • f) s‖
          = ‖⟪y k, F s (x k) - f s • x k⟫_ℂ‖ := by rw [ContinuousMap.sub_apply, hcoeff]
        _ ≤ ‖y k‖ * ‖F s (x k) - f s • x k‖ := norm_inner_le_norm _ _
        _ = ‖F s (x k) - f s • x k‖ := by rw [hpair.2.1, one_mul]
        _ ≤ ⨆ t : Ω, ‖F t (x k) - f t • x k‖ := le_ciSup hbdd s
    exact hle_sup.trans_lt hsup_lt
  exact mem_closure_of_tendsto htend
    (Eventually.of_forall fun k ↦ mem_jointQNumericalRange_iff.mpr ⟨x k, y k, hy_pair k, rfl⟩)

end JointSpectraCompact

section FiniteDimensionalCompactness

variable {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Theorem 2.12: when `H` is finite-dimensional and `Ω` is compact, `jointQNumericalRange F q`
is compact in `C(Ω, ℂ)`. -/
theorem isCompact_jointQNumericalRange [FiniteDimensional ℂ H] (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    IsCompact (jointQNumericalRange F q) := by
  have hcont : Continuous (fun p : H × H ↦ jointCoeff F p.1 p.2) := by
    rw [Metric.continuous_iff]
    rintro ⟨x, y⟩ ε hε
    let M : ℝ := max ‖F‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hF_le_M : ‖F‖ ≤ M := le_max_left _ _
    let δ : ℝ := min 1 (ε / (2 * M * (‖x‖ + ‖y‖ + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨δ, hδ_pos, fun ⟨x', y'⟩ hdist ↦ ?_⟩
    have hx' : ‖x' - x‖ < δ := by
      simpa [Prod.dist_eq, dist_eq_norm] using (le_max_left _ _).trans_lt hdist
    have hy' : ‖y' - y‖ < δ := by
      simpa [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hdist
    have hx'_le : ‖x'‖ ≤ ‖x‖ + 1 := by
      have h := norm_le_norm_sub_add x' x
      linarith [hx'.trans_le (min_le_left 1 _)]
    have hnorm_half : ‖jointCoeff F x' y' - jointCoeff F x y‖ ≤ ε / 2 := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
      have hsplit : jointCoeff F x' y' s - jointCoeff F x y s =
          ⟪y' - y, F s x'⟫_ℂ + ⟪y, F s (x' - x)⟫_ℂ := by
        simp only [jointCoeff_apply, inner_sub_left, map_sub, inner_sub_right]
        ring
      have hFs_le : ‖F s‖ ≤ M := (F.norm_coe_le_norm s).trans hF_le_M
      have h1 : ‖⟪y' - y, F s x'⟫_ℂ‖ ≤ ‖y' - y‖ * M * (‖x‖ + 1) := by
        calc ‖⟪y' - y, F s x'⟫_ℂ‖ ≤ ‖y' - y‖ * ‖F s x'‖ := norm_inner_le_norm _ _
          _ ≤ ‖y' - y‖ * (‖F s‖ * ‖x'‖) :=
            mul_le_mul_of_nonneg_left ((F s).le_opNorm x') (norm_nonneg _)
          _ ≤ ‖y' - y‖ * (M * (‖x‖ + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hFs_le hx'_le (norm_nonneg _) hM_pos.le)
              (norm_nonneg _)
          _ = ‖y' - y‖ * M * (‖x‖ + 1) := by ring
      have h2 : ‖⟪y, F s (x' - x)⟫_ℂ‖ ≤ ‖y‖ * M * ‖x' - x‖ := by
        calc ‖⟪y, F s (x' - x)⟫_ℂ‖ ≤ ‖y‖ * ‖F s (x' - x)‖ := norm_inner_le_norm _ _
          _ ≤ ‖y‖ * (‖F s‖ * ‖x' - x‖) :=
            mul_le_mul_of_nonneg_left ((F s).le_opNorm _) (norm_nonneg _)
          _ ≤ ‖y‖ * (M * ‖x' - x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFs_le (norm_nonneg _))
              (norm_nonneg _)
          _ = ‖y‖ * M * ‖x' - x‖ := by ring
      have hsum : ‖jointCoeff F x' y' s - jointCoeff F x y s‖ ≤
          M * (‖x‖ + ‖y‖ + 1) * δ := by
        calc ‖(jointCoeff F x' y' - jointCoeff F x y) s‖
            = ‖jointCoeff F x' y' s - jointCoeff F x y s‖ := rfl
          _ = ‖⟪y' - y, F s x'⟫_ℂ + ⟪y, F s (x' - x)⟫_ℂ‖ := by rw [hsplit]
          _ ≤ ‖⟪y' - y, F s x'⟫_ℂ‖ + ‖⟪y, F s (x' - x)⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖y' - y‖ * M * (‖x‖ + 1) + ‖y‖ * M * ‖x' - x‖ := add_le_add h1 h2
          _ ≤ δ * M * (‖x‖ + 1) + ‖y‖ * M * δ := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hy'.le hM_pos.le) (by positivity)
            · exact mul_le_mul_of_nonneg_left hx'.le (by positivity)
          _ = M * (‖x‖ + ‖y‖ + 1) * δ := by ring
      have hδ_le : M * (‖x‖ + ‖y‖ + 1) * δ ≤ ε / 2 := by
        have hle := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (2 * M * (‖x‖ + ‖y‖ + 1))))
          (show 0 ≤ M * (‖x‖ + ‖y‖ + 1) by positivity)
        have hpos_den : M * (‖x‖ + ‖y‖ + 1) ≠ 0 := by positivity
        calc M * (‖x‖ + ‖y‖ + 1) * δ ≤ M * (‖x‖ + ‖y‖ + 1) * (ε / (2 * M * (‖x‖ + ‖y‖ + 1))) :=
            hle
          _ = ε / 2 := by field_simp [hpos_den]
      exact (ContinuousMap.sub_apply (jointCoeff F x' y') (jointCoeff F x y) s).symm ▸
        hsum.trans hδ_le
    rw [dist_eq_norm]
    linarith
  exact (isCompact_qPairs (E := H) q).image hcont

/-- Corollary 2.13: when `H` is finite-dimensional, the joint $q$-numerical range
`tupleQNumericalRange T q` of any $n$-tuple `T : Fin n → H →L[ℂ] H` is compact in `ℂ^n`. -/
theorem isCompact_tupleQNumericalRange [FiniteDimensional ℂ H] {n : ℕ}
    (T : Fin n → H →L[ℂ] H) (q : ℂ) :
    IsCompact (tupleQNumericalRange T q) := by
  rw [← tupleToContinuousMap_jointQNumericalRange]
  exact (isCompact_jointQNumericalRange (tupleToContinuousMap T) q).image
    (continuous_pi fun i ↦ continuous_eval_const i)

end FiniteDimensionalCompactness

end Papers.arxiv_2610_32504
