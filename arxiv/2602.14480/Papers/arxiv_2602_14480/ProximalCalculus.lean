module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Papers.arxiv_2602_14480.OperatorReformulation

/-!
# Euclidean Proximal Calculus and Separable Step-3 Block Updates

This module instantiates the canonical Hilbert proximal operator `VariationalAnalysis.proximalOp`
(bridged to `TauCeti.proximalMap`, `EuclideanSpace.softThreshold`, and
`Optimization.blockSoftThreshold`) and formalizes the sequential sparse-group-lasso proximal
decomposition and the closed-form separable Step-3 updates for `\Omega/\sigma`, `\Phi/\sigma`, and
`\Psi/\sigma` from Sections 1 and 4 (lines 185–189 and 801–828 of
`GGFL_arxiv.tex`) of `arXiv:2602.14480v1`. The primal-dual KKT
system and existence proof live in `Papers.arxiv_2602_14480.KKTSystem`.

## Main declarations

* **Canonical proximal bridges**: `proximalOp_coe_spec`, `proximalOp_coe_eq_iff`,
  `isFirmlyNonexpansive_proximalOp_coe`, `proximalOp_eq_tauCeti_proximalMap`,
  `proximalOp_mul_coe_eq`, `proximalOp_mul_norm`, `proximalOp_mul_l1_eq_softThreshold`,
  `proximalOp_homog_add_l2`.
* **Separable Step-3 proximal updates**: `proximalOp_tempReg_apply`,
  `proximalOp_tempReg_one_apply`, `proximalOp_tempReg_two_apply`,
  `proximalOp_tempReg_two_eq_blockSoftThreshold`, `proximalOp_spatialReg_apply`,
  `proximalOp_spatialReg_one_apply`, `proximalOp_spatialReg_two_apply`,
  `proximalOp_sparseGroupReg_apply`, `proximalOp_sparseGroupReg_apply_softThreshold`,
  `proximalOp_sparseGroupReg_apply_closed`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`:
* Notations (lines 185–189): `proximalOp_coe_spec`, `proximalOp_coe_eq_iff`,
  `isFirmlyNonexpansive_proximalOp_coe`.
* Section `\label{sec: updata_complexity}`, Step-3 proximal updates (lines 801–828):
  `proximalOp_tempReg_apply`, `proximalOp_spatialReg_apply`, `proximalOp_sparseGroupReg_apply`,
  `proximalOp_sparseGroupReg_apply_softThreshold`, `proximalOp_sparseGroupReg_apply_closed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology
open Filter

/-! ### 1. Canonical Hilbert Proximal Instantiations and Sequential Decomposition -/

private lemma isProperPotential_coe {E : Type*} [Nonempty E] (h : E → ℝ) :
    VariationalAnalysis.IsProperPotential (fun z ↦ (h z : EReal)) :=
  let ⟨z₀⟩ := ‹Nonempty E›
  ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨z₀, EReal.coe_ne_top _⟩⟩

private lemma convex_epigraph_coe {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → ℝ} (hconv : ConvexOn ℝ Set.univ h) :
    Convex ℝ {q : E × ℝ | ((h q.1 : ℝ) : EReal) ≤ q.2} := by
  convert hconv.convex_epigraph using 1
  ext ⟨z, r⟩
  simp [EReal.coe_le_coe_iff]

private lemma lowerSemicontinuous_coe {E : Type*} [TopologicalSpace E]
    {h : E → ℝ} (hcont : Continuous h) :
    LowerSemicontinuous (fun z ↦ (h z : EReal)) :=
  (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

section ProximalInstantiations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Variational subgradient inequality for `VariationalAnalysis.proximalOp` on convex continuous
real functions `h : E → ℝ` (no nonnegativity assumption required). -/
theorem proximalOp_coe_spec {h : E → ℝ} (hconv : ConvexOn ℝ Set.univ h) (hcont : Continuous h)
    (x z : E) :
    h (VariationalAnalysis.proximalOp (fun u ↦ (h u : EReal)) 1 x) +
        ⟪x - VariationalAnalysis.proximalOp (fun u ↦ (h u : EReal)) 1 x,
          z - VariationalAnalysis.proximalOp (fun u ↦ (h u : EReal)) 1 x⟫_ℝ ≤ h z := by
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    (isProperPotential_coe h) (convex_epigraph_coe hconv) (lowerSemicontinuous_coe hcont)
    zero_lt_one x
  rw [NNReal.coe_one, inv_one, one_smul] at hsub
  simpa only [innerₗ_apply_apply, real_inner_comm] using
    (TauCeti.mem_subdifferential_coe_iff (innerₗ E) h).mp hsub z

/-- Exact subgradient characterization of `VariationalAnalysis.proximalOp` for convex continuous
`h : E → ℝ`. -/
theorem proximalOp_coe_eq_iff {h : E → ℝ} (hconv : ConvexOn ℝ Set.univ h) (hcont : Continuous h)
    (x y : E) :
    VariationalAnalysis.proximalOp (fun u ↦ (h u : EReal)) 1 x = y ↔
      ∀ z : E, h y + ⟪x - y, z - y⟫_ℝ ≤ h z := by
  rw [eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_coe h) (convex_epigraph_coe hconv) (lowerSemicontinuous_coe hcont)
    zero_lt_one, NNReal.coe_one, inv_one, one_smul, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]

/-- Firm nonexpansiveness of `VariationalAnalysis.proximalOp` for convex continuous `h : E → ℝ`. -/
theorem isFirmlyNonexpansive_proximalOp_coe {h : E → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) :
    IsFirmlyNonexpansive (VariationalAnalysis.proximalOp (fun u ↦ (h u : EReal)) 1) :=
  VariationalAnalysis.isFirmlyNonexpansive_proximalOp
    (isProperPotential_coe h) (convex_epigraph_coe hconv) (lowerSemicontinuous_coe hcont)
    zero_lt_one

/-- Canonical agreement between `VariationalAnalysis.proximalOp` and `TauCeti.proximalMap` for
any proper, convex-epigraph, lower-semicontinuous functional and positive step `0 < τ`. -/
theorem proximalOp_eq_tauCeti_proximalMap {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : E × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : E) :
    VariationalAnalysis.proximalOp φ τ x = TauCeti.proximalMap φ τ x := by
  have hp := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hφ hconv hlsc hτ x
  have hsub := VariationalAnalysis.subsingleton_moreauYosidaResolvent hτ hφ.ne_bot hconv
    hφ.exists_ne_top x
  exact hsub hp (TauCeti.proximalMap_mem_of_nonempty ⟨_, hp⟩)

/-- Scaling equivalence relating `prox_{c h}` at unit step to `prox_{c · h}` (`0 < c`). -/
theorem proximalOp_mul_coe_eq {h : E → ℝ} (hconv : ConvexOn ℝ Set.univ h) (hcont : Continuous h)
    {c : ℝ} (hc : 0 < c) (x : E) :
    VariationalAnalysis.proximalOp (fun u : E ↦ ((c * h u : ℝ) : EReal)) 1 x =
      VariationalAnalysis.proximalOp (fun u : E ↦ (h u : EReal)) ⟨c, hc.le⟩ x := by
  set y := VariationalAnalysis.proximalOp (fun u : E ↦ (h u : EReal)) ⟨c, hc.le⟩ x
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    (isProperPotential_coe h) (convex_epigraph_coe hconv) (lowerSemicontinuous_coe hcont)
    (show (0 : ℝ≥0) < ⟨c, hc.le⟩ from hc) x
  have hsub' := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) h).mp hsub
  have hconv_mul : ConvexOn ℝ Set.univ (fun u : E ↦ c * h u) := by
    simpa only [smul_eq_mul] using hconv.smul hc.le
  rw [proximalOp_coe_eq_iff hconv_mul (continuous_const.mul hcont)]
  intro z
  have hz := hsub' z
  change h y + (innerₗ E) (z - y) (((c : ℝ)⁻¹) • (x - y)) ≤ h z at hz
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at hz
  have hm := mul_le_mul_of_nonneg_left hz hc.le
  have hmc : c * (c⁻¹ * ⟪x - y, z - y⟫_ℝ) = ⟪x - y, z - y⟫_ℝ := by
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  linarith

/-- Closed-form Euclidean block soft-thresholding `prox_{β ‖·‖₂}(v)` (`0 ≤ β`) instantiated via
`VariationalAnalysis.proximalOp_norm`. -/
theorem proximalOp_mul_norm {β : ℝ} (hβ : 0 ≤ β) (v : E) :
    VariationalAnalysis.proximalOp (fun x : E ↦ ((β * ‖x‖ : ℝ) : EReal)) 1 v =
      if ‖v‖ ≤ β then 0 else (1 - β / ‖v‖) • v := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have hconv0 : ConvexOn ℝ Set.univ (fun x : E ↦ (0 : ℝ) * ‖x‖) := by
      simpa only [smul_eq_mul] using (convexOn_norm convex_univ).smul (le_refl (0 : ℝ))
    have hcont0 : Continuous (fun x : E ↦ (0 : ℝ) * ‖x‖) :=
      continuous_const.mul (continuous_norm (E := E))
    rw [proximalOp_coe_eq_iff hconv0 hcont0]
    intro z
    by_cases hv : ‖v‖ ≤ 0
    · have hv0 : v = 0 := norm_le_zero_iff.mp hv
      simp [hv0]
    · simp [hv]
  · rw [proximalOp_mul_coe_eq (convexOn_norm convex_univ) (continuous_norm (E := E)) hβ_pos v,
      VariationalAnalysis.proximalOp_norm (show (0 : ℝ≥0) < ⟨β, hβ_pos.le⟩ from hβ_pos) v]
    rfl

/-- Closed-form weighted `ℓ₁` proximal map `prox_{ω ‖·‖₁}(v) = EuclideanSpace.softThreshold ω v`
(`0 ≤ ω`) via `Optimization.weightedL1` and `EuclideanSpace.proximal_gap_softThreshold`. -/
theorem proximalOp_mul_l1_eq_softThreshold {ι : Type*} [Fintype ι] {ω : ℝ} (hω : 0 ≤ ω)
    (v : EuclideanSpace ℝ ι) :
    VariationalAnalysis.proximalOp
        (fun u : EuclideanSpace ℝ ι ↦ ((ω * ‖WithLp.toLp 1 u.ofLp‖ : ℝ) : EReal)) 1 v =
      EuclideanSpace.softThreshold ω v := by
  have hfn : (fun u : EuclideanSpace ℝ ι ↦ ((ω * ‖WithLp.toLp 1 u.ofLp‖ : ℝ) : EReal)) =
      fun u : EuclideanSpace ℝ ι ↦ (Optimization.weightedL1 ω u : EReal) := by
    ext u
    simp only [Optimization.weightedL1_def, PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  rw [hfn, proximalOp_coe_eq_iff (Optimization.convexOn_weightedL1 hω)
    (Optimization.continuous_weightedL1 ω)]
  intro z
  set p := EuclideanSpace.softThreshold ω v
  have hgap := EuclideanSpace.proximal_gap_softThreshold hω v z
  have hid : ‖v - z‖ ^ 2 = ‖v - p‖ ^ 2 + ‖z - p‖ ^ 2 - 2 * ⟪z - p, v - p⟫_ℝ := by
    rw [show v - z = (v - p) - (z - p) by abel, norm_sub_sq_real, real_inner_comm (v - p) (z - p)]
    ring
  rw [Optimization.weightedL1_def, Optimization.weightedL1_def, real_inner_comm]
  linarith

/-- Sequential proximal decomposition `prox_{g + β ‖·‖₂}(u) = prox_{β ‖·‖₂}(prox_g(u))` for any
positively `2`-homogeneous convex continuous function `g : E → ℝ` (`0 ≤ β`). -/
theorem proximalOp_homog_add_l2 {g : E → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_cont : Continuous g) (hg_two : ∀ x : E, g ((2 : ℝ) • x) = 2 * g x)
    {β : ℝ} (hβ : 0 ≤ β) (u : E) :
    VariationalAnalysis.proximalOp (fun x : E ↦ ((g x + β * ‖x‖ : ℝ) : EReal)) 1 u =
      VariationalAnalysis.proximalOp (fun x : E ↦ ((β * ‖x‖ : ℝ) : EReal)) 1
        (VariationalAnalysis.proximalOp (fun x : E ↦ (g x : EReal)) 1 u) := by
  let v := VariationalAnalysis.proximalOp (fun x : E ↦ (g x : EReal)) 1 u
  let y := VariationalAnalysis.proximalOp (fun x : E ↦ ((β * ‖x‖ : ℝ) : EReal)) 1 v
  have hconv : ConvexOn ℝ Set.univ (fun x : E ↦ g x + β * ‖x‖) :=
    hg_conv.add ((convexOn_norm convex_univ).smul hβ)
  have hcont : Continuous (fun x : E ↦ g x + β * ‖x‖) := hg_cont.add (by fun_prop)
  rw [proximalOp_coe_eq_iff hconv hcont]; intro z
  have hy_spec : β * ‖y‖ + ⟪v - y, z - y⟫_ℝ ≤ β * ‖z‖ :=
    proximalOp_coe_spec ((convexOn_norm convex_univ).smul hβ) (by fun_prop) v z
  have hv_spec_z : g v + ⟪u - v, z - v⟫_ℝ ≤ g z := proximalOp_coe_spec hg_conv hg_cont u z
  have hv_spec_2v : ⟪u - v, v⟫_ℝ ≤ g v := by
    have h2 := proximalOp_coe_spec hg_conv hg_cont u ((2 : ℝ) • v)
    rw [hg_two v, two_smul, add_sub_cancel_right] at h2; linarith
  have hy_form : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ y = c • v ∧ g y = c * g v := by
    have hy_eq : y = if ‖v‖ ≤ β then 0 else (1 - β / ‖v‖) • v := proximalOp_mul_norm hβ v
    rw [hy_eq]
    split_ifs with hv
    · refine ⟨0, le_rfl, zero_le_one, by simp, ?_⟩
      have h0 : g (0 : E) = 0 := by
        have := hg_two 0; rw [smul_zero] at this; linarith
      simp [h0]
    · push Not at hv
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hβ hv
      refine ⟨1 - β / ‖v‖, sub_nonneg.mpr ((div_le_one hv_pos).mpr hv.le),
        sub_le_self 1 (div_nonneg hβ hv_pos.le), rfl, ?_⟩
      have hc0 : 0 ≤ 1 - β / ‖v‖ := sub_nonneg.mpr ((div_le_one hv_pos).mpr hv.le)
      have hc1 : 1 - β / ‖v‖ ≤ 1 := sub_le_self 1 (div_nonneg hβ hv_pos.le)
      have h1 : g ((1 - β / ‖v‖) • v) ≤ (1 - β / ‖v‖) * g v := by
        have h0 : g (0 : E) = 0 := by
          have := hg_two 0; rw [smul_zero] at this; linarith
        simpa [h0] using hg_conv.2 (Set.mem_univ (0 : E)) (Set.mem_univ v)
          (sub_nonneg.mpr hc1) hc0 (by ring)
      have h2 : (1 - β / ‖v‖) * g v ≤ g ((1 - β / ‖v‖) • v) := by
        let t : ℝ := 1 / (1 + β / ‖v‖)
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [div_nonneg hβ hv_pos.le])
        have hvt : t • ((1 - β / ‖v‖) • v) + (1 - t) • ((2 : ℝ) • v) = v := by
          rw [smul_smul, smul_smul, ← add_smul]
          have hcoeff : t * (1 - β / ‖v‖) + (1 - t) * 2 = 1 := by
            dsimp [t]; field_simp [show 1 + β / ‖v‖ ≠ 0 by positivity]; ring
          rw [hcoeff, one_smul]
        have hcv := hg_conv.2 (Set.mem_univ ((1 - β / ‖v‖) • v)) (Set.mem_univ ((2 : ℝ) • v))
          ht0 (sub_nonneg.mpr ht1) (by ring)
        rw [hvt, hg_two v] at hcv
        simp only [smul_eq_mul] at hcv
        have hcoeff_t : 1 - 2 * (1 - t) = t * (1 - β / ‖v‖) := by
          dsimp [t]; field_simp [show 1 + β / ‖v‖ ≠ 0 by positivity]; ring
        have hsub_t : (1 - 2 * (1 - t)) * g v ≤ t * g ((1 - β / ‖v‖) • v) := by linarith
        have hmul_eq : t * ((1 - β / ‖v‖) * g v) = (1 - 2 * (1 - t)) * g v := by
          rw [hcoeff_t]; ring
        exact le_of_mul_le_mul_left (hmul_eq.symm ▸ hsub_t) (by positivity : 0 < t)
      exact le_antisymm h1 h2
  obtain ⟨c, hc0, hc1, hyc, hgy⟩ := hy_form
  have hinner_split : ⟪u - y, z - y⟫_ℝ =
      ⟪u - v, z - v⟫_ℝ + (1 - c) * ⟪u - v, v⟫_ℝ + ⟪v - y, z - y⟫_ℝ := by
    have hu_split : u - y = (u - v) + (v - y) := by abel
    have hz_split : z - y = (z - v) + (1 - c) • v := by
      rw [hyc, sub_smul, one_smul]; abel
    rw [hu_split, inner_add_left]
    congr 1
    rw [hz_split, inner_add_right, real_inner_smul_right]
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have h2v : (1 - c) * ⟪u - v, v⟫_ℝ ≤ (1 - c) * g v := mul_le_mul_of_nonneg_left hv_spec_2v h1c
  have hg_ineq : g y + ⟪u - v, z - v⟫_ℝ + (1 - c) * ⟪u - v, v⟫_ℝ ≤ g z := by
    linarith [hv_spec_z, h2v, hgy]
  linarith

end ProximalInstantiations

/-! ### 2. Separable Step-3 Proximal Updates for `Ω/σ`, `Φ/σ`, and `Ψ/σ` -/

private lemma convexOn_lp_row {s : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin s) ↦ c * ‖WithLp.toLp p v.ofLp‖) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : WithLp.toLp p (a • v₁ + b • v₂).ofLp =
      a • WithLp.toLp p v₁.ofLp + b • WithLp.toLp p v₂.ofLp := rfl
  dsimp only
  rw [hlin]
  calc c * ‖a • WithLp.toLp p v₁.ofLp + b • WithLp.toLp p v₂.ofLp‖
      ≤ c * (a * ‖WithLp.toLp p v₁.ofLp‖ + b * ‖WithLp.toLp p v₂.ofLp‖) :=
        mul_le_mul_of_nonneg_left ((convexOn_norm convex_univ).2 (Set.mem_univ _)
          (Set.mem_univ _) ha hb hab) hc
    _ = a * (c * ‖WithLp.toLp p v₁.ofLp‖) + b * (c * ‖WithLp.toLp p v₂.ofLp‖) := by ring

private lemma continuous_lp_row {s : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin s) ↦ c * ‖WithLp.toLp p v.ofLp‖) := by
  have hmap : Continuous (fun v : EuclideanSpace ℝ (Fin s) ↦ WithLp.toLp p v.ofLp) :=
    (PiLp.continuous_toLp p (fun _ : Fin s ↦ ℝ)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin s ↦ ℝ))
  exact continuous_const.mul ((continuous_norm (E := PiLp p (fun _ : Fin s ↦ ℝ))).comp hmap)

/-- Row-wise closed-form proximal update for `(1 / σ) * tempReg p lamt` (line 820). -/
theorem proximalOp_tempReg_apply {t s m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {lamt σ : ℝ}
    (hlamt : 0 ≤ lamt) (hσ : 0 < σ) (W : MultiTensor (t - 1) s m)
    (r : Fin m) (i : Fin (t - 1)) :
    VariationalAnalysis.proximalOp
        (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1 W r i =
      WithLp.ofLp (VariationalAnalysis.proximalOp
        (fun v : EuclideanSpace ℝ (Fin s) ↦ (((lamt / σ) * ‖WithLp.toLp p v.ofLp‖ : ℝ) : EReal))
        1 (WithLp.toLp 2 fun j : Fin s ↦ W r i j)) := by
  let rowProx (r' : Fin m) (i' : Fin (t - 1)) : EuclideanSpace ℝ (Fin s) :=
    VariationalAnalysis.proximalOp
      (fun v : EuclideanSpace ℝ (Fin s) ↦ (((lamt / σ) * ‖WithLp.toLp p v.ofLp‖ : ℝ) : EReal))
      1 (WithLp.toLp 2 fun j : Fin s ↦ W r' i' j)
  let Wstar : MultiTensor (t - 1) s m :=
    WithLp.toLp 2 fun r' ↦ Matrix.of fun i' j' ↦ rowProx r' i' j'
  have hconv_row := convexOn_lp_row (s := s) p (div_nonneg hlamt hσ.le)
  have hcont_row := continuous_lp_row (s := s) p (lamt / σ)
  have hconv_W : ConvexOn ℝ Set.univ
      (fun W' : MultiTensor (t - 1) s m ↦ (1 / σ) * tempReg p lamt W') := by
    refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
    simp only [tempReg_def, smul_eq_mul, Finset.mul_sum]
    have hsum : ∑ r' : Fin m, ∑ i' : Fin (t - 1),
        (1 / σ) * (lamt * ‖WithLp.toLp p (fun j : Fin s ↦ (a • W₁ + b • W₂) r' i' j)‖) ≤
        ∑ r' : Fin m, ∑ i' : Fin (t - 1),
          (a * ((1 / σ) * (lamt * ‖WithLp.toLp p (fun j : Fin s ↦ W₁ r' i' j)‖)) +
           b * ((1 / σ) * (lamt * ‖WithLp.toLp p (fun j : Fin s ↦ W₂ r' i' j)‖))) := by
      refine Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun i' _ ↦ ?_
      have hterm := hconv_row.2
        (Set.mem_univ (WithLp.toLp 2 fun j : Fin s ↦ W₁ r' i' j))
        (Set.mem_univ (WithLp.toLp 2 fun j : Fin s ↦ W₂ r' i' j)) ha hb hab
      dsimp only [smul_eq_mul] at hterm
      have hlhs : (WithLp.toLp p (fun j : Fin s ↦ (a • W₁ + b • W₂) r' i' j)) =
          WithLp.toLp p (a • WithLp.toLp 2 (fun j ↦ W₁ r' i' j) +
            b • WithLp.toLp 2 (fun j ↦ W₂ r' i' j)).ofLp := rfl
      have h1 : (WithLp.toLp p (WithLp.toLp 2 fun j : Fin s ↦ W₁ r' i' j).ofLp) =
          WithLp.toLp p (fun j : Fin s ↦ W₁ r' i' j) := rfl
      have h2 : (WithLp.toLp p (WithLp.toLp 2 fun j : Fin s ↦ W₂ r' i' j).ofLp) =
          WithLp.toLp p (fun j : Fin s ↦ W₂ r' i' j) := rfl
      rw [hlhs]; rw [h1, h2] at hterm
      have hdiv : (1 / σ) * (lamt * ‖WithLp.toLp p
            (a • WithLp.toLp 2 (fun j ↦ W₁ r' i' j) +
              b • WithLp.toLp 2 (fun j ↦ W₂ r' i' j)).ofLp‖) =
          (lamt / σ) * ‖WithLp.toLp p
            (a • WithLp.toLp 2 (fun j ↦ W₁ r' i' j) +
              b • WithLp.toLp 2 (fun j ↦ W₂ r' i' j)).ofLp‖ := by ring
      have hr1 : a * ((1 / σ) * (lamt * ‖WithLp.toLp p (fun j : Fin s ↦ W₁ r' i' j)‖)) =
          a * ((lamt / σ) * ‖WithLp.toLp p (fun j : Fin s ↦ W₁ r' i' j)‖) := by ring
      have hr2 : b * ((1 / σ) * (lamt * ‖WithLp.toLp p (fun j : Fin s ↦ W₂ r' i' j)‖)) =
          b * ((lamt / σ) * ‖WithLp.toLp p (fun j : Fin s ↦ W₂ r' i' j)‖) := by ring
      linarith
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
  have hcont_W : Continuous (fun W' : MultiTensor (t - 1) s m ↦ (1 / σ) * tempReg p lamt W') := by
    simp only [tempReg_def]
    refine continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun r' _ ↦
      continuous_finsetSum Finset.univ fun i' _ ↦ ?_))
    have hvec : Continuous (fun W' : MultiTensor (t - 1) s m ↦
        (WithLp.toLp 2 (fun j : Fin s ↦ W' r' i' j) : EuclideanSpace ℝ (Fin s))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin s ↦ ℝ)).comp
        (continuous_pi fun j ↦ (continuous_apply j).comp ((continuous_apply i').comp
          (PiLp.continuous_apply 2 _ r')))
    have hmap : Continuous (fun v : EuclideanSpace ℝ (Fin s) ↦ WithLp.toLp p v.ofLp) :=
      (PiLp.continuous_toLp p (fun _ : Fin s ↦ ℝ)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin s ↦ ℝ))
    exact continuous_norm.comp (hmap.comp hvec)
  have heq : VariationalAnalysis.proximalOp
      (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1 W =
      Wstar := by
    rw [proximalOp_coe_eq_iff hconv_W hcont_W]; intro W'
    have hrow (r' : Fin m) (i' : Fin (t - 1)) :=
      proximalOp_coe_spec hconv_row hcont_row
        (WithLp.toLp 2 fun j : Fin s ↦ W r' i' j)
        (WithLp.toLp 2 fun j : Fin s ↦ W' r' i' j)
    have hsum := Finset.sum_le_sum fun r' (_ : r' ∈ Finset.univ) ↦
      Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) ↦ hrow r' i'
    simp only [PiLp.inner_apply, PiLp.sub_apply] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have h_inner_eq : ⟪W - Wstar, W' - Wstar⟫_ℝ =
        ∑ r' : Fin m, ∑ i' : Fin (t - 1), ∑ j' : Fin s,
          (W' r' i' j' - rowProx r' i' j') * (W r' i' j' - rowProx r' i' j') := by
      simp only [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, PiLp.sub_apply,
        Matrix.sub_apply]
      refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun i' _ ↦
        Finset.sum_congr rfl fun j' _ ↦ ?_
      dsimp [Wstar, rowProx]; ring
    have h_reg_lhs : (1 / σ) * tempReg p lamt Wstar =
        ∑ r' : Fin m, ∑ i' : Fin (t - 1), (lamt / σ) * ‖WithLp.toLp p (rowProx r' i').ofLp‖ := by
      simp only [tempReg_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      dsimp [Wstar, rowProx]; ring
    have h_reg_rhs : (1 / σ) * tempReg p lamt W' =
        ∑ r' : Fin m, ∑ i' : Fin (t - 1),
          (lamt / σ) * ‖WithLp.toLp p (WithLp.toLp 2 fun j : Fin s ↦ W' r' i' j).ofLp‖ := by
      simp only [tempReg_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      ring
    rw [h_inner_eq, h_reg_lhs, h_reg_rhs]
    exact hsum
  rw [heq]; rfl

/-- Closed-form `p = 1` row-wise soft-thresholding update for `(1 / σ) * tempReg 1 lamt`. -/
theorem proximalOp_tempReg_one_apply {t s m : ℕ} {lamt σ : ℝ}
    (hlamt : 0 ≤ lamt) (hσ : 0 < σ) (W : MultiTensor (t - 1) s m)
    (r : Fin m) (i : Fin (t - 1)) :
    VariationalAnalysis.proximalOp
        (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg 1 lamt W' : ℝ) : EReal)) 1 W r i =
      WithLp.ofLp
        (EuclideanSpace.softThreshold (lamt / σ) (WithLp.toLp 2 fun j : Fin s ↦ W r i j)) := by
  rw [proximalOp_tempReg_apply 1 hlamt hσ W r i,
    proximalOp_mul_l1_eq_softThreshold (div_nonneg hlamt hσ.le)]

/-- Closed-form `p = 2` row-wise block soft-thresholding update for `(1 / σ) * tempReg 2 lamt`. -/
theorem proximalOp_tempReg_two_apply {t s m : ℕ} {lamt σ : ℝ}
    (hlamt : 0 ≤ lamt) (hσ : 0 < σ) (W : MultiTensor (t - 1) s m)
    (r : Fin m) (i : Fin (t - 1)) :
    let v : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 fun j : Fin s ↦ W r i j;
    VariationalAnalysis.proximalOp
        (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg 2 lamt W' : ℝ) : EReal)) 1 W r i =
      if ‖v‖ ≤ lamt / σ then 0 else (1 - (lamt / σ) / ‖v‖) • v.ofLp := by
  intro v
  have heq : (fun u : EuclideanSpace ℝ (Fin s) ↦
      (((lamt / σ) * ‖WithLp.toLp 2 u.ofLp‖ : ℝ) : EReal)) =
      fun u : EuclideanSpace ℝ (Fin s) ↦ (((lamt / σ) * ‖u‖ : ℝ) : EReal) := rfl
  rw [proximalOp_tempReg_apply 2 hlamt hσ W r i, heq,
    proximalOp_mul_norm (div_nonneg hlamt hσ.le) v]
  split_ifs <;> rfl

/-- Exact agreement between `p = 2` temporal proximal update and
`Optimization.blockSoftThreshold`. -/
theorem proximalOp_tempReg_two_eq_blockSoftThreshold {t s m : ℕ} {lamt σ : ℝ}
    (hlamt : 0 ≤ lamt) (hσ : 0 < σ) (W : MultiTensor (t - 1) s m)
    (r : Fin m) (i : Fin (t - 1)) :
    let Wblock : PiLp 2 (fun _ : Fin m × Fin (t - 1) ↦ EuclideanSpace ℝ (Fin s)) :=
      WithLp.toLp 2 fun p' ↦ WithLp.toLp 2 fun j ↦ W p'.1 p'.2 j;
    VariationalAnalysis.proximalOp
        (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg 2 lamt W' : ℝ) : EReal)) 1 W r i =
      (Optimization.blockSoftThreshold (lamt / σ) Wblock (r, i)).ofLp := by
  intro Wblock
  rw [proximalOp_tempReg_two_apply hlamt hσ W r i]
  set v : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 fun j : Fin s ↦ W r i j
  have hvb : Wblock (r, i) = v := rfl
  by_cases hv : ‖v‖ ≤ lamt / σ
  · simp only [hv, ↓reduceIte,
      Optimization.blockSoftThreshold_apply_of_norm_le Wblock (hvb ▸ hv)]; rfl
  · push Not at hv
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (div_nonneg hlamt hσ.le) hv
    simp only [not_le.mpr hv, ↓reduceIte,
      Optimization.blockSoftThreshold_apply_of_lt_norm Wblock (hvb ▸ hv) (hvb ▸ hv_pos), hvb]
    rfl

/-- Column-wise closed-form proximal update for `(1 / σ) * spatialReg q G w lamg` (line 822). -/
theorem proximalOp_spatialReg_apply {t s m : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {lamg σ : ℝ} (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ)
    (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) (r : Fin m)
    (idx : Fin (Fintype.card (SpatialEdge G))) (i : Fin t) :
    VariationalAnalysis.proximalOp
        (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
          (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1 Z r i idx =
      (VariationalAnalysis.proximalOp
        (fun v : EuclideanSpace ℝ (Fin t) ↦
          (((lamg * w (spatialEdgeOfFin G idx) / σ) * ‖WithLp.toLp q v.ofLp‖ : ℝ) : EReal)) 1
        (WithLp.toLp 2 fun i' : Fin t ↦ Z r i' idx)) i := by
  let colProx (r' : Fin m) (idx' : Fin (Fintype.card (SpatialEdge G))) :
      EuclideanSpace ℝ (Fin t) :=
    VariationalAnalysis.proximalOp
      (fun v : EuclideanSpace ℝ (Fin t) ↦
        (((lamg * w (spatialEdgeOfFin G idx') / σ) * ‖WithLp.toLp q v.ofLp‖ : ℝ) : EReal)) 1
      (WithLp.toLp 2 fun i' : Fin t ↦ Z r' i' idx')
  let Zstar : MultiTensor t (Fintype.card (SpatialEdge G)) m :=
    WithLp.toLp 2 fun r' ↦ Matrix.of fun i' idx' ↦ colProx r' idx' i'
  have hconv_col (idx' : Fin (Fintype.card (SpatialEdge G))) :=
    convexOn_lp_row (s := t) q
      (div_nonneg (mul_nonneg hlamg (hw (spatialEdgeOfFin G idx'))) hσ.le)
  have hcont_col (idx' : Fin (Fintype.card (SpatialEdge G))) :=
    continuous_lp_row (s := t) q (lamg * w (spatialEdgeOfFin G idx') / σ)
  have hconv_Z : ConvexOn ℝ Set.univ
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (1 / σ) * spatialReg q G w lamg Z') := by
    refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [spatialReg_def, smul_eq_mul, Finset.mul_sum]
    have hsum : ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)),
        (1 / σ) * (lamg * (w (spatialEdgeOfFin G idx') *
          ‖WithLp.toLp q (fun i' : Fin t ↦ (a • Z₁ + b • Z₂) r' i' idx')‖)) ≤
        ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)),
          (a * ((1 / σ) * (lamg * (w (spatialEdgeOfFin G idx') *
            ‖WithLp.toLp q (fun i' : Fin t ↦ Z₁ r' i' idx')‖))) +
           b * ((1 / σ) * (lamg * (w (spatialEdgeOfFin G idx') *
            ‖WithLp.toLp q (fun i' : Fin t ↦ Z₂ r' i' idx')‖)))) := by
      refine Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun idx' _ ↦ ?_
      have hterm := (hconv_col idx').2
        (Set.mem_univ (WithLp.toLp 2 fun i' : Fin t ↦ Z₁ r' i' idx'))
        (Set.mem_univ (WithLp.toLp 2 fun i' : Fin t ↦ Z₂ r' i' idx')) ha hb hab
      dsimp only [smul_eq_mul] at hterm
      have hlhs : (WithLp.toLp q (fun i' : Fin t ↦ (a • Z₁ + b • Z₂) r' i' idx')) =
          WithLp.toLp q (a • WithLp.toLp 2 (fun i' ↦ Z₁ r' i' idx') +
            b • WithLp.toLp 2 (fun i' ↦ Z₂ r' i' idx')).ofLp := rfl
      have h1 : (WithLp.toLp q (WithLp.toLp 2 fun i' : Fin t ↦ Z₁ r' i' idx').ofLp) =
          WithLp.toLp q (fun i' : Fin t ↦ Z₁ r' i' idx') := rfl
      have h2 : (WithLp.toLp q (WithLp.toLp 2 fun i' : Fin t ↦ Z₂ r' i' idx').ofLp) =
          WithLp.toLp q (fun i' : Fin t ↦ Z₂ r' i' idx') := rfl
      rw [hlhs]; rw [h1, h2] at hterm
      have hdiv : (1 / σ) * (lamg * (w (spatialEdgeOfFin G idx') *
            ‖WithLp.toLp q (a • WithLp.toLp 2 (fun i' ↦ Z₁ r' i' idx') +
              b • WithLp.toLp 2 (fun i' ↦ Z₂ r' i' idx')).ofLp‖)) =
          (lamg * w (spatialEdgeOfFin G idx') / σ) *
            ‖WithLp.toLp q (a • WithLp.toLp 2 (fun i' ↦ Z₁ r' i' idx') +
              b • WithLp.toLp 2 (fun i' ↦ Z₂ r' i' idx')).ofLp‖ := by ring
      have hr1 : a * ((1 / σ) * (lamg * (w (spatialEdgeOfFin G idx') *
            ‖WithLp.toLp q (fun i' : Fin t ↦ Z₁ r' i' idx')‖))) =
          a * ((lamg * w (spatialEdgeOfFin G idx') / σ) *
            ‖WithLp.toLp q (fun i' : Fin t ↦ Z₁ r' i' idx')‖) := by ring
      have hr2 : b * ((1 / σ) * (lamg * (w (spatialEdgeOfFin G idx') *
            ‖WithLp.toLp q (fun i' : Fin t ↦ Z₂ r' i' idx')‖))) =
          b * ((lamg * w (spatialEdgeOfFin G idx') / σ) *
            ‖WithLp.toLp q (fun i' : Fin t ↦ Z₂ r' i' idx')‖) := by ring
      linarith
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
  have hcont_Z : Continuous
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (1 / σ) * spatialReg q G w lamg Z') := by
    simp only [spatialReg_def]
    refine continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun r' _ ↦
      continuous_finsetSum Finset.univ fun idx' _ ↦ continuous_const.mul ?_))
    have hvec : Continuous (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (WithLp.toLp 2 (fun i' : Fin t ↦ Z' r' i' idx') : EuclideanSpace ℝ (Fin t))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin t ↦ ℝ)).comp
        (continuous_pi fun i' ↦ (continuous_apply idx').comp ((continuous_apply i').comp
          (PiLp.continuous_apply 2 _ r')))
    have hmap : Continuous (fun v : EuclideanSpace ℝ (Fin t) ↦ WithLp.toLp q v.ofLp) :=
      (PiLp.continuous_toLp q (fun _ : Fin t ↦ ℝ)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin t ↦ ℝ))
    exact continuous_norm.comp (hmap.comp hvec)
  have heq : VariationalAnalysis.proximalOp
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1 Z = Zstar := by
    rw [proximalOp_coe_eq_iff hconv_Z hcont_Z]; intro Z'
    have hcol (r' : Fin m) (idx' : Fin (Fintype.card (SpatialEdge G))) :=
      proximalOp_coe_spec (hconv_col idx') (hcont_col idx')
        (WithLp.toLp 2 fun i' : Fin t ↦ Z r' i' idx')
        (WithLp.toLp 2 fun i' : Fin t ↦ Z' r' i' idx')
    have hsum := Finset.sum_le_sum fun r' (_ : r' ∈ Finset.univ) ↦
      Finset.sum_le_sum fun idx' (_ : idx' ∈ Finset.univ) ↦ hcol r' idx'
    simp only [PiLp.inner_apply, PiLp.sub_apply] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have h_inner_eq : ⟪Z - Zstar, Z' - Zstar⟫_ℝ =
        ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)), ∑ i' : Fin t,
          (Z' r' i' idx' - colProx r' idx' i') * (Z r' i' idx' - colProx r' idx' i') := by
      simp only [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, PiLp.sub_apply,
        Matrix.sub_apply]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      dsimp [Zstar, colProx]; ring
    have h_reg_lhs : (1 / σ) * spatialReg q G w lamg Zstar =
        ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)),
          (lamg * w (spatialEdgeOfFin G idx') / σ) * ‖WithLp.toLp q (colProx r' idx').ofLp‖ := by
      simp only [spatialReg_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun idx' _ ↦ ?_
      dsimp [Zstar, colProx]; ring
    have h_reg_rhs : (1 / σ) * spatialReg q G w lamg Z' =
        ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)),
          (lamg * w (spatialEdgeOfFin G idx') / σ) *
            ‖WithLp.toLp q (WithLp.toLp 2 fun i' : Fin t ↦ Z' r' i' idx').ofLp‖ := by
      simp only [spatialReg_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun idx' _ ↦ ?_
      ring
    rw [h_inner_eq, h_reg_lhs, h_reg_rhs]
    exact hsum
  rw [heq]; rfl

/-- Closed-form `q = 1` column-wise soft-thresholding update for
`(1 / σ) * spatialReg 1 G w lamg`. -/
theorem proximalOp_spatialReg_one_apply {t s m : ℕ}
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {lamg σ : ℝ} (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ)
    (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) (r : Fin m)
    (idx : Fin (Fintype.card (SpatialEdge G))) (i : Fin t) :
    VariationalAnalysis.proximalOp
        (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
          (((1 / σ) * spatialReg 1 G w lamg Z' : ℝ) : EReal)) 1 Z r i idx =
      (EuclideanSpace.softThreshold (lamg * w (spatialEdgeOfFin G idx) / σ)
        (WithLp.toLp 2 fun i' : Fin t ↦ Z r i' idx)) i := by
  rw [proximalOp_spatialReg_apply 1 G w hlamg hw hσ Z r idx i,
    proximalOp_mul_l1_eq_softThreshold
      (div_nonneg (mul_nonneg hlamg (hw (spatialEdgeOfFin G idx))) hσ.le)]

/-- Closed-form `q = 2` column-wise block soft-thresholding update for
`(1 / σ) * spatialReg 2 G w lamg`. -/
theorem proximalOp_spatialReg_two_apply {t s m : ℕ}
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {lamg σ : ℝ} (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ)
    (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) (r : Fin m)
    (idx : Fin (Fintype.card (SpatialEdge G))) (i : Fin t) :
    let v : EuclideanSpace ℝ (Fin t) := WithLp.toLp 2 fun i' : Fin t ↦ Z r i' idx;
    let β : ℝ := lamg * w (spatialEdgeOfFin G idx) / σ;
    VariationalAnalysis.proximalOp
        (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
          (((1 / σ) * spatialReg 2 G w lamg Z' : ℝ) : EReal)) 1 Z r i idx =
      if ‖v‖ ≤ β then 0 else (1 - β / ‖v‖) * v i := by
  intro v β
  have heq : (fun u : EuclideanSpace ℝ (Fin t) ↦
      (((lamg * w (spatialEdgeOfFin G idx) / σ) * ‖WithLp.toLp 2 u.ofLp‖ : ℝ) : EReal)) =
      fun u : EuclideanSpace ℝ (Fin t) ↦ ((β * ‖u‖ : ℝ) : EReal) := rfl
  rw [proximalOp_spatialReg_apply 2 G w hlamg hw hσ Z r idx i, heq,
    proximalOp_mul_norm (div_nonneg (mul_nonneg hlamg (hw (spatialEdgeOfFin G idx))) hσ.le) v]
  by_cases hv : ‖v‖ ≤ β <;> simp [hv, β]

/-- Tube-wise sequential sparse-group-lasso proximal decomposition for `(1 / σ) * sparseGroupReg`:
`[prox_{Ψ/σ}(U)]_{[ij]} = prox_{(λ₂/σ)‖·‖₂}(prox_{(λ₁/σ)‖·‖₁}(U_{[ij]}))` (lines 824–826). -/
theorem proximalOp_sparseGroupReg_apply {t s m : ℕ} {lam1 lam2 σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hσ : 0 < σ)
    (U : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    taskTube
        (VariationalAnalysis.proximalOp
          (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal))
          1 U) i j =
      VariationalAnalysis.proximalOp
        (fun u : EuclideanSpace ℝ (Fin m) ↦ (((lam2 / σ) * ‖u‖ : ℝ) : EReal)) 1
        (VariationalAnalysis.proximalOp
          (fun u : EuclideanSpace ℝ (Fin m) ↦
            (((lam1 / σ) * ‖WithLp.toLp 1 u.ofLp‖ : ℝ) : EReal)) 1
          (taskTube U i j)) := by
  let tubeProx (i' : Fin t) (j' : Fin s) : EuclideanSpace ℝ (Fin m) :=
    VariationalAnalysis.proximalOp
      (fun u : EuclideanSpace ℝ (Fin m) ↦
        (((lam1 / σ) * ‖WithLp.toLp 1 u.ofLp‖ + (lam2 / σ) * ‖u‖ : ℝ) : EReal))
      1 (taskTube U i' j')
  let Ustar : MultiTensor t s m :=
    WithLp.toLp 2 fun r ↦ Matrix.of fun i' j' ↦ tubeProx i' j' r
  have hconv_l1 := convexOn_lp_row (s := m) 1 (div_nonneg hlam1 hσ.le)
  have hcont_l1 := continuous_lp_row (s := m) 1 (lam1 / σ)
  have hconv_tube : ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ (Fin m) ↦
        (lam1 / σ) * ‖WithLp.toLp 1 u.ofLp‖ + (lam2 / σ) * ‖u‖) :=
    hconv_l1.add ((convexOn_norm convex_univ).smul (div_nonneg hlam2 hσ.le))
  have hcont_tube : Continuous
      (fun u : EuclideanSpace ℝ (Fin m) ↦
        (lam1 / σ) * ‖WithLp.toLp 1 u.ofLp‖ + (lam2 / σ) * ‖u‖) :=
    hcont_l1.add (by fun_prop)
  have hconv_U : ConvexOn ℝ Set.univ
      (fun U' : MultiTensor t s m ↦ (1 / σ) * sparseGroupReg lam1 lam2 U') := by
    refine ⟨convex_univ, fun U₁ _ U₂ _ a b ha hb hab ↦ ?_⟩
    simp only [sparseGroupReg_def, smul_eq_mul, Finset.mul_sum]
    have hsum : ∑ i' : Fin t, ∑ j' : Fin s,
        (1 / σ) * (lam1 * ‖WithLp.toLp 1 (taskTube (a • U₁ + b • U₂) i' j').ofLp‖ +
          lam2 * ‖taskTube (a • U₁ + b • U₂) i' j'‖) ≤
        ∑ i' : Fin t, ∑ j' : Fin s,
          (a * ((1 / σ) * (lam1 * ‖WithLp.toLp 1 (taskTube U₁ i' j').ofLp‖ +
            lam2 * ‖taskTube U₁ i' j'‖)) +
           b * ((1 / σ) * (lam1 * ‖WithLp.toLp 1 (taskTube U₂ i' j').ofLp‖ +
            lam2 * ‖taskTube U₂ i' j'‖))) := by
      refine Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
      have htube_lin : taskTube (a • U₁ + b • U₂) i' j' =
          a • taskTube U₁ i' j' + b • taskTube U₂ i' j' := by
        ext r; simp
      have hterm := hconv_tube.2 (Set.mem_univ (taskTube U₁ i' j'))
        (Set.mem_univ (taskTube U₂ i' j')) ha hb hab
      simp only [smul_eq_mul] at hterm
      rw [htube_lin]
      have hrew1 : (1 / σ) * (lam1 * ‖WithLp.toLp 1 (a • taskTube U₁ i' j' +
          b • taskTube U₂ i' j').ofLp‖ + lam2 * ‖a • taskTube U₁ i' j' + b • taskTube U₂ i' j'‖) =
          (lam1 / σ) * ‖WithLp.toLp 1 (a • taskTube U₁ i' j' + b • taskTube U₂ i' j').ofLp‖ +
            (lam2 / σ) * ‖a • taskTube U₁ i' j' + b • taskTube U₂ i' j'‖ := by ring
      rw [hrew1]; linarith [show
        a * ((1 / σ) * (lam1 * ‖WithLp.toLp 1 (taskTube U₁ i' j').ofLp‖ +
          lam2 * ‖taskTube U₁ i' j'‖)) +
        b * ((1 / σ) * (lam1 * ‖WithLp.toLp 1 (taskTube U₂ i' j').ofLp‖ +
          lam2 * ‖taskTube U₂ i' j'‖)) =
        a * ((lam1 / σ) * ‖WithLp.toLp 1 (taskTube U₁ i' j').ofLp‖ +
          (lam2 / σ) * ‖taskTube U₁ i' j'‖) +
        b * ((lam1 / σ) * ‖WithLp.toLp 1 (taskTube U₂ i' j').ofLp‖ +
          (lam2 / σ) * ‖taskTube U₂ i' j'‖) by ring]
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
  have hcont_U : Continuous
      (fun U' : MultiTensor t s m ↦ (1 / σ) * sparseGroupReg lam1 lam2 U') := by
    simp only [sparseGroupReg_def]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i' _ ↦
      continuous_finsetSum Finset.univ fun j' _ ↦ ?_)
    have htube_c : Continuous (fun U' : MultiTensor t s m ↦ taskTube U' i' j') :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun r ↦ (continuous_apply j').comp ((continuous_apply i').comp
          (PiLp.continuous_apply 2 _ r)))
    have h1_c : Continuous (fun U' : MultiTensor t s m ↦
        WithLp.toLp 1 (taskTube U' i' j').ofLp) :=
      ((PiLp.continuous_toLp 1 (fun _ : Fin m ↦ ℝ)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).comp htube_c
    exact (continuous_const.mul (continuous_norm.comp h1_c)).add
      (continuous_const.mul (continuous_norm.comp htube_c))
  have heq : VariationalAnalysis.proximalOp
      (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1 U =
      Ustar := by
    rw [proximalOp_coe_eq_iff hconv_U hcont_U]; intro U'
    have htube (i' : Fin t) (j' : Fin s) :=
      proximalOp_coe_spec hconv_tube hcont_tube (taskTube U i' j') (taskTube U' i' j')
    have hsum := Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) ↦ htube i' j'
    simp only [PiLp.inner_apply, PiLp.sub_apply, taskTube_apply] at hsum
    simp_rw [Finset.sum_add_distrib] at hsum
    have h_inner_eq : ⟪U - Ustar, U' - Ustar⟫_ℝ =
        ∑ i' : Fin t, ∑ j' : Fin s, ∑ r : Fin m,
          (U' r i' j' - tubeProx i' j' r) * (U r i' j' - tubeProx i' j' r) := by
      simp only [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, PiLp.sub_apply,
        Matrix.sub_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [Ustar, tubeProx]; ring
    have h_reg_lhs : (1 / σ) * sparseGroupReg lam1 lam2 Ustar =
        ∑ i' : Fin t, ∑ j' : Fin s, (lam1 / σ) * ‖WithLp.toLp 1 (tubeProx i' j').ofLp‖ +
          ∑ i' : Fin t, ∑ j' : Fin s, (lam2 / σ) * ‖tubeProx i' j'‖ := by
      simp only [sparseGroupReg_def, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        have htu : taskTube Ustar i' j' = tubeProx i' j' := by ext r; rfl
        rw [htu]; ring
      · refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        have htu : taskTube Ustar i' j' = tubeProx i' j' := by ext r; rfl
        rw [htu]; ring
    have h_reg_rhs : (1 / σ) * sparseGroupReg lam1 lam2 U' =
        ∑ i' : Fin t, ∑ j' : Fin s, (lam1 / σ) * ‖WithLp.toLp 1 (taskTube U' i' j').ofLp‖ +
          ∑ i' : Fin t, ∑ j' : Fin s, (lam2 / σ) * ‖taskTube U' i' j'‖ := by
      simp only [sparseGroupReg_def, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
      · refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [h_inner_eq, h_reg_lhs, h_reg_rhs]
    have h_rhs_lhs :
        ∑ i' : Fin t, ∑ j' : Fin s, (lam1 / σ) * ‖WithLp.toLp 1 (tubeProx i' j').ofLp‖ +
          ∑ i' : Fin t, ∑ j' : Fin s, (lam2 / σ) * ‖tubeProx i' j'‖ +
          ∑ i' : Fin t, ∑ j' : Fin s, ∑ r : Fin m,
            (U'.ofLp r i' j' - (tubeProx i' j').ofLp r) *
              (U.ofLp r i' j' - (tubeProx i' j').ofLp r) ≤
        ∑ i' : Fin t, ∑ j' : Fin s, (lam1 / σ) * ‖WithLp.toLp 1 (taskTube U' i' j').ofLp‖ +
          ∑ i' : Fin t, ∑ j' : Fin s, (lam2 / σ) * ‖taskTube U' i' j'‖ := by
      simpa only [RCLike.inner_apply, conj_trivial] using hsum
    exact h_rhs_lhs
  rw [heq]
  have htube_eq : taskTube Ustar i j = tubeProx i j := by ext r; rfl
  rw [htube_eq]
  refine proximalOp_homog_add_l2 hconv_l1 hcont_l1 (fun u ↦ ?_) (div_nonneg hlam2 hσ.le)
    (taskTube U i j)
  have h2 : WithLp.toLp 1 ((2 : ℝ) • u).ofLp = (2 : ℝ) • WithLp.toLp 1 u.ofLp := rfl
  change (lam1 / σ) * ‖WithLp.toLp 1 ((2 : ℝ) • u).ofLp‖ =
    2 * ((lam1 / σ) * ‖WithLp.toLp 1 u.ofLp‖)
  rw [h2, norm_smul, Real.norm_ofNat]; ring

/-- Closed-form Step-3 sparse-group proximal update expressing the inner `ℓ₁` proximal step via
`EuclideanSpace.softThreshold (lam1 / σ)`. -/
theorem proximalOp_sparseGroupReg_apply_softThreshold {t s m : ℕ} {lam1 lam2 σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hσ : 0 < σ)
    (U : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    taskTube
        (VariationalAnalysis.proximalOp
          (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal))
          1 U) i j =
      VariationalAnalysis.proximalOp
        (fun u : EuclideanSpace ℝ (Fin m) ↦ (((lam2 / σ) * ‖u‖ : ℝ) : EReal)) 1
        (EuclideanSpace.softThreshold (lam1 / σ) (taskTube U i j)) := by
  rw [proximalOp_sparseGroupReg_apply hlam1 hlam2 hσ U i j,
    proximalOp_mul_l1_eq_softThreshold (div_nonneg hlam1 hσ.le)]

/-- Fully explicit closed-form Step-3 sparse-group proximal update combining
`EuclideanSpace.softThreshold` and Euclidean block soft-thresholding (`proximalOp_mul_norm`). -/
theorem proximalOp_sparseGroupReg_apply_closed {t s m : ℕ} {lam1 lam2 σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hσ : 0 < σ)
    (U : MultiTensor t s m) (i : Fin t) (j : Fin s) :
    let v := EuclideanSpace.softThreshold (lam1 / σ) (taskTube U i j);
    taskTube
        (VariationalAnalysis.proximalOp
          (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal))
          1 U) i j =
      if ‖v‖ ≤ lam2 / σ then 0 else (1 - (lam2 / σ) / ‖v‖) • v := by
  intro v
  rw [proximalOp_sparseGroupReg_apply_softThreshold hlam1 hlam2 hσ U i j,
    proximalOp_mul_norm (div_nonneg hlam2 hσ.le) v]

end Papers.arxiv_2602_14480
