module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250, https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.Constants

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Boundary-Layer Cutoffs and Fourier Gradient Estimates for $(-\Delta)^{s+\ln}$

This module constructs the smooth boundary-layer cutoff $w_\sigma(x) = \eta_0(\rho(x)/\sigma)$
on a bounded open domain $\Omega \subset E$ (Section 3 of `arXiv:2603.14250`), establishes the
$L^2(\Omega)$ boundary-layer volume estimate $0 \le |\Omega| - \int_\Omega w_\sigma^2 \le
|\Omega_\sigma|$ (equation `(3.1)`), and derives the Plancherel gradient bound
$\int_E \|\xi\|^2 |\widehat{w_\sigma}(\xi)|^2\,d\xi \le d L^2 |\mathrm{supp}\, w_\sigma|$.
Ball symbol integrals and cutoff remainder bounds (`Lemma 3.1`) are developed downstream in
`Papers.arxiv_2603_14250.RemainderEstimates`.

## Main declarations

- `Papers.arxiv_2603_14250.stdCutoff`: smooth quintic Hermite cutoff $\eta_0 \colon \mathbb{R}
  \to [0, 1]$ vanishing on $(-\infty, 0]$ and equal to $1$ on $[1, \infty)$.
- `Papers.arxiv_2603_14250.boundaryLayer`, `Papers.arxiv_2603_14250.domainCutoff`: the
  $\delta$-boundary layer $\Omega_\delta = \{x \in \Omega : \mathrm{dist}(x, \partial\Omega) <
  \delta\}$ (equation `(3.2)`) and cutoff $w_\sigma(x) = \eta_0(\mathrm{dist}(x, \Omega^c)/\sigma)$.
- `Papers.arxiv_2603_14250.integral_domainCutoff_sq_bounds`: boundary-layer $L^2(\Omega)$
  volume bound $0 \le |\Omega| - \int_\Omega w_\sigma^2 \le |\Omega_\sigma|$ (equation `(3.1)`).
- `Papers.arxiv_2603_14250.integral_norm_sq_mul_bochnerFourier_le_of_lipschitz`: Plancherel
  $H^1$ gradient bound $\int_E \|\xi\|^2 |\widehat{f}(\xi)|^2\,d\xi \le d L^2 |S|$ for compactly
  supported $L$-Lipschitz functions.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`):
- Section 3 (`lines 815–863`, equations `(3.1)`–`(3.2)`): `stdCutoff`, `boundaryLayer`,
  `domainCutoff`, `integral_domainCutoff_sq_bounds`,
  `integral_norm_sq_mul_bochnerFourier_le_of_lipschitz`.
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section StandardCutoff

/-- Clamping map `t ↦ max 0 (min 1 t)` onto `[0, 1]`. -/
@[expose]
def clamp01 (t : ℝ) : ℝ :=
  max 0 (min 1 t)

/-- Definitional unfolding of `clamp01`. -/
theorem clamp01_def (t : ℝ) : clamp01 t = max 0 (min 1 t) := rfl

/-- `clamp01` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clamp01 : LipschitzWith 1 clamp01 := by
  intro x y
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  rw [ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), abs_le]
  have hxy1 : x - y ≤ |x - y| := le_abs_self _
  have hxy2 : -|x - y| ≤ x - y := neg_abs_le _
  have habs : 0 ≤ |x - y| := abs_nonneg _
  dsimp [clamp01]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- Smooth quintic Hermite cutoff `η₀ : ℝ → ℝ` satisfying `0 ≤ η₀ ≤ 1`, `η₀(t) = 0` for `t ≤ 0`,
`η₀(t) = 1` for `t ≥ 1`, and `LipschitzWith (15 / 8) η₀`. -/
@[expose]
def stdCutoff (t : ℝ) : ℝ :=
  6 * (clamp01 t) ^ 5 - 15 * (clamp01 t) ^ 4 + 10 * (clamp01 t) ^ 3

/-- Definitional unfolding of `stdCutoff`. -/
theorem stdCutoff_def (t : ℝ) :
    stdCutoff t = 6 * (clamp01 t) ^ 5 - 15 * (clamp01 t) ^ 4 + 10 * (clamp01 t) ^ 3 := rfl

/-- For `t ≤ 0`, `stdCutoff t = 0`. -/
@[simp]
theorem stdCutoff_of_nonpos {t : ℝ} (ht : t ≤ 0) : stdCutoff t = 0 := by
  have hc : clamp01 t = 0 := by
    unfold clamp01
    rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht]
  simp [stdCutoff, hc]

/-- For `1 ≤ t`, `stdCutoff t = 1`. -/
@[simp]
theorem stdCutoff_of_one_le {t : ℝ} (ht : 1 ≤ t) : stdCutoff t = 1 := by
  have hc : clamp01 t = 1 := by
    unfold clamp01
    rw [min_eq_left ht, max_eq_right zero_le_one]
  simp only [stdCutoff, hc]
  norm_num

/-- `stdCutoff 0 = 0`. -/
theorem stdCutoff_zero : stdCutoff 0 = 0 :=
  stdCutoff_of_nonpos le_rfl

/-- `stdCutoff 1 = 1`. -/
theorem stdCutoff_one : stdCutoff 1 = 1 :=
  stdCutoff_of_one_le le_rfl

/-- `0 ≤ stdCutoff t` for all `t : ℝ`. -/
theorem stdCutoff_nonneg (t : ℝ) : 0 ≤ stdCutoff t := by
  have h0 : 0 ≤ clamp01 t := le_max_left 0 _
  have h1 : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left 1 t)
  set u := clamp01 t
  have hpoly : 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3 =
      u ^ 3 * (6 * (u - 1) ^ 2 + 3 * (1 - u) + 1) := by ring
  unfold stdCutoff
  rw [hpoly]
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg h0 3
  nlinarith [sq_nonneg (u - 1)]

/-- `stdCutoff t ≤ 1` for all `t : ℝ`. -/
theorem stdCutoff_le_one (t : ℝ) : stdCutoff t ≤ 1 := by
  have h0 : 0 ≤ clamp01 t := le_max_left 0 _
  have h1 : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left 1 t)
  set u := clamp01 t
  have hpoly : 1 - (6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3) =
      (1 - u) ^ 3 * (6 * u ^ 2 + 3 * u + 1) := by ring
  unfold stdCutoff
  have h1u3 : 0 ≤ (1 - u) ^ 3 := pow_nonneg (by linarith) 3
  nlinarith [sq_nonneg u]

/-- `stdCutoff` is `15 / 8`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_stdCutoff : LipschitzWith (15 / 8 : ℝ≥0) stdCutoff := by
  have hpoly_lip : LipschitzOnWith (15 / 8 : ℝ≥0)
      (fun u : ℝ ↦ 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3) (Icc 0 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun u : ℝ ↦ 30 * u ^ 2 * (1 - u) ^ 2) (convex_Icc 0 1) (fun u _ ↦ ?_) (fun u hu ↦ ?_)
    · refine ((HasDerivAt.sub
        ((hasDerivAt_pow 5 u).const_mul 6)
        ((hasDerivAt_pow 4 u).const_mul 15)).add
        ((hasDerivAt_pow 3 u).const_mul 10)).hasDerivWithinAt.congr_deriv ?_
      ring
    · have hnn : 0 ≤ 30 * u ^ 2 * (1 - u) ^ 2 := by positivity
      rw [Real.nnNorm_of_nonneg hnn, ← NNReal.coe_le_coe]
      push_cast
      have hprod : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
      have hprod_nonneg : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
      have hsq : (u * (1 - u)) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
      nlinarith [show u ^ 2 * (1 - u) ^ 2 = (u * (1 - u)) ^ 2 by ring]
  have hmaps : MapsTo clamp01 univ (Icc 0 1) := fun t _ ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hcomp := hpoly_lip.comp lipschitzWith_clamp01.lipschitzOnWith hmaps
  rw [lipschitzOnWith_univ] at hcomp
  rw [mul_one] at hcomp
  exact hcomp

/-- `stdCutoff` is continuous on `ℝ`. -/
theorem continuous_stdCutoff : Continuous stdCutoff :=
  lipschitzWith_stdCutoff.continuous

end StandardCutoff

section DomainCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equation `(3.2)`: the `δ`-boundary layer `Ω_δ = {x ∈ Ω | dist(x, ∂Ω) < δ}`. -/
@[expose]
def boundaryLayer (Ω : Set E) (δ : ℝ) : Set E :=
  {x ∈ Ω | Metric.infDist x (frontier Ω) < δ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem mem_boundaryLayer_iff {Ω : Set E} {δ : ℝ} {x : E} :
    x ∈ boundaryLayer Ω δ ↔ x ∈ Ω ∧ Metric.infDist x (frontier Ω) < δ := Iff.rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurableSet_boundaryLayer {Ω : Set E} (hΩ : MeasurableSet Ω) (δ : ℝ) :
    MeasurableSet (boundaryLayer Ω δ) :=
  hΩ.inter ((Metric.continuous_infDist_pt (frontier Ω)).measurable measurableSet_Iio)

/-- Boundary-layer cutoff `w_σ(x) = η₀(dist(x, Ωᶜ) / σ)` on `E`. -/
@[expose]
def domainCutoff (Ω : Set E) (σ : ℝ) (x : E) : ℝ :=
  stdCutoff (Metric.infDist x Ωᶜ / σ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `domainCutoff`. -/
theorem domainCutoff_def (Ω : Set E) (σ : ℝ) (x : E) :
    domainCutoff Ω σ x = stdCutoff (Metric.infDist x Ωᶜ / σ) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For an open set `Ω` and `x ∈ Ω`, `infDist x Ωᶜ = infDist x (frontier Ω)`. -/
theorem infDist_compl_eq_frontier {Ω : Set E} (hΩ_open : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    Metric.infDist x Ωᶜ = Metric.infDist x (frontier Ω) := by
  have hsub : frontier Ω ⊆ Ωᶜ := by
    rw [frontier_eq_closure_inter_closure, hΩ_open.isClosed_compl.closure_eq]
    exact inter_subset_right
  have hne_fr : (frontier Ω).Nonempty ∨ Ωᶜ = ∅ := by
    by_cases hcompl : Ωᶜ.Nonempty
    · obtain ⟨y, hy⟩ := hcompl
      let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
      have hγ_cont : Continuous γ := by unfold γ; fun_prop
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hγ_cont)
      have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy⟩
      have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
      have ht0_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht0_pos : 0 < sInf S := by
        refine lt_of_le_of_ne ht0_mem.1.1 (Ne.symm fun h0 ↦ ?_)
        have h0_mem : (0 : ℝ) ∈ S := h0 ▸ ht0_mem
        have hx_not : γ 0 ∉ Ω := h0_mem.2
        have hγ0 : γ 0 = x := by simp [γ]
        rw [hγ0] at hx_not
        exact hx_not hx
      have hcl : γ (sInf S) ∈ closure Ω := by
        rw [mem_closure_iff_seq_limit]
        refine ⟨fun k : ℕ ↦ γ ((1 - 1 / ((k : ℝ) + 2)) * sInf S), fun k ↦ ?_, ?_⟩
        · have hk_lt : (1 - 1 / ((k : ℝ) + 2)) * sInf S < sInf S := by
            have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
            nlinarith
          have hk_ge : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) * sInf S := by
            have h1 : 1 / ((k : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            exact mul_nonneg (sub_nonneg.mpr h1) ht0_pos.le
          have hk_le : (1 - 1 / ((k : ℝ) + 2)) * sInf S ≤ 1 :=
            hk_lt.le.trans ht0_mem.1.2
          by_contra hnot
          have hmemS : (1 - 1 / ((k : ℝ) + 2)) * sInf S ∈ S := ⟨⟨hk_ge, hk_le⟩, hnot⟩
          exact not_lt_of_ge (csInf_le hS_bdd hmemS) hk_lt
        · have h_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [one_div] using h1
          have ht_lim : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * sInf S) atTop
              (𝓝 ((1 - 0) * sInf S)) :=
            (tendsto_const_nhds.sub h_inv).mul tendsto_const_nhds
          rw [sub_zero, one_mul] at ht_lim
          exact hγ_cont.continuousAt.tendsto.comp ht_lim
      refine Or.inl ⟨γ (sInf S), ?_⟩
      rw [frontier_eq_closure_inter_closure, hΩ_open.isClosed_compl.closure_eq]
      exact ⟨hcl, ht0_mem.2⟩
    · rw [not_nonempty_iff_eq_empty] at hcompl
      exact Or.inr hcompl
  rcases hne_fr with hfr_ne | hcompl_empty
  · refine le_antisymm (Metric.infDist_le_infDist_of_subset hsub hfr_ne) ?_
    refine (Metric.le_infDist (hfr_ne.mono hsub)).mpr fun y hy ↦ ?_
    let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
    have hγ_cont : Continuous γ := by unfold γ; fun_prop
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hγ_cont)
    have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [S, γ] using hy⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    have ht0_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht0_pos : 0 < sInf S := by
      refine lt_of_le_of_ne ht0_mem.1.1 (Ne.symm fun h0 ↦ ?_)
      have h0_mem : (0 : ℝ) ∈ S := h0 ▸ ht0_mem
      have hx_not : γ 0 ∉ Ω := h0_mem.2
      have hγ0 : γ 0 = x := by simp [γ]
      rw [hγ0] at hx_not
      exact hx_not hx
    have hcl : γ (sInf S) ∈ closure Ω := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun k : ℕ ↦ γ ((1 - 1 / ((k : ℝ) + 2)) * sInf S), fun k ↦ ?_, ?_⟩
      · have hk_lt : (1 - 1 / ((k : ℝ) + 2)) * sInf S < sInf S := by
          have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
          nlinarith
        have hk_ge : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) * sInf S := by
          have h1 : 1 / ((k : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact mul_nonneg (sub_nonneg.mpr h1) ht0_pos.le
        have hk_le : (1 - 1 / ((k : ℝ) + 2)) * sInf S ≤ 1 :=
          hk_lt.le.trans ht0_mem.1.2
        by_contra hnot
        have hmemS : (1 - 1 / ((k : ℝ) + 2)) * sInf S ∈ S := ⟨⟨hk_ge, hk_le⟩, hnot⟩
        exact not_lt_of_ge (csInf_le hS_bdd hmemS) hk_lt
      · have h_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [one_div] using h1
        have ht_lim : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * sInf S) atTop
            (𝓝 ((1 - 0) * sInf S)) :=
          (tendsto_const_nhds.sub h_inv).mul tendsto_const_nhds
        rw [sub_zero, one_mul] at ht_lim
        exact hγ_cont.continuousAt.tendsto.comp ht_lim
    have hfr_mem : γ (sInf S) ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure, hΩ_open.isClosed_compl.closure_eq]
      exact ⟨hcl, ht0_mem.2⟩
    have hdist_eq : dist x (γ (sInf S)) = sInf S * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub_eq : x - γ (sInf S) = (sInf S) • (x - y) := by
        dsimp [γ]
        module
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg ht0_pos.le]
    refine (Metric.infDist_le_dist_of_mem hfr_mem).trans ?_
    rw [hdist_eq]
    exact mul_le_of_le_one_left dist_nonneg ht0_mem.1.2
  · have hfr_empty : frontier Ω = ∅ := eq_empty_of_subset hsub hcompl_empty
    simp [hcompl_empty, hfr_empty]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Outside `Ω`, `domainCutoff Ω σ x = 0`. -/
theorem domainCutoff_eq_zero_of_notMem {Ω : Set E} (σ : ℝ) {x : E} (hx : x ∉ Ω) :
    domainCutoff Ω σ x = 0 := by
  have hx_compl : x ∈ Ωᶜ := hx
  simp [domainCutoff, Metric.infDist_zero_of_mem hx_compl]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Bounds `0 ≤ domainCutoff Ω σ x ≤ 1` for all `x : E`. -/
theorem domainCutoff_nonneg (Ω : Set E) (σ : ℝ) (x : E) : 0 ≤ domainCutoff Ω σ x :=
  stdCutoff_nonneg _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem domainCutoff_le_one (Ω : Set E) (σ : ℝ) (x : E) : domainCutoff Ω σ x ≤ 1 :=
  stdCutoff_le_one _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `σ > 0` and `x ∈ Ω \ boundaryLayer Ω σ`, `domainCutoff Ω σ x = 1`. -/
theorem domainCutoff_eq_one_of_mem_diff {Ω : Set E} (hΩ_open : IsOpen Ω) {σ : ℝ} (hσ : 0 < σ)
    {x : E} (hx : x ∈ Ω \ boundaryLayer Ω σ) : domainCutoff Ω σ x = 1 := by
  have hxΩ : x ∈ Ω := hx.1
  have hnot_bl : ¬ (Metric.infDist x (frontier Ω) < σ) := fun h ↦ hx.2 ⟨hxΩ, h⟩
  push Not at hnot_bl
  rw [domainCutoff, stdCutoff_of_one_le]
  rw [one_le_div hσ, infDist_compl_eq_frontier hΩ_open hxΩ]
  exact hnot_bl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `domainCutoff Ω σ` is `(15 / 8) / σ`-Lipschitz on `E` for `σ > 0`. -/
theorem lipschitzWith_domainCutoff (Ω : Set E) {σ : ℝ} (hσ : 0 < σ) :
    LipschitzWith ((15 / 8 : ℝ≥0) / ⟨σ, hσ.le⟩) (domainCutoff Ω σ) := by
  let cσ : ℝ≥0 := ⟨σ, hσ.le⟩
  have hcσ_ne : cσ ≠ 0 := fun h ↦ hσ.ne' (congrArg Subtype.val h)
  have hdist_lip : LipschitzWith (1 / cσ) (fun x : E ↦ Metric.infDist x Ωᶜ / σ) := by
    intro x y
    have hdiff_le : |Metric.infDist x Ωᶜ - Metric.infDist y Ωᶜ| ≤ dist x y := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)
      have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Ωᶜ)
      rw [dist_comm] at h2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hσ_coe : ENNReal.ofReal σ = (cσ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hσ.le
    rw [edist_dist, edist_dist, Real.dist_eq, div_sub_div_same, abs_div, abs_of_pos hσ,
      ENNReal.ofReal_div_of_pos hσ, hσ_coe, ENNReal.coe_div hcσ_ne, ENNReal.coe_one,
      div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm (ENNReal.ofReal _)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hdiff_le) (by positivity)
  have hcomp := lipschitzWith_stdCutoff.comp hdist_lip
  have hK : ((15 / 8 : ℝ≥0) / ⟨σ, hσ.le⟩) = (15 / 8 : ℝ≥0) * (1 / cσ) := by
    ext
    simp only [NNReal.coe_mul, div_eq_mul_inv, one_mul]
    rfl
  rw [hK]
  exact hcomp

/-- Equation `(3.1)`: `0 ≤ |Ω| - ∫ x in Ω, (domainCutoff Ω σ x) ^ 2 ≤ |Ω_σ|`. -/
theorem integral_domainCutoff_sq_bounds {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ volume.real Ω - ∫ x in Ω, (domainCutoff Ω σ x) ^ 2 ∧
      volume.real Ω - ∫ x in Ω, (domainCutoff Ω σ x) ^ 2 ≤ volume.real (boundaryLayer Ω σ) := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hbl_meas : MeasurableSet (boundaryLayer Ω σ) :=
    hΩ_meas.inter (Metric.continuous_infDist_pt (frontier Ω) |>.measurable measurableSet_Iio)
  have hw_cont : Continuous (domainCutoff Ω σ) := (lipschitzWith_domainCutoff Ω hσ).continuous
  have hint_one : IntegrableOn (fun _ : E ↦ (1 : ℝ)) Ω volume :=
    integrableOn_const hΩ_fin
  have hint_w2 : IntegrableOn (fun x : E ↦ (domainCutoff Ω σ x) ^ 2) Ω volume := by
    refine hint_one.mono' (hw_cont.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 := domainCutoff_nonneg Ω σ x
    have h1 := domainCutoff_le_one Ω σ x
    nlinarith
  have hsub_eq : volume.real Ω - ∫ x in Ω, (domainCutoff Ω σ x) ^ 2 =
      ∫ x in Ω, (1 - (domainCutoff Ω σ x) ^ 2) := by
    rw [integral_sub hint_one hint_w2, setIntegral_const, smul_eq_mul, mul_one]
  rw [hsub_eq]
  refine ⟨setIntegral_nonneg hΩ_meas fun x _ ↦ ?_, ?_⟩
  · have h0 := domainCutoff_nonneg Ω σ x
    have h1 := domainCutoff_le_one Ω σ x
    nlinarith
  · have h_ind_eq : Set.EqOn (fun x : E ↦ 1 - (domainCutoff Ω σ x) ^ 2)
        ((boundaryLayer Ω σ).indicator (fun x : E ↦ 1 - (domainCutoff Ω σ x) ^ 2)) Ω := by
      intro x hxΩ
      by_cases hxbl : x ∈ boundaryLayer Ω σ
      · simp [indicator_of_mem hxbl]
      · simp [indicator_of_notMem hxbl, domainCutoff_eq_one_of_mem_diff hΩ_open hσ ⟨hxΩ, hxbl⟩]
    have hbl_sub : boundaryLayer Ω σ ⊆ Ω := fun x hx ↦ (mem_ofPred_eq.mp hx).1
    have hinter_eq : Ω ∩ boundaryLayer Ω σ = boundaryLayer Ω σ :=
      inter_eq_right.mpr hbl_sub
    rw [setIntegral_congr_fun hΩ_meas h_ind_eq, setIntegral_indicator hbl_meas, hinter_eq]
    have hbl_fin : volume (boundaryLayer Ω σ) ≠ ⊤ :=
      (measure_mono hbl_sub).trans_lt hΩ_bdd.measure_lt_top |>.ne
    calc ∫ x in boundaryLayer Ω σ, (1 - (domainCutoff Ω σ x) ^ 2)
        ≤ ∫ _ in boundaryLayer Ω σ, (1 : ℝ) := by
          refine setIntegral_mono_on (hint_one.sub hint_w2 |>.mono_set hbl_sub)
            (integrableOn_const hbl_fin) hbl_meas fun x _ ↦ ?_
          have h0 := domainCutoff_nonneg Ω σ x
          nlinarith
      _ = volume.real (boundaryLayer Ω σ) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]

end DomainCutoff

section GradientPlancherelAndSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_exp_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
    Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h1
    have hsq := Real.cos_sq_add_sin_sq (θ / 2)
    linarith
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (Real.sin (θ / 2))]

private lemma bochnerFourier_sub_shift {f : E → ℂ} (hf : Integrable f volume) (h ξ : E) :
    bochnerFourier (fun x : E ↦ f (x + h) - f x) ξ =
      (Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) - 1) * bochnerFourier f ξ := by
  have hker : ∀ y : E, Integrable (fun x : E ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (x + y)) volume := by
    intro y
    have h1 : Integrable (fun x : E ↦
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x) volume := by
      refine hf.norm.mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun x : E ↦
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.smul
          hf.aestronglyMeasurable)
      · filter_upwards with x
        rw [norm_smul, Complex.norm_exp]
        simp
    have h2 := (h1.comp_add_right y).const_mul (Complex.exp ((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))
    refine h2.congr ?_
    filter_upwards with x
    simp only [smul_eq_mul (α := ℂ), inner_add_left]
    push_cast
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hshift : bochnerFourier (fun x : E ↦ f (x + h)) ξ =
      Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * bochnerFourier f ξ := by
    rw [bochnerFourier_def, bochnerFourier_def]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [mul_left_comm, ← integral_const_mul]
    have htr := MeasureTheory.integral_add_right_eq_self (E := ℂ) (μ := volume)
      (fun y : E ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) * f y) h
    have h_fn : (fun x : E ↦ (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f (x + h))) =
        fun x : E ↦ (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) *
            (Complex.exp (-(⟪x + h, ξ⟫_ℝ : ℂ) * Complex.I) * f (x + h))) := by
      ext x
      simp only [inner_add_left]
      push_cast
      rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
      congr 3
      ring
    rw [h_fn, integral_const_mul, integral_const_mul, htr]
  have hsub : bochnerFourier (fun x : E ↦ f (x + h) - f x) ξ =
      bochnerFourier (fun x : E ↦ f (x + h)) ξ - bochnerFourier f ξ := by
    rw [bochnerFourier_def, bochnerFourier_def, bochnerFourier_def, ← smul_sub]
    congr 1
    have h_eq : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (f (x + h) - f x)) =
        fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (x + h) -
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x := by
      ext x; rw [smul_sub]
    rw [h_eq]
    simpa [Pi.sub_apply] using integral_sub (hker h) (by simpa using hker 0)
  rw [hsub, hshift, sub_one_mul]

/-- Plancherel gradient-type bound for a `K`-Lipschitz function `w : E → ℝ` vanishing outside
`Ω` whose finite differences `x ↦ w(x + t • e) - w(x)` vanish outside a set of measure at most
`M_supp` for `0 < t < σ`. -/
theorem integral_norm_sq_mul_bochnerFourier_le_of_lipschitz
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {w : E → ℝ} {B : ℝ} (hB_nonneg : 0 ≤ B) (hw_bound : ∀ x, |w x| ≤ B)
    {K : ℝ≥0} (hw_lip : LipschitzWith K w) (hw_supp : ∀ x ∉ Ω, w x = 0)
    {σ M_supp : ℝ} (hσ : 0 < σ) (hM_nonneg : 0 ≤ M_supp)
    (hdiff_supp : ∀ (e : E), ‖e‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) σ,
      volume {x : E | w (x + t • e) ≠ w x} ≤ ENNReal.ofReal M_supp) :
    let wc : E → ℂ := fun x ↦ (w x : ℂ)
    Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) volume ∧
      ∫ ξ : E, ‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 ≤
        (Module.finrank ℝ E : ℝ) * (K : ℝ) ^ 2 * M_supp := by
  intro wc
  have hwc_cont : Continuous wc := Complex.continuous_ofReal.comp hw_lip.continuous
  have hwc_int : Integrable wc volume := by
    refine ((integrableOn_const (C := B) hΩ_fin).integrable_indicator hΩ_meas).mono'
      hwc_cont.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real, hw_bound x]
    · simp [indicator_of_notMem hx, wc, hw_supp x hx]
  have hwc_mem : MemLp wc 2 volume := by
    refine (memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (B : ℂ) (Or.inr hΩ_fin)).mono
      hwc_cont.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real, hw_bound x, abs_of_nonneg hB_nonneg]
    · simp [indicator_of_notMem hx, wc, hw_supp x hx]
  have hwc_hat_mem : MemLp (bochnerFourier wc) 2 volume :=
    hwc_int.memLp_bochnerFourier_two hwc_mem
  have hdir : ∀ (e : E), ‖e‖ = 1 →
      Integrable (fun ξ : E ↦ ⟪e, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) volume ∧
        ∫ ξ : E, ⟪e, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 ≤ (K : ℝ) ^ 2 * M_supp := by
    intro e he
    let t : ℕ → ℝ := fun m ↦ σ / ((m : ℝ) + 2)
    have ht_pos : ∀ m : ℕ, 0 < t m := fun m ↦ by dsimp [t]; positivity
    have ht_lt : ∀ m : ℕ, t m < σ := fun m ↦ by
      dsimp [t]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [t] using tendsto_const_nhds.div_atTop h1
    have hquot_le : ∀ m : ℕ,
        ∫ ξ : E, (4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2) *
          ‖bochnerFourier wc ξ‖ ^ 2 ≤ (K : ℝ) ^ 2 * M_supp := by
      intro m
      let Δ : E → ℂ := fun x ↦ wc (x + t m • e) - wc x
      have hΔ_int : Integrable Δ volume := (hwc_int.comp_add_right (t m • e)).sub hwc_int
      have hΔ_mem : MemLp Δ 2 volume :=
        (hwc_mem.comp_measurePreserving (measurePreserving_add_right volume (t m • e))).sub hwc_mem
      have hplanch := hΔ_int.integral_norm_sq_bochnerFourier_eq hΔ_mem
      have hS_meas : MeasurableSet {x : E | w (x + t m • e) ≠ w x} :=
        (isClosed_eq (hw_lip.continuous.comp (continuous_id.add continuous_const))
          hw_lip.continuous).isOpen_compl.measurableSet
      have hS_fin : volume {x : E | w (x + t m • e) ≠ w x} ≠ ⊤ :=
        ((hdiff_supp e he (t m) ⟨ht_pos m, ht_lt m⟩).trans_lt ENNReal.ofReal_lt_top).ne
      have hΔ_rhs : ∫ x : E, ‖Δ x‖ ^ 2 ≤ (K : ℝ) ^ 2 * (t m) ^ 2 * M_supp := by
        let S : Set E := {x : E | w (x + t m • e) ≠ w x}
        have h_ind_int : Integrable (S.indicator (fun _ : E ↦ (K : ℝ) ^ 2 * (t m) ^ 2)) volume :=
          (integrableOn_const (C := (K : ℝ) ^ 2 * (t m) ^ 2) hS_fin).integrable_indicator hS_meas
        have h_pt : ∀ x : E, ‖Δ x‖ ^ 2 ≤
            S.indicator (fun _ : E ↦ (K : ℝ) ^ 2 * (t m) ^ 2) x := by
          intro x
          by_cases hx : x ∈ S
          · simp only [indicator_of_mem hx, Δ, wc, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs]
            have hlip_x : |w (x + t m • e) - w x| ≤ (K : ℝ) * t m := by
              have h1 := hw_lip.dist_le_mul (x + t m • e) x
              rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (ht_pos m).le, he, mul_one] at h1
              exact h1
            have hsq_le : |w (x + t m • e) - w x| ^ 2 ≤ ((K : ℝ) * t m) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hlip_x 2
            linarith [show ((K : ℝ) * t m) ^ 2 = (K : ℝ) ^ 2 * (t m) ^ 2 by ring]
          · have hxeq : w (x + t m • e) = w x := by
              simpa [S] using hx
            simp [indicator_of_notMem hx, Δ, wc, hxeq]
        have hΔ_sq_int : Integrable (fun x : E ↦ ‖Δ x‖ ^ 2) volume := by
          simpa using hΔ_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        calc ∫ x : E, ‖Δ x‖ ^ 2
            ≤ ∫ x : E, S.indicator (fun _ : E ↦ (K : ℝ) ^ 2 * (t m) ^ 2) x :=
              integral_mono hΔ_sq_int h_ind_int h_pt
          _ = volume.real S * ((K : ℝ) ^ 2 * (t m) ^ 2) := by
              rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
          _ ≤ M_supp * ((K : ℝ) ^ 2 * (t m) ^ 2) := by
              gcongr
              exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
                (hdiff_supp e he (t m) ⟨ht_pos m, ht_lt m⟩) |>.trans_eq
                (ENNReal.toReal_ofReal hM_nonneg)
          _ = (K : ℝ) ^ 2 * (t m) ^ 2 * M_supp := by ring
      have hΔ_lhs : ∫ ξ : E, ‖bochnerFourier Δ ξ‖ ^ 2 =
          (t m) ^ 2 * ∫ ξ : E, (4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2) *
            ‖bochnerFourier wc ξ‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        have hhat : bochnerFourier Δ ξ =
            (Complex.exp (((t m * ⟪e, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) - 1) * bochnerFourier wc ξ := by
          have h0 : bochnerFourier Δ ξ =
              (Complex.exp ((⟪t m • e, ξ⟫_ℝ : ℂ) * Complex.I) - 1) * bochnerFourier wc ξ :=
            bochnerFourier_sub_shift hwc_int (t m • e) ξ
          rw [h0]
          congr 2
          rw [inner_smul_left]
          simp [mul_comm]
        rw [hhat, norm_mul, mul_pow, norm_exp_mul_I_sub_one_sq]
        field_simp [(ht_pos m).ne']
      rw [← hplanch, hΔ_lhs] at hΔ_rhs
      have ht2_pos : 0 < (t m) ^ 2 := sq_pos_of_pos (ht_pos m)
      have hdiv := (le_div_iff₀' ht2_pos).mpr hΔ_rhs
      convert hdiv using 1
      field_simp [(ht_pos m).ne']
    have h_lim : ∀ ξ : E, Tendsto (fun m : ℕ ↦
        ENNReal.ofReal ((4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2) *
          ‖bochnerFourier wc ξ‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (⟪e, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2))) := by
      intro ξ
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine Tendsto.mul ?_ tendsto_const_nhds
      by_cases hc : ⟪e, ξ⟫_ℝ = 0
      · simp [hc]
      · have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        simp only [Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at hderiv
        have hu_lim : Tendsto (fun m : ℕ ↦ t m * ⟪e, ξ⟫_ℝ / 2) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun m ↦
            mul_ne_zero (mul_ne_zero (ht_pos m).ne' hc) (by norm_num)⟩
          simpa using (ht_lim.mul_const ⟪e, ξ⟫_ℝ).div_const 2
        have hsin_quot : Tendsto (fun m : ℕ ↦
            Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) / (t m * ⟪e, ξ⟫_ℝ / 2)) atTop (𝓝 1) := by
          refine (hderiv.comp hu_lim).congr fun m ↦ ?_
          simp [div_eq_inv_mul]
        have hsq_lim : Tendsto (fun m : ℕ ↦
            ⟪e, ξ⟫_ℝ ^ 2 * (Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) / (t m * ⟪e, ξ⟫_ℝ / 2)) ^ 2)
            atTop (𝓝 (⟪e, ξ⟫_ℝ ^ 2 * 1 ^ 2)) :=
          tendsto_const_nhds.mul (hsin_quot.pow 2)
        rw [one_pow, mul_one] at hsq_lim
        refine hsq_lim.congr fun m ↦ ?_
        have htm : t m ≠ 0 := (ht_pos m).ne'
        field_simp [htm, hc]
        ring
    have haemeas_m : ∀ m : ℕ, AEMeasurable (fun ξ : E ↦
        ENNReal.ofReal ((4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2) *
          ‖bochnerFourier wc ξ‖ ^ 2)) volume := fun m ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((by fun_prop : Measurable fun ξ : E ↦
          4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2).aemeasurable).mul
          (hwc_hat_mem.aestronglyMeasurable.norm.aemeasurable.pow_const 2))
    have hfatou := lintegral_liminf_le' (u := atTop) haemeas_m
    have hliminf_eq : (fun ξ : E ↦ liminf (fun m : ℕ ↦
        ENNReal.ofReal ((4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2) *
          ‖bochnerFourier wc ξ‖ ^ 2)) atTop) =
        fun ξ : E ↦ ENNReal.ofReal (⟪e, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) := by
      ext ξ
      exact (h_lim ξ).liminf_eq
    rw [hliminf_eq] at hfatou
    have hlint_le : ∫⁻ ξ : E, ENNReal.ofReal (⟪e, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) ≤
        ENNReal.ofReal ((K : ℝ) ^ 2 * M_supp) := by
      refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
      obtain ⟨m, hm⟩ := hb.exists
      refine hm.trans ?_
      have hint_m : Integrable (fun ξ : E ↦
          (4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2) *
            ‖bochnerFourier wc ξ‖ ^ 2) volume := by
        have hsq_hat : Integrable (fun ξ : E ↦ ‖bochnerFourier wc ξ‖ ^ 2) volume := by
          simpa using hwc_hat_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        refine (hsq_hat.const_mul (4 / (t m) ^ 2)).mono' ?_ ?_
        · exact ((by fun_prop : Measurable fun ξ : E ↦
            4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2).aestronglyMeasurable.mul
            (hwc_hat_mem.aestronglyMeasurable.norm.pow 2))
        · filter_upwards with ξ
          rw [Real.norm_of_nonneg (by positivity)]
          have hsin1 : Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
          have htm2 : 0 < (t m) ^ 2 := sq_pos_of_pos (ht_pos m)
          calc 4 * Real.sin (t m * ⟪e, ξ⟫_ℝ / 2) ^ 2 / (t m) ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2
              ≤ 4 * 1 / (t m) ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 := by gcongr
            _ = 4 / (t m) ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 := by ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_m
        (.of_forall fun ξ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hquot_le m)
    have hint_e : Integrable (fun ξ : E ↦ ⟪e, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) volume := by
      refine ⟨?_, ?_⟩
      · exact ((by fun_prop : Measurable fun ξ : E ↦ ⟪e, ξ⟫_ℝ ^ 2).aestronglyMeasurable.mul
          (hwc_hat_mem.aestronglyMeasurable.norm.pow 2))
      · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ξ ↦ by positivity)]
        exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint_e, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ξ ↦ by positivity)
      hint_e.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlint_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let b := stdOrthonormalBasis ℝ E
  have hnorm_decomp : (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) =
      fun ξ : E ↦ ∑ i : Fin (Module.finrank ℝ E),
        ⟪b i, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 := by
    ext ξ
    rw [← Finset.sum_mul, ← b.sum_sq_norm_inner_right ξ]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_decomp]
  have hsum_props : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      Integrable (fun ξ : E ↦ ∑ i ∈ s, ⟪b i, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) volume ∧
        ∫ ξ : E, ∑ i ∈ s, ⟪b i, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 ≤
          (s.card : ℝ) * ((K : ℝ) ^ 2 * M_supp) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_prop := hdir (b a) (b.orthonormal.1 a)
      have hfn_eq : (fun ξ : E ↦ ∑ i ∈ insert a s, ⟪b i, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) =
          fun ξ : E ↦ ⟪b a, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 +
            ∑ i ∈ s, ⟪b i, ξ⟫_ℝ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2 := by
        ext ξ; exact Finset.sum_insert ha
      rw [hfn_eq]
      refine ⟨ha_prop.1.add ih.1, ?_⟩
      rw [integral_add ha_prop.1 ih.1, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      linarith [ha_prop.2, ih.2]
  obtain ⟨hint_all, hle_all⟩ := hsum_props Finset.univ
  refine ⟨hint_all, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin] at hle_all
  linarith [show (Module.finrank ℝ E : ℝ) * ((K : ℝ) ^ 2 * M_supp) =
    (Module.finrank ℝ E : ℝ) * (K : ℝ) ^ 2 * M_supp by ring]

end GradientPlancherelAndSymbol

end Papers.arxiv_2603_14250
