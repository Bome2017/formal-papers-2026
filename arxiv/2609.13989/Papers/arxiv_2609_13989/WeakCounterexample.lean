module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2609_13989.Defs

import all Papers.arxiv_2609_13989.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Case 2 Disproofs of Theorem 4.3 (`main_theorem_1`) and Assumption 5.1 (`assumption2`)

This module formalizes the mathematical counterexamples and unsatisfiability results for
Rahul Barthwal & Lilu Sahu (2026), *"Well-posedness for a class of $n\times n$ hyperbolic systems
and shock stability for the viscous approximation"*, `arXiv:2609.13989`:
- Section 1 sets up the `IsAdmissibleVelocity` and invariant-box witnesses for the
  `(n = 2, d = 1, k = 1, c = 1/2, V(u) = u 0)` counterexample to Theorem 4.3 (`main_theorem_1`).
- Section 2 proves the Case 2 disproofs for Assumption 5.1 (`assumption2`), Theorem 5.1
  (`main_theorem_2`), and Lemma 5.3 (`lem:forW`), showing that:
  1. For any admissible velocity and positive box `[m, M]^n ⊆ U` (`0 < m < M`), `0 < m₀ < M₀`.
  2. Under any continuous far-field limit `W₀(x) → W_- > 0` as `x₁ → -∞` on `ℝ^d` or
     `ℝ × 𝕋^{d-1}`, both `M₀ ‖W₀^{k+1}‖_∞ > m₀ W_-^{k+1}` (refuting `assumption2`) and
     `M₀ ‖f₁''(W₀)‖_∞ > m₀ f₁''(W_-)` (refuting the `f₁''`-repaired variant and forcing `R₂ > 0`).
  3. The literal clause `∀ δ' ∈ (0, 1), W_+ = W_- - δ'` is contradictory.
  4. The far-field condition `u_{i+} = u_{i-} - δ` in Theorem 5.1 forces `γ_i = 1` for `i ≥ 2`.
- Section 3 completes the Case 2 non-uniqueness disproof of Theorem 4.3 (`main_theorem_1`):
  for constant initial data `counterConstU₀ ≡ (2, 2)` in `[1, 3]² ⊆ 𝒰` (`n = 2`, `d = 1`, `k = 1`,
  `V(U) = U 0`, `∫ ‖∇(V ∘ U₀)‖ = 0 ≤ 1`), the constant viscous family `U_visc ≡ (2, 2)` solves
  `IsViscousCauchySol` for every `ε > 0` and converges to `counterWeakSol₁ ≡ (2, 2)`, while the
  piecewise-constant fan/shock `counterWeakSol₂` (jumping along `x = 3t, 4t, 5t` through `(1, 1)`
  and `(3, 3)`) is a second `IsWeakSolution` distinct a.e. on `Ω_T`.

## Main declarations

- `Papers.arxiv_2609_13989.counterexampleG`, `Papers.arxiv_2609_13989.counterexampleK`,
  `Papers.arxiv_2609_13989.counterexampleV`, `Papers.arxiv_2609_13989.counterexampleV_apply`,
  `Papers.arxiv_2609_13989.isAdmissibleVelocity_counterexample`,
  `Papers.arxiv_2609_13989.mem_stateSpaceU_counterexample_of_Icc`
- `Papers.arxiv_2609_13989.m0_lt_M0_of_box_subset`,
  `Papers.arxiv_2609_13989.not_assumption2_of_farField`,
  `Papers.arxiv_2609_13989.not_assumption2_of_farField_torus`,
  `Papers.arxiv_2609_13989.R2_pos_of_m0_lt_M0`,
  `Papers.arxiv_2609_13989.not_forall_delta_eq_sub`,
  `Papers.arxiv_2609_13989.farField_linearDegeneracy_forces_gamma_one`
- `Papers.arxiv_2609_13989.diagVec`, `Papers.arxiv_2609_13989.diagVec_apply`,
  `Papers.arxiv_2609_13989.counterConstU₀`, `Papers.arxiv_2609_13989.counterConstU₀_apply`,
  `Papers.arxiv_2609_13989.counterWeakSol₁`, `Papers.arxiv_2609_13989.counterWeakSol₁_apply`,
  `Papers.arxiv_2609_13989.counterWeakSol₂`, `Papers.arxiv_2609_13989.memBVLoc_halfSpace`,
  `Papers.arxiv_2609_13989.memBVLocVec_counterWeakSol₂`,
  `Papers.arxiv_2609_13989.halfSpace_weakForm_integral`,
  `Papers.arxiv_2609_13989.isViscousCauchySol_const_diagTwo`,
  `Papers.arxiv_2609_13989.isWeakSolution_counterWeakSol₁`,
  `Papers.arxiv_2609_13989.isWeakSolution_counterWeakSol₂`,
  `Papers.arxiv_2609_13989.not_ae_eq_counterWeakSol₂_counterWeakSol₁`,
  `Papers.arxiv_2609_13989.theorem_4_3_nonuniqueness_counterexample`

## Source correspondence

- `main.tex`:
  - Assumption 1.1 (`assumption_state_space`, lines 516-537): `counterexampleG`, `counterexampleK`,
    `counterexampleV`, `counterexampleV_apply`, `isAdmissibleVelocity_counterexample`,
    `mem_stateSpaceU_counterexample_of_Icc`.
  - Proposition 3.2 `(3.11)` (lines 1152-1154): `m0_lt_M0_of_box_subset`.
  - Theorem 4.3 (`main_theorem_1`, lines 2043-2059): `diagVec`, `counterConstU₀`,
    `counterWeakSol₁`, `counterWeakSol₂`, `memBVLoc_halfSpace`, `memBVLocVec_counterWeakSol₂`,
    `halfSpace_weakForm_integral`, `isViscousCauchySol_const_diagTwo`,
    `isWeakSolution_counterWeakSol₁`, `isWeakSolution_counterWeakSol₂`,
    `not_ae_eq_counterWeakSol₂_counterWeakSol₁`, `theorem_4_3_nonuniqueness_counterexample`.
  - Assumption 5.1 (`assumption2`, lines 2156-2158): `not_assumption2_of_farField`,
    `not_assumption2_of_farField_torus`, `not_forall_delta_eq_sub`.
  - Theorem 5.1 (`main_theorem_2`, lines 2151, 2161-2165):
    `farField_linearDegeneracy_forces_gamma_one`.
  - Lemma 5.3 (`lem:forW`, `(5.27)`, lines 2488-2491): `R2_pos_of_m0_lt_M0`.

## Formalization Notes

See `README.md#formalization-notes` for full discussion of Assumption 5.1 (`assumption2`),
Lemma 5.3 (`lem:forW`), Theorem 5.1 (`main_theorem_2`), and Theorem 4.3 (`main_theorem_1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ### 1. Admissible Velocity Setup for the `main_theorem_1` Counterexample -/

section CounterexampleSetup

/-- Ratio cone base `𝒢 = { θ : ℝ¹ | 0 < θ₀ < 5 }`. -/
def counterexampleG : Set (EuclideanSpace ℝ (Fin 1)) := { θ | θ 0 ∈ Ioo (0 : ℝ) 5 }

/-- Compact ratio slice `𝒦 = { θ : ℝ¹ | 1/4 ≤ θ₀ ≤ 4 }`. -/
def counterexampleK : Set (EuclideanSpace ℝ (Fin 1)) := { θ | θ 0 ∈ Icc (1 / 4 : ℝ) 4 }

/-- Homogeneous velocity `V(u) = u₁` (`n = 2`, degree `k = 1`). -/
def counterexampleV (U : EuclideanSpace ℝ (Fin 2)) : ℝ := U 0

@[simp] theorem counterexampleV_apply (U : EuclideanSpace ℝ (Fin 2)) :
    counterexampleV U = U 0 := by simp [counterexampleV]

/-- Assumption 1.1 holds for `(n = 2, k = 1, c = 1 / 2, counterexampleG, counterexampleK,
counterexampleV)`. -/
theorem isAdmissibleVelocity_counterexample :
    IsAdmissibleVelocity (n := 2) (by norm_num) 1 (1 / 2)
      counterexampleG counterexampleK counterexampleV := by
  rw [isAdmissibleVelocity_iff]
  have heG : counterexampleG = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Ioo 0 5 := rfl
  have heK : counterexampleK = (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
      Set.pi univ (fun _ : Fin 1 ↦ Icc (1 / 4 : ℝ) 4) := by
    ext θ; simp only [counterexampleK, mem_ofPred_eq, mem_image, mem_univ_pi]
    exact ⟨fun h ↦ ⟨fun _ ↦ θ 0, fun _ ↦ h, by ext i; fin_cases i; rfl⟩, fun ⟨_, h, rfl⟩ ↦ h 0⟩
  refine ⟨one_pos, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨EuclideanSpace.single 0 1, by simp [counterexampleG]⟩
  · rw [heG]; exact isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  · rw [heG]
    exact (convex_Ioo (0 : ℝ) 5).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
  · rw [heK]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (by fun_prop)
  · exact fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.congr fun _ _ ↦ rfl
  · intro U hU; rw [mem_coneC_iff, firstCoord_apply] at hU; exact hU.1
  · intro lam _ U _; simp [counterexampleV_apply, Real.rpow_one]

/-- Every state in the box `[1, 3]²` lies in
`stateSpaceU (by norm_num) (1 / 2) counterexampleK`. -/
theorem mem_stateSpaceU_counterexample_of_Icc {U : EuclideanSpace ℝ (Fin 2)}
    (h0 : U 0 ∈ Icc (1 : ℝ) 3) (h1 : U 1 ∈ Icc (1 : ℝ) 3) :
    U ∈ stateSpaceU (n := 2) (by norm_num) (1 / 2) counterexampleK := by
  have h0eq : U ⟨0, by norm_num⟩ = U 0 := rfl
  have h1eq : U ⟨1, by norm_num⟩ = U 1 := rfl
  rw [mem_stateSpaceU_iff, firstCoord_apply]
  refine ⟨by change (1 / 2 : ℝ) ≤ U 0; linarith [h0.1], ?_⟩
  change ratioVec (by norm_num) U 0 ∈ Icc (1 / 4 : ℝ) 4
  simp only [ratioVec_apply, Fin.val_zero, h0eq, h1eq]
  have hpos : 0 < U 0 := lt_of_lt_of_le one_pos h0.1
  rw [mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩

end CounterexampleSetup

/-! ### 2. Case 2 Disproofs of Assumption 5.1 (`assumption2`), `lem:forW`, and `main_theorem_2` -/

section Assumption51Refutation

/-- Whenever `0 < m < M` and `[m, M]^n ⊆ 𝒰` under Assumption 1.1, the bounds `(3.11)` satisfy
`0 < m₀ < M₀`. -/
theorem m0_lt_M0_of_box_subset {n : ℕ} (hn : 0 < n) {k c m M : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) (hm : 0 < m) (hM : m < M)
    (hbox : { U : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, U i ∈ Icc m M } ⊆
      stateSpaceU hn c K) :
    let box := { U : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, U i ∈ Icc m M }
    let m₀ := sInf (V '' box)
    let M₀ := sSup (V '' box)
    0 < m₀ ∧ m₀ < M₀ := by
  intro box m₀ M₀
  rw [isAdmissibleVelocity_iff] at hV
  have hbox_eq : box = (EuclideanSpace.equiv (Fin n) ℝ).symm ''
      Set.pi univ (fun _ : Fin n ↦ Icc m M) := by
    ext U; simp only [box, mem_ofPred_eq, mem_image, mem_univ_pi]
    exact ⟨fun hU ↦ ⟨U, hU, by ext i; rfl⟩, fun ⟨_, hy, rfl⟩ i ↦ hy i⟩
  have hbox_compact : IsCompact box := by
    rw [hbox_eq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (by fun_prop)
  let ones : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ 1
  have hm_mem : m • ones ∈ box := fun _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc, ones, WithLp.equiv_symm_apply, mul_one]
    exact ⟨le_rfl, hM.le⟩
  have hM_mem : M • ones ∈ box := fun _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc, ones, WithLp.equiv_symm_apply, mul_one]
    exact ⟨hM.le, le_rfl⟩
  have hsub_cone : box ⊆ coneC hn G :=
    hbox.trans (stateSpaceU_subset_coneC hn hV.2.1 hV.2.2.2.2.2.2.1)
  have hV_cont : ContinuousOn V box := hV.2.2.2.2.2.2.2.1.continuousOn.mono hsub_cone
  have himg_compact : IsCompact (V '' box) := hbox_compact.image_of_continuousOn hV_cont
  have himg_ne : (V '' box).Nonempty := ⟨V (m • ones), mem_image_of_mem V hm_mem⟩
  obtain ⟨U_min, hU_min_mem, hU_min⟩ := hbox_compact.exists_isMinOn ⟨m • ones, hm_mem⟩ hV_cont
  have hm₀_eq : m₀ = V U_min := le_antisymm
    (csInf_le himg_compact.bddBelow (mem_image_of_mem V hU_min_mem))
    (le_csInf himg_ne fun _ ⟨U, hU, h⟩ ↦ h ▸ hU_min hU)
  have hm₀_pos : 0 < m₀ := hm₀_eq ▸ hV.2.2.2.2.2.2.2.2.1 U_min (hsub_cone hU_min_mem)
  have hm₀_le : m₀ ≤ V (m • ones) := csInf_le himg_compact.bddBelow (mem_image_of_mem V hm_mem)
  have hM₀_ge : V (M • ones) ≤ M₀ := le_csSup himg_compact.bddAbove (mem_image_of_mem V hM_mem)
  have hscale : M • ones = (M / m) • (m • ones) := by ext i; simp [ones]; field_simp [hm.ne']
  have hV_m_pos : 0 < V (m • ones) := hV.2.2.2.2.2.2.2.2.1 (m • ones) (hsub_cone hm_mem)
  have hlt : V (m • ones) < V (M • ones) := by
    rw [hscale, hV.2.2.2.2.2.2.2.2.2 (M / m) (div_pos (hm.trans hM) hm) (m • ones)
      (hsub_cone hm_mem)]
    exact lt_mul_of_one_lt_left hV_m_pos (Real.one_lt_rpow ((one_lt_div hm).mpr hM) hV.1)
  exact ⟨hm₀_pos, lt_of_le_of_lt hm₀_le (lt_of_lt_of_le hlt hM₀_ge)⟩

private lemma ofReal_norm_le_eLpNorm_top_of_continuousAt {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {f : α → ℝ} {y : ℝ}
    (hy : ∀ ε : ℝ, 0 < ε → ∃ x : α, ContinuousAt f x ∧ |f x - y| < ε) :
    ENNReal.ofReal |y| ≤ eLpNorm f ⊤ μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNorm_exponent_top hf]
    rcases eq_or_lt_of_le (abs_nonneg y) with hy0 | hy_pos
    · rw [← hy0, ENNReal.ofReal_zero]; exact by positivity
    by_contra hlt; rw [not_le] at hlt
    have hne_top : eLpNormEssSup f μ ≠ ⊤ := hlt.ne_top
    let r := (eLpNormEssSup f μ).toReal
    have hr_eq : ENNReal.ofReal r = eLpNormEssSup f μ := ENNReal.ofReal_toReal hne_top
    have hr_lt : r < |y| := by
      rw [← hr_eq] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mp hlt
    obtain ⟨x, hx_cont, hxy⟩ := hy ((|y| - r) / 2) (by linarith)
    have hnhds : f ⁻¹' Metric.ball (f x) ((|y| - r) / 2) ∈ 𝓝 x :=
      hx_cont.preimage_mem_nhds (Metric.ball_mem_nhds (f x) (by linarith))
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hnhds
    have hU_pos : μ U ≠ 0 := hU_open.measure_ne_zero μ ⟨x, hxU⟩
    have hae := MeasureTheory.eNorm_ae_le_eLpNormEssSup f μ
    have hex : ∃ p ∈ U, ‖f p‖ₑ ≤ eLpNormEssSup f μ := by
      by_contra hno; push Not at hno
      exact hU_pos (measure_mono_null (fun p hp ↦ not_le.mpr (hno p hp)) (ae_iff.mp hae))
    obtain ⟨p, hpU, hp_le⟩ := hex
    rw [← hr_eq, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      at hp_le
    have hball : |f p - f x| < (|y| - r) / 2 := by simpa [Real.dist_eq] using hU_sub hpU
    have htri : |f p - y| < |y| - r := (abs_sub_le (f p) (f x) y).trans_lt (by linarith)
    have h1 : |y| ≤ |f p| + |f p - y| := by
      simpa [sub_sub_cancel] using abs_sub (f p) (f p - y)
    linarith
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

private lemma ofReal_comp_le_eLpNorm_top {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {W₀ : α → ℝ} {γ : ℝ → α} {W_minus : ℝ} (hWm : 0 < W_minus)
    (hγ_cont : ∀ r : ℝ, ContinuousAt W₀ (γ r))
    (hlim : Tendsto (fun r ↦ W₀ (γ r)) atBot (𝓝 W_minus))
    {φ : ℝ → ℝ} (hφ_cont : ∀ w : ℝ, 0 < w → ContinuousAt φ w) (hφ_pos : 0 < φ W_minus) :
    ENNReal.ofReal (φ W_minus) ≤ eLpNorm (fun x ↦ φ (W₀ x)) ⊤ μ := by
  rw [← abs_of_pos hφ_pos]
  refine ofReal_norm_le_eLpNorm_top_of_continuousAt fun ε hε ↦ ?_
  have hpos_ev : ∀ᶠ r in atBot, 0 < W₀ (γ r) := hlim (Ioi_mem_nhds hWm)
  have hdist_ev : ∀ᶠ r in atBot, |φ (W₀ (γ r)) - φ W_minus| < ε := by
    have ht := (hφ_cont W_minus hWm).tendsto.comp hlim
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp ht ε hε
  obtain ⟨r, hr_pos, hr_dist⟩ := (hpos_ev.and hdist_ev).exists
  exact ⟨γ r, (hφ_cont _ hr_pos).comp (hγ_cont r), hr_dist⟩

private lemma farField_lower_bounds_of_isOpenPosMeasure {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {m₀ M₀ W_minus k : ℝ} (hm₀ : 0 < m₀) (hmM : m₀ < M₀) (hWm : 0 < W_minus) (hk : 0 < k)
    {W₀ : α → ℝ} {γ : ℝ → α}
    (hγ_cont : ∀ r : ℝ, ContinuousAt W₀ (γ r))
    (hlim : Tendsto (fun r ↦ W₀ (γ r)) atBot (𝓝 W_minus)) :
    ENNReal.ofReal m₀ * ENNReal.ofReal (W_minus ^ (k + 1)) <
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ W₀ x ^ (k + 1)) ⊤ μ ∧
      ENNReal.ofReal m₀ * ENNReal.ofReal (k * (k + 1) * W_minus ^ (k - 1)) <
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ k * (k + 1) * W₀ x ^ (k - 1)) ⊤ μ := by
  have hrpow : ∀ r w : ℝ, 0 < w → ContinuousAt (fun t : ℝ ↦ t ^ r) w := fun r w hw ↦
    ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hw.ne')
  have h1 := ofReal_comp_le_eLpNorm_top (μ := μ) hWm hγ_cont hlim (hrpow (k + 1))
    (Real.rpow_pos_of_pos hWm _)
  have hφ2_pos : 0 < k * (k + 1) * W_minus ^ (k - 1) :=
    mul_pos (mul_pos hk (by linarith)) (Real.rpow_pos_of_pos hWm _)
  have h2 := ofReal_comp_le_eLpNorm_top (μ := μ) hWm hγ_cont hlim
    (fun w hw ↦ continuousAt_const.mul (hrpow (k - 1) w hw)) hφ2_pos
  have hstrict : ∀ {p : ℝ}, 0 < p → ENNReal.ofReal m₀ * ENNReal.ofReal p <
      ENNReal.ofReal M₀ * ENNReal.ofReal p := fun {p} hp ↦ by
    rw [← ENNReal.ofReal_mul hm₀.le, ← ENNReal.ofReal_mul (hm₀.trans hmM).le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (hm₀.trans hmM) hp)]
    exact mul_lt_mul_of_pos_right hmM hp
  exact ⟨lt_of_lt_of_le (hstrict (Real.rpow_pos_of_pos hWm _))
      (mul_le_mul_of_nonneg_left h1 (by positivity)),
    lt_of_lt_of_le (hstrict hφ2_pos) (mul_le_mul_of_nonneg_left h2 (by positivity))⟩

/-- Refutation of Assumption 5.1 (`assumption2`) and its `f₁''`-repaired variant on `ℝ^d`:
whenever `0 < m₀ < M₀`, `0 < W_minus`, `0 < k`, and `W₀` is continuous with `W₀(r e₁) → W_minus`
as `r → -∞`, both `M₀ ‖W₀^{k+1}‖_{L^∞} > m₀ W_-^{k+1}` and
`M₀ ‖f₁''(W₀)‖_{L^∞} > m₀ f₁''(W_-)`. -/
theorem not_assumption2_of_farField {d : ℕ} (hd : 0 < d) {m₀ M₀ W_minus k : ℝ}
    (hm₀ : 0 < m₀) (hmM : m₀ < M₀) (hWm : 0 < W_minus) (hk : 0 < k)
    {W₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hW₀_cont : Continuous W₀)
    (hlim : Tendsto (fun r : ℝ ↦ W₀ (EuclideanSpace.single ⟨0, hd⟩ r)) atBot (𝓝 W_minus)) :
    ENNReal.ofReal m₀ * ENNReal.ofReal (W_minus ^ (k + 1)) <
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ W₀ x ^ (k + 1)) ⊤ volume ∧
      ENNReal.ofReal m₀ * ENNReal.ofReal (k * (k + 1) * W_minus ^ (k - 1)) <
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ k * (k + 1) * W₀ x ^ (k - 1)) ⊤ volume :=
  farField_lower_bounds_of_isOpenPosMeasure hm₀ hmM hWm hk
    (fun _ ↦ hW₀_cont.continuousAt) hlim

private lemma isOpenPosMeasure_prod_torus (m : ℕ) :
    (volume : Measure (ℝ × UnitAddTorus (Fin m))).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.mp hU x y hxy
  obtain ⟨t, ht, htv⟩ := isOpen_pi_iff'.mp hv y hyv
  have hsub : u ×ˢ Set.pi univ t ⊆ U := (Set.prod_mono_right htv).trans huv
  have hu_pos : 0 < volume u := hu.measure_pos volume ⟨x, hxu⟩
  have hti_pos : ∀ i, 0 < (AddCircle.haarAddCircle : Measure UnitAddCircle) (t i) := fun i ↦ by
    have hvol_i : 0 < (volume : Measure UnitAddCircle) (t i) :=
      (ht i).1.measure_pos volume ⟨y i, (ht i).2⟩
    rwa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hvol_i
  have hv_ne : (volume : Measure (UnitAddTorus (Fin m))) (Set.pi univ t) ≠ 0 := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hti_pos i).ne'
  have hprod_pos : 0 < (volume : Measure (ℝ × UnitAddTorus (Fin m))) (u ×ˢ Set.pi univ t) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_pos hu_pos.ne' hv_ne
  exact (lt_of_lt_of_le hprod_pos (measure_mono hsub)).ne'

/-- Refutation of Assumption 5.1 (`assumption2`) and its `f₁''`-repaired variant on the cylinder
`Ω_s = ℝ × 𝕋^{d-1}` (`UnitAddTorus`) used in Section 5 of the paper. -/
theorem not_assumption2_of_farField_torus {d : ℕ} {m₀ M₀ W_minus k : ℝ}
    (hm₀ : 0 < m₀) (hmM : m₀ < M₀) (hWm : 0 < W_minus) (hk : 0 < k)
    {W₀ : ℝ × UnitAddTorus (Fin (d - 1)) → ℝ} (hW₀_cont : Continuous W₀)
    (y₀ : UnitAddTorus (Fin (d - 1)))
    (hlim : Tendsto (fun x₁ : ℝ ↦ W₀ (x₁, y₀)) atBot (𝓝 W_minus)) :
    ENNReal.ofReal m₀ * ENNReal.ofReal (W_minus ^ (k + 1)) <
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ W₀ x ^ (k + 1)) ⊤ volume ∧
      ENNReal.ofReal m₀ * ENNReal.ofReal (k * (k + 1) * W_minus ^ (k - 1)) <
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ k * (k + 1) * W₀ x ^ (k - 1)) ⊤ volume :=
  @farField_lower_bounds_of_isOpenPosMeasure _ _ _ _ (isOpenPosMeasure_prod_torus (d - 1))
    m₀ M₀ W_minus k hm₀ hmM hWm hk W₀ (fun x₁ ↦ (x₁, y₀))
    (fun _ ↦ hW₀_cont.continuousAt) hlim

/-- Strict positivity of `R₂` in `(5.27)` (`lem:forW`) whenever `0 < m₀ < M₀`, `0 < W_minus`,
`0 < k`, `0 < ε`, `0 < δ`, `0 < C`, `0 ≤ normB''`, and `f₁''(W_minus) ≤ normF1''`: thus `R₂ ≤ 0`
cannot hold for any `δ > 0`. -/
theorem R2_pos_of_m0_lt_M0 {m₀ M₀ W_minus k ε δ C normF1'' normB'' : ℝ}
    (hm₀ : 0 < m₀) (hmM : m₀ < M₀) (hWm : 0 < W_minus) (hk : 0 < k) (hε : 0 < ε)
    (hδ : 0 < δ) (hC : 0 < C) (hB : 0 ≤ normB'')
    (hF : k * (k + 1) * W_minus ^ (k - 1) ≤ normF1'') :
    let f1''W := k * (k + 1) * W_minus ^ (k - 1)
    0 < (C / ε) * δ ^ 2 + (normB'' * f1''W / (4 * ε * k * m₀) + 3 * C / 2) * δ +
      (1 / 2 : ℝ) * (normF1'' - (m₀ / M₀) * f1''W) := by
  intro f1''W
  have hf_pos : 0 < f1''W := mul_pos (mul_pos hk (by linarith)) (Real.rpow_pos_of_pos hWm _)
  have hratio : m₀ / M₀ < 1 := (div_lt_one (hm₀.trans hmM)).mpr hmM
  have hconst_pos : 0 < (1 / 2 : ℝ) * (normF1'' - (m₀ / M₀) * f1''W) := by
    nlinarith [mul_lt_of_lt_one_left hf_pos hratio]
  have hquad_pos : 0 < (C / ε) * δ ^ 2 := mul_pos (div_pos hC hε) (sq_pos_of_pos hδ)
  have hlin_pos : 0 < (normB'' * f1''W / (4 * ε * k * m₀) + 3 * C / 2) * δ :=
    mul_pos (by positivity) hδ
  linarith

/-- Literal self-contradiction in Assumption 5.1 (`assumption2`): `W_plus = W_minus - δ'` cannot
hold for all `δ' ∈ (0, 1)`. -/
theorem not_forall_delta_eq_sub (W_minus W_plus : ℝ) :
    ¬ ∀ δ' ∈ Ioo (0 : ℝ) 1, W_plus = W_minus - δ' := by
  intro h; have h1 := h (1 / 4) (by norm_num); have h2 := h (1 / 2) (by norm_num); linarith

/-- In Theorem 5.1 (`main_theorem_2`), combining the constant-ratio far-field states `(5.3)`
(`u_{i±} = γ_i u_{1±}`) with the uniform componentwise shock-strength condition
`u_{i+} = u_{i-} - δ` (`δ > 0`) forces `γ_i = 1` for every `i ≥ 2`. -/
theorem farField_linearDegeneracy_forces_gamma_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u_minus u_plus γ : Fin n → ℝ} (h1 : 0 < n)
    (hdiff : ∀ i : Fin n, u_plus i = u_minus i - δ)
    (hratio_minus : ∀ i : Fin n, i.1 ≠ 0 → u_minus i = γ i * u_minus ⟨0, h1⟩)
    (hratio_plus : ∀ i : Fin n, i.1 ≠ 0 → u_plus i = γ i * u_plus ⟨0, h1⟩)
    (i : Fin n) (hi : i.1 ≠ 0) : γ i = 1 := by
  have h0 := hdiff ⟨0, h1⟩; have hi' := hdiff i
  rw [hratio_plus i hi, hratio_minus i hi, h0] at hi'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hδ.ne')

end Assumption51Refutation

/-! ### 3. Case 2 Non-Uniqueness Disproof of Theorem 4.3 (`main_theorem_1`) -/

section Theorem43Refutation

open TopologicalSpace
open scoped InnerProductSpace Gradient

/-- Diagonal state vector `(w, w)ᵀ ∈ ℝ²`. -/
def diagVec (w : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ w

@[simp] theorem diagVec_apply (w : ℝ) (i : Fin 2) : diagVec w i = w := by simp [diagVec]

/-- Constant initial datum `U₀(x) ≡ (2, 2)ᵀ ∈ [1, 3]² ⊂ 𝒰`. -/
def counterConstU₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ diagVec 2

@[simp] theorem counterConstU₀_apply (x : EuclideanSpace ℝ (Fin 1)) :
    counterConstU₀ x = diagVec 2 := by simp [counterConstU₀]

/-- First weak solution `U₁(x, t) ≡ (2, 2)ᵀ`, equal to the constant viscous limit. -/
def counterWeakSol₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ diagVec 2

@[simp] theorem counterWeakSol₁_apply (z : EuclideanSpace ℝ (Fin 2)) :
    counterWeakSol₁ z = diagVec 2 := by simp [counterWeakSol₁]

/-- Second weak solution `U₂(x, t)` for `counterConstU₀`, jumping across `x = 3t, 4t, 5t`. -/
def counterWeakSol₂ (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let x := z 0; let t := spacetimeTime z
  if x < 3 * t then diagVec 2
  else if x < 4 * t then diagVec 1
  else if x < 5 * t then diagVec 3
  else diagVec 2

private def r1MeasEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma r1MeasEquiv_apply (x : ℝ) : r1MeasEquiv x = EuclideanSpace.single 0 x := by
  ext i; fin_cases i; simp [r1MeasEquiv]

private lemma measurePreserving_r1MeasEquiv : MeasurePreserving r1MeasEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private def r2CLE : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := p.1 • EuclideanSpace.single (0 : Fin 2) 1 + p.2 • EuclideanSpace.single (1 : Fin 2) 1
  invFun z := (z 0, z 1)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma r2CLE_apply (p : ℝ × ℝ) : r2CLE p =
    p.1 • EuclideanSpace.single (0 : Fin 2) 1 + p.2 • EuclideanSpace.single (1 : Fin 2) 1 := rfl

private def r2MeasEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  r2CLE.toHomeomorph.toMeasurableEquiv

private lemma r2CLE_pack (x t : ℝ) :
    r2CLE (x, t) = spacetimePack (EuclideanSpace.single (0 : Fin 1) x) t := by
  ext i; fin_cases i
  · change (r2CLE (x, t)) 0 =
      (spacetimeSpace (spacetimePack (EuclideanSpace.single (0 : Fin 1) x) t)) 0
    rw [spacetimeSpace_pack]; simp [r2CLE_apply]
  · change (r2CLE (x, t)) 1 =
      spacetimeTime (spacetimePack (EuclideanSpace.single (0 : Fin 1) x) t)
    rw [spacetimeTime_pack]; simp [r2CLE_apply]

private lemma r2CLE_zero (x t : ℝ) : (r2CLE (x, t)) 0 = x := by simp [r2CLE_apply]
private lemma r2CLE_time (x t : ℝ) : spacetimeTime (r2CLE (x, t)) = t := by
  rw [r2CLE_pack, spacetimeTime_pack]
private lemma r2CLE_diag (a : ℝ) : r2CLE (a, 1) = EuclideanSpace.single (Fin.last 1) 1 +
    a • EuclideanSpace.single (0 : Fin 1).castSucc 1 := by ext i; fin_cases i <;> simp [r2CLE_apply]

private lemma measurePreserving_r2MeasEquiv :
    MeasurePreserving r2MeasEquiv (volume.prod volume) volume := by
  refine ((measurePreserving_spacetimeMeasEquiv 1).comp
    (measurePreserving_r1MeasEquiv.prod (MeasurePreserving.id volume))).congr
    r2MeasEquiv.measurable (Eventually.of_forall fun p ↦ ?_)
  change spacetimePack (r1MeasEquiv p.1) p.2 = r2CLE (p.1, p.2); rw [r1MeasEquiv_apply, r2CLE_pack]

private lemma exists_box_bound_of_isCompact {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K, |z 0| ≤ R ∧ |spacetimeTime z| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max R₀ 1, by positivity, fun z hz ↦ ?_⟩
  have hnz : ‖z‖ ≤ max R₀ 1 := (mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left _ _)
  have ht : |spacetimeTime z| ≤ ‖z‖ := by
    change |z (Fin.last 1)| ≤ ‖z‖; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (Fin.last 1)
  exact ⟨le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0) hnz, ht.trans hnz⟩

private lemma eq_zero_of_outside_box {K : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ}
    (hK : ∀ z ∈ K, |z 0| ≤ R ∧ |spacetimeTime z| ≤ R) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgK : tsupport g ⊆ K) {x t : ℝ} (hxt : R < |x| ∨ R < |t|) :
    g (r2CLE (x, t)) = 0 ∧ fderiv ℝ g (r2CLE (x, t)) = 0 := by
  have hnot : r2CLE (x, t) ∉ tsupport g := fun hm ↦ by
    have hz := hK _ (hgK hm); rw [r2CLE_zero, r2CLE_time] at hz
    rcases hxt with hx | ht <;> linarith
  exact ⟨image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot⟩

private lemma hasDerivAt_line {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 1 g)
    (x₀ t₀ vx vt s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ g (r2CLE (x₀ + vx * r, t₀ + vt * r)))
      (fderiv ℝ g (r2CLE (x₀ + vx * s, t₀ + vt * s)) (r2CLE (vx, vt))) s := by
  have heq : (fun r : ℝ ↦ (x₀ + vx * r, t₀ + vt * r)) = fun r ↦ (x₀, t₀) + r • (vx, vt) := by
    funext r; ext <;> simp [smul_eq_mul] <;> ring
  have hp : HasDerivAt (fun r : ℝ ↦ (x₀ + vx * r, t₀ + vt * r)) (vx, vt) s := by
    rw [heq]; simpa using ((hasDerivAt_id s).smul_const (vx, vt)).const_add (x₀, t₀)
  exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
    (r2CLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp)

private lemma memBV_const {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin d))))) (c : ℝ) :
    TauCeti.MemBV volume U (fun _ ↦ c) := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  exact TauCeti.memBV_iff.mpr
    ⟨integrable_const c, by rw [TauCeti.totalVariationOn_const]; exact ENNReal.zero_lt_top⟩

private lemma integrable_fderiv_apply {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cd : ContDiff ℝ 1 g)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : IsCompact K) (hg_ts : tsupport g ⊆ K)
    (e : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun z ↦ fderiv ℝ g z e) ∧ HasCompactSupport (fun z ↦ fderiv ℝ g z e) ∧
      Integrable (fun z ↦ fderiv ℝ g z e) volume :=
  have hc : Continuous fun z ↦ fderiv ℝ g z e :=
    (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs : HasCompactSupport fun z ↦ fderiv ℝ g z e :=
    HasCompactSupport.of_support_subset_isCompact hKc fun z hz ↦ hg_ts <| by
      by_contra hn; exact hz (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply])
  ⟨hc, hs, hc.integrable_of_hasCompactSupport hs⟩

private lemma integrable_bounded_mul {f w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Integrable f volume) (hw_m : Measurable w) (hw_bd : ∀ z, ‖w z‖ ≤ 1) :
    Integrable (fun z ↦ w z * f z) volume :=
  hf.norm.mono' (hw_m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ (norm_mul _ _).trans_le
      (mul_le_of_le_one_left (norm_nonneg _) (hw_bd z)))

private lemma measurable_halfSpace_ind (a : ℝ) : Measurable
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ if a * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) :=
  Measurable.ite (isClosed_le (continuous_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 1)).continuous)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet
    measurable_const measurable_const

private lemma integral_deriv_halfline_le {F F' : ℝ → ℝ} {c R : ℝ} (hR : 0 < R)
    (hd : ∀ s, HasDerivAt F (F' s) s) (hc : Continuous F')
    (hsupp : ∀ s, R < |s| → F s = 0 ∧ F' s = 0) :
    ∫ s : ℝ, (if s ≤ c then (1 : ℝ) else 0) * F' s = F c := by
  let m := min c (-R - 1)
  have hmR : m < -R := lt_of_le_of_lt (min_le_right c (-R - 1)) (by linarith)
  have hset : ∫ s : ℝ, (if s ≤ c then (1 : ℝ) else 0) * F' s = ∫ s in m..c, F' s := by
    rw [intervalIntegral.integral_of_le (min_le_left c (-R - 1)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc m c)]
    · exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.2]
    · intro s hs; rcases le_or_gt s m with hle | hgt
      · rw [(hsupp s (by rw [abs_of_neg (by linarith)]; linarith)).2, mul_zero]
      · simp [show ¬ s ≤ c from fun hle ↦ hs ⟨hgt, hle⟩]
  rw [hset, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable m c), (hsupp m (by rw [abs_of_neg (by linarith)]; linarith)).1, sub_zero]

private lemma integral_deriv_halfline_ge {F F' : ℝ → ℝ} {c R : ℝ} (hR : 0 < R)
    (hd : ∀ s, HasDerivAt F (F' s) s) (hc : Continuous F')
    (hsupp : ∀ s, R < |s| → F s = 0 ∧ F' s = 0) :
    ∫ s : ℝ, (if c ≤ s then (1 : ℝ) else 0) * F' s = -F c := by
  have hd' : ∀ s, HasDerivAt (fun r ↦ -F (-r)) (F' (-s)) s := fun s ↦ by
    convert ((hd (-s)).comp s (hasDerivAt_neg s)).neg using 1 <;> [rfl; ring]
  have h := integral_deriv_halfline_le (F := fun s ↦ -F (-s)) (F' := fun s ↦ F' (-s))
    (c := -c) hR hd' (hc.comp continuous_neg) fun s hs ↦ by
      have hs' : R < |-s| := by simpa [abs_neg] using hs
      exact ⟨by rw [(hsupp _ hs').1, neg_zero], (hsupp _ hs').2⟩
  rw [← integral_neg_eq_self (fun s ↦ (if s ≤ -c then (1 : ℝ) else 0) * F' (-s))] at h
  simpa [neg_le] using h

private lemma integral_Icc_le_two_mul {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hout : ∀ s ∉ Icc (-R) R, h s = 0) (hbd : ∀ s ∈ Icc (-R) R, |h s| ≤ 1) :
    ∫ s : ℝ, h s ≤ 2 * R := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hb : ‖∫ s in Icc (-R) R, h s‖ ≤ 1 * volume.real (Icc (-R) R) :=
    norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun s hs ↦ by
      simpa [Real.norm_eq_abs] using hbd s hs
  refine (le_abs_self _).trans ?_
  simpa [Real.norm_eq_abs, Real.volume_real_Icc_of_le (by linarith : -R ≤ R),
    show R - -R = 2 * R by ring] using hb

/-- The indicator of the half-space `{z | a * t ≤ x}` (`a > 0`) belongs to `BV_loc` on every
open set `Ω ⊆ ℝ²`. -/
theorem memBVLoc_halfSpace {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {a : ℝ} (ha : 0 < a) :
    MemBVLoc volume Ω (fun z ↦ if a * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if a * spacetimeTime z ≤ z 0 then 1 else 0
  have hu_m : Measurable u := measurable_halfSpace_ind a
  have hu_bd : ∀ z, ‖u z‖ ≤ 1 := fun z ↦ by dsimp only [u]; split_ifs <;> norm_num
  intro U hUc _
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  refine TauCeti.memBV_iff.mpr
    ⟨Integrable.of_bound hu_m.aestronglyMeasurable 1 (Eventually.of_forall hu_bd), ?_⟩
  obtain ⟨R, hR_pos, hR_bd⟩ := exists_box_bound_of_isCompact hUc
  have htv : TauCeti.totalVariationOn volume U u ≤ ENNReal.ofReal (4 * R) := by
    refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦ φ y i
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    have hψ_cd : ∀ i, ContDiff ℝ 1 (ψ i) := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.contDiff).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hψ_ts : ∀ i, tsupport (ψ i) ⊆ closure (U : Set _) := fun i ↦ (closure_mono fun y hy ↦ by
      by_contra h0; exact (Function.mem_support.mp hy) (by simp [ψ, not_not.mp h0])).trans
      (φ.tsupport_subset.trans subset_closure)
    have hψ_bd : ∀ i y, |ψ i y| ≤ 1 := fun i y ↦
      le_trans (by simpa [ψ, Real.norm_eq_abs] using PiLp.norm_apply_le (φ y) i) (hφ y)
    have hfd := fun i ↦ integrable_fderiv_apply (hψ_cd i) hUc (hψ_ts i) (e i)
    have hdiv : ∀ z, TestFunction.divergenceCLM φ z * u z =
        u z * fderiv ℝ (ψ 0) z (e 0) + u z * fderiv ℝ (ψ 1) z (e 1) := fun z ↦ by
      rw [TestFunction.divergenceCLM_apply_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        φ z, Fin.sum_univ_two, add_mul]
      have hd : ∀ i : Fin 2, lineDeriv ℝ (fun y ↦ φ y i) z (PiLp.single 2 i 1) =
          fderiv ℝ (ψ i) z (e i) := fun i ↦
        ((hψ_cd i).differentiable one_ne_zero z).lineDeriv_eq_fderiv
      simp only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, PiLp.basisFun_apply, hd]; ring
    have hfi : ∀ i, Integrable (fun z ↦ u z * fderiv ℝ (ψ i) z (e i)) volume := fun i ↦
      integrable_bounded_mul (hfd i).2.2 hu_m hu_bd
    have hprod : ∀ i, Integrable (fun p : ℝ × ℝ ↦ u (r2MeasEquiv p) *
        fderiv ℝ (ψ i) (r2MeasEquiv p) (e i)) (volume.prod volume) := fun i ↦
      (measurePreserving_r2MeasEquiv.integrable_comp_emb
        r2MeasEquiv.measurableEmbedding).mpr (hfi i)
    simp_rw [hdiv]; rw [integral_add (hfi 0) (hfi 1)]
    have h0 : ∫ z, u z * fderiv ℝ (ψ 0) z (e 0) ∂volume ≤ 2 * R := by
      rw [← measurePreserving_r2MeasEquiv.integral_comp r2MeasEquiv.measurableEmbedding,
        integral_prod_symm _ (hprod 0)]
      change ∫ t : ℝ, ∫ x : ℝ, u (r2CLE (x, t)) * fderiv ℝ (ψ 0) (r2CLE (x, t)) (e 0) ≤ 2 * R
      refine integral_Icc_le_two_mul hR_pos (fun t ht ↦ integral_eq_zero_of_ae (Eventually.of_forall
        fun x ↦ ?_)) fun t _ ↦ ?_
      · simp [(eq_zero_of_outside_box hR_bd (hψ_ts 0) (x := x)
          (Or.inr (by by_contra hle; rw [not_lt, abs_le] at hle; exact ht hle))).2]
      · have hI := integral_deriv_halfline_ge hR_pos
          (F' := fun s ↦ fderiv ℝ (ψ 0) (r2CLE (s, t)) (e 0)) (c := a * t)
          (fun s ↦ by simpa [e, r2CLE_apply] using hasDerivAt_line (hψ_cd 0) 0 t 1 0 s)
          ((hfd 0).1.comp (r2CLE.continuous.comp (continuous_id.prodMk continuous_const)))
          fun s hs ↦ have h := eq_zero_of_outside_box hR_bd (hψ_ts 0) (t := t) (Or.inl hs)
            ⟨h.1, by rw [h.2, zero_apply]⟩
        simp only [u, r2CLE_zero, r2CLE_time]; rw [hI, abs_neg]; exact hψ_bd 0 _
    have h1 : ∫ z, u z * fderiv ℝ (ψ 1) z (e 1) ∂volume ≤ 2 * R := by
      rw [← measurePreserving_r2MeasEquiv.integral_comp r2MeasEquiv.measurableEmbedding,
        integral_prod _ (hprod 1)]
      change ∫ x : ℝ, ∫ t : ℝ, u (r2CLE (x, t)) * fderiv ℝ (ψ 1) (r2CLE (x, t)) (e 1) ≤ 2 * R
      refine integral_Icc_le_two_mul hR_pos (fun x hx ↦ integral_eq_zero_of_ae (Eventually.of_forall
        fun t ↦ ?_)) fun x _ ↦ ?_
      · simp [(eq_zero_of_outside_box hR_bd (hψ_ts 1) (t := t)
          (Or.inl (by by_contra hle; rw [not_lt, abs_le] at hle; exact hx hle))).2]
      · have hI := integral_deriv_halfline_le hR_pos
          (F' := fun t ↦ fderiv ℝ (ψ 1) (r2CLE (x, t)) (e 1)) (c := x / a)
          (fun t ↦ by simpa [e, r2CLE_apply] using hasDerivAt_line (hψ_cd 1) x 0 0 1 t)
          ((hfd 1).1.comp (r2CLE.continuous.comp (continuous_const.prodMk continuous_id)))
          fun s hs ↦ have h := eq_zero_of_outside_box hR_bd (hψ_ts 1) (x := x) (Or.inr hs)
            ⟨h.1, by rw [h.2, zero_apply]⟩
        simp_rw [show ∀ t, u (r2CLE (x, t)) = if t ≤ x / a then 1 else 0 from fun t ↦ by
          simp only [u, r2CLE_zero, r2CLE_time, ← le_div_iff₀' ha]]
        rw [hI]; exact hψ_bd 1 _
    linarith
  exact htv.trans_lt ENNReal.ofReal_lt_top

private lemma counterWeakSol₂_eq_halfSpace {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < spacetimeTime z) (i : Fin 2) :
    counterWeakSol₂ z i = 2 - (if 3 * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) +
      2 * (if 4 * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) -
      (if 5 * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) := by
  dsimp only [counterWeakSol₂]
  rcases lt_or_ge (z 0) (3 * spacetimeTime z) with h3 | h3
  · simp only [h3, h3.not_ge, show ¬ 4 * spacetimeTime z ≤ z 0 by linarith,
      show ¬ 5 * spacetimeTime z ≤ z 0 by linarith, diagVec_apply, ↓reduceIte]; norm_num
  · rcases lt_or_ge (z 0) (4 * spacetimeTime z) with h4 | h4
    · simp only [h3.not_gt, h3, h4, h4.not_ge, show ¬ 5 * spacetimeTime z ≤ z 0 by linarith,
        diagVec_apply, ↓reduceIte]; norm_num
    · rcases lt_or_ge (z 0) (5 * spacetimeTime z) with h5 | h5
      · simp only [h3.not_gt, h3, h4.not_gt, h4, h5, h5.not_ge, diagVec_apply, ↓reduceIte]; norm_num
      · simp only [h3.not_gt, h3, h4.not_gt, h4, h5.not_gt, h5, diagVec_apply, ↓reduceIte]; norm_num

private lemma counterWeakSol₂_sq_eq_halfSpace {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < spacetimeTime z) (i : Fin 2) :
    counterexampleV (counterWeakSol₂ z) * counterWeakSol₂ z i =
      4 - 3 * (if 3 * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) +
        8 * (if 4 * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) -
        5 * (if 5 * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) := by
  rw [counterexampleV_apply, counterWeakSol₂_eq_halfSpace hz 0, counterWeakSol₂_eq_halfSpace hz i]
  rcases lt_or_ge (z 0) (3 * spacetimeTime z) with h3 | h3
  · simp only [h3.not_ge, show ¬ 4 * spacetimeTime z ≤ z 0 by linarith,
      show ¬ 5 * spacetimeTime z ≤ z 0 by linarith, ↓reduceIte]; norm_num
  · rcases lt_or_ge (z 0) (4 * spacetimeTime z) with h4 | h4
    · simp only [h3, h4.not_ge, show ¬ 5 * spacetimeTime z ≤ z 0 by linarith, ↓reduceIte]; norm_num
    · rcases lt_or_ge (z 0) (5 * spacetimeTime z) with h5 | h5
      · simp only [h3, h4, h5.not_ge, ↓reduceIte]; norm_num
      · simp only [h3, h4, h5, ↓reduceIte]; norm_num

/-- `counterWeakSol₂` has locally bounded variation on `Ω_T`. -/
theorem memBVLocVec_counterWeakSol₂ {T : ℝ} : MemBVLocVec volume (omegaT 1 T) counterWeakSol₂ := by
  intro i U hUc hUΩ
  refine (TauCeti.memBV_congr_ae ?_).mp ((((memBV_const hUc 2).sub
    (memBVLoc_halfSpace (Ω := omegaT 1 T) (by norm_num : (0 : ℝ) < 3) U hUc hUΩ)).add
    ((memBVLoc_halfSpace (Ω := omegaT 1 T) (by norm_num : (0 : ℝ) < 4) U hUc hUΩ).smul 2)).sub
    (memBVLoc_halfSpace (Ω := omegaT 1 T) (by norm_num : (0 : ℝ) < 5) U hUc hUΩ))
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hzU
  exact (counterWeakSol₂_eq_halfSpace (hUΩ (subset_closure hzU)).1 i).symm

private lemma halfSpace_weakForm_integral_gen {T : ℝ} (hT : 0 < T) (a : ℝ)
    {w : ℝ → ℝ} (hw_m : Measurable w) (hw_bd : ∀ u, ‖w u‖ ≤ 1)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cd : ContDiff ℝ 1 g)
    (hg_supp : HasCompactSupport g) (hg_T : ∀ z, T ≤ spacetimeTime z → g z = 0) :
    ∫ z in (omegaT 1 T : Set _), w (z 0 - a * spacetimeTime z) *
      (fderiv ℝ g z (EuclideanSpace.single (Fin.last 1) 1) +
        a * fderiv ℝ g z (EuclideanSpace.single (0 : Fin 1).castSucc 1)) =
      - ∫ x : EuclideanSpace ℝ (Fin 1), w (x 0) * g (spacetimePack x 0) := by
  let v := r2CLE (a, 1)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ w (z 0 - a * spacetimeTime z) * fderiv ℝ g z v
  simp_rw [show ∀ z, w (z 0 - a * spacetimeTime z) * (fderiv ℝ g z
    (EuclideanSpace.single (Fin.last 1) 1) + a * fderiv ℝ g z
      (EuclideanSpace.single (0 : Fin 1).castSucc 1)) = F z from fun z ↦ by
    simp [F, v, r2CLE_diag, map_add, map_smul, smul_eq_mul]]
  obtain ⟨hcont_dv, hsupp_dv, hint_dv⟩ :=
    integrable_fderiv_apply hg_cd hg_supp.isCompact Subset.rfl v
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ((omegaT 1 T : Set _).indicator F)
      (r2MeasEquiv p)) (volume.prod volume) :=
    (measurePreserving_r2MeasEquiv.integrable_comp_emb r2MeasEquiv.measurableEmbedding).mpr
      ((integrable_bounded_mul hint_dv (hw_m.comp ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.sub (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ)
        (Fin.last 1)).continuous)).measurable) fun _ ↦ hw_bd _).indicator
        (omegaT 1 T).isOpen.measurableSet)
  rw [← integral_indicator (omegaT 1 T).isOpen.measurableSet,
    ← measurePreserving_r2MeasEquiv.integral_comp r2MeasEquiv.measurableEmbedding,
    integral_prod_symm _ hint_prod]
  let H : ℝ → ℝ → ℝ := fun t u ↦
    if t ∈ Ioo 0 T then w u * fderiv ℝ g (r2CLE (u + a * t, t)) v else 0
  have hshift : ∀ t : ℝ,
      ∫ x : ℝ, ((omegaT 1 T : Set _).indicator F) (r2MeasEquiv (x, t)) =
        ∫ u : ℝ, H t u := fun t ↦ by
    change ∫ x : ℝ, ((omegaT 1 T : Set _).indicator F) (r2CLE (x, t)) = _
    rw [← integral_add_right_eq_self (fun x ↦ ((omegaT 1 T : Set _).indicator F) (r2CLE (x, t)))
      (a * t)]
    congr 1; ext u
    have hmem : r2CLE (u + a * t, t) ∈ (omegaT 1 T : Set _) ↔ t ∈ Ioo 0 T := by
      simp [mem_omegaT_iff, r2CLE_time]
    by_cases ht : t ∈ Ioo 0 T
    · rw [Set.indicator_of_mem (hmem.mpr ht)]
      simp only [H, ht, ↓reduceIte, F, r2CLE_zero, r2CLE_time, add_sub_cancel_right]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht)]; simp only [H, ht, ↓reduceIte]
  simp_rw [hshift]; obtain ⟨R, _, hR_bd⟩ := exists_box_bound_of_isCompact hg_supp.isCompact
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    let K_box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-(R + |a| * R)) (R + |a| * R)
    have hK_supp : Function.support (Function.uncurry H) ⊆ K_box := fun ⟨t, u⟩ hp ↦ by
      by_contra hnot; refine hp ?_
      have hnot' : R < |u + a * t| ∨ R < |t| := by
        by_contra hle; push Not at hle
        have htri : |u| ≤ |u + a * t| + |a| * |t| := by
          simpa [add_sub_cancel_right, abs_mul] using abs_sub (u + a * t) (a * t)
        exact hnot
          ⟨abs_le.mp hle.2, abs_le.mp (htri.trans (by nlinarith [abs_nonneg a, hle.1, hle.2]))⟩
      dsimp only [Function.uncurry_apply_pair, H]
      split_ifs <;> simp [(eq_zero_of_outside_box hR_bd Subset.rfl hnot').2]
    have hH_meas : Measurable (Function.uncurry H) :=
      Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ((hw_m.comp measurable_snd).mul
        (hcont_dv.comp (r2CLE.continuous.comp ((continuous_snd.add (continuous_const.mul
          continuous_fst)).prodMk continuous_fst))).measurable) measurable_const
    obtain ⟨C, hC⟩ := hcont_dv.bounded_above_of_compact_support hsupp_dv
    have hK_fin : (volume : Measure (ℝ × ℝ)) K_box < ⊤ :=
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have : IsFiniteMeasure (volume.restrict K_box) := ⟨by simpa using hK_fin⟩
    refine (integrableOn_iff_integrable_of_support_subset hK_supp).mp (Integrable.of_bound
      hH_meas.aestronglyMeasurable (max C 0) (Eventually.of_forall fun ⟨t, u⟩ ↦ ?_))
    dsimp only [Function.uncurry_apply_pair, H]; split_ifs
    · simpa [norm_mul] using mul_le_mul (hw_bd u) ((hC (r2CLE (u + a * t, t))).trans
        (le_max_left C 0)) (norm_nonneg _) (le_trans (norm_nonneg _) (hw_bd u))
    · simp
  rw [integral_integral_swap hH_int]
  have hinner : ∀ u : ℝ, ∫ t : ℝ, H t u = -(w u * g (r2CLE (u, 0))) := fun u ↦ by
    have hset_eq : ∫ t : ℝ, H t u =
        w u * ∫ t in (0 : ℝ)..T, fderiv ℝ g (r2CLE (u + a * t, t)) v := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo]
      congr 1; ext t; by_cases ht : t ∈ Ioo 0 T
      · simp only [H, Set.indicator_of_mem ht, ht, ↓reduceIte]
      · simp only [H, Set.indicator_of_notMem ht, ht, ↓reduceIte]
    have hc_line : Continuous fun t ↦ fderiv ℝ g (r2CLE (u + a * t, t)) v := hcont_dv.comp
      (r2CLE.continuous.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      simpa [v] using hasDerivAt_line hg_cd u 0 a 1 t) (hc_line.intervalIntegrable 0 T)
    rw [hset_eq, hftc, hg_T _ (by rw [r2CLE_time]), zero_sub, mul_neg]; simp
  simp_rw [hinner, integral_neg]; congr 1
  rw [← measurePreserving_r1MeasEquiv.integral_comp r1MeasEquiv.measurableEmbedding]
  congr 1; ext u; rw [r1MeasEquiv_apply, r2CLE_pack]; simp

/-- Exact weak-form integral identity on `Ω_T` for the half-space indicator `1_{H_a}`. -/
theorem halfSpace_weakForm_integral {T : ℝ} (hT : 0 < T) {a : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cd : ContDiff ℝ 1 g)
    (hg_supp : HasCompactSupport g) (hg_T : ∀ z, T ≤ spacetimeTime z → g z = 0) :
    ∫ z in (omegaT 1 T : Set _),
      (if a * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0) *
        (fderiv ℝ g z (EuclideanSpace.single (Fin.last 1) 1) +
          a * fderiv ℝ g z (EuclideanSpace.single (0 : Fin 1).castSucc 1)) =
      - ∫ x : EuclideanSpace ℝ (Fin 1),
        (if 0 ≤ x 0 then (1 : ℝ) else 0) * g (spacetimePack x 0) := by
  simpa [sub_nonneg] using halfSpace_weakForm_integral_gen hT a
    (w := fun u : ℝ ↦ if 0 ≤ u then (1 : ℝ) else 0)
    (Measurable.ite measurableSet_Ici measurable_const measurable_const)
    (fun _ ↦ by split_ifs <;> norm_num) hg_cd hg_supp hg_T

private lemma weakForm_const_scalar {T : ℝ} (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cd : ContDiff ℝ 1 g)
    (hg_supp : HasCompactSupport g) (hg_T : ∀ z, T ≤ spacetimeTime z → g z = 0) :
    (∫ z in (omegaT 1 T : Set _), 2 * (fderiv ℝ g z (EuclideanSpace.single (Fin.last 1) 1) +
        2 * fderiv ℝ g z (EuclideanSpace.single (0 : Fin 1).castSucc 1))) +
      ∫ x : EuclideanSpace ℝ (Fin 1), 2 * g (spacetimePack x 0) = 0 := by
  have h := halfSpace_weakForm_integral_gen hT 2 (w := fun _ ↦ 1) measurable_const
    (fun _ ↦ by norm_num) hg_cd hg_supp hg_T
  simp only [one_mul] at h; rw [integral_const_mul, integral_const_mul, h]; ring

private lemma testFun_comp_props {T : ℝ}
    {φ : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsAdmissibleTestFun 1 2 T φ) (i : Fin 2) :
    ContDiff ℝ 1 (fun z ↦ φ z i) ∧ HasCompactSupport (fun z ↦ φ z i) ∧
      (∀ z, T ≤ spacetimeTime z → φ z i = 0) ∧
      (∀ z v, fderiv ℝ φ z v i = fderiv ℝ (fun y ↦ φ y i) z v) :=
  ⟨((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hφ.1,
    hφ.2.1.comp_left (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) rfl,
    fun z hz ↦ by rw [hφ.2.2 z hz]; simp, fun z v ↦
      (congrArg (fun L ↦ L v) ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
        (hφ.1.differentiable one_ne_zero z).hasFDerivAt).fderiv).symm⟩

private lemma integrable_testFun_D {T : ℝ}
    {φ : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsAdmissibleTestFun 1 2 T φ) (i : Fin 2) (a : ℝ) :
    Integrable (fun z ↦ fderiv ℝ (fun y ↦ φ y i) z (EuclideanSpace.single (Fin.last 1) 1) +
      a * fderiv ℝ (fun y ↦ φ y i) z (EuclideanSpace.single (0 : Fin 1).castSucc 1)) volume :=
  have hp := testFun_comp_props hφ i
  (integrable_fderiv_apply hp.1 hp.2.1.isCompact Subset.rfl _).2.2.add
    ((integrable_fderiv_apply hp.1 hp.2.1.isCompact Subset.rfl _).2.2.const_mul a)

private lemma integral_counterConstU₀_dot {T : ℝ}
    {φ : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsAdmissibleTestFun 1 2 T φ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), ⟪counterConstU₀ x, φ (spacetimePack x 0)⟫_ℝ =
      ∑ i : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 1), 2 * φ (spacetimePack x 0) i := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪counterConstU₀ x, φ (spacetimePack x 0)⟫_ℝ =
      ∑ i : Fin 2, 2 * φ (spacetimePack x 0) i := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, counterConstU₀_apply,
      diagVec_apply, Fin.sum_univ_two]; ring
  have hint : ∀ i : Fin 2, Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * φ (spacetimePack x 0) i) volume := fun i ↦ by
    obtain ⟨hcd, hsupp, _⟩ := testFun_comp_props hφ i
    obtain ⟨R, _, hR⟩ := exists_box_bound_of_isCompact hsupp.isCompact
    refine (continuous_const.mul (hcd.continuous.comp ((spacetimeCLE 1).continuous.comp
      (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R) fun x hx ↦ ?_)
    by_contra hnx; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnx
    have heq : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hnot : spacetimePack x 0 ∉ tsupport (fun y ↦ φ y i) := fun hm ↦ by
      have hz := hR _ hm; change |(spacetimeSpace (spacetimePack x 0)) 0| ≤ R ∧ _ at hz
      rw [spacetimeSpace_pack] at hz; linarith
    exact hx <| by
      change 2 * φ (spacetimePack x 0) i = 0; rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  simp_rw [hpt, Fin.sum_univ_two]; exact integral_add (hint 0) (hint 1)

/-- Constant `U_visc(ε, x, t) ≡ (2, 2)ᵀ` solves `(3.1)-(3.2)` for all `ε, T : ℝ`. -/
theorem isViscousCauchySol_const_diagTwo (ε T : ℝ) :
    IsViscousCauchySol ε T (stateSpaceU (n := 2) (by norm_num) (1 / 2) counterexampleK)
      counterexampleV counterConstU₀ (fun _ _ ↦ diagVec 2) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ contDiff_const, fun _ ↦ continuousOn_const,
    fun _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ ↦ mem_stateSpaceU_counterexample_of_Icc (by simp; norm_num) (by simp; norm_num),
    fun _ _ _ ↦ by simp [coordPartial_apply, deriv_const]⟩

/-- `counterWeakSol₁ ≡ (2, 2)ᵀ` is a weak solution of `(1.1)-(1.2)` on `Ω_T`. -/
theorem isWeakSolution_counterWeakSol₁ {T : ℝ} (hT : 0 < T) :
    IsWeakSolution 1 2 T (stateSpaceU (n := 2) (by norm_num) (1 / 2) counterexampleK)
      counterexampleV counterConstU₀ counterWeakSol₁ := by
  refine ⟨⟨aestronglyMeasurable_const, ‖diagVec 2‖, Eventually.of_forall fun _ ↦ le_rfl⟩,
    Eventually.of_forall fun _ ↦
      mem_stateSpaceU_counterexample_of_Icc (by simp; norm_num) (by simp; norm_num),
    fun _ _ hUc _ ↦ memBV_const hUc 2, fun φ hφ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin (1 + 1)) := EuclideanSpace.single (0 : Fin 1).castSucc 1
  let e₁ : EuclideanSpace ℝ (Fin (1 + 1)) := EuclideanSpace.single (Fin.last 1) 1
  have hp := fun i ↦ testFun_comp_props hφ i
  have hint : ∀ i : Fin 2, IntegrableOn (fun z ↦ 2 * (fderiv ℝ (fun y ↦ φ y i) z e₁ +
      2 * fderiv ℝ (fun y ↦ φ y i) z e₀)) (omegaT 1 T : Set _) volume := fun i ↦
    ((integrable_testFun_D hφ i 2).const_mul 2).integrableOn
  have hpt : ∀ z ∈ (omegaT 1 T : Set _), ⟪counterWeakSol₁ z, fderiv ℝ φ z e₁⟫_ℝ +
      ∑ j : Fin 1, ⟪counterexampleV (counterWeakSol₁ z) • counterWeakSol₁ z,
        fderiv ℝ φ z (EuclideanSpace.single j.castSucc 1)⟫_ℝ =
      ∑ i : Fin 2, 2 * (fderiv ℝ (fun y ↦ φ y i) z e₁ +
        2 * fderiv ℝ (fun y ↦ φ y i) z e₀) := fun z _ ↦ by
    simp only [Fin.sum_univ_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      counterWeakSol₁_apply, diagVec_apply, counterexampleV_apply, PiLp.smul_apply, smul_eq_mul,
      (hp 0).2.2.2, (hp 1).2.2.2, Fin.sum_univ_two, e₀, e₁]; ring
  rw [setIntegral_congr_fun (omegaT 1 T).isOpen.measurableSet hpt, integral_counterConstU₀_dot hφ]
  simp_rw [Fin.sum_univ_two]; rw [integral_add (hint 0) (hint 1)]
  linarith [weakForm_const_scalar hT (hp 0).1 (hp 0).2.1 (hp 0).2.2.1,
    weakForm_const_scalar hT (hp 1).1 (hp 1).2.1 (hp 1).2.2.1]

/-- `counterWeakSol₂` is a second weak solution of `(1.1)-(1.2)` on `Ω_T`. -/
theorem isWeakSolution_counterWeakSol₂ {T : ℝ} (hT : 0 < T) :
    IsWeakSolution 1 2 T (stateSpaceU (n := 2) (by norm_num) (1 / 2) counterexampleK)
      counterexampleV counterConstU₀ counterWeakSol₂ := by
  have hmeas : Measurable counterWeakSol₂ :=
    have hm : ∀ a : ℝ, MeasurableSet { z : EuclideanSpace ℝ (Fin 2) | z 0 < a * spacetimeTime z } :=
      fun a ↦ measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
        (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 1)).continuous.measurable)
    Measurable.ite (hm 3) measurable_const (Measurable.ite (hm 4) measurable_const
      (Measurable.ite (hm 5) measurable_const measurable_const))
  have hIcc : ∀ z (i : Fin 2), counterWeakSol₂ z i ∈ Icc (1 : ℝ) 3 := fun z i ↦ by
    dsimp only [counterWeakSol₂]; split_ifs <;> simp <;> norm_num
  have hbd : ∀ z : EuclideanSpace ℝ (Fin 2), ‖counterWeakSol₂ z‖ ≤ 6 := fun z ↦ by
    have hsq : ‖counterWeakSol₂ z‖ ^ 2 ≤ 6 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      dsimp only [counterWeakSol₂]; split_ifs <;> simp <;> norm_num
    nlinarith [norm_nonneg (counterWeakSol₂ z)]
  refine ⟨⟨hmeas.aestronglyMeasurable, 6, Eventually.of_forall hbd⟩,
    Eventually.of_forall (fun z ↦ mem_stateSpaceU_counterexample_of_Icc (hIcc z 0) (hIcc z 1)),
    memBVLocVec_counterWeakSol₂, fun φ hφ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin (1 + 1)) := EuclideanSpace.single (0 : Fin 1).castSucc 1
  let e₁ : EuclideanSpace ℝ (Fin (1 + 1)) := EuclideanSpace.single (Fin.last 1) 1
  let ind : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) → ℝ :=
    fun a z ↦ if a * spacetimeTime z ≤ z 0 then (1 : ℝ) else 0
  let D : Fin 2 → ℝ → EuclideanSpace ℝ (Fin (1 + 1)) → ℝ :=
    fun i a z ↦ fderiv ℝ (fun y ↦ φ y i) z e₁ + a * fderiv ℝ (fun y ↦ φ y i) z e₀
  have hp := fun i ↦ testFun_comp_props hφ i
  have hint_half : ∀ i a, IntegrableOn (fun z ↦ ind a z * D i a z) (omegaT 1 T : Set _) volume :=
    fun i a ↦ (integrable_bounded_mul (integrable_testFun_D hφ i a) (measurable_halfSpace_ind a)
      fun _ ↦ by split_ifs <;> norm_num).integrableOn
  have hint_const : ∀ i, IntegrableOn (fun z ↦ 2 * D i 2 z) (omegaT 1 T : Set _) volume :=
    fun i ↦ ((integrable_testFun_D hφ i 2).const_mul 2).integrableOn
  let term : Fin 2 → EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := fun i z ↦
    2 * D i 2 z - ind 3 z * D i 3 z + 2 * (ind 4 z * D i 4 z) - ind 5 z * D i 5 z
  have hint_term : ∀ i : Fin 2, IntegrableOn (term i) (omegaT 1 T : Set _) volume := fun i ↦
    (((hint_const i).sub (hint_half i 3)).add ((hint_half i 4).const_mul 2)).sub (hint_half i 5)
  have hpt : ∀ z ∈ (omegaT 1 T : Set _), ⟪counterWeakSol₂ z, fderiv ℝ φ z e₁⟫_ℝ +
      ∑ j : Fin 1, ⟪counterexampleV (counterWeakSol₂ z) • counterWeakSol₂ z,
        fderiv ℝ φ z (EuclideanSpace.single j.castSucc 1)⟫_ℝ = ∑ i : Fin 2, term i z :=
    fun z hz ↦ by
      simp only [Fin.sum_univ_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        PiLp.smul_apply, smul_eq_mul, (hp 0).2.2.2, (hp 1).2.2.2, Fin.sum_univ_two]
      rw [counterWeakSol₂_sq_eq_halfSpace hz.1 0, counterWeakSol₂_sq_eq_halfSpace hz.1 1,
        counterWeakSol₂_eq_halfSpace hz.1 0, counterWeakSol₂_eq_halfSpace hz.1 1]
      dsimp only [term, D, ind, e₀, e₁]; ring
  rw [setIntegral_congr_fun (omegaT 1 T).isOpen.measurableSet hpt, integral_counterConstU₀_dot hφ]
  simp_rw [Fin.sum_univ_two]; rw [integral_add (hint_term 0) (hint_term 1)]
  have h_comp : ∀ i : Fin 2, (∫ z in (omegaT 1 T : Set _), term i z) +
      ∫ x : EuclideanSpace ℝ (Fin 1), 2 * φ (spacetimePack x 0) i = 0 := fun i ↦ by
    have h01 : IntegrableOn (fun z ↦ 2 * D i 2 z - ind 3 z * D i 3 z)
        (omegaT 1 T : Set _) volume := (hint_const i).sub (hint_half i 3)
    have h02 : IntegrableOn (fun z ↦ 2 * D i 2 z - ind 3 z * D i 3 z + 2 * (ind 4 z * D i 4 z))
        (omegaT 1 T : Set _) volume := h01.add ((hint_half i 4).const_mul 2)
    dsimp only [term]
    rw [integral_sub h02 (hint_half i 5), integral_add h01 ((hint_half i 4).const_mul 2),
      integral_sub (hint_const i) (hint_half i 3)]
    have hW := weakForm_const_scalar hT (hp i).1 (hp i).2.1 (hp i).2.2.1
    simp only [integral_const_mul, ind, D, e₀, e₁] at hW ⊢
    simp_rw [halfSpace_weakForm_integral hT (hp i).1 (hp i).2.1 (hp i).2.2.1]; linarith
  linarith [h_comp 0, h_comp 1]

/-- `counterWeakSol₂` and `counterWeakSol₁` differ on a nonempty open wedge in `Ω_T`. -/
theorem not_ae_eq_counterWeakSol₂_counterWeakSol₁ {T : ℝ} (hT : 0 < T) :
    ¬ (counterWeakSol₂ =ᵐ[volume.restrict (omegaT 1 T)] counterWeakSol₁) := by
  intro hae
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    { z | z ∈ omegaT 1 T ∧ 3 * spacetimeTime z < z 0 ∧ z 0 < 4 * spacetimeTime z }
  have hW_open : IsOpen W := (omegaT 1 T).isOpen.inter
    ((isOpen_lt (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 1)).continuous)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 1)).continuous)))
  let z₀ := spacetimePack (EuclideanSpace.single (0 : Fin 1) (7 / 2 * (T / 2))) (T / 2)
  have hz₀_mem : z₀ ∈ W := by
    have hz0 : z₀ 0 = 7 / 2 * (T / 2) := by
      change (spacetimeSpace z₀) 0 = _; rw [spacetimeSpace_pack]; simp
    have hzt : spacetimeTime z₀ = T / 2 := spacetimeTime_pack _ _
    exact ⟨by simp only [mem_omegaT_iff, hzt]; constructor <;> linarith, by linarith, by linarith⟩
  have hsub : W ⊆ { z | ¬ (z ∈ (omegaT 1 T : Set _) →
      counterWeakSol₂ z = counterWeakSol₁ z) } := fun z ⟨hzΩ, h3, h4⟩ hfun ↦ by
    have heq := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (hfun hzΩ)
    simp only [counterWeakSol₂, not_lt.mpr h3.le, h4, ite_false, ite_true,
      counterWeakSol₁_apply, diagVec_apply] at heq; norm_num at heq
  exact hW_open.measure_ne_zero volume ⟨z₀, hz₀_mem⟩ (measure_mono_null hsub
    (ae_iff.mp ((ae_restrict_iff' (omegaT 1 T).isOpen.measurableSet).mp hae)))

/-- **Case 2 Refutation of Theorem 4.3 (`main_theorem_1`, `main.tex:2043-2059`)**:
for `(n = 2, d = 1, k = 1, c = 1/2, V(U) = U 0)` and constant datum `counterConstU₀ ≡ (2, 2)ᵀ`
with `∫ ‖∇(V ∘ U₀)‖ = 0 ≤ 1`, `U_visc(ε) ≡ (2, 2)ᵀ` solves `IsViscousCauchySol` and converges
to `counterWeakSol₁`, while `counterWeakSol₂` is a second `IsWeakSolution` distinct a.e. -/
theorem theorem_4_3_nonuniqueness_counterexample {T : ℝ} (hT : 0 < T) :
    let S := stateSpaceU (n := 2) (by norm_num) (1 / 2) counterexampleK
    let U_visc : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ ↦ diagVec 2
    IsAdmissibleVelocity (n := 2) (by norm_num) 1 (1 / 2)
        counterexampleG counterexampleK counterexampleV ∧
      (∀ U : EuclideanSpace ℝ (Fin 2), (∀ i : Fin 2, U i ∈ Icc (1 : ℝ) 3) → U ∈ S) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ∀ i : Fin 2, counterConstU₀ x i ∈ Icc (1 : ℝ) 3) ∧
      MemLInftyOn volume univ counterConstU₀ ∧ MemBVLocVec volume ⊤ counterConstU₀ ∧
      ((∫ x : EuclideanSpace ℝ (Fin 1),
        ‖gradient (fun y ↦ counterexampleV (counterConstU₀ y)) x‖) = 0 ∧
        (∫ x : EuclideanSpace ℝ (Fin 1),
          ‖gradient (fun y ↦ counterexampleV (counterConstU₀ y)) x‖) ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → IsViscousCauchySol ε T S counterexampleV counterConstU₀ (U_visc ε)) ∧
      (∀ᵐ z ∂volume.restrict (omegaT 1 T),
        Tendsto (fun ε ↦ U_visc ε (spacetimeSpace z) (spacetimeTime z))
          (𝓝[>] 0) (𝓝 (counterWeakSol₁ z))) ∧
      IsWeakSolution 1 2 T S counterexampleV counterConstU₀ counterWeakSol₁ ∧
      IsWeakSolution 1 2 T S counterexampleV counterConstU₀ counterWeakSol₂ ∧
      ¬ (counterWeakSol₂ =ᵐ[volume.restrict (omegaT 1 T)] counterWeakSol₁) := by
  refine ⟨isAdmissibleVelocity_counterexample,
    fun U hU ↦ mem_stateSpaceU_counterexample_of_Icc (hU 0) (hU 1),
    fun _ _ ↦ by simp; norm_num,
    ⟨aestronglyMeasurable_const, ‖diagVec 2‖, Eventually.of_forall fun _ ↦ le_rfl⟩,
    fun _ _ hUc _ ↦ memBV_const hUc 2, ?_, fun ε _ ↦ isViscousCauchySol_const_diagTwo ε T,
    Eventually.of_forall fun _ ↦ tendsto_const_nhds,
    isWeakSolution_counterWeakSol₁ hT, isWeakSolution_counterWeakSol₂ hT,
    not_ae_eq_counterWeakSol₂_counterWeakSol₁ hT⟩
  simp

end Theorem43Refutation

end Papers.arxiv_2609_13989
