module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Edigarian, "A two-dimensional
   counterexample for Kobayashi completeness of balanced domains", arXiv:2609.07697,
   https://arxiv.org/abs/2609.07697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import PaperLib.Geometry.Complex.KobayashiMetric
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_07697.Potential

import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Homogeneous Lifting to `ℂ²` and Balanced Domain of Holomorphy

Formalizes Section 3 ("Homogeneous lifting to `\C^2`": Lemma `lem:h` and Proposition `prop:G`)
of Armen Edigarian's paper *A two-dimensional counterexample for Kobayashi completeness of balanced
domains* (`arXiv:2609.07697`), together with the `MetricSpace` and norm-topology `Homeomorph`
structures on `Complex.KobayashiDomain` for arbitrary bounded open balanced domains in complex
normed spaces.

## Main declarations

* `Papers.arxiv_2609_07697.h`, `Papers.arxiv_2609_07697.vTerm`,
  `Papers.arxiv_2609_07697.v`, `Papers.arxiv_2609_07697.G`: the homogeneous lifting `h : ℂ² → ℝ`
  of the one-variable potential `u`, the homogeneous series `v` and its summands `vTerm`, and the
  sublevel balanced domain `G = {Z ∈ ℂ² | h Z < 1}`.
* `Papers.arxiv_2609_07697.h_zero`, `Papers.arxiv_2609_07697.h_nonneg`,
  `Papers.arxiv_2609_07697.h_pos`, `Papers.arxiv_2609_07697.h_smul`,
  `Papers.arxiv_2609_07697.continuous_h`, `Papers.arxiv_2609_07697.v_eq_log_h`,
  `Papers.arxiv_2609_07697.h_eq_exp_v`, `Papers.arxiv_2609_07697.continuousOn_v`,
  `Papers.arxiv_2609_07697.isPlurisubharmonicOn_v`,
  `Papers.arxiv_2609_07697.isPlurisubharmonicOn_h`: nonnegativity, strict positivity away from
  `0`, complex homogeneity, global continuity, logarithmic potential representation on `ℂ² \ {0}`,
  and plurisubharmonicity of `v` and `h`.
* `Papers.arxiv_2609_07697.isOpen_G`, `Papers.arxiv_2609_07697.zero_mem_G`,
  `Papers.arxiv_2609_07697.balanced_G`, `Papers.arxiv_2609_07697.isConnected_G`,
  `Papers.arxiv_2609_07697.isBounded_G`, `Papers.arxiv_2609_07697.isPseudoconvex_G`,
  `Papers.arxiv_2609_07697.isDomainOfHolomorphy_G`,
  `Papers.arxiv_2609_07697.gauge_G_eq_h`, `Papers.arxiv_2609_07697.continuous_gauge_G`:
  `G` is a bounded connected balanced pseudoconvex domain of holomorphy with continuous Minkowski
  function `gauge G = h`.
* `Papers.arxiv_2609_07697.nonempty_kobayashiChain_of_balanced`,
  `Papers.arxiv_2609_07697.kobayashiDomainMetricSpaceOfBalanced`,
  `Papers.arxiv_2609_07697.kobayashiDomainMetricSpaceOfBalanced_dist_eq`,
  `Papers.arxiv_2609_07697.kobayashiDomainHomeomorphSubtypeOfBalanced`: Kobayashi metric space
  structure and homeomorphism with the ambient subspace topology for bounded open balanced sets.

## Source correspondence

In `main-50_keywords_address.tex`, Section 3:

* `\label{eq:h}`: `h`, `h_zero`, `h_nonneg`, `h_pos`, `h_smul`.
* `\label{lem:h}`, `\label{eq:v}`: `vTerm`, `v`, `continuous_h`, `v_eq_log_h`, `h_eq_exp_v`,
  `continuousOn_v`, `isPlurisubharmonicOn_v`, `isPlurisubharmonicOn_h`.
* `\label{prop:G}`, `\label{eq:G}`: `G`, `isOpen_G`, `zero_mem_G`, `balanced_G`, `isConnected_G`,
  `isBounded_G`, `isPseudoconvex_G`, `isDomainOfHolomorphy_G`, `gauge_G_eq_h`,
  `continuous_gauge_G`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2609_07697

private lemma seqA_eq (j : ℕ) : seqA j = (4 : ℝ)⁻¹ ^ (j + 1) := rfl
private lemma seqM_eq (j : ℕ) : seqM j = (16 : ℝ)⁻¹ ^ (j + 1) := rfl
private lemma psi_eq (j : ℕ) (ζ : ℂ) :
    psi j ζ =
      (seqM j / 2) *
        Real.log ((‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2)) := rfl
private lemma u_eq (ζ : ℂ) :
    u ζ = (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖ ^ 2) + ∑' j : ℕ, psi j ζ := rfl

/-! ### Homogeneous lifting definitions and basic scaling identities -/

section HomogeneousDefinitions

/-- Homogeneous lifting `h : (Fin 2 → ℂ) → ℝ` of the one-variable potential `u`. -/
noncomputable def h (Z : Fin 2 → ℂ) : ℝ :=
  if Z 1 = 0 then Real.exp growthConst * ‖Z 0‖ else ‖Z 1‖ * Real.exp (u (Z 0 / Z 1))

theorem h_def (Z : Fin 2 → ℂ) :
    h Z = if Z 1 = 0 then Real.exp growthConst * ‖Z 0‖ else ‖Z 1‖ * Real.exp (u (Z 0 / Z 1)) :=
  rfl

/-- The `(j + 1)`-th summand in the homogeneous potential representation `v` on `ℂ² \ {0}`. -/
noncomputable def vTerm (j : ℕ) (Z : Fin 2 → ℂ) : ℝ :=
  (seqM j / 2) *
    Real.log ((‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) / (1 + seqTau j ^ 2))

theorem vTerm_def (j : ℕ) (Z : Fin 2 → ℂ) :
    vTerm j Z =
      (seqM j / 2) *
        Real.log
          ((‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) / (1 + seqTau j ^ 2)) :=
  rfl

/-- Homogeneous potential `v = log h` on `ℂ² \ {0}`. -/
noncomputable def v (Z : Fin 2 → ℂ) : ℝ :=
  (7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2) + ∑' j : ℕ, vTerm j Z

theorem v_def (Z : Fin 2 → ℂ) :
    v Z = (7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2) + ∑' j : ℕ, vTerm j Z :=
  rfl

/-- The balanced domain `G = {Z ∈ ℂ² | h Z < 1}`. -/
def G : Set (Fin 2 → ℂ) := {Z : Fin 2 → ℂ | h Z < 1}

theorem G_def : G = {Z : Fin 2 → ℂ | h Z < 1} := rfl

@[simp, grind =]
theorem mem_G_iff {Z : Fin 2 → ℂ} : Z ∈ G ↔ h Z < 1 := Iff.rfl

@[simp]
theorem h_zero : h 0 = 0 := by
  simp [h]

theorem h_nonneg (Z : Fin 2 → ℂ) : 0 ≤ h Z := by
  rw [h_def]
  split_ifs <;> positivity

theorem h_pos {Z : Fin 2 → ℂ} (hZ : Z ≠ 0) : 0 < h Z := by
  rw [h_def]
  split_ifs with h1
  · have h0 : Z 0 ≠ 0 := by
      intro h0
      apply hZ
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hnorm0 : 0 < ‖Z 0‖ := norm_pos_iff.mpr h0
    positivity
  · have hnorm1 : 0 < ‖Z 1‖ := norm_pos_iff.mpr h1
    positivity

theorem h_smul (c : ℂ) (Z : Fin 2 → ℂ) : h (c • Z) = ‖c‖ * h Z := by
  by_cases hc : c = 0
  · subst hc
    simp [h_zero]
  · have h1_iff : (c • Z) 1 = 0 ↔ Z 1 = 0 := by
      simp [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc]
    rw [h_def]
    split_ifs with hcz
    · have hz : Z 1 = 0 := h1_iff.mp hcz
      rw [h_def]
      split_ifs
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      ring
    · have hz : Z 1 ≠ 0 := mt h1_iff.mpr hcz
      rw [h_def]
      split_ifs
      · exact False.elim (hz ‹_›)
      · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_div_mul_left _ _ hc]
        ring

theorem h_real_smul (t : ℝ) (Z : Fin 2 → ℂ) : h (t • Z) = |t| * h Z := by
  have hsmul : t • Z = (t : ℂ) • Z := by
    ext i
    simp [Complex.real_smul]
  rw [hsmul, h_smul, Complex.norm_real, Real.norm_eq_abs]

@[simp]
theorem h_apply_one (ζ : ℂ) : h ![ζ, 1] = Real.exp (u ζ) := by
  rw [h_def]
  simp

@[simp]
theorem mem_G_apply_one_iff (ζ : ℂ) : ![ζ, 1] ∈ G ↔ u ζ < 0 := by
  rw [mem_G_iff, h_apply_one, Real.exp_lt_one_iff]

end HomogeneousDefinitions

/-! ### Continuity and plurisubharmonicity of `h` and `v` (Lemma 3.1) -/

section ContinuityAndPsh

private lemma norm_coord_le_pi (Z : Fin 2 → ℂ) (i : Fin 2) : ‖Z i‖ ≤ ‖Z‖ :=
  norm_le_pi_norm Z i

private lemma nat_add_one_le_two_pow (j : ℕ) : (j + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
  have hnat : j + 1 ≤ 2 ^ (j + 1) := by
    induction j with
    | zero => norm_num
    | succ n ih =>
      have h2 : 2 * (n + 1) ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
      have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
      omega
  exact_mod_cast hnat

private lemma exists_h_le_mul_norm : ∃ C : ℝ, 0 < C ∧ ∀ Z : Fin 2 → ℂ, h Z ≤ C * ‖Z‖ := by
  have hbound_inf :
      ∀ᶠ ζ : ℂ in Bornology.cobounded ℂ, u ζ - Real.log ‖ζ‖ ≤ growthConst + 1 :=
    tendsto_u_sub_log_norm.eventually (ge_mem_nhds (lt_add_one growthConst))
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hbound_inf
  let R₁ : ℝ := max R 1
  let C : ℝ := max (Real.exp (growthConst + 1)) (Real.exp ((4 / 5 : ℝ) * R₁))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C, hC_pos, fun Z ↦ ?_⟩
  rw [h_def]
  split_ifs with h1
  · have hexp_le : Real.exp growthConst ≤ C :=
      (Real.exp_le_exp.mpr (by linarith)).trans (le_max_left _ _)
    calc
      Real.exp growthConst * ‖Z 0‖ ≤ C * ‖Z 0‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ ≤ C * ‖Z‖ := mul_le_mul_of_nonneg_left (norm_coord_le_pi Z 0) hC_pos.le
  · have h1_pos : 0 < ‖Z 1‖ := norm_pos_iff.mpr h1
    let ζ : ℂ := Z 0 / Z 1
    by_cases hζ_le : ‖ζ‖ ≤ 1
    · have hu_le : u ζ ≤ (4 / 5 : ℝ) * R₁ := by
        calc
          u ζ ≤ (4 / 5 : ℝ) * ‖ζ‖ := u_le ζ
          _ ≤ (4 / 5 : ℝ) * 1 := mul_le_mul_of_nonneg_left hζ_le (by norm_num)
          _ ≤ (4 / 5 : ℝ) * R₁ := mul_le_mul_of_nonneg_left (le_max_right R 1) (by norm_num)
      have hexp_le : Real.exp (u ζ) ≤ C :=
        (Real.exp_le_exp.mpr hu_le).trans (le_max_right _ _)
      calc
        ‖Z 1‖ * Real.exp (u ζ) ≤ ‖Z 1‖ * C := mul_le_mul_of_nonneg_left hexp_le h1_pos.le
        _ = C * ‖Z 1‖ := mul_comm _ _
        _ ≤ C * ‖Z‖ := mul_le_mul_of_nonneg_left (norm_coord_le_pi Z 1) hC_pos.le
    · rw [not_le] at hζ_le
      have hζ_pos : 0 < ‖ζ‖ := lt_trans zero_lt_one hζ_le
      have hprod_norm : ‖Z 1‖ * ‖ζ‖ = ‖Z 0‖ := by
        simp only [ζ, norm_div]
        exact mul_div_cancel₀ _ h1_pos.ne'
      by_cases hζ_R : ‖ζ‖ ≤ R₁
      · have hu_le : u ζ ≤ (4 / 5 : ℝ) * R₁ := by
          calc
            u ζ ≤ (4 / 5 : ℝ) * ‖ζ‖ := u_le ζ
            _ ≤ (4 / 5 : ℝ) * R₁ := mul_le_mul_of_nonneg_left hζ_R (by norm_num)
        have hexp_le : Real.exp (u ζ) ≤ C * ‖ζ‖ := by
          calc
            Real.exp (u ζ) ≤ Real.exp ((4 / 5 : ℝ) * R₁) := Real.exp_le_exp.mpr hu_le
            _ ≤ C := le_max_right _ _
            _ = C * 1 := (mul_one C).symm
            _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_left hζ_le.le hC_pos.le
        calc
          ‖Z 1‖ * Real.exp (u ζ) ≤ ‖Z 1‖ * (C * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left hexp_le h1_pos.le
          _ = C * (‖Z 1‖ * ‖ζ‖) := by ring
          _ = C * ‖Z 0‖ := by rw [hprod_norm]
          _ ≤ C * ‖Z‖ := mul_le_mul_of_nonneg_left (norm_coord_le_pi Z 0) hC_pos.le
      · rw [not_le] at hζ_R
        have hR_le : R ≤ ‖ζ‖ := (le_max_left R 1).trans hζ_R.le
        have hu_sub : u ζ ≤ growthConst + 1 + Real.log ‖ζ‖ := by
          linarith [hR hR_le]
        have hexp_le : Real.exp (u ζ) ≤ C * ‖ζ‖ := by
          calc
            Real.exp (u ζ) ≤ Real.exp (growthConst + 1 + Real.log ‖ζ‖) :=
              Real.exp_le_exp.mpr hu_sub
            _ = Real.exp (growthConst + 1) * Real.exp (Real.log ‖ζ‖) := Real.exp_add _ _
            _ = Real.exp (growthConst + 1) * ‖ζ‖ := by rw [Real.exp_log hζ_pos]
            _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hζ_pos.le
        calc
          ‖Z 1‖ * Real.exp (u ζ) ≤ ‖Z 1‖ * (C * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left hexp_le h1_pos.le
          _ = C * (‖Z 1‖ * ‖ζ‖) := by ring
          _ = C * ‖Z 0‖ := by rw [hprod_norm]
          _ ≤ C * ‖Z‖ := mul_le_mul_of_nonneg_left (norm_coord_le_pi Z 0) hC_pos.le

private lemma continuousAt_h_of_snd_ne_zero {Z : Fin 2 → ℂ} (h1 : Z 1 ≠ 0) :
    ContinuousAt h Z := by
  let g : (Fin 2 → ℂ) → ℝ := fun W ↦ ‖W 1‖ * Real.exp (u (W 0 / W 1))
  have hg_cont : ContinuousAt g Z := by
    have h0 : ContinuousAt (fun W : Fin 2 → ℂ ↦ W 0) Z := (continuous_apply 0).continuousAt
    have h1_cont : ContinuousAt (fun W : Fin 2 → ℂ ↦ W 1) Z := (continuous_apply 1).continuousAt
    have hdiv : ContinuousAt (fun W : Fin 2 → ℂ ↦ W 0 / W 1) Z := h0.div h1_cont h1
    have hu : ContinuousAt (fun W : Fin 2 → ℂ ↦ Real.exp (u (W 0 / W 1))) Z :=
      Real.continuous_exp.continuousAt.comp (continuous_u.continuousAt.comp hdiv)
    exact h1_cont.norm.mul hu
  have hev : h =ᶠ[𝓝 Z] g := by
    have hopen : IsOpen {W : Fin 2 → ℂ | W 1 ≠ 0} := isOpen_ne.preimage (continuous_apply 1)
    filter_upwards [hopen.mem_nhds h1] with W (hW : W 1 ≠ 0)
    simp [h_def, g, hW]
  exact hg_cont.congr_of_eventuallyEq hev

private lemma continuousAt_h_of_fst_ne_zero_snd_eq_zero {Z : Fin 2 → ℂ}
    (h0 : Z 0 ≠ 0) (h1 : Z 1 = 0) : ContinuousAt h Z := by
  let φ : (Fin 2 → ℂ) → ℝ := fun W ↦
    if W 1 = 0 then Real.exp growthConst else Real.exp (u (W 0 / W 1) - Real.log ‖W 0 / W 1‖)
  have hφ_tend : Tendsto φ (𝓝 Z) (𝓝 (Real.exp growthConst)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp_tend : Tendsto (fun ζ : ℂ ↦ Real.exp (u ζ - Real.log ‖ζ‖))
        (Bornology.cobounded ℂ) (𝓝 (Real.exp growthConst)) :=
      Real.continuous_exp.continuousAt.tendsto.comp tendsto_u_sub_log_norm
    have hev_cob : ∀ᶠ ζ : ℂ in Bornology.cobounded ℂ,
        dist (Real.exp (u ζ - Real.log ‖ζ‖)) (Real.exp growthConst) < ε :=
      hexp_tend (Metric.ball_mem_nhds (Real.exp growthConst) hε)
    obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hev_cob
    let R₁ : ℝ := max R 1
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have h0_pos : 0 < ‖Z 0‖ := norm_pos_iff.mpr h0
    let δ₀ : ℝ := ‖Z 0‖ / 2
    have hδ₀_pos : 0 < δ₀ := half_pos h0_pos
    have hev0 : ∀ᶠ W : Fin 2 → ℂ in 𝓝 Z, δ₀ ≤ ‖W 0‖ :=
      ((continuous_apply 0).norm.continuousAt (x := Z)).tendsto
        (Ici_mem_nhds (by dsimp [δ₀]; linarith))
    have hev1 : ∀ᶠ W : Fin 2 → ℂ in 𝓝 Z, ‖W 1‖ ≤ δ₀ / R₁ := by
      have hlim : Tendsto (fun W : Fin 2 → ℂ ↦ ‖W 1‖) (𝓝 Z) (𝓝 ‖Z 1‖) :=
        ((continuous_apply 1).norm.continuousAt (x := Z)).tendsto
      rw [h1, norm_zero] at hlim
      exact hlim (Iic_mem_nhds (div_pos hδ₀_pos hR₁_pos))
    filter_upwards [hev0, hev1] with W hW0 hW1
    dsimp only [φ]
    split_ifs with hW1_zero
    · simpa using hε
    · have hW1_pos : 0 < ‖W 1‖ := norm_pos_iff.mpr hW1_zero
      have hR_le : R ≤ ‖W 0 / W 1‖ := by
        rw [norm_div, le_div_iff₀ hW1_pos]
        calc
          R * ‖W 1‖ ≤ R₁ * ‖W 1‖ := mul_le_mul_of_nonneg_right (le_max_left R 1) hW1_pos.le
          _ ≤ R₁ * (δ₀ / R₁) := mul_le_mul_of_nonneg_left hW1 hR₁_pos.le
          _ = δ₀ := mul_div_cancel₀ _ hR₁_pos.ne'
          _ ≤ ‖W 0‖ := hW0
      exact hR hR_le
  have hmul_tend : Tendsto (fun W : Fin 2 → ℂ ↦ ‖W 0‖ * φ W) (𝓝 Z)
      (𝓝 (‖Z 0‖ * Real.exp growthConst)) :=
    (continuous_apply 0).norm.continuousAt.tendsto.mul hφ_tend
  have hev_eq : h =ᶠ[𝓝 Z] fun W : Fin 2 → ℂ ↦ ‖W 0‖ * φ W := by
    have hopen : IsOpen {W : Fin 2 → ℂ | W 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
    filter_upwards [hopen.mem_nhds h0] with W (hW0 : W 0 ≠ 0)
    rw [h_def]
    dsimp only [φ]
    split_ifs with hW1
    · ring
    · have hW0_pos : 0 < ‖W 0‖ := norm_pos_iff.mpr hW0
      have hW1_pos : 0 < ‖W 1‖ := norm_pos_iff.mpr hW1
      have hζ_pos : 0 < ‖W 0 / W 1‖ := norm_pos_iff.mpr (div_ne_zero hW0 hW1)
      rw [Real.exp_sub, Real.exp_log hζ_pos, norm_div]
      field_simp [hW0_pos.ne', hW1_pos.ne']
  rw [ContinuousAt, h_def]
  split_ifs
  rw [mul_comm (Real.exp growthConst) ‖Z 0‖]
  exact hmul_tend.congr' hev_eq.symm

theorem continuous_h : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro Z
  by_cases h1 : Z 1 = 0
  · by_cases h0 : Z 0 = 0
    · have hZ0 : Z = 0 := by
        ext i
        fin_cases i
        · exact h0
        · exact h1
      subst hZ0
      rw [ContinuousAt, h_zero]
      obtain ⟨C, _, hC⟩ := exists_h_le_mul_norm
      refine squeeze_zero h_nonneg hC ?_
      have hlim : Tendsto (fun W : Fin 2 → ℂ ↦ C * ‖W‖) (𝓝 0) (𝓝 (C * ‖(0 : Fin 2 → ℂ)‖)) :=
        tendsto_const_nhds.mul (continuous_norm.continuousAt (x := (0 : Fin 2 → ℂ))).tendsto
      simpa using hlim
    · exact continuousAt_h_of_fst_ne_zero_snd_eq_zero h0 h1
  · exact continuousAt_h_of_snd_ne_zero h1

private theorem summable_growthConst_term :
    Summable fun j : ℕ ↦
      -seqM j * Real.log (seqA j) - (seqM j / 2) * Real.log (1 + seqTau j ^ 2) := by
  let B : ℕ → ℝ := fun j ↦ Real.log 4 * (8 : ℝ)⁻¹ ^ (j + 1) + (Real.log 2 / 2) * seqM j
  have hB_sum : Summable B := by
    have h8 : Summable fun j : ℕ ↦ (8 : ℝ)⁻¹ * (8 : ℝ)⁻¹ ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h8' : Summable fun j : ℕ ↦ (8 : ℝ)⁻¹ ^ (j + 1) :=
      h8.congr fun j ↦ (pow_succ' _ j).symm
    exact (h8'.mul_left (Real.log 4)).add (summable_seqM.mul_left (Real.log 2 / 2))
  refine hB_sum.of_norm_bounded fun j ↦ ?_
  have hj_pow : (j + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := nat_add_one_le_two_pow j
  have hM : 0 < seqM j := seqM_pos j
  have htau : 0 < seqTau j := seqTau_pos j
  have h1 : -seqM j * Real.log (seqA j) =
      (j + 1 : ℝ) * Real.log 4 * (16 : ℝ)⁻¹ ^ (j + 1) := by
    rw [seqM_eq, seqA_eq, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpart1_nonneg : 0 ≤ -seqM j * Real.log (seqA j) := by
    rw [h1]
    positivity
  have hpart1_le : -seqM j * Real.log (seqA j) ≤ Real.log 4 * (8 : ℝ)⁻¹ ^ (j + 1) := by
    rw [h1]
    calc
      (j + 1 : ℝ) * Real.log 4 * (16 : ℝ)⁻¹ ^ (j + 1)
        ≤ (2 : ℝ) ^ (j + 1) * Real.log 4 * (16 : ℝ)⁻¹ ^ (j + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_pow hlog4_pos) (by positivity)
      _ = Real.log 4 * ((2 : ℝ) * (16 : ℝ)⁻¹) ^ (j + 1) := by
          rw [mul_pow]
          ring
      _ = Real.log 4 * (8 : ℝ)⁻¹ ^ (j + 1) := by norm_num
  have htau2 : 1 + seqTau j ^ 2 ≤ 2 := by nlinarith [seqTau_lt_one j]
  have hlog_tau_nn : 0 ≤ Real.log (1 + seqTau j ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg (seqTau j)])
  have hlog_tau_le : Real.log (1 + seqTau j ^ 2) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) htau2
  have hpart2_nn : 0 ≤ (seqM j / 2) * Real.log (1 + seqTau j ^ 2) := by positivity
  have hpart2_le : (seqM j / 2) * Real.log (1 + seqTau j ^ 2) ≤ (Real.log 2 / 2) * seqM j := by
    nlinarith
  rw [Real.norm_eq_abs, abs_le]
  dsimp [B]
  constructor <;> linarith

theorem v_eq_log_h {Z : Fin 2 → ℂ} (hZ : Z ≠ 0) : v Z = Real.log (h Z) := by
  by_cases h1 : Z 1 = 0
  · have h0 : Z 0 ≠ 0 := by
      intro h0
      apply hZ
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have h0_pos : 0 < ‖Z 0‖ := norm_pos_iff.mpr h0
    have hvTerm_eq : ∀ j : ℕ, vTerm j Z =
        seqM j * Real.log ‖Z 0‖ +
          (-seqM j * Real.log (seqA j) - (seqM j / 2) * Real.log (1 + seqTau j ^ 2)) := by
      intro j
      have hA : 0 < seqA j := seqA_pos j
      have htau : 0 < seqTau j := seqTau_pos j
      have harg : (‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) / (1 + seqTau j ^ 2) =
          ‖Z 0‖ ^ 2 / (seqA j ^ 2 * (1 + seqTau j ^ 2)) := by
        rw [h1, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_div,
          Complex.norm_of_nonneg hA.le, div_pow]
        field_simp [hA.ne']
      rw [vTerm_def, harg, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hs1 : Summable fun j : ℕ ↦ seqM j * Real.log ‖Z 0‖ := summable_seqM.mul_right _
    have htsum_v : (∑' j : ℕ, vTerm j Z) = (1 / 15 : ℝ) * Real.log ‖Z 0‖ + growthConst := by
      simp_rw [hvTerm_eq]
      rw [hs1.tsum_add summable_growthConst_term, tsum_mul_right, tsum_seqM]
      rfl
    have hlead : (7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2) =
        (14 / 15 : ℝ) * Real.log ‖Z 0‖ := by
      rw [h1, norm_zero, zero_pow two_ne_zero, add_zero, Real.log_pow]
      push_cast
      ring
    rw [v_def, hlead, htsum_v, h_def]
    split_ifs
    rw [Real.log_mul (Real.exp_pos growthConst).ne' h0_pos.ne', Real.log_exp]
    ring
  · have h1_pos : 0 < ‖Z 1‖ := norm_pos_iff.mpr h1
    let ζ : ℂ := Z 0 / Z 1
    have hvTerm_eq : ∀ j : ℕ, vTerm j Z = seqM j * Real.log ‖Z 1‖ + psi j ζ := by
      intro j
      have hA : 0 < seqA j := seqA_pos j
      have htau : 0 < seqTau j := seqTau_pos j
      have hA_ne : (seqA j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
      have hfac : Z 0 / (seqA j : ℂ) - Z 1 = Z 1 * (ζ / (seqA j : ℂ) - 1) := by
        dsimp [ζ]
        field_simp [h1, hA_ne]
      have harg : (‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) / (1 + seqTau j ^ 2) =
          ‖Z 1‖ ^ 2 * ((‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2)) := by
        rw [hfac, norm_mul, mul_pow]
        ring
      rw [vTerm_def, harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      rw [psi_eq, mul_add, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
    have hs1 : Summable fun j : ℕ ↦ seqM j * Real.log ‖Z 1‖ := summable_seqM.mul_right _
    have htsum_v : (∑' j : ℕ, vTerm j Z) =
        (1 / 15 : ℝ) * Real.log ‖Z 1‖ + ∑' j : ℕ, psi j ζ := by
      simp_rw [hvTerm_eq]
      rw [hs1.tsum_add (summable_psi ζ), tsum_mul_right, tsum_seqM]
    have hlead : (7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2) =
        (14 / 15 : ℝ) * Real.log ‖Z 1‖ + (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖ ^ 2) := by
      have hprod : ‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2 = ‖Z 1‖ ^ 2 * (1 + ‖ζ‖ ^ 2) := by
        dsimp [ζ]
        rw [norm_div, div_pow]
        field_simp [h1_pos.ne']
        ring
      rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rw [v_def, hlead, htsum_v, h_def]
    split_ifs
    rw [Real.log_mul h1_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [ζ]
    rw [u_eq]
    ring

theorem h_eq_exp_v {Z : Fin 2 → ℂ} (hZ : Z ≠ 0) : h Z = Real.exp (v Z) := by
  rw [v_eq_log_h hZ, Real.exp_log (h_pos hZ)]

private noncomputable def vPartial (n : ℕ) (Z : Fin 2 → ℂ) : ℝ :=
  (7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2) + ∑ j ∈ Finset.range n, vTerm j Z

private lemma continuousOn_and_isPlurisubharmonicOn_vTerm (j : ℕ) :
    ContinuousOn (vTerm j) ({(0 : Fin 2 → ℂ)}ᶜ) ∧
      Complex.IsPlurisubharmonicOn (fun Z : Fin 2 → ℂ ↦ (vTerm j Z : EReal))
        ({(0 : Fin 2 → ℂ)}ᶜ) := by
  have hA : 0 < seqA j := seqA_pos j
  have htau : 0 < seqTau j := seqTau_pos j
  have hM : 0 < seqM j := seqM_pos j
  let L₁ : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ((seqA j : ℂ)⁻¹) • ContinuousLinearMap.proj 0 - ContinuousLinearMap.proj 1
  let L₂ : (Fin 2 → ℂ) →L[ℂ] ℂ := (seqTau j : ℂ) • ContinuousLinearMap.proj 1
  obtain ⟨hcont_log, hpsh_log⟩ := isPlurisubharmonicOn_log_norm_sq_add_norm_sq L₁ L₂
  have hsub : ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) ⊆
      {Z : Fin 2 → ℂ | L₁ Z ≠ 0 ∨ L₂ Z ≠ 0} := by
    intro Z hZ
    by_contra hnot
    rw [mem_ofPred_eq, not_or, not_ne_iff, not_ne_iff] at hnot
    have hL₂ : L₂ Z = 0 := hnot.2
    have h1 : Z 1 = 0 := by
      simp only [L₂, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, mul_eq_zero, Complex.ofReal_eq_zero] at hL₂
      exact hL₂.resolve_left htau.ne'
    have hL₁ : L₁ Z = 0 := hnot.1
    have h0 : Z 0 = 0 := by
      simp only [L₁, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, h1, sub_zero, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero] at hL₁
      exact hL₁.resolve_left hA.ne'
    apply hZ
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have heq : ∀ Z ∈ ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)), vTerm j Z =
      -(seqM j / 2) * Real.log (1 + seqTau j ^ 2) +
        (seqM j / 2) * Real.log (‖L₁ Z‖ ^ 2 + ‖L₂ Z‖ ^ 2) := by
    intro Z hZ
    have hL₁Z : L₁ Z = Z 0 / (seqA j : ℂ) - Z 1 := by
      simp [L₁, div_eq_inv_mul]
    have hL₂Z : ‖L₂ Z‖ ^ 2 = seqTau j ^ 2 * ‖Z 1‖ ^ 2 := by
      simp [L₂, Real.norm_of_nonneg htau.le, mul_pow]
    have hden_pos : 0 < 1 + seqTau j ^ 2 := by positivity
    have hnum_pos : 0 < ‖L₁ Z‖ ^ 2 + ‖L₂ Z‖ ^ 2 := by
      rcases hsub hZ with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h1)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h2))
    have harg_pos : 0 < ‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2 := by
      rw [← hL₁Z, ← hL₂Z]
      exact hnum_pos
    rw [vTerm_def, Real.log_div harg_pos.ne' hden_pos.ne', ← hL₁Z, hL₂Z]
    ring
  refine ⟨?_, ?_⟩
  · have hcont' : ContinuousOn
        (fun Z : Fin 2 → ℂ ↦ -(seqM j / 2) * Real.log (1 + seqTau j ^ 2) +
          (seqM j / 2) * Real.log (‖L₁ Z‖ ^ 2 + ‖L₂ Z‖ ^ 2))
        ({(0 : Fin 2 → ℂ)}ᶜ) :=
      continuousOn_const.add (continuousOn_const.mul (hcont_log.mono hsub))
    exact ContinuousOn.congr hcont' heq
  · have hpsh_term : Complex.IsPlurisubharmonicOn
        (fun Z : Fin 2 → ℂ ↦ (((seqM j / 2) * Real.log (‖L₁ Z‖ ^ 2 + ‖L₂ Z‖ ^ 2) : ℝ) : EReal))
        ({(0 : Fin 2 → ℂ)}ᶜ) := by
      have h := (hpsh_log.mono hsub).const_mul (by positivity : 0 ≤ seqM j / 2)
      refine h.congr fun Z _ ↦ ?_
      simp [← EReal.coe_mul]
    have hpsh_sum :=
      (Complex.isPlurisubharmonicOn_coe_const
        (-(seqM j / 2) * Real.log (1 + seqTau j ^ 2)) ({(0 : Fin 2 → ℂ)}ᶜ)).add hpsh_term
    refine hpsh_sum.congr fun Z hZ ↦ ?_
    simp only [Pi.add_apply, ← EReal.coe_add, ← heq Z hZ]

private lemma tendstoLocallyUniformlyOn_vPartial :
    TendstoLocallyUniformlyOn vPartial v Filter.atTop ({(0 : Fin 2 → ℂ)}ᶜ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε Z₀ (hZ₀ : Z₀ ≠ 0)
  have hZ₀_pos : 0 < ‖Z₀‖ := norm_pos_iff.mpr hZ₀
  let r : ℝ := ‖Z₀‖ / 2
  have hr_pos : 0 < r := half_pos hZ₀_pos
  have hball_sub : ball Z₀ r ⊆ ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) := by
    intro Z hZ (hZ_zero : Z = 0)
    rw [mem_ball, dist_eq_norm, hZ_zero, zero_sub, norm_neg] at hZ
    dsimp [r] at hZ
    linarith
  refine ⟨ball Z₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds Z₀ hr_pos), ?_⟩
  let M₀ : ℝ := (3 / 2 : ℝ) * ‖Z₀‖
  let C₁ : ℝ := Real.log (5 * (M₀ + 1) ^ 2 + 1)
  let C₂ : ℝ := Real.log 2 + 2 * |Real.log r| + |Real.log (r ^ 2 / 2)|
  let B : ℕ → ℝ := fun j ↦
    (seqM j / 2) * C₁ + (Real.log 16 / 2) * (8 : ℝ)⁻¹ ^ (j + 1) +
      seqD j + (seqM j / 2) * C₂
  have hB_sum : Summable B := by
    have h8 : Summable fun j : ℕ ↦ (8 : ℝ)⁻¹ * (8 : ℝ)⁻¹ ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h8' : Summable fun j : ℕ ↦ (8 : ℝ)⁻¹ ^ (j + 1) :=
      h8.congr fun j ↦ (pow_succ' _ j).symm
    have h1 : Summable fun j : ℕ ↦ (seqM j / 2) * C₁ :=
      (summable_seqM.mul_right (C₁ / 2)).congr fun j ↦ by ring
    have h2 : Summable fun j : ℕ ↦ (Real.log 16 / 2) * (8 : ℝ)⁻¹ ^ (j + 1) :=
      h8'.mul_left (Real.log 16 / 2)
    have h4 : Summable fun j : ℕ ↦ (seqM j / 2) * C₂ :=
      (summable_seqM.mul_right (C₂ / 2)).congr fun j ↦ by ring
    exact ((h1.add h2).add summable_seqD).add h4
  have hbound : ∀ (j : ℕ) (Z : Fin 2 → ℂ), Z ∈ ball Z₀ r → ‖vTerm j Z‖ ≤ B j := by
    intro j Z hZ
    have hA : 0 < seqA j := seqA_pos j
    have hM : 0 < seqM j := seqM_pos j
    have hD : 0 < seqD j := seqD_pos j
    have htau : 0 < seqTau j := seqTau_pos j
    have hZ_ne : Z ≠ 0 := hball_sub hZ
    have hZ_norm_le : ‖Z‖ ≤ M₀ := by
      calc
        ‖Z‖ = ‖(Z - Z₀) + Z₀‖ := by ring_nf
        _ ≤ ‖Z - Z₀‖ + ‖Z₀‖ := norm_add_le _ _
        _ ≤ r + ‖Z₀‖ := by linarith [mem_ball_iff_norm.1 hZ]
        _ = M₀ := by dsimp [r, M₀]; ring
    have hZ_norm_ge : r ≤ ‖Z‖ := by
      have hrev : ‖Z₀‖ - ‖Z - Z₀‖ ≤ ‖Z‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le Z₀ (Z₀ - Z)
      have hball : ‖Z - Z₀‖ < r := mem_ball_iff_norm.1 hZ
      dsimp [r] at *
      linarith
    have hZ0_le : ‖Z 0‖ ≤ M₀ := (norm_coord_le_pi Z 0).trans hZ_norm_le
    have hZ1_le : ‖Z 1‖ ≤ M₀ := (norm_coord_le_pi Z 1).trans hZ_norm_le
    have hhigh : vTerm j Z ≤
        (seqM j / 2) * C₁ + (Real.log 16 / 2) * (8 : ℝ)⁻¹ ^ (j + 1) := by
      have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      have htri : ‖Z 0 / (seqA j : ℂ) - Z 1‖ ≤ 2 * (M₀ + 1) * (4 : ℝ) ^ (j + 1) := by
        have h4 : (seqA j)⁻¹ = (4 : ℝ) ^ (j + 1) := by
          rw [seqA_eq, inv_pow, inv_inv]
        have hZ0_4 : ‖Z 0‖ * (seqA j)⁻¹ ≤ (M₀ + 1) * (4 : ℝ) ^ (j + 1) := by
          rw [h4]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hZ1_4 : ‖Z 1‖ ≤ (M₀ + 1) * (4 : ℝ) ^ (j + 1) := by
          calc
            ‖Z 1‖ ≤ M₀ + 1 := by linarith
            _ ≤ (M₀ + 1) * (4 : ℝ) ^ (j + 1) := le_mul_of_one_le_right (by linarith) h4_ge
        calc
          ‖Z 0 / (seqA j : ℂ) - Z 1‖ ≤ ‖Z 0 / (seqA j : ℂ)‖ + ‖Z 1‖ := norm_sub_le _ _
          _ = ‖Z 0‖ * (seqA j)⁻¹ + ‖Z 1‖ := by
            rw [norm_div, Complex.norm_of_nonneg hA.le, div_eq_mul_inv]
          _ ≤ (M₀ + 1) * (4 : ℝ) ^ (j + 1) + (M₀ + 1) * (4 : ℝ) ^ (j + 1) :=
            add_le_add hZ0_4 hZ1_4
          _ = 2 * (M₀ + 1) * (4 : ℝ) ^ (j + 1) := by ring
      have htau_le : seqTau j ^ 2 ≤ 1 := by nlinarith [seqTau_lt_one j]
      have h16_ge : (1 : ℝ) ≤ (16 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      have hsq4 :
          (2 * (M₀ + 1) * (4 : ℝ) ^ (j + 1)) ^ 2 = 4 * (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
        norm_num
      have hZ1_sq : ‖Z 1‖ ^ 2 ≤ (M₀ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      have hterm1_sq :
          ‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 ≤ 4 * (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) :=
        hsq4 ▸ pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hterm2_sq : seqTau j ^ 2 * ‖Z 1‖ ^ 2 ≤ (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) := by
        calc
          seqTau j ^ 2 * ‖Z 1‖ ^ 2 ≤ 1 * (M₀ + 1) ^ 2 :=
            mul_le_mul htau_le hZ1_sq (sq_nonneg _) zero_le_one
          _ = (M₀ + 1) ^ 2 * 1 := mul_comm _ _
          _ ≤ (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) :=
            mul_le_mul_of_nonneg_left h16_ge (sq_nonneg _)
      have hnum_pos : 0 < ‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2 := by
        by_cases h1z : Z 1 = 0
        · have h0z : Z 0 ≠ 0 := by
            intro h0z
            apply hZ_ne
            ext i
            fin_cases i
            · exact h0z
            · exact h1z
          have hsub_ne : Z 0 / (seqA j : ℂ) - Z 1 ≠ 0 := by
            rw [h1z, sub_zero]
            exact div_ne_zero h0z (Complex.ofReal_ne_zero.mpr hA.ne')
          exact add_pos_of_pos_of_nonneg
            (sq_pos_of_pos (norm_pos_iff.mpr hsub_ne))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        · have hpos2 : 0 < seqTau j ^ 2 * ‖Z 1‖ ^ 2 :=
            mul_pos (sq_pos_of_pos htau) (sq_pos_of_pos (norm_pos_iff.mpr h1z))
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) hpos2
      have harg_pos :
          0 < (‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) / (1 + seqTau j ^ 2) :=
        div_pos hnum_pos (by positivity)
      have harg_le : (‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) /
          (1 + seqTau j ^ 2) ≤ (5 * (M₀ + 1) ^ 2 + 1) * (16 : ℝ) ^ (j + 1) := by
        have hsum_sq :
            4 * (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) + (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) ≤
              (5 * (M₀ + 1) ^ 2 + 1) * (16 : ℝ) ^ (j + 1) := by
          nlinarith [sq_nonneg (M₀ + 1)]
        calc
          (‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) / (1 + seqTau j ^ 2)
            ≤ ‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2 :=
              div_le_self hnum_pos.le (by linarith [sq_nonneg (seqTau j)])
          _ ≤ 4 * (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) + (M₀ + 1) ^ 2 * (16 : ℝ) ^ (j + 1) :=
              add_le_add hterm1_sq hterm2_sq
          _ ≤ (5 * (M₀ + 1) ^ 2 + 1) * (16 : ℝ) ^ (j + 1) := hsum_sq
      have hpos1 : 0 < 5 * (M₀ + 1) ^ 2 + 1 := by positivity
      have hpos2 : 0 < (16 : ℝ) ^ (j + 1) := by positivity
      have hlog_le : Real.log ((‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) /
          (1 + seqTau j ^ 2)) ≤ C₁ + (j + 1 : ℝ) * Real.log 16 := by
        calc
          Real.log ((‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) /
              (1 + seqTau j ^ 2))
            ≤ Real.log ((5 * (M₀ + 1) ^ 2 + 1) * (16 : ℝ) ^ (j + 1)) :=
              Real.log_le_log harg_pos harg_le
          _ = C₁ + (j + 1 : ℝ) * Real.log 16 := by
              rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow]
              push_cast
              rfl
      have hj_pow : (j + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := nat_add_one_le_two_pow j
      have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      have hterm2 : (seqM j / 2) * ((j + 1 : ℝ) * Real.log 16) ≤
          (Real.log 16 / 2) * (8 : ℝ)⁻¹ ^ (j + 1) := by
        rw [seqM_eq]
        calc
          ((16 : ℝ)⁻¹ ^ (j + 1) / 2) * ((j + 1 : ℝ) * Real.log 16)
            ≤ ((16 : ℝ)⁻¹ ^ (j + 1) / 2) * ((2 : ℝ) ^ (j + 1) * Real.log 16) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hj_pow hlog16_nn) (by positivity)
          _ = (Real.log 16 / 2) * ((2 : ℝ) * (16 : ℝ)⁻¹) ^ (j + 1) := by
              rw [mul_pow]
              ring
          _ = (Real.log 16 / 2) * (8 : ℝ)⁻¹ ^ (j + 1) := by norm_num
      calc
        vTerm j Z ≤ (seqM j / 2) * (C₁ + (j + 1 : ℝ) * Real.log 16) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (seqM j / 2) * C₁ + (seqM j / 2) * ((j + 1 : ℝ) * Real.log 16) := mul_add _ _ _
        _ ≤ (seqM j / 2) * C₁ + (Real.log 16 / 2) * (8 : ℝ)⁻¹ ^ (j + 1) :=
          add_le_add le_rfl hterm2
    have hlow : -(seqD j + (seqM j / 2) * C₂) ≤ vTerm j Z := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      by_cases h1r : r ≤ ‖Z 1‖
      · have h1_ne : Z 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        let ζ : ℂ := Z 0 / Z 1
        have hvTerm_eq : vTerm j Z = seqM j * Real.log ‖Z 1‖ + psi j ζ := by
          have hA_ne : (seqA j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
          have hfac : Z 0 / (seqA j : ℂ) - Z 1 = Z 1 * (ζ / (seqA j : ℂ) - 1) := by
            dsimp [ζ]
            field_simp [h1_ne, hA_ne]
          have harg : (‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) /
              (1 + seqTau j ^ 2) =
              ‖Z 1‖ ^ 2 * ((‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2)) := by
            rw [hfac, norm_mul, mul_pow]
            ring
          rw [vTerm_def, harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          rw [psi_eq, mul_add, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
        have hlog1 : -|Real.log r| ≤ Real.log ‖Z 1‖ :=
          (neg_abs_le (Real.log r)).trans (Real.log_le_log hr_pos h1r)
        have hpsi_low := neg_seqD_sub_le_psi j ζ
        rw [hvTerm_eq]
        have hm1 : -seqM j * |Real.log r| ≤ seqM j * Real.log ‖Z 1‖ := by
          nlinarith [hM]
        dsimp [C₂]
        nlinarith [abs_nonneg (Real.log (r ^ 2 / 2))]
      · rw [not_le] at h1r
        have h0r : r ≤ ‖Z 0‖ := by
          have hle_max : ‖Z‖ ≤ max ‖Z 0‖ ‖Z 1‖ := by
            rw [pi_norm_le_iff_of_nonneg (by positivity)]
            intro i
            fin_cases i
            · exact le_max_left _ _
            · exact le_max_right _ _
          rcases le_max_iff.mp (hZ_norm_ge.trans hle_max) with h0 | h1
          · exact h0
          · linarith
        have hA4 : seqA j ≤ 1 / 4 := by
          rw [seqA_eq]
          calc
            (4 : ℝ)⁻¹ ^ (j + 1) ≤ (4 : ℝ)⁻¹ ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 4 := by norm_num
        have hdiff_ge : r ≤ ‖Z 0 / (seqA j : ℂ) - Z 1‖ := by
          have hrev : ‖Z 0‖ / seqA j - ‖Z 1‖ ≤ ‖Z 0 / (seqA j : ℂ) - Z 1‖ := by
            have h := norm_sub_norm_le (Z 0 / (seqA j : ℂ)) (Z 1)
            rwa [norm_div, Complex.norm_of_nonneg hA.le] at h
          have hdiv4 : 4 * r ≤ ‖Z 0‖ / seqA j := by
            rw [le_div_iff₀ hA]
            nlinarith
          linarith
        have htau2 : 1 + seqTau j ^ 2 ≤ 2 := by nlinarith [seqTau_lt_one j]
        have harg_ge : r ^ 2 / 2 ≤
            (‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) / (1 + seqTau j ^ 2) := by
          have hnum : r ^ 2 ≤ ‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2 := by
            nlinarith [pow_le_pow_left₀ hr_pos.le hdiff_ge 2, sq_nonneg (seqTau j * ‖Z 1‖)]
          exact div_le_div₀ (by positivity) hnum (by positivity) htau2
        have hlog_ge : -|Real.log (r ^ 2 / 2)| ≤
            Real.log ((‖Z 0 / (seqA j : ℂ) - Z 1‖ ^ 2 + seqTau j ^ 2 * ‖Z 1‖ ^ 2) /
              (1 + seqTau j ^ 2)) :=
          (neg_abs_le _).trans (Real.log_le_log (by positivity) harg_ge)
        rw [vTerm_def]
        dsimp [C₂]
        nlinarith [abs_nonneg (Real.log r)]
    have hC₁_nn : 0 ≤ C₁ := Real.log_nonneg (by nlinarith [sq_nonneg (M₀ + 1)])
    have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hC₂_nn : 0 ≤ C₂ := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have hpos1 : 0 ≤ (seqM j / 2) * C₁ + (Real.log 16 / 2) * (8 : ℝ)⁻¹ ^ (j + 1) := by positivity
    have hpos2 : 0 ≤ seqD j + (seqM j / 2) * C₂ := by positivity
    rw [Real.norm_eq_abs, abs_le]
    dsimp [B]
    constructor <;> linarith
  have hunif := tendstoUniformlyOn_tsum (f := vTerm) hB_sum hbound
  obtain ⟨S, hS⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif ε hε)
  obtain ⟨N, hSN⟩ := Finset.exists_nat_subset_range S
  refine eventually_atTop.2 ⟨N, fun n hn Z hZ ↦ ?_⟩
  have hdist := hS (Finset.range n) (hSN.trans (Finset.range_mono hn)) Z hZ
  have hdiff : v Z - vPartial n Z =
      (∑' j : ℕ, vTerm j Z) - ∑ j ∈ Finset.range n, vTerm j Z := by
    simp only [v_def, vPartial]
    ring
  rwa [Real.dist_eq, hdiff, ← Real.dist_eq]

theorem continuousOn_v : ContinuousOn v ({(0 : Fin 2 → ℂ)}ᶜ) := by
  have hcont_sum : ∀ n, ContinuousOn (vPartial n) ({(0 : Fin 2 → ℂ)}ᶜ) := by
    intro n
    obtain ⟨hcont_lead, _⟩ := isPlurisubharmonicOn_log_norm_sq_add_norm_sq
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)
    have hsub : ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) ⊆
        {Z : Fin 2 → ℂ | (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) Z ≠ 0 ∨
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) Z ≠ 0} := by
      intro Z hZ
      by_contra hnot
      rw [mem_ofPred_eq, not_or, not_ne_iff, not_ne_iff] at hnot
      apply hZ
      ext i
      fin_cases i
      · exact hnot.1
      · exact hnot.2
    have hlead : ContinuousOn (fun Z : Fin 2 → ℂ ↦ (7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2))
        ({(0 : Fin 2 → ℂ)}ᶜ) :=
      continuousOn_const.mul ((hcont_lead.mono hsub).congr fun Z _ ↦ rfl)
    have hfin : ContinuousOn (fun Z : Fin 2 → ℂ ↦ ∑ j ∈ Finset.range n, vTerm j Z)
        ({(0 : Fin 2 → ℂ)}ᶜ) := by
      induction n with
      | zero => simpa using (continuousOn_const : ContinuousOn (fun _ : Fin 2 → ℂ ↦ (0 : ℝ)) _)
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (continuousOn_and_isPlurisubharmonicOn_vTerm k).1
    exact hlead.add hfin
  exact tendstoLocallyUniformlyOn_vPartial.continuousOn (Eventually.of_forall hcont_sum).frequently

theorem isPlurisubharmonicOn_v :
    Complex.IsPlurisubharmonicOn (fun Z : Fin 2 → ℂ ↦ (v Z : EReal)) ({(0 : Fin 2 → ℂ)}ᶜ) := by
  have hU₀ : IsOpen ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) := isClosed_singleton.isOpen_compl
  obtain ⟨hcont_lead, hpsh_lead⟩ := isPlurisubharmonicOn_log_norm_sq_add_norm_sq
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)
  have hsub : ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) ⊆
      {Z : Fin 2 → ℂ | (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) Z ≠ 0 ∨
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) Z ≠ 0} := by
    intro Z hZ
    by_contra hnot
    rw [mem_ofPred_eq, not_or, not_ne_iff, not_ne_iff] at hnot
    apply hZ
    ext i
    fin_cases i
    · exact hnot.1
    · exact hnot.2
  have hcont_sum : ∀ n, ContinuousOn (vPartial n) ({(0 : Fin 2 → ℂ)}ᶜ) := by
    intro n
    have hlead : ContinuousOn (fun Z : Fin 2 → ℂ ↦ (7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2))
        ({(0 : Fin 2 → ℂ)}ᶜ) :=
      continuousOn_const.mul ((hcont_lead.mono hsub).congr fun Z _ ↦ rfl)
    have hfin : ContinuousOn (fun Z : Fin 2 → ℂ ↦ ∑ j ∈ Finset.range n, vTerm j Z)
        ({(0 : Fin 2 → ℂ)}ᶜ) := by
      induction n with
      | zero => simpa using (continuousOn_const : ContinuousOn (fun _ : Fin 2 → ℂ ↦ (0 : ℝ)) _)
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (continuousOn_and_isPlurisubharmonicOn_vTerm k).1
    exact hlead.add hfin
  have hpsh_sum : ∀ n,
      Complex.IsPlurisubharmonicOn (fun Z : Fin 2 → ℂ ↦ (vPartial n Z : EReal))
        ({(0 : Fin 2 → ℂ)}ᶜ) := by
    intro n
    have hlead : Complex.IsPlurisubharmonicOn
        (fun Z : Fin 2 → ℂ ↦ (((7 / 15 : ℝ) * Real.log (‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2) : ℝ) : EReal))
        ({(0 : Fin 2 → ℂ)}ᶜ) := by
      have h := (hpsh_lead.mono hsub).const_mul (by norm_num : (0 : ℝ) ≤ 7 / 15)
      refine h.congr fun Z _ ↦ ?_
      simp [← EReal.coe_mul]
    have hfin : Complex.IsPlurisubharmonicOn
        (fun Z : Fin 2 → ℂ ↦ ((∑ j ∈ Finset.range n, vTerm j Z : ℝ) : EReal))
        ({(0 : Fin 2 → ℂ)}ᶜ) := by
      induction n with
      | zero => simpa using (Complex.isPlurisubharmonicOn_coe_const 0 ({(0 : Fin 2 → ℂ)}ᶜ))
      | succ k ih =>
        simp_rw [Finset.sum_range_succ, EReal.coe_add]
        exact ih.add (continuousOn_and_isPlurisubharmonicOn_vTerm k).2
    refine (hlead.add hfin).congr fun Z _ ↦ ?_
    simp only [Pi.add_apply, ← EReal.coe_add, vPartial]
  exact (isPlurisubharmonicOn_locallyUniform_limit hU₀
    tendstoLocallyUniformlyOn_vPartial hcont_sum hpsh_sum).2

theorem isPlurisubharmonicOn_h :
    Complex.IsPlurisubharmonicOn (fun Z : Fin 2 → ℂ ↦ (h Z : EReal)) Set.univ := by
  have hpsh_compl :
      Complex.IsPlurisubharmonicOn (fun Z : Fin 2 → ℂ ↦ (h Z : EReal)) ({(0 : Fin 2 → ℂ)}ᶜ) := by
    obtain ⟨_, hexp_psh⟩ :=
      isPlurisubharmonicOn_v.comp_convexOn_monotone continuousOn_v convexOn_exp Real.exp_monotone
    refine hexp_psh.congr fun Z hZ ↦ ?_
    rw [h_eq_exp_v hZ]
  rw [Complex.isPlurisubharmonicOn_coe_iff continuous_h.continuousOn]
  intro Z _ W _
  by_cases hW : W = 0
  · subst hW
    simp [Real.circleAverage_const]
  · by_cases hcol : ∃ c : ℂ, Z = c • W
    · obtain ⟨c, rfl⟩ := hcol
      let U : Fin 2 → ℂ := ![-starRingEnd ℂ (W 1), starRingEnd ℂ (W 0)]
      have hdet : W 0 * U 1 - W 1 * U 0 = ((‖W 0‖ ^ 2 + ‖W 1‖ ^ 2 : ℝ) : ℂ) := by
        have h0 : W 0 * starRingEnd ℂ (W 0) = ((‖W 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul']
          norm_cast
        have h1 : W 1 * starRingEnd ℂ (W 1) = ((‖W 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul']
          norm_cast
        have heq : W 0 * U 1 - W 1 * U 0 =
            W 0 * starRingEnd ℂ (W 0) + W 1 * starRingEnd ℂ (W 1) := by
          simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [heq, h0, h1, Complex.ofReal_add]
      have hW_norm_pos : 0 < ‖W 0‖ ^ 2 + ‖W 1‖ ^ 2 := by
        by_contra hnot
        have h00 : ‖W 0‖ = 0 := by nlinarith [sq_nonneg ‖W 0‖, sq_nonneg ‖W 1‖]
        have h01 : ‖W 1‖ = 0 := by nlinarith [sq_nonneg ‖W 0‖, sq_nonneg ‖W 1‖]
        apply hW
        ext i
        fin_cases i
        · exact norm_eq_zero.mp h00
        · exact norm_eq_zero.mp h01
      have hne_line : ∀ (ε : ℝ) (_ : 0 < ε) (ζ : ℂ),
          (c • W + (ε : ℂ) • U) + ζ • W ≠ 0 := by
        intro ε hε ζ hzero
        have hcomb : (ε : ℂ) • U + (c + ζ) • W = 0 := by
          rw [← hzero, add_smul]
          abel
        have hc0 := congrArg (fun V : Fin 2 → ℂ ↦ V 0) hcomb
        have hc1 := congrArg (fun V : Fin 2 → ℂ ↦ V 1) hcomb
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0 hc1
        have hmul : (ε : ℂ) * (W 0 * U 1 - W 1 * U 0) = 0 := by
          linear_combination W 0 * hc1 - W 1 * hc0
        rw [hdet, mul_eq_zero, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero] at hmul
        rcases hmul with hε0 | hnorm0
        · exact hε.ne' hε0
        · exact hW_norm_pos.ne' hnorm0
      let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      let φ : ℕ → ℂ → ℝ := fun n ζ ↦ h ((c • W + (a n : ℂ) • U) + ζ • W)
      let ψ : ℂ → ℝ := fun ζ ↦ h (c • W + ζ • W)
      have ha_tend : Tendsto a atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hU_tend : Tendsto (fun n : ℕ ↦ (a n : ℂ) • U) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ (a n : ℂ)) atTop (𝓝 0) := by
          have hc0 := (Complex.continuous_ofReal.tendsto 0).comp ha_tend
          rwa [Complex.ofReal_zero] at hc0
        simpa using hinv.smul_const U
      have hφ_tend : Tendsto (fun n : ℕ ↦ h (c • W + (a n : ℂ) • U)) atTop
          (𝓝 (h (c • W))) := by
        have harg : Tendsto (fun n : ℕ ↦ c • W + (a n : ℂ) • U) atTop (𝓝 (c • W)) := by
          simpa using tendsto_const_nhds.add hU_tend
        exact continuous_h.continuousAt.tendsto.comp harg
      have havg_tend : Tendsto (fun n : ℕ ↦ Real.circleAverage (φ n) 0 1) atTop
          (𝓝 (Real.circleAverage ψ 0 1)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let K : Set (Fin 2 → ℂ) :=
          (fun p : (Fin 2 → ℂ) × ℂ ↦ p.1 + p.2 • W) ''
            (closedBall (c • W) 1 ×ˢ closedBall (0 : ℂ) 1)
        have hK_comp : IsCompact K :=
          ((isCompact_closedBall (c • W) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image
            (by fun_prop)
        have hunif_h : UniformContinuousOn h K :=
          hK_comp.uniformContinuousOn_of_continuous continuous_h.continuousOn
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif_h (ε / 2) (half_pos hε)
        obtain ⟨N, hN⟩ := eventually_atTop.1
          (Metric.tendsto_nhds.mp hU_tend (min δ 1) (lt_min hδ_pos zero_lt_one))
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        have hn_lt := hN n hn
        rw [dist_zero_right] at hn_lt
        have hn_le1 : ‖(a n : ℂ) • U‖ ≤ 1 := (lt_min_iff.mp hn_lt).2.le
        have hn_lt_δ : ‖(a n : ℂ) • U‖ < δ := (lt_min_iff.mp hn_lt).1
        have hφ_ci : CircleIntegrable (φ n) 0 1 := by
          have hc : Continuous (φ n) := continuous_h.comp (by fun_prop)
          exact hc.continuousOn.circleIntegrable'
        have hψ_ci : CircleIntegrable ψ 0 1 := by
          have hc : Continuous ψ := continuous_h.comp (by fun_prop)
          exact hc.continuousOn.circleIntegrable'
        have hle : |Real.circleAverage (φ n) 0 1 - Real.circleAverage ψ 0 1| ≤ ε / 2 := by
          rw [← Real.circleAverage_fun_sub hφ_ci hψ_ci]
          refine Real.abs_circleAverage_le_circleAverage_abs.trans
            (Real.circleAverage_mono_on_of_le_circle (hφ_ci.sub hψ_ci).fun_abs fun ζ hζ ↦ ?_)
          have hζ_cb : ζ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (by simpa using hζ)
          have hp1 : (c • W + (a n : ℂ) • U) + ζ • W ∈ K :=
            ⟨(c • W + (a n : ℂ) • U, ζ),
              ⟨by simpa [mem_closedBall, dist_eq_norm] using hn_le1, hζ_cb⟩, rfl⟩
          have hp2 : c • W + ζ • W ∈ K :=
            ⟨(c • W, ζ), ⟨mem_closedBall_self zero_le_one, hζ_cb⟩, rfl⟩
          have hdist_pt :
              dist ((c • W + (a n : ℂ) • U) + ζ • W) (c • W + ζ • W) < δ := by
            rw [dist_eq_norm]
            have hsub : (c • W + (a n : ℂ) • U) + ζ • W - (c • W + ζ • W) = (a n : ℂ) • U := by
              abel
            rwa [hsub]
          have hhd := hδ _ hp1 _ hp2 hdist_pt
          simpa [φ, ψ, Real.dist_eq] using hhd.le
        rw [Real.dist_eq]
        linarith
      refine le_of_tendsto_of_tendsto' hφ_tend havg_tend fun n ↦ ?_
      have hn_pos : 0 < a n := inv_pos.mpr (by positivity)
      have h0_mem :
          c • W + (a n : ℂ) • U ∈ ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) := by
        simpa using hne_line (a n) hn_pos 0
      have hdisc_mem :
          (fun ζ : ℂ ↦ (c • W + (a n : ℂ) • U) + ζ • W) '' closedBall 0 1 ⊆
            ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) := by
        rintro _ ⟨ζ, _, rfl⟩
        exact hne_line (a n) hn_pos ζ
      exact hpsh_compl.le_circleAverage continuous_h.continuousOn h0_mem hdisc_mem
    · have hne : ∀ ζ : ℂ, Z + ζ • W ≠ 0 := by
        intro ζ hzero
        apply hcol
        refine ⟨-ζ, ?_⟩
        have hz : Z = -(ζ • W) := eq_neg_of_add_eq_zero_left hzero
        rwa [← neg_smul] at hz
      have h0_mem : Z ∈ ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) := by
        simpa using hne 0
      have hdisc_mem :
          (fun ζ : ℂ ↦ Z + ζ • W) '' closedBall 0 1 ⊆ ({(0 : Fin 2 → ℂ)}ᶜ : Set (Fin 2 → ℂ)) := by
        rintro _ ⟨ζ, _, rfl⟩
        exact hne ζ
      exact hpsh_compl.le_circleAverage continuous_h.continuousOn h0_mem hdisc_mem

end ContinuityAndPsh

/-! ### Properties of the balanced domain `G` (Proposition 3.2) -/

section BalancedDomainProperties

theorem isOpen_G : IsOpen G :=
  isOpen_Iio.preimage continuous_h

theorem zero_mem_G : (0 : Fin 2 → ℂ) ∈ G := by
  rw [mem_G_iff, h_zero]
  exact zero_lt_one

theorem balanced_G : Balanced ℂ G := by
  rw [balanced_iff_smul_mem]
  intro a ha Z hZ
  rw [mem_G_iff] at hZ ⊢
  calc
    h (a • Z) = ‖a‖ * h Z := h_smul a Z
    _ ≤ 1 * h Z := mul_le_mul_of_nonneg_right ha (h_nonneg Z)
    _ = h Z := one_mul _
    _ < 1 := hZ

theorem isPathConnected_G : IsPathConnected G := by
  refine ⟨0, zero_mem_G, fun Z hZ ↦ ?_⟩
  refine ⟨⟨⟨fun t : unitInterval ↦ (t : ℝ) • Z, by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
  rw [mem_G_iff] at hZ ⊢
  have ht_abs : |(t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩
  calc
    h ((t : ℝ) • Z) = |(t : ℝ)| * h Z := h_real_smul t Z
    _ ≤ 1 * h Z := mul_le_mul_of_nonneg_right ht_abs (h_nonneg Z)
    _ = h Z := one_mul _
    _ < 1 := hZ

theorem isConnected_G : IsConnected G :=
  isPathConnected_G.isConnected

theorem exists_pos_mul_norm_le_h : ∃ c : ℝ, 0 < c ∧ ∀ Z : Fin 2 → ℂ, c * ‖Z‖ ≤ h Z := by
  let S : Set (Fin 2 → ℂ) := sphere (0 : Fin 2 → ℂ) 1
  have hS_comp : IsCompact S := isCompact_sphere (0 : Fin 2 → ℂ) 1
  have hS_ne : S.Nonempty := by
    refine ⟨![(1 : ℂ), 0], ?_⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![(1 : ℂ), 0]) 0
  obtain ⟨Z₀, hZ₀_mem, hZ₀_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_h.continuousOn
  have hZ₀_norm : ‖Z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hZ₀_mem
  have hZ₀_ne : Z₀ ≠ 0 := norm_ne_zero_iff.mp (hZ₀_norm ▸ one_ne_zero)
  have hc_pos : 0 < h Z₀ := h_pos hZ₀_ne
  refine ⟨h Z₀, hc_pos, fun Z ↦ ?_⟩
  by_cases hZ : Z = 0
  · subst hZ
    simp [h_zero]
  · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    let W : Fin 2 → ℂ := ((‖Z‖⁻¹ : ℝ) : ℂ) • Z
    have hW_mem : W ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne']
    have hmin : h Z₀ ≤ h W := hZ₀_min hW_mem
    have hW_eq : h W = ‖Z‖⁻¹ * h Z := by
      rw [h_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hZ_pos.le)]
    rw [hW_eq, ← div_eq_inv_mul, le_div_iff₀ hZ_pos] at hmin
    exact hmin

theorem isBounded_G : Bornology.IsBounded G := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_le_h
  have hsub : G ⊆ ball (0 : Fin 2 → ℂ) c⁻¹ := by
    intro Z hZ
    rw [mem_G_iff] at hZ
    rw [mem_ball_zero_iff]
    have hmul : c * ‖Z‖ < c * c⁻¹ := by
      rw [mul_inv_cancel₀ hc_pos.ne']
      exact (hc_le Z).trans_lt hZ
    exact lt_of_mul_lt_mul_left hmul hc_pos.le
  exact isBounded_ball.subset hsub

private lemma continuous_and_convexOn_and_monotone_barrier {M : ℝ} (hM : M < 1) :
    let χ : ℝ → ℝ := fun t ↦
      if t ≤ M then -Real.log (1 - t) else -Real.log (1 - M) + (1 - M)⁻¹ * (t - M)
    Continuous χ ∧ ConvexOn ℝ Set.univ χ ∧ Monotone χ := by
  intro χ
  have h1M : 0 < 1 - M := sub_pos.mpr hM
  let χ' : ℝ → ℝ := fun t ↦ if t ≤ M then (1 - t)⁻¹ else (1 - M)⁻¹
  have hderiv : ∀ t : ℝ, HasDerivAt χ (χ' t) t := by
    intro t
    by_cases ht_lt : t < M
    · have h1t : 1 - t ≠ 0 := by linarith
      have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 - t)⁻¹ t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hlog_neg : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((1 - t)⁻¹ * (0 - 1)) t :=
          HasDerivAt.comp t (Real.hasDerivAt_log h1t) hsub
        convert hlog_neg.neg using 1
        ring
      have hev : χ =ᶠ[𝓝 t] fun s : ℝ ↦ -Real.log (1 - s) := by
        filter_upwards [Iio_mem_nhds ht_lt] with s hs
        simp [χ, le_of_lt hs]
      have hval : χ' t = (1 - t)⁻¹ := by
        dsimp only [χ']
        split_ifs
        · rfl
        · linarith
      rw [hval]
      exact hlog.congr_of_eventuallyEq hev
    · rw [not_lt] at ht_lt
      by_cases ht_eq : t = M
      · subst ht_eq
        have hleft_base : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 - t)⁻¹ t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          have hlog_neg : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((1 - t)⁻¹ * (0 - 1)) t :=
            HasDerivAt.comp t (Real.hasDerivAt_log h1M.ne') hsub
          convert hlog_neg.neg using 1
          ring
        have hleft : HasDerivWithinAt χ (1 - t)⁻¹ (Iic t) t := by
          refine hleft_base.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [χ])
          simp [χ, mem_Iic.mp hs]
        have hright_base :
            HasDerivAt (fun s : ℝ ↦ -Real.log (1 - t) + (1 - t)⁻¹ * (s - t)) (1 - t)⁻¹ t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
          simpa using (hsub.const_mul (1 - t)⁻¹).const_add (-Real.log (1 - t))
        have hright : HasDerivWithinAt χ (1 - t)⁻¹ (Ici t) t := by
          refine hright_base.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [χ])
          dsimp only [χ]
          split_ifs with hst
          · have hst' : s = t := le_antisymm hst (mem_Ici.mp hs)
            subst hst'
            ring
          · rfl
        have hunion : HasDerivWithinAt χ (1 - t)⁻¹ (Iic t ∪ Ici t) t := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        simpa [χ'] using hunion
      · have ht_gt : M < t := lt_of_le_of_ne ht_lt (Ne.symm ht_eq)
        have hlin : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - M) + (1 - M)⁻¹ * (s - M))
            (1 - M)⁻¹ t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ s - M) 1 t := (hasDerivAt_id t).sub_const M
          simpa using (hsub.const_mul (1 - M)⁻¹).const_add (-Real.log (1 - M))
        have hev : χ =ᶠ[𝓝 t] fun s : ℝ ↦ -Real.log (1 - M) + (1 - M)⁻¹ * (s - M) := by
          filter_upwards [Ioi_mem_nhds ht_gt] with s hs
          simp [χ, not_le.mpr hs]
        have hval : χ' t = (1 - M)⁻¹ := by
          dsimp only [χ']
          split_ifs
          · linarith
          · rfl
        rw [hval]
        exact hlin.congr_of_eventuallyEq hev
  have hdiff : Differentiable ℝ χ := fun t ↦ (hderiv t).differentiableAt
  have hderiv_eq : deriv χ = χ' := funext fun t ↦ (hderiv t).deriv
  have hmono' : Monotone (deriv χ) := by
    rw [hderiv_eq]
    intro s t hst
    dsimp only [χ']
    split_ifs with hs ht ht
    · exact inv_anti₀ (by linarith) (by linarith)
    · exact inv_anti₀ h1M (by linarith)
    · linarith
    · exact le_rfl
  refine ⟨hdiff.continuous, hmono'.convexOn_univ_of_deriv hdiff, fun s t hst ↦ ?_⟩
  dsimp only [χ]
  split_ifs with hs ht ht
  · exact neg_le_neg (Real.log_le_log (by linarith) (by linarith))
  · have h1 : -Real.log (1 - s) ≤ -Real.log (1 - M) :=
      neg_le_neg (Real.log_le_log h1M (by linarith))
    have h2 : 0 ≤ (1 - M)⁻¹ * (t - M) := mul_nonneg (inv_nonneg.mpr h1M.le) (by linarith)
    linarith
  · linarith
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1M.le)) _

theorem isPseudoconvex_G : Complex.IsPseudoconvex G := by
  refine ⟨isOpen_G, ?_⟩
  let ψ : (Fin 2 → ℂ) → ℝ := fun Z ↦ -Real.log (1 - h Z)
  have hψ_cont : ContinuousOn ψ G := by
    refine ContinuousOn.neg (ContinuousOn.log (continuousOn_const.sub continuous_h.continuousOn)
      fun Z hZ ↦ ?_)
    rw [mem_G_iff] at hZ
    linarith
  refine ⟨ψ, hψ_cont, ?_, ?_⟩
  · rw [Complex.isPlurisubharmonicOn_coe_iff hψ_cont]
    intro Z hZ W hD
    let D : Set (Fin 2 → ℂ) := (fun ζ : ℂ ↦ Z + ζ • W) '' closedBall (0 : ℂ) 1
    have hD_comp : IsCompact D := (isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)
    have hD_ne : D.Nonempty := ⟨Z, ⟨0, mem_closedBall_self zero_le_one, by simp⟩⟩
    obtain ⟨Zmax, hZmax_mem, hZmax_max⟩ := hD_comp.exists_isMaxOn hD_ne continuous_h.continuousOn
    have hZmax_G : Zmax ∈ G := hD hZmax_mem
    rw [mem_G_iff] at hZmax_G
    obtain ⟨hχ_cont, hχ_conv, hχ_mono⟩ := continuous_and_convexOn_and_monotone_barrier hZmax_G
    obtain ⟨_, hχ_psh⟩ :=
      isPlurisubharmonicOn_h.comp_convexOn_monotone continuous_h.continuousOn hχ_conv hχ_mono
    have hle := hχ_psh.le_circleAverage (hχ_cont.comp continuous_h).continuousOn
      (mem_univ Z) (subset_univ D)
    dsimp only [Function.comp_apply] at hle
    have heq_on : ∀ Z' ∈ D, (if h Z' ≤ h Zmax then -Real.log (1 - h Z')
        else -Real.log (1 - h Zmax) + (1 - h Zmax)⁻¹ * (h Z' - h Zmax)) = ψ Z' := by
      intro Z' hZ'
      split_ifs with hle'
      · rfl
      · exact False.elim (hle' (hZmax_max hZ'))
    have hZ_in_D : Z ∈ D := ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    rw [heq_on Z hZ_in_D] at hle
    refine hle.trans_eq (Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_)
    exact heq_on (Z + ζ • W) ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩
  · intro c
    have hexp_pos : 0 < Real.exp (-c) := Real.exp_pos (-c)
    have heq_set : {Z ∈ G | ψ Z ≤ c} = {Z : Fin 2 → ℂ | h Z ≤ 1 - Real.exp (-c)} := by
      ext Z
      simp only [mem_ofPred_eq, mem_G_iff, ψ]
      constructor
      · rintro ⟨hZ1, hZc⟩
        have hpos1 : 0 < 1 - h Z := sub_pos.mpr hZ1
        have hlog : -c ≤ Real.log (1 - h Z) := by linarith
        have hexp : Real.exp (-c) ≤ 1 - h Z := by
          simpa [Real.exp_log hpos1] using Real.exp_le_exp.mpr hlog
        linarith
      · intro hZc
        have hZ1 : h Z < 1 := by linarith
        have hpos1 : 0 < 1 - h Z := sub_pos.mpr hZ1
        have hlog : -c ≤ Real.log (1 - h Z) := by
          simpa using Real.log_le_log hexp_pos (by linarith : Real.exp (-c) ≤ 1 - h Z)
        exact ⟨hZ1, by linarith⟩
    rw [heq_set]
    have hclosed : IsClosed {Z : Fin 2 → ℂ | h Z ≤ 1 - Real.exp (-c)} :=
      isClosed_Iic.preimage continuous_h
    obtain ⟨C, hC⟩ := isBounded_G.subset_closedBall (0 : Fin 2 → ℂ)
    have hsub : {Z : Fin 2 → ℂ | h Z ≤ 1 - Real.exp (-c)} ⊆ closedBall (0 : Fin 2 → ℂ) C := by
      intro Z hZc
      have hZG : Z ∈ G := by
        rw [mem_G_iff]
        linarith [mem_ofPred_eq.mp hZc]
      exact hC hZG
    exact (isCompact_closedBall (0 : Fin 2 → ℂ) C).of_isClosed_subset hclosed hsub

theorem isDomainOfHolomorphy_G : Complex.IsDomainOfHolomorphy G :=
  (Complex.isPseudoconvex_iff_isDomainOfHolomorphy isOpen_G).mp isPseudoconvex_G

theorem gauge_G_eq_h : gauge G = h := by
  ext Z
  by_cases hZ : Z = 0
  · subst hZ
    rw [gauge_zero, h_zero]
  · have hZ_pos : 0 < h Z := h_pos hZ
    rw [gauge_def']
    have hset : {r : ℝ | r ∈ Set.Ioi (0 : ℝ) ∧ r⁻¹ • Z ∈ G} = Set.Ioi (h Z) := by
      ext r
      simp only [mem_ofPred_eq, mem_Ioi, mem_G_iff]
      constructor
      · rintro ⟨hr_pos, hr_lt⟩
        rw [h_real_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_lt_iff₀ hr_pos, mul_one] at hr_lt
        exact hr_lt
      · intro hr_gt
        have hr_pos : 0 < r := lt_trans hZ_pos hr_gt
        refine ⟨hr_pos, ?_⟩
        rw [h_real_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_lt_iff₀ hr_pos, mul_one]
        exact hr_gt
    rw [hset, csInf_Ioi]

theorem continuous_gauge_G : Continuous (gauge G) := by
  rw [gauge_G_eq_h]
  exact continuous_h

end BalancedDomainProperties

/-! ### Kobayashi metric space on bounded open balanced domains -/

section BalancedKobayashiMetric

private lemma nonempty_kobayashiChain_zero_of_balanced {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {D : Set V} (hD_open : IsOpen D) (hD_bal : Balanced ℂ D)
    {z : V} (hz : z ∈ D) : Nonempty (Complex.KobayashiChain D 0 z) := by
  have hseg_sub : segment ℝ (0 : V) z ⊆ D := by
    intro w hw
    rw [segment_eq_image'] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    dsimp only
    rw [zero_add, sub_zero, ← Complex.coe_smul]
    refine hD_bal.smul_mem ?_ hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hseg_comp : IsCompact (segment ℝ (0 : V) z) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hseg_comp
    (c := fun _ : Unit ↦ D) (fun _ ↦ hD_open) (by rw [Set.iUnion_const]; exact hseg_sub)
  have hball_seg : ∀ u ∈ segment ℝ (0 : V) z, Metric.ball u δ ⊆ D := fun u hu ↦
    let ⟨(), hsub⟩ := hδ u hu; hsub
  set N : ℕ := ⌊‖z - 0‖ / δ⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let p : ℕ → V := fun k ↦ (0 : V) + ((k : ℝ) / (N : ℝ)) • (z - 0)
  have hp_seg : ∀ k ≤ N, p k ∈ segment ℝ (0 : V) z := fun k hk ↦ by
    rw [segment_eq_image']
    exact ⟨(k : ℝ) / (N : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩, rfl⟩
  have hstep : ∀ k < N, Nonempty (Complex.KobayashiChain D (p k) (p (k + 1))) := fun k hk ↦ by
    have hmem : p (k + 1) ∈ Metric.ball (p k) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • (z - 0) := by
        simp only [p, Nat.cast_add, Nat.cast_one]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos),
        one_div_mul_eq_div, div_lt_iff₀ hN_pos]
      have hfloor : ‖z - 0‖ / δ < (N : ℝ) := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hδ_pos).mp hfloor |>.trans_eq (mul_comm _ _)
    obtain ⟨c, -⟩ := Complex.exists_kobayashiChain_of_ball_subset hδ_pos
      (hball_seg (p k) (hp_seg k hk.le)) hmem
    exact ⟨c⟩
  have hchain : ∀ k ≤ N, Nonempty (Complex.KobayashiChain D 0 (p k)) := fun k ↦ by
    induction k with
    | zero => intro _; rw [show p 0 = 0 by simp [p]]; exact ⟨Complex.KobayashiChain.nil D 0⟩
    | succ k ih =>
      intro hk
      obtain ⟨c₁⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨c₂⟩ := hstep k hk
      exact ⟨c₁.append c₂⟩
  have hpN : p N = z := by simp [p]
  rw [← hpN]
  exact hchain N le_rfl

/-- Every pair of points in a nonempty open balanced set `D ⊆ V` is joined by a finite
Kobayashi chain. -/
theorem nonempty_kobayashiChain_of_balanced {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {D : Set V} (hD_open : IsOpen D) (hD_bal : Balanced ℂ D) (_ : D.Nonempty)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) : Nonempty (Complex.KobayashiChain D x y) := by
  obtain ⟨cx⟩ := nonempty_kobayashiChain_zero_of_balanced hD_open hD_bal hx
  obtain ⟨cy⟩ := nonempty_kobayashiChain_zero_of_balanced hD_open hD_bal hy
  exact ⟨cx.reverse.append cy⟩

/-- Explicit `MetricSpace` structure on `Complex.KobayashiDomain D` for any bounded open balanced
domain `D ⊆ V`. -/
@[instance_reducible]
noncomputable def kobayashiDomainMetricSpaceOfBalanced {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {D : Set V} (hD_open : IsOpen D) (hD_bal : Balanced ℂ D)
    (hD_bdd : Bornology.IsBounded D) : MetricSpace (Complex.KobayashiDomain D) where
  dist x y := Complex.kobayashiDistOn D x.val y.val
  dist_self x := Complex.kobayashiDistOn_self D x.val
  dist_comm x y := Complex.kobayashiDistOn_comm D x.val y.val
  dist_triangle x y z := Complex.kobayashiDistOn_triangle
    (nonempty_kobayashiChain_of_balanced hD_open hD_bal ⟨x.val, x.property⟩ x.property y.property)
    (nonempty_kobayashiChain_of_balanced hD_open hD_bal ⟨y.val, y.property⟩ y.property z.property)
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨C, hC⟩ := hD_bdd.subset_closedBall x.val
    let R : ℝ := max C 0 + 1
    have hR : 0 < R := by positivity
    have hD_R : ∀ u ∈ D, ‖u - x.val‖ < R := fun u hu ↦ by
      have hmem : ‖u - x.val‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hu
      linarith [le_max_left C 0]
    have hlow := Complex.artanh_div_le_kobayashiDistOn hR hD_R x.property y.property
      (nonempty_kobayashiChain_of_balanced hD_open hD_bal ⟨x.val, x.property⟩ x.property y.property)
    rw [h] at hlow
    have hdiv_lt : ‖x.val - y.val‖ / R < 1 :=
      (div_lt_one hR).mpr (by rw [norm_sub_rev]; exact hD_R y.val y.property)
    have hnorm_le : ‖x.val - y.val‖ / R ≤ 0 :=
      (Real.self_le_artanh (div_nonneg (norm_nonneg _) hR.le) hdiv_lt).trans hlow
    have hnorm0 : ‖x.val - y.val‖ = 0 :=
      le_antisymm (by nlinarith [hR, (div_le_iff₀ hR).mp hnorm_le]) (norm_nonneg _)
    exact Complex.KobayashiDomain.ext (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)))

/-- Distance in `Complex.KobayashiDomain D` (with `kobayashiDomainMetricSpaceOfBalanced`) equals
`Complex.kobayashiDistOn`. -/
lemma kobayashiDomainMetricSpaceOfBalanced_dist_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {D : Set V} (hD_open : IsOpen D) (hD_bal : Balanced ℂ D)
    (hD_bdd : Bornology.IsBounded D) (x y : Complex.KobayashiDomain D) :
    @dist _ (kobayashiDomainMetricSpaceOfBalanced hD_open hD_bal hD_bdd).toDist x y =
      Complex.kobayashiDistOn D x.val y.val :=
  rfl

/-- The identity bijection `Complex.KobayashiDomain D ≃ₜ {x : V // x ∈ D}` is a homeomorphism
between the Kobayashi metric topology and the ambient norm subspace topology for any bounded open
balanced domain `D ⊆ V`. -/
noncomputable def kobayashiDomainHomeomorphSubtypeOfBalanced {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {D : Set V} (hD_open : IsOpen D) (hD_bal : Balanced ℂ D)
    (hD_bdd : Bornology.IsBounded D) :
    let _ : MetricSpace (Complex.KobayashiDomain D) :=
      kobayashiDomainMetricSpaceOfBalanced hD_open hD_bal hD_bdd
    Complex.KobayashiDomain D ≃ₜ {x : V // x ∈ D} := by
  let _ : MetricSpace (Complex.KobayashiDomain D) :=
    kobayashiDomainMetricSpaceOfBalanced hD_open hD_bal hD_bdd
  refine
    { toEquiv := Complex.KobayashiDomain.equivSubtype D
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨C, hC⟩ := hD_bdd.subset_closedBall x.val
    let R : ℝ := max C 0 + 1
    have hR : 0 < R := by positivity
    have hD_R : ∀ u ∈ D, ‖u - x.val‖ < R := fun u hu ↦ by
      have hmem : ‖u - x.val‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hu
      linarith [le_max_left C 0]
    refine ⟨ε / R, div_pos hε hR, fun y hy ↦ ?_⟩
    have hlow := Complex.artanh_div_le_kobayashiDistOn hR hD_R x.property y.property
      (nonempty_kobayashiChain_of_balanced hD_open hD_bal ⟨x.val, x.property⟩ x.property y.property)
    have hdiv_lt : ‖x.val - y.val‖ / R < 1 :=
      (div_lt_one hR).mpr (by rw [norm_sub_rev]; exact hD_R y.val y.property)
    have hle : ‖x.val - y.val‖ / R ≤ dist y x := by
      rw [dist_comm]
      exact (Real.self_le_artanh (div_nonneg (norm_nonneg _) hR.le) hdiv_lt).trans hlow
    have hnorm_lt : ‖y.val - x.val‖ < ε := by
      rw [norm_sub_rev]
      exact (div_lt_div_iff_of_pos_right hR).mp (hle.trans_lt hy)
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hnorm_lt
  · refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open x.1 x.2
    let δ : ℝ := r * Real.tanh (min ε 1) / 2
    have htanh_pos : 0 < Real.tanh (min ε 1) := by
      rw [← Real.tanh_zero]
      exact Real.tanh_strictMono (lt_min hε zero_lt_one)
    refine ⟨δ, by positivity, fun y hy ↦ ?_⟩
    have hy_norm : ‖y.1 - x.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
    have htanh_lt : Real.tanh (min ε 1) < 1 := Real.tanh_lt_one _
    have hy_ball : y.1 ∈ Metric.ball x.1 r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hy_norm.trans (by simp only [δ]; nlinarith)
    have hup := Complex.kobayashiDistOn_le_artanh_div hr_pos hr_sub hy_ball
    have hdiv_lt : ‖y.1 - x.1‖ / r < Real.tanh (min ε 1) := by
      rw [div_lt_iff₀ hr_pos]
      exact hy_norm.trans (by simp only [δ]; nlinarith [mul_pos hr_pos htanh_pos])
    have hart : Real.artanh (‖y.1 - x.1‖ / r) < min ε 1 := by
      have h1 : ‖y.1 - x.1‖ / r ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [div_nonneg (norm_nonneg (y.1 - x.1)) hr_pos.le], hdiv_lt.trans htanh_lt⟩
      have hlt := (Real.artanh_lt_artanh_iff h1 ⟨Real.neg_one_lt_tanh _, htanh_lt⟩).mpr hdiv_lt
      rwa [Real.artanh_tanh] at hlt
    change Complex.kobayashiDistOn D y.1 x.1 < ε
    rw [Complex.kobayashiDistOn_comm]
    exact hup.trans_lt (hart.trans_le (min_le_left ε 1))

@[simp]
lemma kobayashiDomainHomeomorphSubtypeOfBalanced_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {D : Set V} (hD_open : IsOpen D) (hD_bal : Balanced ℂ D)
    (hD_bdd : Bornology.IsBounded D) (x : Complex.KobayashiDomain D) :
    (kobayashiDomainHomeomorphSubtypeOfBalanced hD_open hD_bal hD_bdd) x = x.toSubtype :=
  rfl

@[simp]
lemma kobayashiDomainHomeomorphSubtypeOfBalanced_symm_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {D : Set V} (hD_open : IsOpen D) (hD_bal : Balanced ℂ D)
    (hD_bdd : Bornology.IsBounded D) (x : {x : V // x ∈ D}) :
    (@Homeomorph.symm _ _
      (kobayashiDomainMetricSpaceOfBalanced hD_open hD_bal hD_bdd).toUniformSpace.toTopologicalSpace
      _ (kobayashiDomainHomeomorphSubtypeOfBalanced hD_open hD_bal hD_bdd)) x =
      Complex.KobayashiDomain.ofSubtype x :=
  rfl

end BalancedKobayashiMetric

end Papers.arxiv_2609_07697
