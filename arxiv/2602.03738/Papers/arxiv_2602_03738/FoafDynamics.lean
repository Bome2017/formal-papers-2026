module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.FullSupportLogistic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Friend-Of-A-Friend (FOAF) Weight Dynamics and Cluster Separation Constraints

Formalizes the Friend-Of-A-Friend (FOAF) triadic-closure network model from Section 3.2 of
Nugent, Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`, `main.tex:340-349`, `tikz2.tex`):

- `cluster_separation_of_foaf`: Theorem 3.1 specialized to FOAF weight dynamics under symmetric
  weights $w_{ij}(t) = w_{ji}(t)$.
- `foaf_weight_limit_of_phi_zero_one`: asymptotic weight dichotomy under $\phi(0) = 1$
  (`main.tex:346`).
- `foaf_all_weights_pos`: under full-support interactions $\phi > c > 0$ and strongly connected
  $w(0)$, every FOAF weight $w_{ij}(t)$ becomes strictly positive for all $t > 0$ (no symmetry
  assumed).
- `foaf_cluster_separation_le_half`: under symmetric FOAF dynamics and $\phi > c > 0$, any pair of
  distinct asymptotic opinion clusters must satisfy $\phi(x_j^* - x_i^*) \le 1/2$, refuting the
  overstated claim in `main.tex:346` and `tikz2.tex:51` that two clusters connected via two distant
  agents at $x_M$ can persist at arbitrary distances apart (see `README.md#formalization-notes`).

## Source correspondence

- `main.tex`: lines 340–349.
- `tikz2.tex`: Figure `fig:diagram 2`.
-/

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

private lemma foaf_deriv_eq {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hfoaf : IsFoafWeightDynamics N φ x w)
    {t : ℝ} (ht : 0 ≤ t) {i j : Fin N} (hij : i ≠ j) :
    HasDerivAt (fun s ↦ w s i j)
      (φ (x t j - x t i) * (w t i j + (N : ℝ)⁻¹ * (w t * w t) i j) * (1 - w t i j) -
        (1 - φ (x t j - x t i)) * w t i j) t := by
  have hd := (isFoafWeightDynamics_iff.mp hfoaf).hasDerivAt_weight t ht i j hij
  simp only [foafFPlus_apply, memoryFMinus_apply] at hd
  convert hd using 1
  ring

/-- **Cluster separation for FOAF weight dynamics** (`main.tex:340-344`): under full-support
interactions $\phi > c > 0$ and symmetric weights $w_{ij}(t) = w_{ji}(t)$, FOAF trajectories
separate into clusters with vanishing inter-cluster weights. -/
theorem cluster_separation_of_foaf {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hfoaf : IsFoafWeightDynamics N φ x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i) :
    (∃ xStar : Fin N → ℝ, (∀ i : Fin N, xStar i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 (xStar i))) ∧
      ∀ i j : Fin N,
        Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) ∨
          Tendsto (fun t ↦ w t i j) atTop (𝓝 0) :=
  cluster_separation_of_fullSupport hstd (weightDynamicsAssumptions_foaf N)
    (isFoafWeightDynamics_iff.mp hfoaf) hc hφ hw_symm

/-- Strictly positive FOAF edge weights persist exponentially from any time $t_0 \ge 0$:
$w_{ij}(t) \ge w_{ij}(t_0) e^{-(t - t_0)} > 0$ for all $t \ge t_0$. -/
theorem foaf_weight_pos_persist {N : ℕ} {φ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hfoaf : IsFoafWeightDynamics N φ x w)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {i j : Fin N} (hw0 : 0 < w t₀ i j) :
    ∀ t ≥ t₀, w t₀ i j * Real.exp (-(t - t₀)) ≤ w t i j := by
  have hfoaf' := isFoafWeightDynamics_iff.mp hfoaf
  by_cases hij : i = j
  · subst hij
    intro t ht
    rw [hfoaf'.diag_eq_one t (ht₀.trans ht) i, hfoaf'.diag_eq_one t₀ ht₀ i, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · intro t ht
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ -w s i j)
      (V' := fun s ↦ -(φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
        (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j))
      (a := t₀) (lam := 1)
      ((hfoaf'.continuousOn_weight i j).mono (Set.Ici_subset_Ici.mpr ht₀)).neg
      (fun s hs ↦ (foaf_deriv_eq hfoaf (ht₀.trans hs) hij).neg.hasDerivWithinAt)
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := ht₀.trans hs
        have hw := hfoaf'.weight_mem_box s hs0 i j
        have hφ := hstd.phi_range _ (hfoaf'.opinion_diff_mem_Icc hs0 i j)
        have hfplus : 0 ≤ φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
            (1 - w s i j) := by
          have hfp := (weightDynamicsAssumptions_foaf N).nonneg (w s)
            (hfoaf'.weight_mem_box s hs0) i j
          simp only [foafFPlus_apply] at hfp
          rw [mul_assoc]
          exact mul_nonneg hφ.1 hfp.1
        have h1 : (1 - φ (x s j - x s i)) * w s i j ≤ w s i j :=
          mul_le_of_le_one_left hw.1 (by linarith [hφ.1])
        linarith)
      ht
    have heq : -1 * (t - t₀) = -(t - t₀) := by ring
    rw [heq] at hbd
    linarith

private lemma foaf_two_hop_pos {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hfoaf : IsFoafWeightDynamics N φ x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {i k j : Fin N}
    (hik : 0 < w t₀ i k) (hkj : 0 < w t₀ k j) {t : ℝ} (ht : t₀ < t) :
    0 < w t i j := by
  have hfoaf' := isFoafWeightDynamics_iff.mp hfoaf
  by_cases hij : i = j
  · subst hij
    rw [hfoaf'.diag_eq_one t (ht₀.trans ht.le) i]
    exact zero_lt_one
  · by_cases hmid : ∃ s ∈ Set.Icc t₀ t, (1 / 2 : ℝ) ≤ w s i j
    · obtain ⟨s, hs, hws⟩ := hmid
      have h1 := foaf_weight_pos_persist hstd hfoaf (ht₀.trans hs.1) (by linarith) t hs.2
      exact lt_of_lt_of_le (mul_pos (by linarith) (Real.exp_pos _)) h1
    · push Not at hmid
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
      set δ₁ : ℝ := w t₀ i k * Real.exp (-(t - t₀))
      set δ₂ : ℝ := w t₀ k j * Real.exp (-(t - t₀))
      have hδ₁_pos : 0 < δ₁ := mul_pos hik (Real.exp_pos _)
      have hδ₂_pos : 0 < δ₂ := mul_pos hkj (Real.exp_pos _)
      set α₀ : ℝ := c * (N : ℝ)⁻¹ * (δ₁ * δ₂) * (1 / 2 : ℝ)
      have hα₀_pos : 0 < α₀ := by positivity
      have hderiv_lb : ∀ s ∈ Set.Icc t₀ t,
          α₀ * Real.exp s ≤
            Real.exp s * (φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
              (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j + w s i j) := by
        intro s hs
        have hs0 : 0 ≤ s := ht₀.trans hs.1
        have hw1 : δ₁ ≤ w s i k := by
          have hper := foaf_weight_pos_persist hstd hfoaf ht₀ hik s hs.1
          have hexp : Real.exp (-(t - t₀)) ≤ Real.exp (-(s - t₀)) :=
            Real.exp_le_exp.mpr (by linarith [hs.2])
          exact (mul_le_mul_of_nonneg_left hexp hik.le).trans hper
        have hw2 : δ₂ ≤ w s k j := by
          have hper := foaf_weight_pos_persist hstd hfoaf ht₀ hkj s hs.1
          have hexp : Real.exp (-(t - t₀)) ≤ Real.exp (-(s - t₀)) :=
            Real.exp_le_exp.mpr (by linarith [hs.2])
          exact (mul_le_mul_of_nonneg_left hexp hkj.le).trans hper
        have hsq_ge : δ₁ * δ₂ ≤ (w s * w s) i j := by
          rw [Matrix.mul_apply]
          have hsingle : w s i k * w s k j ≤ ∑ m : Fin N, w s i m * w s m j :=
            Finset.single_le_sum (fun m _ ↦ mul_nonneg (hfoaf'.weight_mem_box s hs0 i m).1
              (hfoaf'.weight_mem_box s hs0 m j).1) (Finset.mem_univ k)
          exact (mul_le_mul hw1 hw2 hδ₂_pos.le (hfoaf'.weight_mem_box s hs0 i k).1).trans hsingle
        have hφ_ge : c ≤ φ (x s j - x s i) := (hφ _ (hfoaf'.opinion_diff_mem_Icc hs0 i j)).le
        have hw_ij : 0 ≤ w s i j := (hfoaf'.weight_mem_box s hs0 i j).1
        have h1w : (1 / 2 : ℝ) ≤ 1 - w s i j := by linarith [hmid s hs]
        have hsum_ge : (N : ℝ)⁻¹ * (δ₁ * δ₂) ≤ w s i j + (N : ℝ)⁻¹ * (w s * w s) i j := by
          have := mul_le_mul_of_nonneg_left hsq_ge (inv_nonneg.mpr hN_pos.le)
          linarith
        have hprod1 : α₀ ≤ φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
            (1 - w s i j) := by
          have h1 : c * ((N : ℝ)⁻¹ * (δ₁ * δ₂)) ≤
              φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) :=
            mul_le_mul hφ_ge hsum_ge (by positivity) (le_trans hc.le hφ_ge)
          have h2 : c * ((N : ℝ)⁻¹ * (δ₁ * δ₂)) * (1 / 2 : ℝ) ≤
              φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) * (1 - w s i j) :=
            mul_le_mul h1 h1w (by positivity)
              ((by positivity : 0 ≤ c * ((N : ℝ)⁻¹ * (δ₁ * δ₂))).trans h1)
          linarith [show α₀ = c * ((N : ℝ)⁻¹ * (δ₁ * δ₂)) * (1 / 2 : ℝ) by dsimp [α₀]; ring]
        have hφ_nn : 0 ≤ φ (x s j - x s i) :=
          (hstd.phi_range _ (hfoaf'.opinion_diff_mem_Icc hs0 i j)).1
        have hrem_nn : 0 ≤ φ (x s j - x s i) * w s i j := mul_nonneg hφ_nn hw_ij
        have hineq : α₀ ≤ φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
            (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j + w s i j := by
          linarith
        calc α₀ * Real.exp s = Real.exp s * α₀ := by ring
          _ ≤ Real.exp s * (φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
                (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j + w s i j) :=
              mul_le_mul_of_nonneg_left hineq (Real.exp_pos s).le
      have hderiv_exp : ∀ s ∈ Set.Icc t₀ t,
          HasDerivAt (fun r ↦ Real.exp r * w r i j)
            (Real.exp s * (φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
              (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j + w s i j)) s := fun s hs ↦ by
        have hmul := (Real.hasDerivAt_exp s).mul (foaf_deriv_eq hfoaf (ht₀.trans hs.1) hij)
        convert hmul using 1
        ring
      have hcont_rhs : ContinuousOn
          (fun s ↦ Real.exp s * (φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
            (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j + w s i j)) (Set.Icc t₀ t) := by
        obtain ⟨_, hLφ⟩ := hstd.phi_lipschitz
        have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
        have hsub : Set.Icc t₀ t ⊆ Set.Ici 0 := fun s hs ↦ ht₀.trans hs.1
        have hw_cont : ∀ a b : Fin N, ContinuousOn (fun s ↦ w s a b) (Set.Icc t₀ t) :=
          fun a b ↦ (hfoaf'.continuousOn_weight a b).mono hsub
        have hsq_cont : ContinuousOn (fun s ↦ (w s * w s) i j) (Set.Icc t₀ t) := by
          have heq : (fun s ↦ (w s * w s) i j) = fun s ↦ ∑ m : Fin N, w s i m * w s m j := by
            ext s; rw [Matrix.mul_apply]
          rw [heq]
          exact continuousOn_sum Finset.univ _ _ fun m _ ↦ (hw_cont i m).mul (hw_cont m j)
        have hφs : ContinuousOn (fun s ↦ φ (x s j - x s i)) (Set.Icc t₀ t) :=
          hφ_cont.comp (((hfoaf'.continuousOn_opinion j).mono hsub).sub
            ((hfoaf'.continuousOn_opinion i).mono hsub))
            fun s hs ↦ hfoaf'.opinion_diff_mem_Icc (hsub hs) i j
        refine (Real.continuous_exp.continuousOn).mul ?_
        exact (((hφs.mul ((hw_cont i j).add (continuousOn_const.mul hsq_cont))).mul
          (continuousOn_const.sub (hw_cont i j))).sub
          ((continuousOn_const.sub hφs).mul (hw_cont i j))).add (hw_cont i j)
      have hcont_lhs : ContinuousOn (fun s ↦ α₀ * Real.exp s) (Set.Icc t₀ t) :=
        continuousOn_const.mul Real.continuous_exp.continuousOn
      have hmono := intervalIntegral.integral_mono_on ht.le
        (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) ht.le)
        (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) ht.le) hderiv_lb
      have hlhs : ∫ s in t₀..t, α₀ * Real.exp s = α₀ * (Real.exp t - Real.exp t₀) := by
        rw [intervalIntegral.integral_const_mul, integral_exp]
      have hrhs : ∫ s in t₀..t, Real.exp s *
          (φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
            (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j + w s i j) =
          Real.exp t * w t i j - Real.exp t₀ * w t₀ i j := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r ↦ Real.exp r * w r i j) (fun s hs ↦ ?_)
          (hcont_rhs.intervalIntegrable_of_Icc ht.le)
        rw [Set.uIcc_of_le ht.le] at hs
        exact hderiv_exp s hs
      have hgap : 0 < α₀ * (Real.exp t - Real.exp t₀) :=
        mul_pos hα₀_pos (sub_pos.mpr (Real.exp_lt_exp.mpr ht))
      have hw0_nn : 0 ≤ Real.exp t₀ * w t₀ i j :=
        mul_nonneg (Real.exp_pos t₀).le (hfoaf'.weight_mem_box t₀ ht₀ i j).1
      have hpos_prod : 0 < Real.exp t * w t i j := by linarith
      exact pos_of_mul_pos_right hpos_prod (Real.exp_pos t).le

/-- **Immediate positivity of all FOAF weights** (`main.tex:342-346`): under full-support
interactions $\phi > c > 0$ and strongly connected $w(0)$, every FOAF edge weight $w_{ij}(t)$
becomes strictly positive for all $t > 0$ (no weight symmetry required). -/
theorem foaf_all_weights_pos {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hfoaf : IsFoafWeightDynamics N φ x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r) :
    ∀ t > 0, ∀ i j : Fin N, 0 < w t i j := by
  have hfoaf' := isFoafWeightDynamics_iff.mp hfoaf
  have hreach : ∀ i j : Fin N, Relation.ReflTransGen (w 0).supportDigraph.Adj i j →
      ∀ t > 0, 0 < w t i j := by
    intro i j hij
    induction hij with
    | refl =>
      intro t ht
      rw [hfoaf'.diag_eq_one t ht.le i]
      exact zero_lt_one
    | tail _ hkj ih =>
      intro t ht
      have ht2 : 0 < t / 2 := half_pos ht
      have h1 := ih (t / 2) ht2
      have hkj_pos : 0 < w 0 _ _ := (Matrix.supportDigraph_adj (w 0) _ _).mp hkj
      have h2 := lt_of_lt_of_le (mul_pos hkj_pos (Real.exp_pos _))
        (foaf_weight_pos_persist hstd hfoaf le_rfl hkj_pos (t / 2) ht2.le)
      exact foaf_two_hop_pos hstd hfoaf hc hφ ht2.le h1 h2 (by linarith)
  intro t ht i j
  exact hreach i j (hstd.w₀_stronglyConnected i j) t ht

private lemma foaf_tendsto_slope_right {g : ℝ → ℝ} {d s₀ : ℝ} (hd : HasDerivAt g d s₀) :
    Tendsto (fun s ↦ (s - s₀)⁻¹ * (g s - g s₀)) (𝓝[>] s₀) (𝓝 d) := by
  have hsub : Tendsto (fun s : ℝ ↦ s - s₀) (𝓝[>] s₀) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 s₀) (𝓝 s₀)).sub_const s₀).mono_left
      nhdsWithin_le_nhds
  have hcomp := hd.tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ ↦ s - s₀) hsub
      (eventually_nhdsWithin_of_forall fun s (hs : s₀ < s) ↦ sub_pos.mpr hs))
  convert hcomp using 1
  ext s; simp [smul_eq_mul, add_sub_cancel]

/-- **FOAF weight limit under $\phi(0) = 1$** (`main.tex:346`): under full-support interactions
with $\phi(0) = 1$ and symmetric FOAF weights, either $x_j(t) - x_i(t) \not\to 0$ (giving
$w_{ij}(t) \to 0$), or $x_j(t) - x_i(t) \to 0$ and $w_{ij}(t) \to 1$ whenever $w_{ij}(t_0) > 0$
for some $t_0 \ge 0$ (which always holds for $t_0 > 0$ by `foaf_all_weights_pos`). -/
theorem foaf_weight_limit_of_phi_zero_one {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hfoaf : IsFoafWeightDynamics N φ x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i)
    (hφ0 : φ 0 = 1) (i j : Fin N) :
    (¬ Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) →
      Tendsto (fun t ↦ w t i j) atTop (𝓝 0)) ∧
    (Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) →
      (∃ t₀ ≥ 0, 0 < w t₀ i j) →
      Tendsto (fun t ↦ w t i j) atTop (𝓝 1)) := by
  have hfoaf' := isFoafWeightDynamics_iff.mp hfoaf
  have hsep := cluster_separation_of_foaf hstd hfoaf hc hφ hw_symm
  refine ⟨fun hnot ↦ (hsep.2 i j).resolve_left hnot, fun hdiff ⟨t₀, ht₀, hw_pos⟩ ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hfoaf'.diag_eq_one t ht i).symm
  · obtain ⟨_, hLφ⟩ := hstd.phi_lipschitz
    have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
    have hφ_lim : Tendsto (fun t ↦ φ (x t j - x t i)) atTop (𝓝 1) := by
      rw [← hφ0]
      refine (hφ_cont.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hfoaf'.opinion_diff_mem_Icc ht i j
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hφ_lim (1 / 4 : ℝ) (by norm_num)
    set t₁ : ℝ := max t₀ T₁
    have ht₁0 : 0 ≤ t₁ := ht₀.trans (le_max_left t₀ T₁)
    have hwt₁_pos : 0 < w t₁ i j :=
      lt_of_lt_of_le (mul_pos hw_pos (Real.exp_pos _))
        (foaf_weight_pos_persist hstd hfoaf ht₀ hw_pos t₁ (le_max_left t₀ T₁))
    set wStar : ℝ := min (w t₁ i j / 2) (1 / 4 : ℝ)
    have hwStar_pos : 0 < wStar := lt_min (half_pos hwt₁_pos) (by norm_num)
    have hwStar_lt : wStar < w t₁ i j := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hwt₁_pos)
    have hwStar_le : wStar ≤ 1 / 4 := min_le_right _ _
    have hw_persist : ∀ t ≥ t₁, wStar ≤ w t i j := by
      intro t ht
      by_contra hnot; push Not at hnot
      let S : Set ℝ := {s ∈ Set.Icc t₁ t | wStar ≤ w s i j}
      have hS_closed : IsClosed S :=
        ((hfoaf'.continuousOn_weight i j).mono
          (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr ht₁0))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have hS_ne : S.Nonempty := ⟨t₁, ⟨le_rfl, ht⟩, hwStar_lt.le⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ h ↦ h.1.2⟩
      set s₀ : ℝ := sSup S
      have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ by linarith [h ▸ hs₀_mem.2]
      have hs₀_eq : w s₀ i j = wStar := by
        refine le_antisymm ?_ hs₀_mem.2
        have hcont : ContinuousWithinAt (fun s ↦ w s i j) (Set.Ioc s₀ t) s₀ :=
          ((hfoaf'.continuousOn_weight i j).continuousWithinAt (ht₁0.trans hs₀_mem.1.1)).mono
            fun s hs ↦ ht₁0.trans (hs₀_mem.1.1.trans hs.1.le)
        have : (𝓝[Set.Ioc s₀ t] s₀).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
        refine le_of_tendsto hcont ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        by_contra hge
        exact not_le.mpr hs.1
          (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hge).le⟩)
      have hs₀0 : 0 ≤ s₀ := ht₁0.trans hs₀_mem.1.1
      have hφ_s₀ : (3 / 4 : ℝ) ≤ φ (x s₀ j - x s₀ i) := by
        have h1 := hT₁ s₀ ((le_max_right t₀ T₁).trans hs₀_mem.1.1)
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      have hd_pos : 0 < φ (x s₀ j - x s₀ i) * (w s₀ i j + (N : ℝ)⁻¹ * (w s₀ * w s₀) i j) *
          (1 - w s₀ i j) - (1 - φ (x s₀ j - x s₀ i)) * w s₀ i j := by
        have hsq_nn : 0 ≤ (w s₀ * w s₀) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hfoaf'.weight_mem_box s₀ hs₀0 i m).1
            (hfoaf'.weight_mem_box s₀ hs₀0 m j).1
        have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
        have h1w : (3 / 4 : ℝ) ≤ 1 - w s₀ i j := by linarith
        have hf : φ (x s₀ j - x s₀ i) * (w s₀ i j + (N : ℝ)⁻¹ * (w s₀ * w s₀) i j) *
            (1 - w s₀ i j) ≥ (3 / 4 : ℝ) * wStar * (3 / 4 : ℝ) := by
          have ha : wStar ≤ w s₀ i j + (N : ℝ)⁻¹ * (w s₀ * w s₀) i j := by
            rw [hs₀_eq]; have := mul_nonneg hN_nn hsq_nn; linarith
          have hb : (3 / 4 : ℝ) * wStar ≤ φ (x s₀ j - x s₀ i) *
              (w s₀ i j + (N : ℝ)⁻¹ * (w s₀ * w s₀) i j) :=
            mul_le_mul hφ_s₀ ha hwStar_pos.le (by positivity)
          exact mul_le_mul hb h1w (by norm_num)
            ((by positivity : 0 ≤ (3 / 4 : ℝ) * wStar).trans hb)
        have hg : (1 - φ (x s₀ j - x s₀ i)) * w s₀ i j ≤ (1 / 4 : ℝ) * wStar := by
          rw [hs₀_eq]
          exact mul_le_mul_of_nonneg_right (by linarith) hwStar_pos.le
        linarith
      have hev := (foaf_tendsto_slope_right (foaf_deriv_eq hfoaf hs₀0 hij)).eventually
        (Ioi_mem_nhds hd_pos)
      obtain ⟨s₁, hs₁_sl, hs₁_ioo⟩ := (hev.and (Ioo_mem_nhdsGT hs₀_lt)).exists
      have hs₁_lt : w s₁ i j < wStar := by
        by_contra hge
        exact not_le.mpr hs₁_ioo.1 (le_csSup hS_bdd
          ⟨⟨hs₀_mem.1.1.trans hs₁_ioo.1.le, hs₁_ioo.2.le⟩, not_lt.mp hge⟩)
      have hden : 0 < (s₁ - s₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hs₁_ioo.1)
      have := mul_neg_of_pos_of_neg hden (show w s₁ i j - w s₀ i j < 0 by linarith)
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := min (ε * wStar / 4) (1 / 4 : ℝ)
    have hη_pos : 0 < η := by positivity
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hφ_lim η hη_pos
    set t₂ : ℝ := max t₁ T₂
    have ht₂0 : 0 ≤ t₂ := ht₁0.trans (le_max_left t₁ T₂)
    have hμ_pos : 0 < (3 / 4 : ℝ) * wStar := by positivity
    have haff : ∀ t ≥ t₂, 1 - w t i j ≤
        (1 - w t₂ i j) * Real.exp (-((3 / 4 : ℝ) * wStar) * (t - t₂)) +
          (η / ((3 / 4 : ℝ) * wStar)) * (1 - Real.exp (-((3 / 4 : ℝ) * wStar) * (t - t₂))) :=
      fun t ht ↦ by
        exact ODE.le_affine_exp_of_hasDerivWithinAt_le hμ_pos
          (continuousOn_const.sub ((hfoaf'.continuousOn_weight i j).mono
            (Set.Ici_subset_Ici.mpr ht₂0)))
          (fun s hs ↦ ((foaf_deriv_eq hfoaf (ht₂0.trans hs) hij).const_sub 1).hasDerivWithinAt)
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := ht₂0.trans hs
            have h1 := hT₂ s ((le_max_right t₁ T₂).trans hs)
            rw [Real.dist_eq, abs_lt] at h1
            have hφ_lb : (3 / 4 : ℝ) ≤ φ (x s j - x s i) := by
              linarith [min_le_right (ε * wStar / 4) (1 / 4 : ℝ)]
            have hφ_err : 1 - φ (x s j - x s i) ≤ η := by linarith
            have hws : wStar ≤ w s i j := hw_persist s ((le_max_left t₁ T₂).trans hs)
            have hw := hfoaf'.weight_mem_box s hs0 i j
            have hsq_nn : 0 ≤ (w s * w s) i j := by
              rw [Matrix.mul_apply]
              exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hfoaf'.weight_mem_box s hs0 i m).1
                (hfoaf'.weight_mem_box s hs0 m j).1
            have hgr : (3 / 4 : ℝ) * wStar * (1 - w s i j) ≤
                φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) * (1 - w s i j) := by
              have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
              have ha : wStar ≤ w s i j + (N : ℝ)⁻¹ * (w s * w s) i j := by
                have := mul_nonneg hN_nn hsq_nn; linarith
              have hb : (3 / 4 : ℝ) * wStar ≤ φ (x s j - x s i) *
                  (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) :=
                mul_le_mul hφ_lb ha hwStar_pos.le (by positivity)
              exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hw.2)
            have hrem : (1 - φ (x s j - x s i)) * w s i j ≤ η := by
              calc (1 - φ (x s j - x s i)) * w s i j ≤ η * 1 :=
                    mul_le_mul hφ_err hw.2 hw.1 hη_pos.le
                _ = η := mul_one η
            dsimp only [Pi.sub_apply]
            linarith)
          ht
    have hexp_lim : Tendsto (fun t ↦ (1 - w t₂ i j) *
        Real.exp (-((3 / 4 : ℝ) * wStar) * (t - t₂))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -((3 / 4 : ℝ) * wStar) * (t - t₂)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos)
          (tendsto_id.atTop_add (tendsto_const_nhds (x := -t₂)))
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (1 - w t₂ i j)
    obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
    refine ⟨max t₂ T₃, fun t ht ↦ ?_⟩
    have ht2 : t₂ ≤ t := (le_max_left t₂ T₃).trans ht
    have ht3 : T₃ ≤ t := (le_max_right t₂ T₃).trans ht
    have ht0 : 0 ≤ t := ht₂0.trans ht2
    have h1 := hT₃ t ht3
    rw [Real.dist_eq, sub_zero, abs_lt] at h1
    have h2 : η / ((3 / 4 : ℝ) * wStar) ≤ ε / 3 := by
      rw [div_le_iff₀ hμ_pos]
      calc η ≤ ε * wStar / 4 := min_le_left _ _
        _ = (ε / 3) * ((3 / 4 : ℝ) * wStar) := by ring
    have h3 : (1 - Real.exp (-((3 / 4 : ℝ) * wStar) * (t - t₂))) ≤ 1 := by
      have := Real.exp_pos (-((3 / 4 : ℝ) * wStar) * (t - t₂)); linarith
    have h4 : (η / ((3 / 4 : ℝ) * wStar)) *
        (1 - Real.exp (-((3 / 4 : ℝ) * wStar) * (t - t₂))) ≤ ε / 3 := by
      nlinarith [div_nonneg hη_pos.le hμ_pos.le]
    have haff_t := haff t ht2
    have hw := hfoaf'.weight_mem_box t ht0 i j
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.2]

/-- **Refutation of unbounded FOAF cluster separation** (`README.md#formalization-notes`, correcting
`main.tex:346`
and `tikz2.tex:51`): under symmetric FOAF dynamics and full-support interactions $\phi > c > 0$,
any two individuals converging to distinct cluster limits $x_i^* \ne x_j^*$ must satisfy
$\phi(x_j^* - x_i^*) \le 1/2$. Consequently, two clusters connected via distant agents at $x_M$
cannot persist at arbitrary distances where $\phi(x_j^* - x_i^*) > 1/2$. -/
theorem foaf_cluster_separation_le_half {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hfoaf : IsFoafWeightDynamics N φ x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i)
    {xStar : Fin N → ℝ} (hx : ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 (xStar i)))
    {i j : Fin N} (hne : xStar i ≠ xStar j) :
    φ (xStar j - xStar i) ≤ 1 / 2 := by
  have hfoaf' := isFoafWeightDynamics_iff.mp hfoaf
  by_contra hgt; push Not at hgt
  have hij : i ≠ j := by intro h; subst h; exact hne rfl
  have hsep := cluster_separation_of_foaf hstd hfoaf hc hφ hw_symm
  have hnot_diff : ¬ Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) := by
    intro h0
    have h1 := tendsto_nhds_unique ((hx j).sub (hx i)) h0
    exact hne (by linarith)
  have hw_zero : Tendsto (fun t ↦ w t i j) atTop (𝓝 0) := (hsep.2 i j).resolve_left hnot_diff
  obtain ⟨_, hLφ⟩ := hstd.phi_lipschitz
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
  have hdiff_mem : xStar j - xStar i ∈ Set.Icc (-2 : ℝ) 2 := by
    have h1 : ∀ k, xStar k ∈ Set.Icc (-1 : ℝ) 1 := by
      intro k
      refine ⟨ge_of_tendsto (hx k) ?_, le_of_tendsto (hx k) ?_⟩
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hfoaf'.opinion_mem_Icc t ht k).1
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hfoaf'.opinion_mem_Icc t ht k).2
    exact ⟨by linarith [(h1 j).1, (h1 i).2], by linarith [(h1 j).2, (h1 i).1]⟩
  have hφ_lim : Tendsto (fun t ↦ φ (x t j - x t i)) atTop (𝓝 (φ (xStar j - xStar i))) := by
    refine (hφ_cont.continuousWithinAt hdiff_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((hx j).sub (hx i)) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hfoaf'.opinion_diff_mem_Icc ht i j
  set η : ℝ := 2 * φ (xStar j - xStar i) - 1
  have hη_pos : 0 < η := by linarith
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hφ_lim (η / 4) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hw_zero (η / 8) (by positivity)
  set T : ℝ := max 1 (max T₁ T₂)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hwT_pos : 0 < w T i j := foaf_all_weights_pos hstd hfoaf hc hφ T hT_pos i j
  have hw_nondec : ∀ t ≥ T, w T i j ≤ w t i j := fun t ht ↦ by
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ -w s i j)
      (V' := fun s ↦ -(φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) *
        (1 - w s i j) - (1 - φ (x s j - x s i)) * w s i j))
      (a := T) (lam := 0)
      ((hfoaf'.continuousOn_weight i j).mono (Set.Ici_subset_Ici.mpr hT_pos.le)).neg
      (fun s hs ↦ (foaf_deriv_eq hfoaf (hT_pos.le.trans hs) hij).neg.hasDerivWithinAt)
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := hT_pos.le.trans hs
        have h1 := hT₁ s ((le_max_left T₁ T₂).trans ((le_max_right 1 _).trans hs))
        have h2 := hT₂ s ((le_max_right T₁ T₂).trans ((le_max_right 1 _).trans hs))
        rw [Real.dist_eq, abs_lt] at h1
        rw [Real.dist_eq, sub_zero, abs_lt] at h2
        have hφ_lb : 1 / 2 + η / 4 ≤ φ (x s j - x s i) := by dsimp [η] at *; linarith
        have hw_ub : w s i j < η / 8 := h2.2
        have hw := hfoaf'.weight_mem_box s hs0 i j
        have hsq_nn : 0 ≤ (w s * w s) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hfoaf'.weight_mem_box s hs0 i m).1
            (hfoaf'.weight_mem_box s hs0 m j).1
        have hφ_le : φ (x s j - x s i) ≤ 1 :=
          (hstd.phi_range _ (hfoaf'.opinion_diff_mem_Icc hs0 i j)).2
        have hφ_nn : 0 ≤ φ (x s j - x s i) :=
          (hstd.phi_range _ (hfoaf'.opinion_diff_mem_Icc hs0 i j)).1
        have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
        have hfp : φ (x s j - x s i) * w s i j * (1 - w s i j) ≤
            φ (x s j - x s i) * (w s i j + (N : ℝ)⁻¹ * (w s * w s) i j) * (1 - w s i j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hN_nn hsq_nn)) hφ_nn)
            (sub_nonneg.mpr hw.2)
        have hlin_coef : 0 ≤ φ (x s j - x s i) * (1 - w s i j) - (1 - φ (x s j - x s i)) := by
          have h1w : φ (x s j - x s i) * w s i j ≤ 1 * (η / 8) :=
            mul_le_mul hφ_le hw_ub.le hw.1 zero_le_one
          nlinarith
        have hnonneg :
            0 ≤ w s i j * (φ (x s j - x s i) * (1 - w s i j) - (1 - φ (x s j - x s i))) :=
          mul_nonneg hw.1 hlin_coef
        linarith)
      ht
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hbd
    linarith
  have hle0 := ge_of_tendsto hw_zero (by
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hw_nondec t ht)
  linarith

/-- Joint non-vacuity witness for `IsFoafWeightDynamics`, `StandardAssumptions`, full-support
interactions $\phi > 1/2$, symmetric weights, and $\phi(0) = 1$ on a non-stationary $N = 2$
trajectory $x_0(t) = -e^{-t}, x_1(t) = e^{-t}$ with unit weights $w_{ij}(t) \equiv 1$. -/
theorem foaf_nonvacuous :
    ∃ (φ : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      StandardAssumptions 2 φ (x 0) (w 0) ∧
      IsFoafWeightDynamics 2 φ x w ∧
      (∀ r ∈ Set.Icc (-2 : ℝ) 2, (1 / 2 : ℝ) < φ r) ∧
      (∀ t ≥ (0 : ℝ), ∀ i j, w t i j = w t j i) ∧
      φ 0 = 1 ∧
      x 0 0 < x 0 1 := by
  let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then -Real.exp (-t) else Real.exp (-t)
  let w : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ 1
  refine ⟨fun _ ↦ 1, x, w, ?_, ?_, fun _ _ ↦ by norm_num, fun _ _ _ _ ↦ rfl, rfl, ?_⟩
  · refine ⟨⟨0, fun _ _ _ _ ↦ by simp⟩, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ rfl,
      zero_lt_one, ?_, ?_, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ rfl, ?_⟩
    · intro i
      fin_cases i <;> simp [x]
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · simp [x]
      · exact absurd hab (by decide)
      · exact le_rfl
    · intro i j
      have h01 : (w 0).supportDigraph.Adj 0 1 :=
        (Matrix.supportDigraph_adj (w 0) 0 1).mpr (by simp [w])
      have h10 : (w 0).supportDigraph.Adj 1 0 :=
        (Matrix.supportDigraph_adj (w 0) 1 0).mpr (by simp [w])
      fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .single h10, .refl]
  · rw [isFoafWeightDynamics_iff]
    refine ⟨fun t ht i ↦ ?_, fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ rfl, ?_, ?_, ?_⟩
    · have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      fin_cases i <;> simp [x] <;> constructor <;> linarith
    · intro t _ i
      have hdeg : ∀ k : Fin 2, degree (w t) k = 2 := fun k ↦ by
        rw [degree_eq_sum, Fin.sum_univ_two]
        simp [w]
        norm_num
      have hd0 : HasDerivAt (fun s ↦ x s 0) (Real.exp (-t)) t := by
        have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg
        convert h using 1
        · ext s; simp [x]
        · ring
      have hd1 : HasDerivAt (fun s ↦ x s 1) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
        convert h using 1
        · ext s; simp [x]
        · ring
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · have he : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
        convert hd0 using 1
        rw [he, Finset.sum_singleton, hdeg 0]; simp [w, x]; ring
      · have he : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
        convert hd1 using 1
        rw [he, Finset.sum_singleton, hdeg 1]; simp [w, x]; ring
    · intro t _ i j _
      convert hasDerivAt_const t (1 : ℝ) using 1
      rw [foafFPlus_apply, memoryFMinus_apply]
      simp [w]
    · intro t _ i
      exact hasDerivAt_const t (1 : ℝ)
  · simp [x]

end

end Papers.arxiv_2602_03738
