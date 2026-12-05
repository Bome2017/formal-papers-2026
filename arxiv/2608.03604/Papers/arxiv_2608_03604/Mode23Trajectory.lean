module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_03604.ClusterDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mode 2:3 Trajectories, Reset Formulas, and Parameter Existence

This module formalizes Section 4.1 and the trajectory construction of Section 4.2 (*The Mode 2:3*)
of *Population Structures with Positive Feedback and Asymmetric Division* by Gabriel Dooley,
Camden Kilton, Brynley Needham, Graham Walther, and Todd R. Young (`arXiv:2608.03604v1`) under
standard Lean axioms:

1. **Speed, reset formulas, and repaired Lemma 4.1**: `alpha23`, `gFormula23`, `wFormula23`, and
   `mode23_gw_formulas` for `IsModePCSCycle` with explicit `P.r₂ < (X 0).mother 1`.
2. **Order conditions and parameter persistence ($1 \le \alpha$)**: `IsMode23OrderParams`,
   `explicitMode23Params`, `exists_mode23OrderParams`, and `exists_open_mode23OrderParams`.
3. **Wrapped perturbed trajectories and event closeness (`Definition 2.7`)**: `mode23FixedPoint`,
   `piecewiseBoosted23`, `pertFixedTraj23`, `pertSwitchingTraj23`, `pcsCycle23`, `pcsTraj23`,
   `IsPerturbed23Domain`, ODE verification (`pertFixedTraj23_ode`, `pertSwitchingTraj23_ode`,
   `pcsCycle23_isClusterODESolutionOn`), event order, `mode23CohortSpec`,
   `pertFixedTraj23_isEventClose`, `pertSwitchingTraj23_isEventClose`, and
   `mode23Trajectory_isModePCS`.
-/

public section

namespace Papers.arxiv_2608_03604

private lemma fin2_eq_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-! ### Speed, Mode 2:3 Formulas, and Repaired Lemma 4.1 -/

/-- Responsive-phase velocity $\alpha = 1 + \rho(1/5)$ when one of five clusters is in $S$. -/
noncomputable def alpha23 (ρ : ℝ → ℝ) : ℝ := 1 + ρ (1 / 5)

/-- Definitional unfolding of `alpha23`. -/
theorem alpha23_def (ρ : ℝ → ℝ) : alpha23 ρ = 1 + ρ (1 / 5) := by unfold alpha23; rfl

/-- Under positive feedback (`Monotone ρ`), $\alpha_{2:3} = 1 + \rho(1/5) \ge 1$. -/
theorem one_le_alpha23 {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) : 1 ≤ alpha23 ρ := by
  rw [alpha23_def]; exact hρ.one_le_one_add_of_nonneg (by norm_num)

/-- Under positive feedback (`Monotone ρ`), $\alpha_{2:3} > 0$. -/
theorem alpha23_pos {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) : 0 < alpha23 ρ :=
  zero_lt_one.trans_le (one_le_alpha23 hρ)

/-- Whenever $\rho(1/5) > 0$, $\alpha_{2:3} = 1 + \rho(1/5) > 1$. -/
theorem one_lt_alpha23 {ρ : ℝ → ℝ} (hρ : 0 < ρ (1 / 5)) : 1 < alpha23 ρ := by
  rw [alpha23_def]; linarith

/-- Under strictly positive feedback (`StrictMono ρ`), $\alpha_{2:3} > 1$. -/
theorem IsStrictPositiveFeedback.one_lt_alpha23 {ρ : ℝ → ℝ}
    (hρ : IsStrictPositiveFeedback ρ) : 1 < alpha23 ρ :=
  Papers.arxiv_2608_03604.one_lt_alpha23 (hρ.pos_of_pos (by norm_num))

/-- Mother reset coordinate $g = (\alpha + (1 - \alpha)(r_2 - s_1)) / (1 + 2\alpha)$. -/
noncomputable def gFormula23 (P : RegionParams) (α : ℝ) : ℝ :=
  (α + (1 - α) * (P.r₂ - P.s₁)) / (1 + 2 * α)

/-- Definitional unfolding of `gFormula23`. -/
theorem gFormula23_def (P : RegionParams) (α : ℝ) :
    gFormula23 P α = (α + (1 - α) * (P.r₂ - P.s₁)) / (1 + 2 * α) := by unfold gFormula23; rfl

/-- Initial phase $w = 1 - g$ of the second synchronized pair $(D_2, M_2)$. -/
noncomputable def wFormula23 (P : RegionParams) (α : ℝ) : ℝ := 1 - gFormula23 P α

/-- Definitional unfolding of `wFormula23`. -/
theorem wFormula23_def (P : RegionParams) (α : ℝ) :
    wFormula23 P α = 1 - gFormula23 P α := by unfold wFormula23; rfl

/-- The sum $g + w$ equals $1$. -/
theorem gFormula23_add_wFormula23 (P : RegionParams) (α : ℝ) :
    gFormula23 P α + wFormula23 P α = 1 := by rw [wFormula23_def]; ring

/-- Algebraic characterization of `gFormula23 P α` for $\alpha \neq 0$ and $1 + 2\alpha \neq 0$. -/
theorem gFormula23_return_identity (P : RegionParams) {α : ℝ} (hα : α ≠ 0) (h2α : 1 + 2 * α ≠ 0)
    (g : ℝ) :
    g = gFormula23 P α ↔ 1 - g = g + P.r₂ - P.s₁ - (P.r₂ - P.s₁ - g) / α := by
  rw [gFormula23_def, eq_div_iff h2α]
  constructor
  · intro h; field_simp; linear_combination -h
  · intro h
    have hmul : (1 - g) * α = (g + P.r₂ - P.s₁) * α - (P.r₂ - P.s₁ - g) := by
      have h1 := congrArg (· * α) h; field_simp at h1; linarith
    linarith

/-- Repaired Lemma 4.1: uniqueness of $g$ and $w = M_2(0)$ for any
`IsModePCSCycle P ρ 2 3 g τ X X_cycle` with $s_2 < g < r_1$, $r_2 < M_2(0)$, and canonical
event order $\mathbf{r_1 s_1 r_2 s_2 1}$ at $0 \le t_1 < t_2 < t_3 < t_4 < \tau$. -/
theorem mode23_gw_formulas {P : RegionParams} {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {g τ t₁ t₂ t₃ t₄ : ℝ} {X X_cycle : ℝ → ClusterState 2 3}
    (hcyc : IsModePCSCycle P ρ 2 3 g τ X X_cycle)
    (hs₂g : P.s₂ < g) (hgr₁ : g < P.r₁) (hr₂w : P.r₂ < (X 0).mother 1)
    (ht₁_nonneg : 0 ≤ t₁)
    (hOrder : FollowsEventOrder P (fun t ↦ (X_cycle t).daughter)
      canonicalEventOrder [t₁, t₂, t₃, t₄, τ]) :
    g = gFormula23 P (alpha23 ρ) ∧ (X 0).mother 1 = wFormula23 P (alpha23 ρ) := by
  set w := (X 0).mother 1
  rcases hcyc with ⟨_, _, _, hτ_pos, _, hX_eq, hsyncX, hsyncC, hD0_0_fn, hM0_0_fn, _, _, _,
    hODE, hshift_d, hshift_g, hlast_d, _⟩
  have hXc0 : X_cycle 0 = X 0 := hX_eq 0 ⟨le_rfl, hτ_pos⟩
  have hD0_0 : (X_cycle 0).daughter 0 = 0 := by rw [hXc0]; exact hD0_0_fn (by decide)
  have hM0_0 : (X_cycle 0).mother 0 = g := by rw [hXc0]; exact hM0_0_fn (by decide)
  have hsync : ∀ t ∈ Set.Icc 0 τ, (X_cycle t).mother 0 = (X_cycle t).daughter 1 ∧
      (X_cycle t).mother 1 = (X_cycle t).daughter 2 := fun t ht ↦
    ⟨hsyncC t ht 0 (by decide), hsyncC t ht 1 (by decide)⟩
  have hD1_0 : (X_cycle 0).daughter 1 = g := by rw [← hM0_0, (hsync 0 ⟨le_rfl, hτ_pos.le⟩).1]
  have hD2_0 : (X_cycle 0).daughter 2 = w := by
    change (X_cycle 0).daughter 2 = (X 0).mother 1
    rw [hXc0]; exact (hsyncX 0 le_rfl 1 (by decide)).symm
  have hret0 : (X_cycle τ).daughter 0 = g := hshift_g (by decide)
  have hret1 : (X_cycle τ).daughter 1 = w := by
    have hs1 := hshift_d 1 (by decide)
    change (X_cycle τ).daughter 1 = (X 0).daughter 2 at hs1
    rw [hs1, ← hXc0, hD2_0]
  have hret2 : (X_cycle τ).daughter 2 = 1 := hlast_d (by decide)
  have hD_sm := (strictMonoOn_of_clusterODESolution (hρ.hasPositiveClusterSpeed 2 3) hODE).1
  rw [followsEventOrder_iff, canonicalEventOrder_def] at hOrder
  rcases hOrder with ⟨hchain, hfa⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
  rcases hchain with ⟨ht12, ht23, ht34, ht4τ⟩
  have h0_Icc : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ_pos.le⟩
  have hτ_Icc : τ ∈ Set.Icc 0 τ := ⟨hτ_pos.le, le_rfl⟩
  have ht₁_Icc : t₁ ∈ Set.Icc 0 τ := ⟨ht₁_nonneg, by linarith⟩
  have ht₂_Icc : t₂ ∈ Set.Icc 0 τ := ⟨by linarith, by linarith⟩
  have ht₃_Icc : t₃ ∈ Set.Icc 0 τ := ⟨by linarith, by linarith⟩
  have ht₄_Icc : t₄ ∈ Set.Icc 0 τ := ⟨by linarith, ht4τ.le⟩
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff] at hfa
  rcases hfa with ⟨hev1, hev2, hev3, hev4, _, _⟩
  have hD0_range : ∀ t ∈ Set.Icc 0 τ, (X_cycle t).daughter 0 ≤ g := fun t ht ↦ by
    rw [← hret0]; exact (hD_sm 0).monotoneOn ht hτ_Icc ht.2
  have hD1_range : ∀ t ∈ Set.Icc 0 τ, g ≤ (X_cycle t).daughter 1 ∧ (X_cycle t).daughter 1 ≤ w :=
    fun t ht ↦ ⟨by rw [← hD1_0]; exact (hD_sm 1).monotoneOn h0_Icc ht ht.1,
      by rw [← hret1]; exact (hD_sm 1).monotoneOn ht hτ_Icc ht.2⟩
  have hD2_range : ∀ t ∈ Set.Icc 0 τ, w ≤ (X_cycle t).daughter 2 ∧ (X_cycle t).daughter 2 ≤ 1 :=
    fun t ht ↦ ⟨by rw [← hD2_0]; exact (hD_sm 2).monotoneOn h0_Icc ht ht.1,
      by rw [← hret2]; exact (hD_sm 2).monotoneOn ht hτ_Icc ht.2⟩
  have hD1_t1 : (X_cycle t₁).daughter 1 = P.r₁ := by
    rcases hev1 with ⟨i, hi⟩; rw [ClusterEvent.threshold_r₁] at hi
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · linarith [hD0_range t₁ ht₁_Icc]
    · exact hi
    · linarith [(hD2_range t₁ ht₁_Icc).1, P.r₁_lt_r₂]
  have hD0_t2 : (X_cycle t₂).daughter 0 = P.s₁ := by
    rcases hev2 with ⟨i, hi⟩; rw [ClusterEvent.threshold_s₁] at hi
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · exact hi
    · linarith [(hD1_range t₂ ht₂_Icc).1, P.s₁_lt_s₂]
    · linarith [(hD2_range t₂ ht₂_Icc).1, P.s₁_lt_s₂, P.s₂_lt_r₂]
  have hD1_t3 : (X_cycle t₃).daughter 1 = P.r₂ := by
    rcases hev3 with ⟨i, hi⟩; rw [ClusterEvent.threshold_r₂] at hi
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · linarith [hD0_range t₃ ht₃_Icc, P.r₁_lt_r₂]
    · exact hi
    · linarith [(hD2_range t₃ ht₃_Icc).1]
  have hD0_t4 : (X_cycle t₄).daughter 0 = P.s₂ := by
    rcases hev4 with ⟨i, hi⟩; rw [ClusterEvent.threshold_s₂] at hi
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · exact hi
    · linarith [(hD1_range t₄ ht₄_Icc).1]
    · linarith [(hD2_range t₄ ht₄_Icc).1, P.s₂_lt_r₂]
  rcases hODE with ⟨hcd, _, E, hder⟩
  have h_notS_02 : ∀ t ∈ Set.Ioo 0 t₂, clusterSignalingFraction P (X_cycle t) = 0 := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc 0 τ := ⟨ht.1.le, by linarith [ht.2]⟩
    have h0_lt : (X_cycle t).daughter 0 < P.s₁ := by
      rw [← hD0_t2]; exact (hD_sm 0) ht_Icc ht₂_Icc ht.2
    refine clusterSignalingFraction_eq_zero_of_notMem P (X_cycle t) (fun i ↦ ?_) (fun j ↦ ?_)
    · rcases fin3_eq_cases i with rfl | rfl | rfl
      · rw [RegionParams.mem_signalingRegion_iff, not_and_or]; exact Or.inl (not_le.mpr h0_lt)
      · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (hs₂g.trans_le (hD1_range t ht_Icc).1))
      · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (P.s₂_lt_r₂.trans (hr₂w.trans_le (hD2_range t ht_Icc).1)))
    · rcases fin2_eq_cases j with rfl | rfl
      · rw [(hsync t ht_Icc).1, RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (hs₂g.trans_le (hD1_range t ht_Icc).1))
      · rw [(hsync t ht_Icc).2, RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (P.s₂_lt_r₂.trans (hr₂w.trans_le (hD2_range t ht_Icc).1)))
  have hD0_slope : ∀ t ∈ Set.Ioo 0 τ, t ∉ E →
      HasDerivAt (fun s ↦ (X_cycle s).daughter 0) 1 t := fun t ht htE ↦ by
    have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) (by
      rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
      exact Or.inl (not_le.mpr ((hD0_range t ⟨ht.1.le, ht.2.le⟩).trans_lt hgr₁)))
    simpa [hv] using (hder t ht htE).1 0
  have hD2_slope : ∀ t ∈ Set.Ioo 0 τ, t ∉ E →
      HasDerivAt (fun s ↦ (X_cycle s).daughter 2) 1 t := fun t ht htE ↦ by
    have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) (by
      rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
      exact Or.inr (not_le.mpr (hr₂w.trans_le (hD2_range t ⟨ht.1.le, ht.2.le⟩).1)))
    simpa [hv] using (hder t ht htE).1 2
  have hD0_eq := affine_eq_of_hasDerivAt_const_except_finset (hcd 0) hD0_slope le_rfl hτ_pos.le
    le_rfl
  have hD0_t2_eq := affine_eq_of_hasDerivAt_const_except_finset (hcd 0) hD0_slope le_rfl
    ht₂_Icc.1 ht₂_Icc.2
  have hD2_eq := affine_eq_of_hasDerivAt_const_except_finset (hcd 2) hD2_slope le_rfl hτ_pos.le
    le_rfl
  have hτ_eq_g : τ = g := by linarith [hD0_0, hret0, hD0_eq]
  have ht₂_eq_s1 : t₂ = P.s₁ := by linarith [hD0_0, hD0_t2, hD0_t2_eq]
  have hw_eq : w = 1 - g := by linarith [hD2_0, hret2, hD2_eq, hτ_eq_g]
  have hD1_02 : (X_cycle t₂).daughter 1 - (X_cycle 0).daughter 1 = 1 * (t₂ - 0) :=
    affine_eq_of_hasDerivAt_const_except_finset
      ((hcd 1).mono (Set.Icc_subset_Icc le_rfl ht₂_Icc.2))
      (fun t ht htE ↦ by
        have hder1 := (hder t ⟨ht.1, ht.2.trans_le ht₂_Icc.2⟩ htE).1 1
        by_cases hR : (X_cycle t).daughter 1 ∈ P.responsiveRegion
        · rwa [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR, h_notS_02 t ht,
            hρ.map_zero, add_zero] at hder1
        · rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hR] at hder1)
      le_rfl ht₂_Icc.1 le_rfl
  have hD1_23 : (X_cycle t₃).daughter 1 - (X_cycle t₂).daughter 1 = alpha23 ρ * (t₃ - t₂) :=
    affine_eq_of_hasDerivAt_const_except_finset
      ((hcd 1).mono (Set.Icc_subset_Icc ht₂_Icc.1 ht₃_Icc.2))
      (fun t ht htE ↦ by
        have ht_o : t ∈ Set.Ioo 0 τ := ⟨ht₂_Icc.1.trans_lt ht.1, ht.2.trans_le ht₃_Icc.2⟩
        have ht_Icc : t ∈ Set.Icc 0 τ := ⟨ht_o.1.le, ht_o.2.le⟩
        have h0_S : (X_cycle t).daughter 0 ∈ P.signalingRegion :=
          ⟨by rw [← hD0_t2]; exact ((hD_sm 0) ht₂_Icc ht_Icc ht.1).le,
           by rw [← hD0_t4]; exact ((hD_sm 0) ht_Icc ht₄_Icc (ht.2.trans ht34)).le⟩
        have h1_R : (X_cycle t).daughter 1 ∈ P.responsiveRegion :=
          ⟨by rw [← hD1_t1]; exact ((hD_sm 1) ht₁_Icc ht_Icc (ht12.trans ht.1)).le,
           by rw [← hD1_t3]; exact ((hD_sm 1) ht_Icc ht₃_Icc ht.2).le⟩
        have h1_notS := P.notMem_signalingRegion_of_mem_responsiveRegion h1_R
        have h2_notS : (X_cycle t).daughter 2 ∉ P.signalingRegion := by
          rw [RegionParams.mem_signalingRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr (P.s₂_lt_r₂.trans (hr₂w.trans_le (hD2_range t ht_Icc).1)))
        have hI : clusterSignalingFraction P (X_cycle t) = 1 / 5 := by
          have h := clusterSignalingFraction_eq_one_div_of_unique_daughter P (X_cycle t) 0 h0_S
            (fun i hi ↦ by
              rcases fin3_eq_cases i with rfl | rfl | rfl
              · exact absurd rfl hi
              · exact h1_notS
              · exact h2_notS)
            (fun j ↦ by
              rcases fin2_eq_cases j with rfl | rfl
              · rw [(hsync t ht_Icc).1]; exact h1_notS
              · rw [(hsync t ht_Icc).2]; exact h2_notS)
          norm_num at h; exact h
        have hder1 := (hder t ht_o htE).1 1
        rwa [clusterPointVelocity_of_mem_responsiveRegion P ρ _ h1_R, hI, ← alpha23_def] at hder1)
      le_rfl ht23.le le_rfl
  have hD1_3τ : (X_cycle τ).daughter 1 - (X_cycle t₃).daughter 1 = 1 * (τ - t₃) :=
    affine_eq_of_hasDerivAt_const_except_finset
      ((hcd 1).mono (Set.Icc_subset_Icc ht₃_Icc.1 le_rfl))
      (fun t ht htE ↦ by
        have ht_o : t ∈ Set.Ioo 0 τ := ⟨ht₃_Icc.1.trans_lt ht.1, ht.2⟩
        have hnotR : (X_cycle t).daughter 1 ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr
            (by rw [← hD1_t3]; exact (hD_sm 1) ht₃_Icc ⟨ht_o.1.le, ht_o.2.le⟩ ht.1))
        have hder1 := (hder t ht_o htE).1 1
        rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hnotR] at hder1)
      le_rfl (ht34.trans ht4τ).le le_rfl
  have hα_pos : 0 < alpha23 ρ := alpha23_pos hρ
  have h2α_ne : 1 + 2 * alpha23 ρ ≠ 0 := by linarith
  have hret_id : 1 - g = g + P.r₂ - P.s₁ - (P.r₂ - P.s₁ - g) / alpha23 ρ := by
    have ht3_eq : (P.r₂ - P.s₁ - g) / alpha23 ρ = t₃ - t₂ := by
      rw [div_eq_iff hα_pos.ne']; linarith [hD1_0, hD1_02, hD1_t3, hD1_23, ht₂_eq_s1]
    rw [ht3_eq]; linarith [hD1_t3, hret1, hD1_3τ, hτ_eq_g, ht₂_eq_s1, hw_eq]
  have hg_eq : g = gFormula23 P (alpha23 ρ) :=
    (gFormula23_return_identity P hα_pos.ne' h2α_ne g).mpr hret_id
  exact ⟨hg_eq, by rw [hw_eq, wFormula23_def, ← hg_eq]⟩

/-! ### Order Conditions and Parameter Existence ($1 \le \alpha$) -/

/-- Parameter admissibility predicate for a mode $2:3$ PCS following
$\mathbf{r_1 s_1 r_2 s_2 1}$. -/
def IsMode23OrderParams (P : RegionParams) (α : ℝ) : Prop :=
  let g := gFormula23 P α; let w := wFormula23 P α
  P.s₂ < g ∧ g < P.r₁ ∧ P.r₂ < w ∧ w < 1 ∧ 0 < P.r₁ - g ∧ P.r₁ - g < P.s₁ ∧
  P.s₁ < (P.r₂ - P.s₁ - g) / α + P.s₁ ∧ (P.r₂ - P.s₁ - g) / α + P.s₁ < P.s₂ ∧ P.s₂ < 1 - w

/-- Definitional unfolding of `IsMode23OrderParams`. -/
theorem isMode23OrderParams_def (P : RegionParams) (α : ℝ) :
    IsMode23OrderParams P α =
      (P.s₂ < gFormula23 P α ∧ gFormula23 P α < P.r₁ ∧ P.r₂ < wFormula23 P α ∧
      wFormula23 P α < 1 ∧ 0 < P.r₁ - gFormula23 P α ∧ P.r₁ - gFormula23 P α < P.s₁ ∧
      P.s₁ < (P.r₂ - P.s₁ - gFormula23 P α) / α + P.s₁ ∧
      (P.r₂ - P.s₁ - gFormula23 P α) / α + P.s₁ < P.s₂ ∧ P.s₂ < 1 - wFormula23 P α) := by
  unfold IsMode23OrderParams; rfl

/-- Characterization of `IsMode23OrderParams`. -/
@[grind =]
theorem isMode23OrderParams_iff {P : RegionParams} {α : ℝ} :
    IsMode23OrderParams P α ↔
      (P.s₂ < gFormula23 P α ∧ gFormula23 P α < P.r₁ ∧ P.r₂ < wFormula23 P α ∧
      wFormula23 P α < 1 ∧ 0 < P.r₁ - gFormula23 P α ∧ P.r₁ - gFormula23 P α < P.s₁ ∧
      P.s₁ < (P.r₂ - P.s₁ - gFormula23 P α) / α + P.s₁ ∧
      (P.r₂ - P.s₁ - gFormula23 P α) / α + P.s₁ < P.s₂ ∧
      P.s₂ < 1 - wFormula23 P α) := by rw [isMode23OrderParams_def]

private lemma explicitMode23_t3_lt_g {α : ℝ} (hα : 1 ≤ α) :
    (1 / 2 - (α + 1) / (2 * (1 + 2 * α))) / α + α / (4 * (1 + 2 * α)) <
      (α + 1) / (2 * (1 + 2 * α)) := by
  have hd : 0 < 1 + 2 * α := by linarith
  have hα0 : 0 < α := by linarith
  have heq : (1 / 2 - (α + 1) / (2 * (1 + 2 * α))) / α + α / (4 * (1 + 2 * α)) =
      (2 + α) / (4 * (1 + 2 * α)) := by field_simp; ring
  rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Explicit region parameters admitting a mode $2:3$ PCS with $\mathbf{r_1 s_1 r_2 s_2 1}$ for
any $\alpha \ge 1$. -/
noncomputable def explicitMode23Params (α : ℝ) (hα : 1 ≤ α) : RegionParams where
  s₁ := α / (4 * (1 + 2 * α))
  s₂ := ((((1 / 2 : ℝ) - (α + 1) / (2 * (1 + 2 * α))) / α + α / (4 * (1 + 2 * α))) +
    (α + 1) / (2 * (1 + 2 * α))) / 2
  r₁ := (α + 1) / (2 * (1 + 2 * α)) + α / (8 * (1 + 2 * α))
  r₂ := 1 / 2 + α / (4 * (1 + 2 * α))
  s₁_pos := by positivity
  s₁_lt_s₂ := by
    have hd : 0 < 1 + 2 * α := by linarith
    have hα0 : 0 < α := by linarith
    have ht : 0 < (1 / 2 - (α + 1) / (2 * (1 + 2 * α))) / α :=
      div_pos (by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith) hα0
    have hsg : α / (4 * (1 + 2 * α)) < (α + 1) / (2 * (1 + 2 * α)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  s₂_lt_r₁ := by
    have ht := explicitMode23_t3_lt_g hα
    have hpos : 0 < α / (8 * (1 + 2 * α)) := by positivity
    linarith
  r₁_lt_r₂ := by
    have hd : 0 < 1 + 2 * α := by linarith
    rw [← sub_pos]
    have heq : (1 / 2 + α / (4 * (1 + 2 * α))) -
        ((α + 1) / (2 * (1 + 2 * α)) + α / (8 * (1 + 2 * α))) =
        (5 * α) / (8 * (1 + 2 * α)) := by field_simp; ring
    rw [heq]; positivity
  r₂_lt_one := by
    have hd : 0 < 1 + 2 * α := by linarith
    rw [← sub_pos]
    have heq : 1 - (1 / 2 + α / (4 * (1 + 2 * α))) = (2 + 3 * α) / (4 * (1 + 2 * α)) := by
      field_simp; ring
    rw [heq]; positivity

@[simp] theorem explicitMode23Params_s₁ (α : ℝ) (hα : 1 ≤ α) :
    (explicitMode23Params α hα).s₁ = α / (4 * (1 + 2 * α)) := by unfold explicitMode23Params; rfl

@[simp] theorem explicitMode23Params_s₂ (α : ℝ) (hα : 1 ≤ α) :
    (explicitMode23Params α hα).s₂ =
      ((((1 / 2 : ℝ) - (α + 1) / (2 * (1 + 2 * α))) / α + α / (4 * (1 + 2 * α))) +
        (α + 1) / (2 * (1 + 2 * α))) / 2 := by unfold explicitMode23Params; rfl

@[simp] theorem explicitMode23Params_r₁ (α : ℝ) (hα : 1 ≤ α) :
    (explicitMode23Params α hα).r₁ =
      (α + 1) / (2 * (1 + 2 * α)) + α / (8 * (1 + 2 * α)) := by unfold explicitMode23Params; rfl

@[simp] theorem explicitMode23Params_r₂ (α : ℝ) (hα : 1 ≤ α) :
    (explicitMode23Params α hα).r₂ = 1 / 2 + α / (4 * (1 + 2 * α)) := by
  unfold explicitMode23Params; rfl

/-- Evaluation of `gFormula23` at `explicitMode23Params α hα`. -/
theorem gFormula23_explicitMode23Params (α : ℝ) (hα : 1 ≤ α) :
    gFormula23 (explicitMode23Params α hα) α = (α + 1) / (2 * (1 + 2 * α)) := by
  have hd : 1 + 2 * α ≠ 0 := by linarith
  simp only [gFormula23_def, explicitMode23Params_r₂, explicitMode23Params_s₁]; field_simp; ring

/-- Evaluation of `wFormula23` at `explicitMode23Params α hα`. -/
theorem wFormula23_explicitMode23Params (α : ℝ) (hα : 1 ≤ α) :
    wFormula23 (explicitMode23Params α hα) α = 1 - (α + 1) / (2 * (1 + 2 * α)) := by
  rw [wFormula23_def, gFormula23_explicitMode23Params]

/-- `explicitMode23Params α hα` satisfies `IsMode23OrderParams` for every $\alpha \ge 1$. -/
theorem explicitMode23Params_isMode23OrderParams (α : ℝ) (hα : 1 ≤ α) :
    IsMode23OrderParams (explicitMode23Params α hα) α := by
  have hα0 : 0 < α := by linarith
  have hd : 0 < 1 + 2 * α := by linarith
  have hg := gFormula23_explicitMode23Params α hα
  rw [isMode23OrderParams_def, hg, wFormula23_def, hg]
  have hr2_sub_s1 : (explicitMode23Params α hα).r₂ - (explicitMode23Params α hα).s₁ = 1 / 2 := by
    simp
  have ht3_lt_g := explicitMode23_t3_lt_g hα
  have hg_lt_half : (α + 1) / (2 * (1 + 2 * α)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpos8 : 0 < α / (8 * (1 + 2 * α)) := by positivity
  have hg_pos : 0 < (α + 1) / (2 * (1 + 2 * α)) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [explicitMode23Params_s₂]; linarith
  · simp only [explicitMode23Params_r₁]; linarith
  · simp only [explicitMode23Params_r₂]
    have heq : 1 - (α + 1) / (2 * (1 + 2 * α)) - (1 / 2 + α / (4 * (1 + 2 * α))) =
        α / (4 * (1 + 2 * α)) := by field_simp; ring
    linarith [show 0 < α / (4 * (1 + 2 * α)) by positivity]
  · linarith
  · simp only [explicitMode23Params_r₁]; linarith
  · simp only [explicitMode23Params_r₁, explicitMode23Params_s₁]
    have heq : ((α + 1) / (2 * (1 + 2 * α)) + α / (8 * (1 + 2 * α))) -
        (α + 1) / (2 * (1 + 2 * α)) = α / (8 * (1 + 2 * α)) := by ring
    rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [hr2_sub_s1]
    have : 0 < (1 / 2 - (α + 1) / (2 * (1 + 2 * α))) / α := div_pos (by linarith) hα0
    simp only [explicitMode23Params_s₁]; linarith
  · rw [hr2_sub_s1]; simp only [explicitMode23Params_s₁, explicitMode23Params_s₂]; linarith
  · have : 1 - (1 - (α + 1) / (2 * (1 + 2 * α))) = (α + 1) / (2 * (1 + 2 * α)) := by ring
    rw [this]; simp only [explicitMode23Params_s₂]; linarith

/-- Parameter existence for any positive feedback function $\rho$. -/
theorem exists_mode23OrderParams {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) :
    ∃ P : RegionParams, IsMode23OrderParams P (alpha23 ρ) :=
  ⟨explicitMode23Params (alpha23 ρ) (one_le_alpha23 hρ),
    explicitMode23Params_isMode23OrderParams (alpha23 ρ) (one_le_alpha23 hρ)⟩

/-- Open-set persistence of admissible Mode $2:3$ parameters for any $\alpha \ge 1$. -/
theorem exists_open_mode23OrderParams {α : ℝ} (hα : 1 ≤ α) :
    ∃ (P₀ : RegionParams) (ε : ℝ), 0 < ε ∧
      ∀ s₁' s₂' r₁' r₂' : ℝ,
        |s₁' - P₀.s₁| < ε → |s₂' - P₀.s₂| < ε → |r₁' - P₀.r₁| < ε → |r₂' - P₀.r₂| < ε →
        ∃ P' : RegionParams, P'.s₁ = s₁' ∧ P'.s₂ = s₂' ∧ P'.r₁ = r₁' ∧ P'.r₂ = r₂' ∧
          IsMode23OrderParams P' α := by
  let P₀ := explicitMode23Params α hα
  have hOrd := explicitMode23Params_isMode23OrderParams α hα
  rw [isMode23OrderParams_def] at hOrd
  rcases hOrd with ⟨hs₂g, hgr₁, hr₂w, _, _, hr₁g_s₁, hs₁_t₃, ht₃_s₂, _⟩
  let g₀ := gFormula23 P₀ α
  let t₃₀ := (P₀.r₂ - P₀.s₁ - g₀) / α + P₀.s₁
  have hα0 : 0 < α := by linarith
  have hd_pos : 0 < 1 + 2 * α := by linarith
  let m₁ := min (min P₀.s₁ (P₀.s₂ - P₀.s₁)) (min (P₀.r₁ - P₀.s₂) (P₀.r₂ - P₀.r₁))
  let m₂ := min (min (1 - P₀.r₂) (g₀ - P₀.s₂)) (min (P₀.r₁ - g₀) (wFormula23 P₀ α - P₀.r₂))
  let m₃ := min (P₀.s₁ - (P₀.r₁ - g₀)) (min (t₃₀ - P₀.s₁) (P₀.s₂ - t₃₀))
  let m := min m₁ (min m₂ m₃)
  have hm_pos : 0 < m := lt_min
    (lt_min (lt_min P₀.s₁_pos (sub_pos.mpr P₀.s₁_lt_s₂))
      (lt_min (sub_pos.mpr P₀.s₂_lt_r₁) (sub_pos.mpr P₀.r₁_lt_r₂)))
    (lt_min (lt_min (lt_min (sub_pos.mpr P₀.r₂_lt_one) (sub_pos.mpr hs₂g))
        (lt_min (sub_pos.mpr hgr₁) (sub_pos.mpr hr₂w)))
      (lt_min (sub_pos.mpr hr₁g_s₁) (lt_min (sub_pos.mpr hs₁_t₃) (sub_pos.mpr ht₃_s₂))))
  refine ⟨P₀, m / 8, div_pos hm_pos (by norm_num), fun s₁' s₂' r₁' r₂' hs₁ hs₂ hr₁ hr₂ ↦ ?_⟩
  have hm₁ : m ≤ m₁ := min_le_left _ _
  have hm₂ : m ≤ m₂ := min_le_of_right_le (min_le_left _ _)
  have hm₃ : m ≤ m₃ := min_le_of_right_le (min_le_right _ _)
  have h1 : m ≤ P₀.s₁ := hm₁.trans (min_le_of_left_le (min_le_left _ _))
  have h2 : m ≤ P₀.s₂ - P₀.s₁ := hm₁.trans (min_le_of_left_le (min_le_right _ _))
  have h3 : m ≤ P₀.r₁ - P₀.s₂ := hm₁.trans (min_le_of_right_le (min_le_left _ _))
  have h4 : m ≤ P₀.r₂ - P₀.r₁ := hm₁.trans (min_le_of_right_le (min_le_right _ _))
  have h5 : m ≤ 1 - P₀.r₂ := hm₂.trans (min_le_of_left_le (min_le_left _ _))
  have h6 : m ≤ g₀ - P₀.s₂ := hm₂.trans (min_le_of_left_le (min_le_right _ _))
  have h7 : m ≤ P₀.r₁ - g₀ := hm₂.trans (min_le_of_right_le (min_le_left _ _))
  have h8 : m ≤ wFormula23 P₀ α - P₀.r₂ := hm₂.trans (min_le_of_right_le (min_le_right _ _))
  have h9 : m ≤ P₀.s₁ - (P₀.r₁ - g₀) := hm₃.trans (min_le_left _ _)
  have h10 : m ≤ t₃₀ - P₀.s₁ := hm₃.trans (min_le_of_right_le (min_le_left _ _))
  have h11 : m ≤ P₀.s₂ - t₃₀ := hm₃.trans (min_le_of_right_le (min_le_right _ _))
  obtain ⟨_, _⟩ := abs_lt.mp hs₁; obtain ⟨_, _⟩ := abs_lt.mp hs₂
  obtain ⟨_, _⟩ := abs_lt.mp hr₁; obtain ⟨_, _⟩ := abs_lt.mp hr₂
  let P' : RegionParams :=
    { s₁ := s₁', s₂ := s₂', r₁ := r₁', r₂ := r₂'
      s₁_pos := by linarith, s₁_lt_s₂ := by linarith, s₂_lt_r₁ := by linarith
      r₁_lt_r₂ := by linarith, r₂_lt_one := by linarith }
  have hg_diff : |gFormula23 P' α - g₀| < m / 8 := by
    have heq : gFormula23 P' α - g₀ =
        -((α - 1) / (1 + 2 * α)) * ((r₂' - P₀.r₂) - (s₁' - P₀.s₁)) := by
      simp only [gFormula23_def, g₀, P']; field_simp [hd_pos.ne']; ring
    have hcoeff : |(α - 1) / (1 + 2 * α)| < 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) hd_pos.le),
        div_lt_div_iff₀ hd_pos (by norm_num)]; linarith
    have hpert : |(r₂' - P₀.r₂) - (s₁' - P₀.s₁)| < 2 * (m / 8) :=
      (abs_sub _ _).trans_lt (by linarith)
    rw [heq, abs_mul, abs_neg]
    calc |(α - 1) / (1 + 2 * α)| * |(r₂' - P₀.r₂) - (s₁' - P₀.s₁)|
        ≤ (1 / 2) * |(r₂' - P₀.r₂) - (s₁' - P₀.s₁)| :=
          mul_le_mul_of_nonneg_right hcoeff.le (abs_nonneg _)
      _ < m / 8 := by linarith
  obtain ⟨_, _⟩ := abs_lt.mp hg_diff
  let t₃' := (r₂' - s₁' - gFormula23 P' α) / α + s₁'
  have ht₃_diff : |t₃' - t₃₀| < m / 2 := by
    have heq : t₃' - t₃₀ =
        ((r₂' - P₀.r₂) - (s₁' - P₀.s₁) - (gFormula23 P' α - g₀)) / α + (s₁' - P₀.s₁) := by
      dsimp [t₃', t₃₀]; ring
    have hnum : |(r₂' - P₀.r₂) - (s₁' - P₀.s₁) - (gFormula23 P' α - g₀)| < 3 * (m / 8) :=
      (abs_sub _ _).trans_lt ((add_lt_add_of_le_of_lt (abs_sub _ _) hg_diff).trans_le (by linarith))
    have hdiv : |((r₂' - P₀.r₂) - (s₁' - P₀.s₁) - (gFormula23 P' α - g₀)) / α| < 3 * (m / 8) := by
      rw [abs_div, abs_of_pos hα0]
      exact (div_le_self (abs_nonneg _) hα).trans_lt hnum
    rw [heq]; exact (abs_add_le _ _).trans_lt (by linarith)
  obtain ⟨_, _⟩ := abs_lt.mp ht₃_diff
  refine ⟨P', rfl, rfl, rfl, rfl, ?_⟩
  rw [isMode23OrderParams_def, wFormula23_def]
  change P'.s₂ < gFormula23 P' α ∧ gFormula23 P' α < P'.r₁ ∧ P'.r₂ < 1 - gFormula23 P' α ∧
      1 - gFormula23 P' α < 1 ∧ 0 < P'.r₁ - gFormula23 P' α ∧
      P'.r₁ - gFormula23 P' α < P'.s₁ ∧ P'.s₁ < t₃' ∧ t₃' < P'.s₂ ∧
      P'.s₂ < 1 - (1 - gFormula23 P' α)
  rw [show 1 - (1 - gFormula23 P' α) = gFormula23 P' α by ring]
  rw [wFormula23_def] at h8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [P'] at * <;> linarith [P₀.s₂_pos]

/-! ### Wrapped Perturbed Mode 2:3 Trajectories and Event-Close Domain -/

/-- The mode $2:3$ PCS fixed point `(0, g, w, w)` on Poincaré coordinates `(d₀, d₁, d₂, m₂)`. -/
noncomputable def mode23FixedPoint (P : RegionParams) (α : ℝ) : Fin 4 → ℝ := fun k ↦
  match k with | 0 => 0 | 1 => gFormula23 P α | 2 => wFormula23 P α | 3 => wFormula23 P α

/-- Definitional unfolding of `mode23FixedPoint`. -/
theorem mode23FixedPoint_def (P : RegionParams) (α : ℝ) :
    mode23FixedPoint P α = fun k ↦ match k with
      | 0 => 0 | 1 => gFormula23 P α | 2 => wFormula23 P α | 3 => wFormula23 P α := by
  unfold mode23FixedPoint; rfl

@[simp] theorem mode23FixedPoint_zero (P : RegionParams) (α : ℝ) :
    mode23FixedPoint P α 0 = 0 := by unfold mode23FixedPoint; rfl

@[simp] theorem mode23FixedPoint_one (P : RegionParams) (α : ℝ) :
    mode23FixedPoint P α 1 = gFormula23 P α := by unfold mode23FixedPoint; rfl

@[simp] theorem mode23FixedPoint_two (P : RegionParams) (α : ℝ) :
    mode23FixedPoint P α 2 = wFormula23 P α := by unfold mode23FixedPoint; rfl

@[simp] theorem mode23FixedPoint_three (P : RegionParams) (α : ℝ) :
    mode23FixedPoint P α 3 = wFormula23 P α := by unfold mode23FixedPoint; rfl

/-- Piecewise-linear progression of a cluster entering $R$ before $t_1$ and leaving $R$ at
$t_{\mathrm{exit}}$ at phase $r_2$, moving at speed $\alpha$ on $[t_1, t_{\mathrm{exit}}]$. -/
noncomputable def piecewiseBoosted23 (α x₀ r₂ t₁ tExit t : ℝ) : ℝ :=
  if t ≤ t₁ then x₀ + t else if t ≤ tExit then α * (t - t₁) + t₁ + x₀ else (t - tExit) + r₂

/-- Definitional unfolding of `piecewiseBoosted23`. -/
theorem piecewiseBoosted23_def (α x₀ r₂ t₁ tExit t : ℝ) :
    piecewiseBoosted23 α x₀ r₂ t₁ tExit t =
      if t ≤ t₁ then x₀ + t
      else if t ≤ tExit then α * (t - t₁) + t₁ + x₀ else (t - tExit) + r₂ := by
  unfold piecewiseBoosted23; rfl

/-- Evaluation of `piecewiseBoosted23` before or at `t₁`. -/
theorem piecewiseBoosted23_of_le (α x₀ r₂ t₁ tExit t : ℝ) (hle : t ≤ t₁) :
    piecewiseBoosted23 α x₀ r₂ t₁ tExit t = x₀ + t := by
  rw [piecewiseBoosted23_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- Evaluation of `piecewiseBoosted23` on `(t₁, tExit]`. -/
theorem piecewiseBoosted23_of_lt_le (α x₀ r₂ t₁ tExit t : ℝ) (hlt : t₁ < t) (hle : t ≤ tExit) :
    piecewiseBoosted23 α x₀ r₂ t₁ tExit t = α * (t - t₁) + t₁ + x₀ := by
  rw [piecewiseBoosted23_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- Evaluation of `piecewiseBoosted23` after `tExit` (given `t₁ ≤ tExit`). -/
theorem piecewiseBoosted23_of_gt (α x₀ r₂ t₁ tExit t : ℝ) (hle : t₁ ≤ tExit) (hgt : tExit < t) :
    piecewiseBoosted23 α x₀ r₂ t₁ tExit t = (t - tExit) + r₂ := by
  rw [piecewiseBoosted23_def, ite_eq_right_iff.mpr fun h ↦ absurd h (hle.trans_lt hgt).not_ge]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge

/-- Wrapped perturbed mode $2:3$ trajectory under the fixed model ($\mathbf{C_f}$). -/
noncomputable def pertFixedTraj23 (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    ClusterState 2 3 :=
  let g := gFormula23 P α; let t₁ := P.s₁ - u 0
  let t₂ := (P.r₂ - P.s₁ + u 0 - g) / α + P.s₁ - u 0
  let t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0
  { daughter := fun i ↦ match i with
      | 0 => toIcoMod zero_lt_one 0 (u 0 + t)
      | 1 => piecewiseBoosted23 α (u 1) P.r₂ t₁ t₃ t
      | 2 => if t ≤ 1 - u 2 then u 2 + t else u 2 + t - 1
    mother := fun j ↦ match j with
      | 0 => piecewiseBoosted23 α g P.r₂ t₁ t₂ t | 1 => u 3 + t }

/-- Definitional unfolding of `pertFixedTraj23`. -/
theorem pertFixedTraj23_def (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    pertFixedTraj23 P α u t =
      { daughter := fun i ↦ match i with
          | 0 => toIcoMod zero_lt_one 0 (u 0 + t)
          | 1 => piecewiseBoosted23 α (u 1) P.r₂ (P.s₁ - u 0)
              ((P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0) t
          | 2 => if t ≤ 1 - u 2 then u 2 + t else u 2 + t - 1
        mother := fun j ↦ match j with
          | 0 => piecewiseBoosted23 α (gFormula23 P α) P.r₂ (P.s₁ - u 0)
              ((P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0) t
          | 1 => u 3 + t } := by unfold pertFixedTraj23; rfl

@[simp] theorem pertFixedTraj23_daughter_zero (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    (pertFixedTraj23 P α u t).daughter 0 = toIcoMod zero_lt_one 0 (u 0 + t) := by
  unfold pertFixedTraj23; rfl

@[simp] theorem pertFixedTraj23_daughter_one (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    (pertFixedTraj23 P α u t).daughter 1 = piecewiseBoosted23 α (u 1) P.r₂ (P.s₁ - u 0)
      ((P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0) t := by unfold pertFixedTraj23; rfl

@[simp] theorem pertFixedTraj23_daughter_two (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    (pertFixedTraj23 P α u t).daughter 2 =
      if t ≤ 1 - u 2 then u 2 + t else u 2 + t - 1 := by unfold pertFixedTraj23; rfl

@[simp] theorem pertFixedTraj23_mother_zero (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    (pertFixedTraj23 P α u t).mother 0 = piecewiseBoosted23 α (gFormula23 P α) P.r₂ (P.s₁ - u 0)
      ((P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0) t := by unfold pertFixedTraj23; rfl

@[simp] theorem pertFixedTraj23_mother_one (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    (pertFixedTraj23 P α u t).mother 1 = u 3 + t := by unfold pertFixedTraj23; rfl

/-- Wrapped perturbed mode $2:3$ trajectory under the switching model ($\mathbf{C_s}$). -/
noncomputable def pertSwitchingTraj23 (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    ClusterState 2 3 :=
  let g := gFormula23 P α; let t₁ := P.s₁ - u 0
  let t₂ := (P.r₂ - P.s₁ + u 0 - g) / α + P.s₁ - u 0
  let t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0
  { daughter := fun i ↦ match i with
      | 0 => toIcoMod zero_lt_one 0 (u 0 + t)
      | 1 => piecewiseBoosted23 α (u 1) P.r₂ t₁ t₃ t | 2 => u 2 + t
    mother := fun j ↦ match j with
      | 0 => piecewiseBoosted23 α g P.r₂ t₁ t₂ t
      | 1 => if t ≤ 1 - u 3 then u 3 + t else u 3 + t - 1 }

/-- Definitional unfolding of `pertSwitchingTraj23`. -/
theorem pertSwitchingTraj23_def (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) (t : ℝ) :
    pertSwitchingTraj23 P α u t =
      { daughter := fun i ↦ match i with
          | 0 => toIcoMod zero_lt_one 0 (u 0 + t)
          | 1 => piecewiseBoosted23 α (u 1) P.r₂ (P.s₁ - u 0)
              ((P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0) t
          | 2 => u 2 + t
        mother := fun j ↦ match j with
          | 0 => piecewiseBoosted23 α (gFormula23 P α) P.r₂ (P.s₁ - u 0)
              ((P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0) t
          | 1 => if t ≤ 1 - u 3 then u 3 + t else u 3 + t - 1 } := by
  unfold pertSwitchingTraj23; rfl

@[simp] theorem pertSwitchingTraj23_daughter_zero (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ)
    (t : ℝ) : (pertSwitchingTraj23 P α u t).daughter 0 = toIcoMod zero_lt_one 0 (u 0 + t) := by
  unfold pertSwitchingTraj23; rfl

@[simp] theorem pertSwitchingTraj23_daughter_one (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ)
    (t : ℝ) : (pertSwitchingTraj23 P α u t).daughter 1 = piecewiseBoosted23 α (u 1) P.r₂
      (P.s₁ - u 0) ((P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0) t := by
  unfold pertSwitchingTraj23; rfl

@[simp] theorem pertSwitchingTraj23_daughter_two (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ)
    (t : ℝ) : (pertSwitchingTraj23 P α u t).daughter 2 = u 2 + t := by
  unfold pertSwitchingTraj23; rfl

@[simp] theorem pertSwitchingTraj23_mother_zero (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ)
    (t : ℝ) : (pertSwitchingTraj23 P α u t).mother 0 = piecewiseBoosted23 α (gFormula23 P α) P.r₂
      (P.s₁ - u 0) ((P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0) t := by
  unfold pertSwitchingTraj23; rfl

@[simp] theorem pertSwitchingTraj23_mother_one (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ)
    (t : ℝ) : (pertSwitchingTraj23 P α u t).mother 1 =
      if t ≤ 1 - u 3 then u 3 + t else u 3 + t - 1 := by unfold pertSwitchingTraj23; rfl

/-- One-cycle Mode $2:3$ trajectory on $[0, g]$ starting from `mode23FixedPoint P α`. -/
noncomputable def pcsCycle23 (P : RegionParams) (α : ℝ) : ℝ → ClusterState 2 3 :=
  pertFixedTraj23 P α (mode23FixedPoint P α)

/-- Definitional unfolding of `pcsCycle23`. -/
theorem pcsCycle23_def (P : RegionParams) (α : ℝ) :
    pcsCycle23 P α = pertFixedTraj23 P α (mode23FixedPoint P α) := by unfold pcsCycle23; rfl

/-- Pointwise evaluation of `pcsCycle23`. -/
theorem pcsCycle23_apply (P : RegionParams) (α t : ℝ) :
    pcsCycle23 P α t = pertFixedTraj23 P α (mode23FixedPoint P α) t := by unfold pcsCycle23; rfl

/-- Periodic global Mode $2:3$ trajectory on $\mathbb{R}$ extending `pcsCycle23`. -/
noncomputable def pcsTraj23 (P : RegionParams) (α t : ℝ) : ClusterState 2 3 :=
  if hg : 0 < gFormula23 P α then periodicClusterExtend (gFormula23 P α) hg (pcsCycle23 P α) t
  else pcsCycle23 P α t

/-- Definitional unfolding of `pcsTraj23`. -/
theorem pcsTraj23_def (P : RegionParams) (α t : ℝ) :
    pcsTraj23 P α t =
      if hg : 0 < gFormula23 P α then periodicClusterExtend (gFormula23 P α) hg (pcsCycle23 P α) t
      else pcsCycle23 P α t := by unfold pcsTraj23; rfl

/-- When $0 < \mathrm{gFormula23}\; P\; \alpha$, `pcsTraj23` equals `periodicClusterExtend`. -/
theorem pcsTraj23_eq_periodicClusterExtend (P : RegionParams) (α : ℝ)
    (hg : 0 < gFormula23 P α) :
    pcsTraj23 P α = periodicClusterExtend (gFormula23 P α) hg (pcsCycle23 P α) := by
  funext t; rw [pcsTraj23_def]; split_ifs; rfl

/-- Open event-close domain `IsPerturbed23Domain P α u` in $\Sigma = \{M_1 = g\}$ ensuring
$\mathbf{r_1 s_1 r_2 s_2 1}$ event order with $|d_2 - m_2| < \min(s_1, 1/2)$. -/
def IsPerturbed23Domain (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) : Prop :=
  let g := gFormula23 P α; let t₁ := P.s₁ - u 0
  let t₂ := (P.r₂ - P.s₁ + u 0 - g) / α + P.s₁ - u 0
  let t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0; let t₄ := P.s₂ - u 0
  P.s₂ < g ∧ g < P.r₁ ∧ -(1 - P.r₂) < u 0 ∧ u 0 < P.s₁ ∧ P.s₂ < u 1 ∧ u 1 < P.r₁ ∧
  P.r₁ - u 1 < t₁ ∧ P.r₁ - g < t₁ ∧ t₁ < t₂ ∧ t₁ < t₃ ∧ t₂ < t₄ ∧ t₃ < t₄ ∧
  P.r₂ < u 2 ∧ u 2 < 1 ∧ P.r₂ < u 3 ∧ u 3 < 1 ∧ t₄ < 1 - u 3 ∧ t₄ < 1 - u 2 ∧
  u 0 + max (1 - u 3) (1 - u 2) < P.r₁ ∧ |u 2 - u 3| < min P.s₁ (1 / 2)

/-- Definitional unfolding of `IsPerturbed23Domain`. -/
theorem isPerturbed23Domain_def (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    IsPerturbed23Domain P α u =
      (P.s₂ < gFormula23 P α ∧ gFormula23 P α < P.r₁ ∧ -(1 - P.r₂) < u 0 ∧ u 0 < P.s₁ ∧
      P.s₂ < u 1 ∧ u 1 < P.r₁ ∧ P.r₁ - u 1 < P.s₁ - u 0 ∧ P.r₁ - gFormula23 P α < P.s₁ - u 0 ∧
      P.s₁ - u 0 < (P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0 ∧
      P.s₁ - u 0 < (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0 ∧
      (P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0 < P.s₂ - u 0 ∧
      (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0 < P.s₂ - u 0 ∧
      P.r₂ < u 2 ∧ u 2 < 1 ∧ P.r₂ < u 3 ∧ u 3 < 1 ∧ P.s₂ - u 0 < 1 - u 3 ∧
      P.s₂ - u 0 < 1 - u 2 ∧ u 0 + max (1 - u 3) (1 - u 2) < P.r₁ ∧
      |u 2 - u 3| < min P.s₁ (1 / 2)) := by unfold IsPerturbed23Domain; rfl

/-- Characterization of `IsPerturbed23Domain`. -/
@[grind =]
theorem isPerturbed23Domain_iff {P : RegionParams} {α : ℝ} {u : Fin 4 → ℝ} :
    IsPerturbed23Domain P α u ↔
      (P.s₂ < gFormula23 P α ∧ gFormula23 P α < P.r₁ ∧ -(1 - P.r₂) < u 0 ∧ u 0 < P.s₁ ∧
      P.s₂ < u 1 ∧ u 1 < P.r₁ ∧ P.r₁ - u 1 < P.s₁ - u 0 ∧ P.r₁ - gFormula23 P α < P.s₁ - u 0 ∧
      P.s₁ - u 0 < (P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0 ∧
      P.s₁ - u 0 < (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0 ∧
      (P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0 < P.s₂ - u 0 ∧
      (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0 < P.s₂ - u 0 ∧
      P.r₂ < u 2 ∧ u 2 < 1 ∧ P.r₂ < u 3 ∧ u 3 < 1 ∧ P.s₂ - u 0 < 1 - u 3 ∧
      P.s₂ - u 0 < 1 - u 2 ∧ u 0 + max (1 - u 3) (1 - u 2) < P.r₁ ∧
      |u 2 - u 3| < min P.s₁ (1 / 2)) := by rw [isPerturbed23Domain_def]

/-- Whenever `IsMode23OrderParams P α`, `mode23FixedPoint P α` belongs to
`IsPerturbed23Domain P α`. -/
theorem mode23FixedPoint_mem_isPerturbed23Domain {P : RegionParams} {α : ℝ}
    (hOrd : IsMode23OrderParams P α) :
    IsPerturbed23Domain P α (mode23FixedPoint P α) := by
  rw [isMode23OrderParams_def] at hOrd
  rcases hOrd with ⟨hs₂g, hgr₁, hr₂w, hw1, _, hr₁g_s₁, hs₁_t₃, ht₃_s₂, _⟩
  rw [isPerturbed23Domain_def]
  simp only [mode23FixedPoint_zero, mode23FixedPoint_one, mode23FixedPoint_two,
    mode23FixedPoint_three, sub_zero, add_zero, sub_self, abs_zero, max_self]
  have h1w : 1 - wFormula23 P α = gFormula23 P α := by rw [wFormula23_def]; ring
  refine ⟨hs₂g, hgr₁, by linarith [P.r₂_lt_one], P.s₁_pos, hs₂g, hgr₁, hr₁g_s₁, hr₁g_s₁,
    hs₁_t₃, hs₁_t₃, ht₃_s₂, ht₃_s₂, hr₂w, hw1, hr₂w, hw1, ?_, ?_, ?_,
    lt_min P.s₁_pos (by norm_num)⟩ <;> linarith

/-- The perturbed domain `{u | IsPerturbed23Domain P α u}` is open in `Fin 4 → ℝ`. -/
theorem isOpen_isPerturbed23Domain (P : RegionParams) (α : ℝ) :
    IsOpen {u : Fin 4 → ℝ | IsPerturbed23Domain P α u} := by
  by_cases hg : P.s₂ < gFormula23 P α ∧ gFormula23 P α < P.r₁
  · have hc0 : Continuous (fun u : Fin 4 → ℝ ↦ u 0) := continuous_apply 0
    have hc1 : Continuous (fun u : Fin 4 → ℝ ↦ u 1) := continuous_apply 1
    have hc2 : Continuous (fun u : Fin 4 → ℝ ↦ u 2) := continuous_apply 2
    have hc3 : Continuous (fun u : Fin 4 → ℝ ↦ u 3) := continuous_apply 3
    have ht1 : Continuous (fun u : Fin 4 → ℝ ↦ P.s₁ - u 0) := continuous_const.sub hc0
    have ht2 : Continuous (fun u : Fin 4 → ℝ ↦
        (P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0) :=
      ((((continuous_const.add hc0).sub continuous_const).div_const α).add
        continuous_const).sub hc0
    have ht3 : Continuous (fun u : Fin 4 → ℝ ↦
        (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0) :=
      ((((continuous_const.add hc0).sub hc1).div_const α).add continuous_const).sub hc0
    have ht4 : Continuous (fun u : Fin 4 → ℝ ↦ P.s₂ - u 0) := continuous_const.sub hc0
    simp only [isPerturbed23Domain_def, hg.1, hg.2, true_and, Set.ofPred_and]
    refine (isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter ((isOpen_lt hc1 continuous_const).inter
      ((isOpen_lt (continuous_const.sub hc1) ht1).inter ((isOpen_lt continuous_const ht1).inter
      ((isOpen_lt ht1 ht2).inter ((isOpen_lt ht1 ht3).inter ((isOpen_lt ht2 ht4).inter
      ((isOpen_lt ht3 ht4).inter ((isOpen_lt continuous_const hc2).inter
      ((isOpen_lt hc2 continuous_const).inter ((isOpen_lt continuous_const hc3).inter
      ((isOpen_lt hc3 continuous_const).inter ((isOpen_lt ht4 (continuous_const.sub hc3)).inter
      ((isOpen_lt ht4 (continuous_const.sub hc2)).inter
      ((isOpen_lt (hc0.add ((continuous_const.sub hc3).max (continuous_const.sub hc2)))
        continuous_const).inter (isOpen_lt (hc2.sub hc3).abs continuous_const)))))))))))))))))
  · have hemp : {u : Fin 4 → ℝ | IsPerturbed23Domain P α u} = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]
      intro hu; change IsPerturbed23Domain P α u at hu
      rw [isPerturbed23Domain_def] at hu; exact hg ⟨hu.1, hu.2.1⟩
    rw [hemp]; exact isOpen_empty

/-- Existence of a positive ball around `mode23FixedPoint P α` inside `IsPerturbed23Domain P α`. -/
theorem exists_pos_ball_subset_isPerturbed23Domain {P : RegionParams} {α : ℝ}
    (hOrd : IsMode23OrderParams P α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin 4 → ℝ, (∀ k : Fin 4, |u k - mode23FixedPoint P α k| < δ) →
      IsPerturbed23Domain P α u := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_isPerturbed23Domain P α)
    (mode23FixedPoint P α) (mode23FixedPoint_mem_isPerturbed23Domain hOrd)
  refine ⟨δ, hδ_pos, fun u hu ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
  intro k; simpa [Real.dist_eq] using hu k

/-! ### ODE Verification for Perturbed Trajectories and `pcsCycle23` -/

private lemma piecewiseBoosted23_continuous {α : ℝ} (x₀ : ℝ) {r₂ t₁ tExit : ℝ} (hα : α ≠ 0)
    (hle : t₁ ≤ tExit) (hExit : tExit = (r₂ - t₁ - x₀) / α + t₁) :
    Continuous (piecewiseBoosted23 α x₀ r₂ t₁ tExit) := by
  have h1 : x₀ + t₁ = α * (t₁ - t₁) + t₁ + x₀ := by ring
  have h2 : α * (tExit - t₁) + t₁ + x₀ = (tExit - tExit) + r₂ := by
    rw [hExit]; field_simp; ring
  have hc_inner : Continuous (fun t ↦ if t ≤ tExit then α * (t - t₁) + t₁ + x₀
      else (t - tExit) + r₂) :=
    Continuous.if (fun t ht ↦ by
      rw [show {x : ℝ | x ≤ tExit} = Set.Iic tExit from rfl, frontier_Iic] at ht
      simp only [Set.mem_singleton_iff] at ht; subst ht; exact h2) (by fun_prop) (by fun_prop)
  refine Continuous.if (fun t ht ↦ ?_) (by fun_prop) hc_inner
  rw [show {x : ℝ | x ≤ t₁} = Set.Iic t₁ from rfl, frontier_Iic] at ht
  simp only [Set.mem_singleton_iff] at ht; subst ht
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; exact h1

private lemma piecewiseBoosted23_hasDerivAt {α x₀ r₂ t₁ tExit t : ℝ}
    (ht1 : t ≠ t₁) (ht2 : t ≠ tExit) (hle : t₁ ≤ tExit) :
    HasDerivAt (piecewiseBoosted23 α x₀ r₂ t₁ tExit)
      (if t < t₁ then 1 else if t < tExit then α else 1) t := by
  rcases lt_trichotomy t t₁ with hlt1 | rfl | hgt1
  · have hev : piecewiseBoosted23 α x₀ r₂ t₁ tExit =ᶠ[nhds t] (fun s ↦ x₀ + s) := by
      filter_upwards [Iio_mem_nhds hlt1] with s hs
      exact piecewiseBoosted23_of_le α x₀ r₂ t₁ tExit s hs.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
    exact (by simpa using (hasDerivAt_id t).const_add x₀ :
      HasDerivAt (fun s ↦ x₀ + s) 1 t).congr_of_eventuallyEq hev
  · exact absurd rfl ht1
  · rcases lt_trichotomy t tExit with hlt2 | rfl | hgt2
    · have hev : piecewiseBoosted23 α x₀ r₂ t₁ tExit =ᶠ[nhds t]
          (fun s ↦ α * (s - t₁) + t₁ + x₀) := by
        filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
        exact piecewiseBoosted23_of_lt_le α x₀ r₂ t₁ tExit s hs.1 hs.2.le
      have hd : HasDerivAt (fun s ↦ α * (s - t₁) + t₁ + x₀) α t := by
        simpa using (((hasDerivAt_id t).sub_const t₁).const_mul α).add_const t₁ |>.add_const x₀
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt1.not_gt,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h]
      exact hd.congr_of_eventuallyEq hev
    · exact absurd rfl ht2
    · have hev : piecewiseBoosted23 α x₀ r₂ t₁ tExit =ᶠ[nhds t] (fun s ↦ (s - tExit) + r₂) := by
        filter_upwards [Ioi_mem_nhds hgt2] with s hs
        exact piecewiseBoosted23_of_gt α x₀ r₂ t₁ tExit s hle hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt1.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt2.not_gt]
      exact (by simpa using ((hasDerivAt_id t).sub_const tExit).add_const r₂ :
        HasDerivAt (fun s ↦ (s - tExit) + r₂) 1 t).congr_of_eventuallyEq hev

private lemma piecewiseBoosted23_mem_responsiveRegion
    {P : RegionParams} {α x₀ t₁ tExit t : ℝ}
    (hα : 0 < α) (hx₀_r₁ : P.r₁ - x₀ < t₁) (hExit : tExit = (P.r₂ - t₁ - x₀) / α + t₁)
    (ht_lo : t₁ < t) (ht_hi : t < tExit) :
    piecewiseBoosted23 α x₀ P.r₂ t₁ tExit t ∈ P.responsiveRegion := by
  rw [piecewiseBoosted23_of_lt_le α x₀ P.r₂ t₁ tExit t ht_lo ht_hi.le]
  have hmul : α * (t - t₁) < α * (tExit - t₁) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right ht_hi t₁) hα
  have heq : α * (tExit - t₁) + t₁ + x₀ = P.r₂ := by
    rw [hExit]; field_simp [hα.ne']; ring
  exact ⟨by linarith [mul_pos hα (sub_pos.mpr ht_lo)], by linarith⟩

private lemma toIcoMod_add_eval {d₀ s : ℝ} (hlo : -1 < d₀ + s) (hhi : d₀ + s < 1) :
    toIcoMod zero_lt_one 0 (d₀ + s) = if s < -d₀ then d₀ + s + 1 else d₀ + s := by
  split_ifs with h
  · rw [← toIcoMod_add_right zero_lt_one 0 (d₀ + s),
      (toIcoMod_eq_self (hp := zero_lt_one)).mpr]
    rw [zero_add]; exact ⟨by linarith, by linarith⟩
  · rw [(toIcoMod_eq_self (hp := zero_lt_one)).mpr]
    rw [zero_add]; exact ⟨by linarith, hhi⟩

private lemma pertTraj23_ode_core {P : RegionParams} {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P (alpha23 ρ) u)
    {X : ℝ → ClusterState 2 3} {tEnd t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) tEnd)
    (htEnd_le : tEnd ≤ max (1 - u 3) (1 - u 2))
    (ht_ne0 : t ≠ -u 0) (ht_ne1 : t ≠ P.s₁ - u 0)
    (ht_ne2 : t ≠ (P.r₂ - P.s₁ + u 0 - gFormula23 P (alpha23 ρ)) / alpha23 ρ + P.s₁ - u 0)
    (ht_ne3 : t ≠ (P.r₂ - P.s₁ + u 0 - u 1) / alpha23 ρ + P.s₁ - u 0)
    (hD0 : ∀ s, (X s).daughter 0 = toIcoMod zero_lt_one 0 (u 0 + s))
    (hD1 : ∀ s, (X s).daughter 1 = piecewiseBoosted23 (alpha23 ρ) (u 1) P.r₂ (P.s₁ - u 0)
      ((P.r₂ - P.s₁ + u 0 - u 1) / alpha23 ρ + P.s₁ - u 0) s)
    (hM0 : ∀ s, (X s).mother 0 = piecewiseBoosted23 (alpha23 ρ) (gFormula23 P (alpha23 ρ)) P.r₂
      (P.s₁ - u 0)
      ((P.r₂ - P.s₁ + u 0 - gFormula23 P (alpha23 ρ)) / alpha23 ρ + P.s₁ - u 0) s)
    (hD2_der : HasDerivAt (fun s ↦ (X s).daughter 2) 1 t)
    (hM1_der : HasDerivAt (fun s ↦ (X s).mother 1) 1 t)
    (hD2_notS : (X t).daughter 2 ∉ P.signalingRegion)
    (hD2_notR : (X t).daughter 2 ∉ P.responsiveRegion)
    (hM1_notS : (X t).mother 1 ∉ P.signalingRegion)
    (hM1_notR : (X t).mother 1 ∉ P.responsiveRegion) :
    (∀ i : Fin 3, HasDerivAt (fun s ↦ (X s).daughter i)
      (clusterPointVelocity P ρ (X t) ((X t).daughter i)) t) ∧
    (∀ j : Fin 2, HasDerivAt (fun s ↦ (X s).mother j)
      (clusterPointVelocity P ρ (X t) ((X t).mother j)) t) := by
  set α := alpha23 ρ; set g := gFormula23 P α
  set t₁ := P.s₁ - u 0; set t₂ := (P.r₂ - P.s₁ + u 0 - g) / α + P.s₁ - u 0
  set t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0
  have hα_pos : 0 < α := alpha23_pos hρ
  rw [isPerturbed23Domain_def] at hu
  rcases hu with ⟨_, _, hlo_d₀, _, hs₂_d₁, _, hr₁d₁_t₁, hr₁g_t₁,
    ht₁₂, ht₁₃, ht₂₄, ht₃₄, _, _, _, _, _, _, hd₀_end, _⟩
  have ht_hi_end : t < max (1 - u 3) (1 - u 2) := ht.2.trans_le htEnd_le
  have hD0_val : ∀ s ∈ Set.Ioo 0 tEnd,
      (X s).daughter 0 = if s < -u 0 then u 0 + s + 1 else u 0 + s := fun s hs ↦ by
    rw [hD0]
    exact toIcoMod_add_eval (by linarith [P.r₂_pos, hs.1])
      (by linarith [P.r₁_lt_one, hs.2.trans_le htEnd_le])
  have hD0_deriv : HasDerivAt (fun s ↦ (X s).daughter 0) 1 t := by
    have hc : HasDerivAt (fun s ↦ if t < -u 0 then u 0 + s + 1 else u 0 + s) 1 t := by
      split_ifs <;> simpa using ((hasDerivAt_id t).const_add (u 0)).add_const (1 : ℝ)
    refine hc.congr_of_eventuallyEq ?_
    rcases lt_or_gt_of_ne ht_ne0 with hlt | hgt
    · filter_upwards [Ioo_mem_nhds ht.1 (lt_min hlt ht.2)] with s hs
      rw [hD0_val s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans_le (min_le_left _ _)) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    · filter_upwards [Ioo_mem_nhds (max_lt_iff.mpr ⟨ht.1, hgt⟩) ht.2] with s hs
      rw [hD0_val s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h ((le_max_right _ _).trans_lt hs.1).not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt]
  have hD1_deriv : HasDerivAt (fun s ↦ (X s).daughter 1)
      (if t < t₁ then 1 else if t < t₃ then α else 1) t := by
    rw [show (fun s ↦ (X s).daughter 1) = piecewiseBoosted23 α (u 1) P.r₂ t₁ t₃ from
      funext hD1]
    exact piecewiseBoosted23_hasDerivAt ht_ne1 ht_ne3 ht₁₃.le
  have hM0_deriv : HasDerivAt (fun s ↦ (X s).mother 0)
      (if t < t₁ then 1 else if t < t₂ then α else 1) t := by
    rw [show (fun s ↦ (X s).mother 0) = piecewiseBoosted23 α g P.r₂ t₁ t₂ from funext hM0]
    exact piecewiseBoosted23_hasDerivAt ht_ne1 ht_ne2 ht₁₂.le
  have hD0_notR : (X t).daughter 0 ∉ P.responsiveRegion := by
    rw [hD0_val t ht, RegionParams.mem_responsiveRegion_iff, not_and_or]
    split_ifs with h
    · exact Or.inr (not_le.mpr (by linarith [ht.1]))
    · exact Or.inl (not_le.mpr (by linarith [ht_hi_end]))
  have hD1_gt_s₂ : P.s₂ < (X t).daughter 1 := by
    rw [hD1, piecewiseBoosted23_def]
    split_ifs with h1 h2
    · linarith [ht.1]
    · linarith [mul_nonneg hα_pos.le (by linarith : 0 ≤ t - t₁)]
    · linarith [P.s₂_lt_r₂, show t₃ < t by linarith]
  have hM0_gt_s₂ : P.s₂ < (X t).mother 0 := by
    rw [hM0, piecewiseBoosted23_def]
    split_ifs with h1 h2
    · linarith [ht.1]
    · linarith [mul_nonneg hα_pos.le (by linarith : 0 ≤ t - t₁)]
    · linarith [P.s₂_lt_r₂, show t₂ < t by linarith]
  have hI_eq : clusterSignalingFraction P (X t) =
      if t₁ < t ∧ t ≤ P.s₂ - u 0 then 1 / 5 else 0 := by
    split_ifs with hS
    · have h0_S : (X t).daughter 0 ∈ P.signalingRegion := by
        rw [hD0_val t ht, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [P.s₁_pos, hS.1]),
          RegionParams.mem_signalingRegion_iff]
        exact ⟨by linarith [hS.1], by linarith [hS.2]⟩
      have h := clusterSignalingFraction_eq_one_div_of_unique_daughter P (X t) 0 h0_S
        (fun i hi ↦ by
          rcases fin3_eq_cases i with rfl | rfl | rfl
          · exact absurd rfl hi
          · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
            exact Or.inr (not_le.mpr hD1_gt_s₂)
          · exact hD2_notS)
        (fun j ↦ by
          rcases fin2_eq_cases j with rfl | rfl
          · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
            exact Or.inr (not_le.mpr hM0_gt_s₂)
          · exact hM1_notS)
      norm_num at h; exact h
    · have h0_notS : (X t).daughter 0 ∉ P.signalingRegion := by
        rw [hD0_val t ht, RegionParams.mem_signalingRegion_iff, not_and_or]
        split_ifs with hlt0
        · exact Or.inr (not_le.mpr (by linarith [P.s₂_lt_r₂, ht.1]))
        · rcases lt_or_gt_of_ne ht_ne1 with hlt1 | hgt1
          · exact Or.inl (not_le.mpr (by linarith))
          · exact Or.inr (not_le.mpr (by linarith [lt_of_not_ge fun hle ↦ hS ⟨hgt1, hle⟩]))
      refine clusterSignalingFraction_eq_zero_of_notMem P (X t) (fun i ↦ ?_) (fun j ↦ ?_)
      · rcases fin3_eq_cases i with rfl | rfl | rfl
        · exact h0_notS
        · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr hD1_gt_s₂)
        · exact hD2_notS
      · rcases fin2_eq_cases j with rfl | rfl
        · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr hM0_gt_s₂)
        · exact hM1_notS
  have hv1 : clusterPointVelocity P ρ (X t) ((X t).daughter 1) =
      if t < t₁ then 1 else if t < t₃ then α else 1 := by
    rcases lt_trichotomy t t₁ with hlt1 | rfl | hgt1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
      by_cases hR : (X t).daughter 1 ∈ P.responsiveRegion
      · rw [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR, hI_eq,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hlt1.not_gt, hρ.map_zero, add_zero]
      · exact clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hR
    · exact absurd rfl ht_ne1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt1.not_gt]
      rcases lt_trichotomy t t₃ with hlt3 | rfl | hgt3
      · have hR : (X t).daughter 1 ∈ P.responsiveRegion := by
          rw [hD1]; exact piecewiseBoosted23_mem_responsiveRegion hα_pos hr₁d₁_t₁
            (by dsimp [t₁, t₃]; ring) hgt1 hlt3
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt3 h,
          clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR, hI_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt1, (hlt3.trans ht₃₄).le⟩ h]
        exact alpha23_def ρ
      · exact absurd rfl ht_ne3
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt3.not_gt]
        exact clusterPointVelocity_of_notMem_responsiveRegion P ρ _ (by
          rw [hD1, piecewiseBoosted23_of_gt α (u 1) P.r₂ t₁ t₃ t ht₁₃.le hgt3,
            RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr (by linarith)))
  have hvm0 : clusterPointVelocity P ρ (X t) ((X t).mother 0) =
      if t < t₁ then 1 else if t < t₂ then α else 1 := by
    rcases lt_trichotomy t t₁ with hlt1 | rfl | hgt1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
      by_cases hR : (X t).mother 0 ∈ P.responsiveRegion
      · rw [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR, hI_eq,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hlt1.not_gt, hρ.map_zero, add_zero]
      · exact clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hR
    · exact absurd rfl ht_ne1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt1.not_gt]
      rcases lt_trichotomy t t₂ with hlt2 | rfl | hgt2
      · have hR : (X t).mother 0 ∈ P.responsiveRegion := by
          rw [hM0]; exact piecewiseBoosted23_mem_responsiveRegion hα_pos hr₁g_t₁
            (by dsimp [t₁, t₂]; ring) hgt1 hlt2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h,
          clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR, hI_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt1, (hlt2.trans ht₂₄).le⟩ h]
        exact alpha23_def ρ
      · exact absurd rfl ht_ne2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt2.not_gt]
        exact clusterPointVelocity_of_notMem_responsiveRegion P ρ _ (by
          rw [hM0, piecewiseBoosted23_of_gt α g P.r₂ t₁ t₂ t ht₁₂.le hgt2,
            RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr (by linarith)))
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases fin3_eq_cases i with rfl | rfl | rfl
    · rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hD0_notR]
    · rwa [hv1]
    · rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hD2_notR]
  · rcases fin2_eq_cases j with rfl | rfl
    · rwa [hvm0]
    · rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hM1_notR]

private lemma piecewise_wrap_hasDerivAt {a c t : ℝ} (hne : t ≠ c) :
    HasDerivAt (fun s ↦ if s ≤ c then a + s else a + s - 1) 1 t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (by simpa using (hasDerivAt_id t).const_add a :
        HasDerivAt (fun s ↦ a + s) 1 t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
  · refine (by simpa using ((hasDerivAt_id t).const_add a).sub_const 1 :
        HasDerivAt (fun s ↦ a + s - 1) 1 t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hs.not_ge

/-- ODE verification for `pertFixedTraj23` on `(0, 1 - u 3) \ {-u 0, t₁, t₂, t₃, 1 - u 2}`. -/
theorem pertFixedTraj23_ode {P : RegionParams} {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P (alpha23 ρ) u) :
    let α := alpha23 ρ; let g := gFormula23 P α; let t₁ := P.s₁ - u 0
    let t₂ := (P.r₂ - P.s₁ + u 0 - g) / α + P.s₁ - u 0
    let t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0
    ∀ t ∈ Set.Ioo (0 : ℝ) (1 - u 3), t ∉ ({-u 0, t₁, t₂, t₃, 1 - u 2} : Finset ℝ) →
      (∀ i : Fin 3, HasDerivAt (fun s ↦ (pertFixedTraj23 P α u s).daughter i)
        (clusterPointVelocity P ρ (pertFixedTraj23 P α u t)
          ((pertFixedTraj23 P α u t).daughter i)) t) ∧
      (∀ j : Fin 2, HasDerivAt (fun s ↦ (pertFixedTraj23 P α u s).mother j)
        (clusterPointVelocity P ρ (pertFixedTraj23 P α u t)
          ((pertFixedTraj23 P α u t).mother j)) t) := by
  intro α g t₁ t₂ t₃ t ht htE
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE
  rcases htE with ⟨ht0, ht1, ht2, ht3, htW⟩
  have hu' := hu; rw [isPerturbed23Domain_def] at hu'
  have h23 : u 2 - u 3 < P.s₁ :=
    (abs_lt.mp (hu'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans_le (min_le_left _ _))).2
  have hr₂_d₂ : P.r₂ < u 2 := hu'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr₂_m₂ : P.r₂ < u 3 := hu'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine pertTraj23_ode_core hρ hu ht (le_max_left _ _) ht0 ht1 ht2 ht3
    (fun s ↦ pertFixedTraj23_daughter_zero P α u s)
    (fun s ↦ pertFixedTraj23_daughter_one P α u s)
    (fun s ↦ pertFixedTraj23_mother_zero P α u s)
    (by simpa [pertFixedTraj23_daughter_two] using piecewise_wrap_hasDerivAt htW)
    (by simpa using (hasDerivAt_id t).const_add (u 3)) ?_ ?_ ?_ ?_
  · rw [pertFixedTraj23_daughter_two, RegionParams.mem_signalingRegion_iff, not_and_or]
    split_ifs
    · exact Or.inr (not_le.mpr (by linarith [P.s₂_lt_r₂, ht.1]))
    · exact Or.inl (not_le.mpr (by linarith [ht.2]))
  · rw [pertFixedTraj23_daughter_two, RegionParams.mem_responsiveRegion_iff, not_and_or]
    split_ifs
    · exact Or.inr (not_le.mpr (by linarith [ht.1]))
    · exact Or.inl (not_le.mpr (by linarith [P.s₁_lt_r₁, ht.2]))
  · rw [pertFixedTraj23_mother_one, RegionParams.mem_signalingRegion_iff, not_and_or]
    exact Or.inr (not_le.mpr (by linarith [P.s₂_lt_r₂, ht.1]))
  · rw [pertFixedTraj23_mother_one, RegionParams.mem_responsiveRegion_iff, not_and_or]
    exact Or.inr (not_le.mpr (by linarith [ht.1]))

/-- ODE verification for `pertSwitchingTraj23` on `(0, 1 - u 2) \ {-u 0, t₁, t₂, t₃, 1 - u 3}`. -/
theorem pertSwitchingTraj23_ode {P : RegionParams} {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P (alpha23 ρ) u) :
    let α := alpha23 ρ; let g := gFormula23 P α; let t₁ := P.s₁ - u 0
    let t₂ := (P.r₂ - P.s₁ + u 0 - g) / α + P.s₁ - u 0
    let t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0
    ∀ t ∈ Set.Ioo (0 : ℝ) (1 - u 2), t ∉ ({-u 0, t₁, t₂, t₃, 1 - u 3} : Finset ℝ) →
      (∀ i : Fin 3, HasDerivAt (fun s ↦ (pertSwitchingTraj23 P α u s).daughter i)
        (clusterPointVelocity P ρ (pertSwitchingTraj23 P α u t)
          ((pertSwitchingTraj23 P α u t).daughter i)) t) ∧
      (∀ j : Fin 2, HasDerivAt (fun s ↦ (pertSwitchingTraj23 P α u s).mother j)
        (clusterPointVelocity P ρ (pertSwitchingTraj23 P α u t)
          ((pertSwitchingTraj23 P α u t).mother j)) t) := by
  intro α g t₁ t₂ t₃ t ht htE
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE
  rcases htE with ⟨ht0, ht1, ht2, ht3, htW⟩
  have hu' := hu; rw [isPerturbed23Domain_def] at hu'
  have h32 : -(P.s₁ : ℝ) < u 2 - u 3 :=
    (abs_lt.mp (hu'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans_le (min_le_left _ _))).1
  have hr₂_d₂ : P.r₂ < u 2 := hu'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr₂_m₂ : P.r₂ < u 3 := hu'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine pertTraj23_ode_core hρ hu ht (le_max_right _ _) ht0 ht1 ht2 ht3
    (fun s ↦ pertSwitchingTraj23_daughter_zero P α u s)
    (fun s ↦ pertSwitchingTraj23_daughter_one P α u s)
    (fun s ↦ pertSwitchingTraj23_mother_zero P α u s)
    (by simpa using (hasDerivAt_id t).const_add (u 2))
    (by simpa [pertSwitchingTraj23_mother_one] using piecewise_wrap_hasDerivAt htW) ?_ ?_ ?_ ?_
  · rw [pertSwitchingTraj23_daughter_two, RegionParams.mem_signalingRegion_iff, not_and_or]
    exact Or.inr (not_le.mpr (by linarith [P.s₂_lt_r₂, ht.1]))
  · rw [pertSwitchingTraj23_daughter_two, RegionParams.mem_responsiveRegion_iff, not_and_or]
    exact Or.inr (not_le.mpr (by linarith [ht.1]))
  · rw [pertSwitchingTraj23_mother_one, RegionParams.mem_signalingRegion_iff, not_and_or]
    split_ifs
    · exact Or.inr (not_le.mpr (by linarith [P.s₂_lt_r₂, ht.1]))
    · exact Or.inl (not_le.mpr (by linarith [ht.2]))
  · rw [pertSwitchingTraj23_mother_one, RegionParams.mem_responsiveRegion_iff, not_and_or]
    split_ifs
    · exact Or.inr (not_le.mpr (by linarith [ht.1]))
    · exact Or.inl (not_le.mpr (by linarith [P.s₁_lt_r₁, ht.2]))

/-- The unperturbed cycle `pcsCycle23 P (alpha23 ρ)` is a full piecewise-smooth
`IsClusterODESolutionOn` on `[0, gFormula23 P (alpha23 ρ)]`. -/
theorem pcsCycle23_isClusterODESolutionOn {P : RegionParams} {ρ : ℝ → ℝ}
    (hρ : IsPositiveFeedback ρ) (hOrd : IsMode23OrderParams P (alpha23 ρ)) :
    IsClusterODESolutionOn P ρ (pcsCycle23 P (alpha23 ρ)) 0 (gFormula23 P (alpha23 ρ)) := by
  set α := alpha23 ρ; set g := gFormula23 P α
  have hα_pos : 0 < α := alpha23_pos hρ
  have hu : IsPerturbed23Domain P α (mode23FixedPoint P α) :=
    mode23FixedPoint_mem_isPerturbed23Domain hOrd
  rw [isMode23OrderParams_def] at hOrd
  rcases hOrd with ⟨_, hgr₁, _, _, _, _, hs₁_t₃, _, _⟩
  have hg_lt1 : g < 1 := hgr₁.trans P.r₁_lt_one
  have h1w : 1 - wFormula23 P α = g := by rw [wFormula23_def]; ring
  have hc_d1 := piecewiseBoosted23_continuous g hα_pos.ne' hs₁_t₃.le rfl
  rw [isClusterODESolutionOn_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_,
    {0, P.s₁, (P.r₂ - P.s₁ - g) / α + P.s₁, g}, fun t ht htE ↦ ?_⟩
  · rcases fin3_eq_cases i with rfl | rfl | rfl
    · refine continuousOn_id.congr fun t ht' ↦ ?_
      change (pcsCycle23 P α t).daughter 0 = t
      rw [pcsCycle23_apply, pertFixedTraj23_daughter_zero, mode23FixedPoint_zero, zero_add,
        (toIcoMod_eq_self (hp := zero_lt_one)).mpr]
      rw [zero_add]; exact ⟨ht'.1, ht'.2.trans_lt hg_lt1⟩
    · have heq : (fun t ↦ (pcsCycle23 P α t).daughter 1) =
          piecewiseBoosted23 α g P.r₂ P.s₁ ((P.r₂ - P.s₁ - g) / α + P.s₁) := by
        ext t; simp [pcsCycle23_apply]; rfl
      rw [heq]; exact hc_d1.continuousOn
    · refine ((continuousOn_const : ContinuousOn (fun _ ↦ wFormula23 P α) _).add
          continuousOn_id).congr fun t ht' ↦ ?_
      change (pcsCycle23 P α t).daughter 2 = wFormula23 P α + t
      rw [pcsCycle23_apply, pertFixedTraj23_daughter_two, mode23FixedPoint_two, h1w,
        ite_eq_left_iff.mpr fun h ↦ absurd ht'.2 h]
  · rcases fin2_eq_cases j with rfl | rfl
    · have heq : (fun t ↦ (pcsCycle23 P α t).mother 0) =
          piecewiseBoosted23 α g P.r₂ P.s₁ ((P.r₂ - P.s₁ - g) / α + P.s₁) := by
        ext t; simp [pcsCycle23_apply]; rfl
      rw [heq]; exact hc_d1.continuousOn
    · refine ((continuousOn_const : ContinuousOn (fun _ ↦ mode23FixedPoint P α 3) _).add
          continuousOn_id).congr fun t _ ↦ ?_
      simp [pcsCycle23_apply]
  · have ht' : t ∈ Set.Ioo (0 : ℝ) (1 - mode23FixedPoint P α 3) := by
      simpa [mode23FixedPoint_three, h1w] using ht
    have htE' : t ∉ ({-mode23FixedPoint P α 0, P.s₁ - mode23FixedPoint P α 0,
        (P.r₂ - P.s₁ + mode23FixedPoint P α 0 - g) / α + P.s₁ - mode23FixedPoint P α 0,
        (P.r₂ - P.s₁ + mode23FixedPoint P α 0 - mode23FixedPoint P α 1) / α + P.s₁ -
          mode23FixedPoint P α 0,
        1 - mode23FixedPoint P α 2} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE ⊢
      simp only [mode23FixedPoint_zero, mode23FixedPoint_one, mode23FixedPoint_two, neg_zero,
        sub_zero, add_zero, h1w]
      exact ⟨htE.1, htE.2.1, htE.2.2.1, htE.2.2.1, htE.2.2.2⟩
    simpa only [pcsCycle23_def] using pertFixedTraj23_ode hρ hu t ht' htE'

/-! ### Event Order, Cohort `IsEventClose` (`Def 2.7`), and `IsModePCS` -/

private lemma followsEventOrder_core {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P α u) {X : ℝ → ClusterState 2 3}
    (hD0 : ∀ t, (X t).daughter 0 = toIcoMod zero_lt_one 0 (u 0 + t))
    (hD1 : ∀ t, (X t).daughter 1 = piecewiseBoosted23 α (u 1) P.r₂ (P.s₁ - u 0)
      ((P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0) t)
    (hD2 : (X (1 - u 2)).daughter 2 = 1) :
    FollowsEventOrder P (fun t ↦ (X t).daughter) canonicalEventOrder
      [P.r₁ - u 1, P.s₁ - u 0, (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0,
       P.s₂ - u 0, 1 - u 2] := by
  rw [isPerturbed23Domain_def] at hu
  rcases hu with ⟨_, _, _, _, _, _, hr₁d₁_t₁, _, _, ht₁₃, _, ht₃₄, _, _, _, _, _, ht₄S, _⟩
  rw [followsEventOrder_iff, canonicalEventOrder_def]
  refine ⟨?_, List.Forall₂.cons ⟨1, ?_⟩ (List.Forall₂.cons ⟨0, ?_⟩ (List.Forall₂.cons ⟨1, ?_⟩
      (List.Forall₂.cons ⟨0, ?_⟩ (List.Forall₂.cons ⟨2, ?_⟩ List.Forall₂.nil))))⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hr₁d₁_t₁, ht₁₃, ht₃₄, ht₄S⟩
  · dsimp only
    rw [hD1, ClusterEvent.threshold_r₁, piecewiseBoosted23_of_le _ _ _ _ _ _ hr₁d₁_t₁.le]; ring
  · dsimp only
    rw [hD0, ClusterEvent.threshold_s₁, show u 0 + (P.s₁ - u 0) = P.s₁ by ring,
      (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨P.s₁_pos.le, by linarith [P.s₁_lt_one]⟩]
  · dsimp only
    rw [hD1, ClusterEvent.threshold_r₂, piecewiseBoosted23_of_lt_le _ _ _ _ _ _ ht₁₃ le_rfl]
    field_simp; ring
  · dsimp only
    rw [hD0, ClusterEvent.threshold_s₂, show u 0 + (P.s₂ - u 0) = P.s₂ by ring,
      (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨P.s₂_pos.le, by linarith [P.s₂_lt_one]⟩]
  · rw [ClusterEvent.threshold_one]; exact hD2

/-- Every perturbed fixed-model trajectory in `IsPerturbed23Domain` follows
$\mathbf{r_1 s_1 r_2 s_2 1}$. -/
theorem pertFixedTraj23_followsEventOrder {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P α u) :
    let t₁ := P.s₁ - u 0; let t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0
    FollowsEventOrder P (fun t ↦ (pertFixedTraj23 P α u t).daughter) canonicalEventOrder
      [P.r₁ - u 1, t₁, t₃, P.s₂ - u 0, 1 - u 2] :=
  followsEventOrder_core hα hu (fun _ ↦ pertFixedTraj23_daughter_zero P α u _)
    (fun _ ↦ pertFixedTraj23_daughter_one P α u _) (by simp)

/-- Every perturbed switching-model trajectory in `IsPerturbed23Domain` follows
$\mathbf{r_1 s_1 r_2 s_2 1}$. -/
theorem pertSwitchingTraj23_followsEventOrder {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P α u) :
    let t₁ := P.s₁ - u 0; let t₃ := (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0
    FollowsEventOrder P (fun t ↦ (pertSwitchingTraj23 P α u t).daughter) canonicalEventOrder
      [P.r₁ - u 1, t₁, t₃, P.s₂ - u 0, 1 - u 2] :=
  followsEventOrder_core hα hu (fun _ ↦ pertSwitchingTraj23_daughter_zero P α u _)
    (fun _ ↦ pertSwitchingTraj23_daughter_one P α u _) (by simp)

/-- Reference cohort specification (`Definition 2.7`) for `pcsCycle23 P α` on
`(0, g + (1 - g) / 2)`, grouping synchronized pairs `(D₁, M₀)` and `(D₂, M₁)`. -/
noncomputable def mode23CohortSpec (P : RegionParams) (α : ℝ) (hOrd : IsMode23OrderParams P α) :
    CohortEventSpec P 2 3 5 0 ((1 - gFormula23 P α) / 2) (gFormula23 P α) where
  tRef r := match r with
    | 0 => P.r₁ - gFormula23 P α | 1 => P.s₁
    | 2 => (P.r₂ - P.s₁ - gFormula23 P α) / α + P.s₁ | 3 => P.s₂ | 4 => gFormula23 P α
  tRef_mem r := by
    rw [isMode23OrderParams_def] at hOrd
    rcases hOrd with ⟨hs₂g, hgr₁, _, _, hr₁g_pos, hr₁g_s₁, hs₁_t₃, ht₃_s₂, _⟩
    have hg_lt1 : gFormula23 P α < 1 := hgr₁.trans P.r₁_lt_one
    fin_cases r <;> dsimp <;> constructor <;> linarith [P.s₁_pos, P.s₂_pos]
  tRef_strictMono := by
    rw [isMode23OrderParams_def] at hOrd
    rcases hOrd with ⟨hs₂g, _, _, _, _, hr₁g_s₁, hs₁_t₃, ht₃_s₂, _⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp; linarith)
  ev r := match r with | 0 => .r₁ | 1 => .s₁ | 2 => .r₂ | 3 => .s₂ | 4 => .one
  dCohort r := match r with | 0 => {1} | 1 => {0} | 2 => {1} | 3 => {0} | 4 => {2}
  mCohort r := match r with | 0 => {0} | 1 => ∅ | 2 => {0} | 3 => ∅ | 4 => {1}
  cohort_nonempty r := by fin_cases r <;> simp

private lemma isEventClose_core {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    (hOrd : IsMode23OrderParams P α) {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P α u)
    (hmax : max (1 - u 2) (1 - u 3) < gFormula23 P α + (1 - gFormula23 P α) / 2)
    {Y : ℝ → ClusterState 2 3}
    (hD0 : ∀ t, (Y t).daughter 0 = toIcoMod zero_lt_one 0 (u 0 + t))
    (hD1 : ∀ t, (Y t).daughter 1 = piecewiseBoosted23 α (u 1) P.r₂ (P.s₁ - u 0)
      ((P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0) t)
    (hM0 : ∀ t, (Y t).mother 0 = piecewiseBoosted23 α (gFormula23 P α) P.r₂ (P.s₁ - u 0)
      ((P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0) t)
    (hD2_1 : (Y (1 - u 2)).daughter 2 = 1) (hM1_1 : (Y (1 - u 3)).mother 1 = 1) :
    IsEventClose (mode23CohortSpec P α hOrd) (pcsCycle23 P α) Y := by
  have hOrd' := hOrd; rw [isMode23OrderParams_def] at hOrd'
  rcases hOrd' with ⟨hs₂g, hgr₁, _, _, hr₁g_pos, hr₁g_s₁, hs₁_t₃, ht₃_s₂, _⟩
  have hg_lt1 : gFormula23 P α < 1 := hgr₁.trans P.r₁_lt_one
  have h1w : 1 - wFormula23 P α = gFormula23 P α := by rw [wFormula23_def]; ring
  have hRef : FollowsCohortSpec (mode23CohortSpec P α hOrd) (pcsCycle23 P α) := fun r ↦ by
    fin_cases r <;> simp only [mode23CohortSpec, Finset.mem_singleton, Finset.notMem_empty,
      forall_eq, false_implies, forall_const]
    · exact ⟨by simp [pcsCycle23_apply, piecewiseBoosted23_of_le _ _ _ _ _ _ hr₁g_s₁.le],
        by simp [pcsCycle23_apply, piecewiseBoosted23_of_le _ _ _ _ _ _ hr₁g_s₁.le]⟩
    · refine ⟨?_, trivial⟩
      rw [pcsCycle23_apply, pertFixedTraj23_daughter_zero, mode23FixedPoint_zero, zero_add,
        (toIcoMod_eq_self (hp := zero_lt_one)).mpr]
      · simp
      · rw [zero_add]; exact ⟨P.s₁_pos.le, P.s₁_lt_one⟩
    · refine ⟨?_, ?_⟩
      · simp [pcsCycle23_apply, piecewiseBoosted23_of_lt_le _ _ _ _ _ _ hs₁_t₃ le_rfl]
        field_simp; ring
      · simp [pcsCycle23_apply, piecewiseBoosted23_of_lt_le _ _ _ _ _ _ hs₁_t₃ le_rfl]
        field_simp; ring
    · refine ⟨?_, trivial⟩
      rw [pcsCycle23_apply, pertFixedTraj23_daughter_zero, mode23FixedPoint_zero, zero_add,
        (toIcoMod_eq_self (hp := zero_lt_one)).mpr]
      · simp
      · rw [zero_add]; exact ⟨P.s₂_pos.le, P.s₂_lt_one⟩
    · exact ⟨by simp [pcsCycle23_apply, wFormula23_def],
        by simp [pcsCycle23_apply, wFormula23_def]⟩
  rw [isPerturbed23Domain_def] at hu
  rcases hu with ⟨_, _, _, _, _, hd₁_r₁, hr₁d₁_t₁, hr₁g_t₁, ht₁₂, ht₁₃, ht₂₄, ht₃₄, _, _,
    _, _, ht₄F, ht₄S, _, _⟩
  let td : Fin 5 → ℝ := ![P.r₁ - u 1, P.s₁ - u 0, (P.r₂ - P.s₁ + u 0 - u 1) / α + P.s₁ - u 0,
    P.s₂ - u 0, 1 - u 2]
  let tm : Fin 5 → ℝ := ![P.r₁ - gFormula23 P α, 0,
    (P.r₂ - P.s₁ + u 0 - gFormula23 P α) / α + P.s₁ - u 0, 0, 1 - u 3]
  have htd_sm : StrictMono td := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> dsimp [td] <;> linarith
  have hD2_top : 1 - u 2 < gFormula23 P α + (1 - gFormula23 P α) / 2 :=
    lt_of_le_of_lt (le_max_left _ _) hmax
  have hM1_top : 1 - u 3 < gFormula23 P α + (1 - gFormula23 P α) / 2 :=
    lt_of_le_of_lt (le_max_right _ _) hmax
  refine ⟨hRef, fun r _ ↦ td r, fun r _ ↦ tm r, fun r i hi ↦ ⟨?_, ?_⟩,
    fun r j hj ↦ ⟨?_, ?_⟩, fun r₁ r₂ hr ↦ ?_⟩
  · fin_cases r <;> dsimp [td] <;> exact ⟨by linarith, by linarith⟩
  · fin_cases r <;> simp only [mode23CohortSpec, Finset.mem_singleton] at hi <;> subst hi <;>
      dsimp [td, mode23CohortSpec]
    · rw [hD1, piecewiseBoosted23_of_le _ _ _ _ _ _ hr₁d₁_t₁.le]; ring
    · rw [hD0, show u 0 + (P.s₁ - u 0) = P.s₁ by ring,
        (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨P.s₁_pos.le, by linarith [P.s₁_lt_one]⟩]
    · rw [hD1, piecewiseBoosted23_of_lt_le _ _ _ _ _ _ ht₁₃ le_rfl]; field_simp; ring
    · rw [hD0, show u 0 + (P.s₂ - u 0) = P.s₂ by ring,
        (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨P.s₂_pos.le, by linarith [P.s₂_lt_one]⟩]
    · exact hD2_1
  · fin_cases r <;> simp only [mode23CohortSpec, Finset.mem_singleton,
      Finset.notMem_empty] at hj <;> subst hj <;> dsimp [tm] <;> exact ⟨by linarith, by linarith⟩
  · fin_cases r <;> simp only [mode23CohortSpec, Finset.mem_singleton,
      Finset.notMem_empty] at hj <;> subst hj <;> dsimp [tm, mode23CohortSpec]
    · rw [hM0, piecewiseBoosted23_of_le _ _ _ _ _ _ hr₁g_t₁.le]; ring
    · rw [hM0, piecewiseBoosted23_of_lt_le _ _ _ _ _ _ ht₁₂ le_rfl]; field_simp; ring
    · exact hM1_1
  · refine ⟨fun _ _ _ _ ↦ htd_sm hr, fun _ _ j₂ hj₂ ↦ ?_,
        fun j₁ hj₁ _ _ ↦ ?_, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    · fin_cases r₂ <;> simp only [mode23CohortSpec, Finset.mem_singleton,
        Finset.notMem_empty] at hj₂ <;> fin_cases r₁ <;>
        first | exact absurd hr (by decide) | (dsimp [td, tm]; linarith)
    · fin_cases r₁ <;> simp only [mode23CohortSpec, Finset.mem_singleton,
        Finset.notMem_empty] at hj₁ <;> fin_cases r₂ <;>
        first | exact absurd hr (by decide) | (dsimp [td, tm]; linarith)
    · fin_cases r₁ <;> fin_cases r₂ <;>
        simp only [mode23CohortSpec, Finset.mem_singleton, Finset.notMem_empty] at hj₁ hj₂ <;>
        first | exact absurd hr (by decide) | (dsimp [td, tm]; linarith)

private lemma eventClose_ball_max {P : RegionParams} {α : ℝ}
    (_hOrd : IsMode23OrderParams P α) {u : Fin 4 → ℝ}
    (hu2 : |u 2 - wFormula23 P α| < (1 - gFormula23 P α) / 2)
    (hu3 : |u 3 - wFormula23 P α| < (1 - gFormula23 P α) / 2) :
    max (1 - u 2) (1 - u 3) < gFormula23 P α + (1 - gFormula23 P α) / 2 := by
  rw [wFormula23_def] at hu2 hu3
  obtain ⟨_, _⟩ := abs_lt.mp hu2; obtain ⟨_, _⟩ := abs_lt.mp hu3
  exact max_lt (by linarith) (by linarith)

/-- Explicit open ball inside `IsPerturbed23Domain` on which `pertFixedTraj23 P α u` is
event-close (`IsEventClose`, `Definition 2.7`) to `pcsCycle23 P α`. -/
theorem pertFixedTraj23_isEventClose {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    (hOrd : IsMode23OrderParams P α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin 4 → ℝ, (∀ k : Fin 4, |u k - mode23FixedPoint P α k| < δ) →
      IsPerturbed23Domain P α u ∧
      IsEventClose (mode23CohortSpec P α hOrd) (pcsCycle23 P α) (pertFixedTraj23 P α u) := by
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := exists_pos_ball_subset_isPerturbed23Domain hOrd
  have hOrd' := hOrd; rw [isMode23OrderParams_def] at hOrd'
  have hg_lt1 : gFormula23 P α < 1 := hOrd'.2.1.trans P.r₁_lt_one
  refine ⟨min δ₀ ((1 - gFormula23 P α) / 2), lt_min hδ₀_pos (by linarith), fun u hu ↦ ?_⟩
  have hu_dom := hball u fun k ↦ (hu k).trans_le (min_le_left _ _)
  have hmax := eventClose_ball_max hOrd ((hu 2).trans_le (min_le_right _ _))
    ((hu 3).trans_le (min_le_right _ _))
  exact ⟨hu_dom, isEventClose_core hα hOrd hu_dom hmax
    (fun _ ↦ pertFixedTraj23_daughter_zero P α u _)
    (fun _ ↦ pertFixedTraj23_daughter_one P α u _)
    (fun _ ↦ pertFixedTraj23_mother_zero P α u _) (by simp) (by simp)⟩

/-- Explicit open ball inside `IsPerturbed23Domain` on which `pertSwitchingTraj23 P α u` is
event-close (`IsEventClose`, `Definition 2.7`) to `pcsCycle23 P α`. -/
theorem pertSwitchingTraj23_isEventClose {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    (hOrd : IsMode23OrderParams P α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin 4 → ℝ, (∀ k : Fin 4, |u k - mode23FixedPoint P α k| < δ) →
      IsPerturbed23Domain P α u ∧
      IsEventClose (mode23CohortSpec P α hOrd) (pcsCycle23 P α) (pertSwitchingTraj23 P α u) := by
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := exists_pos_ball_subset_isPerturbed23Domain hOrd
  have hOrd' := hOrd; rw [isMode23OrderParams_def] at hOrd'
  have hg_lt1 : gFormula23 P α < 1 := hOrd'.2.1.trans P.r₁_lt_one
  refine ⟨min δ₀ ((1 - gFormula23 P α) / 2), lt_min hδ₀_pos (by linarith), fun u hu ↦ ?_⟩
  have hu_dom := hball u fun k ↦ (hu k).trans_le (min_le_left _ _)
  have hmax := eventClose_ball_max hOrd ((hu 2).trans_le (min_le_right _ _))
    ((hu 3).trans_le (min_le_right _ _))
  exact ⟨hu_dom, isEventClose_core hα hOrd hu_dom hmax
    (fun _ ↦ pertSwitchingTraj23_daughter_zero P α u _)
    (fun _ ↦ pertSwitchingTraj23_daughter_one P α u _)
    (fun _ ↦ pertSwitchingTraj23_mother_zero P α u _) (by simp) (by simp)⟩

/-- For any admissible parameter set `IsMode23OrderParams P (alpha23 ρ)` under positive feedback,
`pcsTraj23 P (alpha23 ρ)` paired with `pcsCycle23 P (alpha23 ρ)` forms a Mode $2:3$ PCS
(`IsModePCSCycle`, `IsModePCS`) solving the cluster ODE and following
$\mathbf{r_1 s_1 r_2 s_2 1}$. -/
theorem mode23Trajectory_isModePCS {P : RegionParams} {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hOrd : IsMode23OrderParams P (alpha23 ρ)) :
    let α := alpha23 ρ; let g := gFormula23 P α
    IsModePCSCycle P ρ 2 3 g g (pcsTraj23 P α) (pcsCycle23 P α) ∧
    IsModePCS P ρ 2 3 g (pcsTraj23 P α) ∧
    IsClusterODESolutionOn P ρ (pcsCycle23 P α) 0 g ∧
    FollowsEventOrder P (fun t ↦ (pcsCycle23 P α t).daughter) canonicalEventOrder
      [P.r₁ - g, P.s₁, (P.r₂ - P.s₁ - g) / α + P.s₁, P.s₂, g] := by
  intro α g
  have hα_pos : 0 < α := alpha23_pos hρ
  have h2α_ne : 1 + 2 * α ≠ 0 := by linarith
  have hu := mode23FixedPoint_mem_isPerturbed23Domain hOrd
  have hODE := pcsCycle23_isClusterODESolutionOn hρ hOrd
  have hFE := pertFixedTraj23_followsEventOrder hα_pos.ne' hu
  have h1w : 1 - wFormula23 P α = g := by rw [wFormula23_def]; ring
  simp only [mode23FixedPoint_zero, mode23FixedPoint_one, mode23FixedPoint_two, sub_zero,
    add_zero] at hFE
  rw [h1w] at hFE
  have hOrd' := hOrd; rw [isMode23OrderParams_def] at hOrd'
  rcases hOrd' with ⟨hs₂g, hgr₁, hr₂w, hw1, _, _, hs₁_t₃, ht₃_s₂, _⟩
  have hg_pos : 0 < g := P.s₂_pos.trans hs₂g
  have hg_lt1 : g < 1 := hgr₁.trans P.r₁_lt_one
  have hg_Ico : g ∈ Set.Ico (0 : ℝ) 1 := ⟨hg_pos.le, hg_lt1⟩
  have hcyc : IsModePCSCycle P ρ 2 3 g g (pcsTraj23 P α) (pcsCycle23 P α) := by
    rw [pcsTraj23_eq_periodicClusterExtend P α hg_pos]
    refine isModePCSCycle_periodicClusterExtend hg_pos (by decide) (by decide) hg_Ico ?_ ?_ ?_
      ?_ ?_ ?_ hODE ?_ ?_ ?_ ?_
    · intro t ht j _
      rcases fin2_eq_cases j with rfl | rfl <;> simp [pcsCycle23_apply, h1w, ht.2]
    · intro _; simp [pcsCycle23_apply]
    · intro _
      change (pcsCycle23 P α 0).mother 0 = g
      rw [pcsCycle23_apply, pertFixedTraj23_mother_zero, mode23FixedPoint_zero, sub_zero,
        piecewiseBoosted23_of_le _ _ _ _ _ _ P.s₁_pos.le, add_zero]
    · intro i j hij
      rcases fin3_eq_cases i with rfl | rfl | rfl <;>
        rcases fin3_eq_cases j with rfl | rfl | rfl <;> try exact absurd hij (by decide)
      · rw [pcsCycle23_apply, pertFixedTraj23_daughter_zero, pertFixedTraj23_daughter_one,
          mode23FixedPoint_zero, mode23FixedPoint_one, sub_zero, add_zero, toIcoMod_apply_left,
          piecewiseBoosted23_of_le _ _ _ _ _ _ P.s₁_pos.le, add_zero]; exact hg_pos
      · rw [pcsCycle23_apply, pertFixedTraj23_daughter_zero, pertFixedTraj23_daughter_two,
          mode23FixedPoint_zero, mode23FixedPoint_two, h1w, ite_eq_left_iff.mpr
          fun h ↦ absurd hg_pos.le h, add_zero, add_zero, toIcoMod_apply_left]
        exact P.r₂_pos.trans hr₂w
      · rw [pcsCycle23_apply, pertFixedTraj23_daughter_one, pertFixedTraj23_daughter_two,
          mode23FixedPoint_zero, mode23FixedPoint_one, mode23FixedPoint_two, sub_zero, h1w,
          ite_eq_left_iff.mpr fun h ↦ absurd hg_pos.le h, add_zero, add_zero,
          piecewiseBoosted23_of_le _ _ _ _ _ _ P.s₁_pos.le, add_zero]
        exact hgr₁.trans (P.r₁_lt_r₂.trans hr₂w)
    · intro i
      rcases fin3_eq_cases i with rfl | rfl | rfl
      · simp [pcsCycle23_apply]
      · rw [pcsCycle23_apply, pertFixedTraj23_daughter_one, mode23FixedPoint_zero,
          mode23FixedPoint_one, sub_zero, add_zero,
          piecewiseBoosted23_of_le _ _ _ _ _ _ P.s₁_pos.le, add_zero]; exact hg_Ico
      · rw [pcsCycle23_apply, pertFixedTraj23_daughter_two, mode23FixedPoint_two, h1w,
          ite_eq_left_iff.mpr fun h ↦ absurd hg_pos.le h, add_zero]
        exact ⟨P.r₂_pos.le.trans hr₂w.le, hw1⟩
    · intro j
      rcases fin2_eq_cases j with rfl | rfl
      · rw [pcsCycle23_apply, pertFixedTraj23_mother_zero, mode23FixedPoint_zero, sub_zero,
          add_zero, piecewiseBoosted23_of_le _ _ _ _ _ _ P.s₁_pos.le, add_zero]
        exact ⟨le_rfl, hg_lt1⟩
      · rw [pcsCycle23_apply, pertFixedTraj23_mother_one, mode23FixedPoint_three, add_zero]
        exact ⟨(hgr₁.trans (P.r₁_lt_r₂.trans hr₂w)).le, hw1⟩
    · intro k hk
      rcases k with _ | _ | k
      · change (pcsCycle23 P α g).daughter 0 = (pcsCycle23 P α 0).daughter 1
        simp only [pcsCycle23_apply, pertFixedTraj23_daughter_zero, pertFixedTraj23_daughter_one,
          mode23FixedPoint_zero, mode23FixedPoint_one, zero_add, sub_zero, add_zero]
        rw [(toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨hg_pos.le, by linarith⟩,
          piecewiseBoosted23_of_le _ _ _ _ _ _ P.s₁_pos.le, add_zero]
      · change (pcsCycle23 P α g).daughter 1 = (pcsCycle23 P α 0).daughter 2
        simp only [pcsCycle23_apply, pertFixedTraj23_daughter_one, pertFixedTraj23_daughter_two,
          mode23FixedPoint_zero, mode23FixedPoint_one, mode23FixedPoint_two, sub_zero, add_zero]
        rw [h1w, ite_eq_left_iff.mpr fun h ↦ absurd hg_pos.le h,
          piecewiseBoosted23_of_gt α g P.r₂ P.s₁ ((P.r₂ - P.s₁ - g) / α + P.s₁) g
            hs₁_t₃.le (ht₃_s₂.trans hs₂g)]
        have hid := (gFormula23_return_identity P hα_pos.ne' h2α_ne g).mp rfl
        rw [wFormula23_def]; linarith
      · omega
    · intro _
      change (pcsCycle23 P α g).daughter 0 = g
      rw [pcsCycle23_apply, pertFixedTraj23_daughter_zero, mode23FixedPoint_zero, zero_add,
        (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨hg_pos.le, by linarith⟩]
    · intro _
      change (pcsCycle23 P α g).daughter 2 = 1
      rw [pcsCycle23_apply, pertFixedTraj23_daughter_two, mode23FixedPoint_two, h1w,
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, wFormula23_def]; ring
    · intro _
      change (pcsCycle23 P α g).mother 1 = 1
      rw [pcsCycle23_apply, pertFixedTraj23_mother_one, mode23FixedPoint_three, wFormula23_def]
      ring
  exact ⟨hcyc, hcyc.isModePCS, hODE, hFE⟩

end Papers.arxiv_2608_03604
