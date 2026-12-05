module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12713.BalanceLaws
public import Papers.arxiv_2603_12713.GlobalConvergence

/-!
# Global Well-Posedness, Exact Balance Laws, and Uniform-Death Closure

Formalization of global existence, uniqueness, and exact balance laws for the damage-structured
PDE system (`thm:balance-laws`, `eq:balance_laws_general`), the exact two-compartment PDE-to-ODE
closure under uniform mortality (`cor:uniform-death-closure`, `eq:reduced_balance`), and the
structural failure of closure and effective-mortality identifiability diagnostic when $\delta(x)$
varies with damage (`subsec:nonconstant_delta_breaks`, `subsubsec:identifiability_delta`,
`eq:delta_eff`) for `arXiv:2603.12713`, inside `namespace Papers.arxiv_2603_12713`.

## Main declarations

* `existsUnique_mildSolOn`, `existsUnique_global_mildSol_and_balance_laws`: finite-horizon and
  global existence, uniqueness, and exact balance laws for the damage-structured PDE
  (`thm:balance-laws`, `eq:balance_laws_general`).
* `uniform_death_closure`: exact PDE-to-ODE closure under uniform constant mortality
  (`cor:uniform-death-closure`, `eq:reduced_balance`).
* `effectiveMortality_const_iff_closure`: identifiability characterization of uniform-death
  closure via constancy of $\delta_{\mathrm{eff}}(W(t))$ (`subsubsec:identifiability_delta`,
  `eq:delta_eff`).
* `nonconstant_death_breaks_closure_flux`, `nonconstant_death_breaks_closure_dynamics`:
  structural flux and dynamical breakdown of 2D closure under damage-dependent mortality
  (`subsec:nonconstant_delta_breaks`).
* `refHillCoeffs_global_pde_closure_and_convergence`: end-to-end PDE-to-ODE-to-Nash convergence
  witness on the reference Hill parameterization (`tab:params`).

## Source correspondence

* `subsec:balance_general_delta` (`thm:balance-laws`, `eq:balance_laws_general`):
  `existsUnique_mildSolOn`, `existsUnique_global_mildSol_and_balance_laws`.
* `subsec:closure_uniform_delta` (`cor:uniform-death-closure`, `eq:reduced_balance`):
  `uniform_death_closure`.
* `subsec:nonconstant_delta_breaks`, `subsubsec:identifiability_delta` (`eq:delta_eff`):
  `effectiveMortality_const_iff_closure`, `nonconstant_death_breaks_closure_flux`,
  `nonconstant_death_breaks_closure_dynamics`.
* `tab:params`, `thm:balance-laws`, `cor:uniform-death-closure`, `thm:nash_equiv`:
  `refHillCoeffs_global_pde_closure_and_convergence`.
-/

public section

namespace Papers.arxiv_2603_12713

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ### Concatenation and Global Well-Posedness (`thm:balance-laws`) -/

private lemma continuousOn_birthComb_curve' {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p q lam : ℝ → ℝ} (hp : ContinuousOn p (Set.Ici 0)) (hq : ContinuousOn q (Set.Ici 0))
    (hlam : ContinuousOn lam (Set.Ici 0)) {P W : ℝ → DamageDensity} {s : Set ℝ}
    (hP : ContinuousOn P s) (hW : ContinuousOn W s)
    (hW_nn : ∀ t ∈ s, IsNonnegDensity (W t)) :
    ContinuousOn (fun t ↦ (p (totalMass (W t)) * lam (totalMass (W t))) •
        (dilationCLM ha (P t) + dilationCLM hb (P t)) +
      (q (totalMass (W t)) * lam (totalMass (W t))) • dilationCLM hc (P t)) s := by
  have hmW := continuous_totalMass.comp_continuousOn hW
  have hm : Set.MapsTo (fun t ↦ totalMass (W t)) s (Set.Ici 0) :=
    fun t ht ↦ totalMass_nonneg_of_isNonnegDensity (hW_nn t ht)
  exact (((hp.comp hmW hm).mul (hlam.comp hmW hm)).smul
      (((dilationCLM ha).continuous.comp_continuousOn hP).add
        ((dilationCLM hb).continuous.comp_continuousOn hP))).add
    (((hq.comp hmW hm).mul (hlam.comp hmW hm)).smul
      ((dilationCLM hc).continuous.comp_continuousOn hP))

private lemma continuousOn_birthP_curve' {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] {P W : ℝ → DamageDensity} {s : Set ℝ}
    (hP : ContinuousOn P s) (hW : ContinuousOn W s)
    (hnn : ∀ t ∈ s, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (fun t ↦ birthP F K (P t) (W t)) s := by
  rw [show (fun t ↦ birthP F K (P t) (W t)) = _ from funext fun t ↦ birthP_def F K (P t) (W t)]
  exact continuousOn_birthComb_curve' hK.α₁_pos hK.α₂_pos hK.γ₁_pos
    (IsStandingFeedback.continuousOn_p₁ (F := F)) (IsStandingFeedback.continuousOn_p₃ (F := F))
    (IsStandingFeedback.«continuousOn_λP» (F := F)) hP hW fun t ht ↦ (hnn t ht).2

private lemma continuousOn_birthW_curve' {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] {P W : ℝ → DamageDensity} {s : Set ℝ}
    (hP : ContinuousOn P s) (hW : ContinuousOn W s)
    (hnn : ∀ t ∈ s, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (fun t ↦ birthW F K (P t) (W t)) s := by
  rw [show (fun t ↦ birthW F K (P t) (W t)) = _ from funext fun t ↦ birthW_def F K (P t) (W t)]
  exact continuousOn_birthComb_curve' hK.β₁_pos hK.β₂_pos hK.γ₂_pos
    (IsStandingFeedback.continuousOn_p₂ (F := F)) (IsStandingFeedback.continuousOn_p₃ (F := F))
    (IsStandingFeedback.«continuousOn_λP» (F := F)) hP hW fun t ht ↦ (hnn t ht).2

private noncomputable def concatCurve (T₁ : ℝ) (X₁ X₂ : ℝ → DamageDensity) (t : ℝ) :
    DamageDensity :=
  if t ≤ T₁ then X₁ t else X₂ (t - T₁)

private lemma continuousOn_concatCurve {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {X₁ X₂ : ℝ → DamageDensity} (h1 : ContinuousOn X₁ (Set.Icc 0 T₁))
    (h2 : ContinuousOn X₂ (Set.Icc 0 T₂)) (hmatch : X₂ 0 = X₁ T₁) :
    ContinuousOn (concatCurve T₁ X₁ X₂) (Set.Icc 0 (T₁ + T₂)) := by
  have hunion : Set.Icc (0 : ℝ) (T₁ + T₂) = Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) :=
    (Set.Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)).symm
  rw [hunion]
  have hleft : ContinuousOn (concatCurve T₁ X₁ X₂) (Set.Icc 0 T₁) :=
    h1.congr fun t ht ↦ by simp only [concatCurve, ht.2, ↓reduceIte]
  have hright : ContinuousOn (concatCurve T₁ X₁ X₂) (Set.Icc T₁ (T₁ + T₂)) := by
    have hc : ContinuousOn (fun t ↦ X₂ (t - T₁)) (Set.Icc T₁ (T₁ + T₂)) :=
      h2.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
        ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    refine hc.congr fun t ht ↦ ?_
    dsimp only [concatCurve]
    by_cases hle : t ≤ T₁
    · have hteq : t = T₁ := le_antisymm hle ht.1
      simp only [hteq, le_rfl, ↓reduceIte, sub_self, hmatch]
    · simp only [hle, ↓reduceIte]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

private lemma isMildSolOn_concat {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ} (hvP : 0 ≤ vP)
    {P₀ W₀ : DamageDensity} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {P₁ W₁ P₂ W₂ : ℝ → DamageDensity}
    (h1 : IsMildSolOn F K δ hvW vP P₀ W₀ T₁ P₁ W₁)
    (h2 : IsMildSolOn F K δ hvW vP (P₁ T₁) (W₁ T₁) T₂ P₂ W₂) :
    IsMildSolOn F K δ hvW vP P₀ W₀ (T₁ + T₂)
      (concatCurve T₁ P₁ P₂) (concatCurve T₁ W₁ W₂) := by
  obtain ⟨h1P, h1W, h1nn, h1fix⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ T₁ P₁ W₁).mp h1
  obtain ⟨h2P, h2W, h2nn, h2fix⟩ := (isMildSolOn_iff F K δ hvW vP (P₁ T₁) (W₁ T₁) T₂ P₂ W₂).mp h2
  set P := concatCurve T₁ P₁ P₂
  set W := concatCurve T₁ W₁ W₂
  have h2_0 := h2.at_zero hT₂
  have hP_cont : ContinuousOn P (Set.Icc 0 (T₁ + T₂)) :=
    continuousOn_concatCurve hT₁ hT₂ h1P h2P h2_0.1
  have hW_cont : ContinuousOn W (Set.Icc 0 (T₁ + T₂)) :=
    continuousOn_concatCurve hT₁ hT₂ h1W h2W h2_0.2
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) (T₁ + T₂), IsNonnegDensity (P t) ∧ IsNonnegDensity (W t) := by
    intro t ht
    by_cases hle : t ≤ T₁
    · simp only [P, W, concatCurve, hle, ↓reduceIte]; exact h1nn t ⟨ht.1, hle⟩
    · simp only [P, W, concatCurve, hle, ↓reduceIte]
      exact h2nn (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  have hP_left : Set.EqOn P P₁ (Set.Icc 0 T₁) := fun s hs ↦ by
    simp only [P, concatCurve, hs.2, ↓reduceIte]
  have hW_left : Set.EqOn W W₁ (Set.Icc 0 T₁) := fun s hs ↦ by
    simp only [W, concatCurve, hs.2, ↓reduceIte]
  have hP_right : ∀ u ∈ Set.Icc (0 : ℝ) T₂, P (T₁ + u) = P₂ u := fun u hu ↦ by
    dsimp only [P, concatCurve]
    by_cases hle : T₁ + u ≤ T₁
    · have hu0 : u = 0 := by linarith [hu.1]
      simp only [hu0, add_zero, le_rfl, ↓reduceIte, h2_0.1]
    · simp only [hle, ↓reduceIte, add_sub_cancel_left]
  have hW_right : ∀ u ∈ Set.Icc (0 : ℝ) T₂, W (T₁ + u) = W₂ u := fun u hu ↦ by
    dsimp only [W, concatCurve]
    by_cases hle : T₁ + u ≤ T₁
    · have hu0 : u = 0 := by linarith [hu.1]
      simp only [hu0, add_zero, le_rfl, ↓reduceIte, h2_0.2]
    · simp only [hle, ↓reduceIte, add_sub_cancel_left]
  rw [isMildSolOn_iff]
  refine ⟨hP_cont, hW_cont, hnn, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T₁
  · have ht1 : t ∈ Set.Icc (0 : ℝ) T₁ := ⟨ht.1, hle⟩
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T₁ := Set.Icc_subset_Icc_right hle
    rw [hP_left ht1, hW_left ht1,
      mildRHS_P_congr ht.1 (hP_left.mono hsub) (hW_left.mono hsub),
      mildRHS_W_congr hvW ht.1 (hP_left.mono hsub) (hW_left.mono hsub)]
    exact h1fix t ht1
  · have hr0 : 0 ≤ t - T₁ := by linarith
    have hr2 : t - T₁ ≤ T₂ := by linarith [ht.2]
    set r : ℝ := t - T₁
    have ht_eq : t = T₁ + r := by dsimp only [r]; ring
    have hr_mem : r ∈ Set.Icc (0 : ℝ) T₂ := ⟨hr0, hr2⟩
    have hlamP_cont : ContinuousOn (fun τ ↦ F.«λP» (totalMass (W τ))) (Set.Icc 0 (T₁ + T₂)) :=
      (IsStandingFeedback.«continuousOn_λP» (F := F)).comp
        (continuous_totalMass.comp_continuousOn hW_cont)
        fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).2
    have hlamR_cont : ContinuousOn (fun τ ↦ F.«λR» (totalMass (P τ))) (Set.Icc 0 (T₁ + T₂)) :=
      (IsStandingFeedback.«continuousOn_λR» (F := F)).comp
        (continuous_totalMass.comp_continuousOn hP_cont)
        fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).1
    have hintP_split : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T₁ →
        intFactorP F W s t = intFactorP F W₁ s T₁ + intFactorP F W₂ 0 r := fun {s} hs ↦ by
      rw [intFactorP_def, intFactorP_def, intFactorP_def]
      have h1i : IntervalIntegrable (fun τ ↦ F.«λP» (totalMass (W τ))) volume s T₁ :=
        (hlamP_cont.mono (Set.uIcc_subset_Icc ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hT₂)⟩
          ⟨hT₁, le_add_of_nonneg_right hT₂⟩)).intervalIntegrable
      have h2i : IntervalIntegrable (fun τ ↦ F.«λP» (totalMass (W τ))) volume T₁ t :=
        (hlamP_cont.mono
          (Set.uIcc_subset_Icc ⟨hT₁, le_add_of_nonneg_right hT₂⟩ ht)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals h1i h2i]
      congr 1
      · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hs.2] at hτ; rw [hW_left ⟨hs.1.trans hτ.1, hτ.2⟩]
      · have hsh := intervalIntegral.integral_comp_add_left
          (fun τ ↦ F.«λP» (totalMass (W τ))) T₁ (a := 0) (b := r)
        rw [add_zero, ← ht_eq] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hr0] at hu
        rw [hW_right u ⟨hu.1, hu.2.trans hr2⟩]
    have hintR_split : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T₁ →
        intFactorR F P s t = intFactorR F P₁ s T₁ + intFactorR F P₂ 0 r := fun {s} hs ↦ by
      rw [intFactorR_def, intFactorR_def, intFactorR_def]
      have h1i : IntervalIntegrable (fun τ ↦ F.«λR» (totalMass (P τ))) volume s T₁ :=
        (hlamR_cont.mono (Set.uIcc_subset_Icc ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hT₂)⟩
          ⟨hT₁, le_add_of_nonneg_right hT₂⟩)).intervalIntegrable
      have h2i : IntervalIntegrable (fun τ ↦ F.«λR» (totalMass (P τ))) volume T₁ t :=
        (hlamR_cont.mono
          (Set.uIcc_subset_Icc ⟨hT₁, le_add_of_nonneg_right hT₂⟩ ht)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals h1i h2i]
      congr 1
      · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hs.2] at hτ; rw [hP_left ⟨hs.1.trans hτ.1, hτ.2⟩]
      · have hsh := intervalIntegral.integral_comp_add_left
          (fun τ ↦ F.«λR» (totalMass (P τ))) T₁ (a := 0) (b := r)
        rw [add_zero, ← ht_eq] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hr0] at hu
        rw [hP_right u ⟨hu.1, hu.2.trans hr2⟩]
    have hintP_tail : ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) r →
        intFactorP F W (T₁ + u) t = intFactorP F W₂ u r := fun {u} hu ↦ by
      rw [intFactorP_def, intFactorP_def]
      have hsh := intervalIntegral.integral_comp_add_left
        (fun τ ↦ F.«λP» (totalMass (W τ))) T₁ (a := u) (b := r)
      rw [← ht_eq] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hu.2] at hτ
      rw [hW_right τ ⟨hu.1.trans hτ.1, hτ.2.trans hr2⟩]
    have hintR_tail : ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) r →
        intFactorR F P (T₁ + u) t = intFactorR F P₂ u r := fun {u} hu ↦ by
      rw [intFactorR_def, intFactorR_def]
      have hsh := intervalIntegral.integral_comp_add_left
        (fun τ ↦ F.«λR» (totalMass (P τ))) T₁ (a := u) (b := r)
      rw [← ht_eq] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hu.2] at hτ
      rw [hP_right τ ⟨hu.1.trans hτ.1, hτ.2.trans hr2⟩]
    have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) (T₁ + T₂) := Set.Icc_subset_Icc_right ht.2
    -- Build integrability on [0, t] for both mild integrands.
    have hint_P_full : IntervalIntegrable
        (fun s ↦ Real.exp (-intFactorP F W s t) • charShift (vP * (t - s)) (mildSourceP F K P W s))
        volume 0 t := by
      have hprim : ContinuousOn (fun s ↦ intFactorP F W 0 s) (Set.Icc 0 t) := by
        have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) t ht.1 τ : ℝ)) :=
          continuous_subtype_val.comp continuous_projIcc
        have hgc : Continuous (fun τ ↦ F.«λP» (totalMass (W (Set.projIcc 0 t ht.1 τ)))) :=
          (hlamP_cont.mono hsub_t).comp_continuous hproj fun _ ↦ Subtype.prop _
        refine (intervalIntegral.continuous_primitive
          (fun a b ↦ hgc.intervalIntegrable (μ := volume) a b) 0).continuousOn.congr fun s hs ↦ ?_
        rw [intFactorP_def]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hτ
        rw [Set.projIcc_of_mem ht.1 ⟨hτ.1, hτ.2.trans hs.2⟩]
      have he1 : ContinuousOn (fun s ↦ Real.exp (-intFactorP F W s t)) (Set.Icc 0 t) := by
        have hdiff : ContinuousOn (fun s ↦ intFactorP F W s t) (Set.Icc 0 t) := by
          refine (continuousOn_const (c := intFactorP F W 0 t) |>.sub hprim).congr fun s hs ↦ ?_
          dsimp only [Pi.sub_apply]
          rw [intFactorP_def, intFactorP_def, intFactorP_def]
          have h1i : IntervalIntegrable (fun τ ↦ F.«λP» (totalMass (W τ))) volume 0 s :=
            (hlamP_cont.mono
              (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ (hsub_t hs))).intervalIntegrable
          have h2i : IntervalIntegrable (fun τ ↦ F.«λP» (totalMass (W τ))) volume s t :=
            (hlamP_cont.mono (Set.uIcc_subset_Icc (hsub_t hs) ht)).intervalIntegrable
          linarith [intervalIntegral.integral_add_adjacent_intervals h1i h2i]
        exact Real.continuous_exp.comp_continuousOn hdiff.neg
      have hsrc : ContinuousOn (fun s ↦ mildSourceP F K P W s) (Set.Icc 0 t) := by
        rw [show (fun s ↦ mildSourceP F K P W s) =
            fun s ↦ birthP F K (P s) (W s) + F.«λR» (totalMass (P s)) • W s from
          funext fun s ↦ mildSourceP_def F K P W s]
        exact (continuousOn_birthP_curve' (hP_cont.mono hsub_t) (hW_cont.mono hsub_t)
          fun s hs ↦ hnn s (hsub_t hs)).add ((hlamR_cont.mono hsub_t).smul (hW_cont.mono hsub_t))
      exact (he1.smul (Continuous.comp_continuousOn
        (g := fun q : ℝ × DamageDensity ↦ charShift q.1 q.2)
        (f := fun s ↦ (vP * (t - s), mildSourceP F K P W s)) continuous_charShift
        ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.prodMk
          hsrc))).intervalIntegrable_of_Icc ht.1
    have hint_W_full : IntervalIntegrable
        (fun s ↦ Real.exp (-intFactorR F P s t) •
          dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s))) volume 0 t := by
      have hprim : ContinuousOn (fun s ↦ intFactorR F P 0 s) (Set.Icc 0 t) := by
        have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) t ht.1 τ : ℝ)) :=
          continuous_subtype_val.comp continuous_projIcc
        have hgc : Continuous (fun τ ↦ F.«λR» (totalMass (P (Set.projIcc 0 t ht.1 τ)))) :=
          (hlamR_cont.mono hsub_t).comp_continuous hproj fun _ ↦ Subtype.prop _
        refine (intervalIntegral.continuous_primitive
          (fun a b ↦ hgc.intervalIntegrable (μ := volume) a b) 0).continuousOn.congr fun s hs ↦ ?_
        rw [intFactorR_def]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hτ
        rw [Set.projIcc_of_mem ht.1 ⟨hτ.1, hτ.2.trans hs.2⟩]
      have he1 : ContinuousOn (fun s ↦ Real.exp (-intFactorR F P s t)) (Set.Icc 0 t) := by
        have hdiff : ContinuousOn (fun s ↦ intFactorR F P s t) (Set.Icc 0 t) := by
          refine (continuousOn_const (c := intFactorR F P 0 t) |>.sub hprim).congr fun s hs ↦ ?_
          dsimp only [Pi.sub_apply]
          rw [intFactorR_def, intFactorR_def, intFactorR_def]
          have h1i : IntervalIntegrable (fun τ ↦ F.«λR» (totalMass (P τ))) volume 0 s :=
            (hlamR_cont.mono
              (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ (hsub_t hs))).intervalIntegrable
          have h2i : IntervalIntegrable (fun τ ↦ F.«λR» (totalMass (P τ))) volume s t :=
            (hlamR_cont.mono (Set.uIcc_subset_Icc (hsub_t hs) ht)).intervalIntegrable
          linarith [intervalIntegral.integral_add_adjacent_intervals h1i h2i]
        exact Real.continuous_exp.comp_continuousOn hdiff.neg
      have hbw : ContinuousOn (fun s ↦ birthW F K (P s) (W s)) (Set.Icc 0 t) :=
        continuousOn_birthW_curve' (hP_cont.mono hsub_t) (hW_cont.mono hsub_t)
          fun s hs ↦ hnn s (hsub_t hs)
      exact (he1.smul (Continuous.comp_continuousOn
        (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
        (f := fun s ↦ (t - s, birthW F K (P s) (W s)))
        (continuous_dampedCharShift δ hvW)
        ((continuous_const.sub continuous_id).continuousOn.prodMk hbw))).intervalIntegrable_of_Icc
          ht.1
    have hsub1 : Set.uIcc (0 : ℝ) T₁ ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le hT₁, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right (by linarith)
    have hsub2 : Set.uIcc T₁ t ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le (by linarith : T₁ ≤ t), Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_left hT₁
    constructor
    · -- Stem mild equation at t = T₁ + r
      have hP1 := (h1fix T₁ ⟨hT₁, le_rfl⟩).1
      have hP2 := (h2fix r hr_mem).1
      have hPt_val : P t = P₂ r := by rw [ht_eq]; exact hP_right r hr_mem
      rw [hPt_val, hP2, mildRHS_P_def, mildRHS_P_def, hP1, mildRHS_P_def]
      have hint_P1 : IntervalIntegrable
          (fun s ↦ Real.exp (-intFactorP F W₁ s T₁) •
            charShift (vP * (T₁ - s)) (mildSourceP F K P₁ W₁ s)) volume 0 T₁ := by
        have hsubT1 : Set.Icc (0 : ℝ) T₁ ⊆ Set.Icc (0 : ℝ) (T₁ + T₂) :=
          Set.Icc_subset_Icc_right (le_add_of_nonneg_right hT₂)
        have hlam1_cont : ContinuousOn (fun τ ↦ F.«λP» (totalMass (W₁ τ))) (Set.Icc 0 T₁) :=
          (hlamP_cont.mono hsubT1).congr fun τ hτ ↦ by dsimp only; rw [hW_left hτ]
        have hprim1 : ContinuousOn (fun s ↦ intFactorP F W₁ 0 s) (Set.Icc 0 T₁) := by
          have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) T₁ hT₁ τ : ℝ)) :=
            continuous_subtype_val.comp continuous_projIcc
          have hgc : Continuous (fun τ ↦ F.«λP» (totalMass (W₁ (Set.projIcc 0 T₁ hT₁ τ)))) :=
            hlam1_cont.comp_continuous hproj fun _ ↦ Subtype.prop _
          refine (intervalIntegral.continuous_primitive
            (fun a b ↦ hgc.intervalIntegrable (μ := volume) a b) 0).continuousOn.congr fun s hs ↦ ?_
          rw [intFactorP_def]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le hs.1] at hτ
          rw [Set.projIcc_of_mem hT₁ ⟨hτ.1, hτ.2.trans hs.2⟩]
        have he1 : ContinuousOn (fun s ↦ Real.exp (-intFactorP F W₁ s T₁)) (Set.Icc 0 T₁) := by
          have hdiff : ContinuousOn (fun s ↦ intFactorP F W₁ s T₁) (Set.Icc 0 T₁) := by
            refine (continuousOn_const (c := intFactorP F W₁ 0 T₁) |>.sub hprim1).congr
              fun s hs ↦ ?_
            dsimp only [Pi.sub_apply]
            rw [intFactorP_def, intFactorP_def, intFactorP_def]
            have ha1 := (hlam1_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT₁⟩ hs)).intervalIntegrable
              (μ := volume)
            have ha2 := (hlam1_cont.mono (Set.uIcc_subset_Icc hs ⟨hT₁, le_rfl⟩)).intervalIntegrable
              (μ := volume)
            linarith [intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
          exact Real.continuous_exp.comp_continuousOn hdiff.neg
        have hsrc1 : ContinuousOn (fun s ↦ mildSourceP F K P₁ W₁ s) (Set.Icc 0 T₁) := by
          rw [show (fun s ↦ mildSourceP F K P₁ W₁ s) =
              fun s ↦ birthP F K (P₁ s) (W₁ s) + F.«λR» (totalMass (P₁ s)) • W₁ s from
            funext fun s ↦ mildSourceP_def F K P₁ W₁ s]
          exact (continuousOn_birthP_curve' h1P h1W h1nn).add
            (((IsStandingFeedback.«continuousOn_λR» (F := F)).comp
              (continuous_totalMass.comp_continuousOn h1P)
              fun s hs ↦ totalMass_nonneg_of_isNonnegDensity (h1nn s hs).1).smul h1W)
        exact (he1.smul (Continuous.comp_continuousOn
          (g := fun q : ℝ × DamageDensity ↦ charShift q.1 q.2)
          (f := fun s ↦ (vP * (T₁ - s), mildSourceP F K P₁ W₁ s)) continuous_charShift
          ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.prodMk
            hsrc1))).intervalIntegrable_of_Icc hT₁
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_P_full.mono_set hsub1)
        (hint_P_full.mono_set hsub2)]
      rw [← charShiftCLM_apply, map_add, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm
        (charShiftCLM (vP * r)) hint_P1, smul_add, smul_smul, ← Real.exp_add,
        ← intervalIntegral.integral_smul, charShiftCLM_apply,
        ← charShift_add (mul_nonneg hvP hr0) (mul_nonneg hvP hT₁),
        show vP * r + vP * T₁ = vP * t by dsimp only [r]; ring,
        show -(intFactorP F W₂ 0 r) + -(intFactorP F W₁ 0 T₁) = -intFactorP F W 0 t by
          rw [hintP_split ⟨le_rfl, hT₁⟩]; ring, add_assoc]
      congr 1; congr 1
      · refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT₁] at hs
        rw [map_smul, smul_smul, ← Real.exp_add, charShiftCLM_apply,
          ← charShift_add (mul_nonneg hvP hr0) (mul_nonneg hvP (sub_nonneg.mpr hs.2)),
          show vP * r + vP * (T₁ - s) = vP * (t - s) by dsimp only [r]; ring,
          show -(intFactorP F W₂ 0 r) + -(intFactorP F W₁ s T₁) = -intFactorP F W s t by
            rw [hintP_split hs]; ring,
          mildSourceP_def, mildSourceP_def, hP_left hs, hW_left hs]
      · have hsh := intervalIntegral.integral_comp_add_left
          (fun s ↦ Real.exp (-intFactorP F W s t) •
            charShift (vP * (t - s)) (mildSourceP F K P W s)) T₁ (a := 0) (b := r)
        rw [add_zero, ← ht_eq] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hr0] at hu
        have huT : u ∈ Set.Icc (0 : ℝ) T₂ := ⟨hu.1, hu.2.trans hr2⟩
        rw [hintP_tail hu, show t - (T₁ + u) = r - u by dsimp only [r]; ring,
          mildSourceP_def, mildSourceP_def, hP_right u huT, hW_right u huT]
    · -- TD mild equation at t = T₁ + r
      have hW1 := (h1fix T₁ ⟨hT₁, le_rfl⟩).2
      have hW2 := (h2fix r hr_mem).2
      have hWt_val : W t = W₂ r := by rw [ht_eq]; exact hW_right r hr_mem
      rw [hWt_val, hW2, mildRHS_W_def, mildRHS_W_def, hW1, mildRHS_W_def]
      have hint_W1 : IntervalIntegrable
          (fun s ↦ Real.exp (-intFactorR F P₁ s T₁) •
            dampedCharShift δ hvW (T₁ - s) (birthW F K (P₁ s) (W₁ s))) volume 0 T₁ := by
        have hsubT1 : Set.Icc (0 : ℝ) T₁ ⊆ Set.Icc (0 : ℝ) (T₁ + T₂) :=
          Set.Icc_subset_Icc_right (le_add_of_nonneg_right hT₂)
        have hlam1_cont : ContinuousOn (fun τ ↦ F.«λR» (totalMass (P₁ τ))) (Set.Icc 0 T₁) :=
          (hlamR_cont.mono hsubT1).congr fun τ hτ ↦ by dsimp only; rw [hP_left hτ]
        have hprim1 : ContinuousOn (fun s ↦ intFactorR F P₁ 0 s) (Set.Icc 0 T₁) := by
          have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) T₁ hT₁ τ : ℝ)) :=
            continuous_subtype_val.comp continuous_projIcc
          have hgc : Continuous (fun τ ↦ F.«λR» (totalMass (P₁ (Set.projIcc 0 T₁ hT₁ τ)))) :=
            hlam1_cont.comp_continuous hproj fun _ ↦ Subtype.prop _
          refine (intervalIntegral.continuous_primitive
            (fun a b ↦ hgc.intervalIntegrable (μ := volume) a b) 0).continuousOn.congr fun s hs ↦ ?_
          rw [intFactorR_def]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le hs.1] at hτ
          rw [Set.projIcc_of_mem hT₁ ⟨hτ.1, hτ.2.trans hs.2⟩]
        have he1 : ContinuousOn (fun s ↦ Real.exp (-intFactorR F P₁ s T₁)) (Set.Icc 0 T₁) := by
          have hdiff : ContinuousOn (fun s ↦ intFactorR F P₁ s T₁) (Set.Icc 0 T₁) := by
            refine (continuousOn_const (c := intFactorR F P₁ 0 T₁) |>.sub hprim1).congr
              fun s hs ↦ ?_
            dsimp only [Pi.sub_apply]
            rw [intFactorR_def, intFactorR_def, intFactorR_def]
            have ha1 := (hlam1_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT₁⟩ hs)).intervalIntegrable
              (μ := volume)
            have ha2 := (hlam1_cont.mono (Set.uIcc_subset_Icc hs ⟨hT₁, le_rfl⟩)).intervalIntegrable
              (μ := volume)
            linarith [intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
          exact Real.continuous_exp.comp_continuousOn hdiff.neg
        have hbw1 : ContinuousOn (fun s ↦ birthW F K (P₁ s) (W₁ s)) (Set.Icc 0 T₁) :=
          continuousOn_birthW_curve' h1P h1W h1nn
        exact (he1.smul (Continuous.comp_continuousOn
          (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
          (f := fun s ↦ (T₁ - s, birthW F K (P₁ s) (W₁ s)))
          (continuous_dampedCharShift δ hvW)
          ((continuous_const.sub continuous_id).continuousOn.prodMk
            hbw1))).intervalIntegrable_of_Icc hT₁
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_W_full.mono_set hsub1)
        (hint_W_full.mono_set hsub2)]
      rw [← dampedCharShiftCLM_apply, map_add, map_smul,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (dampedCharShiftCLM δ hvW r) hint_W1,
        smul_add, smul_smul, ← Real.exp_add, ← intervalIntegral.integral_smul,
        dampedCharShiftCLM_apply, ← dampedCharShift_add δ hvW hr0 hT₁,
        show r + T₁ = t by dsimp only [r]; ring,
        show -(intFactorR F P₂ 0 r) + -(intFactorR F P₁ 0 T₁) = -intFactorR F P 0 t by
          rw [hintR_split ⟨le_rfl, hT₁⟩]; ring, add_assoc]
      congr 1; congr 1
      · refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT₁] at hs
        rw [map_smul, smul_smul, ← Real.exp_add, dampedCharShiftCLM_apply,
          ← dampedCharShift_add δ hvW hr0 (sub_nonneg.mpr hs.2),
          show r + (T₁ - s) = t - s by dsimp only [r]; ring,
          show -(intFactorR F P₂ 0 r) + -(intFactorR F P₁ s T₁) = -intFactorR F P s t by
            rw [hintR_split hs]; ring,
          hP_left hs, hW_left hs]
      · have hsh := intervalIntegral.integral_comp_add_left
          (fun s ↦ Real.exp (-intFactorR F P s t) •
            dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s))) T₁ (a := 0) (b := r)
        rw [add_zero, ← ht_eq] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hr0] at hu
        have huT : u ∈ Set.Icc (0 : ℝ) T₂ := ⟨hu.1, hu.2.trans hr2⟩
        rw [hintR_tail hu, show t - (T₁ + u) = r - u by dsimp only [r]; ring,
          hP_right u huT, hW_right u huT]

/-- Existence and uniqueness of nonnegative mild solutions on every finite horizon `[0, H]`
(`0 ≤ H`), obtained by iterating local Picard contraction steps with the a priori mass bound
`mildSol_mass_bound`. -/
theorem existsUnique_mildSolOn (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ} (hvP : 0 ≤ vP)
    {P₀ W₀ : DamageDensity} (hP₀ : IsNonnegDensity P₀) (hW₀ : IsNonnegDensity W₀)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ P W : ℝ → DamageDensity,
      IsMildSolOn F K δ hvW vP P₀ W₀ H P W ∧
      ∀ P' W' : ℝ → DamageDensity,
        IsMildSolOn F K δ hvW vP P₀ W₀ H P' W' →
        Set.EqOn P' P (Set.Icc 0 H) ∧ Set.EqOn W' W (Set.Icc 0 H) := by
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  set M_max : ℝ := (‖P₀‖ + ‖W₀‖) * Real.exp (M_P * H)
  have hMmax0 : 0 ≤ M_max := by positivity
  obtain ⟨τ, hτ, hloc⟩ := exists_local_mildSol_uniform_step F hMmax0
  have hstep : ∀ k : ℕ, ∃ P W : ℝ → DamageDensity,
      IsMildSolOn F K δ hvW vP P₀ W₀ (min ((k : ℝ) * τ) H) P W := by
    intro k; induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_left hH]
      obtain ⟨P, W, hsol, _⟩ := hloc K δ hvW vP hP₀ hW₀
        (by
          have h1 : (1 : ℝ) ≤ Real.exp (M_P * H) := Real.one_le_exp (mul_nonneg hMP0 hH)
          dsimp only [M_max]; nlinarith [norm_nonneg P₀, norm_nonneg W₀])
        le_rfl hτ.le
      exact ⟨P, W, hsol⟩
    | succ k ih =>
      obtain ⟨P₁, W₁, h1⟩ := ih
      set T₁ : ℝ := min ((k : ℝ) * τ) H
      set T_next : ℝ := min (((k + 1 : ℕ) : ℝ) * τ) H
      have hT₁0 : 0 ≤ T₁ := le_min (mul_nonneg (Nat.cast_nonneg k) hτ.le) hH
      have hT₁_le : T₁ ≤ T_next := min_le_min_right H (by push_cast; nlinarith)
      have hT₁_H : T₁ ≤ H := min_le_right _ _
      set T₂ : ℝ := T_next - T₁
      have hT₂0 : 0 ≤ T₂ := sub_nonneg.mpr hT₁_le
      have hT₂_le : T₂ ≤ τ := by
        dsimp only [T₂]
        rcases le_total ((k : ℝ) * τ) H with hle | hge
        · rw [show T₁ = (k : ℝ) * τ from min_eq_left hle]
          have : T_next ≤ ((k + 1 : ℕ) : ℝ) * τ := min_le_left _ _
          push_cast at this; linarith
        · rw [show T₁ = H from min_eq_right hge,
            show T_next = H from min_eq_right (hge.trans (by push_cast; nlinarith)), sub_self]
          exact hτ.le
      have hmass_T₁ : ‖P₁ T₁‖ + ‖W₁ T₁‖ ≤ M_max :=
        (mildSol_mass_bound hvW hvP hM_P h1 ⟨hT₁0, le_rfl⟩).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT₁_H hMP0))
            (add_nonneg (norm_nonneg P₀) (norm_nonneg W₀)))
      obtain ⟨_, _, h1nn, _⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ T₁ P₁ W₁).mp h1
      obtain ⟨P₂, W₂, h2, _⟩ := hloc K δ hvW vP (h1nn T₁ ⟨hT₁0, le_rfl⟩).1
        (h1nn T₁ ⟨hT₁0, le_rfl⟩).2 hmass_T₁ hT₂0 hT₂_le
      have hcat := isMildSolOn_concat hvW hvP hT₁0 hT₂0 h1 h2
      rw [show T₁ + T₂ = T_next by dsimp only [T₂]; ring] at hcat
      exact ⟨concatCurve T₁ P₁ P₂, concatCurve T₁ W₁ W₂, hcat⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (H / τ)
  obtain ⟨P, W, hsol⟩ := hstep N
  rw [min_eq_right ((div_lt_iff₀ hτ).mp hN).le] at hsol
  exact ⟨P, W, hsol, fun P' W' hsol' ↦ eqOn_of_isMildSolOn hvW hsol' hsol⟩

/-- **Theorem `thm:balance-laws` (Global well-posedness and exact balance laws for totals)**:
under Assumption `ass:basic` (`IsStandingFeedback F`, `IsBalancedInheritance K`,
`IsStandingDeathProfile δ`, `P₀, W₀ ∈ L¹_+([0, ∞))`) with transport speeds `vP, vW > 0`,
the damage-structured PDE system admits a unique global nonnegative mild solution
`(P, W) ∈ C([0, ∞); L¹([0, ∞)) × L¹([0, ∞)))`. Moreover, the total masses satisfy the exact
balance laws (`eq:balance_laws_general`) at every `t > 0` (with right derivatives on `[0, ∞)` at
all `t ≥ 0`) and initial conditions `totalMass (P 0) = ‖P₀‖`, `totalMass (W 0) = ‖W₀‖`. -/
theorem existsUnique_global_mildSol_and_balance_laws (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vP vW : ℝ} (hvP : 0 < vP) (hvW : 0 < vW)
    {P₀ W₀ : DamageDensity} (hP₀ : IsNonnegDensity P₀) (hW₀ : IsNonnegDensity W₀) :
    ∃ P W : ℝ → DamageDensity,
      IsGlobalMildSol F K δ hvW vP P₀ W₀ P W ∧
      totalMass (P 0) = ‖P₀‖ ∧ totalMass (W 0) = ‖W₀‖ ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ totalMass (P s))
        ((F.p₁ (totalMass (W t)) - F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
          totalMass (P t) + F.«λR» (totalMass (P t)) * totalMass (W t)) (Set.Ici 0) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ totalMass (W s))
        ((1 - F.p₁ (totalMass (W t)) + F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
          totalMass (P t) - F.«λR» (totalMass (P t)) * totalMass (W t) - mortalityFlux δ (W t))
        (Set.Ici 0) t) ∧
      (∀ t > (0 : ℝ), HasDerivAt (fun s ↦ totalMass (P s))
        ((F.p₁ (totalMass (W t)) - F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
          totalMass (P t) + F.«λR» (totalMass (P t)) * totalMass (W t)) t) ∧
      (∀ t > (0 : ℝ), HasDerivAt (fun s ↦ totalMass (W s))
        ((1 - F.p₁ (totalMass (W t)) + F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
          totalMass (P t) - F.«λR» (totalMass (P t)) * totalMass (W t) - mortalityFlux δ (W t))
        t) ∧
      ∀ P' W' : ℝ → DamageDensity,
        IsGlobalMildSol F K δ hvW vP P₀ W₀ P' W' →
        Set.EqOn P' P (Set.Ici 0) ∧ Set.EqOn W' W (Set.Ici 0) := by
  classical
  have hfin : ∀ n : ℕ, ∃ PW : (ℝ → DamageDensity) × (ℝ → DamageDensity),
      IsMildSolOn F K δ hvW vP P₀ W₀ (n : ℝ) PW.1 PW.2 := fun n ↦ by
    obtain ⟨P, W, hsol, _⟩ :=
      existsUnique_mildSolOn F K δ hvW hvP.le hP₀ hW₀ (Nat.cast_nonneg n)
    exact ⟨(P, W), hsol⟩
  choose PW hPW using hfin
  have hagree : ∀ {m n : ℕ}, m ≤ n →
      Set.EqOn (PW m).1 (PW n).1 (Set.Icc 0 (m : ℝ)) ∧
      Set.EqOn (PW m).2 (PW n).2 (Set.Icc 0 (m : ℝ)) := fun {m n} hmn ↦
    eqOn_of_isMildSolOn hvW (hPW m) ((hPW n).restrict (Nat.cast_le.mpr hmn))
  let P : ℝ → DamageDensity := fun t ↦ (PW (⌈max t 0⌉₊ + 1)).1 t
  let W : ℝ → DamageDensity := fun t ↦ (PW (⌈max t 0⌉₊ + 1)).2 t
  have hPW_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) (n : ℝ) →
      P t = (PW n).1 t ∧ W t = (PW n).2 t := fun n t ht ↦ by
    let m : ℕ := ⌈max t 0⌉₊ + 1
    have htm : t ∈ Set.Icc (0 : ℝ) (m : ℝ) :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    rcases le_total m n with hmn | hnm
    · exact ⟨(hagree hmn).1 htm, (hagree hmn).2 htm⟩
    · exact ⟨((hagree hnm).1 ht).symm, ((hagree hnm).2 ht).symm⟩
  have hlt : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  have hglobal : IsGlobalMildSol F K δ hvW vP P₀ W₀ P W := by
    rw [isGlobalMildSol_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      let n : ℕ := ⌈t.1⌉₊ + 1
      have hnt : t.1 < (n : ℝ) := hlt t.1
      have hnhds : Set.Icc (0 : ℝ) (n : ℝ) ∈ 𝓝[Set.Ici 0] t.1 :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hnt))
          fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      obtain ⟨hPn, _, _, _⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ (n : ℝ) (PW n).1 (PW n).2).mp
        (hPW n)
      have hc : ContinuousWithinAt P (Set.Icc 0 (n : ℝ)) t.1 :=
        (hPn t.1 ⟨t.2, hnt.le⟩).congr (fun _ hs ↦ (hPW_eq n hs).1)
          (hPW_eq n ⟨t.2, hnt.le⟩).1
      exact (continuousWithinAt_iff_continuousAt_domRestrict P t.2).mp
        (hc.mono_of_mem_nhdsWithin hnhds)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      let n : ℕ := ⌈t.1⌉₊ + 1
      have hnt : t.1 < (n : ℝ) := hlt t.1
      have hnhds : Set.Icc (0 : ℝ) (n : ℝ) ∈ 𝓝[Set.Ici 0] t.1 :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hnt))
          fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      obtain ⟨_, hWn, _, _⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ (n : ℝ) (PW n).1 (PW n).2).mp
        (hPW n)
      have hc : ContinuousWithinAt W (Set.Icc 0 (n : ℝ)) t.1 :=
        (hWn t.1 ⟨t.2, hnt.le⟩).congr (fun _ hs ↦ (hPW_eq n hs).2)
          (hPW_eq n ⟨t.2, hnt.le⟩).2
      exact (continuousWithinAt_iff_continuousAt_domRestrict W t.2).mp
        (hc.mono_of_mem_nhdsWithin hnhds)
    · intro t ht
      let n : ℕ := ⌈t⌉₊ + 1
      have htn : t ∈ Set.Icc (0 : ℝ) (n : ℝ) := ⟨ht, (hlt t).le⟩
      obtain ⟨_, _, hnnn, _⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ (n : ℝ) (PW n).1 (PW n).2).mp
        (hPW n)
      rw [(hPW_eq n htn).1, (hPW_eq n htn).2]
      exact hnnn t htn
    · intro t ht
      let n : ℕ := ⌈t⌉₊ + 1
      have htn : t ∈ Set.Icc (0 : ℝ) (n : ℝ) := ⟨ht, (hlt t).le⟩
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) (n : ℝ) := Set.Icc_subset_Icc_right (hlt t).le
      obtain ⟨_, _, _, hfixn⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ (n : ℝ) (PW n).1 (PW n).2).mp
        (hPW n)
      rw [(hPW_eq n htn).1, (hPW_eq n htn).2,
        mildRHS_P_congr ht (fun _ hs ↦ (hPW_eq n (hsub hs)).1)
          (fun _ hs ↦ (hPW_eq n (hsub hs)).2),
        mildRHS_W_congr hvW ht (fun _ hs ↦ (hPW_eq n (hsub hs)).1)
          (fun _ hs ↦ (hPW_eq n (hsub hs)).2)]
      exact hfixn t htn
  have h0P : P 0 = P₀ := ((hglobal.restrict_Icc 0).at_zero le_rfl).1
  have h0W : W 0 = W₀ := ((hglobal.restrict_Icc 0).at_zero le_rfl).2
  have hdP_Ici : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ totalMass (P s))
      ((F.p₁ (totalMass (W t)) - F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
        totalMass (P t) + F.«λR» (totalMass (P t)) * totalMass (W t)) (Set.Ici 0) t := by
    intro t ht
    have hsolT := hglobal.restrict_Icc (t + 1)
    have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    exact (isMildSolOn_hasDerivWithinAt_totalMass_P hvW hvP.le hsolT
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hdW_Ici : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ totalMass (W s))
      ((1 - F.p₁ (totalMass (W t)) + F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
        totalMass (P t) - F.«λR» (totalMass (P t)) * totalMass (W t) - mortalityFlux δ (W t))
      (Set.Ici 0) t := by
    intro t ht
    have hsolT := hglobal.restrict_Icc (t + 1)
    have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    exact (isMildSolOn_hasDerivWithinAt_totalMass_W hvW hsolT
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  refine ⟨P, W, hglobal,
    by rw [h0P, totalMass_eq_norm_of_isNonnegDensity hP₀],
    by rw [h0W, totalMass_eq_norm_of_isNonnegDensity hW₀],
    hdP_Ici, hdW_Ici,
    fun t ht ↦ (hdP_Ici t ht.le).hasDerivAt (Ici_mem_nhds ht),
    fun t ht ↦ (hdW_Ici t ht.le).hasDerivAt (Ici_mem_nhds ht),
    fun P' W' hsol' ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · exact (eqOn_of_isMildSolOn hvW (hsol'.restrict_Icc t) (hglobal.restrict_Icc t)).1
      ⟨ht, le_rfl⟩
  · exact (eqOn_of_isMildSolOn hvW (hsol'.restrict_Icc t) (hglobal.restrict_Icc t)).2
      ⟨ht, le_rfl⟩

/-! ### Exact Uniform-Death Closure (`cor:uniform-death-closure`) and Non-Constant `δ` Breakdown -/

/-- **Corollary `cor:uniform-death-closure` (Exact two-compartment PDE-to-ODE closure)**:
when $\delta(x) \equiv \delta_0 > 0$ is constant, the mortality flux reduces to
$\delta_0 \bar W(t)$, and the total masses $z(t) = (\bar P(t), \bar W(t))$ of any global
nonnegative mild PDE solution solve the closed planar ODE system `reducedField F δ₀`
(`eq:reduced_balance`) on `[0, ∞)` staying in `[0, ∞)²`, coinciding identically with the unique
global forward ODE solution started from `(‖P₀‖, ‖W₀‖)`. -/
theorem uniform_death_closure {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ₀ : ℝ} [IsStandingDeathProfile (fun _ : ℝ ↦ δ₀)]
    {vP vW : ℝ} (hvP : 0 < vP) (hvW : 0 < vW)
    {P₀ W₀ : DamageDensity} (hP₀ : IsNonnegDensity P₀) (hW₀ : IsNonnegDensity W₀)
    {P W : ℝ → DamageDensity}
    (hsol : IsGlobalMildSol F K (fun _ ↦ δ₀) hvW vP P₀ W₀ P W) :
    let z : ℝ → ℝ × ℝ := fun t ↦ (totalMass (P t), totalMass (W t))
    (∀ t ≥ (0 : ℝ), mortalityFlux (fun _ ↦ δ₀) (W t) = δ₀ * totalMass (W t)) ∧
    ODE.IsGlobalForwardODESol (reducedField F δ₀) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (‖P₀‖, ‖W₀‖) z ∧
    (∀ t > (0 : ℝ), HasDerivAt z (reducedField F δ₀ (z t)) t) ∧
    (∀ y : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedField F δ₀) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
        (‖P₀‖, ‖W₀‖) y → Set.EqOn z y (Set.Ici 0)) := by
  intro z
  obtain ⟨_, _, hnn_g, _⟩ := (isGlobalMildSol_iff F K (fun _ ↦ δ₀) hvW vP P₀ W₀ P W).mp hsol
  have hz0 : z 0 = (‖P₀‖, ‖W₀‖) := by
    have h0 := (hsol.restrict_Icc 0).at_zero le_rfl
    dsimp only [z]
    rw [h0.1, h0.2, totalMass_eq_norm_of_isNonnegDensity hP₀,
      totalMass_eq_norm_of_isNonnegDensity hW₀]
  have hmem : ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := fun t ht ↦
    ⟨totalMass_nonneg_of_isNonnegDensity (hnn_g t ht).1,
      totalMass_nonneg_of_isNonnegDensity (hnn_g t ht).2⟩
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (reducedField F δ₀ (z t)) (Set.Ici 0) t := by
    intro t ht
    have hsolT := hsol.restrict_Icc (t + 1)
    have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    have hdP := (isMildSolOn_hasDerivWithinAt_totalMass_P hvW hvP.le hsolT
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    have hdW := (isMildSolOn_hasDerivWithinAt_totalMass_W hvW hsolT
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    rw [mortalityFlux_const] at hdW
    have hdW' : HasDerivWithinAt (fun s ↦ totalMass (W s))
        ((reducedField F δ₀ (z t)).2) (Set.Ici 0) t := by
      rw [reducedField_snd]; convert hdW using 1; ring
    have hdP' : HasDerivWithinAt (fun s ↦ totalMass (P s))
        ((reducedField F δ₀ (z t)).1) (Set.Ici 0) t := by
      rw [reducedField_fst]; exact hdP
    exact hdP'.prodMk hdW'
  have hode : ODE.IsGlobalForwardODESol (reducedField F δ₀)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (‖P₀‖, ‖W₀‖) z := ⟨hz0, hmem, hderiv⟩
  refine ⟨fun t _ ↦ mortalityFlux_const δ₀ (W t), hode, fun t ht ↦ hode.hasDerivAt ht,
    fun y hy ↦ ODE.eqOn_Ici_of_locallyLipschitzOn
      (locallyLipschitzOn_reducedField_nonnegQuad F δ₀) hode hy⟩

/-- **Identifiability characterization via effective mortality (`subsubsec:identifiability_delta`,
`eq:delta_eff`, Remark)**: for a global nonnegative mild solution with strictly positive TD mass
$\bar W(t) > 0$ on $[0, \infty)$, the aggregate trajectory $(\bar P, \bar W)$ satisfies the closed
uniform-death ODE `reducedField F δ₀` if and only if $\delta_{\mathrm{eff}}(W(t)) = \delta_0$ for
all $t \ge 0$. -/
theorem effectiveMortality_const_iff_closure {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vP vW : ℝ} (hvP : 0 < vP) (hvW : 0 < vW)
    {P₀ W₀ : DamageDensity} (hP₀ : IsNonnegDensity P₀) (hW₀ : IsNonnegDensity W₀)
    {P W : ℝ → DamageDensity} (hsol : IsGlobalMildSol F K δ hvW vP P₀ W₀ P W)
    (hWpos : ∀ t ≥ (0 : ℝ), 0 < totalMass (W t)) (δ₀ : ℝ) :
    ODE.IsGlobalForwardODESol (reducedField F δ₀) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
        (‖P₀‖, ‖W₀‖) (fun t ↦ (totalMass (P t), totalMass (W t))) ↔
      ∀ t ≥ (0 : ℝ), effectiveMortality δ (W t) = δ₀ := by
  obtain ⟨_, _, hnn_g, _⟩ := (isGlobalMildSol_iff F K δ hvW vP P₀ W₀ P W).mp hsol
  have hdW_exact : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ totalMass (W s))
      ((1 - F.p₁ (totalMass (W t)) + F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
        totalMass (P t) - F.«λR» (totalMass (P t)) * totalMass (W t) - mortalityFlux δ (W t))
      (Set.Ici 0) t := fun t ht ↦ by
    have hsolT := hsol.restrict_Icc (t + 1)
    have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    exact (isMildSolOn_hasDerivWithinAt_totalMass_W hvW hsolT
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  constructor
  · intro hode t ht
    have hode_W : HasDerivWithinAt (fun s ↦ totalMass (W s))
        (reducedField F δ₀ (totalMass (P t), totalMass (W t))).2 (Set.Ici 0) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hode.hasDerivWithinAt ht)
    have huniq := uniqueDiffOn_Ici (0 : ℝ) t ht
    have heq : (1 - F.p₁ (totalMass (W t)) + F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
          totalMass (P t) - F.«λR» (totalMass (P t)) * totalMass (W t) - mortalityFlux δ (W t) =
        (reducedField F δ₀ (totalMass (P t), totalMass (W t))).2 := by
      rw [← (hdW_exact t ht).derivWithin huniq, hode_W.derivWithin huniq]
    rw [reducedField_snd] at heq
    have hflux : mortalityFlux δ (W t) = δ₀ * totalMass (W t) := by linarith
    rw [effectiveMortality_def, hflux, mul_div_cancel_right₀ _ (hWpos t ht).ne']
  · intro heff
    have h0 := (hsol.restrict_Icc 0).at_zero le_rfl
    refine ⟨by simp only [h0.1, h0.2, totalMass_eq_norm_of_isNonnegDensity hP₀,
        totalMass_eq_norm_of_isNonnegDensity hW₀],
      fun t ht ↦ ⟨totalMass_nonneg_of_isNonnegDensity (hnn_g t ht).1,
        totalMass_nonneg_of_isNonnegDensity (hnn_g t ht).2⟩, fun t ht ↦ ?_⟩
    have hsolT := hsol.restrict_Icc (t + 1)
    have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    have hdP := (isMildSolOn_hasDerivWithinAt_totalMass_P hvW hvP.le hsolT
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    have hdW := hdW_exact t ht
    have hflux : mortalityFlux δ (W t) = δ₀ * totalMass (W t) := by
      rw [mortalityFlux_eq_effectiveMortality_mul δ (hWpos t ht).ne', heff t ht]
    rw [hflux] at hdW
    have hdP' : HasDerivWithinAt (fun s ↦ totalMass (P s))
        (reducedField F δ₀ (totalMass (P t), totalMass (W t))).1 (Set.Ici 0) t := by
      rw [reducedField_fst]; exact hdP
    have hdW' : HasDerivWithinAt (fun s ↦ totalMass (W s))
        (reducedField F δ₀ (totalMass (P t), totalMass (W t))).2 (Set.Ici 0) t := by
      rw [reducedField_snd]; convert hdW using 1; ring
    exact hdP'.prodMk hdW'

private lemma mortalityFlux_step_unitInterval {c₁ c₂ : ℝ} :
    mortalityFlux (fun x : ℝ ↦ if x < 1 then c₁ else c₂) unitIntervalDensity = c₁ := by
  rw [mortalityFlux_def]
  have hae : (fun x ↦ (if x < 1 then c₁ else c₂) * (unitIntervalDensity : ℝ → ℝ) x)
      =ᵐ[damageMeasure] Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ c₁) := by
    have hIcc : (unitIntervalDensity : ℝ → ℝ) =ᵐ[damageMeasure]
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) :=
      MeasureTheory.indicatorConstLp_coeFn
    have hne1 : ∀ᵐ x ∂damageMeasure, x ≠ (1 : ℝ) :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [hIcc, hne1] with x hx h1
    rw [hx]
    by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1
    · have hlt : x < 1 := lt_of_le_of_ne hmem.2 h1
      simp [hmem, hlt]
    · simp [hmem]
  rw [integral_congr_ae hae]
  change (∫ x in Set.Ici (0 : ℝ), Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ c₁) x) = c₁
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    show Set.Icc (0 : ℝ) 1 ∩ Set.Ici 0 = Set.Icc 0 1 from
      Set.inter_eq_left.mpr (fun _ hx ↦ hx.1),
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
  norm_num

private lemma mortalityFlux_step_shiftedUnitInterval {c₁ c₂ : ℝ} :
    mortalityFlux (fun x : ℝ ↦ if x < 1 then c₁ else c₂)
      (charShift 1 unitIntervalDensity) = c₂ := by
  rw [mortalityFlux_def]
  have hIcc : (unitIntervalDensity : ℝ → ℝ) =ᵐ[damageMeasure]
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) :=
    MeasureTheory.indicatorConstLp_coeFn
  have hIcc_vol := (ae_restrict_iff' measurableSet_Ici).mp hIcc
  have hshift_ae := (measurePreserving_add_left volume (-1 : ℝ)).quasiMeasurePreserving.ae hIcc_vol
  have hae : (fun x ↦ (if x < 1 then c₁ else c₂) * (charShift 1 unitIntervalDensity : ℝ → ℝ) x)
      =ᵐ[damageMeasure] Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ c₂) := by
    filter_upwards [charShift_ae_eq 1 unitIntervalDensity, ae_restrict_of_ae hshift_ae]
      with x hx1 hx2
    rw [hx1]
    by_cases h1 : 1 ≤ x
    · have hsub := hx2 (show 0 ≤ -1 + x by linarith)
      rw [show -1 + x = x - 1 by ring] at hsub
      have hnotlt : ¬ x < 1 := not_lt.mpr h1
      simp only [h1, hnotlt, ↓reduceIte, hsub]
      by_cases h2 : x ≤ 2
      · have hm1 : x - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hm2 : x ∈ Set.Icc (1 : ℝ) 2 := ⟨h1, h2⟩
        simp [hm1, hm2]
      · have hm1 : x - 1 ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ h2 (by linarith [h.2])
        have hm2 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ h2 h.2
        simp [hm1, hm2]
    · have hm2 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ h1 h.1
      simp [h1, hm2]
  rw [integral_congr_ae hae]
  change (∫ x in Set.Ici (0 : ℝ), Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ c₂) x) = c₂
  have hinter : Set.Icc (1 : ℝ) 2 ∩ Set.Ici 0 = Set.Icc 1 2 :=
    Set.inter_eq_left.mpr fun _ hx ↦ show (0 : ℝ) ≤ _ by linarith [hx.1]
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
  norm_num

/-- **Non-constant mortality breaks flux closure (`subsec:nonconstant_delta_breaks`,
`eq:delta_eff`)**: for any two-level step death profile $\delta(x) = c_1 \mathbf{1}_{x < 1} +
c_2 \mathbf{1}_{x \ge 1}$ with $0 \le c_1 < c_2$, there exist nonnegative densities
$W_1, W_2 \in L^1_+([0, \infty))$ with identical total mass $\bar W_1 = \bar W_2 = 1$ yet strictly
different mortality fluxes ($c_1 < c_2$) and strictly different effective mortalities. -/
theorem nonconstant_death_breaks_closure_flux {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) :
    let δ : ℝ → ℝ := fun x ↦ if x < 1 then c₁ else c₂
    IsStandingDeathProfile δ ∧
    ∃ W₁ W₂ : DamageDensity,
      IsNonnegDensity W₁ ∧ IsNonnegDensity W₂ ∧
      totalMass W₁ = 1 ∧ totalMass W₂ = 1 ∧
      mortalityFlux δ W₁ = c₁ ∧ mortalityFlux δ W₂ = c₂ ∧
      effectiveMortality δ W₁ < effectiveMortality δ W₂ := by
  intro δ
  refine ⟨isStandingDeathProfile_step hc₁ (hc₁.trans hlt.le),
    unitIntervalDensity, charShift 1 unitIntervalDensity,
    isNonnegDensity_unitIntervalDensity,
    isNonnegDensity_charShift 1 isNonnegDensity_unitIntervalDensity,
    totalMass_unitIntervalDensity,
    totalMass_charShift_unitIntervalDensity zero_le_one,
    mortalityFlux_step_unitInterval, mortalityFlux_step_shiftedUnitInterval, ?_⟩
  rw [effectiveMortality_def, effectiveMortality_def, totalMass_unitIntervalDensity,
    totalMass_charShift_unitIntervalDensity zero_le_one,
    mortalityFlux_step_unitInterval, mortalityFlux_step_shiftedUnitInterval, div_one, div_one]
  exact hlt

/-- **Dynamical breakdown of 2D closure under non-constant mortality
(`subsec:nonconstant_delta_breaks`, Remark)**: under a two-level step death profile with
$0 \le c_1 < c_2$, two global nonnegative PDE mild solutions starting from the SAME total masses
$(\bar P(0), \bar W(0)) = (0, 1)$ have strictly different initial right derivatives
$\frac{d\bar W}{dt}(0^+) = -\lambda_R(0) - c_1 \neq -\lambda_R(0) - c_2$; hence no autonomous
scalar vector field $\Phi(\bar P, \bar W)$ can close the total-mass dynamics. -/
theorem nonconstant_death_breaks_closure_dynamics (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [IsBalancedInheritance K]
    {vP vW : ℝ} (hvP : 0 < vP) (hvW : 0 < vW)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) :
    let δ : ℝ → ℝ := fun x ↦ if x < 1 then c₁ else c₂
    have : IsStandingDeathProfile δ := isStandingDeathProfile_step hc₁ (hc₁.trans hlt.le)
    ∃ (P₁ W₁ P₂ W₂ : ℝ → DamageDensity),
      IsGlobalMildSol F K δ hvW vP 0 unitIntervalDensity P₁ W₁ ∧
      IsGlobalMildSol F K δ hvW vP 0 (charShift 1 unitIntervalDensity) P₂ W₂ ∧
      totalMass (P₁ 0) = totalMass (P₂ 0) ∧ totalMass (W₁ 0) = totalMass (W₂ 0) ∧
      HasDerivWithinAt (fun s ↦ totalMass (W₁ s)) (-F.«λR» 0 - c₁) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun s ↦ totalMass (W₂ s)) (-F.«λR» 0 - c₂) (Set.Ici 0) 0 ∧
      ¬ ∃ Φ : ℝ × ℝ → ℝ,
        HasDerivWithinAt (fun s ↦ totalMass (W₁ s)) (Φ (totalMass (P₁ 0), totalMass (W₁ 0)))
          (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun s ↦ totalMass (W₂ s)) (Φ (totalMass (P₂ 0), totalMass (W₂ 0)))
          (Set.Ici 0) 0 := by
  intro δ
  have : IsStandingDeathProfile δ := isStandingDeathProfile_step hc₁ (hc₁.trans hlt.le)
  obtain ⟨P₁, W₁, hsol₁, h0P₁, h0W₁, _, hdW₁, _, _, _⟩ :=
    existsUnique_global_mildSol_and_balance_laws F K δ hvP hvW isNonnegDensity_zero
      isNonnegDensity_unitIntervalDensity
  obtain ⟨P₂, W₂, hsol₂, h0P₂, h0W₂, _, hdW₂, _, _, _⟩ :=
    existsUnique_global_mildSol_and_balance_laws F K δ hvP hvW isNonnegDensity_zero
      (isNonnegDensity_charShift 1 isNonnegDensity_unitIntervalDensity)
  have h1_0 := (hsol₁.restrict_Icc 0).at_zero le_rfl
  have h2_0 := (hsol₂.restrict_Icc 0).at_zero le_rfl
  have hP₁0 : totalMass (P₁ 0) = 0 := by rw [h0P₁, norm_zero]
  have hP₂0 : totalMass (P₂ 0) = 0 := by rw [h0P₂, norm_zero]
  have hW₁0 : totalMass (W₁ 0) = 1 := by rw [h0W₁, norm_unitIntervalDensity]
  have hW₂0 : totalMass (W₂ 0) = 1 := by
    rw [h0W₂, norm_charShift_of_nonneg zero_le_one, norm_unitIntervalDensity]
  have hd1 : HasDerivWithinAt (fun s ↦ totalMass (W₁ s)) (-F.«λR» 0 - c₁) (Set.Ici 0) 0 := by
    have h := hdW₁ 0 le_rfl
    rw [hP₁0, hW₁0, h1_0.2, mortalityFlux_step_unitInterval] at h
    convert h using 1; ring
  have hd2 : HasDerivWithinAt (fun s ↦ totalMass (W₂ s)) (-F.«λR» 0 - c₂) (Set.Ici 0) 0 := by
    have h := hdW₂ 0 le_rfl
    rw [hP₂0, hW₂0, h2_0.2, mortalityFlux_step_shiftedUnitInterval] at h
    convert h using 1; ring
  refine ⟨P₁, W₁, P₂, W₂, hsol₁, hsol₂, by rw [hP₁0, hP₂0], by rw [hW₁0, hW₂0], hd1, hd2, ?_⟩
  rintro ⟨Φ, hΦ1, hΦ2⟩
  rw [hP₁0, hW₁0] at hΦ1
  rw [hP₂0, hW₂0] at hΦ2
  have huniq := uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl
  have heq1 : -F.«λR» 0 - c₁ = Φ (0, 1) := by
    rw [← hd1.derivWithin huniq, hΦ1.derivWithin huniq]
  have heq2 : -F.«λR» 0 - c₂ = Φ (0, 1) := by
    rw [← hd2.derivWithin huniq, hΦ2.derivWithin huniq]
  linarith

/-! ### End-to-End PDE-to-Nash Convergence Witness on the Reference Hill Family -/

/-- **End-to-end PDE-to-ODE-to-Nash witness (`tab:params`, `thm:balance-laws`,
`cor:uniform-death-closure`, `thm:nash_equiv`, `thm:global_convergence`)**: for the reference Hill
parameterization `refHillCoeffs`, symmetric inheritance kernel `symmInheritanceKernel`, uniform
death rate `refDelta`, unit transport speeds `vP = vW = 1`, and nontrivial nonnegative initial
densities `P₀ = W₀ = unitIntervalDensity`, the damage-structured PDE admits a unique global
nonnegative mild solution `(P, W)` whose total masses `(totalMass (P t), totalMass (W t))` solve
the closed planar ODE `reducedField refHillCoeffs.toFeedback refDelta` and converge as `t → ∞` to
the unique interior Nash equilibrium `z* ∈ (0, ∞)²` (`337 / 100 < z*.2 < 338 / 100`). -/
theorem refHillCoeffs_global_pde_closure_and_convergence :
    ∃ (P W : ℝ → DamageDensity) (zStar : ℝ × ℝ),
      IsGlobalMildSol refHillCoeffs.toFeedback symmInheritanceKernel (fun _ ↦ refDelta)
        zero_lt_one 1 unitIntervalDensity unitIntervalDensity P W ∧
      IsInteriorEquilibrium refHillCoeffs.toFeedback refDelta zStar ∧
      (337 / 100 : ℝ) < zStar.2 ∧ zStar.2 < 338 / 100 ∧
      Tendsto (fun t ↦ (totalMass (P t), totalMass (W t))) atTop (𝓝 zStar) := by
  obtain ⟨P, W, hsol, _, _, _, _, _, _, _⟩ :=
    existsUnique_global_mildSol_and_balance_laws refHillCoeffs.toFeedback symmInheritanceKernel
      (fun _ ↦ refDelta) zero_lt_one zero_lt_one
      isNonnegDensity_unitIntervalDensity isNonnegDensity_unitIntervalDensity
  obtain ⟨_, hode, _, _⟩ := uniform_death_closure zero_lt_one zero_lt_one
    isNonnegDensity_unitIntervalDensity isNonnegDensity_unitIntervalDensity hsol
  obtain ⟨⟨zStar, hzStar, _⟩, hconv⟩ := refHillCoeffs_existsUnique_and_global_convergence
  obtain ⟨hlo, hhi, hlim⟩ := hconv zStar hzStar
  have h1 : (0 : ℝ) < ‖unitIntervalDensity‖ := by rw [norm_unitIntervalDensity]; norm_num
  exact ⟨P, W, zStar, hsol, hzStar, hlo, hhi, (hlim _ _ h1 h1 hode).1⟩

end Papers.arxiv_2603_12713
