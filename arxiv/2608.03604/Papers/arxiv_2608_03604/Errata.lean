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

public import Papers.arxiv_2608_03604.GeneralExistence
public import Papers.arxiv_2608_03604.Mode23Trajectory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.OrderClosed

/-!
# Formalization Notes: Counterexamples and Non-Vacuity Witnesses (Phase 1)

This module formalizes concrete counterexamples to the un-repaired source statements of Theorem
2.5 and Lemma 4.1, together with standing-hypothesis
non-vacuity witnesses for the repaired theorems, under standard Lean axioms:

1. **Theorem 2.5**:
   - `thm_existence_counterexample` and `thm_existence_refuted`: for `defaultRegionParams`,
     `p = 1`, `q = 2`, and negative feedback $\rho(x) = -6 x$ (which violates
     `HasPositiveClusterSpeed ρ 1 2` since $1 + \rho(1/3) = -1 < 0$), no mode $1:2$ PCS exists
     for any $g \in [0, 1)$.
   - `thm_existence_repaired_nonvacuous`: under `HasPositiveClusterSpeed`, `defaultRegionParams`
     with $\rho(x) = \frac{9}{5} x$ admits a mode $1:2$ PCS solving the cluster ODE.
2. **Lemma 4.1**:
   - `lem23gw_counterexample_without_r2_lt_w` and `lem23gw_unrepaired_refuted`: omitting the
     condition $r_2 < w = M_2(0)$ permits an explicit positive-feedback mode $2:3$ PCS with
     $s_2 < g < r_1$ following $\mathbf{r_1 s_1 r_2 s_2 1}$ whose reset values satisfy
     $g = 1/4 \neq 23/100 = g_{\mathrm{formula}}$ and $w = 13/20 \neq 1 - g$.
   - `lem23gw_repaired_nonvacuous`: `explicitMode23Params 2` with $\rho(x) = 5 x$ satisfies all
     hypotheses of `mode23_gw_formulas` (including $r_2 < M_2(0)$) and the exact formulas.

## Source correspondence

- `Asymmetric_Positive_Feedback.tex`:
  - Theorem 2.5 (`\label{thm:existence}`, lines 743–746): `thm_existence_counterexample`,
    `thm_existence_refuted`, `thm_existence_repaired_nonvacuous`.
  - Lemma 4.1 (`\label{lem:23gw}`, lines 1795–1801): `lem23gw_counterexample_without_r2_lt_w`,
    `lem23gw_unrepaired_refuted`, `lem23gw_repaired_nonvacuous`.
-/

public section

namespace Papers.arxiv_2608_03604

/-! ### Piecewise-Smooth Calculus Barrier Helpers -/

private lemma gt_of_hasDerivAt_one_above {f : ℝ → ℝ} {a b r : ℝ} {E : Finset ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hfa : r < f a)
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ E → r < f t → HasDerivAt f 1 t) :
    ∀ t ∈ Set.Icc a b, r < f t := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₀, ht₀, hft₀⟩
  let A : Set ℝ := {t ∈ Set.Icc a b | f t ≤ r}
  have hA_ne : A.Nonempty := ⟨t₀, ht₀, hft₀⟩
  have hA_bdd : BddBelow A := ⟨a, fun _ hx ↦ hx.1.1⟩
  have hA_closed : IsClosed A :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set u : ℝ := sInf A
  have huA : u ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have hau : a < u := by
    refine lt_of_le_of_ne huA.1.1 fun heq ↦ ?_
    have : f a ≤ r := heq ▸ huA.2
    linarith
  have haff := affine_eq_of_hasDerivAt_const_except_finset
    (hcont.mono (Set.Icc_subset_Icc le_rfl huA.1.2))
    (fun t ht htE ↦ by
      have ht_gt : r < f t := by
        by_contra hle
        push Not at hle
        have htA : t ∈ A := ⟨⟨ht.1.le, ht.2.le.trans huA.1.2⟩, hle⟩
        exact (csInf_le hA_bdd htA).not_gt ht.2
      exact hderiv t ⟨ht.1, ht.2.trans_le huA.1.2⟩ htE ht_gt)
    le_rfl hau.le le_rfl
  linarith [huA.2]

private lemma ge_of_hasDerivAt_one_below {f : ℝ → ℝ} {a b r : ℝ} {E : Finset ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hfa : r ≤ f a)
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ E → f t < r → HasDerivAt f 1 t) :
    ∀ t ∈ Set.Icc a b, r ≤ f t := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₀, ht₀, hft₀⟩
  let B : Set ℝ := {t ∈ Set.Icc a t₀ | r ≤ f t}
  have hB_ne : B.Nonempty := ⟨a, ⟨le_rfl, ht₀.1⟩, hfa⟩
  have hB_bdd : BddAbove B := ⟨t₀, fun _ hx ↦ hx.1.2⟩
  have hB_closed : IsClosed B :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl ht₀.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  set s : ℝ := sSup B
  have hsB : s ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
  have hst₀ : s < t₀ := by
    refine lt_of_le_of_ne hsB.1.2 fun heq ↦ ?_
    have : r ≤ f t₀ := heq ▸ hsB.2
    linarith
  have haff := affine_eq_of_hasDerivAt_const_except_finset
    (hcont.mono (Set.Icc_subset_Icc hsB.1.1 ht₀.2))
    (fun t ht htE ↦ by
      have ht_lt : f t < r := by
        by_contra hle
        push Not at hle
        have htB : t ∈ B := ⟨⟨hsB.1.1.trans ht.1.le, ht.2.le⟩, hle⟩
        exact (le_csSup hB_bdd htB).not_gt ht.1
      exact hderiv t ⟨hsB.1.1.trans_lt ht.1, ht.2.trans_le ht₀.2⟩ htE ht_lt)
    le_rfl hst₀.le le_rfl
  linarith [hsB.2]

/-! ### Erratum 1: Counterexample and Non-Vacuity for Theorem 2.5 -/

/-- Counterexample to the un-repaired Theorem 2.5 (`Asymmetric_Positive_Feedback.tex:743-746`):
with `defaultRegionParams`, $p = 1$, $q = 2$, and negative feedback $\rho(x) = -6 x$, no mode
$1:2$ PCS exists for any $g \in [0, 1)$. -/
theorem thm_existence_counterexample :
    let ρ : ℝ → ℝ := fun x ↦ -6 * x
    ¬ ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ X : ℝ → ClusterState 1 2,
      IsModePCS defaultRegionParams ρ 1 2 g X := by
  intro ρ ⟨g, hg, X, τ, X_cycle, hcyc⟩
  set P : RegionParams := defaultRegionParams
  rcases hcyc with ⟨_, _, _, hτ_pos, _, hX_eq, _, hsyncC, hD0_0_fn, hM0_0_fn, _, _, _,
    hODE, _, hshift_g, hlast_d, _⟩
  let D₀ : ℝ → ℝ := fun t ↦ (X_cycle t).daughter 0
  let D₁ : ℝ → ℝ := fun t ↦ (X_cycle t).daughter 1
  let M₀ : ℝ → ℝ := fun t ↦ (X_cycle t).mother 0
  have hXc0 : X_cycle 0 = X 0 := hX_eq 0 ⟨le_rfl, hτ_pos⟩
  have hD0_0 : D₀ 0 = 0 := by
    change (X_cycle 0).daughter 0 = 0
    rw [hXc0]
    exact hD0_0_fn (by decide)
  have hM0_0 : M₀ 0 = g := by
    change (X_cycle 0).mother 0 = g
    rw [hXc0]
    exact hM0_0_fn (by decide)
  have hsync : ∀ t ∈ Set.Icc (0 : ℝ) τ, M₀ t = D₁ t := fun t ht ↦
    hsyncC t ht 0 (by decide)
  have hD1_0 : D₁ 0 = g := by
    rw [← hsync 0 ⟨le_rfl, hτ_pos.le⟩, hM0_0]
  have hD0_τ : D₀ τ = g := hshift_g (by decide)
  have hD1_τ : D₁ τ = 1 := hlast_d (by decide)
  rcases hODE with ⟨hcontD, _, E, hderiv⟩
  have hcontD0 : ContinuousOn D₀ (Set.Icc 0 τ) := hcontD 0
  have hcontD1 : ContinuousOn D₁ (Set.Icc 0 τ) := hcontD 1
  have hvel_le : ∀ (Y : ClusterState 1 2) (pos : ℝ),
      clusterPointVelocity P ρ Y pos ≤ 1 := by
    intro Y pos
    rw [clusterPointVelocity_def]
    split_ifs
    · have hI : 0 ≤ clusterSignalingFraction P Y := clusterSignalingFraction_nonneg P Y
      dsimp [ρ]
      linarith
    · exact le_rfl
  have hD0_upper : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ τ →
      D₀ t₂ - D₀ t₁ ≤ 1 * (t₂ - t₁) :=
    upper_growth_of_hasDerivAt_except_finset hcontD0
      (fun t ht htE ↦ ⟨_, (hderiv t ht htE).1 0, hvel_le _ _⟩)
  have hD1_upper : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ τ →
      D₁ t₂ - D₁ t₁ ≤ 1 * (t₂ - t₁) :=
    upper_growth_of_hasDerivAt_except_finset hcontD1
      (fun t ht htE ↦ ⟨_, (hderiv t ht htE).1 1, hvel_le _ _⟩)
  have hg_le_τ : g ≤ τ := by
    have h := hD0_upper le_rfl hτ_pos.le le_rfl
    linarith [hD0_0, hD0_τ]
  have h1g_le_τ : 1 - g ≤ τ := by
    have h := hD1_upper le_rfl hτ_pos.le le_rfl
    linarith [hD1_0, hD1_τ]
  have hτ_ge_half : (1 / 2 : ℝ) ≤ τ := by linarith
  -- Step A: D₀ t = t on [0, min τ (55/100)], hence on [0, 4/10]
  set T₀ : ℝ := min τ (55 / 100)
  have hT₀_pos : 0 < T₀ := lt_min hτ_pos (by norm_num)
  have hT₀_le_τ : T₀ ≤ τ := min_le_left _ _
  have hT₀_le_r₁ : T₀ ≤ 55 / 100 := min_le_right _ _
  have hD0_on_T₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, D₀ t = t := by
    have haff := affine_eq_of_hasDerivAt_const_except_finset
      (hcontD0.mono (Set.Icc_subset_Icc le_rfl hT₀_le_τ))
      (fun t ht htE ↦ by
        have ht_τ : t ∈ Set.Ioo 0 τ := ⟨ht.1, ht.2.trans_le hT₀_le_τ⟩
        have hup := hD0_upper le_rfl ht.1.le (ht.2.le.trans hT₀_le_τ)
        have hlt_r₁ : D₀ t < P.r₁ := by
          have : P.r₁ = 55 / 100 := rfl
          linarith [hD0_0, ht.2]
        have hnotR : D₀ t ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inl (not_le.mpr hlt_r₁)
        have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) hnotR
        simpa [D₀, hv] using (hderiv t ht_τ htE).1 0)
    intro t ht
    have h := haff le_rfl ht.1 ht.2
    linarith [hD0_0]
  have hD0_on_04 : ∀ t ∈ Set.Icc (0 : ℝ) (4 / 10), D₀ t = t := fun t ht ↦
    hD0_on_T₀ t ⟨ht.1, ht.2.trans (le_min (by linarith) (by norm_num))⟩
  -- Step B: D₁ (1/10) ≤ 7/10
  have hD1_gt_to_end : ∀ a : ℝ, 0 ≤ a → a ≤ τ → 7 / 10 < D₁ a →
      ∀ t ∈ Set.Icc a τ, 7 / 10 < D₁ t := by
    intro a ha haτ hDa
    have hcont_sub : ContinuousOn D₁ (Set.Icc a τ) :=
      hcontD1.mono (Set.Icc_subset_Icc ha le_rfl)
    exact gt_of_hasDerivAt_one_above hcont_sub hDa
      (fun t ht htE hft ↦ by
        have hnotR : D₁ t ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr (by simpa [P] using hft))
        have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) hnotR
        simpa [D₁, hv] using (hderiv t ⟨ha.trans_lt ht.1, ht.2⟩ htE).1 1)
  have hD1_01 : D₁ (1 / 10) ≤ 7 / 10 := by
    by_contra hgt
    push Not at hgt
    have h110_le : (1 / 10 : ℝ) ≤ τ := by linarith
    have hgt_on := hD1_gt_to_end (1 / 10) (by norm_num) h110_le hgt
    have hcont_sub : ContinuousOn D₁ (Set.Icc (1 / 10 : ℝ) τ) :=
      hcontD1.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    have haff := affine_eq_of_hasDerivAt_const_except_finset hcont_sub
      (fun t ht htE ↦ by
        have hft : 7 / 10 < D₁ t := hgt_on t ⟨ht.1.le, ht.2.le⟩
        have hnotR : D₁ t ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr (by simpa [P] using hft))
        have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) hnotR
        simpa [D₁, hv] using (hderiv t ⟨by linarith [ht.1], ht.2⟩ htE).1 1)
      le_rfl h110_le le_rfl
    linarith [hD1_τ]
  -- Step C: D₁ (4/10) ≤ 7/10 and hence 7/10 ≤ τ
  have hI_on_01_04 : ∀ t ∈ Set.Ioo (1 / 10 : ℝ) (4 / 10),
      1 / 3 ≤ clusterSignalingFraction P (X_cycle t) := by
    classical
    intro t ht
    have h0_memS : (X_cycle t).daughter 0 ∈ P.signalingRegion := by
      have hD0t : D₀ t = t := hD0_on_04 t ⟨by linarith [ht.1], ht.2.le⟩
      rw [RegionParams.mem_signalingRegion_iff]
      change P.s₁ ≤ D₀ t ∧ D₀ t ≤ P.s₂
      rw [hD0t]
      exact ⟨by simpa [P] using ht.1.le, by simpa [P] using ht.2.le⟩
    rw [clusterSignalingFraction_def]
    set F := Finset.univ.filter fun i : Fin 2 ↦ (X_cycle t).daughter i ∈ P.signalingRegion
    have hcard : 1 ≤ F.card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_memS⟩⟩
    have hnum : (1 : ℝ) ≤ ((F.card +
        (Finset.univ.filter fun j : Fin 1 ↦ (X_cycle t).mother j ∈ P.signalingRegion).card :
          ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right_of_le hcard
    have hden : ((1 + 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [hden]
    linarith
  have hvel1_on_R : ∀ t ∈ Set.Ioo (1 / 10 : ℝ) (4 / 10),
      D₁ t ∈ P.responsiveRegion →
      clusterPointVelocity P ρ (X_cycle t) (D₁ t) ≤ -1 := by
    intro t ht hR
    rw [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR]
    have hI := hI_on_01_04 t ht
    dsimp [ρ]
    linarith
  have hD1_04 : D₁ (4 / 10) ≤ 7 / 10 := by
    by_contra hgt04
    push Not at hgt04
    have hge_on : ∀ t ∈ Set.Icc (1 / 10 : ℝ) (4 / 10), 7 / 10 ≤ D₁ t := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨a, ha, ha_lt⟩
      have ha_lt_04 : a < 4 / 10 := by
        refine lt_of_le_of_ne ha.2 fun heq ↦ ?_
        rw [heq] at ha_lt
        linarith
      let B : Set ℝ := {t ∈ Set.Icc a (4 / 10) | 7 / 10 ≤ D₁ t}
      have hB_ne : B.Nonempty := ⟨4 / 10, ⟨ha_lt_04.le, le_rfl⟩, hgt04.le⟩
      have hB_bdd : BddBelow B := ⟨a, fun _ hx ↦ hx.1.1⟩
      have hcont_a04 : ContinuousOn D₁ (Set.Icc a (4 / 10)) :=
        hcontD1.mono (Set.Icc_subset_Icc (by linarith [ha.1]) (by linarith))
      have hB_closed : IsClosed B :=
        hcont_a04.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      set t₂ : ℝ := sInf B
      have ht₂B : t₂ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
      have ha_lt_t₂ : a < t₂ := by
        refine lt_of_le_of_ne ht₂B.1.1 fun heq ↦ ?_
        have : 7 / 10 ≤ D₁ a := heq ▸ ht₂B.2
        linarith
      have hcont_at₂ : ContinuousOn D₁ (Set.Icc a t₂) :=
        hcontD1.mono (Set.Icc_subset_Icc (by linarith [ha.1]) (by linarith [ht₂B.1.2]))
      have hcont_at : ContinuousWithinAt D₁ (Set.Icc a t₂) t₂ :=
        hcont_at₂.continuousWithinAt ⟨ha_lt_t₂.le, le_rfl⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        (hcont_at (Ioi_mem_nhds (by linarith [ht₂B.2] : (55 / 100 : ℝ) < D₁ t₂)))
      let t₁ : ℝ := max a (t₂ - δ / 2)
      have hat₁ : a ≤ t₁ := le_max_left _ _
      have ht₁t₂ : t₁ < t₂ := max_lt ha_lt_t₂ (by linarith)
      have hcont_t₁t₂ : ContinuousOn D₁ (Set.Icc t₁ t₂) :=
        hcont_at₂.mono (Set.Icc_subset_Icc hat₁ le_rfl)
      have hup := upper_growth_of_hasDerivAt_except_finset (E := E) hcont_t₁t₂
        (fun t ht htE ↦ by
          have ht_in : t ∈ Set.Ioo (1 / 10) (4 / 10) :=
            ⟨by linarith [ha.1, hat₁, ht.1], by linarith [ht.2, ht₂B.1.2]⟩
          have ht_a_t₂ : t ∈ Set.Icc a t₂ := ⟨hat₁.trans ht.1.le, ht.2.le⟩
          have hdist : dist t t₂ < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
            have : t₂ - t₁ ≤ δ / 2 := by
              have := le_max_right a (t₂ - δ / 2)
              dsimp [t₁]; linarith
            linarith [ht.1]
          have hlo : 55 / 100 < D₁ t := hδ ⟨hdist, ht_a_t₂⟩
          have hhi : D₁ t < 7 / 10 := by
            by_contra hge
            push Not at hge
            have htB : t ∈ B := ⟨⟨ht_a_t₂.1, ht.2.le.trans ht₂B.1.2⟩, hge⟩
            exact (csInf_le hB_bdd htB).not_gt ht.2
          have hR : D₁ t ∈ P.responsiveRegion :=
            ⟨by simpa [P] using hlo.le, by simpa [P] using hhi.le⟩
          exact ⟨_, (hderiv t ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩ htE).1 1,
            hvel1_on_R t ht_in hR⟩)
        le_rfl ht₁t₂.le le_rfl
      have hD1_t₁ : D₁ t₁ < 7 / 10 := by
        by_contra hge
        push Not at hge
        have ht₁B : t₁ ∈ B := ⟨⟨hat₁, ht₁t₂.le.trans ht₂B.1.2⟩, hge⟩
        exact (csInf_le hB_bdd ht₁B).not_gt ht₁t₂
      linarith [ht₂B.2]
    have hD1_01_eq : D₁ (1 / 10) = 7 / 10 :=
      le_antisymm hD1_01 (hge_on (1 / 10) ⟨le_rfl, by norm_num⟩)
    let S₀ : Set ℝ := {t ∈ Set.Icc (1 / 10 : ℝ) (4 / 10) | 7 / 10 < D₁ t}
    have hS₀_ne : S₀.Nonempty := ⟨4 / 10, ⟨by norm_num, le_rfl⟩, hgt04⟩
    have hS₀_bdd : BddBelow S₀ := ⟨1 / 10, fun _ hx ↦ hx.1.1⟩
    set t₀ : ℝ := sInf S₀
    have ht₀_ge : 1 / 10 ≤ t₀ := le_csInf hS₀_ne fun _ hx ↦ hx.1.1
    have ht₀_le : t₀ ≤ 4 / 10 := csInf_le hS₀_bdd ⟨⟨by norm_num, le_rfl⟩, hgt04⟩
    have ht₀_eq : t₀ = 1 / 10 := by
      by_contra hne
      have hlt : 1 / 10 < t₀ := lt_of_le_of_ne ht₀_ge (Ne.symm hne)
      obtain ⟨t, ⟨ht_Ioo, htE⟩⟩ := ((Set.Ioo_infinite hlt).sdiff E.finite_toSet).nonempty
      have ht_const : D₁ =ᶠ[nhds t] fun _ ↦ (7 / 10 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
        have hs_Icc : s ∈ Set.Icc (1 / 10 : ℝ) (4 / 10) := ⟨hs.1.le, hs.2.le.trans ht₀_le⟩
        have hs_le : D₁ s ≤ 7 / 10 := by
          by_contra hs_gt
          push Not at hs_gt
          exact (csInf_le hS₀_bdd ⟨hs_Icc, hs_gt⟩).not_gt hs.2
        exact le_antisymm hs_le (hge_on s hs_Icc)
      have hder0 : HasDerivAt D₁ 0 t :=
        (hasDerivAt_const t (7 / 10)).congr_of_eventuallyEq ht_const
      have ht_01_04 : t ∈ Set.Ioo (1 / 10 : ℝ) (4 / 10) := ⟨ht_Ioo.1, ht_Ioo.2.trans_le ht₀_le⟩
      have hDt : D₁ t = 7 / 10 := ht_const.self_of_nhds
      have hR : D₁ t ∈ P.responsiveRegion := by
        rw [hDt, RegionParams.mem_responsiveRegion_iff]
        dsimp [P]; norm_num
      have hder_neg := (hderiv t ⟨by linarith [ht_01_04.1], by linarith [ht_01_04.2]⟩ htE).1 1
      have hvel_neg := hvel1_on_R t ht_01_04 hR
      have heq := hder0.unique hder_neg
      linarith
    have hgt_Ioo : ∀ t ∈ Set.Ioo (1 / 10 : ℝ) (4 / 10), 7 / 10 < D₁ t := by
      intro t ht
      have ht₀_lt : t₀ < t := by rw [ht₀_eq]; exact ht.1
      obtain ⟨s, hsS, hst⟩ := exists_lt_of_csInf_lt hS₀_ne ht₀_lt
      have hs_le : s ≤ t := hst.le
      have hcont_st : ContinuousOn D₁ (Set.Icc s t) :=
        hcontD1.mono (Set.Icc_subset_Icc (by linarith [hsS.1.1]) (by linarith [ht.2]))
      exact gt_of_hasDerivAt_one_above hcont_st hsS.2
        (fun x hx hxE hfx ↦ by
          have hnotR : D₁ x ∉ P.responsiveRegion := by
            rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
            exact Or.inr (not_le.mpr (by simpa [P] using hfx))
          have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle x) hnotR
          simpa [D₁, hv] using (hderiv x ⟨by linarith [hsS.1.1, hx.1],
            by linarith [hx.2, ht.2]⟩ hxE).1 1)
        t ⟨hs_le, le_rfl⟩
    have hcont_01_04 : ContinuousOn D₁ (Set.Icc (1 / 10 : ℝ) (4 / 10)) :=
      hcontD1.mono (Set.Icc_subset_Icc (by norm_num) (by linarith))
    have haff_04 := affine_eq_of_hasDerivAt_const_except_finset hcont_01_04
      (fun t ht htE ↦ by
        have hft := hgt_Ioo t ht
        have hnotR : D₁ t ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr (by simpa [P] using hft))
        have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) hnotR
        simpa [D₁, hv] using (hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩ htE).1 1)
      le_rfl (by norm_num) le_rfl
    have hD1_04_eq1 : D₁ (4 / 10) = 1 := by linarith
    have hgt_04_τ := hD1_gt_to_end (4 / 10) (by norm_num) (by linarith) (by linarith)
    have hcont_04_τ : ContinuousOn D₁ (Set.Icc (4 / 10 : ℝ) τ) :=
      hcontD1.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    have haff_τ := affine_eq_of_hasDerivAt_const_except_finset hcont_04_τ
      (fun t ht htE ↦ by
        have hft := hgt_04_τ t ⟨ht.1.le, ht.2.le⟩
        have hnotR : D₁ t ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inr (not_le.mpr (by simpa [P] using hft))
        have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) hnotR
        simpa [D₁, hv] using (hderiv t ⟨by linarith [ht.1], ht.2⟩ htE).1 1)
      le_rfl (by linarith) le_rfl
    linarith [hD1_τ]
  have hτ_ge_07 : (7 / 10 : ℝ) ≤ τ := by
    have h := hD1_upper (show (0 : ℝ) ≤ 4 / 10 by norm_num) (by linarith) le_rfl
    linarith [hD1_τ]
  -- Step D: 0.55 ≤ g and 0.55 ≤ D₁ = M₀ on [0, τ], forcing I = 0 on (0.55, τ) and (0, 0.1)
  have hD0_055 : D₀ (55 / 100) = 55 / 100 :=
    hD0_on_T₀ (55 / 100) ⟨by norm_num, le_min (by linarith) le_rfl⟩
  have hcontD0_hi : ContinuousOn D₀ (Set.Icc (55 / 100 : ℝ) τ) :=
    hcontD0.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hD0_ge : ∀ t ∈ Set.Icc (55 / 100 : ℝ) τ, 55 / 100 ≤ D₀ t :=
    ge_of_hasDerivAt_one_below hcontD0_hi hD0_055.ge
      (fun t ht htE hft ↦ by
        have hnotR : D₀ t ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inl (not_le.mpr (by simpa [P] using hft))
        have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) hnotR
        simpa [D₀, hv] using (hderiv t ⟨by linarith [ht.1], ht.2⟩ htE).1 0)
  have hg_ge : 55 / 100 ≤ g := by
    rw [← hD0_τ]
    exact hD0_ge τ ⟨by linarith, le_rfl⟩
  have hD1_ge : ∀ t ∈ Set.Icc (0 : ℝ) τ, 55 / 100 ≤ D₁ t :=
    ge_of_hasDerivAt_one_below hcontD1 (by linarith [hD1_0])
      (fun t ht htE hft ↦ by
        have hnotR : D₁ t ∉ P.responsiveRegion := by
          rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
          exact Or.inl (not_le.mpr (by simpa [P] using hft))
        have hv := clusterPointVelocity_of_notMem_responsiveRegion P ρ (X_cycle t) hnotR
        simpa [D₁, hv] using (hderiv t ht htE).1 1)
  have hM0_ge : ∀ t ∈ Set.Icc (0 : ℝ) τ, 55 / 100 ≤ M₀ t := fun t ht ↦ by
    rw [hsync t ht]
    exact hD1_ge t ht
  have hI_zero_hi : ∀ t ∈ Set.Ioo (55 / 100 : ℝ) τ,
      clusterSignalingFraction P (X_cycle t) = 0 := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc 0 τ := ⟨by linarith [ht.1], ht.2.le⟩
    refine clusterSignalingFraction_eq_zero_of_notMem P (X_cycle t) (fun i ↦ ?_) (fun j ↦ ?_)
    · fin_cases i
      · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (by
          have := hD0_ge t ⟨ht.1.le, ht.2.le⟩; dsimp [P]; linarith))
      · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (by have := hD1_ge t ht_Icc; dsimp [P]; linarith))
    · fin_cases j
      rw [RegionParams.mem_signalingRegion_iff, not_and_or]
      exact Or.inr (not_le.mpr (by have := hM0_ge t ht_Icc; dsimp [P]; linarith))
  have haff_D0_hi := affine_eq_of_hasDerivAt_const_except_finset hcontD0_hi
    (fun t ht htE ↦ by
      have hder := (hderiv t ⟨by linarith [ht.1], ht.2⟩ htE).1 0
      have hv : clusterPointVelocity P ρ (X_cycle t) (D₀ t) = 1 := by
        rw [clusterPointVelocity_def]
        split_ifs
        · simp [hI_zero_hi t ht, ρ]
        · rfl
      simpa [D₀, hv] using hder)
    le_rfl (by linarith) le_rfl
  have hg_eq_τ : g = τ := by linarith [hD0_055, hD0_τ]
  have hI_zero_lo : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 10),
      clusterSignalingFraction P (X_cycle t) = 0 := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc 0 τ := ⟨ht.1.le, by linarith [ht.2]⟩
    have hD0t : D₀ t = t := hD0_on_04 t ⟨ht.1.le, by linarith [ht.2]⟩
    refine clusterSignalingFraction_eq_zero_of_notMem P (X_cycle t) (fun i ↦ ?_) (fun j ↦ ?_)
    · fin_cases i
      · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inl (not_le.mpr (by change D₀ t < P.s₁; rw [hD0t]; simpa [P] using ht.2))
      · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (by have := hD1_ge t ht_Icc; dsimp [P]; linarith))
    · fin_cases j
      rw [RegionParams.mem_signalingRegion_iff, not_and_or]
      exact Or.inr (not_le.mpr (by have := hM0_ge t ht_Icc; dsimp [P]; linarith))
  have hcontD1_lo : ContinuousOn D₁ (Set.Icc (0 : ℝ) (1 / 10)) :=
    hcontD1.mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have haff_D1_lo := affine_eq_of_hasDerivAt_const_except_finset hcontD1_lo
    (fun t ht htE ↦ by
      have hder := (hderiv t ⟨ht.1, by linarith [ht.2]⟩ htE).1 1
      have hv : clusterPointVelocity P ρ (X_cycle t) (D₁ t) = 1 := by
        rw [clusterPointVelocity_def]
        split_ifs
        · simp [hI_zero_lo t ht, ρ]
        · rfl
      simpa [D₁, hv] using hder)
    le_rfl (by norm_num) le_rfl
  linarith [hD1_0, hD1_01, hτ_ge_07, hg_eq_τ]

/-- Negation of the un-repaired universal statement of Theorem 2.5. -/
theorem thm_existence_refuted :
    ¬ (∀ (P : RegionParams) (ρ : ℝ → ℝ) (p q : ℕ), 1 ≤ p → p ≤ q →
        ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ X : ℝ → ClusterState p q, IsModePCS P ρ p q g X) := by
  intro hall
  exact thm_existence_counterexample (hall defaultRegionParams (fun x ↦ -6 * x) 1 2
    le_rfl (by decide))

/-- Standing-hypothesis non-vacuity witness for repaired Theorem 2.5 (`GeneralExistence.lean`):
under `HasPositiveClusterSpeed` (here `IsPositiveFeedback`), `defaultRegionParams` with
$\rho(x) = \frac{9}{5} x$, $p = 1$, $q = 2$ admits a mode $1:2$ PCS solving the cluster ODE. -/
theorem thm_existence_repaired_nonvacuous :
    let ρ : ℝ → ℝ := fun x ↦ (9 / 5 : ℝ) * x
    HasPositiveClusterSpeed ρ 1 2 ∧
    ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ τ : ℝ, 0 < τ ∧ ∃ X X_cycle : ℝ → ClusterState 1 2,
      IsModePCSCycle defaultRegionParams ρ 1 2 g τ X X_cycle ∧
      IsModePCS defaultRegionParams ρ 1 2 g X ∧
      IsClusterODESolutionOn defaultRegionParams ρ X_cycle 0 τ ∧
      0 < g := by
  intro ρ
  have hρ : IsPositiveFeedback ρ := isPositiveFeedback_const_mul (by norm_num)
  obtain ⟨g, hg, τ, hτ, X, X_cycle, hcyc, hPCS, hODE, hgpos⟩ :=
    exists_modePCS_clusterODE_of_positiveFeedback defaultRegionParams hρ (p := 1) (q := 2)
      le_rfl (by decide)
  exact ⟨hρ.hasPositiveClusterSpeed 1 2, g, hg, τ, hτ, X, X_cycle, hcyc, hPCS, hODE,
    hgpos (by decide)⟩

/-! ### Erratum 2: Counterexample and Non-Vacuity for Lemma 4.1 -/

private noncomputable def lem23gwCounterParams : RegionParams where
  s₁ := 1 / 20
  s₂ := 1 / 5
  r₁ := 13 / 50
  r₂ := 9 / 10
  s₁_pos := by norm_num
  s₁_lt_s₂ := by norm_num
  s₂_lt_r₁ := by norm_num
  r₁_lt_r₂ := by norm_num
  r₂_lt_one := by norm_num

private noncomputable def threePieceAffine (a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t : ℝ) : ℝ :=
  if t ≤ t₁ then a₀ * t + b₀ else if t ≤ t₂ then a₁ * t + b₁ else a₂ * t + b₂

private lemma threePieceAffine_of_le (a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t : ℝ) (hle : t ≤ t₁) :
    threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t = a₀ * t + b₀ := by
  rw [threePieceAffine]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

private lemma threePieceAffine_of_lt_le (a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t : ℝ)
    (hlt : t₁ < t) (hle : t ≤ t₂) :
    threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t = a₁ * t + b₁ := by
  rw [threePieceAffine, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

private lemma threePieceAffine_of_gt (a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t : ℝ)
    (hle : t₁ ≤ t₂) (hgt : t₂ < t) :
    threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t = a₂ * t + b₂ := by
  rw [threePieceAffine, ite_eq_right_iff.mpr fun h ↦ absurd h (hle.trans_lt hgt).not_ge]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge

private lemma threePieceAffine_continuous {a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (h1 : a₀ * t₁ + b₀ = a₁ * t₁ + b₁) (h2 : a₁ * t₂ + b₁ = a₂ * t₂ + b₂) :
    Continuous (threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂) := by
  have hc_inner : Continuous (fun t ↦ if t ≤ t₂ then a₁ * t + b₁ else a₂ * t + b₂) :=
    Continuous.if (fun t ht ↦ by
      rw [show {x : ℝ | x ≤ t₂} = Set.Iic t₂ from rfl, frontier_Iic] at ht
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      exact h2) (by fun_prop) (by fun_prop)
  refine Continuous.if (fun t ht ↦ ?_) (by fun_prop) hc_inner
  rw [show {x : ℝ | x ≤ t₁} = Set.Iic t₁ from rfl, frontier_Iic] at ht
  simp only [Set.mem_singleton_iff] at ht
  subst ht
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  exact h1

private lemma threePieceAffine_hasDerivAt {a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ t : ℝ}
    (ht1 : t ≠ t₁) (ht2 : t ≠ t₂) (hle : t₁ ≤ t₂) :
    HasDerivAt (threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂)
      (if t < t₁ then a₀ else if t < t₂ then a₁ else a₂) t := by
  rcases lt_trichotomy t t₁ with hlt1 | rfl | hgt1
  · have hev : threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ =ᶠ[nhds t] (fun s ↦ a₀ * s + b₀) := by
      filter_upwards [Iio_mem_nhds hlt1] with s hs
      exact threePieceAffine_of_le a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ s hs.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
    exact (by simpa using ((hasDerivAt_id t).const_mul a₀).add_const b₀ :
      HasDerivAt (fun s ↦ a₀ * s + b₀) a₀ t).congr_of_eventuallyEq hev
  · exact absurd rfl ht1
  · rcases lt_trichotomy t t₂ with hlt2 | rfl | hgt2
    · have hev : threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ =ᶠ[nhds t]
          (fun s ↦ a₁ * s + b₁) := by
        filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
        exact threePieceAffine_of_lt_le a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ s hs.1 hs.2.le
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt1.not_gt,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h]
      exact (by simpa using ((hasDerivAt_id t).const_mul a₁).add_const b₁ :
        HasDerivAt (fun s ↦ a₁ * s + b₁) a₁ t).congr_of_eventuallyEq hev
    · exact absurd rfl ht2
    · have hev : threePieceAffine a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ =ᶠ[nhds t]
          (fun s ↦ a₂ * s + b₂) := by
        filter_upwards [Ioi_mem_nhds hgt2] with s hs
        exact threePieceAffine_of_gt a₀ b₀ a₁ b₁ a₂ b₂ t₁ t₂ s hle hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt1.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt2.not_gt]
      exact (by simpa using ((hasDerivAt_id t).const_mul a₂).add_const b₂ :
        HasDerivAt (fun s ↦ a₂ * s + b₂) a₂ t).congr_of_eventuallyEq hev

private noncomputable def lem23gwCounterD1 : ℝ → ℝ :=
  threePieceAffine 1 (1 / 4) 2 (1 / 5) 1 (2 / 5) (1 / 20) (1 / 5)

private noncomputable def lem23gwCounterD2 : ℝ → ℝ :=
  threePieceAffine 1 (13 / 20) 2 (3 / 5) 1 (3 / 4) (1 / 20) (3 / 20)

private noncomputable def lem23gwCounterCycle (t : ℝ) : ClusterState 2 3 where
  daughter i := match i with
    | 0 => t
    | 1 => lem23gwCounterD1 t
    | 2 => lem23gwCounterD2 t
  mother j := match j with
    | 0 => lem23gwCounterD1 t
    | 1 => lem23gwCounterD2 t

private lemma lem23gwCounter_ode :
    IsClusterODESolutionOn lem23gwCounterParams (fun x ↦ 5 * x) lem23gwCounterCycle 0 (1 / 4) := by
  set P : RegionParams := lem23gwCounterParams
  set ρ : ℝ → ℝ := fun x ↦ 5 * x
  have hcont1 : Continuous lem23gwCounterD1 :=
    threePieceAffine_continuous (by norm_num) (by norm_num) (by norm_num)
  have hcont2 : Continuous lem23gwCounterD2 :=
    threePieceAffine_continuous (by norm_num) (by norm_num) (by norm_num)
  rw [isClusterODESolutionOn_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, {1 / 20, 3 / 20, 1 / 5}, fun t ht htE ↦ ?_⟩
  · fin_cases i
    · exact continuousOn_id
    · exact hcont1.continuousOn
    · exact hcont2.continuousOn
  · fin_cases j
    · exact hcont1.continuousOn
    · exact hcont2.continuousOn
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE
    rcases htE with ⟨ht120, ht320, ht15⟩
    have hd0 : HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 0) 1 t :=
      hasDerivAt_id t
    have hd1 : HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 1)
        (if t < 1 / 20 then 1 else if t < 1 / 5 then 2 else 1) t := by
      simpa [lem23gwCounterCycle, lem23gwCounterD1] using
        threePieceAffine_hasDerivAt ht120 ht15 (by norm_num)
    have hd2 : HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 2)
        (if t < 1 / 20 then 1 else if t < 3 / 20 then 2 else 1) t := by
      simpa [lem23gwCounterCycle, lem23gwCounterD2] using
        threePieceAffine_hasDerivAt ht120 ht320 (by norm_num)
    have hD1_gt_s2 : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 4), P.s₂ < lem23gwCounterD1 s := by
      intro s hs
      dsimp [lem23gwCounterD1, threePieceAffine, P, lem23gwCounterParams]
      split_ifs <;> linarith [hs.1]
    have hD2_gt_s2 : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 4), P.s₂ < lem23gwCounterD2 s := by
      intro s hs
      dsimp [lem23gwCounterD2, threePieceAffine, P, lem23gwCounterParams]
      split_ifs <;> linarith [hs.1]
    have hI_eq : clusterSignalingFraction P (lem23gwCounterCycle t) =
        if 1 / 20 < t ∧ t < 1 / 5 then 1 / 5 else 0 := by
      split_ifs with hS
      · have h0S : (lem23gwCounterCycle t).daughter 0 ∈ P.signalingRegion := by
          rw [RegionParams.mem_signalingRegion_iff]
          exact ⟨by dsimp [lem23gwCounterCycle, P, lem23gwCounterParams]; linarith [hS.1],
            by dsimp [lem23gwCounterCycle, P, lem23gwCounterParams]; linarith [hS.2]⟩
        have h := clusterSignalingFraction_eq_one_div_of_unique_daughter P
          (lem23gwCounterCycle t) 0 h0S
          (fun i hi ↦ by
            fin_cases i
            · exact absurd rfl hi
            · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
              exact Or.inr (not_le.mpr (hD1_gt_s2 t ht))
            · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
              exact Or.inr (not_le.mpr (hD2_gt_s2 t ht)))
          (fun j ↦ by
            fin_cases j <;> rw [RegionParams.mem_signalingRegion_iff, not_and_or]
            · exact Or.inr (not_le.mpr (hD1_gt_s2 t ht))
            · exact Or.inr (not_le.mpr (hD2_gt_s2 t ht)))
        norm_num at h
        exact h
      · refine clusterSignalingFraction_eq_zero_of_notMem P (lem23gwCounterCycle t)
          (fun i ↦ ?_) (fun j ↦ ?_)
        · fin_cases i
          · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
            rcases lt_or_gt_of_ne ht120 with hlo | hhi
            · exact Or.inl (not_le.mpr (by
                dsimp [lem23gwCounterCycle, P, lem23gwCounterParams]; exact hlo))
            · exact Or.inr (not_le.mpr (by
                dsimp [lem23gwCounterCycle, P, lem23gwCounterParams]
                rcases lt_or_gt_of_ne ht15 with h15 | h15
                · exact absurd ⟨hhi, h15⟩ hS
                · exact h15))
          · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
            exact Or.inr (not_le.mpr (hD1_gt_s2 t ht))
          · rw [RegionParams.mem_signalingRegion_iff, not_and_or]
            exact Or.inr (not_le.mpr (hD2_gt_s2 t ht))
        · fin_cases j <;> rw [RegionParams.mem_signalingRegion_iff, not_and_or]
          · exact Or.inr (not_le.mpr (hD1_gt_s2 t ht))
          · exact Or.inr (not_le.mpr (hD2_gt_s2 t ht))
    have hD0_notR : (lem23gwCounterCycle t).daughter 0 ∉ P.responsiveRegion := by
      rw [RegionParams.mem_responsiveRegion_iff, not_and_or]
      exact Or.inl (not_le.mpr (by
        dsimp [lem23gwCounterCycle, P, lem23gwCounterParams]; linarith [ht.2]))
    have hv0 : clusterPointVelocity P ρ (lem23gwCounterCycle t)
        ((lem23gwCounterCycle t).daughter 0) = 1 :=
      clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hD0_notR
    have hv1 : clusterPointVelocity P ρ (lem23gwCounterCycle t) (lem23gwCounterD1 t) =
        if t < 1 / 20 then 1 else if t < 1 / 5 then 2 else 1 := by
      rcases lt_or_gt_of_ne ht120 with hlo | hhi
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlo h, clusterPointVelocity_def]
        split_ifs
        · rw [hI_eq, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hlo.not_gt]
          dsimp [ρ]; norm_num
        · rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhi.not_gt]
        rcases lt_or_gt_of_ne ht15 with h15 | h15
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h15 h]
          have hR : lem23gwCounterD1 t ∈ P.responsiveRegion := by
            rw [lem23gwCounterD1, threePieceAffine_of_lt_le _ _ _ _ _ _ _ _ t hhi h15.le,
              RegionParams.mem_responsiveRegion_iff]
            dsimp [P, lem23gwCounterParams]; constructor <;> linarith
          rw [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR, hI_eq,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hhi, h15⟩ h]
          dsimp [ρ]; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h15.not_gt, clusterPointVelocity_def]
          split_ifs
          · rw [hI_eq, ite_eq_right_iff.mpr fun h ↦ absurd h.2 h15.not_gt]
            dsimp [ρ]; norm_num
          · rfl
    have hv2 : clusterPointVelocity P ρ (lem23gwCounterCycle t) (lem23gwCounterD2 t) =
        if t < 1 / 20 then 1 else if t < 3 / 20 then 2 else 1 := by
      rcases lt_or_gt_of_ne ht120 with hlo | hhi
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlo h, clusterPointVelocity_def]
        split_ifs
        · rw [hI_eq, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hlo.not_gt]
          dsimp [ρ]; norm_num
        · rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhi.not_gt]
        rcases lt_or_gt_of_ne ht320 with h320 | h320
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h320 h]
          have hR : lem23gwCounterD2 t ∈ P.responsiveRegion := by
            rw [lem23gwCounterD2, threePieceAffine_of_lt_le _ _ _ _ _ _ _ _ t hhi h320.le,
              RegionParams.mem_responsiveRegion_iff]
            dsimp [P, lem23gwCounterParams]; constructor <;> linarith
          have h15 : t < 1 / 5 := by linarith
          rw [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hR, hI_eq,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hhi, h15⟩ h]
          dsimp [ρ]; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h320.not_gt]
          have hnotR : lem23gwCounterD2 t ∉ P.responsiveRegion := by
            rw [lem23gwCounterD2, threePieceAffine_of_gt _ _ _ _ _ _ _ _ t (by norm_num) h320,
              RegionParams.mem_responsiveRegion_iff, not_and_or]
            exact Or.inr (not_le.mpr (by dsimp [P, lem23gwCounterParams]; linarith))
          exact clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hnotR
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> dsimp only
      · change HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 0)
          (clusterPointVelocity P ρ (lem23gwCounterCycle t)
            ((lem23gwCounterCycle t).daughter 0)) t
        rwa [hv0]
      · change HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 1)
          (clusterPointVelocity P ρ (lem23gwCounterCycle t) (lem23gwCounterD1 t)) t
        rwa [hv1]
      · change HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 2)
          (clusterPointVelocity P ρ (lem23gwCounterCycle t) (lem23gwCounterD2 t)) t
        rwa [hv2]
    · fin_cases j <;> dsimp only
      · change HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 1)
          (clusterPointVelocity P ρ (lem23gwCounterCycle t) (lem23gwCounterD1 t)) t
        rwa [hv1]
      · change HasDerivAt (fun s ↦ (lem23gwCounterCycle s).daughter 2)
          (clusterPointVelocity P ρ (lem23gwCounterCycle t) (lem23gwCounterD2 t)) t
        rwa [hv2]

/-- Counterexample to un-repaired Lemma 4.1 (`Asymmetric_Positive_Feedback.tex:1795-1801`) when
the omitted assumption $r_2 < w = M_2(0)$ is dropped: there exist `P`, positive feedback $\rho$,
and a mode $2:3$ PCS (`IsModePCSCycle`, `IsModePCS`) satisfying $s_2 < g < r_1$ and following
$\mathbf{r_1 s_1 r_2 s_2 1}$ on $0 < t_1 < t_2 < t_3 < t_4 < \tau$ with $M_2(0) < r_2$, for which
$g \neq g_{\mathrm{formula}}$, $M_2(0) \neq w_{\mathrm{formula}}$, and $M_2(0) \neq 1 - g$. -/
theorem lem23gw_counterexample_without_r2_lt_w :
    ∃ (P : RegionParams) (ρ : ℝ → ℝ) (g τ t₁ t₂ t₃ t₄ : ℝ)
      (X X_cycle : ℝ → ClusterState 2 3),
      IsPositiveFeedback ρ ∧
      IsModePCSCycle P ρ 2 3 g τ X X_cycle ∧
      IsModePCS P ρ 2 3 g X ∧
      P.s₂ < g ∧ g < P.r₁ ∧
      (X 0).mother 1 < P.r₂ ∧
      0 < t₁ ∧
      FollowsEventOrder P (fun t ↦ (X_cycle t).daughter) canonicalEventOrder
        [t₁, t₂, t₃, t₄, τ] ∧
      g ≠ gFormula23 P (alpha23 ρ) ∧
      (X 0).mother 1 ≠ wFormula23 P (alpha23 ρ) ∧
      (X 0).mother 1 ≠ 1 - g := by
  let P : RegionParams := lem23gwCounterParams
  let ρ : ℝ → ℝ := fun x ↦ 5 * x
  let X : ℝ → ClusterState 2 3 := periodicClusterExtend (1 / 4) (by norm_num) lem23gwCounterCycle
  have hρ : IsPositiveFeedback ρ := isPositiveFeedback_const_mul (by norm_num)
  have hd1_0 : lem23gwCounterD1 0 = 1 / 4 := by
    rw [lem23gwCounterD1, threePieceAffine_of_le _ _ _ _ _ _ _ _ 0 (by norm_num)]; norm_num
  have hd2_0 : lem23gwCounterD2 0 = 13 / 20 := by
    rw [lem23gwCounterD2, threePieceAffine_of_le _ _ _ _ _ _ _ _ 0 (by norm_num)]; norm_num
  have hd1_14 : lem23gwCounterD1 (1 / 4) = 13 / 20 := by
    rw [lem23gwCounterD1, threePieceAffine_of_gt _ _ _ _ _ _ _ _ (1 / 4) (by norm_num)
      (by norm_num)]
    norm_num
  have hd2_14 : lem23gwCounterD2 (1 / 4) = 1 := by
    rw [lem23gwCounterD2, threePieceAffine_of_gt _ _ _ _ _ _ _ _ (1 / 4) (by norm_num)
      (by norm_num)]
    norm_num
  have hcyc : IsModePCSCycle P ρ 2 3 (1 / 4) (1 / 4) X lem23gwCounterCycle := by
    refine isModePCSCycle_periodicClusterExtend (by norm_num) (by decide) (by decide)
      (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ lem23gwCounter_ode ?_ ?_ ?_ ?_
    · intro t _ j hj
      fin_cases j <;> rfl
    · intro _; rfl
    · intro _; exact hd1_0
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · change (0 : ℝ) < lem23gwCounterD1 0; linarith
      · change (0 : ℝ) < lem23gwCounterD2 0; linarith
      · change lem23gwCounterD1 0 < lem23gwCounterD2 0; linarith
    · intro i
      fin_cases i
      · simp [lem23gwCounterCycle]
      · change lem23gwCounterD1 0 ∈ Set.Ico (0 : ℝ) 1; rw [hd1_0]; norm_num
      · change lem23gwCounterD2 0 ∈ Set.Ico (0 : ℝ) 1; rw [hd2_0]; norm_num
    · intro j
      fin_cases j
      · change lem23gwCounterD1 0 ∈ Set.Ico (1 / 4 : ℝ) 1; rw [hd1_0]; norm_num
      · change lem23gwCounterD2 0 ∈ Set.Ico (1 / 4 : ℝ) 1; rw [hd2_0]; norm_num
    · intro k hk
      rcases k with _ | _ | k
      · change (1 / 4 : ℝ) = lem23gwCounterD1 0; exact hd1_0.symm
      · change lem23gwCounterD1 (1 / 4) = lem23gwCounterD2 0; rw [hd1_14, hd2_0]
      · omega
    · intro _; rfl
    · intro _; exact hd2_14
    · intro _; exact hd2_14
  have hOrder : FollowsEventOrder P (fun t ↦ (lem23gwCounterCycle t).daughter)
      canonicalEventOrder [1 / 100, 1 / 20, 3 / 20, 1 / 5, 1 / 4] := by
    rw [followsEventOrder_iff, canonicalEventOrder_def]
    refine ⟨?_, List.Forall₂.cons ⟨1, ?_⟩ (List.Forall₂.cons ⟨0, ?_⟩
      (List.Forall₂.cons ⟨2, ?_⟩ (List.Forall₂.cons ⟨0, ?_⟩
      (List.Forall₂.cons ⟨2, ?_⟩ List.Forall₂.nil))))⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      norm_num
    · change lem23gwCounterD1 (1 / 100) = P.r₁
      rw [lem23gwCounterD1, threePieceAffine_of_le _ _ _ _ _ _ _ _ (1 / 100) (by norm_num)]
      dsimp [P, lem23gwCounterParams]; norm_num
    · change (1 / 20 : ℝ) = P.s₁; dsimp [P, lem23gwCounterParams]
    · change lem23gwCounterD2 (3 / 20) = P.r₂
      rw [lem23gwCounterD2, threePieceAffine_of_lt_le _ _ _ _ _ _ _ _ (3 / 20) (by norm_num)
        (by norm_num)]
      dsimp [P, lem23gwCounterParams]; norm_num
    · change (1 / 5 : ℝ) = P.s₂; dsimp [P, lem23gwCounterParams]
    · change lem23gwCounterD2 (1 / 4) = 1; exact hd2_14
  have hX0_m1 : (X 0).mother 1 = 13 / 20 := by
    rw [← hcyc.cycle_zero]
    exact hd2_0
  have hα : alpha23 ρ = 2 := by rw [alpha23_def]; dsimp [ρ]; norm_num
  have hgF : gFormula23 P (alpha23 ρ) = 23 / 100 := by
    rw [hα, gFormula23_def]
    dsimp [P, lem23gwCounterParams]; norm_num
  have hwF : wFormula23 P (alpha23 ρ) = 77 / 100 := by
    rw [wFormula23_def, hgF]; norm_num
  refine ⟨P, ρ, 1 / 4, 1 / 4, 1 / 100, 1 / 20, 3 / 20, 1 / 5, X, lem23gwCounterCycle,
    hρ, hcyc, hcyc.isModePCS, ?_, ?_, ?_, by norm_num, hOrder, ?_, ?_, ?_⟩
  · dsimp [P, lem23gwCounterParams]; norm_num
  · dsimp [P, lem23gwCounterParams]; norm_num
  · rw [hX0_m1]; dsimp [P, lem23gwCounterParams]; norm_num
  · rw [hgF]; norm_num
  · rw [hX0_m1, hwF]; norm_num
  · rw [hX0_m1]; norm_num

/-- Negation of the un-repaired universal statement of Lemma 4.1. -/
theorem lem23gw_unrepaired_refuted :
    ¬ (∀ (P : RegionParams) (ρ : ℝ → ℝ) (g τ t₁ t₂ t₃ t₄ : ℝ)
        (X X_cycle : ℝ → ClusterState 2 3),
        IsPositiveFeedback ρ →
        IsModePCSCycle P ρ 2 3 g τ X X_cycle →
        P.s₂ < g → g < P.r₁ → 0 ≤ t₁ →
        FollowsEventOrder P (fun t ↦ (X_cycle t).daughter) canonicalEventOrder
          [t₁, t₂, t₃, t₄, τ] →
        g = gFormula23 P (alpha23 ρ) ∧ (X 0).mother 1 = wFormula23 P (alpha23 ρ)) := by
  intro hall
  rcases lem23gw_counterexample_without_r2_lt_w with
    ⟨P, ρ, g, τ, t₁, t₂, t₃, t₄, X, X_cycle, hρ, hcyc, _, hs₂g, hgr₁, _, ht₁, hOrder,
      hneq, _⟩
  exact hneq (hall P ρ g τ t₁ t₂ t₃ t₄ X X_cycle hρ hcyc hs₂g hgr₁ ht₁.le hOrder).1

/-- Standing-hypothesis non-vacuity witness for repaired Lemma 4.1 (`mode23_gw_formulas`):
`explicitMode23Params 2` with positive feedback $\rho(x) = 5 x$ admits a mode $2:3$ PCS
satisfying all hypotheses (including $r_2 < M_2(0)$) and the exact reset formulas. -/
theorem lem23gw_repaired_nonvacuous :
    let ρ : ℝ → ℝ := fun x ↦ (5 : ℝ) * x
    let P : RegionParams := explicitMode23Params 2 (by norm_num)
    let α : ℝ := alpha23 ρ
    let g : ℝ := gFormula23 P α
    let X : ℝ → ClusterState 2 3 := pcsTraj23 P α
    let X_cycle : ℝ → ClusterState 2 3 := pcsCycle23 P α
    ∃ t₁ t₂ t₃ t₄ : ℝ,
      IsPositiveFeedback ρ ∧
      IsModePCSCycle P ρ 2 3 g g X X_cycle ∧
      IsModePCS P ρ 2 3 g X ∧
      P.s₂ < g ∧ g < P.r₁ ∧ P.r₂ < (X 0).mother 1 ∧
      0 < t₁ ∧
      FollowsEventOrder P (fun t ↦ (X_cycle t).daughter) canonicalEventOrder
        [t₁, t₂, t₃, t₄, g] ∧
      g = gFormula23 P (alpha23 ρ) ∧
      (X 0).mother 1 = wFormula23 P (alpha23 ρ) := by
  intro ρ P α g X X_cycle
  have hρ : IsPositiveFeedback ρ := isPositiveFeedback_const_mul (by norm_num)
  have hα : α = 2 := by dsimp [α, ρ]; rw [alpha23_def]; norm_num
  have hOrd : IsMode23OrderParams P α := by
    rw [hα]
    exact explicitMode23Params_isMode23OrderParams 2 (by norm_num)
  rcases mode23Trajectory_isModePCS hρ hOrd with ⟨hcyc, hPCS, _, hOrder⟩
  have hOrd' := hOrd
  rw [isMode23OrderParams_def] at hOrd'
  rcases hOrd' with ⟨hs₂g, hgr₁, hr₂w, _, hr₁g_pos, _, _, _, _⟩
  have hX0_m1 : (X 0).mother 1 = wFormula23 P α := by
    have hX0 : X 0 = X_cycle 0 := hcyc.cycle_zero.symm
    rw [hX0]
    change (pcsCycle23 P α 0).mother 1 = wFormula23 P α
    simp [pcsCycle23_apply]
  exact ⟨P.r₁ - g, P.s₁, (P.r₂ - P.s₁ - g) / α + P.s₁, P.s₂, hρ, hcyc, hPCS, hs₂g, hgr₁,
    by rw [hX0_m1]; exact hr₂w, hr₁g_pos, hOrder, rfl, hX0_m1⟩

end Papers.arxiv_2608_03604
