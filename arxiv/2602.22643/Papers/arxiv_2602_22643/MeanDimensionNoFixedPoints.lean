module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.TimeReparameterization
public import Papers.arxiv_2602_22643.FlowMeanDimension

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean Dimension Relation for Weakly Equivalent Flows Without Fixed Points

This module formalizes Section 4 of Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension,
and weakly equivalent flows* (`arXiv:2602.22643v1`), proving the two-sided mean dimension relation
for weakly equivalent continuous $\mathbb{R}$-flows without fixed points on compact metrizable
spaces, under standard Lean axioms:

* Section 4.2 (Estimate for $M$): Lemma 4.3, the $+1$ bound
  $\mathrm{mdim}(X, \varphi) \le M \cdot \mathrm{mdim}(Y, \psi) + 1$, and $N$-rescaling
  yielding $\mathrm{mdim}(X, \varphi) \le M \cdot \mathrm{mdim}(Y, \psi)$.
* Section 4.4 (Estimate for $m$): Lemma 4.6 using `levelCrossingTime`, the $+1$ bound
  $m \cdot \mathrm{mdim}(Y, \psi) \le \mathrm{mdim}(X, \varphi) + 1$, and $N$-rescaling
  yielding $m \cdot \mathrm{mdim}(Y, \psi) \le \mathrm{mdim}(X, \varphi)$.
* Section 4.1 (Theorem 4.1 & Non-Vacuity): `flowMeanDim_weaklyEquivalent_bounds`,
  `exists_pos_flowMeanDim_eq_mul_of_areWeaklyEquivalent`, and a non-vacuity witness on
  `AddCircle (1 : ℝ)`.

## Main declarations

* `Papers.«arxiv-2602.22643».widimEps_dynDist_one_le_prod_reparamMax`,
  `Papers.«arxiv-2602.22643».widimEps_dynDist_one_le_flowBowenDistIcc_add`,
  `Papers.«arxiv-2602.22643».meanWidimEps_one_le_reparamMax_mul_flowWidimScale_add_one`,
  `Papers.«arxiv-2602.22643».flowMeanDim_le_reparamMax_mul_add_one`,
  `Papers.«arxiv-2602.22643».flowMeanDim_le_reparamMax_mul`:
  upper-rate width-dimension comparison and mean dimension bound
  $\mathrm{mdim}(X, \varphi) \le M \cdot \mathrm{mdim}(Y, \psi)$.
* `Papers.«arxiv-2602.22643».widimEps_dynDist_reparamMin_succ_le_prod`,
  `Papers.«arxiv-2602.22643».widimEps_dynDist_reparamMin_succ_le_flowBowenDistIcc_add`,
  `Papers.«arxiv-2602.22643».meanWidimEps_reparamMin_le_flowWidimScale_add_one`,
  `Papers.«arxiv-2602.22643».reparamMin_mul_flowMeanDim_le_add_one`,
  `Papers.«arxiv-2602.22643».reparamMin_mul_le_flowMeanDim`:
  lower-rate width-dimension comparison via level-crossing times and mean dimension bound
  $m \cdot \mathrm{mdim}(Y, \psi) \le \mathrm{mdim}(X, \varphi)$.
* `Papers.«arxiv-2602.22643».flowMeanDim_weaklyEquivalent_bounds`,
  `Papers.«arxiv-2602.22643».exists_pos_flowMeanDim_eq_mul_of_areWeaklyEquivalent`,
  `Papers.«arxiv-2602.22643».unitAddCircle_flowMeanDim_weaklyEquivalent_witness`:
  two-sided mean dimension inequality, positive proportionality corollary, and concrete
  non-vacuity witness on `AddCircle (1 : ℝ)`.

## Source correspondence

Corresponds to Section 4 ("Weakly equivalent flows without fixed points: mean dimension relation")
of Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension, and weakly equivalent flows*,
`arXiv:2602.22643v1`:
* Section 4.1 (Theorem 4.1): `flowMeanDim_weaklyEquivalent_bounds`,
  `exists_pos_flowMeanDim_eq_mul_of_areWeaklyEquivalent`.
* Section 4.2 (Lemma 4.3 & Estimate for $M$): `widimEps_dynDist_one_le_prod_reparamMax`,
  `widimEps_dynDist_one_le_flowBowenDistIcc_add`,
  `meanWidimEps_one_le_reparamMax_mul_flowWidimScale_add_one`,
  `flowMeanDim_le_reparamMax_mul_add_one`, `flowMeanDim_le_reparamMax_mul`.
* Section 4.4 (Lemma 4.6 & Estimate for $m$): `widimEps_dynDist_reparamMin_succ_le_prod`,
  `widimEps_dynDist_reparamMin_succ_le_flowBowenDistIcc_add`,
  `meanWidimEps_reparamMin_le_flowWidimScale_add_one`,
  `reparamMin_mul_flowMeanDim_le_add_one`, `reparamMin_mul_le_flowMeanDim`.

-/

public section

open Filter Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2602_22643

/-! ### Auxiliary lemmas for flow iterates, mean dimension comparison, and $N$-rescaling -/

section Helpers

private lemma flow_toHomeomorph_iterate {Z : Type*} [TopologicalSpace Z]
    (χ : Flow ℝ Z) (r : ℝ) (k : ℕ) (z : Z) :
    (⇑(χ.toHomeomorph r))^[k] z = χ (r * (k : ℝ)) z := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Flow.toHomeomorph_apply, ← χ.map_add, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one, add_comm]

private lemma rescaledFlow_toHomeomorph_one {Z : Type*} [TopologicalSpace Z]
    (χ : Flow ℝ Z) (r : ℝ) : (rescaledFlow χ r).toHomeomorph 1 = χ.toHomeomorph r := by
  ext z; simp

private lemma flowMeanDim_le_of_forall_meanWidimEps_le {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z] (χ : Flow ℝ Z)
    {d : Z → Z → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {C : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → meanWidimEps (⇑(χ.toHomeomorph 1)) d ε ≤ C) :
    flowMeanDim χ ≤ C := by
  rw [flowMeanDim_eq_dynamics_meanDim_one χ,
    Dynamics.meanDim_eq_sSup_meanWidimWith (⇑(χ.toHomeomorph 1)) hd]
  apply sSup_le
  rintro _ ⟨ε, hε, rfl⟩
  have hle : Dynamics.meanWidimWith (⇑(χ.toHomeomorph 1)) d ε ≤
      meanWidimEps (⇑(χ.toHomeomorph 1)) d (ε / 2) := by
    rw [meanWidimEps_def]
    refine le_sInf ?_
    rintro _ ⟨n, hn, rfl⟩
    exact (Dynamics.meanWidimWith_le_div _ d ε hn).trans (ENNReal.div_le_div_right
      (ENat.toENNReal_mono (widimWith_le_widimEps_of_lt _ (half_lt_self hε))) _)
  exact hle.trans (h (ε / 2) (half_pos hε))

private lemma le_of_forall_natCast_mul_le_add_one {A B : ℝ≥0∞}
    (h : ∀ N : ℕ, 0 < N → (N : ℝ≥0∞) * A ≤ (N : ℝ≥0∞) * B + 1) : A ≤ B := by
  have hbound : ∀ N : ℕ, 0 < N → A ≤ B + ENNReal.ofReal (1 / (N : ℝ)) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    have hdiv := ENNReal.div_le_div_right (h N hN) (N : ℝ≥0∞)
    rw [mul_comm (N : ℝ≥0∞) A, ENNReal.mul_div_cancel_right hN0 hNtop, ENNReal.add_div,
      mul_comm (N : ℝ≥0∞) B, ENNReal.mul_div_cancel_right hN0 hNtop] at hdiv
    rwa [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  have hlim : Tendsto (fun N : ℕ ↦ B + ENNReal.ofReal (1 / (N : ℝ))) atTop (𝓝 B) := by
    have h0 := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).const_add B
    simpa only [Function.comp_def, ENNReal.ofReal_zero, add_zero] using h0
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun N hN ↦ hbound N hN)

private lemma exists_delta_eta_for_reparamMax {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {π : X ≃ₜ Y} {ψ : Flow ℝ Y}
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε ∧
      (∀ x x' : X, ρ (π x) (π x') ≤ δ → d x x' ≤ ε) ∧
      ∃ η > 0, η < δ / 2 ∧
        (∀ s s' : ℝ, |s - s'| ≤ η → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ δ / 2) := by
  have hρπ_cont : Continuous fun p : X × X ↦ ρ (π p.1) (π p.2) :=
    hρ.continuous.comp
      ((π.continuous.comp continuous_fst).prodMk (π.continuous.comp continuous_snd))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_imp⟩ := exists_pos_forall_lt_of_compact_continuous
    (f := d) (g := fun x x' ↦ ρ (π x) (π x')) hd.continuous hρπ_cont
    fun x x' hge ↦ hρ.dist_pos.mpr fun heq ↦ by
      have hx : x = x' := π.injective heq
      rw [hx, hd.dist_self] at hge
      linarith
  let δ : ℝ := min (δ₀ / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hε)
  have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hπ_unif : ∀ x x' : X, ρ (π x) (π x') ≤ δ → d x x' ≤ ε := fun x x' hle ↦
    (hδ₀_imp x x' ((hle.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀_pos))).le
  obtain ⟨η, hη_pos, hη_lt, hψ_unif⟩ := exists_pos_forall_flow_dist_le hρ ψ (half_pos hδ_pos)
  exact ⟨δ, hδ_pos, hδ_lt, hπ_unif, η, hη_pos, hη_lt, hψ_unif⟩

private lemma exists_delta_eta_for_reparamMin {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε ∧
      (∀ x x' : X, d x x' ≤ δ → ρ (π x) (π x') ≤ ε / 2) ∧
      (∀ s s' : ℝ, |s - s'| ≤ δ → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ ε / 2) ∧
      ∃ η > 0, η < δ ∧ (∀ t t' : ℝ, |t - t'| ≤ η → ∀ x : X,
        |timeReparam hπ t x - timeReparam hπ t' x| ≤ δ) := by
  let _ : T2Space Y := hρ.t2Space
  have hρπ_cont : Continuous fun p : X × X ↦ ρ (π p.1) (π p.2) :=
    hρ.continuous.comp
      ((π.continuous.comp continuous_fst).prodMk (π.continuous.comp continuous_snd))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_imp⟩ := exists_pos_forall_lt_of_compact_continuous
    (f := fun x x' ↦ ρ (π x) (π x')) (g := d) (ε := ε / 2) hρπ_cont hd.continuous
    fun x x' hge ↦ hd.dist_pos.mpr fun heq ↦ by
      rw [heq, hρ.dist_self] at hge
      linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt, hψ_unif⟩ := exists_pos_forall_flow_dist_le hρ ψ (half_pos hε)
  let δ : ℝ := min (δ₁ / 2) δ₂
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) hδ₂_pos
  have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (hδ₂_lt.trans (half_lt_self hε))
  have hπ_unif : ∀ x x' : X, d x x' ≤ δ → ρ (π x) (π x') ≤ ε / 2 := fun x x' hle ↦
    (hδ₁_imp x x' ((hle.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos))).le
  have hψ_unif' : ∀ s s' : ℝ, |s - s'| ≤ δ → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ ε / 2 :=
    fun s s' hle y ↦ hψ_unif s s' (hle.trans (min_le_right _ _)) y
  obtain ⟨η, hη_pos, hη_lt, hθ_unif⟩ := exists_pos_forall_abs_timeReparam_sub_le hπ hfix hδ_pos
  exact ⟨δ, hδ_pos, hδ_lt, hπ_unif, hψ_unif', η, hη_pos, hη_lt, hθ_unif⟩

end Helpers

/-! ### Section 4.2: Estimate for $M$ (Lemma 4.3 and upper bound) -/

section EstimateForMax

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}

/-- Upper-rate width-dimension comparison against $Y \times [0, Mn]^n$: for compatible metric
$\rho$, small scales $0 < \eta < \delta / 2$ and $\delta$ with $\rho(\pi(x), \pi(x')) \le \delta
\implies d(x, x') \le \varepsilon$, and $0 < n$,
$$\mathrm{Widim}_\varepsilon(X, d^\varphi_{[0, n-1]\cap\mathbb{Z}}) \le
  \mathrm{Widim}_\eta(Y \times [0, Mn]^n, \rho^\psi_{[0, Mn]} \times_{\ell^\infty}
  \mathrm{dist}_{\ell^\infty}).$$ -/
theorem widimEps_dynDist_one_le_prod_reparamMax [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε δ η : ℝ} (hη_lt : η < δ / 2)
    (hπ_unif : ∀ x x' : X, ρ (π x) (π x') ≤ δ → d x x' ≤ ε)
    (hψ_unif : ∀ s s' : ℝ, |s - s'| ≤ η → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ δ / 2)
    {n : ℕ} (hn : 0 < n) :
    widimEps (Dynamics.dynDist (⇑(ϕ.toHomeomorph 1)) d n) ε ≤
      widimEps (fun p q : Y × (Fin n → Set.Icc (0 : ℝ) (reparamMax hπ * (n : ℝ))) ↦
        max (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ)) p.1 q.1) (dist p.2 q.2)) η := by
  let τ : ℝ := reparamMax hπ * (n : ℝ)
  have hM_nn : 0 ≤ reparamMax hπ := by
    rcases isEmpty_or_nonempty X with _ | _
    · simp [reparamMax_def, Set.range_eq_empty]
    · exact (reparamMax_pos hπ hfix).le
  let g : X → Y × (Fin n → Set.Icc (0 : ℝ) τ) := fun x ↦
    (π x, fun j : Fin n ↦ ⟨timeReparam hπ ((j.1 + 1 : ℕ) : ℝ) x,
      (timeReparam_nonneg_iff hπ _ x).mpr (Nat.cast_nonneg _),
      (timeReparam_natCast_le_reparamMax_mul hπ hfix (j.1 + 1) x).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt j.2) hM_nn)⟩)
  have hg_cont : Continuous g :=
    π.continuous.prodMk (continuous_pi fun j ↦
      (continuous_timeReparam_right hπ hfix ((j.1 + 1 : ℕ) : ℝ)).subtype_mk _)
  refine widimEps_le_of_imp_le hg_cont fun x x' hle ↦ ?_
  have hbowen : flowBowenDistIcc ψ ρ τ (π x) (π x') ≤ η := (le_max_left _ _).trans hle
  have hcube : dist (g x).2 (g x').2 ≤ η := (le_max_right _ _).trans hle
  refine (Dynamics.dynDist_le_iff hn).mpr fun i hi ↦ ?_
  rw [flow_toHomeomorph_iterate, flow_toHomeomorph_iterate, one_mul]
  let s : ℝ := timeReparam hπ (i : ℝ) x
  let s' : ℝ := timeReparam hπ (i : ℝ) x'
  have hs_mem : s ∈ Icc 0 (max τ 0) :=
    ⟨(timeReparam_nonneg_iff hπ (i : ℝ) x).mpr (Nat.cast_nonneg i),
      ((timeReparam_natCast_le_reparamMax_mul hπ hfix i x).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) hM_nn)).trans (le_max_left τ 0)⟩
  have h1 : ρ (ψ s (π x)) (ψ s (π x')) ≤ δ / 2 :=
    ((flowBowenDistIcc_le_iff ψ hρ).mp hbowen s hs_mem).trans hη_lt.le
  have hss' : |s - s'| ≤ η := by
    rcases i with _ | k
    · simp only [Nat.cast_zero, timeReparam_zero, sub_self, abs_zero, s, s']
      exact (hρ.nonneg (ψ s (π x)) (ψ s (π x'))).trans
        ((flowBowenDistIcc_le_iff ψ hρ).mp hbowen s hs_mem)
    · have hk : k < n := Nat.lt_of_succ_lt hi
      have hdist_j : dist ((g x).2 ⟨k, hk⟩) ((g x').2 ⟨k, hk⟩) ≤ η :=
        (dist_le_pi_dist (g x).2 (g x').2 ⟨k, hk⟩).trans hcube
      rwa [Subtype.dist_eq, Real.dist_eq] at hdist_j
  have h2 : ρ (ψ s (π x')) (ψ s' (π x')) ≤ δ / 2 := hψ_unif s s' hss' (π x')
  have htri : ρ (π (ϕ (i : ℝ) x)) (π (ϕ (i : ℝ) x')) ≤ δ := by
    rw [← psi_timeReparam hπ (i : ℝ) x, ← psi_timeReparam hπ (i : ℝ) x']
    exact (hρ.dist_triangle _ _ _).trans (by linarith)
  exact hπ_unif _ _ htri

/-- Additive separation of the flow Bowen width dimension and the $n$-cube width dimension for the
upper rate $M$:
$$\mathrm{Widim}_\varepsilon(X, d^{\varphi_1}_n) \le \mathrm{Widim}_\eta(Y, \rho^\psi_{[0, Mn]})
+ n.$$ -/
theorem widimEps_dynDist_one_le_flowBowenDistIcc_add [CompactSpace X] [Nonempty X]
    [CompactSpace Y] (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε δ η : ℝ} (hη_pos : 0 < η) (hη_lt : η < δ / 2)
    (hπ_unif : ∀ x x' : X, ρ (π x) (π x') ≤ δ → d x x' ≤ ε)
    (hψ_unif : ∀ s s' : ℝ, |s - s'| ≤ η → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ δ / 2)
    {n : ℕ} (hn : 0 < n) :
    widimEps (Dynamics.dynDist (⇑(ϕ.toHomeomorph 1)) d n) ε ≤
      widimEps (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ))) η + (n : ℕ∞) := by
  let _ : T2Space Y := hρ.t2Space
  let _ : Nonempty Y := Nonempty.map π ‹Nonempty X›
  have hτ_nn : 0 ≤ reparamMax hπ * (n : ℝ) :=
    mul_nonneg (reparamMax_pos hπ hfix).le (Nat.cast_nonneg n)
  let _ : Nonempty (Fin n → Set.Icc (0 : ℝ) (reparamMax hπ * (n : ℝ))) :=
    ⟨fun _ ↦ ⟨0, le_rfl, hτ_nn⟩⟩
  calc widimEps (Dynamics.dynDist (⇑(ϕ.toHomeomorph 1)) d n) ε
      ≤ widimEps (fun p q : Y × (Fin n → Set.Icc (0 : ℝ) (reparamMax hπ * (n : ℝ))) ↦
          max (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ)) p.1 q.1) (dist p.2 q.2)) η :=
        widimEps_dynDist_one_le_prod_reparamMax hπ hfix hρ hη_lt hπ_unif hψ_unif hn
    _ ≤ widimEps (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ))) η +
          widimEps (dist : (Fin n → Set.Icc (0 : ℝ) (reparamMax hπ * (n : ℝ))) →
            (Fin n → Set.Icc (0 : ℝ) (reparamMax hπ * (n : ℝ))) → ℝ) η :=
        widimEps_prod_le (isCompatibleMetric_flowBowenDistIcc ψ hρ _)
          TopologicalSpace.isCompatibleMetric_dist hη_pos
    _ ≤ widimEps (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ))) η + (n : ℕ∞) :=
        add_le_add_right (widimEps_pi_Icc_const_le hη_pos hτ_nn n) _

/-- Scale-level upper bound comparing `meanWidimEps` of $\varphi_1$ with `flowWidimScale` of $\psi$:
`meanWidimEps (⇑(ϕ.toHomeomorph 1)) d ε ≤ ENNReal.ofReal (reparamMax hπ) * flowWidimScale ψ ρ η +
1`. -/
theorem meanWidimEps_one_le_reparamMax_mul_flowWidimScale_add_one [CompactSpace X] [Nonempty X]
    [CompactSpace Y] (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε δ η : ℝ} (hε : 0 < ε) (hη_pos : 0 < η) (hη_lt : η < δ / 2)
    (hπ_unif : ∀ x x' : X, ρ (π x) (π x') ≤ δ → d x x' ≤ ε)
    (hψ_unif : ∀ s s' : ℝ, |s - s'| ≤ η → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ δ / 2) :
    meanWidimEps (⇑(ϕ.toHomeomorph 1)) d ε ≤
      ENNReal.ofReal (reparamMax hπ) * flowWidimScale ψ ρ η + 1 := by
  let _ : T2Space Y := hρ.t2Space
  have hM_pos : 0 < reparamMax hπ := reparamMax_pos hπ hfix
  have hlim_lhs := tendsto_widimEps_dynDist_div_atTop (ϕ.toHomeomorph 1).continuous hd hε
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (reparamMax hπ) *
        ((widimEps (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ))) η).toENNReal /
          ENNReal.ofReal (reparamMax hπ * (n : ℝ))) + 1) atTop
      (𝓝 (ENNReal.ofReal (reparamMax hπ) * flowWidimScale ψ ρ η + 1)) :=
    ((ENNReal.Tendsto.const_mul
      ((tendsto_widimEps_flowBowenDistIcc_div_atTop ψ hρ hη_pos).comp
        (Tendsto.const_mul_atTop hM_pos tendsto_natCast_atTop_atTop))
      (Or.inr ENNReal.ofReal_ne_top))).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (widimEps_lt_top (isCompatibleMetric_flowBowenDistIcc ψ hρ _) hη_pos).ne
  have hwid := widimEps_dynDist_one_le_flowBowenDistIcc_add hπ hfix hρ hη_pos hη_lt
    hπ_unif hψ_unif hn
  have henn : (widimEps (Dynamics.dynDist (⇑(ϕ.toHomeomorph 1)) d n) ε).toENNReal ≤
      (widimEps (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ))) η).toENNReal + (n : ℝ≥0∞) := by
    calc (widimEps (Dynamics.dynDist (⇑(ϕ.toHomeomorph 1)) d n) ε).toENNReal
        ≤ (widimEps (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ))) η + (n : ℕ∞)).toENNReal :=
          ENat.toENNReal_mono hwid
      _ = (k : ℝ≥0∞) + (n : ℝ≥0∞) := by rw [← hk, ← Nat.cast_add, ENat.toENNReal_coe, Nat.cast_add]
      _ = (widimEps (flowBowenDistIcc ψ ρ (reparamMax hπ * (n : ℝ))) η).toENNReal +
            (n : ℝ≥0∞) := by rw [← hk, ENat.toENNReal_coe]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  refine (ENNReal.div_le_div_right henn (n : ℝ≥0∞)).trans_eq ?_
  rw [ENNReal.add_div, ENNReal.div_self hn0 hntop]
  congr 1
  rw [ENNReal.ofReal_mul hM_pos.le, ENNReal.ofReal_natCast, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top]

/-- Unrescaled $+1$ upper bound `flowMeanDim ϕ ≤ ENNReal.ofReal (reparamMax hπ) * flowMeanDim ψ +
1`. -/
theorem flowMeanDim_le_reparamMax_mul_add_one
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    flowMeanDim ϕ ≤ ENNReal.ofReal (reparamMax hπ) * flowMeanDim ψ + 1 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  refine flowMeanDim_le_of_forall_meanWidimEps_le ϕ hd fun ε hε ↦ ?_
  obtain ⟨δ, _, _, hπ_unif, η, hη_pos, hη_lt, hψ_unif⟩ :=
    exists_delta_eta_for_reparamMax hd hρ hε
  refine (meanWidimEps_one_le_reparamMax_mul_flowWidimScale_add_one hπ hfix hd hρ hε hη_pos
    hη_lt hπ_unif hψ_unif).trans ?_
  have hscale : flowWidimScale ψ ρ η ≤ flowMeanDim ψ := by
    rw [flowMeanDim_eq_sSup_flowWidimScale ψ hρ]; exact le_sSup ⟨η, hη_pos, rfl⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hscale zero_le) le_rfl

/-- Upper mean dimension bound $\mathrm{mdim}(X, \varphi) \le M \cdot \mathrm{mdim}(Y, \psi)$
for weakly equivalent fixed-point-free flows, obtained via $N$-rescaling and $N \to \infty$. -/
theorem flowMeanDim_le_reparamMax_mul
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    flowMeanDim ϕ ≤ ENNReal.ofReal (reparamMax hπ) * flowMeanDim ψ := by
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  let _ : T2Space Y := hρ.t2Space
  refine le_of_forall_natCast_mul_le_add_one fun N hN ↦ ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ϕN := rescaledFlow ϕ (N : ℝ)
  let ψN := rescaledFlow ψ (N : ℝ)
  have hπ_N : Flow.IsFlowEquivalence π ϕN ψN := isFlowEquivalence_rescaledFlow hπ hN_pos
  have h1 := flowMeanDim_le_reparamMax_mul_add_one hπ_N (hfix.rescaledFlow hN_pos.ne')
  have hM_le : reparamMax hπ_N ≤ reparamMax hπ := reparamMax_rescaledFlow_le hπ hfix hN hπ_N
  have hϕN : flowMeanDim ϕN = (N : ℝ≥0∞) * flowMeanDim ϕ := by
    rw [flowMeanDim_rescaled_eq ϕ ϕN (rescaledFlow_apply ϕ (N : ℝ)), abs_of_pos hN_pos,
      ENNReal.ofReal_natCast]
  have hψN : flowMeanDim ψN = (N : ℝ≥0∞) * flowMeanDim ψ := by
    rw [flowMeanDim_rescaled_eq ψ ψN (rescaledFlow_apply ψ (N : ℝ)), abs_of_pos hN_pos,
      ENNReal.ofReal_natCast]
  rw [hϕN, hψN] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  calc ENNReal.ofReal (reparamMax hπ_N) * ((N : ℝ≥0∞) * flowMeanDim ψ)
      ≤ ENNReal.ofReal (reparamMax hπ) * ((N : ℝ≥0∞) * flowMeanDim ψ) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hM_le) zero_le
    _ = (N : ℝ≥0∞) * (ENNReal.ofReal (reparamMax hπ) * flowMeanDim ψ) := by ring

end EstimateForMax

/-! ### Section 4.4: Estimate for $m$ (Lemma 4.6 and lower bound) -/

section EstimateForMin

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}

/-- Lower-rate width-dimension comparison against $X \times [0, n]^n$ via level-crossing times:
for compatible metrics $d, \rho$, small scales $0 < \eta < \delta$, and $n \in \mathbb{N}$,
$$\mathrm{Widim}_\varepsilon(Y, \rho^\psi_{[0, mn]\cap(m\mathbb{Z})}) \le
  \mathrm{Widim}_\eta(X \times [0, n]^n, d^\varphi_{[0, n]} \times_{\ell^\infty}
  \mathrm{dist}_{\ell^\infty}).$$ -/
theorem widimEps_dynDist_reparamMin_succ_le_prod [CompactSpace X] [T2Space Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε δ η : ℝ} (hη_pos : 0 < η) (hη_lt : η < δ)
    (hπ_unif : ∀ x x' : X, d x x' ≤ δ → ρ (π x) (π x') ≤ ε / 2)
    (hψ_unif : ∀ s s' : ℝ, |s - s'| ≤ δ → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ ε / 2)
    (hθ_unif : ∀ t t' : ℝ, |t - t'| ≤ η → ∀ x : X,
      |timeReparam hπ t x - timeReparam hπ t' x| ≤ δ)
    (n : ℕ) :
    widimEps (Dynamics.dynDist (⇑(ψ.toHomeomorph (reparamMin hπ))) ρ (n + 1)) ε ≤
      widimEps (fun p q : X × (Fin n → Set.Icc (0 : ℝ) (n : ℝ)) ↦
        max (flowBowenDistIcc ϕ d (n : ℝ) p.1 q.1) (dist p.2 q.2)) η := by
  rcases isEmpty_or_nonempty X with _ | _
  · have : IsEmpty Y := ⟨fun y ↦ ‹IsEmpty X›.false (π.symm y)⟩
    simp
  · let g : Y → X × (Fin n → Set.Icc (0 : ℝ) (n : ℝ)) := fun y ↦
      (π.symm y, fun j : Fin n ↦ ⟨levelCrossingTime hπ (j.1 + 1) (π.symm y),
        levelCrossingTime_nonneg hπ hfix (j.1 + 1) (π.symm y),
        (levelCrossingTime_le_natCast hπ hfix (j.1 + 1) (π.symm y)).trans
          (by exact_mod_cast Nat.succ_le_of_lt j.2)⟩)
    have hg_cont : Continuous g :=
      π.symm.continuous.prodMk (continuous_pi fun j ↦
        ((continuous_levelCrossingTime hπ hfix (j.1 + 1)).comp π.symm.continuous).subtype_mk _)
    refine widimEps_le_of_imp_le hg_cont fun y y' hle ↦ ?_
    have hbowen : flowBowenDistIcc ϕ d (n : ℝ) (π.symm y) (π.symm y') ≤ η :=
      (le_max_left _ _).trans hle
    have hcube : dist (g y).2 (g y').2 ≤ η := (le_max_right _ _).trans hle
    refine (Dynamics.dynDist_le_iff (Nat.succ_pos n)).mpr fun i hi ↦ ?_
    rw [flow_toHomeomorph_iterate, flow_toHomeomorph_iterate]
    let x : X := π.symm y
    let x' : X := π.symm y'
    let t : ℝ := levelCrossingTime hπ i x
    let t' : ℝ := levelCrossingTime hπ i x'
    have ht_mem : t ∈ Icc 0 (max (n : ℝ) 0) :=
      ⟨levelCrossingTime_nonneg hπ hfix i x,
        ((levelCrossingTime_le_natCast hπ hfix i x).trans
          (by exact_mod_cast Nat.le_of_lt_succ hi)).trans (le_max_left (n : ℝ) 0)⟩
    have hd_t : d (ϕ t x) (ϕ t x') ≤ δ :=
      ((flowBowenDistIcc_le_iff ϕ hd).mp hbowen t ht_mem).trans hη_lt.le
    have h1 : ρ (ψ (reparamMin hπ * (i : ℝ)) y) (ψ (timeReparam hπ t x') y') ≤ ε / 2 := by
      have hy_eq : ψ (reparamMin hπ * (i : ℝ)) y = π (ϕ t x) := by
        simpa [x, t, π.apply_symm_apply] using
          psi_reparamMin_mul_eq_pi_flow_levelCrossingTime hπ i x
      have hy'_eq : ψ (timeReparam hπ t x') y' = π (ϕ t x') := by
        simpa [x', π.apply_symm_apply] using psi_timeReparam hπ t x'
      rw [hy_eq, hy'_eq]
      exact hπ_unif _ _ hd_t
    have htt' : |t - t'| ≤ η := by
      rcases i with _ | k
      · simp [t, t', levelCrossingTime_zero, hη_pos.le]
      · have hk : k < n := Nat.lt_of_succ_lt_succ hi
        have hdist_j : dist ((g y).2 ⟨k, hk⟩) ((g y').2 ⟨k, hk⟩) ≤ η :=
          (dist_le_pi_dist (g y).2 (g y').2 ⟨k, hk⟩).trans hcube
        rwa [Subtype.dist_eq, Real.dist_eq] at hdist_j
    have hθ_diff : |timeReparam hπ t x' - reparamMin hπ * (i : ℝ)| ≤ δ := by
      rw [← timeReparam_levelCrossingTime hπ i x']
      exact hθ_unif t t' htt' x'
    have h2 : ρ (ψ (timeReparam hπ t x') y') (ψ (reparamMin hπ * (i : ℝ)) y') ≤ ε / 2 :=
      hψ_unif _ _ hθ_diff y'
    exact (hρ.dist_triangle _ _ _).trans (by linarith)

/-- Additive separation of the flow Bowen width dimension and the $n$-cube width dimension for the
lower rate $m$:
$$\mathrm{Widim}_\varepsilon(Y, \rho^{\psi_m}_{n+1}) \le \mathrm{Widim}_\eta(X, d^\varphi_{[0,
n]}) + n.$$ -/
theorem widimEps_dynDist_reparamMin_succ_le_flowBowenDistIcc_add [CompactSpace X] [Nonempty X]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε δ η : ℝ} (hη_pos : 0 < η) (hη_lt : η < δ)
    (hπ_unif : ∀ x x' : X, d x x' ≤ δ → ρ (π x) (π x') ≤ ε / 2)
    (hψ_unif : ∀ s s' : ℝ, |s - s'| ≤ δ → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ ε / 2)
    (hθ_unif : ∀ t t' : ℝ, |t - t'| ≤ η → ∀ x : X,
      |timeReparam hπ t x - timeReparam hπ t' x| ≤ δ)
    (n : ℕ) :
    widimEps (Dynamics.dynDist (⇑(ψ.toHomeomorph (reparamMin hπ))) ρ (n + 1)) ε ≤
      widimEps (flowBowenDistIcc ϕ d (n : ℝ)) η + (n : ℕ∞) := by
  let _ : T2Space Y := hρ.t2Space
  let _ : Nonempty (Fin n → Set.Icc (0 : ℝ) (n : ℝ)) :=
    ⟨fun _ ↦ ⟨0, le_rfl, Nat.cast_nonneg n⟩⟩
  calc widimEps (Dynamics.dynDist (⇑(ψ.toHomeomorph (reparamMin hπ))) ρ (n + 1)) ε
      ≤ widimEps (fun p q : X × (Fin n → Set.Icc (0 : ℝ) (n : ℝ)) ↦
          max (flowBowenDistIcc ϕ d (n : ℝ) p.1 q.1) (dist p.2 q.2)) η :=
        widimEps_dynDist_reparamMin_succ_le_prod hπ hfix hd hρ hη_pos hη_lt
          hπ_unif hψ_unif hθ_unif n
    _ ≤ widimEps (flowBowenDistIcc ϕ d (n : ℝ)) η +
          widimEps (dist : (Fin n → Set.Icc (0 : ℝ) (n : ℝ)) →
            (Fin n → Set.Icc (0 : ℝ) (n : ℝ)) → ℝ) η :=
        widimEps_prod_le (isCompatibleMetric_flowBowenDistIcc ϕ hd (n : ℝ))
          TopologicalSpace.isCompatibleMetric_dist hη_pos
    _ ≤ widimEps (flowBowenDistIcc ϕ d (n : ℝ)) η + (n : ℕ∞) :=
        add_le_add_right (widimEps_pi_Icc_const_le hη_pos (Nat.cast_nonneg n) n) _

/-- Scale-level lower bound comparing `meanWidimEps` of $\psi_m$ with `flowWidimScale` of
$\varphi$:
`meanWidimEps (⇑(ψ.toHomeomorph (reparamMin hπ))) ρ ε ≤ flowWidimScale ϕ d η + 1`. -/
theorem meanWidimEps_reparamMin_le_flowWidimScale_add_one [CompactSpace X] [Nonempty X]
    [CompactSpace Y] (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ρ : Y → Y → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε δ η : ℝ} (hε : 0 < ε) (hη_pos : 0 < η) (hη_lt : η < δ)
    (hπ_unif : ∀ x x' : X, d x x' ≤ δ → ρ (π x) (π x') ≤ ε / 2)
    (hψ_unif : ∀ s s' : ℝ, |s - s'| ≤ δ → ∀ y : Y, ρ (ψ s y) (ψ s' y) ≤ ε / 2)
    (hθ_unif : ∀ t t' : ℝ, |t - t'| ≤ η → ∀ x : X,
      |timeReparam hπ t x - timeReparam hπ t' x| ≤ δ) :
    meanWidimEps (⇑(ψ.toHomeomorph (reparamMin hπ))) ρ ε ≤ flowWidimScale ϕ d η + 1 := by
  let m : ℝ := reparamMin hπ
  let T : Y → Y := ⇑(ψ.toHomeomorph m)
  have hlim_1 : Tendsto (fun n : ℕ ↦
      (widimEps (Dynamics.dynDist T ρ (n + 1)) ε).toENNReal / ((n + 1 : ℕ) : ℝ≥0∞)) atTop
      (𝓝 (meanWidimEps T ρ ε)) :=
    (tendsto_widimEps_dynDist_div_atTop (ψ.toHomeomorph m).continuous hρ hε).comp
      (tendsto_add_atTop_nat 1)
  have hlim_2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) atTop (𝓝 1) := by
    have hreal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / (n : ℝ))) atTop
        (𝓝 (ENNReal.ofReal (1 + 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
    rw [add_zero, ENNReal.ofReal_one] at hreal
    refine hreal.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : 1 + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    rw [heq, ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      ((widimEps (Dynamics.dynDist T ρ (n + 1)) ε).toENNReal / ((n + 1 : ℕ) : ℝ≥0∞)) *
        (((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞))) atTop (𝓝 (meanWidimEps T ρ ε)) := by
    simpa only [mul_one] using ENNReal.Tendsto.mul hlim_1 (Or.inr ENNReal.one_ne_top) hlim_2
      (Or.inl one_ne_zero)
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (widimEps (flowBowenDistIcc ϕ d (n : ℝ)) η).toENNReal / ENNReal.ofReal (n : ℝ) + 1) atTop
      (𝓝 (flowWidimScale ϕ d η + 1)) :=
    ((tendsto_widimEps_flowBowenDistIcc_div_atTop ϕ hd hη_pos).comp
      tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (widimEps_lt_top (isCompatibleMetric_flowBowenDistIcc ϕ hd (n : ℝ)) hη_pos).ne
  have hwid := widimEps_dynDist_reparamMin_succ_le_flowBowenDistIcc_add hπ hfix hd hρ hη_pos hη_lt
    hπ_unif hψ_unif hθ_unif n
  have henn : (widimEps (Dynamics.dynDist T ρ (n + 1)) ε).toENNReal ≤
      (widimEps (flowBowenDistIcc ϕ d (n : ℝ)) η).toENNReal + (n : ℝ≥0∞) := by
    calc (widimEps (Dynamics.dynDist T ρ (n + 1)) ε).toENNReal
        ≤ (widimEps (flowBowenDistIcc ϕ d (n : ℝ)) η + (n : ℕ∞)).toENNReal :=
          ENat.toENNReal_mono hwid
      _ = (k : ℝ≥0∞) + (n : ℝ≥0∞) := by rw [← hk, ← Nat.cast_add, ENat.toENNReal_coe, Nat.cast_add]
      _ = (widimEps (flowBowenDistIcc ϕ d (n : ℝ)) η).toENNReal + (n : ℝ≥0∞) := by
          rw [← hk, ENat.toENNReal_coe]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hn10 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn1top : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  have hsplit : ((widimEps (Dynamics.dynDist T ρ (n + 1)) ε).toENNReal / ((n + 1 : ℕ) : ℝ≥0∞)) *
      (((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) =
      (widimEps (Dynamics.dynDist T ρ (n + 1)) ε).toENNReal / (n : ℝ≥0∞) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← mul_assoc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hn10 hn1top, one_mul]
  rw [hsplit]
  refine (ENNReal.div_le_div_right henn (n : ℝ≥0∞)).trans_eq ?_
  rw [ENNReal.add_div, ENNReal.div_self hn0 hntop, ENNReal.ofReal_natCast]

/-- Unrescaled $+1$ lower bound
`ENNReal.ofReal (reparamMin hπ) * flowMeanDim ψ ≤ flowMeanDim ϕ + 1`. -/
theorem reparamMin_mul_flowMeanDim_le_add_one
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ENNReal.ofReal (reparamMin hπ) * flowMeanDim ψ ≤ flowMeanDim ϕ + 1 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  let _ : T2Space Y := hρ.t2Space
  have hm_pos : 0 < reparamMin hπ := reparamMin_pos hπ hfix
  have hresc : ENNReal.ofReal (reparamMin hπ) * flowMeanDim ψ =
      flowMeanDim (rescaledFlow ψ (reparamMin hπ)) := by
    have h := flowMeanDim_rescaled_eq ψ (rescaledFlow ψ (reparamMin hπ))
      (rescaledFlow_apply ψ (reparamMin hπ))
    rw [abs_of_pos hm_pos] at h
    exact h.symm
  rw [hresc]
  refine flowMeanDim_le_of_forall_meanWidimEps_le (rescaledFlow ψ (reparamMin hπ)) hρ fun ε hε ↦ ?_
  rw [rescaledFlow_toHomeomorph_one]
  obtain ⟨δ, _, _, hπ_unif, hψ_unif, η, hη_pos, hη_lt, hθ_unif⟩ :=
    exists_delta_eta_for_reparamMin hπ hfix hd hρ hε
  refine (meanWidimEps_reparamMin_le_flowWidimScale_add_one hπ hfix hd hρ hε hη_pos hη_lt
    hπ_unif hψ_unif hθ_unif).trans ?_
  have hscale : flowWidimScale ϕ d η ≤ flowMeanDim ϕ := by
    rw [flowMeanDim_eq_sSup_flowWidimScale ϕ hd]; exact le_sSup ⟨η, hη_pos, rfl⟩
  exact add_le_add hscale le_rfl

/-- Lower mean dimension bound $m \cdot \mathrm{mdim}(Y, \psi) \le \mathrm{mdim}(X, \varphi)$
for weakly equivalent fixed-point-free flows, obtained via $N$-rescaling and $N \to \infty$. -/
theorem reparamMin_mul_le_flowMeanDim
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ENNReal.ofReal (reparamMin hπ) * flowMeanDim ψ ≤ flowMeanDim ϕ := by
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  let _ : T2Space Y := hρ.t2Space
  refine le_of_forall_natCast_mul_le_add_one fun N hN ↦ ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ϕN := rescaledFlow ϕ (N : ℝ)
  let ψN := rescaledFlow ψ (N : ℝ)
  have hπ_N : Flow.IsFlowEquivalence π ϕN ψN := isFlowEquivalence_rescaledFlow hπ hN_pos
  have h1 := reparamMin_mul_flowMeanDim_le_add_one hπ_N (hfix.rescaledFlow hN_pos.ne')
  have hm_le : reparamMin hπ ≤ reparamMin hπ_N :=
    reparamMin_le_reparamMin_rescaledFlow hπ hfix hN hπ_N
  have hϕN : flowMeanDim ϕN = (N : ℝ≥0∞) * flowMeanDim ϕ := by
    rw [flowMeanDim_rescaled_eq ϕ ϕN (rescaledFlow_apply ϕ (N : ℝ)), abs_of_pos hN_pos,
      ENNReal.ofReal_natCast]
  have hψN : flowMeanDim ψN = (N : ℝ≥0∞) * flowMeanDim ψ := by
    rw [flowMeanDim_rescaled_eq ψ ψN (rescaledFlow_apply ψ (N : ℝ)), abs_of_pos hN_pos,
      ENNReal.ofReal_natCast]
  rw [hϕN, hψN] at h1
  refine le_trans ?_ h1
  calc (N : ℝ≥0∞) * (ENNReal.ofReal (reparamMin hπ) * flowMeanDim ψ)
      = ENNReal.ofReal (reparamMin hπ) * ((N : ℝ≥0∞) * flowMeanDim ψ) := by ring
    _ ≤ ENNReal.ofReal (reparamMin hπ_N) * ((N : ℝ≥0∞) * flowMeanDim ψ) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hm_le) zero_le

end EstimateForMin

/-! ### Section 4.1: Theorem 4.1 and Non-Vacuity on `AddCircle (1 : ℝ)` -/

section TheoremAndNonVacuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}

/-- **Mean dimension relation for weakly equivalent flows without fixed points**:
for weakly equivalent continuous $\mathbb{R}$-flows $(X, \varphi)$ and $(Y, \psi)$ without fixed
points on compact metrizable spaces,
$$m \cdot \mathrm{mdim}(Y, \psi) \le \mathrm{mdim}(X, \varphi) \le
  M \cdot \mathrm{mdim}(Y, \psi).$$ -/
theorem flowMeanDim_weaklyEquivalent_bounds
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ENNReal.ofReal (reparamMin hπ) * flowMeanDim ψ ≤ flowMeanDim ϕ ∧
      flowMeanDim ϕ ≤ ENNReal.ofReal (reparamMax hπ) * flowMeanDim ψ :=
  ⟨reparamMin_mul_le_flowMeanDim hπ hfix, flowMeanDim_le_reparamMax_mul hπ hfix⟩

/-- Positive proportionality of mean dimension for weakly equivalent fixed-point-free flows on
compact metrizable spaces: there exists $0 < C < \infty$ such that
$\mathrm{mdim}(X, \varphi) = C \cdot \mathrm{mdim}(Y, \psi)$. -/
theorem exists_pos_flowMeanDim_eq_mul_of_areWeaklyEquivalent
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hweq : AreWeaklyEquivalent ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ∃ C : ℝ, 0 < C ∧ flowMeanDim ϕ = ENNReal.ofReal C * flowMeanDim ψ := by
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  let _ : T2Space Y := hρ.t2Space
  obtain ⟨π, hπ⟩ := hweq
  obtain ⟨hlo, hhi⟩ := flowMeanDim_weaklyEquivalent_bounds hπ hfix
  have hm_pos : 0 < reparamMin hπ := reparamMin_pos hπ hfix
  rcases eq_or_ne (flowMeanDim ψ) 0 with h0 | hne0
  · refine ⟨reparamMin hπ, hm_pos, ?_⟩
    rw [h0, mul_zero] at hhi ⊢
    exact le_antisymm hhi bot_le
  · rcases eq_or_ne (flowMeanDim ψ) ⊤ with htop | hne_top
    · refine ⟨reparamMin hπ, hm_pos, ?_⟩
      have hm0 : ENNReal.ofReal (reparamMin hπ) ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
      rw [htop, ENNReal.mul_top hm0] at hlo ⊢
      exact top_le_iff.mp hlo
    · have hψ_pos : 0 < (flowMeanDim ψ).toReal := ENNReal.toReal_pos hne0 hne_top
      have hϕ_ne0 : flowMeanDim ϕ ≠ 0 := by
        intro hϕ0
        rw [hϕ0, nonpos_iff_eq_zero, mul_eq_zero] at hlo
        rcases hlo with hm0 | hψ0
        · exact (ENNReal.ofReal_pos.mpr hm_pos).ne' hm0
        · exact hne0 hψ0
      have hϕ_ne_top : flowMeanDim ϕ ≠ ⊤ := by
        intro hϕtop
        rw [hϕtop, top_le_iff, ENNReal.mul_eq_top] at hhi
        rcases hhi with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne_top h2
        · exact ENNReal.ofReal_ne_top h1
      let a : ℝ := (flowMeanDim ϕ).toReal
      let b : ℝ := (flowMeanDim ψ).toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos hϕ_ne0 hϕ_ne_top
      have ha_eq : ENNReal.ofReal a = flowMeanDim ϕ := ENNReal.ofReal_toReal hϕ_ne_top
      have hb_eq : ENNReal.ofReal b = flowMeanDim ψ := ENNReal.ofReal_toReal hne_top
      refine ⟨a / b, div_pos ha_pos hψ_pos, ?_⟩
      rw [← ha_eq, ← hb_eq, ← ENNReal.ofReal_mul (div_nonneg ha_pos.le hψ_pos.le),
        div_mul_cancel₀ a hψ_pos.ne']

/-- Concrete non-vacuity witness on `AddCircle (1 : ℝ)`: the unit-speed rotation flow and its
speed-$2$ rescaling satisfy the hypotheses of `flowMeanDim_weaklyEquivalent_bounds` with
$m = M = 1 / 2 > 0$. -/
theorem unitAddCircle_flowMeanDim_weaklyEquivalent_witness :
    let ϕ := Flow.unitAddCircleRotFlow
    let ψ := rescaledFlow Flow.unitAddCircleRotFlow 2
    let hπ := isFlowEquivalence_rescaledFlow_right (Flow.IsFlowEquivalence.refl ϕ) zero_lt_two
    HasNoFixedPoints ϕ ∧
      AreWeaklyEquivalent ϕ ψ ∧
      reparamMin hπ = 1 / 2 ∧
      reparamMax hπ = 1 / 2 ∧
      (ENNReal.ofReal (reparamMin hπ) * flowMeanDim ψ ≤ flowMeanDim ϕ ∧
        flowMeanDim ϕ ≤ ENNReal.ofReal (reparamMax hπ) * flowMeanDim ψ) := by
  dsimp only
  let ϕ := Flow.unitAddCircleRotFlow
  let ψ := rescaledFlow Flow.unitAddCircleRotFlow 2
  let hπ := isFlowEquivalence_rescaledFlow_right (Flow.IsFlowEquivalence.refl ϕ) zero_lt_two
  obtain ⟨_, _, _, hfix, _, hweq⟩ := hasNoFixedPoints_and_areWeaklyEquivalent_unitAddCircle
  have hθ_eq : ∀ x : AddCircle (1 : ℝ), timeReparam hπ 1 x = 1 / 2 := fun x ↦ by
    have heq := eq_timeReparam_of_properties hπ hfix (x := x) (f := fun t : ℝ ↦ t / 2)
      (fun t ↦ by simp [ϕ, mul_div_cancel₀]) (by simp)
      (fun _ _ hab ↦ div_lt_div_of_pos_right hab zero_lt_two)
      (continuous_id.div_const 2) 1
    simpa using heq.symm
  have hm_eq : reparamMin hπ = 1 / 2 := by
    rw [reparamMin_def]
    have hr : Set.range (fun x : AddCircle (1 : ℝ) ↦ timeReparam hπ 1 x) = {1 / 2} := by
      ext y; simp [hθ_eq]
    rw [hr, csInf_singleton]
  have hM_eq : reparamMax hπ = 1 / 2 := by
    rw [reparamMax_def]
    have hr : Set.range (fun x : AddCircle (1 : ℝ) ↦ timeReparam hπ 1 x) = {1 / 2} := by
      ext y; simp [hθ_eq]
    rw [hr, csSup_singleton]
  exact ⟨hfix, hweq, hm_eq, hM_eq, flowMeanDim_weaklyEquivalent_bounds hπ hfix⟩

end TheoremAndNonVacuity

end Papers.arxiv_2602_22643
