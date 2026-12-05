module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.LRSBackwardClassification

/-!
# Formalization Notes Disproofs and Witnesses for Backward `\label{lem:LRS3d}`

Formal refutations, under standard Lean axioms, of four discrepancies in the backward-time
statements of `\label{lem:LRS3d}` (`main.tex`, lines 1378–1379,
`arXiv:2603.13104`), paired with explicit `LRS1Set5` non-vacuity witnesses across all parameter
regimes (`v ∈ (0, 1 / 4)`, `v = 1 / 4`, `v ∈ (1 / 4, 1)`). Notice that the forward statements of
`\label{lem:LRS3d}` (`LRSInvariant`) as well as `\label{lem:generic}` and `\label{mainthm}`
(`Attractor`) rely only on forward time and are unaffected.

## Main declarations

* `erratum_lemLRS3d_critical_supercritical_no_backward_global`: at `v ∈ [1 / 4, 1)` (in particular
  `v = 1 / 4`), no `LRS1Set5` solution exists on `(-∞, t₀]`, refuting both the inclusion of
  `v = 1 / 4` in the sub-quarter separatrix regime and infinite-time blowup statements.
* `erratum_lemLRS3d_critical_no_Q1_or_separatrix`: specialized refutation at `v = 1 / 4`.
* `erratum_lemLRS3d_separatrix_sign`: for every `v ∈ (0, 1)`, no backward-global `LRS1Set5`
  solution satisfies `Σ₊(t) → -1 / (4 v)` as `t → -∞` (the sub-quarter separatrix equilibrium lies
  at `+1 / (4 v)`).
* `erratum_lemLRS3d_subQuarter_Q1_unbounded`: for every `v ∈ (0, 1)`, any backward-global
  `LRS1Set5` solution with `Σ₊(t) → 1` as `t → -∞` satisfies `N₂(t), N₃(t) → +∞` and
  `α(γ) = ∅`, refuting convergence to `Q₁ = (1, 0, 0)` in `N₂` or in `ℝ⁵`.
* `erratum_lemLRS3d_blowup_finite_time_and_left_sign`: for every `v ∈ (0, 1)`, invariant
  left-cone trajectories blow up at finite `T_min < t₀` with `Σ₊(t) → -∞` as `t → T_min⁺` (rather
  than `+∞` or at `t → ±∞`).
* `lrs1Set5_nonvacuity_witness`: concrete joint witnesses across `v = 1 / 8`, `v = 1 / 4`, and
  `v = 3 / 4` realizing the `Q₁`-basin, `+1 / (4 v)` separatrix, finite-time `+∞` blowup,
  finite-time `-∞` blowup, and universal critical/supercritical blowup.

## Source correspondence

* `main.tex`: `\label{lem:LRS3d}` (lines 1378–1379, backward
  claims). Repaired classification in `LRSBackwardClassification`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

section BackwardErrata

/-- **Erratum 1 (Critical & supercritical non-global backward flow, `main.tex:1378–1379`)**:
for every `v ∈ [1 / 4, 1)` (in particular `v = 1 / 4`), every `t₀ : ℝ`, and every `y₀ ∈ LRS1Set5`,
no constrained `LRS1Set5` solution starting at `(t₀, y₀)` exists on all of `Iic t₀`. Every
solution blows up in finite backward time. -/
theorem erratum_lemLRS3d_critical_supercritical_no_backward_global {v : ℝ} (hv : v ∈ Ico (1 / 4) 1)
    (t₀ : ℝ) {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5) :
    ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5), γ t₀ = y₀ ∧ IsSolution5On v γ (Iic t₀) := by
  rintro ⟨γ, hγ0, hγ_sol⟩
  obtain ⟨T_min, γ_max, hT_lt, -, -, -, -, -, -, -, huniq⟩ :=
    lrs1Set5_backward_critical_supercritical hv t₀ hy₀
  obtain ⟨hsub, -⟩ :=
    huniq (Iic t₀) γ (convex_Iic t₀) (mem_Iic.mpr le_rfl) hγ0 hγ_sol.isODE5On
  have hmem : T_min ∈ Ioi T_min := hsub (mem_Iic.mpr hT_lt.le)
  exact lt_irrefl T_min (mem_Ioi.mp hmem)

/-- **Erratum 1a (`v = 1 / 4` specialization, `main.tex:1378`)**: at `v = 1 / 4`, no `LRS1Set5`
solution starting at `y₀ ∈ LRS1Set5` exists on `Iic t₀`; hence neither a backward separatrix nor a
`Q₁`-convergent backward trajectory exists at `v = 1 / 4`. -/
theorem erratum_lemLRS3d_critical_no_Q1_or_separatrix (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5) :
    ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5), γ t₀ = y₀ ∧ IsSolution5On (1 / 4) γ (Iic t₀) :=
  erratum_lemLRS3d_critical_supercritical_no_backward_global ⟨le_rfl, by norm_num⟩ t₀ hy₀

/-- **Erratum 2 (Separatrix sign error, `main.tex:1378`)**: for every `v ∈ (0, 1)`, no
backward-global `LRS1Set5` trajectory on `Iic t₀` has `γ t 0 → -1 / (4 * v)` as `t → -∞` (the
actual sub-quarter separatrix limit lies at `+1 / (4 * v)`). -/
theorem erratum_lemLRS3d_separatrix_sign {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : ∀ t ≤ t₀, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) :
    ¬ Tendsto (fun t ↦ γ t 0) atBot (𝓝 (-1 / (4 * v))) := by
  intro hlim_neg
  obtain ⟨I, γ_max, -, -, -, -, -, -, huniq, hcase⟩ :=
    lrs1Set5_backward_trichotomy hv t₀ (hγ t₀ le_rfl).1
  have hIic_ode : IsODE5On v γ (Iic t₀) := fun t ht ↦
    (hγ t ht).2.hasDerivWithinAt
  obtain ⟨hsub, hEq⟩ := huniq (Iic t₀) γ (convex_Iic t₀) (mem_Iic.mpr le_rfl) rfl hIic_ode
  have hev_eq : ∀ᶠ t in atBot, γ t 0 = γ_max t 0 :=
    eventually_atBot.mpr ⟨t₀, fun t ht ↦ by rw [hEq ht]⟩
  have hlim_neg' : Tendsto (fun t ↦ γ_max t 0) atBot (𝓝 (-1 / (4 * v))) :=
    hlim_neg.congr' hev_eq
  have hnot_fin : ∀ T_min < t₀, I = Ioi T_min → False := fun T_min hT_lt hI_eq ↦ by
    have hmem : T_min ∈ Ioi T_min := hI_eq ▸ hsub (mem_Iic.mpr hT_lt.le)
    exact lt_irrefl T_min (mem_Ioi.mp hmem)
  rcases hcase with ⟨_, _, hu_lim, -⟩ | ⟨_, _, hu_lim, -⟩ |
      ⟨T_min, hT_lt, hI_eq, -⟩ | ⟨T_min, hT_lt, hI_eq, -⟩
  · have heq := tendsto_nhds_unique hlim_neg' hu_lim
    have hneg : -1 / (4 * v) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith [hv.1])
    linarith
  · have heq := tendsto_nhds_unique hlim_neg' hu_lim
    have hneg : -1 / (4 * v) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith [hv.1])
    have hpos : 0 < 1 / (4 * v) := div_pos zero_lt_one (by linarith [hv.1])
    linarith
  · exact hnot_fin T_min hT_lt hI_eq
  · exact hnot_fin T_min hT_lt hI_eq

/-- **Erratum 3 (`Q₁`-basin `N₂ = N₃ → +∞`, `main.tex:1378`)**: for every `v ∈ (0, 1)`, any
backward-global `LRS1Set5` solution on `Iic t₀` with `Σ₊(t) → 1` as `t → -∞` satisfies
`N₂(t) = N₃(t) → +∞` and `α(γ) = ∅`; hence `γ t 3` does not converge to `0` and `γ` does not
converge to `kasnerQ1`. -/
theorem erratum_lemLRS3d_subQuarter_Q1_unbounded {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : ∀ t ≤ t₀, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hlim0 : Tendsto (fun t ↦ γ t 0) atBot (𝓝 1)) :
    Tendsto (fun t ↦ γ t 3) atBot atTop ∧
      Tendsto (fun t ↦ γ t 4) atBot atTop ∧
      ¬ Tendsto (fun t ↦ γ t 3) atBot (𝓝 0) ∧
      ¬ Tendsto γ atBot (𝓝 kasnerQ1) ∧
      ODE.alphaLimitSet γ = ∅ := by
  obtain ⟨-, hz_top, hw4_top, hα_empty⟩ := lrs1Set5_backward_w_z_of_tendsto hv
    ⟨le_rfl, one_lt_one_div hv.1 hv.2⟩ hγ hlim0
  have hnot_zero : ¬ Tendsto (fun t ↦ γ t 3) atBot (𝓝 0) :=
    not_tendsto_nhds_of_tendsto_atTop hz_top 0
  have hnot_Q1 : ¬ Tendsto γ atBot (𝓝 kasnerQ1) := by
    intro hQ1
    have h3 : Tendsto (fun t ↦ γ t 3) atBot (𝓝 (kasnerQ1 3)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) 3).tendsto kasnerQ1).comp hQ1
    rw [kasnerQ1_apply] at h3
    exact hnot_zero h3
  exact ⟨hz_top, hw4_top, hnot_zero, hnot_Q1, hα_empty⟩

/-- **Erratum 4 (Finite-time blowup and left-cone `-∞` sign, `main.tex:1378–1379`)**: for every
`v ∈ (0, 1)` and every initial state `y₀ ∈ LRS1Set5` in the invariant left cone
(`max 10 (10 / v) ≤ -y₀ 0` and `y₀ 2 ^ 2 / (-y₀ 0) ^ 3 ≤ v / 3`), no solution exists on `Iic t₀`,
and the maximal solution `(Ioi T_min, γ)` (`T_min < t₀`) blows up in finite backward time with
`Σ₊(t) → -∞` (so `¬ Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop`) and `N₁, N₂, N₃ → +∞` as
`t → T_min⁺`. -/
theorem erratum_lemLRS3d_blowup_finite_time_and_left_sign {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5)
    (hx₀ : max 10 (10 / v) ≤ -y₀ 0) (hr₀ : y₀ 2 ^ 2 / (-y₀ 0) ^ 3 ≤ v / 3) :
    (¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5), γ t₀ = y₀ ∧ IsSolution5On v γ (Iic t₀)) ∧
      ∃ (T_min : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
        T_min < t₀ ∧ γ t₀ = y₀ ∧ IsSolution5On v γ (Ioi T_min) ∧
        (∀ t ∈ Ioc T_min t₀, γ t 0 ≤ y₀ 0 ∧ γ t 0 < -1) ∧
        Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atBot ∧
        ¬ Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop := by
  obtain ⟨T_min, γ, hT_lt, hγ0, hγ_sol, -, hstay, hu_bot, hw_top, hz_top, hw4_top, huniq⟩ :=
    lrs1Set5_backward_leftInvariantCone_blowup hv hy₀ hx₀ hr₀
  have hno_glob : ¬ ∃ δ : ℝ → EuclideanSpace ℝ (Fin 5),
      δ t₀ = y₀ ∧ IsSolution5On v δ (Iic t₀) := by
    rintro ⟨δ, hδ0, hδ_sol⟩
    obtain ⟨hsub, -⟩ :=
      huniq (Iic t₀) δ (convex_Iic t₀) (mem_Iic.mpr le_rfl) hδ0 hδ_sol.isODE5On
    exact lt_irrefl T_min (mem_Ioi.mp (hsub (mem_Iic.mpr hT_lt.le)))
  have hnot_top : ¬ Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop := by
    intro htop
    have : (𝓝[>] T_min).NeBot := nhdsGT_neBot T_min
    obtain ⟨t, hlt, hgt⟩ :=
      ((hu_bot.eventually (eventually_lt_atBot 0)).and
        (htop.eventually (eventually_gt_atTop 0))).exists
    linarith
  exact ⟨hno_glob, T_min, γ, hT_lt, hγ0, hγ_sol, hstay, hu_bot, hnot_top, hw_top, hz_top, hw4_top⟩

/-- **Non-vacuity witnesses across all `LRS1Set5` backward regimes**: explicitly constructs genuine
`LRS1Set5` states witnessing:
1. at `v = 1 / 8 ∈ (0, 1 / 4)`: the three-way `u₀ = 0` fiber split (`Q₁`-basin with `N₂, N₃ → +∞`,
   `+1 / (4 v) = 2` separatrix, and finite-time `+∞` blowup) plus an explicit invariant left-cone
   `(-100, 1 / 10)` finite-time `-∞` blowup trajectory;
2. at `v = 1 / 4`: a genuine `LRS1Set5` state `(0, 0, 2, 3 / 8, 3 / 8)` with no global backward
   solution;
3. at `v = 3 / 4 ∈ (1 / 4, 1)`: genuine `LRS1Set5` states witnessing finite-time blowup and
   specifically finite-time `-∞` blowup at `lrs1Point (-20) 1`. -/
theorem lrs1Set5_nonvacuity_witness :
    let y₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 2, 3 / 8, 3 / 8]
    let yL_sub : EuclideanSpace ℝ (Fin 5) := lrs1Point (-100) (1 / 10)
    let yL_sup : EuclideanSpace ℝ (Fin 5) := lrs1Point (-20) 1
    y₀ ∈ LRS1Set5 ∧ yL_sub ∈ LRS1Set5 ∧ yL_sup ∈ LRS1Set5 ∧
      (∃ wstar w₁ w₂ : ℝ, lrs1MinN1 0 < w₁ ∧ w₁ < wstar ∧ wstar < w₂ ∧
        (∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin 5), γ₁ 0 = lrs1Point 0 w₁ ∧
          IsSolution5On (1 / 8) γ₁ univ ∧ Tendsto (fun t ↦ γ₁ t 0) atBot (𝓝 1) ∧
          Tendsto (fun t ↦ γ₁ t 3) atBot atTop ∧ ¬ Tendsto γ₁ atBot (𝓝 kasnerQ1)) ∧
        (∃ γ_s : ℝ → EuclideanSpace ℝ (Fin 5), γ_s 0 = lrs1Point 0 wstar ∧
          IsSolution5On (1 / 8) γ_s univ ∧ Tendsto (fun t ↦ γ_s t 0) atBot (𝓝 2) ∧
          ¬ Tendsto (fun t ↦ γ_s t 0) atBot (𝓝 (-2))) ∧
        (∃ (T₁ : ℝ) (γ₂ : ℝ → EuclideanSpace ℝ (Fin 5)), T₁ < 0 ∧
          γ₂ 0 = lrs1Point 0 w₂ ∧ IsSolution5On (1 / 8) γ₂ (Ioi T₁) ∧
          Tendsto (fun t ↦ γ₂ t 0) (𝓝[>] T₁) atTop)) ∧
      (∃ (T₂ : ℝ) (γL_sub : ℝ → EuclideanSpace ℝ (Fin 5)), T₂ < 0 ∧
        γL_sub 0 = yL_sub ∧ IsSolution5On (1 / 8) γL_sub (Ioi T₂) ∧
        Tendsto (fun t ↦ γL_sub t 0) (𝓝[>] T₂) atBot ∧
        ¬ Tendsto (fun t ↦ γL_sub t 0) (𝓝[>] T₂) atTop) ∧
      (¬ ∃ γc : ℝ → EuclideanSpace ℝ (Fin 5), γc 0 = y₀ ∧ IsSolution5On (1 / 4) γc (Iic 0)) ∧
      (¬ ∃ γp : ℝ → EuclideanSpace ℝ (Fin 5), γp 0 = y₀ ∧ IsSolution5On (3 / 4) γp (Iic 0)) ∧
      (∃ (T₃ : ℝ) (γL_sup : ℝ → EuclideanSpace ℝ (Fin 5)), T₃ < 0 ∧
        γL_sup 0 = yL_sup ∧ IsSolution5On (3 / 4) γL_sup (Ioi T₃) ∧
        Tendsto (fun t ↦ γL_sup t 0) (𝓝[>] T₃) atBot ∧
        ¬ Tendsto (fun t ↦ γL_sup t 0) (𝓝[>] T₃) atTop) := by
  intro y₀ yL_sub yL_sup
  have hy₀ : y₀ ∈ LRS1Set5 := by
    refine mem_lrs1Set5_iff.mpr ⟨?_, by simp [y₀], by simp [y₀], by simp [y₀], by simp [y₀]⟩
    simp [y₀, constraint5_def, sigmaSq5_def, omegaK5_def]; norm_num
  have hyL_sub : yL_sub ∈ LRS1Set5 := by
    refine lrs1Point_mem (lrs1MinN1_lt_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hyL_sup : yL_sup ∈ LRS1Set5 := by
    refine lrs1Point_mem (lrs1MinN1_lt_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hv_sub : (1 / 8 : ℝ) ∈ Ioo 0 (1 / 4) := ⟨by norm_num, by norm_num⟩
  have hv_sub01 : (1 / 8 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hv_sup01 : (3 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hu₀_mem : (0 : ℝ) ∈ Ico (-1) (1 / (4 * (1 / 8 : ℝ))) := by norm_num
  obtain ⟨wstar, hwstar_gt, hfib⟩ := lrs1Set5_backward_fiber_trichotomy hv_sub hu₀_mem
  let w₁ : ℝ := (lrs1MinN1 0 + wstar) / 2
  let w₂ : ℝ := wstar + 1
  have hw₁_gt : lrs1MinN1 0 < w₁ := by dsimp [w₁]; linarith
  have hw₁_lt : w₁ < wstar := by dsimp [w₁]; linarith
  have hw₂_gt : lrs1MinN1 0 < w₂ := by dsimp [w₂]; linarith
  have hw₂_gt_star : wstar < w₂ := by dsimp [w₂]; linarith
  obtain ⟨I₁, γ₁, _, _, _, hγ₁0, hγ₁_sol, hγ₁_prop, -, hQ1, -, -⟩ := hfib w₁ hw₁_gt 0
  obtain ⟨hI₁_univ, hlim₁0, -, hlim₁3, -, -⟩ := hQ1 hw₁_lt
  obtain ⟨-, -, -, hnot_Q1, -⟩ := erratum_lemLRS3d_subQuarter_Q1_unbounded hv_sub01 (t₀ := 0)
    (fun t _ ↦ hγ₁_prop t (by simp [hI₁_univ])) hlim₁0
  obtain ⟨I_s, γ_s, _, _, _, hγs0, hγs_sol, hγs_prop, -, -, hsep, -⟩ := hfib wstar hwstar_gt 0
  obtain ⟨hIs_univ, -, hlims0, -⟩ := hsep rfl
  have hlims0' : Tendsto (fun t ↦ γ_s t 0) atBot (𝓝 2) := by
    rwa [show (1 / (4 * (1 / 8 : ℝ)) : ℝ) = 2 by norm_num] at hlims0
  have hnot_sep_neg := erratum_lemLRS3d_separatrix_sign hv_sub01 (t₀ := 0)
    (fun t _ ↦ hγs_prop t (by simp [hIs_univ]))
  have hnot_sep_neg' : ¬ Tendsto (fun t ↦ γ_s t 0) atBot (𝓝 (-2)) := by
    rwa [show (-1 / (4 * (1 / 8 : ℝ)) : ℝ) = -2 by norm_num] at hnot_sep_neg
  obtain ⟨I₂, γ₂, _, _, _, hγ₂0, hγ₂_sol, -, -, -, -, hblow⟩ := hfib w₂ hw₂_gt 0
  obtain ⟨T₁, hT₁_lt, hI₂_eq, hlim₂0, -⟩ := hblow hw₂_gt_star
  obtain ⟨-, T₂, γL_sub, hT₂_lt, hγLs0, hγLs_sol, -, huL_bot, hnotL_top, -⟩ :=
    erratum_lemLRS3d_blowup_finite_time_and_left_sign hv_sub01 0 hyL_sub
      (by dsimp [yL_sub]; simp; norm_num) (by dsimp [yL_sub]; simp; norm_num)
  have hcrit : ¬ ∃ γc : ℝ → EuclideanSpace ℝ (Fin 5),
      γc 0 = y₀ ∧ IsSolution5On (1 / 4) γc (Iic 0) :=
    erratum_lemLRS3d_critical_no_Q1_or_separatrix 0 hy₀
  have hsup : ¬ ∃ γp : ℝ → EuclideanSpace ℝ (Fin 5),
      γp 0 = y₀ ∧ IsSolution5On (3 / 4) γp (Iic 0) :=
    erratum_lemLRS3d_critical_supercritical_no_backward_global ⟨by norm_num, by norm_num⟩ 0 hy₀
  obtain ⟨-, T₃, γL_sup, hT₃_lt, hγLp0, hγLp_sol, -, huLp_bot, hnotLp_top, -⟩ :=
    erratum_lemLRS3d_blowup_finite_time_and_left_sign hv_sup01 0 hyL_sup
      (by dsimp [yL_sup]; simp; norm_num) (by dsimp [yL_sup]; simp; norm_num)
  exact ⟨hy₀, hyL_sub, hyL_sup,
    ⟨wstar, w₁, w₂, hw₁_gt, hw₁_lt, hw₂_gt_star,
      ⟨γ₁, hγ₁0, hI₁_univ ▸ hγ₁_sol, hlim₁0, hlim₁3, hnot_Q1⟩,
      ⟨γ_s, hγs0, hIs_univ ▸ hγs_sol, hlims0', hnot_sep_neg'⟩,
      ⟨T₁, γ₂, hT₁_lt, hγ₂0, hI₂_eq ▸ hγ₂_sol, hlim₂0⟩⟩,
    ⟨T₂, γL_sub, hT₂_lt, hγLs0, hγLs_sol, huL_bot, hnotL_top⟩,
    hcrit, hsup,
    ⟨T₃, γL_sup, hT₃_lt, hγLp0, hγLp_sol, huLp_bot, hnotLp_top⟩⟩

end BackwardErrata

end Papers.arxiv_2603_13104
