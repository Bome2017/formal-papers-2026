module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.ShiftedPartitionLimit

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Global Exponential Decay Bound `(6.4)` for One-Cell Marginal Densities

Formalization of the uniform global exponential decay bound `(6.4)` (`\label{6.4}`, Section 6.1,
lines 1736–1746 and 2381–2382) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics:
A Modern Exposition* (`arXiv:2608.10612v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».posPart_sub_le_mul_exp`: pointwise shift-exponential bound
  `posPart (X - u) ≤ posPart X * exp (-u / M_X)` for `0 < M_X`, `X ≤ M_X`, and `0 ≤ u`.
* `Papers.«arxiv-2608.10612».phiNl_oneCell_repaired_exp_bound`: global `(6.4)` bound
  `phiNl_oneCell_repaired * exp (β (V_l + W_l)) ≤ M_bound` uniformly in `N` and across all
  collision-free `(x, u, ξ, v)` with `x + ε_N • ξ_j ∈ R`, for every Morrey pair potential.
* `Papers.«arxiv-2608.10612».phiNl_oneCell_exp_bound_nonneg`: global `(6.4)` bound for printed
  `phiNl_oneCell` (`(5.22)`) for repulsive Morrey pair potentials (`∀ r > 0, 0 ≤ Φ r`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6, lines 1736–1746 and
  2381–2382):
  - `(6.4)` (`\label{6.4}`): `phiNl_oneCell_repaired_exp_bound`,
    `phiNl_oneCell_exp_bound_nonneg`.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2608_10612

private lemma eps_rho_pos_eb {N : ℕ} (hN : 1 ≤ N) {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    0 < (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos)
    (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _

/-- Uniform lower bound on `W_{Nl}^{**} + W_{Nl}^*` for `D_{Nkl}` across all prescribed `x₀`. -/
theorem D_Nkl_uniform_lower_const_exp {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) :
    ∃ L_D ≥ 0, ∀ {N : ℕ} {K ε : ℝ} {R : Set Space3} (x₀ : Config3 l),
      1 ≤ N → l ≤ N → 0 ≤ K → 0 < ε →
      ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin (N - l) ↦ R))),
        -((N : ℝ) * K * L_D) ≤ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y := by
  obtain ⟨m_bd, hm0, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  obtain ⟨L, hL_nn, hL⟩ := free_plus_cross_lower_bound hΦ hm0 hm_bd
  let L_D : ℝ := L + ((l * (l - 1) : ℕ) : ℝ) * m_bd
  refine ⟨L_D, by positivity, fun {N K ε R} x₀ hN hl hK hε ↦ ?_⟩
  filter_upwards [ae_restrict_of_ae (ae_injective_config3 (N - l)),
    ae_restrict_of_ae (ae_disjoint_config3 l (N - l) x₀)] with y hy hy_disj
  have h1 := mul_le_mul_of_nonneg_left (hL hε hl x₀ y hy hy_disj) hK
  rw [W_Nl_free_def, W_Nl_cross_def]
  have hW_eq : K * ∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε) +
      2 * K * ∑ i : Fin l, ∑ j : Fin (N - l), Φ (‖x₀ i - y j‖ / ε) =
      K * ((∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)) +
        2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ (‖x₀ i - y j‖ / ε)) := by ring
  rw [hW_eq]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have htail : ((l * (l - 1) : ℕ) : ℝ) * m_bd ≤ (N : ℝ) * (((l * (l - 1) : ℕ) : ℝ) * m_bd) :=
    le_mul_of_one_le_left (by positivity) hN_ge1
  have h2 : -((N : ℝ) * K * L_D) ≤ -(K * ((N : ℝ) * L + ((l * (l - 1) : ℕ) : ℝ) * m_bd)) := by
    dsimp only [L_D]; nlinarith [mul_le_mul_of_nonneg_left htail hK]
  linarith

/-- Pointwise shift-exponential inequality for `posPart`: whenever `0 < M_X`, `X ≤ M_X`, and
`0 ≤ u`, `posPart (X - u) ≤ posPart X * exp (-u / M_X)`. Used both for `(6.4)` and for `(6.33)`. -/
theorem posPart_sub_le_mul_exp {X u M_X : ℝ} (_hM : 0 < M_X) (hX : X ≤ M_X) (hu : 0 ≤ u) :
    posPart (X - u) ≤ posPart X * Real.exp (-u / M_X) := by
  rcases le_or_gt (X - u) 0 with hle | hgt
  · rw [posPart_of_nonpos hle]
    exact mul_nonneg (posPart_nonneg X) (Real.exp_pos _).le
  · have hX_pos : 0 < X := by linarith
    rw [posPart_of_nonneg hgt.le, posPart_of_nonneg hX_pos.le]
    have hdiv_le : u / M_X ≤ u / X := div_le_div_of_nonneg_left hu hX_pos hX
    have h1 : 1 - u / X ≤ Real.exp (-(u / X)) := by
      linarith [Real.add_one_le_exp (-(u / X))]
    have h2 : Real.exp (-(u / X)) ≤ Real.exp (-u / M_X) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hdiv_le)
    calc X - u = X * (1 - u / X) := by field_simp [hX_pos.ne']
      _ ≤ X * Real.exp (-u / M_X) := mul_le_mul_of_nonneg_left (h1.trans h2) hX_pos.le

/-- Global uniform exponential decay bound `(6.4)` (`\label{6.4}`) for `phiNl_oneCell_repaired`:
under `(6.3)`, there exist `β > 0` and `M_bound ≥ 0` such that eventually for all `m`, all `x, u`,
all collision-free `ξ : Fin l → Space3`, and all `v : Fin l → Space3` with `x + ε_m • ξ j ∈ R`,
`0 ≤ phiNl_oneCell_repaired ... ∧ phiNl_oneCell_repaired ... * exp (β * (V_l + W_l)) ≤ M_bound`. -/
theorem phiNl_oneCell_repaired_exp_bound {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ B₀ C_b δ_b m_corr M_corr : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (hB₀ : 0 < B₀) (hδ_b : 0 < δ_b) (_hm_pos : 0 < m_corr)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) (ubar : Space3)
    (hg_bd : ∀ᶠ m in atTop, ∀ (x : Space3) (ξ : Fin l → Space3),
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      (∀ j : Fin l, x + εm • ξ j ∈ R) →
      ∀ b : ℝ, |b - B₀| ≤ δ_b →
        m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R x ξ b ∧
          g_Nkl (φ m) k₁ l K εm Φ R x ξ b ≤ M_corr) :
    ∃ β > 0, ∃ M_bound ≥ 0, ∀ᶠ m in atTop,
      let εm : ℝ := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      ∀ (x u : Space3) (ξ v : Fin l → Space3),
        Function.Injective ξ → (∀ j : Fin l, x + εm • ξ j ∈ R) →
        0 ≤ phiNl_oneCell_repaired (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v ∧
        phiNl_oneCell_repaired (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v *
          Real.exp (β * (kineticFluctV l ubar u v + configEnergyW l K Φ ξ)) ≤ M_bound := by
  obtain ⟨m_bd, hm_bd_nn, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  obtain ⟨L_D, hLD_nn, hW_lb_gen⟩ := D_Nkl_uniform_lower_const_exp hΦ l
  let M_X : ℝ := 1 + (2 / 3 : ℝ) * B₀ * K * L_D
  have hMX_pos : 0 < M_X := by dsimp only [M_X]; positivity
  let β : ℝ := B₀ / (2 * M_X)
  have hβ_pos : 0 < β := div_pos hB₀ (mul_pos zero_lt_two hMX_pos)
  let C_low : ℝ := K * ((l * (l - 1) : ℕ) : ℝ) * m_bd
  have hClow_nn : 0 ≤ C_low := by dsimp only [C_low]; positivity
  let k₀ : ℝ := 5 / 2
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hC_cont := C_limit_continuousOn hΦ hK hD hR_pos hφ hlim
  have hb_cont : ContinuousAt (C ρ₀) B₀ := by
    have hmem : Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∈ 𝓝 (ρ₀, B₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Ioi_mem_nhds hρ₀) (Ici_mem_nhds hB₀)
    exact ((hC_cont.continuousWithinAt
      (Set.mk_mem_prod (Set.mem_Ioi.mpr hρ₀) (Set.mem_Ici.mpr hB₀.le))).continuousAt hmem).comp
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨δ_c, hδ_c, hδ_cb⟩ := Metric.continuousAt_iff.mp hb_cont (C ρ₀ B₀ / 2) (half_pos hC_pos)
  let r₀ : ℝ := min (min δ_b (B₀ / 2)) (δ_c / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min hδ_b (half_pos hB₀)) (half_pos hδ_c)
  let a₁ : ℝ := B₀ - r₀; let d₁ : ℝ := B₀ + r₀
  have ha₁_pos : 0 < a₁ := by
    have : r₀ ≤ B₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [a₁]; linarith
  have hB₀_in : B₀ ∈ Ioo a₁ d₁ := ⟨by dsimp only [a₁]; linarith, by dsimp only [d₁]; linarith⟩
  have hKsub : ({ρ₀} : Set ℝ) ×ˢ Icc a₁ d₁ ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
    ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, ha₁_pos.le.trans hp.2.1⟩
  have hCk_unif := tendstoUniformlyOn_C_Nkl_rho_of_zero hΦ k₀ l hK hD hR_pos hφ hlim
    ({ρ₀} ×ˢ Icc a₁ d₁) hKsub (isCompact_singleton.prod isCompact_Icc)
  have hCk_unif_unit : TendstoUniformlyOn
      (fun m (q : Unit × ℝ) ↦ C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ q.2)
      (fun q ↦ C ρ₀ q.2) atTop ((Set.univ : Set Unit) ×ˢ Icc a₁ d₁) := by
    rw [Metric.tendstoUniformlyOn_iff] at hCk_unif ⊢; intro ε hε
    filter_upwards [hCk_unif ε hε] with m hm q hq using hm (ρ₀, q.2) ⟨mem_singleton ρ₀, hq.2⟩
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hconv_C : ∀ᶠ m in atTop, ∀ (u_pt : Unit), u_pt ∈ Set.univ →
      ConvexOn ℝ (Icc a₁ d₁) (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀) := by
    filter_upwards [hφ.eventually_ge_atTop 1, hn_lim.eventually_gt_atTop (k₀ + 1)]
      with m hm1 hm2 _ _
    exact (convexOn_C_Nkl_rho hΦ hm1 (by dsimp only [n] at hm2; linarith) hK hD hρ₀ hR_pos).subset
      (fun b hb ↦ Set.mem_Ici.mpr (ha₁_pos.le.trans hb.1)) (convex_Icc a₁ d₁)
  obtain ⟨δ_inc, hδ_inc, hinc_ev⟩ := convex_increment_bound_unif hconv_C hCk_unif_unit hB₀_in hCb
    zero_lt_one
  let r_eff : ℝ := min r₀ (δ_inc / 2)
  have hr_eff : 0 < r_eff := lt_min hr₀ (half_pos hδ_inc)
  have hC_lb_ev : ∀ᶠ m in atTop, ∀ b ∈ Icc a₁ d₁,
      C ρ₀ B₀ / 4 ≤ C_Nkl (φ m) k₀ l K (εm m) Φ R b := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hCk_unif (C ρ₀ B₀ / 4) (by positivity)]
      with m hm b hb
    have h1 := abs_lt.mp (by
      simpa only [Real.dist_eq, C_Nkl_rho_def, εm] using hm (ρ₀, b) ⟨mem_singleton ρ₀, hb⟩)
    have hdt : dist b B₀ < δ_c := by
      have : |b - B₀| ≤ r₀ := abs_sub_le_iff.mpr ⟨by dsimp only [d₁] at hb; linarith [hb.2],
        by dsimp only [a₁] at hb; linarith [hb.1]⟩
      rw [Real.dist_eq]
      exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_c))
    have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hδ_cb hdt)
    linarith
  have hhatK_ev : ∀ᶠ m in atTop, 0 ≤ hatK (φ m) l ∧ hatK (φ m) l ≤ 2 := by
    filter_upwards [((tendsto_hatK_one l).comp hφ).eventually
      (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1))] with m hm
    have h1 := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hm)
    exact ⟨by linarith, by linarith⟩
  let K_C : ℝ := (|C_b| + 1) * B₀ ^ 2 * C_low / (C ρ₀ B₀ / 4)
  let M_pref : ℝ := 2 * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l * max M_corr 1 *
    (C ρ₀ B₀ / 4) ^ (-(3 * (l : ℝ) / 2))
  let M_bound : ℝ := M_pref * max (Real.exp (B₀ * C_low) * Real.exp K_C) 1
  refine ⟨β, hβ_pos, M_bound, by positivity, ?_⟩
  filter_upwards [hφ.eventually_ge_atTop (max 1 l),
    hn_lim.eventually_gt_atTop (max (2 * k₁ + 1) (B₀ ^ 2 * C_low / r_eff + 1)),
    hinc_ev, hC_lb_ev, hhatK_ev, hg_bd]
    with m hml hn hinc hC_lb ⟨hhatK_nn, hhatK_le⟩ hgb
  intro _ x u ξ v hξ_inj hx_in
  have hm1 : 1 ≤ φ m := (le_max_left 1 l).trans hml
  have hm_l : l ≤ φ m := (le_max_right 1 l).trans hml
  have h2k1 : 2 * k₁ + 1 < n m := lt_of_le_of_lt (le_max_left _ _) hn
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hk1_ge_k0 : k₀ ≤ k₁ := by dsimp only [k₀, k₁]; linarith
  have hk1_pos : 0 < k₁ := by dsimp only [k₁]; positivity
  have hn_pos : 0 < n m := by linarith
  have hnk1_pos : 0 < n m - k₁ := by linarith
  have hnk0_pos : 0 < n m - k₀ := by linarith
  have hε_pos : 0 < εm m := eps_rho_pos_eb hm1 hD hρ₀ hR_pos
  let V_Nl : ℝ := oneCellV_Nl (φ m) l ubar u v
  let W_l : ℝ := configEnergyW l K Φ ξ
  let x₀ : Config3 l := fun j ↦ x + εm m • ξ j
  let s_sh : ℝ := 1 - (B₀ / n m) * W_l - (B₀ / n m) * V_Nl
  let B' : ℝ := B₀ / s_sh
  have hW_lb_ξ : -C_low ≤ W_l := by
    dsimp only [W_l]; rw [configEnergyW_def]
    have hsum : -(((l * (l - 1) : ℕ) : ℝ) * m_bd) ≤
        ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ ‖ξ j - ξ k‖ := by
      calc -(((l * (l - 1) : ℕ) : ℝ) * m_bd)
          = ∑ j : Fin l, ∑ _k ∈ Finset.univ.erase j, (-m_bd) := by
            rcases Nat.eq_zero_or_pos l with rfl | _hl_pos
            · simp
            · simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
        _ ≤ ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ ‖ξ j - ξ k‖ :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦
              hm_bd _ (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
                (Finset.mem_erase.mp hk).1 (hξ_inj h).symm))
    have h1 := mul_le_mul_of_nonneg_left hsum hK
    dsimp only [C_low]; linarith
  have hVl_nn : 0 ≤ kineticFluctV l ubar u v := by
    rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hVl_le : kineticFluctV l ubar u v ≤ V_Nl := by
    dsimp only [V_Nl]; rw [oneCellV_Nl_def, ← kineticFluctV_def]
    exact le_add_of_nonneg_right (by positivity)
  have hrep_eq : phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar x u ξ v =
      hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
        (posPart s_sh) ^ (n m - k₁) * ρ₀ ^ l *
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B' / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀) *
        gamma_Nkl (φ m) k₁ l K (εm m) Φ R x₀ B' *
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (k₀ - k₁) := by
    rw [phiNl_oneCell_repaired_def, phiNl_oneCell_def]
    dsimp only [n, k₀, k₁, V_Nl, W_l, x₀, s_sh, B']
    rw [oneCellV_Nl_def, configEnergyW_def]
  have hphi_nn : 0 ≤ phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar x u ξ v := by
    rw [hrep_eq]
    have hgam_nn : 0 ≤ gamma_Nkl (φ m) k₁ l K (εm m) Φ R x₀ B' := by
      rw [gamma_Nkl_def]
      exact div_nonneg (D_Nkl_pow_nonneg ..) (Real.rpow_nonneg (C_Nkl_nonneg ..) _)
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hhatK_nn
      (by positivity)) (Real.rpow_nonneg (posPart_nonneg _) _)) (by positivity))
      (Real.rpow_nonneg (div_nonneg (C_Nkl_nonneg ..) (C_Nkl_nonneg ..)) _)) hgam_nn)
      (Real.rpow_nonneg (C_Nkl_nonneg ..) _)
  refine ⟨hphi_nn, ?_⟩
  rcases le_or_gt s_sh 0 with hs_np | hs_pos
  · rw [hrep_eq, posPart_of_nonpos hs_np, Real.zero_rpow hnk1_pos.ne']
    simp only [mul_zero, zero_mul]; positivity
  rcases le_or_gt (W_l + V_Nl) 0 with hWV_np | hWV_pos
  · have hWV_lb : -C_low ≤ W_l + V_Nl := by linarith
    have hs_ge1 : 1 ≤ s_sh := by
      have : (B₀ / n m) * (W_l + V_Nl) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hB₀.le hn_pos.le) hWV_np
      dsimp only [s_sh]; linarith
    have hs_le : s_sh ≤ 1 + (B₀ * C_low) / n m := by
      have hmul_c : -((B₀ * C_low) / n m) ≤ (B₀ / n m) * (W_l + V_Nl) := by
        rw [div_mul_eq_mul_div, ← neg_div]
        exact div_le_div_of_nonneg_right
          (by simpa [neg_mul, mul_neg] using mul_le_mul_of_nonneg_left hWV_lb hB₀.le) hn_pos.le
      dsimp only [s_sh]; linarith
    have hB'_le_B0 : B' ≤ B₀ := div_le_self hB₀.le hs_ge1
    have hB0_sub_B' : B₀ - B' ≤ B₀ ^ 2 * C_low / n m := by
      have h1 : B₀ - B' = B₀ * (s_sh - 1) / s_sh := by
        dsimp only [B']; field_simp [hs_pos.ne']
      rw [h1]
      calc B₀ * (s_sh - 1) / s_sh ≤ B₀ * (s_sh - 1) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg hB₀.le (by linarith)) zero_lt_one hs_ge1
        _ = B₀ * (s_sh - 1) := div_one _
        _ ≤ B₀ * (B₀ * C_low / n m) := mul_le_mul_of_nonneg_left (by linarith) hB₀.le
        _ = B₀ ^ 2 * C_low / n m := by ring
    have hB'_diff_lt : |B' - B₀| < r_eff := by
      rw [abs_of_nonpos (sub_nonpos.mpr hB'_le_B0), neg_sub]
      have hgt : B₀ ^ 2 * C_low / r_eff + 1 < n m := lt_of_le_of_lt (le_max_right _ _) hn
      have hlt : B₀ ^ 2 * C_low / n m < r_eff := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : B₀ ^ 2 * C_low / r_eff < n m := by linarith
        exact ((div_lt_iff₀ hr_eff).mp h1).trans_eq (mul_comm _ _)
      exact hB0_sub_B'.trans_lt hlt
    have hB'_in_a1d1 : B' ∈ Icc a₁ d₁ := by
      have hr0_le : |B' - B₀| ≤ r₀ := hB'_diff_lt.le.trans (min_le_left _ _)
      exact ⟨by dsimp only [a₁]; linarith [(abs_le.mp hr0_le).1],
        by dsimp only [d₁]; linarith [(abs_le.mp hr0_le).2]⟩
    have hB'_δb : |B' - B₀| ≤ δ_b :=
      hB'_diff_lt.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hgam_le : gamma_Nkl (φ m) k₁ l K (εm m) Φ R x₀ B' ≤ max M_corr 1 := by
      have h1 := (hgb x ξ hx_in B' hB'_δb).2
      rw [g_Nkl_def] at h1; exact h1.trans (le_max_left _ _)
    have hCB'_lb : C ρ₀ B₀ / 4 ≤ C_Nkl (φ m) k₀ l K (εm m) Φ R B' := hC_lb B' hB'_in_a1d1
    have hCB0_lb : C ρ₀ B₀ / 4 ≤ C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ :=
      hC_lb B₀ (Ioo_subset_Icc_self hB₀_in)
    have hCB0_pos : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by linarith
    have hCB'_pow_le : (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (k₀ - k₁) ≤
        (C ρ₀ B₀ / 4) ^ (-(3 * (l : ℝ) / 2)) := by
      rw [show k₀ - k₁ = -(3 * (l : ℝ) / 2) by dsimp only [k₀, k₁]; ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hCB'_lb (neg_nonpos.mpr (by positivity))
    have hC_rat_le : (C_Nkl (φ m) k₀ l K (εm m) Φ R B' /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀) ≤ Real.exp K_C := by
      have h_inc := (hinc () (Set.mem_univ ()) (B' - B₀)
        (hB'_diff_lt.trans_le ((min_le_right _ _).trans_lt (half_lt_self hδ_inc)).le)).2
      rw [show B₀ + (B' - B₀) = B' by ring, one_mul] at h_inc
      have hdiff_C : |C_Nkl (φ m) k₀ l K (εm m) Φ R B' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀| ≤
          (|C_b| + 1) * |B' - B₀| := by
        simpa only [C_Nkl_rho_def, εm] using
          (abs_sub_le (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B')
            (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B₀ + C_b * (B' - B₀))
            (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ B₀)).trans
            (by rw [add_sub_cancel_left, abs_mul, sub_add_eq_sub_sub]; linarith)
      have hquot_le : C_Nkl (φ m) k₀ l K (εm m) Φ R B' / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ≤
          1 + K_C / n m := by
        have h1 : C_Nkl (φ m) k₀ l K (εm m) Φ R B' / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ =
            1 + (C_Nkl (φ m) k₀ l K (εm m) Φ R B' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) /
              C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by field_simp [hCB0_pos.ne']; ring
        rw [h1]; refine add_le_add_right ?_ 1
        have habs_le : |B' - B₀| ≤ B₀ ^ 2 * C_low / n m := by
          rwa [abs_of_nonpos (sub_nonpos.mpr hB'_le_B0), neg_sub]
        calc (C_Nkl (φ m) k₀ l K (εm m) Φ R B' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) /
              C_Nkl (φ m) k₀ l K (εm m) Φ R B₀
            ≤ |C_Nkl (φ m) k₀ l K (εm m) Φ R B' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀| /
                C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ :=
              div_le_div_of_nonneg_right (le_abs_self _) hCB0_pos.le
          _ ≤ ((|C_b| + 1) * |B' - B₀|) / (C ρ₀ B₀ / 4) :=
              div_le_div₀ (by positivity) hdiff_C (by positivity) hCB0_lb
          _ ≤ ((|C_b| + 1) * (B₀ ^ 2 * C_low / n m)) / (C ρ₀ B₀ / 4) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left habs_le (by positivity)) (by positivity)
          _ = K_C / n m := by dsimp only [K_C]; ring
      have h1exp : 1 + K_C / n m ≤ Real.exp (K_C / n m) := by
        linarith [Real.add_one_le_exp (K_C / n m)]
      calc (C_Nkl (φ m) k₀ l K (εm m) Φ R B' / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀)
          ≤ (Real.exp (K_C / n m)) ^ (n m - k₀) :=
            Real.rpow_le_rpow (div_nonneg (C_Nkl_nonneg ..) hCB0_pos.le)
              (hquot_le.trans h1exp) hnk0_pos.le
        _ = Real.exp ((n m - k₀) * (K_C / n m)) := by rw [← Real.exp_mul, mul_comm]
        _ ≤ Real.exp K_C := Real.exp_le_exp.mpr (by
            have hKC_nn : 0 ≤ K_C := by dsimp only [K_C]; positivity
            have : (n m - k₀) / n m ≤ 1 := (div_le_one hn_pos).mpr (by dsimp only [k₀]; linarith)
            calc (n m - k₀) * (K_C / n m) = ((n m - k₀) / n m) * K_C := by ring
              _ ≤ 1 * K_C := mul_le_mul_of_nonneg_right this hKC_nn
              _ = K_C := one_mul _)
    have hs_pow_le : (posPart s_sh) ^ (n m - k₁) ≤ Real.exp (B₀ * C_low) := by
      rw [posPart_of_nonneg hs_pos.le]
      have h1exp : s_sh ≤ Real.exp (B₀ * C_low / n m) :=
        hs_le.trans (by linarith [Real.add_one_le_exp (B₀ * C_low / n m)])
      calc s_sh ^ (n m - k₁) ≤ (Real.exp (B₀ * C_low / n m)) ^ (n m - k₁) :=
            Real.rpow_le_rpow hs_pos.le h1exp hnk1_pos.le
        _ = Real.exp ((n m - k₁) * (B₀ * C_low / n m)) := by rw [← Real.exp_mul, mul_comm]
        _ ≤ Real.exp (B₀ * C_low) := Real.exp_le_exp.mpr (by
            have : (n m - k₁) / n m ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
            calc (n m - k₁) * (B₀ * C_low / n m) = ((n m - k₁) / n m) * (B₀ * C_low) := by ring
              _ ≤ 1 * (B₀ * C_low) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = B₀ * C_low := one_mul _)
    have hexp_VW_le1 : Real.exp (β * (kineticFluctV l ubar u v + W_l)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (by linarith))
    have hgam_nn' : 0 ≤ gamma_Nkl (φ m) k₁ l K (εm m) Φ R x₀ B' := by
      rw [gamma_Nkl_def]
      exact div_nonneg (D_Nkl_pow_nonneg ..) (Real.rpow_nonneg (C_Nkl_nonneg ..) _)
    have hCB'_pow_nn : 0 ≤ (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (k₀ - k₁) :=
      Real.rpow_nonneg (C_Nkl_nonneg ..) _
    rw [hrep_eq]
    have hp1 : hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) ≤
        2 * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hhatK_le (by positivity)
    have hp2 := mul_le_mul hp1 hs_pow_le (Real.rpow_nonneg (posPart_nonneg _) _) (by positivity)
    have hp3 := mul_le_mul_of_nonneg_right hp2 (pow_nonneg hρ₀.le l)
    have hp4 := mul_le_mul hp3 hC_rat_le
      (Real.rpow_nonneg (div_nonneg (C_Nkl_nonneg ..) hCB0_pos.le) _) (by positivity)
    have hp5 := mul_le_mul hp4 hgam_le hgam_nn' (by positivity)
    have hp6 := mul_le_mul hp5 hCB'_pow_le hCB'_pow_nn (by positivity)
    have hp7 := mul_le_mul hp6 hexp_VW_le1 (Real.exp_pos _).le (by positivity)
    exact hp7.trans (by
      rw [show 2 * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * Real.exp (B₀ * C_low) * ρ₀ ^ l *
        Real.exp K_C * max M_corr 1 * (C ρ₀ B₀ / 4) ^ (-(3 * (l : ℝ) / 2)) * 1 =
        M_pref * (Real.exp (B₀ * C_low) * Real.exp K_C) by dsimp only [M_pref]; ring]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · rcases eq_or_lt_of_le (C_Nkl_nonneg (φ m) k₀ l K (εm m) Φ R B') with hCB'0 | hCB'_pos
    · rw [hrep_eq, gamma_Nkl_def, ← hCB'0, Real.zero_rpow hnk1_pos.ne', div_zero]
      simp only [mul_zero, zero_mul]; positivity
    have hCB0_lb : C ρ₀ B₀ / 4 ≤ C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ :=
      hC_lb B₀ (Ioo_subset_Icc_self hB₀_in)
    have hCB0_pos : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by linarith
    have hcancel_B' : phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar x u ξ v =
        hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l *
          ((s_sh ^ (n m - k₁) * D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B') /
            (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁)) *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁) := by
      rw [hrep_eq, posPart_of_nonneg hs_pos.le, gamma_Nkl_def,
        Real.div_rpow hCB'_pos.le hCB0_pos.le]
      have h1 : (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (n m - k₀) /
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (n m - k₁) *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (k₀ - k₁) = 1 := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hCB'_pos.le, ← Real.rpow_add hCB'_pos,
          ← Real.rpow_add hCB'_pos, show n m - k₀ + -(n m - k₁) + (k₀ - k₁) = 0 by ring,
          Real.rpow_zero]
      have h2 : (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (-(k₀ - k₁)) =
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀) := by
        rw [← Real.rpow_add hCB0_pos, show n m - k₁ + -(k₀ - k₁) = n m - k₀ by ring]
      have hne1 : (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀) ≠ 0 :=
        (Real.rpow_pos_of_pos hCB0_pos _).ne'
      have hne2 : (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) ≠ 0 :=
        (Real.rpow_pos_of_pos hCB0_pos _).ne'
      have h3 : (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁) /
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) =
          1 / (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀) := by
        rw [div_eq_div_iff hne2 hne1, one_mul, ← h2, mul_comm, mul_assoc,
          ← Real.rpow_add hCB0_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      calc _ = hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l *
            (s_sh ^ (n m - k₁) * D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B') *
            ((C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (n m - k₀) /
              (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (n m - k₁) *
              (C_Nkl (φ m) k₀ l K (εm m) Φ R B') ^ (k₀ - k₁)) *
            (1 / (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀)) := by
            dsimp only [n, k₁]; ring
        _ = _ := by rw [h1, mul_one, ← h3]; ring
    let u_sh : ℝ := (B₀ / n m) * (W_l + V_Nl)
    have hu_pos : 0 < u_sh := mul_pos (div_pos hB₀ hn_pos) hWV_pos
    have hs_eq : s_sh = 1 - u_sh := by dsimp only [s_sh, u_sh]; ring
    let S_dom : Set (Config3 (φ m - l)) := Set.pi Set.univ (fun _ : Fin (φ m - l) ↦ R)
    have h_fin_S := fact_volume_pi_lt_top (φ m - l) hR_pos
    have hcont := hasMorreyPairPotential_continuousOn hΦ
    have hW_meas := (aestronglyMeasurable_wFree K (εm m) hcont hε_pos S_dom).add
      (aestronglyMeasurable_wCross K (εm m) hcont hε_pos x₀ S_dom)
    have hW_lb := hW_lb_gen x₀ hm1 hm_l hK hε_pos (R := R)
    have hint_B' : IntegrableOn (fun y : Config3 (φ m - l) ↦
        (posPart (1 - (B' / n m) * W_Nl_free K (εm m) Φ y -
          (B' / n m) * W_Nl_cross K (εm m) Φ x₀ y)) ^ (n m - k₁)) S_dom :=
      (integrableOn_posPart_energy hW_meas hW_lb (by positivity)
        (div_nonneg (div_pos hB₀ hs_pos).le hn_pos.le) hnk1_pos.le hR_pos).congr
        (Eventually.of_forall fun y ↦ by dsimp only [B']; rw [Pi.add_apply, mul_add, sub_sub])
    have hint_B0 : IntegrableOn (fun y : Config3 (φ m - l) ↦
        (posPart (1 - (B₀ / n m) * W_Nl_free K (εm m) Φ y -
          (B₀ / n m) * W_Nl_cross K (εm m) Φ x₀ y)) ^ (n m - k₁)) S_dom :=
      (integrableOn_posPart_energy hW_meas hW_lb (by positivity)
        (div_nonneg hB₀.le hn_pos.le) hnk1_pos.le hR_pos).congr
        (Eventually.of_forall fun y ↦ by dsimp only; rw [Pi.add_apply, mul_add, sub_sub])
    have hsD_le : s_sh ^ (n m - k₁) * D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B' ≤
        D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B₀ *
          Real.exp (-(n m - k₁) * u_sh / M_X) := by
      have hae : ∀ᵐ y ∂(volume.restrict S_dom),
          s_sh ^ (n m - k₁) *
            (posPart (1 - (B' / n m) * W_Nl_free K (εm m) Φ y -
              (B' / n m) * W_Nl_cross K (εm m) Φ x₀ y)) ^ (n m - k₁) ≤
          (posPart (1 - (B₀ / n m) * W_Nl_free K (εm m) Φ y -
            (B₀ / n m) * W_Nl_cross K (εm m) Φ x₀ y)) ^ (n m - k₁) *
            Real.exp (-(n m - k₁) * u_sh / M_X) := by
        filter_upwards [hW_lb] with y hy
        let X_y : ℝ := 1 - (B₀ / n m) * W_Nl_free K (εm m) Φ y -
          (B₀ / n m) * W_Nl_cross K (εm m) Φ x₀ y
        have hXy_le : X_y ≤ M_X := by
          have h1 := mul_le_mul_of_nonneg_left hy (div_nonneg hB₀.le hn_pos.le)
          have hN_ne : ((φ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcalc : (B₀ / n m) * ((φ m : ℝ) * K * L_D) = (2 / 3 : ℝ) * B₀ * K * L_D := by
            dsimp only [n]; field_simp [hN_ne]
          dsimp only [X_y, M_X]; linarith
        have hpull : s_sh * posPart (1 - (B' / n m) * W_Nl_free K (εm m) Φ y -
            (B' / n m) * W_Nl_cross K (εm m) Φ x₀ y) = posPart (X_y - u_sh) := by
          rw [← posPart_mul_nonneg hs_pos.le]
          have h1u_ne : 1 - u_sh ≠ 0 := hs_eq ▸ hs_pos.ne'
          congr 1; dsimp only [B', X_y]; rw [hs_eq]; field_simp [h1u_ne, hn_pos.ne']; ring
        rw [← Real.mul_rpow hs_pos.le (posPart_nonneg _), hpull]
        have hle1 := posPart_sub_le_mul_exp hMX_pos hXy_le hu_pos.le
        have hrp := Real.rpow_le_rpow (posPart_nonneg _) hle1 hnk1_pos.le
        rw [Real.mul_rpow (posPart_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul] at hrp
        exact hrp.trans_eq (by congr 2; ring)
      have hint_le := (integral_mono_ae (hint_B'.const_mul _) (hint_B0.mul_const _) hae).trans_eq
        (integral_mul_const _ _)
      rw [integral_const_mul] at hint_le
      rw [D_Nkl_pow_def, D_Nkl_pow_def]
      dsimp only [n] at hint_le ⊢
      calc s_sh ^ (3 * (φ m : ℝ) / 2 - k₁) *
            (volume.real R ^ (-((φ m - l : ℕ) : ℝ)) * ∫ y in S_dom, _)
          = volume.real R ^ (-((φ m - l : ℕ) : ℝ)) *
              (s_sh ^ (3 * (φ m : ℝ) / 2 - k₁) * ∫ y in S_dom, _) := by ring
        _ ≤ volume.real R ^ (-((φ m - l : ℕ) : ℝ)) *
              ((∫ y in S_dom, _) * Real.exp (-(3 * (φ m : ℝ) / 2 - k₁) * u_sh / M_X)) :=
            mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hR_pos.le _)
        _ = _ := by ring
    have hexp_prod_le1 :
        Real.exp (-(n m - k₁) * u_sh / M_X) *
          Real.exp (β * (kineticFluctV l ubar u v + W_l)) ≤ 1 := by
      rcases lt_or_ge (kineticFluctV l ubar u v + W_l) 0 with hVW_neg | hVW_nn
      · have h1 : Real.exp (-(n m - k₁) * u_sh / M_X) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnk1_pos.le) hu_pos.le) hMX_pos.le)
        have h2 : Real.exp (β * (kineticFluctV l ubar u v + W_l)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ_pos.le hVW_neg.le)
        exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      · rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have hn_half : n m / 2 ≤ n m - k₁ := by linarith
        have hu_ge : (B₀ / n m) * (kineticFluctV l ubar u v + W_l) ≤ u_sh := by
          dsimp only [u_sh]
          exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB₀.le hn_pos.le)
        have hprod_ge : (n m / 2) * ((B₀ / n m) * (kineticFluctV l ubar u v + W_l)) ≤
            (n m - k₁) * u_sh :=
          mul_le_mul hn_half hu_ge (by positivity) hnk1_pos.le
        have hhalf_eq : (n m / 2) * ((B₀ / n m) * (kineticFluctV l ubar u v + W_l)) / M_X =
            β * (kineticFluctV l ubar u v + W_l) := by
          dsimp only [β]; field_simp [hn_pos.ne', hMX_pos.ne']
        have hdiv_ge := div_le_div_of_nonneg_right hprod_ge hMX_pos.le
        rw [hhalf_eq] at hdiv_ge
        rw [neg_mul, neg_div]
        linarith
    have hgam0_le : D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B₀ /
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) ≤ max M_corr 1 := by
      have h0 := (hgb x ξ hx_in B₀ (by simp [hδ_b.le])).2
      rw [g_Nkl_def, gamma_Nkl_def] at h0
      exact h0.trans (le_max_left _ _)
    have hCB0_pow_le : (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁) ≤
        (C ρ₀ B₀ / 4) ^ (-(3 * (l : ℝ) / 2)) := by
      rw [show k₀ - k₁ = -(3 * (l : ℝ) / 2) by dsimp only [k₀, k₁]; ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hCB0_lb (neg_nonpos.mpr (by positivity))
    rw [hcancel_B']
    have hquot_sD : (s_sh ^ (n m - k₁) * D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B') /
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) ≤
        max M_corr 1 * Real.exp (-(n m - k₁) * u_sh / M_X) := by
      calc (s_sh ^ (n m - k₁) * D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B') /
            (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁)
          ≤ (D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B₀ *
              Real.exp (-(n m - k₁) * u_sh / M_X)) /
              (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) :=
            div_le_div_of_nonneg_right hsD_le (Real.rpow_nonneg hCB0_pos.le _)
        _ = (D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B₀ /
              (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁)) *
              Real.exp (-(n m - k₁) * u_sh / M_X) := div_mul_eq_mul_div .. |>.symm
        _ ≤ max M_corr 1 * Real.exp (-(n m - k₁) * u_sh / M_X) :=
            mul_le_mul_of_nonneg_right hgam0_le (Real.exp_pos _).le
    have hq_nn : 0 ≤ (s_sh ^ (n m - k₁) * D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B') /
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le _) (D_Nkl_pow_nonneg ..))
        (Real.rpow_nonneg hCB0_pos.le _)
    have hp1 : hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l ≤
        2 * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhatK_le (by positivity))
        (pow_nonneg hρ₀.le l)
    have hp2 := mul_le_mul hp1 hquot_sD hq_nn (by positivity)
    have hp3 := mul_le_mul hp2 hCB0_pow_le (Real.rpow_nonneg hCB0_pos.le _) (by positivity)
    have hp4 := mul_le_mul_of_nonneg_right hp3
      (Real.exp_pos (β * (kineticFluctV l ubar u v + W_l))).le
    calc hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l *
          ((s_sh ^ (n m - k₁) * D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x₀ B') /
            (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₁)) *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (k₀ - k₁) *
          Real.exp (β * (kineticFluctV l ubar u v + W_l))
        ≤ 2 * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l *
            (max M_corr 1 * Real.exp (-(n m - k₁) * u_sh / M_X)) *
            (C ρ₀ B₀ / 4) ^ (-(3 * (l : ℝ) / 2)) *
            Real.exp (β * (kineticFluctV l ubar u v + W_l)) := hp4
      _ = M_pref * (Real.exp (-(n m - k₁) * u_sh / M_X) *
            Real.exp (β * (kineticFluctV l ubar u v + W_l))) := by dsimp only [M_pref]; ring
      _ ≤ M_pref * 1 :=
          mul_le_mul_of_nonneg_left hexp_prod_le1 (by dsimp only [M_pref]; positivity)
      _ ≤ M_bound :=
          mul_le_mul_of_nonneg_left (le_max_right (Real.exp (B₀ * C_low) * Real.exp K_C) 1)
            (by dsimp only [M_pref]; positivity)

/-- Global uniform exponential decay bound `(6.4)` for printed `phiNl_oneCell` (`(5.22)`) when the
pair potential is repulsive (`∀ r > 0, 0 ≤ Φ r`, so `C_{N, k₀, l}(B') ≤ 1` for all `B' ≥ 0`). -/
theorem phiNl_oneCell_exp_bound_nonneg {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hΦ_nn : ∀ r > 0, 0 ≤ Φ r) (l : ℕ)
    {K D ρ₀ B₀ C_b δ_b m_corr M_corr : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (hB₀ : 0 < B₀) (hδ_b : 0 < δ_b) (hm_pos : 0 < m_corr)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) (ubar : Space3)
    (hg_bd : ∀ᶠ m in atTop, ∀ (x : Space3) (ξ : Fin l → Space3),
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      (∀ j : Fin l, x + εm • ξ j ∈ R) →
      ∀ b : ℝ, |b - B₀| ≤ δ_b →
        m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R x ξ b ∧
          g_Nkl (φ m) k₁ l K εm Φ R x ξ b ≤ M_corr) :
    ∃ β > 0, ∃ M_bound ≥ 0, ∀ᶠ m in atTop,
      let εm : ℝ := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      ∀ (x u : Space3) (ξ v : Fin l → Space3),
        Function.Injective ξ → (∀ j : Fin l, x + εm • ξ j ∈ R) →
        0 ≤ phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v ∧
        phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v *
          Real.exp (β * (kineticFluctV l ubar u v + configEnergyW l K Φ ξ)) ≤ M_bound := by
  obtain ⟨β, hβ, M_rep, hM_rep, hev⟩ := phiNl_oneCell_repaired_exp_bound hΦ l hK hD hρ₀ hB₀
    hδ_b hm_pos hR_pos hφ hlim hC_pos hCb ubar hg_bd
  refine ⟨β, hβ, M_rep, hM_rep, ?_⟩
  let k₀ : ℝ := 5 / 2
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  filter_upwards [hev, hφ.eventually_ge_atTop 1,
    hn_lim.eventually_gt_atTop ((3 * (l : ℝ) + 5) / 2)]
    with m hm hm1 hnk
  intro εm x u ξ v hξ_inj hx_in
  have hε_pos : 0 < εm := eps_rho_pos_eb hm1 hD hρ₀ hR_pos
  obtain ⟨_, hbd_rep⟩ := hm x u ξ v hξ_inj hx_in
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  let V_Nl : ℝ := oneCellV_Nl (φ m) l ubar u v
  let W_l : ℝ := configEnergyW l K Φ ξ
  let s_sh : ℝ := 1 - (B₀ / n m) * W_l - (B₀ / n m) * V_Nl
  let B' : ℝ := B₀ / s_sh
  have hnk1 : 0 < n m - k₁ := sub_pos.mpr hnk
  have hnk0 : 0 < n m - k₀ := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have : k₀ ≤ k₁ := by dsimp only [k₀, k₁]; linarith
    linarith
  have hphi_nn : 0 ≤ phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v := by
    by_cases h0 : phiNl_oneCell_repaired (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v = 0
    · rw [phiNl_oneCell_repaired_def] at h0
      dsimp only at h0
      rw [← configEnergyW_def, ← oneCellV_Nl_def] at h0
      change phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v *
        (C_Nkl (φ m) k₀ l K εm Φ R B') ^ (k₀ - k₁) = 0 at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact le_of_eq h1.symm
      · have hC0 : C_Nkl (φ m) k₀ l K εm Φ R B' = 0 := by
          by_contra hne
          have hpos : 0 < C_Nkl (φ m) k₀ l K εm Φ R B' :=
            lt_of_le_of_ne (C_Nkl_nonneg ..) (Ne.symm hne)
          exact (Real.rpow_pos_of_pos hpos _).ne' h2
        rw [phiNl_oneCell_def]; dsimp only
        rw [gamma_Nkl_def, ← configEnergyW_def, ← oneCellV_Nl_def]
        change 0 ≤ _ * (_ / (C_Nkl (φ m) k₀ l K εm Φ R B') ^ (n m - k₁))
        rw [hC0, Real.zero_rpow hnk1.ne', div_zero, mul_zero]
    · have hrep_pos : 0 < phiNl_oneCell_repaired (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v :=
        lt_of_le_of_ne (hm x u ξ v hξ_inj hx_in).1 (Ne.symm h0)
      rw [phiNl_oneCell_repaired_def] at hrep_pos; dsimp only at hrep_pos
      rw [← configEnergyW_def, ← oneCellV_Nl_def] at hrep_pos
      change 0 < phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v *
        (C_Nkl (φ m) k₀ l K εm Φ R B') ^ (k₀ - k₁) at hrep_pos
      have hCB'_nn : 0 ≤ (C_Nkl (φ m) k₀ l K εm Φ R B') ^ (k₀ - k₁) :=
        Real.rpow_nonneg (C_Nkl_nonneg ..) _
      by_contra hneg; push Not at hneg
      linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le hCB'_nn]
  refine ⟨hphi_nn, ?_⟩
  rcases le_or_gt s_sh 0 with hs_np | hs_pos
  · have hzero : phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v = 0 := by
      rw [phiNl_oneCell_def]; dsimp only
      rw [← configEnergyW_def, ← oneCellV_Nl_def]
      change hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
        (posPart s_sh) ^ (n m - k₁) * ρ₀ ^ l * _ * _ = 0
      rw [posPart_of_nonpos hs_np, Real.zero_rpow hnk1.ne']
      ring
    rw [hzero, zero_mul]; exact hM_rep
  rcases eq_or_lt_of_le (C_Nkl_nonneg (φ m) k₀ l K εm Φ R B') with hCB'0 | hCB'_pos
  · have hzero : phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v = 0 := by
      rw [phiNl_oneCell_def]; dsimp only; rw [gamma_Nkl_def, ← configEnergyW_def, ← oneCellV_Nl_def]
      change _ * (_ / (C_Nkl (φ m) k₀ l K εm Φ R B') ^ (n m - k₁)) = 0
      rw [← hCB'0, Real.zero_rpow hnk1.ne', div_zero, mul_zero]
    rw [hzero, zero_mul]; exact hM_rep
  have hCB'_le1 : C_Nkl (φ m) k₀ l K εm Φ R B' ≤ 1 := by
    let S_dom : Set (Config3 (φ m - l)) := Set.pi Set.univ (fun _ : Fin (φ m - l) ↦ R)
    have h_fin_S := fact_volume_pi_lt_top (φ m - l) hR_pos
    have hB'_pos : 0 < B' := div_pos hB₀ hs_pos
    have hn_pos : 0 < n m := by dsimp only [k₀] at hnk0; linarith
    have hae1 : ∀ᵐ y ∂(volume.restrict S_dom),
        (posPart (1 - (B' / n m) * W_Nl_free K εm Φ y)) ^ (n m - k₀) ≤ 1 := by
      filter_upwards [ae_restrict_of_ae (ae_injective_config3 (φ m - l))] with y hy
      have hW_nn : 0 ≤ W_Nl_free K εm Φ y := by
        rw [W_Nl_free_def]
        exact mul_nonneg hK (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
          hΦ_nn _ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
            (Finset.mem_erase.mp hj).1 (hy h).symm)) hε_pos))
      have hle1 : posPart (1 - (B' / n m) * W_Nl_free K εm Φ y) ≤ 1 := by
        rw [posPart_def]
        exact max_le (sub_le_self 1 (mul_nonneg (div_nonneg hB'_pos.le hn_pos.le) hW_nn))
          zero_le_one
      exact (Real.rpow_le_rpow (posPart_nonneg _) hle1 hnk0.le).trans_eq (Real.one_rpow _)
    have hW_meas := aestronglyMeasurable_wFree K εm (hasMorreyPairPotential_continuousOn hΦ)
      hε_pos S_dom
    obtain ⟨L, _, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
    have hW_lb : ∀ᵐ y ∂(volume.restrict S_dom), -(K * ((φ m - l : ℕ) : ℝ) * L) ≤
        W_Nl_free K εm Φ y := by
      filter_upwards [ae_restrict_of_ae (ae_injective_config3 (φ m - l))] with y hy
      rw [W_Nl_free_def]
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (hL hε_pos _ y hy) hK)
    have hint := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
      (div_nonneg hB'_pos.le hn_pos.le) hnk0.le hR_pos
    have hpow_le1 : C_Nkl_pow (φ m) k₀ l K εm Φ R B' ≤ 1 := by
      have h1 := (integral_mono_ae hint (integrable_const 1) hae1).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_one])
      rw [C_Nkl_pow_def]
      calc volume.real R ^ (-((φ m - l : ℕ) : ℝ)) * ∫ y in S_dom, _
          ≤ volume.real R ^ (-((φ m - l : ℕ) : ℝ)) * volume.real S_dom :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR_pos.le _)
        _ = 1 := by
            rw [volume_real_pi_config3, ← Real.rpow_natCast, ← Real.rpow_add hR_pos,
              neg_add_cancel, Real.rpow_zero]
    rw [C_Nkl_def]
    exact (Real.rpow_le_rpow (C_Nkl_pow_nonneg ..) hpow_le1 (inv_nonneg.mpr hnk0.le)).trans_eq
      (Real.one_rpow _)
  have hge1 : 1 ≤ (C_Nkl (φ m) k₀ l K εm Φ R B') ^ (k₀ - k₁) := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hk_le : k₀ - k₁ ≤ 0 := by dsimp only [k₀, k₁]; linarith
    exact (Real.one_rpow (k₀ - k₁)).symm.trans_le
      (Real.rpow_le_rpow_of_nonpos hCB'_pos hCB'_le1 hk_le)
  have hle_rep : phiNl_oneCell (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v ≤
      phiNl_oneCell_repaired (φ m) l K εm Φ R ρ₀ B₀ ubar x u ξ v := by
    rw [phiNl_oneCell_repaired_def]; dsimp only
    rw [← configEnergyW_def, ← oneCellV_Nl_def]
    exact le_mul_of_one_le_right hphi_nn hge1
  exact (mul_le_mul_of_nonneg_right hle_rep (Real.exp_pos _).le).trans hbd_rep

end Papers.arxiv_2608_10612
