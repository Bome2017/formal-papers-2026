module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Papers.arxiv_2609_13030.PruferPhase

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Interior Relative Extrema of Weighted Jacobi–Radau Functions

Formalizes the critical-point and strict local-maximum characterization in Lemma 3.2
(`\ref{lem:phase-range}`, `\eqref{eq:critical-phase}`) of K. Castillo and P.-C. Hang,
*Equal-Phase Monotonicity for Weighted Jacobi--Radau Functions and Jacobi Lebesgue Constants*
(`arXiv:2609.13030`).

## Main declarations and source correspondence

All declarations live in `namespace Papers.arxiv_2609_13030`:

* Interior relative extrema (`\ref{lem:phase-range}`, `\eqref{eq:critical-phase}`):
  `radauExtremum`, `radauExtremum_def`, `radauExtremum_mem_Ioo`, `radauExtremum_strictAnti`,
  `deriv_jacobiRadau_radauExtremum`, `deriv_jacobiRadau_eq_zero_iff`,
  `radauExtremum_eq_jacobiZero`, `abs_jacobiRadau_radauExtremum`,
  `isStrictLocalMax_abs_jacobiRadau_radauExtremum`, `isLocalMax_abs_jacobiRadau_radauExtremum`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Filter Finset Polynomial Real Set
open scoped Nat Topology

section RadauExtrema

private lemma hasDerivAt_radauAngular_at' (β : ℝ) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (radauAngular β m) (deriv (radauAngular β m) θ) θ :=
  ((contDiffOn_radauAngular β m _ hθ).contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt
    (by simp) |>.hasDerivAt

private lemma hasDerivAt_deriv_radauAngular_at' (β : ℝ) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (deriv (radauAngular β m)) (iteratedDeriv 2 (radauAngular β m) θ) θ := by
  have hd := (contDiffOn_radauAngular β m).deriv_of_isOpen isOpen_Ioo (m := ⊤) (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hd _ hθ).contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by simp) |>.hasDerivAt

/-- Interior relative extremum `ξ_{k,m}^{(β)} = cos(Θ_m(kπ))` of `Q_m^{(β)}` (`1 ≤ k ≤ m - 1`). -/
@[expose] def radauExtremum (β : ℝ) (m k : ℕ) : ℝ :=
  Real.cos (pruferPhaseInv β m ((k : ℝ) * Real.pi))

/-- Definitional expansion of `radauExtremum`. -/
theorem radauExtremum_def (β : ℝ) (m k : ℕ) :
    radauExtremum β m k = Real.cos (pruferPhaseInv β m ((k : ℝ) * Real.pi)) :=
  rfl

private lemma pruferPhaseInv_mul_pi_mem_Ioo {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (k : ℝ) * Real.pi ∈ Set.Ioo 0 (pruferTerminalPhase m) ∧
      pruferPhaseInv β m ((k : ℝ) * Real.pi) ∈ Set.Ioo 0 Real.pi := by
  have hm : 1 ≤ m := by omega
  have hs_lt : (k : ℝ) * Real.pi < pruferTerminalPhase m := by
    rw [pruferTerminalPhase_def]
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
    nlinarith [Real.pi_pos]
  have hs_Ioo : (k : ℝ) * Real.pi ∈ Set.Ioo 0 (pruferTerminalPhase m) :=
    ⟨mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos, hs_lt⟩
  obtain ⟨hmem, heq⟩ := pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs_Ioo)
  exact ⟨hs_Ioo,
    lt_of_le_of_ne hmem.1 fun h0 ↦ by rw [← h0, pruferPhase_zero] at heq; linarith [hs_Ioo.1],
    lt_of_le_of_ne hmem.2 fun hpi ↦ by rw [hpi, pruferPhase_pi] at heq; linarith [hs_Ioo.2]⟩

/-- Membership `radauExtremum β m k ∈ (-1, 1)` for `-1 / 3 ≤ β` and `1 ≤ k ≤ m - 1`. -/
theorem radauExtremum_mem_Ioo {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m - 1) :
    radauExtremum β m k ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨_, hθ⟩ := pruferPhaseInv_mul_pi_mem_Ioo hβ hk1 hkm
  rw [radauExtremum_def]
  exact ⟨by simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2,
    by simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1⟩

/-- Strict anti-monotonicity `ξ_{k₂,m}^{(β)} < ξ_{k₁,m}^{(β)}` for `1 ≤ k₁ < k₂ ≤ m - 1`. -/
theorem radauExtremum_strictAnti {β : ℝ} (hβ : -1 / 3 ≤ β) {m k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁)
    (hk12 : k₁ < k₂) (hk2m : k₂ ≤ m - 1) :
    radauExtremum β m k₂ < radauExtremum β m k₁ := by
  obtain ⟨hs₁, hθ₁⟩ := pruferPhaseInv_mul_pi_mem_Ioo hβ hk1 (le_trans hk12.le hk2m)
  obtain ⟨hs₂, hθ₂⟩ := pruferPhaseInv_mul_pi_mem_Ioo hβ (by omega) hk2m
  exact Real.strictAntiOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩
    (strictMonoOn_pruferPhaseInv hβ (by omega) (Set.Ioo_subset_Icc_self hs₁)
      (Set.Ioo_subset_Icc_self hs₂)
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk12) Real.pi_pos))

/-- Critical-point property `(Q_m^{(β)})'(ξ_{k,m}^{(β)}) = 0` for `1 ≤ k ≤ m - 1`. -/
theorem deriv_jacobiRadau_radauExtremum {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m - 1) :
    deriv (jacobiRadau β m) (radauExtremum β m k) = 0 := by
  obtain ⟨hs_Ioo, hθ_Ioo⟩ := pruferPhaseInv_mul_pi_mem_Ioo hβ hk1 hkm
  set θ₀ := pruferPhaseInv β m ((k : ℝ) * Real.pi)
  have hd := (hasDerivAt_radauAngular β m ⟨by linarith [hθ_Ioo.1, Real.pi_pos], hθ_Ioo.2⟩).deriv
  rw [deriv_radauAngular_eq_neg_mul_sin (by linarith) (by omega) ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩,
    (pruferPhase_pruferPhaseInv hβ (by omega) (Set.Ioo_subset_Icc_self hs_Ioo)).2,
    Real.sin_nat_mul_pi, mul_zero] at hd
  exact (mul_eq_zero.mp (by linarith : deriv (jacobiRadau β m) (Real.cos θ₀) * Real.sin θ₀ = 0))
    |>.resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2).ne'

/-- Complete characterization of interior critical points of `Q_m^{(β)}` on `(-1, 1)`
(`\ref{lem:phase-range}`, `\eqref{eq:critical-phase}`): for `-1 / 3 ≤ β`, `1 ≤ m`, and
`x ∈ (-1, 1)`, `(Q_m^{(β)})'(x) = 0` if and only if `x = ξ_{k,m}^{(β)} = cos(Θ_m(kπ))` for some
`1 ≤ k ≤ m - 1`. -/
theorem deriv_jacobiRadau_eq_zero_iff {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (jacobiRadau β m) x = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m - 1 ∧ x = radauExtremum β m k := by
  refine ⟨fun hQ' ↦ ?_, ?_⟩
  · have hβ1 : -1 < β := by linarith
    set θ := Real.arccos x
    have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
    have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
    have hY'0 : deriv (radauAngular β m) θ = 0 := by
      have hd := (hasDerivAt_radauAngular β m ⟨by linarith [hθ_Ioo.1, Real.pi_pos], hθ_Ioo.2⟩).deriv
      rw [hcosθ, hQ', neg_zero, zero_mul] at hd
      exact hd
    rw [deriv_radauAngular_eq_neg_mul_sin hβ1 hm ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩] at hY'0
    have hsin0 : Real.sin (pruferPhase β m θ) = 0 :=
      (mul_eq_zero.mp hY'0).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr (radauFreq_pos hβ1 hm).ne')
          (radauRadius_pos hβ1 hm ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩).ne')
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hϕ_pos : 0 < pruferPhase β m θ := by
      simpa [pruferPhase_zero] using
        strictMonoOn_pruferPhase_Icc hβ hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩
          hθ_Ioo.1
    have hϕ_lt : pruferPhase β m θ < pruferTerminalPhase m := by
      simpa [pruferPhase_pi] using
        strictMonoOn_pruferPhase_Icc hβ hm ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩
          hθ_Ioo.2
    rw [← hn] at hϕ_pos hϕ_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn_int_pos : 0 < n := by exact_mod_cast hn_pos
    have hn_lt_R : (n : ℝ) < (m : ℝ) - 1 / 2 := by
      rw [pruferTerminalPhase_def] at hϕ_lt; nlinarith [Real.pi_pos]
    lift n to ℕ using hn_int_pos.le with k hk
    have hk1 : 1 ≤ k := by omega
    have hkm : k ≤ m - 1 := by
      have hk_lt_m : (k : ℝ) < (m : ℝ) := by push_cast at hn_lt_R; linarith
      have hk_lt : k < m := by exact_mod_cast hk_lt_m
      omega
    refine ⟨k, hk1, hkm, ?_⟩
    have hθ_eq : θ = pruferPhaseInv β m ((k : ℝ) * Real.pi) := by
      rw [← pruferPhaseInv_pruferPhase hβ hm ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩, ← hn]
      simp
    rw [radauExtremum_def, ← hθ_eq, hcosθ]
  · rintro ⟨k, hk1, hkm, rfl⟩
    exact deriv_jacobiRadau_radauExtremum hβ hk1 hkm

/-- Right-to-left identification of `radauExtremum β m k` with the canonical Jacobi zeros
`Polynomial.jacobiZero 1 β (m - 1)` of `P_{m-1}^{(1, β)}` (`\ref{lem:phase-range}`,
`\eqref{eq:critical-phase}`): for `-1 / 3 ≤ β` and `1 ≤ k ≤ m - 1`,
`ξ_{k,m}^{(β)} = x_{m - 1 - k}^{(1, β)}`. -/
theorem radauExtremum_eq_jacobiZero {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    radauExtremum β m k = Polynomial.jacobiZero 1 β (m - 1) ⟨m - 1 - k, by omega⟩ := by
  have hm : 1 ≤ m := by omega
  have hβ1 : -1 < β := by linarith
  have hα1 : (-1 : ℝ) < 1 := by norm_num
  let f : Fin (m - 1) ↪o ℝ :=
    OrderEmbedding.ofStrictMono (fun j : Fin (m - 1) ↦ radauExtremum β m (m - 1 - j.val))
      (fun j₁ j₂ hj ↦
        radauExtremum_strictAnti hβ (by omega) (by omega) (by omega))
  let g : Fin (m - 1) ↪o ℝ :=
    OrderEmbedding.ofStrictMono (Polynomial.jacobiZero 1 β (m - 1))
      (Polynomial.strictMono_jacobiZero hα1 hβ1 (m - 1))
  have hrange : Set.range f = Set.range g := by
    ext x
    simp only [Set.mem_range, f, g, OrderEmbedding.coe_ofStrictMono]
    constructor
    · rintro ⟨j, rfl⟩
      have hξ := radauExtremum_mem_Ioo hβ (m := m) (k := m - 1 - j.val) (by omega) (by omega)
      have hQ' :=
        deriv_jacobiRadau_radauExtremum hβ (m := m) (k := m - 1 - j.val) (by omega) (by omega)
      rw [(hasDerivAt_jacobiRadau β hm hξ.1).deriv] at hQ'
      have hcoeff_ne : ((m : ℝ) + β) / 2 ^ (β + 1) * (1 + radauExtremum β m (m - 1 - j.val)) ^ β ≠
          0 := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact mul_ne_zero
          (div_ne_zero (by linarith) (Real.rpow_pos_of_pos two_pos _).ne')
          (Real.rpow_pos_of_pos (by linarith [hξ.1]) _).ne'
      have hP0 : (Polynomial.jacobiPoly ℝ 1 β (m - 1)).eval
          (radauExtremum β m (m - 1 - j.val)) = 0 :=
        (mul_eq_zero.mp hQ').resolve_left hcoeff_ne
      have hne0 : Polynomial.jacobiPoly ℝ 1 β (m - 1) ≠ 0 :=
        Polynomial.jacobiPoly_ne_zero_of_gt_neg_one hα1 β (m - 1)
      exact (Polynomial.mem_roots_jacobiPoly_iff_exists_jacobiZero hα1 hβ1).mp
        ((Polynomial.mem_roots hne0).mpr hP0)
    · rintro ⟨j, rfl⟩
      have hx_Ioo : Polynomial.jacobiZero 1 β (m - 1) j ∈ Set.Ioo (-1 : ℝ) 1 :=
        Polynomial.jacobiZero_mem_Ioo hα1 hβ1 (m - 1) j
      have hP0 : (Polynomial.jacobiPoly ℝ 1 β (m - 1)).eval
          (Polynomial.jacobiZero 1 β (m - 1) j) = 0 :=
        Polynomial.eval_jacobiZero hα1 hβ1 (m - 1) j
      have hQ' : deriv (jacobiRadau β m) (Polynomial.jacobiZero 1 β (m - 1) j) = 0 := by
        rw [(hasDerivAt_jacobiRadau β hm hx_Ioo.1).deriv, hP0, mul_zero]
      obtain ⟨r, hr1, hrm, hr_eq⟩ := (deriv_jacobiRadau_eq_zero_iff hβ hm hx_Ioo).mp hQ'
      refine ⟨⟨m - 1 - r, by omega⟩, ?_⟩
      change radauExtremum β m (m - 1 - (m - 1 - r)) = Polynomial.jacobiZero 1 β (m - 1) j
      simpa [show m - 1 - (m - 1 - r) = r by omega] using hr_eq.symm
  have hfg : f = g := by
    have hfin : (Finset.univ.image (f : Fin (m - 1) → ℝ)) =
        Finset.univ.image (g : Fin (m - 1) → ℝ) := by
      ext x; simp [← Set.mem_range, hrange]
    have hcard : (Finset.univ.image (f : Fin (m - 1) → ℝ)).card = m - 1 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
    have hf_eq : f = (Finset.univ.image (f : Fin (m - 1) → ℝ)).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique' hcard (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hg_eq : g = (Finset.univ.image (f : Fin (m - 1) → ℝ)).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique' hcard
        (fun i ↦ hfin ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact hf_eq.trans hg_eq.symm
  have hval := congrArg (fun e : Fin (m - 1) ↪o ℝ ↦ e ⟨m - 1 - k, by omega⟩) hfg
  change radauExtremum β m (m - 1 - (m - 1 - k)) =
      Polynomial.jacobiZero 1 β (m - 1) ⟨m - 1 - k, by omega⟩ at hval
  simpa [show m - 1 - (m - 1 - k) = k by omega] using hval

/-- Extremal amplitude `|Q_m^{(β)}(ξ_{k,m}^{(β)})| = r_m(Θ_m(kπ))` (`\eqref{eq:critical-phase}`). -/
theorem abs_jacobiRadau_radauExtremum {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m - 1) :
    |jacobiRadau β m (radauExtremum β m k)| =
      radauRadius β m (pruferPhaseInv β m ((k : ℝ) * Real.pi)) := by
  obtain ⟨hs_Ioo, hθ_Ioo⟩ := pruferPhaseInv_mul_pi_mem_Ioo hβ hk1 hkm
  rw [radauExtremum_def, ← radauAngular_def,
    radauAngular_eq_radauRadius_mul_cos (by linarith) (by omega) ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩,
    (pruferPhase_pruferPhaseInv hβ (by omega) (Set.Ioo_subset_Icc_self hs_Ioo)).2,
    Real.cos_nat_mul_pi, abs_mul,
    abs_of_pos (radauRadius_pos (by linarith) (by omega) ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩),
    abs_pow, abs_neg, abs_one, one_pow, mul_one]

private lemma isStrictLocalMax_of_second_deriv_neg {g dg : ℝ → ℝ} {θ₀ c : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdg : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt g (dg θ) θ)
    (hddg : HasDerivAt dg c θ₀) (hc : c < 0) (hdg0 : dg θ₀ = 0) :
    ∀ᶠ θ in 𝓝[≠] θ₀, g θ < g θ₀ := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp hddg).eventually (Iio_mem_nhds hc)))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds θ₀
    (lt_min hδ_pos (lt_min (sub_pos.mpr hθ₀.1) (sub_pos.mpr hθ₀.2)))] with θ hθ hne
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
  have h1 := min_le_left δ (min (θ₀ - -Real.pi) (Real.pi - θ₀))
  have h2 := le_trans (min_le_right δ (min (θ₀ - -Real.pi) (Real.pi - θ₀)))
    (min_le_left (θ₀ - -Real.pi) (Real.pi - θ₀))
  have h3 := le_trans (min_le_right δ (min (θ₀ - -Real.pi) (Real.pi - θ₀))) (min_le_right _ _)
  have hIoo : ∀ {a b : ℝ}, a ∈ Set.Ioo (-Real.pi) Real.pi → b ∈ Set.Ioo (-Real.pi) Real.pi →
      Set.Icc a b ⊆ Set.Ioo (-Real.pi) Real.pi := fun ha hb _ hx ↦
    ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  have hθ_Ioo : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine strictMonoOn_of_deriv_pos (f := g) (convex_Icc θ θ₀)
      (fun x hx ↦ (hdg x (hIoo hθ_Ioo hθ₀ hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    rw [interior_Icc] at hx
    have hs := hδ_ball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hθ.1, hx.1],
      by linarith [hx.2, hδ_pos]⟩) hx.2.ne
    rw [slope_def_field, hdg0, sub_zero] at hs
    rw [(hdg x (hIoo hθ_Ioo hθ₀ ⟨hx.1.le, hx.2.le⟩)).deriv]
    by_contra hle; push Not at hle
    exact absurd hs (not_lt.mpr (div_nonneg_of_nonpos hle (sub_neg.mpr hx.2).le))
  · refine strictAntiOn_of_deriv_neg (f := g) (convex_Icc θ₀ θ)
      (fun x hx ↦ (hdg x (hIoo hθ₀ hθ_Ioo hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
    rw [interior_Icc] at hx
    have hs := hδ_ball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1, hδ_pos],
      by linarith [hθ.2, hx.2]⟩) hx.1.ne'
    rw [slope_def_field, hdg0, sub_zero] at hs
    rw [(hdg x (hIoo hθ₀ hθ_Ioo ⟨hx.1.le, hx.2.le⟩)).deriv]
    by_contra hle; push Not at hle
    exact absurd hs (not_lt.mpr (div_nonneg hle (sub_pos.mpr hx.1).le))

/-- Strict local maximality of `|Q_m^{(β)}|` at `ξ_{k,m}^{(β)}` (`\ref{lem:phase-range}`):
for `-1 / 3 ≤ β` and `1 ≤ k ≤ m - 1`, `|Q_m^{(β)}(x)| < |Q_m^{(β)}(ξ_{k,m}^{(β)})|` for all
`x ≠ ξ_{k,m}^{(β)}` in a neighborhood of `ξ_{k,m}^{(β)}`. -/
theorem isStrictLocalMax_abs_jacobiRadau_radauExtremum {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    ∀ᶠ x in 𝓝[≠] (radauExtremum β m k),
      |jacobiRadau β m x| < |jacobiRadau β m (radauExtremum β m k)| := by
  have hβ1 : -1 < β := by linarith
  have hm : 1 ≤ m := by omega
  obtain ⟨hs_Ioo, hθ_Ioo⟩ := pruferPhaseInv_mul_pi_mem_Ioo hβ hk1 hkm
  set θ₀ := pruferPhaseInv β m ((k : ℝ) * Real.pi)
  have hθ₀' : θ₀ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ_Ioo.1, Real.pi_pos], hθ_Ioo.2⟩
  have hϕθ₀ : pruferPhase β m θ₀ = (k : ℝ) * Real.pi :=
    (pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs_Ioo)).2
  have hY'0 : deriv (radauAngular β m) θ₀ = 0 := by
    rw [deriv_radauAngular_eq_neg_mul_sin hβ1 hm ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩, hϕθ₀,
      Real.sin_nat_mul_pi, mul_zero]
  have hY0_ne : radauAngular β m θ₀ ≠ 0 := by
    rw [radauAngular_eq_radauRadius_mul_cos hβ1 hm ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩, hϕθ₀,
      Real.cos_nat_mul_pi]
    exact mul_ne_zero (radauRadius_pos hβ1 hm ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩).ne'
      (pow_ne_zero k (by norm_num))
  let g : ℝ → ℝ := fun θ ↦ radauAngular β m θ ^ 2
  let dg : ℝ → ℝ := fun θ ↦ 2 * radauAngular β m θ * deriv (radauAngular β m) θ
  have hddg : HasDerivAt dg (-2 * radauFreq β m ^ 2 * radauAngular β m θ₀ ^ 2) θ₀ := by
    refine (((hasDerivAt_radauAngular_at' β m hθ₀').const_mul 2).mul
      (hasDerivAt_deriv_radauAngular_at' β m hθ₀')).congr_deriv ?_
    have hode := radauAngular_ode hβ1 hm hθ_Ioo
    rw [hY'0, mul_zero, add_zero] at hode
    rw [hY'0, show iteratedDeriv 2 (radauAngular β m) θ₀ =
      -radauFreq β m ^ 2 * radauAngular β m θ₀ by linarith]; ring
  have hddg_neg : -2 * radauFreq β m ^ 2 * radauAngular β m θ₀ ^ 2 < 0 := by
    have := sq_pos_of_pos (radauFreq_pos hβ1 hm); have := sq_pos_of_ne_zero hY0_ne; nlinarith
  have hg_nhds := isStrictLocalMax_of_second_deriv_neg hθ₀' (g := g)
    (fun _ hθ ↦ ((hasDerivAt_radauAngular_at' β m hθ).fun_pow 2).congr_deriv
      (by dsimp only [dg]; ring))
    hddg hddg_neg (by simp [dg, hY'0])
  have hξ_mem := radauExtremum_mem_Ioo hβ hk1 hkm
  have harccos_ξ : Real.arccos (radauExtremum β m k) = θ₀ := by
    rw [radauExtremum_def]; exact Real.arccos_cos hθ_Ioo.1.le hθ_Ioo.2.le
  rw [eventually_nhdsWithin_iff] at hg_nhds ⊢
  filter_upwards [(by
    rw [← harccos_ξ]
    exact Real.continuous_arccos.tendsto _ :
    Tendsto Real.arccos (𝓝 (radauExtremum β m k)) (𝓝 θ₀)).eventually hg_nhds,
    Ioo_mem_nhds hξ_mem.1 hξ_mem.2] with x hx hx_Ioo hne
  have harccos_ne : Real.arccos x ≠ θ₀ := by
    intro heq
    apply hne
    calc x = Real.cos (Real.arccos x) := (Real.cos_arccos hx_Ioo.1.le hx_Ioo.2.le).symm
      _ = Real.cos θ₀ := congrArg Real.cos heq
      _ = radauExtremum β m k := (radauExtremum_def β m k).symm
  have hsq : radauAngular β m (Real.arccos x) ^ 2 < radauAngular β m θ₀ ^ 2 := hx harccos_ne
  rw [radauAngular_def, Real.cos_arccos hx_Ioo.1.le hx_Ioo.2.le, radauAngular_def] at hsq
  exact sq_lt_sq.mp hsq

/-- Local maximality of `|Q_m^{(β)}|` at `ξ_{k,m}^{(β)}` (`\ref{lem:phase-range}`). -/
theorem isLocalMax_abs_jacobiRadau_radauExtremum {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    IsLocalMax (fun x ↦ |jacobiRadau β m x|) (radauExtremum β m k) := by
  have hstrict := eventually_nhdsWithin_iff.mp
    (isStrictLocalMax_abs_jacobiRadau_radauExtremum hβ hk1 hkm)
  filter_upwards [hstrict] with x hx
  rcases eq_or_ne x (radauExtremum β m k) with rfl | hne
  · exact le_rfl
  · exact (hx hne).le

end RadauExtrema

end Papers.arxiv_2609_13030
