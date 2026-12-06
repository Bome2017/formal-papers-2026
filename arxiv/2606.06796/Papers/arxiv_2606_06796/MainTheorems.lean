module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_06796.Equilibria
public import Papers.arxiv_2606_06796.Model
public import Papers.arxiv_2606_06796.Touchdown

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_06796.CenterManifold
import Papers.arxiv_2606_06796.CenterManifoldNormalForm
import Papers.arxiv_2606_06796.GlobalConvergence

/-!
# Headline Global Convergence Classification Theorems (Theorems 2.2(ii)-(iii), 2.3(ii)-(iii))

This module formalizes the repaired global convergence headline theorems from Section 2 of
`arXiv:2606.06796` (`thm:IKYsh-mr1` and `thm:IKYsh-mr2`, compiled as Theorems 2.2 and 2.3 because
`\newtheorem{thm}[dfn]{Theorem}` shares the Section 2 counter with Definition 2.1; declared under
`theorem_2_1_*` and `theorem_2_2_*`) under standard Lean axioms, combining the positively
invariant wedge and sub-dynamic energy-barrier analysis from `GlobalConvergence` with the exact
center-equation equivalence `~[atTop]`, velocity decay `x'(t) = O(t⁻²)`, global time rescaling
`t(s)`, and desingularized `s`-time asymptotics from `CenterManifold`.

## Main declarations

* `theorem_2_1_ii_repaired`: linear spring (`b = 0`), critical pull-in `K = 0` under
  `4 m k ≤ c^2`, including `g/3 - x(t) ~ 4 c g / (9 k t)`, `x'(t) = O(t⁻²)`, global
  desingularized solutions `IsDesingSolution`, `t(s)/s → (2g/3)^2`, and
  `φ(t(s)) - 2g/3 ~ c / (k g s)`.
* `theorem_2_1_iii_repaired`, `theorem_2_1_iii_subdynamic`: linear spring (`b = 0`),
  sub-critical `K < 0`, under either `4 m k ≤ c^2` or the arbitrary-damping sub-dynamic
  energy barrier `(1/2) ε₀ S V^2 < (1/8) k g^3`.
* `theorem_2_2_ii_repaired`: nonlinear spring (`b ≠ 0`), critical pull-in `F(φ*) = 0` under
  `4 m (k + 3 max(0, b) (x*)^2) ≤ c^2`, including `x* - x(t) ~ c (φ*)^2 / (H(φ*) t)`,
  `x'(t) = O(t⁻²)`, global `IsDesingSolution`, `t(s)/s → (φ*)^2`, and
  `φ(t(s)) - φ* ~ c / (H(φ*) s)`.
* `theorem_2_2_iii_repaired`, `theorem_2_2_iii_subdynamic`,
  `theorem_2_2_iii_subdynamic_barrier`: nonlinear spring (`b ≠ 0`), sub-critical `F(φ*) < 0`,
  with sharp localization `0 < M < x* < 17g/27` for `b > 0` and `0 < M < x_* < g/3` for `b < 0`,
  under either the invariant-wedge damping threshold, the critical-point energy barrier
  `memsEnergy(0, 0) < memsPotential(x*)`, or the exact saddle barrier
  `memsEnergy(0, 0) < memsPotential(g - φ₁)`.

## Source correspondence

* Section 2 (Theorems 2.2(ii)-(iii) `thm:IKYsh-mr1`, Theorems 2.3(ii)-(iii) `thm:IKYsh-mr2`) and
  Section 6 (asymptotics): `theorem_2_1_ii_repaired`, `theorem_2_1_iii_repaired`,
  `theorem_2_1_iii_subdynamic`, `theorem_2_2_ii_repaired`, `theorem_2_2_iii_repaired`,
  `theorem_2_2_iii_subdynamic`, `theorem_2_2_iii_subdynamic_barrier`.

## Formalization Notes

* In `arXiv:2606.06796`, Theorems 2.2(ii)-(iii) and 2.3(ii)-(iii) omit the damping or
  sub-dynamic energy threshold needed to exclude finite-time touchdown when `K ≤ 0` (or
  `F(φ*) ≤ 0`). The repaired statements impose either `4 m (k + 3 max(0, b) x_eq^2) ≤ c^2` or
  the explicit sub-dynamic energy barrier.
* In `arXiv:2606.06796`, Theorem 2.3(iii) prints `0 < M < 10g/27` when `b > 0` and
  `F(φ*) < 0`. Because `10g/27 < φ* < 2g/3`, the sharp upper bound is `M < x* < 17g/27`.
* In Section 6.2 of `arXiv:2606.06796`, the `s`-time asymptotics carry a spurious factor `2`
  propagated from Section 3.4 `(3.25)`–`(3.28)`; the exact leading behavior is
  `φ(t(s)) - φ* ~ c / (H(φ*) s)`.
-/

namespace Papers.arxiv_2606_06796

public section

open Asymptotics Filter Set
open scoped Topology

/-- If `φStar ∈ (0, g)` is the unique root of `pullbackPolyF` on `[0, g]`, then `pullbackPolyF` is
strictly positive on `(φStar, g]` and nonnegative on `[0, g]`. -/
private lemma polyF_pos_and_nonneg_of_unique_root {b k g ε₀ S V φStar : ℝ}
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) (hmem : φStar ∈ Ioo 0 g)
    (huniq : ∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φStar) :
    (∀ φ ∈ Ioc φStar g, 0 < pullbackPolyF b k g ε₀ S V φ) ∧
      (∀ φ ∈ Icc 0 g, 0 ≤ pullbackPolyF b k g ε₀ S V φ) := by
  have hpos_ne : ∀ φ ∈ Icc 0 g, φ ≠ φStar → 0 < pullbackPolyF b k g ε₀ S V φ := by
    intro φ hφ hne
    by_contra hle; push Not at hle
    have hcont : ContinuousOn (pullbackPolyF b k g ε₀ S V) (Icc 0 g) :=
      (continuous_pullbackPolyF b k g ε₀ S V).continuousOn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : 0 < pullbackPolyF b k g ε₀ S V 0 := by rw [pullbackPolyF_zero]; positivity
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hφ.1
        (hcont.mono fun u hu ↦ ⟨hu.1, hu.2.trans hφ.2⟩) ⟨hle, h0.le⟩
      have hr_eq : r = φStar := (huniq r ⟨hr_mem.1, hr_mem.2.trans hφ.2⟩).mp hr0
      linarith [hr_mem.2]
    · have hg_pos : 0 < pullbackPolyF b k g ε₀ S V g := by rw [pullbackPolyF_self]; positivity
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hφ.2
        (hcont.mono fun u hu ↦ ⟨hφ.1.trans hu.1, hu.2⟩) ⟨hle, hg_pos.le⟩
      have hr_eq : r = φStar := (huniq r ⟨hφ.1.trans hr_mem.1, hr_mem.2⟩).mp hr0
      linarith [hr_mem.1]
  refine ⟨fun φ hφ ↦ hpos_ne φ ⟨hmem.1.le.trans hφ.1.le, hφ.2⟩ hφ.1.ne', fun φ hφ ↦ ?_⟩
  by_cases h : φ = φStar
  · rw [h, (huniq φStar ⟨hmem.1.le, hmem.2.le⟩).mpr rfl]
  · exact (hpos_ne φ hφ h).le

/-- Unified critical-regime properties (`F(φ*) = 0`): `H(φ*) > 0`, `F > 0` on `(φ*, g]`,
`F ≥ 0` on `[0, g]`, and uniqueness of `φ*` as root on `[0, g]`. -/
private lemma critical_zero_props {b k g ε₀ S V : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (criticalPhi b k g) = 0) :
    0 < pullbackPolyH b k g (criticalPhi b k g) ∧
      (∀ φ ∈ Ioc (criticalPhi b k g) g, 0 < pullbackPolyF b k g ε₀ S V φ) ∧
      (∀ φ ∈ Icc 0 g, 0 ≤ pullbackPolyF b k g ε₀ S V φ) ∧
      (∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = criticalPhi b k g) := by
  have hmem := criticalPhi_mem_Ioo (b := b) hk hg
  have huniq_H : (∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = criticalPhi b k g) ∧
      0 < pullbackPolyH b k g (criticalPhi b k g) := by
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hβ : 0 < -b := neg_pos.mpr hb
      have hF' : pullbackPolyF (-(-b)) k g ε₀ S V (softCriticalPhi (-b) k g) = 0 := by
        simpa only [criticalPhi_neg hb, neg_neg] using hF
      refine ⟨?_, ?_⟩
      · rw [criticalPhi_neg hb]
        simpa only [neg_neg] using (softEquil_unique_root hβ hk hg hε₀ hS hV hF').2
      · rw [criticalPhi_neg hb]
        simpa only [neg_neg] using pullbackPolyH_softCriticalPhi_pos hβ hk hg
    · rw [criticalPhi_zero] at hF ⊢
      refine ⟨(linearEquil_unique_root hk hg hF).2.2, ?_⟩
      rw [pullbackPolyH_def]; nlinarith
    · rw [criticalPhi_pos hb] at hF ⊢
      exact ⟨(hardEquil_unique_root hb hk hg hF).2, pullbackPolyH_hardCriticalPhi_pos hb hk hg⟩
  have hpn := polyF_pos_and_nonneg_of_unique_root hε₀ hS hV hmem huniq_H.1
  exact ⟨huniq_H.2, hpn.1, hpn.2, huniq_H.1⟩

/-- Unified two-root properties when `F(criticalPhi b k g) < 0`. -/
private lemma critical_two_roots_props {b k g ε₀ S V : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (criticalPhi b k g) < 0) :
    ∃ φ₁ φ₂ : ℝ,
      φ₁ ∈ Ioo 0 (criticalPhi b k g) ∧ φ₂ ∈ Ioo (criticalPhi b k g) g ∧
      pullbackPolyF b k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF b k g ε₀ S V φ₂ = 0 ∧
      (∀ φ ∈ Icc 0 (criticalPhi b k g), pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φ₁) ∧
      (∀ φ ∈ Icc (criticalPhi b k g) g, pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φ₂) ∧
      (∀ φ ∈ Ioo φ₁ φ₂, pullbackPolyF b k g ε₀ S V φ < 0) ∧
      (∀ φ ∈ Ioc φ₂ g, 0 < pullbackPolyF b k g ε₀ S V φ) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hβ : 0 < -b := neg_pos.mpr hb
    have hF' : pullbackPolyF (-(-b)) k g ε₀ S V (softCriticalPhi (-b) k g) < 0 := by
      simpa only [criticalPhi_neg hb, neg_neg] using hF
    obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, huniq₁, huniq₂⟩ :=
      softEquil_two_roots hβ hk hg hε₀ hS hV hF'
    have hsign := softEquil_sign_of_two_roots hβ hk hg hε₀ hS hV h1 h2 hF1 hF2
    rw [criticalPhi_neg hb]
    have hneg : -(-b) = b := neg_neg b
    exact ⟨φ₁, φ₂, h1, h2, by rwa [← hneg], by rwa [← hneg],
      by simpa only [hneg] using huniq₁, by simpa only [hneg] using huniq₂,
      by simpa only [hneg] using hsign.2.1, by simpa only [hneg] using hsign.2.2⟩
  · rw [criticalPhi_zero] at hF ⊢
    obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, huniq₁, huniq₂⟩ :=
      linearEquil_two_roots hk hg hε₀ hS hV hF
    have hsign := linearEquil_sign_of_two_roots hk h1 h2 hF1 hF2
    exact ⟨φ₁, φ₂, h1, h2, hF1, hF2, huniq₁, huniq₂, hsign.2.1, hsign.2.2⟩
  · rw [criticalPhi_pos hb] at hF ⊢
    obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, huniq₁, huniq₂⟩ :=
      hardEquil_two_roots hb hk hg hε₀ hS hV hF
    have hsign := hardEquil_sign_of_two_roots hb hk hg h1 h2 hF1 hF2
    exact ⟨φ₁, φ₂, h1, h2, hF1, hF2, huniq₁, huniq₂, hsign.2.1, hsign.2.2⟩

/-- Hard/soft critical displacement localization when `b ≠ 0`. -/
private lemma criticalX_sign_bounds {b k g : ℝ} (hb : b ≠ 0) (hk : 0 < k) (hg : 0 < g) :
    (0 < b → g / 3 < g - criticalPhi b k g ∧ g - criticalPhi b k g < 17 * g / 27) ∧
      (b < 0 → 0 < g - criticalPhi b k g ∧ g - criticalPhi b k g < g / 3) := by
  rcases lt_or_gt_of_ne hb with hbn | hbp
  · exact ⟨fun h ↦ False.elim (lt_asymm h hbn),
      fun _ ↦ by rw [criticalPhi_neg hbn]; exact softCriticalX_bounds (neg_pos.mpr hbn) hk hg⟩
  · exact ⟨fun _ ↦ by rw [criticalPhi_pos hbp]; exact hardCriticalX_bounds hbp hk hg,
      fun h ↦ False.elim (lt_asymm h hbp)⟩

/-- A sub-dynamic energy barrier `memsEnergy(0, 0) < memsPotential(g - criticalPhi)` forces
`pullbackPolyF(criticalPhi) < 0`. -/
private lemma pullbackPolyF_criticalPhi_neg_of_barrier {m k b g ε₀ S V : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hbarrier : memsEnergy m k b g ε₀ S V 0 0 <
      memsPotential k b g ε₀ S V (g - criticalPhi b k g)) :
    pullbackPolyF b k g ε₀ S V (criticalPhi b k g) < 0 := by
  by_contra hge; push Not at hge
  have hF_nn : ∀ φ ∈ Icc 0 g, 0 ≤ pullbackPolyF b k g ε₀ S V φ := by
    rcases eq_or_lt_of_le hge with heq | hpos
    · exact (critical_zero_props hk hg hε₀ hS hV heq.symm).2.2.1
    · exact fun φ hφ ↦ (pullbackPolyF_pos_of_criticalPhi_pos hk hg hε₀ hS hV hpos φ hφ).le
  have hmem := criticalPhi_mem_Ioo (b := b) hk hg
  let xStar : ℝ := g - criticalPhi b k g
  have hxStar_pos : 0 < xStar := sub_pos.mpr hmem.2
  have hanti : AntitoneOn (memsPotential k b g ε₀ S V) (Icc 0 xStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 xStar) ?_ ?_ ?_
    · exact fun x hx ↦ (hasDerivAt_memsPotential_eq_poly k b g ε₀ S V
        (by dsimp [xStar] at hx; linarith [hx.2, hmem.1])).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hasDerivAt_memsPotential_eq_poly k b g ε₀ S V (by
        rw [interior_Icc] at hx; dsimp [xStar] at hx
        linarith [hx.2, hmem.1])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxg : x ≠ g := by dsimp [xStar] at hx; linarith [hx.2, hmem.1]
      rw [(hasDerivAt_memsPotential_eq_poly k b g ε₀ S V hxg).deriv]
      have hgx_mem : g - x ∈ Icc 0 g :=
        ⟨by dsimp [xStar] at hx; linarith [hx.2, hmem.1], by linarith [hx.1]⟩
      have hpoly : 0 ≤ pullbackPolyF b k g ε₀ S V (g - x) := hF_nn _ hgx_mem
      rw [pullbackPolyF_def] at hpoly
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hle := hanti (left_mem_Icc.mpr hxStar_pos.le) (right_mem_Icc.mpr hxStar_pos.le) hxStar_pos.le
  rw [memsEnergy_def] at hbarrier
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hbarrier
  dsimp only [xStar] at hle; linarith

/-- Linear-spring (`b = 0`) critical pull-in (`K = 0`) global convergence under `4 m k ≤ c^2`:
a global solution exists, every global solution remains in `[0, g/3)`, rises strictly
monotonically to `g/3` with `x'(t) → 0`, satisfies `g/3 - x(t) ~ 4 c g / (9 k t)` and
`x'(t) = O(t⁻²)`, and induces global desingularized solutions `IsDesingSolution` with
`t(s)/s → (2g/3)^2` and `φ(t(s)) - 2g/3 ~ c / (k g s)`. -/
theorem theorem_2_1_ii_repaired {m c k g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hK : linearPullInConst m k g ε₀ S V = 0)
    (hdamp : 4 * m * k ≤ c ^ 2) :
    (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k 0 g ε₀ S V x) ∧
      ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k 0 g ε₀ S V x →
        (∀ t ≥ 0, 0 ≤ x t ∧ x t < g / 3) ∧
        (∀ t > 0, 0 < deriv x t ∧ deriv x t < (c / (2 * m)) * (g / 3 - x t)) ∧
        StrictMonoOn x (Ici 0) ∧
        Tendsto x atTop (𝓝 (g / 3)) ∧
        Tendsto (deriv x) atTop (𝓝 0) ∧
        (∃ C > 0, ∀ t > 0, 0 < g / 3 - x t ∧ g / 3 - x t ≤ C * t⁻¹) ∧
        (fun t ↦ x t - g / 3) =O[atTop] (fun t ↦ t⁻¹) ∧
        ((fun t ↦ g / 3 - x t) ~[atTop] fun t ↦ 4 * c * g / (9 * k * t)) ∧
        ((deriv x) =O[atTop] fun t ↦ (t ^ 2)⁻¹) ∧
        ∃ t : ℝ → ℝ,
          t 0 = 0 ∧ StrictMonoOn t (Ici 0) ∧ Tendsto t atTop atTop ∧
          (∀ S_len > 0, IsDesingSolution m c k 0 g ε₀ S V S_len
            (fun s ↦ g - x (t s)) (fun s ↦ -derivWithin x (Ici 0) (t s))) ∧
          Tendsto (fun s ↦ t s / s) atTop (𝓝 ((2 * g / 3) ^ 2)) ∧
          ((fun s ↦ g - x (t s) - 2 * g / 3) ~[atTop] fun s ↦ c / (k * g * s)) := by
  have hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0 := by
    rw [pullbackPolyF_two_thirds_eq_mul_linearPullInConst hm.ne', hK, mul_zero]
  have hmem : 2 * g / 3 ∈ Ioo 0 g := ⟨by linarith, by linarith⟩
  have hG : pullbackPolyG 0 k g (2 * g / 3) = 0 := by rw [pullbackPolyG_two_thirds]; ring
  obtain ⟨hH, hF_pos, _, _⟩ :=
    critical_zero_props (b := 0) hk hg hε₀ hS hV (by simpa [criticalPhi_zero] using hF)
  rw [criticalPhi_zero] at hH hF_pos
  have hdamp' : 4 * m * (k + 3 * max 0 (0 : ℝ) * (g - 2 * g / 3) ^ 2) ≤ c ^ 2 := by
    simpa using hdamp
  obtain ⟨hex, hall⟩ := global_convergence_of_wedge hm hc hg hε₀ hS hV hmem hF hF_pos hdamp'
  refine ⟨hex, fun x hx ↦ ?_⟩
  obtain ⟨hIci, hIoi, hmono, hx_lim, hv_lim⟩ := hall x hx
  obtain ⟨hC, hO⟩ := asymptotic_inv_of_wedge hm hc hg hε₀ hS hV hmem hF hG hH hF_pos hdamp' hx
  rw [linearCriticalX_eq] at hIci hIoi hx_lim hC hO
  have hx_le : ∀ᶠ t in atTop, x t ≤ g / 3 :=
    eventually_ge_atTop 0 |>.mono fun t ht ↦ (hIci t ht).2.1.le
  have hv_nn : ∀ᶠ t in atTop, 0 ≤ deriv x t :=
    eventually_gt_atTop 0 |>.mono fun t ht ↦ (hIoi t ht).1.le
  have hwedge : ∀ᶠ t in atTop, deriv x t ≤ (1 / 2 : ℝ) * (c / m) * (g / 3 - x t) :=
    eventually_gt_atTop 0 |>.mono fun t ht ↦ by
      linarith [(hIoi t ht).2,
        show (1 / 2 : ℝ) * (c / m) * (g / 3 - x t) = (c / (2 * m)) * (g / 3 - x t) by ring]
  obtain ⟨heqv, hdv⟩ := linear_crit_isEquivalent hm hc hk hg hε₀ hS hV hF hx hx_le hv_nn
    hx_lim (by norm_num) hwedge
  have hx_lim' : Tendsto x atTop (𝓝 (g - 2 * g / 3)) := by
    simpa only [linearCriticalX_eq] using hx_lim
  obtain ⟨t, ht0, ht_mono, ht_lim, _, hdes, ht_div⟩ :=
    exists_global_desingSolution_of_tendsto_crit hm hc.le hg hε₀ hS hV hmem hx hx_lim'
  have hx_eqv' : (fun τ ↦ g - 2 * g / 3 - x τ) ~[atTop]
      fun τ ↦ c * (2 * g / 3) ^ 2 / (pullbackPolyH 0 k g (2 * g / 3) * τ) := by
    refine (heqv.congr_left ?_).congr_right ?_
    · filter_upwards with τ; rw [linearCriticalX_eq]
    · filter_upwards with τ; rw [pullbackPolyH_linear_crit]; field_simp [hg.ne']; ring
  have hdes_eqv := isEquivalent_desing_crit_of_tendsto (by linarith : (2 * g / 3) ≠ 0)
    (by simpa [pullbackPolyH_linear_crit] using hH.ne') hc.ne' ht_lim ht_div hx_eqv'
  have hdes_eqv' : (fun s ↦ g - x (t s) - 2 * g / 3) ~[atTop] fun s ↦ c / (k * g * s) :=
    (hdes_eqv.congr_left (Eventually.of_forall fun s ↦ by ring)).congr_right
      (Eventually.of_forall fun s ↦ by rw [pullbackPolyH_linear_crit])
  exact ⟨fun t ht ↦ ⟨(hIci t ht).1, (hIci t ht).2.1⟩, hIoi, hmono, hx_lim, hv_lim, hC, hO,
    heqv, hdv, t, ht0, ht_mono, ht_lim, hdes, ht_div, hdes_eqv'⟩

/-- Linear-spring (`b = 0`) sub-critical (`K < 0`) global convergence under `4 m k ≤ c^2`: two
equilibria satisfy `0 < φ₁ < 2g/3 < φ₂ < g` and every global solution converges monotonically to
`g - φ₂ ∈ (0, g/3)`. -/
theorem theorem_2_1_iii_repaired {m c k g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hK : linearPullInConst m k g ε₀ S V < 0)
    (hdamp : 4 * m * k ≤ c ^ 2) :
    ∃ φ₁ φ₂ : ℝ,
      φ₁ ∈ Ioo 0 (2 * g / 3) ∧ φ₂ ∈ Ioo (2 * g / 3) g ∧
      pullbackPolyF 0 k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF 0 k g ε₀ S V φ₂ = 0 ∧
      0 < g - φ₂ ∧ g - φ₂ < g / 3 ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k 0 g ε₀ S V x) ∧
      ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k 0 g ε₀ S V x →
        (∀ t ≥ 0, 0 ≤ x t ∧ x t < g - φ₂) ∧
        (∀ t > 0, 0 < deriv x t ∧ deriv x t < (c / (2 * m)) * ((g - φ₂) - x t)) ∧
        StrictMonoOn x (Ici 0) ∧
        Tendsto x atTop (𝓝 (g - φ₂)) ∧
        Tendsto (deriv x) atTop (𝓝 0) := by
  have hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) < 0 := by
    rw [pullbackPolyF_two_thirds_eq_mul_linearPullInConst hm.ne']
    exact mul_neg_of_pos_of_neg hm hK
  obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, _, _⟩ := linearEquil_two_roots hk hg hε₀ hS hV hF
  have hsign := linearEquil_sign_of_two_roots hk h1 h2 hF1 hF2
  have hmem₂ : φ₂ ∈ Ioo 0 g := ⟨by linarith [h2.1], h2.2⟩
  have hdamp' : 4 * m * (k + 3 * max 0 (0 : ℝ) * (g - φ₂) ^ 2) ≤ c ^ 2 := by
    simpa using hdamp
  obtain ⟨hex, hall⟩ :=
    global_convergence_of_wedge hm hc hg hε₀ hS hV hmem₂ hF2 hsign.2.2 hdamp'
  obtain ⟨hlo, hhi⟩ := linearStableX_bounds h2
  refine ⟨φ₁, φ₂, h1, h2, hF1, hF2, hlo, hhi, hex, fun x hx ↦ ?_⟩
  obtain ⟨hIci, hIoi, hmono, hx_lim, hv_lim⟩ := hall x hx
  exact ⟨fun t ht ↦ ⟨(hIci t ht).1, (hIci t ht).2.1⟩, hIoi, hmono, hx_lim, hv_lim⟩

/-- Sub-dynamic linear-spring (`b = 0`) global convergence for arbitrary damping `c > 0`: whenever
`(1/2) ε₀ S V^2 < (1/8) k g^3`, we have `K < 0`, `x(t) < g/2` for all `t ≥ 0`, and global
convergence `x(t) → g - φ₂ ∈ (0, g/3)`, `x'(t) → 0`. -/
theorem theorem_2_1_iii_subdynamic {m c k g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hsub : (1 / 2) * ε₀ * S * V ^ 2 < (1 / 8) * k * g ^ 3) :
    linearPullInConst m k g ε₀ S V < 0 ∧
      ∃ φ₁ φ₂ : ℝ,
        φ₁ ∈ Ioo 0 (2 * g / 3) ∧ φ₂ ∈ Ioo (2 * g / 3) g ∧
        pullbackPolyF 0 k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF 0 k g ε₀ S V φ₂ = 0 ∧
        0 < g - φ₂ ∧ g - φ₂ < g / 3 ∧
        (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k 0 g ε₀ S V x) ∧
        ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k 0 g ε₀ S V x →
          (∀ t ≥ 0, 0 ≤ x t ∧ x t < g / 2) ∧
          Tendsto (deriv x) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ pullbackPolyF 0 k g ε₀ S V (g - x t)) atTop (𝓝 0) ∧
          Tendsto x atTop (𝓝 (g - φ₂)) := by
  have hF_half : pullbackPolyF 0 k g ε₀ S V (g / 2) < 0 := by rw [pullbackPolyF_def]; linarith
  have hF23 : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) < 0 := by
    rw [pullbackPolyF_two_thirds_linear]; nlinarith [pow_pos hg 3]
  have hK : linearPullInConst m k g ε₀ S V < 0 := by
    have hmul : m * linearPullInConst m k g ε₀ S V < 0 := by
      rwa [← pullbackPolyF_two_thirds_eq_mul_linearPullInConst hm.ne']
    exact ((mul_neg_iff.mp hmul).resolve_right fun h ↦ by linarith [h.1]).2
  obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, _, huniq⟩ := linearEquil_two_roots hk hg hε₀ hS hV hF23
  have hxbar : g / 2 ∈ Ioo 0 g := ⟨by linarith, by linarith⟩
  have hbarrier : memsEnergy m k 0 g ε₀ S V 0 0 < memsPotential k 0 g ε₀ S V (g / 2) := by
    have hdiff : memsPotential k 0 g ε₀ S V (g / 2) - memsEnergy m k 0 g ε₀ S V 0 0 =
        ((1 / 8) * k * g ^ 3 - (1 / 2) * ε₀ * S * V ^ 2) / g := by
      rw [memsEnergy_def, memsPotential_def, memsPotential_def]
      field_simp [hg.ne']; ring
    linarith [div_pos (sub_pos.mpr hsub) hg]
  have hφ₂_uniq : ∀ φ ∈ Icc (g - g / 2) g, pullbackPolyF 0 k g ε₀ S V φ = 0 ↔ φ = φ₂ := by
    intro φ hφ
    by_cases hle : φ ≤ 2 * g / 3
    · have hanti : AntitoneOn (pullbackPolyF 0 k g ε₀ S V) (Icc 0 (2 * g / 3)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 * g / 3))
          (continuous_pullbackPolyF 0 k g ε₀ S V).continuousOn
          (fun u _ ↦ (hasDerivAt_pullbackPolyF 0 k g ε₀ S V u).differentiableAt
            |>.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Icc] at hu
            rw [(hasDerivAt_pullbackPolyF 0 k g ε₀ S V u).deriv, pullbackPolyG_def]
            exact mul_nonpos_of_nonneg_of_nonpos hu.1.le (by nlinarith [hu.2])
      have hF_le : pullbackPolyF 0 k g ε₀ S V φ ≤ pullbackPolyF 0 k g ε₀ S V (g / 2) :=
        hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hφ.1], hle⟩ (by linarith [hφ.1])
      have hne : pullbackPolyF 0 k g ε₀ S V φ ≠ 0 := by linarith
      exact ⟨fun h ↦ absurd h hne, fun heq ↦ by subst heq; linarith [h2.1]⟩
    · exact huniq φ ⟨by linarith, hφ.2⟩
  obtain ⟨hex, hall⟩ :=
    global_convergence_of_subdynamic_energy hm hc hg hε₀ hS hV hxbar hbarrier hφ₂_uniq
  obtain ⟨hlo, hhi⟩ := linearStableX_bounds h2
  exact ⟨hK, φ₁, φ₂, h1, h2, hF1, hF2, hlo, hhi, hex, hall⟩

/-- Nonlinear-spring (`b ≠ 0`) critical pull-in (`F(φ*) = 0`) global convergence under
`4 m (k + 3 max(0, b) (x*)^2) ≤ c^2`: every global solution converges monotonically to
`x* = g - φ*`, satisfying `x* - x(t) ~ c (φ*)^2 / (H(φ*) t)`, `x'(t) = O(t⁻²)`, and
desingularized `s`-time decay `φ(t(s)) - φ* ~ c / (H(φ*) s)` with `t(s)/s → (φ*)^2`. -/
theorem theorem_2_2_ii_repaired {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : b ≠ 0) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (criticalPhi b k g) = 0)
    (hdamp : 4 * m * (k + 3 * max 0 b * (g - criticalPhi b k g) ^ 2) ≤ c ^ 2) :
    let φStar := criticalPhi b k g
    let xStar := g - φStar
    φStar ∈ Ioo 0 g ∧
      pullbackPolyG b k g φStar = 0 ∧
      (0 < b → g / 3 < xStar ∧ xStar < 17 * g / 27) ∧
      (b < 0 → 0 < xStar ∧ xStar < g / 3) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x →
        (∀ t ≥ 0, 0 ≤ x t ∧ x t < xStar) ∧
        (∀ t > 0, 0 < deriv x t ∧ deriv x t < (c / (2 * m)) * (xStar - x t)) ∧
        StrictMonoOn x (Ici 0) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        Tendsto (deriv x) atTop (𝓝 0) ∧
        (∃ C > 0, ∀ t > 0, 0 < xStar - x t ∧ xStar - x t ≤ C * t⁻¹) ∧
        (fun t ↦ x t - xStar) =O[atTop] (fun t ↦ t⁻¹) ∧
        ((fun t ↦ xStar - x t) ~[atTop]
          fun t ↦ c * φStar ^ 2 / (pullbackPolyH b k g φStar * t)) ∧
        ((deriv x) =O[atTop] fun t ↦ (t ^ 2)⁻¹) ∧
        ∃ t : ℝ → ℝ,
          t 0 = 0 ∧ StrictMonoOn t (Ici 0) ∧ Tendsto t atTop atTop ∧
          (∀ S_len > 0, IsDesingSolution m c k b g ε₀ S V S_len
            (fun s ↦ g - x (t s)) (fun s ↦ -derivWithin x (Ici 0) (t s))) ∧
          Tendsto (fun s ↦ t s / s) atTop (𝓝 (φStar ^ 2)) ∧
          ((fun s ↦ g - x (t s) - φStar) ~[atTop]
            fun s ↦ c / (pullbackPolyH b k g φStar * s)) := by
  intro φStar xStar
  have hmem := criticalPhi_mem_Ioo (b := b) hk hg
  have hG := pullbackPolyG_criticalPhi (b := b) hk hg
  obtain ⟨hH, hF_pos, _, huniq⟩ := critical_zero_props hk hg hε₀ hS hV hF
  obtain ⟨hex, hall⟩ := global_convergence_of_wedge hm hc hg hε₀ hS hV hmem hF hF_pos hdamp
  have hbd := criticalX_sign_bounds hb hk hg
  refine ⟨hmem, hG, hbd.1, hbd.2, hex, fun x hx ↦ ?_⟩
  obtain ⟨hIci, hIoi, hmono, hx_lim, hv_lim⟩ := hall x hx
  obtain ⟨hC, hO⟩ := asymptotic_inv_of_wedge hm hc hg hε₀ hS hV hmem hF hG hH hF_pos hdamp hx
  have hx_le : ∀ᶠ t in atTop, x t ≤ xStar :=
    eventually_ge_atTop 0 |>.mono fun t ht ↦ (hIci t ht).2.1.le
  have hv_nn : ∀ᶠ t in atTop, 0 ≤ deriv x t :=
    eventually_gt_atTop 0 |>.mono fun t ht ↦ (hIoi t ht).1.le
  have hwedge : ∀ᶠ t in atTop, deriv x t ≤ (1 / 2 : ℝ) * (c / m) * (xStar - x t) :=
    eventually_gt_atTop 0 |>.mono fun t ht ↦ by
      linarith [(hIoi t ht).2,
        show (1 / 2 : ℝ) * (c / m) * (xStar - x t) = (c / (2 * m)) * (xStar - x t) by ring]
  obtain ⟨_, _, heqv, hdv⟩ := isCenterEquationSolution_of_crit_wedge hm hc hg hε₀ hS hV
    hmem hF hG hH (fun φ hφ h0 ↦ (huniq φ hφ).mp h0) hx hx_le hv_nn hx_lim (by norm_num) hwedge
  obtain ⟨t, ht0, ht_mono, ht_lim, _, hdes, ht_div⟩ :=
    exists_global_desingSolution_of_tendsto_crit hm hc.le hg hε₀ hS hV hmem hx hx_lim
  have hdes_eqv := isEquivalent_desing_crit_of_tendsto hmem.1.ne' hH.ne' hc.ne' ht_lim ht_div heqv
  exact ⟨fun t ht ↦ ⟨(hIci t ht).1, (hIci t ht).2.1⟩, hIoi, hmono, hx_lim, hv_lim, hC, hO,
    heqv, hdv, t, ht0, ht_mono, ht_lim, hdes, ht_div, hdes_eqv⟩

/-- Nonlinear-spring (`b ≠ 0`) sub-critical (`F(φ*) < 0`) global convergence under
`4 m (k + 3 max(0, b) (x*)^2) ≤ c^2`: the global solution converges monotonically to
`M = g - φ₂`, with sharp localization `0 < M < x* < 17g/27` (for `b > 0`) and
`0 < M < x* < g/3` (for `b < 0`, where `x* = g - criticalPhi b k g`). -/
theorem theorem_2_2_iii_repaired {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : b ≠ 0) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (criticalPhi b k g) < 0)
    (hdamp : 4 * m * (k + 3 * max 0 b * (g - criticalPhi b k g) ^ 2) ≤ c ^ 2) :
    let φStar := criticalPhi b k g
    let xStar := g - φStar
    ∃ φ₁ φ₂ : ℝ,
      φ₁ ∈ Ioo 0 φStar ∧ φ₂ ∈ Ioo φStar g ∧
      pullbackPolyF b k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF b k g ε₀ S V φ₂ = 0 ∧
      0 < g - φ₂ ∧ g - φ₂ < xStar ∧
      (0 < b → g / 3 < xStar ∧ xStar < 17 * g / 27) ∧
      (b < 0 → 0 < xStar ∧ xStar < g / 3) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x →
        (∀ t ≥ 0, 0 ≤ x t ∧ x t < g - φ₂) ∧
        (∀ t > 0, 0 < deriv x t ∧ deriv x t < (c / (2 * m)) * ((g - φ₂) - x t)) ∧
        StrictMonoOn x (Ici 0) ∧
        Tendsto x atTop (𝓝 (g - φ₂)) ∧
        Tendsto (deriv x) atTop (𝓝 0) := by
  obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, _, _, _, hF_pos⟩ :=
    critical_two_roots_props hk hg hε₀ hS hV hF
  have hcrit_mem := criticalPhi_mem_Ioo (b := b) hk hg
  have hmem₂ : φ₂ ∈ Ioo 0 g := ⟨hcrit_mem.1.trans h2.1, h2.2⟩
  have hdamp₂ : 4 * m * (k + 3 * max 0 b * (g - φ₂) ^ 2) ≤ c ^ 2 := by
    have hsq : (g - φ₂) ^ 2 ≤ (g - criticalPhi b k g) ^ 2 := by nlinarith [h2.1, h2.2]
    have h1' : 3 * max 0 b * (g - φ₂) ^ 2 ≤ 3 * max 0 b * (g - criticalPhi b k g) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right h1' k) (by positivity)).trans hdamp
  obtain ⟨hex, hall⟩ := global_convergence_of_wedge hm hc hg hε₀ hS hV hmem₂ hF2 hF_pos hdamp₂
  have hbd := criticalX_sign_bounds hb hk hg
  refine ⟨φ₁, φ₂, h1, h2, hF1, hF2, by linarith [h2.2], by linarith [h2.1],
    hbd.1, hbd.2, hex, fun x hx ↦ ?_⟩
  obtain ⟨hIci, hIoi, hmono, hx_lim, hv_lim⟩ := hall x hx
  exact ⟨fun t ht ↦ ⟨(hIci t ht).1, (hIci t ht).2.1⟩, hIoi, hmono, hx_lim, hv_lim⟩

/-- Sub-dynamic nonlinear-spring (`b ≠ 0`) global convergence for arbitrary damping `c > 0`:
whenever `memsEnergy m k b g ε₀ S V 0 0 < memsPotential k b g ε₀ S V (g - criticalPhi b k g)`,
we have `F(criticalPhi b k g) < 0`, `0 ≤ x(t) < x*` for all `t ≥ 0`, and global convergence
`x(t) → g - φ₂`, `x'(t) → 0`. -/
theorem theorem_2_2_iii_subdynamic {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : b ≠ 0) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hbarrier : memsEnergy m k b g ε₀ S V 0 0 <
      memsPotential k b g ε₀ S V (g - criticalPhi b k g)) :
    let φStar := criticalPhi b k g
    let xStar := g - φStar
    pullbackPolyF b k g ε₀ S V φStar < 0 ∧
      ∃ φ₁ φ₂ : ℝ,
        φ₁ ∈ Ioo 0 φStar ∧ φ₂ ∈ Ioo φStar g ∧
        pullbackPolyF b k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF b k g ε₀ S V φ₂ = 0 ∧
        0 < g - φ₂ ∧ g - φ₂ < xStar ∧
        (0 < b → g / 3 < xStar ∧ xStar < 17 * g / 27) ∧
        (b < 0 → 0 < xStar ∧ xStar < g / 3) ∧
        (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
        ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x →
          (∀ t ≥ 0, 0 ≤ x t ∧ x t < xStar) ∧
          Tendsto (deriv x) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ pullbackPolyF b k g ε₀ S V (g - x t)) atTop (𝓝 0) ∧
          Tendsto x atTop (𝓝 (g - φ₂)) := by
  have hF := pullbackPolyF_criticalPhi_neg_of_barrier hk hg hε₀ hS hV hbarrier
  obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, _, huniq, _, _⟩ :=
    critical_two_roots_props hk hg hε₀ hS hV hF
  have hcrit_mem := criticalPhi_mem_Ioo (b := b) hk hg
  have hxbar : g - criticalPhi b k g ∈ Ioo 0 g :=
    ⟨sub_pos.mpr hcrit_mem.2, by linarith [hcrit_mem.1]⟩
  have hφ₂_uniq : ∀ φ ∈ Icc (g - (g - criticalPhi b k g)) g,
      pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φ₂ := by rw [sub_sub_cancel]; exact huniq
  obtain ⟨hex, hall⟩ :=
    global_convergence_of_subdynamic_energy hm hc hg hε₀ hS hV hxbar hbarrier hφ₂_uniq
  have hbd := criticalX_sign_bounds hb hk hg
  exact ⟨hF, φ₁, φ₂, h1, h2, hF1, hF2, by linarith [h2.2], by linarith [h2.1],
    hbd.1, hbd.2, hex, hall⟩

/-- Sharp sub-dynamic nonlinear-spring (`b ≠ 0`) global convergence under the exact saddle
potential barrier `memsEnergy m k b g ε₀ S V 0 0 < memsPotential k b g ε₀ S V (g - φ₁)` for
arbitrary positive damping `c > 0`. -/
theorem theorem_2_2_iii_subdynamic_barrier {m c k b g ε₀ S V φ₁ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : b ≠ 0) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (criticalPhi b k g) < 0)
    (hφ₁ : φ₁ ∈ Ioo 0 (criticalPhi b k g))
    (hF₁ : pullbackPolyF b k g ε₀ S V φ₁ = 0)
    (hbarrier : memsEnergy m k b g ε₀ S V 0 0 < memsPotential k b g ε₀ S V (g - φ₁)) :
    let φStar := criticalPhi b k g
    let xStar := g - φStar
    ∃ φ₂ : ℝ,
      φ₂ ∈ Ioo φStar g ∧ pullbackPolyF b k g ε₀ S V φ₂ = 0 ∧ 0 < g - φ₂ ∧ g - φ₂ < xStar ∧
      (0 < b → g / 3 < xStar ∧ xStar < 17 * g / 27) ∧
      (b < 0 → 0 < xStar ∧ xStar < g / 3) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x →
        (∀ t ≥ 0, 0 ≤ x t ∧ x t < g - φ₁) ∧ Tendsto (deriv x) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ pullbackPolyF b k g ε₀ S V (g - x t)) atTop (𝓝 0) ∧
        Tendsto x atTop (𝓝 (g - φ₂)) := by
  obtain ⟨φ₁', φ₂, h1', h2, _, hF2, huniq₁, huniq₂, hneg, _⟩ :=
    critical_two_roots_props hk hg hε₀ hS hV hF
  have hφ₁_eq : φ₁ = φ₁' :=
    (huniq₁ φ₁ ⟨hφ₁.1.le, hφ₁.2.le⟩).mp hF₁
  subst hφ₁_eq
  have hcrit_mem := criticalPhi_mem_Ioo (b := b) hk hg
  have hx₁_ne : g - φ₁ ≠ g := by linarith [h1'.1]
  have hcont : ContinuousAt (memsPotential k b g ε₀ S V) (g - φ₁) :=
    (hasDerivAt_memsPotential k b g ε₀ S V hx₁_ne).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont
    (memsPotential k b g ε₀ S V (g - φ₁) - memsEnergy m k b g ε₀ S V 0 0) (sub_pos.mpr hbarrier)
  let xStar : ℝ := g - criticalPhi b k g
  let x₁ : ℝ := g - φ₁
  let x_bar : ℝ := max ((xStar + x₁) / 2) (x₁ - δ / 2)
  have hxStar_lt : xStar < x₁ := by dsimp [xStar, x₁]; linarith [h1'.2]
  have hxbar_gt : xStar < x_bar :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hxbar_lt : x_bar < x₁ := max_lt (by linarith) (by linarith)
  have hxbar_mem : x_bar ∈ Ioo 0 g :=
    ⟨(by dsimp [xStar]; linarith [hcrit_mem.2] : 0 < xStar).trans hxbar_gt,
      hxbar_lt.trans (by dsimp [x₁]; linarith [h1'.1])⟩
  have hdist : dist x_bar x₁ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxbar_lt)]
    have hge : x₁ - δ / 2 ≤ x_bar := le_max_right _ _
    linarith
  have hbar_xbar : memsEnergy m k b g ε₀ S V 0 0 < memsPotential k b g ε₀ S V x_bar := by
    have hlt := hδ hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hlt.1]
  have hφ₂_uniq : ∀ φ ∈ Icc (g - x_bar) g, pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φ₂ := by
    intro φ hφ
    by_cases hle : criticalPhi b k g ≤ φ
    · exact huniq₂ φ ⟨hle, hφ.2⟩
    · push Not at hle
      have hmem_neg : φ ∈ Ioo φ₁ φ₂ :=
        ⟨by dsimp [x₁] at hxbar_lt; linarith [hφ.1], hle.trans h2.1⟩
      have hF_neg := hneg φ hmem_neg
      exact ⟨fun h0 ↦ absurd h0 hF_neg.ne, fun heq ↦ by subst heq; linarith [h2.1]⟩
  obtain ⟨hex, hall⟩ :=
    global_convergence_of_subdynamic_energy hm hc hg hε₀ hS hV hxbar_mem hbar_xbar hφ₂_uniq
  have hbd := criticalX_sign_bounds hb hk hg
  refine ⟨φ₂, h2, hF2, by linarith [h2.2], by linarith [h2.1], hbd.1, hbd.2, hex, fun x hx ↦ ?_⟩
  obtain ⟨hbound, hdv, hFp, hlim⟩ := hall x hx
  exact ⟨fun t ht ↦ ⟨(hbound t ht).1, (hbound t ht).2.trans hxbar_lt⟩, hdv, hFp, hlim⟩

end

end Papers.arxiv_2606_06796
