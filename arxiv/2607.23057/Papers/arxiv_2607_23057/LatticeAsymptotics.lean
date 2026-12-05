module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23057.LatticeFourier
public import Papers.arxiv_2607_23057.TorusAsymptotics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Asymptotically Sharp Hardy–Rellich Inequalities on $\mathbb{Z}^d$

Formalization of Theorem 1.1, the main theorem of Huang and Ye
(`arXiv:2607.23057v1`), together with the supporting asymptotic lower and upper bounds from
Section 4.2 and concrete non-vacuity checks on the lattice and torus test-function spaces.

## Main declarations

* `Papers.arxiv_2607_23057.latticeHardyRellichConst_lower_bound`,
  `Papers.arxiv_2607_23057.le_liminf_latticeHardyRellichConst_div_pow`: asymptotic lower bound
  $\liminf_{d \to \infty} \mathcal{C}_{m,d} / d^m \ge 2^m$ combining
  `four_pow_mul_torusHardyRellichConst_le_lattice` with Theorem 1.3.
* `Papers.arxiv_2607_23057.latticeHardyRellichConst_upper_bound`,
  `Papers.arxiv_2607_23057.limsup_latticeHardyRellichConst_div_pow_le`: asymptotic upper bound
  $\limsup_{d \to \infty} \mathcal{C}_{m,d} / d^m \le 2^m$ via the explicit test function
  $u_1(n) = \frac{(2\pi)^{d/2}}{2}(\delta_{e_1} - \delta_{-e_1})$ (`latticeSinTestFn`) and the
  torus energy asymptotics `\eqref{phi1}`.
* `tendsto_latticeHardyRellichConst_div_pow`: Theorem 1.1, showing $\lim_{d \to \infty}
  \mathcal{C}_{m,d} / d^m = 2^m$ for every
  integer $m \ge 1$.
* `Papers.arxiv_2607_23057.latticeSinTestFn_ne_zero`,
  `Papers.arxiv_2607_23057.torusSinTestFn_ne_zero`,
  `Papers.arxiv_2607_23057.eventually_pos_latticeHardyRellichConst`: intended-domain
  non-vacuity and asymptotic positivity sanity checks.

## Source correspondence

* Theorem 1.1: `Huang-Ye.tex` lines 198–202.
* Proof of Theorem 1.1 (lower and upper bounds): `Huang-Ye.tex` Section 4.2 (lines 714–737).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2607_23057

/-! ### Asymptotic Lower and Upper Bounds on $\mathcal{C}_{m,d} / d^m$ -/

section Bounds

/-- **Quantitative asymptotic lower bound on $\mathcal{C}_{m,d} / d^m$** (`Huang-Ye.tex` lines
716–719): for every integer $m \ge 1$, there exists a sequence $L : \mathbb{N} \to \mathbb{R}$
tending to $2^m$ such that $L(d) \le \mathcal{C}_{m,d} / d^m$ for all $d \ge 1$. -/
theorem latticeHardyRellichConst_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 ((2 : ℝ) ^ m)) ∧
      ∀ d : ℕ, 1 ≤ d → L d ≤ latticeHardyRellichConst m d / (d : ℝ) ^ m := by
  let L : ℕ → ℝ := fun d ↦ (4 : ℝ) ^ m * (torusHardyRellichConst d (2 * m) m m / (d : ℝ) ^ m)
  refine ⟨L, ?_, fun d hd ↦ ?_⟩
  · have htorus :=
      tendsto_torusHardyRellichConst_div_pow m (2 * m) m (by omega) (by omega)
    have hconst : (4 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℤ) - ((2 * m : ℕ) : ℤ)) = (2 : ℝ) ^ m := by
      have hz : (m : ℤ) - ((2 * m : ℕ) : ℤ) = -(m : ℤ) := by omega
      have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        calc
          (4 : ℝ) ^ m = (2 * 2 : ℝ) ^ m := by norm_num
          _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_pow 2 2 m
      rw [hz, zpow_neg, zpow_natCast, h4, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    have hmul : Tendsto (fun d : ℕ ↦ (4 : ℝ) ^ m *
        (torusHardyRellichConst d (2 * m) m m / (d : ℝ) ^ (2 * m - m)))
        atTop (𝓝 ((4 : ℝ) ^ m * (2 : ℝ) ^ ((m : ℤ) - ((2 * m : ℕ) : ℤ)))) :=
      htorus.const_mul ((4 : ℝ) ^ m)
    have h2m : 2 * m - m = m := by omega
    rw [h2m, hconst] at hmul
    exact hmul
  · have hd_pow_nn : 0 ≤ (d : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg d) m
    have hred := four_pow_mul_torusHardyRellichConst_le_lattice m d hd
    calc
      L d = ((4 : ℝ) ^ m * torusHardyRellichConst d (2 * m) m m) / (d : ℝ) ^ m := by
            dsimp only [L]
            ring
      _ ≤ latticeHardyRellichConst m d / (d : ℝ) ^ m :=
            div_le_div_of_nonneg_right hred hd_pow_nn

/-- **Quantitative asymptotic upper bound on $\mathcal{C}_{m,d} / d^m$** (`Huang-Ye.tex` lines
733–736): for every $m \in \mathbb{N}$, there exists a sequence $U : \mathbb{N} \to \mathbb{R}$
tending to $2^m$ such that $\mathcal{C}_{m,d} / d^m \le U(d)$ eventually as $d \to \infty$. -/
theorem latticeHardyRellichConst_upper_bound (m : ℕ) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 ((2 : ℝ) ^ m)) ∧
      ∀ᶠ d : ℕ in atTop, latticeHardyRellichConst m d / (d : ℝ) ^ m ≤ U d := by
  let R₁ : ℕ → ℝ := fun d ↦
    if hd : 1 ≤ d then
      (∫ x in torusCube d,
        torusHighGradNormSq (2 * m) (torusSinTestFn hd) x * (torusWeight d x) ^ m) /
        (((d : ℝ) / 2) ^ m * ((2 * Real.pi) ^ d / 2))
    else 0
  let R₂ : ℕ → ℝ := fun d ↦
    if hd : 1 ≤ d then
      (∫ x in torusCube d,
        torusHighGradNormSq m (torusSinTestFn hd) x * (torusWeight d x) ^ 0) /
        (((d : ℝ) / 2) ^ 0 * ((2 * Real.pi) ^ d / 2))
    else 0
  let U : ℕ → ℝ := fun d ↦ (2 : ℝ) ^ m * (R₁ d / R₂ d)
  have hR₁ : Tendsto R₁ atTop (𝓝 1) := torusSinTestFn_weighted_energy_ratio (2 * m) m
  have hR₂ : Tendsto R₂ atTop (𝓝 1) := torusSinTestFn_weighted_energy_ratio m 0
  refine ⟨U, ?_, ?_⟩
  · have hdiv : Tendsto (fun d ↦ R₁ d / R₂ d) atTop (𝓝 (1 / 1)) := hR₁.div hR₂ one_ne_zero
    simpa [U] using hdiv.const_mul ((2 : ℝ) ^ m)
  · have hR₂_pos_ev : ∀ᶠ d in atTop, 0 < R₂ d :=
      (tendsto_order.1 hR₂).1 0 (by norm_num)
    filter_upwards [hR₂_pos_ev, eventually_ge_atTop 1] with d hR₂_pos hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpow_m_pos : (0 : ℝ) < (d : ℝ) ^ m := pow_pos hd_pos m
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ d / 2 := by positivity
    set num := ∫ x in torusCube d,
      torusHighGradNormSq (2 * m) (torusSinTestFn hd) x * (torusWeight d x) ^ m
    set den := ∫ x in torusCube d, torusHighGradNormSq m (torusSinTestFn hd) x
    have hR₁_eq : R₁ d = num / (((d : ℝ) / 2) ^ m * ((2 * Real.pi) ^ d / 2)) := by
      dsimp only [R₁]
      simp [hd, num]
    have hR₂_eq : R₂ d = den / ((2 * Real.pi) ^ d / 2) := by
      dsimp only [R₂]
      simp [hd, den]
    have hden_pos : 0 < den := by
      have hden_eq : den = R₂ d * ((2 * Real.pi) ^ d / 2) := by
        rw [hR₂_eq, div_mul_cancel₀ _ h2pi_pos.ne']
      rw [hden_eq]
      exact mul_pos hR₂_pos h2pi_pos
    have hU_eq : U d = (4 : ℝ) ^ m * num / ((d : ℝ) ^ m * den) := by
      have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        calc
          (4 : ℝ) ^ m = (2 * 2 : ℝ) ^ m := by norm_num
          _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_pow 2 2 m
      dsimp only [U]
      rw [hR₁_eq, hR₂_eq, h4, div_pow]
      field_simp [hd_pos.ne', h2pi_pos.ne', hden_pos.ne']
    have hratio := latticeHardyRellichConst_le_torus_sin_ratio m d hd
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp ⟨0, hd⟩)) =
        torusSinTestFn hd := (torusSinTestFn_def hd).symm
    rw [hfun] at hratio
    have hratio' : latticeHardyRellichConst m d * den ≤ (4 : ℝ) ^ m * num := hratio
    rw [hU_eq, div_le_div_iff₀ hpow_m_pos (mul_pos hpow_m_pos hden_pos)]
    calc
      latticeHardyRellichConst m d * ((d : ℝ) ^ m * den)
        = (latticeHardyRellichConst m d * den) * (d : ℝ) ^ m := by ring
      _ ≤ ((4 : ℝ) ^ m * num) * (d : ℝ) ^ m := mul_le_mul_of_nonneg_right hratio' hpow_m_pos.le

/-- **`liminf` lower bound on $\mathcal{C}_{m,d} / d^m$** (`Huang-Ye.tex` line 718):
for every integer $m \ge 1$, $2^m \le \liminf_{d \to \infty} \mathcal{C}_{m,d} / d^m$. -/
theorem le_liminf_latticeHardyRellichConst_div_pow (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) ^ m ≤
      Filter.liminf (fun d : ℕ ↦ latticeHardyRellichConst m d / (d : ℝ) ^ m) atTop := by
  obtain ⟨L, hL_lim, hL_le⟩ := latticeHardyRellichConst_lower_bound m hm
  obtain ⟨U, hU_lim, hU_ge⟩ := latticeHardyRellichConst_upper_bound m
  have hU_bdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun d : ℕ ↦ latticeHardyRellichConst m d / (d : ℝ) ^ m) := by
    obtain ⟨B, hB⟩ := hU_lim.isBoundedUnder_le
    rw [Filter.eventually_map] at hB
    refine ⟨B, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB, hU_ge] with d hdB hdU
    exact hdU.trans hdB
  have hle : ∀ᶠ d in atTop, L d ≤ latticeHardyRellichConst m d / (d : ℝ) ^ m := by
    filter_upwards [eventually_ge_atTop 1] with d hd1
    exact hL_le d hd1
  calc
    (2 : ℝ) ^ m = Filter.liminf L atTop := hL_lim.liminf_eq.symm
    _ ≤ Filter.liminf (fun d : ℕ ↦ latticeHardyRellichConst m d / (d : ℝ) ^ m) atTop :=
        Filter.liminf_le_liminf hle hL_lim.isBoundedUnder_ge hU_bdd.isCobounded_flip

/-- **`limsup` upper bound on $\mathcal{C}_{m,d} / d^m$** (`Huang-Ye.tex` line 735):
for every $m \in \mathbb{N}$, $\limsup_{d \to \infty} \mathcal{C}_{m,d} / d^m \le 2^m$. -/
theorem limsup_latticeHardyRellichConst_div_pow_le (m : ℕ) :
    Filter.limsup (fun d : ℕ ↦ latticeHardyRellichConst m d / (d : ℝ) ^ m) atTop ≤
      (2 : ℝ) ^ m := by
  obtain ⟨U, hU_lim, hU_ge⟩ := latticeHardyRellichConst_upper_bound m
  have hf_bdd : atTop.IsBoundedUnder (· ≥ ·)
      (fun d : ℕ ↦ latticeHardyRellichConst m d / (d : ℝ) ^ m) := by
    refine ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun d ↦ ?_)⟩
    exact div_nonneg (latticeHardyRellichConst_nonneg _ _) (pow_nonneg (Nat.cast_nonneg d) m)
  calc
    Filter.limsup (fun d : ℕ ↦ latticeHardyRellichConst m d / (d : ℝ) ^ m) atTop
      ≤ Filter.limsup U atTop :=
        Filter.limsup_le_limsup hU_ge hf_bdd.isCobounded_flip hU_lim.isBoundedUnder_le
    _ = (2 : ℝ) ^ m := hU_lim.limsup_eq

end Bounds

/-! ### Theorem 1.1 -/

section MainTheorem

/-- **Theorem 1.1** (`\label{main}`, `Huang-Ye.tex` lines 198–202):
for every integer $m \ge 1$, the sharp $m$-th order Hardy–Rellich constant $\mathcal{C}_{m,d}$ on
$\mathbb{Z}^d$ satisfies
$$\lim_{d \to \infty} \frac{\mathcal{C}_{m,d}}{d^m} = 2^m.$$ -/
theorem tendsto_latticeHardyRellichConst_div_pow (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun d : ℕ ↦ latticeHardyRellichConst m d / (d : ℝ) ^ m)
      atTop (𝓝 ((2 : ℝ) ^ m)) := by
  obtain ⟨L, hL_lim, hL_le⟩ := latticeHardyRellichConst_lower_bound m hm
  obtain ⟨U, hU_lim, hU_ge⟩ := latticeHardyRellichConst_upper_bound m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ hU_ge
  filter_upwards [eventually_ge_atTop 1] with d hd1
  exact hL_le d hd1

end MainTheorem

/-! ### Non-Vacuity and Sanity Checks -/

section Sanity

/-- For every $d \ge 1$, `latticeSinTestFn hd` is a nonzero witness in $\mathcal{E}(\mathbb{Z}^d)$
(paired with `isVanishingOrigin_latticeSinTestFn`). -/
theorem latticeSinTestFn_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    latticeSinTestFn d hd ≠ 0 := by
  intro h
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : LatticePoint d := Pi.single i₀ 1
  have hval := DFunLike.congr_fun h e₀
  have heq : e₀ ≠ -e₀ := by
    intro heq
    have := congr_fun heq i₀
    simp [e₀] at this
  simp only [latticeSinTestFn_apply, Finsupp.coe_zero, Pi.zero_apply] at hval
  change (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) *
      ((Finsupp.single e₀ (1 : ℝ) e₀) - (Finsupp.single (-e₀) (1 : ℝ) e₀)) = 0 at hval
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne heq, sub_zero, mul_one] at hval
  have hpos : 0 < ((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact div_pos (Real.rpow_pos_of_pos h2pi _) two_pos
  exact hpos.ne' hval

/-- For every $d \ge 1$, `torusSinTestFn hd` is a nonzero witness in $\dot{C}^k(\mathbb{T}^d)$
(paired with `isZeroMeanTorusSmooth_torusSinTestFn`). -/
theorem torusSinTestFn_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    torusSinTestFn hd ≠ 0 := by
  intro h
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ Real.pi / 2)
  have hval := congr_fun h x₀
  simp [torusSinTestFn_apply, x₀] at hval

/-- For every fixed integer $m \ge 1$, the sharp lattice Hardy–Rellich constant
$\mathcal{C}_{m,d}$ is strictly positive for all sufficiently large dimensions $d$. -/
theorem eventually_pos_latticeHardyRellichConst (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ d : ℕ in atTop, 0 < latticeHardyRellichConst m d := by
  have hlim := tendsto_latticeHardyRellichConst_div_pow m hm
  have hpos_ev : ∀ᶠ d : ℕ in atTop, 0 < latticeHardyRellichConst m d / (d : ℝ) ^ m :=
    (tendsto_order.1 hlim).1 0 (by positivity)
  filter_upwards [hpos_ev, eventually_ge_atTop 1] with d hpos hd
  have hpow_pos : (0 : ℝ) < (d : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hd) m
  exact (div_pos_iff_of_pos_right hpow_pos).mp hpos

end Sanity

end Papers.arxiv_2607_23057
