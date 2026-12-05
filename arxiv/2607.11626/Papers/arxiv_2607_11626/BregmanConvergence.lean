module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.Legendre1D
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bregman Divergences and Bauschke–Borwein Legendre Convergence Lemmas

Sections 2.2 and 5.1 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): 1D and decomposable policy Bregman divergences `bregman1D` and
`policyBregmanDiv`, nonnegativity, strict positivity, three-point identity, and direct proofs of
Bauschke–Borwein (1997) Proposition 3.3 and Theorems 3.8(iii) / 3.9 both in 1D and on general
finite-dimensional real inner product spaces.

## Main declarations

- `bregman1D`, `bregman1D_three_point`, `bregman1D_nonneg`, `bregman1D_pos_of_ne`,
  `bregman1D_eq_zero_iff`: 1D Bregman divergence and fundamental properties.
- `policyBregmanDiv`, `policyBregmanDiv_nonneg`, `bregman1D_le_policyBregmanDiv`: decomposable
  policy Bregman divergence $D_h(p \| q) = \sum_{a \in \mathcal{A}} d_\psi(p(a) \| q(a))$.
- `tendsto_bregman1D_zero_of_tendsto`: Bauschke–Borwein (1997) Proposition 3.3.
- `eq_of_tendsto_bregman1D_zero`, `eq_of_tendsto_bregman_zero`: Bauschke–Borwein (1997) Theorems
  3.8(iii) and 3.9 in 1D and arbitrary finite dimensions.

## Source correspondence

- `main.tex`:
  - Section 2.2 (lines 455–466): `bregman1D`, `policyBregmanDiv`, three-point identity.
  - `\label{lem:thm-3.8-iii-3.9-of-bauschke}` (lines 1693–1702): `eq_of_tendsto_bregman1D_zero`,
    `eq_of_tendsto_bregman_zero`.
  - `\label{lem:pro-3.3-of-baischke}` (lines 1704–1712): `tendsto_bregman1D_zero_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2607_11626

/-! ### 1D and Decomposable Bregman Divergences and Bauschke–Borwein Lemmas -/

section BregmanDivergence

private lemma pmf_toReal_le_one {A : Type*} (p : PMF A) (a : A) :
    (p a).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p a)

private lemma convexOn_tangent_le {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {x y : ℝ} (hx : ψ x ≠ ⊤) (hy : y ∈ interior {z : ℝ | ψ z ≠ ⊤}) :
    deriv (fun z ↦ (ψ z).toReal) y * (x - y) ≤ (ψ x).toReal - (ψ y).toReal := by
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  have hy_dom : ψ y ≠ ⊤ := interior_subset hy
  have hd : HasDerivAt g (deriv g y) y := (hψ.differentiableAt_toReal hy).hasDerivAt
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl := (hψ.convexOn_toReal_dom.slope_le_of_hasDerivAt hx hy_dom hxy hd)
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hxy)).mp hsl
    change g y - g x ≤ deriv g y * (y - x) at hmul
    change deriv g y * (x - y) ≤ g x - g y
    linarith
  · simp
  · have hsl := (hψ.convexOn_toReal_dom.le_slope_of_hasDerivAt hy_dom hx hyx hd)
    rw [slope_def_field] at hsl
    have hmul := (le_div_iff₀ (sub_pos.mpr hyx)).mp hsl
    change deriv g y * (x - y) ≤ g x - g y at hmul
    exact hmul

/-- One-dimensional Bregman divergence
$d_\psi(x \| y) = \psi(x) - \psi(y) - \psi'(y)(x - y)$ on real representatives. -/
def bregman1D (ψ : ℝ → EReal) (x y : ℝ) : ℝ :=
  (ψ x).toReal - (ψ y).toReal - deriv (fun z ↦ (ψ z).toReal) y * (x - y)

lemma bregman1D_def (ψ : ℝ → EReal) (x y : ℝ) :
    bregman1D ψ x y = (ψ x).toReal - (ψ y).toReal - deriv (fun z ↦ (ψ z).toReal) y * (x - y) :=
  rfl

@[simp] theorem bregman1D_self (ψ : ℝ → EReal) (x : ℝ) : bregman1D ψ x x = 0 := by
  simp [bregman1D]

/-- Three-point identity in 1D:
$d_\psi(y \| z) + d_\psi(x \| y) - d_\psi(x \| z) = (\psi'(z) - \psi'(y))(x - y)$. -/
theorem bregman1D_three_point (ψ : ℝ → EReal) (x y z : ℝ) :
    bregman1D ψ y z + bregman1D ψ x y - bregman1D ψ x z =
      (deriv (fun t ↦ (ψ t).toReal) z - deriv (fun t ↦ (ψ t).toReal) y) * (x - y) := by
  simp only [bregman1D_def]; ring

/-- Nonnegativity of $d_\psi(x \| y)$ for $x \in \mathrm{dom}\,\psi$ and
$y \in \mathrm{int}(\mathrm{dom}\,\psi)$. -/
theorem bregman1D_nonneg {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) {x y : ℝ}
    (hx : ψ x ≠ ⊤) (hy : y ∈ interior {z : ℝ | ψ z ≠ ⊤}) :
    0 ≤ bregman1D ψ x y := by
  rw [bregman1D_def]
  linarith [convexOn_tangent_le hψ hx hy]

/-- Strict positivity $d_\psi(x \| y) > 0$ for distinct $x \in \mathrm{dom}\,\psi$ and
$y \in \mathrm{int}(\mathrm{dom}\,\psi)$. -/
theorem bregman1D_pos_of_ne {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) {x y : ℝ}
    (hx : ψ x ≠ ⊤) (hy : y ∈ interior {z : ℝ | ψ z ≠ ⊤}) (hxy : x ≠ y) :
    0 < bregman1D ψ x y := by
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  have hy_dom : ψ y ≠ ⊤ := interior_subset hy
  have hstrict : g ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) < (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g y := by
    simpa only [smul_eq_mul] using hψ.strictConvexOn_dom.2 hx hy_dom hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  set m : ℝ := (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y
  have hm_dom : ψ m ≠ ⊤ := hψ.convex_dom hx hy_dom (by norm_num) (by norm_num) (by norm_num)
  have hm_le := convexOn_tangent_le hψ hm_dom hy
  have hm_eq : deriv g y * (m - y) = (1 / 2 : ℝ) * (deriv g y * (x - y)) := by
    dsimp only [m]; ring
  rw [hm_eq] at hm_le
  rw [bregman1D_def]
  change 0 < g x - g y - deriv g y * (x - y)
  linarith [hm_le, hstrict]

theorem bregman1D_eq_zero_iff {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) {x y : ℝ}
    (hx : ψ x ≠ ⊤) (hy : y ∈ interior {z : ℝ | ψ z ≠ ⊤}) :
    bregman1D ψ x y = 0 ↔ x = y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, bregman1D_self]⟩
  by_contra hne
  exact (bregman1D_pos_of_ne hψ hx hy hne).ne' heq

/-- Decomposable policy Bregman divergence on a single state:
$D_h(p \| q) = \sum_{a \in \mathcal{A}} d_\psi(p(a) \| q(a))$. -/
def policyBregmanDiv {A : Type*} [Fintype A] (ψ : ℝ → EReal) (p q : PMF A) : ℝ :=
  ∑ a : A, bregman1D ψ (p a).toReal (q a).toReal

lemma policyBregmanDiv_def {A : Type*} [Fintype A] (ψ : ℝ → EReal) (p q : PMF A) :
    policyBregmanDiv ψ p q = ∑ a : A, bregman1D ψ (p a).toReal (q a).toReal := rfl

@[simp] theorem policyBregmanDiv_self {A : Type*} [Fintype A] (ψ : ℝ → EReal) (p : PMF A) :
    policyBregmanDiv ψ p p = 0 := by
  simp [policyBregmanDiv]

theorem policyBregmanDiv_nonneg {A : Type*} [Fintype A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (p q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    0 ≤ policyBregmanDiv ψ p q :=
  Finset.sum_nonneg fun a _ ↦ bregman1D_nonneg hψ
    (hψ.Icc_subset_dom ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one p a⟩) (hq a)

theorem bregman1D_le_policyBregmanDiv {A : Type*} [Fintype A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) (p q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) (a : A) :
    bregman1D ψ (p a).toReal (q a).toReal ≤ policyBregmanDiv ψ p q :=
  Finset.single_le_sum (fun b _ ↦ bregman1D_nonneg hψ
    (hψ.Icc_subset_dom ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one p b⟩) (hq b))
    (Finset.mem_univ a)

/-- For $u_n \in \mathrm{int}(\mathrm{dom}\,\psi)$ converging to $y \in \mathrm{dom}\,\psi$,
$d_\psi(y \| u_n) \to 0$. -/
theorem tendsto_bregman1D_zero_of_tendsto {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {y : ℝ} (hy : ψ y ≠ ⊤) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hlim : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n ↦ bregman1D ψ y (u n)) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  let g' : ℝ → ℝ := deriv g
  by_cases hy_int : y ∈ interior {x : ℝ | ψ x ≠ ⊤}
  · have hg_cont : ContinuousAt g y :=
      (hψ.differentiableAt_toReal hy_int).continuousAt
    have hg'_cont : ContinuousAt g' y :=
      (hψ.continuousOn_deriv_interior y hy_int).continuousAt (isOpen_interior.mem_nhds hy_int)
    have h1 : Tendsto (fun n ↦ g y - g (u n)) atTop (𝓝 (g y - g y)) :=
      tendsto_const_nhds.sub (hg_cont.tendsto.comp hlim)
    have h2 : Tendsto (fun n ↦ g' (u n) * (y - u n)) atTop (𝓝 (g' y * (y - y))) :=
      (hg'_cont.tendsto.comp hlim).mul (tendsto_const_nhds.sub hlim)
    simpa only [sub_self, mul_zero, bregman1D_def] using h1.sub h2
  · have hy_fr : y ∈ frontier {x : ℝ | ψ x ≠ ⊤} := ⟨subset_closure hy, hy_int⟩
    obtain ⟨x₀, hx₀⟩ := hψ.nonempty_interior_dom
    have hx₀_ne : x₀ ≠ y := fun h ↦ hy_int (h ▸ hx₀)
    have hx₀_dom : ψ x₀ ≠ ⊤ := interior_subset hx₀
    have hab : min x₀ y < max x₀ y := min_lt_max.mpr hx₀_ne
    have hsub : Set.Icc (min x₀ y) (max x₀ y) ⊆ {x : ℝ | ψ x ≠ ⊤} := fun z hz ↦
      hψ.convex_dom.ordConnected.out (min_rec' (fun t ↦ ψ t ≠ ⊤) hx₀_dom hy)
        (max_rec' (fun t ↦ ψ t ≠ ⊤) hx₀_dom hy) hz
    have hcont_Icc : ContinuousOn g (Set.Icc (min x₀ y) (max x₀ y)) :=
      hψ.continuousOn_toReal_Icc_of_subset hab hsub
    have hu_ev : ∀ᶠ n in atTop, u n ∈ Set.Icc (min x₀ y) (max x₀ y) := by
      rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
      · have hev : ∀ᶠ n in atTop, u n ∈ Set.Ioo x₀ (y + 1) :=
          hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
        refine hev.mono fun n hn ↦ ?_
        have hle_y : u n < y := by
          by_contra hge
          exact hy_int (hψ.Ioo_subset_interior_of_mem_dom hx₀_dom (interior_subset (hu n))
            ⟨by linarith [hn.1], lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hy_int (heq ▸ hu n)⟩)
        simp only [min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨hn.1.le, hle_y.le⟩
      · have hev : ∀ᶠ n in atTop, u n ∈ Set.Ioo (y - 1) x₀ :=
          hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
        refine hev.mono fun n hn ↦ ?_
        have hy_lt : y < u n := by
          by_contra hle
          exact hy_int (hψ.Ioo_subset_interior_of_mem_dom (interior_subset (hu n)) hx₀_dom
            ⟨lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ hy_int (heq.symm ▸ hu n), by linarith [hn.2]⟩)
        simp only [min_eq_right hgt.le, max_eq_left hgt.le]
        exact ⟨hy_lt.le, hn.2.le⟩
    have hg_lim : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g y)) := by
      have hcw : ContinuousWithinAt g (Set.Icc (min x₀ y) (max x₀ y)) y :=
        hcont_Icc y ⟨min_le_right _ _, le_max_right _ _⟩
      exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hlim hu_ev)
    have hupper_ev : ∀ᶠ n in atTop, bregman1D ψ y (u n) ≤ g y - g (u n) := by
      have habs := hψ.tendsto_abs_deriv_frontier y hy_fr u hu hlim
      have hbd := habs.eventually_gt_atTop |g' x₀|
      have hnear : ∀ᶠ n in atTop, min x₀ y < u n ∧ u n < max x₀ y := by
        rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
        · simp only [min_eq_left hlt.le, max_eq_right hlt.le]
          refine (hlim.eventually (Ioi_mem_nhds hlt)).mono fun n hn ↦ ⟨hn, ?_⟩
          by_contra hge
          exact hy_int (hψ.Ioo_subset_interior_of_mem_dom hx₀_dom (interior_subset (hu n))
            ⟨hlt, lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hy_int (heq ▸ hu n)⟩)
        · simp only [min_eq_right hgt.le, max_eq_left hgt.le]
          refine (hlim.eventually (Iio_mem_nhds hgt)).mono fun n hn ↦ ⟨?_, hn⟩
          by_contra hle
          exact hy_int (hψ.Ioo_subset_interior_of_mem_dom (interior_subset (hu n)) hx₀_dom
            ⟨lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ hy_int (heq.symm ▸ hu n), hgt⟩)
      refine (hbd.and hnear).mono fun n ⟨habs_n, hmin_n, hmax_n⟩ ↦ ?_
      rw [bregman1D_def]
      change g y - g (u n) - g' (u n) * (y - u n) ≤ g y - g (u n)
      have hprod : 0 ≤ g' (u n) * (y - u n) := by
        rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
        · simp only [min_eq_left hlt.le, max_eq_right hlt.le] at hmin_n hmax_n
          have hg'_le := deriv_le_deriv_of_mem_interior hψ hx₀ (hu n) hmin_n.le
          have hg'_pos : 0 ≤ g' (u n) := by
            by_contra hneg
            have hneg' : g' (u n) < 0 := not_le.mp hneg
            rw [abs_of_neg hneg'] at habs_n
            linarith [neg_le_abs (g' x₀)]
          exact mul_nonneg hg'_pos (sub_nonneg.mpr hmax_n.le)
        · simp only [min_eq_right hgt.le, max_eq_left hgt.le] at hmin_n hmax_n
          have hg'_ge := deriv_le_deriv_of_mem_interior hψ (hu n) hx₀ hmax_n.le
          have hg'_neg : g' (u n) ≤ 0 := by
            by_contra hpos
            have hpos' : 0 < g' (u n) := not_le.mp hpos
            rw [abs_of_pos hpos'] at habs_n
            linarith [le_abs_self (g' x₀)]
          exact mul_nonneg_of_nonpos_of_nonpos hg'_neg (sub_nonpos.mpr hmin_n.le)
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [sub_self] using (tendsto_const_nhds (x := g y)).sub hg_lim)
      (Eventually.of_forall fun n ↦ bregman1D_nonneg hψ hy (hu n)) hupper_ev

/-- Sequential limit-equality criterion in 1D: if $u_n \to x \in \mathrm{dom}\,\psi$,
$v_n \in \mathrm{int}(\mathrm{dom}\,\psi)$ with $v_n \to y \in \mathrm{dom}\,\psi$,
$\{x, y\} \cap \mathrm{int}(\mathrm{dom}\,\psi) \neq \varnothing$, and $d_\psi(u_n \| v_n) \to 0$,
then $d_\psi(x \| y) = 0$ and $x = y$. -/
theorem eq_of_tendsto_bregman1D_zero {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {u v : ℕ → ℝ} {x y : ℝ}
    (hu_dom : ∀ n, ψ (u n) ≠ ⊤) (hu_lim : Tendsto u atTop (𝓝 x)) (hx_dom : ψ x ≠ ⊤)
    (hv_int : ∀ n, v n ∈ interior {z : ℝ | ψ z ≠ ⊤}) (hv_lim : Tendsto v atTop (𝓝 y))
    (hy_dom : ψ y ≠ ⊤) (hxy_int : x ∈ interior {z : ℝ | ψ z ≠ ⊤} ∨ y ∈ interior {z : ℝ | ψ z ≠ ⊤})
    (hbreg : Tendsto (fun n ↦ bregman1D ψ (u n) (v n)) atTop (𝓝 0)) :
    bregman1D ψ x y = 0 ∧ x = y := by
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  let g' : ℝ → ℝ := deriv g
  by_cases hy_int : y ∈ interior {z : ℝ | ψ z ≠ ⊤}
  · have hnonneg : 0 ≤ bregman1D ψ x y := bregman1D_nonneg hψ hx_dom hy_int
    have hle_zero : bregman1D ψ x y ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hlsc := hψ.inGamma0.lowerSemicontinuous x ((g x - ε / 2 : ℝ) : EReal) (by
        change ((g x - ε / 2 : ℝ) : EReal) < ψ x
        have hcoe : ψ x = ((g x : ℝ) : EReal) := (EReal.coe_toReal hx_dom (hψ.ne_bot x)).symm
        rw [hcoe, EReal.coe_lt_coe_iff]
        linarith)
      have h1 : ∀ᶠ n in atTop, g x - ε / 2 < g (u n) := by
        refine (hu_lim.eventually hlsc).mono fun n hn ↦ ?_
        change ((g x - ε / 2 : ℝ) : EReal) < ψ (u n) at hn
        have hcoe : ψ (u n) = ((g (u n) : ℝ) : EReal) :=
          (EReal.coe_toReal (hu_dom n) (hψ.ne_bot (u n))).symm
        rwa [hcoe, EReal.coe_lt_coe_iff] at hn
      have hg_cont : ContinuousAt g y := (hψ.differentiableAt_toReal hy_int).continuousAt
      have hg'_cont : ContinuousAt g' y :=
        (hψ.continuousOn_deriv_interior y hy_int).continuousAt (isOpen_interior.mem_nhds hy_int)
      have h2 : Tendsto (fun n ↦ g (v n) + g' (v n) * (u n - v n)) atTop
          (𝓝 (g y + g' y * (x - y))) :=
        (hg_cont.tendsto.comp hv_lim).add
          ((hg'_cont.tendsto.comp hv_lim).mul (hu_lim.sub hv_lim))
      have h3 : ∀ᶠ n in atTop, g (v n) + g' (v n) * (u n - v n) < g y + g' y * (x - y) + ε / 4 :=
        h2.eventually (Iio_mem_nhds (by linarith))
      have h4 : ∀ᶠ n in atTop, bregman1D ψ (u n) (v n) < ε / 4 :=
        hbreg.eventually (Iio_mem_nhds (by positivity))
      obtain ⟨n, hn1, hn3, hn4⟩ := (h1.and (h3.and h4)).exists
      rw [bregman1D_def] at hn4 ⊢
      change bregman1D ψ x y ≤ ε
      rw [bregman1D_def]
      change g x - g y - g' y * (x - y) ≤ ε
      have hng : g (u n) - (g (v n) + g' (v n) * (u n - v n)) < ε / 4 := by linarith
      linarith
    have heq0 : bregman1D ψ x y = 0 := le_antisymm hle_zero hnonneg
    exact ⟨heq0, (bregman1D_eq_zero_iff hψ hx_dom hy_int).mp heq0⟩
  · exfalso
    have hx_int : x ∈ interior {z : ℝ | ψ z ≠ ⊤} := hxy_int.resolve_right hy_int
    have hy_fr : y ∈ frontier {z : ℝ | ψ z ≠ ⊤} := ⟨subset_closure hy_dom, hy_int⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    let K : Set ℝ := Set.Icc (x - r / 2) (x + r / 2)
    have hK_sub : K ⊆ interior {z : ℝ | ψ z ≠ ⊤} := fun z hz ↦ by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hK_dom : K ⊆ {z : ℝ | ψ z ≠ ⊤} := hK_sub.trans interior_subset
    have hK_cont : ContinuousOn g K :=
      hψ.continuousOn_toReal_Icc_of_subset (by linarith) hK_dom
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont
    have hu_ev : ∀ᶠ n in atTop, u n ∈ Set.Icc (x - r / 4) (x + r / 4) :=
      hu_lim.eventually (Icc_mem_nhds (by linarith) (by linarith))
    have habs := hψ.tendsto_abs_deriv_frontier y hy_fr v hv_int hv_lim
    have hsteep : ∀ᶠ n in atTop, 4 * M + 2 < (r / 4) * |g' (v n)| := by
      have hdiv := habs.eventually_gt_atTop ((4 * M + 2) / (r / 4))
      refine hdiv.mono fun n hn ↦ ?_
      have h4 : 0 < r / 4 := by positivity
      exact (div_lt_iff₀' h4).mp hn
    have hb_ev : ∀ᶠ n in atTop, bregman1D ψ (u n) (v n) < 1 :=
      hbreg.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨n, hun, hsn, hbn⟩ := (hu_ev.and (hsteep.and hb_ev)).exists
    let sgn : ℝ := if 0 ≤ g' (v n) then 1 else -1
    let z : ℝ := u n + (r / 4) * sgn
    have hz_mem : z ∈ K := by
      have h1 : -1 ≤ sgn := by dsimp only [sgn]; split_ifs <;> norm_num
      have h2 : sgn ≤ 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      exact ⟨by dsimp only [z]; nlinarith [hun.1], by dsimp only [z]; nlinarith [hun.2]⟩
    have hun_K : u n ∈ K := ⟨by linarith [hun.1], by linarith [hun.2]⟩
    have hgz : g z ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz_mem)
    have hgu : -M ≤ g (u n) :=
      neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hM (u n) hun_K)
    have hsub := convexOn_tangent_le hψ (hK_dom hz_mem) (hv_int n)
    change g' (v n) * (z - v n) ≤ g z - g (v n) at hsub
    have hprod : g' (v n) * (z - u n) = (r / 4) * |g' (v n)| := by
      rw [show z - u n = (r / 4) * sgn by dsimp only [z]; ring]
      dsimp only [sgn]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    have heq_sub : g' (v n) * (z - v n) = g' (v n) * (u n - v n) + (r / 4) * |g' (v n)| := by
      have h1 : g' (v n) * (z - v n) = g' (v n) * (u n - v n) + g' (v n) * (z - u n) := by ring
      rw [h1, hprod]
    rw [bregman1D_def] at hbn
    change g (u n) - g (v n) - g' (v n) * (u n - v n) < 1 at hbn
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hM (u n) hun_K)
    linarith

private lemma eq_of_tendsto_bregman_zero_interior {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {h : H → EReal}
    (hh_gam : InGamma0 h) (hh_sm : IsRockafellarEssentiallySmooth h)
    (hh_sc : StrictConvexOn ℝ (interior {z : H | h z ≠ ⊤}) (fun z ↦ (h z).toReal))
    {u v : ℕ → H} {x y : H}
    (hu_dom : ∀ n, h (u n) ≠ ⊤) (hu_lim : Tendsto u atTop (𝓝 x)) (hx_dom : h x ≠ ⊤)
    (hv_lim : Tendsto v atTop (𝓝 y)) (hy_int : y ∈ interior {z : H | h z ≠ ⊤})
    (hbreg : Tendsto (fun n ↦
      (h (u n)).toReal - (h (v n)).toReal -
        ⟪gradient (fun z ↦ (h z).toReal) (v n), u n - v n⟫_ℝ) atTop (𝓝 0)) :
    (h x).toReal - (h y).toReal - ⟪gradient (fun z ↦ (h z).toReal) y, x - y⟫_ℝ = 0 ∧ x = y := by
  let g : H → ℝ := fun z ↦ (h z).toReal
  let dh (a b : H) : ℝ := g a - g b - ⟪gradient g b, a - b⟫_ℝ
  have hconv := TauCeti.convexOn_toReal hh_gam.convex_epigraph hh_gam.ne_bot
  have hdom_conv : Convex ℝ {z : H | h z ≠ ⊤} := TauCeti.convex_setOf_ne_top hh_gam.convex_epigraph
  have hsub_grad (z : H) (hz : z ∈ interior {w : H | h w ≠ ⊤}) :
      gradient g z ∈ TauCeti.subdifferential (innerₗ H) h z :=
    TauCeti.gradient_toReal_mem_subdifferential hh_gam.convex_epigraph hh_gam.ne_bot
      (interior_subset hz) (hh_sm.differentiableAt_toReal hz)
  have hle_tan (a b : H) (ha : h a ≠ ⊤) (hb : b ∈ interior {w : H | h w ≠ ⊤}) :
      g b + ⟪gradient g b, a - b⟫_ℝ ≤ g a := by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hsub_grad b hb) ha
    simpa only [innerₗ_apply_apply, real_inner_comm] using h1
  have hnonneg : 0 ≤ dh x y := by dsimp only [dh]; linarith [hle_tan x y hx_dom hy_int]
  have hle_zero : dh x y ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hlsc := hh_gam.lowerSemicontinuous x ((g x - ε / 2 : ℝ) : EReal) (by
      change ((g x - ε / 2 : ℝ) : EReal) < h x
      have hcoe : h x = ((g x : ℝ) : EReal) := (EReal.coe_toReal hx_dom (hh_gam.ne_bot x)).symm
      rw [hcoe, EReal.coe_lt_coe_iff]
      linarith)
    have h1 : ∀ᶠ n in atTop, g x - ε / 2 < g (u n) := by
      refine (hu_lim.eventually hlsc).mono fun n hn ↦ ?_
      change ((g x - ε / 2 : ℝ) : EReal) < h (u n) at hn
      have hcoe : h (u n) = ((g (u n) : ℝ) : EReal) :=
        (EReal.coe_toReal (hu_dom n) (hh_gam.ne_bot (u n))).symm
      rwa [hcoe, EReal.coe_lt_coe_iff] at hn
    have hg_cont : ContinuousAt g y := (hh_sm.differentiableAt_toReal hy_int).continuousAt
    have hgrad_cont : ContinuousAt (gradient g) y := by
      rw [ContinuousAt, tendsto_iff_seq_tendsto]
      intro w hw
      by_contra hnot
      obtain ⟨V, hV, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
      obtain ⟨δ, hδ, hball_V⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hy_int)
      have hcomp := TauCeti.isCompact_setOf_mem_subdifferential hh_gam.convex_epigraph
        hh_gam.ne_bot (isCompact_closedBall y r) hrD
      obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop
        (hfreq.and_eventually (hw.eventually (closedBall_mem_nhds y hr)))
      obtain ⟨⟨p₁, p₂⟩, hp_mem, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq
        (x := fun j ↦ (w (φ j), gradient g (w (φ j))))
        fun j ↦ ⟨(hφ_prop j).2, hsub_grad _ (hrD (hφ_prop j).2)⟩
      have hp₁ : p₁ = y := tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hψ_lim)
        (hw.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      subst p₁
      have hp₂ : p₂ = gradient g y := by
        have hs := hh_sm.subdifferential_eq_singleton_of_mem_interior hh_gam hy_int
        have hm2 := hp_mem.2
        rw [hs, Set.mem_singleton_iff] at hm2
        exact hm2
      subst p₂
      obtain ⟨j, hj⟩ := ((continuous_snd.continuousAt.tendsto.comp hψ_lim).eventually
        (ball_mem_nhds (gradient g y) hδ)).exists
      exact (hφ_prop (ψ j)).1 (hball_V hj)
    have h2 : Tendsto (fun n ↦ g (v n) + ⟪gradient g (v n), u n - v n⟫_ℝ) atTop
        (𝓝 (g y + ⟪gradient g y, x - y⟫_ℝ)) :=
      (hg_cont.tendsto.comp hv_lim).add
        ((hgrad_cont.tendsto.comp hv_lim).inner (hu_lim.sub hv_lim))
    have h3 : ∀ᶠ n in atTop,
        g (v n) + ⟪gradient g (v n), u n - v n⟫_ℝ < g y + ⟪gradient g y, x - y⟫_ℝ + ε / 4 :=
      h2.eventually (Iio_mem_nhds (by linarith))
    have h4 : ∀ᶠ n in atTop, dh (u n) (v n) < ε / 4 :=
      hbreg.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨n, hn1, hn3, hn4⟩ := (h1.and (h3.and h4)).exists
    dsimp only [dh] at hn4 ⊢
    linarith
  have heq0 : dh x y = 0 := le_antisymm hle_zero hnonneg
  refine ⟨heq0, ?_⟩
  by_contra hne
  let m : H := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_int : m ∈ interior {z : H | h z ≠ ⊤} := by
    have hmem := hdom_conv.add_smul_sub_mem_interior hx_dom hy_int
      ⟨(by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
    have heq_m : x + (1 / 2 : ℝ) • (y - x) = m := by dsimp only [m]; module
    rwa [heq_m] at hmem
  have hmy_ne : m ≠ y := by
    intro hmy
    apply hne
    have : (1 / 2 : ℝ) • (x - y) = 0 := by
      calc (1 / 2 : ℝ) • (x - y) = m - y := by dsimp only [m]; module
        _ = 0 := sub_eq_zero.mpr hmy
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))
  let q : H := (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • y
  have hstrict : g q < (1 / 2 : ℝ) * g m + (1 / 2 : ℝ) * g y := by
    simpa only [smul_eq_mul, q] using hh_sc.2 hm_int hy_int hmy_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hq_dom : h q ≠ ⊤ := by
    have hq_int : q ∈ interior {z : H | h z ≠ ⊤} :=
      hh_sc.1 hm_int hy_int (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
    exact interior_subset hq_int
  have hq_ge : g y + ⟪gradient g y, q - y⟫_ℝ ≤ g q := hle_tan q y hq_dom hy_int
  have hy_dom : h y ≠ ⊤ := interior_subset hy_int
  have hm_le : g m ≤ (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g y := by
    simpa only [smul_eq_mul, m] using hconv.2 hx_dom hy_dom
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hgx : g x = g y + ⟪gradient g y, x - y⟫_ℝ := by dsimp only [dh] at heq0; linarith
  have hlin : ⟪gradient g y, q - y⟫_ℝ = (1 / 4 : ℝ) * ⟪gradient g y, x - y⟫_ℝ := by
    rw [show q - y = (1 / 4 : ℝ) • (x - y) by dsimp only [q, m]; module, real_inner_smul_right]
  linarith [hstrict, hq_ge, hm_le, hgx, hlin]

private lemma false_of_tendsto_bregman_zero_notMem_interior {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {h : H → EReal}
    (hh_gam : InGamma0 h) (hh_sm : IsRockafellarEssentiallySmooth h)
    {u v : ℕ → H} {x y : H}
    (hu_lim : Tendsto u atTop (𝓝 x)) (hx_int : x ∈ interior {z : H | h z ≠ ⊤})
    (hv_int : ∀ n, v n ∈ interior {z : H | h z ≠ ⊤}) (hv_lim : Tendsto v atTop (𝓝 y))
    (hy_dom : h y ≠ ⊤) (hy_int : y ∉ interior {z : H | h z ≠ ⊤})
    (hbreg : Tendsto (fun n ↦
      (h (u n)).toReal - (h (v n)).toReal -
        ⟪gradient (fun z ↦ (h z).toReal) (v n), u n - v n⟫_ℝ) atTop (𝓝 0)) :
    False := by
  let g : H → ℝ := fun z ↦ (h z).toReal
  let dh (a b : H) : ℝ := g a - g b - ⟪gradient g b, a - b⟫_ℝ
  have hconv := TauCeti.convexOn_toReal hh_gam.convex_epigraph hh_gam.ne_bot
  have hdom_conv : Convex ℝ {z : H | h z ≠ ⊤} := TauCeti.convex_setOf_ne_top hh_gam.convex_epigraph
  have hle_tan (a b : H) (ha : h a ≠ ⊤) (hb : b ∈ interior {w : H | h w ≠ ⊤}) :
      g b + ⟪gradient g b, a - b⟫_ℝ ≤ g a := by
    have hg : gradient g b ∈ TauCeti.subdifferential (innerₗ H) h b :=
      TauCeti.gradient_toReal_mem_subdifferential hh_gam.convex_epigraph hh_gam.ne_bot
        (interior_subset hb) (hh_sm.differentiableAt_toReal hb)
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hg ha
    simpa only [innerₗ_apply_apply, real_inner_comm] using h1
  have hy_fr : y ∈ frontier (interior {z : H | h z ≠ ⊤}) := by
    have hcl : closure (interior {z : H | h z ≠ ⊤}) = closure {z : H | h z ≠ ⊤} := by
      refine subset_antisymm (closure_mono interior_subset) fun z hz ↦ ?_
      rw [Metric.mem_closure_iff] at hz ⊢
      intro ε hε
      obtain ⟨z₁, hz₁, hz₁d⟩ := hz (ε / 2) (by positivity)
      let t : ℝ := min (1 / 2) (ε / (4 * (‖x - z₁‖ + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      refine ⟨z₁ + t • (x - z₁), hdom_conv.add_smul_sub_mem_interior hz₁ hx_int ⟨ht0, ht1⟩, ?_⟩
      have hd : dist z₁ (z₁ + t • (x - z₁)) < ε / 2 := by
        rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg ht0.le]
        have ht2 : t ≤ ε / (4 * (‖x - z₁‖ + 1)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right ht2 (norm_nonneg (x - z₁))
        have hpos : 0 < ‖x - z₁‖ + 1 := by positivity
        have hlt : ε / (4 * (‖x - z₁‖ + 1)) * ‖x - z₁‖ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact hmul.trans_lt hlt
      exact (dist_triangle z z₁ _).trans_lt (by linarith)
    exact ⟨hcl ▸ subset_closure hy_dom, by simpa [interior_interior] using hy_int⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hball_cl : closedBall x (r / 2) ⊆ interior {z : H | h z ≠ ⊤} :=
    fun z hz ↦ hball (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
    (hconv.continuousOn_interior.mono hball_cl)
  have hu_ev : ∀ᶠ n in atTop, u n ∈ closedBall x (r / 4) :=
    hu_lim.eventually (closedBall_mem_nhds x (by positivity))
  have habs := hh_sm.tendsto_norm_gradient_atTop hy_fr hv_int hv_lim
  have hsteep : ∀ᶠ n in atTop, 4 * M + 2 < (r / 4) * ‖gradient g (v n)‖ := by
    have hdiv := habs.eventually_gt_atTop ((4 * M + 2) / (r / 4))
    refine hdiv.mono fun n hn ↦ ?_
    exact (div_lt_iff₀' (by positivity : 0 < r / 4)).mp hn
  have hb_ev : ∀ᶠ n in atTop, dh (u n) (v n) < 1 := hbreg.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨n, hun, hsn, hbn⟩ := (hu_ev.and (hsteep.and hb_ev)).exists
  have hgn : 0 < ‖gradient g (v n)‖ := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self (by positivity)))
    nlinarith
  let z : H := u n + (r / 4 / ‖gradient g (v n)‖) • gradient g (v n)
  have hz_mem : z ∈ closedBall x (r / 2) := by
    have h1 : dist z (u n) = r / 4 := by
      rw [dist_eq_norm, show z - u n = (r / 4 / ‖gradient g (v n)‖) • gradient g (v n) by
        dsimp only [z]; module, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 4 / ‖gradient g (v n)‖),
        div_mul_cancel₀ _ hgn.ne']
    exact (dist_triangle z (u n) x).trans (by rw [h1]; linarith [mem_closedBall.mp hun])
  have hgz : g z ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz_mem)
  have hgu : -M ≤ g (u n) := by
    have := hM (u n) (mem_closedBall.mpr ((mem_closedBall.mp hun).trans (by linarith)))
    rw [Real.norm_eq_abs, abs_le] at this
    exact this.1
  have hsub := hle_tan z (v n) (interior_subset (hball_cl hz_mem)) (hv_int n)
  have hprod : ⟪gradient g (v n), z - u n⟫_ℝ = (r / 4) * ‖gradient g (v n)‖ := by
    rw [show z - u n = (r / 4 / ‖gradient g (v n)‖) • gradient g (v n) by dsimp only [z]; module,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgn.ne']
  have heq_sub : ⟪gradient g (v n), z - v n⟫_ℝ =
      ⟪gradient g (v n), u n - v n⟫_ℝ + (r / 4) * ‖gradient g (v n)‖ := by
    rw [show z - v n = (u n - v n) + (z - u n) by abel, inner_add_right, hprod]
  dsimp only [dh] at hbn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self (by positivity)))
  linarith

/-- Finite-dimensional sequential limit-equality criterion for Legendre functions on any
finite-dimensional real inner product space $H$. -/
theorem eq_of_tendsto_bregman_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {h : H → EReal}
    (hh_gam : InGamma0 h) (hh_sm : IsRockafellarEssentiallySmooth h)
    (hh_sc : StrictConvexOn ℝ (interior {z : H | h z ≠ ⊤}) (fun z ↦ (h z).toReal))
    {u v : ℕ → H} {x y : H}
    (hu_dom : ∀ n, h (u n) ≠ ⊤) (hu_lim : Tendsto u atTop (𝓝 x)) (hx_dom : h x ≠ ⊤)
    (hv_int : ∀ n, v n ∈ interior {z : H | h z ≠ ⊤}) (hv_lim : Tendsto v atTop (𝓝 y))
    (hy_dom : h y ≠ ⊤) (hxy_int : x ∈ interior {z : H | h z ≠ ⊤} ∨ y ∈ interior {z : H | h z ≠ ⊤})
    (hbreg : Tendsto (fun n ↦
      (h (u n)).toReal - (h (v n)).toReal -
        ⟪gradient (fun z ↦ (h z).toReal) (v n), u n - v n⟫_ℝ) atTop (𝓝 0)) :
    (h x).toReal - (h y).toReal - ⟪gradient (fun z ↦ (h z).toReal) y, x - y⟫_ℝ = 0 ∧ x = y := by
  by_cases hy_int : y ∈ interior {z : H | h z ≠ ⊤}
  · exact eq_of_tendsto_bregman_zero_interior hh_gam hh_sm hh_sc hu_dom hu_lim hx_dom
      hv_lim hy_int hbreg
  · exact (false_of_tendsto_bregman_zero_notMem_interior hh_gam hh_sm hu_lim
      (hxy_int.resolve_right hy_int) hv_int hv_lim hy_dom hy_int hbreg).elim

end BregmanDivergence

end Papers.arxiv_2607_11626
