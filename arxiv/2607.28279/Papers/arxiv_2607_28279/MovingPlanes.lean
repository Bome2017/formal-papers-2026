module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Method of Moving Planes for Cooperative Cubic Schrödinger Systems

Moving-plane symmetry and strict radial decrease for positive decaying $C^2$ solutions $(u, v)$
of the equal-frequency cooperative cubic Schrödinger system
$-\Delta u + u = \mu_1 u^3 + \beta u v^2$, $-\Delta v + v = \mu_2 v^3 + \beta u^2 v$ on
$\mathbb{R}^N$ ($N \ge 2$, $\mu_1, \mu_2, \beta > 0$).

## Main declarations

* `Papers.«arxiv-2607.28279».coupled_movingPlanes_radial`: every positive decaying $C^2$ solution
  $(u, v)$ of the cooperative cubic system on $\mathbb{R}^N$ ($N \ge 2$) is radially symmetric and
  strictly radially decreasing about a common center $x_0 \in \mathbb{R}^N$, with $C^2$ radial
  profiles $u_{\mathrm{rad}}$ and $v_{\mathrm{rad}}$.

## Source correspondence

* `\label{cor1-3}` (`Weak-coupling_uniqueness-revised5.tex`,
  `arXiv:2607.28279`, lines 170–186 and Section 5, `\label{section6}`, lines 1487–1489, citing
  Busca--Sirakov, *J. Differential Equations* 163 (2000), Section 2.1, Theorem 2): the
  moving-planes radial symmetry and strict radial decrease step about a common center for positive
  decaying classical solutions of `\label{1-1}`, proved here under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Filter InnerProductSpace Metric Set TopologicalSpace TauCeti
open scoped InnerProductSpace Laplacian Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

section MovingPlanes

private def reflectVec {N : ℕ} (e x : ℝ^[N]) : ℝ^[N] :=
  x - (2 * ⟪x, e⟫_ℝ) • e

private def reflect {N : ℕ} (e : ℝ^[N]) (lam : ℝ) (x : ℝ^[N]) : ℝ^[N] :=
  x + (2 * (lam - ⟪x, e⟫_ℝ)) • e

private lemma reflectVec_norm {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (x : ℝ^[N]) :
    ‖reflectVec e x‖ = ‖x‖ := by
  have he2 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have hsq : ‖reflectVec e x‖ ^ 2 = ‖x‖ ^ 2 := by
    dsimp only [reflectVec]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he2]
    ring
  nlinarith [norm_nonneg (reflectVec e x), norm_nonneg x]

private lemma reflectVec_invol {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (x : ℝ^[N]) :
    reflectVec e (reflectVec e x) = x := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflectVec]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one,
    show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

private def reflectLIE {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] where
  toFun := reflectVec e
  map_add' x y := by dsimp only [reflectVec]; rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' c x := by
    dsimp only [reflectVec, RingHom.id_apply]
    rw [real_inner_smul_left, smul_sub, smul_smul]; congr 2; ring
  invFun := reflectVec e
  left_inv := reflectVec_invol he
  right_inv := reflectVec_invol he
  norm_map' := reflectVec_norm he

private lemma reflect_eq_add {N : ℕ} (e : ℝ^[N]) (lam : ℝ) (x : ℝ^[N]) :
    reflect e lam x = reflectVec e x + (2 * lam) • e := by
  dsimp only [reflect, reflectVec]; rw [mul_sub, sub_smul]; abel

private def reflectAIE {N : ℕ} (e : ℝ^[N]) (he : ‖e‖ = 1) (lam : ℝ) : ℝ^[N] ≃ᵃⁱ[ℝ] ℝ^[N] :=
  AffineIsometryEquiv.mk' (reflect e lam) (reflectLIE e he) 0 fun x ↦ by
    have h0 : reflect e lam 0 = (2 * lam) • e := by simp [reflect]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, h0]; exact reflect_eq_add e lam x

private lemma reflect_invol {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) (x : ℝ^[N]) :
    reflect e lam (reflect e lam x) = x := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflect]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one, add_assoc, ← add_smul,
    show 2 * (lam - ⟪x, e⟫_ℝ) + 2 * (lam - (⟪x, e⟫_ℝ + 2 * (lam - ⟪x, e⟫_ℝ))) = 0 by ring,
    zero_smul, add_zero]

private lemma inner_reflect {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) (x : ℝ^[N]) :
    ⟪reflect e lam x, e⟫_ℝ = 2 * lam - ⟪x, e⟫_ℝ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflect]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one]; ring

private lemma reflect_eq_self_of_inner {N : ℕ} {e : ℝ^[N]} {lam : ℝ} {x : ℝ^[N]}
    (hx : ⟪x, e⟫_ℝ = lam) : reflect e lam x = x := by simp [reflect, hx]

private lemma norm_reflect_ge' {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) (x : ℝ^[N]) :
    ‖x‖ - 2 * |lam| ≤ ‖reflect e lam x‖ := by
  have htri : ‖reflectVec e x‖ ≤ ‖reflect e lam x‖ + ‖(2 * lam) • e‖ := by
    rw [eq_sub_of_add_eq (reflect_eq_add e lam x).symm]; exact norm_sub_le _ _
  rw [reflectVec_norm he, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos zero_lt_two] at htri
  linarith

private lemma contDiff_reflect {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) :
    ContDiff ℝ 2 (reflect e lam) := by
  rw [show reflect e lam = fun x ↦ (reflectLIE e he).toContinuousLinearMap x + (2 * lam) • e from
    funext (reflect_eq_add e lam)]
  exact (reflectLIE e he).toContinuousLinearMap.contDiff.add contDiff_const

private lemma laplacian_comp_reflect {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    (g : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    Δ (fun z ↦ g (reflect e lam z)) x = Δ g (reflect e lam x) := by
  have h := congrFun (laplacian_comp_affineIsometryEquiv_right (reflectAIE e he lam) g) x
  change Δ (g ∘ reflect e lam) x = (Δ g ∘ reflect e lam) x
  simpa only [reflectAIE, AffineIsometryEquiv.coe_mk'] using h

private lemma fderiv_comp_reflect_apply {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {g : ℝ^[N] → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ^[N]) :
    fderiv ℝ (fun z ↦ g (reflect e lam z)) x e = -fderiv ℝ g (reflect e lam x) e := by
  have hlin : HasFDerivAt (reflect e lam) (reflectLIE e he).toContinuousLinearMap x := by
    rw [show reflect e lam = fun z ↦ (reflectLIE e he).toContinuousLinearMap z + (2 * lam) • e
      from funext (reflect_eq_add e lam)]
    exact (reflectLIE e he).toContinuousLinearMap.hasFDerivAt.add_const ((2 * lam) • e)
  have hcomp := (hg.differentiable (by norm_num) (reflect e lam x)).hasFDerivAt.comp x hlin
  change fderiv ℝ (g ∘ reflect e lam) x e = -fderiv ℝ g (reflect e lam x) e
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hre : (reflectLIE e he).toContinuousLinearMap e = -e := by
    change reflectVec e e = -e; dsimp only [reflectVec]
    rw [real_inner_self_eq_norm_sq, he, one_pow, mul_one, two_smul, sub_add_eq_sub_sub,
      sub_self, zero_sub]
  rw [hre, map_neg]

private lemma fderiv_reflDiff_apply {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {g : ℝ^[N] → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ^[N]) :
    fderiv ℝ (fun z ↦ g (reflect e lam z) - g z) x e =
      -fderiv ℝ g (reflect e lam x) e - fderiv ℝ g x e := by
  have hsub : fderiv ℝ (fun z ↦ g (reflect e lam z) - g z) x =
      fderiv ℝ (fun z ↦ g (reflect e lam z)) x - fderiv ℝ g x :=
    fderiv_sub ((hg.comp (contDiff_reflect he lam)).differentiable (by norm_num) x)
      (hg.differentiable (by norm_num) x)
  rw [hsub, sub_apply, fderiv_comp_reflect_apply he lam hg x]

private lemma reflDiff_tendsto_cocompact {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {g : ℝ^[N] → ℝ} (hg_lim : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    Tendsto (fun x ↦ g (reflect e lam x) - g x) (cocompact ℝ^[N]) (𝓝 0) := by
  have h1 : Tendsto (fun x ↦ g (reflect e lam x)) (cocompact ℝ^[N]) (𝓝 0) := by
    refine hg_lim.comp ?_
    rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hnorm : Tendsto (fun x : ℝ^[N] ↦ ‖x‖ - 2 * |lam|) (Bornology.cobounded ℝ^[N]) atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_norm_cobounded_atTop.atTop_add (tendsto_const_nhds (x := -(2 * |lam|)))
    exact tendsto_atTop_mono (norm_reflect_ge' he lam) hnorm
  simpa only [sub_self] using h1.sub hg_lim

private lemma reflDiff_continuous_lam {N : ℕ} (e : ℝ^[N]) {g : ℝ^[N] → ℝ}
    (hg_cont : Continuous g) (x : ℝ^[N]) :
    Continuous (fun lam : ℝ ↦ g (reflect e lam x) - g x) :=
  (hg_cont.comp (continuous_const.add
    ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const))).sub
    continuous_const

private lemma laplacian_reflDiff_coupled {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {μ β : ℝ} {f g : ℝ^[N] → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_pde : ∀ z : ℝ^[N], -Δ f z + f z = μ * f z ^ 3 + β * f z * g z ^ 2) (x : ℝ^[N]) :
    Δ (fun z ↦ f (reflect e lam z) - f z) x =
      (1 - μ * (f (reflect e lam x) ^ 2 + f (reflect e lam x) * f x + f x ^ 2) -
          β * g (reflect e lam x) ^ 2) * (f (reflect e lam x) - f x) -
        β * f x * (g (reflect e lam x) + g x) * (g (reflect e lam x) - g x) := by
  have hcd1 : ContDiffAt ℝ 2 (fun z ↦ f (reflect e lam z)) x :=
    (hf_cd.comp (contDiff_reflect he lam)).contDiffAt
  rw [show (fun z ↦ f (reflect e lam z) - f z) = (fun z ↦ f (reflect e lam z)) - f from rfl,
    hcd1.laplacian_sub hf_cd.contDiffAt, laplacian_comp_reflect he lam f x]
  linear_combination (norm := ring) hf_pde x - hf_pde (reflect e lam x)

private lemma laplacian_le_reflDiff_of_nonneg {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) {f g : ℝ^[N] → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_pos : ∀ z : ℝ^[N], 0 < f z) (hg_pos : ∀ z : ℝ^[N], 0 < g z)
    (hf_pde : ∀ z : ℝ^[N], -Δ f z + f z = μ * f z ^ 3 + β * f z * g z ^ 2)
    {x : ℝ^[N]} (hwf : 0 ≤ f (reflect e lam x) - f x)
    (hwg : 0 ≤ g (reflect e lam x) - g x) :
    Δ (fun z ↦ f (reflect e lam z) - f z) x ≤ 1 * (f (reflect e lam x) - f x) := by
  rw [laplacian_reflDiff_coupled he lam hf_cd hf_pde x]
  have hfp := hf_pos x; have hfrp := hf_pos (reflect e lam x)
  have hgp := hg_pos x; have hgrp := hg_pos (reflect e lam x)
  have ht1 : 0 ≤ μ * (f (reflect e lam x) ^ 2 + f (reflect e lam x) * f x + f x ^ 2) *
      (f (reflect e lam x) - f x) := by positivity
  have ht2 : 0 ≤ β * g (reflect e lam x) ^ 2 * (f (reflect e lam x) - f x) := by positivity
  have ht3 : 0 ≤ β * f x * (g (reflect e lam x) + g x) * (g (reflect e lam x) - g x) := by
    positivity
  linarith

private lemma not_isLocalMin_outside_R₀ {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {μ β ε₀ R₁ δf : ℝ} (hμ : 0 < μ) (hβ : 0 < β) {f g : ℝ^[N] → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_pos : ∀ z : ℝ^[N], 0 < f z) (hg_pos : ∀ z : ℝ^[N], 0 < g z)
    (hf_pde : ∀ z : ℝ^[N], -Δ f z + f z = μ * f z ^ 3 + β * f z * g z ^ 2)
    (hε_bound : (3 * μ + 3 * β) * ε₀ ^ 2 < 1)
    (hR₁ : ∀ z : ℝ^[N], R₁ ≤ ‖z‖ → f z < ε₀ ∧ g z < ε₀)
    (hδf : ∀ z : ℝ^[N], ‖z‖ ≤ R₁ → δf ≤ f z) {y : ℝ^[N]}
    (hfy_δ : f y < δf) (hfy : f y < ε₀) (hgy : g y < ε₀)
    (hw_neg : f (reflect e lam y) - f y < 0)
    (hw_le : f (reflect e lam y) - f y ≤ g (reflect e lam y) - g y)
    (hy_min : IsLocalMin (fun z ↦ f (reflect e lam z) - f z) y) :
    False := by
  have hnorm_ref : R₁ ≤ ‖reflect e lam y‖ := by
    by_contra hlt; push Not at hlt
    linarith [sub_neg.mp hw_neg, hδf (reflect e lam y) hlt.le]
  obtain ⟨hfr, hgr⟩ := hR₁ (reflect e lam y) hnorm_ref
  have hlap_nn : 0 ≤ Δ (fun z ↦ f (reflect e lam z) - f z) y :=
    laplacian_nonneg_of_isLocalMin ((hf_cd.comp (contDiff_reflect he lam)).sub hf_cd).contDiffAt
      hy_min
  rw [laplacian_reflDiff_coupled he lam hf_cd hf_pde y] at hlap_nn
  have hfp := hf_pos y; have hfrp := hf_pos (reflect e lam y)
  have hgp := hg_pos y; have hgrp := hg_pos (reflect e lam y)
  have hcouple : β * f y * (g (reflect e lam y) + g y) * (f (reflect e lam y) - f y) ≤
      β * f y * (g (reflect e lam y) + g y) * (g (reflect e lam y) - g y) :=
    mul_le_mul_of_nonneg_left hw_le (by positivity)
  have hbf : f (reflect e lam y) ^ 2 + f (reflect e lam y) * f y + f y ^ 2 ≤ 3 * ε₀ ^ 2 := by
    nlinarith
  have hbg : g (reflect e lam y) ^ 2 + f y * g (reflect e lam y) + f y * g y ≤ 3 * ε₀ ^ 2 := by
    nlinarith
  have hcoef_pos : 0 < 1 - μ * (f (reflect e lam y) ^ 2 + f (reflect e lam y) * f y + f y ^ 2) -
      β * (g (reflect e lam y) ^ 2 + f y * (g (reflect e lam y) + g y)) := by nlinarith
  have hprod_neg := mul_neg_of_pos_of_neg hcoef_pos hw_neg
  linarith

private lemma eqOn_zero_other_of_eqOn_zero {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {μ β : ℝ} (hβ : 0 < β) {f g : ℝ^[N] → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_pos : ∀ z : ℝ^[N], 0 < f z) (hg_pos : ∀ z : ℝ^[N], 0 < g z)
    (hf_pde : ∀ z : ℝ^[N], -Δ f z + f z = μ * f z ^ 3 + β * f z * g z ^ 2)
    (hzero : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → f (reflect e lam x) - f x = 0) :
    ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → g (reflect e lam x) - g x = 0 := by
  intro x hx
  have hH_open : IsOpen {z : ℝ^[N] | lam < ⟪z, e⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hlap0 : Δ (fun z ↦ f (reflect e lam z) - f z) x = 0 := by
    have hev := Eventually.mono (hH_open.mem_nhds hx) hzero
    simpa only [laplacian_const, Pi.zero_apply] using (laplacian_congr_nhds hev).eq_of_nhds
  have hlap := laplacian_reflDiff_coupled he lam hf_cd hf_pde x
  rw [hlap0, hzero x hx, mul_zero, zero_sub] at hlap
  have hfp := hf_pos x; have hgp := hg_pos x; have hgrp := hg_pos (reflect e lam x)
  have hpos_coeff : 0 < β * f x * (g (reflect e lam x) + g x) := by positivity
  have hmul : β * f x * (g (reflect e lam x) + g x) * (g (reflect e lam x) - g x) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hpos_coeff.ne'

private lemma eq_of_reflDiff_eq_zero_on_Hset {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {f : ℝ^[N] → ℝ} (hzero : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → f (reflect e lam x) - f x = 0) :
    ∀ x : ℝ^[N], f (reflect e lam x) = f x := fun x ↦ by
  rcases lt_trichotomy lam ⟪x, e⟫_ℝ with hgt | hEq | hlt
  · exact sub_eq_zero.mp (hzero x hgt)
  · exact congrArg f (reflect_eq_self_of_inner hEq.symm)
  · have href : lam < ⟪reflect e lam x, e⟫_ℝ := by rw [inner_reflect he]; linarith
    have h := sub_eq_zero.mp (hzero (reflect e lam x) href)
    rw [reflect_invol he] at h; exact h.symm

private lemma eqOn_zero_or_pos_on_Hset {N : ℕ} {e : ℝ^[N]} (lam : ℝ) {w : ℝ^[N] → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hnn : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → 0 ≤ w x)
    (hsuper : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → Δ w x ≤ 1 * w x) :
    (∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → w x = 0) ∨
      (∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → 0 < w x) := by
  let Hset : Set ℝ^[N] := {x : ℝ^[N] | lam < ⟪x, e⟫_ℝ}
  have hH_open : IsOpen Hset := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hH_conn : IsPreconnected Hset := by
    have hH_eq : Hset = {x : ℝ^[N] | lam < (InnerProductSpace.toDual ℝ ℝ^[N] e) x} := by
      ext x; simp [Hset, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hH_eq]
    exact (convex_halfSpace_gt (InnerProductSpace.toDual ℝ ℝ^[N] e).isLinear lam).isPreconnected
  by_cases hzero : ∃ a ∈ Hset, w a = 0
  · left
    obtain ⟨a, ha_mem, ha0⟩ := hzero
    have hconst := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
      (u := w) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ (1 : ℝ))
      hH_open ha_mem hH_conn (fun x _ ↦ hw_cd.contDiffAt)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ isBoundedUnder_const)
      (fun _ _ ↦ isBoundedUnder_const)
      (fun x hx ↦ by simpa only [map_zero, add_zero] using hsuper x hx)
      ha0.le (fun x hx ↦ ha0 ▸ hnn x hx)
    exact fun x hx ↦ by simpa only [Function.const_apply, ha0] using hconst hx
  · right
    exact fun x hx ↦ lt_of_le_of_ne (hnn x hx) fun h0 ↦ hzero ⟨x, hx, h0.symm⟩

private lemma hopf_of_pos_on_Hset {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    {g : ℝ^[N] → ℝ} (hg_cd : ContDiff ℝ 2 g)
    (hnn : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → 0 ≤ g (reflect e lam x) - g x)
    (hpos : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → 0 < g (reflect e lam x) - g x)
    (hsuper : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ →
      Δ (fun z ↦ g (reflect e lam z) - g z) x ≤ 1 * (g (reflect e lam x) - g x)) :
    ∀ x₀ : ℝ^[N], ⟪x₀, e⟫_ℝ = lam → fderiv ℝ g x₀ e < 0 := by
  intro x₀ hx₀
  let w : ℝ^[N] → ℝ := fun z ↦ g (reflect e lam z) - g z
  have hw_cd : ContDiff ℝ 2 w := (hg_cd.comp (contDiff_reflect he lam)).sub hg_cd
  let y0 : ℝ^[N] := x₀ + e
  have hy0e : ⟪y0, e⟫_ℝ = lam + 1 := by
    dsimp only [y0]; rw [inner_add_left, hx₀, real_inner_self_eq_norm_sq, he, one_pow]
  have hball_sub : ∀ z ∈ ball y0 1, lam < ⟪z, e⟫_ℝ := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have hcs : ⟪y0 - z, e⟫_ℝ ≤ ‖y0 - z‖ * ‖e‖ := real_inner_le_norm _ _
    rw [he, mul_one, norm_sub_rev, inner_sub_left] at hcs; linarith
  have hsphere_ge : ∀ z ∈ sphere y0 1, 0 ≤ w z := fun z hz ↦ by
    rw [mem_sphere, dist_eq_norm] at hz
    have hcs : ⟪y0 - z, e⟫_ℝ ≤ ‖y0 - z‖ * ‖e‖ := real_inner_le_norm _ _
    rw [he, mul_one, norm_sub_rev, hz, inner_sub_left] at hcs
    rcases eq_or_lt_of_le (show lam ≤ ⟪z, e⟫_ℝ by linarith) with hEq | hlt
    · simp [w, reflect_eq_self_of_inner hEq.symm]
    · exact hnn z hlt
  have hx₀_eq : y0 + (1 : ℝ) • (-e) = x₀ := by dsimp only [y0]; rw [one_smul, add_neg_cancel_right]
  have hwx₀ : w x₀ = 0 := by simp [w, reflect_eq_self_of_inner hx₀]
  have hhopf := fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball_of_ge_sphere
    (u := w) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ (1 : ℝ))
    (y := y0) (e := -e) (R := 1) (β := 0) (γ := 1) zero_lt_one (by rw [norm_neg, he])
    hw_cd.continuous.continuousOn (fun z _ ↦ hw_cd.contDiffAt)
    (hw_cd.differentiable (by norm_num) _) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp)
    (fun z hz ↦ by simpa only [map_zero, add_zero] using hsuper z (hball_sub z hz))
    (by rw [hx₀_eq, hwx₀]) (fun z hz ↦ by rw [hx₀_eq, hwx₀]; exact hpos z (hball_sub z hz))
    (fun z hz ↦ by rw [hx₀_eq, hwx₀]; exact hsphere_ge z hz)
  rw [hx₀_eq, map_neg] at hhopf
  have hfd_w : fderiv ℝ w x₀ e = -2 * fderiv ℝ g x₀ e := by
    rw [fderiv_reflDiff_apply he lam hg_cd x₀, reflect_eq_self_of_inner hx₀]; ring
  linarith

private lemma false_of_subseq_branch {N : ℕ} {e : ℝ^[N]} (he : ‖e‖ = 1)
    {g : ℝ^[N] → ℝ} (hg_cd : ContDiff ℝ 2 g) {R₀ lam₀ : ℝ}
    {μk : ℕ → ℝ} {yk : ℕ → ℝ^[N]} {ψ : ℕ → ℕ}
    (hψ_mono : StrictMono ψ) (hμ_lim : Tendsto μk atTop (𝓝 lam₀))
    (hy_norm : ∀ k : ℕ, ‖yk k‖ < R₀) (hy_in : ∀ k : ℕ, μk k < ⟪yk k, e⟫_ℝ)
    (hw_le : ∀ k : ℕ, g (reflect e (μk (ψ k)) (yk (ψ k))) - g (yk (ψ k)) ≤ 0)
    (hfd_zero : ∀ k : ℕ,
      fderiv ℝ (fun z ↦ g (reflect e (μk (ψ k)) z) - g z) (yk (ψ k)) e = 0)
    (hpos : ∀ x : ℝ^[N], lam₀ < ⟪x, e⟫_ℝ → 0 < g (reflect e lam₀ x) - g x)
    (hhopf : ∀ x₀ : ℝ^[N], ⟪x₀, e⟫_ℝ = lam₀ → fderiv ℝ g x₀ e < 0) :
    False := by
  obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : ℝ^[N]) R₀).tendsto_subseq
      (fun k ↦ mem_closedBall_zero_iff.mpr (hy_norm (ψ k)).le)
  have hcomp_mono : StrictMono (ψ ∘ φ) := hψ_mono.comp hφ_mono
  have hμ_sub : Tendsto (fun k ↦ μk (ψ (φ k))) atTop (𝓝 lam₀) :=
    hμ_lim.comp hcomp_mono.tendsto_atTop
  have hinner_ge : lam₀ ≤ ⟪yStar, e⟫_ℝ :=
    le_of_tendsto_of_tendsto hμ_sub
      (((continuous_id.inner continuous_const).tendsto yStar).comp hy_lim)
      (Eventually.of_forall fun k ↦ (hy_in (ψ (φ k))).le)
  have href_lim : Tendsto (fun k ↦ reflect e (μk (ψ (φ k))) (yk (ψ (φ k)))) atTop
      (𝓝 (reflect e lam₀ yStar)) := by
    dsimp only [reflect]
    have h1 : Tendsto (fun k ↦ ⟪yk (ψ (φ k)), e⟫_ℝ) atTop (𝓝 ⟪yStar, e⟫_ℝ) :=
      ((continuous_id.inner continuous_const).tendsto yStar).comp hy_lim
    exact hy_lim.add (((tendsto_const_nhds.mul (hμ_sub.sub h1))).smul tendsto_const_nhds)
  have hw_lim_y :
      Tendsto (fun k ↦ g (reflect e (μk (ψ (φ k))) (yk (ψ (φ k)))) - g (yk (ψ (φ k)))) atTop
        (𝓝 (g (reflect e lam₀ yStar) - g yStar)) :=
    ((hg_cd.continuous.tendsto _).comp href_lim).sub ((hg_cd.continuous.tendsto _).comp hy_lim)
  have hw_le0 : g (reflect e lam₀ yStar) - g yStar ≤ 0 :=
    le_of_tendsto hw_lim_y (Eventually.of_forall fun k ↦ hw_le (φ k))
  rcases eq_or_lt_of_le hinner_ge with hEq | hgt
  · have hfd_cont : Continuous (fun z : ℝ^[N] ↦ fderiv ℝ g z e) :=
      (hg_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hfd_lim : Tendsto (fun k ↦ -fderiv ℝ g (reflect e (μk (ψ (φ k))) (yk (ψ (φ k)))) e -
        fderiv ℝ g (yk (ψ (φ k))) e) atTop
        (𝓝 (-fderiv ℝ g (reflect e lam₀ yStar) e - fderiv ℝ g yStar e)) :=
      (((hfd_cont.tendsto _).comp href_lim).neg).sub ((hfd_cont.tendsto _).comp hy_lim)
    have hfd_zero' : ∀ k : ℕ, -fderiv ℝ g (reflect e (μk (ψ (φ k))) (yk (ψ (φ k)))) e -
        fderiv ℝ g (yk (ψ (φ k))) e = 0 := fun k ↦ by
      have h0 := hfd_zero (φ k)
      rwa [fderiv_reflDiff_apply he (μk (ψ (φ k))) hg_cd (yk (ψ (φ k)))] at h0
    have hlim0 : -fderiv ℝ g (reflect e lam₀ yStar) e - fderiv ℝ g yStar e = 0 :=
      tendsto_nhds_unique hfd_lim (tendsto_const_nhds.congr fun k ↦ (hfd_zero' k).symm)
    rw [reflect_eq_self_of_inner hEq.symm] at hlim0
    linarith [hhopf yStar hEq.symm]
  · linarith [hpos yStar hgt]

private lemma exists_subseq_of_or {P₁ P₂ : ℕ → Prop} (h : ∀ k : ℕ, P₁ k ∨ P₂ k) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P₁ (φ k)) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P₂ (φ k)) := by
  classical
  by_cases hinf : ∀ n : ℕ, ∃ k ≥ n, P₁ k
  · left
    let φ : ℕ → ℕ := Nat.rec (hinf 0).choose fun _ a ↦ (hinf (a + 1)).choose
    have hφ_prop : ∀ k : ℕ, P₁ (φ k) := fun k ↦ by
      cases k with
      | zero => exact (hinf 0).choose_spec.2
      | succ k => exact (hinf (φ k + 1)).choose_spec.2
    exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hinf (φ k + 1)).choose_spec.1, hφ_prop⟩
  · right
    push Not at hinf
    obtain ⟨M, hM⟩ := hinf
    refine ⟨fun k ↦ k + M, fun a b hab ↦ Nat.add_lt_add_right hab M, fun k ↦ ?_⟩
    rcases h (k + M) with h1 | h2
    · exact False.elim (hM (k + M) (by omega) h1)
    · exact h2

private lemma exists_norm_ge_lt {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg_lim : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ^[N], R ≤ ‖z‖ → g z < ε := by
  have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hg_lim).eventually (Iio_mem_nhds hε)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1),
    fun z hz ↦ hR ((le_max_left R 1).trans hz)⟩

private lemma exists_uniform_decay_radius {N : ℕ} {μ₁ μ₂ β : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ : 0 < β)
    {u v : ℝ^[N] → ℝ} (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_pos : ∀ x : ℝ^[N], 0 < u x) (hv_pos : ∀ x : ℝ^[N], 0 < v x)
    (hu_lim : Tendsto u (cocompact ℝ^[N]) (𝓝 0))
    (hv_lim : Tendsto v (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ ε₀ R₁ δ₁ δ₂ R₀ : ℝ,
      0 < ε₀ ∧ (3 * (μ₁ + μ₂) + 3 * β) * ε₀ ^ 2 < 1 ∧
      0 < R₁ ∧ (∀ z : ℝ^[N], R₁ ≤ ‖z‖ → u z < ε₀ ∧ v z < ε₀) ∧
      0 < δ₁ ∧ (∀ z : ℝ^[N], ‖z‖ ≤ R₁ → δ₁ ≤ u z) ∧
      0 < δ₂ ∧ (∀ z : ℝ^[N], ‖z‖ ≤ R₁ → δ₂ ≤ v z) ∧
      R₁ ≤ R₀ ∧ (∀ z : ℝ^[N], R₀ ≤ ‖z‖ →
        u z < min δ₁ (min δ₂ ε₀) ∧ v z < min δ₁ (min δ₂ ε₀)) := by
  let c : ℝ := 3 * (μ₁ + μ₂) + 3 * β
  let ε₀ : ℝ := 1 / (c + 1)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hε₀_lt1 : ε₀ < 1 := by dsimp only [ε₀]; rw [div_lt_one (by linarith)]; linarith
  have hε₀_bound : c * ε₀ ^ 2 < 1 := by
    have hsq : ε₀ ^ 2 < ε₀ := by nlinarith
    have hcε : c * ε₀ < 1 := by
      dsimp only [ε₀]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
    nlinarith
  obtain ⟨Ru, hRu_pos, hRu⟩ := exists_norm_ge_lt hu_lim hε₀_pos
  obtain ⟨Rv, _, hRv⟩ := exists_norm_ge_lt hv_lim hε₀_pos
  let R₁ : ℝ := max Ru Rv
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hRu_pos (le_max_left _ _)
  have hR₁ : ∀ z : ℝ^[N], R₁ ≤ ‖z‖ → u z < ε₀ ∧ v z < ε₀ := fun z hz ↦
    ⟨hRu z ((le_max_left Ru Rv).trans hz), hRv z ((le_max_right Ru Rv).trans hz)⟩
  obtain ⟨x_u, _, hx_u_min⟩ := (isCompact_closedBall (0 : ℝ^[N]) R₁).exists_isMinOn
    (nonempty_closedBall.mpr hR₁_pos.le) hu_cd.continuous.continuousOn
  obtain ⟨x_v, _, hx_v_min⟩ := (isCompact_closedBall (0 : ℝ^[N]) R₁).exists_isMinOn
    (nonempty_closedBall.mpr hR₁_pos.le) hv_cd.continuous.continuousOn
  let δ : ℝ := min (u x_u) (min (v x_v) ε₀)
  have hδ_pos : 0 < δ := lt_min (hu_pos x_u) (lt_min (hv_pos x_v) hε₀_pos)
  obtain ⟨Ru', -, hRu'⟩ := exists_norm_ge_lt hu_lim hδ_pos
  obtain ⟨Rv', -, hRv'⟩ := exists_norm_ge_lt hv_lim hδ_pos
  refine ⟨ε₀, R₁, u x_u, v x_v, max R₁ (max Ru' Rv'), hε₀_pos, hε₀_bound, hR₁_pos, hR₁,
    hu_pos x_u, fun z hz ↦ hx_u_min (mem_closedBall_zero_iff.mpr hz),
    hv_pos x_v, fun z hz ↦ hx_v_min (mem_closedBall_zero_iff.mpr hz), le_max_left _ _,
    fun z hz ↦ ?_⟩
  have hmax : max Ru' Rv' ≤ ‖z‖ := (le_max_right R₁ _).trans hz
  exact ⟨hRu' z ((le_max_left Ru' Rv').trans hmax), hRv' z ((le_max_right Ru' Rv').trans hmax)⟩

private lemma min_lt_zero_of_not_and_nonneg {a b : ℝ} (h : ¬ (0 ≤ a ∧ 0 ≤ b)) : min a b < 0 := by
  rw [min_lt_iff]
  rcases not_and_or.mp h with h1 | h2
  · exact Or.inl (lt_of_not_ge h1)
  · exact Or.inr (lt_of_not_ge h2)

private lemma coupled_neg_min {N : ℕ} {μ₁ μ₂ β : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ : 0 < β)
    {u v : ℝ^[N] → ℝ} (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_pos : ∀ x : ℝ^[N], 0 < u x) (hv_pos : ∀ x : ℝ^[N], 0 < v x)
    (hu_pde : ∀ x : ℝ^[N], -Δ u x + u x = μ₁ * u x ^ 3 + β * u x * v x ^ 2)
    (hv_pde : ∀ x : ℝ^[N], -Δ v x + v x = μ₂ * v x ^ 3 + β * u x ^ 2 * v x)
    (hu_lim : Tendsto u (cocompact ℝ^[N]) (𝓝 0)) (hv_lim : Tendsto v (cocompact ℝ^[N]) (𝓝 0))
    {ε₀ R₁ δ₁ δ₂ R₀ : ℝ} (hε₀_bound : (3 * (μ₁ + μ₂) + 3 * β) * ε₀ ^ 2 < 1)
    (hR₁ : ∀ z : ℝ^[N], R₁ ≤ ‖z‖ → u z < ε₀ ∧ v z < ε₀)
    (hδ₁ : ∀ z : ℝ^[N], ‖z‖ ≤ R₁ → δ₁ ≤ u z) (hδ₂ : ∀ z : ℝ^[N], ‖z‖ ≤ R₁ → δ₂ ≤ v z)
    (hR₀ : ∀ z : ℝ^[N], R₀ ≤ ‖z‖ → u z < min δ₁ (min δ₂ ε₀) ∧ v z < min δ₁ (min δ₂ ε₀))
    {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ) :
    (∃ x : ℝ^[N], lam < ⟪x, e⟫_ℝ ∧
      min (u (reflect e lam x) - u x) (v (reflect e lam x) - v x) < 0) →
    ∃ y : ℝ^[N], lam < ⟪y, e⟫_ℝ ∧ ‖y‖ < R₀ ∧
      (((u (reflect e lam y) - u y < 0) ∧
          fderiv ℝ (fun z ↦ u (reflect e lam z) - u z) y e = 0) ∨
        ((v (reflect e lam y) - v y < 0) ∧
          fderiv ℝ (fun z ↦ v (reflect e lam z) - v z) y e = 0)) := by
  rintro ⟨x₁, hx₁_mem, hx₁_neg⟩
  let w₁ : ℝ^[N] → ℝ := fun z ↦ u (reflect e lam z) - u z
  let w₂ : ℝ^[N] → ℝ := fun z ↦ v (reflect e lam z) - v z
  let m : ℝ^[N] → ℝ := fun z ↦ min (w₁ z) (w₂ z)
  have hw₁_cd : ContDiff ℝ 2 w₁ := (hu_cd.comp (contDiff_reflect he lam)).sub hu_cd
  have hw₂_cd : ContDiff ℝ 2 w₂ := (hv_cd.comp (contDiff_reflect he lam)).sub hv_cd
  have hm_lim : Tendsto m (cocompact ℝ^[N]) (𝓝 0) := by
    simpa only [min_self] using
      (reflDiff_tendsto_cocompact he lam hu_lim).min (reflDiff_tendsto_cocompact he lam hv_lim)
  let ε : ℝ := -(m x₁) / 2
  have hev := (cobounded_eq_cocompact (α := ℝ^[N]) ▸ hm_lim).eventually
    (Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε by dsimp only [ε]; linarith))
  obtain ⟨Rtail, -, hRtail⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  let R : ℝ := max (Rtail + 1) (‖x₁‖ + 1)
  let K : Set ℝ^[N] := closedBall (0 : ℝ^[N]) R ∩ {x : ℝ^[N] | lam ≤ ⟪x, e⟫_ℝ}
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℝ^[N]) R).inter_right
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have hx₁K : x₁ ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr (le_trans (by linarith) (le_max_right _ _)), hx₁_mem.le⟩
  obtain ⟨y, hyK, hy_min⟩ :=
    hK_comp.exists_isMinOn ⟨x₁, hx₁K⟩ (hw₁_cd.continuous.min hw₂_cd.continuous).continuousOn
  have hmy_neg : m y < 0 := (hy_min hx₁K).trans_lt hx₁_neg
  have hy_norm_lt : ‖y‖ < R := by
    by_contra hge; push Not at hge
    have hlt : Rtail < ‖y‖ := lt_of_lt_of_le (by linarith [le_max_left (Rtail + 1) (‖x₁‖ + 1)]) hge
    have hlow : -ε < m y := (abs_lt.mp (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hRtail hlt.le : |m y| < ε)).1
    have hle : m y ≤ m x₁ := hy_min hx₁K
    dsimp only [ε] at hlow; linarith
  have hy_mem : lam < ⟪y, e⟫_ℝ := by
    rcases eq_or_lt_of_le (show lam ≤ ⟪y, e⟫_ℝ from hyK.2) with hEq | hlt
    · exfalso; have hm0 : m y = 0 := by simp [m, w₁, w₂, reflect_eq_self_of_inner hEq.symm]
      linarith
    · exact hlt
  have hU_open : IsOpen (ball (0 : ℝ^[N]) R ∩ {x : ℝ^[N] | lam < ⟪x, e⟫_ℝ}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  have hy_locMin_m : IsLocalMin m y := by
    refine Filter.eventually_of_mem
      (hU_open.mem_nhds ⟨mem_ball_zero_iff.mpr hy_norm_lt, hy_mem⟩) fun z hz ↦ ?_
    exact hy_min ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz.1).le,
      show lam ≤ ⟪z, e⟫_ℝ from le_of_lt hz.2⟩
  have hδ_ε₀ : min δ₁ (min δ₂ ε₀) ≤ ε₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_δ₁ : min δ₁ (min δ₂ ε₀) ≤ δ₁ := min_le_left _ _
  have hδ_δ₂ : min δ₁ (min δ₂ ε₀) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  rcases le_total (w₁ y) (w₂ y) with h12 | h21
  · have hw₁_neg : w₁ y < 0 := by rwa [show m y = w₁ y from min_eq_left h12] at hmy_neg
    have hy_locMin₁ : IsLocalMin w₁ y :=
      hy_locMin_m.mono fun z hz ↦ (min_eq_left h12).symm.trans_le (hz.trans (min_le_left _ _))
    have hy_fd₁ : fderiv ℝ w₁ y e = 0 := by rw [hy_locMin₁.fderiv_eq_zero, zero_apply]
    have hy_lt_R₀ : ‖y‖ < R₀ := by
      by_contra hge; push Not at hge; obtain ⟨huy, hvy⟩ := hR₀ y hge
      exact not_isLocalMin_outside_R₀ he lam hμ₁ hβ hu_cd hu_pos hv_pos hu_pde
        (by nlinarith [sq_nonneg ε₀]) hR₁ hδ₁ (huy.trans_le hδ_δ₁) (huy.trans_le hδ_ε₀)
        (hvy.trans_le hδ_ε₀) hw₁_neg h12 hy_locMin₁
    exact ⟨y, hy_mem, hy_lt_R₀, Or.inl ⟨hw₁_neg, hy_fd₁⟩⟩
  · have hw₂_neg : w₂ y < 0 := by rwa [show m y = w₂ y from min_eq_right h21] at hmy_neg
    have hy_locMin₂ : IsLocalMin w₂ y :=
      hy_locMin_m.mono fun z hz ↦ (min_eq_right h21).symm.trans_le (hz.trans (min_le_right _ _))
    have hy_fd₂ : fderiv ℝ w₂ y e = 0 := by rw [hy_locMin₂.fderiv_eq_zero, zero_apply]
    have hy_lt_R₀ : ‖y‖ < R₀ := by
      by_contra hge; push Not at hge; obtain ⟨huy, hvy⟩ := hR₀ y hge
      have hv_pde' : ∀ z : ℝ^[N], -Δ v z + v z = μ₂ * v z ^ 3 + β * v z * u z ^ 2 := fun z ↦ by
        linear_combination (norm := ring) hv_pde z
      exact not_isLocalMin_outside_R₀ he lam hμ₂ hβ hv_cd hv_pos hu_pos hv_pde'
        (by nlinarith [sq_nonneg ε₀]) (fun z hz ↦ (hR₁ z hz).symm) hδ₂ (hvy.trans_le hδ_δ₂)
        (hvy.trans_le hδ_ε₀) (huy.trans_le hδ_ε₀) hw₂_neg h21 hy_locMin₂
    exact ⟨y, hy_mem, hy_lt_R₀, Or.inr ⟨hw₂_neg, hy_fd₂⟩⟩

private lemma coupled_dichot {N : ℕ} {μ₁ μ₂ β : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ : 0 < β)
    {u v : ℝ^[N] → ℝ} (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_pos : ∀ x : ℝ^[N], 0 < u x) (hv_pos : ∀ x : ℝ^[N], 0 < v x)
    (hu_pde : ∀ x : ℝ^[N], -Δ u x + u x = μ₁ * u x ^ 3 + β * u x * v x ^ 2)
    (hv_pde : ∀ x : ℝ^[N], -Δ v x + v x = μ₂ * v x ^ 3 + β * u x ^ 2 * v x)
    {e : ℝ^[N]} (he : ‖e‖ = 1) (lam : ℝ)
    (hnn : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ →
      0 ≤ u (reflect e lam x) - u x ∧ 0 ≤ v (reflect e lam x) - v x) :
    (∀ x : ℝ^[N], u (reflect e lam x) = u x ∧ v (reflect e lam x) = v x) ∨
      ((∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ →
          0 < u (reflect e lam x) - u x ∧ 0 < v (reflect e lam x) - v x) ∧
        ∀ x₀ : ℝ^[N], ⟪x₀, e⟫_ℝ = lam → fderiv ℝ u x₀ e < 0 ∧ fderiv ℝ v x₀ e < 0) := by
  let w₁ : ℝ^[N] → ℝ := fun z ↦ u (reflect e lam z) - u z
  let w₂ : ℝ^[N] → ℝ := fun z ↦ v (reflect e lam z) - v z
  have hw₁_cd : ContDiff ℝ 2 w₁ := (hu_cd.comp (contDiff_reflect he lam)).sub hu_cd
  have hw₂_cd : ContDiff ℝ 2 w₂ := (hv_cd.comp (contDiff_reflect he lam)).sub hv_cd
  have hv_pde' : ∀ z : ℝ^[N], -Δ v z + v z = μ₂ * v z ^ 3 + β * v z * u z ^ 2 := fun z ↦ by
    linear_combination (norm := ring) hv_pde z
  have hsuper₁ : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → Δ w₁ x ≤ 1 * w₁ x := fun x hx ↦
    laplacian_le_reflDiff_of_nonneg he lam hμ₁.le hβ.le hu_cd hu_pos hv_pos hu_pde
      (hnn x hx).1 (hnn x hx).2
  have hsuper₂ : ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → Δ w₂ x ≤ 1 * w₂ x := fun x hx ↦
    laplacian_le_reflDiff_of_nonneg he lam hμ₂.le hβ.le hv_cd hv_pos hu_pos hv_pde'
      (hnn x hx).2 (hnn x hx).1
  rcases eqOn_zero_or_pos_on_Hset lam hw₁_cd (fun x hx ↦ (hnn x hx).1) hsuper₁ with
    hzero₁ | hpos₁
  · left
    have hzero₂ := eqOn_zero_other_of_eqOn_zero he lam hβ hu_cd hu_pos hv_pos hu_pde hzero₁
    exact fun x ↦ ⟨eq_of_reflDiff_eq_zero_on_Hset he lam hzero₁ x,
      eq_of_reflDiff_eq_zero_on_Hset he lam hzero₂ x⟩
  · rcases eqOn_zero_or_pos_on_Hset lam hw₂_cd (fun x hx ↦ (hnn x hx).2) hsuper₂ with
      hzero₂ | hpos₂
    · left
      have hzero₁ := eqOn_zero_other_of_eqOn_zero he lam hβ hv_cd hv_pos hu_pos hv_pde' hzero₂
      exact fun x ↦ ⟨eq_of_reflDiff_eq_zero_on_Hset he lam hzero₁ x,
        eq_of_reflDiff_eq_zero_on_Hset he lam hzero₂ x⟩
    · right
      have hhopf₁ := hopf_of_pos_on_Hset he lam hu_cd (fun x hx ↦ (hnn x hx).1) hpos₁ hsuper₁
      have hhopf₂ := hopf_of_pos_on_Hset he lam hv_cd (fun x hx ↦ (hnn x hx).2) hpos₂ hsuper₂
      exact ⟨fun x hx ↦ ⟨hpos₁ x hx, hpos₂ x hx⟩, fun x₀ hx₀ ↦ ⟨hhopf₁ x₀ hx₀, hhopf₂ x₀ hx₀⟩⟩

private lemma coupled_movingPlanes_direction {N : ℕ} {μ₁ μ₂ β : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ : 0 < β)
    {u v : ℝ^[N] → ℝ} (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_pos : ∀ x : ℝ^[N], 0 < u x) (hv_pos : ∀ x : ℝ^[N], 0 < v x)
    (hu_pde : ∀ x : ℝ^[N], -Δ u x + u x = μ₁ * u x ^ 3 + β * u x * v x ^ 2)
    (hv_pde : ∀ x : ℝ^[N], -Δ v x + v x = μ₂ * v x ^ 3 + β * u x ^ 2 * v x)
    (hu_lim : Tendsto u (cocompact ℝ^[N]) (𝓝 0)) (hv_lim : Tendsto v (cocompact ℝ^[N]) (𝓝 0))
    {e : ℝ^[N]} (he : ‖e‖ = 1) :
    ∃ lam₀ : ℝ,
      (∀ x : ℝ^[N], u (reflect e lam₀ x) = u x ∧ v (reflect e lam₀ x) = v x) ∧
      (∀ x : ℝ^[N], lam₀ < ⟪x, e⟫_ℝ → fderiv ℝ u x e < 0 ∧ fderiv ℝ v x e < 0) ∧
      (∀ x : ℝ^[N], ⟪x, e⟫_ℝ < lam₀ → 0 < fderiv ℝ u x e ∧ 0 < fderiv ℝ v x e) := by
  let w₁ : ℝ → ℝ^[N] → ℝ := fun lam x ↦ u (reflect e lam x) - u x
  let w₂ : ℝ → ℝ^[N] → ℝ := fun lam x ↦ v (reflect e lam x) - v x
  obtain ⟨ε₀, R₁, δ₁, δ₂, R₀, _, hε₀_bound, _, hR₁, _, hδ₁, _, hδ₂, _, hR₀⟩ :=
    exists_uniform_decay_radius hμ₁ hμ₂ hβ hu_cd hv_cd hu_pos hv_pos hu_lim hv_lim
  have hneg_min' := coupled_neg_min hμ₁ hμ₂ hβ hu_cd hv_cd hu_pos hv_pos hu_pde hv_pde hu_lim
    hv_lim hε₀_bound hR₁ hδ₁ hδ₂ hR₀ he
  let Λ : Set ℝ :=
    {μ : ℝ | ∀ lam ≥ μ, ∀ x : ℝ^[N], lam < ⟪x, e⟫_ℝ → 0 ≤ w₁ lam x ∧ 0 ≤ w₂ lam x}
  have hR₀_mem : R₀ ∈ Λ := by
    intro lam hlam x hx; by_contra hneg
    obtain ⟨y, hy_mem, hy_lt, _⟩ := hneg_min' lam ⟨x, hx, min_lt_zero_of_not_and_nonneg hneg⟩
    have hcs : ⟪y, e⟫_ℝ ≤ ‖y‖ * ‖e‖ := real_inner_le_norm y e
    rw [he, mul_one] at hcs; linarith
  have hΛ_bdd : BddBelow Λ := by
    obtain ⟨Ru, -, hRu⟩ := exists_norm_ge_lt hu_lim (hu_pos 0)
    refine ⟨-(max Ru 1) / 2 - 1, fun μ hμ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hmax_pos : 0 < max Ru 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h0_mem : μ < ⟪(0 : ℝ^[N]), e⟫_ℝ := by rw [inner_zero_left]; linarith
    have hnorm0 : Ru ≤ ‖reflect e μ 0‖ := by
      have href0 : reflect e μ 0 = (2 * μ) • e := by simp [reflect]
      rw [href0, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
        abs_of_neg (by linarith)]
      linarith [le_max_left Ru 1]
    have hu_lt : u (reflect e μ 0) < u 0 := hRu (reflect e μ 0) hnorm0
    have hnn := (hμ μ le_rfl 0 h0_mem).1; dsimp only [w₁] at hnn; linarith
  let lam₀ : ℝ := sInf Λ
  have hlam₀_nn : ∀ x : ℝ^[N], lam₀ < ⟪x, e⟫_ℝ → 0 ≤ w₁ lam₀ x ∧ 0 ≤ w₂ lam₀ x := fun x hx ↦ by
    have hseq : ∀ n : ℕ, ∃ μ ∈ Λ, μ < lam₀ + 1 / (n + 1 : ℝ) ∧ μ < ⟪x, e⟫_ℝ := fun n ↦ by
      have hpos : 0 < min (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - lam₀) :=
        lt_min (div_pos zero_lt_one (Nat.cast_add_one_pos n)) (sub_pos.mpr hx)
      obtain ⟨μ, hμΛ, hμlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ (lt_add_of_pos_right lam₀ hpos)
      exact ⟨μ, hμΛ, by linarith [min_le_left (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - lam₀)],
        by linarith [min_le_right (1 / (n + 1 : ℝ)) (⟪x, e⟫_ℝ - lam₀)]⟩
    let μs : ℕ → ℝ := fun n ↦ (hseq n).choose
    have hμ_tendsto : Tendsto μs atTop (𝓝 lam₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := lam₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ csInf_le hΛ_bdd (hseq n).choose_spec.1) (fun n ↦ (hseq n).choose_spec.2.1.le)
    exact ⟨ge_of_tendsto (((reflDiff_continuous_lam e hu_cd.continuous x).tendsto lam₀).comp
        hμ_tendsto) (Eventually.of_forall fun n ↦
          ((hseq n).choose_spec.1 (μs n) le_rfl x (hseq n).choose_spec.2.2).1),
      ge_of_tendsto (((reflDiff_continuous_lam e hv_cd.continuous x).tendsto lam₀).comp
        hμ_tendsto) (Eventually.of_forall fun n ↦
          ((hseq n).choose_spec.1 (μs n) le_rfl x (hseq n).choose_spec.2.2).2)⟩
  have hsymm : ∀ x : ℝ^[N], u (reflect e lam₀ x) = u x ∧ v (reflect e lam₀ x) = v x := by
    rcases coupled_dichot hμ₁ hμ₂ hβ hu_cd hv_cd hu_pos hv_pos hu_pde hv_pde he lam₀ hlam₀_nn with
      hsym | ⟨hpos, hhopf⟩
    · exact hsym
    · exfalso
      have hfail : ∀ k : ℕ, ∃ μ : ℝ, lam₀ - 1 / (k + 1 : ℝ) ≤ μ ∧ μ < lam₀ ∧
          ∃ x : ℝ^[N], μ < ⟪x, e⟫_ℝ ∧ min (w₁ μ x) (w₂ μ x) < 0 := fun k ↦ by
        have hnot : lam₀ - 1 / (k + 1 : ℝ) ∉ Λ := fun hmem ↦ by
          have hle := csInf_le hΛ_bdd hmem
          have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
          linarith
        simp only [Λ, mem_ofPred_eq, not_forall] at hnot
        obtain ⟨μ, hμge, x, hx, hneg⟩ := hnot
        have hμlt : μ < lam₀ := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact hneg (hlam₀_nn x hx)
          · obtain ⟨ν, hνΛ, hνlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ hgt
            exact hneg (hνΛ μ hνlt.le x hx)
        exact ⟨μ, hμge, hμlt, x, hx, min_lt_zero_of_not_and_nonneg hneg⟩
      let μk : ℕ → ℝ := fun k ↦ (hfail k).choose
      have hμ_lim : Tendsto μk atTop (𝓝 lam₀) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using
            (tendsto_const_nhds (x := lam₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
          tendsto_const_nhds (fun k ↦ (hfail k).choose_spec.1)
          (fun k ↦ (hfail k).choose_spec.2.1.le)
      let hy_ex (k : ℕ) := hneg_min' (μk k) (hfail k).choose_spec.2.2
      rcases exists_subseq_of_or (fun k ↦ (hy_ex k).choose_spec.2.2) with
        ⟨ψ, hψ_mono, hψ⟩ | ⟨ψ, hψ_mono, hψ⟩
      · exact false_of_subseq_branch he hu_cd hψ_mono hμ_lim
          (fun k ↦ (hy_ex k).choose_spec.2.1) (fun k ↦ (hy_ex k).choose_spec.1)
          (fun k ↦ (hψ k).1.le) (fun k ↦ (hψ k).2)
          (fun x hx ↦ (hpos x hx).1) (fun x₀ hx₀ ↦ (hhopf x₀ hx₀).1)
      · exact false_of_subseq_branch he hv_cd hψ_mono hμ_lim
          (fun k ↦ (hy_ex k).choose_spec.2.1) (fun k ↦ (hy_ex k).choose_spec.1)
          (fun k ↦ (hψ k).1.le) (fun k ↦ (hψ k).2)
          (fun x hx ↦ (hpos x hx).2) (fun x₀ hx₀ ↦ (hhopf x₀ hx₀).2)
  have hgt_neg : ∀ x : ℝ^[N], lam₀ < ⟪x, e⟫_ℝ →
      fderiv ℝ u x e < 0 ∧ fderiv ℝ v x e < 0 := fun x hx ↦ by
    let lam : ℝ := ⟪x, e⟫_ℝ
    obtain ⟨ν, hνΛ, hνlt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀_mem⟩ hx
    rcases coupled_dichot hμ₁ hμ₂ hβ hu_cd hv_cd hu_pos hv_pos hu_pde hv_pde he lam
      (hνΛ lam hνlt.le) with hsym_lam | ⟨_, hhopf_lam⟩
    · exfalso
      let d : ℝ := 2 * (lam - lam₀)
      have hd_pos : 0 < d := by dsimp only [d]; linarith
      have hshift : ∀ z : ℝ^[N], u (z + d • e) = u z := fun z ↦ by
        have hcomp : reflect e lam (reflect e lam₀ z) = z + d • e := by
          dsimp only [reflect, d]
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, add_assoc, ← add_smul]
          congr 2; ring
        rw [← hcomp, (hsym_lam _).1, (hsymm z).1]
      have hper : ∀ k : ℕ, u ((k : ℝ) • (d • e)) = u 0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, hshift, ih]
      obtain ⟨R, -, hR⟩ := exists_norm_ge_lt hu_lim (hu_pos 0)
      obtain ⟨k, hk⟩ := exists_nat_gt (R / d)
      have hnorm_k : R ≤ ‖(k : ℝ) • (d • e)‖ := by
        rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hd_pos]
        exact ((div_lt_iff₀ hd_pos).mp hk).le
      linarith [hR _ hnorm_k, hper k]
    · exact hhopf_lam x rfl
  refine ⟨lam₀, hsymm, hgt_neg, fun x hx ↦ ?_⟩
  have href_gt : lam₀ < ⟪reflect e lam₀ x, e⟫_ℝ := by rw [inner_reflect he]; linarith
  have h1u : fderiv ℝ (fun z ↦ u (reflect e lam₀ z)) x e = fderiv ℝ u x e := by
    rw [show (fun z ↦ u (reflect e lam₀ z)) = u from funext fun z ↦ (hsymm z).1]
  have h1v : fderiv ℝ (fun z ↦ v (reflect e lam₀ z)) x e = fderiv ℝ v x e := by
    rw [show (fun z ↦ v (reflect e lam₀ z)) = v from funext fun z ↦ (hsymm z).2]
  rw [fderiv_comp_reflect_apply he lam₀ hu_cd x] at h1u
  rw [fderiv_comp_reflect_apply he lam₀ hv_cd x] at h1v
  have hneg := hgt_neg (reflect e lam₀ x) href_gt
  exact ⟨by linarith [hneg.1], by linarith [hneg.2]⟩

private lemma exists_global_max {N : ℕ} {g : ℝ^[N] → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ x : ℝ^[N], 0 < g x) (hg_lim : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ x₀ : ℝ^[N], ∀ x : ℝ^[N], g x ≤ g x₀ := by
  obtain ⟨R, hR_pos, hR⟩ := exists_norm_ge_lt hg_lim (hg_pos 0)
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : ℝ^[N]) R).exists_isMaxOn
    (nonempty_closedBall.mpr hR_pos.le) hg_cont.continuousOn
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact hx₀ (mem_closedBall_zero_iff.mpr hx)
  · push Not at hx
    exact (hR x hx.le).le.trans (hx₀ (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)))

private lemma radial_profile_of_symm {N : ℕ} {x₀ e₀ : ℝ^[N]} (he₀ : ‖e₀‖ = 1)
    {g : ℝ^[N] → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_pos : ∀ x : ℝ^[N], 0 < g x)
    (hsymm : ∀ e : ℝ^[N], ‖e‖ = 1 →
      (∀ x : ℝ^[N], g (reflect e ⟪x₀, e⟫_ℝ x) = g x) ∧
      (∀ x : ℝ^[N], ⟪x₀, e⟫_ℝ < ⟪x, e⟫_ℝ → fderiv ℝ g x e < 0)) :
    ContDiff ℝ 2 (fun r : ℝ ↦ g (r • e₀ + x₀)) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < g (r • e₀ + x₀)) ∧
      StrictAntiOn (fun r : ℝ ↦ g (r • e₀ + x₀)) (Ici 0) ∧
      (∀ x : ℝ^[N], g x = g (‖x - x₀‖ • e₀ + x₀)) := by
  let h : ℝ^[N] → ℝ := fun z ↦ g (z + x₀)
  have hh_rad : ∀ x₁ x₂ : ℝ^[N], ‖x₁‖ = ‖x₂‖ → h x₁ = h x₂ := fun x₁ x₂ hnorm ↦ by
    by_cases heq : x₁ = x₂
    · rw [heq]
    · have hne : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      let e : ℝ^[N] := ‖x₁ - x₂‖⁻¹ • (x₁ - x₂)
      have he : ‖e‖ = 1 := by
        dsimp only [e]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr heq))), inv_mul_cancel₀ hne]
      have href : reflectVec e x₁ = x₂ := by
        have h2in : 2 * ⟪x₁, x₁ - x₂⟫_ℝ = ‖x₁ - x₂‖ ^ 2 := by
          have h1 := norm_sub_sq_real x₁ x₂
          have h2 : ⟪x₁, x₁ - x₂⟫_ℝ = ‖x₁‖ ^ 2 - ⟪x₁, x₂⟫_ℝ := by
            rw [inner_sub_right, real_inner_self_eq_norm_sq]
          rw [hnorm] at h1 h2; linarith
        dsimp only [reflectVec, e]
        rw [real_inner_smul_right, smul_smul,
          show 2 * (‖x₁ - x₂‖⁻¹ * ⟪x₁, x₁ - x₂⟫_ℝ) * ‖x₁ - x₂‖⁻¹ =
            (2 * ⟪x₁, x₁ - x₂⟫_ℝ) * (‖x₁ - x₂‖⁻¹ * ‖x₁ - x₂‖⁻¹) by ring,
          h2in, show ‖x₁ - x₂‖ ^ 2 * (‖x₁ - x₂‖⁻¹ * ‖x₁ - x₂‖⁻¹) = 1 by field_simp [hne],
          one_smul, sub_sub_cancel]
      have h1 : reflectVec e x₁ + x₀ = reflect e ⟪x₀, e⟫_ℝ (x₁ + x₀) := by
        dsimp only [reflectVec, reflect]
        rw [inner_add_left, sub_add_cancel_right, mul_neg, neg_smul, sub_eq_add_neg,
          add_right_comm]
      dsimp only [h]; rw [← href, h1, (hsymm e he).1]
  let gRad : ℝ → ℝ := fun r ↦ g (r • e₀ + x₀)
  have hgRad_cd : ContDiff ℝ 2 gRad :=
    hg_cd.comp ((contDiff_id.smul contDiff_const).add contDiff_const)
  have hgRad_anti : StrictAntiOn gRad (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hgRad_cd.continuous.continuousOn fun r hr ↦ ?_
    have hrpos : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    have hray : HasDerivAt (fun s : ℝ ↦ s • e₀ + x₀) e₀ r :=
      (((hasDerivAt_id' r).smul_const e₀).add_const x₀).congr_deriv (one_smul ℝ e₀)
    have hder : HasDerivAt gRad (fderiv ℝ g (r • e₀ + x₀) e₀) r :=
      (hg_cd.differentiable (by norm_num) (r • e₀ + x₀)).hasFDerivAt.comp_hasDerivAt r hray
    rw [hder.deriv]
    refine (hsymm e₀ he₀).2 (r • e₀ + x₀) ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
    linarith
  have hgRad_rep : ∀ x : ℝ^[N], g x = gRad ‖x - x₀‖ := fun x ↦ by
    have hnorm : ‖x - x₀‖ = ‖‖x - x₀‖ • e₀‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa only [h, gRad, sub_add_cancel] using hh_rad (x - x₀) (‖x - x₀‖ • e₀) hnorm
  exact ⟨hgRad_cd, fun r _ ↦ hg_pos _, hgRad_anti, hgRad_rep⟩

/-- **Moving-planes radial symmetry and strict radial decrease** for positive decaying $C^2$
solutions $(u, v)$ of the equal-frequency cooperative cubic Schrödinger system
$-\Delta u + u = \mu_1 u^3 + \beta u v^2$, $-\Delta v + v = \mu_2 v^3 + \beta u^2 v$ on
$\mathbb{R}^N$ ($N \ge 2$, $\mu_1, \mu_2, \beta > 0$): both components are radially symmetric and
strictly radially decreasing about a common center $x_0 \in \mathbb{R}^N$, with $C^2$ positive
radial profiles. -/
theorem coupled_movingPlanes_radial (N : ℕ) (hN : 2 ≤ N) (μ₁ μ₂ β : ℝ)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ : 0 < β)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_pos : ∀ x : EuclideanSpace ℝ (Fin N), 0 < u x)
    (hv_pos : ∀ x : EuclideanSpace ℝ (Fin N), 0 < v x)
    (hu_pde : ∀ x : EuclideanSpace ℝ (Fin N),
      -Δ u x + u x = μ₁ * u x ^ 3 + β * u x * v x ^ 2)
    (hv_pde : ∀ x : EuclideanSpace ℝ (Fin N),
      -Δ v x + v x = μ₂ * v x ^ 3 + β * u x ^ 2 * v x)
    (hu_lim : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0))
    (hv_lim : Tendsto v (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin N)) (uRad vRad : ℝ → ℝ),
      ContDiff ℝ 2 uRad ∧ ContDiff ℝ 2 vRad ∧
      (∀ r : ℝ, 0 ≤ r → 0 < uRad r ∧ 0 < vRad r) ∧
      StrictAntiOn uRad (Set.Ici 0) ∧ StrictAntiOn vRad (Set.Ici 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), u x = uRad ‖x - x₀‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), v x = vRad ‖x - x₀‖) := by
  obtain ⟨x₀, hx₀_max⟩ := exists_global_max hu_cd.continuous hu_pos hu_lim
  have hx₀_fderiv : fderiv ℝ u x₀ = 0 := IsLocalMax.fderiv_eq_zero (Eventually.of_forall hx₀_max)
  have hsymm_dir : ∀ e : ℝ^[N], ‖e‖ = 1 →
      (∀ x : ℝ^[N], u (reflect e ⟪x₀, e⟫_ℝ x) = u x ∧ v (reflect e ⟪x₀, e⟫_ℝ x) = v x) ∧
      (∀ x : ℝ^[N], ⟪x₀, e⟫_ℝ < ⟪x, e⟫_ℝ → fderiv ℝ u x e < 0 ∧ fderiv ℝ v x e < 0) := by
    intro e he
    obtain ⟨lam₀, hsym, hneg, hpos⟩ := coupled_movingPlanes_direction
      hμ₁ hμ₂ hβ hu_cd hv_cd hu_pos hv_pos hu_pde hv_pde hu_lim hv_lim he
    have hlam_eq : lam₀ = ⟪x₀, e⟫_ℝ := by
      rcases lt_trichotomy lam₀ ⟪x₀, e⟫_ℝ with hlt | hEq | hgt
      · exfalso; have hlt0 := (hneg x₀ hlt).1
        rw [hx₀_fderiv, zero_apply] at hlt0; exact lt_irrefl 0 hlt0
      · exact hEq
      · exfalso; have hgt0 := (hpos x₀ hgt).1
        rw [hx₀_fderiv, zero_apply] at hgt0; exact lt_irrefl 0 hgt0
    rw [← hlam_eq]; exact ⟨hsym, hneg⟩
  let e₀ : ℝ^[N] := EuclideanSpace.basisFun (Fin N) ℝ ⟨0, by omega⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨huRad_cd, huRad_pos, huRad_anti, huRad_rep⟩ :=
    radial_profile_of_symm he₀ hu_cd hu_pos fun e he ↦
      ⟨fun x ↦ ((hsymm_dir e he).1 x).1, fun x hx ↦ ((hsymm_dir e he).2 x hx).1⟩
  obtain ⟨hvRad_cd, hvRad_pos, hvRad_anti, hvRad_rep⟩ :=
    radial_profile_of_symm he₀ hv_cd hv_pos fun e he ↦
      ⟨fun x ↦ ((hsymm_dir e he).1 x).2, fun x hx ↦ ((hsymm_dir e he).2 x hx).2⟩
  exact ⟨x₀, fun r ↦ u (r • e₀ + x₀), fun r ↦ v (r • e₀ + x₀), huRad_cd, hvRad_cd,
    fun r hr ↦ ⟨huRad_pos r hr, hvRad_pos r hr⟩, huRad_anti, hvRad_anti, huRad_rep, hvRad_rep⟩

end MovingPlanes

end Papers.arxiv_2607_28279

end
end
