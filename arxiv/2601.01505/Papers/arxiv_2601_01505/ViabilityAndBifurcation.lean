module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ioffredi, Stefano Marmi, Matteo
   Tanzi, "Chaos and Synchronization in Financial Leverages Dynamics: Modeling Systemic Risk
   with Coupled Unimodal Maps", arXiv:2601.01505 (v2), https://arxiv.org/abs/2601.01505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2601_01505.RandomFixedPoint

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Open-Rectangle Viability, Misiurewicz Parameter, and Period-Doubling Bifurcation

This module formalizes three analytical results from Ioffredi, Marmi, and Tanzi
(`arXiv:2601.01505v2`, `main.tex` and `anc/Supplementary_Material.pdf`):

1. **Open-rectangle containment in $\mathcal{V}$ near the diagonal (`main.tex`, line 456;
   `anc/Supplementary_Material.pdf`, §2.1)**:
   `viableSet_contains_open_rect_near_diag` proves that whenever `singleMap p ω₀` maps a
   compact subinterval $[a, b] \subset (1, 1 + \gamma)$ strictly into $(a, b)$ for some
   $\omega_0 \in [0, 1)$, there exist $\delta > 0$ and $r > 0$ (uniform across convex weights
   $\pi_1, \pi_2 \ge 0$, $\pi_1 + \pi_2 = 1$) such that $((a+b)/2 - r, (a+b)/2 + r)^2 \subseteq
   \mathcal{V}$ whenever $\omega_1, \omega_2 \in [0, 1]$ satisfy $|\omega_i - \omega_0| < \delta$.
   `stdParams_viableSet_open_rect_of_mem` instantiates this across $\omega_0 \in [3/10, 9/10]$.
2. **Misiurewicz parameter existence (`main.tex`, line 239; `anc/Supplementary_Material.pdf`,
   Theorem 5, hypothesis H5)**:
   `stdParams_exists_misiurewicz_param` proves $\exists \omega^\star \in (0.44, 0.45)$ such that
   $T_{\omega^\star}^3(x_*(\omega^\star)) = \phi_T$, while `stdParams_fixedPt_deriv_lt_neg_one`
   verifies $T_\omega'(\phi_T) < -1$ for $\omega \le 0.45$.
3. **Exact Jacobian at $(\phi_T, \phi_T)$ and period-doubling eigenvalue crossing
   (`anc/Supplementary_Material.pdf`, §2.3.3, Theorem 10)**:
   `fixedPtJacobianMat` and `twoBankStep_fixedPt_hasFDerivAt` give the exact Fréchet derivative
   at $(\phi_T, \phi_T)$, `fixedPtJacobianDet_eq` proves the determinant cancellation,
   `exists_periodDoubling_eigenvalue_bifurcation` locates $\pi_1 \in (0, 1)$ with
   $1 + \mathrm{tr}(J) + \det(J) = 0$ (eigenvalue $-1$ via
   `fixedPtJacobianMat_neg_one_eigenvector`), and
   `stdParams_periodDoubling_bifurcation_witness` exhibits this at $(\omega_1, \omega_2) =
   (4/5, 3/5)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.01505v2`, lines 239 and
456) and `anc/Supplementary_Material.pdf` (§2.1, pp. 2–3;
Theorem 5 H5, pp. 21–23; §2.3.3 Theorem 10, pp. 30–31).

## Formalization notes

- In `anc/Supplementary_Material.pdf` (p. 23, H5), the sign at $\omega = 0.45$ is printed with
  $< 0$ instead of $> 0$; the true inequality is $\phi_T < T_{0.45}^3(x_*(0.45))$.
- In `anc/Supplementary_Material.pdf` (pp. 30–31, §2.3.3), the $(1,1)$ Jacobian entry printed
  $(1 - \omega_2)$ for $(1 - \omega_1)$, the determinant display kept cancelling
  $\pm \pi_1(1 - \pi_1)$ terms (`fixedPtJacobianDet_eq`), and the period-doubling eigenvalue
  crossing condition $\det(-I - J) = 0$ is $1 + \mathrm{tr}(J) + \det(J) = 0$ rather than
  $1 + \det(J) = 0$.
-/

namespace Papers.arxiv_2601_01505

open Filter Topology

public section

/-! ### Part A: Open-Rectangle Containment in $\mathcal{V}$ near the Diagonal -/

private noncomputable def stepMap3 (p : ModelParams) (w u y : ℝ) : ℝ :=
  (w / u ^ 2 + (1 - w) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2) ^
    (-(1 / 2 : ℝ))

private lemma stepMap3_pos (p : ModelParams) {w u y : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hy : y < 1 + p.γ) : 0 < stepMap3 p w u y := by
  rw [stepMap3]
  refine Real.rpow_pos_of_pos ?_ _
  have h1 : 0 ≤ w / u ^ 2 := div_nonneg hw0 (sq_nonneg u)
  have h2 : 0 < (1 - w) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 := by
    positivity [sub_pos.mpr hw1, p.hα, p.hγ, p.hSigma, sub_pos.mpr hy]
  linarith

private lemma continuousOn_stepMap3 (p : ModelParams) {wMax a' b' : ℝ}
    (hwMax : wMax < 1) (ha' : 0 < a') (hb' : b' < 1 + p.γ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ stepMap3 p z.1 z.2.1 z.2.2)
      (Set.Icc 0 wMax ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b') := by
  intro z hz
  have hw0 : 0 ≤ z.1 := hz.1.1
  have hw1 : z.1 < 1 := lt_of_le_of_lt hz.1.2 hwMax
  have hu0 : z.2.1 ≠ 0 := (lt_of_lt_of_le ha' hz.2.1.1).ne'
  have hyγ : 1 + p.γ - z.2.2 ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hz.2.2.2 hb')).ne'
  have hbase_pos : 0 < z.1 / z.2.1 ^ 2 +
      (1 - z.1) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - z.2.2) ^ 2 := by
    have h1 : 0 ≤ z.1 / z.2.1 ^ 2 := div_nonneg hw0 (sq_nonneg _)
    have h2 : 0 < (1 - z.1) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - z.2.2) ^ 2 := by
      positivity [sub_pos.mpr hw1, p.hα, p.hγ, p.hSigma,
        sub_pos.mpr (lt_of_le_of_lt hz.2.2.2 hb')]
    linarith
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.rpow_const
    (f := fun q : ℝ × ℝ × ℝ ↦
      q.1 / q.2.1 ^ 2 + (1 - q.1) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - q.2.2) ^ 2)
    ?_ (Or.inl hbase_pos.ne')
  fun_prop (disch := first | exact pow_ne_zero 2 hu0 | exact pow_ne_zero 2 hyγ)

private lemma exists_margin_on_Icc (p : ModelParams) {ω₀ a b : ℝ}
    (hω₀0 : 0 ≤ ω₀) (hω₀1 : ω₀ < 1) (ha0 : 0 < a) (hab : a < b) (hbγ : b < 1 + p.γ)
    (hstrict : ∀ x ∈ Set.Icc a b, a < singleMap p ω₀ x ∧ singleMap p ω₀ x < b) :
    ∃ η > 0, ∀ x ∈ Set.Icc a b, a + η ≤ singleMap p ω₀ x ∧ singleMap p ω₀ x ≤ b - η := by
  have hdiag : Continuous (fun x : ℝ ↦ (ω₀, x, x)) := by fun_prop
  have hcomp : ContinuousOn (fun x : ℝ ↦ stepMap3 p ω₀ x x) (Set.Icc a b) := by
    refine (continuousOn_stepMap3 p (wMax := ω₀) hω₀1 ha0 hbγ).comp hdiag.continuousOn ?_
    exact fun x hx ↦ ⟨⟨hω₀0, le_rfl⟩, hx, hx⟩
  have hcont : ContinuousOn (singleMap p ω₀) (Set.Icc a b) := by
    rwa [show singleMap p ω₀ = fun x : ℝ ↦ stepMap3 p ω₀ x x from funext fun _ ↦ rfl]
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  rcases isCompact_Icc.exists_isMinOn hne (hcont.sub continuousOn_const) with ⟨x₁, hx₁, hmin₁⟩
  rcases isCompact_Icc.exists_isMinOn hne (continuousOn_const.sub hcont) with ⟨x₂, hx₂, hmin₂⟩
  have hη₁ : 0 < singleMap p ω₀ x₁ - a := sub_pos.mpr (hstrict x₁ hx₁).1
  have hη₂ : 0 < b - singleMap p ω₀ x₂ := sub_pos.mpr (hstrict x₂ hx₂).2
  refine ⟨min (singleMap p ω₀ x₁ - a) (b - singleMap p ω₀ x₂), lt_min hη₁ hη₂, fun x hx ↦ ?_⟩
  have h1 : singleMap p ω₀ x₁ - a ≤ singleMap p ω₀ x - a := hmin₁ hx
  have h2 : b - singleMap p ω₀ x₂ ≤ b - singleMap p ω₀ x := hmin₂ hx
  exact ⟨by linarith [min_le_left (singleMap p ω₀ x₁ - a) (b - singleMap p ω₀ x₂)],
    by linarith [min_le_right (singleMap p ω₀ x₁ - a) (b - singleMap p ω₀ x₂)]⟩

private lemma wedge_coord_bounds {x₁ x₂ a b a' b' εr : ℝ}
    (hεr0 : 0 ≤ εr) (hεr_a : εr * b ≤ a - a') (hεr_b : εr * b ≤ b' - b)
    (hlo : 2 * a ≤ x₁ + x₂) (hhi : x₁ + x₂ ≤ 2 * b) (hdiff : |x₁ - x₂| ≤ εr * (x₁ + x₂)) :
    a' ≤ x₁ ∧ x₁ ≤ b' ∧ a' ≤ x₂ ∧ x₂ ≤ b' := by
  set m : ℝ := (x₁ + x₂) / 2
  have hm_lo : a ≤ m := by dsimp [m]; linarith
  have hm_hi : m ≤ b := by dsimp [m]; linarith
  have hx1_m : |x₁ - m| ≤ εr * b := by
    have h1 : |x₁ - m| = |x₁ - x₂| / 2 := by
      rw [show x₁ - m = (x₁ - x₂) / 2 by dsimp [m]; ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |x₁ - x₂| / 2 ≤ εr * m := by dsimp [m]; linarith
    calc |x₁ - m| = |x₁ - x₂| / 2 := h1
      _ ≤ εr * m := h2
      _ ≤ εr * b := mul_le_mul_of_nonneg_left hm_hi hεr0
  have hx2_m : |x₂ - m| ≤ εr * b := by
    have h1 : |x₂ - m| = |x₁ - x₂| / 2 := by
      rw [show x₂ - m = -(x₁ - x₂) / 2 by dsimp [m]; ring,
        neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |x₁ - x₂| / 2 ≤ εr * m := by dsimp [m]; linarith
    calc |x₂ - m| = |x₁ - x₂| / 2 := h1
      _ ≤ εr * m := h2
      _ ≤ εr * b := mul_le_mul_of_nonneg_left hm_hi hεr0
  rcases abs_le.mp hx1_m with ⟨h1l, h1r⟩
  rcases abs_le.mp hx2_m with ⟨h2l, h2r⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma twoBankStep_wedge_step (p : ModelParams) {ω₀ a b a' b' η₁ q εr ρ₁ ρ₂ : ℝ}
    (hω₀0 : 0 ≤ ω₀) (hω₀1 : ω₀ < 1) (ha'1 : 1 < a') (ha'a : a' < a)
    (hbb' : b < b') (hb'γ : b' < 1 + p.γ)
    (hstrict_η : ∀ m ∈ Set.Icc a b, a + η₁ ≤ singleMap p ω₀ m ∧ singleMap p ω₀ m ≤ b - η₁)
    (hεr0 : 0 < εr) (hεr1 : εr ≤ 1 / 2) (hεr_a : εr * b ≤ a - a') (hεr_b : εr * b ≤ b' - b)
    (hεr_ρ₁ : εr * b < ρ₁)
    (huc₁ : ∀ z z', z ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' →
      z' ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' →
      dist z z' < ρ₁ → |stepMap3 p z.1 z.2.1 z.2.2 - stepMap3 p z'.1 z'.2.1 z'.2.2| < η₁)
    (huc₂ : ∀ z z', z ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' →
      z' ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' →
      dist z z' < ρ₂ →
      |stepMap3 p z.1 z.2.1 z.2.2 - stepMap3 p z'.1 z'.2.1 z'.2.2| < (1 - q) * εr)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hBmin : ∀ {ω y : ℝ}, 0 ≤ ω → ω ≤ (1 + ω₀) / 2 → a' ≤ y → y < 1 + p.γ →
      ω / (ω + ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2) * a' ^ 2) ≤ q)
    {ω₁ ω₂ π₁ π₂ : ℝ} (hω₁0 : 0 ≤ ω₁) (hω₁w : ω₁ ≤ (1 + ω₀) / 2) (hω₁_ρ₁ : |ω₁ - ω₀| < ρ₁)
    (hω₂0 : 0 ≤ ω₂) (hω₂w : ω₂ ≤ (1 + ω₀) / 2) (hω₂_ρ₁ : |ω₂ - ω₀| < ρ₁)
    (hω_ρ₂ : |ω₁ - ω₂| < ρ₂) (hπ₁ : 0 ≤ π₁) (hπ₂ : 0 ≤ π₂) (hπ_sum : π₁ + π₂ = 1)
    {x : ℝ × ℝ} (hx : 2 * a ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 2 * b ∧ |x.1 - x.2| ≤ εr * (x.1 + x.2)) :
    let x' := twoBankStep p ω₁ ω₂ π₁ π₂ x
    2 * a ≤ x'.1 + x'.2 ∧ x'.1 + x'.2 ≤ 2 * b ∧ |x'.1 - x'.2| ≤ εr * (x'.1 + x'.2) := by
  set m : ℝ := (x.1 + x.2) / 2
  set ybar : ℝ := π₁ * x.1 + π₂ * x.2
  have hm_mem : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith [hx.1], by dsimp [m]; linarith [hx.2.1]⟩
  have hx_bnd := wedge_coord_bounds hεr0.le hεr_a hεr_b hx.1 hx.2.1 hx.2.2
  have hx1_m : |x.1 - m| ≤ εr * b := by
    have h1 : |x.1 - m| = |x.1 - x.2| / 2 := by
      rw [show x.1 - m = (x.1 - x.2) / 2 by dsimp [m]; ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |x.1 - m| = |x.1 - x.2| / 2 := h1
      _ ≤ εr * m := by dsimp [m]; linarith [hx.2.2]
      _ ≤ εr * b := mul_le_mul_of_nonneg_left hm_mem.2 hεr0.le
  have hx2_m : |x.2 - m| ≤ εr * b := by
    have h1 : |x.2 - m| = |x.1 - x.2| / 2 := by
      rw [show x.2 - m = -(x.1 - x.2) / 2 by dsimp [m]; ring,
        neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |x.2 - m| = |x.1 - x.2| / 2 := h1
      _ ≤ εr * m := by dsimp [m]; linarith [hx.2.2]
      _ ≤ εr * b := mul_le_mul_of_nonneg_left hm_mem.2 hεr0.le
  have hybar_m : |ybar - m| ≤ εr * b := by
    have hdiff : ybar - m = π₁ * (x.1 - m) + π₂ * (x.2 - m) := by
      calc ybar - m = π₁ * x.1 + π₂ * x.2 - 1 * m := by dsimp [ybar]; ring
        _ = π₁ * x.1 + π₂ * x.2 - (π₁ + π₂) * m := by rw [hπ_sum]
        _ = π₁ * (x.1 - m) + π₂ * (x.2 - m) := by ring
    rw [hdiff]
    calc |π₁ * (x.1 - m) + π₂ * (x.2 - m)|
        ≤ |π₁ * (x.1 - m)| + |π₂ * (x.2 - m)| := abs_add_le _ _
      _ = π₁ * |x.1 - m| + π₂ * |x.2 - m| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hπ₁, abs_of_nonneg hπ₂]
      _ ≤ π₁ * (εr * b) + π₂ * (εr * b) := by gcongr
      _ = εr * b := by linear_combination (εr * b) * hπ_sum
  have hybar_mem : ybar ∈ Set.Icc a' b' := by
    rcases abs_le.mp hybar_m with ⟨hlo, hhi⟩
    exact ⟨by linarith [hm_mem.1], by linarith [hm_mem.2]⟩
  have hm_mem' : m ∈ Set.Icc a' b' := ⟨by linarith [hm_mem.1], by linarith [hm_mem.2]⟩
  have hz0 : (ω₀, m, m) ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' :=
    ⟨⟨hω₀0, by linarith⟩, hm_mem', hm_mem'⟩
  have hz1 : (ω₁, x.1, ybar) ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' :=
    ⟨⟨hω₁0, hω₁w⟩, ⟨hx_bnd.1, hx_bnd.2.1⟩, hybar_mem⟩
  have hz2 : (ω₂, x.2, ybar) ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' :=
    ⟨⟨hω₂0, hω₂w⟩, ⟨hx_bnd.2.2.1, hx_bnd.2.2.2⟩, hybar_mem⟩
  have hz12 : (ω₁, x.2, ybar) ∈ Set.Icc 0 ((1 + ω₀) / 2) ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b' :=
    ⟨⟨hω₁0, hω₁w⟩, ⟨hx_bnd.2.2.1, hx_bnd.2.2.2⟩, hybar_mem⟩
  have hd1 : dist (ω₁, x.1, ybar) (ω₀, m, m) < ρ₁ := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨hω₁_ρ₁, lt_of_le_of_lt hx1_m hεr_ρ₁, lt_of_le_of_lt hybar_m hεr_ρ₁⟩
  have hd2 : dist (ω₂, x.2, ybar) (ω₀, m, m) < ρ₁ := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨hω₂_ρ₁, lt_of_le_of_lt hx2_m hεr_ρ₁, lt_of_le_of_lt hybar_m hεr_ρ₁⟩
  have hd12 : dist (ω₁, x.2, ybar) (ω₂, x.2, ybar) < ρ₂ := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_self, dist_self]
    have hρ₂_pos : 0 < ρ₂ := lt_of_le_of_lt (abs_nonneg _) hω_ρ₂
    exact ⟨hω_ρ₂, hρ₂_pos, hρ₂_pos⟩
  have herr1 : |stepMap3 p ω₁ x.1 ybar - singleMap p ω₀ m| < η₁ := by
    simpa [stepMap3, singleMap_def] using huc₁ _ _ hz1 hz0 hd1
  have herr2 : |stepMap3 p ω₂ x.2 ybar - singleMap p ω₀ m| < η₁ := by
    simpa [stepMap3, singleMap_def] using huc₁ _ _ hz2 hz0 hd2
  have hm_bnd := hstrict_η m hm_mem
  set u₁ := stepMap3 p ω₁ x.1 ybar
  set u₂ := stepMap3 p ω₁ x.2 ybar
  set v₂ := stepMap3 p ω₂ x.2 ybar
  have hu₁_lo : a ≤ u₁ := by linarith [(abs_lt.mp herr1).1, hm_bnd.1]
  have hu₁_hi : u₁ ≤ b := by linarith [(abs_lt.mp herr1).2, hm_bnd.2]
  have hv₂_lo : a ≤ v₂ := by linarith [(abs_lt.mp herr2).1, hm_bnd.1]
  have hv₂_hi : v₂ ≤ b := by linarith [(abs_lt.mp herr2).2, hm_bnd.2]
  change 2 * a ≤ u₁ + v₂ ∧ u₁ + v₂ ≤ 2 * b ∧ |u₁ - v₂| ≤ εr * (u₁ + v₂)
  refine ⟨by linarith, by linarith, ?_⟩
  have hω₁1 : ω₁ < 1 := lt_of_le_of_lt hω₁w (by linarith)
  have hybar_lt : ybar < 1 + p.γ := lt_of_le_of_lt hybar_mem.2 hb'γ
  have hu₁_pos : 0 < u₁ := stepMap3_pos p hω₁0 hω₁1 hybar_lt
  have hu₂_pos : 0 < u₂ := stepMap3_pos p hω₁0 hω₁1 hybar_lt
  have hx1_pos : 0 < x.1 := by linarith [hx_bnd.1]
  have hx2_pos : 0 < x.2 := by linarith [hx_bnd.2.2.1]
  set B : ℝ := (1 - ω₁) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - ybar) ^ 2
  have hB_pos : 0 < B := by
    dsimp [B]; positivity [sub_pos.mpr hω₁1, p.hα, p.hγ, p.hSigma, sub_pos.mpr hybar_lt]
  have hproj_step :
      projectiveDist u₁ u₂ ≤ (ω₁ / (ω₁ + B * min x.1 x.2 ^ 2)) * projectiveDist x.1 x.2 := by
    simpa [u₁, u₂, stepMap3, B] using projectiveDist_step_le hω₁0 hB_pos hx1_pos hx2_pos
  have ha'_le_min : a' ≤ min x.1 x.2 := le_min hx_bnd.1 hx_bnd.2.2.1
  have hB_q1 : ω₁ / (ω₁ + B * min x.1 x.2 ^ 2) ≤ ω₁ / (ω₁ + B * a' ^ 2) := by gcongr
  have hq_step : ω₁ / (ω₁ + B * min x.1 x.2 ^ 2) ≤ q :=
    hB_q1.trans (hBmin hω₁0 hω₁w hybar_mem.1 hybar_lt)
  have hpd_le_εr : projectiveDist x.1 x.2 ≤ εr := by
    rw [projectiveDist_def, div_le_iff₀ (by linarith)]
    exact hx.2.2
  have hpd_u : projectiveDist u₁ u₂ ≤ q * εr :=
    (hproj_step.trans (mul_le_mul_of_nonneg_right hq_step
      (projectiveDist_nonneg hx1_pos hx2_pos))).trans (mul_le_mul_of_nonneg_left hpd_le_εr hq0)
  have hu_diff : |u₁ - u₂| ≤ q * εr * (u₁ + u₂) := by
    rw [abs_sub_eq_add_mul_projectiveDist (by linarith)]
    have := mul_le_mul_of_nonneg_left hpd_u (by linarith : 0 ≤ u₁ + u₂)
    linarith
  have hu₂_v₂ : |u₂ - v₂| < (1 - q) * εr := huc₂ _ _ hz12 hz2 hd12
  have hsum_u : u₁ + u₂ ≤ u₁ + v₂ + |u₂ - v₂| := by linarith [le_abs_self (u₂ - v₂)]
  have hcoeff_le : 1 + q * εr ≤ u₁ + v₂ := by
    have h1 : q * εr ≤ 1 := by
      calc q * εr ≤ 1 * εr := mul_le_mul_of_nonneg_right hq1.le hεr0.le
        _ ≤ 1 := by linarith
    linarith
  have hprod_le : (1 + q * εr) * |u₂ - v₂| ≤ (u₁ + v₂) * ((1 - q) * εr) :=
    mul_le_mul hcoeff_le hu₂_v₂.le (abs_nonneg _) (by linarith)
  have htri : |u₁ - v₂| ≤ |u₁ - u₂| + |u₂ - v₂| := abs_sub_le u₁ u₂ v₂
  have hstep1 : |u₁ - u₂| ≤ q * εr * (u₁ + v₂) + (q * εr) * |u₂ - v₂| := by
    have h0 := hu_diff.trans (mul_le_mul_of_nonneg_left hsum_u (mul_nonneg hq0 hεr0.le))
    linarith [show q * εr * (u₁ + v₂ + |u₂ - v₂|) =
      q * εr * (u₁ + v₂) + (q * εr) * |u₂ - v₂| by ring]
  linarith [show q * εr * (u₁ + v₂) + (u₁ + v₂) * ((1 - q) * εr) = εr * (u₁ + v₂) by ring]

/-- **Open-Rectangle Containment in $\mathcal{V}$ near the Diagonal (`main.tex`, line 456;
`anc/Supplementary_Material.pdf`, §2.1)**:
if `singleMap p ω₀` maps $[a, b] \subset (1, 1 + \gamma)$ strictly into $(a, b)$ at some
$\omega_0 \in [0, 1)$, then there exist $\delta > 0$ and $r > 0$ (uniform across convex weights
$\pi_1, \pi_2 \ge 0$, $\pi_1 + \pi_2 = 1$) such that $((a+b)/2 - r, (a+b)/2 + r)^2 \subseteq
\mathrm{ViableSet}\ p\ \omega_1\ \omega_2\ \pi_1\ \pi_2$ whenever $\omega_1, \omega_2 \in [0, 1]$
satisfy $|\omega_i - \omega_0| < \delta$. -/
theorem viableSet_contains_open_rect_near_diag (p : ModelParams) {ω₀ a b : ℝ}
    (hω₀0 : 0 ≤ ω₀) (hω₀1 : ω₀ < 1) (ha1 : 1 < a) (hab : a < b) (hbγ : b < 1 + p.γ)
    (hstrict : ∀ x ∈ Set.Icc a b, a < singleMap p ω₀ x ∧ singleMap p ω₀ x < b) :
    ∃ δ > 0, ∃ r > 0, ∀ {ω₁ ω₂ π₁ π₂ : ℝ},
      0 ≤ ω₁ → ω₁ ≤ 1 → 0 ≤ ω₂ → ω₂ ≤ 1 → |ω₁ - ω₀| < δ → |ω₂ - ω₀| < δ →
      0 ≤ π₁ → 0 ≤ π₂ → π₁ + π₂ = 1 →
      Set.Ioo ((a + b) / 2 - r) ((a + b) / 2 + r) ×ˢ
        Set.Ioo ((a + b) / 2 - r) ((a + b) / 2 + r) ⊆ ViableSet p ω₁ ω₂ π₁ π₂ := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rcases exists_margin_on_Icc p hω₀0 hω₀1 ha0 hab hbγ hstrict with ⟨η₁, hη₁_pos, hstrict_η⟩
  set a' : ℝ := (1 + a) / 2
  set b' : ℝ := (b + 1 + p.γ) / 2
  set wMax : ℝ := (1 + ω₀) / 2
  have ha'1 : 1 < a' := by dsimp [a']; linarith
  have ha'a : a' < a := by dsimp [a']; linarith
  have ha'0 : 0 < a' := by linarith
  have hbb' : b < b' := by dsimp [b']; linarith
  have hb'γ : b' < 1 + p.γ := by dsimp [b']; linarith
  have hwMax : wMax < 1 := by dsimp [wMax]; linarith
  set Box : Set (ℝ × ℝ × ℝ) := Set.Icc 0 wMax ×ˢ Set.Icc a' b' ×ˢ Set.Icc a' b'
  have huc : UniformContinuousOn (fun z : ℝ × ℝ × ℝ ↦ stepMap3 p z.1 z.2.1 z.2.2) Box :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      (continuousOn_stepMap3 p hwMax ha'0 hb'γ)
  rcases Metric.uniformContinuousOn_iff.mp huc η₁ hη₁_pos with ⟨ρ₁, hρ₁_pos, huc₁⟩
  set Bmin : ℝ := (1 - wMax) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - a') ^ 2
  have hBmin_pos : 0 < Bmin := by
    dsimp [Bmin]
    positivity [sub_pos.mpr hwMax, p.hα, p.hγ, p.hSigma,
      sub_pos.mpr (lt_trans ha'a (lt_trans hab hbγ))]
  set q : ℝ := 1 / (1 + Bmin * a' ^ 2)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]; rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos ha'0]
  set εr : ℝ := (1 / 2) * min 1 (min ((a - a') / b) (min ((b' - b) / b) (ρ₁ / b)))
  have hεr0 : 0 < εr := by
    dsimp [εr]; positivity [sub_pos.mpr ha'a, sub_pos.mpr hbb', hρ₁_pos]
  have hεr1 : εr ≤ 1 / 2 := by
    dsimp [εr]; linarith [min_le_left (1 : ℝ) (min ((a - a') / b) (min ((b' - b) / b) (ρ₁ / b)))]
  have hεr_a : εr * b ≤ a - a' := by
    have h1 : εr ≤ (1 / 2) * ((a - a') / b) := by
      dsimp [εr]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have h2 : εr * b ≤ (1 / 2) * (a - a') := by
      calc εr * b ≤ ((1 / 2) * ((a - a') / b)) * b := mul_le_mul_of_nonneg_right h1 hb0.le
        _ = (1 / 2) * (a - a') := by field_simp [hb0.ne']
    linarith [sub_pos.mpr ha'a]
  have hεr_b : εr * b ≤ b' - b := by
    have h1 : εr ≤ (1 / 2) * ((b' - b) / b) := by
      dsimp [εr]
      exact mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
    have h2 : εr * b ≤ (1 / 2) * (b' - b) := by
      calc εr * b ≤ ((1 / 2) * ((b' - b) / b)) * b := mul_le_mul_of_nonneg_right h1 hb0.le
        _ = (1 / 2) * (b' - b) := by field_simp [hb0.ne']
    linarith [sub_pos.mpr hbb']
  have hεr_ρ₁ : εr * b < ρ₁ := by
    have h1 : εr ≤ (1 / 2) * (ρ₁ / b) := by
      dsimp [εr]
      exact mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    have h2 : εr * b ≤ (1 / 2) * ρ₁ := by
      calc εr * b ≤ ((1 / 2) * (ρ₁ / b)) * b := mul_le_mul_of_nonneg_right h1 hb0.le
        _ = (1 / 2) * ρ₁ := by field_simp [hb0.ne']
    linarith
  rcases Metric.uniformContinuousOn_iff.mp huc ((1 - q) * εr)
    (mul_pos (sub_pos.mpr hq1) hεr0) with ⟨ρ₂, hρ₂_pos, huc₂⟩
  set δ : ℝ := min ((1 - ω₀) / 2) (min ρ₁ (ρ₂ / 2))
  set r : ℝ := min ((b - a) / 2) (εr * a)
  have hBmin_le : ∀ {ω y : ℝ}, 0 ≤ ω → ω ≤ wMax → a' ≤ y → y < 1 + p.γ →
      ω / (ω + ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2) * a' ^ 2) ≤ q := by
    intro ω y hω0 hω hy1 hy2
    have h1w : 0 < 1 - wMax := sub_pos.mpr hwMax
    have hω1 : ω < 1 := lt_of_le_of_lt hω hwMax
    have hB_ge : Bmin ≤ (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 := by
      have hd1 : 0 < 1 + p.γ - y := sub_pos.mpr hy2
      have hd2 : 1 + p.γ - y ≤ 1 + p.γ - a' := by linarith
      have hα := p.hα; have hγ := p.hγ; have hS := p.hSigma
      dsimp [Bmin]; gcongr
    have h1 : ω / (ω + ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2) * a' ^ 2) ≤
        ω / (ω + Bmin * a' ^ 2) := by gcongr
    have h2 : ω / (ω + Bmin * a' ^ 2) ≤ 1 / (1 + Bmin * a' ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < (1 - ω) * (Bmin * a' ^ 2) :=
        mul_pos (sub_pos.mpr hω1) (mul_pos hBmin_pos (sq_pos_of_pos ha'0))
      linarith [show 1 * (ω + Bmin * a' ^ 2) - ω * (1 + Bmin * a' ^ 2) =
        (1 - ω) * (Bmin * a' ^ 2) by ring]
    exact h1.trans h2
  refine ⟨δ, lt_min (by linarith) (lt_min hρ₁_pos (by linarith)),
    r, lt_min (by linarith) (mul_pos hεr0 ha0), ?_⟩
  intro ω₁ ω₂ π₁ π₂ hω₁0 _ hω₂0 _ hω₁δ hω₂δ hπ₁ hπ₂ hπ_sum x hx
  have hω₁w : ω₁ ≤ wMax := by
    have := (abs_lt.mp hω₁δ).2; have : δ ≤ (1 - ω₀) / 2 := min_le_left _ _; dsimp [wMax]; linarith
  have hω₂w : ω₂ ≤ wMax := by
    have := (abs_lt.mp hω₂δ).2; have : δ ≤ (1 - ω₀) / 2 := min_le_left _ _; dsimp [wMax]; linarith
  have hω₁_ρ₁ : |ω₁ - ω₀| < ρ₁ :=
    lt_of_lt_of_le hω₁δ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hω₂_ρ₁ : |ω₂ - ω₀| < ρ₁ :=
    lt_of_lt_of_le hω₂δ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hω_ρ₂ : |ω₁ - ω₂| < ρ₂ := by
    have hδ_le : δ ≤ ρ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    calc |ω₁ - ω₂| ≤ |ω₁ - ω₀| + |ω₀ - ω₂| := abs_sub_le ω₁ ω₀ ω₂
      _ = |ω₁ - ω₀| + |ω₂ - ω₀| := by rw [abs_sub_comm ω₀ ω₂]
      _ < δ + δ := add_lt_add hω₁δ hω₂δ
      _ ≤ ρ₂ := by linarith
  have hx0_wedge : 2 * a ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 2 * b ∧ |x.1 - x.2| ≤ εr * (x.1 + x.2) := by
    have hr1 : r ≤ (b - a) / 2 := min_le_left _ _
    have hr2 : r ≤ εr * a := min_le_right _ _
    have hx1_lo : a < x.1 := by linarith [hx.1.1]
    have hx2_lo : a < x.2 := by linarith [hx.2.1]
    have hdiff : |x.1 - x.2| ≤ 2 * r :=
      abs_le.mpr ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
    refine ⟨by linarith [hx.1.1, hx.2.1], by linarith [hx.1.2, hx.2.2], ?_⟩
    calc |x.1 - x.2| ≤ 2 * r := hdiff
      _ ≤ 2 * (εr * a) := by linarith
      _ = εr * (2 * a) := by ring
      _ ≤ εr * (x.1 + x.2) := mul_le_mul_of_nonneg_left (by linarith) hεr0.le
  have horb : ∀ t : ℕ,
      let z := (twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x
      2 * a ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * b ∧ |z.1 - z.2| ≤ εr * (z.1 + z.2) := by
    intro t
    induction t with
    | zero => simpa using hx0_wedge
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact twoBankStep_wedge_step p hω₀0 hω₀1 ha'1 ha'a hbb' hb'γ hstrict_η
        hεr0 hεr1 hεr_a hεr_b hεr_ρ₁
        (fun z z' hz hz' hd ↦ huc₁ z hz z' hz' hd)
        (fun z z' hz hz' hd ↦ huc₂ z hz z' hz' hd)
        hq0 hq1 hBmin_le hω₁0 hω₁w hω₁_ρ₁ hω₂0 hω₂w hω₂_ρ₁ hω_ρ₂ hπ₁ hπ₂ hπ_sum ih
  intro t
  have ht := horb t
  have hbnd := wedge_coord_bounds hεr0.le hεr_a hεr_b ht.1 ht.2.1 ht.2.2
  have hy_hi : π₁ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).1 +
      π₂ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).2 ≤ b' := by nlinarith
  exact ⟨by linarith [hbnd.1], by linarith [hbnd.2.2.1], lt_of_le_of_lt hy_hi hb'γ⟩

/-- Open-rectangle containment in `ViableSet` at `stdParams` across $\omega_0 \in [3/10, 9/10]$
(`main.tex`, line 456; `anc/Supplementary_Material.pdf`, §2.1). -/
theorem stdParams_viableSet_open_rect_of_mem {ω₀ : ℝ}
    (hω₀_lo : 3 / 10 ≤ ω₀) (hω₀_hi : ω₀ ≤ 9 / 10) :
    ∃ δ > 0, ∃ r > 0, ∀ {ω₁ ω₂ π₁ π₂ : ℝ},
      0 ≤ ω₁ → ω₁ ≤ 1 → 0 ≤ ω₂ → ω₂ ≤ 1 → |ω₁ - ω₀| < δ → |ω₂ - ω₀| < δ →
      0 ≤ π₁ → 0 ≤ π₂ → π₁ + π₂ = 1 →
      Set.Ioo (101 / 2 - r) (101 / 2 + r) ×ˢ Set.Ioo (101 / 2 - r) (101 / 2 + r) ⊆
        ViableSet stdParams ω₁ ω₂ π₁ π₂ := by
  have hω₀0 : 0 ≤ ω₀ := by linarith
  have hω₀1 : ω₀ < 1 := by linarith
  have h100 : (100 : ℝ) < 1 + stdParams.γ := by simp [stdParams_γ]
  rcases exists_margin_on_Icc stdParams hω₀0 hω₀1 zero_lt_one (by norm_num) h100
    (fun x hx ↦ stdParams_invariant_Icc_of_mem hω₀_lo hω₀_hi x hx) with ⟨η, hη_pos, hη_bnd⟩
  have hη_le : η ≤ 99 / 2 := by linarith [(hη_bnd 1 ⟨le_rfl, by norm_num⟩).1,
    (hη_bnd 1 ⟨le_rfl, by norm_num⟩).2]
  set a : ℝ := 1 + η / 2
  set b : ℝ := 100 - η / 2
  have ha1 : 1 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbγ : b < 1 + stdParams.γ := by dsimp [b]; linarith
  have hstrict : ∀ x ∈ Set.Icc a b,
      a < singleMap stdParams ω₀ x ∧ singleMap stdParams ω₀ x < b := by
    intro x hx
    have hxb := hη_bnd x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨by dsimp [a]; linarith [hxb.1], by dsimp [b]; linarith [hxb.2]⟩
  have hmid : (a + b) / 2 = 101 / 2 := by dsimp [a, b]; ring
  simpa [hmid] using
    viableSet_contains_open_rect_near_diag stdParams hω₀0 hω₀1 ha1 hab hbγ hstrict

/-! ### Part B: Misiurewicz Parameter $\omega^\star \in (0.44, 0.45)$ -/

private lemma singleMap_stdParams_mem_Icc_of_mem {ω x a b a' b' : ℝ}
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (ha0 : 0 < a) (hbγ : b < 101) (hx : x ∈ Set.Icc a b)
    (ha' : 0 < a') (hb' : 0 < b')
    (hlo : ω / a ^ 2 + (1 - ω) * (1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2) / (101 - b) ^ 2 ≤ 1 / a' ^ 2)
    (hhi : 1 / b' ^ 2 ≤ ω / b ^ 2 + (1 - ω) * (1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2) / (101 - a) ^ 2) :
    singleMap stdParams ω x ∈ Set.Icc a' b' := by
  set C : ℝ := 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2
  set D : ℝ := ω / x ^ 2 + (1 - ω) * C / (101 - x) ^ 2
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
  have h101_b : 0 < 101 - b := sub_pos.mpr hbγ
  have h101_x : 0 < 101 - x := by linarith [hx.2]
  have h1ωC : 0 ≤ (1 - ω) * C := mul_nonneg (sub_nonneg.mpr hω1) (by dsimp [C]; norm_num)
  have hD_le : D ≤ ω / a ^ 2 + (1 - ω) * C / (101 - b) ^ 2 := by
    have h1 := div_le_div_of_nonneg_left hω0 (sq_pos_of_pos ha0)
      (show a ^ 2 ≤ x ^ 2 by gcongr; exact hx.1)
    have h2 := div_le_div_of_nonneg_left h1ωC (sq_pos_of_pos h101_b)
      (show (101 - b) ^ 2 ≤ (101 - x) ^ 2 by gcongr; linarith [hx.2])
    dsimp [D]; linarith
  have hD_ge : ω / b ^ 2 + (1 - ω) * C / (101 - a) ^ 2 ≤ D := by
    have h1 := div_le_div_of_nonneg_left hω0 (sq_pos_of_pos hx0)
      (show x ^ 2 ≤ b ^ 2 by gcongr; exact hx.2)
    have h2 := div_le_div_of_nonneg_left h1ωC (sq_pos_of_pos h101_x)
      (show (101 - x) ^ 2 ≤ (101 - a) ^ 2 by gcongr; linarith [hx.1])
    dsimp [D]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (hhi.trans hD_ge)
  have hD_eq : singleMap stdParams ω x = D ^ (-(1 / 2 : ℝ)) := by
    rw [singleMap_def]; simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]
    dsimp [D, C]; congr 1; ring
  have hrpow_sq : ∀ {t : ℝ}, 0 < t → t = (1 / t ^ 2) ^ (-(1 / 2 : ℝ)) := fun {t} ht ↦ by
    rw [one_div, Real.inv_rpow (sq_nonneg t), ← Real.rpow_neg (sq_nonneg t),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num
  rw [hD_eq]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hrpow_sq ha']
    exact Real.rpow_le_rpow_of_nonpos hD_pos (hD_le.trans hlo) (by norm_num)
  · conv_rhs => rw [hrpow_sq hb']
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hhi.trans hD_ge) (by norm_num)

private lemma singleMapPeak_mem_Icc_of_r_bounds {ω r₁ r₂ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1)
    (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ^ 3 ≤ ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω)
    (hr₂ : ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω ≤ r₂ ^ 3) :
    singleMapPeak stdParams ω ∈ Set.Icc (101 / (1 + r₂)) (101 / (1 + r₁)) := by
  set u : ℝ := ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω
  have hu_pos : 0 < u := by
    dsimp [u]; positivity [sub_pos.mpr hω1, stdParams.hα, stdParams.hγ, stdParams.hSigma, hω0]
  have hr₂0 : 0 < r₂ := by
    by_contra! hle
    have : r₂ ^ 3 ≤ 0 := by nlinarith [sq_nonneg r₂]
    linarith
  have hr_lo : r₁ ≤ u ^ (1 / 3 : ℝ) := by
    calc r₁ = (r₁ ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast r₁ 3, ← Real.rpow_mul hr₁0.le]; norm_num
      _ ≤ u ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (pow_nonneg hr₁0.le 3) hr₁ (by norm_num)
  have hr_hi : u ^ (1 / 3 : ℝ) ≤ r₂ := by
    calc u ^ (1 / 3 : ℝ) ≤ (r₂ ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hu_pos.le hr₂ (by norm_num)
      _ = r₂ := by rw [← Real.rpow_natCast r₂ 3, ← Real.rpow_mul hr₂0.le]; norm_num
  have h101 : (1 + stdParams.γ : ℝ) = 101 := by rw [stdParams_γ]; norm_num
  rw [singleMapPeak_def, h101]
  have hu_val : ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω = u := rfl
  rw [hu_val]
  have hu13_pos : 0 < u ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hu_pos (1 / 3 : ℝ)
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith),
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩

private lemma stdParams_fixedPt_val : singleMapFixedPt stdParams = 50500 / 623 := by
  rw [singleMapFixedPt_def, stdParams_α, stdParams_γ, stdParams_sigmaEps,
    Real.sqrt_sq (by norm_num)]
  norm_num

private lemma stdParams_misiurewicz_endpoint_signs :
    (singleMap stdParams (44 / 100))^[3] (singleMapPeak stdParams (44 / 100)) <
        singleMapFixedPt stdParams ∧
      singleMapFixedPt stdParams <
        (singleMap stdParams (45 / 100))^[3] (singleMapPeak stdParams (45 / 100)) := by
  have hc44 : singleMapPeak stdParams (44 / 100) ∈ Set.Icc (7082 / 100 : ℝ) (7088 / 100) := by
    have h := singleMapPeak_mem_Icc_of_r_bounds (ω := 44 / 100) (r₁ := 425 / 1000)
      (r₂ := 426 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]; norm_num)
      (by simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]; norm_num)
    exact ⟨le_trans (by norm_num) h.1, le_trans h.2 (by norm_num)⟩
  have h1_44 := singleMap_stdParams_mem_Icc_of_mem (ω := 44 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a' := 8941 / 100) (b' := 8952 / 100)
  have h2_44 := singleMap_stdParams_mem_Icc_of_mem (ω := 44 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h1_44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a' := 5659 / 100) (b' := 5706 / 100)
  have h3_44 := singleMap_stdParams_mem_Icc_of_mem (ω := 44 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h2_44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a' := 8033 / 100) (b' := 8103 / 100)
  have hc45 : singleMapPeak stdParams (45 / 100) ∈ Set.Icc (711 / 10 : ℝ) (712 / 10) := by
    have h := singleMapPeak_mem_Icc_of_r_bounds (ω := 45 / 100) (r₁ := 419 / 1000)
      (r₂ := 420 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]; norm_num)
      (by simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]; norm_num)
    exact ⟨le_trans (by norm_num) h.1, le_trans h.2 (by norm_num)⟩
  have h1_45 := singleMap_stdParams_mem_Icc_of_mem (ω := 45 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a' := 889 / 10) (b' := 891 / 10)
  have h2_45 := singleMap_stdParams_mem_Icc_of_mem (ω := 45 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h1_45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a' := 585 / 10) (b' := 594 / 10)
  have h3_45 := singleMap_stdParams_mem_Icc_of_mem (ω := 45 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h2_45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a' := 814 / 10) (b' := 828 / 10)
  rw [stdParams_fixedPt_val]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  exact ⟨lt_of_le_of_lt h3_44.2 (by norm_num), lt_of_lt_of_le (by norm_num) h3_45.1⟩

/-- **Misiurewicz Parameter Existence (`main.tex`, line 239; `anc/Supplementary_Material.pdf`,
Theorem 5 hypothesis H5)**: at `stdParams`, there exists $\omega^\star \in (0.44, 0.45)$ such
that `singleMapPeak stdParams ωStar` is mapped in three iterates onto `singleMapFixedPt stdParams`.
-/
theorem stdParams_exists_misiurewicz_param :
    ∃ ωStar ∈ Set.Ioo (44 / 100 : ℝ) (45 / 100),
      (singleMap stdParams ωStar)^[3] (singleMapPeak stdParams ωStar) =
        singleMapFixedPt stdParams := by
  set Iω : Set ℝ := Set.Icc (44 / 100) (45 / 100)
  have hpeak_cont : ContinuousOn (singleMapPeak stdParams) Iω := by
    intro ω hω
    have hω0 : ω ≠ 0 := by linarith [hω.1]
    have hω_pos : 0 < ω := by linarith [hω.1]
    have hω1 : ω < 1 := by linarith [hω.2]
    have hrad_pos : 0 < ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω := by
      positivity [sub_pos.mpr hω1, stdParams.hα, stdParams.hγ, stdParams.hSigma, hω_pos]
    have hden_ne : 1 + (((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω) ^
        (1 / 3 : ℝ) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    rw [show singleMapPeak stdParams = fun w : ℝ ↦ (1 + stdParams.γ) /
        (1 + (((1 - w) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / w) ^
          (1 / 3 : ℝ)) from funext fun _ ↦ singleMapPeak_def _ _]
    refine ContinuousAt.div continuousAt_const (continuousAt_const.add
      (ContinuousAt.rpow_const ?_ (Or.inl hrad_pos.ne'))) hden_ne
    fun_prop (disch := exact hω0)
  have hpeak_mem : ∀ ω ∈ Iω, singleMapPeak stdParams ω ∈ Set.Icc (1 : ℝ) 100 := by
    intro ω hω
    have hω0 : 0 < ω := by linarith [hω.1]
    have hω1 : ω < 1 := by linarith [hω.2]
    have hα := stdParams.hα; have hγ := stdParams.hγ; have hS := stdParams.hSigma
    have hlo : (419 / 1000 : ℝ) ^ 3 ≤
        ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω := by
      have h1 : (1 - (45 / 100 : ℝ)) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (45 / 100) ≤ ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω := by
        gcongr; exacts [hω.2, hω.2]
      have h2 : (419 / 1000 : ℝ) ^ 3 ≤ (1 - (45 / 100 : ℝ)) *
          stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps / (45 / 100) := by
        simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]; norm_num
      exact h2.trans h1
    have hhi : ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω ≤
        (426 / 1000 : ℝ) ^ 3 := by
      have h1 : ((1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) / ω ≤
          (1 - (44 / 100 : ℝ)) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
            (44 / 100) := by gcongr; exacts [hω.1, hω.1]
      have h2 : (1 - (44 / 100 : ℝ)) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (44 / 100) ≤ (426 / 1000 : ℝ) ^ 3 := by
        simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]; norm_num
      exact h1.trans h2
    have hm := singleMapPeak_mem_Icc_of_r_bounds hω0 hω1 (by norm_num) hlo hhi
    exact ⟨le_trans (by norm_num) hm.1, le_trans hm.2 (by norm_num)⟩
  have hstep_cont : ∀ {g : ℝ → ℝ}, ContinuousOn g Iω → (∀ ω ∈ Iω, g ω ∈ Set.Icc (1 : ℝ) 100) →
      ContinuousOn (fun ω ↦ singleMap stdParams ω (g ω)) Iω ∧
        ∀ ω ∈ Iω, singleMap stdParams ω (g ω) ∈ Set.Icc (1 : ℝ) 100 := by
    intro g hg_cont hg_mem
    have hdiag : Continuous (fun q : ℝ × ℝ ↦ (q.1, q.2, q.2)) := by fun_prop
    have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ stepMap3 stdParams q.1 q.2 q.2)
        (Iω ×ˢ Set.Icc (1 : ℝ) 100) := by
      refine (continuousOn_stepMap3 stdParams (wMax := 45 / 100) (a' := 1) (b' := 100)
        (by norm_num) zero_lt_one (by rw [stdParams_γ]; norm_num)).comp hdiag.continuousOn ?_
      rintro ⟨w, x⟩ ⟨hw, hx⟩
      exact ⟨⟨by linarith [hw.1], hw.2⟩, hx, hx⟩
    have hc : ContinuousOn (fun ω ↦ singleMap stdParams ω (g ω)) Iω := by
      rw [show (fun ω ↦ singleMap stdParams ω (g ω)) =
          (fun q : ℝ × ℝ ↦ stepMap3 stdParams q.1 q.2 q.2) ∘ fun ω ↦ (ω, g ω) from
        funext fun _ ↦ rfl]
      exact hmap.comp (continuousOn_id.prodMk hg_cont) (fun ω hω ↦ ⟨hω, hg_mem ω hω⟩)
    refine ⟨hc, fun ω hω ↦ ?_⟩
    have hmem := stdParams_invariant_Icc_of_mem (ω := ω) (by linarith [hω.1]) (by linarith [hω.2])
      (g ω) (hg_mem ω hω)
    exact ⟨hmem.1.le, hmem.2.le⟩
  rcases hstep_cont hpeak_cont hpeak_mem with ⟨h1_cont, h1_mem⟩
  rcases hstep_cont h1_cont h1_mem with ⟨h2_cont, h2_mem⟩
  rcases hstep_cont h2_cont h2_mem with ⟨h3_cont, _⟩
  let F : ℝ → ℝ := fun ω ↦
    (singleMap stdParams ω)^[3] (singleMapPeak stdParams ω) - singleMapFixedPt stdParams
  have hF_cont : ContinuousOn F Iω := by
    rw [show F = (fun ω ↦ (singleMap stdParams ω)^[3] (singleMapPeak stdParams ω)) -
        fun _ ↦ singleMapFixedPt stdParams from funext fun _ ↦ rfl]
    have h3' : ContinuousOn
        (fun ω ↦ (singleMap stdParams ω)^[3] (singleMapPeak stdParams ω)) Iω := by
      simpa [Function.iterate_succ_apply', Function.iterate_zero_apply] using h3_cont
    exact h3'.sub continuousOn_const
  have hF44 : F (44 / 100) < 0 := sub_neg.mpr stdParams_misiurewicz_endpoint_signs.1
  have hF45 : 0 < F (45 / 100) := sub_pos.mpr stdParams_misiurewicz_endpoint_signs.2
  rcases intermediate_value_Icc (by norm_num : (44 / 100 : ℝ) ≤ 45 / 100) hF_cont
    ⟨hF44.le, hF45.le⟩ with ⟨ωStar, hω_mem, hω_eq⟩
  have hne44 : ωStar ≠ 44 / 100 := by rintro rfl; linarith
  have hne45 : ωStar ≠ 45 / 100 := by rintro rfl; linarith
  exact ⟨ωStar, ⟨lt_of_le_of_ne hω_mem.1 hne44.symm, lt_of_le_of_ne hω_mem.2 hne45⟩,
    sub_eq_zero.mp hω_eq⟩

/-! ### Part C: Exact Jacobian at $(\phi_T, \phi_T)$ and Period-Doubling Crossing -/

/-- Entry $(1,1)$ of the Jacobian of `twoBankStep p ω₁ ω₂ π₁ (1 - π₁)` at $(\phi_T, \phi_T)$. -/
@[expose] noncomputable def fixedPtJacobianJ11 (p : ModelParams) (ω₁ π₁ : ℝ) : ℝ :=
  ω₁ - π₁ * (1 - ω₁) / (p.α * p.γ * Real.sqrt p.sigmaEps)

/-- Entry $(1,2)$ of the Jacobian of `twoBankStep p ω₁ ω₂ π₁ (1 - π₁)` at $(\phi_T, \phi_T)$. -/
@[expose] noncomputable def fixedPtJacobianJ12 (p : ModelParams) (ω₁ π₁ : ℝ) : ℝ :=
  -(1 - π₁) * (1 - ω₁) / (p.α * p.γ * Real.sqrt p.sigmaEps)

/-- Entry $(2,1)$ of the Jacobian of `twoBankStep p ω₁ ω₂ π₁ (1 - π₁)` at $(\phi_T, \phi_T)$. -/
@[expose] noncomputable def fixedPtJacobianJ21 (p : ModelParams) (ω₂ π₁ : ℝ) : ℝ :=
  -π₁ * (1 - ω₂) / (p.α * p.γ * Real.sqrt p.sigmaEps)

/-- Entry $(2,2)$ of the Jacobian of `twoBankStep p ω₁ ω₂ π₁ (1 - π₁)` at $(\phi_T, \phi_T)$. -/
@[expose] noncomputable def fixedPtJacobianJ22 (p : ModelParams) (ω₂ π₁ : ℝ) : ℝ :=
  ω₂ - (1 - π₁) * (1 - ω₂) / (p.α * p.γ * Real.sqrt p.sigmaEps)

/-- Definitional unfolding for `fixedPtJacobianJ11`. -/
lemma fixedPtJacobianJ11_def (p : ModelParams) (ω₁ π₁ : ℝ) :
    fixedPtJacobianJ11 p ω₁ π₁ =
      ω₁ - π₁ * (1 - ω₁) / (p.α * p.γ * Real.sqrt p.sigmaEps) := rfl

/-- Definitional unfolding for `fixedPtJacobianJ12`. -/
lemma fixedPtJacobianJ12_def (p : ModelParams) (ω₁ π₁ : ℝ) :
    fixedPtJacobianJ12 p ω₁ π₁ =
      -(1 - π₁) * (1 - ω₁) / (p.α * p.γ * Real.sqrt p.sigmaEps) := rfl

/-- Definitional unfolding for `fixedPtJacobianJ21`. -/
lemma fixedPtJacobianJ21_def (p : ModelParams) (ω₂ π₁ : ℝ) :
    fixedPtJacobianJ21 p ω₂ π₁ =
      -π₁ * (1 - ω₂) / (p.α * p.γ * Real.sqrt p.sigmaEps) := rfl

/-- Definitional unfolding for `fixedPtJacobianJ22`. -/
lemma fixedPtJacobianJ22_def (p : ModelParams) (ω₂ π₁ : ℝ) :
    fixedPtJacobianJ22 p ω₂ π₁ =
      ω₂ - (1 - π₁) * (1 - ω₂) / (p.α * p.γ * Real.sqrt p.sigmaEps) := rfl

/-- Jacobian continuous linear map $\mathbf{J}_{(\phi_T, \phi_T)}(\pi_1) :
\mathbb{R}^2 \to_L \mathbb{R}^2$ of `twoBankStep p ω₁ ω₂ π₁ (1 - π₁)` at $(\phi_T, \phi_T)$
(`anc/Supplementary_Material.pdf`, §2.3.3). -/
noncomputable def fixedPtJacobianMat (p : ModelParams) (ω₁ ω₂ π₁ : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (fixedPtJacobianJ11 p ω₁ π₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fixedPtJacobianJ12 p ω₁ π₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (fixedPtJacobianJ21 p ω₂ π₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fixedPtJacobianJ22 p ω₂ π₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Application formula for `fixedPtJacobianMat`. -/
@[simp]
lemma fixedPtJacobianMat_apply (p : ModelParams) (ω₁ ω₂ π₁ : ℝ) (v : ℝ × ℝ) :
    fixedPtJacobianMat p ω₁ ω₂ π₁ v =
      (fixedPtJacobianJ11 p ω₁ π₁ * v.1 + fixedPtJacobianJ12 p ω₁ π₁ * v.2,
       fixedPtJacobianJ21 p ω₂ π₁ * v.1 + fixedPtJacobianJ22 p ω₂ π₁ * v.2) := by
  simp [fixedPtJacobianMat]

/-- Trace $\mathrm{tr}(\mathbf{J}_{(\phi_T, \phi_T)}(\pi_1)) = j_{11} + j_{22}$. -/
@[expose] noncomputable def fixedPtJacobianTrace (p : ModelParams) (ω₁ ω₂ π₁ : ℝ) : ℝ :=
  fixedPtJacobianJ11 p ω₁ π₁ + fixedPtJacobianJ22 p ω₂ π₁

/-- Definitional unfolding for `fixedPtJacobianTrace`. -/
lemma fixedPtJacobianTrace_def (p : ModelParams) (ω₁ ω₂ π₁ : ℝ) :
    fixedPtJacobianTrace p ω₁ ω₂ π₁ =
      fixedPtJacobianJ11 p ω₁ π₁ + fixedPtJacobianJ22 p ω₂ π₁ := rfl

/-- Determinant $\det(\mathbf{J}_{(\phi_T, \phi_T)}(\pi_1)) = j_{11} j_{22} - j_{12} j_{21}$. -/
@[expose] noncomputable def fixedPtJacobianDet (p : ModelParams) (ω₁ ω₂ π₁ : ℝ) : ℝ :=
  fixedPtJacobianJ11 p ω₁ π₁ * fixedPtJacobianJ22 p ω₂ π₁ -
    fixedPtJacobianJ12 p ω₁ π₁ * fixedPtJacobianJ21 p ω₂ π₁

/-- Definitional unfolding for `fixedPtJacobianDet`. -/
lemma fixedPtJacobianDet_def (p : ModelParams) (ω₁ ω₂ π₁ : ℝ) :
    fixedPtJacobianDet p ω₁ ω₂ π₁ =
      fixedPtJacobianJ11 p ω₁ π₁ * fixedPtJacobianJ22 p ω₂ π₁ -
        fixedPtJacobianJ12 p ω₁ π₁ * fixedPtJacobianJ21 p ω₂ π₁ := rfl

private lemma twoBankCoord_deriv_algebra {ω π₁ φ s v₁ v₂ : ℝ} (hφ : φ ≠ 0) (hs : s ≠ 0) :
    (-(1 / 2 : ℝ) * φ ^ 3) *
        (-2 * ω / φ ^ 3 * v₁ + 2 * ((1 - ω) * s ^ 2) / (s * φ) ^ 3 * (π₁ * v₁ + (1 - π₁) * v₂)) =
      (ω - π₁ * (1 - ω) / s) * v₁ + -(1 - π₁) * (1 - ω) / s * v₂ := by
  have h1 : -(1 / 2 : ℝ) * φ ^ 3 * (-2 * ω / φ ^ 3 * v₁) = ω * v₁ := by
    calc -(1 / 2 : ℝ) * φ ^ 3 * (-2 * ω / φ ^ 3 * v₁)
        = (φ ^ 3 / φ ^ 3) * (ω * v₁) := by ring
      _ = 1 * (ω * v₁) := by rw [div_self (pow_ne_zero 3 hφ)]
      _ = ω * v₁ := one_mul _
  have hdiv : φ ^ 3 * s ^ 2 / (s * φ) ^ 3 = 1 / s := by
    calc φ ^ 3 * s ^ 2 / (s * φ) ^ 3
        = φ ^ 3 * s ^ 2 / (s ^ 3 * φ ^ 3) := by rw [show (s * φ) ^ 3 = s ^ 3 * φ ^ 3 by ring]
      _ = (φ ^ 3 / φ ^ 3) * (s ^ 2 / (s ^ 2 * s)) := by ring
      _ = 1 * (1 / s) := by
          rw [div_self (pow_ne_zero 3 hφ),
            show s ^ 2 / (s ^ 2 * s) = 1 / s by rw [← div_div, div_self (pow_ne_zero 2 hs)]]
      _ = 1 / s := one_mul _
  have h2 : -(1 / 2 : ℝ) * φ ^ 3 *
      (2 * ((1 - ω) * s ^ 2) / (s * φ) ^ 3 * (π₁ * v₁ + (1 - π₁) * v₂)) =
      -(π₁ * (1 - ω) / s) * v₁ + (-(1 - π₁) * (1 - ω) / s) * v₂ := by
    calc -(1 / 2 : ℝ) * φ ^ 3 *
          (2 * ((1 - ω) * s ^ 2) / (s * φ) ^ 3 * (π₁ * v₁ + (1 - π₁) * v₂))
        = -(1 - ω) * (φ ^ 3 * s ^ 2 / (s * φ) ^ 3) * (π₁ * v₁ + (1 - π₁) * v₂) := by ring
      _ = -(1 - ω) * (1 / s) * (π₁ * v₁ + (1 - π₁) * v₂) := by rw [hdiv]
      _ = -(π₁ * (1 - ω) / s) * v₁ + (-(1 - π₁) * (1 - ω) / s) * v₂ := by ring
  calc -(1 / 2 : ℝ) * φ ^ 3 *
        (-2 * ω / φ ^ 3 * v₁ + 2 * ((1 - ω) * s ^ 2) / (s * φ) ^ 3 * (π₁ * v₁ + (1 - π₁) * v₂))
      = -(1 / 2 : ℝ) * φ ^ 3 * (-2 * ω / φ ^ 3 * v₁) +
          -(1 / 2 : ℝ) * φ ^ 3 *
            (2 * ((1 - ω) * s ^ 2) / (s * φ) ^ 3 * (π₁ * v₁ + (1 - π₁) * v₂)) := by ring
    _ = ω * v₁ + (-(π₁ * (1 - ω) / s) * v₁ + (-(1 - π₁) * (1 - ω) / s) * v₂) := by rw [h1, h2]
    _ = (ω - π₁ * (1 - ω) / s) * v₁ + -(1 - π₁) * (1 - ω) / s * v₂ := by ring

private lemma hasFDerivAt_twoBankCoord (p : ModelParams) (ω π₁ : ℝ) :
    HasFDerivAt
      (fun x : ℝ × ℝ ↦
        (ω / x.1 ^ 2 +
          (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
            (1 + p.γ - (π₁ * x.1 + (1 - π₁) * x.2)) ^ 2) ^ (-(1 / 2 : ℝ)))
      (fixedPtJacobianJ11 p ω π₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fixedPtJacobianJ12 p ω π₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (singleMapFixedPt p, singleMapFixedPt p) := by
  set φ : ℝ := singleMapFixedPt p
  set s : ℝ := p.α * p.γ * Real.sqrt p.sigmaEps
  have hs_pos : 0 < s := by dsimp [s]; positivity [p.hα, p.hγ, p.hSigma]
  have hφ_mem := singleMapFixedPt_mem_Ioo p
  have hφ0 : 0 < φ := hφ_mem.1
  have hφγ : 0 < 1 + p.γ - φ := sub_pos.mpr hφ_mem.2
  have hmul : φ * (1 + s) = 1 + p.γ :=
    div_mul_cancel₀ _ (by positivity : (0 : ℝ) < 1 + s).ne'
  have hsub : 1 + p.γ - φ = s * φ := by linarith
  have hC_eq : p.α ^ 2 * p.γ ^ 2 * p.sigmaEps = s ^ 2 := by
    dsimp [s]; rw [mul_pow, mul_pow, Real.sq_sqrt p.hSigma.le]
  have hC_eq' : (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps = (1 - ω) * s ^ 2 := by
    rw [← hC_eq]; ring
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    π₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - π₁) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_val : L (φ, φ) = φ := by
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hL_fn : ∀ x : ℝ × ℝ, L x = π₁ * x.1 + (1 - π₁) * x.2 := fun x ↦ by
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
  let f₁ : ℝ × ℝ → ℝ := fun x ↦ ω / x.1 ^ 2
  let f₂ : ℝ × ℝ → ℝ :=
    fun x ↦ (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - L x) ^ 2
  have h1 : HasFDerivAt f₁ ((-2 * ω / φ ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) (φ, φ) := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ ω / t ^ 2) (-2 * ω / φ ^ 3) φ := by
      have hp := ((hasDerivAt_pow 2 φ).inv (pow_ne_zero 2 hφ0.ne')).const_mul ω
      refine hp.congr_deriv ?_
      norm_num; field_simp [hφ0.ne']
    simpa [f₁, Function.comp_def] using
      hd1.comp_hasFDerivAt (φ, φ) (hasFDerivAt_fst (𝕜 := ℝ) (p := (φ, φ)))
  have h2 : HasFDerivAt f₂
      ((2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - φ) ^ 3) • L) (φ, φ) := by
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - t) ^ 2)
        (2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - φ) ^ 3) φ := by
      have hsub_d : HasDerivAt (fun t : ℝ ↦ 1 + p.γ - t) (-1) φ := by
        simpa using (hasDerivAt_id φ).const_sub (1 + p.γ)
      have hp := ((hsub_d.pow 2).inv (pow_ne_zero 2 hφγ.ne')).const_mul
        ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps)
      refine hp.congr_deriv ?_
      norm_num; field_simp [hφγ.ne']
    simpa [f₂, Function.comp_def] using
      hd2.comp_hasFDerivAt_of_eq (φ, φ) L.hasFDerivAt hL_val.symm
  have hval : (f₁ + f₂) (φ, φ) = 1 / φ ^ 2 := by
    dsimp [f₁, f₂]; rw [hL_val, hsub, hC_eq']; field_simp [hs_pos.ne', hφ0.ne']; ring
  have hrpow := (h1.add h2).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by rw [hval]; positivity))
  have hpow32 : (1 / φ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = φ ^ 3 := by
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num, one_div,
      Real.inv_rpow (sq_nonneg φ), ← Real.rpow_neg (sq_nonneg φ),
      ← Real.rpow_natCast φ 2, ← Real.rpow_mul hφ0.le]
    norm_cast; norm_num
  have hd_eq :
      (-(1 / 2 : ℝ) * (f₁ + f₂) (φ, φ) ^ (-(1 / 2 : ℝ) - 1)) •
          ((-2 * ω / φ ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) / (1 + p.γ - φ) ^ 3) • L) =
        fixedPtJacobianJ11 p ω π₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fixedPtJacobianJ12 p ω π₁ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro v
    have hs_eq : p.α * p.γ * Real.sqrt p.sigmaEps = s := rfl
    have hnum : 2 * ((1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps) = 2 * ((1 - ω) * s ^ 2) := by
      rw [← hC_eq]; ring
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, L, hval, hpow32, fixedPtJacobianJ11_def, fixedPtJacobianJ12_def,
      hsub, hnum, hs_eq]
    exact twoBankCoord_deriv_algebra hφ0.ne' hs_pos.ne'
  rw [show (fun x : ℝ × ℝ ↦
        (ω / x.1 ^ 2 +
          (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
            (1 + p.γ - (π₁ * x.1 + (1 - π₁) * x.2)) ^ 2) ^ (-(1 / 2 : ℝ))) =
      fun x : ℝ × ℝ ↦ (f₁ + f₂) x ^ (-(1 / 2 : ℝ)) from
    funext fun x ↦ by simp only [f₁, f₂, Pi.add_apply, hL_fn]]
  rw [hd_eq] at hrpow
  exact hrpow

/-- **Exact Jacobian at $(\phi_T, \phi_T)$ (`anc/Supplementary_Material.pdf`, §2.3.3)**:
`twoBankStep p ω₁ ω₂ π₁ (1 - π₁)` is Fréchet differentiable at `(singleMapFixedPt p,
singleMapFixedPt p)` with derivative `fixedPtJacobianMat p ω₁ ω₂ π₁`. -/
theorem twoBankStep_fixedPt_hasFDerivAt (p : ModelParams) {ω₁ ω₂ : ℝ} (π₁ : ℝ) :
    HasFDerivAt (twoBankStep p ω₁ ω₂ π₁ (1 - π₁))
      (fixedPtJacobianMat p ω₁ ω₂ π₁) (singleMapFixedPt p, singleMapFixedPt p) := by
  have hc1 := hasFDerivAt_twoBankCoord p ω₁ π₁
  have hswap : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (singleMapFixedPt p, singleMapFixedPt p) :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hc2_raw := (hasFDerivAt_twoBankCoord p ω₂ (1 - π₁)).comp
    (singleMapFixedPt p, singleMapFixedPt p) hswap
  have hc2_fn :
      ((fun x : ℝ × ℝ ↦
        (ω₂ / x.1 ^ 2 +
          (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
            (1 + p.γ - ((1 - π₁) * x.1 + (1 - (1 - π₁)) * x.2)) ^ 2) ^ (-(1 / 2 : ℝ))) ∘
        Prod.swap) =
      fun x : ℝ × ℝ ↦
        (ω₂ / x.2 ^ 2 +
          (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
            (1 + p.γ - (π₁ * x.1 + (1 - π₁) * x.2)) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext x; simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]; ring_nf
  have hc2_der :
      (fixedPtJacobianJ11 p ω₂ (1 - π₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fixedPtJacobianJ12 p ω₂ (1 - π₁) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        fixedPtJacobianJ21 p ω₂ π₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fixedPtJacobianJ22 p ω₂ π₁ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, fixedPtJacobianJ11_def, fixedPtJacobianJ12_def, fixedPtJacobianJ21_def,
      fixedPtJacobianJ22_def]
    ring
  rw [hc2_fn, hc2_der] at hc2_raw
  have hstep_fn : twoBankStep p ω₁ ω₂ π₁ (1 - π₁) = fun x : ℝ × ℝ ↦
      ((ω₁ / x.1 ^ 2 +
          (1 - ω₁) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
            (1 + p.γ - (π₁ * x.1 + (1 - π₁) * x.2)) ^ 2) ^ (-(1 / 2 : ℝ)),
       (ω₂ / x.2 ^ 2 +
          (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
            (1 + p.γ - (π₁ * x.1 + (1 - π₁) * x.2)) ^ 2) ^ (-(1 / 2 : ℝ))) := rfl
  rw [hstep_fn]
  exact hc1.prodMk hc2_raw

/-- **Exact determinant at $(\phi_T, \phi_T)$ (`anc/Supplementary_Material.pdf`, §2.3.3)**:
the quadratic $\pi_1(1 - \pi_1)$ terms in $j_{11} j_{22}$ and $j_{12} j_{21}$ cancel identically.
-/
theorem fixedPtJacobianDet_eq (p : ModelParams) (ω₁ ω₂ π₁ : ℝ) :
    fixedPtJacobianDet p ω₁ ω₂ π₁ =
      ω₁ * ω₂ - ω₁ * (1 - π₁) * (1 - ω₂) / (p.α * p.γ * Real.sqrt p.sigmaEps) -
        ω₂ * π₁ * (1 - ω₁) / (p.α * p.γ * Real.sqrt p.sigmaEps) := by
  rw [fixedPtJacobianDet_def, fixedPtJacobianJ11_def, fixedPtJacobianJ12_def,
    fixedPtJacobianJ21_def, fixedPtJacobianJ22_def]
  ring

/-- Whenever $1 + \mathrm{tr}(J) + \det(J) = 0$, $-1$ is an eigenvalue of `fixedPtJacobianMat`
with an explicit nonzero eigenvector. -/
theorem fixedPtJacobianMat_neg_one_eigenvector (p : ModelParams) (ω₁ ω₂ π₁ : ℝ)
    (hchar : 1 + fixedPtJacobianTrace p ω₁ ω₂ π₁ + fixedPtJacobianDet p ω₁ ω₂ π₁ = 0) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ fixedPtJacobianMat p ω₁ ω₂ π₁ v = (-1 : ℝ) • v := by
  set a := fixedPtJacobianJ11 p ω₁ π₁
  set b := fixedPtJacobianJ12 p ω₁ π₁
  set c := fixedPtJacobianJ21 p ω₂ π₁
  set d := fixedPtJacobianJ22 p ω₂ π₁
  have hid : (1 + a) * (1 + d) - b * c = 0 := by
    rw [fixedPtJacobianTrace_def, fixedPtJacobianDet_def] at hchar
    dsimp [a, b, c, d]; linarith
  by_cases hb : b ≠ 0
  · refine ⟨(-b, 1 + a), fun h0 ↦ hb (neg_eq_zero.mp (congrArg Prod.fst h0)), ?_⟩
    ext <;> simp only [fixedPtJacobianMat_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · dsimp [a, b]; ring
    · exact show c * (-b) + d * (1 + a) = -1 * (1 + a) by linear_combination hid
  · push Not at hb
    rw [hb, zero_mul, sub_zero] at hid
    rcases mul_eq_zero.mp hid with ha | hd
    · by_cases hd1 : 1 + d = 0
      · refine ⟨(0, 1), by norm_num, ?_⟩
        ext <;> simp only [fixedPtJacobianMat_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · rw [show fixedPtJacobianJ12 p ω₁ π₁ = 0 from hb]; ring
        · rw [show fixedPtJacobianJ22 p ω₂ π₁ = d from rfl]; linarith
      · refine ⟨(1 + d, -c), fun h0 ↦ hd1 (congrArg Prod.fst h0), ?_⟩
        ext <;> simp only [fixedPtJacobianMat_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · rw [show fixedPtJacobianJ11 p ω₁ π₁ = a from rfl,
            show fixedPtJacobianJ12 p ω₁ π₁ = 0 from hb]
          linear_combination (1 + d) * ha
        · rw [show fixedPtJacobianJ21 p ω₂ π₁ = c from rfl,
            show fixedPtJacobianJ22 p ω₂ π₁ = d from rfl]; ring
    · refine ⟨(0, 1), by norm_num, ?_⟩
      ext <;> simp only [fixedPtJacobianMat_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [show fixedPtJacobianJ12 p ω₁ π₁ = 0 from hb]; ring
      · rw [show fixedPtJacobianJ22 p ω₂ π₁ = d from rfl]; linarith

/-- **Period-Doubling Eigenvalue Crossing (`anc/Supplementary_Material.pdf`, §2.3.3)**:
opposite signs of $1 + \mathrm{tr}(\mathbf{J}(\pi_1)) + \det(\mathbf{J}(\pi_1))$ at $\pi_1 = 0$
and $\pi_1 = 1$ yield a crossing weight $\pi_1 \in (0, 1)$ with eigenvalue $-1$. -/
theorem exists_periodDoubling_eigenvalue_bifurcation (p : ModelParams) {ω₁ ω₂ : ℝ}
    (h0 : 1 + fixedPtJacobianTrace p ω₁ ω₂ 0 + fixedPtJacobianDet p ω₁ ω₂ 0 < 0)
    (h1 : 0 < 1 + fixedPtJacobianTrace p ω₁ ω₂ 1 + fixedPtJacobianDet p ω₁ ω₂ 1) :
    ∃ π₁ ∈ Set.Ioo (0 : ℝ) 1,
      1 + fixedPtJacobianTrace p ω₁ ω₂ π₁ + fixedPtJacobianDet p ω₁ ω₂ π₁ = 0 := by
  set f0 : ℝ := 1 + fixedPtJacobianTrace p ω₁ ω₂ 0 + fixedPtJacobianDet p ω₁ ω₂ 0
  set f1 : ℝ := 1 + fixedPtJacobianTrace p ω₁ ω₂ 1 + fixedPtJacobianDet p ω₁ ω₂ 1
  have hden : 0 < f1 - f0 := by linarith
  set π₁ : ℝ := -f0 / (f1 - f0)
  have haff : ∀ t : ℝ, 1 + fixedPtJacobianTrace p ω₁ ω₂ t + fixedPtJacobianDet p ω₁ ω₂ t =
      (1 - t) * f0 + t * f1 := fun t ↦ by
    dsimp [f0, f1]
    simp only [fixedPtJacobianTrace_def, fixedPtJacobianDet_eq, fixedPtJacobianJ11_def,
      fixedPtJacobianJ22_def]
    ring
  refine ⟨π₁, ⟨div_pos (neg_pos.mpr h0) hden, by rw [div_lt_one hden]; linarith⟩, ?_⟩
  rw [haff π₁]
  have hmul : π₁ * (f1 - f0) = -f0 := div_mul_cancel₀ _ hden.ne'
  linarith

/-- Concrete period-doubling bifurcation witness at `stdParams` for
$(\omega_1, \omega_2) = (4/5, 3/5)$ (`anc/Supplementary_Material.pdf`, Fig. 4 top-left and
§2.3.3). -/
theorem stdParams_periodDoubling_bifurcation_witness :
    ∃ π₁ ∈ Set.Ioo (0 : ℝ) 1,
      HasFDerivAt (twoBankStep stdParams (4 / 5) (3 / 5) π₁ (1 - π₁))
        (fixedPtJacobianMat stdParams (4 / 5) (3 / 5) π₁)
        (singleMapFixedPt stdParams, singleMapFixedPt stdParams) ∧
      1 + fixedPtJacobianTrace stdParams (4 / 5) (3 / 5) π₁ +
        fixedPtJacobianDet stdParams (4 / 5) (3 / 5) π₁ = 0 ∧
      ∃ v : ℝ × ℝ, v ≠ 0 ∧
        fixedPtJacobianMat stdParams (4 / 5) (3 / 5) π₁ v = (-1 : ℝ) • v := by
  have hs : stdParams.α * stdParams.γ * Real.sqrt stdParams.sigmaEps = 123 / 500 := by
    rw [stdParams_α, stdParams_γ, stdParams_sigmaEps, Real.sqrt_sq (by norm_num)]; norm_num
  have h0 : 1 + fixedPtJacobianTrace stdParams (4 / 5) (3 / 5) 0 +
      fixedPtJacobianDet stdParams (4 / 5) (3 / 5) 0 < 0 := by
    rw [fixedPtJacobianTrace_def, fixedPtJacobianDet_eq, fixedPtJacobianJ11_def,
      fixedPtJacobianJ22_def, hs]; norm_num
  have h1 : 0 < 1 + fixedPtJacobianTrace stdParams (4 / 5) (3 / 5) 1 +
      fixedPtJacobianDet stdParams (4 / 5) (3 / 5) 1 := by
    rw [fixedPtJacobianTrace_def, fixedPtJacobianDet_eq, fixedPtJacobianJ11_def,
      fixedPtJacobianJ22_def, hs]; norm_num
  rcases exists_periodDoubling_eigenvalue_bifurcation stdParams h0 h1 with ⟨π₁, hπ_mem, hchar⟩
  rcases fixedPtJacobianMat_neg_one_eigenvector stdParams (4 / 5) (3 / 5) π₁ hchar with
    ⟨v, hv_ne, hv_eig⟩
  exact ⟨π₁, hπ_mem, twoBankStep_fixedPt_hasFDerivAt stdParams π₁,
    hchar, v, hv_ne, hv_eig⟩

/-- Repelling fixed-point derivative bound for $\omega \le 0.45$ (in particular on $[0.44, 0.45]$)
at `stdParams`, confirming the instability condition in `stdParams_exists_misiurewicz_param`. -/
theorem stdParams_fixedPt_deriv_lt_neg_one {ω : ℝ} (hω_hi : ω ≤ 45 / 100) :
    deriv (singleMap stdParams ω) (singleMapFixedPt stdParams) < -1 := by
  have hd_pair : HasDerivAt (fun x : ℝ ↦ (x, x)) (1, 1) (singleMapFixedPt stdParams) :=
    (hasDerivAt_id (singleMapFixedPt stdParams)).prodMk
      (hasDerivAt_id (singleMapFixedPt stdParams))
  have hf := (twoBankStep_fixedPt_hasFDerivAt stdParams (ω₁ := ω) (ω₂ := ω) 1).fst
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, x))
    (x := singleMapFixedPt stdParams) hf hd_pair
  have hfn : ((fun x : ℝ × ℝ ↦ (twoBankStep stdParams ω ω 1 (1 - 1) x).1) ∘
      fun x : ℝ ↦ (x, x)) = singleMap stdParams ω := by
    ext x; simp only [Function.comp_def, twoBankStep_def, singleMap_def]; ring_nf
  have hder : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (fixedPtJacobianMat stdParams ω ω 1)) (1, 1) =
      fixedPtJacobianJ11 stdParams ω 1 + fixedPtJacobianJ12 stdParams ω 1 := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      fixedPtJacobianMat_apply]
    ring
  rw [hfn, hder] at hc
  have hs : stdParams.α * stdParams.γ * Real.sqrt stdParams.sigmaEps = 123 / 500 := by
    rw [stdParams_α, stdParams_γ, stdParams_sigmaEps, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hc.deriv, fixedPtJacobianJ11_def, fixedPtJacobianJ12_def, hs]
  linarith

end

end Papers.arxiv_2601_01505
