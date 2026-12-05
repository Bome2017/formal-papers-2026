module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debomita Chakraborty, Saurabh Trivedi, "On
   Strong Bi-Lipschitz Triviality of Deformations", arXiv:2609.17034,
   https://arxiv.org/abs/2609.17034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17034.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Dynamics.NonautonomousDichotomy.SectorDecomposition
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Smoothness of the Counterexample Deformation (Proposition 2.1)

Formalizes Proposition 2.1 of Debomita Chakraborty and Saurabh Trivedi, *On Strong Bi-Lipschitz
Triviality of Deformations* (`arXiv:2609.17034`), showing that although $\kappa_\varepsilon$ fails
to be differentiable at the origin for $\varepsilon \neq 0$, its positive homogeneity of degree $1$
combined with the infinite flatness of $\rho(u) = e^{-1/u^2}$ at $u = 0$ implies that
$G_\varepsilon(x, t) = \rho(\kappa_\varepsilon(x, t))$ is $C^\infty$-smooth on $\mathbb{R}^2$, and
hence $F_\varepsilon(x, y, t) = \rho(\kappa_\varepsilon(x, t)) + y^2$ is a $C^\infty$
one-parameter deformation of $f_0(x, y) = \rho(x) + y^2$. We also record that for every fixed
$t \in \mathbb{R}$ and $0 < \varepsilon < 1$, $(0, 0)$ is the unique critical point of
$f_t(x, y) = F_\varepsilon(x, y, t)$.

## Main declarations

- `Papers.arxiv_2609_17034.kappa_continuous`: continuity of $\kappa_\varepsilon$ on
  $\mathbb{R}^2$.
- `Papers.arxiv_2609_17034.kappa_not_differentiableAt_zero`: failure of differentiability of
  $\kappa_\varepsilon$ at $(0, 0)$ when $\varepsilon \neq 0$.
- `Papers.arxiv_2609_17034.kappa_contDiffOn_compl_zero`: $C^\infty$-smoothness of
  $\kappa_\varepsilon$ on $\mathbb{R}^2 \setminus \{(0, 0)\}$.
- `Papers.arxiv_2609_17034.exists_bound_iteratedFDeriv_kappa`: homogeneous derivative bound
  $\|D^m \kappa_\varepsilon(z)\| \le C_m \|z\|^{1 - m}$ for $z \neq 0$.
- `Papers.arxiv_2609_17034.exists_bound_iteratedDeriv_rho`: flatness bound
  $|\rho^{(j)}(u)| \le C_{j, N} |u|^N$ for $|u| \le 1$.
- `Papers.arxiv_2609_17034.exists_bound_iteratedFDeriv_rho_comp_kappa`: vanishing-to-all-orders
  estimate $\|D^m (\rho \circ \kappa_\varepsilon)(z)\| \le C_{m, L} \|z\|^L$ for $z \neq 0$.
- `Papers.arxiv_2609_17034.rho_comp_kappa_contDiff`: $C^\infty$-smoothness of
  $\rho \circ \kappa_\varepsilon$ on $\mathbb{R}^2$.
- `Papers.arxiv_2609_17034.counterexampleDefm_contDiff`: Proposition 2.1 ($F_\varepsilon$ is
  $C^\infty$-smooth on $\mathbb{R}^2 \times \mathbb{R}$).
- `Papers.arxiv_2609_17034.counterexampleDefm_isOneParamDeformation`: $F_\varepsilon$ is a
  one-parameter deformation of $f_0$.
- `Papers.arxiv_2609_17034.counterexampleSlice_isolated_critical_point`: $(0, 0)$ is the unique
  critical point of $f_t$ for each $t \in \mathbb{R}$ when $0 < \varepsilon < 1$.

## Source correspondence

- `StrongTriviality.tex:98`: `counterexampleSlice_isolated_critical_point`.
- `StrongTriviality.tex:100-102`: `counterexampleDefm_contDiff`,
  `counterexampleDefm_isOneParamDeformation`.
- `StrongTriviality.tex:105-118`: `kappa_continuous`, `kappa_not_differentiableAt_zero`.
- `StrongTriviality.tex:121-143`: `kappa_contDiffOn_compl_zero`,
  `kappa_iteratedFDeriv_smul_of_pos`, `exists_bound_iteratedFDeriv_kappa`.
- `StrongTriviality.tex:145-168`: `rho_contDiff`, `exists_bound_iteratedDeriv_rho`.
- `StrongTriviality.tex:177-247`: `exists_bound_iteratedFDeriv_rho_comp_kappa`,
  `rho_comp_kappa_contDiff`.

## Formalization Notes

None.
-/

public section

open scoped Topology NNReal
open Filter Polynomial Set

namespace Papers.arxiv_2609_17034

/-! ### Continuity, Non-Differentiability at Origin, and Punctured Smoothness of `κ` -/

private lemma norm_sq_pos_of_ne_zero {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < z.1 ^ 2 + z.2 ^ 2 := by
  by_cases hx : z.1 = 0
  · have ht : z.2 ≠ 0 := fun ht ↦ hz (Prod.ext hx ht)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

private lemma abs_fst_le_prod_norm (z : ℝ × ℝ) : |z.1| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_fst_le z

/-- Away from `(0, 0)`, `kappa ε` is `C^∞`-smooth. -/
theorem kappa_contDiffOn_compl_zero (ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kappa ε) ({0}ᶜ : Set (ℝ × ℝ)) := by
  have hformula : EqOn (kappa ε)
      (fun z : ℝ × ℝ ↦ z.1 + ε * (z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2))) {0}ᶜ :=
    fun z hz ↦ kappa_of_ne ε hz
  refine ContDiffOn.congr ?_ hformula
  have hrad : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) {0}ᶜ :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) {0}ᶜ := fun z hz ↦
    (hrad z hz).sqrt (norm_sq_pos_of_ne_zero hz).ne'
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ ↦ z.2 * z.1 / Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) {0}ᶜ :=
    (contDiff_snd.mul contDiff_fst).contDiffOn.div hsqrt fun z hz ↦
      (Real.sqrt_pos.2 (norm_sq_pos_of_ne_zero hz)).ne'
  exact contDiff_fst.contDiffOn.add (contDiff_const.contDiffOn.mul hdiv)

/-- The function `kappa ε` is continuous everywhere on `ℝ × ℝ`. -/
theorem kappa_continuous (ε : ℝ) : Continuous (kappa ε) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, kappa_zero, Metric.tendsto_nhds]
    intro δ hδ
    have hc : 0 < 1 + |ε| := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (div_pos hδ hc)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [dist_zero_right, Real.norm_eq_abs]
    calc |kappa ε w| ≤ (1 + |ε|) * |w.1| := abs_kappa_le ε w
      _ ≤ (1 + |ε|) * ‖w‖ := mul_le_mul_of_nonneg_left (abs_fst_le_prod_norm w) hc.le
      _ < (1 + |ε|) * (δ / (1 + |ε|)) := mul_lt_mul_of_pos_left hw hc
      _ = δ := mul_div_cancel₀ δ hc.ne'
  · exact ((kappa_contDiffOn_compl_zero ε).continuousOn).continuousAt
      (isOpen_ne.mem_nhds hz)

/-- Along the diagonal `(h, h)`, `kappa ε (h, h) = h + (ε / √2) * |h|`. -/
private lemma kappa_diag (ε h : ℝ) :
    kappa ε (h, h) = h + (ε / Real.sqrt 2) * |h| := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hz : (h, h) ≠ 0 := fun h0 ↦ hh (Prod.mk.inj h0).1
    rw [kappa_of_ne ε hz]
    have hsq : h ^ 2 + h ^ 2 = 2 * h ^ 2 := by ring
    rw [hsq, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
    have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
    have habs : |h| ≠ 0 := abs_ne_zero.2 hh
    have hsqabs : h * h = |h| * |h| := by rw [← sq, ← sq, sq_abs]
    calc h + ε * (h * h / (Real.sqrt 2 * |h|))
        = h + ε * ((|h| * |h|) / (Real.sqrt 2 * |h|)) := by rw [hsqabs]
      _ = h + (ε / Real.sqrt 2) * |h| := by field_simp [hrt2, habs]

/-- For `ε ≠ 0`, `kappa ε` is not differentiable at the origin because its directional
difference quotients along `(1, 1)` have distinct right and left limits `1 ± ε / √2`. -/
theorem kappa_not_differentiableAt_zero {ε : ℝ} (hε : ε ≠ 0) :
    ¬ DifferentiableAt ℝ (kappa ε) 0 := by
  intro hdiff
  have hdiag : DifferentiableAt ℝ (fun h : ℝ ↦ (h, h)) 0 :=
    differentiableAt_id.prodMk differentiableAt_id
  have hline : DifferentiableAt ℝ (fun h : ℝ ↦ kappa ε (h, h)) 0 :=
    DifferentiableAt.comp (0 : ℝ) (f := fun h : ℝ ↦ (h, h)) (g := kappa ε) hdiff hdiag
  have hL : HasDerivAt (fun h : ℝ ↦ kappa ε (h, h)) (deriv (fun h : ℝ ↦ kappa ε (h, h)) 0) 0 :=
    hline.hasDerivAt
  have hslope : Tendsto (slope (fun h : ℝ ↦ kappa ε (h, h)) 0) (𝓝[≠] 0)
      (𝓝 (deriv (fun h : ℝ ↦ kappa ε (h, h)) 0)) :=
    hasDerivAt_iff_tendsto_slope.1 hL
  have hright : Tendsto (slope (fun h : ℝ ↦ kappa ε (h, h)) 0)
      (𝓝[>] 0) (𝓝 (1 + ε / Real.sqrt 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hk0 : kappa ε (0, 0) = 0 := kappa_zero ε
    rw [slope_def_field, hk0, sub_zero, kappa_diag, abs_of_pos hh]
    field_simp [hh.ne']
    ring
  have hleft : Tendsto (slope (fun h : ℝ ↦ kappa ε (h, h)) 0)
      (𝓝[<] 0) (𝓝 (1 - ε / Real.sqrt 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    have hk0 : kappa ε (0, 0) = 0 := kappa_zero ε
    rw [slope_def_field, hk0, sub_zero, kappa_diag, abs_of_neg hh]
    field_simp [hh.ne]
    ring
  have heqR : deriv (fun h : ℝ ↦ kappa ε (h, h)) 0 = 1 + ε / Real.sqrt 2 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) hright
  have heqL : deriv (fun h : ℝ ↦ kappa ε (h, h)) 0 = 1 - ε / Real.sqrt 2 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) hleft
  have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
  exact hε (by
    have : ε / Real.sqrt 2 = 0 := by linarith
    exact (div_eq_zero_iff.1 this).resolve_right hrt2)

/-! ### Homogeneous Derivative Bounds for `κ` (Equation (1)) -/

private lemma iteratedFDeriv_comp_const_smul_of_isOpen {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
    {c : ℝ} (hsc : ∀ z ∈ s, c • z ∈ s) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) {g : E → F},
      ContDiffOn ℝ m g s → ∀ z ∈ s,
      iteratedFDeriv ℝ m (fun y ↦ g (c • y)) z = c ^ m • iteratedFDeriv ℝ m g (c • z)
  | _, _, _, 0, _, _, z, _ => by
    ext v
    simp
  | _, _, _, m + 1, g, hg, z, hz => by
    have hg1 : ContDiffOn ℝ 1 g s := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hcomp_eq : ∀ y ∈ s, fderiv ℝ (fun w ↦ g (c • w)) y =
        c • fderiv ℝ g (c • y) := by
      intro y hy
      have hgy : DifferentiableAt ℝ g (c • y) :=
        (hg1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds (hsc y hy))
      let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
      have hcomp_fn : (fun w : E ↦ g (c • w)) = g ∘ ⇑L := by
        ext w; simp [L]
      rw [hcomp_fn, fderiv_comp y (f := ⇑L) (g := g) hgy L.differentiableAt,
        ContinuousLinearMap.fderiv]
      ext v
      simp [L]
    have hgf : ContDiffOn ℝ m (fderiv ℝ g) s := by
      have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := rfl
      rw [hm1] at hg
      exact hg.fderiv_of_isOpen hs le_rfl
    have hcomp_cont : ContDiffOn ℝ m (fun y ↦ fderiv ℝ (fun w ↦ g (c • w)) y) s := by
      have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := rfl
      rw [hm1] at hg
      exact (hg.comp (contDiff_const_smul c).contDiffOn hsc).fderiv_of_isOpen hs le_rfl
    have hsmul_cont : ContDiffOn ℝ m (fun y ↦ c • fderiv ℝ g (c • y)) s :=
      (hgf.comp (contDiff_const_smul c).contDiffOn hsc).const_smul c
    have heq_within : iteratedFDerivWithin ℝ m (fun y ↦ fderiv ℝ (fun w ↦ g (c • w)) y) s z =
        iteratedFDerivWithin ℝ m (fun y ↦ c • fderiv ℝ g (c • y)) s z :=
      iteratedFDerivWithin_congr hcomp_eq hz m
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
        (hcomp_cont.contDiffAt (hs.mem_nhds hz)) hz,
      heq_within,
      iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
        (hsmul_cont.contDiffAt (hs.mem_nhds hz)) hz]
    have hsmul : iteratedFDeriv ℝ m (fun y ↦ c • fderiv ℝ g (c • y)) z =
        c • iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ g (c • y)) z := by
      rw [← Pi.smul_def]
      exact iteratedFDeriv_const_smul_apply
        ((hgf.comp (contDiff_const_smul c).contDiffOn hsc).contDiffAt (hs.mem_nhds hz))
    have hrec := iteratedFDeriv_comp_const_smul_of_isOpen hs hsc m hgf z hz
    rw [hsmul, hrec]
    ext v
    simp [iteratedFDeriv_succ_apply_right, smul_smul, pow_succ']

/-- For `c > 0` and `z ≠ 0`, `iteratedFDeriv ℝ m (kappa ε)` is positively homogeneous of degree
`1 - m`. -/
theorem kappa_iteratedFDeriv_smul_of_pos (ε : ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) {z : ℝ × ℝ}
    (hz : z ≠ 0) :
    iteratedFDeriv ℝ m (kappa ε) (c • z) = c ^ (1 - (m : ℤ)) • iteratedFDeriv ℝ m (kappa ε) z := by
  have hcd : ContDiffOn ℝ m (kappa ε) {0}ᶜ :=
    (kappa_contDiffOn_compl_zero ε).of_le (WithTop.coe_le_coe.2 le_top)
  have hsc : ∀ y ∈ ({0}ᶜ : Set (ℝ × ℝ)), c • y ∈ ({0}ᶜ : Set (ℝ × ℝ)) := fun y hy ↦
    smul_ne_zero hc.ne' hy
  have h1 := iteratedFDeriv_comp_const_smul_of_isOpen isOpen_ne hsc m hcd z hz
  have hfun : (fun y ↦ kappa ε (c • y)) = (fun y ↦ c * kappa ε y) := by
    ext y; exact kappa_smul_of_pos ε hc y
  have h2 : iteratedFDeriv ℝ m (fun y ↦ c * kappa ε y) z =
      c • iteratedFDeriv ℝ m (kappa ε) z := by
    have hpi : (fun y ↦ c * kappa ε y) = c • kappa ε := by
      ext y; simp [smul_eq_mul]
    rw [hpi]
    exact iteratedFDeriv_const_smul_apply (hcd.contDiffAt (isOpen_ne.mem_nhds hz))
  rw [hfun, h2] at h1
  have hcm : (c ^ m)⁻¹ * c ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero m hc.ne')
  calc iteratedFDeriv ℝ m (kappa ε) (c • z)
      = ((c ^ m)⁻¹ * c ^ m) • iteratedFDeriv ℝ m (kappa ε) (c • z) := by rw [hcm, one_smul]
    _ = (c ^ m)⁻¹ • (c ^ m • iteratedFDeriv ℝ m (kappa ε) (c • z)) := by rw [smul_smul]
    _ = (c ^ m)⁻¹ • (c • iteratedFDeriv ℝ m (kappa ε) z) := by rw [← h1]
    _ = ((c ^ m)⁻¹ * c) • iteratedFDeriv ℝ m (kappa ε) z := by rw [smul_smul]
    _ = c ^ (1 - (m : ℤ)) • iteratedFDeriv ℝ m (kappa ε) z := by
        congr 1
        rw [zpow_sub₀ hc.ne', zpow_one, zpow_natCast, div_eq_inv_mul]

/-- Equation (1) of the paper: for every order `m : ℕ`, there exists `C ≥ 0` such that
`‖iteratedFDeriv ℝ m (kappa ε) z‖ ≤ C * ‖z‖ ^ (1 - (m : ℤ))` for all `z ≠ 0`. -/
theorem exists_bound_iteratedFDeriv_kappa (ε : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × ℝ, z ≠ 0 →
      ‖iteratedFDeriv ℝ m (kappa ε) z‖ ≤ C * ‖z‖ ^ (1 - (m : ℤ)) := by
  have hcd : ContDiffOn ℝ m (kappa ε) {0}ᶜ :=
    (kappa_contDiffOn_compl_zero ε).of_le (WithTop.coe_le_coe.2 le_top)
  have hcont_within :
      ContinuousOn (fun z : ℝ × ℝ ↦ ‖iteratedFDerivWithin ℝ m (kappa ε) {0}ᶜ z‖) {0}ᶜ :=
    (hcd.continuousOn_iteratedFDerivWithin le_rfl isOpen_ne.uniqueDiffOn).norm
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ m (kappa ε) z‖) {0}ᶜ :=
    hcont_within.congr fun z hz ↦ by
      dsimp only
      rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ne.uniqueDiffOn
        (hcd.contDiffAt (isOpen_ne.mem_nhds hz)) hz]
  have hsphere_sub : Metric.sphere (0 : ℝ × ℝ) 1 ⊆ {0}ᶜ := by
    intro ω hω
    rw [Metric.mem_sphere, dist_zero_right] at hω
    intro h0
    rw [h0, norm_zero] at hω
    linarith
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
    (hcont.mono hsphere_sub)
  refine ⟨max 0 B, le_max_left 0 B, fun z hz ↦ ?_⟩
  have hznorm : 0 < ‖z‖ := norm_pos_iff.2 hz
  set ω : ℝ × ℝ := ‖z‖⁻¹ • z
  have hω_mem : ω ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hznorm), inv_mul_cancel₀ hznorm.ne']
  have hω_ne : ω ≠ 0 := hsphere_sub hω_mem
  have hz_eq : z = ‖z‖ • ω := by
    simp only [ω, smul_smul, mul_inv_cancel₀ hznorm.ne', one_smul]
  have hBω : ‖iteratedFDeriv ℝ m (kappa ε) ω‖ ≤ max 0 B :=
    le_trans (le_abs_self _) (le_trans (hB ω hω_mem) (le_max_right 0 B))
  conv_lhs => rw [hz_eq]
  rw [kappa_iteratedFDeriv_smul_of_pos ε m hznorm hω_ne, norm_smul,
    Real.norm_eq_abs, abs_of_pos (zpow_pos hznorm _), mul_comm]
  exact mul_le_mul_of_nonneg_right hBω (zpow_nonneg hznorm.le _)

/-! ### Smoothness and Flatness Bounds for `ρ` (Equation (2)) -/

/-- The flat function `rho` is `C^∞`-smooth on `ℝ`. -/
theorem rho_contDiff : ContDiff ℝ (⊤ : ℕ∞) rho :=
  expNegInvGlue.contDiff.comp (contDiff_id.pow 2)

private lemma expNegInvGlue_sq_bound_of_le_one (N : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    expNegInvGlue (u ^ 2) ≤ (N.factorial : ℝ) * |u| ^ N := by
  by_cases hu0 : u = 0
  · subst hu0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      expNegInvGlue.zero, abs_zero]; positivity
  · have hpos : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
    have hglue : expNegInvGlue (u ^ 2) = Real.exp (-(u ^ 2)⁻¹) := by
      simp [expNegInvGlue, not_le.2 hpos]
    rw [hglue]
    set y : ℝ := (u ^ 2)⁻¹
    have hy : 0 < y := inv_pos.2 hpos
    have hfact : y ^ N / (N.factorial : ℝ) ≤ Real.exp y :=
      Real.pow_div_factorial_le_exp y hy.le N
    have hexp_inv : Real.exp (-y) ≤ (N.factorial : ℝ) * (u ^ 2) ^ N := by
      rw [Real.exp_neg]
      have hposf : (0 : ℝ) < N.factorial := Nat.cast_pos.2 (Nat.factorial_pos N)
      rw [inv_le_comm₀ (Real.exp_pos y) (mul_pos hposf (pow_pos hpos N))]
      have hinv : ((N.factorial : ℝ) * (u ^ 2) ^ N)⁻¹ = y ^ N / (N.factorial : ℝ) := by
        simp only [y, inv_pow, div_eq_mul_inv, mul_inv, mul_comm]
      rwa [hinv]
    calc Real.exp (-y) ≤ (N.factorial : ℝ) * (u ^ 2) ^ N := hexp_inv
      _ = (N.factorial : ℝ) * |u| ^ (2 * N) := by rw [← sq_abs, ← pow_mul]
      _ ≤ (N.factorial : ℝ) * |u| ^ N :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (abs_nonneg u) hu (Nat.le_mul_of_pos_left N two_pos))
            (Nat.cast_nonneg _)

private lemma poly_inv_mul_expNegInvGlue_sq_bound (P : ℝ[X]) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 →
      |P.eval u⁻¹ * expNegInvGlue (u ^ 2)| ≤ C * |u| ^ N := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1),
    |P.coeff k| * ((k + N).factorial : ℝ), by positivity, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    simp only [inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      expNegInvGlue.zero, mul_zero, abs_zero]
    positivity
  · rw [abs_mul, abs_of_nonneg (expNegInvGlue.nonneg _), eval_eq_sum_range]
    have hpoly : |∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * u⁻¹ ^ k| ≤
        ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * |u⁻¹| ^ k := by
      calc |∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * u⁻¹ ^ k|
          ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k * u⁻¹ ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * |u⁻¹| ^ k := by
            simp only [abs_mul, abs_pow]
    calc |∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * u⁻¹ ^ k| * expNegInvGlue (u ^ 2)
        ≤ (∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * |u⁻¹| ^ k) *
            expNegInvGlue (u ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (expNegInvGlue.nonneg _)
      _ = ∑ k ∈ Finset.range (P.natDegree + 1),
            |P.coeff k| * (|u⁻¹| ^ k * expNegInvGlue (u ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1),
            |P.coeff k| * (((k + N).factorial : ℝ) * |u| ^ N) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := expNegInvGlue_sq_bound_of_le_one (k + N) hu
          have habsu : 0 < |u| := abs_pos.2 hu0
          rw [abs_inv, inv_pow, inv_mul_le_iff₀ (pow_pos habsu k)]
          calc expNegInvGlue (u ^ 2)
              ≤ ((k + N).factorial : ℝ) * |u| ^ (k + N) := h1
            _ = |u| ^ k * (((k + N).factorial : ℝ) * |u| ^ N) := by
                rw [pow_add]; ring
      _ = (∑ k ∈ Finset.range (P.natDegree + 1),
            |P.coeff k| * ((k + N).factorial : ℝ)) * |u| ^ N := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma iteratedDeriv_rho_eq_poly_inv_mul :
    ∀ j : ℕ, ∃ P : ℝ[X], ∀ u : ℝ,
      iteratedDeriv j rho u = P.eval u⁻¹ * expNegInvGlue (u ^ 2)
  | 0 => ⟨1, fun u ↦ by simp [rho]⟩
  | j + 1 => by
    obtain ⟨P, hP⟩ := iteratedDeriv_rho_eq_poly_inv_mul j
    refine ⟨2 * X ^ 3 * P - X ^ 2 * derivative (R := ℝ) P, fun u ↦ ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv j rho =
      fun x ↦ P.eval x⁻¹ * expNegInvGlue (x ^ 2) from funext hP]
    rcases eq_or_ne u 0 with rfl | hu
    · simp only [inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        expNegInvGlue.zero, mul_zero]
      suffices HasDerivAt (fun x : ℝ ↦ P.eval x⁻¹ * expNegInvGlue (x ^ 2)) 0 0 from this.deriv
      rw [hasDerivAt_iff_tendsto_slope]
      obtain ⟨C, hC0, hC⟩ := poly_inv_mul_expNegInvGlue_sq_bound P 2
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hC1 : 0 < C + 1 := by positivity
      have hr : 0 < min 1 (δ / (C + 1)) := lt_min zero_lt_one (div_pos hδ hC1)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with x hx
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hx
      rw [slope_def_field]
      simp only [inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        expNegInvGlue.zero, mul_zero, sub_zero, dist_zero_right, Real.norm_eq_abs, abs_div]
      by_cases hx0 : x = 0
      · subst hx0; simpa
      · have hx2 := hC x hx.1.le
        have habs : 0 < |x| := abs_pos.2 hx0
        rw [div_lt_iff₀ habs]
        calc |P.eval x⁻¹ * expNegInvGlue (x ^ 2)|
            ≤ C * |x| ^ 2 := hx2
          _ = (C * |x|) * |x| := by ring
          _ ≤ ((C + 1) * |x|) * |x| := by gcongr; linarith
          _ < ((C + 1) * (δ / (C + 1))) * |x| :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hx.2 hC1) habs
          _ = δ * |x| := by rw [mul_div_cancel₀ δ hC1.ne']
    · have hpos : 0 < u ^ 2 := sq_pos_of_ne_zero hu
      have hd_poly : HasDerivAt (fun x : ℝ ↦ P.eval x⁻¹)
          (-(derivative (R := ℝ) P).eval u⁻¹ * u⁻¹ ^ 2) u := by
        have hcomp : HasDerivAt (fun x : ℝ ↦ P.eval x⁻¹)
            ((derivative (R := ℝ) P).eval u⁻¹ * (-(u ^ 2)⁻¹)) u :=
          (P.hasDerivAt u⁻¹).comp u (hasDerivAt_inv hu)
        convert hcomp using 1
        ring
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)⁻¹))
          (Real.exp (-(u ^ 2)⁻¹) * (2 * u⁻¹ ^ 3)) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) (2 * u⁻¹ ^ 3) u := by
          have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u ^ 1) u := hasDerivAt_pow 2 u
          have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * u ^ 1) / (u ^ 2) ^ 2) u :=
            hpow.inv hpos.ne'
          convert hinv.neg using 1
          field_simp [hu]
        simpa [mul_comm] using h1.exp
      have hd_prod : HasDerivAt (fun x : ℝ ↦ P.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹))
          ((-(derivative (R := ℝ) P).eval u⁻¹ * u⁻¹ ^ 2) * Real.exp (-(u ^ 2)⁻¹) +
            P.eval u⁻¹ * (Real.exp (-(u ^ 2)⁻¹) * (2 * u⁻¹ ^ 3))) u :=
        hd_poly.mul hd_exp
      have hev : (fun x : ℝ ↦ P.eval x⁻¹ * expNegInvGlue (x ^ 2)) =ᶠ[𝓝 u]
          (fun x : ℝ ↦ P.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) := by
        filter_upwards [isOpen_ne.mem_nhds hu] with x hx
        simp [expNegInvGlue, not_le.2 (sq_pos_of_ne_zero hx)]
      have hglue : expNegInvGlue (u ^ 2) = Real.exp (-(u ^ 2)⁻¹) := by
        simp [expNegInvGlue, not_le.2 hpos]
      rw [(hd_prod.congr_of_eventuallyEq hev).deriv, hglue]
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      ring

/-- Equation (2) of the paper: for every `j, N : ℕ`, there exists `C ≥ 0` such that
`‖iteratedFDeriv ℝ j rho u‖ ≤ C * |u| ^ N` for all `|u| ≤ 1`. -/
theorem exists_bound_iteratedDeriv_rho (j N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 →
      ‖iteratedFDeriv ℝ j rho u‖ ≤ C * |u| ^ N := by
  obtain ⟨P, hP⟩ := iteratedDeriv_rho_eq_poly_inv_mul j
  obtain ⟨C, hC0, hC⟩ := poly_inv_mul_expNegInvGlue_sq_bound P N
  refine ⟨C, hC0, fun u hu ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hP]
  exact hC u hu

private lemma exists_global_bound_iteratedDeriv_rho (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, ‖iteratedFDeriv ℝ j rho u‖ ≤ M := by
  obtain ⟨P, hP⟩ := iteratedDeriv_rho_eq_poly_inv_mul j
  obtain ⟨C₀, hC₀0, hC₀⟩ := poly_inv_mul_expNegInvGlue_sq_bound P 0
  set C₁ : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|
  refine ⟨max C₀ C₁, le_trans hC₀0 (le_max_left _ _), fun u ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hP]
  by_cases hu : |u| ≤ 1
  · simpa using le_trans (hC₀ u hu) (le_max_left _ _)
  · push Not at hu
    have hinv_le : |u⁻¹| ≤ 1 := by
      rw [abs_inv]
      exact inv_le_one_of_one_le₀ hu.le
    have hpoly : |P.eval u⁻¹| ≤ C₁ := by
      rw [eval_eq_sum_range]
      calc |∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * u⁻¹ ^ k|
          ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k * u⁻¹ ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * |u⁻¹| ^ k := by
            simp only [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * 1 := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact pow_le_one₀ (abs_nonneg _) hinv_le
        _ = C₁ := by simp [C₁]
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hu
      linarith
    have hpos_u2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu_ne
    have hexp_le : expNegInvGlue (u ^ 2) ≤ 1 := by
      have hglue : expNegInvGlue (u ^ 2) = Real.exp (-(u ^ 2)⁻¹) := by
        simp [expNegInvGlue, not_le.2 hpos_u2]
      rw [hglue, Real.exp_le_one_iff]
      have : 0 ≤ (u ^ 2)⁻¹ := inv_nonneg.2 hpos_u2.le
      linarith
    rw [abs_mul, abs_of_nonneg (expNegInvGlue.nonneg _)]
    calc |P.eval u⁻¹| * expNegInvGlue (u ^ 2) ≤ C₁ * 1 :=
          mul_le_mul hpoly hexp_le (expNegInvGlue.nonneg _) (by positivity)
      _ = C₁ := mul_one _
      _ ≤ max C₀ C₁ := le_max_right _ _

/-! ### Vanishing-to-All-Orders Bounds for `ρ ∘ κ` (Equation (5)) and Proposition 2.1 -/

private lemma exists_uniform_kappa_deriv_bound (ε : ℝ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ z : ℝ × ℝ, 0 < ‖z‖ → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (kappa ε) z‖ ≤ B * ‖z‖ ^ (1 - (m : ℤ)) := by
  induction m with
  | zero =>
    exact ⟨0, le_rfl, fun k hk1 hk0 _ _ _ ↦ by omega⟩
  | succ m ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_kappa ε (m + 1)
    refine ⟨max B C, le_trans hB0 (le_max_left _ _), fun k hk1 hkm z hz0 hz1 ↦ ?_⟩
    rcases Nat.of_le_succ hkm with hkm' | rfl
    · calc ‖iteratedFDeriv ℝ k (kappa ε) z‖
          ≤ B * ‖z‖ ^ (1 - (m : ℤ)) := hB k hk1 hkm' z hz0 hz1
        _ ≤ max B C * ‖z‖ ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
            refine mul_le_mul (le_max_left _ _) ?_ (zpow_nonneg hz0.le _)
              (le_trans hB0 (le_max_left _ _))
            exact zpow_le_zpow_right_of_le_one₀ hz0 hz1 (by omega)
    · exact le_trans (hC z (norm_pos_iff.1 hz0))
        (mul_le_mul_of_nonneg_right (le_max_right B C) (zpow_nonneg hz0.le _))

private lemma exists_far_kappa_deriv_bound (ε : ℝ) (m : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ z : ℝ × ℝ, r₀ ≤ ‖z‖ →
      ‖iteratedFDeriv ℝ k (kappa ε) z‖ ≤ B := by
  induction m with
  | zero =>
    exact ⟨0, le_rfl, fun k hk1 hk0 _ _ ↦ by omega⟩
  | succ m ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_kappa ε (m + 1)
    refine ⟨max B (C * r₀ ^ (1 - ((m + 1 : ℕ) : ℤ))),
      le_trans hB0 (le_max_left _ _), fun k hk1 hkm z hz ↦ ?_⟩
    rcases Nat.of_le_succ hkm with hkm' | rfl
    · exact le_trans (hB k hk1 hkm' z hz) (le_max_left _ _)
    · have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hr₀ hz
      have hzpow : ‖z‖ ^ (1 - ((m + 1 : ℕ) : ℤ)) ≤ r₀ ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
        calc ‖z‖ ^ (1 - ((m + 1 : ℕ) : ℤ))
            = (‖z‖ ^ (m : ℕ))⁻¹ := by
              rw [show (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
          _ ≤ (r₀ ^ (m : ℕ))⁻¹ := inv_anti₀ (pow_pos hr₀ m) (pow_le_pow_left₀ hr₀.le hz m)
          _ = r₀ ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
              rw [show (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
      exact le_trans (hC z (norm_pos_iff.1 hz0))
        (le_trans (mul_le_mul_of_nonneg_left hzpow hC0) (le_max_right _ _))

private lemma exists_rho_near_bound_up_to (m N : ℕ) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ j ≤ m, ∀ u : ℝ, |u| ≤ 1 →
      ‖iteratedFDeriv ℝ j rho u‖ ≤ M₁ * |u| ^ N := by
  induction m with
  | zero =>
    obtain ⟨C₀, hC₀0, hC₀⟩ := exists_bound_iteratedDeriv_rho 0 N
    exact ⟨C₀, hC₀0, fun j hj u hu ↦ by obtain rfl := Nat.le_zero.1 hj; exact hC₀ u hu⟩
  | succ k ih =>
    obtain ⟨M₁, hM₁0, hM₁⟩ := ih
    obtain ⟨Ck, hCk0, hCk⟩ := exists_bound_iteratedDeriv_rho (k + 1) N
    refine ⟨max M₁ Ck, le_trans hM₁0 (le_max_left _ _), fun j hj u hu ↦ ?_⟩
    rcases Nat.of_le_succ hj with hj' | rfl
    · exact le_trans (hM₁ j hj' u hu)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg u) N))
    · exact le_trans (hCk u hu)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg u) N))

private lemma exists_rho_global_bound_up_to (m : ℕ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ j ≤ m, ∀ u : ℝ, ‖iteratedFDeriv ℝ j rho u‖ ≤ M₂ := by
  induction m with
  | zero =>
    obtain ⟨C₀, hC₀0, hC₀⟩ := exists_global_bound_iteratedDeriv_rho 0
    exact ⟨C₀, hC₀0, fun j hj u ↦ by obtain rfl := Nat.le_zero.1 hj; exact hC₀ u⟩
  | succ k ih =>
    obtain ⟨M₂, hM₂0, hM₂⟩ := ih
    obtain ⟨Ck, hCk0, hCk⟩ := exists_global_bound_iteratedDeriv_rho (k + 1)
    refine ⟨max M₂ Ck, le_trans hM₂0 (le_max_left _ _), fun j hj u ↦ ?_⟩
    rcases Nat.of_le_succ hj with hj' | rfl
    · exact le_trans (hM₂ j hj' u) (le_max_left _ _)
    · exact le_trans (hCk u) (le_max_right _ _)

/-- Equation (5) of the paper: for every order `m : ℕ` and exponent `L : ℕ`, there exists
`C ≥ 0` such that `‖iteratedFDeriv ℝ m (rho ∘ kappa ε) z‖ ≤ C * ‖z‖ ^ L` for all `z ≠ 0`. -/
theorem exists_bound_iteratedFDeriv_rho_comp_kappa (ε : ℝ) (m L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × ℝ, z ≠ 0 →
      ‖iteratedFDeriv ℝ m (rho ∘ kappa ε) z‖ ≤ C * ‖z‖ ^ L := by
  set α : ℝ := 1 + |ε|
  have hα : 1 ≤ α := le_add_of_nonneg_right (abs_nonneg ε)
  have hα_pos : 0 < α := by positivity
  set r₀ : ℝ := α⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.2 hα_pos
  have hr₀_le_one : r₀ ≤ 1 := inv_le_one_of_one_le₀ hα
  set N : ℕ := m * m + L
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_uniform_kappa_deriv_bound ε m
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_rho_near_bound_up_to m N
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_far_kappa_deriv_bound ε m hr₀_pos
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_rho_global_bound_up_to m
  set Pcard : ℝ := (Fintype.card (OrderedFinpartition m) : ℝ)
  set C_near : ℝ := (1 + B₁) ^ m * (Pcard * (M₁ * α ^ N))
  set C_far : ℝ := max 1 B₂ ^ m * (Pcard * M₂) * α ^ L
  refine ⟨max C_near C_far, le_trans (by positivity) (le_max_left _ _), fun z hz ↦ ?_⟩
  have hznorm : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hrho_at : ContDiffAt ℝ m rho (kappa ε z) :=
    (rho_contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hkap_at : ContDiffAt ℝ m (kappa ε) z :=
    ((kappa_contDiffOn_compl_zero ε).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (isOpen_ne.mem_nhds hz)
  by_cases hsmall : ‖z‖ ≤ r₀
  · have hz1 : ‖z‖ ≤ 1 := le_trans hsmall hr₀_le_one
    have hkap_u : |kappa ε z| ≤ 1 := by
      calc |kappa ε z| ≤ α * |z.1| := abs_kappa_le ε z
        _ ≤ α * ‖z‖ := mul_le_mul_of_nonneg_left (abs_fst_le_prod_norm z) hα_pos.le
        _ ≤ α * r₀ := mul_le_mul_of_nonneg_left hsmall hα_pos.le
        _ = 1 := mul_inv_cancel₀ hα_pos.ne'
    have hcomp := hrho_at.norm_iteratedFDeriv_comp_le_sum hkap_at
      (fun k hk1 hkm ↦ hB₁ k hk1 hkm z hznorm hz1)
    have hpow_le : max 1 (B₁ * ‖z‖ ^ (1 - (m : ℤ))) ^ m ≤
        (1 + B₁) ^ m * ‖z‖ ^ ((m : ℤ) * (1 - (m : ℤ))) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm1 : (1 : ℤ) ≤ (m : ℤ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm0)
        have hzpow1 : 1 ≤ ‖z‖ ^ (1 - (m : ℤ)) :=
          one_le_zpow_of_nonpos₀ hznorm hz1 (sub_nonpos.2 hm1)
        have hmax0 : max 1 (B₁ * ‖z‖ ^ (1 - (m : ℤ))) ≤ (1 + B₁) * ‖z‖ ^ (1 - (m : ℤ)) := by
          refine max_le ?_ ?_
          · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ (1 + B₁) * ‖z‖ ^ (1 - (m : ℤ)) :=
                  mul_le_mul (by linarith) hzpow1 zero_le_one (by positivity)
          · exact mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hznorm.le _)
        calc max 1 (B₁ * ‖z‖ ^ (1 - (m : ℤ))) ^ m
            ≤ ((1 + B₁) * ‖z‖ ^ (1 - (m : ℤ))) ^ m :=
              pow_le_pow_left₀ (by positivity) hmax0 m
          _ = (1 + B₁) ^ m * (‖z‖ ^ (1 - (m : ℤ))) ^ m := mul_pow _ _ _
          _ = (1 + B₁) ^ m * (‖z‖ ^ (1 - (m : ℤ))) ^ (m : ℤ) := by rw [zpow_natCast]
          _ = (1 + B₁) ^ m * ‖z‖ ^ ((m : ℤ) * (1 - (m : ℤ))) := by
              rw [← zpow_mul, mul_comm (1 - (m : ℤ)) (m : ℤ)]
    have hsum_le : ∑ c : OrderedFinpartition m, ‖iteratedFDeriv ℝ c.length rho (kappa ε z)‖ ≤
        Pcard * (M₁ * α ^ N) * ‖z‖ ^ (N : ℤ) := by
      calc ∑ c : OrderedFinpartition m, ‖iteratedFDeriv ℝ c.length rho (kappa ε z)‖
          ≤ ∑ _c : OrderedFinpartition m, M₁ * |kappa ε z| ^ N := by
            refine Finset.sum_le_sum fun c _ ↦ hM₁ c.length c.length_le _ hkap_u
        _ = Pcard * (M₁ * |kappa ε z| ^ N) := by
            simp [Pcard]
        _ ≤ Pcard * (M₁ * (α * ‖z‖) ^ N) := by
            gcongr
            exact le_trans (abs_kappa_le ε z)
              (mul_le_mul_of_nonneg_left (abs_fst_le_prod_norm z) hα_pos.le)
        _ = Pcard * (M₁ * α ^ N) * ‖z‖ ^ (N : ℤ) := by
            rw [mul_pow, zpow_natCast]; ring
    have hexp_ge : (L : ℤ) ≤ (m : ℤ) * (1 - (m : ℤ)) + (N : ℤ) := by
      simp only [N, Nat.cast_add, Nat.cast_mul]
      nlinarith [Nat.cast_nonneg (α := ℤ) m, Nat.cast_nonneg (α := ℤ) L]
    calc ‖iteratedFDeriv ℝ m (rho ∘ kappa ε) z‖
        ≤ max 1 (B₁ * ‖z‖ ^ (1 - (m : ℤ))) ^ m *
            ∑ c : OrderedFinpartition m, ‖iteratedFDeriv ℝ c.length rho (kappa ε z)‖ := hcomp
      _ ≤ ((1 + B₁) ^ m * ‖z‖ ^ ((m : ℤ) * (1 - (m : ℤ)))) *
            (Pcard * (M₁ * α ^ N) * ‖z‖ ^ (N : ℤ)) :=
          mul_le_mul hpow_le hsum_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = C_near * (‖z‖ ^ ((m : ℤ) * (1 - (m : ℤ))) * ‖z‖ ^ (N : ℤ)) := by
          simp only [C_near]; ring
      _ = C_near * ‖z‖ ^ ((m : ℤ) * (1 - (m : ℤ)) + (N : ℤ)) := by
          rw [← zpow_add₀ hznorm.ne']
      _ ≤ C_near * ‖z‖ ^ (L : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hznorm hz1 hexp_ge)
            (by positivity)
      _ = C_near * ‖z‖ ^ L := by rw [zpow_natCast]
      _ ≤ max C_near C_far * ‖z‖ ^ L :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hznorm.le L)
  · push Not at hsmall
    have hcomp := hrho_at.norm_iteratedFDeriv_comp_le_sum hkap_at
      (fun k hk1 hkm ↦ hB₂ k hk1 hkm z hsmall.le)
    have hsum_le : ∑ c : OrderedFinpartition m, ‖iteratedFDeriv ℝ c.length rho (kappa ε z)‖ ≤
        Pcard * M₂ := by
      calc ∑ c : OrderedFinpartition m, ‖iteratedFDeriv ℝ c.length rho (kappa ε z)‖
          ≤ ∑ _c : OrderedFinpartition m, M₂ :=
            Finset.sum_le_sum fun c _ ↦ hM₂ c.length c.length_le _
        _ = Pcard * M₂ := by simp [Pcard]
    have h1_le : 1 ≤ α * ‖z‖ := by
      calc (1 : ℝ) = α * r₀ := (mul_inv_cancel₀ hα_pos.ne').symm
        _ ≤ α * ‖z‖ := mul_le_mul_of_nonneg_left hsmall.le hα_pos.le
    have hpow_ge : 1 ≤ α ^ L * ‖z‖ ^ L := by
      rw [← mul_pow]
      exact one_le_pow₀ h1_le
    calc ‖iteratedFDeriv ℝ m (rho ∘ kappa ε) z‖
        ≤ max 1 B₂ ^ m *
            ∑ c : OrderedFinpartition m, ‖iteratedFDeriv ℝ c.length rho (kappa ε z)‖ := hcomp
      _ ≤ max 1 B₂ ^ m * (Pcard * M₂) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (max 1 B₂ ^ m * (Pcard * M₂)) * 1 := (mul_one _).symm
      _ ≤ (max 1 B₂ ^ m * (Pcard * M₂)) * (α ^ L * ‖z‖ ^ L) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = C_far * ‖z‖ ^ L := by simp only [C_far]; ring
      _ ≤ max C_near C_far * ‖z‖ ^ L :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hznorm.le L)

/-- The composition `rho ∘ kappa ε` is `C^∞`-smooth everywhere on `ℝ × ℝ`. -/
theorem rho_comp_kappa_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rho ∘ kappa ε) := by
  refine contDiff_all_iff_nat.2 (fun m ↦ ?_) (⊤ : ℕ∞)
  refine Dynamics.flatConj_contDiff_of_punctured m (by simp)
    ((rho_contDiff.of_le (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn
      ((kappa_contDiffOn_compl_zero ε).of_le (WithTop.coe_le_coe.2 le_top))) fun j hj ↦ ?_
  exact exists_bound_iteratedFDeriv_rho_comp_kappa ε j (m + 1 - j)

/-- **Proposition 2.1**: For every `ε : ℝ`, the deformation
`F_ε(x, y, t) = ρ(κ_ε(x, t)) + y^2` is `C^∞`-smooth on `ℝ^2 × ℝ`. -/
theorem counterexampleDefm_contDiff (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexampleDefm ε) := by
  let L0 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let L1 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hproj0 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (p.1 0, p.2)) :=
    L0.contDiff.prodMk contDiff_snd
  have hfun : counterexampleDefm ε =
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (rho ∘ kappa ε) (p.1 0, p.2) + (p.1 1) ^ 2) := by
    ext p; simp
  rw [hfun]
  exact ((rho_comp_kappa_contDiff ε).comp hproj0).add (L1.contDiff.pow 2)

/-- For every `ε : ℝ`, `counterexampleDefm ε` is a smooth one-parameter deformation of
`centralGerm`. -/
theorem counterexampleDefm_isOneParamDeformation (ε : ℝ) :
    IsOneParamDeformation centralGerm (counterexampleDefm ε) := by
  have hf0 : ContDiff ℝ (⊤ : ℕ∞) centralGerm := by
    have hfun : centralGerm = fun p : EuclideanSpace ℝ (Fin 2) ↦ rho (p 0) + (p 1) ^ 2 := by
      ext p; simp
    rw [hfun]
    exact (rho_contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).add
      ((EuclideanSpace.proj (1 : Fin 2)).contDiff.pow 2)
  refine ⟨hf0.contDiffAt, centralGerm_zero, (counterexampleDefm_contDiff ε).contDiffAt, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun p ↦ counterexampleDefm_zero_time ε p
  · exact Filter.Eventually.of_forall fun t ↦ counterexampleDefm_zero_space ε t

/-! ### Isolated Singularity of Each Time Slice `f_t` -/

/-- For `0 < ε < 1` and every fixed `t : ℝ`, `(0, 0)` is the unique critical point of the
time-`t` slice `counterexampleSlice ε t` on `ℝ^2`. -/
theorem counterexampleSlice_isolated_critical_point {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (counterexampleSlice ε t) p = 0 ↔ p = 0 := by
  have hcd : Differentiable ℝ (counterexampleSlice ε t) :=
    ((counterexampleDefm_contDiff ε).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  constructor
  · intro hcrit
    have hy : deriv (fun y : ℝ ↦ counterexampleSlice ε t (mkVec2 (p 0) y)) (p 1) = 0 := by
      have hline : HasDerivAt (fun y : ℝ ↦ counterexampleSlice ε t (mkVec2 (p 0) y))
          (fderiv ℝ (counterexampleSlice ε t) (mkVec2 (p 0) (p 1)) (mkVec2 0 1)) (p 1) := by
        have hmk : HasDerivAt (fun y : ℝ ↦ mkVec2 (p 0) y) (mkVec2 0 1) (p 1) := by
          have heq : (fun y : ℝ ↦ mkVec2 (p 0) y) =
              fun y : ℝ ↦ mkVec2 (p 0) 0 + y • mkVec2 0 1 := by
            ext y i; fin_cases i <;> simp
          rw [heq]
          simpa using ((hasDerivAt_id (p 1)).smul_const (mkVec2 0 1)).const_add (mkVec2 (p 0) 0)
        exact (hcd (mkVec2 (p 0) (p 1))).hasFDerivAt.comp_hasDerivAt (p 1) hmk
      rw [mkVec2_coords, hcrit] at hline
      exact hline.deriv
    have hy0 : p 1 = 0 := by
      have hy' : deriv (fun y : ℝ ↦ rho (kappa ε (p 0, t)) + y ^ 2) (p 1) = 2 * p 1 := by
        simp
      have hfun : (fun y : ℝ ↦ counterexampleSlice ε t (mkVec2 (p 0) y)) =
          fun y : ℝ ↦ rho (kappa ε (p 0, t)) + y ^ 2 := by
        ext y; simp
      rw [hfun, hy'] at hy
      linarith
    have hx : deriv (fun x : ℝ ↦ counterexampleSlice ε t (mkVec2 x (p 1))) (p 0) = 0 := by
      have hline : HasDerivAt (fun x : ℝ ↦ counterexampleSlice ε t (mkVec2 x (p 1)))
          (fderiv ℝ (counterexampleSlice ε t) (mkVec2 (p 0) (p 1)) (mkVec2 1 0)) (p 0) := by
        have hmk : HasDerivAt (fun x : ℝ ↦ mkVec2 x (p 1)) (mkVec2 1 0) (p 0) := by
          have heq : (fun x : ℝ ↦ mkVec2 x (p 1)) =
              fun x : ℝ ↦ mkVec2 0 (p 1) + x • mkVec2 1 0 := by
            ext x i; fin_cases i <;> simp
          rw [heq]
          simpa using ((hasDerivAt_id (p 0)).smul_const (mkVec2 1 0)).const_add (mkVec2 0 (p 1))
        exact (hcd (mkVec2 (p 0) (p 1))).hasFDerivAt.comp_hasDerivAt (p 0) hmk
      rw [mkVec2_coords, hcrit] at hline
      exact hline.deriv
    have hx0 : p 0 = 0 := by
      by_contra hpx
      have hzne : (p 0, t) ≠ 0 := fun h ↦ hpx (Prod.mk.inj h).1
      have hkx_ne : kappa ε (p 0, t) ≠ 0 := by
        rw [kappa_of_ne ε hzne]
        intro heq
        have hden : |t| ≤ Real.sqrt (p 0 ^ 2 + t ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        have hfrac : |t * p 0 / Real.sqrt (p 0 ^ 2 + t ^ 2)| ≤ |p 0| := by
          rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
          have hrt : 0 < Real.sqrt (p 0 ^ 2 + t ^ 2) :=
            Real.sqrt_pos.2 (norm_sq_pos_of_ne_zero hzne)
          rw [div_le_iff₀ hrt]
          calc |t| * |p 0| = |p 0| * |t| := mul_comm _ _
            _ ≤ |p 0| * Real.sqrt (p 0 ^ 2 + t ^ 2) :=
                mul_le_mul_of_nonneg_left hden (abs_nonneg _)
        have h1 : |p 0| ≤ ε * |p 0| := by
          have : p 0 = -(ε * (t * p 0 / Real.sqrt (p 0 ^ 2 + t ^ 2))) := by linarith
          calc |p 0| = |-(ε * (t * p 0 / Real.sqrt (p 0 ^ 2 + t ^ 2)))| := by rw [← this]
            _ = ε * |t * p 0 / Real.sqrt (p 0 ^ 2 + t ^ 2)| := by
                rw [abs_neg, abs_mul, abs_of_pos hε0]
            _ ≤ ε * |p 0| := mul_le_mul_of_nonneg_left hfrac hε0.le
        have : 0 < |p 0| := abs_pos.2 hpx
        nlinarith
      have hkap_diff : DifferentiableAt ℝ (fun x : ℝ ↦ kappa ε (x, t)) (p 0) := by
        have hpair : DifferentiableAt ℝ (fun x : ℝ ↦ (x, t)) (p 0) :=
          differentiableAt_id.prodMk (differentiableAt_const t)
        have hk_at : DifferentiableAt ℝ (kappa ε) (p 0, t) :=
          (((kappa_contDiffOn_compl_zero ε).of_le
            (WithTop.coe_le_coe.2 le_top)).differentiableOn one_ne_zero).differentiableAt
            (isOpen_ne.mem_nhds hzne)
        exact hk_at.comp (p 0) hpair
      have hkap_deriv : 0 < deriv (fun x : ℝ ↦ kappa ε (x, t)) (p 0) := by
        have hformula : (fun x : ℝ ↦ kappa ε (x, t)) =ᶠ[𝓝 (p 0)]
            fun x : ℝ ↦ x + ε * (t * x / Real.sqrt (x ^ 2 + t ^ 2)) := by
          filter_upwards [isOpen_ne.mem_nhds hpx] with x hx
          exact kappa_of_ne ε (fun h ↦ hx (Prod.mk.inj h).1)
        have hpos_r : 0 < p 0 ^ 2 + t ^ 2 := norm_sq_pos_of_ne_zero hzne
        have hrt_pos : 0 < Real.sqrt (p 0 ^ 2 + t ^ 2) := Real.sqrt_pos.2 hpos_r
        have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + t ^ 2) (2 * p 0 ^ 1) (p 0) :=
          (hasDerivAt_pow 2 (p 0)).add_const (t ^ 2)
        have hd_rt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + t ^ 2))
            ((2 * p 0 ^ 1) / (2 * Real.sqrt (p 0 ^ 2 + t ^ 2))) (p 0) :=
          hd_sq.sqrt hpos_r.ne'
        have hd_num : HasDerivAt (fun x : ℝ ↦ t * x) t (p 0) := by
          simpa using (hasDerivAt_id (p 0)).const_mul t
        have hd_q : HasDerivAt (fun x : ℝ ↦ t * x / Real.sqrt (x ^ 2 + t ^ 2))
            ((t * Real.sqrt (p 0 ^ 2 + t ^ 2) -
              (t * p 0) * ((2 * p 0 ^ 1) / (2 * Real.sqrt (p 0 ^ 2 + t ^ 2)))) /
              Real.sqrt (p 0 ^ 2 + t ^ 2) ^ 2) (p 0) :=
          hd_num.div hd_rt hrt_pos.ne'
        have hd_sum : HasDerivAt (fun x : ℝ ↦ x + ε * (t * x / Real.sqrt (x ^ 2 + t ^ 2)))
            (1 + ε * ((t * Real.sqrt (p 0 ^ 2 + t ^ 2) -
              (t * p 0) * ((2 * p 0 ^ 1) / (2 * Real.sqrt (p 0 ^ 2 + t ^ 2)))) /
              Real.sqrt (p 0 ^ 2 + t ^ 2) ^ 2)) (p 0) :=
          (hasDerivAt_id (p 0)).add (hd_q.const_mul ε)
        have hnum : t * Real.sqrt (p 0 ^ 2 + t ^ 2) -
            t * p 0 * (2 * p 0 ^ 1 / (2 * Real.sqrt (p 0 ^ 2 + t ^ 2))) =
            t ^ 3 / Real.sqrt (p 0 ^ 2 + t ^ 2) := by
          have hsq : Real.sqrt (p 0 ^ 2 + t ^ 2) ^ 2 = p 0 ^ 2 + t ^ 2 :=
            Real.sq_sqrt hpos_r.le
          field_simp [hrt_pos.ne']
          rw [hsq]
          ring
        have hd_tot : HasDerivAt (fun x : ℝ ↦ x + ε * (t * x / Real.sqrt (x ^ 2 + t ^ 2)))
            (1 + ε * (t ^ 3 / (Real.sqrt (p 0 ^ 2 + t ^ 2) * (p 0 ^ 2 + t ^ 2)))) (p 0) := by
          convert hd_sum using 1
          rw [hnum, Real.sq_sqrt hpos_r.le]
          field_simp [hrt_pos.ne', hpos_r.ne']
        rw [(hd_tot.congr_of_eventuallyEq hformula).deriv]
        have hcube : |t ^ 3| ≤ Real.sqrt (p 0 ^ 2 + t ^ 2) * (p 0 ^ 2 + t ^ 2) := by
          have ht_le : |t| ≤ Real.sqrt (p 0 ^ 2 + t ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
          have ht2_le : t ^ 2 ≤ p 0 ^ 2 + t ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
          calc |t ^ 3| = |t| * |t| ^ 2 := by rw [abs_pow, pow_succ', sq]
            _ = |t| * t ^ 2 := by rw [sq_abs]
            _ ≤ Real.sqrt (p 0 ^ 2 + t ^ 2) * (p 0 ^ 2 + t ^ 2) :=
                mul_le_mul ht_le ht2_le (sq_nonneg _) (Real.sqrt_nonneg _)
        have hfrac_le : |t ^ 3 / (Real.sqrt (p 0 ^ 2 + t ^ 2) * (p 0 ^ 2 + t ^ 2))| ≤ 1 := by
          rw [abs_div, abs_of_pos (mul_pos hrt_pos hpos_r), div_le_one (mul_pos hrt_pos hpos_r)]
          exact hcube
        have hneg := neg_le_of_abs_le hfrac_le
        nlinarith
      have hrho_deriv_ne : deriv rho (kappa ε (p 0, t)) ≠ 0 := by
        set u := kappa ε (p 0, t)
        have hpos_u : 0 < u ^ 2 := sq_pos_of_ne_zero hkx_ne
        have hev : rho =ᶠ[𝓝 u] fun w : ℝ ↦ Real.exp (-(w ^ 2)⁻¹) := by
          filter_upwards [isOpen_ne.mem_nhds hkx_ne] with w hw
          exact rho_of_ne_zero hw
        have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * u ^ 1) u := hasDerivAt_pow 2 u
        have hd : HasDerivAt (fun w : ℝ ↦ Real.exp (-(w ^ 2)⁻¹))
            (Real.exp (-(u ^ 2)⁻¹) * (-(-(2 * u ^ 1) / (u ^ 2) ^ 2))) u :=
          (hpow.inv hpos_u.ne').neg.exp
        rw [(hd.congr_of_eventuallyEq hev).deriv]
        have : Real.exp (-(u ^ 2)⁻¹) * -(-(2 * u ^ 1) / (u ^ 2) ^ 2) =
            2 * u * Real.exp (-(u ^ 2)⁻¹) / (u ^ 2) ^ 2 := by ring
        rw [this]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hkx_ne)
          (Real.exp_pos _).ne') (pow_ne_zero 2 hpos_u.ne')
      have hchain : HasDerivAt (fun x : ℝ ↦ counterexampleSlice ε t (mkVec2 x (p 1)))
          (deriv rho (kappa ε (p 0, t)) * deriv (fun x : ℝ ↦ kappa ε (x, t)) (p 0)) (p 0) := by
        have heq : (fun x : ℝ ↦ counterexampleSlice ε t (mkVec2 x (p 1))) =
            fun x : ℝ ↦ rho (kappa ε (x, t)) + (p 1) ^ 2 := by
          ext x; simp
        rw [heq]
        exact ((rho_contDiff.differentiable (by simp) _).hasDerivAt.comp (p 0)
          hkap_diff.hasDerivAt).add_const ((p 1) ^ 2)
      rw [hchain.deriv] at hx
      exact mul_ne_zero hrho_deriv_ne hkap_deriv.ne' hx
    ext i; fin_cases i <;> simp [hx0, hy0]
  · rintro rfl
    have h0 : HasFDerivAt (counterexampleSlice ε t)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      have hbound : ∀ p : EuclideanSpace ℝ (Fin 2),
          ‖counterexampleSlice ε t p - counterexampleSlice ε t 0 -
            (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p‖ ≤
            ((1 + |ε|) ^ 2 + 1) * ‖p‖ ^ 2 := by
        intro p
        simp only [counterexampleSlice_apply, PiLp.zero_apply, kappa_zero_left, rho_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          zero_apply, sub_zero, Real.norm_eq_abs]
        have hrho_le : rho (kappa ε (p 0, t)) ≤ (kappa ε (p 0, t)) ^ 2 := by
          by_cases hk : kappa ε (p 0, t) = 0
          · simp [hk]
          · rw [rho_of_ne_zero hk]
            have hposk : 0 < (kappa ε (p 0, t)) ^ 2 := sq_pos_of_ne_zero hk
            have h1 := Real.add_one_le_exp ((kappa ε (p 0, t)) ^ 2)⁻¹
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hposk]
            calc ((kappa ε (p 0, t)) ^ 2)⁻¹ ≤ ((kappa ε (p 0, t)) ^ 2)⁻¹ + 1 :=
                  le_add_of_nonneg_right zero_le_one
              _ ≤ Real.exp ((kappa ε (p 0, t)) ^ 2)⁻¹ := h1
        have hk_sq : (kappa ε (p 0, t)) ^ 2 ≤ ((1 + |ε|) * |p 0|) ^ 2 := by
          rw [← sq_abs (kappa ε (p 0, t))]
          refine sq_le_sq' ?_ (abs_kappa_le ε (p 0, t))
          have h1 : 0 ≤ |kappa ε (p 0, t)| := abs_nonneg _
          have h2 : 0 ≤ (1 + |ε|) * |p 0| := by positivity
          linarith
        have hp0 : |p 0| ≤ ‖p‖ := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le p 0
        have hp1 : |p 1| ≤ ‖p‖ := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le p 1
        rw [abs_of_nonneg (add_nonneg (rho_nonneg _) (sq_nonneg _))]
        calc rho (kappa ε (p 0, t)) + (p 1) ^ 2
            ≤ ((1 + |ε|) * |p 0|) ^ 2 + |p 1| ^ 2 := by
              rw [sq_abs (p 1)]; linarith
          _ ≤ ((1 + |ε|) * ‖p‖) ^ 2 + ‖p‖ ^ 2 := by gcongr
          _ = ((1 + |ε|) ^ 2 + 1) * ‖p‖ ^ 2 := by ring
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hO : (fun p : EuclideanSpace ℝ (Fin 2) ↦
          counterexampleSlice ε t p - counterexampleSlice ε t 0 -
            (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p) =O[𝓝 0]
          fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2 := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨(1 + |ε|) ^ 2 + 1, Filter.Eventually.of_forall fun p ↦ ?_⟩
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖p‖)] using hbound p
      have hlo_sq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) =o[𝓝 0]
          (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) := by
        rw [← Asymptotics.isLittleO_norm_right]
        have hsq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) =
            (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ * ‖p‖) := by ext p; ring
        rw [hsq]
        simpa using
          (Asymptotics.isBigO_refl (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖) (𝓝 0)).mul_isLittleO
            (Asymptotics.isLittleO_id_one (E'' := EuclideanSpace ℝ (Fin 2)) (F'' := ℝ)).norm_left
      simpa using hO.trans_isLittleO hlo_sq
    rw [h0.fderiv]

end Papers.arxiv_2609_17034
