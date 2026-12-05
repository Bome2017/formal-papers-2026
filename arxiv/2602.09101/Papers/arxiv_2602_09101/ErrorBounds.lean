module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2602_09101.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2602_09101.AlphaRecovery

/-!
# Sublevel Geometry, Smoothness Transfer, and PL/KL Error Bounds

Sublevel minimum attainment and global lower bounds, gradient smoothness and Lipschitzness on
compact sublevel sets, the sublevel quadratic gradient bound, Polyak–Łojasiewicz (PL), strong
convexity, and Kurdyka–Łojasiewicz (KL) error-bound interfaces, compactness globalization of local
KL inequalities, and the explicit multi-regime KL decay profile `klDecayRate` for Section 3 of
`arXiv:2602.09101v1` (*From Adam to Adam-Like Lagrangians: Second-Order Nonlocal Dynamics* by
Carlos Heredia).

## Main declarations

- **Sublevel geometry & smoothness**: `sublevelMin`, `exists_mem_sublevelSet_eq_sublevelMin`,
  `sublevelMin_le_of_mem_sublevelSet`, `sublevelMin_le`, `objectiveGap_nonneg_of_mem_sublevelSet`,
  `adamLyapunov_ge_objectiveGap`, `adamLyapunov_nonneg`, `contDiff_gradient_of_contDiff`,
  `contDiffOn_gradient_comp`, `contDiffOn_norm_gradient_sq_comp`,
  `exists_lipschitzOn_gradient_sublevelSet`,
  `norm_gradient_sq_le_two_mul_lipschitz_mul_sublevelGap`.
- **PL / strong convexity / KL interfaces & decay profile**: `IsPolyakLojasiewiczOn`,
  `isPolyakLojasiewiczOn_of_isPolyakLojasiewicz`, `existsUnique_min_of_strongConvexOn_sublevelSet`,
  `IsKurdykaLojasiewiczOn`, `exists_global_kl_on_compact`, `klDecayRate`, `klDecayRate_nonneg`,
  `antitoneOn_klDecayRate`, `tendsto_klDecayRate_atTop_zero`.

## Source correspondence

Read against `iclr_conference.tex` (`arXiv:2602.09101v1`), under
standard Lean axioms:
- Section 3 standing assumptions (`\label{sec:stability}`, lines 650–695 &
  843–847).
- Theorem 1 (`\label{thm:robust-inertial-adam}`, lines 713–736 & 905–1021): PL, strong-convexity,
  and KL geometric hypotheses and explicit decay rate `p_σ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_09101

open Filter InnerProductSpace MeasureTheory Optimization Real Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Sublevel Minimum, Smoothness Transfer, and Sublevel Descent Bound -/

/-- Minimum value `f_⋆ = inf_{θ ∈ S₀} f(θ)` of `f` on the initial sublevel set
`sublevelSet f θ₀`. -/
def sublevelMin {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (f '' sublevelSet f θ₀)

/-- Unfolding equation for `sublevelMin`. -/
theorem sublevelMin_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    sublevelMin f θ₀ = sInf (f '' sublevelSet f θ₀) := by rfl

/-- Attainment of `sublevelMin f θ₀` on a compact sublevel set when `f` is continuous. -/
theorem exists_mem_sublevelSet_eq_sublevelMin {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    (hK : IsCompact (sublevelSet f θ₀)) :
    ∃ θStar ∈ sublevelSet f θ₀, f θStar = sublevelMin f θ₀ ∧
      IsMinOn f (sublevelSet f θ₀) θStar := by
  have hne : (sublevelSet f θ₀).Nonempty := ⟨θ₀, self_mem_sublevelSet f θ₀⟩
  obtain ⟨θStar, hmem, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  have heq : f θStar = sublevelMin f θ₀ := by
    rw [sublevelMin_def]
    refine le_antisymm (le_csInf (hne.image f) ?_) (csInf_le ?_ ⟨θStar, hmem, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩; exact hmin hx
    · exact ⟨f θStar, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  exact ⟨θStar, hmem, heq, hmin⟩

/-- Lower bound `sublevelMin f θ₀ ≤ f θ` for every `θ ∈ sublevelSet f θ₀`. -/
theorem sublevelMin_le_of_mem_sublevelSet {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ θ : EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    (hK : IsCompact (sublevelSet f θ₀)) (hθ : θ ∈ sublevelSet f θ₀) :
    sublevelMin f θ₀ ≤ f θ := by
  obtain ⟨θStar, -, heq, hmin⟩ := exists_mem_sublevelSet_eq_sublevelMin hf hK
  exact heq ▸ hmin hθ

/-- Global lower bound `sublevelMin f θ₀ ≤ f θ` across all `θ ∈ EuclideanSpace ℝ (Fin d)` when
`sublevelSet f θ₀` is compact and `f` is continuous. -/
theorem sublevelMin_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    (hK : IsCompact (sublevelSet f θ₀)) (θ : EuclideanSpace ℝ (Fin d)) :
    sublevelMin f θ₀ ≤ f θ := by
  by_cases hθ : θ ∈ sublevelSet f θ₀
  · exact sublevelMin_le_of_mem_sublevelSet hf hK hθ
  · have hgt : f θ₀ < f θ := not_le.mp fun hle ↦ hθ ((mem_sublevelSet_iff f θ₀ θ).mpr hle)
    exact (sublevelMin_le_of_mem_sublevelSet hf hK (self_mem_sublevelSet f θ₀)).trans hgt.le

/-- Nonnegativity of `objectiveGap f (sublevelMin f θ₀) θ t` when `θ t ∈ sublevelSet f θ₀`. -/
theorem objectiveGap_nonneg_of_mem_sublevelSet {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : Continuous f) (hK : IsCompact (sublevelSet f θ₀))
    (hθ : θ t ∈ sublevelSet f θ₀) :
    0 ≤ objectiveGap f (sublevelMin f θ₀) θ t := by
  rw [objectiveGap_def]
  exact sub_nonneg.mpr (sublevelMin_le_of_mem_sublevelSet hf hK hθ)

/-- The Lyapunov functional dominates the objective residual: `Φ(t) ≤ V(t)` for `0 < α ≤ δ ≤ t`. -/
theorem adamLyapunov_ge_objectiveGap {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {δ t : ℝ}
    (hβ₁₀ : 0 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1)
    (hε : 0 < cfg.eps) (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ) (ht : δ ≤ t) :
    objectiveGap f fStar θ t ≤ adamLyapunov cfg f fStar θ t := by
  rw [adamLyapunov_def]
  have hμ : 0 ≤ effectiveStep cfg f θ t := by
    rw [effectiveStep_def]
    refine div_nonneg (adamEta_nonneg_of_lr_le hβ₁₀ hβ₁₁ hα hαδ ht) ?_
    have heps : 0 < adamEps cfg t :=
      lt_of_lt_of_le (mul_pos hε (sqrt_pos.mpr (sub_pos.mpr hβ₂₁)))
        (adamEps_ge_of_lr_le hε hβ₂₀ hβ₂₁ hα le_rfl hαδ ht)
    exact add_nonneg (sqrt_nonneg _) heps.le
  have hlam : 0 < momentRate cfg.lr cfg.beta1 := momentRate_pos hα hβ₁₁
  have hterm : 0 ≤ (effectiveStep cfg f θ t / (2 * momentRate cfg.lr cfg.beta1)) *
      ‖firstOrderMoment1 cfg f θ t‖ ^ 2 := by positivity
  linarith

/-- Nonnegativity of `adamLyapunov` whenever `objectiveGap` is nonnegative. -/
theorem adamLyapunov_nonneg {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {δ t : ℝ}
    (hβ₁₀ : 0 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 0 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1)
    (hε : 0 < cfg.eps) (hα : 0 < cfg.lr) (hαδ : cfg.lr ≤ δ) (ht : δ ≤ t)
    (hgap : 0 ≤ objectiveGap f fStar θ t) :
    0 ≤ adamLyapunov cfg f fStar θ t :=
  hgap.trans (adamLyapunov_ge_objectiveGap hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα hαδ ht)

/-- Smoothness transfer: if `f` is `C^{n+1}`, then `gradient f` is `C^n`. -/
theorem contDiff_gradient_of_contDiff {d : ℕ} {n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (gradient f) := by
  have heq : gradient f = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ f := by
    ext x i
    exact congrArg (fun v ↦ v i) ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_eq.mpr
      (toDual_gradient (f := f) (x := x)).symm).symm
  rw [heq]
  exact ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff).comp
    (hf.fderiv_right (by norm_cast))

/-- Composition smoothness: `C^4` objective composed with `C^3` trajectory gives `C^3` gradient
path. -/
theorem contDiffOn_gradient_comp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hf : ContDiff ℝ 4 f) (hθ : ContDiffOn ℝ 3 θ s) :
    ContDiffOn ℝ 3 (fun t ↦ gradient f (θ t)) s :=
  (contDiff_gradient_of_contDiff (n := 3) hf).comp_contDiffOn hθ

/-- Composition smoothness: `C^4` objective composed with `C^3` trajectory gives `C^3` squared
gradient norm path. -/
theorem contDiffOn_norm_gradient_sq_comp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hf : ContDiff ℝ 4 f) (hθ : ContDiffOn ℝ 3 θ s) :
    ContDiffOn ℝ 3 (fun t ↦ ‖gradient f (θ t)‖ ^ 2) s := by
  have hg := contDiffOn_gradient_comp hf hθ
  rw [show (fun t ↦ ‖gradient f (θ t)‖ ^ 2) = fun t ↦ ⟪gradient f (θ t), gradient f (θ t)⟫ from
    funext fun t ↦ (real_inner_self_eq_norm_sq _).symm]
  exact hg.inner ℝ hg

/-- Existence of a positive Lipschitz constant for `gradient f` on a compact sublevel set of a
`C^2` objective (via `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`). -/
theorem exists_lipschitzOn_gradient_sublevelSet {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f)
    (hK : IsCompact (sublevelSet f θ₀)) :
    ∃ L > 0, ∀ x ∈ sublevelSet f θ₀, ∀ y ∈ sublevelSet f θ₀,
      ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  have hloc : LocallyLipschitz (gradient f) :=
    (contDiff_gradient_of_contDiff (n := 1) hf).locallyLipschitz
  obtain ⟨L, hL⟩ := hloc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  refine ⟨((max L 1 : NNReal) : ℝ), ?_, fun x hx y hy ↦ ?_⟩
  · exact_mod_cast lt_of_lt_of_le (zero_lt_one : (0 : NNReal) < 1) (le_max_right L (1 : NNReal))
  · simpa only [dist_eq_norm] using (hL.weaken (le_max_left L (1 : NNReal))).dist_le_mul x hx y hy

/-- Sublevel quadratic gradient bound: on a compact sublevel set `sublevelSet f θ₀` where
`gradient f` is `L`-Lipschitz (`L > 0`), `‖gradient f θ‖ ^ 2 ≤ 2 * L * (f θ - sublevelMin f θ₀)`
for every `θ ∈ sublevelSet f θ₀`. -/
theorem norm_gradient_sq_le_two_mul_lipschitz_mul_sublevelGap {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : ContDiff ℝ 1 f) (hK : IsCompact (sublevelSet f θ₀)) (hL : 0 < L)
    (hlip : ∀ x ∈ sublevelSet f θ₀, ∀ y ∈ sublevelSet f θ₀,
      ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ sublevelSet f θ₀) :
    ‖gradient f θ‖ ^ 2 ≤ 2 * L * (f θ - sublevelMin f θ₀) := by
  by_cases hg0 : gradient f θ = 0
  · rw [hg0, norm_zero, sq, mul_zero]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (sublevelMin_le_of_mem_sublevelSet hf.continuous hK hθ))
  have hg_pos : 0 < ‖gradient f θ‖ := norm_pos_iff.mpr hg0
  let g := gradient f θ
  let h : ℝ → ℝ := fun s ↦ f (θ - s • g)
  have hf_diff : ∀ y, DifferentiableAt ℝ f y :=
    hf.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (-⟪gradient f (θ - s • g), g⟫) s := fun s ↦ by
    have hline : HasDerivAt (fun u : ℝ ↦ θ - u • g) (-g) s :=
      ((hasDerivAt_const s θ).fun_sub ((hasDerivAt_id' s).smul_const g)).congr_deriv (by simp)
    have hf' := (hf_diff (θ - s • g)).hasFDerivAt.comp_hasDerivAt s hline
    rw [← inner_gradient_left, inner_neg_right] at hf'
    exact hf'
  have hh_cont : Continuous h :=
    Differentiable.continuous fun s ↦ (hh_deriv s).differentiableAt
  have hdesc : ∀ {s : ℝ}, s ∈ Icc 0 (1 / L) →
      (∀ u ∈ Icc 0 s, θ - u • g ∈ sublevelSet f θ₀) →
      h s ≤ h 0 - (s - (L / 2) * s ^ 2) * ‖g‖ ^ 2 := by
    intro s hs hstay
    let ψ : ℝ → ℝ := fun u ↦ h u + (u - (L / 2) * u ^ 2) * ‖g‖ ^ 2
    have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ
        (-⟪gradient f (θ - u • g), g⟫ + (1 - L * u) * ‖g‖ ^ 2) u := fun u ↦
      (hh_deriv u).add ((((hasDerivAt_id' u).fun_sub
        (((hasDerivAt_id' u).fun_pow 2).const_mul (L / 2))).mul_const
          (‖g‖ ^ 2)).congr_deriv (by ring))
    have hanti : AntitoneOn ψ (Icc 0 s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
        (Differentiable.continuous fun u ↦ (hψ_deriv u).differentiableAt).continuousOn
        (fun u _ ↦ (hψ_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      rw [(hψ_deriv u).deriv]
      have huI : u ∈ Icc 0 s := interior_subset hu
      have hlip_u := hlip θ hθ (θ - u • g) (hstay u huI)
      have hsub_eq : θ - (θ - u • g) = u • g := by abel
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg huI.1] at hlip_u
      have hin : ⟪g - gradient f (θ - u • g), g⟫ ≤ L * u * ‖g‖ ^ 2 :=
        ((real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hlip_u (norm_nonneg _))).trans_eq (by ring)
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hin
      linarith
    have hle := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    dsimp only [ψ] at hle; linarith
  let A : Set ℝ := {s ∈ Icc 0 (1 / L) | ∀ u ∈ Icc 0 s, h u ≤ f θ₀}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, by positivity⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0; simpa [h, mem_sublevelSet_iff] using hθ⟩
  have hA_bdd : BddAbove A := ⟨1 / L, fun s hs ↦ hs.1.2⟩
  set sStar := sSup A
  have hsStar_mem : sStar ∈ Icc 0 (1 / L) :=
    ⟨le_csSup hA_bdd h0A, csSup_le ⟨0, h0A⟩ fun s hs ↦ hs.1.2⟩
  have hsStar_stay : ∀ u ∈ Icc 0 sStar, h u ≤ f θ₀ := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · by_contra! hgt
      have hopen : IsOpen (h ⁻¹' Ioi (f θ₀)) := isOpen_Ioi.preimage hh_cont
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen sStar hgt
      have hle_ub : sStar ≤ sStar - r / 2 := csSup_le ⟨0, h0A⟩ fun s hs ↦ by
        by_contra! hs_gt
        have hdist : dist s sStar < r := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith [le_csSup hA_bdd hs]⟩
        exact not_lt_of_ge (hs.2 s ⟨hs.1.1, le_rfl⟩) (hball hdist)
      linarith
    · obtain ⟨s, hsA, hus⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hlt
      exact hsA.2 u ⟨hu.1, hus.le⟩
  have hsStar_eq : sStar = 1 / L := by
    by_contra hne
    have hlt : sStar < 1 / L := lt_of_le_of_ne hsStar_mem.2 hne
    have hstep_lt : ∃ ε > 0, sStar + ε ≤ 1 / L ∧ ∀ u ∈ Icc sStar (sStar + ε), h u ≤ f θ₀ := by
      rcases eq_or_lt_of_le hsStar_mem.1 with h0 | hpos
      · have hd0 : HasDerivAt h (-(‖g‖ ^ 2)) 0 := by
          have h0d := hh_deriv 0
          rwa [zero_smul, sub_zero, show gradient f θ = g from rfl,
            real_inner_self_eq_norm_sq] at h0d
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).eventually
          (Iio_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hg_pos)))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
        obtain ⟨r, hr, hball⟩ := hslope
        refine ⟨min (r / 2) (1 / L), lt_min (half_pos hr) (by positivity),
          by rw [← h0, zero_add]; exact min_le_right _ _, fun u hu ↦ ?_⟩
        rw [← h0, zero_add] at hu
        rcases eq_or_lt_of_le hu.1 with rfl | hupos
        · simpa [h, mem_sublevelSet_iff] using hθ
        · have hne0 : u ≠ 0 := hupos.ne'
          have hdist : dist u 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hupos]
            exact hu.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
          have hneg : u⁻¹ * (h u - h 0) < 0 := by
            simpa only [smul_eq_mul, zero_add] using hball hdist hne0
          have hle0 : h 0 ≤ f θ₀ := by simpa [h, mem_sublevelSet_iff] using hθ
          have hsub_neg : h u - h 0 < 0 := by nlinarith [inv_pos.mpr hupos]
          linarith
      · have hdec := hdesc hsStar_mem fun u hu ↦ (mem_sublevelSet_iff _ _ _).mpr (hsStar_stay u hu)
        have hquad_pos : 0 < sStar - (L / 2) * sStar ^ 2 := by
          have : 1 - (L / 2) * sStar > 0 := by
            have : L * sStar < 1 := (lt_div_iff₀' hL).mp (by simpa [one_div] using hlt)
            linarith
          nlinarith
        have hstrict : h sStar < f θ₀ := by
          have hle0 : h 0 ≤ f θ₀ := by simpa [h, mem_sublevelSet_iff] using hθ
          nlinarith [sq_pos_of_pos hg_pos]
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hh_cont) sStar hstrict
        refine ⟨min (r / 2) (1 / L - sStar), lt_min (half_pos hr) (sub_pos.mpr hlt),
          by linarith [min_le_right (r / 2) (1 / L - sStar)], fun u hu ↦ ?_⟩
        have hdist : dist u sStar < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          exact (sub_le_iff_le_add'.mpr hu.2).trans_lt
            ((min_le_left _ _).trans_lt (half_lt_self hr))
        exact (hball hdist).le
    obtain ⟨ε, hε, hleL, hstep⟩ := hstep_lt
    have hmemA : sStar + ε ∈ A := ⟨⟨by linarith [hsStar_mem.1], hleL⟩, fun u hu ↦ by
      rcases le_or_gt u sStar with hle | hgt
      · exact hsStar_stay u ⟨hu.1, hle⟩
      · exact hstep u ⟨hgt.le, hu.2⟩⟩
    linarith [le_csSup hA_bdd hmemA]
  have hall : ∀ u ∈ Icc 0 (1 / L), θ - u • g ∈ sublevelSet f θ₀ := fun u hu ↦
    (mem_sublevelSet_iff _ _ _).mpr (hsStar_stay u (hsStar_eq ▸ hu))
  have hstep := hdesc ⟨by positivity, le_rfl⟩ hall
  have hmin : sublevelMin f θ₀ ≤ h (1 / L) :=
    sublevelMin_le_of_mem_sublevelSet hf.continuous hK (hall (1 / L) ⟨by positivity, le_rfl⟩)
  have hcoeff : 1 / L - (L / 2) * (1 / L) ^ 2 = 1 / (2 * L) := by field_simp [hL.ne']; ring
  rw [hcoeff] at hstep
  have h0eq : h 0 = f θ := by simp [h]
  rw [h0eq] at hstep
  have hgap : (1 / (2 * L)) * ‖g‖ ^ 2 ≤ f θ - sublevelMin f θ₀ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * L)
  have hcancel : 2 * L * (1 / (2 * L) * ‖g‖ ^ 2) = ‖g‖ ^ 2 := by field_simp [hL.ne']
  linarith

/-! ### 2. Polyak–Łojasiewicz, Strong Convexity, Kurdyka–Łojasiewicz, and Decay Profiles -/

/-- Polyak–Łojasiewicz (PL) inequality on a subset `S` with parameter `μ > 0` relative to level
`fStar`: `μ * (f θ - fStar) ≤ (1 / 2) * ‖∇f(θ)‖^2`. -/
def IsPolyakLojasiewiczOn {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (μ fStar : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ ∀ θ ∈ S, μ * (f θ - fStar) ≤ (1 / 2) * ‖gradient f θ‖ ^ 2

/-- Unfolding equivalence for `IsPolyakLojasiewiczOn`. -/
@[simp, grind =]
theorem isPolyakLojasiewiczOn_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {μ fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPolyakLojasiewiczOn S μ fStar f ↔
      0 < μ ∧ ∀ θ ∈ S, μ * (f θ - fStar) ≤ (1 / 2) * ‖gradient f θ‖ ^ 2 := Iff.rfl

/-- Restriction bridge from global `TauCeti.IsPolyakLojasiewicz` to `IsPolyakLojasiewiczOn`. -/
theorem isPolyakLojasiewiczOn_of_isPolyakLojasiewicz {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {μ fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f)) :
    IsPolyakLojasiewiczOn S μ fStar f := by
  rw [TauCeti.isPolyakLojasiewicz_iff] at hpl
  refine ⟨hpl.1, fun θ _ ↦ ?_⟩
  linarith [(hpl.2 θ).2]

/-- Strong convexity on a compact sublevel set yields a unique minimizer `θStar ∈ sublevelSet f θ₀`,
quadratic growth `(μ / 2) * ‖x - θStar‖ ^ 2 ≤ f x - sublevelMin f θ₀`, and the sublevel PL
inequality `IsPolyakLojasiewiczOn (sublevelSet f θ₀) μ (sublevelMin f θ₀) f`. -/
theorem existsUnique_min_of_strongConvexOn_sublevelSet {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hf : ContDiff ℝ 1 f) (hK : IsCompact (sublevelSet f θ₀)) (hμ : 0 < μ)
    (hsc : StrongConvexOn (sublevelSet f θ₀) μ f) :
    (∃! θStar, θStar ∈ sublevelSet f θ₀ ∧ IsMinOn f (sublevelSet f θ₀) θStar) ∧
      (∀ θStar ∈ sublevelSet f θ₀, IsMinOn f (sublevelSet f θ₀) θStar →
        ∀ x ∈ sublevelSet f θ₀,
          (μ / 2) * ‖x - θStar‖ ^ 2 ≤ f x - sublevelMin f θ₀) ∧
      IsPolyakLojasiewiczOn (sublevelSet f θ₀) μ (sublevelMin f θ₀) f := by
  obtain ⟨θStar, hmem, hval, hmin⟩ := exists_mem_sublevelSet_eq_sublevelMin hf.continuous hK
  have hf_diff : ∀ y, DifferentiableAt ℝ f y :=
    hf.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hquad : ∀ yStar ∈ sublevelSet f θ₀, IsMinOn f (sublevelSet f θ₀) yStar →
      ∀ x ∈ sublevelSet f θ₀, (μ / 2) * ‖x - yStar‖ ^ 2 ≤ f x - f yStar := by
    intro yStar hyStar hyMin x hx
    by_contra! hlt
    set D := (μ / 2) * ‖x - yStar‖ ^ 2 - (f x - f yStar)
    have hD_pos : 0 < D := sub_pos.mpr hlt
    have hnorm_pos : 0 < ‖x - yStar‖ ^ 2 := by
      have : 0 ≤ f x - f yStar := sub_nonneg.mpr (hyMin hx)
      nlinarith
    have hnorm_ne : ‖x - yStar‖ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_pos
    set t := min (1 / 2) (D / (μ * ‖x - yStar‖ ^ 2))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hD_pos (mul_pos hμ hnorm_pos))
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hconv_mem : t • x + (1 - t) • yStar ∈ sublevelSet f θ₀ :=
      hsc.1 hx hyStar ht_pos.le (sub_nonneg.mpr ht_lt1.le) (by ring)
    have hsc_ineq := hsc.2 hx hyStar ht_pos.le (sub_nonneg.mpr ht_lt1.le) (by ring)
    dsimp only [smul_eq_mul] at hsc_ineq
    have hle : f yStar ≤ t * f x + (1 - t) * f yStar - (μ / 2) * t * (1 - t) * ‖x - yStar‖ ^ 2 :=
      (hyMin hconv_mem).trans (hsc_ineq.trans_eq (by ring))
    have hdiv : (μ / 2) * (1 - t) * ‖x - yStar‖ ^ 2 ≤ f x - f yStar := by nlinarith [ht_pos]
    have ht_le : t * ((μ / 2) * ‖x - yStar‖ ^ 2) ≤ D / 2 := by
      have h1 : t ≤ D / (μ * ‖x - yStar‖ ^ 2) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (μ / 2) * ‖x - yStar‖ ^ 2)
      have hsimp : D / (μ * ‖x - yStar‖ ^ 2) * ((μ / 2) * ‖x - yStar‖ ^ 2) = D / 2 := by
        field_simp [hμ.ne', hnorm_ne]
      linarith
    dsimp only [D] at ht_le hD_pos; linarith
  have huniq : ∃! yStar, yStar ∈ sublevelSet f θ₀ ∧ IsMinOn f (sublevelSet f θ₀) yStar := by
    refine ⟨θStar, ⟨hmem, hmin⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
    have heq_f : f y = f θStar := le_antisymm (hy_min hmem) (hmin hy_mem)
    have hq := hquad θStar hmem hmin y hy_mem
    rw [heq_f, sub_self] at hq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith [sq_nonneg ‖y - θStar‖]) (sq_nonneg _))))
  refine ⟨huniq, fun yStar hyStar hyMin x hx ↦ ?_, hμ, fun x hx ↦ ?_⟩
  · have heq : f yStar = sublevelMin f θ₀ :=
      (le_antisymm (hyMin hmem) (hmin hyStar)).trans hval
    exact heq ▸ hquad yStar hyStar hyMin x hx
  · have hfirst_order : f x - f θStar ≤
        ⟪gradient f x, x - θStar⟫ - (μ / 2) * ‖x - θStar‖ ^ 2 := by
      let φ : ℝ → ℝ := fun t ↦ f (x + t • (θStar - x))
      have hφ_deriv : HasDerivAt φ ⟪gradient f x, θStar - x⟫ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • (θStar - x)) (θStar - x) 0 :=
          ((hasDerivAt_const (0 : ℝ) x).fun_add
            ((hasDerivAt_id' (0 : ℝ)).smul_const (θStar - x))).congr_deriv (by simp)
        have hc := (hf_diff (x + (0 : ℝ) • (θStar - x))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        rw [zero_smul, add_zero, ← inner_gradient_left] at hc
        exact hc
      have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).mono_left
        (nhdsWithin_mono 0 fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hu)
      have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
          t⁻¹ • (φ (0 + t) - φ 0) ≤ f θStar - f x - (μ / 2) * (1 - t) * ‖x - θStar‖ ^ 2 := by
        intro t ht
        have heq_pt : x + t • (θStar - x) = (1 - t) • x + t • θStar := by module
        have hsc_t := hsc.2 hx hmem (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        dsimp only [smul_eq_mul] at hsc_t
        rw [← heq_pt] at hsc_t
        have hsub : φ t - φ 0 ≤ t * (f θStar - f x) - (μ / 2) * (1 - t) * t * ‖x - θStar‖ ^ 2 := by
          dsimp only [φ]; simp only [zero_smul, add_zero]; linarith
        rw [zero_add, smul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr ht.1).le
        have hsimp : t⁻¹ * (t * (f θStar - f x) - (μ / 2) * (1 - t) * t * ‖x - θStar‖ ^ 2) =
            f θStar - f x - (μ / 2) * (1 - t) * ‖x - θStar‖ ^ 2 := by
          field_simp [ht.1.ne']
        linarith
      have hlim_rhs : Tendsto (fun t : ℝ ↦ f θStar - f x - (μ / 2) * (1 - t) * ‖x - θStar‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (f θStar - f x - (μ / 2) * ‖x - θStar‖ ^ 2)) := by
        have hc : Continuous
            (fun t : ℝ ↦ f θStar - f x - (μ / 2) * (1 - t) * ‖x - θStar‖ ^ 2) := by
          fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hle_lim : ⟪gradient f x, θStar - x⟫ ≤ f θStar - f x - (μ / 2) * ‖x - θStar‖ ^ 2 :=
        le_of_tendsto_of_tendsto hlim hlim_rhs
          (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound)
      have hneg : ⟪gradient f x, θStar - x⟫ = -⟪gradient f x, x - θStar⟫ := by
        rw [show θStar - x = -(x - θStar) by abel, inner_neg_right]
      linarith
    have hyoung : ⟪gradient f x, x - θStar⟫ ≤
        (1 / (2 * μ)) * ‖gradient f x‖ ^ 2 + (μ / 2) * ‖x - θStar‖ ^ 2 := by
      have hcs := real_inner_le_norm (gradient f x) (x - θStar)
      have hsq : 0 ≤ (‖gradient f x‖ / sqrt μ - sqrt μ * ‖x - θStar‖) ^ 2 := sq_nonneg _
      have hsqrt_pos : 0 < sqrt μ := sqrt_pos.mpr hμ
      have hsq_exp : (‖gradient f x‖ / sqrt μ - sqrt μ * ‖x - θStar‖) ^ 2 =
          ‖gradient f x‖ ^ 2 / μ - 2 * ‖gradient f x‖ * ‖x - θStar‖ + μ * ‖x - θStar‖ ^ 2 := by
        rw [sub_sq, div_pow, mul_pow, sq_sqrt hμ.le]
        have hmid : 2 * (‖gradient f x‖ / sqrt μ) * (sqrt μ * ‖x - θStar‖) =
            2 * ‖gradient f x‖ * ‖x - θStar‖ := by field_simp [hsqrt_pos.ne']
        linarith
      have hdiv_eq : (1 / (2 * μ)) * ‖gradient f x‖ ^ 2 = (1 / 2) * (‖gradient f x‖ ^ 2 / μ) := by
        ring
      nlinarith
    rw [← hval]
    have hgap : f x - f θStar ≤ (1 / (2 * μ)) * ‖gradient f x‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hgap hμ.le
    have hsimp : μ * ((1 / (2 * μ)) * ‖gradient f x‖ ^ 2) = (1 / 2) * ‖gradient f x‖ ^ 2 := by
      field_simp [hμ.ne']
    linarith

/-- Kurdyka–Łojasiewicz (KL) inequality on `S` with exponent `σ ∈ (0, 1)` relative to level
`fStar`: there exist `C_KL > 0` and an open neighborhood `U` of `{θ ∈ S | ∇f(θ) = 0}` such that
`C_KL * (f θ - fStar) ^ σ ≤ ‖∇f(θ)‖` for all `θ ∈ S ∩ U`. -/
def IsKurdykaLojasiewiczOn {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (σ fStar : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  σ ∈ Ioo 0 1 ∧ ∃ C_KL > 0, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen U ∧ {θ ∈ S | gradient f θ = 0} ⊆ U ∧
      ∀ θ ∈ S ∩ U, C_KL * (f θ - fStar) ^ σ ≤ ‖gradient f θ‖

/-- Unfolding equivalence for `IsKurdykaLojasiewiczOn`. -/
@[simp, grind =]
theorem isKurdykaLojasiewiczOn_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {σ fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsKurdykaLojasiewiczOn S σ fStar f ↔
      σ ∈ Ioo 0 1 ∧ ∃ C_KL > 0, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ {θ ∈ S | gradient f θ = 0} ⊆ U ∧
          ∀ θ ∈ S ∩ U, C_KL * (f θ - fStar) ^ σ ≤ ‖gradient f θ‖ := Iff.rfl

/-- Compactness globalization of the neighborhood KL property: if `S` is compact, `f` is `C^1`,
`fStar ≤ f θ` on `S`, and `IsKurdykaLojasiewiczOn S σ fStar f`, then a uniform positive constant
`C_glob > 0` satisfies `C_glob * (f θ - fStar) ^ σ ≤ ‖gradient f θ‖` on all of `S`. -/
theorem exists_global_kl_on_compact {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {σ fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hK : IsCompact S)
    (hfStar : ∀ θ ∈ S, fStar ≤ f θ) (hkl : IsKurdykaLojasiewiczOn S σ fStar f) :
    ∃ C_glob > 0, ∀ θ ∈ S, C_glob * (f θ - fStar) ^ σ ≤ ‖gradient f θ‖ := by
  obtain ⟨hσ, C_KL, hCKL, U, hU_open, hcrit, hloc⟩ := hkl
  let K := S \ U
  by_cases hKne : K.Nonempty
  · have hK_comp : IsCompact K := hK.diff hU_open
    have hg_cont : Continuous (gradient f) :=
      (contDiff_gradient_of_contDiff (n := 0) hf).continuous
    obtain ⟨θ_min, hmin_mem, hmin⟩ :=
      hK_comp.exists_isMinOn hKne hg_cont.norm.continuousOn
    have hg_min_pos : 0 < ‖gradient f θ_min‖ :=
      norm_pos_iff.mpr fun h0 ↦ hmin_mem.2 (hcrit ⟨hmin_mem.1, h0⟩)
    obtain ⟨θ_max, -, hmax⟩ := hK_comp.exists_isMaxOn hKne hf.continuous.continuousOn
    set M := (max (f θ_max - fStar) 0 + 1) ^ σ
    have hM_pos : 0 < M := rpow_pos_of_pos (by linarith [le_max_right (f θ_max - fStar) 0]) σ
    refine ⟨min C_KL (‖gradient f θ_min‖ / M),
      lt_min hCKL (div_pos hg_min_pos hM_pos), fun θ hθ ↦ ?_⟩
    by_cases hU : θ ∈ U
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (rpow_nonneg (sub_nonneg.mpr (hfStar θ hθ)) σ)).trans (hloc θ ⟨hθ, hU⟩)
    · have hθK : θ ∈ K := ⟨hθ, hU⟩
      have hle_max : f θ ≤ f θ_max := isMaxOn_iff.mp hmax θ hθK
      have hgap_le : (f θ - fStar) ^ σ ≤ M :=
        rpow_le_rpow (sub_nonneg.mpr (hfStar θ hθ))
          (by linarith [hle_max, le_max_left (f θ_max - fStar) 0]) hσ.1.le
      calc min C_KL (‖gradient f θ_min‖ / M) * (f θ - fStar) ^ σ
          ≤ (‖gradient f θ_min‖ / M) * M :=
            mul_le_mul (min_le_right _ _) hgap_le
              (rpow_nonneg (sub_nonneg.mpr (hfStar θ hθ)) σ) (div_pos hg_min_pos hM_pos).le
        _ = ‖gradient f θ_min‖ := div_mul_cancel₀ _ hM_pos.ne'
        _ ≤ ‖gradient f θ‖ := isMinOn_iff.mp hmin θ hθK
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hKne
    exact ⟨C_KL, hCKL, fun θ hθ ↦ hloc θ ⟨hθ, hKne hθ⟩⟩

/-- Canonical KL decay profile `p_σ(s)` solving `p'(s) = -(k₁ / 2) * p(s) ^ (2 * σ)` with initial
level `Φ₀` across all three KL regimes:
- `σ < 1 / 2`: finite-time extinction `max(Φ₀^(1-2σ) - (1-2σ)(k₁/2)s, 0)^(1/(1-2σ))`,
- `σ = 1 / 2`: exponential decay `Φ₀ * exp(-(k₁/2) * s)`,
- `σ > 1 / 2`: algebraic power-law decay `(Φ₀^(-(2σ-1)) + (2σ-1)(k₁/2)s)^(-1/(2σ-1))`. -/
def klDecayRate (σ Φ₀ k₁ s : ℝ) : ℝ :=
  if Φ₀ ≤ 0 then 0
  else if σ < 1 / 2 then
    (max (Φ₀ ^ (1 - 2 * σ) - (1 - 2 * σ) * (k₁ / 2) * s) 0) ^ (1 / (1 - 2 * σ))
  else if σ = 1 / 2 then
    Φ₀ * exp (-(k₁ / 2) * s)
  else
    (Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * s) ^ (-(1 / (2 * σ - 1)))

/-- Unfolding equation for `klDecayRate`. -/
theorem klDecayRate_def (σ Φ₀ k₁ s : ℝ) :
    klDecayRate σ Φ₀ k₁ s =
      if Φ₀ ≤ 0 then 0
      else if σ < 1 / 2 then
        (max (Φ₀ ^ (1 - 2 * σ) - (1 - 2 * σ) * (k₁ / 2) * s) 0) ^ (1 / (1 - 2 * σ))
      else if σ = 1 / 2 then
        Φ₀ * exp (-(k₁ / 2) * s)
      else
        (Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * s) ^ (-(1 / (2 * σ - 1))) := by rfl

/-- Nonnegativity of `klDecayRate` for `0 < k₁` and `0 ≤ s`. -/
theorem klDecayRate_nonneg {σ Φ₀ k₁ s : ℝ} (hk₁ : 0 < k₁) (hs : 0 ≤ s) :
    0 ≤ klDecayRate σ Φ₀ k₁ s := by
  rw [klDecayRate_def]
  split_ifs with h0 hlt heq
  · exact le_rfl
  · exact rpow_nonneg (le_max_right _ _) _
  · exact mul_nonneg (by linarith) (exp_nonneg _)
  · have hgt : 1 / 2 < σ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hΦ : 0 < Φ₀ := not_le.mp h0
    have h2σ : 0 < 2 * σ - 1 := by linarith
    have hbase : 0 < Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * s := by
      have h1 : 0 < Φ₀ ^ (-(2 * σ - 1)) := rpow_pos_of_pos hΦ _
      have h2 : 0 ≤ (2 * σ - 1) * (k₁ / 2) * s := mul_nonneg (mul_nonneg h2σ.le (by positivity)) hs
      linarith
    exact rpow_nonneg hbase.le _

/-- Monotone decay of `klDecayRate` on `[0, ∞)`. -/
theorem antitoneOn_klDecayRate {σ Φ₀ k₁ : ℝ} (hk₁ : 0 < k₁) :
    AntitoneOn (klDecayRate σ Φ₀ k₁) (Ici 0) := by
  intro s₁ hs₁ s₂ _ hle
  rw [klDecayRate_def, klDecayRate_def]
  split_ifs with h0 hlt heq
  · exact le_rfl
  · have hpos : 0 < 1 - 2 * σ := by linarith
    have hmul : (1 - 2 * σ) * (k₁ / 2) * s₁ ≤ (1 - 2 * σ) * (k₁ / 2) * s₂ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    exact rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith)) (by positivity)
  · have hΦ : 0 < Φ₀ := not_le.mp h0
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hk₁])) hΦ.le
  · have hgt : 1 / 2 < σ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hΦ : 0 < Φ₀ := not_le.mp h0
    have h2σ : 0 < 2 * σ - 1 := by linarith
    have hb1 : 0 < Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * s₁ := by
      have h1 : 0 < Φ₀ ^ (-(2 * σ - 1)) := rpow_pos_of_pos hΦ _
      have h2 : 0 ≤ (2 * σ - 1) * (k₁ / 2) * s₁ :=
        mul_nonneg (mul_nonneg h2σ.le (by positivity)) hs₁
      linarith
    have hmul : (2 * σ - 1) * (k₁ / 2) * s₁ ≤ (2 * σ - 1) * (k₁ / 2) * s₂ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    exact rpow_le_rpow_of_nonpos hb1 (by linarith) (by rw [neg_nonpos]; positivity)

/-- Vanishing at infinity `klDecayRate σ Φ₀ k₁ s → 0` as `s → ∞` for every `σ ∈ (0, 1)` and
`0 < k₁`. -/
theorem tendsto_klDecayRate_atTop_zero {σ Φ₀ k₁ : ℝ} (hk₁ : 0 < k₁) :
    Tendsto (klDecayRate σ Φ₀ k₁) atTop (𝓝 0) := by
  by_cases h0 : Φ₀ ≤ 0
  · have hfun : klDecayRate σ Φ₀ k₁ = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ by simp [klDecayRate_def, h0]
    rw [hfun]; exact tendsto_const_nhds
  have hΦ : 0 < Φ₀ := not_le.mp h0
  by_cases hlt : σ < 1 / 2
  · have hpos : 0 < 1 - 2 * σ := by linarith
    have hev : klDecayRate σ Φ₀ k₁ =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ici_mem_atTop (Φ₀ ^ (1 - 2 * σ) / ((1 - 2 * σ) * (k₁ / 2)))] with s hs
      simp only [klDecayRate_def, h0, hlt, ↓reduceIte]
      have hle : Φ₀ ^ (1 - 2 * σ) - (1 - 2 * σ) * (k₁ / 2) * s ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (1 - 2 * σ) * (k₁ / 2))
        rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith
      rw [max_eq_right hle, zero_rpow (by positivity)]
    exact tendsto_const_nhds.congr' hev.symm
  by_cases heq : σ = 1 / 2
  · have hfun : klDecayRate σ Φ₀ k₁ = fun s ↦ Φ₀ * exp (-(k₁ / 2) * s) :=
      funext fun s ↦ by simp only [klDecayRate_def, h0, heq, lt_irrefl, ↓reduceIte]
    rw [hfun]
    have hexp : Tendsto (fun s : ℝ ↦ exp (-(k₁ / 2) * s)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa only [mul_zero] using hexp.const_mul Φ₀
  · have hgt : 1 / 2 < σ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have h2σ : 0 < 2 * σ - 1 := by linarith
    have hfun : klDecayRate σ Φ₀ k₁ = fun s ↦
        (Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * s) ^ (-(1 / (2 * σ - 1))) :=
      funext fun s ↦ by simp only [klDecayRate_def, h0, hlt, heq, ↓reduceIte]
    rw [hfun]
    have hlin : Tendsto (fun s : ℝ ↦ Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * s)
        atTop atTop :=
      tendsto_atTop_add_const_left atTop _
        (tendsto_id.const_mul_atTop (mul_pos h2σ (half_pos hk₁)))
    exact (tendsto_rpow_neg_atTop (one_div_pos.mpr h2σ)).comp hlin

end Papers.arxiv_2602_09101
