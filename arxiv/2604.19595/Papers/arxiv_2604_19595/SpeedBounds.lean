module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.Defs
public import Papers.arxiv_2604_19595.SingularFluxODE

/-!
# Shock Wavefront Speed Analysis, Explicit Bounds, and Hyperbolic Counterpart

This module formalizes in Lean with standard axioms the Rankine–Hugoniot speed analysis, continuity
and strict antitonicity of the shock speed $c^*(\varphi_\ell)$ on the admissible interval
$\mathcal{I}$, the minimal-speed state $\varphi_\ell^* = \max \mathcal{I}$, explicit critical-speed
and integral-supremum speed bounds, endpoint sign regimes, and the hyperbolic balance-law
counterpart with Lax characteristic-speed inequalities for $u_t = P(u)_{xx} + g(u)$.

## Main declarations

- `Papers.arxiv_2604_19595.rightFluxKernel`, `Papers.arxiv_2604_19595.leftReflectedKernel`,
  `Papers.arxiv_2604_19595.rightFluxSol`, `Papers.arxiv_2604_19595.leftFluxSol`: canonical right
  and left singular flux kernels and solutions on $[\beta, 1]$ and $[0, \alpha]$, with smoothness,
  sign, speed monotonicity, global Lipschitz dependence, and linear kernel bounds.
- `Papers.arxiv_2604_19595.shockMismatch`, `Papers.arxiv_2604_19595.shockSpeed`,
  `Papers.arxiv_2604_19595.continuousOn_shockSpeed`,
  `Papers.arxiv_2604_19595.strictAntiOn_shockSpeed`,
  `Papers.arxiv_2604_19595.minSpeedLeftState`: Rankine–Hugoniot mismatch $\mathcal{F}(c,
  \varphi_\ell)$, unique admissible shock speed $c^*(\varphi_\ell)$, quotient formula, continuity,
  strict antitonicity on $\mathcal{I}$, and minimal-speed state characterization.
- `Papers.arxiv_2604_19595.upperSpeedIntegralSup`,
  `Papers.arxiv_2604_19595.lowerSpeedIntegralSup`,
  `Papers.arxiv_2604_19595.criticalRightSpeed`, `Papers.arxiv_2604_19595.criticalLeftSpeed`,
  `Papers.arxiv_2604_19595.shockSpeed_bounds_of_lt`,
  `Papers.arxiv_2604_19595.prop_cStar_bounds`: critical semi-wavefront speeds $c^*_{1\beta}$,
  $c^*_{\alpha 0}$, two-sided square-root estimates, general speed bounds under $P(0) < P(1)$, and
  endpoint sign estimates.
- `Papers.arxiv_2604_19595.combinedFluxSol`, `Papers.arxiv_2604_19595.characteristicSpeed`,
  `Papers.arxiv_2604_19595.neg_deriv_combinedFluxSol_eq_characteristicSpeed`,
  `Papers.arxiv_2604_19595.characteristicSpeed_lt_self`,
  `Papers.arxiv_2604_19595.lt_characteristicSpeed_self`: combined flux profile on
  $[0, \alpha] \cup [\beta, 1]$, hyperbolic characteristic speed $\lambda(u)$, Rankine–Hugoniot
  chord-slope identity, and Lax shock inequalities.

## Source correspondence

- Minimal-speed left state $\varphi_\ell^* = \max \mathcal{I}$ (Introduction, lines 452–467):
  `minSpeedLeftState`, `minSpeedLeftState_mem`, `shockSpeed_minSpeedLeftState_le`,
  `minSpeedLeftState_eq_alpha`, `minSpeedLeftState_eq_admissibleInvMap_one`.
- Right and left singular boundary-value problems (`\label{e:z_r}`, Proposition 4.1
  `\label{p:twins}`): `rightFluxKernel`, `leftReflectedKernel`, `rightFluxSol`, `leftFluxSol`.
- Theorem 1.1(1) speed existence, uniqueness, continuity, and strict monotonicity (Section 5.2,
  lines 1451–1540):
  `shockMismatch`, `existsUnique_shockMismatch_eq_zero`, `shockSpeed`,
  `shockSpeed_eq_neg_sub_div`, `continuousOn_shockSpeed`, `hasDerivAt_shockMismatch_state`,
  `strictAntiOn_shockSpeed`.
- Speed estimates (Section 5.3, Proposition 5.3 `\label{prop:c*_bounds}`, Remark 5.3
  `\label{r:skkwe}`, Remark 5.4, lines
  1542–1650): `upperSpeedIntegralSup`, `lowerSpeedIntegralSup`, `criticalRightSpeed`,
  `criticalLeftSpeed`, `criticalRightSpeed_bounds`, `neg_criticalLeftSpeed_bounds`,
  `shockSpeed_bounds_of_lt`, `prop_cStar_bounds`, `shockSpeed_zero_bounds_of_potential_beta_eq`,
  `shockSpeed_alpha_bounds_of_potential_one_eq`, `shockSpeed_zero_pos_of_potential_beta_lt`,
  `shockSpeed_admissibleInvMap_one_neg_of_potential_one_lt`.
- Hyperbolic balance-law counterpart and Lax entropy condition (Section 5.4, Figure
  `\label{f:cz}`, lines 1653–1700): `combinedFluxSol`,
  `characteristicSpeed`, `diffusivity_mul_reaction_div_combinedFluxSol_pos`,
  `diffusivity_mul_reaction_div_combinedFluxSol_neg`,
  `neg_deriv_combinedFluxSol_eq_characteristicSpeed`, `slope_neg_combinedFluxSol_shockSpeed`,
  `characteristicSpeed_lt_self`, `lt_characteristicSpeed_self`.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2604_19595

noncomputable section

/-! ### 1. Right and Left Canonical Singular Flux Profiles -/

private lemma alpha_lt_beta_of_ord {α γ β : ℝ} (hord : IsOrderedThresholds α γ β) : α < β :=
  hord.2.1.trans hord.2.2.1

private lemma beta_pos_of_ord {α γ β : ℝ} (hord : IsOrderedThresholds α γ β) : 0 < β :=
  hord.1.trans (alpha_lt_beta_of_ord hord)

private lemma alpha_lt_one_of_ord {α γ β : ℝ} (hord : IsOrderedThresholds α γ β) : α < 1 :=
  (alpha_lt_beta_of_ord hord).trans hord.2.2.2

private lemma hasDerivAt_diffusivity_of_mem_Ioo {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (diffusivity P) (deriv (diffusivity P) u) u :=
  (((contDiffOn_diffusivity hP).differentiableOn (by norm_num) u
    (Ioo_subset_Icc_self hu)).differentiableAt (Icc_mem_nhds hu.1 hu.2)).hasDerivAt

private lemma hasDerivAt_mul_of_eq_zero {f g : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hf0 : f x = 0) (hg : ContinuousAt g x) :
    HasDerivAt (fun u ↦ f u * g u) (f' * g x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') := hasDerivAt_iff_tendsto_slope.mp hf
  have h2 : Tendsto g (𝓝[≠] x) (𝓝 (g x)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine (h1.mul h2).congr fun u ↦ ?_
  rw [slope_def_field, slope_def_field, hf0]
  ring

/-- Right-hand flux kernel $K_r(u) := D(u)\,g(u)$ on $[\beta, 1]$. -/
def rightFluxKernel (P g : ℝ → ℝ) (u : ℝ) : ℝ := diffusivity P u * g u
theorem rightFluxKernel_def (P g : ℝ → ℝ) :
    rightFluxKernel P g = fun u ↦ diffusivity P u * g u := rfl
@[simp, grind =] theorem rightFluxKernel_apply (P g : ℝ → ℝ) (u : ℝ) :
    rightFluxKernel P g u = diffusivity P u * g u := rfl

/-- Reflected left-hand flux kernel $K_\ell(u) := \widetilde{D}(u)\,\tilde{g}(u)$ on
$[1 - \alpha, 1]$. -/
def leftReflectedKernel (P g : ℝ → ℝ) (u : ℝ) : ℝ := diffusivity (tildeFun P) u * tildeFun g u
theorem leftReflectedKernel_def (P g : ℝ → ℝ) :
    leftReflectedKernel P g = fun u ↦ diffusivity (tildeFun P) u * tildeFun g u := rfl
@[simp, grind =] theorem leftReflectedKernel_apply (P g : ℝ → ℝ) (u : ℝ) :
    leftReflectedKernel P g u = diffusivity (tildeFun P) u * tildeFun g u := rfl
theorem leftReflectedKernel_eq_rightFluxKernel_tilde (P g : ℝ → ℝ) :
    leftReflectedKernel P g = rightFluxKernel (tildeFun P) (tildeFun g) := rfl

/-- Canonical right-hand singular flux profile $z_c$ on $[\beta, 1]$. -/
def rightFluxSol (P g : ℝ → ℝ) (β c u : ℝ) : ℝ :=
  singularFluxSol β (rightFluxKernel P g) c u
theorem rightFluxSol_def (P g : ℝ → ℝ) (β c : ℝ) :
    rightFluxSol P g β c = singularFluxSol β (rightFluxKernel P g) c := rfl
@[simp, grind =] theorem rightFluxSol_apply (P g : ℝ → ℝ) (β c u : ℝ) :
    rightFluxSol P g β c u = singularFluxSol β (rightFluxKernel P g) c u := rfl

/-- Canonical left-hand singular flux profile $z_c$ on $[0, \alpha]$, defined via the reflected
boundary-value problem on $[1 - \alpha, 1]$ with opposite speed $-c$. -/
def leftFluxSol (P g : ℝ → ℝ) (α c u : ℝ) : ℝ :=
  singularFluxSol (1 - α) (leftReflectedKernel P g) (-c) (1 - u)
theorem leftFluxSol_def (P g : ℝ → ℝ) (α c : ℝ) :
    leftFluxSol P g α c =
      fun u ↦ singularFluxSol (1 - α) (leftReflectedKernel P g) (-c) (1 - u) := rfl
@[simp, grind =] theorem leftFluxSol_apply (P g : ℝ → ℝ) (α c u : ℝ) :
    leftFluxSol P g α c u = singularFluxSol (1 - α) (leftReflectedKernel P g) (-c) (1 - u) := rfl
theorem leftFluxSol_eq_rightFluxSol_tilde (P g : ℝ → ℝ) (α c u : ℝ) :
    leftFluxSol P g α c u = rightFluxSol (tildeFun P) (tildeFun g) (1 - α) (-c) (1 - u) := rfl

section KernelAndProfileProperties
variable {P g : ℝ → ℝ} {α γ β : ℝ}

/-- Continuity of `rightFluxKernel P g` on $[\beta, 1]$. -/
theorem continuousOn_rightFluxKernel (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) :
    ContinuousOn (rightFluxKernel P g) (Icc β 1) := by
  have hsub : Icc β 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (beta_pos_of_ord hord).le
  exact ((continuousOn_diffusivity hR.1).mono hsub).mul (hR.2.1.mono hsub)

/-- Strict positivity of `rightFluxKernel P g` on $(\beta, 1)$. -/
theorem rightFluxKernel_pos (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) : ∀ u ∈ Ioo β 1, 0 < rightFluxKernel P g u := fun u hu ↦
  mul_pos (hP.1 u (Or.inr hu)) (hG.2.2.2 u ⟨hord.2.2.1.trans hu.1, hu.2⟩)

/-- Nonnegativity of `rightFluxKernel P g` on $[\beta, 1]$. -/
theorem rightFluxKernel_nonneg (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    ∀ u ∈ Icc β 1, 0 ≤ rightFluxKernel P g u := by
  intro u hu
  have hD := diffusivity_nonneg_on_Icc_beta_one hR.1 hord.1 (alpha_lt_beta_of_ord hord)
    hord.2.2.2 hP u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp [rightFluxKernel, hG.2.1]
  · exact mul_nonneg hD (hG.2.2.2 u ⟨hord.2.2.1.trans_le hu.1, hu1⟩).le

/-- Vanishing of `rightFluxKernel P g` at the threshold $\beta$. -/
theorem rightFluxKernel_beta_eq_zero (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) : rightFluxKernel P g β = 0 := by
  rw [rightFluxKernel_apply,
    diffusivity_beta_eq_zero hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP, zero_mul]

/-- Linear upper bound on `rightFluxKernel P g` on $(\beta, 1]$ near the threshold $\beta$. -/
theorem exists_linear_upper_bound_rightFluxKernel (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) :
    ∃ L ≥ 0, ∀ u ∈ Ioc β 1, rightFluxKernel P g u ≤ L * (u - β) := by
  have hd_c1 : ContDiffOn ℝ 1 (diffusivity P) (Icc 0 1) := contDiffOn_diffusivity hR.1
  let D₂ : ℝ → ℝ := derivWithin (diffusivity P) (Icc 0 1)
  have hD₂_cont : ContinuousOn D₂ (Icc 0 1) :=
    (hd_c1.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 0) le_rfl).continuousOn
  obtain ⟨x₁, _, hmaxD⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hD₂_cont.abs
  obtain ⟨x₂, _, hmaxG⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hR.2.1.abs
  let M_D : ℝ := |D₂ x₁|
  let M_g : ℝ := |g x₂|
  refine ⟨M_D * M_g, mul_nonneg (abs_nonneg _) (abs_nonneg _), fun u hu ↦ ?_⟩
  have hβ0 : 0 < β := beta_pos_of_ord hord
  have hsub : Icc β u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hβ0.le hu.2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (diffusivity P) D₂ hu.1
    ((continuousOn_diffusivity hR.1).mono hsub) fun v hv ↦ by
      have hvIoo : v ∈ Ioo (0 : ℝ) 1 := ⟨hβ0.trans hv.1, hv.2.trans_le hu.2⟩
      have hd := hasDerivAt_diffusivity_of_mem_Ioo hR.1 hvIoo
      have heq : D₂ v = deriv (diffusivity P) v :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hvIoo.1 hvIoo.2)
      rwa [heq]
  have hDβ := diffusivity_beta_eq_zero hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP
  have hDu_eq : diffusivity P u = D₂ ξ * (u - β) := by
    have hslope' : D₂ ξ * (u - β) = diffusivity P u - diffusivity P β :=
      (eq_div_iff (sub_pos.mpr hu.1).ne').mp hslope
    linarith [hDβ]
  have hD_le : diffusivity P u ≤ M_D * (u - β) := by
    rw [hDu_eq]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hmaxD (hsub (Ioo_subset_Icc_self hξ)))) (sub_pos.mpr hu.1).le
  have hD_nn := diffusivity_nonneg_on_Icc_beta_one hR.1 hord.1 (alpha_lt_beta_of_ord hord)
    hord.2.2.2 hP u (Ioc_subset_Icc_self hu)
  have hg_le : g u ≤ M_g := (le_abs_self _).trans (hmaxG ⟨hβ0.le.trans hu.1.le, hu.2⟩)
  calc rightFluxKernel P g u = diffusivity P u * g u := rfl
    _ ≤ diffusivity P u * M_g := mul_le_mul_of_nonneg_left hg_le hD_nn
    _ ≤ (M_D * (u - β)) * M_g := mul_le_mul_of_nonneg_right hD_le (abs_nonneg _)
    _ = (M_D * M_g) * (u - β) := by ring

/-- Continuity of `leftReflectedKernel P g` on $[1 - \alpha, 1]$. -/
theorem continuousOn_leftReflectedKernel (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) :
    ContinuousOn (leftReflectedKernel P g) (Icc (1 - α) 1) :=
  continuousOn_rightFluxKernel hR.tilde hord.tilde

/-- Strict positivity of `leftReflectedKernel P g` on $(1 - \alpha, 1)$. -/
theorem leftReflectedKernel_pos (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    ∀ u ∈ Ioo (1 - α) 1, 0 < leftReflectedKernel P g u :=
  rightFluxKernel_pos hord.tilde
    (hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1) hG.tilde

/-- Nonnegativity of `leftReflectedKernel P g` on $[1 - \alpha, 1]$. -/
theorem leftReflectedKernel_nonneg (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    ∀ u ∈ Icc (1 - α) 1, 0 ≤ leftReflectedKernel P g u :=
  rightFluxKernel_nonneg hR.tilde hord.tilde
    (hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1) hG.tilde

/-- Vanishing of `leftReflectedKernel P g` at $1 - \alpha$. -/
theorem leftReflectedKernel_one_sub_alpha_eq_zero (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) :
    leftReflectedKernel P g (1 - α) = 0 :=
  rightFluxKernel_beta_eq_zero hR.tilde hord.tilde
    (hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1)

/-- Linear upper bound on `leftReflectedKernel P g` on $(1 - \alpha, 1]$. -/
theorem exists_linear_upper_bound_leftReflectedKernel (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) :
    ∃ L ≥ 0, ∀ u ∈ Ioc (1 - α) 1, leftReflectedKernel P g u ≤ L * (u - (1 - α)) :=
  exists_linear_upper_bound_rightFluxKernel hR.tilde hord.tilde
    (hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1)

/-- `rightFluxSol P g β c` solves the singular flux BVP on $[\beta, 1]$. -/
theorem isSingularFluxBVPSol_rightFluxSol (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) : IsSingularFluxBVPSol β (rightFluxKernel P g) c (rightFluxSol P g β c) :=
  singularFluxSol_spec hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) c

/-- Continuity of `rightFluxSol P g β c` on $[\beta, 1]$. -/
theorem continuousOn_rightFluxSol (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ContinuousOn (rightFluxSol P g β c) (Icc β 1) :=
  (isSingularFluxBVPSol_rightFluxSol hR hord hP hG c).continuousOn

/-- Terminal boundary condition `rightFluxSol P g β c 1 = 0`. -/
theorem rightFluxSol_one (P g : ℝ → ℝ) (β c : ℝ) : rightFluxSol P g β c 1 = 0 :=
  singularFluxSol_one β (rightFluxKernel P g) c

/-- Strict negativity of `rightFluxSol P g β c` on $(\beta, 1)$. -/
theorem rightFluxSol_neg (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ∀ u ∈ Ioo β 1, rightFluxSol P g β c u < 0 :=
  fun _ hu ↦ (isSingularFluxBVPSol_rightFluxSol hR hord hP hG c).neg_of_mem_Ioo hu

/-- Nonpositivity of `rightFluxSol P g β c` on $[\beta, 1]$. -/
theorem rightFluxSol_nonpos (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ∀ u ∈ Icc β 1, rightFluxSol P g β c u ≤ 0 :=
  (isSingularFluxBVPSol_rightFluxSol hR hord hP hG c).nonpos

/-- Differential equation satisfied by `rightFluxSol P g β c` on $(\beta, 1)$. -/
theorem hasDerivAt_rightFluxSol (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo β 1) :
    HasDerivAt (rightFluxSol P g β c)
      (-c - diffusivity P u * g u / rightFluxSol P g β c u) u :=
  (isSingularFluxBVPSol_rightFluxSol hR hord hP hG c).hasDerivAt hu

/-- Monotonicity of `rightFluxSol` with respect to the speed parameter $c$ on $[\beta, 1]$. -/
theorem rightFluxSol_le_of_le (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ∀ u ∈ Icc β 1, rightFluxSol P g β c₁ u ≤ rightFluxSol P g β c₂ u :=
  singularFluxSol_le_of_le hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) hc

/-- Pointwise monotonicity of `c ↦ rightFluxSol P g β c u` for $u \in [\beta, 1]$. -/
theorem monotone_rightFluxSol_speed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {u : ℝ} (hu : u ∈ Icc β 1) :
    Monotone (fun c ↦ rightFluxSol P g β c u) :=
  fun _ _ hc ↦ rightFluxSol_le_of_le hR hord hP hG hc u hu

/-- Strict monotonicity of `rightFluxSol` with respect to $c$ on $(\beta, 1)$. -/
theorem rightFluxSol_lt_of_lt (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    ∀ u ∈ Ioo β 1, rightFluxSol P g β c₁ u < rightFluxSol P g β c₂ u :=
  singularFluxSol_lt_of_lt hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) hc

/-- Pointwise strict monotonicity of `c ↦ rightFluxSol P g β c u` for $u \in (\beta, 1)$. -/
theorem strictMono_rightFluxSol_speed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {u : ℝ} (hu : u ∈ Ioo β 1) :
    StrictMono (fun c ↦ rightFluxSol P g β c u) :=
  fun _ _ hc ↦ rightFluxSol_lt_of_lt hR hord hP hG hc u hu

/-- Global $(1 - \beta)$-Lipschitz dependence of `rightFluxSol` on $c$ across $[\beta, 1]$. -/
theorem abs_rightFluxSol_sub_le (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c₁ c₂ : ℝ) {u : ℝ} (hu : u ∈ Icc β 1) :
    |rightFluxSol P g β c₁ u - rightFluxSol P g β c₂ u| ≤ (1 - β) * |c₁ - c₂| :=
  abs_singularFluxSol_sub_le_left hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) c₁ c₂ hu

/-- Continuity of `c ↦ rightFluxSol P g β c u` for each $u \in [\beta, 1]$. -/
theorem continuous_rightFluxSol_speed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {u : ℝ} (hu : u ∈ Icc β 1) :
    Continuous (fun c ↦ rightFluxSol P g β c u) :=
  continuous_singularFluxSol_speed hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) hu

/-- Continuity of `leftFluxSol P g α c` on $[0, \alpha]$. -/
theorem continuousOn_leftFluxSol (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ContinuousOn (leftFluxSol P g α c) (Icc 0 α) := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  exact (continuousOn_rightFluxSol hR.tilde hord.tilde hP' hG.tilde (-c)).comp
    (continuousOn_const.sub continuousOn_id) fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Boundary condition `leftFluxSol P g α c 0 = 0`. -/
theorem leftFluxSol_zero (P g : ℝ → ℝ) (α c : ℝ) : leftFluxSol P g α c 0 = 0 := by
  simp [leftFluxSol, singularFluxSol_one]

/-- Strict negativity of `leftFluxSol P g α c` on $(0, \alpha)$. -/
theorem leftFluxSol_neg (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ∀ u ∈ Ioo 0 α, leftFluxSol P g α c u < 0 := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  exact fun u hu ↦ rightFluxSol_neg hR.tilde hord.tilde hP' hG.tilde (-c) (1 - u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Nonpositivity of `leftFluxSol P g α c` on $[0, \alpha]$. -/
theorem leftFluxSol_nonpos (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ∀ u ∈ Icc 0 α, leftFluxSol P g α c u ≤ 0 := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  exact fun u hu ↦ rightFluxSol_nonpos hR.tilde hord.tilde hP' hG.tilde (-c) (1 - u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Differential equation satisfied by `leftFluxSol P g α c` on $(0, \alpha)$. -/
theorem hasDerivAt_leftFluxSol (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 α) :
    HasDerivAt (leftFluxSol P g α c)
      (-c - diffusivity P u * g u / leftFluxSol P g α c u) u := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  have h1u : 1 - u ∈ Ioo (1 - α) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hw := hasDerivAt_rightFluxSol hR.tilde hord.tilde hP' hG.tilde (-c) h1u
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h1u_Icc : 1 - u ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hu.2.trans (alpha_lt_one_of_ord hord)).le, sub_le_self 1 hu.1.le⟩
  have hD : diffusivity (tildeFun P) (1 - u) = diffusivity P u := by
    rw [diffusivity_tildeFun hR.1 (1 - u) h1u_Icc, barFun_apply, sub_sub_cancel]
  have hg_eq : tildeFun g (1 - u) = -g u := by rw [tildeFun_apply, sub_sub_cancel]
  convert hw.comp u hsub using 1
  · rfl
  · rw [hD, hg_eq, leftFluxSol_eq_rightFluxSol_tilde]; ring

/-- Antitonicity of `leftFluxSol` with respect to the speed parameter $c$ on $[0, \alpha]$. -/
theorem leftFluxSol_le_of_le (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ∀ u ∈ Icc 0 α, leftFluxSol P g α c₂ u ≤ leftFluxSol P g α c₁ u := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  exact fun u hu ↦ rightFluxSol_le_of_le hR.tilde hord.tilde hP' hG.tilde (neg_le_neg hc) (1 - u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Pointwise antitonicity of `c ↦ leftFluxSol P g α c u` for $u \in [0, \alpha]$. -/
theorem antitone_leftFluxSol_speed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {u : ℝ} (hu : u ∈ Icc 0 α) :
    Antitone (fun c ↦ leftFluxSol P g α c u) :=
  fun _ _ hc ↦ leftFluxSol_le_of_le hR hord hP hG hc u hu

/-- Strict antitonicity of `leftFluxSol` with respect to $c$ on $(0, \alpha)$. -/
theorem leftFluxSol_lt_of_lt (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    ∀ u ∈ Ioo 0 α, leftFluxSol P g α c₂ u < leftFluxSol P g α c₁ u := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  exact fun u hu ↦ rightFluxSol_lt_of_lt hR.tilde hord.tilde hP' hG.tilde (neg_lt_neg hc) (1 - u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Pointwise strict antitonicity of `c ↦ leftFluxSol P g α c u` for $u \in (0, \alpha)$. -/
theorem strictAnti_leftFluxSol_speed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {u : ℝ} (hu : u ∈ Ioo 0 α) :
    StrictAnti (fun c ↦ leftFluxSol P g α c u) :=
  fun _ _ hc ↦ leftFluxSol_lt_of_lt hR hord hP hG hc u hu

/-- Global $\alpha$-Lipschitz dependence of `leftFluxSol` on $c$ across $[0, \alpha]$. -/
theorem abs_leftFluxSol_sub_le (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c₁ c₂ : ℝ) {u : ℝ} (hu : u ∈ Icc 0 α) :
    |leftFluxSol P g α c₁ u - leftFluxSol P g α c₂ u| ≤ α * |c₁ - c₂| := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  have h := abs_rightFluxSol_sub_le hR.tilde hord.tilde hP' hG.tilde (-c₁) (-c₂)
    (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcoef : (1 - (1 - α)) * |-c₁ - -c₂| = α * |c₁ - c₂| := by
    rw [sub_sub_cancel, neg_sub_neg, abs_sub_comm]
  rwa [hcoef] at h

/-- Continuity of `c ↦ leftFluxSol P g α c u` for each $u \in [0, \alpha]$. -/
theorem continuous_leftFluxSol_speed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {u : ℝ} (hu : u ∈ Icc 0 α) :
    Continuous (fun c ↦ leftFluxSol P g α c u) := by
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  exact (continuous_rightFluxSol_speed hR.tilde hord.tilde hP' hG.tilde
    (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp continuous_neg

end KernelAndProfileProperties

/-! ### 2. Rankine–Hugoniot Mismatch Function, Admissible Shock Speed, and Minimal-Speed State -/

/-- The Rankine–Hugoniot mismatch function
$\mathcal{F}(c, \varphi_\ell) := z_c(\eta(\varphi_\ell)) - z_c(\varphi_\ell) +
c(\eta(\varphi_\ell) - \varphi_\ell)$. -/
def shockMismatch (P g : ℝ → ℝ) (α β c φ_l : ℝ) : ℝ :=
  rightFluxSol P g β c (admissibleMap P β φ_l) - leftFluxSol P g α c φ_l +
    c * (admissibleMap P β φ_l - φ_l)
theorem shockMismatch_def (P g : ℝ → ℝ) (α β c φ_l : ℝ) :
    shockMismatch P g α β c φ_l =
      rightFluxSol P g β c (admissibleMap P β φ_l) - leftFluxSol P g α c φ_l +
        c * (admissibleMap P β φ_l - φ_l) := rfl
@[simp, grind =] theorem shockMismatch_apply (P g : ℝ → ℝ) (α β c φ_l : ℝ) :
    shockMismatch P g α β c φ_l =
      rightFluxSol P g β c (admissibleMap P β φ_l) - leftFluxSol P g α c φ_l +
        c * (admissibleMap P β φ_l - φ_l) := rfl

/-- The unique Rankine–Hugoniot shock speed $c^*(\varphi_\ell)$ associated with an admissible left
state $\varphi_\ell \in \mathcal{I}$, defaulting to $0$ when no zero of `shockMismatch` exists. -/
def shockSpeed (P g : ℝ → ℝ) (α β φ_l : ℝ) : ℝ := by
  classical
  exact if h : ∃ c : ℝ, shockMismatch P g α β c φ_l = 0 then h.choose else 0

/-- The minimal-speed admissible left state $\varphi_\ell^* := \sup \mathcal{I}$. -/
def minSpeedLeftState (P : ℝ → ℝ) (α β : ℝ) : ℝ := sSup (admissibleInterval P α β)
theorem minSpeedLeftState_def (P : ℝ → ℝ) (α β : ℝ) :
    minSpeedLeftState P α β = sSup (admissibleInterval P α β) := rfl

section MismatchAndShockSpeed
variable {P g : ℝ → ℝ} {α γ β : ℝ}

/-- Every admissible left state satisfies $\beta - \alpha \le \eta(\varphi_\ell) - \varphi_\ell$. -/
theorem sub_le_admissibleMap_sub {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    β - α ≤ admissibleMap P β φ_l - φ_l :=
  sub_le_sub (admissibleMap_mem_Icc hφ).1 hφ.1.2

/-- Strict state jump $\varphi_\ell < \eta(\varphi_\ell)$ across every admissible pair when
$\alpha < \beta$. -/
theorem lt_admissibleMap_of_mem (hαβ : α < β) {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    φ_l < admissibleMap P β φ_l :=
  hφ.1.2.trans_lt (hαβ.trans_le (admissibleMap_mem_Icc hφ).1)

/-- Strict positivity of the jump amplitude $\eta(\varphi_\ell) - \varphi_\ell$ on $\mathcal{I}$. -/
theorem admissibleMap_sub_pos (hαβ : α < β) {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    0 < admissibleMap P β φ_l - φ_l :=
  sub_pos.mpr (lt_admissibleMap_of_mem hαβ hφ)

/-- Strict monotonicity of $c \mapsto \mathcal{F}(c, \varphi_\ell)$ for each
$\varphi_\ell \in \mathcal{I}$. -/
theorem strictMono_shockMismatch (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    StrictMono (fun c ↦ shockMismatch P g α β c φ_l) := by
  intro c₁ c₂ hc
  have hr := rightFluxSol_le_of_le hR hord hP hG hc.le (admissibleMap P β φ_l)
    (admissibleMap_mem_Icc hφ)
  have hl := leftFluxSol_le_of_le hR hord hP hG hc.le φ_l hφ.1
  have hlin := mul_lt_mul_of_pos_right hc (admissibleMap_sub_pos (alpha_lt_beta_of_ord hord) hφ)
  dsimp only
  rw [shockMismatch_apply, shockMismatch_apply]
  linarith

/-- Continuity of $c \mapsto \mathcal{F}(c, \varphi_\ell)$ for each
$\varphi_\ell \in \mathcal{I}$. -/
theorem continuous_shockMismatch (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    Continuous (fun c ↦ shockMismatch P g α β c φ_l) :=
  ((continuous_rightFluxSol_speed hR hord hP hG (admissibleMap_mem_Icc hφ)).sub
    (continuous_leftFluxSol_speed hR hord hP hG hφ.1)).add
    (continuous_id.mul continuous_const)

/-- Continuity of $\varphi_\ell \mapsto \mathcal{F}(c, \varphi_\ell)$ on $\mathcal{I}$ for every
fixed speed $c \in \mathbb{R}$. -/
theorem continuousOn_shockMismatch_state (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ContinuousOn (fun φ_l ↦ shockMismatch P g α β c φ_l) (admissibleInterval P α β) := by
  have hη_cont := continuousOn_admissibleMap hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP
  have hr : ContinuousOn (fun φ_l ↦ rightFluxSol P g β c (admissibleMap P β φ_l))
      (admissibleInterval P α β) :=
    (continuousOn_rightFluxSol hR hord hP hG c).comp hη_cont fun _ h ↦ admissibleMap_mem_Icc h
  have hl : ContinuousOn (leftFluxSol P g α c) (admissibleInterval P α β) :=
    (continuousOn_leftFluxSol hR hord hP hG c).mono fun _ h ↦ h.1
  have hlin : ContinuousOn (fun φ_l ↦ c * (admissibleMap P β φ_l - φ_l))
      (admissibleInterval P α β) :=
    continuousOn_const.mul (hη_cont.sub continuousOn_id)
  exact (hr.sub hl).add hlin

/-- Coercivity $\lim_{c \to +\infty} \mathcal{F}(c, \varphi_\ell) = +\infty$ for
$\varphi_\ell \in \mathcal{I}$. -/
theorem tendsto_shockMismatch_atTop (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    Tendsto (fun c ↦ shockMismatch P g α β c φ_l) atTop atTop := by
  have hten := tendsto_singularFluxSol_add_mul_atTop hord.2.2.2
    (continuousOn_rightFluxKernel hR hord) (rightFluxKernel_pos hord hP hG)
    (admissibleMap_mem_Icc hφ) (admissibleMap_sub_pos (alpha_lt_beta_of_ord hord) hφ)
  refine tendsto_atTop_mono (fun c ↦ ?_) hten
  have hl := leftFluxSol_nonpos hR hord hP hG c φ_l hφ.1
  rw [shockMismatch_apply, rightFluxSol_apply]
  linarith

/-- Coercivity $\lim_{c \to -\infty} \mathcal{F}(c, \varphi_\ell) = -\infty$ for
$\varphi_\ell \in \mathcal{I}$. -/
theorem tendsto_shockMismatch_atBot (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    Tendsto (fun c ↦ shockMismatch P g α β c φ_l) atBot atBot := by
  have h1φ : 1 - φ_l ∈ Icc (1 - α) 1 := ⟨by linarith [hφ.1.2], by linarith [hφ.1.1]⟩
  have hten_pos := tendsto_singularFluxSol_add_mul_atTop hord.tilde.2.2.2
    (continuousOn_leftReflectedKernel hR hord) (leftReflectedKernel_pos hR hord hP hG) h1φ
    (admissibleMap_sub_pos (alpha_lt_beta_of_ord hord) hφ)
  have hten_neg : Tendsto
      (fun c ↦ -(singularFluxSol (1 - α) (leftReflectedKernel P g) (-c) (1 - φ_l) +
        (-c) * (admissibleMap P β φ_l - φ_l))) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp hten_pos).comp tendsto_neg_atBot_atTop
  refine tendsto_atBot_mono (fun c ↦ ?_) hten_neg
  have hr := rightFluxSol_nonpos hR hord hP hG c (admissibleMap P β φ_l) (admissibleMap_mem_Icc hφ)
  rw [shockMismatch_apply, leftFluxSol_apply]
  linarith

/-- Existence and uniqueness of a speed $c \in \mathbb{R}$ solving
$\mathcal{F}(c, \varphi_\ell) = 0$ for every $\varphi_\ell \in \mathcal{I}$. -/
theorem existsUnique_shockMismatch_eq_zero (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    ∃! c : ℝ, shockMismatch P g α β c φ_l = 0 := by
  have hsm := strictMono_shockMismatch hR hord hP hG hφ
  obtain ⟨c₁, hc₁⟩ := ((tendsto_shockMismatch_atBot hR hord hP hG hφ).eventually
    (eventually_lt_atBot 0)).exists
  obtain ⟨c₂, hc₂⟩ := ((tendsto_shockMismatch_atTop hR hord hP hG hφ).eventually
    (eventually_gt_atTop 0)).exists
  have hc₁₂ : c₁ ≤ c₂ := by
    by_contra! hgt
    linarith [hsm hgt]
  have hmem0 : (0 : ℝ) ∈ Icc (shockMismatch P g α β c₁ φ_l) (shockMismatch P g α β c₂ φ_l) :=
    ⟨hc₁.le, hc₂.le⟩
  obtain ⟨c, _, hc0⟩ := intermediate_value_Icc hc₁₂
    (continuous_shockMismatch hR hord hP hG hφ).continuousOn hmem0
  exact ⟨c, hc0, fun c' hc' ↦ hsm.injective (hc'.trans hc0.symm)⟩

/-- `shockSpeed P g α β φ_l` solves $\mathcal{F}(c^*(\varphi_\ell), \varphi_\ell) = 0$ for every
$\varphi_\ell \in \mathcal{I}$. -/
theorem shockMismatch_shockSpeed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    shockMismatch P g α β (shockSpeed P g α β φ_l) φ_l = 0 := by
  classical
  obtain ⟨c, hc, _⟩ := existsUnique_shockMismatch_eq_zero hR hord hP hG hφ
  have hex : ∃ c : ℝ, shockMismatch P g α β c φ_l = 0 := ⟨c, hc⟩
  have hdef : shockSpeed P g α β φ_l = hex.choose := by
    unfold shockSpeed
    split_ifs
    rfl
  rw [hdef]
  exact hex.choose_spec

/-- Characterization of the zero of `shockMismatch`: $\mathcal{F}(c, \varphi_\ell) = 0$ if and only
if $c = c^*(\varphi_\ell)$. -/
theorem shockMismatch_eq_zero_iff (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) {c : ℝ} :
    shockMismatch P g α β c φ_l = 0 ↔ c = shockSpeed P g α β φ_l :=
  ⟨fun hc ↦ (strictMono_shockMismatch hR hord hP hG hφ).injective
      (hc.trans (shockMismatch_shockSpeed hR hord hP hG hφ).symm),
    fun h ↦ h ▸ shockMismatch_shockSpeed hR hord hP hG hφ⟩

/-- Sub-speed sign characterization: $\mathcal{F}(c, \varphi_\ell) < 0$ if and only if
$c < c^*(\varphi_\ell)$. -/
theorem shockMismatch_lt_zero_iff (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) {c : ℝ} :
    shockMismatch P g α β c φ_l < 0 ↔ c < shockSpeed P g α β φ_l := by
  rw [← shockMismatch_shockSpeed hR hord hP hG hφ]
  exact (strictMono_shockMismatch hR hord hP hG hφ).lt_iff_lt

/-- Super-speed sign characterization: $0 < \mathcal{F}(c, \varphi_\ell)$ if and only if
$c^*(\varphi_\ell) < c$. -/
theorem shockMismatch_pos_iff (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) {c : ℝ} :
    0 < shockMismatch P g α β c φ_l ↔ shockSpeed P g α β φ_l < c := by
  rw [← shockMismatch_shockSpeed hR hord hP hG hφ]
  exact (strictMono_shockMismatch hR hord hP hG hφ).lt_iff_lt

/-- Equivalence between $\mathcal{F}(c, \varphi_\ell) = 0$ and the Rankine–Hugoniot quotient
relation $c = -(z_c(\eta(\varphi_\ell)) - z_c(\varphi_\ell)) / (\eta(\varphi_\ell) - \varphi_\ell)$.
-/
theorem shockMismatch_eq_zero_iff_eq_neg_sub_div (hαβ : α < β)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) {c : ℝ} :
    shockMismatch P g α β c φ_l = 0 ↔
      c = -(rightFluxSol P g β c (admissibleMap P β φ_l) - leftFluxSol P g α c φ_l) /
        (admissibleMap P β φ_l - φ_l) := by
  have hne : admissibleMap P β φ_l - φ_l ≠ 0 := (admissibleMap_sub_pos hαβ hφ).ne'
  rw [shockMismatch_apply, eq_div_iff hne]
  constructor <;> intro h <;> linarith

/-- Explicit Rankine–Hugoniot quotient identity satisfied by `shockSpeed P g α β φ_l`. -/
theorem shockSpeed_eq_neg_sub_div (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    shockSpeed P g α β φ_l =
      -(rightFluxSol P g β (shockSpeed P g α β φ_l) (admissibleMap P β φ_l) -
          leftFluxSol P g α (shockSpeed P g α β φ_l) φ_l) /
        (admissibleMap P β φ_l - φ_l) :=
  (shockMismatch_eq_zero_iff_eq_neg_sub_div (alpha_lt_beta_of_ord hord) hφ).mp
    (shockMismatch_shockSpeed hR hord hP hG hφ)

/-- Continuity of the shock speed $c^*$ on the admissible interval $\mathcal{I}$. -/
theorem continuousOn_shockSpeed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    ContinuousOn (shockSpeed P g α β) (admissibleInterval P α β) := by
  intro φ₀ hφ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let c₀ : ℝ := shockSpeed P g α β φ₀
  have hlt₀ : shockMismatch P g α β (c₀ - ε) φ₀ < 0 :=
    (shockMismatch_lt_zero_iff hR hord hP hG hφ₀).mpr (by linarith)
  have hgt₀ : 0 < shockMismatch P g α β (c₀ + ε) φ₀ :=
    (shockMismatch_pos_iff hR hord hP hG hφ₀).mpr (by linarith)
  have hev_lt : ∀ᶠ φ in 𝓝[admissibleInterval P α β] φ₀, shockMismatch P g α β (c₀ - ε) φ < 0 :=
    (continuousOn_shockMismatch_state hR hord hP hG (c₀ - ε) φ₀ hφ₀).tendsto (Iio_mem_nhds hlt₀)
  have hev_gt : ∀ᶠ φ in 𝓝[admissibleInterval P α β] φ₀, 0 < shockMismatch P g α β (c₀ + ε) φ :=
    (continuousOn_shockMismatch_state hR hord hP hG (c₀ + ε) φ₀ hφ₀).tendsto (Ioi_mem_nhds hgt₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hev_lt.and hev_gt)
  refine ⟨δ, hδ, fun φ hφ hdist ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hball ⟨Metric.mem_ball.mpr hdist, hφ⟩
  have hc_gt : c₀ - ε < shockSpeed P g α β φ := (shockMismatch_lt_zero_iff hR hord hP hG hφ).mp h1
  have hc_lt : shockSpeed P g α β φ < c₀ + ε := (shockMismatch_pos_iff hR hord hP hG hφ).mp h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Derivative of $\varphi_\ell \mapsto \mathcal{F}(c, \varphi_\ell)$ on
$\mathrm{int}(\mathcal{I})$, exhibiting exact cancellation of the explicit $c$-terms. -/
theorem hasDerivAt_shockMismatch_state (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ)
    {φ_l : ℝ} (hφ : φ_l ∈ interior (admissibleInterval P α β)) :
    HasDerivAt (shockMismatch P g α β c)
      (-(rightFluxKernel P g (admissibleMap P β φ_l) /
          rightFluxSol P g β c (admissibleMap P β φ_l)) * deriv (admissibleMap P β) φ_l +
        diffusivity P φ_l * g φ_l / leftFluxSol P g α c φ_l) φ_l := by
  have hαβ := alpha_lt_beta_of_ord hord
  have hφ_Ioo : φ_l ∈ Ioo 0 α := mem_Ioo_of_mem_interior_admissibleInterval hφ
  have hη_Ioo : admissibleMap P β φ_l ∈ Ioo β 1 :=
    admissibleMap_mem_Ioo_of_mem_interior hR.1 hord.1 hαβ hord.2.2.2 hP hφ
  have hη_d0 := hasDerivAt_admissibleMap hR.1 hord.1 hαβ hord.2.2.2 hP hφ
  have hη_d : HasDerivAt (admissibleMap P β) (deriv (admissibleMap P β) φ_l) φ_l :=
    hη_d0.deriv ▸ hη_d0
  have hr_d := (hasDerivAt_rightFluxSol hR hord hP hG c hη_Ioo).comp φ_l hη_d
  have hl_d := hasDerivAt_leftFluxSol hR hord hP hG c hφ_Ioo
  have hlin_d : HasDerivAt (fun u ↦ c * (admissibleMap P β u - u))
      (c * (deriv (admissibleMap P β) φ_l - 1)) φ_l := by
    simpa using (hasDerivAt_const φ_l c).fun_mul (hη_d.fun_sub (hasDerivAt_id φ_l))
  convert (hr_d.fun_sub hl_d).fun_add hlin_d using 1
  · rfl
  · rw [rightFluxKernel_apply]; ring

/-- Strict positivity of $\partial_{\varphi_\ell}\mathcal{F}(c, \varphi_\ell)$ on
$\mathrm{int}(\mathcal{I})$. -/
theorem deriv_shockMismatch_state_pos (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ)
    {φ_l : ℝ} (hφ : φ_l ∈ interior (admissibleInterval P α β)) :
    0 < deriv (shockMismatch P g α β c) φ_l := by
  have hαβ := alpha_lt_beta_of_ord hord
  rw [(hasDerivAt_shockMismatch_state hR hord hP hG c hφ).deriv]
  have hφ_Ioo : φ_l ∈ Ioo 0 α := mem_Ioo_of_mem_interior_admissibleInterval hφ
  have hη_Ioo : admissibleMap P β φ_l ∈ Ioo β 1 :=
    admissibleMap_mem_Ioo_of_mem_interior hR.1 hord.1 hαβ hord.2.2.2 hP hφ
  have hterm1 : 0 < -(rightFluxKernel P g (admissibleMap P β φ_l) /
      rightFluxSol P g β c (admissibleMap P β φ_l)) * deriv (admissibleMap P β) φ_l :=
    mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg (rightFluxKernel_pos hord hP hG _ hη_Ioo)
      (rightFluxSol_neg hR hord hP hG c _ hη_Ioo)))
      (deriv_admissibleMap_pos hR.1 hord.1 hαβ hord.2.2.2 hP hφ)
  have hDg_neg : diffusivity P φ_l * g φ_l < 0 :=
    mul_neg_of_pos_of_neg (hP.1 φ_l (Or.inl hφ_Ioo))
      (hG.2.2.1 φ_l ⟨hφ_Ioo.1, hφ_Ioo.2.trans hord.2.1⟩)
  have hterm2 : 0 < diffusivity P φ_l * g φ_l / leftFluxSol P g α c φ_l :=
    div_pos_of_neg_of_neg hDg_neg (leftFluxSol_neg hR hord hP hG c φ_l hφ_Ioo)
  linarith

/-- Strict monotonicity of $\varphi_\ell \mapsto \mathcal{F}(c, \varphi_\ell)$ across the entire
admissible interval $\mathcal{I}$. -/
theorem strictMonoOn_shockMismatch_state (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    StrictMonoOn (shockMismatch P g α β c) (admissibleInterval P α β) :=
  strictMonoOn_of_deriv_pos
    (ordConnected_admissibleInterval hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP).convex
    (continuousOn_shockMismatch_state hR hord hP hG c)
    fun _ hφ ↦ deriv_shockMismatch_state_pos hR hord hP hG c hφ

/-- Strict antitonicity of the shock speed $c^*$ on the admissible interval $\mathcal{I}$. -/
theorem strictAntiOn_shockSpeed (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    StrictAntiOn (shockSpeed P g α β) (admissibleInterval P α β) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  let c₂ : ℝ := shockSpeed P g α β φ₂
  have hFlt : shockMismatch P g α β c₂ φ₁ < 0 := by
    calc shockMismatch P g α β c₂ φ₁
        < shockMismatch P g α β c₂ φ₂ :=
          strictMonoOn_shockMismatch_state hR hord hP hG c₂ hφ₁ hφ₂ hlt
      _ = 0 := shockMismatch_shockSpeed hR hord hP hG hφ₂
  exact (shockMismatch_lt_zero_iff hR hord hP hG hφ₁).mp hFlt

/-- Upper boundedness of `admissibleInterval P α β` by $\alpha$. -/
theorem bddAbove_admissibleInterval (P : ℝ → ℝ) (α β : ℝ) :
    BddAbove (admissibleInterval P α β) :=
  ⟨α, fun _ h ↦ h.1.2⟩

/-- When $P(0) < P(1)$, the minimal-speed state $\varphi_\ell^* = \sup \mathcal{I}$ belongs to
$\mathcal{I}$. -/
theorem minSpeedLeftState_mem (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α) (hαβ : α < β)
    (hβ : β < 1) (hP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    minSpeedLeftState P α β ∈ admissibleInterval P α β :=
  (isClosed_admissibleInterval hP_reg hα hαβ hβ hP).csSup_mem
    (admissibleInterval_nonempty hP_reg hα hαβ hβ hP hP01) (bddAbove_admissibleInterval P α β)

/-- Every admissible left state lies below `minSpeedLeftState P α β`. -/
theorem le_minSpeedLeftState {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    φ_l ≤ minSpeedLeftState P α β :=
  le_csSup (bddAbove_admissibleInterval P α β) hφ

/-- `minSpeedLeftState P α β` minimizes `shockSpeed P g α β` across $\mathcal{I}$. -/
theorem shockSpeed_minSpeedLeftState_le (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (hP01 : P 0 < P 1)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    shockSpeed P g α β (minSpeedLeftState P α β) ≤ shockSpeed P g α β φ_l :=
  (strictAntiOn_shockSpeed hR hord hP hG).antitoneOn hφ
    (minSpeedLeftState_mem hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP hP01)
    (le_minSpeedLeftState hφ)

/-- Strict speed minimality: for every $\varphi_\ell \in \mathcal{I}$ with
$\varphi_\ell \ne \varphi_\ell^*$, $c^*(\varphi_\ell^*) < c^*(\varphi_\ell)$. -/
theorem shockSpeed_minSpeedLeftState_lt (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (hP01 : P 0 < P 1)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) (hne : φ_l ≠ minSpeedLeftState P α β) :
    shockSpeed P g α β (minSpeedLeftState P α β) < shockSpeed P g α β φ_l :=
  strictAntiOn_shockSpeed hR hord hP hG hφ
    (minSpeedLeftState_mem hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP hP01)
    (lt_of_le_of_ne (le_minSpeedLeftState hφ) hne)

/-- Explicit formula when $P(\alpha) \le P(1)$: the minimal-speed left state equals $\alpha$. -/
theorem minSpeedLeftState_eq_alpha (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hP : IsConditionP P α β) (hPα1 : P α ≤ P 1) :
    minSpeedLeftState P α β = α := by
  have hα_mem := (alpha_mem_admissibleInterval_iff hP_reg hα hαβ hβ hP).mpr hPα1
  exact le_antisymm (csSup_le ⟨α, hα_mem⟩ fun _ h ↦ h.1.2) (le_minSpeedLeftState hα_mem)

/-- Explicit formula when $P(0) < P(1) \le P(\alpha)$: the minimal-speed left state equals
$\eta^{-1}(1)$. -/
theorem minSpeedLeftState_eq_admissibleInvMap_one (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1))
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hP : IsConditionP P α β)
    (hP01 : P 0 < P 1) (hP1α : P 1 ≤ P α) :
    minSpeedLeftState P α β = admissibleInvMap P α 1 := by
  have h1_mem := (one_mem_admissibleRightInterval_iff hP_reg hα hαβ hβ hP hP01).mpr hP1α
  have hζ1_mem : admissibleInvMap P α 1 ∈ admissibleInterval P α β := admissibleInvMap_mem h1_mem
  have hηζ1 : admissibleMap P β (admissibleInvMap P α 1) = 1 :=
    admissibleMap_admissibleInvMap hP_reg hα hαβ hP h1_mem
  have hsm := strictMonoOn_admissibleMap hP_reg hα hαβ hβ hP
  refine le_antisymm (csSup_le ⟨_, hζ1_mem⟩ fun φ_l hφ ↦ ?_) (le_minSpeedLeftState hζ1_mem)
  exact (hsm.le_iff_le hφ hζ1_mem).mp (by rw [hηζ1]; exact (admissibleMap_mem_Icc hφ).2)

/-- Combined piecewise formula for `minSpeedLeftState P α β` whenever $P(0) < P(1)$. -/
theorem minSpeedLeftState_eq_ite (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    minSpeedLeftState P α β = if P α ≤ P 1 then α else admissibleInvMap P α 1 := by
  split_ifs with h
  · exact minSpeedLeftState_eq_alpha hP_reg hα hαβ hβ hP h
  · exact minSpeedLeftState_eq_admissibleInvMap_one hP_reg hα hαβ hβ hP hP01 (le_of_not_ge h)

end MismatchAndShockSpeed

/-! ### 3. Critical Semi-Wavefront Speeds and Explicit Speed Bounds -/

/-- Upper speed integral-supremum functional
$$\sup_{\varphi \in (\beta, 1]} \frac{1}{\varphi - \beta}
  \int_\beta^\varphi \frac{g(\sigma)\,D(\sigma)}{\sigma - \beta}\,d\sigma.$$ -/
def upperSpeedIntegralSup (P g : ℝ → ℝ) (β : ℝ) : ℝ :=
  sSup ((fun φ ↦ (φ - β)⁻¹ * ∫ σ in β..φ, g σ * diffusivity P σ / (σ - β)) '' Ioc β 1)
theorem upperSpeedIntegralSup_def (P g : ℝ → ℝ) (β : ℝ) :
    upperSpeedIntegralSup P g β =
      sSup ((fun φ ↦ (φ - β)⁻¹ * ∫ σ in β..φ, g σ * diffusivity P σ / (σ - β)) '' Ioc β 1) := rfl

/-- Lower speed integral-supremum functional
$$\sup_{\varphi \in [0, \alpha)} \frac{1}{\alpha - \varphi}
  \int_\varphi^\alpha \frac{-g(\sigma)\,D(\sigma)}{\alpha - \sigma}\,d\sigma.$$ -/
def lowerSpeedIntegralSup (P g : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup ((fun φ ↦ (α - φ)⁻¹ * ∫ σ in φ..α, -g σ * diffusivity P σ / (α - σ)) '' Ico 0 α)
theorem lowerSpeedIntegralSup_def (P g : ℝ → ℝ) (α : ℝ) :
    lowerSpeedIntegralSup P g α =
      sSup ((fun φ ↦ (α - φ)⁻¹ * ∫ σ in φ..α, -g σ * diffusivity P σ / (α - σ)) '' Ico 0 α) := rfl

/-- Critical right semi-wavefront threshold speed $c^*_{1\beta} > 0$. -/
def criticalRightSpeed (P g : ℝ → ℝ) (β : ℝ) : ℝ := criticalFluxSpeed β (rightFluxKernel P g)
theorem criticalRightSpeed_def (P g : ℝ → ℝ) (β : ℝ) :
    criticalRightSpeed P g β = criticalFluxSpeed β (rightFluxKernel P g) := rfl

/-- Critical left semi-wavefront threshold speed $c^*_{\alpha 0} > 0$. -/
def criticalLeftSpeed (P g : ℝ → ℝ) (α : ℝ) : ℝ :=
  criticalFluxSpeed (1 - α) (leftReflectedKernel P g)
theorem criticalLeftSpeed_def (P g : ℝ → ℝ) (α : ℝ) :
    criticalLeftSpeed P g α = criticalFluxSpeed (1 - α) (leftReflectedKernel P g) := rfl

section SpeedBounds
variable {P g : ℝ → ℝ} {α γ β : ℝ}

/-- `upperSpeedIntegralSup P g β` equals `fluxBoundSup β (rightFluxKernel P g)`. -/
theorem upperSpeedIntegralSup_eq_fluxBoundSup (P g : ℝ → ℝ) (β : ℝ) :
    upperSpeedIntegralSup P g β = fluxBoundSup β (rightFluxKernel P g) := by
  have hfun : (fun φ ↦ (φ - β)⁻¹ * ∫ σ in β..φ, g σ * diffusivity P σ / (σ - β)) =
      fun φ ↦ (φ - β)⁻¹ * ∫ σ in β..φ, rightFluxKernel P g σ / (σ - β) := by
    ext φ; congr 1
    exact intervalIntegral.integral_congr fun σ _ ↦ by rw [rightFluxKernel_apply, mul_comm]
  rw [upperSpeedIntegralSup_def, fluxBoundSup_def, hfun]

/-- `lowerSpeedIntegralSup P g α` equals `fluxBoundSup (1 - α) (leftReflectedKernel P g)` via the
reflection change of variables $\sigma \mapsto 1 - \sigma$. -/
theorem lowerSpeedIntegralSup_eq_fluxBoundSup (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1))
    (hα1 : α ≤ 1) :
    lowerSpeedIntegralSup P g α = fluxBoundSup (1 - α) (leftReflectedKernel P g) := by
  rw [lowerSpeedIntegralSup_def, fluxBoundSup_def]
  congr 1
  let F : ℝ → ℝ := fun σ ↦ -g σ * diffusivity P σ / (α - σ)
  have key : ∀ φ ∈ Ico (0 : ℝ) α,
      (α - φ)⁻¹ * (∫ σ in φ..α, F σ) =
        ((1 - φ) - (1 - α))⁻¹ *
          ∫ τ in (1 - α)..(1 - φ), leftReflectedKernel P g τ / (τ - (1 - α)) := by
    intro φ hφ
    have hsub_len : (1 - φ) - (1 - α) = α - φ := by ring
    rw [hsub_len]
    congr 1
    have hcongr : ∫ τ in (1 - α)..(1 - φ), leftReflectedKernel P g τ / (τ - (1 - α)) =
        ∫ τ in (1 - α)..(1 - φ), F (1 - τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le (by linarith [hφ.2])] at hτ
      have hτ_Icc : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2, hφ.1]⟩
      rw [leftReflectedKernel_apply, diffusivity_tildeFun hP_reg τ hτ_Icc, barFun_apply,
        tildeFun_apply]
      dsimp only [F]
      ring
    rw [hcongr, intervalIntegral.integral_comp_sub_left F 1, sub_sub_cancel, sub_sub_cancel]
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨1 - φ, ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, (key φ hφ).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    have h1ψ : 1 - ψ ∈ Ico (0 : ℝ) α := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
    refine ⟨1 - ψ, h1ψ, ?_⟩
    have hkey := key (1 - ψ) h1ψ
    dsimp only [F] at hkey
    rwa [sub_sub_cancel] at hkey

/-- Strict positivity of `criticalRightSpeed P g β`. -/
theorem criticalRightSpeed_pos (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    0 < criticalRightSpeed P g β :=
  criticalFluxSpeed_pos hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) (exists_linear_upper_bound_rightFluxKernel hR hord hP)

/-- Strict positivity of `criticalLeftSpeed P g α`. -/
theorem criticalLeftSpeed_pos (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    0 < criticalLeftSpeed P g α :=
  criticalFluxSpeed_pos hord.tilde.2.2.2 (continuousOn_leftReflectedKernel hR hord)
    (leftReflectedKernel_pos hR hord hP hG)
    (exists_linear_upper_bound_leftReflectedKernel hR hord hP)

/-- Threshold characterization at $\beta$: $z_c(\beta) = 0$ if and only if $c \ge c^*_{1\beta}$. -/
theorem rightFluxSol_beta_eq_zero_iff (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c : ℝ} :
    rightFluxSol P g β c β = 0 ↔ criticalRightSpeed P g β ≤ c :=
  singularFluxSol_at_left_eq_zero_iff hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) (exists_linear_upper_bound_rightFluxKernel hR hord hP)

/-- Threshold characterization at $\beta$: $z_c(\beta) < 0$ if and only if $c < c^*_{1\beta}$. -/
theorem rightFluxSol_beta_lt_zero_iff (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c : ℝ} :
    rightFluxSol P g β c β < 0 ↔ c < criticalRightSpeed P g β :=
  singularFluxSol_at_left_lt_zero_iff hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) (exists_linear_upper_bound_rightFluxKernel hR hord hP)

/-- Threshold characterization at $\alpha$: $z_c(\alpha) = 0$ if and only if
$c \le -c^*_{\alpha 0}$. -/
theorem leftFluxSol_alpha_eq_zero_iff (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c : ℝ} :
    leftFluxSol P g α c α = 0 ↔ c ≤ -criticalLeftSpeed P g α := by
  have h := singularFluxSol_at_left_eq_zero_iff hord.tilde.2.2.2
    (continuousOn_leftReflectedKernel hR hord) (leftReflectedKernel_pos hR hord hP hG)
    (exists_linear_upper_bound_leftReflectedKernel hR hord hP) (c := -c)
  rw [leftFluxSol_apply, h, ← criticalLeftSpeed_def]
  exact le_neg

/-- Threshold characterization at $\alpha$: $z_c(\alpha) < 0$ if and only if
$-c^*_{\alpha 0} < c$. -/
theorem leftFluxSol_alpha_lt_zero_iff (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {c : ℝ} :
    leftFluxSol P g α c α < 0 ↔ -criticalLeftSpeed P g α < c := by
  have h := singularFluxSol_at_left_lt_zero_iff hord.tilde.2.2.2
    (continuousOn_leftReflectedKernel hR hord) (leftReflectedKernel_pos hR hord hP hG)
    (exists_linear_upper_bound_leftReflectedKernel hR hord hP) (c := -c)
  rw [leftFluxSol_apply, h, ← criticalLeftSpeed_def]
  exact neg_lt

/-- Nonnegativity of $D'(\beta)$ and hence of $g(\beta)\,D'(\beta)$. -/
theorem mul_deriv_diffusivity_beta_nonneg (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    0 ≤ g β * deriv (diffusivity P) β := by
  have hβ_Ioo : β ∈ Ioo (0 : ℝ) 1 := ⟨beta_pos_of_ord hord, hord.2.2.2⟩
  have hd := hasDerivAt_diffusivity_of_mem_Ioo hR.1 hβ_Ioo
  have hDβ := diffusivity_beta_eq_zero hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP
  have hten : Tendsto (slope (diffusivity P) β) (𝓝[>] β) (𝓝 (deriv (diffusivity P) β)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE β)
  have hd_nn : 0 ≤ deriv (diffusivity P) β := ge_of_tendsto hten <| by
    filter_upwards [Ioo_mem_nhdsGT hord.2.2.2] with u hu
    rw [slope_def_field, hDβ, sub_zero]
    exact div_nonneg (hP.1 u (Or.inr hu)).le (sub_pos.mpr hu.1).le
  exact mul_nonneg (hG.2.2.2 β ⟨hord.2.2.1, hord.2.2.2⟩).le hd_nn

/-- Nonnegativity of $g(\alpha)\,D'(\alpha)$ since $g(\alpha) < 0$ and $D'(\alpha) \le 0$. -/
theorem mul_deriv_diffusivity_alpha_nonneg (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    0 ≤ g α * deriv (diffusivity P) α := by
  have hα_Ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨hord.1, alpha_lt_one_of_ord hord⟩
  have hd := hasDerivAt_diffusivity_of_mem_Ioo hR.1 hα_Ioo
  have hDα := diffusivity_alpha_eq_zero hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP
  have hten : Tendsto (slope (diffusivity P) α) (𝓝[<] α) (𝓝 (deriv (diffusivity P) α)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE α)
  have hd_np : deriv (diffusivity P) α ≤ 0 := le_of_tendsto hten <| by
    filter_upwards [Ioo_mem_nhdsLT hord.1] with u hu
    rw [slope_def_field, hDα, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hP.1 u (Or.inl hu)).le (sub_neg.mpr hu.2).le
  exact mul_nonneg_of_nonpos_of_nonpos (hG.2.2.1 α ⟨hord.1, hord.2.1⟩).le hd_np

/-- Two-sided square-root estimates for the upper critical speed $c^*_{1\beta}$. -/
theorem criticalRightSpeed_bounds (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    2 * Real.sqrt (g β * deriv (diffusivity P) β) ≤ criticalRightSpeed P g β ∧
      criticalRightSpeed P g β ≤ 2 * Real.sqrt (upperSpeedIntegralSup P g β) := by
  have hβ_Ioo : β ∈ Ioo (0 : ℝ) 1 := ⟨beta_pos_of_ord hord, hord.2.2.2⟩
  have hd_D := hasDerivAt_diffusivity_of_mem_Ioo hR.1 hβ_Ioo
  have hDβ := diffusivity_beta_eq_zero hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP
  have hg_cont : ContinuousAt g β := hR.2.1.continuousAt (Icc_mem_nhds hβ_Ioo.1 hβ_Ioo.2)
  have hd_K : HasDerivAt (rightFluxKernel P g) (g β * deriv (diffusivity P) β) β := by
    rw [mul_comm]
    exact hasDerivAt_mul_of_eq_zero hd_D hDβ hg_cont
  refine ⟨two_mul_sqrt_le_criticalFluxSpeed hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) (exists_linear_upper_bound_rightFluxKernel hR hord hP)
    (rightFluxKernel_beta_eq_zero hR hord hP) hd_K.hasDerivWithinAt, ?_⟩
  rw [upperSpeedIntegralSup_eq_fluxBoundSup, criticalRightSpeed_def]
  exact criticalFluxSpeed_le_two_mul_sqrt hord.2.2.2 (continuousOn_rightFluxKernel hR hord)
    (rightFluxKernel_pos hord hP hG) (exists_linear_upper_bound_rightFluxKernel hR hord hP)

/-- Two-sided square-root estimates for the negated lower critical speed $-c^*_{\alpha 0}$. -/
theorem neg_criticalLeftSpeed_bounds (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    -2 * Real.sqrt (lowerSpeedIntegralSup P g α) ≤ -criticalLeftSpeed P g α ∧
      -criticalLeftSpeed P g α ≤ -2 * Real.sqrt (g α * deriv (diffusivity P) α) := by
  have hα_Ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨hord.1, alpha_lt_one_of_ord hord⟩
  have h1α_Ioo : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα_Ioo.2, sub_lt_self 1 hord.1⟩
  have hsub_d : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) (1 - α) := by
    simpa using (hasDerivAt_const (1 - α) (1 : ℝ)).fun_sub (hasDerivAt_id (1 - α))
  have hd_barD : HasDerivAt (fun u ↦ diffusivity P (1 - u)) (-deriv (diffusivity P) α) (1 - α) := by
    have hd := hasDerivAt_diffusivity_of_mem_Ioo hR.1 hα_Ioo
    have h1 : 1 - (1 - α) = α := sub_sub_cancel 1 α
    rw [← h1] at hd
    convert hd.comp (1 - α) hsub_d using 1
    · rfl
    · rw [h1]; ring
  have hDα := diffusivity_alpha_eq_zero hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP
  have hbarD0 : (fun u ↦ diffusivity P (1 - u)) (1 - α) = 0 := by
    dsimp only; rw [sub_sub_cancel, hDα]
  have htg_cont : ContinuousAt (tildeFun g) (1 - α) :=
    (continuousOn_tildeFun hR.2.1).continuousAt (Icc_mem_nhds h1α_Ioo.1 h1α_Ioo.2)
  have hd_prod : HasDerivAt (fun u ↦ diffusivity P (1 - u) * tildeFun g u)
      (g α * deriv (diffusivity P) α) (1 - α) := by
    convert hasDerivAt_mul_of_eq_zero hd_barD hbarD0 htg_cont using 1
    rw [tildeFun_apply, sub_sub_cancel]; ring
  have hev : leftReflectedKernel P g =ᶠ[𝓝 (1 - α)]
      fun u ↦ diffusivity P (1 - u) * tildeFun g u := by
    filter_upwards [Icc_mem_nhds h1α_Ioo.1 h1α_Ioo.2] with u hu
    rw [leftReflectedKernel_apply, diffusivity_tildeFun hR.1 u hu, barFun_apply]
  have hd_K : HasDerivAt (leftReflectedKernel P g) (g α * deriv (diffusivity P) α) (1 - α) :=
    hd_prod.congr_of_eventuallyEq hev
  have hlower := two_mul_sqrt_le_criticalFluxSpeed hord.tilde.2.2.2
    (continuousOn_leftReflectedKernel hR hord) (leftReflectedKernel_pos hR hord hP hG)
    (exists_linear_upper_bound_leftReflectedKernel hR hord hP)
    (leftReflectedKernel_one_sub_alpha_eq_zero hR hord hP) hd_K.hasDerivWithinAt
  have hupper := criticalFluxSpeed_le_two_mul_sqrt hord.tilde.2.2.2
    (continuousOn_leftReflectedKernel hR hord) (leftReflectedKernel_pos hR hord hP hG)
    (exists_linear_upper_bound_leftReflectedKernel hR hord hP)
  rw [← lowerSpeedIntegralSup_eq_fluxBoundSup hR.1 (alpha_lt_one_of_ord hord).le] at hupper
  rw [criticalLeftSpeed_def]
  exact ⟨by linarith, by linarith⟩

/-- Strict upper critical-speed bound $c^*(\varphi_\ell) < c^*_{1\beta}$ for every
$\varphi_\ell \in \mathcal{I}$. -/
theorem shockSpeed_lt_criticalRightSpeed (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    shockSpeed P g α β φ_l < criticalRightSpeed P g β := by
  let c_r : ℝ := criticalRightSpeed P g β
  have hcr_pos : 0 < c_r := criticalRightSpeed_pos hR hord hP hG
  have hzβ : rightFluxSol P g β c_r β = 0 :=
    (rightFluxSol_beta_eq_zero_iff hR hord hP hG).mpr le_rfl
  have hsl := (isSingularFluxBVPSol_rightFluxSol hR hord hP hG c_r).neg_speed_mul_sub_le
    (fun u hu ↦ (rightFluxKernel_pos hord hP hG u hu).le) hzβ (admissibleMap_mem_Icc hφ)
  have hl_np := leftFluxSol_nonpos hR hord hP hG c_r φ_l hφ.1
  have hβφ : 0 < β - φ_l := by linarith [hφ.1.2, alpha_lt_beta_of_ord hord]
  have hF_pos : 0 < shockMismatch P g α β c_r φ_l := by
    have hpos : 0 < c_r * (β - φ_l) := mul_pos hcr_pos hβφ
    rw [shockMismatch_apply]
    linarith
  exact (shockMismatch_pos_iff hR hord hP hG hφ).mp hF_pos

/-- Strict lower critical-speed bound $-c^*_{\alpha 0} < c^*(\varphi_\ell)$ for every
$\varphi_\ell \in \mathcal{I}$. -/
theorem neg_criticalLeftSpeed_lt_shockSpeed (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    -criticalLeftSpeed P g α < shockSpeed P g α β φ_l := by
  let c_l : ℝ := -criticalLeftSpeed P g α
  have hcl_neg : c_l < 0 := neg_lt_zero.mpr (criticalLeftSpeed_pos hR hord hP hG)
  have hP' := hP.tilde hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hR.1
  have hzα : singularFluxSol (1 - α) (leftReflectedKernel P g) (-c_l) (1 - α) = 0 := by
    have h := (leftFluxSol_alpha_eq_zero_iff hR hord hP hG (c := c_l)).mpr le_rfl
    simpa [leftFluxSol] using h
  have h1φ : 1 - φ_l ∈ Icc (1 - α) 1 := ⟨by linarith [hφ.1.2], by linarith [hφ.1.1]⟩
  have hsl := (isSingularFluxBVPSol_rightFluxSol hR.tilde hord.tilde hP' hG.tilde (-c_l)
    ).neg_speed_mul_sub_le (fun u hu ↦ (leftReflectedKernel_pos hR hord hP hG u hu).le) hzα h1φ
  rw [rightFluxSol_def, ← leftReflectedKernel_eq_rightFluxKernel_tilde] at hsl
  have hsl' : c_l * (α - φ_l) ≤ leftFluxSol P g α c_l φ_l := by
    simpa [leftFluxSol, show (1 - φ_l) - (1 - α) = α - φ_l by ring] using hsl
  have hr_np := rightFluxSol_nonpos hR hord hP hG c_l (admissibleMap P β φ_l)
    (admissibleMap_mem_Icc hφ)
  have hηα : 0 < admissibleMap P β φ_l - α :=
    by linarith [(admissibleMap_mem_Icc hφ).1, alpha_lt_beta_of_ord hord]
  have hF_neg : shockMismatch P g α β c_l φ_l < 0 := by
    have hneg : c_l * (admissibleMap P β φ_l - α) < 0 := mul_neg_of_neg_of_pos hcl_neg hηα
    rw [shockMismatch_apply]
    linarith
  exact (shockMismatch_lt_zero_iff hR hord hP hG hφ).mp hF_neg

/-- Pointwise critical-speed and square-root bounds for any $\varphi_\ell \in \mathcal{I}$. -/
theorem shockSpeed_bounds_of_mem (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    (-criticalLeftSpeed P g α < shockSpeed P g α β φ_l ∧
        shockSpeed P g α β φ_l < criticalRightSpeed P g β) ∧
      (-2 * Real.sqrt (lowerSpeedIntegralSup P g α) < shockSpeed P g α β φ_l ∧
        shockSpeed P g α β φ_l < 2 * Real.sqrt (upperSpeedIntegralSup P g β)) := by
  have hc1 := neg_criticalLeftSpeed_lt_shockSpeed hR hord hP hG hφ
  have hc2 := shockSpeed_lt_criticalRightSpeed hR hord hP hG hφ
  exact ⟨⟨hc1, hc2⟩, ⟨(neg_criticalLeftSpeed_bounds hR hord hP hG).1.trans_lt hc1,
    hc2.trans_le (criticalRightSpeed_bounds hR hord hP hG).2⟩⟩

/-- General speed bounds across $\mathcal{I}$ requiring only $P(0) < P(1)$. -/
theorem shockSpeed_bounds_of_lt (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (hP01 : P 0 < P 1) :
    (admissibleInterval P α β).Nonempty ∧
      ∀ φ_l ∈ admissibleInterval P α β,
        (-criticalLeftSpeed P g α < shockSpeed P g α β φ_l ∧
            shockSpeed P g α β φ_l < criticalRightSpeed P g β) ∧
          (-2 * Real.sqrt (lowerSpeedIntegralSup P g α) < shockSpeed P g α β φ_l ∧
            shockSpeed P g α β φ_l < 2 * Real.sqrt (upperSpeedIntegralSup P g β)) :=
  ⟨admissibleInterval_nonempty hR.1 hord.1 (alpha_lt_beta_of_ord hord) hord.2.2.2 hP hP01,
    fun _ hφ ↦ shockSpeed_bounds_of_mem hR hord hP hG hφ⟩

/-- Under $P(0) \le P(\beta)$ and $P(\alpha) \le P(1)$, the inequality $P(0) < P(1)$ holds
automatically via $P(0) \le P(\beta) < P(\alpha) \le P(1)$. -/
theorem potential_zero_lt_potential_one_of_le (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hP : IsConditionP P α β)
    (hP0β : P 0 ≤ P β) (hPα1 : P α ≤ P 1) : P 0 < P 1 :=
  (hP0β.trans_lt (potential_beta_lt_potential_alpha hP_reg hα hαβ hβ hP)).trans_le hPα1

/-- Explicit integral-supremum lower and upper bounds on $c^*(\varphi_\ell)$ under
$P(0) \le P(\beta)$ and $P(\alpha) \le P(1)$. -/
theorem prop_cStar_bounds (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hP0β : P 0 ≤ P β) (hPα1 : P α ≤ P 1) :
    ∀ φ_l ∈ admissibleInterval P α β,
      -2 * Real.sqrt (lowerSpeedIntegralSup P g α) < shockSpeed P g α β φ_l ∧
        shockSpeed P g α β φ_l < 2 * Real.sqrt (upperSpeedIntegralSup P g β) := by
  have hαβ := alpha_lt_beta_of_ord hord
  have hβ_mem := (beta_mem_admissibleRightInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP).mpr hP0β
  have hζβ_mem : admissibleInvMap P α β ∈ admissibleInterval P α β := admissibleInvMap_mem hβ_mem
  have hηζβ : admissibleMap P β (admissibleInvMap P α β) = β :=
    admissibleMap_admissibleInvMap hR.1 hord.1 hαβ hP hβ_mem
  have hα_mem := (alpha_mem_admissibleInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP).mpr hPα1
  have hsm_η := strictMonoOn_admissibleMap hR.1 hord.1 hαβ hord.2.2.2 hP
  have hanti := (strictAntiOn_shockSpeed hR hord hP hG).antitoneOn
  intro φ_l hφ
  have hζ_le : admissibleInvMap P α β ≤ φ_l :=
    (hsm_η.le_iff_le hζβ_mem hφ).mp (by rw [hηζβ]; exact (admissibleMap_mem_Icc hφ).1)
  have hup_crit : shockSpeed P g α β φ_l < criticalRightSpeed P g β :=
    (hanti hζβ_mem hφ hζ_le).trans_lt (shockSpeed_lt_criticalRightSpeed hR hord hP hG hζβ_mem)
  have hlo_crit : -criticalLeftSpeed P g α < shockSpeed P g α β φ_l :=
    (neg_criticalLeftSpeed_lt_shockSpeed hR hord hP hG hα_mem).trans_le (hanti hφ hα_mem hφ.1.2)
  exact ⟨(neg_criticalLeftSpeed_bounds hR hord hP hG).1.trans_lt hlo_crit,
    hup_crit.trans_le (criticalRightSpeed_bounds hR hord hP hG).2⟩

/-- When $P(\beta) = P(0) < P(1)$, we have $0 \in \mathcal{I}$, $\eta(0) = \beta$, and
$0 < c^*(0) < c^*_{1\beta}$. -/
theorem shockSpeed_zero_bounds_of_potential_beta_eq (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hPβ0 : P β = P 0) (hP01 : P 0 < P 1) :
    0 ∈ admissibleInterval P α β ∧ admissibleMap P β 0 = β ∧
      0 < shockSpeed P g α β 0 ∧ shockSpeed P g α β 0 < criticalRightSpeed P g β := by
  have hαβ := alpha_lt_beta_of_ord hord
  have h0_mem := (zero_mem_admissibleInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP hP01).mpr hPβ0.le
  have hη0 : admissibleMap P β 0 = β :=
    (strictMonoOn_potential_Icc_beta_one hR.1 hord.1 hαβ hP).injOn
      (admissibleMap_mem_Icc h0_mem) (left_mem_Icc.mpr hord.2.2.2.le)
      ((potential_admissibleMap h0_mem).trans hPβ0.symm)
  have hzβ0 : rightFluxSol P g β 0 β < 0 :=
    (rightFluxSol_beta_lt_zero_iff hR hord hP hG).mpr (criticalRightSpeed_pos hR hord hP hG)
  have hF0 : shockMismatch P g α β 0 0 < 0 := by
    rw [shockMismatch_apply, hη0, leftFluxSol_zero, zero_mul, sub_zero, add_zero]
    exact hzβ0
  exact ⟨h0_mem, hη0, (shockMismatch_lt_zero_iff hR hord hP hG h0_mem).mp hF0,
    shockSpeed_lt_criticalRightSpeed hR hord hP hG h0_mem⟩

/-- When $P(1) = P(\alpha)$, we have $\alpha \in \mathcal{I}$, $\eta(\alpha) = 1$, and
$-c^*_{\alpha 0} < c^*(\alpha) < 0$. -/
theorem shockSpeed_alpha_bounds_of_potential_one_eq (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hP1α : P 1 = P α) :
    α ∈ admissibleInterval P α β ∧ admissibleMap P β α = 1 ∧
      -criticalLeftSpeed P g α < shockSpeed P g α β α ∧ shockSpeed P g α β α < 0 := by
  have hαβ := alpha_lt_beta_of_ord hord
  have hα_mem := (alpha_mem_admissibleInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP).mpr hP1α.symm.le
  have hηα : admissibleMap P β α = 1 :=
    (strictMonoOn_potential_Icc_beta_one hR.1 hord.1 hαβ hP).injOn
      (admissibleMap_mem_Icc hα_mem) (right_mem_Icc.mpr hord.2.2.2.le)
      ((potential_admissibleMap hα_mem).trans hP1α.symm)
  have hzα0 : leftFluxSol P g α 0 α < 0 :=
    (leftFluxSol_alpha_lt_zero_iff hR hord hP hG).mpr
      (neg_lt_zero.mpr (criticalLeftSpeed_pos hR hord hP hG))
  have hF0 : 0 < shockMismatch P g α β 0 α := by
    rw [shockMismatch_apply, hηα, rightFluxSol_one, zero_mul, zero_sub, add_zero, neg_pos]
    exact hzα0
  exact ⟨hα_mem, hηα, neg_criticalLeftSpeed_lt_shockSpeed hR hord hP hG hα_mem,
    (shockMismatch_pos_iff hR hord hP hG hα_mem).mp hF0⟩

/-- When $P(\beta) < P(0) < P(1)$, we have $0 \in \mathcal{I}$, $0 < c^*(0)$, and $c^*(0)$ is the
maximum shock speed across $\mathcal{I}$ (strictly exceeding $c^*(\varphi_\ell)$ for
$\varphi_\ell \ne 0$). -/
theorem shockSpeed_zero_pos_of_potential_beta_lt (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hPβ0 : P β < P 0) (hP01 : P 0 < P 1) :
    0 ∈ admissibleInterval P α β ∧ 0 < shockSpeed P g α β 0 ∧
      ∀ φ_l ∈ admissibleInterval P α β, shockSpeed P g α β φ_l ≤ shockSpeed P g α β 0 := by
  have hαβ := alpha_lt_beta_of_ord hord
  have h0_mem := (zero_mem_admissibleInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP hP01).mpr hPβ0.le
  have hsmβ := strictMonoOn_potential_Icc_beta_one hR.1 hord.1 hαβ hP
  have hη0_Icc := admissibleMap_mem_Icc h0_mem
  have hη0_Ioo : admissibleMap P β 0 ∈ Ioo β 1 :=
    ⟨(hsmβ.lt_iff_lt (left_mem_Icc.mpr hord.2.2.2.le) hη0_Icc).mp
        ((potential_admissibleMap h0_mem).symm ▸ hPβ0),
      (hsmβ.lt_iff_lt hη0_Icc (right_mem_Icc.mpr hord.2.2.2.le)).mp
        ((potential_admissibleMap h0_mem).symm ▸ hP01)⟩
  have hF0 : shockMismatch P g α β 0 0 < 0 := by
    rw [shockMismatch_apply, leftFluxSol_zero, zero_mul, sub_zero, add_zero]
    exact rightFluxSol_neg hR hord hP hG 0 _ hη0_Ioo
  refine ⟨h0_mem, (shockMismatch_lt_zero_iff hR hord hP hG h0_mem).mp hF0, fun φ_l hφ ↦ ?_⟩
  exact (strictAntiOn_shockSpeed hR hord hP hG).antitoneOn h0_mem hφ hφ.1.1

/-- When $P(0) < P(1) < P(\alpha)$, we have $1 \in \mathcal{J}$, $c^*(\zeta(1)) < 0$, and
$c^*(\zeta(1))$ is the minimum shock speed across $\mathcal{I}$. -/
theorem shockSpeed_admissibleInvMap_one_neg_of_potential_one_lt (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hP01 : P 0 < P 1) (hP1α : P 1 < P α) :
    1 ∈ admissibleRightInterval P α β ∧
      shockSpeed P g α β (admissibleInvMap P α 1) < 0 ∧
      ∀ φ_l ∈ admissibleInterval P α β,
        shockSpeed P g α β (admissibleInvMap P α 1) ≤ shockSpeed P g α β φ_l := by
  have hαβ := alpha_lt_beta_of_ord hord
  have h1_mem := (one_mem_admissibleRightInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP hP01).mpr
    hP1α.le
  let ζ₁ : ℝ := admissibleInvMap P α 1
  have hζ₁_mem : ζ₁ ∈ admissibleInterval P α β := admissibleInvMap_mem h1_mem
  have hηζ₁ : admissibleMap P β ζ₁ = 1 := admissibleMap_admissibleInvMap hR.1 hord.1 hαβ hP h1_mem
  have hsm0 := strictMonoOn_potential_Icc_zero_alpha hR.1 hαβ hord.2.2.2 hP
  have hζ₁_Ioo : ζ₁ ∈ Ioo 0 α :=
    ⟨(hsm0.lt_iff_lt (left_mem_Icc.mpr hord.1.le) hζ₁_mem.1).mp
        ((potential_admissibleInvMap h1_mem).symm ▸ hP01),
      (hsm0.lt_iff_lt hζ₁_mem.1 (right_mem_Icc.mpr hord.1.le)).mp
        ((potential_admissibleInvMap h1_mem).symm ▸ hP1α)⟩
  have hF0 : 0 < shockMismatch P g α β 0 ζ₁ := by
    rw [shockMismatch_apply, hηζ₁, rightFluxSol_one, zero_mul, zero_sub, add_zero, neg_pos]
    exact leftFluxSol_neg hR hord hP hG 0 ζ₁ hζ₁_Ioo
  have hmin_eq := minSpeedLeftState_eq_admissibleInvMap_one hR.1 hord.1 hαβ hord.2.2.2 hP hP01
    hP1α.le
  refine ⟨h1_mem, (shockMismatch_pos_iff hR hord hP hG hζ₁_mem).mp hF0, fun φ_l hφ ↦ ?_⟩
  rw [← hmin_eq]
  exact shockSpeed_minSpeedLeftState_le hR hord hP hG hP01 hφ

end SpeedBounds

/-! ### 4. Hyperbolic Balance-Law Counterpart and Lax Characteristic-Speed Inequalities -/

/-- Combined flux profile $z_c$ on $[0, \alpha] \cup [\beta, 1]$, agreeing with `leftFluxSol` on
$(-\infty, \alpha]$ and `rightFluxSol` on $(\alpha, \infty)$. -/
def combinedFluxSol (P g : ℝ → ℝ) (α β c u : ℝ) : ℝ :=
  if u ≤ α then leftFluxSol P g α c u else rightFluxSol P g β c u
theorem combinedFluxSol_def (P g : ℝ → ℝ) (α β c u : ℝ) :
    combinedFluxSol P g α β c u =
      if u ≤ α then leftFluxSol P g α c u else rightFluxSol P g β c u := rfl
@[simp, grind =] theorem combinedFluxSol_apply (P g : ℝ → ℝ) (α β c u : ℝ) :
    combinedFluxSol P g α β c u =
      if u ≤ α then leftFluxSol P g α c u else rightFluxSol P g β c u := rfl

/-- On $(-\infty, \alpha]$, `combinedFluxSol` coincides with `leftFluxSol`. -/
theorem combinedFluxSol_of_le_alpha (P g : ℝ → ℝ) (α β c : ℝ) {u : ℝ} (hu : u ≤ α) :
    combinedFluxSol P g α β c u = leftFluxSol P g α c u :=
  ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- On $(\alpha, \infty)$, `combinedFluxSol` coincides with `rightFluxSol`. -/
theorem combinedFluxSol_of_alpha_lt (P g : ℝ → ℝ) (α β c : ℝ) {u : ℝ} (hu : α < u) :
    combinedFluxSol P g α β c u = rightFluxSol P g β c u :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hu.not_ge

/-- When $\alpha < \beta \le u$, `combinedFluxSol` coincides with `rightFluxSol`. -/
theorem combinedFluxSol_of_beta_le (P g : ℝ → ℝ) {α β : ℝ} (hαβ : α < β) (c : ℝ) {u : ℝ}
    (hu : β ≤ u) : combinedFluxSol P g α β c u = rightFluxSol P g β c u :=
  combinedFluxSol_of_alpha_lt P g α β c (hαβ.trans_le hu)

/-- Hyperbolic characteristic speed $\lambda(u) := c + D(u)\,g(u)/z_c(u)$ of the balance law
$u_t - z_c(u)_x = g(u)$ on $(0, \alpha) \cup (\beta, 1)$. -/
def characteristicSpeed (P g : ℝ → ℝ) (α β c u : ℝ) : ℝ :=
  c + diffusivity P u * g u / combinedFluxSol P g α β c u
theorem characteristicSpeed_def (P g : ℝ → ℝ) (α β c u : ℝ) :
    characteristicSpeed P g α β c u =
      c + diffusivity P u * g u / combinedFluxSol P g α β c u := rfl
@[simp, grind =] theorem characteristicSpeed_apply (P g : ℝ → ℝ) (α β c u : ℝ) :
    characteristicSpeed P g α β c u =
      c + diffusivity P u * g u / combinedFluxSol P g α β c u := rfl

section HyperbolicCounterpart
variable {P g : ℝ → ℝ} {α γ β : ℝ}

/-- Strict negativity of `combinedFluxSol` on $(0, \alpha) \cup (\beta, 1)$. -/
theorem combinedFluxSol_neg (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ)
    {u : ℝ} (hu : u ∈ Ioo 0 α ∪ Ioo β 1) :
    combinedFluxSol P g α β c u < 0 := by
  rcases hu with hu_l | hu_r
  · rw [combinedFluxSol_of_le_alpha P g α β c hu_l.2.le]
    exact leftFluxSol_neg hR hord hP hG c u hu_l
  · rw [combinedFluxSol_of_beta_le P g (alpha_lt_beta_of_ord hord) c hu_r.1.le]
    exact rightFluxSol_neg hR hord hP hG c u hu_r

/-- Continuity of `combinedFluxSol` on the two-phase positive-diffusivity domain
$[0, \alpha] \cup [\beta, 1]$. -/
theorem continuousOn_combinedFluxSol (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) :
    ContinuousOn (combinedFluxSol P g α β c) (Icc 0 α ∪ Icc β 1) := by
  have hαβ := alpha_lt_beta_of_ord hord
  intro u hu
  rcases hu with hu_l | hu_r
  · have hnhds : Iio β ∈ 𝓝 u := Iio_mem_nhds (hu_l.2.trans_lt hαβ)
    have hinter : (Icc 0 α ∪ Icc β 1) ∩ Iio β = Icc 0 α := by
      ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Iio]
      exact ⟨by rintro ⟨⟨h1, h2⟩ | ⟨h1, _⟩, hlt⟩; exacts [⟨h1, h2⟩, absurd hlt h1.not_gt],
        fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨h1, h2⟩, h2.trans_lt hαβ⟩⟩
    rw [← continuousWithinAt_inter' (nhdsWithin_le_nhds hnhds), hinter]
    exact ((continuousOn_leftFluxSol hR hord hP hG c).congr
      (fun x hx ↦ combinedFluxSol_of_le_alpha P g α β c hx.2)) u hu_l
  · have hnhds : Ioi α ∈ 𝓝 u := Ioi_mem_nhds (hαβ.trans_le hu_r.1)
    have hinter : (Icc 0 α ∪ Icc β 1) ∩ Ioi α = Icc β 1 := by
      ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioi]
      exact ⟨by rintro ⟨⟨_, h2⟩ | ⟨h1, h2⟩, hgt⟩; exacts [absurd hgt h2.not_gt, ⟨h1, h2⟩],
        fun ⟨h1, h2⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, hαβ.trans_le h1⟩⟩
    rw [← continuousWithinAt_inter' (nhdsWithin_le_nhds hnhds), hinter]
    exact ((continuousOn_rightFluxSol hR hord hP hG c).congr
      (fun x hx ↦ combinedFluxSol_of_beta_le P g hαβ c hx.1)) u hu_r

/-- Sign inequality $D(u)\,g(u)/z_c(u) > 0$ on $(0, \alpha)$. -/
theorem diffusivity_mul_reaction_div_combinedFluxSol_pos (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 α) :
    0 < diffusivity P u * g u / combinedFluxSol P g α β c u := by
  have hnum : diffusivity P u * g u < 0 :=
    mul_neg_of_pos_of_neg (hP.1 u (Or.inl hu)) (hG.2.2.1 u ⟨hu.1, hu.2.trans hord.2.1⟩)
  exact div_pos_of_neg_of_neg hnum (combinedFluxSol_neg hR hord hP hG c (Or.inl hu))

/-- Sign inequality $D(u)\,g(u)/z_c(u) < 0$ on $(\beta, 1)$. -/
theorem diffusivity_mul_reaction_div_combinedFluxSol_neg (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) {u : ℝ} (hu : u ∈ Ioo β 1) :
    diffusivity P u * g u / combinedFluxSol P g α β c u < 0 := by
  have hnum : 0 < diffusivity P u * g u :=
    mul_pos (hP.1 u (Or.inr hu)) (hG.2.2.2 u ⟨hord.2.2.1.trans hu.1, hu.2⟩)
  exact div_neg_of_pos_of_neg hnum (combinedFluxSol_neg hR hord hP hG c (Or.inr hu))

/-- Pointwise derivative of `combinedFluxSol` on $(0, \alpha) \cup (\beta, 1)$. -/
theorem hasDerivAt_combinedFluxSol (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ)
    {u : ℝ} (hu : u ∈ Ioo 0 α ∪ Ioo β 1) :
    HasDerivAt (combinedFluxSol P g α β c) (-characteristicSpeed P g α β c u) u := by
  rcases hu with hu_l | hu_r
  · have hev : combinedFluxSol P g α β c =ᶠ[𝓝 u] leftFluxSol P g α c := by
      filter_upwards [Iio_mem_nhds hu_l.2] with v hv
      exact combinedFluxSol_of_le_alpha P g α β c (le_of_lt hv)
    have hval : combinedFluxSol P g α β c u = leftFluxSol P g α c u :=
      combinedFluxSol_of_le_alpha P g α β c hu_l.2.le
    have hd := (hasDerivAt_leftFluxSol hR hord hP hG c hu_l).congr_of_eventuallyEq hev
    convert hd using 1
    rw [characteristicSpeed_apply, hval]
    ring
  · have hαu : α < u := (alpha_lt_beta_of_ord hord).trans hu_r.1
    have hev : combinedFluxSol P g α β c =ᶠ[𝓝 u] rightFluxSol P g β c := by
      filter_upwards [Ioi_mem_nhds hαu] with v hv
      exact combinedFluxSol_of_alpha_lt P g α β c hv
    have hval : combinedFluxSol P g α β c u = rightFluxSol P g β c u :=
      combinedFluxSol_of_alpha_lt P g α β c hαu
    have hd := (hasDerivAt_rightFluxSol hR hord hP hG c hu_r).congr_of_eventuallyEq hev
    convert hd using 1
    rw [characteristicSpeed_apply, hval]
    ring

/-- The derivative of the hyperbolic flux $-z_c(u)$ equals the characteristic speed $\lambda(u)$ on
$(0, \alpha) \cup (\beta, 1)$. -/
theorem neg_deriv_combinedFluxSol_eq_characteristicSpeed (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 α ∪ Ioo β 1) :
    -deriv (combinedFluxSol P g α β c) u = characteristicSpeed P g α β c u := by
  rw [(hasDerivAt_combinedFluxSol hR hord hP hG c hu).deriv, neg_neg]

/-- Geometric Rankine–Hugoniot chord-slope identity: at $c = c^*(\varphi_\ell)$, the shock speed is
the slope of the line joining $(\varphi_\ell, -z_c(\varphi_\ell))$ and
$(\eta(\varphi_\ell), -z_c(\eta(\varphi_\ell)))$. -/
theorem slope_neg_combinedFluxSol_shockSpeed (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    slope (fun u ↦ -combinedFluxSol P g α β (shockSpeed P g α β φ_l) u)
      φ_l (admissibleMap P β φ_l) = shockSpeed P g α β φ_l := by
  let c : ℝ := shockSpeed P g α β φ_l
  change slope (fun u ↦ -combinedFluxSol P g α β c u) φ_l (admissibleMap P β φ_l) = c
  have hαβ := alpha_lt_beta_of_ord hord
  rw [slope_def_field, combinedFluxSol_of_beta_le P g hαβ c (admissibleMap_mem_Icc hφ).1,
    combinedFluxSol_of_le_alpha P g α β c hφ.1.2]
  have hc : c = -(rightFluxSol P g β c (admissibleMap P β φ_l) - leftFluxSol P g α c φ_l) /
      (admissibleMap P β φ_l - φ_l) := shockSpeed_eq_neg_sub_div hR hord hP hG hφ
  exact (by ring : (-rightFluxSol P g β c (admissibleMap P β φ_l) -
      -leftFluxSol P g α c φ_l) / (admissibleMap P β φ_l - φ_l) =
    -(rightFluxSol P g β c (admissibleMap P β φ_l) - leftFluxSol P g α c φ_l) /
      (admissibleMap P β φ_l - φ_l)).trans hc.symm

/-- Explicit Rankine–Hugoniot quotient formula in terms of `combinedFluxSol`. -/
theorem shockSpeed_eq_combinedFluxSol_quotient (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    shockSpeed P g α β φ_l =
      -(combinedFluxSol P g α β (shockSpeed P g α β φ_l) (admissibleMap P β φ_l) -
          combinedFluxSol P g α β (shockSpeed P g α β φ_l) φ_l) /
        (admissibleMap P β φ_l - φ_l) := by
  have hαβ := alpha_lt_beta_of_ord hord
  rw [combinedFluxSol_of_beta_le P g hαβ _ (admissibleMap_mem_Icc hφ).1,
    combinedFluxSol_of_le_alpha P g α β _ hφ.1.2]
  exact shockSpeed_eq_neg_sub_div hR hord hP hG hφ

/-- Lax characteristic-speed inequality $\lambda(u) < c$ in the upper positive-diffusivity phase
$(\beta, 1)$. -/
theorem characteristicSpeed_lt_self (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo β 1) :
    characteristicSpeed P g α β c u < c := by
  have h := diffusivity_mul_reaction_div_combinedFluxSol_neg hR hord hP hG c hu
  rw [characteristicSpeed_apply]
  linarith

/-- Lax characteristic-speed inequality $c < \lambda(u)$ in the lower positive-diffusivity phase
$(0, \alpha)$. -/
theorem lt_characteristicSpeed_self (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 α) :
    c < characteristicSpeed P g α β c u := by
  have h := diffusivity_mul_reaction_div_combinedFluxSol_pos hR hord hP hG c hu
  rw [characteristicSpeed_apply]
  linarith

/-- Strict Lax entropy condition across every interior admissible shock pair
$(\varphi_\ell, \eta(\varphi_\ell))$ with $\varphi_\ell \in \mathrm{int}(\mathcal{I})$:
$\lambda(\eta(\varphi_\ell)) < c^*(\varphi_\ell) < \lambda(\varphi_\ell)$. -/
theorem lax_entropy_inequalities_interior (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφ : φ_l ∈ interior (admissibleInterval P α β)) :
    characteristicSpeed P g α β (shockSpeed P g α β φ_l) (admissibleMap P β φ_l) <
        shockSpeed P g α β φ_l ∧
      shockSpeed P g α β φ_l <
        characteristicSpeed P g α β (shockSpeed P g α β φ_l) φ_l :=
  ⟨characteristicSpeed_lt_self hR hord hP hG _
      (admissibleMap_mem_Ioo_of_mem_interior hR.1 hord.1 (alpha_lt_beta_of_ord hord)
        hord.2.2.2 hP hφ),
    lt_characteristicSpeed_self hR hord hP hG _
      (mem_Ioo_of_mem_interior_admissibleInterval hφ)⟩

end HyperbolicCounterpart

end

end Papers.arxiv_2604_19595
