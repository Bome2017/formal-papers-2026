module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.SecondOrderFunctional
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Admissible Approximations and Attainment of the Rayleigh Quotient on `𝒜` (`S^d`)

Truncated directional perturbations, dominated-convergence approximation of `calF` over
`admissibleSet` (Lemma 5.4), equality of `admissibleSet` and `tildeAdmissibleSet` infima, scaling
attainment for full-support profiles (Remark 5.3), and strict-cap attainment and boundary sign
obstruction analysis on `S^d ⊆ ℝ^(d + 1)`, under standard Lean axioms.

## Main declarations
* **Unnormalized and truncated perturbations**: `tildePsiDir`,
  `tildePsiDir_eq_psiDirDenom_mul_psiDir`, `calF_tildePsiDir_eq_calF_psiDir`,
  `tildePsiDir_mem_tildeAdmissibleSet`, `firstMoment_tildePsiDir_ne_zero`, `truncInvPowWeight`,
  `truncInvPowCenter`, `truncPsiDir`, `abs_truncPsiDir_le_two_mul_rho`,
  `neg_two_mul_rho_le_truncPsiDir`, `truncPsiDir_eq_zero_of_notMem_tsupport`,
  `integral_tsupport_truncPsiDir`.
* **Dominated convergence and admissible approximations**: `tendsto_truncInvPowWeight_L1`,
  `tendsto_integral_truncInvPowWeight`, `tendsto_truncInvPowCenter`, `tendsto_truncPsiDir_L1`,
  `tendsto_firstMoment_truncPsiDir`, `tendsto_weighted_quad_truncPsiDir`,
  `tendsto_calF_truncPsiDir`, `approxRadius`, `approxPsiSeq`,
  `isAdmissiblePerturbation_of_mem_admissibleSet`, `abs_approxPsiSeq_le`,
  `approxPsiSeq_mem_admissibleSet`, `isFiniteEnergyPerturbation_approxPsiSeq`,
  `tendsto_calF_approxPsiSeq`, `lemma_approx_admissibleSet_of_any_dir`,
  `lemma_approx_admissibleSet`, `csInf_calF_admissibleSet_eq_min`.
* **Full-support scaling and strict-cap attainment**:
  `exists_smul_psiDir_mem_admissibleSet_of_fullSupport`,
  `cos_lt_momentB_div_momentA_of_strictSupport`, `exists_smul_psiDir_neg_axis_mem_admissibleSet`,
  `neg_coeff_of_mem_admissibleSet_calF_eq_min`, `calF_gt_of_mem_admissibleSet_of_ortho_lt_axis`.

## Source correspondence
* `main.tex`, Subsection 5.3:
  `\label{eqn:Ftildephi=Fphi}`, Lemma 5.4, Remark 5.3, and Theorem 5.1(c)
  (`\label{thm:minF}`, `main.tex` line 1768).

## Formalization Notes
* In `arXiv:2608.26415v1`, Theorem 5.1(c) (`main.tex` line 1768) states that for
  any strictly supported equilibrium `ρ`, `ψ_{x₀}, ψ_{x₁} ∈ 𝒜̃ \ 𝒜` implies the minimum of `calF`
  over `𝒜` is never achieved in `𝒜`. Small positive multiples `α ψ_{-x₀}` of the antipodal axial
  mode lie in `𝒜` and attain `calF[α ψ_{-x₀}] = calF[ψ_{x₀}]`
  (`exists_smul_psiDir_neg_axis_mem_admissibleSet`), whereas any `𝒜`-minimizer on a strict cap has
  strictly negative axial coefficient `a < 0` (`neg_coeff_of_mem_admissibleSet_calF_eq_min`), making
  the minimum strictly unattained in `𝒜` whenever `calF[ψ_{x₁}] < calF[ψ_{x₀}]`
  (`calF_gt_of_mem_admissibleSet_of_ortho_lt_axis`).
-/

public section
noncomputable section
namespace Papers.arxiv_2608_26415
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {d : ℕ} {m κ R s η φ lam ε₀ : ℝ} {ρ ψ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}

/-! ### 1. Unnormalized and Truncated Directional Perturbations -/

private theorem continuous_inner_vec (v : AmbientSpace d) : Continuous (fun x : UnitSphere d ↦ ⟪v,
  x.1⟫) := continuous_const.inner continuous_subtype_val
private theorem continuous_inner_sub_vec (v c : AmbientSpace d) : Continuous (fun x : UnitSphere d ↦
  ⟪v, x.1 - c⟫) := continuous_const.inner (continuous_subtype_val.sub continuous_const)
private theorem integrable_mul_cont {f w : UnitSphere d → ℝ} (hf : Integrable f (sphereMeasure d))
    (hw : Continuous w) : Integrable (fun x ↦ f x * w x) (sphereMeasure d) := by
  have : Nonempty (UnitSphere d) := ⟨northPole d⟩; obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine (hf.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  change ‖f x * w x‖ ≤ max C 0 * ‖f x‖; rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
    ((hC x (mem_univ x)).trans (le_max_left C 0)) (norm_nonneg _)
private theorem smul_mem_tildeAdmissibleSet {α : ℝ} (hψ : ψ ∈ tildeAdmissibleSet d m ρ) (hα : α ≠ 0)
    : (fun x ↦ α * ψ x) ∈ tildeAdmissibleSet d m ρ := by
  obtain ⟨hint, hcompl, hmean, hquad, hfm⟩ := hψ
  exact ⟨hint.const_mul α, fun x hx ↦ by simp [hcompl x hx], by rw [integral_const_mul, hmean,
    mul_zero], (show (fun x ↦ ρ x ^ (m - 2) * (α * ψ x) ^ 2) = fun x ↦ α ^ 2 * (ρ x ^ (m - 2) *
      ψ x ^ 2) from funext fun _ ↦ by ring) ▸ hquad.const_mul (α ^ 2),
    by rw [firstMoment_smul]; exact smul_ne_zero hα hfm⟩
private theorem rpow_sub_two_mul_two_sub_pos {r : ℝ} (hr : 0 < r) (m : ℝ) : r ^ (m - 2) * r ^ (2 -
    m) = 1 := by
  rw [← Real.rpow_add hr, show m - 2 + (2 - m) = 0 by ring, Real.rpow_zero]
private theorem mul_rpow_one_sub_eq_rpow_two_sub {r : ℝ} (hr : 0 < r) (m : ℝ) : r * r ^ (1 - m) = r
    ^ (2 - m) := by
  rw [show (2 - m : ℝ) = 1 + (1 - m) by ring, Real.rpow_add hr, Real.rpow_one]
private theorem invPowWeight_ae_eq_ite (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) :
    invPowWeight d m ρ =ᵐ[sphereMeasure d] fun x ↦ if 0 < ρ x then ρ x ^ (2 - m) else 0 := by
  filter_upwards [(ae_restrict_iff' (isClosed_tsupport ρ).measurableSet).mp
    (ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm)] with x hx
  by_cases hts : x ∈ tsupport ρ
  exacts [by simp [invPowWeight_def, hts, hx hts], by simp [invPowWeight_def, hts,
    Function.notMem_support.mp fun hs ↦ hts (subset_tsupport ρ hs)]]
private theorem abs_inner_sub_le_two (y x : UnitSphere d) {c : AmbientSpace d} (hc : ‖c‖ ≤ 1) :
    |⟪y.1, x.1 - c⟫| ≤ 2 := by
  have h1 := abs_real_inner_le_norm y.1 (x.1 - c); have h2 := norm_sub_le x.1 c
  rw [norm_coe_unitSphere, one_mul] at h1; rw [norm_coe_unitSphere] at h2; linarith

/-- Unnormalized directional trial perturbation `ρ(x)^(2 - m) ⟪y, x - invPowCenter d m ρ⟫`. -/
def tildePsiDir (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y x : UnitSphere d) : ℝ :=
  if 0 < ρ x then ρ x ^ (2 - m) * ⟪y.1, x.1 - invPowCenter d m ρ⟫ else 0
/-- Definitional unfolding of `tildePsiDir`. -/
theorem tildePsiDir_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y x : UnitSphere d) : tildePsiDir d
  m ρ y x = if 0 < ρ x then ρ x ^ (2 - m) * ⟪y.1, x.1 - invPowCenter d m ρ⟫ else 0 := (rfl)
/-- Pointwise rescaling `tildePsiDir d m ρ y x = psiDirDenom d m ρ y * psiDir d m ρ y x`. -/
theorem tildePsiDir_eq_psiDirDenom_mul_psiDir (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y x :
    UnitSphere d) : tildePsiDir d m ρ y x = psiDirDenom d m ρ y.1 * psiDir d m ρ y x := by
  rw [tildePsiDir_def, psiDir_def]; split_ifs
  exacts [(mul_div_cancel₀ _ (psiDirDenom_pos hd hm hκ hρ hcm y).ne').symm, (mul_zero _).symm]
/-- Scale-invariance identity `calF d m ρ (tildePsiDir d m ρ y) = calF d m ρ (psiDir d m ρ y)`. -/
theorem calF_tildePsiDir_eq_calF_psiDir (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
    UnitSphere d) : calF d m ρ (tildePsiDir d m ρ y) = calF d m ρ (psiDir d m ρ y) := by
  rw [funext (tildePsiDir_eq_psiDirDenom_mul_psiDir hd hm hκ hρ hcm y), calF_smul d m ρ (psiDir d m
    ρ y) (psiDirDenom_pos hd hm hκ hρ hcm y).ne']
/-- For every `y : UnitSphere d`, `tildePsiDir d m ρ y` belongs to `tildeAdmissibleSet d m ρ`. -/
theorem tildePsiDir_mem_tildeAdmissibleSet (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
  IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
  UnitSphere d) : tildePsiDir d m ρ y ∈ tildeAdmissibleSet d m ρ := funext
  (tildePsiDir_eq_psiDirDenom_mul_psiDir hd hm hκ hρ hcm y) ▸
  smul_mem_tildeAdmissibleSet (psiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm y) (psiDirDenom_pos hd
  hm hκ hρ hcm y).ne'
/-- For every `y : UnitSphere d`, `firstMoment d (tildePsiDir d m ρ y) ≠ 0`. -/
theorem firstMoment_tildePsiDir_ne_zero (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
  IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
  UnitSphere d) : firstMoment d (tildePsiDir d m ρ y) ≠ 0 := (tildePsiDir_mem_tildeAdmissibleSet hd
  hm hκ hρ hcm y).2.2.2.2
/-- Truncated singular weight `ρ(x) min(ρ(x)^(1 - m), R)` where `ρ x > 0` (and `0` otherwise). -/
def truncInvPowWeight (d : ℕ) (m R : ℝ) (ρ : UnitSphere d → ℝ) (x : UnitSphere d) : ℝ :=
  if 0 < ρ x then ρ x * min (ρ x ^ (1 - m)) R else 0
/-- Definitional unfolding of `truncInvPowWeight`. -/
theorem truncInvPowWeight_def (d : ℕ) (m R : ℝ) (ρ : UnitSphere d → ℝ) (x : UnitSphere d) :
  truncInvPowWeight d m R ρ x = if 0 < ρ x then ρ x * min (ρ x ^ (1 - m)) R else 0 := (rfl)
/-- Normalized centre of mass of the truncated weight `truncInvPowWeight d m R ρ`. -/
def truncInvPowCenter (d : ℕ) (m R : ℝ) (ρ : UnitSphere d → ℝ) : AmbientSpace d :=
  generalCenterOfMass d (truncInvPowWeight d m R ρ)
/-- Definitional unfolding of `truncInvPowCenter`. -/
theorem truncInvPowCenter_def (d : ℕ) (m R : ℝ) (ρ : UnitSphere d → ℝ) : truncInvPowCenter d m R ρ
  = generalCenterOfMass d (truncInvPowWeight d m R ρ) := (rfl)
/-- Truncated directional perturbation with weight `truncInvPowWeight d m R ρ`. -/
def truncPsiDir (d : ℕ) (m R : ℝ) (ρ : UnitSphere d → ℝ) (y x : UnitSphere d) : ℝ :=
  truncInvPowWeight d m R ρ x * ⟪y.1, x.1 - truncInvPowCenter d m R ρ⟫
/-- Definitional unfolding of `truncPsiDir`. -/
theorem truncPsiDir_def (d : ℕ) (m R : ℝ) (ρ : UnitSphere d → ℝ) (y x : UnitSphere d) : truncPsiDir
  d m R ρ y x = truncInvPowWeight d m R ρ x * ⟪y.1, x.1 - truncInvPowCenter d m R ρ⟫ := (rfl)

private theorem truncInvPowWeight_nonneg (m : ℝ) (hR : 0 ≤ R) (ρ : UnitSphere d → ℝ) (x : UnitSphere
    d) : 0 ≤ truncInvPowWeight d m R ρ x := by
  rw [truncInvPowWeight_def]; split_ifs with hx
  exacts [mul_nonneg hx.le (le_min (Real.rpow_nonneg hx.le _) hR), le_rfl]
private theorem truncInvPowWeight_le_mul_rho (m : ℝ) (hR : 0 ≤ R) (hρ_nn : ∀ x, 0 ≤ ρ x) (x :
    UnitSphere d) : truncInvPowWeight d m R ρ x ≤ R * ρ x := by
  rw [truncInvPowWeight_def]; split_ifs with hx
  exacts [(mul_le_mul_of_nonneg_left (min_le_right _ R) hx.le).trans_eq (mul_comm _ _),
    mul_nonneg hR (hρ_nn x)]
private theorem truncInvPowWeight_le_ite_rpow (m R : ℝ) (ρ : UnitSphere d → ℝ) (x : UnitSphere d) :
    truncInvPowWeight d m R ρ x ≤ if 0 < ρ x then ρ x ^ (2 - m) else 0 := by
  rw [truncInvPowWeight_def]; split_ifs with hx
  exacts [(mul_le_mul_of_nonneg_left (min_le_left _ R) hx.le).trans_eq
    (mul_rpow_one_sub_eq_rpow_two_sub hx m), le_rfl]
private theorem measurable_truncInvPowWeight (m R : ℝ) (hcont : Continuous ρ) : Measurable
  (truncInvPowWeight d m R ρ) :=
  Measurable.ite (isOpen_lt continuous_const hcont).measurableSet
    (hcont.measurable.mul ((hcont.measurable.pow_const (1 - m)).min measurable_const))
    measurable_const
private theorem integrable_truncInvPowWeight (m : ℝ) (hR : 0 ≤ R) (hcont : Continuous ρ) (hprob :
  IsProbDensity d ρ) : Integrable (truncInvPowWeight d m R ρ) (sphereMeasure d) :=
  (hprob.integrable.const_mul R).mono' (measurable_truncInvPowWeight m R hcont).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (truncInvPowWeight_nonneg m hR ρ x)).trans_le
      (truncInvPowWeight_le_mul_rho m hR hprob.nonneg x))
private theorem integral_truncInvPowWeight_pos (m : ℝ) (hR : 0 < R) (hcont : Continuous ρ) (hprob :
    IsProbDensity d ρ) : 0 < ∫ x, truncInvPowWeight d m R ρ x ∂sphereMeasure d := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (truncInvPowWeight_nonneg m hR.le ρ))
    (integrable_truncInvPowWeight m hR.le hcont hprob)]
  have hsupp : Function.support (truncInvPowWeight d m R ρ) = Function.support ρ := by
    ext x; rw [Function.mem_support, Function.mem_support, truncInvPowWeight_def]; split_ifs with hx
    exacts [⟨fun _ ↦ hx.ne', fun _ ↦ (mul_pos hx (lt_min (Real.rpow_pos_of_pos hx _) hR)).ne'⟩,
      ⟨fun h ↦ (h rfl).elim, fun hne ↦ (hx ((hprob.nonneg x).lt_of_ne' hne)).elim⟩]
  refine hsupp ▸ hcont.isOpen_support.measure_pos (sphereMeasure d) (nonempty_iff_ne_empty.mpr ?_)
  intro hemp; rw [Function.support_eq_empty_iff] at hemp
  linarith [hprob.integral_eq_one, show ∫ x, ρ x ∂sphereMeasure d = 0 by simp [hemp]]
private theorem norm_truncInvPowCenter_le_one (m : ℝ) (hR : 0 < R) (hcont : Continuous ρ) (hprob :
  IsProbDensity d ρ) : ‖truncInvPowCenter d m R ρ‖ ≤ 1 :=
  norm_generalCenterOfMass_le_one (truncInvPowWeight_nonneg m hR.le ρ)
  (integral_truncInvPowWeight_pos m hR hcont hprob)
private theorem integrable_truncPsiDir (m : ℝ) (hR : 0 ≤ R) (hcont : Continuous ρ) (hprob :
  IsProbDensity d ρ) (y : UnitSphere d) : Integrable (truncPsiDir d m R ρ y) (sphereMeasure d) :=
  integrable_mul_cont (integrable_truncInvPowWeight m hR hcont hprob)
  (continuous_inner_sub_vec y.1 (truncInvPowCenter d m R ρ))

/-- Two-sided pointwise domination `|truncPsiDir d m R ρ y x| ≤ 2 * R * ρ x` for `0 < R`. -/
theorem abs_truncPsiDir_le_two_mul_rho (hR : 0 < R) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (y x :
    UnitSphere d) : |truncPsiDir d m R ρ y x| ≤ 2 * R * ρ x := by
  rw [truncPsiDir_def, abs_mul, abs_of_nonneg (truncInvPowWeight_nonneg m hR.le ρ x)]
  exact (mul_le_mul (truncInvPowWeight_le_mul_rho m hR.le hρ.isProbDensity.nonneg x)
    (abs_inner_sub_le_two y x (norm_truncInvPowCenter_le_one m hR hρ.continuous hρ.isProbDensity))
    (abs_nonneg _) (mul_nonneg hR.le (hρ.isProbDensity.nonneg x))).trans_eq (by ring)
/-- Pointwise lower bound `-2 * R * ρ x ≤ truncPsiDir d m R ρ y x` for `0 < R`. -/
theorem neg_two_mul_rho_le_truncPsiDir (hR : 0 < R) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (y x :
    UnitSphere d) : -2 * R * ρ x ≤ truncPsiDir d m R ρ y x := by
  linarith [neg_le_of_abs_le (abs_truncPsiDir_le_two_mul_rho hR hρ y x)]
/-- `truncPsiDir d m R ρ y` vanishes outside `tsupport ρ`. -/
theorem truncPsiDir_eq_zero_of_notMem_tsupport (m R : ℝ) (ρ : UnitSphere d → ℝ) (y x : UnitSphere d)
    (hx : x ∉ tsupport ρ) : truncPsiDir d m R ρ y x = 0 := by
  simp [truncPsiDir_def, truncInvPowWeight_def, Function.notMem_support.mp fun hs ↦ hx
    (subset_tsupport ρ hs)]
/-- Zero-mean identity `∫_{tsupport ρ} truncPsiDir d m R ρ y x dS(x) = 0` for `0 < R`. -/
theorem integral_tsupport_truncPsiDir (hR : 0 < R) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (y :
    UnitSphere d) : ∫ x in tsupport ρ, truncPsiDir d m R ρ y x ∂sphereMeasure d = 0 := by
  have hint := integrable_truncInvPowWeight m hR.le hρ.continuous hρ.isProbDensity
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (truncPsiDir_eq_zero_of_notMem_tsupport m R ρ
    y), show (fun x ↦ truncPsiDir d m R ρ y x) = fun x ↦ truncInvPowWeight d m R ρ x * ⟪y.1, x.1⟫ -
      ⟪y.1, truncInvPowCenter d m R ρ⟫ * truncInvPowWeight d m R ρ x from funext fun x ↦ by
    rw [truncPsiDir_def, inner_sub_right]; ring, integral_sub (integrable_mul_cont hint
    (continuous_inner_vec y.1)) (hint.const_mul _), integral_const_mul, ← inner_firstMoment_left y.1
    hint, truncInvPowCenter_def, generalCenterOfMass_def, real_inner_smul_right]
  field_simp [(integral_truncInvPowWeight_pos m hR hρ.continuous hρ.isProbDensity).ne']; ring

/-! ### 2. Dominated Convergence as `R → ∞` and Admissible Approximations -/

private theorem tendsto_firstMoment_of_L1 {f : UnitSphere d → ℝ} {g : ℝ → UnitSphere d → ℝ} (hf :
    Integrable f (sphereMeasure d)) (hg : ∀ R ≥ 0, Integrable (g R) (sphereMeasure d)) (hL1 :
    Tendsto (fun R : ℝ ↦ ∫ x, |f x - g R x| ∂sphereMeasure d) atTop (𝓝 0)) : Tendsto (fun R : ℝ ↦
    firstMoment d (g R)) atTop (𝓝 (firstMoment d f)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hL1)
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR; rw [← firstMoment_sub (hg R hR) hf]
  exact (norm_firstMoment_le d _).trans_eq (integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _
    _))

/-- `L¹` limit `∫ |invPowWeight d m ρ x - truncInvPowWeight d m R ρ x| dS(x) → 0` as `R → ∞`. -/
theorem tendsto_truncInvPowWeight_L1 (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) :
    Tendsto (fun R : ℝ ↦ ∫ x, |invPowWeight d m ρ x - truncInvPowWeight d m R ρ x| ∂sphereMeasure d)
    atTop (𝓝 0) := by
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm; have hae :=
    invPowWeight_ae_eq_ite hd hm hκ hρ hcm; rw [show (0 : ℝ) = ∫ _ : UnitSphere d, (0 : ℝ)
    ∂sphereMeasure d by simp]
  refine tendsto_integral_filter_of_dominated_convergence (invPowWeight d m ρ)
    (Eventually.of_forall fun R ↦ (hint.aestronglyMeasurable.sub (measurable_truncInvPowWeight m R
    hρ.continuous).aestronglyMeasurable).norm) ?_ hint ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with R (hR : 0 ≤ R); filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.mpr ((truncInvPowWeight_le_ite_rpow m R
      ρ x).trans_eq hx.symm))]; linarith [truncInvPowWeight_nonneg m hR ρ x]
  · filter_upwards [hae] with x hx; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (if 0 < ρ x then ρ x ^ (1 - m) else 0)] with R hR
    rw [mem_Ici] at hR; rw [hx, truncInvPowWeight_def]; split_ifs with hpos
    exacts [by simp only [hpos, ↓reduceIte] at hR; rw [min_eq_left hR,
      mul_rpow_one_sub_eq_rpow_two_sub hpos m, sub_self, abs_zero], by simp]
/-- Convergence `∫ truncInvPowWeight d m R ρ x dS(x) → momentA d m ρ` as `R → ∞`. -/
theorem tendsto_integral_truncInvPowWeight (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) :
    Tendsto (fun R : ℝ ↦ ∫ x, truncInvPowWeight d m R ρ x ∂sphereMeasure d) atTop (𝓝 (momentA d m
    ρ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_truncInvPowWeight_L1 hd hm hκ hρ hcm))
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R (hR : 0 ≤ R)
  rw [← integral_invPowWeight_eq_momentA, ← integral_sub (integrable_truncInvPowWeight m hR
    hρ.continuous hρ.isProbDensity) (integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ
    hcm)]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [Real.norm_eq_abs, abs_sub_comm]))
/-- Convergence `truncInvPowCenter d m R ρ → invPowCenter d m ρ` as `R → ∞`. -/
theorem tendsto_truncInvPowCenter (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) :
    Tendsto (fun R : ℝ ↦ truncInvPowCenter d m R ρ) atTop (𝓝 (invPowCenter d m ρ)) := by
  rw [invPowCenter_def, generalCenterOfMass_def, integral_invPowWeight_eq_momentA]
  exact ((tendsto_integral_truncInvPowWeight hd hm hκ hρ hcm).inv₀
    (momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm).ne').smul
    (tendsto_firstMoment_of_L1 (integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm)
      (fun _ hR ↦ integrable_truncInvPowWeight m hR hρ.continuous hρ.isProbDensity)
      (tendsto_truncInvPowWeight_L1 hd hm hκ hρ hcm))
/-- `L¹` convergence `∫ |tildePsiDir d m ρ y x - truncPsiDir d m R ρ y x| dS(x) → 0` as `R → ∞`. -/
theorem tendsto_truncPsiDir_L1 (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ : IsCanonicalEquilibrium d
    m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y : UnitSphere d) : Tendsto
    (fun R : ℝ ↦ ∫ x, |tildePsiDir d m ρ y x - truncPsiDir d m R ρ y x| ∂sphereMeasure d) atTop (𝓝
    0) := by
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_truncInvPowCenter hd hm hκ hρ
      hcm)).mul_const (momentA d m ρ)).add ((tendsto_truncInvPowWeight_L1 hd hm hκ hρ
      hcm).const_mul 2))
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R); let cd := ‖truncInvPowCenter d m R ρ -
    invPowCenter d m ρ‖; have hint_d : Integrable (fun x ↦ |invPowWeight d m ρ x - truncInvPowWeight
    d m R ρ x|) (sphereMeasure d) := (hint.sub (integrable_truncInvPowWeight m hR.le hρ.continuous
    hρ.isProbDensity)).abs; have hint_l : Integrable (fun x ↦ |tildePsiDir d m ρ y x - truncPsiDir d
    m R ρ y x|) (sphereMeasure d) := ((tildePsiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm y).1.sub
    (integrable_truncPsiDir m hR.le hρ.continuous hρ.isProbDensity y)).abs
  refine (integral_mono_ae hint_l ((hint.const_mul cd).add (hint_d.const_mul 2)) ?_).trans_eq ?_
  · filter_upwards [invPowWeight_ae_eq_ite hd hm hκ hρ hcm] with x hx; dsimp only [Pi.add_apply]
    have hw : 0 ≤ invPowWeight d m ρ x := invPowWeight_def d m ρ ▸ indicator_nonneg (fun z _ ↦
      Real.rpow_nonneg (hρ.isProbDensity.nonneg z) _) x
    have h1 : |⟪y.1, truncInvPowCenter d m R ρ - invPowCenter d m ρ⟫| ≤ cd := by
      simpa [cd, norm_coe_unitSphere] using abs_real_inner_le_norm y.1 _
    have h2 := abs_inner_sub_le_two y x (norm_truncInvPowCenter_le_one m hR hρ.continuous
      hρ.isProbDensity)
    rw [show tildePsiDir d m ρ y x - truncPsiDir d m R ρ y x = invPowWeight d m ρ x *
        ⟪y.1, truncInvPowCenter d m R ρ - invPowCenter d m ρ⟫ + (invPowWeight d m ρ x -
        truncInvPowWeight d m R ρ x) * ⟪y.1, x.1 - truncInvPowCenter d m R ρ⟫ by
      have : tildePsiDir d m ρ y x = invPowWeight d m ρ x * ⟪y.1, x.1 - invPowCenter d m ρ⟫ := by
        rw [tildePsiDir_def, hx]; split_ifs <;> simp
      rw [this, truncPsiDir_def, inner_sub_right, inner_sub_right, inner_sub_right]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hw, mul_comm]; exact mul_le_mul_of_nonneg_right h1 hw
    · rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · dsimp only [Pi.add_apply]; rw [integral_add (hint.const_mul cd) (hint_d.const_mul 2),
      integral_const_mul, integral_const_mul, integral_invPowWeight_eq_momentA]
/-- Convergence `firstMoment d (truncPsiDir d m R ρ y) → firstMoment d (tildePsiDir d m ρ y)`. -/
theorem tendsto_firstMoment_truncPsiDir (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
  IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
  UnitSphere d) : Tendsto (fun R : ℝ ↦ firstMoment d (truncPsiDir d m R ρ y)) atTop (𝓝 (firstMoment
  d (tildePsiDir d m ρ y))) :=
  tendsto_firstMoment_of_L1 (tildePsiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm y).1 (fun _ hR ↦
  integrable_truncPsiDir m hR hρ.continuous hρ.isProbDensity y) (tendsto_truncPsiDir_L1 hd hm hκ hρ
  hcm y)

private theorem abs_truncPsiDir_le_two_rpow (hR : 0 < R) (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (y : UnitSphere d) {x : UnitSphere d} (hpos : 0 < ρ x) : |truncPsiDir d m R ρ y x| ≤ 2 * ρ x ^
    (2 - m) := by
  rw [truncPsiDir_def, abs_mul, abs_of_nonneg (truncInvPowWeight_nonneg m hR.le ρ x), mul_comm 2]
  exact mul_le_mul (by simpa [hpos] using truncInvPowWeight_le_ite_rpow m R ρ x)
    (abs_inner_sub_le_two y x (norm_truncInvPowCenter_le_one m hR hρ.continuous hρ.isProbDensity))
    (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
private theorem integrableOn_weighted_quad_truncPsiDir (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hR :
    0 < R) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ •
    x₀.1) (y : UnitSphere d) : IntegrableOn (fun x ↦ ρ x ^ (m - 2) * truncPsiDir d m R ρ y x ^ 2)
    (tsupport ρ) (sphereMeasure d) := by
  refine (((integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm).const_mul
    4).integrableOn).mono' ((hρ.continuous.measurable.pow_const (m - 2)).mul
    (((measurable_truncInvPowWeight m R hρ.continuous).mul (continuous_inner_sub_vec y.1
    (truncInvPowCenter d m R ρ)).measurable).pow_const 2)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' (isClosed_tsupport ρ).measurableSet]; refine ae_of_all _ fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _)
    (sq_nonneg _)), invPowWeight_def, indicator_of_mem hx]; by_cases hpos : 0 < ρ x
  · have habs := (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (abs_truncPsiDir_le_two_rpow hR hρ y hpos) 2)
    exact (mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hpos.le _)).trans_eq (by
      rw [show ρ x ^ (m - 2) * (2 * ρ x ^ (2 - m)) ^ 2 = 4 * (ρ x ^ (m - 2) * ρ x ^ (2 - m)) *
        ρ x ^ (2 - m) by ring, rpow_sub_two_mul_two_sub_pos hpos m, mul_one])
  · simp [truncPsiDir_def, truncInvPowWeight_def, hpos,
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _)]

/-- Weighted quadratic convergence of `truncPsiDir d m R ρ y` to `tildePsiDir d m ρ y`. -/
theorem tendsto_weighted_quad_truncPsiDir (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
    UnitSphere d) : Tendsto (fun R : ℝ ↦ ∫ x in tsupport ρ, ρ x ^ (m - 2) * truncPsiDir d m R ρ y x
    ^ 2 ∂sphereMeasure d) atTop (𝓝 (∫ x in tsupport ρ, ρ x ^ (m - 2) * tildePsiDir d m ρ y x ^ 2
    ∂sphereMeasure d)) := by
  have htilde := tildePsiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm y
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_truncPsiDir_L1 hd hm hκ hρ hcm y).const_mul 4)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R); have hint_qR :=
    integrableOn_weighted_quad_truncPsiDir hd hm hκ hR hρ hcm y; have hint_d : Integrable (fun x ↦
    |tildePsiDir d m ρ y x - truncPsiDir d m R ρ y x|) (sphereMeasure d) := (htilde.1.sub
    (integrable_truncPsiDir m hR.le hρ.continuous hρ.isProbDensity y)).abs
  rw [← integral_sub hint_qR htilde.2.2.2.1]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_qR.sub htilde.2.2.2.1).norm
    (hint_d.const_mul 4).integrableOn fun x ↦ ?_).trans ?_)
  · rw [Pi.sub_apply, Real.norm_eq_abs, show ρ x ^ (m - 2) * truncPsiDir d m R ρ y x ^ 2 -
      ρ x ^ (m - 2) * tildePsiDir d m ρ y x ^ 2 = -(ρ x ^ (m - 2) * (tildePsiDir d m ρ y x ^ 2 -
      truncPsiDir d m R ρ y x ^ 2)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _)]
    by_cases hpos : 0 < ρ x
    · have hb1 : |tildePsiDir d m ρ y x| ≤ 2 * ρ x ^ (2 - m) := by
        rw [tildePsiDir_def]; simp only [hpos, ↓reduceIte, abs_mul, abs_of_pos
          (Real.rpow_pos_of_pos hpos _)]; rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (abs_inner_sub_le_two y x (norm_generalCenterOfMass_le_one
          (fun z ↦ invPowWeight_def d m ρ ▸ indicator_nonneg (fun w _ ↦ Real.rpow_nonneg
            (hρ.isProbDensity.nonneg w) _) z) (integral_invPowWeight_eq_momentA d m ρ ▸
            momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm))) (Real.rpow_nonneg hpos.le _)
      have hsum : |tildePsiDir d m ρ y x + truncPsiDir d m R ρ y x| ≤ 4 * ρ x ^ (2 - m) :=
        (abs_add_le _ _).trans (by linarith [abs_truncPsiDir_le_two_rpow hR hρ y hpos])
      rw [show |tildePsiDir d m ρ y x ^ 2 - truncPsiDir d m R ρ y x ^ 2| = |tildePsiDir d m ρ y x +
        truncPsiDir d m R ρ y x| * |tildePsiDir d m ρ y x - truncPsiDir d m R ρ y x| by
          rw [← abs_mul]; congr 1; ring, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hpos.le _)) (abs_nonneg _)).trans_eq (by
        rw [show ρ x ^ (m - 2) * (4 * ρ x ^ (2 - m)) = 4 * (ρ x ^ (m - 2) * ρ x ^ (2 - m)) by ring,
          rpow_sub_two_mul_two_sub_pos hpos m, mul_one])
    · simp [tildePsiDir_def, truncPsiDir_def, truncInvPowWeight_def, hpos]
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hint_d (ae_of_all _ fun _ ↦ abs_nonneg _)) (by norm_num)

/-- Convergence `calF d m ρ (truncPsiDir d m R ρ y) → calF d m ρ (psiDir d m ρ y)` as `R → ∞`. -/
theorem tendsto_calF_truncPsiDir (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ : IsCanonicalEquilibrium
    d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y : UnitSphere d) : Tendsto
    (fun R : ℝ ↦ calF d m ρ (truncPsiDir d m R ρ y)) atTop (𝓝 (calF d m ρ (psiDir d m ρ y))) := by
  rw [← calF_tildePsiDir_eq_calF_psiDir hd hm hκ hρ hcm y, calF_def]
  exact (tendsto_weighted_quad_truncPsiDir hd hm hκ hρ hcm y).div
    (((tendsto_firstMoment_truncPsiDir hd hm hκ hρ hcm y).norm).pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (firstMoment_tildePsiDir_ne_zero hd hm hκ hρ hcm y)))
/-- Truncation radius sequence `R_n ≥ 1` ensuring nonvanishing first moments for all `n`. -/
def approxRadius (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y : UnitSphere d) (n : ℕ) : ℝ := max 1
  (sInf {r : ℝ | 1 ≤ r ∧ ∀ R ≥ r, firstMoment d (truncPsiDir d m R ρ y) ≠ 0} + 1) + n
/-- Definitional unfolding of `approxRadius`. -/
theorem approxRadius_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y : UnitSphere d) (n : ℕ) :
  approxRadius d m ρ y n = max 1 (sInf {r : ℝ | 1 ≤ r ∧ ∀ R ≥ r, firstMoment d (truncPsiDir d m R ρ
  y) ≠ 0} + 1) + n := (rfl)
private theorem approxRadius_spec (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
    UnitSphere d) (n : ℕ) : 0 < approxRadius d m ρ y n ∧ firstMoment d (truncPsiDir d m
    (approxRadius d m ρ y n) ρ y) ≠ 0 := by
  let T : Set ℝ := {r : ℝ | 1 ≤ r ∧ ∀ R ≥ r, firstMoment d (truncPsiDir d m R ρ y) ≠ 0}
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tendsto_firstMoment_truncPsiDir hd hm hκ hρ hcm
    y).eventually_ne (firstMoment_tildePsiDir_ne_zero hd hm hκ hρ hcm y))
  have hT_ne : T.Nonempty := ⟨max 1 R₁, le_max_left 1 R₁, fun R hR ↦ hR₁ R ((le_max_right 1
    R₁).trans hR)⟩
  have hbdd : BddBelow T := ⟨1, fun _ h ↦ h.1⟩; have hn := Nat.cast_nonneg (α := ℝ) n
  obtain ⟨r, ⟨_, hr⟩, hr_lt⟩ := (csInf_lt_iff hbdd hT_ne).mp (lt_add_one (sInf T))
  exact ⟨by rw [approxRadius_def]; linarith [le_max_left 1 (sInf T + 1)],
    hr _ (by rw [approxRadius_def]; linarith [le_max_right 1 (sInf T + 1)])⟩
/-- Scaled admissible approximation sequence derived from `truncPsiDir` at `approxRadius`. -/
def approxPsiSeq (d : ℕ) (m ε₀ : ℝ) (ρ : UnitSphere d → ℝ) (y : UnitSphere d) (n : ℕ) (x :
  UnitSphere d) : ℝ := (1 / (2 * approxRadius d m ρ y n * ε₀)) * truncPsiDir d m (approxRadius d m
  ρ y n) ρ y x
/-- Definitional unfolding of `approxPsiSeq`. -/
theorem approxPsiSeq_def (d : ℕ) (m ε₀ : ℝ) (ρ : UnitSphere d → ℝ) (y : UnitSphere d) (n : ℕ) (x :
  UnitSphere d) : approxPsiSeq d m ε₀ ρ y n x = (1 / (2 * approxRadius d m ρ y n * ε₀)) *
  truncPsiDir d m (approxRadius d m ρ y n) ρ y x := (rfl)
/-- Every perturbation in `admissibleSet d m ρ ε₀` (`0 < ε₀`) is an `IsAdmissiblePerturbation`. -/
theorem isAdmissiblePerturbation_of_mem_admissibleSet (hε₀ : 0 < ε₀) (hψ : ψ ∈ admissibleSet d m ρ
    ε₀) : IsAdmissiblePerturbation d ρ ε₀ ψ := by
  obtain ⟨⟨hint, hcompl, hmean, _, hfm⟩, hlow⟩ := hψ
  refine ⟨hε₀, hint, fun hae ↦ hfm ?_, by rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero
    hcompl], hlow, fun x hx ↦ (hcompl x hx).ge⟩
  have h0 : (fun x : UnitSphere d ↦ ψ x • x.1) =ᵐ[sphereMeasure d] 0 :=
    hae.mono fun x hx ↦ by change ψ x = 0 at hx; simp [hx]
  rw [firstMoment_def, integral_congr_ae h0, Pi.zero_def, integral_zero]
/-- Two-sided pointwise bound `|approxPsiSeq d m ε₀ ρ y n x| ≤ (1 / ε₀) * ρ x` for `0 < ε₀`. -/
theorem abs_approxPsiSeq_le (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hε₀ : 0 < ε₀) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
    UnitSphere d) (n : ℕ) (x : UnitSphere d) : |approxPsiSeq d m ε₀ ρ y n x| ≤ (1 / ε₀) * ρ x := by
  have hRn := (approxRadius_spec hd hm hκ hρ hcm y n).1
  have hc_pos : 0 < 1 / (2 * approxRadius d m ρ y n * ε₀) := by positivity
  rw [approxPsiSeq_def, abs_mul, abs_of_pos hc_pos]
  exact (mul_le_mul_of_nonneg_left (abs_truncPsiDir_le_two_mul_rho hRn hρ y x) hc_pos.le).trans_eq
    (by field_simp [hRn.ne', hε₀.ne'])
/-- For every `n : ℕ`, `approxPsiSeq d m ε₀ ρ y n ∈ admissibleSet d m ρ ε₀` (`0 < ε₀`). -/
theorem approxPsiSeq_mem_admissibleSet (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hε₀ : 0 < ε₀) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
    UnitSphere d) (n : ℕ) : approxPsiSeq d m ε₀ ρ y n ∈ admissibleSet d m ρ ε₀ := by
  obtain ⟨hRn, hfm_ne⟩ := approxRadius_spec hd hm hκ hρ hcm y n
  exact ⟨smul_mem_tildeAdmissibleSet ⟨integrable_truncPsiDir m hRn.le hρ.continuous hρ.isProbDensity
    y, truncPsiDir_eq_zero_of_notMem_tsupport m _ ρ y, integral_tsupport_truncPsiDir hRn hρ y,
    integrableOn_weighted_quad_truncPsiDir hd hm hκ hRn hρ hcm y, hfm_ne⟩ (by positivity),
    fun x _ ↦ neg_le_of_abs_le (abs_approxPsiSeq_le hd hm hκ hε₀ hρ hcm y n x)⟩
/-- Every term `approxPsiSeq d m ε₀ ρ y n` satisfies `IsFiniteEnergyPerturbation d m ρ ε₀`. -/
theorem isFiniteEnergyPerturbation_approxPsiSeq (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hε₀ : 0 <
  ε₀) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1)
  (y : UnitSphere d) (n : ℕ) : IsFiniteEnergyPerturbation d m ρ ε₀ (approxPsiSeq d m ε₀ ρ y n) :=
  (isAdmissiblePerturbation_of_mem_admissibleSet hε₀ (approxPsiSeq_mem_admissibleSet hd hm hκ hε₀ hρ
    hcm y n)).isFiniteEnergyPerturbation_of_le_mul_self (by linarith) (hρ.isFiniteEnergyDensity
    (by linarith)) ⟨1 / ε₀, fun x ↦ (le_abs_self _).trans (abs_approxPsiSeq_le hd hm hκ hε₀ hρ hcm y
    n x)⟩
/-- Convergence `calF d m ρ (approxPsiSeq d m ε₀ ρ y n) → calF d m ρ (psiDir d m ρ y)`. -/
theorem tendsto_calF_approxPsiSeq (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hε₀ : 0 < ε₀) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y :
    UnitSphere d) : Tendsto (fun n : ℕ ↦ calF d m ρ (approxPsiSeq d m ε₀ ρ y n)) atTop (𝓝 (calF d m
    ρ (psiDir d m ρ y))) :=
  ((tendsto_calF_truncPsiDir hd hm hκ hρ hcm y).comp (tendsto_atTop_add_const_left atTop _
    tendsto_natCast_atTop_atTop)).congr fun n ↦ by
    have hRn := (approxRadius_spec hd hm hκ hρ hcm y n).1
    exact (calF_smul d m ρ _ (by positivity)).symm
/-- Admissible finite-energy approximation for an arbitrary direction `y : UnitSphere d`. -/
theorem lemma_approx_admissibleSet_of_any_dir (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hε₀ : 0 < ε₀)
  (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (y
  : UnitSphere d) : ∃ ψ_seq : ℕ → UnitSphere d → ℝ, (∀ n, ψ_seq n ∈ admissibleSet d m ρ ε₀) ∧ (∀ n
  x, |ψ_seq n x| ≤ (1 / ε₀) * ρ x) ∧ (∀ n, IsFiniteEnergyPerturbation d m ρ ε₀ (ψ_seq n)) ∧ Tendsto
  (fun n ↦ calF d m ρ (ψ_seq n)) atTop (𝓝 (calF d m ρ (psiDir d m ρ y))) := ⟨approxPsiSeq d m ε₀ ρ
  y, approxPsiSeq_mem_admissibleSet hd hm hκ hε₀ hρ hcm y, abs_approxPsiSeq_le hd hm hκ hε₀ hρ hcm
  y, isFiniteEnergyPerturbation_approxPsiSeq hd hm hκ hε₀ hρ hcm y, tendsto_calF_approxPsiSeq hd hm
  hκ hε₀ hρ hcm y⟩
/-- Admissible approximation of `calF d m ρ (psiDir d m ρ y)` for `y` parallel or `⊥` to `x₀`. -/
theorem lemma_approx_admissibleSet (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hε₀ : 0 < ε₀) {y :
    UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass
    d ρ‖ • x₀.1) (hy : y = x₀ ∨ y = -x₀ ∨ ⟪x₀.1, y.1⟫ = 0) : ∃ ψ_seq : ℕ → UnitSphere d → ℝ, (∀ n,
    ψ_seq n ∈ admissibleSet d m ρ ε₀) ∧ Tendsto (fun n ↦ calF d m ρ (ψ_seq n)) atTop (𝓝 (calF d m ρ
    (psiDir d m ρ y))) := by
  have hy' : (∃ c : ℝ, y.1 = c • x₀.1) ∨ ⟪x₀.1, y.1⟫ = 0 := by
    rcases hy with rfl | rfl | horth
    exacts [Or.inl ⟨1, (one_smul ℝ _).symm⟩, Or.inl ⟨-1, by rw [coe_neg_sphere, neg_one_smul]⟩,
      Or.inr horth]
  have hfm : firstMoment d (tildePsiDir d m ρ y) ≠ 0 := by
    rw [funext (tildePsiDir_eq_psiDirDenom_mul_psiDir hd hm hκ hρ hcm y), firstMoment_smul]
    exact smul_ne_zero (psiDirDenom_pos hd hm hκ hρ hcm y).ne' fun h0 ↦ by
      simpa [h0] using (lemma_psiDir_mem_unitMomentCriticalSet hd hm hκ hρ hcm hy').2
  have ht : Tendsto (fun R : ℝ ↦ calF d m ρ (truncPsiDir d m R ρ y)) atTop
      (𝓝 (calF d m ρ (psiDir d m ρ y))) := by
    rw [← calF_tildePsiDir_eq_calF_psiDir hd hm hκ hρ hcm y, calF_def]
    exact (tendsto_weighted_quad_truncPsiDir hd hm hκ hρ hcm y).div
      (((tendsto_firstMoment_truncPsiDir hd hm hκ hρ hcm y).norm).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfm))
  exact ⟨approxPsiSeq d m ε₀ ρ y, approxPsiSeq_mem_admissibleSet hd hm hκ hε₀ hρ hcm y,
    (ht.comp (tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop)).congr fun n ↦ by
      have hRn := (approxRadius_spec hd hm hκ hρ hcm y n).1
      exact (calF_smul d m ρ _ (by positivity)).symm⟩
/-- Infimum of `calF d m ρ` over `admissibleSet d m ρ ε₀` (`0 < ε₀`) for `x₁ ⊥ x₀`. -/
theorem csInf_calF_admissibleSet_eq_min (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hε₀ : 0 < ε₀) (hρ :
    IsCanonicalEquilibrium d m κ ρ lam) (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1) (horth
    : ⟪x₀.1, x₁.1⟫ = 0) : sInf (calF d m ρ '' admissibleSet d m ρ ε₀) = min (calF d m ρ (psiDir d m
    ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) := by
  let S := calF d m ρ '' admissibleSet d m ρ ε₀
  let M := min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))
  let y := if calF d m ρ (psiDir d m ρ x₀) ≤ calF d m ρ (psiDir d m ρ x₁) then x₀ else x₁
  have hlb : ∀ v ∈ S, M ≤ v := fun _ ⟨_, hψ, h⟩ ↦ h ▸
    min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet hd hm hκ hρ hcm horth hψ.1
  have hyM : calF d m ρ (psiDir d m ρ y) = M := by
    dsimp [y, M]; split_ifs with h
    exacts [(min_eq_left h).symm, (min_eq_right (not_le.mp h).le).symm]
  exact le_antisymm (show sInf S ≤ M from hyM ▸ ge_of_tendsto' (tendsto_calF_approxPsiSeq hd hm hκ
    hε₀ hρ hcm y) fun n ↦ csInf_le ⟨M, hlb⟩ ⟨_, approxPsiSeq_mem_admissibleSet hd hm hκ hε₀ hρ hcm y
    n, rfl⟩) (le_csInf ⟨_, ⟨_, approxPsiSeq_mem_admissibleSet hd hm hκ hε₀ hρ hcm x₀ 0, rfl⟩⟩ hlb)

/-! ### 3. Full-Support Scaling and Strict-Cap Attainment Analysis -/

private theorem centerOfMass_eq_of_max_profile (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s)
    (hη : η < 1) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hρ_eq : ∀ x : UnitSphere d, ρ x = (((m -
    1) * κ * s / m) * max 0 (⟪x₀.1, x.1⟫ - η)) ^ (1 / (m - 1))) : centerOfMass d ρ = ‖centerOfMass d
    ρ‖ • x₀.1 := by
  let g : ℝ → ℝ := fun z ↦ (((m - 1) * κ * s / m) * max 0 (z - η)) ^ (1 / (m - 1))
  have hfun : ρ = fun x : UnitSphere d ↦ g ⟪x₀.1, x.1⟫ := funext hρ_eq
  let c : ℝ := ∫ x, g ⟪x₀.1, x.1⟫ * ⟪x₀.1, x.1⟫ ∂sphereMeasure d
  have hcm : centerOfMass d ρ = c • x₀.1 := by
    rw [centerOfMass_def, hfun, firstMoment_zonal x₀ (hfun ▸ hρ.isProbDensity.integrable)]
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hf1 : 0 < (m - 1) * κ * s / m :=
    div_pos (mul_pos (mul_pos hm1 hκ) hs) (by linarith)
  have hlt : ρ (-x₀) < ρ x₀ := by
    rw [hρ_eq (-x₀), hρ_eq x₀, coe_neg_sphere, inner_neg_right, inner_self_unitSphere]
    exact Real.rpow_lt_rpow (mul_nonneg hf1.le (le_max_left 0 _)) (mul_lt_mul_of_pos_left
      (by rw [max_eq_right (by linarith : 0 ≤ 1 - η)]; exact max_lt (by linarith) (by linarith))
      hf1) (one_div_pos.mpr hm1)
  have hc_nn : 0 ≤ c := by
    by_contra hneg; push Not at hneg
    have hprof := ((isCanonicalEquilibrium_iff_eq_profile (by omega) hm κ).mp hρ).2
    have hfac : 0 ≤ (m - 1) / m := div_nonneg hm1.le (by linarith)
    have hin : lam + κ * ⟪centerOfMass d ρ, x₀.1⟫ ≤ lam + κ * ⟪centerOfMass d ρ, (-x₀).1⟫ := by
      rw [hcm, coe_neg_sphere, inner_neg_right, real_inner_smul_left, inner_self_unitSphere]
      nlinarith
    refine hlt.not_ge ?_; rw [hprof x₀, hprof (-x₀)]; exact Real.rpow_le_rpow
      (mul_nonneg hfac (le_max_left 0 _)) (mul_le_mul_of_nonneg_left (max_le_max_left 0 hin) hfac)
      (one_div_pos.mpr hm1).le
  rw [hcm, norm_smul, Real.norm_of_nonneg hc_nn, norm_coe_unitSphere, mul_one]
private theorem centerOfMass_eq_of_strictSupport (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s)
  (hφ : φ ∈ Ioo 0 Real.pi) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hρ_eq : ρ =
  strictSupportProfile d m κ s φ x₀) : centerOfMass d ρ = ‖centerOfMass d ρ‖ • x₀.1 :=
  centerOfMass_eq_of_max_profile hd hm hκ hs
    (Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1) hρ
    fun x ↦ by rw [hρ_eq, strictSupportProfile_eq_max hm κ s ⟨hφ.1.le, hφ.2.le⟩]
private theorem strictSupportProfile_pos_of_cos_lt (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈
    Icc 0 Real.pi) {x : UnitSphere d} (hx : Real.cos φ < ⟪x₀.1, x.1⟫) : 0 < strictSupportProfile d m
    κ s φ x₀ x := by
  rw [strictSupportProfile_eq_max hm κ s hφ]; exact Real.rpow_pos_of_pos (mul_pos
    (div_pos (mul_pos (mul_pos (sub_pos.mpr hm) hκ) hs) (by linarith))
    (lt_max_of_lt_right (sub_pos.mpr hx))) _

/-- Scaling attainment in `admissibleSet` for canonical `fullSupportProfile` with `η < -1`. -/
theorem exists_smul_psiDir_mem_admissibleSet_of_fullSupport (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η < -1) (hε₀ : 0 < ε₀) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hρ_eq : ρ =
    fullSupportProfile d m κ s η x₀) (y : UnitSphere d) : ∃ α > 0, (fun x ↦ α * psiDir d m ρ y x) ∈
    admissibleSet d m ρ ε₀ ∧ calF d m ρ (fun x ↦ α * psiDir d m ρ y x) = calF d m ρ (psiDir d m ρ y)
    := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hfac : 0 < (m - 1) * κ * s / m :=
    div_pos (mul_pos (mul_pos hm1 hκ) hs) (by linarith)
  have hcm := centerOfMass_eq_of_max_profile (η := η) (x₀ := x₀) hd hm hκ hs (by linarith) hρ
    fun x ↦ by rw [hρ_eq, fullSupportProfile_eq_inner,
      max_eq_right (by linarith [(inner_unitSphere_mem_Icc x₀ x).1])]
  let ρ_min : ℝ := (((m - 1) * κ * s / m) * (-1 - η)) ^ (1 / (m - 1))
  have hρ_min_pos : 0 < ρ_min := Real.rpow_pos_of_pos (mul_pos hfac (by linarith)) _
  have hρ_ge : ∀ x : UnitSphere d, ρ_min ≤ ρ x := fun x ↦ by
    rw [hρ_eq, fullSupportProfile_eq_inner]; exact Real.rpow_le_rpow (mul_nonneg hfac.le
      (by linarith)) (mul_le_mul_of_nonneg_left (by linarith [(inner_unitSphere_mem_Icc x₀ x).1])
      hfac.le) (one_div_pos.mpr hm1).le
  have hcont_psi : Continuous (psiDir d m ρ y) :=
    (show psiDir d m ρ y = fun x : UnitSphere d ↦ (ρ x ^ (2 - m) *
        ⟪y.1, x.1 - invPowCenter d m ρ⟫) / psiDirDenom d m ρ y.1 by
      ext x; rw [psiDir_def]; simp [hρ_min_pos.trans_le (hρ_ge x)]) ▸
    (((hρ.continuous.rpow_const fun x ↦ Or.inl (hρ_min_pos.trans_le (hρ_ge x)).ne').mul
      (continuous_inner_sub_vec y.1 (invPowCenter d m ρ))).div_const _)
  have : Nonempty (UnitSphere d) := ⟨northPole d⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_psi.continuousOn
  have hM1_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let α : ℝ := (ρ_min / ε₀) / max M 1; have hα_pos : 0 < α := div_pos (div_pos hρ_min_pos hε₀)
    hM1_pos
  refine ⟨α, hα_pos, ⟨smul_mem_tildeAdmissibleSet (psiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm y)
    hα_pos.ne', fun x _ ↦ neg_le_of_abs_le ?_⟩, calF_smul d m ρ _ hα_pos.ne'⟩
  rw [abs_mul, abs_of_pos hα_pos]; exact ((mul_le_mul_of_nonneg_left ((hM x (mem_univ x)).trans
    (le_max_left M 1)) hα_pos.le).trans_eq (by dsimp only [α]; field_simp [hM1_pos.ne',
      hε₀.ne'])).trans (mul_le_mul_of_nonneg_left (hρ_ge x) (one_div_pos.mpr hε₀).le)
/-- Strict cap-boundary inequality `Real.cos φ < momentB d m x₀ ρ / momentA d m ρ`. -/
theorem cos_lt_momentB_div_momentA_of_strictSupport (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hs : 0 <
    s) (hφ : φ ∈ Ioo 0 Real.pi) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hρ_eq : ρ =
    strictSupportProfile d m κ s φ x₀) : Real.cos φ < momentB d m x₀ ρ / momentA d m ρ := by
  have hcm := centerOfMass_eq_of_strictSupport hd hm hκ hs hφ hρ hρ_eq; have hint :=
    integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hφ_Icc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le, hφ.2.le⟩; have hts : tsupport ρ = closedCap x₀ φ :=
    hρ_eq ▸ tsupport_strictSupportProfile (by omega) hm hκ hs ⟨hφ.1, hφ.2.le⟩ x₀
  have hB_eq : momentB d m x₀ ρ = ∫ x, invPowWeight d m ρ x * ⟪x₀.1, x.1⟫ ∂sphereMeasure d := by
    rw [momentB_def, ← integral_indicator (isClosed_tsupport ρ).measurableSet]; exact
      integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ tsupport ρ <;>
        simp [invPowWeight_def, hx])
  rw [lt_div_iff₀ (momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm), ← sub_pos, hB_eq,
    ← integral_invPowWeight_eq_momentA, ← integral_const_mul,
    ← integral_sub (integrable_mul_cont hint (continuous_inner_vec x₀.1)) (hint.const_mul _),
    show (fun x ↦ invPowWeight d m ρ x * ⟪x₀.1, x.1⟫ - Real.cos φ * invPowWeight d m ρ x) =
      fun x ↦ invPowWeight d m ρ x * (⟪x₀.1, x.1⟫ - Real.cos φ) from funext fun _ ↦ by ring]
  have hnn : ∀ x, 0 ≤ invPowWeight d m ρ x * (⟪x₀.1, x.1⟫ - Real.cos φ) := fun x ↦ by
    by_cases hx : x ∈ tsupport ρ
    · rw [invPowWeight_def, indicator_of_mem hx]; exact mul_nonneg (Real.rpow_nonneg
        (hρ.isProbDensity.nonneg x) _) (sub_nonneg.mpr ((mem_closedCap_iff_cos_le hφ_Icc).mp
          (hts ▸ hx)))
    · simp [invPowWeight_def, hx]
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) (integrable_mul_cont hint
    ((continuous_inner_vec x₀.1).sub continuous_const))]
  refine lt_of_lt_of_le (sphereMeasure_gt_inner_pos x₀ (Real.cos_zero ▸ Real.strictAntiOn_cos
    ⟨le_rfl, Real.pi_pos.le⟩ hφ_Icc hφ.1)) (measure_mono fun x (hx : Real.cos φ < _) ↦ ?_)
  rw [Function.mem_support, invPowWeight_def, indicator_of_mem (hts.symm ▸
    (mem_closedCap_iff_cos_le hφ_Icc).mpr hx.le)]
  exact mul_ne_zero (Real.rpow_pos_of_pos (hρ_eq ▸ strictSupportProfile_pos_of_cos_lt hm hκ hs
    hφ_Icc hx) _).ne' (sub_pos.mpr hx).ne'
/-- Antipodal axial attainment `α • psiDir d m ρ (-x₀) ∈ admissibleSet` on strict caps. -/
theorem exists_smul_psiDir_neg_axis_mem_admissibleSet (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hs : 0
    < s) (hφ : φ ∈ Ioo 0 Real.pi) (hε₀ : 0 < ε₀) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hρ_eq :
    ρ = strictSupportProfile d m κ s φ x₀) : ∃ α > 0, (fun x ↦ α * psiDir d m ρ (-x₀) x) ∈
    admissibleSet d m ρ ε₀ ∧ calF d m ρ (fun x ↦ α * psiDir d m ρ (-x₀) x) = calF d m ρ (psiDir d m
    ρ x₀) := by
  have hcm := centerOfMass_eq_of_strictSupport hd hm hκ hs hφ hρ hρ_eq; have hc_gt :=
    cos_lt_momentB_div_momentA_of_strictSupport hd hm hκ hs hφ hρ hρ_eq; have hc_eq :=
    invPowCenter_of_canonicalEquilibrium hd hm hκ hρ hcm; have hD := psiDirDenom_pos hd hm hκ hρ hcm
    (-x₀); have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hφ_Icc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le,
    hφ.2.le⟩; have hfac : 0 < (m - 1) * κ * s / m := div_pos (mul_pos (mul_pos hm1 hκ) hs)
    (by linarith)
  let c_inv : ℝ := momentB d m x₀ ρ / momentA d m ρ
  let ρ_low : ℝ := (((m - 1) * κ * s / m) * (c_inv - Real.cos φ)) ^ (1 / (m - 1))
  have hρ_low_pos : 0 < ρ_low := Real.rpow_pos_of_pos (mul_pos hfac (sub_pos.mpr hc_gt)) _
  have hr_low_pos : 0 < ρ_low ^ (1 - m) := Real.rpow_pos_of_pos hρ_low_pos _
  let α : ℝ := psiDirDenom d m ρ (-x₀).1 / (2 * ε₀ * ρ_low ^ (1 - m))
  have hα_pos : 0 < α := div_pos hD (by positivity)
  refine ⟨α, hα_pos, ⟨smul_mem_tildeAdmissibleSet (psiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm
    (-x₀)) hα_pos.ne', fun x _ ↦ ?_⟩, by rw [calF_smul d m ρ _ hα_pos.ne', psiDir_neg,
      show (-psiDir d m ρ x₀ : UnitSphere d → ℝ) = fun x ↦ (-1 : ℝ) * psiDir d m ρ x₀ x by
        ext x; simp, calF_smul d m ρ _ (by norm_num)]⟩
  dsimp only; rw [psiDir_def]; split_ifs with hpos
  · rw [show ⟪(-x₀).1, x.1 - invPowCenter d m ρ⟫ = c_inv - ⟪x₀.1, x.1⟫ by
      rw [coe_neg_sphere, hc_eq, inner_neg_left, inner_sub_right, real_inner_smul_right,
        inner_self_unitSphere, mul_one]; dsimp only [c_inv]; ring,
      show α * ((ρ x ^ (2 - m) * (c_inv - ⟪x₀.1, x.1⟫)) / psiDirDenom d m ρ (-x₀).1) =
        -(ρ x ^ (2 - m) * (⟪x₀.1, x.1⟫ - c_inv)) / (2 * ε₀ * ρ_low ^ (1 - m)) by
      dsimp only [α]; field_simp [hD.ne', hε₀.ne', hr_low_pos.ne']; ring,
      neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    refine (?_ : ρ x ^ (2 - m) * (⟪x₀.1, x.1⟫ - c_inv) ≤ 2 * ρ_low ^ (1 - m) * ρ x).trans_eq
      (by field_simp [hε₀.ne'])
    rcases le_or_gt ⟪x₀.1, x.1⟫ c_inv with hle | hgt
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hpos.le _)
        (sub_nonpos.mpr hle)).trans (by positivity)
    · have hρ_ge : ρ_low ≤ ρ x := by
        rw [hρ_eq, strictSupportProfile_eq_max hm κ s hφ_Icc]
        exact Real.rpow_le_rpow (mul_nonneg hfac.le (sub_nonneg.mpr hc_gt.le))
          (mul_le_mul_of_nonneg_left ((sub_le_sub_right hgt.le _).trans (le_max_right 0 _))
          hfac.le) (one_div_pos.mpr hm1).le
      have hrpow_le := Real.rpow_le_rpow_of_nonpos hρ_low_pos hρ_ge (by linarith : 1 - m ≤ 0)
      have hdiff_le : ⟪x₀.1, x.1⟫ - c_inv ≤ 2 := by
        linarith [(inner_unitSphere_mem_Icc x₀ x).2, Real.neg_one_le_cos φ, hc_gt]
      rw [← mul_rpow_one_sub_eq_rpow_two_sub hpos m, show (ρ x * ρ x ^ (1 - m)) *
        (⟪x₀.1, x.1⟫ - c_inv) = ρ x * ((⟪x₀.1, x.1⟫ - c_inv) * ρ x ^ (1 - m)) by ring,
        mul_comm (2 * ρ_low ^ (1 - m))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hdiff_le hrpow_le (Real.rpow_nonneg hpos.le _)
        two_pos.le) hpos.le
  · rw [mul_zero]
    exact neg_nonpos.mpr (mul_nonneg (one_div_nonneg.mpr hε₀.le) (hρ.isProbDensity.nonneg x))
/-- Boundary sign obstruction: any `admissibleSet` minimizer on a strict cap has `a < 0`. -/
theorem neg_coeff_of_mem_admissibleSet_calF_eq_min (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hs : 0 <
    s) (hφ : φ ∈ Ioo 0 Real.pi) (hε₀ : 0 < ε₀) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hρ_eq : ρ
    = strictSupportProfile d m κ s φ x₀) (horth : ⟪x₀.1, x₁.1⟫ = 0) (hψ : ψ ∈ admissibleSet d m ρ
    ε₀) (hmin : calF d m ρ ψ = min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))) :
    calF d m ρ (psiDir d m ρ x₀) * ⟪x₀.1, firstMoment d ψ⟫ < 0 := by
  have hcm := centerOfMass_eq_of_strictSupport hd hm hκ hs hφ hρ hρ_eq; have hc_gt :=
    cos_lt_momentB_div_momentA_of_strictSupport hd hm hκ hs hφ hρ hρ_eq; have hc_eq :=
    invPowCenter_of_canonicalEquilibrium hd hm hκ hρ hcm; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hφ_Icc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le, hφ.2.le⟩; have hts : tsupport ρ = closedCap x₀ φ :=
    hρ_eq ▸ tsupport_strictSupportProfile (by omega) hm hκ hs ⟨hφ.1, hφ.2.le⟩ x₀
  obtain ⟨hae_eq, horth_w, hne_pair, _, _⟩ := eq_of_calF_eq_min hd hm hκ hρ hcm horth hψ.1 hmin
  let a : ℝ := calF d m ρ (psiDir d m ρ x₀) * ⟪x₀.1, firstMoment d ψ⟫
  let w_perp : AmbientSpace d := calF d m ρ (psiDir d m ρ x₁) • (firstMoment d ψ - ⟪x₀.1,
    firstMoment d ψ⟫ • x₀.1)
  change a < 0; by_contra hge; push Not at hge
  obtain ⟨u, hu_orth, hu_w⟩ : ∃ u : UnitSphere d, ⟪x₀.1, u.1⟫ = 0 ∧ ⟪w_perp, u.1⟫ = -‖w_perp‖ := by
    rcases eq_or_ne w_perp 0 with hw0 | hw_ne
    · exact ⟨x₁, horth, by simp [hw0]⟩
    · have hnw : 0 < ‖w_perp‖ := norm_pos_iff.mpr hw_ne
      exact ⟨⟨-(‖w_perp‖⁻¹ • w_perp), by rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul,
        norm_inv, Real.norm_of_nonneg hnw.le, inv_mul_cancel₀ hnw.ne']⟩,
        by change ⟪x₀.1, -(‖w_perp‖⁻¹ • w_perp)⟫ = 0; simp [inner_neg_right, real_inner_smul_right,
          w_perp, horth_w],
        by change ⟪w_perp, -(‖w_perp‖⁻¹ • w_perp)⟫ = -‖w_perp‖; rw [inner_neg_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnw.ne']⟩
  let γ : ℝ → UnitSphere d := fun θ ↦ ⟨Real.cos θ • x₀.1 + Real.sin θ • u.1, by
    rw [mem_sphere_zero_iff_norm]; refine (sq_eq_one_iff.mp ?_).resolve_right
      (by linarith [norm_nonneg (Real.cos θ • x₀.1 + Real.sin θ • u.1)])
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_coe_unitSphere, norm_coe_unitSphere, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hu_orth, mul_zero, mul_zero, mul_zero, add_zero,
      Real.cos_sq_add_sin_sq]⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk ((Real.continuous_cos.smul
    continuous_const).add (Real.continuous_sin.smul continuous_const)) _
  let L : UnitSphere d → ℝ := fun x ↦ a * ⟪x₀.1, x.1 - invPowCenter d m ρ⟫ + ⟪w_perp, x.1⟫
  have hL_cont : Continuous L := (continuous_const.mul (continuous_inner_sub_vec x₀.1 (invPowCenter
    d m ρ))).add (continuous_inner_vec w_perp)
  have hcos_φ : ⟪x₀.1, (γ φ).1⟫ = Real.cos φ := by
    simp [γ, inner_add_right, real_inner_smul_right, hu_orth]
  have hL_φ : L (γ φ) < 0 := by
    have hwx₀ : ⟪w_perp, x₀.1⟫ = 0 := by rwa [real_inner_comm]
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    dsimp only [L]; rw [inner_sub_right, hcos_φ, hc_eq, real_inner_smul_right,
      inner_self_unitSphere, mul_one, show ⟪w_perp, (γ φ).1⟫ = -Real.sin φ * ‖w_perp‖ by
        simp only [γ, inner_add_right, real_inner_smul_right, hwx₀, hu_w]; ring]
    rcases eq_or_lt_of_le hge with ha0 | ha_pos
    exacts [by rw [← ha0, zero_mul, zero_add]; nlinarith [mul_pos hsin_pos (norm_pos_iff.mpr
      fun hw0 ↦ hne_pair (Prod.ext ha0.symm hw0))],
      by nlinarith [mul_pos ha_pos (sub_pos.mpr hc_gt), mul_nonneg hsin_pos.le (norm_nonneg
        w_perp)]]
  let δ : ℝ := -(L (γ φ)) / 2; have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let U : Set (UnitSphere d) := {x | L x < -δ} ∩ {x | ρ x ^ (m - 1) < δ * ε₀ / 2}
  have hU_open : IsOpen U := (isOpen_lt hL_cont continuous_const).inter (isOpen_lt
    (hρ.continuous.rpow_const fun _ ↦ Or.inr hm1.le) continuous_const)
  have hγφ_mem : γ φ ∈ U := ⟨by change L (γ φ) < -δ; dsimp only [δ]; linarith, by
    change ρ (γ φ) ^ (m - 1) < δ * ε₀ / 2
    rw [hρ_eq, strictSupportProfile_eq_max hm κ s hφ_Icc, hcos_φ, sub_self, max_self, mul_zero,
      Real.zero_rpow (one_div_pos.mpr hm1).ne', Real.zero_rpow hm1.ne']; positivity⟩
  let V : Set (UnitSphere d) := U ∩ {x | Real.cos φ < ⟪x₀.1, x.1⟫}; have hV_ne : V.Nonempty := by
    have : (𝓝[<] φ).NeBot := nhdsLT_neBot φ; have hev1 : ∀ᶠ θ in 𝓝[<] φ, γ θ ∈ U :=
      ((hγ_cont.tendsto φ).mono_left nhdsWithin_le_nhds).eventually (hU_open.mem_nhds hγφ_mem)
    have hev2 : ∀ᶠ θ in 𝓝[<] φ, Real.cos φ < ⟪x₀.1, (γ θ).1⟫ := by
      filter_upwards [Ioo_mem_nhdsLT hφ.1] with θ hθ
      simp only [γ, inner_add_right, real_inner_smul_right, inner_self_unitSphere, hu_orth, mul_one,
        mul_zero, add_zero]
      exact Real.strictAntiOn_cos ⟨hθ.1.le, (hθ.2.trans hφ.2).le⟩ hφ_Icc hθ.2
    obtain ⟨θ, hθ⟩ := (hev1.and hev2).exists; exact ⟨γ θ, hθ⟩
  have hV_pos : 0 < sphereMeasure d V := (hU_open.inter (isOpen_lt continuous_const
    (continuous_inner_vec x₀.1))).measure_pos (sphereMeasure d) hV_ne
  obtain ⟨x, ⟨⟨hxL, hxρ⟩, hx_cos⟩, hx_eq⟩ :
      ∃ x ∈ V, x ∈ tsupport ρ → ψ x = ρ x ^ (2 - m) * L x := by
    by_contra! hno; exact hV_pos.ne' (measure_mono_null (fun x hx ↦ by simpa using hno x hx)
      (ae_iff.mp ((ae_restrict_iff' (isClosed_tsupport ρ).measurableSet).mp hae_eq)))
  have hx_ts : x ∈ tsupport ρ := hts.symm ▸ (mem_closedCap_iff_cos_le hφ_Icc).mpr hx_cos.le
  have hx_pos : 0 < ρ x := hρ_eq ▸ strictSupportProfile_pos_of_cos_lt hm hκ hs hφ_Icc hx_cos
  have hr2 := Real.rpow_pos_of_pos hx_pos (2 - m); have hprod : ρ x ^ (m - 1) * ρ x ^ (2 - m) = ρ x
    := by rw [← Real.rpow_add hx_pos, show m - 1 + (2 - m) = 1 by ring, Real.rpow_one]
  have hlow := mul_le_mul_of_nonneg_left (hψ.2 x hx_ts) hε₀.le
  rw [mul_neg, ← mul_assoc, mul_one_div_cancel hε₀.ne', one_mul, hx_eq hx_ts] at hlow
  nlinarith [mul_lt_mul_of_pos_right hxρ hr2, mul_lt_mul_of_pos_left hxL hr2, mul_pos hδ_pos hr2]
/-- Strict non-attainment on strict caps when `calF d m ρ (psiDir d m ρ x₁) < calF ... x₀`. -/
theorem calF_gt_of_mem_admissibleSet_of_ortho_lt_axis (hd : 2 ≤ d) (hm : 1 < m) (hκ : 0 < κ) (hs : 0
    < s) (hφ : φ ∈ Ioo 0 Real.pi) (hε₀ : 0 < ε₀) (hρ : IsCanonicalEquilibrium d m κ ρ lam) (hρ_eq :
    ρ = strictSupportProfile d m κ s φ x₀) (horth : ⟪x₀.1, x₁.1⟫ = 0) (hlt : calF d m ρ (psiDir d m
    ρ x₁) < calF d m ρ (psiDir d m ρ x₀)) (hψ : ψ ∈ admissibleSet d m ρ ε₀) : calF d m ρ (psiDir d m
    ρ x₁) < calF d m ρ ψ := by
  have hcm := centerOfMass_eq_of_strictSupport hd hm hκ hs hφ hρ hρ_eq
  refine lt_of_le_of_ne (by simpa [min_eq_right hlt.le] using
    min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet hd hm hκ hρ hcm horth hψ.1) fun heq ↦ ?_
  have hmin : calF d m ρ ψ = min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) := by
    rw [min_eq_right hlt.le, heq]
  linarith [((eq_of_calF_eq_min hd hm hκ hρ hcm horth hψ.1 hmin).2.2.2.1 hlt).1,
    neg_coeff_of_mem_admissibleSet_calF_eq_min hd hm hκ hs hφ hε₀ hρ hρ_eq horth hψ hmin]

end Papers.arxiv_2608_26415
