module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.HamiltonianSplittingApprox
public import Papers.arxiv_2608_19688.LagrangeDAlembertFlow
public import Papers.arxiv_2608_19688.NeuralDensity
public import Papers.arxiv_2608_19688.OneStepErrorBounds
public import Papers.arxiv_2608_19688.ParametricLieTrotterSplitting

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Parametric Symplectic Hamiltonian Flows and LDE Splitting Approximation

Parameter-augmented autonomous symplectic Hamiltonian vector fields `paramSympVecField`, linear
symplectic operator `paramSympJCLM`, Euler identity `augRidgeHamStep_eq_euler` for augmented ridge
Hamiltonian steps, parameter preservation `odeTimeFlow_prod_zero_snd`, uniform-in-`t₀` smooth
cutoff localization `exists_cutoff_paramHamFlow_euler_sub_le`, and compact-set $C^r(K)$
approximation of regular parametric autonomous Hamiltonian flows by finite compositions of
parametric conservative LDE blocks `exists_paramLdeMapSet_chainComp_hamFlow_sub_lt`.

## Main declarations

- **Parametric symplectic Hamiltonian vector field**: `paramSympVecField`, `paramSympVecField_def`,
  `paramSympVecField_fst`, `paramSympVecField_snd`, `paramSympJCLM`, `paramSympJCLM_def`,
  `paramSympJCLM_fst`, `paramSympJCLM_snd`, `norm_paramSympJCLM_le_one`,
  `paramSympVecField_eq_paramSympJCLM_fderiv`, `contDiffOn_paramSympVecField`,
  `contDiff_paramSympVecField`, `crNormOn_paramSympVecField_le`, `paramSympVecField_sub`,
  `paramSympVecField_sum`.
- **Augmented ridge Euler identity and parameter invariance**: `augRidgeHamStep_eq_euler`,
  `odeTimeFlow_prod_zero_snd`.
- **Uniform-in-`t₀` cutoff flow and LDE splitting**: `exists_cutoff_paramHamFlow_euler_sub_le`,
  `exists_paramLdeMapSet_chainComp_hamFlow_sub_lt`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Section 4.3: parametric autonomous
  Hamiltonian cutoff localization (`exists_cutoff_paramHamFlow_euler_sub_le`) and LDE block
  approximation on `T^*Q × I` (`exists_paramLdeMapSet_chainComp_hamFlow_sub_lt`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

/-! ### 1. Parametric Symplectic Vector Field, Ridge Euler Identity, and Parameter Invariance -/

section ParamSympVecField

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

/-- Parameter-augmented autonomous symplectic Hamiltonian vector field
`(X_{Φ(·, μ)}(z), 0)` on `PhaseSpace n × ConfigSpace l`. -/
@[expose] def paramSympVecField {n l : ℕ} (Φ : PhaseSpace n × ConfigSpace l → ℝ)
    (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n × ConfigSpace l :=
  (sympHamVecField (fun w ↦ Φ (w, x.2)) x.1, (0 : ConfigSpace l))

theorem paramSympVecField_def {n l : ℕ} (Φ : PhaseSpace n × ConfigSpace l → ℝ)
    (x : PhaseSpace n × ConfigSpace l) :
    paramSympVecField Φ x =
      (sympHamVecField (fun w ↦ Φ (w, x.2)) x.1, (0 : ConfigSpace l)) := rfl

@[simp, grind =] theorem paramSympVecField_fst {n l : ℕ}
    (Φ : PhaseSpace n × ConfigSpace l → ℝ) (x : PhaseSpace n × ConfigSpace l) :
    (paramSympVecField Φ x).1 = sympHamVecField (fun w ↦ Φ (w, x.2)) x.1 := rfl

@[simp, grind =] theorem paramSympVecField_snd {n l : ℕ}
    (Φ : PhaseSpace n × ConfigSpace l → ℝ) (x : PhaseSpace n × ConfigSpace l) :
    (paramSympVecField Φ x).2 = 0 := rfl

/-- Continuous linear operator mapping a covector `L : (PhaseSpace n × ConfigSpace l) →L[ℝ] ℝ`
to `(sympJCLM n (L.comp inl), 0)` in `PhaseSpace n × ConfigSpace l`. -/
noncomputable def paramSympJCLM (n l : ℕ) :
    ((PhaseSpace n × ConfigSpace l) →L[ℝ] ℝ) →L[ℝ] PhaseSpace n × ConfigSpace l :=
  ((sympJCLM n).comp
    ((ContinuousLinearMap.compL ℝ (PhaseSpace n) (PhaseSpace n × ConfigSpace l) ℝ).flip
      (ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)))).prod 0

theorem paramSympJCLM_def (n l : ℕ) :
    paramSympJCLM n l =
      ((sympJCLM n).comp
        ((ContinuousLinearMap.compL ℝ (PhaseSpace n) (PhaseSpace n × ConfigSpace l) ℝ).flip
          (ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)))).prod 0 := by rfl

@[simp, grind =] theorem paramSympJCLM_fst (n l : ℕ)
    (L : (PhaseSpace n × ConfigSpace l) →L[ℝ] ℝ) :
    (paramSympJCLM n l L).1 =
      sympJCLM n (L.comp (ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l))) := by rfl

@[simp, grind =] theorem paramSympJCLM_snd (n l : ℕ)
    (L : (PhaseSpace n × ConfigSpace l) →L[ℝ] ℝ) :
    (paramSympJCLM n l L).2 = 0 := by rfl

private lemma norm_paramSympJCLM_apply_le {n l : ℕ}
    (L : (PhaseSpace n × ConfigSpace l) →L[ℝ] ℝ) :
    ‖paramSympJCLM n l L‖ ≤ ‖L‖ := by
  let inl := ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)
  have hinl : ‖inl‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [inl, Prod.norm_def]
  rw [Prod.norm_def, paramSympJCLM_fst, paramSympJCLM_snd, norm_zero,
    max_eq_left (norm_nonneg _)]
  calc ‖sympJCLM n (L.comp inl)‖
      ≤ ‖sympJCLM n‖ * ‖L.comp inl‖ := (sympJCLM n).le_opNorm _
    _ ≤ 1 * (‖L‖ * ‖inl‖) :=
        mul_le_mul (norm_sympJCLM_le_one n) (L.opNorm_comp_le inl) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖L‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinl (norm_nonneg L)) zero_le_one
    _ = ‖L‖ := by ring

/-- Operator norm bound `‖paramSympJCLM n l‖ ≤ 1`. -/
theorem norm_paramSympJCLM_le_one (n l : ℕ) : ‖paramSympJCLM n l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦
    (norm_paramSympJCLM_apply_le L).trans_eq (one_mul ‖L‖).symm

/-- Representation `paramSympVecField Φ x = paramSympJCLM n l (fderiv ℝ Φ x)` wherever `Φ` is
differentiable. -/
theorem paramSympVecField_eq_paramSympJCLM_fderiv {n l : ℕ}
    {Φ : PhaseSpace n × ConfigSpace l → ℝ} {x : PhaseSpace n × ConfigSpace l}
    (hΦ : DifferentiableAt ℝ Φ x) :
    paramSympVecField Φ x = paramSympJCLM n l (fderiv ℝ Φ x) := by
  have hin : HasFDerivAt (fun w : PhaseSpace n ↦ (w, x.2))
      (ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have hcomp : HasFDerivAt (fun w : PhaseSpace n ↦ Φ (w, x.2))
      ((fderiv ℝ Φ x).comp (ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l))) x.1 :=
    hΦ.hasFDerivAt.comp x.1 hin
  refine Prod.ext ?_ rfl
  rw [paramSympVecField_fst, paramSympJCLM_fst,
    sympHamVecField_eq_sympJCLM_fderiv hcomp.differentiableAt, hcomp.fderiv]

/-- If `Φ` is $C^{r+2}$ on an open set `U`, then `paramSympVecField Φ` is $C^{r+1}$ on `U`. -/
theorem contDiffOn_paramSympVecField {n l r : ℕ} {Φ : PhaseSpace n × ConfigSpace l → ℝ}
    {U : Set (PhaseSpace n × ConfigSpace l)} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) Φ U) :
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (paramSympVecField Φ) U := by
  have heq : Set.EqOn (paramSympVecField Φ)
      (fun x ↦ paramSympJCLM n l (fderiv ℝ Φ x)) U := fun x hx ↦
    paramSympVecField_eq_paramSympJCLM_fderiv
      ((hΦ.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))
  have hclm : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun x ↦ paramSympJCLM n l (fderiv ℝ Φ x)) U := by
    intro x hx
    have hfd : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞) (fderiv ℝ Φ) x :=
      (hΦ.contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_cast)
    exact ((paramSympJCLM n l).contDiff.contDiffAt.comp x hfd).contDiffWithinAt
  exact hclm.congr heq

/-- If `Φ` is globally $C^{r+2}$, then `paramSympVecField Φ` is globally $C^{r+1}$. -/
theorem contDiff_paramSympVecField {n l r : ℕ} {Φ : PhaseSpace n × ConfigSpace l → ℝ}
    (hΦ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) Φ) :
    ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (paramSympVecField Φ) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_paramSympVecField isOpen_univ hΦ.contDiffOn

/-- Compact-set derivative norm bound
`crNormOn (r + 1) K (paramSympVecField Φ) ≤ crNormOn (r + 2) K Φ`. -/
theorem crNormOn_paramSympVecField_le {n l r : ℕ} {Φ : PhaseSpace n × ConfigSpace l → ℝ}
    {K U : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hΦ : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) Φ U) :
    crNormOn (r + 1) K (paramSympVecField Φ) ≤ crNormOn (r + 2) K Φ := by
  have hX : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (paramSympVecField Φ) U :=
    contDiffOn_paramSympVecField hU hΦ
  rw [crNormOn_le_iff hK (fun _ hl ↦ contOn_norm_iteratedFDeriv_open hU hKU hX hl)
    (crNormOn_nonneg (r + 2) K Φ)]
  intro m hm x hx
  have hev : paramSympVecField Φ =ᶠ[𝓝 x] fun y ↦ paramSympJCLM n l (fderiv ℝ Φ y) := by
    filter_upwards [hU.mem_nhds (hKU hx)] with y hy
    exact paramSympVecField_eq_paramSympJCLM_fderiv
      ((hΦ.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy))
  have hm_r1 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((r + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : m + 1 ≤ r + 2)
  have hfd_at : ContDiffAt ℝ (m : ℕ∞) (fderiv ℝ Φ) x :=
    (hΦ.contDiffAt (hU.mem_nhds (hKU hx))).fderiv_right hm_r1
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m]
  change ‖iteratedFDeriv ℝ m ((paramSympJCLM n l) ∘ fderiv ℝ Φ) x‖ ≤ _
  rw [(paramSympJCLM n l).iteratedFDeriv_comp_left hfd_at le_rfl]
  calc ‖(paramSympJCLM n l).compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ Φ) x)‖
      ≤ ‖paramSympJCLM n l‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ Φ) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ (m + 1) Φ x‖ := by
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_mul_of_nonneg_right (norm_paramSympJCLM_le_one n l) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (m + 1) Φ x‖ := one_mul _
    _ ≤ crNormOn (r + 2) K Φ := norm_iteratedFDeriv_le_crNormOn hK hU hKU hΦ (by omega) hx

/-- Difference linearity of `paramSympVecField` at points where `Φ₁` and `Φ₂` are differentiable.
-/
theorem paramSympVecField_sub {n l : ℕ} {Φ₁ Φ₂ : PhaseSpace n × ConfigSpace l → ℝ}
    {x : PhaseSpace n × ConfigSpace l} (h₁ : DifferentiableAt ℝ Φ₁ x)
    (h₂ : DifferentiableAt ℝ Φ₂ x) :
    paramSympVecField (fun y ↦ Φ₁ y - Φ₂ y) x =
      paramSympVecField Φ₁ x - paramSympVecField Φ₂ x := by
  change paramSympVecField (Φ₁ - Φ₂) x = paramSympVecField Φ₁ x - paramSympVecField Φ₂ x
  rw [paramSympVecField_eq_paramSympJCLM_fderiv (h₁.sub h₂),
    paramSympVecField_eq_paramSympJCLM_fderiv h₁,
    paramSympVecField_eq_paramSympJCLM_fderiv h₂, fderiv_sub h₁ h₂, map_sub]

/-- Finite-sum linearity of `paramSympVecField` for differentiable Hamiltonians. -/
theorem paramSympVecField_sum {n l : ℕ} {ι : Type*} (s : Finset ι)
    {Φ : ι → PhaseSpace n × ConfigSpace l → ℝ} {x : PhaseSpace n × ConfigSpace l}
    (hΦ : ∀ i ∈ s, DifferentiableAt ℝ (Φ i) x) :
    paramSympVecField (fun y ↦ ∑ i ∈ s, Φ i y) x = ∑ i ∈ s, paramSympVecField (Φ i) x := by
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, Φ i y) x :=
    DifferentiableAt.fun_sum hΦ
  rw [paramSympVecField_eq_paramSympJCLM_fderiv hsum_diff, fderiv_fun_sum hΦ, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦
    (paramSympVecField_eq_paramSympJCLM_fderiv (hΦ i hi)).symm

/-- **Augmented ridge Euler identity**: for differentiable `ψ`, scaling by `h` turns
`augRidgeHamStep` into an exact explicit Euler step for the parametric ridge vector field. -/
theorem augRidgeHamStep_eq_euler {n l : ℕ} {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (h : ℝ) (a b : ConfigSpace n) (wμ : ConfigSpace l) (d : ℝ)
    (x : PhaseSpace n × ConfigSpace l) :
    augRidgeHamStep (fun u ↦ h * ψ u) a b wμ d x =
      x + h • (sympHamVecField (fun w : PhaseSpace n ↦
        ψ (⟪a, w.1⟫_ℝ + ⟪b, w.2⟫_ℝ + ⟪wμ, x.2⟫_ℝ + d)) x.1, (0 : ConfigSpace l)) := by
  refine Prod.ext ?_ (by simp)
  rw [augRidgeHamStep_fst, Prod.fst_add, Prod.smul_fst,
    ridgeHamStep_eq_euler hψ h a b (⟪wμ, x.2⟫_ℝ + d) x.1]
  exact congrArg (fun f ↦ x.1 + h • sympHamVecField f x.1) (funext fun w ↦ by ring)

/-- Any flow of a product vector field `(V, 0)` preserves the second coordinate `x.2` on `[0, T]`.
-/
theorem odeTimeFlow_prod_zero_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {r : ℕ} {T : ℝ} {V : E × F → E}
    (hg_reg : IsRegularGlobalOde r T (fun p : (E × F) × ℝ ↦ (V p.1, (0 : F))))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : E × F) :
    (odeTimeFlow T (fun p : (E × F) × ℝ ↦ (V p.1, (0 : F))) t t₀ x).2 = x.2 := by
  let g : (E × F) × ℝ → E × F := fun p ↦ (V p.1, 0)
  have hconst_reg : IsRegularGlobalOde 0 T (fun _ : F × ℝ ↦ (0 : F)) :=
    ⟨hg_reg.1, contDiffOn_const, fun w₀ _ _ ↦
      ⟨fun _ ↦ w₀, continuousOn_const, rfl, fun _ _ ↦ hasDerivWithinAt_const _ _ w₀⟩⟩
  exact eqOn_Icc_of_hasDerivWithinAt_ode hconst_reg ht₀
    (continuous_snd.comp_continuousOn (continuousOn_odeTimeFlow hg_reg ht₀ x))
    continuousOn_const
    (fun τ hτ ↦ (hasDerivWithinAt_odeTimeFlow hg_reg ht₀ x hτ).snd)
    (fun _ _ ↦ hasDerivWithinAt_const _ _ x.2)
    (congrArg Prod.snd (odeTimeFlow_self T g ht₀ x)) ht

end ParamSympVecField

/-! ### 2. Uniform-in-`t₀` Smooth Cutoff Parametric Flow and Euler Remainder Bound -/

section ParamCutoffFlow

private lemma exists_compact_cutoff_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ (δ : ℝ) (ψ : E → ℝ) (K_out : Set E),
      0 < δ ∧ Metric.thickening δ S ⊆ Ω ∧ IsCompact K_out ∧ K_out ⊆ Ω ∧
      ContDiff ℝ ∞ ψ ∧ (∀ z ∈ Metric.thickening (δ / 3) S, ψ z = 1) ∧
      (∀ z ∉ K_out, ψ z = 0) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_thickening_subset_open hΩ hSΩ
  let K_in : Set E := Metric.cthickening (δ / 3) S
  obtain ⟨t_fin, hcov⟩ := hS.cthickening.elim_finite_subcover
    (fun y : K_in ↦ Metric.ball (y : E) (δ / 6)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (by positivity)⟩)
  let b : K_in → ContDiffBump (0 : E) := fun _ ↦ ⟨δ / 6, δ / 3, by positivity, by linarith⟩
  let ψ : E → ℝ := fun z ↦ 1 - ∏ y ∈ t_fin, (1 - b y (z - (y : E)))
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    classical
    have hprod : ∀ s : Finset K_in,
        ContDiff ℝ ∞ (fun z : E ↦ ∏ y ∈ s, (1 - b y (z - (y : E)))) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert a s ha ih =>
        simpa [Finset.prod_insert ha] using
          (contDiff_const.sub ((b a).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
    exact contDiff_const.sub (hprod t_fin)
  let K_out : Set E := ⋃ y ∈ t_fin, Metric.closedBall (y : E) (δ / 3)
  refine ⟨δ, ψ, K_out, hδ, hthick, t_fin.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _,
    fun z hz ↦ ?_, hψ_smooth, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, _, hy_ball⟩ := Set.mem_iUnion₂.mp hz
    refine hthick (Metric.mem_thickening_iff_infEDist_lt.mpr ?_)
    have hed : edist z (y : E) ≤ ENNReal.ofReal (δ / 3) := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy_ball)
    calc Metric.infEDist z S ≤ edist z (y : E) + Metric.infEDist (y : E) S :=
          Metric.infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
          add_le_add hed (Metric.mem_cthickening_iff.mp y.2)
      _ < ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  · obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp
      (hcov (Metric.thickening_subset_cthickening (δ / 3) S hz))
    have hby : b y (z - (y : E)) = 1 := (b y).one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
          exact (Metric.mem_ball.mp hy_ball).le)
    have hzero : (∏ w ∈ t_fin, (1 - b w (z - (w : E)))) = 0 :=
      Finset.prod_eq_zero hy_mem (by rw [hby, sub_self])
    dsimp only [ψ]; rw [hzero, sub_zero]
  · have hprod1 : (∏ y ∈ t_fin, (1 - b y (z - (y : E)))) = 1 := Finset.prod_eq_one fun y hy ↦ by
      have hnot : z ∉ Metric.closedBall (y : E) (δ / 3) :=
        fun hmem ↦ hz (Set.mem_iUnion₂.mpr ⟨y, hy, hmem⟩)
      have hgt : δ / 3 < dist z (y : E) := lt_of_not_ge (mt Metric.mem_closedBall.mpr hnot)
      have hby0 : b y (z - (y : E)) = 0 := (b y).zero_of_le_dist (by
        rw [dist_zero_right, ← dist_eq_norm]; exact hgt.le)
      rw [hby0, sub_zero]
    dsimp only [ψ]; rw [hprod1, sub_self]

private lemma eq_tau_map_of_mem_Icc {T t₀ : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Icc 0 T) :
    ∃ u₀ ∈ Set.Icc 0 (Real.pi / 2), T * Real.sin u₀ ^ 2 = t₀ := by
  let s : ℝ := Real.sqrt (t₀ / T)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ ht₀.2 hT.le)
  refine ⟨Real.arcsin s, ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two s⟩,
    ?_⟩
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (t₀ / T)]) hs_le,
    Real.sq_sqrt (div_nonneg ht₀.1 hT.le), mul_div_cancel₀ t₀ hT.ne']

private lemma contDiff_paramCutoff_comp {n l r : ℕ} {T : ℝ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {I K_μ : Set (ConfigSpace l)} (hI : IsOpen I) (hKμ : IsCompact K_μ)
    (hKμI : K_μ ⊆ I) {χ_z : PhaseSpace n → ℝ} (hχz : ContDiff ℝ ∞ χ_z)
    {χ_μ : ConfigSpace l → ℝ} (hχμ : ContDiff ℝ ∞ χ_μ) (hχμ0 : ∀ μ ∉ K_μ, χ_μ μ = 0)
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_mem : ∀ u, φ u ∈ Set.Icc 0 T)
    {F : (PhaseSpace n × ConfigSpace l) × P → ℝ}
    (hF_in : ∀ p, p.1.2 ∈ I → F p = χ_z p.1.1 * χ_μ p.1.2 * H (p.1.1, φ p.2, p.1.2))
    (hF_out : ∀ p, p.1.2 ∉ I → F p = 0) :
    ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) F := by
  rw [← contDiffOn_univ]
  intro q _
  have hχz_r : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (fun p : (PhaseSpace n × ConfigSpace l) × P ↦
      χ_z p.1.1) :=
    (hχz.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_fst.comp contDiff_fst)
  have hχμ_r : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (fun p : (PhaseSpace n × ConfigSpace l) × P ↦
      χ_μ p.1.2) :=
    (hχμ.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_snd.comp contDiff_fst)
  have hφ_r : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (fun p : (PhaseSpace n × ConfigSpace l) × P ↦
      φ p.2) := (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd
  by_cases hqI : q.1.2 ∈ I
  · let U₁ : Set ((PhaseSpace n × ConfigSpace l) × P) := { p | p.1.2 ∈ I }
    have hU₁ : IsOpen U₁ := hI.preimage (continuous_snd.comp continuous_fst)
    have hG₁ : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞)
        (fun p ↦ χ_z p.1.1 * χ_μ p.1.2 * H (p.1.1, φ p.2, p.1.2)) U₁ :=
      (hχz_r.contDiffOn.mul hχμ_r.contDiffOn).mul
        (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk
          (hφ_r.prodMk (contDiff_snd.comp contDiff_fst))).contDiffOn
          (fun p hp ↦ ⟨trivial, hφ_mem p.2, hp⟩))
    have hev : F =ᶠ[𝓝 q] fun p ↦ χ_z p.1.1 * χ_μ p.1.2 * H (p.1.1, φ p.2, p.1.2) := by
      filter_upwards [hU₁.mem_nhds hqI] with p hp; exact hF_in p hp
    exact ((hG₁.contDiffAt (hU₁.mem_nhds hqI)).congr_of_eventuallyEq hev).contDiffWithinAt
  · let U₂ : Set ((PhaseSpace n × ConfigSpace l) × P) := { p | p.1.2 ∈ K_μᶜ }
    have hU₂ : IsOpen U₂ :=
      hKμ.isClosed.isOpen_compl.preimage (continuous_snd.comp continuous_fst)
    have hq₂ : q ∈ U₂ := fun hmem ↦ hqI (hKμI hmem)
    have hev : F =ᶠ[𝓝 q] 0 := by
      filter_upwards [hU₂.mem_nhds hq₂] with p hp
      by_cases hpI : p.1.2 ∈ I
      · rw [hF_in p hpI, hχμ0 p.1.2 hp, mul_zero, zero_mul, Pi.zero_apply]
      · exact hF_out p hpI
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Uniform-in-`t₀` smooth spatial and parameter cutoff parametric Hamiltonian flow and Euler
remainder bound**: given $H \in C^{r+2}(\mathbb{R}^{2n} \times [0, T] \times I)$ and compact
$S \subset \mathbb{R}^{2n} \times I$, constructs a globally $C^{r+2}$ family `H_cut t₀` agreeing
with `H (·, t₀, ·)` near `S`, with global regular flows on `[0, 1]` and `[0, h]` and an $O(h^2)$
Euler remainder uniform in `t₀ ∈ [0, T]`. -/
theorem exists_cutoff_paramHamFlow_euler_sub_le {n l r : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Set (ConfigSpace l)} (hI : IsOpen I)
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ (H_cut : ℝ → PhaseSpace n × ConfigSpace l → ℝ) (C_cut : ℝ),
      0 < C_cut ∧
      (∀ t₀ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (H_cut t₀)) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ x ∈ S,
        sympHamVecField (fun w ↦ H_cut t₀ (w, x.2)) x.1 =
          paramForcedHamiltonianVecField H 0 x.1 t₀ x.2) ∧
      (∀ t₀ ∈ Set.Icc 0 T, IsRegularGlobalOde r 1
        (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
          (sympHamVecField (fun w ↦ H_cut t₀ (w, p.1.2)) p.1.1, (0 : ConfigSpace l)))) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h → IsRegularGlobalOde r h
        (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
          (sympHamVecField (fun w ↦ H_cut t₀ (w, p.1.2)) p.1.1, (0 : ConfigSpace l)))) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h → h ≤ 1 →
        crNormOn r S (fun x ↦
          odeTimeFlow 1
            (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
              (sympHamVecField (fun w ↦ H_cut t₀ (w, p.1.2)) p.1.1, (0 : ConfigSpace l)))
            h 0 x -
          (x + h • (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, (0 : ConfigSpace l)))) ≤
          C_cut * h ^ 2) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h → h ≤ 1 →
        crNormOn r S (fun x ↦
          odeTimeFlow h
            (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
              (sympHamVecField (fun w ↦ H_cut t₀ (w, p.1.2)) p.1.1, (0 : ConfigSpace l)))
            h 0 x -
          (x + h • (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, (0 : ConfigSpace l)))) ≤
          C_cut * h ^ 2) := by
  classical
  let S_z : Set (PhaseSpace n) := Prod.fst '' S
  let S_μ : Set (ConfigSpace l) := Prod.snd '' S
  obtain ⟨δ_z, χ_z, K_z, hδz, _, hK_z, _, hχz_cd, hχz_one, hχz_zero⟩ :=
    exists_compact_cutoff_on_open isOpen_univ (hS.image continuous_fst) (Set.subset_univ _)
  obtain ⟨δ_μ, χ_μ, K_μ, hδμ, hthick_I, hK_μ, hKμI, hχμ_cd, hχμ_one, hχμ_zero⟩ :=
    exists_compact_cutoff_on_open hI (hS.image continuous_snd)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hSI hx).2)
  let W_z : Set (PhaseSpace n) := Metric.thickening (δ_z / 3) S_z
  let W_μ : Set (ConfigSpace l) := Metric.thickening (δ_μ / 3) S_μ
  have hW_z_open : IsOpen W_z := Metric.isOpen_thickening
  have hW_μ_I : W_μ ⊆ I := (Metric.thickening_mono (by linarith) S_μ).trans hthick_I
  let W_S : Set (PhaseSpace n × ConfigSpace l) := W_z ×ˢ W_μ
  have hW_S_open : IsOpen W_S := hW_z_open.prod Metric.isOpen_thickening
  have hS_WS : S ⊆ W_S := fun x hx ↦
    ⟨Metric.self_subset_thickening (by positivity) S_z ⟨x, hx, rfl⟩,
      Metric.self_subset_thickening (by positivity) S_μ ⟨x, hx, rfl⟩⟩
  let K_all : Set (PhaseSpace n × ConfigSpace l) := K_z ×ˢ K_μ
  have hK_all : IsCompact K_all := hK_z.prod hK_μ
  let H_cut : ℝ → PhaseSpace n × ConfigSpace l → ℝ := fun t₀ x ↦
    if x.2 ∈ I then χ_z x.1 * χ_μ x.2 * H (x.1, t₀, x.2) else 0
  have hH_cut_cd : ∀ t₀ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (H_cut t₀) := fun t₀ ht₀ ↦
    (contDiff_paramCutoff_comp (P := ℝ) hI hK_μ hKμI hχz_cd hχμ_cd hχμ_zero hH
      (contDiff_const (c := t₀)) (fun _ ↦ ht₀) (F := fun p ↦ H_cut t₀ p.1)
      (fun _ hpI ↦ ite_eq_left_iff.mpr fun h ↦ absurd hpI h)
      (fun _ hpI ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hpI)).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  have hH_cut_vec_WS : ∀ t₀ ∈ Set.Icc 0 T, ∀ x ∈ W_S,
      paramSympVecField (H_cut t₀) x = (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, 0) := by
    intro t₀ _ x hx
    have hμI : x.2 ∈ I := hW_μ_I hx.2
    have hχμ1 : χ_μ x.2 = 1 := hχμ_one x.2 hx.2
    have hp : (fun p : ConfigSpace n ↦ H_cut t₀ ((x.1.1, p), x.2)) =ᶠ[𝓝 x.1.2]
        fun p ↦ H ((x.1.1, p), t₀, x.2) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW_z_open.mem_nhds hx.1)] with p hp
      simp [H_cut, hμI, hχz_one (x.1.1, p) hp, hχμ1]
    have hq : (fun q : ConfigSpace n ↦ H_cut t₀ ((q, x.1.2), x.2)) =ᶠ[𝓝 x.1.1]
        fun q ↦ H ((q, x.1.2), t₀, x.2) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hW_z_open.mem_nhds hx.1)] with q hq
      simp [H_cut, hμI, hχz_one (q, x.1.2) hq, hχμ1]
    ext <;> simp [paramSympVecField_def, sympHamVecField_def,
      paramForcedHamiltonianVecField_def, gradVec_def, hp.fderiv_eq, hq.fderiv_eq]
  have hH_cut_vec : ∀ t₀ ∈ Set.Icc 0 T, ∀ x ∈ S,
      sympHamVecField (fun w ↦ H_cut t₀ (w, x.2)) x.1 =
        paramForcedHamiltonianVecField H 0 x.1 t₀ x.2 := fun t₀ ht₀ x hx ↦
    congrArg Prod.fst (hH_cut_vec_WS t₀ ht₀ x (hS_WS hx))
  have hX_bdd : ∀ t₀ ∈ Set.Icc 0 T, ∃ L : ℝ, ∀ x : PhaseSpace n × ConfigSpace l,
      ‖fderiv ℝ (paramSympVecField (H_cut t₀)) x‖ ≤ L := by
    intro t₀ ht₀
    have hX_cd := contDiff_paramSympVecField (hH_cut_cd t₀ ht₀)
    obtain ⟨B, hB⟩ := hK_all.exists_bound_of_continuousOn
      ((continuous_norm.comp (hX_cd.continuous_fderiv (by simp))).continuousOn)
    refine ⟨max B 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ K_all
    · exact (by simpa using hB x hx : ‖fderiv ℝ (paramSympVecField (H_cut t₀)) x‖ ≤ B).trans
        (le_max_left B 0)
    · have hev : paramSympVecField (H_cut t₀) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_all.isClosed.isOpen_compl.mem_nhds hx] with y hy
        have hH_zero : H_cut t₀ =ᶠ[𝓝 y] 0 := by
          filter_upwards [hK_all.isClosed.isOpen_compl.mem_nhds hy] with w hw
          by_cases hw1 : w.1 ∈ K_z
          · have hw2 : w.2 ∉ K_μ := fun h2 ↦ hw ⟨hw1, h2⟩
            by_cases hwI : w.2 ∈ I
            · simp [H_cut, hwI, hχμ_zero w.2 hw2]
            · simp [H_cut, hwI]
          · simp [H_cut, hχz_zero w.1 hw1]
        rw [paramSympVecField_eq_paramSympJCLM_fderiv
          ((hH_cut_cd t₀ ht₀).differentiable (by simp) y), hH_zero.fderiv_eq, fderiv_zero,
          Pi.zero_apply, map_zero]
        rfl
      rw [hev.fderiv_eq, fderiv_zero]; simp [le_max_right B 0]
  have hreg_1 : ∀ t₀ ∈ Set.Icc 0 T,
      IsRegularGlobalOde r 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) := fun t₀ ht₀ ↦
    isRegularGlobalOde_of_bounded_fderiv zero_lt_one
      (contDiff_paramSympVecField (hH_cut_cd t₀ ht₀)) (hX_bdd t₀ ht₀)
  have hreg_h : ∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h →
      IsRegularGlobalOde r h (fun p ↦ paramSympVecField (H_cut t₀) p.1) := fun t₀ ht₀ h hh ↦
    isRegularGlobalOde_of_bounded_fderiv hh (contDiff_paramSympVecField (hH_cut_cd t₀ ht₀))
      (hX_bdd t₀ ht₀)
  let τ_map : ℝ → ℝ := fun u ↦ T * Real.sin u ^ 2
  have hτ_mem : ∀ u : ℝ, τ_map u ∈ Set.Icc 0 T := fun u ↦
    ⟨mul_nonneg hT.le (sq_nonneg _), by
      have hsq : Real.sin u ^ 2 ≤ 1 := Real.sin_sq_le_one u
      nlinarith⟩
  let H_cut_u : (PhaseSpace n × ConfigSpace l) × ℝ → ℝ := fun p ↦
    if p.1.2 ∈ I then χ_z p.1.1 * χ_μ p.1.2 * H (p.1.1, τ_map p.2, p.1.2) else 0
  have hH_cut_u_cd : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H_cut_u :=
    contDiff_paramCutoff_comp hI hK_μ hKμI hχz_cd hχμ_cd hχμ_zero hH
      (contDiff_const.mul (Real.contDiff_sin.pow 2)) hτ_mem
      (fun _ hpI ↦ ite_eq_left_iff.mpr fun h ↦ absurd hpI h)
      (fun _ hpI ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hpI)
  let b_u : ContDiffBump (Real.pi / 4) :=
    ⟨Real.pi / 4, Real.pi / 2, by positivity, by linarith [Real.pi_pos]⟩
  have hbu_one : ∀ u ∈ Set.Icc 0 (Real.pi / 2), b_u u = 1 := fun u hu ↦ by
    refine b_u.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change - (Real.pi / 4) ≤ u - Real.pi / 4 ∧ u - Real.pi / 4 ≤ Real.pi / 4
    constructor <;> linarith [hu.1, hu.2]
  let G_aug : ((PhaseSpace n × ConfigSpace l) × ℝ) × ℝ → (PhaseSpace n × ConfigSpace l) × ℝ :=
    fun p ↦ (b_u p.1.2 • paramSympVecField (fun y ↦ H_cut_u (y, p.1.2)) p.1.1, 0)
  have hF_u_eq : (fun q : (PhaseSpace n × ConfigSpace l) × ℝ ↦
        paramSympVecField (fun y ↦ H_cut_u (y, q.2)) q.1) =
      fun q ↦ paramSympJCLM n l ((fderiv ℝ H_cut_u q).comp
        (ContinuousLinearMap.inl ℝ (PhaseSpace n × ConfigSpace l) ℝ)) := by
    funext q
    have hin : HasFDerivAt (fun y : PhaseSpace n × ConfigSpace l ↦ (y, q.2))
        (ContinuousLinearMap.inl ℝ (PhaseSpace n × ConfigSpace l) ℝ) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hcomp := (hH_cut_u_cd.differentiable (by simp) q).hasFDerivAt.comp q.1 hin
    change paramSympVecField (H_cut_u ∘ fun y ↦ (y, q.2)) q.1 = _
    rw [paramSympVecField_eq_paramSympJCLM_fderiv hcomp.differentiableAt, hcomp.fderiv]
  have hG_aug_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) G_aug := by
    have hF_u_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        (fun q : (PhaseSpace n × ConfigSpace l) × ℝ ↦
          paramSympVecField (fun y ↦ H_cut_u (y, q.2)) q.1) := by
      rw [hF_u_eq]
      exact (paramSympJCLM n l).contDiff.comp
        (((ContinuousLinearMap.compL ℝ (PhaseSpace n × ConfigSpace l)
          ((PhaseSpace n × ConfigSpace l) × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ (PhaseSpace n × ConfigSpace l) ℝ)).contDiff.comp
            (hH_cut_u_cd.fderiv_right (by norm_cast)))
    have hbu_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        (fun p : ((PhaseSpace n × ConfigSpace l) × ℝ) × ℝ ↦ b_u p.1.2) :=
      (b_u.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_snd.comp contDiff_fst)
    exact (hbu_cd.smul (hF_u_cd.comp contDiff_fst)).prodMk contDiff_const
  have hG_aug_bdd : ∃ L : ℝ, ∀ q : (PhaseSpace n × ConfigSpace l) × ℝ,
      ‖fderiv ℝ (fun q ↦ G_aug (q, 0)) q‖ ≤ L := by
    let K_aug : Set ((PhaseSpace n × ConfigSpace l) × ℝ) :=
      K_all ×ˢ Metric.closedBall (Real.pi / 4) (Real.pi / 2)
    have hK_aug : IsCompact K_aug := hK_all.prod (isCompact_closedBall _ _)
    have hG0_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        (fun q : (PhaseSpace n × ConfigSpace l) × ℝ ↦ G_aug (q, 0)) :=
      hG_aug_cd.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨B, hB⟩ := hK_aug.exists_bound_of_continuousOn
      ((continuous_norm.comp (hG0_cd.continuous_fderiv (by simp))).continuousOn)
    refine ⟨max B 0, fun q ↦ ?_⟩
    by_cases hq : q ∈ K_aug
    · exact (by simpa using hB q hq : ‖fderiv ℝ (fun q ↦ G_aug (q, 0)) q‖ ≤ B).trans
        (le_max_left B 0)
    · have hev : (fun y : (PhaseSpace n × ConfigSpace l) × ℝ ↦ G_aug (y, 0)) =ᶠ[𝓝 q] 0 := by
        filter_upwards [hK_aug.isClosed.isOpen_compl.mem_nhds hq] with y hy
        by_cases hy1 : y.1 ∈ K_all
        · have hy2 : y.2 ∉ Metric.closedBall (Real.pi / 4) (Real.pi / 2) := fun h2 ↦
            hy ⟨hy1, h2⟩
          simp [G_aug, b_u.zero_of_le_dist (lt_of_not_ge (mt Metric.mem_closedBall.mpr hy2)).le]
        · have hHu_zero : H_cut_u =ᶠ[𝓝 y] 0 := by
            filter_upwards [(hK_all.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hy1]
              with w hw
            by_cases hw1 : w.1.1 ∈ K_z
            · have hw2 : w.1.2 ∉ K_μ := fun h2 ↦ hw ⟨hw1, h2⟩
              by_cases hwI : w.1.2 ∈ I
              · simp [H_cut_u, hwI, hχμ_zero w.1.2 hw2]
              · simp [H_cut_u, hwI]
            · simp [H_cut_u, hχz_zero w.1.1 hw1]
          have hFu0 : paramSympVecField (fun w ↦ H_cut_u (w, y.2)) y.1 = 0 := by
            rw [congrFun hF_u_eq y, hHu_zero.fderiv_eq, fderiv_zero, Pi.zero_apply,
              ContinuousLinearMap.zero_comp, map_zero]
          simp [G_aug, hFu0]
      rw [hev.fderiv_eq, fderiv_zero]; simp [le_max_right B 0]
  have hG_reg : IsRegularGlobalOde r 1 G_aug := by
    simpa [G_aug] using isRegularGlobalOde_of_bounded_fderiv zero_lt_one
      (hG_aug_cd.comp (contDiff_id.prodMk contDiff_const)) hG_aug_bdd
  let S_aug : Set ((PhaseSpace n × ConfigSpace l) × ℝ) := S ×ˢ Set.Icc 0 (Real.pi / 2)
  have hS_aug : IsCompact S_aug := hS.prod isCompact_Icc
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := exists_crNormOn_odeTimeFlow_sub_euler_le hG_reg hS_aug
  have hflow_aug_eq : ∀ {t₀ : ℝ}, t₀ ∈ Set.Icc 0 T → ∀ {u₀ : ℝ}, u₀ ∈ Set.Icc 0 (Real.pi / 2) →
      τ_map u₀ = t₀ → ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ x : PhaseSpace n × ConfigSpace l,
        (odeTimeFlow 1 G_aug h 0 (x, u₀)).1 =
          odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x := by
    intro t₀ ht₀ u₀ hu₀ hτu₀ h hh0 hh1 x
    let γ₁ : ℝ → PhaseSpace n × ConfigSpace l := fun s ↦
      odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) s 0 x
    let γ : ℝ → (PhaseSpace n × ConfigSpace l) × ℝ := fun s ↦ (γ₁ s, u₀)
    have hH_u_eq : (fun w ↦ H_cut_u (w, u₀)) = H_cut t₀ := by
      funext w; dsimp only [H_cut_u, H_cut]; rw [hτu₀]
    have hγ_deriv : ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt γ (G_aug (γ t, t)) (Set.Icc 0 1) t := by
      intro t ht
      have hG_eq : (paramSympVecField (H_cut t₀) (γ₁ t), (0 : ℝ)) = G_aug (γ t, t) := by
        simp [G_aug, γ, hbu_one u₀ hu₀, hH_u_eq]
      rw [← hG_eq]
      exact (hasDerivWithinAt_odeTimeFlow (hreg_1 t₀ ht₀)
        (Set.left_mem_Icc.mpr zero_le_one) x ht).prodMk (hasDerivWithinAt_const t _ u₀)
    exact congrArg Prod.fst (odeTimeFlow_eq_of_traj hG_reg (Set.left_mem_Icc.mpr zero_le_one)
      ((continuousOn_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one) x).prodMk
        continuousOn_const)
      (by simp) hγ_deriv h ⟨hh0.le, hh1⟩)
  have hflow_h_eq : ∀ {t₀ : ℝ}, t₀ ∈ Set.Icc 0 T → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ x : PhaseSpace n × ConfigSpace l,
        odeTimeFlow h (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x =
          odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x := by
    intro t₀ ht₀ h hh0 hh1 x
    let γ : ℝ → PhaseSpace n × ConfigSpace l := fun s ↦
      odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) s 0 x
    exact odeTimeFlow_eq_of_traj (hreg_h t₀ ht₀ h hh0) (Set.left_mem_Icc.mpr hh0.le)
      ((continuousOn_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one) x).mono
        (Set.Icc_subset_Icc_right hh1))
      (odeTimeFlow_self 1 _ (Set.left_mem_Icc.mpr zero_le_one) x)
      (fun t ht ↦ (hasDerivWithinAt_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one)
        x (Set.Icc_subset_Icc_right hh1 ht)).mono (Set.Icc_subset_Icc_right hh1))
      h (Set.right_mem_Icc.mpr hh0.le)
  have hbound_1 : ∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h → h ≤ 1 →
      crNormOn r S (fun x ↦ odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x -
        (x + h • (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, 0))) ≤ C_cut * h ^ 2 := by
    intro t₀ ht₀ h hh0 hh1
    obtain ⟨u₀, hu₀, hτu₀⟩ := eq_tau_map_of_mem_Icc hT ht₀
    let π₁ : ((PhaseSpace n × ConfigSpace l) × ℝ) →L[ℝ] (PhaseSpace n × ConfigSpace l) :=
      ContinuousLinearMap.fst ℝ (PhaseSpace n × ConfigSpace l) ℝ
    have hπ₁_norm : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      simp [π₁, Prod.norm_def]
    let R_aug : (PhaseSpace n × ConfigSpace l) × ℝ → (PhaseSpace n × ConfigSpace l) × ℝ :=
      fun p ↦ odeTimeFlow 1 G_aug h 0 p - (p + h • G_aug (p, 0))
    have hR_aug_smooth : ContDiff ℝ (r : ℕ∞) R_aug :=
      ((contDiff_odeTimeFlow hG_reg (Set.left_mem_Icc.mpr zero_le_one) ⟨hh0.le, hh1⟩).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).sub
        (contDiff_id.add (((hG_aug_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))).const_smul h))
    have hR_aug_bound : crNormOn r S_aug R_aug ≤ C_cut * h ^ 2 := by
      simpa only [zero_add] using hC_cut h hh0.le hh1 0 ⟨le_rfl, by linarith⟩
    let R_x : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l := fun x ↦
      odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x -
        (x + h • (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, 0))
    have hRx_on : ContDiffOn ℝ (r : ℕ∞) R_x (Set.univ ×ˢ I) := by
      have hf := (contDiff_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one)
        ⟨hh0.le, hh1⟩).of_le (Nat.cast_le.mpr (Nat.le_succ r))
      have hf_on := contDiffOn_paramForcedHamiltonianVecField hT hI hH
        (contDiffOn_const : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
          (0 : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n) _)
      have hX_on : ContDiffOn ℝ (r : ℕ∞) (fun x : PhaseSpace n × ConfigSpace l ↦
          (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, (0 : ConfigSpace l)))
          (Set.univ ×ˢ I) :=
        ((hf_on.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
          fun x (hx : x ∈ Set.univ ×ˢ I) ↦ ⟨trivial, ht₀, hx.2⟩).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))).prodMk contDiffOn_const
      exact hf.contDiffOn.sub (contDiffOn_id.add (hX_on.const_smul h))
    rw [crNormOn_le_iff hS (fun _ hl ↦ contOn_norm_iteratedFDeriv_open (isOpen_univ.prod hI)
      hSI hRx_on hl) (mul_nonneg hC_cut_pos.le (sq_nonneg h))]
    intro m hm x hx
    let R_x_loc : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
      fun w ↦ π₁ (R_aug (w, u₀))
    have hev_loc : R_x =ᶠ[𝓝 x] R_x_loc := by
      filter_upwards [hW_S_open.mem_nhds (hS_WS hx)] with w hw
      have hX_loc := hH_cut_vec_WS t₀ ht₀ w hw
      have hH_u_eq : (fun y ↦ H_cut_u (y, u₀)) = H_cut t₀ := by
        funext y; dsimp only [H_cut_u, H_cut, τ_map]; rw [hτu₀]
      have hG_val : G_aug ((w, u₀), 0) =
          ((paramForcedHamiltonianVecField H 0 w.1 t₀ w.2, (0 : ConfigSpace l)), (0 : ℝ)) := by
        simp [G_aug, hbu_one u₀ hu₀, hH_u_eq, hX_loc]
      change odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 w -
          (w + h • (paramForcedHamiltonianVecField H 0 w.1 t₀ w.2, 0)) =
        (odeTimeFlow 1 G_aug h 0 (w, u₀) - ((w, u₀) + h • G_aug ((w, u₀), 0))).1
      rw [hG_val, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
        hflow_aug_eq ht₀ hu₀ hτu₀ hh0 hh1 w]
    rw [iteratedFDeriv_eq_of_eventuallyEq hev_loc m]
    let ι₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] ((PhaseSpace n × ConfigSpace l) × ℝ) :=
      ContinuousLinearMap.inl ℝ (PhaseSpace n × ConfigSpace l) ℝ
    have hι₁_norm : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [ι₁, Prod.norm_def]
    have hshift : (fun w ↦ R_aug (w, u₀)) = (fun p ↦ R_aug ((0, u₀) + p)) ∘ ι₁ := by
      funext w; simp [ι₁]
    have hR_aug_shift : ContDiff ℝ (r : ℕ∞)
        (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ R_aug ((0, u₀) + p)) :=
      hR_aug_smooth.comp (contDiff_const.add contDiff_id)
    have hR_loc_eq : R_x_loc = (π₁ ∘ fun w ↦ R_aug (w, u₀)) := rfl
    have hm_cd : ContDiffAt ℝ (m : ℕ∞) (fun w ↦ R_aug (w, u₀)) x :=
      (hR_aug_smooth.of_le (by exact_mod_cast hm)).contDiffAt.comp x
        (contDiff_id.prodMk contDiff_const).contDiffAt
    rw [hR_loc_eq, π₁.iteratedFDeriv_comp_left hm_cd le_rfl]
    have hnorm_π :
        ‖π₁.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun w ↦ R_aug (w, u₀)) x)‖ ≤
          ‖iteratedFDeriv ℝ m (fun w ↦ R_aug (w, u₀)) x‖ :=
      (π₁.norm_compContinuousMultilinearMap_le _).trans
        (by simpa using mul_le_mul_of_nonneg_right hπ₁_norm (norm_nonneg _))
    have hnorm_ι : ‖iteratedFDeriv ℝ m (fun w ↦ R_aug (w, u₀)) x‖ ≤
        ‖iteratedFDeriv ℝ m R_aug (x, u₀)‖ := by
      rw [hshift, ι₁.iteratedFDeriv_comp_right hR_aug_shift x (by exact_mod_cast hm),
        iteratedFDeriv_comp_add_left]
      have hle := (iteratedFDeriv ℝ m R_aug ((0, u₀) + ι₁ x)).norm_compContinuousLinearMap_le
        (fun _ : Fin m ↦ ι₁)
      have hprod_le : (∏ _i : Fin m, ‖ι₁‖) ≤ 1 := by
        simpa using pow_le_one₀ (norm_nonneg ι₁) hι₁_norm
      have hpt_eq : (0, u₀) + ι₁ x = (x, u₀) := by ext <;> simp [ι₁]
      rw [hpt_eq] at hle ⊢
      exact hle.trans (by simpa using mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
    exact hnorm_π.trans (hnorm_ι.trans
      ((norm_iteratedFDeriv_le_crNormOn_of_contDiff hS_aug hR_aug_smooth hm
        ⟨hx, hu₀⟩).trans hR_aug_bound))
  refine ⟨H_cut, C_cut, hC_cut_pos, hH_cut_cd, hH_cut_vec, hreg_1, hreg_h, hbound_1,
    fun t₀ ht₀ h hh0 hh1 ↦ ?_⟩
  change crNormOn r S (fun x ↦ odeTimeFlow h (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x -
    (x + h • (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, 0))) ≤ C_cut * h ^ 2
  rw [show (fun x ↦ odeTimeFlow h (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x -
      (x + h • (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, 0))) =
      fun x ↦ odeTimeFlow 1 (fun p ↦ paramSympVecField (H_cut t₀) p.1) h 0 x -
        (x + h • (paramForcedHamiltonianVecField H 0 x.1 t₀ x.2, 0)) from
      funext fun x ↦ by rw [hflow_h_eq ht₀ hh0 hh1 x]]
  exact hbound_1 t₀ ht₀ h hh0 hh1

end ParamCutoffFlow

/-! ### 3. Parametric Autonomous Hamiltonian Flow Approximation by LDE Blocks -/

section ParamLdeSplitting

/-- **Approximation of parametric autonomous Hamiltonian flows by LDE blocks**: every global
$C^{r+1}$ time-`Δt` flow of a globally $C^{r+2}$ parametric Hamiltonian `H₀` can be approximated in
`crNormOn r K` to any `ε > 0` by a finite composition of parametric conservative blocks in
`ParamLdeMapSet n l (r + 1) I`. -/
theorem exists_paramLdeMapSet_chainComp_hamFlow_sub_lt {n l r : ℕ}
    (I : Set (ConfigSpace l)) {H₀ : PhaseSpace n × ConfigSpace l → ℝ}
    (hH₀ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H₀) {Δt : ℝ} (hΔt : 0 < Δt)
    (hg_reg : IsRegularGlobalOde r Δt
      (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
        (sympHamVecField (fun w ↦ H₀ (w, p.1.2)) p.1.1, (0 : ConfigSpace l))))
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (blocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ i : Fin m, blocks i ∈ ParamLdeMapSet n l (r + 1) I) ∧
      crNormOn r K (fun x ↦ chainComp blocks x -
        odeTimeFlow Δt
          (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
            (sympHamVecField (fun w ↦ H₀ (w, p.1.2)) p.1.1, (0 : ConfigSpace l)))
          Δt 0 x) < ε := by
  have hg_reg' : IsRegularGlobalOde r Δt (fun p ↦ paramSympVecField H₀ p.1) := hg_reg
  obtain ⟨K_bar, U_bar, C_err, δ_max, hK_bar, hU_bar, _, hKbar_Ubar, hCerr, hδmax, _, herr⟩ :=
    crNormOn_oneStep_error_of_defect hg_reg' hK
  let δ : ℝ := min δ_max (ε / (2 * C_err))
  have hδ_pos : 0 < δ := lt_min hδmax (div_pos hε (by positivity))
  have hδ_max : δ ≤ δ_max := min_le_left _ _
  have hCerr_δ_lt : C_err * δ < ε := by
    have hle : C_err * δ ≤ C_err * (ε / (2 * C_err)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hCerr.le
    have heq : C_err * (ε / (2 * C_err)) = ε / 2 := by field_simp [hCerr.ne']
    linarith
  obtain ⟨M, c, d, a, b, wμ, hH_approx⟩ :=
    exists_tanh_ridge_sum_param_hamiltonian_approx hU_bar hK_bar hKbar_Ubar hH₀.contDiffOn
      (half_pos hδ_pos)
  let H_ridge : PhaseSpace n × ConfigSpace l → ℝ := fun x ↦
    ∑ i : Fin M, c i * Real.tanh (⟪a i, x.1.1⟫_ℝ + ⟪b i, x.1.2⟫_ℝ + ⟪wμ i, x.2⟫_ℝ + d i)
  let g_ridge : Fin M → (PhaseSpace n × ConfigSpace l) → (PhaseSpace n × ConfigSpace l) :=
    fun i x ↦ paramSympVecField
      (fun y ↦ c i * Real.tanh (⟪a i, y.1.1⟫_ℝ + ⟪b i, y.1.2⟫_ℝ + ⟪wμ i, y.2⟫_ℝ + d i)) x
  have hterm_cd (i : Fin M) : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞)
      (fun y : PhaseSpace n × ConfigSpace l ↦
        c i * Real.tanh (⟪a i, y.1.1⟫_ℝ + ⟪b i, y.1.2⟫_ℝ + ⟪wμ i, y.2⟫_ℝ + d i)) :=
    contDiff_const.mul ((ShallowNetwork.contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (((((contDiff_const.inner ℝ (contDiff_fst.comp contDiff_fst)).add
        (contDiff_const.inner ℝ (contDiff_snd.comp contDiff_fst))).add
        (contDiff_const.inner ℝ contDiff_snd)).add contDiff_const).of_le
          (WithTop.coe_le_coe.mpr le_top)))
  have hH_ridge_cd : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H_ridge :=
    ContDiff.sum fun i _ ↦ hterm_cd i
  have hg_ridge_cd (i : Fin M) : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (g_ridge i) :=
    contDiff_paramSympVecField (hterm_cd i)
  have hsum_vec : (fun x : PhaseSpace n × ConfigSpace l ↦ ∑ i : Fin M, g_ridge i x) =
      paramSympVecField H_ridge := by
    funext x
    rw [← paramSympVecField_sum Finset.univ fun i _ ↦
      (hterm_cd i).differentiable (by simp) x]
  have hX_approx : crNormOn r K_bar
      (fun x ↦ paramSympVecField H_ridge x - paramSympVecField H₀ x) < δ / 2 := by
    have hdiff_eq : (fun x ↦ paramSympVecField H_ridge x - paramSympVecField H₀ x) =
        paramSympVecField (fun x ↦ H_ridge x - H₀ x) := funext fun x ↦
      (paramSympVecField_sub (hH_ridge_cd.differentiable (by simp) x)
        (hH₀.differentiable (by simp) x)).symm
    have hsymm : crNormOn (r + 2) K_bar (fun x ↦ H_ridge x - H₀ x) =
        crNormOn (r + 2) K_bar (fun x ↦ H₀ x - H_ridge x) := by
      have hneg : (fun x ↦ H_ridge x - H₀ x) = fun x ↦ -(H₀ x - H_ridge x) :=
        funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
    rw [hdiff_eq]
    calc crNormOn r K_bar (paramSympVecField (fun x ↦ H_ridge x - H₀ x))
        ≤ crNormOn (r + 1) K_bar (paramSympVecField (fun x ↦ H_ridge x - H₀ x)) :=
          crNormOn_mono_order (Nat.le_succ r) K_bar _
      _ ≤ crNormOn (r + 2) K_bar (fun x ↦ H_ridge x - H₀ x) :=
          crNormOn_paramSympVecField_le hK_bar hU_bar hKbar_Ubar
            (hH_ridge_cd.sub hH₀).contDiffOn
      _ = crNormOn (r + 2) K_bar (fun x ↦ H₀ x - H_ridge x) := hsymm
      _ < δ / 2 := hH_approx
  obtain ⟨C_ch, h₀, _, hh₀_pos, hch_bound⟩ :=
    exists_crNormOn_chainComp_euler_sub_le r M hK_bar g_ridge hg_ridge_cd
  obtain ⟨C_eu, _, heu_bound⟩ := exists_crNormOn_odeTimeFlow_sub_euler_le hg_reg' hK_bar
  let R_step (h : ℝ) : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
    chainComp (fun i : Fin M ↦
      augRidgeHamStep (fun u ↦ h * (c i * Real.tanh u)) (a i) (b i) (wμ i) (d i))
  have hR_step_eq (h : ℝ) : R_step h = chainComp (fun i w ↦ w + h • g_ridge i w) := by
    dsimp only [R_step]; congr 1; funext i x
    exact augRidgeHamStep_eq_euler
      ((ShallowNetwork.contDiff_tanh.differentiable (by simp)).const_mul (c i))
      h (a i) (b i) (wμ i) (d i) x
  have hR_step_cd (h : ℝ) : ContDiff ℝ (r : ℕ∞) (R_step h) := by
    have hgo : ∀ (k : ℕ)
        (bs : Fin k → (PhaseSpace n × ConfigSpace l) → (PhaseSpace n × ConfigSpace l)),
        (∀ i : Fin k, ContDiff ℝ (r : ℕ∞) (bs i)) → ContDiff ℝ (r : ℕ∞) (chainComp bs) := by
      intro k bs hbs
      induction k with
      | zero => exact contDiff_id
      | succ k ih =>
        rw [show chainComp bs = bs (Fin.last k) ∘ chainComp (Fin.init bs) from
          funext fun _ ↦ chainComp_succ bs _]
        exact (hbs (Fin.last k)).comp (ih (Fin.init bs) fun i ↦ hbs i.castSucc)
    exact hgo M _ fun i ↦ contDiff_augRidgeHamStep
      ((contDiff_const.mul (contDiff_const.mul ShallowNetwork.contDiff_tanh)).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (a i) (b i) (wμ i) (d i)
  obtain ⟨K_sub, hKsub_pos, hKsub_h0, hKsub_dt, hKsub_err⟩ :
      ∃ K_sub : ℕ, 0 < K_sub ∧ Δt / (K_sub : ℝ) ≤ h₀ ∧ Δt / (K_sub : ℝ) ≤ Δt ∧
        (C_ch + C_eu) * (Δt / (K_sub : ℝ)) ≤ δ / 2 := by
    obtain ⟨K_sub, hKsub_gt⟩ := exists_nat_gt
      (max (Δt / h₀) (max 1 ((2 * (C_ch + C_eu) * Δt) / δ)))
    have hKsub_pos : 0 < K_sub := by
      have : (1 : ℝ) ≤ max (Δt / h₀) (max 1 ((2 * (C_ch + C_eu) * Δt) / δ)) :=
        (le_max_left 1 _).trans (le_max_right _ _)
      have : (1 : ℝ) < K_sub := this.trans_lt hKsub_gt
      exact_mod_cast (by linarith : (0 : ℝ) < K_sub)
    have hK_real : (0 : ℝ) < K_sub := Nat.cast_pos.mpr hKsub_pos
    refine ⟨K_sub, hKsub_pos, ?_, ?_, ?_⟩
    · have hk2 : Δt ≤ (K_sub : ℝ) * h₀ :=
        (div_le_iff₀ hh₀_pos).mp ((le_max_left _ _).trans hKsub_gt.le)
      exact (div_le_iff₀ hK_real).mpr (by linarith)
    · exact div_le_self hΔt.le (by exact_mod_cast Nat.succ_le_of_lt hKsub_pos)
    · have hk_mul : 2 * (C_ch + C_eu) * Δt ≤ (K_sub : ℝ) * δ :=
        (div_le_iff₀ hδ_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hKsub_gt.le)
      rw [mul_div_assoc', div_le_iff₀ hK_real]; linarith
  let h : ℝ := Δt / (K_sub : ℝ)
  have hh_pos : 0 < h := div_pos hΔt (Nat.cast_pos.mpr hKsub_pos)
  have hdef_R : ∀ t ∈ Set.Icc 0 (Δt - h),
      crNormOn r K_bar (fun x ↦ R_step h x -
        odeTimeFlow Δt (fun p ↦ paramSympVecField H₀ p.1) (t + h) t x) ≤ δ * h := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc 0 Δt := ⟨ht.1, by linarith [ht.2, hh_pos]⟩
    have hth_Icc : t + h ∈ Set.Icc 0 Δt := ⟨by linarith [ht.1, hh_pos], by linarith [ht.2]⟩
    have heu_h := heu_bound h hh_pos.le hKsub_dt t ht
    have hch_h := hch_bound h (by rw [abs_of_pos hh_pos]; exact hKsub_h0)
    have hX_h : crNormOn r K_bar (fun x ↦ (x + h • ∑ i : Fin M, g_ridge i x) -
        (x + h • paramSympVecField H₀ x)) ≤ (δ / 2) * h := by
      have hsub_eq : (fun x ↦ (x + h • ∑ i : Fin M, g_ridge i x) -
            (x + h • paramSympVecField H₀ x)) =
          fun x ↦ h • (paramSympVecField H_ridge x - paramSympVecField H₀ x) := funext fun x ↦ by
        rw [← congrFun hsum_vec x, smul_sub]; abel
      have hdiff_cd : ContDiff ℝ (r : ℕ∞)
          (fun x ↦ paramSympVecField H_ridge x - paramSympVecField H₀ x) :=
        ((contDiff_paramSympVecField hH_ridge_cd).sub (contDiff_paramSympVecField hH₀)).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))
      rw [hsub_eq, crNormOn_le_iff hK_bar (fun _ hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
        (Set.subset_univ K_bar) (hdiff_cd.const_smul h).contDiffOn hl)
        (mul_nonneg (half_pos hδ_pos).le hh_pos.le)]
      intro m hm x hx
      change ‖iteratedFDeriv ℝ m
        (h • fun w ↦ paramSympVecField H_ridge w - paramSympVecField H₀ w) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply ((hdiff_cd.of_le (by exact_mod_cast hm)).contDiffAt),
        norm_smul, Real.norm_of_nonneg hh_pos.le, mul_comm h]
      exact mul_le_mul_of_nonneg_right
        ((norm_iteratedFDeriv_le_crNormOn_of_contDiff hK_bar hdiff_cd hm hx).trans hX_approx.le)
        hh_pos.le
    have htri1 := crNormOn_sub_triangle_of_contDiff hK_bar (hR_step_cd h)
      (contDiff_id.add (((contDiff_paramSympVecField hH_ridge_cd).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).const_smul h))
      ((contDiff_odeTimeFlow hg_reg' ht_Icc hth_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r)))
    have htri2 := crNormOn_sub_triangle_of_contDiff hK_bar
      (contDiff_id.add (((contDiff_paramSympVecField hH_ridge_cd).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).const_smul h))
      (contDiff_id.add (((contDiff_paramSympVecField hH₀).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).const_smul h))
      ((contDiff_odeTimeFlow hg_reg' ht_Icc hth_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r)))
    have hsum_eq1 : (fun x ↦ R_step h x - (x + h • paramSympVecField H_ridge x)) =
        fun x ↦ chainComp (fun i w ↦ w + h • g_ridge i w) x -
          (x + h • ∑ i : Fin M, g_ridge i x) :=
      funext fun x ↦ by rw [hR_step_eq h, ← congrFun hsum_vec x]
    have hsum_eq2 : (fun x ↦ (x + h • paramSympVecField H_ridge x) -
          (x + h • paramSympVecField H₀ x)) =
        fun x ↦ (x + h • ∑ i : Fin M, g_ridge i x) - (x + h • paramSympVecField H₀ x) :=
      funext fun x ↦ by rw [← congrFun hsum_vec x]
    have hsymm_eu : crNormOn r K_bar (fun x ↦ (x + h • paramSympVecField H₀ x) -
        odeTimeFlow Δt (fun p ↦ paramSympVecField H₀ p.1) (t + h) t x) =
        crNormOn r K_bar (fun x ↦ odeTimeFlow Δt (fun p ↦ paramSympVecField H₀ p.1) (t + h) t x -
          (x + h • paramSympVecField H₀ x)) := by
      have hneg : (fun x ↦ (x + h • paramSympVecField H₀ x) -
          odeTimeFlow Δt (fun p ↦ paramSympVecField H₀ p.1) (t + h) t x) =
          fun x ↦ -(odeTimeFlow Δt (fun p ↦ paramSympVecField H₀ p.1) (t + h) t x -
            (x + h • paramSympVecField H₀ x)) := funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
    dsimp only [id_eq] at htri1 htri2
    rw [hsum_eq1] at htri1
    rw [hsum_eq2, hsymm_eu] at htri2
    have hquad : (C_ch + C_eu) * h ^ 2 ≤ (δ / 2) * h := by
      calc (C_ch + C_eu) * h ^ 2 = ((C_ch + C_eu) * h) * h := by ring
        _ ≤ (δ / 2) * h := mul_le_mul_of_nonneg_right hKsub_err hh_pos.le
    linarith
  have hk_mul : (K_sub : ℝ) * h = Δt := mul_div_cancel₀ Δt (Nat.cast_pos.mpr hKsub_pos).ne'
  obtain ⟨_, _, hglobal_err⟩ := herr (fun _ _ ↦ R_step h) h δ hh_pos hKsub_dt hδ_pos.le hδ_max
    (fun _ _ ↦ (hR_step_cd h).contDiffOn) hdef_R K_sub hk_mul.le
  rw [hk_mul] at hglobal_err
  have hfactor : ∀ i : Fin M, ∃ (len_i : ℕ)
      (seg_i : Fin len_i → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l),
      (∀ j, seg_i j ∈ ParamLdeMapSet n l (r + 1) I) ∧
      chainComp seg_i =
        augRidgeHamStep (fun u ↦ h * (c i * Real.tanh u)) (a i) (b i) (wμ i) (d i) := fun i ↦
    exists_paramLdeMapSet_chainComp_eq_augRidgeHamStep I
      ((contDiff_const.mul (contDiff_const.mul ShallowNetwork.contDiff_tanh)).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (a i) (b i) (wμ i) (d i)
  choose len_i seg_i hseg_mem hseg_eq using hfactor
  obtain ⟨m₀, blocks₀, hblocks₀_mem, hblocks₀_eq⟩ :=
    exists_chainComp_flatten_of_mem (ParamLdeMapSet n l (r + 1) I) M len_i seg_i hseg_mem
  have hR_step_blocks : chainComp blocks₀ = R_step h := by
    rw [hblocks₀_eq]; congr 1; funext i; exact hseg_eq i
  obtain ⟨m, blocks, hblocks_mem, hblocks_eq⟩ := exists_chainComp_flatten_of_mem
    (ParamLdeMapSet n l (r + 1) I) K_sub (fun _ ↦ m₀) (fun _ ↦ blocks₀)
    (fun _ j ↦ hblocks₀_mem j)
  refine ⟨m, blocks, hblocks_mem, ?_⟩
  have hiter_eq : ∀ k : ℕ,
      chainComp (fun (_ : Fin k) ↦ chainComp blocks₀) = oneStepIter (fun _ _ ↦ R_step h) h k := by
    intro k; induction k with
    | zero => funext x; rfl
    | succ k ih_k =>
      funext x; rw [chainComp_succ, oneStepIter_succ]
      change chainComp blocks₀ (chainComp (fun _ : Fin k ↦ chainComp blocks₀) x) =
        R_step h (oneStepIter (fun _ _ ↦ R_step h) h k x)
      rw [congrFun ih_k x, hR_step_blocks]
  rw [hblocks_eq, hiter_eq K_sub]
  exact hglobal_err.trans_lt hCerr_δ_lt

end ParamLdeSplitting

end Papers.arxiv_2608_19688

end
end
