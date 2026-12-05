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
public import Papers.arxiv_2608_19688.LagrangeDAlembertFlow
public import Papers.arxiv_2608_19688.NeuralDensity
public import Papers.arxiv_2608_19688.OneStepErrorBounds

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Autonomous Symplectic Hamiltonian Flows and LDE Splitting Approximation

Autonomous symplectic Hamiltonian vector fields `sympHamVecField`, multi-stage explicit Euler
composition bounds `exists_crNormOn_chainComp_euler_sub_le`, uniform-in-`t₀` smooth spatial
cutoff localization `exists_cutoff_hamFlow_euler_sub_le`, and compact-set $C^r(K)$ approximation
of regular autonomous Hamiltonian flows by finite compositions of conservative LDE blocks
`exists_ldeMapSet_chainComp_hamFlow_sub_lt`.

## Main declarations

- **Symplectic Hamiltonian vector field**: `sympHamVecField`, `sympHamVecField_def`,
  `sympHamVecField_fst`, `sympHamVecField_snd`, `sympHamVecField_eq_forced`, `sympJCLM`,
  `norm_sympJCLM_le_one`, `sympHamVecField_eq_sympJCLM_fderiv`, `contDiffOn_sympHamVecField`,
  `contDiff_sympHamVecField`, `crNormOn_sympHamVecField_le`, `sympHamVecField_sub`,
  `sympHamVecField_sum`, `ridgeHamStep_eq_euler`.
- **Multi-stage Euler estimate & flattening**: `exists_crNormOn_chainComp_euler_sub_le`,
  `exists_chainComp_flatten_of_mem`.
- **Uniform-in-`t₀` cutoff flow & LDE splitting**: `isRegularGlobalOde_of_bounded_fderiv`,
  `exists_cutoff_hamFlow_euler_sub_le`, `exists_ldeMapSet_chainComp_hamFlow_sub_lt`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Section 3.3 (`\label{thm:Proposition on approximating phi by LDE}` and surrounding autonomous
  Hamiltonian splitting approximation on `T^*Q`): `sympHamVecField`, `ridgeHamStep_eq_euler`,
  `exists_crNormOn_chainComp_euler_sub_le`, `exists_cutoff_hamFlow_euler_sub_le`,
  `exists_ldeMapSet_chainComp_hamFlow_sub_lt`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

/-! ### 1. Autonomous Symplectic Hamiltonian Vector Field and Ridge Euler Identity -/

section SympHamVecField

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

/-- Autonomous symplectic Hamiltonian vector field
$X_{H_0}(q, p) = (\nabla_p H_0(q, p), -\nabla_q H_0(q, p))$ on `PhaseSpace n`. -/
@[expose] def sympHamVecField {n : ℕ} (H₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) : PhaseSpace n :=
  (gradVec (fun p ↦ H₀ (z.1, p)) z.2, -gradVec (fun q ↦ H₀ (q, z.2)) z.1)

theorem sympHamVecField_def {n : ℕ} (H₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    sympHamVecField H₀ z =
      (gradVec (fun p ↦ H₀ (z.1, p)) z.2, -gradVec (fun q ↦ H₀ (q, z.2)) z.1) := rfl

@[simp, grind =] theorem sympHamVecField_fst {n : ℕ} (H₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    (sympHamVecField H₀ z).1 = gradVec (fun p ↦ H₀ (z.1, p)) z.2 := rfl

@[simp, grind =] theorem sympHamVecField_snd {n : ℕ} (H₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    (sympHamVecField H₀ z).2 = -gradVec (fun q ↦ H₀ (q, z.2)) z.1 := rfl

/-- Compatibility of `sympHamVecField H₀` with unforced `forcedHamiltonianVecField`. -/
theorem sympHamVecField_eq_forced {n : ℕ} (H₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) (t : ℝ) :
    sympHamVecField H₀ z = forcedHamiltonianVecField (fun p ↦ H₀ p.1) 0 z t := by
  ext <;> simp [sympHamVecField_def, forcedHamiltonianVecField_def]

/-- Continuous linear symplectic operator mapping a phase-space covector `L : PhaseSpace n →L[ℝ] ℝ`
to `(∇_p L, -∇_q L) ∈ PhaseSpace n`. -/
noncomputable def sympJCLM (n : ℕ) : (PhaseSpace n →L[ℝ] ℝ) →L[ℝ] PhaseSpace n :=
  let projP : (PhaseSpace n →L[ℝ] ℝ) →L[ℝ] ConfigSpace n :=
    (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ (ConfigSpace n) (PhaseSpace n) ℝ
        |>.flip (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)))
  let projQ : (PhaseSpace n →L[ℝ] ℝ) →L[ℝ] ConfigSpace n :=
    (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ (ConfigSpace n) (PhaseSpace n) ℝ
        |>.flip (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)))
  projP.prod (-projQ)

private lemma norm_sympJCLM_apply_le {n : ℕ} (L : PhaseSpace n →L[ℝ] ℝ) :
    ‖sympJCLM n L‖ ≤ ‖L‖ := by
  let vP : ConfigSpace n :=
    (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
      (L.comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)))
  let vQ : ConfigSpace n :=
    (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
      (L.comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)))
  have hsymp : sympJCLM n L = (vP, -vQ) := by
    ext <;> simp [sympJCLM, vP, vQ]
  rw [hsymp, Prod.norm_def, norm_neg]
  refine max_le ?_ ?_
  · have hvP : ‖vP‖ = ‖L.comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n))‖ :=
      LinearIsometryEquiv.norm_map _ _
    rw [hvP]
    exact (L.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg L)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        simp [Prod.norm_def]))
  · have hvQ : ‖vQ‖ = ‖L.comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n))‖ :=
      LinearIsometryEquiv.norm_map _ _
    rw [hvQ]
    exact (L.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg L)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [Prod.norm_def]))

/-- Operator norm bound `‖sympJCLM n‖ ≤ 1`. -/
theorem norm_sympJCLM_le_one (n : ℕ) : ‖sympJCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦
    (norm_sympJCLM_apply_le L).trans_eq (one_mul ‖L‖).symm

/-- Representation `sympHamVecField H₀ z = sympJCLM n (fderiv ℝ H₀ z)` at any point where `H₀`
is differentiable. -/
theorem sympHamVecField_eq_sympJCLM_fderiv {n : ℕ} {H₀ : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hH₀ : DifferentiableAt ℝ H₀ z) :
    sympHamVecField H₀ z = sympJCLM n (fderiv ℝ H₀ z) := by
  have hp : fderiv ℝ (fun p ↦ H₀ (z.1, p)) z.2 =
      (fderiv ℝ H₀ z).comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)) := by
    have hin : HasFDerivAt (fun p : ConfigSpace n ↦ (z.1, p))
        (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact (hH₀.hasFDerivAt.comp z.2 hin).fderiv
  have hq : fderiv ℝ (fun q ↦ H₀ (q, z.2)) z.1 =
      (fderiv ℝ H₀ z).comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)) := by
    have hin : HasFDerivAt (fun q : ConfigSpace n ↦ (q, z.2))
        (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    exact (hH₀.hasFDerivAt.comp z.1 hin).fderiv
  ext i <;> simp [sympHamVecField_def, gradVec_def, hp, hq, sympJCLM]

/-- If `H₀` is $C^{r+2}$ on an open set `U`, then `sympHamVecField H₀` is $C^{r+1}$ on `U`. -/
theorem contDiffOn_sympHamVecField {n r : ℕ} {H₀ : PhaseSpace n → ℝ} {U : Set (PhaseSpace n)}
    (hU : IsOpen U) (hH₀ : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H₀ U) :
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (sympHamVecField H₀) U := by
  have heq : Set.EqOn (sympHamVecField H₀) (fun z ↦ sympJCLM n (fderiv ℝ H₀ z)) U := fun z hz ↦
    sympHamVecField_eq_sympJCLM_fderiv
      ((hH₀.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz))
  have hclm : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (fun z ↦ sympJCLM n (fderiv ℝ H₀ z)) U := by
    intro z hz
    have hfd : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞) (fderiv ℝ H₀) z :=
      (hH₀.contDiffAt (hU.mem_nhds hz)).fderiv_right (by norm_cast)
    exact ((sympJCLM n).contDiff.contDiffAt.comp z hfd).contDiffWithinAt
  exact hclm.congr heq

/-- If `H₀` is globally $C^{r+2}$, then `sympHamVecField H₀` is globally $C^{r+1}$. -/
theorem contDiff_sympHamVecField {n r : ℕ} {H₀ : PhaseSpace n → ℝ}
    (hH₀ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H₀) :
    ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (sympHamVecField H₀) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_sympHamVecField isOpen_univ hH₀.contDiffOn

/-- Compact-set derivative norm estimate
`crNormOn (r + 1) K (sympHamVecField H₀) ≤ crNormOn (r + 2) K H₀`. -/
theorem crNormOn_sympHamVecField_le {n r : ℕ} {H₀ : PhaseSpace n → ℝ} {K U : Set (PhaseSpace n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hH₀ : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H₀ U) :
    crNormOn (r + 1) K (sympHamVecField H₀) ≤ crNormOn (r + 2) K H₀ := by
  have hX : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (sympHamVecField H₀) U :=
    contDiffOn_sympHamVecField hU hH₀
  rw [crNormOn_le_iff hK (fun _ hl ↦ contOn_norm_iteratedFDeriv_open hU hKU hX hl)
    (crNormOn_nonneg (r + 2) K H₀)]
  intro l hl z hz
  have hev : sympHamVecField H₀ =ᶠ[𝓝 z] fun w ↦ sympJCLM n (fderiv ℝ H₀ w) := by
    filter_upwards [hU.mem_nhds (hKU hz)] with w hw
    exact sympHamVecField_eq_sympJCLM_fderiv
      ((hH₀.differentiableOn (by simp) w hw).differentiableAt (hU.mem_nhds hw))
  have hl_r1 : ((l + 1 : ℕ) : WithTop ℕ∞) ≤ ((r + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : l + 1 ≤ r + 2)
  have hfd_at : ContDiffAt ℝ (l : ℕ∞) (fderiv ℝ H₀) z :=
    (hH₀.contDiffAt (hU.mem_nhds (hKU hz))).fderiv_right hl_r1
  rw [iteratedFDeriv_eq_of_eventuallyEq hev l]
  change ‖iteratedFDeriv ℝ l ((sympJCLM n) ∘ fderiv ℝ H₀) z‖ ≤ _
  rw [(sympJCLM n).iteratedFDeriv_comp_left hfd_at le_rfl]
  have hcomp : ‖(sympJCLM n).compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ H₀) z)‖ ≤
      ‖sympJCLM n‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ H₀) z‖ :=
    ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  have hnorm_fd : ‖iteratedFDeriv ℝ l (fderiv ℝ H₀) z‖ = ‖iteratedFDeriv ℝ (l + 1) H₀ z‖ :=
    norm_iteratedFDeriv_fderiv
  have hpt : ‖iteratedFDeriv ℝ (l + 1) H₀ z‖ ≤ crNormOn (r + 2) K H₀ :=
    norm_iteratedFDeriv_le_crNormOn hK hU hKU hH₀ (by omega) hz
  calc ‖(sympJCLM n).compContinuousMultilinearMap (iteratedFDeriv ℝ l (fderiv ℝ H₀) z)‖
      ≤ ‖sympJCLM n‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ H₀) z‖ := hcomp
    _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1) H₀ z‖ := by
        rw [hnorm_fd]; exact mul_le_mul_of_nonneg_right (norm_sympJCLM_le_one n) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (l + 1) H₀ z‖ := one_mul _
    _ ≤ crNormOn (r + 2) K H₀ := hpt

/-- Difference linearity of `sympHamVecField` at points where `H₁` and `H₂` are differentiable. -/
theorem sympHamVecField_sub {n : ℕ} {H₁ H₂ : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (h₁ : DifferentiableAt ℝ H₁ z) (h₂ : DifferentiableAt ℝ H₂ z) :
    sympHamVecField (fun w ↦ H₁ w - H₂ w) z = sympHamVecField H₁ z - sympHamVecField H₂ z := by
  change sympHamVecField (H₁ - H₂) z = sympHamVecField H₁ z - sympHamVecField H₂ z
  rw [sympHamVecField_eq_sympJCLM_fderiv (h₁.sub h₂),
    sympHamVecField_eq_sympJCLM_fderiv h₁, sympHamVecField_eq_sympJCLM_fderiv h₂,
    fderiv_sub h₁ h₂, map_sub]

/-- Finite-sum linearity of `sympHamVecField` for differentiable Hamiltonians. -/
theorem sympHamVecField_sum {n : ℕ} {ι : Type*} (s : Finset ι) {H : ι → PhaseSpace n → ℝ}
    {z : PhaseSpace n} (hH : ∀ i ∈ s, DifferentiableAt ℝ (H i) z) :
    sympHamVecField (fun w ↦ ∑ i ∈ s, H i w) z = ∑ i ∈ s, sympHamVecField (H i) z := by
  have hsum_diff : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ s, H i w) z :=
    DifferentiableAt.fun_sum hH
  rw [sympHamVecField_eq_sympJCLM_fderiv hsum_diff, fderiv_fun_sum hH, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ (sympHamVecField_eq_sympJCLM_fderiv (hH i hi)).symm

private lemma gradVec_ridge_phase {n : ℕ} {ψ : ℝ → ℝ} (a w : ConfigSpace n) (d : ℝ)
    (hψ : DifferentiableAt ℝ ψ (⟪a, w⟫_ℝ + d)) :
    gradVec (fun u : ConfigSpace n ↦ ψ (⟪a, u⟫_ℝ + d)) w =
      deriv ψ (⟪a, w⟫_ℝ + d) • a := by
  have hlin : HasFDerivAt (fun u : ConfigSpace n ↦ ⟪a, u⟫_ℝ + d) (innerSL ℝ a) w :=
    (innerSL ℝ a).hasFDerivAt.add_const d
  have hcomp : HasFDerivAt (fun u : ConfigSpace n ↦ ψ (⟪a, u⟫_ℝ + d))
      (deriv ψ (⟪a, w⟫_ℝ + d) • innerSL ℝ a) w :=
    hψ.hasDerivAt.comp_hasFDerivAt w hlin
  rw [gradVec_def, hcomp.fderiv]
  apply (InnerProductSpace.toDual ℝ (ConfigSpace n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext v; simp

/-- **Ridge Euler identity**: for differentiable `ψ`, scaling by `h` turns `ridgeHamStep` into an
exact explicit Euler step for the ridge Hamiltonian `w ↦ ψ (⟪a, w.1⟫_ℝ + ⟪b, w.2⟫_ℝ + d)`. -/
theorem ridgeHamStep_eq_euler {n : ℕ} {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (h : ℝ) (a b : ConfigSpace n) (d : ℝ) (z : PhaseSpace n) :
    ridgeHamStep (fun u ↦ h * ψ u) a b d z =
      z + h • sympHamVecField (fun w ↦ ψ (⟪a, w.1⟫_ℝ + ⟪b, w.2⟫_ℝ + d)) z := by
  have hd_mul : deriv (fun u ↦ h * ψ u) (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) =
      h * deriv ψ (⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d) :=
    ((hψ _).hasDerivAt.const_mul h).deriv
  have hp_fun : (fun p : ConfigSpace n ↦ ψ (⟪a, z.1⟫_ℝ + ⟪b, p⟫_ℝ + d)) =
      fun p ↦ ψ (⟪b, p⟫_ℝ + (⟪a, z.1⟫_ℝ + d)) := funext fun p ↦ by ring_nf
  have hq_fun : (fun q : ConfigSpace n ↦ ψ (⟪a, q⟫_ℝ + ⟪b, z.2⟫_ℝ + d)) =
      fun q ↦ ψ (⟪a, q⟫_ℝ + (⟪b, z.2⟫_ℝ + d)) := funext fun q ↦ by ring_nf
  refine Prod.ext ?_ ?_
  · simp only [ridgeHamStep_fst, Prod.fst_add, Prod.smul_fst, sympHamVecField_fst, hd_mul]
    rw [hp_fun, gradVec_ridge_phase b z.2 (⟪a, z.1⟫_ℝ + d) (hψ _)]
    have harg : ⟪b, z.2⟫_ℝ + (⟪a, z.1⟫_ℝ + d) = ⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d := by ring
    rw [harg, smul_smul]
  · simp only [ridgeHamStep_snd, Prod.snd_add, Prod.smul_snd, sympHamVecField_snd, hd_mul]
    rw [hq_fun, gradVec_ridge_phase a z.1 (⟪b, z.2⟫_ℝ + d) (hψ _)]
    have harg : ⟪a, z.1⟫_ℝ + (⟪b, z.2⟫_ℝ + d) = ⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ + d := by ring
    rw [harg, smul_neg, smul_smul, sub_eq_add_neg]

end SympHamVecField

/-! ### 2. Multi-Stage Euler Composition Estimate and Chain Flattening -/

section ChainEulerAndFlatten

private lemma segment_mem_cthickening_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {y₁ y₂ : E} (hy₂ : y₂ ∈ S) (hdist : ‖y₁ - y₂‖ ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) • y₂ + θ • y₁ ∈ Metric.cthickening 1 S := by
  have hd : dist ((1 - θ) • y₂ + θ • y₁) y₂ ≤ 1 := by
    rw [dist_eq_norm, show (1 - θ) • y₂ + θ • y₁ - y₂ = θ • (y₁ - y₂) by module,
      norm_smul, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hdist
  refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hy₂).trans ?_)
  simpa [edist_dist] using ENNReal.ofReal_le_ofReal hd

/-- **Multi-stage Euler composition error bound**: composing `M` explicit Euler steps
`w ↦ w + h • g i w` agrees with the summed Euler step `z ↦ z + h • ∑ i, g i z` up to `O(h^2)`
in `crNormOn r K`. -/
theorem exists_crNormOn_chainComp_euler_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (r M : ℕ) {K : Set E} (hK : IsCompact K) (g : Fin M → E → E)
    (hg : ∀ i : Fin M, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (g i)) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, |h| ≤ h₀ →
      crNormOn r K (fun z ↦ chainComp (fun i w ↦ w + h • g i w) z -
        (z + h • ∑ i : Fin M, g i z)) ≤ C * h ^ 2 := by
  induction M with
  | zero =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun h _ ↦ ?_⟩
    have heq : (fun z : E ↦ chainComp (fun (i : Fin 0) w ↦ w + h • g i w) z -
        (z + h • ∑ i : Fin 0, g i z)) = (0 : E → E) := funext fun z ↦ by
      simp [chainComp_zero]
    rw [heq, crNormOn_zero]
    positivity
  | succ M ih =>
    let g_init : Fin M → E → E := Fin.init g
    have hg_init : ∀ i : Fin M, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (g_init i) :=
      fun i ↦ hg i.castSucc
    obtain ⟨C₀, h₀', hC₀, hh₀', ih_bound⟩ := ih g_init hg_init
    let g_last : E → E := g (Fin.last M)
    have hg_last : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) g_last := hg (Fin.last M)
    let K₁ : Set E := Metric.cthickening 1 K
    let V₁ : Set E := Metric.thickening 2 K
    have hK₁ : IsCompact K₁ := hK.cthickening
    have hV₁ : IsOpen V₁ := Metric.isOpen_thickening
    have hKV₁ : K₁ ⊆ V₁ :=
      Metric.cthickening_subset_thickening (δ₁ := ⟨1, zero_le_one⟩) one_lt_two K
    let S_init : E → E := fun z ↦ ∑ i : Fin M, g_init i z
    have hS_init_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) S_init :=
      ContDiff.sum fun i _ ↦ hg_init i
    let B_S : ℝ := crNormOn r K S_init
    have hBS_nn : 0 ≤ B_S := crNormOn_nonneg r K S_init
    let B_id : ℝ := crNormOn r K (id : E → E)
    have hBid_nn : 0 ≤ B_id := crNormOn_nonneg r K id
    let B₁ : ℝ := B_id + 1
    have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; linarith
    let Bg : ℝ := crNormOn (r + 1) K₁ g_last
    have hBg_nn : 0 ≤ Bg := crNormOn_nonneg (r + 1) K₁ g_last
    let L_c : ℝ := crCompDiffConst r Bg B₁ B_id
    have hLc_nn : 0 ≤ L_c := crCompDiffConst_nonneg r hBg_nn hB₁_pos.le hBid_nn
    let h₁ : ℝ := min h₀' (min 1 (1 / (C₀ + B_S + 1)))
    have hh₁ : 0 < h₁ := by
      have : 0 < C₀ + B_S + 1 := by linarith
      positivity
    let C : ℝ := C₀ + L_c * (C₀ + B_S)
    have hC_pos : 0 < C := by
      have : 0 ≤ L_c * (C₀ + B_S) := mul_nonneg hLc_nn (by linarith)
      linarith
    refine ⟨C, h₁, hC_pos, hh₁, fun h hh ↦ ?_⟩
    have hh₀_le : |h| ≤ h₀' := hh.trans (min_le_left _ _)
    have hh_one : |h| ≤ 1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh_den : |h| ≤ 1 / (C₀ + B_S + 1) :=
      hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    let Φ_init : E → E := chainComp (fun i w ↦ w + h • g_init i w)
    have hΦ_init_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Φ_init := by
      have hcomp_cd : ∀ k (f : Fin k → E → E),
          (∀ i : Fin k, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (f i)) →
          ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (chainComp (fun i w ↦ w + h • f i w)) := by
        intro k
        induction k with
        | zero =>
          intro f _
          have hid : chainComp (fun (i : Fin 0) w ↦ w + h • f i w) = id := funext fun _ ↦ rfl
          rw [hid]
          exact contDiff_id
        | succ k ih_k =>
          intro f hf
          have hstep : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun w ↦ w + h • f (Fin.last k) w) :=
            contDiff_id.add ((hf (Fin.last k)).const_smul h)
          exact hstep.comp (ih_k (Fin.init f) (fun i ↦ hf i.castSucc))
      exact hcomp_cd M g_init hg_init
    have hΦ_init_r : ContDiff ℝ (r : ℕ∞) Φ_init :=
      hΦ_init_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hS_init_r : ContDiff ℝ (r : ℕ∞) S_init :=
      hS_init_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hih := ih_bound h hh₀_le
    have hrem_tri : crNormOn r K (fun z ↦ Φ_init z - z) ≤ C₀ * h ^ 2 + |h| * B_S := by
      have hsub_add : (fun z ↦ Φ_init z - z) =
          fun z ↦ (Φ_init z - (z + h • S_init z)) + (fun z ↦ h • S_init z) z := by
        ext z; abel
      rw [hsub_add]
      have hsmul_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ h • S_init z) := hS_init_r.const_smul h
      have hdiff_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ Φ_init z - (z + h • S_init z)) :=
        hΦ_init_r.sub (contDiff_id.add hsmul_cd)
      have hadd := crNormOn_add_le_of_contDiff hK hdiff_cd hsmul_cd
      have hsmul_norm : crNormOn r K (fun z ↦ h • S_init z) ≤ |h| * B_S := by
        rw [crNormOn_le_iff hK (fun _ hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
          (Set.subset_univ K) hsmul_cd.contDiffOn hl) (mul_nonneg (abs_nonneg h) hBS_nn)]
        intro l hl x hx
        have hsmul_eq : (fun z ↦ h • S_init z) = h • S_init := rfl
        rw [hsmul_eq, iteratedFDeriv_const_smul_apply
          ((hS_init_r.of_le (by exact_mod_cast hl)).contDiffAt), norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_le_crNormOn_of_contDiff hK hS_init_r hl hx) (abs_nonneg h)
      exact hadd.trans (add_le_add hih hsmul_norm)
    have hrem_le_h : crNormOn r K (fun z ↦ Φ_init z - z) ≤ (C₀ + B_S) * |h| := by
      have hsq : h ^ 2 ≤ |h| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg h, hh_one]
      calc crNormOn r K (fun z ↦ Φ_init z - z)
          ≤ C₀ * h ^ 2 + |h| * B_S := hrem_tri
        _ ≤ C₀ * |h| + |h| * B_S := by
            gcongr
        _ = (C₀ + B_S) * |h| := by ring
    have hrem_le_one : crNormOn r K (fun z ↦ Φ_init z - z) ≤ 1 := by
      have hden_pos : 0 < C₀ + B_S + 1 := by linarith
      have hmul : (C₀ + B_S) * |h| ≤ (C₀ + B_S) * (1 / (C₀ + B_S + 1)) :=
        mul_le_mul_of_nonneg_left hh_den (by linarith)
      have hle1 : (C₀ + B_S) * (1 / (C₀ + B_S + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one hden_pos]
        linarith
      exact hrem_le_h.trans (hmul.trans hle1)
    have hseg : ∀ z ∈ K, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • id z + θ • Φ_init z ∈ K₁ := by
      intro z hz θ hθ
      have hpt : ‖Φ_init z - z‖ ≤ 1 := by
        have h0 := norm_iteratedFDeriv_le_crNormOn_of_contDiff hK
          (hΦ_init_r.sub contDiff_id) (Nat.zero_le r) hz
        rw [norm_iteratedFDeriv_zero] at h0
        exact h0.trans hrem_le_one
      exact segment_mem_cthickening_one hz hpt hθ
    have hB1 : crNormOn r K Φ_init ≤ B₁ := by
      have hadd := crNormOn_add_le_of_contDiff hK contDiff_id (hΦ_init_r.sub contDiff_id)
      rw [show (fun x ↦ id x + (Φ_init x - id x)) = Φ_init from funext fun z ↦ by simp] at hadd
      have hsub_eq : (fun x ↦ Φ_init x - id x) = fun z ↦ Φ_init z - z := rfl
      rw [hsub_eq] at hadd
      dsimp only [B₁]
      linarith [hrem_le_one]
    have hcomp_diff := crNormOn_comp_sub_le hK isOpen_univ (Set.subset_univ K)
      hK₁ hV₁ hKV₁ hseg hΦ_init_r.contDiffOn contDiff_id.contDiffOn hg_last.contDiffOn
      hBg_nn le_rfl hB₁_pos.le hB1 hBid_nn le_rfl
    have hg_diff_bound : crNormOn r K (fun z ↦ h • (g_last (Φ_init z) - g_last z)) ≤
        L_c * (C₀ + B_S) * h ^ 2 := by
      have hg_diff_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ g_last (Φ_init z) - g_last z) :=
        ((hg_last.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp hΦ_init_r).sub
          (hg_last.of_le (Nat.cast_le.mpr (Nat.le_succ r)))
      have hsm_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ h • (g_last (Φ_init z) - g_last z)) :=
        hg_diff_cd.const_smul h
      have hsm_norm : crNormOn r K (fun z ↦ h • (g_last (Φ_init z) - g_last z)) ≤
          |h| * crNormOn r K (fun z ↦ g_last (Φ_init z) - g_last z) := by
        rw [crNormOn_le_iff hK (fun _ hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
          (Set.subset_univ K) hsm_cd.contDiffOn hl)
          (mul_nonneg (abs_nonneg h) (crNormOn_nonneg r K _))]
        intro l hl x hx
        change ‖iteratedFDeriv ℝ l (h • (fun z ↦ g_last (Φ_init z) - g_last z)) x‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply
          ((hg_diff_cd.of_le (by exact_mod_cast hl)).contDiffAt), norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_le_crNormOn_of_contDiff hK hg_diff_cd hl hx) (abs_nonneg h)
      have hmul_comp : |h| * crNormOn r K (fun z ↦ g_last (Φ_init z) - g_last z) ≤
          |h| * (L_c * ((C₀ + B_S) * |h|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
        exact hcomp_diff.trans (mul_le_mul_of_nonneg_left hrem_le_h hLc_nn)
      refine hsm_norm.trans (hmul_comp.trans_eq ?_)
      rw [← sq_abs]; ring
    have hsplit : (fun z ↦ chainComp (fun i w ↦ w + h • g i w) z -
          (z + h • ∑ i : Fin (M + 1), g i z)) =
        fun z ↦ (Φ_init z - (z + h • S_init z)) + h • (g_last (Φ_init z) - g_last z) := by
      ext z
      have hchain : chainComp (fun i w ↦ w + h • g i w) z =
          Φ_init z + h • g_last (Φ_init z) := by
        rw [chainComp_succ]
        rfl
      have hsum : ∑ i : Fin (M + 1), g i z = S_init z + g_last z :=
        Fin.sum_univ_castSucc (fun i ↦ g i z)
      rw [hchain, hsum]
      simp only [smul_add, smul_sub]
      abel
    rw [hsplit]
    have hterm1_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ Φ_init z - (z + h • S_init z)) :=
      hΦ_init_r.sub (contDiff_id.add (hS_init_r.const_smul h))
    have hterm2_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ h • (g_last (Φ_init z) - g_last z)) :=
      (((hg_last.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp hΦ_init_r).sub
        (hg_last.of_le (Nat.cast_le.mpr (Nat.le_succ r)))).const_smul h
    have hadd := crNormOn_add_le_of_contDiff hK hterm1_cd hterm2_cd
    exact hadd.trans ((add_le_add hih hg_diff_bound).trans_eq (by dsimp only [C]; ring))

/-- Flattening a sequence of `N` chains whose segments all lie in `P` into a single `m`-stage
chain with blocks in `P`. -/
theorem exists_chainComp_flatten_of_mem {α : Type*} (P : Set (α → α)) (N : ℕ)
    (len : Fin N → ℕ) (segs : ∀ k : Fin N, Fin (len k) → α → α)
    (hmem : ∀ k i, segs k i ∈ P) :
    ∃ (m : ℕ) (blocks : Fin m → α → α),
      (∀ i : Fin m, blocks i ∈ P) ∧
      chainComp blocks = chainComp (fun k : Fin N ↦ chainComp (segs k)) := by
  induction N with
  | zero =>
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    funext x; rfl
  | succ N ih =>
    obtain ⟨m₀, blocks₀, hmem₀, heq₀⟩ :=
      ih (Fin.init len) (fun k ↦ segs k.castSucc) (fun k i ↦ hmem k.castSucc i)
    refine ⟨m₀ + len (Fin.last N), Fin.append blocks₀ (segs (Fin.last N)), ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
      · rw [Fin.append_left]; exact hmem₀ j
      · rw [Fin.append_right]; exact hmem (Fin.last N) k
    · funext x
      rw [chainComp_append, heq₀, chainComp_succ]
      rfl

end ChainEulerAndFlatten

/-! ### 3. Uniform-in-`t₀` Cutoff Hamiltonian Flow and LDE Splitting Approximation -/

section CutoffAndLdeSplitting

/-- Any globally $C^{r+1}$ autonomous vector field with globally bounded Fréchet derivative defines
a regular global ODE on `[0, T]` for every `T > 0`. -/
theorem isRegularGlobalOde_of_bounded_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} {T : ℝ} (hT : 0 < T) {V : E → E}
    (hV : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) V) (hL : ∃ L : ℝ, ∀ x : E, ‖fderiv ℝ V x‖ ≤ L) :
    IsRegularGlobalOde r T (fun p : E × ℝ ↦ V p.1) := by
  obtain ⟨L, hL_bound⟩ := hL
  refine ⟨hT, (hV.comp contDiff_fst).contDiffOn, fun x₀ t₀ ht₀ ↦ ?_⟩
  let K_lip : ℝ := max L 0
  have hV_diff : Differentiable ℝ V := hV.differentiable (by simp)
  have hF_lip : ∀ τ ∈ Set.Icc 0 T, ∀ x y : E, ‖V x - V y‖ ≤ K_lip * ‖x - y‖ := fun _ _ x y ↦ by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hV_diff z) (fun z _ ↦ ?_)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    exact (hL_bound z).trans (le_max_left L 0)
  have hF_cont : ContinuousOn (Function.uncurry fun (_ : ℝ) (y : E) ↦ V y)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (hV.continuous.comp continuous_snd).continuousOn
  refine ⟨ODE.nonautFlow (fun _ y ↦ V y) 0 T t₀ x₀,
    ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip x₀,
    ODE.nonautFlow_init _ ht₀ x₀,
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_cont hF_lip x₀ ht⟩

private lemma exists_radius_of_compact_phaseSpace {n : ℕ} {S : Set (PhaseSpace n)}
    (hS : IsCompact S) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ S, ‖phaseToConfigEquiv n z‖ < R := by
  obtain ⟨R₀, hR₀⟩ := hS.isBounded.subset_ball (0 : PhaseSpace n)
  let c : ℝ := ‖(phaseToConfigEquiv n : PhaseSpace n →L[ℝ] ConfigSpace (n + n))‖
  refine ⟨max 1 (c * max R₀ 1 + 1), le_max_left 1 _, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ < max R₀ 1 := by
    have hlt : dist z 0 < R₀ := hR₀ hz
    rw [dist_zero_right] at hlt
    exact lt_of_lt_of_le hlt (le_max_left R₀ 1)
  have h1 : ‖phaseToConfigEquiv n z‖ ≤ c * ‖z‖ :=
    (phaseToConfigEquiv n : PhaseSpace n →L[ℝ] ConfigSpace (n + n)).le_opNorm z
  have h2 : c * ‖z‖ ≤ c * max R₀ 1 :=
    mul_le_mul_of_nonneg_left hz_norm.le (norm_nonneg _)
  exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le (lt_add_one _) (le_max_right 1 _))

private lemma eq_tau_map_of_mem_Icc {T t₀ : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Icc 0 T) :
    ∃ u₀ ∈ Set.Icc 0 (Real.pi / 2), T * Real.sin u₀ ^ 2 = t₀ := by
  let s : ℝ := Real.sqrt (t₀ / T)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le_one : s ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact div_le_one_of_le₀ ht₀.2 hT.le
  let u₀ : ℝ := Real.arcsin s
  have hu₀_mem : u₀ ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr hs_nn, Real.arcsin_le_pi_div_two s⟩
  refine ⟨u₀, hu₀_mem, ?_⟩
  rw [Real.sin_arcsin (by linarith) hs_le_one, Real.sq_sqrt (div_nonneg ht₀.1 hT.le),
    mul_div_cancel₀ t₀ hT.ne']

/-- **Uniform-in-`t₀` smooth spatial cutoff Hamiltonian flow and Euler remainder bound**:
given $H \in C^{r+2}(\mathbb{R}^{2n} \times [0, T])$ and compact $S \subset \mathbb{R}^{2n}$,
produces a globally $C^{r+2}$ family `H_cut t₀` agreeing with `H (·, t₀)` near `S` with global
regular flows on `[0, 1]` and `[0, h]` and an $O(h^2)$ Euler error uniform in `t₀ ∈ [0, T]`. -/
theorem exists_cutoff_hamFlow_euler_sub_le {n r : ℕ} {T : ℝ} (hT : 0 < T)
    {H : PhaseSpace n × ℝ → ℝ} (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T))
    {S : Set (PhaseSpace n)} (hS : IsCompact S) :
    ∃ (H_cut : ℝ → PhaseSpace n → ℝ) (C_cut : ℝ),
      0 < C_cut ∧
      (∀ t₀ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (H_cut t₀)) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ z ∈ S,
        sympHamVecField (H_cut t₀) z = forcedHamiltonianVecField H 0 z t₀) ∧
      (∀ t₀ ∈ Set.Icc 0 T, IsRegularGlobalOde r 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1)) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h →
        IsRegularGlobalOde r h (fun p ↦ sympHamVecField (H_cut t₀) p.1)) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h → h ≤ 1 →
        crNormOn r S (fun z ↦ odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z -
          (z + h • forcedHamiltonianVecField H 0 z t₀)) ≤ C_cut * h ^ 2) ∧
      (∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h → h ≤ 1 →
        crNormOn r S (fun z ↦ odeTimeFlow h (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z -
          (z + h • forcedHamiltonianVecField H 0 z t₀)) ≤ C_cut * h ^ 2) := by
  obtain ⟨R, hR1, hRS⟩ := exists_radius_of_compact_phaseSpace hS
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let b_real : ContDiffBump (0 : ℝ) := ⟨2 * R ^ 2, 3 * R ^ 2, by positivity, by nlinarith⟩
  let χ : PhaseSpace n → ℝ := fun z ↦ b_real (‖phaseToConfigEquiv n z‖ ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    b_real.contDiff.comp ((phaseToConfigEquiv n).contDiff.norm_sq ℝ)
  have hχ_one_open : ∀ z, ‖phaseToConfigEquiv n z‖ ^ 2 < 2 * R ^ 2 → χ z = 1 := fun z hz ↦ by
    refine b_real.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    exact hz.le
  let W_S : Set (PhaseSpace n) := { z | ‖phaseToConfigEquiv n z‖ ^ 2 < 2 * R ^ 2 }
  have hW_S_open : IsOpen W_S :=
    isOpen_lt ((continuous_norm.comp (phaseToConfigEquiv n).continuous).pow 2) continuous_const
  have hS_sub_WS : S ⊆ W_S := fun z hz ↦ by
    have hlt := hRS z hz
    have hsq : ‖phaseToConfigEquiv n z‖ ^ 2 < R ^ 2 := by
      nlinarith [norm_nonneg (phaseToConfigEquiv n z)]
    change ‖phaseToConfigEquiv n z‖ ^ 2 < 2 * R ^ 2
    nlinarith
  let K_χ : Set (PhaseSpace n) :=
    (phaseToConfigEquiv n) ⁻¹' Metric.closedBall 0 (Real.sqrt (3 * R ^ 2))
  have hK_χ : IsCompact K_χ :=
    (phaseToConfigEquiv n).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hχ_zero_out : ∀ z ∉ K_χ, χ z = 0 := fun z hz ↦ by
    refine b_real.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    have hnot : ¬ ‖phaseToConfigEquiv n z‖ ≤ Real.sqrt (3 * R ^ 2) := by
      simpa [K_χ, Metric.mem_closedBall, dist_zero_right] using hz
    have hlt : Real.sqrt (3 * R ^ 2) < ‖phaseToConfigEquiv n z‖ := lt_of_not_ge hnot
    have hsq_le : 3 * R ^ 2 ≤ ‖phaseToConfigEquiv n z‖ ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (3 * R ^ 2) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt (show 0 ≤ 3 * R ^ 2 by positivity)]
    exact hsq_le
  let H_cut : ℝ → PhaseSpace n → ℝ := fun t₀ z ↦ χ z * H (z, t₀)
  have hH_cut_cd : ∀ t₀ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (H_cut t₀) := by
    intro t₀ ht₀
    have hH_slice : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (fun z : PhaseSpace n ↦ H (z, t₀)) := by
      rw [← contDiffOn_univ]
      exact hH.comp ((contDiff_id.prodMk (contDiff_const (c := t₀))).of_le le_top).contDiffOn
        fun z _ ↦ ⟨trivial, ht₀⟩
    exact (hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).mul hH_slice
  have hH_cut_vec : ∀ t₀ ∈ Set.Icc 0 T, ∀ z ∈ S,
      sympHamVecField (H_cut t₀) z = forcedHamiltonianVecField H 0 z t₀ := by
    intro t₀ _ z hz
    have hp : (fun p : ConfigSpace n ↦ H_cut t₀ (z.1, p)) =ᶠ[𝓝 z.2]
        fun p ↦ H ((z.1, p), t₀) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW_S_open.mem_nhds (hS_sub_WS hz))] with p hp
      simp [H_cut, hχ_one_open (z.1, p) hp]
    have hq : (fun q : ConfigSpace n ↦ H_cut t₀ (q, z.2)) =ᶠ[𝓝 z.1]
        fun q ↦ H ((q, z.2), t₀) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hW_S_open.mem_nhds (hS_sub_WS hz))] with q hq
      simp [H_cut, hχ_one_open (q, z.2) hq]
    ext <;> simp [sympHamVecField_def, forcedHamiltonianVecField_def, gradVec_def,
      hp.fderiv_eq, hq.fderiv_eq]
  have hX_bdd : ∀ t₀ ∈ Set.Icc 0 T,
      ∃ L : ℝ, ∀ z : PhaseSpace n, ‖fderiv ℝ (sympHamVecField (H_cut t₀)) z‖ ≤ L := by
    intro t₀ ht₀
    have hX_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (sympHamVecField (H_cut t₀)) :=
      contDiff_sympHamVecField (hH_cut_cd t₀ ht₀)
    obtain ⟨B, hB⟩ := hK_χ.exists_bound_of_continuousOn
      ((continuous_norm.comp (hX_cd.continuous_fderiv (by simp))).continuousOn)
    refine ⟨max B 0, fun z ↦ ?_⟩
    by_cases hz : z ∈ K_χ
    · exact (by simpa using hB z hz : ‖fderiv ℝ (sympHamVecField (H_cut t₀)) z‖ ≤ B).trans
        (le_max_left B 0)
    · have hev : sympHamVecField (H_cut t₀) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK_χ.isClosed.isOpen_compl.mem_nhds hz] with w hw
        have hp : (fun p : ConfigSpace n ↦ H_cut t₀ (w.1, p)) =ᶠ[𝓝 w.2] 0 := by
          filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (hK_χ.isClosed.isOpen_compl.mem_nhds hw)] with p hp
          simp [H_cut, hχ_zero_out (w.1, p) hp]
        have hq : (fun q : ConfigSpace n ↦ H_cut t₀ (q, w.2)) =ᶠ[𝓝 w.1] 0 := by
          filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (hK_χ.isClosed.isOpen_compl.mem_nhds hw)] with q hq
          simp [H_cut, hχ_zero_out (q, w.2) hq]
        ext <;> simp [sympHamVecField_def, gradVec_def, hp.fderiv_eq, hq.fderiv_eq]
      rw [hev.fderiv_eq, fderiv_zero]
      simp [le_max_right B 0]
  have hreg_1 : ∀ t₀ ∈ Set.Icc 0 T,
      IsRegularGlobalOde r 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) := fun t₀ ht₀ ↦
    isRegularGlobalOde_of_bounded_fderiv zero_lt_one (contDiff_sympHamVecField (hH_cut_cd t₀ ht₀))
      (hX_bdd t₀ ht₀)
  have hreg_h : ∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h →
      IsRegularGlobalOde r h (fun p ↦ sympHamVecField (H_cut t₀) p.1) := fun t₀ ht₀ h hh ↦
    isRegularGlobalOde_of_bounded_fderiv hh (contDiff_sympHamVecField (hH_cut_cd t₀ ht₀))
      (hX_bdd t₀ ht₀)
  let τ_map : ℝ → ℝ := fun u ↦ T * Real.sin u ^ 2
  have hτ_cd : ContDiff ℝ ∞ τ_map :=
    contDiff_const.mul (Real.contDiff_sin.pow 2)
  have hτ_mem : ∀ u : ℝ, τ_map u ∈ Set.Icc 0 T := fun u ↦ by
    refine ⟨mul_nonneg hT.le (sq_nonneg _), ?_⟩
    have hsq : Real.sin u ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_sin_le_one u
    nlinarith
  let H_cut_u : PhaseSpace n × ℝ → ℝ := fun (z, u) ↦ χ z * H (z, τ_map u)
  have hH_cut_u_cd : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H_cut_u := by
    rw [← contDiffOn_univ]
    have hH_comp : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞)
        (fun p : PhaseSpace n × ℝ ↦ H (p.1, τ_map p.2)) Set.univ :=
      hH.comp ((contDiff_fst.prodMk (hτ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        |>.comp contDiff_snd))).contDiffOn fun p _ ↦ ⟨trivial, hτ_mem p.2⟩
    exact ((hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_fst).contDiffOn.mul
      hH_comp
  let b_u : ContDiffBump (Real.pi / 4) :=
    ⟨Real.pi / 4, Real.pi / 2, by positivity, by linarith [Real.pi_pos]⟩
  have hbu_one : ∀ u ∈ Set.Icc 0 (Real.pi / 2), b_u u = 1 := fun u hu ↦ by
    refine b_u.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hrIn : b_u.rIn = Real.pi / 4 := rfl
    rw [hrIn]
    constructor <;> linarith [hu.1, hu.2]
  let G_aug : (PhaseSpace n × ℝ) × ℝ → PhaseSpace n × ℝ :=
    fun p ↦ (b_u p.1.2 • sympHamVecField (fun w ↦ H_cut_u (w, p.1.2)) p.1.1, 0)
  have hG_aug_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) G_aug := by
    let F_u : PhaseSpace n × ℝ → PhaseSpace n := fun q ↦
      sympHamVecField (fun w ↦ H_cut_u (w, q.2)) q.1
    have hF_u_eq : F_u = fun q ↦
        sympJCLM n ((fderiv ℝ H_cut_u q).comp
          (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ)) := by
      funext q
      have hin : HasFDerivAt (fun w : PhaseSpace n ↦ (w, q.2))
          (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ) q.1 :=
        (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      have hslice_comp : HasFDerivAt (H_cut_u ∘ fun w : PhaseSpace n ↦ (w, q.2))
          ((fderiv ℝ H_cut_u q).comp (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ)) q.1 :=
        (hH_cut_u_cd.differentiable (by simp) q).hasFDerivAt.comp q.1 hin
      have hslice_fd : fderiv ℝ (fun w ↦ H_cut_u (w, q.2)) q.1 =
          (fderiv ℝ H_cut_u q).comp (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ) :=
        hslice_comp.fderiv
      have hslice_diff : DifferentiableAt ℝ (fun w ↦ H_cut_u (w, q.2)) q.1 :=
        hslice_comp.differentiableAt
      rw [show F_u q = sympHamVecField (fun w ↦ H_cut_u (w, q.2)) q.1 from rfl,
        sympHamVecField_eq_sympJCLM_fderiv hslice_diff, hslice_fd]
    have hF_u_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) F_u := by
      rw [hF_u_eq]
      have hcompL : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun q : PhaseSpace n × ℝ ↦
          (fderiv ℝ H_cut_u q).comp (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ)) :=
        ((ContinuousLinearMap.compL ℝ (PhaseSpace n) (PhaseSpace n × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ)).contDiff.comp
            (hH_cut_u_cd.fderiv_right (by norm_cast))
      exact (sympJCLM n).contDiff.comp hcompL
    have hbu_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun p : (PhaseSpace n × ℝ) × ℝ ↦ b_u p.1.2) :=
      (b_u.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_snd.comp contDiff_fst)
    exact (hbu_cd.smul (hF_u_cd.comp contDiff_fst)).prodMk contDiff_const
  have hG_aug_bdd : ∃ L : ℝ, ∀ x : PhaseSpace n × ℝ,
      ‖fderiv ℝ (fun x ↦ G_aug (x, 0)) x‖ ≤ L := by
    let K_aug : Set (PhaseSpace n × ℝ) := K_χ ×ˢ Metric.closedBall (Real.pi / 4) (Real.pi / 2)
    have hK_aug : IsCompact K_aug := hK_χ.prod (isCompact_closedBall _ _)
    have hG0_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun x : PhaseSpace n × ℝ ↦ G_aug (x, 0)) :=
      hG_aug_cd.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨B, hB⟩ := hK_aug.exists_bound_of_continuousOn
      ((continuous_norm.comp (hG0_cd.continuous_fderiv (by simp))).continuousOn)
    refine ⟨max B 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ K_aug
    · exact (by simpa using hB x hx : ‖fderiv ℝ (fun x ↦ G_aug (x, 0)) x‖ ≤ B).trans
        (le_max_left B 0)
    · have hev : (fun y : PhaseSpace n × ℝ ↦ G_aug (y, 0)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_aug.isClosed.isOpen_compl.mem_nhds hx] with y hy
        by_cases hy1 : y.1 ∈ K_χ
        · have hy2 : y.2 ∉ Metric.closedBall (Real.pi / 4) (Real.pi / 2) := fun h2 ↦
            hy ⟨hy1, h2⟩
          have hgt : Real.pi / 2 < dist y.2 (Real.pi / 4) :=
            lt_of_not_ge (mt Metric.mem_closedBall.mpr hy2)
          have hbu0 : b_u y.2 = 0 := b_u.zero_of_le_dist hgt.le
          simp [G_aug, hbu0]
        · have hp : (fun p ↦ H_cut_u ((y.1.1, p), y.2)) =ᶠ[𝓝 y.1.2] 0 := by
            filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
              (hK_χ.isClosed.isOpen_compl.mem_nhds hy1)] with p hp
            simp [H_cut_u, hχ_zero_out (y.1.1, p) hp]
          have hq : (fun q ↦ H_cut_u ((q, y.1.2), y.2)) =ᶠ[𝓝 y.1.1] 0 := by
            filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
              (hK_χ.isClosed.isOpen_compl.mem_nhds hy1)] with q hq
            simp [H_cut_u, hχ_zero_out (q, y.1.2) hq]
          have hX0 : sympHamVecField (fun w ↦ H_cut_u (w, y.2)) y.1 = 0 := by
            ext <;> simp [sympHamVecField_def, gradVec_def, hp.fderiv_eq, hq.fderiv_eq]
          simp [G_aug, hX0]
      rw [hev.fderiv_eq, fderiv_zero]
      simp [le_max_right B 0]
  have hG_reg : IsRegularGlobalOde r 1 G_aug := by
    simpa [G_aug] using isRegularGlobalOde_of_bounded_fderiv zero_lt_one
      (hG_aug_cd.comp (contDiff_id.prodMk contDiff_const)) hG_aug_bdd
  let S_aug : Set (PhaseSpace n × ℝ) := S ×ˢ Set.Icc 0 (Real.pi / 2)
  have hS_aug : IsCompact S_aug := hS.prod isCompact_Icc
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := exists_crNormOn_odeTimeFlow_sub_euler_le hG_reg hS_aug
  have hflow_aug_eq : ∀ {t₀ : ℝ}, t₀ ∈ Set.Icc 0 T → ∀ {u₀ : ℝ}, u₀ ∈ Set.Icc 0 (Real.pi / 2) →
      τ_map u₀ = t₀ → ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ z : PhaseSpace n,
        (odeTimeFlow 1 G_aug h 0 (z, u₀)).1 =
          odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z := by
    intro t₀ ht₀ u₀ hu₀ hτu₀ h hh0 hh1 z
    let γ₁ : ℝ → PhaseSpace n := fun s ↦
      odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) s 0 z
    let γ : ℝ → PhaseSpace n × ℝ := fun s ↦ (γ₁ s, u₀)
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
      (continuousOn_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one) z).prodMk
        continuousOn_const
    have hγ_init : γ 0 = (z, u₀) := by
      simp [γ, γ₁]
    have hH_u_eq : (fun w ↦ H_cut_u (w, u₀)) = H_cut t₀ := by
      funext w; dsimp only [H_cut_u, H_cut]; rw [hτu₀]
    have hγ_deriv : ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt γ (G_aug (γ t, t)) (Set.Icc 0 1) t := by
      intro t ht
      have h1 := hasDerivWithinAt_odeTimeFlow (hreg_1 t₀ ht₀)
        (Set.left_mem_Icc.mpr zero_le_one) z ht
      have h2 : HasDerivWithinAt (fun _ : ℝ ↦ u₀) (0 : ℝ) (Set.Icc 0 1) t :=
        hasDerivWithinAt_const t _ u₀
      have hG_eq : (sympHamVecField (H_cut t₀) (γ₁ t), (0 : ℝ)) = G_aug (γ t, t) := by
        simp [G_aug, γ, hbu_one u₀ hu₀, hH_u_eq]
      rw [← hG_eq]
      exact h1.prodMk h2
    have hflow := odeTimeFlow_eq_of_traj hG_reg (Set.left_mem_Icc.mpr zero_le_one)
      hγ_cont hγ_init hγ_deriv h ⟨hh0.le, hh1⟩
    exact congrArg Prod.fst hflow
  have hflow_h_eq : ∀ {t₀ : ℝ}, t₀ ∈ Set.Icc 0 T → ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ z : PhaseSpace n,
      odeTimeFlow h (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z =
        odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z := by
    intro t₀ ht₀ h hh0 hh1 z
    let γ : ℝ → PhaseSpace n := fun s ↦ odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) s 0 z
    have hγ_cont : ContinuousOn γ (Set.Icc 0 h) :=
      (continuousOn_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one) z).mono
        (Set.Icc_subset_Icc_right hh1)
    have hγ_init : γ 0 = z :=
      odeTimeFlow_self 1 _ (Set.left_mem_Icc.mpr zero_le_one) z
    have hγ_deriv : ∀ t ∈ Set.Icc 0 h,
        HasDerivWithinAt γ (sympHamVecField (H_cut t₀) (γ t)) (Set.Icc 0 h) t := fun t ht ↦
      (hasDerivWithinAt_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one) z
        (Set.Icc_subset_Icc_right hh1 ht)).mono (Set.Icc_subset_Icc_right hh1)
    exact odeTimeFlow_eq_of_traj (hreg_h t₀ ht₀ h hh0) (Set.left_mem_Icc.mpr hh0.le)
      hγ_cont hγ_init hγ_deriv h (Set.right_mem_Icc.mpr hh0.le)
  have hbound_1 : ∀ t₀ ∈ Set.Icc 0 T, ∀ h : ℝ, 0 < h → h ≤ 1 →
      crNormOn r S (fun z ↦ odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z -
        (z + h • forcedHamiltonianVecField H 0 z t₀)) ≤ C_cut * h ^ 2 := by
    intro t₀ ht₀ h hh0 hh1
    obtain ⟨u₀, hu₀, hτu₀⟩ := eq_tau_map_of_mem_Icc hT ht₀
    let π₁ : (PhaseSpace n × ℝ) →L[ℝ] PhaseSpace n :=
      ContinuousLinearMap.fst ℝ (PhaseSpace n) ℝ
    have hπ₁_norm : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      simp [π₁, Prod.norm_def]
    let R_aug : PhaseSpace n × ℝ → PhaseSpace n × ℝ := fun p ↦
      odeTimeFlow 1 G_aug h 0 p - (p + h • G_aug (p, 0))
    have hR_aug_smooth : ContDiff ℝ (r : ℕ∞) R_aug := by
      have hf :=
        (contDiff_odeTimeFlow hG_reg (Set.left_mem_Icc.mpr zero_le_one) ⟨hh0.le, hh1⟩).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))
      have hg0 : ContDiff ℝ (r : ℕ∞) (fun p : PhaseSpace n × ℝ ↦ G_aug (p, 0)) :=
        (hG_aug_cd.comp (contDiff_id.prodMk contDiff_const)).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))
      exact hf.sub (contDiff_id.add (hg0.const_smul h))
    have hR_aug_bound : crNormOn r S_aug R_aug ≤ C_cut * h ^ 2 := by
      have hsub := hC_cut h hh0.le hh1 0 ⟨le_rfl, by linarith⟩
      simpa only [zero_add] using hsub
    let R_z : PhaseSpace n → PhaseSpace n := fun z ↦
      odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z -
        (z + h • forcedHamiltonianVecField H 0 z t₀)
    have hRz_smooth : ContDiff ℝ (r : ℕ∞) R_z := by
      have hf := (contDiff_odeTimeFlow (hreg_1 t₀ ht₀) (Set.left_mem_Icc.mpr zero_le_one)
        ⟨hh0.le, hh1⟩).of_le (Nat.cast_le.mpr (Nat.le_succ r))
      have hX_univ : ContDiff ℝ (r : ℕ∞)
          (fun z : PhaseSpace n ↦ forcedHamiltonianVecField H 0 z t₀) := by
        rw [← contDiffOn_univ]
        have hf_on := contDiffOn_forcedHamiltonianVecField hT hH
          (contDiffOn_const : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
            (0 : PhaseSpace n × ℝ → ConfigSpace n) _)
        exact (hf_on.comp (contDiff_id.prodMk (contDiff_const (c := t₀))).contDiffOn
          fun z _ ↦ ⟨trivial, ht₀⟩).of_le (Nat.cast_le.mpr (Nat.le_succ r))
      exact hf.sub (contDiff_id.add (hX_univ.const_smul h))
    rw [crNormOn_le_iff hS (fun _ hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
      (Set.subset_univ S) hRz_smooth.contDiffOn hl) (mul_nonneg hC_cut_pos.le (sq_nonneg h))]
    intro l hl z hz
    let R_z_loc : PhaseSpace n → PhaseSpace n := fun w ↦ π₁ (R_aug (w, u₀))
    have hev_loc : R_z =ᶠ[𝓝 z] R_z_loc := by
      filter_upwards [hW_S_open.mem_nhds (hS_sub_WS hz)] with w hw
      have hX_loc : sympHamVecField (H_cut t₀) w = forcedHamiltonianVecField H 0 w t₀ := by
        have hp : (fun p ↦ H_cut t₀ (w.1, p)) =ᶠ[𝓝 w.2] fun p ↦ H ((w.1, p), t₀) := by
          filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (hW_S_open.mem_nhds hw)] with p hp
          simp [H_cut, hχ_one_open (w.1, p) hp]
        have hq : (fun q ↦ H_cut t₀ (q, w.2)) =ᶠ[𝓝 w.1] fun q ↦ H ((q, w.2), t₀) := by
          filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (hW_S_open.mem_nhds hw)] with q hq
          simp [H_cut, hχ_one_open (q, w.2) hq]
        ext <;> simp [sympHamVecField_def, gradVec_def, forcedHamiltonianVecField_def,
          hp.fderiv_eq, hq.fderiv_eq]
      have hH_u_eq : (fun y ↦ H_cut_u (y, u₀)) = H_cut t₀ := by
        funext y; dsimp only [H_cut_u, H_cut, τ_map]; rw [hτu₀]
      have h1 := hflow_aug_eq ht₀ hu₀ hτu₀ hh0 hh1 w
      have hG_val : G_aug ((w, u₀), 0) = (forcedHamiltonianVecField H 0 w t₀, 0) := by
        simp [G_aug, hbu_one u₀ hu₀, hH_u_eq, hX_loc]
      change odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 w -
          (w + h • forcedHamiltonianVecField H 0 w t₀) =
        (odeTimeFlow 1 G_aug h 0 (w, u₀) - ((w, u₀) + h • G_aug ((w, u₀), 0))).1
      rw [hG_val, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, h1]
    rw [iteratedFDeriv_eq_of_eventuallyEq hev_loc l]
    let ι₁ : PhaseSpace n →L[ℝ] PhaseSpace n × ℝ :=
      ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ
    have hι₁_norm : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [ι₁, Prod.norm_def]
    have hshift : (fun w ↦ R_aug (w, u₀)) = (fun p ↦ R_aug ((0, u₀) + p)) ∘ ι₁ := by
      funext w; simp [ι₁]
    have hR_aug_shift : ContDiff ℝ (r : ℕ∞) (fun p : PhaseSpace n × ℝ ↦ R_aug ((0, u₀) + p)) :=
      hR_aug_smooth.comp (contDiff_const.add contDiff_id)
    have hR_loc_eq : R_z_loc = (π₁ ∘ fun w ↦ R_aug (w, u₀)) := rfl
    have hl_cd : ContDiffAt ℝ (l : ℕ∞) (fun w ↦ R_aug (w, u₀)) z :=
      (hR_aug_smooth.of_le (by exact_mod_cast hl)).contDiffAt.comp z
        (contDiff_id.prodMk contDiff_const).contDiffAt
    rw [hR_loc_eq, π₁.iteratedFDeriv_comp_left hl_cd le_rfl]
    have hnorm_π :
        ‖π₁.compContinuousMultilinearMap (iteratedFDeriv ℝ l (fun w ↦ R_aug (w, u₀)) z)‖ ≤
          ‖iteratedFDeriv ℝ l (fun w ↦ R_aug (w, u₀)) z‖ := by
      refine (π₁.norm_compContinuousMultilinearMap_le _).trans ?_
      simpa using mul_le_mul_of_nonneg_right hπ₁_norm (norm_nonneg _)
    have hnorm_ι : ‖iteratedFDeriv ℝ l (fun w ↦ R_aug (w, u₀)) z‖ ≤
        ‖iteratedFDeriv ℝ l R_aug (z, u₀)‖ := by
      rw [hshift]
      have hclm := ι₁.iteratedFDeriv_comp_right hR_aug_shift z (by exact_mod_cast hl)
      rw [hclm, iteratedFDeriv_comp_add_left]
      have hle := (iteratedFDeriv ℝ l R_aug ((0, u₀) + ι₁ z)).norm_compContinuousLinearMap_le
        (fun _ : Fin l ↦ ι₁)
      have hprod_le : (∏ _i : Fin l, ‖ι₁‖) ≤ 1 := by
        simpa using pow_le_one₀ (norm_nonneg ι₁) hι₁_norm
      have hpt_eq : (0, u₀) + ι₁ z = (z, u₀) := by ext <;> simp [ι₁]
      rw [hpt_eq] at hle ⊢
      exact hle.trans (by simpa using mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
    have hpt_aug : ‖iteratedFDeriv ℝ l R_aug (z, u₀)‖ ≤ C_cut * h ^ 2 :=
      (norm_iteratedFDeriv_le_crNormOn_of_contDiff hS_aug hR_aug_smooth hl ⟨hz, hu₀⟩).trans
        hR_aug_bound
    exact hnorm_π.trans (hnorm_ι.trans hpt_aug)
  refine ⟨H_cut, C_cut, hC_cut_pos, hH_cut_cd, hH_cut_vec, hreg_1, hreg_h, hbound_1,
    fun t₀ ht₀ h hh0 hh1 ↦ ?_⟩
  have hcongr : (fun z ↦ odeTimeFlow h (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z -
      (z + h • forcedHamiltonianVecField H 0 z t₀)) =
      fun z ↦ odeTimeFlow 1 (fun p ↦ sympHamVecField (H_cut t₀) p.1) h 0 z -
        (z + h • forcedHamiltonianVecField H 0 z t₀) := funext fun z ↦ by
    rw [hflow_h_eq ht₀ hh0 hh1 z]
  rw [hcongr]
  exact hbound_1 t₀ ht₀ h hh0 hh1

/-- **Proposition on approximating autonomous Hamiltonian flows by LDE blocks**: every global
$C^{r+1}$ time-`Δt` flow of a globally $C^{r+2}$ Hamiltonian `H₀` can be approximated in
`crNormOn r K` to any `ε > 0` by a finite composition of conservative blocks in
`LdeMapSet n (r + 1)`. -/
theorem exists_ldeMapSet_chainComp_hamFlow_sub_lt {n r : ℕ} {H₀ : PhaseSpace n → ℝ}
    (hH₀ : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H₀) {Δt : ℝ} (hΔt : 0 < Δt)
    (hg_reg : IsRegularGlobalOde r Δt (fun p ↦ sympHamVecField H₀ p.1))
    {K : Set (PhaseSpace n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (blocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, blocks i ∈ LdeMapSet n (r + 1)) ∧
      crNormOn r K (fun z ↦ chainComp blocks z -
        odeTimeFlow Δt (fun p ↦ sympHamVecField H₀ p.1) Δt 0 z) < ε := by
  obtain ⟨K_bar, U_bar, C_err, δ_max, hK_bar, hU_bar, _, hKbar_Ubar, hCerr, hδmax, _, herr⟩ :=
    crNormOn_oneStep_error_of_defect hg_reg hK
  let δ : ℝ := min δ_max (ε / (2 * C_err))
  have hδ_pos : 0 < δ := lt_min hδmax (div_pos hε (by positivity))
  have hδ_max : δ ≤ δ_max := min_le_left _ _
  have hCerr_δ_lt : C_err * δ < ε := by
    have hle : C_err * δ ≤ C_err * (ε / (2 * C_err)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hCerr.le
    have heq : C_err * (ε / (2 * C_err)) = ε / 2 := by
      field_simp [hCerr.ne']
    linarith
  obtain ⟨M, c, d, a, b, hH_approx⟩ :=
    exists_tanh_ridge_sum_hamiltonian_approx hU_bar hK_bar hKbar_Ubar hH₀.contDiffOn
      (half_pos hδ_pos)
  let H_ridge : PhaseSpace n → ℝ := fun z ↦
    ∑ i : Fin M, c i * Real.tanh (⟪a i, z.1⟫_ℝ + ⟪b i, z.2⟫_ℝ + d i)
  let g_ridge : Fin M → PhaseSpace n → PhaseSpace n := fun i z ↦
    sympHamVecField (fun w ↦ c i * Real.tanh (⟪a i, w.1⟫_ℝ + ⟪b i, w.2⟫_ℝ + d i)) z
  have hterm_cd (i : Fin M) : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞)
      (fun w : PhaseSpace n ↦ c i * Real.tanh (⟪a i, w.1⟫_ℝ + ⟪b i, w.2⟫_ℝ + d i)) :=
    contDiff_const.mul ((ShallowNetwork.contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      ((((contDiff_const.inner ℝ contDiff_fst).add
        (contDiff_const.inner ℝ contDiff_snd)).add contDiff_const).of_le
          (WithTop.coe_le_coe.mpr le_top)))
  have hH_ridge_cd : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H_ridge :=
    ContDiff.sum fun i _ ↦ hterm_cd i
  have hg_ridge_cd (i : Fin M) : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (g_ridge i) :=
    contDiff_sympHamVecField (hterm_cd i)
  have hsum_vec : (fun z : PhaseSpace n ↦ ∑ i : Fin M, g_ridge i z) = sympHamVecField H_ridge := by
    funext z
    rw [← sympHamVecField_sum Finset.univ fun i _ ↦ (hterm_cd i).differentiable (by simp) z]
  have hX_approx : crNormOn r K_bar (fun z ↦ sympHamVecField H_ridge z - sympHamVecField H₀ z) <
      δ / 2 := by
    have hdiff_eq : (fun z ↦ sympHamVecField H_ridge z - sympHamVecField H₀ z) =
        sympHamVecField (fun z ↦ H_ridge z - H₀ z) := funext fun z ↦
      (sympHamVecField_sub (hH_ridge_cd.differentiable (by simp) z)
        (hH₀.differentiable (by simp) z)).symm
    have hsymm : crNormOn (r + 2) K_bar (fun z ↦ H_ridge z - H₀ z) =
        crNormOn (r + 2) K_bar (fun z ↦ H₀ z - H_ridge z) := by
      have hneg : (fun z ↦ H_ridge z - H₀ z) = fun z ↦ -(H₀ z - H_ridge z) :=
        funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
    rw [hdiff_eq]
    calc crNormOn r K_bar (sympHamVecField (fun z ↦ H_ridge z - H₀ z))
        ≤ crNormOn (r + 1) K_bar (sympHamVecField (fun z ↦ H_ridge z - H₀ z)) :=
          crNormOn_mono_order (Nat.le_succ r) K_bar _
      _ ≤ crNormOn (r + 2) K_bar (fun z ↦ H_ridge z - H₀ z) :=
          crNormOn_sympHamVecField_le hK_bar hU_bar hKbar_Ubar
            (hH_ridge_cd.sub hH₀).contDiffOn
      _ = crNormOn (r + 2) K_bar (fun z ↦ H₀ z - H_ridge z) := hsymm
      _ < δ / 2 := hH_approx
  obtain ⟨C_ch, h₀, hCch_pos, hh₀_pos, hch_bound⟩ :=
    exists_crNormOn_chainComp_euler_sub_le r M hK_bar g_ridge hg_ridge_cd
  obtain ⟨C_eu, hCeu_pos, heu_bound⟩ := exists_crNormOn_odeTimeFlow_sub_euler_le hg_reg hK_bar
  let R_step (h : ℝ) : PhaseSpace n → PhaseSpace n :=
    chainComp (fun i : Fin M ↦ ridgeHamStep (fun u ↦ h * (c i * Real.tanh u)) (a i) (b i) (d i))
  have hR_step_eq (h : ℝ) : R_step h = chainComp (fun i w ↦ w + h • g_ridge i w) := by
    dsimp only [R_step]
    congr 1; funext i z
    have hψ_diff : Differentiable ℝ (fun u ↦ c i * Real.tanh u) :=
      (ShallowNetwork.contDiff_tanh.differentiable (by simp)).const_mul (c i)
    exact ridgeHamStep_eq_euler hψ_diff h (a i) (b i) (d i) z
  have hR_step_cd (h : ℝ) : ContDiff ℝ (r : ℕ∞) (R_step h) := by
    have hgo : ∀ (k : ℕ) (bs : Fin k → PhaseSpace n → PhaseSpace n),
        (∀ i : Fin k, ContDiff ℝ (r : ℕ∞) (bs i)) → ContDiff ℝ (r : ℕ∞) (chainComp bs) := by
      intro k bs hbs
      induction k with
      | zero =>
        have hid : chainComp bs = id := funext fun _ ↦ rfl
        rw [hid]
        exact contDiff_id
      | succ k ih =>
        rw [show chainComp bs = bs (Fin.last k) ∘ chainComp (Fin.init bs) from
          funext fun _ ↦ chainComp_succ bs _]
        exact (hbs (Fin.last k)).comp (ih (Fin.init bs) fun i ↦ hbs i.castSucc)
    exact hgo M _ fun i ↦ contDiff_ridgeHamStep
      ((contDiff_const.mul (contDiff_const.mul ShallowNetwork.contDiff_tanh)).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (a i) (b i) (d i)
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
    · have hk1 : Δt / h₀ ≤ K_sub := (le_max_left _ _).trans hKsub_gt.le
      have hk2 : Δt ≤ (K_sub : ℝ) * h₀ := (div_le_iff₀ hh₀_pos).mp hk1
      exact (div_le_iff₀ hK_real).mpr (by linarith)
    · exact div_le_self hΔt.le (by exact_mod_cast Nat.succ_le_of_lt hKsub_pos)
    · have hk_ge : (2 * (C_ch + C_eu) * Δt) / δ ≤ K_sub :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hKsub_gt.le
      rw [mul_div_assoc', div_le_iff₀ hK_real]
      have hk_mul : 2 * (C_ch + C_eu) * Δt ≤ (K_sub : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hk_ge
      linarith
  let h : ℝ := Δt / (K_sub : ℝ)
  have hh_pos : 0 < h := div_pos hΔt (Nat.cast_pos.mpr hKsub_pos)
  have hdef_R : ∀ t ∈ Set.Icc 0 (Δt - h),
      crNormOn r K_bar (fun z ↦ R_step h z -
        odeTimeFlow Δt (fun p ↦ sympHamVecField H₀ p.1) (t + h) t z) ≤ δ * h := by
    intro t ht
    have hKsub_ge_one : (1 : ℝ) ≤ (K_sub : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hKsub_pos
    have h_le_dt : h ≤ Δt := div_le_self hΔt.le hKsub_ge_one
    have ht0 : 0 ≤ t := ht.1
    have hth_le : t + h ≤ Δt := by linarith [ht.2]
    have ht_Icc : t ∈ Set.Icc 0 Δt := ⟨ht0, by linarith [ht.2, hh_pos]⟩
    have hth_Icc : t + h ∈ Set.Icc 0 Δt := ⟨by linarith [ht0, hh_pos], hth_le⟩
    have heu_h := heu_bound h hh_pos.le hKsub_dt t ht
    have hch_h := hch_bound h (by rw [abs_of_pos hh_pos]; exact hKsub_h0)
    have hX_h : crNormOn r K_bar
        (fun z ↦ (z + h • ∑ i : Fin M, g_ridge i z) - (z + h • sympHamVecField H₀ z)) ≤
        (δ / 2) * h := by
      have hsub_eq : (fun z ↦ (z + h • ∑ i : Fin M, g_ridge i z) - (z + h • sympHamVecField H₀ z)) =
          fun z ↦ h • (sympHamVecField H_ridge z - sympHamVecField H₀ z) := funext fun z ↦ by
        rw [← congrFun hsum_vec z, smul_sub]
        abel
      have hdiff_cd :
          ContDiff ℝ (r : ℕ∞) (fun z ↦ sympHamVecField H_ridge z - sympHamVecField H₀ z) :=
        ((contDiff_sympHamVecField hH_ridge_cd).sub (contDiff_sympHamVecField hH₀)).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))
      have hsm_cd : ContDiff ℝ (r : ℕ∞)
          (fun z ↦ h • (sympHamVecField H_ridge z - sympHamVecField H₀ z)) :=
        hdiff_cd.const_smul h
      rw [hsub_eq, crNormOn_le_iff hK_bar (fun _ hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
        (Set.subset_univ K_bar) hsm_cd.contDiffOn hl) (mul_nonneg (half_pos hδ_pos).le hh_pos.le)]
      intro l hl z hz
      change
        ‖iteratedFDeriv ℝ l (h • fun w ↦ sympHamVecField H_ridge w - sympHamVecField H₀ w) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply ((hdiff_cd.of_le (by exact_mod_cast hl)).contDiffAt),
        norm_smul, Real.norm_of_nonneg hh_pos.le, mul_comm h]
      exact mul_le_mul_of_nonneg_right
        ((norm_iteratedFDeriv_le_crNormOn_of_contDiff hK_bar hdiff_cd hl hz).trans hX_approx.le)
        hh_pos.le
    have htri1 := crNormOn_sub_triangle_of_contDiff hK_bar (hR_step_cd h)
      (contDiff_id.add (((contDiff_sympHamVecField hH_ridge_cd).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).const_smul h))
      ((contDiff_odeTimeFlow hg_reg ht_Icc hth_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r)))
    have htri2 := crNormOn_sub_triangle_of_contDiff hK_bar
      (contDiff_id.add (((contDiff_sympHamVecField hH_ridge_cd).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).const_smul h))
      (contDiff_id.add (((contDiff_sympHamVecField hH₀).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).const_smul h))
      ((contDiff_odeTimeFlow hg_reg ht_Icc hth_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r)))
    have hsum_eq1 : (fun z ↦ R_step h z - (z + h • sympHamVecField H_ridge z)) =
        fun z ↦ chainComp (fun i w ↦ w + h • g_ridge i w) z - (z + h • ∑ i : Fin M, g_ridge i z) :=
      funext fun z ↦ by rw [hR_step_eq h, ← congrFun hsum_vec z]
    have hsum_eq2 : (fun z ↦ (z + h • sympHamVecField H_ridge z) - (z + h • sympHamVecField H₀ z)) =
        fun z ↦ (z + h • ∑ i : Fin M, g_ridge i z) - (z + h • sympHamVecField H₀ z) :=
      funext fun z ↦ by rw [← congrFun hsum_vec z]
    have hsymm_eu : crNormOn r K_bar (fun z ↦ (z + h • sympHamVecField H₀ z) -
        odeTimeFlow Δt (fun p ↦ sympHamVecField H₀ p.1) (t + h) t z) =
        crNormOn r K_bar (fun z ↦ odeTimeFlow Δt (fun p ↦ sympHamVecField H₀ p.1) (t + h) t z -
          (z + h • sympHamVecField H₀ z)) := by
      have hneg : (fun z ↦ (z + h • sympHamVecField H₀ z) -
          odeTimeFlow Δt (fun p ↦ sympHamVecField H₀ p.1) (t + h) t z) =
          fun z ↦ -(odeTimeFlow Δt (fun p ↦ sympHamVecField H₀ p.1) (t + h) t z -
            (z + h • sympHamVecField H₀ z)) := funext fun _ ↦ (neg_sub _ _).symm
      rw [hneg, crNormOn_neg]
    dsimp only [id_eq] at htri1 htri2
    rw [hsum_eq1] at htri1
    rw [hsum_eq2, hsymm_eu] at htri2
    have hcomb : crNormOn r K_bar (fun z ↦ R_step h z -
        odeTimeFlow Δt (fun p ↦ sympHamVecField H₀ p.1) (t + h) t z) ≤
        (C_ch + C_eu) * h ^ 2 + (δ / 2) * h := by
      linarith
    have hquad : (C_ch + C_eu) * h ^ 2 ≤ (δ / 2) * h := by
      calc (C_ch + C_eu) * h ^ 2 = ((C_ch + C_eu) * h) * h := by ring
        _ ≤ (δ / 2) * h := mul_le_mul_of_nonneg_right hKsub_err hh_pos.le
    linarith
  have hk_mul : (K_sub : ℝ) * h = Δt := mul_div_cancel₀ Δt (Nat.cast_pos.mpr hKsub_pos).ne'
  obtain ⟨_, _, hglobal_err⟩ := herr (fun _ _ ↦ R_step h) h δ hh_pos hKsub_dt hδ_pos.le hδ_max
    (fun _ _ ↦ (hR_step_cd h).contDiffOn) hdef_R K_sub hk_mul.le
  rw [hk_mul] at hglobal_err
  have hfactor : ∀ i : Fin M, ∃ (len_i : ℕ) (seg_i : Fin len_i → PhaseSpace n → PhaseSpace n),
      (∀ j, seg_i j ∈ LdeMapSet n (r + 1)) ∧
      chainComp seg_i = ridgeHamStep (fun u ↦ h * (c i * Real.tanh u)) (a i) (b i) (d i) := fun i ↦
    exists_ldeMapSet_chainComp_eq_ridgeHamStep
      ((contDiff_const.mul (contDiff_const.mul ShallowNetwork.contDiff_tanh)).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (a i) (b i) (d i)
  choose len_i seg_i hseg_mem hseg_eq using hfactor
  obtain ⟨m₀, blocks₀, hblocks₀_mem, hblocks₀_eq⟩ :=
    exists_chainComp_flatten_of_mem (LdeMapSet n (r + 1)) M len_i seg_i hseg_mem
  have hR_step_blocks : chainComp blocks₀ = R_step h := by
    rw [hblocks₀_eq]
    congr 1; funext i; exact hseg_eq i
  have hiter_blocks : ∃ (m : ℕ) (blocks : Fin m → PhaseSpace n → PhaseSpace n),
      (∀ i : Fin m, blocks i ∈ LdeMapSet n (r + 1)) ∧
      chainComp blocks = oneStepIter (fun _ _ ↦ R_step h) h K_sub := by
    obtain ⟨m, blocks, hmem, heq⟩ := exists_chainComp_flatten_of_mem (LdeMapSet n (r + 1))
      K_sub (fun _ ↦ m₀) (fun _ ↦ blocks₀) (fun _ j ↦ hblocks₀_mem j)
    refine ⟨m, blocks, hmem, ?_⟩
    rw [heq]
    have hiter_eq : ∀ k : ℕ,
        chainComp (fun (_ : Fin k) ↦ chainComp blocks₀) = oneStepIter (fun _ _ ↦ R_step h) h k := by
      intro k
      induction k with
      | zero => funext z; rfl
      | succ k ih_k =>
        funext z
        rw [chainComp_succ, oneStepIter_succ]
        change chainComp blocks₀ (chainComp (fun _ : Fin k ↦ chainComp blocks₀) z) =
          R_step h (oneStepIter (fun _ _ ↦ R_step h) h k z)
        rw [congrFun ih_k z, hR_step_blocks]
    exact hiter_eq K_sub
  obtain ⟨m, blocks, hblocks_mem, hblocks_eq⟩ := hiter_blocks
  refine ⟨m, blocks, hblocks_mem, ?_⟩
  rw [hblocks_eq]
  exact hglobal_err.trans_lt hCerr_δ_lt

end CutoffAndLdeSplitting

end Papers.arxiv_2608_19688

end
end
