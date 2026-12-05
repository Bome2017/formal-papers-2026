module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import PaperLib.Analysis.Spectral.RieszProjection.FinitePole
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Ruelle--Pollicott Spectral Blocks and Poisson Correctors in `L²_μ`

This module formalizes Section 2.1 of Chekroun and Lucarini (`arXiv:2609.02614v1`), developing
the `L²_μ` Hilbert-space setting for Markov semigroups and Ruelle--Pollicott (RP) spectral blocks:

1. **Expectation, centering, and bilinear `L²_μ` pairing**: `l2Mean`, `centeringProj` (`Π₀`),
   `centeredObs` (`f^c = f - μ(f)1`), `CenteredSubspace` (`L²_{μ,0}`), and `pairL2` (`μ(f g)`),
   including the Cauchy--Schwarz bound `‖pairL2 μ f g‖ ≤ ‖f‖ * ‖g‖`.
2. **RP spectral block exponentials and generalized inverses**: `rpBlockExp`, `rpBlockInverse`,
   the exponential time-integral identity `timeIntegral_exp_mul_div_factorial`, and the block
   inverse relation `K (rpBlockInverse K λ m x) = Π_λ x`.
3. **RP semigroup block decomposition and Poisson correctors**: `RPWindow`, `poissonCorrector`
   (`u_f = -∫₀^∞ P_t f^c dt`), `poissonCorrector_apply_generator` (`K u_f = f^c`),
   `l2Mean_poissonCorrector` (`μ(u_f) = 0`), `poissonCorrector_rp_expansion`,
   `poissonRemainder` (`ℛ_N^{(0)}`), and the `L²_μ` remainder bound `(M_N / ε_N) ‖f^c‖`.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti TauCeti.Contour TauCeti.Semigroups
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section FinsetHelpers

private lemma finset_sum_induction {ι α F : Type*} [AddCommMonoid F] (P : (α → F) → Prop)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v)) (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, P (f i)) : P (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun a ↦ ∑ _ ∈ (∅ : Finset ι), f _ a) = 0 from funext fun _ ↦ Finset.sum_empty]
    exact h0
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = f i + fun a ↦ ∑ j ∈ s, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [hsum]
    exact hadd _ _ (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum {ι α F : Type*} [TopologicalSpace α] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) :=
  finset_sum_induction Continuous continuous_const (fun _ _ hu hv ↦ hu.add hv) s hf

private lemma tendsto_finset_sum {ι α F : Type*} {l : Filter α} [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] (s : Finset ι) {f : ι → α → F} {g : ι → F}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun a ↦ ∑ i ∈ s, f i a) t μ :=
  finset_sum_induction (fun u ↦ IntegrableOn u t μ) (integrableOn_zero)
    (fun _ _ hu hv ↦ hu.add hv) s hf

private lemma integral_finset_sum {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ := by
      simpa only [← integrableOn_univ] using
        integrableOn_finset_sum s (fun j hj ↦ (h2 j hj).integrableOn)
    simpa only [Finset.sum_insert hi] using
      (MeasureTheory.integral_add h1 hsum).trans (by rw [ih h2])

end FinsetHelpers

section L2Setting

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise complex conjugate of an `Lp ℂ 2 μ` element. -/
private def conjLp (μ : Measure α) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (Lp.memLp f).star.toLp

private lemma coeFn_conjLp (μ : Measure α) (f : Lp ℂ 2 μ) :
    (conjLp μ f : α → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ (f x) :=
  (Lp.memLp f).star.coeFn_toLp

private lemma norm_conjLp (μ : Measure α) (f : Lp ℂ 2 μ) :
    ‖conjLp μ f‖ = ‖f‖ := by
  have h1 : (fun x : α ↦ ‖(conjLp μ f : α → ℂ) x‖) =ᵐ[μ] fun x : α ↦ ‖(f : α → ℂ) x‖ := by
    filter_upwards [coeFn_conjLp μ f] with x hx
    rw [hx, Complex.norm_conj]
  rw [Lp.norm_def, Lp.norm_def,
    ← MeasureTheory.eLpNorm_norm _ (Lp.aestronglyMeasurable (conjLp μ f)),
    ← MeasureTheory.eLpNorm_norm _ (Lp.aestronglyMeasurable f),
    MeasureTheory.eLpNorm_congr_ae h1]

/-- **Stationary expectation functional `μ(f) = ∫ f dμ`** on `Lp ℂ 2 μ` for a probability measure.
-/
def l2Mean (μ : Measure α) [IsProbabilityMeasure μ] : Lp ℂ 2 μ →L[ℂ] ℂ :=
  innerSL ℂ (Lp.const 2 μ (1 : ℂ))

/-- Unfolding lemma for `l2Mean`. -/
theorem l2Mean_def (μ : Measure α) [IsProbabilityMeasure μ] :
    l2Mean μ = innerSL ℂ (Lp.const 2 μ (1 : ℂ)) := by
  rw [l2Mean]

/-- Integral evaluation `l2Mean μ f = ∫ x, f x ∂μ`. -/
theorem l2Mean_apply (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    l2Mean μ f = ∫ x, f x ∂μ := by
  rw [l2Mean_def, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with x hx
  rw [hx]
  simp

/-- On constant functions, `l2Mean μ (Lp.const 2 μ c) = c`. -/
@[simp, grind =]
theorem l2Mean_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℂ) :
    l2Mean μ (Lp.const 2 μ c) = c := by
  rw [l2Mean_apply]
  have heq : (fun x : α ↦ (Lp.const 2 μ c : α → ℂ) x) =ᵐ[μ] fun _ ↦ c :=
    Lp.coeFn_const 2 μ c
  rw [integral_congr_ae heq, integral_const]
  simp [measureReal_def]

/-- Norm bound `‖l2Mean μ f‖ ≤ ‖f‖` on `Lp ℂ 2 μ`. -/
theorem norm_l2Mean_le (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    ‖l2Mean μ f‖ ≤ ‖f‖ := by
  rw [l2Mean_def, innerSL_apply_apply]
  have h1 : ‖Lp.const 2 μ (1 : ℂ)‖ = 1 := by
    rw [Lp.norm_const (μ := μ) (p := 2) (c := (1 : ℂ)) (by norm_num)]
    simp [measureReal_def]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [h1, one_mul])

/-- Operator norm bound `‖l2Mean μ‖ ≤ 1`. -/
theorem norm_l2Mean_op_le (μ : Measure α) [IsProbabilityMeasure μ] :
    ‖l2Mean μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_l2Mean_le μ f).trans_eq (one_mul _).symm

/-- **Bilinear `L²_μ` expectation pairing `μ(f g) = ∫ f g dμ`**. -/
def pairL2 (μ : Measure α) (f g : Lp ℂ 2 μ) : ℂ :=
  ∫ x, f x * g x ∂μ

/-- Unfolding lemma for `pairL2`. -/
theorem pairL2_def (μ : Measure α) (f g : Lp ℂ 2 μ) :
    pairL2 μ f g = ∫ x, f x * g x ∂μ := by
  rw [pairL2]

/-- Integrability of pointwise products of `Lp ℂ 2 μ` functions. -/
theorem integrable_pairL2 (μ : Measure α) (f g : Lp ℂ 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (L2.integrable_inner (conjLp μ f) g).congr ?_
  filter_upwards [coeFn_conjLp μ f] with x hx
  simp only [hx, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]

/-- Inner-product representation `pairL2 μ f g = ⟪conjLp μ f, g⟫_ℂ`. -/
private lemma pairL2_eq_inner_conj (μ : Measure α) (f g : Lp ℂ 2 μ) :
    pairL2 μ f g = ⟪conjLp μ f, g⟫_ℂ := by
  rw [pairL2_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLp μ f] with x hx
  simp only [hx, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]

/-- Symmetry `pairL2 μ f g = pairL2 μ g f`. -/
theorem pairL2_comm (μ : Measure α) (f g : Lp ℂ 2 μ) :
    pairL2 μ f g = pairL2 μ g f := by
  simp only [pairL2_def, mul_comm]

/-- Left additivity of `pairL2`. -/
theorem pairL2_add_left (μ : Measure α) (f₁ f₂ g : Lp ℂ 2 μ) :
    pairL2 μ (f₁ + f₂) g = pairL2 μ f₁ g + pairL2 μ f₂ g := by
  rw [pairL2_def, pairL2_def, pairL2_def,
    ← integral_add (integrable_pairL2 μ f₁ g) (integrable_pairL2 μ f₂ g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
  rw [hx, Pi.add_apply, add_mul]

/-- Right additivity of `pairL2`. -/
theorem pairL2_add_right (μ : Measure α) (f g₁ g₂ : Lp ℂ 2 μ) :
    pairL2 μ f (g₁ + g₂) = pairL2 μ f g₁ + pairL2 μ f g₂ := by
  rw [pairL2_comm, pairL2_add_left, pairL2_comm, pairL2_comm μ f g₂]

/-- Left subtraction of `pairL2`. -/
theorem pairL2_sub_left (μ : Measure α) (f₁ f₂ g : Lp ℂ 2 μ) :
    pairL2 μ (f₁ - f₂) g = pairL2 μ f₁ g - pairL2 μ f₂ g := by
  rw [pairL2_def, pairL2_def, pairL2_def,
    ← integral_sub (integrable_pairL2 μ f₁ g) (integrable_pairL2 μ f₂ g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f₁ f₂] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

/-- Right subtraction of `pairL2`. -/
theorem pairL2_sub_right (μ : Measure α) (f g₁ g₂ : Lp ℂ 2 μ) :
    pairL2 μ f (g₁ - g₂) = pairL2 μ f g₁ - pairL2 μ f g₂ := by
  rw [pairL2_comm, pairL2_sub_left, pairL2_comm, pairL2_comm μ f g₂]

/-- Left homogeneity of `pairL2`. -/
theorem pairL2_smul_left (μ : Measure α) (c : ℂ) (f g : Lp ℂ 2 μ) :
    pairL2 μ (c • f) g = c * pairL2 μ f g := by
  rw [pairL2_def, pairL2_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  simp [hx, mul_assoc]

/-- Right homogeneity of `pairL2`. -/
theorem pairL2_smul_right (μ : Measure α) (c : ℂ) (f g : Lp ℂ 2 μ) :
    pairL2 μ f (c • g) = c * pairL2 μ f g := by
  rw [pairL2_comm, pairL2_smul_left, pairL2_comm]

/-- Left pairing with `1` gives `l2Mean`. -/
@[simp, grind =]
theorem pairL2_const_one_left (μ : Measure α) [IsProbabilityMeasure μ] (g : Lp ℂ 2 μ) :
    pairL2 μ (Lp.const 2 μ (1 : ℂ)) g = l2Mean μ g := by
  rw [pairL2_def, l2Mean_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with x hx
  rw [hx]
  simp

/-- Right pairing with `1` gives `l2Mean`. -/
@[simp, grind =]
theorem pairL2_const_one_right (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    pairL2 μ f (Lp.const 2 μ (1 : ℂ)) = l2Mean μ f := by
  rw [pairL2_comm, pairL2_const_one_left]

/-- Cauchy--Schwarz bound `‖pairL2 μ f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_pairL2_le (μ : Measure α) (f g : Lp ℂ 2 μ) :
    ‖pairL2 μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [pairL2_eq_inner_conj, ← norm_conjLp μ f]
  exact norm_inner_le_norm (conjLp μ f) g

/-- On a.e. real-valued `f`, `pairL2 μ f g` agrees with the Hilbert inner product `⟪f, g⟫_ℂ`. -/
theorem pairL2_eq_inner_of_ae_real (μ : Measure α) {f g : Lp ℂ 2 μ}
    (hf : ∀ᵐ x ∂μ, (f x).im = 0) :
    pairL2 μ f g = ⟪f, g⟫_ℂ := by
  rw [pairL2_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  have hconj : starRingEnd ℂ (f x) = f x := Complex.conj_eq_iff_im.mpr hx
  simp only [RCLike.inner_apply, hconj, mul_comm]

/-- **Invariant spectral projector `Π₀ f = μ(f) • 1`** onto constant observables. -/
def centeringProj (μ : Measure α) [IsProbabilityMeasure μ] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.constL 2 μ ℂ).comp (l2Mean μ)

/-- Unfolding lemma for `centeringProj`. -/
theorem centeringProj_def (μ : Measure α) [IsProbabilityMeasure μ] :
    centeringProj μ = (Lp.constL 2 μ ℂ).comp (l2Mean μ) := by
  rw [centeringProj]

/-- Application formula `centeringProj μ f = Lp.const 2 μ (l2Mean μ f)`. -/
theorem centeringProj_apply (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    centeringProj μ f = Lp.const 2 μ (l2Mean μ f) := by
  rw [centeringProj_def]
  rfl

/-- Applying `l2Mean` after `centeringProj` leaves the mean unchanged. -/
@[simp, grind =]
theorem l2Mean_centeringProj (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    l2Mean μ (centeringProj μ f) = l2Mean μ f := by
  rw [centeringProj_apply, l2Mean_const]

/-- Idempotence `Π₀² = Π₀`. -/
theorem centeringProj_mul_self (μ : Measure α) [IsProbabilityMeasure μ] :
    centeringProj μ * centeringProj μ = centeringProj μ := by
  ext1 f
  change centeringProj μ (centeringProj μ f) = centeringProj μ f
  rw [centeringProj_apply, l2Mean_centeringProj, ← centeringProj_apply]

/-- `centeringProj μ` fixes constant observables. -/
@[simp, grind =]
theorem centeringProj_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℂ) :
    centeringProj μ (Lp.const 2 μ c) = Lp.const 2 μ c := by
  rw [centeringProj_apply, l2Mean_const]

/-- **Centered observable `f^c = (I - Π₀) f = f - μ(f) • 1`**. -/
def centeredObs (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  f - centeringProj μ f

/-- Unfolding lemma for `centeredObs`. -/
theorem centeredObs_def (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    centeredObs μ f = f - centeringProj μ f := by
  rw [centeredObs]

/-- Centered observables have zero stationary expectation (`μ(f^c) = 0`). -/
@[simp, grind =]
theorem l2Mean_centeredObs (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    l2Mean μ (centeredObs μ f) = 0 := by
  rw [centeredObs_def, map_sub, l2Mean_centeringProj, sub_self]

/-- `Π₀ f^c = 0`. -/
@[simp, grind =]
theorem centeringProj_centeredObs (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    centeringProj μ (centeredObs μ f) = 0 := by
  rw [centeringProj_apply, l2Mean_centeredObs, map_zero]

/-- Idempotence `(f^c)^c = f^c`. -/
@[simp, grind =]
theorem centeredObs_centeredObs (μ : Measure α) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    centeredObs μ (centeredObs μ f) = centeredObs μ f := by
  rw [centeredObs_def, centeringProj_centeredObs, sub_zero]

/-- Centering kills constant observables. -/
@[simp, grind =]
theorem centeredObs_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℂ) :
    centeredObs μ (Lp.const 2 μ c) = 0 := by
  rw [centeredObs_def, centeringProj_const, sub_self]

/-- **Centered `L²_{μ,0}` subspace `{f ∈ L²_μ : μ(f) = 0}`**. -/
def CenteredSubspace (μ : Measure α) [IsProbabilityMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) :=
  LinearMap.ker (l2Mean μ).toLinearMap

/-- Membership in `CenteredSubspace μ`. -/
@[simp, grind =]
theorem mem_centeredSubspace_iff (μ : Measure α) [IsProbabilityMeasure μ] {f : Lp ℂ 2 μ} :
    f ∈ CenteredSubspace μ ↔ l2Mean μ f = 0 := by
  rw [CenteredSubspace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- Every `centeredObs μ f` belongs to `CenteredSubspace μ`. -/
theorem centeredObs_mem_centeredSubspace (μ : Measure α) [IsProbabilityMeasure μ]
    (f : Lp ℂ 2 μ) : centeredObs μ f ∈ CenteredSubspace μ :=
  (mem_centeredSubspace_iff μ).mpr (l2Mean_centeredObs μ f)

/-- Orthogonality of constants to centered observables in `pairL2`: `μ(c f^c) = 0`. -/
theorem pairL2_const_centeredObs (μ : Measure α) [IsProbabilityMeasure μ] (c : ℂ)
    (f : Lp ℂ 2 μ) : pairL2 μ (Lp.const 2 μ c) (centeredObs μ f) = 0 := by
  have h : Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℂ) := by
    change (Lp.constL 2 μ ℂ) c = c • (Lp.constL 2 μ ℂ) 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h, pairL2_smul_left, pairL2_const_one_left, l2Mean_centeredObs, mul_zero]

/-- `pairL2 μ (centeredObs μ f) (centeredObs μ g) = pairL2 μ f (centeredObs μ g)`. -/
theorem pairL2_centeredObs_left (μ : Measure α) [IsProbabilityMeasure μ] (f g : Lp ℂ 2 μ) :
    pairL2 μ (centeredObs μ f) (centeredObs μ g) = pairL2 μ f (centeredObs μ g) := by
  rw [centeredObs_def, pairL2_sub_left, centeringProj_apply, pairL2_const_centeredObs, sub_zero]

/-- `pairL2 μ (centeredObs μ f) (centeredObs μ g) = pairL2 μ (centeredObs μ f) g`. -/
theorem pairL2_centeredObs_right (μ : Measure α) [IsProbabilityMeasure μ] (f g : Lp ℂ 2 μ) :
    pairL2 μ (centeredObs μ f) (centeredObs μ g) = pairL2 μ (centeredObs μ f) g := by
  rw [pairL2_comm, pairL2_centeredObs_left, pairL2_comm]

end L2Setting

section RPBlockCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **RP spectral-block exponential operator** at time `t : ℂ`:
`exp (lam * t) • ∑ k ∈ Finset.range m, (t ^ k / k!) • (N_{lam}^k * P_{lam})`. -/
def rpBlockExp (A : E →ₗ.[ℂ] E) (lam : ℂ) (m : ℕ) (t : ℂ) : E →L[ℂ] E :=
  Complex.exp (lam * t) •
    ∑ k ∈ Finset.range m,
      (t ^ k / (Nat.factorial k : ℂ)) •
        (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam)

/-- Unfolding lemma for `rpBlockExp`. -/
theorem rpBlockExp_def (A : E →ₗ.[ℂ] E) (lam : ℂ) (m : ℕ) (t : ℂ) :
    rpBlockExp A lam m t =
      Complex.exp (lam * t) •
        ∑ k ∈ Finset.range m,
          (t ^ k / (Nat.factorial k : ℂ)) •
            (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam) := by
  rw [rpBlockExp]

/-- **RP spectral-block inverse operator** `K⁻¹ Π_j = ∑_{k=0}^{m-1} ((-1)^k / λ^{k+1}) N^k Π_j`.
-/
def rpBlockInverse (A : E →ₗ.[ℂ] E) (lam : ℂ) (m : ℕ) : E →L[ℂ] E :=
  ∑ k ∈ Finset.range m,
    ((-1 : ℂ) ^ k / lam ^ (k + 1)) •
      (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam)

/-- Unfolding lemma for `rpBlockInverse`. -/
theorem rpBlockInverse_def (A : E →ₗ.[ℂ] E) (lam : ℂ) (m : ℕ) :
    rpBlockInverse A lam m =
      ∑ k ∈ Finset.range m,
        ((-1 : ℂ) ^ k / lam ^ (k + 1)) •
          (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam) := by
  rw [rpBlockInverse]

/-- **Sign identity** from Remark 2.1: `-((-1)^k / λ^{k+1}) = (-λ)^{-(k+1)}`. -/
theorem neg_neg_one_pow_div_eq_inv_neg (lam : ℂ) (k : ℕ) :
    -((-1 : ℂ) ^ k / lam ^ (k + 1)) = ((-lam) ^ (k + 1))⁻¹ := by
  have h1 : (-lam) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * lam ^ (k + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [h1, mul_inv, pow_succ, mul_inv, div_eq_mul_inv]
  have hneg : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
    rw [← inv_pow]
    simp
  rw [← hneg]
  ring

private lemma tendsto_pow_mul_cexp_nhds_zero {lam : ℂ} (hlam : lam.re < 0) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (lam * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set a : ℝ := -lam.re
  have ha : 0 < a := neg_pos.mpr hlam
  have hnorm : ∀ t : ℝ, 0 ≤ t →
      ‖(t : ℂ) ^ n * Complex.exp (lam * (t : ℂ))‖ =
        a⁻¹ ^ n * ((a * t) ^ n * Real.exp (-(a * t))) := by
    intro t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp]
    have hre : (lam * (t : ℂ)).re = -(a * t) := by
      simp [a, Complex.mul_re]
    rw [hre, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow,
      one_mul]
  have hy : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_id
  have htend := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hy).const_mul (a⁻¹ ^ n)
  rw [mul_zero] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hnorm t ht).symm

private lemma integrableOn_pow_mul_cexp_Ioi {lam : ℂ} (hlam : lam.re < 0) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (lam * (t : ℂ))) (Set.Ioi 0) := by
  set a : ℝ := -lam.re
  have ha : 0 < a := neg_pos.mpr hlam
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (lam * (t : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  refine Integrable.mono' (g := fun t : ℝ ↦ t ^ n * Real.exp (-(a * t)))
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n ha) hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), Complex.norm_exp]
  have hre : (lam * (t : ℂ)).re = -(a * t) := by simp [a, Complex.mul_re]
  rw [hre]

/-- Complex exponential monomial integral on `(0, ∞)` (Eq. 17b numerator):
`∫ t in Ioi 0, t^n * exp (lam * t) = (-1)^(n+1) * n! / lam^(n+1)` for `lam.re < 0`. -/
private lemma integral_pow_mul_cexp_Ioi {lam : ℂ} (hlam : lam.re < 0) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * Complex.exp (lam * (t : ℂ)) =
      (-1 : ℂ) ^ (n + 1) * (Nat.factorial n : ℂ) / lam ^ (n + 1) := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  induction n with
  | zero =>
    let F : ℝ → ℂ := fun t ↦ lam⁻¹ * Complex.exp (lam * (t : ℂ))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (Complex.exp (lam * (t : ℂ))) t := by
      intro t _
      have hc : HasDerivAt (fun x : ℂ ↦ lam⁻¹ * Complex.exp (lam * x))
          (Complex.exp (lam * (t : ℂ))) (t : ℂ) := by
        have harg : HasDerivAt (fun x : ℂ ↦ lam * x) lam (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).const_mul lam
        have hexp := harg.cexp.const_mul lam⁻¹
        have heq : lam⁻¹ * (Complex.exp (lam * (t : ℂ)) * lam) = Complex.exp (lam * (t : ℂ)) := by
          rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
        exact heq ▸ hexp
      exact hc.comp_ofReal
    have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ))) (Set.Ioi 0) := by
      simpa using integrableOn_pow_mul_cexp_Ioi hlam 0
    have hlim : Tendsto F atTop (𝓝 0) := by
      simpa [F] using (tendsto_pow_mul_cexp_nhds_zero hlam 0).const_mul lam⁻¹
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
    simpa [F, div_eq_mul_inv] using hftc
  | succ n ih =>
    let G : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (n + 1) * Complex.exp (lam * (t : ℂ))
    let G' : ℝ → ℂ := fun t ↦
      (n + 1 : ℂ) * ((t : ℂ) ^ n * Complex.exp (lam * (t : ℂ))) +
        lam * ((t : ℂ) ^ (n + 1) * Complex.exp (lam * (t : ℂ)))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (G' t) t := by
      intro t _
      have hc : HasDerivAt (fun x : ℂ ↦ x ^ (n + 1) * Complex.exp (lam * x)) (G' t) (t : ℂ) := by
        have hp : HasDerivAt (fun x : ℂ ↦ x ^ (n + 1)) ((n + 1 : ℂ) * (t : ℂ) ^ n) (t : ℂ) := by
          simpa using hasDerivAt_pow (n + 1) (t : ℂ)
        have he : HasDerivAt (fun x : ℂ ↦ Complex.exp (lam * x))
            (lam * Complex.exp (lam * (t : ℂ))) (t : ℂ) := by
          have harg : HasDerivAt (fun x : ℂ ↦ lam * x) lam (t : ℂ) := by
            simpa using (hasDerivAt_id (t : ℂ)).const_mul lam
          simpa [mul_comm] using harg.cexp
        convert hp.mul he using 1
        dsimp [G']
        ring
      exact hc.comp_ofReal
    have h1 := (integrableOn_pow_mul_cexp_Ioi hlam n).const_mul (n + 1 : ℂ)
    have h2 := (integrableOn_pow_mul_cexp_Ioi hlam (n + 1)).const_mul lam
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h1.add h2)
      (tendsto_pow_mul_cexp_nhds_zero hlam (n + 1))
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero, MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ih] at hftc
    have hstep : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (n + 1) * Complex.exp (lam * (t : ℂ)) =
        -((n + 1 : ℂ) * ((-1 : ℂ) ^ (n + 1) * (Nat.factorial n : ℂ) / lam ^ (n + 1))) / lam := by
      rw [eq_div_iff hlam_ne]
      linear_combination hftc
    rw [hstep, Nat.factorial_succ]
    push_cast
    rw [pow_succ _ (n + 1), pow_succ lam (n + 1)]
    field_simp [hlam_ne]

/-- **Section 2.1 RP block time integral** (Eq. 17b):
`- ∫ t in Set.Ioi 0, Complex.exp (lam * t) * (t ^ k / k!) = (-1)^k / lam^(k+1)`. -/
theorem timeIntegral_exp_mul_div_factorial {lam : ℂ} (hlam : lam.re < 0) (k : ℕ) :
    -∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (lam * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) =
      (-1 : ℂ) ^ k / lam ^ (k + 1) := by
  have hk_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hrew : (fun t : ℝ ↦
      Complex.exp (lam * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ))) =
      fun t : ℝ ↦
        (Nat.factorial k : ℂ)⁻¹ * ((t : ℂ) ^ k * Complex.exp (lam * (t : ℂ))) := by
    ext t
    ring
  rw [hrew, MeasureTheory.integral_const_mul, integral_pow_mul_cexp_Ioi hlam k, pow_succ]
  field_simp [hk_ne]

/-- Integrability of `t ↦ rpBlockExp A lam m (t : ℂ) x` on `(0, ∞)` when `lam.re < 0`. -/
theorem integrableOn_rpBlockExp_apply (A : E →ₗ.[ℂ] E) {lam : ℂ} (hlam : lam.re < 0)
    (m : ℕ) (x : E) :
    IntegrableOn (fun t : ℝ ↦ rpBlockExp A lam m (t : ℂ) x) (Set.Ioi 0) := by
  let term : ℕ → E := fun k ↦ (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam) x
  have heq : (fun t : ℝ ↦ rpBlockExp A lam m (t : ℂ) x) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range m,
        (Complex.exp (lam * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ))) • term k := by
    ext t
    simp [rpBlockExp_def, Finset.smul_sum, smul_smul, term]
  rw [heq]
  refine integrableOn_finset_sum (Finset.range m) fun k _ ↦ ?_
  have hint_s : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ)))
      (Set.Ioi 0) := by
    have h1 := (integrableOn_pow_mul_cexp_Ioi hlam k).const_mul (Nat.factorial k : ℂ)⁻¹
    exact h1.congr (ae_of_all _ fun t ↦ by ring)
  exact hint_s.smul_const (term k)

/-- Convergence `rpBlockExp A lam m t x → 0` as `t → +∞` when `lam.re < 0`. -/
theorem tendsto_rpBlockExp_atTop_zero (A : E →ₗ.[ℂ] E) {lam : ℂ} (hlam : lam.re < 0)
    (m : ℕ) (x : E) :
    Tendsto (fun t : ℝ ↦ rpBlockExp A lam m (t : ℂ) x) atTop (𝓝 0) := by
  let term : ℕ → E := fun k ↦ (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam) x
  have heq : (fun t : ℝ ↦ rpBlockExp A lam m (t : ℂ) x) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range m,
        ((Nat.factorial k : ℂ)⁻¹ • ((t : ℂ) ^ k * Complex.exp (lam * (t : ℂ)))) • term k := by
    ext t
    simp only [rpBlockExp_def, Finset.smul_sum, _root_.smul_apply, _root_.sum_apply, smul_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [div_eq_mul_inv, smul_eq_mul]
    ring
  rw [heq]
  have hsum : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range m,
      ((Nat.factorial k : ℂ)⁻¹ • ((t : ℂ) ^ k * Complex.exp (lam * (t : ℂ)))) • term k)
      atTop (𝓝 (∑ k ∈ Finset.range m,
        ((Nat.factorial k : ℂ)⁻¹ • (0 : ℂ)) • term k)) :=
    tendsto_finset_sum (Finset.range m) fun k _ ↦
      ((tendsto_pow_mul_cexp_nhds_zero hlam k).const_smul
        (Nat.factorial k : ℂ)⁻¹).smul_const (term k)
  simpa using hsum

variable [CompleteSpace E]

/-- Connection between `rpBlockExp` and the Dunford--Riesz contour integral of `e^{s t}`
(Eq. 15 RP block term via `LinearPMap.rieszIntegral_exp_eq_finitePole`). -/
theorem rpBlockExp_eq_rieszIntegral {A : E →ₗ.[ℂ] E} {lam : ℂ} {m : ℕ} {C : Cycle}
    (hC : A.IsSpectralCycle {lam} C) (hfp : A.IsFiniteSpectralPole lam m) (t : ℂ) :
    rpBlockExp A lam m t = A.rieszIntegral (fun s ↦ Complex.exp (s * t)) C := by
  rw [rpBlockExp_def]
  exact (LinearPMap.rieszIntegral_exp_eq_finitePole hC hfp t).symm

/-- Each `rpBlockExp A lam m t` maps into `A.domain` when `lam` is isolated. -/
theorem rpBlockExp_mem_domain {A : E →ₗ.[ℂ] E} {lam : ℂ} (hiso : A.IsIsolatedSpectralPoint lam)
    (m : ℕ) (t : ℂ) (x : E) :
    rpBlockExp A lam m t x ∈ A.domain := by
  rw [rpBlockExp_def, _root_.smul_apply, _root_.sum_apply]
  refine A.domain.smul_mem _ (A.domain.sum_mem fun k _ ↦ A.domain.smul_mem _ ?_)
  exact LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain hiso k x

/-- `rpBlockInverse A lam m` maps into `A.domain` when `lam` is isolated. -/
theorem rpBlockInverse_mem_domain {A : E →ₗ.[ℂ] E} {lam : ℂ} (hiso : A.IsIsolatedSpectralPoint lam)
    (m : ℕ) (x : E) :
    rpBlockInverse A lam m x ∈ A.domain := by
  rw [rpBlockInverse_def, _root_.sum_apply]
  refine A.domain.sum_mem fun k _ ↦ A.domain.smul_mem _ ?_
  exact LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain hiso k x

/-- **Block inverse formula (Eq. 20)**: on a finite-order RP block with `lam ≠ 0`,
`A (rpBlockInverse A lam m x) = A.pointRieszProjection lam x`. -/
theorem apply_rpBlockInverse {A : E →ₗ.[ℂ] E} {lam : ℂ} {m : ℕ}
    (hfp : A.IsFiniteSpectralPole lam m) (hlam : lam ≠ 0) (x : E) :
    A ⟨rpBlockInverse A lam m x, rpBlockInverse_mem_domain hfp.isIsolated m x⟩ =
      A.pointRieszProjection lam x := by
  let term : ℕ → E := fun k ↦ (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam) x
  let c : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / lam ^ (k + 1)
  let g : ℕ → A.domain := fun k ↦
    c k • ⟨term k,
      LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain hfp.isIsolated k x⟩
  have hsum : (⟨rpBlockInverse A lam m x, rpBlockInverse_mem_domain hfp.isIsolated m x⟩ :
      A.domain) = ∑ k ∈ Finset.range m, g k := by
    apply Subtype.ext
    simp [rpBlockInverse_def, g, c, term]
  rw [hsum]
  change A.toFun (∑ k ∈ Finset.range m, g k) = _
  rw [map_sum]
  have htele : (∑ k ∈ Finset.range m, A.toFun (g k)) =
      ∑ k ∈ Finset.range m,
        (((-1 : ℂ) ^ k / lam ^ k) • term k -
          ((-1 : ℂ) ^ (k + 1) / lam ^ (k + 1)) • term (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change A (c k • ⟨term k, _⟩) = _
    rw [LinearPMap.map_smul,
      LinearPMap.apply_pointRieszNilpotent_pow_mul_pointRieszProjection hfp.isIsolated k x]
    have hsm : c k • (lam • term k + term (k + 1)) =
        (c k * lam) • term k + c k • term (k + 1) := by
      rw [smul_add, smul_smul]
    have h1 : c k * lam = (-1 : ℂ) ^ k / lam ^ k := by
      dsimp [c]
      rw [pow_succ]
      field_simp [hlam]
    have h2 : c k = -((-1 : ℂ) ^ (k + 1) / lam ^ (k + 1)) := by
      dsimp [c]
      rw [pow_succ (-1 : ℂ)]
      ring
    rw [hsm, h1, h2, neg_smul, sub_eq_add_neg]
  rw [htele, Finset.sum_range_sub' (fun k ↦ ((-1 : ℂ) ^ k / lam ^ k) • term k) m]
  have htm : term m = 0 := by
    change (A.pointRieszNilpotent lam ^ m) (A.pointRieszProjection lam x) = 0
    rw [hfp.nilpotent_pow, _root_.zero_apply]
  rw [htm, smul_zero, sub_zero, pow_zero, pow_zero, div_one, one_smul]
  dsimp [term]
  rw [pow_zero, one_mul]

/-- **Block integral identity**: `-∫₀^∞ rpBlockExp A lam m t x dt = rpBlockInverse A lam m x`
for `lam.re < 0`. -/
theorem neg_integral_rpBlockExp_eq_rpBlockInverse (A : E →ₗ.[ℂ] E) {lam : ℂ} (hlam : lam.re < 0)
    (m : ℕ) (x : E) :
    -∫ t in Set.Ioi (0 : ℝ), rpBlockExp A lam m (t : ℂ) x = rpBlockInverse A lam m x := by
  let term : ℕ → E := fun k ↦ (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam) x
  have heq : (fun t : ℝ ↦ rpBlockExp A lam m (t : ℂ) x) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range m,
        (Complex.exp (lam * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ))) • term k := by
    ext t
    simp [rpBlockExp_def, Finset.smul_sum, smul_smul, term]
  have hint_s : ∀ k : ℕ, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ)))
      (Set.Ioi 0) := fun k ↦ by
    have h1 := (integrableOn_pow_mul_cexp_Ioi hlam k).const_mul (Nat.factorial k : ℂ)⁻¹
    exact h1.congr (ae_of_all _ fun t ↦ by ring)
  rw [heq, integral_finset_sum _ fun k _ ↦ (hint_s k).smul_const (term k),
    ← Finset.sum_neg_distrib, rpBlockInverse_def, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_const, ← neg_smul, timeIntegral_exp_mul_div_factorial hlam k]
  rfl

end RPBlockCalculus

section SemigroupRPWindow

/-- **Section 2.1 Ruelle--Pollicott spectral window** for a strongly continuous Markov semigroup on
`L²_μ(α)` (invariant probability measure `μ`, complex-linear `P_t`, complex Kolmogorov generator
`K`, finite RP resonances `λ_j` with `Re λ_j < 0` and pole order `m_j`, and exponentially decaying
residual semigroup `‖R_N(t)‖ ≤ M_N exp (-ε_N t)`). -/
structure RPWindow (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] where
  /-- Strongly continuous Markov semigroup `(P_t)_{t ≥ 0}` on `L²_μ`. -/
  semigroup : @StronglyContinuousSemigroup (Lp ℂ 2 μ) _ NormedSpace.complexToReal
  /-- Complex-linearity of `P_t` on `Lp ℂ 2 μ`. -/
  isComplexLinear : semigroup.IsComplexLinear
  /-- Number `N` of retained nonzero RP blocks in the spectral window. -/
  numBlocks : ℕ
  /-- Retained RP resonances `λ_1, …, λ_N`. -/
  resonance : Fin numBlocks → ℂ
  /-- Algebraic pole-order bounds `m_1, …, m_N` (`N_j^{m_j} = 0`). -/
  order : Fin numBlocks → ℕ
  /-- Remainder prefactor `M_N > 0`. -/
  remConst : ℝ
  /-- Remainder decay rate `ε_N > 0`. -/
  remRate : ℝ
  /-- Conservativity: `P_t 1 = 1`. -/
  map_const_one : ∀ t : ℝ≥0, semigroup t (Lp.const 2 μ 1) = Lp.const 2 μ 1
  /-- Stationarity of `μ`: `μ(P_t f) = μ(f)`. -/
  l2Mean_map : ∀ (t : ℝ≥0) (f : Lp ℂ 2 μ), l2Mean μ (semigroup t f) = l2Mean μ f
  /-- Stability of retained RP resonances: `Re λ_j < 0`. -/
  resonance_re_lt_zero : ∀ j : Fin numBlocks, (resonance j).re < 0
  /-- Each retained RP resonance is a finite-order pole of order at most `m_j`. -/
  isFinitePole : ∀ j : Fin numBlocks,
    (semigroup.complexGenerator isComplexLinear).IsFiniteSpectralPole (resonance j) (order j)
  /-- Positivity `M_N > 0`. -/
  remConst_pos : 0 < remConst
  /-- Positivity `ε_N > 0`. -/
  remRate_pos : 0 < remRate
  /-- Exponential remainder bound `‖R_N(t)‖ ≤ M_N exp (-ε_N t)` for `t ≥ 0` (Eq. 16). -/
  rem_norm_le : ∀ t : ℝ, 0 ≤ t →
    ‖semigroup.complexLinearOperator isComplexLinear t.toNNReal - centeringProj μ -
      ∑ j : Fin numBlocks,
        rpBlockExp (semigroup.complexGenerator isComplexLinear) (resonance j) (order j)
          (t : ℂ)‖ ≤ remConst * Real.exp (-remRate * t)

namespace RPWindow

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Complex Kolmogorov generator `K` of `W`. -/
def generator (W : RPWindow α μ) : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ :=
  W.semigroup.complexGenerator W.isComplexLinear

/-- Unfolding lemma for `RPWindow.generator`. -/
theorem generator_def (W : RPWindow α μ) :
    W.generator = W.semigroup.complexGenerator W.isComplexLinear := by
  rw [generator]

/-- Complex-linear semigroup operator `P_t` for `t : ℝ≥0`. -/
def op (W : RPWindow α μ) (t : ℝ≥0) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  W.semigroup.complexLinearOperator W.isComplexLinear t

/-- Unfolding lemma for `RPWindow.op`. -/
theorem op_def (W : RPWindow α μ) (t : ℝ≥0) :
    W.op t = W.semigroup.complexLinearOperator W.isComplexLinear t := by
  rw [op]

/-- Riesz spectral projection `Π_j` onto the `j`-th RP block. -/
def proj (W : RPWindow α μ) (j : Fin W.numBlocks) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  W.generator.pointRieszProjection (W.resonance j)

/-- Nilpotent operator `N_j = (K - λ_j I) Π_j` of the `j`-th RP block. -/
def nilp (W : RPWindow α μ) (j : Fin W.numBlocks) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  W.generator.pointRieszNilpotent (W.resonance j)

/-- Unfolding lemma for `RPWindow.proj`. -/
theorem proj_def (W : RPWindow α μ) (j : Fin W.numBlocks) :
    W.proj j = W.generator.pointRieszProjection (W.resonance j) := by
  rw [proj]

/-- Unfolding lemma for `RPWindow.nilp`. -/
theorem nilp_def (W : RPWindow α μ) (j : Fin W.numBlocks) :
    W.nilp j = W.generator.pointRieszNilpotent (W.resonance j) := by
  rw [nilp]

/-- Residual semigroup operator `R_N(t) = P_t - Π₀ - ∑_j B_j(t)` (Eq. 15). -/
def remainderOp (W : RPWindow α μ) (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  W.op t.toNNReal - centeringProj μ -
    ∑ j : Fin W.numBlocks, rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ)

/-- Unfolding lemma for `RPWindow.remainderOp`. -/
theorem remainderOp_def (W : RPWindow α μ) (t : ℝ) :
    W.remainderOp t =
      W.op t.toNNReal - centeringProj μ -
        ∑ j : Fin W.numBlocks, rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) := by
  rw [remainderOp]

/-- **Finite RP-block semigroup decomposition** (Eq. 15):
`P_t = Π₀ + ∑_{j=1}^N e^{λ_j t} ∑_{k=0}^{m_j-1} (t^k / k!) N_j^k Π_j + R_N(t)`. -/
theorem semigroup_rp_expansion (W : RPWindow α μ) (t : ℝ) :
    W.op t.toNNReal =
      centeringProj μ +
        ∑ j : Fin W.numBlocks, rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) +
        W.remainderOp t := by
  rw [remainderOp_def]
  abel

/-- Every retained RP resonance is nonzero (since `Re λ_j < 0`). -/
theorem resonance_ne_zero (W : RPWindow α μ) (j : Fin W.numBlocks) :
    W.resonance j ≠ 0 := by
  intro h
  have hre := W.resonance_re_lt_zero j
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Every nilpotent level satisfies `N_j^{m_j} = 0` (Eq. 13). -/
theorem nilp_pow_order (W : RPWindow α μ) (j : Fin W.numBlocks) :
    W.nilp j ^ W.order j = 0 := by
  rw [nilp_def, generator_def]
  exact (W.isFinitePole j).nilpotent_pow

/-- Stationarity of `W.op`: `l2Mean μ (W.op t f) = l2Mean μ f`. -/
@[simp, grind =]
theorem l2Mean_op (W : RPWindow α μ) (t : ℝ≥0) (f : Lp ℂ 2 μ) :
    l2Mean μ (W.op t f) = l2Mean μ f := by
  rw [op_def, StronglyContinuousSemigroup.complexLinearOperator_apply]
  exact W.l2Mean_map t f

/-- Stationarity preserves `centeringProj`: `centeringProj μ (W.op t f) = centeringProj μ f`. -/
@[simp, grind =]
theorem centeringProj_op (W : RPWindow α μ) (t : ℝ≥0) (f : Lp ℂ 2 μ) :
    centeringProj μ (W.op t f) = centeringProj μ f := by
  rw [centeringProj_apply, centeringProj_apply, W.l2Mean_op]

/-- `W.op` preserves constants: `W.op t (Lp.const 2 μ c) = Lp.const 2 μ c`. -/
@[simp, grind =]
theorem op_const (W : RPWindow α μ) (t : ℝ≥0) (c : ℂ) :
    W.op t (Lp.const 2 μ c) = Lp.const 2 μ c := by
  have hc : Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℂ) := by
    change (Lp.constL 2 μ ℂ) c = c • (Lp.constL 2 μ ℂ) 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hc, (W.op t).map_smul, op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
    W.map_const_one t]

/-- `W.op` commutes with centering: `W.op t (centeredObs μ f) = centeredObs μ (W.op t f)`. -/
theorem op_centeredObs (W : RPWindow α μ) (t : ℝ≥0) (f : Lp ℂ 2 μ) :
    W.op t (centeredObs μ f) = centeredObs μ (W.op t f) := by
  rw [centeredObs_def, (W.op t).map_sub, centeringProj_apply, op_const,
    centeredObs_def, centeringProj_apply, l2Mean_op]

/-- Norm bound `‖W.remainderOp t g‖ ≤ (W.remConst * ‖g‖) * Real.exp (-W.remRate * t)`. -/
theorem norm_remainderOp_apply_le (W : RPWindow α μ) {t : ℝ} (ht : 0 ≤ t) (g : Lp ℂ 2 μ) :
    ‖W.remainderOp t g‖ ≤ (W.remConst * ‖g‖) * Real.exp (-W.remRate * t) := by
  have hrem : ‖W.remainderOp t‖ ≤ W.remConst * Real.exp (-W.remRate * t) := by
    rw [remainderOp_def, op_def, generator_def]
    exact W.rem_norm_le t ht
  calc ‖W.remainderOp t g‖
      ≤ ‖W.remainderOp t‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (W.remConst * Real.exp (-W.remRate * t)) * ‖g‖ :=
        mul_le_mul_of_nonneg_right hrem (norm_nonneg g)
    _ = (W.remConst * ‖g‖) * Real.exp (-W.remRate * t) := by ring

/-- Continuity of `t ↦ W.remainderOp t g`. -/
private lemma continuous_remainderOp_apply (W : RPWindow α μ) (g : Lp ℂ 2 μ) :
    Continuous (fun t : ℝ ↦ W.remainderOp t g) := by
  have h1 : Continuous (fun t : ℝ ↦ W.op t.toNNReal g) := by
    have heq : (fun t : ℝ ↦ W.op t.toNNReal g) =
        fun t : ℝ ↦ W.semigroup.realOperator t g := by
      ext t
      rw [op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
        StronglyContinuousSemigroup.realOperator_def]
    rw [heq]
    exact W.semigroup.continuous_realOperator_apply g
  have h2 : Continuous (fun _ : ℝ ↦ centeringProj μ g) := continuous_const
  have h3 : Continuous (fun t : ℝ ↦
      ∑ j : Fin W.numBlocks, rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) g) := by
    refine continuous_finset_sum Finset.univ fun j _ ↦ ?_
    simp only [rpBlockExp_def, _root_.smul_apply, _root_.sum_apply]
    refine Continuous.smul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      (continuous_finset_sum (Finset.range (W.order j)) fun k _ ↦ ?_)
    exact Continuous.smul ((Complex.continuous_ofReal.pow k).div_const _) continuous_const
  simp only [remainderOp_def, _root_.sub_apply, _root_.sum_apply]
  exact (h1.sub h2).sub h3

/-- Bochner integrability of `t ↦ W.remainderOp t g` on `(0, ∞)`. -/
theorem integrableOn_remainderOp_apply (W : RPWindow α μ) (g : Lp ℂ 2 μ) :
    IntegrableOn (fun t : ℝ ↦ W.remainderOp t g) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ W.remainderOp t g)
      (volume.restrict (Set.Ioi 0)) :=
    (W.continuous_remainderOp_apply g).aestronglyMeasurable
  refine Integrable.mono'
    (g := fun t : ℝ ↦ (W.remConst * ‖g‖) * (t ^ 0 * Real.exp (-(W.remRate * t))))
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 W.remRate_pos).const_mul
      (W.remConst * ‖g‖))
    hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht ↦ ?_
  simpa [pow_zero, one_mul, neg_mul] using W.norm_remainderOp_apply_le ht.le g

/-- Bochner integrability of `t ↦ W.op t.toNNReal (centeredObs μ f)` on `(0, ∞)`. -/
theorem integrableOn_op_centeredObs (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    IntegrableOn (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ f)) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ f)) =
      fun t : ℝ ↦
        (∑ j : Fin W.numBlocks,
          rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) (centeredObs μ f)) +
        W.remainderOp t (centeredObs μ f) := by
    funext t
    have hexp := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T (centeredObs μ f))
      (W.semigroup_rp_expansion t)
    rw [_root_.add_apply, _root_.add_apply, centeringProj_centeredObs, zero_add,
      _root_.sum_apply] at hexp
    exact hexp
  rw [heq]
  have hsum : IntegrableOn (fun t : ℝ ↦
      ∑ j : Fin W.numBlocks,
        rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) (centeredObs μ f))
      (Set.Ioi 0) :=
    integrableOn_finset_sum Finset.univ fun j _ ↦
      integrableOn_rpBlockExp_apply W.generator (W.resonance_re_lt_zero j) (W.order j)
        (centeredObs μ f)
  exact hsum.add (W.integrableOn_remainderOp_apply (centeredObs μ f))

/-- Decay `W.op t.toNNReal (centeredObs μ f) → 0` as `t → +∞`. -/
private lemma tendsto_op_centeredObs_atTop_zero (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    Tendsto (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ f)) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ f)) =
      fun t : ℝ ↦
        (∑ j : Fin W.numBlocks,
          rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) (centeredObs μ f)) +
        W.remainderOp t (centeredObs μ f) := by
    funext t
    have hexp := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T (centeredObs μ f))
      (W.semigroup_rp_expansion t)
    rw [_root_.add_apply, _root_.add_apply, centeringProj_centeredObs, zero_add,
      _root_.sum_apply] at hexp
    exact hexp
  rw [heq]
  have h1 : Tendsto (fun t : ℝ ↦ ∑ j : Fin W.numBlocks,
      rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) (centeredObs μ f))
      atTop (𝓝 0) := by
    have ht := tendsto_finset_sum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
      tendsto_rpBlockExp_atTop_zero W.generator (W.resonance_re_lt_zero j) (W.order j)
        (centeredObs μ f)
    simpa using ht
  have h2 : Tendsto (fun t : ℝ ↦ W.remainderOp t (centeredObs μ f)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦
        (W.remConst * ‖centeredObs μ f‖) * Real.exp (-W.remRate * t)) atTop (𝓝 0) := by
      have hy : Tendsto (fun t : ℝ ↦ (-W.remRate) * t) atTop atBot := by
        simpa [pow_one] using
          Filter.tendsto_neg_const_mul_pow_atTop (α := ℝ) one_ne_zero
            (neg_lt_zero.mpr W.remRate_pos)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-W.remRate * t)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp hy).congr fun t ↦ by simp [neg_mul]
      simpa using hexp.const_mul (W.remConst * ‖centeredObs μ f‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact W.norm_remainderOp_apply_le ht (centeredObs μ f)
  simpa using h1.add h2

/-- **Poisson corrector `u_f = -∫₀^∞ P_t f^c dt`** (Eq. 18). -/
def poissonCorrector (W : RPWindow α μ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  -∫ t in Set.Ioi (0 : ℝ), W.op t.toNNReal (centeredObs μ f)

/-- Unfolding lemma for `RPWindow.poissonCorrector`. -/
theorem poissonCorrector_def (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    W.poissonCorrector f = -∫ t in Set.Ioi (0 : ℝ), W.op t.toNNReal (centeredObs μ f) := by
  rw [poissonCorrector]

/-- **Residual reduced resolvent** `ℛ_N^{(0)} g = -∫₀^∞ R_N(t) g dt` (Eq. 21a). -/
def poissonRemainder (W : RPWindow α μ) (g : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  -∫ t in Set.Ioi (0 : ℝ), W.remainderOp t g

/-- Unfolding lemma for `RPWindow.poissonRemainder`. -/
theorem poissonRemainder_def (W : RPWindow α μ) (g : Lp ℂ 2 μ) :
    W.poissonRemainder g = -∫ t in Set.Ioi (0 : ℝ), W.remainderOp t g := by
  rw [poissonRemainder]

/-- Zero mean property `μ(u_f) = 0` of the Poisson corrector (Eq. 17b). -/
@[simp, grind =]
theorem l2Mean_poissonCorrector (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    l2Mean μ (W.poissonCorrector f) = 0 := by
  rw [poissonCorrector_def, (l2Mean μ).map_neg]
  have hint := (W.integrableOn_op_centeredObs f).integrable
  rw [← (l2Mean μ).integral_comp_comm hint]
  have hzero : (fun t : ℝ ↦ l2Mean μ (W.op t.toNNReal (centeredObs μ f))) = fun _ ↦ (0 : ℂ) := by
    ext t
    rw [W.l2Mean_op, l2Mean_centeredObs]
  rw [hzero]
  simp

private lemma apply_eq_of_pmap_eq {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] {A B : X →ₗ.[𝕜] Y} (h : A = B) {x : X}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  cases h
  rfl

/-- **Domain membership & Poisson equation `K u_f = f^c`** (Eq. 17a), proved directly via
`generator_integral_orbit` and closedness of the complex generator `K`. -/
theorem poissonCorrector_mem_domain_and_apply (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    ∃ hu : W.poissonCorrector f ∈ W.generator.domain,
      W.generator ⟨W.poissonCorrector f, hu⟩ = centeredObs μ f := by
  let S := W.semigroup
  let fc := centeredObs μ f
  let u : ℝ → Lp ℂ 2 μ := fun T ↦ -∫ t in Set.Ioc 0 T, S.realOperator t fc
  have hu_mem : ∀ T : ℝ, u T ∈ W.generator.domain := fun T ↦ by
    rw [W.generator_def, S.complexGenerator_domain, S.mem_complexDomain_iff]
    exact S.domain.neg_mem (S.integral_orbit_mem_domain fc T)
  have hu_apply : ∀ T : ℝ,
      W.generator ⟨u T, hu_mem T⟩ = fc - S.realOperator T fc := fun T ↦ by
    have hmem0 : (∫ t in Set.Ioc 0 T, S.realOperator t fc) ∈ S.domain :=
      S.integral_orbit_mem_domain fc T
    have hmemSC : (∫ t in Set.Ioc 0 T, S.realOperator t fc) ∈
        (S.complexGenerator W.isComplexLinear).domain := by
      rw [S.complexGenerator_domain, S.mem_complexDomain_iff]
      exact hmem0
    have hmemC : (∫ t in Set.Ioc 0 T, S.realOperator t fc) ∈ W.generator.domain := by
      rw [W.generator_def]
      exact hmemSC
    have hgen0 : S.generator ⟨∫ t in Set.Ioc 0 T, S.realOperator t fc, by
        rw [S.generator_domain]; exact hmem0⟩ = S.realOperator T fc - fc :=
      S.generator_integral_orbit fc T
    have hc : W.generator ⟨u T, hu_mem T⟩ =
        -W.generator ⟨∫ t in Set.Ioc 0 T, S.realOperator t fc, hmemC⟩ := by
      have hneg : (⟨u T, hu_mem T⟩ : W.generator.domain) =
          -⟨∫ t in Set.Ioc 0 T, S.realOperator t fc, hmemC⟩ := Subtype.ext rfl
      rw [hneg, LinearPMap.map_neg]
    have hgenC : W.generator ⟨∫ t in Set.Ioc 0 T, S.realOperator t fc, hmemC⟩ =
        (S.complexGenerator W.isComplexLinear)
          ⟨∫ t in Set.Ioc 0 T, S.realOperator t fc, hmemSC⟩ :=
      apply_eq_of_pmap_eq W.generator_def hmemC hmemSC
    rw [hc, hgenC, S.complexGenerator_apply W.isComplexLinear, hgen0]
    abel
  have hint : IntegrableOn (fun t : ℝ ↦ S.realOperator t fc) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ S.realOperator t fc) = fun t : ℝ ↦ W.op t.toNNReal fc := by
      ext t
      rw [W.op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
        StronglyContinuousSemigroup.realOperator_def]
    rw [heq]
    exact W.integrableOn_op_centeredObs f
  have hu_lim : Tendsto u atTop (𝓝 (W.poissonCorrector f)) := by
    have heq_p : W.poissonCorrector f = -∫ t in Set.Ioi (0 : ℝ), S.realOperator t fc := by
      rw [W.poissonCorrector_def]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [W.op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
        StronglyContinuousSemigroup.realOperator_def]
    rw [heq_p]
    have h1 := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id).neg
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp [u, intervalIntegral.integral_of_le hT]
  have hKu_lim : Tendsto (fun T : ℝ ↦ W.generator ⟨u T, hu_mem T⟩) atTop (𝓝 fc) := by
    have h_op : Tendsto (fun T : ℝ ↦ S.realOperator T fc) atTop (𝓝 0) := by
      have heq : (fun T : ℝ ↦ S.realOperator T fc) = fun T : ℝ ↦ W.op T.toNNReal fc := by
        ext t
        rw [W.op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
          StronglyContinuousSemigroup.realOperator_def]
      rw [heq]
      exact W.tendsto_op_centeredObs_atTop_zero f
    have hop : Tendsto (fun T : ℝ ↦ fc - S.realOperator T fc) atTop (𝓝 (fc - 0)) :=
      tendsto_const_nhds.sub h_op
    rw [sub_zero] at hop
    exact hop.congr (fun T ↦ (hu_apply T).symm)
  exact (S.isClosed_complexGenerator W.isComplexLinear).mem_domain_of_tendsto hu_mem hu_lim hKu_lim

/-- Domain membership `W.poissonCorrector f ∈ W.generator.domain`. -/
theorem poissonCorrector_mem_domain (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    W.poissonCorrector f ∈ W.generator.domain :=
  (W.poissonCorrector_mem_domain_and_apply f).choose

/-- **Poisson equation `K u_f = f^c`** (Eq. 17a). -/
@[simp, grind =]
theorem poissonCorrector_apply_generator (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    W.generator ⟨W.poissonCorrector f, W.poissonCorrector_mem_domain f⟩ = centeredObs μ f :=
  (W.poissonCorrector_mem_domain_and_apply f).choose_spec

/-- **RP-resolvent expansion of the Poisson corrector** (Eq. 19):
`u_f = ∑_{j=1}^N ∑_{k=0}^{m_j-1} ((-1)^k / λ_j^{k+1}) N_j^k Π_j f^c + ℛ_N^{(0)} f^c`. -/
theorem poissonCorrector_rp_expansion (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    W.poissonCorrector f =
      (∑ j : Fin W.numBlocks,
        rpBlockInverse W.generator (W.resonance j) (W.order j) (centeredObs μ f)) +
        W.poissonRemainder (centeredObs μ f) := by
  let fc := centeredObs μ f
  have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ j : Fin W.numBlocks,
      rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) fc) (Set.Ioi 0) :=
    integrableOn_finset_sum Finset.univ fun j _ ↦
      integrableOn_rpBlockExp_apply W.generator (W.resonance_re_lt_zero j) (W.order j) fc
  have hrem_int : IntegrableOn (fun t : ℝ ↦ W.remainderOp t fc) (Set.Ioi 0) :=
    W.integrableOn_remainderOp_apply fc
  have heq : (fun t : ℝ ↦ W.op t.toNNReal fc) =
      fun t : ℝ ↦
        (∑ j : Fin W.numBlocks, rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) fc) +
        W.remainderOp t fc := by
    funext t
    have hexp := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T fc) (W.semigroup_rp_expansion t)
    rw [_root_.add_apply, _root_.add_apply, centeringProj_centeredObs, zero_add,
      _root_.sum_apply] at hexp
    exact hexp
  rw [poissonCorrector_def, heq, MeasureTheory.integral_add hsum_int hrem_int, neg_add,
    poissonRemainder_def]
  congr 1
  rw [integral_finset_sum Finset.univ fun j _ ↦
    integrableOn_rpBlockExp_apply W.generator (W.resonance_re_lt_zero j) (W.order j) fc,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact neg_integral_rpBlockExp_eq_rpBlockInverse W.generator (W.resonance_re_lt_zero j)
    (W.order j) fc

/-- **`L²_μ` norm bound on the residual Poisson term** (Eq. 21b):
`‖ℛ_N^{(0)} g‖ ≤ (M_N / ε_N) ‖g‖`. -/
theorem norm_poissonRemainder_le (W : RPWindow α μ) (g : Lp ℂ 2 μ) :
    ‖W.poissonRemainder g‖ ≤ (W.remConst / W.remRate) * ‖g‖ := by
  rw [poissonRemainder_def, norm_neg]
  have h1 : ‖∫ t in Set.Ioi (0 : ℝ), W.remainderOp t g‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖W.remainderOp t g‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ (W.remConst * ‖g‖) * (t ^ 0 * Real.exp (-(W.remRate * t))))
      (Set.Ioi 0) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 W.remRate_pos).const_mul (W.remConst * ‖g‖)
  have hle : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ‖W.remainderOp t g‖ ≤ (W.remConst * ‖g‖) * (t ^ 0 * Real.exp (-(W.remRate * t))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t ht ↦ ?_
    simpa [pow_zero, one_mul, neg_mul] using W.norm_remainderOp_apply_le ht.le g
  have h2 : ∫ t in Set.Ioi (0 : ℝ), ‖W.remainderOp t g‖ ≤
      ∫ t in Set.Ioi (0 : ℝ),
        (W.remConst * ‖g‖) * (t ^ 0 * Real.exp (-(W.remRate * t))) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_rhs hle
  have h3 : ∫ t in Set.Ioi (0 : ℝ),
      (W.remConst * ‖g‖) * (t ^ 0 * Real.exp (-(W.remRate * t))) =
      (W.remConst / W.remRate) * ‖g‖ := by
    rw [MeasureTheory.integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 W.remRate_pos]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    ring
  exact h1.trans (h2.trans_eq h3)

/-- Specialization of `norm_poissonRemainder_le` to `centeredObs μ f` (Eq. 21b). -/
theorem norm_poissonRemainder_centeredObs_le (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    ‖W.poissonRemainder (centeredObs μ f)‖ ≤ (W.remConst / W.remRate) * ‖centeredObs μ f‖ :=
  W.norm_poissonRemainder_le (centeredObs μ f)

/-- Domain membership `W.poissonRemainder (centeredObs μ f) ∈ W.generator.domain`. -/
theorem poissonRemainder_centeredObs_mem_domain (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    W.poissonRemainder (centeredObs μ f) ∈ W.generator.domain := by
  have heq : W.poissonRemainder (centeredObs μ f) =
      W.poissonCorrector f -
        ∑ j : Fin W.numBlocks,
          rpBlockInverse W.generator (W.resonance j) (W.order j) (centeredObs μ f) := by
    rw [W.poissonCorrector_rp_expansion f]
    abel
  rw [heq]
  refine W.generator.domain.sub_mem (W.poissonCorrector_mem_domain f)
    (W.generator.domain.sum_mem fun j _ ↦ ?_)
  exact rpBlockInverse_mem_domain (W.isFinitePole j).isIsolated (W.order j) (centeredObs μ f)

/-- **Residual reduced-resolvent generator equation** (Eq. 20):
`K (ℛ_N^{(0)} f^c) = (I - Π₀ - ∑_{j=1}^N Π_j) f^c`. -/
theorem poissonRemainder_apply_generator (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    W.generator ⟨W.poissonRemainder (centeredObs μ f),
        W.poissonRemainder_centeredObs_mem_domain f⟩ =
      (1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) (centeredObs μ f) := by
  let fc := centeredObs μ f
  let blockSum := ∑ j : Fin W.numBlocks,
    rpBlockInverse W.generator (W.resonance j) (W.order j) fc
  have hblock_mem : blockSum ∈ W.generator.domain :=
    W.generator.domain.sum_mem fun j _ ↦
      rpBlockInverse_mem_domain (W.isFinitePole j).isIsolated (W.order j) fc
  have hsub_dom : (⟨W.poissonRemainder fc, W.poissonRemainder_centeredObs_mem_domain f⟩ :
      W.generator.domain) =
      ⟨W.poissonCorrector f, W.poissonCorrector_mem_domain f⟩ - ⟨blockSum, hblock_mem⟩ := by
    apply Subtype.ext
    change W.poissonRemainder fc = W.poissonCorrector f - blockSum
    rw [W.poissonCorrector_rp_expansion f]
    abel
  have hblock_apply : W.generator ⟨blockSum, hblock_mem⟩ =
      ∑ j : Fin W.numBlocks, W.proj j fc := by
    let g : Fin W.numBlocks → W.generator.domain := fun j ↦
      ⟨rpBlockInverse W.generator (W.resonance j) (W.order j) fc,
        rpBlockInverse_mem_domain (W.isFinitePole j).isIsolated (W.order j) fc⟩
    have hsum : (⟨blockSum, hblock_mem⟩ : W.generator.domain) = ∑ j : Fin W.numBlocks, g j := by
      apply Subtype.ext
      simp [blockSum, g]
    rw [hsum]
    change W.generator.toFun (∑ j : Fin W.numBlocks, g j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact apply_rpBlockInverse (W.isFinitePole j) (W.resonance_ne_zero j) fc
  rw [hsub_dom, LinearPMap.map_sub, W.poissonCorrector_apply_generator f, hblock_apply]
  simp only [_root_.sub_apply, one_apply_eq_self, _root_.sum_apply, proj_def]
  rw [centeringProj_centeredObs, sub_zero]

end RPWindow

end SemigroupRPWindow

section Witness

/-- **Non-vacuity witness** for `RPWindow`: the trivial probability space `PUnit` with
`Measure.dirac ()` and identity semigroup admits a valid `RPWindow` with `N = 0`. -/
theorem exists_rpWindow_punit :
    ∃ W : RPWindow PUnit (Measure.dirac ()), W.numBlocks = 0 := by
  let μ : Measure PUnit := Measure.dirac ()
  let S : @StronglyContinuousSemigroup (Lp ℂ 2 μ) _ NormedSpace.complexToReal :=
    @StronglyContinuousSemigroup.id (Lp ℂ 2 μ) _ NormedSpace.complexToReal
  have hS : S.IsComplexLinear := S.isComplexLinear_iff.mpr fun t z x ↦ by
    simp [S, StronglyContinuousSemigroup.id_apply]
  refine ⟨{
    semigroup := S
    isComplexLinear := hS
    numBlocks := 0
    resonance := fun j ↦ Fin.elim0 j
    order := fun j ↦ Fin.elim0 j
    remConst := 1
    remRate := 1
    map_const_one := fun t ↦
      @StronglyContinuousSemigroup.id_apply_apply (Lp ℂ 2 μ) _ NormedSpace.complexToReal t _
    l2Mean_map := fun t f ↦
      congrArg (l2Mean μ)
        (@StronglyContinuousSemigroup.id_apply_apply (Lp ℂ 2 μ) _ NormedSpace.complexToReal t f)
    resonance_re_lt_zero := fun j ↦ Fin.elim0 j
    isFinitePole := fun j ↦ Fin.elim0 j
    remConst_pos := zero_lt_one
    remRate_pos := zero_lt_one
    rem_norm_le := fun t _ ↦ ?_ }, rfl⟩
  have hzero : S.complexLinearOperator hS t.toNNReal - centeringProj μ -
      ∑ j : Fin 0, rpBlockExp (S.complexGenerator hS) (Fin.elim0 j) (Fin.elim0 j) (t : ℂ) = 0 := by
    ext1 f
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, _root_.sub_apply,
      _root_.zero_apply, StronglyContinuousSemigroup.complexLinearOperator_apply,
      centeringProj_apply]
    rw [show S t.toNNReal f = f from
      @StronglyContinuousSemigroup.id_apply_apply (Lp ℂ 2 μ) _ NormedSpace.complexToReal
        t.toNNReal f]
    have hc : f = Lp.const 2 μ (l2Mean μ f) := by
      apply Lp.ext
      have hf := Lp.coeFn_const 2 μ (l2Mean μ f)
      have hconst : (fun x : PUnit ↦ (f : PUnit → ℂ) x) = fun _ ↦ (f : PUnit → ℂ) () :=
        funext fun x ↦ congrArg (f : PUnit → ℂ) (Subsingleton.elim x ())
      have hmean : l2Mean μ f = (f : PUnit → ℂ) () := by
        rw [l2Mean_apply, hconst, integral_const]
        simp [μ, measureReal_def]
      have hae : (f : PUnit → ℂ) =ᵐ[μ] fun _ ↦ l2Mean μ f :=
        ae_of_all _ fun _ ↦ by rw [hmean]
      exact hae.trans hf.symm
    exact sub_eq_zero.mpr hc
  rw [hzero, norm_zero]
  positivity

end Witness

end Papers.arxiv_2609_02614

end
