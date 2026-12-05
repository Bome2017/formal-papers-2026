module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2606_26065.DyadicSpaces
public import Papers.arxiv_2606_26065.WickChaosExtension

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.Basic
import Papers.arxiv_2606_26065.WickDecoupling
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Closed Centered Second Wiener Chaos Subspaces and Volterra Closure

Constructs the closed centered second Wiener chaos subspaces in `L²(Ω, P)` for both same-family
isonormal Gaussian processes (`wickSecondChaosSubmodule`) and decoupled pairs
(`decoupledSecondChaosSubmodule`), proves their exact frame correspondence with
`ProbabilityTheory.wienerChaosSubmodule _ 2`, proves centering (`∫ ω, F ω ∂P = 0`) and
orthogonality to degree-0 and degree-1 chaoses, establishes membership of scalar pairings
`ω ↦ ⟪Z(ω) c, e⟫` for `decoupledChaosOperator` and `wickChaosOperator`, and proves stability
under `L²`-convergent limits and Volterra time integrals.

## Main declarations

* `Papers.arxiv_2606_26065.wickSecondChaosSubmodule`,
  `Papers.arxiv_2606_26065.decoupledSecondChaosSubmodule`: closed centered second Wiener chaos
  subspaces in `Lp ℝ 2 P`.
* `Papers.arxiv_2606_26065.compMeasurePreserving_wienerChaos_two_le_wick`,
  `Papers.arxiv_2606_26065.wickPairLp_eq_compMeasurePreserving_wienerChaos`,
  `Papers.arxiv_2606_26065.decoupledPairLp_eq_compMeasurePreserving_wienerChaos`: exact
  finite-frame correspondence with `ProbabilityTheory.wienerChaosSubmodule _ 2`.
* `Papers.arxiv_2606_26065.integral_eq_zero_of_mem_wickSecondChaosSubmodule`,
  `Papers.arxiv_2606_26065.integral_eq_zero_of_mem_decoupledSecondChaosSubmodule`,
  `Papers.arxiv_2606_26065.inner_isonormal_eq_zero_of_mem_wickSecondChaosSubmodule`:
  centering and orthogonality to degree-0 and degree-1 Gaussian chaoses.
* `Papers.arxiv_2606_26065.mem_decoupledSecondChaos_eval_decoupledChaosOperator`,
  `Papers.arxiv_2606_26065.mem_wickSecondChaos_eval_wickChaosOperator`: second-chaos membership
  of all scalar pairings of `decoupledChaosOperator` and `wickChaosOperator`.
* `Papers.arxiv_2606_26065.mem_closed_submodule_Lp_of_setIntegral_Ioc_continuous`,
  `Papers.arxiv_2606_26065.mem_closed_submodule_Lp_of_volterraKernelIntegral`: stability under
  Volterra integrals on `[0, T]`.

## Source correspondence

Supports the centered second-chaos assertions in Section 1.3 (`\eqref{eq:dec-block}`,
`\eqref{eq:wick-block}`) and Theorem `thm:pathwise` (`zgq123456.tex:1143, 1151`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Closed Centered Second-Chaos Subspaces in `L²(Ω, P)` -/

section SecondChaosDefs

private lemma memLp_wickPair {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (u v : ℋ) :
    MemLp (fun ω ↦ W u ω * W v ω - ⟪u, v⟫) 2 P := by
  simpa only [ENNReal.ofReal_ofNat, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    smul_eq_mul, mul_one] using
    memLp_doubleSum_isonormal hW hW (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
      (fun _ _ ↦ ⟪u, v⟫) (fun _ _ ↦ (1 : ℝ)) zero_lt_two

/-- Elementary Wick-centered degree-two generator `W(u) W(v) - ⟪u, v⟫` in `Lp ℝ 2 P`. -/
def wickPairLp {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (u v : ℋ) : Lp ℝ 2 P :=
  (memLp_wickPair hW u v).toLp _

lemma coeFn_wickPairLp {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (u v : ℋ) :
    (⇑(wickPairLp hW u v) : Ω → ℝ) =ᵐ[P] fun ω ↦ W u ω * W v ω - ⟪u, v⟫ :=
  (memLp_wickPair hW u v).coeFn_toLp

/-- Algebraic span of elementary centered Wick pairs `{W(u) W(v) - ⟪u, v⟫}` in `Lp ℝ 2 P`. -/
def wickSecondChaosSpan {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ {F : Lp ℝ 2 P | ∃ u v : ℋ, F = wickPairLp hW u v}

/-- Closed centered second Wiener chaos subspace for an isonormal Gaussian process `W`. -/
def wickSecondChaosSubmodule {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) : Submodule ℝ (Lp ℝ 2 P) :=
  (wickSecondChaosSpan hW).topologicalClosure

/-- `wickSecondChaosSubmodule hW` is topologically closed in `Lp ℝ 2 P`. -/
theorem isClosed_wickSecondChaosSubmodule {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) :
    IsClosed (wickSecondChaosSubmodule hW : Set (Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

lemma wickPairLp_mem_wickSecondChaosSpan {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (u v : ℋ) :
    wickPairLp hW u v ∈ wickSecondChaosSpan hW :=
  Submodule.subset_span ⟨u, v, rfl⟩

lemma wickPairLp_mem_wickSecondChaosSubmodule {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (u v : ℋ) :
    wickPairLp hW u v ∈ wickSecondChaosSubmodule hW :=
  Submodule.le_topologicalClosure _ (wickPairLp_mem_wickSecondChaosSpan hW u v)

lemma mem_wickSecondChaosSubmodule_of_ae_eq {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {u v : ℋ}
    (hF : (⇑F : Ω → ℝ) =ᵐ[P] fun ω ↦ W u ω * W v ω - ⟪u, v⟫) :
    F ∈ wickSecondChaosSubmodule hW := by
  have heq : F = wickPairLp hW u v := Lp.ext (hF.trans (coeFn_wickPairLp hW u v).symm)
  exact heq ▸ wickPairLp_mem_wickSecondChaosSubmodule hW u v

lemma wickPairLp_add_left {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (u₁ u₂ v : ℋ) :
    wickPairLp hW (u₁ + u₂) v = wickPairLp hW u₁ v + wickPairLp hW u₂ v := by
  apply Lp.ext
  filter_upwards [coeFn_wickPairLp hW (u₁ + u₂) v,
    Lp.coeFn_add (wickPairLp hW u₁ v) (wickPairLp hW u₂ v),
    coeFn_wickPairLp hW u₁ v, coeFn_wickPairLp hW u₂ v] with ω h0 hadd h1 h2
  simp only [Pi.add_apply] at hadd
  rw [h0, hadd, h1, h2, map_add, Pi.add_apply, inner_add_left]
  ring

lemma wickPairLp_smul_left {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (c : ℝ) (u v : ℋ) :
    wickPairLp hW (c • u) v = c • wickPairLp hW u v := by
  apply Lp.ext
  filter_upwards [coeFn_wickPairLp hW (c • u) v,
    Lp.coeFn_smul c (wickPairLp hW u v), coeFn_wickPairLp hW u v] with ω h0 hsm h1
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rw [h0, hsm, h1, map_smul, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
  ring

lemma wickPairLp_add_right {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (u v₁ v₂ : ℋ) :
    wickPairLp hW u (v₁ + v₂) = wickPairLp hW u v₁ + wickPairLp hW u v₂ := by
  apply Lp.ext
  filter_upwards [coeFn_wickPairLp hW u (v₁ + v₂),
    Lp.coeFn_add (wickPairLp hW u v₁) (wickPairLp hW u v₂),
    coeFn_wickPairLp hW u v₁, coeFn_wickPairLp hW u v₂] with ω h0 hadd h1 h2
  simp only [Pi.add_apply] at hadd
  rw [h0, hadd, h1, h2, map_add, Pi.add_apply, inner_add_right]
  ring

lemma wickPairLp_smul_right {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (c : ℝ) (u v : ℋ) :
    wickPairLp hW u (c • v) = c • wickPairLp hW u v := by
  apply Lp.ext
  filter_upwards [coeFn_wickPairLp hW u (c • v),
    Lp.coeFn_smul c (wickPairLp hW u v), coeFn_wickPairLp hW u v] with ω h0 hsm h1
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rw [h0, hsm, h1, map_smul, Pi.smul_apply, smul_eq_mul, real_inner_smul_right]
  ring

private lemma memLp_decoupledPair {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) (u : ℋ₁) (v : ℋ₂) :
    MemLp (fun ω ↦ W1 u ω * W2 v ω) 2 P := by
  simpa only [ENNReal.ofReal_ofNat, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    sub_zero, smul_eq_mul, mul_one] using
    memLp_doubleSum_isonormal hW1 hW2 (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
      (fun _ _ ↦ 0) (fun _ _ ↦ (1 : ℝ)) zero_lt_two

/-- Elementary decoupled degree-two generator `W₁(u) W₂(v)` in `Lp ℝ 2 P`. -/
def decoupledPairLp {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) (u : ℋ₁) (v : ℋ₂) :
    Lp ℝ 2 P :=
  (memLp_decoupledPair hW1 hW2 u v).toLp _

lemma coeFn_decoupledPairLp {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) (u : ℋ₁) (v : ℋ₂) :
    (⇑(decoupledPairLp hW1 hW2 u v) : Ω → ℝ) =ᵐ[P] fun ω ↦ W1 u ω * W2 v ω :=
  (memLp_decoupledPair hW1 hW2 u v).coeFn_toLp

/-- Algebraic span of decoupled elementary products `{W₁(u) W₂(v)}` in `Lp ℝ 2 P`. -/
def decoupledSecondChaosSpan {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) :
    Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ {F : Lp ℝ 2 P | ∃ (u : ℋ₁) (v : ℋ₂), F = decoupledPairLp hW1 hW2 u v}

/-- Closed centered second Wiener chaos subspace for two independent isonormal processes. -/
def decoupledSecondChaosSubmodule {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (decoupledSecondChaosSpan hW1 hW2).topologicalClosure

/-- `decoupledSecondChaosSubmodule hW1 hW2` is topologically closed in `Lp ℝ 2 P`. -/
theorem isClosed_decoupledSecondChaosSubmodule {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) :
    IsClosed (decoupledSecondChaosSubmodule hW1 hW2 : Set (Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

lemma decoupledPairLp_mem_decoupledSecondChaosSpan {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) (u : ℋ₁) (v : ℋ₂) :
    decoupledPairLp hW1 hW2 u v ∈ decoupledSecondChaosSpan hW1 hW2 :=
  Submodule.subset_span ⟨u, v, rfl⟩

lemma decoupledPairLp_mem_decoupledSecondChaosSubmodule {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂]
    [InnerProductSpace ℝ ℋ₂] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) (u : ℋ₁) (v : ℋ₂) :
    decoupledPairLp hW1 hW2 u v ∈ decoupledSecondChaosSubmodule hW1 hW2 :=
  Submodule.le_topologicalClosure _ (decoupledPairLp_mem_decoupledSecondChaosSpan hW1 hW2 u v)

lemma mem_decoupledSecondChaosSubmodule_of_ae_eq {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) {F : Lp ℝ 2 P}
    {u : ℋ₁} {v : ℋ₂} (hF : (⇑F : Ω → ℝ) =ᵐ[P] fun ω ↦ W1 u ω * W2 v ω) :
    F ∈ decoupledSecondChaosSubmodule hW1 hW2 := by
  have heq : F = decoupledPairLp hW1 hW2 u v :=
    Lp.ext (hF.trans (coeFn_decoupledPairLp hW1 hW2 u v).symm)
  exact heq ▸ decoupledPairLp_mem_decoupledSecondChaosSubmodule hW1 hW2 u v

lemma decoupledPairLp_add_left {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) (u₁ u₂ : ℋ₁) (v : ℋ₂) :
    decoupledPairLp hW1 hW2 (u₁ + u₂) v =
      decoupledPairLp hW1 hW2 u₁ v + decoupledPairLp hW1 hW2 u₂ v := by
  apply Lp.ext
  filter_upwards [coeFn_decoupledPairLp hW1 hW2 (u₁ + u₂) v,
    Lp.coeFn_add (decoupledPairLp hW1 hW2 u₁ v) (decoupledPairLp hW1 hW2 u₂ v),
    coeFn_decoupledPairLp hW1 hW2 u₁ v, coeFn_decoupledPairLp hW1 hW2 u₂ v] with ω h0 hadd h1 h2
  simp only [Pi.add_apply] at hadd
  rw [h0, hadd, h1, h2, map_add, Pi.add_apply]
  ring

lemma decoupledPairLp_smul_left {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (c : ℝ) (u : ℋ₁) (v : ℋ₂) :
    decoupledPairLp hW1 hW2 (c • u) v = c • decoupledPairLp hW1 hW2 u v := by
  apply Lp.ext
  filter_upwards [coeFn_decoupledPairLp hW1 hW2 (c • u) v,
    Lp.coeFn_smul c (decoupledPairLp hW1 hW2 u v),
    coeFn_decoupledPairLp hW1 hW2 u v] with ω h0 hsm h1
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rw [h0, hsm, h1, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma decoupledPairLp_add_right {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P) (u : ℋ₁) (v₁ v₂ : ℋ₂) :
    decoupledPairLp hW1 hW2 u (v₁ + v₂) =
      decoupledPairLp hW1 hW2 u v₁ + decoupledPairLp hW1 hW2 u v₂ := by
  apply Lp.ext
  filter_upwards [coeFn_decoupledPairLp hW1 hW2 u (v₁ + v₂),
    Lp.coeFn_add (decoupledPairLp hW1 hW2 u v₁) (decoupledPairLp hW1 hW2 u v₂),
    coeFn_decoupledPairLp hW1 hW2 u v₁, coeFn_decoupledPairLp hW1 hW2 u v₂] with ω h0 hadd h1 h2
  simp only [Pi.add_apply] at hadd
  rw [h0, hadd, h1, h2, map_add, Pi.add_apply]
  ring

lemma decoupledPairLp_smul_right {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (c : ℝ) (u : ℋ₁) (v : ℋ₂) :
    decoupledPairLp hW1 hW2 u (c • v) = c • decoupledPairLp hW1 hW2 u v := by
  apply Lp.ext
  filter_upwards [coeFn_decoupledPairLp hW1 hW2 u (c • v),
    Lp.coeFn_smul c (decoupledPairLp hW1 hW2 u v),
    coeFn_decoupledPairLp hW1 hW2 u v] with ω h0 hsm h1
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rw [h0, hsm, h1, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

end SecondChaosDefs

/-! ### 2. Identification with `ProbabilityTheory.wienerChaosSubmodule` and Orthogonality -/

section WienerChaosIdentification

private lemma hermite_two_eq :
    Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.hermite_succ, Polynomial.hermite_one,
    Polynomial.derivative_X]
  ring

private lemma gaussianHermitePiBasis_single_one_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    (⇑(TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i 1 + Pi.single j 1)) :
      (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ x i * x j := by
  let idx : ι → ℕ := Pi.single i 1 + Pi.single j 1
  change (⇑(TauCeti.gaussianHermitePiBasis ℝ ι idx) : (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ x i * x j
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis (𝕜 := ℝ) ι idx] with x hx
  rw [hx]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hidx_i : idx i = 1 := by simp [idx, hij]
  have hidx_j : idx j = 1 := by simp [idx, hij.symm]
  have hidx_ne : ∀ k : ι, k ≠ i → k ≠ j → idx k = 0 := fun k hki hkj ↦ by
    simp [idx, hki, hkj]
  have hprod : ∏ k : ι, Polynomial.aeval (x k) (Polynomial.hermite (idx k)) /
        Real.sqrt (((idx k).factorial : ℝ)) =
      (Polynomial.aeval (x i) (Polynomial.hermite 1) / Real.sqrt ((1 : ℕ).factorial : ℝ)) *
        (Polynomial.aeval (x j) (Polynomial.hermite 1) / Real.sqrt ((1 : ℕ).factorial : ℝ)) := by
    have hsplit : ∏ k : ι, Polynomial.aeval (x k) (Polynomial.hermite (idx k)) /
          Real.sqrt (((idx k).factorial : ℝ)) =
        (∏ k ∈ ({i, j} : Finset ι), Polynomial.aeval (x k) (Polynomial.hermite (idx k)) /
          Real.sqrt (((idx k).factorial : ℝ))) *
        (∏ k ∈ Finset.univ \ ({i, j} : Finset ι), Polynomial.aeval (x k)
          (Polynomial.hermite (idx k)) / Real.sqrt (((idx k).factorial : ℝ))) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right]
      congr 1; ext k; simp
    rw [hsplit]
    have h1 : (∏ k ∈ Finset.univ \ ({i, j} : Finset ι), Polynomial.aeval (x k)
        (Polynomial.hermite (idx k)) /
        Real.sqrt (((idx k).factorial : ℝ))) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          not_or, true_and] at hk
        simp [hidx_ne k hk.1 hk.2, Polynomial.hermite_zero]
    rw [h1, mul_one, Finset.prod_pair hij, hidx_i, hidx_j]
  simp [hprod, Polynomial.aeval_X]

private lemma gaussianHermitePiBasis_single_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) :
    (⇑(TauCeti.gaussianHermitePiBasis ℝ ι (Pi.single i 2)) :
      (ι → ℝ) → ℝ) =ᵐ[γ[ι]] fun x ↦ (x i ^ 2 - 1) / √2 := by
  let idx : ι → ℕ := Pi.single i 2
  change (⇑(TauCeti.gaussianHermitePiBasis ℝ ι idx) : (ι → ℝ) → ℝ) =ᵐ[γ[ι]]
    fun x ↦ (x i ^ 2 - 1) / √2
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis (𝕜 := ℝ) ι idx] with x hx
  rw [hx]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hprod : ∏ k : ι, Polynomial.aeval (x k) (Polynomial.hermite (idx k)) /
        Real.sqrt (((idx k).factorial : ℝ)) =
      Polynomial.aeval (x i) (Polynomial.hermite 2) / Real.sqrt ((2 : ℕ).factorial : ℝ) := by
    have h1 : Finset.prod Finset.univ (fun k : ι ↦
        Polynomial.aeval (x k) (Polynomial.hermite (idx k)) /
          Real.sqrt (((idx k).factorial : ℝ))) =
        Polynomial.aeval (x i) (Polynomial.hermite (idx i)) /
          Real.sqrt (((idx i).factorial : ℝ)) := by
      refine Finset.prod_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      have hk0 : idx k = 0 := Pi.single_eq_of_ne hki 2
      simp [hk0, Polynomial.hermite_zero]
    rw [h1, show idx i = 2 from Pi.single_eq_same i 2]
  rw [hprod, hermite_two_eq]
  simp [Nat.factorial_two, sq]

private lemma multiIndexFiber_two_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} (ha : a ∈ multiIndexFiber ι 2) :
    (∃ i : ι, a = Pi.single i 2) ∨
      ∃ i j : ι, i ≠ j ∧ a = Pi.single i 1 + Pi.single j 1 := by
  rw [mem_multiIndexFiber_iff] at ha
  by_cases h2 : ∃ i : ι, a i = 2
  · obtain ⟨i, hi⟩ := h2
    refine Or.inl ⟨i, funext fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; simp [hi]
    · have hsum : a i + a k ≤ ∑ j : ι, a j := by
        have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({i, k} : Finset ι)) (f := a)
        rwa [Finset.sum_pair (Ne.symm hki)] at hle
      simp only [Pi.single_apply, hki, ↓reduceIte]
      omega
  · push Not at h2
    have hle1 : ∀ k : ι, a k ≤ 1 := fun k ↦ by
      have hk : a k ≤ ∑ j : ι, a j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      have := h2 k
      omega
    let s : Finset ι := Finset.univ.filter (fun k ↦ a k = 1)
    have hcard : s.card = 2 := by
      have hsum_s : ∑ k ∈ s, a k = 2 := by
        refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ ?_).trans ha
        dsimp only [s] at hks
        rw [Finset.mem_filter] at hks
        have : a k ≠ 1 := fun h ↦ hks ⟨Finset.mem_univ k, h⟩
        have := hle1 k
        have := h2 k
        omega
      have hcard_eq : (∑ k ∈ s, a k) = s.card := by
        calc ∑ k ∈ s, a k = ∑ _ ∈ s, 1 :=
              Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
          _ = s.card := by simp
      omega
    obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hcard
    refine Or.inr ⟨i, j, hij, funext fun k ↦ ?_⟩
    have hi_mem : i ∈ s := by rw [hs]; simp
    have hj_mem : j ∈ s := by rw [hs]; simp
    have his : a i = 1 := (Finset.mem_filter.mp hi_mem).2
    have hjs : a j = 1 := (Finset.mem_filter.mp hj_mem).2
    by_cases hki : k = i
    · subst hki; simp [hij, his]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm, hjs]
      · have hk_not : k ∉ s := by rw [hs]; simp [hki, hkj]
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk_not
        have := hle1 k
        simp only [Pi.add_apply, Pi.single_apply, hki, hkj, ↓reduceIte, add_zero]
        omega

/-- Coordinate map `ω ↦ (i ↦ W (e i) ω)` is measure-preserving into `γ[Fin m]` when `e` is
orthonormal. -/
theorem measurePreserving_orthonormal_pi {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) {m : ℕ} {e : Fin m → ℋ}
    (he : Orthonormal ℝ e) :
    MeasurePreserving (fun ω i ↦ W (e i) ω) P γ[Fin m] :=
  ⟨Measurable.of_eval fun i ↦ hW.measurable (e i),
    (isIsonormalProcess_hasLaw_pi_of_orthonormal hW he).map_eq⟩

/-- Every element of `ProbabilityTheory.wienerChaosSubmodule (Fin m) 2` pulled back along an
orthonormal frame `(e_i)` lies in `wickSecondChaosSpan hW`. -/
theorem compMeasurePreserving_wienerChaos_two_le_wick {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) {m : ℕ} {e : Fin m → ℋ}
    (he : Orthonormal ℝ e) {G : Lp ℝ 2 γ[Fin m]}
    (hG : G ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m) 2) :
    Lp.compMeasurePreservingₗᵢ ℝ (fun ω i ↦ W (e i) ω)
        (measurePreserving_orthonormal_pi hW he) G ∈
      wickSecondChaosSpan hW := by
  let _ := hW.isProbabilityMeasure
  let hmp := measurePreserving_orthonormal_pi hW he
  let iso : Lp ℝ 2 γ[Fin m] →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun ω i ↦ W (e i) ω) hmp
  rw [ProbabilityTheory.wienerChaosSubmodule_def] at hG
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
    rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hG
  rintro _ ⟨a, ha, rfl⟩
  rcases multiIndexFiber_two_cases ha with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · have heq : iso (TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single i 2)) =
        (1 / √2) • wickPairLp hW (e i) (e i) := by
      apply Lp.ext
      have hcomp : (⇑(iso (TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single i 2))) : Ω → ℝ)
          =ᵐ[P] (⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single i 2)) :
            (Fin m → ℝ) → ℝ) ∘ (fun ω i ↦ W (e i) ω) :=
        Lp.coeFn_compMeasurePreserving
          (TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single i 2)) hmp
      filter_upwards [hcomp,
        hmp.quasiMeasurePreserving.ae_eq_comp (gaussianHermitePiBasis_single_two i),
        Lp.coeFn_smul (1 / √2) (wickPairLp hW (e i) (e i)),
        coeFn_wickPairLp hW (e i) (e i)] with ω h1 h2 h3 h4
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
      have hee : ⟪e i, e i⟫ = 1 := (orthonormal_iff_ite.mp he i i).trans (by simp)
      rw [h1]; dsimp only [Function.comp_apply]
      rw [h2, h3, h4, hee]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (wickPairLp_mem_wickSecondChaosSpan hW (e i) (e i))
  · have heq : iso (TauCeti.gaussianHermitePiBasis ℝ (Fin m)
          (Pi.single i 1 + Pi.single j 1)) =
        wickPairLp hW (e i) (e j) := by
      apply Lp.ext
      have hcomp : (⇑(iso (TauCeti.gaussianHermitePiBasis ℝ (Fin m)
            (Pi.single i 1 + Pi.single j 1))) : Ω → ℝ) =ᵐ[P]
          (⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin m)
            (Pi.single i 1 + Pi.single j 1)) : (Fin m → ℝ) → ℝ) ∘ (fun ω i ↦ W (e i) ω) :=
        Lp.coeFn_compMeasurePreserving
          (TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single i 1 + Pi.single j 1)) hmp
      filter_upwards [hcomp,
        hmp.quasiMeasurePreserving.ae_eq_comp (gaussianHermitePiBasis_single_one_add_one hij),
        coeFn_wickPairLp hW (e i) (e j)] with ω h1 h2 h3
      simp only [Function.comp_apply] at h2
      have hee : ⟪e i, e j⟫ = 0 := (orthonormal_iff_ite.mp he i j).trans (by simp [hij])
      rw [h1]; dsimp only [Function.comp_apply]
      rw [h2, h3, hee, sub_zero]
    rw [heq]
    exact wickPairLp_mem_wickSecondChaosSpan hW (e i) (e j)

/-- For orthonormal `(e_i)`, every pair `wickPairLp hW (e i) (e j)` is the pullback of a canonical
degree-2 vector in `ProbabilityTheory.wienerChaosSubmodule (Fin m) 2`. -/
theorem wickPairLp_orthonormal_eq_compMeasurePreserving {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) {m : ℕ} {e : Fin m → ℋ}
    (he : Orthonormal ℝ e) (i j : Fin m) :
    ∃ G ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m) 2,
      Lp.compMeasurePreservingₗᵢ ℝ (fun ω k ↦ W (e k) ω)
          (measurePreserving_orthonormal_pi hW he) G =
        wickPairLp hW (e i) (e j) := by
  let _ := hW.isProbabilityMeasure
  let hmp := measurePreserving_orthonormal_pi hW he
  by_cases hij : i = j
  · subst hij
    let B : Lp ℝ 2 γ[Fin m] := TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single i 2)
    let G := √2 • B
    have hmem : G ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m) 2 :=
      Submodule.smul_mem _ _ (ProbabilityTheory.gaussianHermitePiBasis_mem_wienerChaosSubmodule
        (by simp [mem_multiIndexFiber_iff]))
    refine ⟨G, hmem, Lp.ext ?_⟩
    have hcomp : (⇑(Lp.compMeasurePreservingₗᵢ ℝ (fun ω k ↦ W (e k) ω) hmp G) : Ω → ℝ) =ᵐ[P]
        (⇑G : (Fin m → ℝ) → ℝ) ∘ (fun ω i ↦ W (e i) ω) :=
      Lp.coeFn_compMeasurePreserving G hmp
    filter_upwards [hcomp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul √2 B),
      hmp.quasiMeasurePreserving.ae_eq_comp (gaussianHermitePiBasis_single_two i),
      coeFn_wickPairLp hW (e i) (e i)] with ω h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, B] at h2 h3
    have hee : ⟪e i, e i⟫ = 1 := (orthonormal_iff_ite.mp he i i).trans (by simp)
    have hsq2 : √2 ≠ 0 := by positivity
    rw [h1]; dsimp only [Function.comp_apply, G]
    rw [h2, h3, h4, hee]
    field_simp
  · let G := TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single i 1 + Pi.single j 1)
    have ha : Pi.single i 1 + Pi.single j 1 ∈ multiIndexFiber (Fin m) 2 := by
      rw [mem_multiIndexFiber_iff]
      simp [Finset.sum_add_distrib]
    have hmem : G ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m) 2 :=
      ProbabilityTheory.gaussianHermitePiBasis_mem_wienerChaosSubmodule ha
    refine ⟨G, hmem, Lp.ext ?_⟩
    have hcomp : (⇑(Lp.compMeasurePreservingₗᵢ ℝ (fun ω k ↦ W (e k) ω) hmp G) : Ω → ℝ) =ᵐ[P]
        (⇑G : (Fin m → ℝ) → ℝ) ∘ (fun ω i ↦ W (e i) ω) :=
      Lp.coeFn_compMeasurePreserving G hmp
    filter_upwards [hcomp,
      hmp.quasiMeasurePreserving.ae_eq_comp (gaussianHermitePiBasis_single_one_add_one hij),
      coeFn_wickPairLp hW (e i) (e j)] with ω h1 h2 h3
    simp only [Function.comp_apply] at h2
    have hee : ⟪e i, e j⟫ = 0 := (orthonormal_iff_ite.mp he i j).trans (by simp [hij])
    rw [h1]; dsimp only [Function.comp_apply, G]
    rw [h2, h3, hee, sub_zero]

/-- On any finite orthonormal frame `(e_i)`, `wickPairLp hW u v` with
`u, v ∈ span ℝ (range e)` equals the pullback of an element of
`ProbabilityTheory.wienerChaosSubmodule (Fin m) 2`. -/
theorem wickPairLp_eq_compMeasurePreserving_wienerChaos {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) {m : ℕ} {e : Fin m → ℋ}
    (he : Orthonormal ℝ e) {u v : ℋ}
    (hu : u ∈ Submodule.span ℝ (Set.range e)) (hv : v ∈ Submodule.span ℝ (Set.range e)) :
    ∃ G ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m) 2,
      Lp.compMeasurePreservingₗᵢ ℝ (fun ω k ↦ W (e k) ω)
          (measurePreserving_orthonormal_pi hW he) G =
        wickPairLp hW u v := by
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have hu_eq : u = ∑ i : Fin m, ⟪u, e i⟫ • e i := by
    conv_lhs => rw [← (Submodule.span ℝ (Set.range e)).starProjection_eq_self_iff.mpr hu,
      starProjection_span_orthonormal_apply he]
  have hv_eq : v = ∑ j : Fin m, ⟪v, e j⟫ • e j := by
    conv_lhs => rw [← (Submodule.span ℝ (Set.range e)).starProjection_eq_self_iff.mpr hv,
      starProjection_span_orthonormal_apply he]
  choose G_ij hG_mem hG_eq using wickPairLp_orthonormal_eq_compMeasurePreserving hW he
  refine ⟨∑ i : Fin m, ∑ j : Fin m, (⟪u, e i⟫ * ⟪v, e j⟫) • G_ij i j,
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hG_mem i j), ?_⟩
  simp only [map_sum, map_smul, hG_eq]
  conv_rhs => rw [hu_eq, hv_eq]
  rw [show wickPairLp hW (∑ i : Fin m, ⟪u, e i⟫ • e i) (∑ j : Fin m, ⟪v, e j⟫ • e j) =
      ∑ i : Fin m, ∑ j : Fin m, (⟪u, e i⟫ * ⟪v, e j⟫) • wickPairLp hW (e i) (e j) from by
    have hsum1 : wickPairLp hW (∑ i : Fin m, ⟪u, e i⟫ • e i) (∑ j : Fin m, ⟪v, e j⟫ • e j) =
        ∑ i : Fin m, ∑ j : Fin m, (⟪u, e i⟫ * ⟪v, e j⟫) • wickPairLp hW (e i) (e j) := by
      clear G_ij hG_mem hG_eq hu_eq hv_eq hu hv
      have hs1 : ∀ (s : Finset (Fin m)) (y : ℋ),
          wickPairLp hW (∑ i ∈ s, ⟪u, e i⟫ • e i) y =
            ∑ i ∈ s, ⟪u, e i⟫ • wickPairLp hW (e i) y := by
        intro s y
        induction s using Finset.induction_on with
        | empty =>
          apply Lp.ext
          simp only [Finset.sum_empty]
          filter_upwards [coeFn_wickPairLp hW 0 y, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
          rw [h1, h2, Pi.zero_apply]; simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, wickPairLp_add_left, wickPairLp_smul_left,
            Finset.sum_insert hi, ih]
      have hs2 : ∀ (i : Fin m) (t : Finset (Fin m)),
          wickPairLp hW (e i) (∑ j ∈ t, ⟪v, e j⟫ • e j) =
            ∑ j ∈ t, ⟪v, e j⟫ • wickPairLp hW (e i) (e j) := by
        intro i t
        induction t using Finset.induction_on with
        | empty =>
          apply Lp.ext
          simp only [Finset.sum_empty]
          filter_upwards [coeFn_wickPairLp hW (e i) 0, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
          rw [h1, h2, Pi.zero_apply]; simp
        | @insert j t hj ih =>
          rw [Finset.sum_insert hj, wickPairLp_add_right, wickPairLp_smul_right,
            Finset.sum_insert hj, ih]
      rw [hs1 Finset.univ _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hs2 i Finset.univ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    rw [hsum1]]

lemma isIsonormalProcess_hasLaw_sum_orthonormal {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂]
    [InnerProductSpace ℝ ℋ₂] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {m₁ m₂ : ℕ} {a : Fin m₁ → ℋ₁} {b : Fin m₂ → ℋ₂}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) :
    MeasurePreserving
      (fun ω k ↦ Sum.elim (fun i ↦ W1 (a i) ω) (fun j ↦ W2 (b j) ω) k)
      P γ[Fin m₁ ⊕ Fin m₂] := by
  let _ := hW1.isProbabilityMeasure
  have hm : Measurable
      (fun ω k ↦ Sum.elim (fun i ↦ W1 (a i) ω) (fun j ↦ W2 (b j) ω) k) := by
    refine Measurable.of_eval ?_
    rintro (i | j)
    · exact hW1.measurable (a i)
    · exact hW2.measurable (b j)
  have h1 := isIsonormalProcess_hasLaw_pi_of_orthonormal hW1 ha
  have h2 := isIsonormalProcess_hasLaw_pi_of_orthonormal hW2 hb
  have hind' := hindep.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (a i))
    (Measurable.of_eval fun j ↦ measurable_pi_apply (b j))
  have hprod := (indepFun_iff_hasLaw_prodMk_prod h1 h2).1 hind'
  have hsum := ((MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Fin m₁ ⊕ Fin m₂ ↦ (gaussianReal 0 1 : Measure ℝ))).symm.hasLaw.fun_comp
    hprod).congr (Filter.Eventually.of_forall fun ω ↦ by
      ext (i | j) <;> rfl)
  exact ⟨hm, hsum.map_eq⟩

/-- On finite orthonormal frames `(a_i)` in `ℋ₁` and `(b_j)` in `ℋ₂`, every pair
`decoupledPairLp hW1 hW2 (a i) (b j)` is the pullback of a canonical degree-2 vector in
`ProbabilityTheory.wienerChaosSubmodule (Fin m₁ ⊕ Fin m₂) 2`. -/
theorem decoupledPairLp_eq_compMeasurePreserving_wienerChaos {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂]
    [InnerProductSpace ℝ ℋ₂] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {m₁ m₂ : ℕ} {a : Fin m₁ → ℋ₁} {b : Fin m₂ → ℋ₂}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (i : Fin m₁) (j : Fin m₂) :
    ∃ G ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m₁ ⊕ Fin m₂) 2,
      Lp.compMeasurePreservingₗᵢ ℝ
          (fun ω k ↦ Sum.elim (fun i' ↦ W1 (a i') ω) (fun j' ↦ W2 (b j') ω) k)
          (isIsonormalProcess_hasLaw_sum_orthonormal hW1 hW2 hindep ha hb) G =
        decoupledPairLp hW1 hW2 (a i) (b j) := by
  let _ := hW1.isProbabilityMeasure
  let hmp := isIsonormalProcess_hasLaw_sum_orthonormal hW1 hW2 hindep ha hb
  let G := TauCeti.gaussianHermitePiBasis ℝ (Fin m₁ ⊕ Fin m₂)
    (Pi.single (Sum.inl i) 1 + Pi.single (Sum.inr j) 1)
  have hmem : G ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m₁ ⊕ Fin m₂) 2 :=
    ProbabilityTheory.gaussianHermitePiBasis_mem_wienerChaosSubmodule (by
      rw [mem_multiIndexFiber_iff]; simp [Finset.sum_add_distrib])
  refine ⟨G, hmem, Lp.ext ?_⟩
  have hij : (Sum.inl i : Fin m₁ ⊕ Fin m₂) ≠ Sum.inr j := Sum.inl_ne_inr
  have hcomp : (⇑(Lp.compMeasurePreservingₗᵢ ℝ
        (fun ω k ↦ Sum.elim (fun i' ↦ W1 (a i') ω) (fun j' ↦ W2 (b j') ω) k) hmp G) :
        Ω → ℝ) =ᵐ[P]
      (⇑G : (Fin m₁ ⊕ Fin m₂ → ℝ) → ℝ) ∘
        (fun ω k ↦ Sum.elim (fun i' ↦ W1 (a i') ω) (fun j' ↦ W2 (b j') ω) k) :=
    Lp.coeFn_compMeasurePreserving G hmp
  filter_upwards [hcomp,
    hmp.quasiMeasurePreserving.ae_eq_comp (gaussianHermitePiBasis_single_one_add_one hij),
    coeFn_decoupledPairLp hW1 hW2 (a i) (b j)] with ω h1 h2 h3
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr] at h2
  rw [h1]; dsimp only [Function.comp_apply, G]
  rw [h2, h3]

private lemma isClosed_ker_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [T1Space F]
    (L : E →L[ℝ] F) : IsClosed (LinearMap.ker L.toLinearMap : Set E) := by
  change IsClosed ((L : E → F) ⁻¹' {0})
  exact isClosed_singleton.preimage L.continuous

private lemma integral_wickPairLp_eq_zero {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) (u v : ℋ) :
    ∫ ω, (wickPairLp hW u v : Ω → ℝ) ω ∂P = 0 := by
  let _ := hW.isProbabilityMeasure
  rw [integral_congr_ae (coeFn_wickPairLp hW u v),
    integral_sub (hW.integrable_mul u v) (integrable_const ⟪u, v⟫),
    hW.integral_mul u v, integral_const]
  simp

/-- Every element in `wickSecondChaosSubmodule hW` has expectation zero. -/
theorem integral_eq_zero_of_mem_wickSecondChaosSubmodule {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P}
    (hF : F ∈ wickSecondChaosSubmodule hW) :
    ∫ ω, (F : Ω → ℝ) ω ∂P = 0 := by
  let _ := hW.isProbabilityMeasure
  let μInt : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 P (1 : ℝ))
  have hμInt (G : Lp ℝ 2 P) : μInt G = ∫ ω, (G : Ω → ℝ) ω ∂P := by
    simp only [μInt, innerSL_apply_apply, L2.inner_def, RCLike.inner_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω
    rw [hω, Function.const_apply]
    simp
  have hle : wickSecondChaosSubmodule hW ≤ LinearMap.ker μInt.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker_continuousLinearMap μInt)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, rfl⟩
    have hker : μInt (wickPairLp hW u v) = 0 := by
      rw [hμInt, integral_wickPairLp_eq_zero hW u v]
    exact LinearMap.mem_ker.mpr hker
  have hmem := hle hF
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
  rwa [hμInt] at hmem

/-- Every element in `wickSecondChaosSubmodule hW` is orthogonal to constants in `Lp ℝ 2 P`. -/
theorem inner_const_eq_zero_of_mem_wickSecondChaosSubmodule {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (c : ℝ) {F : Lp ℝ 2 P} (hF : F ∈ wickSecondChaosSubmodule hW) :
    ⟪Lp.const 2 P c, F⟫ = 0 := by
  rw [L2.inner_def]
  have hint : (∫ ω, (F : Ω → ℝ) ω * (Lp.const 2 P c : Ω → ℝ) ω ∂P) =
      c * ∫ ω, (F : Ω → ℝ) ω ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P c] with ω hω
    rw [hω, Function.const_apply]
    ring
  have hL : (∫ ω, inner ℝ (Lp.const 2 P c ω) (F ω) ∂P) =
      ∫ ω, (F : Ω → ℝ) ω * (Lp.const 2 P c : Ω → ℝ) ω ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply]; simp [mul_comm]
  rw [hL, hint, integral_eq_zero_of_mem_wickSecondChaosSubmodule hW hF, mul_zero]

private lemma inner_toL2Isometry_wickPairLp_eq_zero {ℋ Ω : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) (h u v : ℋ) :
    ⟪hW.toL2Isometry h, wickPairLp hW u v⟫ = 0 := by
  classical
  let _ := hW.isProbabilityMeasure
  let S : Submodule ℝ ℋ := Submodule.span ℝ ({h, u, v} : Set ℋ)
  have _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  let m := Module.finrank ℝ S
  let e : Fin m → ℋ := fun k ↦ (stdOrthonormalBasis ℝ S k : ℋ)
  have he : Orthonormal ℝ e := orthonormal_stdOrthonormalBasis_coe S
  have he_sp : Submodule.span ℝ (Set.range e) = S := span_stdOrthonormalBasis_coe S
  have hh_mem : h ∈ Submodule.span ℝ (Set.range e) := by
    rw [he_sp]; exact Submodule.subset_span (by simp)
  have hu_mem : u ∈ Submodule.span ℝ (Set.range e) := by
    rw [he_sp]; exact Submodule.subset_span (by simp)
  have hv_mem : v ∈ Submodule.span ℝ (Set.range e) := by
    rw [he_sp]; exact Submodule.subset_span (by simp)
  obtain ⟨G₂, hG₂_mem, hG₂_eq⟩ :=
    wickPairLp_eq_compMeasurePreserving_wienerChaos hW he hu_mem hv_mem
  let hmp := measurePreserving_orthonormal_pi hW he
  let iso : Lp ℝ 2 γ[Fin m] →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun ω k ↦ W (e k) ω) hmp
  have hh_eq : h = ∑ k : Fin m, ⟪h, e k⟫ • e k := by
    have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    conv_lhs => rw [← (Submodule.span ℝ (Set.range e)).starProjection_eq_self_iff.mpr hh_mem,
      starProjection_span_orthonormal_apply he]
  let G₁ : Lp ℝ 2 γ[Fin m] := ∑ k : Fin m, ⟪h, e k⟫ •
    TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single k 1)
  have hG₁_mem : G₁ ∈ ProbabilityTheory.wienerChaosSubmodule (Fin m) 1 :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (ProbabilityTheory.gaussianHermitePiBasis_mem_wienerChaosSubmodule (by
        rw [mem_multiIndexFiber_iff]; simp))
  have hG₁_eq : iso G₁ = hW.toL2Isometry h := by
    apply Lp.ext
    have hsingle (k : Fin m) :
        (⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single k 1)) : (Fin m → ℝ) → ℝ) =ᵐ[γ[Fin m]]
          fun x ↦ x k := by
      filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis (𝕜 := ℝ) (Fin m) (Pi.single k 1)]
        with x hx
      rw [hx]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hprod : ∏ j : Fin m, Polynomial.aeval (x j)
            (Polynomial.hermite ((Pi.single k (1 : ℕ) : Fin m → ℕ) j)) /
            Real.sqrt ((((Pi.single k (1 : ℕ) : Fin m → ℕ) j).factorial : ℝ)) =
          Polynomial.aeval (x k) (Polynomial.hermite 1) / Real.sqrt ((1 : ℕ).factorial : ℝ) := by
        have h1 : (∏ j : Fin m, Polynomial.aeval (x j)
              (Polynomial.hermite ((Pi.single k (1 : ℕ) : Fin m → ℕ) j)) /
              Real.sqrt ((((Pi.single k (1 : ℕ) : Fin m → ℕ) j).factorial : ℝ))) =
            Polynomial.aeval (x k) (Polynomial.hermite ((Pi.single k (1 : ℕ) : Fin m → ℕ) k)) /
              Real.sqrt ((((Pi.single k (1 : ℕ) : Fin m → ℕ) k).factorial : ℝ)) :=
          Finset.prod_eq_single k (fun j _ hjk ↦ by
            simp [Pi.single_eq_of_ne hjk, Polynomial.hermite_zero])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)
        rwa [Pi.single_eq_same] at h1
      rw [hprod, Polynomial.hermite_one, Polynomial.aeval_X]; simp
    have hG₁_ae : (⇑G₁ : (Fin m → ℝ) → ℝ) =ᵐ[γ[Fin m]] fun x ↦ ∑ k : Fin m, ⟪h, e k⟫ * x k := by
      have hsum_ae : (⇑(∑ k : Fin m, ⟪h, e k⟫ •
          TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single k 1)) : (Fin m → ℝ) → ℝ) =ᵐ[γ[Fin m]]
          fun x ↦ ∑ k : Fin m, ⟪h, e k⟫ *
            (TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single k 1) : (Fin m → ℝ) → ℝ) x := by
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 γ[Fin m]] with x hx
          rw [hx, Pi.zero_apply]
        | @insert k s hk ih =>
          rw [Finset.sum_insert hk]
          filter_upwards [Lp.coeFn_add (⟪h, e k⟫ •
              TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single k 1))
              (∑ j ∈ s, ⟪h, e j⟫ • TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single j 1)),
            Lp.coeFn_smul ⟪h, e k⟫ (TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single k 1)),
            ih] with x ha hs hi
          simp only [Finset.sum_insert hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs ⊢
          rw [ha, hs, hi]
      have hall : ∀ᵐ x ∂γ[Fin m], ∀ k : Fin m,
          (TauCeti.gaussianHermitePiBasis ℝ (Fin m) (Pi.single k 1) : (Fin m → ℝ) → ℝ) x = x k :=
        ae_all_iff.mpr hsingle
      filter_upwards [hsum_ae, hall] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx2 k]
    have ha' : (⇑(iso G₁) : Ω → ℝ) =ᵐ[P] (⇑G₁ : (Fin m → ℝ) → ℝ) ∘ (fun ω i ↦ W (e i) ω) :=
      Lp.coeFn_compMeasurePreserving G₁ hmp
    filter_upwards [ha', hmp.quasiMeasurePreserving.ae_eq_comp hG₁_ae,
      hW.coeFn_toL2Isometry h] with ω ha hb hc
    rw [ha, hb, hc]
    conv_rhs => rw [hh_eq, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [← hG₁_eq, ← hG₂_eq, iso.inner_map_map]
  exact Submodule.isOrtho_iff_inner_eq.mp
    (ProbabilityTheory.isOrtho_wienerChaosSubmodule (by decide : (1 : ℕ) ≠ 2))
    G₁ hG₁_mem G₂ hG₂_mem

/-- Every element in `wickSecondChaosSubmodule hW` is orthogonal to the first Gaussian chaos
`hW.toL2Isometry h`. -/
theorem inner_isonormal_eq_zero_of_mem_wickSecondChaosSubmodule {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) (h : ℋ) {F : Lp ℝ 2 P}
    (hF : F ∈ wickSecondChaosSubmodule hW) :
    ⟪hW.toL2Isometry h, F⟫ = 0 := by
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (hW.toL2Isometry h)
  have hle : wickSecondChaosSubmodule hW ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker_continuousLinearMap L)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, rfl⟩
    exact inner_toL2Isometry_wickPairLp_eq_zero hW h u v
  exact hle hF

private lemma integral_decoupledPairLp_eq_zero {ℋ₁ ℋ₂ Ω : Type*} [NormedAddCommGroup ℋ₁]
    [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (u : ℋ₁) (v : ℋ₂) :
    ∫ ω, (decoupledPairLp hW1 hW2 u v : Ω → ℝ) ω ∂P = 0 := by
  let _ := hW1.isProbabilityMeasure
  have hind : (W1 u) ⟂ᵢ[P] (W2 v) :=
    hindep.comp (measurable_pi_apply u) (measurable_pi_apply v)
  rw [integral_congr_ae (coeFn_decoupledPairLp hW1 hW2 u v),
    hind.integral_fun_mul_eq_mul_integral (hW1.measurable u).aestronglyMeasurable
      (hW2.measurable v).aestronglyMeasurable,
    hW1.integral_eq_zero u, zero_mul]

/-- Every element in `decoupledSecondChaosSubmodule hW1 hW2` has expectation zero. -/
theorem integral_eq_zero_of_mem_decoupledSecondChaosSubmodule {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [NormedAddCommGroup ℋ₂]
    [InnerProductSpace ℝ ℋ₂] [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {F : Lp ℝ 2 P} (hF : F ∈ decoupledSecondChaosSubmodule hW1 hW2) :
    ∫ ω, (F : Ω → ℝ) ω ∂P = 0 := by
  let _ := hW1.isProbabilityMeasure
  let μInt : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 P (1 : ℝ))
  have hμInt (G : Lp ℝ 2 P) : μInt G = ∫ ω, (G : Ω → ℝ) ω ∂P := by
    simp only [μInt, innerSL_apply_apply, L2.inner_def, RCLike.inner_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω
    rw [hω, Function.const_apply]
    simp
  have hle : decoupledSecondChaosSubmodule hW1 hW2 ≤ LinearMap.ker μInt.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker_continuousLinearMap μInt)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, rfl⟩
    have hker : μInt (decoupledPairLp hW1 hW2 u v) = 0 := by
      rw [hμInt, integral_decoupledPairLp_eq_zero hW1 hW2 hindep u v]
    exact LinearMap.mem_ker.mpr hker
  have hmem := hle hF
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
  rwa [hμInt] at hmem

end WienerChaosIdentification

/-! ### 3. Scalar Pairings of `decoupledChaosOperator` and `wickChaosOperator` -/

section OperatorEvalChaos

/-- Local normed additive commutative group instance on compact operators. -/
local instance instNormedCompactOpClosure {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀] :
    NormedAddCommGroup ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀) :=
  @Submodule.normedAddCommGroup ℝ (𝒞₀ →L[ℝ] ℰ₀) _ _ _ (compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)

/-- Local normed space instance on compact operators. -/
local instance instNormedSpaceCompactOpClosure {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀] :
    NormedSpace ℝ ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀) :=
  Submodule.normedSpace (compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)

/-- Continuous linear scalar evaluation functional `T ↦ ⟪(T : 𝒞 →L[ℝ] ℰ) c, e⟫` on
compact operators `𝒦(𝒞, ℰ)`. -/
def evalCompactOpCLM {𝒞 ℰ : Type*} [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] (c : 𝒞) (e : ℰ) :
    ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ⟪(T : 𝒞 →L[ℝ] ℰ) c, e⟫
      map_add' := fun T₁ T₂ ↦ by simp [inner_add_left]
      map_smul' := fun r T ↦ by simp [real_inner_smul_left] }
    (‖c‖ * ‖e‖)
    fun T ↦ by
      have h1 : |⟪(T : 𝒞 →L[ℝ] ℰ) c, e⟫| ≤ ‖(T : 𝒞 →L[ℝ] ℰ) c‖ * ‖e‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖(T : 𝒞 →L[ℝ] ℰ) c‖ ≤ ‖(T : 𝒞 →L[ℝ] ℰ)‖ * ‖c‖ :=
        ContinuousLinearMap.le_opNorm _ _
      calc ‖⟪(T : 𝒞 →L[ℝ] ℰ) c, e⟫‖ = |⟪(T : 𝒞 →L[ℝ] ℰ) c, e⟫| := Real.norm_eq_abs _
        _ ≤ (‖(T : 𝒞 →L[ℝ] ℰ)‖ * ‖c‖) * ‖e‖ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        _ = (‖c‖ * ‖e‖) * ‖T‖ := by rw [show ‖(T : 𝒞 →L[ℝ] ℰ)‖ = ‖T‖ from rfl]; ring

@[simp, grind =]
lemma evalCompactOpCLM_apply {𝒞 ℰ : Type*} [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] (c : 𝒞) (e : ℰ)
    (T : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) :
    evalCompactOpCLM c e T = ⟪(T : 𝒞 →L[ℝ] ℰ) c, e⟫ := by
  unfold evalCompactOpCLM; rfl

/-- Stability of a closed submodule `S ⊆ Lp ℝ 2 P` under `L^p` (`2 ≤ p`) convergence. -/
lemma mem_closed_submodule_Lp_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Submodule ℝ (Lp ℝ 2 P)} (hS : IsClosed (S : Set (Lp ℝ 2 P)))
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ m, MemLp (f m) 2 P) (hg : MemLp g 2 P)
    (hmem : ∀ m, (hf m).toLp (f m) ∈ S)
    (ht : Tendsto (fun m ↦ eLpNorm (f m - g) 2 P) atTop (𝓝 0)) :
    hg.toLp g ∈ S := by
  have htLp : Tendsto (fun m ↦ (hf m).toLp (f m)) atTop (𝓝 (hg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact ht.congr' (Eventually.of_forall fun m ↦
      eLpNorm_congr_ae ((hf m).coeFn_toLp.sub hg.coeFn_toLp).symm)
  exact hS.mem_of_tendsto htLp (Eventually.of_forall hmem)

/-- Finite-rank decoupled compression scalar pairings belong to `decoupledSecondChaosSpan`. -/
lemma eval_finiteCompressionDecoupledChaos_mem_span {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ) {m₁ m₂ m₃ m₄ : ℕ}
    (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ)
    (z : 𝒞) (w : ℰ) :
    ((evalCompactOpCLM z w).compLp ((ENNReal.ofReal_ofNat 2 ▸
      memLp_finiteCompressionDecoupledChaos hW1 hW2 H a b c d zero_lt_two :
        MemLp (finiteCompressionDecoupledChaos W1 W2 H a b c d) 2 P).toLp _)) ∈
      decoupledSecondChaosSpan hW1 hW2 := by
  let _ := hW1.isProbabilityMeasure
  let coeff (i : Fin m₁) (j : Fin m₂) : ℝ :=
    ⟪finiteCompressionOp H c d (a i) (b j) z, w⟫
  have heq : (evalCompactOpCLM z w).compLp ((ENNReal.ofReal_ofNat 2 ▸
        memLp_finiteCompressionDecoupledChaos hW1 hW2 H a b c d zero_lt_two :
          MemLp (finiteCompressionDecoupledChaos W1 W2 H a b c d) 2 P).toLp _) =
      ∑ i : Fin m₁, ∑ j : Fin m₂, coeff i j • decoupledPairLp hW1 hW2 (a i) (b j) := by
    apply Lp.ext
    have hsum_ae : (⇑(∑ i : Fin m₁, ∑ j : Fin m₂,
          coeff i j • decoupledPairLp hW1 hW2 (a i) (b j)) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ ∑ i : Fin m₁, ∑ j : Fin m₂, coeff i j * (W1 (a i) ω * W2 (b j) ω) := by
      have h1 : ∀ i, (⇑(∑ j : Fin m₂,
            coeff i j • decoupledPairLp hW1 hW2 (a i) (b j)) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ ∑ j : Fin m₂, coeff i j * (W1 (a i) ω * W2 (b j) ω) := fun i ↦ by
        induction (Finset.univ : Finset (Fin m₂)) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
          rw [hω, Pi.zero_apply]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (coeff i j • decoupledPairLp hW1 hW2 (a i) (b j))
              (∑ k ∈ s, coeff i k • decoupledPairLp hW1 hW2 (a i) (b k)),
            Lp.coeFn_smul (coeff i j) (decoupledPairLp hW1 hW2 (a i) (b j)),
            coeFn_decoupledPairLp hW1 hW2 (a i) (b j), ih] with ω hA hS hD hI
          simp only [Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hS ⊢
          rw [hA, hS, hD, hI]
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin m₁, (⇑(∑ j : Fin m₂,
            coeff i j • decoupledPairLp hW1 hW2 (a i) (b j)) : Ω → ℝ) ω =
          ∑ j : Fin m₂, coeff i j * (W1 (a i) ω * W2 (b j) ω) := ae_all_iff.mpr h1
      have houter : ∀ s : Finset (Fin m₁),
          (⇑(∑ i ∈ s, ∑ j : Fin m₂,
            coeff i j • decoupledPairLp hW1 hW2 (a i) (b j)) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ ∑ i ∈ s, (⇑(∑ j : Fin m₂,
            coeff i j • decoupledPairLp hW1 hW2 (a i) (b j)) : Ω → ℝ) ω := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
          rw [hω, Pi.zero_apply]
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi]
          filter_upwards
            [Lp.coeFn_add (∑ j : Fin m₂, coeff i j • decoupledPairLp hW1 hW2 (a i) (b j))
              (∑ i' ∈ s, ∑ j : Fin m₂, coeff i' j • decoupledPairLp hW1 hW2 (a i') (b j)),
            ih] with ω hA hI
          simp only [Finset.sum_insert hi, Pi.add_apply] at hA ⊢
          rw [hA, hI]
      filter_upwards [houter Finset.univ, hall] with ω hO hA
      rw [hO]
      exact Finset.sum_congr rfl fun i _ ↦ hA i
    filter_upwards [(evalCompactOpCLM z w).coeFn_compLp _,
      (ENNReal.ofReal_ofNat 2 ▸
        memLp_finiteCompressionDecoupledChaos hW1 hW2 H a b c d zero_lt_two :
          MemLp (finiteCompressionDecoupledChaos W1 W2 H a b c d) 2 P).coeFn_toLp,
      hsum_ae] with ω hL hT hS
    rw [hL, hT, evalCompactOpCLM_apply, coe_finiteCompressionDecoupledChaos,
      finiteRankDecoupledChaos_eq_sum, hS]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, sum_inner, real_inner_smul_left, coeff]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (decoupledPairLp_mem_decoupledSecondChaosSpan hW1 hW2 (a i) (b j))

/-- Every scalar pairing `ω ↦ ⟪(decoupledChaosOperator ... ω : 𝒞 →L[ℝ] ℰ) c, e⟫` belongs to the
closed centered decoupled second Wiener chaos subspace `decoupledSecondChaosSubmodule`. -/
theorem mem_decoupledSecondChaos_eval_decoupledChaosOperator {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞] [SeparableSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ] [SeparableSpace ℰ]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {H : FourLinearForm ℋ₁ ℋ₂ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) (c : 𝒞) (e : ℰ) :
    (evalCompactOpCLM c e).compLp (decoupledChaosLp hW1 hW2 hindep F hSch) ∈
      decoupledSecondChaosSubmodule hW1 hW2 := by
  let _ := hW1.isProbabilityMeasure
  let hmem := fun m : ℕ ↦ (ENNReal.ofReal_ofNat 2 ▸
    memLp_finiteCompressionDecoupledChaos hW1 hW2 H (canonBasis ℋ₁ m) (canonBasis ℋ₂ m)
      (canonBasis 𝒞 m) (canonBasis ℰ m) zero_lt_two :
      MemLp (finiteCompressionDecoupledChaos W1 W2 H (canonBasis ℋ₁ m) (canonBasis ℋ₂ m)
        (canonBasis 𝒞 m) (canonBasis ℰ m)) 2 P)
  have ht := tendsto_canonDecoupled_toLp hW1 hW2 hindep F hSch hmem
  let L := (evalCompactOpCLM c e).compLpL 2 P
  have htL : Tendsto (fun m ↦ L ((hmem m).toLp _)) atTop
      (𝓝 (L (decoupledChaosLp hW1 hW2 hindep F hSch))) :=
    L.continuous.continuousAt.tendsto.comp ht
  refine (isClosed_decoupledSecondChaosSubmodule hW1 hW2).mem_of_tendsto htL
    (Eventually.of_forall fun m ↦ ?_)
  exact Submodule.le_topologicalClosure _
    (eval_finiteCompressionDecoupledChaos_mem_span hW1 hW2 H (canonBasis ℋ₁ m)
      (canonBasis ℋ₂ m) (canonBasis 𝒞 m) (canonBasis ℰ m) c e)

/-- Finite-rank Wick compression scalar pairings belong to `wickSecondChaosSpan`. -/
lemma eval_finiteCompressionWickChaos_mem_span {ℋ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) (H : FourLinearForm ℋ ℋ 𝒞 ℰ) {m₁ m₃ m₄ : ℕ}
    (e : Fin m₁ → ℋ) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) (z : 𝒞) (w : ℰ) :
    ((evalCompactOpCLM z w).compLp ((ENNReal.ofReal_ofNat 2 ▸
      memLp_finiteCompressionWickChaos hW H e c d zero_lt_two :
        MemLp (finiteCompressionWickChaos W H e c d) 2 P).toLp _)) ∈
      wickSecondChaosSpan hW := by
  let _ := hW.isProbabilityMeasure
  let coeff (i j : Fin m₁) : ℝ :=
    (1 / 2 : ℝ) * (⟪finiteCompressionOp H c d (e i) (e j) z, w⟫ +
      ⟪finiteCompressionOp H c d (e j) (e i) z, w⟫)
  have heq : (evalCompactOpCLM z w).compLp ((ENNReal.ofReal_ofNat 2 ▸
        memLp_finiteCompressionWickChaos hW H e c d zero_lt_two :
          MemLp (finiteCompressionWickChaos W H e c d) 2 P).toLp _) =
      ∑ i : Fin m₁, ∑ j : Fin m₁, coeff i j • wickPairLp hW (e i) (e j) := by
    apply Lp.ext
    have hsum_ae : (⇑(∑ i : Fin m₁, ∑ j : Fin m₁,
          coeff i j • wickPairLp hW (e i) (e j)) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ ∑ i : Fin m₁, ∑ j : Fin m₁,
          coeff i j * (W (e i) ω * W (e j) ω - ⟪e i, e j⟫) := by
      have h1 : ∀ i, (⇑(∑ j : Fin m₁,
            coeff i j • wickPairLp hW (e i) (e j)) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ ∑ j : Fin m₁, coeff i j * (W (e i) ω * W (e j) ω - ⟪e i, e j⟫) := fun i ↦ by
        induction (Finset.univ : Finset (Fin m₁)) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
          rw [hω, Pi.zero_apply]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (coeff i j • wickPairLp hW (e i) (e j))
              (∑ k ∈ s, coeff i k • wickPairLp hW (e i) (e k)),
            Lp.coeFn_smul (coeff i j) (wickPairLp hW (e i) (e j)),
            coeFn_wickPairLp hW (e i) (e j), ih] with ω hA hS hD hI
          simp only [Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hS ⊢
          rw [hA, hS, hD, hI]
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin m₁, (⇑(∑ j : Fin m₁,
            coeff i j • wickPairLp hW (e i) (e j)) : Ω → ℝ) ω =
          ∑ j : Fin m₁, coeff i j * (W (e i) ω * W (e j) ω - ⟪e i, e j⟫) := ae_all_iff.mpr h1
      have houter : ∀ s : Finset (Fin m₁),
          (⇑(∑ i ∈ s, ∑ j : Fin m₁,
            coeff i j • wickPairLp hW (e i) (e j)) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ ∑ i ∈ s, (⇑(∑ j : Fin m₁,
            coeff i j • wickPairLp hW (e i) (e j)) : Ω → ℝ) ω := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
          rw [hω, Pi.zero_apply]
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi]
          filter_upwards [Lp.coeFn_add (∑ j : Fin m₁, coeff i j • wickPairLp hW (e i) (e j))
              (∑ i' ∈ s, ∑ j : Fin m₁, coeff i' j • wickPairLp hW (e i') (e j)),
            ih] with ω hA hI
          simp only [Finset.sum_insert hi, Pi.add_apply] at hA ⊢
          rw [hA, hI]
      filter_upwards [houter Finset.univ, hall] with ω hO hA
      rw [hO]
      exact Finset.sum_congr rfl fun i _ ↦ hA i
    filter_upwards [(evalCompactOpCLM z w).coeFn_compLp _,
      (ENNReal.ofReal_ofNat 2 ▸
        memLp_finiteCompressionWickChaos hW H e c d zero_lt_two :
          MemLp (finiteCompressionWickChaos W H e c d) 2 P).coeFn_toLp,
      hsum_ae] with ω hL hT hS
    rw [hL, hT, evalCompactOpCLM_apply, coe_finiteCompressionWickChaos,
      finiteRankWickChaos_eq_sum, hS]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, sum_inner, real_inner_smul_left, add_apply, inner_add_left, coeff]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (wickPairLp_mem_wickSecondChaosSpan hW (e i) (e j))

/-- Every scalar pairing `ω ↦ ⟪(wickChaosOperator ... ω : 𝒞 →L[ℝ] ℰ) c, e⟫` belongs to the
closed centered same-family second Wiener chaos subspace `wickSecondChaosSubmodule`. -/
theorem mem_wickSecondChaos_eval_wickChaosOperator {ℋ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞] [SeparableSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ] [SeparableSpace ℰ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) (c : 𝒞) (e : ℰ) :
    (evalCompactOpCLM c e).compLp (wickChaosLp hW F hSch) ∈ wickSecondChaosSubmodule hW := by
  let _ := hW.isProbabilityMeasure
  let hmem := fun m : ℕ ↦ (ENNReal.ofReal_ofNat 2 ▸
    memLp_finiteCompressionWickChaos hW H (canonBasis ℋ m) (canonBasis 𝒞 m)
      (canonBasis ℰ m) zero_lt_two :
      MemLp (finiteCompressionWickChaos W H (canonBasis ℋ m) (canonBasis 𝒞 m)
        (canonBasis ℰ m)) 2 P)
  have ht := tendsto_canonWick_toLp hW F hSch hmem
  let L := (evalCompactOpCLM c e).compLpL 2 P
  have htL : Tendsto (fun m ↦ L ((hmem m).toLp _)) atTop (𝓝 (L (wickChaosLp hW F hSch))) :=
    L.continuous.continuousAt.tendsto.comp ht
  refine (isClosed_wickSecondChaosSubmodule hW).mem_of_tendsto htL
    (Eventually.of_forall fun m ↦ ?_)
  exact Submodule.le_topologicalClosure _
    (eval_finiteCompressionWickChaos_mem_span hW H (canonBasis ℋ m) (canonBasis 𝒞 m)
      (canonBasis ℰ m) c e)

end OperatorEvalChaos

/-! ### 4. Volterra Integral Stability for Closed `L^2(Ω, P)` Subspaces -/

section VolterraClosure

/-- If `S ⊆ Lp ℝ 2 P` is closed, `f : ℝ → Ω → ℝ` is jointly measurable, continuous in `s ∈ [0, t]`
for `P`-a.e. `ω`, dominated by `M ∈ L²(P)`, and `(hf_mem s hs).toLp (f s) ∈ S` for every
`s ∈ [0, t]`, then `ω ↦ ∫ s in Ioc 0 t, f s ω` lies in `L²(P)` and its `L²` class belongs to
`S`. -/
theorem mem_closed_submodule_Lp_of_setIntegral_Ioc_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Submodule ℝ (Lp ℝ 2 P)}
    (hS : IsClosed (S : Set (Lp ℝ 2 P))) {t : ℝ} (ht0 : 0 ≤ t) {f : ℝ → Ω → ℝ}
    (hf_mem : ∀ s ∈ Icc (0 : ℝ) t, MemLp (f s) 2 P)
    (hf_in : ∀ s (hs : s ∈ Icc (0 : ℝ) t), (hf_mem s hs).toLp (f s) ∈ S)
    (hf_prod : AEStronglyMeasurable (fun p : Ω × ℝ ↦ f p.2 p.1)
      (P.prod (volume.restrict (Ioc (0 : ℝ) t))))
    {M : Ω → ℝ} (hM : MemLp M 2 P)
    (hf_bound : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) t, |f s ω| ≤ M ω)
    (hf_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ f s ω) (Icc (0 : ℝ) t)) :
    ∃ hInt : MemLp (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, f s ω) 2 P,
      hInt.toLp (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, f s ω) ∈ S := by
  let pIcc : ℝ → ↥(Icc (0 : ℝ) t) := Set.projIcc 0 t ht0
  let Φ : ℝ → Lp ℝ 2 P := fun s ↦ (hf_mem (pIcc s).1 (pIcc s).2).toLp (f (pIcc s).1)
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have hnorm_tend : Tendsto (fun s ↦ ‖Φ s - Φ s₀‖ ^ 2) (𝓝 s₀) (𝓝 0) := by
      have hint_eq : ∀ s, ‖Φ s - Φ s₀‖ ^ 2 =
          ∫ ω, (f (pIcc s).1 ω - f (pIcc s₀).1 ω) ^ 2 ∂P := fun s ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Φ s) (Φ s₀),
          (hf_mem (pIcc s).1 (pIcc s).2).coeFn_toLp,
          (hf_mem (pIcc s₀).1 (pIcc s₀).2).coeFn_toLp] with ω hsub hs1 hs0
        rw [hsub, Pi.sub_apply, hs1, hs0, RCLike.inner_apply]
        simp [sq]
      simp_rw [hint_eq]
      have hzero : (0 : ℝ) = ∫ ω : Ω, (0 : ℝ) ∂P := (MeasureTheory.integral_zero Ω ℝ).symm
      conv_rhs => rw [hzero]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω ↦ 4 * M ω ^ 2) (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall fun s ↦ ?_) (hM.integrable_sq.const_mul 4) ?_
      · exact (((hf_mem (pIcc s).1 (pIcc s).2).aestronglyMeasurable.sub
          (hf_mem (pIcc s₀).1 (pIcc s₀).2).aestronglyMeasurable)).pow 2
      · filter_upwards [hf_bound] with ω hω
        have h1 := hω (pIcc s).1 (pIcc s).2
        have h2 := hω (pIcc s₀).1 (pIcc s₀).2
        have hd : |f (pIcc s).1 ω - f (pIcc s₀).1 ω| ≤ 2 * M ω :=
          (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        calc |f (pIcc s).1 ω - f (pIcc s₀).1 ω| ^ 2 ≤ (2 * M ω) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hd 2
          _ = 4 * M ω ^ 2 := by ring
      · filter_upwards [hf_cont] with ω hω
        have hcp : Continuous fun s ↦ (pIcc s).1 := continuous_subtype_val.comp continuous_projIcc
        have hcs : ContinuousAt (fun s ↦ f (pIcc s).1 ω) s₀ :=
          (hω.comp_continuous hcp fun s ↦ (pIcc s).2).continuousAt
        have hsub : ContinuousAt (fun s ↦ (f (pIcc s).1 ω - f (pIcc s₀).1 ω) ^ 2) s₀ :=
          ((hcs.sub continuousAt_const).pow 2)
        simpa [sub_self] using hsub.tendsto
    have ht0 : Tendsto (fun s ↦ ‖Φ s - Φ s₀‖) (𝓝 s₀) (𝓝 0) := by
      have hs : Tendsto (fun s ↦ √(‖Φ s - Φ s₀‖ ^ 2)) (𝓝 s₀) (𝓝 (√0)) :=
        (Real.continuous_sqrt.continuousAt.tendsto).comp hnorm_tend
      rw [Real.sqrt_zero] at hs
      exact hs.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr ht0
  have hΦ_int : IntegrableOn Φ (Ioc (0 : ℝ) t) volume :=
    hΦ_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let I_Lp : Lp ℝ 2 P := ∫ s in Ioc (0 : ℝ) t, Φ s
  have hI_mem : I_Lp ∈ S := by
    have _ : CompleteSpace S := hS.completeSpace_coe
    have _ : S.HasOrthogonalProjection := inferInstance
    have hproj : S.starProjection I_Lp = I_Lp := by
      calc S.starProjection I_Lp = ∫ s in Ioc (0 : ℝ) t, S.starProjection (Φ s) :=
            (ContinuousLinearMap.integral_comp_comm S.starProjection hΦ_int).symm
        _ = ∫ s in Ioc (0 : ℝ) t, Φ s := setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
            S.starProjection_eq_self_iff.mpr (hf_in (pIcc s).1 (pIcc s).2)
    exact S.starProjection_eq_self_iff.mp hproj
  have hF_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, f s ω) P :=
    hf_prod.integral_prod_right'
  have hF_mem : MemLp (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, f s ω) 2 P := by
    refine (hM.const_mul t).mono hF_meas ?_
    filter_upwards [hf_bound, hf_cont] with ω hbd _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg ht0
      ((abs_nonneg (f 0 ω)).trans (hbd 0 ⟨le_rfl, ht0⟩)))]
    have hb : ‖∫ s in Ioc (0 : ℝ) t, f s ω‖ ≤ M ω * volume.real (Ioc (0 : ℝ) t) :=
      norm_setIntegral_le_of_norm_le_const (by simp) fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hbd s (Ioc_subset_Icc_self hs)
    rw [Real.volume_real_Ioc_of_le ht0, sub_zero] at hb
    rwa [Real.norm_eq_abs, mul_comm] at hb
  refine ⟨hF_mem, ?_⟩
  have hEq : I_Lp = hF_mem.toLp (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, f s ω) := by
    apply ext_inner_left ℝ
    intro ψ
    have hL : ⟪ψ, I_Lp⟫ = ∫ s in Ioc (0 : ℝ) t, ⟪ψ, Φ s⟫ :=
      (ContinuousLinearMap.integral_comp_comm (innerSL ℝ ψ) hΦ_int).symm
    have hL' : ∫ s in Ioc (0 : ℝ) t, ⟪ψ, Φ s⟫ =
        ∫ s in Ioc (0 : ℝ) t, ∫ ω, ψ ω * f s ω ∂P := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hf_mem (pIcc s).1 (pIcc s).2).coeFn_toLp] with ω hω
      have hps : (pIcc s).1 = s :=
        congrArg Subtype.val (Set.projIcc_of_mem ht0 (Ioc_subset_Icc_self hs))
      rw [hω, hps, RCLike.inner_apply]
      simp [mul_comm]
    have hprod_int : Integrable (fun p : Ω × ℝ ↦ ψ p.1 * f p.2 p.1)
        (P.prod (volume.restrict (Ioc (0 : ℝ) t))) := by
      have hm_prod : AEStronglyMeasurable (fun p : Ω × ℝ ↦ ψ p.1 * f p.2 p.1)
          (P.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
        ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul hf_prod
      have hψM : Integrable (fun ω ↦ |ψ ω| * M ω) P :=
        (Lp.memLp ψ).abs.integrable_mul hM
      have hdom : Integrable (fun p : Ω × ℝ ↦ |ψ p.1| * M p.1)
          (P.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
        hψM.comp_fst (volume.restrict (Ioc (0 : ℝ) t))
      refine hdom.mono' hm_prod ?_
      have hs_mem : ∀ᵐ p : Ω × ℝ ∂(P.prod (volume.restrict (Ioc (0 : ℝ) t))),
          p.2 ∈ Ioc (0 : ℝ) t :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_bound, hs_mem] with p hp1 hp2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hp1 p.2 (Ioc_subset_Icc_self hp2)) (abs_nonneg _)
    have hFub : (∫ s in Ioc (0 : ℝ) t, ∫ ω, ψ ω * f s ω ∂P) =
        ∫ ω, (∫ s in Ioc (0 : ℝ) t, ψ ω * f s ω) ∂P :=
      calc ∫ s in Ioc (0 : ℝ) t, ∫ ω, ψ ω * f s ω ∂P
          = ∫ p : Ω × ℝ, ψ p.1 * f p.2 p.1 ∂(P.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
            (MeasureTheory.integral_prod_symm (fun p : Ω × ℝ ↦ ψ p.1 * f p.2 p.1) hprod_int).symm
        _ = ∫ ω, (∫ s in Ioc (0 : ℝ) t, ψ ω * f s ω) ∂P :=
            MeasureTheory.integral_prod (μ := P) (ν := volume.restrict (Ioc (0 : ℝ) t))
              (fun p : Ω × ℝ ↦ ψ p.1 * f p.2 p.1) hprod_int
    have hR : (∫ ω, (∫ s in Ioc (0 : ℝ) t, ψ ω * f s ω) ∂P) =
        ⟪ψ, hF_mem.toLp (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, f s ω)⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF_mem.coeFn_toLp] with ω hω
      rw [integral_const_mul, hω, RCLike.inner_apply]
      simp [mul_comm]
    rw [hL, hL', hFub, hR]
  rw [← hEq]; exact hI_mem

private lemma inner_volterraKernelIntegral_eq_setIntegral {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (w : C(↥(Icc (0 : ℝ) T), L2Freq d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (g : L2Freq d)
    (tp : ℝ → ↥(TimeSimplex T)) (wp : ℝ → ↥(Icc (0 : ℝ) T))
    (htp_cont : Continuous tp) (hwp_cont : Continuous wp)
    (htp_eq : ∀ s (hs : s ∈ Icc (0 : ℝ) t),
      tp s = ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, ht.2⟩⟩)
    (hwp_eq : ∀ s (hs : s ∈ Icc (0 : ℝ) t),
      wp s = ⟨s, ⟨hs.1, hs.2.trans ht.2⟩⟩) :
    ∫ s in Ioc (0 : ℝ) t, ⟪K (tp s) (w (wp s)), g⟫ =
      ⟪volterraKernelIntegral hT K w ⟨t, ht⟩, g⟫ := by
  rw [volterraKernelIntegral_apply hT K w ⟨t, ht⟩]
  have hgL2_cont : Continuous (fun s : ℝ ↦ K (tp s) (w (wp s))) :=
    (K.continuous.comp htp_cont).clm_apply (w.continuous.comp hwp_cont)
  have hphi_int : IntegrableOn (fun s ↦
      if hs' : 0 ≤ s ∧ s ≤ t then
        K ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs'.1, hs'.2, ht.2⟩⟩
          (w ⟨s, ⟨hs'.1, hs'.2.trans ht.2⟩⟩)
      else 0) (Ioc (0 : ℝ) t) volume := by
    refine (hgL2_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioc
    have hss : s ∈ Icc (0 : ℝ) t := Ioc_subset_Icc_self hs
    have h1 : 0 ≤ s ∧ s ≤ t := ⟨hss.1, hss.2⟩
    dsimp only
    split_ifs
    rw [htp_eq s hss, hwp_eq s hss]
  have hcomm := (innerSL ℝ g).integral_comp_comm hphi_int
  simp only [innerSL_apply_apply] at hcomm
  rw [real_inner_comm, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hss : s ∈ Icc (0 : ℝ) t := Ioc_subset_Icc_self hs
  have h1 : 0 ≤ s ∧ s ≤ t := ⟨hss.1, hss.2⟩
  split_ifs
  rw [real_inner_comm, htp_eq s hss, hwp_eq s hss]

/-- Stability of a closed submodule `S ⊆ Lp ℝ 2 P` under pairing with `volterraKernelIntegral`. -/
theorem mem_closed_submodule_Lp_of_volterraKernelIntegral {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Submodule ℝ (Lp ℝ 2 P)} (hS : IsClosed (S : Set (Lp ℝ 2 P)))
    (K : Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (hK_mem : MemLp K 2 P)
    (w : C(↥(Icc (0 : ℝ) T), L2Freq d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (g : L2Freq d)
    (hpt : ∀ s (hs : s ∈ Icc (0 : ℝ) t),
      ∃ hm : MemLp (fun ω ↦ ⟪K ω ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, ht.2⟩⟩
          (w ⟨s, ⟨hs.1, hs.2.trans ht.2⟩⟩), g⟫) 2 P,
        hm.toLp _ ∈ S) :
    ∃ hInt : MemLp (fun ω ↦ ⟪volterraKernelIntegral hT (K ω) w ⟨t, ht⟩, g⟫) 2 P,
      hInt.toLp _ ∈ S := by
  let _ : NormedAddCommGroup (L2Freq d →L[ℝ] L2Freq d) := inferInstance
  let _ : NormedAddCommGroup C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) := inferInstance
  choose hpt_mem hpt_in using hpt
  let pIcc : ℝ → ↥(Icc (0 : ℝ) t) := Set.projIcc 0 t ht.1
  let tp (s : ℝ) : ↥(TimeSimplex T) :=
    ⟨(t, (pIcc s).1), mem_timeSimplex_iff.mpr ⟨(pIcc s).2.1, (pIcc s).2.2, ht.2⟩⟩
  let wp (s : ℝ) : ↥(Icc (0 : ℝ) T) :=
    ⟨(pIcc s).1, ⟨(pIcc s).2.1, (pIcc s).2.2.trans ht.2⟩⟩
  let f : ℝ → Ω → ℝ := fun s ω ↦ ⟪K ω (tp s) (w (wp s)), g⟫
  have hps_eq : ∀ s (hs : s ∈ Icc (0 : ℝ) t), (pIcc s).1 = s := fun s hs ↦
    @congrArg ↥(Icc (0 : ℝ) t) ℝ _ _ Subtype.val (Set.projIcc_of_mem ht.1 hs)
  have htp_eq : ∀ s (hs : s ∈ Icc (0 : ℝ) t),
      tp s = ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, ht.2⟩⟩ := fun s hs ↦
    Subtype.ext (Prod.ext rfl (hps_eq s hs))
  have hwp_eq : ∀ s (hs : s ∈ Icc (0 : ℝ) t),
      wp s = ⟨s, ⟨hs.1, hs.2.trans ht.2⟩⟩ := fun s hs ↦
    Subtype.ext (hps_eq s hs)
  have hf_mem : ∀ s ∈ Icc (0 : ℝ) t, MemLp (f s) 2 P := fun s hs ↦
    (hpt_mem s hs).ae_eq (.of_forall fun ω ↦ by dsimp only [f]; rw [htp_eq s hs, hwp_eq s hs])
  have hf_in : ∀ s (hs : s ∈ Icc (0 : ℝ) t), (hf_mem s hs).toLp (f s) ∈ S := fun s hs ↦ by
    have heq : (hf_mem s hs).toLp (f s) = (hpt_mem s hs).toLp
        (fun ω ↦ ⟪K ω ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, ht.2⟩⟩
          (w ⟨s, ⟨hs.1, hs.2.trans ht.2⟩⟩), g⟫) := Lp.ext (by
      filter_upwards [(hf_mem s hs).coeFn_toLp, (hpt_mem s hs).coeFn_toLp] with ω h1 h2
      rw [h1, h2]
      dsimp only [f]; rw [htp_eq s hs, hwp_eq s hs])
    exact (congrArg (· ∈ S) heq).mpr (hpt_in s hs)
  have hp1 : Continuous (fun s : ℝ ↦ (pIcc s).1) := continuous_subtype_val.comp continuous_projIcc
  have htp_cont : Continuous tp := (continuous_const.prodMk hp1).subtype_mk _
  have hwp_cont : Continuous wp := hp1.subtype_mk _
  have heval_cont : Continuous (fun p : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) × ℝ ↦
      ⟪p.1 (tp p.2) (w (wp p.2)), g⟫) := by
    have hK_eval : Continuous
        (fun p : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) × ℝ ↦ p.1 (tp p.2)) :=
      continuous_eval.comp (continuous_fst.prodMk (htp_cont.comp continuous_snd))
    have hw_eval : Continuous
        (fun p : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) × ℝ ↦ w (wp p.2)) :=
      w.continuous.comp (hwp_cont.comp continuous_snd)
    exact (hK_eval.clm_apply hw_eval).inner continuous_const
  have hK_meas : AEStronglyMeasurable K P := hK_mem.aestronglyMeasurable
  have hf_prod : AEStronglyMeasurable (fun p : Ω × ℝ ↦ f p.2 p.1)
      (P.prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    have hp_meas : AEStronglyMeasurable
        (fun p : Ω × ℝ ↦ (K p.1, p.2)) (P.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
      (hK_meas.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).prodMk
        (measurable_snd.aemeasurable.aestronglyMeasurable)
    exact heval_cont.comp_aestronglyMeasurable hp_meas
  let M : Ω → ℝ := fun ω ↦ ‖g‖ * (‖w‖ * ‖K ω‖)
  have hM : MemLp M 2 P := (hK_mem.norm.const_mul ‖w‖).const_mul ‖g‖
  have hf_bound : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) t, |f s ω| ≤ M ω := .of_forall fun ω s _ ↦ by
    dsimp only [f, M]
    have h1 : |⟪K ω (tp s) (w (wp s)), g⟫| ≤ ‖K ω (tp s) (w (wp s))‖ * ‖g‖ :=
      abs_real_inner_le_norm _ _
    have h2 : ‖K ω (tp s) (w (wp s))‖ ≤ ‖K ω‖ * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((K ω).norm_coe_le_norm (tp s)) (w.norm_coe_le_norm (wp s))
          (norm_nonneg _) (norm_nonneg _))
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans_eq (by ring)
  have hf_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ f s ω) (Icc (0 : ℝ) t) := .of_forall fun ω ↦
    (heval_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨hInt, hmemS⟩ := mem_closed_submodule_Lp_of_setIntegral_Ioc_continuous hS ht.1
    hf_mem hf_in hf_prod hM hf_bound hf_cont
  have hcongr : ∀ ω, ∫ s in Ioc (0 : ℝ) t, f s ω =
      ⟪volterraKernelIntegral hT (K ω) w ⟨t, ht⟩, g⟫ := fun ω ↦
    inner_volterraKernelIntegral_eq_setIntegral hT (K ω) w ht g tp wp htp_cont hwp_cont
      htp_eq hwp_eq
  have hInt' : MemLp (fun ω ↦ ⟪volterraKernelIntegral hT (K ω) w ⟨t, ht⟩, g⟫) 2 P :=
    hInt.ae_eq (.of_forall hcongr)
  have hEq' : hInt'.toLp (fun ω ↦ ⟪volterraKernelIntegral hT (K ω) w ⟨t, ht⟩, g⟫) =
      hInt.toLp (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, f s ω) := by
    refine Lp.ext ?_
    filter_upwards [hInt'.coeFn_toLp, hInt.coeFn_toLp] with ω h1 h2
    rw [h1, h2, hcongr ω]
  exact ⟨hInt', (congrArg (· ∈ S) hEq').mpr hmemS⟩

end VolterraClosure

end Papers.arxiv_2606_26065
