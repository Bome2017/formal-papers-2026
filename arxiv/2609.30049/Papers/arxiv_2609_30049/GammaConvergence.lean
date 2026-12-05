module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.MoscoConvergence
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# $\Gamma$-Convergence in Reflexive Banach Spaces and Boundary-Trace Poincaré Inequality

This module formalizes Appendix B ($\Gamma$-convergence theory in reflexive Banach spaces) and
the boundary-trace Poincaré inequality Eq. (5.7) (`eqn:generalized-Poincare`) of
Wang, Simpson, and Knap (*Optimal Recovery for Solving Variational Problems*, `arXiv:2609.30049v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Weak convergence (`Definition B.1`)**:
  `Papers.«arxiv-2609.30049».TendstoWeak`, `tendstoWeak_iff_forall_strongDual`,
  `tendstoWeak_lp_iff_forall_integral_mul`, `tendstoWeak_w1p_iff`.
* **Weak $\Gamma$-convergence (`Definition B.2`, `def:gamma-convergence`)**:
  `Papers.«arxiv-2609.30049».TendstoGammaWeak`, `tendstoGammaWeak_of_tendstoMosco`.
* **Coercivity, equi-coercivity, and fundamental theorem (`Definitions B.3–B.4`, `Theorem B.1`)**:
  `Papers.«arxiv-2609.30049».IsCoerciveFunctional`,
  `Papers.«arxiv-2609.30049».IsEquiCoerciveFamily`,
  `Papers.«arxiv-2609.30049».TendstoGammaWeak.isCoerciveFunctional`,
  `Papers.«arxiv-2609.30049».TendstoGammaWeak.tendstoWeak_of_asymptotic_min`,
  `Papers.«arxiv-2609.30049».TendstoGammaWeak.tendstoWeak_of_isMinOn`,
  `Papers.«arxiv-2609.30049».fundamental_theorem_gamma_convergence`.
* **Boundary-trace Poincaré inequality (`Eq. (5.7)`, `eqn:generalized-Poincare`)**:
  `Papers.«arxiv-2609.30049».eq_zero_of_gradient_eq_zero_of_frontierTrace_eq_zero`,
  `Papers.«arxiv-2609.30049».generalized_poincare_boundary_trace`.

## Source correspondence

* `GP_VAR_0923.tex`, Appendix B (`\label{app:gamma-convergence}`,
  lines 2875–2955):
  * Definition of weak convergence (lines 2880–2904): `TendstoWeak`,
    `tendstoWeak_iff_forall_strongDual`, `tendstoWeak_lp_iff_forall_integral_mul`,
    `tendstoWeak_w1p_iff`.
  * Definition of $\Gamma$-convergence (`\label{def:gamma-convergence}`, lines 2908–2926):
    `TendstoGammaWeak`, `tendstoGammaWeak_of_tendstoMosco`.
  * Definitions of coercivity and equi-coercivity (`\label{def:coercive}`,
    `\label{def:equi-coercive}`, lines 2930–2943): `IsCoerciveFunctional`,
    `IsEquiCoerciveFamily`.
  * Fundamental theorem of $\Gamma$-convergence (`\label{thm:gamma-convergence}`, lines 2947–2955):
    `TendstoGammaWeak.isCoerciveFunctional`, `TendstoGammaWeak.tendstoWeak_of_isMinOn`,
    `fundamental_theorem_gamma_convergence`.
* `GP_VAR_0923.tex`, Section E (`\label{eqn:generalized-Poincare}`,
  line 1982): `generalized_poincare_boundary_trace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_30049

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Weak Convergence in Reflexive Banach Spaces, `L^p(Ω)`, and `W^{1,p}(Ω)` -/

section WeakConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Weak convergence `u_M ⇀ x` in a real normed space `X` (Definition B.1). -/
def TendstoWeak (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))

/-- Definitional characterization of `TendstoWeak u x`. -/
theorem tendstoWeak_def (u : ℕ → X) (x : X) :
    TendstoWeak u x ↔
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) :=
  Iff.rfl

/-- Simp characterization of `TendstoWeak u x`. -/
@[simp, grind =]
theorem tendstoWeak_iff {u : ℕ → X} {x : X} :
    TendstoWeak u x ↔
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) :=
  Iff.rfl

/-- Characterization of weak convergence via continuous linear functionals `ψ ∈ X^*`
(Definition B.1, display equation). -/
theorem tendstoWeak_iff_forall_strongDual {u : ℕ → X} {x : X} :
    TendstoWeak u x ↔ ∀ ψ : StrongDual ℝ X, Tendsto (fun n ↦ ψ (u n)) atTop (𝓝 (ψ x)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto

/-- A constant sequence converges weakly to its value. -/
theorem tendstoWeak_const (x : X) : TendstoWeak (fun _ : ℕ ↦ x) x :=
  tendsto_const_nhds

/-- Strong norm convergence implies weak convergence. -/
theorem TendstoWeak.of_tendsto {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    TendstoWeak u x :=
  ((toWeakSpaceCLM ℝ X).continuous.tendsto x).comp hu

/-- Weak convergence is preserved under reindexing by any map `σ : ℕ → ℕ` tending to `∞`. -/
theorem TendstoWeak.comp {u : ℕ → X} {x : X} (hu : TendstoWeak u x)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : TendstoWeak (u ∘ σ) x :=
  (tendstoWeak_iff.1 hu).comp hσ

/-- Continuous linear maps preserve weak convergence. -/
theorem TendstoWeak.clm_comp (T : X →L[ℝ] Y) {u : ℕ → X} {x : X} (hu : TendstoWeak u x) :
    TendstoWeak (fun n ↦ T (u n)) (T x) :=
  tendstoWeak_iff_forall_strongDual.2 fun ψ ↦
    tendstoWeak_iff_forall_strongDual.1 hu (ψ.comp T)

/-- Weak convergence is additive. -/
theorem TendstoWeak.add {u v : ℕ → X} {x y : X}
    (hu : TendstoWeak u x) (hv : TendstoWeak v y) :
    TendstoWeak (fun n ↦ u n + v n) (x + y) := by
  rw [tendstoWeak_iff_forall_strongDual] at hu hv ⊢
  intro ψ
  simpa only [map_add] using (hu ψ).add (hv ψ)

/-- Weak convergence is closed under subtraction. -/
theorem TendstoWeak.sub {u v : ℕ → X} {x y : X}
    (hu : TendstoWeak u x) (hv : TendstoWeak v y) :
    TendstoWeak (fun n ↦ u n - v n) (x - y) := by
  rw [tendstoWeak_iff_forall_strongDual] at hu hv ⊢
  intro ψ
  simpa only [map_sub] using (hu ψ).sub (hv ψ)

/-- Weak convergence is closed under scalar multiplication. -/
theorem TendstoWeak.smul (c : ℝ) {u : ℕ → X} {x : X} (hu : TendstoWeak u x) :
    TendstoWeak (fun n ↦ c • u n) (c • x) := by
  rw [tendstoWeak_iff_forall_strongDual] at hu ⊢
  intro ψ
  simpa only [map_smul, smul_eq_mul] using tendsto_const_nhds.mul (hu ψ)

/-- Weak limits in real normed spaces are unique. -/
theorem TendstoWeak.unique {u : ℕ → X} {x y : X}
    (hx : TendstoWeak u x) (hy : TendstoWeak u y) : x = y :=
  (toWeakSpace ℝ X).injective (tendsto_nhds_unique hx hy)

end WeakConvergence

section LpAndW1pWeak

open TauCeti

/-- In `L^p(Ω)` with `1 < p < ∞` and Hölder conjugate `q`, `u_n ⇀ u` holds if and only if
`∫_Ω u_n(y) ψ(y) dy → ∫_Ω u(y) ψ(y) dy` for every `ψ ∈ L^q(Ω)` (Definition B.1). -/
theorem tendstoWeak_lp_iff_forall_integral_mul
    {E : Type*} [TopologicalSpace E] [MeasureSpace E] {Ω : Opens E}
    [SigmaFinite (volume.restrict (Ω : Set E))]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → Lp ℝ p (volume.restrict (Ω : Set E))}
    {x : Lp ℝ p (volume.restrict (Ω : Set E))} :
    TendstoWeak u x ↔
      ∀ ψ : Lp ℝ q (volume.restrict (Ω : Set E)),
        Tendsto (fun n ↦ ∫ y in (Ω : Set E), u n y * ψ y) atTop
          (𝓝 (∫ y in (Ω : Set E), x y * ψ y)) := by
  rw [tendstoWeak_iff_forall_strongDual]
  let e := Lp.dualEquiv ℝ (volume.restrict (Ω : Set E)) q p hp hp_top
  refine ⟨fun h ψ ↦ ?_, fun h Λ ↦ ?_⟩
  · simpa only [e, Lp.dualEquiv_apply, mul_comm (ψ _)] using h (e ψ)
  · obtain ⟨ψ, rfl⟩ := e.surjective Λ
    simpa only [e, Lp.dualEquiv_apply, mul_comm (ψ _)] using h ψ

/-- In `W^{1,p}(Ω)`, weak convergence `u_n ⇀ u` is equivalent to simultaneous weak convergence
`u_n ⇀ u` in `L^p(Ω)` and `∇u_n ⇀ ∇u` in `L^p(Ω; E)` (Definition B.1). -/
theorem tendstoWeak_w1p_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → W1p volume Ω p} {x : W1p volume Ω p} :
    TendstoWeak u x ↔
      TendstoWeak (fun n ↦ W1p.value (u n)) (W1p.value x) ∧
        TendstoWeak (fun n ↦ W1p.gradient (u n)) (W1p.gradient x) := by
  refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun ⟨hval, hgrad⟩ ↦ ?_⟩
  · simpa only [W1p.valueL_apply] using
      hu.clm_comp (W1p.valueL (mu := volume) (Omega := Ω) (p := p))
  · simpa only [W1p.gradientL_apply] using
      hu.clm_comp (W1p.gradientL (mu := volume) (Omega := Ω) (p := p))
  · rw [tendstoWeak_iff_forall_strongDual] at hval hgrad ⊢
    intro ψ
    obtain ⟨Φ, hΦ, -⟩ := (W1p.jetₗᵢ (mu := volume) (Omega := Ω) (p := p)).exists_extension_norm_eq ψ
    let asm := assembleJetLp (volume : Measure E) Ω p
    let inlL := ContinuousLinearMap.inl ℝ (Lp ℝ p (volume.restrict (Ω : Set E)))
      (Lp E p (volume.restrict (Ω : Set E)))
    let inrL := ContinuousLinearMap.inr ℝ (Lp ℝ p (volume.restrict (Ω : Set E)))
      (Lp E p (volume.restrict (Ω : Set E)))
    let Φ₁ : StrongDual ℝ (Lp ℝ p (volume.restrict (Ω : Set E))) := Φ.comp (asm.comp inlL)
    let Φ₂ : StrongDual ℝ (Lp E p (volume.restrict (Ω : Set E))) := Φ.comp (asm.comp inrL)
    have hdecomp (w : W1p volume Ω p) : ψ w = Φ₁ (W1p.value w) + Φ₂ (W1p.gradient w) := by
      have h1 : ψ w = Φ (W1p.jetₗᵢ w) := (DFunLike.congr_fun hΦ w).symm
      have h2 : W1p.jetₗᵢ w = asm (W1p.value w, W1p.gradient w) := by
        rw [W1p.jetₗᵢ_apply, W1p.value_coe, W1p.gradient_coe]
        exact (assembleJetLp_value_gradient p (w : Sobolev1JetLp volume Ω p)).symm
      have hpair : (W1p.value w, W1p.gradient w) = inlL (W1p.value w) + inrL (W1p.gradient w) := by
        ext <;> simp [inlL, inrL]
      rw [h1, h2, hpair, map_add, map_add]
      rfl
    simpa only [hdecomp] using (hval Φ₁).add (hgrad Φ₂)

end LpAndW1pWeak

/-! ### Section 2: Weak $\Gamma$-Convergence (Definition B.2) -/

section GammaWeak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Weak $\Gamma$-convergence of a sequence of functionals `F : ℕ → X → EReal` to `F₀ : X → EReal`
on a normed space `X` (`def:gamma-convergence`, lines 2908–2926):
1. Liminf inequality along every weakly convergent sequence `u_n ⇀ x`.
2. Existence of a weakly convergent recovery sequence `u_n ⇀ x` with `F_n(u_n) → F₀(x)`. -/
def TendstoGammaWeak (F : ℕ → X → EReal) (F₀ : X → EReal) : Prop :=
  (∀ (x : X) (u : ℕ → X), TendstoWeak u x → F₀ x ≤ liminf (fun n ↦ F n (u n)) atTop) ∧
    ∀ x : X, ∃ u : ℕ → X, TendstoWeak u x ∧ Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (F₀ x))

/-- Definitional characterization of `TendstoGammaWeak F F₀`. -/
theorem tendstoGammaWeak_def (F : ℕ → X → EReal) (F₀ : X → EReal) :
    TendstoGammaWeak F F₀ ↔
      (∀ (x : X) (u : ℕ → X), TendstoWeak u x → F₀ x ≤ liminf (fun n ↦ F n (u n)) atTop) ∧
        ∀ x : X, ∃ u : ℕ → X, TendstoWeak u x ∧ Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (F₀ x)) :=
  Iff.rfl

/-- Simp characterization of `TendstoGammaWeak F F₀`. -/
@[simp, grind =]
theorem tendstoGammaWeak_iff {F : ℕ → X → EReal} {F₀ : X → EReal} :
    TendstoGammaWeak F F₀ ↔
      (∀ (x : X) (u : ℕ → X), TendstoWeak u x → F₀ x ≤ liminf (fun n ↦ F n (u n)) atTop) ∧
        ∀ x : X, ∃ u : ℕ → X, TendstoWeak u x ∧ Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (F₀ x)) :=
  Iff.rfl

/-- Liminf inequality of weak $\Gamma$-convergence. -/
theorem TendstoGammaWeak.le_liminf {F : ℕ → X → EReal} {F₀ : X → EReal}
    (h : TendstoGammaWeak F F₀) {x : X} {u : ℕ → X} (hu : TendstoWeak u x) :
    F₀ x ≤ liminf (fun n ↦ F n (u n)) atTop :=
  h.1 x u hu

/-- Recovery sequence existence of weak $\Gamma$-convergence. -/
theorem TendstoGammaWeak.exists_recovery {F : ℕ → X → EReal} {F₀ : X → EReal}
    (h : TendstoGammaWeak F F₀) (x : X) :
    ∃ u : ℕ → X, TendstoWeak u x ∧ Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (F₀ x)) :=
  h.2 x

/-- Weak $\Gamma$-convergence passes to any strictly increasing subsequence `σ : ℕ → ℕ`. -/
theorem TendstoGammaWeak.comp_strictMono {F : ℕ → X → EReal} {F₀ : X → EReal}
    (h : TendstoGammaWeak F F₀) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoGammaWeak (fun k ↦ F (σ k)) F₀ := by
  refine ⟨fun x v hv ↦ ?_, fun x ↦ ?_⟩
  · let vExt : ℕ → X := Function.extend σ v (fun _ ↦ x)
    have hvExt : TendstoWeak vExt x := tendsto_def.2 fun U hU ↦ by
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hv.eventually_mem hU)
      filter_upwards [eventually_ge_atTop (σ J)] with n hn
      by_cases hn' : ∃ j, σ j = n
      · obtain ⟨j, rfl⟩ := hn'
        dsimp only [vExt]
        rw [mem_preimage, hσ.injective.extend_apply]
        exact hJ j (hσ.le_iff_le.1 hn)
      · dsimp only [vExt]
        rw [mem_preimage, Function.extend_apply' _ _ _ hn']
        exact mem_of_mem_nhds hU
    simpa only [vExt, Function.comp_def, hσ.injective.extend_apply] using
      (h.le_liminf hvExt).trans (hσ.tendsto_atTop.liminf_le_liminf_comp
        (u := fun n ↦ F n (vExt n)))
  · obtain ⟨u, hu, hlim⟩ := h.exists_recovery x
    exact ⟨u ∘ σ, hu.comp hσ.tendsto_atTop, hlim.comp hσ.tendsto_atTop⟩

/-- Mosco convergence (`TauCeti.TendstoMosco`) implies weak $\Gamma$-convergence
(`TendstoGammaWeak`). -/
theorem tendstoGammaWeak_of_tendstoMosco {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hM : TauCeti.TendstoMosco F F₀) : TendstoGammaWeak F F₀ := by
  refine ⟨fun _ _ hu ↦ hM.le_liminf hu, fun x ↦ ?_⟩
  obtain ⟨u, hu_norm, hsup⟩ := hM.exists_tendsto_limsup_le x
  have hu_weak : TendstoWeak u x := TendstoWeak.of_tendsto hu_norm
  refine ⟨u, hu_weak, tendsto_of_le_liminf_of_limsup_le (hM.le_liminf hu_weak) hsup⟩

end GammaWeak

/-! ### Section 3: Coercivity, Equi-Coercivity, and Fundamental Theorem (`Theorem B.1`) -/

section FundamentalTheorem

variable {X : Type*} [NormedAddCommGroup X]

/-- Coercivity of a functional `F : X → EReal` (`def:coercive`, lines 2930–2935):
every sublevel set `{x : X | F x ≤ β}` (`β : ℝ`) is bounded in `X`. -/
def IsCoerciveFunctional (F : X → EReal) : Prop :=
  ∀ β : ℝ, IsBounded {x : X | F x ≤ (β : EReal)}

/-- Definitional characterization of `IsCoerciveFunctional F`. -/
theorem isCoerciveFunctional_def (F : X → EReal) :
    IsCoerciveFunctional F ↔ ∀ β : ℝ, IsBounded {x : X | F x ≤ (β : EReal)} :=
  Iff.rfl

/-- Simp characterization of `IsCoerciveFunctional F`. -/
@[simp, grind =]
theorem isCoerciveFunctional_iff {F : X → EReal} :
    IsCoerciveFunctional F ↔ ∀ β : ℝ, IsBounded {x : X | F x ≤ (β : EReal)} :=
  Iff.rfl

/-- Equivalence between `IsCoerciveFunctional` and `TauCeti.IsNormCoercive`. -/
theorem isCoerciveFunctional_iff_isNormCoercive (F : X → EReal) :
    IsCoerciveFunctional F ↔ TauCeti.IsNormCoercive F :=
  TauCeti.isNormCoercive_iff.symm

/-- Equi-coercivity of a sequence of functionals `F : ℕ → X → EReal` (`def:equi-coercive`,
lines 2937–2943): for every `β : ℝ`, `⋃ M, {x : X | F M x ≤ β}` is bounded in `X`. -/
def IsEquiCoerciveFamily (F : ℕ → X → EReal) : Prop :=
  ∀ β : ℝ, IsBounded (⋃ M : ℕ, {x : X | F M x ≤ (β : EReal)})

/-- Definitional characterization of `IsEquiCoerciveFamily F`. -/
theorem isEquiCoerciveFamily_def (F : ℕ → X → EReal) :
    IsEquiCoerciveFamily F ↔ ∀ β : ℝ, IsBounded (⋃ M : ℕ, {x : X | F M x ≤ (β : EReal)}) :=
  Iff.rfl

/-- Simp characterization of `IsEquiCoerciveFamily F`. -/
@[simp, grind =]
theorem isEquiCoerciveFamily_iff {F : ℕ → X → EReal} :
    IsEquiCoerciveFamily F ↔ ∀ β : ℝ, IsBounded (⋃ M : ℕ, {x : X | F M x ≤ (β : EReal)}) :=
  Iff.rfl

/-- Equivalence between `IsEquiCoerciveFamily` and `TauCeti.IsUniformNormCoercive`. -/
theorem isEquiCoerciveFamily_iff_isUniformNormCoercive (F : ℕ → X → EReal) :
    IsEquiCoerciveFamily F ↔ TauCeti.IsUniformNormCoercive F := by
  rw [isEquiCoerciveFamily_iff, TauCeti.isUniformNormCoercive_iff]
  refine ⟨fun h β ↦ ?_, fun h β ↦ ?_⟩
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (h β)
    exact ⟨R, fun M x hx ↦ hR x (mem_iUnion.2 ⟨M, hx⟩)⟩
  · obtain ⟨R, hR⟩ := h β
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun x hx ↦ ?_⟩
    obtain ⟨M, hMx⟩ := mem_iUnion.1 hx
    exact hR M x hMx

variable [NormedSpace ℝ X]

/-- **Fundamental theorem of $\Gamma$-convergence, part 1 (`thm:gamma-convergence`, line 2951)**:
the weak $\Gamma$-limit `F₀` of an equi-coercive sequence `F` is coercive. -/
theorem TendstoGammaWeak.isCoerciveFunctional
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hcoerc : IsEquiCoerciveFamily F) (hgamma : TendstoGammaWeak F F₀) :
    IsCoerciveFunctional F₀ := by
  intro β
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hcoerc (β + 1))
  refine isBounded_iff_forall_norm_le.2 ⟨max R 0, fun x hx ↦ ?_⟩
  obtain ⟨u, hu_weak, hu_lim⟩ := hgamma.exists_recovery x
  have hlt : F₀ x < ((β + 1 : ℝ) : EReal) :=
    hx.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one β))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_lim.eventually (Iio_mem_nhds hlt))
  have hclosed : TauCeti.IsWeakSeqClosed (closedBall (0 : X) (max R 0)) :=
    (isClosed_closedBall).isWeakSeqClosed_of_convex (convex_closedBall 0 (max R 0))
  have hmem_ball : x ∈ closedBall (0 : X) (max R 0) := by
    refine TauCeti.isWeakSeqClosed_iff.1 hclosed (fun k ↦ ?_)
      (hu_weak.comp (tendsto_add_atTop_nat N))
    rw [mem_closedBall, dist_zero_right]
    have hle : F (k + N) (u (k + N)) ≤ ((β + 1 : ℝ) : EReal) :=
      (hN (k + N) (Nat.le_add_left N k)).le
    exact (hR (u (k + N)) (mem_iUnion.2 ⟨k + N, hle⟩)).trans (le_max_left R 0)
  simpa only [mem_closedBall, dist_zero_right] using hmem_ball

/-- **Fundamental theorem of $\Gamma$-convergence, part 2 (asymptotic minimizers)**:
in a reflexive Banach space `X`, if `F` is equi-coercive, `F` $\Gamma$-converges weakly to `F₀`,
and `F₀` has a unique global minimizer `u_star`, then every asymptotic minimizing sequence `u_min`
(`F M (u_min M) ≤ ⨅ x, F M x + ε M` with `0 ≤ ε M → 0`) converges weakly to `u_star`. -/
theorem TendstoGammaWeak.tendstoWeak_of_asymptotic_min
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hcoerc : IsEquiCoerciveFamily F) (hgamma : TendstoGammaWeak F F₀)
    {u_star : X} (hmin : IsMinOn F₀ univ u_star)
    (huniq : ∀ y, IsMinOn F₀ univ y → y = u_star)
    {u_min : ℕ → X} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hu : ∀ M, F M (u_min M) ≤ (⨅ x, F M x) + (ε M : EReal)) :
    TendstoWeak u_min u_star := by
  by_cases hsub : Subsingleton X
  · exact (tendstoWeak_const u_star).congr fun n ↦ congrArg (toWeakSpace ℝ X) (hsub.elim u_star _)
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨z, hz⟩ := exists_ne u_star
    have hFu_lt_top : F₀ u_star < ⊤ := by
      by_contra! htop
      have hmin_z : IsMinOn F₀ univ z := fun y _ ↦
        (le_top.trans (top_le_iff.1 htop).symm.le).trans (hmin (mem_univ y))
      exact hz (huniq z hmin_z)
    obtain ⟨t', hft'⟩ : ∃ t' : ℝ, F₀ u_star < (t' : EReal) := by
      induction hfx : F₀ u_star with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (lt_add_one r)⟩
      | top => exact False.elim (lt_irrefl ⊤ (hfx ▸ hFu_lt_top))
    obtain ⟨w, -, hw_lim⟩ := hgamma.exists_recovery u_star
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hw_lim.eventually (Iio_mem_nhds hft'))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hε.eventually (Iio_mem_nhds zero_lt_one))
    let N := max N₁ N₂
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hcoerc (t' + 1))
    have hu_bdd : IsBounded (range u_min) := by
      have htail : IsBounded (u_min '' {n : ℕ | N ≤ n}) := by
        refine isBounded_iff_forall_norm_le.2 ⟨R, fun _ ⟨n, hn, h⟩ ↦ ?_⟩
        subst h
        have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
        have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
        have h1 : F n (w n) ≤ (t' : EReal) := (hN₁ n hn₁).le
        have h2 : (ε n : EReal) ≤ (1 : EReal) := EReal.coe_le_coe_iff.2 (hN₂ n hn₂).le
        have hle : F n (u_min n) ≤ ((t' + 1 : ℝ) : EReal) := by
          calc F n (u_min n)
              ≤ (⨅ x, F n x) + (ε n : EReal) := hu n
            _ ≤ F n (w n) + (ε n : EReal) := add_le_add (iInf_le (F n) (w n)) le_rfl
            _ ≤ (t' : EReal) + (1 : EReal) := add_le_add h1 h2
            _ = ((t' + 1 : ℝ) : EReal) := by norm_cast
        exact hR (u_min n) (mem_iUnion.2 ⟨n, hle⟩)
      exact (((finite_lt_nat N).image u_min).isBounded.union htail).subset fun _ ⟨n, hn⟩ ↦
        hn ▸ (lt_or_ge n N).imp (fun h ↦ ⟨n, h, rfl⟩) (fun h ↦ ⟨n, h, rfl⟩)
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, hσ, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    let φ := ν ∘ σ
    have hφ : StrictMono φ := hνσ
    obtain ⟨x₀, ψ, hψ, hx₀_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX
        (hu_bdd.subset (range_comp_subset_range φ u_min)))
      (fun k ↦ mem_range_self k)
    let ρ := φ ∘ ψ
    have hρ : StrictMono ρ := hφ.comp hψ
    have hx₀_min : IsMinOn F₀ univ x₀ := fun y _ ↦ by
      obtain ⟨z_rec, -, hz_lim⟩ := hgamma.exists_recovery y
      have hε_coe : Tendsto (fun j ↦ (ε (ρ j) : EReal)) atTop (𝓝 (0 : EReal)) :=
        EReal.tendsto_coe.2 (hε.comp hρ.tendsto_atTop)
      have hz_sub : Tendsto (fun j ↦ F (ρ j) (z_rec (ρ j))) atTop (𝓝 (F₀ y)) :=
        hz_lim.comp hρ.tendsto_atTop
      have hsum_sup :
          limsup (fun j ↦ F (ρ j) (z_rec (ρ j)) + (ε (ρ j) : EReal)) atTop ≤ F₀ y := by
        calc limsup (fun j ↦ F (ρ j) (z_rec (ρ j)) + (ε (ρ j) : EReal)) atTop
            ≤ limsup (fun j ↦ F (ρ j) (z_rec (ρ j))) atTop +
                limsup (fun j ↦ (ε (ρ j) : EReal)) atTop :=
              EReal.limsup_add_le (.inr (by rw [hε_coe.limsup_eq]; exact EReal.coe_ne_top 0))
                (.inr (by rw [hε_coe.limsup_eq]; exact EReal.coe_ne_bot 0))
          _ = F₀ y + (0 : EReal) := by rw [hz_sub.limsup_eq, hε_coe.limsup_eq]
          _ = F₀ y := add_zero _
      calc F₀ x₀
          ≤ liminf (fun j ↦ F (ρ j) (u_min (ρ j))) atTop :=
            (hgamma.comp_strictMono hρ).le_liminf hx₀_weak
        _ ≤ liminf (fun j ↦ F (ρ j) (z_rec (ρ j)) + (ε (ρ j) : EReal)) atTop :=
            liminf_le_liminf (Eventually.of_forall fun j ↦
              (hu (ρ j)).trans (add_le_add (iInf_le (F (ρ j)) (z_rec (ρ j))) le_rfl))
        _ ≤ limsup (fun j ↦ F (ρ j) (z_rec (ρ j)) + (ε (ρ j) : EReal)) atTop :=
            liminf_le_limsup
        _ ≤ F₀ y := hsum_sup
    have hx₀_eq : x₀ = u_star := huniq x₀ hx₀_min
    exact ⟨σ ∘ ψ, hx₀_eq ▸ hx₀_weak⟩

/-- **Fundamental theorem of $\Gamma$-convergence, part 2 (`thm:gamma-convergence`, line 2952)**:
in a reflexive Banach space `X`, if `F` is equi-coercive, `F` $\Gamma$-converges weakly to `F₀`,
and `F₀` has a unique global minimizer `u_star`, then every sequence of global minimizers
`u_min` of `F` converges weakly to `u_star`. -/
theorem TendstoGammaWeak.tendstoWeak_of_isMinOn
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hcoerc : IsEquiCoerciveFamily F) (hgamma : TendstoGammaWeak F F₀)
    {u_star : X} (hmin : IsMinOn F₀ univ u_star)
    (huniq : ∀ y, IsMinOn F₀ univ y → y = u_star)
    {u_min : ℕ → X} (hu : ∀ M, IsMinOn (F M) univ (u_min M)) :
    TendstoWeak u_min u_star := by
  refine hgamma.tendstoWeak_of_asymptotic_min hX hcoerc hmin huniq
    (ε := fun _ ↦ 0) tendsto_const_nhds fun M ↦ ?_
  have hinf : (⨅ x, F M x) = F M (u_min M) :=
    le_antisymm (iInf_le (F M) (u_min M)) (le_iInf fun y ↦ hu M (mem_univ y))
  simp [hinf]

/-- **The fundamental theorem of $\Gamma$-convergence (`Theorem B.1`, `thm:gamma-convergence`,
lines 2947–2955)**: in a reflexive Banach space `X`, if `{F_M}` is equi-coercive and
$\Gamma$-converges weakly to `F` which admits a unique minimizer `u_star`, then:
1. `F` is coercive; and
2. every sequence of minimizers of `{F_M}` converges weakly in `X` to `u_star`. -/
theorem fundamental_theorem_gamma_convergence
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {F : ℕ → X → EReal} {F₀ : X → EReal}
    (hcoerc : IsEquiCoerciveFamily F) (hgamma : TendstoGammaWeak F F₀)
    {u_star : X} (hmin : IsMinOn F₀ univ u_star)
    (huniq : ∀ y, IsMinOn F₀ univ y → y = u_star) :
    IsCoerciveFunctional F₀ ∧
      ∀ u_min : ℕ → X, (∀ M, IsMinOn (F M) univ (u_min M)) → TendstoWeak u_min u_star :=
  ⟨hgamma.isCoerciveFunctional hcoerc,
    fun _ hu ↦ hgamma.tendstoWeak_of_isMinOn hX hcoerc hmin huniq hu⟩

end FundamentalTheorem

/-! ### Section 4: Boundary-Trace Poincaré Inequality (`Eq. (5.7)`, `eqn:generalized-Poincare`) -/

section BoundaryTracePoincare

open TauCeti

private theorem const_eq_zero_of_mem_w1p0Submodule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))}
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))]
    {c : ℝ} (hc : W1p.const c ∈ w1p0Submodule volume Ω p) :
    c = 0 := by
  let n := Module.finrank ℝ E
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × E)) = n + 1 := by
    have hprod : Module.finrank ℝ (ℝ × E) = 1 + n := by
      rw [Module.finrank_prod, Module.finrank_self]
    simpa [n, add_comm] using
      (WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq.trans hprod
  let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  let eFin : Fin (Module.finrank ℝ (WithLp 2 (ℝ × E))) ≃ Fin (n + 1) := finCongr hfin
  let equivFin : EuclideanSpace ℝ (Fin (Module.finrank ℝ (WithLp 2 (ℝ × E)))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    ((WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ (WithLp 2 (ℝ × E))) → ℝ)).trans
      ((LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) eFin).trans
        (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm)).isometryOfInner fun x y ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        LinearEquiv.trans_apply, WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply]
      rw [← eFin.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [LinearEquiv.piCongrLeft]
  let g : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (b.repr.trans equivFin).symm.toAffineIsometryEquiv
  let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨g ⁻¹' (Ω : Set (WithLp 2 (ℝ × E))), Ω.isOpen.preimage g.continuous⟩
  have hUΩ : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      g ⁻¹' (Ω : Set (WithLp 2 (ℝ × E))) := rfl
  have hU_bdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : WithLp 2 (ℝ × E))
    refine (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (r := R₀ + dist (g 0) 0)).subset fun y hy ↦ ?_
    rw [mem_ball]
    have h1 := hR₀ hy
    rw [mem_ball] at h1
    calc dist y 0 = dist (g y) (g 0) := (g.isometry.dist_eq y 0).symm
      _ ≤ dist (g y) 0 + dist 0 (g 0) := dist_triangle _ _ _
      _ < R₀ + dist (g 0) 0 := by rw [dist_comm 0 (g 0)]; linarith
  obtain ⟨R, hU_ball⟩ := hU_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let v : W1p volume U p := W1p.compAffineIsometryEquivL g hUΩ (W1p.const c)
  have hv_mem : v ∈ w1p0Submodule volume U p :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUΩ hc
  have hv_grad : W1p.gradient v = 0 := by
    refine Lp.ext ?_
    have h0U := Lp.coeFn_zero (EuclideanSpace ℝ (Fin (n + 1))) p
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    have hg0 : (W1p.gradient (W1p.const c : W1p volume Ω p)) =ᵐ[
        volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] 0 := by
      rw [W1p.gradient_const]
      exact Lp.coeFn_zero (WithLp 2 (ℝ × E)) p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))
    have hqmp : QuasiMeasurePreserving g
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      (g.measurePreserving.restrict_preimage Ω.isOpen.measurableSet).quasiMeasurePreserving
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae g hUΩ (W1p.const (p := p) c),
      hqmp.ae hg0, h0U] with y hy hz h0
    dsimp only [v]
    rw [hy, hz, h0]
    simp
  have hv_norm : ‖W1p.value v‖ = 0 := by
    have hle := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hU_ball hv_mem
    rw [hv_grad, norm_zero, mul_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  have hv_zero : W1p.value v = 0 := norm_eq_zero.1 hv_norm
  have hU_ne : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨g.symm x₀, ?_⟩
    change g (g.symm x₀) ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    simpa only [AffineIsometryEquiv.apply_symm_apply] using hx₀
  have hvol_pos : 0 < volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) univ := by
    rw [Measure.restrict_apply_univ]
    exact U.isOpen.measure_pos volume hU_ne
  have hval_ae : (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ c) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] 0 := by
    have hfinU : IsFiniteMeasure
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU_bdd.measure_lt_top⟩
    have h1 := W1p.value_compAffineIsometryEquivL_ae g hUΩ (W1p.const (p := p) c)
    have h2 : (W1p.value (W1p.const c : W1p volume Ω p)) =ᵐ[
        volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] fun _ ↦ c := by
      rw [W1p.value_const]
      exact Lp.coeFn_const p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) c
    have hqmp : QuasiMeasurePreserving g
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      (g.measurePreserving.restrict_preimage Ω.isOpen.measurableSet).quasiMeasurePreserving
    filter_upwards [h1, hqmp.ae h2,
      Lp.coeFn_zero ℝ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      with y hy1 hy2 hy0
    have hy_eq : W1p.value v y = 0 := by
      rw [hv_zero]
      exact hy0
    dsimp only [v] at hy_eq
    exact hy2.symm.trans (hy1.symm.trans hy_eq)
  by_contra hc_ne
  have hnull : volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) univ = 0 := by
    simpa [hc_ne] using ae_iff.1 hval_ae
  exact hvol_pos.ne' hnull

/-- On a preconnected, nonempty, bounded Lipschitz domain `Ω ⊆ ℝ × E` with `1 ≤ p < ∞`, any
Sobolev function `u ∈ W^{1,p}(Ω)` with vanishing weak gradient and vanishing frontier trace is
identically zero. -/
theorem eq_zero_of_gradient_eq_zero_of_frontierTrace_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {u : W1p volume Ω p} (hgrad : W1p.gradient u = 0)
    (htr : W1p.frontierTrace hp hΩ hb u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hu_const : u = W1p.const c := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [W1p.value_const]
    filter_upwards [hc, Lp.coeFn_const p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) c]
      with x hx1 hx2
    exact hx1.trans hx2.symm
  have hconst_mem : (W1p.const c : W1p volume Ω p) ∈ w1p0Submodule volume Ω p :=
    (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp hΩ hb (W1p.const c)).2 (hu_const ▸ htr)
  have hc0 : c = 0 := const_eq_zero_of_mem_w1p0Submodule hb hne hconst_mem
  rw [hu_const, hc0]
  refine W1p.ext_value (Lp.ext ?_)
  rw [W1p.value_const]
  filter_upwards [Lp.coeFn_const p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (0 : ℝ),
    Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))] with x hx1 hx2
  have hv0 : W1p.value (0 : W1p volume Ω p) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  rw [hv0, hx1, hx2]
  simp

/-- **Boundary-trace Poincaré inequality (`Eq. (5.7)`, `eqn:generalized-Poincare`, line 1982)**:
on a preconnected, nonempty, bounded Lipschitz domain `Ω ⊆ ℝ × E` and for every `1 ≤ p < ∞`,
there exists a constant `C > 0` such that
`‖u‖_{W^{1,p}(Ω)} ≤ C (‖∇u‖_{L^p(Ω)} + ‖u‖_{L^p(∂Ω)})` for all `u ∈ W^{1,p}(Ω)`. -/
theorem generalized_poincare_boundary_trace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω p,
      ‖u‖ ≤ C * (‖W1p.gradient u‖ + ‖W1p.frontierTrace hp hΩ hb u‖) := by
  let T : W1p volume Ω p →L[ℝ]
      Lp ℝ p ((μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ×
      Lp (WithLp 2 (ℝ × E)) p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    (W1p.frontierTrace hp hΩ hb).prod W1p.gradientL
  have hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := p)) :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hΩ hb
  have hbound : ∀ u : W1p volume Ω p, ‖u‖ ≤ (1 : ℝ) * ‖T u‖ + ‖W1p.valueL u‖ := fun u ↦ by
    have hgrad : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply] using
        norm_snd_le (W1p.frontierTrace hp hΩ hb u, W1p.gradient u)
    rw [one_mul, W1p.valueL_apply]
    linarith [W1p.norm_le_norm_value_add_norm_gradient u]
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume Ω p)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have htr : W1p.frontierTrace hp hΩ hb u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, Prod.fst_zero] using congrArg Prod.fst hu
    have hgrad : W1p.gradient u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply, Prod.snd_zero] using
        congrArg Prod.snd hu
    exact eq_zero_of_gradient_eq_zero_of_frontierTrace_eq_zero hp hΩ hb hconn hne hgrad htr
  obtain ⟨c, hc, hce⟩ := T.exists_pos_mul_norm_le_of_compact_estimate (C := 1) hK hbound
    isClosed_univ hdisj
  refine ⟨c⁻¹, inv_pos.mpr hc, fun u ↦ ?_⟩
  rw [le_inv_mul_iff₀ hc]
  have hTu : ‖T u‖ ≤ ‖W1p.gradient u‖ + ‖W1p.frontierTrace hp hΩ hb u‖ := by
    rw [show T u = (W1p.frontierTrace hp hΩ hb u, W1p.gradient u) by
      simp only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply], Prod.norm_def,
      add_comm]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (hce u Submodule.mem_top).trans hTu

end BoundaryTracePoincare

end Papers.arxiv_2609_30049
