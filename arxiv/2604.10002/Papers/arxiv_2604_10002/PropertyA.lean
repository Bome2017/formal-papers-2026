module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Lakzian, "A generalization of the
   inverse mapping theorem in infinite dimensions", arXiv:2604.10002 (v1),
   https://arxiv.org/abs/2604.10002. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Newton-Type Step, Weak-Weak Continuity, and the Property A Hierarchy

This module formalizes under standard Lean axioms the core Property $\mathsf{A}$ definitions
and witness hierarchy from Section 1.1 (`\label{defn:prop-a}`) of `arXiv:2604.10002v1`.

## Main declarations

- **Newton-type step and fixed-point locus**: `newtonStep`, `newtonStep_def`, `newtonStep_apply`,
  `isFixedPt_newtonStep_iff`, `fixedPointsOn_newtonStep_eq`, `fixedPointsOn_newtonStep_eq'`,
  `exists_counterexample_newtonStep_fixedPoints_without_map_zero`.
- **Weak-weak continuity and quasi-nonexpansiveness**: `IsWeakWeakContinuousOn`,
  `ContinuousLinearMap.isWeakWeakContinuousOn`, `IsWeakWeakContinuousOn.newtonStep`,
  `IsPaperQuasiNonexpansiveOn`.
- **Property $\mathsf{A}$ witnesses, pointwise predicates, and local extensions**:
  `IsPropAWitnessBase`, `HasStrongPropAWitness`, `HasPropAWitness`, `HasQNEPropAWitness`,
  `HasWeakPropAWitness`, `HasWeaklyContPropAWitness`, `HasStrongLinAWitness`, `HasLinAWitness`,
  `HasQNELinAWitness`, `HasWeakLinAWitness`, pointwise interior predicates (`HasStrongPropAAt`,
  `HasPropAAt`, `HasWeaklyContPropAAt`, `HasQNEPropAAt`, `HasWeakPropAAt`, `HasStrongLinAAt`,
  `HasLinAAt`, `HasQNELinAAt`, `HasWeakLinAAt`), local-extension predicates
  (`HasStrongPropAAtExt` through `HasWeakLinAAtExt`), and the full implication and
  open-domain restriction API.
- **Continuity of Property $\mathsf{A}$ maps and Banach-space counterexample**:
  `HasPropAWitness.continuousOn_of_isInducing`, `HasPropAWitness.continuousAt_of_isInducing`,
  `HasStrongPropAWitness.continuousOn_of_isInducing`,
  `HasStrongPropAWitness.continuousAt_of_isInducing`, `HasStrongLinAWitness.surjective`,
  `HasStrongLinAWitness.continuousOn`, `HasStrongLinAWitness.continuousAt`,
  `HasStrongLinAAt.continuousAt`, `exists_counterexample_hasLinAWitness_not_continuousAt`.

## Source correspondence

Anchored to `BanachEDIMTarxivApril2026.tex` (`arXiv:2604.10002v1`):
- Definition 1.1 (`\label{defn:prop-a}`, lines 490–504) and fixed-point fiber identity
  (lines 818–821): `newtonStep`, `fixedPointsOn_newtonStep_eq`, `IsPropAWitnessBase`,
  `HasStrongPropAWitness` through `HasWeakLinAWitness`, `HasStrongPropAAt` through `HasWeakLinAAt`,
  and local-extension predicates `HasStrongPropAAtExt` through `HasWeakLinAAtExt`.
- Continuity of Property $\mathsf{A}$ maps (lines 570–578):
  `HasPropAWitness.continuousOn_of_isInducing`, `HasPropAWitness.continuousAt_of_isInducing`,
  `HasStrongPropAWitness.continuousOn_of_isInducing`,
  `HasStrongPropAWitness.continuousAt_of_isInducing`, `HasStrongLinAWitness.surjective`,
  `HasStrongLinAWitness.continuousOn`, `HasStrongLinAWitness.continuousAt`,
  `HasStrongLinAAt.continuousAt`, `exists_counterexample_hasLinAWitness_not_continuousAt`.
- Weak-weak continuity and quasi-nonexpansiveness (`\label{subsec:wt}`, `\label{subsubsec:fp-qn}`,
  lines 752, 805–810): `IsWeakWeakContinuousOn`, `IsPaperQuasiNonexpansiveOn`.

## Statement adjustments

- **Newton map normalization ($A(0) = 0$)**: Definition 1.1 (`\label{defn:prop-a}`) requires only
  that $A_{a, C_a}$ be continuous and injective, yet Section 3 asserts
  $f^{-1}(y) \cap C_a = \mathrm{Fix}(\tilde{f}_{a, y, A_{a, C_a}}) \cap C_a$. Without $A(0) = 0$,
  `newtonStep f A y` has fixed points where $f(x) - y \in A^{-1}(0)$ rather than $f(x) = y$
  (`exists_counterexample_newtonStep_fixedPoints_without_map_zero`). Including `A 0 = 0` in
  `IsPropAWitnessBase` (automatic for linear maps) restores `fixedPointsOn_newtonStep_eq`.
- **Automatic continuity under Property $\mathsf{A}$ (lines 570–578)**: Section 1.1 asserts that
  Property $\mathsf{A}$ and strong Property $\mathsf{A}$ automatically imply continuity of $f$
  from continuity of $\tilde{f}_{a, y, A_{a, C_a}}$ together with continuity and injectivity of
  $A_{a, C_a}$. Continuity of $x \mapsto A(f(x) - f(a))$ implies continuity of $f$ when $A$ is a
  topological embedding (`HasPropAWitness.continuousOn_of_isInducing`), and for strong linear
  Property $\mathsf{A}$ between Banach spaces contractivity forces $A$ to be surjective
  (`HasStrongLinAWitness.surjective`) and hence a linear homeomorphism by the open mapping
  theorem (`HasStrongLinAWitness.continuousOn`, `HasStrongLinAAt.continuousAt`). For nonexpansive
  linear Property $\mathsf{A}$ on Banach spaces, however, an injective bounded operator $A$ need
  not have closed range: on $\ell^\infty(\mathbb{N}, \mathbb{R})$,
  `exists_counterexample_hasLinAWitness_not_continuousAt` exhibits a map satisfying
  `HasLinAWitness`, `HasLinAAt`, and `HasPropAAt` at $0$ that is discontinuous at $0$.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology

namespace Papers.arxiv_2604_10002

/-! ### Perturbed Newton-type map and fixed-point locus -/

section NewtonStep

/-- The perturbed Newton-type map $\tilde{f}_{y, A}(x) = x - A(f(x) - y)$ associated with a map
$f : E \to F$, an auxiliary map $A : F \to E$, and a target value $y \in F$. -/
def newtonStep {E F : Type*} [Sub E] [Sub F] (f : E → F) (A : F → E) (y : F) (x : E) : E :=
  x - A (f x - y)

/-- Definitional equality for `newtonStep`. -/
theorem newtonStep_def {E F : Type*} [Sub E] [Sub F] (f : E → F) (A : F → E) (y : F) :
    newtonStep f A y = fun x ↦ x - A (f x - y) := rfl

/-- Pointwise evaluation formula for `newtonStep`. -/
@[simp, grind =]
theorem newtonStep_apply {E F : Type*} [Sub E] [Sub F] (f : E → F) (A : F → E) (y : F) (x : E) :
    newtonStep f A y x = x - A (f x - y) := rfl

/-- When $A$ is injective and satisfies $A(0) = 0$, $x$ is a fixed point of
`newtonStep f A y` if and only if $f(x) = y$. -/
theorem isFixedPt_newtonStep_iff {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    {f : E → F} {A : F → E} (hAinj : Injective A) (hA0 : A 0 = 0) {y : F} {x : E} :
    IsFixedPt (newtonStep f A y) x ↔ f x = y := by
  rw [IsFixedPt, newtonStep_apply, sub_eq_self]
  constructor
  · intro hAx
    exact sub_eq_zero.mp (hAinj (hAx.trans hA0.symm))
  · intro hfx
    rw [hfx, sub_self, hA0]

/-- When $A$ is injective and satisfies $A(0) = 0$, the fixed-point set of `newtonStep f A y` in
$C$ coincides with $f^{-1}(\{y\}) \cap C$. -/
theorem fixedPointsOn_newtonStep_eq {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    {C : Set E} {f : E → F} {A : F → E} (hAinj : Injective A) (hA0 : A 0 = 0) (y : F) :
    fixedPointsOn C (newtonStep f A y) = f ⁻¹' {y} ∩ C := by
  ext x
  rw [mem_fixedPointsOn_iff, mem_inter_iff, mem_preimage, mem_singleton_iff,
    isFixedPt_newtonStep_iff hAinj hA0, and_comm]

/-- Variant of `fixedPointsOn_newtonStep_eq` ordered as $C \cap f^{-1}(\{y\})$. -/
theorem fixedPointsOn_newtonStep_eq' {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    {C : Set E} {f : E → F} {A : F → E} (hAinj : Injective A) (hA0 : A 0 = 0) (y : F) :
    fixedPointsOn C (newtonStep f A y) = C ∩ f ⁻¹' {y} := by
  rw [fixedPointsOn_newtonStep_eq hAinj hA0 y, inter_comm]

/-- Counterexample showing that $A(0) = 0$ is necessary for the fixed-point identity
$\mathrm{Fix}(\tilde{f}_{y, A}) \cap C = f^{-1}(y) \cap C$: on $\mathbb{R}$ with $f = \mathrm{id}$,
$C = [-1, 1]$, $s = 1 / 4$, and $A(z) = z / 2 + 1 / 4$, $A$ is continuous and injective and
$\tilde{f}_{y, A}$ is a $(1 / 2)$-contractive self-map of $C$ for all $y \in B_{1 / 4}(0)$, yet
$f^{-1}(\{0\}) \cap C = \{0\}$ whereas $\mathrm{Fix}(\tilde{f}_{0, A}) \cap C = \{-1 / 2\}$. -/
theorem exists_counterexample_newtonStep_fixedPoints_without_map_zero :
    ∃ (C : Set ℝ) (f : ℝ → ℝ) (A : ℝ → ℝ) (s : ℝ),
      0 < s ∧ IsClosed C ∧ IsBounded C ∧ Convex ℝ C ∧ (0 : ℝ) ∈ interior C ∧
        Continuous A ∧ Injective A ∧
        (∀ y ∈ ball (f 0) s, MapsTo (newtonStep f A y) C C ∧
          LipschitzOnWith (1 / 2 : NNReal) (newtonStep f A y) C) ∧
        f ⁻¹' {0} ∩ C = ({0} : Set ℝ) ∧
        fixedPointsOn C (newtonStep f A 0) = ({-1 / 2} : Set ℝ) ∧
        fixedPointsOn C (newtonStep f A 0) ≠ f ⁻¹' {0} ∩ C := by
  let C : Set ℝ := Icc (-1 : ℝ) 1
  let A : ℝ → ℝ := fun z ↦ z / 2 + 1 / 4
  have hfix : fixedPointsOn C (newtonStep id A 0) = ({-1 / 2} : Set ℝ) := by
    ext x
    rw [mem_fixedPointsOn_iff, IsFixedPt, newtonStep_apply]
    simp only [id_eq, sub_zero, mem_singleton_iff, C, mem_Icc, A]
    constructor
    · rintro ⟨_, hx⟩
      linarith
    · rintro rfl
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hpre : id ⁻¹' {0} ∩ C = ({0} : Set ℝ) := by
    ext x
    simp [C]
  refine ⟨C, id, A, 1 / 4, by norm_num, isClosed_Icc, isBounded_Icc (-1) 1, convex_Icc (-1) 1,
    ?_, ?_, ?_, ?_, hpre, hfix, ?_⟩
  · rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  · fun_prop
  · intro x₁ x₂ h
    dsimp [A] at h
    linarith
  · intro y hy
    rw [mem_ball_iff_norm, id_eq, sub_zero, Real.norm_eq_abs] at hy
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hval : newtonStep id A y x = x / 2 + y / 2 - 1 / 4 := by
        dsimp [newtonStep, A]
        ring
      have hx1 : -1 ≤ x := hx.1
      have hx2 : x ≤ 1 := hx.2
      have hy1 : -1 / 4 < y := by linarith [abs_lt.mp hy]
      have hy2 : y < 1 / 4 := by linarith [abs_lt.mp hy]
      rw [hval]
      exact ⟨by linarith, by linarith⟩
    · refine lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ _ x₂ _ ↦ ?_
      have hdiff : newtonStep id A y x₁ - newtonStep id A y x₂ = (x₁ - x₂) / 2 := by
        dsimp [newtonStep, A]
        ring
      rw [dist_eq_norm, dist_eq_norm, hdiff, Real.norm_eq_abs, Real.norm_eq_abs,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, abs_div, abs_two]
      linarith
  · intro h
    have h0 : (-1 / 2 : ℝ) ∈ fixedPointsOn C (newtonStep id A 0) := by
      rw [hfix]
      rfl
    have hmem : (-1 / 2 : ℝ) ∈ ({0} : Set ℝ) := hpre ▸ (h ▸ h0)
    norm_num at hmem

end NewtonStep

/-! ### Weak-weak continuity and quasi-nonexpansive self-maps -/

section WeakWeakAndQNE

/-- A map $f : E \to F$ between real seminormed spaces is weak-weak continuous on $U \subseteq E$
if it is continuous on $U$ when both $E$ and $F$ are equipped with their weak topologies
$\mathrm{WeakSpace}\,\mathbb{R}\,E$ and $\mathrm{WeakSpace}\,\mathbb{R}\,F$. -/
def IsWeakWeakContinuousOn {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) : Prop :=
  ContinuousOn (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w)))
    (toWeakSpace ℝ E '' U)

/-- Definitional equality for `IsWeakWeakContinuousOn`. -/
theorem isWeakWeakContinuousOn_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) :
    IsWeakWeakContinuousOn U f =
      ContinuousOn (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w)))
        (toWeakSpace ℝ E '' U) := rfl

/-- Unfolding equivalence for `IsWeakWeakContinuousOn`. -/
@[simp, grind =]
theorem isWeakWeakContinuousOn_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} :
    IsWeakWeakContinuousOn U f ↔
      ContinuousOn (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w)))
        (toWeakSpace ℝ E '' U) := Iff.rfl

/-- Weak-weak continuity on a set is inherited by subsets. -/
theorem IsWeakWeakContinuousOn.mono {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E} {f : E → F}
    (hf : IsWeakWeakContinuousOn U f) (hVU : V ⊆ U) : IsWeakWeakContinuousOn V f :=
  (isWeakWeakContinuousOn_iff.mp hf).mono (image_mono hVU)

/-- Composition of weak-weak continuous maps is weak-weak continuous. -/
theorem IsWeakWeakContinuousOn.comp {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set F} {f : E → F} {g : F → G}
    (hg : IsWeakWeakContinuousOn V g) (hf : IsWeakWeakContinuousOn U f) (hUV : MapsTo f U V) :
    IsWeakWeakContinuousOn U (g ∘ f) := by
  have hmaps : MapsTo (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w)))
      (toWeakSpace ℝ E '' U) (toWeakSpace ℝ F '' V) := by
    rintro _ ⟨x, hxU, rfl⟩
    exact ⟨f x, hUV hxU, by simp⟩
  have hcomp := (isWeakWeakContinuousOn_iff.mp hg).comp (isWeakWeakContinuousOn_iff.mp hf) hmaps
  refine isWeakWeakContinuousOn_iff.mpr ?_
  convert hcomp using 1
  ext w
  simp

/-- Translation on the right preserves weak-weak continuity. -/
theorem IsWeakWeakContinuousOn.sub_const {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (hf : IsWeakWeakContinuousOn U f) (y : F) :
    IsWeakWeakContinuousOn U (fun x ↦ f x - y) := by
  rw [isWeakWeakContinuousOn_iff]
  have hsub : (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w) - y)) =
      fun w ↦ toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w)) - toWeakSpace ℝ F y := by
    ext w
    rw [map_sub]
  rw [hsub]
  exact (isWeakWeakContinuousOn_iff.mp hf).sub continuousOn_const

/-- Negation preserves weak-weak continuity. -/
theorem IsWeakWeakContinuousOn.neg {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (hf : IsWeakWeakContinuousOn U f) : IsWeakWeakContinuousOn U (fun x ↦ -f x) := by
  rw [isWeakWeakContinuousOn_iff]
  have hneg : (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ F (-f ((toWeakSpace ℝ E).symm w))) =
      fun w ↦ -toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w)) := by
    ext w
    rw [map_neg]
  rw [hneg]
  exact (isWeakWeakContinuousOn_iff.mp hf).neg

/-- Addition of weak-weak continuous maps is weak-weak continuous. -/
theorem IsWeakWeakContinuousOn.add {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F}
    (hf : IsWeakWeakContinuousOn U f) (hg : IsWeakWeakContinuousOn U g) :
    IsWeakWeakContinuousOn U (fun x ↦ f x + g x) := by
  rw [isWeakWeakContinuousOn_iff]
  have hadd : (fun w : WeakSpace ℝ E ↦
      toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w) + g ((toWeakSpace ℝ E).symm w))) =
      fun w ↦ toWeakSpace ℝ F (f ((toWeakSpace ℝ E).symm w)) +
        toWeakSpace ℝ F (g ((toWeakSpace ℝ E).symm w)) := by
    ext w
    rw [map_add]
  rw [hadd]
  exact (isWeakWeakContinuousOn_iff.mp hf).add (isWeakWeakContinuousOn_iff.mp hg)

/-- Subtraction of weak-weak continuous maps is weak-weak continuous. -/
theorem IsWeakWeakContinuousOn.sub {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F}
    (hf : IsWeakWeakContinuousOn U f) (hg : IsWeakWeakContinuousOn U g) :
    IsWeakWeakContinuousOn U (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The identity map is weak-weak continuous on any subset. -/
theorem isWeakWeakContinuousOn_id {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) : IsWeakWeakContinuousOn U (fun x : E ↦ x) := by
  rw [isWeakWeakContinuousOn_iff]
  have hid : (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w)) = id := by
    ext w
    simp
  rw [hid]
  exact continuousOn_id

/-- Every continuous linear map $L : E \to_L F$ is weak-weak continuous on any subset $U \subseteq
E$. -/
theorem ContinuousLinearMap.isWeakWeakContinuousOn {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (U : Set E) :
    IsWeakWeakContinuousOn U L := by
  rw [isWeakWeakContinuousOn_iff]
  have hcont :
      Continuous (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ F (L ((toWeakSpace ℝ E).symm w))) :=
    (WeakSpace.map L).continuous
  exact hcont.continuousOn

/-- The perturbed Newton step `newtonStep f A y` is weak-weak continuous on $U$ whenever $f$ is
weak-weak continuous on $U$ and $A$ is weak-weak continuous on the ambient space. -/
theorem IsWeakWeakContinuousOn.newtonStep {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {A : F → E}
    (hf : IsWeakWeakContinuousOn U f) (hA : IsWeakWeakContinuousOn univ A) (y : F) :
    IsWeakWeakContinuousOn U (newtonStep f A y) := by
  refine (isWeakWeakContinuousOn_id U).sub ?_
  have hcomp : IsWeakWeakContinuousOn U (A ∘ fun x ↦ f x - y) :=
    hA.comp (hf.sub_const y) (mapsTo_univ _ _)
  simpa only [Function.comp_def] using hcomp

/-- A self-map $T : E \to E$ is quasi-nonexpansive on $C \subseteq E$ in the sense of the source
paper if `fixedPointsOn C T` is nonempty and $T$ does not increase distances to any fixed point in
$C$. -/
def IsPaperQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E] (C : Set E) (T : E → E) :
    Prop :=
  (fixedPointsOn C T).Nonempty ∧ IsQuasiNonexpansiveOn C T

/-- Definitional equality for `IsPaperQuasiNonexpansiveOn`. -/
theorem isPaperQuasiNonexpansiveOn_def {E : Type*} [NormedAddCommGroup E] (C : Set E)
    (T : E → E) :
    IsPaperQuasiNonexpansiveOn C T =
      ((fixedPointsOn C T).Nonempty ∧ IsQuasiNonexpansiveOn C T) := rfl

/-- Unfolding equivalence for `IsPaperQuasiNonexpansiveOn`. -/
@[simp, grind =]
theorem isPaperQuasiNonexpansiveOn_iff {E : Type*} [NormedAddCommGroup E] {C : Set E}
    {T : E → E} :
    IsPaperQuasiNonexpansiveOn C T ↔
      (fixedPointsOn C T).Nonempty ∧ IsQuasiNonexpansiveOn C T := Iff.rfl

/-- Equivalence between `IsPaperQuasiNonexpansiveOn` and `IsQuasiNonexpansiveOn`. -/
theorem isPaperQuasiNonexpansiveOn_iff_isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {T : E → E} :
    IsPaperQuasiNonexpansiveOn C T ↔ IsQuasiNonexpansiveOn C T :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(isQuasiNonexpansiveOn_iff.mp h).1, h⟩⟩

end WeakWeakAndQNE

/-! ### Property A witnesses, pointwise predicates, and local extensions -/

section PropAWitnesses

/-- Base witness data for Property $\mathsf{A}$ at an interior point $a \in U$: $s > 0$,
$C \subseteq U$ is a bounded, closed, convex neighborhood of $a$, and $A : F \to E$ is continuous,
injective, and normalized by $A(0) = 0$. -/
def IsPropAWitnessBase {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (a : E) (s : ℝ) (C : Set E) (A : F → E) : Prop :=
  0 < s ∧ C ⊆ U ∧ IsClosed C ∧ IsBounded C ∧ Convex ℝ C ∧ a ∈ interior C ∧
    Continuous A ∧ Injective A ∧ A 0 = 0

/-- Definitional equality for `IsPropAWitnessBase`. -/
theorem isPropAWitnessBase_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    IsPropAWitnessBase U a s C A =
      (0 < s ∧ C ⊆ U ∧ IsClosed C ∧ IsBounded C ∧ Convex ℝ C ∧ a ∈ interior C ∧
        Continuous A ∧ Injective A ∧ A 0 = 0) := rfl

/-- Unfolding equivalence for `IsPropAWitnessBase`. -/
@[simp, grind =]
theorem isPropAWitnessBase_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {a : E} {s : ℝ} {C : Set E} {A : F → E} :
    IsPropAWitnessBase U a s C A ↔
      0 < s ∧ C ⊆ U ∧ IsClosed C ∧ IsBounded C ∧ Convex ℝ C ∧ a ∈ interior C ∧
        Continuous A ∧ Injective A ∧ A 0 = 0 := Iff.rfl

/-- The reference point $a$ belongs to any witness neighborhood $C$ satisfying
`IsPropAWitnessBase`. -/
theorem IsPropAWitnessBase.mem_C {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {a : E} {s : ℝ} {C : Set E} {A : F → E}
    (h : IsPropAWitnessBase U a s C A) : a ∈ C :=
  interior_subset h.2.2.2.2.2.1

/-- Any witness neighborhood $C$ satisfying `IsPropAWitnessBase` is nonempty. -/
theorem IsPropAWitnessBase.nonempty_C {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {a : E} {s : ℝ} {C : Set E} {A : F → E}
    (h : IsPropAWitnessBase U a s C A) : C.Nonempty :=
  ⟨a, h.mem_C⟩

/-- Strong Property $\mathsf{A}$ witness $(s, C, A)$ at $a \in U$: for every $y \in B_s(f(a))$,
`newtonStep f A y` maps $C$ into $C$ and is a $K$-contraction on $C$ with $K < 1$. -/
def HasStrongPropAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    Prop :=
  IsPropAWitnessBase U a s C A ∧
    ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
      ∃ K : NNReal, K < 1 ∧ LipschitzOnWith K (newtonStep f A y) C

/-- Property $\mathsf{A}$ witness $(s, C, A)$ at $a \in U$: for every $y \in B_s(f(a))$,
`newtonStep f A y` is a nonexpansive self-map of $C$. -/
def HasPropAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    Prop :=
  IsPropAWitnessBase U a s C A ∧
    ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧ IsNonexpansiveOn C (newtonStep f A y)

/-- Quasi-nonexpansive Property $\mathsf{A}$ witness $(s, C, A)$ at $a \in U$: for every
$y \in B_s(f(a))$, `newtonStep f A y` is a quasi-nonexpansive self-map of $C$ with at least one
fixed point in $C$. -/
def HasQNEPropAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    Prop :=
  IsPropAWitnessBase U a s C A ∧
    ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
      IsPaperQuasiNonexpansiveOn C (newtonStep f A y)

/-- Weak Property $\mathsf{A}$ witness $(s, C, A)$ at $a \in U$: for every $y \in B_s(f(a))$,
`newtonStep f A y` maps $C$ into $C$ and either has no fixed points in $C$ or is quasi-nonexpansive
on $C$. -/
def HasWeakPropAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    Prop :=
  IsPropAWitnessBase U a s C A ∧
    ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
      (fixedPointsOn C (newtonStep f A y) = ∅ ∨
        IsPaperQuasiNonexpansiveOn C (newtonStep f A y))

/-- Weakly-continuous Property $\mathsf{A}$ witness $(s, C, A)$ at $a \in U$: `HasPropAWitness`
together with global weak-weak continuity of $A$. -/
def HasWeaklyContPropAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F → E) : Prop :=
  HasPropAWitness U f a s C A ∧ IsWeakWeakContinuousOn univ A

/-- Linear strong Property $\mathsf{A}$ witness with $A : F \to_L E$ injective. -/
def HasStrongLinAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) : Prop :=
  HasStrongPropAWitness U f a s C A

/-- Linear Property $\mathsf{A}$ witness with $A : F \to_L E$ injective. -/
def HasLinAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) : Prop :=
  HasPropAWitness U f a s C A

/-- Linear quasi-nonexpansive Property $\mathsf{A}$ witness with $A : F \to_L E$ injective. -/
def HasQNELinAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) : Prop :=
  HasQNEPropAWitness U f a s C A

/-- Linear weak Property $\mathsf{A}$ witness with $A : F \to_L E$ injective. -/
def HasWeakLinAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) : Prop :=
  HasWeakPropAWitness U f a s C A

/-- Definitional equality for `HasStrongPropAWitness`. -/
theorem hasStrongPropAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    HasStrongPropAWitness U f a s C A =
      (IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          ∃ K : NNReal, K < 1 ∧ LipschitzOnWith K (newtonStep f A y) C) := rfl

/-- Unfolding equivalence for `HasStrongPropAWitness`. -/
@[simp, grind =]
theorem hasStrongPropAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F → E} :
    HasStrongPropAWitness U f a s C A ↔
      IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          ∃ K : NNReal, K < 1 ∧ LipschitzOnWith K (newtonStep f A y) C := Iff.rfl

/-- Definitional equality for `HasPropAWitness`. -/
theorem hasPropAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    HasPropAWitness U f a s C A =
      (IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          IsNonexpansiveOn C (newtonStep f A y)) := rfl

/-- Unfolding equivalence for `HasPropAWitness`. -/
@[simp, grind =]
theorem hasPropAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F → E} :
    HasPropAWitness U f a s C A ↔
      IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          IsNonexpansiveOn C (newtonStep f A y) := Iff.rfl

/-- Definitional equality for `HasQNEPropAWitness`. -/
theorem hasQNEPropAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    HasQNEPropAWitness U f a s C A =
      (IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          IsPaperQuasiNonexpansiveOn C (newtonStep f A y)) := rfl

/-- Unfolding equivalence for `HasQNEPropAWitness`. -/
@[simp, grind =]
theorem hasQNEPropAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F → E} :
    HasQNEPropAWitness U f a s C A ↔
      IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          IsPaperQuasiNonexpansiveOn C (newtonStep f A y) := Iff.rfl

/-- Definitional equality for `HasWeakPropAWitness`. -/
theorem hasWeakPropAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E) (A : F → E) :
    HasWeakPropAWitness U f a s C A =
      (IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          (fixedPointsOn C (newtonStep f A y) = ∅ ∨
            IsPaperQuasiNonexpansiveOn C (newtonStep f A y))) := rfl

/-- Unfolding equivalence for `HasWeakPropAWitness`. -/
@[simp, grind =]
theorem hasWeakPropAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F → E} :
    HasWeakPropAWitness U f a s C A ↔
      IsPropAWitnessBase U a s C A ∧
        ∀ y ∈ ball (f a) s, MapsTo (newtonStep f A y) C C ∧
          (fixedPointsOn C (newtonStep f A y) = ∅ ∨
            IsPaperQuasiNonexpansiveOn C (newtonStep f A y)) := Iff.rfl

/-- Definitional equality for `HasWeaklyContPropAWitness`. -/
theorem hasWeaklyContPropAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F → E) :
    HasWeaklyContPropAWitness U f a s C A =
      (HasPropAWitness U f a s C A ∧ IsWeakWeakContinuousOn univ A) := rfl

/-- Unfolding equivalence for `HasWeaklyContPropAWitness`. -/
@[simp, grind =]
theorem hasWeaklyContPropAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} :
    HasWeaklyContPropAWitness U f a s C A ↔
      HasPropAWitness U f a s C A ∧ IsWeakWeakContinuousOn univ A := Iff.rfl

/-- Definitional equality for `HasStrongLinAWitness`. -/
theorem hasStrongLinAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) :
    HasStrongLinAWitness U f a s C A = HasStrongPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasStrongLinAWitness`. -/
@[simp, grind =]
theorem hasStrongLinAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F →L[ℝ] E} :
    HasStrongLinAWitness U f a s C A ↔ HasStrongPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasLinAWitness`. -/
theorem hasLinAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) :
    HasLinAWitness U f a s C A = HasPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasLinAWitness`. -/
@[simp, grind =]
theorem hasLinAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F →L[ℝ] E} :
    HasLinAWitness U f a s C A ↔ HasPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasQNELinAWitness`. -/
theorem hasQNELinAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) :
    HasQNELinAWitness U f a s C A = HasQNEPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasQNELinAWitness`. -/
@[simp, grind =]
theorem hasQNELinAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F →L[ℝ] E} :
    HasQNELinAWitness U f a s C A ↔ HasQNEPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasWeakLinAWitness`. -/
theorem hasWeakLinAWitness_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) (s : ℝ) (C : Set E)
    (A : F →L[ℝ] E) :
    HasWeakLinAWitness U f a s C A = HasWeakPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasWeakLinAWitness`. -/
@[simp, grind =]
theorem hasWeakLinAWitness_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F →L[ℝ] E} :
    HasWeakLinAWitness U f a s C A ↔ HasWeakPropAWitness U f a s C A := Iff.rfl

/-- Every strong Property $\mathsf{A}$ witness yields a Property $\mathsf{A}$ witness. -/
theorem HasStrongPropAWitness.hasPropAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F → E}
    (h : HasStrongPropAWitness U f a s C A) : HasPropAWitness U f a s C A := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  rcases h.2 y hy with ⟨hmaps, K, hKlt, hLip⟩
  refine ⟨hmaps, isNonexpansiveOn_iff.mpr fun x hx z hz ↦ ?_⟩
  have hle : dist (newtonStep f A y x) (newtonStep f A y z) ≤ (K : ℝ) * dist x z :=
    hLip.dist_le_mul x hx z hz
  rw [dist_eq_norm, dist_eq_norm] at hle
  have hK1 : (K : ℝ) ≤ 1 := (NNReal.coe_lt_one.mpr hKlt).le
  exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hK1)

/-- Every linear Property $\mathsf{A}$ witness yields a weakly-continuous Property $\mathsf{A}$
witness. -/
theorem HasLinAWitness.hasWeaklyContPropAWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    {s : ℝ} {C : Set E} {A : F →L[ℝ] E} (h : HasLinAWitness U f a s C A) :
    HasWeaklyContPropAWitness U f a s C A :=
  ⟨h, ContinuousLinearMap.isWeakWeakContinuousOn A univ⟩

/-- Every weakly-continuous Property $\mathsf{A}$ witness yields a Property $\mathsf{A}$
witness. -/
theorem HasWeaklyContPropAWitness.hasPropAWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    {s : ℝ} {C : Set E} {A : F → E} (h : HasWeaklyContPropAWitness U f a s C A) :
    HasPropAWitness U f a s C A := h.1

/-- Every quasi-nonexpansive Property $\mathsf{A}$ witness yields a weak Property $\mathsf{A}$
witness. -/
theorem HasQNEPropAWitness.hasWeakPropAWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (h : HasQNEPropAWitness U f a s C A) : HasWeakPropAWitness U f a s C A :=
  ⟨h.1, fun y hy ↦ ⟨(h.2 y hy).1, Or.inr (h.2 y hy).2⟩⟩

/-- In a setting where fixed points exist for the nonexpansive self-maps of $(s, C, A)$, a Property
$\mathsf{A}$ witness yields a quasi-nonexpansive Property $\mathsf{A}$ witness. -/
theorem HasPropAWitness.hasQNEPropAWitness_of_forall_nonempty {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (h : HasPropAWitness U f a s C A)
    (hfix : ∀ y ∈ ball (f a) s, (fixedPointsOn C (newtonStep f A y)).Nonempty) :
    HasQNEPropAWitness U f a s C A :=
  ⟨h.1, fun y hy ↦ ⟨(h.2 y hy).1, ⟨hfix y hy, (h.2 y hy).2.isQuasiNonexpansiveOn (hfix y hy)⟩⟩⟩

/-- In a complete normed space, every strong Property $\mathsf{A}$ witness yields a
quasi-nonexpansive Property $\mathsf{A}$ witness via the Banach fixed-point theorem. -/
theorem HasStrongPropAWitness.hasQNEPropAWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E}
    {s : ℝ} {C : Set E} {A : F → E} (h : HasStrongPropAWitness U f a s C A) :
    HasQNEPropAWitness U f a s C A := by
  refine h.hasPropAWitness.hasQNEPropAWitness_of_forall_nonempty fun y hy ↦ ?_
  rcases h.2 y hy with ⟨hmaps, K, hKlt, hLip⟩
  have hcomplete : IsComplete C := h.1.2.2.1.isComplete
  have hcontr : ContractingWith K (hmaps.restrict (newtonStep f A y) C C) := by
    refine ⟨hKlt, fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_⟩
    exact hLip hx₁ hx₂
  obtain ⟨p, hpC, hpfix, -, -⟩ :=
    hcontr.exists_fixedPoint' hcomplete hmaps h.1.mem_C (edist_ne_top _ _)
  exact ⟨p, mem_fixedPointsOn_iff.mpr ⟨hpC, hpfix⟩⟩

/-- Every strong linear Property $\mathsf{A}$ witness yields a linear Property $\mathsf{A}$
witness. -/
theorem HasStrongLinAWitness.hasLinAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F →L[ℝ] E} (h : HasStrongLinAWitness U f a s C A) : HasLinAWitness U f a s C A :=
  h.hasPropAWitness

/-- Every strong linear Property $\mathsf{A}$ witness yields a strong Property $\mathsf{A}$
witness. -/
theorem HasStrongLinAWitness.hasStrongPropAWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    {s : ℝ} {C : Set E} {A : F →L[ℝ] E} (h : HasStrongLinAWitness U f a s C A) :
    HasStrongPropAWitness U f a s C A := h

/-- Every linear Property $\mathsf{A}$ witness yields a Property $\mathsf{A}$ witness. -/
theorem HasLinAWitness.hasPropAWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F →L[ℝ] E} (h : HasLinAWitness U f a s C A) : HasPropAWitness U f a s C A := h

/-- Every linear quasi-nonexpansive Property $\mathsf{A}$ witness yields a linear weak
Property $\mathsf{A}$ witness. -/
theorem HasQNELinAWitness.hasWeakLinAWitness {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    {s : ℝ} {C : Set E} {A : F →L[ℝ] E} (h : HasQNELinAWitness U f a s C A) :
    HasWeakLinAWitness U f a s C A :=
  h.hasWeakPropAWitness

/-- Pointwise strong Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasStrongPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C A, HasStrongPropAWitness U f a s C A

/-- Definitional equality for `HasStrongPropAAt`. -/
theorem hasStrongPropAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) :
    HasStrongPropAAt U f a = ∃ s C A, HasStrongPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasStrongPropAAt`. -/
@[simp, grind =]
theorem hasStrongPropAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} :
    HasStrongPropAAt U f a ↔ ∃ s C A, HasStrongPropAWitness U f a s C A := Iff.rfl

/-- Pointwise Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C A, HasPropAWitness U f a s C A

/-- Definitional equality for `HasPropAAt`. -/
theorem hasPropAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) :
    HasPropAAt U f a = ∃ s C A, HasPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasPropAAt`. -/
@[simp, grind =]
theorem hasPropAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} :
    HasPropAAt U f a ↔ ∃ s C A, HasPropAWitness U f a s C A := Iff.rfl

/-- Pointwise weakly-continuous Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasWeaklyContPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C A, HasWeaklyContPropAWitness U f a s C A

/-- Definitional equality for `HasWeaklyContPropAAt`. -/
theorem hasWeaklyContPropAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) :
    HasWeaklyContPropAAt U f a = ∃ s C A, HasWeaklyContPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasWeaklyContPropAAt`. -/
@[simp, grind =]
theorem hasWeaklyContPropAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} :
    HasWeaklyContPropAAt U f a ↔ ∃ s C A, HasWeaklyContPropAWitness U f a s C A := Iff.rfl

/-- Pointwise quasi-nonexpansive Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasQNEPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C A, HasQNEPropAWitness U f a s C A

/-- Definitional equality for `HasQNEPropAAt`. -/
theorem hasQNEPropAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) :
    HasQNEPropAAt U f a = ∃ s C A, HasQNEPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasQNEPropAAt`. -/
@[simp, grind =]
theorem hasQNEPropAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} :
    HasQNEPropAAt U f a ↔ ∃ s C A, HasQNEPropAWitness U f a s C A := Iff.rfl

/-- Pointwise weak Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasWeakPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C A, HasWeakPropAWitness U f a s C A

/-- Definitional equality for `HasWeakPropAAt`. -/
theorem hasWeakPropAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U : Set E) (f : E → F) (a : E) :
    HasWeakPropAAt U f a = ∃ s C A, HasWeakPropAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasWeakPropAAt`. -/
@[simp, grind =]
theorem hasWeakPropAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} :
    HasWeakPropAAt U f a ↔ ∃ s C A, HasWeakPropAWitness U f a s C A := Iff.rfl

/-- Pointwise strong linear Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasStrongLinAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C, ∃ A : F →L[ℝ] E, HasStrongLinAWitness U f a s C A

/-- Definitional equality for `HasStrongLinAAt`. -/
theorem hasStrongLinAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) :
    HasStrongLinAAt U f a = ∃ s C, ∃ A : F →L[ℝ] E, HasStrongLinAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasStrongLinAAt`. -/
@[simp, grind =]
theorem hasStrongLinAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} :
    HasStrongLinAAt U f a ↔ ∃ s C, ∃ A : F →L[ℝ] E, HasStrongLinAWitness U f a s C A := Iff.rfl

/-- Pointwise linear Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasLinAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C, ∃ A : F →L[ℝ] E, HasLinAWitness U f a s C A

/-- Definitional equality for `HasLinAAt`. -/
theorem hasLinAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) :
    HasLinAAt U f a = ∃ s C, ∃ A : F →L[ℝ] E, HasLinAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasLinAAt`. -/
@[simp, grind =]
theorem hasLinAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} :
    HasLinAAt U f a ↔ ∃ s C, ∃ A : F →L[ℝ] E, HasLinAWitness U f a s C A := Iff.rfl

/-- Pointwise linear quasi-nonexpansive Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasQNELinAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C, ∃ A : F →L[ℝ] E, HasQNELinAWitness U f a s C A

/-- Definitional equality for `HasQNELinAAt`. -/
theorem hasQNELinAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) :
    HasQNELinAAt U f a = ∃ s C, ∃ A : F →L[ℝ] E, HasQNELinAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasQNELinAAt`. -/
@[simp, grind =]
theorem hasQNELinAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} :
    HasQNELinAAt U f a ↔ ∃ s C, ∃ A : F →L[ℝ] E, HasQNELinAWitness U f a s C A := Iff.rfl

/-- Pointwise linear weak Property $\mathsf{A}$ at an interior point $a \in U$. -/
def HasWeakLinAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) : Prop :=
  ∃ s C, ∃ A : F →L[ℝ] E, HasWeakLinAWitness U f a s C A

/-- Definitional equality for `HasWeakLinAAt`. -/
theorem hasWeakLinAAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (f : E → F) (a : E) :
    HasWeakLinAAt U f a = ∃ s C, ∃ A : F →L[ℝ] E, HasWeakLinAWitness U f a s C A := rfl

/-- Unfolding equivalence for `HasWeakLinAAt`. -/
@[simp, grind =]
theorem hasWeakLinAAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E} :
    HasWeakLinAAt U f a ↔ ∃ s C, ∃ A : F →L[ℝ] E, HasWeakLinAWitness U f a s C A := Iff.rfl

/-- Strong linear Property $\mathsf{A}$ at $a$ implies strong Property $\mathsf{A}$ at $a$. -/
theorem HasStrongLinAAt.hasStrongPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    (h : HasStrongLinAAt U f a) : HasStrongPropAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasStrongPropAWitness⟩

/-- Strong Property $\mathsf{A}$ at $a$ implies Property $\mathsf{A}$ at $a$. -/
theorem HasStrongPropAAt.hasPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} (h : HasStrongPropAAt U f a) :
    HasPropAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasPropAWitness⟩

/-- Linear Property $\mathsf{A}$ at $a$ implies weakly-continuous Property $\mathsf{A}$ at $a$. -/
theorem HasLinAAt.hasWeaklyContPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    (h : HasLinAAt U f a) : HasWeaklyContPropAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasWeaklyContPropAWitness⟩

/-- Weakly-continuous Property $\mathsf{A}$ at $a$ implies Property $\mathsf{A}$ at $a$. -/
theorem HasWeaklyContPropAAt.hasPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    (h : HasWeaklyContPropAAt U f a) : HasPropAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasPropAWitness⟩

/-- Strong Property $\mathsf{A}$ at $a$ in a complete space implies quasi-nonexpansive Property
$\mathsf{A}$ at $a$. -/
theorem HasStrongPropAAt.hasQNEPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E}
    (h : HasStrongPropAAt U f a) : HasQNEPropAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasQNEPropAWitness⟩

/-- Quasi-nonexpansive Property $\mathsf{A}$ at $a$ implies weak Property $\mathsf{A}$ at $a$. -/
theorem HasQNEPropAAt.hasWeakPropAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} (h : HasQNEPropAAt U f a) :
    HasWeakPropAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasWeakPropAWitness⟩

/-- Strong linear Property $\mathsf{A}$ at $a$ implies linear Property $\mathsf{A}$ at $a$. -/
theorem HasStrongLinAAt.hasLinAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    (h : HasStrongLinAAt U f a) : HasLinAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasLinAWitness⟩

/-- Linear quasi-nonexpansive Property $\mathsf{A}$ at $a$ implies linear weak Property $\mathsf{A}$
at $a$. -/
theorem HasQNELinAAt.hasWeakLinAAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    (h : HasQNELinAAt U f a) : HasWeakLinAAt U f a :=
  let ⟨s, C, A, hW⟩ := h
  ⟨s, C, A, hW.hasWeakLinAWitness⟩

/-- General-domain local-extension strong Property $\mathsf{A}$ at $a \in S$. -/
def HasStrongPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasStrongPropAAt U g a

/-- General-domain local-extension Property $\mathsf{A}$ at $a \in S$. -/
def HasPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasPropAAt U g a

/-- General-domain local-extension weakly-continuous Property $\mathsf{A}$ at $a \in S$. -/
def HasWeaklyContPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasWeaklyContPropAAt U g a

/-- General-domain local-extension quasi-nonexpansive Property $\mathsf{A}$ at $a \in S$. -/
def HasQNEPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasQNEPropAAt U g a

/-- General-domain local-extension weak Property $\mathsf{A}$ at $a \in S$. -/
def HasWeakPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasWeakPropAAt U g a

/-- General-domain local-extension strong linear Property $\mathsf{A}$ at $a \in S$. -/
def HasStrongLinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasStrongLinAAt U g a

/-- General-domain local-extension linear Property $\mathsf{A}$ at $a \in S$. -/
def HasLinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasLinAAt U g a

/-- General-domain local-extension linear quasi-nonexpansive Property $\mathsf{A}$ at $a \in S$. -/
def HasQNELinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasQNELinAAt U g a

/-- General-domain local-extension linear weak Property $\mathsf{A}$ at $a \in S$. -/
def HasWeakLinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) (a : E) : Prop :=
  ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧ HasWeakLinAAt U g a

/-- On a domain $S$ containing $a$, interior strong Property $\mathsf{A}$ implies the
local-extension predicate `HasStrongPropAAtExt`. -/
theorem HasStrongPropAAt.hasStrongPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : HasStrongPropAAt S f a) : HasStrongPropAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

private lemma isPropABaseWitness_of_ext_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {S U : Set E} {f g : E → F} {a : E}
    (hSU : EqOn f g (S ∩ U)) {s : ℝ} {C : Set E} {A : F → E} (hCS : C ⊆ S)
    (hB : IsPropAWitnessBase U a s C A) :
    IsPropAWitnessBase S a s C A ∧ EqOn f g C ∧ f a = g a := by
  have heq : EqOn f g C := hSU.mono (subset_inter hCS hB.2.1)
  exact ⟨⟨hB.1, hCS, hB.2.2⟩, heq, heq hB.mem_C⟩

private lemma fixedPointsOn_newtonStep_eq_of_eqOn {E F : Type*} [AddGroup E] [AddGroup F]
    {C : Set E} {f g : E → F} (heq : EqOn f g C) (A : F → E) (y : F) :
    fixedPointsOn C (newtonStep f A y) = fixedPointsOn C (newtonStep g A y) := by
  ext x
  simp only [mem_fixedPointsOn_iff, IsFixedPt, newtonStep_apply]
  exact and_congr_right fun hx ↦ by rw [heq hx]

/-- On an open domain $S$ containing $a$, `HasStrongPropAAtExt` holds whenever `HasStrongPropAAt`
holds, and conversely any local-extension witness whose neighborhood $C$ lies inside $S$
restricts to a witness on $S$. -/
theorem hasStrongPropAAt_of_ext_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S U : Set E} {f g : E → F} {a : E} (hSU : EqOn f g (S ∩ U))
    {s : ℝ} {C : Set E} {A : F → E} (hCS : C ⊆ S)
    (hW : HasStrongPropAWitness U g a s C A) : HasStrongPropAWitness S f a s C A := by
  obtain ⟨hBS, heq, hfa⟩ := isPropABaseWitness_of_ext_subset hSU hCS hW.1
  refine ⟨hBS, fun y hy ↦ ?_⟩
  rcases hW.2 y (hfa ▸ hy) with ⟨hmaps, K, hKlt, hLip⟩
  refine ⟨fun x hx ↦ ?_, K, hKlt, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · simpa [newtonStep_apply, heq hx] using hmaps hx
  · simpa [newtonStep_apply, heq hx₁, heq hx₂] using hLip hx₁ hx₂

/-- Restriction of a `HasPropAWitness` local extension when the witness set lies in $S$. -/
theorem hasPropAAt_of_ext_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S U : Set E} {f g : E → F} {a : E} (hSU : EqOn f g (S ∩ U))
    {s : ℝ} {C : Set E} {A : F → E} (hCS : C ⊆ S) (hW : HasPropAWitness U g a s C A) :
    HasPropAWitness S f a s C A := by
  obtain ⟨hBS, heq, hfa⟩ := isPropABaseWitness_of_ext_subset hSU hCS hW.1
  refine ⟨hBS, fun y hy ↦ ?_⟩
  rcases hW.2 y (hfa ▸ hy) with ⟨hmaps, hNE⟩
  refine ⟨fun x hx ↦ ?_, isNonexpansiveOn_iff.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · simpa [newtonStep_apply, heq hx] using hmaps hx
  · simpa [newtonStep_apply, heq hx₁, heq hx₂] using (isNonexpansiveOn_iff.mp hNE) hx₁ hx₂

/-- Restriction of a `HasQNEPropAWitness` local extension when the witness set lies in $S$. -/
theorem hasQNEPropAAt_of_ext_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S U : Set E} {f g : E → F} {a : E} (hSU : EqOn f g (S ∩ U))
    {s : ℝ} {C : Set E} {A : F → E} (hCS : C ⊆ S) (hW : HasQNEPropAWitness U g a s C A) :
    HasQNEPropAWitness S f a s C A := by
  obtain ⟨hBS, heq, hfa⟩ := isPropABaseWitness_of_ext_subset hSU hCS hW.1
  refine ⟨hBS, fun y hy ↦ ?_⟩
  rcases hW.2 y (hfa ▸ hy) with ⟨hmaps, hQNE⟩
  have hfix := fixedPointsOn_newtonStep_eq_of_eqOn heq A y
  refine ⟨fun x hx ↦ ?_, hfix ▸ hQNE.1, isQuasiNonexpansiveOn_iff.mpr ⟨hfix ▸ hQNE.1, ?_⟩⟩
  · simpa [newtonStep_apply, heq hx] using hmaps hx
  · intro x hx p hp
    rw [hfix] at hp
    simpa [newtonStep_apply, heq hx] using (isQuasiNonexpansiveOn_iff.mp hQNE.2).2 hx hp

/-- Restriction of a `HasWeakPropAWitness` local extension when the witness set lies in $S$. -/
theorem hasWeakPropAAt_of_ext_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S U : Set E} {f g : E → F} {a : E} (hSU : EqOn f g (S ∩ U))
    {s : ℝ} {C : Set E} {A : F → E} (hCS : C ⊆ S) (hW : HasWeakPropAWitness U g a s C A) :
    HasWeakPropAWitness S f a s C A := by
  obtain ⟨hBS, heq, hfa⟩ := isPropABaseWitness_of_ext_subset hSU hCS hW.1
  refine ⟨hBS, fun y hy ↦ ?_⟩
  rcases hW.2 y (hfa ▸ hy) with ⟨hmaps, hdisj⟩
  have hfix := fixedPointsOn_newtonStep_eq_of_eqOn heq A y
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simpa [newtonStep_apply, heq hx] using hmaps hx
  · rcases hdisj with hemp | hQNE
    · exact Or.inl (hfix.trans hemp)
    · refine Or.inr ⟨hfix ▸ hQNE.1, isQuasiNonexpansiveOn_iff.mpr ⟨hfix ▸ hQNE.1, ?_⟩⟩
      intro x hx p hp
      rw [hfix] at hp
      simpa [newtonStep_apply, heq hx] using (isQuasiNonexpansiveOn_iff.mp hQNE.2).2 hx hp

private lemma exists_closedBall_sub_inter {E : Type*} [NormedAddCommGroup E] {S U : Set E}
    (hS : IsOpen S) (hU : IsOpen U) {a : E} (ha : a ∈ S ∩ U) :
    ∃ r > 0, closedBall a r ⊆ S ∩ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hS.inter hU) a ha
  exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball⟩

/-- On an open domain $S$ containing $a$, interior `HasPropAAt S f a` implies
`HasPropAAtExt S f a`. -/
theorem HasPropAAt.hasPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : HasPropAAt S f a) : HasPropAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open domain $S$ containing $a$, interior `HasWeaklyContPropAAt S f a` implies
`HasWeaklyContPropAAtExt S f a`. -/
theorem HasWeaklyContPropAAt.hasWeaklyContPropAAtExt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S)
    {f : E → F} {a : E} (ha : a ∈ S) (h : HasWeaklyContPropAAt S f a) :
    HasWeaklyContPropAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open domain $S$ containing $a$, interior `HasQNEPropAAt S f a` implies
`HasQNEPropAAtExt S f a`. -/
theorem HasQNEPropAAt.hasQNEPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : HasQNEPropAAt S f a) : HasQNEPropAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open domain $S$ containing $a$, interior `HasWeakPropAAt S f a` implies
`HasWeakPropAAtExt S f a`. -/
theorem HasWeakPropAAt.hasWeakPropAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : HasWeakPropAAt S f a) : HasWeakPropAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open domain $S$ containing $a$, interior `HasStrongLinAAt S f a` implies
`HasStrongLinAAtExt S f a`. -/
theorem HasStrongLinAAt.hasStrongLinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E}
    (ha : a ∈ S) (h : HasStrongLinAAt S f a) : HasStrongLinAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open domain $S$ containing $a$, interior `HasLinAAt S f a` implies
`HasLinAAtExt S f a`. -/
theorem HasLinAAt.hasLinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E}
    (ha : a ∈ S) (h : HasLinAAt S f a) : HasLinAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open domain $S$ containing $a$, interior `HasQNELinAAt S f a` implies
`HasQNELinAAtExt S f a`. -/
theorem HasQNELinAAt.hasQNELinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E}
    (ha : a ∈ S) (h : HasQNELinAAt S f a) : HasQNELinAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open domain $S$ containing $a$, interior `HasWeakLinAAt S f a` implies
`HasWeakLinAAtExt S f a`. -/
theorem HasWeakLinAAt.hasWeakLinAAtExt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E}
    (ha : a ∈ S) (h : HasWeakLinAAt S f a) : HasWeakLinAAtExt S f a :=
  ⟨S, f, hS, ha, eqOn_refl f _, h⟩

/-- On an open set $S$ containing $a$, a local extension satisfying Property $\mathsf{A}$ on all
scales yields the corresponding interior predicate on $S$:
- `HasStrongPropAAt S f a` from an all-scales strong extension;
- `HasPropAAt S f a` from an all-scales nonexpansive extension;
- `HasQNEPropAAt S f a` from an all-scales quasi-nonexpansive extension;
- `HasWeakPropAAt S f a` from an all-scales weak extension. -/
theorem hasStrongPropAAt_of_ext_onAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧
      ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasStrongPropAWitness U g a s C A) :
    HasStrongPropAAt S f a := by
  rcases h with ⟨U, g, hU, haU, hfg, hall⟩
  rcases hall (S ∩ U) (hS.inter hU) ⟨ha, haU⟩ inter_subset_right with ⟨s, C, A, hCS, hW⟩
  exact ⟨s, C, A, hasStrongPropAAt_of_ext_subset hfg (hCS.trans inter_subset_left) hW⟩

/-- All-scales extension restriction for `HasPropAAt` on an open domain $S$. -/
theorem hasPropAAt_of_ext_onAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧
      ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasPropAWitness U g a s C A) :
    HasPropAAt S f a := by
  rcases h with ⟨U, g, hU, haU, hfg, hall⟩
  rcases hall (S ∩ U) (hS.inter hU) ⟨ha, haU⟩ inter_subset_right with ⟨s, C, A, hCS, hW⟩
  exact ⟨s, C, A, hasPropAAt_of_ext_subset hfg (hCS.trans inter_subset_left) hW⟩

/-- All-scales extension restriction for `HasQNEPropAAt` on an open domain $S$. -/
theorem hasQNEPropAAt_of_ext_onAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧
      ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasQNEPropAWitness U g a s C A) :
    HasQNEPropAAt S f a := by
  rcases h with ⟨U, g, hU, haU, hfg, hall⟩
  rcases hall (S ∩ U) (hS.inter hU) ⟨ha, haU⟩ inter_subset_right with ⟨s, C, A, hCS, hW⟩
  exact ⟨s, C, A, hasQNEPropAAt_of_ext_subset hfg (hCS.trans inter_subset_left) hW⟩

/-- All-scales extension restriction for `HasWeakPropAAt` on an open domain $S$. -/
theorem hasWeakPropAAt_of_ext_onAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E} (ha : a ∈ S)
    (h : ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧
      ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasWeakPropAWitness U g a s C A) :
    HasWeakPropAAt S f a := by
  rcases h with ⟨U, g, hU, haU, hfg, hall⟩
  rcases hall (S ∩ U) (hS.inter hU) ⟨ha, haU⟩ inter_subset_right with ⟨s, C, A, hCS, hW⟩
  exact ⟨s, C, A, hasWeakPropAAt_of_ext_subset hfg (hCS.trans inter_subset_left) hW⟩

/-- A local-extension witness `HasStrongLinAAtExt S f a` on an open domain $S$ whose contraction
constant $K$ is uniform in $y$ restricts directly to `HasStrongLinAAt S f a`. -/
theorem hasStrongPropAAt_of_ext_uniform {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsOpen S) {f : E → F} {a : E}
    (ha : a ∈ S)
    (h : ∃ U g, IsOpen U ∧ a ∈ U ∧ EqOn f g (S ∩ U) ∧
      ∃ s C, ∃ A : F →L[ℝ] E, IsPropAWitnessBase U a s C A ∧
        ∃ K : NNReal, K < 1 ∧ ∀ y ∈ ball (g a) s,
          MapsTo (newtonStep g A y) C C ∧ LipschitzOnWith K (newtonStep g A y) C) :
    HasStrongLinAAt S f a := by
  rcases h with ⟨U, g, hU, haU, hfg, s, C, A, hbase, K, hKlt, hstep⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_closedBall_sub_inter hS hU ⟨ha, haU⟩
  let D : Set E := C ∩ closedBall a r
  have h1K : (0 : ℝ) < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hKlt)
  let t : ℝ := if ‖A‖ = 0 then s else min s ((1 - (K : ℝ)) * r / (2 * ‖A‖))
  have ht_pos : 0 < t := by
    dsimp [t]
    split_ifs with hA0
    · exact hbase.1
    · have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
      exact lt_min hbase.1 (div_pos (mul_pos h1K hr_pos) (mul_pos zero_lt_two hA_pos))
  refine ⟨t, D, A, ⟨ht_pos, inter_subset_right.trans (hr_sub.trans inter_subset_left),
    hbase.2.2.1.inter isClosed_closedBall, isBounded_closedBall.subset inter_subset_right,
    hbase.2.2.2.2.1.inter (convex_closedBall a r), ?_, hbase.2.2.2.2.2.2⟩, fun y hy ↦ ?_⟩
  · rw [interior_inter]
    exact ⟨hbase.2.2.2.2.2.1, ball_subset_interior_closedBall (mem_ball_self hr_pos)⟩
  · have hD_sub : D ⊆ S ∩ U := inter_subset_right.trans hr_sub
    have heq : EqOn f g D := hfg.mono hD_sub
    have hfa : f a = g a := heq ⟨hbase.mem_C, mem_closedBall_self hr_pos.le⟩
    have hy_s : y ∈ ball (g a) s := by
      rw [← hfa]
      refine mem_ball.mpr ((mem_ball.mp hy).trans_le ?_)
      dsimp [t]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    rcases hstep y hy_s with ⟨hmaps, hLip⟩
    have hga_s : g a ∈ ball (g a) s := mem_ball_self hbase.1
    have hLip0 := (hstep (g a) hga_s).2
    refine ⟨fun x hx ↦ ?_, K, hKlt, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    · have hfx : newtonStep f A y x = newtonStep g A y x := by
        simp only [newtonStep_apply, heq hx]
      rw [hfx]
      refine ⟨hmaps hx.1, mem_closedBall.mpr ?_⟩
      have hT0a : newtonStep g A (g a) a = a := by
        simp [newtonStep_apply]
      have hdist1 : dist (newtonStep g A (g a) x) a ≤ (K : ℝ) * dist x a := by
        calc
          dist (newtonStep g A (g a) x) a =
              dist (newtonStep g A (g a) x) (newtonStep g A (g a) a) := by rw [hT0a]
          _ ≤ (K : ℝ) * dist x a := hLip0.dist_le_mul x hx.1 a hbase.mem_C
      have hdiff : newtonStep g A y x - newtonStep g A (g a) x = A (y - g a) := by
        simp only [newtonStep_apply, map_sub]
        abel
      have hdist2 : dist (newtonStep g A y x) (newtonStep g A (g a) x) ≤ (1 - (K : ℝ)) * r := by
        rw [dist_eq_norm, hdiff]
        have hAy : ‖A (y - g a)‖ ≤ ‖A‖ * ‖y - g a‖ := A.le_opNorm _
        by_cases hA0 : ‖A‖ = 0
        · rw [hA0, zero_mul] at hAy
          exact hAy.trans (mul_nonneg h1K.le hr_pos.le)
        · have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
          have hynorm : ‖y - g a‖ < (1 - (K : ℝ)) * r / (2 * ‖A‖) := by
            rw [← dist_eq_norm, ← hfa]
            refine (mem_ball.mp hy).trans_le ?_
            simp [t, hA0]
          calc
            ‖A (y - g a)‖ ≤ ‖A‖ * ‖y - g a‖ := hAy
            _ ≤ ‖A‖ * ((1 - (K : ℝ)) * r / (2 * ‖A‖)) :=
                mul_le_mul_of_nonneg_left hynorm.le hA_pos.le
            _ = (1 - (K : ℝ)) * r / 2 := by field_simp [hA0]
            _ ≤ (1 - (K : ℝ)) * r := half_le_self (mul_nonneg h1K.le hr_pos.le)
      calc
        dist (newtonStep g A y x) a ≤
            dist (newtonStep g A y x) (newtonStep g A (g a) x) +
              dist (newtonStep g A (g a) x) a := dist_triangle _ _ _
        _ ≤ (1 - (K : ℝ)) * r + (K : ℝ) * dist x a := add_le_add hdist2 hdist1
        _ ≤ (1 - (K : ℝ)) * r + (K : ℝ) * r := by
            gcongr
            exact mem_closedBall.mp hx.2
        _ = r := by ring
    · simpa [newtonStep_apply, heq hx₁, heq hx₂] using hLip hx₁.1 hx₂.1

end PropAWitnesses

/-! ### Continuity of Property A maps and Banach-space counterexample -/

section ContinuityAndCounterexample

/-- If `A` is a topological embedding (`Topology.IsInducing A`), any map `f` admitting a
`HasPropAWitness` on `C` is continuous on `C`. -/
theorem HasPropAWitness.continuousOn_of_isInducing {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (h : HasPropAWitness U f a s C A) (hA : Topology.IsInducing A) :
    ContinuousOn f C := by
  have hg : ContinuousOn (newtonStep f A (f a)) C :=
    (h.2 (f a) (mem_ball_self h.1.1)).2.continuousOn
  have hAf_eq : (A ∘ fun x ↦ f x - f a) = fun x ↦ x - newtonStep f A (f a) x :=
    funext fun x ↦ by simp [newtonStep_apply]
  have hsub : ContinuousOn (fun x ↦ f x - f a) C :=
    hA.continuousOn_iff.mpr (hAf_eq ▸ continuousOn_id.sub hg)
  have hf_eq : f = fun x ↦ (f x - f a) + f a := funext fun x ↦ (sub_add_cancel (f x) (f a)).symm
  exact hf_eq ▸ hsub.add continuousOn_const

/-- If `A` is a topological embedding (`Topology.IsInducing A`), any map `f` admitting a
`HasPropAWitness` at `a` is continuous at `a`. -/
theorem HasPropAWitness.continuousAt_of_isInducing {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (h : HasPropAWitness U f a s C A) (hA : Topology.IsInducing A) :
    ContinuousAt f a :=
  (h.continuousOn_of_isInducing hA).continuousAt (mem_interior_iff_mem_nhds.mp h.1.2.2.2.2.2.1)

/-- If `A` is a topological embedding (`Topology.IsInducing A`), any map `f` admitting a
`HasStrongPropAWitness` on `C` is continuous on `C`. -/
theorem HasStrongPropAWitness.continuousOn_of_isInducing {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (h : HasStrongPropAWitness U f a s C A) (hA : Topology.IsInducing A) :
    ContinuousOn f C :=
  h.hasPropAWitness.continuousOn_of_isInducing hA

/-- If `A` is a topological embedding (`Topology.IsInducing A`), any map `f` admitting a
`HasStrongPropAWitness` at `a` is continuous at `a`. -/
theorem HasStrongPropAWitness.continuousAt_of_isInducing {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (h : HasStrongPropAWitness U f a s C A) (hA : Topology.IsInducing A) :
    ContinuousAt f a :=
  h.hasPropAWitness.continuousAt_of_isInducing hA

/-- When the domain `E` is complete, the continuous linear auxiliary map `A : F →L[ℝ] E` of any
`HasStrongLinAWitness` is automatically surjective. -/
theorem HasStrongLinAWitness.surjective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {a : E}
    {s : ℝ} {C : Set E} {A : F →L[ℝ] E} (h : HasStrongLinAWitness U f a s C A) :
    Function.Surjective A := by
  obtain ⟨R, hR, hRC⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.1.2.2.2.2.2.1)
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrC : closedBall a r ⊆ C := (closedBall_subset_ball (half_lt_self hR)).trans hRC
  obtain ⟨K, hKlt, hLip⟩ := (h.2 (f a) (mem_ball_self h.1.1)).2
  have h1K : 0 < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hKlt)
  let g : E → E := newtonStep f A (f a)
  have hga : g a = a := by simp [g, newtonStep_apply]
  have hball : ∀ v ∈ closedBall (0 : E) ((1 - (K : ℝ)) * r), ∃ z : F, A z = v := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    let Φ : E → E := fun x ↦ v + g x
    have hmaps : MapsTo Φ (closedBall a r) (closedBall a r) := fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm, show Φ x - a = v + (g x - a) by dsimp [Φ]; abel]
      have hgx : dist (g x) a ≤ (K : ℝ) * dist x a :=
        (congr_arg (dist (g x)) hga.symm).trans_le (hLip.dist_le_mul x (hrC hx) a h.1.mem_C)
      have hx_r : dist x a ≤ r := mem_closedBall.mp hx
      calc
        ‖v + (g x - a)‖ ≤ ‖v‖ + dist (g x) a := by rw [dist_eq_norm]; exact norm_add_le _ _
        _ ≤ (1 - (K : ℝ)) * r + (K : ℝ) * r :=
            add_le_add hv (hgx.trans (mul_le_mul_of_nonneg_left hx_r (NNReal.coe_nonneg K)))
        _ = r := by ring
    have hcontr : ContractingWith K (hmaps.restrict Φ (closedBall a r) (closedBall a r)) :=
      ⟨hKlt, fun p q ↦ by
        change edist (v + g p.1) (v + g q.1) ≤ K * edist p.1 q.1
        rw [edist_dist, dist_add_left, ← edist_dist]
        exact hLip (hrC p.2) (hrC q.2)⟩
    obtain ⟨x, -, hfix, -, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
      (mem_closedBall_self hr.le) (edist_ne_top a (Φ a))
    have hvx : v + (x - A (f x - f a)) = x := hfix
    exact ⟨f x - f a, (sub_sub_cancel x (A (f x - f a))).symm.trans (eq_sub_of_add_eq hvx).symm⟩
  intro w
  let δ : ℝ := (1 - (K : ℝ)) * r
  have hδ : 0 < δ := mul_pos h1K hr
  let M : ℝ := max 1 (‖w‖ / δ)
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  have hwM : M⁻¹ • w ∈ closedBall (0 : E) δ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hM,
      inv_mul_le_iff₀ hM]
    exact (div_le_iff₀ hδ).mp (le_max_right 1 (‖w‖ / δ))
  obtain ⟨z, hz⟩ := hball (M⁻¹ • w) hwM
  exact ⟨M • z, by rw [map_smul, hz, smul_inv_smul₀ hM.ne']⟩

/-- Between Banach spaces, any map `f` admitting a `HasStrongLinAWitness` on `C` is automatically
continuous on `C`. -/
theorem HasStrongLinAWitness.continuousOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {U : Set E}
    {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F →L[ℝ] E}
    (h : HasStrongLinAWitness U f a s C A) : ContinuousOn f C :=
  let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr h.1.2.2.2.2.2.2.2.1) (LinearMap.range_eq_top.mpr h.surjective)
  h.hasStrongPropAWitness.continuousOn_of_isInducing e.toHomeomorph.isInducing

/-- Between Banach spaces, any map `f` admitting a `HasStrongLinAWitness` at `a` is automatically
continuous at `a`. -/
theorem HasStrongLinAWitness.continuousAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {U : Set E}
    {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F →L[ℝ] E}
    (h : HasStrongLinAWitness U f a s C A) : ContinuousAt f a :=
  h.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp h.1.2.2.2.2.2.1)

/-- Between Banach spaces, any map `f` satisfying `HasStrongLinAAt` at `a` is automatically
continuous at `a`. -/
theorem HasStrongLinAAt.continuousAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {U : Set E}
    {f : E → F} {a : E} (h : HasStrongLinAAt U f a) : ContinuousAt f a :=
  let ⟨_, _, _, hW⟩ := h
  hW.continuousAt

private def lInftyClip (u : ℝ) : ℝ := max (-1) (min 1 u)

private lemma lInftyClip_diff_bounds {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    0 ≤ lInftyClip u₂ - lInftyClip u₁ ∧ lInftyClip u₂ - lInftyClip u₁ ≤ u₂ - u₁ := by
  dsimp only [lInftyClip]
  refine ⟨sub_nonneg.mpr (max_le_max_left (-1) (min_le_min_left 1 hu)),
    sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left (-1) (min 1 u₁)]) ?_)⟩
  rcases le_total 1 u₁ with h1 | h1
  · rw [min_eq_left h1]
    linarith [min_le_left 1 u₂, le_max_right (-1) (1 : ℝ)]
  · rw [min_eq_right h1]
    linarith [min_le_right 1 u₂, le_max_right (-1) u₁]

private noncomputable def lInftyCoordStep (n : ℕ) (t : ℝ) : ℝ :=
  t - (1 / (4 * ((n : ℝ) + 1))) * lInftyClip (((n : ℝ) + 1) * t)

private lemma lInftyCoordStep_diff_bounds (n : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    0 ≤ lInftyCoordStep n t₂ - lInftyCoordStep n t₁ ∧
      lInftyCoordStep n t₂ - lInftyCoordStep n t₁ ≤ t₂ - t₁ := by
  set c : ℝ := (n : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  have hw_pos : 0 < 1 / (4 * c) := by positivity
  obtain ⟨hlo, hhi⟩ := lInftyClip_diff_bounds (mul_le_mul_of_nonneg_left ht hc_pos.le)
  have hmul_hi : (1 / (4 * c)) * (lInftyClip (c * t₂) - lInftyClip (c * t₁)) ≤ t₂ - t₁ :=
    calc
      (1 / (4 * c)) * (lInftyClip (c * t₂) - lInftyClip (c * t₁)) ≤
          (1 / (4 * c)) * (c * t₂ - c * t₁) := mul_le_mul_of_nonneg_left hhi hw_pos.le
      _ = (t₂ - t₁) / 4 := by field_simp [hc_pos.ne']
      _ ≤ t₂ - t₁ := by linarith
  have hdiff : lInftyCoordStep n t₂ - lInftyCoordStep n t₁ =
      (t₂ - t₁) - (1 / (4 * c)) * (lInftyClip (c * t₂) - lInftyClip (c * t₁)) := by
    dsimp [lInftyCoordStep, c]; ring
  exact hdiff ▸ ⟨sub_nonneg.mpr hmul_hi, sub_le_self _ (mul_nonneg hw_pos.le hlo)⟩

private lemma abs_lInftyCoordStep_sub_le (n : ℕ) (t₁ t₂ : ℝ) :
    |lInftyCoordStep n t₁ - lInftyCoordStep n t₂| ≤ |t₁ - t₂| := by
  rcases le_total t₁ t₂ with ht | ht
  · obtain ⟨h0, h1⟩ := lInftyCoordStep_diff_bounds n ht
    rwa [← abs_neg, neg_sub, abs_of_nonneg h0, ← abs_neg (t₁ - t₂), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr ht)]
  · obtain ⟨h0, h1⟩ := lInftyCoordStep_diff_bounds n ht
    rwa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr ht)]

private lemma abs_lInftyCoordStep_le (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |lInftyCoordStep n t| ≤ 1 - 1 / (4 * ((n : ℝ) + 1)) := by
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have hc1 : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hmono1 : lInftyCoordStep n (-1) ≤ lInftyCoordStep n t :=
    sub_nonneg.mp (lInftyCoordStep_diff_bounds n ht1).1
  have hmono2 : lInftyCoordStep n t ≤ lInftyCoordStep n 1 :=
    sub_nonneg.mp (lInftyCoordStep_diff_bounds n ht2).1
  have hpos : lInftyCoordStep n 1 = 1 - 1 / (4 * ((n : ℝ) + 1)) := by
    rw [lInftyCoordStep, lInftyClip, mul_one, min_eq_left hc1, max_eq_right (by norm_num), mul_one]
  have hneg : lInftyCoordStep n (-1) = -(1 - 1 / (4 * ((n : ℝ) + 1))) := by
    have hle : ((n : ℝ) + 1) * (-1) ≤ -1 := by linarith
    rw [lInftyCoordStep, lInftyClip, min_eq_right (hle.trans (by norm_num)), max_eq_left hle]
    ring
  exact abs_le.mpr ⟨hneg ▸ hmono1, hmono2.trans_eq hpos⟩

private noncomputable def lInftyWeightSeq : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ 1 / (4 * ((n : ℝ) + 1)), memℓp_infty ⟨1 / 4, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

private noncomputable def lInftyClipMap (x : lp (fun _ : ℕ ↦ ℝ) ⊤) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ max (-1) (min 1 (((n : ℝ) + 1) * (x : ℕ → ℝ) n)), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩⟩⟩

/-- Counterexample showing that nonexpansive linear Property $\mathsf{A}$ (`HasLinAWitness`,
`HasLinAAt`, `HasPropAAt`) between Banach spaces does not imply continuity: on
$\ell^\infty(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) ⊤`), the diagonal multiplier
$(Az)_n = (4(n + 1))^{-1} z_n$ and coordinatewise clipped map
$(fx)_n = \max(-1, \min(1, (n + 1) x_n))$ satisfy `HasLinAWitness univ f 0 1 (closedBall 0 1) A`
while `f` is discontinuous at `0`. -/
theorem exists_counterexample_hasLinAWitness_not_continuousAt :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤)
      (f : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤),
      HasLinAWitness univ f 0 1 (closedBall 0 1) A ∧
        HasLinAAt univ f 0 ∧ HasPropAAt univ f 0 ∧ ¬ ContinuousAt f 0 := by
  let A : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ContinuousLinearMap.mul ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) lInftyWeightSeq
  let f : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤ := lInftyClipMap
  have hf0 : f 0 = 0 := by
    ext n; change max (-1 : ℝ) (min 1 (((n : ℝ) + 1) * 0)) = 0; simp
  have hAinj : Injective A := fun z₁ z₂ hz ↦ by
    ext n
    have hn : (1 / (4 * ((n : ℝ) + 1))) * z₁ n = (1 / (4 * ((n : ℝ) + 1))) * z₂ n :=
      congr_arg (fun w : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ w n) hz
    exact mul_left_cancel₀ (by positivity) hn
  have hbase : IsPropAWitnessBase univ 0 1 (closedBall 0 1) A :=
    ⟨zero_lt_one, subset_univ _, isClosed_closedBall, isBounded_closedBall, convex_closedBall 0 1,
      ball_subset_interior_closedBall (mem_ball_self zero_lt_one), A.continuous, hAinj, map_zero A⟩
  have hLinW : HasLinAWitness univ f 0 1 (closedBall 0 1) A := by
    refine ⟨hbase, fun y hy ↦ ⟨fun x hx ↦ ?_, isNonexpansiveOn_iff.mpr fun x₁ _ x₂ _ ↦ ?_⟩⟩
    · rw [hf0, mem_ball_zero_iff] at hy
      rw [mem_closedBall_zero_iff] at hx ⊢
      refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
      set w : ℝ := 1 / (4 * ((n : ℝ) + 1))
      have hxn : |x n| ≤ 1 :=
        Real.norm_eq_abs (x n) ▸ (lp.norm_apply_le_norm ENNReal.top_ne_zero x n).trans hx
      have hyn : |y n| ≤ 1 :=
        Real.norm_eq_abs (y n) ▸ (lp.norm_apply_le_norm ENNReal.top_ne_zero y n).trans hy.le
      have hstep_n : (newtonStep f A y x) n = lInftyCoordStep n (x n) + w * y n := by
        change x n - w * (lInftyClip (((n : ℝ) + 1) * x n) - y n) = _
        dsimp [lInftyCoordStep, w]; ring
      have hw0 : 0 ≤ w := by positivity
      rw [Real.norm_eq_abs, hstep_n]
      calc
        |lInftyCoordStep n (x n) + w * y n| ≤ |lInftyCoordStep n (x n)| + w * |y n| := by
          simpa only [abs_mul, abs_of_nonneg hw0] using
            abs_add_le (lInftyCoordStep n (x n)) (w * y n)
        _ ≤ (1 - w) + w * 1 :=
          add_le_add (abs_lInftyCoordStep_le n hxn) (mul_le_mul_of_nonneg_left hyn hw0)
        _ = 1 := by ring
    · refine lp.norm_le_of_forall_le (norm_nonneg (x₁ - x₂)) fun n ↦ ?_
      set w : ℝ := 1 / (4 * ((n : ℝ) + 1))
      have hdiff_n : (newtonStep f A y x₁ - newtonStep f A y x₂) n =
          lInftyCoordStep n (x₁ n) - lInftyCoordStep n (x₂ n) := by
        change (x₁ n - w * (lInftyClip (((n : ℝ) + 1) * x₁ n) - y n)) -
            (x₂ n - w * (lInftyClip (((n : ℝ) + 1) * x₂ n) - y n)) = _
        dsimp [lInftyCoordStep, w]; ring
      rw [Real.norm_eq_abs, hdiff_n]
      exact (abs_lInftyCoordStep_sub_le n (x₁ n) (x₂ n)).trans
        (Real.norm_eq_abs ((x₁ - x₂) n) ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero (x₁ - x₂) n)
  refine ⟨A, f, hLinW, ⟨1, closedBall 0 1, A, hLinW⟩,
    ⟨1, closedBall 0 1, A, hLinW.hasPropAWitness⟩, fun hcont ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let cN : ℝ := 1 / ((N : ℝ) + 1)
  let x : lp (fun _ : ℕ ↦ ℝ) ⊤ := cN • (1 : lp (fun _ : ℕ ↦ ℝ) ⊤)
  have hx_norm : dist x 0 < δ := by
    rwa [dist_zero_right, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hfx_lt : ‖f x‖ < 1 / 2 := by simpa [hf0, dist_zero_right] using hball hx_norm
  have hfxN : (f x) N = 1 := by
    change max (-1 : ℝ) (min 1 (((N : ℝ) + 1) * (cN * 1))) = 1
    rw [mul_one, mul_one_div_cancel (by positivity)]; norm_num
  linarith [show (1 : ℝ) ≤ ‖f x‖ by
    simpa [hfxN] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f x) N]

end ContinuityAndCounterexample

end Papers.arxiv_2604_10002
