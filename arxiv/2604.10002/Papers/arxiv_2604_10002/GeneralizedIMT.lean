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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.IsLocalHomeomorph
public import Papers.arxiv_2604_10002.BanachPrelims
public import Papers.arxiv_2604_10002.PropertyAScales

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Generalized Inverse Mapping Theorem in Infinite Dimensions

This module formalizes under standard Lean axioms the local diffeomorphism predicate, the four
key lemmas on local surjectivity, discrete fibers, local injectivity, and inverse
differentiability, all four cases of the generalized inverse mapping theorem, the two Hilbert-space
counterexamples for Lemma 3.1, and an infinite-dimensional non-$C^1$ local-diffeomorphism witness
on $\ell^2(\mathbb{N}, \mathbb{R})$ for `arXiv:2604.10002v1`.

## Main declarations

- **Local diffeomorphisms on open domains**: `IsLocalDiffeomorphOn`, `isLocalDiffeomorphOn_def`,
  `isLocalDiffeomorphOn_iff`, `IsLocalDiffeomorphOn.isLocalHomeomorphOn`,
  `IsLocalDiffeomorphOn.isOpen_image`, `IsLocalDiffeomorphOn.isOpenMap_restrict`.
- **Local surjectivity, openness, and Hilbert-space counterexamples**:
  `HasStrongPropAWitness.ball_subset_image_and_unique`,
  `localSurjective_and_isOpen_of_hasStrongPropAOnAllScales`,
  `HasWeaklyContPropAWitness.ball_subset_image`,
  `localSurjective_and_isOpen_of_hasWeaklyContPropAOnAllScales`,
  `localSurjective_and_isOpen_of_hasLinAOnAllScales`,
  `HasPropAWitness.ball_subset_image_of_hasFixedPointProperty`,
  `localSurjective_and_isOpen_of_hasPropAOnAllScales`,
  `HasQNEPropAWitness.ball_subset_image`,
  `localSurjective_and_isOpen_of_hasQNEPropAOnAllScales`,
  `HasWeakPropAOnAllScales.hasQNEPropAOnAllScales_of_finiteDimensional`,
  `localSurjective_and_isOpen_of_hasWeakPropAOnAllScales_of_finiteDimensional`,
  `exists_not_weakContinuous_newtonStep_of_normContinuous_A`,
  `exists_fixedPointsOn_empty_of_weakPropADichotomy_on_hilbert`.
- **Discrete fibers, local injectivity, and local inverse differentiability**:
  `isDiscrete_preimage_of_hasFDerivAt_equiv`, `exists_open_injOn_of_isDiscrete_isPreconnected`,
  `exists_open_injOn_of_isDiscrete_convex`, `hasFDerivAt_localInverse_of_eqOn`,
  `isLocalHomeomorphOn_of_isOpen_image_and_locallyInjective`,
  `isLocalDiffeomorphOn_of_isLocalHomeomorphOn`.
- **Generalized inverse mapping theorem (all four cases and local extensions)**:
  `isLocalDiffeomorphOn_of_hasStrongPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasStrongLinAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasWeaklyContPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasLinAOnAllScales`, `isLocalDiffeomorphOn_of_hasPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasQNEPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasWeakPropAOnAllScales`,
  `isLocalDiffeomorphOn_generalizedIMT`,
  `locallyInjective_and_isEmbedding_of_localDiffeomorph_extensions`.
- **Infinite-dimensional non-$C^1$ Hilbert-space witness**:
  `oscScalar`, `nonC1PerturbMap`, `hasFDerivAt_equiv_nonC1PerturbMap_on_unitBall`,
  `not_contDiffAt_one_nonC1PerturbMap_zero`, `isWeakWeakContinuousOn_nonC1PerturbMap`,
  `hasStrongLinAOnAllScales_nonC1PerturbMap_unitBall`,
  `isLocalDiffeomorphOn_nonC1PerturbMap_unitBall`.

## Source correspondence

Anchored to `BanachEDIMTarxivApril2026.tex` (`arXiv:2604.10002v1`):
- Differentiable local extensions on general domains (Section 1.2 Convention, line 634; Section 3
  opening remark, line 817): `locallyInjective_and_isEmbedding_of_localDiffeomorph_extensions`.
- Theorem 1 (`\label{thrm:main-1}`, lines 638–646) and Proof of Theorem 1 (lines 879–886):
  `isLocalDiffeomorphOn_of_hasStrongPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasWeaklyContPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasLinAOnAllScales`, `isLocalDiffeomorphOn_of_hasPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasQNEPropAOnAllScales`,
  `isLocalDiffeomorphOn_of_hasWeakPropAOnAllScales`,
  `isLocalDiffeomorphOn_generalizedIMT`.
- Key Lemma 1 (`\label{lemma:key-1}`, lines 826–832):
  `localSurjective_and_isOpen_of_hasStrongPropAOnAllScales`,
  `localSurjective_and_isOpen_of_hasWeaklyContPropAOnAllScales`,
  `localSurjective_and_isOpen_of_hasPropAOnAllScales`,
  `localSurjective_and_isOpen_of_hasQNEPropAOnAllScales`.
- Key Lemma 2 (`\label{lemma:2.5}`, lines 841–851): `isDiscrete_preimage_of_hasFDerivAt_equiv`.
- Key Lemma 3 (`\label{lemma:key-3}`, lines 852–861):
  `exists_open_injOn_of_isDiscrete_isPreconnected`, `exists_open_injOn_of_isDiscrete_convex`.
- Key Lemma 4 (`\label{lemma:key-4}`, lines 863–876):
  `hasFDerivAt_localInverse_of_eqOn`, `isLocalDiffeomorphOn_of_isLocalHomeomorphOn`.

## Statement adjustments

In `arXiv:2604.10002v1`, the proof of Lemma 3.1 (`\label{lemma:key-1}`, lines 829–831) contains two
gaps under the literal statement of Definition 1.1 (`\label{defn:prop-a}`):
1. **Hypothesis (2) and weak continuity of the Newton step**: Definition 1.1 requires only norm
   continuity of $A_{a, C_a}$, whereas Hypothesis (2) applies Schauder–Tychonoff on the weak
   topology to $\tilde{f}_{a, y}(x) = x - A_{a, C_a}(f(x) - y)$. On $\ell^2(\mathbb{N},
   \mathbb{R})$ with $f = \mathrm{id}$ and $A(z) = \frac{1}{2} z + \frac{1}{4} \|z\| e_0$, $A$ is
   norm-Lipschitz, injective, and maps $0$ to $0$, and $\tilde{f}_{0, y}$ is
   $\frac{3}{4}$-contractive on $\overline{B}_1(0)$ for $\|y\| < \frac{1}{4}$, yet
   $\tilde{f}_{0, 0}$ fails weak-weak continuity on $\overline{B}_1(0)$ along
   $e_{n+1} \rightharpoonup 0$
   (`exists_not_weakContinuous_newtonStep_of_normContinuous_A`). Requiring weak-weak continuity of
   $A$ (`HasWeaklyContPropAOnAllScales`, automatic for continuous linear $A$ via
   `HasLinAOnAllScales`) restores the Schauder–Tychonoff step.
2. **Hypothesis (4) and the weak Property $\mathsf{A}$ dichotomy**: Definition 1.1(3) allows
   $\tilde{f}_{a, y}$ either to have no fixed points in $C_a$ or to be quasi-nonexpansive, and
   `\mathsf{FPP}` applies to nonexpansive maps rather than arbitrary continuous maps in infinite
   dimensions. On $\ell^2(\mathbb{N}, \mathbb{R})$ (uniformly convex, strictly convex, and enjoying
   `\mathsf{FPP}`), Kakutani's Lipschitz shift $T(x)_0 = 1 - \|x\|$, $T(x)_{n+1} = x_n$ yields
   $f(x) = x - T(x)$ for which $\tilde{f}_{0, 0} = T$ maps $\overline{B}_1(0)$ into itself and
   satisfies the literal dichotomy with empty fixed-point set, so $0 \notin \mathrm{range}(f)$
   (`exists_fixedPointsOn_empty_of_weakPropADichotomy_on_hilbert`). Using `HasQNEPropAOnAllScales`
   (and in finite dimensions Brouwer's fixed-point theorem from literal `HasWeakPropAOnAllScales`
   via `HasWeakPropAOnAllScales.hasQNEPropAOnAllScales_of_finiteDimensional`) restores local
   surjectivity and Theorem 1(4).
3. **Connectedness in Statements (2) and (3)**: Proof lines 883–884 invoke Proposition 3.2 to
   obtain convex fibers without assuming strict convexity; replacing convexity by Bruck's
   connectedness theorem (`BanachPrelims`) together with
   `exists_open_injOn_of_isDiscrete_isPreconnected` proves Statements (2) and (3) unconditionally
   without adding `[StrictConvexSpace ℝ E]`.
-/

public section

open Bornology Filter Function Metric Set
open scoped Topology NNReal ENNReal ContDiff

namespace Papers.arxiv_2604_10002

private abbrev l2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2Basis (n : ℕ) : l2Seq :=
  lp.single 2 n (1 : ℝ)

@[simp]
private lemma l2Basis_self (n : ℕ) : l2Basis n n = 1 :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 n 1

private lemma l2Basis_ne {n m : ℕ} (h : m ≠ n) : l2Basis n m = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 n 1 h

@[simp]
private lemma norm_l2Basis (n : ℕ) : ‖l2Basis n‖ = 1 := by
  rw [l2Basis, lp.norm_single (by positivity), norm_one]

/-! ### Local diffeomorphisms on open domains -/

section LocalDiffeomorphOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map $f : E \to F$ between real normed spaces is a local diffeomorphism on $U \subseteq E$ if
$U$ is open and around every $x \in U$ there exists an open partial homeomorphism
$e : \mathrm{OpenPartialHomeomorph}\,E\,F$ with $x \in e.\mathrm{source} \subseteq U$ agreeing with
$f$ on $e.\mathrm{source}$ such that $f$ is Fréchet differentiable on $e.\mathrm{source}$ and
$e.\mathrm{symm}$ is Fréchet differentiable on $e.\mathrm{target}$. -/
def IsLocalDiffeomorphOn (U : Set E) (f : E → F) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, ∃ e : OpenPartialHomeomorph E F,
    x ∈ e.source ∧ e.source ⊆ U ∧ EqOn f e e.source ∧
      (∀ z ∈ e.source, DifferentiableAt ℝ f z) ∧
      ∀ y ∈ e.target, DifferentiableAt ℝ e.symm y

/-- Definitional equality for `IsLocalDiffeomorphOn`. -/
theorem isLocalDiffeomorphOn_def (U : Set E) (f : E → F) :
    IsLocalDiffeomorphOn U f =
      (IsOpen U ∧ ∀ x ∈ U, ∃ e : OpenPartialHomeomorph E F,
        x ∈ e.source ∧ e.source ⊆ U ∧ EqOn f e e.source ∧
          (∀ z ∈ e.source, DifferentiableAt ℝ f z) ∧
          ∀ y ∈ e.target, DifferentiableAt ℝ e.symm y) := by rfl

/-- Unfolding equivalence for `IsLocalDiffeomorphOn`. -/
@[simp, grind =]
theorem isLocalDiffeomorphOn_iff {U : Set E} {f : E → F} :
    IsLocalDiffeomorphOn U f ↔
      IsOpen U ∧ ∀ x ∈ U, ∃ e : OpenPartialHomeomorph E F,
        x ∈ e.source ∧ e.source ⊆ U ∧ EqOn f e e.source ∧
          (∀ z ∈ e.source, DifferentiableAt ℝ f z) ∧
          ∀ y ∈ e.target, DifferentiableAt ℝ e.symm y := by rfl

/-- The domain $U$ of a local diffeomorphism `IsLocalDiffeomorphOn U f` is open. -/
theorem IsLocalDiffeomorphOn.isOpen {U : Set E} {f : E → F} (hf : IsLocalDiffeomorphOn U f) :
    IsOpen U :=
  (isLocalDiffeomorphOn_iff.mp hf).1

/-- Every local diffeomorphism on $U$ is a local homeomorphism on $U$. -/
theorem IsLocalDiffeomorphOn.isLocalHomeomorphOn {U : Set E} {f : E → F}
    (hf : IsLocalDiffeomorphOn U f) : IsLocalHomeomorphOn f U :=
  IsLocalHomeomorphOn.mk f U fun x hx ↦
    let ⟨e, hxe, _, hfe, _, _⟩ := (isLocalDiffeomorphOn_iff.mp hf).2 x hx
    ⟨e, hxe, hfe⟩

/-- A local diffeomorphism on $U$ sends every open subset $W \subseteq U$ to an open set. -/
theorem IsLocalDiffeomorphOn.isOpen_image {U : Set E} {f : E → F} (hf : IsLocalDiffeomorphOn U f)
    {W : Set E} (hWU : W ⊆ U) (hW : IsOpen W) : IsOpen (f '' W) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨x, hxW, rfl⟩
  obtain ⟨e, hxe, rfl⟩ := hf.isLocalHomeomorphOn x (hWU hxW)
  exact ⟨e '' (e.source ∩ W), image_mono inter_subset_right, e.isOpen_image_source_inter hW,
    mem_image_of_mem e ⟨hxe, hxW⟩⟩

/-- The restriction `U.domRestrict f` of a local diffeomorphism on $U$ is an open map. -/
theorem IsLocalDiffeomorphOn.isOpenMap_restrict {U : Set E} {f : E → F}
    (hf : IsLocalDiffeomorphOn U f) : IsOpenMap (U.domRestrict f) := by
  intro s hs
  have himg : U.domRestrict f '' s = f '' (Subtype.val '' s) := by ext y; simp [domRestrict]
  exact himg ▸ hf.isOpen_image (Subtype.coe_image_subset U s)
    (hf.isOpen.isOpenMap_subtype_val s hs)

end LocalDiffeomorphOn

/-! ### Local surjectivity, openness, and Hilbert-space counterexamples -/

section LocalSurjectivityAndOpenness

private lemma ball_subset_image_of_nonempty_fixedPointsOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (hBase : IsPropAWitnessBase U a s C A)
    (hfix : ∀ y ∈ ball (f a) s, (fixedPointsOn C (newtonStep f A y)).Nonempty) :
    ball (f a) s ⊆ f '' C := by
  have hA := (isPropAWitnessBase_iff.mp hBase).2.2.2.2.2.2.2
  intro y hy
  obtain ⟨x, hx⟩ := hfix y hy
  rw [fixedPointsOn_newtonStep_eq hA.1 hA.2 y] at hx
  exact ⟨x, hx.2, hx.1⟩

private lemma isOpen_image_of_forall_local_ball {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {U : Set E} {f : E → F}
    (hloc : ∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, ball (f a) s ⊆ f '' C)
    {W : Set E} (hWU : W ⊆ U) (hW : IsOpen W) : IsOpen (f '' W) := by
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨a, haW, rfl⟩
  obtain ⟨s, hs, C, hCW, hball⟩ := hloc a (hWU haW) W hW haW hWU
  exact ⟨s, hs, hball.trans (image_mono hCW)⟩

/-- For a strong Property $\mathsf{A}$ witness $(s, C, A)$ in a complete real normed space, the
target ball $B_s(f(a))$ is contained in $f(C)$ and every $y \in B_s(f(a))$ admits a unique fixed
point of `newtonStep f A y` in $C$. -/
theorem HasStrongPropAWitness.ball_subset_image_and_unique {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E}
    {s : ℝ} {C : Set E} {A : F → E} (hW : HasStrongPropAWitness U f a s C A) :
    ball (f a) s ⊆ f '' C ∧
      ∀ y ∈ ball (f a) s, ∃! x, x ∈ C ∧ IsFixedPt (newtonStep f A y) x := by
  have hQNE := hW.hasQNEPropAWitness
  have hfix : ∀ y ∈ ball (f a) s, (fixedPointsOn C (newtonStep f A y)).Nonempty := fun y hy ↦
    (isPaperQuasiNonexpansiveOn_iff.mp ((hasQNEPropAWitness_iff.mp hQNE).2 y hy).2).1
  refine ⟨ball_subset_image_of_nonempty_fixedPointsOn (hasStrongPropAWitness_iff.mp hW).1 hfix,
    fun y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hfix y hy
  rcases mem_fixedPointsOn_iff.mp hx₀ with ⟨hx₀C, hx₀fix⟩
  rcases (hasStrongPropAWitness_iff.mp hW).2 y hy with ⟨_, K, hKlt, hLip⟩
  refine ⟨x₀, ⟨hx₀C, hx₀fix⟩, fun x ⟨hxC, hxfix⟩ ↦ ?_⟩
  have hle : dist x x₀ ≤ (K : ℝ) * dist x x₀ := by
    calc
      dist x x₀ = dist (newtonStep f A y x) (newtonStep f A y x₀) := by rw [hxfix.eq, hx₀fix.eq]
      _ ≤ (K : ℝ) * dist x x₀ := hLip.dist_le_mul x hxC x₀ hx₀C
  have hK1 : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hKlt
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := x₀)])

/-- Local surjectivity, local uniqueness on witness neighborhoods, and openness of images of open
subsets for maps satisfying `HasStrongPropAOnAllScales U U f` on a complete space $E$. -/
theorem localSurjective_and_isOpen_of_hasStrongPropAOnAllScales {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {U : Set E} {f : E → F} (hf : HasStrongPropAOnAllScales U U f) :
    (∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C ∧
        ∀ y ∈ ball (f a) s, ∃! x, x ∈ C ∧ f x = y) ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  have hloc : ∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C ∧
        ∀ y ∈ ball (f a) s, ∃! x, x ∈ C ∧ f x = y := by
    intro a haU V hV haV hVU
    obtain ⟨s, C, A, hCV, hW⟩ := (hasStrongPropAOnAllScales_iff.mp hf).2 a haU V hV haV hVU
    have hB := isPropAWitnessBase_iff.mp (hasStrongPropAWitness_iff.mp hW).1
    obtain ⟨hball, huniq⟩ := hW.ball_subset_image_and_unique
    refine ⟨s, hB.1, C, hCV, hB.2.2.2.2.2.1, hball, fun y hy ↦ ?_⟩
    obtain ⟨x₀, hx₀, hux₀⟩ := huniq y hy
    have hA := hB.2.2.2.2.2.2.2
    rw [isFixedPt_newtonStep_iff hA.1 hA.2] at hx₀
    exact ⟨x₀, hx₀, fun x hx ↦ hux₀ x ⟨hx.1, (isFixedPt_newtonStep_iff hA.1 hA.2).mpr hx.2⟩⟩
  refine ⟨hloc, fun {W} hWU hW ↦ isOpen_image_of_forall_local_ball
    (fun a haU V hV haV hVU ↦ let ⟨s, hs, C, hCV, _, hball, _⟩ := hloc a haU V hV haV hVU
      ⟨s, hs, C, hCV, hball⟩) hWU hW⟩

/-- For a weakly-continuous Property $\mathsf{A}$ witness $(s, C, A)$ of a weak-weak continuous map
$f$ on a locally weakly compact space $E$, $B_s(f(a)) \subseteq f(C)$. -/
theorem HasWeaklyContPropAWitness.ball_subset_image {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hE : IsLocallyWeaklyCompact E)
    {U : Set E} {f : E → F} (hfw : IsWeakWeakContinuousOn U f) {a : E} {s : ℝ} {C : Set E}
    {A : F → E} (hW : HasWeaklyContPropAWitness U f a s C A) :
    ball (f a) s ⊆ f '' C := by
  rcases hasWeaklyContPropAWitness_iff.mp hW with ⟨hP, hAw⟩
  have hBase := (hasPropAWitness_iff.mp hP).1
  have hB := isPropAWitnessBase_iff.mp hBase
  refine ball_subset_image_of_nonempty_fixedPointsOn hBase fun y hy ↦ ?_
  have hTw : IsWeakWeakContinuousOn C (newtonStep f A y) := (hfw.mono hB.2.1).newtonStep hAw y
  exact hE.exists_fixedPoint_of_weakContinuousOn hBase.nonempty_C hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1
    ((hasPropAWitness_iff.mp hP).2 y hy).1 (isWeakWeakContinuousOn_iff.mp hTw)

/-- Local surjectivity and openness of images of open subsets for weak-weak continuous maps on a
locally weakly compact space satisfying `HasWeaklyContPropAOnAllScales U U f`. -/
theorem localSurjective_and_isOpen_of_hasWeaklyContPropAOnAllScales {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : IsLocallyWeaklyCompact E) {U : Set E} {f : E → F} (hfw : IsWeakWeakContinuousOn U f)
    (hf : HasWeaklyContPropAOnAllScales U U f) :
    (∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C) ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  have hloc : ∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C := by
    intro a haU V hV haV hVU
    obtain ⟨s, C, A, hCV, hW⟩ := (hasWeaklyContPropAOnAllScales_iff.mp hf).2 a haU V hV haV hVU
    have hB := isPropAWitnessBase_iff.mp (hasPropAWitness_iff.mp
      (hasWeaklyContPropAWitness_iff.mp hW).1).1
    exact ⟨s, hB.1, C, hCV, hB.2.2.2.2.2.1, hW.ball_subset_image hE hfw⟩
  exact ⟨hloc, fun {W} hWU hW ↦ isOpen_image_of_forall_local_ball
    (fun a haU V hV haV hVU ↦ let ⟨s, hs, C, hCV, _, hball⟩ := hloc a haU V hV haV hVU
      ⟨s, hs, C, hCV, hball⟩) hWU hW⟩

/-- Local surjectivity and openness of images of open subsets for weak-weak continuous maps on a
locally weakly compact space satisfying `HasLinAOnAllScales U U f`. -/
theorem localSurjective_and_isOpen_of_hasLinAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hE : IsLocallyWeaklyCompact E)
    {U : Set E} {f : E → F} (hfw : IsWeakWeakContinuousOn U f) (hf : HasLinAOnAllScales U U f) :
    (∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C) ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) :=
  localSurjective_and_isOpen_of_hasWeaklyContPropAOnAllScales hE hfw
    hf.hasWeaklyContPropAOnAllScales

/-- For a Property $\mathsf{A}$ witness $(s, C, A)$ on a space enjoying `HasFixedPointProperty`,
$B_s(f(a)) \subseteq f(C)$. -/
theorem HasPropAWitness.ball_subset_image_of_hasFixedPointProperty {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] (hFPP : HasFixedPointProperty E)
    {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F → E}
    (hW : HasPropAWitness U f a s C A) :
    ball (f a) s ⊆ f '' C := by
  have hBase := (hasPropAWitness_iff.mp hW).1
  have hB := isPropAWitnessBase_iff.mp hBase
  refine ball_subset_image_of_nonempty_fixedPointsOn hBase fun y hy ↦ ?_
  rcases (hasPropAWitness_iff.mp hW).2 y hy with ⟨hmaps, hne⟩
  exact (hasFixedPointProperty_iff.mp hFPP) hBase.nonempty_C hB.2.2.2.1 hB.2.2.1 hB.2.2.2.2.1
    hmaps hne

/-- Local surjectivity and openness of images of open subsets for maps satisfying
`HasPropAOnAllScales U U f` on a space enjoying `HasFixedPointProperty`. -/
theorem localSurjective_and_isOpen_of_hasPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] (hFPP : HasFixedPointProperty E) {U : Set E}
    {f : E → F} (hf : HasPropAOnAllScales U U f) :
    (∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C) ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  have hloc : ∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C := by
    intro a haU V hV haV hVU
    obtain ⟨s, C, A, hCV, hW⟩ := (hasPropAOnAllScales_iff.mp hf).2 a haU V hV haV hVU
    have hB := isPropAWitnessBase_iff.mp (hasPropAWitness_iff.mp hW).1
    exact ⟨s, hB.1, C, hCV, hB.2.2.2.2.2.1, hW.ball_subset_image_of_hasFixedPointProperty hFPP⟩
  exact ⟨hloc, fun {W} hWU hW ↦ isOpen_image_of_forall_local_ball
    (fun a haU V hV haV hVU ↦ let ⟨s, hs, C, hCV, _, hball⟩ := hloc a haU V hV haV hVU
      ⟨s, hs, C, hCV, hball⟩) hWU hW⟩

/-- For a quasi-nonexpansive Property $\mathsf{A}$ witness $(s, C, A)$, $B_s(f(a)) \subseteq
f(C)$. -/
theorem HasQNEPropAWitness.ball_subset_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U : Set E} {f : E → F} {a : E} {s : ℝ} {C : Set E} {A : F → E}
    (hW : HasQNEPropAWitness U f a s C A) :
    ball (f a) s ⊆ f '' C :=
  ball_subset_image_of_nonempty_fixedPointsOn (hasQNEPropAWitness_iff.mp hW).1 fun y hy ↦
    (isPaperQuasiNonexpansiveOn_iff.mp ((hasQNEPropAWitness_iff.mp hW).2 y hy).2).1

/-- Local surjectivity and openness of images of open subsets for maps satisfying
`HasQNEPropAOnAllScales U U f`. -/
theorem localSurjective_and_isOpen_of_hasQNEPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} {f : E → F}
    (hf : HasQNEPropAOnAllScales U U f) :
    (∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C) ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  have hloc : ∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C := by
    intro a haU V hV haV hVU
    obtain ⟨s, C, A, hCV, hW⟩ := (hasQNEPropAOnAllScales_iff.mp hf).2 a haU V hV haV hVU
    have hB := isPropAWitnessBase_iff.mp (hasQNEPropAWitness_iff.mp hW).1
    exact ⟨s, hB.1, C, hCV, hB.2.2.2.2.2.1, hW.ball_subset_image⟩
  exact ⟨hloc, fun {W} hWU hW ↦ isOpen_image_of_forall_local_ball
    (fun a haU V hV haV hVU ↦ let ⟨s, hs, C, hCV, _, hball⟩ := hloc a haU V hV haV hVU
      ⟨s, hs, C, hCV, hball⟩) hWU hW⟩

/-- In a finite-dimensional real normed space $E$, Brouwer's fixed-point theorem upgrades every
literal weak Property $\mathsf{A}$ witness of a map continuous on $U$ to a quasi-nonexpansive
Property $\mathsf{A}$ witness. -/
theorem HasWeakPropAWitness.hasQNEPropAWitness_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    {U : Set E} {f : E → F} (hf_cont : ContinuousOn f U) {a : E} {s : ℝ} {C : Set E} {A : F → E}
    (hW : HasWeakPropAWitness U f a s C A) :
    HasQNEPropAWitness U f a s C A := by
  rcases hasWeakPropAWitness_iff.mp hW with ⟨hBase, hdich⟩
  have hB := isPropAWitnessBase_iff.mp hBase
  refine hasQNEPropAWitness_iff.mpr ⟨hBase, fun y hy ↦ ?_⟩
  rcases hdich y hy with ⟨hmaps, hemp | hqne⟩
  · have hCcpt : IsCompact C := Metric.isCompact_of_isClosed_isBounded hB.2.2.1 hB.2.2.2.1
    have hTcont : ContinuousOn (newtonStep f A y) C :=
      continuousOn_id.sub (hB.2.2.2.2.2.2.1.comp_continuousOn
        ((hf_cont.mono hB.2.1).sub continuousOn_const))
    obtain ⟨x, hxC, hxfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn hCcpt
      hB.2.2.2.2.1 hBase.nonempty_C hTcont hmaps
    have hxmem : x ∈ fixedPointsOn C (newtonStep f A y) := mem_fixedPointsOn_iff.mpr ⟨hxC, hxfix⟩
    rw [hemp] at hxmem
    exact False.elim (notMem_empty x hxmem)
  · exact ⟨hmaps, hqne⟩

/-- In a finite-dimensional real normed space $E$, literal `HasWeakPropAOnAllScales U R f` for a map
continuous on $U$ implies `HasQNEPropAOnAllScales U R f`. -/
theorem HasWeakPropAOnAllScales.hasQNEPropAOnAllScales_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    {U R : Set E} {f : E → F} (hf_cont : ContinuousOn f U) (hf : HasWeakPropAOnAllScales U R f) :
    HasQNEPropAOnAllScales U R f := by
  rcases hasWeakPropAOnAllScales_iff.mp hf with ⟨hRU, hall⟩
  refine hasQNEPropAOnAllScales_iff.mpr ⟨hRU, fun a ha V hV haV hVU ↦ ?_⟩
  obtain ⟨s, C, A, hCV, hW⟩ := hall a ha V hV haV hVU
  exact ⟨s, C, A, hCV, hW.hasQNEPropAWitness_of_finiteDimensional hf_cont⟩

/-- Finite-dimensional local surjectivity and openness under literal `HasWeakPropAOnAllScales U U f`
and `ContinuousOn f U`. -/
theorem localSurjective_and_isOpen_of_hasWeakPropAOnAllScales_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    {U : Set E} {f : E → F} (hf_cont : ContinuousOn f U) (hf : HasWeakPropAOnAllScales U U f) :
    (∀ a ∈ U, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s > 0, ∃ C ⊆ V, a ∈ interior C ∧ ball (f a) s ⊆ f '' C) ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) :=
  localSurjective_and_isOpen_of_hasQNEPropAOnAllScales
    (hf.hasQNEPropAOnAllScales_of_finiteDimensional hf_cont)

private lemma injective_flip_topDualPairing_l2 : Injective (topDualPairing ℝ l2Seq).flip := by
  intro x y hxy
  have hsub : inner ℝ (x - y) (x - y) = 0 := by
    change (topDualPairing ℝ l2Seq).flip (x - y)
      (InnerProductSpace.toDualMap ℝ l2Seq (x - y)) = 0
    rw [map_sub, hxy, sub_self, LinearMap.zero_apply]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

private lemma tendsto_apply_succ_zero_l2 (v : l2Seq) :
    Tendsto (fun n : ℕ ↦ v (n + 1)) atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℕ ↦ ‖v k‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp v).summable (by simp)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk := hN (n + 1) (by omega)
  have hsq : (v (n + 1)) ^ 2 < ε ^ 2 := by
    simpa [Real.dist_eq, Real.norm_eq_abs] using hk
  rw [Real.dist_eq, sub_zero]
  have habs : |v (n + 1)| < |ε| := sq_lt_sq.mp hsq
  rwa [abs_of_pos hε] at habs

private lemma tendsto_toWeakSpace_single_succ :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ l2Seq (l2Basis (n + 1)))
      atTop (𝓝 (toWeakSpace ℝ l2Seq 0)) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ l2Seq).flip)
    injective_flip_topDualPairing_l2).mpr fun φ ↦ ?_
  let v : l2Seq := (InnerProductSpace.toDual ℝ l2Seq).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ l2Seq v :=
    ((InnerProductSpace.toDual ℝ l2Seq).apply_symm_apply φ).symm
  have heval (n : ℕ) :
      (topDualPairing ℝ l2Seq).flip (toWeakSpace ℝ l2Seq (l2Basis (n + 1))) φ = v (n + 1) := by
    change φ (l2Basis (n + 1)) = v (n + 1)
    rw [hφ]
    change inner ℝ v (lp.single 2 (n + 1) (1 : ℝ)) = v (n + 1)
    rw [lp.inner_single_right]; simp
  have hzero : (topDualPairing ℝ l2Seq).flip (toWeakSpace ℝ l2Seq 0) φ = 0 := map_zero φ
  rw [hzero]
  exact (tendsto_apply_succ_zero_l2 v).congr fun n ↦ (heval n).symm

/-- Hilbert-space counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ showing that norm continuity of
$A$ in a strong Property $\mathsf{A}$ witness for $f = \mathrm{id}$ does not make
`newtonStep id A 0` weak-weak continuous on $\overline{B}_1(0)$:
$A(z) = \frac{1}{2} z + \frac{1}{4} \|z\| e_0$ is norm-continuous, injective, and maps $0$ to $0$,
and `newtonStep id A y` is a $(3 / 4)$-contractive self-map of $\overline{B}_1(0)$ for
$\|y\| < 1 / 4$, while `newtonStep id A 0` fails weak-weak continuity on $\overline{B}_1(0)$. -/
theorem exists_not_weakContinuous_newtonStep_of_normContinuous_A :
    IsLocallyWeaklyCompact (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsWeakWeakContinuousOn (univ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) id ∧
      ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
        HasStrongPropAWitness univ id (0 : lp (fun _ : ℕ ↦ ℝ) 2) (1 / 4)
          (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) A ∧
          ¬ IsWeakWeakContinuousOn (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
            (newtonStep id A 0) := by
  let e₀ : l2Seq := l2Basis 0
  have he₀_norm : ‖e₀‖ = 1 := norm_l2Basis 0
  let A : l2Seq → l2Seq := fun z ↦ (1 / 2 : ℝ) • z + ((1 / 4 : ℝ) * ‖z‖) • e₀
  let C : Set l2Seq := closedBall (0 : l2Seq) 1
  have hA_lip : LipschitzWith (3 / 4 : ℝ≥0) A := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
    have hsub : A z₁ - A z₂ =
        (1 / 2 : ℝ) • (z₁ - z₂) + ((1 / 4 : ℝ) * (‖z₁‖ - ‖z₂‖)) • e₀ := by dsimp [A]; module
    rw [hsub]
    calc
      ‖(1 / 2 : ℝ) • (z₁ - z₂) + ((1 / 4 : ℝ) * (‖z₁‖ - ‖z₂‖)) • e₀‖
        ≤ ‖(1 / 2 : ℝ) • (z₁ - z₂)‖ + ‖((1 / 4 : ℝ) * (‖z₁‖ - ‖z₂‖)) • e₀‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ + (1 / 4 : ℝ) * |‖z₁‖ - ‖z₂‖| := by
          rw [norm_smul_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4), he₀_norm, mul_one]
      _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ + (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by
          gcongr; exact abs_norm_sub_norm_le z₁ z₂
      _ = (3 / 4 : ℝ) * ‖z₁ - z₂‖ := by ring
  have hA_inj : Injective A := by
    intro z₁ z₂ h
    have hsub : (1 / 2 : ℝ) • (z₁ - z₂) = ((1 / 4 : ℝ) * (‖z₂‖ - ‖z₁‖)) • e₀ := by
      have h0 : A z₁ - A z₂ = 0 := sub_eq_zero.mpr h
      dsimp [A] at h0
      exact sub_eq_zero.mp (by
        calc
          (1 / 2 : ℝ) • (z₁ - z₂) - ((1 / 4 : ℝ) * (‖z₂‖ - ‖z₁‖)) • e₀ =
            ((1 / 2 : ℝ) • z₁ + ((1 / 4 : ℝ) * ‖z₁‖) • e₀) -
              ((1 / 2 : ℝ) • z₂ + ((1 / 4 : ℝ) * ‖z₂‖) • e₀) := by module
          _ = 0 := h0)
    have hnorm := congrArg norm hsub
    rw [norm_smul_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4), he₀_norm, mul_one] at hnorm
    have hbd : |‖z₂‖ - ‖z₁‖| ≤ ‖z₁ - z₂‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le z₂ z₁
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  refine ⟨UniformConvexSpace.isLocallyWeaklyCompact l2Seq, isWeakWeakContinuousOn_id univ,
    A, ?_, ?_⟩
  · refine hasStrongPropAWitness_iff.mpr ⟨isPropAWitnessBase_iff.mpr ⟨by norm_num, subset_univ C,
      isClosed_closedBall, isBounded_closedBall, convex_closedBall 0 1,
      ball_subset_interior_closedBall (mem_ball_self zero_lt_one), hA_lip.continuous, hA_inj,
      by simp [A]⟩, fun y hy ↦ ?_⟩
    rw [mem_ball_iff_norm, id_eq, sub_zero] at hy
    refine ⟨fun x hx ↦ ?_, ⟨(3 / 4 : ℝ≥0), by norm_num, ?_⟩⟩
    · rw [mem_closedBall_zero_iff] at hx ⊢
      have hstep : newtonStep id A y x =
          (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - ((1 / 4 : ℝ) * ‖x - y‖) • e₀ := by
        rw [newtonStep_apply]; dsimp [A]; module
      rw [hstep]
      have hxy : ‖x - y‖ ≤ 5 / 4 := (norm_sub_le x y).trans (by linarith)
      calc
        ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - ((1 / 4 : ℝ) * ‖x - y‖) • e₀‖
          ≤ ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ + ‖((1 / 4 : ℝ) * ‖x - y‖) • e₀‖ := norm_sub_le _ _
        _ ≤ (‖(1 / 2 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • y‖) +
              ‖((1 / 4 : ℝ) * ‖x - y‖) • e₀‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖y‖ + (1 / 4 : ℝ) * ‖x - y‖ := by
            rw [norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity),
              norm_smul_of_nonneg (by positivity), he₀_norm, mul_one, add_assoc]
        _ ≤ 1 := by linarith
    · refine lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ _ x₂ _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
      have hdiff : newtonStep id A y x₁ - newtonStep id A y x₂ =
          (1 / 2 : ℝ) • (x₁ - x₂) - ((1 / 4 : ℝ) * (‖x₁ - y‖ - ‖x₂ - y‖)) • e₀ := by
        rw [newtonStep_apply, newtonStep_apply]; dsimp [A]; module
      rw [hdiff]
      have htri : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
      calc
        ‖(1 / 2 : ℝ) • (x₁ - x₂) - ((1 / 4 : ℝ) * (‖x₁ - y‖ - ‖x₂ - y‖)) • e₀‖
          ≤ ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ +
              ‖((1 / 4 : ℝ) * (‖x₁ - y‖ - ‖x₂ - y‖)) • e₀‖ := norm_sub_le _ _
        _ = (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * |‖x₁ - y‖ - ‖x₂ - y‖| := by
            rw [norm_smul_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4), he₀_norm, mul_one]
        _ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖x₁ - x₂‖ := by gcongr
        _ = (3 / 4 : ℝ) * ‖x₁ - x₂‖ := by ring
  · intro hweak
    rw [isWeakWeakContinuousOn_iff] at hweak
    let u : ℕ → l2Seq := fun n ↦ l2Basis (n + 1)
    have hun_norm (n : ℕ) : ‖u n‖ = 1 := norm_l2Basis (n + 1)
    have huC (n : ℕ) : toWeakSpace ℝ l2Seq (u n) ∈ toWeakSpace ℝ l2Seq '' C :=
      ⟨u n, mem_closedBall_zero_iff.mpr (hun_norm n).le, rfl⟩
    have h0C : toWeakSpace ℝ l2Seq 0 ∈ toWeakSpace ℝ l2Seq '' C :=
      ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    have hlim_nhdsWithin :
        Tendsto (fun n ↦ toWeakSpace ℝ l2Seq (u n)) atTop
          (𝓝[toWeakSpace ℝ l2Seq '' C] (toWeakSpace ℝ l2Seq 0)) :=
      tendsto_inf.mpr ⟨tendsto_toWeakSpace_single_succ,
        tendsto_principal.mpr (Eventually.of_forall huC)⟩
    let φ₀ : StrongDual ℝ l2Seq := InnerProductSpace.toDualMap ℝ l2Seq e₀
    have hφ_lim : Tendsto (fun n ↦ φ₀ (newtonStep id A 0 (u n))) atTop
        (𝓝 (φ₀ (newtonStep id A 0 0))) := by
      have hcomp := ((WeakBilin.eval_continuous (topDualPairing ℝ l2Seq).flip φ₀).tendsto _).comp
        ((hweak.continuousWithinAt h0C).tendsto.comp hlim_nhdsWithin)
      exact hcomp.congr fun n ↦ rfl
    have hφ_zero : φ₀ (newtonStep id A 0 0) = 0 := by simp [newtonStep_apply, A]
    have hφ_un (n : ℕ) : φ₀ (newtonStep id A 0 (u n)) = -1 / 4 := by
      change inner ℝ e₀ (newtonStep id A 0 (u n)) = -1 / 4
      rw [newtonStep_apply]
      dsimp [A]
      rw [sub_zero, hun_norm, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
      have h01 : inner ℝ e₀ (u n) = 0 := by
        change inner ℝ (lp.single 2 0 (1 : ℝ)) (u n) = 0
        rw [lp.inner_single_left]
        have hu0 : u n 0 = 0 := l2Basis_ne (Nat.zero_ne_add_one n)
        rw [hu0]; simp
      have h00 : inner ℝ e₀ e₀ = 1 := by
        change inner ℝ (lp.single 2 0 (1 : ℝ)) e₀ = 1
        rw [lp.inner_single_left]
        have he00 : e₀ 0 = 1 := l2Basis_self 0
        rw [he00]; simp
      rw [h01, h00]; ring
    simp_rw [hφ_un, hφ_zero] at hφ_lim
    have heq := tendsto_nhds_unique hφ_lim tendsto_const_nhds
    norm_num at heq

private noncomputable def l2ShiftSeq (x : l2Seq) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private lemma hasSum_l2ShiftSeq_norm_sq (x : l2Seq) :
    HasSum (fun i : ℕ ↦ ‖l2ShiftSeq x i‖ ^ (2 : ℝ≥0∞).toReal) (‖x‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hx := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) x
  have hshift := hx.zero_add (f := fun i : ℕ ↦ ‖l2ShiftSeq x i‖ ^ (2 : ℝ≥0∞).toReal)
  simpa [l2ShiftSeq] using hshift

private noncomputable def l2RightShift (x : l2Seq) : l2Seq :=
  ⟨l2ShiftSeq x, memℓp_gen (hasSum_l2ShiftSeq_norm_sq x).summable⟩

@[simp]
private lemma l2RightShift_zero (x : l2Seq) : l2RightShift x 0 = 0 := rfl

@[simp]
private lemma l2RightShift_succ (x : l2Seq) (n : ℕ) : l2RightShift x (n + 1) = x n := rfl

private lemma norm_l2RightShift (x : l2Seq) : ‖l2RightShift x‖ = ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hpow : ‖l2RightShift x‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.hasSum_norm hp (l2RightShift x)).unique (hasSum_l2ShiftSeq_norm_sq x)
  exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) hpow

private lemma l2RightShift_sub (x y : l2Seq) :
    l2RightShift x - l2RightShift y = l2RightShift (x - y) := by
  ext i; rcases i with _ | n <;> simp

/-- Hilbert-space counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ (using Kakutani's Lipschitz
shift $T(x)_0 = 1 - \|x\|$, $T(x)_{n+1} = x_n$ and $f(x) = x - T(x)$ with $A = \mathrm{id}$)
showing that on a strictly convex space enjoying `HasFixedPointProperty`, the literal weak Property
$\mathsf{A}$ dichotomy allows `fixedPointsOn C (newtonStep f A 0) = ∅` and $0 \notin
\mathrm{range}(f)$. -/
theorem exists_fixedPointsOn_empty_of_weakPropADichotomy_on_hilbert :
    StrictConvexSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      HasFixedPointProperty (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
        LipschitzWith 3 f ∧
          MapsTo (newtonStep f (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 0)
            (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
            (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
          (fixedPointsOn (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
              (newtonStep f (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 0) = ∅ ∨
            IsPaperQuasiNonexpansiveOn (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
              (newtonStep f (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 0)) ∧
          fixedPointsOn (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
            (newtonStep f (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 0) = ∅ ∧
          (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ range f := by
  let e₀ : l2Seq := l2Basis 0
  have he₀_norm : ‖e₀‖ = 1 := norm_l2Basis 0
  let T : l2Seq → l2Seq := fun x ↦ (1 - ‖x‖) • e₀ + l2RightShift x
  let f : l2Seq → l2Seq := fun x ↦ x - T x
  let C : Set l2Seq := closedBall (0 : l2Seq) 1
  let A : l2Seq →L[ℝ] l2Seq := ContinuousLinearMap.id ℝ l2Seq
  have hstep_eq : newtonStep f A 0 = T := by
    ext x i; rw [newtonStep_apply]; simp [f, A]
  have hT_lip : LipschitzWith 2 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    have hdiff : T x - T y = (‖y‖ - ‖x‖) • e₀ + l2RightShift (x - y) := by
      calc
        T x - T y = ((1 - ‖x‖) • e₀ - (1 - ‖y‖) • e₀) + (l2RightShift x - l2RightShift y) := by
          dsimp [T]; abel
        _ = (‖y‖ - ‖x‖) • e₀ + l2RightShift (x - y) := by
          rw [l2RightShift_sub]; congr 1; module
    rw [hdiff]
    have hbd : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le y x
    calc
      ‖(‖y‖ - ‖x‖) • e₀ + l2RightShift (x - y)‖
        ≤ ‖(‖y‖ - ‖x‖) • e₀‖ + ‖l2RightShift (x - y)‖ := norm_add_le _ _
      _ = |‖y‖ - ‖x‖| + ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, norm_l2RightShift]
      _ ≤ 2 * ‖x - y‖ := by linarith
  have hf_lip : LipschitzWith 3 f := by
    simpa [show (1 : ℝ≥0) + 2 = 3 by norm_num] using (LipschitzWith.id.sub hT_lip)
  have hmaps : MapsTo T C C := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have horth : inner ℝ ((1 - ‖x‖) • e₀) (l2RightShift x) = 0 := by
      rw [inner_smul_left]
      have h0 : inner ℝ e₀ (l2RightShift x) = 0 := by
        change inner ℝ (lp.single 2 0 (1 : ℝ)) (l2RightShift x) = 0
        rw [lp.inner_single_left, l2RightShift_zero]; simp
      simp [h0]
    have hsq : ‖T x‖ ^ 2 ≤ 1 := by
      have hpyth := norm_add_sq_real ((1 - ‖x‖) • e₀) (l2RightShift x)
      rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs,
        norm_l2RightShift] at hpyth
      dsimp [T]; nlinarith [norm_nonneg x]
    nlinarith [norm_nonneg (T x)]
  have hno_zero : (0 : l2Seq) ∉ range f := by
    rintro ⟨x, hfx⟩
    have hTx : T x = x := (sub_eq_zero.mp hfx).symm
    have hadd (u v : l2Seq) (i : ℕ) : (u + v) i = u i + v i := rfl
    have hsmul (c : ℝ) (u : l2Seq) (i : ℕ) : (c • u) i = c * u i := rfl
    have hx0 : x 0 = 1 - ‖x‖ := by
      conv_lhs => rw [← hTx]
      dsimp only [T, e₀]
      rw [hadd, hsmul, l2Basis_self, l2RightShift_zero, mul_one, add_zero]
    have hxsucc (n : ℕ) : x (n + 1) = x n := by
      conv_lhs => rw [← hTx]
      dsimp only [T, e₀]
      rw [hadd, hsmul, l2Basis_ne (Nat.succ_ne_zero n), l2RightShift_succ, mul_zero, zero_add]
    have hconst (n : ℕ) : x n = x 0 := by
      induction n with
      | zero => rfl
      | succ k ih => rw [hxsucc k, ih]
    have hlim0 := tendsto_apply_succ_zero_l2 x
    simp_rw [hconst] at hlim0
    have hx0_zero : x 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim0
    have hx_eq_zero : x = 0 := by ext n; rw [hconst n, hx0_zero]; rfl
    rw [hx0_zero] at hx0
    rw [hx_eq_zero, norm_zero] at hx0
    linarith
  have hemp : fixedPointsOn C (newtonStep f A 0) = ∅ := by
    have hA_inj : Injective (A : l2Seq → l2Seq) := fun _ _ h ↦ h
    rw [fixedPointsOn_newtonStep_eq hA_inj (map_zero A) 0]
    exact eq_empty_iff_forall_notMem.mpr fun x ⟨hfx, _⟩ ↦ hno_zero ⟨x, hfx⟩
  exact ⟨inferInstance, UniformConvexSpace.hasFixedPointProperty l2Seq, f, hf_lip,
    hstep_eq ▸ hmaps, Or.inl hemp, hemp, hno_zero⟩

end LocalSurjectivityAndOpenness

/-! ### Discrete fibers, local injectivity, and local inverse differentiability -/

section KeyLemmasDiscretenessInjectivityInverse

/-- Every map $f : E \to F$ on an open set $U$ that is everywhere Fréchet differentiable on $U$ with
invertible derivative $f'_x \in E \simeq_L F$ has discrete fibers $U \cap f^{-1}(\{y\})$. -/
theorem isDiscrete_preimage_of_hasFDerivAt_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x) (y : F) :
    IsDiscrete (U ∩ f ⁻¹' {y}) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  rintro x ⟨hxU, hfx⟩
  obtain ⟨f', hf'⟩ := hf x hxU
  let M : ℝ := max 1 ‖(f'.symm : F →L[ℝ] E)‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv_le (v : E) : ‖v‖ ≤ M * ‖f' v‖ := by
    calc
      ‖v‖ = ‖f'.symm (f' v)‖ := by rw [f'.symm_apply_apply]
      _ ≤ ‖(f'.symm : F →L[ℝ] E)‖ * ‖f' v‖ := (f'.symm : F →L[ℝ] E).le_opNorm (f' v)
      _ ≤ M * ‖f' v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hf'.isLittleO.bound (by positivity : (0 : ℝ) < (2 * M)⁻¹))
  refine ⟨ball x r ∩ U, isOpen_ball.inter hU, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨⟨hzball, _⟩, ⟨_, hfz⟩⟩
    rw [mem_singleton_iff]
    have hfz_eq : f z = f x := hfz.trans hfx.symm
    have hrem : ‖f' (z - x)‖ ≤ (2 * M)⁻¹ * ‖z - x‖ := by
      have hb := hball (mem_ball.mp hzball)
      rwa [hfz_eq, sub_self, zero_sub, norm_neg] at hb
    have h1 : ‖z - x‖ ≤ M * ((2 * M)⁻¹ * ‖z - x‖) :=
      (hv_le (z - x)).trans (mul_le_mul_of_nonneg_left hrem hM_pos.le)
    have h2 : M * ((2 * M)⁻¹ * ‖z - x‖) = (1 / 2 : ℝ) * ‖z - x‖ := by field_simp [hM_pos.ne']
    rw [h2] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  · rintro z rfl
    exact ⟨⟨mem_ball_self hr, hxU⟩, ⟨hxU, hfx⟩⟩

private lemma subsingleton_of_isDiscrete_of_isPreconnected {X : Type*} [TopologicalSpace X]
    [T1Space X] {S T : Set X} (hS : IsDiscrete S) (hTS : T ⊆ S) (hT : IsPreconnected T) :
    T.Subsingleton := by
  classical
  intro x hx y hy
  by_contra hxy
  obtain ⟨V, hVopen, hVS⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hS x (hTS hx)
  have hxV : x ∈ V := (hVS.symm ▸ rfl : x ∈ V ∩ S).1
  obtain ⟨w, hwT, hwV, hwx⟩ := hT V {x}ᶜ hVopen isClosed_singleton.isOpen_compl
    (fun z _ ↦ if hzx : z = x then Or.inl (hzx ▸ hxV) else Or.inr hzx)
    ⟨x, hx, hxV⟩ ⟨y, hy, Ne.symm hxy⟩
  have hwS : w ∈ V ∩ S := ⟨hwV, hTS hwT⟩
  rw [hVS, mem_singleton_iff] at hwS
  exact hwx hwS

/-- Local injectivity from discrete fibers and preconnected local fibers: if every fiber
$U \cap f^{-1}(\{y\})$ is discrete, $C \subseteq U$ is a neighborhood of $a$ (`a ∈ interior C`),
$f$ is continuous at $a$, $s > 0$, and $f^{-1}(\{y\}) \cap C$ is preconnected for every
$y \in B_s(f(a))$, then there exists an open neighborhood $W \subseteq C \subseteq U$ of $a$ on
which $f$ is injective. -/
theorem exists_open_injOn_of_isDiscrete_isPreconnected {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {U C : Set E} {f : E → F} {a : E} {s : ℝ}
    (hdisc : ∀ y : F, IsDiscrete (U ∩ f ⁻¹' {y})) (hCU : C ⊆ U) (ha : a ∈ interior C)
    (hs : 0 < s) (hf_cont : ContinuousAt f a)
    (hconn : ∀ y ∈ ball (f a) s, IsPreconnected (f ⁻¹' {y} ∩ C)) :
    ∃ W : Set E, IsOpen W ∧ a ∈ W ∧ W ⊆ C ∧ W ⊆ U ∧ InjOn f W := by
  let W : Set E := interior (C ∩ f ⁻¹' ball (f a) s)
  have haW : a ∈ W := mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp ha)
      (hf_cont.preimage_mem_nhds (Metric.ball_mem_nhds (f a) hs)))
  have hWC : W ⊆ C := interior_subset.trans inter_subset_left
  refine ⟨W, isOpen_interior, haW, hWC, hWC.trans hCU, fun x₁ hx₁ x₂ hx₂ hfx ↦ ?_⟩
  have hx₁' : x₁ ∈ C ∩ f ⁻¹' ball (f a) s := interior_subset hx₁
  have hsub : (f ⁻¹' {f x₁} ∩ C).Subsingleton :=
    subsingleton_of_isDiscrete_of_isPreconnected (hdisc (f x₁))
      (fun z ⟨hfz, hzC⟩ ↦ ⟨hCU hzC, hfz⟩) (hconn (f x₁) hx₁'.2)
  exact hsub ⟨rfl, hx₁'.1⟩ ⟨hfx.symm, hWC hx₂⟩

/-- Specialization of `exists_open_injOn_of_isDiscrete_isPreconnected` to convex local fibers
$f^{-1}(\{y\}) \cap C$. -/
theorem exists_open_injOn_of_isDiscrete_convex {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U C : Set E} {f : E → F} {a : E} {s : ℝ}
    (hdisc : ∀ y : F, IsDiscrete (U ∩ f ⁻¹' {y})) (hCU : C ⊆ U) (ha : a ∈ interior C)
    (hs : 0 < s) (hf_cont : ContinuousAt f a)
    (hconv : ∀ y ∈ ball (f a) s, Convex ℝ (f ⁻¹' {y} ∩ C)) :
    ∃ W : Set E, IsOpen W ∧ a ∈ W ∧ W ⊆ C ∧ W ⊆ U ∧ InjOn f W :=
  exists_open_injOn_of_isDiscrete_isPreconnected hdisc hCU ha hs hf_cont
    fun y hy ↦ (hconv y hy).isPreconnected

/-- Differentiability of a local inverse: if an open partial homeomorphism $e$ agrees with $f$ on
$e.\mathrm{source}$, $a \in e.\mathrm{source}$, and $f$ has invertible Fréchet derivative
$f' \in E \simeq_L F$ at $a$, then $f(a) \in e.\mathrm{target}$ and $e.\mathrm{symm}$ has Fréchet
derivative $(f')^{-1}$ at $f(a)$. -/
theorem hasFDerivAt_localInverse_of_eqOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : OpenPartialHomeomorph E F) {f : E → F}
    (hfe : EqOn f e e.source) {a : E} (ha : a ∈ e.source) {f' : E ≃L[ℝ] F}
    (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    f a ∈ e.target ∧ HasFDerivAt e.symm (f'.symm : F →L[ℝ] E) (f a) := by
  have he_nhds : f =ᶠ[𝓝 a] e :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds ha) fun z hz ↦ hfe hz
  have he_deriv : HasFDerivAt e (f' : E →L[ℝ] F) (e.symm (e a)) := by
    rw [e.left_inv ha]; exact hf'.congr_of_eventuallyEq he_nhds.symm
  rw [hfe ha]
  exact ⟨e.map_source ha, e.hasFDerivAt_symm (e.map_source ha) he_deriv⟩

/-- Topological local-homeomorphism bridge: on an open set $U$, if $f$ is continuous on $U$, maps
open subsets of $U$ to open sets, and is locally injective around every point of $U$, then
`IsLocalHomeomorphOn f U` holds. -/
theorem isLocalHomeomorphOn_of_isOpen_image_and_locallyInjective {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {U : Set E} {f : E → F}
    (hf_cont : ContinuousOn f U) (hopen : ∀ W ⊆ U, IsOpen W → IsOpen (f '' W))
    (hinj : ∀ x ∈ U, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ InjOn f W) :
    IsLocalHomeomorphOn f U := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hxU
  obtain ⟨W, hWopen, hxW, hWU, hWinj⟩ := hinj x hxU
  refine ⟨W, hWopen.mem_nhds hxW, Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuousOn_iff_continuous_domRestrict.mp (hf_cont.mono hWU),
      Set.injOn_iff_injective.mp hWinj, fun v hv ↦ ?_⟩⟩
  have himg : W.domRestrict f '' v = f '' (Subtype.val '' v) := by ext y; simp [domRestrict]
  exact himg ▸ hopen (Subtype.val '' v) ((Subtype.coe_image_subset W v).trans hWU)
    (hWopen.isOpenMap_subtype_val v hv)

/-- Local-homeomorphism to local-diffeomorphism upgrade: if $U$ is open, `IsLocalHomeomorphOn f U`
holds, and $f$ has an invertible Fréchet derivative $f'_x \in E \simeq_L F$ at every $x \in U$,
then `IsLocalDiffeomorphOn U f` holds. -/
theorem isLocalDiffeomorphOn_of_isLocalHomeomorphOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hlh : IsLocalHomeomorphOn f U)
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x) :
    IsLocalDiffeomorphOn U f := by
  refine isLocalDiffeomorphOn_iff.mpr ⟨hU, fun x hxU ↦ ?_⟩
  obtain ⟨e, hxe, hfe_eq⟩ := hlh x hxU
  let e' : OpenPartialHomeomorph E F := e.restrOpen U hU
  have he'_fe : EqOn f e' e'.source := fun z _ ↦ congrFun hfe_eq z
  refine ⟨e', ⟨hxe, hxU⟩, inter_subset_right, he'_fe, fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨_, hfz⟩ := hderiv z hz.2
    exact hfz.differentiableAt
  · have hz : e'.symm y ∈ e'.source := e'.map_target hy
    obtain ⟨f', hfz⟩ := hderiv (e'.symm y) hz.2
    have hinv := (hasFDerivAt_localInverse_of_eqOn e' he'_fe hz hfz).2
    rw [(he'_fe hz).trans (e'.right_inv hy)] at hinv
    exact hinv.differentiableAt

end KeyLemmasDiscretenessInjectivityInverse

/-! ### Generalized inverse mapping theorem (all four cases and local extensions) -/

section GeneralizedIMT

private lemma continuousOn_of_hasFDerivAt_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x) :
    ContinuousOn f U :=
  fun x hx ↦ let ⟨_, hf'⟩ := hderiv x hx; hf'.continuousAt.continuousWithinAt

/-- Generalized inverse mapping theorem under strong Property $\mathsf{A}$ on all scales on a
complete real normed space $E$. -/
theorem isLocalDiffeomorphOn_of_hasStrongPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hA : HasStrongPropAOnAllScales U U f) :
    IsLocalDiffeomorphOn U f := by
  obtain ⟨hloc, hopen⟩ := localSurjective_and_isOpen_of_hasStrongPropAOnAllScales hA
  refine isLocalDiffeomorphOn_of_isLocalHomeomorphOn hU
    (isLocalHomeomorphOn_of_isOpen_image_and_locallyInjective
      (continuousOn_of_hasFDerivAt_equiv hderiv) (fun W hWU hW ↦ hopen W hWU hW) fun a haU ↦ ?_)
    hderiv
  obtain ⟨s, hs, C, hCU, haC, _, huniq⟩ := hloc a haU U hU haU Subset.rfl
  obtain ⟨_, hfa'⟩ := hderiv a haU
  obtain ⟨W, hWo, haW, -, hWU, hWinj⟩ := exists_open_injOn_of_isDiscrete_isPreconnected
    (isDiscrete_preimage_of_hasFDerivAt_equiv hU hderiv) hCU haC hs hfa'.continuousAt fun y hy ↦ by
      obtain ⟨x₀, _, hux₀⟩ := huniq y hy
      have hsub : (f ⁻¹' {y} ∩ C).Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦
        (hux₀ x₁ ⟨hx₁.2, hx₁.1⟩).trans (hux₀ x₂ ⟨hx₂.2, hx₂.1⟩).symm
      exact hsub.isPreconnected
  exact ⟨W, hWo, haW, hWU, hWinj⟩

/-- Generalized inverse mapping theorem under strong linear Property $\mathsf{A}$ on all scales on a
complete real normed space $E$. -/
theorem isLocalDiffeomorphOn_of_hasStrongLinAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hA : HasStrongLinAOnAllScales U U f) :
    IsLocalDiffeomorphOn U f :=
  isLocalDiffeomorphOn_of_hasStrongPropAOnAllScales hU hderiv hA.hasStrongPropAOnAllScales

/-- Generalized inverse mapping theorem on a locally weakly compact space $E$ for a weak-weak
continuous map satisfying `HasWeaklyContPropAOnAllScales U U f` (without assuming strict convexity
of $E$). -/
theorem isLocalDiffeomorphOn_of_hasWeaklyContPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hE : IsLocallyWeaklyCompact E)
    {U : Set E} (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hfw : IsWeakWeakContinuousOn U f) (hA : HasWeaklyContPropAOnAllScales U U f) :
    IsLocalDiffeomorphOn U f := by
  obtain ⟨_, hopen⟩ := localSurjective_and_isOpen_of_hasWeaklyContPropAOnAllScales hE hfw hA
  refine isLocalDiffeomorphOn_of_isLocalHomeomorphOn hU
    (isLocalHomeomorphOn_of_isOpen_image_and_locallyInjective
      (continuousOn_of_hasFDerivAt_equiv hderiv) (fun W hWU hW ↦ hopen W hWU hW) fun a haU ↦ ?_)
    hderiv
  obtain ⟨s, C, A, hCU, hW⟩ := (hasWeaklyContPropAOnAllScales_iff.mp hA).2 a haU U hU haU Subset.rfl
  rcases hasWeaklyContPropAWitness_iff.mp hW with ⟨hP, hAw⟩
  have hBase := (hasPropAWitness_iff.mp hP).1
  have hB := isPropAWitnessBase_iff.mp hBase
  obtain ⟨_, hfa'⟩ := hderiv a haU
  obtain ⟨W, hWo, haW, -, hWU, hWinj⟩ := exists_open_injOn_of_isDiscrete_isPreconnected
    (isDiscrete_preimage_of_hasFDerivAt_equiv hU hderiv) hCU hB.2.2.2.2.2.1 hB.1 hfa'.continuousAt
    fun y hy ↦ by
      rcases (hasPropAWitness_iff.mp hP).2 y hy with ⟨hmaps, hne⟩
      have hTw : IsWeakWeakContinuousOn C (newtonStep f A y) := (hfw.mono hCU).newtonStep hAw y
      have hconn := (hE.fixedPointsOn_connected_of_weakContinuousOn hBase.nonempty_C hB.2.2.2.1
        hB.2.2.1 hB.2.2.2.2.1 hmaps hne (isWeakWeakContinuousOn_iff.mp hTw)).2.2.2
      rw [fixedPointsOn_newtonStep_eq hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2 y] at hconn
      exact hconn.isPreconnected
  exact ⟨W, hWo, haW, hWU, hWinj⟩

/-- Generalized inverse mapping theorem on a locally weakly compact space $E$ for a weak-weak
continuous map satisfying `HasLinAOnAllScales U U f` (without assuming strict convexity of $E$). -/
theorem isLocalDiffeomorphOn_of_hasLinAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hE : IsLocallyWeaklyCompact E)
    {U : Set E} (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hfw : IsWeakWeakContinuousOn U f) (hA : HasLinAOnAllScales U U f) :
    IsLocalDiffeomorphOn U f :=
  isLocalDiffeomorphOn_of_hasWeaklyContPropAOnAllScales hE hU hderiv hfw
    hA.hasWeaklyContPropAOnAllScales

/-- Generalized inverse mapping theorem on a locally weakly compact space $E$ enjoying
`HasFixedPointProperty` under `HasPropAOnAllScales U U f` (without assuming strict convexity of
$E$, via Bruck's connectedness theorem). -/
theorem isLocalDiffeomorphOn_of_hasPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hE : IsLocallyWeaklyCompact E)
    (hFPP : HasFixedPointProperty E) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hA : HasPropAOnAllScales U U f) :
    IsLocalDiffeomorphOn U f := by
  obtain ⟨_, hopen⟩ := localSurjective_and_isOpen_of_hasPropAOnAllScales hFPP hA
  refine isLocalDiffeomorphOn_of_isLocalHomeomorphOn hU
    (isLocalHomeomorphOn_of_isOpen_image_and_locallyInjective
      (continuousOn_of_hasFDerivAt_equiv hderiv) (fun W hWU hW ↦ hopen W hWU hW) fun a haU ↦ ?_)
    hderiv
  obtain ⟨s, C, A, hCU, hW⟩ := (hasPropAOnAllScales_iff.mp hA).2 a haU U hU haU Subset.rfl
  have hBase := (hasPropAWitness_iff.mp hW).1
  have hB := isPropAWitnessBase_iff.mp hBase
  obtain ⟨_, hfa'⟩ := hderiv a haU
  obtain ⟨W, hWo, haW, -, hWU, hWinj⟩ := exists_open_injOn_of_isDiscrete_isPreconnected
    (isDiscrete_preimage_of_hasFDerivAt_equiv hU hderiv) hCU hB.2.2.2.2.2.1 hB.1 hfa'.continuousAt
    fun y hy ↦ by
      rcases (hasPropAWitness_iff.mp hW).2 y hy with ⟨hmaps, hne⟩
      have hconn := (hE.fixedPointsOn_connected_of_hasFixedPointProperty hFPP hBase.nonempty_C
        hB.2.2.2.1 hB.2.2.1 hB.2.2.2.2.1 hmaps hne).2.2.2
      rw [fixedPointsOn_newtonStep_eq hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2 y] at hconn
      exact hconn.isPreconnected
  exact ⟨W, hWo, haW, hWU, hWinj⟩

/-- Generalized inverse mapping theorem on a strictly convex real normed space $E$ under
`HasQNEPropAOnAllScales U U f` (via Dotson's convexity theorem). -/
theorem isLocalDiffeomorphOn_of_hasQNEPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hA : HasQNEPropAOnAllScales U U f) :
    IsLocalDiffeomorphOn U f := by
  obtain ⟨_, hopen⟩ := localSurjective_and_isOpen_of_hasQNEPropAOnAllScales hA
  refine isLocalDiffeomorphOn_of_isLocalHomeomorphOn hU
    (isLocalHomeomorphOn_of_isOpen_image_and_locallyInjective
      (continuousOn_of_hasFDerivAt_equiv hderiv) (fun W hWU hW ↦ hopen W hWU hW) fun a haU ↦ ?_)
    hderiv
  obtain ⟨s, C, A, hCU, hW⟩ := (hasQNEPropAOnAllScales_iff.mp hA).2 a haU U hU haU Subset.rfl
  have hBase := (hasQNEPropAWitness_iff.mp hW).1
  have hB := isPropAWitnessBase_iff.mp hBase
  obtain ⟨_, hfa'⟩ := hderiv a haU
  obtain ⟨W, hWo, haW, -, hWU, hWinj⟩ := exists_open_injOn_of_isDiscrete_convex
    (isDiscrete_preimage_of_hasFDerivAt_equiv hU hderiv) hCU hB.2.2.2.2.2.1 hB.1 hfa'.continuousAt
    fun y hy ↦ by
      have hqne := (isPaperQuasiNonexpansiveOn_iff.mp ((hasQNEPropAWitness_iff.mp hW).2 y hy).2).2
      have hconv := (dotson_fixedPointsOn_of_isQuasiNonexpansiveOn hB.2.2.1 hB.2.2.2.2.1 hqne).2.2.1
      rwa [fixedPointsOn_newtonStep_eq hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2 y] at hconv
  exact ⟨W, hWo, haW, hWU, hWinj⟩

/-- Finite-dimensional generalized inverse mapping theorem on a strictly convex space $E$ under
literal `HasWeakPropAOnAllScales U U f` (via Brouwer's fixed-point theorem and Dotson's theorem). -/
theorem isLocalDiffeomorphOn_of_hasWeakPropAOnAllScales {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hA : HasWeakPropAOnAllScales U U f) :
    IsLocalDiffeomorphOn U f :=
  isLocalDiffeomorphOn_of_hasQNEPropAOnAllScales hU hderiv
    (hA.hasQNEPropAOnAllScales_of_finiteDimensional (continuousOn_of_hasFDerivAt_equiv hderiv))

/-- Unified four-case generalized inverse mapping theorem on an open set $U \subseteq E$. -/
theorem isLocalDiffeomorphOn_generalizedIMT {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hcases :
      (CompleteSpace E ∧ HasStrongPropAOnAllScales U U f) ∨
        (IsLocallyWeaklyCompact E ∧ IsWeakWeakContinuousOn U f ∧
          HasWeaklyContPropAOnAllScales U U f) ∨
        (IsLocallyWeaklyCompact E ∧ HasFixedPointProperty E ∧ HasPropAOnAllScales U U f) ∨
        (StrictConvexSpace ℝ E ∧ HasQNEPropAOnAllScales U U f)) :
    IsLocalDiffeomorphOn U f := by
  rcases hcases with ⟨hcomp, h1⟩ | ⟨hE, hfw, h2⟩ | ⟨hE, hFPP, h3⟩ | ⟨hSC, h4⟩
  · have := hcomp
    exact isLocalDiffeomorphOn_of_hasStrongPropAOnAllScales hU hderiv h1
  · exact isLocalDiffeomorphOn_of_hasWeaklyContPropAOnAllScales hE hU hderiv hfw h2
  · exact isLocalDiffeomorphOn_of_hasPropAOnAllScales hE hFPP hU hderiv h3
  · have := hSC
    exact isLocalDiffeomorphOn_of_hasQNEPropAOnAllScales hU hderiv h4

/-- General-domain local-extension consequence: if $f : E \to F$ on an arbitrary subset
$D \subseteq E$ admits around every $a \in D$ an open neighborhood $U_a \ni a$ and a local extension
$g_a : E \to F$ agreeing with $f$ on $D \cap U_a$ such that `IsLocalDiffeomorphOn U_a g_a` holds,
then around every $a \in D$ there exists an open neighborhood $W_a \ni a$ such that $f$ is injective
on $D \cap W_a$ and `(D ∩ W_a).domRestrict f` is a topological embedding. -/
theorem locallyInjective_and_isEmbedding_of_localDiffeomorph_extensions {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} {f : E → F}
    (hext : ∀ a ∈ D, ∃ (Ua : Set E) (ga : E → F),
      a ∈ Ua ∧ EqOn f ga (D ∩ Ua) ∧ IsLocalDiffeomorphOn Ua ga) :
    ∀ a ∈ D, ∃ Wa : Set E, IsOpen Wa ∧ a ∈ Wa ∧
      InjOn f (D ∩ Wa) ∧ Topology.IsEmbedding ((D ∩ Wa).domRestrict f) := by
  intro a haD
  obtain ⟨Ua, ga, haUa, hfg, hdiff⟩ := hext a haD
  obtain ⟨e, hae, heUa, hgae, _, _⟩ := (isLocalDiffeomorphOn_iff.mp hdiff).2 a haUa
  let S : Set E := D ∩ e.source
  have hfe : EqOn f e S := fun x hx ↦ (hfg ⟨hx.1, heUa hx.2⟩).trans (hgae hx.2)
  have hinj : InjOn f S := fun x₁ hx₁ x₂ hx₂ hfx ↦
    e.injOn hx₁.2 hx₂.2 ((hfe hx₁).symm.trans (hfx.trans (hfe hx₂)))
  refine ⟨e.source, e.open_source, hae, hinj, ?_⟩
  have hcont : Continuous (S.domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp ((e.continuousOn.mono inter_subset_right).congr hfe)
  refine Topology.IsEmbedding.mk (Topology.IsInducing.mk ?_) (Set.injOn_iff_injective.mp hinj)
  ext V
  constructor
  · intro hV
    rw [isOpen_induced_iff] at hV ⊢
    obtain ⟨O, hO, rfl⟩ := hV
    refine ⟨e.target ∩ e.symm ⁻¹' O, e.isOpen_inter_preimage_symm hO, ?_⟩
    ext x
    simp only [mem_preimage, mem_inter_iff, domRestrict_apply]
    rw [hfe x.2]
    exact ⟨fun ⟨_, hxO⟩ ↦ by rwa [e.left_inv x.2.2] at hxO,
      fun hxO ↦ ⟨e.map_source x.2.2, by rwa [e.left_inv x.2.2]⟩⟩
  · intro hV
    rw [isOpen_induced_iff] at hV
    obtain ⟨O, hO, rfl⟩ := hV
    exact hO.preimage hcont

end GeneralizedIMT

/-! ### Infinite-dimensional non-$C^1$ Hilbert-space witness -/

section NonC1HilbertWitness

/-- Real scalar oscillatory perturbation $\psi(t) = \frac{1}{10} t^2 \sin(1 / t)$ for $t \ne 0$ and
$\psi(0) = 0$, which is everywhere differentiable with $|\psi'(t)| \le \frac{3}{10}$ on $[-1, 1]$
yet fails $C^1$ regularity at $0$. -/
noncomputable def oscScalar (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 / 10 : ℝ) * t ^ 2 * Real.sin (1 / t)

/-- Definitional equality for `oscScalar`. -/
theorem oscScalar_def (t : ℝ) :
    oscScalar t = if t = 0 then 0 else (1 / 10 : ℝ) * t ^ 2 * Real.sin (1 / t) := by rfl

/-- Evaluation of `oscScalar` at $0$. -/
@[simp, grind =]
theorem oscScalar_zero : oscScalar 0 = 0 := by simp [oscScalar_def]

/-- Evaluation of `oscScalar` away from $0$. -/
theorem oscScalar_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    oscScalar t = (1 / 10 : ℝ) * t ^ 2 * Real.sin (1 / t) := by
  rw [oscScalar_def, ite_eq_right ht]

private noncomputable def oscScalarDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 / 5 : ℝ) * t * Real.sin (1 / t) - (1 / 10 : ℝ) * Real.cos (1 / t)

private lemma hasDerivAt_oscScalar (t : ℝ) : HasDerivAt oscScalar (oscScalarDeriv t) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have h10c : 0 < 10 * c := mul_pos (by norm_num) hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h10c] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    by_cases hh0 : h = 0
    · simp [hh0, oscScalarDeriv]
    · rw [zero_add, oscScalar_of_ne_zero hh0, oscScalar_zero, sub_zero]
      simp only [oscScalarDeriv, ↓reduceIte, smul_zero, sub_zero, Real.norm_eq_abs]
      have habs : |(1 / 10 : ℝ) * h ^ 2 * Real.sin (1 / h)| ≤ (1 / 10 : ℝ) * |h| * |h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10), abs_sq]
        calc
          (1 / 10 : ℝ) * h ^ 2 * |Real.sin (1 / h)|
            ≤ (1 / 10 : ℝ) * h ^ 2 * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = (1 / 10 : ℝ) * |h| * |h| := by rw [← sq_abs]; ring
      exact habs.trans (by nlinarith [abs_nonneg h])
  · have hpow : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s ^ 2) ((1 / 5 : ℝ) * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 10 : ℝ) using 1; ring
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
      simpa only [one_div] using hasDerivAt_inv ht
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s))
        (Real.cos (1 / t) * -(t ^ 2)⁻¹) t :=
      (Real.hasDerivAt_sin (1 / t)).comp t hinv
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s ^ 2 * Real.sin (1 / s))
        (oscScalarDeriv t) t := by
      convert hpow.mul hsin using 1
      dsimp [oscScalarDeriv]; rw [ite_eq_right ht]; field_simp [ht]; ring
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact oscScalar_of_ne_zero hs

private lemma abs_oscScalarDeriv_le {t : ℝ} (ht : |t| ≤ 1) :
    |oscScalarDeriv t| ≤ 3 / 10 := by
  dsimp [oscScalarDeriv]
  split_ifs with h0
  · norm_num
  · calc
      |(1 / 5 : ℝ) * t * Real.sin (1 / t) - (1 / 10 : ℝ) * Real.cos (1 / t)|
        ≤ |(1 / 5 : ℝ) * t * Real.sin (1 / t)| +
            |(1 / 10 : ℝ) * Real.cos (1 / t)| := abs_sub _ _
      _ = (1 / 5 : ℝ) * |t| * |Real.sin (1 / t)| +
            (1 / 10 : ℝ) * |Real.cos (1 / t)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 5),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10)]
      _ ≤ (1 / 5 : ℝ) * 1 * 1 + (1 / 10 : ℝ) * 1 := by
          gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
      _ = 3 / 10 := by norm_num

private lemma oscScalar_sub_le {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) :
    |oscScalar t₁ - oscScalar t₂| ≤ (3 / 10 : ℝ) * |t₁ - t₂| :=
  by simpa only [Real.norm_eq_abs] using
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_oscScalar t).hasDerivWithinAt)
      (fun t ht ↦ by rw [Real.norm_eq_abs]; exact abs_oscScalarDeriv_le (abs_le.mpr ht))
      (abs_le.mp ht₂) (abs_le.mp ht₁)

/-- Infinite-dimensional oscillatory perturbation map $F(x) = x + \psi(x_0) e_0$ on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def nonC1PerturbMap (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  x + oscScalar (x 0) • lp.single 2 0 (1 : ℝ)

/-- Definitional equality for `nonC1PerturbMap`. -/
theorem nonC1PerturbMap_def :
    nonC1PerturbMap =
      fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x + oscScalar (x 0) • lp.single 2 0 (1 : ℝ) := by rfl

/-- Pointwise evaluation formula for `nonC1PerturbMap`. -/
@[simp, grind =]
theorem nonC1PerturbMap_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    nonC1PerturbMap x = x + oscScalar (x 0) • lp.single 2 0 (1 : ℝ) := by rfl

private noncomputable def l2Coord0CLM : l2Seq →L[ℝ] ℝ :=
  InnerProductSpace.toDualMap ℝ l2Seq (l2Basis 0)

private lemma l2Coord0CLM_apply (x : l2Seq) : l2Coord0CLM x = x 0 := by
  change inner ℝ (lp.single 2 0 (1 : ℝ)) x = x 0
  rw [lp.inner_single_left]; simp

private noncomputable def l2Emb0CLM : ℝ →L[ℝ] l2Seq :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0

private lemma l2Emb0CLM_apply (c : ℝ) : l2Emb0CLM c = c • l2Basis 0 := by
  rw [l2Emb0CLM, l2Basis, lp.singleContinuousLinearMap_apply, ← lp.single_smul, smul_eq_mul,
    mul_one]

private noncomputable def rankOnePerturbEquiv {d : ℝ} (hd : 1 + d ≠ 0) :
    l2Seq ≃L[ℝ] l2Seq := by
  let P : l2Seq →L[ℝ] l2Seq := l2Emb0CLM.comp l2Coord0CLM
  have he0_coord : l2Coord0CLM (l2Basis 0) = 1 := by
    rw [l2Coord0CLM_apply, l2Basis_self]
  have hPP : ∀ x : l2Seq, P (P x) = P x := fun x ↦ by
    change l2Emb0CLM (l2Coord0CLM (l2Emb0CLM (l2Coord0CLM x))) = l2Emb0CLM (l2Coord0CLM x)
    rw [l2Emb0CLM_apply (l2Coord0CLM x), map_smul, he0_coord, smul_eq_mul, mul_one,
      ← l2Emb0CLM_apply]
  let fwd : l2Seq →L[ℝ] l2Seq := ContinuousLinearMap.id ℝ l2Seq + d • P
  let inv : l2Seq →L[ℝ] l2Seq := ContinuousLinearMap.id ℝ l2Seq - (d / (1 + d)) • P
  have hcomp (a b : ℝ) (hab : a + b + a * b = 0) (x : l2Seq) :
      (ContinuousLinearMap.id ℝ l2Seq + a • P)
        ((ContinuousLinearMap.id ℝ l2Seq + b • P) x) = x := by
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add, map_smul, hPP x]
    have hcomb : x + a • P x + b • (P x + a • P x) = x + (a + b + a * b) • P x := by module
    rw [hcomb, hab, zero_smul, add_zero]
  have halg : d + -(d / (1 + d)) + d * -(d / (1 + d)) = 0 := by field_simp [hd]; ring
  have halg' : -(d / (1 + d)) + d + -(d / (1 + d)) * d = 0 := by field_simp [hd]; ring
  exact ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun x ↦ by simpa [fwd, inv, sub_eq_add_neg, neg_smul] using hcomp (-(d / (1 + d))) d halg' x)
    (fun x ↦ by simpa [fwd, inv, sub_eq_add_neg, neg_smul] using hcomp d (-(d / (1 + d))) halg x)

private lemma hasFDerivAt_nonC1PerturbMap (x : l2Seq) :
    HasFDerivAt nonC1PerturbMap
      (ContinuousLinearMap.id ℝ l2Seq + oscScalarDeriv (x 0) • (l2Emb0CLM.comp l2Coord0CLM)) x := by
  have hosc : HasFDerivAt (fun z ↦ oscScalar (l2Coord0CLM z))
      (oscScalarDeriv (x 0) • l2Coord0CLM) x := by
    have hd := (hasDerivAt_oscScalar (l2Coord0CLM x)).comp_hasFDerivAt x l2Coord0CLM.hasFDerivAt
    rwa [l2Coord0CLM_apply] at hd
  have hemb : HasFDerivAt (fun z ↦ l2Emb0CLM (oscScalar (l2Coord0CLM z)))
      (l2Emb0CLM.comp (oscScalarDeriv (x 0) • l2Coord0CLM)) x :=
    l2Emb0CLM.hasFDerivAt.comp x hosc
  have hfun : nonC1PerturbMap = fun z ↦ z + l2Emb0CLM (oscScalar (l2Coord0CLM z)) := by
    ext z i; simp [nonC1PerturbMap_apply, l2Emb0CLM_apply, l2Coord0CLM_apply, l2Basis]
  rw [hfun]
  refine ((hasFDerivAt_id x).add hemb).congr_fderiv ?_
  ext v; simp

/-- At every point $x$ of the open unit ball $B_1(0) \subseteq \ell^2(\mathbb{N}, \mathbb{R})$,
`nonC1PerturbMap` is Fréchet differentiable with an invertible derivative in
$\ell^2(\mathbb{N}, \mathbb{R}) \simeq_L \ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem hasFDerivAt_equiv_nonC1PerturbMap_on_unitBall :
    ∀ x ∈ ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      ∃ f' : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
        HasFDerivAt nonC1PerturbMap (f' : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) x := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  have hx0 : |x 0| ≤ 1 := by
    have hle : ‖x 0‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x 0
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hx.le
  have hd_bd : |oscScalarDeriv (x 0)| ≤ 3 / 10 := abs_oscScalarDeriv_le hx0
  have hd_ne : 1 + oscScalarDeriv (x 0) ≠ 0 := by linarith [abs_le.mp hd_bd]
  exact ⟨rankOnePerturbEquiv hd_ne, hasFDerivAt_nonC1PerturbMap x⟩

/-- `nonC1PerturbMap` is not continuously differentiable of class $C^1$ at $0 \in
\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem not_contDiffAt_one_nonC1PerturbMap_zero :
    ¬ ContDiffAt ℝ 1 nonC1PerturbMap 0 := by
  intro hcd
  let g : ℝ → ℝ := fun t ↦ l2Coord0CLM (nonC1PerturbMap (l2Emb0CLM t))
  have hg_cd : ContDiffAt ℝ 1 g 0 := by
    have h1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ nonC1PerturbMap (l2Emb0CLM t)) 0 :=
      (by simpa [map_zero] using hcd : ContDiffAt ℝ 1 nonC1PerturbMap (l2Emb0CLM 0)).comp 0
        l2Emb0CLM.contDiff.contDiffAt
    exact l2Coord0CLM.contDiff.contDiffAt.comp 0 h1
  have hg_eq (t : ℝ) : g t = t + oscScalar t := by
    dsimp [g]
    rw [nonC1PerturbMap_apply, map_add, l2Coord0CLM_apply, l2Coord0CLM_apply, l2Emb0CLM_apply]
    simp [l2Basis]
  have hg_deriv (t : ℝ) : deriv g t = 1 + oscScalarDeriv t := by
    have hd : HasDerivAt g (1 + oscScalarDeriv t) t := by
      rw [funext hg_eq]
      exact (hasDerivAt_id t).add (hasDerivAt_oscScalar t)
    exact hd.deriv
  have hcont_deriv : ContinuousAt (deriv g) 0 :=
    (hg_cd.derivWithin (m := 0) (by rfl)).continuousAt
  let tSeq : ℕ → ℝ := fun n ↦ (2 * ((n : ℝ) + 1) * Real.pi)⁻¹
  have ht_pos (n : ℕ) : 0 < tSeq n := by dsimp [tSeq]; positivity
  have ht_lim : Tendsto tSeq atTop (𝓝 0) := by
    have hatTop : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) * Real.pi) atTop atTop :=
      Filter.Tendsto.atTop_mul_const Real.pi_pos
        (Filter.Tendsto.const_mul_atTop zero_lt_two
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_inv_atTop_zero.comp hatTop
  have hlim_val : Tendsto (fun n ↦ deriv g (tSeq n)) atTop (𝓝 (deriv g 0)) :=
    hcont_deriv.tendsto.comp ht_lim
  have hval_n (n : ℕ) : deriv g (tSeq n) = 9 / 10 := by
    rw [hg_deriv]
    dsimp [oscScalarDeriv]
    rw [ite_eq_right (ht_pos n).ne']
    have hsin0 : Real.sin (1 / tSeq n) = 0 := by
      have heq_pi : 1 / tSeq n = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
        dsimp [tSeq]; push_cast; field_simp [Real.pi_ne_zero]
      rw [heq_pi, Real.sin_nat_mul_pi]
    have hcos1 : Real.cos (1 / tSeq n) = 1 := by
      have heq_2pi : 1 / tSeq n = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp [tSeq]; push_cast; field_simp [Real.pi_ne_zero]
      rw [heq_2pi, Real.cos_nat_mul_two_pi]
    rw [hsin0, hcos1]; ring
  have hval_0 : deriv g 0 = 1 := by simp [hg_deriv, oscScalarDeriv]
  simp_rw [hval_n, hval_0] at hlim_val
  have heq := tendsto_nhds_unique hlim_val tendsto_const_nhds
  norm_num at heq

/-- `nonC1PerturbMap` is weak-weak continuous on every subset $S \subseteq
\ell^2(\mathbb{N}, \mathbb{R})$ (since it modifies the identity only through a norm-continuous
function of a single continuous linear functional). -/
theorem isWeakWeakContinuousOn_nonC1PerturbMap (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :
    IsWeakWeakContinuousOn S nonC1PerturbMap := by
  have hosc_diff : Differentiable ℝ oscScalar := fun t ↦ (hasDerivAt_oscScalar t).differentiableAt
  have hpert : IsWeakWeakContinuousOn S (fun x : l2Seq ↦ oscScalar (x 0) • l2Basis 0) := by
    rw [isWeakWeakContinuousOn_iff]
    have hcont : Continuous (fun w : WeakSpace ℝ l2Seq ↦
        toWeakSpaceCLM ℝ l2Seq (l2Emb0CLM (oscScalar
          ((topDualPairing ℝ l2Seq).flip w l2Coord0CLM)))) :=
      (toWeakSpaceCLM ℝ l2Seq).continuous.comp
        (l2Emb0CLM.continuous.comp (hosc_diff.continuous.comp
          (WeakBilin.eval_continuous (topDualPairing ℝ l2Seq).flip l2Coord0CLM)))
    refine hcont.continuousOn.congr fun w _ ↦ ?_
    change toWeakSpace ℝ l2Seq (oscScalar (((toWeakSpace ℝ l2Seq).symm w) 0) • l2Basis 0) = _
    rw [← l2Emb0CLM_apply, ← l2Coord0CLM_apply]
    rfl
  exact (isWeakWeakContinuousOn_id S).add hpert

/-- On the open unit ball $U = B_1(0) \subseteq \ell^2(\mathbb{N}, \mathbb{R})$, `nonC1PerturbMap`
satisfies `HasStrongLinAOnAllScales U U nonC1PerturbMap` (witnessed uniformly by $A =
\mathrm{id}$). -/
theorem hasStrongLinAOnAllScales_nonC1PerturbMap_unitBall :
    HasStrongLinAOnAllScales (ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) nonC1PerturbMap := by
  let U : Set l2Seq := ball (0 : l2Seq) 1
  let e₀ : l2Seq := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [lp.norm_single (by positivity), norm_one]
  let idCLM : l2Seq →L[ℝ] l2Seq := ContinuousLinearMap.id ℝ l2Seq
  refine hasStrongLinAOnAllScales_iff.mpr ⟨Subset.rfl, fun a haU V hV haV hVU ↦ ?_⟩
  obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.mp hV a haV
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let C : Set l2Seq := closedBall a r
  have hCV : C ⊆ V := (closedBall_subset_ball (half_lt_self hε)).trans hballV
  have hCU : C ⊆ U := hCV.trans hVU
  have hx0_le {z : l2Seq} (hz : z ∈ C) : |z 0| ≤ 1 := by
    have hzU : ‖z‖ < 1 := mem_ball_zero_iff.mp (hCU hz)
    have hle : ‖z 0‖ ≤ ‖z‖ := lp.norm_apply_le_norm (by simp) z 0
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hzU.le
  refine ⟨r / 2, C, idCLM, hCV, hasStrongLinAWitness_iff.mpr <| hasStrongPropAWitness_iff.mpr
    ⟨isPropAWitnessBase_iff.mpr ⟨half_pos hr, hCU, isClosed_closedBall, isBounded_closedBall,
      convex_closedBall a r, ball_subset_interior_closedBall (mem_ball_self hr),
      idCLM.continuous, fun _ _ h ↦ h, map_zero idCLM⟩, fun y hy ↦ ?_⟩⟩
  rw [mem_ball_iff_norm] at hy
  have hstep (x : l2Seq) : newtonStep nonC1PerturbMap idCLM y x = y - oscScalar (x 0) • e₀ := by
    rw [newtonStep_apply, nonC1PerturbMap_apply]
    change x - (x + oscScalar (x 0) • e₀ - y) = y - oscScalar (x 0) • e₀
    abel
  refine ⟨fun x hxC ↦ ?_, ⟨(3 / 10 : ℝ≥0), by norm_num, ?_⟩⟩
  · have hx0 : |x 0| ≤ 1 := hx0_le hxC
    have hx : ‖x - a‖ ≤ r := by simpa [C, dist_eq_norm] using hxC
    rw [mem_closedBall, dist_eq_norm, hstep x]
    have hsub : (y - oscScalar (x 0) • e₀) - a =
        (y - nonC1PerturbMap a) + (oscScalar (a 0) - oscScalar (x 0)) • e₀ := by
      rw [nonC1PerturbMap_apply]; module
    rw [hsub]
    have haC : a ∈ C := mem_closedBall_self hr.le
    have hosc_bd : |oscScalar (a 0) - oscScalar (x 0)| ≤ (3 / 10 : ℝ) * r := by
      calc
        |oscScalar (a 0) - oscScalar (x 0)|
          ≤ (3 / 10 : ℝ) * |a 0 - x 0| := oscScalar_sub_le (hx0_le haC) hx0
        _ ≤ (3 / 10 : ℝ) * ‖x - a‖ := by
            gcongr
            rw [← Real.norm_eq_abs, norm_sub_rev (a 0) (x 0)]
            exact lp.norm_apply_le_norm (by simp) (x - a) 0
        _ ≤ (3 / 10 : ℝ) * r := by gcongr
    calc
      ‖(y - nonC1PerturbMap a) + (oscScalar (a 0) - oscScalar (x 0)) • e₀‖
        ≤ ‖y - nonC1PerturbMap a‖ + ‖(oscScalar (a 0) - oscScalar (x 0)) • e₀‖ := norm_add_le _ _
      _ = ‖y - nonC1PerturbMap a‖ + |oscScalar (a 0) - oscScalar (x 0)| := by
          rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      _ ≤ r := by linarith
  · refine lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hstep x₁, hstep x₂, NNReal.coe_div, NNReal.coe_ofNat,
      NNReal.coe_ofNat]
    have hdiff : (y - oscScalar (x₁ 0) • e₀) - (y - oscScalar (x₂ 0) • e₀) =
        (oscScalar (x₂ 0) - oscScalar (x₁ 0)) • e₀ := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_sub_comm]
    calc
      |oscScalar (x₁ 0) - oscScalar (x₂ 0)|
        ≤ (3 / 10 : ℝ) * |x₁ 0 - x₂ 0| := oscScalar_sub_le (hx0_le hx₁) (hx0_le hx₂)
      _ ≤ (3 / 10 : ℝ) * ‖x₁ - x₂‖ := by
          gcongr
          rw [← Real.norm_eq_abs]
          exact lp.norm_apply_le_norm (by simp) (x₁ - x₂) 0

/-- Joint non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$: on the open unit ball
$U = B_1(0)$, `nonC1PerturbMap` fails $C^1$ regularity at $0$ yet jointly inhabits all four
hypotheses of the generalized inverse mapping theorem and satisfies `IsLocalDiffeomorphOn U
nonC1PerturbMap`. -/
theorem isLocalDiffeomorphOn_nonC1PerturbMap_unitBall :
    let U : Set (lp (fun _ : ℕ ↦ ℝ) 2) := ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1
    ¬ ContDiffAt ℝ 1 nonC1PerturbMap 0 ∧
      HasStrongLinAOnAllScales U U nonC1PerturbMap ∧
      (CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧ HasStrongPropAOnAllScales U U nonC1PerturbMap) ∧
      (IsLocallyWeaklyCompact (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        IsWeakWeakContinuousOn U nonC1PerturbMap ∧
        HasWeaklyContPropAOnAllScales U U nonC1PerturbMap) ∧
      (IsLocallyWeaklyCompact (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        HasFixedPointProperty (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        HasPropAOnAllScales U U nonC1PerturbMap) ∧
      (StrictConvexSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ HasQNEPropAOnAllScales U U nonC1PerturbMap) ∧
      IsLocalDiffeomorphOn U nonC1PerturbMap := by
  let U : Set l2Seq := ball (0 : l2Seq) 1
  have hLin := hasStrongLinAOnAllScales_nonC1PerturbMap_unitBall
  have hStrong := hLin.hasStrongPropAOnAllScales
  exact ⟨not_contDiffAt_one_nonC1PerturbMap_zero, hLin,
    ⟨inferInstance, hStrong⟩,
    ⟨UniformConvexSpace.isLocallyWeaklyCompact l2Seq, isWeakWeakContinuousOn_nonC1PerturbMap U,
      hLin.hasLinAOnAllScales.hasWeaklyContPropAOnAllScales⟩,
    ⟨UniformConvexSpace.isLocallyWeaklyCompact l2Seq,
      UniformConvexSpace.hasFixedPointProperty l2Seq, hStrong.hasPropAOnAllScales⟩,
    ⟨inferInstance, hStrong.hasQNEPropAOnAllScales⟩,
    isLocalDiffeomorphOn_of_hasStrongLinAOnAllScales isOpen_ball
      hasFDerivAt_equiv_nonC1PerturbMap_on_unitBall hLin⟩

end NonC1HilbertWitness

end Papers.arxiv_2604_10002
