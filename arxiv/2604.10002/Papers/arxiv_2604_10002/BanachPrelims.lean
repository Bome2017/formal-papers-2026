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
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Connected.PathConnected

import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
import PaperLib.Analysis.NormedSpace.FullRotundity
import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Zorn
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Banach-Space Preliminaries, Rotundity Hierarchy, and Nonexpansive Fixed-Point Theory

This module formalizes under standard Lean axioms the Banach-space geometry, weak-compactness
preliminaries, modulus and characteristic of convexity, Sullivan's $k$-uniformly rotund spaces, and
fixed-point theory of nonexpansive and quasi-nonexpansive self-maps for `arXiv:2604.10002v1`.

## Main declarations

- **Local weak compactness and Schauder–Tychonoff**: `IsLocallyWeaklyCompact`,
  `isLocallyWeaklyCompact_iff_reflexive`, `FiniteDimensional.isLocallyWeaklyCompact`,
  `UniformConvexSpace.isLocallyWeaklyCompact`,
  `IsLocallyWeaklyCompact.isCompact_toWeakSpace_of_isClosed_convex_isBounded`,
  `IsLocallyWeaklyCompact.exists_fixedPoint_of_weakContinuousOn`.
- **Modulus and characteristic of convexity**: `modulusOfConvexity`, `modulusOfConvexity_nonneg`,
  `modulusOfConvexity_le_one`, `modulusOfConvexity_zero`, `monotoneOn_modulusOfConvexity`,
  `strictConvexSpace_iff_modulusOfConvexity_two_eq_one`, `characteristicOfConvexity`,
  `characteristicOfConvexity_nonneg`, `characteristicOfConvexity_le_two`,
  `uniformConvexSpace_iff_sphere_midpoint`,
  `uniformConvexSpace_iff_characteristicOfConvexity_eq_zero`.
- **Sullivan's $k$-uniformly rotund ($k$-UR) spaces**: `sullivanMatrix`, `sullivanVolume`,
  `sullivanVolume_one_pair`, `IsKUniformlyRotund`, `isKUniformlyRotund_one_iff_uniformConvexSpace`,
  `isKUniformlyRotund_one_properties`, `fin_two_isKUniformlyRotund_two`,
  `not_strictConvexSpace_fin_two`, `exists_isKUniformlyRotund_two_not_strictConvexSpace`.
- **Fixed point property, Dotson's theorem, normal structure, and Bruck's retraction theorem**:
  `HasFixedPointProperty`, `UniformConvexSpace.hasFixedPointProperty`,
  `FiniteDimensional.hasFixedPointProperty`, `isClosed_fixedPointsOn_of_isQuasiNonexpansiveOn`,
  `continuousWithinAt_of_isQuasiNonexpansiveOn`, `dotson_fixedPointsOn_of_isQuasiNonexpansiveOn`,
  `HasNormalStructure`, `FiniteDimensional.hasNormalStructure`,
  `exists_counterexample_prop_key_2_not_convex`,
  `HasFixedPointProperty.fixedPointsOn_nonempty_isClosed_convex`,
  `IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn`,
  `IsLocallyWeaklyCompact.fixedPointsOn_nonempty_isClosed_isPathConnected_isConnected`,
  `IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn_of_hasFixedPointProperty`,
  `IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn_of_weakContinuousOn`.

## Source correspondence

Anchored to `BanachEDIMTarxivApril2026.tex` (`arXiv:2604.10002v1`):
- Fixed point property (`\mathsf{FPP}`, lines 635–637): `HasFixedPointProperty`.
- Remark on $k$-uniformly rotund spaces (lines 647–649): `isKUniformlyRotund_one_properties`,
  `exists_isKUniformlyRotund_two_not_strictConvexSpace`.
- Weak topology, Kakutani's equivalence, and Schauder–Tychonoff (`\label{subsec:wt}`,
  lines 751–755): `IsLocallyWeaklyCompact`, `isLocallyWeaklyCompact_iff_reflexive`,
  `IsLocallyWeaklyCompact.exists_fixedPoint_of_weakContinuousOn`.
- Modulus and characteristic of convexity, strict and uniform convexity (lines 756–784):
  `modulusOfConvexity`, `strictConvexSpace_iff_modulusOfConvexity_two_eq_one`,
  `characteristicOfConvexity`, `uniformConvexSpace_iff_sphere_midpoint`,
  `uniformConvexSpace_iff_characteristicOfConvexity_eq_zero`,
  `UniformConvexSpace.isLocallyWeaklyCompact`.
- Sullivan's $k$-uniformly rotund spaces (lines 785–796): `sullivanMatrix`, `sullivanVolume`,
  `sullivanVolume_one_pair`, `IsKUniformlyRotund`, `isKUniformlyRotund_one_iff_uniformConvexSpace`.
- Nonexpansive and quasi-nonexpansive fixed points (`\label{subsec:qne}`, `\label{subsubsec:fp-qn}`,
  lines 798–812): `UniformConvexSpace.hasFixedPointProperty`,
  `FiniteDimensional.hasFixedPointProperty`, `dotson_fixedPointsOn_of_isQuasiNonexpansiveOn`.
- Proposition 3.2 (`\label{prop:key-2}`, lines 834–840): `HasNormalStructure`,
  `FiniteDimensional.hasNormalStructure`, `exists_counterexample_prop_key_2_not_convex`,
  `HasFixedPointProperty.fixedPointsOn_nonempty_isClosed_convex`,
  `IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn`,
  `IsLocallyWeaklyCompact.fixedPointsOn_nonempty_isClosed_isPathConnected_isConnected`.

## Statement adjustments

1. **Proposition 3.2 convexity without strict convexity (`\label{prop:key-2}`, lines 835–840)**:
   In `arXiv:2604.10002v1`, Proposition 3.2 states that if a Banach space has normal structure
   (or is locally weakly compact) and satisfies `\mathsf{FPP}`, then for any nonexpansive self-map
   $g : C \to C$ of a bounded closed convex subset $C$, the fixed-point set of $g$ is convex,
   citing R. E. Bruck Jr., *Properties of fixed-point sets of nonexpansive mappings in Banach
   spaces*, Trans. Amer. Math. Soc. **179** (1973), 251–262. Without strict convexity of the norm,
   convexity need not hold: on $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`), which is locally weakly compact,
   has normal structure, and enjoys `\mathsf{FPP}`, the nonexpansive self-map
   $g(x_0, x_1) = (|x_1|, x_1)$ on $[-1, 1]^2$ fixes $(1, 1)$ and $(1, -1)$ while moving $(1, 0)$
   to $(0, 0)$ (`exists_counterexample_prop_key_2_not_convex`). Convexity holds under strict
   convexity (`HasFixedPointProperty.fixedPointsOn_nonempty_isClosed_convex`), while Bruck's
   Theorem 2 (1973) proves that under local weak compactness and hereditary fixed-point existence
   on $C$, the fixed-point set is a nonexpansive retract of $C$ and is hence nonempty, closed,
   path-connected, and connected
   (`IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn`,
   `IsLocallyWeaklyCompact.fixedPointsOn_nonempty_isClosed_isPathConnected_isConnected`).
2. **Remark on $k$-uniformly rotund spaces (lines 647–649)**:
   The Remark states that $k$-uniformly rotund ($k$-UR) spaces for $k \in \mathbb{N}$ enjoy
   `\mathsf{FPP}`, are reflexive (hence locally weakly compact), and are strictly convex. For
   $k = 1$, `IsKUniformlyRotund 1 E` is equivalent to `UniformConvexSpace E` and implies all four
   properties (`isKUniformlyRotund_one_properties`). For $k \ge 2$, however, $k$-UR spaces need not
   be strictly convex: $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`) is $2$-uniformly rotund, locally weakly
   compact, and has `\mathsf{FPP}`, yet is not strictly convex
   (`exists_isKUniformlyRotund_two_not_strictConvexSpace`). Thus Theorem 1(1)–(3) apply to
   reflexive $k$-UR spaces with `\mathsf{FPP}`, while Theorem 1(4) requires strict convexity.
-/

public section

open Bornology Filter Function Metric Set
open scoped Topology

namespace Papers.arxiv_2604_10002

/-! ### Local weak compactness, Kakutani's equivalence, and Schauder–Tychonoff -/

section LocalWeakCompactness

/-- A real seminormed space $E$ is locally weakly compact if the weak-topology image of its closed
unit ball $\overline{B}_1(0)$ is compact in $\mathrm{WeakSpace}\,\mathbb{R}\,E$. -/
def IsLocallyWeaklyCompact (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  IsCompact (toWeakSpace ℝ E '' closedBall (0 : E) 1)

/-- Definitional equality for `IsLocallyWeaklyCompact`. -/
theorem isLocallyWeaklyCompact_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsLocallyWeaklyCompact E = IsCompact (toWeakSpace ℝ E '' closedBall (0 : E) 1) := by rfl

/-- Unfolding equivalence for `IsLocallyWeaklyCompact`. -/
@[simp, grind =]
theorem isLocallyWeaklyCompact_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsLocallyWeaklyCompact E ↔ IsCompact (toWeakSpace ℝ E '' closedBall (0 : E) 1) := by rfl

/-- Kakutani's theorem: a real seminormed space is locally weakly compact if and only if the
canonical bidual evaluation map `NormedSpace.inclusionInDoubleDual ℝ E` is surjective. -/
theorem isLocallyWeaklyCompact_iff_reflexive (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsLocallyWeaklyCompact E ↔ Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  rw [isLocallyWeaklyCompact_iff,
    TauCeti.surjective_inclusionInDoubleDual_iff_isCompact_toWeakSpace_closedBall]

/-- In a locally weakly compact real seminormed space, every norm-closed, convex, bounded subset
has weakly compact image in `WeakSpace ℝ E`. -/
theorem IsLocallyWeaklyCompact.isCompact_toWeakSpace_of_isClosed_convex_isBounded {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (hE : IsLocallyWeaklyCompact E) {C : Set E}
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) (hCbdd : IsBounded C) :
    IsCompact (toWeakSpace ℝ E '' C) :=
  TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    ((isLocallyWeaklyCompact_iff_reflexive E).mp hE) hCcl hCconv hCbdd

/-- Every finite-dimensional real normed space is locally weakly compact. -/
theorem FiniteDimensional.isLocallyWeaklyCompact (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : IsLocallyWeaklyCompact E := by
  rw [isLocallyWeaklyCompact_iff]
  simpa only [toWeakSpaceCLM_eq_toWeakSpace] using
    (isCompact_closedBall (0 : E) 1).image (toWeakSpaceCLM ℝ E).continuous

/-- Milman–Pettis consequence: every uniformly convex real Banach space is reflexive and hence
locally weakly compact. -/
theorem UniformConvexSpace.isLocallyWeaklyCompact (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E] : IsLocallyWeaklyCompact E := by
  have : NormedSpace.IsFullyKRotund E 2 := UniformConvexSpace.toIsFullyKRotund le_rfl
  exact (isLocallyWeaklyCompact_iff_reflexive E).mpr
    (NormedSpace.IsFullyKRotund.surjective_inclusionInDoubleDual (k := 2) (by omega))

/-- Schauder–Tychonoff fixed-point theorem on locally weakly compact spaces: if $E$ is a locally
weakly compact real normed space, $C \subseteq E$ is nonempty, norm-closed, bounded, and convex,
$g(C) \subseteq C$, and $g$ is weakly continuous on $C$, then $g$ admits a fixed point in $C$. -/
theorem IsLocallyWeaklyCompact.exists_fixedPoint_of_weakContinuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : IsLocallyWeaklyCompact E) {C : Set E}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCbdd : IsBounded C) (hCconv : Convex ℝ C)
    {g : E → E} (hMaps : MapsTo g C C)
    (hg : ContinuousOn (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ E (g ((toWeakSpace ℝ E).symm w)))
      (toWeakSpace ℝ E '' C)) :
    (fixedPointsOn C g).Nonempty := by
  let K : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' C
  let gw : WeakSpace ℝ E → WeakSpace ℝ E :=
    fun w ↦ toWeakSpace ℝ E (g ((toWeakSpace ℝ E).symm w))
  have : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    WeakBilin.locallyConvexSpace (B := (topDualPairing ℝ E).flip)
  have hKcpt : IsCompact K :=
    hE.isCompact_toWeakSpace_of_isClosed_convex_isBounded hCcl hCconv hCbdd
  have hgw_maps : MapsTo gw K K := by
    rintro _ ⟨x, hxC, rfl⟩; exact ⟨g x, hMaps hxC, by simp [gw]⟩
  obtain ⟨wStar, ⟨xStar, hxStarC, rfl⟩, hfix⟩ := exists_isFixedPt_of_locallyConvexSpace
    (hCne.image (toWeakSpace ℝ E)) hKcpt (hCconv.linear_image (toWeakSpace ℝ E).toLinearMap)
    hg hgw_maps
  exact ⟨xStar, mem_fixedPointsOn_iff.mpr
    ⟨hxStarC, (toWeakSpace ℝ E).injective (by simpa [gw, Function.IsFixedPt] using hfix)⟩⟩

end LocalWeakCompactness

/-! ### Modulus of convexity, characteristic of convexity, strict and uniform convexity -/

section ModulusAndCharacteristicOfConvexity

/-- Clarkson's modulus of convexity $\mathsf{m_c}(\varepsilon)$ of a normed additive commutative
group $E$, defined as $\inf (\{1\} \cup \{1 - \|x + y\| / 2 \mid \|x\| = \|y\| = 1,\, \|x - y\| \ge
\varepsilon\})$ so that empty unit-sphere slices evaluate to $1$ rather than `sInf ∅ = 0`. -/
noncomputable def modulusOfConvexity (E : Type*) [NormedAddCommGroup E] (ε : ℝ) : ℝ :=
  sInf (insert 1 {r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ r = 1 - ‖x + y‖ / 2})

/-- Definitional equality for `modulusOfConvexity`. -/
theorem modulusOfConvexity_def (E : Type*) [NormedAddCommGroup E] (ε : ℝ) :
    modulusOfConvexity E ε =
      sInf (insert 1 {r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ r = 1 - ‖x + y‖ / 2}) :=
  by rfl

/-- The defining set of `modulusOfConvexity E ε` is bounded below by $0$ for every $\varepsilon$. -/
theorem bddBelow_modulusOfConvexity_set (E : Type*) [NormedAddCommGroup E] (ε : ℝ) :
    BddBelow
      (insert 1 {r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ r = 1 - ‖x + y‖ / 2}) := by
  refine ⟨0, fun r hr ↦ ?_⟩
  rcases hr with rfl | ⟨x, y, hx, hy, _, rfl⟩
  · norm_num
  · linarith [(norm_add_le x y).trans (by linarith : ‖x‖ + ‖y‖ ≤ 2)]

/-- The modulus of convexity satisfies $0 \le \mathsf{m_c}(\varepsilon)$ for all $\varepsilon$. -/
theorem modulusOfConvexity_nonneg (E : Type*) [NormedAddCommGroup E] (ε : ℝ) :
    0 ≤ modulusOfConvexity E ε := by
  rw [modulusOfConvexity_def]
  refine le_csInf (insert_nonempty _ _) fun r hr ↦ ?_
  rcases hr with rfl | ⟨x, y, hx, hy, _, rfl⟩
  · norm_num
  · linarith [(norm_add_le x y).trans (by linarith : ‖x‖ + ‖y‖ ≤ 2)]

/-- The modulus of convexity satisfies $\mathsf{m_c}(\varepsilon) \le 1$ for all $\varepsilon$. -/
theorem modulusOfConvexity_le_one (E : Type*) [NormedAddCommGroup E] (ε : ℝ) :
    modulusOfConvexity E ε ≤ 1 := by
  rw [modulusOfConvexity_def]
  exact csInf_le (bddBelow_modulusOfConvexity_set E ε) (mem_insert 1 _)

/-- For $\varepsilon > 2$, no unit vectors satisfy $\|x - y\| \ge \varepsilon$, so
$\mathsf{m_c}(\varepsilon) = 1$. -/
theorem modulusOfConvexity_of_gt_two (E : Type*) [NormedAddCommGroup E] {ε : ℝ} (hε : 2 < ε) :
    modulusOfConvexity E ε = 1 := by
  refine le_antisymm (modulusOfConvexity_le_one E ε) ?_
  rw [modulusOfConvexity_def]
  refine le_csInf (insert_nonempty _ _) fun r hr ↦ ?_
  rcases hr with rfl | ⟨x, y, hx, hy, hxy, rfl⟩
  · exact le_rfl
  · linarith [(norm_sub_le x y).trans (by linarith : ‖x‖ + ‖y‖ ≤ 2)]

/-- In a subsingleton normed group, no vector has norm $1$, so $\mathsf{m_c}(\varepsilon) = 1$. -/
theorem modulusOfConvexity_of_subsingleton (E : Type*) [NormedAddCommGroup E] [Subsingleton E]
    (ε : ℝ) : modulusOfConvexity E ε = 1 := by
  refine le_antisymm (modulusOfConvexity_le_one E ε) ?_
  rw [modulusOfConvexity_def]
  refine le_csInf (insert_nonempty _ _) fun r hr ↦ ?_
  rcases hr with rfl | ⟨x, _, hx, _, _, _⟩
  · exact le_rfl
  · rw [Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx

/-- `modulusOfConvexity E` is monotone on $[0, 2]$ (and in fact on all of $\mathbb{R}$). -/
theorem monotoneOn_modulusOfConvexity (E : Type*) [NormedAddCommGroup E] :
    MonotoneOn (modulusOfConvexity E) (Icc 0 2) := by
  intro ε₁ _ ε₂ _ hle
  rw [modulusOfConvexity_def, modulusOfConvexity_def]
  refine csInf_le_csInf (bddBelow_modulusOfConvexity_set E ε₁) (insert_nonempty _ _) fun r hr ↦ ?_
  rcases hr with rfl | ⟨x, y, hx, hy, hxy, rfl⟩
  · exact mem_insert 1 _
  · exact Or.inr ⟨x, y, hx, hy, hle.trans hxy, rfl⟩

section NontrivialModulus

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

private lemma exists_unit_vector : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']⟩

private lemma one_mem_modulusOfConvexity_set {ε : ℝ} (hε : ε ≤ 2) :
    (1 : ℝ) ∈ {r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ r = 1 - ‖x + y‖ / 2} := by
  obtain ⟨u, hu⟩ := exists_unit_vector E
  refine ⟨u, -u, hu, by rw [norm_neg, hu], ?_, by simp⟩
  have h2u : u - -u = (2 : ℝ) • u := by module
  rwa [h2u, norm_smul_of_nonneg (by positivity), hu, mul_one]

/-- In any nontrivial real normed space, the unguarded unit-sphere slice of `modulusOfConvexity E ε`
is nonempty whenever $\varepsilon \le 2$, witnessed by antipodal unit vectors $(u, -u)$. -/
theorem nonempty_modulusOfConvexity_set {ε : ℝ} (hε : ε ≤ 2) :
    {r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ r = 1 - ‖x + y‖ / 2}.Nonempty :=
  ⟨1, one_mem_modulusOfConvexity_set E hε⟩

private lemma modulusOfConvexity_eq_sInf_of_le_two {ε : ℝ} (hε : ε ≤ 2) :
    modulusOfConvexity E ε =
      sInf {r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ r = 1 - ‖x + y‖ / 2} := by
  rw [modulusOfConvexity_def, insert_eq_of_mem (one_mem_modulusOfConvexity_set E hε)]

/-- At $\varepsilon = 0$, the modulus of convexity of any nontrivial real normed space vanishes. -/
@[simp]
theorem modulusOfConvexity_zero : modulusOfConvexity E 0 = 0 := by
  refine le_antisymm ?_ (modulusOfConvexity_nonneg E 0)
  rw [modulusOfConvexity_def]
  obtain ⟨u, hu⟩ := exists_unit_vector E
  refine csInf_le (bddBelow_modulusOfConvexity_set E 0) (Or.inr ⟨u, u, hu, hu, by simp, ?_⟩)
  have h2u : u + u = (2 : ℝ) • u := by module
  rw [h2u, norm_smul_of_nonneg (by positivity), hu]; norm_num

/-- Clarkson–Goebel characterization of strict convexity: a nontrivial real normed space $E$ is
strictly convex if and only if $\mathsf{m_c}(2) = 1$. -/
theorem strictConvexSpace_iff_modulusOfConvexity_two_eq_one :
    StrictConvexSpace ℝ E ↔ modulusOfConvexity E 2 = 1 := by
  rw [NormedSpace.strictConvexSpace_iff_forall_norm_add_eq_two]
  constructor
  · intro hSC
    refine le_antisymm (modulusOfConvexity_le_one E 2) ?_
    rw [modulusOfConvexity_eq_sInf_of_le_two E le_rfl]
    refine le_csInf (nonempty_modulusOfConvexity_set E le_rfl) fun r ⟨x, y, hx, hy, hdiff, hr⟩ ↦ ?_
    have hsum_eq : ‖x + -y‖ = 2 := le_antisymm
      ((norm_add_le x (-y)).trans_eq (by rw [norm_neg, hx, hy]; norm_num))
      (by simpa [sub_eq_add_neg] using hdiff)
    have hxy : x = -y := hSC hx.le (by rw [norm_neg]; exact hy.le) hsum_eq
    simp [hr, hxy]
  · intro hm2 u v hu hv huv
    have hsum_le : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    have hu1 : ‖u‖ = 1 := le_antisymm hu (by linarith)
    have hv1 : ‖v‖ = 1 := le_antisymm hv (by linarith)
    have hle : modulusOfConvexity E 2 ≤ 1 - ‖u + -v‖ / 2 := by
      rw [modulusOfConvexity_def]
      exact csInf_le (bddBelow_modulusOfConvexity_set E 2)
        (Or.inr ⟨u, -v, hu1, by rw [norm_neg, hv1], by rw [sub_neg_eq_add, huv], rfl⟩)
    rw [hm2] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by rw [sub_eq_add_neg]; linarith))

end NontrivialModulus

/-- Goebel's characteristic of convexity $\varepsilon_0(E) = \sup \{\varepsilon \in [0, 2] \mid
\mathsf{m_c}(\varepsilon) = 0\}$ of a normed additive commutative group $E$. -/
noncomputable def characteristicOfConvexity (E : Type*) [NormedAddCommGroup E] : ℝ :=
  sSup {ε ∈ Icc (0 : ℝ) 2 | modulusOfConvexity E ε = 0}

/-- Definitional equality for `characteristicOfConvexity`. -/
theorem characteristicOfConvexity_def (E : Type*) [NormedAddCommGroup E] :
    characteristicOfConvexity E = sSup {ε ∈ Icc (0 : ℝ) 2 | modulusOfConvexity E ε = 0} := by rfl

private lemma bddAbove_characteristicOfConvexity_set (E : Type*) [NormedAddCommGroup E] :
    BddAbove {ε ∈ Icc (0 : ℝ) 2 | modulusOfConvexity E ε = 0} :=
  ⟨2, fun _ hε ↦ hε.1.2⟩

/-- The characteristic of convexity satisfies $0 \le \varepsilon_0(E)$. -/
theorem characteristicOfConvexity_nonneg (E : Type*) [NormedAddCommGroup E] :
    0 ≤ characteristicOfConvexity E := by
  rw [characteristicOfConvexity_def]
  set S₀ : Set ℝ := {ε ∈ Icc (0 : ℝ) 2 | modulusOfConvexity E ε = 0}
  rcases S₀.eq_empty_or_nonempty with hemp | ⟨ε, hε⟩
  · rw [hemp, Real.sSup_empty]
  · exact hε.1.1.trans (le_csSup (bddAbove_characteristicOfConvexity_set E) hε)

/-- The characteristic of convexity satisfies $\varepsilon_0(E) \le 2$. -/
theorem characteristicOfConvexity_le_two (E : Type*) [NormedAddCommGroup E] :
    characteristicOfConvexity E ≤ 2 := by
  rw [characteristicOfConvexity_def]
  set S₀ : Set ℝ := {ε ∈ Icc (0 : ℝ) 2 | modulusOfConvexity E ε = 0}
  rcases S₀.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; norm_num
  · exact csSup_le hne fun _ hε ↦ hε.1.2

/-- Unit-sphere midpoint characterization of uniform convexity: a real normed space $E$ is
uniformly convex if and only if for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\|x\| = \|y\| = 1$ and $\|x - y\| \ge \varepsilon$ imply $\|(1 / 2) \cdot (x + y)\| \le 1 -
\delta$. -/
theorem uniformConvexSpace_iff_sphere_midpoint (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    UniformConvexSpace E ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ε ≤ ‖x - y‖ →
      ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - δ := by
  refine ⟨fun _ ε hε ↦ ?_, fun h ↦ ⟨fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, huc⟩ := exists_forall_sphere_dist_add_le_two_sub E hε
    refine ⟨δ / 2, half_pos hδ, fun x y hx hy hxy ↦ ?_⟩
    rw [norm_smul_of_nonneg (by positivity)]; linarith [huc hx hy hxy]
  · obtain ⟨δ, hδ, hmid⟩ := h ε hε
    refine ⟨2 * δ, by positivity, fun x hx y hy hxy ↦ ?_⟩
    have hm := hmid x y hx hy hxy
    rw [norm_smul_of_nonneg (by positivity)] at hm; linarith

/-- Characteristic-of-convexity characterization of uniform convexity: a nontrivial real normed
space $E$ is uniformly convex if and only if $\varepsilon_0(E) = 0$. -/
theorem uniformConvexSpace_iff_characteristicOfConvexity_eq_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    UniformConvexSpace E ↔ characteristicOfConvexity E = 0 := by
  have h0_mem : (0 : ℝ) ∈ {ε ∈ Icc (0 : ℝ) 2 | modulusOfConvexity E ε = 0} :=
    ⟨⟨le_rfl, by norm_num⟩, modulusOfConvexity_zero E⟩
  refine ⟨fun _ ↦ le_antisymm ?_ (characteristicOfConvexity_nonneg E), fun hchar ↦ ⟨fun ε hε ↦ ?_⟩⟩
  · rw [characteristicOfConvexity_def]
    refine csSup_le ⟨0, h0_mem⟩ fun ε hε ↦ ?_
    by_contra! hpos
    obtain ⟨δ, hδ, huc⟩ := exists_forall_sphere_dist_add_le_two_sub E hpos
    have hlow : δ / 2 ≤ modulusOfConvexity E ε := by
      rw [modulusOfConvexity_eq_sInf_of_le_two E hε.1.2]
      exact le_csInf (nonempty_modulusOfConvexity_set E hε.1.2) fun _ ⟨x, y, hx, hy, hxy, hr⟩ ↦
        by linarith [huc hx hy hxy]
    linarith [hε.2]
  · rcases lt_or_ge 2 ε with hgt2 | hle2
    · refine ⟨1, zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
      linarith [(norm_sub_le x y).trans (by linarith : ‖x‖ + ‖y‖ ≤ 2)]
    · have hm_ne : modulusOfConvexity E ε ≠ 0 := fun hm0 ↦ by
        have hle0 : ε ≤ characteristicOfConvexity E := by
          rw [characteristicOfConvexity_def]
          exact le_csSup (bddAbove_characteristicOfConvexity_set E) ⟨⟨hε.le, hle2⟩, hm0⟩
        linarith
      have hm_pos : 0 < modulusOfConvexity E ε :=
        lt_of_le_of_ne (modulusOfConvexity_nonneg E ε) hm_ne.symm
      refine ⟨2 * modulusOfConvexity E ε, by positivity, fun x hx y hy hxy ↦ ?_⟩
      have hle : modulusOfConvexity E ε ≤ 1 - ‖x + y‖ / 2 := by
        rw [modulusOfConvexity_def]
        exact csInf_le (bddBelow_modulusOfConvexity_set E ε)
          (Or.inr ⟨x, y, hx, hy, hxy, rfl⟩)
      linarith

end ModulusAndCharacteristicOfConvexity

/-! ### Sullivan's $k$-uniformly rotund ($k$-UR) spaces -/

section SullivanKUniformRotundity

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sullivan's $(k + 1) \times (k + 1)$ matrix associated with $k$ continuous linear functionals
$\varphi : \mathrm{Fin}\,k \to E^*$ and $k + 1$ vectors $x : \mathrm{Fin}\,(k + 1) \to E$, whose
zeroth row consists of ones and whose $(i + 1, j)$ entry is $\varphi_i(x_j)$. -/
def sullivanMatrix (k : ℕ) (φ : Fin k → StrongDual ℝ E) (x : Fin (k + 1) → E) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun i' ↦ φ i' (x j)) i

/-- Definitional equality for `sullivanMatrix`. -/
theorem sullivanMatrix_def (k : ℕ) (φ : Fin k → StrongDual ℝ E) (x : Fin (k + 1) → E) :
    sullivanMatrix k φ x = Matrix.of fun i j ↦ Fin.cases 1 (fun i' ↦ φ i' (x j)) i := by rfl

/-- Evaluation of the top row of `sullivanMatrix`. -/
@[simp, grind =]
theorem sullivanMatrix_zero (k : ℕ) (φ : Fin k → StrongDual ℝ E) (x : Fin (k + 1) → E)
    (j : Fin (k + 1)) : sullivanMatrix k φ x 0 j = 1 := by rfl

/-- Evaluation of row `i.succ` of `sullivanMatrix`. -/
@[simp, grind =]
theorem sullivanMatrix_succ (k : ℕ) (φ : Fin k → StrongDual ℝ E) (x : Fin (k + 1) → E) (i : Fin k)
    (j : Fin (k + 1)) : sullivanMatrix k φ x i.succ j = φ i (x j) := by rfl

/-- Sullivan's $k$-dimensional volume functional $V(x_0, \dots, x_k)$ of $k + 1$ vectors in $E$,
defined as the supremum of $\det(\mathrm{sullivanMatrix}\,k\,\varphi\,x)$ over dual tuples
$\varphi : \mathrm{Fin}\,k \to E^*$ with $\|\varphi_i\| \le 1$. -/
noncomputable def sullivanVolume (k : ℕ) (x : Fin (k + 1) → E) : ℝ :=
  sSup {d : ℝ | ∃ φ : Fin k → StrongDual ℝ E, (∀ i, ‖φ i‖ ≤ 1) ∧ d = (sullivanMatrix k φ x).det}

/-- Definitional equality for `sullivanVolume`. -/
theorem sullivanVolume_def (k : ℕ) (x : Fin (k + 1) → E) :
    sullivanVolume k x = sSup {d : ℝ | ∃ φ : Fin k → StrongDual ℝ E,
      (∀ i, ‖φ i‖ ≤ 1) ∧ d = (sullivanMatrix k φ x).det} := by rfl

private lemma nonempty_sullivanVolume_set (k : ℕ) (x : Fin (k + 1) → E) :
    {d : ℝ | ∃ φ : Fin k → StrongDual ℝ E,
      (∀ i, ‖φ i‖ ≤ 1) ∧ d = (sullivanMatrix k φ x).det}.Nonempty :=
  ⟨(sullivanMatrix k 0 x).det, 0, fun _ ↦ by simp, rfl⟩

/-- The defining determinant set of `sullivanVolume k x` is bounded above for every tuple
$x : \mathrm{Fin}\,(k + 1) \to E$. -/
theorem bddAbove_sullivanVolume_set (k : ℕ) (x : Fin (k + 1) → E) :
    BddAbove {d : ℝ | ∃ φ : Fin k → StrongDual ℝ E,
      (∀ i, ‖φ i‖ ≤ 1) ∧ d = (sullivanMatrix k φ x).det} := by
  let M : ℝ := max 1 (∑ j : Fin (k + 1), ‖x j‖)
  have hx_le (j : Fin (k + 1)) : ‖x j‖ ≤ M :=
    (Finset.single_le_sum (fun m _ ↦ norm_nonneg (x m)) (Finset.mem_univ j)).trans
      (le_max_right _ _)
  refine ⟨∑ _σ : Equiv.Perm (Fin (k + 1)), M ^ (k + 1), fun d ⟨φ, hφ, hd⟩ ↦ hd ▸ ?_⟩
  have hentry (i j : Fin (k + 1)) : |sullivanMatrix k φ x i j| ≤ M :=
    Fin.cases (by rw [sullivanMatrix_zero, abs_one]; exact le_max_left _ _) (fun i' ↦
      ((by simp [Real.norm_eq_abs] : |sullivanMatrix k φ x i'.succ j| = ‖φ i' (x j)‖).trans_le
        ((φ i').le_opNorm (x j))).trans
        ((mul_le_mul (hφ i') (hx_le j) (norm_nonneg _) zero_le_one).trans_eq (one_mul M))) i
  calc
    (sullivanMatrix k φ x).det ≤ |(sullivanMatrix k φ x).det| := le_abs_self _
    _ ≤ ∑ σ : Equiv.Perm (Fin (k + 1)),
          |Equiv.Perm.sign σ • ∏ i : Fin (k + 1), sullivanMatrix k φ x (σ i) i| := by
        rw [Matrix.det_apply]; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin (k + 1)), ∏ i : Fin (k + 1), |sullivanMatrix k φ x (σ i) i| :=
        Finset.sum_congr rfl fun σ _ ↦ by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1 <;>
            [simp [h1, Finset.abs_prod]; simp [hm1, Finset.abs_prod]]
    _ ≤ ∑ _σ : Equiv.Perm (Fin (k + 1)), M ^ (k + 1) :=
        Finset.sum_le_sum fun σ _ ↦ (by gcongr with i; exact hentry (σ i) i :
          ∏ i : Fin (k + 1), |sullivanMatrix k φ x (σ i) i| ≤ ∏ _i : Fin (k + 1), M).trans_eq
          (by simp)

/-- For every $k \ge 1$ and $x : \mathrm{Fin}\,(k + 1) \to E$, Sullivan's $k$-volume is
nonnegative (witnessed by $\varphi = 0$). -/
theorem sullivanVolume_nonneg {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → E) :
    0 ≤ sullivanVolume k x := by
  rw [sullivanVolume_def]
  have hdet0 : (sullivanMatrix k 0 x).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (⟨0, hk⟩ : Fin k).succ fun j ↦ by
      rw [sullivanMatrix_succ]; simp
  exact le_csSup (bddAbove_sullivanVolume_set k x) ⟨0, fun _ ↦ by simp, hdet0.symm⟩

/-- For $k = 1$, Sullivan's $1$-volume of a pair $x : \mathrm{Fin}\,2 \to E$ equals
$\|x_1 - x_0\|$. -/
theorem sullivanVolume_one_eq (x : Fin 2 → E) : sullivanVolume 1 x = ‖x 1 - x 0‖ := by
  rw [sullivanVolume_def]
  have hdet (φ : Fin 1 → StrongDual ℝ E) : (sullivanMatrix 1 φ x).det = φ 0 (x 1 - x 0) := by
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [Matrix.det_fin_two, h1, sullivanMatrix_zero, sullivanMatrix_zero, sullivanMatrix_succ,
      sullivanMatrix_succ, map_sub]; ring
  refine le_antisymm (csSup_le (nonempty_sullivanVolume_set 1 x) fun d ⟨φ, hφ, hd⟩ ↦ ?_) ?_
  · rw [hd, hdet φ]
    exact ((Real.norm_eq_abs _ ▸ le_abs_self _).trans ((φ 0).le_opNorm _)).trans
      ((mul_le_mul_of_nonneg_right (hφ 0) (norm_nonneg _)).trans_eq (one_mul _))
  · obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (x 1 - x 0)
    refine le_csSup (bddAbove_sullivanVolume_set 1 x) ⟨fun _ ↦ g, fun _ ↦ hg_norm, ?_⟩
    rw [hdet]; simpa using hg_eq.symm

/-- For $k = 1$, Sullivan's $1$-volume on `![x₀, x₁]` equals $\|x_1 - x_0\|$. -/
@[simp]
theorem sullivanVolume_one_pair (x₀ x₁ : E) : sullivanVolume 1 ![x₀, x₁] = ‖x₁ - x₀‖ := by
  simpa using sullivanVolume_one_eq ![x₀, x₁]

end Seminormed

/-- Sullivan's $k$-uniform rotundity ($k$-UR): for every $\varepsilon > 0$ there exists
$\delta > 0$ such that any tuple $x : \mathrm{Fin}\,(k + 1) \to E$ of unit vectors with
$V(x_0, \dots, x_k) \ge \varepsilon$ satisfies $\|(k + 1)^{-1} \sum_i x_i\| \le 1 - \delta$. -/
def IsKUniformlyRotund (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : Fin (k + 1) → E,
    (∀ i, ‖x i‖ = 1) → ε ≤ sullivanVolume k x → ‖(k + 1 : ℝ)⁻¹ • ∑ i, x i‖ ≤ 1 - δ

/-- Definitional equality for `IsKUniformlyRotund`. -/
theorem isKUniformlyRotund_def (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsKUniformlyRotund k E =
      (∀ ε > 0, ∃ δ > 0, ∀ x : Fin (k + 1) → E,
        (∀ i, ‖x i‖ = 1) → ε ≤ sullivanVolume k x → ‖(k + 1 : ℝ)⁻¹ • ∑ i, x i‖ ≤ 1 - δ) := by rfl

/-- Unfolding equivalence for `IsKUniformlyRotund`. -/
@[simp, grind =]
theorem isKUniformlyRotund_iff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsKUniformlyRotund k E ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : Fin (k + 1) → E,
        (∀ i, ‖x i‖ = 1) → ε ≤ sullivanVolume k x → ‖(k + 1 : ℝ)⁻¹ • ∑ i, x i‖ ≤ 1 - δ := by rfl

/-- Equivalence between $1$-uniform rotundity and classical uniform convexity: a real normed space
is $1$-uniformly rotund if and only if it is uniformly convex. -/
theorem isKUniformlyRotund_one_iff_uniformConvexSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsKUniformlyRotund 1 E ↔ UniformConvexSpace E := by
  rw [isKUniformlyRotund_iff, uniformConvexSpace_iff_sphere_midpoint]
  have h12 : (((1 : ℕ) : ℝ) + 1)⁻¹ = (1 / 2 : ℝ) := by norm_num
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y hx hy hxy
    have htuple := h ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
      (by rw [sullivanVolume_one_pair, norm_sub_rev]; exact hxy)
    rwa [Fin.sum_univ_two, h12] at htuple
  · intro h x hx hvol
    rw [sullivanVolume_one_eq, norm_sub_rev] at hvol
    rw [Fin.sum_univ_two, h12]; exact h (x 0) (x 1) (hx 0) (hx 1) hvol

end SullivanKUniformRotundity

/-! ### Fixed point property, Dotson's theorem, normal structure, and Bruck's theorem -/

section FixedPointPropertyAndBruck

/-- A real normed space $E$ has the fixed point property ($\mathsf{FPP}$) if every nonexpansive
self-map $g : C \to C$ of a nonempty, bounded, closed, convex subset $C \subseteq E$ admits at
least one fixed point in $C$. -/
def HasFixedPointProperty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ⦃C : Set E⦄, C.Nonempty → IsBounded C → IsClosed C → Convex ℝ C →
    ∀ ⦃g : E → E⦄, MapsTo g C C → IsNonexpansiveOn C g → (fixedPointsOn C g).Nonempty

/-- Definitional equality for `HasFixedPointProperty`. -/
theorem hasFixedPointProperty_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasFixedPointProperty E =
      (∀ ⦃C : Set E⦄, C.Nonempty → IsBounded C → IsClosed C → Convex ℝ C →
        ∀ ⦃g : E → E⦄, MapsTo g C C → IsNonexpansiveOn C g →
          (fixedPointsOn C g).Nonempty) := by rfl

/-- Unfolding equivalence for `HasFixedPointProperty`. -/
@[simp, grind =]
theorem hasFixedPointProperty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasFixedPointProperty E ↔
      ∀ ⦃C : Set E⦄, C.Nonempty → IsBounded C → IsClosed C → Convex ℝ C →
        ∀ ⦃g : E → E⦄, MapsTo g C C → IsNonexpansiveOn C g →
          (fixedPointsOn C g).Nonempty := by rfl

/-- Browder–Göhde–Kirk theorem: every uniformly convex real Banach space enjoys
`HasFixedPointProperty`. -/
theorem UniformConvexSpace.hasFixedPointProperty (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E] : HasFixedPointProperty E :=
  hasFixedPointProperty_iff.mpr fun _ hCne hCbdd hCcl hCconv _ hMaps hg ↦
    hg.nonempty_fixedPointsOn hCne hCbdd hCcl hCconv hMaps

/-- Schauder–Brouwer consequence: every finite-dimensional real normed space enjoys
`HasFixedPointProperty`. -/
theorem FiniteDimensional.hasFixedPointProperty (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : HasFixedPointProperty E := by
  rw [hasFixedPointProperty_iff]; intro C hCne hCbdd hCcl hCconv g hMaps hg
  have hKcpt : IsCompact (closure (g '' C)) :=
    (Metric.isCompact_of_isClosed_isBounded hCcl hCbdd).of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.mpr hMaps) hCcl)
  obtain ⟨x, hxC, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn hCcl hCconv hCne
    hg.continuousOn hMaps hKcpt
  exact ⟨x, mem_fixedPointsOn_iff.mpr ⟨hxC, hfix⟩⟩

/-- Any map quasi-nonexpansive on $C$ (without assuming global continuity on $C$) is continuous
within $C$ at every fixed point $p \in C \cap \mathrm{Fix}(g)$. -/
theorem continuousWithinAt_of_isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E] {C : Set E}
    {g : E → E} (hg : IsQuasiNonexpansiveOn C g) {p : E} (hp : p ∈ fixedPointsOn C g) :
    ContinuousWithinAt g C p := by
  rw [Metric.continuousWithinAt_iff]
  refine fun ε hε ↦ ⟨ε, hε, fun x hxC hxp ↦ ?_⟩
  rw [dist_eq_norm, (mem_fixedPointsOn_iff.mp hp).2]; rw [dist_eq_norm] at hxp
  exact ((isQuasiNonexpansiveOn_iff.mp hg).2 hxC hp).trans_lt hxp

/-- Any map quasi-nonexpansive on $C$ is continuous on $C \cap \mathrm{Fix}(g)$. -/
theorem continuousOn_fixedPointsOn_of_isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {g : E → E} (hg : IsQuasiNonexpansiveOn C g) :
    ContinuousOn g (fixedPointsOn C g) :=
  fun _ hp ↦ (continuousWithinAt_of_isQuasiNonexpansiveOn hg hp).mono (fixedPointsOn_subset C g)

/-- Without assuming continuity of $g$, if $C \subseteq E$ is norm-closed and $g$ is
quasi-nonexpansive on $C$, then $C \cap \mathrm{Fix}(g)$ is norm-closed in $E$. -/
theorem isClosed_fixedPointsOn_of_isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    {C : Set E} (hCcl : IsClosed C) {g : E → E} (hg : IsQuasiNonexpansiveOn C g) :
    IsClosed (fixedPointsOn C g) := by
  refine IsSeqClosed.isClosed fun u p hu hlim ↦ ?_
  have hpC : p ∈ C :=
    hCcl.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (mem_fixedPointsOn_iff.mp (hu n)).1)
  have hgp_zero : Tendsto (fun n ↦ ‖u n - g p‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_sub_rev (u n) (g p), norm_sub_rev (u n) p]
      exact (isQuasiNonexpansiveOn_iff.mp hg).2 hpC (hu n))
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  exact mem_fixedPointsOn_iff.mpr
    ⟨hpC, tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr hgp_zero) hlim⟩

/-- Dotson's theorem on fixed-point sets of quasi-nonexpansive maps: in a strictly convex real
normed space $E$, for any norm-closed convex subset $C \subseteq E$ and quasi-nonexpansive map
$g : E \to E$ on $C$, the fixed-point locus $C \cap \mathrm{Fix}(g)$ is nonempty, closed, and
convex, and $g$ is continuous within $C$ at every $p \in C \cap \mathrm{Fix}(g)$. -/
theorem dotson_fixedPointsOn_of_isQuasiNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {C : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {g : E → E} (hg : IsQuasiNonexpansiveOn C g) :
    (fixedPointsOn C g).Nonempty ∧ IsClosed (fixedPointsOn C g) ∧
      Convex ℝ (fixedPointsOn C g) ∧ ∀ p ∈ fixedPointsOn C g, ContinuousWithinAt g C p :=
  ⟨(isQuasiNonexpansiveOn_iff.mp hg).1, isClosed_fixedPointsOn_of_isQuasiNonexpansiveOn hCcl hg,
    hg.convex_fixedPointsOn hCconv, fun _ hp ↦ continuousWithinAt_of_isQuasiNonexpansiveOn hg hp⟩

/-- Brodskii–Milman normal structure: every bounded, closed, convex subset $C \subseteq E$ of
positive diameter contains a non-diametral point $x \in C$ with
$\sup_{y \in C} \mathrm{dist}(x, y) < \mathrm{diam}(C)$. -/
def HasNormalStructure (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ⦃C : Set E⦄, IsBounded C → IsClosed C → Convex ℝ C → 0 < diam C →
    ∃ x ∈ C, sSup ((fun y ↦ dist x y) '' C) < diam C

/-- Definitional equality for `HasNormalStructure`. -/
theorem hasNormalStructure_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasNormalStructure E =
      (∀ ⦃C : Set E⦄, IsBounded C → IsClosed C → Convex ℝ C → 0 < diam C →
        ∃ x ∈ C, sSup ((fun y ↦ dist x y) '' C) < diam C) := by rfl

/-- Unfolding equivalence for `HasNormalStructure`. -/
@[simp, grind =]
theorem hasNormalStructure_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasNormalStructure E ↔
      ∀ ⦃C : Set E⦄, IsBounded C → IsClosed C → Convex ℝ C → 0 < diam C →
        ∃ x ∈ C, sSup ((fun y ↦ dist x y) '' C) < diam C := by rfl

private noncomputable def bmTuple {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E)
    (nextPt : E → E) : (n : ℕ) → Fin (n + 1) → E
  | 0 => fun _ ↦ x₀
  | n + 1 => Fin.snoc (bmTuple x₀ nextPt n)
      (nextPt (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), bmTuple x₀ nextPt n i))

private lemma bmTuple_eq_last {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) (nextPt : E → E) :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      bmTuple x₀ nextPt n i = bmTuple x₀ nextPt i.1 (Fin.last i.1)
  | 0, ⟨i, hi⟩ => by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl
  | n + 1, i => Fin.lastCases (by rfl) (fun j ↦ by
      simpa [bmTuple, Fin.snoc_castSucc, Fin.val_castSucc] using bmTuple_eq_last x₀ nextPt n j) i

/-- Brodskii–Milman theorem for finite-dimensional normed spaces: every finite-dimensional real
normed space has normal structure. -/
theorem FiniteDimensional.hasNormalStructure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : HasNormalStructure E := by
  rw [hasNormalStructure_iff]
  intro C hCbdd hCcl hCconv hd
  have hCne : C.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, diam_empty] at hd; exact lt_irrefl 0 hd
  by_contra! hall_diam
  set d : ℝ := diam C
  have hCcpt : IsCompact C := Metric.isCompact_of_isClosed_isBounded hCcl hCbdd
  have hrad_eq : ∀ z ∈ C, sSup ((fun y ↦ dist z y) '' C) = d := fun z hzC ↦
    le_antisymm (csSup_le (hCne.image _) fun _ ⟨y, hyC, h⟩ ↦ h ▸ dist_le_diam_of_mem hCbdd hzC hyC)
      (hall_diam z hzC)
  have hex_max : ∀ z ∈ C, ∃ w ∈ C, dist z w = d := fun z hzC ↦ by
    obtain ⟨w, hwC, hwmax⟩ :=
      hCcpt.exists_isMaxOn hCne (continuous_const.dist continuous_id).continuousOn
    refine ⟨w, hwC, le_antisymm (dist_le_diam_of_mem hCbdd hzC hwC) ?_⟩
    rw [← hrad_eq z hzC]
    exact csSup_le (hCne.image _) fun _ ⟨y, hyC, hyeq⟩ ↦ hyeq ▸ isMaxOn_iff.mp hwmax y hyC
  classical
  rcases hCne with ⟨x₀, hx₀C⟩
  let nextPt : E → E := fun z ↦ if hz : z ∈ C then (hex_max z hz).choose else x₀
  have hnext_mem : ∀ z ∈ C, nextPt z ∈ C := fun z hz ↦ by
    simpa [nextPt, hz] using (hex_max z hz).choose_spec.1
  have hnext_dist : ∀ z ∈ C, dist z (nextPt z) = d := fun z hz ↦ by
    simpa [nextPt, hz] using (hex_max z hz).choose_spec.2
  let seq : ℕ → E := fun n ↦ bmTuple x₀ nextPt n (Fin.last n)
  have hseq_succ (n : ℕ) :
      seq (n + 1) = nextPt (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (n + 1), seq j.1) := by
    change bmTuple x₀ nextPt (n + 1) (Fin.last (n + 1)) = _
    rw [bmTuple, Fin.snoc_last]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ bmTuple_eq_last x₀ nextPt n j
  have havg_mem (n : ℕ) (hprev : ∀ j : Fin (n + 1), seq j.1 ∈ C) :
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (n + 1), seq j.1 ∈ C := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Finset.smul_sum]
    refine hCconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) ?_ fun j _ ↦ hprev j
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hseq_mem (n : ℕ) : seq n ∈ C := by
    induction n using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | n
      · exact hx₀C
      · rw [hseq_succ]; exact hnext_mem _ (havg_mem n fun j ↦ ih j.1 j.2)
  have hseq_dist : ∀ ⦃i m : ℕ⦄, i < m → dist (seq m) (seq i) = d := by
    intro i m him; rcases m with _ | n; · omega
    set b : E := ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (n + 1), seq j.1
    have hdist_b : ‖seq (n + 1) - b‖ = d := by
      rw [← dist_eq_norm, dist_comm, hseq_succ]
      exact hnext_dist b (havg_mem n fun j ↦ hseq_mem j.1)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiff_eq :
        seq (n + 1) - b = ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (n + 1), (seq (n + 1) - seq j.1) := by
      dsimp [b]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ (n + 1), smul_sub, inv_smul_smul₀ hn_pos.ne']
    have hsum_ge : ((n + 1 : ℕ) : ℝ) * d ≤ ∑ j : Fin (n + 1), dist (seq (n + 1)) (seq j.1) := by
      have h1 : d ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), ‖seq (n + 1) - seq j.1‖ := by
        rw [← hdist_b, hdiff_eq, norm_smul_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        gcongr; exact norm_sum_le _ _
      simpa [dist_eq_norm] using (le_inv_mul_iff₀ hn_pos).mp h1
    have hsum_le : ∑ j : Fin (n + 1), dist (seq (n + 1)) (seq j.1) ≤ ∑ _j : Fin (n + 1), d :=
      Finset.sum_le_sum fun j _ ↦ dist_le_diam_of_mem hCbdd (hseq_mem (n + 1)) (hseq_mem j.1)
    have hsum_eq : (∑ j : Fin (n + 1), dist (seq (n + 1)) (seq j.1)) = ∑ _j : Fin (n + 1), d :=
      le_antisymm hsum_le (by rwa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    exact ((Finset.sum_eq_sum_iff_of_le fun j _ ↦
      dist_le_diam_of_mem hCbdd (hseq_mem (n + 1)) (hseq_mem j.1)).mp hsum_eq) ⟨i, him⟩
      (Finset.mem_univ _)
  obtain ⟨_, -, φ, hφ, hlim⟩ := hCcpt.isSeqCompact hseq_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq d hd
  exact (hN (N + 1) (by omega) N le_rfl).ne (hseq_dist (hφ (Nat.lt_succ_self N)))

/-- Counterexample on $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`) showing that local weak compactness,
normal structure, and `HasFixedPointProperty` do not force the fixed-point set of a nonexpansive
self-map of a nonempty bounded closed convex set to be convex without strict convexity: for
$C = [-1, 1]^2$ and $g(x_0, x_1) = (|x_1|, x_1)$, $(1, 1)$ and $(1, -1)$ are fixed while $(1, 0)$
is not. -/
theorem exists_counterexample_prop_key_2_not_convex :
    IsLocallyWeaklyCompact (Fin 2 → ℝ) ∧ HasNormalStructure (Fin 2 → ℝ) ∧
      HasFixedPointProperty (Fin 2 → ℝ) ∧
      ∃ (C : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
        C.Nonempty ∧ IsBounded C ∧ IsClosed C ∧ Convex ℝ C ∧
          MapsTo g C C ∧ IsNonexpansiveOn C g ∧ ¬ Convex ℝ (fixedPointsOn C g) := by
  refine ⟨FiniteDimensional.isLocallyWeaklyCompact (Fin 2 → ℝ),
    FiniteDimensional.hasNormalStructure (Fin 2 → ℝ),
    FiniteDimensional.hasFixedPointProperty (Fin 2 → ℝ), ?_⟩
  let C : Set (Fin 2 → ℝ) := Set.pi univ fun _ ↦ Icc (-1 : ℝ) 1
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![|x 1|, x 1]
  have hC_eq : C = closedBall (0 : Fin 2 → ℝ) 1 := by
    ext x; simp only [C, mem_univ_pi, mem_Icc, mem_closedBall_zero_iff,
      pi_norm_le_iff_of_nonneg (zero_le_one' ℝ), Real.norm_eq_abs, abs_le]
  refine ⟨C, g, hC_eq ▸ nonempty_closedBall.mpr zero_le_one, hC_eq ▸ isBounded_closedBall,
    hC_eq ▸ isClosed_closedBall, hC_eq ▸ convex_closedBall 0 1, ?_, ?_, ?_⟩
  · intro x hx
    rw [hC_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)] at hx ⊢
    exact Fin.forall_fin_two.mpr ⟨by simpa [g, Real.norm_eq_abs] using hx 1, hx 1⟩
  · rw [isNonexpansiveOn_iff]; intro x _ y _
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))]
    refine Fin.forall_fin_two.mpr ⟨?_, norm_le_pi_norm (x - y) 1⟩
    calc
      ‖(g x - g y) 0‖ = |(|x 1| - |y 1|)| := by simp [g, Real.norm_eq_abs]
      _ ≤ |x 1 - y 1| := abs_abs_sub_abs_le_abs_sub (x 1) (y 1)
      _ = ‖(x - y) 1‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) 1
  · intro hconv
    let p₁ : Fin 2 → ℝ := ![1, 1]; let p₂ : Fin 2 → ℝ := ![1, -1]
    have hp₁ : p₁ ∈ fixedPointsOn C g := mem_fixedPointsOn_iff.mpr
      ⟨by rw [hC_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)]
          exact Fin.forall_fin_two.mpr ⟨by simp [p₁], by simp [p₁]⟩,
       by ext i; fin_cases i <;> simp [g, p₁]⟩
    have hp₂ : p₂ ∈ fixedPointsOn C g := mem_fixedPointsOn_iff.mpr
      ⟨by rw [hC_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)]
          exact Fin.forall_fin_two.mpr ⟨by simp [p₂], by simp [p₂]⟩,
       by ext i; fin_cases i <;> simp [g, p₂]⟩
    have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ ∈ fixedPointsOn C g :=
      hconv hp₁ hp₂ (by positivity) (by positivity) (by norm_num)
    have hfix0 := congrFun (mem_fixedPointsOn_iff.mp hmid).2 0
    simp [g, p₁, p₂] at hfix0; norm_num at hfix0

/-- For $k = 1$, every real $1$-uniformly rotund Banach space is strictly convex, reflexive,
locally weakly compact, and enjoys `HasFixedPointProperty`. -/
theorem isKUniformlyRotund_one_properties (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : IsKUniformlyRotund 1 E) :
    StrictConvexSpace ℝ E ∧ IsLocallyWeaklyCompact E ∧
      Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧ HasFixedPointProperty E := by
  have hUC : UniformConvexSpace E := (isKUniformlyRotund_one_iff_uniformConvexSpace E).mp h
  exact ⟨inferInstance, UniformConvexSpace.isLocallyWeaklyCompact E,
    (isLocallyWeaklyCompact_iff_reflexive E).mp (UniformConvexSpace.isLocallyWeaklyCompact E),
    UniformConvexSpace.hasFixedPointProperty E⟩

/-- The plane $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`) is $2$-uniformly rotund (`IsKUniformlyRotund 2`).
-/
theorem fin_two_isKUniformlyRotund_two : IsKUniformlyRotund 2 (Fin 2 → ℝ) := by
  rw [isKUniformlyRotund_iff]
  intro ε hε
  let δ : ℝ := min (ε / 100) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eps : 63 * δ < ε := by
    have h1 : δ ≤ ε / 100 := min_le_left _ _
    linarith
  refine ⟨δ, hδ, fun x hx hvol ↦ ?_⟩
  by_contra! hgt
  have hnorm_ge : ¬ ‖((2 : ℕ) + 1 : ℝ)⁻¹ • ∑ i, x i‖ ≤ 1 - δ := not_le.mpr hgt
  rw [pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1 - δ)] at hnorm_ge
  push Not at hnorm_ge
  obtain ⟨j₀, hj₀⟩ := hnorm_ge
  let j₁ : Fin 2 := 1 - j₀
  let e : Fin 2 → (Fin 2 → ℝ) := fun j i ↦ if i = j then 1 else 0
  have he_norm (j : Fin 2) : ‖e j‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · by_cases hi : i = j <;> simp [e, hi]
    · simpa [e] using norm_le_pi_norm (e j) j
  have hj_eq (v : Fin 2 → ℝ) : v = (v j₀) • e j₀ + (v j₁) • e j₁ := by
    ext j
    fin_cases j₀ <;> fin_cases j <;> simp [e, j₁]
  have hx_bd (i : Fin 3) (j : Fin 2) : |x i j| ≤ 1 := by
    simpa [Real.norm_eq_abs, hx i] using (norm_le_pi_norm (x i) j).trans_eq (hx i)
  have hj₀_abs : 1 - δ < |((x 0 j₀ + x 1 j₀ + x 2 j₀) / 3)| := by
    have heval : (((2 : ℕ) + 1 : ℝ)⁻¹ • ∑ i, x i) j₀ = (x 0 j₀ + x 1 j₀ + x 2 j₀) / 3 := by
      rw [Pi.smul_apply, Finset.sum_apply, Fin.sum_univ_three, smul_eq_mul]
      ring
    rwa [← heval, ← Real.norm_eq_abs]
  have hσ_ex : ∃ σ : ℝ, ∀ i : Fin 3, |x i j₀ - σ| ≤ 3 * δ := by
    have h0 := abs_le.mp (hx_bd 0 j₀)
    have h1 := abs_le.mp (hx_bd 1 j₀)
    have h2 := abs_le.mp (hx_bd 2 j₀)
    rcases lt_abs.mp hj₀_abs with hpos | hneg
    · have h123 : |x 0 j₀ - 1| ≤ 3 * δ ∧ |x 1 j₀ - 1| ≤ 3 * δ ∧ |x 2 j₀ - 1| ≤ 3 * δ :=
        ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      refine ⟨1, fun i ↦ ?_⟩
      fin_cases i
      · exact h123.1
      · exact h123.2.1
      · exact h123.2.2
    · have h123 : |x 0 j₀ - (-1)| ≤ 3 * δ ∧ |x 1 j₀ - (-1)| ≤ 3 * δ ∧
          |x 2 j₀ - (-1)| ≤ 3 * δ :=
        ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      refine ⟨-1, fun i ↦ ?_⟩
      fin_cases i
      · exact h123.1
      · exact h123.2.1
      · exact h123.2.2
  rcases hσ_ex with ⟨σ, hσ⟩
  let z : Fin 2 → ℝ := σ • e j₀
  let u : Fin 3 → (Fin 2 → ℝ) := fun i ↦ (x i j₀ - σ) • e j₀
  let c : Fin 3 → ℝ := fun i ↦ x i j₁
  have hx_eq (i : Fin 3) : x i = z + u i + (c i) • e j₁ := by
    dsimp [z, u, c]
    rw [← add_smul, add_sub_cancel]
    exact hj_eq (x i)
  have hu_norm (i : Fin 3) : ‖u i‖ ≤ 3 * δ := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, he_norm j₀, mul_one]
    exact hσ i
  have h6 {p q : Fin 3 → ℝ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
      (hp : ∀ i, |p i| ≤ M) (hq : ∀ i, |q i| ≤ N) :
      |p 1 * q 2 - p 2 * q 1 - p 0 * q 2 + p 2 * q 0 + p 0 * q 1 - p 1 * q 0| ≤ 6 * (M * N) := by
    have hterm (i j : Fin 3) : |p i * q j| ≤ M * N := by
      rw [abs_mul]; exact mul_le_mul (hp i) (hq j) (abs_nonneg _) hM
    calc
      |p 1 * q 2 - p 2 * q 1 - p 0 * q 2 + p 2 * q 0 + p 0 * q 1 - p 1 * q 0|
        ≤ |p 1 * q 2| + |p 2 * q 1| + |p 0 * q 2| + |p 2 * q 0| + |p 0 * q 1| + |p 1 * q 0| := by
          linarith [abs_sub (p 1 * q 2 - p 2 * q 1 - p 0 * q 2 + p 2 * q 0 + p 0 * q 1)
            (p 1 * q 0),
            abs_add_le (p 1 * q 2 - p 2 * q 1 - p 0 * q 2 + p 2 * q 0) (p 0 * q 1),
            abs_add_le (p 1 * q 2 - p 2 * q 1 - p 0 * q 2) (p 2 * q 0),
            abs_sub (p 1 * q 2 - p 2 * q 1) (p 0 * q 2),
            abs_sub (p 1 * q 2) (p 2 * q 1)]
      _ ≤ M * N + M * N + M * N + M * N + M * N + M * N := by
          gcongr <;> exact hterm _ _
      _ = 6 * (M * N) := by ring
  have hvol_le : sullivanVolume 2 x ≤ 63 * δ := by
    rw [sullivanVolume_def]
    refine csSup_le (nonempty_sullivanVolume_set 2 x) fun d ⟨φ, hφ, hd⟩ ↦ hd ▸ ?_
    let a : Fin 3 → ℝ := fun i ↦ φ 0 (u i)
    let b : Fin 3 → ℝ := fun i ↦ φ 1 (u i)
    let α : ℝ := φ 0 (e j₁)
    let β : ℝ := φ 1 (e j₁)
    have ha_le (i : Fin 3) : |a i| ≤ 3 * δ :=
      ((Real.norm_eq_abs _).symm.trans_le ((φ 0).le_opNorm (u i))).trans
        ((mul_le_mul (hφ 0) (hu_norm i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hb_le (i : Fin 3) : |b i| ≤ 3 * δ :=
      ((Real.norm_eq_abs _).symm.trans_le ((φ 1).le_opNorm (u i))).trans
        ((mul_le_mul (hφ 1) (hu_norm i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hα_le : |α| ≤ 1 :=
      ((Real.norm_eq_abs _).symm.trans_le ((φ 0).le_opNorm (e j₁))).trans
        ((mul_le_mul (hφ 0) (he_norm j₁).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hβ_le : |β| ≤ 1 :=
      ((Real.norm_eq_abs _).symm.trans_le ((φ 1).le_opNorm (e j₁))).trans
        ((mul_le_mul (hφ 1) (he_norm j₁).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hdet : (sullivanMatrix 2 φ x).det =
        (a 1 * b 2 - a 2 * b 1 - a 0 * b 2 + a 2 * b 0 + a 0 * b 1 - a 1 * b 0) +
        β * (a 1 * c 2 - a 2 * c 1 - a 0 * c 2 + a 2 * c 0 + a 0 * c 1 - a 1 * c 0) +
        α * (c 1 * b 2 - c 2 * b 1 - c 0 * b 2 + c 2 * b 0 + c 0 * b 1 - c 1 * b 0) := by
      rw [Matrix.det_fin_three]
      have h1 (j : Fin 3) : sullivanMatrix 2 φ x 1 j = φ 0 z + a j + c j * α := by
        have : (1 : Fin 3) = (0 : Fin 2).succ := rfl
        rw [this, sullivanMatrix_succ, hx_eq j]
        simp only [map_add, map_smul, smul_eq_mul]
        rfl
      have h2 (j : Fin 3) : sullivanMatrix 2 φ x 2 j = φ 1 z + b j + c j * β := by
        have : (2 : Fin 3) = (1 : Fin 2).succ := rfl
        rw [this, sullivanMatrix_succ, hx_eq j]
        simp only [map_add, map_smul, smul_eq_mul]
        rfl
      simp only [sullivanMatrix_zero, h1, h2]
      ring
    have ht1 : |a 1 * b 2 - a 2 * b 1 - a 0 * b 2 + a 2 * b 0 + a 0 * b 1 - a 1 * b 0| ≤
        27 * δ := by
      have hbd := h6 (by positivity : 0 ≤ 3 * δ) (by positivity : 0 ≤ 3 * δ) ha_le hb_le
      nlinarith
    have ht2 : |β * (a 1 * c 2 - a 2 * c 1 - a 0 * c 2 + a 2 * c 0 + a 0 * c 1 - a 1 * c 0)| ≤
        18 * δ := by
      rw [abs_mul]
      have hbd := h6 (by positivity : 0 ≤ 3 * δ) zero_le_one ha_le fun i ↦ hx_bd i j₁
      calc
        |β| * |a 1 * c 2 - a 2 * c 1 - a 0 * c 2 + a 2 * c 0 + a 0 * c 1 - a 1 * c 0|
          ≤ 1 * (6 * (3 * δ * 1)) := mul_le_mul hβ_le hbd (abs_nonneg _) zero_le_one
        _ = 18 * δ := by ring
    have ht3 : |α * (c 1 * b 2 - c 2 * b 1 - c 0 * b 2 + c 2 * b 0 + c 0 * b 1 - c 1 * b 0)| ≤
        18 * δ := by
      rw [abs_mul]
      have hbd := h6 zero_le_one (by positivity : 0 ≤ 3 * δ) (fun i ↦ hx_bd i j₁) hb_le
      calc
        |α| * |c 1 * b 2 - c 2 * b 1 - c 0 * b 2 + c 2 * b 0 + c 0 * b 1 - c 1 * b 0|
          ≤ 1 * (6 * (1 * (3 * δ))) := mul_le_mul hα_le hbd (abs_nonneg _) zero_le_one
        _ = 18 * δ := by ring
    rw [hdet]
    linarith [le_abs_self
      (a 1 * b 2 - a 2 * b 1 - a 0 * b 2 + a 2 * b 0 + a 0 * b 1 - a 1 * b 0),
      le_abs_self (β * (a 1 * c 2 - a 2 * c 1 - a 0 * c 2 + a 2 * c 0 + a 0 * c 1 - a 1 * c 0)),
      le_abs_self (α * (c 1 * b 2 - c 2 * b 1 - c 0 * b 2 + c 2 * b 0 + c 0 * b 1 - c 1 * b 0))]
  linarith

/-- The plane $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`) is not strictly convex. -/
theorem not_strictConvexSpace_fin_two : ¬ StrictConvexSpace ℝ (Fin 2 → ℝ) := by
  rw [NormedSpace.strictConvexSpace_iff_forall_norm_add_eq_two]
  intro hSC
  let u : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![1, -1]
  have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (Fin.forall_fin_two.mpr ⟨by simp [u], by simp [u]⟩)
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (Fin.forall_fin_two.mpr ⟨by simp [v], by simp [v]⟩)
  have huv : ‖u + v‖ = 2 := by
    have hsum : u + v = ![2, 0] := by ext i; fin_cases i <;> simp [u, v]; norm_num
    rw [hsum]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)) ?_
    simpa using norm_le_pi_norm (![2, 0] : Fin 2 → ℝ) 0
  have heq := congrFun (hSC hu hv huv) 1
  simp [u, v] at heq
  norm_num at heq

/-- Counterexample for $k = 2$ showing that $k$-uniformly rotund Banach spaces need not be
strictly convex: $\mathbb{R}^2_\infty$ (`Fin 2 → ℝ`) is $2$-uniformly rotund, locally weakly
compact (reflexive), and enjoys `HasFixedPointProperty`, yet is not strictly convex. -/
theorem exists_isKUniformlyRotund_two_not_strictConvexSpace :
    IsKUniformlyRotund 2 (Fin 2 → ℝ) ∧ IsLocallyWeaklyCompact (Fin 2 → ℝ) ∧
      HasFixedPointProperty (Fin 2 → ℝ) ∧ ¬ StrictConvexSpace ℝ (Fin 2 → ℝ) :=
  ⟨fin_two_isKUniformlyRotund_two, FiniteDimensional.isLocallyWeaklyCompact (Fin 2 → ℝ),
    FiniteDimensional.hasFixedPointProperty (Fin 2 → ℝ), not_strictConvexSpace_fin_two⟩

section BruckRetract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strict-convexity fixed-point locus theorem: in a strictly convex real normed space satisfying
`HasFixedPointProperty`, the fixed-point set of any nonexpansive self-map of a nonempty, bounded,
closed, convex subset $C$ is nonempty, closed, and convex. -/
theorem HasFixedPointProperty.fixedPointsOn_nonempty_isClosed_convex [StrictConvexSpace ℝ E]
    (hFPP : HasFixedPointProperty E) {C : Set E} (hCne : C.Nonempty) (hCbdd : IsBounded C)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {g : E → E} (hMaps : MapsTo g C C)
    (hg : IsNonexpansiveOn C g) :
    (fixedPointsOn C g).Nonempty ∧ IsClosed (fixedPointsOn C g) ∧ Convex ℝ (fixedPointsOn C g) :=
  ⟨(hasFixedPointProperty_iff.mp hFPP) hCne hCbdd hCcl hCconv hMaps hg,
    hg.isClosed_fixedPointsOn hCcl, hg.convex_fixedPointsOn hCconv⟩

private lemma norm_le_iff_forall_dual_le {v : E} {c : ℝ} :
    ‖v‖ ≤ c ↔ ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → |φ v| ≤ c := by
  refine ⟨fun hv φ hφ ↦ ?_, fun h ↦ ?_⟩
  · exact ((Real.norm_eq_abs _).symm.trans_le (φ.le_opNorm v)).trans
      ((mul_le_mul_of_nonneg_right hφ (norm_nonneg v)).trans (by linarith))
  · obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) v
    have hle := h φ hφ_norm
    have hφv : φ v = ‖v‖ := by simpa using hφ_eq
    rw [hφv] at hle; exact (le_abs_self ‖v‖).trans hle

private noncomputable def bruckVal {C : Set E} (u : C → WeakSpace ℝ E) (x : C) : E :=
  (toWeakSpace ℝ E).symm (u x)

private noncomputable def bruckDist {C : Set E} (u : C → WeakSpace ℝ E) (q : C × C) : ℝ :=
  ‖bruckVal u q.1 - bruckVal u q.2‖

private def bruckClass (C : Set E) (g : E → E) : Set (C → WeakSpace ℝ E) :=
  {u | (∀ x : C, u x ∈ toWeakSpace ℝ E '' C) ∧
    (∀ x y : C, ‖bruckVal u x - bruckVal u y‖ ≤ ‖(x : E) - y‖) ∧
    ∀ p : C, (p : E) ∈ fixedPointsOn C g → bruckVal u p = (p : E)}

private lemma bruckVal_mem {C : Set E} {u : C → WeakSpace ℝ E}
    (hu : ∀ x : C, u x ∈ toWeakSpace ℝ E '' C) (x : C) : bruckVal u x ∈ C := by
  rcases hu x with ⟨z, hzC, hzeq⟩; dsimp [bruckVal]; rwa [← hzeq, LinearEquiv.symm_apply_apply]

private lemma isClosed_bruckPairBound {C : Set E} (x y : C) (c : ℝ) :
    IsClosed {u : C → WeakSpace ℝ E | ‖bruckVal u x - bruckVal u y‖ ≤ c} := by
  have hcont (φ : StrongDual ℝ E) (z : C) :
      Continuous fun u : C → WeakSpace ℝ E ↦ φ (bruckVal u z) :=
    (WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ).comp (continuous_apply z)
  have heq : {u : C → WeakSpace ℝ E | ‖bruckVal u x - bruckVal u y‖ ≤ c} =
      ⋂ φ : {ψ : StrongDual ℝ E // ‖ψ‖ ≤ 1},
        {u : C → WeakSpace ℝ E | |φ.1 (bruckVal u x) - φ.1 (bruckVal u y)| ≤ c} := by
    ext u; rw [mem_ofPred_eq, norm_le_iff_forall_dual_le, mem_iInter]
    exact ⟨fun h φ ↦ by rw [mem_ofPred_eq, ← map_sub]; exact h φ.1 φ.2,
      fun h φ hφ ↦ by rw [map_sub]; exact h ⟨φ, hφ⟩⟩
  exact heq ▸ isClosed_iInter fun φ ↦
    isClosed_le ((hcont φ.1 x).sub (hcont φ.1 y)).abs continuous_const

private lemma isCompact_and_isClosed_bruckClass {C : Set E}
    (hKcpt : IsCompact (toWeakSpace ℝ E '' C)) (g : E → E) :
    IsCompact (bruckClass C g) ∧ IsClosed (bruckClass C g) := by
  have hpi_cpt : IsCompact {u : C → WeakSpace ℝ E | ∀ x : C, u x ∈ toWeakSpace ℝ E '' C} :=
    isCompact_pi_infinite fun _ ↦ hKcpt
  have hfix_cl (p : C) : IsClosed {u : C → WeakSpace ℝ E | bruckVal u p = (p : E)} := by
    have heq : {u : C → WeakSpace ℝ E | bruckVal u p = (p : E)} =
        (fun u : C → WeakSpace ℝ E ↦ u p) ⁻¹' {toWeakSpace ℝ E (p : E)} := by
      ext u; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, bruckVal]
      exact ⟨fun h ↦ by rw [← h, LinearEquiv.apply_symm_apply],
        fun h ↦ by rw [h, LinearEquiv.symm_apply_apply]⟩
    exact heq ▸ isClosed_singleton.preimage (continuous_apply p)
  have hcl : IsClosed (bruckClass C g) := by
    have heq : bruckClass C g = {u | ∀ x : C, u x ∈ toWeakSpace ℝ E '' C} ∩
        ((⋂ (x : C) (y : C), {u | ‖bruckVal u x - bruckVal u y‖ ≤ ‖(x : E) - y‖}) ∩
          ⋂ (p : C) (_ : (p : E) ∈ fixedPointsOn C g), {u | bruckVal u p = (p : E)}) := by
      ext u; simp [bruckClass]
    exact heq ▸ hpi_cpt.isClosed.inter
      ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_bruckPairBound x y _).inter
        (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ hfix_cl p))
  exact ⟨hpi_cpt.of_isClosed_subset hcl fun _ hu ↦ hu.1, hcl⟩

/-- Bruck's nonexpansive retract theorem (1973): let $E$ be a locally weakly compact real normed
space, $C \subseteq E$ be bounded, norm-closed, and convex, and $g : E \to E$ be a nonexpansive
self-map of $C$. If $g$ admits a fixed point in every nonempty, norm-closed, convex, $g$-invariant
subset $D \subseteq C$, then there exists $r : E \to E$ mapping $C$ onto $C \cap \mathrm{Fix}(g)$
that is nonexpansive on $C$ and fixes $C \cap \mathrm{Fix}(g)$ pointwise. -/
theorem IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn
    (hE : IsLocallyWeaklyCompact E) {C : Set E} (hCbdd : IsBounded C) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {g : E → E} (hMaps : MapsTo g C C) (hg : IsNonexpansiveOn C g)
    (hHered : ∀ ⦃D : Set E⦄, D ⊆ C → D.Nonempty → IsClosed D → Convex ℝ D →
      MapsTo g D D → (fixedPointsOn D g).Nonempty) :
    ∃ r : E → E, MapsTo r C (fixedPointsOn C g) ∧ IsNonexpansiveOn C r ∧
      ∀ p ∈ fixedPointsOn C g, r p = p := by
  classical
  obtain ⟨hcalN_cpt, hcalN_cl⟩ := isCompact_and_isClosed_bruckClass
    (hE.isCompact_toWeakSpace_of_isClosed_convex_isBounded hCcl hCconv hCbdd) g
  let ug : C → WeakSpace ℝ E := fun x ↦ toWeakSpace ℝ E (g x.1)
  have hug_mem : ug ∈ bruckClass C g :=
    ⟨fun x ↦ ⟨g x.1, hMaps x.2, rfl⟩,
     fun x y ↦ by simpa [ug, bruckVal] using isNonexpansiveOn_iff.mp hg x.2 y.2,
     fun p hp ↦ by simpa [ug, bruckVal] using (mem_fixedPointsOn_iff.mp hp).2.eq⟩
  obtain ⟨d₀, hd₀_min⟩ := zorn_ge₀ (bruckDist '' bruckClass C g) fun c hcP hchain ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hc_ne
    · exact ⟨bruckDist ug, ⟨ug, hug_mem, rfl⟩, fun _ h ↦ False.elim h⟩
    · have : Nonempty c := hc_ne.to_subtype
      let S : c → Set (C → WeakSpace ℝ E) := fun d ↦ bruckClass C g ∩ {u | bruckDist u ≤ d.1}
      have hS_cl (d : c) : IsClosed (S d) := by
        have heq : {u : C → WeakSpace ℝ E | bruckDist u ≤ d.1} =
            ⋂ q : C × C, {u | ‖bruckVal u q.1 - bruckVal u q.2‖ ≤ d.1 q} := by
          ext u; simp [bruckDist, Pi.le_def]
        exact hcalN_cl.inter (heq ▸ isClosed_iInter fun q ↦ isClosed_bruckPairBound q.1 q.2 (d.1 q))
      have hS_ne (d : c) : (S d).Nonempty := by
        rcases hcP d.2 with ⟨u, huN, hud_eq⟩; exact ⟨u, huN, hud_eq.le⟩
      have hS_dir : Directed (· ⊇ ·) S := fun d₁ d₂ ↦ by
        rcases hchain.total d₁.2 d₂.2 with hle | hle
        · exact ⟨d₂, fun _ ⟨huN, hud⟩ ↦ ⟨huN, hud.trans hle⟩, Subset.rfl⟩
        · exact ⟨d₁, Subset.rfl, fun _ ⟨huN, hud⟩ ↦ ⟨huN, hud.trans hle⟩⟩
      obtain ⟨u_lb, hu_lb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
        hS_dir hS_ne (fun d ↦ hcalN_cpt.of_isClosed_subset (hS_cl d) inter_subset_left) hS_cl
      rcases hc_ne with ⟨d_any, hd_any⟩
      exact ⟨bruckDist u_lb, ⟨u_lb, (mem_iInter.mp hu_lb ⟨d_any, hd_any⟩).1, rfl⟩,
        fun d hd ↦ (mem_iInter.mp hu_lb ⟨d, hd⟩).2⟩
  rcases hd₀_min.prop with ⟨u₀, hu₀N, rfl⟩
  let calM : Set (C → WeakSpace ℝ E) :=
    {u ∈ bruckClass C g |
      ∀ x y : C, ‖bruckVal u x - bruckVal u y‖ ≤ ‖bruckVal u₀ x - bruckVal u₀ y‖}
  have hu₀M : u₀ ∈ calM := ⟨hu₀N, fun _ _ ↦ le_rfl⟩
  have hcalM_eq {u : C → WeakSpace ℝ E} (hu : u ∈ calM) (x y : C) :
      ‖bruckVal u x - bruckVal u y‖ = ‖bruckVal u₀ x - bruckVal u₀ y‖ :=
    congrFun (hd₀_min.eq_of_le ⟨u, hu.1, rfl⟩ fun q ↦ hu.2 q.1 q.2) (x, y)
  have hcalM_cl : IsClosed calM := by
    have heq : calM = bruckClass C g ∩ ⋂ (x : C) (y : C),
        {u | ‖bruckVal u x - bruckVal u y‖ ≤ ‖bruckVal u₀ x - bruckVal u₀ y‖} := by
      ext u; simp [calM]
    exact heq ▸ hcalN_cl.inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_bruckPairBound x y _)
  have hcalM_cpt : IsCompact calM := hcalN_cpt.of_isClosed_subset hcalM_cl fun _ hu ↦ hu.1
  have hval_fixed (x₀ : C) : bruckVal u₀ x₀ ∈ fixedPointsOn C g := by
    let D : Set E := (fun u : C → WeakSpace ℝ E ↦ bruckVal u x₀) '' calM
    have hDC : D ⊆ C := by rintro _ ⟨u, huM, rfl⟩; exact bruckVal_mem huM.1.1 x₀
    have hDne : D.Nonempty := ⟨bruckVal u₀ x₀, u₀, hu₀M, rfl⟩
    have hDcl : IsClosed D := by
      have hw_eq : toWeakSpace ℝ E '' D = (fun u : C → WeakSpace ℝ E ↦ u x₀) '' calM := by
        ext w; simp [D, bruckVal]
      have hw_cpt : IsCompact (toWeakSpace ℝ E '' D) :=
        hw_eq ▸ hcalM_cpt.image (continuous_apply x₀)
      have hpre : (toWeakSpaceCLM ℝ E) ⁻¹' (toWeakSpace ℝ E '' D) = D :=
        preimage_image_eq D (toWeakSpace ℝ E).injective
      exact hpre ▸ hw_cpt.isClosed.preimage (toWeakSpaceCLM ℝ E).continuous
    have hDconv : Convex ℝ D := by
      rintro _ ⟨u₁, hu₁M, rfl⟩ _ ⟨u₂, hu₂M, rfl⟩ a b ha hb hab
      let uComb : C → WeakSpace ℝ E :=
        fun x ↦ toWeakSpace ℝ E (a • bruckVal u₁ x + b • bruckVal u₂ x)
      have hval_comb (x : C) : bruckVal uComb x = a • bruckVal u₁ x + b • bruckVal u₂ x :=
        LinearEquiv.symm_apply_apply _ _
      have hbound (x y : C) :
          ‖bruckVal uComb x - bruckVal uComb y‖ ≤ ‖bruckVal u₀ x - bruckVal u₀ y‖ := by
        rw [hval_comb x, hval_comb y]
        have hsub :
            (a • bruckVal u₁ x + b • bruckVal u₂ x) - (a • bruckVal u₁ y + b • bruckVal u₂ y) =
              a • (bruckVal u₁ x - bruckVal u₁ y) + b • (bruckVal u₂ x - bruckVal u₂ y) := by
          module
        rw [hsub]
        calc
          ‖a • (bruckVal u₁ x - bruckVal u₁ y) + b • (bruckVal u₂ x - bruckVal u₂ y)‖
            ≤ a * ‖bruckVal u₁ x - bruckVal u₁ y‖ + b * ‖bruckVal u₂ x - bruckVal u₂ y‖ :=
              (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
          _ ≤ a * ‖bruckVal u₀ x - bruckVal u₀ y‖ + b * ‖bruckVal u₀ x - bruckVal u₀ y‖ := by
              gcongr <;> [exact hu₁M.2 x y; exact hu₂M.2 x y]
          _ = ‖bruckVal u₀ x - bruckVal u₀ y‖ := by rw [← add_mul, hab, one_mul]
      refine ⟨uComb, ⟨⟨fun x ↦ ⟨_, hCconv (bruckVal_mem hu₁M.1.1 x) (bruckVal_mem hu₂M.1.1 x)
        ha hb hab, rfl⟩, fun x y ↦ (hbound x y).trans (hu₀N.2.1 x y), fun p hp ↦ by
          rw [hval_comb p, hu₁M.1.2.2 p hp, hu₂M.1.2.2 p hp, ← add_smul, hab, one_smul]⟩,
        hbound⟩, hval_comb x₀⟩
    have hDMaps : MapsTo g D D := by
      rintro _ ⟨u, huM, rfl⟩
      let gu : C → WeakSpace ℝ E := fun x ↦ toWeakSpace ℝ E (g (bruckVal u x))
      have hval_gu (x : C) : bruckVal gu x = g (bruckVal u x) := LinearEquiv.symm_apply_apply _ _
      have hbound (x y : C) :
          ‖bruckVal gu x - bruckVal gu y‖ ≤ ‖bruckVal u₀ x - bruckVal u₀ y‖ := by
        rw [hval_gu x, hval_gu y]
        exact (isNonexpansiveOn_iff.mp hg (bruckVal_mem huM.1.1 x)
          (bruckVal_mem huM.1.1 y)).trans (huM.2 x y)
      refine ⟨gu, ⟨⟨fun x ↦ ⟨_, hMaps (bruckVal_mem huM.1.1 x), rfl⟩,
        fun x y ↦ (hbound x y).trans (hu₀N.2.1 x y),
        fun p hp ↦ by rw [hval_gu p, huM.1.2.2 p hp, (mem_fixedPointsOn_iff.mp hp).2.eq]⟩,
        hbound⟩, hval_gu x₀⟩
    obtain ⟨pStar, hpStarD_fix⟩ := hHered hDC hDne hDcl hDconv hDMaps
    rcases mem_fixedPointsOn_iff.mp hpStarD_fix with ⟨⟨uStar, huStarM, huStar_eq⟩, hpStar_fix⟩
    dsimp only at huStar_eq
    have hpStarC : pStar ∈ C := huStar_eq ▸ bruckVal_mem huStarM.1.1 x₀
    have hpStarC_fix : pStar ∈ fixedPointsOn C g := mem_fixedPointsOn_iff.mpr ⟨hpStarC, hpStar_fix⟩
    let pSub : C := ⟨pStar, hpStarC⟩
    have hnorm0 : ‖bruckVal u₀ x₀ - pStar‖ = 0 := by
      calc
        ‖bruckVal u₀ x₀ - pStar‖ = ‖bruckVal u₀ x₀ - bruckVal u₀ pSub‖ := by
          rw [hu₀N.2.2 pSub hpStarC_fix]
        _ = ‖bruckVal uStar x₀ - bruckVal uStar pSub‖ := (hcalM_eq huStarM x₀ pSub).symm
        _ = 0 := by rw [huStar_eq, huStarM.1.2.2 pSub hpStarC_fix, sub_self, norm_zero]
    rwa [sub_eq_zero.mp (norm_eq_zero.mp hnorm0)]
  let r : E → E := fun x ↦ if hx : x ∈ C then bruckVal u₀ ⟨x, hx⟩ else x
  refine ⟨r, fun x hx ↦ ?_, isNonexpansiveOn_iff.mpr fun x hx y hy ↦ ?_, fun p hp ↦ ?_⟩
  · simpa [r, hx] using hval_fixed ⟨x, hx⟩
  · simpa [r, hx, hy] using hu₀N.2.1 ⟨x, hx⟩ ⟨y, hy⟩
  · have hpC : p ∈ C := (mem_fixedPointsOn_iff.mp hp).1
    simpa [r, hpC] using hu₀N.2.2 ⟨p, hpC⟩ hp

/-- Path-connectedness and connectedness corollary of Bruck's nonexpansive retract theorem: under
local weak compactness and hereditary fixed-point existence on a nonempty bounded closed convex set
$C$, the fixed-point set $C \cap \mathrm{Fix}(g)$ is nonempty, norm-closed, path-connected, and
connected. -/
theorem IsLocallyWeaklyCompact.fixedPointsOn_nonempty_isClosed_isPathConnected_isConnected
    (hE : IsLocallyWeaklyCompact E) {C : Set E} (hCne : C.Nonempty) (hCbdd : IsBounded C)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {g : E → E} (hMaps : MapsTo g C C)
    (hg : IsNonexpansiveOn C g)
    (hHered : ∀ ⦃D : Set E⦄, D ⊆ C → D.Nonempty → IsClosed D → Convex ℝ D →
      MapsTo g D D → (fixedPointsOn D g).Nonempty) :
    (fixedPointsOn C g).Nonempty ∧ IsClosed (fixedPointsOn C g) ∧
      IsPathConnected (fixedPointsOn C g) ∧ IsConnected (fixedPointsOn C g) := by
  obtain ⟨r, hrMaps, hrNE, hrFix⟩ :=
    hE.exists_nonexpansive_retraction_fixedPointsOn hCbdd hCcl hCconv hMaps hg hHered
  have himg : r '' C = fixedPointsOn C g :=
    Subset.antisymm (image_subset_iff.mpr hrMaps) fun p hp ↦
      ⟨p, (mem_fixedPointsOn_iff.mp hp).1, hrFix p hp⟩
  have hpath : IsPathConnected (fixedPointsOn C g) :=
    himg ▸ (hCconv.isPathConnected hCne).image' hrNE.continuousOn
  exact ⟨hpath.nonempty, hg.isClosed_fixedPointsOn hCcl, hpath, hpath.isConnected⟩

/-- Bruck's nonexpansive retract theorem specialized to locally weakly compact spaces with
`HasFixedPointProperty`. -/
theorem IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn_of_hasFixedPointProperty
    (hE : IsLocallyWeaklyCompact E) (hFPP : HasFixedPointProperty E) {C : Set E}
    (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {g : E → E}
    (hMaps : MapsTo g C C) (hg : IsNonexpansiveOn C g) :
    ∃ r : E → E, MapsTo r C (fixedPointsOn C g) ∧ IsNonexpansiveOn C r ∧
      ∀ p ∈ fixedPointsOn C g, r p = p :=
  hE.exists_nonexpansive_retraction_fixedPointsOn hCbdd hCcl hCconv hMaps hg
    fun _ hDC hDne hDcl hDconv hDMaps ↦
      (hasFixedPointProperty_iff.mp hFPP) hDne (hCbdd.subset hDC) hDcl hDconv hDMaps
        (isNonexpansiveOn_iff.mpr fun _ hx _ hy ↦ isNonexpansiveOn_iff.mp hg (hDC hx) (hDC hy))

/-- Nonemptiness, closedness, path-connectedness, and connectedness of $C \cap \mathrm{Fix}(g)$
for a nonexpansive self-map $g : C \to C$ in a locally weakly compact space with
`HasFixedPointProperty`. -/
theorem IsLocallyWeaklyCompact.fixedPointsOn_connected_of_hasFixedPointProperty
    (hE : IsLocallyWeaklyCompact E) (hFPP : HasFixedPointProperty E) {C : Set E}
    (hCne : C.Nonempty) (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {g : E → E} (hMaps : MapsTo g C C) (hg : IsNonexpansiveOn C g) :
    (fixedPointsOn C g).Nonempty ∧ IsClosed (fixedPointsOn C g) ∧
      IsPathConnected (fixedPointsOn C g) ∧ IsConnected (fixedPointsOn C g) :=
  hE.fixedPointsOn_nonempty_isClosed_isPathConnected_isConnected hCne hCbdd hCcl hCconv hMaps hg
    fun _ hDC hDne hDcl hDconv hDMaps ↦
      (hasFixedPointProperty_iff.mp hFPP) hDne (hCbdd.subset hDC) hDcl hDconv hDMaps
        (isNonexpansiveOn_iff.mpr fun _ hx _ hy ↦ isNonexpansiveOn_iff.mp hg (hDC hx) (hDC hy))

/-- Bruck's nonexpansive retract theorem specialized to weakly continuous nonexpansive self-maps
on a locally weakly compact space (via Schauder–Tychonoff). -/
theorem IsLocallyWeaklyCompact.exists_nonexpansive_retraction_fixedPointsOn_of_weakContinuousOn
    (hE : IsLocallyWeaklyCompact E) {C : Set E} (hCbdd : IsBounded C) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {g : E → E} (hMaps : MapsTo g C C) (hg : IsNonexpansiveOn C g)
    (hgw : ContinuousOn (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ E (g ((toWeakSpace ℝ E).symm w)))
      (toWeakSpace ℝ E '' C)) :
    ∃ r : E → E, MapsTo r C (fixedPointsOn C g) ∧ IsNonexpansiveOn C r ∧
      ∀ p ∈ fixedPointsOn C g, r p = p :=
  hE.exists_nonexpansive_retraction_fixedPointsOn hCbdd hCcl hCconv hMaps hg
    fun _ hDC hDne hDcl hDconv hDMaps ↦
      hE.exists_fixedPoint_of_weakContinuousOn hDne hDcl (hCbdd.subset hDC) hDconv hDMaps
        (hgw.mono (image_mono hDC))

/-- Nonemptiness, closedness, path-connectedness, and connectedness of $C \cap \mathrm{Fix}(g)$
for a weakly continuous nonexpansive self-map $g : C \to C$ in a locally weakly compact space. -/
theorem IsLocallyWeaklyCompact.fixedPointsOn_connected_of_weakContinuousOn
    (hE : IsLocallyWeaklyCompact E) {C : Set E} (hCne : C.Nonempty) (hCbdd : IsBounded C)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) {g : E → E} (hMaps : MapsTo g C C)
    (hg : IsNonexpansiveOn C g)
    (hgw : ContinuousOn (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ E (g ((toWeakSpace ℝ E).symm w)))
      (toWeakSpace ℝ E '' C)) :
    (fixedPointsOn C g).Nonempty ∧ IsClosed (fixedPointsOn C g) ∧
      IsPathConnected (fixedPointsOn C g) ∧ IsConnected (fixedPointsOn C g) :=
  hE.fixedPointsOn_nonempty_isClosed_isPathConnected_isConnected hCne hCbdd hCcl hCconv hMaps hg
    fun _ hDC hDne hDcl hDconv hDMaps ↦
      hE.exists_fixedPoint_of_weakContinuousOn hDne hDcl (hCbdd.subset hDC) hDconv hDMaps
        (hgw.mono (image_mono hDC))

end BruckRetract

end FixedPointPropertyAndBruck

end Papers.arxiv_2604_10002
