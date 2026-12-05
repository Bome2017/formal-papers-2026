module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "Last-Iterate Convergence of
   Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes", arXiv:2610.17127,
   https://arxiv.org/abs/2610.17127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Extreme

/-!
# Core Definitions for Frank--Wolfe Variational Inequalities on Polytopes

This module formalizes the geometric, analytic, and algorithmic definitions for the direct
vertex-returning Frank--Wolfe iteration for nonlinear monotone variational inequalities over
compact polytopes (`arXiv:2610.17127`).

## Main declarations

- `Papers.arxiv_2610_17127.IsContDiffNear`: $C^1$ regularity on an open neighborhood of $K$.
- `Papers.arxiv_2610_17127.viSolutionSet`: solution set $\mathcal{S}$ of the variational
  inequality $\mathrm{VI}(K, \Phi)$.
- `Papers.arxiv_2610_17127.lmoSet`, `Papers.arxiv_2610_17127.approxLmoSet`: exact and
  $\delta$-approximate linear minimization oracle sets $\mathcal{B}(p)$ and $\mathcal{B}_\delta(p)$.
- `Papers.arxiv_2610_17127.exposedSolFace`, `Papers.arxiv_2610_17127.exposedSolSubspace`,
  `Papers.arxiv_2610_17127.IsFaceCoerciveAt`, `Papers.arxiv_2610_17127.HasFaceCoercivityAt`:
  exposed solution face $F_*$, its direction subspace $T_* = \mathrm{lin}(F_* - F_*)$, and
  exposed-face coercivity of $D\Phi(x^*)$.
- `Papers.arxiv_2610_17127.fwGap`, `Papers.arxiv_2610_17127.dualGap`: Frank--Wolfe gap $V(x)$
  and dual (Minty) gap $G(x)$.
- `Papers.arxiv_2610_17127.reciprocalStep`, `Papers.arxiv_2610_17127.IsAdmissibleSchedule`,
  `Papers.arxiv_2610_17127.scheduleRho`, `Papers.arxiv_2610_17127.scheduleWeight`,
  `Papers.arxiv_2610_17127.scheduleMaxWeight`, `Papers.arxiv_2610_17127.scheduleRateFactor`,
  `Papers.arxiv_2610_17127.gammaRho`, `Papers.arxiv_2610_17127.gammaWeight`: prescribed step
  schedules and rescaling sequences.
- `Papers.arxiv_2610_17127.IsGeneralFWTrajectory`,
  `Papers.arxiv_2610_17127.IsVertexFWTrajectory`,
  `Papers.arxiv_2610_17127.IsInexactVertexFWTrajectory`,
  `Papers.arxiv_2610_17127.IsDelayedVertexFWTrajectory`: trajectory predicates for exact,
  inexact, and delayed Frank--Wolfe iterations.
- `Papers.arxiv_2610_17127.tailAccuracySet`, `Papers.arxiv_2610_17127.tailAccuracyCount`:
  sustained gap-accuracy oracle tail index $N_{\mathrm{tail}}^R(\varepsilon; x)$.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, `\eqref{eq:vi}` (L80–82), `\eqref{eq:FW-intro}` (L85–91),
  `\eqref{eq:schedule-normalization}` (L197–201), `\eqref{eq:vi-gaps}` (L232–235),
  `\eqref{eq:face-coercivity}` (L500–508), L584–595, `\eqref{eq:rescale}` (L745–768),
  `\eqref{eq:sustained-accuracy}` (L1342–1346), `\eqref{eq:inexact-fw}` (L1457–1462),
  `cor:delays` (L1494–1506), and `app:inexact-proof` (L1762–1767).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Regularity and Variational Inequality Solution Set -/

section RegularityAndVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `Φ : E → E` is $C^1$ near `K : Set E` if there exists an open neighborhood `U` of
`K` on which `Φ` is `ContDiffOn ℝ 1`. -/
def IsContDiffNear (K : Set E) (Φ : E → E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 1 Φ U

theorem isContDiffNear_def (K : Set E) (Φ : E → E) :
    IsContDiffNear K Φ = (∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 1 Φ U) := by rfl

@[simp, grind =]
theorem isContDiffNear_iff {K : Set E} {Φ : E → E} :
    IsContDiffNear K Φ ↔ ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 1 Φ U := by rfl

/-- Pointwise `ContDiffAt ℝ 1` characterization of `IsContDiffNear`. -/
theorem isContDiffNear_iff_forall_contDiffAt {K : Set E} {Φ : E → E} :
    IsContDiffNear K Φ ↔ ∀ x ∈ K, ContDiffAt ℝ 1 Φ x := by
  constructor
  · rintro ⟨U, hU, hKU, hΦ⟩ x hx
    exact hΦ.contDiffAt (hU.mem_nhds (hKU hx))
  · intro h
    choose V hV using fun x (hx : x ∈ K) ↦ (h x hx).contDiffOn (le_refl 1) (by simp)
    refine ⟨⋃ x : K, interior (V x.1 x.2),
      isOpen_iUnion fun _ ↦ isOpen_interior, fun x hx ↦ ?_, ?_⟩
    · exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hV x hx).1⟩
    · intro y hy
      rcases mem_iUnion.mp hy with ⟨⟨x, hx⟩, hyx⟩
      exact ((hV x hx).2.contDiffAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hyx) interior_subset)).contDiffWithinAt

theorem IsContDiffNear.contDiffAt {K : Set E} {Φ : E → E} (h : IsContDiffNear K Φ)
    {x : E} (hx : x ∈ K) : ContDiffAt ℝ 1 Φ x :=
  isContDiffNear_iff_forall_contDiffAt.mp h x hx

theorem IsContDiffNear.differentiableAt {K : Set E} {Φ : E → E} (h : IsContDiffNear K Φ)
    {x : E} (hx : x ∈ K) : DifferentiableAt ℝ Φ x :=
  (h.contDiffAt hx).differentiableAt one_ne_zero

theorem IsContDiffNear.continuousOn {K : Set E} {Φ : E → E} (h : IsContDiffNear K Φ) :
    ContinuousOn Φ K := by
  rcases h with ⟨U, _, hKU, hΦ⟩
  exact hΦ.continuousOn.mono hKU

theorem IsContDiffNear.continuousOn_fderiv {K : Set E} {Φ : E → E} (h : IsContDiffNear K Φ) :
    ContinuousOn (fderiv ℝ Φ) K := by
  rcases h with ⟨U, hU, hKU, hΦ⟩
  exact (hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU

/-- Every operator that is $C^1$ near a compact convex set `K` is Lipschitz on `K`. -/
theorem IsContDiffNear.exists_lipschitzOnWith {K : Set E} {Φ : E → E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hΦ : IsContDiffNear K Φ) :
    ∃ L : ℝ≥0, LipschitzOnWith L Φ K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ False.elim hx⟩
  · obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hΦ.continuousOn_fderiv.nnNorm
    refine ⟨‖fderiv ℝ Φ x₀‖₊, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ hΦ.differentiableAt hx) (fun x hx ↦ hmax hx) hconv⟩

/-- The solution set $\mathcal{S}$ of the Stampacchia variational inequality $\mathrm{VI}(K, \Phi)$.
-/
def viSolutionSet (K : Set E) (Φ : E → E) : Set E :=
  {x : E | GameTheory.IsVariationalInequalitySol K Φ x}

theorem viSolutionSet_def (K : Set E) (Φ : E → E) :
    viSolutionSet K Φ = {x : E | GameTheory.IsVariationalInequalitySol K Φ x} := by rfl

@[simp, grind =]
theorem mem_viSolutionSet_iff {K : Set E} {Φ : E → E} {x : E} :
    x ∈ viSolutionSet K Φ ↔ GameTheory.IsVariationalInequalitySol K Φ x := by rfl

theorem viSolutionSet_subset (K : Set E) (Φ : E → E) : viSolutionSet K Φ ⊆ K :=
  fun _ hx ↦ hx.mem

theorem isCompact_viSolutionSet {K : Set E} (hK : IsCompact K) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) : IsCompact (viSolutionSet K Φ) :=
  GameTheory.isCompact_setOf_isVariationalInequalitySol hK hΦ

theorem viSolutionSet_nonempty [FiniteDimensional ℝ E] {K : Set E}
    (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) : (viSolutionSet K Φ).Nonempty :=
  GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hK hconv hΦ

end RegularityAndVI

/-! ### Linear Minimization Oracles, Exposed Solution Face, and Face Coercivity -/

section LMOAndExposedFace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact linear minimization oracle set
$\mathcal{B}(p) = \arg\min_{s \in K} \langle p, s \rangle$. -/
def lmoSet (K : Set E) (p : E) : Set E :=
  {s ∈ K | ∀ v ∈ K, ⟪p, s⟫_ℝ ≤ ⟪p, v⟫_ℝ}

theorem lmoSet_def (K : Set E) (p : E) :
    lmoSet K p = {s ∈ K | ∀ v ∈ K, ⟪p, s⟫_ℝ ≤ ⟪p, v⟫_ℝ} := by rfl

@[simp, grind =]
theorem mem_lmoSet_iff {K : Set E} {p s : E} :
    s ∈ lmoSet K p ↔ s ∈ K ∧ ∀ v ∈ K, ⟪p, s⟫_ℝ ≤ ⟪p, v⟫_ℝ := by rfl

/-- `lmoSet K p` coincides with `Convex.supportFaceSet K (-p)`. -/
theorem lmoSet_eq_supportFaceSet_neg (K : Set E) (p : E) :
    lmoSet K p = Convex.supportFaceSet K (-p) := by
  ext s
  simp [Convex.mem_supportFaceSet_iff, inner_neg_right, real_inner_comm]

theorem lmoSet_subset (K : Set E) (p : E) : lmoSet K p ⊆ K :=
  fun _ hs ↦ hs.1

theorem convex_lmoSet {K : Set E} (hK : Convex ℝ K) (p : E) : Convex ℝ (lmoSet K p) := by
  rw [lmoSet_eq_supportFaceSet_neg]
  exact Convex.convex_supportFaceSet hK (-p)

theorem isFace_lmoSet (K : Set E) (p : E) : Convex.IsFace K (lmoSet K p) := by
  rw [lmoSet_eq_supportFaceSet_neg]
  exact Convex.isFace_supportFaceSet K (-p)

theorem isCompact_lmoSet {K : Set E} (hK : IsCompact K) (p : E) : IsCompact (lmoSet K p) := by
  rw [lmoSet_eq_supportFaceSet_neg]
  exact Convex.isCompact_supportFaceSet hK (-p)

theorem lmoSet_nonempty {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (p : E) :
    (lmoSet K p).Nonempty := by
  rw [lmoSet_eq_supportFaceSet_neg]
  exact Convex.supportFaceSet_nonempty hK hne (-p)

/-- Every convex polytope in a finite-dimensional normed space is compact. -/
theorem isCompact_of_isPolytope [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsPolytope K) :
    IsCompact K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact isCompact_empty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne, hK⟩).isCompact

/-- On a nonempty polytope `K`, the linear minimization oracle attains its minimum at a vertex. -/
theorem extremePoints_inter_lmoSet_nonempty [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex.IsPolytope K) (hne : K.Nonempty) (p : E) :
    (K.extremePoints ℝ ∩ lmoSet K p).Nonempty := by
  have hface := isFace_lmoSet K p
  rw [← hface.extremePoints_eq]
  have hF_poly : Convex.IsPolytope (lmoSet K p) := hK.of_isFace hface
  have hF_ne : (lmoSet K p).Nonempty := lmoSet_nonempty (isCompact_of_isPolytope hK) hne p
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hF_eq := hF_poly.convexHull_extremePoints
  rw [hemp, convexHull_empty] at hF_eq
  exact hF_ne.ne_empty hF_eq

/-- The $\delta$-approximate linear minimization oracle set
$\mathcal{B}_\delta(p) = \{s \in K : \langle p, s \rangle \le \min_{v \in K} \langle p, v \rangle
+ \delta\}$. -/
def approxLmoSet (K : Set E) (δ : ℝ) (p : E) : Set E :=
  {s ∈ K | ∀ v ∈ K, ⟪p, s⟫_ℝ ≤ ⟪p, v⟫_ℝ + δ}

theorem approxLmoSet_def (K : Set E) (δ : ℝ) (p : E) :
    approxLmoSet K δ p = {s ∈ K | ∀ v ∈ K, ⟪p, s⟫_ℝ ≤ ⟪p, v⟫_ℝ + δ} := by rfl

@[simp, grind =]
theorem mem_approxLmoSet_iff {K : Set E} {δ : ℝ} {p s : E} :
    s ∈ approxLmoSet K δ p ↔ s ∈ K ∧ ∀ v ∈ K, ⟪p, s⟫_ℝ ≤ ⟪p, v⟫_ℝ + δ := by rfl

@[simp]
theorem approxLmoSet_zero (K : Set E) (p : E) : approxLmoSet K 0 p = lmoSet K p := by
  ext s; simp

theorem approxLmoSet_subset (K : Set E) (δ : ℝ) (p : E) : approxLmoSet K δ p ⊆ K :=
  fun _ hs ↦ hs.1

theorem approxLmoSet_mono {K : Set E} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) (p : E) :
    approxLmoSet K δ₁ p ⊆ approxLmoSet K δ₂ p :=
  fun _ ⟨hs, hle⟩ ↦ ⟨hs, fun v hv ↦ by linarith [hle v hv]⟩

theorem lmoSet_subset_approxLmoSet {K : Set E} {δ : ℝ} (hδ : 0 ≤ δ) (p : E) :
    lmoSet K p ⊆ approxLmoSet K δ p := by
  rw [← approxLmoSet_zero]
  exact approxLmoSet_mono hδ p

theorem convex_approxLmoSet {K : Set E} (hK : Convex ℝ K) (δ : ℝ) (p : E) :
    Convex ℝ (approxLmoSet K δ p) := by
  intro x ⟨hxK, hx⟩ y ⟨hyK, hy⟩ a b ha hb hab
  refine ⟨hK hxK hyK ha hb hab, fun v hv ↦ ?_⟩
  calc ⟪p, a • x + b • y⟫_ℝ
      = a * ⟪p, x⟫_ℝ + b * ⟪p, y⟫_ℝ := by rw [inner_add_right, inner_smul_right, inner_smul_right]
    _ ≤ a * (⟪p, v⟫_ℝ + δ) + b * (⟪p, v⟫_ℝ + δ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx v hv) ha)
          (mul_le_mul_of_nonneg_left (hy v hv) hb)
    _ = ⟪p, v⟫_ℝ + δ := by linear_combination (⟪p, v⟫_ℝ + δ) * hab

theorem isClosed_approxLmoSet {K : Set E} (hK : IsClosed K) (δ : ℝ) (p : E) :
    IsClosed (approxLmoSet K δ p) := by
  have h_eq : approxLmoSet K δ p =
      K ∩ ⋂ v ∈ K, {s : E | ⟪p, s⟫_ℝ ≤ ⟪p, v⟫_ℝ + δ} := by
    ext s; simp
  rw [h_eq]
  exact hK.inter <| isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem isCompact_approxLmoSet {K : Set E} (hK : IsCompact K) (δ : ℝ) (p : E) :
    IsCompact (approxLmoSet K δ p) :=
  hK.of_isClosed_subset (isClosed_approxLmoSet hK.isClosed δ p) (approxLmoSet_subset K δ p)

theorem approxLmoSet_nonempty {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ) (p : E) : (approxLmoSet K δ p).Nonempty :=
  (lmoSet_nonempty hK hne p).mono (lmoSet_subset_approxLmoSet hδ p)

/-- The exposed solution face $F_* := \arg\min_{s \in K} \langle \Phi(x^*), s \rangle$. -/
def exposedSolFace (K : Set E) (Φ : E → E) (xStar : E) : Set E :=
  lmoSet K (Φ xStar)

theorem exposedSolFace_def (K : Set E) (Φ : E → E) (xStar : E) :
    exposedSolFace K Φ xStar = lmoSet K (Φ xStar) := by rfl

@[simp, grind =]
theorem mem_exposedSolFace_iff {K : Set E} {Φ : E → E} {xStar s : E} :
    s ∈ exposedSolFace K Φ xStar ↔ s ∈ K ∧ ∀ v ∈ K, ⟪Φ xStar, s⟫_ℝ ≤ ⟪Φ xStar, v⟫_ℝ := by
  simp [exposedSolFace]

theorem mem_exposedSolFace_self {K : Set E} {Φ : E → E} {xStar : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar) :
    xStar ∈ exposedSolFace K Φ xStar := by
  refine mem_exposedSolFace_iff.mpr ⟨hxStar.mem, fun v hv ↦ ?_⟩
  have h := hxStar.inner_nonneg hv
  rw [inner_sub_right, sub_nonneg] at h
  exact h

theorem inner_eq_zero_of_mem_exposedSolFace {K : Set E} {Φ : E → E} {xStar s : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hs : s ∈ exposedSolFace K Φ xStar) : ⟪Φ xStar, s - xStar⟫_ℝ = 0 := by
  rw [mem_exposedSolFace_iff] at hs
  have h1 := hxStar.inner_nonneg hs.1
  have h2 := hs.2 xStar hxStar.mem
  rw [inner_sub_right] at h1 ⊢
  linarith

/-- The direction space $T_* := \mathrm{lin}(F_* - F_*)$ of the exposed solution face $F_*$. -/
def exposedSolSubspace (K : Set E) (Φ : E → E) (xStar : E) : Submodule ℝ E :=
  vectorSpan ℝ (exposedSolFace K Φ xStar)

theorem exposedSolSubspace_def (K : Set E) (Φ : E → E) (xStar : E) :
    exposedSolSubspace K Φ xStar = vectorSpan ℝ (exposedSolFace K Φ xStar) := by rfl

/-- `exposedSolSubspace` equals the linear span $\mathrm{lin}(F_* - F_*)$. -/
theorem exposedSolSubspace_eq_span_sub (K : Set E) (Φ : E → E) (xStar : E) :
    exposedSolSubspace K Φ xStar =
      Submodule.span ℝ (exposedSolFace K Φ xStar - exposedSolFace K Φ xStar) := by
  rw [exposedSolSubspace_def, vectorSpan_def]
  rfl

theorem sub_mem_exposedSolSubspace {K : Set E} {Φ : E → E} {xStar u v : E}
    (hu : u ∈ exposedSolFace K Φ xStar) (hv : v ∈ exposedSolFace K Φ xStar) :
    u - v ∈ exposedSolSubspace K Φ xStar :=
  vsub_mem_vectorSpan ℝ hu hv

theorem inner_eq_zero_of_mem_exposedSolSubspace {K : Set E} {Φ : E → E} {xStar h : E}
    (hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar)
    (hh : h ∈ exposedSolSubspace K Φ xStar) : ⟪Φ xStar, h⟫_ℝ = 0 := by
  rw [exposedSolSubspace_eq_span_sub] at hh
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hh
  rintro x ⟨u, hu, v, hv, rfl⟩
  dsimp only
  have hu0 := inner_eq_zero_of_mem_exposedSolFace hxStar hu
  have hv0 := inner_eq_zero_of_mem_exposedSolFace hxStar hv
  have hdiff : u - v = (u - xStar) - (v - xStar) := by abel
  rw [hdiff, inner_sub_right, hu0, hv0, sub_zero]

/-- Coercivity of $D\Phi(x^*)$ on the exposed solution face direction space $T_*$ with modulus
$\mu_* > 0$: $\langle D\Phi(x^*) h, h \rangle \ge \mu_* \|h\|^2$ for all $h \in T_*$. -/
def IsFaceCoerciveAt (K : Set E) (Φ : E → E) (xStar : E) (μStar : ℝ) : Prop :=
  0 < μStar ∧
    ∀ h ∈ exposedSolSubspace K Φ xStar, μStar * ‖h‖ ^ 2 ≤ ⟪fderiv ℝ Φ xStar h, h⟫_ℝ

theorem isFaceCoerciveAt_def (K : Set E) (Φ : E → E) (xStar : E) (μStar : ℝ) :
    IsFaceCoerciveAt K Φ xStar μStar =
      (0 < μStar ∧
        ∀ h ∈ exposedSolSubspace K Φ xStar, μStar * ‖h‖ ^ 2 ≤ ⟪fderiv ℝ Φ xStar h, h⟫_ℝ) := by
  rfl

@[simp, grind =]
theorem isFaceCoerciveAt_iff {K : Set E} {Φ : E → E} {xStar : E} {μStar : ℝ} :
    IsFaceCoerciveAt K Φ xStar μStar ↔
      0 < μStar ∧
        ∀ h ∈ exposedSolSubspace K Φ xStar, μStar * ‖h‖ ^ 2 ≤ ⟪fderiv ℝ Φ xStar h, h⟫_ℝ := by
  rfl

/-- Existential exposed-face coercivity at `xStar`: there exists $\mu_* > 0$ satisfying
`IsFaceCoerciveAt K Φ xStar μStar`. -/
def HasFaceCoercivityAt (K : Set E) (Φ : E → E) (xStar : E) : Prop :=
  ∃ μStar : ℝ, IsFaceCoerciveAt K Φ xStar μStar

theorem hasFaceCoercivityAt_def (K : Set E) (Φ : E → E) (xStar : E) :
    HasFaceCoercivityAt K Φ xStar = ∃ μStar : ℝ, IsFaceCoerciveAt K Φ xStar μStar := by rfl

@[simp, grind =]
theorem hasFaceCoercivityAt_iff {K : Set E} {Φ : E → E} {xStar : E} :
    HasFaceCoercivityAt K Φ xStar ↔ ∃ μStar : ℝ, IsFaceCoerciveAt K Φ xStar μStar := by rfl

end LMOAndExposedFace

/-! ### Frank--Wolfe and Dual (Minty) VI Gaps -/

section Gaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Frank--Wolfe (primal) variational inequality gap
$V(x) := \max_{s \in K} \langle \Phi(x), x - s \rangle$. -/
noncomputable def fwGap (K : Set E) (Φ : E → E) (x : E) : ℝ :=
  sSup ((fun s ↦ ⟪Φ x, x - s⟫_ℝ) '' K)

theorem fwGap_def (K : Set E) (Φ : E → E) (x : E) :
    fwGap K Φ x = sSup ((fun s ↦ ⟪Φ x, x - s⟫_ℝ) '' K) := by rfl

/-- The dual (Minty) variational inequality gap
$G(x) := \max_{s \in K} \langle \Phi(s), x - s \rangle$. -/
noncomputable def dualGap (K : Set E) (Φ : E → E) (x : E) : ℝ :=
  sSup ((fun s ↦ ⟪Φ s, x - s⟫_ℝ) '' K)

theorem dualGap_def (K : Set E) (Φ : E → E) (x : E) :
    dualGap K Φ x = sSup ((fun s ↦ ⟪Φ s, x - s⟫_ℝ) '' K) := by rfl

theorem bddAbove_fwGap_image {K : Set E} (hK : IsCompact K) (Φ : E → E) (x : E) :
    BddAbove ((fun s ↦ ⟪Φ x, x - s⟫_ℝ) '' K) :=
  (hK.image (continuous_const.inner (continuous_const.sub continuous_id))).bddAbove

theorem bddAbove_dualGap_image {K : Set E} (hK : IsCompact K) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) (x : E) :
    BddAbove ((fun s ↦ ⟪Φ s, x - s⟫_ℝ) '' K) :=
  (hK.image_of_continuousOn
    (hΦ.inner (continuousOn_const.sub continuousOn_id))).bddAbove

theorem le_fwGap {K : Set E} (hK : IsCompact K) (Φ : E → E) (x : E) {s : E} (hs : s ∈ K) :
    ⟪Φ x, x - s⟫_ℝ ≤ fwGap K Φ x :=
  le_csSup (bddAbove_fwGap_image hK Φ x) (mem_image_of_mem _ hs)

theorem fwGap_le_iff {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (Φ : E → E)
    {x : E} {c : ℝ} :
    fwGap K Φ x ≤ c ↔ ∀ s ∈ K, ⟪Φ x, x - s⟫_ℝ ≤ c := by
  rw [fwGap_def, csSup_le_iff (bddAbove_fwGap_image hK Φ x) (hne.image _)]
  simp

theorem exists_mem_eq_fwGap {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (Φ : E → E) (x : E) : ∃ s ∈ K, ⟪Φ x, x - s⟫_ℝ = fwGap K Φ x := by
  have hcomp : IsCompact ((fun s ↦ ⟪Φ x, x - s⟫_ℝ) '' K) :=
    hK.image (continuous_const.inner (𝕜 := ℝ) (continuous_const.sub continuous_id))
  exact (mem_image _ _ _).mp (hcomp.sSup_mem (hne.image _))

theorem fwGap_eq_inner_of_mem_lmoSet {K : Set E} (hK : IsCompact K) (Φ : E → E) {x s : E}
    (hs : s ∈ lmoSet K (Φ x)) : fwGap K Φ x = ⟪Φ x, x - s⟫_ℝ := by
  apply le_antisymm
  · refine (fwGap_le_iff hK ⟨s, hs.1⟩ Φ).mpr fun v hv ↦ ?_
    have h := hs.2 v hv
    rw [inner_sub_right, inner_sub_right]
    linarith
  · exact le_fwGap hK Φ x hs.1

theorem fwGap_nonneg {K : Set E} (hK : IsCompact K) (Φ : E → E) {x : E} (hx : x ∈ K) :
    0 ≤ fwGap K Φ x := by
  simpa using le_fwGap hK Φ x hx

theorem fwGap_eq_zero_iff {K : Set E} (hK : IsCompact K) {Φ : E → E} {x : E} (hx : x ∈ K) :
    fwGap K Φ x = 0 ↔ GameTheory.IsVariationalInequalitySol K Φ x := by
  constructor
  · intro h0
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h := le_fwGap hK Φ x hy
    rw [h0, inner_sub_right, sub_nonpos] at h
    rw [inner_sub_right, sub_nonneg]
    exact h
  · intro hsol
    apply le_antisymm
    · refine (fwGap_le_iff hK ⟨x, hx⟩ Φ).mpr fun s hs ↦ ?_
      have h := hsol.inner_nonneg hs
      rw [inner_sub_right] at h ⊢
      linarith
    · exact fwGap_nonneg hK Φ hx

/-- Lipschitz-type perturbation bound for `fwGap` on a bounded set. -/
theorem fwGap_sub_fwGap_le {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (Φ : E → E) {D : ℝ} (hD : ∀ s ∈ K, ‖s‖ ≤ D) {a : E} (ha : a ∈ K) (b : E) :
    fwGap K Φ a - fwGap K Φ b ≤ ‖Φ a - Φ b‖ * (2 * D) + ‖Φ b‖ * ‖a - b‖ := by
  obtain ⟨s, hsK, hs_eq⟩ := exists_mem_eq_fwGap hK hne Φ a
  have hsb := le_fwGap hK Φ b hsK
  have h_ident : ⟪Φ a, a - s⟫_ℝ - ⟪Φ b, b - s⟫_ℝ =
      ⟪Φ a - Φ b, a - s⟫_ℝ + ⟪Φ b, a - b⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  have has : ‖a - s‖ ≤ 2 * D := by
    calc ‖a - s‖ ≤ ‖a‖ + ‖s‖ := norm_sub_le a s
      _ ≤ D + D := add_le_add (hD a ha) (hD s hsK)
      _ = 2 * D := by ring
  have hdiff : ⟪Φ a, a - s⟫_ℝ - ⟪Φ b, b - s⟫_ℝ ≤
      ‖Φ a - Φ b‖ * (2 * D) + ‖Φ b‖ * ‖a - b‖ := by
    rw [h_ident]
    exact add_le_add
      ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left has (norm_nonneg _)))
      (real_inner_le_norm _ _)
  linarith

theorem continuousOn_fwGap {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) : ContinuousOn (fwGap K Φ) K := by
  rw [Metric.continuousOn_iff]
  obtain ⟨D, hD0, hD⟩ := hK.isBounded.exists_pos_norm_le
  intro x hx ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, hδ₁, hΦδ⟩ := Metric.continuousOn_iff.mp hΦ x hx (ε / 4 / (2 * D))
    (div_pos hε4 (by positivity))
  let δ₂ : ℝ := ε / 4 / (‖Φ x‖ + 1)
  have hδ₂ : 0 < δ₂ := div_pos hε4 (by positivity)
  let δ₃ : ℝ := ε / 4 / (ε / 4 / (2 * D) + ‖Φ x‖ + 1)
  have hδ₃ : 0 < δ₃ := div_pos hε4 (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun y hy hdist ↦ ?_⟩
  have hd1 : dist y x < δ₁ := hdist.trans_le (min_le_left _ _)
  have hd2 : dist y x < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : dist y x < δ₃ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hΦyx : ‖Φ y - Φ x‖ < ε / 4 / (2 * D) := by
    simpa [dist_eq_norm] using hΦδ y hy hd1
  have hterm1 : ‖Φ y - Φ x‖ * (2 * D) < ε / 4 :=
    (mul_lt_mul_of_pos_right hΦyx (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hterm2 : ‖Φ x‖ * ‖y - x‖ < ε / 4 := by
    rw [dist_eq_norm] at hd2
    calc ‖Φ x‖ * ‖y - x‖ ≤ (‖Φ x‖ + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖Φ x‖ + 1) * δ₂ := mul_lt_mul_of_pos_left hd2 (by positivity)
      _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
  have hterm3 : ‖Φ y‖ * ‖x - y‖ < ε / 4 := by
    rw [dist_eq_norm] at hd3
    have hΦy : ‖Φ y‖ ≤ ε / 4 / (2 * D) + ‖Φ x‖ + 1 := by
      have := norm_le_insert' (Φ y) (Φ x)
      linarith
    rw [norm_sub_rev]
    calc ‖Φ y‖ * ‖y - x‖ ≤ (ε / 4 / (2 * D) + ‖Φ x‖ + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hΦy (norm_nonneg _)
      _ < (ε / 4 / (2 * D) + ‖Φ x‖ + 1) * δ₃ := mul_lt_mul_of_pos_left hd3 (by positivity)
      _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
  have hb1 := fwGap_sub_fwGap_le hK hne Φ hD hy x
  have hb2 := fwGap_sub_fwGap_le hK hne Φ hD hx y
  rw [norm_sub_rev (Φ x) (Φ y)] at hb2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem le_dualGap {K : Set E} (hK : IsCompact K) {Φ : E → E} (hΦ : ContinuousOn Φ K)
    (x : E) {s : E} (hs : s ∈ K) : ⟪Φ s, x - s⟫_ℝ ≤ dualGap K Φ x :=
  le_csSup (bddAbove_dualGap_image hK hΦ x) (mem_image_of_mem _ hs)

theorem dualGap_le_iff {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) {x : E} {c : ℝ} :
    dualGap K Φ x ≤ c ↔ ∀ s ∈ K, ⟪Φ s, x - s⟫_ℝ ≤ c := by
  rw [dualGap_def, csSup_le_iff (bddAbove_dualGap_image hK hΦ x) (hne.image _)]
  simp

theorem exists_mem_eq_dualGap {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) (x : E) : ∃ s ∈ K, ⟪Φ s, x - s⟫_ℝ = dualGap K Φ x := by
  have hcomp : IsCompact ((fun s ↦ ⟪Φ s, x - s⟫_ℝ) '' K) :=
    hK.image_of_continuousOn (hΦ.inner (𝕜 := ℝ) (continuousOn_const.sub continuousOn_id))
  exact (mem_image _ _ _).mp (hcomp.sSup_mem (hne.image _))

theorem dualGap_nonneg {K : Set E} (hK : IsCompact K) {Φ : E → E} (hΦ : ContinuousOn Φ K)
    {x : E} (hx : x ∈ K) : 0 ≤ dualGap K Φ x := by
  simpa using le_dualGap hK hΦ x hx

theorem dualGap_le_fwGap {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {x : E} (hx : x ∈ K) : dualGap K Φ x ≤ fwGap K Φ x := by
  refine (dualGap_le_iff hK hne hΦ).mpr fun s hs ↦ ?_
  have hm := hmono x hx s hs
  have hle := le_fwGap hK Φ x hs
  rw [inner_sub_left] at hm
  linarith

theorem dualGap_eq_zero_iff {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) {Φ : E → E}
    (hΦ : ContinuousOn Φ K) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {x : E} (hx : x ∈ K) :
    dualGap K Φ x = 0 ↔ GameTheory.IsVariationalInequalitySol K Φ x := by
  rw [GameTheory.isVariationalInequalitySol_iff_minty hconv hmono hΦ]
  constructor
  · intro h0
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h := le_dualGap hK hΦ x hy
    rw [h0, inner_sub_right] at h
    rw [inner_sub_right]
    linarith
  · rintro ⟨_, hminty⟩
    apply le_antisymm
    · refine (dualGap_le_iff hK ⟨x, hx⟩ hΦ).mpr fun s hs ↦ ?_
      have h := hminty s hs
      rw [inner_sub_right] at h ⊢
      linarith
    · exact dualGap_nonneg hK hΦ hx

end Gaps

/-! ### Step-Size Schedules, Rescaling Factors, and Trajectories -/

section Schedules

/-- Open-loop reciprocal step size $\gamma_k = \alpha / (k + \beta)$. -/
noncomputable def reciprocalStep (α β : ℝ) (k : ℕ) : ℝ :=
  α / ((k : ℝ) + β)

theorem reciprocalStep_def (α β : ℝ) (k : ℕ) :
    reciprocalStep α β k = α / ((k : ℝ) + β) := by rfl

@[simp, grind =]
theorem reciprocalStep_apply (α β : ℝ) (k : ℕ) :
    reciprocalStep α β k = α / ((k : ℝ) + β) := by rfl

/-- A deterministic step-size schedule is admissible if $0 < \gamma_k \le 1$ for all $k$,
$\gamma_k \to 0$, and $\sum_k \gamma_k = \infty$ (`¬ Summable γ`). -/
def IsAdmissibleSchedule (γ : ℕ → ℝ) : Prop :=
  (∀ k, 0 < γ k ∧ γ k ≤ 1) ∧ Tendsto γ atTop (𝓝 0) ∧ ¬ Summable γ

theorem isAdmissibleSchedule_def (γ : ℕ → ℝ) :
    IsAdmissibleSchedule γ =
      ((∀ k, 0 < γ k ∧ γ k ≤ 1) ∧ Tendsto γ atTop (𝓝 0) ∧ ¬ Summable γ) := by rfl

@[simp, grind =]
theorem isAdmissibleSchedule_iff {γ : ℕ → ℝ} :
    IsAdmissibleSchedule γ ↔
      (∀ k, 0 < γ k ∧ γ k ≤ 1) ∧ Tendsto γ atTop (𝓝 0) ∧ ¬ Summable γ := by rfl

theorem IsAdmissibleSchedule.pos {γ : ℕ → ℝ} (h : IsAdmissibleSchedule γ) (k : ℕ) : 0 < γ k :=
  (h.1 k).1

theorem IsAdmissibleSchedule.le_one {γ : ℕ → ℝ} (h : IsAdmissibleSchedule γ) (k : ℕ) : γ k ≤ 1 :=
  (h.1 k).2

theorem IsAdmissibleSchedule.tendsto_zero {γ : ℕ → ℝ} (h : IsAdmissibleSchedule γ) :
    Tendsto γ atTop (𝓝 0) := h.2.1

theorem IsAdmissibleSchedule.not_summable {γ : ℕ → ℝ} (h : IsAdmissibleSchedule γ) :
    ¬ Summable γ := h.2.2

theorem IsAdmissibleSchedule.tendsto_sum_atTop {γ : ℕ → ℝ} (h : IsAdmissibleSchedule γ) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, γ k) atTop atTop :=
  not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (h.pos k).le) |>.mp h.not_summable

/-- Schedule rescaling factor $\rho_k := (\prod_{j=n}^{k-1} (1 - \gamma_j))^{-1}$ normalized by
$\rho_n = 1$. -/
noncomputable def scheduleRho (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.Ico n k, (1 - γ j))⁻¹

theorem scheduleRho_def (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) :
    scheduleRho n γ k = (∏ j ∈ Finset.Ico n k, (1 - γ j))⁻¹ := by rfl

@[simp]
theorem scheduleRho_self (n : ℕ) (γ : ℕ → ℝ) : scheduleRho n γ n = 1 := by
  simp [scheduleRho]

@[simp]
theorem inv_scheduleRho (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) :
    (scheduleRho n γ k)⁻¹ = ∏ j ∈ Finset.Ico n k, (1 - γ j) := by
  rw [scheduleRho_def, inv_inv]

theorem scheduleRho_succ {n k : ℕ} (h : n ≤ k) (γ : ℕ → ℝ) :
    scheduleRho n γ (k + 1) = scheduleRho n γ k / (1 - γ k) := by
  rw [scheduleRho_def, scheduleRho_def, Finset.prod_Ico_succ_top h, mul_inv, div_eq_mul_inv]

theorem scheduleRho_pos {n k : ℕ} {γ : ℕ → ℝ} (hγ : ∀ j ≥ n, γ j < 1) :
    0 < scheduleRho n γ k := by
  rw [scheduleRho_def, inv_pos]
  exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hγ j (Finset.mem_Ico.mp hj).1)

theorem scheduleRho_succ_mul_one_sub {n k : ℕ} (h : n ≤ k) {γ : ℕ → ℝ} (hγ : γ k < 1) :
    scheduleRho n γ (k + 1) * (1 - γ k) = scheduleRho n γ k := by
  rw [scheduleRho_succ h, div_mul_cancel₀ _ (sub_ne_zero.mpr hγ.ne')]

/-- Rescaled step weight $w_k := \rho_{k+1} \gamma_k$. -/
noncomputable def scheduleWeight (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  scheduleRho n γ (k + 1) * γ k

theorem scheduleWeight_def (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) :
    scheduleWeight n γ k = scheduleRho n γ (k + 1) * γ k := by rfl

/-- Running maximum rescaled weight $W_m := \max_{n \le k < m} w_k$. -/
noncomputable def scheduleMaxWeight (n : ℕ) (γ : ℕ → ℝ) (m : ℕ) : ℝ :=
  sSup (scheduleWeight n γ '' Set.Ico n m)

theorem scheduleMaxWeight_def (n : ℕ) (γ : ℕ → ℝ) (m : ℕ) :
    scheduleMaxWeight n γ m = sSup (scheduleWeight n γ '' Set.Ico n m) := by rfl

theorem scheduleMaxWeight_eq_finset_sup' {n m : ℕ} (hnm : n < m) (γ : ℕ → ℝ) :
    scheduleMaxWeight n γ m =
      (Finset.Ico n m).sup' (Finset.nonempty_Ico.mpr hnm) (scheduleWeight n γ) := by
  have hfin : (scheduleWeight n γ '' Set.Ico n m).Finite := (Set.finite_Ico n m).image _
  have hne : (scheduleWeight n γ '' Set.Ico n m).Nonempty := (Set.nonempty_Ico.mpr hnm).image _
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨k, hk, rfl⟩
    exact Finset.le_sup' (scheduleWeight n γ) (Finset.mem_Ico.mpr hk)
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    exact le_csSup hfin.bddAbove (mem_image_of_mem _ (Finset.mem_Ico.mp hk))

theorem le_scheduleMaxWeight {n k m : ℕ} (hnk : n ≤ k) (hkm : k < m) (γ : ℕ → ℝ) :
    scheduleWeight n γ k ≤ scheduleMaxWeight n γ m := by
  rw [scheduleMaxWeight_eq_finset_sup' (hnk.trans_lt hkm)]
  exact Finset.le_sup' (scheduleWeight n γ) (Finset.mem_Ico.mpr ⟨hnk, hkm⟩)

theorem scheduleMaxWeight_le_iff {n m : ℕ} (hnm : n < m) {γ : ℕ → ℝ} {C : ℝ} :
    scheduleMaxWeight n γ m ≤ C ↔ ∀ k, n ≤ k → k < m → scheduleWeight n γ k ≤ C := by
  rw [scheduleMaxWeight_eq_finset_sup' hnm, Finset.sup'_le_iff]
  simp

/-- Two-mechanism lower-bound schedule factor $q_k := \max\{\gamma_k, \rho_k^{-1}\}$. -/
noncomputable def scheduleRateFactor (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (γ k) (scheduleRho n γ k)⁻¹

theorem scheduleRateFactor_def (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) :
    scheduleRateFactor n γ k = max (γ k) (scheduleRho n γ k)⁻¹ := by rfl

/-- Euler Gamma-normalized rescaling factor
$\rho_k := \frac{\Gamma(k + \beta)}{\Gamma(\alpha + 1) \Gamma(k + \beta - \alpha)}$. -/
noncomputable def gammaRho (α β : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma ((k : ℝ) + β) / (Real.Gamma (α + 1) * Real.Gamma ((k : ℝ) + β - α))

theorem gammaRho_def (α β : ℝ) (k : ℕ) :
    gammaRho α β k =
      Real.Gamma ((k : ℝ) + β) / (Real.Gamma (α + 1) * Real.Gamma ((k : ℝ) + β - α)) := by rfl

/-- Euler Gamma-normalized step weight
$w_k := \frac{\Gamma(k + \beta)}{\Gamma(\alpha) \Gamma(k + \beta + 1 - \alpha)}$. -/
noncomputable def gammaWeight (α β : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma ((k : ℝ) + β) / (Real.Gamma α * Real.Gamma ((k : ℝ) + β + 1 - α))

theorem gammaWeight_def (α β : ℝ) (k : ℕ) :
    gammaWeight α β k =
      Real.Gamma ((k : ℝ) + β) / (Real.Gamma α * Real.Gamma ((k : ℝ) + β + 1 - α)) := by rfl

end Schedules

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General exact-LMO Frank--Wolfe trajectory (`\mathfrak{X}`, allowing arbitrary minimizers
$s_k \in \mathcal{B}(\Phi(x_k))$). -/
def IsGeneralFWTrajectory (K : Set E) (Φ : E → E) (γ : ℕ → ℝ) (x s : ℕ → E) : Prop :=
  x 0 ∈ K ∧ (∀ k, s k ∈ lmoSet K (Φ (x k))) ∧
    ∀ k, x (k + 1) = x k + γ k • (s k - x k)

theorem isGeneralFWTrajectory_def (K : Set E) (Φ : E → E) (γ : ℕ → ℝ) (x s : ℕ → E) :
    IsGeneralFWTrajectory K Φ γ x s =
      (x 0 ∈ K ∧ (∀ k, s k ∈ lmoSet K (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k)) := by rfl

@[simp, grind =]
theorem isGeneralFWTrajectory_iff {K : Set E} {Φ : E → E} {γ : ℕ → ℝ} {x s : ℕ → E} :
    IsGeneralFWTrajectory K Φ γ x s ↔
      x 0 ∈ K ∧ (∀ k, s k ∈ lmoSet K (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k) := by rfl

/-- Exact vertex-returning Frank--Wolfe trajectory (`\eqref{eq:FW-intro}`):
$x_0 \in K$, $s_k \in \mathrm{vert}(K) \cap \mathcal{B}(\Phi(x_k))$, and
$x_{k+1} = x_k + \gamma_k (s_k - x_k)$. -/
def IsVertexFWTrajectory (K : Set E) (Φ : E → E) (γ : ℕ → ℝ) (x s : ℕ → E) : Prop :=
  x 0 ∈ K ∧ (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ lmoSet K (Φ (x k))) ∧
    ∀ k, x (k + 1) = x k + γ k • (s k - x k)

theorem isVertexFWTrajectory_def (K : Set E) (Φ : E → E) (γ : ℕ → ℝ) (x s : ℕ → E) :
    IsVertexFWTrajectory K Φ γ x s =
      (x 0 ∈ K ∧ (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ lmoSet K (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k)) := by rfl

@[simp, grind =]
theorem isVertexFWTrajectory_iff {K : Set E} {Φ : E → E} {γ : ℕ → ℝ} {x s : ℕ → E} :
    IsVertexFWTrajectory K Φ γ x s ↔
      x 0 ∈ K ∧ (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ lmoSet K (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k) := by rfl

theorem IsVertexFWTrajectory.isGeneralFWTrajectory {K : Set E} {Φ : E → E} {γ : ℕ → ℝ}
    {x s : ℕ → E} (h : IsVertexFWTrajectory K Φ γ x s) :
    IsGeneralFWTrajectory K Φ γ x s :=
  ⟨h.1, fun k ↦ (h.2.1 k).2, h.2.2⟩

/-- Inexact vertex-returning Frank--Wolfe trajectory (`\eqref{eq:inexact-fw}`):
$x_0 \in K$, $s_k \in \mathrm{vert}(K) \cap \mathcal{B}_{\delta_k}(\Phi(x_k))$, and
$x_{k+1} = x_k + \gamma_k (s_k - x_k)$. -/
def IsInexactVertexFWTrajectory (K : Set E) (Φ : E → E) (γ δ : ℕ → ℝ)
    (x s : ℕ → E) : Prop :=
  x 0 ∈ K ∧ (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ approxLmoSet K (δ k) (Φ (x k))) ∧
    ∀ k, x (k + 1) = x k + γ k • (s k - x k)

theorem isInexactVertexFWTrajectory_def (K : Set E) (Φ : E → E) (γ δ : ℕ → ℝ) (x s : ℕ → E) :
    IsInexactVertexFWTrajectory K Φ γ δ x s =
      (x 0 ∈ K ∧ (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ approxLmoSet K (δ k) (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k)) := by rfl

@[simp, grind =]
theorem isInexactVertexFWTrajectory_iff {K : Set E} {Φ : E → E} {γ δ : ℕ → ℝ} {x s : ℕ → E} :
    IsInexactVertexFWTrajectory K Φ γ δ x s ↔
      x 0 ∈ K ∧ (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ approxLmoSet K (δ k) (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k) := by rfl

theorem IsVertexFWTrajectory.isInexactVertexFWTrajectory_zero {K : Set E} {Φ : E → E}
    {γ : ℕ → ℝ} {x s : ℕ → E} (h : IsVertexFWTrajectory K Φ γ x s) :
    IsInexactVertexFWTrajectory K Φ γ (fun _ ↦ 0) x s := by
  refine ⟨h.1, fun k ↦ ⟨(h.2.1 k).1, ?_⟩, h.2.2⟩
  simpa using (h.2.1 k).2

/-- Delayed and noisy vertex-returning Frank--Wolfe trajectory (`cor:delays`). -/
def IsDelayedVertexFWTrajectory (K : Set E) (Φ : E → E) (γ : ℕ → ℝ)
    (τ : ℕ) (E₀ H₀ : ℝ) (x s ΦHat : ℕ → E) (j : ℕ → ℕ) : Prop :=
  x 0 ∈ K ∧
    (∀ k, k - τ ≤ j k ∧ j k ≤ k) ∧
    (∀ k, ‖ΦHat k - Φ (x (j k))‖ ≤ E₀ / ((k : ℝ) + 1)) ∧
    (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ approxLmoSet K (H₀ / ((k : ℝ) + 1)) (ΦHat k)) ∧
    ∀ k, x (k + 1) = x k + γ k • (s k - x k)

theorem isDelayedVertexFWTrajectory_def (K : Set E) (Φ : E → E) (γ : ℕ → ℝ)
    (τ : ℕ) (E₀ H₀ : ℝ) (x s ΦHat : ℕ → E) (j : ℕ → ℕ) :
    IsDelayedVertexFWTrajectory K Φ γ τ E₀ H₀ x s ΦHat j =
      (x 0 ∈ K ∧
        (∀ k, k - τ ≤ j k ∧ j k ≤ k) ∧
        (∀ k, ‖ΦHat k - Φ (x (j k))‖ ≤ E₀ / ((k : ℝ) + 1)) ∧
        (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ approxLmoSet K (H₀ / ((k : ℝ) + 1)) (ΦHat k)) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k)) := by rfl

@[simp, grind =]
theorem isDelayedVertexFWTrajectory_iff {K : Set E} {Φ : E → E} {γ : ℕ → ℝ}
    {τ : ℕ} {E₀ H₀ : ℝ} {x s ΦHat : ℕ → E} {j : ℕ → ℕ} :
    IsDelayedVertexFWTrajectory K Φ γ τ E₀ H₀ x s ΦHat j ↔
      x 0 ∈ K ∧
        (∀ k, k - τ ≤ j k ∧ j k ≤ k) ∧
        (∀ k, ‖ΦHat k - Φ (x (j k))‖ ≤ E₀ / ((k : ℝ) + 1)) ∧
        (∀ k, s k ∈ K.extremePoints ℝ ∧ s k ∈ approxLmoSet K (H₀ / ((k : ℝ) + 1)) (ΦHat k)) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k) := by rfl

/-- Feasibility of any convex-averaging update sequence in `K`. -/
theorem mem_of_convex_step {K : Set E} (hconv : Convex ℝ K) {γ : ℕ → ℝ}
    (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) {x s : ℕ → E} (hx0 : x 0 ∈ K) (hs : ∀ k, s k ∈ K)
    (hstep : ∀ k, x (k + 1) = x k + γ k • (s k - x k)) : ∀ k, x k ∈ K := by
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rw [hstep k]
    have h_eq : x k + γ k • (s k - x k) = (1 - γ k) • x k + γ k • s k := by
      rw [sub_smul, smul_sub, one_smul]
      abel
    rw [h_eq]
    exact hconv ih (hs k) (sub_nonneg.mpr (hγ k).2) (hγ k).1 (sub_add_cancel 1 (γ k))

/-- Existence of a feasible exact vertex-returning Frank--Wolfe trajectory from any initial point
`x₀ ∈ K` on a nonempty convex polytope `K`. -/
theorem exists_isVertexFWTrajectory [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsPolytope K)
    (Φ : E → E) {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ x s : ℕ → E, x 0 = x₀ ∧ IsVertexFWTrajectory K Φ γ x s ∧ ∀ k, x k ∈ K := by
  classical
  have hne : K.Nonempty := ⟨x₀, hx₀⟩
  choose v hv using fun p : E ↦ extremePoints_inter_lmoSet_nonempty hK hne p
  let x : ℕ → E := Nat.rec x₀ fun k xk ↦ xk + γ k • (v (Φ xk) - xk)
  let s : ℕ → E := fun k ↦ v (Φ (x k))
  refine ⟨x, s, rfl, ⟨hx₀, fun k ↦ hv (Φ (x k)), fun _ ↦ rfl⟩, ?_⟩
  exact mem_of_convex_step hK.convex hγ hx₀ (fun k ↦ (hv (Φ (x k))).2.1) fun _ ↦ rfl

/-- Existence of a feasible delayed vertex-returning Frank--Wolfe trajectory from any initial
point `x₀ ∈ K` on a nonempty convex polytope `K` for any delay bound `τ` and nonnegative error
constants `E₀, H₀ ≥ 0`. -/
theorem exists_isDelayedVertexFWTrajectory [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex.IsPolytope K) (Φ : E → E) {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (τ : ℕ) {E₀ H₀ : ℝ} (hE₀ : 0 ≤ E₀) (hH₀ : 0 ≤ H₀) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ (x s ΦHat : ℕ → E) (j : ℕ → ℕ),
      x 0 = x₀ ∧ IsDelayedVertexFWTrajectory K Φ γ τ E₀ H₀ x s ΦHat j := by
  obtain ⟨x, s, hx0, htraj, _⟩ := exists_isVertexFWTrajectory hK Φ hγ hx₀
  rw [isVertexFWTrajectory_iff] at htraj
  refine ⟨x, s, fun k ↦ Φ (x k), fun k ↦ k, hx0, htraj.1,
    fun k ↦ ⟨Nat.sub_le k τ, le_rfl⟩,
    fun k ↦ by simpa using div_nonneg hE₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1).le,
    fun k ↦ ⟨(htraj.2.1 k).1,
      lmoSet_subset_approxLmoSet (div_nonneg hH₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1).le)
        (Φ (x k)) (htraj.2.1 k).2⟩,
    htraj.2.2⟩

end Trajectories

/-! ### Sustained Gap-Accuracy Tail Counts -/

section TailCounts

variable {α : Type*}

/-- Set of horizon indices `N` from which the residual `R (x k)` stays at most `ε`. -/
def tailAccuracySet (R : α → ℝ) (ε : ℝ) (x : ℕ → α) : Set ℕ :=
  {N : ℕ | ∀ k ≥ N, R (x k) ≤ ε}

theorem tailAccuracySet_def (R : α → ℝ) (ε : ℝ) (x : ℕ → α) :
    tailAccuracySet R ε x = {N : ℕ | ∀ k ≥ N, R (x k) ≤ ε} := by rfl

@[simp, grind =]
theorem mem_tailAccuracySet_iff {R : α → ℝ} {ε : ℝ} {x : ℕ → α} {N : ℕ} :
    N ∈ tailAccuracySet R ε x ↔ ∀ k ≥ N, R (x k) ≤ ε := by rfl

/-- Sustained gap-accuracy tail index
$N_{\mathrm{tail}}^R(\varepsilon; x) := \min\{N \in \mathbb{N}_0 :
  R(x_k) \le \varepsilon \;\forall k \ge N\}$. -/
noncomputable def tailAccuracyCount (R : α → ℝ) (ε : ℝ) (x : ℕ → α) : ℕ :=
  sInf (tailAccuracySet R ε x)

theorem tailAccuracyCount_def (R : α → ℝ) (ε : ℝ) (x : ℕ → α) :
    tailAccuracyCount R ε x = sInf (tailAccuracySet R ε x) := by rfl

theorem tailAccuracySet_nonempty_of_tendsto_zero {R : α → ℝ} {x : ℕ → α}
    (h : Tendsto (fun k ↦ R (x k)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    (tailAccuracySet R ε x).Nonempty := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk' := hN k hk
  rw [Real.dist_eq, sub_zero] at hk'
  exact (le_abs_self _).trans hk'.le

theorem tailAccuracyCount_mem {R : α → ℝ} {ε : ℝ} {x : ℕ → α}
    (hne : (tailAccuracySet R ε x).Nonempty) :
    tailAccuracyCount R ε x ∈ tailAccuracySet R ε x :=
  Nat.sInf_mem hne

theorem tailAccuracyCount_le {R : α → ℝ} {ε : ℝ} {x : ℕ → α} {N : ℕ}
    (hN : N ∈ tailAccuracySet R ε x) : tailAccuracyCount R ε x ≤ N :=
  Nat.sInf_le hN

end TailCounts

end Papers.arxiv_2610_17127
