module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21243.LovaszProperties
public import PaperLib.Optimization.GameTheory.ZeroSum
import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Saddle-Point Existence, Duality Gaps, and Illustrative Examples

Formalization of the gap inequalities, minimax and saddle-point theory, and illustrative examples
from `mm_subm_conc.tex` (`arXiv:2601.21243v5`) under standard Lean
axioms:

* Gap inequalities $0 \le R(\bar{S}, \bar{y}) \le D(\bar{S}, \bar{y})$ and coincidence of exact
  discrete saddle points with $\varepsilon = 0$ saddle points.
* Weak minimax inequality, Sion minimax equality and continuous
  saddle-point existence for `lovaszKernel f` on `[0,1]^n × Y`, and discrete saddle-point
  existence under the vertex condition `\label{eq:ver1}`.
* Sufficient conditions (i)–(iii) for `\label{eq:ver1}` and discrete saddle-point existence,
  together with a $2 \times 2$ concrete witness
  (`exists_saddle_existence_witness`).
* Appendix B examples: `fNoSaddle` without a discrete saddle point, its mixed-strategy Nash
  resolution via `Convexity.StdSimplex`, and
  `fWithSaddle` admitting a discrete saddle point.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2601_21243

/-! ### Gap inequalities and $\varepsilon = 0$ equivalence -/

section GapInequalities

/-- Nonnegativity of the discrete restricted gap $R(\bar{S}, \bar{y}) \ge 0$ at any
$\bar{y} \in \mathcal{Y}$ when $(S^\ast, y^\ast)$ is a discrete saddle point. -/
theorem discreteRestrictedGap_nonneg {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {SStar : Finset (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsDiscreteSaddlePoint Y f SStar yStar)
    {S : Finset (Fin n)} {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Y) :
    0 ≤ discreteRestrictedGap f SStar yStar S y := by
  rw [discreteRestrictedGap_def]
  obtain ⟨_, h⟩ := isDiscreteSaddlePoint_iff.mp hsaddle
  linarith [(h S y hy).1, (h S y hy).2]

/-- Upper bound $R(\bar{S}, \bar{y}) \le D(\bar{S}, \bar{y})$ of the discrete restricted gap by
the discrete duality gap. -/
theorem discreteRestrictedGap_le_discreteDualityGap {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {SStar : Finset (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsDiscreteSaddlePoint Y f SStar yStar)
    {S : Finset (Fin n)} (hbdd : BddAbove ((fun y' ↦ f S y') '' Y))
    {y : EuclideanSpace ℝ (Fin m)} :
    discreteRestrictedGap f SStar yStar S y ≤ discreteDualityGap Y f S y := by
  rw [discreteRestrictedGap_def, discreteDualityGap_def, discretePhiBar_def,
    discretePhiUnder_def]
  obtain ⟨hyStar, _⟩ := isDiscreteSaddlePoint_iff.mp hsaddle
  have hbar : f S yStar ≤ sSup ((fun y' ↦ f S y') '' Y) := le_csSup hbdd ⟨yStar, hyStar, rfl⟩
  have hunder : sInf ((fun T ↦ f T y) '' Set.univ) ≤ f SStar y :=
    csInf_le (Set.toFinite _).bddBelow ⟨SStar, Set.mem_univ _, rfl⟩
  linarith

/-- Combined bounds $0 \le R(\bar{S}, \bar{y}) \le D(\bar{S}, \bar{y})$. -/
theorem discreteRestrictedGap_nonneg_and_le_dualityGap {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {SStar : Finset (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsDiscreteSaddlePoint Y f SStar yStar)
    {S : Finset (Fin n)} (hbdd : BddAbove ((fun y' ↦ f S y') '' Y))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Y) :
    0 ≤ discreteRestrictedGap f SStar yStar S y ∧
      discreteRestrictedGap f SStar yStar S y ≤ discreteDualityGap Y f S y :=
  ⟨discreteRestrictedGap_nonneg hsaddle hy,
    discreteRestrictedGap_le_discreteDualityGap hsaddle hbdd⟩

/-- Nonnegativity of the discrete duality gap $0 \le D(S, y)$ for feasible $y \in \mathcal{Y}$
whenever $y' \mapsto f(S, y')$ is bounded above on $\mathcal{Y}$. -/
theorem discreteDualityGap_nonneg {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Finset (Fin n)} (hbdd : BddAbove ((fun y' ↦ f S y') '' Y))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Y) :
    0 ≤ discreteDualityGap Y f S y := by
  rw [discreteDualityGap_def, discretePhiBar_def, discretePhiUnder_def]
  have hbar : f S y ≤ sSup ((fun y' ↦ f S y') '' Y) := le_csSup hbdd ⟨y, hy, rfl⟩
  have hunder : sInf ((fun T ↦ f T y) '' Set.univ) ≤ f S y :=
    csInf_le (Set.toFinite _).bddBelow ⟨S, Set.mem_univ _, rfl⟩
  linarith

/-- Coincidence of exact discrete saddle points and
$\varepsilon = 0$ approximate saddle points. -/
theorem isDiscreteSaddlePoint_iff_isEpsSaddlePoint_zero {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y))
    {SStar : Finset (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)} :
    IsDiscreteSaddlePoint Y f SStar yStar ↔ IsEpsSaddlePoint Y f 0 SStar yStar := by
  rw [isDiscreteSaddlePoint_iff, isEpsSaddlePoint_iff, discreteDualityGap_def,
    discretePhiBar_def, discretePhiUnder_def, sub_nonpos]
  have hbdd : BddAbove ((fun y ↦ f SStar y) '' Y) :=
    (hY_comp.image_of_continuousOn (hcont SStar).continuousOn).bddAbove
  refine ⟨fun ⟨hyStar, hs⟩ ↦ ⟨hyStar, ?_⟩, fun ⟨hyStar, hgap⟩ ↦ ⟨hyStar, fun S y hy ↦ ?_⟩⟩
  · trans f SStar yStar
    · exact csSup_le (hY_ne.image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ (hs SStar y hy).1
    · exact le_csInf (Set.univ_nonempty.image _) fun _ ⟨S, _, h⟩ ↦ h ▸ (hs S yStar hyStar).2
  · exact ⟨(le_csSup hbdd ⟨y, hy, rfl⟩).trans (hgap.trans
        (csInf_le (Set.toFinite _).bddBelow ⟨SStar, Set.mem_univ _, rfl⟩)),
      (le_csSup hbdd ⟨yStar, hyStar, rfl⟩).trans (hgap.trans
        (csInf_le (Set.toFinite _).bddBelow ⟨S, Set.mem_univ _, rfl⟩))⟩

end GapInequalities

/-! ### Proposition `prp:ngs`: minimax theory and discrete saddle existence -/

section MinimaxAndSaddleExistence

/-- Weak minimax inequality:
$\sup_{y \in \mathcal{Y}} \min_{S \subset [n]} f(S, y) \le
\min_{S \subset [n]} \max_{y \in \mathcal{Y}} f(S, y)$. -/
theorem discrete_maximin_le_minimax {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hY_ne : Y.Nonempty)
    (hbdd : ∀ S : Finset (Fin n), BddAbove ((fun y ↦ f S y) '' Y)) :
    sSup ((fun y ↦ discretePhiUnder f y) '' Y) ≤
      sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) := by
  refine csSup_le (hY_ne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf (Set.univ_nonempty.image _) ?_
  rintro _ ⟨S, -, rfl⟩
  dsimp only
  rw [discretePhiUnder_def, discretePhiBar_def]
  trans f S y
  · exact csInf_le (Set.toFinite _).bddBelow ⟨S, Set.mem_univ _, rfl⟩
  · exact le_csSup (hbdd S) ⟨y, hy, rfl⟩

/-- Rewriting `GameTheory.maximinValue` of `lovaszKernel f` as the discrete maximin value. -/
theorem maximinValue_lovaszKernel_eq_sSup_discretePhiUnder {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    GameTheory.maximinValue (unitHypercube n) Y (lovaszKernel f) =
      sSup ((fun y ↦ discretePhiUnder f y) '' Y) := by
  rw [GameTheory.maximinValue_def]
  exact congrArg sSup (Set.image_congr fun y _ ↦ (discretePhiUnder_eq_sInf_lovaszKernel f y).symm)

/-- Rewriting the vertex minimax value of `lovaszKernel f` as the discrete minimax value. -/
theorem sInf_lovaszKernel_indicator_eq_sInf_discretePhiBar {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' (indicatorLp '' Set.univ)) =
      sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) := by
  rw [← Set.image_comp]
  refine congrArg sInf (Set.image_congr fun S _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [discretePhiBar_def]
  exact congrArg sSup (Set.image_congr fun y _ ↦ lovaszKernel_indicator f S y)

/-- Hypercube-to-vertex inequality for `lovaszKernel f`. -/
theorem minimaxValue_lovaszKernel_le_sInf_indicator {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) :
    GameTheory.minimaxValue (unitHypercube n) Y (lovaszKernel f) ≤
      sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' (indicatorLp '' Set.univ)) := by
  rw [GameTheory.minimaxValue_def]
  have hsub : indicatorLp '' Set.univ ⊆ unitHypercube n := by
    rintro _ ⟨S, -, rfl⟩
    exact indicatorLp_mem_unitHypercube S
  have hne : ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) ''
      (indicatorLp '' Set.univ)).Nonempty :=
    ⟨_, ⟨indicatorLp ∅, ⟨∅, Set.mem_univ _, rfl⟩, rfl⟩⟩
  have hbdd : BddBelow ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) ''
      unitHypercube n) := by
    obtain ⟨y₀, hy₀⟩ := hY_ne
    have hcont_xy := continuousOn_lovaszKernel hcont Y
    have hcont_x : ContinuousOn (fun x ↦ lovaszKernel f x y₀) (unitHypercube n) :=
      hcont_xy.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy₀⟩
    obtain ⟨B, hB⟩ := ((isCompact_unitHypercube n).image_of_continuousOn hcont_x).bddBelow
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hcont_y : ContinuousOn (fun y ↦ lovaszKernel f x y) Y :=
      hcont_xy.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩
    exact (hB ⟨x, hx, rfl⟩).trans
      (le_csSup (hY_comp.image_of_continuousOn hcont_y).bddAbove ⟨y₀, hy₀, rfl⟩)
  exact csInf_le_csInf hbdd hne (Set.image_mono hsub)

/-- **Sion minimax and continuous saddle-point theorem for `lovaszKernel f`**:
on $[0, 1]^n \times \mathcal{Y}$, `lovaszKernel f` admits a continuous saddle point
$(x^\ast, y^\ast)$ and satisfies strong minimax duality. -/
theorem lovasz_sion_minimax {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) :
    (∃ xStar ∈ unitHypercube n, ∃ yStar ∈ Y,
      IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) xStar yStar ∧
      GameTheory.maximinValue (unitHypercube n) Y (lovaszKernel f) =
        lovaszKernel f xStar yStar ∧
      lovaszKernel f xStar yStar =
        GameTheory.minimaxValue (unitHypercube n) Y (lovaszKernel f)) ∧
    GameTheory.maximinValue (unitHypercube n) Y (lovaszKernel f) =
      GameTheory.minimaxValue (unitHypercube n) Y (lovaszKernel f) := by
  have hcont_xy := continuousOn_lovaszKernel hcont Y
  have hconv : ∀ y ∈ Y, ConvexOn ℝ (unitHypercube n) (fun x ↦ lovaszKernel f x y) :=
    fun y _ ↦ (convexOn_lovaszKernel hf y).subset (Set.subset_univ _) (convex_unitHypercube n)
  have hconc : ∀ x ∈ unitHypercube n, ConcaveOn ℝ Y (fun y ↦ lovaszKernel f x y) :=
    fun _ hx ↦ (concaveOn_lovaszKernel hf hx).subset (Set.subset_univ _) hY_conv
  have hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ lovaszKernel f x y) (unitHypercube n) :=
    fun _ hy ↦ hcont_xy.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩
  obtain ⟨xStar, hxStar, yStar, hyStar, hsaddle, h1, h2⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
      (nonempty_unitHypercube n) (isCompact_unitHypercube n) hY_ne hY_comp hcont_xy
      (fun y hy ↦ (hconv y hy).quasiconvexOn) (fun x hx ↦ (hconc x hx).quasiconcaveOn)
  refine ⟨⟨xStar, hxStar, yStar, hyStar, hsaddle, h1, h2⟩,
    Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn (nonempty_unitHypercube n)
      hY_ne hY_comp (fun y hy ↦ ((isCompact_unitHypercube n).image_of_continuousOn
        (hcont_x y hy)).bddBelow) hcont_x hconv
      (fun x hx ↦ hcont_xy.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)
      hconc⟩

/-- Every discrete saddle point $(S^\ast, y^\ast)$ embeds as a continuous saddle point
$(\chi_{S^\ast}, y^\ast)$ of `lovaszKernel f` on $[0, 1]^n \times \mathcal{Y}$. -/
theorem IsDiscreteSaddlePoint.isSaddlePointOn_lovaszKernel {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {SStar : Finset (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsDiscreteSaddlePoint Y f SStar yStar) :
    indicatorLp SStar ∈ unitHypercube n ∧ yStar ∈ Y ∧
      IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) (indicatorLp SStar) yStar := by
  obtain ⟨hyStar, h⟩ := isDiscreteSaddlePoint_iff.mp hsaddle
  refine ⟨indicatorLp_mem_unitHypercube SStar, hyStar, fun x hx y hy ↦ ?_⟩
  have hy_le : lovaszKernel f (indicatorLp SStar) y ≤ f SStar yStar := by
    rw [lovaszKernel_indicator]; exact (h SStar y hy).1
  have hx_ge : f SStar yStar ≤ lovaszKernel f x yStar := by
    rw [lovaszKernel_def]
    exact map_le_setFnLovasz_of_isMinOn (f := fun S ↦ f S yStar)
      (fun S _ ↦ (h S yStar hyStar).2) hx
  exact hy_le.trans hx_ge

/-- **Proposition `prp:ngs`**: under the vertex minimax equality, a discrete
saddle point $(S^\ast, y^\ast)$ exists, the discrete maximin and minimax values coincide, and they
equal the continuous Lovász minimax value. -/
theorem exists_isDiscreteSaddlePoint_of_lovasz_vertex_eq {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y))
    (hver : sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube n) =
      sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) ''
        (indicatorLp '' Set.univ))) :
    (∃ SStar yStar, IsDiscreteSaddlePoint Y f SStar yStar) ∧
      sSup ((fun y ↦ discretePhiUnder f y) '' Y) =
        sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) ∧
      sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) =
        sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube n) := by
  obtain ⟨⟨xStar, hxStar, yStar, hyStar, hsaddle, _, hmin_eq⟩, heq⟩ :=
    lovasz_sion_minimax hf hY_ne hY_comp hY_conv hcont
  have hmin_disc : sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) =
      sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube n) := by
    rw [hver, sInf_lovaszKernel_indicator_eq_sInf_discretePhiBar]
  have hmax_min : sSup ((fun y ↦ discretePhiUnder f y) '' Y) =
      sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) := by
    rw [← maximinValue_lovaszKernel_eq_sSup_discretePhiUnder, heq, GameTheory.minimaxValue_def,
      ← hmin_disc]
  obtain ⟨SStar, _, hSStar_min⟩ :=
    (Finset.univ : Finset (Finset (Fin n))).exists_min_image (discretePhiBar Y f)
      ⟨∅, Finset.mem_univ _⟩
  have hLeastBar : IsLeast ((fun S ↦ discretePhiBar Y f S) '' Set.univ)
      (discretePhiBar Y f SStar) :=
    ⟨⟨SStar, Set.mem_univ _, rfl⟩, by
      rintro _ ⟨S, _, rfl⟩; exact hSStar_min S (Finset.mem_univ S)⟩
  have hbar_val : discretePhiBar Y f SStar = lovaszKernel f xStar yStar := by
    rw [← hLeastBar.csInf_eq, hmin_disc, ← GameTheory.minimaxValue_def, hmin_eq]
  have hunder_val : discretePhiUnder f yStar = lovaszKernel f xStar yStar := by
    rw [discretePhiUnder_eq_sInf_lovaszKernel]
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ ⟨xStar, hxStar⟩)
      fun _ ⟨x, hx, h⟩ ↦ h ▸ hsaddle x hx yStar hyStar)
    exact csInf_le ((isCompact_unitHypercube n).image_of_continuousOn
      ((continuousOn_lovaszKernel hcont Y).comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hx ↦ ⟨hx, hyStar⟩)).bddBelow ⟨xStar, hxStar, rfl⟩
  have heps : IsEpsSaddlePoint Y f 0 SStar yStar := by
    rw [isEpsSaddlePoint_iff, discreteDualityGap_def, hbar_val, hunder_val, sub_self]
    exact ⟨hyStar, le_rfl⟩
  exact ⟨⟨SStar, yStar,
    (isDiscreteSaddlePoint_iff_isEpsSaddlePoint_zero hY_ne hY_comp hcont).mpr heps⟩,
    hmax_min, hmin_disc⟩

end MinimaxAndSaddleExistence

/-! ### Proposition `Prp:sadex`: sufficient conditions (i)–(iii) -/

section SadexConditions

/-- **Proposition `Prp:sadex` (ii)**: if the upper envelope
$\zeta(x) = \sup_{y \in \mathcal{Y}} f^L(x, y)$ attains its minimum on $[0, 1]^n$ at a vertex
$\chi_{S^\ast}$, then `\label{eq:ver1}` holds and $f$ admits a discrete saddle point. -/
theorem saddle_existence_of_vertex_min {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y))
    (hvert : ∃ SStar : Finset (Fin n),
      IsMinOn (fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) (unitHypercube n)
        (indicatorLp SStar)) :
    sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube n) =
        sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) ''
          (indicatorLp '' Set.univ)) ∧
      ∃ SStar yStar, IsDiscreteSaddlePoint Y f SStar yStar := by
  obtain ⟨SStar, hSStar⟩ := hvert
  let ζ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)
  have hL1 : IsLeast (ζ '' unitHypercube n) (ζ (indicatorLp SStar)) :=
    ⟨⟨indicatorLp SStar, indicatorLp_mem_unitHypercube SStar, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact hSStar hx⟩
  have hL2 : IsLeast (ζ '' (indicatorLp '' Set.univ)) (ζ (indicatorLp SStar)) :=
    ⟨⟨indicatorLp SStar, ⟨SStar, Set.mem_univ _, rfl⟩, rfl⟩,
      by rintro _ ⟨_, ⟨T, -, rfl⟩, rfl⟩; exact hSStar (indicatorLp_mem_unitHypercube T)⟩
  have hver : sInf (ζ '' unitHypercube n) = sInf (ζ '' (indicatorLp '' Set.univ)) := by
    rw [hL1.csInf_eq, hL2.csInf_eq]
  exact ⟨hver, (exists_isDiscreteSaddlePoint_of_lovasz_vertex_eq
    hf hY_ne hY_comp hY_conv hcont hver).1⟩

/-- **Proposition `Prp:sadex` (i)**: if $\zeta(x) = \sup_{y \in \mathcal{Y}} f^L(x, y)$ agrees on
$[0, 1]^n$ with the Lovász extension of a submodular function $g$, then `\label{eq:ver1}` holds
and $f$ admits a discrete saddle point. -/
theorem saddle_existence_of_envelope_lovasz {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y))
    (henv : ∃ g : Finset (Fin n) → ℝ, TauCeti.IsSubmodular g ∧
      ∀ x ∈ unitHypercube n,
        sSup ((fun y ↦ lovaszKernel f x y) '' Y) = setFnLovasz g x) :
    sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube n) =
        sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) ''
          (indicatorLp '' Set.univ)) ∧
      ∃ SStar yStar, IsDiscreteSaddlePoint Y f SStar yStar := by
  obtain ⟨g, hg, hζg⟩ := henv
  obtain ⟨x0, hx0, hx0_min⟩ := (isCompact_unitHypercube n).exists_isMinOn
    (nonempty_unitHypercube n) (continuous_setFnLovasz g).continuousOn
  have hx0_hull : x0 ∈ convexHull ℝ
      {v | ∃ S : Finset (Fin n), IsMinOn g Set.univ S ∧ v = indicatorLp S} := by
    rw [← minimizers_unitHypercube_eq_convexHull hg]
    exact ⟨hx0, hx0_min⟩
  have hS_ne : {v : EuclideanSpace ℝ (Fin n) |
      ∃ S : Finset (Fin n), IsMinOn g Set.univ S ∧ v = indicatorLp S}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, convexHull_empty] at hx0_hull
    exact hx0_hull
  obtain ⟨_, SStar, hSStar, rfl⟩ := hS_ne
  refine saddle_existence_of_vertex_min hf hY_ne hY_comp hY_conv hcont ⟨SStar, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [hζg (indicatorLp SStar) (indicatorLp_mem_unitHypercube SStar), hζg x hx,
    setFnLovasz_indicator]
  exact map_le_setFnLovasz_of_isMinOn hSStar hx

/-- Equivalence between having a common vertex minimizer of `lovaszKernel f · y` over $[0, 1]^n$
and of `f · y` over $2^{[n]}$ for all $y \in \mathcal{Y}$. -/
theorem forall_isMinOn_lovaszKernel_indicator_iff {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {SStar : Finset (Fin n)} :
    (∀ y ∈ Y, IsMinOn (fun x ↦ lovaszKernel f x y) (unitHypercube n) (indicatorLp SStar)) ↔
      (∀ y ∈ Y, IsMinOn (fun S ↦ f S y) Set.univ SStar) := by
  refine ⟨fun h y hy S _ ↦ ?_, fun h y hy x hx ↦ ?_⟩
  · have hS := h y hy (indicatorLp_mem_unitHypercube S)
    simp only [Set.mem_ofPred_eq, lovaszKernel_indicator] at hS
    exact hS
  · rw [Set.mem_ofPred_eq]
    dsimp only
    rw [lovaszKernel_indicator, lovaszKernel_def]
    exact map_le_setFnLovasz_of_isMinOn (h y hy) hx

/-- If $\chi_{S^\ast}$ is a common minimizer of $f^L(\cdot, y)$ over $[0, 1]^n$ for all
$y \in \mathcal{Y}$, then $\chi_{S^\ast}$ minimizes $\zeta(x) = \sup_{y \in \mathcal{Y}}
f^L(x, y)$ over $[0, 1]^n$. -/
theorem isMinOn_lovaszEnvelope_of_common_vertex_min {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y))
    {SStar : Finset (Fin n)}
    (hcommon : ∀ y ∈ Y,
      IsMinOn (fun x ↦ lovaszKernel f x y) (unitHypercube n) (indicatorLp SStar)) :
    IsMinOn (fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) (unitHypercube n)
      (indicatorLp SStar) := by
  intro x hx
  have hcont_xy := continuousOn_lovaszKernel hcont Y
  have hbdd : BddAbove ((fun y ↦ lovaszKernel f x y) '' Y) :=
    (hY_comp.image_of_continuousOn
      (hcont_xy.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)).bddAbove
  refine csSup_le (hY_ne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hcommon y hy hx).trans (le_csSup hbdd ⟨y, hy, rfl⟩)

/-- **Proposition `Prp:sadex` (iii)**: if $\{f^L(\cdot, y) : y \in \mathcal{Y}\}$ shares a common
vertex minimizer $\chi_{S^\ast}$, then $\chi_{S^\ast}$ minimizes $\zeta$, `\label{eq:ver1}` holds,
and $f$ admits a discrete saddle point. -/
theorem saddle_existence_of_common_vertex_min {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y))
    (hcommon : ∃ SStar : Finset (Fin n), ∀ y ∈ Y,
      IsMinOn (fun x ↦ lovaszKernel f x y) (unitHypercube n) (indicatorLp SStar)) :
    (∃ SStar : Finset (Fin n),
      IsMinOn (fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) (unitHypercube n)
        (indicatorLp SStar)) ∧
      sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube n) =
        sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) ''
          (indicatorLp '' Set.univ)) ∧
      ∃ SStar yStar, IsDiscreteSaddlePoint Y f SStar yStar := by
  obtain ⟨SStar, hS⟩ := hcommon
  have hmin : ∃ S : Finset (Fin n),
      IsMinOn (fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) (unitHypercube n)
        (indicatorLp S) :=
    ⟨SStar, isMinOn_lovaszEnvelope_of_common_vertex_min hY_ne hY_comp hcont hS⟩
  exact ⟨hmin, saddle_existence_of_vertex_min hf hY_ne hY_comp hY_conv hcont hmin⟩

/-- Unconditional non-degenerate (`n = 2`, `m = 2`) joint-hypothesis witness instantiating
Proposition `prp:ngs` (`exists_isDiscreteSaddlePoint_of_lovasz_vertex_eq`) and Proposition
`Prp:sadex` (`saddle_existence_of_envelope_lovasz`, `saddle_existence_of_vertex_min`,
`saddle_existence_of_common_vertex_min`) on a separable `S`- and `y`-dependent submodular-concave
objective `f S y = (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) - ‖y‖ ^ 2` over
`Y = Metric.closedBall 0 1`, with discrete saddle point `(∅, 0)`. -/
theorem exists_saddle_existence_witness :
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : Finset (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun S y ↦ (if (0 : Fin 2) ∈ S then 1 else 0) +
        (if (1 : Fin 2) ∈ S then 2 else 0) - ‖y‖ ^ 2
    IsSubmodularConcave f ∧ Y.Nonempty ∧ IsCompact Y ∧ Convex ℝ Y ∧
      (∀ S : Finset (Fin 2), Continuous (fun y ↦ f S y)) ∧
      (WithLp.toLp 2 ![(1 : ℝ), 0]) ∈ Y ∧ (WithLp.toLp 2 ![(2 : ℝ), 0]) ∉ Y ∧
      (∃ g : Finset (Fin 2) → ℝ, TauCeti.IsSubmodular g ∧ ∀ x ∈ unitHypercube 2,
        sSup ((fun y ↦ lovaszKernel f x y) '' Y) = setFnLovasz g x) ∧
      (∃ SStar : Finset (Fin 2),
        IsMinOn (fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) (unitHypercube 2)
          (indicatorLp SStar)) ∧
      (∃ SStar : Finset (Fin 2), ∀ y ∈ Y,
        IsMinOn (fun x ↦ lovaszKernel f x y) (unitHypercube 2) (indicatorLp SStar)) ∧
      (sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube 2) =
        sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) ''
          (indicatorLp '' Set.univ))) ∧
      (∃ SStar yStar, IsDiscreteSaddlePoint Y f SStar yStar) ∧
      IsDiscreteSaddlePoint Y f ∅ 0 ∧
      sSup ((fun y ↦ discretePhiUnder f y) '' Y) =
        sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) ∧
      sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) = 0 ∧
      f {0, 1} 0 = 3 ∧ f ∅ (WithLp.toLp 2 ![1, 0]) = -1 := by
  intro Y f
  have hsub : ∀ y : EuclideanSpace ℝ (Fin 2), TauCeti.IsSubmodular (fun S ↦ f S y) := by
    intro y
    rw [TauCeti.isSubmodular_def]
    intro A B
    have h0 : (if (0 : Fin 2) ∈ A ∪ B then (1 : ℝ) else 0) +
        (if (0 : Fin 2) ∈ A ∩ B then 1 else 0) =
        (if (0 : Fin 2) ∈ A then 1 else 0) + (if (0 : Fin 2) ∈ B then 1 else 0) := by
      by_cases hA : (0 : Fin 2) ∈ A <;> by_cases hB : (0 : Fin 2) ∈ B <;> simp [hA, hB, add_comm]
    have h1 : (if (1 : Fin 2) ∈ A ∪ B then (2 : ℝ) else 0) +
        (if (1 : Fin 2) ∈ A ∩ B then 2 else 0) =
        (if (1 : Fin 2) ∈ A then 2 else 0) + (if (1 : Fin 2) ∈ B then 2 else 0) := by
      by_cases hA : (1 : Fin 2) ∈ A <;> by_cases hB : (1 : Fin 2) ∈ B <;> simp [hA, hB, add_comm]
    dsimp only [f]
    linarith
  have hf : IsSubmodularConcave f := by
    rw [isSubmodularConcave_iff]
    refine ⟨hsub, fun S ↦ ?_⟩
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ f S y) =
        (fun _ ↦ (if (0 : Fin 2) ∈ S then (1 : ℝ) else 0) +
          (if (1 : Fin 2) ∈ S then 2 else 0)) + (-(norm ^ 2)) := by
      ext y
      simp [f, sub_eq_add_neg]
    rw [heq]
    exact (concaveOn_const _ convex_univ).add
      (((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).neg)
  have hY_ne : Y.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hY_comp : IsCompact Y := isCompact_closedBall 0 1
  have hY_conv : Convex ℝ Y := convex_closedBall 0 1
  have hcont : ∀ S : Finset (Fin 2), Continuous (fun y ↦ f S y) := fun S ↦ by
    dsimp only [f]; fun_prop
  have hy1_sq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hy1_mem : (WithLp.toLp 2 ![(1 : ℝ), 0]) ∈ Y := by
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  have hy2_nmem : (WithLp.toLp 2 ![(2 : ℝ), 0]) ∉ Y := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : ‖(WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    by_contra hle
    rw [not_lt] at hle
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  have hlov : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ unitHypercube 2 →
      ∀ y : EuclideanSpace ℝ (Fin 2), lovaszKernel f x y = x 0 + 2 * x 1 - ‖y‖ ^ 2 := by
    intro x hx y
    obtain ⟨k, w, A, _, _, hw1, hx_eq, hval⟩ := exists_chain_convexComb_unitHypercube hx
    have hx_coord : ∀ e : Fin 2,
        x e = ∑ i : Fin (k + 1), w i * (if e ∈ A i then (1 : ℝ) else 0) := fun e ↦ by
      have he := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z e) hx_eq
      simpa [Finset.sum_apply, PiLp.smul_apply, indicatorLp_apply, smul_eq_mul] using he
    rw [lovaszKernel_def, hval (fun S ↦ f S y)]
    simp_rw [f, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hx_coord 0, hx_coord 1, ← Finset.sum_mul, hw1, one_mul]
    have h2 : ∑ i : Fin (k + 1), w i * (if (1 : Fin 2) ∈ A i then (2 : ℝ) else 0) =
        2 * ∑ i : Fin (k + 1), w i * (if (1 : Fin 2) ∈ A i then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [h2]
  have hsup_eq : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ unitHypercube 2 →
      sSup ((fun y ↦ lovaszKernel f x y) '' Y) = x 0 + 2 * x 1 := by
    intro x hx
    refine IsGreatest.csSup_eq ⟨⟨0, Metric.mem_closedBall_self zero_le_one, by
      dsimp only; rw [hlov hx 0]; simp⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    dsimp only; rw [hlov hx y]
    linarith [sq_nonneg ‖y‖]
  have henv : ∃ g : Finset (Fin 2) → ℝ, TauCeti.IsSubmodular g ∧ ∀ x ∈ unitHypercube 2,
      sSup ((fun y ↦ lovaszKernel f x y) '' Y) = setFnLovasz g x := by
    refine ⟨fun S ↦ f S 0, hsub 0, fun x hx ↦ ?_⟩
    rw [hsup_eq hx, ← lovaszKernel_def f x 0, hlov hx 0]
    simp
  have hcommon : ∃ SStar : Finset (Fin 2), ∀ y ∈ Y,
      IsMinOn (fun x ↦ lovaszKernel f x y) (unitHypercube 2) (indicatorLp SStar) := by
    refine ⟨∅, (forall_isMinOn_lovaszKernel_indicator_iff).mpr fun y _ S _ ↦ ?_⟩
    dsimp only [f]
    simp only [Finset.notMem_empty, ↓reduceIte, zero_add]
    rw [Set.mem_ofPred_eq]
    split_ifs <;> linarith
  have hvert : ∃ SStar : Finset (Fin 2),
      IsMinOn (fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) (unitHypercube 2)
        (indicatorLp SStar) :=
    (saddle_existence_of_common_vertex_min hf hY_ne hY_comp hY_conv hcont hcommon).1
  have hver_env : sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube 2) =
      sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' (indicatorLp '' Set.univ)) :=
    (saddle_existence_of_envelope_lovasz hf hY_ne hY_comp hY_conv hcont henv).1
  have hver : sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube 2) =
      sInf ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' (indicatorLp '' Set.univ)) :=
    (saddle_existence_of_vertex_min hf hY_ne hY_comp hY_conv hcont hvert).1
  have hngs := exists_isDiscreteSaddlePoint_of_lovasz_vertex_eq
    hf hY_ne hY_comp hY_conv hcont hver_env
  have hsaddle0 : IsDiscreteSaddlePoint Y f ∅ 0 := by
    rw [isDiscreteSaddlePoint_iff]
    refine ⟨Metric.mem_closedBall_self zero_le_one, fun S y _ ↦ ⟨?_, ?_⟩⟩
    · dsimp only [f]; simp
    · dsimp only [f]; simp; split_ifs <;> norm_num
  have hleast0 :
      IsLeast ((fun x ↦ sSup ((fun y ↦ lovaszKernel f x y) '' Y)) '' unitHypercube 2) 0 := by
    refine ⟨⟨0, zero_mem_unitHypercube 2, by
      dsimp only; rw [hsup_eq (zero_mem_unitHypercube 2)]; simp⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [hsup_eq hx]
    have hx0 := (mem_unitHypercube_iff.mp hx 0).1
    have hx1 := (mem_unitHypercube_iff.mp hx 1).1
    linarith
  have hinf0 : sInf ((fun S ↦ discretePhiBar Y f S) '' Set.univ) = 0 :=
    hngs.2.2.trans hleast0.csInf_eq
  have hf_S : f {0, 1} 0 = 3 := by dsimp only [f]; simp; norm_num
  have hf_y : f ∅ (WithLp.toLp 2 ![1, 0]) = -1 := by dsimp only [f]; simp [hy1_sq]
  exact ⟨hf, hY_ne, hY_comp, hY_conv, hcont, hy1_mem, hy2_nmem, henv, hvert, hcommon, hver,
    hngs.1, hsaddle0, hngs.2.1, hinf0, hf_S, hf_y⟩

end SadexConditions

/-! ### Appendix B Examples -/

section Examples

private lemma finset_fin_one_eq (S : Finset (Fin 1)) : S = ∅ ∨ S = {0} := by
  by_cases h0 : (0 : Fin 1) ∈ S
  · right; ext i; obtain rfl := Fin.eq_zero i; simp [h0]
  · left; ext i; obtain rfl := Fin.eq_zero i; simp [h0]

private lemma finset_univ_fin_one : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext i; obtain rfl := Fin.eq_zero i; simp

private lemma halfVec_mem_unitHypercube :
    (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ unitHypercube 1 :=
  mem_unitHypercube_iff.mpr fun i ↦ by obtain rfl := Fin.eq_zero i; norm_num

private lemma antitone_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    Antitone (fun i : Fin 1 ↦ x (Equiv.refl (Fin 1) i)) :=
  fun i j _ ↦ by obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; exact le_rfl

/-- Example 1: $f(\emptyset, y) = 1 - y_0$, $f(\{0\}, y) = y_0$. -/
def fNoSaddle (S : Finset (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if (0 : Fin 1) ∈ S then y 0 else 1 - y 0

theorem fNoSaddle_def :
    fNoSaddle = fun (S : Finset (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) ↦
      if (0 : Fin 1) ∈ S then y 0 else 1 - y 0 := (rfl)

theorem fNoSaddle_apply (S : Finset (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) :
    fNoSaddle S y = if (0 : Fin 1) ∈ S then y 0 else 1 - y 0 := (rfl)

theorem fNoSaddle_empty (y : EuclideanSpace ℝ (Fin 1)) : fNoSaddle ∅ y = 1 - y 0 := by
  simp [fNoSaddle_apply]

theorem fNoSaddle_singleton (y : EuclideanSpace ℝ (Fin 1)) : fNoSaddle {0} y = y 0 := by
  simp [fNoSaddle_apply]

/-- `y ↦ fNoSaddle S y` is continuous for every `S`. -/
theorem continuous_fNoSaddle (S : Finset (Fin 1)) : Continuous (fun y ↦ fNoSaddle S y) := by
  simp_rw [fNoSaddle_apply]
  have hcoord := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  by_cases hS : (0 : Fin 1) ∈ S
  · simp only [hS, ↓reduceIte]; exact hcoord
  · simp only [hS, ↓reduceIte]; exact continuous_const.sub hcoord

/-- `fNoSaddle` satisfies `IsSubmodularConcave`. -/
theorem isSubmodularConcave_fNoSaddle : IsSubmodularConcave fNoSaddle := by
  rw [isSubmodularConcave_iff]
  refine ⟨fun y ↦ ?_, fun S ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩⟩
  · rw [TauCeti.isSubmodular_def]; intro S T
    rcases finset_fin_one_eq S with rfl | rfl <;> rcases finset_fin_one_eq T with rfl | rfl <;>
      simp [add_comm]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fNoSaddle_apply]
    by_cases hS : (0 : Fin 1) ∈ S
    · simp only [hS, ↓reduceIte]; exact le_rfl
    · simp only [hS, ↓reduceIte]; nlinarith

/-- Lower envelope of `fNoSaddle` is $\min(1 - y_0, y_0)$. -/
theorem discretePhiUnder_fNoSaddle (y : EuclideanSpace ℝ (Fin 1)) :
    discretePhiUnder fNoSaddle y = min (1 - y 0) (y 0) := by
  rw [discretePhiUnder_def]
  refine le_antisymm (le_min ?_ ?_) (le_csInf (Set.univ_nonempty.image _) ?_)
  · rw [← fNoSaddle_empty y]; exact csInf_le (Set.toFinite _).bddBelow ⟨∅, Set.mem_univ _, rfl⟩
  · rw [← fNoSaddle_singleton y]
    exact csInf_le (Set.toFinite _).bddBelow ⟨{0}, Set.mem_univ _, rfl⟩
  · rintro _ ⟨S, -, rfl⟩; dsimp only
    rcases finset_fin_one_eq S with rfl | rfl
    · rw [fNoSaddle_empty]; exact min_le_left _ _
    · rw [fNoSaddle_singleton]; exact min_le_right _ _

/-- Upper envelope of `fNoSaddle` on `[0, 1]` is constantly $1$. -/
theorem discretePhiBar_fNoSaddle (S : Finset (Fin 1)) :
    discretePhiBar (unitHypercube 1) fNoSaddle S = 1 := by
  rw [discretePhiBar_def]
  have hbdd : BddAbove ((fun y ↦ fNoSaddle S y) '' unitHypercube 1) :=
    ((isCompact_unitHypercube 1).image_of_continuousOn
      (continuous_fNoSaddle S).continuousOn).bddAbove
  rcases finset_fin_one_eq S with rfl | rfl
  · refine le_antisymm (csSup_le ((nonempty_unitHypercube 1).image _) ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only; rw [fNoSaddle_empty]; linarith [(mem_unitHypercube_iff.mp hy 0).1]
    · exact le_csSup hbdd ⟨0, zero_mem_unitHypercube 1, by simp [fNoSaddle_empty]⟩
  · refine le_antisymm (csSup_le ((nonempty_unitHypercube 1).image _) ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only; rw [fNoSaddle_singleton]; exact (mem_unitHypercube_iff.mp hy 0).2
    · let oneVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      have hone : oneVec ∈ unitHypercube 1 := mem_unitHypercube_iff.mpr fun i ↦ by
        obtain rfl := Fin.eq_zero i; simp [oneVec]
      exact le_csSup hbdd ⟨oneVec, hone, by simp [fNoSaddle_singleton, oneVec]⟩

/-- Strict discrete duality gap (`1/2 < 1`) and nonexistence of a discrete saddle point for
`fNoSaddle`. -/
theorem discrete_maximin_lt_minimax_noSaddle :
    sSup ((fun y ↦ discretePhiUnder fNoSaddle y) '' unitHypercube 1) = 1 / 2 ∧
      sInf ((fun S ↦ discretePhiBar (unitHypercube 1) fNoSaddle S) '' Set.univ) = 1 ∧
      sSup ((fun y ↦ discretePhiUnder fNoSaddle y) '' unitHypercube 1) <
        sInf ((fun S ↦ discretePhiBar (unitHypercube 1) fNoSaddle S) '' Set.univ) ∧
      ¬ ∃ SStar yStar, IsDiscreteSaddlePoint (unitHypercube 1) fNoSaddle SStar yStar := by
  let halfVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hle_half : ∀ y : EuclideanSpace ℝ (Fin 1), discretePhiUnder fNoSaddle y ≤ 1 / 2 := by
    intro y; rw [discretePhiUnder_fNoSaddle]
    by_cases hy : y 0 ≤ 1 / 2
    · exact (min_le_right _ _).trans hy
    · exact (min_le_left _ _).trans (by linarith)
  have hmax : sSup ((fun y ↦ discretePhiUnder fNoSaddle y) '' unitHypercube 1) = 1 / 2 := by
    refine le_antisymm (csSup_le ((nonempty_unitHypercube 1).image _) ?_) ?_
    · rintro _ ⟨y, _, rfl⟩; exact hle_half y
    · exact le_csSup ⟨1 / 2, by rintro _ ⟨y, _, rfl⟩; exact hle_half y⟩
        ⟨halfVec, halfVec_mem_unitHypercube, by
          simp [discretePhiUnder_fNoSaddle, halfVec]; norm_num⟩
  have hmin : sInf ((fun S ↦ discretePhiBar (unitHypercube 1) fNoSaddle S) '' Set.univ) = 1 := by
    simp_rw [discretePhiBar_fNoSaddle, Set.univ_nonempty.image_const, csInf_singleton]
  refine ⟨hmax, hmin, by rw [hmax, hmin]; norm_num, ?_⟩
  rintro ⟨SStar, yStar, hsaddle⟩
  have heps := (isDiscreteSaddlePoint_iff_isEpsSaddlePoint_zero (nonempty_unitHypercube 1)
    (isCompact_unitHypercube 1) continuous_fNoSaddle).mp hsaddle
  obtain ⟨_, hgap⟩ := isEpsSaddlePoint_iff.mp heps
  rw [discreteDualityGap_def, discretePhiBar_fNoSaddle, sub_nonpos] at hgap
  linarith [hle_half yStar]

private lemma lovaszKernel_fin_one (f : Finset (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    lovaszKernel f x y = (1 - x 0) * f ∅ y + x 0 * f {0} y := by
  rw [lovaszKernel_def, setFnLovasz_eq_sum_chainPrefix (σ := Equiv.refl (Fin 1)) _
    (antitone_fin_one x)]
  refine Eq.trans ?_ (add_zero _)
  change (1 - x 0) * f ∅ y + 0 + x 0 * f Finset.univ y = (1 - x 0) * f ∅ y + x 0 * f {0} y + 0
  rw [add_zero, add_zero, finset_univ_fin_one]

/-- Explicit Lovász kernel of `fNoSaddle`: $f^L(x, y) = 2 x_0 y_0 - x_0 - y_0 + 1$. -/
theorem lovaszKernel_fNoSaddle (x y : EuclideanSpace ℝ (Fin 1)) :
    lovaszKernel fNoSaddle x y = 2 * x 0 * y 0 - x 0 - y 0 + 1 := by
  rw [lovaszKernel_fin_one, fNoSaddle_empty, fNoSaddle_singleton]; ring

/-- Continuous saddle point `(1/2, 1/2)` of `lovaszKernel fNoSaddle` with value `1/2`. -/
theorem isSaddlePointOn_lovaszKernel_fNoSaddle :
    let halfVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    halfVec ∈ unitHypercube 1 ∧
      lovaszKernel fNoSaddle halfVec halfVec = 1 / 2 ∧
      IsSaddlePointOn (unitHypercube 1) (unitHypercube 1)
        (lovaszKernel fNoSaddle) halfVec halfVec ∧
      GameTheory.maximinValue (unitHypercube 1) (unitHypercube 1)
        (lovaszKernel fNoSaddle) = 1 / 2 ∧
      GameTheory.minimaxValue (unitHypercube 1) (unitHypercube 1)
        (lovaszKernel fNoSaddle) = 1 / 2 := by
  intro halfVec
  have hval : lovaszKernel fNoSaddle halfVec halfVec = 1 / 2 := by
    rw [lovaszKernel_fNoSaddle]; simp [halfVec]; norm_num
  have hsaddle : IsSaddlePointOn (unitHypercube 1) (unitHypercube 1)
      (lovaszKernel fNoSaddle) halfVec halfVec := by
    intro x _ y _
    rw [lovaszKernel_fNoSaddle, lovaszKernel_fNoSaddle, show halfVec 0 = 1 / 2 by simp [halfVec]]
    linarith
  have hm := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    (isCompact_unitHypercube 1) (isCompact_unitHypercube 1)
    (continuous_lovaszKernel continuous_fNoSaddle).continuousOn
    halfVec_mem_unitHypercube halfVec_mem_unitHypercube hsaddle
  exact ⟨halfVec_mem_unitHypercube, hval, hsaddle, hm.1.trans hval, hm.2.symm.trans hval⟩

/-- Mixed-strategy expected payoff $E_p[f(S, y)] = p_0 f(\emptyset, y) + p_1 f(\{0\}, y)$ for
`fNoSaddle` over `p : Convexity.StdSimplex ℝ (Fin 2)`. -/
noncomputable def expectedPayoffNoSaddle (p : Convexity.StdSimplex ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  p.weights 0 * fNoSaddle ∅ y + p.weights 1 * fNoSaddle {0} y

theorem expectedPayoffNoSaddle_def :
    expectedPayoffNoSaddle = fun (p : Convexity.StdSimplex ℝ (Fin 2))
        (y : EuclideanSpace ℝ (Fin 1)) ↦
      p.weights 0 * fNoSaddle ∅ y + p.weights 1 * fNoSaddle {0} y := (rfl)

theorem expectedPayoffNoSaddle_apply (p : Convexity.StdSimplex ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) :
    expectedPayoffNoSaddle p y =
      p.weights 0 * fNoSaddle ∅ y + p.weights 1 * fNoSaddle {0} y := (rfl)

/-- Closed-form expected payoff $E_p[f(S, y)] = 2 p_1 y_0 - p_1 - y_0 + 1$ with $p_1 \in [0, 1]$
(Remark after `\label{ex:no_saddle}`). -/
theorem expectedPayoffNoSaddle_eq (p : Convexity.StdSimplex ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) :
    p.weights 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      expectedPayoffNoSaddle p y = 2 * p.weights 1 * y 0 - p.weights 1 - y 0 + 1 := by
  have hsum : p.weights 0 + p.weights 1 = 1 := by
    rw [← Fin.sum_univ_two (fun i ↦ p.weights i), p.total_of_fintype]
  refine ⟨⟨p.weights_nonneg 1, by linarith [p.weights_nonneg 0]⟩, ?_⟩
  rw [expectedPayoffNoSaddle_apply, fNoSaddle_empty, fNoSaddle_singleton,
    show p.weights 0 = 1 - p.weights 1 by linarith]
  ring

/-- Mixed-strategy Nash / saddle-point resolution at
`(StdSimplex.barycenter, WithLp.toLp 2 ![1/2])` with minimax value `1/2`
(Remark after `\label{ex:no_saddle}`). -/
theorem isSaddlePointOn_expectedPayoffNoSaddle_barycenter :
    let pStar : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.barycenter
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    pStar.weights 1 = 1 / 2 ∧
      expectedPayoffNoSaddle pStar yStar = 1 / 2 ∧
      IsSaddlePointOn Set.univ (unitHypercube 1) expectedPayoffNoSaddle pStar yStar ∧
      GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet Set.univ (unitHypercube 1))
        (GameTheory.zeroSumPayoff expectedPayoffNoSaddle)
        (GameTheory.twoPlayerProfile pStar yStar) ∧
      GameTheory.maximinValue Set.univ (unitHypercube 1) expectedPayoffNoSaddle = 1 / 2 ∧
      GameTheory.minimaxValue Set.univ (unitHypercube 1) expectedPayoffNoSaddle = 1 / 2 := by
  intro pStar yStar
  have hp1 : pStar.weights 1 = 1 / 2 := by
    simp [pStar, Convexity.StdSimplex.weights_barycenter_apply]
  have hval : expectedPayoffNoSaddle pStar yStar = 1 / 2 := by
    rw [(expectedPayoffNoSaddle_eq pStar yStar).2, hp1]; simp [yStar]; norm_num
  have hsaddle :
      IsSaddlePointOn Set.univ (unitHypercube 1) expectedPayoffNoSaddle pStar yStar := by
    intro p _ y _
    rw [(expectedPayoffNoSaddle_eq pStar y).2, (expectedPayoffNoSaddle_eq p yStar).2, hp1,
      show yStar 0 = 1 / 2 by simp [yStar]]
    linarith
  have hnash : GameTheory.IsNashEquilibriumOn
      (GameTheory.twoPlayerSet Set.univ (unitHypercube 1))
      (GameTheory.zeroSumPayoff expectedPayoffNoSaddle)
      (GameTheory.twoPlayerProfile pStar yStar) :=
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn.mpr
      ⟨Set.mem_univ _, halfVec_mem_unitHypercube, hsaddle⟩
  have hcont : Continuous (Function.uncurry expectedPayoffNoSaddle) :=
    ((by fun_prop : Continuous fun p : Convexity.StdSimplex ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 1) ↦ p.1.weights 0).mul
      ((continuous_fNoSaddle ∅).comp continuous_snd)).add
    ((by fun_prop : Continuous fun p : Convexity.StdSimplex ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 1) ↦ p.1.weights 1).mul
      ((continuous_fNoSaddle {0}).comp continuous_snd))
  have hm := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    isCompact_univ (isCompact_unitHypercube 1) hcont.continuousOn
    (Set.mem_univ pStar) halfVec_mem_unitHypercube hsaddle
  exact ⟨hp1, hval, hsaddle, hnash, hm.1.trans hval, hm.2.symm.trans hval⟩

/-- Example 2: $f(\emptyset, y) = \frac{2}{5} - (y_0 - \frac{1}{2})^2$,
$f(\{0\}, y) = 1$. -/
noncomputable def fWithSaddle (S : Finset (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if (0 : Fin 1) ∈ S then 1 else 2 / 5 - (y 0 - 1 / 2) ^ 2

theorem fWithSaddle_def :
    fWithSaddle = fun (S : Finset (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) ↦
      if (0 : Fin 1) ∈ S then 1 else 2 / 5 - (y 0 - 1 / 2) ^ 2 := (rfl)

theorem fWithSaddle_apply (S : Finset (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) :
    fWithSaddle S y = if (0 : Fin 1) ∈ S then 1 else 2 / 5 - (y 0 - 1 / 2) ^ 2 := (rfl)

theorem fWithSaddle_empty (y : EuclideanSpace ℝ (Fin 1)) :
    fWithSaddle ∅ y = 2 / 5 - (y 0 - 1 / 2) ^ 2 := by simp [fWithSaddle_apply]

theorem fWithSaddle_singleton (y : EuclideanSpace ℝ (Fin 1)) : fWithSaddle {0} y = 1 := by
  simp [fWithSaddle_apply]

/-- `y ↦ fWithSaddle S y` is continuous for every `S`. -/
theorem continuous_fWithSaddle (S : Finset (Fin 1)) : Continuous (fun y ↦ fWithSaddle S y) := by
  simp_rw [fWithSaddle_apply]
  have hcoord := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  by_cases hS : (0 : Fin 1) ∈ S
  · simp only [hS, ↓reduceIte]; exact continuous_const
  · simp only [hS, ↓reduceIte]; fun_prop

/-- `fWithSaddle` satisfies `IsSubmodularConcave`. -/
theorem isSubmodularConcave_fWithSaddle : IsSubmodularConcave fWithSaddle := by
  rw [isSubmodularConcave_iff]
  refine ⟨fun y ↦ ?_, fun S ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩⟩
  · rw [TauCeti.isSubmodular_def]; intro S T
    rcases finset_fin_one_eq S with rfl | rfl <;> rcases finset_fin_one_eq T with rfl | rfl <;>
      simp [add_comm]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fWithSaddle_apply]
    by_cases hS : (0 : Fin 1) ∈ S
    · simp only [hS, ↓reduceIte]; nlinarith
    · simp only [hS, ↓reduceIte]
      have hid : a * (2 / 5 - (y₁ 0 - 1 / 2) ^ 2) + b * (2 / 5 - (y₂ 0 - 1 / 2) ^ 2) +
          a * b * (y₁ 0 - y₂ 0) ^ 2 = 2 / 5 - (a * y₁ 0 + b * y₂ 0 - 1 / 2) ^ 2 := by
        rw [show a = 1 - b by linarith]; ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y₁ 0 - y₂ 0))]

/-- Discrete saddle point `(∅, WithLp.toLp 2 ![1 / 2])` of `fWithSaddle` with value `2 / 5`
and equal discrete maximin/minimax values. -/
theorem isDiscreteSaddlePoint_fWithSaddle :
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    yStar ∈ unitHypercube 1 ∧
      fWithSaddle ∅ yStar = 2 / 5 ∧
      IsDiscreteSaddlePoint (unitHypercube 1) fWithSaddle ∅ yStar ∧
      sSup ((fun y ↦ discretePhiUnder fWithSaddle y) '' unitHypercube 1) = 2 / 5 ∧
      sInf ((fun S ↦ discretePhiBar (unitHypercube 1) fWithSaddle S) '' Set.univ) = 2 / 5 := by
  intro yStar
  have hval : fWithSaddle ∅ yStar = 2 / 5 := by simp [fWithSaddle_empty, yStar]
  have hsaddle : IsDiscreteSaddlePoint (unitHypercube 1) fWithSaddle ∅ yStar := by
    rw [isDiscreteSaddlePoint_iff]
    refine ⟨halfVec_mem_unitHypercube, fun S y _ ↦ ⟨?_, ?_⟩⟩
    · rw [fWithSaddle_empty, hval]; linarith [sq_nonneg (y 0 - 1 / 2)]
    · rcases finset_fin_one_eq S with rfl | rfl <;>
        [exact le_rfl; (rw [hval, fWithSaddle_singleton]; norm_num)]
  have hbar_empty : discretePhiBar (unitHypercube 1) fWithSaddle ∅ = 2 / 5 := by
    rw [discretePhiBar_def]
    refine le_antisymm (csSup_le ((nonempty_unitHypercube 1).image _) ?_) ?_
    · rintro _ ⟨y, _, rfl⟩; dsimp only; rw [fWithSaddle_empty]; linarith [sq_nonneg (y 0 - 1 / 2)]
    · exact le_csSup ((isCompact_unitHypercube 1).image_of_continuousOn
        (continuous_fWithSaddle ∅).continuousOn).bddAbove ⟨yStar, halfVec_mem_unitHypercube, hval⟩
  have hunder_yStar : discretePhiUnder fWithSaddle yStar = 2 / 5 := by
    rw [discretePhiUnder_def]
    refine le_antisymm (hval ▸ csInf_le (Set.toFinite _).bddBelow ⟨∅, Set.mem_univ _, rfl⟩)
      (le_csInf (Set.univ_nonempty.image _) fun _ ⟨S, _, h⟩ ↦ h ▸ hval.symm.trans_le
        ((isDiscreteSaddlePoint_iff.mp hsaddle).2 S yStar halfVec_mem_unitHypercube).2)
  have hweak := discrete_maximin_le_minimax (nonempty_unitHypercube 1) fun S ↦
    ((isCompact_unitHypercube 1).image_of_continuousOn
      (continuous_fWithSaddle S).continuousOn).bddAbove
  have hbdd_under : BddAbove ((fun y ↦ discretePhiUnder fWithSaddle y) '' unitHypercube 1) :=
    ⟨2 / 5, by
      rintro _ ⟨y, _, rfl⟩; dsimp only; rw [discretePhiUnder_def]
      trans fWithSaddle ∅ y
      · exact csInf_le (Set.toFinite _).bddBelow ⟨∅, Set.mem_univ _, rfl⟩
      · rw [fWithSaddle_empty]; linarith [sq_nonneg (y 0 - 1 / 2)]⟩
  have hmax_ge : 2 / 5 ≤ sSup ((fun y ↦ discretePhiUnder fWithSaddle y) '' unitHypercube 1) :=
    hunder_yStar ▸ le_csSup hbdd_under ⟨yStar, halfVec_mem_unitHypercube, rfl⟩
  have hmin_le :
      sInf ((fun S ↦ discretePhiBar (unitHypercube 1) fWithSaddle S) '' Set.univ) ≤ 2 / 5 :=
    hbar_empty ▸ csInf_le (Set.toFinite _).bddBelow ⟨∅, Set.mem_univ _, rfl⟩
  exact ⟨halfVec_mem_unitHypercube, hval, hsaddle, by linarith, by linarith⟩

/-- Explicit Lovász kernel of `fWithSaddle`:
$f^L(x, y) = \frac{2}{5} + \frac{3}{5} x_0 + (x_0 - 1)(y_0 - \frac{1}{2})^2$. -/
theorem lovaszKernel_fWithSaddle (x y : EuclideanSpace ℝ (Fin 1)) :
    lovaszKernel fWithSaddle x y = 2 / 5 + 3 / 5 * x 0 + (x 0 - 1) * (y 0 - 1 / 2) ^ 2 := by
  rw [lovaszKernel_fin_one, fWithSaddle_empty, fWithSaddle_singleton]; ring

/-- Continuous saddle point `(0, WithLp.toLp 2 ![1 / 2])` of `lovaszKernel fWithSaddle` with
value `2 / 5`. -/
theorem isSaddlePointOn_lovaszKernel_fWithSaddle :
    let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitHypercube 1 ∧
      yStar ∈ unitHypercube 1 ∧
      lovaszKernel fWithSaddle 0 yStar = 2 / 5 ∧
      IsSaddlePointOn (unitHypercube 1) (unitHypercube 1)
        (lovaszKernel fWithSaddle) 0 yStar ∧
      GameTheory.maximinValue (unitHypercube 1) (unitHypercube 1)
        (lovaszKernel fWithSaddle) = 2 / 5 ∧
      GameTheory.minimaxValue (unitHypercube 1) (unitHypercube 1)
        (lovaszKernel fWithSaddle) = 2 / 5 := by
  intro yStar
  have hval : lovaszKernel fWithSaddle 0 yStar = 2 / 5 := by
    rw [lovaszKernel_fWithSaddle]; simp [yStar]
  have hsaddle : IsSaddlePointOn (unitHypercube 1) (unitHypercube 1)
      (lovaszKernel fWithSaddle) 0 yStar := by
    intro x hx y _
    rw [lovaszKernel_fWithSaddle, lovaszKernel_fWithSaddle]
    have hx0 : 0 ≤ x 0 := (mem_unitHypercube_iff.mp hx 0).1
    have hyStar0 : yStar 0 = 1 / 2 := by simp [yStar]
    simp only [PiLp.zero_apply, mul_zero, add_zero, zero_sub, neg_one_mul, hyStar0, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    nlinarith [sq_nonneg (y 0 - 1 / 2)]
  have hm := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    (isCompact_unitHypercube 1) (isCompact_unitHypercube 1)
    (continuous_lovaszKernel continuous_fWithSaddle).continuousOn
    (zero_mem_unitHypercube 1) halfVec_mem_unitHypercube hsaddle
  exact ⟨zero_mem_unitHypercube 1, halfVec_mem_unitHypercube, hval, hsaddle,
    hm.1.trans hval, hm.2.symm.trans hval⟩

end Examples

end Papers.arxiv_2601_21243
