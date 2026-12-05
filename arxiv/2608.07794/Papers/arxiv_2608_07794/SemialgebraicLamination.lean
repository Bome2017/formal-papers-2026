module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_07794.ImmediateTrees
public import Papers.arxiv_2608_07794.SemialgebraicHull

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Semialgebraicity of Lamination Hulls, Constructive Formulas, Specializations, and Iterated Hulls

Completes the main semialgebraicity theorem and constructive quantifier-free ordered-ring formula
algorithm for lamination hulls over one-dimensional coordinate summands, its coordinate-axis
($D$-convex) and $2 \times 2$ upper-triangular rank-one matrix specializations, the regular-octagon
hemihedron benchmark, and the hemihedral/polytopal-closure structure of finite Kleene iterates:

1. **Semialgebraicity and constructive quantifier-free formula algorithm for lamination hulls**:
   combines sufficiency of the coordinate projection grid (`isSufficientlyFineGrid_projGrid`) with
   semialgebraic reconstruction (`isSemialgebraicSet_hull_of_isSufficientlyFineGrid` and
   `laminarHullOfFineGridQFFormula`) in `Decomp`, direct-sum subspace, and explicit first-order
   ordered-ring formula forms.
2. **Coordinate-axis ($D$-convex) and $2 \times 2$ upper-triangular rank-one specializations**:
   proves semialgebraicity for arbitrary coordinate decompositions `Decomp.coord m k`, recovers
   semialgebraicity of $D$-convex hulls on `Fin d → ℝ`, and proves semialgebraicity of rank-one
   lamination hulls of finite sets of $2 \times 2$ upper-triangular matrices both on
   `↥upperTriangularMat2` and in the ambient space `Matrix (Fin 2) (Fin 2) ℝ`.
3. **Regular-octagon hemihedron and Kleene-iterate geometry**: formalizes the open regular octagon
   with four alternating vertices (`Convex.figHemihedraExampleB`,
   `Convex.isHemihedron_figHemihedraExampleB`) and proves that for every finite-dimensional
   hemihedral parameter assignment, every finite Kleene iterate `itrFromEmpty i I P v` is a
   hemihedron whose topological closure is a convex polytope.

## Main declarations

- `Lamination.Decomp.isSemialgebraicSet_hull`, `Lamination.isSemialgebraicSet_hull_of_directSum`
- `Lamination.Decomp.projGridFinset`, `Lamination.Decomp.laminarHullQFFormula`,
  `Lamination.Decomp.realizeSet_laminarHullQFFormula`,
  `Lamination.Decomp.isQF_and_realize_laminarHullQFFormula`,
  `Lamination.laminarHullDirectSumQFFormula`,
  `Lamination.realizeSet_laminarHullDirectSumQFFormula`,
  `Lamination.isQF_and_realize_laminarHullDirectSumQFFormula`
- `Lamination.finrank_coord_W`, `Lamination.isSemialgebraicSet_hull_coord`,
  `Lamination.coordAxesDirs`, `Lamination.isSemialgebraic_dConvexHull`,
  `Lamination.isSemialgebraicSet_dConvexHull`
- `Lamination.isSemialgebraicSet_hull_upperTriangular`,
  `Lamination.isSemialgebraicSet_hull_upperTriangular_detZero`,
  `Lamination.isSemialgebraicSet_hull_upperTriangular_matrix`
- `Convex.figOctagonVertex`, `Convex.figHemihedraExampleB`,
  `Convex.isHemihedron_figHemihedraExampleB`
- `Convex.IsHemihedron.isPolytope_closure`, `Convex.HasGoodClosure.itrFromEmpty_mem`,
  `Convex.isHemihedron_itrFromEmpty_of_hemihedraUnionFamily`,
  `Convex.isPolytope_closure_itrFromEmpty_of_hemihedraUnionFamily`,
  `Convex.isHemihedron_itrFromEmpty_figOurSolParams`,
  `Convex.isPolytope_closure_itrFromEmpty_figOurSolParams`

## Source correspondence

- `arxiv-intro.tex` and
  `arxiv-laminar.tex` (`arXiv:2608.07794v1`):
  - `\label{thm:laminar}` (`arxiv-intro.tex` lines 590–612, proof in `arxiv-laminar.tex` lines
    2315–2321): `Lamination.Decomp.isSemialgebraicSet_hull`,
    `Lamination.isSemialgebraicSet_hull_of_directSum`, `Lamination.Decomp.projGridFinset`,
    `Lamination.Decomp.laminarHullQFFormula`, `Lamination.Decomp.realizeSet_laminarHullQFFormula`,
    `Lamination.Decomp.isQF_and_realize_laminarHullQFFormula`,
    `Lamination.laminarHullDirectSumQFFormula`,
    `Lamination.realizeSet_laminarHullDirectSumQFFormula`,
    `Lamination.isQF_and_realize_laminarHullDirectSumQFFormula`.
  - Remarks on coordinate / $D$-convex and $2 \times 2$ upper-triangular rank-one specializations
    (`arxiv-intro.tex` lines 618–669): `Lamination.finrank_coord_W`,
    `Lamination.isSemialgebraicSet_hull_coord`, `Lamination.coordAxesDirs`,
    `Lamination.isSemialgebraic_dConvexHull`, `Lamination.isSemialgebraicSet_dConvexHull`,
    `Lamination.isSemialgebraicSet_hull_upperTriangular`,
    `Lamination.isSemialgebraicSet_hull_upperTriangular_detZero`,
    `Lamination.isSemialgebraicSet_hull_upperTriangular_matrix`.
- `arxiv-fig-hemihedra-eg.tex` (`arXiv:2608.07794v1`):
  - `\label{fig:hemihedra-eg}` (part (b), lines 43–67): `Convex.figOctagonVertex`,
    `Convex.figHemihedraExampleB`, `Convex.isHemihedron_figHemihedraExampleB`.
- `arxiv-example.tex` and
  `arxiv-fig-itr.tex` (`arXiv:2608.07794v1`):
  - `\label{subsec:itr-sol-fig}`, `\label{fig:itr}` (`arxiv-example.tex` lines 266–274):
    `Convex.IsHemihedron.isPolytope_closure`, `Convex.HasGoodClosure.itrFromEmpty_mem`,
    `Convex.isHemihedron_itrFromEmpty_of_hemihedraUnionFamily`,
    `Convex.isPolytope_closure_itrFromEmpty_of_hemihedraUnionFamily`,
    `Convex.isHemihedron_itrFromEmpty_figOurSolParams`,
    `Convex.isPolytope_closure_itrFromEmpty_figOurSolParams`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set _root_.Convex
open scoped Pointwise

/-! ### 1. Semialgebraicity and Constructive Formula Algorithm for Lamination Hulls -/

namespace Lamination

/-- For any finite-dimensional real vector space $V$, direct-sum decomposition
$V = U \oplus \bigoplus_{i=1}^k W_i$ with $\dim_{\mathbb{R}} W_i = 1$ for all $i$, and finite seed
set $S \subseteq V$, the lamination hull $G_\Lambda^{(\infty)}(S)$ along
$\Lambda = \bigcup_{i=1}^k (U + W_i)$ is a semialgebraic subset of $V$. -/
theorem Decomp.isSemialgebraicSet_hull {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1) {S : Set V} (hS : S.Finite) :
    Convex.IsSemialgebraicSet (hull D.admissibleDirs S) :=
  D.isSemialgebraicSet_hull_of_isSufficientlyFineGrid hS
    (D.isSufficientlyFineGrid_projGrid hdim hS)

/-- Direct subspace-binder formulation: if $U$ and $W_1, \dots, W_k$ are subspaces of a
finite-dimensional real vector space $V$ such that $V = U \oplus \bigoplus_{i=1}^k W_i$ and
$\dim_{\mathbb{R}} W_i = 1$ for every $i$, then for every finite subset $S \subseteq V$, the
lamination hull along $\Lambda = \bigcup_{i=1}^k (U + W_i)$ is semialgebraic. -/
theorem isSemialgebraicSet_hull_of_directSum {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (U : Submodule ℝ V) (W : Fin k → Submodule ℝ V)
    (hUV : IsCompl U (⨆ i, W i)) (hW : iSupIndep W)
    (hdim : ∀ i, Module.finrank ℝ (W i) = 1) {S : Set V} (hS : S.Finite) :
    Convex.IsSemialgebraicSet
      (hull (⋃ i : Fin k, ((U ⊔ W i : Submodule ℝ V) : Set V)) S) := by
  let D : Decomp V k := ⟨U, W, hUV, hW⟩
  simpa [D.admissibleDirs_def] using D.isSemialgebraicSet_hull hdim hS

/-- Finite coordinate projection grid $i \mapsto \pi_i(S)$ on `Fin d → ℝ` associated to a finite
seed set `S : Finset (Fin d → ℝ)`. -/
noncomputable def Decomp.projGridFinset {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (S : Finset (Fin d → ℝ)) : Fin k → Finset (Fin d → ℝ) := by
  classical
  exact fun i ↦ S.image (D.projW i)

@[simp]
theorem Decomp.coe_projGridFinset {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (S : Finset (Fin d → ℝ)) (i : Fin k) :
    ((D.projGridFinset S i : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
      D.projGrid (S : Set (Fin d → ℝ)) i := by
  classical
  simp [Decomp.projGridFinset]

/-- Constructive algorithm producing a quantifier-free first-order formula in the language of
ordered rings (`FirstOrder.Language.ring.sum FirstOrder.Language.order` with real parameters) for
the lamination hull $G_\Lambda^{(\infty)}(S)$ of a finite input set `S : Finset (Fin d → ℝ)`. -/
noncomputable def Decomp.laminarHullQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (S : Finset (Fin d → ℝ)) : Convex.RealQFFormula d :=
  D.laminarHullOfFineGridQFFormula S (D.projGridFinset S)

theorem Decomp.laminarHullQFFormula_def {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (S : Finset (Fin d → ℝ)) :
    D.laminarHullQFFormula S = D.laminarHullOfFineGridQFFormula S (D.projGridFinset S) := by rfl

/-- Soundness of `Decomp.laminarHullQFFormula`: when $\dim_{\mathbb{R}} W_i = 1$ for every $i$, the
output quantifier-free formula defines $G_\Lambda^{(\infty)}(S)$ on `Fin d → ℝ`. -/
theorem Decomp.realizeSet_laminarHullQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1) (S : Finset (Fin d → ℝ)) :
    (D.laminarHullQFFormula S).realizeSet =
      hull D.admissibleDirs (S : Set (Fin d → ℝ)) := by
  rw [D.laminarHullQFFormula_def]
  refine D.realizeSet_laminarHullOfFineGridQFFormula S (D.projGridFinset S) ?_
  have hgrid : (fun i ↦ (D.projGridFinset S i : Set (Fin d → ℝ))) =
      D.projGrid (S : Set (Fin d → ℝ)) := funext fun i ↦ D.coe_projGridFinset S i
  rw [hgrid]
  exact D.isSufficientlyFineGrid_projGrid hdim S.finite_toSet

open scoped Convex in
/-- Explicit first-order ordered-ring formula soundness of `Decomp.laminarHullQFFormula`. -/
theorem Decomp.isQF_and_realize_laminarHullQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (hdim : ∀ i, Module.finrank ℝ (D.W i) = 1) (S : Finset (Fin d → ℝ)) :
    (D.laminarHullQFFormula S).1.IsQF ∧
      {x : Fin d → ℝ | (D.laminarHullQFFormula S).1.Realize (Sum.elim id x)} =
        hull D.admissibleDirs (S : Set (Fin d → ℝ)) := by
  refine ⟨(D.laminarHullQFFormula S).2, ?_⟩
  rw [← Convex.RealQFFormula.realizeSet_def]
  exact D.realizeSet_laminarHullQFFormula hdim S

/-- Constructive quantifier-free ordered-ring formula algorithm stated directly on subspaces
$U, W_1, \dots, W_k \le \mathbb{R}^d$ (`Fin d → ℝ`) with $\mathbb{R}^d = U \oplus \bigoplus_{i=1}^k
W_i$, mapping any finite input set `S : Finset (Fin d → ℝ)` to `RealQFFormula d`. -/
noncomputable def laminarHullDirectSumQFFormula {d k : ℕ}
    (U : Submodule ℝ (Fin d → ℝ)) (W : Fin k → Submodule ℝ (Fin d → ℝ))
    (hUV : IsCompl U (⨆ i, W i)) (hW : iSupIndep W)
    (S : Finset (Fin d → ℝ)) : Convex.RealQFFormula d :=
  (Decomp.mk U W hUV hW).laminarHullQFFormula S

theorem laminarHullDirectSumQFFormula_def {d k : ℕ}
    (U : Submodule ℝ (Fin d → ℝ)) (W : Fin k → Submodule ℝ (Fin d → ℝ))
    (hUV : IsCompl U (⨆ i, W i)) (hW : iSupIndep W) (S : Finset (Fin d → ℝ)) :
    laminarHullDirectSumQFFormula U W hUV hW S =
      (Decomp.mk U W hUV hW).laminarHullQFFormula S := by rfl

/-- Soundness of `laminarHullDirectSumQFFormula`: when $\dim_{\mathbb{R}} W_i = 1$ for every $i$,
its realization set equals the lamination hull along $\Lambda = \bigcup_{i=1}^k (U + W_i)$. -/
theorem realizeSet_laminarHullDirectSumQFFormula {d k : ℕ}
    (U : Submodule ℝ (Fin d → ℝ)) (W : Fin k → Submodule ℝ (Fin d → ℝ))
    (hUV : IsCompl U (⨆ i, W i)) (hW : iSupIndep W)
    (hdim : ∀ i, Module.finrank ℝ (W i) = 1) (S : Finset (Fin d → ℝ)) :
    (laminarHullDirectSumQFFormula U W hUV hW S).realizeSet =
      hull (⋃ i : Fin k, ((U ⊔ W i : Submodule ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)))
        (S : Set (Fin d → ℝ)) := by
  let D : Decomp (Fin d → ℝ) k := ⟨U, W, hUV, hW⟩
  simpa [laminarHullDirectSumQFFormula, D.admissibleDirs_def] using
    D.realizeSet_laminarHullQFFormula hdim S

open scoped Convex in
/-- Explicit first-order ordered-ring formula soundness of `laminarHullDirectSumQFFormula`. -/
theorem isQF_and_realize_laminarHullDirectSumQFFormula {d k : ℕ}
    (U : Submodule ℝ (Fin d → ℝ)) (W : Fin k → Submodule ℝ (Fin d → ℝ))
    (hUV : IsCompl U (⨆ i, W i)) (hW : iSupIndep W)
    (hdim : ∀ i, Module.finrank ℝ (W i) = 1) (S : Finset (Fin d → ℝ)) :
    (laminarHullDirectSumQFFormula U W hUV hW S).1.IsQF ∧
      {x : Fin d → ℝ |
          (laminarHullDirectSumQFFormula U W hUV hW S).1.Realize (Sum.elim id x)} =
        hull (⋃ i : Fin k, ((U ⊔ W i : Submodule ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)))
          (S : Set (Fin d → ℝ)) := by
  refine ⟨(laminarHullDirectSumQFFormula U W hUV hW S).2, ?_⟩
  rw [← Convex.RealQFFormula.realizeSet_def]
  exact realizeSet_laminarHullDirectSumQFFormula U W hUV hW hdim S

/-! ### 2. Coordinate-Axis ($D$-Convex) and Upper-Triangular Rank-One Specializations -/

/-- Every coordinate line summand of `Decomp.coord m k` has dimension $1$. -/
theorem finrank_coord_W (m k : ℕ) (i : Fin k) :
    Module.finrank ℝ ((Decomp.coord m k).W i) = 1 := by
  rw [Decomp.coord_W]
  refine finrank_span_singleton fun h ↦ ?_
  have h1 := congrArg (fun f : Fin (m + k) → ℝ ↦ f (Fin.natAdd m i)) h
  simp at h1

/-- Semialgebraicity of the lamination hull for the standard coordinate decomposition
$\mathbb{R}^{m + k} = U \oplus \bigoplus_{i=1}^k W_i$ (`Decomp.coord m k`) of arbitrary
complementary dimension $\dim_{\mathbb{R}} U = m$ and arbitrary $k$. -/
theorem isSemialgebraicSet_hull_coord (m k : ℕ) {S : Set (Fin (m + k) → ℝ)} (hS : S.Finite) :
    Convex.IsSemialgebraicSet (hull (Decomp.coord m k).admissibleDirs S) :=
  (Decomp.coord m k).isSemialgebraicSet_hull (finrank_coord_W m k) hS

/-- Union $\bigcup_{i=1}^d \mathrm{span}(e_i)$ of the $d$ coordinate axes in `Fin d → ℝ`, whose
lamination hull is the $d$-convex (separately coordinatewise convex) hull. -/
def coordAxesDirs (d : ℕ) : Set (Fin d → ℝ) :=
  ⋃ i : Fin d, (Submodule.span ℝ {(Pi.single i (1 : ℝ) : Fin d → ℝ)} : Set (Fin d → ℝ))

theorem coordAxesDirs_def (d : ℕ) :
    coordAxesDirs d =
      ⋃ i : Fin d, (Submodule.span ℝ {(Pi.single i (1 : ℝ) : Fin d → ℝ)} : Set (Fin d → ℝ)) := by
  rfl

private lemma hull_cast_coord_zero (d : ℕ) (S : Set (Fin d → ℝ)) :
    let e : (Fin (0 + d) → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ (Fin.castOrderIso (Nat.zero_add d)).symm.toEquiv
    e '' hull (Decomp.coord 0 d).admissibleDirs (e ⁻¹' S) = hull (coordAxesDirs d) S := by
  intro e
  have hcast : ∀ i : Fin d,
      e (Pi.single (Fin.natAdd 0 i) (1 : ℝ) : Fin (0 + d) → ℝ) =
        (Pi.single i (1 : ℝ) : Fin d → ℝ) := fun i ↦ by
    ext j
    simp only [e, LinearEquiv.funCongrLeft_apply, RelIso.coe_fn_toEquiv]
    change (Pi.single (Fin.natAdd 0 i) (1 : ℝ) : Fin (0 + d) → ℝ) ⟨j.1, by omega⟩ =
      (Pi.single i (1 : ℝ) : Fin d → ℝ) j
    by_cases hij : j = i
    · subst hij
      have hidx : (⟨j.1, by omega⟩ : Fin (0 + d)) = Fin.natAdd 0 j := Fin.ext (by simp)
      rw [hidx, Pi.single_eq_same, Pi.single_eq_same]
    · have hne : (⟨j.1, by omega⟩ : Fin (0 + d)) ≠ Fin.natAdd 0 i := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hij]
  have hadm : ∀ v : Fin (0 + d) → ℝ,
      v ∈ (Decomp.coord 0 d).admissibleDirs ↔ e v ∈ coordAxesDirs d := fun v ↦ by
    have hU0 : (Decomp.coord 0 d).U = ⊥ := by
      rw [Decomp.coord_U]; simp
    simp only [Decomp.mem_admissibleDirs_iff, hU0, bot_sup_eq, Decomp.coord_W,
      coordAxesDirs_def, mem_iUnion, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine exists_congr fun i ↦ ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, by rw [map_smul, hcast i]⟩
    · rintro ⟨c, hc⟩; refine ⟨c, e.injective ?_⟩; rw [map_smul, hcast i, hc]
  have hiter : ∀ t : ℕ,
      e '' iter (Decomp.coord 0 d).admissibleDirs t (e ⁻¹' S) = iter (coordAxesDirs d) t S := by
    intro t
    induction t with
    | zero => simp [e.surjective.image_preimage]
    | succ t ih =>
      simp only [iter_succ]
      ext z; simp only [mem_image, mem_step_iff]
      constructor
      · rintro ⟨_, ⟨x, hx, y, hy, hxy, α, hα0, hα1, rfl⟩, rfl⟩
        refine ⟨e x, by rw [← ih]; exact mem_image_of_mem e hx,
          e y, by rw [← ih]; exact mem_image_of_mem e hy,
          by rw [← map_sub]; exact (hadm _).mp hxy, α, hα0, hα1, by simp⟩
      · rintro ⟨x, hx, y, hy, hxy, α, hα0, hα1, rfl⟩
        rw [← ih] at hx hy
        obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
        refine ⟨α • x₀ + (1 - α) • y₀, ⟨x₀, hx₀, y₀, hy₀,
          (hadm _).mpr (by simpa using hxy), α, hα0, hα1, rfl⟩, by simp⟩
  simp_rw [hull_def, image_iUnion, hiter]

/-- Recovery of Matoušek's theorem: for every finite subset $S \subseteq \mathbb{R}^d$
(`Fin d → ℝ`), the $d$-convex hull `hull (coordAxesDirs d) S` is semialgebraic
(`Convex.IsSemialgebraicSet`). -/
theorem isSemialgebraicSet_dConvexHull {d : ℕ} {S : Set (Fin d → ℝ)} (hS : S.Finite) :
    Convex.IsSemialgebraicSet (hull (coordAxesDirs d) S) := by
  let e : (Fin (0 + d) → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Fin.castOrderIso (Nat.zero_add d)).symm.toEquiv
  have hpre : (e ⁻¹' S).Finite := hS.preimage e.injective.injOn
  rw [← hull_cast_coord_zero d S]
  exact (isSemialgebraicSet_hull_coord 0 d hpre).image_linearMap e.toLinearMap

/-- Recovery of Matoušek's theorem directly in terms of `TauCeti.IsSemialgebraic` on `Fin d → ℝ`. -/
theorem isSemialgebraic_dConvexHull {d : ℕ} {S : Set (Fin d → ℝ)} (hS : S.Finite) :
    TauCeti.IsSemialgebraic (hull (coordAxesDirs d) S) := by
  have h := isSemialgebraicSet_dConvexHull hS
  rw [Convex.isSemialgebraicSet_def] at h
  let eId : (Fin d → ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (Fin d → ℝ)) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Fin.castOrderIso (Module.finrank_fin_fun ℝ)).toEquiv
  have himg := h eId
  have hcomp : hull (coordAxesDirs d) S =
      (fun x : Fin d → ℝ ↦ eId x) ⁻¹' (eId '' hull (coordAxesDirs d) S) := by
    rw [eId.injective.preimage_image]
  have hId_eq : (fun x : Fin d → ℝ ↦ eId x) =
      fun (x : Fin d → ℝ) (i : Fin (Module.finrank ℝ (Fin d → ℝ))) ↦
        MvPolynomial.eval x
          (MvPolynomial.X ((Fin.castOrderIso (Module.finrank_fin_fun ℝ)) i)) := by
    ext x i; simp [eId]
  rw [hcomp, hId_eq]
  exact himg.preimage_eval _

/-- Semialgebraicity of the rank-one lamination hull of any finite subset $S$ of the space
`↥upperTriangularMat2` of $2 \times 2$ upper-triangular real matrices. -/
theorem isSemialgebraicSet_hull_upperTriangular {S : Set ↥upperTriangularMat2} (hS : S.Finite) :
    Convex.IsSemialgebraicSet (hull upperTriangularDecomp.admissibleDirs S) :=
  upperTriangularDecomp.isSemialgebraicSet_hull finrank_upperTriangularDecomp_W hS

/-- Determinant-zero formulation on `↥upperTriangularMat2`: the lamination hull of any finite set
$S$ of $2 \times 2$ upper-triangular matrices along the rank-at-most-one cone
`{M : ↥upperTriangularMat2 | Matrix.det (M : Matrix (Fin 2) (Fin 2) ℝ) = 0}` is semialgebraic. -/
theorem isSemialgebraicSet_hull_upperTriangular_detZero {S : Set ↥upperTriangularMat2}
    (hS : S.Finite) :
    Convex.IsSemialgebraicSet
      (hull {M : ↥upperTriangularMat2 | Matrix.det (M : Matrix (Fin 2) (Fin 2) ℝ) = 0} S) := by
  have heq : {M : ↥upperTriangularMat2 | Matrix.det (M : Matrix (Fin 2) (Fin 2) ℝ) = 0} =
      upperTriangularDecomp.admissibleDirs := by
    ext M
    simpa using (sub_mem_admissibleDirs_iff_det_eq_zero M 0).symm
  rw [heq]
  exact isSemialgebraicSet_hull_upperTriangular hS

/-- Ambient matrix formulation: for every finite set $S$ of $2 \times 2$ upper-triangular real
matrices (`∀ A ∈ S, A 1 0 = 0`), the lamination hull of $S$ inside `Matrix (Fin 2) (Fin 2) ℝ` along
the determinant-zero direction cone `{D : Matrix (Fin 2) (Fin 2) ℝ | Matrix.det D = 0}` is a
semialgebraic subset of `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isSemialgebraicSet_hull_upperTriangular_matrix
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hS : S.Finite) (hUT : ∀ A ∈ S, A 1 0 = 0) :
    Convex.IsSemialgebraicSet
      (hull {D : Matrix (Fin 2) (Fin 2) ℝ | Matrix.det D = 0} S) := by
  let S₀ : Set ↥upperTriangularMat2 := upperTriangularMat2.subtype ⁻¹' S
  have hS₀ : S₀.Finite := hS.preimage Subtype.val_injective.injOn
  have hiter : ∀ t : ℕ,
      upperTriangularMat2.subtype '' iter upperTriangularDecomp.admissibleDirs t S₀ =
        iter {D : Matrix (Fin 2) (Fin 2) ℝ | Matrix.det D = 0} t S := by
    intro t
    induction t with
    | zero =>
      ext A; simp only [iter_zero, mem_image, Set.mem_preimage, Submodule.coe_subtype, S₀]
      exact ⟨fun ⟨B, hB, hBA⟩ ↦ hBA ▸ hB, fun hA ↦ ⟨⟨A, mem_upperTriangularMat2_iff.mpr (hUT A hA)⟩,
        hA, rfl⟩⟩
    | succ t ih =>
      simp only [iter_succ]
      ext A; simp only [mem_image, mem_step_iff, mem_ofPred_eq, Submodule.coe_subtype]
      constructor
      · rintro ⟨_, ⟨x, hx, y, hy, hxy, α, hα0, hα1, rfl⟩, rfl⟩
        exact ⟨x.1, by rw [← ih]; exact mem_image_of_mem _ hx,
          y.1, by rw [← ih]; exact mem_image_of_mem _ hy,
          (sub_mem_admissibleDirs_iff_det_eq_zero x y).mp hxy, α, hα0, hα1, rfl⟩
      · rintro ⟨x, hx, y, hy, hdet, α, hα0, hα1, rfl⟩
        rw [← ih] at hx hy
        obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
        refine ⟨α • x₀ + (1 - α) • y₀, ⟨x₀, hx₀, y₀, hy₀,
          (sub_mem_admissibleDirs_iff_det_eq_zero x₀ y₀).mpr hdet, α, hα0, hα1, rfl⟩, rfl⟩
  have hhull : upperTriangularMat2.subtype '' hull upperTriangularDecomp.admissibleDirs S₀ =
      hull {D : Matrix (Fin 2) (Fin 2) ℝ | Matrix.det D = 0} S := by
    simp_rw [hull_def, image_iUnion, hiter]
  rw [← hhull]
  exact (isSemialgebraicSet_hull_upperTriangular hS₀).image_linearMap upperTriangularMat2.subtype

end Lamination

/-! ### 3. Regular-Octagon Hemihedron and Geometry of Finite Kleene Iterates -/

namespace Convex

/-- The $8$ vertices $P_1, \dots, P_8$ of the regular octagon of radius $1$ centered at
$(11 / 4, 1)$ in `EuclideanSpace ℝ (Fin 2)`, indexed by `r : Fin 8` at angle $r \pi / 4$. -/
noncomputable def figOctagonVertex (r : Fin 8) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(11 / 4 : ℝ) + Real.cos ((r : ℝ) * (Real.pi / 4)),
    (1 : ℝ) + Real.sin ((r : ℝ) * (Real.pi / 4))]

/-- Planar subset in `EuclideanSpace ℝ (Fin 2)` formed by the union of the relative interior of the
regular octagon `convexHull ℝ (Set.range figOctagonVertex)` and its four alternating vertices at
angles $45^\circ, 135^\circ, 225^\circ, 315^\circ$ (`r = 1, 3, 5, 7`). -/
noncomputable def figHemihedraExampleB : Set (EuclideanSpace ℝ (Fin 2)) :=
  intrinsicInterior ℝ (convexHull ℝ (Set.range figOctagonVertex)) ∪
    intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 1}) ∪
    intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 3}) ∪
    intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 5}) ∪
    intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 7})

theorem figHemihedraExampleB_def : figHemihedraExampleB =
    intrinsicInterior ℝ (convexHull ℝ (Set.range figOctagonVertex)) ∪
      intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 1}) ∪
      intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 3}) ∪
      intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 5}) ∪
      intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex 7}) := by rfl

private lemma figOctagonVertex_coords :
    let s : ℝ := Real.sqrt 2 / 2
    figOctagonVertex 0 = !₂[11 / 4 + 1, 1] ∧
    figOctagonVertex 1 = !₂[11 / 4 + s, 1 + s] ∧
    figOctagonVertex 2 = !₂[11 / 4, 1 + 1] ∧
    figOctagonVertex 3 = !₂[11 / 4 - s, 1 + s] ∧
    figOctagonVertex 4 = !₂[11 / 4 - 1, 1] ∧
    figOctagonVertex 5 = !₂[11 / 4 - s, 1 - s] ∧
    figOctagonVertex 6 = !₂[11 / 4, 1 - 1] ∧
    figOctagonVertex 7 = !₂[11 / 4 + s, 1 - s] := by
  intro s
  have hc3 : Real.cos ((3 : ℝ) * (Real.pi / 4)) = -s := by
    rw [show (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs3 : Real.sin ((3 : ℝ) * (Real.pi / 4)) = s := by
    rw [show (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hc5 : Real.cos ((5 : ℝ) * (Real.pi / 4)) = -s := by
    rw [show (5 : ℝ) * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_four]
  have hs5 : Real.sin ((5 : ℝ) * (Real.pi / 4)) = -s := by
    rw [show (5 : ℝ) * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_four]
  have hc6 : Real.cos ((6 : ℝ) * (Real.pi / 4)) = 0 := by
    rw [show (6 : ℝ) * (Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hs6 : Real.sin ((6 : ℝ) * (Real.pi / 4)) = -1 := by
    rw [show (6 : ℝ) * (Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hc7 : Real.cos ((7 : ℝ) * (Real.pi / 4)) = s := by
    rw [show (7 : ℝ) * (Real.pi / 4) = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_four]
  have hs7 : Real.sin ((7 : ℝ) * (Real.pi / 4)) = -s := by
    rw [show (7 : ℝ) * (Real.pi / 4) = 2 * Real.pi - Real.pi / 4 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [figOctagonVertex]
  · ext j; fin_cases j <;> simp [figOctagonVertex, Real.cos_pi_div_four, Real.sin_pi_div_four, s]
  · ext j; fin_cases j <;>
      simp [figOctagonVertex, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring]
  · ext j; fin_cases j <;> simp [figOctagonVertex, hc3, hs3]; ring
  · ext j; fin_cases j <;>
      simp [figOctagonVertex, show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring]; ring
  · ext j; fin_cases j <;> simp [figOctagonVertex, hc5, hs5] <;> ring
  · ext j; fin_cases j <;> simp [figOctagonVertex, hc6, hs6]
  · ext j; fin_cases j <;> simp [figOctagonVertex, hc7, hs7]; ring

private lemma openSegment_subset_of_midpoint_mem {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : Set V} (hQ : Convex ℝ Q) {x y : V}
    (hx : x ∈ Q) (hy : y ∈ Q)
    (hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ intrinsicInterior ℝ Q) :
    openSegment ℝ x y ⊆ intrinsicInterior ℝ Q := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  set m : V := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hmem : a • x + b • y ∈ openSegment ℝ m y :=
      ⟨2 * a, b - a, by linarith, by linarith, by linarith, by
        dsimp [m]; rw [smul_add, smul_smul, smul_smul, add_assoc]
        congr 1
        · congr 1; ring
        · rw [← add_smul]; congr 1; ring⟩
    exact hQ.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hm
      (subset_intrinsicClosure hy) hmem
  · have ha2 : a = 1 / 2 := by linarith
    simpa [m, ha2] using hm
  · have hmem : a • x + b • y ∈ openSegment ℝ m x :=
      ⟨2 * b, a - b, by linarith, by linarith, by linarith, by
        dsimp [m]; rw [smul_add, smul_smul, smul_smul]
        rw [add_comm ((2 * b * (1 / 2)) • x) ((2 * b * (1 / 2)) • y), add_assoc]
        rw [← add_smul, add_comm ((2 * b * (1 / 2)) • y)]
        congr 1
        · congr 1; ring
        · congr 1; ring⟩
    exact hQ.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hm
      (subset_intrinsicClosure hx) hmem

/-- The regular octagon with four alternating vertices `figHemihedraExampleB` is a hemihedron. -/
theorem isHemihedron_figHemihedraExampleB : IsHemihedron figHemihedraExampleB := by
  classical
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range figOctagonVertex)
  have hQconv : Convex ℝ Q := convex_convexHull ℝ _
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := figOctagonVertex_coords
  set s : ℝ := Real.sqrt 2 / 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt : s < 1 := by
    have hsq : Real.sqrt 2 < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [s]; linarith
  let vCoord : Fin 8 → ℝ × ℝ
    | 0 => (11 / 4 + 1, 1)
    | 1 => (11 / 4 + s, 1 + s)
    | 2 => (11 / 4, 1 + 1)
    | 3 => (11 / 4 - s, 1 + s)
    | 4 => (11 / 4 - 1, 1)
    | 5 => (11 / 4 - s, 1 - s)
    | 6 => (11 / 4, 1 - 1)
    | 7 => (11 / 4 + s, 1 - s)
  have hvCoord (r : Fin 8) :
      figOctagonVertex r = !₂[(vCoord r).1, (vCoord r).2] := by
    rcases r with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hr⟩
    exacts [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, by omega]
  have hinj : Function.Injective figOctagonVertex := by
    intro r₁ r₂ h
    rw [hvCoord r₁, hvCoord r₂] at h
    have h0 : (vCoord r₁).1 = (vCoord r₂).1 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (vCoord r₁).2 = (vCoord r₂).2 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 1
    by_contra hne
    have hval : r₁.1 ≠ r₂.1 := fun hv ↦ hne (Fin.ext hv)
    rcases r₁ with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n₁, hr₁⟩
    on_goal 9 => omega
    all_goals
      rcases r₂ with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n₂, hr₂⟩
      any_goals omega
      all_goals
        dsimp [vCoord] at h0 h1
        linarith
  let σ : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image figOctagonVertex
  have hσ_coe : (σ : Set (EuclideanSpace ℝ (Fin 2))) = Set.range figOctagonVertex := by simp [σ]
  let o : EuclideanSpace ℝ (Fin 2) := !₂[11 / 4, 1]
  have ho_mem : o ∈ intrinsicInterior ℝ Q := by
    rw [show Q = convexHull ℝ (σ : Set _) by rw [hσ_coe],
      ← Lamination.openConvHull_eq_intrinsicInterior_convexHull (by simp [σ]),
      Lamination.mem_openConvHull_iff]
    refine ⟨by simp [σ], fun _ ↦ (1 / 8 : ℝ), fun _ _ ↦ by norm_num, ?_, ?_⟩
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]; norm_num
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h, Fin.sum_univ_eight]
      ext j; fin_cases j <;>
        simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, o] <;> ring
  have hray (r : Fin 8) : openSegment ℝ o (figOctagonVertex r) ⊆ intrinsicInterior ℝ Q :=
    hQconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior ho_mem
      (subset_intrinsicClosure (subset_convexHull ℝ _ (mem_range_self r)))
  have hmid (i j : Fin 8) (hi : i ∈ ({1, 3, 5, 7} : Finset (Fin 8)))
      (hj : j ∈ ({1, 3, 5, 7} : Finset (Fin 8))) (hij : i ≠ j) :
      (1 / 2 : ℝ) • figOctagonVertex i + (1 / 2 : ℝ) • figOctagonVertex j ∈
        intrinsicInterior ℝ Q := by
    have hadj (r : Fin 8) (heq : (1 / 2 : ℝ) • figOctagonVertex i +
        (1 / 2 : ℝ) • figOctagonVertex j = (1 - s) • o + s • figOctagonVertex r) :
        (1 / 2 : ℝ) • figOctagonVertex i + (1 / 2 : ℝ) • figOctagonVertex j ∈
          intrinsicInterior ℝ Q :=
      hray r ⟨1 - s, s, sub_pos.mpr hs_lt, hs_pos, by ring, heq.symm⟩
    fin_cases i <;> simp at hi <;> fin_cases j <;> simp at hj
    · exact (hij rfl).elim
    · exact hadj 2 (by ext m; fin_cases m <;> simp [hc1, hc2, hc3, o] <;> ring)
    · convert ho_mem using 1; ext m; fin_cases m <;> simp [hc1, hc5, o] <;> ring
    · exact hadj 0 (by ext m; fin_cases m <;> simp [hc1, hc0, hc7, o] <;> ring)
    · exact hadj 2 (by ext m; fin_cases m <;> simp [hc3, hc2, hc1, o] <;> ring)
    · exact (hij rfl).elim
    · exact hadj 4 (by ext m; fin_cases m <;> simp [hc3, hc4, hc5, o] <;> ring)
    · convert ho_mem using 1; ext m; fin_cases m <;> simp [hc3, hc7, o] <;> ring
    · convert ho_mem using 1; ext m; fin_cases m <;> simp [hc5, hc1, o] <;> ring
    · exact hadj 4 (by ext m; fin_cases m <;> simp [hc5, hc4, hc3, o] <;> ring)
    · exact (hij rfl).elim
    · exact hadj 6 (by ext m; fin_cases m <;> simp [hc5, hc6, hc7, o] <;> ring)
    · exact hadj 0 (by ext m; fin_cases m <;> simp [hc7, hc0, hc1, o] <;> ring)
    · convert ho_mem using 1; ext m; fin_cases m <;> simp [hc7, hc3, o] <;> ring
    · exact hadj 6 (by ext m; fin_cases m <;> simp [hc7, hc6, hc5, o] <;> ring)
    · exact (hij rfl).elim
  have hsingle (r : Fin 8) :
      intrinsicInterior ℝ (convexHull ℝ {figOctagonVertex r}) = {figOctagonVertex r} := by
    rw [convexHull_singleton, intrinsicInterior_singleton]
  have hB_eq : figHemihedraExampleB =
      intrinsicInterior ℝ Q ∪
        (⋃ r ∈ ({1, 3, 5, 7} : Finset (Fin 8)), ({figOctagonVertex r} : Set _)) := by
    rw [figHemihedraExampleB_def, hsingle, hsingle, hsingle, hsingle]
    ext x; simp [Q]
  have hsubQ : figHemihedraExampleB ⊆ Q := by
    rw [hB_eq]; refine union_subset intrinsicInterior_subset (iUnion₂_subset fun r _ ↦ ?_)
    exact singleton_subset_iff.mpr (subset_convexHull ℝ _ (mem_range_self r))
  have hconv : Convex ℝ figHemihedraExampleB := by
    refine convex_iff_openSegment_subset.mpr fun x hx y hy ↦ ?_
    have hx' := hx; have hy' := hy; rw [hB_eq] at hx' hy' ⊢
    rcases hx' with hxQ | hxV
    · exact (hQconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hxQ
        (subset_intrinsicClosure (hsubQ hy))).trans subset_union_left
    · rcases hy' with hyQ | hyV
      · rw [openSegment_symm]
        exact (hQconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hyQ
          (subset_intrinsicClosure (hsubQ hx))).trans subset_union_left
      · simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hxV hyV
        obtain ⟨i, hi, rfl⟩ := hxV; obtain ⟨j, hj, rfl⟩ := hyV
        by_cases hij : i = j
        · subst hij; rw [openSegment_same]
          exact fun z hz ↦ Or.inr (mem_biUnion hi hz)
        · exact (openSegment_subset_of_midpoint_mem hQconv
            (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j))
            (hmid i j hi hj hij)).trans subset_union_left
  refine isHemihedron_iff.mpr ⟨hconv,
    {Q, convexHull ℝ {figOctagonVertex 1}, convexHull ℝ {figOctagonVertex 3},
      convexHull ℝ {figOctagonVertex 5}, convexHull ℝ {figOctagonVertex 7}},
    fun q hq ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPolytope_iff.mpr ⟨σ, congrArg (convexHull ℝ) hσ_coe⟩
    · rw [convexHull_singleton]; exact isPolytope_singleton _
    · rw [convexHull_singleton]; exact isPolytope_singleton _
    · rw [convexHull_singleton]; exact isPolytope_singleton _
    · rw [convexHull_singleton]; exact isPolytope_singleton _
  · ext x; rw [figHemihedraExampleB_def]; simp [Q]

/-- In any real normed space, the topological closure `closure H` of any hemihedron `H` is a
convex polytope. -/
theorem IsHemihedron.isPolytope_closure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Set V} (hH : IsHemihedron H) :
    IsPolytope (closure H) := by
  classical
  obtain ⟨hconv, Q, hQ, hHeq⟩ := isHemihedron_iff.mp hH
  let Q' : Finset (Set V) := Q.filter fun q ↦ (intrinsicInterior ℝ q).Nonempty
  have hHeq' : H = ⋃ q ∈ Q', intrinsicInterior ℝ q := by
    rw [hHeq]; ext x; simp only [mem_iUnion, exists_prop, Q', Finset.mem_filter]
    exact ⟨fun ⟨q, hq, hx⟩ ↦ ⟨q, ⟨hq, ⟨x, hx⟩⟩, hx⟩, fun ⟨q, ⟨hq, _⟩, hx⟩ ↦ ⟨q, hq, hx⟩⟩
  choose S_of hS_of using fun q : ↥Q' ↦
    isPolytope_iff.mp (hQ q.1 (Finset.mem_filter.mp q.2).1)
  let S : Finset V := Q'.attach.biUnion S_of
  refine isPolytope_iff.mpr ⟨S, Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ hconv.closure
    intro v hv
    obtain ⟨q, -, hvS⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp q.2).2
    have hvq : v ∈ q.1 := hS_of q ▸ subset_convexHull ℝ _ hvS
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x₀ + t • v) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • x₀ + t • v)
        (nhdsWithin 1 (Iio 1)) (nhds v) := by
      simpa [sub_self, zero_smul, one_smul, zero_add] using
        (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine closure_mono (show intrinsicInterior ℝ q.1 ⊆ H from
      hHeq' ▸ subset_biUnion_of_mem q.2) (mem_closure_of_tendsto htend ?_)
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with t ht
    exact (hQ q.1 (Finset.mem_filter.mp q.2).1).convex
      |>.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀
        (subset_intrinsicClosure hvq) ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, rfl⟩
  · refine closure_minimal ?_ (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    rw [hHeq']; refine iUnion₂_subset fun q hq ↦ intrinsicInterior_subset.trans ?_
    have hq_eq : convexHull ℝ (S_of ⟨q, hq⟩ : Set V) = q := hS_of ⟨q, hq⟩
    rw [← hq_eq]
    exact convexHull_mono fun x hx ↦
      Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, hx⟩

private lemma HasGoodClosure.evalCL_mem {V Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] [Fintype Ω_p] {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ)
    {X : Ω_v → Set V} {P : Ω_p → Set V} (hX : ∀ v, X v ∈ ℬ) (hP : ∀ p, P p ∈ ℬ)
    (E : FormalCL Ω_v Ω_p) : evalCL E X P ∈ ℬ := by
  classical
  rw [evalCL_def]
  let sv := Finset.univ.filter (fun v : Ω_v ↦ 0 < E.coeff (.inl v))
  let sp := Finset.univ.filter (fun p : Ω_p ↦ 0 < E.coeff (.inr p))
  rcases sv.eq_empty_or_nonempty with hsv0 | hsv <;>
    rcases sp.eq_empty_or_nonempty with hsp0 | hsp
  · exfalso
    have hv0 : ∀ v : Ω_v, E.coeff (.inl v) = 0 := fun v ↦
      le_antisymm (not_lt.mp fun h ↦ Finset.notMem_empty v
        (hsv0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)) (E.coeff_nonneg (.inl v))
    have hp0 : ∀ p : Ω_p, E.coeff (.inr p) = 0 := fun p ↦
      le_antisymm (not_lt.mp fun h ↦ Finset.notMem_empty p
        (hsp0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)) (E.coeff_nonneg (.inr p))
    have hsum := E.sum_coeff; rw [Fintype.sum_sum_type] at hsum; simp [hv0, hp0] at hsum
  · change (∑ v ∈ sv, E.coeff (.inl v) • X v) + (∑ p ∈ sp, E.coeff (.inr p) • P p) ∈ ℬ
    rw [hsv0, Finset.sum_empty, zero_add]
    exact hℬ.sum_mem hsp fun p _ ↦ hℬ.smul_mem (E.coeff_nonneg (.inr p)) (hP p)
  · change (∑ v ∈ sv, E.coeff (.inl v) • X v) + (∑ p ∈ sp, E.coeff (.inr p) • P p) ∈ ℬ
    rw [hsp0, Finset.sum_empty, add_zero]
    exact hℬ.sum_mem hsv fun v _ ↦ hℬ.smul_mem (E.coeff_nonneg (.inl v)) (hX v)
  · exact hℬ.add_mem
      (hℬ.sum_mem hsv fun v _ ↦ hℬ.smul_mem (E.coeff_nonneg (.inl v)) (hX v))
      (hℬ.sum_mem hsp fun p _ ↦ hℬ.smul_mem (E.coeff_nonneg (.inr p)) (hP p))

/-- Under any `HasGoodClosure ℬ`, every finite Kleene iterate `itrFromEmpty i I P v` belongs to `ℬ`
whenever every parameter `P p` belongs to `ℬ`. -/
theorem HasGoodClosure.itrFromEmpty_mem {V Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] [Fintype Ω_p] {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ)
    (i : ℕ) (I : IneqSystem Ω_v Ω_p) {P : Ω_p → Set V} (hP : ∀ p, P p ∈ ℬ) (v : Ω_v) :
    ((itrFromEmpty i I P v : ConvexSubset V) : Set V) ∈ ℬ := by
  rw [itrFromEmpty_def]
  induction i generalizing v with
  | zero => simp [hℬ.empty_mem]
  | succ i ih =>
    rw [itr_succ, coe_knasterTarskiOp_apply]
    refine hℬ.convexHull_mem (hℬ.union_mem (ih v) ?_)
    rw [evalPoly_def]
    refine hℬ.biUnion_mem fun M _ ↦ ?_
    rw [evalMonomial_def]
    exact hℬ.finsetPosGeomJoin_mem fun E _ ↦ hℬ.evalCL_mem ih hP E

/-- In a finite-dimensional real normed space, if every parameter `P p` belongs to
`hemihedraUnionFamily V`, then every finite Kleene iterate `(itrFromEmpty i I P v : Set V)` is a
hemihedron. -/
theorem isHemihedron_itrFromEmpty_of_hemihedraUnionFamily {V Ω_v Ω_p : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype Ω_v] [Fintype Ω_p]
    (i : ℕ) (I : IneqSystem Ω_v Ω_p) {P : Ω_p → Set V}
    (hP : ∀ p, P p ∈ hemihedraUnionFamily V) (v : Ω_v) :
    IsHemihedron ((itrFromEmpty i I P v : ConvexSubset V) : Set V) := by
  obtain ⟨hb, hsemi⟩ := mem_hemihedraUnionFamily_iff.mp
    (hasGoodClosure_hemihedraUnionFamily.itrFromEmpty_mem i I hP v)
  exact isHemihedron_iff_isBounded_convex_isSemilinear.mpr
    ⟨hb, (itrFromEmpty i I P v).convex, hsemi⟩

/-- In a finite-dimensional real normed space, if every parameter `P p` belongs to
`hemihedraUnionFamily V`, then the topological closure of every finite Kleene iterate
`closure (itrFromEmpty i I P v : Set V)` is a convex polytope. -/
theorem isPolytope_closure_itrFromEmpty_of_hemihedraUnionFamily {V Ω_v Ω_p : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype Ω_v] [Fintype Ω_p]
    (i : ℕ) (I : IneqSystem Ω_v Ω_p) {P : Ω_p → Set V}
    (hP : ∀ p, P p ∈ hemihedraUnionFamily V) (v : Ω_v) :
    IsPolytope (closure ((itrFromEmpty i I P v : ConvexSubset V) : Set V)) :=
  (isHemihedron_itrFromEmpty_of_hemihedraUnionFamily i I hP v).isPolytope_closure

/-- For the planar singleton assignment `figOurSolParams` of `runningExampleSystem`, every finite
Kleene iterate `(itrFromEmpty i runningExampleSystem figOurSolParams v : Set _)` is a hemihedron. -/
theorem isHemihedron_itrFromEmpty_figOurSolParams (i : ℕ) (v : Fin 2) :
    IsHemihedron ((itrFromEmpty i runningExampleSystem figOurSolParams v :
      ConvexSubset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
  isHemihedron_itrFromEmpty_of_hemihedraUnionFamily i runningExampleSystem
    (fun p ↦ by fin_cases p <;> simp [singleton_mem_hemihedraUnionFamily]) v

/-- For the planar singleton assignment `figOurSolParams` of `runningExampleSystem`, the closure of
every finite Kleene iterate `(itrFromEmpty i runningExampleSystem figOurSolParams v : Set _)` is a
convex polytope in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPolytope_closure_itrFromEmpty_figOurSolParams (i : ℕ) (v : Fin 2) :
    IsPolytope (closure ((itrFromEmpty i runningExampleSystem figOurSolParams v :
      ConvexSubset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (isHemihedron_itrFromEmpty_figOurSolParams i v).isPolytope_closure

end Convex
end Papers.arxiv_2608_07794
