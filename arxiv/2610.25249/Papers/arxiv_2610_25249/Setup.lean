module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.GroundStateResponse
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.GibbsState
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Spatial Graphs, Local Observable Algebras, Interactions, and Low-Temperature Assumptions

This module formalizes Section 2 and the standing locality and spectral
assumptions of Henheik–Lemm–Wessel (`arXiv:2610.25249v1`) on top of `PaperLib`
(`QuantumSpin` in `GroundStateResponse` / `StretchedLiebRobinson`, `Matrix.gibbsDensity` in
`Gibbs`), `TauCeti.QuantumSpin`, and `Mathlib.Combinatorics.SimpleGraph`:

- **Spatial structure (`\eqref{eq:dimension}`)**: finite connected graphs `G : SimpleGraph Λ`
  equipped with the graph distance `graphDist`, and transparent recalls of the canonical
  `QuantumSpin` metric balls `graphBall`, subset diameter `finsetDiam` (`subsetDiam`), subset
  distance `setDist`, `r`-fattenings `fattening`, and polynomial volume-growth class
  `IsVolumeGrowthGraph G D Cvol` ($\mathcal{G}(D, \Cvol)$).
- **Local algebras & conditional expectations (`\cite[Lemma A.6]{HW2024}`)**: local matrix algebras
  `LocalAlg S X := Matrix (X → S) (X → S) ℂ`, canonical embeddings `localEmbed`, and normalized
  partial-trace conditional expectations `condExp` ($\Pi_X$), including operator-norm contractivity
  `norm_condExp_le` proved via Cauchy–Schwarz over the complement configuration space.
- **Interactions, SLT operators & stretched exponentials
  (`\eqref{eq:intSLT}`–`\eqref{eq:interaction-norm}`)**:
  `TauCeti.QuantumSpin.Interaction` local Hamiltonians `localHamiltonian`, together with canonical
  recalls of stretched exponential weights `stretchedExp b p` (`QuantumSpin.stretchedExp`) and the
  `(b, p)`-localized SLT interaction norm `sltNorm` (`QuantumSpin.sltInteractionNorm`).
- **Gibbs states & ground-state projections (`\eqref{eq:Gibbsstategeneral}`)**: canonical recalls of
  Gibbs density matrices `gibbsDensityMatrix K β := Matrix.gibbsDensity K β⁻¹` ($\rho_\beta[K]$)
  and ground-state projections `groundStateProj` (`QuantumSpin.groundStateProj`, $\rho_\infty[K]$),
  together with the four core assumptions `(UGGS)` (recalling
  `QuantumSpin.HasUniqueGappedGroundState`), `(CONV)` and `(LI)` (with nonnegative monotone
  bounds `fCONV, fLI : [0, ∞) → [0, ∞)`), and `(CLEDOS)`.

## Main declarations

- `graphDist`, `graphBall`, `finsetDiam`, `setDist`, `fattening`, `IsVolumeGrowthGraph`,
  `IsConnectedSubgraph`: graph metric, `r`-fattenings, volume-growth class
  $\mathcal{G}(D, \Cvol)$, and induced-connected subgraphs.
- `card_fattening_le`, `connected_fattening`, `graphBall_subset_fattening`,
  `setDist_le_sum_finsetDiam`: volume, connectivity, ball-inclusion, and chain-distance estimates
  for fattenings.
- `LocalAlg`, `localEmbed`, `condExp`, `norm_condExp_le`, `condExp_localEmbed`, `trace_condExp`,
  `isHermitian_condExp`: local observable algebras and contractive conditional expectations
  $\Pi_X$.
- `stretchedExp`, `stretchedExp_mul_le_stretchedExp_add`, `sltNorm`, `gibbsDensityMatrix`,
  `groundStateProj`: stretched exponential localization weights, submultiplicativity for
  `p ∈ (0, 1]`, SLT interaction norm $\|\Phi\|_{b,p}$, Gibbs density matrices, and ground-state
  projections.
- `HasUniqueGappedGroundState`, `HasUniformGappedGroundState`, `HasConvergingGibbsState`,
  `HasLocalIndistinguishability`, `HasUniformLocalIndistinguishability`,
  `HasControlledLowEnergyDOS`: Assumptions `(UGGS)`, `(CONV)`, `(LI)`, and `(CLEDOS)`.

## Source correspondence

- `\label{eq:dimension}`: `IsVolumeGrowthGraph`, `graphBall`, `fattening`, `card_fattening_le`.
- `\label{eq:intSLT}`, `\label{eq:interaction-norm}`:
  `TauCeti.QuantumSpin.Interaction.localHamiltonian`, `stretchedExp`, `sltNorm`.
- `\label{eq:Gibbsstategeneral}`: `gibbsDensityMatrix`, `groundStateProj`.
- `\label{ass:gapGS}`: `HasUniqueGappedGroundState`, `HasUniformGappedGroundState`.
- `\label{ass:conv}`: `HasConvergingGibbsState`.
- `\label{ass:LI}`: `HasLocalIndistinguishability`, `HasUniformLocalIndistinguishability`.
- `\label{ass:CLEDOS}`: `HasControlledLowEnergyDOS`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Spatial Graph Structure, Volume Growth, and Fattenings -/

section SpatialGraphMetric

variable {Λ : Type*} (G : SimpleGraph Λ)

/-- Real-valued graph distance `d(x, y)` on a graph `G`. -/
abbrev graphDist (x y : Λ) : ℝ :=
  (G.dist x y : ℝ)

theorem graphDist_def (x y : Λ) : graphDist G x y = (G.dist x y : ℝ) :=
  rfl

@[simp]
theorem graphDist_self (x : Λ) : graphDist G x x = 0 := by
  simp

theorem graphDist_nonneg (x y : Λ) : 0 ≤ graphDist G x y :=
  Nat.cast_nonneg _

theorem graphDist_symm (x y : Λ) : graphDist G x y = graphDist G y x := by
  simp [SimpleGraph.dist_comm]

theorem graphDist_triangle (hG : G.Connected) (x y z : Λ) :
    graphDist G x z ≤ graphDist G x y + graphDist G y z := by
  exact_mod_cast hG.dist_triangle (u := x) (v := y) (w := z)

/-- The diameter `diam(Z) = sup_{x, y ∈ Z} d(x, y)` of a finite site subset `Z` (`0` when `Z`
has at most one element). -/
abbrev finsetDiam (Z : Finset Λ) : ℝ :=
  QuantumSpin.subsetDiam G Z

/-- Distance `d(X, Y) = inf_{x ∈ X, y ∈ Y} d(x, y)` between two finite subsets (`0` if either is
empty). -/
abbrev setDist (X Y : Finset Λ) : ℝ :=
  QuantumSpin.setDist G X Y

/-- Chain triangle inequality used in Appendix B: if a chain of sets `Z_1, ..., Z_k` connects
`X` to `Y` in the sense that each `Z_l` intersects `X ∪ Z_1 ∪ ... ∪ Z_{l-1}` and `Z_1 ∪ ... ∪ Z_k`
intersects `Y`, then `d(X, Y) ≤ ∑_{j=1}^k diam(Z_j)`. -/
theorem setDist_le_sum_finsetDiam [DecidableEq Λ] (hG : G.Connected) {X Y : Finset Λ}
    {k : ℕ} (Z : Fin k → Finset Λ)
    (hchain : ∀ l : Fin k,
      (Z l ∩ (X ∪ (Finset.univ.filter fun j : Fin k => j.1 < l.1).biUnion Z)).Nonempty)
    (hY : ((Finset.univ.biUnion Z) ∩ Y).Nonempty) :
    setDist G X Y ≤ ∑ j : Fin k, finsetDiam G (Z j) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k) (u : Λ),
      u ∈ X ∪ (Finset.univ.filter fun j : Fin k => j.1 < m).biUnion Z →
      ∃ x ∈ X, graphDist G x u ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m),
        finsetDiam G (Z j) := by
    intro m
    induction m with
    | zero =>
      intro _ u hu
      simp only [Finset.filter_false_of_mem (fun _ _ => Nat.not_lt_zero _),
        Finset.biUnion_empty, Finset.union_empty] at hu
      exact ⟨u, hu, by simp⟩
    | succ m ih =>
      intro hm u hu
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      let idx : Fin k := ⟨m, hm_lt⟩
      have hsplit : (Finset.univ.filter fun j : Fin k => j.1 < m + 1) =
          insert idx (Finset.univ.filter fun j : Fin k => j.1 < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]
        omega
      rw [hsplit, Finset.biUnion_insert, ← Finset.union_assoc, Finset.union_right_comm] at hu
      rcases Finset.mem_union.mp hu with hu_prev | hu_idx
      · obtain ⟨x, hx, hle⟩ := ih (Nat.le_of_succ_le hm) u hu_prev
        refine ⟨x, hx, hle.trans ?_⟩
        rw [hsplit]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) ?_
        intro j _ _
        exact QuantumSpin.subsetDiam_nonneg G (Z j)
      · obtain ⟨w, hw⟩ := hchain idx
        rw [Finset.mem_inter] at hw
        obtain ⟨x, hx, hle⟩ := ih (Nat.le_of_succ_le hm) w hw.2
        refine ⟨x, hx, ?_⟩
        calc graphDist G x u
            ≤ graphDist G x w + graphDist G w u := graphDist_triangle G hG x w u
          _ ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m), finsetDiam G (Z j)) +
                finsetDiam G (Z idx) :=
              add_le_add hle (QuantumSpin.dist_le_subsetDiam G hw.1 hu_idx)
          _ = ∑ j ∈ insert idx (Finset.univ.filter fun j : Fin k => j.1 < m),
                finsetDiam G (Z j) := by
              rw [Finset.sum_insert]
              · ring
              · simp [idx]
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m + 1), finsetDiam G (Z j) := by
              rw [← hsplit]
  obtain ⟨y, hy⟩ := hY
  rw [Finset.mem_inter, Finset.mem_biUnion] at hy
  obtain ⟨⟨j₀, _, hyj₀⟩, hyY⟩ := hy
  have hy_union : y ∈ X ∪ (Finset.univ.filter fun j : Fin k => j.1 < k).biUnion Z := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₀, ?_, hyj₀⟩)
    simp
  obtain ⟨x, hxX, hle⟩ := hprefix k le_rfl y hy_union
  calc setDist G X Y
      ≤ graphDist G x y := QuantumSpin.setDist_le_dist G hxX hyY
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k), finsetDiam G (Z j) := hle
    _ = ∑ j : Fin k, finsetDiam G (Z j) := by
        congr 1
        ext j
        simp

end SpatialGraphMetric

section SpatialGraphBalls

variable {Λ : Type*} [Fintype Λ] (G : SimpleGraph Λ)

/-- The closed ball `B_r(x) = {y ∈ Λ : d(x, y) ≤ r}` of radius `r` centered at `x`. -/
abbrev graphBall (r : ℝ) (x : Λ) : Finset Λ :=
  QuantumSpin.graphBall G r x

theorem self_mem_graphBall {r : ℝ} (hr : 0 ≤ r) (x : Λ) : x ∈ graphBall G r x :=
  (QuantumSpin.mem_graphBall_iff G).2 (by simpa using hr)

/-- The `r`-fattening `X_r = {y ∈ Λ : ∃ x ∈ X, d(x, y) ≤ r}` of `X` in `Λ`. -/
abbrev fattening (X : Finset Λ) (r : ℝ) : Finset Λ :=
  QuantumSpin.fattening G X r

private lemma fattening_eq_biUnion [DecidableEq Λ] (X : Finset Λ) (r : ℝ) :
    fattening G X r = X.biUnion (fun x => graphBall G r x) := by
  ext y
  simp [QuantumSpin.mem_fattening_iff, QuantumSpin.mem_graphBall_iff]

/-- Graph volume-growth condition `\mathcal{G}(D, \Cvol)` (`\eqref{eq:dimension}`):
for every `r > 0` and every vertex `x ∈ Λ`, `|B_r(x)| ≤ 1 + Cvol * r ^ D`. -/
abbrev IsVolumeGrowthGraph (D : ℕ) (Cvol : ℝ) : Prop :=
  QuantumSpin.IsVolumeGrowthGraph G D Cvol

/-- Volume bound for `r`-fattenings (`|X_r| ≤ |X| * (1 + Cvol * r ^ D)`). -/
theorem card_fattening_le {D : ℕ} {Cvol : ℝ} (hvol : IsVolumeGrowthGraph G D Cvol)
    (X : Finset Λ) {r : ℝ} (hr : 0 < r) :
    ((fattening G X r).card : ℝ) ≤ (X.card : ℝ) * (1 + Cvol * r ^ D) := by
  classical
  change QuantumSpin.IsVolumeGrowthGraph G D Cvol at hvol
  rw [QuantumSpin.isVolumeGrowthGraph_def] at hvol
  calc ((fattening G X r).card : ℝ)
      = ((X.biUnion (fun x => graphBall G r x)).card : ℝ) := by rw [fattening_eq_biUnion]
    _ ≤ ∑ x ∈ X, ((graphBall G r x).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, (1 + Cvol * r ^ D) := by
        refine Finset.sum_le_sum fun x _ => hvol x r hr
    _ = (X.card : ℝ) * (1 + Cvol * r ^ D) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- For `r > R_0` and `x ∈ X`, the closed ball `B_{R_0}(x)` lies inside the `r`-fattening `X_r`. -/
theorem graphBall_subset_fattening {X : Finset Λ} {x : Λ} (hx : x ∈ X) {R₀ r : ℝ}
    (hr : R₀ < r) :
    graphBall G R₀ x ⊆ fattening G X r := by
  intro y hy
  rw [QuantumSpin.mem_graphBall_iff] at hy
  rw [QuantumSpin.mem_fattening_iff]
  exact ⟨x, hx, hy.trans hr.le⟩

/-- A finite subset `X ⊆ Λ` is induced-connected in `G`. -/
def IsConnectedSubgraph (X : Finset Λ) : Prop :=
  (G.induce (X : Set Λ)).Connected

/-- Helper: every vertex along a shortest walk from `x₀ ∈ X` to `v` of length `≤ r` lies inside
`fattening G X r` and is reachable from `x₀` inside `fattening G X r`. -/
private lemma reachable_fattening_of_walk {X : Finset Λ} {x₀ : Λ} (hx₀ : x₀ ∈ X)
    {r : ℝ} :
    ∀ {u v : Λ} (q : G.Walk u v),
      (∀ z ∈ q.support, graphDist G x₀ z ≤ r) →
      ∀ (hu : u ∈ fattening G X r) (hv : v ∈ fattening G X r),
        (G.induce (fattening G X r : Set Λ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro u v q hsupp hu hv
  induction q with
  | nil => exact Reachable.refl _
  | @cons a b c hadj q' ih =>
    have hb_supp : b ∈ (Walk.cons hadj q').support := by simp
    have hb_mem : b ∈ fattening G X r :=
      (QuantumSpin.mem_fattening_iff G).mpr ⟨x₀, hx₀, hsupp b hb_supp⟩
    have hadj_ind : (G.induce (fattening G X r : Set Λ)).Adj ⟨a, hu⟩ ⟨b, hb_mem⟩ := hadj
    refine (Adj.reachable hadj_ind).trans (ih (fun z hz => hsupp z ?_) hb_mem hv)
    simp [hz]

/-- The `r`-fattening `X_r` (`r ≥ 0`) of an induced-connected nonempty subset `X` in a connected
graph `G` is again induced-connected. -/
theorem connected_fattening (hG : G.Connected) {X : Finset Λ}
    (hXconn : IsConnectedSubgraph G X) {r : ℝ} (hr : 0 ≤ r) :
    IsConnectedSubgraph G (fattening G X r) := by
  have hsub : X ⊆ fattening G X r := QuantumSpin.subset_fattening G hr
  obtain ⟨x_base⟩ := hXconn.nonempty
  refine { preconnected := ?_, nonempty := ⟨⟨x_base.1, hsub x_base.2⟩⟩ }
  have hreach_X : ∀ u : fattening G X r,
      ∃ x : X, (G.induce (fattening G X r : Set Λ)).Reachable ⟨x.1, hsub x.2⟩ u := by
    intro u
    obtain ⟨x₀, hx₀, hdist⟩ := (QuantumSpin.mem_fattening_iff G).mp u.2
    obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist x₀ u.1
    refine ⟨⟨x₀, hx₀⟩, reachable_fattening_of_walk G hx₀ p (fun z hz => ?_)
      (hsub hx₀) u.2⟩
    obtain ⟨p₁, _, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp hz
    have hlen_le : p₁.length ≤ p.length := by
      rw [hp_eq, Walk.length_append]
      omega
    have hd_z : graphDist G x₀ z ≤ graphDist G x₀ u.1 := by
      change (G.dist x₀ z : ℝ) ≤ (G.dist x₀ u.1 : ℝ)
      rw [← hp_len]
      exact_mod_cast (SimpleGraph.dist_le p₁).trans hlen_le
    exact hd_z.trans hdist
  intro u v
  obtain ⟨x, hxu⟩ := hreach_X u
  obtain ⟨y, hyv⟩ := hreach_X v
  have hxy_X : (G.induce (X : Set Λ)).Reachable x y := hXconn.preconnected x y
  let emb : (G.induce (X : Set Λ)) →g (G.induce (fattening G X r : Set Λ)) :=
    { toFun := fun z => ⟨z.1, hsub z.2⟩
      map_rel' := fun h => h }
  exact hxu.symm.trans ((hxy_X.map emb).trans hyv)

end SpatialGraphBalls

/-! ### 2. Local Observable Algebras and Contractive Conditional Expectations -/

section LocalAlgebras

variable {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]

/-- Local C*-algebra `A_X := L(H_X) ≅ Matrix (X → S) (X → S) ℂ` on a finite region `X ⊆ Λ`. -/
abbrev LocalAlg (S : Type*) (X : Finset Λ) : Type _ :=
  Matrix (X → S) (X → S) ℂ

/-- Canonical unital `⋆`-algebra embedding `A_X →⋆ₐ[ℂ] A_Y` for `X ⊆ Y`. -/
def localEmbed {X Y : Finset Λ} (h : X ⊆ Y) : LocalAlg S X →⋆ₐ[ℂ] LocalAlg S Y :=
  TauCeti.QuantumSpin.inclusion h

/-- Normalized partial-trace conditional expectation `Π_X : A_Y →ₗ[ℂ] A_Y` projecting onto
`A_X ⊆ A_Y` (`\cite[Lemma 4.1]{NSY2019}`, `\cite[Lemma A.6]{HW2024}`). -/
def condExp {X Y : Finset Λ} (h : X ⊆ Y) : LocalAlg S Y →ₗ[ℂ] LocalAlg S Y :=
  (localEmbed h).toLinearMap.comp (TauCeti.QuantumSpin.expectation h)

theorem condExp_apply {X Y : Finset Λ} (h : X ⊆ Y) (A : LocalAlg S Y) :
    condExp h A = TauCeti.QuantumSpin.inclusion h (TauCeti.QuantumSpin.expectation h A) :=
  rfl

/-- `Π_X` fixes observables already localized in `X` (`\cite[Lemma A.6(b)]{HW2024}`). -/
@[simp]
theorem condExp_localEmbed [Nonempty S] {X Y : Finset Λ} (h : X ⊆ Y) (a : LocalAlg S X) :
    condExp h (localEmbed h a) = localEmbed h a := by
  rw [condExp_apply, localEmbed, TauCeti.QuantumSpin.expectation_inclusion]

/-- `Π_X` preserves the full trace (`\cite[Lemma A.6(c)]{HW2024}`). -/
@[simp]
theorem trace_condExp [Nonempty S] {X Y : Finset Λ} (h : X ⊆ Y) (A : LocalAlg S Y) :
    (condExp h A).trace = A.trace := by
  set c : ℂ := (Fintype.card ({i : Y // (i : Λ) ∉ X} → S) : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : (TauCeti.QuantumSpin.expectation h
      (TauCeti.QuantumSpin.inclusion h (TauCeti.QuantumSpin.expectation h A))).trace =
      c⁻¹ * (TauCeti.QuantumSpin.inclusion h (TauCeti.QuantumSpin.expectation h A)).trace :=
    TauCeti.QuantumSpin.trace_expectation h _
  rw [TauCeti.QuantumSpin.expectation_inclusion] at h1
  have h2 : (TauCeti.QuantumSpin.expectation h A).trace = c⁻¹ * A.trace :=
    TauCeti.QuantumSpin.trace_expectation h A
  rw [condExp_apply]
  exact mul_left_cancel₀ (inv_ne_zero hc) (h1.symm.trans h2)

/-- `Π_X` preserves Hermiticity. -/
theorem isHermitian_condExp {X Y : Finset Λ} (h : X ⊆ Y) {A : LocalAlg S Y}
    (hA : A.IsHermitian) : (condExp h A).IsHermitian := by
  rw [condExp_apply, isHermitian_iff_isSelfAdjoint]
  have hexp : IsSelfAdjoint (TauCeti.QuantumSpin.expectation h A) := by
    rw [← isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
      ← TauCeti.QuantumSpin.expectation_conjTranspose, hA.eq]
  exact hexp.map _

/-- Reindexing a square matrix by an equivalence preserves the `L²`-operator norm. -/
private lemma l2_opNorm_submatrix_le {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (N : Matrix δ δ ℂ) (f : γ ≃ δ) :
    ‖N.submatrix f f‖ ≤ ‖N‖ := by
  let Nf : Matrix γ γ ℂ := N.submatrix f f
  change ‖Nf‖ ≤ ‖N‖
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg N)]
  intro v
  let w : EuclideanSpace ℂ δ := WithLp.toLp 2 fun j => v.ofLp (f.symm j)
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp f.symm fun i => ‖v.ofLp i‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hsq
  have hmul : ∀ i : γ, (Nf *ᵥ v.ofLp) i = (N *ᵥ w.ofLp) (f i) := by
    intro i
    simp only [Nf, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, w]
    have hcomp : (∑ i' : γ, N (f i) (f i') * v.ofLp (f.symm (f i'))) =
        ∑ j : δ, N (f i) j * v.ofLp (f.symm j) :=
      Equiv.sum_comp f fun j => N (f i) j * v.ofLp (f.symm j)
    simpa only [Equiv.symm_apply_apply] using hcomp
  have hlhs_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Nf v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) N w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hre : (∑ i : γ, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Nf v).ofLp i‖ ^ 2) =
        ∑ i : γ, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) N w).ofLp (f i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(Nf *ᵥ v.ofLp) i‖ ^ 2 = ‖(N *ᵥ w.ofLp) (f i)‖ ^ 2
      rw [hmul]
    rw [hre]
    exact (Equiv.sum_comp f fun j => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) N w).ofLp j‖ ^ 2).le
  have hNw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) N w‖ ≤ ‖N‖ * ‖w‖ := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) N) w
  have hlhs_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Nf v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) N w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlhs_sq
  exact hlhs_le.trans (hNw.trans_eq (by rw [hw_norm]))

/-- `Π_X` is a contraction in the C*-operator norm: `‖Π_X A‖ ≤ ‖A‖`
(`\cite[Lemma A.6(a)]{HW2024}`).
Proved via Cauchy–Schwarz on `EuclideanSpace` over the complement configurations `Y \ X`. -/
theorem norm_condExp_le [Nonempty S] {X Y : Finset Λ} (h : X ⊆ Y) (A : LocalAlg S Y) :
    ‖condExp h A‖ ≤ ‖A‖ := by
  let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
  let K := {i : Y // (i : Λ) ∉ X}
  let B : Matrix ((X → S) × (K → S)) ((X → S) × (K → S)) ℂ := A.submatrix e.symm e.symm
  let N : ℕ := Fintype.card (K → S)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcond_sub : (condExp h A).submatrix e.symm e.symm =
      ((N : ℂ)⁻¹) • (Matrix.partialTraceRight B ⊗ₖ (1 : Matrix (K → S) (K → S) ℂ)) := by
    ext ⟨σ₁, ζ₁⟩ ⟨σ₂, ζ₂⟩
    simp only [condExp_apply, TauCeti.QuantumSpin.inclusion_apply,
      TauCeti.QuantumSpin.expectation_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.partialTraceRight_apply, B, e,
      TauCeti.QuantumSpin.partialTrace_apply, smul_eq_mul, N]
    have hagree : ζ₁ = ζ₂ ↔
        ∀ i : Y, (i : Λ) ∉ X →
          (TauCeti.QuantumSpin.configurationEquiv (S := S) h).symm (σ₁, ζ₁) i =
          (TauCeti.QuantumSpin.configurationEquiv (S := S) h).symm (σ₂, ζ₂) i := by
      refine ⟨fun hζ i hi => by
        rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ hi,
          TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ hi, hζ],
        fun hall => funext fun k => ?_⟩
      have hk := hall k.1 k.2
      rwa [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ k.2,
        TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ k.2] at hk
    by_cases hζ : ζ₁ = ζ₂
    · subst hζ
      have hall := hagree.mp rfl
      have hr₁ : Finset.restrict₂ (π := fun _ => S) h
          ((TauCeti.QuantumSpin.configurationEquiv (S := S) h).symm (σ₁, ζ₁)) = σ₁ := by
        ext i
        exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h (σ₁, ζ₁)
          (i := ⟨i.1, h i.2⟩) i.2
      have hr₂ : Finset.restrict₂ (π := fun _ => S) h
          ((TauCeti.QuantumSpin.configurationEquiv (S := S) h).symm (σ₂, ζ₁)) = σ₂ := by
        ext i
        exact TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h (σ₂, ζ₁)
          (i := ⟨i.1, h i.2⟩) i.2
      simp only [↓reduceIte, hr₁, hr₂, mul_one]
      exact ite_eq_left hall
    · have nhall : ¬∀ i : Y, (i : Λ) ∉ X →
          (TauCeti.QuantumSpin.configurationEquiv (S := S) h).symm (σ₁, ζ₁) i =
          (TauCeti.QuantumSpin.configurationEquiv (S := S) h).symm (σ₂, ζ₂) i :=
        fun hall => hζ (hagree.mpr hall)
      simp only [nhall, hζ, ↓reduceIte, mul_zero]
  have hB_le : ‖B‖ ≤ ‖A‖ := l2_opNorm_submatrix_le A e.symm
  have hcond_le : ‖condExp h A‖ ≤ ‖(condExp h A).submatrix e.symm e.symm‖ := by
    have hsymm : ((condExp h A).submatrix e.symm e.symm).submatrix e e = condExp h A := by
      ext i j
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    conv_lhs => rw [← hsymm]
    exact l2_opNorm_submatrix_le ((condExp h A).submatrix e.symm e.symm) e
  let M : Matrix ((X → S) × (K → S)) ((X → S) × (K → S)) ℂ :=
    ((N : ℂ)⁻¹) • (Matrix.partialTraceRight B ⊗ₖ (1 : Matrix (K → S) (K → S) ℂ))
  suffices hM_le : ‖M‖ ≤ ‖B‖ from
    hcond_le.trans ((le_of_eq (congrArg norm hcond_sub)).trans (hM_le.trans hB_le))
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg B)]
  intro v
  have hsq_lhs : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 =
      ∑ p : (X → S) × (K → S), ‖(M *ᵥ v.ofLp) p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hsq_rhs : (‖B‖ * ‖v‖) ^ 2 = ‖B‖ ^ 2 * ∑ p : (X → S) × (K → S), ‖v.ofLp p‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
  suffices hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 by
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg B) (norm_nonneg v))).mp hsq
  rw [hsq_lhs, hsq_rhs, Fintype.sum_prod_type]
  have hentry : ∀ (σ : X → S) (ζ : K → S),
      ‖(M *ᵥ v.ofLp) (σ, ζ)‖ ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ η : K → S,
          ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 := by
    intro σ ζ
    have hval : (M *ᵥ v.ofLp) (σ, ζ) =
        (N : ℂ)⁻¹ * ∑ η : K → S, ∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      simp only [M, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
        Matrix.partialTraceRight_apply, smul_eq_mul]
      have hterm : ∀ σ' : X → S,
          (∑ ζ' : K → S, (N : ℂ)⁻¹ * ((∑ k : K → S, B (σ, k) (σ', k)) *
            (if ζ = ζ' then 1 else 0)) * v.ofLp (σ', ζ')) =
          ∑ η : K → S, (N : ℂ)⁻¹ * (B (σ, η) (σ', η) * v.ofLp (σ', ζ)) := by
        intro σ'
        rw [Finset.sum_eq_single ζ]
        · simp only [↓reduceIte, mul_one, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ => by ring
        · intro ζ' _ hζ'
          simp [Ne.symm hζ']
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [hval, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have hcs : (∑ η : K → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖) ^ 2 ≤
        (N : ℝ) * ∑ η : K → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (K → S))
        (fun _ => (1 : ℝ))
        (fun η : K → S => ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖)
      simpa [N] using h1
    have hnorm_sum : ‖∑ η : K → S, ∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 ≤
        (N : ℝ) * ∑ η : K → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 := by
      calc ‖∑ η : K → S, ∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2
          ≤ (∑ η : K → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (N : ℝ) * ∑ η : K → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 := hcs
    calc ((N : ℝ)⁻¹) ^ 2 * ‖∑ η : K → S, ∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2
        ≤ ((N : ℝ)⁻¹) ^ 2 *
            ((N : ℝ) * ∑ η : K → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sum (sq_nonneg _)
      _ = (N : ℝ)⁻¹ * ∑ η : K → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 := by
          field_simp [hN_pos.ne']
  have hslice : ∀ (η ζ : K → S),
      (∑ σ : X → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2) ≤
        ‖B‖ ^ 2 * ∑ σ' : X → S, ‖v.ofLp (σ', ζ)‖ ^ 2 := by
    intro η ζ
    let w : EuclideanSpace ℂ ((X → S) × (K → S)) :=
      WithLp.toLp 2 fun p => if p.2 = η then v.ofLp (p.1, ζ) else 0
    have hw_apply : ∀ p : (X → S) × (K → S),
        (B *ᵥ w.ofLp) p = ∑ σ' : X → S, B p (σ', η) * v.ofLp (σ', ζ) := by
      intro p
      simp only [Matrix.mulVec, dotProduct, w, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      rw [Finset.sum_eq_single η]
      · simp
      · intro η' _ hη'
        simp [hη']
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hw_norm_sq : ‖w‖ ^ 2 = ∑ σ' : X → S, ‖v.ofLp (σ', ζ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      rw [Finset.sum_eq_single η]
      · simp [w]
      · intro η' _ hη'
        simp [w, hη']
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hBw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B w‖ ≤ ‖B‖ * ‖w‖ := by
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) B) w
    have hBw_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B w‖ ^ 2 ≤ (‖B‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hBw 2
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow, hw_norm_sq] at hBw_sq
    calc ∑ σ : X → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2
        = ∑ σ : X → S, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B w).ofLp (σ, η)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          change ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 =
            ‖(B *ᵥ w.ofLp) (σ, η)‖ ^ 2
          rw [hw_apply]
      _ ≤ ∑ σ : X → S, ∑ η' : K → S,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B w).ofLp (σ, η')‖ ^ 2 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          exact Finset.single_le_sum
            (f := fun η' : K → S => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B w).ofLp (σ, η')‖ ^ 2)
            (fun η' _ => sq_nonneg _) (Finset.mem_univ η)
      _ ≤ ‖B‖ ^ 2 * ∑ σ' : X → S, ‖v.ofLp (σ', ζ)‖ ^ 2 := hBw_sq
  calc ∑ σ : X → S, ∑ ζ : K → S, ‖(M *ᵥ v.ofLp) (σ, ζ)‖ ^ 2
      ≤ ∑ _σ : X → S, ∑ ζ : K → S,
          ((N : ℝ)⁻¹ * ∑ η : K → S, ‖∑ σ' : X → S, B (_σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun ζ _ => hentry σ ζ
    _ = ∑ ζ : K → S, (N : ℝ)⁻¹ * ∑ η : K → S,
          ∑ σ : X → S, ‖∑ σ' : X → S, B (σ, η) (σ', η) * v.ofLp (σ', ζ)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ∑ ζ : K → S, (N : ℝ)⁻¹ * ∑ _η : K → S,
          (‖B‖ ^ 2 * ∑ σ' : X → S, ‖v.ofLp (σ', ζ)‖ ^ 2) := by
        refine Finset.sum_le_sum fun ζ _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ => hslice η ζ)
            (inv_nonneg.mpr hN_pos.le)
    _ = ‖B‖ ^ 2 * ∑ σ' : X → S, ∑ ζ : K → S, ‖v.ofLp (σ', ζ)‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
        have h1 : ∀ ζ : K → S,
            (Fintype.card (K → S) : ℝ)⁻¹ * ((Fintype.card (K → S) : ℝ) *
              (‖B‖ ^ 2 * ∑ σ' : X → S, ‖v.ofLp (σ', ζ)‖ ^ 2)) =
            ‖B‖ ^ 2 * ∑ σ' : X → S, ‖v.ofLp (σ', ζ)‖ ^ 2 := by
          intro ζ
          have hc : (Fintype.card (K → S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hc]
        simp_rw [h1, ← Finset.mul_sum]
        exact congrArg (‖B‖ ^ 2 * ·)
          (Finset.sum_comm (f := fun (ζ : K → S) (σ' : X → S) => ‖v.ofLp (σ', ζ)‖ ^ 2))
    _ = ‖B‖ ^ 2 * ∑ p : (X → S) × (K → S), ‖v.ofLp p‖ ^ 2 := by
        rw [Fintype.sum_prod_type]

end LocalAlgebras

/-! ### 3. Stretched Exponentials, SLT Interaction Norm, and Gibbs States -/

section StretchedExp

/-- Stretched exponential localization weight `\chi_{b,p}(x) = \exp(-b x^p)`
(`\eqref{eq:stretched-exponential}`). -/
abbrev stretchedExp (b p x : ℝ) : ℝ :=
  QuantumSpin.stretchedExp b p x

/-- Submultiplicativity `\chi_{b,p}(x + y) \ge \chi_{b,p}(x) \chi_{b,p}(y)` for `p \in (0, 1]`,
since `(x + y)^p \le x^p + y^p` for `x, y \ge 0`. -/
theorem stretchedExp_mul_le_stretchedExp_add {b p x y : ℝ} (hb : 0 ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stretchedExp b p x * stretchedExp b p y ≤ stretchedExp b p (x + y) := by
  change QuantumSpin.stretchedExp b p x * QuantumSpin.stretchedExp b p y ≤
    QuantumSpin.stretchedExp b p (x + y)
  rw [QuantumSpin.stretchedExp_def, QuantumSpin.stretchedExp_def, QuantumSpin.stretchedExp_def,
    ← Real.exp_add, Real.exp_le_exp]
  have hsub : (x + y) ^ p ≤ x ^ p + y ^ p := Real.rpow_add_le_add_rpow hx hy hp0 hp1
  nlinarith

end StretchedExp

section InteractionsAndGibbs

/-- SLT interaction norm `\|\Phi\|_{b,p}` (`\eqref{eq:interaction-norm}`). -/
abbrev sltNorm {Λ S : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype S] [DecidableEq S]
    (G : SimpleGraph Λ) (b p : ℝ) (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) : ℝ :=
  QuantumSpin.sltInteractionNorm G b p Φ

/-- Gibbs density matrix `\rho_\beta[K] := \exp(-\beta K) / \mathrm{tr}(\exp(-\beta K))`
(`\eqref{eq:Gibbsstategeneral}`). -/
abbrev gibbsDensityMatrix {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} (K : LocalAlg S Y) (β : ℝ) : LocalAlg S Y :=
  Matrix.gibbsDensity K β⁻¹

/-- Normalized ground-state projection `\rho_\infty^{\HSpace}(K)` onto the minimum-eigenvalue
eigenspace of a Hermitian operator `K` on `Y`. -/
abbrev groundStateProj {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S] [Nonempty S]
    {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian) : LocalAlg S Y :=
  QuantumSpin.groundStateProj hK

end InteractionsAndGibbs

/-! ### 4. Core Spectral and Locality Assumptions: (UGGS), (CONV), (LI), (CLEDOS) -/

section CoreAssumptions

variable {Λ S : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype S] [DecidableEq S] [Nonempty S]

/-- **Assumption (UGGS)** (`\label{ass:gapGS}`, global version): `H` on `Λ` has a unique gapped
ground state with spectral gap at least `g > 0`. In sorted decreasing enumeration `eigenvalues₀`
of size `N = card (Λ → S) ≥ 2`, the lowest eigenvalue `λ_{N-1}` is separated from `λ_{N-2}` by
`λ_{N-2} - λ_{N-1} ≥ g`. -/
abbrev HasUniqueGappedGroundState (H : LocalAlg S (Finset.univ : Finset Λ)) (hH : H.IsHermitian)
    (g : ℝ) : Prop :=
  QuantumSpin.HasUniqueGappedGroundState H hH g

/-- **Assumption (UGGS)** (`\label{ass:gapGS}`, uniform subregion version): every connected
`Λ' ⊆ Λ` containing a ball `B_{R_0}(x) ⊆ Λ'` has a unique gapped ground state with gap `≥ g`. -/
def HasUniformGappedGroundState (G : SimpleGraph Λ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) (g R₀ : ℝ) : Prop :=
  ∀ (Λ' : Finset Λ), IsConnectedSubgraph G Λ' →
    (∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ') →
    2 ≤ Fintype.card (↥Λ' → S) ∧
    ∀ (hN : 2 ≤ Fintype.card (↥Λ' → S)),
      g ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
            ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩ -
          (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
            ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩

/-- **Assumption (CONV)**: convergence of Gibbs states to the ground state as
`β → ∞`, uniformly in system size, w.r.t. nonnegative monotone increasing `fCONV`, monotone
decreasing `zeCONV` (`zeCONV(β) → 0`), and threshold `β₀`. -/
def HasConvergingGibbsState (G : SimpleGraph Λ) (H : LocalAlg S (Finset.univ : Finset Λ))
    (hH : H.IsHermitian) (fCONV zeCONV : ℝ → ℝ) (β₀ : ℝ) : Prop :=
  (∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ fCONV s) ∧
  MonotoneOn fCONV (Set.Ici 0) ∧
  AntitoneOn zeCONV (Set.Ici 0) ∧
  Filter.Tendsto zeCONV Filter.atTop (nhds 0) ∧
  0 ≤ β₀ ∧
  ∀ (X : Finset Λ) (hXsub : X ⊆ Finset.univ), IsConnectedSubgraph G X →
    ∀ (A : LocalAlg S X) (β : ℝ), β₀ < β →
      ‖(gibbsDensityMatrix H β * localEmbed hXsub A).trace -
        (groundStateProj hH * localEmbed hXsub A).trace‖ ≤
        ‖A‖ * fCONV (X.card : ℝ) * zeCONV β

/-- **Assumption (LI)** (`\label{ass:LI}`, single inverse temperature `β`): local
indistinguishability on `Λ` with minimal system size `R₀` and functions `fLI`, `zeLI`. -/
def HasLocalIndistinguishability (G : SimpleGraph Λ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) (β R₀ : ℝ) (fLI zeLI : ℝ → ℝ) : Prop :=
  ∀ (Λ' : Finset Λ) (hΛ' : Λ' ⊆ Finset.univ), IsConnectedSubgraph G Λ' →
    (∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ') →
    ∀ (X : Finset Λ) (hXΛ' : X ⊆ Λ'), IsConnectedSubgraph G X →
      ∀ (A : LocalAlg S X),
        ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
            localEmbed (hXΛ'.trans hΛ') A).trace -
          (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace‖ ≤
          ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ'))

/-- **Assumption (LI) uniformly in small temperatures**:
`HasLocalIndistinguishability` holds for all `β > β₀` with the same nonnegative monotone `fLI`
and antitone `zeLI` (`zeLI(r) → 0`). -/
def HasUniformLocalIndistinguishability (G : SimpleGraph Λ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) (R₀ β₀ : ℝ) (fLI zeLI : ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ fLI s) ∧
  MonotoneOn fLI (Set.Ici 0) ∧
  AntitoneOn zeLI (Set.Ici 0) ∧
  Filter.Tendsto zeLI Filter.atTop (nhds 0) ∧
  0 ≤ β₀ ∧
  ∀ β : ℝ, β₀ < β → HasLocalIndistinguishability G Φ β R₀ fLI zeLI

/-- **Assumption (CLEDOS)**: controlled low-energy density of states with
minimal system size `R₀`, energy bin width `δ > 0`, and polynomial exponent `m ∈ ℕ` (`1 ≤ m`). -/
def HasControlledLowEnergyDOS (G : SimpleGraph Λ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) (R₀ δ : ℝ) (m : ℕ) : Prop :=
  0 < δ ∧ 1 ≤ m ∧
  ∀ (Λ' : Finset Λ), IsConnectedSubgraph G Λ' →
    (∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ') →
    (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
      ⟨Fintype.card (↥Λ' → S) - 1,
        Nat.sub_lt (@Fintype.card_pos (↥Λ' → S) inferInstance inferInstance) Nat.one_pos⟩ = 0 ∧
    ∀ k : ℕ,
      (((Finset.univ.filter fun j : Fin (Fintype.card (Λ' → S)) =>
        (k : ℝ) * δ ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ j ∧
        (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ j <
          ((k + 1 : ℕ) : ℝ) * δ).card : ℝ)) ≤
        1 + ((k : ℝ) ^ m) * ((Λ'.card : ℝ) ^ (m * k))

end CoreAssumptions

end Papers.arxiv_2610_25249
