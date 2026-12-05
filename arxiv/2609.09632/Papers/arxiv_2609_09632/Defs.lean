module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.MvPolynomial.VNumber
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# Core Definitions for Stabilization Index of V-Number of Edge Ideal Powers

This module defines the algebraic and combinatorial invariants from Hien–Vu
(`arXiv:2609.09632`, `stablizationVNumber.tex`):

- `localVNumber`, `vNumber`, `vStabIndex`: local $v$-number $v_P(I)$ (`MvPolynomial.localVNumber`),
  global $v$-number $v(I)$ (`MvPolynomial.vNumber`), and $v$-stabilization index $\mathrm{vstab}(I)$
  on `MvPolynomial V R`.
- `openNbhd`, `closedNbhd`, `IsStronglyNonBipartite`, `componentCount`: graph neighborhoods,
  strong non-bipartiteness, and component count.
- `parallelization`, `parallelizationProj`, `muStarConnected`, `muStar`: vertex parallelization
  $G_{\mathbf{a}}$ and the factor-critical cost invariant $\mu^*(G)$.
- `kappaInvariant`, `IsAdmissiblePair`, `lambdaInvariant`: the minimal-prime invariant
  $\kappa(G)$, admissible pairs $(U, V)$, and $\lambda(U, V) = \mu^*(G[U]) + c(G[U]) + |V|$.

## Main declarations

- `Papers.arxiv_2609_09632.localVNumber`, `Papers.arxiv_2609_09632.vNumber`,
  `Papers.arxiv_2609_09632.vStabIndex`
- `Papers.arxiv_2609_09632.openNbhd`, `Papers.arxiv_2609_09632.closedNbhd`,
  `Papers.arxiv_2609_09632.IsStronglyNonBipartite`,
  `Papers.arxiv_2609_09632.componentCount`
- `Papers.arxiv_2609_09632.parallelization`, `Papers.arxiv_2609_09632.muStarConnected`,
  `Papers.arxiv_2609_09632.muStar`
- `Papers.arxiv_2609_09632.kappaInvariant`, `Papers.arxiv_2609_09632.IsAdmissiblePair`,
  `Papers.arxiv_2609_09632.lambdaInvariant`

## Source correspondence

- `stablizationVNumber.tex` (Section 1, lines 280–326;
  Section 2, lines 352–388, 440–444; Section 3, lines 490–502).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial SimpleGraph

/-! ### Local v-number, v-number, and v-stabilization index -/

section VNumberDefs

variable {V R : Type*} [CommSemiring R]

/-- Local `v`-number `v_P(I)` of an ideal `I` in `MvPolynomial V R` at an ideal `P`, recalling
`MvPolynomial.localVNumber` (`PaperLib.RingTheory.MvPolynomial.VNumber`). -/
noncomputable abbrev localVNumber (I P : Ideal (MvPolynomial V R)) : ℕ :=
  MvPolynomial.localVNumber I P

lemma localVNumber_def (I P : Ideal (MvPolynomial V R)) :
    localVNumber I P = sInf (MvPolynomial.vNumberSet I P) := (rfl)

/-- `v`-number `v(I)` of an ideal `I` in `MvPolynomial V R`, recalling `MvPolynomial.vNumber`
(`PaperLib.RingTheory.MvPolynomial.VNumber`). -/
noncomputable abbrev vNumber (I : Ideal (MvPolynomial V R)) : ℕ :=
  MvPolynomial.vNumber I

lemma vNumber_def (I : Ideal (MvPolynomial V R)) :
    vNumber I = sInf {d : ℕ | ∃ P ∈ I.associatedPrimes,
      ∃ f : MvPolynomial V R, f.IsHomogeneous d ∧ I.colon {f} = P} := (rfl)

/-- The `v`-stabilization index `vstab(I)` of an ideal `I` in `MvPolynomial V R`, defined as the
smallest `t₀ ≥ 1` such that `t ↦ v(I ^ t)` is linear (`a * t + b`) for all `t ≥ t₀`. -/
noncomputable def vStabIndex (I : Ideal (MvPolynomial V R)) : ℕ :=
  sInf {t₀ : ℕ | 1 ≤ t₀ ∧ ∃ a b : ℤ, ∀ t : ℕ, t₀ ≤ t → (vNumber (I ^ t) : ℤ) = a * t + b}

lemma vStabIndex_def (I : Ideal (MvPolynomial V R)) :
    vStabIndex I =
      sInf {t₀ : ℕ | 1 ≤ t₀ ∧ ∃ a b : ℤ,
        ∀ t : ℕ, t₀ ≤ t → (vNumber (I ^ t) : ℤ) = a * t + b} := (rfl)

private lemma isHomogeneous_monomial_one_totalDegree [Nontrivial R] (a : V →₀ ℕ) :
    (monomial a (1 : R)).IsHomogeneous (monomial a (1 : R)).totalDegree := by
  rw [totalDegree_monomial _ (one_ne_zero : (1 : R) ≠ 0)]
  exact isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum])

/-- Upper bound on `localVNumber I P` from a homogeneous witness `f` with `I.colon {f} = P`. -/
theorem localVNumber_le_of_isHomogeneous {I P : Ideal (MvPolynomial V R)} {f : MvPolynomial V R}
    {d : ℕ} (hf_hom : f.IsHomogeneous d) (hf : I.colon {f} = P) : localVNumber I P ≤ d :=
  MvPolynomial.localVNumber_le_of_isHomogeneous_colon_eq hf_hom hf

/-- Upper bound on `localVNumber I P` from a monic monomial witness `monomial a 1` with
`I.colon {monomial a 1} = P`. -/
theorem localVNumber_le_totalDegree_of_monomial [Nontrivial R] {I P : Ideal (MvPolynomial V R)}
    {a : V →₀ ℕ} (hf : I.colon {monomial a (1 : R)} = P) :
    localVNumber I P ≤ (monomial a (1 : R)).totalDegree :=
  localVNumber_le_of_isHomogeneous (isHomogeneous_monomial_one_totalDegree a) hf

/-- Upper bound on `vNumber I` from an associated prime `P` and a homogeneous witness `f`. -/
theorem vNumber_le_of_isHomogeneous {I P : Ideal (MvPolynomial V R)} (hP : P ∈ I.associatedPrimes)
    {f : MvPolynomial V R} {d : ℕ} (hf_hom : f.IsHomogeneous d) (hf : I.colon {f} = P) :
    vNumber I ≤ d :=
  MvPolynomial.vNumber_le_of_isHomogeneous_colon_eq hP hf_hom hf

/-- Upper bound on `vNumber I` from an associated prime `P` and a monic monomial witness
`monomial a 1`. -/
theorem vNumber_le_totalDegree_of_monomial [Nontrivial R] {I P : Ideal (MvPolynomial V R)}
    (hP : P ∈ I.associatedPrimes) {a : V →₀ ℕ} (hf : I.colon {monomial a (1 : R)} = P) :
    vNumber I ≤ (monomial a (1 : R)).totalDegree :=
  vNumber_le_of_isHomogeneous hP (isHomogeneous_monomial_one_totalDegree a) hf

/-- Upper bound `vStabIndex I ≤ t₀` when `t₀ ≥ 1` and `vNumber (I ^ t)` is linear for `t ≥ t₀`.
-/
theorem vStabIndex_le_of_linear {I : Ideal (MvPolynomial V R)} {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    {a b : ℤ} (hlin : ∀ t : ℕ, t₀ ≤ t → (vNumber (I ^ t) : ℤ) = a * t + b) :
    vStabIndex I ≤ t₀ :=
  Nat.sInf_le ⟨ht₀, a, b, hlin⟩

/-- Witness characterization of `vStabIndex I` when stabilization occurs at some `t₀ ≥ 1`. -/
theorem vStabIndex_spec {I : Ideal (MvPolynomial V R)}
    (hex : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∃ a b : ℤ, ∀ t : ℕ, t₀ ≤ t → (vNumber (I ^ t) : ℤ) = a * t + b) :
    1 ≤ vStabIndex I ∧
      ∃ a b : ℤ, ∀ t : ℕ, vStabIndex I ≤ t → (vNumber (I ^ t) : ℤ) = a * t + b :=
  Nat.sInf_mem (s := {t₀ : ℕ | 1 ≤ t₀ ∧ ∃ a b : ℤ,
    ∀ t : ℕ, t₀ ≤ t → (vNumber (I ^ t) : ℤ) = a * t + b}) hex

end VNumberDefs

/-! ### Graph neighborhoods, strong non-bipartiteness, and parallelization -/

section GraphDefs

variable {V : Type*}

/-- Open neighborhood `N_G(U)` of a vertex subset `U` in `G`. -/
def openNbhd (G : SimpleGraph V) (U : Set V) : Set V :=
  {w : V | ∃ u ∈ U, G.Adj u w}

lemma openNbhd_def (G : SimpleGraph V) (U : Set V) :
    openNbhd G U = {w : V | ∃ u ∈ U, G.Adj u w} := (rfl)

@[simp]
lemma mem_openNbhd_iff {G : SimpleGraph V} {U : Set V} {w : V} :
    w ∈ openNbhd G U ↔ ∃ u ∈ U, G.Adj u w := (Iff.rfl)

@[simp]
lemma openNbhd_empty (G : SimpleGraph V) : openNbhd G ∅ = ∅ := by
  ext w; simp

lemma openNbhd_mono {G : SimpleGraph V} {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    openNbhd G U₁ ⊆ openNbhd G U₂ :=
  fun _ ⟨u, hu, hadj⟩ ↦ ⟨u, h hu, hadj⟩

@[simp]
lemma openNbhd_union (G : SimpleGraph V) (U₁ U₂ : Set V) :
    openNbhd G (U₁ ∪ U₂) = openNbhd G U₁ ∪ openNbhd G U₂ := by
  ext w; simp [or_and_right, exists_or]

/-- Closed neighborhood `N_G[U] = U ∪ N_G(U)` of a vertex subset `U` in `G`. -/
def closedNbhd (G : SimpleGraph V) (U : Set V) : Set V :=
  U ∪ openNbhd G U

lemma closedNbhd_def (G : SimpleGraph V) (U : Set V) :
    closedNbhd G U = U ∪ openNbhd G U := (rfl)

@[simp]
lemma mem_closedNbhd_iff {G : SimpleGraph V} {U : Set V} {w : V} :
    w ∈ closedNbhd G U ↔ w ∈ U ∨ ∃ u ∈ U, G.Adj u w := (Iff.rfl)

@[simp]
lemma closedNbhd_empty (G : SimpleGraph V) : closedNbhd G ∅ = ∅ := by
  simp [closedNbhd]

lemma subset_closedNbhd (G : SimpleGraph V) (U : Set V) : U ⊆ closedNbhd G U :=
  Set.subset_union_left

lemma openNbhd_subset_closedNbhd (G : SimpleGraph V) (U : Set V) :
    openNbhd G U ⊆ closedNbhd G U :=
  Set.subset_union_right

lemma closedNbhd_mono {G : SimpleGraph V} {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    closedNbhd G U₁ ⊆ closedNbhd G U₂ :=
  Set.union_subset_union h (openNbhd_mono h)

@[simp]
lemma closedNbhd_union (G : SimpleGraph V) (U₁ U₂ : Set V) :
    closedNbhd G (U₁ ∪ U₂) = closedNbhd G U₁ ∪ closedNbhd G U₂ := by
  simp only [closedNbhd_def, openNbhd_union, Set.union_union_union_comm]

/-- A simple graph `G` is strongly non-bipartite if every connected component of `G` is
non-bipartite. -/
def IsStronglyNonBipartite (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, ¬ C.toSimpleGraph.IsBipartite

lemma isStronglyNonBipartite_def (G : SimpleGraph V) :
    IsStronglyNonBipartite G =
      (∀ C : G.ConnectedComponent, ¬ C.toSimpleGraph.IsBipartite) := (rfl)

@[simp]
lemma isStronglyNonBipartite_iff {G : SimpleGraph V} :
    IsStronglyNonBipartite G ↔ ∀ C : G.ConnectedComponent, ¬ C.toSimpleGraph.IsBipartite :=
  (Iff.rfl)

/-- Number of connected components `c(G)` of a simple graph `G`. -/
noncomputable def componentCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

lemma componentCount_def (G : SimpleGraph V) :
    componentCount G = Nat.card G.ConnectedComponent := (rfl)

@[simp]
lemma componentCount_empty (G : SimpleGraph V) :
    componentCount (G.induce (∅ : Set V)) = 0 := by
  rw [componentCount_def]
  have : IsEmpty (G.induce (∅ : Set V)).ConnectedComponent := inferInstance
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- Parallelization (vertex replication) `G_a` of a simple graph `G` with respect to weight
vector `a : V → ℕ`: each vertex `v` is replicated into `a v` copies, and two copies `(u, i)` and
`(v, j)` are adjacent iff `G.Adj u v`. -/
def parallelization (G : SimpleGraph V) (a : V → ℕ) : SimpleGraph (Σ v : V, Fin (a v)) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.1 h⟩

lemma parallelization_def (G : SimpleGraph V) (a : V → ℕ) :
    parallelization G a = { Adj := fun x y ↦ G.Adj x.1 y.1, symm := ⟨fun _ _ h ↦ h.symm⟩ } :=
  (rfl)

@[simp]
lemma parallelization_adj {G : SimpleGraph V} {a : V → ℕ} {x y : Σ v : V, Fin (a v)} :
    (parallelization G a).Adj x y ↔ G.Adj x.1 y.1 := (Iff.rfl)

/-- Natural projection `π : V(G_a) → V(G)` as a graph homomorphism `G_a →g G`. -/
def parallelizationProj (G : SimpleGraph V) (a : V → ℕ) : parallelization G a →g G where
  toFun := Sigma.fst
  map_rel' h := h

@[simp]
lemma parallelizationProj_apply {G : SimpleGraph V} {a : V → ℕ} (x : Σ v : V, Fin (a v)) :
    parallelizationProj G a x = x.1 := (rfl)

/-- The factor-critical parallelization invariant `μ^*(G)` for a connected non-bipartite graph
`G` on a finite vertex type `V`, defined as the minimum of `(∑ v, a v - 1) / 2` over positive
integer vectors `a : V → ℕ` such that `G_a` is factor-critical. -/
noncomputable def muStarConnected [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ a : V → ℕ, (∀ v, 0 < a v) ∧ (parallelization G a).IsFactorCritical ∧
    2 * k + 1 = ∑ v : V, a v}

lemma muStarConnected_def [Fintype V] (G : SimpleGraph V) :
    muStarConnected G = sInf {k : ℕ | ∃ a : V → ℕ, (∀ v, 0 < a v) ∧
      (parallelization G a).IsFactorCritical ∧ 2 * k + 1 = ∑ v : V, a v} := (rfl)

/-- Upper bound on `muStarConnected G` from a factor-critical positive parallelization `a`. -/
theorem muStarConnected_le [Fintype V] {G : SimpleGraph V} {a : V → ℕ} (ha : ∀ v, 0 < a v)
    (hfc : (parallelization G a).IsFactorCritical) {k : ℕ} (hk : 2 * k + 1 = ∑ v : V, a v) :
    muStarConnected G ≤ k :=
  Nat.sInf_le ⟨a, ha, hfc, hk⟩

/-- The invariant `μ^*(G)` for a (strongly non-bipartite) graph `G` on a finite vertex type `V`,
defined as the sum of `μ^*` over its connected components (hence `0` on an empty graph). -/
noncomputable def muStar [Finite V] (G : SimpleGraph V) : ℕ :=
  ∑ᶠ C : G.ConnectedComponent,
    have : Fintype C := Fintype.ofFinite C
    muStarConnected C.toSimpleGraph

lemma muStar_def [Finite V] (G : SimpleGraph V) :
    muStar G = ∑ᶠ C : G.ConnectedComponent,
      have : Fintype C := Fintype.ofFinite C
      muStarConnected C.toSimpleGraph := (rfl)

@[simp]
lemma muStar_empty (G : SimpleGraph V) :
    muStar (G.induce (∅ : Set V)) = 0 := by
  rw [muStar_def, finsum_of_isEmpty]

/-- The invariant `κ(G)` of a simple graph `G`: the minimum cardinality of an independent set `X`
such that `G^2[X]` is connected and `N_G(X)` is a vertex cover of `G`. -/
noncomputable def kappaInvariant (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ X : Set V, X.Finite ∧ G.IsIndepSet X ∧
    ((G.graphPower 2).induce X).Connected ∧ G.IsVertexCover (openNbhd G X) ∧ X.ncard = n}

lemma kappaInvariant_def (G : SimpleGraph V) :
    kappaInvariant G = sInf {n : ℕ | ∃ X : Set V, X.Finite ∧ G.IsIndepSet X ∧
      ((G.graphPower 2).induce X).Connected ∧ G.IsVertexCover (openNbhd G X) ∧ X.ncard = n} :=
  (rfl)

/-- Upper bound on `kappaInvariant G` from a valid independent set `X`. -/
theorem kappaInvariant_le {G : SimpleGraph V} {X : Set V} (hfin : X.Finite)
    (hind : G.IsIndepSet X) (hconn : ((G.graphPower 2).induce X).Connected)
    (hcov : G.IsVertexCover (openNbhd G X)) :
    kappaInvariant G ≤ X.ncard :=
  Nat.sInf_le ⟨X, hfin, hind, hconn, hcov, rfl⟩

/-- A pair `(U, Vset)` of vertex subsets of `G` is admissible (Definition 1) if:
1. `U = ∅` or `G[U]` is strongly non-bipartite;
2. `Vset` is an independent set of `G`;
3. `N_G(U) ∩ Vset = ∅`;
4. `G^2[U ∪ Vset]` is connected;
5. `N_G[U] ∪ N_G(Vset)` is a vertex cover of `G`. -/
def IsAdmissiblePair (G : SimpleGraph V) (U Vset : Set V) : Prop :=
  (U = ∅ ∨ IsStronglyNonBipartite (G.induce U)) ∧
  G.IsIndepSet Vset ∧
  Disjoint (openNbhd G U) Vset ∧
  ((G.graphPower 2).induce (U ∪ Vset : Set V)).Connected ∧
  G.IsVertexCover (closedNbhd G U ∪ openNbhd G Vset)

lemma isAdmissiblePair_def (G : SimpleGraph V) (U Vset : Set V) :
    IsAdmissiblePair G U Vset =
      ((U = ∅ ∨ IsStronglyNonBipartite (G.induce U)) ∧
        G.IsIndepSet Vset ∧
        Disjoint (openNbhd G U) Vset ∧
        ((G.graphPower 2).induce (U ∪ Vset : Set V)).Connected ∧
        G.IsVertexCover (closedNbhd G U ∪ openNbhd G Vset)) := (rfl)

@[simp]
lemma isAdmissiblePair_iff {G : SimpleGraph V} {U Vset : Set V} :
    IsAdmissiblePair G U Vset ↔
      (U = ∅ ∨ IsStronglyNonBipartite (G.induce U)) ∧
      G.IsIndepSet Vset ∧
      Disjoint (openNbhd G U) Vset ∧
      ((G.graphPower 2).induce (U ∪ Vset : Set V)).Connected ∧
      G.IsVertexCover (closedNbhd G U ∪ openNbhd G Vset) := (Iff.rfl)

/-- Admissibility of `(∅, X)` when `X` witnesses `κ(G)`. -/
theorem isAdmissiblePair_empty_left {G : SimpleGraph V} {X : Set V} (hind : G.IsIndepSet X)
    (hconn : ((G.graphPower 2).induce X).Connected) (hcov : G.IsVertexCover (openNbhd G X)) :
    IsAdmissiblePair G ∅ X := by
  refine ⟨Or.inl rfl, hind, by simp, ?_, ?_⟩
  · rw [Set.empty_union]; exact hconn
  · simpa using hcov

/-- The combinatorial cost `λ(U, Vset) = μ^*(G[U]) + c(G[U]) + |Vset|` of a pair `(U, Vset)` in
`G`. When `U = ∅`, `μ^*(G[∅]) = 0` and `c(G[∅]) = 0`, so `λ(∅, Vset) = |Vset|`. -/
noncomputable def lambdaInvariant [Finite V] (G : SimpleGraph V) (U Vset : Set V) : ℕ :=
  muStar (G.induce U) + componentCount (G.induce U) + Vset.ncard

lemma lambdaInvariant_def [Finite V] (G : SimpleGraph V) (U Vset : Set V) :
    lambdaInvariant G U Vset =
      muStar (G.induce U) + componentCount (G.induce U) + Vset.ncard := (rfl)

@[simp]
lemma lambdaInvariant_empty_left [Finite V] (G : SimpleGraph V) (Vset : Set V) :
    lambdaInvariant G ∅ Vset = Vset.ncard := by
  simp [lambdaInvariant_def]

end GraphDefs

end Papers.arxiv_2609_09632
