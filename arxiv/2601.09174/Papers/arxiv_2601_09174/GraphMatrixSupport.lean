module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TauCeti.Combinatorics.Graph.Incidence.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Graph, Matrix, and Spectral Support Utilities

This module wraps `Matrix.IsSymm.maxEigenvalue` and `SimpleGraph.IsBipartiteWith` while providing
standalone multigraph, semiregular-bipartite, real spectral-radius, symmetric eigenvalue, and
characteristic-polynomial scaling compatibility utilities on canonical `Mathlib` and `TauCeti`
carriers (`Graph`, `Graph.Iso`, `SimpleGraph`, and `Matrix`), under standard Lean axioms inside
`namespace Papers.arxiv_2601_09174`.
-/

public section

namespace Papers.arxiv_2601_09174

open Matrix
open scoped BigOperators Polynomial

/-! ## Multigraph link edges, multiplicity, degree, and isomorphism -/

section Multigraph

open Graph

variable {α β α' β' : Type*}

/-- The set of edges of a multigraph `G` linking vertices `x` and `y`. -/
def graphLinkEdgeSet (G : Graph α β) (x y : α) : Set β := {e | G.IsLink e x y}

/-- Definitional unfolding of `graphLinkEdgeSet`. -/
theorem graphLinkEdgeSet_def (G : Graph α β) (x y : α) :
    graphLinkEdgeSet G x y = {e | G.IsLink e x y} := by rfl

/-- Membership characterization of `graphLinkEdgeSet`. -/
@[simp] theorem mem_graphLinkEdgeSet_iff {G : Graph α β} {x y : α} {e : β} :
    e ∈ graphLinkEdgeSet G x y ↔ G.IsLink e x y := by rfl

/-- Link edge sets are symmetric in their endpoints. -/
theorem graphLinkEdgeSet_symm (G : Graph α β) (x y : α) :
    graphLinkEdgeSet G x y = graphLinkEdgeSet G y x := Set.ext fun _ ↦ G.isLink_comm

/-- Every link edge between `x` and `y` belongs to the edge set of `G`. -/
theorem graphLinkEdgeSet_subset_edgeSet (G : Graph α β) (x y : α) :
    graphLinkEdgeSet G x y ⊆ E(G) := fun _ he ↦ he.edge_mem

/-- In a multigraph with finitely many edges, each link edge set is finite. -/
theorem finite_graphLinkEdgeSet (G : Graph α β) [Finite E(G)] (x y : α) :
    (graphLinkEdgeSet G x y).Finite :=
  (Set.finite_coe_iff.mp inferInstance).subset (graphLinkEdgeSet_subset_edgeSet G x y)

/-- Link edge sets from a fixed vertex to two distinct endpoints are disjoint. -/
theorem disjoint_graphLinkEdgeSet_of_ne_right (G : Graph α β) {x y z : α} (hyz : y ≠ z) :
    Disjoint (graphLinkEdgeSet G x y) (graphLinkEdgeSet G x z) :=
  Set.disjoint_left.mpr fun _ hey hez ↦ hyz (hey.right_unique hez)

/-- The multiplicity of edges linking `x` and `y` in a multigraph `G`. -/
noncomputable def graphEdgeMultiplicity (G : Graph α β) (x y : α) : ℕ :=
  (graphLinkEdgeSet G x y).ncard

/-- Definitional unfolding of `graphEdgeMultiplicity`. -/
theorem graphEdgeMultiplicity_def (G : Graph α β) (x y : α) :
    graphEdgeMultiplicity G x y = (graphLinkEdgeSet G x y).ncard := by rfl

/-- Edge multiplicity is symmetric in its endpoints. -/
theorem graphEdgeMultiplicity_symm (G : Graph α β) (x y : α) :
    graphEdgeMultiplicity G x y = graphEdgeMultiplicity G y x := by
  rw [graphEdgeMultiplicity_def, graphEdgeMultiplicity_def, graphLinkEdgeSet_symm]

/-- The degree of a vertex `x` in a multigraph `G`, counting each loop twice. -/
noncomputable def graphDegree (G : Graph α β) (x : α) : ℕ :=
  ((G.incidenceSet x).encard + (G.loopSet x).encard).toNat

/-- Definitional unfolding of `graphDegree`. -/
theorem graphDegree_def (G : Graph α β) (x : α) :
    graphDegree G x = ((G.incidenceSet x).encard + (G.loopSet x).encard).toNat := by rfl

/-- On a loopless multigraph, `graphDegree` coincides with `Graph.incidenceCount`. -/
theorem graphDegree_eq_incidenceCount {G : Graph α β} [G.Loopless] (x : α) :
    graphDegree G x = G.incidenceCount x := by
  rw [graphDegree_def, G.loopSet_eq_empty x, Set.encard_empty, add_zero, G.incidenceCount_def,
    Set.ncard_def]

/-- On the multigraph associated to a simple graph, `graphDegree` equals `SimpleGraph.degree`. -/
theorem graphDegree_ofSimpleGraph (H : SimpleGraph α) (x : α) [Fintype (H.neighborSet x)] :
    graphDegree (Graph.ofSimpleGraph H) x = H.degree x := by
  rw [graphDegree_eq_incidenceCount, Graph.incidenceCount_ofSimpleGraph]

/-- The degree of the left endpoint of a banana graph with distinct endpoints and finite edges. -/
theorem graphDegree_banana_left {u w : α} {F : Set β} (huw : u ≠ w) (hF : F.Finite) :
    graphDegree (Graph.banana u w F) u = F.ncard := by
  rw [graphDegree_def, Graph.incidenceSet_banana_left, Graph.loopSet_banana_left u w F huw,
    Set.encard_empty, add_zero, hF.encard_eq_coe_toFinset_card, ENat.toNat_natCast,
    Set.ncard_eq_toFinset_card F hF]

/-- The degree of the right endpoint of a banana graph with distinct endpoints and finite edges. -/
theorem graphDegree_banana_right {u w : α} {F : Set β} (huw : u ≠ w) (hF : F.Finite) :
    graphDegree (Graph.banana u w F) w = F.ncard := by
  rw [Graph.banana_comm]; exact graphDegree_banana_left huw.symm hF

/-- A multigraph isomorphism preserves `graphDegree`. -/
theorem graphIso_degree_eq {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (x : V(G)) :
    graphDegree H (Φ.vertexEquiv x) = graphDegree G x := by
  rw [graphDegree_def, graphDegree_def, Φ.encard_incidenceSet_vertexEquiv,
    Φ.encard_loopSet_vertexEquiv]

/-- A multigraph isomorphism preserves the extended cardinality of incidence sets. -/
theorem graphIso_encard_incidenceSet_eq {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    (x : V(G)) : (H.incidenceSet (Φ.vertexEquiv x)).encard = (G.incidenceSet x).encard :=
  Φ.encard_incidenceSet_vertexEquiv x

/-- Handshaking lemma for finite loopless multigraphs. -/
theorem graph_sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
    (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)] :
    ∑ x ∈ (Set.toFinite V(G)).toFinset, graphDegree G x = 2 * E(G).ncard := by
  classical
  have _ : Fintype V(G) := Fintype.ofFinite V(G)
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hsumV : ∑ x ∈ (Set.toFinite V(G)).toFinset, graphDegree G x =
      ∑ x : V(G), (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 x.1).card := by
    refine Finset.sum_bij (fun x hx ↦ (⟨x, (Set.Finite.mem_toFinset _).mp hx⟩ : V(G)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2, rfl⟩) (fun x _ ↦ ?_)
    rw [graphDegree_eq_incidenceCount, G.incidenceCount_def, ← Set.ncard_coe_finset]
    calc (G.incidenceSet x).ncard = (G.incidenceSet x ∩ E(G)).ncard := by
            rw [Set.inter_eq_left.mpr (G.incidenceSet_subset_edgeSet x)]
      _ = {e : E(G) | e.1 ∈ G.incidenceSet x}.ncard := (Set.ncard_subtype _ _).symm
      _ = ((Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 x : Finset E(G)) : Set E(G)).ncard := by
            congr 1; ext e; simp
  have hdouble : ∑ x : V(G), (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 x.1).card =
      ∑ e : E(G), (Finset.univ.filter fun x : V(G) ↦ G.Inc e.1 x.1).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hcard : ∀ e : E(G), (Finset.univ.filter fun x : V(G) ↦ G.Inc e.1 x.1).card = 2 := fun e ↦ by
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hne : (⟨u, huv.left_mem⟩ : V(G)) ≠ ⟨v, huv.right_mem⟩ := fun heq ↦ by
      have hEq : u = v := congrArg Subtype.val heq; subst hEq; exact G.not_isLoopAt e.1 u huv
    have hfilt : (Finset.univ.filter fun x : V(G) ↦ G.Inc e.1 x.1) =
        {⟨u, huv.left_mem⟩, ⟨v, huv.right_mem⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      exact ⟨fun hx ↦ hx.eq_or_eq_of_isLink huv,
        fun h ↦ h.elim (fun hx ↦ hx ▸ huv.inc_left) (fun hx ↦ hx ▸ huv.inc_right)⟩
    rw [hfilt, Finset.card_pair hne]
  rw [hsumV, hdouble]; simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm, Set.ncard_eq_toFinset_card' E(G), Set.toFinset_card]

end Multigraph

/-! ## Semi-regular bipartiteness -/

section Bipartite

variable {V : Type*}

/-- A locally finite simple graph `G` is `(d₁, d₂)`-semiregular bipartite with parts `(A, B)`. -/
def IsSemiRegularBipartiteWith (G : SimpleGraph V) [G.LocallyFinite]
    (A B : Set V) (d₁ d₂ : ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
    (∀ u ∈ A, G.degree u = d₁) ∧ (∀ v ∈ B, G.degree v = d₂)

/-- Definitional characterization of `IsSemiRegularBipartiteWith`. -/
theorem isSemiRegularBipartiteWith_iff (G : SimpleGraph V) [G.LocallyFinite]
    (A B : Set V) (d₁ d₂ : ℕ) :
    IsSemiRegularBipartiteWith G A B d₁ d₂ ↔
      A.Nonempty ∧ B.Nonempty ∧ G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        (∀ u ∈ A, G.degree u = d₁) ∧ (∀ v ∈ B, G.degree v = d₂) := by rfl

/-- A locally finite simple graph `G` is semiregular bipartite. -/
def IsSemiRegularBipartite (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ A B : Set V, ∃ d₁ d₂ : ℕ, IsSemiRegularBipartiteWith G A B d₁ d₂

/-- Definitional characterization of `IsSemiRegularBipartite`. -/
theorem isSemiRegularBipartite_iff (G : SimpleGraph V) [G.LocallyFinite] :
    IsSemiRegularBipartite G ↔
      ∃ A B : Set V, ∃ d₁ d₂ : ℕ, IsSemiRegularBipartiteWith G A B d₁ d₂ := by rfl

end Bipartite

/-! ## Real spectral radius and symmetric maximum eigenvalue -/

section SpectralRadius

/-- The real spectral radius of a real finite square matrix, defined as the real value of the
complex spectral radius of its entrywise complexification. -/
noncomputable def realSpectralRadius {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (A.map (↑) : Matrix n n ℂ)).toReal

/-- Definitional unfolding of `realSpectralRadius`. -/
theorem realSpectralRadius_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    realSpectralRadius A = (spectralRadius ℂ (A.map (↑) : Matrix n n ℂ)).toReal := by rfl

/-- The real spectral radius is always nonnegative. -/
theorem realSpectralRadius_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ realSpectralRadius A := ENNReal.toReal_nonneg

private lemma exists_eigenvector_of_mem_spectrum_complex {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ B) :
    ∃ u : n → ℂ, u ≠ 0 ∧ B *ᵥ u = z • u := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨u, hu0, ?_⟩
  have hsub : (algebraMap ℂ (Matrix n n ℂ) z - B) *ᵥ u = z • u - B *ᵥ u := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  rw [hsub, sub_eq_zero] at hu
  exact hu.symm

private lemma spectralRadius_le_ofReal_of_forall {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {M : ℝ} (hspec : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ M) :
    spectralRadius ℂ B ≤ ENNReal.ofReal M := by
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero]
  refine iSup₂_le fun z hz ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  rcases hz with hz | rfl
  · exact ENNReal.ofReal_le_ofReal (hspec z hz)
  · simp

private lemma realSpectralRadius_le_of_forall {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hspec : ∀ z ∈ spectrum ℂ (A.map (↑) : Matrix n n ℂ), ‖z‖ ≤ M) :
    realSpectralRadius A ≤ M := by
  rw [realSpectralRadius_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (spectralRadius_le_ofReal_of_forall hspec)).trans_eq (ENNReal.toReal_ofReal hM)

private lemma norm_le_of_mulVec_bound {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {B : Matrix n n ℂ} {v : n → ℝ} (hv : ∀ i, 0 < v i) {M : ℝ}
    (hrow : ∀ i, ∑ j : n, ‖B i j‖ * v j ≤ M * v i) {z : ℂ} (hz : z ∈ spectrum ℂ B) :
    ‖z‖ ≤ M := by
  obtain ⟨u, hu0, hBu⟩ := exists_eigenvector_of_mem_spectrum_complex hz
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun k ↦ ‖u k‖ / v k) Finset.univ_nonempty
  have hui_pos : 0 < ‖u i‖ := by
    by_contra hle; push Not at hle
    have hzero : ‖u i‖ = 0 := le_antisymm hle (norm_nonneg _)
    apply hu0; ext k
    have hk : ‖u k‖ / v k ≤ 0 := by have := hi k (Finset.mem_univ k); rwa [hzero, zero_div] at this
    have hkn : ‖u k‖ ≤ 0 :=
      (div_nonpos_iff.mp hk).elim (fun h ↦ absurd (hv k) (not_lt_of_ge h.2)) (fun h ↦ h.1)
    exact norm_eq_zero.mp (le_antisymm hkn (norm_nonneg _))
  have hmul : ‖z‖ * ‖u i‖ ≤ M * ‖u i‖ := calc
    ‖z‖ * ‖u i‖ = ‖(B *ᵥ u) i‖ := by rw [hBu, Pi.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ∑ j : n, ‖B i j * u j‖ := norm_sum_le _ _
    _ ≤ ∑ j : n, ‖B i j‖ * ((‖u i‖ / v i) * v j) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            ((div_le_iff₀ (hv j)).mp (hi j (Finset.mem_univ j))) (norm_nonneg _)
    _ = (‖u i‖ / v i) * ∑ j : n, ‖B i j‖ * v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (‖u i‖ / v i) * (M * v i) :=
          mul_le_mul_of_nonneg_left (hrow i) (div_nonneg (norm_nonneg _) (hv i).le)
    _ = M * ‖u i‖ := by field_simp [(hv i).ne']
  exact le_of_mul_le_mul_right hmul hui_pos

/-- On an empty index type, the real spectral radius is zero. -/
theorem realSpectralRadius_isEmpty {n : Type*} [Fintype n] [IsEmpty n] (A : Matrix n n ℝ) :
    realSpectralRadius A = 0 := by
  classical
  refine le_antisymm (realSpectralRadius_le_of_forall le_rfl fun z hz ↦ ?_)
    (realSpectralRadius_nonneg A)
  rw [spectrum.mem_iff] at hz
  exact absurd ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩ hz

private lemma spectralRadius_complex_ne_top {n : Type*} [Fintype n] (B : Matrix n n ℂ) :
    spectralRadius ℂ B ≠ ⊤ := by
  classical
  by_cases hn : Nonempty n
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : n, ‖B i j‖)
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (spectralRadius_le_ofReal_of_forall (M := M) fun z hz ↦
        norm_le_of_mulVec_bound (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun i ↦ ?_) hz)
    simpa only [mul_one] using Finset.le_sup' (fun k ↦ ∑ j : n, ‖B k j‖) (Finset.mem_univ i)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (spectralRadius_le_ofReal_of_forall (M := 0) fun z hz ↦ ?_)
    rw [spectrum.mem_iff] at hz
    exact absurd ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩ hz

/-- Any real eigenvalue of `A` has absolute value at most `realSpectralRadius A`. -/
theorem abs_le_realSpectralRadius_of_mulVec_eq_smul {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {r : ℝ} {v : n → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = r • v) :
    |r| ≤ realSpectralRadius A := by
  classical
  let B : Matrix n n ℂ := A.map (↑)
  let w : n → ℂ := fun i ↦ (v i : ℂ)
  have hw : w ≠ 0 := fun h ↦ hv (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i))
  have hBw : B *ᵥ w = (r : ℂ) • w := by
    ext i
    have hi : (A *ᵥ v) i = r * v i := congrFun hAv i
    simp only [B, w, mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_mul, ← hi]; simp [mulVec, dotProduct]
  have hmem : (r : ℂ) ∈ spectrum ℂ B := by
    rw [spectrum.mem_iff]; rintro ⟨U, hU⟩
    have hzero : (algebraMap ℂ (Matrix n n ℂ) (r : ℂ) - B) *ᵥ w = 0 := by
      rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, hBw, sub_self]
    exact hw <| calc
      w = (1 : Matrix n n ℂ) *ᵥ w := (one_mulVec w).symm
      _ = ((↑U⁻¹ : Matrix n n ℂ) * (↑U : Matrix n n ℂ)) *ᵥ w := by simp
      _ = (↑U⁻¹ : Matrix n n ℂ) *ᵥ ((algebraMap ℂ (Matrix n n ℂ) (r : ℂ) - B) *ᵥ w) := by
            rw [hU, mulVec_mulVec]
      _ = 0 := by rw [hzero, mulVec_zero]
  have hq : (r : ℂ) ∈ quasispectrum ℂ B := by
    rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl hmem
  have hle : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ B := by
    rw [spectralRadius]
    exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ B) ↦ (‖k‖₊ : ENNReal)) (r : ℂ) hq
  simpa [realSpectralRadius_def, B, Complex.norm_real] using
    ENNReal.toReal_mono (spectralRadius_complex_ne_top B) hle

/-- A nonnegative real matrix admitting a strictly positive eigenvector for `r` has real spectral
radius equal to `r`. -/
theorem realSpectralRadius_eq_of_mulVec_eq_smul {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {v : n → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) : realSpectralRadius A = r := by
  classical
  have hr_nonneg : 0 ≤ r := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have h1 : r * v i₀ = ∑ j : n, A i₀ j * v j := by
      simpa [mulVec, dotProduct] using (congrFun hAv i₀).symm
    exact nonneg_of_mul_nonneg_left
      (h1 ▸ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i₀ j) (hv j).le) (hv i₀)
  have hv_ne : v ≠ 0 := by obtain ⟨i₀⟩ := ‹Nonempty n›; exact fun h ↦ (hv i₀).ne' (congrFun h i₀)
  have hlow : r ≤ realSpectralRadius A := by
    simpa [abs_of_nonneg hr_nonneg] using abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hAv
  refine le_antisymm (realSpectralRadius_le_of_forall hr_nonneg fun z hz ↦
    norm_le_of_mulVec_bound hv (fun i ↦ le_of_eq ?_) hz) hlow
  have hvi : ∑ j : n, A i j * v j = r * v i := by simpa [mulVec, dotProduct] using congrFun hAv i
  rw [← hvi]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i j)]

private lemma symm_spectral_expand {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (c : n → ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let y : n → ℝ := fun i ↦ inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 c)
    c = ∑ i : n, y i • (hH.eigenvectorBasis i).ofLp ∧
      A *ᵥ c = ∑ i : n, (hH.eigenvalues i * y i) • (hH.eigenvectorBasis i).ofLp ∧
      c ⬝ᵥ c = ∑ i : n, (y i) ^ 2 ∧
      c ⬝ᵥ (A *ᵥ c) = ∑ i : n, hH.eigenvalues i * (y i) ^ 2 := by
  intro hH y
  let b := hH.eigenvectorBasis
  have hc : c = ∑ i : n, y i • (b i).ofLp := by
    simpa using congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 c)).symm
  have hortho : ∀ i j : n, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := fun i j ↦ by
    have hinner : (b i).ofLp ⬝ᵥ (b j).ofLp = inner ℝ (b i) (b j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    rw [hinner]
    split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · exact b.orthonormal.2 hij
  have hdot : ∀ a : n → ℝ, c ⬝ᵥ (∑ i : n, a i • (b i).ofLp) = ∑ i : n, y i * a i := fun a ↦ by
    conv_lhs => rw [hc]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hortho]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hAc : A *ᵥ c = ∑ i : n, (hH.eigenvalues i * y i) • (b i).ofLp := by
    conv_lhs => rw [hc]; rw [mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  refine ⟨hc, hAc, ?_, ?_⟩
  · conv_lhs => rhs; rw [hc]
    rw [hdot]; exact Finset.sum_congr rfl fun i _ ↦ (sq (y i)).symm
  · rw [hAc, hdot]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Any vector attaining the Rayleigh quotient upper bound `hA.maxEigenvalue` is an eigenvector
for `hA.maxEigenvalue`. -/
theorem mulVec_eq_maxEigenvalue_smul_of_dotProduct {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {c : n → ℝ}
    (hdot : c ⬝ᵥ (A *ᵥ c) = hA.maxEigenvalue * (c ⬝ᵥ c)) :
    A *ᵥ c = hA.maxEigenvalue • c := by
  classical
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA
  set y : n → ℝ := fun i ↦ inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 c)
  obtain ⟨hc, hAc, hcc, hcAc⟩ := symm_spectral_expand hA c
  have hle : ∀ i : n, hH.eigenvalues i ≤ hA.maxEigenvalue := fun i ↦ by
    let v : n → ℝ := (hH.eigenvectorBasis i).ofLp
    have hvv : v ⬝ᵥ v = 1 := by
      have h2 : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp [v]
      rw [← h2, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hray := hA.dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hvv, mul_one, mul_one] at hray
    exact hray
  have hsum0 : ∑ i : n, (hA.maxEigenvalue - hH.eigenvalues i) * (y i) ^ 2 = 0 := by
    have hdiff : ∑ i : n, (hA.maxEigenvalue - hH.eigenvalues i) * (y i) ^ 2 =
        hA.maxEigenvalue * (∑ i : n, (y i) ^ 2) - ∑ i : n, hH.eigenvalues i * (y i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff, ← hcc, ← hcAc, hdot, sub_self]
  have hmul : ∀ i : n, hH.eigenvalues i * y i = hA.maxEigenvalue * y i := fun i ↦ by
    have hnn : ∀ j ∈ (Finset.univ : Finset n),
        0 ≤ (hA.maxEigenvalue - hH.eigenvalues j) * (y j) ^ 2 := fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hle j)) (sq_nonneg _)
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i))
      with hlam | hy
    · rw [(sub_eq_zero.mp hlam).symm]
    · simp [sq_eq_zero_iff.mp hy]
  calc A *ᵥ c = ∑ i : n, (hH.eigenvalues i * y i) • (hH.eigenvectorBasis i).ofLp := hAc
    _ = ∑ i : n, (hA.maxEigenvalue * y i) • (hH.eigenvectorBasis i).ofLp :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hmul i]
    _ = hA.maxEigenvalue • ∑ i : n, y i • (hH.eigenvectorBasis i).ofLp := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
    _ = hA.maxEigenvalue • c := by rw [← hc]

/-- Every eigenvalue of a real symmetric matrix has absolute value at most `realSpectralRadius`. -/
theorem isSymm_abs_eigenvalue_le_realSpectralRadius {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (i : n) :
    |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i| ≤ realSpectralRadius A := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  exact abs_le_realSpectralRadius_of_mulVec_eq_smul
    ((WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i))
    (hH.mulVec_eigenvectorBasis i)

/-- The real spectral radius of a real symmetric matrix equals the maximum absolute value of its
eigenvalues. -/
theorem realSpectralRadius_eq_max_abs_eigenvalues {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    realSpectralRadius A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i|) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hH.eigenvalues i|)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |hH.eigenvalues i|) (Finset.mem_univ i₀))
  have hlow : M ≤ realSpectralRadius A :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ isSymm_abs_eigenvalue_le_realSpectralRadius hA i
  refine le_antisymm (realSpectralRadius_le_of_forall hM_nonneg fun z hz ↦ ?_) hlow
  have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  have hmap : (A.map (↑) : Matrix n n ℂ).charpoly = A.charpoly.map Complex.ofRealHom := by
    have hfun : (Complex.ofReal : ℝ → ℂ) = ⇑Complex.ofRealHom := rfl
    rw [hfun, Matrix.charpoly_map]
  rw [hmap, hH.charpoly_eq, Polynomial.map_prod] at hroot
  simp only [Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Complex.ofRealHom_eq_coe, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, -, hi⟩ := hroot
  rw [sub_eq_zero.mp hi, Complex.norm_real, Real.norm_eq_abs]
  exact Finset.le_sup' (fun j ↦ |hH.eigenvalues j|) (Finset.mem_univ i)

/-- For a nonnegative real symmetric matrix, the real spectral radius equals `hA.maxEigenvalue`. -/
theorem realSpectralRadius_eq_maxEigenvalue_of_nonneg {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    realSpectralRadius A = hA.maxEigenvalue := by
  classical
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  refine le_antisymm ?_ ?_
  · rw [realSpectralRadius_eq_max_abs_eigenvalues hA]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    let v : n → ℝ := (hH.eigenvectorBasis i).ofLp
    let w : n → ℝ := fun k ↦ |v k|
    have hvv : v ⬝ᵥ v = 1 := by
      have h2 : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp [v]
      rw [← h2, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hww : w ⬝ᵥ w = 1 :=
      hvv ▸ Finset.sum_congr rfl fun k _ ↦ by simp only [w, ← abs_mul, abs_mul_self]
    have habs : |hH.eigenvalues i| ≤ w ⬝ᵥ (A *ᵥ w) := calc
      |hH.eigenvalues i| = |hH.eigenvalues i * (v ⬝ᵥ v)| := by rw [hvv, mul_one]
      _ = |v ⬝ᵥ (A *ᵥ v)| := by rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
      _ ≤ ∑ j : n, |v j * ∑ k : n, A j k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : n, |v j| * ∑ k : n, |A j k * v k| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = w ⬝ᵥ (A *ᵥ w) := Finset.sum_congr rfl fun j _ ↦ by
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hnn j k)]
    have hray := hA.dotProduct_mulVec_le_maxEigenvalue_mul w
    rw [hww, mul_one] at hray; exact habs.trans hray
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (le_abs_self _).trans (abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne heig)

end SpectralRadius

/-! ## Characteristic polynomial scaling -/

section CharpolyScaling

/-- Scaling a matrix by a scalar scales the roots of its characteristic polynomial. -/
theorem matrix_charpoly_smul {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (c : R) (A : Matrix n n R) : (c • A).charpoly = A.charpoly.scaleRoots c := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  ext m; rw [Polynomial.coeff_scaleRoots, Matrix.charpoly_natDegree_eq_dim]
  by_cases hm : m ≤ Fintype.card n
  · set k := Fintype.card n - m; have hk : k ≤ Fintype.card n := Nat.sub_le _ _
    rw [← Nat.sub_sub_self hm, Matrix.charpoly_coeff_eq_sum_minors (c • A) k hk,
      Matrix.charpoly_coeff_eq_sum_minors A k hk]
    have hsub : ∀ s ∈ Finset.univ.powersetCard k,
        ((c • A).submatrix (Subtype.val : s → n) Subtype.val).det =
          c ^ k * (A.submatrix (Subtype.val : s → n) Subtype.val).det := fun s hs ↦ by
      have hcard : Fintype.card s = k := by rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
      change (c • A.submatrix (Subtype.val : s → n) Subtype.val).det = _
      rw [Matrix.det_smul, hcard]
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]; ring
  · have hlt : Fintype.card n < m := Nat.lt_of_not_ge hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim]),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim]),
      zero_mul]

end CharpolyScaling

end Papers.arxiv_2601_09174
