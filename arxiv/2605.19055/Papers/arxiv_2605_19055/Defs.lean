module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, "Super-linear Lower Bounds for CSP
   Non-Redundancy via Shrinking Instances", arXiv:2605.19055 (v2),
   https://arxiv.org/abs/2605.19055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Foundations of CSP Non-Redundancy and Hypergraph Projections

Formalization of Sections 1–2 and Appendix A of Joshua Brakensiek, Venkatesan Guruswami,
Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *"Super-linear Lower Bounds for CSP
Non-Redundancy via Shrinking Instances"* (`arXiv:2605.19055v2`).

## Main declarations

- `UniformHypergraph`, `PartiteHypergraph`, `PartiteHypergraph.toUniform`,
  `PartiteHypergraph.ofUniform`: ordered uniform and partite hypergraphs.
- `IsCondNonRedundant`, `IsNonRedundant`, `condNrd`, `nrd`: conditional and standard CSP
  non-redundancy, monotonicity, domain and arity invariance, and the baseline linear lower bound
  `div_card_le_condNrd`.
- `condNrd_triangle`, `nrd_le_condNrd_add_nrd`: triangle inequality for conditional non-redundancy.
- `projTuple`, `projPred`, `PartiteHypergraph.proj`, `UniformHypergraph.projUniform`,
  `condNrd_projPred_le_of_subset`: tuple, predicate, and hypergraph coordinate projections.
- `IsSubstructure`, `isSubstructure_iff_exists_map`, `isSubstructure_univ_iff_single_coord`:
  $\mathcal{I}$-substructures and their functional characterizations.
- `SatSubstructureEncoding`, `satSubstructureEncoding_iff_isSubstructure`: propositional SAT
  encoding of $\mathcal{I}$-substructures.

## Source correspondence

- `\label{def:NRD}` (Section 2): `IsNonRedundant`, `nrd`
- `\label{def:conditional-nrd}` (Section 2): `IsCondNonRedundant`, `condNrd`
- `\label{lem:NRD-triangle}` (Section 2): `condNrd_triangle`, `nrd_le_condNrd_add_nrd`
- `\label{def:projection}` (Section 2): `IsSubstructure`
- `\label{prop:projection-compact}` (Section 2): `isSubstructure_iff_exists_map`,
  `isSubstructure_univ_iff_single_coord`
- `\label{app:sat}` (Appendix A): `SatSubstructureEncoding`,
  `satSubstructureEncoding_iff_isSubstructure`

## Formalization notes

1. **Proposition 2.6 (`\label{prop:projection-compact}`, `ipec26-full.tex:627-643`,
   `arXiv:2605.19055v2`)**:
   For general predicates $P \subseteq Q \subseteq D_1^{r_1}$ and
   $R \subseteq S \subseteq D_2^{r_2}$, condition (2) in `arXiv:2605.19055v2` requires only that
   $\Sigma(x)_j = \Sigma(y)_j$ whenever $x, y \in Q$ differ in a single coordinate $i \notin I_j$.
   When $Q \subsetneq D_1^{r_1}$, this single-coordinate condition does not imply that $\Sigma(x)_j$
   depends only on $\pi_{I_j}(x)$ across $Q$, because two tuples $x, y \in Q$ with
   $\pi_{I_j}(x) = \pi_{I_j}(y)$ may differ in two or more coordinates outside $I_j$ without any
   intermediate tuples along a single-coordinate flip path belonging to $Q$. For example, take
   $D_1 = \{0, 1\}$, $r_1 = 2$, $r_2 = 1$, $P = \{(0, 0)\}$, $Q = \{(0, 0), (1, 1)\}$, $R = \{0\}$,
   $S = \{0, 1\}$, $I_1 = \emptyset$, and $\Sigma(0, 0) = 0, \Sigma(1, 1) = 1$: no two elements of
   $Q$ differ in a single coordinate, so (1) and (2) hold vacuously, yet any map
   $g_1 : D_1^{\emptyset} \to D_2$ is constant and cannot separate $P$ from $Q \setminus P$.
   Here `isSubstructure_iff_exists_map` states the repaired equivalence using fiber agreement
   $\pi_{I_j}(x) = \pi_{I_j}(y) \Rightarrow \Sigma(x)_j = \Sigma(y)_j$ on $Q$, while
   `isSubstructure_univ_iff_single_coord` recovers the exact single-coordinate characterization
   when $Q = D_1^{r_1}$.
2. **Appendix A (`\label{app:sat}`, `ipec26-full.tex:1067-1079`, `arXiv:2605.19055v2`)**:
   The clause forbidding mismatched membership states "$q \in P_1$ but $q' \notin P_1$ or
   vice-versa" (line 1078), a typographical slip for $q' \notin P_2$ (matching
   $\Sigma(P_1) \subseteq P_2$ and $\Sigma(Q_1 \setminus P_1) \subseteq Q_2 \setminus P_2$), and
   inherits the single-coordinate locality condition from Proposition 2.6 when $Q_1 \subsetneq
   D_1^{r_1}$. Both the fiber-local encoding (`SatSubstructureEncoding`) and the single-coordinate
   encoding on $Q_1 = D_1^{r_1}$ (`SatSubstructureSingleCoordEncoding`) are formalized below.
-/

public section

namespace Papers.arxiv_2605_19055

/-! ### Ordered Uniform and Partite Hypergraphs -/

/-- An ordered `ι`-uniform hypergraph on vertex type `V`, whose edges are `ι`-tuples of vertices. -/
@[ext]
structure UniformHypergraph (ι : Type*) (V : Type*) where
  /-- The finite set of ordered hyperedges. -/
  edges : Finset (ι → V)

/-- An ordered `ι`-partite hypergraph with part vertex types `V i` for `i : ι`. -/
@[ext]
structure PartiteHypergraph (ι : Type*) (V : ι → Type*) where
  /-- The finite set of partite hyperedges. -/
  edges : Finset ((i : ι) → V i)

/-- Embeds a `PartiteHypergraph ι V` as a `UniformHypergraph ι (Σ i, V i)` by pairing each
vertex with its part index. -/
@[expose] noncomputable def PartiteHypergraph.toUniform {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) : UniformHypergraph ι (Σ i, V i) := by
  classical exact { edges := H.edges.image (fun e i ↦ ⟨i, e i⟩) }

/-- Definitional unfolding of `PartiteHypergraph.toUniform`. -/
theorem PartiteHypergraph.toUniform_edges {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) [DecidableEq (ι → Σ i, V i)] :
    H.toUniform.edges = H.edges.image (fun e i ↦ ⟨i, e i⟩) := by
  ext e; simp [PartiteHypergraph.toUniform]

private lemma sigma_tuple_injective {ι : Type*} {V : ι → Type*} :
    Function.Injective (fun (e : (i : ι) → V i) (i : ι) ↦ (⟨i, e i⟩ : Σ i, V i)) := fun _ _ h ↦
  funext fun i ↦ eq_of_heq (Sigma.mk.inj (congr_fun h i)).2

/-- Characterization of edge membership in `PartiteHypergraph.toUniform`. -/
@[simp]
theorem PartiteHypergraph.mem_toUniform_edges {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (e : ι → Σ i, V i) :
    e ∈ H.toUniform.edges ↔ ∃ e' ∈ H.edges, (fun i ↦ ⟨i, e' i⟩) = e := by
  classical unfold PartiteHypergraph.toUniform; exact Finset.mem_image

/-- An embedded partite tuple belongs to `H.toUniform.edges` iff the tuple belongs to `H.edges`. -/
theorem PartiteHypergraph.mk_mem_toUniform_edges {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (e : (i : ι) → V i) :
    (fun i ↦ (⟨i, e i⟩ : Σ i, V i)) ∈ H.toUniform.edges ↔ e ∈ H.edges := by
  simp only [PartiteHypergraph.mem_toUniform_edges]
  exact ⟨fun ⟨e', he', h⟩ ↦ sigma_tuple_injective h ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩

/-- `PartiteHypergraph.toUniform` preserves the number of hyperedges. -/
@[simp]
theorem PartiteHypergraph.card_toUniform_edges {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) : H.toUniform.edges.card = H.edges.card := by
  classical exact Finset.card_image_of_injective H.edges sigma_tuple_injective

/-- Views a `UniformHypergraph ι V` as a `PartiteHypergraph ι (fun _ ↦ V)`. -/
@[expose] def PartiteHypergraph.ofUniform {ι V : Type*}
    (H : UniformHypergraph ι V) : PartiteHypergraph ι (fun _ ↦ V) where
  edges := H.edges

/-- The edges of `PartiteHypergraph.ofUniform H` coincide with `H.edges`. -/
@[simp]
theorem PartiteHypergraph.ofUniform_edges {ι V : Type*} (H : UniformHypergraph ι V) :
    (PartiteHypergraph.ofUniform H).edges = H.edges := rfl

/-- Maps the vertices of a `UniformHypergraph` along a function `f : V₁ → V₂`. -/
@[expose] noncomputable def UniformHypergraph.mapVertices {ι V₁ V₂ : Type*}
    (f : V₁ → V₂) (H : UniformHypergraph ι V₁) : UniformHypergraph ι V₂ := by
  classical exact { edges := H.edges.image (fun e ↦ f ∘ e) }

/-- Characterization of edge membership in `UniformHypergraph.mapVertices`. -/
@[simp]
theorem UniformHypergraph.mem_mapVertices_edges {ι V₁ V₂ : Type*}
    (f : V₁ → V₂) (H : UniformHypergraph ι V₁) (e : ι → V₂) :
    e ∈ (H.mapVertices f).edges ↔ ∃ e' ∈ H.edges, f ∘ e' = e := by
  classical unfold UniformHypergraph.mapVertices; exact Finset.mem_image

/-- Mapping vertices along an injective function preserves the hyperedge count. -/
@[simp]
theorem UniformHypergraph.card_mapVertices_edges {ι V₁ V₂ : Type*}
    {f : V₁ → V₂} (hf : Function.Injective f) (H : UniformHypergraph ι V₁) :
    (H.mapVertices f).edges.card = H.edges.card := by
  classical
  unfold UniformHypergraph.mapVertices
  exact Finset.card_image_of_injective _ fun _ _ h ↦ funext fun i ↦ hf (congr_fun h i)

/-! ### Conditional and Standard Non-Redundancy -/

/-- A `UniformHypergraph ι V` is conditionally non-redundant for `P | Q` if every hyperedge `e`
admits an assignment `ψ : V → D` mapping `e` into `Q \ P` and every other hyperedge `e' ≠ e`
into `P`. -/
@[expose] def IsCondNonRedundant {ι D V : Type*} (P Q : Set (ι → D))
    (H : UniformHypergraph ι V) : Prop :=
  ∀ e ∈ H.edges, ∃ ψ : V → D,
    (∀ e' ∈ H.edges, e' ≠ e → ψ ∘ e' ∈ P) ∧ ψ ∘ e ∈ Q \ P

/-- Definitional unfolding of `IsCondNonRedundant`. -/
theorem isCondNonRedundant_def {ι D V : Type*} (P Q : Set (ι → D))
    (H : UniformHypergraph ι V) :
    IsCondNonRedundant P Q H ↔
      ∀ e ∈ H.edges, ∃ ψ : V → D,
        (∀ e' ∈ H.edges, e' ≠ e → ψ ∘ e' ∈ P) ∧ ψ ∘ e ∈ Q \ P := Iff.rfl

/-- Conditional non-redundancy of `H.toUniform` in terms of part-wise assignments
`ψ : (i : ι) → V i → D`. -/
theorem isCondNonRedundant_toUniform_iff {ι D : Type*} {V : ι → Type*}
    (P Q : Set (ι → D)) (H : PartiteHypergraph ι V) :
    IsCondNonRedundant P Q H.toUniform ↔
      ∀ e ∈ H.edges, ∃ ψ : (i : ι) → V i → D,
        (∀ e' ∈ H.edges, e' ≠ e → (fun i ↦ ψ i (e' i)) ∈ P) ∧
          (fun i ↦ ψ i (e i)) ∈ Q \ P := by
  let embed : ((i : ι) → V i) → (ι → Σ i, V i) := fun f i ↦ ⟨i, f i⟩
  constructor
  · intro h e he
    obtain ⟨φ, hother, hself⟩ := h (embed e)
      ((PartiteHypergraph.mk_mem_toUniform_edges H e).mpr he)
    exact ⟨fun i v ↦ φ ⟨i, v⟩, fun e' he' hne ↦
      hother (embed e') ((PartiteHypergraph.mk_mem_toUniform_edges H e').mpr he')
        (fun heq ↦ hne (sigma_tuple_injective heq)), hself⟩
  · intro h e₀ he₀
    obtain ⟨e, he, rfl⟩ := (PartiteHypergraph.mem_toUniform_edges H e₀).mp he₀
    obtain ⟨ψ, hother, hself⟩ := h e he
    refine ⟨fun p ↦ ψ p.1 p.2, fun e₀' he₀' hne ↦ ?_, hself⟩
    obtain ⟨e', he', rfl⟩ := (PartiteHypergraph.mem_toUniform_edges H e₀').mp he₀'
    exact hother e' he' (fun heq ↦ hne (congrArg embed heq))

/-- Viewing a conditionally non-redundant uniform hypergraph as partite preserves conditional
non-redundancy. -/
theorem isCondNonRedundant_ofUniform {ι D V : Type*}
    {P Q : Set (ι → D)} {H : UniformHypergraph ι V}
    (h : IsCondNonRedundant P Q H) :
    IsCondNonRedundant P Q (PartiteHypergraph.ofUniform H).toUniform := by
  rw [isCondNonRedundant_toUniform_iff]
  exact fun e he ↦ let ⟨ψ, hother, hself⟩ := h e he; ⟨fun _ v ↦ ψ v, hother, hself⟩

/-- Passing to a subset of hyperedges preserves conditional non-redundancy. -/
theorem IsCondNonRedundant.mono_edges {ι D V : Type*} {P Q : Set (ι → D)}
    {H₁ H₂ : UniformHypergraph ι V}
    (h : IsCondNonRedundant P Q H₂) (hsub : H₁.edges ⊆ H₂.edges) :
    IsCondNonRedundant P Q H₁ := fun e he ↦
  let ⟨ψ, hother, hself⟩ := h e (hsub he)
  ⟨ψ, fun e' he' hne ↦ hother e' (hsub he') hne, hself⟩

/-- Mapping vertices along an injective function preserves conditional non-redundancy when `D` is
nonempty. -/
theorem IsCondNonRedundant.map_vertices {ι D V₁ V₂ : Type*} [Nonempty D]
    {P Q : Set (ι → D)} {H : UniformHypergraph ι V₁} {f : V₁ → V₂}
    (h : IsCondNonRedundant P Q H) (hf : Function.Injective f) :
    IsCondNonRedundant P Q (H.mapVertices f) := by
  classical
  intro e₂ he₂
  obtain ⟨e₁, he₁, rfl⟩ := (UniformHypergraph.mem_mapVertices_edges f H e₂).mp he₂
  obtain ⟨φ, hother, hself⟩ := h e₁ he₁
  let ψ : V₂ → D := fun w ↦
    if hw : ∃ v : V₁, f v = w then φ hw.choose else Classical.arbitrary D
  have hψf : ψ ∘ f = φ := funext fun v ↦ by
    dsimp only [Function.comp_apply, ψ]
    split_ifs with hv
    · exact congrArg φ (hf hv.choose_spec)
    · exact absurd ⟨v, rfl⟩ hv
  refine ⟨ψ, fun e₂' he₂' hne ↦ ?_, ?_⟩
  · obtain ⟨e₁', he₁', rfl⟩ := (UniformHypergraph.mem_mapVertices_edges f H e₂').mp he₂'
    rw [← Function.comp_assoc, hψf]
    exact hother e₁' he₁' (fun heq ↦ hne (congrArg (fun g ↦ f ∘ g) heq))
  · rwa [← Function.comp_assoc, hψf]

/-- A `UniformHypergraph ι V` is non-redundant for `P` if it is conditionally non-redundant for
`P | Set.univ`. -/
@[expose] def IsNonRedundant {ι D V : Type*} (P : Set (ι → D))
    (H : UniformHypergraph ι V) : Prop :=
  IsCondNonRedundant P Set.univ H

/-- Definitional unfolding of `IsNonRedundant`. -/
theorem isNonRedundant_def {ι D V : Type*} (P : Set (ι → D))
    (H : UniformHypergraph ι V) : IsNonRedundant P H ↔ IsCondNonRedundant P Set.univ H := Iff.rfl

/-- Explicit witness characterization of `IsNonRedundant`. -/
theorem isNonRedundant_iff {ι D V : Type*} (P : Set (ι → D))
    (H : UniformHypergraph ι V) :
    IsNonRedundant P H ↔
      ∀ e ∈ H.edges, ∃ ψ : V → D,
        (∀ e' ∈ H.edges, e' ≠ e → ψ ∘ e' ∈ P) ∧ ψ ∘ e ∉ P := by
  simp only [isNonRedundant_def, isCondNonRedundant_def, Set.mem_sdiff, Set.mem_univ, true_and]

private def condNrdSizes {ι D : Type*} (P Q : Set (ι → D)) (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : UniformHypergraph ι (Fin n), IsCondNonRedundant P Q H ∧ H.edges.card = m}

private lemma zero_mem_condNrdSizes {ι D : Type*} (P Q : Set (ι → D)) (n : ℕ) :
    0 ∈ condNrdSizes P Q n :=
  ⟨⟨∅⟩, fun _ he ↦ absurd he (Finset.notMem_empty _), Finset.card_empty⟩

private lemma bddAbove_condNrdSizes {ι D : Type*} [Finite ι]
    (P Q : Set (ι → D)) (n : ℕ) : BddAbove (condNrdSizes P Q n) := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨Fintype.card (Fin k → Fin n), fun _ ⟨H, _, hm⟩ ↦ hm ▸ ?_⟩
  have hinj : Function.Injective (fun f : ι → Fin n ↦ f ∘ e.symm) := fun _ _ hfg ↦
    funext fun i ↦ by simpa using congr_fun hfg (e i)
  exact (Finset.card_image_of_injective H.edges hinj).symm.trans_le (Finset.card_le_univ _)

/-- The conditional non-redundancy `condNrd P Q n` is the maximum number of hyperedges in a
`(P | Q)`-conditionally non-redundant `ι`-uniform hypergraph on `n` vertices. -/
@[expose] noncomputable def condNrd {ι D : Type*} (P Q : Set (ι → D)) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : UniformHypergraph ι (Fin n), IsCondNonRedundant P Q H ∧ H.edges.card = m}

/-- The non-redundancy `nrd P n` is the maximum number of hyperedges in a `P`-non-redundant
`ι`-uniform hypergraph on `n` vertices. -/
@[expose] noncomputable def nrd {ι D : Type*} (P : Set (ι → D)) (n : ℕ) : ℕ :=
  condNrd P Set.univ n

/-- Definitional unfolding of `condNrd`. -/
theorem condNrd_def {ι D : Type*} (P Q : Set (ι → D)) (n : ℕ) :
    condNrd P Q n =
      sSup {m : ℕ | ∃ H : UniformHypergraph ι (Fin n),
        IsCondNonRedundant P Q H ∧ H.edges.card = m} := rfl

/-- Definitional unfolding of `nrd`. -/
theorem nrd_def {ι D : Type*} (P : Set (ι → D)) (n : ℕ) : nrd P n = condNrd P Set.univ n := rfl

/-- Conditional non-redundancy relative to `Set.univ` equals standard non-redundancy. -/
@[simp]
theorem condNrd_univ {ι D : Type*} (P : Set (ι → D)) (n : ℕ) :
    condNrd P Set.univ n = nrd P n := rfl

/-- Any `(P | Q)`-conditionally non-redundant hypergraph on `Fin n` has at most `condNrd P Q n`
edges. -/
theorem le_condNrd_of_fin {ι D : Type*} [Finite ι]
    {P Q : Set (ι → D)} {n : ℕ} {H : UniformHypergraph ι (Fin n)}
    (h : IsCondNonRedundant P Q H) : H.edges.card ≤ condNrd P Q n :=
  le_csSup (bddAbove_condNrdSizes P Q n) ⟨H, h, rfl⟩

/-- Upper-bounding `condNrd P Q n` by bounding every `(P | Q)`-conditionally non-redundant
hypergraph on `Fin n`. -/
theorem condNrd_le_of_forall {ι D : Type*} {P Q : Set (ι → D)} {n k : ℕ}
    (hk : ∀ H : UniformHypergraph ι (Fin n), IsCondNonRedundant P Q H → H.edges.card ≤ k) :
    condNrd P Q n ≤ k :=
  csSup_le ⟨0, zero_mem_condNrdSizes P Q n⟩ fun _ ⟨H, hH, hm⟩ ↦ hm ▸ hk H hH

private lemma card_le_condNrd_of_emb {ι₁ ι₂ D V : Type*} [Finite ι₂]
    {P₂ Q₂ : Set (ι₂ → D)} {n : ℕ} (H₁ : UniformHypergraph ι₁ V)
    (emb : (ι₁ → V) ↪ (ι₂ → Fin n))
    (hmap : ∀ e₁ ∈ H₁.edges, ∃ ψ : Fin n → D,
      (∀ e₁' ∈ H₁.edges, e₁' ≠ e₁ → ψ ∘ emb e₁' ∈ P₂) ∧ ψ ∘ emb e₁ ∈ Q₂ \ P₂) :
    H₁.edges.card ≤ condNrd P₂ Q₂ n := by
  have hnr : IsCondNonRedundant P₂ Q₂ ⟨H₁.edges.map emb⟩ := by
    intro e₂ he₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp he₂
    obtain ⟨ψ, hother, hself⟩ := hmap e₁ he₁
    refine ⟨ψ, fun e₂' he₂' hne ↦ ?_, hself⟩
    obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_map.mp he₂'
    exact hother e₁' he₁' (fun heq ↦ hne (congrArg emb heq))
  simpa [Finset.card_map] using le_condNrd_of_fin hnr

/-- Any `(P | Q)`-conditionally non-redundant hypergraph on a finite vertex type `V` has at most
`condNrd P Q (Fintype.card V)` edges. -/
theorem IsCondNonRedundant.card_le_condNrd {ι D V : Type*} [Finite ι] [Fintype V]
    {P Q : Set (ι → D)} {H : UniformHypergraph ι V}
    (h : IsCondNonRedundant P Q H) : H.edges.card ≤ condNrd P Q (Fintype.card V) := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let emb : (ι → V) ↪ (ι → Fin (Fintype.card V)) :=
    ⟨fun e ↦ eV ∘ e, fun _ _ heq ↦ funext fun i ↦ eV.injective (congr_fun heq i)⟩
  refine card_le_condNrd_of_emb H emb fun e₁ he₁ ↦ ?_
  obtain ⟨ψ, hother, hself⟩ := h e₁ he₁
  have hid : ∀ f : ι → V, (ψ ∘ eV.symm) ∘ emb f = ψ ∘ f := fun f ↦
    funext fun i ↦ by dsimp [emb]; exact congrArg ψ (eV.symm_apply_apply (f i))
  exact ⟨ψ ∘ eV.symm, fun e₁' he₁' hne ↦ hid e₁' ▸ hother e₁' he₁' hne, hid e₁ ▸ hself⟩

/-- There exists an extremal `(P | Q)`-conditionally non-redundant hypergraph on `Fin n` attaining
`condNrd P Q n` edges. -/
theorem exists_isCondNonRedundant_card_eq_condNrd {ι D : Type*} [Finite ι]
    (P Q : Set (ι → D)) (n : ℕ) :
    ∃ H : UniformHypergraph ι (Fin n), IsCondNonRedundant P Q H ∧ H.edges.card = condNrd P Q n :=
  Nat.sSup_mem ⟨0, zero_mem_condNrdSizes P Q n⟩ (bddAbove_condNrdSizes P Q n)

/-- Conditional non-redundancy is monotone in the number of vertices when `D` is nonempty. -/
theorem condNrd_mono_vertices {ι D : Type*} [Finite ι] [Nonempty D]
    (P Q : Set (ι → D)) {m n : ℕ} (hmn : m ≤ n) : condNrd P Q m ≤ condNrd P Q n :=
  condNrd_le_of_forall fun H hH ↦
    UniformHypergraph.card_mapVertices_edges (Fin.castLE_injective hmn) H ▸
      le_condNrd_of_fin (hH.map_vertices (Fin.castLE_injective hmn))

/-- Any `(P | Q)`-conditionally non-redundant hypergraph on at most `n` vertices has at most
`condNrd P Q n` edges when `D` is nonempty. -/
theorem IsCondNonRedundant.card_le_condNrd_of_le {ι D V : Type*}
    [Finite ι] [Fintype V] [Nonempty D]
    {P Q : Set (ι → D)} {H : UniformHypergraph ι V} {n : ℕ}
    (h : IsCondNonRedundant P Q H) (hV : Fintype.card V ≤ n) :
    H.edges.card ≤ condNrd P Q n :=
  h.card_le_condNrd.trans (condNrd_mono_vertices P Q hV)

/-- Conditional non-redundancy is monotone in the relaxing predicate `Q`. -/
theorem condNrd_mono_right {ι D : Type*} [Finite ι]
    (P : Set (ι → D)) {Q₁ Q₂ : Set (ι → D)} (hQ : Q₁ ⊆ Q₂) (n : ℕ) :
    condNrd P Q₁ n ≤ condNrd P Q₂ n :=
  condNrd_le_of_forall fun _ hH ↦ le_condNrd_of_fin fun e he ↦
    let ⟨ψ, hother, hself⟩ := hH e he; ⟨ψ, hother, ⟨hQ hself.1, hself.2⟩⟩

/-- Conditional non-redundancy is at most standard non-redundancy. -/
theorem condNrd_le_nrd {ι D : Type*} [Finite ι] (P Q : Set (ι → D)) (n : ℕ) :
    condNrd P Q n ≤ nrd P n :=
  condNrd_mono_right P (Set.subset_univ Q) n

private lemma condNrdSizes_subset_of_domain_map {ι A B : Type*} (n : ℕ) (f : A → B)
    {PA QA : Set (ι → A)} {PB QB : Set (ι → B)}
    (hP : ∀ x : ι → A, f ∘ x ∈ PB ↔ x ∈ PA)
    (hQ : ∀ x : ι → A, f ∘ x ∈ QB ↔ x ∈ QA) :
    condNrdSizes PA QA n ⊆ condNrdSizes PB QB n := by
  rintro _ ⟨H, hH, rfl⟩
  refine ⟨H, fun edge hedge ↦ ?_, rfl⟩
  obtain ⟨ψ, hother, hself⟩ := hH edge hedge
  exact ⟨f ∘ ψ, fun edge' hedge' hne ↦ (hP _).mpr (hother edge' hedge' hne),
    ⟨(hQ _).mpr hself.1, fun hp ↦ hself.2 ((hP _).mp hp)⟩⟩

private lemma condNrdSizes_subset_of_arity_equiv {A B D : Type*} (n : ℕ) (e : A ≃ B)
    {PA QA : Set (A → D)} {PB QB : Set (B → D)}
    (hP : ∀ x : B → D, x ∘ e ∈ PA ↔ x ∈ PB)
    (hQ : ∀ x : B → D, x ∘ e ∈ QA ↔ x ∈ QB) :
    condNrdSizes PA QA n ⊆ condNrdSizes PB QB n := by
  classical
  rintro _ ⟨H, hH, rfl⟩
  let emb : (A → Fin n) ↪ (B → Fin n) :=
    ⟨fun f ↦ f ∘ e.symm, fun _ _ hfg ↦ funext fun i ↦ by simpa using congr_fun hfg (e i)⟩
  refine ⟨⟨H.edges.map emb⟩, fun edge₂ hedge₂ ↦ ?_, Finset.card_map emb⟩
  obtain ⟨edge₁, hedge₁, rfl⟩ := Finset.mem_map.mp hedge₂
  obtain ⟨ψ, hother, hself⟩ := hH edge₁ hedge₁
  have hid : ∀ f : A → Fin n, (ψ ∘ emb f) ∘ e = ψ ∘ f := fun f ↦
    funext fun i ↦ congrArg ψ (congrArg f (e.symm_apply_apply i))
  refine ⟨ψ, fun edge₂' hedge₂' hne ↦ ?_,
    ⟨(hQ _).mp (by rw [hid]; exact hself.1),
      fun hp ↦ hself.2 (by rw [← hid]; exact (hP _).mpr hp)⟩⟩
  obtain ⟨edge₁', hedge₁', rfl⟩ := Finset.mem_map.mp hedge₂'
  exact (hP _).mp (by rw [hid]; exact hother edge₁' hedge₁' (fun heq ↦ hne (congrArg emb heq)))

/-- Pulling back predicates along a domain map `f : D₁ → D₂` cannot increase `condNrd`. -/
theorem condNrd_le_of_preimage {ι D₁ D₂ : Type*} [Finite ι]
    (f : D₁ → D₂) {P₁ Q₁ : Set (ι → D₁)} {P₂ Q₂ : Set (ι → D₂)}
    (hP : ∀ x : ι → D₁, f ∘ x ∈ P₂ ↔ x ∈ P₁)
    (hQ : ∀ x : ι → D₁, f ∘ x ∈ Q₂ ↔ x ∈ Q₁) (n : ℕ) :
    condNrd P₁ Q₁ n ≤ condNrd P₂ Q₂ n :=
  csSup_le_csSup (bddAbove_condNrdSizes P₂ Q₂ n) ⟨0, zero_mem_condNrdSizes P₁ Q₁ n⟩
    (condNrdSizes_subset_of_domain_map n f hP hQ)

/-- Pulling back a predicate along a domain map `f : D₁ → D₂` cannot increase `nrd`. -/
theorem nrd_le_of_preimage {ι D₁ D₂ : Type*} [Finite ι]
    (f : D₁ → D₂) {P₁ : Set (ι → D₁)} {P₂ : Set (ι → D₂)}
    (hP : ∀ x : ι → D₁, f ∘ x ∈ P₂ ↔ x ∈ P₁) (n : ℕ) :
    nrd P₁ n ≤ nrd P₂ n :=
  condNrd_le_of_preimage f hP (fun _ ↦ by simp) n

/-- Any `P`-non-redundant hypergraph on `Fin n` has at most `nrd P n` edges. -/
theorem le_nrd_of_fin {ι D : Type*} [Finite ι]
    {P : Set (ι → D)} {n : ℕ} {H : UniformHypergraph ι (Fin n)}
    (h : IsNonRedundant P H) : H.edges.card ≤ nrd P n :=
  le_condNrd_of_fin h

/-- Any `P`-non-redundant hypergraph on a finite vertex type `V` has at most
`nrd P (Fintype.card V)` edges. -/
theorem IsNonRedundant.card_le_nrd {ι D V : Type*} [Finite ι] [Fintype V]
    {P : Set (ι → D)} {H : UniformHypergraph ι V}
    (h : IsNonRedundant P H) : H.edges.card ≤ nrd P (Fintype.card V) :=
  IsCondNonRedundant.card_le_condNrd h

/-- Upper-bounding `nrd P n` by bounding every `P`-non-redundant hypergraph on `Fin n`. -/
theorem nrd_le_of_forall {ι D : Type*} {P : Set (ι → D)} {n k : ℕ}
    (hk : ∀ H : UniformHypergraph ι (Fin n), IsNonRedundant P H → H.edges.card ≤ k) :
    nrd P n ≤ k :=
  condNrd_le_of_forall hk

/-- There exists an extremal `P`-non-redundant hypergraph on `Fin n` attaining `nrd P n` edges. -/
theorem exists_isNonRedundant_card_eq_nrd {ι D : Type*} [Finite ι]
    (P : Set (ι → D)) (n : ℕ) :
    ∃ H : UniformHypergraph ι (Fin n), IsNonRedundant P H ∧ H.edges.card = nrd P n :=
  exists_isCondNonRedundant_card_eq_condNrd P Set.univ n

/-- Standard non-redundancy is monotone in the number of vertices when `D` is nonempty. -/
theorem nrd_mono_vertices {ι D : Type*} [Finite ι] [Nonempty D]
    (P : Set (ι → D)) {m n : ℕ} (hmn : m ≤ n) : nrd P m ≤ nrd P n :=
  condNrd_mono_vertices P Set.univ hmn

/-- Any `P`-non-redundant hypergraph on at most `n` vertices has at most `nrd P n` edges when `D`
is nonempty. -/
theorem IsNonRedundant.card_le_nrd_of_le {ι D V : Type*}
    [Finite ι] [Fintype V] [Nonempty D]
    {P : Set (ι → D)} {H : UniformHypergraph ι V} {n : ℕ}
    (h : IsNonRedundant P H) (hV : Fintype.card V ≤ n) : H.edges.card ≤ nrd P n :=
  IsCondNonRedundant.card_le_condNrd_of_le h hV

/-- Conditional non-redundancy is invariant under domain equivalences. -/
theorem condNrd_congr_domain {ι D₁ D₂ : Type*} (e : D₁ ≃ D₂)
    {P₁ Q₁ : Set (ι → D₁)} {P₂ Q₂ : Set (ι → D₂)}
    (hP : ∀ x : ι → D₁, e ∘ x ∈ P₂ ↔ x ∈ P₁)
    (hQ : ∀ x : ι → D₁, e ∘ x ∈ Q₂ ↔ x ∈ Q₁) (n : ℕ) :
    condNrd P₁ Q₁ n = condNrd P₂ Q₂ n := by
  have hid : ∀ y : ι → D₂, e ∘ (e.symm ∘ y) = y := fun _ ↦ funext fun _ ↦ by simp
  simp only [condNrd_def]
  exact congrArg sSup (Set.Subset.antisymm (condNrdSizes_subset_of_domain_map n e hP hQ)
    (condNrdSizes_subset_of_domain_map n e.symm
      (fun y ↦ by rw [← hP, hid]) (fun y ↦ by rw [← hQ, hid])))

/-- Conditional non-redundancy is invariant under transporting predicates along `e : D₁ ≃ D₂`. -/
theorem condNrd_equiv_domain {ι D₁ D₂ : Type*} (e : D₁ ≃ D₂)
    (P Q : Set (ι → D₁)) (n : ℕ) :
    condNrd ((fun x : ι → D₂ ↦ e.symm ∘ x) ⁻¹' P)
      ((fun x : ι → D₂ ↦ e.symm ∘ x) ⁻¹' Q) n = condNrd P Q n := by
  symm
  refine condNrd_congr_domain e (fun x ↦ ?_) (fun x ↦ ?_) n <;> simp [Function.comp_def]

/-- Conditional non-redundancy is invariant under arity equivalences `e : ι₁ ≃ ι₂`. -/
theorem condNrd_congr_arity {ι₁ ι₂ D : Type*} (e : ι₁ ≃ ι₂)
    {P₁ Q₁ : Set (ι₁ → D)} {P₂ Q₂ : Set (ι₂ → D)}
    (hP : ∀ x : ι₂ → D, x ∘ e ∈ P₁ ↔ x ∈ P₂)
    (hQ : ∀ x : ι₂ → D, x ∘ e ∈ Q₁ ↔ x ∈ Q₂) (n : ℕ) :
    condNrd P₁ Q₁ n = condNrd P₂ Q₂ n := by
  have hid : ∀ x : ι₁ → D, (x ∘ e.symm) ∘ e = x := fun _ ↦ funext fun _ ↦ by simp
  simp only [condNrd_def]
  exact congrArg sSup (Set.Subset.antisymm (condNrdSizes_subset_of_arity_equiv n e hP hQ)
    (condNrdSizes_subset_of_arity_equiv n e.symm
      (fun x ↦ by rw [← hP, hid]) (fun x ↦ by rw [← hQ, hid])))

/-- Conditional non-redundancy is invariant under reindexing coordinates by `e : ι₁ ≃ ι₂`. -/
theorem condNrd_equiv_arity {ι₁ ι₂ D : Type*} (e : ι₁ ≃ ι₂)
    (P Q : Set (ι₁ → D)) (n : ℕ) :
    condNrd ((fun x : ι₂ → D ↦ x ∘ e) ⁻¹' P)
      ((fun x : ι₂ → D ↦ x ∘ e) ⁻¹' Q) n = condNrd P Q n :=
  (condNrd_congr_arity e (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) n).symm

/-- Baseline linear lower bound: if `P` and `Q \ P` are nonempty, then
`n / Fintype.card ι ≤ condNrd P Q n` via vertex-disjoint hyperedges. -/
theorem div_card_le_condNrd {ι D : Type*} [Fintype ι]
    {P Q : Set (ι → D)} (hP : P.Nonempty) (hQP : (Q \ P).Nonempty) (n : ℕ) :
    n / Fintype.card ι ≤ condNrd P Q n := by
  classical
  set r := Fintype.card ι
  set k := n / r
  by_cases hr : r = 0
  · simp [k, hr]
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  have hk_mul : k * r ≤ n := Nat.div_mul_le_self n r
  let eι : Fin r ≃ ι := (Fintype.equivFin ι).symm
  let edge : Fin k → ι → Fin n := fun m i ↦
    ⟨m.val * r + (Fintype.equivFin ι i).val, by
      have hi := (Fintype.equivFin ι i).isLt
      have hm_mul : (m.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r m.isLt
      have hring : m.val * r + r = (m.val + 1) * r := (Nat.succ_mul m.val r).symm
      omega⟩
  have hedge_inj : Function.Injective edge := by
    intro m₁ m₂ h
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hr_pos
    have hval := congrArg Fin.val (congr_fun h i₀)
    simp only [edge] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr_pos (Nat.add_right_cancel hval))
  let H : UniformHypergraph ι (Fin n) := { edges := Finset.univ.image edge }
  have hcard : H.edges.card = k := by
    rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQP
  have hnr : IsCondNonRedundant P Q H := by
    intro e₀ he₀
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp he₀
    let ψ : Fin n → D := fun v ↦
      if v.val / r = m.val then q (eι ⟨v.val % r, Nat.mod_lt v.val hr_pos⟩)
      else p (eι ⟨v.val % r, Nat.mod_lt v.val hr_pos⟩)
    have hcomp_eq : ∀ m' : Fin k, ψ ∘ edge m' = if m' = m then q else p := by
      intro m'
      funext i
      have hi := (Fintype.equivFin ι i).isLt
      have hdiv : (edge m' i).val / r = m'.val := by
        simp only [edge]
        rw [Nat.mul_comm m'.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hi, add_zero]
      have hmod : (edge m' i).val % r = (Fintype.equivFin ι i).val := by
        simp only [edge]
        rw [Nat.mul_comm m'.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have heι_mod : eι ⟨(edge m' i).val % r, Nat.mod_lt _ hr_pos⟩ = i := by
        rw [show (⟨(edge m' i).val % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = Fintype.equivFin ι i
          from Fin.ext hmod]
        exact eι.apply_symm_apply i
      simp only [Function.comp_apply, ψ, hdiv, heι_mod]
      by_cases hm' : m' = m
      · subst hm'; simp
      · have hne_val : m'.val ≠ m.val := fun hv ↦ hm' (Fin.ext hv)
        simp [hm', hne_val]
    refine ⟨ψ, fun e' he' hne ↦ ?_, ?_⟩
    · obtain ⟨m', -, rfl⟩ := Finset.mem_image.mp he'
      rw [hcomp_eq m']
      split_ifs with h
      · exact absurd h (fun heq ↦ hne (congrArg edge heq))
      · exact hp
    · rw [hcomp_eq m]; simp [hq]
  exact hcard ▸ le_condNrd_of_fin hnr

/-- Baseline linear lower bound for standard non-redundancy: if `P` and `Set.univ \ P` are
nonempty, then `n / Fintype.card ι ≤ nrd P n`. -/
theorem div_card_le_nrd {ι D : Type*} [Fintype ι]
    {P : Set (ι → D)} (hP : P.Nonempty) (hPc : (Set.univ \ P).Nonempty) (n : ℕ) :
    n / Fintype.card ι ≤ nrd P n :=
  div_card_le_condNrd hP hPc n

/-- Triangle inequality for conditional non-redundancy: for `P ⊆ Q`,
`condNrd P R n ≤ condNrd P Q n + condNrd Q R n`. -/
theorem condNrd_triangle {ι D : Type*} [Finite ι]
    {P Q : Set (ι → D)} (R : Set (ι → D)) (hPQ : P ⊆ Q) (n : ℕ) :
    condNrd P R n ≤ condNrd P Q n + condNrd Q R n := by
  classical
  apply condNrd_le_of_forall
  intro H hH
  let E₁ : Finset (ι → Fin n) := H.edges.filter fun e ↦
    ∃ ψ : Fin n → D, (∀ e' ∈ H.edges, e' ≠ e → ψ ∘ e' ∈ P) ∧ ψ ∘ e ∈ Q \ P
  let H₁ : UniformHypergraph ι (Fin n) := { edges := E₁ }
  let H₂ : UniformHypergraph ι (Fin n) := { edges := H.edges \ E₁ }
  have hcard : H₁.edges.card + H₂.edges.card = H.edges.card := by
    rw [Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ H.edges)
  have hH₁ : IsCondNonRedundant P Q H₁ := fun e he ↦
    let ⟨heH, ψ, hother, hself⟩ := Finset.mem_filter.mp he
    ⟨ψ, fun e' he' hne ↦ hother e' (Finset.mem_filter.mp he').1 hne, hself⟩
  have hH₂ : IsCondNonRedundant Q R H₂ := fun e he ↦ by
    obtain ⟨heH, he_not_E₁⟩ := Finset.mem_sdiff.mp he
    obtain ⟨ψ, hother, hself⟩ := hH e heH
    refine ⟨ψ, fun e' he' hne ↦ hPQ (hother e' (Finset.mem_sdiff.mp he').1 hne),
      ⟨hself.1, fun hq ↦ he_not_E₁ (Finset.mem_filter.mpr ⟨heH, ψ, hother, ⟨hq, hself.2⟩⟩)⟩⟩
  exact hcard ▸ Nat.add_le_add (le_condNrd_of_fin hH₁) (le_condNrd_of_fin hH₂)

/-- Special case of the triangle inequality with `R = Set.univ`:
`nrd P n ≤ condNrd P Q n + nrd Q n` for `P ⊆ Q`. -/
theorem nrd_le_condNrd_add_nrd {ι D : Type*} [Finite ι]
    {P Q : Set (ι → D)} (hPQ : P ⊆ Q) (n : ℕ) :
    nrd P n ≤ condNrd P Q n + nrd Q n :=
  condNrd_triangle Set.univ hPQ n

/-! ### Coordinate Projections and Substructures -/

/-- Restricts an `ι`-tuple `x : ι → X` to the coordinates in `I : Finset ι`. -/
@[expose] def projTuple {ι X : Type*} (I : Finset ι) (x : ι → X) : I → X := fun i ↦ x i.1

/-- Definitional unfolding of `projTuple`. -/
theorem projTuple_def {ι X : Type*} (I : Finset ι) (x : ι → X) :
    projTuple I x = fun i : I ↦ x i.1 := rfl

/-- Evaluation of `projTuple` at an index `i : I`. -/
@[simp]
theorem projTuple_apply {ι X : Type*} (I : Finset ι) (x : ι → X) (i : I) :
    projTuple I x i = x i.1 := rfl

/-- The coordinate projection `projPred I P` of `P : Set (ι → D)` onto `I : Finset ι`. -/
@[expose] def projPred {ι D : Type*} (I : Finset ι) (P : Set (ι → D)) : Set (I → D) :=
  projTuple I '' P

/-- Definitional unfolding of `projPred`. -/
theorem projPred_def {ι D : Type*} (I : Finset ι) (P : Set (ι → D)) :
    projPred I P = projTuple I '' P := rfl

/-- Membership characterization for `projPred`. -/
@[simp]
theorem mem_projPred_iff {ι D : Type*} {I : Finset ι} {P : Set (ι → D)} {y : I → D} :
    y ∈ projPred I P ↔ ∃ x ∈ P, projTuple I x = y := Iff.rfl

/-- Every tuple `x ∈ P` projects to `projTuple I x ∈ projPred I P`. -/
theorem projTuple_mem_projPred {ι D : Type*} {I : Finset ι} {P : Set (ι → D)}
    {x : ι → D} (hx : x ∈ P) : projTuple I x ∈ projPred I P := ⟨x, hx, rfl⟩

/-- Projects a `PartiteHypergraph ι V` onto the subset of parts `I : Finset ι`. -/
@[expose] noncomputable def PartiteHypergraph.proj {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (I : Finset ι) : PartiteHypergraph I (fun i ↦ V i.1) := by
  classical exact { edges := H.edges.image (fun e i ↦ e i.1) }

/-- Definitional unfolding of `PartiteHypergraph.proj`. -/
theorem PartiteHypergraph.proj_edges {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (I : Finset ι) [DecidableEq ((i : I) → V i.1)] :
    (H.proj I).edges = H.edges.image (fun (e : (i : ι) → V i) (i : I) ↦ e i.1) := by
  ext e; simp [PartiteHypergraph.proj]

/-- Membership characterization for edges of `PartiteHypergraph.proj`. -/
@[simp]
theorem PartiteHypergraph.mem_proj_edges {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (I : Finset ι) (e : (i : I) → V i.1) :
    e ∈ (H.proj I).edges ↔ ∃ e' ∈ H.edges, (fun i : I ↦ e' i.1) = e := by
  classical unfold PartiteHypergraph.proj; exact Finset.mem_image

/-- Projecting a partite hypergraph onto `I` does not increase the number of edges. -/
theorem PartiteHypergraph.card_proj_edges_le {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (I : Finset ι) :
    (H.proj I).edges.card ≤ H.edges.card := by
  classical unfold PartiteHypergraph.proj; exact Finset.card_image_le

/-- Projects a `UniformHypergraph ι V` onto the subset of coordinates `I : Finset ι`. -/
@[expose] noncomputable def UniformHypergraph.projUniform {ι V : Type*}
    (H : UniformHypergraph ι V) (I : Finset ι) : UniformHypergraph I V := by
  classical exact { edges := H.edges.image (projTuple I) }

/-- Definitional unfolding of `UniformHypergraph.projUniform`. -/
theorem UniformHypergraph.projUniform_edges {ι V : Type*}
    (H : UniformHypergraph ι V) (I : Finset ι) [DecidableEq (I → V)] :
    (H.projUniform I).edges = H.edges.image (projTuple I) := by
  ext e; simp [UniformHypergraph.projUniform]

/-- Membership characterization for edges of `UniformHypergraph.projUniform`. -/
@[simp]
theorem UniformHypergraph.mem_projUniform_edges {ι V : Type*}
    (H : UniformHypergraph ι V) (I : Finset ι) (e : I → V) :
    e ∈ (H.projUniform I).edges ↔ ∃ e' ∈ H.edges, projTuple I e' = e := by
  classical unfold UniformHypergraph.projUniform; exact Finset.mem_image

/-- Projecting a uniform hypergraph onto `I` does not increase the number of edges. -/
theorem UniformHypergraph.card_projUniform_edges_le {ι V : Type*}
    (H : UniformHypergraph ι V) (I : Finset ι) :
    (H.projUniform I).edges.card ≤ H.edges.card := by
  classical unfold UniformHypergraph.projUniform; exact Finset.card_image_le

/-- Monotonicity of conditional non-redundancy under nested coordinate projections: if `I ⊆ J` and
`projTuple I` separates `P` from `Q \ P`, then
`condNrd (projPred J P) (projPred J Q) n ≤ condNrd (projPred I P) (projPred I Q) n`. -/
theorem condNrd_projPred_le_of_subset {ι D : Type*}
    {P Q : Set (ι → D)} {I J : Finset ι} (hIJ : I ⊆ J)
    (hsep : ∀ x ∈ P, ∀ y ∈ Q \ P, projTuple I x ≠ projTuple I y) (n : ℕ) :
    condNrd (projPred J P) (projPred J Q) n ≤ condNrd (projPred I P) (projPred I Q) n := by
  classical
  apply condNrd_le_of_forall
  intro H_J hH_J
  let resV : (J → Fin n) → (I → Fin n) := fun e i ↦ e ⟨i.1, hIJ i.2⟩
  let resD : (J → D) → (I → D) := fun z i ↦ z ⟨i.1, hIJ i.2⟩
  have hres_P : ∀ z ∈ projPred J P, resD z ∈ projPred I P := by
    rintro z ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hres_QP : ∀ z ∈ projPred J Q \ projPred J P, resD z ∈ projPred I Q \ projPred I P := by
    rintro z ⟨⟨y, hyQ, rfl⟩, hy_not_P⟩
    exact ⟨⟨y, hyQ, rfl⟩, fun ⟨x, hxP, hxy⟩ ↦
      hsep x hxP y ⟨hyQ, fun hyP ↦ hy_not_P ⟨y, hyP, rfl⟩⟩ hxy⟩
  have hinj : Set.InjOn resV H_J.edges := fun e₁ he₁ e₂ he₂ heq ↦ by_contra fun hne ↦ by
    obtain ⟨ψ, hother, hself⟩ := hH_J e₁ he₁
    have h₁ : ψ ∘ resV e₁ ∈ projPred I Q \ projPred I P := hres_QP (ψ ∘ e₁) hself
    rw [heq] at h₁
    exact h₁.2 (hres_P (ψ ∘ e₂) (hother e₂ he₂ (Ne.symm hne)))
  let H_I : UniformHypergraph I (Fin n) := { edges := H_J.edges.image resV }
  have hcard : H_I.edges.card = H_J.edges.card := Finset.card_image_of_injOn hinj
  have hnr : IsCondNonRedundant (projPred I P) (projPred I Q) H_I := fun e_I he_I ↦ by
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he_I
    obtain ⟨ψ, hother, hself⟩ := hH_J e₁ he₁
    refine ⟨ψ, fun e_I' he_I' hne ↦ ?_, hres_QP (ψ ∘ e₁) hself⟩
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he_I'
    exact hres_P (ψ ∘ e₂) (hother e₂ he₂ (fun heq ↦ hne (congrArg resV heq)))
  exact hcard ▸ le_condNrd_of_fin hnr

/-- `P | Q` is an `I`-substructure of `R | S` if there exist witnessing maps
`g j : (I j → D₁) → D₂` sending `P` into `R` and `Q \ P` into `S \ R`. -/
@[expose] def IsSubstructure {ι₁ ι₂ D₁ D₂ : Type*}
    (P Q : Set (ι₁ → D₁)) (R S : Set (ι₂ → D₂)) (I : ι₂ → Finset ι₁) : Prop :=
  ∃ g : (j : ι₂) → (I j → D₁) → D₂,
    (∀ x ∈ P, (fun j ↦ g j (projTuple (I j) x)) ∈ R) ∧
    (∀ x ∈ Q \ P, (fun j ↦ g j (projTuple (I j) x)) ∈ S \ R)

/-- Definitional unfolding of `IsSubstructure`. -/
theorem isSubstructure_def {ι₁ ι₂ D₁ D₂ : Type*}
    (P Q : Set (ι₁ → D₁)) (R S : Set (ι₂ → D₂)) (I : ι₂ → Finset ι₁) :
    IsSubstructure P Q R S I ↔
      ∃ g : (j : ι₂) → (I j → D₁) → D₂,
        (∀ x ∈ P, (fun j ↦ g j (projTuple (I j) x)) ∈ R) ∧
        (∀ x ∈ Q \ P, (fun j ↦ g j (projTuple (I j) x)) ∈ S \ R) := Iff.rfl

/-- Functional characterization of `I`-substructures: for `P ⊆ Q`, `R ⊆ S`, and nonempty `D₂`,
`IsSubstructure P Q R S I` holds iff there exists `f : Q → S` mapping `P` into `R` and `Q \ P`
outside `R` whose `j`-th output coordinate is constant on every fiber of `projTuple (I j)`
in `Q`. -/
theorem isSubstructure_iff_exists_map {ι₁ ι₂ D₁ D₂ : Type*} [Nonempty D₂]
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} (hPQ : P ⊆ Q) (hRS : R ⊆ S)
    (I : ι₂ → Finset ι₁) :
    IsSubstructure P Q R S I ↔
      ∃ f : Q → S,
        (∀ x : Q, x.1 ∈ P → (f x).1 ∈ R) ∧
        (∀ x : Q, x.1 ∉ P → (f x).1 ∉ R) ∧
        (∀ (j : ι₂) (x y : Q),
          projTuple (I j) x.1 = projTuple (I j) y.1 → (f x).1 j = (f y).1 j) := by
  classical
  constructor
  · rintro ⟨g, hP, hQP⟩
    have hS : ∀ x : Q, (fun j ↦ g j (projTuple (I j) x.1)) ∈ S := fun x ↦
      if hx : x.1 ∈ P then hRS (hP x.1 hx) else (hQP x.1 ⟨x.2, hx⟩).1
    exact ⟨fun x ↦ ⟨fun j ↦ g j (projTuple (I j) x.1), hS x⟩,
      fun x hx ↦ hP x.1 hx, fun x hx ↦ (hQP x.1 ⟨x.2, hx⟩).2, fun j _ _ hproj ↦ by simp [hproj]⟩
  · rintro ⟨f, hfP, hfnotP, hfiber⟩
    let g : (j : ι₂) → (I j → D₁) → D₂ := fun j u ↦
      if hu : ∃ x : Q, projTuple (I j) x.1 = u then (f hu.choose).1 j
      else Classical.arbitrary D₂
    have hg_eq : ∀ (x : Q) (j : ι₂), g j (projTuple (I j) x.1) = (f x).1 j := fun x j ↦ by
      dsimp only [g]
      split_ifs with hx
      · exact hfiber j hx.choose x hx.choose_spec
      · exact absurd ⟨x, rfl⟩ hx
    exact ⟨g, fun x hx ↦ (funext (hg_eq ⟨x, hPQ hx⟩)) ▸ hfP ⟨x, hPQ hx⟩ hx,
      fun x hx ↦ (funext (hg_eq ⟨x, hx.1⟩)) ▸ ⟨(f ⟨x, hx.1⟩).2, hfnotP ⟨x, hx.1⟩ hx.2⟩⟩

/-- When `Q = Set.univ` and `ι₁` is finite, fiber agreement reduces to invariance under
single-coordinate changes outside `I j`. -/
theorem isSubstructure_univ_iff_single_coord {ι₁ ι₂ D₁ D₂ : Type*}
    [Finite ι₁] [Nonempty D₂]
    {P : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} (hRS : R ⊆ S) (I : ι₂ → Finset ι₁) :
    IsSubstructure P Set.univ R S I ↔
      ∃ f : (ι₁ → D₁) → S, (∀ x ∈ P, (f x).1 ∈ R) ∧ (∀ x ∉ P, (f x).1 ∉ R) ∧
        (∀ (i : ι₁) (j : ι₂) (x y : ι₁ → D₁),
          i ∉ I j → (∀ k, k ≠ i → x k = y k) → (f x).1 j = (f y).1 j) := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι₁
  rw [isSubstructure_iff_exists_map (Set.subset_univ P) hRS I]
  constructor
  · rintro ⟨f₀, hfP, hfnotP, hfiber⟩
    exact ⟨fun x ↦ f₀ ⟨x, Set.mem_univ x⟩, fun x hx ↦ hfP ⟨x, Set.mem_univ x⟩ hx,
      fun x hx ↦ hfnotP ⟨x, Set.mem_univ x⟩ hx, fun i j x y hi hdiff ↦
        hfiber j ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩
          (funext fun idx ↦ hdiff idx.1 (fun heq ↦ hi (heq ▸ idx.2)))⟩
  · rintro ⟨f, hfP, hfnotP, hsingle⟩
    have haux : ∀ (m : ℕ) (j : ι₂) (z y : ι₁ → D₁),
        (Finset.univ.filter (fun idx : Fin k ↦ z (e.symm idx) ≠ y (e.symm idx))).card = m →
        projTuple (I j) z = projTuple (I j) y → (f z).1 j = (f y).1 j := by
      intro m
      induction m with
      | zero =>
        intro j z y hcard _
        have hzy : z = y := funext fun i ↦ by_contra fun hne ↦
          Finset.notMem_empty (e i) (Finset.card_eq_zero.mp hcard ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ (e i), by simpa using hne⟩)
        rw [hzy]
      | succ m ih =>
        intro j z y hcard hproj_z
        obtain ⟨idx, hidx_mem⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos m)
        let i : ι₁ := e.symm idx
        have hi_ne : z i ≠ y i := (Finset.mem_filter.mp hidx_mem).2
        have hi_not_I : i ∉ I j := fun hiI ↦ hi_ne (congr_fun hproj_z ⟨i, hiI⟩)
        let z' : ι₁ → D₁ := Function.update z i (y i)
        have hproj_z' : projTuple (I j) z' = projTuple (I j) y := funext fun r ↦ by
          have hr_ne : r.1 ≠ i := fun heq ↦ hi_not_I (heq ▸ r.2)
          simpa [projTuple_apply, z', hr_ne] using congr_fun hproj_z r
        have hfilter_eq :
            Finset.univ.filter (fun idx' : Fin k ↦ z' (e.symm idx') ≠ y (e.symm idx')) =
              (Finset.univ.filter (fun idx' : Fin k ↦ z (e.symm idx') ≠ y (e.symm idx'))).erase
                idx := by
          ext idx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, z', i]
          by_cases h : idx' = idx
          · subst h; simp
          · have hne_symm : e.symm idx' ≠ e.symm idx := fun heq ↦ h (e.symm.injective heq)
            simp [h, hne_symm]
        have hcard' :
            (Finset.univ.filter (fun idx' : Fin k ↦ z' (e.symm idx') ≠ y (e.symm idx'))).card =
              m := by
          rw [hfilter_eq, Finset.card_erase_of_mem hidx_mem, hcard, Nat.add_sub_cancel]
        exact (hsingle i j z z' hi_not_I fun r hr ↦ by simp [z', hr]).trans
          (ih j z' y hcard' hproj_z')
    exact ⟨fun x ↦ f x.1, fun x hx ↦ hfP x.1 hx, fun x hx ↦ hfnotP x.1 hx,
      fun j x y hproj ↦ haux _ j x.1 y.1 rfl hproj⟩

/-! ### Appendix A: SAT Encoding of Substructures -/

private lemma sat_witness_iff_map {Q : Type*} {ι₂ D₂ : Type*} {S : Set (ι₂ → D₂)}
    {P : Set Q} {R : Set (ι₂ → D₂)}
    (locX : (Q → ι₂ → D₂ → Bool) → Prop) (locF : (Q → S) → Prop)
    (h1 : ∀ (x : Q → ι₂ → D₂ → Bool) (y : Q → S → Bool),
      (∀ (q : Q) (q' : S) (j : ι₂) (d : D₂), y q q' = true → (x q j d = true ↔ d = q'.1 j)) →
      locX x → ∀ f : Q → S, (∀ q : Q, y q (f q) = true) → locF f)
    (h2 : ∀ f : Q → S, locF f → ∀ x : Q → ι₂ → D₂ → Bool,
      (∀ q j d, x q j d = true ↔ d = (f q).1 j) → locX x) :
    (∃ (x : Q → ι₂ → D₂ → Bool) (y : Q → S → Bool),
      (∀ q : Q, ∃ q' : S, y q q' = true) ∧
      (∀ (q : Q) (q' : S) (j : ι₂) (d : D₂), y q q' = true → (x q j d = true ↔ d = q'.1 j)) ∧
      (∀ (q : Q) (q' : S), y q q' = true → (q ∈ P ↔ q'.1 ∈ R)) ∧
      locX x) ↔
    (∃ f : Q → S,
      (∀ q : Q, q ∈ P → (f q).1 ∈ R) ∧
      (∀ q : Q, q ∉ P → (f q).1 ∉ R) ∧
      locF f) := by
  classical
  constructor
  · rintro ⟨x, y, hcov, hlink, hmem, hloc⟩
    let f : Q → S := fun q ↦ (hcov q).choose
    have hf : ∀ q : Q, y q (f q) = true := fun q ↦ (hcov q).choose_spec
    exact ⟨f, fun q hqP ↦ (hmem q (f q) (hf q)).mp hqP,
      fun q hqnotP hR ↦ hqnotP ((hmem q (f q) (hf q)).mpr hR), h1 x y hlink hloc f hf⟩
  · rintro ⟨f, hfP, hfnotP, hloc⟩
    let x : Q → ι₂ → D₂ → Bool := fun q j d ↦ decide (d = (f q).1 j)
    let y : Q → S → Bool := fun q q' ↦ decide (q' = f q)
    refine ⟨x, y, fun q ↦ ⟨f q, by simp [y]⟩, ?_, ?_,
      h2 f hloc x (fun q j d ↦ by simp [x])⟩
    · intro q q' j d hy; obtain rfl := of_decide_eq_true hy; simp [x]
    · intro q q' hy; obtain rfl := of_decide_eq_true hy
      exact ⟨hfP q, fun hR ↦ by_contra fun hnotP ↦ hfnotP q hnotP hR⟩

/-- Propositional SAT encoding of the `I`-substructure condition between `P | Q` and `R | S`
using indicator variables `x q j d` (whether `Σ(q)_j = d`) and `y q q'` (whether `Σ(q) = q'`),
with fiber locality across `projTuple (I j)`. -/
@[expose] def SatSubstructureEncoding {ι₁ ι₂ D₁ D₂ : Type*}
    (P Q : Set (ι₁ → D₁)) (R S : Set (ι₂ → D₂)) (I : ι₂ → Finset ι₁)
    (x : Q → ι₂ → D₂ → Bool) (y : Q → S → Bool) : Prop :=
  (∀ q : Q, ∃ q' : S, y q q' = true) ∧
  (∀ (q : Q) (q' : S) (j : ι₂) (d : D₂), y q q' = true → (x q j d = true ↔ d = q'.1 j)) ∧
  (∀ (q : Q) (q' : S), y q q' = true → (q.1 ∈ P ↔ q'.1 ∈ R)) ∧
  (∀ (j : ι₂) (q₁ q₂ : Q) (d : D₂),
    projTuple (I j) q₁.1 = projTuple (I j) q₂.1 → x q₁ j d = x q₂ j d)

/-- Definitional unfolding of `SatSubstructureEncoding`. -/
theorem satSubstructureEncoding_def {ι₁ ι₂ D₁ D₂ : Type*}
    (P Q : Set (ι₁ → D₁)) (R S : Set (ι₂ → D₂)) (I : ι₂ → Finset ι₁)
    (x : Q → ι₂ → D₂ → Bool) (y : Q → S → Bool) :
    SatSubstructureEncoding P Q R S I x y ↔
      (∀ q : Q, ∃ q' : S, y q q' = true) ∧
      (∀ (q : Q) (q' : S) (j : ι₂) (d : D₂), y q q' = true → (x q j d = true ↔ d = q'.1 j)) ∧
      (∀ (q : Q) (q' : S), y q q' = true → (q.1 ∈ P ↔ q'.1 ∈ R)) ∧
      (∀ (j : ι₂) (q₁ q₂ : Q) (d : D₂),
        projTuple (I j) q₁.1 = projTuple (I j) q₂.1 → x q₁ j d = x q₂ j d) := Iff.rfl

/-- Satisfiability of `SatSubstructureEncoding P Q R S I` is equivalent to
`IsSubstructure P Q R S I` for `P ⊆ Q`, `R ⊆ S`, and nonempty `D₂`. -/
theorem satSubstructureEncoding_iff_isSubstructure {ι₁ ι₂ D₁ D₂ : Type*} [Nonempty D₂]
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} (hPQ : P ⊆ Q) (hRS : R ⊆ S)
    (I : ι₂ → Finset ι₁) :
    (∃ (x : Q → ι₂ → D₂ → Bool) (y : Q → S → Bool),
      SatSubstructureEncoding P Q R S I x y) ↔ IsSubstructure P Q R S I := by
  rw [isSubstructure_iff_exists_map hPQ hRS I]
  simpa only [SatSubstructureEncoding, Set.mem_ofPred_eq] using
    (sat_witness_iff_map (P := {q : Q | q.1 ∈ P}) (R := R)
      (fun x ↦ ∀ (j : ι₂) (q₁ q₂ : Q) (d : D₂),
        projTuple (I j) q₁.1 = projTuple (I j) q₂.1 → x q₁ j d = x q₂ j d)
      (fun f ↦ ∀ (j : ι₂) (q₁ q₂ : Q),
        projTuple (I j) q₁.1 = projTuple (I j) q₂.1 → (f q₁).1 j = (f q₂).1 j)
      (fun x y hlink hloc f hf j q₁ q₂ hproj ↦ (hlink q₂ (f q₂) j _ (hf q₂)).mp
        ((hloc j q₁ q₂ _ hproj).symm.trans ((hlink q₁ (f q₁) j _ (hf q₁)).mpr rfl)))
      (fun f hfiber x hx j q₁ q₂ d hproj ↦ Bool.eq_iff_iff.mpr <|
        (hx q₁ j d).trans ((hfiber j q₁ q₂ hproj) ▸ (hx q₂ j d).symm)))

/-- Single-coordinate SAT encoding for total source domain `Q = Set.univ`, where locality requires
`x q₁ j d = x q₂ j d` whenever `q₁` and `q₂` differ only at `i ∉ I j`. -/
@[expose] def SatSubstructureSingleCoordEncoding {ι₁ ι₂ D₁ D₂ : Type*}
    (P : Set (ι₁ → D₁)) (R S : Set (ι₂ → D₂)) (I : ι₂ → Finset ι₁)
    (x : (ι₁ → D₁) → ι₂ → D₂ → Bool) (y : (ι₁ → D₁) → S → Bool) : Prop :=
  (∀ q : ι₁ → D₁, ∃ q' : S, y q q' = true) ∧
  (∀ (q : ι₁ → D₁) (q' : S) (j : ι₂) (d : D₂),
    y q q' = true → (x q j d = true ↔ d = q'.1 j)) ∧
  (∀ (q : ι₁ → D₁) (q' : S), y q q' = true → (q ∈ P ↔ q'.1 ∈ R)) ∧
  (∀ (i : ι₁) (j : ι₂) (q₁ q₂ : ι₁ → D₁) (d : D₂),
    i ∉ I j → (∀ k, k ≠ i → q₁ k = q₂ k) → x q₁ j d = x q₂ j d)

/-- Definitional unfolding of `SatSubstructureSingleCoordEncoding`. -/
theorem satSubstructureSingleCoordEncoding_def {ι₁ ι₂ D₁ D₂ : Type*}
    (P : Set (ι₁ → D₁)) (R S : Set (ι₂ → D₂)) (I : ι₂ → Finset ι₁)
    (x : (ι₁ → D₁) → ι₂ → D₂ → Bool) (y : (ι₁ → D₁) → S → Bool) :
    SatSubstructureSingleCoordEncoding P R S I x y ↔
      (∀ q : ι₁ → D₁, ∃ q' : S, y q q' = true) ∧
      (∀ (q : ι₁ → D₁) (q' : S) (j : ι₂) (d : D₂),
        y q q' = true → (x q j d = true ↔ d = q'.1 j)) ∧
      (∀ (q : ι₁ → D₁) (q' : S), y q q' = true → (q ∈ P ↔ q'.1 ∈ R)) ∧
      (∀ (i : ι₁) (j : ι₂) (q₁ q₂ : ι₁ → D₁) (d : D₂),
        i ∉ I j → (∀ k, k ≠ i → q₁ k = q₂ k) → x q₁ j d = x q₂ j d) := Iff.rfl

/-- Satisfiability of `SatSubstructureSingleCoordEncoding P R S I` is equivalent to
`IsSubstructure P Set.univ R S I` for finite `ι₁`, `R ⊆ S`, and nonempty `D₂`. -/
theorem satSubstructureSingleCoord_iff_isSubstructure {ι₁ ι₂ D₁ D₂ : Type*}
    [Finite ι₁] [Nonempty D₂]
    {P : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} (hRS : R ⊆ S)
    (I : ι₂ → Finset ι₁) :
    (∃ (x : (ι₁ → D₁) → ι₂ → D₂ → Bool) (y : (ι₁ → D₁) → S → Bool),
      SatSubstructureSingleCoordEncoding P R S I x y) ↔
      IsSubstructure P Set.univ R S I := by
  rw [isSubstructure_univ_iff_single_coord hRS I]
  simpa only [SatSubstructureSingleCoordEncoding] using
    (sat_witness_iff_map (P := P) (R := R)
      (fun x ↦ ∀ (i : ι₁) (j : ι₂) (q₁ q₂ : ι₁ → D₁) (d : D₂),
        i ∉ I j → (∀ k, k ≠ i → q₁ k = q₂ k) → x q₁ j d = x q₂ j d)
      (fun f ↦ ∀ (i : ι₁) (j : ι₂) (q₁ q₂ : ι₁ → D₁),
        i ∉ I j → (∀ k, k ≠ i → q₁ k = q₂ k) → (f q₁).1 j = (f q₂).1 j)
      (fun x y hlink hloc f hf i j q₁ q₂ hi hdiff ↦ (hlink q₂ (f q₂) j _ (hf q₂)).mp
        ((hloc i j q₁ q₂ _ hi hdiff).symm.trans ((hlink q₁ (f q₁) j _ (hf q₁)).mpr rfl)))
      (fun f hsingle x hx i j q₁ q₂ d hi hdiff ↦ Bool.eq_iff_iff.mpr <|
        (hx q₁ j d).trans ((hsingle i j q₁ q₂ hi hdiff) ▸ (hx q₂ j d).symm)))

end Papers.arxiv_2605_19055
