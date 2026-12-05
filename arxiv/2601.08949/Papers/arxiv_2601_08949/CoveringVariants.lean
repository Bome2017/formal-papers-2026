module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Corrigendum for Han's
   Corrigendum", arXiv:2601.08949 (v2), https://arxiv.org/abs/2601.08949. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Digital.Continuity
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.Digital.LocalIsomorphism
public import Mathlib.Tactic.TFAE

/-!
# Digital Covering Maps, Local Isomorphism Variants, and Path Lifting

Formalization of Sections 2 and 3 of Laurence Boxer's *Corrigendum for Han's Corrigendum*
(`arXiv:2601.08949v2`), developed directly on the canonical simple-graph digital topology carriers
of `PaperLib.Topology.Digital`.

## Main declarations

* **Grid adjacency numbers & Rosenfeld continuity** (Sections 2.1–2.2):
  `digitalAdjacencyNum_low_dim`, `digitalGridGraph_low_dim_degree`,
  `digitalContinuous_iff_image_connected`, `digitalContinuous_iff_adj`,
  `digitalContinuous_iff_image_digitalNeighborhood_one`, `isDigitalIso_iff`.
* **Local isomorphism & covering map variants** (Definitions 2.3, 2.4, 2.5, 2.8, 3.1, 3.5):
  `IsDigitalCoveringMap`, `IsPLDigitalIso`, `isPLDigitalIso_iff_exists_isDigitalIso`,
  `IsWLDigitalIso`, `IsHanPseudoCoveringMap`, `IsPakdamanPseudoCoveringMap`, together with
  `_def` and `_iff` characterization lemmas.
* **Digital path lifting & unique path lifting** (Section 3):
  `IsDigitalPathLift`, `HasUniquePathLifting`, `hasUniquePathLifting_iff`.
* **Equivalence and implication theorems** (Proposition 2.6, Theorem 2.7, Theorem 3.2, Theorem 3.4):
  `isPLDigitalIso_of_isLocalDigitalIso`, `isDigitalCoveringMap_iff_isLocalDigitalIso`,
  `IsHanPseudoCoveringMap.isDigitalCoveringMap`, `hasUniquePathLifting_of_isLocalDigitalIso`,
  `isLocalDigitalIso_of_isWLDigitalIso_of_hasUniquePathLifting`, `digitalCoveringMap_tfae`,
  `isDigitalCoveringMap_iff_isWLDigitalIso_and_hasUniquePathLifting`,
  `IsDigitalCoveringMap.isPakdamanPseudoCoveringMap`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.08949v2`):
* Section 2.1 (low-dimensional $c_u$-adjacency numbers): `digitalAdjacencyNum_low_dim`,
  `digitalGridGraph_low_dim_degree`.
* Definition 2.1 (`\label{continuous}`), Theorem 2.2 (`\label{continuityPreserveAdj}`), and
  digital isomorphism characterization (`main.tex` lines 219–222):
  `digitalContinuous_iff_image_connected`, `digitalContinuous_iff_adj`,
  `digitalContinuous_iff_image_digitalNeighborhood_one`, `isDigitalIso_iff`.
* Definition 2.3 (`\label{coveringDef}`): `IsDigitalCoveringMap`.
* Definition 2.4 (`\label{PL-iso}`): `IsPLDigitalIso`, `isPLDigitalIso_iff_exists_isDigitalIso`.
* Definition 2.5 (`\label{localIso}`): `SimpleGraph.IsLocalDigitalIso`.
* Proposition 2.6 (`\label{localPLequiv}`): `isPLDigitalIso_of_isLocalDigitalIso`.
* Theorem 2.7 (`\label{PakZakEquiv}`): `isDigitalCoveringMap_iff_isLocalDigitalIso`.
* Definition 2.8 (`\label{WL-iso}`): `IsWLDigitalIso`.
* Definition 3.1 (`\label{HanPseudocover}`): `IsHanPseudoCoveringMap`.
* Theorem 3.2 (`\label{pseudoCoverIsCover}`): `IsHanPseudoCoveringMap.isDigitalCoveringMap`.
* Section 3 (digital path lifting & unique path lifting): `IsDigitalPathLift`,
  `HasUniquePathLifting`, `hasUniquePathLifting_iff`.
* Theorem 3.4 (`\label{coverEquivs}`): `digitalCoveringMap_tfae`,
  `isDigitalCoveringMap_iff_isWLDigitalIso_and_hasUniquePathLifting`.
* Definition 3.5 (`\label{PakPseudocovering}`): `IsPakdamanPseudoCoveringMap`,
  `IsDigitalCoveringMap.isPakdamanPseudoCoveringMap`.

## Formalization notes

None in Sections 2–3 (typographical index slips at lines 175, 324, and 404 of `main.tex` are
resolved cleanly in the formal definitions, and `IsPakdamanPseudoCoveringMap` indexes the full
fiber `p ⁻¹' {b}` matching Pakdaman's definition so an empty or partial index set cannot satisfy
the inclusion trivially; see `Papers/arxiv_2601_08949/README.md` for Section 4).
-/

public section

namespace Papers.arxiv_2601_08949

open SimpleGraph SimpleGraph.Digital

/-! ### 1. Low-Dimensional Grid Adjacencies and Rosenfeld Continuity (Sections 2.1–2.2) -/

section GridAndContinuity

/-- Exact low-dimensional $c_u$-adjacency counts in $\mathbb{Z}^1$, $\mathbb{Z}^2$, and
$\mathbb{Z}^3$: $k(1,1)=2$, $k(1,2)=4$, $k(2,2)=8$, $k(1,3)=6$, $k(2,3)=18$, and $k(3,3)=26$. -/
theorem digitalAdjacencyNum_low_dim :
    digitalAdjacencyNum 1 1 = 2 ∧
      digitalAdjacencyNum 1 2 = 4 ∧
      digitalAdjacencyNum 2 2 = 8 ∧
      digitalAdjacencyNum 1 3 = 6 ∧
      digitalAdjacencyNum 2 3 = 18 ∧
      digitalAdjacencyNum 3 3 = 26 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Vertex degrees of the standard low-dimensional digital grid graphs `digitalGridGraph n u` in
$\mathbb{Z}^1$, $\mathbb{Z}^2$, and $\mathbb{Z}^3$: `2` for $c_1$ in $\mathbb{Z}^1$, `4` and `8`
for $c_1, c_2$ in $\mathbb{Z}^2$, and `6`, `18`, `26` for $c_1, c_2, c_3$ in $\mathbb{Z}^3$. -/
theorem digitalGridGraph_low_dim_degree (x₁ : Fin 1 → ℤ) (x₂ : Fin 2 → ℤ) (x₃ : Fin 3 → ℤ) :
    (digitalGridGraph 1 1).degree x₁ = 2 ∧
      (digitalGridGraph 2 1).degree x₂ = 4 ∧
      (digitalGridGraph 2 2).degree x₂ = 8 ∧
      (digitalGridGraph 3 1).degree x₃ = 6 ∧
      (digitalGridGraph 3 2).degree x₃ = 18 ∧
      (digitalGridGraph 3 3).degree x₃ = 26 := by
  simp only [SimpleGraph.digitalGridGraph_degree]
  exact digitalAdjacencyNum_low_dim

/-- Rosenfeld's connected-image characterization of digital continuity (Definition 2.1 and
Theorem 2.2): `f : V → W` is digitally `(G₁, G₂)`-continuous if and only if `f '' A` induces a
connected subgraph of `G₂` for every induced-connected subset `A ⊆ V`. -/
theorem digitalContinuous_iff_image_connected {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔
      ∀ A : Set V, (G₁.induce A).Connected → (G₂.induce (f '' A)).Connected :=
  SimpleGraph.digitalContinuous_iff_image_connected

/-- Adjacency-or-equality characterization of digital continuity (Theorem 2.2,
`\label{continuityPreserveAdj}`): `f : V → W` is digitally `(G₁, G₂)`-continuous if and only if
`G₁.Adj x y` implies `f x = f y ∨ G₂.Adj (f x) (f y)`. -/
theorem digitalContinuous_iff_adj {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔ ∀ ⦃x y : V⦄, G₁.Adj x y → f x = f y ∨ G₂.Adj (f x) (f y) :=
  SimpleGraph.digitalContinuous_iff

/-- Unit-neighborhood characterization of digital continuity (Theorem 2.2): `f : V → W` is
digitally `(G₁, G₂)`-continuous if and only if `f '' G₁.digitalNeighborhood x 1` is contained in
`G₂.digitalNeighborhood (f x) 1` for every `x : V`. -/
theorem digitalContinuous_iff_image_digitalNeighborhood_one {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔
      ∀ x : V, f '' G₁.digitalNeighborhood x 1 ⊆ G₂.digitalNeighborhood (f x) 1 :=
  SimpleGraph.digitalContinuous_iff_image_digitalNeighborhood_one

/-- Two-sided continuous bijection characterization of digital isomorphism (`main.tex` lines
219–222): `h : V → W` is a `(G₁, G₂)`-digital isomorphism if and only if `h` is a digitally
continuous bijection admitting a digitally `(G₂, G₁)`-continuous two-sided inverse. -/
theorem isDigitalIso_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W} :
    IsDigitalIso G₁ G₂ h ↔
      Function.Bijective h ∧ G₁.DigitalContinuous G₂ h ∧
        ∃ hInv : W → V,
          Function.LeftInverse hInv h ∧ Function.RightInverse hInv h ∧
            G₂.DigitalContinuous G₁ hInv := by
  rw [SimpleGraph.Digital.isDigitalIso_def]
  refine and_congr_right fun hbij ↦ and_congr_right fun _ ↦ ⟨fun hall ↦ ?_, ?_⟩
  · obtain ⟨hInv, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hbij
    exact ⟨hInv, hleft, hright, hall hInv hleft hright⟩
  · rintro ⟨hInv, hleft, hright, hcont⟩ g hg_left _
    have hge : g = hInv := funext fun y ↦ calc
      g y = g (h (hInv y)) := congrArg g (hright y).symm
      _ = hInv y := hg_left (hInv y)
    rwa [hge]

end GridAndContinuity

/-! ### 2. Digital Covering Maps and Local Isomorphism Variants (Sections 2.3 & 3) -/

section CoveringDefinitions

universe u v

variable {V : Type u} {W : Type v}

/-- A map `p : V → W` between simple graphs `G₁` and `G₂` is a **digital covering map**
(Definition 2.3, `\label{coveringDef}`) if it is a digitally continuous surjection such that every
`b : W` admits an indexed family `e : M → V` in `p ⁻¹' {b}` whose closed unit neighborhoods
`G₁.digitalNeighborhood (e i) 1` are pairwise disjoint, cover `p ⁻¹' G₂.digitalNeighborhood b 1`,
and each restrict via `p` to a digital isomorphism onto `G₂.digitalNeighborhood b 1`. -/
def IsDigitalCoveringMap (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) : Prop :=
  G₁.DigitalContinuous G₂ p ∧ Function.Surjective p ∧
    ∀ b : W, ∃ (M : Type u) (e : M → V),
      (∀ i : M, p (e i) = b) ∧
      (p ⁻¹' G₂.digitalNeighborhood b 1 = ⋃ i : M, G₁.digitalNeighborhood (e i) 1) ∧
      (Pairwise fun i j : M ↦
        Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
      (∀ i : M, ∃ hmap : Set.MapsTo p (G₁.digitalNeighborhood (e i) 1)
          (G₂.digitalNeighborhood b 1),
        IsDigitalIso
          (G₁.induce (G₁.digitalNeighborhood (e i) 1))
          (G₂.induce (G₂.digitalNeighborhood b 1))
          (hmap.restrict p (G₁.digitalNeighborhood (e i) 1) (G₂.digitalNeighborhood b 1)))

/-- Definitional expansion of `IsDigitalCoveringMap`. -/
lemma isDigitalCoveringMap_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) :
    IsDigitalCoveringMap G₁ G₂ p =
      (G₁.DigitalContinuous G₂ p ∧ Function.Surjective p ∧
        ∀ b : W, ∃ (M : Type u) (e : M → V),
          (∀ i : M, p (e i) = b) ∧
          (p ⁻¹' G₂.digitalNeighborhood b 1 = ⋃ i : M, G₁.digitalNeighborhood (e i) 1) ∧
          (Pairwise fun i j : M ↦
            Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
          (∀ i : M, ∃ hmap : Set.MapsTo p (G₁.digitalNeighborhood (e i) 1)
              (G₂.digitalNeighborhood b 1),
            IsDigitalIso
              (G₁.induce (G₁.digitalNeighborhood (e i) 1))
              (G₂.induce (G₂.digitalNeighborhood b 1))
              (hmap.restrict p (G₁.digitalNeighborhood (e i) 1)
                (G₂.digitalNeighborhood b 1)))) := by
  rfl

/-- Logical characterization of `IsDigitalCoveringMap`. -/
@[simp, grind =]
lemma isDigitalCoveringMap_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W} :
    IsDigitalCoveringMap G₁ G₂ p ↔
      G₁.DigitalContinuous G₂ p ∧ Function.Surjective p ∧
        ∀ b : W, ∃ (M : Type u) (e : M → V),
          (∀ i : M, p (e i) = b) ∧
          (p ⁻¹' G₂.digitalNeighborhood b 1 = ⋃ i : M, G₁.digitalNeighborhood (e i) 1) ∧
          (Pairwise fun i j : M ↦
            Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
          (∀ i : M, ∃ hmap : Set.MapsTo p (G₁.digitalNeighborhood (e i) 1)
              (G₂.digitalNeighborhood b 1),
            IsDigitalIso
              (G₁.induce (G₁.digitalNeighborhood (e i) 1))
              (G₂.induce (G₂.digitalNeighborhood b 1))
              (hmap.restrict p (G₁.digitalNeighborhood (e i) 1)
                (G₂.digitalNeighborhood b 1))) := by
  rfl

/-- A digitally continuous map `h : V → W` is a **pseudo-local (PL) isomorphism**
(Definition 2.4, `\label{PL-iso}`) if for every `x : V`, the image `h '' G₁.digitalNeighborhood x 1`
induces a subgraph of `G₂` graph-isomorphic to `G₂.induce (G₂.digitalNeighborhood (h x) 1)`. -/
def IsPLDigitalIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) : Prop :=
  G₁.DigitalContinuous G₂ h ∧
    ∀ x : V, Nonempty ((G₂.induce (h '' G₁.digitalNeighborhood x 1)) ≃g
      (G₂.induce (G₂.digitalNeighborhood (h x) 1)))

/-- Definitional expansion of `IsPLDigitalIso`. -/
lemma isPLDigitalIso_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) :
    IsPLDigitalIso G₁ G₂ h =
      (G₁.DigitalContinuous G₂ h ∧
        ∀ x : V, Nonempty ((G₂.induce (h '' G₁.digitalNeighborhood x 1)) ≃g
          (G₂.induce (G₂.digitalNeighborhood (h x) 1)))) := by
  rfl

/-- Logical characterization of `IsPLDigitalIso`. -/
@[simp, grind =]
lemma isPLDigitalIso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W} :
    IsPLDigitalIso G₁ G₂ h ↔
      G₁.DigitalContinuous G₂ h ∧
        ∀ x : V, Nonempty ((G₂.induce (h '' G₁.digitalNeighborhood x 1)) ≃g
          (G₂.induce (G₂.digitalNeighborhood (h x) 1))) := by
  rfl

/-- Characterization of pseudo-local (PL) digital isomorphisms via digital isomorphisms between
induced subgraphs: `h` is a PL digital isomorphism if and only if `h` is digitally continuous and
for every `x : V` there exists a digital isomorphism between
`G₂.induce (h '' G₁.digitalNeighborhood x 1)` and `G₂.induce (G₂.digitalNeighborhood (h x) 1)`. -/
theorem isPLDigitalIso_iff_exists_isDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} :
    IsPLDigitalIso G₁ G₂ h ↔
      G₁.DigitalContinuous G₂ h ∧
        ∀ x : V, ∃ φ : (h '' G₁.digitalNeighborhood x 1) → G₂.digitalNeighborhood (h x) 1,
          IsDigitalIso
            (G₂.induce (h '' G₁.digitalNeighborhood x 1))
            (G₂.induce (G₂.digitalNeighborhood (h x) 1)) φ := by
  rw [isPLDigitalIso_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simp only [SimpleGraph.Digital.isDigitalIso_iff_exists_iso]
  exact ⟨fun ⟨e⟩ ↦ ⟨e, e, rfl⟩, fun ⟨_, e, _⟩ ↦ ⟨e⟩⟩

/-- A map `h : V → W` is a **weakly local (WL) isomorphism** (Definition 2.8, `\label{WL-iso}`)
if for every `x : V`, the restriction of `h` to `G₁.digitalNeighborhood x 1` is a digital
isomorphism onto its image `h '' G₁.digitalNeighborhood x 1`. -/
def IsWLDigitalIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) : Prop :=
  ∀ x : V,
    IsDigitalIso
      (G₁.induce (G₁.digitalNeighborhood x 1))
      (G₂.induce (h '' G₁.digitalNeighborhood x 1))
      ((Set.mapsTo_image h (G₁.digitalNeighborhood x 1)).restrict h
        (G₁.digitalNeighborhood x 1) (h '' G₁.digitalNeighborhood x 1))

/-- Definitional expansion of `IsWLDigitalIso`. -/
lemma isWLDigitalIso_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) :
    IsWLDigitalIso G₁ G₂ h =
      (∀ x : V,
        IsDigitalIso
          (G₁.induce (G₁.digitalNeighborhood x 1))
          (G₂.induce (h '' G₁.digitalNeighborhood x 1))
          ((Set.mapsTo_image h (G₁.digitalNeighborhood x 1)).restrict h
            (G₁.digitalNeighborhood x 1) (h '' G₁.digitalNeighborhood x 1))) := by
  rfl

/-- Pointwise injectivity and adjacency-reflection characterization of `IsWLDigitalIso`. -/
theorem isWLDigitalIso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W} :
    IsWLDigitalIso G₁ G₂ h ↔
      ∀ x : V, Set.InjOn h (G₁.digitalNeighborhood x 1) ∧
        ∀ ⦃u v : V⦄, u ∈ G₁.digitalNeighborhood x 1 → v ∈ G₁.digitalNeighborhood x 1 →
          (G₂.Adj (h u) (h v) ↔ G₁.Adj u v) := by
  rw [isWLDigitalIso_def]
  refine forall_congr' fun x ↦ ?_
  simp only [SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
  constructor
  · rintro ⟨⟨hinj, _⟩, hadj⟩
    refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ (hadj ⟨u, hu⟩ ⟨v, hv⟩).symm⟩
    exact congrArg Subtype.val (hinj (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (Subtype.ext huv))
  · rintro ⟨hinj, hadj⟩
    refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext (hinj hu hv (congrArg Subtype.val huv)),
      ?_⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hadj hu hv).symm⟩
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- Every WL-isomorphism is a graph homomorphism `G₁ →g G₂`. -/
def IsWLDigitalIso.toHom {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : IsWLDigitalIso G₁ G₂ h) : G₁ →g G₂ where
  toFun := h
  map_rel' {x y} hadj := by
    have hx : x ∈ G₁.digitalNeighborhood x 1 := G₁.self_mem_digitalNeighborhood x 1
    have hy : y ∈ G₁.digitalNeighborhood x 1 := by
      rw [digitalNeighborhood_one]
      exact Set.mem_insert_of_mem x hadj
    exact ((isWLDigitalIso_iff.mp hh x).2 hx hy).mpr hadj

/-- Every WL-isomorphism is digitally continuous. -/
theorem IsWLDigitalIso.digitalContinuous {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : IsWLDigitalIso G₁ G₂ h) : G₁.DigitalContinuous G₂ h :=
  hh.toHom.digitalContinuous

/-- Every local digital isomorphism is a WL-isomorphism. -/
theorem isWLDigitalIso_of_isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : G₁.IsLocalDigitalIso G₂ h) : IsWLDigitalIso G₁ G₂ h :=
  isWLDigitalIso_iff.mpr fun x ↦ ⟨(hh x).1.injOn, (hh x).2⟩

/-- A surjection `p : V → W` is a **Han pseudo-covering map**
(Definition 3.1, `\label{HanPseudocover}`) if for every `b : W` there exists an indexed family
`e : M → V` in `p ⁻¹' {b}` whose closed unit neighborhoods are pairwise disjoint, have union equal
to `p ⁻¹' G₂.digitalNeighborhood b 1`, and each restrict via `p` to a WL-isomorphism into
`G₂.induce (G₂.digitalNeighborhood b 1)`. -/
def IsHanPseudoCoveringMap (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) : Prop :=
  Function.Surjective p ∧
    ∀ b : W, ∃ (M : Type u) (e : M → V),
      (∀ i : M, p (e i) = b) ∧
      (p ⁻¹' G₂.digitalNeighborhood b 1 = ⋃ i : M, G₁.digitalNeighborhood (e i) 1) ∧
      (Pairwise fun i j : M ↦
        Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
      (∀ i : M, ∃ hmap : Set.MapsTo p (G₁.digitalNeighborhood (e i) 1)
          (G₂.digitalNeighborhood b 1),
        IsWLDigitalIso
          (G₁.induce (G₁.digitalNeighborhood (e i) 1))
          (G₂.induce (G₂.digitalNeighborhood b 1))
          (hmap.restrict p (G₁.digitalNeighborhood (e i) 1) (G₂.digitalNeighborhood b 1)))

/-- Definitional expansion of `IsHanPseudoCoveringMap`. -/
lemma isHanPseudoCoveringMap_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) :
    IsHanPseudoCoveringMap G₁ G₂ p =
      (Function.Surjective p ∧
        ∀ b : W, ∃ (M : Type u) (e : M → V),
          (∀ i : M, p (e i) = b) ∧
          (p ⁻¹' G₂.digitalNeighborhood b 1 = ⋃ i : M, G₁.digitalNeighborhood (e i) 1) ∧
          (Pairwise fun i j : M ↦
            Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
          (∀ i : M, ∃ hmap : Set.MapsTo p (G₁.digitalNeighborhood (e i) 1)
              (G₂.digitalNeighborhood b 1),
            IsWLDigitalIso
              (G₁.induce (G₁.digitalNeighborhood (e i) 1))
              (G₂.induce (G₂.digitalNeighborhood b 1))
              (hmap.restrict p (G₁.digitalNeighborhood (e i) 1)
                (G₂.digitalNeighborhood b 1)))) := by
  rfl

/-- Logical characterization of `IsHanPseudoCoveringMap`. -/
@[simp, grind =]
lemma isHanPseudoCoveringMap_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W} :
    IsHanPseudoCoveringMap G₁ G₂ p ↔
      Function.Surjective p ∧
        ∀ b : W, ∃ (M : Type u) (e : M → V),
          (∀ i : M, p (e i) = b) ∧
          (p ⁻¹' G₂.digitalNeighborhood b 1 = ⋃ i : M, G₁.digitalNeighborhood (e i) 1) ∧
          (Pairwise fun i j : M ↦
            Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
          (∀ i : M, ∃ hmap : Set.MapsTo p (G₁.digitalNeighborhood (e i) 1)
              (G₂.digitalNeighborhood b 1),
            IsWLDigitalIso
              (G₁.induce (G₁.digitalNeighborhood (e i) 1))
              (G₂.induce (G₂.digitalNeighborhood b 1))
              (hmap.restrict p (G₁.digitalNeighborhood (e i) 1)
                (G₂.digitalNeighborhood b 1))) := by
  rfl

/-- A surjection `p : V → W` is a **Pakdaman pseudocovering map**
(Definition 3.5, `\label{PakPseudocovering}`) if for every `b : W` there exists an indexed family
`e : M → V` enumerating the fiber `p ⁻¹' {b}` whose closed unit neighborhoods are pairwise
disjoint, have union contained in `p ⁻¹' G₂.digitalNeighborhood b 1`, and each restrict via `p` to
a digital isomorphism onto `p '' G₁.digitalNeighborhood (e i) 1`. -/
def IsPakdamanPseudoCoveringMap (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) : Prop :=
  Function.Surjective p ∧
    ∀ b : W, ∃ (M : Type u) (e : M → V),
      Set.range e = p ⁻¹' {b} ∧
      ((⋃ i : M, G₁.digitalNeighborhood (e i) 1) ⊆ p ⁻¹' G₂.digitalNeighborhood b 1) ∧
      (Pairwise fun i j : M ↦
        Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
      (∀ i : M,
        IsDigitalIso
          (G₁.induce (G₁.digitalNeighborhood (e i) 1))
          (G₂.induce (p '' G₁.digitalNeighborhood (e i) 1))
          ((Set.mapsTo_image p (G₁.digitalNeighborhood (e i) 1)).restrict p
            (G₁.digitalNeighborhood (e i) 1) (p '' G₁.digitalNeighborhood (e i) 1)))

/-- Definitional expansion of `IsPakdamanPseudoCoveringMap`. -/
lemma isPakdamanPseudoCoveringMap_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) :
    IsPakdamanPseudoCoveringMap G₁ G₂ p =
      (Function.Surjective p ∧
        ∀ b : W, ∃ (M : Type u) (e : M → V),
          Set.range e = p ⁻¹' {b} ∧
          ((⋃ i : M, G₁.digitalNeighborhood (e i) 1) ⊆ p ⁻¹' G₂.digitalNeighborhood b 1) ∧
          (Pairwise fun i j : M ↦
            Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
          (∀ i : M,
            IsDigitalIso
              (G₁.induce (G₁.digitalNeighborhood (e i) 1))
              (G₂.induce (p '' G₁.digitalNeighborhood (e i) 1))
              ((Set.mapsTo_image p (G₁.digitalNeighborhood (e i) 1)).restrict p
                (G₁.digitalNeighborhood (e i) 1) (p '' G₁.digitalNeighborhood (e i) 1)))) := by
  rfl

/-- Logical characterization of `IsPakdamanPseudoCoveringMap`. -/
@[simp, grind =]
lemma isPakdamanPseudoCoveringMap_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W} :
    IsPakdamanPseudoCoveringMap G₁ G₂ p ↔
      Function.Surjective p ∧
        ∀ b : W, ∃ (M : Type u) (e : M → V),
          Set.range e = p ⁻¹' {b} ∧
          ((⋃ i : M, G₁.digitalNeighborhood (e i) 1) ⊆ p ⁻¹' G₂.digitalNeighborhood b 1) ∧
          (Pairwise fun i j : M ↦
            Disjoint (G₁.digitalNeighborhood (e i) 1) (G₁.digitalNeighborhood (e j) 1)) ∧
          (∀ i : M,
            IsDigitalIso
              (G₁.induce (G₁.digitalNeighborhood (e i) 1))
              (G₂.induce (p '' G₁.digitalNeighborhood (e i) 1))
              ((Set.mapsTo_image p (G₁.digitalNeighborhood (e i) 1)).restrict p
                (G₁.digitalNeighborhood (e i) 1) (p '' G₁.digitalNeighborhood (e i) 1))) := by
  rfl

end CoveringDefinitions

/-! ### 3. Digital Path Lifting and Unique Path Lifting (Section 3) -/

section PathLifting

variable {V W : Type*}

/-- A map `fLift : [0, m]_ℤ → V` is a **digital path lifting** of `f : [0, m]_ℤ → W` along
`p : V → W` if `fLift` is `(c_1, G₁)`-continuous and `p ∘ fLift = f`. -/
def IsDigitalPathLift (G₁ : SimpleGraph V) (p : V → W) (m : ℕ)
    (f : Set.Icc (0 : ℤ) m → W) (fLift : Set.Icc (0 : ℤ) m → V) : Prop :=
  (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₁ fLift ∧ p ∘ fLift = f

/-- Definitional expansion of `IsDigitalPathLift`. -/
lemma isDigitalPathLift_def (G₁ : SimpleGraph V) (p : V → W) (m : ℕ)
    (f : Set.Icc (0 : ℤ) m → W) (fLift : Set.Icc (0 : ℤ) m → V) :
    IsDigitalPathLift G₁ p m f fLift =
      ((digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₁ fLift ∧ p ∘ fLift = f) := by
  rfl

/-- Logical characterization of `IsDigitalPathLift`. -/
@[simp, grind =]
lemma isDigitalPathLift_iff {G₁ : SimpleGraph V} {p : V → W} {m : ℕ}
    {f : Set.Icc (0 : ℤ) m → W} {fLift : Set.Icc (0 : ℤ) m → V} :
    IsDigitalPathLift G₁ p m f fLift ↔
      (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₁ fLift ∧ p ∘ fLift = f := by
  rfl

/-- A digitally continuous map `p : V → W` has the **unique path lifting property** if for every
`b₀ : W`, every `e₀ ∈ p ⁻¹' {b₀}`, and every `(c_1, G₂)`-continuous path `f : [0, m]_ℤ → W`
starting at `b₀`, there exists a unique digital path lifting `fLift` of `f` with
`fLift 0 = e₀`. -/
def HasUniquePathLifting (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) : Prop :=
  G₁.DigitalContinuous G₂ p ∧
    ∀ (b₀ : W) (e₀ : V), p e₀ = b₀ →
      ∀ (m : ℕ) (f : Set.Icc (0 : ℤ) m → W),
        (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₂ f →
        f (digitalIntervalZero m) = b₀ →
        ∃! fLift : Set.Icc (0 : ℤ) m → V,
          IsDigitalPathLift G₁ p m f fLift ∧ fLift (digitalIntervalZero m) = e₀

/-- Definitional expansion of `HasUniquePathLifting`. -/
lemma hasUniquePathLifting_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p : V → W) :
    HasUniquePathLifting G₁ G₂ p =
      (G₁.DigitalContinuous G₂ p ∧
        ∀ (b₀ : W) (e₀ : V), p e₀ = b₀ →
          ∀ (m : ℕ) (f : Set.Icc (0 : ℤ) m → W),
            (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₂ f →
            f (digitalIntervalZero m) = b₀ →
            ∃! fLift : Set.Icc (0 : ℤ) m → V,
              IsDigitalPathLift G₁ p m f fLift ∧ fLift (digitalIntervalZero m) = e₀) := by
  rfl

/-- Logical characterization of `HasUniquePathLifting`. -/
@[simp, grind =]
lemma hasUniquePathLifting_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W} :
    HasUniquePathLifting G₁ G₂ p ↔
      G₁.DigitalContinuous G₂ p ∧
        ∀ (b₀ : W) (e₀ : V), p e₀ = b₀ →
          ∀ (m : ℕ) (f : Set.Icc (0 : ℤ) m → W),
            (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₂ f →
            f (digitalIntervalZero m) = b₀ →
            ∃! fLift : Set.Icc (0 : ℤ) m → V,
              IsDigitalPathLift G₁ p m f fLift ∧ fLift (digitalIntervalZero m) = e₀ := by
  rfl

end PathLifting

/-! ### 4. Main Theorems on Local Isomorphisms and Covering Maps -/

section MainTheorems

universe u v

variable {V : Type u} {W : Type v}

/-- **Proposition 2.6** (`\label{localPLequiv}`): Every local digital isomorphism is a
pseudo-local (PL) digital isomorphism. -/
theorem isPLDigitalIso_of_isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : G₁.IsLocalDigitalIso G₂ h) : IsPLDigitalIso G₁ G₂ h := by
  refine ⟨hh.digitalContinuous, fun x ↦ ?_⟩
  have himg : h '' G₁.digitalNeighborhood x 1 = G₂.digitalNeighborhood (h x) 1 :=
    (hh x).1.image_eq
  exact ⟨{
    toFun := fun a ↦ ⟨a.1, himg ▸ a.2⟩
    invFun := fun a ↦ ⟨a.1, himg.symm ▸ a.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_rel_iff' := Iff.rfl }⟩

private lemma exists_fiber_center_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W} {x : V}
    {M : Type*} {e : M → V} (hei : ∀ i, p (e i) = p x)
    (hpre : p ⁻¹' G₂.digitalNeighborhood (p x) 1 = ⋃ i, G₁.digitalNeighborhood (e i) 1)
    (hinj : ∀ i, Function.Injective (fun u : G₁.digitalNeighborhood (e i) 1 ↦ p u.1)) :
    ∃ i, x = e i := by
  have hx : x ∈ ⋃ i, G₁.digitalNeighborhood (e i) 1 :=
    hpre ▸ G₂.self_mem_digitalNeighborhood (p x) 1
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i, congrArg Subtype.val (hinj i (a₁ := ⟨x, hxi⟩)
    (a₂ := ⟨e i, G₁.self_mem_digitalNeighborhood (e i) 1⟩) (hei i).symm)⟩

private lemma isLocalDigitalIso_of_isDigitalCoveringMap {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hcov : IsDigitalCoveringMap G₁ G₂ f) : G₁.IsLocalDigitalIso G₂ f := by
  rcases hcov with ⟨_, _, hcover⟩
  refine isRadiusLocalDigitalIso_iff_induce.mpr fun x ↦ ?_
  obtain ⟨M, e, hei, hpre, _, hloc⟩ := hcover (f x)
  obtain ⟨i, rfl⟩ := exists_fiber_center_eq hei hpre fun i ↦ by
    obtain ⟨hmap, hiso⟩ := hloc i
    exact fun a b hab ↦
      (SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mp hiso).1.injective
        (Subtype.ext hab)
  exact hloc i

private lemma isDigitalCoveringMap_of_isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hcont : G₁.DigitalContinuous G₂ f) (hsurj : Function.Surjective f)
    (hh : G₁.IsLocalDigitalIso G₂ f) : IsDigitalCoveringMap G₁ G₂ f :=
  ⟨hcont, hsurj, fun b ↦ ⟨(f ⁻¹' {b} : Set V), Subtype.val, fun i ↦ i.prop,
    by simpa [Set.iUnion_subtype] using hh.preimage_digitalNeighborhood_one b,
    fun i j hij ↦ hh.disjoint_digitalNeighborhood_one
      (Subtype.coe_ne_coe.mpr hij) (i.prop.trans j.prop.symm),
    fun ⟨e, he⟩ ↦ he ▸ isRadiusLocalDigitalIso_iff_induce.mp hh e⟩⟩

/-- **Theorem 2.7** (`\label{PakZakEquiv}`, Pakdaman–Zakki): Let `f : V → W` be a digitally
continuous surjection. Then `f` is a digital covering map if and only if `f` is a local digital
isomorphism. -/
theorem isDigitalCoveringMap_iff_isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hcont : G₁.DigitalContinuous G₂ f) (hsurj : Function.Surjective f) :
    IsDigitalCoveringMap G₁ G₂ f ↔ G₁.IsLocalDigitalIso G₂ f :=
  ⟨isLocalDigitalIso_of_isDigitalCoveringMap,
    isDigitalCoveringMap_of_isLocalDigitalIso hcont hsurj⟩

/-- **Theorem 3.2** (`\label{pseudoCoverIsCover}`, Pakdaman): Every digital pseudo-covering map in
the sense of Han (Definition 3.1, `\label{HanPseudocover}`) is a digital covering map
(Definition 2.3, `\label{coveringDef}`). -/
theorem IsHanPseudoCoveringMap.isDigitalCoveringMap {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {p : V → W} (hp : IsHanPseudoCoveringMap G₁ G₂ p) :
    IsDigitalCoveringMap G₁ G₂ p := by
  rcases hp with ⟨hsurj, hcov⟩
  have hsheet_iso : ∀ (b : W) (x : V) (hx : p x = b)
      (hmap : Set.MapsTo p (G₁.digitalNeighborhood x 1) (G₂.digitalNeighborhood b 1)),
      IsWLDigitalIso
        (G₁.induce (G₁.digitalNeighborhood x 1))
        (G₂.induce (G₂.digitalNeighborhood b 1))
        (hmap.restrict p (G₁.digitalNeighborhood x 1) (G₂.digitalNeighborhood b 1)) →
      IsDigitalIso
        (G₁.induce (G₁.digitalNeighborhood x 1))
        (G₂.induce (G₂.digitalNeighborhood b 1))
        (hmap.restrict p (G₁.digitalNeighborhood x 1) (G₂.digitalNeighborhood b 1)) := by
    intro b x hx hmap hwl
    let x₀ : G₁.digitalNeighborhood x 1 := ⟨x, G₁.self_mem_digitalNeighborhood x 1⟩
    have hnbhd_univ :
        (G₁.induce (G₁.digitalNeighborhood x 1)).digitalNeighborhood x₀ 1 = Set.univ := by
      ext ⟨u, hu⟩
      simp only [Set.mem_univ, iff_true, mem_digitalNeighborhood_iff_edist, Nat.cast_one,
        edist_le_one_iff_adj_or_eq, comap_adj]
      rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hu
      exact hu.elim (fun h ↦ Or.inr (Subtype.ext h.symm)) Or.inl
    obtain ⟨hinj_nbhd, hadj_nbhd⟩ := isWLDigitalIso_iff.mp hwl x₀
    rw [hnbhd_univ] at hinj_nbhd hadj_nbhd
    rw [SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
    refine ⟨⟨fun a c hac ↦ hinj_nbhd trivial trivial hac, fun ⟨y, hy⟩ ↦ ?_⟩,
      fun a c ↦ (hadj_nbhd trivial trivial).symm⟩
    have hby : b ∈ G₂.digitalNeighborhood y 1 := by
      rw [mem_digitalNeighborhood_iff_edist] at hy ⊢
      rwa [SimpleGraph.edist_comm]
    obtain ⟨M', f, hfj, hpre', _, _⟩ := hcov y
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hpre' ▸ Set.mem_preimage.mpr (hx ▸ hby) : x ∈ _)
    refine ⟨⟨f j, ?_⟩, Subtype.ext (hfj j)⟩
    rw [mem_digitalNeighborhood_iff_edist] at hxj ⊢
    rwa [SimpleGraph.edist_comm]
  have hcont : G₁.DigitalContinuous G₂ p := by
    rw [digitalContinuous_iff_image_digitalNeighborhood_one]
    intro x
    obtain ⟨M, e, hei, hpre, _, hloc⟩ := hcov (p x)
    obtain ⟨i, rfl⟩ := exists_fiber_center_eq hei hpre fun i ↦ by
      obtain ⟨hmap, hwl⟩ := hloc i
      have hiso := hsheet_iso (p x) (e i) (hei i) hmap hwl
      exact fun a b hab ↦
        (SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mp hiso).1.injective
          (Subtype.ext hab)
    exact (hei i ▸ (hloc i).1 : Set.MapsTo p (G₁.digitalNeighborhood (e i) 1)
      (G₂.digitalNeighborhood (p (e i)) 1)).image_subset
  refine ⟨hcont, hsurj, fun b ↦ ?_⟩
  obtain ⟨M, e, hei, hpre, hdisj, hloc⟩ := hcov b
  exact ⟨M, e, hei, hpre, hdisj, fun i ↦
    ⟨(hloc i).1, hsheet_iso b (e i) (hei i) (hloc i).1 (hloc i).2⟩⟩

private def digitalIntervalStep (m k : ℕ) (hk : k ≤ m) : Set.Icc (0 : ℤ) m :=
  ⟨(k : ℤ), Int.natCast_nonneg k, Int.ofNat_le.mpr hk⟩

private lemma digitalIntervalStep_zero (m : ℕ) :
    digitalIntervalStep m 0 (Nat.zero_le m) = digitalIntervalZero m :=
  Subtype.ext rfl

private lemma digitalIntervalStep_adj {m k : ℕ} (hk : k + 1 ≤ m) :
    (digitalIntervalGraph 0 (m : ℤ)).Adj
      (digitalIntervalStep m k (Nat.le_of_succ_le hk))
      (digitalIntervalStep m (k + 1) hk) := by
  rw [digitalIntervalGraph_adj]
  simp [digitalIntervalStep]

private noncomputable def liftPathAux {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W}
    (hh : G₁.IsLocalDigitalIso G₂ p) (e₀ : V) (m : ℕ) (f : Set.Icc (0 : ℤ) m → W)
    (hf : (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₂ f)
    (h0 : p e₀ = f (digitalIntervalZero m)) :
    (k : ℕ) → (hk : k ≤ m) → { v : V // p v = f (digitalIntervalStep m k hk) }
  | 0, _ => ⟨e₀, h0.trans (congrArg f (digitalIntervalStep_zero m).symm)⟩
  | k + 1, hk =>
    let prev := liftPathAux hh e₀ m f hf h0 k (Nat.le_of_succ_le hk)
    let y : W := f (digitalIntervalStep m (k + 1) hk)
    have hy_mem : y ∈ G₂.digitalNeighborhood (p prev.1) 1 := by
      rw [prev.2]
      exact hf.mapsTo_digitalNeighborhood
        (digitalIntervalStep m k (Nat.le_of_succ_le hk)) 1 (by
          rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
          exact Or.inr (digitalIntervalStep_adj hk))
    have hex : ∃ v ∈ G₁.digitalNeighborhood prev.1 1, p v = y := (hh prev.1).1.surjOn hy_mem
    ⟨hex.choose, hex.choose_spec.2⟩

private lemma liftPathAux_step_mem {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W}
    (hh : G₁.IsLocalDigitalIso G₂ p) (e₀ : V) (m : ℕ) (f : Set.Icc (0 : ℤ) m → W)
    (hf : (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₂ f)
    (h0 : p e₀ = f (digitalIntervalZero m)) {k : ℕ} (hk : k + 1 ≤ m) :
    (liftPathAux hh e₀ m f hf h0 (k + 1) hk).1 ∈
      G₁.digitalNeighborhood (liftPathAux hh e₀ m f hf h0 k (Nat.le_of_succ_le hk)).1 1 := by
  dsimp only [liftPathAux]
  generalize_proofs _ hex
  exact hex.choose_spec.1

/-- Every local digital isomorphism has the unique path lifting property. -/
theorem hasUniquePathLifting_of_isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {p : V → W} (hh : G₁.IsLocalDigitalIso G₂ p) : HasUniquePathLifting G₁ G₂ p := by
  refine ⟨hh.digitalContinuous, fun b₀ e₀ he₀ m f hf hf0 ↦ ?_⟩
  have h0 : p e₀ = f (digitalIntervalZero m) := he₀.trans hf0.symm
  have hnatAbs_le : ∀ t : Set.Icc (0 : ℤ) m, t.1.natAbs ≤ m := fun t ↦ by
    have := t.2.1; have := t.2.2; omega
  have hpt : ∀ t : Set.Icc (0 : ℤ) m, digitalIntervalStep m t.1.natAbs (hnatAbs_le t) = t :=
    fun t ↦ Subtype.ext (Int.natAbs_of_nonneg t.2.1)
  let fLift : Set.Icc (0 : ℤ) m → V := fun t ↦
    (liftPathAux hh e₀ m f hf h0 t.1.natAbs (hnatAbs_le t)).1
  have hfLift_step : ∀ {k : ℕ} (hk : k + 1 ≤ m),
      fLift (digitalIntervalStep m (k + 1) hk) ∈
        G₁.digitalNeighborhood (fLift (digitalIntervalStep m k (Nat.le_of_succ_le hk))) 1 :=
    fun hk ↦ liftPathAux_step_mem hh e₀ m f hf h0 hk
  have hfLift_step_adj : ∀ {s t : Set.Icc (0 : ℤ) m}, s.1 - t.1 = 1 →
      fLift s = fLift t ∨ G₁.Adj (fLift s) (fLift t) := by
    intro s t hst
    have ht0 := t.2.1; have hsm := s.2.2
    have hk : t.1.natAbs + 1 ≤ m := by omega
    have hs_eq : s = digitalIntervalStep m (t.1.natAbs + 1) hk :=
      Subtype.ext (by dsimp [digitalIntervalStep]; rw [Int.natAbs_of_nonneg ht0]; omega)
    have hmem := hfLift_step hk
    rw [← hs_eq, hpt t, digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hmem
    exact hmem.imp id (fun h ↦ h.symm)
  have hfLift_cont : (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous G₁ fLift := by
    rw [digitalContinuous_iff]
    intro s t hst
    rw [digitalIntervalGraph_adj, abs_eq zero_le_one] at hst
    rcases hst with h | h
    · exact hfLift_step_adj h
    · exact (hfLift_step_adj (by omega)).imp Eq.symm (fun h' ↦ h'.symm)
  have hfLift_comp : p ∘ fLift = f := by
    funext t
    simpa [fLift, hpt t] using (liftPathAux hh e₀ m f hf h0 t.1.natAbs (hnatAbs_le t)).2
  have hfLift_zero : fLift (digitalIntervalZero m) = e₀ := by
    dsimp only [fLift]
    simp [liftPathAux]
  refine ⟨fLift, ⟨⟨hfLift_cont, hfLift_comp⟩, hfLift_zero⟩,
    fun g ⟨⟨hg_cont, hg_comp⟩, hg_zero⟩ ↦ ?_⟩
  have hagree : ∀ (k : ℕ) (hk : k ≤ m),
      g (digitalIntervalStep m k hk) = fLift (digitalIntervalStep m k hk) := by
    intro k
    induction k with
    | zero => intro hk; rw [digitalIntervalStep_zero, hg_zero, hfLift_zero]
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      have hg_mem : g (digitalIntervalStep m (k + 1) hk) ∈
          G₁.digitalNeighborhood (fLift (digitalIntervalStep m k (Nat.le_of_succ_le hk))) 1 := by
        rw [← ihk]
        exact hg_cont.mapsTo_digitalNeighborhood
          (digitalIntervalStep m k (Nat.le_of_succ_le hk)) 1 (by
            rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
            exact Or.inr (digitalIntervalStep_adj hk))
      have hp_eq : p (g (digitalIntervalStep m (k + 1) hk)) =
          p (fLift (digitalIntervalStep m (k + 1) hk)) :=
        (congrFun hg_comp _).trans (congrFun hfLift_comp _).symm
      exact (hh (fLift (digitalIntervalStep m k (Nat.le_of_succ_le hk)))).1.injOn
        hg_mem (hfLift_step hk) hp_eq
  funext t
  simpa [hpt t] using hagree t.1.natAbs (hnatAbs_le t)

/-- A WL-isomorphism with the unique path lifting property is a local digital isomorphism. -/
theorem isLocalDigitalIso_of_isWLDigitalIso_of_hasUniquePathLifting {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {p : V → W} (hwl : IsWLDigitalIso G₁ G₂ p)
    (hupl : HasUniquePathLifting G₁ G₂ p) : G₁.IsLocalDigitalIso G₂ p := by
  intro x
  have hwlx := isWLDigitalIso_iff.mp hwl x
  refine ⟨⟨hwl.digitalContinuous.mapsTo_digitalNeighborhood x 1, hwlx.1, fun w hw ↦ ?_⟩,
    hwlx.2⟩
  rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hw
  rcases hw with rfl | hadj
  · exact ⟨x, G₁.self_mem_digitalNeighborhood x 1, rfl⟩
  · let f : Set.Icc (0 : ℤ) 1 → W := fun t ↦ if t.1 = 0 then p x else w
    have hf_cont : (digitalIntervalGraph 0 1).DigitalContinuous G₂ f := by
      rw [digitalContinuous_iff]
      intro s t hst
      rw [digitalIntervalGraph_adj, abs_eq zero_le_one] at hst
      have := s.2.1; have := s.2.2; have := t.2.1; have := t.2.2
      dsimp only [f]
      split_ifs <;> first | exact Or.inr hadj | exact Or.inr hadj.symm | omega
    have hf0 : f (digitalIntervalZero 1) = p x := by
      dsimp only [f]
      rw [show (digitalIntervalZero 1).1 = 0 from coe_digitalIntervalZero 1]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    obtain ⟨fLift, ⟨⟨hfLift_cont, hfLift_comp⟩, hfLift0⟩, _⟩ :=
      hupl.2 (p x) x rfl 1 f hf_cont hf0
    let t₁ : Set.Icc (0 : ℤ) 1 := ⟨1, zero_le_one, le_rfl⟩
    have h01 : (digitalIntervalGraph 0 1).Adj (digitalIntervalZero 1) t₁ := by
      rw [digitalIntervalGraph_adj]
      simp [coe_digitalIntervalZero, t₁]
    have hmem : fLift t₁ ∈ G₁.digitalNeighborhood x 1 := by
      rw [← hfLift0]
      exact hfLift_cont.mapsTo_digitalNeighborhood (digitalIntervalZero 1) 1 (by
        rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
        exact Or.inr h01)
    have hpw : p (fLift t₁) = w :=
      (congrFun hfLift_comp t₁).trans (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide))
    exact ⟨fLift t₁, hmem, hpw⟩

/-- **Theorem 3.4** (`\label{coverEquivs}`, TFAE form): For a digitally continuous surjection
`p : V → W`, the following four properties are equivalent:
1. `p` is a digital covering map (`IsDigitalCoveringMap`);
2. `p` is a local digital isomorphism (`G₁.IsLocalDigitalIso G₂ p`);
3. `p` is a Han pseudo-covering map (`IsHanPseudoCoveringMap`);
4. `p` is a WL-isomorphism (`IsWLDigitalIso`) with the unique path lifting property
   (`HasUniquePathLifting`). -/
theorem digitalCoveringMap_tfae {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {p : V → W}
    (hcont : G₁.DigitalContinuous G₂ p) (hsurj : Function.Surjective p) :
    [ IsDigitalCoveringMap G₁ G₂ p,
      G₁.IsLocalDigitalIso G₂ p,
      IsHanPseudoCoveringMap G₁ G₂ p,
      IsWLDigitalIso G₁ G₂ p ∧ HasUniquePathLifting G₁ G₂ p ].TFAE := by
  tfae_have 1 ↔ 2 := isDigitalCoveringMap_iff_isLocalDigitalIso hcont hsurj
  tfae_have 3 → 1 := IsHanPseudoCoveringMap.isDigitalCoveringMap
  tfae_have 2 → 3 := fun hh ↦ by
    obtain ⟨_, _, hcover⟩ := isDigitalCoveringMap_of_isLocalDigitalIso hcont hsurj hh
    refine ⟨hsurj, fun b ↦ ?_⟩
    obtain ⟨M, e, hei, hpre, hdisj, hloc⟩ := hcover b
    exact ⟨M, e, hei, hpre, hdisj, fun i ↦
      ⟨(hloc i).1, isWLDigitalIso_of_isLocalDigitalIso ((hloc i).2.isRadiusLocalDigitalIso 1)⟩⟩
  tfae_have 2 → 4 := fun hh ↦
    ⟨isWLDigitalIso_of_isLocalDigitalIso hh, hasUniquePathLifting_of_isLocalDigitalIso hh⟩
  tfae_have 4 → 2 := fun ⟨hwl, hupl⟩ ↦
    isLocalDigitalIso_of_isWLDigitalIso_of_hasUniquePathLifting hwl hupl
  tfae_finish

/-- Equivalence between digital covering maps and WL-isomorphisms with the unique path lifting
property (Theorem 3.4, `\label{coverEquivs}`). -/
theorem isDigitalCoveringMap_iff_isWLDigitalIso_and_hasUniquePathLifting {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {p : V → W} (hcont : G₁.DigitalContinuous G₂ p)
    (hsurj : Function.Surjective p) :
    IsDigitalCoveringMap G₁ G₂ p ↔ IsWLDigitalIso G₁ G₂ p ∧ HasUniquePathLifting G₁ G₂ p :=
  (digitalCoveringMap_tfae hcont hsurj).out 1 4

/-- Every digital covering map (Definition 2.3) is a Pakdaman pseudocovering map
(Definition 3.5, `\label{PakPseudocovering}`). -/
theorem IsDigitalCoveringMap.isPakdamanPseudoCoveringMap {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {p : V → W} (hcov : IsDigitalCoveringMap G₁ G₂ p) :
    IsPakdamanPseudoCoveringMap G₁ G₂ p := by
  have hh : G₁.IsLocalDigitalIso G₂ p := isLocalDigitalIso_of_isDigitalCoveringMap hcov
  rcases hcov with ⟨_, hsurj, _⟩
  refine ⟨hsurj, fun b ↦ ⟨(p ⁻¹' {b} : Set V), Subtype.val, Subtype.range_coe, ?_, ?_, ?_⟩⟩
  · simpa [Set.iUnion_subtype] using (hh.preimage_digitalNeighborhood_one b).ge
  · intro i j hij
    exact hh.disjoint_digitalNeighborhood_one
      (Subtype.coe_ne_coe.mpr hij) (i.prop.trans j.prop.symm)
  · intro i
    obtain ⟨hbij, hadj⟩ := hh i.1
    rw [SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
    refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext (hbij.injOn hu hv (congrArg Subtype.val huv)),
      fun ⟨_, u, hu, rfl⟩ ↦ ⟨⟨u, hu⟩, rfl⟩⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hadj hu hv).symm⟩

end MainTheorems

end Papers.arxiv_2601_08949
