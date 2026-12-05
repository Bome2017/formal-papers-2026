module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.VietorisCloseds

/-!
# Core Definitions for Continuous Separation Axioms

This module defines the continuous separation axioms $CT_1, CT_2, CT_3, CT_4$ on the Vietoris
hyperspace `TopologicalSpace.VietorisCloseds X` ($\mathrm{Cld}(X)$), the Remark 1
identifications of $\mathcal{T}_2(X)$ and $\mathcal{T}_3(X)$ with $X^2 \setminus \Delta(X)$ and
$\{(x, B) \in X \times \mathrm{Cld}(X) \mid x \notin B\}$, and homeomorphism invariance of
$CT_1$–$CT_4$.

## Main declarations

- `Papers.arxiv_2608_13086.T4Pairs`, `T3Pairs`, `T2Pairs`, `offDiag`, `pointClosed`:
  domain subspaces $\mathcal{T}_4(X)$, $\mathcal{T}_3(X)$, $\mathcal{T}_2(X)$,
  $X^2 \setminus \Delta(X)$, and $\{(x, B) \in X \times \mathrm{Cld}(X) \mid x \notin B\}$.
- `Papers.arxiv_2608_13086.IsCT1Map`, `IsCT2Map`, `IsCT3Map`, `IsCT4Map`,
  `CT1Space`, `CT2Space`, `CT3Space`, `CT4Space`: continuous separation map predicates and
  typeclasses.
- `Papers.arxiv_2608_13086.t2PairsHomeomorphOffDiag`,
  `t3PairsHomeomorphPointClosed`, `ct2Space_iff_offDiag`, `ct3Space_iff_pointClosed`:
  Remark 1 pair-space homeomorphisms and coordinate characterizations.
- `Papers.arxiv_2608_13086.vietorisClosedsHomeomorph`, `ct1Space_of_homeomorph`,
  `ct2Space_of_homeomorph`, `ct3Space_of_homeomorph`, `ct4Space_of_homeomorph`:
  topological invariance of Vietoris hyperspaces and continuous separation axioms.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §1 (L144–168): `T4Pairs`, `T3Pairs`, `T2Pairs`, `offDiag`, `IsCT4Map`, `IsCT3Map`, `IsCT2Map`,
    `IsCT1Map`, `CT4Space`, `CT3Space`, `CT2Space`, `CT1Space`.
  - Remark 1 (L196–202): `t2PairsHomeomorphOffDiag`, `t3PairsHomeomorphPointClosed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Domain Subspaces $\mathcal{T}_i(X)$ -/

section OffDiag

variable {X : Type*}

/-- The off-diagonal subspace $X^2 \setminus \Delta(X) = \{(x_1, x_2) \in X^2 \mid
x_1 \neq x_2\}$. -/
def offDiag (X : Type*) : Set (X × X) :=
  {p | p.1 ≠ p.2}

/-- Definitional unfolding of `offDiag`. -/
theorem offDiag_def (X : Type*) : offDiag X = {p : X × X | p.1 ≠ p.2} := by
  rfl

@[simp]
theorem mem_offDiag_iff {p : X × X} : p ∈ offDiag X ↔ p.1 ≠ p.2 :=
  Iff.rfl

end OffDiag

section DomainSubspaces

/-- The subspace $\mathcal{T}_4(X) = \{(F_1, F_2) \in \mathrm{Cld}(X)^2 \mid
F_1 \cap F_2 = \emptyset\}$. -/
def T4Pairs (X : Type*) [TopologicalSpace X] : Set (VietorisCloseds X × VietorisCloseds X) :=
  {p | Disjoint (p.1 : Set X) p.2}

/-- Definitional unfolding of `T4Pairs`. -/
theorem t4Pairs_def (X : Type*) [TopologicalSpace X] :
    T4Pairs X = {p : VietorisCloseds X × VietorisCloseds X | Disjoint (p.1 : Set X) p.2} := by
  rfl

@[simp]
theorem mem_t4Pairs_iff {X : Type*} [TopologicalSpace X]
    {p : VietorisCloseds X × VietorisCloseds X} :
    p ∈ T4Pairs X ↔ Disjoint (p.1 : Set X) p.2 :=
  Iff.rfl

/-- The subspace $\mathcal{T}_3(X) = \{(F_1, F_2) \in \mathcal{T}_4(X) \mid
F_1 \text{ is a singleton}\}$. -/
def T3Pairs (X : Type*) [TopologicalSpace X] : Set (VietorisCloseds X × VietorisCloseds X) :=
  {p | Disjoint (p.1 : Set X) p.2 ∧ ∃ x : X, (p.1 : Set X) = {x}}

/-- Definitional unfolding of `T3Pairs`. -/
theorem t3Pairs_def (X : Type*) [TopologicalSpace X] :
    T3Pairs X =
      {p : VietorisCloseds X × VietorisCloseds X |
        Disjoint (p.1 : Set X) p.2 ∧ ∃ x : X, (p.1 : Set X) = {x}} := by
  rfl

@[simp]
theorem mem_t3Pairs_iff {X : Type*} [TopologicalSpace X]
    {p : VietorisCloseds X × VietorisCloseds X} :
    p ∈ T3Pairs X ↔ Disjoint (p.1 : Set X) p.2 ∧ ∃ x : X, (p.1 : Set X) = {x} :=
  Iff.rfl

/-- Inclusion $\mathcal{T}_3(X) \subseteq \mathcal{T}_4(X)$. -/
theorem t3Pairs_subset_t4Pairs {X : Type*} [TopologicalSpace X] : T3Pairs X ⊆ T4Pairs X :=
  fun _ hp ↦ hp.1

/-- The subspace $\mathcal{T}_2(X) = \{(F_1, F_2) \in \mathcal{T}_4(X) \mid
F_1, F_2 \text{ are singletons}\}$. -/
def T2Pairs (X : Type*) [TopologicalSpace X] : Set (VietorisCloseds X × VietorisCloseds X) :=
  {p | Disjoint (p.1 : Set X) p.2 ∧ (∃ x : X, (p.1 : Set X) = {x}) ∧
    (∃ y : X, (p.2 : Set X) = {y})}

/-- Definitional unfolding of `T2Pairs`. -/
theorem t2Pairs_def (X : Type*) [TopologicalSpace X] :
    T2Pairs X =
      {p : VietorisCloseds X × VietorisCloseds X |
        Disjoint (p.1 : Set X) p.2 ∧ (∃ x : X, (p.1 : Set X) = {x}) ∧
          (∃ y : X, (p.2 : Set X) = {y})} := by
  rfl

@[simp]
theorem mem_t2Pairs_iff {X : Type*} [TopologicalSpace X]
    {p : VietorisCloseds X × VietorisCloseds X} :
    p ∈ T2Pairs X ↔
      Disjoint (p.1 : Set X) p.2 ∧ (∃ x : X, (p.1 : Set X) = {x}) ∧
        (∃ y : X, (p.2 : Set X) = {y}) :=
  Iff.rfl

/-- Inclusion $\mathcal{T}_2(X) \subseteq \mathcal{T}_3(X)$. -/
theorem t2Pairs_subset_t3Pairs {X : Type*} [TopologicalSpace X] : T2Pairs X ⊆ T3Pairs X :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- Inclusion $\mathcal{T}_2(X) \subseteq \mathcal{T}_4(X)$. -/
theorem t2Pairs_subset_t4Pairs {X : Type*} [TopologicalSpace X] : T2Pairs X ⊆ T4Pairs X :=
  t2Pairs_subset_t3Pairs.trans t3Pairs_subset_t4Pairs

/-- The point-closed separation domain $\{(x, B) \in X \times \mathrm{Cld}(X) \mid
x \notin B\}$. -/
def pointClosed (X : Type*) [TopologicalSpace X] : Set (X × VietorisCloseds X) :=
  {p | p.1 ∉ (p.2 : Set X)}

/-- Definitional unfolding of `pointClosed`. -/
theorem pointClosed_def (X : Type*) [TopologicalSpace X] :
    pointClosed X = {p : X × VietorisCloseds X | p.1 ∉ (p.2 : Set X)} := by
  rfl

@[simp]
theorem mem_pointClosed_iff {X : Type*} [TopologicalSpace X] {p : X × VietorisCloseds X} :
    p ∈ pointClosed X ↔ p.1 ∉ (p.2 : Set X) :=
  Iff.rfl

end DomainSubspaces

/-! ### Continuous Separation Axioms $CT_1, CT_2, CT_3, CT_4$ -/

section SeparationPredicates

/-- Predicate that $\phi : \mathcal{T}_4(X) \to \mathrm{Cld}(X)^2$ is a $CT_4$-map for
$X$: $\phi$ is continuous and for every $(F_1, F_2) \in \mathcal{T}_4(X)$,
$\phi_1(F_1, F_2) \cup \phi_2(F_1, F_2) = X$ and $F_j \cap \phi_j(F_1, F_2) = \emptyset$. -/
def IsCT4Map (X : Type*) [TopologicalSpace X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) : Prop :=
  Continuous φ ∧
    ∀ p : T4Pairs X,
      ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
        Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2

/-- Definitional unfolding of `IsCT4Map`. -/
theorem isCT4Map_def (X : Type*) [TopologicalSpace X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) :
    IsCT4Map X φ =
      (Continuous φ ∧
        ∀ p : T4Pairs X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2) := by
  rfl

@[simp]
theorem isCT4Map_iff {X : Type*} [TopologicalSpace X]
    {φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X} :
    IsCT4Map X φ ↔
      Continuous φ ∧
        ∀ p : T4Pairs X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2 :=
  Iff.rfl

/-- Predicate that $\phi : \mathcal{T}_3(X) \to \mathrm{Cld}(X)^2$ is a $CT_3$-map for
$X$. -/
def IsCT3Map (X : Type*) [TopologicalSpace X]
    (φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X) : Prop :=
  Continuous φ ∧
    ∀ p : T3Pairs X,
      ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
        Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2

/-- Definitional unfolding of `IsCT3Map`. -/
theorem isCT3Map_def (X : Type*) [TopologicalSpace X]
    (φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X) :
    IsCT3Map X φ =
      (Continuous φ ∧
        ∀ p : T3Pairs X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2) := by
  rfl

@[simp]
theorem isCT3Map_iff {X : Type*} [TopologicalSpace X]
    {φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X} :
    IsCT3Map X φ ↔
      Continuous φ ∧
        ∀ p : T3Pairs X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2 :=
  Iff.rfl

/-- Predicate that $\phi : \mathcal{T}_2(X) \to \mathrm{Cld}(X)^2$ is a $CT_2$-map for
$X$. -/
def IsCT2Map (X : Type*) [TopologicalSpace X]
    (φ : T2Pairs X → VietorisCloseds X × VietorisCloseds X) : Prop :=
  Continuous φ ∧
    ∀ p : T2Pairs X,
      ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
        Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2

/-- Definitional unfolding of `IsCT2Map`. -/
theorem isCT2Map_def (X : Type*) [TopologicalSpace X]
    (φ : T2Pairs X → VietorisCloseds X × VietorisCloseds X) :
    IsCT2Map X φ =
      (Continuous φ ∧
        ∀ p : T2Pairs X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2) := by
  rfl

@[simp]
theorem isCT2Map_iff {X : Type*} [TopologicalSpace X]
    {φ : T2Pairs X → VietorisCloseds X × VietorisCloseds X} :
    IsCT2Map X φ ↔
      Continuous φ ∧
        ∀ p : T2Pairs X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            Disjoint (p.1.1 : Set X) (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2 :=
  Iff.rfl

/-- Predicate that $\phi : X^2 \setminus \Delta(X) \to \mathrm{Cld}(X)^2$ is a
$CT_1$-map for $X$: $\phi$ is continuous and for every $(x_1, x_2) \in X^2 \setminus \Delta(X)$,
$x_1 \notin \phi_1(x_1, x_2)$, $x_2 \notin \phi_2(x_1, x_2)$, $x_1 \in \phi_2(x_1, x_2)$, and
$x_2 \in \phi_1(x_1, x_2)$. -/
def IsCT1Map (X : Type*) [TopologicalSpace X]
    (φ : offDiag X → VietorisCloseds X × VietorisCloseds X) : Prop :=
  Continuous φ ∧
    ∀ p : offDiag X,
      p.1.1 ∉ (φ p).1 ∧ p.1.2 ∉ (φ p).2 ∧ p.1.1 ∈ (φ p).2 ∧ p.1.2 ∈ (φ p).1

/-- Definitional unfolding of `IsCT1Map`. -/
theorem isCT1Map_def (X : Type*) [TopologicalSpace X]
    (φ : offDiag X → VietorisCloseds X × VietorisCloseds X) :
    IsCT1Map X φ =
      (Continuous φ ∧
        ∀ p : offDiag X,
          p.1.1 ∉ (φ p).1 ∧ p.1.2 ∉ (φ p).2 ∧ p.1.1 ∈ (φ p).2 ∧ p.1.2 ∈ (φ p).1) := by
  rfl

@[simp]
theorem isCT1Map_iff {X : Type*} [TopologicalSpace X]
    {φ : offDiag X → VietorisCloseds X × VietorisCloseds X} :
    IsCT1Map X φ ↔
      Continuous φ ∧
        ∀ p : offDiag X,
          p.1.1 ∉ (φ p).1 ∧ p.1.2 ∉ (φ p).2 ∧ p.1.1 ∈ (φ p).2 ∧ p.1.2 ∈ (φ p).1 :=
  Iff.rfl

/-- Continuously $T_4$ ($CT_4$) topological space (over a $T_1$ space). -/
class CT4Space (X : Type*) [TopologicalSpace X] [T1Space X] : Prop where
  /-- Existence of a continuous $T_4$-map on $\mathcal{T}_4(X)$. -/
  exists_ct4Map : ∃ φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X, IsCT4Map X φ

/-- Equivalence characterization of `CT4Space`. -/
@[simp]
theorem ct4Space_iff (X : Type*) [TopologicalSpace X] [T1Space X] :
    CT4Space X ↔ ∃ φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X, IsCT4Map X φ :=
  ⟨fun h ↦ h.exists_ct4Map, fun h ↦ ⟨h⟩⟩

/-- Continuously $T_3$ ($CT_3$) topological space (over a $T_1$ space). -/
class CT3Space (X : Type*) [TopologicalSpace X] [T1Space X] : Prop where
  /-- Existence of a continuous $T_3$-map on $\mathcal{T}_3(X)$. -/
  exists_ct3Map : ∃ φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X, IsCT3Map X φ

/-- Equivalence characterization of `CT3Space`. -/
@[simp]
theorem ct3Space_iff (X : Type*) [TopologicalSpace X] [T1Space X] :
    CT3Space X ↔ ∃ φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X, IsCT3Map X φ :=
  ⟨fun h ↦ h.exists_ct3Map, fun h ↦ ⟨h⟩⟩

/-- Continuously $T_2$ ($CT_2$) topological space (over a $T_1$ space). -/
class CT2Space (X : Type*) [TopologicalSpace X] [T1Space X] : Prop where
  /-- Existence of a continuous $T_2$-map on $\mathcal{T}_2(X)$. -/
  exists_ct2Map : ∃ φ : T2Pairs X → VietorisCloseds X × VietorisCloseds X, IsCT2Map X φ

/-- Equivalence characterization of `CT2Space`. -/
@[simp]
theorem ct2Space_iff (X : Type*) [TopologicalSpace X] [T1Space X] :
    CT2Space X ↔ ∃ φ : T2Pairs X → VietorisCloseds X × VietorisCloseds X, IsCT2Map X φ :=
  ⟨fun h ↦ h.exists_ct2Map, fun h ↦ ⟨h⟩⟩

/-- Continuously $T_1$ ($CT_1$) topological space. -/
class CT1Space (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a continuous $T_1$-map on $X^2 \setminus \Delta(X)$. -/
  exists_ct1Map : ∃ φ : offDiag X → VietorisCloseds X × VietorisCloseds X, IsCT1Map X φ

/-- Equivalence characterization of `CT1Space`. -/
@[simp]
theorem ct1Space_iff (X : Type*) [TopologicalSpace X] :
    CT1Space X ↔ ∃ φ : offDiag X → VietorisCloseds X × VietorisCloseds X, IsCT1Map X φ :=
  ⟨fun h ↦ h.exists_ct1Map, fun h ↦ ⟨h⟩⟩

end SeparationPredicates

/-! ### Remark 1 Homeomorphisms and Coordinate Formulations -/

section RemarkOne

/-- Point-closed form of a $CT_3$-map on `pointClosed X`. -/
def IsCT3MapPoint (X : Type*) [TopologicalSpace X]
    (φ : pointClosed X → VietorisCloseds X × VietorisCloseds X) : Prop :=
  Continuous φ ∧
    ∀ p : pointClosed X,
      ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
        p.1.1 ∉ (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2

/-- Definitional unfolding of `IsCT3MapPoint`. -/
theorem isCT3MapPoint_def (X : Type*) [TopologicalSpace X]
    (φ : pointClosed X → VietorisCloseds X × VietorisCloseds X) :
    IsCT3MapPoint X φ =
      (Continuous φ ∧
        ∀ p : pointClosed X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            p.1.1 ∉ (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2) := by
  rfl

@[simp]
theorem isCT3MapPoint_iff {X : Type*} [TopologicalSpace X]
    {φ : pointClosed X → VietorisCloseds X × VietorisCloseds X} :
    IsCT3MapPoint X φ ↔
      Continuous φ ∧
        ∀ p : pointClosed X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧
            p.1.1 ∉ (φ p).1 ∧ Disjoint (p.1.2 : Set X) (φ p).2 :=
  Iff.rfl

/-- Off-diagonal form of a $CT_2$-map on `offDiag X`. -/
def IsCT2MapOffDiag (X : Type*) [TopologicalSpace X]
    (φ : offDiag X → VietorisCloseds X × VietorisCloseds X) : Prop :=
  Continuous φ ∧
    ∀ p : offDiag X,
      ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧ p.1.2 ∉ (φ p).2

/-- Definitional unfolding of `IsCT2MapOffDiag`. -/
theorem isCT2MapOffDiag_def (X : Type*) [TopologicalSpace X]
    (φ : offDiag X → VietorisCloseds X × VietorisCloseds X) :
    IsCT2MapOffDiag X φ =
      (Continuous φ ∧
        ∀ p : offDiag X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧ p.1.2 ∉ (φ p).2) := by
  rfl

@[simp]
theorem isCT2MapOffDiag_iff {X : Type*} [TopologicalSpace X]
    {φ : offDiag X → VietorisCloseds X × VietorisCloseds X} :
    IsCT2MapOffDiag X φ ↔
      Continuous φ ∧
        ∀ p : offDiag X,
          ((φ p).1 : Set X) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧ p.1.2 ∉ (φ p).2 :=
  Iff.rfl

private noncomputable def extractSingleton {X : Type*} [TopologicalSpace X]
    (p : T3Pairs X) : X :=
  Classical.choose p.2.2

private lemma extractSingleton_spec {X : Type*} [TopologicalSpace X]
    (p : T3Pairs X) :
    (p.1.1 : Set X) = {extractSingleton p} :=
  Classical.choose_spec p.2.2

private lemma mem_extractSingleton {X : Type*} [TopologicalSpace X]
    (p : T3Pairs X) :
    extractSingleton p ∈ (p.1.1 : Set X) := by
  rw [extractSingleton_spec p]
  exact Set.mem_singleton _

/-- Remark 1: For a $T_1$-space $X$, the space $\mathcal{T}_3(X)$ is homeomorphic to
$\{(x, B) \in X \times \mathrm{Cld}(X) \mid x \notin B\}$. -/
noncomputable def t3PairsHomeomorphPointClosed (X : Type*) [TopologicalSpace X] [T1Space X] :
    T3Pairs X ≃ₜ pointClosed X where
  toFun p :=
    ⟨(extractSingleton p, p.1.2), by
      have hdisj := p.2.1
      exact Set.disjoint_left.mp hdisj (mem_extractSingleton p)⟩
  invFun q :=
    ⟨(VietorisCloseds.singleton q.1.1, q.1.2),
      ⟨Set.disjoint_singleton_left.mpr q.2, q.1.1, VietorisCloseds.coe_singleton q.1.1⟩⟩
  left_inv p := by
    apply Subtype.ext
    ext1
    · exact SetLike.coe_injective (by simp [extractSingleton_spec p])
    · rfl
  right_inv q := by
    apply Subtype.ext
    ext1
    · have h : (VietorisCloseds.singleton q.1.1 : Set X) = {q.1.1} :=
        VietorisCloseds.coe_singleton q.1.1
      have h' : {extractSingleton ⟨(VietorisCloseds.singleton q.1.1, q.1.2),
          ⟨Set.disjoint_singleton_left.mpr q.2, q.1.1, h⟩⟩} = ({q.1.1} : Set X) := by
        rw [← extractSingleton_spec]
        exact h
      exact Set.singleton_eq_singleton_iff.mp h'
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · have hcomp : (fun p : T3Pairs X ↦ VietorisCloseds.singleton (extractSingleton p)) =
          fun p ↦ p.1.1 := by
        ext1 p
        exact SetLike.coe_injective (by simp [extractSingleton_spec p])
      have hcont :
          Continuous (fun p : T3Pairs X ↦ VietorisCloseds.singleton (extractSingleton p)) :=
        hcomp ▸ continuous_fst.comp continuous_subtype_val
      exact (VietorisCloseds.isEmbedding_singleton (X := X)).continuous_iff.mpr hcont
    · exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact VietorisCloseds.continuous_singleton.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val

@[simp]
theorem t3PairsHomeomorphPointClosed_symm_apply {X : Type*} [TopologicalSpace X] [T1Space X]
    (q : pointClosed X) :
    ((t3PairsHomeomorphPointClosed X).symm q : VietorisCloseds X × VietorisCloseds X) =
      (VietorisCloseds.singleton q.1.1, q.1.2) := by
  rfl

@[simp]
theorem coe_t3PairsHomeomorphPointClosed_fst {X : Type*} [TopologicalSpace X] [T1Space X]
    (p : T3Pairs X) :
    ({((t3PairsHomeomorphPointClosed X p).1.1)} : Set X) = p.1.1 :=
  (extractSingleton_spec p).symm

@[simp]
theorem t3PairsHomeomorphPointClosed_snd {X : Type*} [TopologicalSpace X] [T1Space X]
    (p : T3Pairs X) :
    (t3PairsHomeomorphPointClosed X p).1.2 = p.1.2 := by
  rfl

private noncomputable def extractSingletonTwoLeft {X : Type*} [TopologicalSpace X]
    (p : T2Pairs X) : X :=
  Classical.choose p.2.2.1

private noncomputable def extractSingletonTwoRight {X : Type*} [TopologicalSpace X]
    (p : T2Pairs X) : X :=
  Classical.choose p.2.2.2

private lemma extractSingletonTwoLeft_spec {X : Type*} [TopologicalSpace X]
    (p : T2Pairs X) :
    (p.1.1 : Set X) = {extractSingletonTwoLeft p} :=
  Classical.choose_spec p.2.2.1

private lemma extractSingletonTwoRight_spec {X : Type*} [TopologicalSpace X]
    (p : T2Pairs X) :
    (p.1.2 : Set X) = {extractSingletonTwoRight p} :=
  Classical.choose_spec p.2.2.2

/-- Remark 1: For a $T_1$-space $X$, the space $\mathcal{T}_2(X)$ is homeomorphic to
$X^2 \setminus \Delta(X)$. -/
noncomputable def t2PairsHomeomorphOffDiag (X : Type*) [TopologicalSpace X] [T1Space X] :
    T2Pairs X ≃ₜ offDiag X where
  toFun p :=
    ⟨(extractSingletonTwoLeft p, extractSingletonTwoRight p), fun heq ↦ by
      dsimp at heq
      have h1 : extractSingletonTwoLeft p ∈ (p.1.1 : Set X) := by
        rw [extractSingletonTwoLeft_spec p]; exact Set.mem_singleton _
      have h2 : extractSingletonTwoRight p ∈ (p.1.2 : Set X) := by
        rw [extractSingletonTwoRight_spec p]; exact Set.mem_singleton _
      rw [heq] at h1
      exact Set.disjoint_left.mp p.2.1 h1 h2⟩
  invFun q :=
    ⟨(VietorisCloseds.singleton q.1.1, VietorisCloseds.singleton q.1.2),
      ⟨by
        rw [VietorisCloseds.coe_singleton, VietorisCloseds.coe_singleton]
        exact Set.disjoint_singleton.mpr q.2,
        ⟨q.1.1, VietorisCloseds.coe_singleton q.1.1⟩,
        ⟨q.1.2, VietorisCloseds.coe_singleton q.1.2⟩⟩⟩
  left_inv p := by
    apply Subtype.ext
    ext1
    · exact SetLike.coe_injective (by simp [extractSingletonTwoLeft_spec p])
    · exact SetLike.coe_injective (by simp [extractSingletonTwoRight_spec p])
  right_inv q := by
    apply Subtype.ext
    ext1
    · have h1 : (VietorisCloseds.singleton q.1.1 : Set X) = {q.1.1} :=
        VietorisCloseds.coe_singleton q.1.1
      have h2 : (VietorisCloseds.singleton q.1.2 : Set X) = {q.1.2} :=
        VietorisCloseds.coe_singleton q.1.2
      have hmem : (VietorisCloseds.singleton q.1.1, VietorisCloseds.singleton q.1.2) ∈
          T2Pairs X := by
        refine ⟨?_, ⟨q.1.1, h1⟩, ⟨q.1.2, h2⟩⟩
        rw [h1, h2]
        exact Set.disjoint_singleton.mpr q.2
      have h1' : {extractSingletonTwoLeft ⟨(VietorisCloseds.singleton q.1.1,
          VietorisCloseds.singleton q.1.2), hmem⟩} = ({q.1.1} : Set X) := by
        rw [← extractSingletonTwoLeft_spec]; exact h1
      exact Set.singleton_eq_singleton_iff.mp h1'
    · have h1 : (VietorisCloseds.singleton q.1.1 : Set X) = {q.1.1} :=
        VietorisCloseds.coe_singleton q.1.1
      have h2 : (VietorisCloseds.singleton q.1.2 : Set X) = {q.1.2} :=
        VietorisCloseds.coe_singleton q.1.2
      have hmem : (VietorisCloseds.singleton q.1.1, VietorisCloseds.singleton q.1.2) ∈
          T2Pairs X := by
        refine ⟨?_, ⟨q.1.1, h1⟩, ⟨q.1.2, h2⟩⟩
        rw [h1, h2]
        exact Set.disjoint_singleton.mpr q.2
      have h2' : {extractSingletonTwoRight ⟨(VietorisCloseds.singleton q.1.1,
          VietorisCloseds.singleton q.1.2), hmem⟩} = ({q.1.2} : Set X) := by
        rw [← extractSingletonTwoRight_spec]; exact h2
      exact Set.singleton_eq_singleton_iff.mp h2'
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · have hcomp :
          (fun p : T2Pairs X ↦ VietorisCloseds.singleton (extractSingletonTwoLeft p)) =
            fun p ↦ p.1.1 := by
        ext1 p
        exact SetLike.coe_injective (by simp [extractSingletonTwoLeft_spec p])
      have hcont :
          Continuous (fun p : T2Pairs X ↦ VietorisCloseds.singleton (extractSingletonTwoLeft p)) :=
        hcomp ▸ continuous_fst.comp continuous_subtype_val
      exact (VietorisCloseds.isEmbedding_singleton (X := X)).continuous_iff.mpr hcont
    · have hcomp :
          (fun p : T2Pairs X ↦ VietorisCloseds.singleton (extractSingletonTwoRight p)) =
            fun p ↦ p.1.2 := by
        ext1 p
        exact SetLike.coe_injective (by simp [extractSingletonTwoRight_spec p])
      have hcont :
          Continuous
            (fun p : T2Pairs X ↦ VietorisCloseds.singleton (extractSingletonTwoRight p)) :=
        hcomp ▸ continuous_snd.comp continuous_subtype_val
      exact (VietorisCloseds.isEmbedding_singleton (X := X)).continuous_iff.mpr hcont
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact VietorisCloseds.continuous_singleton.comp (continuous_fst.comp continuous_subtype_val)
    · exact VietorisCloseds.continuous_singleton.comp (continuous_snd.comp continuous_subtype_val)

@[simp]
theorem t2PairsHomeomorphOffDiag_symm_apply {X : Type*} [TopologicalSpace X] [T1Space X]
    (q : offDiag X) :
    ((t2PairsHomeomorphOffDiag X).symm q : VietorisCloseds X × VietorisCloseds X) =
      (VietorisCloseds.singleton q.1.1, VietorisCloseds.singleton q.1.2) := by
  rfl

@[simp]
theorem coe_t2PairsHomeomorphOffDiag_fst {X : Type*} [TopologicalSpace X] [T1Space X]
    (p : T2Pairs X) :
    ({((t2PairsHomeomorphOffDiag X p).1.1)} : Set X) = p.1.1 :=
  (extractSingletonTwoLeft_spec p).symm

@[simp]
theorem coe_t2PairsHomeomorphOffDiag_snd {X : Type*} [TopologicalSpace X] [T1Space X]
    (p : T2Pairs X) :
    ({((t2PairsHomeomorphOffDiag X p).1.2)} : Set X) = p.1.2 :=
  (extractSingletonTwoRight_spec p).symm

/-- Equivalence between `CT3Space X` and existence of a continuous map on `pointClosed X`. -/
theorem ct3Space_iff_pointClosed (X : Type*) [TopologicalSpace X] [T1Space X] :
    CT3Space X ↔
      ∃ φ : pointClosed X → VietorisCloseds X × VietorisCloseds X, IsCT3MapPoint X φ := by
  rw [ct3Space_iff]
  constructor
  · rintro ⟨φ, hcont, hsep⟩
    refine ⟨φ ∘ (t3PairsHomeomorphPointClosed X).symm,
      hcont.comp (t3PairsHomeomorphPointClosed X).symm.continuous, fun q ↦ ?_⟩
    simpa using hsep ((t3PairsHomeomorphPointClosed X).symm q)
  · rintro ⟨ψ, hcont, hsep⟩
    refine ⟨ψ ∘ t3PairsHomeomorphPointClosed X,
      hcont.comp (t3PairsHomeomorphPointClosed X).continuous, fun p ↦ ?_⟩
    have hq := hsep (t3PairsHomeomorphPointClosed X p)
    refine ⟨hq.1, ?_, hq.2.2⟩
    rw [← coe_t3PairsHomeomorphPointClosed_fst p]
    exact Set.disjoint_singleton_left.mpr hq.2.1

/-- Equivalence between `CT2Space X` and existence of a continuous map on `offDiag X`. -/
theorem ct2Space_iff_offDiag (X : Type*) [TopologicalSpace X] [T1Space X] :
    CT2Space X ↔ ∃ φ : offDiag X → VietorisCloseds X × VietorisCloseds X, IsCT2MapOffDiag X φ := by
  rw [ct2Space_iff]
  constructor
  · rintro ⟨φ, hcont, hsep⟩
    refine ⟨φ ∘ (t2PairsHomeomorphOffDiag X).symm,
      hcont.comp (t2PairsHomeomorphOffDiag X).symm.continuous, fun q ↦ ?_⟩
    have hq := hsep ((t2PairsHomeomorphOffDiag X).symm q)
    refine ⟨hq.1, ?_, ?_⟩
    · simpa using hq.2.1
    · simpa using hq.2.2
  · rintro ⟨ψ, hcont, hsep⟩
    refine ⟨ψ ∘ t2PairsHomeomorphOffDiag X,
      hcont.comp (t2PairsHomeomorphOffDiag X).continuous, fun p ↦ ?_⟩
    have hq := hsep (t2PairsHomeomorphOffDiag X p)
    refine ⟨hq.1, ?_, ?_⟩
    · rw [← coe_t2PairsHomeomorphOffDiag_fst p]
      exact Set.disjoint_singleton_left.mpr hq.2.1
    · rw [← coe_t2PairsHomeomorphOffDiag_snd p]
      exact Set.disjoint_singleton_left.mpr hq.2.2

end RemarkOne

/-! ### Homeomorphism Transfer of Vietoris Hyperspaces and $CT_i$ -/

section HomeomorphTransfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pushforward of a nonempty closed subset along a homeomorphism. -/
def vietorisClosedsMap (e : X ≃ₜ Y) (A : VietorisCloseds X) : VietorisCloseds Y :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨e '' (A : Set X), (e.isClosed_image).mpr A.isClosed⟩, A.nonempty.image e⟩

/-- Definitional unfolding of `vietorisClosedsMap`. -/
theorem vietorisClosedsMap_def (e : X ≃ₜ Y) (A : VietorisCloseds X) :
    vietorisClosedsMap e A =
      VietorisCloseds.ofNonemptyCloseds
        ⟨⟨e '' (A : Set X), (e.isClosed_image).mpr A.isClosed⟩, A.nonempty.image e⟩ := by
  rfl

@[simp]
theorem coe_vietorisClosedsMap (e : X ≃ₜ Y) (A : VietorisCloseds X) :
    (vietorisClosedsMap e A : Set Y) = e '' (A : Set X) := by
  rfl

private lemma continuous_vietorisClosedsMap (e : X ≃ₜ Y) :
    Continuous (vietorisClosedsMap e : VietorisCloseds X → VietorisCloseds Y) := by
  rw [NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  have hpre : vietorisClosedsMap e ⁻¹' NonemptyCloseds.VietorisSubspace.splitOpen U₀ U =
      NonemptyCloseds.VietorisSubspace.splitOpen (e ⁻¹' U₀) (fun i ↦ e ⁻¹' U i) := by
    ext A
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff,
      coe_vietorisClosedsMap, Set.image_subset_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    constructor
    · rintro ⟨y, ⟨x, hxA, rfl⟩, hyU⟩
      exact ⟨x, hxA, hyU⟩
    · rintro ⟨x, hxA, hxU⟩
      exact ⟨e x, ⟨x, hxA, rfl⟩, hxU⟩
  rw [hpre]
  exact NonemptyCloseds.VietorisSubspace.isOpen_splitOpen (hU₀.preimage e.continuous)
    (fun i ↦ (hU i).preimage e.continuous)

/-- Induced homeomorphism between Vietoris hyperspaces $\mathrm{Cld}(X) \simeqₜ
\mathrm{Cld}(Y)$. -/
def vietorisClosedsHomeomorph (e : X ≃ₜ Y) : VietorisCloseds X ≃ₜ VietorisCloseds Y where
  toFun := vietorisClosedsMap e
  invFun := vietorisClosedsMap e.symm
  left_inv A := by
    apply SetLike.coe_injective
    ext x
    simp
  right_inv B := by
    apply SetLike.coe_injective
    ext y
    simp
  continuous_toFun := continuous_vietorisClosedsMap e
  continuous_invFun := continuous_vietorisClosedsMap e.symm

@[simp]
theorem coe_vietorisClosedsHomeomorph (e : X ≃ₜ Y) (A : VietorisCloseds X) :
    (vietorisClosedsHomeomorph e A : Set Y) = e '' (A : Set X) := by
  rfl

@[simp]
theorem coe_vietorisClosedsHomeomorph_symm (e : X ≃ₜ Y) (B : VietorisCloseds Y) :
    ((vietorisClosedsHomeomorph e).symm B : Set X) = e.symm '' (B : Set Y) := by
  rfl

private lemma disjoint_image_symm {A B : Set Y} (e : X ≃ₜ Y) (h : Disjoint A B) :
    Disjoint (e.symm '' A) (e.symm '' B) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
  rw [e.symm.injective heq] at hy₂
  exact Set.disjoint_left.mp h hy₁ hy₂

private lemma disjoint_of_disjoint_symm_image {A : Set Y} {C : Set X} (e : X ≃ₜ Y)
    (h : Disjoint (e.symm '' A) C) : Disjoint A (e '' C) := by
  refine Set.disjoint_left.mpr ?_
  rintro y hyA ⟨x, hxC, rfl⟩
  exact Set.disjoint_left.mp h ⟨e x, hyA, e.symm_apply_apply x⟩ hxC

/-- Homeomorphic transfer of `CT4Space`. -/
theorem ct4Space_of_homeomorph (e : X ≃ₜ Y) [T1Space X] [T1Space Y] [h : CT4Space X] :
    CT4Space Y := by
  rw [ct4Space_iff] at h ⊢
  obtain ⟨φ, hcont, hsep⟩ := h
  let he := vietorisClosedsHomeomorph e
  let liftT4 : T4Pairs Y → T4Pairs X := fun q ↦
    ⟨(he.symm q.1.1, he.symm q.1.2), by simpa [he] using disjoint_image_symm e q.2⟩
  have hcont_lift : Continuous liftT4 := Continuous.subtype_mk
    ((he.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (he.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  refine ⟨fun q ↦ (he (φ (liftT4 q)).1, he (φ (liftT4 q)).2),
    (he.continuous.prodMap he.continuous).comp (hcont.comp hcont_lift), fun q ↦ ?_⟩
  obtain ⟨hc, hd1, hd2⟩ := hsep (liftT4 q)
  refine ⟨?_, disjoint_of_disjoint_symm_image e hd1, disjoint_of_disjoint_symm_image e hd2⟩
  simp only [he, coe_vietorisClosedsHomeomorph, ← Set.image_union, hc, Set.image_univ]
  exact e.surjective.range_eq

/-- Homeomorphic transfer of `CT3Space`. -/
theorem ct3Space_of_homeomorph (e : X ≃ₜ Y) [T1Space X] [T1Space Y] [h : CT3Space X] :
    CT3Space Y := by
  rw [ct3Space_iff] at h ⊢
  obtain ⟨φ, hcont, hsep⟩ := h
  let he := vietorisClosedsHomeomorph e
  let liftT3 : T3Pairs Y → T3Pairs X := fun q ↦
    ⟨(he.symm q.1.1, he.symm q.1.2),
      ⟨by simpa [he] using disjoint_image_symm e q.2.1,
        by obtain ⟨y, hy⟩ := q.2.2; exact ⟨e.symm y, by simp [he, hy]⟩⟩⟩
  have hcont_lift : Continuous liftT3 := Continuous.subtype_mk
    ((he.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (he.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  refine ⟨fun q ↦ (he (φ (liftT3 q)).1, he (φ (liftT3 q)).2),
    (he.continuous.prodMap he.continuous).comp (hcont.comp hcont_lift), fun q ↦ ?_⟩
  obtain ⟨hc, hd1, hd2⟩ := hsep (liftT3 q)
  refine ⟨?_, disjoint_of_disjoint_symm_image e hd1, disjoint_of_disjoint_symm_image e hd2⟩
  simp only [he, coe_vietorisClosedsHomeomorph, ← Set.image_union, hc, Set.image_univ]
  exact e.surjective.range_eq

/-- Homeomorphic transfer of `CT2Space`. -/
theorem ct2Space_of_homeomorph (e : X ≃ₜ Y) [T1Space X] [T1Space Y] [h : CT2Space X] :
    CT2Space Y := by
  rw [ct2Space_iff] at h ⊢
  obtain ⟨φ, hcont, hsep⟩ := h
  let he := vietorisClosedsHomeomorph e
  let liftT2 : T2Pairs Y → T2Pairs X := fun q ↦
    ⟨(he.symm q.1.1, he.symm q.1.2),
      ⟨by simpa [he] using disjoint_image_symm e q.2.1,
        by obtain ⟨y₁, hy₁⟩ := q.2.2.1; exact ⟨e.symm y₁, by simp [he, hy₁]⟩,
        by obtain ⟨y₂, hy₂⟩ := q.2.2.2; exact ⟨e.symm y₂, by simp [he, hy₂]⟩⟩⟩
  have hcont_lift : Continuous liftT2 := Continuous.subtype_mk
    ((he.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (he.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  refine ⟨fun q ↦ (he (φ (liftT2 q)).1, he (φ (liftT2 q)).2),
    (he.continuous.prodMap he.continuous).comp (hcont.comp hcont_lift), fun q ↦ ?_⟩
  obtain ⟨hc, hd1, hd2⟩ := hsep (liftT2 q)
  refine ⟨?_, disjoint_of_disjoint_symm_image e hd1, disjoint_of_disjoint_symm_image e hd2⟩
  simp only [he, coe_vietorisClosedsHomeomorph, ← Set.image_union, hc, Set.image_univ]
  exact e.surjective.range_eq

/-- Homeomorphic transfer of `CT1Space`. -/
theorem ct1Space_of_homeomorph (e : X ≃ₜ Y) [h : CT1Space X] : CT1Space Y := by
  rw [ct1Space_iff] at h ⊢
  obtain ⟨φ, hcont, hsep⟩ := h
  let he := vietorisClosedsHomeomorph e
  let liftOff : offDiag Y → offDiag X := fun q ↦
    ⟨(e.symm q.1.1, e.symm q.1.2), fun heq ↦ q.2 (e.symm.injective heq)⟩
  have hcont_lift : Continuous liftOff := Continuous.subtype_mk
    ((e.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (e.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  refine ⟨fun q ↦ (he (φ (liftOff q)).1, he (φ (liftOff q)).2),
    (he.continuous.prodMap he.continuous).comp (hcont.comp hcont_lift), fun q ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsep (liftOff q)
  refine ⟨?_, ?_, ⟨e.symm q.1.1, h3, e.apply_symm_apply _⟩,
    ⟨e.symm q.1.2, h4, e.apply_symm_apply _⟩⟩
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = (liftOff q).1.1 :=
      (e.symm_apply_apply x).symm.trans (congrArg e.symm hxe)
    exact h1 (hx' ▸ hx)
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = (liftOff q).1.2 :=
      (e.symm_apply_apply x).symm.trans (congrArg e.symm hxe)
    exact h2 (hx' ▸ hx)

end HomeomorphTransfer

end Papers.arxiv_2608_13086
