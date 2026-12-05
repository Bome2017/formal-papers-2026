module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "The N-Prime Graph
   Question is equivalent to the Prime Graph Question", arXiv:2607.29105,
   https://arxiv.org/abs/2607.29105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.PartialAugmentationPower
public import Papers.arxiv_2607_29105.DoubleArrow

import PaperLib.Algebra.MonoidAlgebra.BermanHigman

/-!
# Graph Carriers, Questions (PQ/NPQ), and Partial-Augmentation Preliminaries

This module sets up the common vertex-set graph carriers and Section 2 partial-augmentation
preliminaries for Brecht F. Verbeken, *The $N$-Prime Graph Question is equivalent to the Prime
Graph Question* (`arXiv:2607.29105`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_29105.primeSpectrum_normalizedUnits_eq`, `primeSpectrumEquiv`:
  identification $\pi(V(\mathbb{Z}G)) = \pi(G)$ of the vertex sets of the graphs of
  $V(\mathbb{Z}G)$ and $G$ for every finite group $G$.
- `Papers.arxiv_2607_29105.normalizedUnitsPrimeGraph`, `normalizedUnitsNPrimeGraph`:
  the Gruenberg--Kegel prime graph $\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G))$ and $N$-prime graph
  $\Gamma_N(V(\mathbb{Z}G))$ transported onto the common vertex type `Monoid.primeSpectrum G`.
- `Papers.arxiv_2607_29105.PrimeGraphQuestion`, `NPrimeGraphQuestion`:
  the Prime Graph Question (PQ) and $N$-Prime Graph Question (NPQ) for a finite group $G$.
- `Papers.arxiv_2607_29105.conjClassesOfOrder`, `conjClassesOfOrderFinset`:
  the set/finset $\mathcal{C}_p(G)$ of conjugacy classes of elements of order $p$.
- `Papers.arxiv_2607_29105.partialAug_eq_zero_of_notMem_conjClassesOfOrder`,
  `sum_partialAug_conjClassesOfOrder_eq_one` (eq. (3), `eq:support`): prime-order vanishing and
  unit-sum identities for partial augmentations.
- `Papers.arxiv_2607_29105.partialAug_units_conj` (eq. (4), `eq:conjugation`): invariance of
  partial augmentations under conjugation by units of $\mathbb{Z}G$ via additive commutators.
- `Papers.arxiv_2607_29105.zpowPermOfConjClasses`, `partialAug_zpow_of_coprime` (Lemma 2.2,
  `lem:power`): the permutation $C \mapsto C^r$ on $\mathcal{C}_p(G)$ and the coprime-power
  formula $\varepsilon_C(u^r) = \varepsilon_{C^{r^{-1}}}(u)$.
-/

public section

namespace Papers.arxiv_2607_29105

/-! ### 1. Common vertex set and transported graphs for `V(ℤG)` -/

/-- For any finite group `G`, the prime spectrum of the normalized unit group `V(ℤG)` coincides
with the prime spectrum of `G`. -/
theorem primeSpectrum_normalizedUnits_eq (G : Type*) [Group G] [Finite G] :
    Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G) = Monoid.primeSpectrum G :=
  MonoidAlgebra.primeSpectrum_normalizedUnits

/-- Canonical equivalence between the prime-spectrum vertex types of `V(ℤG)` and `G` for a
finite group `G`. -/
def primeSpectrumEquiv (G : Type*) [Group G] [Finite G] :
    Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G) ≃ Monoid.primeSpectrum G where
  toFun p := ⟨p.1, primeSpectrum_normalizedUnits_eq G ▸ p.2⟩
  invFun p := ⟨p.1, (primeSpectrum_normalizedUnits_eq G).symm ▸ p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `primeSpectrumEquiv G` preserves the underlying prime number. -/
@[simp]
theorem coe_primeSpectrumEquiv_apply (G : Type*) [Group G] [Finite G]
    (p : Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G)) :
    (primeSpectrumEquiv G p : ℕ) = p := by
  rfl

/-- Applying `(primeSpectrumEquiv G).symm` preserves the underlying prime number. -/
@[simp]
theorem coe_primeSpectrumEquiv_symm_apply (G : Type*) [Group G] [Finite G]
    (p : Monoid.primeSpectrum G) :
    ((primeSpectrumEquiv G).symm p : ℕ) = p := by
  rfl

/-- The Gruenberg--Kegel prime graph $\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G))$ transported onto the
common vertex set `Monoid.primeSpectrum G`. -/
def normalizedUnitsPrimeGraph (G : Type*) [Group G] [Finite G] :
    SimpleGraph (Monoid.primeSpectrum G) where
  Adj p q :=
    (Monoid.primeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj
      ((primeSpectrumEquiv G).symm p) ((primeSpectrumEquiv G).symm q)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦
    (Monoid.primeGraph (MonoidAlgebra.normalizedUnits ℤ G)).loopless.irrefl _ h⟩

/-- Definitional expansion of `normalizedUnitsPrimeGraph`. -/
theorem normalizedUnitsPrimeGraph_def (G : Type*) [Group G] [Finite G] :
    normalizedUnitsPrimeGraph G =
      { Adj := fun p q ↦
          (Monoid.primeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj
            ((primeSpectrumEquiv G).symm p) ((primeSpectrumEquiv G).symm q)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦
          (Monoid.primeGraph (MonoidAlgebra.normalizedUnits ℤ G)).loopless.irrefl _ h⟩ } := by
  rfl

/-- Adjacency characterization for `normalizedUnitsPrimeGraph`. -/
@[simp]
theorem normalizedUnitsPrimeGraph_adj_iff (G : Type*) [Group G] [Finite G]
    (p q : Monoid.primeSpectrum G) :
    (normalizedUnitsPrimeGraph G).Adj p q ↔
      (Monoid.primeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj
        ((primeSpectrumEquiv G).symm p) ((primeSpectrumEquiv G).symm q) := by
  rfl

/-- Canonical graph isomorphism between `Monoid.primeGraph (normalizedUnits ℤ G)` and its
transported counterpart `normalizedUnitsPrimeGraph G`. -/
def normalizedUnitsPrimeGraphIso (G : Type*) [Group G] [Finite G] :
    Monoid.primeGraph (MonoidAlgebra.normalizedUnits ℤ G) ≃g normalizedUnitsPrimeGraph G where
  toEquiv := primeSpectrumEquiv G
  map_rel_iff' := by
    intro p q
    simp

/-- Forward application of `normalizedUnitsPrimeGraphIso` preserves the prime value. -/
@[simp]
theorem coe_normalizedUnitsPrimeGraphIso_apply (G : Type*) [Group G] [Finite G]
    (p : Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G)) :
    (normalizedUnitsPrimeGraphIso G p : ℕ) = p := by
  rfl

/-- Edge-set membership in `normalizedUnitsPrimeGraph G` corresponds to distinctness and an element
of order `(p : ℕ) * (q : ℕ)` in `V(ℤG)`. -/
theorem mem_edgeSet_normalizedUnitsPrimeGraph_iff (G : Type*) [Group G] [Finite G]
    (p q : Monoid.primeSpectrum G) :
    s(p, q) ∈ (normalizedUnitsPrimeGraph G).edgeSet ↔
      (p : ℕ) ≠ (q : ℕ) ∧
        (p : ℕ) * (q : ℕ) ∈ Monoid.orderSpectrum (MonoidAlgebra.normalizedUnits ℤ G) := by
  simp [SimpleGraph.mem_edgeSet, Monoid.primeGraph_adj_iff]

/-- The $N$-prime graph $\Gamma_N(V(\mathbb{Z}G))$ transported onto the common vertex set
`Monoid.primeSpectrum G`. -/
def normalizedUnitsNPrimeGraph (G : Type*) [Group G] [Finite G] :
    Digraph (Monoid.primeSpectrum G) where
  Adj q p :=
    (Group.nPrimeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj
      ((primeSpectrumEquiv G).symm q) ((primeSpectrumEquiv G).symm p)

/-- Definitional expansion of `normalizedUnitsNPrimeGraph`. -/
theorem normalizedUnitsNPrimeGraph_def (G : Type*) [Group G] [Finite G] :
    normalizedUnitsNPrimeGraph G =
      { Adj := fun q p ↦
          (Group.nPrimeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj
            ((primeSpectrumEquiv G).symm q) ((primeSpectrumEquiv G).symm p) } := by
  rfl

/-- Adjacency characterization for `normalizedUnitsNPrimeGraph`. -/
@[simp]
theorem normalizedUnitsNPrimeGraph_adj_iff (G : Type*) [Group G] [Finite G]
    (q p : Monoid.primeSpectrum G) :
    (normalizedUnitsNPrimeGraph G).Adj q p ↔
      (Group.nPrimeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj
        ((primeSpectrumEquiv G).symm q) ((primeSpectrumEquiv G).symm p) := by
  rfl

/-- Canonical digraph isomorphism between `Group.nPrimeGraph (normalizedUnits ℤ G)` and
`normalizedUnitsNPrimeGraph G`. -/
def normalizedUnitsNPrimeGraphIso (G : Type*) [Group G] [Finite G] :
    (Group.nPrimeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Iso
      (normalizedUnitsNPrimeGraph G) where
  toEquiv := primeSpectrumEquiv G
  map_rel_iff' := by
    intro q p
    simp

/-- Forward application of `normalizedUnitsNPrimeGraphIso` preserves the prime value. -/
@[simp]
theorem coe_normalizedUnitsNPrimeGraphIso_apply (G : Type*) [Group G] [Finite G]
    (p : Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G)) :
    (normalizedUnitsNPrimeGraphIso G p : ℕ) = p := by
  rfl

/-- Arc-set membership in `normalizedUnitsNPrimeGraph G`. -/
theorem mem_arcSet_normalizedUnitsNPrimeGraph_iff (G : Type*) [Group G] [Finite G]
    (q p : Monoid.primeSpectrum G) :
    (q, p) ∈ (normalizedUnitsNPrimeGraph G).arcSet ↔
      (Group.nPrimeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj
        ((primeSpectrumEquiv G).symm q) ((primeSpectrumEquiv G).symm p) := by
  rfl

/-- Double-arrow principle on the transported graphs of `V(ℤG)`. -/
theorem double_arrow_normalizedUnits (G : Type*) [Group G] [Finite G]
    (p q : Monoid.primeSpectrum G) :
    s(p, q) ∈ (normalizedUnitsPrimeGraph G).edgeSet ↔
      (q, p) ∈ (normalizedUnitsNPrimeGraph G).arcSet ∧
        (p, q) ∈ (normalizedUnitsNPrimeGraph G).arcSet := by
  simpa [SimpleGraph.mem_edgeSet, Digraph.mem_arcSet_iff] using
    primeGraph_adj_iff_nPrimeGraph_adj_both
      ((primeSpectrumEquiv G).symm p) ((primeSpectrumEquiv G).symm q)

/-! ### 2. The Prime Graph Question and `N`-Prime Graph Question -/

/-- The **Prime Graph Question (PQ)** for a finite group `G`: whether
$\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G)) = \Gamma_{\mathrm{GK}}(G)$. -/
def PrimeGraphQuestion (G : Type*) [Group G] [Finite G] : Prop :=
  normalizedUnitsPrimeGraph G = Monoid.primeGraph G

/-- Definitional expansion of `PrimeGraphQuestion`. -/
theorem primeGraphQuestion_def (G : Type*) [Group G] [Finite G] :
    PrimeGraphQuestion G = (normalizedUnitsPrimeGraph G = Monoid.primeGraph G) := by
  rfl

/-- Adjacency form of the Prime Graph Question. -/
theorem primeGraphQuestion_iff_adj (G : Type*) [Group G] [Finite G] :
    PrimeGraphQuestion G ↔
      ∀ p q : Monoid.primeSpectrum G,
        (normalizedUnitsPrimeGraph G).Adj p q ↔ (Monoid.primeGraph G).Adj p q := by
  rw [primeGraphQuestion_def, SimpleGraph.ext_iff]
  exact ⟨fun h p q ↦ iff_of_eq (congrFun (congrFun h p) q),
    fun h ↦ funext₂ fun p q ↦ propext (h p q)⟩

/-- Edge-set form of the Prime Graph Question. -/
theorem primeGraphQuestion_iff_edgeSet (G : Type*) [Group G] [Finite G] :
    PrimeGraphQuestion G ↔
      (normalizedUnitsPrimeGraph G).edgeSet = (Monoid.primeGraph G).edgeSet := by
  rw [primeGraphQuestion_def, SimpleGraph.edgeSet_inj]

/-- Prime-number adjacency form of the Prime Graph Question independent of the vertex coercion. -/
theorem primeGraphQuestion_iff_exists_adj_nat (G : Type*) [Group G] [Finite G] :
    PrimeGraphQuestion G ↔
      ∀ p q : ℕ,
        (∃ hp hq, (Monoid.primeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj ⟨p, hp⟩ ⟨q, hq⟩) ↔
          (∃ hp hq, (Monoid.primeGraph G).Adj ⟨p, hp⟩ ⟨q, hq⟩) := by
  rw [primeGraphQuestion_iff_adj]
  constructor
  · intro h p q
    constructor
    · rintro ⟨hp, hq, hadj⟩
      have hp' : p ∈ Monoid.primeSpectrum G := primeSpectrum_normalizedUnits_eq G ▸ hp
      have hq' : q ∈ Monoid.primeSpectrum G := primeSpectrum_normalizedUnits_eq G ▸ hq
      have hsymm_p : (primeSpectrumEquiv G).symm ⟨p, hp'⟩ = ⟨p, hp⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨p, hp'⟩)
      have hsymm_q : (primeSpectrumEquiv G).symm ⟨q, hq'⟩ = ⟨q, hq⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨q, hq'⟩)
      have hadj' : (normalizedUnitsPrimeGraph G).Adj ⟨p, hp'⟩ ⟨q, hq'⟩ := by
        rw [normalizedUnitsPrimeGraph_adj_iff, hsymm_p, hsymm_q]
        exact hadj
      exact ⟨hp', hq', (h ⟨p, hp'⟩ ⟨q, hq'⟩).mp hadj'⟩
    · rintro ⟨hp, hq, hadj⟩
      have hp' : p ∈ Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G) :=
        (primeSpectrum_normalizedUnits_eq G).symm ▸ hp
      have hq' : q ∈ Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G) :=
        (primeSpectrum_normalizedUnits_eq G).symm ▸ hq
      have hsymm_p : (primeSpectrumEquiv G).symm ⟨p, hp⟩ = ⟨p, hp'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨p, hp⟩)
      have hsymm_q : (primeSpectrumEquiv G).symm ⟨q, hq⟩ = ⟨q, hq'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨q, hq⟩)
      have hadj' : (normalizedUnitsPrimeGraph G).Adj ⟨p, hp⟩ ⟨q, hq⟩ :=
        (h ⟨p, hp⟩ ⟨q, hq⟩).mpr hadj
      rw [normalizedUnitsPrimeGraph_adj_iff, hsymm_p, hsymm_q] at hadj'
      exact ⟨hp', hq', hadj'⟩
  · intro h p q
    have hnat := h (p : ℕ) (q : ℕ)
    constructor
    · intro hadj
      rw [normalizedUnitsPrimeGraph_adj_iff] at hadj
      obtain ⟨_, _, hadj'⟩ := hnat.mp ⟨_, _, hadj⟩
      exact hadj'
    · intro hadj
      obtain ⟨hp', hq', hadj'⟩ := hnat.mpr ⟨p.2, q.2, hadj⟩
      rw [normalizedUnitsPrimeGraph_adj_iff]
      have hsymm_p : (primeSpectrumEquiv G).symm p = ⟨(p : ℕ), hp'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G p)
      have hsymm_q : (primeSpectrumEquiv G).symm q = ⟨(q : ℕ), hq'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G q)
      rwa [hsymm_p, hsymm_q]

/-- The **$N$-Prime Graph Question (NPQ)** for a finite group `G`: whether
$\Gamma_N(V(\mathbb{Z}G)) = \Gamma_N(G)$. -/
def NPrimeGraphQuestion (G : Type*) [Group G] [Finite G] : Prop :=
  normalizedUnitsNPrimeGraph G = Group.nPrimeGraph G

/-- Definitional expansion of `NPrimeGraphQuestion`. -/
theorem nPrimeGraphQuestion_def (G : Type*) [Group G] [Finite G] :
    NPrimeGraphQuestion G = (normalizedUnitsNPrimeGraph G = Group.nPrimeGraph G) := by
  rfl

/-- Adjacency form of the `N`-Prime Graph Question. -/
theorem nPrimeGraphQuestion_iff_adj (G : Type*) [Group G] [Finite G] :
    NPrimeGraphQuestion G ↔
      ∀ q p : Monoid.primeSpectrum G,
        (normalizedUnitsNPrimeGraph G).Adj q p ↔ (Group.nPrimeGraph G).Adj q p := by
  rw [nPrimeGraphQuestion_def, Digraph.ext_iff]
  exact ⟨fun h q p ↦ iff_of_eq (congrFun (congrFun h q) p),
    fun h ↦ funext₂ fun q p ↦ propext (h q p)⟩

/-- Arc-set form of the `N`-Prime Graph Question. -/
theorem nPrimeGraphQuestion_iff_arcSet (G : Type*) [Group G] [Finite G] :
    NPrimeGraphQuestion G ↔
      (normalizedUnitsNPrimeGraph G).arcSet = (Group.nPrimeGraph G).arcSet := by
  rw [nPrimeGraphQuestion_iff_adj, Set.ext_iff]
  simp only [Prod.forall, Digraph.mem_arcSet_iff]

/-- Prime-number adjacency form of the `N`-Prime Graph Question independent of the vertex
coercion. -/
theorem nPrimeGraphQuestion_iff_exists_adj_nat (G : Type*) [Group G] [Finite G] :
    NPrimeGraphQuestion G ↔
      ∀ q p : ℕ,
        (∃ hq hp, (Group.nPrimeGraph (MonoidAlgebra.normalizedUnits ℤ G)).Adj ⟨q, hq⟩ ⟨p, hp⟩) ↔
          (∃ hq hp, (Group.nPrimeGraph G).Adj ⟨q, hq⟩ ⟨p, hp⟩) := by
  rw [nPrimeGraphQuestion_iff_adj]
  constructor
  · intro h q p
    constructor
    · rintro ⟨hq, hp, hadj⟩
      have hq' : q ∈ Monoid.primeSpectrum G := primeSpectrum_normalizedUnits_eq G ▸ hq
      have hp' : p ∈ Monoid.primeSpectrum G := primeSpectrum_normalizedUnits_eq G ▸ hp
      have hsymm_q : (primeSpectrumEquiv G).symm ⟨q, hq'⟩ = ⟨q, hq⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨q, hq'⟩)
      have hsymm_p : (primeSpectrumEquiv G).symm ⟨p, hp'⟩ = ⟨p, hp⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨p, hp'⟩)
      have hadj' : (normalizedUnitsNPrimeGraph G).Adj ⟨q, hq'⟩ ⟨p, hp'⟩ := by
        rw [normalizedUnitsNPrimeGraph_adj_iff, hsymm_q, hsymm_p]
        exact hadj
      exact ⟨hq', hp', (h ⟨q, hq'⟩ ⟨p, hp'⟩).mp hadj'⟩
    · rintro ⟨hq, hp, hadj⟩
      have hq' : q ∈ Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G) :=
        (primeSpectrum_normalizedUnits_eq G).symm ▸ hq
      have hp' : p ∈ Monoid.primeSpectrum (MonoidAlgebra.normalizedUnits ℤ G) :=
        (primeSpectrum_normalizedUnits_eq G).symm ▸ hp
      have hsymm_q : (primeSpectrumEquiv G).symm ⟨q, hq⟩ = ⟨q, hq'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨q, hq⟩)
      have hsymm_p : (primeSpectrumEquiv G).symm ⟨p, hp⟩ = ⟨p, hp'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G ⟨p, hp⟩)
      have hadj' : (normalizedUnitsNPrimeGraph G).Adj ⟨q, hq⟩ ⟨p, hp⟩ :=
        (h ⟨q, hq⟩ ⟨p, hp⟩).mpr hadj
      rw [normalizedUnitsNPrimeGraph_adj_iff, hsymm_q, hsymm_p] at hadj'
      exact ⟨hq', hp', hadj'⟩
  · intro h q p
    have hnat := h (q : ℕ) (p : ℕ)
    constructor
    · intro hadj
      rw [normalizedUnitsNPrimeGraph_adj_iff] at hadj
      obtain ⟨_, _, hadj'⟩ := hnat.mp ⟨_, _, hadj⟩
      exact hadj'
    · intro hadj
      obtain ⟨hq', hp', hadj'⟩ := hnat.mpr ⟨q.2, p.2, hadj⟩
      rw [normalizedUnitsNPrimeGraph_adj_iff]
      have hsymm_q : (primeSpectrumEquiv G).symm q = ⟨(q : ℕ), hq'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G q)
      have hsymm_p : (primeSpectrumEquiv G).symm p = ⟨(p : ℕ), hp'⟩ :=
        Subtype.ext (coe_primeSpectrumEquiv_symm_apply G p)
      rwa [hsymm_q, hsymm_p]

/-! ### 3. Conjugacy classes of prime order and partial-augmentation identities -/

/-- The set $\mathcal{C}_p(G)$ of conjugacy classes of elements of order `p` in `G`. -/
def conjClassesOfOrder (G : Type*) [Group G] (p : ℕ) : Set (ConjClasses G) :=
  {C : ConjClasses G | C.orderOf = p}

/-- Definitional expansion of `conjClassesOfOrder`. -/
theorem conjClassesOfOrder_def (G : Type*) [Group G] (p : ℕ) :
    conjClassesOfOrder G p = {C : ConjClasses G | C.orderOf = p} := by
  rfl

/-- Membership characterization for `conjClassesOfOrder`. -/
@[simp]
theorem mem_conjClassesOfOrder_iff {G : Type*} [Group G] {p : ℕ} {C : ConjClasses G} :
    C ∈ conjClassesOfOrder G p ↔ C.orderOf = p := by
  rfl

/-- The finset $\mathcal{C}_p(G)$ of conjugacy classes of elements of order `p` in a finite
group `G`. -/
noncomputable def conjClassesOfOrderFinset (G : Type*) [Group G]
    [Fintype (ConjClasses G)] (p : ℕ) : Finset (ConjClasses G) :=
  Finset.univ.filter fun C : ConjClasses G ↦ C.orderOf = p

/-- Definitional expansion of `conjClassesOfOrderFinset`. -/
theorem conjClassesOfOrderFinset_def (G : Type*) [Group G] [Fintype (ConjClasses G)]
    (p : ℕ) :
    conjClassesOfOrderFinset G p = Finset.univ.filter fun C : ConjClasses G ↦ C.orderOf = p := by
  rfl

/-- Membership characterization for `conjClassesOfOrderFinset`. -/
@[simp]
theorem mem_conjClassesOfOrderFinset_iff {G : Type*} [Group G]
    [Fintype (ConjClasses G)] {p : ℕ} {C : ConjClasses G} :
    C ∈ conjClassesOfOrderFinset G p ↔ C.orderOf = p := by
  simp [conjClassesOfOrderFinset]

/-- On a finite group `G`, `MonoidAlgebra.classTraceLinearMap ℤ G a C` agrees with the sum
$\varepsilon_C(a) = \sum_{g \in C} a_g$. -/
theorem partialAug_eq_sum_filter {G : Type*} [Group G] [Fintype G] [DecidableEq (ConjClasses G)]
    (a : MonoidAlgebra ℤ G) (C : ConjClasses G) :
    MonoidAlgebra.classTraceLinearMap ℤ G a C =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = C), a.coeff g := by
  rw [MonoidAlgebra.classTraceLinearMap_apply]
  refine Finset.sum_subset (fun g hg ↦ ?_) (fun g hg₁ hg₂ ↦ ?_)
  · simp [(Finset.mem_filter.mp hg).2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hg₂
    by_contra hne
    exact hg₂ hne hg₁

/-- Equation (3), vanishing half: if $u \in V(\mathbb{Z}G)$ has prime order `p`, then
$\varepsilon_C(u) = 0$ whenever $C \notin \mathcal{C}_p(G)$. -/
theorem partialAug_eq_zero_of_notMem_conjClassesOfOrder {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {u : (MonoidAlgebra ℤ G)ˣ}
    (hu : u ∈ MonoidAlgebra.normalizedUnits ℤ G) (hord : orderOf u = p)
    {C : ConjClasses G} (hC : C ∉ conjClassesOfOrder G p) :
    MonoidAlgebra.classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) C = 0 :=
  MonoidAlgebra.classTraceLinearMap_eq_zero_of_prime_order_ne hp hu hord hC

/-- Equation (3), sum half: if $u \in V(\mathbb{Z}G)$ has prime order `p`, then
$\sum_{C \in \mathcal{C}_p(G)} \varepsilon_C(u) = 1$. -/
theorem sum_partialAug_conjClassesOfOrder_eq_one {G : Type*} [Group G] [Finite G]
    [Fintype (ConjClasses G)] {p : ℕ} (hp : p.Prime) {u : (MonoidAlgebra ℤ G)ˣ}
    (hu : u ∈ MonoidAlgebra.normalizedUnits ℤ G) (hord : orderOf u = p) :
    ∑ C ∈ conjClassesOfOrderFinset G p,
        MonoidAlgebra.classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) C = 1 :=
  MonoidAlgebra.sum_classTraceLinearMap_prime_order_eq_one hp hu hord
    (conjClassesOfOrderFinset G p) (fun _ ↦ mem_conjClassesOfOrderFinset_iff)

/-- The paper's commutator identity $w^{-1} u w - u = [w^{-1} u, w]$ in $\mathbb{Z}G$. -/
theorem units_conj_sub_eq_commutator {G : Type*} [Group G]
    (w : (MonoidAlgebra ℤ G)ˣ) (u : MonoidAlgebra ℤ G) :
    ((w⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) * u * (w : MonoidAlgebra ℤ G) - u =
      (((w⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) * u) * (w : MonoidAlgebra ℤ G) -
        (w : MonoidAlgebra ℤ G) * (((w⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) * u) := by
  have hwu : (w : MonoidAlgebra ℤ G) *
      (((w⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) * u) = u := by
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [hwu]

/-- The partial augmentation of any additive commutator $ab - ba$ vanishes on every conjugacy
class. -/
theorem partialAug_commutator_eq_zero {G : Type*} [Group G]
    (a b : MonoidAlgebra ℤ G) (C : ConjClasses G) :
    MonoidAlgebra.classTraceLinearMap ℤ G (a * b - b * a) C = 0 := by
  rw [map_sub, MonoidAlgebra.classTraceLinearMap_mul_comm a b, sub_self, Finsupp.zero_apply]

/-- Equation (4) (`eq:conjugation`): conjugation by any unit $w \in U(\mathbb{Z}G)$ preserves
partial augmentations on every conjugacy class. -/
theorem partialAug_units_conj {G : Type*} [Group G]
    (w : (MonoidAlgebra ℤ G)ˣ) (u : MonoidAlgebra ℤ G) (C : ConjClasses G) :
    MonoidAlgebra.classTraceLinearMap ℤ G
        (((w⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) * u * (w : MonoidAlgebra ℤ G)) C =
      MonoidAlgebra.classTraceLinearMap ℤ G u C := by
  have hsub := congrArg (fun x ↦ MonoidAlgebra.classTraceLinearMap ℤ G x C)
    (units_conj_sub_eq_commutator w u)
  rw [partialAug_commutator_eq_zero] at hsub
  rw [map_sub, Finsupp.sub_apply] at hsub
  exact sub_eq_zero.mp hsub

/-- Raising a class $C \in \mathcal{C}_p(G)$ to an integer power `r` coprime to `p` stays inside
$\mathcal{C}_p(G)$. -/
theorem zpow_mem_conjClassesOfOrder {G : Type*} [Group G] {p : ℕ} {r : ℤ}
    (hcop : IsCoprime r (p : ℤ)) {C : ConjClasses G} (hC : C ∈ conjClassesOfOrder G p) :
    C.zpow r ∈ conjClassesOfOrder G p := by
  rw [mem_conjClassesOfOrder_iff] at hC ⊢
  rw [ConjClasses.orderOf_zpow_of_coprime (hC ▸ hcop), hC]

/-- Auxiliary integer inverse modulo `p` extracted from `IsCoprime r (p : ℤ)`. -/
private noncomputable def modInvOfIsCoprime {p : ℕ} {r : ℤ} (hcop : IsCoprime r (p : ℤ)) : ℤ :=
  Classical.choose hcop

private theorem mul_modInv_modEq_one {p : ℕ} {r : ℤ} (hcop : IsCoprime r (p : ℤ)) :
    r * modInvOfIsCoprime hcop ≡ 1 [ZMOD (p : ℤ)] := by
  obtain ⟨b, hab⟩ := Classical.choose_spec hcop
  change modInvOfIsCoprime hcop * r + b * (p : ℤ) = 1 at hab
  rw [Int.modEq_iff_dvd]
  refine ⟨b, ?_⟩
  rw [mul_comm r (modInvOfIsCoprime hcop)]
  linarith

private theorem isCoprime_of_mul_modEq_one {p : ℕ} {r s : ℤ}
    (hrs : r * s ≡ 1 [ZMOD (p : ℤ)]) : IsCoprime r (p : ℤ) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hrs
  refine ⟨s, t, ?_⟩
  calc
    s * r + t * (p : ℤ) = r * s + (p : ℤ) * t := by ring
    _ = 1 := by linarith

/-- For $\gcd(r, p) = 1$, the map $C \mapsto C^r$ defines a permutation of $\mathcal{C}_p(G)$,
with inverse $C \mapsto C^s$ for any integer `s` satisfying $rs \equiv 1 \pmod p$. -/
noncomputable def zpowPermOfConjClasses (G : Type*) [Group G] {p : ℕ} {r : ℤ}
    (hcop : IsCoprime r (p : ℤ)) : Equiv.Perm (conjClassesOfOrder G p) where
  toFun C := ⟨C.1.zpow r, zpow_mem_conjClassesOfOrder hcop C.2⟩
  invFun C :=
    ⟨C.1.zpow (modInvOfIsCoprime hcop),
      zpow_mem_conjClassesOfOrder
        (isCoprime_of_mul_modEq_one (by simpa [mul_comm] using mul_modInv_modEq_one hcop)) C.2⟩
  left_inv C := by
    apply Subtype.ext
    dsimp only
    rw [ConjClasses.zpow_mul]
    have hmod : r * modInvOfIsCoprime hcop ≡ 1 [ZMOD (C.1.orderOf : ℤ)] := by
      simpa [mem_conjClassesOfOrder_iff.mp C.2] using mul_modInv_modEq_one hcop
    rw [ConjClasses.zpow_eq_of_modEq_orderOf hmod, ConjClasses.zpow_one]
  right_inv C := by
    apply Subtype.ext
    dsimp only
    rw [ConjClasses.zpow_mul]
    have hmod : modInvOfIsCoprime hcop * r ≡ 1 [ZMOD (C.1.orderOf : ℤ)] := by
      simpa [mem_conjClassesOfOrder_iff.mp C.2, mul_comm] using mul_modInv_modEq_one hcop
    rw [ConjClasses.zpow_eq_of_modEq_orderOf hmod, ConjClasses.zpow_one]

/-- Forward action of `zpowPermOfConjClasses`. -/
@[simp]
theorem zpowPermOfConjClasses_apply {G : Type*} [Group G] {p : ℕ} {r : ℤ}
    (hcop : IsCoprime r (p : ℤ)) (C : conjClassesOfOrder G p) :
    ((zpowPermOfConjClasses G hcop C : conjClassesOfOrder G p) : ConjClasses G) = C.1.zpow r := by
  rfl

/-- The inverse of `zpowPermOfConjClasses G hcop` acts by raising to any modular inverse `s` of
`r` modulo `p`. -/
theorem zpowPermOfConjClasses_symm_apply_eq {G : Type*} [Group G] {p : ℕ} {r s : ℤ}
    (hcop : IsCoprime r (p : ℤ)) (hrs : r * s ≡ 1 [ZMOD (p : ℤ)])
    (C : conjClassesOfOrder G p) :
    (((zpowPermOfConjClasses G hcop).symm C : conjClassesOfOrder G p) : ConjClasses G) =
      C.1.zpow s := by
  have hs_cop : IsCoprime s (p : ℤ) :=
    isCoprime_of_mul_modEq_one (by rwa [mul_comm])
  let D : conjClassesOfOrder G p := ⟨C.1.zpow s, zpow_mem_conjClassesOfOrder hs_cop C.2⟩
  have hCD : (zpowPermOfConjClasses G hcop).symm C = D := by
    apply (zpowPermOfConjClasses G hcop).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    calc
      C.1 = C.1.zpow 1 := (ConjClasses.zpow_one C.1).symm
      _ = C.1.zpow (s * r) := by
          symm
          apply ConjClasses.zpow_eq_of_modEq_orderOf
          rw [mem_conjClassesOfOrder_iff.mp C.2, mul_comm]
          exact hrs
      _ = (C.1.zpow s).zpow r := (ConjClasses.zpow_mul C.1 s r).symm
      _ = ((zpowPermOfConjClasses G hcop D : conjClassesOfOrder G p) : ConjClasses G) := by
          rw [zpowPermOfConjClasses_apply]
  exact congrArg Subtype.val hCD

/-- **Lemma 2.2** (`lem:power`): if $u \in V(\mathbb{Z}G)$ has prime order `p`, `r` is coprime to
`p` with `r * s ≡ 1 [ZMOD p]`, and $C \in \mathcal{C}_p(G)$, then
$\varepsilon_C(u^r) = \varepsilon_{C^{r^{-1}}}(u)$. -/
theorem partialAug_zpow_of_coprime {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {u : (MonoidAlgebra ℤ G)ˣ}
    (hu : u ∈ MonoidAlgebra.normalizedUnits ℤ G) (hord : orderOf u = p)
    {r s : ℤ} (hrs : r * s ≡ 1 [ZMOD (p : ℤ)])
    {C : ConjClasses G} (hC : C ∈ conjClassesOfOrder G p) :
    MonoidAlgebra.classTraceLinearMap ℤ G
        ((u ^ r : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C =
      MonoidAlgebra.classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (C.zpow s) := by
  classical
  have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hcop : IsCoprime r (p : ℤ) := isCoprime_of_mul_modEq_one hrs
  have hup : u ^ p = 1 := hord ▸ pow_orderOf_eq_one u
  let S : Finset (ConjClasses G) := Finset.univ.filter fun D : ConjClasses G ↦ D.zpow r = C
  rw [MonoidAlgebra.classTraceLinearMap_zpow_eq_sum_of_coprime hp.pos hup hcop C S
    (fun D ↦ by simp [S])]
  let Cs : ConjClasses G := C.zpow s
  have hCs_mem : Cs ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Cs, ConjClasses.zpow_mul]
    have hmod : s * r ≡ 1 [ZMOD (C.orderOf : ℤ)] := by
      rw [mem_conjClassesOfOrder_iff.mp hC, mul_comm]
      exact hrs
    rw [ConjClasses.zpow_eq_of_modEq_orderOf hmod, ConjClasses.zpow_one]
  refine Finset.sum_eq_single Cs (fun D hDS hne ↦ ?_) (fun hnot ↦ absurd hCs_mem hnot)
  by_cases hDp : D ∈ conjClassesOfOrder G p
  · exfalso
    apply hne
    have hDr : D.zpow r = C := (Finset.mem_filter.mp hDS).2
    have hperm : zpowPermOfConjClasses G hcop ⟨D, hDp⟩ = ⟨C, hC⟩ :=
      Subtype.ext hDr
    have hsymm := congrArg (zpowPermOfConjClasses G hcop).symm hperm
    rw [Equiv.symm_apply_apply] at hsymm
    have hval := congrArg Subtype.val hsymm
    rwa [zpowPermOfConjClasses_symm_apply_eq hcop hrs ⟨C, hC⟩] at hval
  · exact partialAug_eq_zero_of_notMem_conjClassesOfOrder hp hu hord hDp

/-- Permutation form of Lemma 2.2 (`lem:power`): for $C \in \mathcal{C}_p(G)$,
$\varepsilon_C(u^r) = \varepsilon_{\rho^{-1}(C)}(u)$ where $\rho(D) = D^r$. -/
theorem partialAug_zpow_perm_symm {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {u : (MonoidAlgebra ℤ G)ˣ}
    (hu : u ∈ MonoidAlgebra.normalizedUnits ℤ G) (hord : orderOf u = p)
    {r : ℤ} (hcop : IsCoprime r (p : ℤ)) (C : conjClassesOfOrder G p) :
    MonoidAlgebra.classTraceLinearMap ℤ G
        ((u ^ r : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) C.1 =
      MonoidAlgebra.classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G)
        ((zpowPermOfConjClasses G hcop).symm C).1 := by
  have hrs := mul_modInv_modEq_one hcop
  rw [zpowPermOfConjClasses_symm_apply_eq hcop hrs C]
  exact partialAug_zpow_of_coprime hp hu hord hrs C.2

end Papers.arxiv_2607_29105

end
