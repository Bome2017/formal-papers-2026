module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Some new results on
   well-filteredness of $T_0$-spaces", arXiv:2606.18796, https://arxiv.org/abs/2606.18796.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu,
"Some new results on well-filteredness of $T_0$-spaces",
arXiv:2606.18796 (v1), https://arxiv.org/abs/2606.18796.
Original paper copyright © 2026 Xiaoquan Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(disclaimer of warranties in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See Papers/arxiv_2606_18796/README.md.
-/

public import PaperLib.Topology.DomainTopology.SmythPower
public import Papers.arxiv_2606_18796.WellFilteredPrelim
public import Papers.arxiv_2606_18796.PropertyQ

/-!
# Directed-Compact Distributivity and Well-Filteredness of Order-Compatible $d$-Topologies

This module formalizes Section 4 ("An application") of Xiaoquan Xu, *Some new results on
well-filteredness of $T_0$-spaces*, `arXiv:2606.18796v1` (https://arxiv.org/abs/2606.18796), in
Lean with standard Lean axioms:

1. **Directed-arbitrary and directed-compact distributivity**
   (`Papers.arxiv_2606_18796.IsDirectedArbitraryDistributive`,
   `Papers.arxiv_2606_18796.IsDirectedCompactDistributive`): defines $(\mathrm{DA})$ and
   $(\tau\text{-}\mathrm{DQ})$ on complete lattices, proves universe-polymorphic indexed
   elimination laws across arbitrary index universes, and establishes $(\mathrm{DA}) \Rightarrow
   (\tau\text{-}\mathrm{DQ})$.
2. **Separating lattice counterexample** (`Papers.arxiv_2606_18796.DiamondNat`): constructs the
   Noetherian complete lattice $L = \mathbb{N}^+ \cup \{\top, \bot\}$ with countably many
   pairwise incomparable atoms, proves that its Scott topology coincides with its Alexandrov
   upper-set topology with compact saturated sets given by nonempty finite upper closures, shows
   that $(L, \sigma(L))$ satisfies $(\sigma(L)\text{-}\mathrm{DQ})$, and proves that $L$ fails
   $(\mathrm{DA})$.
3. **Well-filteredness of directed-compact distributive order-compatible $d$-topologies**:
   proves that every complete lattice $L$ equipped with an order-compatible $d$-topology $\tau$
   satisfying $(\tau\text{-}\mathrm{DQ})$ has property Q and is therefore well-filtered, along
   with the $(\mathrm{DA})$ corollary and the topological versions for $d$-spaces whose
   specialization lattice $\Omega X$ is complete and $(\mathrm{DQ})$ / $(\mathrm{DA})$.
4. **Open problem formulation**: defines
   `Papers.arxiv_2606_18796.EveryOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered` and proves
   its equivalence with the nonexistence of a complete lattice $L$ and a $d$-topology strictly
   between $\upsilon(L)$ and $\sigma(L)$ that fails to be well-filtered.

## Main declarations

Inside `namespace Papers.arxiv_2606_18796`:

- `IsDirectedArbitraryDistributive`, `IsDirectedCompactDistributive`,
  `iSup_sInf_le_iInf_iSup`, `directedOn_range_sInf_of_isFilteredFamily`,
  `IsDirectedArbitraryDistributive.eq_iInf_iSup`, `IsDirectedCompactDistributive.eq_iInf_iSup`,
  `IsDirectedArbitraryDistributive.isDirectedCompactDistributive`.
- `DiamondNat`, `DiamondNat.instCompleteLattice`, `DiamondNat.wellFoundedGT_diamondNat`,
  `DiamondNat.sInf_eq_bot_of_two_atoms`, `DiamondNat.sSup_eq_top_of_two_atoms`,
  `DiamondNat.scott_diamondNat_eq_upperSet`,
  `DiamondNat.mem_nonemptyCompactSaturateds_scott_diamondNat_iff`,
  `DiamondNat.isDirectedCompactDistributive_scott_diamondNat`,
  `DiamondNat.not_isDirectedArbitraryDistributive_diamondNat`.
- `isQSemilattice_of_isOrderCompatibleTopology`,
  `hasPropertyQ_of_isDirectedCompactDistributive`,
  `isWellFilteredSpace_of_isDirectedCompactDistributive`,
  `isWellFilteredSpace_of_isDirectedArbitraryDistributive`,
  `isWellFilteredSpace_of_specialization_isDirectedCompactDistributive`,
  `isWellFilteredSpace_of_specialization_isDirectedArbitraryDistributive`.
- `EveryOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered`,
  `everyOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered_iff_not_exists_strict_between`.

## Source correspondence

Xiaoquan Xu, *Some new results on well-filteredness of $T_0$-spaces*, `arXiv:2606.18796v1`,
Section 4 (`An application`, all local declarations in `Papers.arxiv_2606_18796`):

-  (Definition 4.1) and line 526:
  `IsDirectedArbitraryDistributive`, `IsDirectedCompactDistributive`,
  `iSup_sInf_le_iInf_iSup`, `directedOn_range_sInf_of_isFilteredFamily`,
  `IsDirectedArbitraryDistributive.eq_iInf_iSup`, `IsDirectedCompactDistributive.eq_iInf_iSup`,
  `IsDirectedArbitraryDistributive.isDirectedCompactDistributive`.
-  (Example 4.2, including Figure 1):
  `DiamondNat`, `DiamondNat.instCompleteLattice`, `DiamondNat.wellFoundedGT_diamondNat`,
  `DiamondNat.sInf_eq_bot_of_two_atoms`, `DiamondNat.sSup_eq_top_of_two_atoms`,
  `DiamondNat.scott_diamondNat_eq_upperSet`,
  `DiamondNat.mem_nonemptyCompactSaturateds_scott_diamondNat_iff`,
  `DiamondNat.isDirectedCompactDistributive_scott_diamondNat`,
  `DiamondNat.not_isDirectedArbitraryDistributive_diamondNat`.
-  (Theorem 4.3):
  `isQSemilattice_of_isOrderCompatibleTopology`,
  `hasPropertyQ_of_isDirectedCompactDistributive`,
  `isWellFilteredSpace_of_isDirectedCompactDistributive`.
-  (Corollary 4.4):
  `isWellFilteredSpace_of_isDirectedArbitraryDistributive`.
-  (Theorem 4.5):
  `isWellFilteredSpace_of_specialization_isDirectedCompactDistributive`.
-  (Corollary 4.6):
  `isWellFilteredSpace_of_specialization_isDirectedArbitraryDistributive`.
-  (Question 4.7):
  `EveryOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered`,
  `everyOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered_iff_not_exists_strict_between`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_18796

open Set Filter Topology TopologicalSpace

universe u v

/-! ### Part 1: Directed-arbitrary and directed-compact distributivity -/

section Distributivity

/-- A complete lattice $L$ is *directed-arbitrary distributive* ($\mathrm{DA}$) if for every
filtered family $\{A_d : d \in D\} \subseteq 2^L \setminus \{\emptyset\}$,
$\bigvee^{\uparrow}_{d \in D} \bigwedge A_d =
\bigwedge_{\psi \in \prod_{d \in D} A_d} \bigvee_{d \in D} \psi(d)$. -/
def IsDirectedArbitraryDistributive (L : Type u) [CompleteLattice L] : Prop :=
  ∀ {D : Type u} (A : D → Set L),
    IsFilteredFamily (Set.range A) →
    (∀ d : D, (A d).Nonempty) →
    (⨆ d : D, sInf (A d)) = ⨅ ψ : (∀ d : D, A d), ⨆ d : D, (ψ d : L)

/-- A complete lattice $L$ equipped with a topology $\tau$ is *directed-compact distributive*
with respect to $\tau$ ($\tau$-$\mathrm{DQ}$) if for every filtered family
$\{K_d : d \in D\} \subseteq \mathcal{Q}^*(L, \tau)$,
$\bigvee^{\uparrow}_{d \in D} \bigwedge K_d =
\bigwedge_{\psi \in \prod_{d \in D} K_d} \bigvee_{d \in D} \psi(d)$. -/
def IsDirectedCompactDistributive (L : Type u) [CompleteLattice L] [TopologicalSpace L] : Prop :=
  ∀ {D : Type u} (K : D → Set L),
    IsFilteredFamily (Set.range K) →
    (∀ d : D, K d ∈ SmythPower.nonemptyCompactSaturateds L) →
    (⨆ d : D, sInf (K d)) = ⨅ ψ : (∀ d : D, K d), ⨆ d : D, (ψ d : L)

/-- In any complete lattice $L$, the supremum of infima is always bounded above by the infimum
of suprema over choice functions. -/
theorem iSup_sInf_le_iInf_iSup {L : Type*} [CompleteLattice L] {D : Type*} (A : D → Set L) :
    (⨆ d : D, sInf (A d)) ≤ ⨅ ψ : (∀ d : D, A d), ⨆ d : D, (ψ d : L) :=
  iSup_le fun d₀ ↦ le_iInf fun ψ ↦ (sInf_le (ψ d₀).2).trans (le_iSup (fun d ↦ (ψ d : L)) d₀)

/-- If `{A d : d ∈ D}` is a filtered family of subsets of a complete lattice $L$, then the family
of infima `{sInf (A d) : d ∈ D}` is nonempty and upward-directed. -/
theorem directedOn_range_sInf_of_isFilteredFamily {L : Type*} [CompleteLattice L] {D : Type*}
    {A : D → Set L} (hfilt : IsFilteredFamily (Set.range A)) :
    (Set.range (fun d : D ↦ sInf (A d))).Nonempty ∧
      DirectedOn (· ≤ ·) (Set.range (fun d : D ↦ sInf (A d))) := by
  obtain ⟨_, d₀, rfl⟩ := hfilt.nonempty
  refine ⟨⟨sInf (A d₀), d₀, rfl⟩, ?_⟩
  rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
  obtain ⟨_, ⟨d₃, rfl⟩, h₃₁, h₃₂⟩ :=
    hfilt.directedOn (A d₁) ⟨d₁, rfl⟩ (A d₂) ⟨d₂, rfl⟩
  exact ⟨sInf (A d₃), ⟨d₃, rfl⟩, sInf_le_sInf h₃₁, sInf_le_sInf h₃₂⟩

/-- **Universe-polymorphic elimination for directed-arbitrary distributivity**: holds for any
filtered family `A : D → Set L` indexed by `D : Type v` in an arbitrary universe `v`. -/
theorem IsDirectedArbitraryDistributive.eq_iInf_iSup.{u₁, v₁} {L : Type u₁} [CompleteLattice L]
    (hDA : IsDirectedArbitraryDistributive L) {D : Type v₁} (A : D → Set L)
    (hfilt : IsFilteredFamily (Set.range A)) (hne : ∀ d : D, (A d).Nonempty) :
    (⨆ d : D, sInf (A d)) = ⨅ ψ : (∀ d : D, A d), ⨆ d : D, (ψ d : L) := by
  refine le_antisymm (iSup_sInf_le_iInf_iSup A) ?_
  let 𝒜 : Set (Set L) := Set.range A
  let A' : 𝒜 → Set L := fun S ↦ S.1
  have hrange : Set.range A' = 𝒜 := by
    ext S
    exact ⟨fun ⟨T, hT⟩ ↦ hT ▸ T.2, fun hS ↦ ⟨⟨S, hS⟩, rfl⟩⟩
  have hne' : ∀ S : 𝒜, (A' S).Nonempty := by
    rintro ⟨_, d, rfl⟩
    exact hne d
  have hEq := hDA A' (hrange.symm ▸ hfilt) hne'
  have hle_rhs :
      (⨅ ψ : (∀ d : D, A d), ⨆ d : D, (ψ d : L)) ≤
        ⨅ φ : (∀ S : 𝒜, A' S), ⨆ S : 𝒜, (φ S : L) := by
    refine le_iInf fun φ ↦ ?_
    let ψ : ∀ d : D, A d := fun d ↦ ⟨(φ ⟨A d, ⟨d, rfl⟩⟩).1, (φ ⟨A d, ⟨d, rfl⟩⟩).2⟩
    exact (iInf_le _ ψ).trans (iSup_le fun d ↦ le_iSup (fun S : 𝒜 ↦ (φ S : L)) ⟨A d, ⟨d, rfl⟩⟩)
  have hle_lhs : (⨆ S : 𝒜, sInf (A' S)) ≤ ⨆ d : D, sInf (A d) := by
    refine iSup_le ?_
    rintro ⟨_, d, rfl⟩
    exact le_iSup (fun d' : D ↦ sInf (A d')) d
  exact hle_rhs.trans (hEq.symm.le.trans hle_lhs)

/-- **Universe-polymorphic elimination for directed-compact distributivity**: holds for any
filtered family `K : D → Set L` in `SmythPower.nonemptyCompactSaturateds L` indexed by
`D : Type v`. -/
theorem IsDirectedCompactDistributive.eq_iInf_iSup.{u₁, v₁} {L : Type u₁} [CompleteLattice L]
    [TopologicalSpace L] (hDQ : IsDirectedCompactDistributive L) {D : Type v₁} (K : D → Set L)
    (hfilt : IsFilteredFamily (Set.range K))
    (hmem : ∀ d : D, K d ∈ SmythPower.nonemptyCompactSaturateds L) :
    (⨆ d : D, sInf (K d)) = ⨅ ψ : (∀ d : D, K d), ⨆ d : D, (ψ d : L) := by
  refine le_antisymm (iSup_sInf_le_iInf_iSup K) ?_
  let 𝒦 : Set (Set L) := Set.range K
  let K' : 𝒦 → Set L := fun S ↦ S.1
  have hrange : Set.range K' = 𝒦 := by
    ext S
    exact ⟨fun ⟨T, hT⟩ ↦ hT ▸ T.2, fun hS ↦ ⟨⟨S, hS⟩, rfl⟩⟩
  have hmem' : ∀ S : 𝒦, K' S ∈ SmythPower.nonemptyCompactSaturateds L := by
    rintro ⟨_, d, rfl⟩
    exact hmem d
  have hEq := hDQ K' (hrange.symm ▸ hfilt) hmem'
  have hle_rhs :
      (⨅ ψ : (∀ d : D, K d), ⨆ d : D, (ψ d : L)) ≤
        ⨅ φ : (∀ S : 𝒦, K' S), ⨆ S : 𝒦, (φ S : L) := by
    refine le_iInf fun φ ↦ ?_
    let ψ : ∀ d : D, K d := fun d ↦ ⟨(φ ⟨K d, ⟨d, rfl⟩⟩).1, (φ ⟨K d, ⟨d, rfl⟩⟩).2⟩
    exact (iInf_le _ ψ).trans (iSup_le fun d ↦ le_iSup (fun S : 𝒦 ↦ (φ S : L)) ⟨K d, ⟨d, rfl⟩⟩)
  have hle_lhs : (⨆ S : 𝒦, sInf (K' S)) ≤ ⨆ d : D, sInf (K d) := by
    refine iSup_le ?_
    rintro ⟨_, d, rfl⟩
    exact le_iSup (fun d' : D ↦ sInf (K d')) d
  exact hle_rhs.trans (hEq.symm.le.trans hle_lhs)

/-- Every directed-arbitrary distributive complete lattice is directed-compact distributive
with respect to any topology $\tau$ on $L$ (`(DA) → (τ-DQ)`). -/
theorem IsDirectedArbitraryDistributive.isDirectedCompactDistributive {L : Type u}
    [CompleteLattice L] [TopologicalSpace L] (hDA : IsDirectedArbitraryDistributive L) :
    IsDirectedCompactDistributive L :=
  fun K hfilt hmem ↦
    hDA K hfilt fun d ↦ (SmythPower.mem_nonemptyCompactSaturateds_iff.mp (hmem d)).1

end Distributivity

/-! ### Part 2: Example separating $(\sigma(L)\text{-}\mathrm{DQ})$ from $(\mathrm{DA})$ -/

section SeparatingExample

/-- The complete lattice $L = \mathbb{N}^+ \cup \{\top, \bot\}$ (with $n \in \mathbb{N}$
indexing the $(n + 1)$-st atom) in which $\bot < \mathrm{atom}\,n < \top$ for all $n \in \mathbb{N}$
and distinct atoms are incomparable. -/
inductive DiamondNat : Type
  | bot : DiamondNat
  | atom (n : ℕ) : DiamondNat
  | top : DiamondNat
  deriving DecidableEq

namespace DiamondNat

/-- Order relation on `DiamondNat`: `DiamondNat.bot` is least, `DiamondNat.top` is greatest, and
distinct atoms are incomparable. -/
def le : DiamondNat → DiamondNat → Prop
  | DiamondNat.bot, _ => True
  | _, DiamondNat.top => True
  | DiamondNat.atom m, DiamondNat.atom n => m = n
  | _, _ => False

/-- Binary join on `DiamondNat`. -/
def sup : DiamondNat → DiamondNat → DiamondNat
  | DiamondNat.bot, y => y
  | x, DiamondNat.bot => x
  | DiamondNat.top, _ => DiamondNat.top
  | _, DiamondNat.top => DiamondNat.top
  | DiamondNat.atom m, DiamondNat.atom n =>
    if m = n then DiamondNat.atom m else DiamondNat.top

/-- Binary meet on `DiamondNat`. -/
def inf : DiamondNat → DiamondNat → DiamondNat
  | DiamondNat.top, y => y
  | x, DiamondNat.top => x
  | DiamondNat.bot, _ => DiamondNat.bot
  | _, DiamondNat.bot => DiamondNat.bot
  | DiamondNat.atom m, DiamondNat.atom n =>
    if m = n then DiamondNat.atom m else DiamondNat.bot

/-- Subset supremum on `DiamondNat`. -/
noncomputable def sSupSet (S : Set DiamondNat) : DiamondNat := by
  classical
  exact if DiamondNat.top ∈ S then DiamondNat.top
    else if h2 : ∃ m n : ℕ, m ≠ n ∧ DiamondNat.atom m ∈ S ∧ DiamondNat.atom n ∈ S then
      DiamondNat.top
    else if h1 : ∃ n : ℕ, DiamondNat.atom n ∈ S then DiamondNat.atom h1.choose
    else DiamondNat.bot

/-- Subset infimum on `DiamondNat`. -/
noncomputable def sInfSet (S : Set DiamondNat) : DiamondNat := by
  classical
  exact if DiamondNat.bot ∈ S then DiamondNat.bot
    else if h2 : ∃ m n : ℕ, m ≠ n ∧ DiamondNat.atom m ∈ S ∧ DiamondNat.atom n ∈ S then
      DiamondNat.bot
    else if h1 : ∃ n : ℕ, DiamondNat.atom n ∈ S then DiamondNat.atom h1.choose
    else DiamondNat.top

theorem le_sSupSet {S : Set DiamondNat} {x : DiamondNat} (hx : x ∈ S) :
    le x (sSupSet S) := by
  classical
  unfold sSupSet
  split_ifs with htop h2 h1
  · cases x <;> trivial
  · cases x <;> trivial
  · cases x with
    | bot => trivial
    | atom k =>
      have hk : k = h1.choose := by
        by_contra hne
        exact h2 ⟨k, h1.choose, hne, hx, h1.choose_spec⟩
      exact hk
    | top => exact absurd hx htop
  · cases x with
    | bot => trivial
    | atom k => exact absurd ⟨k, hx⟩ h1
    | top => exact absurd hx htop

theorem sSupSet_le {S : Set DiamondNat} {x : DiamondNat} (hx : ∀ y ∈ S, le y x) :
    le (sSupSet S) x := by
  classical
  unfold sSupSet
  split_ifs with htop h2 h1
  · exact hx DiamondNat.top htop
  · obtain ⟨m, n, hmn, hm, hn⟩ := h2
    have hmx := hx (DiamondNat.atom m) hm
    have hnx := hx (DiamondNat.atom n) hn
    cases x with
    | bot => exact hmx
    | atom k =>
      have hmk : m = k := hmx
      have hnk : n = k := hnx
      exact absurd (hmk.trans hnk.symm) hmn
    | top => trivial
  · exact hx (DiamondNat.atom h1.choose) h1.choose_spec
  · cases x <;> trivial

theorem sInfSet_le {S : Set DiamondNat} {x : DiamondNat} (hx : x ∈ S) :
    le (sInfSet S) x := by
  classical
  unfold sInfSet
  split_ifs with hbot h2 h1
  · cases x <;> trivial
  · cases x <;> trivial
  · cases x with
    | bot => exact absurd hx hbot
    | atom k =>
      have hk : h1.choose = k := by
        by_contra hne
        exact h2 ⟨h1.choose, k, hne, h1.choose_spec, hx⟩
      exact hk
    | top => trivial
  · cases x with
    | bot => exact absurd hx hbot
    | atom k => exact absurd ⟨k, hx⟩ h1
    | top => trivial

theorem le_sInfSet {S : Set DiamondNat} {x : DiamondNat} (hx : ∀ y ∈ S, le x y) :
    le x (sInfSet S) := by
  classical
  unfold sInfSet
  split_ifs with hbot h2 h1
  · exact hx DiamondNat.bot hbot
  · obtain ⟨m, n, hmn, hm, hn⟩ := h2
    have hxm := hx (DiamondNat.atom m) hm
    have hxn := hx (DiamondNat.atom n) hn
    cases x with
    | bot => trivial
    | atom k =>
      have hkm : k = m := hxm
      have hkn : k = n := hxn
      exact absurd (hkm.symm.trans hkn) hmn
    | top => exact hxm
  · exact hx (DiamondNat.atom h1.choose) h1.choose_spec
  · cases x <;> trivial

/-- Complete lattice instance on `DiamondNat`. -/
noncomputable instance instCompleteLattice : CompleteLattice DiamondNat where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [le] at hxy hyz ⊢
    exact hxy.trans hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [le] at hxy hyx ⊢
    exact congrArg DiamondNat.atom hxy
  sup := sup
  le_sup_left a b := by
    cases a <;> cases b <;> simp only [sup, le]; split_ifs <;> trivial
  le_sup_right a b := by
    cases a <;> cases b <;> simp only [sup, le]; split_ifs with h <;> simp_all
  sup_le a b c hac hbc := by
    cases a <;> cases b <;> cases c <;> simp only [sup, le] at hac hbc ⊢
    · exact hbc
    · exact hac
    · split_ifs with h <;> simp_all
    · split_ifs <;> trivial
  inf := inf
  inf_le_left a b := by
    cases a <;> cases b <;> simp only [inf, le]; split_ifs <;> trivial
  inf_le_right a b := by
    cases a <;> cases b <;> simp only [inf, le]; split_ifs <;> trivial
  le_inf a b c hab hac := by
    cases a <;> cases b <;> cases c <;> simp only [inf, le] at hab hac ⊢
    · split_ifs with h
      · exact hab
      · exact absurd (hab.symm.trans hac) h
    · exact hab
    · exact hac
  sSup := sSupSet
  sInf := sInfSet
  isLUB_sSup _ := ⟨fun _ hx ↦ le_sSupSet hx, fun _ hx ↦ sSupSet_le hx⟩
  isGLB_sInf _ := ⟨fun _ hx ↦ sInfSet_le hx, fun _ hx ↦ le_sInfSet hx⟩
  top := DiamondNat.top
  le_top x := by cases x <;> trivial
  bot := DiamondNat.bot
  bot_le x := by cases x <;> trivial

theorem bot_eq : DiamondNat.bot = (⊥ : DiamondNat) :=
  rfl

theorem top_eq : DiamondNat.top = (⊤ : DiamondNat) :=
  rfl

theorem atom_injective : Function.Injective DiamondNat.atom :=
  fun _ _ h ↦ DiamondNat.atom.inj h

theorem atom_inj {m n : ℕ} : DiamondNat.atom m = DiamondNat.atom n ↔ m = n :=
  atom_injective.eq_iff

@[simp]
theorem atom_le_atom_iff {m n : ℕ} : DiamondNat.atom m ≤ DiamondNat.atom n ↔ m = n :=
  Iff.rfl

theorem not_top_le_atom (n : ℕ) : ¬ (⊤ : DiamondNat) ≤ DiamondNat.atom n :=
  not_false

theorem not_atom_le_bot (n : ℕ) : ¬ DiamondNat.atom n ≤ (⊥ : DiamondNat) :=
  not_false

theorem not_top_le_bot : ¬ (⊤ : DiamondNat) ≤ (⊥ : DiamondNat) :=
  not_false

/-- Part (a) of Example 4.2: any subset of atoms containing at least two distinct elements has
infimum `⊥` in `DiamondNat`. -/
theorem sInf_eq_bot_of_two_atoms {H : Set DiamondNat} {m n : ℕ} (hmn : m ≠ n)
    (hm : DiamondNat.atom m ∈ H) (hn : DiamondNat.atom n ∈ H) : sInf H = ⊥ := by
  refine le_antisymm (le_trans (le_inf (sInf_le hm) (sInf_le hn)) ?_) bot_le
  change le (inf (DiamondNat.atom m) (DiamondNat.atom n)) DiamondNat.bot
  simp only [inf, le, hmn, ↓reduceIte]

/-- Part (a) of Example 4.2: any subset of atoms containing at least two distinct elements has
supremum `⊤` in `DiamondNat`. -/
theorem sSup_eq_top_of_two_atoms {H : Set DiamondNat} {m n : ℕ} (hmn : m ≠ n)
    (hm : DiamondNat.atom m ∈ H) (hn : DiamondNat.atom n ∈ H) : sSup H = ⊤ := by
  refine le_antisymm le_top (le_trans ?_ (sup_le (le_sSup hm) (le_sSup hn)))
  change le DiamondNat.top (sup (DiamondNat.atom m) (DiamondNat.atom n))
  simp only [sup, le, hmn, ↓reduceIte]

/-- `DiamondNat` satisfies the ascending chain condition (`WellFoundedGT DiamondNat`, i.e. is
Noetherian). -/
theorem wellFoundedGT_diamondNat : WellFoundedGT DiamondNat := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  by_cases htop : ∃ n : ℕ, a n = ⊤
  · obtain ⟨n, hn⟩ := htop
    refine ⟨n, fun k hnk ↦ le_antisymm (a.monotone hnk) (hn ▸ le_top)⟩
  · by_cases hatom : ∃ n k : ℕ, a n = DiamondNat.atom k
    · obtain ⟨n, k, hn⟩ := hatom
      refine ⟨n, fun m hnm ↦ ?_⟩
      have hle : DiamondNat.atom k ≤ a m := hn ▸ a.monotone hnm
      cases hval : a m with
      | bot =>
        rw [hval] at hle
        exact absurd hle (not_atom_le_bot k)
      | atom j =>
        rw [hval] at hle
        have hkj : k = j := atom_le_atom_iff.mp hle
        exact hn.trans (congrArg DiamondNat.atom hkj)
      | top => exact absurd ⟨m, hval⟩ htop
    · refine ⟨0, fun m _ ↦ ?_⟩
      cases h0 : a 0 with
      | bot =>
        cases hm : a m with
        | bot => rfl
        | atom k => exact absurd ⟨m, k, hm⟩ hatom
        | top => exact absurd ⟨m, hm⟩ htop
      | atom k => exact absurd ⟨0, k, h0⟩ hatom
      | top => exact absurd ⟨0, h0⟩ htop

/-- Part (b) of Example 4.2: on `DiamondNat`, the Scott topology coincides with the Alexandrov
upper-set topology ($\sigma(L) = \alpha(L)$). -/
theorem scott_diamondNat_eq_upperSet :
    Topology.scott DiamondNat Set.univ = Topology.upperSet DiamondNat := by
  have h14 := (Topology.WithUpperSet.wellFoundedGT_tfae DiamondNat).out 1 4
  exact (h14.mp wellFoundedGT_diamondNat).2

/-- Part (b) of Example 4.2: the nonempty compact saturated subsets of
`(DiamondNat, σ(DiamondNat))` are precisely the upper closures of nonempty finite subsets
($\mathcal{Q}^*(L, \sigma(L)) = \mathbf{Fin}\,L$). -/
theorem mem_nonemptyCompactSaturateds_scott_diamondNat_iff {K : Set DiamondNat} :
    @Membership.mem (Set DiamondNat) (Set (Set DiamondNat)) _
        (@SmythPower.nonemptyCompactSaturateds DiamondNat (Topology.scott DiamondNat Set.univ))
        K ↔
      ∃ F : Set DiamondNat, F.Nonempty ∧ F.Finite ∧ K = (upperClosure F : Set DiamondNat) := by
  let tS : TopologicalSpace DiamondNat := Topology.scott DiamondNat Set.univ
  have hIsUpperSet : @Topology.IsUpperSet DiamondNat tS _ := ⟨scott_diamondNat_eq_upperSet⟩
  exact @Topology.IsUpperSet.mem_nonemptyCompactSaturateds_iff DiamondNat _ tS hIsUpperSet K

private theorem eq_univ_of_bot_mem_upperClosure {F : Set DiamondNat}
    (hbot : (⊥ : DiamondNat) ∈ (upperClosure F : Set DiamondNat)) :
    (upperClosure F : Set DiamondNat) = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
  obtain ⟨y, hyF, hybot⟩ := mem_upperClosure.mp hbot
  exact mem_upperClosure.mpr ⟨y, hyF, hybot.trans bot_le⟩

private lemma upperClosure_eq_insert_top_atoms {F : Set DiamondNat} (hFne : F.Nonempty)
    (hFfin : F.Finite)
    (hnot_univ : (upperClosure F : Set DiamondNat) ≠ Set.univ)
    (hnot_top : (upperClosure F : Set DiamondNat) ≠ {(⊤ : DiamondNat)}) :
    ∃ M : Set ℕ, M.Nonempty ∧ M.Finite ∧
      (upperClosure F : Set DiamondNat) = insert (⊤ : DiamondNat) (DiamondNat.atom '' M) := by
  let M : Set ℕ := {n : ℕ | DiamondNat.atom n ∈ (upperClosure F : Set DiamondNat)}
  have hMsub : M ⊆ DiamondNat.atom ⁻¹' F := by
    intro n hn
    obtain ⟨y, hyF, hyatom⟩ := mem_upperClosure.mp hn
    cases y with
    | bot => exact absurd (eq_univ_of_bot_mem_upperClosure (subset_upperClosure hyF)) hnot_univ
    | atom k =>
      have hkn : k = n := atom_le_atom_iff.mp hyatom
      exact hkn ▸ hyF
    | top => exact absurd hyatom (not_top_le_atom n)
  have hMfin : M.Finite := (hFfin.preimage atom_injective.injOn).subset hMsub
  have hKeq :
      (upperClosure F : Set DiamondNat) = insert (⊤ : DiamondNat) (DiamondNat.atom '' M) := by
    ext x
    simp only [mem_insert_iff, mem_image, M, mem_ofPred_eq]
    cases x with
    | bot =>
      constructor
      · intro hbot
        exact absurd (eq_univ_of_bot_mem_upperClosure hbot) hnot_univ
      · rintro (h | ⟨k, -, h⟩) <;> cases h
    | atom n =>
      constructor
      · intro hn
        exact Or.inr ⟨n, hn, rfl⟩
      · rintro (h | ⟨k, hk, hkn⟩)
        · cases h
        · exact atom_injective hkn ▸ hk
    | top =>
      constructor
      · intro _
        exact Or.inl rfl
      · intro _
        obtain ⟨y, hyF⟩ := hFne
        exact mem_upperClosure.mpr ⟨y, hyF, le_top⟩
  have hMne : M.Nonempty := by
    by_contra hMe
    rw [not_nonempty_iff_eq_empty] at hMe
    rw [hMe, image_empty, insert_empty_eq] at hKeq
    exact hnot_top hKeq
  exact ⟨M, hMne, hMfin, hKeq⟩

private lemma exists_least_finite_set_of_filtered {ι : Type*} [Nonempty ι] (M : ι → Set ℕ)
    (hfin : ∀ i : ι, (M i).Finite)
    (hfilt : ∀ i j : ι, ∃ k : ι, M k ⊆ M i ∩ M j) :
    ∃ i₀ : ι, ∀ i : ι, M i₀ ⊆ M i := by
  let S : Set ℕ := Set.range (fun i : ι ↦ (hfin i).toFinset.card)
  have hSne : S.Nonempty := range_nonempty _
  obtain ⟨i₀, hi₀⟩ := Nat.sInf_mem hSne
  refine ⟨i₀, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hfilt i₀ i
  have hki₀ : M k ⊆ M i₀ := hk.trans inter_subset_left
  have hsub_fin : (hfin k).toFinset ⊆ (hfin i₀).toFinset :=
    (Set.Finite.toFinset_subset_toFinset).mpr hki₀
  have hcard_ge : (hfin i₀).toFinset.card ≤ (hfin k).toFinset.card := by
    change (fun j : ι ↦ (hfin j).toFinset.card) i₀ ≤ _
    rw [hi₀]
    exact Nat.sInf_le ⟨k, rfl⟩
  have heq_fin : (hfin k).toFinset = (hfin i₀).toFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin hcard_ge
  have heq : M k = M i₀ := by
    ext x
    have hmem : x ∈ (hfin k).toFinset ↔ x ∈ (hfin i₀).toFinset := by rw [heq_fin]
    simpa [Set.Finite.mem_toFinset] using hmem
  exact heq ▸ hk.trans inter_subset_right

/-- Part (c) of Example 4.2: the complete lattice $L = \mathbb{N}^+ \cup \{\top, \bot\}$ is
directed-compact distributive with respect to its Scott topology $\sigma(L)$. -/
theorem isDirectedCompactDistributive_scott_diamondNat :
    @IsDirectedCompactDistributive DiamondNat instCompleteLattice
      (Topology.scott DiamondNat Set.univ) := by
  intro D K hfilt hmem
  refine le_antisymm (iSup_sInf_le_iInf_iSup K) ?_
  have hK_rep : ∀ d : D, ∃ F : Set DiamondNat,
      F.Nonempty ∧ F.Finite ∧ K d = (upperClosure F : Set DiamondNat) :=
    fun d ↦ mem_nonemptyCompactSaturateds_scott_diamondNat_iff.mp (hmem d)
  have hK_filt : ∀ d₁ d₂ : D, ∃ d₃ : D, K d₃ ⊆ K d₁ ∩ K d₂ := by
    intro d₁ d₂
    obtain ⟨_, ⟨d₃, rfl⟩, h₃₁, h₃₂⟩ :=
      hfilt.directedOn (K d₁) ⟨d₁, rfl⟩ (K d₂) ⟨d₂, rfl⟩
    exact ⟨d₃, fun x hx ↦ ⟨h₃₁ hx, h₃₂ hx⟩⟩
  -- Case 1: there exists `d₀` with `K d₀ = {⊤}`.
  by_cases hcase1 : ∃ d₀ : D, K d₀ = {(⊤ : DiamondNat)}
  · obtain ⟨d₀, hd₀⟩ := hcase1
    have hinf_top : sInf (K d₀) = ⊤ := by
      rw [hd₀, sInf_singleton]
    refine le_trans le_top ?_
    rw [← hinf_top]
    exact le_iSup (fun d : D ↦ sInf (K d)) d₀
  -- Case 2: `K d = Set.univ` for all `d`.
  by_cases hcase2 : ∀ d : D, K d = Set.univ
  · let ψbot : ∀ d : D, K d := fun d ↦ ⟨⊥, by
      rw [hcase2 d]
      exact mem_univ _⟩
    refine (iInf_le (fun ψ : ∀ d : D, K d ↦ ⨆ d : D, (ψ d : DiamondNat)) ψbot).trans ?_
    have hsup_bot : (⨆ d : D, (ψbot d : DiamondNat)) = ⊥ :=
      le_antisymm (iSup_le fun _ ↦ le_rfl) bot_le
    rw [hsup_bot]
    exact bot_le
  -- Case 3: `K d ≠ {⊤}` for all `d` and there exists `d₁` with `K d₁ ≠ Set.univ`.
  push Not at hcase1 hcase2
  obtain ⟨d₁, hd₁⟩ := hcase2
  let Dstar : Type := {d : D // K d ≠ Set.univ}
  have : Nonempty Dstar := ⟨⟨d₁, hd₁⟩⟩
  have hM_exists : ∀ s : Dstar, ∃ M : Set ℕ, M.Nonempty ∧ M.Finite ∧
      K s.1 = insert (⊤ : DiamondNat) (DiamondNat.atom '' M) := by
    intro s
    obtain ⟨F, hFne, hFfin, hKeq⟩ := hK_rep s.1
    rw [hKeq]
    exact upperClosure_eq_insert_top_atoms hFne hFfin (hKeq ▸ s.2) (hKeq ▸ hcase1 s.1)
  choose M hMne hMfin hMeq using hM_exists
  have hM_filt : ∀ s₁ s₂ : Dstar, ∃ s₃ : Dstar, M s₃ ⊆ M s₁ ∩ M s₂ := by
    intro s₁ s₂
    obtain ⟨d₃, hd₃⟩ := hK_filt s₁.1 s₂.1
    have hd₃_ne : K d₃ ≠ Set.univ := by
      intro huniv
      have hsub : K d₃ ⊆ K s₁.1 := hd₃.trans inter_subset_left
      rw [huniv] at hsub
      exact s₁.2 (Subset.antisymm (subset_univ _) hsub)
    let s₃ : Dstar := ⟨d₃, hd₃_ne⟩
    refine ⟨s₃, fun n hn ↦ ?_⟩
    have hatom_mem : DiamondNat.atom n ∈ K s₁.1 ∩ K s₂.1 :=
      hd₃ (by rw [hMeq s₃]; exact Or.inr ⟨n, hn, rfl⟩)
    have hmem1 : DiamondNat.atom n ∈ insert (⊤ : DiamondNat) (DiamondNat.atom '' M s₁) := by
      rw [← hMeq s₁]
      exact hatom_mem.1
    have hmem2 : DiamondNat.atom n ∈ insert (⊤ : DiamondNat) (DiamondNat.atom '' M s₂) := by
      rw [← hMeq s₂]
      exact hatom_mem.2
    simp only [mem_insert_iff, mem_image, atom_inj, exists_eq_right] at hmem1 hmem2
    exact ⟨hmem1.resolve_left (by intro h; cases h), hmem2.resolve_left (by intro h; cases h)⟩
  obtain ⟨s₂, hs₂⟩ := exists_least_finite_set_of_filtered M hMfin hM_filt
  have hK_least : ∀ d : D, K s₂.1 ⊆ K d := by
    intro d x hx
    by_cases hd_univ : K d = Set.univ
    · rw [hd_univ]
      exact mem_univ _
    · let s : Dstar := ⟨d, hd_univ⟩
      rw [hMeq s₂] at hx
      rw [hMeq s]
      rcases hx with htop | ⟨n, hn, rfl⟩
      · exact Or.inl htop
      · exact Or.inr ⟨n, hs₂ s hn, rfl⟩
  have hle_sInf :
      (⨅ ψ : (∀ d : D, K d), ⨆ d : D, (ψ d : DiamondNat)) ≤ sInf (K s₂.1) := by
    refine le_sInf fun u hu ↦ ?_
    let ψu : ∀ d : D, K d := fun d ↦ ⟨u, hK_least d hu⟩
    have hsup_eq : (⨆ d : D, (ψu d : DiamondNat)) = u :=
      le_antisymm (iSup_le fun _ ↦ le_rfl) (le_iSup (fun d : D ↦ (ψu d : DiamondNat)) s₂.1)
    exact (iInf_le (fun ψ : ∀ d : D, K d ↦ ⨆ d : D, (ψ d : DiamondNat)) ψu).trans_eq hsup_eq
  exact hle_sInf.trans (le_iSup (fun d : D ↦ sInf (K d)) s₂.1)

/-- Part (d) of Example 4.2: the complete lattice $L = \mathbb{N}^+ \cup \{\top, \bot\}$ is not
directed-arbitrary distributive ($\neg (\mathrm{DA})$). -/
theorem not_isDirectedArbitraryDistributive_diamondNat :
    ¬ IsDirectedArbitraryDistributive DiamondNat := by
  intro hDA
  let A : ℕ → Set DiamondNat :=
    fun n ↦ {x : DiamondNat | ∃ m : ℕ, n < m ∧ x = DiamondNat.atom m}
  have hfilt : IsFilteredFamily (Set.range A) := by
    refine ⟨⟨A 0, 0, rfl⟩, ?_⟩
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    refine ⟨A (max n₁ n₂), ⟨max n₁ n₂, rfl⟩, ?_, ?_⟩
    · rintro x ⟨m, hm, rfl⟩
      exact ⟨m, (le_max_left n₁ n₂).trans_lt hm, rfl⟩
    · rintro x ⟨m, hm, rfl⟩
      exact ⟨m, (le_max_right n₁ n₂).trans_lt hm, rfl⟩
  have hne : ∀ n : ℕ, (A n).Nonempty :=
    fun n ↦ ⟨DiamondNat.atom (n + 1), ⟨n + 1, Nat.lt_succ_self n, rfl⟩⟩
  have hEq := hDA A hfilt hne
  have hlhs : (⨆ n : ℕ, sInf (A n)) = ⊥ := by
    refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
    have hinf : sInf (A n) = ⊥ :=
      sInf_eq_bot_of_two_atoms (by omega)
        ⟨n + 1, by omega, rfl⟩ ⟨n + 2, by omega, rfl⟩
    exact hinf.le
  have hrhs : (⨅ ψ : (∀ n : ℕ, A n), ⨆ n : ℕ, (ψ n : DiamondNat)) = ⊤ := by
    refine le_antisymm le_top (le_iInf fun ψ ↦ ?_)
    obtain ⟨k₀, hk₀_gt, hk₀⟩ := (ψ 0).2
    obtain ⟨k₁, hk₁_gt, hk₁⟩ := (ψ k₀).2
    have hne_k : k₀ ≠ k₁ := Nat.ne_of_lt hk₁_gt
    have hsup : sSup (Set.range (fun n : ℕ ↦ (ψ n : DiamondNat))) = ⊤ :=
      sSup_eq_top_of_two_atoms hne_k ⟨0, hk₀⟩ ⟨k₀, hk₁⟩
    exact hsup.ge
  rw [hlhs, hrhs] at hEq
  exact not_top_le_bot hEq.ge

end DiamondNat

end SeparatingExample

/-! ### Part 3: Well-filteredness of directed-compact distributive $d$-topologies -/

section MainApplications

/-- Every complete lattice $L$ equipped with an order-compatible topology is a $Q$-semilattice
(`IsQSemilattice L`). -/
theorem isQSemilattice_of_isOrderCompatibleTopology (L : Type u) [CompleteLattice L]
    [TopologicalSpace L] [IsOrderCompatibleTopology L] : IsQSemilattice L where
  exists_isGLB_of_mem_nonemptyCompactSaturateds G _ := by
    let e := IsOrderCompatibleTopology.specializationOrderIso L
    refine ⟨e.symm (sInf G), ?_, ?_⟩
    · intro a ha
      have haG : e a ∈ G := ha
      refine e.map_rel_iff.mp ?_
      rw [e.apply_symm_apply]
      exact sInf_le haG
    · intro b hb
      rw [← e.map_rel_iff, e.apply_symm_apply]
      refine le_sInf fun y hy ↦ ?_
      have hy' : e.symm y ∈ Specialization.ofEquiv ⁻¹' G := by
        change e (e.symm y) ∈ G
        simpa using hy
      have hle : b ≤ e.symm y := hb hy'
      simpa using e.monotone hle

/-- **Property Q from directed-compact distributivity**: if $L$ is a complete lattice and $\tau$
is an order-compatible topology on $L$ such that $L$ is directed-compact distributive with respect
to $\tau$, then $(L, \tau)$ has property Q (`HasPropertyQ L`). -/
theorem hasPropertyQ_of_isDirectedCompactDistributive (L : Type u) [CompleteLattice L]
    [TopologicalSpace L] [IsOrderCompatibleTopology L] (hDQ : IsDirectedCompactDistributive L) :
    HasPropertyQ L where
  toIsQSemilattice := isQSemilattice_of_isOrderCompatibleTopology L
  exists_choice_upperBound_not_le 𝒦 h𝒦filt h𝒦sub m hm s hs x hx := by
    let e := IsOrderCompatibleTopology.specializationOrderIso L
    have hm_eq : ∀ K : 𝒦, e (m K) = sInf K.1 := by
      intro K
      refine le_antisymm ?_ ?_
      · refine le_sInf fun y hy ↦ ?_
        have hy' : e.symm y ∈ Specialization.ofEquiv ⁻¹' K.1 := by
          change e (e.symm y) ∈ K.1
          simpa using hy
        simpa using e.monotone ((hm K).1 hy')
      · rw [← e.apply_symm_apply (sInf K.1)]
        refine e.monotone ((hm K).2 fun a ha ↦ ?_)
        have haK : e a ∈ K.1 := ha
        refine e.map_rel_iff.mp ?_
        rw [e.apply_symm_apply]
        exact sInf_le haK
    have hs_eq : e s = ⨆ K : 𝒦, sInf K.1 := by
      refine le_antisymm ?_ ?_
      · rw [← e.apply_symm_apply (⨆ K : 𝒦, sInf K.1)]
        refine e.monotone (hs.2 ?_)
        rintro _ ⟨K, rfl⟩
        rw [← e.map_rel_iff, e.apply_symm_apply, hm_eq K]
        exact le_iSup (fun K' : 𝒦 ↦ sInf K'.1) K
      · refine iSup_le fun K ↦ ?_
        rw [← hm_eq K]
        exact e.monotone (hs.1 ⟨K, rfl⟩)
    let K : 𝒦 → Set L := fun S ↦ S.1
    have hrangeK : Set.range K = 𝒦 := by
      ext S
      exact ⟨fun ⟨T, hT⟩ ↦ hT ▸ T.2, fun hS ↦ ⟨⟨S, hS⟩, rfl⟩⟩
    have hDQ_eq : (⨆ S : 𝒦, sInf (K S)) = ⨅ φ : (∀ S : 𝒦, K S), ⨆ S : 𝒦, (φ S : L) :=
      hDQ.eq_iInf_iSup K (hrangeK.symm ▸ h𝒦filt) fun S ↦ h𝒦sub S.2
    have hx_not_le : ¬ x ≤ ⨅ φ : (∀ S : 𝒦, K S), ⨆ S : 𝒦, (φ S : L) := by
      rw [← hDQ_eq, ← hs_eq]
      intro hle
      exact hx (e.map_rel_iff.mp (by simpa [e] using hle))
    have hex : ∃ φ : (∀ S : 𝒦, K S), ¬ x ≤ ⨆ S : 𝒦, (φ S : L) := by
      by_contra hall
      push Not at hall
      exact hx_not_le (le_iInf hall)
    obtain ⟨φ, hφ⟩ := hex
    let u : L := ⨆ S : 𝒦, (φ S : L)
    refine ⟨φ, u, fun S ↦ ?_, fun hxu ↦ hφ ?_⟩
    · exact IsOrderCompatibleTopology.specialization_toEquiv_le_iff.mpr
        (le_iSup (fun S' : 𝒦 ↦ (φ S' : L)) S)
    · exact IsOrderCompatibleTopology.specialization_toEquiv_le_iff.mp hxu

/-- **Theorem 4.3**: Let $L$ be a complete lattice and $\tau$ an
order-compatible $d$-topology on $L$. If $L$ is directed-compact distributive with respect to
$\tau$, then $(L, \tau)$ is well-filtered. -/
theorem isWellFilteredSpace_of_isDirectedCompactDistributive (L : Type u) [CompleteLattice L]
    [TopologicalSpace L] [IsOrderCompatibleTopology L] [IsDSpace L]
    (hDQ : IsDirectedCompactDistributive L) : IsWellFilteredSpace L := by
  have : T0Space L := IsOrderCompatibleTopology.t0Space L
  have : HasPropertyQ L := hasPropertyQ_of_isDirectedCompactDistributive L hDQ
  exact IsDSpace.isWellFilteredSpace_of_hasPropertyQ L

/-- **Corollary 4.4**: Let $L$ be a complete lattice and $\tau$ an
order-compatible $d$-topology on $L$. If $L$ is directed-arbitrary distributive, then $(L, \tau)$
is well-filtered. -/
theorem isWellFilteredSpace_of_isDirectedArbitraryDistributive (L : Type u) [CompleteLattice L]
    [TopologicalSpace L] [IsOrderCompatibleTopology L] [IsDSpace L]
    (hDA : IsDirectedArbitraryDistributive L) : IsWellFilteredSpace L :=
  isWellFilteredSpace_of_isDirectedCompactDistributive L hDA.isDirectedCompactDistributive

private theorem isWellFilteredSpace_of_homeomorph.{u₁, u₂} {A : Type u₁} {B : Type u₂}
    [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B) (hWF : IsWellFilteredSpace A) :
    IsWellFilteredSpace B := by
  rw [isWellFilteredSpace_iff] at hWF ⊢
  intro ℱ hℱfilt hℱcs U hU hsInter
  let g : Set B → Set A := fun K ↦ f ⁻¹' K
  have hg_filt : IsFilteredFamily (g '' ℱ) :=
    hℱfilt.image_of_monotone fun _ _ h ↦ preimage_mono h
  have hg_cs : ∀ K' ∈ g '' ℱ, IsCompactSaturated K' := by
    rintro _ ⟨K, hK, rfl⟩
    rw [isCompactSaturated_iff]
    refine ⟨?_, ?_⟩
    · have hpre : g K = f.symm '' K := by
        ext a
        simp [g, Homeomorph.symm_apply_eq]
      rw [hpre]
      exact (hℱcs K hK).isCompact.image f.symm.continuous
    · intro a a' haa' ha'
      exact (hℱcs K hK).stableUnderGeneralization (haa'.map f.continuous) ha'
  have hsub_pre : ⋂₀ (g '' ℱ) ⊆ f ⁻¹' U := by
    intro a ha
    rw [mem_preimage]
    refine hsInter fun K hK ↦ ?_
    exact ha (f ⁻¹' K) ⟨K, hK, rfl⟩
  obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := hWF hg_filt hg_cs (hU.preimage f.continuous) hsub_pre
  refine ⟨K, hK, fun y hyK ↦ ?_⟩
  obtain ⟨a, rfl⟩ := f.surjective y
  exact hKU hyK

/-- Homeomorphic topological spaces have equivalent `IsWellFilteredSpace` predicates. -/
theorem isWellFilteredSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsWellFilteredSpace X ↔ IsWellFilteredSpace Y :=
  ⟨isWellFilteredSpace_of_homeomorph e, isWellFilteredSpace_of_homeomorph e.symm⟩

/-- **Theorem 4.5**: Let $X$ be a $T_0$ $d$-space. If
its specialization poset $\Omega X$ (`Specialization X`) is a complete lattice (compatible with the
specialization order) and is directed-compact distributive with respect to the topology of $X$,
then $X$ is well-filtered. -/
theorem isWellFilteredSpace_of_specialization_isDirectedCompactDistributive (X : Type u)
    [TopologicalSpace X] [T0Space X] [IsDSpace X] (cl : CompleteLattice (Specialization X))
    (hcl : cl.toPartialOrder = Specialization.instPartialOrder)
    (hDQ : @IsDirectedCompactDistributive (Specialization X) cl
      (TopologicalSpace.induced Specialization.ofEquiv ‹TopologicalSpace X›)) :
    IsWellFilteredSpace X := by
  let tX : TopologicalSpace X := inferInstance
  have hcont : @Continuous (Specialization X) X
      (TopologicalSpace.induced Specialization.ofEquiv tX) tX Specialization.ofEquiv :=
    continuous_induced_dom
  have hind : @IsInducing (Specialization X) X
      (TopologicalSpace.induced Specialization.ofEquiv tX) tX Specialization.ofEquiv :=
    @IsInducing.mk (Specialization X) X
      (TopologicalSpace.induced Specialization.ofEquiv tX) tX Specialization.ofEquiv rfl
  let tSpec : TopologicalSpace (Specialization X) :=
    TopologicalSpace.induced Specialization.ofEquiv tX
  have hcont_inv : @Continuous X (Specialization X) tX tSpec Specialization.toEquiv :=
    (@continuous_induced_rng X (Specialization X) X
      Specialization.ofEquiv Specialization.toEquiv tX tX).mpr continuous_id
  let e : @Homeomorph (Specialization X) X tSpec tX :=
    @Homeomorph.mk (Specialization X) X tSpec tX Specialization.ofEquiv hcont hcont_inv
  have hOC : @IsOrderCompatibleTopology (Specialization X) cl.toPreorder tSpec :=
    @IsOrderCompatibleTopology.mk (Specialization X) cl.toPreorder tSpec fun a b ↦ by
      have hsp : @Specializes (Specialization X) tSpec a b ↔
          Specialization.ofEquiv a ⤳ Specialization.ofEquiv b :=
        hind.specializes_iff.symm
      rw [hsp, Specialization.ofEquiv_specializes_ofEquiv]
      change @LE.le (Specialization X) Specialization.instPartialOrder.toLE b a ↔
        @LE.le (Specialization X) cl.toPreorder.toLE b a
      rw [hcl]
  have hDSpec : @IsDSpace (Specialization X) tSpec := by
    rw [@isDSpace_iff (Specialization X) tSpec]
    intro D hD
    have hD_X : IsDirectedSet (Specialization.ofEquiv '' D) := by
      rw [isDirectedSet_iff] at hD ⊢
      refine ⟨hD.1.image _, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hca, hcb⟩ := hD.2 a ha b hb
      exact ⟨Specialization.ofEquiv c, ⟨c, hc, rfl⟩, hca.map hcont, hcb.map hcont⟩
    obtain ⟨x, hx⟩ := ‹IsDSpace X›.exists_isGenericPoint_of_isDirectedSet hD_X
    refine ⟨Specialization.toEquiv x, ?_⟩
    have hpre : @closure (Specialization X) tSpec D =
        @closure (Specialization X) tSpec {Specialization.toEquiv x} := by
      rw [hind.closure_eq_preimage_closure_image, hind.closure_eq_preimage_closure_image,
        image_singleton, Specialization.ofEquiv_toEquiv]
      exact congrArg (Specialization.ofEquiv ⁻¹' ·) hx.def.symm
    simpa [isGenericPoint_def] using hpre.symm
  have hWFSpec : @IsWellFilteredSpace (Specialization X) tSpec :=
    @isWellFilteredSpace_of_isDirectedCompactDistributive (Specialization X) cl tSpec hOC hDSpec hDQ
  exact @isWellFilteredSpace_of_homeomorph (Specialization X) X tSpec tX e hWFSpec

/-- **Corollary 4.6**: Let $X$ be a $T_0$ $d$-space. If
its specialization poset $\Omega X$ (`Specialization X`) is a complete lattice (compatible with the
specialization order) and is directed-arbitrary distributive, then $X$ is well-filtered. -/
theorem isWellFilteredSpace_of_specialization_isDirectedArbitraryDistributive (X : Type u)
    [TopologicalSpace X] [T0Space X] [IsDSpace X] (cl : CompleteLattice (Specialization X))
    (hcl : cl.toPartialOrder = Specialization.instPartialOrder)
    (hDA : @IsDirectedArbitraryDistributive (Specialization X) cl) :
    IsWellFilteredSpace X :=
  isWellFilteredSpace_of_specialization_isDirectedCompactDistributive X cl hcl
    (@IsDirectedArbitraryDistributive.isDirectedCompactDistributive (Specialization X) cl
      (TopologicalSpace.induced Specialization.ofEquiv ‹TopologicalSpace X›) hDA)

/-- **Question 4.7**: Open problem asking whether
every order-compatible $d$-topology on a complete lattice is well-filtered. -/
def EveryOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered.{u₁} : Prop :=
  ∀ (L : Type u₁) [CompleteLattice L] (τ : TopologicalSpace L),
    @IsOrderCompatibleTopology L _ τ → @IsDSpace L τ → @IsWellFilteredSpace L τ

/-- Equivalent formulation of Question 4.7:
every order-compatible $d$-topology on a complete lattice $L$ is well-filtered if and only if
there is no complete lattice $L$ and $d$-topology $\tau$ strictly between $\upsilon(L)$ and
$\sigma(L)$ (`Topology.scott L Set.univ < τ ∧ τ < Topology.upper L`) such that $(L, \tau)$ is
not well-filtered. -/
theorem
    everyOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered_iff_not_exists_strict_between.{u₁} :
    EveryOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered.{u₁} ↔
      ¬ ∃ (L : Type u₁) (_ : CompleteLattice L) (τ : TopologicalSpace L),
        Topology.scott L Set.univ < τ ∧ τ < Topology.upper L ∧
          @IsDSpace L τ ∧ ¬ @IsWellFilteredSpace L τ := by
  constructor
  · intro hAll
    rintro ⟨L, cl, τ, hgt, hlt, hD, hnotWF⟩
    have hOC : @IsOrderCompatibleTopology L _ τ :=
      ((@isOrderCompatibleTopology_and_isDSpace_iff L cl.toPartialOrder τ).mpr
        ⟨Order.instIsDirectedCompleteOfCompleteLattice, hgt.le, hlt.le⟩).1
    exact hnotWF (@hAll L cl τ hOC hD)
  · intro hNoStrict L cl τ hOC hD
    obtain ⟨_, hscott_le, hle_upper⟩ :=
      (@isOrderCompatibleTopology_and_isDSpace_iff L cl.toPartialOrder τ).mp ⟨hOC, hD⟩
    by_cases hEqScott : Topology.scott L Set.univ = τ
    · rw [← hEqScott]
      exact @Topology.IsScott.isWellFilteredSpace_of_completeLattice L cl
        (Topology.scott L Set.univ)
        (@Topology.IsScott.mk L Set.univ cl.toPreorder (Topology.scott L Set.univ) rfl)
    · by_cases hEqUpper : τ = Topology.upper L
      · rw [hEqUpper]
        exact @IsWellFilteredSpace.of_quasiSober L (Topology.upper L)
          (@Topology.IsUpper.quasiSober_of_completeLattice L cl (Topology.upper L)
            (@Topology.IsUpper.mk L (Topology.upper L) cl.toPreorder rfl))
      · by_contra hnotWF
        exact hNoStrict ⟨L, cl, τ, lt_of_le_of_ne hscott_le hEqScott,
          lt_of_le_of_ne hle_upper hEqUpper, hD, hnotWF⟩

/-- Intended-domain witness applying Theorem 4.3
(`isWellFilteredSpace_of_isDirectedCompactDistributive`) to `(DiamondNat, σ(DiamondNat))`:
`(DiamondNat, σ(DiamondNat))` is well-filtered. -/
theorem isWellFilteredSpace_scott_diamondNat :
    @IsWellFilteredSpace DiamondNat (Topology.scott DiamondNat Set.univ) := by
  let tS : TopologicalSpace DiamondNat := Topology.scott DiamondNat Set.univ
  have hIsScott : @Topology.IsScott DiamondNat Set.univ _ tS := ⟨rfl⟩
  have hOC : @IsOrderCompatibleTopology DiamondNat _ tS :=
    @instIsOrderCompatibleTopologyOfIsScott DiamondNat _ tS hIsScott
  have hWF : @IsWellFilteredSpace DiamondNat tS :=
    @Topology.IsScott.isWellFilteredSpace_of_completeLattice DiamondNat _ tS hIsScott
  have hD : @IsDSpace DiamondNat tS := @IsDSpace.of_isWellFilteredSpace DiamondNat tS hWF
  exact @isWellFilteredSpace_of_isDirectedCompactDistributive DiamondNat _ tS hOC hD
    DiamondNat.isDirectedCompactDistributive_scott_diamondNat

/-- Joint `[Nontrivial]` witness for Example 4.2 and Theorem 4.3: `(DiamondNat, σ(DiamondNat))`
is a nontrivial complete lattice equipped with an order-compatible $d$-topology that satisfies
directed-compact distributivity (`IsDirectedCompactDistributive`) and is therefore well-filtered,
while `DiamondNat` fails directed-arbitrary distributivity (`¬ IsDirectedArbitraryDistributive`). -/
theorem diamondNat_separating_witness :
    Nontrivial DiamondNat ∧
      @IsOrderCompatibleTopology DiamondNat _ (Topology.scott DiamondNat Set.univ) ∧
      @IsDSpace DiamondNat (Topology.scott DiamondNat Set.univ) ∧
      @IsDirectedCompactDistributive DiamondNat DiamondNat.instCompleteLattice
        (Topology.scott DiamondNat Set.univ) ∧
      ¬ IsDirectedArbitraryDistributive DiamondNat ∧
      @IsWellFilteredSpace DiamondNat (Topology.scott DiamondNat Set.univ) := by
  let tS : TopologicalSpace DiamondNat := Topology.scott DiamondNat Set.univ
  have hIsScott : @Topology.IsScott DiamondNat Set.univ _ tS := ⟨rfl⟩
  have hOC : @IsOrderCompatibleTopology DiamondNat _ tS :=
    @instIsOrderCompatibleTopologyOfIsScott DiamondNat _ tS hIsScott
  have hWF : @IsWellFilteredSpace DiamondNat tS := isWellFilteredSpace_scott_diamondNat
  have hD : @IsDSpace DiamondNat tS := @IsDSpace.of_isWellFilteredSpace DiamondNat tS hWF
  have hnontriv : Nontrivial DiamondNat :=
    ⟨⟨DiamondNat.bot, DiamondNat.top, fun h ↦ DiamondNat.noConfusion h⟩⟩
  exact ⟨hnontriv, hOC, hD, DiamondNat.isDirectedCompactDistributive_scott_diamondNat,
    DiamondNat.not_isDirectedArbitraryDistributive_diamondNat, hWF⟩

end MainApplications

end Papers.arxiv_2606_18796
