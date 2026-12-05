module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.Configuration.CyclicPlane
public import Papers.arxiv_2603_06799.RandomBijections
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Projective Plane Superposition and Polynomial-Size Partial Steiner Ordering Arrows

This module formalizes Section 3.2 and Theorem 3.2 (`\label{thm:winkler}`) of Ayush Basu,
Daniel Dobak, Vojtěch Rödl, and Marcelo Sales, *"On Ramsey numbers of Steiner systems"*
(`arXiv:2603.06799`):

- Bertrand prime selection $N \le p \le 2N$ (`exists_prime_ge_and_le_two_mul`).
- Cyclic projective plane $(p + 1)$-uniform hypergraphs `projPlaneHypergraph` on
  `ZMod (p ^ 2 + p + 1)` constructed from Singer planar difference sets
  (`Finset.exists_isDifferenceSet_planar_of_isPrimePow`), together with properties `(P1)` vertex
  and edge counts $p^2 + p + 1$, `(P2)` unique line through every $2$-element point set, and `(P3)`
  singleton intersection $|L_1 \cap L_2| = 1$ for distinct lines $L_1 \ne L_2$.
- Superposition `superposedHypergraph` of random line-embedded copies of `auxHypergraph` across the
  $p^2 + p + 1$ lines of `projPlaneHypergraph`, unconditionally a partial Steiner $(k, k-1)$-system
  (`isPartialSteinerSystem_superposedHypergraph`).
- Product-and-union probabilistic existence argument over all linear orderings of
  `ZMod (p ^ 2 + p + 1)` (`exists_superposedHypergraph_ordArrows`), and embedding into `Fin (n ^ C)`
  ($C = 2k^2 + 8k$) proving **Theorem 3.2** both on `GFamily.{0}` / `revGFamily.{0}` (`thm_winkler`)
  and universe-polymorphically on `GFamily.{u}` / `revGFamily.{u}` (`thm_winkler_univ`).

## Main declarations

- `Papers.«arxiv-2603.06799».exists_prime_ge_and_le_two_mul`: Bertrand prime $N \le p \le 2N$.
- `Papers.«arxiv-2603.06799».projPlaneHypergraph`: $(p + 1)$-uniform cyclic projective plane
  hypergraph of prime order $p$ on `ZMod (p ^ 2 + p + 1)`, with `card_projPlaneVertices`,
  `card_edges_projPlaneHypergraph`, `existsUnique_edge_projPlaneHypergraph`, and
  `card_inter_projPlaneHypergraph_eq_one`.
- `Papers.«arxiv-2603.06799».superposedHypergraph`,
  `isPartialSteinerSystem_superposedHypergraph`: line-superposed $(k, k-1)$-system on
  `ZMod (p ^ 2 + p + 1)`.
- `Papers.«arxiv-2603.06799».thm_winkler`, `thm_winkler_univ`: polynomial-size partial Steiner
  $(k, k-1)$-system $H$ on `Fin (n ^ C)` satisfying $H \to_{\mathrm{ord}} \mathcal{G}_I^{(k)}(n)$
  and $H \to_{\mathrm{ord}} \mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$.

## Source correspondence

- `ramsey_steiner.tex`, lines 3027–3032 (`\label{thm:winkler}`): `thm_winkler`, `thm_winkler_univ`.
- `ramsey_steiner.tex`, lines 3227–3267: `exists_prime_ge_and_le_two_mul`, `projPlaneHypergraph`,
  `superposedHypergraph`, `isPartialSteinerSystem_superposedHypergraph`,
  `exists_superposedHypergraph_ordArrows`.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset TauCeti

universe u

section RandomOrderings

/-- Local decidable equality on `AuxVertex k n I` derived from finite-domain function equality. -/
local instance instDecidableEqAuxVertexOrd (k n : ℕ) (I : Finset ℕ) :
    DecidableEq (AuxVertex k n I) :=
  @instDecidableEqSum _ _
    (@Sigma.instDecidableEqSigma _ _ inferInstance fun _ ↦ Fintype.decidablePiFintype)
    inferInstance

/-! ### Bertrand prime and cyclic projective plane hypergraph -/

/-- By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), for every $N \ge 2$ there
exists a prime $p$ satisfying $N \le p \le 2N$. -/
theorem exists_prime_ge_and_le_two_mul {N : ℕ} (hN : 2 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 2 * N := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (N - 1) (by omega)
  exact ⟨p, hp, by omega, hle.trans (by omega)⟩

/-- Abbreviation for the point count $p^2 + p + 1$ of a projective plane of order $p$. -/
abbrev projPlaneOrderCard (p : ℕ) : ℕ := p ^ 2 + p + 1

/-- Local `NeZero (projPlaneOrderCard p)` instance since $p^2 + p + 1 \ge 1$. -/
local instance instNeZeroProjPlaneOrderCard (p : ℕ) : NeZero (projPlaneOrderCard p) :=
  ⟨by positivity⟩

private noncomputable def chosenPlanarDiffSet {p : ℕ} (hp : p.Prime) :
    Finset (ZMod (projPlaneOrderCard p)) :=
  (Finset.exists_isDifferenceSet_planar_of_isPrimePow hp.isPrimePow).choose

private lemma isDifferenceSet_chosenPlanarDiffSet {p : ℕ} (hp : p.Prime) :
    (chosenPlanarDiffSet hp).IsDifferenceSet (projPlaneOrderCard p) (p + 1) 1 :=
  (Finset.exists_isDifferenceSet_planar_of_isPrimePow hp.isPrimePow).choose_spec

/-- Cyclic projective plane $\mathcal{L}_p$ of prime order $p$ realized as a $(p + 1)$-uniform
hypergraph on `ZMod (p ^ 2 + p + 1)` via the translate development of a Singer planar difference
set. -/
noncomputable def projPlaneHypergraph {p : ℕ} (hp : p.Prime) :
    UniformHypergraph (p + 1) (ZMod (projPlaneOrderCard p)) where
  edges := (chosenPlanarDiffSet hp).differenceSetDevelopment
  edge_card _ hL := (isDifferenceSet_chosenPlanarDiffSet hp).card_mem_differenceSetDevelopment hL

/-- Property `(P1)` (vertex count): `ZMod (p ^ 2 + p + 1)` has $p^2 + p + 1$ vertices. -/
theorem card_projPlaneVertices (p : ℕ) :
    Fintype.card (ZMod (projPlaneOrderCard p)) = p ^ 2 + p + 1 :=
  ZMod.card (projPlaneOrderCard p)

/-- Property `(P1)` (edge count): `projPlaneHypergraph hp` has $p^2 + p + 1$ edges. -/
theorem card_edges_projPlaneHypergraph {p : ℕ} (hp : p.Prime) :
    #(projPlaneHypergraph hp).edges = p ^ 2 + p + 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  exact (isDifferenceSet_chosenPlanarDiffSet hp).card_differenceSetDevelopment
    (by omega) (by dsimp [projPlaneOrderCard]; nlinarith)

/-- Property `(P2)` (full Steiner $(p + 1, 2)$-system): every $2$-element subset of
`ZMod (p ^ 2 + p + 1)` is contained in a unique edge of `projPlaneHypergraph hp`. -/
theorem existsUnique_edge_projPlaneHypergraph {p : ℕ} (hp : p.Prime)
    {T : Finset (ZMod (projPlaneOrderCard p))} (hT : #T = 2) :
    ∃! L : Finset (ZMod (projPlaneOrderCard p)), L ∈ (projPlaneHypergraph hp).edges ∧ T ⊆ L := by
  have hp2 : 2 ≤ p := hp.two_le
  have hcard : #((projPlaneHypergraph hp).edges.filter fun L ↦ T ⊆ L) = 1 :=
    (isDifferenceSet_chosenPlanarDiffSet hp).card_filter_subset_differenceSetDevelopment
      (by omega) (by dsimp [projPlaneOrderCard]; nlinarith) hT
  obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hcard
  refine ⟨L, ?_, fun L' hL' ↦ ?_⟩
  · have hmem : L ∈ (projPlaneHypergraph hp).edges.filter fun β ↦ T ⊆ β :=
      hL.symm ▸ Finset.mem_singleton_self L
    exact Finset.mem_filter.mp hmem
  · have hmem : L' ∈ (projPlaneHypergraph hp).edges.filter fun β ↦ T ⊆ β :=
      Finset.mem_filter.mpr hL'
    exact Finset.mem_singleton.mp (hL ▸ hmem)

/-- `projPlaneHypergraph hp` is in particular a partial Steiner $(p + 1, 2)$-system. -/
theorem isPartialSteinerSystem_projPlaneHypergraph {p : ℕ} (hp : p.Prime) :
    IsPartialSteinerSystem 2 (projPlaneHypergraph hp) := by
  rw [isPartialSteinerSystem_iff]
  intro T hT L₁ hL₁ hTL₁ L₂ hL₂ hTL₂
  obtain ⟨L, _, huniq⟩ := existsUnique_edge_projPlaneHypergraph hp hT
  exact (huniq L₁ ⟨hL₁, hTL₁⟩).trans (huniq L₂ ⟨hL₂, hTL₂⟩).symm

/-- Property `(P3)`: any two distinct lines of `projPlaneHypergraph hp` intersect in exactly one
point. -/
theorem card_inter_projPlaneHypergraph_eq_one {p : ℕ} (hp : p.Prime)
    {L₁ L₂ : Finset (ZMod (projPlaneOrderCard p))}
    (hL₁ : L₁ ∈ (projPlaneHypergraph hp).edges)
    (hL₂ : L₂ ∈ (projPlaneHypergraph hp).edges) (hne : L₁ ≠ L₂) :
    #(L₁ ∩ L₂) = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hle1 : #(L₁ ∩ L₂) < 2 := by
    have hlin := isPartialSteinerSystem_projPlaneHypergraph hp
    exact (isPartialSteinerSystem_iff_card_inter_lt.mp hlin) hL₁ hL₂ hne
  have hpos : 0 < #(L₁ ∩ L₂) := by
    by_contra h0
    have hdisj : Disjoint L₁ L₂ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hL₁_card : #L₁ = p + 1 := (projPlaneHypergraph hp).edge_card L₁ hL₁
    have hL₂_card : #L₂ = p + 1 := (projPlaneHypergraph hp).edge_card L₂ hL₂
    let pairs := L₁ ×ˢ L₂
    have hpairs_card : #pairs = (p + 1) ^ 2 := by
      rw [Finset.card_product, hL₁_card, hL₂_card, sq]
    let lineOfPair : ZMod (projPlaneOrderCard p) × ZMod (projPlaneOrderCard p) →
        Finset (ZMod (projPlaneOrderCard p)) := fun xy ↦
      if h : xy.1 ≠ xy.2 then
        (existsUnique_edge_projPlaneHypergraph hp (Finset.card_pair h)).choose
      else ∅
    have hline_spec : ∀ xy ∈ pairs,
        lineOfPair xy ∈ (projPlaneHypergraph hp).edges ∧ {xy.1, xy.2} ⊆ lineOfPair xy := by
      intro xy hxy
      rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      have hne_xy : xy.1 ≠ xy.2 := fun hEq ↦
        Finset.disjoint_left.mp hdisj hx (hEq ▸ hy)
      have hlop : lineOfPair xy =
          (existsUnique_edge_projPlaneHypergraph hp (Finset.card_pair hne_xy)).choose := by
        simp [lineOfPair, hne_xy]
      rw [hlop]
      exact (existsUnique_edge_projPlaneHypergraph hp (Finset.card_pair hne_xy)).choose_spec.1
    have hinj : Set.InjOn lineOfPair (pairs : Set _) := by
      intro xy₁ hxy₁ xy₂ hxy₂ hEq
      rw [Finset.mem_coe] at hxy₁ hxy₂
      have hs₁ := (hline_spec xy₁ hxy₁).2
      have hs₂ := (hline_spec xy₂ hxy₂).2
      rcases Finset.mem_product.mp hxy₁ with ⟨hx₁, hy₁⟩
      rcases Finset.mem_product.mp hxy₂ with ⟨hx₂, hy₂⟩
      let L := lineOfPair xy₁
      have hLL : lineOfPair xy₂ = L := hEq.symm
      have hL_edge : L ∈ (projPlaneHypergraph hp).edges := (hline_spec xy₁ hxy₁).1
      have hx₁L : xy₁.1 ∈ L := hs₁ (Finset.mem_insert_self _ _)
      have hy₁L : xy₁.2 ∈ L := hs₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hx₂L : xy₂.1 ∈ L := by rw [← hLL]; exact hs₂ (Finset.mem_insert_self _ _)
      have hy₂L : xy₂.2 ∈ L := by
        rw [← hLL]; exact hs₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hL_ne_L₁ : L ≠ L₁ := fun hLL₁ ↦
        Finset.disjoint_left.mp hdisj (hLL₁ ▸ hy₁L) hy₁
      have hL_ne_L₂ : L ≠ L₂ := fun hLL₂ ↦
        Finset.disjoint_left.mp hdisj hx₁ (hLL₂ ▸ hx₁L)
      have hint₁ : #(L ∩ L₁) ≤ 1 := by
        have := (isPartialSteinerSystem_iff_card_inter_lt.mp
          (isPartialSteinerSystem_projPlaneHypergraph hp)) hL_edge hL₁ hL_ne_L₁
        omega
      have hint₂ : #(L ∩ L₂) ≤ 1 := by
        have := (isPartialSteinerSystem_iff_card_inter_lt.mp
          (isPartialSteinerSystem_projPlaneHypergraph hp)) hL_edge hL₂ hL_ne_L₂
        omega
      have heq₁ : xy₁.1 = xy₂.1 :=
        Finset.card_le_one.mp hint₁ xy₁.1 (Finset.mem_inter.mpr ⟨hx₁L, hx₁⟩)
          xy₂.1 (Finset.mem_inter.mpr ⟨hx₂L, hx₂⟩)
      have heq₂ : xy₁.2 = xy₂.2 :=
        Finset.card_le_one.mp hint₂ xy₁.2 (Finset.mem_inter.mpr ⟨hy₁L, hy₁⟩)
          xy₂.2 (Finset.mem_inter.mpr ⟨hy₂L, hy₂⟩)
      exact Prod.ext heq₁ heq₂
    have himg_sub : pairs.image lineOfPair ⊆ (projPlaneHypergraph hp).edges := by
      intro L hL
      rcases Finset.mem_image.mp hL with ⟨xy, hxy, rfl⟩
      exact (hline_spec xy hxy).1
    have hcard_le : (p + 1) ^ 2 ≤ p ^ 2 + p + 1 := by
      calc (p + 1) ^ 2 = #pairs := hpairs_card.symm
        _ = #(pairs.image lineOfPair) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(projPlaneHypergraph hp).edges := Finset.card_le_card himg_sub
        _ = p ^ 2 + p + 1 := card_edges_projPlaneHypergraph hp
    nlinarith
  omega

/-! ### Superposed $(k, k-1)$-system across projective-plane lines -/

/-- Canonical arbitrary embedding `AuxVertex k n I ↪ Fin (p + 1)` when `auxN k n ≤ p + 1`. -/
noncomputable def auxToLineEmb {k n p : ℕ} {I : Finset ℕ}
    (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp_ge : auxN k n ≤ p + 1) :
    AuxVertex k n I ↪ Fin (p + 1) :=
  (Fintype.equivFinOfCardEq (card_auxVertex hn hI h1)).toEmbedding.trans
    (Fin.castLEOrderEmb hp_ge).toEmbedding

/-- Padded auxiliary $(k, k-1)$-system $\tilde{R}$ on `Fin (p + 1)` obtained by pushing forward
`auxHypergraph` along `auxToLineEmb` (adding $p + 1 - N$ isolated vertices). -/
noncomputable def paddedAuxHypergraph {k n p : ℕ} {I : Finset ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp_ge : auxN k n ≤ p + 1) :
    UniformHypergraph k (Fin (p + 1)) :=
  (auxHypergraph hk hI).mapEmb (auxToLineEmb hn hI h1 hp_ge)

private def lineSubtypeEmb {v : ℕ} (L : Finset (ZMod v)) : ↥L ↪ ZMod v :=
  Function.Embedding.subtype (· ∈ L)

/-- Copy $\tilde{R}_L$ of `paddedAuxHypergraph` placed on a line $L \in \mathcal{L}_p$ via a
bijection $\psi_L : L \simeq \mathrm{Fin}(p + 1)$ (viewed on the ambient vertex set
`ZMod (p ^ 2 + p + 1)`). -/
noncomputable def lineCopyHypergraph {k n p : ℕ} {I : Finset ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp_ge : auxN k n ≤ p + 1)
    (L : Finset (ZMod (projPlaneOrderCard p)))
    (ψL : ↥L ≃ Fin (p + 1)) :
    UniformHypergraph k (ZMod (projPlaneOrderCard p)) :=
  ((paddedAuxHypergraph hk hn hI h1 hp_ge).mapEquiv ψL.symm).mapEmb (lineSubtypeEmb L)

private lemma subset_line_of_mem_lineCopyHypergraph {k n p : ℕ} {I : Finset ℕ}
    {hk : 1 ≤ k} {hn : 1 ≤ n} {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)} {h1 : 1 ∈ I}
    {hp_ge : auxN k n ≤ p + 1}
    {L : Finset (ZMod (projPlaneOrderCard p))} {ψL : ↥L ≃ Fin (p + 1)}
    {e : Finset (ZMod (projPlaneOrderCard p))}
    (he : e ∈ (lineCopyHypergraph hk hn hI h1 hp_ge L ψL).edges) :
    e ⊆ L := by
  rcases UniformHypergraph.mem_mapEmb_edges_iff.mp he with ⟨e₀, _, rfl⟩
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
  exact u.2

private lemma isPartialSteinerSystem_lineCopyHypergraph {k n p : ℕ} {I : Finset ℕ}
    (hk1 : 1 ≤ k) (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp_ge : auxN k n ≤ p + 1)
    (L : Finset (ZMod (projPlaneOrderCard p))) (ψL : ↥L ≃ Fin (p + 1)) :
    IsPartialSteinerSystem (k - 1) (lineCopyHypergraph hk1 hn hI h1 hp_ge L ψL) := by
  exact (((isPartialSteinerSystem_auxHypergraph hk1 hI).mapEmb _).mapEquiv _).mapEmb _

/-- Union hypergraph $H(\omega) = \bigcup_{L \in \mathcal{L}_p} \tilde{R}_L$ on
`ZMod (p ^ 2 + p + 1)` parametrized by a tuple of line bijections
$\omega : \prod_{L \in \mathcal{L}_p} (L \simeq \mathrm{Fin}(p + 1))$. -/
noncomputable def superposedHypergraph {k n p : ℕ} {I : Finset ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp : p.Prime) (hp_ge : auxN k n ≤ p + 1)
    (ω : ∀ L : ↥(projPlaneHypergraph hp).edges, ↥L.1 ≃ Fin (p + 1)) :
    UniformHypergraph k (ZMod (projPlaneOrderCard p)) where
  edges := (Finset.univ : Finset ↥(projPlaneHypergraph hp).edges).biUnion fun L ↦
    (lineCopyHypergraph hk hn hI h1 hp_ge L.1 (ω L)).edges
  edge_card e he := by
    rcases Finset.mem_biUnion.mp he with ⟨L, _, heL⟩
    exact (lineCopyHypergraph hk hn hI h1 hp_ge L.1 (ω L)).edge_card e heL

/-- For every choice of line bijections $\omega$ and $k \ge 3$, `superposedHypergraph` is
unconditionally a partial Steiner $(k, k-1)$-system: any $(k-1)$-subset has size $\ge 2$, hence
determines a unique projective-plane line $L$, within which $\tilde{R}_L$ is a $(k, k-1)$-system. -/
theorem isPartialSteinerSystem_superposedHypergraph {k n p : ℕ} {I : Finset ℕ}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp : p.Prime) (hp_ge : auxN k n ≤ p + 1)
    (ω : ∀ L : ↥(projPlaneHypergraph hp).edges, ↥L.1 ≃ Fin (p + 1)) :
    IsPartialSteinerSystem (k - 1)
      (superposedHypergraph (by omega) hn hI h1 hp hp_ge ω) := by
  rw [isPartialSteinerSystem_iff]
  intro T hT e₁ he₁ hTe₁ e₂ he₂ hTe₂
  rcases Finset.mem_biUnion.mp he₁ with ⟨L₁, _, he₁L⟩
  rcases Finset.mem_biUnion.mp he₂ with ⟨L₂, _, he₂L⟩
  have hTL₁ : T ⊆ L₁.1 := hTe₁.trans (subset_line_of_mem_lineCopyHypergraph he₁L)
  have hTL₂ : T ⊆ L₂.1 := hTe₂.trans (subset_line_of_mem_lineCopyHypergraph he₂L)
  have h2le : 2 ≤ #T := by omega
  obtain ⟨P, hPT, hPcard⟩ := Finset.exists_subset_card_eq h2le
  have hL_eq : L₁ = L₂ := by
    apply Subtype.ext
    obtain ⟨L₀, _, huniq⟩ := existsUnique_edge_projPlaneHypergraph hp hPcard
    exact (huniq L₁.1 ⟨L₁.2, hPT.trans hTL₁⟩).trans
      (huniq L₂.1 ⟨L₂.2, hPT.trans hTL₂⟩).symm
  subst hL_eq
  exact isPartialSteinerSystem_iff.mp
    (isPartialSteinerSystem_lineCopyHypergraph (by omega) hn hI h1 hp_ge L₁.1 (ω L₁))
    hT he₁L hTe₁ he₂L hTe₂

/-! ### Per-line pushforward of uniform bijections to uniform injections -/

private noncomputable def lineInducedInj {k n p : ℕ} {I : Finset ℕ}
    (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp_ge : auxN k n ≤ p + 1)
    {L : Finset (ZMod (projPlaneOrderCard p))} (hLcard : #L = p + 1)
    (ord : LinearOrder (ZMod (projPlaneOrderCard p)))
    (ψL : ↥L ≃ Fin (p + 1)) :
    AuxVertex k n I ↪ Fin (p + 1) :=
  let ordL : LinearOrder ↥L :=
    @LinearOrder.lift' ↥L (ZMod (projPlaneOrderCard p)) ord Subtype.val Subtype.val_injective
  let rankL : ↥L ≃ Fin (p + 1) :=
    (@Fintype.orderIsoFinOfCardEq ↥L ordL _ (p + 1)
      ((Fintype.card_coe L).trans hLcard)).symm.toEquiv
  (auxToLineEmb hn hI h1 hp_ge).trans (ψL.symm.trans rankL).toEmbedding

private lemma lineCopy_embeds_of_isGoodInjection {k n p : ℕ} {I : Finset ℕ}
    {hk : 1 ≤ k} {hn : 1 ≤ n} {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)} {h1 : 1 ∈ I}
    {hp_ge : auxN k n ≤ p + 1}
    {L : Finset (ZMod (projPlaneOrderCard p))} (hLcard : #L = p + 1)
    {ord : LinearOrder (ZMod (projPlaneOrderCard p))}
    {ψL : ↥L ≃ Fin (p + 1)} {G : OrderedHypergraph.{0} k}
    (hemb : OrdEmbeds G
      (orderedAuxHypergraphEmb hk hI (lineInducedInj hn hI h1 hp_ge hLcard ord ψL))) :
    OrdEmbeds G
      (@OrderedHypergraph.mk k (ZMod (projPlaneOrderCard p)) _ ord
        (lineCopyHypergraph hk hn hI h1 hp_ge L ψL)) := by
  let Hord := @OrderedHypergraph.mk k (ZMod (projPlaneOrderCard p)) _ ord
    (lineCopyHypergraph hk hn hI h1 hp_ge L ψL)
  let Rord := orderedAuxHypergraphEmb hk hI (lineInducedInj hn hI h1 hp_ge hLcard ord ψL)
  let ordL : LinearOrder ↥L :=
    @LinearOrder.lift' ↥L (ZMod (projPlaneOrderCard p)) ord Subtype.val Subtype.val_injective
  let isoFinL : Fin (p + 1) ≃o ↥L :=
    @Fintype.orderIsoFinOfCardEq ↥L ordL _ (p + 1) ((Fintype.card_coe L).trans hLcard)
  let fMap : AuxVertex k n I ↪ ZMod (projPlaneOrderCard p) :=
    ((auxToLineEmb hn hI h1 hp_ge).trans ψL.symm.toEmbedding).trans (lineSubtypeEmb L)
  have hfMap_mem : ∀ v : AuxVertex k n I, fMap v ∈ L := fun v ↦
    (ψL.symm (auxToLineEmb hn hI h1 hp_ge v)).2
  have hrel : ∀ a b : Rord.V, (fMap a : Hord.V) ≤ (fMap b : Hord.V) ↔ a ≤ b := by
    intro a b
    have ha : isoFinL.symm ⟨fMap a, hfMap_mem a⟩ =
        lineInducedInj hn hI h1 hp_ge hLcard ord ψL a := rfl
    have hb : isoFinL.symm ⟨fMap b, hfMap_mem b⟩ =
        lineInducedInj hn hI h1 hp_ge hLcard ord ψL b := rfl
    change (@LE.le ↥L ordL.toLE ⟨fMap a, hfMap_mem a⟩ ⟨fMap b, hfMap_mem b⟩) ↔
      lineInducedInj hn hI h1 hp_ge hLcard ord ψL a ≤
        lineInducedInj hn hI h1 hp_ge hLcard ord ψL b
    rw [← ha, ← hb]
    exact isoFinL.symm.le_iff_le.symm
  let rToH : Rord.V ↪o Hord.V :=
    { toEmbedding := fMap
      map_rel_iff' := by intro a b; exact hrel a b }
  refine hemb.trans (ordEmbeds_iff.mpr ⟨rToH, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩)
  let eAux : Finset (AuxVertex k n I) := e
  have heAux : eAux ∈ (auxHypergraph hk hI).edges := he
  have hmem1 : eAux.map (auxToLineEmb hn hI h1 hp_ge) ∈
      (paddedAuxHypergraph hk hn hI h1 hp_ge).edges :=
    UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨eAux, heAux, rfl⟩
  have hmem2 : (eAux.map (auxToLineEmb hn hI h1 hp_ge)).map ψL.symm.toEmbedding ∈
      ((paddedAuxHypergraph hk hn hI h1 hp_ge).mapEquiv ψL.symm).edges :=
    UniformHypergraph.map_mem_mapEquiv_edges_iff.mpr hmem1
  have hmem3 :
      ((eAux.map (auxToLineEmb hn hI h1 hp_ge)).map ψL.symm.toEmbedding).map (lineSubtypeEmb L) ∈
        (lineCopyHypergraph hk hn hI h1 hp_ge L ψL).edges :=
    UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨_, hmem2, rfl⟩
  have hmapEq :
      ((eAux.map (auxToLineEmb hn hI h1 hp_ge)).map ψL.symm.toEmbedding).map (lineSubtypeEmb L) =
        eAux.map fMap := by
    rw [Finset.map_map, Finset.map_map]
    rfl
  rw [hmapEq] at hmem3
  exact hmem3

private lemma card_perm_res_eq_mul_card_emb {M N : ℕ} (f₀ : Fin N ↪ Fin M)
    (P : (Fin N ↪ Fin M) → Prop) [DecidablePred P] :
    (Fintype.card (Fin M ≃ Fin M) : ℝ) > 0 ∧
      (#(Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ P (f₀.trans σ.toEmbedding)) : ℝ) /
        (Fintype.card (Fin M ≃ Fin M) : ℝ) =
      (#(Finset.univ.filter P) : ℝ) / (Fintype.card (Fin N ↪ Fin M) : ℝ) := by
  classical
  have hPermPos : (0 : ℝ) < Fintype.card (Fin M ≃ Fin M) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hPermPos, ?_⟩
  by_cases hNM : N ≤ M
  · let E₀ : Finset (Fin M) := Finset.univ.map f₀
    have hE₀_card : #E₀ = N := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let toEmb : (Fin M ≃ Fin M) → (Fin N ↪ Fin M) := fun σ ↦ f₀.trans σ.toEmbedding
    have hfiber_const : ∀ φ : Fin N ↪ Fin M,
        #(Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ toEmb σ = φ) = (M - N).factorial := by
      intro φ
      let g : ↥E₀ ↪ Fin M :=
        { toFun := fun x ↦ φ (Finset.mem_map.mp x.2).choose
          inj' := by
            intro x₁ x₂ hEq
            have hx₁ := (Finset.mem_map.mp x₁.2).choose_spec.2
            have hx₂ := (Finset.mem_map.mp x₂.2).choose_spec.2
            have hi := φ.injective hEq
            exact Subtype.ext (hx₁.symm.trans ((congrArg f₀ hi).trans hx₂)) }
      have hbij_ext : (Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ toEmb σ = φ) =
          extBij E₀ g := by
        ext σ
        rw [Finset.mem_filter, mem_extBij_iff]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hEq
          apply Function.Embedding.ext
          intro x
          rw [resEmb_apply]
          have hx := (Finset.mem_map.mp x.2).choose_spec.2
          have h1 : σ (f₀ (Finset.mem_map.mp x.2).choose) = φ (Finset.mem_map.mp x.2).choose :=
            DFunLike.congr_fun hEq _
          exact (congrArg σ hx).symm.trans h1
        · intro hEq
          apply Function.Embedding.ext
          intro i
          have hi : f₀ i ∈ E₀ := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hg_eq : σ (f₀ i) = g ⟨f₀ i, hi⟩ :=
            (resEmb_apply E₀ σ ⟨f₀ i, hi⟩).symm.trans (DFunLike.congr_fun hEq ⟨f₀ i, hi⟩)
          rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hg_eq]
          have hchoose : (Finset.mem_map.mp hi).choose = i :=
            f₀.injective (Finset.mem_map.mp hi).choose_spec.2
          exact congrArg (fun j ↦ φ j) hchoose
      rw [hbij_ext]
      let C₁ : Finset (Fin M) := Finset.univ \ E₀
      let C₂ : Finset (Fin M) := Finset.univ \ Finset.univ.map g
      have hC₁ : #C₁ = M - N := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hE₀_card]
      have hC₂ : #C₂ = M - N := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_map, Finset.card_univ, Fintype.card_coe, hE₀_card]
      have hcard_eq : Fintype.card (↥C₁ ≃ ↥C₂) = (M - N).factorial := by
        have e1 : ↥C₁ ≃ Fin (M - N) :=
          Fintype.equivFinOfCardEq ((Fintype.card_coe C₁).trans hC₁)
        have e2 : ↥C₂ ≃ Fin (M - N) :=
          Fintype.equivFinOfCardEq ((Fintype.card_coe C₂).trans hC₂)
        rw [Fintype.card_congr (Equiv.equivCongr e1 e2)]
        exact Fintype.card_perm.trans (by rw [Fintype.card_fin])
      rw [← hcard_eq, ← Finset.card_univ]
      refine Finset.card_bij (fun σ hσ ↦ Equiv.ofBijective
        (fun u : ↥C₁ ↦ (⟨σ u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
          rcases Finset.mem_map.mp hmem with ⟨x, _, hxEq⟩
          have hσx : σ x.1 = g x :=
            (resEmb_apply E₀ σ x).symm.trans (DFunLike.congr_fun (mem_extBij_iff.mp hσ) x)
          have huE₀ : u.1 ∈ E₀ := (σ.injective (hxEq.symm.trans hσx.symm)) ▸ x.2
          exact (Finset.mem_sdiff.mp u.2).2 huE₀⟩⟩ : ↥C₂))
        ⟨fun u₁ u₂ h ↦ Subtype.ext (σ.injective (Subtype.mk.inj h)), fun y ↦ by
          refine ⟨⟨σ.symm y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩⟩,
            Subtype.ext (σ.apply_symm_apply y.1)⟩
          have hσx : σ (σ.symm y.1) = g ⟨σ.symm y.1, hmem⟩ :=
            (resEmb_apply E₀ σ ⟨σ.symm y.1, hmem⟩).symm.trans
              (DFunLike.congr_fun (mem_extBij_iff.mp hσ) ⟨σ.symm y.1, hmem⟩)
          rw [σ.apply_symm_apply] at hσx
          exact (Finset.mem_sdiff.mp y.2).2
            (Finset.mem_map.mpr ⟨⟨σ.symm y.1, hmem⟩, Finset.mem_univ _, hσx.symm⟩)⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro σ₁ hσ₁ σ₂ hσ₂ hEq
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ E₀
        · have h1 := (resEmb_apply E₀ σ₁ ⟨x, hx⟩).symm.trans
            (DFunLike.congr_fun (mem_extBij_iff.mp hσ₁) ⟨x, hx⟩)
          have h2 := (resEmb_apply E₀ σ₂ ⟨x, hx⟩).symm.trans
            (DFunLike.congr_fun (mem_extBij_iff.mp hσ₂) ⟨x, hx⟩)
          exact h1.trans h2.symm
        · have hxC : x ∈ C₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          exact congrArg Subtype.val (Equiv.congr_fun hEq ⟨x, hxC⟩)
      · intro τ _
        let fwd : Fin M → Fin M := fun x ↦
          if hx : x ∈ E₀ then g ⟨x, hx⟩ else (τ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
        have hbij_fwd : Function.Bijective fwd := by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, rfl⟩
          intro x₁ x₂ hEq
          by_cases hx₁ : x₁ ∈ E₀ <;> by_cases hx₂ : x₂ ∈ E₀
          · simp only [fwd, hx₁, hx₂, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (g.injective hEq)
          · simp only [fwd, hx₁, hx₂, ↓reduceDIte] at hEq
            have hmem := (τ ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂, hx₂⟩⟩).2
            exact absurd (Finset.mem_map.mpr ⟨⟨x₁, hx₁⟩, Finset.mem_univ _, hEq⟩)
              (Finset.mem_sdiff.mp hmem).2
          · simp only [fwd, hx₁, hx₂, ↓reduceDIte] at hEq
            have hmem := (τ ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁, hx₁⟩⟩).2
            exact absurd (Finset.mem_map.mpr ⟨⟨x₂, hx₂⟩, Finset.mem_univ _, hEq.symm⟩)
              (Finset.mem_sdiff.mp hmem).2
          · simp only [fwd, hx₁, hx₂, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (τ.injective (Subtype.ext hEq))
        let σ := Equiv.ofBijective fwd hbij_fwd
        have hσ_ext : σ ∈ extBij E₀ g := by
          rw [mem_extBij_iff]
          apply Function.Embedding.ext
          intro x
          rw [resEmb_apply]
          change fwd x.1 = g x
          simp only [fwd, x.2, ↓reduceDIte]
        refine ⟨σ, hσ_ext, ?_⟩
        apply Equiv.ext
        intro u
        apply Subtype.ext
        change fwd u.1 = (τ u).1
        have huNot : u.1 ∉ E₀ := (Finset.mem_sdiff.mp u.2).2
        simp only [fwd, huNot, ↓reduceDIte]
    have hnum_eq : #(Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ P (toEmb σ)) =
        #(Finset.univ.filter P) * (M - N).factorial := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := toEmb)
        (s := Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ P (toEmb σ))
        (t := Finset.univ.filter P)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
      rw [hpart]
      have hfib_P : ∀ φ ∈ Finset.univ.filter P,
          #((Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ P (toEmb σ)).filter
            fun σ ↦ toEmb σ = φ) = (M - N).factorial := by
        intro φ hφ
        have hEq : ((Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ P (toEmb σ)).filter
            fun σ ↦ toEmb σ = φ) =
            Finset.univ.filter fun σ : Fin M ≃ Fin M ↦ toEmb σ = φ := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hφ).2, h⟩⟩
        rw [hEq, hfiber_const φ]
      rw [Finset.sum_congr rfl hfib_P, Finset.sum_const, smul_eq_mul]
    have hden_eq : Fintype.card (Fin M ≃ Fin M) =
        Fintype.card (Fin N ↪ Fin M) * (M - N).factorial := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := toEmb)
        (s := (Finset.univ : Finset (Fin M ≃ Fin M)))
        (t := (Finset.univ : Finset (Fin N ↪ Fin M)))
        (fun _ _ ↦ Finset.mem_univ _)
      rw [← Finset.card_univ, hpart, Finset.sum_congr rfl fun φ _ ↦ hfiber_const φ,
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hfac_pos : (0 : ℝ) < ((M - N).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hnum_eq, hden_eq]
    push_cast
    exact mul_div_mul_right _ _ hfac_pos.ne'
  · exfalso
    have hle : Fintype.card (Fin N) ≤ Fintype.card (Fin M) :=
      Fintype.card_le_of_injective f₀ f₀.injective
    simp only [Fintype.card_fin] at hle
    omega

private lemma bad_line_card_le {k n p : ℕ} {I : Finset ℕ}
    {c₀ : ℝ} {hk1 : 1 ≤ k} (hn : 1 ≤ n)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (hp_ge : auxN k n ≤ p + 1)
    {L : Finset (ZMod (projPlaneOrderCard p))} (hLcard : #L = p + 1)
    (ord : LinearOrder (ZMod (projPlaneOrderCard p)))
    (Q : (AuxVertex k n I ↪ Fin (p + 1)) → Prop) [DecidablePred Q]
    (hQ_le : (#(Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin (p + 1) ↦ ¬ Q φ) : ℝ) /
      (Fintype.card (AuxVertex k n I ↪ Fin (p + 1)) : ℝ) ≤
      Real.exp (-c₀ * (n : ℝ) ^ 2))
    [DecidablePred fun ψL : ↥L ≃ Fin (p + 1) ↦
      ¬ Q (lineInducedInj hn hI h1 hp_ge hLcard ord ψL)] :
    (#(Finset.univ.filter fun ψL : ↥L ≃ Fin (p + 1) ↦
        ¬ Q (lineInducedInj hn hI h1 hp_ge hLcard ord ψL)) : ℝ) ≤
      Real.exp (-c₀ * (n : ℝ) ^ 2) * (Fintype.card (↥L ≃ Fin (p + 1)) : ℝ) := by
  let _ := hk1
  classical
  let ordL : LinearOrder ↥L :=
    @LinearOrder.lift' ↥L (ZMod (projPlaneOrderCard p)) ord Subtype.val Subtype.val_injective
  let rankL : ↥L ≃ Fin (p + 1) :=
    (@Fintype.orderIsoFinOfCardEq ↥L ordL _ (p + 1)
      ((Fintype.card_coe L).trans hLcard)).symm.toEquiv
  let eqV : AuxVertex k n I ≃ Fin (auxN k n) :=
    Fintype.equivFinOfCardEq (card_auxVertex hn hI h1)
  let f₀ : Fin (auxN k n) ↪ Fin (p + 1) := (Fin.castLEOrderEmb hp_ge).toEmbedding
  let P : (Fin (auxN k n) ↪ Fin (p + 1)) → Prop := fun g ↦ ¬ Q (eqV.toEmbedding.trans g)
  let param : (↥L ≃ Fin (p + 1)) ≃ (Fin (p + 1) ≃ Fin (p + 1)) :=
    { toFun := fun ψL ↦ ψL.symm.trans rankL
      invFun := fun σ ↦ (σ.trans rankL.symm).symm
      left_inv := fun ψL ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp }
  have hcard_bij : #(Finset.univ.filter fun ψL : ↥L ≃ Fin (p + 1) ↦
        ¬ Q (lineInducedInj hn hI h1 hp_ge hLcard ord ψL)) =
      #(Finset.univ.filter fun σ : Fin (p + 1) ≃ Fin (p + 1) ↦
        P (f₀.trans σ.toEmbedding)) := by
    refine Finset.card_bij (fun ψL _ ↦ param ψL) ?_ ?_ ?_
    · intro ψL hψL
      have hbad := (Finset.mem_filter.mp hψL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hbad
    · intro _ _ _ _ h; exact param.injective h
    · intro σ hσ
      have hbad := (Finset.mem_filter.mp hσ).2
      refine ⟨param.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        param.apply_symm_apply σ⟩
      have hEq : lineInducedInj hn hI h1 hp_ge hLcard ord (param.symm σ) =
          eqV.toEmbedding.trans (f₀.trans σ.toEmbedding) := by
        apply Function.Embedding.ext
        intro v
        exact Equiv.congr_fun (param.apply_symm_apply σ) (f₀ (eqV v))
      rwa [hEq]
  have hP_ratio : (#(Finset.univ.filter P) : ℝ) /
      (Fintype.card (Fin (auxN k n) ↪ Fin (p + 1)) : ℝ) =
      (#(Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin (p + 1) ↦ ¬ Q φ) : ℝ) /
        (Fintype.card (AuxVertex k n I ↪ Fin (p + 1)) : ℝ) := by
    let embEq : (Fin (auxN k n) ↪ Fin (p + 1)) ≃ (AuxVertex k n I ↪ Fin (p + 1)) :=
      { toFun := fun g ↦ eqV.toEmbedding.trans g
        invFun := fun φ ↦ eqV.symm.toEmbedding.trans φ
        left_inv := fun g ↦ by ext i; simp
        right_inv := fun φ ↦ by ext v; simp }
    have hnum : #(Finset.univ.filter P) =
        #(Finset.univ.filter fun φ : AuxVertex k n I ↪ Fin (p + 1) ↦ ¬ Q φ) := by
      refine Finset.card_bij (fun g _ ↦ embEq g) ?_ ?_ ?_
      · intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
      · intro _ _ _ _ h; exact embEq.injective h
      · intro φ hφ
        refine ⟨embEq.symm φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          embEq.apply_symm_apply φ⟩
        change ¬ Q (embEq (embEq.symm φ))
        rw [embEq.apply_symm_apply]
        exact (Finset.mem_filter.mp hφ).2
    have hden : Fintype.card (Fin (auxN k n) ↪ Fin (p + 1)) =
        Fintype.card (AuxVertex k n I ↪ Fin (p + 1)) := Fintype.card_congr embEq
    rw [hnum, hden]
  obtain ⟨hPermPos, hperm_ratio⟩ := card_perm_res_eq_mul_card_emb f₀ P
  have hcard_tot : Fintype.card (↥L ≃ Fin (p + 1)) =
      Fintype.card (Fin (p + 1) ≃ Fin (p + 1)) := Fintype.card_congr param
  have htot_pos : (0 : ℝ) < Fintype.card (↥L ≃ Fin (p + 1)) := by
    rw [hcard_tot]; exact hPermPos
  rw [← div_le_iff₀ htot_pos]
  have hdec : (@Finset.filter _ (fun ψL : ↥L ≃ Fin (p + 1) ↦
        ¬ Q (lineInducedInj hn hI h1 hp_ge hLcard ord ψL)) _ Finset.univ) =
      Finset.univ.filter fun ψL : ↥L ≃ Fin (p + 1) ↦
        ¬ Q (lineInducedInj hn hI h1 hp_ge hLcard ord ψL) := by
    ext x; simp
  rw [hdec, hcard_bij, hcard_tot, hperm_ratio, hP_ratio]
  exact hQ_le

/-! ### Counting linear orderings and product / union bound -/

private lemma orderIso_symm_lt_iff {V : Type*} [LinearOrder V] [Fintype V]
    (x y : V) :
    x < y ↔
      (Fintype.orderIsoFinOfCardEq V rfl).toEquiv.symm x <
      (Fintype.orderIsoFinOfCardEq V rfl).toEquiv.symm y :=
  (Fintype.orderIsoFinOfCardEq V rfl).symm.lt_iff_lt.symm

private lemma card_linearOrder_le_factorial (V : Type*) [Fintype V] :
    ∃ (S : Finset (LinearOrder V)), (∀ ord : LinearOrder V, ord ∈ S) ∧
      #S ≤ (Fintype.card V).factorial := by
  classical
  let toEquiv : LinearOrder V → (Fin (Fintype.card V) ≃ V) := fun ord ↦
    (@Fintype.orderIsoFinOfCardEq V ord _ (Fintype.card V) rfl).toEquiv
  have hinj : Function.Injective toEquiv := by
    intro ord₁ ord₂ hEq
    apply LinearOrder.ext_lt
    intro x y
    have hx : (toEquiv ord₁).symm x = (toEquiv ord₂).symm x := by rw [hEq]
    have hy : (toEquiv ord₁).symm y = (toEquiv ord₂).symm y := by rw [hEq]
    have hlt₁ := @orderIso_symm_lt_iff V ord₁ _ x y
    have hlt₂ := @orderIso_symm_lt_iff V ord₂ _ x y
    have hmid : (toEquiv ord₁).symm x < (toEquiv ord₁).symm y ↔
        (toEquiv ord₂).symm x < (toEquiv ord₂).symm y := by rw [hx, hy]
    exact hlt₁.trans (hmid.trans hlt₂.symm)
  have ftypeOrd : Fintype (LinearOrder V) := Fintype.ofInjective toEquiv hinj
  refine ⟨@Finset.univ _ ftypeOrd, fun _ ↦ @Finset.mem_univ _ ftypeOrd _, ?_⟩
  calc #(@Finset.univ _ ftypeOrd)
      = @Fintype.card (LinearOrder V) ftypeOrd := @Finset.card_univ _ ftypeOrd
    _ ≤ Fintype.card (Fin (Fintype.card V) ≃ V) :=
        @Fintype.card_le_of_injective _ _ ftypeOrd _ toEquiv hinj
    _ = (Fintype.card V).factorial := by
        have eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eV)]
        exact Fintype.card_perm.trans (by rw [Fintype.card_fin])

private lemma two_mul_factorial_mul_exp_lt_one {c₀ : ℝ} (hc₀ : 0 < c₀) {k v n : ℕ}
    (hv_pos : 1 ≤ v) (hv_le : v ≤ n ^ (2 * k ^ 2 + 8 * k))
    (hn_large : (2 * (k : ℝ) ^ 2 + 8 * (k : ℝ)) * Real.log (n : ℝ) + Real.log 2 < c₀ * (n : ℝ) ^ 2)
    (hn1 : 1 ≤ n) :
    2 * (v.factorial : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) < 1 := by
  have _ := hc₀
  have hvR_pos : (0 : ℝ) < v := by exact_mod_cast hv_pos
  have _ : (0 : ℝ) < n := by exact_mod_cast hn1
  have hfac_le_pow : (v.factorial : ℝ) ≤ (v : ℝ) ^ v := by
    exact_mod_cast Nat.factorial_le_pow v
  have hv_pow_le : (v : ℝ) ≤ (n : ℝ) ^ (2 * k ^ 2 + 8 * k) := by exact_mod_cast hv_le
  have hlog_v : Real.log (v : ℝ) ≤ (2 * (k : ℝ) ^ 2 + 8 * (k : ℝ)) * Real.log (n : ℝ) := by
    calc Real.log (v : ℝ)
        ≤ Real.log ((n : ℝ) ^ (2 * k ^ 2 + 8 * k)) := Real.log_le_log hvR_pos hv_pow_le
      _ = ((2 * k ^ 2 + 8 * k : ℕ) : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) _
      _ = (2 * (k : ℝ) ^ 2 + 8 * (k : ℝ)) * Real.log (n : ℝ) := by push_cast; rfl
  have h2_le_2v : Real.log 2 ≤ (v : ℝ) * Real.log 2 := by
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv_pos
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hexp_lt : Real.log 2 + (v : ℝ) * Real.log (v : ℝ) < c₀ * (n : ℝ) ^ 2 * (v : ℝ) := by
    have hmul : (v : ℝ) * (Real.log (v : ℝ) + Real.log 2) < (v : ℝ) * (c₀ * (n : ℝ) ^ 2) := by
      refine mul_lt_mul_of_pos_left ?_ hvR_pos
      linarith
    linarith
  have hpow_eq : (2 : ℝ) * (v : ℝ) ^ v = Real.exp (Real.log 2 + (v : ℝ) * Real.log (v : ℝ)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm (v : ℝ),
      ← Real.rpow_def_of_pos hvR_pos, Real.rpow_natCast]
  have h2vv_lt : (2 : ℝ) * (v : ℝ) ^ v < Real.exp (c₀ * (n : ℝ) ^ 2 * (v : ℝ)) := by
    rw [hpow_eq]
    exact Real.exp_lt_exp.mpr hexp_lt
  have hfac2_lt : 2 * (v.factorial : ℝ) < Real.exp (c₀ * (n : ℝ) ^ 2 * (v : ℝ)) :=
    lt_of_le_of_lt (by linarith) h2vv_lt
  have hexp_pos : 0 < Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) := Real.exp_pos _
  calc 2 * (v.factorial : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ))
      < Real.exp (c₀ * (n : ℝ) ^ 2 * (v : ℝ)) * Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) :=
        mul_lt_mul_of_pos_right hfac2_lt hexp_pos
    _ = 1 := by
        rw [← Real.exp_add]
        have hzero : c₀ * (n : ℝ) ^ 2 * (v : ℝ) + -c₀ * (n : ℝ) ^ 2 * (v : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero]

private lemma projPlaneOrderCard_le_pow {k n p : ℕ} (hk : 3 ≤ k) (hn : 8 ≤ n)
    (hp_le : p ≤ 2 * auxN k n) :
    projPlaneOrderCard p ≤ n ^ (2 * k ^ 2 + 8 * k) := by
  have hN_le : auxN k n ≤ 3 * n ^ (k ^ 2 + 4 * k - 1) := by
    rw [auxN_def, auxM_def]
    have hchoose : (n - 1).choose (k - 1) + 1 ≤ 2 * n ^ (k - 1) := by
      have h1 : (n - 1).choose (k - 1) ≤ n ^ (k - 1) := by
        calc (n - 1).choose (k - 1) ≤ (n - 1) ^ (k - 1) := by
              have := Nat.descFactorial_le_pow (n - 1) (k - 1)
              rw [Nat.descFactorial_eq_factorial_mul_choose] at this
              exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)) this
          _ ≤ n ^ (k - 1) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      have h2 : 1 ≤ n ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hexp1 : (n ^ (k + 3)) ^ (k - 1) * n ^ (k - 1) = n ^ (k ^ 2 + 3 * k - 4) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have hk1 : (k + 3) * (k - 1) + (k - 1) = (k + 4) * (k - 1) := by ring
      rw [hk1]
      zify [show 1 ≤ k by omega, show 4 ≤ k ^ 2 + 3 * k by nlinarith]
      ring
    have hle_exp : k ^ 2 + 3 * k - 4 ≤ k ^ 2 + 4 * k - 1 := by omega
    have hle_mn : k + 4 ≤ k ^ 2 + 4 * k - 1 := by
      have : 9 ≤ k ^ 2 := by nlinarith
      omega
    have hmn : n ^ (k + 3) * n ≤ n ^ (k ^ 2 + 4 * k - 1) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hle_mn
    have hmain : (n ^ (k + 3)) ^ (k - 1) * ((n - 1).choose (k - 1) + 1) ≤
        2 * n ^ (k ^ 2 + 4 * k - 1) := by
      calc (n ^ (k + 3)) ^ (k - 1) * ((n - 1).choose (k - 1) + 1)
          ≤ (n ^ (k + 3)) ^ (k - 1) * (2 * n ^ (k - 1)) := Nat.mul_le_mul_left _ hchoose
        _ = 2 * ((n ^ (k + 3)) ^ (k - 1) * n ^ (k - 1)) := by ring
        _ = 2 * n ^ (k ^ 2 + 3 * k - 4) := by rw [hexp1]
        _ ≤ 2 * n ^ (k ^ 2 + 4 * k - 1) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hle_exp)
    omega
  let E := k ^ 2 + 4 * k - 1
  have hp_pow : p ≤ 6 * n ^ E := by
    have h2N : 2 * auxN k n ≤ 6 * n ^ E := by dsimp [E]; omega
    exact hp_le.trans h2N
  have hv_le : projPlaneOrderCard p ≤ 43 * (n ^ E) ^ 2 := by
    have h1 : 1 ≤ n ^ E := Nat.one_le_pow _ _ (by omega)
    have hp2 : p ^ 2 ≤ 36 * (n ^ E) ^ 2 := by
      calc p ^ 2 ≤ (6 * n ^ E) ^ 2 := Nat.pow_le_pow_left hp_pow 2
        _ = 36 * (n ^ E) ^ 2 := by ring
    have hp1 : p ≤ 6 * (n ^ E) ^ 2 := by nlinarith
    have hconst : 1 ≤ (n ^ E) ^ 2 := by nlinarith
    dsimp [projPlaneOrderCard]
    omega
  have h43_le : 43 ≤ n ^ 2 := by nlinarith
  calc projPlaneOrderCard p
      ≤ 43 * (n ^ E) ^ 2 := hv_le
    _ ≤ n ^ 2 * n ^ (2 * E) := by
        rw [← pow_mul, mul_comm E 2]
        exact Nat.mul_le_mul_right _ h43_le
    _ = n ^ (2 * E + 2) := by rw [← pow_add, add_comm]
    _ = n ^ (2 * k ^ 2 + 8 * k) := by
        congr 1
        have hE_val : E + 1 = k ^ 2 + 4 * k := by
          dsimp [E]
          have : 1 ≤ k ^ 2 + 4 * k := by nlinarith
          omega
        omega

/-- Probabilistic existence of a superposition parameter $\omega$ on `ZMod (p ^ 2 + p + 1)` whose
union hypergraph simultaneously ordering-arrows both `GFamily.{0} k n I` and
`revGFamily.{0} k n I`. -/
theorem exists_superposedHypergraph_ordArrows {k : ℕ} (hk : 3 ≤ k) :
    ∃ (n₁ : ℕ), 1 ≤ n₁ ∧ ∀ ⦃n : ℕ⦄, n₁ ≤ n → ∀ (hn1 : 1 ≤ n),
      ∀ ⦃I : Finset ℕ⦄ (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I),
        ∃ (p : ℕ) (hp : p.Prime) (hp_ge : auxN k n ≤ p + 1)
          (ω : ∀ L : ↥(projPlaneHypergraph hp).edges, ↥L.1 ≃ Fin (p + 1)),
          projPlaneOrderCard p ≤ n ^ (2 * k ^ 2 + 8 * k) ∧
          IsPartialSteinerSystem (k - 1)
            (superposedHypergraph (by omega) hn1 hI h1 hp hp_ge ω) ∧
          OrdArrows (superposedHypergraph (by omega) hn1 hI h1 hp hp_ge ω)
            (GFamily.{0} k n I) ∧
          OrdArrows (superposedHypergraph (by omega) hn1 hI h1 hp hp_ge ω)
            (revGFamily.{0} k n I) := by
  obtain ⟨c₁, n₀₁, hc₁, hrem₁⟩ := rem_random_inj hk
  obtain ⟨c₂, n₀₂, hc₂, hrem₂⟩ := rem_random_rev_inj hk
  let c₀ : ℝ := min c₁ c₂
  have hc₀ : 0 < c₀ := lt_min hc₁ hc₂
  let C : ℕ := 2 * k ^ 2 + 8 * k
  obtain ⟨n_thresh, hn_thresh⟩ : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (C : ℝ) * Real.log (n : ℝ) + Real.log 2 < c₀ * (n : ℝ) ^ 2 := by
    let B : ℕ := Nat.ceil ((2 * (C : ℝ) + 4) / c₀) + 4
    refine ⟨B, fun n hn ↦ ?_⟩
    have hn_ge4 : 4 ≤ n := le_trans (by omega) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
      have hsq : Real.log ((n : ℝ) / 2) ≤ (n : ℝ) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdiv : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log (2 : ℝ) :=
        Real.log_div hn_pos.ne' (by norm_num)
      linarith
    have hlog2_lt : Real.log 2 < (n : ℝ) := by
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
      linarith
    have hB_gt : (2 * (C : ℝ) + 4) / c₀ < (n : ℝ) := by
      have hceil := Nat.le_ceil ((2 * (C : ℝ) + 4) / c₀)
      have hnB : (B : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [B] at hnB
      push_cast at hnB
      linarith
    have hc₀_n : 2 * (C : ℝ) + 4 < c₀ * (n : ℝ) := by
      have := (div_lt_iff₀ hc₀).mp hB_gt
      linarith
    have hmul : (2 * (C : ℝ) + 4) * (n : ℝ) < c₀ * (n : ℝ) ^ 2 := by nlinarith
    have hlhs : (C : ℝ) * Real.log (n : ℝ) + Real.log 2 ≤ ((C : ℝ) / 2 + 1) * (n : ℝ) := by
      have h1 : (C : ℝ) * Real.log (n : ℝ) ≤ (C : ℝ) * ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith
    have hC_nn : (0 : ℝ) ≤ C := by positivity
    nlinarith
  let n₁ : ℕ := max (max n₀₁ n₀₂) (max n_thresh 8)
  have hn₁_ge1 : 1 ≤ n₁ :=
    le_trans (by decide : 1 ≤ 8) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨n₁, hn₁_ge1, fun n hn hn1 I hI h1 ↦ ?_⟩
  classical
  have hn_ge8 : 8 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn₁_le : n₀₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂_le : n₀₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_th : n_thresh ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hN_ge2 : 2 ≤ auxN k n := by
    rw [auxN_def]
    have hm_pos : 1 ≤ auxM k n := auxM_pos (by omega)
    have hmn : 8 ≤ auxM k n * n := by nlinarith
    omega
  obtain ⟨p, hp, hp_lo, hp_hi⟩ := exists_prime_ge_and_le_two_mul hN_ge2
  have hp_ge : auxN k n ≤ p + 1 := by omega
  have hv_le : projPlaneOrderCard p ≤ n ^ C := projPlaneOrderCard_le_pow hk hn_ge8 hp_hi
  let Ω := ∀ L : ↥(projPlaneHypergraph hp).edges, ↥L.1 ≃ Fin (p + 1)
  have hΩ_nonempty : Nonempty Ω :=
    ⟨fun L ↦ Fintype.equivFinOfCardEq
      ((Fintype.card_coe L.1).trans ((projPlaneHypergraph hp).edge_card L.1 L.2))⟩
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let Hω : Ω → UniformHypergraph k (ZMod (projPlaneOrderCard p)) := fun ω ↦
    superposedHypergraph (by omega) hn1 hI h1 hp hp_ge ω
  let badFwd : LinearOrder (ZMod (projPlaneOrderCard p)) → Finset Ω := fun ord ↦
    Finset.univ.filter fun ω : Ω ↦
      ¬ ∃ F ∈ GFamily.{0} k n I,
        OrdEmbeds F (@OrderedHypergraph.mk k (ZMod (projPlaneOrderCard p)) _ ord (Hω ω))
  let badRev : LinearOrder (ZMod (projPlaneOrderCard p)) → Finset Ω := fun ord ↦
    Finset.univ.filter fun ω : Ω ↦
      ¬ ∃ F ∈ revGFamily.{0} k n I,
        OrdEmbeds F (@OrderedHypergraph.mk k (ZMod (projPlaneOrderCard p)) _ ord (Hω ω))
  let v := projPlaneOrderCard p
  have hcard_lines : Fintype.card ↥(projPlaneHypergraph hp).edges = v :=
    (Fintype.card_coe _).trans (card_edges_projPlaneHypergraph hp)
  have hprod_Ω : (∏ L : ↥(projPlaneHypergraph hp).edges,
      (Fintype.card (↥L.1 ≃ Fin (p + 1)) : ℝ)) = (Fintype.card Ω : ℝ) := by
    rw [← Nat.cast_prod, Fintype.card_pi]
  have hbadFwd_le : ∀ ord : LinearOrder (ZMod v),
      (#(badFwd ord) : ℝ) ≤ Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) * (Fintype.card Ω : ℝ) := by
    intro ord
    let BL : ∀ L : ↥(projPlaneHypergraph hp).edges, Finset (↥L.1 ≃ Fin (p + 1)) := fun L ↦
      Finset.univ.filter fun ψL ↦
        ¬ IsGoodInjection (by omega) hI
          (lineInducedInj hn1 hI h1 hp_ge
            ((projPlaneHypergraph hp).edge_card L.1 L.2) ord ψL)
    have hsub : badFwd ord ⊆ Fintype.piFinset BL := by
      intro ω hω
      have hnot := (Finset.mem_filter.mp hω).2
      refine Fintype.mem_piFinset.mpr fun L ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hgood
      rcases isGoodInjection_iff.mp hgood with ⟨G, hG, hemb⟩
      have hembL := lineCopy_embeds_of_isGoodInjection
        ((projPlaneHypergraph hp).edge_card L.1 L.2) hemb
      rcases ordEmbeds_iff.mp hembL with ⟨fG, hfG⟩
      refine hnot ⟨G, hG, ordEmbeds_iff.mpr ⟨fG, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_univ L, isOrdEmbed_iff.mp hfG he⟩
    have hBL_le : ∀ L : ↥(projPlaneHypergraph hp).edges,
        (#(BL L) : ℝ) ≤
          Real.exp (-c₀ * (n : ℝ) ^ 2) * (Fintype.card (↥L.1 ≃ Fin (p + 1)) : ℝ) := by
      intro L
      refine bad_line_card_le (hk1 := by omega) hn1 hI h1 hp_ge
        ((projPlaneHypergraph hp).edge_card L.1 L.2) ord
        (IsGoodInjection (by omega) hI) ?_
      refine (hrem₁ hn₁_le hp_ge hI h1 (by omega)).trans (Real.exp_le_exp.mpr ?_)
      have hc₀_le : c₀ ≤ c₁ := min_le_left c₁ c₂
      nlinarith
    calc (#(badFwd ord) : ℝ)
        ≤ (#(Fintype.piFinset BL) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ∏ L : ↥(projPlaneHypergraph hp).edges, (#(BL L) : ℝ) := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ L : ↥(projPlaneHypergraph hp).edges,
          (Real.exp (-c₀ * (n : ℝ) ^ 2) * (Fintype.card (↥L.1 ≃ Fin (p + 1)) : ℝ)) :=
          Finset.prod_le_prod₀
            (fun L _ ↦ Nat.cast_nonneg #(BL L)) (fun L _ ↦ hBL_le L)
      _ = Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) * (Fintype.card Ω : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_lines,
            ← Real.exp_nat_mul, hprod_Ω]
          congr 2; ring
  have hbadRev_le : ∀ ord : LinearOrder (ZMod v),
      (#(badRev ord) : ℝ) ≤ Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) * (Fintype.card Ω : ℝ) := by
    intro ord
    let BL : ∀ L : ↥(projPlaneHypergraph hp).edges, Finset (↥L.1 ≃ Fin (p + 1)) := fun L ↦
      Finset.univ.filter fun ψL ↦
        ¬ IsRevGoodInjection (by omega) hI
          (lineInducedInj hn1 hI h1 hp_ge
            ((projPlaneHypergraph hp).edge_card L.1 L.2) ord ψL)
    have hsub : badRev ord ⊆ Fintype.piFinset BL := by
      intro ω hω
      have hnot := (Finset.mem_filter.mp hω).2
      refine Fintype.mem_piFinset.mpr fun L ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hgood
      rcases isRevGoodInjection_iff.mp hgood with ⟨G, hG, hemb⟩
      have hembL := lineCopy_embeds_of_isGoodInjection
        ((projPlaneHypergraph hp).edge_card L.1 L.2) hemb
      rcases ordEmbeds_iff.mp hembL with ⟨fG, hfG⟩
      refine hnot ⟨G, hG, ordEmbeds_iff.mpr ⟨fG, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_univ L, isOrdEmbed_iff.mp hfG he⟩
    have hBL_le : ∀ L : ↥(projPlaneHypergraph hp).edges,
        (#(BL L) : ℝ) ≤
          Real.exp (-c₀ * (n : ℝ) ^ 2) * (Fintype.card (↥L.1 ≃ Fin (p + 1)) : ℝ) := by
      intro L
      refine bad_line_card_le (hk1 := by omega) hn1 hI h1 hp_ge
        ((projPlaneHypergraph hp).edge_card L.1 L.2) ord
        (IsRevGoodInjection (by omega) hI) ?_
      refine (hrem₂ hn₂_le hp_ge hI h1 (by omega)).trans (Real.exp_le_exp.mpr ?_)
      have hc₀_le : c₀ ≤ c₂ := min_le_right c₁ c₂
      nlinarith
    calc (#(badRev ord) : ℝ)
        ≤ (#(Fintype.piFinset BL) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ∏ L : ↥(projPlaneHypergraph hp).edges, (#(BL L) : ℝ) := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ L : ↥(projPlaneHypergraph hp).edges,
          (Real.exp (-c₀ * (n : ℝ) ^ 2) * (Fintype.card (↥L.1 ≃ Fin (p + 1)) : ℝ)) :=
          Finset.prod_le_prod₀
            (fun L _ ↦ Nat.cast_nonneg #(BL L)) (fun L _ ↦ hBL_le L)
      _ = Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) * (Fintype.card Ω : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_lines,
            ← Real.exp_nat_mul, hprod_Ω]
          congr 2; ring
  obtain ⟨allOrds, hallOrds, hcard_ords⟩ := card_linearOrder_le_factorial (ZMod v)
  rw [ZMod.card v] at hcard_ords
  let totalBad : Finset Ω := allOrds.biUnion badFwd ∪ allOrds.biUnion badRev
  have htotBad_lt : (#totalBad : ℝ) < (Fintype.card Ω : ℝ) := by
    have hnat : #totalBad ≤ ∑ ord ∈ allOrds, #(badFwd ord) + ∑ ord ∈ allOrds, #(badRev ord) :=
      Finset.card_union_le _ _ |>.trans (Nat.add_le_add Finset.card_biUnion_le
        Finset.card_biUnion_le)
    have hR : (#totalBad : ℝ) ≤
        (∑ ord ∈ allOrds, (#(badFwd ord) : ℝ)) + (∑ ord ∈ allOrds, (#(badRev ord) : ℝ)) := by
      exact_mod_cast hnat
    have hv_pos : 1 ≤ v := by dsimp [v, projPlaneOrderCard]; omega
    have hth := hn_thresh n hn_th
    have hth' : (2 * (k : ℝ) ^ 2 + 8 * (k : ℝ)) * Real.log (n : ℝ) + Real.log 2 <
        c₀ * (n : ℝ) ^ 2 := by
      dsimp [C] at hth
      push_cast at hth
      exact hth
    have h2fac : 2 * (v.factorial : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) < 1 :=
      two_mul_factorial_mul_exp_lt_one hc₀ hv_pos hv_le hth' hn1
    have hor_le : (#allOrds : ℝ) ≤ (v.factorial : ℝ) := by exact_mod_cast hcard_ords
    calc (#totalBad : ℝ)
        ≤ (∑ _ord ∈ allOrds, Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) * (Fintype.card Ω : ℝ)) +
            (∑ _ord ∈ allOrds, Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ)) * (Fintype.card Ω : ℝ)) :=
          hR.trans (add_le_add (Finset.sum_le_sum fun ord _ ↦ hbadFwd_le ord)
            (Finset.sum_le_sum fun ord _ ↦ hbadRev_le ord))
      _ = (2 * (#allOrds : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ))) *
            (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (2 * (v.factorial : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ 2 * (v : ℝ))) *
            (Fintype.card Ω : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hΩ_pos.le
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right h2fac hΩ_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hlt_nat : #totalBad < #(Finset.univ : Finset Ω) := by
    rw [Finset.card_univ]
    exact_mod_cast htotBad_lt
  obtain ⟨ω, _, hω_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  refine ⟨p, hp, hp_ge, ω, hv_le,
    isPartialSteinerSystem_superposedHypergraph hk hn1 hI h1 hp hp_ge ω, ?_, ?_⟩
  · rw [ordArrows_iff]
    intro ord
    by_contra hnot
    apply hω_good
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨ord, hallOrds ord, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩)
  · rw [ordArrows_iff]
    intro ord
    by_contra hnot
    apply hω_good
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨ord, hallOrds ord, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩)

/-! ### Theorem 3.2 (`thm_winkler`) and universe-polymorphic lift -/

private noncomputable def liftOrderedHypergraph {k : ℕ} (G : OrderedHypergraph.{0} k) :
    OrderedHypergraph.{u} k :=
  @OrderedHypergraph.mk k (ULift.{u} G.V) inferInstance
    (LinearOrder.lift' ULift.down ULift.down_injective)
    (G.toUniformHypergraph.mapEquiv Equiv.ulift.symm)

private lemma liftOrderedHypergraph_mem_GFamily {k n : ℕ} {I : Finset ℕ}
    {G : OrderedHypergraph.{0} k} (hG : G ∈ GFamily.{0} k n I) :
    liftOrderedHypergraph.{u} G ∈ GFamily.{u} k n I := by
  classical
  rcases mem_GFamily_iff.mp hG with ⟨x, xAux, hmono, hinj, hxI1, hxAux, huniv, hedges⟩
  let G_lift := liftOrderedHypergraph.{u} G
  let xL : ℕ → G_lift.V := fun i ↦ ULift.up (x i)
  let xAuxL : Finset ℕ → G_lift.V := fun J ↦ ULift.up (xAux J)
  rw [mem_GFamily_iff]
  refine ⟨xL, xAuxL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi1 hij hjn
    exact hmono hi1 hij hjn
  · intro J₁ hJ₁ J₂ hJ₂ hEq
    exact hinj hJ₁ hJ₂ (congrArg ULift.down hEq)
  · exact hxI1
  · intro J hJ
    exact hxAux hJ
  · ext v
    rw [Finset.mem_union]
    simp only [Finset.mem_univ, true_iff]
    have hv : ULift.down v ∈ (Finset.Icc 1 n).image x ∪ (omegaSet k n I).image xAux := by
      rw [← huniv]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨i, hi, hxi⟩
      exact Or.inl (Finset.mem_image.mpr ⟨i, hi, congrArg ULift.up hxi⟩)
    · rcases Finset.mem_image.mp hv2 with ⟨J, hJ, hxJ⟩
      exact Or.inr (Finset.mem_image.mpr ⟨J, hJ, congrArg ULift.up hxJ⟩)
  · ext e
    rw [Finset.mem_image]
    let embDown : ULift.{u} G.V ↪ G.V := Equiv.ulift.symm.symm.toEmbedding
    let mapDown : Finset (ULift.{u} G.V) → Finset G.V := fun s ↦ s.map embDown
    have hmemL : e ∈ G_lift.edges ↔ mapDown e ∈ G.edges :=
      UniformHypergraph.mem_mapEquiv_edges_iff
    rw [hmemL, hedges, Finset.mem_image]
    constructor
    · rintro ⟨J, hJ, hEq⟩
      refine ⟨J, hJ, ?_⟩
      ext u
      have hmem : ULift.down u ∈ insert (xAux J) (J.image x) ↔
          ULift.down u ∈ mapDown e := by rw [hEq]
      have hmap : ULift.down u ∈ mapDown e ↔ (u : ULift.{u} G.V) ∈ (e : Finset (ULift.{u} G.V)) :=
        ⟨fun hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨w, hw, hwEq⟩
          have hwu : w = u := ULift.ext hwEq
          exact hwu ▸ hw,
         fun hu ↦ Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
      rw [Finset.mem_insert, Finset.mem_image, hmap] at hmem
      rw [Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact hmem.mp (Or.inl rfl)
        · exact hmem.mp (Or.inr ⟨j, hj, rfl⟩)
      · intro hu
        rcases hmem.mpr hu with h1 | ⟨j, hj, h2⟩
        · exact Or.inl (ULift.ext h1)
        · exact Or.inr ⟨j, hj, ULift.ext h2⟩
    · rintro ⟨J, hJ, rfl⟩
      refine ⟨J, hJ, ?_⟩
      let sU : Finset (ULift.{u} G.V) := insert (xAuxL J) (J.image xL)
      change insert (xAux J) (J.image x) = sU.map embDown
      ext w
      rw [Finset.mem_insert, Finset.mem_image, Finset.mem_map]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨xAuxL J, Finset.mem_insert_self _ _, rfl⟩
        · exact ⟨xL j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj), rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rcases Finset.mem_insert.mp hu with rfl | huImg
        · exact Or.inl rfl
        · rcases Finset.mem_image.mp huImg with ⟨j, hj, rfl⟩
          exact Or.inr ⟨j, hj, rfl⟩

private lemma ordEmbeds_liftOrderedHypergraph {k : ℕ} {G : OrderedHypergraph.{0} k}
    {H : OrderedHypergraph.{0} k} (h : OrdEmbeds G H) :
    OrdEmbeds (liftOrderedHypergraph.{u} G) H := by
  rcases ordEmbeds_iff.mp h with ⟨f, hf⟩
  let downEmb : (liftOrderedHypergraph.{u} G).V ↪o G.V :=
    { toEmbedding := Equiv.ulift.toEmbedding
      map_rel_iff' := Iff.rfl }
  refine ordEmbeds_iff.mpr ⟨downEmb.trans f, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
  let eU : Finset (ULift.{u} G.V) := e
  have he' : eU.map Equiv.ulift.symm.symm.toEmbedding ∈ G.edges :=
    UniformHypergraph.mem_mapEquiv_edges_iff.mp he
  have h1 : e.map (downEmb.trans f).toEmbedding =
      (eU.map Equiv.ulift.symm.symm.toEmbedding).map f.toEmbedding := by
    ext x
    rw [Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.down, Finset.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [h1]
  exact isOrdEmbed_iff.mp hf he'

private lemma liftOrderedHypergraph_rev_mem_revGFamily {k n : ℕ} {I : Finset ℕ}
    {G : OrderedHypergraph.{0} k} (hG : G ∈ revGFamily.{0} k n I) :
    (liftOrderedHypergraph.{u} G.rev).rev ∈ revGFamily.{u} k n I :=
  rev_mem_revGFamily_of_mem_GFamily (liftOrderedHypergraph_mem_GFamily (mem_revGFamily_iff.mp hG))

/-- For every $k \ge 3$, there exist constants $n_1 \in \mathbb{N}$ and $C \in \mathbb{N}$ with
$C > 0$ such that for all $n \ge n_1$ and every $I \in [n]^{(k-1)}$ with $1 \in I$, there exists a
partial Steiner $(k, k-1)$-system $H$ on `Fin (n ^ C)` vertices satisfying
$H \to_{\mathrm{ord}} \mathcal{G}_I^{(k)}(n)$ and
$H \to_{\mathrm{ord}} \mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$. -/
theorem thm_winkler {k : ℕ} (hk : 3 ≤ k) :
    ∃ (n₁ C : ℕ), 0 < C ∧
      ∀ ⦃n : ℕ⦄, n₁ ≤ n →
        ∀ ⦃I : Finset ℕ⦄, I ∈ (Finset.Icc 1 n).powersetCard (k - 1) → 1 ∈ I →
          ∃ H : UniformHypergraph k (Fin (n ^ C)),
            IsPartialSteinerSystem (k - 1) H ∧
            OrdArrows H (GFamily.{0} k n I) ∧
            OrdArrows H (revGFamily.{0} k n I) := by
  obtain ⟨n₁, hn₁_ge1, hsup⟩ := exists_superposedHypergraph_ordArrows hk
  let C : ℕ := 2 * k ^ 2 + 8 * k
  refine ⟨n₁, C, by positivity, fun n hn I hI h1 ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hn₁_ge1 hn
  obtain ⟨p, hp, hp_ge, ω, hv_le, hSteiner, hFwd, hRev⟩ := hsup hn hn1 hI h1
  let embFin : ZMod (projPlaneOrderCard p) ↪ Fin (n ^ C) :=
    (Fintype.equivFinOfCardEq (ZMod.card (projPlaneOrderCard p))).toEmbedding.trans
      (Fin.castLEOrderEmb hv_le).toEmbedding
  let H : UniformHypergraph k (Fin (n ^ C)) :=
    (superposedHypergraph (by omega) hn1 hI h1 hp hp_ge ω).mapEmb embFin
  have hmem : ∀ ⦃e : Finset (ZMod (projPlaneOrderCard p))⦄,
      e ∈ (superposedHypergraph (by omega) hn1 hI h1 hp hp_ge ω).edges →
        e.map embFin ∈ H.edges :=
    fun e he ↦ UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨e, he, rfl⟩
  exact ⟨H, hSteiner.mapEmb embFin, OrdArrows.of_isEmbed embFin hmem hFwd,
    OrdArrows.of_isEmbed embFin hmem hRev⟩

/-- Universe-polymorphic form of `thm_winkler` for `GFamily.{u}` and `revGFamily.{u}`. -/
theorem thm_winkler_univ {k : ℕ} (hk : 3 ≤ k) :
    ∃ (n₁ C : ℕ), 0 < C ∧
      ∀ ⦃n : ℕ⦄, n₁ ≤ n →
        ∀ ⦃I : Finset ℕ⦄, I ∈ (Finset.Icc 1 n).powersetCard (k - 1) → 1 ∈ I →
          ∃ H : UniformHypergraph k (Fin (n ^ C)),
            IsPartialSteinerSystem (k - 1) H ∧
            OrdArrows H (GFamily.{u} k n I) ∧
            OrdArrows H (revGFamily.{u} k n I) := by
  obtain ⟨n₁, C, hC, hw⟩ := thm_winkler hk
  refine ⟨n₁, C, hC, fun n hn I hI h1 ↦ ?_⟩
  obtain ⟨H, hSteiner, hFwd, hRev⟩ := hw hn hI h1
  refine ⟨H, hSteiner, ordArrows_iff.mpr fun ord ↦ ?_, ordArrows_iff.mpr fun ord ↦ ?_⟩
  · obtain ⟨G, hG, hemb⟩ := ordArrows_iff.mp hFwd ord
    exact ⟨liftOrderedHypergraph.{u} G, liftOrderedHypergraph_mem_GFamily hG,
      ordEmbeds_liftOrderedHypergraph hemb⟩
  · obtain ⟨G, hG, hemb⟩ := ordArrows_iff.mp hRev ord
    let Hord := @OrderedHypergraph.mk k (Fin (n ^ C)) _ ord H
    have hembRev : OrdEmbeds (liftOrderedHypergraph.{u} G.rev).rev Hord.rev.rev :=
      (ordEmbeds_liftOrderedHypergraph hemb.rev).rev
    let unrevH : @OrderEmbedding Hord.rev.rev.V Hord.V Hord.rev.rev.linearOrderV.toLE
        Hord.linearOrderV.toLE :=
      { toEmbedding := (Hord.rev.revEquiv.trans Hord.revEquiv).toEmbedding
        map_rel_iff' := Iff.rfl }
    have hH_emb : OrdEmbeds Hord.rev.rev Hord := by
      refine ordEmbeds_iff.mpr ⟨unrevH, isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
      rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_rev_edges_iff,
        Finset.map_map] at he
      exact he
    exact ⟨(liftOrderedHypergraph.{u} G.rev).rev, liftOrderedHypergraph_rev_mem_revGFamily hG,
      hembRev.trans hH_emb⟩

end RandomOrderings

end Papers.arxiv_2603_06799
