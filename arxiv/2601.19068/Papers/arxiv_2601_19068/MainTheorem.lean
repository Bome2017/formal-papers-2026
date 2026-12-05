module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.ComponentReduction
public import Papers.arxiv_2601_19068.DisjointP2
public import Papers.arxiv_2601_19068.ExtremalUniqueness

/-!
# Linear Turán Number of `P_5` and Extremal Uniqueness (Theorem 1.2)

Formalization of Theorem 1.2 (`\label{main}`, `main.tex:229–231`), the `ex_L(n, P_5)`
characterization (`main.tex:71–73`), and the `k = 5` instance of the Győri–Salia conjecture
(`\label{conj1.1}`, `main.tex:218–221`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.eleven_mul_card_edges_le_fifteen_mul_card`,
  `Papers.arxiv_2601_19068.card_edges_le_fifteen_div_eleven_mul_card`:
  every `P_5`-free linear `3`-uniform hypergraph `H` on `n` vertices satisfies
  `11 * #H.edges ≤ 15 * n` (`#H.edges ≤ (15 / 11) * n`).
- `Papers.arxiv_2601_19068.eleven_mul_card_edges_eq_fifteen_mul_card_iff_isIso_components`,
  `Papers.arxiv_2601_19068.eleven_mul_card_edges_eq_fifteen_mul_card_iff`,
  `Papers.arxiv_2601_19068.card_edges_eq_fifteen_div_eleven_mul_card_iff`,
  `Papers.arxiv_2601_19068.turan_loosePath_five_bound_and_extremal_iff`:
  Theorem 1.2 — exact bound and characterization of equality by vertex-disjoint
  unions `disjointCopies m extremalG0`.
- `Papers.arxiv_2601_19068.eleven_mul_linearExtremalNumber_loosePath_five_le`,
  `Papers.arxiv_2601_19068.linearExtremalNumber_loosePath_five_le_real`,
  `Papers.arxiv_2601_19068.linearExtremalNumber_loosePath_five_mul_eleven`,
  `Papers.arxiv_2601_19068.eleven_mul_linearExtremalNumber_loosePath_five_eq_iff`,
  `Papers.arxiv_2601_19068.linearExtremalNumber_loosePath_five_eq_iff_real`:
  `ex_L(n, P_5) ≤ (15 / 11) * n` with equality if and only if `11 ∣ n` (`main.tex:72–73`).
- `Papers.arxiv_2601_19068.linearExtremalNumber_loosePath_five_conj_bound`:
  unconditional `k = 5` bound toward `TauCeti.UniformHypergraph.LinearPathTuranConjecture`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 71–73 (Abstract): `eleven_mul_linearExtremalNumber_loosePath_five_le`,
    `linearExtremalNumber_loosePath_five_le_real`,
    `linearExtremalNumber_loosePath_five_mul_eleven`,
    `eleven_mul_linearExtremalNumber_loosePath_five_eq_iff`,
    `linearExtremalNumber_loosePath_five_eq_iff_real`.
  - Lines 218–221: `linearExtremalNumber_loosePath_five_conj_bound`.
  - Lines 229–231: `eleven_mul_card_edges_le_fifteen_mul_card`,
    `card_edges_le_fifteen_div_eleven_mul_card`,
    `eleven_mul_card_edges_eq_fifteen_mul_card_iff_isIso_components`,
    `eleven_mul_card_edges_eq_fifteen_mul_card_iff`,
    `card_edges_eq_fifteen_div_eleven_mul_card_iff`,
    `turan_loosePath_five_bound_and_extremal_iff`.

## Formalization Notes

None for Theorem 1.2 or the abstract corollaries. See `README.md#formalization-notes` for
statement discrepancies in auxiliary sections.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Main Upper Bound and Extremal Union Characterization (Theorem 1.2) -/

section MainTheoremProof

private lemma not_embeds_restrict_of_not_embeds {V U : Type*} [DecidableEq V]
    {F : UniformHypergraph 3 U} {H : UniformHypergraph 3 V}
    (hfree : ¬ F.Embeds H) (S : Finset V) : ¬ F.Embeds (H.restrict S) := by
  intro hF
  rcases embeds_iff.mp hF with ⟨_, hf⟩
  rcases embeds_iff.mp (H.restrict_embeds S) with ⟨_, hg⟩
  exact hfree (hg.comp hf).embeds

/-- Every `P_5`-free linear `3`-uniform hypergraph `H` on a finite vertex type `V` satisfies
`11 * #H.edges ≤ 15 * |V|`. -/
theorem eleven_mul_card_edges_le_fifteen_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H) :
    11 * #H.edges ≤ 15 * Fintype.card V := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hCand, hstrict⟩ :=
    exists_minimal_strict_dense_isExtremalCandidate hlin hnp5 hlt
  have hiso : (H.restrict T).IsIso extremalG0 :=
    hCand.isIso_extremalG0 hCand.not_embeds_two_disjoint_p2
  rcases isIso_iff.mp hiso with ⟨φ⟩
  have hedges : #(H.restrict T).edges = 15 :=
    φ.card_edges_eq.trans card_edges_extremalG0
  have hverts : #T = 11 := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_eq.mpr ⟨φ.toEquiv⟩).trans (Fintype.card_fin 11)
  omega

/-- Real-valued linear Turán bound: every `P_5`-free linear `3`-uniform hypergraph `H` on `V`
has at most `(15 / 11) * |V|` hyperedges. -/
theorem card_edges_le_fifteen_div_eleven_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H) :
    (#H.edges : ℝ) ≤ (15 : ℝ) / 11 * (Fintype.card V : ℝ) := by
  have h : (11 : ℝ) * (#H.edges : ℝ) ≤ (15 : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast eleven_mul_card_edges_le_fifteen_mul_card hlin hnp5
  linarith

/-- A `P_5`-free linear `3`-uniform hypergraph `H` satisfies `11 * #H.edges = 15 * |V|` if and
only if `H` is isomorphic to `disjointCopies (#H.components) extremalG0`. -/
theorem eleven_mul_card_edges_eq_fifteen_mul_card_iff_isIso_components
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H) :
    11 * #H.edges = 15 * Fintype.card V ↔ H.IsIso (disjointCopies (#H.components) extremalG0) := by
  constructor
  · intro heq
    have hall : ∀ S : Finset V, 11 * #(H.induce S).edges ≤ 15 * #S := fun S ↦ by
      have hbound := eleven_mul_card_edges_le_fifteen_mul_card (hlin.restrict S)
        (not_embeds_restrict_of_not_embeds hnp5 S)
      rwa [card_edges_restrict, Fintype.card_coe] at hbound
    have hcomp_le : ∀ C ∈ H.components, 11 * #(H.restrict C).edges ≤ 15 * #C := fun C _ ↦ by
      rw [H.card_edges_restrict C]
      exact hall C
    have hsum_eq : ∑ C ∈ H.components, 11 * #(H.restrict C).edges =
        ∑ C ∈ H.components, 15 * #C := by
      rw [← mul_sum, card_edges_sum_components, heq, ← mul_sum, card_sum_components]
    have hcomp_eq : ∀ C ∈ H.components, 11 * #(H.restrict C).edges = 15 * #C :=
      (Finset.sum_eq_sum_iff_of_le hcomp_le).mp hsum_eq
    refine isIso_disjointCopies_of_forall_component_isIso fun C hC ↦ ?_
    have hCand := isExtremalCandidate_restrict_component_of_eq hlin hnp5 hall hC
      (by have := hcomp_eq C hC; omega)
    exact hCand.isIso_extremalG0 hCand.not_embeds_two_disjoint_p2
  · intro hiso
    rcases isIso_iff.mp hiso with ⟨φ⟩
    have hedges : #H.edges = 15 * #H.components :=
      φ.card_edges_eq.trans (card_edges_disjointCopies_extremalG0 (#H.components))
    have hverts : Fintype.card V = 11 * #H.components := by
      have hcard := Fintype.card_eq.mpr ⟨φ.toEquiv⟩
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hcard
      exact hcard
    rw [hedges, hverts]
    ring

/-- A `P_5`-free linear `3`-uniform hypergraph `H` satisfies `11 * #H.edges = 15 * |V|` if and
only if `H` is isomorphic to `disjointCopies m extremalG0` for some `m : ℕ`. -/
theorem eleven_mul_card_edges_eq_fifteen_mul_card_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H) :
    11 * #H.edges = 15 * Fintype.card V ↔ ∃ m : ℕ, H.IsIso (disjointCopies m extremalG0) := by
  constructor
  · intro heq
    exact ⟨#H.components,
      (eleven_mul_card_edges_eq_fifteen_mul_card_iff_isIso_components hlin hnp5).mp heq⟩
  · rintro ⟨m, hiso⟩
    rcases isIso_iff.mp hiso with ⟨φ⟩
    have hedges : #H.edges = 15 * m :=
      φ.card_edges_eq.trans (card_edges_disjointCopies_extremalG0 m)
    have hverts : Fintype.card V = 11 * m := by
      have hcard := Fintype.card_eq.mpr ⟨φ.toEquiv⟩
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hcard
      exact hcard
    rw [hedges, hverts]
    ring

/-- Real-arithmetic equality characterization: `#H.edges = (15 / 11) * |V|` if and only if `H` is
isomorphic to `disjointCopies m extremalG0` for some `m : ℕ`. -/
theorem card_edges_eq_fifteen_div_eleven_mul_card_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H) :
    (#H.edges : ℝ) = (15 : ℝ) / 11 * (Fintype.card V : ℝ) ↔
      ∃ m : ℕ, H.IsIso (disjointCopies m extremalG0) := by
  have hcast : ((#H.edges : ℝ) = (15 : ℝ) / 11 * (Fintype.card V : ℝ)) ↔
      11 * #H.edges = 15 * Fintype.card V := by
    have hnat : ((11 * #H.edges : ℕ) : ℝ) = ((15 * Fintype.card V : ℕ) : ℝ) ↔
        11 * #H.edges = 15 * Fintype.card V := Nat.cast_inj
    push_cast at hnat
    constructor
    · intro h; refine hnat.mp ?_; linarith
    · intro h; have := hnat.mpr h; linarith
  exact hcast.trans (eleven_mul_card_edges_eq_fifteen_mul_card_iff hlin hnp5)

/-- Combined linear Turán upper bound `#H.edges ≤ (15 / 11) * |V|` and equality characterization
by vertex-disjoint unions of `extremalG0`. -/
theorem turan_loosePath_five_bound_and_extremal_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H) :
    (#H.edges : ℝ) ≤ (15 : ℝ) / 11 * (Fintype.card V : ℝ) ∧
      ((#H.edges : ℝ) = (15 : ℝ) / 11 * (Fintype.card V : ℝ) ↔
        ∃ m : ℕ, H.IsIso (disjointCopies m extremalG0)) :=
  ⟨card_edges_le_fifteen_div_eleven_mul_card hlin hnp5,
    card_edges_eq_fifteen_div_eleven_mul_card_iff hlin hnp5⟩

end MainTheoremProof

/-! ### 2. Linear Turán Number `ex_L(n, P_5)` and Győri–Salia Conjecture (`k = 5`) -/

section ExtremalNumberCorollaries

/-- The empty `3`-uniform hypergraph on `Fin n` embeds no `P_5` (`loosePath 3 5`). -/
theorem not_embeds_loosePath_five_empty (n : ℕ) :
    ¬ (loosePath 3 5).Embeds (empty 3 (Fin n)) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hmem := (isEmbed_iff.mp hf).2.image_mem
    (mem_edges_loosePath_iff.mpr ⟨⟨0, by decide⟩, rfl⟩)
  simp at hmem

/-- Linear Turán upper bound for `P_5`: `11 * ex_L(n, P_5) ≤ 15 * n` for all `n : ℕ`. -/
theorem eleven_mul_linearExtremalNumber_loosePath_five_le (n : ℕ) :
    11 * (loosePath 3 5).linearExtremalNumber n ≤ 15 * n := by
  obtain ⟨H, hlin, hfree, hcard⟩ :=
    exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber
      (not_embeds_loosePath_five_empty n)
  rw [← hcard]
  simpa using eleven_mul_card_edges_le_fifteen_mul_card hlin hfree

/-- Real linear Turán upper bound for `P_5`: `ex_L(n, P_5) ≤ (15 / 11) * n` for all `n : ℕ`. -/
theorem linearExtremalNumber_loosePath_five_le_real (n : ℕ) :
    ((loosePath 3 5).linearExtremalNumber n : ℝ) ≤ (15 : ℝ) / 11 * (n : ℝ) := by
  have h : (11 : ℝ) * ((loosePath 3 5).linearExtremalNumber n : ℝ) ≤ (15 : ℝ) * (n : ℝ) := by
    exact_mod_cast eleven_mul_linearExtremalNumber_loosePath_five_le n
  linarith

/-- Exact evaluation of `ex_L(n, P_5)` at multiples of `11`: `ex_L(11 * m, P_5) = 15 * m` for
every `m : ℕ` (with `ex_L(11, P_5) = 15` at `m = 1`). -/
@[scoped simp]
theorem linearExtremalNumber_loosePath_five_mul_eleven (m : ℕ) :
    (loosePath 3 5).linearExtremalNumber (11 * m) = 15 * m := by
  refine le_antisymm ?_ (fifteen_mul_le_linearExtremalNumber_loosePath_five m)
  have hle := eleven_mul_linearExtremalNumber_loosePath_five_le (11 * m)
  omega

/-- Divisibility characterization of equality: `11 * ex_L(n, P_5) = 15 * n ↔ 11 ∣ n`. -/
theorem eleven_mul_linearExtremalNumber_loosePath_five_eq_iff (n : ℕ) :
    11 * (loosePath 3 5).linearExtremalNumber n = 15 * n ↔ 11 ∣ n := by
  constructor
  · intro heq
    have hdvd : 11 ∣ 15 * n := ⟨(loosePath 3 5).linearExtremalNumber n, heq.symm⟩
    exact (by decide : Nat.Coprime 11 15).dvd_of_dvd_mul_left hdvd
  · rintro ⟨m, rfl⟩
    rw [linearExtremalNumber_loosePath_five_mul_eleven m]
    ring

/-- Real-arithmetic equality characterization: `ex_L(n, P_5) = (15 / 11) * n` if and only if
`11 ∣ n`. -/
theorem linearExtremalNumber_loosePath_five_eq_iff_real (n : ℕ) :
    ((loosePath 3 5).linearExtremalNumber n : ℝ) = (15 : ℝ) / 11 * (n : ℝ) ↔ 11 ∣ n := by
  have hcast : (((loosePath 3 5).linearExtremalNumber n : ℝ) = (15 : ℝ) / 11 * (n : ℝ)) ↔
      11 * (loosePath 3 5).linearExtremalNumber n = 15 * n := by
    have hnat : ((11 * (loosePath 3 5).linearExtremalNumber n : ℕ) : ℝ) =
        ((15 * n : ℕ) : ℝ) ↔ 11 * (loosePath 3 5).linearExtremalNumber n = 15 * n :=
      Nat.cast_inj
    push_cast at hnat
    constructor
    · intro h; refine hnat.mp ?_; linarith
    · intro h; have := hnat.mpr h; linarith
  exact hcast.trans (eleven_mul_linearExtremalNumber_loosePath_five_eq_iff n)

/-- Unconditional `k = 5` instance of the Győri–Salia linear path Turán conjecture: there exists
`c : ℝ` (witnessed by `c = -(10 / 33)`) such that `ex_L(n, P_5) ≤ (5 / 3) * n + c * n` for every
`n : ℕ`. -/
theorem linearExtremalNumber_loosePath_five_conj_bound :
    ∃ c : ℝ, ∀ n : ℕ,
      ((loosePath 3 5).linearExtremalNumber n : ℝ) ≤ (5 : ℝ) / 3 * (n : ℝ) + c * (n : ℝ) := by
  refine ⟨-((10 : ℝ) / 33), fun n ↦ ?_⟩
  have hle := linearExtremalNumber_loosePath_five_le_real n
  linarith

end ExtremalNumberCorollaries

end Papers.arxiv_2601_19068
