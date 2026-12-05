module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Daniel Kleber, Ramamohan
   Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard, "The Exact Complexity of Majority
   in Depth-Three Circuits with Bottom Fan-in Three", arXiv:2601.04072,
   https://arxiv.org/abs/2601.04072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04072.Defs
public import Papers.arxiv_2601_04072.Branching

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Monotone `k`-CNF Constructions and Building Blocks

This module formalizes the uniformization facts (`Introduction/graphs.tex:71-73`), the clique and
Turán-style building blocks (`Constructions/cons0a.tex`), the uniqueness of
`𝕊_{n,t}^k = t · 𝕂_k^k` for `t ≤ ⌊n / k⌋`, and the general construction `ℙ_{s,t}^3` together with
its exact transversal count (`fact:cons`) and lower bounds for `Φ_0(s, t)`.

## Main definitions

- `cliqueCNF l k`: the complete `k`-uniform monotone CNF `𝕂_l^k` on `Fin l`.
- `turanCNF n`, `turan53`, `turan63`: the Turán-style 3-uniform monotone CNFs `𝕋_n^3`, `𝕋_5^3`,
  and `𝕋_6^3`.
- `repDisjointSum l F`: `l`-fold disjoint sum `l · F` over `Fin l × α`.
- `disjointCliques n t k`: `𝕊_{n,t}^k = t · 𝕂_k^k` on `Fin n` (with unused variables when
  `t * k < n`).

## Main results

- `exists_uniform_same_transversals_of_le_sub` & `counterexample_uniform_same_transversals`:
  sharp uniformization for `t ≤ n - k` and counterexample at `t = n - k + 1`
  (`n = 4, k = 3, t = 2`).
- `cliqueCNF_isExtremal`, `allClausesOfSize_isExtremal`: exact extremality of cliques and
  all-`(k - i + 1)`-clause systems.
- `turan53_properties`, `turan63_properties`: exact parameters and counts for `𝕋_5^3` and `𝕋_6^3`.
- `numTransversals_le_pow_of_isThreshold`, `eq_disjoint_k_clauses_of_numTransversals_eq_pow`,
  `disjointCliques_isExtremal`: exact extremality and uniqueness of `𝕊_{n,t}^k` for
  `0 ≤ t ≤ ⌊n / k⌋`.
- `exists_constP3` (`fact:cons`), `counterexample_phi0_lower_bound_one_one`,
  `phiMax_zero_lower_bound_theorem`: exact lower bounds for `Φ_0(s, t)` and counterexample at
  `(s, t) = (1, 1)`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Uniformization (`Introduction/graphs.tex:71-73`) -/

/-- Replacing each clause of a monotone `k`-CNF `F` by all `k`-element supersets in `F.vars` yields
a `k`-uniform monotone CNF with the exact same transversals of every cardinality `≤ n - k`.
This gives the sharp repair of `Introduction/graphs.tex:71-73` for `t ≤ n - k`. -/
theorem exists_uniform_same_transversals_of_le_sub [DecidableEq α] {F : MonotoneCNF α} {t k : ℕ}
    (hk : F.IsKCNF k) (ht : F.IsThreshold t) (hle : t + k ≤ F.vars.card) :
    ∃ G : MonotoneCNF α, G.vars = F.vars ∧ G.IsUniform k ∧ G.IsThreshold t ∧
      G.transversals t = F.transversals t := by
  let G : MonotoneCNF α :=
    { vars := F.vars
      clauses := (F.vars.powersetCard k).filter fun D ↦ ∃ C ∈ F.clauses, C ⊆ D
      clauses_subset := fun D hD ↦ (mem_powersetCard.mp (mem_filter.mp hD).1).1 }
  have hGuni : G.IsUniform k := by
    rw [isUniform_iff]
    intro D hD
    exact (mem_powersetCard.mp (mem_filter.mp hD).1).2
  have hiff : ∀ T : Finset α, T ⊆ F.vars → T.card ≤ t →
      (G.IsTransversal T ↔ F.IsTransversal T) := by
    intro T hTV hTcard
    rw [isTransversal_iff, isTransversal_iff]
    constructor
    · rintro ⟨-, hhit⟩
      refine ⟨hTV, fun C hC ↦ ?_⟩
      by_contra hno
      push Not at hno
      have hCsub : C ⊆ F.vars \ T := by
        intro x hx
        exact mem_sdiff.mpr ⟨F.clauses_subset C hC hx, fun hxT ↦ hno x hxT hx⟩
      have hcard_diff : k ≤ (F.vars \ T).card := by
        rw [card_sdiff_of_subset hTV]
        omega
      have hCcard : C.card ≤ k := hk.card_le hC
      have hrest_le : k - C.card ≤ ((F.vars \ T) \ C).card := by
        rw [card_sdiff_of_subset hCsub]
        omega
      obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hrest_le
      let D := C ∪ E
      have hdisj : Disjoint C E :=
        Finset.disjoint_left.mpr fun x hxC hxE ↦ (mem_sdiff.mp (hEsub hxE)).2 hxC
      have hDsub : D ⊆ F.vars \ T := union_subset hCsub (hEsub.trans sdiff_subset)
      have hDcard : D.card = k := by
        rw [card_union_of_disjoint hdisj, hEcard]
        omega
      have hDG : D ∈ G.clauses :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDsub.trans sdiff_subset, hDcard⟩, C, hC,
          subset_union_left⟩
      obtain ⟨x, hxT, hxD⟩ := hhit D hDG
      exact (mem_sdiff.mp (hDsub hxD)).2 hxT
    · rintro ⟨-, hhit⟩
      refine ⟨hTV, fun D hD ↦ ?_⟩
      obtain ⟨C, hC, hCD⟩ := (mem_filter.mp hD).2
      obtain ⟨x, hxT, hxC⟩ := hhit C hC
      exact ⟨x, hxT, hCD hxC⟩
  have hGt : G.IsThreshold t := by
    rw [isThreshold_iff]
    intro T hT
    by_contra hlt
    push Not at hlt
    have hFT : F.IsTransversal T := (hiff T hT.subset_vars hlt.le).mp hT
    have := ht.le_card hFT
    omega
  refine ⟨G, rfl, hGuni, hGt, ?_⟩
  ext T
  simp only [mem_transversals]
  constructor
  · rintro ⟨hT, hc⟩
    exact ⟨(hiff T hT.subset_vars hc.le).mp hT, hc⟩
  · rintro ⟨hT, hc⟩
    exact ⟨(hiff T hT.subset_vars hc.le).mpr hT, hc⟩

/-- **Formalization Note counterexample (`Introduction/graphs.tex:71-73`)**:
At `n = 4, k = 3, t = n - k + 1 = 2`, the `2`-threshold monotone 3-CNF `{{0, 1}, {2, 3}}` on
`Fin 4` has only `4` `2`-transversals, whereas every `3`-uniform monotone CNF on `Fin 4` has all
`6` `2`-subsets as `2`-transversals. Thus the first sentence of the Fact at `graphs.tex:71-73`
fails at `t = n - k + 1`. -/
theorem counterexample_uniform_same_transversals :
    ∃ F : MonotoneCNF (Fin 4), F.vars = Finset.univ ∧ F.IsKCNF 3 ∧ F.IsThreshold 2 ∧
      ∀ G : MonotoneCNF (Fin 4), G.vars = Finset.univ → G.IsUniform 3 →
        G.transversals 2 ≠ F.transversals 2 := by
  let F : MonotoneCNF (Fin 4) :=
    { vars := Finset.univ
      clauses := {{0, 1}, {2, 3}}
      clauses_subset := fun _ _ ↦ subset_univ _ }
  refine ⟨F, rfl, ?_, ?_, ?_⟩
  · rw [isKCNF_iff]
    intro C hC
    simp only [F, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl <;> decide
  · rw [isThreshold_iff]
    intro T hT
    obtain ⟨x, hxT, hx01⟩ := hT.hits (by simp [F] : ({0, 1} : Finset (Fin 4)) ∈ F.clauses)
    obtain ⟨y, hyT, hy23⟩ := hT.hits (by simp [F] : ({2, 3} : Finset (Fin 4)) ∈ F.clauses)
    have hxy : x ≠ y := by
      intro h; subst h
      fin_cases x <;> simp at hx01 hy23
    have hsub : ({x, y} : Finset (Fin 4)) ⊆ T := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hxT
      · rwa [mem_singleton.mp hz']
    calc 2 = ({x, y} : Finset (Fin 4)).card := (card_pair hxy).symm
      _ ≤ T.card := card_le_card hsub
  · intro G hGvars hGuni heq
    have h01G : ({0, 1} : Finset (Fin 4)) ∈ G.transversals 2 := by
      rw [mem_transversals]
      refine ⟨?_, by decide⟩
      rw [isTransversal_iff, hGvars]
      refine ⟨subset_univ _, fun C hC ↦ ?_⟩
      by_contra hno
      push Not at hno
      have hsub : C ⊆ {2, 3} := by
        intro x hx
        have h0 : x ≠ 0 := fun h ↦ hno 0 (by simp) (h ▸ hx)
        have h1 : x ≠ 1 := fun h ↦ hno 1 (by simp) (h ▸ hx)
        fin_cases x <;> simp_all
      have hle : C.card ≤ 2 := (card_le_card hsub).trans (by decide)
      have h3 : C.card = 3 := hGuni.card_eq hC
      omega
    rw [heq, mem_transversals] at h01G
    obtain ⟨x, hx01, hx23⟩ := h01G.1.hits (by simp [F] : ({2, 3} : Finset (Fin 4)) ∈ F.clauses)
    fin_cases x <;> simp at hx01 hx23

/-! ### Cliques `𝕂_l^k` and Complete `(k - i + 1)`-Uniform Systems -/

/-- The complete `r`-uniform monotone CNF `𝕂_l^r` consisting of all `r`-clauses on `Fin l`
(`Constructions/cons0a.tex:14-16`). -/
def cliqueCNF (l r : ℕ) : MonotoneCNF (Fin l) where
  vars := Finset.univ
  clauses := (Finset.univ : Finset (Fin l)).powersetCard r
  clauses_subset := fun _ _ ↦ subset_univ _

/-- Number of variables of `cliqueCNF l r`. -/
@[simp]
theorem cliqueCNF_numVars (l r : ℕ) : (cliqueCNF l r).vars.card = l := by
  simp [cliqueCNF]

/-- Number of clauses of `cliqueCNF l r` is `l.choose r`. -/
theorem cliqueCNF_numClauses (l r : ℕ) : (cliqueCNF l r).clauses.card = l.choose r := by
  simp [cliqueCNF, card_powersetCard]

/-- `cliqueCNF l r` is `r`-uniform. -/
theorem cliqueCNF_isUniform (l r : ℕ) : (cliqueCNF l r).IsUniform r := by
  rw [isUniform_iff]
  intro C hC
  exact (mem_powersetCard.mp hC).2

/-- `T` is a transversal of `cliqueCNF l r` iff `l + 1 - r ≤ T.card` (for `1 ≤ r ≤ l`). -/
theorem cliqueCNF_isTransversal_iff {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) (T : Finset (Fin l)) :
    (cliqueCNF l r).IsTransversal T ↔ l - r + 1 ≤ T.card := by
  rw [isTransversal_iff]
  constructor
  · rintro ⟨-, hhit⟩
    by_contra hlt
    push Not at hlt
    have hcomp : r ≤ (Finset.univ \ T).card := by
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
      omega
    obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq hcomp
    have hCmem : C ∈ (cliqueCNF l r).clauses := mem_powersetCard.mpr ⟨subset_univ C, hCcard⟩
    obtain ⟨x, hxT, hxC⟩ := hhit C hCmem
    exact (mem_sdiff.mp (hCsub hxC)).2 hxT
  · intro hcard
    refine ⟨subset_univ T, fun C hC ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hsub : C ⊆ Finset.univ \ T := fun x hx ↦
      mem_sdiff.mpr ⟨mem_univ x, fun hxT ↦ hno x hxT hx⟩
    have hle : C.card ≤ (Finset.univ \ T).card := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin] at hle
    have hCcard : C.card = r := (mem_powersetCard.mp hC).2
    omega

/-- `cliqueCNF l r` is `(l - r + 1)`-threshold when `1 ≤ r ≤ l`. -/
theorem cliqueCNF_isThreshold {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    (cliqueCNF l r).IsThreshold (l - r + 1) := by
  rw [isThreshold_iff]
  intro T hT
  exact (cliqueCNF_isTransversal_iff hr hrl T).mp hT

/-- `cliqueCNF l r` has transversal number `l - r + 1` when `1 ≤ r ≤ l`. -/
theorem cliqueCNF_transversalNum {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    (cliqueCNF l r).transversalNum = l - r + 1 := by
  have hne0 : ∅ ∉ (cliqueCNF l r).clauses := by
    intro h0
    have := (mem_powersetCard.mp h0).2
    simp at this
    omega
  apply le_antisymm
  · obtain ⟨T, -, hTcard⟩ := exists_subset_card_eq (s := (Finset.univ : Finset (Fin l)))
      (n := l - r + 1) (by rw [card_univ, Fintype.card_fin]; omega)
    have hTr : (cliqueCNF l r).IsTransversal T :=
      (cliqueCNF_isTransversal_iff hr hrl T).mpr hTcard.ge
    exact hTcard ▸ (cliqueCNF l r).transversalNum_le_card hTr
  · exact (isThreshold_iff_le_transversalNum hne0).mp (cliqueCNF_isThreshold hr hrl)

/-- `cliqueCNF l r` accepts all `l.choose (l - r + 1)` subsets of size `l - r + 1`. -/
theorem cliqueCNF_numTransversals {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    (cliqueCNF l r).numTransversals (l - r + 1) = l.choose (l - r + 1) := by
  have heq : (cliqueCNF l r).transversals (l - r + 1) =
      (Finset.univ : Finset (Fin l)).powersetCard (l - r + 1) := by
    ext T
    rw [mem_transversals, mem_powersetCard, cliqueCNF_isTransversal_iff hr hrl T]
    constructor
    · rintro ⟨-, hc⟩; exact ⟨subset_univ T, hc⟩
    · rintro ⟨-, hc⟩; exact ⟨hc.ge, hc⟩
  rw [numTransversals_eq_card_transversals, heq, card_powersetCard, card_univ, Fintype.card_fin]

/-- **Fact (`Constructions/cons0a.tex:43-50`)**: `𝕂_l^k` is an extremal `(l - k + 1)`-threshold
`k`-uniform monotone CNF on `l` variables, and `Θ(l, l - k + 1, k) = l.choose (l - k + 1)`. -/
theorem cliqueCNF_isExtremal {l k : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    (cliqueCNF l k).IsExtremal (l - k + 1) k ∧
      maxTransversals l (l - k + 1) k = l.choose (l - k + 1) := by
  have hnum := cliqueCNF_numTransversals hk hkl
  have hle1 : l.choose (l - k + 1) ≤ maxTransversals l (l - k + 1) k := by
    have h := numTransversals_le_maxTransversals (cliqueCNF_isUniform l k).isKCNF
      (cliqueCNF_isThreshold hk hkl)
    simpa [hnum] using h
  have hle2 := maxTransversals_le_choose l (l - k + 1) k
  have hmax : maxTransversals l (l - k + 1) k = l.choose (l - k + 1) := le_antisymm hle2 hle1
  refine ⟨?_, hmax⟩
  rw [isExtremal_iff]
  refine ⟨(cliqueCNF_isUniform l k).isKCNF, cliqueCNF_isThreshold hk hkl, ?_⟩
  simp [hnum, hmax]

/-- **Fact (`Introduction/graphs.tex:72-73` & `Constructions/cons0a.tex:195-197`)**:
For `1 ≤ i ≤ k` and `t = n + i - k` (with `k - i + 1 ≤ n`), the `(k - i + 1)`-uniform monotone CNF
consisting of all `(k - i + 1)`-clauses is an extremal `t`-threshold monotone `k`-CNF and
`Θ(n, n + i - k, k) = n.choose (n + i - k)`. -/
theorem allClausesOfSize_isExtremal {n k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hn : k - i + 1 ≤ n) :
    (cliqueCNF n (k - i + 1)).IsExtremal (n + i - k) k ∧
      maxTransversals n (n + i - k) k = n.choose (n + i - k) := by
  have hr1 : 1 ≤ k - i + 1 := by omega
  have hreq : n - (k - i + 1) + 1 = n + i - k := by omega
  have hkcnf : (cliqueCNF n (k - i + 1)).IsKCNF k :=
    (cliqueCNF_isUniform n (k - i + 1)).isKCNF.mono (by omega)
  have ht : (cliqueCNF n (k - i + 1)).IsThreshold (n + i - k) :=
    hreq ▸ cliqueCNF_isThreshold hr1 hn
  have hnum : (cliqueCNF n (k - i + 1)).numTransversals (n + i - k) = n.choose (n + i - k) := by
    simpa [hreq] using cliqueCNF_numTransversals hr1 hn
  have hle1 : n.choose (n + i - k) ≤ maxTransversals n (n + i - k) k := by
    have h := numTransversals_le_maxTransversals hkcnf ht
    simpa [hnum] using h
  have hmax : maxTransversals n (n + i - k) k = n.choose (n + i - k) :=
    le_antisymm (maxTransversals_le_choose n (n + i - k) k) hle1
  refine ⟨?_, hmax⟩
  rw [isExtremal_iff]
  refine ⟨hkcnf, ht, ?_⟩
  simp [hnum, hmax]

/-! ### Turán-Style Constructions `𝕋_n^3`, `𝕋_5^3`, and `𝕋_6^3` -/

/-- The general Turán-style 3-uniform monotone CNF `𝕋_n^3` on `Fin n`
(`Constructions/cons0a.tex:54-59`): partition `Fin n` into three nearly equal parts
`i ↦ i.val % 3` in cyclic order and include all 3-clauses lying in one part or having two
variables in part `p` and one in part `(p + 1) % 3`. -/
def turanCNF (n : ℕ) : MonotoneCNF (Fin n) where
  vars := Finset.univ
  clauses := (Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter fun C ↦
    ∃ p : Fin 3,
      (∀ x ∈ C, x.val % 3 = p.val) ∨
      ((C.filter fun x ↦ x.val % 3 = p.val).card = 2 ∧
       (C.filter fun x ↦ x.val % 3 = (p.val + 1) % 3).card = 1)
  clauses_subset := fun _ _ ↦ subset_univ _

/-- Explicit `𝕋_5^3 = {{0, 1, 2}, {2, 3, 4}, {0, 1, 3}}` on `Fin 5`
(`Constructions/cons0a.tex:88-94`, 0-indexed). -/
def turan53 : MonotoneCNF (Fin 5) where
  vars := Finset.univ
  clauses := {{0, 1, 2}, {2, 3, 4}, {0, 1, 3}}
  clauses_subset := fun _ _ ↦ subset_univ _

/-- Explicit `𝕋_6^3` on `Fin 6` with pairs `{0, 1}, {2, 3}, {4, 5}`
(`Constructions/cons0a.tex:96-107`). -/
def turan63 : MonotoneCNF (Fin 6) where
  vars := Finset.univ
  clauses := {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {2, 3, 5}, {4, 5, 0}, {4, 5, 1}}
  clauses_subset := fun _ _ ↦ subset_univ _

/-- **Example (`Constructions/cons0a.tex:88-94`)**: `𝕋_5^3` is a `2`-threshold `3`-uniform
monotone CNF with `n = 5`, `m = 3`, `τ = 2`, and `θ_2 = 7`. -/
theorem turan53_properties :
    turan53.vars.card = 5 ∧ turan53.clauses.card = 3 ∧ turan53.IsUniform 3 ∧
      turan53.IsThreshold 2 ∧ turan53.transversalNum = 2 ∧ turan53.numTransversals 2 = 7 := by
  have huni : turan53.IsUniform 3 := by
    rw [isUniform_iff]
    intro C hC
    simp only [turan53, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> decide
  have ht : turan53.IsThreshold 2 := by
    rw [isThreshold_iff]
    intro T hT
    by_contra hlt
    push Not at hlt
    have h01 : T.card = 0 ∨ T.card = 1 := by omega
    rcases h01 with h0 | h1
    · have hTe : T = ∅ := card_eq_zero.mp h0
      have h012 : ({0, 1, 2} : Finset (Fin 5)) ∈ turan53.clauses := by simp [turan53]
      obtain ⟨x, hxT, -⟩ := hT.hits h012
      rw [hTe] at hxT
      exact Finset.notMem_empty x hxT
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      have h1' := hT.hits (by simp [turan53] : ({0, 1, 2} : Finset (Fin 5)) ∈ turan53.clauses)
      have h2' := hT.hits (by simp [turan53] : ({2, 3, 4} : Finset (Fin 5)) ∈ turan53.clauses)
      have h3' := hT.hits (by simp [turan53] : ({0, 1, 3} : Finset (Fin 5)) ∈ turan53.clauses)
      fin_cases x <;> simp at h1' h2' h3'
  have htau : turan53.transversalNum = 2 := by
    have hne0 : ∅ ∉ turan53.clauses := by decide
    apply le_antisymm
    · have hTr : turan53.IsTransversal ({0, 2} : Finset (Fin 5)) := by
        rw [isTransversal_iff]
        refine ⟨subset_univ _, fun C hC ↦ ?_⟩
        simp only [turan53, mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
      exact (turan53.transversalNum_le_card hTr).trans (by decide)
    · exact (isThreshold_iff_le_transversalNum hne0).mp ht
  have hnum : turan53.numTransversals 2 = 7 := by
    have hcomp_eq :
        (turan53.transversals 2) =
          (Finset.univ : Finset (Fin 5)).powersetCard 2 \
            turan53.clauses.image (fun C ↦ Finset.univ \ C) := by
      ext T
      rw [mem_transversals, mem_sdiff, mem_powersetCard, mem_image]
      constructor
      · rintro ⟨hTr, hcard⟩
        refine ⟨⟨subset_univ T, hcard⟩, ?_⟩
        rintro ⟨C, hC, hCT⟩
        obtain ⟨x, hxT, hxC⟩ := hTr.hits hC
        rw [← hCT, mem_sdiff] at hxT
        exact hxT.2 hxC
      · rintro ⟨⟨-, hcard⟩, hnot⟩
        refine ⟨?_, hcard⟩
        rw [isTransversal_iff]
        refine ⟨subset_univ T, fun C hC ↦ ?_⟩
        by_contra hno
        push Not at hno
        have hsub : T ⊆ Finset.univ \ C := fun x hxT ↦
          mem_sdiff.mpr ⟨mem_univ x, fun hxC ↦ hno x hxT hxC⟩
        have hCcard : C.card = 3 := huni.card_eq hC
        have hccard : (Finset.univ \ C).card = 2 := by
          rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hCcard]
        have hTeq : T = Finset.univ \ C := eq_of_subset_of_card_le hsub (by omega)
        exact hnot ⟨C, hC, hTeq.symm⟩
    have hsub : turan53.clauses.image (fun C ↦ Finset.univ \ C) ⊆
        (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
      intro S hS
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, huni.card_eq hC]
    have hinj : Function.Injective (fun C : Finset (Fin 5) ↦ Finset.univ \ C) := by
      intro A B hAB
      have := congrArg (fun S ↦ Finset.univ \ S) hAB
      simpa only [Finset.sdiff_sdiff_eq_self (subset_univ A),
        Finset.sdiff_sdiff_eq_self (subset_univ B)] using this
    rw [numTransversals_eq_card_transversals, hcomp_eq, card_sdiff_of_subset hsub,
      card_powersetCard, card_univ, Fintype.card_fin, card_image_of_injective _ hinj]
    have hcl : turan53.clauses.card = 3 := by decide
    rw [hcl]
    decide
  exact ⟨by decide, by decide, huni, ht, htau, hnum⟩

/-- **Example (`Constructions/cons0a.tex:96-107`)**: `𝕋_6^3` is a `3`-threshold `3`-uniform
monotone CNF with `n = 6`, `m = 6`, `τ = 3`, and `θ_3 = 14`. -/
theorem turan63_properties :
    turan63.vars.card = 6 ∧ turan63.clauses.card = 6 ∧ turan63.IsUniform 3 ∧
      turan63.IsThreshold 3 ∧ turan63.transversalNum = 3 ∧ turan63.numTransversals 3 = 14 := by
  have huni : turan63.IsUniform 3 := by
    rw [isUniform_iff]
    intro C hC
    simp only [turan63, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ht : turan63.IsThreshold 3 := by
    rw [isThreshold_iff]
    intro T hT
    by_contra hlt
    push Not at hlt
    have hle2 : T.card ≤ 2 := by omega
    obtain ⟨S, hTS, hScard⟩ : ∃ S : Finset (Fin 6), T ⊆ S ∧ S.card = 2 := by
      have hcomp : 2 - T.card ≤ (Finset.univ \ T).card := by
        rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
        omega
      obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hcomp
      have hd : Disjoint T E :=
        Finset.disjoint_left.mpr fun x hxT hxE ↦ (mem_sdiff.mp (hEsub hxE)).2 hxT
      exact ⟨T ∪ E, subset_union_left, by rw [card_union_of_disjoint hd, hEcard]; omega⟩
    have hS : turan63.IsTransversal S := hT.mono hTS (subset_univ _)
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hScard
    have h1 := hS.hits (by simp [turan63] : ({0, 1, 2} : Finset (Fin 6)) ∈ turan63.clauses)
    have h2 := hS.hits (by simp [turan63] : ({0, 1, 3} : Finset (Fin 6)) ∈ turan63.clauses)
    have h3 := hS.hits (by simp [turan63] : ({2, 3, 4} : Finset (Fin 6)) ∈ turan63.clauses)
    have h4 := hS.hits (by simp [turan63] : ({2, 3, 5} : Finset (Fin 6)) ∈ turan63.clauses)
    have h5 := hS.hits (by simp [turan63] : ({4, 5, 0} : Finset (Fin 6)) ∈ turan63.clauses)
    have h6 := hS.hits (by simp [turan63] : ({4, 5, 1} : Finset (Fin 6)) ∈ turan63.clauses)
    fin_cases a <;> fin_cases b <;> simp_all
  have htau : turan63.transversalNum = 3 := by
    have hne0 : ∅ ∉ turan63.clauses := by decide
    apply le_antisymm
    · have hTr : turan63.IsTransversal ({0, 2, 4} : Finset (Fin 6)) := by
        rw [isTransversal_iff]
        refine ⟨subset_univ _, fun C hC ↦ ?_⟩
        simp only [turan63, mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (turan63.transversalNum_le_card hTr).trans (by decide)
    · exact (isThreshold_iff_le_transversalNum hne0).mp ht
  have hnum : turan63.numTransversals 3 = 14 := by
    -- A 3-subset `T` of `Fin 6` misses a 3-clause `C` iff `T = univ \ C`.
    -- The 6 clauses have 6 distinct complements of size 3, so `θ_3 = 20 - 6 = 14`.
    have hcomp_eq :
        (turan63.transversals 3) =
          (Finset.univ : Finset (Fin 6)).powersetCard 3 \
            turan63.clauses.image (fun C ↦ Finset.univ \ C) := by
      ext T
      rw [mem_transversals, mem_sdiff, mem_powersetCard, mem_image]
      constructor
      · rintro ⟨hTr, hcard⟩
        refine ⟨⟨subset_univ T, hcard⟩, ?_⟩
        rintro ⟨C, hC, hCT⟩
        obtain ⟨x, hxT, hxC⟩ := hTr.hits hC
        rw [← hCT, mem_sdiff] at hxT
        exact hxT.2 hxC
      · rintro ⟨⟨-, hcard⟩, hnot⟩
        refine ⟨?_, hcard⟩
        rw [isTransversal_iff]
        refine ⟨subset_univ T, fun C hC ↦ ?_⟩
        by_contra hno
        push Not at hno
        have hsub : T ⊆ Finset.univ \ C := fun x hxT ↦
          mem_sdiff.mpr ⟨mem_univ x, fun hxC ↦ hno x hxT hxC⟩
        have hCcard : C.card = 3 := huni.card_eq hC
        have hccard : (Finset.univ \ C).card = 3 := by
          rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hCcard]
        have hTeq : T = Finset.univ \ C := eq_of_subset_of_card_le hsub (by omega)
        exact hnot ⟨C, hC, hTeq.symm⟩
    have hsub : turan63.clauses.image (fun C ↦ Finset.univ \ C) ⊆
        (Finset.univ : Finset (Fin 6)).powersetCard 3 := by
      intro S hS
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, huni.card_eq hC]
    have hinj : Function.Injective (fun C : Finset (Fin 6) ↦ Finset.univ \ C) := by
      intro A B hAB
      have := congrArg (fun S ↦ Finset.univ \ S) hAB
      simpa only [Finset.sdiff_sdiff_eq_self (subset_univ A),
        Finset.sdiff_sdiff_eq_self (subset_univ B)] using this
    rw [numTransversals_eq_card_transversals, hcomp_eq, card_sdiff_of_subset hsub,
      card_powersetCard, card_univ, Fintype.card_fin, card_image_of_injective _ hinj]
    have hcl : turan63.clauses.card = 6 := by decide
    rw [hcl]
    decide
  exact ⟨by decide, by decide, huni, ht, htau, hnum⟩

/-! ### Disjoint Copies `𝕊_{n,t}^k` and Uniqueness Theorem (`Constructions/cons0a.tex:184-187`) -/

/-- For every `t`-threshold monotone `k`-CNF `F`, `θ_t(F) ≤ k ^ t`. -/
theorem numTransversals_le_pow_of_isThreshold [DecidableEq α] {F : MonotoneCNF α} {t k : ℕ}
    (hk : F.IsKCNF k) (ht : F.IsThreshold t) : F.numTransversals t ≤ k ^ t := by
  induction t generalizing F with
  | zero =>
    simpa using F.numTransversals_zero_le_one
  | succ t ih =>
    by_cases hemp : F.clauses = ∅
    · have h0 : F.IsTransversal ∅ := by simp [isTransversal_iff, hemp]
      have := ht.le_card h0
      simp at this
    · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub : F.transversals (t + 1) ⊆ C.biUnion fun x ↦
          (F.transversals (t + 1)).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ) := by
        intro γ hγ
        obtain ⟨x, hxγ, hxC⟩ := (mem_transversals.mp hγ).1.hits hC
        exact mem_biUnion.mpr ⟨x, hxC,
          mem_filter.mpr ⟨hγ, singleton_subset_iff.mpr hxγ, disjoint_empty_left _⟩⟩
      have hcard : F.numTransversals (t + 1) ≤ ∑ x ∈ C,
          ((F.transversals (t + 1)).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ)).card := by
        rw [numTransversals_eq_card_transversals]
        exact (card_le_card hsub).trans card_biUnion_le
      have hterm : ∀ x ∈ C,
          ((F.transversals (t + 1)).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ)).card ≤
            k ^ t := by
        intro x hxC
        have hxV : ({x} : Finset α) ⊆ F.vars := singleton_subset_iff.mpr (F.clauses_subset C hC hxC)
        rw [card_transversals_filter_restrict hxV (disjoint_empty_right {x}) (by simp)]
        have ht' : (F.restrict {x} ∅).IsThreshold t := by
          simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxV
        simpa using ih (restrict_isKCNF hk {x} ∅) ht'
      calc F.numTransversals (t + 1)
          ≤ ∑ x ∈ C, k ^ t := hcard.trans (sum_le_sum hterm)
        _ = C.card * k ^ t := by rw [sum_const, smul_eq_mul]
        _ ≤ k * k ^ t := Nat.mul_le_mul_right _ (hk.card_le hC)
        _ = k ^ (t + 1) := by rw [pow_succ']

/-- Uniqueness characterization (**Theorem, `Constructions/cons0a.tex:184-187`**):
A `t`-threshold monotone `k`-CNF `F` achieves `θ_t(F) = k ^ t` (for `1 ≤ k`) if and only if
`F.clauses` consists of `t` pairwise disjoint `k`-clauses. -/
theorem eq_disjoint_k_clauses_of_numTransversals_eq_pow [DecidableEq α] {F : MonotoneCNF α}
    {t k : ℕ} (hk1 : 1 ≤ k) (hk : F.IsKCNF k) (ht : F.IsThreshold t)
    (heq : F.numTransversals t = k ^ t) :
    F.clauses.card = t ∧ F.IsUniform k ∧ (F.clauses : Set (Finset α)).PairwiseDisjoint id := by
  induction t generalizing F with
  | zero =>
    have h0 : F.clauses = ∅ := by
      by_contra hne
      have hzero := numTransversals_zero_of_clauses_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
      rw [hzero] at heq
      simp at heq
    refine ⟨by simp [h0], ?_, ?_⟩
    · rw [isUniform_iff]; intro C hC; simp [h0] at hC
    · intro C hC; simp [h0] at hC
  | succ t ih =>
    have hne : F.clauses.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : F.IsTransversal ∅ := by simp [isTransversal_iff, hemp]
      have := ht.le_card h0
      simp at this
    -- First show every clause `C ∈ F.clauses` has cardinality `k`, every `x ∈ C` satisfies
    -- `(F.restrict {x} ∅).numTransversals t = k ^ t`, and no `t + 1`-transversal hits `C` twice.
    have hclause_props : ∀ C ∈ F.clauses,
        C.card = k ∧
        (∀ x ∈ C, (F.restrict {x} ∅).numTransversals t = k ^ t) ∧
        (∀ γ ∈ F.transversals (t + 1), ∀ x ∈ C, ∀ y ∈ C, x ∈ γ → y ∈ γ → x = y) := by
      intro C hC
      let S : α → Finset (Finset α) := fun x ↦
        (F.transversals (t + 1)).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ)
      have hsub : F.transversals (t + 1) ⊆ C.biUnion S := by
        intro γ hγ
        obtain ⟨x, hxγ, hxC⟩ := (mem_transversals.mp hγ).1.hits hC
        exact mem_biUnion.mpr ⟨x, hxC,
          mem_filter.mpr ⟨hγ, singleton_subset_iff.mpr hxγ, disjoint_empty_left _⟩⟩
      have hS_eq : ∀ x ∈ C, (S x).card = (F.restrict {x} ∅).numTransversals t := by
        intro x hxC
        have hxV : ({x} : Finset α) ⊆ F.vars := singleton_subset_iff.mpr (F.clauses_subset C hC hxC)
        have hcr := card_transversals_filter_restrict (t := t + 1) hxV (disjoint_empty_right {x})
          (by simp)
        simpa [S, card_singleton] using hcr
      have hS_le : ∀ x ∈ C, (S x).card ≤ k ^ t := by
        intro x hxC
        rw [hS_eq x hxC]
        have hxV : ({x} : Finset α) ⊆ F.vars := singleton_subset_iff.mpr (F.clauses_subset C hC hxC)
        have ht' : (F.restrict {x} ∅).IsThreshold t := by
          simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxV
        exact numTransversals_le_pow_of_isThreshold (restrict_isKCNF hk {x} ∅) ht'
      have hchain : k ^ (t + 1) ≤ (C.biUnion S).card ∧ (C.biUnion S).card ≤ ∑ x ∈ C, (S x).card ∧
          ∑ x ∈ C, (S x).card ≤ C.card * k ^ t ∧ C.card * k ^ t ≤ k ^ (t + 1) := by
        refine ⟨?_, card_biUnion_le, ?_, ?_⟩
        · rw [← heq, numTransversals_eq_card_transversals]; exact card_le_card hsub
        · calc ∑ x ∈ C, (S x).card ≤ ∑ _x ∈ C, k ^ t := sum_le_sum hS_le
            _ = C.card * k ^ t := by rw [sum_const, smul_eq_mul]
        · rw [pow_succ']; exact Nat.mul_le_mul_right _ (hk.card_le hC)
      have hkt_pos : 0 < k ^ t := pow_pos (by omega) t
      have hCcard : C.card = k := by
        have hmul : C.card * k ^ t = k * k ^ t := by
          rw [← pow_succ']; omega
        exact Nat.eq_of_mul_eq_mul_right hkt_pos hmul
      have hsum_eq : ∑ x ∈ C, (S x).card = ∑ _x ∈ C, k ^ t := by
        rw [sum_const, smul_eq_mul]; omega
      have hS_eq_pow : ∀ x ∈ C, (S x).card = k ^ t := by
        intro x hxC
        by_contra hne'
        have hlt' : (S x).card < k ^ t := lt_of_le_of_ne (hS_le x hxC) hne'
        have hlt_sum : ∑ y ∈ C, (S y).card < ∑ _y ∈ C, k ^ t :=
          sum_lt_sum hS_le ⟨x, hxC, hlt'⟩
        omega
      have hbi_eq : (C.biUnion S).card = ∑ x ∈ C, (S x).card := by omega
      have hpd : (C : Set α).PairwiseDisjoint S := by
        intro x hx y hy hxy
        change Disjoint (S x) (S y)
        by_contra hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨z, hzx, hzy⟩ := hnd
        have hpos : 0 < (S x ∩ S y).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzx, hzy⟩⟩
        have hlt_pair : (S x ∪ S y).card < (S x).card + (S y).card := by
          have := card_union_add_card_inter (S x) (S y)
          omega
        let R := (C.erase x).erase y
        have hCeq : C = insert x (insert y R) := by
          ext w
          simp only [R, mem_insert, mem_erase]
          constructor
          · intro hw
            by_cases hwx : w = x
            · exact Or.inl hwx
            · by_cases hwy : w = y
              · exact Or.inr (Or.inl hwy)
              · exact Or.inr (Or.inr ⟨hwy, hwx, hw⟩)
          · rintro (rfl | rfl | ⟨-, -, hw⟩) <;> assumption
        have hxnot : x ∉ insert y R := by
          simp [R, hxy]
        have hynot : y ∉ R := by simp [R]
        have hbi_le : (C.biUnion S).card ≤ (S x ∪ S y).card + (R.biUnion S).card := by
          rw [hCeq, biUnion_insert, biUnion_insert, ← union_assoc]
          exact card_union_le _ _
        have hR_le : (R.biUnion S).card ≤ ∑ w ∈ R, (S w).card := card_biUnion_le
        have hsum_split : ∑ w ∈ C, (S w).card = (S x).card + (S y).card + ∑ w ∈ R, (S w).card := by
          rw [hCeq, sum_insert hxnot, sum_insert hynot, add_assoc]
        omega
      refine ⟨hCcard, fun x hxC ↦ (hS_eq x hxC).symm.trans (hS_eq_pow x hxC), ?_⟩
      intro γ hγ x hxC y hyC hxγ hyγ
      by_contra hxy
      have hd := hpd hxC hyC hxy
      exact Finset.disjoint_left.mp hd
        (mem_filter.mpr ⟨hγ, singleton_subset_iff.mpr hxγ, disjoint_empty_left _⟩)
        (mem_filter.mpr ⟨hγ, singleton_subset_iff.mpr hyγ, disjoint_empty_left _⟩)
    have huni : F.IsUniform k := by
      rw [isUniform_iff]; exact fun C hC ↦ (hclause_props C hC).1
    obtain ⟨C, hC⟩ := hne
    have hCcard : C.card = k := huni.card_eq hC
    obtain ⟨x, hxC⟩ := card_pos.mp (by omega : 0 < C.card)
    have hxV : ({x} : Finset α) ⊆ F.vars := singleton_subset_iff.mpr (F.clauses_subset C hC hxC)
    have hFx_clauses : (F.restrict {x} ∅).clauses = F.clauses.filter (fun D ↦ x ∉ D) := by
      ext D
      simp [mem_restrict_clauses]
    have hFx_ih := ih (restrict_isKCNF hk {x} ∅)
      (by simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxV)
      ((hclause_props C hC).2.1 x hxC)
    rw [hFx_clauses] at hFx_ih
    obtain ⟨hFx_card, -, hFx_pd⟩ := hFx_ih
    -- Show every `D ∈ F.clauses` with `x ∉ D` is disjoint from `C`.
    have hD_disj_C : ∀ D ∈ F.clauses, x ∉ D → Disjoint D C := by
      intro D hD hxD
      rw [Finset.disjoint_left]
      intro y hyD hyC
      have hyx : y ≠ x := fun h ↦ hxD (h ▸ hyD)
      -- Construct a `t`-transversal `γ'` of `F.restrict {x} ∅` containing `y`: pick `y ∈ D` and
      -- one element from each of the other `t - 1` clauses in `F.clauses.filter (x ∉ ·)`.
      have hDmem : D ∈ F.clauses.filter (fun E ↦ x ∉ E) := mem_filter.mpr ⟨hD, hxD⟩
      let rest := (F.clauses.filter (fun E ↦ x ∉ E)).erase D
      have hpick : ∀ E ∈ rest, ∃ z ∈ E, True := fun E hE ↦ by
        have hEF : E ∈ F.clauses := (mem_filter.mp (mem_of_mem_erase hE)).1
        obtain ⟨z, hz⟩ := card_pos.mp (by rw [huni.card_eq hEF]; omega : 0 < E.card)
        exact ⟨z, hz, trivial⟩
      classical
      let f : Finset α → α := fun E ↦ if h : E ∈ rest then (hpick E h).choose else y
      let γ' : Finset α := insert y (rest.image f)
      have hγ'_sub : γ' ⊆ (F.restrict {x} ∅).vars := by
        intro z hz
        rw [restrict_vars, union_empty, mem_sdiff, mem_singleton]
        rcases mem_insert.mp hz with rfl | hz'
        · exact ⟨F.clauses_subset C hC hyC, hyx⟩
        · obtain ⟨E, hE, rfl⟩ := mem_image.mp hz'
          have hEF : E ∈ F.clauses := (mem_filter.mp (mem_of_mem_erase hE)).1
          have hxE : x ∉ E := (mem_filter.mp (mem_of_mem_erase hE)).2
          have hfz : f E ∈ E := by simp only [f, hE, ↓reduceDIte]; exact (hpick E hE).choose_spec.1
          exact ⟨F.clauses_subset E hEF hfz, fun hfx ↦ hxE (hfx ▸ hfz)⟩
      have htpos : 1 ≤ t := hFx_card ▸ card_pos.mpr ⟨D, hDmem⟩
      have hγ'_card_le : γ'.card ≤ t := by
        calc γ'.card ≤ (rest.image f).card + 1 := card_insert_le _ _
          _ ≤ rest.card + 1 := Nat.add_le_add_right card_image_le 1
          _ = t := by rw [card_erase_of_mem hDmem, hFx_card]; omega
      have hγ_Tr : F.IsTransversal (insert x γ') := by
        rw [isTransversal_iff]
        refine ⟨insert_subset (F.clauses_subset C hC hxC)
          (hγ'_sub.trans (by rw [restrict_vars]; exact sdiff_subset)), fun E hE ↦ ?_⟩
        by_cases hxE : x ∈ E
        · exact ⟨x, mem_insert_self x γ', hxE⟩
        · by_cases hED : E = D
          · subst hED
            exact ⟨y, mem_insert_of_mem (mem_insert_self y _), hyD⟩
          · have hEr : E ∈ rest := mem_erase.mpr ⟨hED, mem_filter.mpr ⟨hE, hxE⟩⟩
            have hfz : f E ∈ E := by
              simp only [f, hEr, ↓reduceDIte]
              exact (hpick E hEr).choose_spec.1
            exact ⟨f E, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem f hEr)), hfz⟩
      have hxnot : x ∉ γ' := fun hxγ' ↦ by
        have := hγ'_sub hxγ'
        rw [restrict_vars, union_empty, mem_sdiff, mem_singleton] at this
        exact this.2 rfl
      have hcard_eq : (insert x γ').card = t + 1 := by
        have hle := ht.le_card hγ_Tr
        rw [card_insert_of_notMem hxnot] at hle ⊢
        omega
      have hmem : insert x γ' ∈ F.transversals (t + 1) :=
        mem_transversals.mpr ⟨hγ_Tr, hcard_eq⟩
      exact hyx ((hclause_props C hC).2.2 (insert x γ') hmem y hyC x hxC
        (mem_insert_of_mem (mem_insert_self y _)) (mem_insert_self x _))
    -- Show `C` is the ONLY clause containing `x`.
    have hC_only : ∀ E ∈ F.clauses, x ∈ E → E = C := by
      intro E hE hxE
      by_contra hEC
      have hnot_sub : ¬ C ⊆ E := fun hsub ↦
        hEC (eq_of_subset_of_card_le hsub (by rw [huni.card_eq hE, hCcard])).symm
      rw [subset_iff] at hnot_sub
      push Not at hnot_sub
      obtain ⟨y, hyC, hyE⟩ := hnot_sub
      have hyV : ({y} : Finset α) ⊆ F.vars := singleton_subset_iff.mpr (F.clauses_subset C hC hyC)
      have hFy_clauses : (F.restrict {y} ∅).clauses = F.clauses.filter (fun D ↦ y ∉ D) := by
        ext D; simp [mem_restrict_clauses]
      have hFy_ih := ih (restrict_isKCNF hk {y} ∅)
        (by simpa using restrict_isThreshold ht (T₁ := {y}) (T₀ := ∅) hyV)
        ((hclause_props C hC).2.1 y hyC)
      rw [hFy_clauses] at hFy_ih
      have hsub_y : insert E (F.clauses.filter (fun D ↦ x ∉ D)) ⊆
          F.clauses.filter (fun D ↦ y ∉ D) := by
        intro D hD
        rcases mem_insert.mp hD with rfl | hDx
        · exact mem_filter.mpr ⟨hE, hyE⟩
        · rw [mem_filter] at hDx ⊢
          exact ⟨hDx.1, fun hyD ↦ Finset.disjoint_left.mp (hD_disj_C D hDx.1 hDx.2) hyD hyC⟩
      have hE_not : E ∉ F.clauses.filter (fun D ↦ x ∉ D) := by simp [hxE]
      have hle := card_le_card hsub_y
      rw [card_insert_of_notMem hE_not, hFx_card, hFy_ih.1] at hle
      omega
    have hclauses_eq : F.clauses = insert C (F.clauses.filter (fun D ↦ x ∉ D)) := by
      ext E
      simp only [mem_insert, mem_filter]
      constructor
      · intro hE
        by_cases hxE : x ∈ E
        · exact Or.inl (hC_only E hE hxE)
        · exact Or.inr ⟨hE, hxE⟩
      · rintro (rfl | ⟨hE, -⟩) <;> assumption
    have hCnot : C ∉ F.clauses.filter (fun D ↦ x ∉ D) := by simp [hxC]
    refine ⟨by rw [hclauses_eq, card_insert_of_notMem hCnot, hFx_card], huni, ?_⟩
    intro D₁ hD₁ D₂ hD₂ hne
    rw [mem_coe, hclauses_eq, mem_insert] at hD₁ hD₂
    rcases hD₁ with rfl | h1 <;> rcases hD₂ with rfl | h2
    · exact (hne rfl).elim
    · rw [mem_filter] at h2
      exact (hD_disj_C D₂ h2.1 h2.2).symm
    · rw [mem_filter] at h1
      exact hD_disj_C D₁ h1.1 h1.2
    · exact hFx_pd h1 h2 hne

/-- The `l`-fold disjoint copy construction `l · F` over `Fin l × α`. -/
def repDisjointSum [DecidableEq α] (l : ℕ) (F : MonotoneCNF α) : MonotoneCNF (Fin l × α) where
  vars := (Finset.univ : Finset (Fin l)) ×ˢ F.vars
  clauses := (Finset.univ : Finset (Fin l)).biUnion fun i ↦
    F.clauses.image (Finset.image (fun x ↦ (i, x)))
  clauses_subset := by
    intro D hD
    obtain ⟨i, -, hDi⟩ := mem_biUnion.mp hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hDi
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ i, F.clauses_subset C hC hx⟩

/-- Number of variables of `repDisjointSum l F`. -/
theorem repDisjointSum_vars_card [DecidableEq α] (l : ℕ) (F : MonotoneCNF α) :
    (repDisjointSum l F).vars.card = l * F.vars.card := by
  simp [repDisjointSum, card_product]

/-- `repDisjointSum` preserves `IsUniform`. -/
theorem repDisjointSum_isUniform [DecidableEq α] (l : ℕ) {F : MonotoneCNF α} {k : ℕ}
    (hu : F.IsUniform k) : (repDisjointSum l F).IsUniform k := by
  rw [isUniform_iff]
  intro D hD
  obtain ⟨i, -, hDi⟩ := mem_biUnion.mp hD
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hDi
  rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  exact hu.card_eq hC

/-- `repDisjointSum l F` is `(l * t)`-threshold when `F` is `t`-threshold. -/
theorem repDisjointSum_isThreshold [DecidableEq α] (l : ℕ) {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) : (repDisjointSum l F).IsThreshold (l * t) := by
  rw [isThreshold_iff]
  intro T hT
  let slice : Fin l → Finset α := fun i ↦ F.vars.filter fun x ↦ (i, x) ∈ T
  have hslice_Tr : ∀ i : Fin l, F.IsTransversal (slice i) := by
    intro i
    rw [isTransversal_iff]
    refine ⟨filter_subset _ _, fun C hC ↦ ?_⟩
    have hmem : C.image (fun x ↦ (i, x)) ∈ (repDisjointSum l F).clauses :=
      mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ hC⟩
    obtain ⟨p, hpT, hpC⟩ := hT.hits hmem
    obtain ⟨x, hxC, rfl⟩ := mem_image.mp hpC
    exact ⟨x, mem_filter.mpr ⟨F.clauses_subset C hC hxC, hpT⟩, hxC⟩
  have hsub : (Finset.univ : Finset (Fin l)).biUnion
      (fun i ↦ (slice i).image (fun x ↦ (i, x))) ⊆ T := by
    intro p hp
    obtain ⟨i, -, hpi⟩ := mem_biUnion.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hpi
    exact (mem_filter.mp hx).2
  have hpd : ((Finset.univ : Finset (Fin l)) : Set (Fin l)).PairwiseDisjoint
      (fun i ↦ (slice i).image (fun x ↦ (i, x))) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.mp h1
    obtain ⟨y, -, heq⟩ := mem_image.mp h2
    exact hij (Prod.mk.inj heq).1.symm
  calc l * t = ∑ _i : Fin l, t := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin l, (slice i).card := sum_le_sum fun i _ ↦ ht.le_card (hslice_Tr i)
    _ = ∑ i : Fin l, ((slice i).image (fun x ↦ (i, x))).card := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    _ = ((Finset.univ : Finset (Fin l)).biUnion (fun i ↦ (slice i).image (fun x ↦ (i, x)))).card :=
        (card_biUnion hpd).symm
    _ ≤ T.card := card_le_card hsub

/-- Multiplicativity of minimum transversal counts under `repDisjointSum`:
`θ_{l * t}(l · F) = θ_t(F) ^ l`. -/
theorem repDisjointSum_numTransversals [DecidableEq α] (l : ℕ) {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) :
    (repDisjointSum l F).numTransversals (l * t) = (F.numTransversals t) ^ l := by
  rw [numTransversals_eq_card_transversals, numTransversals_eq_card_transversals]
  have hpow : (F.transversals t).card ^ l =
      (Fintype.piFinset (fun _ : Fin l ↦ F.transversals t)).card := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  rw [hpow]
  refine Finset.card_nbij'
    (fun T i ↦ F.vars.filter fun x ↦ (i, x) ∈ T)
    (fun f ↦ (Finset.univ : Finset (Fin l)).biUnion fun i ↦ (f i).image fun x ↦ (i, x))
    ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_transversals, Fintype.mem_piFinset] at hT ⊢
    obtain ⟨hTr, hcard⟩ := hT
    let slice : Fin l → Finset α := fun i ↦ F.vars.filter fun x ↦ (i, x) ∈ T
    have hslice_Tr : ∀ i : Fin l, F.IsTransversal (slice i) := by
      intro i
      rw [isTransversal_iff]
      refine ⟨filter_subset _ _, fun C hC ↦ ?_⟩
      have hmem : C.image (fun x ↦ (i, x)) ∈ (repDisjointSum l F).clauses :=
        mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ hC⟩
      obtain ⟨p, hpT, hpC⟩ := hTr.hits hmem
      obtain ⟨x, hxC, rfl⟩ := mem_image.mp hpC
      exact ⟨x, mem_filter.mpr ⟨F.clauses_subset C hC hxC, hpT⟩, hxC⟩
    have hpd : ((Finset.univ : Finset (Fin l)) : Set (Fin l)).PairwiseDisjoint
        (fun i ↦ (slice i).image (fun x ↦ (i, x))) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨x, -, rfl⟩ := mem_image.mp h1
      obtain ⟨y, -, heq⟩ := mem_image.mp h2
      exact hij (Prod.mk.inj heq).1.symm
    have hTeq : (Finset.univ : Finset (Fin l)).biUnion
        (fun i ↦ (slice i).image (fun x ↦ (i, x))) = T := by
      ext ⟨i, x⟩
      simp only [slice, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨j, y, ⟨-, hyT⟩, rfl, rfl⟩; exact hyT
      · intro hix
        have hv := hTr.subset_vars hix
        rw [repDisjointSum, mem_product] at hv
        exact ⟨i, x, ⟨hv.2, hix⟩, rfl, rfl⟩
    have hsum : ∑ i : Fin l, (slice i).card = ∑ _i : Fin l, t := by
      calc ∑ i : Fin l, (slice i).card
          = ∑ i : Fin l, ((slice i).image (fun x ↦ (i, x))).card :=
            sum_congr rfl fun i _ ↦ (card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)).symm
        _ = ((Finset.univ : Finset (Fin l)).biUnion
              (fun i ↦ (slice i).image (fun x ↦ (i, x)))).card := (card_biUnion hpd).symm
        _ = T.card := by rw [hTeq]
        _ = l * t := hcard
        _ = ∑ _i : Fin l, t := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    intro i
    refine ⟨hslice_Tr i, ?_⟩
    by_contra hne
    have hgt : t < (slice i).card := lt_of_le_of_ne (ht.le_card (hslice_Tr i)) (Ne.symm hne)
    have hlt := sum_lt_sum (fun j _ ↦ ht.le_card (hslice_Tr j)) ⟨i, mem_univ i, hgt⟩
    omega
  · intro f hf
    simp only [mem_coe, Fintype.mem_piFinset, mem_transversals] at hf ⊢
    have hpd : ((Finset.univ : Finset (Fin l)) : Set (Fin l)).PairwiseDisjoint
        (fun i ↦ (f i).image (fun x ↦ (i, x))) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨x, -, rfl⟩ := mem_image.mp h1
      obtain ⟨y, -, heq⟩ := mem_image.mp h2
      exact hij (Prod.mk.inj heq).1.symm
    refine ⟨?_, ?_⟩
    · rw [isTransversal_iff]
      refine ⟨?_, fun D hD ↦ ?_⟩
      · intro p hp
        obtain ⟨i, -, hpi⟩ := mem_biUnion.mp hp
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hpi
        exact mem_product.mpr ⟨mem_univ i, (hf i).1.subset_vars hx⟩
      · obtain ⟨i, -, hDi⟩ := mem_biUnion.mp hD
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hDi
        obtain ⟨x, hx, hxC⟩ := (hf i).1.hits hC
        exact ⟨(i, x), mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ hx⟩,
          mem_image_of_mem _ hxC⟩
    · rw [card_biUnion hpd]
      calc ∑ i : Fin l, ((f i).image (fun x ↦ (i, x))).card
          = ∑ i : Fin l, (f i).card :=
            sum_congr rfl fun i _ ↦ card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
        _ = ∑ _i : Fin l, t := sum_congr rfl fun i _ ↦ (hf i).2
        _ = l * t := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro T hT
    simp only [mem_coe, mem_transversals] at hT
    ext ⟨i, x⟩
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨j, y, ⟨-, hyT⟩, rfl, rfl⟩; exact hyT
    · intro hix
      have hv := hT.1.subset_vars hix
      rw [repDisjointSum, mem_product] at hv
      exact ⟨i, x, ⟨hv.2, hix⟩, rfl, rfl⟩
  · intro f hf
    simp only [mem_coe, Fintype.mem_piFinset, mem_transversals] at hf
    funext i
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨-, j, y, hy, rfl, rfl⟩; exact hy
    · intro hx; exact ⟨(hf i).1.subset_vars hx, i, x, hx, rfl, rfl⟩

/-- `𝕊_{n, t}^k = t · 𝕂_k^k` on `Fin n` (for `t * k ≤ n`), with `t` disjoint `k`-clauses and
`n - t * k` unused isolated variables (`Constructions/cons0a.tex:180-187`). -/
def disjointCliques (n t k : ℕ) (h : t * k ≤ n) : MonotoneCNF (Fin n) where
  vars := Finset.univ
  clauses := (Finset.univ : Finset (Fin t)).image fun i ↦
    (Finset.univ : Finset (Fin k)).image fun j ↦
      ⟨i.val * k + j.val, by
        have hi : i.val + 1 ≤ t := i.isLt
        have hj : j.val < k := j.isLt
        have hmul : (i.val + 1) * k ≤ t * k := Nat.mul_le_mul_right k hi
        nlinarith⟩
  clauses_subset := fun _ _ ↦ subset_univ _

/-- Exact properties of `𝕊_{n, t}^k` and `Θ(n, t, k) = k ^ t` for `1 ≤ k` and `t * k ≤ n`
(`Constructions/cons0a.tex:184-187`). -/
theorem disjointCliques_isExtremal {n t k : ℕ} (hk : 1 ≤ k) (h : t * k ≤ n) :
    (disjointCliques n t k h).IsUniform k ∧
      (disjointCliques n t k h).IsThreshold t ∧
      (disjointCliques n t k h).numTransversals t = k ^ t ∧
      (disjointCliques n t k h).IsExtremal t k ∧
      maxTransversals n t k = k ^ t := by
  let emb : Fin t × Fin k → Fin n := fun p ↦
    ⟨p.1.val * k + p.2.val, by
      have hi : p.1.val + 1 ≤ t := p.1.isLt
      have hj : p.2.val < k := p.2.isLt
      have hmul : (p.1.val + 1) * k ≤ t * k := Nat.mul_le_mul_right k hi
      nlinarith⟩
  have hemb_inj : Function.Injective emb := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hval : i₁.val * k + j₁.val = i₂.val * k + j₂.val := congrArg Fin.val hEq
    have hdiv : i₁.val = i₂.val := by
      have h1 : (i₁.val * k + j₁.val) / k = i₁.val := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₁.isLt, add_zero]
      have h2 : (i₂.val * k + j₂.val) / k = i₂.val := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₂.isLt, add_zero]
      rw [← h1, ← h2, hval]
    have hmod : j₁.val = j₂.val := by
      rw [hdiv] at hval; omega
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  let base := repDisjointSum t (cliqueCNF k k)
  have hbase_uni : base.IsUniform k := repDisjointSum_isUniform t (cliqueCNF_isUniform k k)
  have hbase_t : base.IsThreshold t := by
    have ht1 : (cliqueCNF k k).IsThreshold 1 := by
      simpa [Nat.sub_self] using cliqueCNF_isThreshold hk le_rfl
    simpa [mul_one] using repDisjointSum_isThreshold t ht1
  have hbase_num : base.numTransversals t = k ^ t := by
    have ht1 : (cliqueCNF k k).IsThreshold 1 := by
      simpa [Nat.sub_self] using cliqueCNF_isThreshold hk le_rfl
    have h1 : (cliqueCNF k k).numTransversals 1 = k := by
      simpa [Nat.sub_self, Nat.choose_one_right] using cliqueCNF_numTransversals hk le_rfl
    simpa [mul_one, h1] using repDisjointSum_numTransversals t ht1
  have hclauses_eq : (disjointCliques n t k h).clauses = (base.map emb).clauses := by
    ext D
    rw [map_clauses]
    simp only [disjointCliques, base, repDisjointSum, cliqueCNF, mem_image,
      mem_biUnion, mem_univ, true_and, mem_powersetCard]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(Finset.univ : Finset (Fin k)).image (fun j ↦ (i, j)), ?_, ?_⟩
      · exact ⟨i, Finset.univ, ⟨subset_univ _, by simp⟩, rfl⟩
      · ext x; simp [emb]
    · rintro ⟨C, ⟨i, C₀, ⟨-, hC₀⟩, rfl⟩, rfl⟩
      have hC₀u : C₀ = Finset.univ := eq_univ_of_card C₀ (by simpa using hC₀)
      subst hC₀u
      exact ⟨i, by ext x; simp [emb]⟩
  have huni : (disjointCliques n t k h).IsUniform k := by
    rw [isUniform_iff]
    intro D hD
    rw [hclauses_eq] at hD
    exact (map_isUniform hbase_uni hemb_inj.injOn).card_eq hD
  have htS : (disjointCliques n t k h).IsThreshold t := by
    rw [isThreshold_iff]
    intro T hT
    have hmap_t : (base.map emb).IsThreshold t := map_isThreshold hbase_t hemb_inj.injOn
    have hT' : (base.map emb).IsTransversal (T ∩ (base.map emb).vars) := by
      rw [isTransversal_iff]
      refine ⟨inter_subset_right, fun D hD ↦ ?_⟩
      obtain ⟨x, hxT, hxD⟩ := hT.hits (hclauses_eq.symm ▸ hD)
      exact ⟨x, mem_inter.mpr ⟨hxT, (base.map emb).clauses_subset D hD hxD⟩, hxD⟩
    exact (hmap_t.le_card hT').trans (card_le_card inter_subset_left)
  have hnumS : (disjointCliques n t k h).numTransversals t = k ^ t := by
    apply le_antisymm (numTransversals_le_pow_of_isThreshold huni.isKCNF htS)
    have hle : (base.map emb).numTransversals t ≤ (disjointCliques n t k h).numTransversals t := by
      rw [numTransversals_eq_card_transversals, numTransversals_eq_card_transversals]
      refine card_le_card fun T hT ↦ ?_
      rw [mem_transversals] at hT ⊢
      refine ⟨?_, hT.2⟩
      rw [isTransversal_iff]
      exact ⟨subset_univ T, fun D hD ↦ hT.1.hits (hclauses_eq ▸ hD)⟩
    rw [map_numTransversals hemb_inj.injOn t, hbase_num] at hle
    exact hle
  have hdv : (disjointCliques n t k h).vars.card = n := by simp [disjointCliques]
  have hmax : maxTransversals n t k = k ^ t := by
    apply le_antisymm
    · obtain ⟨G, -, hGk, hGt, hGnum⟩ := exists_extremal_fin n t k
      rw [← hGnum]
      exact numTransversals_le_pow_of_isThreshold hGk hGt
    · have hle := numTransversals_le_maxTransversals huni.isKCNF htS
      rwa [hdv, hnumS] at hle
  refine ⟨huni, htS, hnumS, ?_, hmax⟩
  rw [isExtremal_iff]
  exact ⟨huni.isKCNF, htS, by rw [hdv, hnumS, hmax]⟩

/-! ### General Construction `ℙ_{s,t}^3` (`Constructions/cons0a.tex:227-325`) -/

/-- **Remark (`Constructions/cons0a.tex:299-301`)**: `𝕂_3^3 + 𝕋_6^3` and `𝕂_4^3 + 𝕋_5^3` have the
same number of variables (`9`), threshold (`4`), and minimum-size transversals (`42`). -/
theorem remark_replace_clique33_turan63 :
    ((cliqueCNF 3 3).disjointSum turan63).vars.card = 9 ∧
    ((cliqueCNF 4 3).disjointSum turan53).vars.card = 9 ∧
    ((cliqueCNF 3 3).disjointSum turan63).numTransversals 4 =
      ((cliqueCNF 4 3).disjointSum turan53).numTransversals 4 ∧
    ((cliqueCNF 3 3).disjointSum turan63).numTransversals 4 = 42 := by
  have hK3t : (cliqueCNF 3 3).IsThreshold 1 := by
    simpa using cliqueCNF_isThreshold (l := 3) (r := 3) (by omega) le_rfl
  have hK3n : (cliqueCNF 3 3).numTransversals 1 = 3 := by
    simpa using cliqueCNF_numTransversals (l := 3) (r := 3) (by omega) le_rfl
  have hK4t : (cliqueCNF 4 3).IsThreshold 2 := by
    simpa using cliqueCNF_isThreshold (l := 4) (r := 3) (by omega) (by omega)
  have hK4n : (cliqueCNF 4 3).numTransversals 2 = 6 := by
    have h := cliqueCNF_numTransversals (l := 4) (r := 3) (by omega) (by omega)
    have h42 : Nat.choose 4 2 = 6 := by decide
    simpa [h42] using h
  have hT5 := turan53_properties
  have hT6 := turan63_properties
  have h1 : ((cliqueCNF 3 3).disjointSum turan63).numTransversals (1 + 3) = 3 * 14 := by
    rw [disjointSum_numTransversals hK3t hT6.2.2.2.1, hK3n, hT6.2.2.2.2.2]
  have h2 : ((cliqueCNF 4 3).disjointSum turan53).numTransversals (2 + 2) = 6 * 7 := by
    rw [disjointSum_numTransversals hK4t hT5.2.2.2.1, hK4n, hT5.2.2.2.2.2]
  refine ⟨by rw [disjointSum_vars_card, cliqueCNF_numVars, hT6.1],
    by rw [disjointSum_vars_card, cliqueCNF_numVars, hT5.1], ?_, ?_⟩
  · simpa using h1.trans h2.symm
  · simpa using h1

/-- Construction of a `t`-threshold `3`-uniform monotone CNF `ℙ_{s,t}^3` on `n = 3t - s` variables
achieving the exact count of `fact:cons` (`Constructions/cons0a.tex:231-295`), for all valid
parameters: either `s ≤ 0`, or `1 ≤ s ≤ t` with `2 ≤ t`. -/
theorem exists_constP3 {s : ℤ} {t : ℕ} (hs : s ≤ (t : ℤ)) (hvalid : s ≤ 0 ∨ 2 ≤ t) :
    ∃ (α : Type) (_ : DecidableEq α) (P : MonotoneCNF α),
      P.vars.card = (3 * (t : ℤ) - s).toNat ∧
      P.IsUniform 3 ∧ P.IsThreshold t ∧
      (P.numTransversals t : ℚ) =
        if s ≤ 0 then (3 : ℚ) ^ t else phiBound .zero s (t : ℤ) := by
  have hK3u : (cliqueCNF 3 3).IsUniform 3 := cliqueCNF_isUniform 3 3
  have hK3t : (cliqueCNF 3 3).IsThreshold 1 := by
    simpa using cliqueCNF_isThreshold (l := 3) (r := 3) (by omega) le_rfl
  have hK3n : (cliqueCNF 3 3).numTransversals 1 = 3 := by
    simpa using cliqueCNF_numTransversals (l := 3) (r := 3) (by omega) le_rfl
  have hK4u : (cliqueCNF 4 3).IsUniform 3 := cliqueCNF_isUniform 4 3
  have hK4t : (cliqueCNF 4 3).IsThreshold 2 := by
    simpa using cliqueCNF_isThreshold (l := 4) (r := 3) (by omega) (by omega)
  have hK4n : (cliqueCNF 4 3).numTransversals 2 = 6 := by
    have h := cliqueCNF_numTransversals (l := 4) (r := 3) (by omega) (by omega)
    have h42 : Nat.choose 4 2 = 6 := by decide
    simpa [h42] using h
  by_cases hs0 : s ≤ 0
  · -- Case `s ≤ 0`: `t · 𝕂_3^3` on `n = 3t - s ≥ 3t` variables.
    have hle : t * 3 ≤ (3 * (t : ℤ) - s).toNat := by omega
    have hD := disjointCliques_isExtremal (n := (3 * (t : ℤ) - s).toNat) (t := t) (k := 3)
      (by omega) hle
    refine ⟨Fin (3 * (t : ℤ) - s).toNat, inferInstance, disjointCliques _ t 3 hle,
      by simp [disjointCliques], hD.1, hD.2.1, ?_⟩
    simp [hs0, hD.2.2.1]
  · push Not at hs0
    have ht2 : 2 ≤ t := hvalid.resolve_left (by omega)
    lift s to ℕ using (by omega : 0 ≤ s) with sN
    have hsN_pos : 1 ≤ sN := by omega
    have hsN_le : sN ≤ t := by omega
    by_cases hs1 : sN = 1
    · -- Case `s = 1, t ≥ 2`: `(t - 2) · 𝕂_3^3 + 𝕋_5^3`.
      subst hs1
      let P := (repDisjointSum (t - 2) (cliqueCNF 3 3)).disjointSum turan53
      have hT5 := turan53_properties
      have hvars : P.vars.card = (3 * (t : ℤ) - (1 : ℕ)).toNat := by
        rw [disjointSum_vars_card, repDisjointSum_vars_card, cliqueCNF_numVars, hT5.1]
        omega
      have huni : P.IsUniform 3 :=
        disjointSum_isUniform (repDisjointSum_isUniform _ hK3u) hT5.2.2.1
      have hth : P.IsThreshold t := by
        have h := disjointSum_isThreshold (repDisjointSum_isThreshold (t - 2) hK3t) hT5.2.2.2.1
        have heq : (t - 2) * 1 + 2 = t := by omega
        rwa [heq] at h
      have hnum : P.numTransversals t = 3 ^ (t - 2) * 7 := by
        have h := disjointSum_numTransversals (repDisjointSum_isThreshold (t - 2) hK3t) hT5.2.2.2.1
        rw [repDisjointSum_numTransversals (t - 2) hK3t, hK3n, hT5.2.2.2.2.2] at h
        have heq : (t - 2) * 1 + 2 = t := by omega
        rwa [heq] at h
      refine ⟨_, inferInstance, P, hvars, huni, hth, ?_⟩
      simp only [Nat.cast_one, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte, hnum]
      rw [phiBound_of_odd .zero (by decide)]
      have hdiv : (1 : ℤ) / 2 = 0 := rfl
      rw [phiCoeff_zero_false, hdiv, zpow_zero, mul_one, zpow_natCast]
      have hpow : (3 : ℚ) ^ t = (3 : ℚ) ^ (t - 2) * 9 := by
        have : t = (t - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        norm_num
      push_cast
      rw [hpow]
      ring
    · by_cases heven : sN % 2 = 0
      · -- Case `s` even, `2 ≤ s ≤ t`: `(t - s) · 𝕂_3^3 + (s / 2) · 𝕂_4^3`.
        let P := (repDisjointSum (t - sN) (cliqueCNF 3 3)).disjointSum
          (repDisjointSum (sN / 2) (cliqueCNF 4 3))
        have hvars : P.vars.card = (3 * (t : ℤ) - (sN : ℤ)).toNat := by
          rw [disjointSum_vars_card, repDisjointSum_vars_card, repDisjointSum_vars_card,
            cliqueCNF_numVars, cliqueCNF_numVars]
          omega
        have huni : P.IsUniform 3 :=
          disjointSum_isUniform (repDisjointSum_isUniform _ hK3u) (repDisjointSum_isUniform _ hK4u)
        have hth : P.IsThreshold t := by
          have h := disjointSum_isThreshold (repDisjointSum_isThreshold (t - sN) hK3t)
            (repDisjointSum_isThreshold (sN / 2) hK4t)
          have heq : (t - sN) * 1 + (sN / 2) * 2 = t := by omega
          rwa [heq] at h
        have hnum : P.numTransversals t = 3 ^ (t - sN) * 6 ^ (sN / 2) := by
          have h := disjointSum_numTransversals (repDisjointSum_isThreshold (t - sN) hK3t)
            (repDisjointSum_isThreshold (sN / 2) hK4t)
          rw [repDisjointSum_numTransversals (t - sN) hK3t,
            repDisjointSum_numTransversals (sN / 2) hK4t, hK3n, hK4n] at h
          have heq : (t - sN) * 1 + (sN / 2) * 2 = t := by omega
          rwa [heq] at h
        refine ⟨_, inferInstance, P, hvars, huni, hth, ?_⟩
        simp only [show ¬ ((sN : ℤ) ≤ 0) by omega, ↓reduceIte, hnum]
        rw [phiBound_of_even .zero (by omega)]
        have hdiv : (sN : ℤ) / 2 = ((sN / 2 : ℕ) : ℤ) := by omega
        rw [phiCoeff_zero_true, hdiv, zpow_natCast, zpow_natCast, one_mul]
        have h6 : (6 : ℚ) = 2 * 3 := by norm_num
        have h3t : (3 : ℚ) ^ t = (3 : ℚ) ^ (t - sN) * (3 : ℚ) ^ (sN / 2) * (3 : ℚ) ^ (sN / 2) := by
          have ht_eq : t = (t - sN) + (sN / 2) + (sN / 2) := by omega
          conv_lhs => rw [ht_eq, pow_add, pow_add]
        push_cast
        rw [h6, mul_pow, div_pow, h3t]
        have h3ne : (3 : ℚ) ^ (sN / 2) ≠ 0 := by positivity
        field_simp [h3ne]
      · -- Case `s` odd, `3 ≤ s ≤ t`: `(t - s) · 𝕂_3^3 + ((s - 3) / 2) · 𝕂_4^3 + 𝕋_6^3`.
        have hs3 : 3 ≤ sN := by omega
        let P := ((repDisjointSum (t - sN) (cliqueCNF 3 3)).disjointSum
          (repDisjointSum ((sN - 3) / 2) (cliqueCNF 4 3))).disjointSum turan63
        have hT6 := turan63_properties
        have hvars : P.vars.card = (3 * (t : ℤ) - (sN : ℤ)).toNat := by
          rw [disjointSum_vars_card, disjointSum_vars_card, repDisjointSum_vars_card,
            repDisjointSum_vars_card, cliqueCNF_numVars, cliqueCNF_numVars, hT6.1]
          omega
        have huni : P.IsUniform 3 :=
          disjointSum_isUniform
            (disjointSum_isUniform (repDisjointSum_isUniform _ hK3u)
              (repDisjointSum_isUniform _ hK4u)) hT6.2.2.1
        have hth1 := disjointSum_isThreshold (repDisjointSum_isThreshold (t - sN) hK3t)
          (repDisjointSum_isThreshold ((sN - 3) / 2) hK4t)
        have hth : P.IsThreshold t := by
          have h := disjointSum_isThreshold hth1 hT6.2.2.2.1
          have heq : (t - sN) * 1 + ((sN - 3) / 2) * 2 + 3 = t := by omega
          rwa [heq] at h
        have hnum : P.numTransversals t = 3 ^ (t - sN) * 6 ^ ((sN - 3) / 2) * 14 := by
          have h := disjointSum_numTransversals hth1 hT6.2.2.2.1
          rw [disjointSum_numTransversals (repDisjointSum_isThreshold (t - sN) hK3t)
            (repDisjointSum_isThreshold ((sN - 3) / 2) hK4t),
            repDisjointSum_numTransversals (t - sN) hK3t,
            repDisjointSum_numTransversals ((sN - 3) / 2) hK4t, hK3n, hK4n, hT6.2.2.2.2.2] at h
          have heq : (t - sN) * 1 + ((sN - 3) / 2) * 2 + 3 = t := by omega
          rwa [heq] at h
        refine ⟨_, inferInstance, P, hvars, huni, hth, ?_⟩
        simp only [show ¬ ((sN : ℤ) ≤ 0) by omega, ↓reduceIte, hnum]
        rw [phiBound_of_odd .zero (by omega)]
        have hdiv : (sN : ℤ) / 2 = (((sN - 3) / 2 + 1 : ℕ) : ℤ) := by omega
        rw [phiCoeff_zero_false, hdiv, zpow_natCast, zpow_natCast]
        have h6 : (6 : ℚ) = 2 * 3 := by norm_num
        have h3t : (3 : ℚ) ^ t =
            (3 : ℚ) ^ (t - sN) * (3 : ℚ) ^ ((sN - 3) / 2) * (3 : ℚ) ^ ((sN - 3) / 2) * 27 := by
          have ht_eq : t = (t - sN) + ((sN - 3) / 2) + ((sN - 3) / 2) + 3 := by omega
          conv_lhs => rw [ht_eq, pow_add, pow_add, pow_add]
          norm_num
        push_cast
        rw [h6, mul_pow, div_pow, pow_succ, pow_succ, h3t]
        have h3ne : (3 : ℚ) ^ ((sN - 3) / 2) ≠ 0 := by positivity
        field_simp [h3ne]
        ring

/-- **Formalization Note counterexample (`Constructions/cons0a.tex:235, 292, 316`)**:
At `s = 1, t = 1` (`n = 3(1) - 1 = 2`), `Φ_0(1, 1) = Θ(2, 1, 3) = 2 < 7 / 3 = (7 / 9) · 3^1`,
so the odd-`s` lower bound in Theorem (`cons0a.tex:305-319`) requires `2 ≤ t`. -/
theorem counterexample_phi0_lower_bound_one_one :
    phiMax .zero 1 1 = 2 ∧ (phiMax .zero 1 1 : ℚ) < phiBound .zero 1 1 := by
  have h2 : phiMax .zero 1 1 = 2 := by
    rw [phiMax_zero_eq_maxTransversals]
    have h := (allClausesOfSize_isExtremal (n := 2) (k := 3) (i := 2) (by omega) (by omega)
      (by omega)).2
    simpa using h
  refine ⟨h2, ?_⟩
  rw [h2, phiBound_of_odd .zero (by decide)]
  norm_num

/-- **Theorem (`Constructions/cons0a.tex:305-319`, sharply repaired with `2 ≤ t` on `1 ≤ s ≤ t`)**:
Exact values and lower bounds for `Φ_0(s, t)`. -/
theorem phiMax_zero_lower_bound_theorem :
    (∀ (s : ℤ) (t : ℕ), s ≤ 0 → phiMax .zero s t = 3 ^ t) ∧
    (∀ (s : ℤ) (t : ℕ), 1 ≤ t → 2 * (t : ℤ) - 2 ≤ s → s ≤ 2 * (t : ℤ) →
      phiMax .zero s t = (3 * (t : ℤ) - s).toNat.choose t) ∧
    (∀ (s : ℤ) (t : ℕ), 1 ≤ s → s ≤ (t : ℤ) → 2 ≤ t →
      phiBound .zero s (t : ℤ) ≤ (phiMax .zero s t : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hs
    rw [phiMax_zero_eq_maxTransversals]
    exact (disjointCliques_isExtremal (n := (3 * (t : ℤ) - s).toNat) (t := t) (k := 3)
      (by omega) (by omega)).2.2.2.2
  · intro s t ht1 hs1 hs2
    rw [phiMax_zero_eq_maxTransversals]
    let n := (3 * (t : ℤ) - s).toNat
    let i := t + 3 - n
    have hn_ge : t ≤ n := by omega
    have hn_le : n ≤ t + 2 := by omega
    have hi1 : 1 ≤ i := by omega
    have hik : i ≤ 3 := by omega
    have hni : 3 - i + 1 ≤ n := by omega
    have hteq : n + i - 3 = t := by omega
    have h := (allClausesOfSize_isExtremal (n := n) (k := 3) (i := i) hi1 hik hni).2
    simpa [hteq] using h
  · intro s t hs1 hst ht2
    rw [phiMax_zero_eq_maxTransversals]
    obtain ⟨α, hdec, P, hvars, huni, hth, hnum⟩ := exists_constP3 hst (Or.inr ht2)
    have hsnot : ¬ (s ≤ 0) := by omega
    simp only [hsnot, ↓reduceIte] at hnum
    have hle := numTransversals_le_maxTransversals huni.isKCNF hth
    rw [hvars] at hle
    have hleQ : (P.numTransversals t : ℚ) ≤
        (maxTransversals (3 * (t : ℤ) - s).toNat t 3 : ℚ) := by
      exact_mod_cast hle
    linarith

end Papers.arxiv_2601_04072
