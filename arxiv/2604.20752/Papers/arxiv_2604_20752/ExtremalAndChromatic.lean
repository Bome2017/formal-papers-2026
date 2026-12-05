module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2604_20752.Basic
public import Papers.arxiv_2604_20752.BasicGraphClasses
public import Papers.arxiv_2604_20752.PowerOfPathsAndCycles

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Extremal Size Bounds and Chromatic Number Comparisons

This module formalizes Section 4 (`sec:min-max`, lines 759–938) of Csilla Bujtás, Magda
Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"*
(`arXiv:2604.20752`), establishing the maximum and minimum number of edges of an `n`-vertex graph
with majority $C$-chromatic number `k`, the independence of $\chi(G)$ and
$\overline{\chi}_{\geqslant}(G)$, and the sharp upper bound
$\chi(G) + \overline{\chi}_{\geqslant}(G) \le n + 1$.

## Main declarations

- `edgeCountsWithMC`, `edgeCountsWithMC_def`, `edgeCountsWithMC_iff`:
  the set of edge counts of `n`-vertex simple graphs with majority $C$-chromatic number `k`.
- `isGreatest_edgeCountsWithMC_one`: $M(n, 1) = \binom{n}{2}$ for `1 ≤ n`.
- `isGreatest_edgeCountsWithMC_two`: $M(n, 2) = n(n - 2)/2$ for even `n ≥ 2` and
  $(n - 1)(n - 2)/2$ for odd `n ≥ 2` (`thm:M(n,2)`).
- `maxEdgesWithMCFormula`, `maxEdgesWithMCFormula_def`, `isGreatest_edgeCountsWithMC`:
  $M(n, k)$ for all `2 ≤ k ≤ n` (`thm:M(n,k)`).
- `isLeast_edgeCountsWithMC`: $m(n, k) = n - k$ for all `1 ≤ k ≤ n` (`prop:m(n,k)`).
- `exists_chromaticNumber_and_majorityCChromaticNum_eq`,
  `exists_majorityCChromaticNum_sub_chromaticNumber_eq`:
  independent realizability of $(\chi(G), \overline{\chi}_{\geqslant}(G))$ (`prop:chi-mc`) and
  arbitrary integer differences.
- `chromaticNumber_add_majorityCChromaticNum_le`,
  `chromaticNumber_toNat_add_majorityCChromaticNum_le`,
  `chromaticNumber_add_majorityCChromaticNum_sharpness`:
  the sharp bound $\chi(G) + \overline{\chi}_{\geqslant}(G) \le n + 1$ (`thm:chi-mc-n`).

## Source correspondence

Corresponds to Section 4 (lines 759–938) of `arXiv:2604.20752`:
- `edgeCountsWithMC`, `isGreatest_edgeCountsWithMC_one`: Section 4.1 (`subsec:size-order-mc`,
  line 772).
- `isGreatest_edgeCountsWithMC_two`: `thm:M(n,2)` (lines 775–826).
- `maxEdgesWithMCFormula`, `isGreatest_edgeCountsWithMC`: `thm:M(n,k)` (lines 830–893).
- `isLeast_edgeCountsWithMC`: `prop:m(n,k)` (lines 897–904).
- `exists_chromaticNumber_and_majorityCChromaticNum_eq`,
  `exists_majorityCChromaticNum_sub_chromaticNumber_eq`: `prop:chi-mc` (lines 912–923).
- `chromaticNumber_add_majorityCChromaticNum_le`,
  `chromaticNumber_toNat_add_majorityCChromaticNum_le`,
  `chromaticNumber_add_majorityCChromaticNum_sharpness`: `thm:chi-mc-n` (lines 925–937).

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Edge Counts, Graph Helpers, and $M(n, 1)$ -/

section EdgeCountBasics

/-- The set of edge counts `G.edgeFinset.card` of graphs `G : SimpleGraph (Fin n)` satisfying
`majorityCChromaticNum G = k`. -/
def edgeCountsWithMC (n k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ G : SimpleGraph (Fin n),
    let _ := Classical.decRel G.Adj
    majorityCChromaticNum G = k ∧ G.edgeFinset.card = m}

/-- Definitional expansion of `edgeCountsWithMC`. -/
theorem edgeCountsWithMC_def (n k : ℕ) :
    edgeCountsWithMC n k =
      {m : ℕ | ∃ G : SimpleGraph (Fin n),
        let _ := Classical.decRel G.Adj
        majorityCChromaticNum G = k ∧ G.edgeFinset.card = m} :=
  rfl

/-- Membership characterization of `edgeCountsWithMC`. -/
@[simp, grind =]
theorem edgeCountsWithMC_iff {n k m : ℕ} :
    m ∈ edgeCountsWithMC n k ↔
      ∃ G : SimpleGraph (Fin n),
        let _ := Classical.decRel G.Adj
        majorityCChromaticNum G = k ∧ G.edgeFinset.card = m :=
  Iff.rfl

private lemma card_edgeFinset_eq_ncard {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private lemma card_edgeFinset_eq_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (e : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr e.mapEdgeSet

private lemma card_edgeFinset_sum {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet] [Fintype (G ⊕g H).edgeSet] :
    (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card,
    Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := G) (H := H)), Fintype.card_sum]

private lemma mem_edgeCountsWithMC_of_iso {V : Type*} [Fintype V] {n k : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V) [Fintype G.edgeSet]
    (hmc : majorityCChromaticNum G = k) :
    G.edgeFinset.card ∈ edgeCountsWithMC n k := by
  classical
  let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.map eV
  let eG : G ≃g G' := Iso.map eV G
  refine ⟨G', ?_, ?_⟩
  · rw [← Iso.majorityCChromaticNum_eq eG]
    exact hmc
  · convert (card_edgeFinset_eq_of_iso eG).symm

private lemma majorityCChromaticNum_bot_eq_card {V : Type*} [Fintype V] :
    majorityCChromaticNum (⊥ : SimpleGraph V) = Fintype.card V := by
  classical
  apply le_antisymm (majorityCChromaticNum_le_card _)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hmaj : IsMajorityCColoring (⊥ : SimpleGraph V) e := by
    rw [isMajorityCColoring_iff_card]
    intro v
    simp
  exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨e.surjective, hmaj⟩

/-- For `1 ≤ n`, the maximum number of edges of an `n`-vertex graph with majority $C$-chromatic
number `1` is `n.choose 2`. -/
theorem isGreatest_edgeCountsWithMC_one {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (edgeCountsWithMC n 1) (n.choose 2) := by
  refine ⟨?_, ?_⟩
  · classical
    refine ⟨(⊤ : SimpleGraph (Fin n)), majorityCChromaticNum_completeGraph_fin hn, ?_⟩
    convert (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)).trans
      (by rw [Fintype.card_fin])
  · rintro m ⟨G, _, rfl⟩
    let _ := Classical.decRel G.Adj
    rw [card_edgeFinset_eq_ncard]
    calc G.edgeSet.ncard
        = G.edgeFinset.card := (card_edgeFinset_eq_ncard G).symm
      _ ≤ (Fintype.card (Fin n)).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
      _ = n.choose 2 := by rw [Fintype.card_fin]

end EdgeCountBasics

/-! ### Maximum Size for `mc(G) = 2` (`thm:M(n,2)`) -/

section MaxEdgesTwo

private def cocktailPartyGraph (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelCocktailParty (m : ℕ) :
    DecidableRel (cocktailPartyGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

private lemma neighborFinset_cocktailPartyGraph (m : ℕ) (u : Fin m × Bool) :
    (cocktailPartyGraph m).neighborFinset u =
      Finset.univ.filter fun v : Fin m × Bool ↦ v.1 ≠ u.1 := by
  ext v
  rw [SimpleGraph.neighborFinset_def, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact ne_comm

private lemma degree_cocktailPartyGraph {m : ℕ} (hm : 1 ≤ m) (u : Fin m × Bool) :
    (cocktailPartyGraph m).degree u = 2 * m - 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_cocktailPartyGraph]
  have hdisj : Disjoint
      (Finset.univ.filter fun v : Fin m × Bool ↦ v.1 ≠ u.1)
      (Finset.univ.filter fun v : Fin m × Bool ↦ v.1 = u.1) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
  have hunion :
      (Finset.univ.filter fun v : Fin m × Bool ↦ v.1 ≠ u.1) ∪
        (Finset.univ.filter fun v : Fin m × Bool ↦ v.1 = u.1) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ne_or_eq v.1 u.1
  have heq_card : #(Finset.univ.filter fun v : Fin m × Bool ↦ v.1 = u.1) = 2 := by
    have hbij : #(Finset.univ.filter fun v : Fin m × Bool ↦ v.1 = u.1) =
        #(Finset.univ : Finset Bool) := by
      refine Finset.card_bij (fun v _ ↦ v.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) h2
      · intro b _
        exact ⟨(u.1, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_bool]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    heq_card] at hsum
  omega

private lemma card_edgeFinset_cocktailPartyGraph {m : ℕ} (hm : 1 ≤ m) :
    (cocktailPartyGraph m).edgeFinset.card = m * (2 * m - 2) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (cocktailPartyGraph m)
  have hdeg : ∑ u : Fin m × Bool, (cocktailPartyGraph m).degree u =
      2 * (m * (2 * m - 2)) := by
    simp only [degree_cocktailPartyGraph hm, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    ring
  rw [hdeg] at hsum
  omega

private lemma majorityCChromaticNum_cocktailPartyGraph {m : ℕ} (hm : 1 ≤ m) :
    majorityCChromaticNum (cocktailPartyGraph m) = 2 := by
  classical
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hclass : ∀ c : Fin k, m ≤ #{u : Fin m × Bool | φ u = c} := fun c ↦ by
      obtain ⟨v, _, hv⟩ := hφ.card_colorClass_ge c
      rw [degree_cocktailPartyGraph hm v] at hv
      omega
    have hsum : ∑ c : Fin k, #{u : Fin m × Bool | φ u = c} = 2 * m := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      ring
    have hmul : k * m ≤ 2 * m := by
      calc k * m
          = ∑ _c : Fin k, m := by simp
        _ ≤ ∑ c : Fin k, #{u : Fin m × Bool | φ u = c} := Finset.sum_le_sum fun c _ ↦ hclass c
        _ = 2 * m := hsum
    nlinarith
  · let φ : Fin m × Bool → Fin 2 := fun u ↦ if u.2 then 1 else 0
    have hsurj : Function.Surjective φ := fun c ↦ by
      fin_cases c
      · exact ⟨(⟨0, hm⟩, false), by simp [φ]⟩
      · exact ⟨(⟨0, hm⟩, true), by simp [φ]⟩
    have hmaj : IsMajorityCColoring (cocktailPartyGraph m) φ := by
      rw [isMajorityCColoring_iff_card]
      intro u
      rw [degree_cocktailPartyGraph hm u]
      have hsub : (Finset.univ.filter fun i : Fin m ↦ i ≠ u.1).image (fun i ↦ (i, u.2)) ⊆
          {v ∈ (cocktailPartyGraph m).neighborFinset u | φ v = φ u} := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi_ne : i ≠ u.1 := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨?_, by simp [φ]⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hi_ne.symm
      have hcard_img :
          #((Finset.univ.filter fun i : Fin m ↦ i ≠ u.1).image (fun i ↦ (i, u.2))) = m - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
        have hflt : Finset.univ.filter (fun i : Fin m ↦ i ≠ u.1) = Finset.univ.erase u.1 := by
          ext i
          simp [Finset.mem_erase]
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ u.1), Finset.card_univ,
          Fintype.card_fin]
      have hle := (Finset.card_le_card hsub).trans_eq' hcard_img
      omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

private lemma card_edgeFinset_compl_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset]
    exact disjoint_compl_right
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨hne, _⟩)
        · exact G.ne_of_adj h
        · exact hne
      · intro hne
        by_cases h : G.Adj u v <;> tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

private lemma choose_two_sub_half_of_even {n : ℕ} (heven : Even n) :
    n.choose 2 - n / 2 = n * (n - 2) / 2 := by
  obtain ⟨m, rfl⟩ := heven
  have h2m : m + m = 2 * m := by ring
  rw [h2m, Nat.choose_two_right]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
      rw [show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring, Nat.mul_div_right _ (by omega)]
    have h2 : 2 * m / 2 = m := by omega
    have h3 : 2 * m * (2 * m - 2) / 2 = m * (2 * m - 2) := by
      rw [show 2 * m * (2 * m - 2) = 2 * (m * (2 * m - 2)) by ring, Nat.mul_div_right _ (by omega)]
    rw [h1, h2, h3]
    have hmul : m * (2 * m - 1) = m * (2 * m - 2) + m := by
      rw [← mul_add_one]
      congr 1
      omega
    omega

private lemma choose_two_sub_pred_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ Even n) :
    n.choose 2 - (n - 1) = (n - 1) * (n - 2) / 2 := by
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd
  have h1 : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  have h2 : n * (n - 1) / 2 = (2 * m + 1) * m := by
    rw [hm, show 2 * m + 1 - 1 = 2 * m by omega,
      show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
      Nat.mul_div_right _ (by omega)]
  have h3 : (n - 1) * (n - 2) / 2 = m * (2 * m - 1) := by
    rw [hm]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 - 2 = 2 * m - 1 by omega,
        show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring,
        Nat.mul_div_right _ (by omega)]
  rw [h1, h2, h3, show n - 1 = 2 * m by omega]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · have hmul : (2 * m + 1) * m = m * (2 * m - 1) + 2 * m := by
      calc (2 * m + 1) * m
          = m * (2 * m) + m := by ring
        _ = m * ((2 * m - 1) + 1) + m := by congr 2; omega
        _ = m * (2 * m - 1) + 2 * m := by ring
    rw [hmul]
    omega

private lemma card_edgeFinset_le_of_two_le_mc {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hmc : 2 ≤ majorityCChromaticNum G) :
    G.edgeFinset.card ≤
      if Even (Fintype.card V) then Fintype.card V * (Fintype.card V - 2) / 2
      else (Fintype.card V - 1) * (Fintype.card V - 2) / 2 := by
  classical
  let n := Fintype.card V
  obtain ⟨φ, hφ⟩ := obs_basic_spectrum (G := G) (k' := 2) (by omega) hmc
  let A₀ : Finset V := Finset.univ.filter fun v ↦ φ v = 0
  let B₀ : Finset V := Finset.univ.filter fun v ↦ φ v = 1
  have hAB_disj₀ : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h01 : (0 : Fin 2) = 1 :=
      (Finset.mem_filter.mp hvA).2.symm.trans (Finset.mem_filter.mp hvB).2
    simp at h01
  have hAB_union₀ : A₀ ∪ B₀ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A₀, B₀]
    have hlt : (φ v).val < 2 := (φ v).isLt
    have hval : (φ v).val = 0 ∨ (φ v).val = 1 := by omega
    rcases hval with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  have hsum₀ : #A₀ + #B₀ = n := by
    rw [← Finset.card_union_of_disjoint hAB_disj₀, hAB_union₀, Finset.card_univ]
  have hA₀_pos : 0 < #A₀ := by
    obtain ⟨v, hv⟩ := hφ.1 0
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hB₀_pos : 0 < #B₀ := by
    obtain ⟨v, hv⟩ := hφ.1 1
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let A : Finset V := if #A₀ ≤ #B₀ then A₀ else B₀
  let B : Finset V := if #A₀ ≤ #B₀ then B₀ else A₀
  have hAB_le : #A ≤ #B := by dsimp [A, B]; split_ifs <;> omega
  have hAB_sum : #A + #B = n := by dsimp [A, B]; split_ifs <;> omega
  have hA_pos : 0 < #A := by dsimp [A]; split_ifs <;> omega
  have hAB_disj : Disjoint A B := by
    dsimp [A, B]; split_ifs; exacts [hAB_disj₀, hAB_disj₀.symm]
  have hAB_cov : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
    have hv : v ∈ A₀ ∪ B₀ := hAB_union₀ ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with h | h <;> dsimp [A, B] <;> split_ifs <;> tauto
  have hmaj_A : ∀ v ∈ A, #(G.neighborFinset v ∩ B) ≤ #A - 1 := fun v hvA ↦ by
    have hcompl := isMajorityCColoring_iff_compl_le.mp hφ.2 v
    have hsame_eq : ∀ u : V, (φ u = φ v) ↔ u ∈ A := fun u ↦ by
      by_cases hle : #A₀ ≤ #B₀
      · simp only [A, hle, ↓reduceIte] at hvA ⊢
        simp [A₀, (Finset.mem_filter.mp hvA).2]
      · simp only [A, hle, ↓reduceIte] at hvA ⊢
        simp [B₀, (Finset.mem_filter.mp hvA).2]
    have hdiff_eq : ∀ u : V, (φ u ≠ φ v) ↔ u ∈ B := fun u ↦ by
      rw [ne_eq, iff_comm, ← not_iff_not, not_not, hsame_eq u]
      exact ⟨fun huB ↦ (hAB_cov u).resolve_right huB,
        fun huA ↦ Finset.disjoint_left.mp hAB_disj huA⟩
    have hdiff_card : #{u ∈ G.neighborFinset v | φ u ≠ φ v} = #(G.neighborFinset v ∩ B) := by
      congr 1; ext u; simp [Finset.mem_filter, Finset.mem_inter, hdiff_eq u]
    have hsame_card : #{u ∈ G.neighborFinset v | φ u = φ v} = #(G.neighborFinset v ∩ A) := by
      congr 1; ext u; simp [Finset.mem_filter, Finset.mem_inter, hsame_eq u]
    have hsub : G.neighborFinset v ∩ A ⊆ A.erase v := fun u hu ↦ by
      obtain ⟨hadj, huA⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hadj).ne.symm, huA⟩
    rw [← hdiff_card]
    refine (hcompl.trans_eq hsame_card).trans ?_
    simpa [Finset.card_erase_of_mem hvA] using Finset.card_le_card hsub
  let nonEdges : Finset (V × V) := (A ×ˢ B).filter fun p ↦ ¬ G.Adj p.1 p.2
  have hnonEdges_ge : #A * (n - 2 * #A + 1) ≤ #nonEdges := by
    have hrow : ∀ v ∈ A, n - 2 * #A + 1 ≤ #{w ∈ B | ¬ G.Adj v w} := fun v hv ↦ by
      have hsplit : #{w ∈ B | G.Adj v w} + #{w ∈ B | ¬ G.Adj v w} = #B :=
        Finset.card_filter_add_card_filter_not (s := B) (fun w ↦ G.Adj v w)
      have hfilt : {w ∈ B | G.Adj v w} = G.neighborFinset v ∩ B := by
        ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have hle := hmaj_A v hv
      rw [← hfilt] at hle
      omega
    have hcard_nonEdges : #nonEdges = ∑ v ∈ A, #{w ∈ B | ¬ G.Adj v w} := by
      have hbij : nonEdges = A.biUnion (fun v ↦
          ({w ∈ B | ¬ G.Adj v w}).image (fun w ↦ (v, w))) := by
        ext ⟨v, w⟩; simp [nonEdges, and_assoc]
      rw [hbij, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
      · intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
    rw [hcard_nonEdges]
    calc #A * (n - 2 * #A + 1)
        = ∑ _v ∈ A, (n - 2 * #A + 1) := by simp
      _ ≤ ∑ v ∈ A, #{w ∈ B | ¬ G.Adj v w} := Finset.sum_le_sum fun v hv ↦ hrow v hv
  have hcompl_ge : #nonEdges ≤ Gᶜ.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
    · rintro ⟨v, w⟩ hp
      simp only [nonEdges, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      have hne : v ≠ w := fun heq ↦ Finset.disjoint_left.mp hAB_disj hp.1.1 (heq ▸ hp.1.2)
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj]
      exact ⟨hne, hp.2⟩
    · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ heq
      simp only [nonEdges, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hAB_disj hp₁.1.1 hp₂.1.2)
  have hcompl_add := card_edgeFinset_compl_add G
  change G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 at hcompl_add
  split_ifs with heven
  · obtain ⟨m, hm⟩ := heven
    have hm_eq : n = 2 * m := by omega
    have hF : m ≤ #A * (n - 2 * #A + 1) := by
      have hx_le : #A ≤ m := by omega
      rw [show n - 2 * #A + 1 = 2 * (m - #A) + 1 by omega,
        show #A * (2 * (m - #A) + 1) = 2 * (#A * (m - #A)) + #A by ring]
      have h1 : m - #A ≤ #A * (m - #A) := Nat.le_mul_of_pos_left (m - #A) hA_pos
      omega
    have hdiff := choose_two_sub_half_of_even ⟨m, hm⟩
    change n.choose 2 - n / 2 = n * (n - 2) / 2 at hdiff
    change G.edgeFinset.card ≤ n * (n - 2) / 2
    omega
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
    have hF : n - 1 ≤ #A * (n - 2 * #A + 1) := by
      have hx_le : #A ≤ m := by omega
      rw [show n - 2 * #A + 1 = 2 * (m - #A + 1) by omega,
        show #A * (2 * (m - #A + 1)) = 2 * (#A * (m - #A + 1)) by ring]
      have hmul : m ≤ #A * (m - #A + 1) := by
        have hpos : (0 : ℤ) ≤ ((#A : ℤ) - 1) * ((m : ℤ) - #A) :=
          mul_nonneg (by omega) (by omega)
        zify [hx_le]
        nlinarith
      omega
    have hdiff := choose_two_sub_pred_of_odd (by omega) heven
    change n.choose 2 - (n - 1) = (n - 1) * (n - 2) / 2 at hdiff
    change G.edgeFinset.card ≤ (n - 1) * (n - 2) / 2
    omega

/-- For every `n ≥ 2`, the maximum number of edges in an `n`-vertex graph with majority
$C$-chromatic number `2` is `n * (n - 2) / 2` if `n` is even and `(n - 1) * (n - 2) / 2` if `n`
is odd. -/
theorem isGreatest_edgeCountsWithMC_two {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (edgeCountsWithMC n 2)
      (if Even n then n * (n - 2) / 2 else (n - 1) * (n - 2) / 2) := by
  classical
  refine ⟨?_, ?_⟩
  · split_ifs with heven
    · obtain ⟨m, hm⟩ := heven
      have hm_eq : n = 2 * m := by omega
      have hm_pos : 1 ≤ m := by omega
      have hcard : Fintype.card (Fin m × Bool) = n := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega
      have hmem := mem_edgeCountsWithMC_of_iso hcard (cocktailPartyGraph m)
        (majorityCChromaticNum_cocktailPartyGraph hm_pos)
      rw [card_edgeFinset_cocktailPartyGraph hm_pos] at hmem
      have heq : m * (2 * m - 2) = n * (n - 2) / 2 := by
        rw [hm_eq, show 2 * m * (2 * m - 2) = 2 * (m * (2 * m - 2)) by ring,
          Nat.mul_div_right _ (by omega)]
      rwa [heq] at hmem
    · have hcard : Fintype.card (Fin (n - 1) ⊕ Fin 1) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        omega
      let G₀ : SimpleGraph (Fin (n - 1) ⊕ Fin 1) :=
        (⊤ : SimpleGraph (Fin (n - 1))) ⊕g (⊤ : SimpleGraph (Fin 1))
      have hmc : majorityCChromaticNum G₀ = 2 := by
        rw [majorityCChromaticNum_sum, majorityCChromaticNum_completeGraph_fin (by omega),
          majorityCChromaticNum_completeGraph_fin (by omega)]
      have hmem := mem_edgeCountsWithMC_of_iso hcard G₀ hmc
      have hedges : G₀.edgeFinset.card = (n - 1) * (n - 2) / 2 := by
        rw [card_edgeFinset_sum,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin (n - 1)),
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 1),
          Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right,
          show n - 1 - 1 = n - 2 by omega]
        simp
      rwa [hedges] at hmem
  · rintro m ⟨G, hmc, rfl⟩
    have hle := card_edgeFinset_le_of_two_le_mc G (by simpa using hn) (by omega)
    simpa [Fintype.card_fin] using hle

end MaxEdgesTwo

/-! ### General Maximum Size `M(n, k)` (`thm:M(n,k)`) -/

section MaxEdgesGeneral

/-- Explicit formula for the maximum edge count among `n`-vertex graphs with majority
$C$-chromatic number `k`: $\binom{n - k + 1}{2}$ when $n - k$ is odd, and
$\binom{n - k + 2}{2} - (n - k + 2)/2$ when $n - k$ is even. -/
def maxEdgesWithMCFormula (n k : ℕ) : ℕ :=
  if ¬ Even (n - k) then (n - k + 1).choose 2
  else (n - k + 2).choose 2 - (n - k + 2) / 2

/-- Definitional expansion of `maxEdgesWithMCFormula`. -/
theorem maxEdgesWithMCFormula_def (n k : ℕ) :
    maxEdgesWithMCFormula n k =
      if ¬ Even (n - k) then (n - k + 1).choose 2
      else (n - k + 2).choose 2 - (n - k + 2) / 2 :=
  rfl

private lemma maxEdgesWithMCFormula_two_eq {n : ℕ} (hn : 2 ≤ n) :
    maxEdgesWithMCFormula n 2 =
      if Even n then n * (n - 2) / 2 else (n - 1) * (n - 2) / 2 := by
  have heven_iff : Even (n - 2) ↔ Even n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [Nat.even_add]
  by_cases heven : Even n
  · have hev2 : Even (n - 2) := heven_iff.mpr heven
    simp only [maxEdgesWithMCFormula, hev2, not_true_eq_false, ↓reduceIte, heven,
      show n - 2 + 2 = n by omega]
    exact choose_two_sub_half_of_even heven
  · have hodd2 : ¬ Even (n - 2) := fun h ↦ heven (heven_iff.mp h)
    simp only [maxEdgesWithMCFormula, hodd2, not_false_eq_true, ↓reduceIte, heven,
      show n - 2 + 1 = n - 1 by omega, Nat.choose_two_right, show n - 1 - 1 = n - 2 by omega]

private lemma maxEdgesWithMCFormula_pred {n k : ℕ} (hnk : k + 1 ≤ n) :
    maxEdgesWithMCFormula (n - 1) k = maxEdgesWithMCFormula n (k + 1) := by
  have hsub : n - 1 - k = n - (k + 1) := by omega
  simp [maxEdgesWithMCFormula, hsub]

private lemma case1_edgeFinset_le {V : Type} [Fintype V] {k : ℕ}
    (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      k ≤ Fintype.card W → k ≤ majorityCChromaticNum H →
      H.edgeFinset.card ≤ maxEdgesWithMCFormula (Fintype.card W) k)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hle : k + 1 ≤ Fintype.card V) {φ : V → Fin (k + 1)}
    (hφ : IsMajorityCKColoring G (k + 1) φ) (i₀ : Fin (k + 1))
    (hcard1 : #{v : V | φ v = i₀} = 1) :
    G.edgeFinset.card ≤ maxEdgesWithMCFormula (Fintype.card V) (k + 1) := by
  classical
  obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp hcard1
  have hv₁_mem : v₁ ∈ Finset.univ.filter fun v : V ↦ φ v = i₀ := by
    rw [hv₁]
    exact Finset.mem_singleton_self v₁
  have hv₁_col : φ v₁ = i₀ := (Finset.mem_filter.mp hv₁_mem).2
  have hsame_empty : {u ∈ G.neighborFinset v₁ | φ u = φ v₁} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hu
    have hu_mem : u ∈ Finset.univ.filter fun v : V ↦ φ v = i₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcol.trans hv₁_col⟩
    rw [hv₁, Finset.mem_singleton] at hu_mem
    subst hu_mem
    exact G.notMem_neighborFinset_self u hadj
  have hmaj_v₁ := isMajorityCColoring_iff_card.mp hφ.2 v₁
  rw [hsame_empty, Finset.card_empty, Nat.mul_zero] at hmaj_v₁
  have hdeg_v₁ : G.degree v₁ = 0 := Nat.eq_zero_of_le_zero hmaj_v₁
  have heq_edges : G.edgeFinset.card = (G.induce ({v₁}ᶜ : Set V)).edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
      SimpleGraph.card_edgeFinset_deleteIncidenceSet, hdeg_v₁, Nat.sub_zero]
  let heqv : V ≃ ({v₁}ᶜ : Set V) ⊕ Unit :=
    { toFun := fun v ↦ if hv : v = v₁ then .inr () else .inl ⟨v, hv⟩
      invFun := Sum.elim Subtype.val (fun _ ↦ v₁)
      left_inv := fun v ↦ by by_cases hv : v = v₁ <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨⟩)
        · simp [show v ≠ v₁ from hv]
        · simp }
  let eIso : G ≃g (G.induce ({v₁}ᶜ : Set V) ⊕g (⊥ : SimpleGraph Unit)) :=
    { toEquiv := heqv
      map_rel_iff' := by
        intro u w
        dsimp [heqv]
        split_ifs with hu hw hw
        · rw [hu, hw]; simp
        · have hnot : ¬ G.Adj u w := fun h ↦ by
            have hp := h.degree_pos_left; rw [hu] at hp; omega
          simp [hnot]
        · have hnot : ¬ G.Adj u w := fun h ↦ by
            have hp := h.degree_pos_right; rw [hw] at hp; omega
          simp [hnot]
        · simp }
  have hmc_sum : majorityCChromaticNum G =
      majorityCChromaticNum (G.induce ({v₁}ᶜ : Set V)) + 1 := by
    rw [Iso.majorityCChromaticNum_eq eIso, majorityCChromaticNum_sum,
      majorityCChromaticNum_bot_eq_card, Fintype.card_unit]
  have hmc_sub : k ≤ majorityCChromaticNum (G.induce ({v₁}ᶜ : Set V)) := by
    have hge : k + 1 ≤ majorityCChromaticNum G := hφ.le_majorityCChromaticNum
    omega
  have hcard_compl : Fintype.card ({v₁}ᶜ : Set V) = Fintype.card V - 1 := by
    have hsub : Fintype.card ({v₁}ᶜ : Set V) = (Finset.univ.erase v₁).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ]
  have hih := ih ({v₁}ᶜ : Set V) (G.induce ({v₁}ᶜ : Set V)) (by omega) hmc_sub
  rw [heq_edges]
  exact hih.trans_eq (by rw [hcard_compl, maxEdgesWithMCFormula_pred hle])

private def addBipGraph {V : Type*} (X T : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u w ↦ u ∈ X ∧ w ∈ T

private lemma addBipGraph_adj_iff {V : Type*} {X T : Finset V} (hdisj : Disjoint X T)
    {u w : V} :
    (addBipGraph X T).Adj u w ↔ (u ∈ X ∧ w ∈ T) ∨ (w ∈ X ∧ u ∈ T) := by
  simp only [addBipGraph, SimpleGraph.fromRel_adj, ne_eq, and_iff_right_iff_imp]
  rintro (⟨hu, hw⟩ | ⟨hw, hu⟩) rfl
  · exact Finset.disjoint_left.mp hdisj hu hw
  · exact Finset.disjoint_left.mp hdisj hw hu

private lemma ncard_edgeSet_addBipGraph {V : Type*} [Finite V]
    {X T : Finset V} (hdisj : Disjoint X T) :
    (addBipGraph X T).edgeSet.ncard = #X * #T := by
  let _ := Fintype.ofFinite V
  classical
  rw [← card_edgeFinset_eq_ncard, ← Finset.card_product X T]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, addBipGraph_adj_iff hdisj]
    exact Or.inl ⟨hu, hw⟩
  · rintro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    obtain ⟨hu₁, _⟩ := Finset.mem_product.mp hp₁
    obtain ⟨_, hw₂⟩ := Finset.mem_product.mp hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hu₁ hw₂)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeSet, addBipGraph_adj_iff hdisj] at he
      rcases he with ⟨hu, hw⟩ | ⟨hw, hu⟩
      · exact ⟨(u, w), Finset.mem_product.mpr ⟨hu, hw⟩, rfl⟩
      · exact ⟨(w, u), Finset.mem_product.mpr ⟨hw, hu⟩, Sym2.eq_swap⟩

private lemma ncard_edgeSet_inf_addBipGraph_eq {V : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ : V} {X T : Finset V}
    (hdisj : Disjoint X T) (hvX : v₁ ∉ X) (hvT : v₁ ∉ T) :
    (G.deleteIncidenceSet v₁ ⊓ addBipGraph X T).edgeSet.ncard =
      #((X ×ˢ T).filter fun p ↦ G.Adj p.1 p.2) := by
  let _ := Fintype.ofFinite V
  classical
  rw [← card_edgeFinset_eq_ncard]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hprod
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hadj, fun h ↦ hvX (h ▸ hu),
      fun h ↦ hvT (h ▸ hw)⟩, (addBipGraph_adj_iff hdisj).mpr (Or.inl ⟨hu, hw⟩)⟩
  · rintro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    obtain ⟨hu₁, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
    obtain ⟨_, hw₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hu₁ hw₂)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨hdel, hbip⟩ := he
      have hadj := (SimpleGraph.deleteIncidenceSet_adj.mp hdel).1
      rw [addBipGraph_adj_iff hdisj] at hbip
      rcases hbip with ⟨hu, hw⟩ | ⟨hw, hu⟩
      · exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hw⟩, hadj⟩, rfl⟩
      · exact ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hu⟩, hadj.symm⟩,
          Sym2.eq_swap⟩

private lemma transform_isMajorityCKColoring {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (G : SimpleGraph V) {φ : V → Fin (k + 1)}
    (hφ : IsMajorityCKColoring G (k + 1) φ) {i₁ s : Fin (k + 1)} (hs : s ≠ i₁)
    {v₁ : V} (hv₁ : φ v₁ = i₁)
    (hle_s : #(Finset.univ.filter fun v ↦ φ v = i₁) ≤
      #(Finset.univ.filter fun v ↦ φ v = s)) :
    let X : Finset V := (Finset.univ.filter fun v ↦ φ v = i₁).erase v₁
    let T : Finset V := Finset.univ.filter fun v ↦ φ v = s
    let G' : SimpleGraph V := G.deleteIncidenceSet v₁ ⊔ addBipGraph X T
    let φ' : V → Fin (k + 1) := fun v ↦ if v ∈ X then s else φ v
    IsMajorityCKColoring G' (k + 1) φ' ∧ #{v : V | φ' v = i₁} = 1 := by
  classical
  let C : Fin (k + 1) → Finset V := fun j ↦ Finset.univ.filter fun v ↦ φ v = j
  let X : Finset V := (C i₁).erase v₁
  let T : Finset V := C s
  let G' : SimpleGraph V := G.deleteIncidenceSet v₁ ⊔ addBipGraph X T
  let φ' : V → Fin (k + 1) := fun v ↦ if v ∈ X then s else φ v
  have hdisj_XT : Disjoint X T := by
    rw [Finset.disjoint_left]
    intro u huX huT
    exact hs ((Finset.mem_filter.mp huT).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase huX)).2)
  have hsurj' : Function.Surjective φ' := fun j ↦ by
    by_cases hj : j = i₁
    · subst hj
      exact ⟨v₁, by simp [φ', X, hv₁]⟩
    · obtain ⟨w, hw⟩ := hφ.1 j
      have hw_notX : w ∉ X := fun hwX ↦
        hj (hw.symm.trans (Finset.mem_filter.mp (Finset.mem_of_mem_erase hwX)).2)
      exact ⟨w, by simp [φ', hw_notX, hw]⟩
  have hclass1 : #{v : V | φ' v = i₁} = 1 := by
    have hset : Finset.univ.filter (fun v : V ↦ φ' v = i₁) = {v₁} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, φ']
      constructor
      · intro hv
        by_cases hvX : v ∈ X
        · simp [hvX, hs] at hv
        · simp only [hvX, ↓reduceIte] at hv
          by_contra hne
          exact hvX (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)
      · intro hv_eq
        rw [hv_eq]
        have hv1_notX : v₁ ∉ X := Finset.notMem_erase v₁ (C i₁)
        simp [hv1_notX, hv₁]
    rw [hset, Finset.card_singleton]
  have hmaj' : IsMajorityCColoring G' φ' := by
    rw [isMajorityCColoring_iff_compl_le]
    have hmaj := isMajorityCColoring_iff_compl_le.mp hφ.2
    intro u
    by_cases hu1 : u = v₁
    · have hsub_empty : {w ∈ G'.neighborFinset u | φ' w ≠ φ' u} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hw).1
        rw [hu1] at hadj
        rcases hadj with hdel | hadd
        · exact (SimpleGraph.deleteIncidenceSet_adj.mp hdel).2.1 rfl
        · rw [addBipGraph_adj_iff hdisj_XT] at hadd
          rcases hadd with ⟨hv1X, _⟩ | ⟨_, hv1T⟩
          · exact Finset.notMem_erase v₁ (C i₁) hv1X
          · exact hs ((Finset.mem_filter.mp hv1T).2.symm.trans hv₁)
      rw [hsub_empty, Finset.card_empty]
      exact Nat.zero_le _
    · by_cases huX : u ∈ X
      · have hcol_u : φ' u = s := by simp [φ', huX]
        have hu_col : φ u = i₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase huX)).2
        have hdiff_sub : {w ∈ G'.neighborFinset u | φ' w ≠ φ' u} ⊆
            {w ∈ G.neighborFinset u | φ w ≠ φ u} := by
          intro w hw
          obtain ⟨hadj', hne'⟩ := Finset.mem_filter.mp hw
          rw [SimpleGraph.mem_neighborFinset] at hadj'
          rw [hcol_u] at hne'
          have hw_notT : w ∉ T := fun hwT ↦ by
            have hw_notX : w ∉ X := fun hwX ↦ Finset.disjoint_left.mp hdisj_XT hwX hwT
            exact hne' (by simp [φ', hw_notX, (Finset.mem_filter.mp hwT).2])
          have hw_notX : w ∉ X := fun hwX ↦ hne' (by simp [φ', hwX])
          have hadj_G : G.Adj u w := by
            rcases hadj' with hdel | hadd
            · exact (SimpleGraph.deleteIncidenceSet_adj.mp hdel).1
            · rw [addBipGraph_adj_iff hdisj_XT] at hadd
              rcases hadd with ⟨_, hwT⟩ | ⟨hwX, _⟩
              · exact absurd hwT hw_notT
              · exact absurd hwX hw_notX
          have hw_ne_v1 : w ≠ v₁ := by
            intro h
            rw [h] at hadj'
            rcases hadj' with hdel | hadd
            · exact (SimpleGraph.deleteIncidenceSet_adj.mp hdel).2.2 rfl
            · rw [addBipGraph_adj_iff hdisj_XT] at hadd
              rcases hadd with ⟨_, hvT⟩ | ⟨hvX, _⟩
              · exact hs ((Finset.mem_filter.mp hvT).2.symm.trans hv₁)
              · exact Finset.notMem_erase v₁ (C i₁) hvX
          have hcol_diff : φ w ≠ φ u := fun heq ↦
            hw_notX (Finset.mem_erase.mpr
              ⟨hw_ne_v1, Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq.trans hu_col⟩⟩)
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_G, hcol_diff⟩
        have hsame_old_sub : {w ∈ G.neighborFinset u | φ w = φ u} ⊆ (C i₁).erase u := by
          intro w hw
          obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hw
          have hne : w ≠ u := ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj).ne.symm
          exact Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq.trans hu_col⟩⟩
        have hdiff_le : #{w ∈ G'.neighborFinset u | φ' w ≠ φ' u} ≤ #(C i₁) - 1 := by
          calc #{w ∈ G'.neighborFinset u | φ' w ≠ φ' u}
              ≤ #{w ∈ G.neighborFinset u | φ w ≠ φ u} := Finset.card_le_card hdiff_sub
            _ ≤ #{w ∈ G.neighborFinset u | φ w = φ u} := hmaj u
            _ ≤ #((C i₁).erase u) := Finset.card_le_card hsame_old_sub
            _ = #(C i₁) - 1 := Finset.card_erase_of_mem (Finset.mem_of_mem_erase huX)
        have hT_sub : T ⊆ {w ∈ G'.neighborFinset u | φ' w = φ' u} := by
          intro w hwT
          have hw_notX : w ∉ X := fun hwX ↦ Finset.disjoint_left.mp hdisj_XT hwX hwT
          have hadj' : G'.Adj u w := Or.inr ((addBipGraph_adj_iff hdisj_XT).mpr (Or.inl ⟨huX, hwT⟩))
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj',
            by simp [φ', hw_notX, (Finset.mem_filter.mp hwT).2, hcol_u]⟩
        have hsame_ge : #(C i₁) ≤ #{w ∈ G'.neighborFinset u | φ' w = φ' u} :=
          hle_s.trans (Finset.card_le_card hT_sub)
        omega
      · have hcol_u : φ' u = φ u := by simp [φ', huX]
        have hu_not_i1 : φ u ≠ i₁ := fun heq ↦
          huX (Finset.mem_erase.mpr ⟨hu1, Finset.mem_filter.mpr ⟨Finset.mem_univ u, heq⟩⟩)
        have hdiff_sub : {w ∈ G'.neighborFinset u | φ' w ≠ φ' u} ⊆
            {w ∈ G.neighborFinset u | φ w ≠ φ u} := by
          intro w hw
          obtain ⟨hadj', hne'⟩ := Finset.mem_filter.mp hw
          rw [SimpleGraph.mem_neighborFinset] at hadj'
          have hadj_G : G.Adj u w := by
            rcases hadj' with hdel | hadd
            · exact (SimpleGraph.deleteIncidenceSet_adj.mp hdel).1
            · rw [addBipGraph_adj_iff hdisj_XT] at hadd
              rcases hadd with ⟨huX', _⟩ | ⟨hwX, huT⟩
              · exact absurd huX' huX
              · have hus : φ u = s := (Finset.mem_filter.mp huT).2
                exact absurd (by simp [φ', hwX, hcol_u, hus]) hne'
          have hcol_diff : φ w ≠ φ u := by
            intro heq
            by_cases hwX : w ∈ X
            · exact hu_not_i1 (heq.symm.trans
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hwX)).2)
            · exact hne' (by simp [φ', hwX, hcol_u, heq])
          exact Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_G, hcol_diff⟩
        have hsame_sub : {w ∈ G.neighborFinset u | φ w = φ u} ⊆
            {w ∈ G'.neighborFinset u | φ' w = φ' u} := by
          intro w hw
          obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hw
          rw [SimpleGraph.mem_neighborFinset] at hadj
          have hw_notX : w ∉ X := fun hwX ↦
            hu_not_i1 (heq.symm.trans (Finset.mem_filter.mp (Finset.mem_of_mem_erase hwX)).2)
          have hw_ne_v1 : w ≠ v₁ := fun h ↦ hu_not_i1 (heq.symm.trans (h ▸ hv₁))
          have hadj' : G'.Adj u w :=
            Or.inl (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hadj, hu1, hw_ne_v1⟩)
          exact Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj', by simp [φ', hw_notX, hcol_u, heq]⟩
        exact (Finset.card_le_card hdiff_sub).trans ((hmaj u).trans (Finset.card_le_card hsame_sub))
  exact ⟨⟨hsurj', hmaj'⟩, hclass1⟩

private lemma card_edgeFinset_le_transform {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ : V} {X T : Finset V}
    (hdisj : Disjoint X T) (hvX : v₁ ∉ X) (hvT : v₁ ∉ T)
    (hgain : G.degree v₁ + #((X ×ˢ T).filter fun p ↦ G.Adj p.1 p.2) ≤ #X * #T) :
    G.edgeSet.ncard ≤ (G.deleteIncidenceSet v₁ ⊔ addBipGraph X T).edgeSet.ncard := by
  classical
  let G₁ := G.deleteIncidenceSet v₁
  let G₂ := addBipGraph X T
  let G' := G₁ ⊔ G₂
  have hdeg_le : G.degree v₁ ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset v₁
  have h1 : G₁.edgeFinset.card + G.degree v₁ = G.edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_deleteIncidenceSet]
    omega
  have h2 : G₂.edgeFinset.card = #X * #T := by
    rw [card_edgeFinset_eq_ncard]
    exact ncard_edgeSet_addBipGraph hdisj
  have h3 : (G₁ ⊓ G₂).edgeFinset.card = #((X ×ˢ T).filter fun p ↦ G.Adj p.1 p.2) := by
    rw [card_edgeFinset_eq_ncard]
    exact ncard_edgeSet_inf_addBipGraph_eq G hdisj hvX hvT
  have hunion : G'.edgeFinset = G₁.edgeFinset ∪ G₂.edgeFinset := SimpleGraph.edgeFinset_sup
  have hinter : (G₁ ⊓ G₂).edgeFinset = G₁.edgeFinset ∩ G₂.edgeFinset :=
    SimpleGraph.edgeFinset_inf
  have hcard_sum : G'.edgeFinset.card + (G₁ ⊓ G₂).edgeFinset.card =
      G₁.edgeFinset.card + G₂.edgeFinset.card := by
    rw [hunion, hinter]
    exact Finset.card_union_add_card_inter G₁.edgeFinset G₂.edgeFinset
  rw [← card_edgeFinset_eq_ncard G, ← card_edgeFinset_eq_ncard G']
  omega

private lemma card_filter_adj_XT_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {φ : V → Fin k}
    (hφ : IsMajorityCColoring G φ) {i₁ s : Fin k} (hs : s ≠ i₁)
    (X : Finset V) (hX : X ⊆ Finset.univ.filter fun v ↦ φ v = i₁) :
    #((X ×ˢ (Finset.univ.filter fun v ↦ φ v = s)).filter fun p ↦ G.Adj p.1 p.2) ≤
      #X * (#(Finset.univ.filter fun v ↦ φ v = i₁) - 1) := by
  classical
  let T : Finset V := Finset.univ.filter fun v ↦ φ v = s
  let C₁ : Finset V := Finset.univ.filter fun v ↦ φ v = i₁
  have hrow : ∀ u ∈ X, #{w ∈ T | G.Adj u w} ≤ #C₁ - 1 := fun u huX ↦ by
    have hu1 : φ u = i₁ := (Finset.mem_filter.mp (hX huX)).2
    have hmaj := isMajorityCColoring_iff_compl_le.mp hφ u
    have hsub₁ : {w ∈ T | G.Adj u w} ⊆ {w ∈ G.neighborFinset u | φ w ≠ φ u} := by
      intro w hw
      obtain ⟨hwT, hadj⟩ := Finset.mem_filter.mp hw
      have hws : φ w = s := (Finset.mem_filter.mp hwT).2
      exact Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, by rw [hws, hu1]; exact hs⟩
    have hsub₂ : {w ∈ G.neighborFinset u | φ w = φ u} ⊆ C₁.erase u := by
      intro w hw
      obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hw
      have hne : w ≠ u := ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj).ne.symm
      exact Finset.mem_erase.mpr
        ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq.trans hu1⟩⟩
    calc #{w ∈ T | G.Adj u w}
        ≤ #{w ∈ G.neighborFinset u | φ w ≠ φ u} := Finset.card_le_card hsub₁
      _ ≤ #{w ∈ G.neighborFinset u | φ w = φ u} := hmaj
      _ ≤ #(C₁.erase u) := Finset.card_le_card hsub₂
      _ = #C₁ - 1 := Finset.card_erase_of_mem (hX huX)
  have hbij : #((X ×ˢ T).filter fun p ↦ G.Adj p.1 p.2) =
      ∑ u ∈ X, #{w ∈ T | G.Adj u w} := by
    have heq : ((X ×ˢ T).filter fun p ↦ G.Adj p.1 p.2) =
        X.biUnion fun u ↦ ({w ∈ T | G.Adj u w}).image (fun w ↦ (u, w)) := by
      ext ⟨u, w⟩
      simp [and_assoc]
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
  rw [hbij]
  calc ∑ u ∈ X, #{w ∈ T | G.Adj u w}
      ≤ ∑ _u ∈ X, (#C₁ - 1) := Finset.sum_le_sum fun u hu ↦ hrow u hu
    _ = #X * (#C₁ - 1) := by simp

private lemma card_edgeFinset_le_of_le_mc :
    ∀ k : ℕ, 2 ≤ k →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        k ≤ Fintype.card V → k ≤ majorityCChromaticNum G →
        G.edgeFinset.card ≤ maxEdgesWithMCFormula (Fintype.card V) k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro V _ G _ hcard hmc
    rw [maxEdgesWithMCFormula_two_eq hcard]
    exact card_edgeFinset_le_of_two_le_mc G hcard hmc
  | succ k hk ih =>
    intro V _ G _ hle hmc
    classical
    obtain ⟨φ, hφ⟩ := obs_basic_spectrum (G := G) (k' := k + 1) (by omega) hmc
    let C : Fin (k + 1) → Finset V := fun j ↦ Finset.univ.filter fun v ↦ φ v = j
    have hC_pos : ∀ j : Fin (k + 1), 0 < #(C j) := fun j ↦ by
      obtain ⟨v, hv⟩ := hφ.1 j
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    by_cases hhas1 : ∃ i₀ : Fin (k + 1), #(C i₀) = 1
    · obtain ⟨i₀, hi₀⟩ := hhas1
      exact case1_edgeFinset_le ih G hle hφ i₀ hi₀
    · push Not at hhas1
      have hC_ge2 : ∀ j : Fin (k + 1), 2 ≤ #(C j) := fun j ↦ by
        have hp := hC_pos j
        have hne := hhas1 j
        omega
      obtain ⟨i₁, _, hi₁_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1)))
        (fun j ↦ #(C j)) Finset.univ_nonempty
      let n₁ := #(C i₁)
      have hn₁_ge2 : 2 ≤ n₁ := hC_ge2 i₁
      obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp (hC_pos i₁)
      have hv₁_col : φ v₁ = i₁ := (Finset.mem_filter.mp hv₁_mem).2
      let X : Finset V := (C i₁).erase v₁
      have hX_card : #X = n₁ - 1 := Finset.card_erase_of_mem hv₁_mem
      have hdeg_v1 : G.degree v₁ ≤ 2 * (n₁ - 1) := by
        have hmaj_v1 := isMajorityCColoring_iff_card.mp hφ.2 v₁
        have hsub : {u ∈ G.neighborFinset v₁ | φ u = φ v₁} ⊆ X := fun u hu ↦ by
          obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hu
          have hne : u ≠ v₁ := ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj).ne.symm
          exact Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ u, heq.trans hv₁_col⟩⟩
        have hcard_le := (Finset.card_le_card hsub).trans_eq hX_card
        omega
      have hfinish : ∀ s : Fin (k + 1), s ≠ i₁ →
          G.degree v₁ + #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ≤ #X * #(C s) →
          G.edgeFinset.card ≤ maxEdgesWithMCFormula (Fintype.card V) (k + 1) := by
        intro s hs_ne hgain
        have hdisj_XT : Disjoint X (C s) := by
          rw [Finset.disjoint_left]
          intro u huX huT
          exact hs_ne ((Finset.mem_filter.mp huT).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase huX)).2)
        have hv1_notX : v₁ ∉ X := Finset.notMem_erase v₁ (C i₁)
        have hv1_notT : v₁ ∉ C s := fun hvT ↦
          hs_ne ((Finset.mem_filter.mp hvT).2.symm.trans hv₁_col)
        let G' := G.deleteIncidenceSet v₁ ⊔ addBipGraph X (C s)
        have hedges_le := card_edgeFinset_le_transform G hdisj_XT hv1_notX hv1_notT hgain
        have htr := transform_isMajorityCKColoring G hφ hs_ne hv₁_col
          (hi₁_min s (Finset.mem_univ s))
        have hcase1 := case1_edgeFinset_le ih G' hle htr.1 i₁ htr.2
        rw [card_edgeFinset_eq_ncard] at hcase1 ⊢
        exact hedges_le.trans hcase1
      by_cases hgt : ∃ s : Fin (k + 1), s ≠ i₁ ∧ n₁ + 1 ≤ #(C s)
      · obtain ⟨s, hs_ne, hs_ge⟩ := hgt
        have hadj_le := card_filter_adj_XT_le G hφ.2 hs_ne X (Finset.erase_subset v₁ (C i₁))
        change #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ≤ #X * (n₁ - 1) at hadj_le
        rw [hX_card] at hadj_le
        have hgain : G.degree v₁ + #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ≤ #X * #(C s) := by
          have hid : (n₁ - 1) * (n₁ - 1) + 2 * (n₁ - 1) = (n₁ - 1) * (n₁ + 1) := by
            zify [show 1 ≤ n₁ by omega]
            ring
          have hmul_le : (n₁ - 1) * (n₁ + 1) ≤ (n₁ - 1) * #(C s) := Nat.mul_le_mul_left _ hs_ge
          rw [hX_card]
          omega
        exact hfinish s hs_ne hgain
      · push Not at hgt
        have hC_eq : ∀ j : Fin (k + 1), #(C j) = n₁ := fun j ↦ by
          by_cases hj : j = i₁
          · rw [hj]
          · have h1 := hi₁_min j (Finset.mem_univ j)
            have h2 := hgt j hj
            omega
        let U : Finset (Fin (k + 1)) := Finset.univ.erase i₁
        have hU_card : #U = k := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
          omega
        have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
        have hsum_edges :
            ∑ s ∈ U, #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ≤ (n₁ - 1) ^ 2 := by
          have hdisj_bi : (U.biUnion fun s ↦ (X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2).card =
              ∑ s ∈ U, #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) := by
            rw [Finset.card_biUnion]
            intro s₁ _ s₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            rintro ⟨u, w⟩ h1 h2
            have hw1 := (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp h1).1).2).2
            have hw2 := (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp h2).1).2).2
            exact hne (hw1.symm.trans hw2)
          let diffN (u : V) : Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ φ w ≠ i₁
          have hrow_all : ∀ u ∈ X, #(diffN u) ≤ n₁ - 1 := fun u huX ↦ by
            have hu1 : φ u = i₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase huX)).2
            have hmaj := isMajorityCColoring_iff_compl_le.mp hφ.2 u
            have hsub₁ : diffN u ⊆ {w ∈ G.neighborFinset u | φ w ≠ φ u} := fun w hw ↦ by
              obtain ⟨_, hadj, hne⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, by rwa [hu1]⟩
            have hsub₂ : {w ∈ G.neighborFinset u | φ w = φ u} ⊆ (C i₁).erase u := fun w hw ↦ by
              obtain ⟨hadj, heq⟩ := Finset.mem_filter.mp hw
              have hne : w ≠ u := ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj).ne.symm
              exact Finset.mem_erase.mpr
                ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq.trans hu1⟩⟩
            calc #(diffN u)
                ≤ #{w ∈ G.neighborFinset u | φ w ≠ φ u} := Finset.card_le_card hsub₁
              _ ≤ #{w ∈ G.neighborFinset u | φ w = φ u} := hmaj
              _ ≤ #((C i₁).erase u) := Finset.card_le_card hsub₂
              _ = n₁ - 1 := Finset.card_erase_of_mem (Finset.erase_subset v₁ (C i₁) huX)
          have hsub_all : (U.biUnion fun s ↦ (X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ⊆
              X.biUnion (fun u ↦ (diffN u).image (fun w ↦ (u, w))) := by
            rintro ⟨u, w⟩ hmem
            obtain ⟨s, hsU, hmem_s⟩ := Finset.mem_biUnion.mp hmem
            obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hmem_s
            obtain ⟨huX, hwCs⟩ := Finset.mem_product.mp hprod
            have hs_ne : s ≠ i₁ := (Finset.mem_erase.mp hsU).1
            have hws : φ w = s := (Finset.mem_filter.mp hwCs).2
            exact Finset.mem_biUnion.mpr ⟨u, huX, Finset.mem_image.mpr
              ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj, by rwa [hws]⟩, rfl⟩⟩
          have hcard_rhs :
              #(X.biUnion (fun u ↦ (diffN u).image (fun w ↦ (u, w)))) ≤ (n₁ - 1) ^ 2 := by
            refine Finset.card_biUnion_le.trans ?_
            have hsum_le : ∑ u ∈ X, #((diffN u).image (fun w ↦ (u, w))) ≤
                ∑ _u ∈ X, (n₁ - 1) := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
              exact hrow_all u hu
            refine hsum_le.trans_eq ?_
            simp [hX_card, sq]
          rw [← hdisj_bi]
          exact (Finset.card_le_card hsub_all).trans hcard_rhs
        obtain ⟨s, hsU, hs_min⟩ := Finset.exists_min_image U
          (fun s ↦ #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2)) hU_ne
        have hs_ne : s ≠ i₁ := (Finset.mem_erase.mp hsU).1
        have hs_bound : 2 * #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ≤ (n₁ - 1) ^ 2 := by
          have hk_mul : k * #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ≤ (n₁ - 1) ^ 2 := by
            calc k * #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2)
                = ∑ _t ∈ U, #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) := by
                  rw [Finset.sum_const, smul_eq_mul, hU_card]
              _ ≤ ∑ t ∈ U, #((X ×ˢ C t).filter fun p ↦ G.Adj p.1 p.2) :=
                  Finset.sum_le_sum fun t ht ↦ hs_min t ht
              _ ≤ (n₁ - 1) ^ 2 := hsum_edges
          nlinarith
        have hgain : G.degree v₁ + #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) ≤ #X * #(C s) := by
          rw [hX_card, hC_eq s]
          rw [show (n₁ - 1) ^ 2 = (n₁ - 1) * (n₁ - 1) by ring] at hs_bound
          rcases eq_or_lt_of_le hn₁_ge2 with h2 | hge3
          · have hdeg2 : G.degree v₁ ≤ 2 := by omega
            have hpow : (n₁ - 1) * (n₁ - 1) = 1 := by rw [← h2]
            have hadj0 : #((X ×ˢ C s).filter fun p ↦ G.Adj p.1 p.2) = 0 := by omega
            rw [hadj0, ← h2]
            omega
          · have hmul : (n₁ - 1) * (n₁ - 1) + 4 * (n₁ - 1) ≤ 2 * ((n₁ - 1) * n₁) := by
              zify [show 1 ≤ n₁ by omega]
              nlinarith
            omega
        exact hfinish s hs_ne hgain

/-- For all `2 ≤ k ≤ n`, the maximum number of edges in an `n`-vertex graph with majority
$C$-chromatic number `k` is `maxEdgesWithMCFormula n k`. -/
theorem isGreatest_edgeCountsWithMC {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    IsGreatest (edgeCountsWithMC n k) (maxEdgesWithMCFormula n k) := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases heven : Even (n - k)
    · let m := (n - k + 2) / 2
      have hm_pos : 1 ≤ m := by omega
      have h2m : 2 * m = n - k + 2 := by obtain ⟨r, hr⟩ := heven; omega
      let G₀ := cocktailPartyGraph m ⊕g (⊥ : SimpleGraph (Fin (k - 2)))
      have hcard : Fintype.card ((Fin m × Bool) ⊕ Fin (k - 2)) = n := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Fintype.card_fin]
        omega
      have hmc : majorityCChromaticNum G₀ = k := by
        rw [majorityCChromaticNum_sum, majorityCChromaticNum_cocktailPartyGraph hm_pos,
          majorityCChromaticNum_bot_eq_card, Fintype.card_fin]
        omega
      have hmem := mem_edgeCountsWithMC_of_iso hcard G₀ hmc
      have hedges : G₀.edgeFinset.card = maxEdgesWithMCFormula n k := by
        rw [card_edgeFinset_sum, card_edgeFinset_cocktailPartyGraph hm_pos,
          SimpleGraph.edgeFinset_bot, Finset.card_empty, Nat.add_zero]
        simp only [maxEdgesWithMCFormula, heven, not_true_eq_false, ↓reduceIte]
        have hchoose := choose_two_sub_half_of_even (n := 2 * m) ⟨m, by ring⟩
        have hdiv : (2 * m) * (2 * m - 2) / 2 = m * (2 * m - 2) := by
          rw [show 2 * m * (2 * m - 2) = 2 * (m * (2 * m - 2)) by ring,
            Nat.mul_div_right _ (by omega)]
        rw [hdiv] at hchoose
        rw [← h2m]
        exact hchoose.symm
      rwa [hedges] at hmem
    · let G₀ := (⊤ : SimpleGraph (Fin (n - k + 1))) ⊕g (⊥ : SimpleGraph (Fin (k - 1)))
      have hcard : Fintype.card (Fin (n - k + 1) ⊕ Fin (k - 1)) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        omega
      have hmc : majorityCChromaticNum G₀ = k := by
        rw [majorityCChromaticNum_sum, majorityCChromaticNum_completeGraph_fin (by omega),
          majorityCChromaticNum_bot_eq_card, Fintype.card_fin]
        omega
      have hmem := mem_edgeCountsWithMC_of_iso hcard G₀ hmc
      have hedges : G₀.edgeFinset.card = maxEdgesWithMCFormula n k := by
        rw [card_edgeFinset_sum,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin (n - k + 1)),
          Fintype.card_fin, SimpleGraph.edgeFinset_bot, Finset.card_empty, Nat.add_zero]
        simp [maxEdgesWithMCFormula, heven]
      rwa [hedges] at hmem
  · rintro m ⟨G, hmc, rfl⟩
    have hle := card_edgeFinset_le_of_le_mc k hk (Fin n) G (by simpa using hkn) (by omega)
    simpa [Fintype.card_fin] using hle

end MaxEdgesGeneral

/-! ### Minimum Size `m(n, k)` (`prop:m(n,k)`) -/

section MinEdges

private lemma card_edgeFinset_starGraph (m : ℕ) :
    (starGraph (none : Option (Fin m))).edgeFinset.card = m := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (starGraph (none : Option (Fin m)))
  have hdeg_sum :
      ∑ v : Option (Fin m), (starGraph (none : Option (Fin m))).degree v = 2 * m := by
    rw [Fintype.sum_option, SimpleGraph.degree_starGraph_center, Fintype.card_option,
      Fintype.card_fin]
    have hleaves : ∑ i : Fin m, (starGraph (none : Option (Fin m))).degree (some i) = m := by
      have h1 : ∀ i : Fin m, (starGraph (none : Option (Fin m))).degree (some i) = 1 :=
        fun i ↦ SimpleGraph.degree_starGraph_of_ne_center (by simp)
      simp [h1]
    rw [hleaves]
    omega
  rw [hdeg_sum] at hsum
  omega

private lemma card_connectedComponent_le_majorityCChromaticNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    Fintype.card G.ConnectedComponent ≤ majorityCChromaticNum G := by
  classical
  have hsum := majorityCChromaticNum_eq_sum_components G
  have h1 : ∀ c : G.ConnectedComponent,
      1 ≤ majorityCChromaticNum (G.induce c.supp) := fun c ↦ by
    have _ : Nonempty c.supp := c.nonempty_supp.to_subtype
    exact one_le_majorityCChromaticNum (G.induce c.supp)
  calc Fintype.card G.ConnectedComponent
      = ∑ _c : G.ConnectedComponent, 1 := by simp
    _ ≤ ∑ c : G.ConnectedComponent, majorityCChromaticNum (G.induce c.supp) :=
        Finset.sum_le_sum fun c _ ↦ h1 c
    _ = majorityCChromaticNum G := hsum.symm

private lemma card_sub_card_connectedComponent_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent] :
    Fintype.card V - Fintype.card G.ConnectedComponent ≤ G.edgeFinset.card := by
  classical
  obtain ⟨F, hFG, hF_acyc, hF_reach⟩ := G.exists_isAcyclic_reachable_eq_le
  have _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have hcc_eq : Nat.card F.ConnectedComponent = Fintype.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr ?_
    refine
      { toFun := Quot.lift (fun v ↦ G.connectedComponentMk v) fun _ _ h ↦
          ConnectedComponent.sound (hF_reach ▸ h)
        invFun := Quot.lift (fun v ↦ F.connectedComponentMk v) fun _ _ h ↦
          ConnectedComponent.sound (hF_reach.symm ▸ h)
        left_inv := fun c ↦ by induction c using Quot.ind with | _ v => rfl
        right_inv := fun c ↦ by induction c using Quot.ind with | _ v => rfl }
  have hF_card := hF_acyc.ncard_edgeSet_add_card_connectedComponent
  rw [hcc_eq, Nat.card_eq_fintype_card] at hF_card
  have hle_ncard : F.edgeSet.ncard ≤ G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite G.edgeSet)
  omega

/-- For all `1 ≤ k ≤ n`, the minimum number of edges in an `n`-vertex graph with majority
$C$-chromatic number `k` is `n - k`. -/
theorem isLeast_edgeCountsWithMC {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsLeast (edgeCountsWithMC n k) (n - k) := by
  classical
  refine ⟨?_, ?_⟩
  · let G₀ := starGraph (none : Option (Fin (n - k))) ⊕g (⊥ : SimpleGraph (Fin (k - 1)))
    have hcard : Fintype.card (Option (Fin (n - k)) ⊕ Fin (k - 1)) = n := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
      omega
    have hmc : majorityCChromaticNum G₀ = k := by
      rw [majorityCChromaticNum_sum, majorityCChromaticNum_starGraph,
        majorityCChromaticNum_bot_eq_card, Fintype.card_fin]
      omega
    have hmem := mem_edgeCountsWithMC_of_iso hcard G₀ hmc
    have hedges : G₀.edgeFinset.card = n - k := by
      rw [card_edgeFinset_sum, card_edgeFinset_starGraph, SimpleGraph.edgeFinset_bot,
        Finset.card_empty, Nat.add_zero]
    rwa [hedges] at hmem
  · rintro m ⟨G, hmc, rfl⟩
    have _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hcc := card_connectedComponent_le_majorityCChromaticNum G
    have hle := card_sub_card_connectedComponent_le_card_edgeFinset G
    rw [Fintype.card_fin] at hle; omega

end MinEdges

/-! ### Chromatic Number vs Majority C-Chromatic Number (`prop:chi-mc`, `thm:chi-mc-n`) -/

section ChromaticComparison

private lemma chromaticNumber_pathGraph_graphPower_mul {k₁ k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) :
    ((pathGraph (k₁ * k₂)).graphPower (k₁ - 1)).chromaticNumber = k₁ := by
  let G := (pathGraph (k₁ * k₂)).graphPower (k₁ - 1)
  apply le_antisymm
  · let C : G.Coloring (Fin k₁) :=
      { toFun := fun v ↦ ⟨v.val % k₁, Nat.mod_lt v.val (by omega)⟩
        map_rel' := fun {u v} hadj hcol ↦ by
          rw [pathGraph_graphPower_adj_iff] at hadj
          obtain ⟨hne, hdist⟩ := hadj
          have hmod : u.val % k₁ = v.val % k₁ := congrArg Fin.val hcol
          have hval_ne : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
          rw [Nat.dist] at hdist
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · have hsub : v.val - u.val < k₁ := by omega
            have hdiv : k₁ ∣ v.val - u.val := (Nat.modEq_iff_dvd' hlt.le).mp hmod
            have hle := Nat.le_of_dvd (by omega) hdiv; omega
          · have hsub : u.val - v.val < k₁ := by omega
            have hdiv : k₁ ∣ u.val - v.val := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
            have hle := Nat.le_of_dvd (by omega) hdiv; omega }
    simpa [G, Fintype.card_fin] using C.colorable.chromaticNumber_le
  · let f : Fin k₁ → Fin (k₁ * k₂) := fun i ↦ ⟨i.val, by nlinarith [i.isLt]⟩
    refine SimpleGraph.le_chromaticNumber_of_pairwise_adj
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) f ?_
    intro i j hij
    rw [pathGraph_graphPower_adj_iff]
    refine ⟨fun h ↦ hij (Fin.ext (by simpa [f] using congrArg Fin.val h)), ?_⟩
    rw [Nat.dist]; have hi := i.isLt; have hj := j.isLt; dsimp [f]; omega

/-- For every two positive integers `k₁` and `k₂`, there exists a finite simple graph `G` with
`G.chromaticNumber = k₁` and `majorityCChromaticNum G = k₂`. -/
theorem exists_chromaticNumber_and_majorityCChromaticNum_eq {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.chromaticNumber = k₁ ∧ majorityCChromaticNum G = k₂ := by
  by_cases h1 : k₁ = 1
  · subst h1
    have _ : Nonempty (Fin k₂) := ⟨⟨0, hk₂⟩⟩
    refine ⟨Fin k₂, inferInstance, (⊥ : SimpleGraph (Fin k₂)), ?_, ?_⟩
    · simp [SimpleGraph.chromaticNumber_bot]
    · rw [majorityCChromaticNum_bot_eq_card, Fintype.card_fin]
  · by_cases h2 : k₂ = 1
    · subst h2
      refine ⟨Fin k₁, inferInstance, (⊤ : SimpleGraph (Fin k₁)), ?_, ?_⟩
      · simp
      · exact majorityCChromaticNum_completeGraph_fin hk₁
    · have hk₁_ge2 : 2 ≤ k₁ := by omega
      have hk₂_ge2 : 2 ≤ k₂ := by omega
      refine ⟨Fin (k₁ * k₂), inferInstance, (pathGraph (k₁ * k₂)).graphPower (k₁ - 1), ?_, ?_⟩
      · exact chromaticNumber_pathGraph_graphPower_mul hk₁_ge2 hk₂_ge2
      · have hk_pos : 1 ≤ k₁ - 1 := by omega
        have hk_mul : k₁ + 1 ≤ k₁ * k₂ := by nlinarith
        rw [majorityCChromaticNum_pathGraph_graphPower hk_pos (by omega),
          show k₁ - 1 + 1 = k₁ by omega, Nat.mul_div_right k₂ (by omega)]

/-- The difference `majorityCChromaticNum G - G.chromaticNumber.toNat` realizes every integer
`d : ℤ`. -/
theorem exists_majorityCChromaticNum_sub_chromaticNumber_eq (d : ℤ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.chromaticNumber ≠ ⊤ ∧
      (majorityCChromaticNum G : ℤ) - (G.chromaticNumber.toNat : ℤ) = d := by
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨V, _, G, hchi, hmc⟩ := exists_chromaticNumber_and_majorityCChromaticNum_eq
      (k₁ := 1) (k₂ := d.toNat + 1) (by omega) (by omega)
    refine ⟨V, inferInstance, G, ?_, ?_⟩
    · rw [hchi]; simp
    · simp only [hmc, hchi, ENat.toNat_natCast]
      have hpos : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd; omega
  · obtain ⟨V, _, G, hchi, hmc⟩ := exists_chromaticNumber_and_majorityCChromaticNum_eq
      (k₁ := (-d).toNat + 1) (k₂ := 1) (by omega) (by omega)
    refine ⟨V, inferInstance, G, ?_, ?_⟩
    · rw [hchi]; exact ENat.natCast_ne_top _
    · simp only [hmc, hchi, ENat.toNat_natCast]
      have hneg : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega); omega

private lemma choose_two_le_card_edgeFinset_of_chromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hchi : G.chromaticNumber = k) :
    k.choose 2 ≤ G.edgeFinset.card := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  obtain ⟨C⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable).mp hchi.le
  have hnot_pred : ¬ G.Colorable (k - 1) := fun hpred ↦ by
    have hle : G.chromaticNumber ≤ (k - 1 : ℕ) := hpred.chromaticNumber_le
    rw [hchi, Nat.cast_le] at hle
    omega
  have hex_edge : ∀ a b : Fin k, a ≠ b →
      ∃ u v : V, G.Adj u v ∧ C u = a ∧ C v = b := by
    intro a b hab
    by_contra hno
    push Not at hno
    let f : Fin k → {c : Fin k // c ≠ b} := fun c ↦
      if h : c = b then ⟨a, hab⟩ else ⟨c, h⟩
    have hf_inj : ∀ {c₁ c₂ : Fin k}, f c₁ = f c₂ →
        c₁ = c₂ ∨ (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a) := fun {c₁ c₂} heq ↦ by
      have hval : (f c₁).1 = (f c₂).1 := congrArg Subtype.val heq
      dsimp only [f] at hval
      split_ifs at hval with h1 h2 h2
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (Or.inr ⟨h1, hval.symm⟩)
      · exact Or.inr (Or.inl ⟨hval, h2⟩)
      · exact Or.inl hval
    let D : G.Coloring {c : Fin k // c ≠ b} :=
      SimpleGraph.Coloring.mk (fun v ↦ f (C v)) fun {u v} hadj heq ↦ by
        rcases hf_inj heq with hsame | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact C.valid hadj hsame
        · exact hno u v hadj hu hv
        · exact hno v u hadj.symm hv hu
    have hcard_sub : Fintype.card {c : Fin k // c ≠ b} = k - 1 := by
      simp [Fintype.card_subtype_compl]
    have hcol_pred : G.Colorable (k - 1) := by
      have h1 := D.colorable; rwa [hcard_sub] at h1
    exact hnot_pred hcol_pred
  have htop_card : (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rw [← htop_card]
  have hex_edge_sym : ∀ e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset,
      ∃ e' ∈ G.edgeFinset, Sym2.map C e' = e := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      obtain ⟨u, v, hadj, hu, hv⟩ := hex_edge a b he
      exact ⟨s(u, v), (SimpleGraph.mem_edgeFinset).mpr hadj, by simp [Sym2.map_mk, hu, hv]⟩
  choose g hg_mem hg_map using fun e : (⊤ : SimpleGraph (Fin k)).edgeFinset ↦
    hex_edge_sym e.1 e.2
  let g' : (⊤ : SimpleGraph (Fin k)).edgeFinset → G.edgeFinset := fun e ↦ ⟨g e, hg_mem e⟩
  have hinj : Function.Injective g' := fun e₁ e₂ heq ↦ Subtype.ext <| by
    have hval : g e₁ = g e₂ := congrArg Subtype.val heq
    rw [← hg_map e₁, ← hg_map e₂, hval]
  have hle_card := Fintype.card_le_of_injective g' hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hle_card; exact hle_card

/-- For every finite simple graph `G` on `V`,
`G.chromaticNumber + majorityCChromaticNum G ≤ Fintype.card V + 1` in `ℕ∞`. -/
theorem chromaticNumber_add_majorityCChromaticNum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.chromaticNumber + (majorityCChromaticNum G : ℕ∞) ≤ Fintype.card V + 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hchi_ne : G.chromaticNumber ≠ ⊤ :=
      (SimpleGraph.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
    have hchi_coe : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber :=
      ENat.natCast_toNat hchi_ne
    let n := Fintype.card V
    let k := G.chromaticNumber.toNat
    let mc := majorityCChromaticNum G
    have hk_pos : 1 ≤ k := by
      have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
      rw [← hchi_coe, Nat.cast_pos] at hpos; exact hpos
    have hk_le : k ≤ n := by
      have hle : G.chromaticNumber ≤ n := SimpleGraph.chromaticNumber_le_card
      rw [← hchi_coe, Nat.cast_le] at hle; exact hle
    have hmc_pos : 1 ≤ mc := one_le_majorityCChromaticNum G
    have hmc_le : mc ≤ n := majorityCChromaticNum_le_card G
    suffices hnat : k + mc ≤ n + 1 by rw [← hchi_coe]; exact_mod_cast hnat
    by_cases hk1 : k = 1
    · omega
    · by_cases hmc1 : mc = 1
      · omega
      · have hk2 : 2 ≤ k := by omega
        have hmc2 : 2 ≤ mc := by omega
        by_contra hlt
        have hr_ge : 2 ≤ n + 2 - k := by omega
        have hr_le : n + 2 - k ≤ mc := by omega
        let eV : V ≃ Fin n := Fintype.equivFin V
        let G' : SimpleGraph (Fin n) := G.map eV
        let eG : G ≃g G' := Iso.map eV G
        have hedges_eq : G.edgeFinset.card = G'.edgeFinset.card := card_edgeFinset_eq_of_iso eG
        have hmc_eq : majorityCChromaticNum G' = mc := (Iso.majorityCChromaticNum_eq eG).symm
        have hlower : k.choose 2 ≤ G.edgeFinset.card :=
          choose_two_le_card_edgeFinset_of_chromaticNumber G hchi_coe.symm
        have hupper : G'.edgeFinset.card ≤ maxEdgesWithMCFormula n (n + 2 - k) := by
          have h := card_edgeFinset_le_of_le_mc (n + 2 - k) hr_ge (Fin n) G'
            (by simpa [Fintype.card_fin] using (by omega : n + 2 - k ≤ n))
            (by rw [hmc_eq]; exact hr_le)
          simpa [Fintype.card_fin] using h
        have hstrict : maxEdgesWithMCFormula n (n + 2 - k) < k.choose 2 := by
          have hsub : n - (n + 2 - k) = k - 2 := by omega
          rw [maxEdgesWithMCFormula, hsub]
          split_ifs with heven
          · rw [show k - 2 + 2 = k by omega]
            have hhalf_pos : 0 < k / 2 := by omega
            have hchoose_pos : 0 < k.choose 2 := by
              rw [Nat.choose_two_right]
              have hk_sub : 1 ≤ k - 1 := by omega
              have hmul : 2 ≤ k * (k - 1) := by nlinarith
              omega
            omega
          · rw [show k - 2 + 1 = k - 1 by omega]
            have hid : (k - 1).choose 2 + (k - 1) = k.choose 2 := by
              obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              rw [hk', show k' + 1 - 1 = k' by omega]
              simpa [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ k' 1).symm
            omega
        omega

/-- Natural-number form of the sharp sum bound: for every finite simple graph `G` on `V`,
`G.chromaticNumber.toNat + majorityCChromaticNum G ≤ Fintype.card V + 1`. -/
theorem chromaticNumber_toNat_add_majorityCChromaticNum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.chromaticNumber.toNat + majorityCChromaticNum G ≤ Fintype.card V + 1 := by
  have h := chromaticNumber_add_majorityCChromaticNum_le G
  have hchi_ne : G.chromaticNumber ≠ ⊤ :=
    (SimpleGraph.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hchi_coe : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat hchi_ne
  rw [← hchi_coe] at h
  exact_mod_cast h

/-- For every `n ≥ 1`, both `(⊤ : SimpleGraph (Fin n))` and `(⊥ : SimpleGraph (Fin n))` attain
`G.chromaticNumber.toNat + majorityCChromaticNum G = n + 1`. -/
theorem chromaticNumber_add_majorityCChromaticNum_sharpness {n : ℕ} (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).chromaticNumber.toNat +
        majorityCChromaticNum (⊤ : SimpleGraph (Fin n)) = n + 1) ∧
      ((⊥ : SimpleGraph (Fin n)).chromaticNumber.toNat +
        majorityCChromaticNum (⊥ : SimpleGraph (Fin n)) = n + 1) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast,
      majorityCChromaticNum_completeGraph_fin hn]
  · rw [SimpleGraph.chromaticNumber_bot, majorityCChromaticNum_bot_eq_card, Fintype.card_fin]
    simp [add_comm]

end ChromaticComparison

end Papers.arxiv_2604_20752
