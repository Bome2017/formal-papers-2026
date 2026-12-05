module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455 (v1),
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Algorithm
public import Papers.arxiv_2601_18455.ExtremalTablesOrder7
public import Papers.arxiv_2601_18455.LargeLowerBound
public import Papers.arxiv_2601_18455.SmallLowerBound

/-!
# Main Theorems and Extremal Families for $3$-Uniform Berge-$K_4$ Saturation

This top-level integration module combines the upper bounds (`Gadget`), small-order exact
values and tables (`ExtremalTablesSmall`, `ExtremalTablesOrder7`, `SmallLowerBound`), the
large-order lower bound for `n ≥ 96` (`LargeLowerBound`), and the repaired search algorithms
(`Algorithm`) to establish Theorem 1.2 (`\label{mainthm}`), the partial resolution of Problem 1.1
for odd `n`, and explicit families of pairwise non-isomorphic extremal hypergraphs for all `n ≥ 96`
and `5 ≤ n ≤ 8` in `arXiv:2601.18455v1`, proved under standard Lean axioms.

## Main declarations

- **Exact saturation values (Theorem 1.2 & Problem 1.1)**:
  `Papers.«arxiv-2601.18455».theorem_1_2_saturation_values`,
  `Papers.«arxiv-2601.18455».problem_1_1_odd_resolved`.
- **Extremal hypergraph multiplicity (`n ≥ 96` and `5 ≤ n ≤ 8`)**:
  `Papers.«arxiv-2601.18455».oddExtremalFamily9`,
  `Papers.«arxiv-2601.18455».evenExtremalFamily5`,
  `Papers.«arxiv-2601.18455».exists_many_nonIso_extremal_of_ge_ninetySix`,
  `Papers.«arxiv-2601.18455».theorem_1_2`.
- **Concluding conjecture (Section 5)**:
  `Papers.«arxiv-2601.18455».sat3BergeK4GeSevenConjecture`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 1: Problem 1.1 (`problem_1_1_odd_resolved`),
  Theorem 1.2 (`\label{mainthm}`: `theorem_1_2_saturation_values`, `theorem_1_2`).
- `saturation_numbers_for_Berge_K4-260126.tex`, Section 3.3 (`Sec: pf of main thm`):
  `exists_many_nonIso_extremal_of_ge_ninetySix`.
- `saturation_numbers_for_Berge_K4-260126.tex`, Section 5 (`Sec: Conclusion`):
  `sat3BergeK4GeSevenConjecture`.

## Formalization notes

- Section 4, Algorithm 3 (`\label{alg:is_berge_k4_saturated}`): literal threshold `< 3` on
  `commonNeighbors` produces false negatives (witnessed by `alg3Literal_order5No1_counterexample`
  in `Algorithm.lean`), repaired cleanly to `< 2` (`alg3RepairedIsBergeK4Saturated_eq_true_iff`).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Exact saturation numbers: Theorem 1.2 and Problem 1.1 -/

section ExactValues

/-- Exact saturation values from Theorem 1.2 (`\label{mainthm}`) of `arXiv:2601.18455v1`:
`sat_3(n, Berge-K_4) = n` for `n ∈ {5, 7, 8}` and `n ≥ 96`, while `sat_3(6, Berge-K_4) = 5`. -/
theorem theorem_1_2_saturation_values :
    bergeSaturationNumber 3 5 bergeK4Graph = 5 ∧
    bergeSaturationNumber 3 6 bergeK4Graph = 5 ∧
    bergeSaturationNumber 3 7 bergeK4Graph = 7 ∧
    bergeSaturationNumber 3 8 bergeK4Graph = 8 ∧
    ∀ n : ℕ, 96 ≤ n → bergeSaturationNumber 3 n bergeK4Graph = n :=
  ⟨bergeSaturationNumber_five_eq_five,
   bergeSaturationNumber_six_eq_five,
   bergeSaturationNumber_seven_eq_seven,
   bergeSaturationNumber_eight_eq_eight,
   fun _ hn ↦ bergeSaturationNumber_eq_self_of_ge_ninetySix hn⟩

/-- Resolution of Problem 1.1 (`\cite{EKNS2024}`) for odd `n ∈ {5, 7}` and all odd `n ≥ 96`. -/
theorem problem_1_1_odd_resolved {n : ℕ} (hodd : Odd n) (hn : n = 5 ∨ n = 7 ∨ 96 ≤ n) :
    bergeSaturationNumber 3 n bergeK4Graph = n := by
  rcases hn with rfl | rfl | hn96
  · exact bergeSaturationNumber_five_eq_five
  · exact bergeSaturationNumber_seven_eq_seven
  · exact bergeSaturationNumber_eq_self_of_ge_ninetySix hn96

/-- Concluding conjecture from Section 5 of `arXiv:2601.18455v1`:
`sat_3(n, Berge-K_4) = n` holds for every integer `n ≥ 7`. -/
@[expose] def sat3BergeK4GeSevenConjecture : Prop :=
  ∀ n : ℕ, 7 ≤ n → bergeSaturationNumber 3 n bergeK4Graph = n

end ExactValues

/-! ### Many non-isomorphic extremal hypergraphs for `n ≥ 96` -/

section NonIsomorphicExtremalFamilies

private def extendFinBase {a : ℕ} (n : ℕ) (h : a + (n - a) / 2 * 2 = n)
    (B : UniformHypergraph 3 (Fin a)) (u v : Fin a) (huv : u ≠ v) :
    UniformHypergraph 3 (Fin n) :=
  (addTCopies B u v huv ((n - a) / 2)).mapEquiv (gadgetFinEquiv a ((n - a) / 2) n h)

private lemma extendFinBase_isBergeSaturated_and_card {a : ℕ} (n : ℕ)
    (h : a + (n - a) / 2 * 2 = n) {B : UniformHypergraph 3 (Fin a)} {u v : Fin a}
    (hsat : B.IsBergeSaturated bergeK4Graph) (hcard : #B.edges = a) (hcan : CanAddT B u v) :
    (extendFinBase n h B u v hcan.ne).IsBergeSaturated bergeK4Graph ∧
      #(extendFinBase n h B u v hcan.ne).edges = n := by
  rw [extendFinBase]
  refine ⟨((isoMapEquiv _ _).isBergeSaturated_iff).mp
    (canAddT_addTCopies_nat hsat hcan _), ?_⟩
  rw [card_edges_mapEquiv, card_edges_addTCopies, hcard]
  omega

private lemma extendFinBase_not_isIso {a : ℕ} (n : ℕ) (h : a + (n - a) / 2 * 2 = n)
    (hk : 1 ≤ (n - a) / 2) {B₁ B₂ : UniformHypergraph 3 (Fin a)} {u₁ v₁ u₂ v₂ : Fin a}
    {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂}
    (ht₁ : ¬ HasDegTwoTwin B₁) (ht₂ : ¬ HasDegTwoTwin B₂)
    (hu₁ : 2 ≤ B₁.degree u₁) (hv₁ : 2 ≤ B₁.degree v₁)
    (hu₂ : 2 ≤ B₂.degree u₂) (hv₂ : 2 ≤ B₂.degree v₂)
    (hnot : ¬ B₁.IsIso B₂) :
    ¬ (extendFinBase n h B₁ u₁ v₁ h₁).IsIso (extendFinBase n h B₂ u₂ v₂ h₂) := by
  intro hiso
  rcases isIso_iff.mp hiso with ⟨eG⟩
  have heBase : (addTCopies B₁ u₁ v₁ h₁ ((n - a) / 2)).IsIso
      (addTCopies B₂ u₂ v₂ h₂ ((n - a) / 2)) :=
    isIso_iff.mpr ⟨((isoMapEquiv _ _).trans eG).trans (isoMapEquiv _ _).symm⟩
  exact hnot (addTCopies_isIso_imp_base_isIso ht₁ ht₂ hu₁ hv₁ hu₂ hv₂ hk heBase)

private def extendOrder7Entry (n : ℕ) (h : 7 + (n - 7) / 2 * 2 = n)
    (entry : { e : UniformHypergraph 3 (Fin 7) × Fin 7 × Fin 7 //
      e ∈ order7TwinFreeExtendable }) : UniformHypergraph 3 (Fin n) :=
  extendFinBase n h entry.1.1 entry.1.2.1 entry.1.2.2
    (tableOrder7_twinFree_extendable entry.1 entry.2).2.2.2.1.ne

/-- Explicit `9`-element list of `n`-vertex hypergraphs constructed from `order7TwinFreeExtendable`
for odd `n ≥ 9`. -/
def oddExtremalFamily9 (n : ℕ) (hn : 9 ≤ n) (hodd : Odd n) :
    List (UniformHypergraph 3 (Fin n)) :=
  let h : 7 + (n - 7) / 2 * 2 = n := by obtain ⟨m, rfl⟩ := hodd; omega
  order7TwinFreeExtendable.attach.map fun entry ↦ extendOrder7Entry n h entry

/-- `oddExtremalFamily9 n hn hodd` has length `9`. -/
theorem oddExtremalFamily9_length (n : ℕ) (hn : 9 ≤ n) (hodd : Odd n) :
    (oddExtremalFamily9 n hn hodd).length = 9 := by
  rw [oddExtremalFamily9, List.length_map, List.length_attach, order7TwinFreeExtendable_length]

/-- Every hypergraph in `oddExtremalFamily9 n hn hodd` is Berge-$K_4$-saturated with `n` edges. -/
theorem oddExtremalFamily9_saturated_and_card_edges (n : ℕ) (hn : 9 ≤ n) (hodd : Odd n) :
    ∀ H ∈ oddExtremalFamily9 n hn hodd, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = n := by
  intro H hH
  rw [oddExtremalFamily9, List.mem_map] at hH
  rcases hH with ⟨⟨entry, hentry⟩, _, rfl⟩
  have hprops := tableOrder7_twinFree_extendable entry hentry
  exact extendFinBase_isBergeSaturated_and_card n (by obtain ⟨m, rfl⟩ := hodd; omega)
    hprops.2.1 hprops.2.2.1 hprops.2.2.2.1

/-- The `9` hypergraphs in `oddExtremalFamily9 n hn hodd` are pairwise non-isomorphic. -/
theorem oddExtremalFamily9_pairwise_not_isIso (n : ℕ) (hn : 9 ≤ n) (hodd : Odd n) :
    (oddExtremalFamily9 n hn hodd).Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
  have hk : 1 ≤ (n - 7) / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  have hsum : 7 + (n - 7) / 2 * 2 = n := by obtain ⟨m, rfl⟩ := hodd; omega
  have hpw : (order7TwinFreeExtendable.attach.map (fun e ↦ e.1.1)).Pairwise
      (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
    have hmap : order7TwinFreeExtendable.attach.map (fun e ↦ e.1.1) =
        order7TwinFreeExtendable.map Prod.fst := by
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    rw [hmap]
    exact order7TwinFreeExtendable_pairwise_not_isIso
  rw [oddExtremalFamily9, List.pairwise_map]
  rw [List.pairwise_map] at hpw
  exact hpw.imp fun {e₁ e₂} hnot ↦ by
    have hp₁ := tableOrder7_twinFree_extendable e₁.1 e₁.2
    have hp₂ := tableOrder7_twinFree_extendable e₂.1 e₂.2
    exact extendFinBase_not_isIso n hsum hk hp₁.2.2.2.2.1 hp₂.2.2.2.2.1
      hp₁.2.2.2.2.2.1 hp₁.2.2.2.2.2.2 hp₂.2.2.2.2.2.1 hp₂.2.2.2.2.2.2 hnot

/-- The `5` twin-free extendable Order-`8` bases `(H, u, v)` from `ExtremalTablesSmall.lean`. -/
@[expose] def order8TwinFreeExtendable : List (UniformHypergraph 3 (Fin 8) × Fin 8 × Fin 8) :=
  [ (order8No11, 0, 3), (order8No12, 0, 4), (order8No13, 0, 4),
    (order8No14, 0, 3), (order8No15, 0, 3) ]

private lemma order8TwinFreeExtendable_props :
    ∀ entry ∈ order8TwinFreeExtendable,
      entry.1.IsBergeSaturated bergeK4Graph ∧ #entry.1.edges = 8 ∧
      CanAddT entry.1 entry.2.1 entry.2.2 ∧ ¬ HasDegTwoTwin entry.1 ∧
      2 ≤ entry.1.degree entry.2.1 ∧ 2 ≤ entry.1.degree entry.2.2 := by
  intro entry hmem
  have hsat8 := tableOrder8List_saturated_and_card_edges
  have hnt := order8_not_hasDegTwoTwin
  have hcan := order8_canAddT_positive
  have hdeg := order8_twinFreeExtendable_degrees_ge_two
  rw [order8TwinFreeExtendable] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · refine ⟨(hsat8 _ (by rw [tableOrder8List_def]; simp)).1,
      (hsat8 _ (by rw [tableOrder8List_def]; simp)).2,
      hcan.2.2.2.2.2.1, hnt _ (by simp), hdeg.1.1, hdeg.1.2⟩
  · refine ⟨(hsat8 _ (by rw [tableOrder8List_def]; simp)).1,
      (hsat8 _ (by rw [tableOrder8List_def]; simp)).2,
      hcan.2.2.2.2.2.2.1, hnt _ (by simp), hdeg.2.1.1, hdeg.2.1.2⟩
  · refine ⟨(hsat8 _ (by rw [tableOrder8List_def]; simp)).1,
      (hsat8 _ (by rw [tableOrder8List_def]; simp)).2,
      hcan.2.2.2.2.2.2.2.1, hnt _ (by simp), hdeg.2.2.1.1, hdeg.2.2.1.2⟩
  · refine ⟨(hsat8 _ (by rw [tableOrder8List_def]; simp)).1,
      (hsat8 _ (by rw [tableOrder8List_def]; simp)).2,
      hcan.2.2.2.2.2.2.2.2.1, hnt _ (by simp), hdeg.2.2.2.1.1, hdeg.2.2.2.1.2⟩
  · refine ⟨(hsat8 _ (by rw [tableOrder8List_def]; simp)).1,
      (hsat8 _ (by rw [tableOrder8List_def]; simp)).2,
      hcan.2.2.2.2.2.2.2.2.2, hnt _ (by simp), hdeg.2.2.2.2.1, hdeg.2.2.2.2.2⟩

private lemma order8TwinFreeExtendable_pairwise_not_isIso :
    (order8TwinFreeExtendable.map Prod.fst).Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
  have hpw := tableOrder8List_pairwise_not_isIso
  rw [tableOrder8List_def] at hpw
  have h11 : [order8No11, order8No12, order8No13, order8No14, order8No15].Pairwise
      (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
    have hsub : [order8No11, order8No12, order8No13, order8No14, order8No15].Sublist
        [order8No1, order8No2, order8No3, order8No4, order8No5, order8No6, order8No7, order8No8,
         order8No9, order8No10, order8No11, order8No12, order8No13, order8No14, order8No15,
         order8No16, order8No17] :=
      .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
        (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
          (.cons _ (.cons _ .slnil))))))))))))))))
    exact hpw.sublist hsub
  simpa [order8TwinFreeExtendable] using h11

private def extendOrder8Entry (n : ℕ) (h : 8 + (n - 8) / 2 * 2 = n)
    (entry : { e : UniformHypergraph 3 (Fin 8) × Fin 8 × Fin 8 //
      e ∈ order8TwinFreeExtendable }) : UniformHypergraph 3 (Fin n) :=
  extendFinBase n h entry.1.1 entry.1.2.1 entry.1.2.2
    (order8TwinFreeExtendable_props entry.1 entry.2).2.2.1.ne

/-- Explicit `5`-element list of `n`-vertex hypergraphs constructed from `order8TwinFreeExtendable`
for even `n ≥ 10`. -/
def evenExtremalFamily5 (n : ℕ) (hn : 10 ≤ n) (heven : Even n) :
    List (UniformHypergraph 3 (Fin n)) :=
  let h : 8 + (n - 8) / 2 * 2 = n := by obtain ⟨m, rfl⟩ := heven; omega
  order8TwinFreeExtendable.attach.map fun entry ↦ extendOrder8Entry n h entry

/-- `evenExtremalFamily5 n hn heven` has length `5`. -/
theorem evenExtremalFamily5_length (n : ℕ) (hn : 10 ≤ n) (heven : Even n) :
    (evenExtremalFamily5 n hn heven).length = 5 := by
  rw [evenExtremalFamily5, List.length_map, List.length_attach, order8TwinFreeExtendable]; rfl

/-- Every hypergraph in `evenExtremalFamily5 n hn heven` is Berge-$K_4$-saturated with `n` edges. -/
theorem evenExtremalFamily5_saturated_and_card_edges (n : ℕ) (hn : 10 ≤ n) (heven : Even n) :
    ∀ H ∈ evenExtremalFamily5 n hn heven, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = n := by
  intro H hH
  rw [evenExtremalFamily5, List.mem_map] at hH
  rcases hH with ⟨⟨entry, hentry⟩, _, rfl⟩
  have hprops := order8TwinFreeExtendable_props entry hentry
  exact extendFinBase_isBergeSaturated_and_card n (by obtain ⟨m, rfl⟩ := heven; omega)
    hprops.1 hprops.2.1 hprops.2.2.1

/-- The `5` hypergraphs in `evenExtremalFamily5 n hn heven` are pairwise non-isomorphic. -/
theorem evenExtremalFamily5_pairwise_not_isIso (n : ℕ) (hn : 10 ≤ n) (heven : Even n) :
    (evenExtremalFamily5 n hn heven).Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
  have hk : 1 ≤ (n - 8) / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  have hsum : 8 + (n - 8) / 2 * 2 = n := by obtain ⟨m, rfl⟩ := heven; omega
  have hpw : (order8TwinFreeExtendable.attach.map (fun e ↦ e.1.1)).Pairwise
      (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) := by
    have hmap : order8TwinFreeExtendable.attach.map (fun e ↦ e.1.1) =
        order8TwinFreeExtendable.map Prod.fst := by
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    rw [hmap]
    exact order8TwinFreeExtendable_pairwise_not_isIso
  rw [evenExtremalFamily5, List.pairwise_map]
  rw [List.pairwise_map] at hpw
  exact hpw.imp fun {e₁ e₂} hnot ↦ by
    have hp₁ := order8TwinFreeExtendable_props e₁.1 e₁.2
    have hp₂ := order8TwinFreeExtendable_props e₂.1 e₂.2
    exact extendFinBase_not_isIso n hsum hk hp₁.2.2.2.1 hp₂.2.2.2.1
      hp₁.2.2.2.2.1 hp₁.2.2.2.2.2 hp₂.2.2.2.2.1 hp₂.2.2.2.2.2 hnot

/-- For every `n ≥ 96`, there exist at least `5` (and for odd `n`, at least `9`) pairwise
non-isomorphic extremal Berge-$K_4$-saturated `3`-uniform hypergraphs on `Fin n`. -/
theorem exists_many_nonIso_extremal_of_ge_ninetySix {n : ℕ} (hn : 96 ≤ n) :
    ∃ Hs : List (UniformHypergraph 3 (Fin n)),
      5 ≤ Hs.length ∧
      Hs.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) ∧
      ∀ H ∈ Hs, H.IsBergeSaturated bergeK4Graph ∧
        #H.edges = bergeSaturationNumber 3 n bergeK4Graph := by
  have hsatn := bergeSaturationNumber_eq_self_of_ge_ninetySix hn
  rcases Nat.even_or_odd n with heven | hodd
  · refine ⟨evenExtremalFamily5 n (by omega) heven, ?_,
      evenExtremalFamily5_pairwise_not_isIso n (by omega) heven, fun H hH ↦ ?_⟩
    · rw [evenExtremalFamily5_length]
    · rcases evenExtremalFamily5_saturated_and_card_edges n (by omega) heven H hH with ⟨hs, hc⟩
      exact ⟨hs, hc.trans hsatn.symm⟩
  · refine ⟨oddExtremalFamily9 n (by omega) hodd, ?_,
      oddExtremalFamily9_pairwise_not_isIso n (by omega) hodd, fun H hH ↦ ?_⟩
    · rw [oddExtremalFamily9_length]; decide
    · rcases oddExtremalFamily9_saturated_and_card_edges n (by omega) hodd H hH with ⟨hs, hc⟩
      exact ⟨hs, hc.trans hsatn.symm⟩

/-- Full statement of Theorem 1.2 (`\label{mainthm}`) of `arXiv:2601.18455v1`: exact saturation
numbers for `n ∈ {5, 6, 7, 8}` and `n ≥ 96`, together with multiple pairwise non-isomorphic
extremal hypergraphs for `n ∈ {5, 7, 8}` and every `n ≥ 96`. -/
theorem theorem_1_2 :
    (bergeSaturationNumber 3 5 bergeK4Graph = 5 ∧
      bergeSaturationNumber 3 6 bergeK4Graph = 5 ∧
      bergeSaturationNumber 3 7 bergeK4Graph = 7 ∧
      bergeSaturationNumber 3 8 bergeK4Graph = 8 ∧
      ∀ n : ℕ, 96 ≤ n → bergeSaturationNumber 3 n bergeK4Graph = n) ∧
    (tableOrder5List.length = 6 ∧
      tableOrder5List.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) ∧
      ∀ H ∈ tableOrder5List, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = 5) ∧
    (tableOrder7List.length = 48 ∧
      tableOrder7List.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) ∧
      ∀ H ∈ tableOrder7List, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = 7) ∧
    (tableOrder8List.length = 17 ∧
      tableOrder8List.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) ∧
      ∀ H ∈ tableOrder8List, H.IsBergeSaturated bergeK4Graph ∧ #H.edges = 8) ∧
    (∀ n : ℕ, 96 ≤ n → ∃ Hs : List (UniformHypergraph 3 (Fin n)),
      5 ≤ Hs.length ∧ Hs.Pairwise (fun H₁ H₂ ↦ ¬ H₁.IsIso H₂) ∧
      ∀ H ∈ Hs, H.IsBergeSaturated bergeK4Graph ∧
        #H.edges = bergeSaturationNumber 3 n bergeK4Graph) :=
  ⟨theorem_1_2_saturation_values,
   ⟨tableOrder5List_length, tableOrder5List_pairwise_not_isIso,
     tableOrder5List_saturated_and_card_edges⟩,
   ⟨tableOrder7List_length, tableOrder7List_pairwise_not_isIso,
     tableOrder7List_saturated_and_card_edges⟩,
   ⟨tableOrder8List_length, tableOrder8List_pairwise_not_isIso,
     tableOrder8List_saturated_and_card_edges⟩,
   fun _ hn ↦ exists_many_nonIso_extremal_of_ge_ninetySix hn⟩

end NonIsomorphicExtremalFamilies

end Papers.arxiv_2601_18455
