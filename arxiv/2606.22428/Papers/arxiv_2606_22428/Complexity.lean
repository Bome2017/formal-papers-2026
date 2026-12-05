module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Limited
public import PaperLib.Computability.Complexity.DominatingSet
public import Papers.arxiv_2606_22428.ComplexityGadget

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.ThreeSAT

/-!
# Computational Complexity of `k`-Limited Domination

Formalization of Section 3 and Open Problem 1 in Section 5 of Aleksandra Tepeh,
*On $k$-limited domination: complexity and Cartesian products*
(`k-limited-CP-1102026.tex`, `arXiv:2606.22428v2`), under standard
Lean axioms:

1. Decision language `kLimitedDominatingSetLanguage` (`Table 1`), characterization via
`SimpleGraph.kLimitedDominationNumber`, concrete
   non-vacuity witnesses, and $\mathrm{NP}$ membership
   (`Papers.arxiv_2606_22428.kLimitedDominatingSetLanguage_inNP`) for all `k : ℕ`.
2. Tepeh's polynomial-time edge-subdivision gadget reduction
   `Papers.arxiv_2606_22428.tepehReduction` for every `k ≥ 2`, membership
   equivalence (`Papers.arxiv_2606_22428.tepehReduction_mem_iff`), and deterministic
   polynomial-time computability (`Papers.arxiv_2606_22428.computableInPolyTime_tepehReduction`).
3. Unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and $\mathrm{P} = \mathrm{NP}$
   collapse criteria for `Papers.arxiv_2606_22428.kLimitedDominatingSetLanguage k` for every
   `k ≥ 2` (`Papers.arxiv_2606_22428.theorem_kLimitedDominatingSet_isNPComplete`).
4. Concluding Open Problem 1 (`OneLimitedDominationNPCompleteProblem`) asking whether
`1`-Limited Dominating Set is $\mathrm{NP}$-complete,
   together with its equivalence to $\mathrm{NP}$-hardness.

## Main declarations

- **Language & $\mathrm{NP}$ membership**:
  `Papers.arxiv_2606_22428.kLimitedDominatingSetLanguage`,
  `Papers.arxiv_2606_22428.mem_kLimitedDominatingSetLanguage_iff_kLimitedDominationNumber_le`,
  `Papers.arxiv_2606_22428.yesWitnessDominatingSet_mem_kLimited`,
  `Papers.arxiv_2606_22428.noWitnessDominatingSet_not_mem_kLimited`,
  `Papers.arxiv_2606_22428.exists_mem_and_not_mem_kLimitedDominatingSetLanguage`,
  `Papers.arxiv_2606_22428.kLimitedDominatingSetLanguage_inNP`.
- **Tepeh's gadget reduction**:
  `Papers.arxiv_2606_22428.tepehReduction_mem_iff`,
  `Papers.arxiv_2606_22428.computableInPolyTime_tepehReduction`,
  `Papers.arxiv_2606_22428.tepehPosReduction`,
  `Papers.arxiv_2606_22428.tepehPosReduction_mem_iff`,
  `Papers.arxiv_2606_22428.computableInPolyTime_tepehPosReduction`.
- **$\mathrm{NP}$-completeness for `k ≥ 2`**:
  `Papers.arxiv_2606_22428.polyTimeManyOneReducible_posDominatingSet_kLimited`,
  `Papers.arxiv_2606_22428.polyTimeManyOneReducible_threeSAT_kLimited`,
  `Papers.arxiv_2606_22428.theorem_kLimitedDominatingSet_isNPHard`,
  `Papers.arxiv_2606_22428.theorem_kLimitedDominatingSet_isNPComplete`,
  `Papers.arxiv_2606_22428.inP_kLimitedDominatingSetLanguage_iff_eq`.
- **Open Problem 1 (`k = 1`)**:
  `Papers.arxiv_2606_22428.OneLimitedDominationNPCompleteProblem`,
  `Papers.arxiv_2606_22428.oneLimitedDominationNPCompleteProblem_iff_isNPHard`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Sections 3 and 5):
- `Table 1` (`\label{tabela}`, lines 280–291):
  `Papers.arxiv_2606_22428.kLimitedDominatingSetLanguage`,
  `Papers.arxiv_2606_22428.kLimitedDominatingSetLanguage_inNP`.
- `\label{NP:k>1}` (lines 391–610):
  `Papers.arxiv_2606_22428.tepehReduction_mem_iff`,
  `Papers.arxiv_2606_22428.computableInPolyTime_tepehReduction`.
- `\label{prop:NPk}` (lines 614–617):
  `Papers.arxiv_2606_22428.theorem_kLimitedDominatingSet_isNPHard`,
  `Papers.arxiv_2606_22428.theorem_kLimitedDominatingSet_isNPComplete`,
  `Papers.arxiv_2606_22428.inP_kLimitedDominatingSetLanguage_iff_eq`.
- Section 5, Problem 1 (`\label{sec:conclusion}`, lines 1083–1085):
  `Papers.arxiv_2606_22428.OneLimitedDominationNPCompleteProblem`,
  `Papers.arxiv_2606_22428.oneLimitedDominationNPCompleteProblem_iff_isNPHard`.
-/

public section

namespace Papers.arxiv_2606_22428

open Computability

/-! ### 1. `k`-Limited Dominating Set Language and $\mathrm{NP}$ Membership -/

/-- The **$k$-Limited Dominating Set** decision language: instances `I = (⟨n, G⟩, ℓ)` with
positive target `1 ≤ ℓ` such that `G` admits a `k`-limited dominating vertex finset `D` of
cardinality at most `ℓ`. -/
def kLimitedDominatingSetLanguage (k : ℕ) : Set DominatingSetInstance :=
  {I | 1 ≤ I.2 ∧ ∃ D : Finset (Fin I.1.1),
    I.1.2.IsKLimitedDominatingSet k (D : Set (Fin I.1.1)) ∧ D.card ≤ I.2}

lemma kLimitedDominatingSetLanguage_def (k : ℕ) :
    kLimitedDominatingSetLanguage k =
      {I : DominatingSetInstance | 1 ≤ I.2 ∧ ∃ D : Finset (Fin I.1.1),
        I.1.2.IsKLimitedDominatingSet k (D : Set (Fin I.1.1)) ∧ D.card ≤ I.2} := by rfl

@[simp, grind =]
lemma mem_kLimitedDominatingSetLanguage_iff {k : ℕ} {I : DominatingSetInstance} :
    I ∈ kLimitedDominatingSetLanguage k ↔
      1 ≤ I.2 ∧ ∃ D : Finset (Fin I.1.1),
        I.1.2.IsKLimitedDominatingSet k (D : Set (Fin I.1.1)) ∧ D.card ≤ I.2 := by rfl

/-- Characterization of `kLimitedDominatingSetLanguage k` via
`SimpleGraph.kLimitedDominationNumber`: `(G, ℓ)` belongs to `kLimitedDominatingSetLanguage k` if
and only if `1 ≤ ℓ` and `G.2.kLimitedDominationNumber k ≤ ℓ`. -/
theorem mem_kLimitedDominatingSetLanguage_iff_kLimitedDominationNumber_le (k : ℕ)
    (I : DominatingSetInstance) :
    I ∈ kLimitedDominatingSetLanguage k ↔ 1 ≤ I.2 ∧ I.1.2.kLimitedDominationNumber k ≤ I.2 := by
  rw [mem_kLimitedDominatingSetLanguage_iff]
  exact ⟨fun ⟨h1, _, hD, hle⟩ ↦
      ⟨h1, (I.1.2.kLimitedDominationNumber_le_of_isKLimitedDominatingSet hD).trans hle⟩,
    fun ⟨h1, hle⟩ ↦
      let ⟨D, hD, hcard⟩ := I.1.2.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k
      ⟨h1, D, hD, hcard.le.trans hle⟩⟩

/-- For every `1 ≤ k`, `yesWitnessDominatingSet = (⟨2, ⊤⟩, 1)` belongs to
`kLimitedDominatingSetLanguage k`. -/
theorem yesWitnessDominatingSet_mem_kLimited {k : ℕ} (hk : 1 ≤ k) :
    yesWitnessDominatingSet ∈ kLimitedDominatingSetLanguage k := by
  rw [mem_kLimitedDominatingSetLanguage_iff]
  have h1 : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
  have hdom : (⊤ : SimpleGraph (Fin 2)).IsKLimitedDominatingSet k
      (({(0 : Fin 2)} : Finset (Fin 2)) : Set (Fin 2)) := by
    rw [SimpleGraph.isKLimitedDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · fin_cases u
      · exact (hu (by simp)).elim
      · exact ⟨0, by simp, by simp⟩
    · have hu0 : u = 0 := by simpa using hu
      subst hu0
      have hsub : ((⊤ : SimpleGraph (Fin 2)).neighborSet 0 \
          (({0} : Finset (Fin 2)) : Set (Fin 2))) ⊆ ({1} : Set (Fin 2)) := by
        intro v hv
        fin_cases v
        · exact (hv.2 (by simp)).elim
        · simp
      exact (Set.encard_le_encard hsub).trans (by simpa using h1)
  exact ⟨one_le_target_yesWitnessDominatingSet, {(0 : Fin 2)}, hdom,
    (Finset.card_singleton (0 : Fin 2)).le⟩

/-- For every `k : ℕ`, `noWitnessDominatingSet = (⟨2, ⊥⟩, 1)` does not belong to
`kLimitedDominatingSetLanguage k`. -/
theorem noWitnessDominatingSet_not_mem_kLimited (k : ℕ) :
    noWitnessDominatingSet ∉ kLimitedDominatingSetLanguage k := by
  rw [mem_kLimitedDominatingSetLanguage_iff]
  rintro ⟨_, D, hD, hcard⟩
  exact noWitnessDominatingSet_not_mem ⟨D, hD.isDominatingSet, hcard⟩

/-- Non-vacuity: for every `k : ℕ`, `kLimitedDominatingSetLanguage k` contains both a positive
instance and a negative instance with positive target `1 ≤ I.2`. -/
theorem exists_mem_and_not_mem_kLimitedDominatingSetLanguage (k : ℕ) :
    ∃ I₁ I₂ : DominatingSetInstance,
      1 ≤ I₁.2 ∧ 1 ≤ I₂.2 ∧
        I₁ ∈ kLimitedDominatingSetLanguage k ∧ I₂ ∉ kLimitedDominatingSetLanguage k := by
  refine ⟨(⟨1, ⊥⟩, 1), noWitnessDominatingSet, le_rfl, one_le_target_noWitnessDominatingSet,
    ?_, noWitnessDominatingSet_not_mem_kLimited k⟩
  rw [mem_kLimitedDominatingSetLanguage_iff]
  refine ⟨le_rfl, Finset.univ, ?_, by simp⟩
  rw [Finset.coe_univ]
  exact SimpleGraph.isKLimitedDominatingSet_univ ⊥ k

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Counting elements of `List.range n` satisfying a Boolean predicate `p : Fin n → Bool` matches
`Finset.univ.filter`. -/
lemma count_range_finset_filter_tepeh (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hlen, hmap, List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr fun u _ ↦ by simp [u.2])

/-- Counting neighbors of `u` outside `D` via row-major adjacency bits matches
`(G.2.neighborFinset u \ D).card`. -/
lemma count_range_neighbor_sdiff_tepeh (G : SimpleGraph.FinGraph) (w : List Bool)
    (D : Finset (Fin G.1)) (hw : ∀ {idx : ℕ} (h : idx < G.1),
      w.getD idx false = decide (⟨idx, h⟩ ∈ D)) (u : Fin G.1) :
    let _ := Classical.decRel G.2.Adj
    ((List.range G.1).filter (fun v ↦ !(w.getD v false) &&
      (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v) false)).length =
      (G.2.neighborFinset u \ D).card := by
  classical
  have hflt : (List.range G.1).filter (fun v ↦ !(w.getD v false) &&
      (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v) false) =
      (List.range G.1).filter (fun v ↦ if hv : v < G.1 then
        decide (⟨v, hv⟩ ∈ G.2.neighborFinset u \ D) else false) :=
    List.filter_congr fun v hv_mem ↦ by
      have hv := List.mem_range.mp hv_mem
      rw [hw hv]; simp only [hv, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        encodeFinGraph_getD_eq_true_iff_tepeh G u.2 hv, decide_eq_true_eq,
        Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hflt, count_range_finset_filter_tepeh G.1
    (fun x ↦ decide (x ∈ G.2.neighborFinset u \ D))]
  congr 1; ext x; simp

/-- For every `k : ℕ`, `kLimitedDominatingSetLanguage k` belongs to `InNP encodeDominatingSet`. -/
theorem kLimitedDominatingSetLanguage_inNP (k : ℕ) :
    InNP encodeDominatingSet (kLimitedDominatingSetLanguage k) := by
  classical
  let enc := encodeProdList encodeDominatingSet (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc id
      (fun p : DominatingSetInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_dominatingSet).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_dominatingSet
  have htarget : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_dominatingSet
  have hw : ComputableInPolyTime enc id (fun p : DominatingSetInstance × List Bool ↦ p.2) := psnd
  have h0U : ComputableInPolyTime encU enc Prod.fst := pfst
  have h0UV : ComputableInPolyTime encUV encU Prod.fst := pfst
  have hchkPos := ple (pconst 1) htarget
  have hchkCard := ple (hn.count_lt (pgetD (h0U.comp hw) psnd)) htarget
  have hadjUV := pgetD ((h0UV.comp h0U).comp hbits)
    (padd (pmul (h0UV.comp psnd) ((h0UV.comp h0U).comp hn)) psnd)
  have hnbrDom := (h0U.comp hn).exists_lt ((pgetD ((h0UV.comp h0U).comp hw) psnd).and hadjUV)
  have hchkDom := hn.forall_lt ((pgetD (h0U.comp hw) psnd).or hnbrDom)
  have houtCnt := (h0U.comp hn).count_lt
    ((pgetD ((h0UV.comp h0U).comp hw) psnd).not.and hadjUV)
  have hchkLim := hn.forall_lt ((pgetD (h0U.comp hw) psnd).not.or (ple houtCnt (pconst k)))
  refine inNP_iff.mpr ⟨Polynomial.X, _, ((hchkPos.and hchkCard).and hchkDom).and hchkLim,
    fun I ↦ ?_⟩
  simp only [mem_kLimitedDominatingSetLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Function.comp_apply]
  constructor
  · rintro ⟨hpos, D, hD, hcard⟩
    rw [SimpleGraph.isKLimitedDominatingSet_coe_iff] at hD
    let w : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ D)
    have hw_len : w.length ≤ (encodeDominatingSet I).length := by
      rw [length_encodeDominatingSet]
      have hmul := Nat.le_mul_self I.1.1
      simp only [w, List.length_map, List.length_finRange]; omega
    have hw_get : ∀ {idx : ℕ} (h : idx < I.1.1), w.getD idx false = decide (⟨idx, h⟩ ∈ D) :=
      fun h ↦ by simp [w, List.getD_eq_getElem?_getD, h]
    refine ⟨w, hw_len, ⟨⟨hpos, ?_⟩, fun u hu ↦ ?_⟩, fun u hu ↦ ?_⟩
    · have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
          (List.range I.1.1).filter (fun idx ↦
            if h : idx < I.1.1 then decide (⟨idx, h⟩ ∈ D) else false) :=
        List.filter_congr fun idx hidx ↦ by
          have hlt := List.mem_range.mp hidx; rw [hw_get hlt]; simp [hlt]
      rw [hflt, count_range_finset_filter_tepeh I.1.1 (fun x ↦ decide (x ∈ D))]
      rwa [show ((Finset.univ : Finset (Fin I.1.1)).filter
        (fun x ↦ decide (x ∈ D) = true)) = D by ext x; simp]
    · by_cases huD : (⟨u, hu⟩ : Fin I.1.1) ∈ D
      · left; rw [hw_get hu]; exact decide_eq_true huD
      · right
        obtain ⟨v, hvD, hadj⟩ := (I.1.2.isDominatingSet_iff (D : Set (Fin I.1.1))).mp hD.1 ⟨u, hu⟩
          (fun hm ↦ huD (Finset.mem_coe.mp hm))
        exact ⟨v.1, v.2, (hw_get v.2).trans (decide_eq_true hvD),
          (encodeFinGraph_getD_eq_true_iff_tepeh I.1 hu v.2).mpr hadj⟩
    · by_cases huD : (⟨u, hu⟩ : Fin I.1.1) ∈ D
      · right; rw [count_range_neighbor_sdiff_tepeh I.1 w D hw_get ⟨u, hu⟩]
        exact hD.2 ⟨u, hu⟩ huD
      · left; rw [hw_get hu]; exact decide_eq_false huD
  · rintro ⟨w, _, ⟨⟨hpos, hcard⟩, hdom⟩, hlim⟩
    let D := (Finset.univ : Finset (Fin I.1.1)).filter fun u ↦ w.getD u.1 false = true
    have hw_D : ∀ {idx : ℕ} (h : idx < I.1.1), w.getD idx false = decide (⟨idx, h⟩ ∈ D) :=
      fun h ↦ Bool.eq_iff_iff.mpr (by simp [D])
    have hD_card : D.card ≤ I.2 := by
      have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
          (List.range I.1.1).filter (fun idx ↦
            if h : idx < I.1.1 then w.getD (⟨idx, h⟩ : Fin I.1.1).1 false else false) :=
        List.filter_congr fun idx hidx ↦ by simp [List.mem_range.mp hidx]
      rwa [hflt, count_range_finset_filter_tepeh I.1.1 (fun x ↦ w.getD x.1 false)] at hcard
    refine ⟨hpos, D, (I.1.2.isKLimitedDominatingSet_coe_iff k D).mpr
      ⟨(I.1.2.isDominatingSet_iff (D : Set (Fin I.1.1))).mpr fun u huD ↦ ?_, fun u huD ↦ ?_⟩,
      hD_card⟩
    · have hu_false : w.getD u.1 false ≠ true := by simpa [D] using huD
      rcases hdom u.1 u.2 with hself | ⟨v, hv, hwv, hadj⟩
      · exact (hu_false hself).elim
      · exact ⟨⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩),
          (encodeFinGraph_getD_eq_true_iff_tepeh I.1 u.2 hv).mp hadj⟩
    · have hu_true : w.getD u.1 false = true := (Finset.mem_filter.mp huD).2
      rcases hlim u.1 u.2 with hu_false | hle
      · exact Bool.noConfusion (hu_false.symm.trans hu_true)
      · rwa [count_range_neighbor_sdiff_tepeh I.1 w D hw_D u] at hle

/-! ### 2. Membership Equivalence and Polynomial-Time Computability of `tepehReduction` -/

/-- Membership equivalence for `tepehReduction`: for `k ≥ 2` and positive target `1 ≤ I.2`,
`tepehReduction k I ∈ kLimitedDominatingSetLanguage k ↔ I ∈ posDominatingSetLanguage`. -/
theorem tepehReduction_mem_iff {k : ℕ} (hk : 2 ≤ k) {I : DominatingSetInstance}
    (hpos : 1 ≤ I.2) :
    tepehReduction k I ∈ kLimitedDominatingSetLanguage k ↔ I ∈ posDominatingSetLanguage := by
  rw [mem_kLimitedDominatingSetLanguage_iff, mem_posDominatingSetLanguage_iff,
    mem_dominatingSetLanguage_iff, tepehReduction_target]
  have hred := proposition_kLimited_reduction hk I
  constructor
  · rintro ⟨_, hD'⟩
    exact ⟨hpos, hred.mpr hD'⟩
  · rintro ⟨_, hD⟩
    exact ⟨by omega, hred.mp hD⟩

private lemma pfirstTrueLocal {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLocal (bound x) (fun z ↦ P (x, z))) := by
  have hy1 : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun q : α × ℕ ↦ q.2 + 1) := psnd.comp computableInPolyTime_succ_unary
  have h00 : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      (encodeProdList ea unaryUnit) Prod.fst := pfst
  have hPz : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) encodeBool
      (fun r : (α × ℕ) × ℕ ↦ !(P (r.1.1, r.2))) :=
    (((h00.comp pfst).prodMk psnd).comp hP).not
  exact (hbound.count_lt (hy1.forall_lt hPz)).of_eq fun x ↦ by
    rw [firstTrueLocal_apply]

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun G : SimpleGraph.FinGraph ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_isEdgePair_prod :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) encodeBool
      (fun q : SimpleGraph.FinGraph × ℕ ↦ isEdgePair q.1 q.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hp : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.2) := psnd
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc id
      (fun q : SimpleGraph.FinGraph × ℕ ↦ SimpleGraph.encodeFinGraph q.1) := pfst.comp hbits0
  exact (((plt hp (pmul hn hn)).and (plt (pdiv hp hn) (pmod hp hn))).and
    (pgetD hbits hp)).of_eq fun q ↦ by
    rw [isEdgePair_def]

private lemma computableInPolyTime_edgeCount :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit edgeCount := by
  have hn := computableInPolyTime_numVertices_finGraph
  exact ((pmul hn hn).count_lt computableInPolyTime_isEdgePair_prod).of_eq fun G ↦ by
    rw [edgeCount_def]

private lemma computableInPolyTime_edgeRank_prod :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ ↦ edgeRank q.1 q.2) := by
  have hP : ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit) encodeBool
      (fun r : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ isEdgePair r.1.1 r.2) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_isEdgePair_prod
  exact (psnd.count_lt hP).of_eq fun q ↦ by
    rw [edgeRank_def]

private lemma computableInPolyTime_nthEdgePair_prod :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ ↦ nthEdgePair q.1 q.2) := by
  let encG := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encGP := encodeProdList encG unaryUnit
  have hn2 : ComputableInPolyTime encG unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ ↦ q.1.1 * q.1.1) :=
    pmul (pfst.comp computableInPolyTime_numVertices_finGraph)
      (pfst.comp computableInPolyTime_numVertices_finGraph)
  have hGP : ComputableInPolyTime encGP (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      (fun r : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ (r.1.1, r.2)) := (pfst.comp pfst).prodMk psnd
  have hP : ComputableInPolyTime encGP encodeBool
      (fun r : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        isEdgePair r.1.1 r.2 && decide (edgeRank r.1.1 r.2 = r.1.2)) :=
    (hGP.comp computableInPolyTime_isEdgePair_prod).and
      (peq (hGP.comp computableInPolyTime_edgeRank_prod) (pfst.comp psnd))
  exact (pfirstTrueLocal hn2 hP).of_eq fun q ↦ by
    rw [nthEdgePair_def]

private lemma computableInPolyTime_gadSlotAdj_prod (k : ℕ) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun s : ℕ × ℕ ↦ gadSlotAdj k s.1 s.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  have hs1 : ComputableInPolyTime enc unaryUnit Prod.fst := pfst
  have hs2 : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hcl : ComputableInPolyTime unaryUnit encodeBool (isCliqueSlot k) :=
    ((peq (computableInPolyTime_id unaryUnit) (pconst 0)).or
      ((ple (pconst 3) (computableInPolyTime_id unaryUnit)).and
        (plt (computableInPolyTime_id unaryUnit) (pconst (k + 2))))).of_eq fun s ↦ by
      rw [isCliqueSlot_def]; rfl
  have hdir : ComputableInPolyTime enc encodeBool (fun s : ℕ × ℕ ↦ gadSlotDirAdj k s.1 s.2) :=
    (((((((peq hs1 hs2).not.and (hs1.comp hcl)).and (hs2.comp hcl)).or
        ((peq hs1 (pconst 0)).and (peq hs2 (pconst 1)))).or
      ((peq hs1 (pconst 1)).and (peq hs2 (pconst 2)))).or
      (((peq hs1 (pconst 1)).and (ple (pconst (k + 2)) hs2)).and (plt hs2 (pconst (2 * k + 2))))
        |>.or (((ple (pconst (k + 2)) hs1).and (plt hs1 (pconst (2 * k + 2)))).and
          (peq hs2 (padd hs1 (pconst k)))))).of_eq fun s ↦ by
      rw [gadSlotDirAdj_def]; rfl
  exact (hdir.or ((hs2.prodMk hs1).comp hdir)).of_eq fun s ↦ by
    rw [gadSlotAdj_def]; rfl

private lemma computableInPolyTime_tepehAdjBool (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : SimpleGraph.FinGraph × (ℕ × ℕ) ↦ tepehAdjBool k q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit)
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hm : ComputableInPolyTime enc unaryUnit (fun q ↦ edgeCount q.1) :=
    pfst.comp computableInPolyTime_edgeCount
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1 + (3 * k + 2) * edgeCount q.1) :=
    padd hn (pmul (pconst (3 * k + 2)) hm)
  have hu : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2) := psnd.comp psnd
  have hsub : ComputableInPolyTime enc encodeBool
      (fun q : SimpleGraph.FinGraph × (ℕ × ℕ) ↦ tepehSubdivAdj k q.1 q.2.1 q.2.2) := by
    have hvmn := psub hv hn
    have hp := (pfst.prodMk (pdiv hvmn (pconst (3 * k + 2)))).comp
      computableInPolyTime_nthEdgePair_prod
    exact (((((plt hu hn).and (ple hn hv)).and (plt hv hN)).and
      (peq (pmod hvmn (pconst (3 * k + 2))) (pconst 0))).and
      ((peq hu (pdiv hp hn)).or (peq hu (pmod hp hn)))).of_eq fun q ↦ by
      rw [tepehSubdivAdj_def]; rfl
  have hsubFlip : ComputableInPolyTime enc encodeBool
      (fun q : SimpleGraph.FinGraph × (ℕ × ℕ) ↦ tepehSubdivAdj k q.1 q.2.2 q.2.1) :=
    (pfst.prodMk (hv.prodMk hu)).comp hsub
  have hint : ComputableInPolyTime enc encodeBool
      (fun q : SimpleGraph.FinGraph × (ℕ × ℕ) ↦ tepehGadInternalAdj k q.1 q.2.1 q.2.2) := by
    have humn := psub hu hn
    have hvmn := psub hv hn
    exact ((((((ple hn hu).and (plt hu hN)).and (ple hn hv)).and (plt hv hN)).and
      (peq (pdiv humn (pconst (3 * k + 2))) (pdiv hvmn (pconst (3 * k + 2))))).and
      (((pmod humn (pconst (3 * k + 2))).prodMk (pmod hvmn (pconst (3 * k + 2)))).comp
        (computableInPolyTime_gadSlotAdj_prod k))).of_eq fun q ↦ by
      rw [tepehGadInternalAdj_def]; rfl
  exact ((hsub.or hsubFlip).or hint).of_eq fun q ↦ by
    rw [tepehAdjBool_def]

private lemma encodeFinGraph_getElem_tepeh (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G)[i.1 * G.1 + j.1]'(by
        rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]) =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  have h := encodeFinGraph_getD_entry_tepeh G i j
  have hlt : i.1 * G.1 + j.1 < (SimpleGraph.encodeFinGraph G).length := by
    rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h

/-- For every `k : ℕ`, Tepeh's gadget reduction `tepehReduction k` is deterministic
polynomial-time computable (`ComputableInPolyTime encodeDominatingSet encodeDominatingSet`). -/
theorem computableInPolyTime_tepehReduction (k : ℕ) :
    ComputableInPolyTime encodeDominatingSet encodeDominatingSet (tepehReduction k) := by
  have hG : ComputableInPolyTime encodeDominatingSet SimpleGraph.encodeFinGraph
      (fun I : DominatingSetInstance ↦ I.1) := computableInPolyTime_graph_dominatingSet
  have hl : ComputableInPolyTime encodeDominatingSet unaryUnit
      (fun I : DominatingSetInstance ↦ I.2) := computableInPolyTime_target_dominatingSet
  have hN : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun G : SimpleGraph.FinGraph ↦ (tepehGraph k G).1) :=
    (padd computableInPolyTime_numVertices_finGraph
      (pmul (pconst (3 * k + 2)) computableInPolyTime_edgeCount)).of_eq fun G ↦ by
      rw [tepehGraph_numVertices]
  have hGraph : ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (tepehGraph k) := by
    let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
    have hG0 : ComputableInPolyTime enc SimpleGraph.encodeFinGraph Prod.fst := pfst
    have hk0 : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
    have hN0 := hG0.comp hN
    have hu := pdiv hk0 hN0
    have hv := pmod hk0 hN0
    have hentry := (hG0.prodMk (hu.prodMk hv)).comp (computableInPolyTime_tepehAdjBool k)
    refine ((pmul hN hN).build_bool_list hentry).of_encode_eq fun G ↦ ?_
    let G' := tepehGraph k G
    refine List.ext_getElem ?_ fun idx hidx _ ↦ ?_
    · simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]
    have hidx' : idx < (tepehGraph k G).1 * (tepehGraph k G).1 := by
      simpa only [SimpleGraph.length_encodeFinGraph] using hidx
    have hpos : 0 < G'.1 :=
      Nat.pos_of_ne_zero fun h0 ↦ by
        change G'.1 = 0 at h0
        have hidx0 : idx < G'.1 * G'.1 := hidx'
        rw [h0, zero_mul] at hidx0; exact absurd hidx0 (Nat.not_lt_zero _)
    let u : Fin G'.1 := ⟨idx / G'.1, Nat.div_lt_of_lt_mul hidx'⟩
    let v : Fin G'.1 := ⟨idx % G'.1, Nat.mod_lt idx hpos⟩
    have hmul : u.1 * G'.1 + v.1 = idx := by
      dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx G'.1
    have hget := encodeFinGraph_getElem_tepeh G' u v
    simp only [hmul] at hget; rw [hget]
    simp only [List.getElem_map, List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    let _ := Classical.decRel G'.2.Adj
    rw [decide_eq_true_eq, tepehGraph_adj_iff]
    rfl
  have hTarget : ComputableInPolyTime encodeDominatingSet unaryUnit
      (fun I : DominatingSetInstance ↦ (tepehReduction k I).2) :=
    (padd hl (pmul (pconst (k + 2)) (hG.comp computableInPolyTime_edgeCount))).of_eq fun I ↦ by
      rw [tepehReduction_target]; rfl
  rw [funext encodeDominatingSet_def]
  exact ((hG.comp hGraph).prodMk hTarget).of_eq fun I ↦ Prod.eta (tepehReduction k I)

/-! ### 3. $\mathrm{NP}$-Completeness of `k`-Limited Domination for `k ≥ 2` -/

/-- Total polynomial-time many-one reduction from `posDominatingSetLanguage` to
`kLimitedDominatingSetLanguage k`, sending `I` with `1 ≤ I.2` to `tepehReduction k I` and
non-positive targets to `noWitnessDominatingSet`. -/
noncomputable def tepehPosReduction (k : ℕ) (I : DominatingSetInstance) :
    DominatingSetInstance :=
  if 1 ≤ I.2 then tepehReduction k I else noWitnessDominatingSet

lemma tepehPosReduction_def (k : ℕ) (I : DominatingSetInstance) :
    tepehPosReduction k I =
      if 1 ≤ I.2 then tepehReduction k I else noWitnessDominatingSet := by rfl

/-- Membership equivalence for `tepehPosReduction` across all `I : DominatingSetInstance`. -/
theorem tepehPosReduction_mem_iff {k : ℕ} (hk : 2 ≤ k) (I : DominatingSetInstance) :
    tepehPosReduction k I ∈ kLimitedDominatingSetLanguage k ↔ I ∈ posDominatingSetLanguage := by
  by_cases hpos : 1 ≤ I.2
  · rw [tepehPosReduction_def, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
    exact tepehReduction_mem_iff hk hpos
  · rw [tepehPosReduction_def, ite_eq_right_iff.mpr fun h ↦ (hpos h).elim]
    constructor
    · intro h; exact (noWitnessDominatingSet_not_mem_kLimited k h).elim
    · intro h; exact (hpos (mem_posDominatingSetLanguage_iff.mp h).1).elim

/-- For every `k : ℕ`, `tepehPosReduction k` is deterministic polynomial-time computable. -/
theorem computableInPolyTime_tepehPosReduction (k : ℕ) :
    ComputableInPolyTime encodeDominatingSet encodeDominatingSet (tepehPosReduction k) := by
  have hc : ComputableInPolyTime encodeDominatingSet encodeBool
      (fun I : DominatingSetInstance ↦ decide (1 ≤ I.2)) :=
    ple (pconst 1) computableInPolyTime_target_dominatingSet
  have hno : ComputableInPolyTime encodeDominatingSet encodeDominatingSet
      (fun _ : DominatingSetInstance ↦ noWitnessDominatingSet) :=
    pconst noWitnessDominatingSet
  refine (ComputableInPolyTime.ite hc (computableInPolyTime_tepehReduction k) hno).of_eq fun I ↦ ?_
  by_cases hpos : 1 ≤ I.2 <;> simp [tepehPosReduction_def, hpos]

/-- Polynomial-time many-one reduction from positive-target `DominatingSet`
(`posDominatingSetLanguage`) to `kLimitedDominatingSetLanguage k` for every `k ≥ 2`. -/
theorem polyTimeManyOneReducible_posDominatingSet_kLimited {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeManyOneReducible encodeDominatingSet encodeDominatingSet
      posDominatingSetLanguage (kLimitedDominatingSetLanguage k) :=
  polyTimeManyOneReducible_iff.mpr ⟨tepehPosReduction k,
    computableInPolyTime_tepehPosReduction k, fun I ↦ (tepehPosReduction_mem_iff hk I).symm⟩

/-- Polynomial-time many-one reduction from `3-SAT` (`threeSATLanguage`) to
`kLimitedDominatingSetLanguage k` for every `k ≥ 2`. -/
theorem polyTimeManyOneReducible_threeSAT_kLimited {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeManyOneReducible encodeThreeSAT encodeDominatingSet
      threeSATLanguage (kLimitedDominatingSetLanguage k) :=
  polyTimeManyOneReducible_threeSAT_posDominatingSet.trans
    (polyTimeManyOneReducible_posDominatingSet_kLimited hk)

/-- For every `k ≥ 2`, `kLimitedDominatingSetLanguage k` is $\mathrm{NP}$-hard under
`encodeDominatingSet`. -/
theorem theorem_kLimitedDominatingSet_isNPHard {k : ℕ} (hk : 2 ≤ k) :
    IsNPHard encodeDominatingSet (kLimitedDominatingSetLanguage k) :=
  IsNPHard.of_threeSAT_reducible (polyTimeManyOneReducible_threeSAT_kLimited hk)

/-- For every `k ≥ 2`, `kLimitedDominatingSetLanguage k` is $\mathrm{NP}$-complete under
`encodeDominatingSet`. -/
theorem theorem_kLimitedDominatingSet_isNPComplete {k : ℕ} (hk : 2 ≤ k) :
    IsNPComplete encodeDominatingSet (kLimitedDominatingSetLanguage k) :=
  IsNPComplete.of_threeSAT_reducible (kLimitedDominatingSetLanguage_inNP k)
    (polyTimeManyOneReducible_threeSAT_kLimited hk)

/-- For every `k ≥ 2`, `kLimitedDominatingSetLanguage k ∈ InP encodeDominatingSet` if and only if
`InP encodeDominatingSet` and `InNP encodeDominatingSet` coincide on all languages. -/
theorem inP_kLimitedDominatingSetLanguage_iff_eq {k : ℕ} (hk : 2 ≤ k) :
    InP encodeDominatingSet (kLimitedDominatingSetLanguage k) ↔
      {S : Set DominatingSetInstance | InP encodeDominatingSet S} =
        {S : Set DominatingSetInstance | InNP encodeDominatingSet S} :=
  (theorem_kLimitedDominatingSet_isNPComplete hk).inP_iff_eq

/-! ### 4. Open Question on `1`-Limited Domination -/

/-- Open problem asking whether `1`-Limited Dominating Set (`kLimitedDominatingSetLanguage 1`) is
$\mathrm{NP}$-complete under `encodeDominatingSet`. -/
def OneLimitedDominationNPCompleteProblem : Prop :=
  IsNPComplete encodeDominatingSet (kLimitedDominatingSetLanguage 1)

lemma oneLimitedDominationNPCompleteProblem_def :
    OneLimitedDominationNPCompleteProblem =
      IsNPComplete encodeDominatingSet (kLimitedDominatingSetLanguage 1) := by rfl

@[simp, grind =]
lemma oneLimitedDominationNPCompleteProblem_iff :
    OneLimitedDominationNPCompleteProblem ↔
      IsNPComplete encodeDominatingSet (kLimitedDominatingSetLanguage 1) := by rfl

/-- Since `kLimitedDominatingSetLanguage 1` already belongs to $\mathrm{NP}$
(`kLimitedDominatingSetLanguage_inNP 1`), `OneLimitedDominationNPCompleteProblem` is equivalent
to `IsNPHard encodeDominatingSet (kLimitedDominatingSetLanguage 1)`. -/
theorem oneLimitedDominationNPCompleteProblem_iff_isNPHard :
    OneLimitedDominationNPCompleteProblem ↔
      IsNPHard encodeDominatingSet (kLimitedDominatingSetLanguage 1) := by
  rw [oneLimitedDominationNPCompleteProblem_iff]
  exact ⟨fun h ↦ isNPComplete_iff.mp h |>.2,
    fun h ↦ isNPComplete_iff.mpr ⟨kLimitedDominatingSetLanguage_inNP 1, h⟩⟩

end Papers.arxiv_2606_22428
