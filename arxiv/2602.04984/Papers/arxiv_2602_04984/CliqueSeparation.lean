module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.IndependentSet
public import Papers.arxiv_2602_04984.Defs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Complexity and ILP Formulation of Clique-Partitioning Separation

Formalizes Appendix D of Ciccarelli, Furini, Hojny, and Lübbecke
(`arXiv:2602.04984v2`):

- **Unconditional $\mathrm{NP}$-hardness of Maximum Clique**: `CliqueInstance`, `encodeClique`,
  `cliqueLanguage`, `independentSetToClique`, `computableInPolyTime_independentSetToClique`,
  `polyTimeManyOneReducible_threeSAT_clique`, and `cliqueLanguage_isNPHard`.
- **Unconditional $\mathrm{NP}$-hardness of Clique-Partitioning Separation (`prop:sep-np-hard`)**:
  `CliqueSepInstance`, `encodeSepItems`, `encodeCliqueSep`, `encodeCliqueSep_injective`,
  `cliqueSepLanguage`, `exists_mem_and_not_mem_cliqueSepLanguage`,
  `cliqueSep_singleton_sum_eq_intersectingSubsets`, `cliqueToCliqueSep`,
  `cliqueToCliqueSep_mem_iff`, `computableInPolyTime_cliqueToCliqueSep`,
  `polyTimeManyOneReducible_threeSAT_cliqueSep`, and `cliqueSepLanguage_isNPHard`.
- **Separation ILP `(SEP)` (`eq:separation_ilp`)**: `IsSepILPSol`, `sepILPObj`,
  `sepILP_equiv_violated_clique`, `IsSepRelaxedSol`, `sepRelaxed_round_gamma`, and
  `sepRelaxed_equiv_sepILP`.

## Formalization Notes

None for Appendix D.
-/

@[expose] public section

namespace Papers.arxiv_2602_04984

open Computability
open scoped BigOperators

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
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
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
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pair_id_sum_reencode {γ₁ γ₂ γ₃ : Type} {f₁ : α → List γ₁} {f₂ : α → γ₂}
    {eb' : γ₂ → List γ₃}
    (h : ComputableInPolyTime ea (encodeProdList (id : List γ₁ → List γ₁) eb')
      (fun x ↦ (f₁ x, f₂ x))) :
    ComputableInPolyTime ea (id : List (γ₁ ⊕ γ₃) → List (γ₁ ⊕ γ₃))
      (fun x ↦ (f₁ x).map Sum.inl ++ (eb' (f₂ x)).map Sum.inr) := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun x ↦ by
         simpa [encodeProdList_apply] using M.outputsFun x }⟩
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma flatMap_replicate_eq_range {β : Type*} (k : ℕ) (tok : List β) :
    (List.replicate k ()).flatMap (fun _ ↦ tok) = (List.range k).flatMap (fun _ ↦ tok) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.range_succ, List.flatMap_append, List.flatMap_append, ih]; simp

/-! ### Section 1: Unconditional NP-Hardness of Maximum Clique -/

/-- Canonical carrier for Maximum Clique: a finite simple graph paired with target size `ℓ`. -/
abbrev CliqueInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, ℓ) : CliqueInstance`. -/
noncomputable def encodeClique : CliqueInstance → List (Bool ⊕ Unit) := encodeIndependentSet
lemma encodeClique_def (I : CliqueInstance) : encodeClique I = encodeIndependentSet I := rfl
@[simp, grind =] lemma encodeClique_apply (G : SimpleGraph.FinGraph) (ℓ : ℕ) :
    encodeClique (G, ℓ) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit ℓ).map Sum.inr :=
  encodeIndependentSet_apply G ℓ

/-- Injectivity of `encodeClique`. -/
theorem encodeClique_injective : Function.Injective encodeClique := encodeIndependentSet_injective

/-- Maximum Clique decision language: `(G, ℓ)` has a clique of cardinality `ℓ`. -/
def cliqueLanguage : Set CliqueInstance :=
  {I | ∃ C : Finset (Fin I.1.1), I.1.2.IsNClique I.2 C}
lemma cliqueLanguage_def :
    cliqueLanguage = {I : CliqueInstance | ∃ C : Finset (Fin I.1.1), I.1.2.IsNClique I.2 C} :=
  rfl
@[simp, grind =] lemma mem_cliqueLanguage_iff {I : CliqueInstance} :
    I ∈ cliqueLanguage ↔ ∃ C : Finset (Fin I.1.1), I.1.2.IsNClique I.2 C := Iff.rfl

/-- Downward-closed formulation: `(G, ℓ) ∈ cliqueLanguage` iff `G` has a clique of size `≥ ℓ`. -/
theorem mem_cliqueLanguage_iff_exists_isClique_le (I : CliqueInstance) :
    I ∈ cliqueLanguage ↔
      ∃ C : Finset (Fin I.1.1), I.1.2.IsClique (C : Set (Fin I.1.1)) ∧ I.2 ≤ C.card := by
  constructor
  · rintro ⟨C, hC⟩; rw [SimpleGraph.isNClique_iff] at hC; exact ⟨C, hC.1, hC.2.ge⟩
  · rintro ⟨C, hC, hcard⟩
    obtain ⟨C', hC'C, hC'card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨C', ⟨fun u hu v hv hne ↦ hC (hC'C hu) (hC'C hv) hne, hC'card⟩⟩

/-- Non-vacuity witnesses for `cliqueLanguage`. -/
theorem exists_mem_and_not_mem_cliqueLanguage :
    ∃ I₁ I₂ : CliqueInstance, I₁ ∈ cliqueLanguage ∧ I₂ ∉ cliqueLanguage := by
  refine ⟨(⟨2, ⊤⟩, 2), (⟨2, ⊥⟩, 2), ⟨Finset.univ, ?_⟩, ?_⟩
  · rw [SimpleGraph.isNClique_iff]; exact ⟨fun _ _ _ _ hne ↦ hne, by simp⟩
  · rintro ⟨C, hC⟩; rw [SimpleGraph.isNClique_iff] at hC
    have huniv : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using hC.2)
    have h0 : (0 : Fin 2) ∈ (C : Set (Fin 2)) := by simp [huniv]
    have h1 : (1 : Fin 2) ∈ (C : Set (Fin 2)) := by simp [huniv]
    exact hC.1 h0 h1 (by decide)

/-- Complement-graph reduction from Independent Set to Maximum Clique: `(G, k) ↦ (Gᶜ, k)`. -/
def independentSetToClique (I : IndependentSetInstance) : CliqueInstance := (⟨I.1.1, I.1.2ᶜ⟩, I.2)
lemma independentSetToClique_def (I : IndependentSetInstance) :
    independentSetToClique I = (⟨I.1.1, I.1.2ᶜ⟩, I.2) := rfl

/-- Soundness and completeness of `independentSetToClique`. -/
theorem independentSetToClique_mem_iff (I : IndependentSetInstance) :
    independentSetToClique I ∈ cliqueLanguage ↔ I ∈ independentSetLanguage := by
  rw [mem_cliqueLanguage_iff, mem_independentSetLanguage_iff, independentSetToClique_def]
  constructor
  · rintro ⟨C, hC⟩; rw [SimpleGraph.isNClique_iff] at hC
    refine ⟨C, ⟨fun u hu v hv hne hadj ↦ ?_, hC.2⟩⟩
    have h := hC.1 hu hv hne; rw [SimpleGraph.compl_adj] at h; exact h.2 hadj
  · rintro ⟨C, hC⟩; rw [SimpleGraph.isNIndepSet_iff] at hC
    refine ⟨C, ⟨fun u hu v hv hne ↦ ?_, hC.2⟩⟩
    rw [SimpleGraph.compl_adj]; exact ⟨hne, hC.1 hu hv hne⟩

/-- `independentSetToClique` is computable in polynomial time. -/
theorem computableInPolyTime_independentSetToClique :
    ComputableInPolyTime encodeIndependentSet encodeClique independentSetToClique := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits := computableInPolyTime_graph_independentSet.comp hbits0
  have hn := computableInPolyTime_numVertices_independentSet
  have hk := computableInPolyTime_target_independentSet
  have hI : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hi : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hadj := pgetD (hI.comp hbits) (padd (pmul hi (hI.comp hn)) psnd)
  have hmat :=
    hn.build_flatMap_bool ((pfst.comp hn).build_bool_list ((peq hi psnd).not.and hadj.not))
  refine (pair_id_sum_reencode (hmat.prodMk hk)).of_encode_eq fun I ↦ ?_
  rw [encodeClique_apply, independentSetToClique_def]; congr 2; rw [SimpleGraph.encodeFinGraph_def]
  refine flatMap_finRange_eq_range I.1.1 _ _ fun i ↦
    map_finRange_eq_range I.1.1 _ _ fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeFinGraph_getD_entry I.1 i j]
  classical
  exact Bool.eq_iff_iff.mpr (by simp [SimpleGraph.compl_adj, Fin.ext_iff])

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `cliqueLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_clique :
    PolyTimeManyOneReducible encodeThreeSAT encodeClique threeSATLanguage cliqueLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    (polyTimeManyOneReducible_iff.mpr ⟨independentSetToClique,
      computableInPolyTime_independentSetToClique, fun I ↦ (independentSetToClique_mem_iff I).symm⟩)

/-- Unconditional $\mathrm{NP}$-hardness of the Maximum Clique decision language. -/
theorem cliqueLanguage_isNPHard : IsNPHard encodeClique cliqueLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_clique

/-! ### Section 2: Unconditional NP-Hardness of Clique-Partitioning Separation -/

/-- Carrier for the Clique-Partitioning Separation decision problem (`sec:sep`): a finite graph
`graph` and a list `items` of weighted vertex subsets `(mask, num, den)` with weight
`num / (den + 1)`. -/
structure CliqueSepInstance : Type where
  /-- Underlying finite simple graph. -/
  graph : SimpleGraph.FinGraph
  /-- Weighted vertex subsets `(mask, num, den)` representing weight `num / (den + 1)`. -/
  items : List (List Bool × ℕ × ℕ)

/-- Extensionality for `CliqueSepInstance`. -/
@[ext] theorem CliqueSepInstance.ext {I₁ I₂ : CliqueSepInstance}
    (hg : I₁.graph = I₂.graph) (hi : I₁.items = I₂.items) : I₁ = I₂ := by
  cases I₁; cases I₂; subst hg; subst hi; rfl

/-- Vertex subset of `Fin n` decoded from a Boolean mask `mask : List Bool`. -/
def sepItemSubset (n : ℕ) (mask : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ mask.getD v.1 false = true
lemma sepItemSubset_def (n : ℕ) (mask : List Bool) :
    sepItemSubset n mask = Finset.univ.filter fun v ↦ mask.getD v.1 false = true := rfl
@[simp, grind =] lemma mem_sepItemSubset_iff {n : ℕ} {mask : List Bool} {v : Fin n} :
    v ∈ sepItemSubset n mask ↔ mask.getD v.1 false = true := by simp [sepItemSubset_def]

/-- Prefix-free 3-bit token encoding of `(mask, num, den)`: `[false, false, b]` for mask bits,
`[false, true, false]` for `num`, `[false, true, true]` for `den`, `[true, false, false]` for end.
-/
def encodeSepItem (it : List Bool × ℕ × ℕ) : List Bool :=
  (it.1.flatMap fun b ↦ [false, false, b]) ++
  (List.replicate it.2.1 ()).flatMap (fun _ ↦ [false, true, false]) ++
  (List.replicate it.2.2 ()).flatMap (fun _ ↦ [false, true, true]) ++
  [true, false, false]
lemma encodeSepItem_def (it : List Bool × ℕ × ℕ) : encodeSepItem it =
    (it.1.flatMap fun b ↦ [false, false, b]) ++
    (List.replicate it.2.1 ()).flatMap (fun _ ↦ [false, true, false]) ++
    (List.replicate it.2.2 ()).flatMap (fun _ ↦ [false, true, true]) ++ [true, false, false] := rfl

/-- Prefix-free bit-string encoding of `items : List (List Bool × ℕ × ℕ)`. -/
def encodeSepItems (items : List (List Bool × ℕ × ℕ)) : List Bool := items.flatMap encodeSepItem
lemma encodeSepItems_def (items : List (List Bool × ℕ × ℕ)) :
    encodeSepItems items = items.flatMap encodeSepItem := rfl
@[simp, grind =] lemma encodeSepItems_nil : encodeSepItems [] = [] := rfl
@[simp, grind =] lemma encodeSepItems_cons (it : List Bool × ℕ × ℕ)
    (items : List (List Bool × ℕ × ℕ)) :
    encodeSepItems (it :: items) = encodeSepItem it ++ encodeSepItems items := rfl

private def decodeMask : List Bool → List Bool × List Bool
  | false :: false :: b :: rest => let p := decodeMask rest; (b :: p.1, p.2)
  | l => ([], l)
private def decodeNum : List Bool → ℕ × List Bool
  | false :: true :: false :: rest => let p := decodeNum rest; (p.1 + 1, p.2)
  | l => (0, l)
private def decodeDen : List Bool → ℕ × List Bool
  | false :: true :: true :: rest => let p := decodeDen rest; (p.1 + 1, p.2)
  | l => (0, l)
private def decodeOneSepItem (l : List Bool) : Option ((List Bool × ℕ × ℕ) × List Bool) :=
  let (mask, l₁) := decodeMask l
  let (num, l₂) := decodeNum l₁
  let (den, l₃) := decodeDen l₂
  match l₃ with | true :: false :: false :: rest => some ((mask, num, den), rest) | _ => none

private lemma decodeMask_append (mask tail : List Bool) (ht : decodeMask tail = ([], tail)) :
    decodeMask ((mask.flatMap fun b ↦ [false, false, b]) ++ tail) = (mask, tail) := by
  induction mask with
  | nil => exact ht
  | cons _ _ ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, decodeMask, ih]

private lemma decodeNum_append (num : ℕ) (tail : List Bool) (ht : decodeNum tail = (0, tail)) :
    decodeNum (((List.replicate num ()).flatMap fun _ ↦ [false, true, false]) ++ tail) =
      (num, tail) := by
  induction num with
  | zero => exact ht
  | succ _ ih =>
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append,
      decodeNum, ih]

private lemma decodeDen_append (den : ℕ) (tail : List Bool) (ht : decodeDen tail = (0, tail)) :
    decodeDen (((List.replicate den ()).flatMap fun _ ↦ [false, true, true]) ++ tail) =
      (den, tail) := by
  induction den with
  | zero => exact ht
  | succ _ ih =>
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append,
      decodeDen, ih]

private lemma decodeOneSepItem_encodeSepItem (it : List Bool × ℕ × ℕ) (rest : List Bool) :
    decodeOneSepItem (encodeSepItem it ++ rest) = some (it, rest) := by
  rcases it with ⟨mask, num, den⟩; rw [encodeSepItem_def]; simp only [List.append_assoc]
  have hd := decodeDen_append den ([true, false, false] ++ rest) rfl
  have hn : decodeNum (((List.replicate den ()).flatMap fun _ ↦ [false, true, true]) ++
      ([true, false, false] ++ rest)) =
      (0, ((List.replicate den ()).flatMap fun _ ↦ [false, true, true]) ++
        ([true, false, false] ++ rest)) := by cases den <;> rfl
  have hm : decodeMask (((List.replicate num ()).flatMap fun _ ↦ [false, true, false]) ++
      (((List.replicate den ()).flatMap fun _ ↦ [false, true, true]) ++
        ([true, false, false] ++ rest))) =
      ([], ((List.replicate num ()).flatMap fun _ ↦ [false, true, false]) ++
        (((List.replicate den ()).flatMap fun _ ↦ [false, true, true]) ++
          ([true, false, false] ++ rest))) := by
    cases num with | zero => cases den <;> rfl | succ _ => rfl
  dsimp only [decodeOneSepItem]; rw [decodeMask_append mask _ hm]; dsimp only
  rw [decodeNum_append num _ hn]; dsimp only; rw [hd]; rfl

/-- `encodeSepItems` is injective on `List (List Bool × ℕ × ℕ)`. -/
theorem encodeSepItems_injective : Function.Injective encodeSepItems := by
  intro items₁
  induction items₁ with
  | nil =>
    intro items₂ heq; cases items₂ with
    | nil => rfl
    | cons _ _ =>
      have hdec := congrArg decodeOneSepItem heq
      rw [encodeSepItems_nil, encodeSepItems_cons, decodeOneSepItem_encodeSepItem] at hdec
      change none = some _ at hdec; cases hdec
  | cons it₁ rest₁ ih =>
    intro items₂ heq; cases items₂ with
    | nil =>
      have hdec := congrArg decodeOneSepItem heq
      rw [encodeSepItems_cons, encodeSepItems_nil, decodeOneSepItem_encodeSepItem] at hdec
      change some _ = none at hdec; cases hdec
    | cons it₂ rest₂ =>
      have hdec := congrArg decodeOneSepItem heq
      rw [encodeSepItems_cons, encodeSepItems_cons,
        decodeOneSepItem_encodeSepItem, decodeOneSepItem_encodeSepItem] at hdec
      obtain ⟨hit, hrest⟩ := Prod.mk.inj (Option.some.inj hdec); rw [hit, ih hrest]

/-- Canonical finite-alphabet encoding of `CliqueSepInstance`. -/
noncomputable def encodeCliqueSep (I : CliqueSepInstance) : List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph encodeSepItems (I.graph, I.items)
lemma encodeCliqueSep_def (I : CliqueSepInstance) :
    encodeCliqueSep I =
      encodeProdList SimpleGraph.encodeFinGraph encodeSepItems (I.graph, I.items) := rfl
@[simp, grind =] lemma encodeCliqueSep_apply (I : CliqueSepInstance) :
    encodeCliqueSep I =
      (SimpleGraph.encodeFinGraph I.graph).map Sum.inl ++ (encodeSepItems I.items).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph encodeSepItems I.graph I.items

/-- `encodeCliqueSep` is injective on `CliqueSepInstance`. -/
theorem encodeCliqueSep_injective : Function.Injective encodeCliqueSep := by
  intro I₁ I₂ h
  have hG : SimpleGraph.encodeFinGraph I₁.graph = SimpleGraph.encodeFinGraph I₂.graph := by
    simpa [encodeCliqueSep_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  have hI : encodeSepItems I₁.items = encodeSepItems I₂.items := by
    simpa [encodeCliqueSep_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h
  exact CliqueSepInstance.ext
    (SimpleGraph.encodeFinGraph_injective hG) (encodeSepItems_injective hI)

/-- Decision language for clique-partitioning separation (`sec:sep`). -/
def cliqueSepLanguage : Set CliqueSepInstance :=
  {I | ∃ C : Finset (Fin I.graph.1), I.graph.2.IsClique (C : Set (Fin I.graph.1)) ∧
    (1 : ℚ) < (I.items.map fun it ↦
      if ∃ v ∈ C, it.1.getD v.1 false = true then (it.2.1 : ℚ) / (it.2.2 + 1 : ℚ) else 0).sum}
lemma cliqueSepLanguage_def : cliqueSepLanguage =
    {I : CliqueSepInstance |
      ∃ C : Finset (Fin I.graph.1), I.graph.2.IsClique (C : Set (Fin I.graph.1)) ∧
        (1 : ℚ) < (I.items.map fun it ↦ if ∃ v ∈ C, it.1.getD v.1 false = true
          then (it.2.1 : ℚ) / (it.2.2 + 1 : ℚ) else 0).sum} := rfl
@[simp, grind =] lemma mem_cliqueSepLanguage_iff {I : CliqueSepInstance} :
    I ∈ cliqueSepLanguage ↔
      ∃ C : Finset (Fin I.graph.1), I.graph.2.IsClique (C : Set (Fin I.graph.1)) ∧
        (1 : ℚ) < (I.items.map fun it ↦ if ∃ v ∈ C, it.1.getD v.1 false = true
          then (it.2.1 : ℚ) / (it.2.2 + 1 : ℚ) else 0).sum := Iff.rfl

/-- Concrete positive witness for `cliqueSepLanguage`: 1 vertex, item weight `2 > 1`. -/
def yesWitnessCliqueSep : CliqueSepInstance := ⟨⟨1, ⊤⟩, [([true], 2, 0)]⟩
/-- Concrete negative witness for `cliqueSepLanguage`: empty graph and empty item list. -/
def noWitnessCliqueSep : CliqueSepInstance := ⟨⟨0, ⊥⟩, []⟩
lemma yesWitnessCliqueSep_def : yesWitnessCliqueSep = ⟨⟨1, ⊤⟩, [([true], 2, 0)]⟩ := rfl
lemma noWitnessCliqueSep_def : noWitnessCliqueSep = ⟨⟨0, ⊥⟩, []⟩ := rfl

/-- `yesWitnessCliqueSep` belongs to `cliqueSepLanguage`. -/
theorem yesWitnessCliqueSep_mem : yesWitnessCliqueSep ∈ cliqueSepLanguage := by
  rw [mem_cliqueSepLanguage_iff, yesWitnessCliqueSep_def]
  exact ⟨{0}, fun _ _ _ _ hne ↦ hne, by norm_num⟩

/-- `noWitnessCliqueSep` does not belong to `cliqueSepLanguage`. -/
theorem noWitnessCliqueSep_not_mem : noWitnessCliqueSep ∉ cliqueSepLanguage := by
  rw [mem_cliqueSepLanguage_iff, noWitnessCliqueSep_def]; rintro ⟨_, _, hlt⟩; norm_num at hlt

/-- Non-vacuity: `cliqueSepLanguage` contains both positive and negative instances. -/
theorem exists_mem_and_not_mem_cliqueSepLanguage :
    ∃ I₁ I₂ : CliqueSepInstance, I₁ ∈ cliqueSepLanguage ∧ I₂ ∉ cliqueSepLanguage :=
  ⟨yesWitnessCliqueSep, noWitnessCliqueSep, yesWitnessCliqueSep_mem, noWitnessCliqueSep_not_mem⟩

/-- For weights `lam` supported on singletons, summing over `intersectingSubsets C` reduces to
summing over vertices `v ∈ C`. -/
theorem sum_intersectingSubsets_eq_sum_singletons {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] (C : Finset V) (lam : Finset V → R)
    (hsing : ∀ S : Finset V, (∀ v : V, S ≠ {v}) → lam S = 0) :
    ∑ S ∈ intersectingSubsets C, lam S = ∑ v ∈ C, lam {v} := by
  have hsub : C.image (fun v : V ↦ ({v} : Finset V)) ⊆ intersectingSubsets C := by
    intro S hS; obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hS
    exact mem_intersectingSubsets_iff.mpr ⟨Finset.singleton_nonempty v, v,
      Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvC⟩⟩
  have hzero : ∀ S ∈ intersectingSubsets C,
      S ∉ C.image (fun v : V ↦ ({v} : Finset V)) → lam S = 0 := by
    intro S hS hnot; apply hsing S; rintro v rfl; apply hnot
    obtain ⟨_, w, hw⟩ := mem_intersectingSubsets_iff.mp hS
    obtain ⟨hwS, hwC⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_image.mpr ⟨v, (Finset.mem_singleton.mp hwS) ▸ hwC, rfl⟩
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
  exact fun u _ v _ huv ↦ Finset.singleton_injective huv

/-- Singleton-weight correspondence bridge: for singleton-distinct items matching `lam : Finset
(Fin n) → ℚ` (supported on singletons), the list sum in `cliqueSepLanguage` equals
`∑ S ∈ intersectingSubsets C, lam S`. -/
theorem cliqueSep_singleton_sum_eq_intersectingSubsets {n : ℕ} (C : Finset (Fin n))
    (w : Fin n → ℕ × ℕ) (lam : Finset (Fin n) → ℚ)
    (hw : ∀ v : Fin n, lam {v} = ((w v).1 : ℚ) / ((w v).2 + 1 : ℚ))
    (hsing : ∀ S : Finset (Fin n), (∀ v : Fin n, S ≠ {v}) → lam S = 0) :
    let items : List (List Bool × ℕ × ℕ) :=
      (List.finRange n).map fun v ↦ ((List.finRange n).map fun u ↦ decide (u = v), w v)
    (items.map fun it ↦
      if ∃ v ∈ C, it.1.getD v.1 false = true then (it.2.1 : ℚ) / (it.2.2 + 1 : ℚ) else 0).sum =
      ∑ S ∈ intersectingSubsets C, lam S := by
  intro items; rw [sum_intersectingSubsets_eq_sum_singletons C lam hsing]
  have hmap : items.map (fun it ↦
      if ∃ v ∈ C, it.1.getD v.1 false = true then (it.2.1 : ℚ) / (it.2.2 + 1 : ℚ) else 0) =
      (List.finRange n).map (fun v ↦ if v ∈ C then lam {v} else 0) := by
    dsimp only [items]; rw [List.map_map]; refine List.map_congr_left fun v _ ↦ ?_
    classical
    simp [hw v]
  rw [hmap, ← Fin.sum_univ_def, Finset.sum_ite_mem, Finset.univ_inter]

/-- Main `2 ≤ ℓ` construction of `prop:sep-np-hard`: each vertex `v` gets singleton item
`({v}, 1 / (ℓ - 1))` encoded as `(mask_v, 1, ℓ - 2)`. -/
def cliqueToCliqueSepMain (I : CliqueInstance) : CliqueSepInstance :=
  ⟨I.1, (List.finRange I.1.1).map fun v ↦
    ((List.finRange I.1.1).map fun w ↦ decide (w = v), 1, I.2 - 2)⟩
lemma cliqueToCliqueSepMain_def (I : CliqueInstance) : cliqueToCliqueSepMain I =
    ⟨I.1, (List.finRange I.1.1).map fun v ↦
      ((List.finRange I.1.1).map fun w ↦ decide (w = v), 1, I.2 - 2)⟩ := rfl

/-- Total Karp reduction from Maximum Clique to Clique-Partitioning Separation
(`prop:sep-np-hard`), routing `I.2 < 2` boundary cases to constant witnesses. -/
def cliqueToCliqueSep (I : CliqueInstance) : CliqueSepInstance :=
  if 2 ≤ I.2 then cliqueToCliqueSepMain I
  else if I.2 = 0 ∨ 0 < I.1.1 then yesWitnessCliqueSep else noWitnessCliqueSep
lemma cliqueToCliqueSep_def (I : CliqueInstance) : cliqueToCliqueSep I =
    if 2 ≤ I.2 then cliqueToCliqueSepMain I
    else if I.2 = 0 ∨ 0 < I.1.1 then yesWitnessCliqueSep else noWitnessCliqueSep := rfl

/-- Exact soundness and completeness of `cliqueToCliqueSep` (Proposition `prop:sep-np-hard`). -/
theorem cliqueToCliqueSep_mem_iff (I : CliqueInstance) :
    cliqueToCliqueSep I ∈ cliqueSepLanguage ↔ I ∈ cliqueLanguage := by
  rw [cliqueToCliqueSep_def]; split_ifs with h2 h0
  · rw [mem_cliqueSepLanguage_iff, mem_cliqueLanguage_iff_exists_isClique_le,
      cliqueToCliqueSepMain_def]
    dsimp only
    let lam : Finset (Fin I.1.1) → ℚ := fun S ↦
      if S.card = 1 then (1 : ℚ) / (((I.2 - 2 : ℕ) : ℚ) + 1) else 0
    have hlam_sing : ∀ v : Fin I.1.1, lam {v} = (1 : ℚ) / (((I.2 - 2 : ℕ) : ℚ) + 1) :=
      fun v ↦ by simp [lam]
    have hlam_zero : ∀ S : Finset (Fin I.1.1), (∀ v, S ≠ {v}) → lam S = 0 := fun S hS ↦ by
      dsimp only [lam]; split_ifs with hc
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc; exact (hS v hv).elim
      · rfl
    have hden_eq : ((I.2 - 2 : ℕ) : ℚ) + 1 = ((I.2 - 1 : ℕ) : ℚ) := by
      have hcast : ((I.2 - 2 : ℕ) : ℚ) + 1 = ((I.2 - 2 + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, show I.2 - 2 + 1 = I.2 - 1 by omega]
    have hpos : (0 : ℚ) < ((I.2 - 1 : ℕ) : ℚ) := by rw [← hden_eq]; positivity
    have hsum_eval : ∀ C : Finset (Fin I.1.1),
        (((List.finRange I.1.1).map fun v ↦
            ((List.finRange I.1.1).map fun w ↦ decide (w = v), (1 : ℕ), I.2 - 2)).map fun it ↦
          if ∃ v ∈ C, it.1.getD v.1 false = true then (it.2.1 : ℚ) / (it.2.2 + 1 : ℚ)
          else 0).sum = (C.card : ℚ) / ((I.2 - 1 : ℕ) : ℚ) := fun C ↦ by
      have hbridge := cliqueSep_singleton_sum_eq_intersectingSubsets C
        (fun _ ↦ (1, I.2 - 2)) lam hlam_sing hlam_zero
      dsimp only at hbridge
      rw [hbridge, sum_intersectingSubsets_eq_sum_singletons C lam hlam_zero]
      simp only [hlam_sing, Finset.sum_const, nsmul_eq_mul, hden_eq]; ring
    refine ⟨fun ⟨C, hC, hlt⟩ ↦ ⟨C, hC, ?_⟩, fun ⟨C, hC, hcard⟩ ↦ ⟨C, hC, ?_⟩⟩
    · rw [hsum_eval C] at hlt
      have hlt' : I.2 - 1 < C.card := by exact_mod_cast (one_lt_div hpos).mp hlt
      omega
    · rw [hsum_eval C]
      exact (one_lt_div hpos).mpr (by exact_mod_cast (by omega : I.2 - 1 < C.card))
  · refine ⟨fun _ ↦ ?_, fun _ ↦ yesWitnessCliqueSep_mem⟩
    by_cases hk0 : I.2 = 0
    · exact mem_cliqueLanguage_iff.mpr ⟨∅, by simp [SimpleGraph.isNClique_iff, hk0]⟩
    · have hn0 : 0 < I.1.1 := h0.resolve_left hk0
      exact mem_cliqueLanguage_iff.mpr
        ⟨{⟨0, hn0⟩}, by simp [SimpleGraph.isNClique_iff, show I.2 = 1 by omega]⟩
  · refine ⟨fun hmem ↦ (noWitnessCliqueSep_not_mem hmem).elim, fun hmem ↦ ?_⟩
    rw [mem_cliqueLanguage_iff] at hmem; rcases hmem with ⟨C, hC⟩
    rw [SimpleGraph.isNClique_iff] at hC; rcases hC with ⟨_, hcard⟩
    have hle : C.card ≤ Fintype.card (Fin I.1.1) := Finset.card_le_univ C
    have hn0 : I.1.1 = 0 := by have : ¬ 0 < I.1.1 := fun h ↦ h0 (.inr h); omega
    have hk0 : I.2 ≠ 0 := fun h ↦ h0 (.inl h)
    rw [Fintype.card_fin] at hle; omega

/-- `cliqueToCliqueSep` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToCliqueSep :
    ComputableInPolyTime encodeClique encodeCliqueSep cliqueToCliqueSep := by
  have hToIndep : ComputableInPolyTime encodeClique encodeIndependentSet id :=
    (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode
      fun I ↦ (encodeClique_def I).symm
  have hG := hToIndep.comp computableInPolyTime_graph_independentSet
  have hn := hToIndep.comp computableInPolyTime_numVertices_independentSet
  have hk := hToIndep.comp computableInPolyTime_target_independentSet
  have hGraphBits : ComputableInPolyTime encodeClique (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    hG.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  let enc1 := encodeProdList encodeClique unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbit : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (CliqueInstance × ℕ) × ℕ ↦
        if decide (q.2 = q.1.2) then [false, false, true] else [false, false, false]) :=
    ComputableInPolyTime.ite (peq psnd (pfst.comp psnd))
      (pconst [false, false, true]) (pconst [false, false, false])
  have hmask := (pfst.comp hn).build_flatMap_bool hbit
  have hden : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : CliqueInstance × ℕ ↦
        (List.range (p.1.2 - 2)).flatMap fun _ ↦ [false, true, true]) :=
    (psub (pfst.comp hk) (pconst 2)).build_flatMap_bool (pconst [false, true, true])
  have hitem := papp (papp (papp hmask (pconst (ea := enc1) [false, true, false])) hden)
    (pconst (ea := enc1) [true, false, false])
  have hmain : ComputableInPolyTime encodeClique encodeCliqueSep cliqueToCliqueSepMain := by
    refine (pair_id_sum_reencode (hGraphBits.prodMk (hn.build_flatMap_bool hitem))).of_encode_eq
      fun I ↦ ?_
    rw [encodeCliqueSep_apply, cliqueToCliqueSepMain_def, encodeSepItems_def]
    congr 2; rw [List.flatMap_map]
    refine flatMap_finRange_eq_range I.1.1 _ _ fun v ↦ ?_
    rw [encodeSepItem_def, show (List.replicate 1 ()).flatMap (fun _ ↦ [false, true, false]) =
      [false, true, false] from rfl, flatMap_replicate_eq_range]
    congr 3; rw [List.flatMap_map]
    refine flatMap_finRange_eq_range I.1.1 _ _ fun w ↦ ?_
    by_cases hwv : w.1 = v.1 <;> simp [Fin.ext_iff, hwv]
  have hc1 := ple (pconst 2) hk
  have hc2 := (peq hk (pconst 0)).or (plt (pconst 0) hn)
  refine (hc1.ite hmain (hc2.ite (pconst yesWitnessCliqueSep)
    (pconst noWitnessCliqueSep))).of_eq fun I ↦ ?_
  rw [cliqueToCliqueSep_def]
  by_cases h2 : 2 ≤ I.2
  · simp [h2]
  · by_cases h0 : I.2 = 0 ∨ 0 < I.1.1
    · rcases h0 with h0 | h0 <;> simp [h2, h0]
    · simp [h2, show ¬ (I.2 = 0) from fun h ↦ h0 (.inl h),
        show ¬ (0 < I.1.1) from fun h ↦ h0 (.inr h)]

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `cliqueSepLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_cliqueSep :
    PolyTimeManyOneReducible encodeThreeSAT encodeCliqueSep threeSATLanguage cliqueSepLanguage :=
  polyTimeManyOneReducible_threeSAT_clique.trans
    (polyTimeManyOneReducible_iff.mpr ⟨cliqueToCliqueSep, computableInPolyTime_cliqueToCliqueSep,
      fun I ↦ (cliqueToCliqueSep_mem_iff I).symm⟩)

/-- **Proposition `prop:sep-np-hard`**: the clique-partitioning separation problem is
unconditionally $\mathrm{NP}$-hard. -/
theorem cliqueSepLanguage_isNPHard : IsNPHard encodeCliqueSep cliqueSepLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_cliqueSep

/-! ### Section 3: Separation Integer Linear Program `(SEP)` -/

section SeparationILP

variable {V : Type*}

/-- Feasibility predicate for Separation ILP `(SEP)`: binary vertex
selectors `beta` respecting non-edge constraints `beta u + beta v ≤ 1`, and binary indicators
`gamma` bounded by `∑ v ∈ S, beta v` for nonempty `S`. -/
def IsSepILPSol (G : SimpleGraph V) (beta : V → ℝ) (gamma : Finset V → ℝ) : Prop :=
  (∀ v : V, beta v = 0 ∨ beta v = 1) ∧
  (∀ S : Finset V, S.Nonempty → gamma S = 0 ∨ gamma S = 1) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → beta u + beta v ≤ 1) ∧
  (∀ S : Finset V, S.Nonempty → gamma S ≤ ∑ v ∈ S, beta v)

lemma isSepILPSol_def (G : SimpleGraph V) (beta : V → ℝ) (gamma : Finset V → ℝ) :
    IsSepILPSol G beta gamma = ((∀ v : V, beta v = 0 ∨ beta v = 1) ∧
      (∀ S : Finset V, S.Nonempty → gamma S = 0 ∨ gamma S = 1) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → beta u + beta v ≤ 1) ∧
      (∀ S : Finset V, S.Nonempty → gamma S ≤ ∑ v ∈ S, beta v)) := rfl

@[simp, grind =]
lemma isSepILPSol_iff {G : SimpleGraph V} {beta : V → ℝ} {gamma : Finset V → ℝ} :
    IsSepILPSol G beta gamma ↔ (∀ v : V, beta v = 0 ∨ beta v = 1) ∧
      (∀ S : Finset V, S.Nonempty → gamma S = 0 ∨ gamma S = 1) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → beta u + beta v ≤ 1) ∧
      (∀ S : Finset V, S.Nonempty → gamma S ≤ ∑ v ∈ S, beta v) := Iff.rfl

/-- Objective function `∑ S ∈ 𝒮, λ_S γ_S` of the Separation ILP `(SEP)`. -/
def sepILPObj [Fintype V] (lam : Finset V → ℝ) (gamma : Finset V → ℝ) : ℝ :=
  ∑ S ∈ nonemptySubsets V, lam S * gamma S
lemma sepILPObj_def [Fintype V] (lam : Finset V → ℝ) (gamma : Finset V → ℝ) :
    sepILPObj lam gamma = ∑ S ∈ nonemptySubsets V, lam S * gamma S := rfl

private lemma beta_nonneg {beta : V → ℝ} (hb : ∀ v : V, beta v = 0 ∨ beta v = 1) (v : V) :
    0 ≤ beta v := by rcases hb v with h | h <;> linarith

/-- Exact equivalence (`eq:separation_ilp`): for nonnegative `lam` on `nonemptySubsets V`, a
violated clique-partitioning inequality exists iff `(SEP)` has objective strictly above `1`. -/
theorem sepILP_equiv_violated_clique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : Finset V → ℝ) (hlam : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S) :
    (∃ C ∈ allCliques G, 1 < ∑ S ∈ intersectingSubsets C, lam S) ↔
      ∃ beta gamma, IsSepILPSol G beta gamma ∧ 1 < sepILPObj lam gamma := by
  have hflt_eq : ∀ C : Finset V,
      (nonemptySubsets V).filter (· ∈ intersectingSubsets C) = intersectingSubsets C := fun C ↦ by
    ext S; simp only [Finset.mem_filter, mem_nonemptySubsets_iff, mem_intersectingSubsets_iff]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h2⟩⟩
  constructor
  · rintro ⟨C, hC, hlt⟩; rw [mem_allCliques_iff] at hC
    let beta : V → ℝ := fun v ↦ if v ∈ C then 1 else 0
    let gamma : Finset V → ℝ := fun S ↦ if S ∈ intersectingSubsets C then 1 else 0
    refine ⟨beta, gamma, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v; by_cases hv : v ∈ C <;> simp [beta, hv]
    · intro S _; by_cases hS : S ∈ intersectingSubsets C
      · simp only [gamma, hS, ↓reduceIte, or_true]
      · simp only [gamma, hS, ↓reduceIte, true_or]
    · intro u v hne hadj
      by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
      · exact (hadj (hC hu hv hne)).elim
      all_goals simp [beta, hu, hv]
    · intro S _
      have hbn : ∀ v ∈ S, 0 ≤ beta v := fun v _ ↦ by by_cases hv : v ∈ C <;> simp [beta, hv]
      by_cases hS : S ∈ intersectingSubsets C
      · obtain ⟨_, v, hv⟩ := mem_intersectingSubsets_iff.mp hS
        obtain ⟨hvS, hvC⟩ := Finset.mem_inter.mp hv
        simp only [gamma, hS, ↓reduceIte]
        exact (by simp [beta, hvC] : (1 : ℝ) ≤ beta v).trans (Finset.single_le_sum hbn hvS)
      · simp only [gamma, hS, ↓reduceIte]
        exact Finset.sum_nonneg hbn
    · rw [sepILPObj_def]
      have h1 : ∀ S ∈ nonemptySubsets V,
          lam S * gamma S = if S ∈ intersectingSubsets C then lam S else 0 := fun S _ ↦ by
        by_cases hS : S ∈ intersectingSubsets C <;>
          simp only [gamma, hS, ↓reduceIte, mul_one, mul_zero]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, hflt_eq]; exact hlt
  · rintro ⟨beta, gamma, hsol, hlt⟩
    rcases isSepILPSol_iff.mp hsol with ⟨hbeta, hgamma, hnonedge, hcover⟩
    let C : Finset V := Finset.univ.filter fun v ↦ beta v = 1
    refine ⟨C, mem_allCliques_iff.mpr fun u hu v hv hne ↦ ?_, ?_⟩
    · simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      by_contra hadj; have hsum := hnonedge u v hne hadj; linarith
    · have hle : sepILPObj lam gamma ≤ ∑ S ∈ intersectingSubsets C, lam S := by
        rw [sepILPObj_def]
        have hterm : ∀ S ∈ nonemptySubsets V,
            lam S * gamma S ≤ if S ∈ intersectingSubsets C then lam S else 0 := fun S hS ↦ by
          have hSne : S.Nonempty := mem_nonemptySubsets_iff.mp hS
          by_cases hSC : S ∈ intersectingSubsets C
          · simp only [hSC, ↓reduceIte]
            exact mul_le_of_le_one_right (hlam S hS)
              (by rcases hgamma S hSne with h | h <;> linarith)
          · simp only [hSC, ↓reduceIte]
            have hdisj : ∀ v ∈ S, beta v = 0 := fun v hvS ↦ by
              have hvC : v ∉ C := fun hvC ↦ hSC (mem_intersectingSubsets_iff.mpr
                ⟨hSne, v, Finset.mem_inter.mpr ⟨hvS, hvC⟩⟩)
              simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hvC
              rcases hbeta v with hb0 | hb1 <;> [exact hb0; exact (hvC hb1).elim]
            have hcov := hcover S hSne; rw [Finset.sum_eq_zero hdisj] at hcov
            have hg0 : gamma S = 0 := by rcases hgamma S hSne with h | h <;> linarith
            simp [hg0]
        have hsum_le := Finset.sum_le_sum hterm
        rwa [← Finset.sum_filter, hflt_eq] at hsum_le
      linarith

/-- Integrality-relaxed Separation formulation: relaxes `gamma S ∈ {0, 1}` to
`0 ≤ gamma S ∧ gamma S ≤ 1` while keeping `beta` binary. -/
def IsSepRelaxedSol (G : SimpleGraph V) (beta : V → ℝ) (gamma : Finset V → ℝ) : Prop :=
  (∀ v : V, beta v = 0 ∨ beta v = 1) ∧
  (∀ S : Finset V, S.Nonempty → 0 ≤ gamma S ∧ gamma S ≤ 1) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → beta u + beta v ≤ 1) ∧
  (∀ S : Finset V, S.Nonempty → gamma S ≤ ∑ v ∈ S, beta v)

lemma isSepRelaxedSol_def (G : SimpleGraph V) (beta : V → ℝ) (gamma : Finset V → ℝ) :
    IsSepRelaxedSol G beta gamma = ((∀ v : V, beta v = 0 ∨ beta v = 1) ∧
      (∀ S : Finset V, S.Nonempty → 0 ≤ gamma S ∧ gamma S ≤ 1) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → beta u + beta v ≤ 1) ∧
      (∀ S : Finset V, S.Nonempty → gamma S ≤ ∑ v ∈ S, beta v)) := rfl

@[simp, grind =]
lemma isSepRelaxedSol_iff {G : SimpleGraph V} {beta : V → ℝ} {gamma : Finset V → ℝ} :
    IsSepRelaxedSol G beta gamma ↔ (∀ v : V, beta v = 0 ∨ beta v = 1) ∧
      (∀ S : Finset V, S.Nonempty → 0 ≤ gamma S ∧ gamma S ≤ 1) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → beta u + beta v ≤ 1) ∧
      (∀ S : Finset V, S.Nonempty → gamma S ≤ ∑ v ∈ S, beta v) := Iff.rfl

/-- Every feasible solution of `(SEP)` is feasible for the `γ`-relaxed formulation. -/
theorem IsSepILPSol.toRelaxed {G : SimpleGraph V} {beta : V → ℝ} {gamma : Finset V → ℝ}
    (h : IsSepILPSol G beta gamma) : IsSepRelaxedSol G beta gamma := by
  rcases isSepILPSol_iff.mp h with ⟨hb, hg, hne, hcov⟩
  exact isSepRelaxedSol_iff.mpr
    ⟨hb, fun S hS ↦ by rcases hg S hS with h0 | h1 <;> constructor <;> linarith, hne, hcov⟩

/-- Rounding `γ'_S := min 1 (∑ v ∈ S, β_v)` preserves binary integrality, satisfies
`IsSepILPSol`, and does not decrease `sepILPObj` (lines 3444–3446). -/
theorem sepRelaxed_round_gamma [Fintype V] {G : SimpleGraph V} {lam : Finset V → ℝ}
    (hlam : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S) {beta : V → ℝ} {gamma : Finset V → ℝ}
    (hsol : IsSepRelaxedSol G beta gamma) :
    let gamma' : Finset V → ℝ := fun S ↦ min 1 (∑ v ∈ S, beta v)
    (∀ S : Finset V, gamma' S = 0 ∨ gamma' S = 1) ∧
      IsSepILPSol G beta gamma' ∧ sepILPObj lam gamma ≤ sepILPObj lam gamma' := by
  intro gamma'; rcases isSepRelaxedSol_iff.mp hsol with ⟨hb, hg, hne, hcov⟩
  have hbin : ∀ S : Finset V, gamma' S = 0 ∨ gamma' S = 1 := fun S ↦ by
    by_cases hex : ∃ v ∈ S, beta v = 1
    · rcases hex with ⟨v, hvS, hv1⟩
      exact Or.inr (min_eq_left (by
        simpa [hv1] using Finset.single_le_sum (fun w _ ↦ beta_nonneg hb w) hvS))
    · have h0 : ∀ w ∈ S, beta w = 0 := fun w hwS ↦ by
        rcases hb w with h | h <;> [exact h; exact (hex ⟨w, hwS, h⟩).elim]
      exact Or.inl (by simp [gamma', Finset.sum_eq_zero h0])
  refine ⟨hbin, isSepILPSol_iff.mpr ⟨hb, fun S _ ↦ hbin S, hne, fun S _ ↦ min_le_right _ _⟩, ?_⟩
  rw [sepILPObj_def, sepILPObj_def]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hSne : S.Nonempty := mem_nonemptySubsets_iff.mp hS
  exact mul_le_mul_of_nonneg_left (le_min (hg S hSne).2 (hcov S hSne)) (hlam S hS)

/-- Relaxing integrality on `γ_S` preserves objective thresholds (and optimality) of `(SEP)`. -/
theorem sepRelaxed_equiv_sepILP [Fintype V] (G : SimpleGraph V) (lam : Finset V → ℝ)
    (hlam : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S) (c : ℝ) :
    (∃ beta gamma, IsSepILPSol G beta gamma ∧ c < sepILPObj lam gamma) ↔
      (∃ beta gamma, IsSepRelaxedSol G beta gamma ∧ c < sepILPObj lam gamma) := by
  constructor
  · rintro ⟨beta, gamma, hsol, hlt⟩; exact ⟨beta, gamma, hsol.toRelaxed, hlt⟩
  · rintro ⟨beta, gamma, hsol, hlt⟩
    obtain ⟨_, hsol', hobj⟩ := sepRelaxed_round_gamma hlam hsol
    exact ⟨beta, _, hsol', lt_of_lt_of_le hlt hobj⟩

/-- Non-vacuity witness for `(SEP)`: $K_3$ with singleton weights `1 / 2` violates `1 < obj`. -/
theorem exists_sepILPSol_triangle_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let lam : Finset (Fin 3) → ℝ := fun S ↦ if S.card = 1 then 1 / 2 else 0
    ∃ beta gamma, IsSepILPSol G beta gamma ∧ 1 < sepILPObj lam gamma := by
  intro G lam
  have hlam : ∀ S ∈ nonemptySubsets (Fin 3), 0 ≤ lam S := fun S _ ↦ by
    dsimp only [lam]; split_ifs <;> norm_num
  refine (sepILP_equiv_violated_clique G lam hlam).mp
    ⟨Finset.univ, mem_allCliques_iff.mpr fun _ _ _ _ hne ↦ hne, ?_⟩
  have hsing : ∀ S : Finset (Fin 3), (∀ v : Fin 3, S ≠ {v}) → lam S = 0 := fun S hS ↦ by
    dsimp only [lam]; split_ifs with hc
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc; exact (hS v hv).elim
    · rfl
  rw [sum_intersectingSubsets_eq_sum_singletons Finset.univ lam hsing]
  simp [lam]; norm_num

end SeparationILP

end Papers.arxiv_2602_04984
