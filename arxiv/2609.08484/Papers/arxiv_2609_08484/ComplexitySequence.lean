module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.Defs
public import Papers.arxiv_2609_08484.ComplexityBChromatic
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Sequence b-Colorings: $\mathrm{NP}$-Completeness of `SEQUENCE-B-COLORING`

Formalizes Section 3 (`SEQUENCE-B-COLORING`) for eventually-$1$ sequences via finite prefixes
`p : List ℕ` (`appendOneSeq p`): prefix validity (`IsValidSeqPrefix`), prefix-free unary list
encoding (`encodeUnaryNatList`), `InNP` membership (`sequenceBColoringLanguage_inNP`), the
graph extension `seqExtendGraph p G` ($H(p, G)$, `seqExtendGraph_mem_iff`), and unconditional
$\mathrm{NP}$-completeness for `sequenceBColoringLanguage` and `fixedSeqBColoringLanguage p`.

## Main declarations

- `IsValidSeqPrefix`, `isValidSeqPrefix_iff_isValidInfSeq`, `encodeUnaryNatList`,
  `SeqBColoringInstance`, `encodeSeqBColoring`, `encodeSeqBColoring_injective`,
  `sequenceBColoringLanguage`, `mem_sequenceBColoringLanguage_iff_exists`,
  `yesWitnessSeqBColoring`, `noWitnessSeqBColoring`,
  `exists_mem_and_not_mem_sequenceBColoringLanguage`, `sequenceBColoringLanguage_inNP`.
- `seqExtendGraph`, `seqExtendGraph_numVertices`, `seqExtendGraph_mem_iff`,
  `computableInPolyTime_seqExtendGraph`, `computableInPolyTime_seqExtendGraph_fixed`.
- `bChromaticToSequence`, `polyTimeManyOneReducible_bChromatic_sequenceBColoring`,
  `sequenceBColoringLanguage_isNPHard`, `sequenceBColoringLanguage_isNPComplete`,
  `inP_sequenceBColoringLanguage_iff_eq`, `fixedSeqBColoringLanguage`,
  `fixedSeqBColoringLanguage_inNP`, `fixedSeqBColoringLanguage_isNPHard`,
  `fixedSeqBColoringLanguage_isNPComplete`.

## Source correspondence & errata

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 3
  (lines 235–262). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2609_08484

open Computability

/-! ### 1. Valid Sequence Prefixes and Unary Natural-Number List Encoding -/

/-- A list `p : List ℕ` is a valid eventually-`1` prefix if it is non-increasing and `≥ 1`. -/
def IsValidSeqPrefix (p : List ℕ) : Prop :=
  p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 1 ≤ x

/-- Definitional unfolding of `IsValidSeqPrefix`. -/
lemma isValidSeqPrefix_def (p : List ℕ) :
    IsValidSeqPrefix p = (p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 1 ≤ x) := by rfl

/-- Equivalence characterization of `IsValidSeqPrefix`. -/
@[simp, grind =] lemma isValidSeqPrefix_iff {p : List ℕ} :
    IsValidSeqPrefix p ↔ p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 1 ≤ x := by rfl

/-- The empty prefix `[]` is valid (representing `(1^∞)`). -/
lemma isValidSeqPrefix_nil : IsValidSeqPrefix [] :=
  ⟨List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim⟩

/-- A prefix `p` is valid iff its eventually-`1` extension `appendOneSeq p` is valid. -/
theorem isValidSeqPrefix_iff_isValidInfSeq (p : List ℕ) :
    IsValidSeqPrefix p ↔ IsValidInfSeq (appendOneSeq p) := by
  rw [isValidSeqPrefix_iff, isValidInfSeq_iff]
  constructor
  · rintro ⟨hpair, hpos⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i < p.length <;> by_cases hj : j < p.length
      · rw [appendOneSeq_of_lt hi, appendOneSeq_of_lt hj]
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hpair) i j hi hj hlt
      · rw [appendOneSeq_of_lt hi, appendOneSeq_of_ge (Nat.not_lt.mp hj)]
        exact hpos _ (List.getElem_mem hi)
      · omega
      · rw [appendOneSeq_of_ge (Nat.not_lt.mp hi), appendOneSeq_of_ge (Nat.not_lt.mp hj)]
    · by_cases hi : i < p.length
      · rw [appendOneSeq_of_lt hi]; exact hpos _ (List.getElem_mem hi)
      · rw [appendOneSeq_of_ge (Nat.not_lt.mp hi)]
  · rintro ⟨hant, hpos⟩
    refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_, fun x hx ↦ ?_⟩
    · simpa [appendOneSeq_of_lt hi, appendOneSeq_of_lt hj] using hant hij.le
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; simpa [appendOneSeq_of_lt hi] using hpos i

/-- Prefix-free unary bit-string encoding of a list of natural numbers (`1^x 0` concatenated). -/
def encodeUnaryNatList (ds : List ℕ) : List Bool := ds.flatMap encodeUnaryNat

/-- Definitional unfolding of `encodeUnaryNatList`. -/
lemma encodeUnaryNatList_def (ds : List ℕ) :
    encodeUnaryNatList ds = ds.flatMap encodeUnaryNat := by rfl

/-- Evaluation of `encodeUnaryNatList` on `[]`. -/
@[simp, grind =] lemma encodeUnaryNatList_nil : encodeUnaryNatList [] = [] := by rfl

/-- Evaluation of `encodeUnaryNatList` on `d :: ds`. -/
@[simp, grind =] lemma encodeUnaryNatList_cons (d : ℕ) (ds : List ℕ) :
    encodeUnaryNatList (d :: ds) = encodeUnaryNat d ++ encodeUnaryNatList ds := by rfl

/-- Distributivity of `encodeUnaryNatList` over `++`. -/
@[simp, grind =] lemma encodeUnaryNatList_append (ds₁ ds₂ : List ℕ) :
    encodeUnaryNatList (ds₁ ++ ds₂) = encodeUnaryNatList ds₁ ++ encodeUnaryNatList ds₂ :=
  List.flatMap_append

/-- The bit-length of `encodeUnaryNatList ds` equals `ds.length + ds.sum`. -/
@[simp, grind =] theorem length_encodeUnaryNatList (ds : List ℕ) :
    (encodeUnaryNatList ds).length = ds.length + ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [encodeUnaryNatList_cons, List.length_append, length_encodeUnaryNat, ih,
      List.length_cons, List.sum_cons]; omega

/-- Length of `ds` is bounded by the bit-length of `encodeUnaryNatList ds`. -/
theorem length_le_length_encodeUnaryNatList (ds : List ℕ) :
    ds.length ≤ (encodeUnaryNatList ds).length := by rw [length_encodeUnaryNatList]; omega

/-- Sum of `ds` is bounded by the bit-length of `encodeUnaryNatList ds`. -/
theorem sum_le_length_encodeUnaryNatList (ds : List ℕ) :
    ds.sum ≤ (encodeUnaryNatList ds).length := by rw [length_encodeUnaryNatList]; omega

private lemma filterMap_false_encodeUnaryNatList (ds : List ℕ) :
    (encodeUnaryNatList ds).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ds.length := by
  induction ds with
  | nil => simp [unaryUnit_zero]
  | cons d ds ih =>
    have hrep : (List.replicate d true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction d with | zero => rfl | succ d ihd => simp [List.replicate_succ, ihd]
    rw [encodeUnaryNatList_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append,
      hrep, ih, List.length_cons, unaryUnit_succ]; rfl

/-- `encodeUnaryNatList` is injective on `List ℕ`. -/
theorem encodeUnaryNatList_injective : Function.Injective encodeUnaryNatList := by
  intro ds₁ ds₂ h
  have hlen : ds₁.length = ds₂.length := by
    have hf := congrArg (fun l : List Bool ↦
      (l.filterMap fun b ↦ if b then none else some ()).length) h
    rw [filterMap_false_encodeUnaryNatList, filterMap_false_encodeUnaryNatList,
      length_unaryUnit, length_unaryUnit] at hf; exact hf
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have ht := congrArg (fun l ↦ nthUnaryToken l i) h
  simp only [encodeUnaryNatList_def, nthUnaryToken_flatMap_encodeUnaryNat] at ht
  rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at ht

private abbrev PT {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  ComputableInPolyTime ea eb f
private abbrev PTU {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) : Prop := PT ea unaryUnit f
private abbrev PTB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) : Prop := PT ea encodeBool f

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : PT (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : PT (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : PT ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : PTU ea f) (hg : PTU ea g) :
    PTU ea (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : PTU ea f) (hg : PTU ea g) :
    PTU ea (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : PTU ea f) (hg : PTU ea g) :
    PTU ea (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmod {f g : α → ℕ} (hf : PTU ea f) (hg : PTU ea g) :
    PTU ea (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : PTU ea f) (hg : PTU ea g) :
    PTB ea (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : PTU ea f) (hg : PTU ea g) :
    PTB ea (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : PTU ea f) (hg : PTU ea g) :
    PTB ea (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : PT ea id f) (hg : PTU ea g) :
    PTB ea (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Viewing `encodeUnaryNatList ds` directly as a bit-string is computable in polynomial time. -/
theorem unaryNatList_encode_id :
    ComputableInPolyTime encodeUnaryNatList (id : List Bool → List Bool) encodeUnaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `ds.length` from `encodeUnaryNatList ds` is computable in polynomial time. -/
theorem computableInPolyTime_length_unaryNatList :
    ComputableInPolyTime encodeUnaryNatList unaryUnit List.length :=
  (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
    fun ds ↦ (filterMap_false_encodeUnaryNatList ds).symm

/-- Extracting `ds.getD i 0` from `encodeUnaryNatList ds` and `i` is computable in poly time. -/
theorem computableInPolyTime_getD_unaryNatList :
    ComputableInPolyTime (encodeProdList encodeUnaryNatList unaryUnit) unaryUnit
      (fun p ↦ p.1.getD p.2 0) :=
  ((pfst.comp unaryNatList_encode_id).prodMk psnd).comp computableInPolyTime_nthUnaryToken |>.of_eq
    fun ⟨ds, i⟩ ↦ nthUnaryToken_flatMap_encodeUnaryNat ds i

/-- Extracting `ds.sum` from `encodeUnaryNatList ds` is computable in polynomial time. -/
theorem computableInPolyTime_sum_unaryNatList :
    ComputableInPolyTime encodeUnaryNatList unaryUnit List.sum :=
  (psub (unaryNatList_encode_id.comp (computableInPolyTime_length id))
    computableInPolyTime_length_unaryNatList).of_eq fun ds ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [length_encodeUnaryNatList]; omega

private lemma sum_map_range_getD (ds : List ℕ) (k : ℕ) :
    ((List.range k).map fun i ↦ ds.getD i 0).sum = (ds.take k).sum := by
  induction ds generalizing k with
  | nil => simp
  | cons d ds ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, List.take_succ_cons,
        List.sum_cons]; rw [ih k]

private lemma computableInPolyTime_takeSum_unaryNatList :
    ComputableInPolyTime (encodeProdList encodeUnaryNatList unaryUnit) unaryUnit
      (fun p ↦ (p.1.take p.2).sum) := by
  have hrep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeUnaryNatList unaryUnit) unaryUnit)
      (id : List Bool → List Bool)
      (fun q : (List ℕ × ℕ) × ℕ ↦ List.replicate (q.1.1.getD q.2 0) true) :=
    ((((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_getD_unaryNatList).prodMk
      (pconst true)).comp computableInPolyTime_list_replicate
  exact ((psnd.build_flatMap_bool hrep).comp (computableInPolyTime_length id)).of_eq
    fun ⟨ds, k⟩ ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [List.length_flatMap]
      simpa [List.map_map, Function.comp_def] using sum_map_range_getD ds k

/-! ### 2. `SEQUENCE-B-COLORING` Carrier, Language, Extractors, and $\mathrm{NP}$-Membership -/

/-- Carrier for `SEQUENCE-B-COLORING`: prefix `p` of eventually-`1` sequence, `G`, target `k`. -/
abbrev SeqBColoringInstance : Type := List ℕ × SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(p, (G, k)) : SeqBColoringInstance`. -/
noncomputable def encodeSeqBColoring : SeqBColoringInstance → List (Bool ⊕ (Bool ⊕ Unit)) :=
  encodeProdList encodeUnaryNatList encodeBChromatic

/-- Definitional unfolding of `encodeSeqBColoring`. -/
lemma encodeSeqBColoring_def (I : SeqBColoringInstance) :
    encodeSeqBColoring I = encodeProdList encodeUnaryNatList encodeBChromatic I := by rfl

/-- Evaluation of `encodeSeqBColoring` on `(p, G, k)`. -/
@[simp, grind =] lemma encodeSeqBColoring_apply (p : List ℕ) (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeSeqBColoring (p, G, k) =
      (encodeUnaryNatList p).map Sum.inl ++ (encodeBChromatic (G, k)).map Sum.inr :=
  encodeProdList_apply encodeUnaryNatList encodeBChromatic p (G, k)

/-- Bit-length formula for `encodeSeqBColoring I`. -/
@[simp, grind =] lemma length_encodeSeqBColoring (I : SeqBColoringInstance) :
    (encodeSeqBColoring I).length = I.1.length + I.1.sum + I.2.1.1 * I.2.1.1 + I.2.2 := by
  simp [encodeSeqBColoring_def]; omega

/-- `encodeSeqBColoring` is injective on `SeqBColoringInstance`. -/
theorem encodeSeqBColoring_injective : Function.Injective encodeSeqBColoring := by
  rintro ⟨p₁, I₁⟩ ⟨p₂, I₂⟩ h
  refine Prod.ext (encodeUnaryNatList_injective (by
    simpa [encodeSeqBColoring_def, encodeProdList_apply, List.filterMap_append,
      List.filterMap_map, Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h))
    (encodeBChromatic_injective (by
      simpa [encodeSeqBColoring_def, encodeProdList_apply, List.filterMap_append,
        List.filterMap_map, Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h))

/-- Extracting `I.1` from `I : SeqBColoringInstance` is computable in polynomial time. -/
theorem computableInPolyTime_prefix_seqBColoring :
    ComputableInPolyTime encodeSeqBColoring encodeUnaryNatList Prod.fst :=
  computableInPolyTime_fst encodeUnaryNatList encodeBChromatic

/-- Extracting `I.1.length` from `I : SeqBColoringInstance` is computable in polynomial time. -/
theorem computableInPolyTime_prefixLength_seqBColoring :
    ComputableInPolyTime encodeSeqBColoring unaryUnit (fun I ↦ I.1.length) :=
  computableInPolyTime_prefix_seqBColoring.comp computableInPolyTime_length_unaryNatList

/-- Extracting `I.1.getD i 0` from `I : SeqBColoringInstance` and `i` is in polynomial time. -/
theorem computableInPolyTime_prefixGetD_seqBColoring :
    ComputableInPolyTime (encodeProdList encodeSeqBColoring unaryUnit) unaryUnit
      (fun q ↦ q.1.1.getD q.2 0) :=
  ((pfst.comp computableInPolyTime_prefix_seqBColoring).prodMk psnd).comp
    computableInPolyTime_getD_unaryNatList

/-- Extracting `I.2` from `I : SeqBColoringInstance` is computable in polynomial time. -/
theorem computableInPolyTime_bChromatic_seqBColoring :
    ComputableInPolyTime encodeSeqBColoring encodeBChromatic Prod.snd :=
  computableInPolyTime_snd encodeUnaryNatList encodeBChromatic

/-- Extracting `I.2.1` from `I : SeqBColoringInstance` is computable in polynomial time. -/
theorem computableInPolyTime_graph_seqBColoring :
    ComputableInPolyTime encodeSeqBColoring SimpleGraph.encodeFinGraph (fun I ↦ I.2.1) :=
  computableInPolyTime_bChromatic_seqBColoring.comp computableInPolyTime_graph_bChromatic

/-- Extracting `I.2.2` from `I : SeqBColoringInstance` is computable in polynomial time. -/
theorem computableInPolyTime_target_seqBColoring :
    ComputableInPolyTime encodeSeqBColoring unaryUnit (fun I ↦ I.2.2) :=
  computableInPolyTime_bChromatic_seqBColoring.comp computableInPolyTime_target_bChromatic

/-- Extracting `I.2.1.1` from `I : SeqBColoringInstance` is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_seqBColoring :
    ComputableInPolyTime encodeSeqBColoring unaryUnit (fun I ↦ I.2.1.1) :=
  computableInPolyTime_bChromatic_seqBColoring.comp computableInPolyTime_numVertices_bChromatic

/-- Canonical `SEQUENCE-B-COLORING` language: valid `p`, `1 ≤ k`, `k ≤ φ_{appendOneSeq p}(G)`. -/
def sequenceBColoringLanguage : Set SeqBColoringInstance :=
  {I | IsValidSeqPrefix I.1 ∧ 1 ≤ I.2.2 ∧ I.2.2 ≤ seqBChromaticNumber I.2.1.2 (appendOneSeq I.1)}

/-- Definitional unfolding of `sequenceBColoringLanguage`. -/
lemma sequenceBColoringLanguage_def :
    sequenceBColoringLanguage = {I : SeqBColoringInstance |
      IsValidSeqPrefix I.1 ∧ 1 ≤ I.2.2 ∧
        I.2.2 ≤ seqBChromaticNumber I.2.1.2 (appendOneSeq I.1)} := by rfl

/-- Membership characterization of `sequenceBColoringLanguage`. -/
@[simp, grind =] lemma mem_sequenceBColoringLanguage_iff {I : SeqBColoringInstance} :
    I ∈ sequenceBColoringLanguage ↔ IsValidSeqPrefix I.1 ∧ 1 ≤ I.2.2 ∧
      I.2.2 ≤ seqBChromaticNumber I.2.1.2 (appendOneSeq I.1) := by rfl

/-- Existential characterization of `sequenceBColoringLanguage` via a `Fin r`-coloring. -/
theorem mem_sequenceBColoringLanguage_iff_exists (I : SeqBColoringInstance) :
    I ∈ sequenceBColoringLanguage ↔ IsValidSeqPrefix I.1 ∧ 1 ≤ I.2.2 ∧
      ∃ r : ℕ, r ≤ I.2.1.1 ∧ I.2.2 ≤ r ∧ 0 < r ∧
        ∃ c : I.2.1.2.Coloring (Fin r),
          ColoringRealizes I.2.1.2 c (prefixSeq (appendOneSeq I.1) r) := by
  rw [mem_sequenceBColoringLanguage_iff]
  constructor
  · rintro ⟨hp, h1, hle⟩
    have hpos : ∀ i, 1 ≤ appendOneSeq I.1 i := (isValidInfSeq_iff.mp
      ((isValidSeqPrefix_iff_isValidInfSeq I.1).mp hp)).2
    have hne : (seqSpectrum I.2.1.2 (appendOneSeq I.1)).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : seqBChromaticNumber I.2.1.2 (appendOneSeq I.1) = 0 := by
        rw [seqBChromaticNumber_def, hem]; simp
      omega
    have hmem := Nat.sSup_mem hne (bddAbove_seqSpectrum I.2.1.2 hpos)
    rw [← seqBChromaticNumber_def] at hmem
    obtain ⟨hrpos, hreal⟩ := mem_seqSpectrum_iff.mp hmem
    obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
    exact ⟨hp, h1, seqBChromaticNumber I.2.1.2 (appendOneSeq I.1),
      by simpa using mem_seqSpectrum_le_card hpos hmem, hle, hrpos, c, hc⟩
  · rintro ⟨hp, h1, r, _, hkr, hrpos, c, hc⟩
    have hpos : ∀ i, 1 ≤ appendOneSeq I.1 i := (isValidInfSeq_iff.mp
      ((isValidSeqPrefix_iff_isValidInfSeq I.1).mp hp)).2
    exact ⟨hp, h1, hkr.trans (le_seqBChromaticNumber hpos
      (mem_seqSpectrum_iff.mpr ⟨hrpos, realizesFinSeq_iff.mpr ⟨c, hc⟩⟩))⟩

/-- Concrete positive witness for `sequenceBColoringLanguage`: `([1], K₃, 3)`. -/
def yesWitnessSeqBColoring : SeqBColoringInstance := ([1], ⟨3, ⊤⟩, 3)

/-- Definitional unfolding of `yesWitnessSeqBColoring`. -/
lemma yesWitnessSeqBColoring_def : yesWitnessSeqBColoring = ([1], ⟨3, ⊤⟩, 3) := by rfl

/-- Concrete negative witness for `sequenceBColoringLanguage`: `([1], K₂, 3)`. -/
def noWitnessSeqBColoring : SeqBColoringInstance := ([1], ⟨2, ⊤⟩, 3)

/-- Definitional unfolding of `noWitnessSeqBColoring`. -/
lemma noWitnessSeqBColoring_def : noWitnessSeqBColoring = ([1], ⟨2, ⊤⟩, 3) := by rfl

/-- `yesWitnessSeqBColoring` belongs to `sequenceBColoringLanguage`. -/
theorem yesWitnessSeqBColoring_mem : yesWitnessSeqBColoring ∈ sequenceBColoringLanguage := by
  rw [yesWitnessSeqBColoring_def, mem_sequenceBColoringLanguage_iff_exists]; dsimp only
  have hp : IsValidSeqPrefix [1] := isValidSeqPrefix_iff.mpr ⟨by simp, by simp⟩
  have hreal : ColoringRealizes (⊤ : SimpleGraph (Fin 3))
      (SimpleGraph.selfColoring ⊤) (prefixSeq (appendOneSeq [1]) 3) := by
    rw [coloringRealizes_iff]; intro i
    have hpre : prefixSeq (appendOneSeq [1]) 3 i = 1 := by
      rw [prefixSeq_apply]; by_cases hi : i.1 < 1
      · have hlt : i.1 < ([1] : List ℕ).length := hi
        rw [appendOneSeq_of_lt hlt]; simp [show i.1 = 0 by omega]
      · have hge : ([1] : List ℕ).length ≤ i.1 := by simpa using Nat.not_lt.mp hi
        rw [appendOneSeq_of_ge hge]
    rw [hpre, cdvCount_def]
    have hcdv : IsCDV (⊤ : SimpleGraph (Fin 3)) (SimpleGraph.selfColoring ⊤) i := by
      rw [isCDV_iff_of_surjective (fun a ↦ ⟨a, rfl⟩)]
      intro b; exact if hba : b = i then Or.inl hba else Or.inr ⟨b, by simp [Ne.symm hba], rfl⟩
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨i, rfl, hcdv⟩)
  exact ⟨hp, by decide, 3, le_rfl, le_rfl, by decide, SimpleGraph.selfColoring ⊤, hreal⟩

/-- `noWitnessSeqBColoring` does not belong to `sequenceBColoringLanguage`. -/
theorem noWitnessSeqBColoring_not_mem : noWitnessSeqBColoring ∉ sequenceBColoringLanguage := by
  rw [noWitnessSeqBColoring_def, mem_sequenceBColoringLanguage_iff_exists]
  rintro ⟨_, _, r, hr, h3r, _⟩; dsimp only at hr h3r; omega

/-- Non-vacuity: `sequenceBColoringLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_sequenceBColoringLanguage :
    ∃ I₁ I₂ : SeqBColoringInstance,
      I₁ ∈ sequenceBColoringLanguage ∧ I₂ ∉ sequenceBColoringLanguage :=
  ⟨yesWitnessSeqBColoring, noWitnessSeqBColoring,
    yesWitnessSeqBColoring_mem, noWitnessSeqBColoring_not_mem⟩

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_iff (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false = true ↔ G.2.Adj i j := by
  let _ := Classical.decRel G.2.Adj
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_eq_one (r a : ℕ) (ha : a < r) :
    ((List.range r).filter (fun i ↦ decide (i = a))).length = 1 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    show ((List.range r).filter (fun i ↦ decide (i = a))).toFinset = {a} by
      ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_singleton]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩,
    Finset.card_singleton]

private lemma exists_unique_of_count_range_eq_one {r : ℕ} {p : ℕ → Bool}
    (h : ((List.range r).filter p).length = 1) :
    ∃ a : Fin r, p a.1 = true ∧ ∀ c < r, p c = true → c = a.1 := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have ham : a ∈ (List.range r).filter p := ha ▸ List.mem_singleton_self a
  simp only [List.mem_filter, List.mem_range] at ham
  exact ⟨⟨a, ham.1⟩, ham.2, fun c hcr hpc ↦ List.mem_singleton.mp
    (ha ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hcr, hpc⟩)⟩

private lemma cdvCount_eq_range_filter {G : SimpleGraph.FinGraph} {r : ℕ}
    {C : G.2.Coloring (Fin r)} (hsurj : Function.Surjective C) {w : List Bool}
    (hwget : ∀ {u : ℕ} (hu : u < G.1) {c : ℕ} (_hc : c < r),
      w.getD (u * G.1 + c) false = true ↔ (C ⟨u, hu⟩).1 = c) (c : Fin r) :
    cdvCount G.2 C c = ((List.range G.1).filter fun u ↦
      w.getD (u * G.1 + c.1) false && (List.range r).all fun c' ↦ (List.range G.1).any fun v ↦
        (decide (u = v) || (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false) &&
        w.getD (v * G.1 + c') false).length := by
  classical
  rw [cdvCount_eq_finset_card (G := G.2) (c := C) c,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, List.all_eq_true]
    refine ⟨u.2, (hwget u.2 c.2).mpr (congrArg Fin.val hu.1), fun c' hc' ↦ ?_⟩
    rw [List.mem_range] at hc'; rw [List.any_eq_true]
    rcases (isCDV_iff_of_surjective hsurj).mp hu.2 ⟨c', hc'⟩ with hself | ⟨v, huv, hvcol⟩
    · exact ⟨u.1, List.mem_range.mpr u.2, (Bool.and_eq_true _ _).mpr
        ⟨(Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl)),
          (hwget u.2 hc').mpr (congrArg Fin.val hself.symm)⟩⟩
    · exact ⟨v.1, List.mem_range.mpr v.2, (Bool.and_eq_true _ _).mpr
        ⟨(Bool.or_eq_true _ _).mpr (Or.inr ((encodeFinGraph_getD_iff G u v).mpr huv)),
          (hwget v.2 hc').mpr (congrArg Fin.val hvcol)⟩⟩
  · rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      List.all_eq_true] at hu
    refine ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.ext ((hwget hu.1 c.2).mp hu.2.1), (isCDV_iff_of_surjective hsurj).mpr fun a ↦ ?_⟩, rfl⟩
    obtain ⟨v, hv, hcond⟩ := List.any_eq_true.mp (hu.2.2 a.1 (List.mem_range.mpr a.2))
    rw [List.mem_range] at hv; rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
    have hcv : C ⟨v, hv⟩ = a := Fin.ext ((hwget hv a.2).mp hcond.2)
    exact hcond.1.elim (fun huv ↦ Or.inl (hcv.symm.trans (congrArg C (Fin.ext huv.symm))))
      fun hadj ↦ Or.inr ⟨⟨v, hv⟩, (encodeFinGraph_getD_iff G ⟨u, hu.1⟩ ⟨v, hv⟩).mp hadj, hcv⟩

/-- `sequenceBColoringLanguage` belongs to `InNP encodeSeqBColoring`. -/
theorem sequenceBColoringLanguage_inNP :
    InNP encodeSeqBColoring sequenceBColoringLanguage := by
  let enc := encodeProdList encodeSeqBColoring (id : List Bool → List Bool)
  let encR := encodeProdList enc unaryUnit
  let encRC := encodeProdList encR unaryUnit
  let encRCU := encodeProdList encRC unaryUnit
  let encRCUV := encodeProdList (encodeProdList encRCU unaryUnit) unaryUnit
  have hI : PT enc encodeSeqBColoring Prod.fst := pfst
  have hw : PT enc id Prod.snd := psnd
  have hpLen := hI.comp computableInPolyTime_prefixLength_seqBColoring
  have hn := hI.comp computableInPolyTime_numVertices_seqBColoring
  have hk := hI.comp computableInPolyTime_target_seqBColoring
  have hpi : PTU (encodeProdList enc unaryUnit) (fun q ↦ q.1.1.1.getD q.2 0) :=
    ((pfst.comp hI).prodMk psnd).comp computableInPolyTime_prefixGetD_seqBColoring
  have hpPos := hpLen.forall_lt (ple (pconst 1) hpi)
  have hpi2 : PTU (encodeProdList (encodeProdList enc unaryUnit) unaryUnit)
      (fun q ↦ q.1.1.1.1.getD q.2 0) :=
    (((pfst.comp pfst).comp hI).prodMk psnd).comp computableInPolyTime_prefixGetD_seqBColoring
  have hpAnti := hpLen.forall_lt ((pfst.comp hpLen).forall_lt
    ((plt (pfst.comp psnd) psnd).not.or (ple hpi2 (pfst.comp hpi))))
  have hbitsR : PT encR id (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.2.1) :=
    pfst.comp ((hI.comp computableInPolyTime_graph_seqBColoring).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl))
  have hnR : PTU encR (fun q ↦ q.1.1.2.1.1) := pfst.comp hn
  have hwR : PT encR id (fun q ↦ q.1.2) := pfst.comp hw
  have hrR : PTU encR (fun q ↦ q.2) := psnd
  have hqR : PTU encR (fun q ↦ q.1.1.1.length) := pfst.comp hpLen
  have huniq := hnR.forall_lt (peq ((pfst.comp hrR).count_lt (pgetD (pfst.comp (pfst.comp hwR))
    (padd (pmul (pfst.comp psnd) (pfst.comp (pfst.comp hnR))) psnd))) (pconst 1))
  let toR3 : PT (encodeProdList encRCU unaryUnit) encR (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  let hu3 : PTU (encodeProdList encRCU unaryUnit) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hprop := hnR.forall_lt ((pfst.comp hnR).forall_lt (((pfst.comp pfst).comp hrR).forall_lt
    ((pgetD (toR3.comp hbitsR) (padd (pmul hu3 (toR3.comp hnR)) (pfst.comp psnd))).and
      ((pgetD (toR3.comp hwR) (padd (pmul hu3 (toR3.comp hnR)) psnd)).and
        (pgetD (toR3.comp hwR) (padd (pmul (pfst.comp psnd) (toR3.comp hnR)) psnd)))).not))
  let toR4 : PT encRCU encR (fun q ↦ q.1.1) := pfst.comp pfst
  let toR5 : PT encRCUV encR (fun q ↦ q.1.1.1.1) := ((pfst.comp pfst).comp pfst).comp pfst
  let hu5 : PTU encRCUV (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hcdvBit : PTB encRCU (fun q ↦
      q.1.1.1.2.getD (q.2 * q.1.1.1.1.2.1.1 + q.1.2) false &&
      (List.range q.1.1.2).all fun c' ↦ (List.range q.1.1.1.1.2.1.1).any fun v ↦
        (decide (q.2 = v) || (SimpleGraph.encodeFinGraph q.1.1.1.1.2.1).getD
          (q.2 * q.1.1.1.1.2.1.1 + v) false) &&
        q.1.1.1.2.getD (v * q.1.1.1.1.2.1.1 + c') false) :=
    (pgetD (toR4.comp hwR) (padd (pmul psnd (toR4.comp hnR)) (pfst.comp psnd))).and
      ((toR4.comp hrR).forall_lt ((((pfst.comp pfst).comp pfst).comp hnR).exists_lt
        (((peq hu5 psnd).or (pgetD (toR5.comp hbitsR)
          (padd (pmul hu5 (toR5.comp hnR)) psnd))).and
          (pgetD (toR5.comp hwR) (padd (pmul psnd (toR5.comp hnR)) (pfst.comp psnd))))))
  have hreq := ComputableInPolyTime.ite (plt psnd (pfst.comp hqR))
    ((((pfst.comp pfst).comp hI).prodMk psnd).comp computableInPolyTime_prefixGetD_seqBColoring)
    (pconst 1)
  have hV := ((hpPos.and hpAnti).and ((ple (pconst 1) hk).and (ple hk hn))).and
    ((padd hn (pconst 1)).exists_lt (((ple (pfst.comp hk) hrR).and huniq).and
      (hprop.and (hrR.forall_lt (ple hreq ((pfst.comp hnR).count_lt hcdvBit))))))
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun I ↦ ?_⟩
  rw [mem_sequenceBColoringLanguage_iff_exists]
  simp only [Polynomial.eval_X, Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true, List.any_eq_true, List.mem_range]
  have hvalid_iff : IsValidSeqPrefix I.1 ↔
      (∀ i < I.1.length, 1 ≤ I.1.getD i 0) ∧
      (∀ i < I.1.length, ∀ j < I.1.length, ¬ i < j ∨ I.1.getD j 0 ≤ I.1.getD i 0) := by
    rw [isValidSeqPrefix_iff, List.pairwise_iff_getElem]
    refine ⟨fun ⟨hpair, hpos⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩,
      fun ⟨hpos, hpair⟩ ↦ ⟨fun i j hi hj hij ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
    · by_cases hij : i < j
      · exact Or.inr (by
          rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
          exact hpair i j hi hj hij)
      · exact Or.inl hij
    · rcases hpair i hi j hj with h | h
      · exact (h hij).elim
      · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h; exact h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [← List.getD_eq_getElem _ _ hi]; exact hpos i hi
  have hreq_eq (r : ℕ) (c : Fin r) : prefixSeq (appendOneSeq I.1) r c =
      if c.1 < I.1.length then I.1.getD c.1 0 else 1 := by
    rw [prefixSeq_apply]; split_ifs with hcq
    · rw [appendOneSeq_of_lt hcq, List.getD_eq_getElem _ _ hcq]
    · rw [appendOneSeq_of_ge (Nat.not_lt.mp hcq)]
  constructor
  · rintro ⟨hp, h1, r, hrn, hkr, _, C, hc⟩
    have hp_pos : ∀ i, 1 ≤ appendOneSeq I.1 i := (isValidInfSeq_iff.mp
      ((isValidSeqPrefix_iff_isValidInfSeq I.1).mp hp)).2
    have hc' : ColoringRealizes I.2.1.2 C (fun i : Fin r ↦ appendOneSeq I.1 i.1) :=
      (funext fun i ↦ prefixSeq_apply _ _ _) ▸ hc
    have hsurj : Function.Surjective C := hc'.surjective fun i ↦ hp_pos i.1
    let n := I.2.1.1
    let w : List Bool := (List.range (n * n)).map fun p ↦
      if hlt : p < n * n then decide ((C ⟨p / n, Nat.div_lt_of_lt_mul hlt⟩).1 = p % n)
      else false
    have hwget : ∀ {u c : ℕ} (hu : u < n) (hc' : c < n),
        w.getD (u * n + c) false = decide ((C ⟨u, hu⟩).1 = c) := fun {u c} hu hc' ↦ by
      have ⟨hpos, hidx⟩ : 0 < n ∧ u * n + c < n * n := ⟨by omega, by nlinarith⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
      simp [hidx, show (u * n + c) / n = u by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hc', add_zero],
        show (u * n + c) % n = c by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']]
    refine ⟨w, by
        simp only [w, n, List.length_map, List.length_range, length_encodeSeqBColoring]; omega,
      ⟨hvalid_iff.mp hp, ⟨h1, hkr.trans hrn⟩⟩, r, Nat.lt_succ_of_le hrn,
      ⟨hkr, fun u hu ↦ ?_⟩, ⟨fun u hu v hv c hc' ↦ ?_, fun c hc' ↦ ?_⟩⟩
    · rw [show (List.range r).filter (fun c ↦ w.getD (u * n + c) false) =
            (List.range r).filter (fun c ↦ decide (c = (C ⟨u, hu⟩).1)) from
          List.filter_congr fun c hc'' ↦ by
            rw [hwget hu ((List.mem_range.mp hc'').trans_le hrn)]; simp [eq_comm],
        count_range_eq_one r _ (C ⟨u, hu⟩).2]
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.2.1).getD (u * n + v) false = true
      · right; have hne := C.valid ((encodeFinGraph_getD_iff I.2.1 ⟨u, hu⟩ ⟨v, hv⟩).mp hadj)
        rw [hwget hu (hc'.trans_le hrn), hwget hv (hc'.trans_le hrn)]
        exact if hcu : (C ⟨u, hu⟩).1 = c then
          Or.inr (decide_eq_false fun h ↦ hne (Fin.ext (hcu.trans h.symm)))
        else Or.inl (decide_eq_false hcu)
      · exact Or.inl (Bool.eq_false_iff.mpr hadj)
    · have hcdv_le := (coloringRealizes_iff.mp hc) ⟨c, hc'⟩
      rw [hreq_eq r ⟨c, hc'⟩] at hcdv_le
      have hcnt := cdvCount_eq_range_filter (G := I.2.1) (w := w) hsurj
        (fun {_} hu {_} hc'' ↦ by rw [hwget hu (hc''.trans_le hrn)]; simp) ⟨c, hc'⟩
      simpa only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq] using hcdv_le.trans_eq hcnt
  · rintro ⟨w, _, ⟨hpv, h1, _⟩, r, hrn1, ⟨hkr, huniq⟩, hprop, hcdv⟩
    have hp := hvalid_iff.mpr hpv
    choose col hbit hcol_eq using fun u : Fin I.2.1.1 ↦
      exists_unique_of_count_range_eq_one (huniq u.1 u.2)
    let C : I.2.1.2.Coloring (Fin r) := SimpleGraph.Coloring.mk col fun {u v} huv heq ↦ by
      rcases hprop u.1 u.2 v.1 v.2 (col u).1 (col u).2 with h | h | h
      · exact Bool.noConfusion (h.symm.trans ((encodeFinGraph_getD_iff I.2.1 u v).mpr huv))
      · exact Bool.noConfusion (h.symm.trans (hbit u))
      · exact Bool.noConfusion (h.symm.trans (heq ▸ hbit v))
    have hC_iff : ∀ {u} (hu : u < I.2.1.1) {c} (hc' : c < r),
        w.getD (u * I.2.1.1 + c) false = true ↔ (C ⟨u, hu⟩).1 = c := fun {u} hu {c} hc' ↦
      ⟨fun hw' ↦ (hcol_eq ⟨u, hu⟩ c hc' hw').symm, fun heq ↦ (heq ▸ hbit ⟨u, hu⟩)⟩
    have hsurj : Function.Surjective C := fun c ↦ by
      have hcnt := hcdv c.1 c.2
      have h1_le : 1 ≤ if c.1 < I.1.length then I.1.getD c.1 0 else 1 := by
        split_ifs with hlt
        · rw [List.getD_eq_getElem _ _ hlt]; exact hp.2 _ (List.getElem_mem hlt)
        · exact le_refl 1
      have hpos := lt_of_lt_of_le Nat.zero_lt_one (h1_le.trans hcnt)
      obtain ⟨u, hu⟩ := List.length_pos_iff_exists_mem.mp hpos
      rw [List.mem_filter, List.mem_range, Bool.and_eq_true] at hu
      exact ⟨⟨u, hu.1⟩, Fin.ext ((hC_iff hu.1 c.2).mp hu.2.1)⟩
    refine ⟨hp, h1, r, Nat.lt_succ_iff.mp hrn1, hkr, lt_of_lt_of_le h1 hkr, C,
      coloringRealizes_iff.mpr fun c ↦ ?_⟩
    rw [hreq_eq r c]
    have hcnt := cdvCount_eq_range_filter (G := I.2.1) hsurj hC_iff c
    simpa only [hcnt, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] using hcdv c.1 c.2

/-! ### 3. Paper's Graph Extension `seqExtendGraph` and Exact Reduction Lemma -/

private def blockIdx : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, u => if u < a then 0 else blockIdx as (u - a) + 1

private lemma take_sum_le_sum (p : List ℕ) (k : ℕ) : (p.take k).sum ≤ p.sum := by
  induction p generalizing k with
  | nil => simp
  | cons a as ih => cases k with | zero => simp | succ k => simp [ih k]

private lemma take_succ_sum {p : List ℕ} {i : ℕ} (hi : i < p.length) :
    (p.take (i + 1)).sum = (p.take i).sum + p[i] := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ, ih hi]; omega

private lemma blockIdx_eq_iff :
    ∀ (p : List ℕ) (i u : ℕ), i < p.length →
      ((p.take i).sum ≤ u ∧ u < (p.take (i + 1)).sum ↔ u < p.sum ∧ blockIdx p u = i)
  | [], i, _, hi => absurd hi (Nat.not_lt_zero i)
  | a :: as, 0, u, _ => by
    simp only [List.take_zero, List.sum_nil, Nat.zero_le, true_and, List.take_succ_cons,
      List.sum_cons, blockIdx, Nat.add_zero]
    constructor
    · intro hu; exact ⟨lt_of_lt_of_le hu (Nat.le_add_right a as.sum), by simp [hu]⟩
    · intro ⟨_, hblk⟩; by_cases hu : u < a <;> [exact hu; simp [hu] at hblk]
  | a :: as, i + 1, u, hi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    simp only [List.take_succ_cons, List.sum_cons, blockIdx]
    by_cases hu : u < a
    · simp only [hu, ↓reduceIte, Nat.zero_ne_add_one, and_false, iff_false, not_and, not_lt]
      intro _; omega
    · simp only [hu, ↓reduceIte, Nat.add_right_cancel_iff]
      have hih := blockIdx_eq_iff as i (u - a) hi; omega

private lemma blockIdx_lt : ∀ (p : List ℕ) {u : ℕ}, u < p.sum → blockIdx p u < p.length
  | [], u, hu => by simp at hu
  | a :: as, u, hu => by
    dsimp only [blockIdx, List.length_cons]; split_ifs with h
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (blockIdx_lt as (by simp only [List.sum_cons] at hu; omega))

/-- Paper's graph construction $H(p, G)$ (`s-b-colorings-final.tex:253-261`): adds `p.length`
independent sets $U_i$ of sizes $p[i]$, joins $U_i$ completely to $U_j$ ($i \ne j$) and to all of
$G$, and preserves all edges within $G$. -/
def seqExtendGraph (p : List ℕ) (G : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨p.sum + G.1,
    { Adj := fun u v ↦
        if hu : u.1 < p.sum then
          if hv : v.1 < p.sum then blockIdx p u.1 ≠ blockIdx p v.1 else True
        else
          if hv : v.1 < p.sum then True
          else G.2.Adj ⟨u.1 - p.sum, by omega⟩ ⟨v.1 - p.sum, by omega⟩
      symm := ⟨fun u v h ↦ by
        by_cases hu : u.1 < p.sum <;> by_cases hv : v.1 < p.sum <;> simp_all only [↓reduceDIte]
        · exact h.symm
        · exact h.symm⟩
      loopless := ⟨fun u h ↦ by
        by_cases hu : u.1 < p.sum <;> simp_all only [↓reduceDIte]
        · exact h rfl
        · exact G.2.loopless.irrefl _ h⟩ }⟩

/-- The number of vertices of `seqExtendGraph p G` is `p.sum + G.1`. -/
@[simp, grind =] lemma seqExtendGraph_numVertices (p : List ℕ) (G : SimpleGraph.FinGraph) :
    (seqExtendGraph p G).1 = p.sum + G.1 := by rfl

private lemma seqExtendGraph_adj_bb {p : List ℕ} {G : SimpleGraph.FinGraph}
    {u v : Fin (seqExtendGraph p G).1} (hu : u.1 < p.sum) (hv : v.1 < p.sum) :
    (seqExtendGraph p G).2.Adj u v ↔ blockIdx p u.1 ≠ blockIdx p v.1 := by
  change (if _ : u.1 < p.sum then if _ : v.1 < p.sum then _ else _ else _) ↔ _; simp [hu, hv]

private lemma seqExtendGraph_adj_bg {p : List ℕ} {G : SimpleGraph.FinGraph}
    {u v : Fin (seqExtendGraph p G).1} (hu : u.1 < p.sum) (hv : p.sum ≤ v.1) :
    (seqExtendGraph p G).2.Adj u v := by
  change (if _ : u.1 < p.sum then if _ : v.1 < p.sum then _ else _ else _)
  simp [hu, Nat.not_lt.mpr hv]

private lemma seqExtendGraph_adj_gb {p : List ℕ} {G : SimpleGraph.FinGraph}
    {u v : Fin (seqExtendGraph p G).1} (hu : p.sum ≤ u.1) (hv : v.1 < p.sum) :
    (seqExtendGraph p G).2.Adj u v := by
  change (if _ : u.1 < p.sum then _ else if _ : v.1 < p.sum then _ else _)
  simp [Nat.not_lt.mpr hu, hv]

private lemma seqExtendGraph_adj_gg {p : List ℕ} {G : SimpleGraph.FinGraph} (v₁ v₂ : Fin G.1) :
    (seqExtendGraph p G).2.Adj ⟨p.sum + v₁.1, by simp⟩
      ⟨p.sum + v₂.1, by simp⟩ ↔ G.2.Adj v₁ v₂ := by
  change (if _ : p.sum + v₁.1 < p.sum then _ else
    if _ : p.sum + v₂.1 < p.sum then _ else _) ↔ _
  simp [show ¬ p.sum + v₁.1 < p.sum by omega]

/-- Exact reduction equivalence (`s-b-colorings-final.tex:253-261`): for any positive prefix `p`,
graph `G`, and `1 ≤ k`, `k ≤ φ(G)` iff `p.length + k ≤ φ_{appendOneSeq p}(seqExtendGraph p G)`. -/
theorem seqExtendGraph_mem_iff (p : List ℕ) (hp : ∀ x ∈ p, 1 ≤ x)
    (G : SimpleGraph.FinGraph) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ bChromaticNumber G.2 ↔
      p.length + k ≤ seqBChromaticNumber (seqExtendGraph p G).2 (appendOneSeq p) := by
  classical
  let H := seqExtendGraph p G; let S := appendOneSeq p; let q := p.length
  have hS_pos : ∀ i, 1 ≤ S i := fun i ↦ by
    dsimp only [S]; by_cases hi : i < q
    · rw [appendOneSeq_of_lt hi]; exact hp _ (List.getElem_mem hi)
    · rw [appendOneSeq_of_ge (Nat.not_lt.mp hi)]
  have htake_le : ∀ {i j : ℕ} (hi : i < q), j < p[i]'hi → (p.take i).sum + j < p.sum :=
    fun {i j} hi hj ↦ by
      have := (take_succ_sum hi).symm.trans_le (take_sum_le_sum p (i + 1)); omega
  have hrep : ∀ i : Fin q, ∃ u : Fin H.1, u.1 < p.sum ∧ blockIdx p u.1 = i.1 := fun i ↦ by
    have hlt := htake_le i.2 (hp _ (List.getElem_mem i.2))
    refine ⟨⟨(p.take i.1).sum, by simp only [H, seqExtendGraph_numVertices]; omega⟩, by omega,
      ((blockIdx_eq_iff p i.1 _ i.2).mp
        ⟨le_rfl, by rw [take_succ_sum i.2]; have := hp _ (List.getElem_mem i.2); omega⟩).2⟩
  constructor
  · intro hkb
    have hne : {r : ℕ | 0 < r ∧ ∃ c : G.2.Coloring (Fin r),
        Function.Surjective c ∧ IsBColoring G.2 c}.Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : bChromaticNumber G.2 = 0 := by rw [bChromaticNumber_def, hem]; simp
      omega
    let r := bChromaticNumber G.2
    have hmem := Nat.sSup_mem hne (bddAbove_bChromaticNumberSet G.2)
    rw [← bChromaticNumber_def] at hmem
    obtain ⟨hrpos, C, hsurj, hB⟩ := hmem
    let col : Fin H.1 → Fin (q + r) := fun u ↦
      if hu : u.1 < p.sum then
        ⟨blockIdx p u.1, lt_add_of_lt_of_nonneg (blockIdx_lt p hu) (by omega)⟩
      else ⟨q + (C ⟨u.1 - p.sum, by have := u.2; simp [H] at this; omega⟩).1, by omega⟩
    let C' : H.2.Coloring (Fin (q + r)) := SimpleGraph.Coloring.mk col fun {u v} huv heq ↦ by
      by_cases hu : u.1 < p.sum <;> by_cases hv : v.1 < p.sum
      · rw [seqExtendGraph_adj_bb hu hv] at huv
        simp only [col, hu, hv, ↓reduceDIte, Fin.ext_iff] at heq; exact huv heq
      · simp only [col, hu, hv, ↓reduceDIte, Fin.ext_iff] at heq; have := blockIdx_lt p hu; omega
      · simp only [col, hu, hv, ↓reduceDIte, Fin.ext_iff] at heq; have := blockIdx_lt p hv; omega
      · have huv' := (seqExtendGraph_adj_gg (p := p) (G := G)
            ⟨u.1 - p.sum, by have := u.2; simp [H] at this; omega⟩
            ⟨v.1 - p.sum, by have := v.2; simp [H] at this; omega⟩).mp
          (by convert huv using 1 <;> exact Fin.ext (by dsimp; omega))
        simp only [col, hu, hv, ↓reduceDIte, Fin.ext_iff, Nat.add_left_cancel_iff] at heq
        exact C.valid huv' (Fin.ext heq)
    have hC'_bb : ∀ {u : Fin H.1} (hu : u.1 < p.sum), (C' u).1 = blockIdx p u.1 := fun hu ↦ by
      change (col _).1 = _; simp [col, hu]
    have hC'_g : ∀ v : Fin G.1, (C' ⟨p.sum + v.1, by simp [H]⟩).1 = q + (C v).1 := fun v ↦ by
      change (col _).1 = _; simp [col]
    have hsurj' : Function.Surjective C' := fun a ↦ by
      by_cases ha : a.1 < q
      · obtain ⟨u, hu, hbu⟩ := hrep ⟨a.1, ha⟩; exact ⟨u, Fin.ext ((hC'_bb hu).trans hbu)⟩
      · obtain ⟨v, hv⟩ := hsurj ⟨a.1 - q, by omega⟩
        refine ⟨⟨p.sum + v.1, by simp [H]⟩, Fin.ext ?_⟩
        rw [hC'_g, hv]; dsimp; omega
    have hreal' : ColoringRealizes H.2 C' (prefixSeq S (q + r)) := by
      rw [coloringRealizes_iff]; intro a
      by_cases ha : a.1 < q
      · have hpre : prefixSeq S (q + r) a = p[a.1] := by
          rw [prefixSeq_apply]; dsimp only [S]; rw [appendOneSeq_of_lt ha]
        rw [hpre, cdvCount_def]
        let emb : Fin p[a.1] → Fin H.1 := fun j ↦ ⟨(p.take a.1).sum + j.1, by
          have := htake_le ha j.2; simp only [H, seqExtendGraph_numVertices]; omega⟩
        have hinj : Function.Injective emb := fun j₁ j₂ h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
        have hsub : Set.range emb ⊆ {u : Fin H.1 | C' u = a ∧ IsCDV H.2 C' u} := by
          rintro _ ⟨j, rfl⟩
          have hbe := (blockIdx_eq_iff p a.1 ((p.take a.1).sum + j.1) ha).mp
            ⟨Nat.le_add_right _ _, by rw [take_succ_sum ha]; omega⟩
          have hCemb : C' (emb j) = a := Fin.ext ((hC'_bb hbe.1).trans hbe.2)
          refine ⟨hCemb, (isCDV_iff_of_surjective hsurj').mpr fun b ↦ ?_⟩
          by_cases hb : b = a
          · exact Or.inl (hb.trans hCemb.symm)
          · by_cases hbq : b.1 < q
            · obtain ⟨w, hw, hbw⟩ := hrep ⟨b.1, hbq⟩
              refine Or.inr ⟨w, (seqExtendGraph_adj_bb hbe.1 hw).mpr ?_,
                Fin.ext ((hC'_bb hw).trans hbw)⟩
              rw [hbe.2, hbw]; exact fun h ↦ hb (Fin.ext h.symm)
            · obtain ⟨v, hv⟩ := hsurj ⟨b.1 - q, by omega⟩
              exact Or.inr ⟨⟨p.sum + v.1, by simp [H]⟩,
                seqExtendGraph_adj_bg hbe.1 (Nat.le_add_right _ _),
                Fin.ext (by rw [hC'_g, hv]; dsimp; omega)⟩
        exact (by rw [Set.ncard_range_of_injective hinj]; simp :
          p[a.1] = (Set.range emb).ncard).trans_le (Set.ncard_le_ncard hsub)
      · have hpre : prefixSeq S (q + r) a = 1 := by
          rw [prefixSeq_apply]; dsimp only [S]; rw [appendOneSeq_of_ge (Nat.not_lt.mp ha)]
        rw [hpre, cdvCount_def]
        obtain ⟨v, hv, hcdv⟩ := (isBColoring_iff.mp hB) ⟨a.1 - q, by omega⟩
          (hsurj ⟨a.1 - q, by omega⟩)
        let u : Fin H.1 := ⟨p.sum + v.1, by simp [H]⟩
        refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
          ⟨u, Fin.ext (by rw [hC'_g, hv]; dsimp; omega),
            (isCDV_iff_of_surjective hsurj').mpr fun b ↦ ?_⟩)
        by_cases hbq : b.1 < q
        · obtain ⟨w, hw, hbw⟩ := hrep ⟨b.1, hbq⟩
          exact Or.inr ⟨w, seqExtendGraph_adj_gb (Nat.le_add_right _ _) hw,
            Fin.ext ((hC'_bb hw).trans hbw)⟩
        · rcases (isCDV_iff_of_surjective hsurj).mp hcdv ⟨b.1 - q, by omega⟩ with
            heq | ⟨v', huv', hv'⟩
          · exact Or.inl (Fin.ext (by
              rw [hC'_g]; have hve := congrArg Fin.val heq; dsimp at hve; omega))
          · exact Or.inr ⟨⟨p.sum + v'.1, by simp [H]⟩,
              (seqExtendGraph_adj_gg v v').mpr huv', Fin.ext (by rw [hC'_g, hv']; dsimp; omega)⟩
    exact (Nat.add_le_add_left hkb q).trans (le_seqBChromaticNumber hS_pos
      (mem_seqSpectrum_iff.mpr ⟨by omega, realizesFinSeq_iff.mpr ⟨C', hreal'⟩⟩))
  · intro hle
    have hne : (seqSpectrum H.2 S).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : seqBChromaticNumber H.2 S = 0 := by rw [seqBChromaticNumber_def, hem]; simp
      change q + k ≤ seqBChromaticNumber H.2 S at hle; omega
    let r := seqBChromaticNumber H.2 S
    have hmem := Nat.sSup_mem hne (bddAbove_seqSpectrum H.2 hS_pos)
    rw [← seqBChromaticNumber_def] at hmem
    obtain ⟨hrpos, hreal⟩ := mem_seqSpectrum_iff.mp hmem
    obtain ⟨C, hc⟩ := realizesFinSeq_iff.mp hreal
    have hpre_pos : ∀ i : Fin r, 1 ≤ prefixSeq S r i := fun i ↦ by
      rw [prefixSeq_apply]; exact hS_pos i.1
    have hsurj := hc.surjective hpre_pos
    have hB := hc.isBColoring hpre_pos
    have hcol_same : ∀ {u w : Fin H.1}, u.1 < p.sum → C w = C u →
        w.1 < p.sum ∧ blockIdx p w.1 = blockIdx p u.1 := fun {u w} hu heq ↦ by
      by_cases hw : w.1 < p.sum
      · refine ⟨hw, ?_⟩; by_contra hne'; exact C.valid ((seqExtendGraph_adj_bb hw hu).mpr hne') heq
      · exact False.elim (C.valid (seqExtendGraph_adj_bg hu (Nat.not_lt.mp hw)) heq.symm)
    have hmono : ∀ {u₁ u₂ : Fin H.1}, u₁.1 < p.sum → u₂.1 < p.sum →
        blockIdx p u₁.1 = blockIdx p u₂.1 → C u₁ = C u₂ := fun {u₁ u₂} hu₁ hu₂ hb ↦ by
      by_contra hne'
      obtain ⟨w, hCw, hwcdv⟩ := (isBColoring_iff.mp hB) (C u₁) (Set.mem_range_self u₁)
      obtain ⟨hw, hbw⟩ := hcol_same hu₁ hCw
      rcases (isCDV_iff_of_surjective hsurj).mp hwcdv (C u₂) with hself | ⟨v, hwv, hCv⟩
      · exact hne' (hCw.symm.trans hself.symm)
      · obtain ⟨hv, hbv⟩ := hcol_same hu₂ hCv
        exact (seqExtendGraph_adj_bb hw hv).mp hwv ((hbw.trans hb).trans hbv.symm)
    choose rep hrep_lt hrep_blk using hrep
    let blkCol : Fin q → Fin r := fun i ↦ C (rep i)
    have hblk_inj : Function.Injective blkCol := fun i j hij ↦ by
      by_contra hne'
      exact C.valid ((seqExtendGraph_adj_bb (hrep_lt i) (hrep_lt j)).mpr
        (by rw [hrep_blk i, hrep_blk j]; exact Fin.val_ne_of_ne hne')) hij
    have hblk_eq : ∀ {u : Fin H.1} (hu : u.1 < p.sum),
        C u = blkCol ⟨blockIdx p u.1, blockIdx_lt p hu⟩ := fun {u} hu ↦
      hmono hu (hrep_lt ⟨blockIdx p u.1, blockIdx_lt p hu⟩)
        (hrep_blk ⟨blockIdx p u.1, blockIdx_lt p hu⟩).symm
    let Sblk : Finset (Fin r) := Finset.univ.image blkCol
    have hrem_card : Fintype.card {a : Fin r // a ∉ Sblk} = r - q := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [Finset.card_image_of_injective _ hblk_inj, Finset.card_fin]
    let e : {a : Fin r // a ∉ Sblk} ≃ Fin (r - q) := Fintype.equivFinOfCardEq hrem_card
    have hnotin_blk : ∀ v : Fin G.1, C ⟨p.sum + v.1, by simp [H]⟩ ∉ Sblk := fun v hv ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact C.valid (seqExtendGraph_adj_bg (hrep_lt i) (Nat.le_add_right _ _)) hi
    have hof_col : ∀ {a : Fin r}, a ∉ Sblk → ∀ {u : Fin H.1}, C u = a →
        ∃ v : Fin G.1, (⟨p.sum + v.1, by simp [H]⟩ : Fin H.1) = u := fun {a} ha {u} hCu ↦ by
      have hup : p.sum ≤ u.1 := by
        by_contra hlt; apply ha; rw [← hCu, hblk_eq (Nat.lt_of_not_le hlt)]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      exact ⟨⟨u.1 - p.sum, by have := u.2; simp [H] at this; omega⟩, Fin.ext (by dsimp; omega)⟩
    let CG : G.2.Coloring (Fin (r - q)) := SimpleGraph.Coloring.mk
      (fun v ↦ e ⟨C ⟨p.sum + v.1, by simp [H]⟩, hnotin_blk v⟩) fun {v₁ v₂} huv heq ↦
      C.valid ((seqExtendGraph_adj_gg v₁ v₂).mpr huv) (congrArg Subtype.val (e.injective heq))
    have hCG_surj : Function.Surjective CG := fun b ↦ by
      obtain ⟨u, hu⟩ := hsurj (e.symm b).1
      obtain ⟨v, hv⟩ := hof_col (e.symm b).2 hu
      refine ⟨v, e.symm.injective (Subtype.ext ?_)⟩
      change (e.symm (e _)).1 = _
      rw [e.symm_apply_apply]; dsimp; rw [hv, hu]
    have hCG_B : IsBColoring G.2 CG := by
      rw [isBColoring_iff]; intro b _
      obtain ⟨u, hCu, hcdv⟩ := (isBColoring_iff.mp hB) (e.symm b).1 (hsurj _)
      obtain ⟨v, hv⟩ := hof_col (e.symm b).2 hCu
      refine ⟨v, e.symm.injective (Subtype.ext (by
          change (e.symm (e _)).1 = _
          rw [e.symm_apply_apply]; dsimp; rw [hv, hCu])),
        (isCDV_iff_of_surjective hCG_surj).mpr fun b' ↦ ?_⟩
      rcases (isCDV_iff_of_surjective hsurj).mp hcdv (e.symm b').1 with heq | ⟨w, hadj, hCw⟩
      · refine Or.inl (e.symm.injective (Subtype.ext ?_))
        change _ = (e.symm (e _)).1
        rw [e.symm_apply_apply]; dsimp; rw [hv, ← heq]
      · obtain ⟨v', hw⟩ := hof_col (e.symm b').2 hCw
        refine Or.inr ⟨v', (seqExtendGraph_adj_gg v v').mp (hv ▸ hw ▸ hadj),
          e.symm.injective (Subtype.ext ?_)⟩
        change (e.symm (e _)).1 = _
        rw [e.symm_apply_apply]; dsimp; rw [hw, hCw]
    have hqr : q + k ≤ r := hle
    exact le_trans (by omega : k ≤ r - q)
      (le_bChromaticNumber (by omega : 0 < r - q) CG hCG_surj hCG_B)

/-- `seqExtendGraph` is computable in polynomial time (uniformly in `p` and `G`). -/
theorem computableInPolyTime_seqExtendGraph :
    ComputableInPolyTime (encodeProdList encodeUnaryNatList SimpleGraph.encodeFinGraph)
      SimpleGraph.encodeFinGraph (fun q ↦ seqExtendGraph q.1 q.2) := by
  let enc := encodeProdList encodeUnaryNatList SimpleGraph.encodeFinGraph
  let encK := encodeProdList enc unaryUnit
  let encKI := encodeProdList encK unaryUnit
  have hp : PT enc encodeUnaryNatList Prod.fst := pfst
  have hG : PT enc SimpleGraph.encodeFinGraph Prod.snd := psnd
  have hpsum : PTU enc (fun q ↦ q.1.sum) := hp.comp computableInPolyTime_sum_unaryNatList
  have hplen : PTU enc (fun q ↦ q.1.length) := hp.comp computableInPolyTime_length_unaryNatList
  have hn : PTU enc (fun q ↦ q.2.1) :=
    (hG.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun ⟨_, G⟩ ↦ by
        dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hN0 : PTU enc (fun q ↦ q.1.sum + q.2.1) := padd hpsum hn
  have hN : PTU encK (fun q ↦ q.1.1.sum + q.1.2.1) := pfst.comp hN0
  have hpsumK : PTU encK (fun q ↦ q.1.1.sum) := pfst.comp hpsum
  have hnK : PTU encK (fun q ↦ q.1.2.1) := pfst.comp hn
  have hu : PTU encK (fun q ↦ q.2 / (q.1.1.sum + q.1.2.1)) :=
    (psnd.prodMk hN).comp computableInPolyTime_div_unary
  have hv : PTU encK (fun q ↦ q.2 % (q.1.1.sum + q.1.2.1)) := pmod psnd hN
  have hpKI : PT encKI encodeUnaryNatList (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp hp
  have hs0 : PTU encKI (fun q ↦ (q.1.1.1.take q.2).sum) :=
    (hpKI.prodMk psnd).comp computableInPolyTime_takeSum_unaryNatList
  have hs1 : PTU encKI (fun q ↦ (q.1.1.1.take (q.2 + 1)).sum) :=
    (hpKI.prodMk (psnd.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_takeSum_unaryNatList
  have huI : PTU encKI (fun q ↦ q.1.2 / (q.1.1.1.sum + q.1.1.2.1)) := pfst.comp hu
  have hvI : PTU encKI (fun q ↦ q.1.2 % (q.1.1.1.sum + q.1.1.2.1)) := pfst.comp hv
  have hsame : PTB encK (fun q ↦ (List.range q.1.1.length).any fun i ↦
      decide ((q.1.1.take i).sum ≤ q.2 / (q.1.1.sum + q.1.2.1)) &&
      decide (q.2 / (q.1.1.sum + q.1.2.1) < (q.1.1.take (i + 1)).sum) &&
      decide ((q.1.1.take i).sum ≤ q.2 % (q.1.1.sum + q.1.2.1)) &&
      decide (q.2 % (q.1.1.sum + q.1.2.1) < (q.1.1.take (i + 1)).sum)) :=
    (pfst.comp hplen).exists_lt ((((ple hs0 huI).and (plt huI hs1)).and (ple hs0 hvI)).and
      (plt hvI hs1))
  have hGbits : PT encK (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.2) :=
    pfst.comp (hG.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl))
  have hGadj := pgetD hGbits (padd (pmul (psub hu hpsumK) hnK) (psub hv hpsumK))
  have hentry := ComputableInPolyTime.ite (plt hu hpsumK)
    (ComputableInPolyTime.ite (plt hv hpsumK) hsame.not (pconst true))
    (ComputableInPolyTime.ite (plt hv hpsumK) (pconst true) hGadj)
  refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun ⟨p, G⟩ ↦ ?_
  let H := seqExtendGraph p G
  have hH1 : H.1 = p.sum + G.1 := seqExtendGraph_numVertices p G
  refine List.ext_getElem (by simp [SimpleGraph.length_encodeFinGraph]) fun idx hk1 _ ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hk1
  have hpos : 0 < H.1 := Nat.pos_of_ne_zero fun h ↦ by
    change idx < H.1 * H.1 at hk1
    simp [h] at hk1
  let u : Fin H.1 := ⟨idx / H.1, Nat.div_lt_of_lt_mul hk1⟩
  let v : Fin H.1 := ⟨idx % H.1, Nat.mod_lt idx hpos⟩
  have hmul : u.1 * H.1 + v.1 = idx := by simpa [u, v, Nat.mul_comm] using Nat.div_add_mod idx H.1
  have hbit : (SimpleGraph.encodeFinGraph (seqExtendGraph p G))[idx]'(by
      rw [SimpleGraph.length_encodeFinGraph]; exact hk1) = true ↔ H.2.Adj u v := by
    change (SimpleGraph.encodeFinGraph H)[idx]'_ = true ↔ H.2.Adj u v
    rw [← encodeFinGraph_getD_iff H u v, List.getD_eq_getElem (SimpleGraph.encodeFinGraph H)
      false (by rw [SimpleGraph.length_encodeFinGraph, hmul]; exact hk1)]
    simp only [hmul]
  apply Bool.eq_iff_iff.mpr
  simp only [List.getElem_map, List.getElem_range]
  rw [hbit, iff_comm, ← hH1]
  dsimp only [u, v]
  by_cases hu' : idx / H.1 < p.sum <;> by_cases hv' : idx % H.1 < p.sum
  · simp only [hu', hv', decide_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, not_and, and_imp]
    rw [seqExtendGraph_adj_bb hu' hv']
    constructor
    · intro h heq
      have hbi := blockIdx_lt p hu'
      have hb1 := (blockIdx_eq_iff p (blockIdx p (idx / H.1)) (idx / H.1) hbi).mpr ⟨hu', rfl⟩
      have hb2 := (blockIdx_eq_iff p (blockIdx p (idx / H.1)) (idx % H.1) hbi).mpr ⟨hv', heq.symm⟩
      exact absurd hb2.2 (h _ hbi hb1.1 hb1.2 hb2.1)
    · intro h i hi h1 h2 h3 h4
      have hb1 := ((blockIdx_eq_iff p i (idx / H.1) hi).mp ⟨h1, h2⟩).2
      have hb2 := ((blockIdx_eq_iff p i (idx % H.1) hi).mp ⟨h3, h4⟩).2
      exact h (hb1.trans hb2.symm)
  · simp only [hu', hv', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
    exact seqExtendGraph_adj_bg hu' (Nat.not_lt.mp hv')
  · simp only [hu', hv', decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, true_iff]
    exact seqExtendGraph_adj_gb (Nat.not_lt.mp hu') hv'
  · simp only [hu', hv', decide_false, Bool.false_eq_true, ↓reduceIte]
    have hgu : idx / H.1 - p.sum < G.1 := by have := u.2; dsimp [u] at this; omega
    have hgv : idx % H.1 - p.sum < G.1 := by have := v.2; dsimp [v] at this; omega
    rw [encodeFinGraph_getD_iff G ⟨idx / H.1 - p.sum, hgu⟩ ⟨idx % H.1 - p.sum, hgv⟩]
    have heq := seqExtendGraph_adj_gg (p := p) (G := G)
      ⟨idx / H.1 - p.sum, hgu⟩ ⟨idx % H.1 - p.sum, hgv⟩
    convert heq.symm using 2 <;> exact Fin.ext (by dsimp [u, v]; omega)

/-- For any fixed `p`, `G ↦ seqExtendGraph p G` is computable in polynomial time. -/
theorem computableInPolyTime_seqExtendGraph_fixed (p : List ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (seqExtendGraph p) :=
  ((pconst p).prodMk (computableInPolyTime_id SimpleGraph.encodeFinGraph)).comp
    computableInPolyTime_seqExtendGraph

/-! ### 4. Unconditional $\mathrm{NP}$-Completeness (Variable and Fixed Sequence) -/

private lemma poly_toEncodeBChromatic :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      encodeBChromatic id :=
  (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode
    encodeBChromatic_def

/-- Karp reduction map `bChromaticToSequence p (G, k) = (p, seqExtendGraph p G, p.length + k)`. -/
def bChromaticToSequence (p : List ℕ) (I : BChromaticInstance) : SeqBColoringInstance :=
  (p, seqExtendGraph p I.1, p.length + I.2)

/-- Definitional unfolding of `bChromaticToSequence`. -/
lemma bChromaticToSequence_def (p : List ℕ) (I : BChromaticInstance) :
    bChromaticToSequence p I = (p, seqExtendGraph p I.1, p.length + I.2) := by rfl

/-- Evaluation of `bChromaticToSequence` on `(G, k)`. -/
@[simp, grind =] lemma bChromaticToSequence_apply (p : List ℕ) (G : SimpleGraph.FinGraph)
    (k : ℕ) : bChromaticToSequence p (G, k) = (p, seqExtendGraph p G, p.length + k) := by rfl

/-- Exact reduction equivalence for `bChromaticToSequence p I` when `1 ≤ I.2` and `p` is valid. -/
theorem bChromaticToSequence_mem_iff_of_pos {p : List ℕ} (hp : IsValidSeqPrefix p)
    {I : BChromaticInstance} (hk : 1 ≤ I.2) :
    bChromaticToSequence p I ∈ sequenceBColoringLanguage ↔ I ∈ bChromaticLanguage := by
  rw [bChromaticToSequence_def, mem_sequenceBColoringLanguage_iff, mem_bChromaticLanguage_iff]
  dsimp only
  have h1 : 1 ≤ p.length + I.2 := by omega
  have hiff := seqExtendGraph_mem_iff p (isValidSeqPrefix_iff.mp hp).2 I.1 hk
  exact ⟨fun ⟨_, _, hle⟩ ↦ ⟨hk, hiff.mpr hle⟩, fun ⟨_, hle⟩ ↦ ⟨hp, h1, hiff.mp hle⟩⟩

/-- Exact reduction equivalence for `bChromaticToSequence [] I` on all `I : BChromaticInstance`. -/
theorem bChromaticToSequence_nil_mem_iff (I : BChromaticInstance) :
    bChromaticToSequence [] I ∈ sequenceBColoringLanguage ↔ I ∈ bChromaticLanguage := by
  by_cases hk : 1 ≤ I.2
  · exact bChromaticToSequence_mem_iff_of_pos isValidSeqPrefix_nil hk
  · simp [bChromaticToSequence_def, mem_sequenceBColoringLanguage_iff, mem_bChromaticLanguage_iff,
      show I.2 = 0 by omega]

/-- `bChromaticToSequence p` is computable in polynomial time for any fixed `p`. -/
theorem computableInPolyTime_bChromaticToSequence (p : List ℕ) :
    ComputableInPolyTime encodeBChromatic encodeSeqBColoring (bChromaticToSequence p) :=
  (pconst p).prodMk (((computableInPolyTime_graph_bChromatic.comp
    (computableInPolyTime_seqExtendGraph_fixed p)).prodMk
      (padd (pconst p.length) computableInPolyTime_target_bChromatic)).comp
        poly_toEncodeBChromatic)

/-- `bChromaticLanguage` is polynomial-time many-one reducible to `sequenceBColoringLanguage`. -/
theorem polyTimeManyOneReducible_bChromatic_sequenceBColoring :
    PolyTimeManyOneReducible encodeBChromatic encodeSeqBColoring
      bChromaticLanguage sequenceBColoringLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨bChromaticToSequence [],
    computableInPolyTime_bChromaticToSequence [],
    fun I ↦ (bChromaticToSequence_nil_mem_iff I).symm⟩

/-- `sequenceBColoringLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSeqBColoring`. -/
theorem sequenceBColoringLanguage_isNPHard :
    IsNPHard encodeSeqBColoring sequenceBColoringLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_bChromatic.trans
      polyTimeManyOneReducible_bChromatic_sequenceBColoring)

/-- `sequenceBColoringLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeSeqBColoring`. -/
theorem sequenceBColoringLanguage_isNPComplete :
    IsNPComplete encodeSeqBColoring sequenceBColoringLanguage :=
  isNPComplete_iff.mpr ⟨sequenceBColoringLanguage_inNP, sequenceBColoringLanguage_isNPHard⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `sequenceBColoringLanguage`. -/
theorem inP_sequenceBColoringLanguage_iff_eq :
    InP encodeSeqBColoring sequenceBColoringLanguage ↔
      {S : Set SeqBColoringInstance | InP encodeSeqBColoring S} =
        {S : Set SeqBColoringInstance | InNP encodeSeqBColoring S} :=
  sequenceBColoringLanguage_isNPComplete.inP_iff_eq

/-- Fixed-sequence decision problem (`s-b-colorings-final.tex:253-261`): for a fixed eventually-`1`
prefix `p`, decides whether `p` is valid, `1 ≤ k`, and `k ≤ φ_{appendOneSeq p}(G)`. -/
def fixedSeqBColoringLanguage (p : List ℕ) : Set BChromaticInstance :=
  {I | IsValidSeqPrefix p ∧ 1 ≤ I.2 ∧ I.2 ≤ seqBChromaticNumber I.1.2 (appendOneSeq p)}

/-- Definitional unfolding of `fixedSeqBColoringLanguage`. -/
lemma fixedSeqBColoringLanguage_def (p : List ℕ) :
    fixedSeqBColoringLanguage p = {I : BChromaticInstance |
      IsValidSeqPrefix p ∧ 1 ≤ I.2 ∧ I.2 ≤ seqBChromaticNumber I.1.2 (appendOneSeq p)} := by rfl

/-- Membership characterization of `fixedSeqBColoringLanguage`. -/
@[simp, grind =] lemma mem_fixedSeqBColoringLanguage_iff {p : List ℕ} {I : BChromaticInstance} :
    I ∈ fixedSeqBColoringLanguage p ↔
      IsValidSeqPrefix p ∧ 1 ≤ I.2 ∧ I.2 ≤ seqBChromaticNumber I.1.2 (appendOneSeq p) := by rfl

/-- Membership characterization of `fixedSeqBColoringLanguage` for a valid prefix `p`. -/
lemma mem_fixedSeqBColoringLanguage_iff_of_valid {p : List ℕ} (hp : IsValidSeqPrefix p)
    {I : BChromaticInstance} :
    I ∈ fixedSeqBColoringLanguage p ↔
      1 ≤ I.2 ∧ I.2 ≤ seqBChromaticNumber I.1.2 (appendOneSeq p) := by
  rw [mem_fixedSeqBColoringLanguage_iff]; exact and_iff_right_of_imp fun _ ↦ hp

/-- For every prefix `p`, `fixedSeqBColoringLanguage p` belongs to `InNP encodeBChromatic`. -/
theorem fixedSeqBColoringLanguage_inNP (p : List ℕ) :
    InNP encodeBChromatic (fixedSeqBColoringLanguage p) :=
  InNP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨fun I ↦ (p, I),
    (pconst p).prodMk (computableInPolyTime_id encodeBChromatic), fun _ ↦ Iff.rfl⟩)
    sequenceBColoringLanguage_inNP

/-- For any fixed valid prefix `p`, `fixedSeqBColoringLanguage p` is unconditionally
$\mathrm{NP}$-hard under `encodeBChromatic` (`s-b-colorings-final.tex:253-261`). -/
theorem fixedSeqBColoringLanguage_isNPHard (p : List ℕ) (hp : IsValidSeqPrefix p) :
    IsNPHard encodeBChromatic (fixedSeqBColoringLanguage p) := by
  let f : BChromaticInstance → BChromaticInstance := fun I ↦
    if decide (1 ≤ I.2) then (seqExtendGraph p I.1, p.length + I.2) else (I.1, 0)
  have hfP : ComputableInPolyTime encodeBChromatic encodeBChromatic f :=
    ComputableInPolyTime.ite (ple (pconst 1) computableInPolyTime_target_bChromatic)
      (((computableInPolyTime_graph_bChromatic.comp
        (computableInPolyTime_seqExtendGraph_fixed p)).prodMk
          (padd (pconst p.length) computableInPolyTime_target_bChromatic)).comp
            poly_toEncodeBChromatic)
      ((computableInPolyTime_graph_bChromatic.prodMk (pconst 0)).comp poly_toEncodeBChromatic)
  have hf_iff : ∀ I, I ∈ bChromaticLanguage ↔ f I ∈ fixedSeqBColoringLanguage p := fun I ↦ by
    by_cases hk : 1 ≤ I.2
    · have hiff := bChromaticToSequence_mem_iff_of_pos hp hk
      simpa [f, hk, hp, bChromaticToSequence_def, mem_sequenceBColoringLanguage_iff,
        mem_fixedSeqBColoringLanguage_iff] using hiff.symm
    · simp [f, hk]
  exact bChromaticLanguage_isNPHard.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr ⟨f, hfP, hf_iff⟩)

/-- For any fixed valid prefix `p`, `fixedSeqBColoringLanguage p` is unconditionally
$\mathrm{NP}$-complete under `encodeBChromatic`. -/
theorem fixedSeqBColoringLanguage_isNPComplete (p : List ℕ) (hp : IsValidSeqPrefix p) :
    IsNPComplete encodeBChromatic (fixedSeqBColoringLanguage p) :=
  isNPComplete_iff.mpr ⟨fixedSeqBColoringLanguage_inNP p, fixedSeqBColoringLanguage_isNPHard p hp⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `fixedSeqBColoringLanguage p`. -/
theorem inP_fixedSeqBColoringLanguage_iff_eq (p : List ℕ) (hp : IsValidSeqPrefix p) :
    InP encodeBChromatic (fixedSeqBColoringLanguage p) ↔
      {S : Set BChromaticInstance | InP encodeBChromatic S} =
        {S : Set BChromaticInstance | InNP encodeBChromatic S} :=
  (fixedSeqBColoringLanguage_isNPComplete p hp).inP_iff_eq

end Papers.arxiv_2609_08484
