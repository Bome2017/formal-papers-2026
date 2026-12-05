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
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Classical b-Chromatic Number: $\mathrm{NP}$-Membership and $\mathrm{NP}$-Completeness

Formalizes `B-CHROMATIC NUMBER` (`BChromaticInstance`, `encodeBChromatic`, `bChromaticLanguage`)
over `SimpleGraph.FinGraph × ℕ`, proves membership in `Computability.InNP encodeBChromatic`,
builds a polynomial-time Karp reduction `threeSATToBChromatic` from `threeSATLanguage` on a
connected `(2 * n + 2 * m + 4)`-vertex gadget, and establishes $\mathrm{NP}$-completeness and the
$\mathrm{P} = \mathrm{NP}$ collapse criterion under standard Lean axioms.

## Main declarations

- `BChromaticInstance`, `encodeBChromatic`, `bChromaticLanguage`, `yesWitnessBChromatic`,
  `noWitnessBChromatic`, `exists_mem_and_not_mem_bChromaticLanguage` (`_def`/`_apply`/`_iff`),
  `bChromaticLanguage_inNP`, `threeSATToBChromatic`, `threeSATToBChromatic_connected`,
  `threeSATToBChromatic_mem_iff`, `computableInPolyTime_threeSATToBChromatic`,
  `polyTimeManyOneReducible_threeSAT_bChromatic`, `bChromaticLanguage_isNPHard`,
  `bChromaticLanguage_isNPComplete`, `inP_bChromaticLanguage_iff_eq`, and concrete witnesses.

## Source correspondence & errata

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 2
  (line 251), citing Irving and Manlove (1999, Theorem 8). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2609_08484

open Computability

/-! ### 1. Language, Encoding, and Non-Vacuity Witnesses -/

/-- Carrier for `B-CHROMATIC NUMBER`: a finite simple graph paired with target `k : ℕ`. -/
abbrev BChromaticInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : BChromaticInstance`. -/
noncomputable def encodeBChromatic : BChromaticInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

lemma encodeBChromatic_def (I : BChromaticInstance) :
    encodeBChromatic I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := by rfl

@[simp, grind =] lemma encodeBChromatic_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeBChromatic (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

@[simp, grind =] lemma length_encodeBChromatic (I : BChromaticInstance) :
    (encodeBChromatic I).length = I.1.1 * I.1.1 + I.2 := by simp [encodeBChromatic_def]

/-- `encodeBChromatic` is injective on `BChromaticInstance`. -/
theorem encodeBChromatic_injective : Function.Injective encodeBChromatic := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  refine Prod.ext (SimpleGraph.encodeFinGraph_injective (by
    simpa [encodeBChromatic_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h)) (by
    simpa [encodeBChromatic_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (fun l ↦ (l.filterMap Sum.getRight?).length) h)

/-- Canonical `B-CHROMATIC NUMBER` decision language: `(⟨n, G⟩, k)` with `1 ≤ k ≤ φ(G)`. -/
def bChromaticLanguage : Set BChromaticInstance := {I | 1 ≤ I.2 ∧ I.2 ≤ bChromaticNumber I.1.2}

lemma bChromaticLanguage_def : bChromaticLanguage =
    {I : BChromaticInstance | 1 ≤ I.2 ∧ I.2 ≤ bChromaticNumber I.1.2} := by rfl

@[simp, grind =] lemma mem_bChromaticLanguage_iff {I : BChromaticInstance} :
    I ∈ bChromaticLanguage ↔ 1 ≤ I.2 ∧ I.2 ≤ bChromaticNumber I.1.2 := by rfl

/-- Existential characterization of `bChromaticLanguage` via a surjective `Fin r` b-coloring. -/
theorem mem_bChromaticLanguage_iff_exists (I : BChromaticInstance) :
    I ∈ bChromaticLanguage ↔ 1 ≤ I.2 ∧ ∃ r : ℕ, r ≤ I.1.1 ∧ I.2 ≤ r ∧ 0 < r ∧
      ∃ c : I.1.2.Coloring (Fin r), Function.Surjective c ∧ IsBColoring I.1.2 c := by
  rw [mem_bChromaticLanguage_iff]
  refine ⟨fun ⟨h1, hle⟩ ↦ ?_, fun ⟨h1, r, _, hkr, hrpos, c, hsurj, hb⟩ ↦
    ⟨h1, hkr.trans (le_bChromaticNumber hrpos c hsurj hb)⟩⟩
  have hne : {r : ℕ | 0 < r ∧ ∃ c : I.1.2.Coloring (Fin r),
      Function.Surjective c ∧ IsBColoring I.1.2 c}.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    have : bChromaticNumber I.1.2 = 0 := by rw [bChromaticNumber_def, hem]; simp
    omega
  obtain ⟨hrpos, c, hsurj, hb⟩ :=
    bChromaticNumber_def I.1.2 ▸ Nat.sSup_mem hne (bddAbove_bChromaticNumberSet I.1.2)
  exact ⟨h1, bChromaticNumber I.1.2, by simpa using bChromaticNumber_le_card I.1.2,
    hle, hrpos, c, hsurj, hb⟩

/-- Concrete positive witness for `bChromaticLanguage`: `(K₃, 3)`. -/
def yesWitnessBChromatic : BChromaticInstance := (⟨3, ⊤⟩, 3)
lemma yesWitnessBChromatic_def : yesWitnessBChromatic = (⟨3, ⊤⟩, 3) := by rfl

/-- Concrete negative witness for `bChromaticLanguage`: `(K₂, 3)`. -/
def noWitnessBChromatic : BChromaticInstance := (⟨2, ⊤⟩, 3)
lemma noWitnessBChromatic_def : noWitnessBChromatic = (⟨2, ⊤⟩, 3) := by rfl

/-- `yesWitnessBChromatic` belongs to `bChromaticLanguage`. -/
theorem yesWitnessBChromatic_mem : yesWitnessBChromatic ∈ bChromaticLanguage := by
  rw [yesWitnessBChromatic_def, mem_bChromaticLanguage_iff]; dsimp only
  refine ⟨by decide, le_bChromaticNumber (by decide) (SimpleGraph.selfColoring ⊤)
    (fun a ↦ ⟨a, rfl⟩) ((isBColoring_iff).mpr fun a _ ↦
      ⟨a, rfl, (isCDV_iff_of_surjective (fun a ↦ ⟨a, rfl⟩)).mpr fun b ↦
        if hba : b = a then Or.inl hba else Or.inr ⟨b, by simp [Ne.symm hba], rfl⟩⟩)⟩

/-- `noWitnessBChromatic` does not belong to `bChromaticLanguage`. -/
theorem noWitnessBChromatic_not_mem : noWitnessBChromatic ∉ bChromaticLanguage := by
  rw [noWitnessBChromatic_def, mem_bChromaticLanguage_iff]; dsimp only; rintro ⟨_, hle⟩
  have hcard := bChromaticNumber_le_card (⊤ : SimpleGraph (Fin 2)); simp at hcard; omega

/-- Non-vacuity: `bChromaticLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_bChromaticLanguage :
    ∃ I₁ I₂ : BChromaticInstance, I₁ ∈ bChromaticLanguage ∧ I₂ ∉ bChromaticLanguage :=
  ⟨yesWitnessBChromatic, noWitnessBChromatic,
    yesWitnessBChromatic_mem, noWitnessBChromatic_not_mem⟩

/-! ### 2. Token Extractors and $\mathrm{NP}$-Membership -/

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

/-- Extracting `I.1` from `I : BChromaticInstance` is computable in polynomial time. -/
theorem computableInPolyTime_graph_bChromatic :
    ComputableInPolyTime encodeBChromatic SimpleGraph.encodeFinGraph Prod.fst :=
  computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting `I.2` (in unary) from `I : BChromaticInstance` is computable in polynomial time. -/
theorem computableInPolyTime_target_bChromatic :
    ComputableInPolyTime encodeBChromatic unaryUnit Prod.snd :=
  computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting `I.1.1` (unary) from `I : BChromaticInstance` is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_bChromatic :
    ComputableInPolyTime encodeBChromatic unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_bChromatic.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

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

/-- `bChromaticLanguage` belongs to `InNP encodeBChromatic`. -/
theorem bChromaticLanguage_inNP : InNP encodeBChromatic bChromaticLanguage := by
  let enc := encodeProdList encodeBChromatic (id : List Bool → List Bool)
  let encR := encodeProdList enc unaryUnit
  let encRUC := encodeProdList (encodeProdList encR unaryUnit) unaryUnit
  let encRUVC := encodeProdList encRUC unaryUnit
  let encRCUCV := encodeProdList (encodeProdList encRUC unaryUnit) unaryUnit
  have hbitsR : PT encR (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    pfst.comp ((pfst.comp computableInPolyTime_graph_bChromatic).comp
      ((computableInPolyTime_id _).reencode fun _ ↦ rfl))
  have hn : PTU enc (fun p ↦ p.1.1.1) := pfst.comp computableInPolyTime_numVertices_bChromatic
  have hk : PTU enc (fun p ↦ p.1.2) := pfst.comp computableInPolyTime_target_bChromatic
  have hnR : PTU encR (fun q ↦ q.1.1.1.1) := pfst.comp hn
  have hwR : PT encR (id : List Bool → List Bool) (fun q ↦ q.1.2) := pfst.comp psnd
  have hrR : PTU encR (fun q ↦ q.2) := psnd
  have huniq := hnR.forall_lt (peq ((pfst.comp hrR).count_lt (pgetD (pfst.comp (pfst.comp hwR))
    (padd (pmul (pfst.comp psnd) (pfst.comp (pfst.comp hnR))) psnd))) (pconst 1))
  let toR3 : PT encRUVC encR (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  let hu3 : PTU encRUVC (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hprop := hnR.forall_lt ((pfst.comp hnR).forall_lt (((pfst.comp pfst).comp hrR).forall_lt
    ((pgetD (toR3.comp hbitsR) (padd (pmul hu3 (toR3.comp hnR)) (pfst.comp psnd))).and
      ((pgetD (toR3.comp hwR) (padd (pmul hu3 (toR3.comp hnR)) psnd)).and
        (pgetD (toR3.comp hwR) (padd (pmul (pfst.comp psnd) (toR3.comp hnR)) psnd)))).not))
  let toR5 : PT encRCUCV encR (fun q ↦ q.1.1.1.1) := ((pfst.comp pfst).comp pfst).comp pfst
  let hu5 : PTU encRCUCV (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  let toR3c : PT encRUC encR (fun q ↦ q.1.1) := pfst.comp pfst
  have hcdv := hrR.forall_lt ((pfst.comp hnR).exists_lt
    ((pgetD (toR3c.comp hwR) (padd (pmul psnd (toR3c.comp hnR)) (pfst.comp psnd))).and
      ((toR3c.comp hrR).forall_lt ((((pfst.comp pfst).comp pfst).comp hnR).exists_lt
        (((peq hu5 psnd).or (pgetD (toR5.comp hbitsR)
          (padd (pmul hu5 (toR5.comp hnR)) psnd))).and
          (pgetD (toR5.comp hwR) (padd (pmul psnd (toR5.comp hnR)) (pfst.comp psnd))))))))
  have hV := ((ple (pconst 1) hk).and (ple hk hn)).and
    ((padd hn (pconst 1)).exists_lt (((ple (pfst.comp hk) hrR).and huniq).and (hprop.and hcdv)))
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun I ↦ ?_⟩
  rw [mem_bChromaticLanguage_iff_exists]
  simp only [Polynomial.eval_X, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_true]
  constructor
  · rintro ⟨h1, r, hrn, hkr, _, C, hsurj, hB⟩
    let n := I.1.1
    let w : List Bool := (List.range (n * n)).map fun p ↦
      if hp : p < n * n then decide ((C ⟨p / n, Nat.div_lt_of_lt_mul hp⟩).1 = p % n) else false
    have hwget : ∀ {u c : ℕ} (hu : u < n) (hc : c < n),
        w.getD (u * n + c) false = decide ((C ⟨u, hu⟩).1 = c) := fun {u c} hu hc ↦ by
      have ⟨hpos, hidx⟩ : 0 < n ∧ u * n + c < n * n := ⟨by omega, by nlinarith⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
      simp [hidx, show (u * n + c) / n = u by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hc, add_zero],
        show (u * n + c) % n = c by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]]
    refine ⟨w, by simp [w, n], ⟨h1, hkr.trans hrn⟩, r, Nat.lt_succ_of_le hrn,
      ⟨hkr, fun u hu ↦ ?_⟩, ⟨fun u hu v hv c hc ↦ ?_, fun c hc ↦ ?_⟩⟩
    · rw [show (List.range r).filter (fun c ↦ w.getD (u * n + c) false) =
            (List.range r).filter (fun c ↦ decide (c = (C ⟨u, hu⟩).1)) from
          List.filter_congr fun c hc ↦ by
            rw [hwget hu ((List.mem_range.mp hc).trans_le hrn)]; simp [eq_comm],
        count_range_eq_one r _ (C ⟨u, hu⟩).2]
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false = true
      · right; have hne := C.valid ((encodeFinGraph_getD_iff I.1 ⟨u, hu⟩ ⟨v, hv⟩).mp hadj)
        rw [hwget hu (hc.trans_le hrn), hwget hv (hc.trans_le hrn)]
        exact if hcu : (C ⟨u, hu⟩).1 = c then
          Or.inr (decide_eq_false fun h ↦ hne (Fin.ext (hcu.trans h.symm)))
        else Or.inl (decide_eq_false hcu)
      · exact Or.inl (Bool.eq_false_iff.mpr hadj)
    · obtain ⟨u, hCu, hcdv⟩ := (isBColoring_iff.mp hB) ⟨c, hc⟩ (hsurj ⟨c, hc⟩)
      refine ⟨u.1, u.2, by rw [hwget u.2 (hc.trans_le hrn), congrArg Fin.val hCu]; simp,
        fun c' hc' ↦ ?_⟩
      rcases (isCDV_iff_of_surjective hsurj).mp hcdv ⟨c', hc'⟩ with hself | ⟨v, huv, hvcol⟩
      · exact ⟨u.1, u.2, Or.inl rfl, by rw [hwget u.2 (hc'.trans_le hrn)]; simp [← hself]⟩
      · exact ⟨v.1, v.2, Or.inr ((encodeFinGraph_getD_iff I.1 u v).mpr huv),
          by rw [hwget v.2 (hc'.trans_le hrn), hvcol]; simp⟩
  · rintro ⟨w, _, ⟨h1, _⟩, r, hrn1, ⟨hkr, huniq⟩, hprop, hcdv⟩
    choose col hbit hcol_eq using fun u : Fin I.1.1 ↦
      exists_unique_of_count_range_eq_one (huniq u.1 u.2)
    let C : I.1.2.Coloring (Fin r) := SimpleGraph.Coloring.mk col fun {u v} huv heq ↦ by
      rcases hprop u.1 u.2 v.1 v.2 (col u).1 (col u).2 with h | h | h
      · exact Bool.noConfusion (h.symm.trans ((encodeFinGraph_getD_iff I.1 u v).mpr huv))
      · exact Bool.noConfusion (h.symm.trans (hbit u))
      · exact Bool.noConfusion (h.symm.trans (heq ▸ hbit v))
    have hC_of : ∀ {u} (hu : u < I.1.1) {c} (hc : c < r),
        w.getD (u * I.1.1 + c) false = true → C ⟨u, hu⟩ = ⟨c, hc⟩ :=
      fun {u} hu {c} hc hw ↦ Fin.ext (hcol_eq ⟨u, hu⟩ c hc hw).symm
    have hsurj : Function.Surjective C := fun c ↦
      let ⟨u, hu, hwu, _⟩ := hcdv c.1 c.2; ⟨⟨u, hu⟩, hC_of hu c.2 hwu⟩
    refine ⟨h1, r, Nat.lt_succ_iff.mp hrn1, hkr, lt_of_lt_of_le h1 hkr, C, hsurj,
      (isBColoring_iff).mpr fun c _ ↦ ?_⟩
    obtain ⟨u, hu, hwu, hcov⟩ := hcdv c.1 c.2
    refine ⟨⟨u, hu⟩, hC_of hu c.2 hwu, (isCDV_iff_of_surjective hsurj).mpr fun a ↦ ?_⟩
    obtain ⟨v, hv, heq_or_adj, hwv⟩ := hcov a.1 a.2
    exact heq_or_adj.elim (fun huv ↦ Or.inl ((hC_of hv a.2 hwv).symm.trans
      (congrArg C (Fin.ext huv.symm)))) fun hadj ↦
      Or.inr ⟨⟨v, hv⟩, (encodeFinGraph_getD_iff I.1 ⟨u, hu⟩ ⟨v, hv⟩).mp hadj, hC_of hv a.2 hwv⟩

/-! ### 3. Karp Reduction `threeSATToBChromatic` and Exact Equivalence -/

private def bChromDirEdge (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let k := m + 4; let off := 4 + 2 * m
  let j := u - 4
  (decide (u = 0) && (((decide (v = 1) || decide (v = 2)) || decide (v = 3)) ||
    (decide (k ≤ v) && decide (v < off)))) ||
  ((((decide (1 ≤ u) && decide (u < k)) && decide (1 ≤ v)) && decide (v < k)) &&
    !decide (u = v)) ||
  (((decide (off ≤ u) && decide (u < off + 2 * n)) && decide ((u - off) % 2 = 0)) &&
    (decide (v = u + 1) || decide (v = 2))) ||
  ((decide (4 ≤ u) && decide (u < k)) &&
    ((decide (v = off + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1) ||
      decide (v = off + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1)) ||
      decide (v = off + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1)))

private lemma bChromDirEdge_iff (Φ : ThreeSATInstance) (u v : ℕ) :
    bChromDirEdge Φ u v = true ↔
      let n := Φ.numVars; let m := Φ.clauses.length; let k := m + 4; let off := 4 + 2 * m
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ (k ≤ v ∧ v < off))) ∨
      (1 ≤ u ∧ u < k ∧ 1 ≤ v ∧ v < k ∧ u ≠ v) ∨
      (off ≤ u ∧ u < off + 2 * n ∧ (u - off) % 2 = 0 ∧ (v = u + 1 ∨ v = 2)) ∨
      (4 ≤ u ∧ u < k ∧ let j := u - 4
        v = off + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1 ∨
        v = off + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1 ∨
        v = off + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1) := by
  simp only [bChromDirEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, or_assoc, and_assoc]

/-- Polynomial-time Karp reduction from `ThreeSATInstance` to `BChromaticInstance` on a
connected `(2 * n + 2 * m + 4)`-vertex gadget with target `k = m + 4`. -/
def threeSATToBChromatic (Φ : ThreeSATInstance) : BChromaticInstance :=
  let n := Φ.numVars; let m := Φ.clauses.length; let k := m + 4; let off := 4 + 2 * m
  let dir (u v : ℕ) : Bool := let j := u - 4
    (decide (u = 0) && (((decide (v = 1) || decide (v = 2)) || decide (v = 3)) ||
      (decide (k ≤ v) && decide (v < off)))) ||
    ((((decide (1 ≤ u) && decide (u < k)) && decide (1 ≤ v)) && decide (v < k)) &&
      !decide (u = v)) ||
    (((decide (off ≤ u) && decide (u < off + 2 * n)) && decide ((u - off) % 2 = 0)) &&
      (decide (v = u + 1) || decide (v = 2))) ||
    ((decide (4 ≤ u) && decide (u < k)) &&
      ((decide (v = off + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1) ||
        decide (v = off + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1)) ||
        decide (v = off + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1)))
  (⟨2 * n + 2 * m + 4,
    { Adj := fun u v ↦ u ≠ v ∧ (dir u.1 v.1 || dir v.1 u.1) = true
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Bool.or_comm _ _ ▸ h⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, k)

lemma threeSATToBChromatic_def (Φ : ThreeSATInstance) :
    threeSATToBChromatic Φ =
      (let n := Φ.numVars; let m := Φ.clauses.length; let k := m + 4; let off := 4 + 2 * m
       let dir (u v : ℕ) : Bool := let j := u - 4
         (decide (u = 0) && (((decide (v = 1) || decide (v = 2)) || decide (v = 3)) ||
           (decide (k ≤ v) && decide (v < off)))) ||
         ((((decide (1 ≤ u) && decide (u < k)) && decide (1 ≤ v)) && decide (v < k)) &&
           !decide (u = v)) ||
         (((decide (off ≤ u) && decide (u < off + 2 * n)) && decide ((u - off) % 2 = 0)) &&
           (decide (v = u + 1) || decide (v = 2))) ||
         ((decide (4 ≤ u) && decide (u < k)) &&
           ((decide (v = off + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1) ||
             decide (v = off + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1)) ||
             decide (v = off + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1)))
       (⟨2 * n + 2 * m + 4,
         { Adj := fun u v ↦ u ≠ v ∧ (dir u.1 v.1 || dir v.1 u.1) = true
           symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Bool.or_comm _ _ ▸ h⟩⟩
           loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, k)) := by rfl

@[simp, grind =] lemma threeSATToBChromatic_numVertices (Φ : ThreeSATInstance) :
    (threeSATToBChromatic Φ).1.1 = 2 * Φ.numVars + 2 * Φ.clauses.length + 4 := by rfl

@[simp, grind =] lemma threeSATToBChromatic_target (Φ : ThreeSATInstance) :
    (threeSATToBChromatic Φ).2 = Φ.clauses.length + 4 := by rfl

private lemma bChrom_adj_iff (Φ : ThreeSATInstance) (u v : Fin (threeSATToBChromatic Φ).1.1) :
    (threeSATToBChromatic Φ).1.2.Adj u v ↔
      u ≠ v ∧ (bChromDirEdge Φ u.1 v.1 = true ∨ bChromDirEdge Φ v.1 u.1 = true) := by
  change (u ≠ v ∧ (bChromDirEdge Φ u.1 v.1 || bChromDirEdge Φ v.1 u.1) = true) ↔ _
  simp [Bool.or_eq_true]

private lemma bChrom_adj_of_dir {Φ : ThreeSATInstance}
    {u v : Fin (threeSATToBChromatic Φ).1.1} (hne : u.1 ≠ v.1)
    (h : bChromDirEdge Φ u.1 v.1 = true) : (threeSATToBChromatic Φ).1.2.Adj u v :=
  (bChrom_adj_iff Φ u v).mpr ⟨fun he ↦ hne (congrArg Fin.val he), Or.inl h⟩

/-- The gadget graph `(threeSATToBChromatic Φ).1.2` is connected. -/
theorem threeSATToBChromatic_connected (Φ : ThreeSATInstance) :
    (threeSATToBChromatic Φ).1.2.Connected := by
  let G := (threeSATToBChromatic Φ).1.2; have hN := threeSATToBChromatic_numVertices Φ
  let v0 : Fin (threeSATToBChromatic Φ).1.1 := ⟨0, by omega⟩
  let v2 : Fin (threeSATToBChromatic Φ).1.1 := ⟨2, by omega⟩
  have rDir : ∀ {a b : Fin (threeSATToBChromatic Φ).1.1}, a.1 ≠ b.1 →
      bChromDirEdge Φ a.1 b.1 = true → G.Reachable a b := fun hne h ↦
    (bChrom_adj_of_dir hne h).reachable
  have h02 := rDir (a := v0) (b := v2) (by dsimp [v0, v2]; decide)
    ((bChromDirEdge_iff Φ 0 2).mpr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
  have hreach_ev : ∀ a : Fin (threeSATToBChromatic Φ).1.1, 4 + 2 * Φ.clauses.length ≤ a.1 →
      (a.1 - (4 + 2 * Φ.clauses.length)) % 2 = 0 → G.Reachable a v2 := fun a ha hev ↦
    rDir (by dsimp [v2]; omega) ((bChromDirEdge_iff Φ a.1 2).mpr
      (Or.inr (Or.inr (Or.inl ⟨ha, by have := a.2; omega, hev, Or.inr rfl⟩))))
  have hreach2 : ∀ u : Fin (threeSATToBChromatic Φ).1.1, G.Reachable u v2 := fun u ↦
    have huN := u.2
    if hu0 : u.1 = 0 then (Fin.ext hu0 : u = v0) ▸ h02
    else if hu2 : u.1 = 2 then (Fin.ext hu2 : u = v2) ▸ SimpleGraph.Reachable.refl _
    else if huk : u.1 < Φ.clauses.length + 4 then rDir (by dsimp [v2]; omega)
      ((bChromDirEdge_iff Φ u.1 2).mpr
        (Or.inr (Or.inl ⟨by omega, huk, by decide, by omega, by omega⟩)))
    else if huo : u.1 < 4 + 2 * Φ.clauses.length then
      (rDir (a := v0) (b := u) (by dsimp [v0]; omega) ((bChromDirEdge_iff Φ 0 u.1).mpr
        (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨by omega, huo⟩))⟩))).symm.trans h02
    else if hev : (u.1 - (4 + 2 * Φ.clauses.length)) % 2 = 0 then hreach_ev u (by omega) hev
    else let p : Fin (threeSATToBChromatic Φ).1.1 := ⟨u.1 - 1, by omega⟩
      (rDir (a := p) (b := u) (by dsimp [p]; omega) ((bChromDirEdge_iff Φ p.1 u.1).mpr
        (Or.inr (Or.inr (Or.inl ⟨by dsimp [p]; omega, by dsimp [p]; omega, by dsimp [p]; omega,
          Or.inl (by dsimp [p]; omega)⟩))))).symm.trans
        (hreach_ev p (by dsimp [p]; omega) (by dsimp [p]; omega))
  let _ : Nonempty (Fin (threeSATToBChromatic Φ).1.1) := ⟨v0⟩
  exact ⟨fun u v ↦ (hreach2 u).trans (hreach2 v).symm⟩

private lemma clauseLit_lt_N (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length) :
    let off := 4 + 2 * Φ.clauses.length; let N := (threeSATToBChromatic Φ).1.1
    off + 2 * (Φ.clauses[j]'hj).1.1.1 + cond (Φ.clauses[j]'hj).1.2 0 1 < N ∧
    off + 2 * (Φ.clauses[j]'hj).2.1.1.1 + cond (Φ.clauses[j]'hj).2.1.2 0 1 < N ∧
    off + 2 * (Φ.clauses[j]'hj).2.2.1.1 + cond (Φ.clauses[j]'hj).2.2.2 0 1 < N := by
  rw [threeSATToBChromatic_numVertices]
  have h1 := (Φ.clauses[j]'hj).1.1.2; have h2 := (Φ.clauses[j]'hj).2.1.1.2
  have h3 := (Φ.clauses[j]'hj).2.2.1.2
  refine ⟨?_, ?_, ?_⟩ <;> [cases (Φ.clauses[j]'hj).1.2; cases (Φ.clauses[j]'hj).2.1.2;
    cases (Φ.clauses[j]'hj).2.2.2] <;> simp <;> omega

private lemma threeSATToBChromatic_complete (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) : threeSATToBChromatic Φ ∈ bChromaticLanguage := by
  obtain ⟨τ, hτ⟩ := (mem_threeSATLanguage_iff).mp h
  let n := Φ.numVars; let m := Φ.clauses.length; let k := m + 4; let off := 4 + 2 * m
  have hN : (threeSATToBChromatic Φ).1.1 = 2 * n + 2 * m + 4 := threeSATToBChromatic_numVertices Φ
  have hk : (threeSATToBChromatic Φ).2 = k := threeSATToBChromatic_target Φ
  let col (u : Fin (threeSATToBChromatic Φ).1.1) : Fin k :=
    if huk : u.1 < k then ⟨u.1, huk⟩
    else if huo : u.1 < off then ⟨u.1 - m, by omega⟩
    else if (if (u.1 - off) % 2 = 0 then τ ⟨(u.1 - off) / 2, by omega⟩
      else !τ ⟨(u.1 - off) / 2, by omega⟩) then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hcol_hub : ∀ u, u.1 < k → (col u).1 = u.1 := fun u hu ↦ by dsimp only [col]; simp [hu]
  have hcol_pend : ∀ u, ¬ u.1 < k → u.1 < off → (col u).1 = u.1 - m :=
    fun u h1 h2 ↦ by dsimp only [col]; simp only [h1, h2, ↓reduceDIte]
  have hcol_lit01 : ∀ u, ¬ u.1 < k → ¬ u.1 < off → (col u).1 = 0 ∨ (col u).1 = 1 :=
    fun u h1 h2 ↦ by dsimp only [col]; simp only [h1, h2, ↓reduceDIte]; split_ifs <;> simp
  have hcol_lit : ∀ (v : Fin n) (pol : Bool)
      (hv : off + 2 * v.1 + cond pol 0 1 < (threeSATToBChromatic Φ).1.1),
      col ⟨off + 2 * v.1 + cond pol 0 1, hv⟩ =
        if τ v == pol then ⟨0, by omega⟩ else ⟨1, by omega⟩ := fun v pol hv ↦ by
    have hfin : (⟨(off + 2 * v.1 + cond pol 0 1 - off) / 2, by omega⟩ : Fin n) = v :=
      Fin.ext (by cases pol <;> simp; omega)
    have hmod : (off + 2 * v.1 + cond pol 0 1 - off) % 2 = cond pol 0 1 := by
      cases pol <;> simp; omega
    dsimp only [col]; simp only [show ¬ off + 2 * v.1 + cond pol 0 1 < k by omega,
      show ¬ off + 2 * v.1 + cond pol 0 1 < off by omega, ↓reduceDIte, hfin, hmod]
    cases pol <;> cases τ v <;> rfl
  have hdir_ne : ∀ u v : Fin (threeSATToBChromatic Φ).1.1,
      bChromDirEdge Φ u.1 v.1 = true → col u ≠ col v := fun u v hdir heq ↦ by
    have heqv := congrArg Fin.val heq
    rcases (bChromDirEdge_iff Φ u.1 v.1).mp hdir with ⟨hu0, hv⟩ | ⟨_, huk, _, hvk, huv⟩ |
        ⟨huo, _, hev, hv⟩ | ⟨hu4, huk, hv⟩
    · have hcu := hcol_hub u (by omega)
      rcases hv with h | h | h | ⟨_, h⟩ <;> [have := hcol_hub v (by omega);
        have := hcol_hub v (by omega); have := hcol_hub v (by omega);
        have := hcol_pend v (by omega) h] <;> omega
    · have hcu := hcol_hub u huk; have hcv := hcol_hub v hvk; omega
    · have hu_k : ¬ u.1 < k := by omega
      have hu_o : ¬ u.1 < off := by omega
      rcases hv with hv1 | hv2
      · let i : Fin n := ⟨(u.1 - off) / 2, by omega⟩
        have hlt (b : Bool) : off + 2 * i.1 + cond b 0 1 < (threeSATToBChromatic Φ).1.1 := by
          dsimp [i]; cases b <;> simp <;> omega
        rw [show u = ⟨_, hlt true⟩ from Fin.ext (by dsimp [i]; simp; omega),
          show v = ⟨_, hlt false⟩ from Fin.ext (by dsimp [i]; simp; omega),
          hcol_lit, hcol_lit] at heq
        cases hτi : τ i <;> simp [hτi] at heq
      · have hcv := hcol_hub v (by omega); rcases hcol_lit01 u hu_k hu_o with h0 | h1 <;> omega
    · have hcu := hcol_hub u huk; have hvo : off ≤ v.1 := by rcases hv with h | h | h <;> omega
      rcases hcol_lit01 v (by omega) (by omega) with h0 | h1 <;> omega
  let C : (threeSATToBChromatic Φ).1.2.Coloring (Fin k) := SimpleGraph.Coloring.mk col
    fun {u v} hadj ↦ ((bChrom_adj_iff Φ u v).mp hadj).2.elim
      (hdir_ne u v) (fun h ↦ (hdir_ne v u h).symm)
  have hCa : ∀ x, C x = col x := fun _ ↦ rfl
  have hsurj : Function.Surjective C := fun a ↦
    ⟨⟨a.1, by omega⟩, Fin.ext (by rw [hCa]; exact hcol_hub _ a.2)⟩
  refine (mem_bChromaticLanguage_iff_exists _).mpr ⟨by rw [hk]; omega, k, by omega, by rw [hk],
    by omega, C, hsurj, (isBColoring_iff).mpr fun a _ ↦ ?_⟩
  let u : Fin (threeSATToBChromatic Φ).1.1 := ⟨a.1, by omega⟩
  have hCu : C u = a := Fin.ext (by rw [hCa]; exact hcol_hub u a.2)
  refine ⟨u, hCu, (isCDV_iff_of_surjective hsurj).mpr fun b ↦
    if hba : b = a then Or.inl (hba.trans hCu.symm) else ?_⟩
  by_cases ha0 : a.1 = 0
  · by_cases hb4 : b.1 < 4
    · refine Or.inr ⟨⟨b.1, by omega⟩, bChrom_adj_of_dir (by dsimp [u]; omega)
        ((bChromDirEdge_iff Φ u.1 b.1).mpr (Or.inl ⟨ha0, by
          have : b.1 ≠ 0 := fun h ↦ hba (Fin.ext (h.trans ha0.symm)); omega⟩)),
        Fin.ext (by rw [hCa]; exact hcol_hub ⟨b.1, by omega⟩ b.2)⟩
    · let v : Fin (threeSATToBChromatic Φ).1.1 := ⟨b.1 + m, by omega⟩
      refine Or.inr ⟨v, bChrom_adj_of_dir (by dsimp [u, v]; omega)
        ((bChromDirEdge_iff Φ u.1 v.1).mpr (Or.inl ⟨ha0, Or.inr (Or.inr (Or.inr
          ⟨by dsimp [v, k]; omega, by dsimp [v, off]; omega⟩))⟩)), Fin.ext ?_⟩
      rw [hCa, hcol_pend v (by dsimp [v, k]; omega) (by dsimp [v, off]; omega)]; dsimp [v]; omega
  by_cases hb0 : b.1 = 0
  · by_cases ha4 : a.1 < 4
    · exact Or.inr ⟨⟨0, by omega⟩, (bChrom_adj_of_dir (by dsimp [u]; omega)
        ((bChromDirEdge_iff Φ 0 u.1).mpr (Or.inl ⟨rfl, by dsimp [u]; omega⟩))).symm,
        Fin.ext (by rw [hCa, hcol_hub ⟨0, by omega⟩ (by dsimp; omega)]; simp [hb0])⟩
    · have hj : u.1 - 4 < m := by dsimp [u]; omega
      obtain ⟨hl1b, hl2b, hl3b⟩ := clauseLit_lt_N Φ hj
      have hstep : ∀ (x : Fin n) (pol : Bool)
          (hlx : off + 2 * x.1 + cond pol 0 1 < (threeSATToBChromatic Φ).1.1), τ x = pol →
          bChromDirEdge Φ u.1 (off + 2 * x.1 + cond pol 0 1) = true →
          b = C u ∨ ∃ v, (threeSATToBChromatic Φ).1.2.Adj u v ∧ C v = b :=
        fun x pol hlx hbit hdir ↦
          Or.inr ⟨⟨_, hlx⟩, bChrom_adj_of_dir (by dsimp [u]; omega) hdir, by
            rw [hCa, hcol_lit x pol hlx, show (τ x == pol) = true from beq_iff_eq.mpr hbit]
            exact Fin.ext hb0.symm⟩
      rcases ThreeSATClause.satisfies_iff.mp
          (hτ (Φ.clauses[u.1 - 4]'hj) (List.getElem_mem hj)) with h1 | h2 | h3 <;>
        [refine hstep _ _ hl1b h1 ?_; refine hstep _ _ hl2b h2 ?_;
          refine hstep _ _ hl3b h3 ?_] <;>
        refine (bChromDirEdge_iff Φ u.1 _).mpr (Or.inr (Or.inr (Or.inr
          ⟨by dsimp [u]; omega, a.2, ?_⟩)))
      · exact Or.inl (by simp [m, off, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj])
      · exact Or.inr (Or.inl (by simp [m, off, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj]))
      · exact Or.inr (Or.inr (by simp [m, off, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj]))
  · exact Or.inr ⟨⟨b.1, by omega⟩, bChrom_adj_of_dir (fun h ↦ hba (Fin.ext h.symm))
      ((bChromDirEdge_iff Φ u.1 b.1).mpr (Or.inr (Or.inl
        ⟨by dsimp [u]; omega, a.2, by omega, b.2, fun h ↦ hba (Fin.ext h.symm)⟩))),
      Fin.ext (by rw [hCa, hcol_hub ⟨b.1, by omega⟩ b.2])⟩

private lemma degree_nonhub_lt (Φ : ThreeSATInstance)
    (u : Fin (threeSATToBChromatic Φ).1.1) (hu : Φ.clauses.length + 4 ≤ u.1)
    [DecidableRel (threeSATToBChromatic Φ).1.2.Adj] :
    (threeSATToBChromatic Φ).1.2.degree u < Φ.clauses.length + 3 := by
  let G := (threeSATToBChromatic Φ).1.2; let m := Φ.clauses.length; let k := m + 4
  let off := 4 + 2 * m; have hN := threeSATToBChromatic_numVertices Φ
  by_cases huo : u.1 < off
  · let v0 : Fin (threeSATToBChromatic Φ).1.1 := ⟨0, by omega⟩
    have hsub : G.neighborFinset u ⊆ {v0} := fun v hv ↦ by
      rcases (bChrom_adj_iff Φ u v).mp ((SimpleGraph.mem_neighborFinset G u v).mp hv) with
        ⟨_, huv | hvu⟩
      · rcases (bChromDirEdge_iff Φ u.1 v.1).mp huv with
          ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      · rcases (bChromDirEdge_iff Φ v.1 u.1).mp hvu with ⟨hv0, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h | h⟩ | ⟨_, _, h | h | h⟩ <;> try omega
        exact Finset.mem_singleton.mpr (Fin.ext hv0)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_singleton v0).le
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard; dsimp only [G] at hcard; omega
  · let Chub : Finset (Fin (threeSATToBChromatic Φ).1.1) :=
      Finset.univ.filter fun v ↦ 4 ≤ v.1 ∧ v.1 < k
    have hChub_mem : ∀ {v}, v ∈ Chub → 4 ≤ v.1 ∧ v.1 < k := fun hv ↦ (Finset.mem_filter.mp hv).2
    have hChub : Chub.card ≤ m := (Finset.card_le_card_of_injOn (fun v ↦ v.1 - 4)
      (fun v hv ↦ Finset.mem_range.mpr (by have := hChub_mem hv; dsimp only [k, m] at *; omega))
      (fun a ha b hb hab ↦ Fin.ext (by
        have := hChub_mem ha; have := hChub_mem hb; dsimp only [k] at *; omega))).trans_eq
      (Finset.card_range m)
    have huN : u.1 < off + 2 * Φ.numVars := by have := u.2; omega
    let extra : Finset (Fin (threeSATToBChromatic Φ).1.1) :=
      if h : (u.1 - off) % 2 = 0 then {⟨2, by omega⟩, ⟨u.1 + 1, by omega⟩}
      else {⟨u.1 - 1, by omega⟩}
    have hextra : extra.card ≤ 2 := by
      dsimp only [extra]; split_ifs <;> [exact (Finset.card_insert_le _ _).trans (by simp); simp]
    have hsub : G.neighborFinset u ⊆ Chub ∪ extra := fun v hv ↦ by
      rcases (bChrom_adj_iff Φ u v).mp ((SimpleGraph.mem_neighborFinset G u v).mp hv) with
        ⟨_, huv | hvu⟩
      · rcases (bChromDirEdge_iff Φ u.1 v.1).mp huv with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hev, hv'⟩ |
          ⟨_, h, _⟩ <;> try omega
        have hev' : (u.1 - off) % 2 = 0 := hev
        refine Finset.mem_union_right _ ?_; dsimp only [extra]; simp only [hev', ↓reduceDIte]
        exact hv'.elim (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
          (fun h ↦ Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      · rcases (bChromDirEdge_iff Φ v.1 u.1).mp hvu with ⟨_, h | h | h | ⟨_, h⟩⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, _, h1 | h2⟩ | ⟨hv4, hvk, _⟩ <;> try omega
        · refine Finset.mem_union_right _ ?_; dsimp only [extra]
          simpa [show ¬ (u.1 - off) % 2 = 0 by omega] using Fin.ext (by dsimp; omega)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hv4, hvk⟩⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle; dsimp only [G] at hle; omega

private lemma threeSATToBChromatic_sound (Φ : ThreeSATInstance)
    (h : threeSATToBChromatic Φ ∈ bChromaticLanguage) : Φ ∈ threeSATLanguage := by
  classical
  obtain ⟨_, r, _, hkr, _, C, hsurj, hB⟩ := (mem_bChromaticLanguage_iff_exists _).mp h
  let G := (threeSATToBChromatic Φ).1.2; let N := (threeSATToBChromatic Φ).1.1
  let m := Φ.clauses.length; let k := m + 4; let off := 4 + 2 * m
  have hN : N = 2 * Φ.numVars + 2 * m + 4 := threeSATToBChromatic_numVertices Φ
  have hk_eq : (threeSATToBChromatic Φ).2 = k := threeSATToBChromatic_target Φ
  rw [hk_eq] at hkr
  have hno_cdv : ∀ u : Fin N, IsCDV G C u → u.1 < k := fun u hcdv ↦ by
    by_contra huk
    have hdeg := degree_nonhub_lt Φ u (Nat.le_of_not_lt huk); change G.degree u < m + 3 at hdeg
    have hcard := (Finset.card_le_card (s := Finset.univ.erase (C u))
      (t := (G.neighborFinset u).image C) fun a ha ↦
      ((isCDV_iff_of_surjective hsurj).mp hcdv a).elim
        (fun heq ↦ ((Finset.mem_erase.mp ha).1 heq).elim) (fun ⟨v, huv, hv⟩ ↦
        Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv, hv⟩)).trans
      Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard; omega
  let H : Finset (Fin N) := Finset.univ.filter fun u : Fin N ↦ u.1 < k
  have hH_card : H.card = k := by
    rw [← Finset.card_fin k]
    exact (Finset.card_bij (s := (Finset.univ : Finset (Fin k))) (t := H)
      (fun i _ ↦ (⟨i.1, by omega⟩ : Fin N))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun u hu ↦ ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
  have hpick_ex : ∀ a : Fin r, ∃ u : Fin N, u ∈ H ∧ C u = a ∧ IsCDV G C u := fun a ↦ by
    obtain ⟨u, hCu, hcdv⟩ := (isBColoring_iff.mp hB) a (hsurj a)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hno_cdv u hcdv⟩, hCu, hcdv⟩
  choose pick hpH hpick_col hpcdv using hpick_ex
  have himg_eq : Finset.univ.image pick = H := Finset.eq_of_subset_of_card_le
    (fun u hu ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu; exact hpH a)
    (by rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
          simpa [hpick_col] using congrArg C hab), Finset.card_fin, hH_card]; exact hkr)
  have hH_cdv : ∀ u ∈ H, IsCDV G C u := fun u hu ↦
    let ⟨a, _, ha⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hu); ha ▸ hpcdv a
  have hH_inj : Set.InjOn C H := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp (himg_eq.symm ▸ (Finset.mem_coe.mp hu₁))
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp (himg_eq.symm ▸ (Finset.mem_coe.mp hu₂))
    rw [show a₁ = a₂ by simpa [hpick_col] using heq]
  let t0 : Fin N := ⟨0, by omega⟩
  have ht0_H : t0 ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ t0, by dsimp [t0, k]; omega⟩
  let γt := C t0
  let τ : Fin Φ.numVars → Bool := fun i ↦ decide (C ⟨off + 2 * i.1, by omega⟩ = γt)
  refine (mem_threeSATLanguage_iff).mpr ⟨τ, fun cl hcl ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  let cj : Fin N := ⟨4 + j, by omega⟩
  have hcj_H : cj ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ cj, by dsimp [cj, k]; omega⟩
  rcases (isCDV_iff_of_surjective hsurj).mp (hH_cdv cj hcj_H) γt with hself | ⟨u, hadj, hCu⟩
  · have hneq : t0.1 = cj.1 := congrArg Fin.val (hH_inj ht0_H hcj_H hself)
    dsimp [t0, cj] at hneq; omega
  · have hu_not_hub : ¬ u.1 < k := fun huk ↦ by
      have hut : u = t0 := hH_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huk⟩) ht0_H hCu
      subst hut; rcases (bChrom_adj_iff Φ cj t0).mp hadj with ⟨_, h1 | h2⟩
      · rcases (bChromDirEdge_iff Φ (4 + j) 0).mp (h1 : bChromDirEdge Φ (4 + j) 0 = true) with
          ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, _, h | h | h⟩ <;> omega
      · rcases (bChromDirEdge_iff Φ 0 (4 + j)).mp (h2 : bChromDirEdge Φ 0 (4 + j) = true) with
          ⟨_, h | h | h | ⟨h, _⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    obtain ⟨hl1b, hl2b, hl3b⟩ := clauseLit_lt_N Φ hj
    have hu_lit : u.1 = off + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1 ∨
        u.1 = off + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1 ∨
        u.1 = off + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1 := by
      rcases (bChrom_adj_iff Φ cj u).mp hadj with ⟨_, h1 | h2⟩
      · rcases (bChromDirEdge_iff Φ (4 + j) u.1).mp
            (h1 : bChromDirEdge Φ (4 + j) u.1 = true) with
            ⟨h, _⟩ | ⟨_, _, _, huk, _⟩ | ⟨h, _⟩ | ⟨_, _, hl⟩ <;> try omega
        simpa [show 4 + j - 4 = j by omega] using hl
      · rcases (bChromDirEdge_iff Φ u.1 (4 + j)).mp
            (h2 : bChromDirEdge Φ u.1 (4 + j) = true) with
            ⟨h, _⟩ | ⟨_, huk, _⟩ | ⟨_, _, _, h | h⟩ | ⟨_, huk, _⟩ <;> omega
    have hlit_sat : ∀ (v : Fin Φ.numVars) (pol : Bool) (hvu : off + 2 * v.1 + cond pol 0 1 < N),
        u.1 = off + 2 * v.1 + cond pol 0 1 → τ v = pol := fun v pol hvu hueq ↦ by
      rw [show u = ⟨off + 2 * v.1 + cond pol 0 1, hvu⟩ from Fin.ext hueq] at hCu
      cases pol
      · simp only [Bool.cond_false] at hCu
        let xp : Fin N := ⟨off + 2 * v.1, by omega⟩
        have hadj_pn : G.Adj xp ⟨off + 2 * v.1 + 1, hvu⟩ :=
          bChrom_adj_of_dir (by dsimp [xp]; omega) ((bChromDirEdge_iff Φ xp.1 _).mpr
            (Or.inr (Or.inr (Or.inl ⟨by dsimp [xp]; omega, by dsimp [xp]; omega,
              by dsimp [xp]; omega, Or.inl (by dsimp [xp])⟩))))
        simp [τ, xp, show C xp ≠ γt from fun h ↦ C.valid hadj_pn (h.trans hCu.symm)]
      · simp only [Bool.cond_true, add_zero] at hCu; simp [τ, hCu]
    simp only [clauseLit1Var_of_lt hj, clauseLit2Var_of_lt hj, clauseLit3Var_of_lt hj,
      clauseLit1Pol_of_lt hj, clauseLit2Pol_of_lt hj, clauseLit3Pol_of_lt hj] at hu_lit
    rw [ThreeSATClause.satisfies_iff]
    exact hu_lit.elim (fun h1 ↦ Or.inl (hlit_sat _ _ hl1b h1)) fun h23 ↦
      h23.elim (fun h2 ↦ Or.inr (Or.inl (hlit_sat _ _ hl2b h2)))
        (fun h3 ↦ Or.inr (Or.inr (hlit_sat _ _ hl3b h3)))

/-- Exact Karp soundness and completeness of `threeSATToBChromatic`. -/
theorem threeSATToBChromatic_mem_iff (Φ : ThreeSATInstance) :
    threeSATToBChromatic Φ ∈ bChromaticLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToBChromatic_sound Φ, threeSATToBChromatic_complete Φ⟩

/-! ### 4. Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

private lemma computableInPolyTime_bChromDirEdge :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ bChromDirEdge q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ : PT enc encodeThreeSAT (fun q ↦ q.1) := pfst
  have hu : PTU enc (fun q ↦ q.2.1) := psnd.comp pfst
  have hv : PTU enc (fun q ↦ q.2.2) := psnd.comp psnd
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hk := padd hm (pconst 4); have hoff := padd (pconst 4) (pmul (pconst 2) hm)
  have hN := padd hoff (pmul (pconst 2) (hΦ.comp computableInPolyTime_numVars_threeSAT))
  have ht := (peq hu (pconst 0)).and ((((peq hv (pconst 1)).or (peq hv (pconst 2))).or
    (peq hv (pconst 3))).or ((ple hk hv).and (plt hv hoff)))
  have hhub := ((((ple (pconst 1) hu).and (plt hu hk)).and (ple (pconst 1) hv)).and
    (plt hv hk)).and (peq hu hv).not
  have hvar := (((ple hoff hu).and (plt hu hN)).and
    (peq (pmod (psub hu hoff) (pconst 2)) (pconst 0))).and
    ((peq hv (padd hu (pconst 1))).or (peq hv (pconst 2)))
  have hj := psub hu (pconst 4)
  let lit {vF : ThreeSATInstance × ℕ → ℕ} {pF : ThreeSATInstance × ℕ → Bool}
      (hvC : PTU (encodeProdList encodeThreeSAT unaryUnit) vF)
      (hpC : PTB (encodeProdList encodeThreeSAT unaryUnit) pF) :=
    padd (padd hoff (pmul (pconst 2) ((hΦ.prodMk hj).comp hvC)))
      (ComputableInPolyTime.ite ((hΦ.prodMk hj).comp hpC) (pconst 0) (pconst 1))
  have hcl := ((ple (pconst 4) hu).and (plt hu hk)).and
    (((peq hv (lit computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit1Pol)).or
      (peq hv (lit computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol))).or
      (peq hv (lit computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol)))
  refine (((ht.or hhub).or hvar).or hcl).of_eq fun ⟨Φ, u, v⟩ ↦ ?_
  simp only [bChromDirEdge, Function.comp_apply, Bool.cond_eq_ite]

/-- `threeSATToBChromatic` is computable in polynomial time from `encodeThreeSAT` to
`encodeBChromatic`. -/
theorem computableInPolyTime_threeSATToBChromatic :
    ComputableInPolyTime encodeThreeSAT encodeBChromatic threeSATToBChromatic := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : PT enc encodeThreeSAT (fun q ↦ q.1) := pfst; have hk : PTU enc (fun q ↦ q.2) := psnd
  have hN0 : PTU encodeThreeSAT (fun Φ ↦ 2 * Φ.numVars + 2 * Φ.clauses.length + 4) :=
    padd (padd (pmul (pconst 2) computableInPolyTime_numVars_threeSAT)
      (pmul (pconst 2) computableInPolyTime_numClauses_threeSAT)) (pconst 4)
  have hN := hΦ.comp hN0; have hu := (hk.prodMk hN).comp computableInPolyTime_div_unary
  have hv := pmod hk hN
  have hdirUV := (hΦ.prodMk (hu.prodMk hv)).comp computableInPolyTime_bChromDirEdge
  have hdirVU := (hΦ.prodMk (hv.prodMk hu)).comp computableInPolyTime_bChromDirEdge
  have hentry := (peq hu hv).not.and (hdirUV.or hdirVU)
  have hGraph :
      PT encodeThreeSAT SimpleGraph.encodeFinGraph (fun Φ ↦ (threeSATToBChromatic Φ).1) := by
    refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun Φ ↦ ?_
    let I := (threeSATToBChromatic Φ).1
    have hI1 : I.1 = 2 * Φ.numVars + 2 * Φ.clauses.length + 4 :=
      threeSATToBChromatic_numVertices Φ
    have hpos : 0 < I.1 := by rw [hI1]; omega
    refine List.ext_getElem (by simp only [SimpleGraph.length_encodeFinGraph,
      List.length_map, List.length_range, threeSATToBChromatic_numVertices]) fun k hk1 _ ↦ ?_
    rw [SimpleGraph.length_encodeFinGraph] at hk1
    let u : Fin I.1 := ⟨k / I.1, Nat.div_lt_of_lt_mul hk1⟩
    let v : Fin I.1 := ⟨k % I.1, Nat.mod_lt k hpos⟩
    have hmul : u.1 * I.1 + v.1 = k := by simpa [u, v, Nat.mul_comm] using Nat.div_add_mod k I.1
    have hbit : (SimpleGraph.encodeFinGraph (threeSATToBChromatic Φ).1)[k]'(by
        rw [SimpleGraph.length_encodeFinGraph]; exact hk1) = true ↔ I.2.Adj u v := by
      change (SimpleGraph.encodeFinGraph I)[k]'(by
          rw [SimpleGraph.length_encodeFinGraph]; exact hk1) = true ↔ I.2.Adj u v
      rw [← encodeFinGraph_getD_iff I u v, List.getD_eq_getElem (SimpleGraph.encodeFinGraph I)
        false (by rw [SimpleGraph.length_encodeFinGraph, hmul]; exact hk1)]
      simp only [hmul]
    apply Bool.eq_iff_iff.mpr
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, hbit,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true]
    rw [bChrom_adj_iff Φ u v]; simp only [ne_eq, Fin.ext_iff, u, v, ← hI1, I]
  exact hGraph.prodMk ((padd computableInPolyTime_numClauses_threeSAT (pconst 4)).of_eq
    fun Φ ↦ (threeSATToBChromatic_target Φ).symm)

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `bChromaticLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_bChromatic :
    PolyTimeManyOneReducible encodeThreeSAT encodeBChromatic
      threeSATLanguage bChromaticLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToBChromatic,
    computableInPolyTime_threeSATToBChromatic, fun Φ ↦ (threeSATToBChromatic_mem_iff Φ).symm⟩

/-- `bChromaticLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeBChromatic`. -/
theorem bChromaticLanguage_isNPHard : IsNPHard encodeBChromatic bChromaticLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_bChromatic

/-- `bChromaticLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeBChromatic`. -/
theorem bChromaticLanguage_isNPComplete : IsNPComplete encodeBChromatic bChromaticLanguage :=
  IsNPComplete.of_threeSAT_reducible bChromaticLanguage_inNP
    polyTimeManyOneReducible_threeSAT_bChromatic

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `bChromaticLanguage`. -/
theorem inP_bChromaticLanguage_iff_eq :
    InP encodeBChromatic bChromaticLanguage ↔
      {S : Set BChromaticInstance | InP encodeBChromatic S} =
        {S : Set BChromaticInstance | InNP encodeBChromatic S} :=
  bChromaticLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness for `threeSATToBChromatic`. -/
theorem threeSATToBChromatic_satWitness_mem :
    threeSATToBChromatic satWitnessThreeSAT ∈ bChromaticLanguage :=
  (threeSATToBChromatic_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete negative reduction witness for `threeSATToBChromatic`. -/
theorem threeSATToBChromatic_unsatWitness_not_mem :
    threeSATToBChromatic unsatWitnessThreeSAT ∉ bChromaticLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem ((threeSATToBChromatic_mem_iff unsatWitnessThreeSAT).mp h)

end Papers.arxiv_2609_08484
