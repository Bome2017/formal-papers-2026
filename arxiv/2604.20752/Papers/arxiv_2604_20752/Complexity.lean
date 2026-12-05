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

public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2604_20752.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2604_20752.BasicGraphClasses

/-!
# Computational Complexity of the Majority $C$-Chromatic Number

This module formalizes Section 2.1 (`prop:NP-c`, lines 364–368) of Csilla Bujtás, Magda Dettlaff,
Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`),
proving that for every fixed integer $k \ge 2$, deciding $\overline{\chi}_{\geqslant}(G) \ge k$
over finite simple graphs (`SimpleGraph.FinGraph` under `SimpleGraph.encodeFinGraph`) is
$\mathrm{NP}$-complete (`isNPComplete_majorityCColorableFinGraphLanguage`), while for $k \le 1$ the
decision problem lies in $\mathrm{P}$ (`inP_majorityCColorableFinGraphLanguage_le_one`).

## Main declarations

- `majorityCColorableFinGraphLanguage`, `majorityCColorableFinGraphLanguage_def`,
  `mem_majorityCColorableFinGraphLanguage_iff`,
  `cycleGraph_double_mem_majorityCColorableFinGraphLanguage`,
  `completeGraph_two_not_mem_majorityCColorableFinGraphLanguage`.
- `majorityCColorableFinGraphLanguage_inNP`, `inP_majorityCColorableFinGraphLanguage_le_one`.
- `threeSATToMNAE3`, `polyTimeManyOneReducible_threeSAT_mnae3`, `isNPHard_mnae3SATLanguage`.
- `mnae3MinDegTwoToMajority2`, `polyTimeManyOneReducible_mnae3MinDegTwo_majority2`,
  `isNPHard_majorityCColorableFinGraphLanguage_two`.
- `addIsolatedVertices`, `majorityCChromaticNum_addIsolatedVertices`,
  `polyTimeManyOneReducible_majority2_k`, `isNPHard_majorityCColorableFinGraphLanguage`,
  `isNPComplete_majorityCColorableFinGraphLanguage`,
  `inP_majorityCColorableFinGraphLanguage_iff_eq`.

## Source correspondence

Corresponds to Section 2.1 (`prop:NP-c`, lines 364–368) of `arXiv:2604.20752`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph Computability

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma flatMap_finRange_eq_range {α : Type*} (n : ℕ) (f : Fin n → List α) (g : ℕ → List α)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).flatMap f = (List.range n).flatMap g := by
  conv_rhs => rw [← (by simp : (List.finRange n).map Fin.val = List.range n), List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {α : Type*} (n : ℕ) (f : Fin n → α) (g : ℕ → α)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).map f = (List.range n).map g := by
  conv_rhs => rw [← (by simp : (List.finRange n).map Fin.val = List.range n), List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

end LocalCombinators

/-! ### Section 1: Decision Language, Witnesses, and $\mathrm{NP}$ Membership -/

section LanguageAndNP

/-- The decision language of finite simple graphs `I : SimpleGraph.FinGraph` satisfying
`k ≤ majorityCChromaticNum I.2`. -/
def majorityCColorableFinGraphLanguage (k : ℕ) : Set SimpleGraph.FinGraph :=
  {I : SimpleGraph.FinGraph | k ≤ majorityCChromaticNum I.2}

/-- Definitional expansion of `majorityCColorableFinGraphLanguage`. -/
theorem majorityCColorableFinGraphLanguage_def (k : ℕ) :
    majorityCColorableFinGraphLanguage k =
      {I : SimpleGraph.FinGraph | k ≤ majorityCChromaticNum I.2} := rfl

/-- Membership characterization of `majorityCColorableFinGraphLanguage`. -/
@[simp, grind =]
theorem mem_majorityCColorableFinGraphLanguage_iff {k : ℕ} {I : SimpleGraph.FinGraph} :
    I ∈ majorityCColorableFinGraphLanguage k ↔ k ≤ majorityCChromaticNum I.2 := Iff.rfl

/-- Positive non-vacuity witness for `k ≥ 2`: the cycle graph $C_{2k}$ belongs to
`majorityCColorableFinGraphLanguage k`. -/
theorem cycleGraph_double_mem_majorityCColorableFinGraphLanguage {k : ℕ} (hk : 2 ≤ k) :
    (⟨2 * k, cycleGraph (2 * k)⟩ : SimpleGraph.FinGraph) ∈
      majorityCColorableFinGraphLanguage k := by
  rw [mem_majorityCColorableFinGraphLanguage_iff]; dsimp only
  rw [majorityCChromaticNum_cycleGraph (by omega)]; omega

/-- Negative non-tautology witness for `k ≥ 2`: $K_2$ does not belong to
`majorityCColorableFinGraphLanguage k`. -/
theorem completeGraph_two_not_mem_majorityCColorableFinGraphLanguage {k : ℕ} (hk : 2 ≤ k) :
    (⟨2, (⊤ : SimpleGraph (Fin 2))⟩ : SimpleGraph.FinGraph) ∉
      majorityCColorableFinGraphLanguage k := by
  rw [mem_majorityCColorableFinGraphLanguage_iff]; dsimp only
  rw [majorityCChromaticNum_completeGraph_fin (by omega)]; omega

private theorem finGraph_encode_id :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private theorem computableInPolyTime_finGraph_numVars :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma flatMap_getElem_of_length_eq {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a, (f a).length = k) (a b : ℕ) (ha : a < L.length) (hb : b < k) :
    (L.flatMap f)[a * k + b]'(by
      rw [List.length_flatMap, List.map_congr_left (fun x _ ↦ hf x), List.map_const',
        List.sum_replicate, smul_eq_mul]; nlinarith) =
      (f (L[a]'ha))[b]'(by rw [hf]; exact hb) := by
  induction L generalizing a with
  | nil => cases ha
  | cons x xs ih =>
    cases a with
    | zero => simpa [List.flatMap_cons] using List.getElem_append_left (by rw [hf]; exact hb)
    | succ a' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hf]; nlinarith)]
      have hsub : (a' + 1) * k + b - (f x).length = a' * k + b := by rw [hf, Nat.add_one_mul]; omega
      simp only [hsub]; exact ih a' (Nat.lt_of_succ_lt_succ ha)

private lemma encodeFinGraph_getD_of_lt (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj u v) := by
  classical
  let L := (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)
  have hL : SimpleGraph.encodeFinGraph I = L := by rw [SimpleGraph.encodeFinGraph_def]
  have hlt : u.1 * I.1 + v.1 < L.length := by
    rw [← hL, SimpleGraph.length_encodeFinGraph]; nlinarith [u.2, v.2]
  rw [hL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; dsimp only [Option.getD_some]
  simpa [L] using flatMap_getElem_of_length_eq (List.finRange I.1)
    (fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)) I.1 (fun _ ↦ by simp)
    u.1 v.1 (by simp) v.2

private noncomputable def majorityCColoringVerifier (k : ℕ)
    (p : SimpleGraph.FinGraph × List Bool) : Bool :=
  let I := p.1; let w := p.2
  let n := (SimpleGraph.encodeFinGraph I).length.sqrt; let enc := SimpleGraph.encodeFinGraph I
  let surj := (List.range k).all fun c ↦ (List.range n).any fun u ↦ w.getD (u * k + c) false
  let uniq := (List.range n).all fun u ↦
    decide (((List.range k).filter fun c ↦ w.getD (u * k + c) false).length = 1)
  let maj := (List.range n).all fun u ↦
    let deg := ((List.range n).filter fun v ↦ enc.getD (u * n + v) false).length
    let same := ((List.range n).filter fun v ↦ enc.getD (u * n + v) false &&
      (List.range k).any fun c ↦ w.getD (u * k + c) false && w.getD (v * k + c) false).length
    decide (deg ≤ 2 * same)
  surj && uniq && maj

private lemma computableInPolyTime_majorityCColoringVerifier (k : ℕ) :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph id) encodeBool
      (majorityCColoringVerifier k) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let hn0 : ComputableInPolyTime enc unaryUnit _ :=
    pfst.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)
  let hn1 : ComputableInPolyTime enc1 unaryUnit _ := pfst.comp hn0
  let hw2 : ComputableInPolyTime enc2 id _ := pfst.comp (pfst.comp psnd)
  let henc2 : ComputableInPolyTime enc2 id _ := (pfst.comp (pfst.comp pfst)).comp finGraph_encode_id
  let hn2 : ComputableInPolyTime enc2 unaryUnit _ := pfst.comp hn1
  let hw3 : ComputableInPolyTime enc3 id _ := pfst.comp hw2
  let hsurj := (pconst k).forall_lt
    (hn1.exists_lt (pgetD hw2 (padd (pmul psnd (pconst k)) (pfst.comp psnd))))
  let huniq := hn0.forall_lt
    (peq ((pconst k).count_lt (pgetD hw2 (padd (pmul (pfst.comp psnd) (pconst k)) psnd)))
      (pconst 1))
  let hdeg2 := hn1.count_lt (pgetD henc2 (padd (pmul (pfst.comp psnd) hn2) psnd))
  let hsame2 := hn1.count_lt ((pgetD henc2 (padd (pmul (pfst.comp psnd) hn2) psnd)).and
    ((pconst k).exists_lt ((pgetD hw3
      (padd (pmul (pfst.comp (pfst.comp psnd)) (pconst k)) psnd)).and
      (pgetD hw3 (padd (pmul (pfst.comp psnd) (pconst k)) psnd)))))
  exact ((hsurj.and huniq).and (hn0.forall_lt (ple hdeg2 (pmul (pconst 2) hsame2)))).of_eq
    fun ⟨_, _⟩ ↦ rfl

private lemma filter_decide_eq_of_nodup {L : List ℕ} (hnd : L.Nodup) {x : ℕ} (hx : x ∈ L) :
    L.filter (fun c ↦ decide (c = x)) = [x] := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | has
    · rw [List.filter_cons]; simp only [decide_true, ↓reduceIte]; congr 1
      rw [List.filter_eq_nil_iff]; intro b hb; simp [ne_of_mem_of_not_mem hb hnd.1]
    · have hne : a ≠ x := fun heq ↦ hnd.1 (heq ▸ has)
      rw [List.filter_cons]; simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 has

private lemma length_filter_range_eq_card_fin {n : ℕ} (f : ℕ → Bool) (p : Fin n → Prop)
    [DecidablePred p] (hf : ∀ v : Fin n, f v.1 = decide (p v)) :
    ((List.range n).filter f).length = #{v : Fin n | p v} := by
  have hmap : (List.finRange n).map Fin.val = List.range n := by simp
  have hlen : ((List.range n).filter f).length =
      ((List.finRange n).filter fun v : Fin n ↦ decide (p v)).length := by
    rw [← hmap, List.filter_map, List.length_map]
    congr 1; exact List.filter_congr fun v _ ↦ hf v
  rw [hlen]
  let s : Finset (Fin n) := ⟨((List.finRange n).filter fun v : Fin n ↦ decide (p v) : List _),
    Multiset.coe_nodup.mpr ((List.nodup_finRange n).filter _)⟩
  have hs : s = Finset.univ.filter p := by ext v; simp [s]
  rw [← hs]; rfl

private lemma length_filter_adj_eq_degree (I : SimpleGraph.FinGraph) (u : Fin I.1) :
    ((List.range I.1).filter fun v ↦
      (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v) false).length =
      let _ := Classical.decRel I.2.Adj; I.2.degree u := by
  classical
  rw [length_filter_range_eq_card_fin _ (fun v : Fin I.1 ↦ I.2.Adj u v)
      (fun v ↦ encodeFinGraph_getD_of_lt I u v),
    ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]

private lemma length_filter_same_eq_card {k : ℕ} (I : SimpleGraph.FinGraph)
    (w : List Bool) (φ : Fin I.1 → Fin k)
    (hw : ∀ (x : Fin I.1) (c : Fin k), w.getD (x.1 * k + c.1) false = true ↔ φ x = c)
    (u : Fin I.1) :
    ((List.range I.1).filter fun v ↦
      (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v) false &&
      (List.range k).any fun c ↦ w.getD (u.1 * k + c) false && w.getD (v * k + c) false).length =
      let _ := Classical.decRel I.2.Adj; #{v ∈ I.2.neighborFinset u | φ v = φ u} := by
  classical
  rw [length_filter_range_eq_card_fin _ (fun v : Fin I.1 ↦ I.2.Adj u v ∧ φ v = φ u)]
  · congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  · intro v; rw [encodeFinGraph_getD_of_lt I u v]; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨hadj, c, hck, huc, hvc⟩
      exact ⟨hadj, ((hw v ⟨c, hck⟩).mp hvc).trans ((hw u ⟨c, hck⟩).mp huc).symm⟩
    · rintro ⟨hadj, heq⟩
      exact ⟨hadj, (φ u).1, (φ u).2, (hw u (φ u)).mpr rfl, (hw v (φ u)).mpr heq⟩

/-- For every `k ≤ 1`, `majorityCColorableFinGraphLanguage k` belongs to
`Computability.InP SimpleGraph.encodeFinGraph`. -/
theorem inP_majorityCColorableFinGraphLanguage_le_one {k : ℕ} (hk : k ≤ 1) :
    InP SimpleGraph.encodeFinGraph (majorityCColorableFinGraphLanguage k) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · convert InP.univ SimpleGraph.encodeFinGraph using 1; ext I; simp
  · refine inP_iff.mpr ⟨fun I ↦ decide (1 ≤ I.1), fun I ↦ ?_, ?_⟩
    · rw [mem_majorityCColorableFinGraphLanguage_iff, decide_eq_true_eq]
      constructor
      · intro h1; by_contra h0
        have he : IsEmpty (Fin I.1) := ⟨fun v ↦ by have := v.2; omega⟩
        have hm := majorityCChromaticNum_of_isEmpty I.2
        rw [hm] at h1; exact Nat.not_succ_le_zero 0 h1
      · intro h1; have hne : Nonempty (Fin I.1) := ⟨⟨0, h1⟩⟩
        exact one_le_majorityCChromaticNum I.2
    · exact (ple (pconst 1) computableInPolyTime_finGraph_numVars).of_eq fun _ ↦ rfl

/-- For every `k : ℕ`, `majorityCColorableFinGraphLanguage k` belongs to
`Computability.InNP SimpleGraph.encodeFinGraph`. -/
theorem majorityCColorableFinGraphLanguage_inNP (k : ℕ) :
    InNP SimpleGraph.encodeFinGraph (majorityCColorableFinGraphLanguage k) := by
  by_cases hk0 : k = 0
  · subst hk0; exact (inP_majorityCColorableFinGraphLanguage_le_one (by omega)).inNP
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  refine inNP_iff.mpr ⟨Polynomial.C k * Polynomial.X, majorityCColoringVerifier k,
    computableInPolyTime_majorityCColoringVerifier k, fun I ↦ ?_⟩
  classical
  let n := I.1
  have hsqrt : (SimpleGraph.encodeFinGraph I).length.sqrt = n := by
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  rw [mem_majorityCColorableFinGraphLanguage_iff]
  constructor
  · intro hle
    obtain ⟨φ, hsurj, hmaj⟩ := obs_basic_spectrum hk1 hle
    have hnpos : 1 ≤ n := by
      obtain ⟨v, _⟩ := hsurj ⟨0, hk1⟩; exact Nat.pos_of_ne_zero fun h0 ↦ by have := v.2; omega
    let w : List Bool := (List.finRange n).flatMap fun u ↦
      (List.finRange k).map fun c ↦ decide (φ u = c)
    have hlen_w : w.length = n * k := by simp [w, List.length_flatMap, List.sum_replicate, n]
    have hw_getD : ∀ (u : Fin n) (c : Fin k), w.getD (u.1 * k + c.1) false = decide (φ u = c) := by
      intro u c
      have hlt : u.1 * k + c.1 < w.length := by rw [hlen_w]; nlinarith [u.2, c.2]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; dsimp only [Option.getD_some]
      simpa [w] using flatMap_getElem_of_length_eq (List.finRange n)
        (fun i ↦ (List.finRange k).map fun d ↦ decide (φ i = d)) k (fun _ ↦ by simp)
        u.1 c.1 (by simp) c.2
    refine ⟨w, ?_, ?_⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        SimpleGraph.length_encodeFinGraph]; rw [hlen_w]; nlinarith [Nat.le_mul_self n]
    · simp only [majorityCColoringVerifier, hsqrt, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, List.any_eq_true, decide_eq_true_eq]
      refine ⟨⟨fun c hc ↦ ?_, fun u hu ↦ ?_⟩, fun u hu ↦ ?_⟩
      · obtain ⟨v, hv⟩ := hsurj ⟨c, hc⟩; exact ⟨v.1, v.2, by rw [hw_getD v ⟨c, hc⟩, hv]; simp⟩
      · have hfilt :
            (List.range k).filter (fun c ↦ w.getD (u * k + c) false) = [(φ ⟨u, hu⟩).1] := by
          have hcongr : (List.range k).filter (fun c ↦ w.getD (u * k + c) false) =
              (List.range k).filter (fun c ↦ decide (c = (φ ⟨u, hu⟩).1)) :=
            List.filter_congr fun c hc ↦ by
              rw [hw_getD ⟨u, hu⟩ ⟨c, List.mem_range.mp hc⟩]
              exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff, @eq_comm ℕ])
          rw [hcongr]
          exact filter_decide_eq_of_nodup List.nodup_range (List.mem_range.mpr (φ ⟨u, hu⟩).2)
        rw [hfilt]; rfl
      · rw [length_filter_adj_eq_degree I ⟨u, hu⟩, length_filter_same_eq_card I w φ
          (fun x c ↦ by dsimp only [n] at hw_getD; rw [hw_getD x c]; simp) ⟨u, hu⟩]
        exact (isMajorityCColoring_iff_card.mp hmaj) ⟨u, hu⟩
  · rintro ⟨w, _, hw⟩
    simp only [majorityCColoringVerifier, hsqrt, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, List.any_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨hsurj, huniq⟩, hmaj⟩
    have hex_c : ∀ u : Fin n, ∃! c : Fin k, w.getD (u.1 * k + c.1) false = true := fun u ↦ by
      obtain ⟨c₀, hc₀⟩ := List.length_eq_one_iff.mp (huniq u.1 u.2)
      have hmem : c₀ ∈ (List.range k).filter (fun c ↦ w.getD (u.1 * k + c) false) := by
        rw [hc₀]; exact List.mem_singleton_self _
      obtain ⟨hc₀_rng, hc₀_true⟩ := List.mem_filter.mp hmem
      refine ⟨⟨c₀, List.mem_range.mp hc₀_rng⟩, hc₀_true, fun c hc ↦ ?_⟩
      have hc_mem : c.1 ∈ (List.range k).filter (fun d ↦ w.getD (u.1 * k + d) false) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr c.2, hc⟩
      rw [hc₀, List.mem_singleton] at hc_mem; exact Fin.ext hc_mem
    let φ : Fin n → Fin k := fun u ↦ Classical.choose (hex_c u)
    have hφ_iff : ∀ (x : Fin n) (c : Fin k), w.getD (x.1 * k + c.1) false = true ↔ φ x = c :=
      fun x c ↦ ⟨fun h ↦ ((Classical.choose_spec (hex_c x)).2 c h).symm,
        fun h ↦ h ▸ (Classical.choose_spec (hex_c x)).1⟩
    have hsurj_φ : Function.Surjective φ := fun c ↦ by
      obtain ⟨u, hu, hwu⟩ := hsurj c.1 c.2; exact ⟨⟨u, hu⟩, (hφ_iff ⟨u, hu⟩ c).mp hwu⟩
    have hmaj_φ : IsMajorityCColoring I.2 φ := by
      rw [isMajorityCColoring_iff_card]; intro u; have hmu := hmaj u.1 u.2
      rwa [length_filter_adj_eq_degree I u, length_filter_same_eq_card I w φ hφ_iff u] at hmu
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj_φ, hmaj_φ⟩

end LanguageAndNP

/-! ### Section 2: Reduction $\mathrm{3\text{-}SAT} \le_m^p \mathrm{MNAE\text{-}3\text{-}SAT}$ -/

section ThreeSATToMNAE3

/-- Anchor variable (index `0`, normalized to `false`) in `threeSATToMNAE3`. -/
def threeSATZeroAnchor (Φ : ThreeSATInstance) :
    Fin (1 + 2 * Φ.numVars + 2 * Φ.clauses.length) := ⟨0, by omega⟩

/-- Literal variable index for `(i, pol)` in `threeSATToMNAE3`. -/
def threeSATLitVar (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (pol : Bool) :
    Fin (1 + 2 * Φ.numVars + 2 * Φ.clauses.length) :=
  ⟨1 + 2 * i.1 + cond pol 0 1, by cases pol <;> simp <;> omega⟩

/-- Auxiliary clause splitter variable `z_j` in `threeSATToMNAE3`. -/
def threeSATClauseZ (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    Fin (1 + 2 * Φ.numVars + 2 * Φ.clauses.length) :=
  ⟨1 + 2 * Φ.numVars + 2 * j.1, by omega⟩

/-- Auxiliary clause splitter variable `w_j` in `threeSATToMNAE3`. -/
def threeSATClauseW (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    Fin (1 + 2 * Φ.numVars + 2 * Φ.clauses.length) :=
  ⟨1 + 2 * Φ.numVars + 2 * j.1 + 1, by omega⟩

/-- Variable-complementarity clauses for `threeSATToMNAE3`. -/
def threeSATVarClauses (Φ : ThreeSATInstance) :
    List (MNAE3Clause (1 + 2 * Φ.numVars + 2 * Φ.clauses.length)) :=
  (List.finRange Φ.numVars).map fun i ↦
    (threeSATLitVar Φ i true, threeSATLitVar Φ i false, threeSATLitVar Φ i false)

/-- Clause-gadget clauses for `threeSATToMNAE3`. -/
def threeSATBodyClauses (Φ : ThreeSATInstance) :
    List (MNAE3Clause (1 + 2 * Φ.numVars + 2 * Φ.clauses.length)) :=
  (List.finRange Φ.clauses.length).flatMap fun j ↦
    let c := Φ.clauses[j.1]'j.2
    [(threeSATClauseZ Φ j, threeSATClauseW Φ j, threeSATClauseW Φ j),
     (threeSATLitVar Φ c.1.1 c.1.2, threeSATLitVar Φ c.2.1.1 c.2.1.2, threeSATClauseZ Φ j),
     (threeSATClauseW Φ j, threeSATLitVar Φ c.2.2.1 c.2.2.2, threeSATZeroAnchor Φ)]

/-- Explicit polynomial-time reduction from `Computability.ThreeSATInstance` to
`Computability.MNAE3SATInstance`. -/
def threeSATToMNAE3 (Φ : ThreeSATInstance) : MNAE3SATInstance :=
  ⟨1 + 2 * Φ.numVars + 2 * Φ.clauses.length, threeSATVarClauses Φ ++ threeSATBodyClauses Φ⟩

/-- Definitional expansion of `threeSATToMNAE3`. -/
theorem threeSATToMNAE3_def (Φ : ThreeSATInstance) :
    threeSATToMNAE3 Φ =
      ⟨1 + 2 * Φ.numVars + 2 * Φ.clauses.length,
        threeSATVarClauses Φ ++ threeSATBodyClauses Φ⟩ := rfl

/-- `threeSATToMNAE3 Φ` is feasible in `mnae3SATLanguage` if and only if `Φ` is satisfiable in
`threeSATLanguage`. -/
theorem threeSATToMNAE3_mem_iff (Φ : ThreeSATInstance) :
    threeSATToMNAE3 Φ ∈ mnae3SATLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_mnae3SATLanguage_iff, MNAE3SATInstance.isFeasible_iff, mem_threeSATLanguage_iff,
    ThreeSATInstance.isSatisfiable_iff]
  dsimp only [threeSATToMNAE3]
  constructor
  · rintro ⟨τ, hτ⟩
    let τ' : Fin (1 + 2 * Φ.numVars + 2 * Φ.clauses.length) → Bool :=
      fun x ↦ if τ (threeSATZeroAnchor Φ) then !τ x else τ x
    have hτ' : ∀ c ∈ threeSATVarClauses Φ ++ threeSATBodyClauses Φ, c.Satisfies τ' := by
      cases h0 : τ (threeSATZeroAnchor Φ)
      · intro c hc; dsimp only [τ']; simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hτ c hc
      · intro c hc; dsimp only [τ']; simp only [h0, ↓reduceIte]
        exact ((MNAE3SATInstance.forall_satisfies_not_iff ⟨1 + 2 * Φ.numVars +
          2 * Φ.clauses.length, threeSATVarClauses Φ ++ threeSATBodyClauses Φ⟩ τ).mpr hτ) c hc
    have hanc : τ' (threeSATZeroAnchor Φ) = false := by
      cases h0 : τ (threeSATZeroAnchor Φ) <;> simp [τ', h0]
    let σ : Fin Φ.numVars → Bool := fun i ↦ τ' (threeSATLitVar Φ i true)
    have hneg : ∀ i : Fin Φ.numVars, τ' (threeSATLitVar Φ i false) = !(σ i) := fun i ↦ by
      have hc := hτ' (threeSATLitVar Φ i true, threeSATLitVar Φ i false, threeSATLitVar Φ i false)
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
      rw [MNAE3Clause.satisfies_iff] at hc
      cases htrue : σ i <;> cases hfalse : τ' (threeSATLitVar Φ i false) <;> simp_all [σ]
    have hlit : ∀ (i : Fin Φ.numVars) (pol : Bool),
        τ' (threeSATLitVar Φ i pol) = (σ i == pol) := fun i pol ↦ by
      cases pol <;> simp [hneg i, σ]
    refine ⟨σ, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    let jf : Fin Φ.clauses.length := ⟨j, hj⟩
    have hmem_body : ∀ cl ∈ [(threeSATClauseZ Φ jf, threeSATClauseW Φ jf, threeSATClauseW Φ jf),
        (threeSATLitVar Φ (Φ.clauses[j]'hj).1.1 (Φ.clauses[j]'hj).1.2,
         threeSATLitVar Φ (Φ.clauses[j]'hj).2.1.1 (Φ.clauses[j]'hj).2.1.2, threeSATClauseZ Φ jf),
        (threeSATClauseW Φ jf, threeSATLitVar Φ (Φ.clauses[j]'hj).2.2.1
          (Φ.clauses[j]'hj).2.2.2, threeSATZeroAnchor Φ)],
        cl ∈ threeSATVarClauses Φ ++ threeSATBodyClauses Φ := fun _ hcl ↦
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨jf, List.mem_finRange jf, hcl⟩))
    have hc1 := hτ' _ (hmem_body _ (List.mem_cons_self ..))
    have hc2 := hτ' _ (hmem_body _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hc3 := hτ' _ (hmem_body _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
    rw [MNAE3Clause.satisfies_iff] at hc1 hc2 hc3; simp only [hlit, hanc] at hc2 hc3
    rw [ThreeSATClause.satisfies_iff]; by_contra hunsat; push Not at hunsat
    rw [beq_false_of_ne hunsat.1, beq_false_of_ne hunsat.2.1] at hc2
    rw [beq_false_of_ne hunsat.2.2] at hc3
    cases hz : τ' (threeSATClauseZ Φ jf) <;> cases hw : τ' (threeSATClauseW Φ jf) <;> simp_all
  · rintro ⟨σ, hσ⟩
    let τ : Fin (1 + 2 * Φ.numVars + 2 * Φ.clauses.length) → Bool := fun x ↦
      if h0 : x.1 = 0 then false
      else if h1 : x.1 < 1 + 2 * Φ.numVars then
        let val := σ ⟨(x.1 - 1) / 2, by omega⟩
        if (x.1 - 1) % 2 = 0 then val else !val
      else
        let j := (x.1 - (1 + 2 * Φ.numVars)) / 2
        if hj : j < Φ.clauses.length then
          let c := Φ.clauses[j]'hj; let b12 := (σ c.1.1 == c.1.2) || (σ c.2.1.1 == c.2.1.2)
          if (x.1 - (1 + 2 * Φ.numVars)) % 2 = 0 then !b12 else b12
        else false
    have hτ_anc : τ (threeSATZeroAnchor Φ) = false := by
      simp only [τ, threeSATZeroAnchor, ↓reduceDIte]
    have hτ_lit : ∀ (i : Fin Φ.numVars) (pol : Bool),
        τ (threeSATLitVar Φ i pol) = (σ i == pol) := fun i pol ↦ by
      have hi := i.2; cases pol
      · dsimp only [τ, threeSATLitVar, cond]; split_ifs <;> try (exfalso; omega)
        have hfin : (⟨(1 + 2 * i.1 + 1 - 1) / 2, by omega⟩ : Fin Φ.numVars) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; cases σ i <;> rfl
      · dsimp only [τ, threeSATLitVar, cond]; split_ifs <;> try (exfalso; omega)
        have hfin : (⟨(1 + 2 * i.1 + 0 - 1) / 2, by omega⟩ : Fin Φ.numVars) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; cases σ i <;> rfl
    have hτ_z : ∀ j : Fin Φ.clauses.length,
        τ (threeSATClauseZ Φ j) =
          !((σ (Φ.clauses[j.1]'j.2).1.1 == (Φ.clauses[j.1]'j.2).1.2) ||
            (σ (Φ.clauses[j.1]'j.2).2.1.1 == (Φ.clauses[j.1]'j.2).2.1.2)) := fun j ↦ by
      have hj := j.2; dsimp only [τ, threeSATClauseZ]
      simp only [show ¬ 1 + 2 * Φ.numVars + 2 * j.1 = 0 by omega,
        show ¬ 1 + 2 * Φ.numVars + 2 * j.1 < 1 + 2 * Φ.numVars by omega,
        show (1 + 2 * Φ.numVars + 2 * j.1 - (1 + 2 * Φ.numVars)) % 2 = 0 by omega, ↓reduceDIte,
        ↓reduceIte, show (1 + 2 * Φ.numVars + 2 * j.1 - (1 + 2 * Φ.numVars)) / 2 = j.1 by omega,
        hj]
    have hτ_w : ∀ j : Fin Φ.clauses.length,
        τ (threeSATClauseW Φ j) =
          ((σ (Φ.clauses[j.1]'j.2).1.1 == (Φ.clauses[j.1]'j.2).1.2) ||
           (σ (Φ.clauses[j.1]'j.2).2.1.1 == (Φ.clauses[j.1]'j.2).2.1.2)) := fun j ↦ by
      have hj := j.2; dsimp only [τ, threeSATClauseW]
      simp only [show ¬ 1 + 2 * Φ.numVars + 2 * j.1 + 1 = 0 by omega,
        show ¬ 1 + 2 * Φ.numVars + 2 * j.1 + 1 < 1 + 2 * Φ.numVars by omega,
        show ¬ (1 + 2 * Φ.numVars + 2 * j.1 + 1 - (1 + 2 * Φ.numVars)) % 2 = 0 by omega,
        ↓reduceDIte, ↓reduceIte,
        show (1 + 2 * Φ.numVars + 2 * j.1 + 1 - (1 + 2 * Φ.numVars)) / 2 = j.1 by omega, hj]
    refine ⟨τ, fun cl hcl ↦ ?_⟩
    rcases List.mem_append.mp hcl with hvar | hbody
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvar
      simp only [MNAE3Clause.satisfies_iff, hτ_lit]; cases σ i <;> decide
    · obtain ⟨j, _, hjcl⟩ := List.mem_flatMap.mp hbody
      have hcj := ThreeSATClause.satisfies_iff.mp (hσ _ (List.getElem_mem j.2))
      rcases List.mem_cons.mp hjcl with rfl | hjcl
      · simp only [MNAE3Clause.satisfies_iff, hτ_z, hτ_w]
        cases (σ (Φ.clauses[j.1]'j.2).1.1 == (Φ.clauses[j.1]'j.2).1.2 ||
          σ (Φ.clauses[j.1]'j.2).2.1.1 == (Φ.clauses[j.1]'j.2).2.1.2) <;> decide
      rcases List.mem_cons.mp hjcl with rfl | hjcl
      · simp only [MNAE3Clause.satisfies_iff, hτ_lit, hτ_z]
        cases σ (Φ.clauses[j.1]'j.2).1.1 == (Φ.clauses[j.1]'j.2).1.2 <;>
          cases σ (Φ.clauses[j.1]'j.2).2.1.1 == (Φ.clauses[j.1]'j.2).2.1.2 <;> decide
      · rw [List.mem_singleton] at hjcl; subst hjcl
        simp only [MNAE3Clause.satisfies_iff, hτ_w, hτ_lit, hτ_anc]
        have h3 : (σ (Φ.clauses[j.1]'j.2).1.1 == (Φ.clauses[j.1]'j.2).1.2) = true ∨
            (σ (Φ.clauses[j.1]'j.2).2.1.1 == (Φ.clauses[j.1]'j.2).2.1.2) = true ∨
            (σ (Φ.clauses[j.1]'j.2).2.2.1 == (Φ.clauses[j.1]'j.2).2.2.2) = true := by
          simpa [beq_iff_eq] using hcj
        rcases h3 with h | h | h <;> simp [h]

private lemma pencTriple {α αΓ : Type} {ea : α → List αΓ}
    {a b c : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit a)
    (hb : ComputableInPolyTime ea unaryUnit b)
    (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (a x) ++ encodeUnaryNat (b x) ++ encodeUnaryNat (c x)) :=
  papp (papp (ha.comp computableInPolyTime_encodeUnaryNat)
    (hb.comp computableInPolyTime_encodeUnaryNat)) (hc.comp computableInPolyTime_encodeUnaryNat)

/-- `threeSATToMNAE3` is computable in polynomial time from `encodeThreeSAT` to `encodeMNAE3`. -/
theorem computableInPolyTime_threeSATToMNAE3 :
    ComputableInPolyTime encodeThreeSAT encodeMNAE3 threeSATToMNAE3 := by
  let encPair := encodeProdList encodeThreeSAT unaryUnit
  have hΦj : ComputableInPolyTime encPair _ (fun p : ThreeSATInstance × ℕ ↦ (p.1, p.2)) :=
    pfst.prodMk psnd
  have hnP : ComputableInPolyTime encPair unaryUnit _ :=
    pfst.comp computableInPolyTime_numVars_threeSAT
  have hhdr := (padd (padd (pconst 1) (pmul (pconst 2) computableInPolyTime_numVars_threeSAT))
    (pmul (pconst 2) computableInPolyTime_numClauses_threeSAT)).comp
    computableInPolyTime_encodeUnaryNat
  have hp1 := padd (pconst (ea := encPair) 1) (pmul (pconst 2) psnd)
  have hp2 := padd hp1 (pconst 1)
  have hvar := computableInPolyTime_numVars_threeSAT.build_flatMap_bool (pencTriple hp1 hp2 hp2)
  have mkLit : ∀ {pol var},
      ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool pol →
      ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit var →
      ComputableInPolyTime encPair unaryUnit _ := fun hpol hvar ↦
    ComputableInPolyTime.ite (hΦj.comp hpol)
      (padd (pconst 1) (pmul (pconst 2) (hΦj.comp hvar)))
      (padd (pconst 2) (pmul (pconst 2) (hΦj.comp hvar)))
  have hv1 := mkLit computableInPolyTime_clauseLit1Pol computableInPolyTime_clauseLit1Var
  have hv2 := mkLit computableInPolyTime_clauseLit2Pol computableInPolyTime_clauseLit2Var
  have hv3 := mkLit computableInPolyTime_clauseLit3Pol computableInPolyTime_clauseLit3Var
  have hz := padd (padd (pconst 1) (pmul (pconst 2) hnP)) (pmul (pconst 2) psnd)
  have hw := padd hz (pconst 1)
  have hbody := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
    (papp (papp (pencTriple hz hw hw) (pencTriple hv1 hv2 hz)) (pencTriple hw hv3 (pconst 0)))
  refine (papp (papp hhdr hvar) hbody).of_encode_eq fun Φ ↦ ?_
  rw [encodeMNAE3_def]; dsimp only [threeSATToMNAE3]
  rw [List.flatMap_append, ← List.append_assoc]; congr 1
  · congr 1; dsimp only [threeSATVarClauses]; rw [List.flatMap_map]
    refine flatMap_finRange_eq_range Φ.numVars _ _ fun i ↦ ?_
    simp [threeSATLitVar, List.append_assoc]
  · dsimp only [threeSATBodyClauses]; rw [List.flatMap_assoc]
    refine flatMap_finRange_eq_range Φ.clauses.length _ _ fun j ↦ ?_
    have hj := j.2; have hnorm : ∀ x : ℕ, 1 + (2 * x + 1) = 2 + 2 * x := fun x ↦ by omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      Function.comp_apply, threeSATLitVar, threeSATClauseZ, threeSATClauseW, threeSATZeroAnchor,
      clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj]
    cases (Φ.clauses[j.1]'hj).1.2 <;> cases (Φ.clauses[j.1]'hj).2.1.2 <;>
      cases (Φ.clauses[j.1]'hj).2.2.2 <;> simp [Nat.add_assoc, hnorm]

/-- Polynomial-time many-one reduction from `Computability.threeSATLanguage` to
`Computability.mnae3SATLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_mnae3 :
    PolyTimeManyOneReducible encodeThreeSAT encodeMNAE3 threeSATLanguage mnae3SATLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToMNAE3, computableInPolyTime_threeSATToMNAE3,
    fun Φ ↦ (threeSATToMNAE3_mem_iff Φ).symm⟩

/-- `Computability.mnae3SATLanguage` is $\mathrm{NP}$-hard under `encodeMNAE3`. -/
theorem isNPHard_mnae3SATLanguage : IsNPHard encodeMNAE3 mnae3SATLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_mnae3

end ThreeSATToMNAE3

/-! ### Section 3: Reduction $\mathrm{MNAE\text{-}3\text{-}SAT}^{\delta \ge 2} \le_m^p
$\overline{\chi}_{\geqslant}(G) \ge 2$ -/

section MNAE3ToMajority2

/-- Directed indicator for the sparse complement graph `H` on `2 * Φ.numVars + 6 * Φ.clauses.length
+ 4` vertices associated with `Φ : MNAE3SATInstance`. -/
def mnae3ComplDir (Φ : MNAE3SATInstance) (u v : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length
  let offY := 2 * n; let offZ := 2 * n + 3 * m; let offP := 2 * n + 6 * m
  (decide (u < n) && decide (v = n + u)) ||
  (decide (u < n) && decide (offY ≤ v) && decide (v < offZ) &&
    (let j := (v - offY) / 3; let r := (v - offY) % 3
     (decide (r = 0) && decide ((Φ.clauses[j]?.map fun c ↦ c.1.1).getD 0 = u)) ||
     (decide (r = 1) && decide ((Φ.clauses[j]?.map fun c ↦ c.2.1.1).getD 0 = u)) ||
     (decide (r = 2) && decide ((Φ.clauses[j]?.map fun c ↦ c.2.2.1).getD 0 = u)))) ||
  (decide (offY ≤ u) && decide (u < offZ) && decide (v = u + 3 * m)) ||
  (decide (offZ ≤ u) && decide (u < offP) && decide (offZ ≤ v) && decide (v < offP) &&
    decide ((u - offZ) / 3 = (v - offZ) / 3) && decide (u ≠ v)) ||
  (decide (offP ≤ u) && decide (u < offP + 4) && decide ((u - offP) % 2 = 0) &&
    decide (v = u + 1))

/-- The sparse graph `H` whose complement `Hᶜ` encodes feasibility of `Φ`. -/
def mnae3ComplGraph (Φ : MNAE3SATInstance) :
    SimpleGraph (Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) where
  Adj u v := u ≠ v ∧ (mnae3ComplDir Φ u.1 v.1 = true ∨ mnae3ComplDir Φ v.1 u.1 = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelMnae3ComplGraph (Φ : MNAE3SATInstance) :
    DecidableRel (mnae3ComplGraph Φ).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (mnae3ComplDir Φ u.1 v.1 = true ∨
    mnae3ComplDir Φ v.1 u.1 = true)))

/-- Core finite graph `(mnae3ComplGraph Φ)ᶜ` for the `k = 2` reduction. -/
def mnae3ToMajority2Core (Φ : MNAE3SATInstance) : SimpleGraph.FinGraph :=
  ⟨2 * Φ.numVars + 6 * Φ.clauses.length + 4, (mnae3ComplGraph Φ)ᶜ⟩

/-- Polynomial-time reduction from `Computability.mnae3SATMinDegTwoLanguage` to
`majorityCColorableFinGraphLanguage 2`. -/
def mnae3MinDegTwoToMajority2 (Φ : MNAE3SATInstance) : SimpleGraph.FinGraph :=
  if Φ.IsSimpleMinDegTwo then mnae3ToMajority2Core Φ else ⟨2, ⊤⟩

/-- Definitional expansion of `mnae3ToMajority2Core`. -/
theorem mnae3ToMajority2Core_def (Φ : MNAE3SATInstance) :
    mnae3ToMajority2Core Φ =
      ⟨2 * Φ.numVars + 6 * Φ.clauses.length + 4, (mnae3ComplGraph Φ)ᶜ⟩ := rfl

/-- Definitional expansion of `mnae3MinDegTwoToMajority2`. -/
theorem mnae3MinDegTwoToMajority2_def (Φ : MNAE3SATInstance) :
    mnae3MinDegTwoToMajority2 Φ =
      if Φ.IsSimpleMinDegTwo then mnae3ToMajority2Core Φ else ⟨2, ⊤⟩ := rfl

private def clauseVarAt {n : ℕ} (c : MNAE3Clause n) (r : Fin 3) : Fin n :=
  match r.1 with | 0 => c.1 | 1 => c.2.1 | _ => c.2.2

private def vVar (Φ : MNAE3SATInstance) (i : Fin Φ.numVars) :
    Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) := ⟨i.1, by omega⟩
private def vBar (Φ : MNAE3SATInstance) (i : Fin Φ.numVars) :
    Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) := ⟨Φ.numVars + i.1, by omega⟩
private def vY (Φ : MNAE3SATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) := ⟨2 * Φ.numVars + 3 * j.1 + r.1, by omega⟩
private def vZ (Φ : MNAE3SATInstance) (j : Fin Φ.clauses.length) (r : Fin 3) :
    Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) :=
  ⟨2 * Φ.numVars + 3 * Φ.clauses.length + 3 * j.1 + r.1, by omega⟩
private def vP0 (Φ : MNAE3SATInstance) (b : Fin 2) :
    Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) :=
  ⟨2 * Φ.numVars + 6 * Φ.clauses.length + 2 * b.1, by omega⟩
private def vP1 (Φ : MNAE3SATInstance) (b : Fin 2) :
    Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) :=
  ⟨2 * Φ.numVars + 6 * Φ.clauses.length + 2 * b.1 + 1, by omega⟩

private lemma clauseVarAt_inj {n : ℕ} {c : MNAE3Clause n} (hd : c.IsDistinct)
    {r₁ r₂ : Fin 3} (heq : clauseVarAt c r₁ = clauseVarAt c r₂) : r₁ = r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp only [clauseVarAt] at heq <;>
    first | rfl | exact (hd.1 heq).elim | exact (hd.2.1 heq).elim | exact (hd.2.2 heq).elim |
      exact (hd.1 heq.symm).elim | exact (hd.2.1 heq.symm).elim | exact (hd.2.2 heq.symm).elim

private lemma mnae3Vertex_cases (Φ : MNAE3SATInstance)
    (u : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    (∃ i, u = vVar Φ i) ∨ (∃ i, u = vBar Φ i) ∨
    (∃ j r, u = vY Φ j r) ∨ (∃ j r, u = vZ Φ j r) ∨
    (∃ b, u = vP0 Φ b) ∨ (∃ b, u = vP1 Φ b) := by
  let n := Φ.numVars; let m := Φ.clauses.length
  by_cases h1 : u.1 < n
  · exact Or.inl ⟨⟨u.1, h1⟩, Fin.ext rfl⟩
  by_cases h2 : u.1 < 2 * n
  · exact Or.inr (Or.inl ⟨⟨u.1 - n, by omega⟩, Fin.ext (by dsimp [vBar]; omega)⟩)
  by_cases h3 : u.1 < 2 * n + 3 * m
  · exact Or.inr (Or.inr (Or.inl ⟨⟨(u.1 - 2 * n) / 3, by omega⟩,
      ⟨(u.1 - 2 * n) % 3, Nat.mod_lt _ (by omega)⟩, Fin.ext (by dsimp [vY]; omega)⟩))
  by_cases h4 : u.1 < 2 * n + 6 * m
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(u.1 - (2 * n + 3 * m)) / 3, by omega⟩,
      ⟨(u.1 - (2 * n + 3 * m)) % 3, Nat.mod_lt _ (by omega)⟩, Fin.ext (by dsimp [vZ]; omega)⟩)))
  by_cases hm : (u.1 - (2 * n + 6 * m)) % 2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(u.1 - (2 * n + 6 * m)) / 2, by omega⟩,
      Fin.ext (by dsimp [vP0]; omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(u.1 - (2 * n + 6 * m)) / 2, by omega⟩,
      Fin.ext (by dsimp [vP1]; omega)⟩))))

private lemma clause_lookup_iff (Φ : MNAE3SATInstance) (j : Fin Φ.clauses.length)
    (r : Fin 3) (u : ℕ) :
    (r.1 = 0 ∧ (Φ.clauses[j.1]?.map fun c ↦ c.1.1).getD 0 = u) ∨
    (r.1 = 1 ∧ (Φ.clauses[j.1]?.map fun c ↦ c.2.1.1).getD 0 = u) ∨
    (r.1 = 2 ∧ (Φ.clauses[j.1]?.map fun c ↦ c.2.2.1).getD 0 = u) ↔
      (clauseVarAt (Φ.clauses[j.1]'j.2) r).1 = u := by
  rw [List.getElem?_eq_getElem j.2]; fin_cases r <;> simp [clauseVarAt]

private lemma clauseVarAt_congr {n : ℕ} {L : List (MNAE3Clause n)}
    {k₁ k₂ : ℕ} (hk₁ : k₁ < L.length) (hk₂ : k₂ < L.length) (hk : k₁ = k₂)
    {r₁ r₂ : Fin 3} (hr : r₁ = r₂) :
    clauseVarAt (L[k₁]'hk₁) r₁ = clauseVarAt (L[k₂]'hk₂) r₂ := by
  subst hk hr; rfl

private lemma compl_majority_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (φ : V → Fin 2) (u : V) :
    #{v ∈ Hᶜ.neighborFinset u | φ v ≠ φ u} ≤ #{v ∈ Hᶜ.neighborFinset u | φ v = φ u} ↔
      #{v ∈ H.neighborFinset u | φ v = φ u} + 1 + #{v : V | φ v ≠ φ u} ≤
        #{v ∈ H.neighborFinset u | φ v ≠ φ u} + #{v : V | φ v = φ u} := by
  have hdisj : ∀ P : V → Prop, ∀ [DecidablePred P],
      Disjoint {v ∈ Hᶜ.neighborFinset u | P v} {v ∈ H.neighborFinset u | P v} := fun P _ ↦
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_filter.mp h1).1).2
        ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_filter.mp h2).1)
  have hpart_opp : #{v ∈ Hᶜ.neighborFinset u | φ v ≠ φ u} +
      #{v ∈ H.neighborFinset u | φ v ≠ φ u} = #{v : V | φ v ≠ φ u} := by
    rw [← Finset.card_union_of_disjoint (hdisj _)]; congr 1
    refine Finset.ext fun v ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    by_cases huv : u = v <;> by_cases hadj : H.Adj u v <;> by_cases heq : φ v = φ u <;>
      simp [huv, hadj, heq]
  have hu_not : u ∉ ({v ∈ Hᶜ.neighborFinset u | φ v = φ u} ∪
      {v ∈ H.neighborFinset u | φ v = φ u}) := by simp [SimpleGraph.mem_neighborFinset]
  have hpart_same : #{v ∈ Hᶜ.neighborFinset u | φ v = φ u} +
      #{v ∈ H.neighborFinset u | φ v = φ u} + 1 = #{v : V | φ v = φ u} := by
    rw [← Finset.card_union_of_disjoint (hdisj _), ← Finset.card_insert_of_notMem hu_not]; congr 1
    refine Finset.ext fun v ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    by_cases huv : u = v <;> by_cases hadj : H.Adj u v <;> by_cases heq : φ v = φ u <;>
      simp [huv, hadj, heq, eq_comm]
  omega

private lemma mnae3ComplDir_iff (Φ : MNAE3SATInstance) (u v : ℕ) :
    mnae3ComplDir Φ u v = true ↔
      (u < Φ.numVars ∧ v = Φ.numVars + u) ∨
      (u < Φ.numVars ∧ 2 * Φ.numVars ≤ v ∧ v < 2 * Φ.numVars + 3 * Φ.clauses.length ∧
        (((v - 2 * Φ.numVars) % 3 = 0 ∧
            (Φ.clauses[(v - 2 * Φ.numVars) / 3]?.map fun c ↦ c.1.1).getD 0 = u) ∨
         ((v - 2 * Φ.numVars) % 3 = 1 ∧
            (Φ.clauses[(v - 2 * Φ.numVars) / 3]?.map fun c ↦ c.2.1.1).getD 0 = u) ∨
         ((v - 2 * Φ.numVars) % 3 = 2 ∧
            (Φ.clauses[(v - 2 * Φ.numVars) / 3]?.map fun c ↦ c.2.2.1).getD 0 = u))) ∨
      (2 * Φ.numVars ≤ u ∧ u < 2 * Φ.numVars + 3 * Φ.clauses.length ∧
        v = u + 3 * Φ.clauses.length) ∨
      (2 * Φ.numVars + 3 * Φ.clauses.length ≤ u ∧ u < 2 * Φ.numVars + 6 * Φ.clauses.length ∧
        2 * Φ.numVars + 3 * Φ.clauses.length ≤ v ∧ v < 2 * Φ.numVars + 6 * Φ.clauses.length ∧
        (u - (2 * Φ.numVars + 3 * Φ.clauses.length)) / 3 =
          (v - (2 * Φ.numVars + 3 * Φ.clauses.length)) / 3 ∧ u ≠ v) ∨
      (2 * Φ.numVars + 6 * Φ.clauses.length ≤ u ∧ u < 2 * Φ.numVars + 6 * Φ.clauses.length + 4 ∧
        (u - (2 * Φ.numVars + 6 * Φ.clauses.length)) % 2 = 0 ∧ v = u + 1) := by
  dsimp only [mnae3ComplDir]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

private lemma mem_neighborFinset_vP0 (Φ : MNAE3SATInstance) (b : Fin 2)
    (w : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    w ∈ (mnae3ComplGraph Φ).neighborFinset (vP0 Φ b) ↔ w = vP1 Φ b := by
  rw [SimpleGraph.mem_neighborFinset]; dsimp only [mnae3ComplGraph]
  simp only [mnae3ComplDir_iff]; have hb := b.2; have hw := w.2
  constructor
  · rintro ⟨_, h | h⟩ <;> dsimp only [vP0] at h <;>
      rcases h with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      first | omega | exact Fin.ext (by dsimp only [vP1]; omega)
  · rintro rfl; dsimp only [vP0, vP1]
    exact ⟨Fin.ne_of_val_ne (by dsimp only; omega),
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))))⟩

private lemma mem_neighborFinset_vP1 (Φ : MNAE3SATInstance) (b : Fin 2)
    (w : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    w ∈ (mnae3ComplGraph Φ).neighborFinset (vP1 Φ b) ↔ w = vP0 Φ b := by
  rw [SimpleGraph.mem_neighborFinset]; dsimp only [mnae3ComplGraph]
  simp only [mnae3ComplDir_iff]; have hb := b.2; have hw := w.2
  constructor
  · rintro ⟨_, h | h⟩ <;> dsimp only [vP1] at h <;>
      rcases h with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      first | omega | exact Fin.ext (by dsimp only [vP0]; omega)
  · rintro rfl; dsimp only [vP0, vP1]
    exact ⟨Fin.ne_of_val_ne (by dsimp only; omega),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))))⟩

private lemma mem_neighborFinset_vBar (Φ : MNAE3SATInstance) (i : Fin Φ.numVars)
    (w : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    w ∈ (mnae3ComplGraph Φ).neighborFinset (vBar Φ i) ↔ w = vVar Φ i := by
  rw [SimpleGraph.mem_neighborFinset]; dsimp only [mnae3ComplGraph]
  simp only [mnae3ComplDir_iff, vBar, vVar]; have hi := i.2; have hw := w.2
  constructor
  · rintro ⟨_, h | h⟩ <;>
      rcases h with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      first | omega | exact Fin.ext (by dsimp only; omega)
  · rintro rfl; exact ⟨Fin.ne_of_val_ne (by dsimp only; omega), Or.inr (Or.inl ⟨hi, rfl⟩)⟩

private lemma mem_neighborFinset_vY (Φ : MNAE3SATInstance) (j : Fin Φ.clauses.length) (r : Fin 3)
    (w : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    w ∈ (mnae3ComplGraph Φ).neighborFinset (vY Φ j r) ↔
      w = vVar Φ (clauseVarAt (Φ.clauses[j.1]'j.2) r) ∨ w = vZ Φ j r := by
  rw [SimpleGraph.mem_neighborFinset]; dsimp only [mnae3ComplGraph]
  simp only [mnae3ComplDir_iff]; have hj := j.2; have hr := r.2; have hw := w.2
  have h1 : (2 * Φ.numVars + 3 * j.1 + r.1 - 2 * Φ.numVars) / 3 = j.1 := by omega
  have h2 : (2 * Φ.numVars + 3 * j.1 + r.1 - 2 * Φ.numVars) % 3 = r.1 := by omega
  constructor
  · rintro ⟨_, h | h⟩ <;> dsimp only [vY] at h
    · rcases h with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
        first | omega | exact Or.inr (Fin.ext (by dsimp [vZ]; omega))
    · rcases h with ⟨_, _⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
        try (exfalso; omega)
      rw [h1, h2] at hc; exact Or.inl (Fin.ext ((clause_lookup_iff Φ j r w.1).mp hc).symm)
  · rintro (hw' | hw')
    · rw [hw']; dsimp only [vY, vVar]
      refine ⟨Fin.ne_of_val_ne (by dsimp only; omega), Or.inr (Or.inr (Or.inl
        ⟨(clauseVarAt (Φ.clauses[j.1]'j.2) r).2, by omega, by omega, ?_⟩))⟩
      rw [h1, h2]; exact (clause_lookup_iff Φ j r _).mpr rfl
    · rw [hw']; dsimp only [vY, vZ]
      exact ⟨Fin.ne_of_val_ne (by dsimp only; omega),
        Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩

private lemma mem_neighborFinset_vZ (Φ : MNAE3SATInstance) (j : Fin Φ.clauses.length) (r : Fin 3)
    (w : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    w ∈ (mnae3ComplGraph Φ).neighborFinset (vZ Φ j r) ↔
      w = vY Φ j r ∨ ∃ r' : Fin 3, r' ≠ r ∧ w = vZ Φ j r' := by
  rw [SimpleGraph.mem_neighborFinset]; dsimp only [mnae3ComplGraph]
  simp only [mnae3ComplDir_iff]; have hj := j.2; have hr := r.2; have hw := w.2
  let offZ := 2 * Φ.numVars + 3 * Φ.clauses.length
  constructor
  · rintro ⟨hne, h | h⟩ <;> dsimp only [vZ] at h
    · rcases h with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
        try (exfalso; omega)
      let r' : Fin 3 := ⟨(w.1 - offZ) % 3, Nat.mod_lt _ (by omega)⟩
      exact Or.inr ⟨r', fun heq ↦ hne (Fin.ext
        (by have := congrArg Fin.val heq; dsimp [vZ, r', offZ] at *; omega)),
        Fin.ext (by dsimp [vZ, r', offZ]; omega)⟩
    · rcases h with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
        try (exfalso; omega)
      · exact Or.inl (Fin.ext (by dsimp [vY]; omega))
      · let r' : Fin 3 := ⟨(w.1 - offZ) % 3, Nat.mod_lt _ (by omega)⟩
        exact Or.inr ⟨r', fun heq ↦ hne (Fin.ext
          (by have := congrArg Fin.val heq; dsimp [vZ, r', offZ] at *; omega)),
          Fin.ext (by dsimp [vZ, r', offZ]; omega)⟩
  · rintro (hw' | ⟨r', hr', hw'⟩)
    · rw [hw']; dsimp only [vY, vZ]
      exact ⟨Fin.ne_of_val_ne (by dsimp only; omega),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩
    · rw [hw']; dsimp only [vZ]; have hne : r'.1 ≠ r.1 := fun h ↦ hr' (Fin.ext h)
      exact ⟨Fin.ne_of_val_ne (by dsimp only; omega), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))))⟩

private lemma mem_neighborFinset_vVar (Φ : MNAE3SATInstance) (i : Fin Φ.numVars)
    (w : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    w ∈ (mnae3ComplGraph Φ).neighborFinset (vVar Φ i) ↔
      w = vBar Φ i ∨ ∃ j : Fin Φ.clauses.length, ∃ r : Fin 3,
        clauseVarAt (Φ.clauses[j.1]'j.2) r = i ∧ w = vY Φ j r := by
  rw [SimpleGraph.mem_neighborFinset]; dsimp only [mnae3ComplGraph]
  simp only [mnae3ComplDir_iff]; have hi := i.2; have hw := w.2
  constructor
  · rintro ⟨_, h | h⟩ <;> dsimp only [vVar] at h
    · rcases h with ⟨_, _⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
        try (exfalso; omega)
      · exact Or.inl (Fin.ext (by dsimp [vBar]; omega))
      · let j : Fin Φ.clauses.length := ⟨(w.1 - 2 * Φ.numVars) / 3, by omega⟩
        let r : Fin 3 := ⟨(w.1 - 2 * Φ.numVars) % 3, Nat.mod_lt _ (by omega)⟩
        exact Or.inr ⟨j, r, Fin.ext ((clause_lookup_iff Φ j r i.1).mp hc),
          Fin.ext (by dsimp [vY, j, r]; omega)⟩
    · rcases h with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  · rintro (hw' | ⟨j, r, hc, hw'⟩)
    · rw [hw']; dsimp only [vVar, vBar]
      exact ⟨Fin.ne_of_val_ne (by dsimp only; omega), Or.inl (Or.inl ⟨hi, rfl⟩)⟩
    · rw [hw']; dsimp only [vVar, vY]; have hj := j.2; have hr := r.2
      refine ⟨Fin.ne_of_val_ne (by dsimp only; omega),
        Or.inl (Or.inr (Or.inl ⟨hi, by omega, by omega, ?_⟩))⟩
      have h1 : (2 * Φ.numVars + 3 * j.1 + r.1 - 2 * Φ.numVars) / 3 = j.1 := by omega
      have h2 : (2 * Φ.numVars + 3 * j.1 + r.1 - 2 * Φ.numVars) % 3 = r.1 := by omega
      rw [h1, h2]; exact (clause_lookup_iff Φ j r i.1).mpr (congrArg Fin.val hc)

private lemma degree_vVar_le {Φ : MNAE3SATInstance} (hΦ : Φ.IsSimpleMinDegTwo)
    (i : Fin Φ.numVars) :
    (mnae3ComplGraph Φ).degree (vVar Φ i) ≤ Φ.clauses.length + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) → Option (Fin Φ.clauses.length) := fun w ↦
    if h : 2 * Φ.numVars ≤ w.1 ∧ w.1 < 2 * Φ.numVars + 3 * Φ.clauses.length then
      some ⟨(w.1 - 2 * Φ.numVars) / 3, by omega⟩
    else none
  have hf_bar : f (vBar Φ i) = none := dite_eq_right (fun h ↦ by dsimp [vBar] at h; omega)
  have hf_y : ∀ j r, f (vY Φ j r) = some j := fun j r ↦ by
    have hj := j.2; have hr := r.2
    have h : 2 * Φ.numVars ≤ (vY Φ j r).1 ∧
        (vY Φ j r).1 < 2 * Φ.numVars + 3 * Φ.clauses.length := by dsimp [vY]; omega
    simp only [f, h]; exact congrArg some (Fin.ext (by dsimp [vY]; omega))
  have hinj : Set.InjOn f ((mnae3ComplGraph Φ).neighborFinset (vVar Φ i) : Set _) := by
    intro w₁ hw₁ w₂ hw₂ heq; rw [Finset.mem_coe, mem_neighborFinset_vVar] at hw₁ hw₂
    rcases hw₁ with rfl | ⟨j₁, r₁, hc₁, rfl⟩ <;> rcases hw₂ with rfl | ⟨j₂, r₂, hc₂, rfl⟩
    · rfl
    · rw [hf_bar, hf_y] at heq; cases heq
    · rw [hf_y, hf_bar] at heq; cases heq
    · rw [hf_y, hf_y] at heq; obtain rfl : j₁ = j₂ := Option.some.inj heq
      obtain rfl := clauseVarAt_inj (hΦ.2.2.1 _ (List.getElem_mem j₁.2)) (hc₁.trans hc₂.symm)
      rfl
  calc #((mnae3ComplGraph Φ).neighborFinset (vVar Φ i))
      ≤ #(Finset.univ : Finset (Option (Fin Φ.clauses.length))) :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = Φ.clauses.length + 1 := by simp

private lemma degree_le_of_not_var {Φ : MNAE3SATInstance}
    (u : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    ((∃ i, u = vVar Φ i) ∨ (∃ j r, u = vZ Φ j r)) ∨ (mnae3ComplGraph Φ).degree u ≤ 2 := by
  rcases mnae3Vertex_cases Φ u with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, r, rfl⟩ | ⟨j, r, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl (Or.inl ⟨i, rfl⟩)
  · right; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hns : (mnae3ComplGraph Φ).neighborFinset (vBar Φ i) = {vVar Φ i} := by
      ext w; rw [mem_neighborFinset_vBar]; simp
    rw [hns, Finset.card_singleton]; omega
  · right; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hns : (mnae3ComplGraph Φ).neighborFinset (vY Φ j r) ⊆
        {vVar Φ (clauseVarAt (Φ.clauses[j.1]'j.2) r), vZ Φ j r} := fun w hw ↦ by
      rw [mem_neighborFinset_vY] at hw; simpa using hw
    exact (Finset.card_le_card hns).trans Finset.card_le_two
  · exact Or.inl (Or.inr ⟨j, r, rfl⟩)
  · right; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hns : (mnae3ComplGraph Φ).neighborFinset (vP0 Φ b) = {vP1 Φ b} := by
      ext w; rw [mem_neighborFinset_vP0]; simp
    rw [hns, Finset.card_singleton]; omega
  · right; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hns : (mnae3ComplGraph Φ).neighborFinset (vP1 Φ b) = {vP0 Φ b} := by
      ext w; rw [mem_neighborFinset_vP1]; simp
    rw [hns, Finset.card_singleton]; omega

private lemma degree_vZ_le_three {Φ : MNAE3SATInstance} (j : Fin Φ.clauses.length) (r : Fin 3) :
    ((mnae3ComplGraph Φ).neighborFinset (vZ Φ j r)).card ≤ 3 := by
  have hsub : (mnae3ComplGraph Φ).neighborFinset (vZ Φ j r) ⊆
      {vY Φ j r, vZ Φ j ⟨(r.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩,
       vZ Φ j ⟨(r.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩} := by
    intro w hw; rw [mem_neighborFinset_vZ] at hw
    rcases hw with rfl | ⟨r', hr', rfl⟩
    · simp
    · fin_cases r <;> fin_cases r' <;> first | exact (hr' rfl).elim | simp
  exact (Finset.card_le_card hsub).trans
    (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ Finset.card_le_two))

private lemma degree_le_three_of_not_var {Φ : MNAE3SATInstance}
    (u : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4)) :
    (∃ i, u = vVar Φ i) ∨ (mnae3ComplGraph Φ).degree u ≤ 3 := by
  rcases degree_le_of_not_var u with (⟨i, hi⟩ | ⟨j, r, rfl⟩) | hle
  · exact Or.inl ⟨i, hi⟩
  · right; rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact degree_vZ_le_three j r
  · exact Or.inr (by omega)

private lemma card_ne_fin_two {α : Type*} [Fintype α] (φ : α → Fin 2) (c : Fin 2) :
    #{v : α | φ v ≠ c} = #{v : α | φ v = if c = 0 then (1 : Fin 2) else 0} := by
  congr 1; ext v; rcases (by omega : φ v = 0 ∨ φ v = 1) with h | h <;> fin_cases c <;> simp [h]

private lemma card_filter_add_card_filter_ne {α : Type*} (s : Finset α) (φ : α → Fin 2)
    (c : Fin 2) : #{x ∈ s | φ x = c} + #{x ∈ s | φ x ≠ c} = s.card := by
  convert Finset.card_filter_add_card_filter_not (s := s) (fun x ↦ φ x = c) using 2

private lemma compl_majority_of_bal {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (φ : V → Fin 2)
    (hbal : ∀ u, #{v : V | φ v ≠ φ u} = #{v : V | φ v = φ u})
    (h : ∀ u, #{v ∈ H.neighborFinset u | φ v = φ u} + 1 ≤
      #{v ∈ H.neighborFinset u | φ v ≠ φ u}) :
    ∀ u, #{v ∈ Hᶜ.neighborFinset u | φ v ≠ φ u} ≤ #{v ∈ Hᶜ.neighborFinset u | φ v = φ u} :=
  fun u ↦ (compl_majority_iff H φ u).mpr (by have := hbal u; have := h u; omega)

private lemma core_balanced_of_maj {Φ : MNAE3SATInstance} (hΦ : Φ.IsSimpleMinDegTwo)
    {φ : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) → Fin 2}
    (hsurj : Function.Surjective φ) (hmaj : IsMajorityCColoring (mnae3ComplGraph Φ)ᶜ φ) :
    ∀ u, #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v = φ u} + 1 ≤
      #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v ≠ φ u} := by
  let H := mnae3ComplGraph Φ; let n := Φ.numVars; let m := Φ.clauses.length
  let N := 2 * n + 6 * m + 4
  rw [isMajorityCColoring_iff_compl_le] at hmaj
  have hcompl : ∀ u : Fin N, #{v ∈ H.neighborFinset u | φ v = φ u} + 1 + #{v : Fin N | φ v ≠ φ u} ≤
      #{v ∈ H.neighborFinset u | φ v ≠ φ u} + #{v : Fin N | φ v = φ u} :=
    fun u ↦ (compl_majority_iff H φ u).mp (hmaj u)
  have hdeg_ge : ∀ (c : Fin 2) (u : Fin N), φ u = c →
      1 + #{v : Fin N | φ v ≠ c} ≤ H.degree u + #{v : Fin N | φ v = c} := fun c u huc ↦ by
    have hc := hcompl u; rw [huc] at hc
    have hle : #{v ∈ H.neighborFinset u | φ v ≠ c} ≤ H.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
    omega
  have hopp_eq : ∀ c : Fin 2, #{v : Fin N | φ v ≠ c} = N - #{v : Fin N | φ v = c} := fun c ↦ by
    have ht : #{v : Fin N | φ v = c} + #{v : Fin N | φ v ≠ c} = N := by
      simpa using card_filter_add_card_filter_ne Finset.univ φ c
    omega
  have hbal : #{v : Fin N | φ v = 0} = #{v : Fin N | φ v = 1} := by
    have hcase : ∀ c : Fin 2, #{v : Fin N | φ v = c} + 2 ≤ #{v : Fin N | φ v ≠ c} → False := by
      intro c hlt
      by_cases h4 : #{v : Fin N | φ v = c} + 4 ≤ #{v : Fin N | φ v ≠ c}
      · have hsub : (Finset.univ.filter fun u : Fin N ↦ φ u = c) ⊆ Finset.univ.image (vVar Φ) := by
          intro u hu
          have hd5 : 5 ≤ H.degree u := by have := hdeg_ge c u (Finset.mem_filter.mp hu).2; omega
          rcases degree_le_three_of_not_var u with ⟨i, rfl⟩ | hle3
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          · dsimp only [H] at *; omega
        have hcard_le : #{v : Fin N | φ v = c} ≤ n :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [n]))
        obtain ⟨u, hu⟩ := hsurj c
        obtain ⟨i, _, rfl⟩ :=
          Finset.mem_image.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))
        have hdi := degree_vVar_le hΦ i; have hd_ge := hdeg_ge c (vVar Φ i) hu
        have hsum := hopp_eq c; dsimp only [H, n, m, N] at *; omega
      · have hsub : (Finset.univ.filter fun u : Fin N ↦ φ u = c) ⊆
            Finset.univ.image (vVar Φ) ∪
              Finset.univ.image (fun p : Fin m × Fin 3 ↦ vZ Φ p.1 p.2) := by
          intro u hu
          have hd3 : 3 ≤ H.degree u := by have := hdeg_ge c u (Finset.mem_filter.mp hu).2; omega
          rcases degree_le_of_not_var u with (⟨i, rfl⟩ | ⟨j, r, rfl⟩) | hle2
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, r), Finset.mem_univ _, rfl⟩)
          · dsimp only [H] at *; omega
        have hcard_le : #{v : Fin N | φ v = c} ≤ n + 3 * m := by
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          have h1 : (Finset.univ.image (vVar Φ)).card ≤ n :=
            Finset.card_image_le.trans (by simp [n])
          have h2 : (Finset.univ.image (fun p : Fin m × Fin 3 ↦ vZ Φ p.1 p.2)).card ≤ 3 * m :=
            Finset.card_image_le.trans (by simp [m, mul_comm])
          omega
        have hsum := hopp_eq c; dsimp only [n, m, N] at *; omega
    have hsum01 : #{v : Fin N | φ v = 0} + #{v : Fin N | φ v = 1} = 2 * n + 6 * m + 4 := by
      have h1 := card_filter_add_card_filter_ne (Finset.univ : Finset (Fin N)) φ 0
      rw [Finset.card_univ, Fintype.card_fin, card_ne_fin_two] at h1; simpa [N] using h1
    have h0opp : #{v : Fin N | φ v ≠ 0} = #{v : Fin N | φ v = 1} := by
      simpa using card_ne_fin_two φ 0
    have h1opp : #{v : Fin N | φ v ≠ 1} = #{v : Fin N | φ v = 0} := by
      simpa using card_ne_fin_two φ 1
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcase 0 (by rw [h0opp]; omega)
    · exact hcase 1 (by rw [h1opp]; omega)
  intro u; have hc := hcompl u; dsimp only [H] at hc
  have heq : #{v : Fin N | φ v ≠ φ u} = #{v : Fin N | φ v = φ u} := by
    rw [card_ne_fin_two]; rcases (by omega : φ u = 0 ∨ φ u = 1) with hu | hu <;> simp [hu, hbal]
  omega

private lemma core_feas_of_maj {Φ : MNAE3SATInstance}
    {φ : Fin (2 * Φ.numVars + 6 * Φ.clauses.length + 4) → Fin 2}
    (hunf : ∀ u, #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v = φ u} + 1 ≤
      #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v ≠ φ u}) :
    Φ.IsFeasible := by
  have hY_eq : ∀ (j : Fin Φ.clauses.length) (r : Fin 3),
      φ (vZ Φ j r) = φ (vVar Φ (clauseVarAt (Φ.clauses[j.1]'j.2) r)) := fun j r ↦ by
    have hu := hunf (vY Φ j r)
    have hsum := card_filter_add_card_filter_ne ((mnae3ComplGraph Φ).neighborFinset (vY Φ j r))
      φ (φ (vY Φ j r))
    have hns : (mnae3ComplGraph Φ).neighborFinset (vY Φ j r) ⊆
        {vVar Φ (clauseVarAt (Φ.clauses[j.1]'j.2) r), vZ Φ j r} := fun w hw ↦ by
      rw [mem_neighborFinset_vY] at hw; simpa using hw
    have hcard_le := (Finset.card_le_card hns).trans Finset.card_le_two
    have hzero :
        #{v ∈ (mnae3ComplGraph Φ).neighborFinset (vY Φ j r) | φ v = φ (vY Φ j r)} = 0 := by
      omega
    have hne1 : φ (vVar Φ (clauseVarAt (Φ.clauses[j.1]'j.2) r)) ≠ φ (vY Φ j r) := fun heq ↦ by
      have hp : 0 < #{v ∈ (mnae3ComplGraph Φ).neighborFinset (vY Φ j r) | φ v = φ (vY Φ j r)} :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset_vY Φ j r _).mpr (Or.inl rfl), heq⟩⟩
      omega
    have hne2 : φ (vZ Φ j r) ≠ φ (vY Φ j r) := fun heq ↦ by
      have hp : 0 < #{v ∈ (mnae3ComplGraph Φ).neighborFinset (vY Φ j r) | φ v = φ (vY Φ j r)} :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset_vY Φ j r _).mpr (Or.inr rfl), heq⟩⟩
      omega
    rcases (by omega : φ (vY Φ j r) = 0 ∨ φ (vY Φ j r) = 1) with _ | _ <;>
      rcases (by omega : φ (vZ Φ j r) = 0 ∨ φ (vZ Φ j r) = 1) with _ | _ <;>
      rcases (by omega : φ (vVar Φ (clauseVarAt (Φ.clauses[j.1]'j.2) r)) = 0 ∨
        φ (vVar Φ (clauseVarAt (Φ.clauses[j.1]'j.2) r)) = 1) with _ | _ <;> simp_all
  refine ⟨fun i ↦ decide (φ (vVar Φ i) = 0), fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; let jf : Fin Φ.clauses.length := ⟨j, hj⟩
  have hu := hunf (vZ Φ jf 0); have hcard3 := degree_vZ_le_three jf 0
  have hsum := card_filter_add_card_filter_ne ((mnae3ComplGraph Φ).neighborFinset (vZ Φ jf 0))
    φ (φ (vZ Φ jf 0))
  have hsame_le :
      #{v ∈ (mnae3ComplGraph Φ).neighborFinset (vZ Φ jf 0) | φ v = φ (vZ Φ jf 0)} ≤ 1 := by omega
  have hnot_both : ¬ (φ (vZ Φ jf 1) = φ (vZ Φ jf 0) ∧ φ (vZ Φ jf 2) = φ (vZ Φ jf 0)) := by
    rintro ⟨h10, h20⟩
    have hpair : ({vZ Φ jf 1, vZ Φ jf 2} : Finset _) ⊆
        {v ∈ (mnae3ComplGraph Φ).neighborFinset (vZ Φ jf 0) | φ v = φ (vZ Φ jf 0)} := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨(mem_neighborFinset_vZ Φ jf 0 _).mpr (Or.inr ⟨1, by decide, rfl⟩), h10⟩
      · exact Finset.mem_filter.mpr
          ⟨(mem_neighborFinset_vZ Φ jf 0 _).mpr (Or.inr ⟨2, by decide, rfl⟩), h20⟩
    have hne12 : vZ Φ jf 1 ≠ vZ Φ jf 2 := Fin.ne_of_val_ne (by dsimp [vZ]; omega)
    have hc2 := (Finset.card_le_card hpair).trans hsame_le
    rw [Finset.card_pair hne12] at hc2; omega
  have heq0 := hY_eq jf 0; have heq1 := hY_eq jf 1; have heq2 := hY_eq jf 2
  dsimp only [jf, clauseVarAt] at heq0 heq1 heq2 hnot_both
  rw [MNAE3Clause.satisfies_iff]; rintro ⟨h01, h12⟩; apply hnot_both
  rcases (by omega : φ (vVar Φ (Φ.clauses[j]'hj).1) = 0 ∨
      φ (vVar Φ (Φ.clauses[j]'hj).1) = 1) with _ | _ <;>
    rcases (by omega : φ (vVar Φ (Φ.clauses[j]'hj).2.1) = 0 ∨
      φ (vVar Φ (Φ.clauses[j]'hj).2.1) = 1) with _ | _ <;>
    rcases (by omega : φ (vVar Φ (Φ.clauses[j]'hj).2.2) = 0 ∨
      φ (vVar Φ (Φ.clauses[j]'hj).2.2) = 1) with _ | _ <;> simp_all

private lemma core_maj_of_feas {Φ : MNAE3SATInstance} (hfeas : Φ.IsFeasible) :
    2 ≤ majorityCChromaticNum (mnae3ComplGraph Φ)ᶜ := by
  obtain ⟨τ, hτ⟩ := hfeas
  let n := Φ.numVars; let m := Φ.clauses.length; let N := 2 * n + 6 * m + 4
  let b2f : Bool → Fin 2 := fun b ↦ if b then 0 else 1
  let φ : Fin N → Fin 2 := fun u ↦
    if h1 : u.1 < n then b2f (τ ⟨u.1, h1⟩)
    else if h2 : u.1 < 2 * n then b2f (!(τ ⟨u.1 - n, by omega⟩))
    else if h3 : u.1 < 2 * n + 3 * m then
      b2f (!(τ (clauseVarAt (Φ.clauses[(u.1 - 2 * n) / 3]'(by omega))
        ⟨(u.1 - 2 * n) % 3, Nat.mod_lt _ (by omega)⟩)))
    else if h4 : u.1 < 2 * n + 6 * m then
      b2f (τ (clauseVarAt (Φ.clauses[(u.1 - (2 * n + 3 * m)) / 3]'(by omega))
        ⟨(u.1 - (2 * n + 3 * m)) % 3, Nat.mod_lt _ (by omega)⟩))
    else if (u.1 - (2 * n + 6 * m)) % 2 = 0 then 0 else 1
  have hφ_vVar : ∀ i : Fin n, φ (vVar Φ i) = b2f (τ i) := fun i ↦ by
    dsimp only [φ, vVar]; split_ifs <;> try (exfalso; omega)
    exact congrArg (fun x ↦ b2f (τ x)) (Fin.ext rfl)
  have hφ_vBar : ∀ i : Fin n, φ (vBar Φ i) = b2f (!(τ i)) := fun i ↦ by
    have hi := i.2; dsimp only [φ, vBar, n, m] at *; split_ifs <;> try (exfalso; omega)
    have hsub : Φ.numVars + i.1 - Φ.numVars = i.1 := by omega
    exact congrArg (fun x ↦ b2f (!(τ x))) (Fin.ext hsub)
  have hφ_vY : ∀ (j : Fin m) (r : Fin 3),
      φ (vY Φ j r) = b2f (!(τ (clauseVarAt (Φ.clauses[j.1]'j.2) r))) := fun j r ↦ by
    have hj := j.2; have hr := r.2; dsimp only [φ, vY, n, m] at *
    split_ifs <;> try (exfalso; omega)
    have h1 : (2 * Φ.numVars + 3 * j.1 + r.1 - 2 * Φ.numVars) / 3 = j.1 := by omega
    have h2 : (2 * Φ.numVars + 3 * j.1 + r.1 - 2 * Φ.numVars) % 3 = r.1 := by omega
    exact congrArg (fun x ↦ b2f (!(τ x))) (clauseVarAt_congr _ j.2 h1 (Fin.ext h2))
  have hφ_vZ : ∀ (j : Fin m) (r : Fin 3),
      φ (vZ Φ j r) = b2f (τ (clauseVarAt (Φ.clauses[j.1]'j.2) r)) := fun j r ↦ by
    have hj := j.2; have hr := r.2; dsimp only [φ, vZ, n, m] at *
    split_ifs <;> try (exfalso; omega)
    have h1 : (2 * Φ.numVars + 3 * Φ.clauses.length + 3 * j.1 + r.1 -
      (2 * Φ.numVars + 3 * Φ.clauses.length)) / 3 = j.1 := by omega
    have h2 : (2 * Φ.numVars + 3 * Φ.clauses.length + 3 * j.1 + r.1 -
      (2 * Φ.numVars + 3 * Φ.clauses.length)) % 3 = r.1 := by omega
    exact congrArg (fun x ↦ b2f (τ x)) (clauseVarAt_congr _ j.2 h1 (Fin.ext h2))
  have hφ_vP0 : ∀ b : Fin 2, φ (vP0 Φ b) = 0 := fun b ↦ by
    fin_cases b <;> dsimp only [φ, vP0, n, m] <;> split_ifs <;> first | rfl | (exfalso; omega)
  have hφ_vP1 : ∀ b : Fin 2, φ (vP1 Φ b) = 1 := fun b ↦ by
    fin_cases b <;> dsimp only [φ, vP1, n, m] <;> split_ifs <;> first | rfl | (exfalso; omega)
  let swap : Fin N → Fin N := fun u ↦
    if h1 : u.1 < n then vBar Φ ⟨u.1, h1⟩
    else if h2 : u.1 < 2 * n then vVar Φ ⟨u.1 - n, by omega⟩
    else if h3 : u.1 < 2 * n + 3 * m then
      vZ Φ ⟨(u.1 - 2 * n) / 3, by omega⟩ ⟨(u.1 - 2 * n) % 3, Nat.mod_lt _ (by omega)⟩
    else if h4 : u.1 < 2 * n + 6 * m then
      vY Φ ⟨(u.1 - (2 * n + 3 * m)) / 3, by omega⟩
        ⟨(u.1 - (2 * n + 3 * m)) % 3, Nat.mod_lt _ (by omega)⟩
    else if (u.1 - (2 * n + 6 * m)) % 2 = 0 then vP1 Φ ⟨(u.1 - (2 * n + 6 * m)) / 2, by omega⟩
    else vP0 Φ ⟨(u.1 - (2 * n + 6 * m)) / 2, by omega⟩
  have hsw_vVar : ∀ i, swap (vVar Φ i) = vBar Φ i := fun i ↦ by
    have hi := i.2; dsimp only [swap, vVar, n, m] at *; split_ifs; exact Fin.ext rfl
  have hsw_vBar : ∀ i, swap (vBar Φ i) = vVar Φ i := fun i ↦ by
    have hi := i.2; dsimp only [swap, vBar, n, m]
    split_ifs <;> first | (exfalso; omega) | exact Fin.ext (by dsimp [vVar]; omega)
  have hsw_vY : ∀ j r, swap (vY Φ j r) = vZ Φ j r := fun j r ↦ by
    have hj := j.2; have hr := r.2; dsimp only [swap, vY, n, m]
    split_ifs <;> first | (exfalso; omega) | exact Fin.ext (by dsimp [vZ]; omega)
  have hsw_vZ : ∀ j r, swap (vZ Φ j r) = vY Φ j r := fun j r ↦ by
    have hj := j.2; have hr := r.2; dsimp only [swap, vZ, n, m]
    split_ifs <;> first | (exfalso; omega) | exact Fin.ext (by dsimp [vY]; omega)
  have hsw_vP0 : ∀ b : Fin 2, swap (vP0 Φ b) = vP1 Φ b := fun b ↦ by
    fin_cases b <;> dsimp only [swap, vP0, n, m] <;>
      split_ifs <;> first | (exfalso; omega) | exact Fin.ext (by dsimp [vP1]; omega)
  have hsw_vP1 : ∀ b : Fin 2, swap (vP1 Φ b) = vP0 Φ b := fun b ↦ by
    fin_cases b <;> dsimp only [swap, vP1, n, m] <;>
      split_ifs <;> first | (exfalso; omega) | exact Fin.ext (by dsimp [vP0]; omega)
  have hswap_opp : ∀ u : Fin N, φ (swap u) ≠ φ u := fun u ↦ by
    rcases mnae3Vertex_cases Φ u with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, r, rfl⟩ | ⟨j, r, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [hsw_vVar, hsw_vBar, hsw_vY, hsw_vZ, hsw_vP0, hsw_vP1,
        hφ_vVar, hφ_vBar, hφ_vY, hφ_vZ, hφ_vP0, hφ_vP1]
    · cases τ i <;> decide
    · cases τ i <;> decide
    · cases τ (clauseVarAt (Φ.clauses[j.1]'j.2) r) <;> decide
    · cases τ (clauseVarAt (Φ.clauses[j.1]'j.2) r) <;> decide
    · decide
    · decide
  have hswap_inv : Function.Involutive swap := fun u ↦ by
    rcases mnae3Vertex_cases Φ u with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, r, rfl⟩ | ⟨j, r, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [hsw_vVar, hsw_vBar, hsw_vY, hsw_vZ, hsw_vP0, hsw_vP1]
  have hbal : ∀ u : Fin N, #{v : Fin N | φ v ≠ φ u} = #{v : Fin N | φ v = φ u} := fun u ↦ by
    have hflip : ∀ v : Fin N, φ (swap v) = φ u ↔ φ v ≠ φ u := fun v ↦ by
      have h := hswap_opp v; rcases (by omega : φ u = 0 ∨ φ u = 1) with _ | _ <;>
        rcases (by omega : φ v = 0 ∨ φ v = 1) with _ | _ <;>
        rcases (by omega : φ (swap v) = 0 ∨ φ (swap v) = 1) with _ | _ <;> simp_all
    refine Finset.card_bij (fun v _ ↦ swap v)
      (fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hflip v).mpr (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ hswap_inv.injective h)
      (fun w hw ↦ ⟨swap w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hflip _).mp (by simpa [hswap_inv w] using (Finset.mem_filter.mp hw).2)⟩, hswap_inv w⟩)
  have hsurj : Function.Surjective φ := fun c ↦ by
    fin_cases c
    · exact ⟨vP0 Φ 0, hφ_vP0 0⟩
    · exact ⟨vP1 Φ 0, hφ_vP1 0⟩
  have h_all_opp : ∀ (u : Fin N) {w₀ : Fin N}, w₀ ∈ (mnae3ComplGraph Φ).neighborFinset u →
      (∀ w ∈ (mnae3ComplGraph Φ).neighborFinset u, φ w ≠ φ u) →
      #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v = φ u} + 1 ≤
        #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v ≠ φ u} := fun u {w₀} hw₀ hopp ↦ by
    have h0 : #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v = φ u} = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw ↦ hopp w hw)
    have hp : 0 < #{v ∈ (mnae3ComplGraph Φ).neighborFinset u | φ v ≠ φ u} :=
      Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hopp w₀ hw₀⟩⟩
    omega
  refine IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, ?_⟩
  rw [isMajorityCColoring_iff_compl_le]
  refine compl_majority_of_bal (mnae3ComplGraph Φ) φ hbal fun u ↦ ?_
  rcases mnae3Vertex_cases Φ u with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, r, rfl⟩ | ⟨j, r, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · refine h_all_opp (vVar Φ i) ((mem_neighborFinset_vVar Φ i _).mpr (Or.inl rfl)) fun w hw ↦ ?_
    rcases (mem_neighborFinset_vVar Φ i w).mp hw with rfl | ⟨j, r, hc, rfl⟩ <;>
      [rw [hφ_vBar, hφ_vVar]; rw [hφ_vY, hφ_vVar, hc]] <;> cases τ i <;> decide
  · refine h_all_opp (vBar Φ i) ((mem_neighborFinset_vBar Φ i _).mpr rfl) fun w hw ↦ ?_
    rw [(mem_neighborFinset_vBar Φ i w).mp hw, hφ_vVar, hφ_vBar]; cases τ i <;> decide
  · refine h_all_opp (vY Φ j r) ((mem_neighborFinset_vY Φ j r _).mpr (Or.inr rfl)) fun w hw ↦ ?_
    rcases (mem_neighborFinset_vY Φ j r w).mp hw with rfl | rfl <;>
      [rw [hφ_vVar, hφ_vY]; rw [hφ_vZ, hφ_vY]] <;>
      cases τ (clauseVarAt (Φ.clauses[j.1]'j.2) r) <;> decide
  · have hcj := MNAE3Clause.satisfies_iff.mp (hτ (Φ.clauses[j.1]'j.2) (List.getElem_mem j.2))
    have hex_opp : ∃ r' : Fin 3, r' ≠ r ∧
        τ (clauseVarAt (Φ.clauses[j.1]'j.2) r') ≠ τ (clauseVarAt (Φ.clauses[j.1]'j.2) r) := by
      fin_cases r
      · by_cases h01 : τ (Φ.clauses[j.1]'j.2).1 = τ (Φ.clauses[j.1]'j.2).2.1
        · exact ⟨2, by decide, fun h ↦ hcj ⟨h01, h01.symm.trans h.symm⟩⟩
        · exact ⟨1, by decide, fun h ↦ h01 h.symm⟩
      · by_cases h01 : τ (Φ.clauses[j.1]'j.2).1 = τ (Φ.clauses[j.1]'j.2).2.1
        · exact ⟨2, by decide, fun h ↦ hcj ⟨h01, h.symm⟩⟩
        · exact ⟨0, by decide, h01⟩
      · by_cases h02 : τ (Φ.clauses[j.1]'j.2).1 = τ (Φ.clauses[j.1]'j.2).2.2
        · exact ⟨1, by decide, fun h ↦ hcj ⟨h02.trans h.symm, h⟩⟩
        · exact ⟨0, by decide, h02⟩
    obtain ⟨r', hr', _⟩ := hex_opp
    have hy_opp : φ (vY Φ j r) ≠ φ (vZ Φ j r) := by
      rw [hφ_vY, hφ_vZ]; cases τ (clauseVarAt (Φ.clauses[j.1]'j.2) r) <;> decide
    have hz_opp : φ (vZ Φ j r') ≠ φ (vZ Φ j r) := by
      rw [hφ_vZ, hφ_vZ]; cases ha : τ (clauseVarAt (Φ.clauses[j.1]'j.2) r') <;>
        cases hb : τ (clauseVarAt (Φ.clauses[j.1]'j.2) r) <;> simp_all
    have hsub : ({vY Φ j r, vZ Φ j r'} : Finset _) ⊆
        {v ∈ (mnae3ComplGraph Φ).neighborFinset (vZ Φ j r) | φ v ≠ φ (vZ Φ j r)} := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset_vZ Φ j r _).mpr (Or.inl rfl), hy_opp⟩
      · exact Finset.mem_filter.mpr
          ⟨(mem_neighborFinset_vZ Φ j r _).mpr (Or.inr ⟨r', hr', rfl⟩), hz_opp⟩
    have hne_yz : vY Φ j r ≠ vZ Φ j r' := Fin.ne_of_val_ne (by dsimp [vY, vZ]; omega)
    let s := (mnae3ComplGraph Φ).neighborFinset (vZ Φ j r)
    have hcard3 : s.card ≤ 3 := by convert degree_vZ_le_three j r
    have hsum : #{v ∈ s | φ v = φ (vZ Φ j r)} + #{v ∈ s | φ v ≠ φ (vZ Φ j r)} = s.card := by
      convert card_filter_add_card_filter_ne s φ (φ (vZ Φ j r))
    have hopp2 : 2 ≤ #{v ∈ s | φ v ≠ φ (vZ Φ j r)} := by
      convert (Finset.card_pair hne_yz).symm.trans_le (Finset.card_le_card hsub)
    convert (by omega : #{v ∈ s | φ v = φ (vZ Φ j r)} + 1 ≤ #{v ∈ s | φ v ≠ φ (vZ Φ j r)})
  · refine h_all_opp (vP0 Φ b) ((mem_neighborFinset_vP0 Φ b _).mpr rfl) fun w hw ↦ ?_
    rw [(mem_neighborFinset_vP0 Φ b w).mp hw, hφ_vP1, hφ_vP0]; decide
  · refine h_all_opp (vP1 Φ b) ((mem_neighborFinset_vP1 Φ b _).mpr rfl) fun w hw ↦ ?_
    rw [(mem_neighborFinset_vP1 Φ b w).mp hw, hφ_vP0, hφ_vP1]; decide

/-- Correctness of the `mnae3MinDegTwoToMajority2` core construction on simple instances. -/
theorem two_le_majorityCChromaticNum_core_iff {Φ : MNAE3SATInstance}
    (hΦ : Φ.IsSimpleMinDegTwo) :
    2 ≤ majorityCChromaticNum (mnae3ToMajority2Core Φ).2 ↔ Φ.IsFeasible := by
  dsimp only [mnae3ToMajority2Core]; constructor
  · intro h2; obtain ⟨φ, hsurj, hmaj⟩ := obs_basic_spectrum (by omega : 1 ≤ 2) h2
    exact core_feas_of_maj (core_balanced_of_maj hΦ hsurj hmaj)
  · exact core_maj_of_feas

/-- Correctness of `mnae3MinDegTwoToMajority2` for `mnae3SATMinDegTwoLanguage` and
`majorityCColorableFinGraphLanguage 2`. -/
theorem mnae3MinDegTwoToMajority2_mem_iff (Φ : MNAE3SATInstance) :
    mnae3MinDegTwoToMajority2 Φ ∈ majorityCColorableFinGraphLanguage 2 ↔
      Φ ∈ mnae3SATMinDegTwoLanguage := by
  rw [mnae3MinDegTwoToMajority2_def, mem_majorityCColorableFinGraphLanguage_iff,
    mem_mnae3SATMinDegTwoLanguage_iff]
  by_cases hΦ : Φ.IsSimpleMinDegTwo
  · have h : (if Φ.IsSimpleMinDegTwo then mnae3ToMajority2Core Φ else ⟨2, ⊤⟩) =
        mnae3ToMajority2Core Φ := by split_ifs; rfl
    rw [h, two_le_majorityCChromaticNum_core_iff hΦ]; exact ⟨fun h1 ↦ ⟨hΦ, h1⟩, fun h1 ↦ h1.2⟩
  · have h : (if Φ.IsSimpleMinDegTwo then mnae3ToMajority2Core Φ else ⟨2, ⊤⟩) =
        ⟨2, ⊤⟩ := by split_ifs; rfl
    rw [h]; dsimp only; rw [majorityCChromaticNum_completeGraph_fin (by omega)]
    exact ⟨fun h1 ↦ by omega, fun h1 ↦ (hΦ h1.1).elim⟩

private lemma computableInPolyTime_mnae3ComplDir :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeMNAE3 unaryUnit) unaryUnit)
      encodeBool (fun q : (MNAE3SATInstance × ℕ) × ℕ ↦ mnae3ComplDir q.1.1 q.1.2 q.2) := by
  let enc1 := encodeProdList encodeMNAE3 unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hΦ : ComputableInPolyTime enc2 encodeMNAE3 _ := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit _ := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit _ := psnd
  have hn := hΦ.comp computableInPolyTime_numVars_mnae3
  have hm := hΦ.comp computableInPolyTime_numClauses_mnae3
  have hoffY := pmul (pconst 2) hn; have hoffZ := padd hoffY (pmul (pconst 3) hm)
  have hoffP := padd hoffY (pmul (pconst 6) hm)
  have hj := pdiv (psub hv hoffY) (pconst 3); have hr := pmod (psub hv hoffY) (pconst 3)
  have hΦj := hΦ.prodMk hj
  have hd1 := (plt hu hn).and (peq hv (padd hn hu))
  have hd2 := (((plt hu hn).and (ple hoffY hv)).and (plt hv hoffZ)).and
    ((((peq hr (pconst 0)).and (peq (hΦj.comp computableInPolyTime_clauseVar1_mnae3) hu)).or
      ((peq hr (pconst 1)).and (peq (hΦj.comp computableInPolyTime_clauseVar2_mnae3) hu))).or
      ((peq hr (pconst 2)).and (peq (hΦj.comp computableInPolyTime_clauseVar3_mnae3) hu)))
  have hd3 := ((ple hoffY hu).and (plt hu hoffZ)).and (peq hv (padd hu (pmul (pconst 3) hm)))
  have hd4 := (((((ple hoffZ hu).and (plt hu hoffP)).and (ple hoffZ hv)).and (plt hv hoffP)).and
    (peq (pdiv (psub hu hoffZ) (pconst 3)) (pdiv (psub hv hoffZ) (pconst 3)))).and (peq hu hv).not
  have hd5 := (((ple hoffP hu).and (plt hu (padd hoffP (pconst 4)))).and
    (peq (pmod (psub hu hoffP) (pconst 2)) (pconst 0))).and (peq hv (padd hu (pconst 1)))
  exact ((((hd1.or hd2).or hd3).or hd4).or hd5).of_eq fun ⟨⟨Φ, u⟩, v⟩ ↦ rfl

/-- `mnae3MinDegTwoToMajority2` is computable in polynomial time from `encodeMNAE3` to
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_mnae3MinDegTwoToMajority2 :
    ComputableInPolyTime encodeMNAE3 SimpleGraph.encodeFinGraph mnae3MinDegTwoToMajority2 := by
  let enc1 := encodeProdList encodeMNAE3 unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hN := padd (padd (pmul (pconst 2) computableInPolyTime_numVars_mnae3)
    (pmul (pconst 6) computableInPolyTime_numClauses_mnae3)) (pconst 4)
  have hN1 : ComputableInPolyTime enc1 unaryUnit _ := pfst.comp hN
  have hΦ : ComputableInPolyTime enc2 encodeMNAE3 _ := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit _ := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit _ := psnd
  have hedge := (peq hu hv).not.and (computableInPolyTime_mnae3ComplDir.or
    (((hΦ.prodMk hv).prodMk hu).comp computableInPolyTime_mnae3ComplDir)).not
  refine (ComputableInPolyTime.ite computableInPolyTime_isSimpleMinDegTwo
    (hN.build_flatMap_bool (hN1.build_bool_list hedge))
    (pconst [false, true, true, false])).of_encode_eq fun Φ ↦ ?_
  dsimp only [mnae3MinDegTwoToMajority2]
  by_cases hΦ : Φ.IsSimpleMinDegTwo
  · simp only [hΦ, ↓reduceIte, decide_true]
    dsimp only [mnae3ToMajority2Core]; rw [SimpleGraph.encodeFinGraph_def]
    refine flatMap_finRange_eq_range _ _ _ fun u ↦
      map_finRange_eq_range _ _ _ fun v ↦ Bool.eq_iff_iff.mpr ?_
    by_cases huv : u = v
    · simp [mnae3ComplGraph, huv]
    · have huv' : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      simp [mnae3ComplGraph, huv, huv']
  · simp only [hΦ, ↓reduceIte, decide_false, Bool.false_eq_true]
    classical
    simp [SimpleGraph.encodeFinGraph_def, List.finRange]

/-- Polynomial-time many-one reduction from `Computability.mnae3SATMinDegTwoLanguage` to
`majorityCColorableFinGraphLanguage 2`. -/
theorem polyTimeManyOneReducible_mnae3MinDegTwo_majority2 :
    PolyTimeManyOneReducible encodeMNAE3 SimpleGraph.encodeFinGraph
      mnae3SATMinDegTwoLanguage (majorityCColorableFinGraphLanguage 2) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨mnae3MinDegTwoToMajority2, computableInPolyTime_mnae3MinDegTwoToMajority2,
      fun Φ ↦ (mnae3MinDegTwoToMajority2_mem_iff Φ).symm⟩

/-- `majorityCColorableFinGraphLanguage 2` is $\mathrm{NP}$-hard under
`SimpleGraph.encodeFinGraph`. -/
theorem isNPHard_majorityCColorableFinGraphLanguage_two :
    IsNPHard SimpleGraph.encodeFinGraph (majorityCColorableFinGraphLanguage 2) :=
  isNPHard_finGraph_of_minDegTwo_reducible isNPHard_mnae3SATLanguage
    polyTimeManyOneReducible_mnae3MinDegTwo_majority2

end MNAE3ToMajority2

/-! ### Section 4: Lifting to $k \ge 2$ and Main $\mathrm{NP}$-Completeness Theorem (`prop:NP-c`) -/

section LiftingAndMain

/-- Adjoins `d` isolated vertices to `I : SimpleGraph.FinGraph`. -/
def addIsolatedVertices (d : ℕ) (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨I.1 + d, { Adj := fun u v ↦ ∃ (hu : u.1 < I.1) (hv : v.1 < I.1), I.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
              symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
              loopless := ⟨fun _ ⟨hu, _, hadj⟩ ↦ I.2.loopless.irrefl ⟨_, hu⟩ hadj⟩ }⟩

/-- Definitional expansion of `addIsolatedVertices`. -/
theorem addIsolatedVertices_def (d : ℕ) (I : SimpleGraph.FinGraph) :
    addIsolatedVertices d I =
      ⟨I.1 + d, { Adj := fun u v ↦ ∃ (hu : u.1 < I.1) (hv : v.1 < I.1), I.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
                  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
                  loopless := ⟨fun _ ⟨hu, _, hadj⟩ ↦ I.2.loopless.irrefl ⟨_, hu⟩ hadj⟩ }⟩ := rfl

private def addIsolatedVerticesEquiv (d : ℕ) (I : SimpleGraph.FinGraph) :
    Fin (I.1 + d) ≃ Fin I.1 ⊕ Fin d where
  toFun u := if h : u.1 < I.1 then .inl ⟨u.1, h⟩
    else .inr ⟨u.1 - I.1, by have hu : u.1 < I.1 + d := u.2; omega⟩
  invFun x := match x with
    | .inl u => ⟨u.1, by omega⟩
    | .inr v => ⟨I.1 + v.1, by omega⟩
  left_inv u := by
    have hu : u.1 < I.1 + d := u.2
    by_cases h : u.1 < I.1
    · exact Fin.ext (by simp [h])
    · exact Fin.ext (by simp [h]; omega)
  right_inv x := by
    rcases x with u | v
    · simp
    · dsimp only; split_ifs with h
      · exfalso; omega
      · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

private def addIsolatedVerticesIsoSum (d : ℕ) (I : SimpleGraph.FinGraph) :
    (addIsolatedVertices d I).2 ≃g (I.2 ⊕g (⊥ : SimpleGraph (Fin d))) where
  toEquiv := addIsolatedVerticesEquiv d I
  map_rel_iff' {u v} := by
    dsimp only [addIsolatedVertices, addIsolatedVerticesEquiv]
    change (I.2 ⊕g (⊥ : SimpleGraph (Fin d))).Adj
      (if h : u.1 < I.1 then .inl ⟨u.1, h⟩ else .inr ⟨u.1 - I.1, _⟩)
      (if h : v.1 < I.1 then .inl ⟨v.1, h⟩ else .inr ⟨v.1 - I.1, _⟩) ↔ _
    by_cases hu : u.1 < I.1 <;> by_cases hv : v.1 < I.1 <;> simp [hu, hv]

/-- Adjoining `d` isolated vertices increases `majorityCChromaticNum` by exactly `d`. -/
theorem majorityCChromaticNum_addIsolatedVertices (d : ℕ) (I : SimpleGraph.FinGraph) :
    majorityCChromaticNum (addIsolatedVertices d I).2 = majorityCChromaticNum I.2 + d := by
  rw [Iso.majorityCChromaticNum_eq (addIsolatedVerticesIsoSum d I), majorityCChromaticNum_sum]
  congr 1; refine le_antisymm
    (by simpa using majorityCChromaticNum_le_card (⊥ : SimpleGraph (Fin d))) ?_
  by_cases hd : d = 0
  · subst hd; simp
  have hne : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨Function.surjective_id, fun v ↦ by
    simp [SimpleGraph.neighborSet]⟩

/-- `addIsolatedVertices d` is computable in polynomial time under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_addIsolatedVertices (d : ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (addIsolatedVertices d) := by
  let enc1 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn := computableInPolyTime_finGraph_numVars
  have hn1 : ComputableInPolyTime enc1 unaryUnit _ := pfst.comp hn
  have hn2 : ComputableInPolyTime enc2 unaryUnit _ := pfst.comp hn1
  have hu : ComputableInPolyTime enc2 unaryUnit _ := pfst.comp psnd
  have henc2 : ComputableInPolyTime enc2 id _ := (pfst.comp pfst).comp finGraph_encode_id
  have hedge := ((plt hu hn2).and (plt psnd hn2)).and (pgetD henc2 (padd (pmul hu hn2) psnd))
  refine ((padd hn (pconst d)).build_flatMap_bool
    ((padd hn1 (pconst d)).build_bool_list hedge)).of_encode_eq fun I ↦ ?_
  dsimp only [addIsolatedVertices]; rw [SimpleGraph.encodeFinGraph_def]
  refine flatMap_finRange_eq_range _ _ _ fun u ↦
    map_finRange_eq_range _ _ _ fun v ↦ Bool.eq_iff_iff.mpr ?_
  by_cases hu' : u.1 < I.1 <;> by_cases hv' : v.1 < I.1
  · dsimp only [Function.comp_apply]
    rw [encodeFinGraph_getD_of_lt I ⟨u.1, hu'⟩ ⟨v.1, hv'⟩]; simp [hu', hv']
  · simp [hu', hv']
  · simp [hu', hv']
  · simp [hu', hv']

/-- For every `k ≥ 2`, `majorityCColorableFinGraphLanguage 2` reduces in polynomial time to
`majorityCColorableFinGraphLanguage k`. -/
theorem polyTimeManyOneReducible_majority2_k {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (majorityCColorableFinGraphLanguage 2) (majorityCColorableFinGraphLanguage k) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨addIsolatedVertices (k - 2), computableInPolyTime_addIsolatedVertices (k - 2), fun I ↦ ?_⟩
  rw [mem_majorityCColorableFinGraphLanguage_iff, mem_majorityCColorableFinGraphLanguage_iff,
    majorityCChromaticNum_addIsolatedVertices]; omega

/-- For every `k ≥ 2`, `majorityCColorableFinGraphLanguage k` is $\mathrm{NP}$-hard under
`SimpleGraph.encodeFinGraph`. -/
theorem isNPHard_majorityCColorableFinGraphLanguage {k : ℕ} (hk : 2 ≤ k) :
    IsNPHard SimpleGraph.encodeFinGraph (majorityCColorableFinGraphLanguage k) :=
  isNPHard_majorityCColorableFinGraphLanguage_two.of_manyOneReducible
    (polyTimeManyOneReducible_majority2_k hk)

/-- Main theorem: for every fixed integer `k ≥ 2`, deciding `k ≤ majorityCChromaticNum G` over
finite simple graphs is $\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph`. -/
theorem isNPComplete_majorityCColorableFinGraphLanguage {k : ℕ} (hk : 2 ≤ k) :
    IsNPComplete SimpleGraph.encodeFinGraph (majorityCColorableFinGraphLanguage k) :=
  isNPComplete_iff.mpr ⟨majorityCColorableFinGraphLanguage_inNP k,
    isNPHard_majorityCColorableFinGraphLanguage hk⟩

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ criterion for `majorityCColorableFinGraphLanguage k`:
for every fixed `k ≥ 2`, `majorityCColorableFinGraphLanguage k` lies in $\mathrm{P}$ if and only if
every $\mathrm{NP}$ language over `SimpleGraph.FinGraph` lies in $\mathrm{P}$. -/
theorem inP_majorityCColorableFinGraphLanguage_iff_eq {k : ℕ} (hk : 2 ≤ k) :
    InP SimpleGraph.encodeFinGraph (majorityCColorableFinGraphLanguage k) ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  (isNPComplete_majorityCColorableFinGraphLanguage hk).inP_iff_eq
end LiftingAndMain
end Papers.arxiv_2604_20752
