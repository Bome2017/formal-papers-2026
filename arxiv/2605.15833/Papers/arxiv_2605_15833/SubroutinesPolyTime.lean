module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15833.KruskalPolyTime
public import Papers.arxiv_2605_15833.MultiEpoch

/-!
# Polynomial-Time DFS Tour, Foremost Temporal Walk, and Connectivity Subroutines

This module formalizes deterministic polynomial-time `Turing.FinTM2` subroutines used in the
schedule-construction algorithms of Ivan Lahtin and Viktor Zamaraev, *"Exploration of
$k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved under standard
Lean axioms.

## Main declarations

* `firstTrueLt`, `firstTrueLt_le`, `firstTrueLt_spec`, `firstTrueLt_eq_of_forall_false`, and
  `computableInPolyTime_firstTrueLt_of`: bounded minimum-search combinator and polynomial-time
  closure theorem.
* `computeDFSTourBits`, `length_computeDFSTourBits`, `computableInPolyTime_computeDFSTourBits_of`,
  and `computeDFSTour_spec`: deterministic polynomial-time Eulerian dart-splicing DFS tour builder
  on decoded bit-matrix trees.
* `foremostSuccessBool`, `foremostWalkLen`, `foremostWalkVertBits`, `foremostWalkTimeBits`,
  `foremostSuccessBool_eq_true_iff`, and `foremostWalk_spec`: polynomial-time dynamic programming
  and backward walk reconstruction for foremost temporal walks on time windows.
* `allWindowsConnectedBool`, `minDelta`, `computableInPolyTime_minDelta`, and `minDelta_spec`:
  polynomial-time computation of the minimum temporal connectivity window length.

## Source correspondence

* `main.tex`, Section 2 and Section 3: polynomial-time
  DFS tour construction, foremost temporal walk subroutine, and connectivity window search
  supporting `\label{lem:known-span-exploration}`, and
  `\label{cor:k-deficient-always-connected}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing TemporalGraph

private abbrev PBool := (id : List Bool → List Bool)
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma finite_of_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩; let _ := M.tm.Γk₀Fin
  exact Finite.of_equiv _ M.inputAlphabet
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (c : β) : ComputableInPolyTime ea eb (fun _ ↦ c) :=
  computableInPolyTime_const ea eb c
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x - fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x * fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x / fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x % fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mod_unary
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + 1) :=
  ha.comp computableInPolyTime_succ_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x = fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_eq_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x < fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_lt_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x ≤ fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_le_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    (hl : ComputableInPolyTime ea PBool fl) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fl x).getD (fi x) false) :=
  (hl.prodMk hi).comp computableInPolyTime_list_getD
private lemma papp {α αΓ : Type} {ea : α → List αΓ} {fl₁ fl₂ : α → List Bool}
    (h₁ : ComputableInPolyTime ea PBool fl₁) (h₂ : ComputableInPolyTime ea PBool fl₂) :
    ComputableInPolyTime ea PBool (fun x ↦ fl₁ x ++ fl₂ x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_list_append
private lemma prep {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea PBool (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private def sliceBool (off len : ℕ) (st : List Bool) : List Bool :=
  (List.range len).map (fun k ↦ st.getD (off + k) false)

@[simp] private lemma length_sliceBool (off len : ℕ) (st : List Bool) :
    (sliceBool off len st).length = len := by simp [sliceBool]
private lemma sliceBool_mid (A B C : List Bool) :
    sliceBool A.length B.length (A ++ B ++ C) = B := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [sliceBool, List.length_map, List.length_range] at hk₁
  simp only [sliceBool, List.getElem_map, List.getElem_range]
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp [List.getElem_append_left hk₂]
private lemma poly_sliceBool {α αΓ : Type} {ea : α → List αΓ} {foff flen : α → ℕ}
    {fst : α → List Bool} (hoff : ComputableInPolyTime ea unaryUnit foff)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hst : ComputableInPolyTime ea PBool fst) :
    ComputableInPolyTime ea PBool (fun x ↦ sliceBool (foff x) (flen x) (fst x)) := by
  have : Finite αΓ := finite_of_poly hoff
  exact hlen.build_bool_list (pgetD (pfst.comp hst) (padd (pfst.comp hoff) psnd))
private lemma flatMap_finRange_eq_range {β : Type*} (M : ℕ) (f : ℕ → List β) :
    ((List.finRange M).flatMap fun k ↦ f k.1) = (List.range M).flatMap f := by
  have hm : (List.finRange M).map Fin.val = List.range M :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hm, List.flatMap_map]
private lemma length_flatMap_range_of_eq {β : Type*} (M W : ℕ) (f : ℕ → List β)
    (hf : ∀ i < M, (f i).length = W) : ((List.range M).flatMap f).length = M * W := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih fun i hi ↦ hf i (by omega),
      hf M (Nat.lt_succ_self M), Nat.add_one_mul]
private lemma natArrayRead_flatMap_range_natCellEncode (M W : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < M) :
    natArrayRead ((List.range M).flatMap fun k ↦ natCellEncode W (f k)) W i = min (f i) W := by
  rw [← flatMap_finRange_eq_range]
  exact natArrayRead_flatMap_natCellEncode (fun k : Fin M ↦ f k.1) ⟨i, hi⟩
private lemma natArrayRead_natCellEncode_zero (W v : ℕ) :
    natArrayRead (natCellEncode W v) W 0 = min v W := by
  simpa using natArrayRead_flatMap_range_natCellEncode 1 W (fun _ ↦ v) Nat.one_pos
private lemma flatMap_finRange_succ {β : Type*} (m : ℕ) (g : Fin (m + 1) → List β) :
    (List.finRange (m + 1)).flatMap g = g 0 ++ (List.finRange m).flatMap (fun k ↦ g k.succ) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
private lemma length_walkVertexBits (n m : ℕ) (verts : Fin (m + 1) → Fin n) :
    (walkVertexBits n m verts).length = (m + 1) * n := by
  rw [walkVertexBits_eq_flatMap_natCellEncode]
  induction m with
  | zero => rw [flatMap_finRange_succ]; simp
  | succ m ih =>
    rw [flatMap_finRange_succ, List.length_append, length_natCellEncode, ih (fun k ↦ verts k.succ)]
    simp only [Nat.succ_mul]; omega
private lemma length_walkTimeBits (L m : ℕ) (ts : Fin m → Fin L) :
    (walkTimeBits L m ts).length = m * L := by
  rw [walkTimeBits_eq_flatMap_natCellEncode]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [flatMap_finRange_succ, List.length_append, length_natCellEncode, ih (fun k ↦ ts k.succ),
      Nat.succ_mul, Nat.add_comm]

/-! ### 1. Bounded Minimum-Search Combinator `firstTrueLt` -/

/-- Bounded minimum search returning the least `j < M` with `Q j = true`, or `M` if none exists. -/
def firstTrueLt (M : ℕ) (Q : ℕ → Bool) : ℕ :=
  ((List.range M).filter (fun i ↦ !((List.range (i + 1)).any Q))).length

theorem firstTrueLt_def (M : ℕ) (Q : ℕ → Bool) :
    firstTrueLt M Q =
      ((List.range M).filter (fun i ↦ !((List.range (i + 1)).any Q))).length := by rfl

/-- Extensionality of `firstTrueLt M` under agreement of `Q₁` and `Q₂` below `M`. -/
theorem firstTrueLt_congr {M : ℕ} {Q₁ Q₂ : ℕ → Bool} (h : ∀ j < M, Q₁ j = Q₂ j) :
    firstTrueLt M Q₁ = firstTrueLt M Q₂ := by
  rw [firstTrueLt_def, firstTrueLt_def]; congr 1; refine List.filter_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi; congr 1; apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [h j (by omega)]

/-- `firstTrueLt M Q` never exceeds the search bound `M`. -/
theorem firstTrueLt_le (M : ℕ) (Q : ℕ → Bool) : firstTrueLt M Q ≤ M :=
  (List.length_filter_le _ _).trans (by simp)

/-- When some `j < M` satisfies `Q j = true`, `firstTrueLt M Q` returns the least such index. -/
theorem firstTrueLt_spec {M : ℕ} {Q : ℕ → Bool} (hex : ∃ j < M, Q j = true) :
    firstTrueLt M Q < M ∧ Q (firstTrueLt M Q) = true ∧ ∀ i < firstTrueLt M Q, Q i = false := by
  classical
  let j₀ := Nat.find hex; obtain ⟨hj₀_lt, hj₀_true⟩ := Nat.find_spec hex
  have hmin : ∀ k < j₀, Q k = false := fun k hk ↦
    Bool.eq_false_iff.mpr fun hQk ↦ Nat.find_min hex hk ⟨lt_trans hk hj₀_lt, hQk⟩
  have hcongr : ∀ i ∈ List.range M, (!((List.range (i + 1)).any Q)) = decide (i < j₀) :=
    fun i hi ↦ by
      rw [List.mem_range] at hi; by_cases hij : i < j₀
      · simp only [hij, decide_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
        exact fun k hk ↦ by simp [hmin k (by omega)]
      · simp only [hij, decide_false, Bool.not_eq_false', List.any_eq_true, List.mem_range]
        exact ⟨j₀, by omega, hj₀_true⟩
  have hfilt : (List.range M).filter (fun i ↦ !((List.range (i + 1)).any Q)) = List.range j₀ := by
    rw [List.filter_congr hcongr, show M = j₀ + (M - j₀) by omega, List.range_add,
      List.filter_append, List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (List.mem_range.mp hi),
      List.filter_eq_nil_iff.mpr fun i hi ↦ by rcases List.mem_map.mp hi with ⟨k, _, rfl⟩; simp,
      List.append_nil]
  have heq : firstTrueLt M Q = j₀ := by rw [firstTrueLt_def, hfilt, List.length_range]
  rw [heq]; exact ⟨hj₀_lt, hj₀_true, hmin⟩

/-- When `Q j = false` for all `j < M`, `firstTrueLt M Q` equals `M`. -/
theorem firstTrueLt_eq_of_forall_false {M : ℕ} {Q : ℕ → Bool} (h : ∀ j < M, Q j = false) :
    firstTrueLt M Q = M := by
  rw [firstTrueLt_def, List.filter_eq_self.mpr fun i hi ↦ ?_, List.length_range]
  rw [List.mem_range] at hi; simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
  exact fun j hj ↦ by simp [h j (by omega)]

/-- Parameterized polynomial-time combinator for `firstTrueLt`. -/
theorem computableInPolyTime_firstTrueLt_of {α αΓ : Type} {ea : α → List αΓ}
    {fM : α → ℕ} {fQ : α → ℕ → Bool} (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) := by
  have : Finite αΓ := finite_of_poly hM
  have hi1 : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun p : α × ℕ ↦ p.2 + 1) := psucc psnd
  exact (hM.count_lt (hi1.exists_lt (((pfst.comp pfst).prodMk psnd).comp hQ)).not).of_eq
    fun _ ↦ rfl
private lemma pfirst {α αΓ : Type} {ea : α → List αΓ} {fM : α → ℕ} (fQ : α → ℕ → Bool)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) :=
  computableInPolyTime_firstTrueLt_of hM hQ

/-! ### 2. Polynomial-Time DFS Tour Builder on Decoded Trees -/

private def rawAdjBool (n : ℕ) (adjBits : List Bool) (u v : ℕ) : Bool :=
  decide (u < n) && decide (v < n) && decide (u ≠ v) &&
    (adjBits.getD (u * n + v) false || adjBits.getD (v * n + u) false)
private lemma bitMatrixAdjBool_eq_raw_of_lt {n : ℕ} (adjBits : List Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) : bitMatrixAdjBool n adjBits u v = rawAdjBool n adjBits u v := by
  apply Bool.eq_iff_iff.mpr
  rw [bitMatrixAdjBool_fin_eq_true_iff adjBits ⟨u, hu⟩ ⟨v, hv⟩, decodeBitMatrixGraph_adj]
  simp [rawAdjBool, hu, hv, Fin.ext_iff]
private lemma poly_rawAdjBool {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fadj : α → List Bool}
    {fu fv : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit fn)
    (hadj : ComputableInPolyTime ea PBool fadj)
    (hu : ComputableInPolyTime ea unaryUnit fu) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ rawAdjBool (fn x) (fadj x) (fu x) (fv x)) :=
  ((((plt hu hn).and (plt hv hn)).and (peq hu hv).not).and
    ((pgetD hadj (padd (pmul hu hn) hv)).or (pgetD hadj (padd (pmul hv hn) hu)))).of_eq fun x ↦ by
      dsimp only [Function.comp_apply, rawAdjBool]; by_cases h : fu x = fv x <;> simp [h]

private def dfsPairStep (n : ℕ) (adjBits : List Bool) (m : ℕ) (V D : List Bool) :
    List Bool × List Bool :=
  let N := 2 * (n - 1); let W := n * n
  let pairIdx := firstTrueLt W fun idx ↦
    V.getD (idx / n) false && !(V.getD (idx % n) false) &&
      bitMatrixAdjBool n adjBits (idx / n) (idx % n)
  let w₀ := pairIdx / n; let u := pairIdx % n
  let ins := if decide (m = 0) then 0 else
    firstTrueLt (2 * m) (fun j ↦ decide ((natArrayRead D W j) % n = w₀)) + 1
  (V.set u true, (List.range N).flatMap fun j ↦ natCellEncode W
    (if decide (j < ins) then natArrayRead D W j
     else if decide (j = ins) then w₀ * n + u
     else if decide (j = ins + 1) then u * n + w₀
     else natArrayRead D W (j - 2)))

private def dfsInit (p : (ℕ × List Bool) × ℕ) : List Bool :=
  (List.range p.1.1).map (fun v ↦ decide (v = p.2)) ++
    List.replicate ((2 * (p.1.1 - 1)) * (p.1.1 * p.1.1)) false

private def dfsStep (q : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool) : List Bool :=
  let n := q.1.1.1.1
  let res := dfsPairStep n q.1.1.1.2 q.1.2 (sliceBool 0 n q.2)
    (sliceBool n ((2 * (n - 1)) * (n * n)) q.2)
  res.1 ++ res.2

/-- Deterministic Eulerian dart-splicing DFS tour vertex bit-array of length `(2 * (n - 1)) * n`
starting at `root` on `decodeBitMatrixGraph n adjBits`. -/
def computeDFSTourBits (n : ℕ) (adjBits : List Bool) (root : ℕ) : List Bool :=
  let N := 2 * (n - 1); let W := n * n
  let D := sliceBool n (N * W) (iterUnary dfsStep dfsInit ((n, adjBits), root) (n - 1))
  (List.range N).flatMap fun i ↦ natCellEncode n ((natArrayRead D W i) / n)
private lemma length_iterUnary_dfsStep (n : ℕ) (adjBits : List Bool) (root m : ℕ) :
    (iterUnary dfsStep dfsInit ((n, adjBits), root) m).length = n + (2 * (n - 1)) * (n * n) := by
  cases m with
  | zero => simp [iterUnary_zero, dfsInit]
  | succ m =>
    rw [iterUnary_succ]; dsimp only [dfsStep, dfsPairStep]
    rw [List.length_append, List.length_set, length_sliceBool,
      length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _]

/-- The encoded DFS tour bit list always has length `(2 * (n - 1)) * n`. -/
@[simp] theorem length_computeDFSTourBits (n : ℕ) (adjBits : List Bool) (root : ℕ) :
    (computeDFSTourBits n adjBits root).length = (2 * (n - 1)) * n :=
  length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _

/-- Parameterized polynomial-time combinator for `computeDFSTourBits`. -/
theorem computableInPolyTime_computeDFSTourBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fn : α → ℕ} {fadj : α → List Bool} {froot : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) fadj)
    (hroot : ComputableInPolyTime ea unaryUnit froot) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ computeDFSTourBits (fn x) (fadj x) (froot x)) := by
  let enc0 := encodeProdList (encodeProdList unaryUnit PBool) unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hadj0 : ComputableInPolyTime enc0 PBool (fun p ↦ p.1.2) := pfst.comp psnd
  have hnm1 := psub hn0 (pconst enc0 unaryUnit 1)
  have hN0 := pmul (pconst enc0 unaryUnit 2) hnm1; have hW0 := pmul hn0 hn0
  have hNW0 := pmul hN0 hW0
  have hinit : ComputableInPolyTime enc0 PBool dfsInit :=
    papp (hn0.build_bool_list (peq psnd (pfst.comp psnd)))
      (prep hNW0 (pconst enc0 encodeBool false))
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hp0S : ComputableInPolyTime encS enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hnS := hp0S.comp hn0; have hadjS := hp0S.comp hadj0
  have hNS := hp0S.comp hN0; have hWS := hp0S.comp hW0; have hNWS := hp0S.comp hNW0
  have hmS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hVS := poly_sliceBool (pconst encS unaryUnit 0) hnS psnd
  have hDS := poly_sliceBool hnS hNWS psnd
  have hpairRaw := pfirst (fun q idx ↦
      (sliceBool 0 q.1.1.1.1 q.2).getD (idx / q.1.1.1.1) false &&
        !((sliceBool 0 q.1.1.1.1 q.2).getD (idx % q.1.1.1.1) false) &&
        rawAdjBool q.1.1.1.1 q.1.1.1.2 (idx / q.1.1.1.1) (idx % q.1.1.1.1)) hWS <| by
    have hdiv := pdiv psnd (pfst.comp hnS); have hmod := pmod psnd (pfst.comp hnS)
    exact ((pgetD (pfst.comp hVS) hdiv).and (pgetD (pfst.comp hVS) hmod).not).and
      (poly_rawAdjBool (pfst.comp hnS) (pfst.comp hadjS) hdiv hmod)
  have hpair : ComputableInPolyTime encS unaryUnit (fun q ↦
      firstTrueLt (q.1.1.1.1 * q.1.1.1.1) fun idx ↦
        (sliceBool 0 q.1.1.1.1 q.2).getD (idx / q.1.1.1.1) false &&
          !((sliceBool 0 q.1.1.1.1 q.2).getD (idx % q.1.1.1.1) false) &&
          bitMatrixAdjBool q.1.1.1.1 q.1.1.1.2 (idx / q.1.1.1.1) (idx % q.1.1.1.1)) :=
    hpairRaw.of_eq fun q ↦ firstTrueLt_congr fun idx hidx ↦ by
      have hpos : 0 < q.1.1.1.1 := by by_contra! h0; simp [Nat.le_zero.mp h0] at hidx
      rw [bitMatrixAdjBool_eq_raw_of_lt _ ((Nat.div_lt_iff_lt_mul hpos).mpr hidx)
        (Nat.mod_lt idx hpos)]
  have hw₀S := pdiv hpair hnS; have huS := pmod hpair hnS
  have hV'S := ((hVS.prodMk huS).prodMk (pconst encS encodeBool true)).comp
    computableInPolyTime_list_set
  have hkS := pfirst (fun q j ↦ decide
      ((natArrayRead (sliceBool q.1.1.1.1 ((2 * (q.1.1.1.1 - 1)) * (q.1.1.1.1 * q.1.1.1.1)) q.2)
        (q.1.1.1.1 * q.1.1.1.1) j) % q.1.1.1.1 =
        (firstTrueLt (q.1.1.1.1 * q.1.1.1.1) fun idx ↦
          (sliceBool 0 q.1.1.1.1 q.2).getD (idx / q.1.1.1.1) false &&
            !((sliceBool 0 q.1.1.1.1 q.2).getD (idx % q.1.1.1.1) false) &&
            bitMatrixAdjBool q.1.1.1.1 q.1.1.1.2 (idx / q.1.1.1.1) (idx % q.1.1.1.1)) /
          q.1.1.1.1)) (pmul (pconst encS unaryUnit 2) hmS)
    ((peq (pmod (computableInPolyTime_natArrayRead_of (pfst.comp hDS) (pfst.comp hWS) psnd)
      (pfst.comp hnS)) (pfst.comp hw₀S)).of_eq fun _ ↦ rfl)
  have hinsS := ComputableInPolyTime.ite (peq hmS (pconst encS unaryUnit 0))
    (pconst encS unaryUnit 0) (psucc hkS)
  have hw₀u := padd (pmul hw₀S hnS) huS; have huw₀ := padd (pmul huS hnS) hw₀S
  have hD'S := hNS.build_flatMap_bool <| by
    have pfstP : ComputableInPolyTime (encodeProdList encS unaryUnit) encS Prod.fst := pfst
    have psndP : ComputableInPolyTime (encodeProdList encS unaryUnit) unaryUnit Prod.snd := psnd
    have hinsJ := pfstP.comp hinsS
    have holdJ := computableInPolyTime_natArrayRead_of (pfstP.comp hDS) (pfstP.comp hWS) psndP
    have holdJ2 := computableInPolyTime_natArrayRead_of (pfstP.comp hDS) (pfstP.comp hWS)
      (psub psndP (pconst (encodeProdList encS unaryUnit) unaryUnit 2))
    exact computableInPolyTime_natCellEncode_of (pfstP.comp hWS) <|
      ComputableInPolyTime.ite (plt psndP hinsJ) holdJ
        (ComputableInPolyTime.ite (peq psndP hinsJ) (pfstP.comp hw₀u)
          (ComputableInPolyTime.ite (peq psndP (psucc hinsJ)) (pfstP.comp huw₀) holdJ2))
  have hstep : ComputableInPolyTime encS PBool dfsStep := (papp hV'S hD'S).of_eq fun _ ↦ rfl
  let S : Polynomial ℕ :=
    Polynomial.X + Polynomial.C 2 * (Polynomial.X * (Polynomial.X * Polynomial.X))
  have hiter := hnm1.iterate_unary hinit hstep S fun ⟨⟨n, adjB⟩, rt⟩ _ _ ↦ by
    rw [length_iterUnary_dfsStep]
    have hn_le : n ≤ (enc0 ((n, adjB), rt)).length := by simp [enc0]
    have h2n := Nat.mul_le_mul_left 2 ((Nat.sub_le n 1).trans hn_le)
    have h3 : (2 * (n - 1)) * (n * n) ≤ 2 * ((enc0 ((n, adjB), rt)).length *
        ((enc0 ((n, adjB), rt)).length * (enc0 ((n, adjB), rt)).length)) := by
      rw [← Nat.mul_assoc 2]; exact Nat.mul_le_mul h2n (Nat.mul_le_mul hn_le hn_le)
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.add_le_add hn_le h3
  have hfinalD := poly_sliceBool hn0 hNW0 hiter
  have hbase : ComputableInPolyTime enc0 PBool (fun p ↦ computeDFSTourBits p.1.1 p.1.2 p.2) :=
    (hN0.build_flatMap_bool <| computableInPolyTime_natCellEncode_of (pfst.comp hn0)
      (pdiv (computableInPolyTime_natArrayRead_of (pfst.comp hfinalD) (pfst.comp hW0) psnd)
        (pfst.comp hn0))).of_eq fun _ ↦ rfl
  exact ((hn.prodMk hadj).prodMk hroot).comp hbase

/-- Tuple polynomial-time computability of `computeDFSTourBits`. -/
theorem computableInPolyTime_computeDFSTourBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ computeDFSTourBits p.1.1 p.1.2 p.2) :=
  computableInPolyTime_computeDFSTourBits_of (pfst.comp pfst) (pfst.comp psnd) psnd

private theorem exists_adj_outside {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.Connected)
    {S : Finset V} (hS_ne : S.Nonempty) (hS_lt : S.card < Fintype.card V) :
    ∃ x ∈ S, ∃ y ∉ S, T.Adj x y := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS_ne
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∉ S := by
    by_contra! hall; rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hS_lt
    exact lt_irrefl _ hS_lt
  obtain ⟨w⟩ := hT v₀ u₀
  have hstep : ∀ {a b : V} (p : T.Walk a b), a ∈ S → b ∉ S → ∃ x ∈ S, ∃ y ∉ S, T.Adj x y := by
    intro a b p; induction p with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons a c _ hadj p ih =>
      intro ha hb; by_cases hc : c ∈ S <;> [exact ih hc hb; exact ⟨a, ha, c, hc, hadj⟩]
  exact hstep w hv₀ hu₀

/-- Specification of `computeDFSTourBits`: on any tree `decodeBitMatrixGraph n adjBits` with
`2 ≤ n` and root `r : Fin n`, `computeDFSTourBits n adjBits r.1` decodes via `natArrayRead` to a
valid `DFSTour` of length `2 * (n - 1)` starting at `r`. -/
theorem computeDFSTour_spec {n : ℕ} {adjBits : List Bool} (hn : 2 ≤ n)
    (hT : (decodeBitMatrixGraph n adjBits).IsTree) (r : Fin n) :
    ∃ tour : DFSTour (decodeBitMatrixGraph n adjBits) (2 * (n - 1)),
      (∀ i : Fin (2 * (n - 1)),
        (tour.vertex i).1 = natArrayRead (computeDFSTourBits n adjBits r.1) n i.1) ∧
      tour.vertex ⟨0, by omega⟩ = r := by
  classical
  let T := decodeBitMatrixGraph n adjBits; let N := 2 * (n - 1); let W := n * n
  have hn_pos : 0 < n := by omega
  have hGrow : ∀ m ≤ n - 1,
      ∃ (V D : List Bool) (S : Finset (Fin n)) (L : List (Fin n × Fin n)),
        iterUnary dfsStep dfsInit ((n, adjBits), r.1) m = V ++ D ∧
        V.length = n ∧ (∀ v : Fin n, V.getD v.1 false = decide (v ∈ S)) ∧ D.length = N * W ∧
        (∀ j : Fin L.length, natArrayRead D W j.1 = (L.get j).1.1 * n + (L.get j).2.1) ∧
        r ∈ S ∧ S.card = m + 1 ∧ (∀ u ∈ S, ∀ v ∈ S, ∃ p : T.Walk u v, ∀ x ∈ p.support, x ∈ S) ∧
        L.length = 2 * m ∧ L.Nodup ∧ (∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ T.Adj p.1 p.2) ∧
        (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → (u, v) ∈ L) ∧ (∀ p ∈ L.head?, p.1 = r) ∧
        (∀ p ∈ L.getLast?, p.2 = r) ∧ List.IsChain (fun p₁ p₂ : Fin n × Fin n ↦ p₁.2 = p₂.1) L := by
    intro m hm; induction m with
    | zero =>
      refine ⟨(List.range n).map (fun v ↦ decide (v = r.1)), List.replicate (N * W) false, {r}, [],
        by simp [iterUnary_zero, dfsInit, N, W], by simp, fun v ↦ ?_, by simp, fun j ↦ Fin.elim0 j,
        Finset.mem_singleton_self r, by simp, ?_, by simp, List.nodup_nil, by simp, ?_, by simp,
        by simp, List.IsChain.nil⟩
      · rw [List.getD_eq_getElem _ _ (by simp [v.2])]; simp [Fin.ext_iff]
      · intro u hu v hv; rw [Finset.mem_singleton] at hu hv; subst hu hv; exact ⟨Walk.nil, by simp⟩
      · intro u hu v hv hadj; rw [Finset.mem_singleton] at hu hv; subst hu hv
        exact (hadj.ne rfl).elim
    | succ m ih =>
      obtain ⟨V₀, D₀, S', L', hst₀, hV₀_len, hV₀_get, hD₀_len, hD₀_read, hrS', hcard', hconn',
        hlen', hnodup', hmemS', hall', hhead', hlast', hchain'⟩ := ih (by omega)
      obtain ⟨w', hw'S', u', hu'_not, hadj_w'u'⟩ :=
        exists_adj_outside hT.connected ⟨r, hrS'⟩ (by rw [Fintype.card_fin]; omega)
      let Qedge : ℕ → Bool := fun idx ↦
        V₀.getD (idx / n) false && !(V₀.getD (idx % n) false) &&
          bitMatrixAdjBool n adjBits (idx / n) (idx % n)
      have hex_edge : ∃ idx < W, Qedge idx = true := by
        obtain ⟨hlt, hdiv, hmod⟩ := fin_pair_idx_props w' u'
        refine ⟨w'.1 * n + u'.1, hlt, ?_⟩; dsimp only [Qedge]; rw [hdiv, hmod, hV₀_get, hV₀_get]
        simp [hw'S', hu'_not, (bitMatrixAdjBool_fin_eq_true_iff adjBits w' u').mpr hadj_w'u']
      obtain ⟨hp_lt, hp_true, _⟩ := firstTrueLt_spec hex_edge
      let pairIdx := firstTrueLt W Qedge
      let w₀ : Fin n := ⟨pairIdx / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hp_lt⟩
      let u : Fin n := ⟨pairIdx % n, Nat.mod_lt pairIdx hn_pos⟩
      have hp' : Qedge pairIdx = true := hp_true; dsimp only [Qedge] at hp'
      rw [show pairIdx / n = w₀.1 from rfl, show pairIdx % n = u.1 from rfl,
        hV₀_get, hV₀_get] at hp'
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        bitMatrixAdjBool_fin_eq_true_iff] at hp'
      rcases hp' with ⟨⟨hw₀S', hu_not_S'⟩, hadj_w₀u⟩
      have hadj_uw₀ : T.Adj u w₀ := hadj_w₀u.symm; have huw₀ : u ≠ w₀ := hadj_uw₀.ne
      have h_uniq : ∀ z ∈ S', T.Adj u z → z = w₀ := fun z hzS' hadj_uz ↦ by
        obtain ⟨pz, hp_S'⟩ := hconn' z hzS' w₀ hw₀S'
        have hu_nq : u ∉ pz.toPath.1.support := fun hq ↦
          hu_not_S' (hp_S' u (Walk.support_toPath_subset_support pz hq))
        have hp1 : (Walk.cons hadj_uz pz.toPath.1).IsPath := Walk.IsPath.cons pz.toPath.2 hu_nq
        have hp2 : (Walk.cons hadj_uw₀ Walk.nil).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [huw₀])
        simpa using congrArg Walk.snd ((hT.existsUnique_path u w₀).unique hp1 hp2)
      let S : Finset (Fin n) := insert u S'
      have hrS : r ∈ S := Finset.mem_insert_of_mem hrS'
      have huS : u ∈ S := Finset.mem_insert_self u S'
      have hw₀S : w₀ ∈ S := Finset.mem_insert_of_mem hw₀S'
      have hcard : S.card = (m + 1) + 1 := by rw [Finset.card_insert_of_notMem hu_not_S', hcard']
      have hconn : ∀ a ∈ S, ∀ b ∈ S, ∃ p : T.Walk a b, ∀ x ∈ p.support, x ∈ S := by
        intro a ha b hb
        have step_w₀ (x : Fin n) (hx : x ∈ S) : ∃ p : T.Walk x w₀, ∀ z ∈ p.support, z ∈ S := by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · refine ⟨Walk.cons hadj_uw₀ Walk.nil, fun z hz ↦ ?_⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hz; rcases hz with rfl | rfl <;> [exact huS; exact hw₀S]
          · obtain ⟨p, hp⟩ := hconn' x hx' w₀ hw₀S'
            exact ⟨p, fun z hz ↦ Finset.mem_insert_of_mem (hp z hz)⟩
        obtain ⟨pa, hpa⟩ := step_w₀ a ha; obtain ⟨pb, hpb⟩ := step_w₀ b hb
        refine ⟨pa.append pb.reverse, fun z hz ↦ ?_⟩; rw [Walk.support_append] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hpa z h1
        · have h2' := List.mem_of_mem_tail h2
          rw [Walk.support_reverse, List.mem_reverse] at h2'; exact hpb z h2'
      let V := V₀.set u.1 true
      have hV_len : V.length = n := by simp [V, hV₀_len]
      have hV_get : ∀ v : Fin n, V.getD v.1 false = decide (v ∈ S) := fun v ↦ by
        rw [List.getD_eq_getElem _ _ (by omega : v.1 < V.length), List.getElem_set]
        by_cases hvu : u.1 = v.1
        · have hveq : v = u := Fin.ext hvu.symm; subst hveq; simp [huS]
        · have hv_ne : v ≠ u := fun h ↦ hvu (congrArg Fin.val h).symm
          simp only [hvu, ↓reduceIte, ← List.getD_eq_getElem V₀ false (by omega : v.1 < V₀.length),
            hV₀_get v, S, Finset.mem_insert, hv_ne, false_or]
      let k := firstTrueLt (2 * m) fun j ↦ decide ((natArrayRead D₀ W j) % n = w₀.1)
      let ins := if decide (m = 0) then 0 else k + 1
      have hm_pos_spec : m ≠ 0 → ∃ hk_lt : k < 2 * m,
          (L'.get ⟨k, by omega⟩).2 = w₀ := fun hm0 ↦ by
        have hL'_pos : 0 < L'.length := by omega
        have hL'_ne : L' ≠ [] := List.length_pos_iff_ne_nil.mp hL'_pos
        have hex_idx : ∃ k' : Fin L'.length, (L'.get k').2 = w₀ := by
          by_cases hw₀r : w₀ = r
          · refine ⟨⟨L'.length - 1, Nat.sub_lt hL'_pos Nat.one_pos⟩, ?_⟩
            have hg : L'.get ⟨L'.length - 1, Nat.sub_lt hL'_pos Nat.one_pos⟩ =
                L'.getLast hL'_ne := by rw [List.getLast_eq_getElem]; rfl
            rw [hg, hlast' _ (List.getLast?_eq_some_getLast hL'_ne), hw₀r]
          · obtain ⟨pw, hpw⟩ := hconn' w₀ hw₀S' r hrS'
            have hp_ne : ¬ pw.Nil := Walk.not_nil_of_ne hw₀r
            have hprev_S' := hpw _ (List.mem_of_mem_tail (Walk.snd_mem_tail_support hp_ne))
            rcases List.mem_iff_get.mp (hall' _ hprev_S' w₀ hw₀S' (pw.adj_snd hp_ne).symm)
              with ⟨k', hk'⟩
            exact ⟨k', by rw [hk']⟩
        rcases hex_idx with ⟨k', hk'⟩
        have hex_k : ∃ j < 2 * m, decide ((natArrayRead D₀ W j) % n = w₀.1) = true := by
          refine ⟨k'.1, by omega, decide_eq_true ?_⟩
          rw [hD₀_read k', (fin_pair_idx_props (L'.get k').1 (L'.get k').2).2.2, hk']
        obtain ⟨hk_lt, hk_true, _⟩ := firstTrueLt_spec hex_k
        refine ⟨hk_lt, Fin.ext ?_⟩
        have hd : (natArrayRead D₀ W k) % n = w₀.1 := of_decide_eq_true hk_true
        rwa [hD₀_read ⟨k, by omega⟩, (fin_pair_idx_props _ _).2.2] at hd
      have hins_le : ins ≤ L'.length := by
        by_cases hm0 : m = 0
        · simp [ins, hm0]
        · obtain ⟨hk_lt, _⟩ := hm_pos_spec hm0
          simp only [ins, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]; omega
      let L₁ := L'.take ins; let L₂ := L'.drop ins
      have hL'_split : L₁ ++ L₂ = L' := List.take_append_drop ins L'
      have hL₁_len : L₁.length = ins := by simp [L₁, hins_le]
      let detour : List (Fin n × Fin n) := [(w₀, u), (u, w₀)]
      let L := L₁ ++ detour ++ L₂
      have hL_len : L.length = 2 * (m + 1) := by
        have hsum : L₁.length + L₂.length = L'.length := by rw [← List.length_append, hL'_split]
        simp only [L, detour, List.length_append, List.length_cons, List.length_nil]; omega
      let cellFn : ℕ → ℕ := fun j ↦
        if decide (j < ins) then natArrayRead D₀ W j
        else if decide (j = ins) then w₀.1 * n + u.1
        else if decide (j = ins + 1) then u.1 * n + w₀.1 else natArrayRead D₀ W (j - 2)
      let D := (List.range N).flatMap fun j ↦ natCellEncode W (cellFn j)
      have hst_succ : iterUnary dfsStep dfsInit ((n, adjBits), r.1) (m + 1) = V ++ D := by
        rw [iterUnary_succ, hst₀]; dsimp only [dfsStep]
        have hsV : sliceBool 0 n (V₀ ++ D₀) = V₀ := by
          simpa [hV₀_len] using sliceBool_mid ([] : List Bool) V₀ D₀
        have hsD : sliceBool n (N * W) (V₀ ++ D₀) = D₀ := by
          simpa [hV₀_len, hD₀_len] using sliceBool_mid V₀ D₀ ([] : List Bool)
        rw [hsV, hsD]; rfl
      have hends : (∀ p ∈ L.head?, p.1 = r) ∧ (∀ p ∈ L.getLast?, p.2 = r) ∧
          List.IsChain (fun p₁ p₂ : Fin n × Fin n ↦ p₁.2 = p₂.1) L := by
        by_cases hm0 : m = 0
        · subst hm0
          have hS' : S' = {r} := by
            rcases Finset.card_eq_one.mp hcard' with ⟨x, hx⟩
            rw [hx, Finset.mem_singleton] at hrS'; subst hrS'; exact hx
          have hw₀r : w₀ = r := by simpa [hS'] using hw₀S'
          have hL'_nil : L' = [] := List.length_eq_zero_iff.mp (by omega)
          have hL_eq : L = [(r, u), (u, r)] := by simp [L, L₁, L₂, detour, ins, hL'_nil, hw₀r]
          simp [hL_eq]
        · obtain ⟨hk_lt, hk⟩ := hm_pos_spec hm0
          have hins_eq : ins = k + 1 := by simp [ins, hm0]
          have hL₁_ne : L₁ ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
          have hL₁_last : (L₁.getLast hL₁_ne).2 = w₀ := by
            have h1 : L₁.getLast hL₁_ne = L'.get ⟨k, by omega⟩ := by
              rw [List.getLast_eq_getElem, List.get_eq_getElem]; dsimp only [L₁]
              rw [List.getElem_take]; congr 1; simp only [List.length_take, hins_eq]; omega
            rw [h1, hk]
          refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, ?_⟩
          · have hhead_eq : L.head? = L'.head? := by
              simp [L, List.append_assoc, List.head?_append_of_ne_nil L₁ hL₁_ne, ← hL'_split]
            exact hhead' p (hhead_eq ▸ hp)
          · by_cases hL₂_nil : L₂ = []
            · have hL'_pos : 0 < L'.length := by omega
              have hL'_ne : L' ≠ [] := List.length_pos_iff_ne_nil.mp hL'_pos
              have hk_last : k = L'.length - 1 := by
                have := List.drop_eq_nil_iff.mp hL₂_nil; omega
              have hkf : (⟨k, by omega⟩ : Fin L'.length) =
                  ⟨L'.length - 1, Nat.sub_lt hL'_pos Nat.one_pos⟩ := Fin.ext hk_last
              have hw₀r : w₀ = r := by
                rw [← hk, hkf, ← hlast' _ (List.getLast?_eq_some_getLast hL'_ne),
                  List.getLast_eq_getElem]; rfl
              have hp_eq : (u, w₀) = p := by simpa [L, detour, hL₂_nil] using hp
              exact hp_eq ▸ hw₀r
            · have hlast_L : L.getLast? = L₂.getLast? :=
                List.getLast?_append_of_ne_nil (L₁ ++ detour) hL₂_nil
              have hlast_L' : L'.getLast? = L₂.getLast? :=
                hL'_split ▸ List.getLast?_append_of_ne_nil L₁ hL₂_nil
              exact hlast' p (hlast_L' ▸ hlast_L ▸ hp)
          · rw [← hL'_split] at hchain'
            have hL₁_det : List.IsChain (fun p₁ p₂ : Fin n × Fin n ↦ p₁.2 = p₂.1)
                (L₁ ++ detour) := by
              rw [List.isChain_append]
              refine ⟨hchain'.left_of_append, by simp [detour], fun x hx y hy ↦ ?_⟩
              rw [List.getLast?_eq_some_getLast hL₁_ne, Option.mem_def, Option.some.injEq] at hx
              simp only [detour, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              subst hx hy; exact hL₁_last
            rw [List.isChain_append]; refine ⟨hL₁_det, hchain'.right_of_append, fun x hx y hy ↦ ?_⟩
            have hx_eq : x = (u, w₀) := (by simpa [detour] using hx : (u, w₀) = x).symm
            subst hx_eq; rw [List.isChain_append] at hchain'
            exact hL₁_last ▸ hchain'.2.2 _ (List.getLast?_eq_some_getLast hL₁_ne) y hy
      refine ⟨V, D, S, L, hst_succ, hV_len, hV_get,
        length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _, ?_,
        hrS, hcard, hconn, hL_len, ?_, ?_, ?_, hends.1, hends.2.1, hends.2.2⟩
      · intro j
        rw [natArrayRead_flatMap_range_natCellEncode N W cellFn (by dsimp [N]; omega)]
        dsimp only [cellFn]
        by_cases hj1 : j.1 < ins
        · have hjL' : j.1 < L'.length := lt_of_lt_of_le hj1 hins_le
          have hget : L.get j = L'.get ⟨j.1, hjL'⟩ := by
            simp only [L, List.get_eq_getElem]
            rw [List.getElem_append_left (by simp [detour, hL₁_len]; omega),
              List.getElem_append_left (by omega), List.getElem_take]
          simp only [decide_eq_true hj1, ↓reduceIte]
          rw [hD₀_read ⟨j.1, hjL'⟩, hget, show W = n * n from rfl,
            min_eq_left (Nat.le_of_lt (fin_pair_idx_props _ _).1)]
        · simp only [decide_eq_false hj1, Bool.false_eq_true, ↓reduceIte]
          by_cases hj2 : j.1 = ins
          · have hget : L.get j = (w₀, u) := by
              simp only [L, detour, List.get_eq_getElem]
              rw [List.getElem_append_left (by simp [hL₁_len, hj2]),
                List.getElem_append_right (by omega)]; simp [hL₁_len, hj2]
            simp only [decide_eq_true hj2, ↓reduceIte, hget]
            rw [show W = n * n from rfl, min_eq_left (Nat.le_of_lt (fin_pair_idx_props w₀ u).1)]
          · simp only [decide_eq_false hj2, Bool.false_eq_true, ↓reduceIte]
            by_cases hj3 : j.1 = ins + 1
            · have hget : L.get j = (u, w₀) := by
                simp only [L, detour, List.get_eq_getElem]
                rw [List.getElem_append_left (by simp [hL₁_len, hj3]),
                  List.getElem_append_right (by omega)]; simp [hL₁_len, hj3]
              simp only [decide_eq_true hj3, ↓reduceIte, hget]
              rw [show W = n * n from rfl, min_eq_left (Nat.le_of_lt (fin_pair_idx_props u w₀).1)]
            · have hj2_lt : j.1 - 2 < L'.length := by omega
              have hget : L.get j = L'.get ⟨j.1 - 2, hj2_lt⟩ := by
                simp only [L, detour, List.get_eq_getElem]
                rw [List.getElem_append_right (by simp [hL₁_len]; omega)]
                simp only [List.length_append, hL₁_len, List.length_cons, List.length_nil]
                rw [List.getElem_drop]; congr 1; omega
              simp only [decide_eq_false hj3, Bool.false_eq_true, ↓reduceIte]
              rw [hD₀_read ⟨j.1 - 2, hj2_lt⟩, hget, show W = n * n from rfl,
                min_eq_left (Nat.le_of_lt (fin_pair_idx_props _ _).1)]
      · have hperm : (L₁ ++ detour ++ L₂).Perm (detour ++ (L₁ ++ L₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm.append_right L₂).trans (by simp [List.append_assoc])
        rw [hperm.nodup_iff, hL'_split, List.nodup_append]
        refine ⟨by simp [detour, huw₀.symm], hnodup', fun x hx y hy hxy ↦ ?_⟩
        subst hxy; simp only [detour, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;>
          [exact hu_not_S' (hmemS' _ hy).2.1; exact hu_not_S' (hmemS' _ hy).1]
      · intro p hp
        simp only [L, detour, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (hp₁ | (rfl | rfl)) | hp₂
        · rcases hmemS' p (hL'_split ▸ List.mem_append_left L₂ hp₁) with ⟨h1, h2, h3⟩
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
        · exact ⟨hw₀S, huS, hadj_w₀u⟩
        · exact ⟨huS, hw₀S, hadj_uw₀⟩
        · rcases hmemS' p (hL'_split ▸ List.mem_append_right L₁ hp₂) with ⟨h1, h2, h3⟩
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
      · intro a ha b hb hadj
        simp only [L, detour, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hadj.ne rfl).elim
        · have hb_eq := h_uniq b hb' hadj; subst hb_eq; exact Or.inl (Or.inr (Or.inr rfl))
        · have ha_eq := h_uniq a ha' hadj.symm; subst ha_eq; exact Or.inl (Or.inr (Or.inl rfl))
        · rcases List.mem_append.mp (hL'_split.symm ▸ hall' a ha' b hb' hadj) with h1 | h2 <;>
            [exact Or.inl (Or.inl h1); exact Or.inr h2]
  obtain ⟨V, D, S, L, hst, hV_len, _, hD_len, hD_read, _, hScard, _, hlen, hnodup, hmem, hall,
    hhead, hlast, hchain⟩ := hGrow (n - 1) le_rfl
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hL_ne : L ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  let getStep (i : Fin N) : Fin n × Fin n := L.get ⟨i.1, by omega⟩
  have hnext_fst : ∀ i : Fin N, (getStep i).2 = (getStep (nextState i)).1 := fun i ↦ by
    by_cases hlast_i : i.1 + 1 < N
    · simpa [getStep, Nat.mod_eq_of_lt hlast_i] using List.IsChain.getElem hchain i.1 (by omega)
    · have hi_eq : i.1 = L.length - 1 := by omega
      have hmod : (i.1 + 1) % N = 0 := by rw [show i.1 + 1 = N by omega, Nat.mod_self]
      have hg1 : getStep i = L.getLast hL_ne := by
        dsimp [getStep]; rw [List.getLast_eq_getElem]; simp [hi_eq]
      have hg2 : getStep (nextState i) = L.head hL_ne := by
        dsimp [getStep]; rw [List.head_eq_getElem]; simp [hmod]
      exact (hg1 ▸ hlast _ (List.getLast?_eq_some_getLast hL_ne)).trans
        (hg2 ▸ hhead _ (List.head?_eq_some_head hL_ne)).symm
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let tour : DFSTour T N := {
    pos := hN_pos
    vertex := fun i ↦ (getStep i).1
    adj_next := fun i ↦ by rw [← hnext_fst i]; exact (hmem (getStep i) (List.get_mem L _)).2.2
    surjective := fun v ↦ by
      obtain ⟨u, huv⟩ : ∃ u : Fin n, u ≠ v := exists_ne v
      obtain ⟨p⟩ := hT.connected v u
      have hp : ¬ p.Nil := Walk.not_nil_of_ne huv.symm
      rcases List.mem_iff_get.mp (hall v (hS_univ ▸ Finset.mem_univ v) p.snd
        (hS_univ ▸ Finset.mem_univ _) (p.adj_snd hp)) with ⟨k, hk⟩
      exact ⟨⟨k.1, by omega⟩, by change (L.get k).1 = v; rw [hk]⟩
    card_filter_edge_le_two := fun e ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        let Se := @Finset.filter (Fin N)
          (fun i : Fin N ↦ s((getStep i).1, (getStep (nextState i)).1) = s(u, v))
          (Classical.decPred _) Finset.univ
        have hinj : Function.Injective getStep := fun i₁ i₂ h ↦ by
          ext; exact Fin.mk.inj_iff.mp ((List.Nodup.get_inj_iff hnodup).mp h)
        rw [← Finset.card_image_of_injective Se hinj]
        refine le_trans (Finset.card_le_card fun p hp ↦ ?_) (Finset.card_insert_le (u, v) {(v, u)})
        rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        simp only [Se, Finset.mem_filter, Finset.mem_univ, true_and, ← hnext_fst i,
          Sym2.eq_iff] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [exact Or.inl (Prod.ext h1 h2); exact Or.inr (Prod.ext h1 h2)]
  }
  refine ⟨tour, fun i ↦ ?_, ?_⟩
  · have hsliceD : sliceBool n (N * W) (iterUnary dfsStep dfsInit ((n, adjBits), r.1) (n - 1)) =
        D := by rw [hst]; simpa [hV_len, hD_len] using sliceBool_mid V D ([] : List Bool)
    dsimp only [computeDFSTourBits, tour, getStep, N, W] at hsliceD ⊢
    rw [hsliceD, natArrayRead_flatMap_range_natCellEncode (2 * (n - 1)) n _ i.2,
      hD_read ⟨i.1, by omega⟩, (fin_pair_idx_props _ _).2.1,
      min_eq_left (Nat.le_of_lt (L.get ⟨i.1, by omega⟩).1.2)]
  · dsimp only [tour, getStep]
    have hg : L.get ⟨0, by omega⟩ = L.head hL_ne := by rw [List.head_eq_getElem]; rfl
    rw [hg]; exact hhead _ (List.head?_eq_some_head hL_ne)

/-! ### 3. Polynomial-Time Foremost Temporal Walk and `minDelta` -/

private abbrev ForemostInput : Type := (((FinTemporalGraph × ℕ) × ℕ) × ℕ) × ℕ
private def fGraph (q : ForemostInput) : FinTemporalGraph := q.1.1.1.1
private def fStart (q : ForemostInput) : ℕ := q.1.1.1.2
private def fLen (q : ForemostInput) : ℕ := q.1.1.2
private def fSrc (q : ForemostInput) : ℕ := q.1.2
private def fDst (q : ForemostInput) : ℕ := q.2

private def foremostDPInit (q : ForemostInput) : List Bool :=
  let n := (fGraph q).1
  (List.range n).map (fun v ↦ decide (v = fSrc q)) ++
    List.replicate (n * n) false ++ List.replicate (n * fLen q) false

private noncomputable def foremostDPTripleStep (I : FinTemporalGraph) (start len s : ℕ)
    (R P A : List Bool) : List Bool × List Bool × List Bool :=
  let n := I.1
  let canReach : ℕ → Bool := fun y ↦
    (List.range n).any fun x ↦ R.getD x false && temporalAdjBool I (start + s) x y
  let newly : ℕ → Bool := fun y ↦ !(R.getD y false) && canReach y
  let pickX : ℕ → ℕ := fun y ↦
    firstTrueLt n fun x ↦ R.getD x false && temporalAdjBool I (start + s) x y
  ((List.range n).map fun y ↦ R.getD y false || canReach y,
   (List.range n).flatMap fun y ↦ natCellEncode n (if newly y then pickX y else natArrayRead P n y),
   (List.range n).flatMap fun y ↦ natCellEncode len (if newly y then s else natArrayRead A len y))

private noncomputable def foremostDPStep (st : (ForemostInput × ℕ) × List Bool) : List Bool :=
  let q := st.1.1; let I := fGraph q; let n := I.1; let len := fLen q
  let res := foremostDPTripleStep I (fStart q) len st.1.2 (sliceBool 0 n st.2)
    (sliceBool n (n * n) st.2) (sliceBool (n + n * n) (n * len) st.2)
  res.1 ++ res.2.1 ++ res.2.2

private noncomputable def foremostDPFinal (q : ForemostInput) : List Bool :=
  iterUnary foremostDPStep foremostDPInit q (fLen q)
private lemma length_iterUnary_foremostDPStep (q : ForemostInput) (s : ℕ) :
    (iterUnary foremostDPStep foremostDPInit q s).length =
      (fGraph q).1 + (fGraph q).1 * (fGraph q).1 + (fGraph q).1 * fLen q := by
  cases s with
  | zero => simp [iterUnary_zero, foremostDPInit]; omega
  | succ s =>
    rw [iterUnary_succ]; dsimp only [foremostDPStep, foremostDPTripleStep]
    rw [List.length_append, List.length_append, List.length_map, List.length_range,
      length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _,
      length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _]

/-- Boolean reachability test for a temporal walk from `src` to `dst` in `I.2.window start len`. -/
noncomputable def foremostSuccessBool (I : FinTemporalGraph) (start len src dst : ℕ) : Bool :=
  let finalReached := sliceBool 0 I.1 (foremostDPFinal ((((I, start), len), src), dst))
  decide (src < I.1) && decide (dst < I.1) && decide (start + len ≤ I.2.lifetime) &&
    finalReached.getD dst false

private abbrev BackInput : Type := ForemostInput × (List Bool × List Bool)

private def backInit (b : BackInput) : List Bool :=
  let n := (fGraph b.1).1; let dst := fDst b.1
  natCellEncode n dst ++ natCellEncode (fLen b.1) 0 ++ natCellEncode n dst ++ []

private def backStep (st : (BackInput × ℕ) × List Bool) : List Bool :=
  let q := st.1.1.1; let I := fGraph q; let start := fStart q; let len := fLen q
  let src := fSrc q; let P := st.1.1.2.1; let A := st.1.1.2.2
  let n := I.1; let L := I.2.lifetime
  let currV := natArrayRead (sliceBool 0 n st.2) n 0
  let wLen := natArrayRead (sliceBool n len st.2) len 0
  let Vbits := sliceBool (n + len) ((wLen + 1) * n) st.2
  let Tbits := sliceBool (n + len + (wLen + 1) * n) (wLen * L) st.2
  if decide (currV ≠ src) && decide (wLen < len) then
    let pv := natArrayRead P n currV; let ts := start + natArrayRead A len currV
    natCellEncode n pv ++ natCellEncode len (wLen + 1) ++
      (natCellEncode n pv ++ Vbits) ++ (natCellEncode L ts ++ Tbits)
  else natCellEncode n currV ++ natCellEncode len wLen ++ Vbits ++ Tbits

private noncomputable def foremostBackFinal (q : ForemostInput) : List Bool :=
  let n := (fGraph q).1; let len := fLen q; let dp := foremostDPFinal q
  iterUnary backStep backInit (q, (sliceBool n (n * n) dp, sliceBool (n + n * n) (n * len) dp)) len
private lemma length_iterUnary_backStep_le (b : BackInput) (j : ℕ) :
    (iterUnary backStep backInit b j).length ≤
      (fGraph b.1).1 + fLen b.1 + (fLen b.1 + 1) * (fGraph b.1).1 +
        fLen b.1 * (fGraph b.1).2.lifetime := by
  cases j with
  | zero =>
    simp only [iterUnary_zero, backInit, List.append_nil, List.length_append, length_natCellEncode]
    have h1 : (fGraph b.1).1 ≤ (fLen b.1 + 1) * (fGraph b.1).1 := by
      rw [Nat.add_one_mul]; exact Nat.le_add_left _ _
    omega
  | succ j =>
    rw [iterUnary_succ]; dsimp only [backStep]
    set wLen := natArrayRead
      (sliceBool (fGraph b.1).1 (fLen b.1) (iterUnary backStep backInit b j)) (fLen b.1) 0
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, length_natCellEncode,
        length_sliceBool] at hcond ⊢
      have h1 : (fGraph b.1).1 + (wLen + 1) * (fGraph b.1).1 ≤
          (fLen b.1 + 1) * (fGraph b.1).1 := by
        rw [Nat.add_comm (fGraph b.1).1, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : (fGraph b.1).2.lifetime + wLen * (fGraph b.1).2.lifetime ≤
          fLen b.1 * (fGraph b.1).2.lifetime := by
        rw [Nat.add_comm (fGraph b.1).2.lifetime, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hcond.2
      omega
    · have hw : wLen ≤ fLen b.1 := natArrayRead_le _ _ _
      simp only [List.length_append, length_natCellEncode, length_sliceBool]
      have h1 : (wLen + 1) * (fGraph b.1).1 ≤ (fLen b.1 + 1) * (fGraph b.1).1 :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.mul_le_mul_right (fGraph b.1).2.lifetime hw
      omega
private lemma backStep_apply (I : FinTemporalGraph) (start len src dst : ℕ)
    (P A : List Bool) (j : ℕ) (st : List Bool) :
    backStep (((((((I, start), len), src), dst), (P, A)), j), st) =
      let n := I.1; let L := I.2.lifetime
      let currV := natArrayRead (sliceBool 0 n st) n 0
      let wLen := natArrayRead (sliceBool n len st) len 0
      let Vbits := sliceBool (n + len) ((wLen + 1) * n) st
      let Tbits := sliceBool (n + len + (wLen + 1) * n) (wLen * L) st
      if decide (currV ≠ src) && decide (wLen < len) then
        let pv := natArrayRead P n currV; let ts := start + natArrayRead A len currV
        natCellEncode n pv ++ natCellEncode len (wLen + 1) ++
          (natCellEncode n pv ++ Vbits) ++ (natCellEncode L ts ++ Tbits)
      else natCellEncode n currV ++ natCellEncode len wLen ++ Vbits ++ Tbits := rfl

/-- Reconstructed step length of the foremost temporal walk on `I.2.window start len`. -/
noncomputable def foremostWalkLen (I : FinTemporalGraph) (start len src dst : ℕ) : ℕ :=
  natArrayRead (sliceBool I.1 len (foremostBackFinal ((((I, start), len), src), dst))) len 0

/-- Reconstructed encoded vertex bit-array (`walkVertexBits`) of the foremost temporal walk. -/
noncomputable def foremostWalkVertBits (I : FinTemporalGraph) (start len src dst : ℕ) : List Bool :=
  let st := foremostBackFinal ((((I, start), len), src), dst)
  sliceBool (I.1 + len) ((natArrayRead (sliceBool I.1 len st) len 0 + 1) * I.1) st

/-- Reconstructed encoded timestamp bit-array (`walkTimeBits`) of the foremost temporal walk. -/
noncomputable def foremostWalkTimeBits (I : FinTemporalGraph) (start len src dst : ℕ) : List Bool :=
  let st := foremostBackFinal ((((I, start), len), src), dst)
  let wLen := natArrayRead (sliceBool I.1 len st) len 0
  sliceBool (I.1 + len + (wLen + 1) * I.1) (wLen * I.2.lifetime) st

private noncomputable abbrev encForemost :=
  encodeProdList (encodeProdList (encodeProdList (encodeProdList encodeFinTemporalGraph unaryUnit)
    unaryUnit) unaryUnit) unaryUnit
private lemma pfGraph : ComputableInPolyTime encForemost encodeFinTemporalGraph fGraph :=
  (((pfst.comp pfst).comp pfst).comp pfst).of_eq fun _ ↦ rfl
private lemma pfN : ComputableInPolyTime encForemost unaryUnit (fun q ↦ (fGraph q).1) :=
  (pfGraph.comp computableInPolyTime_numVerts).of_eq fun q ↦ numVerts_def (fGraph q)
private lemma pfL : ComputableInPolyTime encForemost unaryUnit (fun q ↦ (fGraph q).2.lifetime) :=
  (pfGraph.comp computableInPolyTime_lifetime).of_eq fun q ↦ lifetime_def (fGraph q)
private lemma pfStart : ComputableInPolyTime encForemost unaryUnit fStart :=
  (((pfst.comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma pfLen : ComputableInPolyTime encForemost unaryUnit fLen :=
  ((pfst.comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma pfSrc : ComputableInPolyTime encForemost unaryUnit fSrc :=
  (pfst.comp psnd).of_eq fun _ ↦ rfl
private lemma pfDst : ComputableInPolyTime encForemost unaryUnit fDst :=
  psnd.of_eq fun _ ↦ rfl
private lemma poly_foremostDPFinal : ComputableInPolyTime encForemost PBool foremostDPFinal := by
  have hnn0 := pmul pfN pfN; have hnl0 := pmul pfN pfLen
  have hfalse := pconst encForemost encodeBool false
  have hinit : ComputableInPolyTime encForemost PBool foremostDPInit :=
    papp (papp (pfN.build_bool_list (peq psnd (pfst.comp pfSrc))) (prep hnn0 hfalse))
      (prep hnl0 hfalse)
  let encS := encodeProdList (encodeProdList encForemost unaryUnit) PBool
  have hqS : ComputableInPolyTime encS encForemost (fun s ↦ s.1.1) := pfst.comp pfst
  have hnS := hqS.comp pfN; have hlenS := hqS.comp pfLen
  have hnnS := hqS.comp hnn0; have hnlS := hqS.comp hnl0
  have hsS : ComputableInPolyTime encS unaryUnit (fun s ↦ s.1.2) := pfst.comp psnd
  have hRS := poly_sliceBool (pconst encS unaryUnit 0) hnS psnd
  have hPS := poly_sliceBool hnS hnnS psnd
  have hAS := poly_sliceBool (padd hnS hnnS) hnlS psnd
  have htsS := padd (hqS.comp pfStart) hsS
  let encY := encodeProdList encS unaryUnit
  have hnY : ComputableInPolyTime encY unaryUnit (fun r ↦ (fGraph r.1.1.1).1) := pfst.comp hnS
  have hpredXY : ComputableInPolyTime (encodeProdList encY unaryUnit) encodeBool
      (fun z ↦ (sliceBool 0 (fGraph z.1.1.1.1).1 z.1.1.2).getD z.2 false &&
        temporalAdjBool (fGraph z.1.1.1.1) (fStart z.1.1.1.1 + z.1.1.1.2) z.2 z.1.2) :=
    (pgetD ((pfst.comp pfst).comp hRS) psnd).and
      (computableInPolyTime_temporalAdjBool_of ((pfst.comp pfst).comp (hqS.comp pfGraph))
        ((pfst.comp pfst).comp htsS) psnd (pfst.comp psnd))
  have hcanY := hnY.exists_lt hpredXY
  have hryY := pgetD (pfst.comp hRS) psnd; have hnewY := hryY.not.and hcanY
  have hP'S := hnS.build_flatMap_bool <| computableInPolyTime_natCellEncode_of hnY
    (ComputableInPolyTime.ite hnewY
      (pfirst (fun r x ↦ (sliceBool 0 (fGraph r.1.1.1).1 r.1.2).getD x false &&
        temporalAdjBool (fGraph r.1.1.1) (fStart r.1.1.1 + r.1.1.2) x r.2) hnY hpredXY)
      (computableInPolyTime_natArrayRead_of (pfst.comp hPS) hnY psnd))
  have hA'S := hnS.build_flatMap_bool <| computableInPolyTime_natCellEncode_of (pfst.comp hlenS)
    (ComputableInPolyTime.ite hnewY (pfst.comp hsS)
      (computableInPolyTime_natArrayRead_of (pfst.comp hAS) (pfst.comp hlenS) psnd))
  have hstep : ComputableInPolyTime encS PBool foremostDPStep :=
    (papp (papp (hnS.build_bool_list (hryY.or hcanY)) hP'S) hA'S).of_eq fun _ ↦ rfl
  let S : Polynomial ℕ := Polynomial.X + Polynomial.C 2 * (Polynomial.X * Polynomial.X)
  refine pfLen.iterate_unary hinit hstep S fun q _ _ ↦ ?_
  rw [length_iterUnary_foremostDPStep]
  have hn_le : (fGraph q).1 ≤ (encForemost q).length := by
    simp [encForemost, fGraph, encodeFinTemporalGraph_def]; omega
  have hl_le : fLen q ≤ (encForemost q).length := by simp [encForemost, fLen]; omega
  have h1 := Nat.mul_le_mul hn_le hn_le; have h2 := Nat.mul_le_mul hn_le hl_le
  simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma poly_foremostBackFinal :
    ComputableInPolyTime encForemost PBool foremostBackFinal := by
  let encB := encodeProdList encForemost (encodeProdList PBool PBool)
  have hqB : ComputableInPolyTime encB encForemost Prod.fst := pfst
  have hnB := hqB.comp pfN; have hlenB := hqB.comp pfLen
  have hc0 := computableInPolyTime_natCellEncode_of hnB (hqB.comp pfDst)
  have hinit : ComputableInPolyTime encB PBool backInit :=
    papp (papp (papp hc0 (computableInPolyTime_natCellEncode_of hlenB (pconst encB unaryUnit 0)))
      hc0) (pconst encB PBool ([] : List Bool))
  let encS := encodeProdList (encodeProdList encB unaryUnit) PBool
  have hbS : ComputableInPolyTime encS encB (fun s ↦ s.1.1) := pfst.comp pfst
  have hqS := hbS.comp hqB; have hnS := hqS.comp pfN; have hLS := hqS.comp pfL
  have hlenS := hqS.comp pfLen
  have hPS : ComputableInPolyTime encS PBool (fun s ↦ s.1.1.2.1) := (hbS.comp psnd).comp pfst
  have hAS : ComputableInPolyTime encS PBool (fun s ↦ s.1.1.2.2) := (hbS.comp psnd).comp psnd
  have hzero := pconst encS unaryUnit 0
  have hcurrS := computableInPolyTime_natArrayRead_of (poly_sliceBool hzero hnS psnd) hnS hzero
  have hwLenS := computableInPolyTime_natArrayRead_of (poly_sliceBool hnS hlenS psnd) hlenS hzero
  have hnlS := padd hnS hlenS; have hw1nS := pmul (psucc hwLenS) hnS
  have hVB := poly_sliceBool hnlS hw1nS psnd
  have hTB := poly_sliceBool (padd hnlS hw1nS) (pmul hwLenS hLS) psnd
  have hcond := (peq hcurrS (hqS.comp pfSrc)).not.and (plt hwLenS hlenS)
  have hcpv := computableInPolyTime_natCellEncode_of hnS
    (computableInPolyTime_natArrayRead_of hPS hnS hcurrS)
  have hcts := computableInPolyTime_natCellEncode_of hLS
    (padd (hqS.comp pfStart) (computableInPolyTime_natArrayRead_of hAS hlenS hcurrS))
  have hbr1 := papp (papp (papp hcpv (computableInPolyTime_natCellEncode_of hlenS (psucc hwLenS)))
    (papp hcpv hVB)) (papp hcts hTB)
  have hbr2 := papp (papp (papp (computableInPolyTime_natCellEncode_of hnS hcurrS)
    (computableInPolyTime_natCellEncode_of hlenS hwLenS)) hVB) hTB
  have hstep : ComputableInPolyTime encS PBool backStep :=
    (ComputableInPolyTime.ite hcond hbr1 hbr2).of_eq fun s ↦ by
      dsimp only [Function.comp_apply, backStep]
      by_cases hc : natArrayRead (sliceBool 0 (fGraph s.1.1.1).1 s.2) (fGraph s.1.1.1).1 0 =
          fSrc s.1.1.1 <;> simp [hc]
  let S : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * (Polynomial.X * Polynomial.X)
  have hiterB := hlenB.iterate_unary hinit hstep S fun b j _ ↦ by
    refine (length_iterUnary_backStep_le b j).trans ?_
    have hn_le : (fGraph b.1).1 ≤ (encB b).length := by
      simp [encB, encForemost, fGraph, encodeFinTemporalGraph_def]; omega
    have hL_le : (fGraph b.1).2.lifetime ≤ (encB b).length := by
      simp [encB, encForemost, fGraph, encodeFinTemporalGraph_def]; omega
    have hl_le : fLen b.1 ≤ (encB b).length := by simp [encB, encForemost, fLen]; omega
    have h1 : (fLen b.1 + 1) * (fGraph b.1).1 ≤
        (encB b).length * (encB b).length + (encB b).length := by
      rw [Nat.add_one_mul]; exact Nat.add_le_add (Nat.mul_le_mul hl_le hn_le) hn_le
    have h2 := Nat.mul_le_mul hl_le hL_le
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hnnQ := pmul pfN pfN
  exact (((computableInPolyTime_id encForemost).prodMk
    ((poly_sliceBool pfN hnnQ poly_foremostDPFinal).prodMk
      (poly_sliceBool (padd pfN hnnQ) (pmul pfN pfLen) poly_foremostDPFinal))).comp hiterB).of_eq
    fun _ ↦ rfl
private lemma packForemost_poly {α αΓ : Type} {ea : α → List αΓ} {fI : α → FinTemporalGraph}
    {fstart flen fsrc fdst : α → ℕ} (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hstart : ComputableInPolyTime ea unaryUnit fstart)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hsrc : ComputableInPolyTime ea unaryUnit fsrc)
    (hdst : ComputableInPolyTime ea unaryUnit fdst) :
    ComputableInPolyTime ea encForemost
      (fun x ↦ ((((fI x, fstart x), flen x), fsrc x), fdst x)) :=
  (((hI.prodMk hstart).prodMk hlen).prodMk hsrc).prodMk hdst

/-- Parameterized polynomial-time combinator for `foremostSuccessBool`. -/
theorem computableInPolyTime_foremostSuccessBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fstart flen fsrc fdst : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hstart : ComputableInPolyTime ea unaryUnit fstart)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hsrc : ComputableInPolyTime ea unaryUnit fsrc)
    (hdst : ComputableInPolyTime ea unaryUnit fdst) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ foremostSuccessBool (fI x) (fstart x) (flen x) (fsrc x) (fdst x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  have hfinR := poly_sliceBool (pconst ea unaryUnit 0) hn
    ((packForemost_poly hI hstart hlen hsrc hdst).comp poly_foremostDPFinal)
  exact ((((plt hsrc hn).and (plt hdst hn)).and (ple (padd hstart hlen) hL)).and
    (pgetD hfinR hdst)).of_eq fun _ ↦ rfl

/-- Parameterized polynomial-time combinator for `foremostWalkLen`. -/
theorem computableInPolyTime_foremostWalkLen_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fstart flen fsrc fdst : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hstart : ComputableInPolyTime ea unaryUnit fstart)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hsrc : ComputableInPolyTime ea unaryUnit fsrc)
    (hdst : ComputableInPolyTime ea unaryUnit fdst) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ foremostWalkLen (fI x) (fstart x) (flen x) (fsrc x) (fdst x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hbk := (packForemost_poly hI hstart hlen hsrc hdst).comp poly_foremostBackFinal
  exact (computableInPolyTime_natArrayRead_of (poly_sliceBool hn hlen hbk) hlen
    (pconst ea unaryUnit 0)).of_eq fun _ ↦ rfl

/-- Parameterized polynomial-time combinator for `foremostWalkVertBits`. -/
theorem computableInPolyTime_foremostWalkVertBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fstart flen fsrc fdst : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hstart : ComputableInPolyTime ea unaryUnit fstart)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hsrc : ComputableInPolyTime ea unaryUnit fsrc)
    (hdst : ComputableInPolyTime ea unaryUnit fdst) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ foremostWalkVertBits (fI x) (fstart x) (flen x) (fsrc x) (fdst x)) := by
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hbk := (packForemost_poly hI hstart hlen hsrc hdst).comp poly_foremostBackFinal
  have hw := computableInPolyTime_foremostWalkLen_of hI hstart hlen hsrc hdst
  exact (poly_sliceBool (padd hn hlen) (pmul (psucc hw) hn) hbk).of_eq fun _ ↦ rfl

/-- Parameterized polynomial-time combinator for `foremostWalkTimeBits`. -/
theorem computableInPolyTime_foremostWalkTimeBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fstart flen fsrc fdst : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hstart : ComputableInPolyTime ea unaryUnit fstart)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hsrc : ComputableInPolyTime ea unaryUnit fsrc)
    (hdst : ComputableInPolyTime ea unaryUnit fdst) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ foremostWalkTimeBits (fI x) (fstart x) (flen x) (fsrc x) (fdst x)) := by
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  have hbk := (packForemost_poly hI hstart hlen hsrc hdst).comp poly_foremostBackFinal
  have hw := computableInPolyTime_foremostWalkLen_of hI hstart hlen hsrc hdst
  exact (poly_sliceBool (padd (padd hn hlen) (pmul (psucc hw) hn)) (pmul hw hL) hbk).of_eq
    fun _ ↦ rfl

private def consTemporalWalk {V : Type*} {G : TemporalGraph V} {u v w : V}
    (t : Fin G.lifetime) (hadj : (G.snapshot t).Adj u v) (p : G.TemporalWalk v w)
    (ht : ∀ i : Fin p.length, t < p.times i) : G.TemporalWalk u w where
  length := p.length + 1
  vertices := Fin.cons u p.vertices
  times := Fin.cons t p.times
  start_eq := rfl
  end_eq := by
    have hl : Fin.last (p.length + 1) = (Fin.last p.length).succ := rfl
    rw [hl, Fin.cons_succ, p.end_eq]
  times_strictMono := fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [Fin.cons_zero, Fin.cons_succ]; exact ht j'
    · exact absurd hij (not_lt_of_gt (Fin.succ_pos i'))
    · simp only [Fin.cons_succ]; exact p.times_strictMono (Fin.succ_lt_succ_iff.mp hij)
  adj_step := fun i ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simpa [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, p.start_eq] using hadj
    · rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]; exact p.adj_step i'

private def initTemporalWalk {V : Type*} {G : TemporalGraph V} {u w : V}
    (p : G.TemporalWalk u w) {m : ℕ} (hm : p.length = m + 1) :
    G.TemporalWalk u (p.vertices ⟨m, by omega⟩) where
  length := m
  vertices k := p.vertices ⟨k.1, by omega⟩
  times k := p.times ⟨k.1, by omega⟩
  start_eq := p.start_eq
  end_eq := rfl
  times_strictMono _ _ hij := p.times_strictMono hij
  adj_step i := p.adj_step ⟨i.1, by omega⟩
private lemma foremostDP_invariant (I : FinTemporalGraph) {start len : ℕ}
    (h : start + len ≤ I.2.lifetime) (src : Fin I.1) (s : ℕ) (hs : s ≤ len) :
    ∃ R P A : List Bool,
      iterUnary foremostDPStep foremostDPInit ((((I, start), len), src.1), 0) s = R ++ P ++ A ∧
      R.length = I.1 ∧ P.length = I.1 * I.1 ∧ A.length = I.1 * len ∧
      (∀ v : Fin I.1, R.getD v.1 false = true ↔
        ∃ p : (I.2.window start len h).TemporalWalk src v,
          ∀ i : Fin p.length, (p.times i).1 < s) ∧
      (∀ v : Fin I.1, R.getD v.1 false = true → v ≠ src →
        let pv := natArrayRead P I.1 v.1; let av := natArrayRead A len v.1
        ∃ (hpv : pv < I.1) (hav : av < s),
          R.getD pv false = true ∧
          ((I.2.window start len h).snapshot ⟨av, lt_of_lt_of_le hav hs⟩).Adj ⟨pv, hpv⟩ v ∧
          (⟨pv, hpv⟩ ≠ src → natArrayRead A len pv < av)) := by
  induction s with
  | zero =>
    refine ⟨(List.range I.1).map (fun v ↦ decide (v = src.1)),
      List.replicate (I.1 * I.1) false, List.replicate (I.1 * len) false,
      by rw [iterUnary_zero]; rfl, by simp, by simp, by simp, fun v ↦ ?_, fun v hv hne ↦ ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [v.2])]
      simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, ← Fin.ext_iff]
      refine ⟨fun heq ↦ by subst heq; exact ⟨TemporalWalk.nil _ v, fun i ↦ Fin.elim0 i⟩,
        fun ⟨p, hp⟩ ↦ ?_⟩
      by_cases h0 : p.length = 0
      · have hl : Fin.last p.length = 0 := by ext; simp [Fin.last, h0]
        rw [← p.end_eq, hl, p.start_eq]
      · exact absurd (hp ⟨0, Nat.pos_of_ne_zero h0⟩) (by omega)
    · rw [List.getD_eq_getElem _ _ (by simp [v.2])] at hv
      simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq] at hv
      exact (hne (Fin.ext hv)).elim
  | succ s ih =>
    obtain ⟨R₀, P₀, A₀, hst₀, hR₀, hP₀, hA₀, hiff₀, hpred₀⟩ := ih (Nat.le_of_lt hs)
    let res := foremostDPTripleStep I start len s R₀ P₀ A₀
    have hstep_eq :
        iterUnary foremostDPStep foremostDPInit ((((I, start), len), src.1), 0) (s + 1) =
          res.1 ++ res.2.1 ++ res.2.2 := by
      rw [iterUnary_succ, hst₀]; dsimp only [foremostDPStep, fGraph, fStart, fLen]
      have hsR : sliceBool 0 I.1 (R₀ ++ P₀ ++ A₀) = R₀ := by
        simpa [hR₀, List.append_assoc] using sliceBool_mid ([] : List Bool) R₀ (P₀ ++ A₀)
      have hsP : sliceBool I.1 (I.1 * I.1) (R₀ ++ P₀ ++ A₀) = P₀ := by
        simpa [hR₀, hP₀] using sliceBool_mid R₀ P₀ A₀
      have hsA : sliceBool (I.1 + I.1 * I.1) (I.1 * len) (R₀ ++ P₀ ++ A₀) = A₀ := by
        simpa [hR₀, hP₀, hA₀] using sliceBool_mid (R₀ ++ P₀) A₀ ([] : List Bool)
      rw [hsR, hsP, hsA]
    have hR₁_get : ∀ v : Fin I.1, res.1.getD v.1 false =
        (R₀.getD v.1 false ||
          (List.range I.1).any fun x ↦ R₀.getD x false && temporalAdjBool I (start + s) x v.1) :=
      fun v ↦ by
        dsimp only [res, foremostDPTripleStep]; rw [List.getD_eq_getElem _ _ (by simp [v.2])]; simp
    refine ⟨res.1, res.2.1, res.2.2, hstep_eq, by simp [res, foremostDPTripleStep],
      length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _,
      length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _,
      fun v ↦ ?_, fun v hv hne ↦ ?_⟩
    · rw [hR₁_get v, Bool.or_eq_true, List.any_eq_true]; constructor
      · rintro (hr₀ | ⟨x, hx_mem, hrx⟩)
        · obtain ⟨p, hp⟩ := (hiff₀ v).mp hr₀
          exact ⟨p, fun i ↦ lt_trans (hp i) (Nat.lt_succ_self s)⟩
        · rw [List.mem_range] at hx_mem; rw [Bool.and_eq_true] at hrx
          obtain ⟨p₀, hp₀⟩ := (hiff₀ ⟨x, hx_mem⟩).mp hrx.1
          rcases (temporalAdjBool_eq_true_iff I (start + s) x v.1).mp hrx.2 with ⟨_, _, _, hadj⟩
          let e := TemporalWalk.single (I.2.window start len h) ⟨s, hs⟩ hadj
          refine ⟨p₀.append e fun i _ ↦ hp₀ i, fun k ↦ ?_⟩
          rcases TemporalWalk.append_times_mem p₀ e (fun i _ ↦ hp₀ i) k with ⟨i, hi⟩ | ⟨j, hj⟩
          · rw [hi]; exact lt_trans (hp₀ i) (Nat.lt_succ_self s)
          · rw [hj]; dsimp [e]; exact Nat.lt_succ_self s
      · rintro ⟨p, hp⟩; by_cases h0 : p.length = 0
        · have hl : Fin.last p.length = 0 := by ext; simp [Fin.last, h0]
          have hvs : v = src := by rw [← p.end_eq, hl, p.start_eq]
          subst hvs; exact Or.inl ((hiff₀ v).mpr ⟨TemporalWalk.nil _ v, fun i ↦ Fin.elim0 i⟩)
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
          let xm := p.vertices ⟨m, by omega⟩; let tm := p.times ⟨m, by omega⟩
          have htm_lt : tm.1 < s + 1 := hp ⟨m, by omega⟩
          by_cases ht_lt : tm.1 < s
          · refine Or.inl ((hiff₀ v).mpr ⟨p, fun i ↦ ?_⟩)
            by_cases him : i.1 = m
            · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext him; rw [hi_eq]; exact ht_lt
            · exact lt_trans (p.times_strictMono (show i < ⟨m, by omega⟩ by change i.1 < m; omega))
                ht_lt
          · have htm_eq : tm.1 = s := by omega
            let p' := initTemporalWalk p hm
            have hr_xm : R₀.getD xm.1 false = true := (hiff₀ xm).mpr ⟨p', fun i ↦ by
              have hi_m : i.1 < m := i.2
              have hlt : (p.times ⟨i.1, by omega⟩).1 < tm.1 :=
                p.times_strictMono (show (⟨i.1, by omega⟩ : Fin p.length) < ⟨m, by omega⟩ from hi_m)
              change (p.times ⟨i.1, by omega⟩).1 < s; omega⟩
            have hadj_end : ((I.2.window start len h).snapshot tm).Adj xm v := by
              have hadj := p.adj_step ⟨m, by omega⟩
              have hc : (⟨m, by omega⟩ : Fin p.length).succ = Fin.last p.length := by
                ext; simp [Fin.last, hm]
              rw [hc, p.end_eq] at hadj; exact hadj
            have hadj_snap : (I.2.snapshot ⟨start + s, by omega⟩).Adj xm v := by
              have ht_win : tm = (⟨s, hs⟩ : Fin len) := Fin.ext htm_eq
              rw [ht_win, TemporalGraph.window_snapshot] at hadj_end
              exact hadj_end
            have htab := (temporalAdjBool_eq_true_iff I (start + s) xm.1 v.1).mpr
              ⟨by omega, xm.2, v.2, hadj_snap⟩
            exact Or.inr ⟨xm.1, List.mem_range.mpr xm.2,
              by rw [Bool.and_eq_true]; exact ⟨hr_xm, htab⟩⟩
    · have hreadP : ∀ y : Fin I.1, natArrayRead res.2.1 I.1 y.1 =
          if !(R₀.getD y.1 false) &&
              (List.range I.1).any (fun x ↦ R₀.getD x false && temporalAdjBool I (start + s) x y.1)
          then min (firstTrueLt I.1 fun x ↦ R₀.getD x false && temporalAdjBool I (start + s) x y.1)
            I.1
          else natArrayRead P₀ I.1 y.1 := fun y ↦ by
        dsimp only [res, foremostDPTripleStep]
        rw [natArrayRead_flatMap_range_natCellEncode I.1 I.1 _ y.2]
        split_ifs <;> [rfl; exact min_eq_left (natArrayRead_le P₀ I.1 y.1)]
      have hreadA : ∀ y : Fin I.1, natArrayRead res.2.2 len y.1 =
          if !(R₀.getD y.1 false) &&
              (List.range I.1).any (fun x ↦ R₀.getD x false && temporalAdjBool I (start + s) x y.1)
          then s else natArrayRead A₀ len y.1 := fun y ↦ by
        dsimp only [res, foremostDPTripleStep]
        rw [natArrayRead_flatMap_range_natCellEncode I.1 len _ y.2]
        split_ifs
        · exact min_eq_left (Nat.le_of_lt hs)
        · exact min_eq_left (natArrayRead_le _ _ _)
      by_cases hr₀ : R₀.getD v.1 false = true
      · obtain ⟨hpv, hav, hru, hadj, hord⟩ := hpred₀ v hr₀ hne
        have hpv_eq : natArrayRead res.2.1 I.1 v.1 = natArrayRead P₀ I.1 v.1 := by
          rw [hreadP v, hr₀]; rfl
        have hav_eq : natArrayRead res.2.2 len v.1 = natArrayRead A₀ len v.1 := by
          rw [hreadA v, hr₀]; rfl
        refine ⟨hpv_eq ▸ hpv, hav_eq ▸ lt_trans hav (Nat.lt_succ_self s), ?_, ?_, fun hne_u ↦ ?_⟩
        · simp only [hpv_eq]; rw [hR₁_get ⟨_, hpv⟩]; dsimp only; rw [hru, Bool.true_or]
        · convert hadj using 2; exact Fin.ext hav_eq
        · have hau_eq : natArrayRead res.2.2 len (natArrayRead P₀ I.1 v.1) =
              natArrayRead A₀ len (natArrayRead P₀ I.1 v.1) := by rw [hreadA ⟨_, hpv⟩, hru]; rfl
          rw [hpv_eq, hav_eq, hau_eq]
          exact hord fun heq ↦ hne_u (Fin.ext (hpv_eq.trans (congrArg Fin.val heq)))
      · have hr₀_f : R₀.getD v.1 false = false := Bool.eq_false_iff.mpr hr₀
        have hcan : (List.range I.1).any
            (fun x ↦ R₀.getD x false && temporalAdjBool I (start + s) x v.1) = true := by
          rw [hR₁_get v, hr₀_f, Bool.false_or] at hv; exact hv
        obtain ⟨hx₀_lt, hx₀_t, _⟩ := firstTrueLt_spec (show ∃ x < I.1,
          (R₀.getD x false && temporalAdjBool I (start + s) x v.1) = true by
            rcases List.any_eq_true.mp hcan with ⟨x, hx, hxt⟩; exact ⟨x, List.mem_range.mp hx, hxt⟩)
        let x₀ := firstTrueLt I.1 fun x ↦ R₀.getD x false && temporalAdjBool I (start + s) x v.1
        rw [Bool.and_eq_true] at hx₀_t
        have hpv_eq : natArrayRead res.2.1 I.1 v.1 = x₀ := by
          rw [hreadP v, hr₀_f]; simp only [Bool.not_false, Bool.true_and, hcan, ↓reduceIte]
          exact min_eq_left (Nat.le_of_lt hx₀_lt)
        have hav_eq : natArrayRead res.2.2 len v.1 = s := by
          rw [hreadA v, hr₀_f]; simp only [Bool.not_false, Bool.true_and, hcan, ↓reduceIte]
        rcases (temporalAdjBool_eq_true_iff I (start + s) x₀ v.1).mp hx₀_t.2 with ⟨_, _, _, hadj⟩
        have hadj' : ((I.2.window start len h).snapshot (⟨s, by omega⟩ : Fin len)).Adj
            ⟨x₀, hx₀_lt⟩ v := by
          have hsnap := I.2.window_snapshot start len h ⟨s, by omega⟩
          exact (congrArg (fun H ↦ H.Adj ⟨x₀, hx₀_lt⟩ v) hsnap).mpr hadj
        refine ⟨hpv_eq ▸ hx₀_lt, hav_eq ▸ Nat.lt_succ_self s, ?_, ?_, fun hne_u ↦ ?_⟩
        · simp only [hpv_eq]; rw [hR₁_get ⟨x₀, hx₀_lt⟩]; dsimp only; rw [hx₀_t.1, Bool.true_or]
        · simp only [hpv_eq, hav_eq]; exact hadj'
        · have hau_eq : natArrayRead res.2.2 len x₀ = natArrayRead A₀ len x₀ := by
            rw [hreadA ⟨x₀, hx₀_lt⟩, hx₀_t.1]; rfl
          have hu_ne' : (⟨x₀, hx₀_lt⟩ : Fin I.1) ≠ src :=
            fun heq ↦ hne_u (Fin.ext (hpv_eq.trans (congrArg Fin.val heq)))
          rw [hpv_eq, hav_eq, hau_eq]
          exact (hpred₀ ⟨x₀, hx₀_lt⟩ hx₀_t.1 hu_ne').choose_spec.choose
private lemma foremostDPFinal_indep_dst (I : FinTemporalGraph) (start len src dst₁ dst₂ : ℕ) :
    foremostDPFinal ((((I, start), len), src), dst₁) =
      foremostDPFinal ((((I, start), len), src), dst₂) := by
  dsimp only [foremostDPFinal, fLen]
  suffices ∀ s, iterUnary foremostDPStep foremostDPInit ((((I, start), len), src), dst₁) s =
      iterUnary foremostDPStep foremostDPInit ((((I, start), len), src), dst₂) s from this len
  intro s; induction s with
  | zero => rw [iterUnary_zero, iterUnary_zero]; rfl
  | succ s ih => rw [iterUnary_succ, iterUnary_succ, ih]; rfl

/-- Correctness of `foremostSuccessBool`: on any valid window `start + len ≤ I.2.lifetime` and
vertices `src, dst : Fin I.1`, `foremostSuccessBool` returns `true` iff a temporal walk exists. -/
theorem foremostSuccessBool_eq_true_iff (I : FinTemporalGraph) {start len : ℕ}
    (h : start + len ≤ I.2.lifetime) (src dst : Fin I.1) :
    foremostSuccessBool I start len src.1 dst.1 = true ↔
      Nonempty ((I.2.window start len h).TemporalWalk src dst) := by
  obtain ⟨R, P, A, hst, hR, _, _, hiff, _⟩ := foremostDP_invariant I h src len le_rfl
  dsimp only [foremostSuccessBool]; rw [foremostDPFinal_indep_dst I start len src.1 dst.1 0]
  have hsR : sliceBool 0 I.1 (R ++ P ++ A) = R := by
    simpa [hR, List.append_assoc] using sliceBool_mid ([] : List Bool) R (P ++ A)
  change (decide (src.1 < I.1) && decide (dst.1 < I.1) && decide (start + len ≤ I.2.lifetime) &&
    (sliceBool 0 I.1 (iterUnary foremostDPStep foremostDPInit
      ((((I, start), len), src.1), 0) len)).getD dst.1 false) = true ↔ _
  rw [hst, hsR]; simp only [src.2, dst.2, h, decide_true, Bool.true_and, hiff dst]
  exact ⟨fun ⟨p, _⟩ ↦ ⟨p⟩, fun ⟨p⟩ ↦ ⟨p, fun i ↦ (p.times i).2⟩⟩

/-- Specification of `foremostWalkLen`, `foremostWalkVertBits`, and `foremostWalkTimeBits`:
whenever `foremostSuccessBool I start len src.1 dst.1 = true`, the reconstructed length, vertex
bits, and lifted timestamp bits encode a valid temporal walk from `src` to `dst` in
`I.2.window start len h`. -/
theorem foremostWalk_spec (I : FinTemporalGraph) {start len : ℕ}
    (h : start + len ≤ I.2.lifetime) (src dst : Fin I.1)
    (hs : foremostSuccessBool I start len src.1 dst.1 = true) :
    ∃ p : (I.2.window start len h).TemporalWalk src dst,
      p.length = foremostWalkLen I start len src.1 dst.1 ∧
      walkVertexBits I.1 p.length p.vertices = foremostWalkVertBits I start len src.1 dst.1 ∧
      walkTimeBits I.2.lifetime p.length (p.liftWindow h).times =
        foremostWalkTimeBits I start len src.1 dst.1 := by
  obtain ⟨R, P, A, hst, hR, hP, hA, _, hpred⟩ := foremostDP_invariant I h src len le_rfl
  have hdst_reach : R.getD dst.1 false = true := by
    dsimp only [foremostSuccessBool] at hs
    rw [foremostDPFinal_indep_dst I start len src.1 dst.1 0] at hs
    have hsR : sliceBool 0 I.1 (R ++ P ++ A) = R := by
      simpa [hR, List.append_assoc] using sliceBool_mid ([] : List Bool) R (P ++ A)
    change (_ && (sliceBool 0 I.1 (iterUnary foremostDPStep foremostDPInit
      ((((I, start), len), src.1), 0) len)).getD dst.1 false) = true at hs
    rw [hst, hsR, Bool.and_eq_true] at hs; exact hs.2
  let q : ForemostInput := ((((I, start), len), src.1), dst.1)
  have hdp_eq : foremostDPFinal q = R ++ P ++ A := by
    rw [foremostDPFinal_indep_dst I start len src.1 dst.1 0]; exact hst
  have hsP : sliceBool I.1 (I.1 * I.1) (foremostDPFinal q) = P := by
    rw [hdp_eq]; simpa [hR, hP] using sliceBool_mid R P A
  have hsA : sliceBool (I.1 + I.1 * I.1) (I.1 * len) (foremostDPFinal q) = A := by
    rw [hdp_eq]; simpa [hR, hP, hA] using sliceBool_mid (R ++ P) A ([] : List Bool)
  let b : BackInput := (q, (P, A))
  have hSlices : ∀ (c v : Fin I.1) (p : (I.2.window start len h).TemporalWalk v dst),
      p.length ≤ len →
      let st := natCellEncode I.1 c.1 ++ natCellEncode len p.length ++
        walkVertexBits I.1 p.length p.vertices ++
        walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times
      natArrayRead (sliceBool 0 I.1 st) I.1 0 = c.1 ∧
      natArrayRead (sliceBool I.1 len st) len 0 = p.length ∧
      sliceBool (I.1 + len) ((p.length + 1) * I.1) st =
        walkVertexBits I.1 p.length p.vertices ∧
      sliceBool (I.1 + len + (p.length + 1) * I.1) (p.length * I.2.lifetime) st =
        walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times := by
    intro c v p hpl; dsimp only
    have hs0 : sliceBool 0 I.1 (natCellEncode I.1 c.1 ++ natCellEncode len p.length ++
        walkVertexBits I.1 p.length p.vertices ++
        walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times) =
        natCellEncode I.1 c.1 := by
      simpa [List.append_assoc] using sliceBool_mid ([] : List Bool) (natCellEncode I.1 c.1)
        (natCellEncode len p.length ++ walkVertexBits I.1 p.length p.vertices ++
          walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times)
    have hs1 : sliceBool I.1 len (natCellEncode I.1 c.1 ++ natCellEncode len p.length ++
        walkVertexBits I.1 p.length p.vertices ++
        walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times) =
        natCellEncode len p.length := by
      simpa [List.append_assoc] using sliceBool_mid (natCellEncode I.1 c.1)
        (natCellEncode len p.length) (walkVertexBits I.1 p.length p.vertices ++
          walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times)
    have hs2 := sliceBool_mid (natCellEncode I.1 c.1 ++ natCellEncode len p.length)
      (walkVertexBits I.1 p.length p.vertices)
      (walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times)
    rw [List.length_append, length_natCellEncode, length_natCellEncode,
      length_walkVertexBits] at hs2
    have hs3 := sliceBool_mid
      (natCellEncode I.1 c.1 ++ natCellEncode len p.length ++
        walkVertexBits I.1 p.length p.vertices)
      (walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times) ([] : List Bool)
    rw [List.length_append, List.length_append, length_natCellEncode, length_natCellEncode,
      length_walkVertexBits, length_walkTimeBits, List.append_nil] at hs3
    refine ⟨?_, ?_, hs2, hs3⟩
    · rw [hs0, natArrayRead_natCellEncode_zero, min_eq_left (Nat.le_of_lt c.2)]
    · rw [hs1, natArrayRead_natCellEncode_zero, min_eq_left hpl]
  have hBack : ∀ j ≤ len,
      ∃ (curr : Fin I.1) (p : (I.2.window start len h).TemporalWalk curr dst),
        p.length ≤ j ∧ R.getD curr.1 false = true ∧
        (curr ≠ src →
          (∀ i : Fin p.length, natArrayRead A len curr.1 < (p.times i).1) ∧
          natArrayRead A len curr.1 + j < len) ∧
        iterUnary backStep backInit b j =
          natCellEncode I.1 curr.1 ++ natCellEncode len p.length ++
            walkVertexBits I.1 p.length p.vertices ++
            walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times := by
    intro j hj; induction j with
    | zero =>
      let p₀ := TemporalWalk.nil (I.2.window start len h) dst
      refine ⟨dst, p₀, le_rfl, hdst_reach, fun hne ↦ ⟨fun i ↦ Fin.elim0 i, ?_⟩, ?_⟩
      · simpa using (hpred dst hdst_reach hne).choose_spec.choose
      · have hv0 : walkVertexBits I.1 p₀.length p₀.vertices = natCellEncode I.1 dst.1 := by
          rw [walkVertexBits_eq_flatMap_natCellEncode]
          exact (flatMap_finRange_succ 0 _).trans (List.append_nil _)
        have ht0 : walkTimeBits I.2.lifetime (p₀.liftWindow h).length
            (p₀.liftWindow h).times = [] := by
          rw [walkTimeBits_eq_flatMap_natCellEncode]; rfl
        rw [iterUnary_zero, hv0, ht0]; rfl
    | succ j ih =>
      obtain ⟨curr, p, hp_le, hcurr_R, hcurr_ord, hst_j⟩ := ih (Nat.le_of_lt hj)
      obtain ⟨hrC, hrW, hs2, hs3⟩ := hSlices curr curr p (hp_le.trans (Nat.le_of_lt hj))
      by_cases hcs : curr = src
      · subst hcs
        refine ⟨curr, p, hp_le.trans (Nat.le_succ j), hcurr_R, fun hne ↦ (hne rfl).elim, ?_⟩
        rw [iterUnary_succ, hst_j, backStep_apply]
        dsimp only; rw [hrC, hrW, hs2, hs3]; simp
      · have hne_val : curr.1 ≠ src.1 := fun heq ↦ hcs (Fin.ext heq)
        have hplen_lt : p.length < len := by omega
        obtain ⟨hpv, hav, hru, hadj, hord_u⟩ := hpred curr hcurr_R hcs
        let u : Fin I.1 := ⟨natArrayRead P I.1 curr.1, hpv⟩
        let av : Fin (I.2.window start len h).lifetime := ⟨natArrayRead A len curr.1, hav⟩
        obtain ⟨ht_gt, hav_sum⟩ := hcurr_ord hcs
        let p' := consTemporalWalk av hadj p fun i ↦ ht_gt i
        have hv' : walkVertexBits I.1 p'.length p'.vertices =
            natCellEncode I.1 u.1 ++ walkVertexBits I.1 p.length p.vertices := by
          rw [walkVertexBits_eq_flatMap_natCellEncode, walkVertexBits_eq_flatMap_natCellEncode]
          exact flatMap_finRange_succ (p.length + 1) (fun k ↦ natCellEncode I.1 (p'.vertices k).1)
        have ht' : walkTimeBits I.2.lifetime (p'.liftWindow h).length (p'.liftWindow h).times =
            natCellEncode I.2.lifetime (start + natArrayRead A len curr.1) ++
              walkTimeBits I.2.lifetime (p.liftWindow h).length (p.liftWindow h).times := by
          rw [walkTimeBits_eq_flatMap_natCellEncode, walkTimeBits_eq_flatMap_natCellEncode]
          exact flatMap_finRange_succ p.length
            (fun k ↦ natCellEncode I.2.lifetime ((p'.liftWindow h).times k).1)
        refine ⟨u, p', Nat.succ_le_succ hp_le, hru, fun hu_ne ↦ ?_, ?_⟩
        · have hu_lt : natArrayRead A len u.1 < natArrayRead A len curr.1 := hord_u hu_ne
          refine ⟨fun i ↦ ?_, by omega⟩
          refine Fin.cases hu_lt (fun i' ↦ lt_trans hu_lt (ht_gt i')) i
        · rw [iterUnary_succ, hst_j, backStep_apply]
          dsimp only; rw [hrC, hrW, hs2, hs3, hv', ht']; simp [hne_val, hplen_lt]; rfl
  obtain ⟨curr, p, hp_le, _, hcurr_ord, hst_len⟩ := hBack len le_rfl
  have hcs : curr = src := by by_contra hne; have := (hcurr_ord hne).2; omega
  subst hcs
  have hbk_eq : foremostBackFinal q = iterUnary backStep backInit b len := by
    dsimp only [foremostBackFinal, b, q, fGraph, fLen]; rw [hsP, hsA]
  obtain ⟨_, hrW, hs2, hs3⟩ := hSlices curr curr p hp_le
  have hwLen_raw : natArrayRead (sliceBool I.1 len (foremostBackFinal q)) len 0 = p.length := by
    rw [hbk_eq, hst_len]; exact hrW
  refine ⟨p, hwLen_raw.symm, ?_, ?_⟩
  · dsimp only [foremostWalkVertBits]; rw [hwLen_raw, hbk_eq, hst_len]; exact hs2.symm
  · dsimp only [foremostWalkTimeBits]
    rw [hwLen_raw, hbk_eq, hst_len]
    exact hs3.symm

/-- Boolean test checking whether every length-`d` window in `I` is temporally connected. -/
noncomputable def allWindowsConnectedBool (I : FinTemporalGraph) (d : ℕ) : Bool :=
  (List.range (I.2.lifetime - d + 1)).all fun start ↦
    (List.range I.1).all fun src ↦
      (List.range I.1).all fun dst ↦ foremostSuccessBool I start d src dst

/-- For `d ≤ I.2.lifetime`, `allWindowsConnectedBool I d = true` iff `I.2` is `d`-temporally
connected. -/
theorem allWindowsConnectedBool_eq_true_iff (I : FinTemporalGraph) {d : ℕ}
    (hd : d ≤ I.2.lifetime) :
    allWindowsConnectedBool I d = true ↔ I.2.IsDeltaTemporallyConnected d := by
  simp only [allWindowsConnectedBool, List.all_eq_true, List.mem_range,
    TemporalGraph.isDeltaTemporallyConnected_iff, TemporalGraph.isTemporallyConnected_iff]
  exact ⟨fun hall start h src dst ↦
      (foremostSuccessBool_eq_true_iff I h src dst).mp (hall start (by omega) src.1 src.2 dst.1
        dst.2),
    fun hconn start hstart src hsrc dst hdst ↦
      (foremostSuccessBool_eq_true_iff I (by omega) ⟨src, hsrc⟩ ⟨dst, hdst⟩).mpr
        (hconn start (by omega) ⟨src, hsrc⟩ ⟨dst, hdst⟩)⟩

/-- Minimum window length `d ≤ I.2.lifetime` for which `I.2` is `d`-temporally connected (or
`I.2.lifetime + 1` if none exists). -/
noncomputable def minDelta (I : FinTemporalGraph) : ℕ :=
  firstTrueLt (I.2.lifetime + 1) (fun d ↦ allWindowsConnectedBool I d)

theorem minDelta_def (I : FinTemporalGraph) :
    minDelta I = firstTrueLt (I.2.lifetime + 1) (fun d ↦ allWindowsConnectedBool I d) := by rfl

/-- `minDelta` is computable in polynomial time on `FinTemporalGraph`. -/
theorem computableInPolyTime_minDelta :
    ComputableInPolyTime encodeFinTemporalGraph unaryUnit minDelta := by
  have hL0 := computableInPolyTime_lifetime.of_eq lifetime_def
  have hn0 := computableInPolyTime_numVerts.of_eq numVerts_def
  let encD := encodeProdList encodeFinTemporalGraph unaryUnit
  have hsubD := psucc (psub (pfst.comp hL0) psnd)
  let encDs := encodeProdList (encodeProdList (encodeProdList encD unaryUnit) unaryUnit) unaryUnit
  have hI_ds : ComputableInPolyTime encDs encodeFinTemporalGraph (fun z ↦ z.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hd_ds : ComputableInPolyTime encDs unaryUnit (fun z ↦ z.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hfs := computableInPolyTime_foremostSuccessBool_of hI_ds ((pfst.comp pfst).comp psnd) hd_ds
    (pfst.comp psnd) psnd
  have hallSt := hsubD.forall_lt (((pfst.comp pfst).comp hn0).forall_lt
    ((((pfst.comp pfst).comp pfst).comp hn0).forall_lt hfs))
  exact (pfirst (fun I d ↦ allWindowsConnectedBool I d) (psucc hL0) hallSt).of_eq fun _ ↦ rfl

/-- Specification of `minDelta`: whenever `I.2` is `Δ`-temporally connected with
`Δ ≤ I.2.lifetime`, `minDelta I ≤ Δ` and `I.2` is `(minDelta I)`-temporally connected. -/
theorem minDelta_spec (I : FinTemporalGraph) {Δ : ℕ}
    (hConn : I.2.IsDeltaTemporallyConnected Δ) (hΔ : Δ ≤ I.2.lifetime) :
    minDelta I ≤ Δ ∧ I.2.IsDeltaTemporallyConnected (minDelta I) := by
  have htrueΔ : allWindowsConnectedBool I Δ = true :=
    (allWindowsConnectedBool_eq_true_iff I hΔ).mpr hConn
  obtain ⟨hlt, htrue_min, hmin⟩ := firstTrueLt_spec ⟨Δ, Nat.lt_succ_of_le hΔ, htrueΔ⟩
  refine ⟨?_, (allWindowsConnectedBool_eq_true_iff I (Nat.lt_succ_iff.mp hlt)).mp htrue_min⟩
  by_contra! hgt; exact Bool.false_ne_true ((hmin Δ hgt).symm.trans htrueΔ)

end Papers.arxiv_2605_15833
