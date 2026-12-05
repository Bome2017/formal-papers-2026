module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Refinement
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Papers.arxiv_2607_00389.Defs

/-!
# Constant-Time LCE Queries on Sliding Suffix Trees

Formalization of Section 4.1 (Algorithm 1, Lemma 3, Theorem 1) and the LCE-based `k`-mer
comparison of Section 4.3 from Minematsu and Inenaga, *Efficient LCE Queries and Lexicographic
Minimizers on Sliding Suffix Trees* (`arXiv:2607.00389`).

## Main definitions

* `lceByRep`: Algorithm 1 (`alg:lce`, `main.tex:288-313`), reducing an LCE query to explicit
  representative leaves, an LCA string-depth query, and truncation by true suffix lengths.
* `cmpKmerByLce`: `k`-mer comparison via LCE (`main.tex:373-376`).
* `SlidingLCEOp`, `slidingLCESpec`: abstract `StateTransitionSpec` for sliding-window LCE queries.
* `SlidingSuffixTreeLCAOp`, `slidingSuffixTreeLCASpec`: abstract `StateTransitionSpec` for a
  sliding suffix tree with active point, arbitrary active descendant leaf pointers, and dynamic
  LCA string-depth queries (`main.tex`, Section 2.2).
* `lceRefinement`: explicit `Cslib.DataStructure.Refinement` implementing `slidingLCESpec` on top
  of `slidingSuffixTreeLCASpec` via Algorithm 1.

## Main results

* `lceByRep_eq_lce`: Lemma 3 (`lem:lce-correct`, `main.tex:315-318`), proving Algorithm 1 returns
  exactly `lce S i j`.
* `cmpKmerByLce_eq_compare`: soundness of `k`-mer comparison via LCE (`main.tex:374-376`).
* `lceRefinement_amortized`, `thm_lce_realized`: Theorem 1 (`thm:lce`, `main.tex:327-330`),
  showing zero extra space/potential, 1 lower shift call per shift (amortized `O(1)` over constant
  alphabets, or `O(log σ)` over general ordered alphabets), and at most 4 worst-case lower queries
  per LCE query.
-/

public section

namespace Papers.arxiv_2607_00389

open Cslib.DataStructure

universe u v

variable {α : Type u}

/-! ## Algorithm 1 and Lemma 3 (`lem:lce-correct`) -/

/-- Algorithm 1 (`alg:lce`, `main.tex:288-313`): fold `i` and `j` via `repMap`, query the LCA
string depth of the resulting explicit leaves, and truncate by the true suffix lengths. -/
@[expose] def lceByRep (d a L i j : ℕ) (lcaDepth : ℕ → ℕ → ℕ) : ℕ :=
  min (lcaDepth (repMap a L i) (repMap a L j)) (min (d - i) (d - j))

/-- Truncating the LCP of two super-strings to `min |u| |v|` recovers `lcpLen u v`. -/
theorem min_lcpLen_of_prefix [DecidableEq α] {u v x y : List α}
    (hux : u <+: x) (hvy : v <+: y) :
    min (List.lcpLen x y) (min u.length v.length) = List.lcpLen u v := by
  set m := min u.length v.length with hm
  have htake_u : u.take m = x.take m := by
    have hx : x.take u.length = u := (List.prefix_iff_eq_take.mp hux).symm
    have hle : m ≤ u.length := Nat.min_le_left _ _
    rw [← hx, List.take_take, Nat.min_eq_left hle]
  have htake_v : v.take m = y.take m := by
    have hy : y.take v.length = v := (List.prefix_iff_eq_take.mp hvy).symm
    have hle : m ≤ v.length := Nat.min_le_right _ _
    rw [← hy, List.take_take, Nat.min_eq_left hle]
  have h1 : min (List.lcpLen x y) m = min (List.lcpLen x v) m :=
    List.min_lcpLen_eq_of_take_eq x htake_v.symm
  have h2 : min (List.lcpLen x v) m = min (List.lcpLen u v) m := by
    rw [List.lcpLen_comm x v, List.lcpLen_comm u v]
    exact List.min_lcpLen_eq_of_take_eq v htake_u.symm
  have hle_uv : List.lcpLen u v ≤ m :=
    Nat.le_min.mpr ⟨List.lcpLen_le_length_left u v, List.lcpLen_le_length_right u v⟩
  rw [h1, h2, Nat.min_eq_left hle_uv]

/-- **Lemma 3 (`lem:lce-correct`, `main.tex:315-318`)**: Algorithm 1 returns `lce S i j` for all
positions `i, j < S.length`. -/
theorem lceByRep_eq_lce [DecidableEq α] {S : List α} {L i j : ℕ}
    {lcaDepth : ℕ → ℕ → ℕ}
    (hL : firstImplicit S < S.length → L < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop L)
    (hlca : ∀ x y, IsLeafRepresented S x → IsLeafRepresented S y → lcaDepth x y = lce S x y)
    (hi : i < S.length) (hj : j < S.length) :
    lceByRep S.length (firstImplicit S) L i j lcaDepth = lce S i j := by
  obtain ⟨hx_leaf, hx_pref⟩ := repMap_spec hL hi
  obtain ⟨hy_leaf, hy_pref⟩ := repMap_spec hL hj
  unfold lceByRep
  rw [hlca _ _ hx_leaf hy_leaf]
  simpa only [lce_eq_lcpLen, List.length_drop] using min_lcpLen_of_prefix hx_pref hy_pref

/-! ## Section 4.3: Comparing k-mers using LCE (`main.tex:373-376`) -/

/-- Deciding the lexicographic order of `kmer S k i` and `kmer S k j` from `δ = lce S i j` and
the characters at mismatch positions `i + δ` and `j + δ` (`main.tex:373-376`). -/
@[expose] def cmpKmerByLce [LinearOrder α] (S : List α) (k i j δ : ℕ) : Ordering :=
  if k ≤ δ then .eq
  else
    match S[i + δ]?, S[j + δ]? with
    | some a, some b => compareOfLessAndEq a b
    | _, _ => .eq

/-- When `k ≤ δ`, `cmpKmerByLce` returns `.eq`. -/
theorem cmpKmerByLce_of_le [LinearOrder α] {S : List α} {k i j δ : ℕ} (h : k ≤ δ) :
    cmpKmerByLce S k i j δ = .eq := by
  simp only [cmpKmerByLce, h, ↓reduceIte]

/-- When `¬ k ≤ δ`, `cmpKmerByLce` compares the characters at `i + δ` and `j + δ`. -/
theorem cmpKmerByLce_of_not_le [LinearOrder α] {S : List α} {k i j δ : ℕ} (h : ¬ k ≤ δ) :
    cmpKmerByLce S k i j δ =
      match S[i + δ]?, S[j + δ]? with
      | some a, some b => compareOfLessAndEq a b
      | _, _ => .eq := by
  simp only [cmpKmerByLce, h, ↓reduceIte]

/-- At the LCP length `δ = lcpLen u v`, if `δ < u.length` and `δ < v.length`, the characters
`u[δ]` and `v[δ]` must differ. -/
private theorem getElem_lcpLen_ne [DecidableEq α] {u v : List α}
    (hu : List.lcpLen u v < u.length) (hv : List.lcpLen u v < v.length) :
    u[List.lcpLen u v]'hu ≠ v[List.lcpLen u v]'hv := by
  intro heq
  set δ := List.lcpLen u v with hδ
  have hpre : u.take δ = v.take δ := (List.le_lcpLen_iff.mp (le_refl δ)).2.2
  have htake1 : u.take (δ + 1) = v.take (δ + 1) := by
    rw [List.take_add_one, List.take_add_one, getElem?_pos u δ hu, getElem?_pos v δ hv,
      hpre, heq]
  have hle : δ + 1 ≤ List.lcpLen u v :=
    List.le_lcpLen_iff.mpr ⟨by omega, by omega, htake1⟩
  omega

/-- Prepending a common prefix preserves strict lexicographic order on lists. -/
private theorem append_lt_append_left [LinearOrder α] (p : List α) {u v : List α} (h : u < v) :
    p ++ u < p ++ v := by
  induction p with
  | nil => simpa using h
  | cons a p ih => exact List.Lex.cons ih

/-- Decomposing a list of length `> δ` at index `δ`. -/
private theorem eq_take_append_cons_drop {w : List α} {δ : ℕ} (h : δ < w.length) :
    w = w.take δ ++ w[δ]'h :: w.drop (δ + 1) :=
  (List.take_append_drop δ w).symm.trans (congrArg (w.take δ ++ ·) (List.drop_eq_getElem_cons h))

/-- Correctness of LCE-based `k`-mer comparison (`main.tex:374-376`): for valid `k`-mer positions
`i, j`, `cmpKmerByLce S k i j (lce S i j)` equals `compareOfLessAndEq (kmer S k i) (kmer S k j)`. -/
theorem cmpKmerByLce_eq_compare [LinearOrder α] {S : List α} {k i j : ℕ}
    (hi : IsValidKmerPos S k i) (hj : IsValidKmerPos S k j) :
    cmpKmerByLce S k i j (lce S i j) = compareOfLessAndEq (kmer S k i) (kmer S k j) := by
  set δ := lce S i j with hδ
  unfold cmpKmerByLce
  by_cases hge : k ≤ δ
  · simp only [hge, ↓reduceIte]
    have heq : kmer S k i = kmer S k j := (le_lce_iff.mp hge).2.2
    simp only [heq, compareOfLessAndEq, lt_irrefl, ↓reduceIte]
  · simp only [hge, ↓reduceIte]
    have hlt : δ < k := by omega
    have hiδ : i + δ < S.length := by have := hi.2; omega
    have hjδ : j + δ < S.length := by have := hj.2; omega
    rw [getElem?_pos S (i + δ) hiδ, getElem?_pos S (j + δ) hjδ]
    dsimp only
    have hdu : δ < (S.drop i).length := by simp only [List.length_drop]; omega
    have hdv : δ < (S.drop j).length := by simp only [List.length_drop]; omega
    have hne : S[i + δ]'hiδ ≠ S[j + δ]'hjδ := by
      have h : (S.drop i)[δ]'hdu ≠ (S.drop j)[δ]'hdv := getElem_lcpLen_ne hdu hdv
      simpa only [List.getElem_drop] using h
    have hki : δ < (kmer S k i).length := by rw [length_kmer hi]; exact hlt
    have hkj : δ < (kmer S k j).length := by rw [length_kmer hj]; exact hlt
    have hpre : (kmer S k i).take δ = (kmer S k j).take δ := by
      have h := (le_lce_iff.mp (le_refl δ)).2.2
      simp only [kmer_eq_take_drop, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact h
    have hgeti : (kmer S k i)[δ]'hki = S[i + δ]'hiδ := by
      simp only [kmer_eq_take_drop, List.getElem_take, List.getElem_drop]
    have hgetj : (kmer S k j)[δ]'hkj = S[j + δ]'hjδ := by
      simp only [kmer_eq_take_drop, List.getElem_take, List.getElem_drop]
    have hdec_i := eq_take_append_cons_drop hki
    have hdec_j := eq_take_append_cons_drop hkj
    rcases lt_trichotomy (S[i + δ]'hiδ) (S[j + δ]'hjδ) with hlt_ab | heq_ab | hgt_ab
    · have hkm : kmer S k i < kmer S k j := by
        rw [hdec_i, hdec_j, hpre, hgeti, hgetj]
        exact append_lt_append_left _ (List.Lex.rel hlt_ab)
      simp only [compareOfLessAndEq, hlt_ab, hkm, ↓reduceIte]
    · exact (hne heq_ab).elim
    · have hkm : kmer S k j < kmer S k i := by
        rw [hdec_i, hdec_j, hpre, hgeti, hgetj]
        exact append_lt_append_left _ (List.Lex.rel hgt_ab)
      have h1 : ¬ (S[i + δ]'hiδ < S[j + δ]'hjδ) := not_lt_of_gt hgt_ab
      have h2 : ¬ (kmer S k i < kmer S k j) := not_lt_of_gt hkm
      have h3 : kmer S k i ≠ kmer S k j := ne_of_gt hkm
      simp only [compareOfLessAndEq, h1, h2, hne, h3, ↓reduceIte]

/-! ## Theorem 1 (`thm:lce`): Modular `StateTransitionSpec` & `Refinement` -/

/-- Operations of the sliding-window LCE data structure specification. -/
inductive SlidingLCEOp (α : Type u) : Type u where
  /-- Shift the sliding window by appending character `c`. -/
  | shift (c : α)
  /-- Query the current window length `≤ d`. -/
  | windowLen
  /-- Query `LCE(i, j)` for positions `i, j` in the current window. -/
  | lce (i j : ℕ)
  deriving DecidableEq

/-- Result types of `SlidingLCEOp`. -/
abbrev SlidingLCEOp.Result : SlidingLCEOp α → Type
  | .shift _ => Unit
  | .windowLen => ℕ
  | .lce _ _ => ℕ

/-- Abstract specification of a sliding-window LCE data structure of window capacity `d`
(`main.tex:327-330`). -/
abbrev slidingLCESpec [DecidableEq α] (d : ℕ) : StateTransitionSpec.{u, u, 0} where
  State := List α
  Op := SlidingLCEOp α
  Result := SlidingLCEOp.Result
  step S o S' a :=
    match o with
    | .shift c => S' = slideWindow d S c ∧ a = ()
    | .windowLen => S' = S ∧ a = S.length
    | .lce i j => S' = S ∧ a = lce S i j
  valid S o :=
    S.length ≤ d ∧
      match o with
      | .shift _ => True
      | .windowLen => True
      | .lce i j => i < S.length ∧ j < S.length

/-- Operations of the underlying sliding suffix tree with active point, leaf pointers, and
dynamic LCA (`main.tex`, Section 2.2: [LeonardEtAl2023], [ColeHariharan2005]). -/
inductive SlidingSuffixTreeLCAOp (α : Type u) : Type u where
  /-- Shift the sliding suffix tree by appending character `c`. -/
  | shift (c : α)
  /-- Query the current window length `≤ d`. -/
  | windowLen
  /-- Query the initial position `a = firstImplicit S` of the longest implicit suffix. -/
  | activePoint
  /-- Query an arbitrary active descendant leaf `L < a` below the locus of `S.drop a`
  (`main.tex:209, 250`). -/
  | activeLeafPtr
  /-- Query `strdepth(LCA(leaf(x), leaf(y))) = lce S x y` on explicit leaves `x, y`. -/
  | leafLcaDepth (x y : ℕ)
  deriving DecidableEq

/-- Result types of `SlidingSuffixTreeLCAOp`. -/
abbrev SlidingSuffixTreeLCAOp.Result : SlidingSuffixTreeLCAOp α → Type
  | .shift _ => Unit
  | .windowLen => ℕ
  | .activePoint => ℕ
  | .activeLeafPtr => ℕ
  | .leafLcaDepth _ _ => ℕ

/-- Abstract specification of a sliding suffix tree with active point, non-deterministic active
descendant leaf pointers, and dynamic LCA on explicit leaves (`main.tex:185-190, 250`). -/
abbrev slidingSuffixTreeLCASpec [DecidableEq α] (d : ℕ) : StateTransitionSpec.{u, u, 0} where
  State := List α
  Op := SlidingSuffixTreeLCAOp α
  Result := SlidingSuffixTreeLCAOp.Result
  step S o S' a :=
    match o with
    | .shift c => S' = slideWindow d S c ∧ a = ()
    | .windowLen => S' = S ∧ a = S.length
    | .activePoint => S' = S ∧ a = firstImplicit S
    | .activeLeafPtr =>
      S' = S ∧ a < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop a
    | .leafLcaDepth x y => S' = S ∧ a = lce S x y
  valid S o :=
    S.length ≤ d ∧
      match o with
      | .shift _ => True
      | .windowLen => True
      | .activePoint => True
      | .activeLeafPtr => firstImplicit S < S.length
      | .leafLcaDepth x y => IsLeafRepresented S x ∧ IsLeafRepresented S y

/-- Methods implementing `slidingLCESpec` on top of `slidingSuffixTreeLCASpec` via Algorithm 1
(`alg:lce`, `main.tex:288-313`). -/
@[expose] def lceMethods [DecidableEq α] (d : ℕ) :
    Methods (slidingLCESpec (α := α) d) (slidingSuffixTreeLCASpec (α := α) d)
  | .shift c => .liftBind (.shift c) fun _ => .pure ()
  | .windowLen => .liftBind .windowLen fun len => .pure len
  | .lce i j =>
    .liftBind .windowLen fun len =>
    .liftBind .activePoint fun a =>
    if i < a ∧ j < a then
      .liftBind (.leafLcaDepth i j) fun D =>
        .pure (min D (min (len - i) (len - j)))
    else
      .liftBind .activeLeafPtr fun L =>
      .liftBind (.leafLcaDepth (repMap a L i) (repMap a L j)) fun D =>
        .pure (min D (min (len - i) (len - j)))

/-- **Refinement for Theorem 1 (`thm:lce`, `main.tex:327-338`)**: Algorithm 1 refines
`slidingLCESpec d` onto `slidingSuffixTreeLCASpec d` with identity state abstraction and
invariant `S.length ≤ d`. -/
def lceRefinement [DecidableEq α] (d : ℕ) :
    Refinement (slidingLCESpec (α := α) d) (slidingSuffixTreeLCASpec (α := α) d) where
  methods := lceMethods d
  inv S := S.length ≤ d
  abs S := S
  valid {S} o hinv hv := by
    cases o with
    | shift c =>
      simp only [lceMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨⟨hinv, trivial⟩, fun _ _ _ => .pure _ _⟩
    | windowLen =>
      simp only [lceMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨⟨hinv, trivial⟩, fun _ _ _ => .pure _ _⟩
    | lce i j =>
      rcases hv with ⟨_, hi, hj⟩
      simp only [lceMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hinv, trivial⟩, fun S₁ len h1 => ?_⟩
      rcases h1 with ⟨rfl, rfl⟩
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hinv, trivial⟩, fun S₂ a h2 => ?_⟩
      rcases h2 with ⟨rfl, rfl⟩
      split_ifs with hboth
      · rw [StateTransitionSpec.demonicValid_liftBind_iff]
        exact ⟨⟨hinv, (isLeafRepresented_iff_lt_firstImplicit hi).mpr hboth.1,
          (isLeafRepresented_iff_lt_firstImplicit hj).mpr hboth.2⟩,
          fun _ _ _ => .pure _ _⟩
      · have ha : firstImplicit S₂ < S₂.length := by omega
        rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨⟨hinv, ha⟩, fun S₃ L h3 => ?_⟩
        rcases h3 with ⟨rfl, hLa, hpref⟩
        rw [StateTransitionSpec.demonicValid_liftBind_iff]
        have hL : firstImplicit S₃ < S₃.length →
            L < firstImplicit S₃ ∧ S₃.drop (firstImplicit S₃) <+: S₃.drop L :=
          fun _ => ⟨hLa, hpref⟩
        exact ⟨⟨hinv, (repMap_spec hL hi).1, (repMap_spec hL hj).1⟩,
          fun _ _ _ => .pure _ _⟩
  correct {S} o {ans S' tr} hinv hv hrun := by
    cases o with
    | shift c =>
      cases hrun with
      | liftBind _ _ r _ hstep hrest =>
        cases hrest
        rcases hstep with ⟨rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, length_slideWindow_le d S c⟩
    | windowLen =>
      cases hrun with
      | liftBind _ _ r _ hstep hrest =>
        cases hrest
        rcases hstep with ⟨rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hinv⟩
    | lce i j =>
      rcases hv with ⟨_, hi, hj⟩
      simp only [lceMethods] at hrun
      cases hrun with
      | liftBind _ _ len _ h1 hrun1 =>
        rcases h1 with ⟨h1s, h1r⟩
        cases h1s
        cases h1r
        cases hrun1 with
        | liftBind _ _ a _ h2 hrun2 =>
          rcases h2 with ⟨h2s, h2r⟩
          cases h2s
          cases h2r
          dsimp only at hrun2
          split_ifs at hrun2 with hboth
          · cases hrun2 with
            | liftBind _ _ D _ h3 hrun3 =>
              cases hrun3
              rcases h3 with ⟨h3s, h3r⟩
              cases h3s
              cases h3r
              exact ⟨⟨rfl, Nat.min_eq_left (Nat.le_min.mpr ⟨lce_le_left _ i j,
                lce_le_right _ i j⟩)⟩, hinv⟩
          · cases hrun2 with
            | liftBind _ _ L _ h3 hrun3 =>
              rcases h3 with ⟨h3s, hLa, hpref⟩
              cases h3s
              cases hrun3 with
              | liftBind _ _ D _ h4 hrun4 =>
                cases hrun4
                rcases h4 with ⟨h4s, h4r⟩
                cases h4s
                cases h4r
                exact ⟨⟨rfl, lceByRep_eq_lce (fun _ => ⟨hLa, hpref⟩)
                  (fun _ _ _ _ => rfl) hi hj⟩, hinv⟩

/-- Characterization of the invariant of `lceRefinement`. -/
theorem lceRefinement_inv [DecidableEq α] (d : ℕ) (S : List α) :
    (lceRefinement (α := α) d).inv S ↔ S.length ≤ d := by
  rfl

/-- State abstraction of `lceRefinement` is the identity on the active window. -/
@[simp] theorem lceRefinement_abs [DecidableEq α] (d : ℕ) (S : List α) :
    (lceRefinement (α := α) d).abs S = S := by
  rfl

/-- Per-operation cost profile of `slidingSuffixTreeLCASpec`: `cShift` per shift (amortized `O(1)`
over a constant-size alphabet, or `O(log σ)` over a general alphabet of size `σ`) and `cQuery` per
constant-time query primitive. -/
@[expose] def sstLCACharge {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (_ : (slidingSuffixTreeLCASpec (α := α) d).State) :
    (slidingSuffixTreeLCASpec (α := α) d).Op → ℕ
  | .shift _ => cShift
  | .windowLen => cQuery
  | .activePoint => cQuery
  | .activeLeafPtr => cQuery
  | .leafLcaDepth _ _ => cQuery

/-- Cost of `.shift` under `sstLCACharge`. -/
@[simp] theorem sstLCACharge_shift {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) (c : α) : sstLCACharge d cShift cQuery S (.shift c) = cShift := by
  rfl

/-- Cost of `.windowLen` under `sstLCACharge`. -/
@[simp] theorem sstLCACharge_windowLen {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) : sstLCACharge d cShift cQuery S .windowLen = cQuery := by
  rfl

/-- Cost of `.activePoint` under `sstLCACharge`. -/
@[simp] theorem sstLCACharge_activePoint {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) : sstLCACharge d cShift cQuery S .activePoint = cQuery := by
  rfl

/-- Cost of `.activeLeafPtr` under `sstLCACharge`. -/
@[simp] theorem sstLCACharge_activeLeafPtr {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) : sstLCACharge d cShift cQuery S .activeLeafPtr = cQuery := by
  rfl

/-- Cost of `.leafLcaDepth` under `sstLCACharge`. -/
@[simp] theorem sstLCACharge_leafLcaDepth {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) (x y : ℕ) : sstLCACharge d cShift cQuery S (.leafLcaDepth x y) = cQuery := by
  rfl

/-- Per-operation cost profile of `slidingLCESpec`: `cShift` per shift, `cQuery` per `windowLen`,
and `4 * cQuery` worst-case per `lce` query. -/
@[expose] def slidingLCECharge {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (_ : (slidingLCESpec (α := α) d).State) :
    (slidingLCESpec (α := α) d).Op → ℕ
  | .shift _ => cShift
  | .windowLen => cQuery
  | .lce _ _ => 4 * cQuery

/-- Cost of `.shift` under `slidingLCECharge`. -/
@[simp] theorem slidingLCECharge_shift {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) (c : α) : slidingLCECharge d cShift cQuery S (.shift c) = cShift := by
  rfl

/-- Cost of `.windowLen` under `slidingLCECharge`. -/
@[simp] theorem slidingLCECharge_windowLen {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) : slidingLCECharge d cShift cQuery S .windowLen = cQuery := by
  rfl

/-- Cost of `.lce` under `slidingLCECharge`. -/
@[simp] theorem slidingLCECharge_lce {α : Type u} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) (i j : ℕ) : slidingLCECharge d cShift cQuery S (.lce i j) = 4 * cQuery := by
  rfl

/-- **Theorem 1 — Modular cost refinement (`thm:lce`, `main.tex:327-338`)**:
Algorithm 1 adds zero potential and zero extra space beyond the underlying sliding suffix tree +
dynamic LCA structure, pays `cShift` per shift, and answers every LCE query with at most `4`
worst-case constant-time backend calls (`4 * cQuery`). -/
theorem lceRefinement_amortized [DecidableEq α] (d cShift cQuery : ℕ) :
    (lceRefinement (α := α) d).Amortized
      (sstLCACharge d cShift cQuery) (slidingLCECharge d cShift cQuery) (fun _ => 0) := by
  refine ⟨fun {S} o {ans S' tr} _ _ hrun => ?_⟩
  cases o with
  | shift c =>
    dsimp only [lceRefinement, lceMethods] at hrun
    cases hrun with
    | liftBind _ _ _ _ hstep hrest =>
      cases hrest
      simp [sstLCACharge, slidingLCECharge]
  | windowLen =>
    dsimp only [lceRefinement, lceMethods] at hrun
    cases hrun with
    | liftBind _ _ _ _ hstep hrest =>
      cases hrest
      simp [sstLCACharge, slidingLCECharge]
  | lce i j =>
    dsimp only [lceRefinement, lceMethods] at hrun
    cases hrun with
    | liftBind _ _ len _ h1 hrun1 =>
      rcases h1 with ⟨rfl, rfl⟩
      cases hrun1 with
      | liftBind _ _ a _ h2 hrun2 =>
        rcases h2 with ⟨rfl, rfl⟩
        dsimp only at hrun2
        split_ifs at hrun2 with hboth
        · cases hrun2 with
          | liftBind _ _ D _ h3 hrun3 =>
            cases hrun3
            simp only [StateTransitionSpec.totalCostTranscript_cons,
              StateTransitionSpec.totalCostTranscript_nil, sstLCACharge, slidingLCECharge]
            omega
        · cases hrun2 with
          | liftBind _ _ L _ h3 hrun3 =>
            rcases h3 with ⟨rfl, _, _⟩
            cases hrun3 with
            | liftBind _ _ D _ h4 hrun4 =>
              cases hrun4
              simp only [StateTransitionSpec.totalCostTranscript_cons,
                StateTransitionSpec.totalCostTranscript_nil, sstLCACharge, slidingLCECharge]
              omega

/-- **Theorem 1 — Realized client certificate (`thm:lce`, `main.tex:327-338`)**:
for any native realization `R` of `slidingSuffixTreeLCASpec d` with amortized shift cost `cShift`
and constant query cost `cQuery` (and linear space `O(d)`), the realized LCE structure has the
exact same amortized shift bound `cShift` and worst-case `4 * cQuery` LCE query bound. -/
theorem thm_lce_realized [DecidableEq α] {d cShift cQuery : ℕ}
    {C τ : Type v} {exec : Execution (slidingSuffixTreeLCASpec (α := α) d) C τ}
    (R : StateTransitionImpl (slidingSuffixTreeLCASpec (α := α) d) exec)
    {weight : τ → ℕ} {ψ : List α → C → ℕ}
    (hB : Amortized R weight ψ (sstLCACharge d cShift cQuery))
    (absR : C → List α) (hR : ∀ {S c}, R.rep S c → S = absR c) :
    Amortized ((lceRefinement (α := α) d).toModule.realize R) (total weight)
      (fun _ c => 0 + ψ (absR c) c) (slidingLCECharge d cShift cQuery) :=
  (lceRefinement_amortized d cShift cQuery).realize hB absR hR

end Papers.arxiv_2607_00389
