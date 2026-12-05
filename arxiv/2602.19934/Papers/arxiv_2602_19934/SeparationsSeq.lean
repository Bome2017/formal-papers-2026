module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.BoundedArithmeticPV0
public import Papers.arxiv_2602_19934.BoundedArithmeticStrict
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Sequence Combinators and Separation Sentences `Φ_b` and `Ψ_b`

Helper `PV_1` sequence-lookup, pigeonhole, and truncation facts inside `TPV 0`, together with the
separation sentences `Φ_b` (`phiSentence`) and `Ψ_b` (`psiSentence`) of Section 4
(`separations.tex:6-15`):

* `pvSeqFirstIdx` / `pvSeqSecondIdx` and `pvPigeonWitness`: polynomial-time index search and
  bounded pigeonhole witness symbols in `PVLang i`.
* `PV0SeqComposeFacts`: `TPV 0` algebraic laws for `pvSeqCompose`, `pvSeqFirstIdx`,
  `pvPigeonWitness`, `pvSeqApply`, and `pvSeqTrunc`.
* `phiSentence` (`Φ_b`) and `psiSentence` (`Ψ_b`) with semantic characterization theorems
  `realize_phiSentence` and `realize_psiSentence`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### `PV_1` index search and bounded pigeonhole witness symbols -/

/-- First index `k < Len(idxs)` with `(idxs)_k = j`, or `Len(idxs)` if none exists. -/
def pvSeqFirstIdxFn (idxs j : ℕ) : ℕ :=
  let l := pvSeqDecode idxs
  ((List.range l.length).find? (fun k => decide (l.getD k 0 = j))).getD l.length

theorem computableInPolyTime_pvSeqFirstIdxFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqFirstIdxFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have h1 := ComputableInPolyTime.fst encNat encNat
  have h2 := ComputableInPolyTime.snd encNat encNat
  have hdec := computableInPolyTime_pvSeqDecode.comp h1
  have hlen := (ComputableInPolyTime.length_list encNat).comp hdec
  have hrng := ComputableInPolyTime.range.comp hlen
  have hfind : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (pvSeqDecode p.1).length).find?
        (fun k => decide ((pvSeqDecode p.1).getD k 0 = p.2)))
      (encPair encNat encNat) (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput hrng ?_
    have hp := ComputableInPolyTime.fst (encPair encNat encNat) encUnary
    have hk := ComputableInPolyTime.snd (encPair encNat encNat) encUnary
    have hget := ComputableInPolyTime.listGetDWithInput (hdec.comp hp) hk 0
    exact ComputableInPolyTime.decide_eq' hget (h2.comp hp)
  exact ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.optionGetDWithInput hfind hlen)

/-- `PV_1` symbol for `pvSeqFirstIdxFn`. -/
def pvSeqFirstIdx (i : ℕ) : PVFunc i 2 :=
  pvBinary pvSeqFirstIdxFn computableInPolyTime_pvSeqFirstIdxFn

theorem pvSeqFirstIdx_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqFirstIdx i).fn v = pvSeqFirstIdxFn (v 0) (v 1) := by
  rw [pvSeqFirstIdx, pvBinary_fn]

/-- First index `k > pvSeqFirstIdxFn idxs j` with `k < Len(idxs)` and `(idxs)_k = j`, or
`Len(idxs)` if none exists. -/
def pvSeqSecondIdxFn (idxs j : ℕ) : ℕ :=
  let l := pvSeqDecode idxs
  let r₁ := pvSeqFirstIdxFn idxs j
  ((List.range l.length).find? (fun k => decide (r₁ < k) && decide (l.getD k 0 = j))).getD l.length

theorem computableInPolyTime_pvSeqSecondIdxFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqSecondIdxFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have h1 := ComputableInPolyTime.fst encNat encNat
  have h2 := ComputableInPolyTime.snd encNat encNat
  have hdec := computableInPolyTime_pvSeqDecode.comp h1
  have hlen := (ComputableInPolyTime.length_list encNat).comp hdec
  have hrng := ComputableInPolyTime.range.comp hlen
  have hr1 := computableInPolyTime_pvSeqFirstIdxFn
  have hfind : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (pvSeqDecode p.1).length).find?
        (fun k => decide (pvSeqFirstIdxFn p.1 p.2 < k) &&
          decide ((pvSeqDecode p.1).getD k 0 = p.2)))
      (encPair encNat encNat) (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput hrng ?_
    have hp := ComputableInPolyTime.fst (encPair encNat encNat) encUnary
    have hk := ComputableInPolyTime.snd (encPair encNat encNat) encUnary
    have hget := ComputableInPolyTime.listGetDWithInput (hdec.comp hp) hk 0
    have hr1p := ComputableInPolyTime.binary_add.comp ((hr1.comp hp).prod (.const 1))
    have hlt : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => decide (pvSeqFirstIdxFn q.1.1 q.1.2 < q.2))
        (encPair (encPair encNat encNat) encUnary) encBool :=
      (ComputableInPolyTime.binary_le.comp
        (hr1p.prod (ComputableInPolyTime.unary_to_binary.comp hk))).of_enc_eq fun q =>
          congrArg encBool (by by_cases h : pvSeqFirstIdxFn q.1.1 q.1.2 < q.2 <;> simp)
    exact ComputableInPolyTime.bool_and' hlt (ComputableInPolyTime.decide_eq' hget (h2.comp hp))
  exact ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.optionGetDWithInput hfind hlen)

/-- `PV_1` symbol for `pvSeqSecondIdxFn`. -/
def pvSeqSecondIdx (i : ℕ) : PVFunc i 2 :=
  pvBinary pvSeqSecondIdxFn computableInPolyTime_pvSeqSecondIdxFn

theorem pvSeqSecondIdx_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqSecondIdx i).fn v = pvSeqSecondIdxFn (v 0) (v 1) := by
  rw [pvSeqSecondIdx, pvBinary_fn]

private theorem find?_range_minimal {n : ℕ} {p : ℕ → Bool} {r : ℕ}
    (hf : (List.range n).find? p = some r) {k : ℕ} (hk : k < r) : p k = false := by
  have hrm : r < n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
  have hsplit : List.range n = List.range r ++ (List.range n).drop r := by
    conv_lhs => rw [← List.take_append_drop r (List.range n)]
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    simp
  rw [hsplit, List.find?_append] at hf
  cases hpref : (List.range r).find? p with
  | none => exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hpref k (List.mem_range.mpr hk))
  | some r0 =>
    rw [hpref, Option.some_or] at hf
    have hr0lt : r0 < r := List.mem_range.mp (List.mem_of_find?_eq_some hpref)
    have hr0eq : r0 = r := Option.some.inj hf
    omega

private theorem pvSeqFirstIdxFn_spec (ys idxs len cap j : ℕ) :
    (pvSeqFirstIdxFn idxs j < pvSeqLenFn idxs →
      pvSeqGetFn idxs (pvSeqFirstIdxFn idxs j) = j ∧
      (pvSeqLenFn ys = pvSeqLenFn idxs → j < min len cap.size →
        pvSeqGetFn (pvSeqComposeFn ys idxs len cap) j = pvSeqGetFn ys (pvSeqFirstIdxFn idxs j) ∨
        (pvSeqFirstIdxFn idxs j < pvSeqSecondIdxFn idxs j ∧
          pvSeqSecondIdxFn idxs j < pvSeqLenFn idxs ∧
          pvSeqGetFn idxs (pvSeqSecondIdxFn idxs j) = j))) ∧
    (¬pvSeqFirstIdxFn idxs j < pvSeqLenFn idxs →
      ∀ k < pvSeqLenFn idxs, pvSeqGetFn idxs k ≠ j) := by
  set l := pvSeqDecode idxs
  have hfiDef : pvSeqFirstIdxFn idxs j =
      ((List.range l.length).find? (fun k => decide (l.getD k 0 = j))).getD l.length := rfl
  rcases Option.eq_none_or_eq_some ((List.range l.length).find? (fun k => decide (l.getD k 0 = j)))
    with hf | ⟨r, hf⟩
  · have hfi : pvSeqFirstIdxFn idxs j = l.length := by rw [hfiDef, hf]; rfl
    rw [hfi, pvSeqLenFn_eq]
    refine ⟨fun h => absurd h (lt_irrefl _), fun _ k hk heq => ?_⟩
    rw [pvSeqGetFn_eq] at heq
    have hnone := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
    simp only [decide_eq_true_eq] at hnone
    exact hnone heq
  · have hfi : pvSeqFirstIdxFn idxs j = r := by rw [hfiDef, hf]; rfl
    have hrlt : r < l.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hrval : l.getD r 0 = j :=
      of_decide_eq_true (List.find?_some (p := fun k => decide (l.getD k 0 = j)) hf)
    have hsiDef : pvSeqSecondIdxFn idxs j =
        ((List.range l.length).find?
          (fun k => decide (r < k) && decide (l.getD k 0 = j))).getD l.length := by
      simp only [pvSeqSecondIdxFn, hfi]; rfl
    rw [hfi]
    refine ⟨fun _ => ⟨by rw [pvSeqGetFn_eq]; exact hrval, fun hlen hj => ?_⟩,
      fun hnot => absurd hrlt (by rwa [pvSeqLenFn_eq] at hnot)⟩
    have hcomp := pvSeqGetFn_compose_of_mem (ys := ys) (idxs := idxs) (len := len) (cap := cap)
      (j := j) hlen hj ⟨r, by rw [pvSeqLenFn_eq]; exact hrlt, by rw [pvSeqGetFn_eq]; exact hrval⟩
    obtain ⟨r', hr'lt, hr'val, hr'eq⟩ := hcomp
    rw [pvSeqLenFn_eq] at hr'lt
    rw [pvSeqGetFn_eq] at hr'val
    by_cases hrr' : r' = r
    · left; rw [← hrr']; exact hr'eq
    · right
      have hmin : r < r' := by
        rcases lt_or_gt_of_ne hrr' with hlt | hgt
        · exfalso
          have hfalse := find?_range_minimal hf hlt
          simp only [decide_eq_false_iff_not] at hfalse
          exact hfalse hr'val
        · exact hgt
      rcases Option.eq_none_or_eq_some ((List.range l.length).find?
          (fun k => decide (r < k) && decide (l.getD k 0 = j))) with hf2 | ⟨r2, hf2⟩
      · exfalso
        have hnone := List.find?_eq_none.mp hf2 r' (List.mem_range.mpr hr'lt)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnone
        exact hnone ⟨hmin, hr'val⟩
      · have hr2lt : r2 < l.length := List.mem_range.mp (List.mem_of_find?_eq_some hf2)
        have hr2p := List.find?_some
          (p := fun k => decide (r < k) && decide (l.getD k 0 = j)) hf2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr2p
        have hsi : pvSeqSecondIdxFn idxs j = r2 := by rw [hsiDef, hf2]; rfl
        rw [hsi, pvSeqLenFn_eq, pvSeqGetFn_eq]
        exact ⟨hr2p.1, hr2lt, hr2p.2⟩

/-- Polynomial-time bounded pigeonhole witness: given `(idxs, B, j)`, returns `pvPair(k, r)`
witnessing an out-of-range entry (`B ≤ idxs_k`), a hit (`idxs_k = j`), or a duplicate
(`r < k ∧ idxs_r = idxs_k`). -/
def pvPigeonWitnessFn (idxs B j : ℕ) : ℕ :=
  let l := pvSeqDecode idxs
  match (List.range l.length).find? (fun k =>
      decide (B ≤ l.getD k 0) || decide (l.getD k 0 = j)) with
  | some k => pvPairFn k 0
  | none =>
    let pairs := (List.range l.length).flatMap (fun k => (List.range k).map (fun r => (k, r)))
    match pairs.find? (fun kr => decide (l.getD kr.2 0 = l.getD kr.1 0)) with
    | some kr => pvPairFn kr.1 kr.2
    | none => 0

theorem computableInPolyTime_pvPigeonWitnessFn :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => pvPigeonWitnessFn p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := by
  let enc3 := encPair encNat (encPair encNat encNat)
  have h1 := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have h2 := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).fst'
  have h3 := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).snd'
  have hdec := computableInPolyTime_pvSeqDecode.comp h1
  have hlen := (ComputableInPolyTime.length_list encNat).comp hdec
  have hrng := ComputableInPolyTime.range.comp hlen
  have hfind1 : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => (List.range (pvSeqDecode p.1).length).find?
        (fun k => decide (p.2.1 ≤ (pvSeqDecode p.1).getD k 0) ||
          decide ((pvSeqDecode p.1).getD k 0 = p.2.2)))
      enc3 (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput hrng ?_
    have hp := ComputableInPolyTime.fst enc3 encUnary
    have hk := ComputableInPolyTime.snd enc3 encUnary
    have hget := ComputableInPolyTime.listGetDWithInput (hdec.comp hp) hk 0
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.binary_le.comp ((h2.comp hp).prod hget))
      (ComputableInPolyTime.decide_eq' hget (h3.comp hp))
  have hpairs : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        (List.range (pvSeqDecode p.1).length).flatMap
          (fun k => (List.range k).map (fun r => (k, r))))
      enc3 (encList (encPair encUnary encUnary)) := by
    have hinner : ComputableInPolyTime
        (fun k : ℕ => (List.range k).map (fun r => (k, r)))
        encUnary (encList (encPair encUnary encUnary)) :=
      ComputableInPolyTime.mapWithInput ComputableInPolyTime.range ComputableInPolyTime.id'
    exact (ComputableInPolyTime.flatten (encPair encUnary encUnary)).comp
      ((ComputableInPolyTime.map hinner).comp hrng)
  have hfind2 : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        ((List.range (pvSeqDecode p.1).length).flatMap
          (fun k => (List.range k).map (fun r => (k, r)))).find?
          (fun kr => decide ((pvSeqDecode p.1).getD kr.2 0 = (pvSeqDecode p.1).getD kr.1 0)))
      enc3 (encOption (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.findWithInput hpairs ?_
    have hp := ComputableInPolyTime.fst enc3 (encPair encUnary encUnary)
    have hkr := ComputableInPolyTime.snd enc3 (encPair encUnary encUnary)
    have hget1 := ComputableInPolyTime.listGetDWithInput (hdec.comp hp) hkr.fst' 0
    have hget2 := ComputableInPolyTime.listGetDWithInput (hdec.comp hp) hkr.snd' 0
    exact ComputableInPolyTime.decide_eq' hget2 hget1
  have hbr2 : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        match ((List.range (pvSeqDecode p.1).length).flatMap
            (fun k => (List.range k).map (fun r => (k, r)))).find?
            (fun kr => decide ((pvSeqDecode p.1).getD kr.2 0 = (pvSeqDecode p.1).getD kr.1 0)) with
        | some kr => pvPairFn kr.1 kr.2
        | none => 0)
      enc3 encNat := by
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => pvPairFn q.2.1 q.2.2)
        (encPair enc3 (encPair encUnary encUnary)) encNat :=
      computableInPolyTime_pvPairFn.comp
        ((ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd enc3 (encPair encUnary encUnary)).fst')).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd enc3 (encPair encUnary encUnary)).snd')))
    have helim := ComputableInPolyTime.optionElimWithInput (body := fun _ kr => pvPairFn kr.1 kr.2)
      hfind2 (.const (encOut := encNat) 0) hbody
    convert helim using 1
    funext p; cases ((List.range (pvSeqDecode p.1).length).flatMap
      (fun k => (List.range k).map (fun r => (k, r)))).find?
      (fun kr => decide ((pvSeqDecode p.1).getD kr.2 0 = (pvSeqDecode p.1).getD kr.1 0)) <;> rfl
  have hbody1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ => pvPairFn q.2 0) (encPair enc3 encUnary) encNat :=
    computableInPolyTime_pvPairFn.comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)).prod
        (.const (encOut := encNat) 0))
  have helim := ComputableInPolyTime.optionElimWithInput (body := fun _ k => pvPairFn k 0)
    hfind1 hbr2 hbody1
  convert helim using 1
  funext p; unfold pvPigeonWitnessFn; dsimp only
  cases (List.range (pvSeqDecode p.1).length).find?
    (fun k => decide (p.2.1 ≤ (pvSeqDecode p.1).getD k 0) ||
      decide ((pvSeqDecode p.1).getD k 0 = p.2.2)) <;> rfl

/-- `PV_1` symbol for `pvPigeonWitnessFn`. -/
def pvPigeonWitness (i : ℕ) : PVFunc i 3 :=
  pvTernary pvPigeonWitnessFn computableInPolyTime_pvPigeonWitnessFn

theorem pvPigeonWitness_fn (i : ℕ) (v : Fin 3 → ℕ) :
    (pvPigeonWitness i).fn v = pvPigeonWitnessFn (v 0) (v 1) (v 2) := by
  rw [pvPigeonWitness, pvTernary_fn]

private theorem pvPigeonWitnessFn_spec {idxs B j : ℕ}
    (hj : j < B) (hB : B ≤ pvSeqLenFn idxs) :
    let w := pvPigeonWitnessFn idxs B j
    let k := pvFstFn w
    let r := pvSndFn w
    k < pvSeqLenFn idxs ∧
      (B ≤ pvSeqGetFn idxs k ∨ pvSeqGetFn idxs k = j ∨
        (r < k ∧ pvSeqGetFn idxs r = pvSeqGetFn idxs k)) := by
  simp only [pvPigeonWitnessFn, pvSeqLenFn_eq, pvSeqGetFn_eq] at hB ⊢
  set l := pvSeqDecode idxs
  cases hf1 : (List.range l.length).find?
      (fun k => decide (B ≤ l.getD k 0) || decide (l.getD k 0 = j)) with
  | some k =>
    have hklt : k < l.length := List.mem_range.mp (List.mem_of_find?_eq_some hf1)
    have hkp := List.find?_some
      (p := fun k => decide (B ≤ l.getD k 0) || decide (l.getD k 0 = j)) hf1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hkp
    rw [pvFstFn_pair]
    exact ⟨hklt, hkp.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  | none =>
    have hnone1 : ∀ k < l.length, l.getD k 0 < B ∧ l.getD k 0 ≠ j := by
      intro k hk
      have h := List.find?_eq_none.mp hf1 k (List.mem_range.mpr hk)
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h
      exact h
    set pairs := (List.range l.length).flatMap (fun k => (List.range k).map (fun r => (k, r)))
    cases hf2 : pairs.find? (fun kr => decide (l.getD kr.2 0 = l.getD kr.1 0)) with
    | some kr =>
      have hmem := List.mem_of_find?_eq_some hf2
      have heq : l.getD kr.2 0 = l.getD kr.1 0 :=
        of_decide_eq_true (List.find?_some
          (p := fun kr : ℕ × ℕ => decide (l.getD kr.2 0 = l.getD kr.1 0)) hf2)
      obtain ⟨k, hk, hmem2⟩ := List.mem_flatMap.mp hmem
      obtain ⟨r, hr, hkr⟩ := List.mem_map.mp hmem2
      cases hkr
      rw [pvFstFn_pair, pvSndFn_pair]
      exact ⟨List.mem_range.mp hk, Or.inr (Or.inr ⟨List.mem_range.mp hr, heq⟩)⟩
    | none =>
      exfalso
      have hinj : Set.InjOn (fun k : ℕ => l.getD k 0) (Finset.range l.length : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (b, a) ∈ pairs := List.mem_flatMap.mpr
            ⟨b, List.mem_range.mpr hb, List.mem_map.mpr ⟨a, List.mem_range.mpr hlt, rfl⟩⟩
          have h := List.find?_eq_none.mp hf2 (b, a) hmem
          simp only [decide_eq_true_eq] at h
          exact h hab
        · have hmem : (a, b) ∈ pairs := List.mem_flatMap.mpr
            ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨b, List.mem_range.mpr hgt, rfl⟩⟩
          have h := List.find?_eq_none.mp hf2 (a, b) hmem
          simp only [decide_eq_true_eq] at h
          exact h hab.symm
      have hsub : (Finset.range l.length).image (fun k => l.getD k 0) ⊆
          (Finset.range B).erase j := by
        intro v hv
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
        have hk' := hnone1 k (Finset.mem_range.mp hk)
        exact Finset.mem_erase.mpr ⟨hk'.2, Finset.mem_range.mpr hk'.1⟩
      have hcard1 := Finset.card_image_of_injOn hinj
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at hcard2
      rw [Finset.card_range] at hcard1
      omega

/-! ### `TPV 0` algebraic facts for sequence composition, lookup, pigeonhole, and truncation -/

section PV0SeqComposeFacts

variable {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0]

private abbrev fv {m : ℕ} (r : Fin m) : (PVLang 0).Term (Fin m ⊕ Fin 0) := Term.var (Sum.inl r)

private theorem isQF_rel0 {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLe pvId t₁ t₂).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_lt0 {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLt pvId t₁ t₂).IsQF :=
  (isQF_rel0 _ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem isQF_eq0 {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (t₁ =' t₂ : (PVLang 0).Formula (Fin m)).IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem pv0_nat_rel0 (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun0 {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

theorem pv0_seqIs_compose (ys idxs len cap : M) :
    Structure.funMap (pvId.onFunction (pvSeqIs 0))
      ![Structure.funMap (pvId.onFunction (pvSeqCompose 0)) ![ys, idxs, len, cap] ] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqIs 0) ![pvFuncT pvId (pvSeqCompose 0) ![fv 0, fv 1, fv 2, fv 3] ] ='
      pvOneT pvId)
    (isQF_eq0 _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT4, realize_pvOneT, fv, Term.realize, Sum.elim_inl, pv0_nat_fun0, pvSeqIs_fn,
        pvSeqCompose_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact pvSeqIsFn_compose _ _ _ _) ![ys, idxs, len, cap]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT4,
    realize_pvOneT, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h

theorem pv0_seqLen_compose_of_le {ys idxs len cap : M}
    (hle : Structure.RelMap (pvId.onRelation PVRel.le)
      ![len, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![cap] ]) :
    Structure.funMap (pvId.onFunction (pvSeqLen 0))
      ![Structure.funMap (pvId.onFunction (pvSeqCompose 0)) ![ys, idxs, len, cap] ] = len := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 2) (pvBitLenT pvId (fv 3)) ⟹
      (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqCompose 0) ![fv 0, fv 1, fv 2, fv 3] ] ='
        fv 2))
    ((isQF_rel0 _ _).imp (isQF_eq0 _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
        BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvFuncT1, realize_pvFuncT4, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqLen_fn, pvSeqCompose_fn,
        pvBitLen_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      intro hle'
      rw [pvSeqLenFn_compose, Nat.min_eq_left hle']) ![ys, idxs, len, cap]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
    BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvFuncT1, realize_pvFuncT4, fv,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  exact h hle

theorem pv0_seqFirstIdx_hit {ys idxs len cap j : M}
    (hlen : Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![ys] =
      Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs])
    (hj1 : Structure.RelMap (pvId.onRelation PVRel.le) ![j, len] ∧ j ≠ len)
    (hj2 : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![cap] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![cap])
    (hfound : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idxs, j],
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs] ] ∧
      Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idxs, j] ≠
        Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs])
    (hdist : ∀ l k : M,
      (Structure.RelMap (pvId.onRelation PVRel.le) ![l, k] ∧ l ≠ k) →
      (Structure.RelMap (pvId.onRelation PVRel.le)
          ![k, Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs] ] ∧
        k ≠ Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs]) →
      Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, l] ≠
        Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, k]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
        ![idxs, Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idxs, j] ] = j ∧
      Structure.funMap (pvId.onFunction (pvSeqGet 0))
        ![Structure.funMap (pvId.onFunction (pvSeqCompose 0)) ![ys, idxs, len, cap], j] =
        Structure.funMap (pvId.onFunction (pvSeqGet 0))
          ![ys, Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idxs, j] ] := by
  let r1T : (PVLang 0).Term (Fin 5 ⊕ Fin 0) := pvFuncT pvId (pvSeqFirstIdx 0) ![fv 1, fv 4]
  let r2T : (PVLang 0).Term (Fin 5 ⊕ Fin 0) := pvFuncT pvId (pvSeqSecondIdx 0) ![fv 1, fv 4]
  have h := pv0_fact (M := M)
    (((pvFuncT pvId (pvSeqLen 0) ![fv 0] =' pvFuncT pvId (pvSeqLen 0) ![fv 1]) ⊓
        pvLt pvId (fv 4) (fv 2) ⊓ pvLt pvId (fv 4) (pvBitLenT pvId (fv 3)) ⊓
        pvLt pvId r1T (pvFuncT pvId (pvSeqLen 0) ![fv 1])) ⟹
      ((pvSeqGetT pvId (fv 1) r1T =' fv 4) ⊓
        ((pvSeqGetT pvId (pvFuncT pvId (pvSeqCompose 0) ![fv 0, fv 1, fv 2, fv 3]) (fv 4) ='
            pvSeqGetT pvId (fv 0) r1T) ⊔
          (pvLt pvId r1T r2T ⊓ pvLt pvId r2T (pvFuncT pvId (pvSeqLen 0) ![fv 1]) ⊓
            (pvSeqGetT pvId (fv 1) r2T =' fv 4)))))
    (((((isQF_eq0 _ _).inf (isQF_lt0 _ _)).inf (isQF_lt0 _ _)).inf (isQF_lt0 _ _)).imp
      ((isQF_eq0 _ _).inf ((isQF_eq0 _ _).sup
        (((isQF_lt0 _ _).inf (isQF_lt0 _ _)).inf (isQF_eq0 _ _))))) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvBitLenT,
        realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT2, realize_pvFuncT4, r1T, r2T, fv,
          Term.realize,
        Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqLen_fn, pvBitLen_fn, pvSeqFirstIdx_fn,
        pvSeqSecondIdx_fn, pvSeqGet_fn, pvSeqCompose_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rintro ⟨⟨⟨hl, ⟨h42, h42ne⟩⟩, ⟨h43, h43ne⟩⟩, ⟨hr, hrne⟩⟩
      have hsp := (pvSeqFirstIdxFn_spec (v 0) (v 1) (v 2) (v 3) (v 4)).1
        (Nat.lt_of_le_of_ne hr hrne)
      refine ⟨hsp.1, ?_⟩
      rcases hsp.2 hl (lt_min (Nat.lt_of_le_of_ne h42 h42ne)
          (Nat.lt_of_le_of_ne h43 h43ne)) with heq | ⟨h12, h2l, h2j⟩
      · exact Or.inl heq
      · exact Or.inr ⟨⟨⟨Nat.le_of_lt h12, Nat.ne_of_lt h12⟩,
          ⟨Nat.le_of_lt h2l, Nat.ne_of_lt h2l⟩⟩, h2j⟩) ![ys, idxs, len, cap, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvBitLenT,
      realize_pvSeqGetT,
    realize_pvFuncT1, realize_pvFuncT2, realize_pvFuncT4, r1T, r2T, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h
  obtain ⟨hr1j, hdisj⟩ := h ⟨⟨⟨hlen, hj1⟩, hj2⟩, hfound⟩
  refine ⟨hr1j, hdisj.elim id fun ⟨⟨hr12, hr2l⟩, hr2j⟩ => ?_⟩
  exact absurd (hr1j.trans hr2j.symm) (hdist _ _ hr12 hr2l)

theorem pv0_seqFirstIdx_miss {idxs j k : M}
    (hmiss : ¬(Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idxs, j],
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs] ] ∧
      Structure.funMap (pvId.onFunction (pvSeqFirstIdx 0)) ![idxs, j] ≠
        Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs]))
    (hk : Structure.RelMap (pvId.onRelation PVRel.le)
        ![k, Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs] ] ∧
      k ≠ Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, k] ≠ j := by
  have h := pv0_fact (M := M)
    (((∼(pvLt pvId (pvFuncT pvId (pvSeqFirstIdx 0) ![fv 0, fv 1])
        (pvFuncT pvId (pvSeqLen 0) ![fv 0]))) ⊓
        pvLt pvId (fv 2) (pvFuncT pvId (pvSeqLen 0) ![fv 0])) ⟹
      ∼(pvSeqGetT pvId (fv 0) (fv 2) =' fv 1))
    ((((isQF_lt0 _ _).not).inf (isQF_lt0 _ _)).imp (isQF_eq0 _ _).not) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvSeqGetT,
        realize_pvFuncT1, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel0,
        pv0_nat_fun0, pvSeqFirstIdx_fn, pvSeqLen_fn, pvSeqGet_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rintro ⟨hnot, hk1, hk2⟩
      exact (pvSeqFirstIdxFn_spec 0 (v 0) 0 0 (v 1)).2
        (fun hlt => hnot ⟨Nat.le_of_lt hlt, Nat.ne_of_lt hlt⟩) (v 2)
        (Nat.lt_of_le_of_ne hk1 hk2)) ![idxs, j, k]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvSeqGetT,
    realize_pvFuncT1, realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact h ⟨hmiss, hk⟩

theorem pv0_pigeon_lt {idxs B j : M}
    (hj : Structure.RelMap (pvId.onRelation PVRel.le) ![j, B] ∧ j ≠ B)
    (hbounds : ∀ k : M,
      (Structure.RelMap (pvId.onRelation PVRel.le)
          ![k, Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs] ] ∧
        k ≠ Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs]) →
      (Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, k], B] ∧
        Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, k] ≠ B) ∧
      Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, k] ≠ j ∧
      ∀ r : M, (Structure.RelMap (pvId.onRelation PVRel.le) ![r, k] ∧ r ≠ k) →
        Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, r] ≠
          Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![idxs, k]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs], B] ∧
      Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs] ≠ B := by
  let wT : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := pvFuncT pvId (pvPigeonWitness 0) ![fv 0, fv 1, fv 2]
  let kT : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := pvFuncT pvId (pvFst 0) ![wT]
  let rT : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := pvFuncT pvId (pvSnd 0) ![wT]
  have h := pv0_fact (M := M)
    ((pvLt pvId (fv 2) (fv 1) ⊓ pvLe pvId (fv 1) (pvFuncT pvId (pvSeqLen 0) ![fv 0])) ⟹
      (pvLt pvId kT (pvFuncT pvId (pvSeqLen 0) ![fv 0]) ⊓
        (pvLe pvId (fv 1) (pvSeqGetT pvId (fv 0) kT) ⊔
          (pvSeqGetT pvId (fv 0) kT =' fv 2) ⊔
          (pvLt pvId rT kT ⊓ (pvSeqGetT pvId (fv 0) rT =' pvSeqGetT pvId (fv 0) kT)))))
    (((isQF_lt0 _ _).inf (isQF_rel0 _ _)).imp
      ((isQF_lt0 _ _).inf (((isQF_rel0 _ _).sup (isQF_eq0 _ _)).sup
        ((isQF_lt0 _ _).inf (isQF_eq0 _ _))))) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
        realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT3, kT, rT, wT, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqLen_fn, pvPigeonWitness_fn,
        pvFst_fn, pvSnd_fn, pvSeqGet_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rintro ⟨⟨h21, h21ne⟩, h10⟩
      have hsp := pvPigeonWitnessFn_spec (idxs := v 0) (B := v 1) (j := v 2)
        (Nat.lt_of_le_of_ne h21 h21ne) h10
      refine ⟨⟨Nat.le_of_lt hsp.1, Nat.ne_of_lt hsp.1⟩, ?_⟩
      rcases hsp.2 with h1 | h2 | ⟨h3, h4⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨⟨Nat.le_of_lt h3, Nat.ne_of_lt h3⟩, h4⟩) ![idxs, B, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
    realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT3, kT, rT, wT, fv,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  rcases pv0_le_total (Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![idxs]) B with hle | hge
  · refine ⟨hle, fun heq => ?_⟩
    obtain ⟨hklt, hdisj⟩ := h ⟨hj, by rw [heq]; exact pv0_le_refl B⟩
    obtain ⟨⟨hkB, hkBne⟩, hkj, hdist⟩ := hbounds _ hklt
    rcases hdisj with (hgeB | heqj) | ⟨hrk, hdup⟩
    · exact hkBne (pv0_le_antisymm hkB hgeB)
    · exact hkj heqj
    · exact hdist _ hrk hdup
  · exfalso
    obtain ⟨hklt, hdisj⟩ := h ⟨hj, hge⟩
    obtain ⟨⟨hkB, hkBne⟩, hkj, hdist⟩ := hbounds _ hklt
    rcases hdisj with (hgeB | heqj) | ⟨hrk, hdup⟩
    · exact hkBne (pv0_le_antisymm hkB hgeB)
    · exact hkj heqj
    · exact hdist _ hrk hdup

theorem pv0_seqGet_le_seqMax {s : M}
    (his : Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![s] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![]) (j : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![s, j],
        Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![s] ] := by
  have h := pv0_fact (M := M)
    ((pvFuncT pvId (pvSeqIs 0) ![fv 0] =' pvOneT pvId) ⟹
      pvLe pvId (pvSeqGetT pvId (fv 0) (fv 1)) (pvFuncT pvId (pvSeqMax 0) ![fv 0]))
    ((isQF_eq0 _ _).imp (isQF_rel0 _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        realize_pvLe, realize_pvSeqGetT, realize_pvFuncT1, realize_pvOneT, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqIs_fn, pvOne_fn, pvSeqGet_fn,
        pvSeqMax_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro his'
      rw [pvSeqGetFn_eq]
      by_cases hj : v 1 < (pvSeqDecode (v 0)).length
      · rw [List.getD_eq_getElem _ _ hj]
        have hmax : ∀ a ∈ pvSeqDecode (v 0), a ≤ pvSeqMaxFn (v 0) := by
          have heq := pvSeqEncode_of_is his'
          have hle := pvSeqMaxFn_encode_le_iff (l := pvSeqDecode (v 0)) (M := pvSeqMaxFn (v 0))
          rw [heq] at hle
          exact hle.mp le_rfl
        exact hmax _ (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
        exact Nat.zero_le _) ![s, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_pvLe, realize_pvSeqGetT, realize_pvFuncT1, realize_pvOneT, fv,
      Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h his

theorem pv0_seqLen_apply_fst (s : M) :
    Structure.funMap (pvId.onFunction (pvSeqLen 0))
      ![Structure.funMap (pvId.onFunction (pvSeqApply (pvFst 0))) ![s] ] =
      Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![s] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqApply (pvFst 0)) ![fv 0] ] ='
      pvFuncT pvId (pvSeqLen 0) ![fv 0])
    (isQF_eq0 _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, fv,
        Term.realize, Sum.elim_inl, pv0_nat_fun0, pvSeqLen_fn, pvSeqApply_fn,
        Matrix.cons_val_fin_one]
      exact pvSeqLenFn_apply _ _) ![s]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_fin_one] using h

theorem pv0_seqGet_apply_fst {s j : M}
    (hj : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![s] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![s]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
      ![Structure.funMap (pvId.onFunction (pvSeqApply (pvFst 0))) ![s], j] =
      Structure.funMap (pvId.onFunction (pvFst 0))
        ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![s, j] ] := by
  have h := pv0_fact (M := M)
    (pvLt pvId (fv 1) (pvFuncT pvId (pvSeqLen 0) ![fv 0]) ⟹
      (pvSeqGetT pvId (pvFuncT pvId (pvSeqApply (pvFst 0)) ![fv 0]) (fv 1) ='
        pvFuncT pvId (pvFst 0) ![pvSeqGetT pvId (fv 0) (fv 1)]))
    ((isQF_lt0 _ _).imp (isQF_eq0 _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
        BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqLen_fn, pvSeqGet_fn,
        pvSeqApply_fn, pvFst_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨h1, h2⟩
      exact pvSeqGetFn_apply _ (Nat.lt_of_le_of_ne h1 h2)) ![s, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLt,
    BoundedFormula.realize_bdEqual, realize_pvSeqGetT, realize_pvFuncT1, fv,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h hj

theorem pv0_seqMax_trunc_le (w len x cap : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqMax 0))
          ![Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![w, len, x, cap] ], cap] := by
  have h := pv0_fact (M := M)
    (pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![pvFuncT pvId (pvSeqTrunc 0) ![fv 0, fv 1, fv 2, fv 3] ])
      (fv 3))
    (isQF_rel0 _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, realize_pvLe, realize_pvFuncT1, realize_pvFuncT4, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqMax_fn, pvSeqTrunc_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have his := pvSeqIsFn_trunc (v 0) (v 1) (v 2) (v 3)
      rw [← pvSeqEncode_of_is his, pvSeqMaxFn_encode_le_iff]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [← pvSeqLenFn_eq, pvSeqLenFn_trunc] at hj
      have hget : (pvSeqDecode (pvSeqTruncFn (v 0) (v 1) (v 2) (v 3)))[j]'(by
            rw [← pvSeqLenFn_eq, pvSeqLenFn_trunc]; exact hj) =
          pvSeqGetFn (pvSeqTruncFn (v 0) (v 1) (v 2) (v 3)) j := by
        rw [pvSeqGetFn_eq, List.getD_eq_getElem]
      rw [hget, pvSeqGetFn_trunc hj]
      exact Nat.min_le_right _ _) ![w, len, x, cap]
  simpa only [Formula.Realize, realize_pvLe, realize_pvFuncT1, realize_pvFuncT4, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h

theorem pv0_seqIs_trunc (w len x cap : M) :
    Structure.funMap (pvId.onFunction (pvSeqIs 0))
      ![Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![w, len, x, cap] ] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] := by
  have h := pv0_fact (M := M)
    (pvFuncT pvId (pvSeqIs 0) ![pvFuncT pvId (pvSeqTrunc 0) ![fv 0, fv 1, fv 2, fv 3] ] ='
      pvOneT pvId)
    (isQF_eq0 _ _) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT4, realize_pvOneT, fv, Term.realize, Sum.elim_inl, pv0_nat_fun0, pvSeqIs_fn,
        pvSeqTrunc_fn, pvOne_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact pvSeqIsFn_trunc _ _ _ _) ![w, len, x, cap]
  simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, realize_pvFuncT4,
    realize_pvOneT, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h

theorem pv0_seqLen_trunc_of_le {w len x cap : M}
    (hle : Structure.RelMap (pvId.onRelation PVRel.le)
      ![len, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]) :
    Structure.funMap (pvId.onFunction (pvSeqLen 0))
      ![Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![w, len, x, cap] ] = len := by
  have h := pv0_fact (M := M)
    (pvLe pvId (fv 1) (pvBitLenT pvId (fv 2)) ⟹
      (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId (pvSeqTrunc 0) ![fv 0, fv 1, fv 2, fv 3] ] ='
        fv 1))
    ((isQF_rel0 _ _).imp (isQF_eq0 _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
        BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvFuncT1, realize_pvFuncT4, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel0, pv0_nat_fun0, pvSeqLen_fn, pvSeqTrunc_fn,
        pvBitLen_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      intro hle'
      rw [pvSeqLenFn_trunc, Nat.min_eq_left hle']) ![w, len, x, cap]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
    BoundedFormula.realize_bdEqual, realize_pvBitLenT, realize_pvFuncT1, realize_pvFuncT4, fv,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  exact h hle

theorem pv0_seqGet_trunc_lt {w len x cap j : M}
    (hj1 : Structure.RelMap (pvId.onRelation PVRel.le) ![j, len] ∧ j ≠ len)
    (hj2 : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ∧
      j ≠ Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x])
    (hcap : Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j], cap]) :
    Structure.funMap (pvId.onFunction (pvSeqGet 0))
      ![Structure.funMap (pvId.onFunction (pvSeqTrunc 0)) ![w, len, x, cap], j] =
      Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![w, j] := by
  have h := pv0_fact (M := M)
    ((pvLt pvId (fv 4) (fv 1) ⊓ pvLt pvId (fv 4) (pvBitLenT pvId (fv 2)) ⊓
        pvLe pvId (pvSeqGetT pvId (fv 0) (fv 4)) (fv 3)) ⟹
      (pvSeqGetT pvId (pvFuncT pvId (pvSeqTrunc 0) ![fv 0, fv 1, fv 2, fv 3]) (fv 4) ='
        pvSeqGetT pvId (fv 0) (fv 4)))
    ((((isQF_lt0 _ _).inf (isQF_lt0 _ _)).inf (isQF_rel0 _ _)).imp (isQF_eq0 _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_pvLt, realize_pvLe, BoundedFormula.realize_bdEqual, realize_pvBitLenT,
          realize_pvSeqGetT,
        realize_pvFuncT4, fv, Term.realize, Sum.elim_inl,
        pv0_nat_rel0, pv0_nat_fun0, pvBitLen_fn, pvSeqGet_fn, pvSeqTrunc_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rintro ⟨⟨⟨h41, h41ne⟩, ⟨h42, h42ne⟩⟩, hle⟩
      have hlt : v 4 < min (v 1) (v 2).size :=
        lt_min (Nat.lt_of_le_of_ne h41 h41ne) (Nat.lt_of_le_of_ne h42 h42ne)
      rw [pvSeqGetFn_trunc hlt, Nat.min_eq_left hle]) ![w, len, x, cap, j]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pvLt, realize_pvLe, BoundedFormula.realize_bdEqual, realize_pvBitLenT,
      realize_pvSeqGetT,
    realize_pvFuncT4, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h
  exact h ⟨⟨hj1, hj2⟩, hcap⟩

end PV0SeqComposeFacts


/-! ### The separation sentences `Φ_b` and `Ψ_b` (`separations.tex:6-15`) -/

/-- The `PVLang 0` sentence `Φ_b` (`separations.tex:6-8, 14-15`):
`∀ N X, (Seq(X) = 1 ∧ Len(X) = b(|N|)) →
  ∃ Y ≤ SeqBound(N, wBnd(N)), Seq(Y) = 1 ∧ Len(Y) = b(|N|) ∧ SeqMax(Y) ≤ wBnd(N) ∧
    ∀ j < b(|N|), ∀ z ≤ wBnd(N), φ(X_j, z) → φ(X_j, Y_j)`. -/
def phiSentence (b wBnd : PVFunc 0 1) (φ : (PVLang 0).BoundedFormula (Fin 0) 2) :
    (PVLang 0).Sentence :=
  let nT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let xT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let bnT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId b ![pvBitLenT pvId nT2]
  let wBT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId wBnd ![nT2]
  let yBndT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId (pvSeqBound 0) ![nT2, wBT2]
  let prem : (PVLang 0).Formula (Fin 2) :=
    (pvFuncT pvId (pvSeqIs 0) ![xT2] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqLen 0) ![xT2] =' bnT2)
  let nT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let bnT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId b ![pvBitLenT pvId nT3]
  let wBT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId wBnd ![nT3]
  let yT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let yHdr : (PVLang 0).BoundedFormula (Fin 2) 1 :=
    (pvFuncT pvId (pvSeqIs 0) ![yT3] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqLen 0) ![yT3] =' bnT3) ⊓
      pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![yT3]) wBT3
  let nT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inl 0)
  let wBT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := pvFuncT pvId wBnd ![nT4]
  let nT5 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inl 0)
  let xT5 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inl 1)
  let bnT5 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := pvFuncT pvId b ![pvBitLenT pvId nT5]
  let yT5 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inr 0)
  let jT5 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inr 1)
  let zT5 : (PVLang 0).Term (Fin 2 ⊕ Fin 3) := Term.var (Sum.inr 2)
  let xjT5 := pvSeqGetT pvId xT5 jT5
  let yjT5 := pvSeqGetT pvId yT5 jT5
  let φZ : (PVLang 0).BoundedFormula (Fin 2) 3 :=
    substVar (Sum.elim Fin.elim0 ![xjT5, zT5]) φ
  let φY : (PVLang 0).BoundedFormula (Fin 2) 3 :=
    substVar (Sum.elim Fin.elim0 ![xjT5, yjT5]) φ
  let body : (PVLang 0).BoundedFormula (Fin 2) 1 :=
    yHdr ⊓ bdAll pvId bnT3 (bdAll pvId wBT4 (pvLt pvId jT5 bnT5 ⟹ (φZ ⟹ φY)))
  closeAllFin (prem ⟹ bdEx pvId yBndT2 body)

theorem realize_phiSentence {M : Type*} [(PVLang 0).Structure M] (b wBnd : PVFunc 0 1)
    (φ : (PVLang 0).BoundedFormula (Fin 0) 2) :
    M ⊨ phiSentence b wBnd φ ↔
      ∀ N X : M,
        let bN := Structure.funMap (pvId.onFunction b)
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ]
        let wB := Structure.funMap (pvId.onFunction wBnd) ![N]
        (Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![X] =
            Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![X] = bN) →
        ∃ Y : M,
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![Y, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![N, wB] ] ∧
          (Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![Y] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![Y] = bN ∧
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![Y], wB]) ∧
          ∀ j : M,
            (Structure.RelMap (pvId.onRelation PVRel.le) ![j, bN] ∧ j ≠ bN) →
            ∀ z : M, Structure.RelMap (pvId.onRelation PVRel.le) ![z, wB] →
              φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z] →
              φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j],
                Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y, j] ] := by
  rw [phiSentence, realize_closeAllFin]
  constructor
  · intro h N X bN wB hprem
    have hv := h ![N, X]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_bdEx, realize_bdAll, realize_pvLe, realize_pvLt,
      realize_substVar, realize_pvBitLenT, realize_pvFuncT1, realize_pvFuncT2,
        realize_pvOneT,
      Term.realize, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hv
    obtain ⟨Y, hYb, ⟨⟨hYis, hYlen⟩, hYmax⟩, hYall⟩ := hv hprem
    refine ⟨Y, hYb, ⟨hYis, hYlen, hYmax⟩, fun j hj z hz hφz => ?_⟩
    have h1 := hYall j hj.1 z hz hj
    have hsn : Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) Y) j) z = ![Y, j, z] := by
      ext r; fin_cases r <;> rfl
    simp only [hsn] at h1
    have hZ : φ.Realize (fun a : Fin 0 =>
          Term.realize (L := PVLang 0) (Sum.elim ![N, X] ![Y, j, z]) a.elim0)
          (fun r : Fin 2 => Term.realize (L := PVLang 0) (Sum.elim ![N, X] ![Y, j, z])
            (![pvFuncT pvId (pvSeqGet 0) ![Term.var (Sum.inl 1), Term.var (Sum.inr 1)],
              Term.var (Sum.inr 2)] r)) ↔
        φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z] :=
      iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvFuncT2]))
    have hY : φ.Realize (fun a : Fin 0 =>
          Term.realize (L := PVLang 0) (Sum.elim ![N, X] ![Y, j, z]) a.elim0)
          (fun r : Fin 2 => Term.realize (L := PVLang 0) (Sum.elim ![N, X] ![Y, j, z])
            (![pvFuncT pvId (pvSeqGet 0) ![Term.var (Sum.inl 1), Term.var (Sum.inr 1)],
              pvFuncT pvId (pvSeqGet 0) ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] ] r)) ↔
        φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j],
          Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y, j] ] :=
      iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvFuncT2]))
    exact hY.mp (h1 (hZ.mpr hφz))
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_bdEx, realize_bdAll, realize_pvLe, realize_pvLt,
      realize_substVar, realize_pvBitLenT, realize_pvFuncT1, realize_pvFuncT2,
        realize_pvOneT,
      Term.realize, Sum.elim_inl, Sum.elim_inr]
    intro hprem
    obtain ⟨Y, hYb, ⟨hYis, hYlen, hYmax⟩, hYall⟩ := h (v 0) (v 1) hprem
    refine ⟨Y, hYb, ⟨⟨hYis, hYlen⟩, hYmax⟩, fun j _ z hz hj hφz => ?_⟩
    have hsn : Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) Y) j) z = ![Y, j, z] := by
      ext r; fin_cases r <;> rfl
    simp only [hsn] at hφz ⊢
    have hZ : φ.Realize (fun a : Fin 0 =>
          Term.realize (L := PVLang 0) (Sum.elim v ![Y, j, z]) a.elim0)
          (fun r : Fin 2 => Term.realize (L := PVLang 0) (Sum.elim v ![Y, j, z])
            (![pvFuncT pvId (pvSeqGet 0) ![Term.var (Sum.inl 1), Term.var (Sum.inr 1)],
              Term.var (Sum.inr 2)] r)) ↔
        φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![v 1, j], z] :=
      iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvFuncT2]))
    have hY : φ.Realize (fun a : Fin 0 =>
          Term.realize (L := PVLang 0) (Sum.elim v ![Y, j, z]) a.elim0)
          (fun r : Fin 2 => Term.realize (L := PVLang 0) (Sum.elim v ![Y, j, z])
            (![pvFuncT pvId (pvSeqGet 0) ![Term.var (Sum.inl 1), Term.var (Sum.inr 1)],
              pvFuncT pvId (pvSeqGet 0) ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] ] r)) ↔
        φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![v 1, j],
          Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y, j] ] :=
      iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvFuncT2]))
    exact hY.mpr (hYall j hj z hz (hZ.mp hφz))

/-- The `PVLang 0` sentence `Ψ_b` (`separations.tex:9-15`):
`∀ N X, (Seq(X) = 1 ∧ Len(X) = b(|N|)) →
  (∃ j < b(|N|), ∀ z ≤ wBnd(N), ¬φ(X_j, z)) ∨
  (∃ Y ≤ SeqBound(N, wBnd(N)), Seq(Y) = 1 ∧ Len(Y) = b(|N|) ∧ SeqMax(Y) ≤ wBnd(N) ∧
    ∀ j < b(|N|), φ(X_j, Y_j))`. -/
def psiSentence (b wBnd : PVFunc 0 1) (φ : (PVLang 0).BoundedFormula (Fin 0) 2) :
    (PVLang 0).Sentence :=
  let nT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let xT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let bnT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId b ![pvBitLenT pvId nT2]
  let wBT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId wBnd ![nT2]
  let yBndT2 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId (pvSeqBound 0) ![nT2, wBT2]
  let prem : (PVLang 0).Formula (Fin 2) :=
    (pvFuncT pvId (pvSeqIs 0) ![xT2] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqLen 0) ![xT2] =' bnT2)
  let nT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let bnT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId b ![pvBitLenT pvId nT3]
  let wBT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId wBnd ![nT3]
  let jT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let xT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inl 1)
  let jT4A : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 0)
  let zT4A : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 1)
  let optA : (PVLang 0).Formula (Fin 2) :=
    bdEx pvId bnT2 (pvLt pvId jT3 bnT3 ⊓
      bdAll pvId wBT3 (∼(substVar (Sum.elim Fin.elim0 ![pvSeqGetT pvId xT4 jT4A, zT4A]) φ)))
  let yT3 : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let yHdr : (PVLang 0).BoundedFormula (Fin 2) 1 :=
    (pvFuncT pvId (pvSeqIs 0) ![yT3] =' pvOneT pvId) ⊓
      (pvFuncT pvId (pvSeqLen 0) ![yT3] =' bnT3) ⊓
      pvLe pvId (pvFuncT pvId (pvSeqMax 0) ![yT3]) wBT3
  let nT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inl 0)
  let bnT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := pvFuncT pvId b ![pvBitLenT pvId nT4]
  let yT4 : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 0)
  let jT4B : (PVLang 0).Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 1)
  let optB : (PVLang 0).Formula (Fin 2) :=
    bdEx pvId yBndT2 (yHdr ⊓ bdAll pvId bnT3 (pvLt pvId jT4B bnT4 ⟹
      substVar (Sum.elim Fin.elim0 ![pvSeqGetT pvId xT4 jT4B, pvSeqGetT pvId yT4 jT4B]) φ))
  closeAllFin (prem ⟹ (optA ⊔ optB))

theorem realize_psiSentence {M : Type*} [(PVLang 0).Structure M] (b wBnd : PVFunc 0 1)
    (φ : (PVLang 0).BoundedFormula (Fin 0) 2) :
    M ⊨ psiSentence b wBnd φ ↔
      ∀ N X : M,
        let bN := Structure.funMap (pvId.onFunction b)
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ]
        let wB := Structure.funMap (pvId.onFunction wBnd) ![N]
        (Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![X] =
            Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
          Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![X] = bN) →
        (∃ j : M, (Structure.RelMap (pvId.onRelation PVRel.le) ![j, bN] ∧ j ≠ bN) ∧
            ∀ z : M, Structure.RelMap (pvId.onRelation PVRel.le) ![z, wB] →
              ¬φ.Realize Fin.elim0
                ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j], z]) ∨
        (∃ Y : M,
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![Y, Structure.funMap (pvId.onFunction (pvSeqBound 0)) ![N, wB] ] ∧
          (Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![Y] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
            Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![Y] = bN ∧
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSeqMax 0)) ![Y], wB]) ∧
          ∀ j : M,
            (Structure.RelMap (pvId.onRelation PVRel.le) ![j, bN] ∧ j ≠ bN) →
            φ.Realize Fin.elim0 ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j],
              Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![Y, j] ]) := by
  rw [psiSentence, realize_closeAllFin]
  have hsn2 : ∀ a b' : M, Fin.snoc (Fin.snoc (default : Fin 0 → M) a) b' = ![a, b'] := by
    intro a b'; ext r; fin_cases r <;> rfl
  constructor
  · intro h N X bN wB hprem
    have hv := h ![N, X]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_bdEx, realize_bdAll, realize_pvLe, realize_pvLt, realize_substVar, realize_pvBitLenT,
      realize_pvFuncT1, realize_pvFuncT2, realize_pvOneT, Term.realize,
        Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
    rcases hv hprem with ⟨j, _, hj, hall⟩ | ⟨Y, hYb, ⟨⟨hYis, hYlen⟩, hYmax⟩, hall⟩
    · left
      refine ⟨j, hj, fun z hz hφ => ?_⟩
      have h1 := hall z hz
      rw [hsn2] at h1
      apply h1
      refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvSeqGetT]))).mpr hφ
    · right
      refine ⟨Y, hYb, ⟨hYis, hYlen, hYmax⟩, fun j hj => ?_⟩
      have h1 := hall j hj.1 hj
      rw [hsn2] at h1
      exact (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvSeqGetT]))).mp h1
  · intro h v
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_bdEx, realize_bdAll, realize_pvLe, realize_pvLt, realize_substVar, realize_pvBitLenT,
      realize_pvFuncT1, realize_pvFuncT2, realize_pvOneT, Term.realize,
        Sum.elim_inl,
      Sum.elim_inr]
    intro hprem
    rcases h (v 0) (v 1) hprem with ⟨j, hj, hall⟩ | ⟨Y, hYb, ⟨hYis, hYlen, hYmax⟩, hall⟩
    · left
      refine ⟨j, hj.1, hj, fun z hz hφ => ?_⟩
      rw [hsn2] at hφ
      apply hall z hz
      exact (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvSeqGetT]))).mp hφ
    · right
      refine ⟨Y, hYb, ⟨⟨hYis, hYlen⟩, hYmax⟩, fun j _ hj => ?_⟩
      rw [hsn2]
      exact (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;> simp [realize_pvSeqGetT]))).mpr (hall j hj)

end Papers.arxiv_2602_19934
