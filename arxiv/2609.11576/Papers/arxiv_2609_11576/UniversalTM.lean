module

public import Papers.arxiv_2609_11576.PrependTM0
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.TuringMachine.PostTuringMachine

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Computable Universal `TM0` to `FinWangSystem` Reduction

Constructs a primitive recursive function `codeToFinWang : Nat.Partrec.Code × ℕ → FinWangSystem`
combining `univFinTM0`, `prependInput`, and `tm0EmptyWang` via list-encoded tile indices, and
proves the effective periodic domino equivalence:
`(q.1.eval q.2).Dom ↔ TilesTorus (codeToFinWang q).toWangSystem`.

## Main declarations

- `Papers.arxiv_2609_11576.codeToFinWang`: computable map producing `D_M` from `(c, x)`.
- `Papers.arxiv_2609_11576.primrec_codeToFinWang`,
  `Papers.arxiv_2609_11576.computable_codeToFinWang`: computability witnesses.
- `Papers.arxiv_2609_11576.tilesTorus_codeToFinWang_iff`: halting equivalence for `codeToFinWang`.
-/

public section

namespace Papers.arxiv_2609_11576

open SymbolicDynamics.FullShift Turing

/-! ### 1. Numeric Encoding of `PrependState` and Raw Transition Step -/

section RawMachine

private def stateEncode (n : ℕ) :
    PrependState (Fin (univStateCardPred + 1)) n →
      Fin (1 + 2 * n + (univStateCardPred + 1))
  | .init => ⟨0, by omega⟩
  | .stepMove i => ⟨1 + 2 * i.1, by omega⟩
  | .stepWrite i => ⟨2 + 2 * i.1, by omega⟩
  | .run q => ⟨1 + 2 * n + q.1, by omega⟩

private noncomputable def stateDecode (n : ℕ) (k : ℕ) :
    PrependState (Fin (univStateCardPred + 1)) n :=
  match k with
  | 0 => .init
  | m + 1 =>
    if hm : m < 2 * n then
      if m.bodd then .stepWrite ⟨m.div2, by have := Nat.div2_val m; omega⟩
      else .stepMove ⟨m.div2, by have := Nat.div2_val m; omega⟩
    else
      let r := m - 2 * n
      if hr : r < univStateCardPred + 1 then .run ⟨r, hr⟩ else .init

private lemma stateDecode_stateEncode (n : ℕ)
    (s : PrependState (Fin (univStateCardPred + 1)) n) :
    stateDecode n (stateEncode n s).1 = s := by
  cases s with
  | init => rfl
  | stepMove i =>
    have h1 : 1 + 2 * i.1 = (2 * i.1) + 1 := by omega
    have hm : 2 * i.1 < 2 * n := by omega
    have hb : (2 * i.1).bodd = false := by simp [Nat.bodd_mul]
    have hd : (2 * i.1).div2 = i.1 := by rw [Nat.div2_val]; omega
    simp only [stateEncode, stateDecode, h1, hm, ↓reduceDIte, hb, Bool.false_eq_true, ↓reduceIte]
    congr 1; exact Fin.ext hd
  | stepWrite i =>
    have h1 : 2 + 2 * i.1 = (2 * i.1 + 1) + 1 := by omega
    have hm : 2 * i.1 + 1 < 2 * n := by omega
    have hb : (2 * i.1 + 1).bodd = true := by simp [Nat.bodd_succ, Nat.bodd_mul]
    have hd : (2 * i.1 + 1).div2 = i.1 := by rw [Nat.div2_val]; omega
    simp only [stateEncode, stateDecode, h1, hm, ↓reduceDIte, hb, ↓reduceIte]
    congr 1; exact Fin.ext hd
  | run q =>
    have h1 : 1 + 2 * n + q.1 = (2 * n + q.1) + 1 := by omega
    have hm : ¬ (2 * n + q.1 < 2 * n) := by omega
    have hr : (2 * n + q.1) - 2 * n = q.1 := by omega
    simp only [stateEncode, stateDecode, h1, hm, ↓reduceDIte, hr, q.2]

private lemma stateEncode_stateDecode (n k : ℕ)
    (hk : k < 1 + 2 * n + (univStateCardPred + 1)) :
    (stateEncode n (stateDecode n k)).1 = k := by
  rcases k with - | m
  · rfl
  · simp only [stateDecode]
    split_ifs with hm hb hr
    · have hmod := Nat.mod_two_of_bodd m
      rw [hb, Bool.toNat_true] at hmod
      simp only [stateEncode]; rw [Nat.div2_val]; omega
    · have hmod := Nat.mod_two_of_bodd m
      rw [Bool.eq_false_iff.mpr hb, Bool.toNat_false] at hmod
      simp only [stateEncode]; rw [Nat.div2_val]; omega
    · simp only [stateEncode]; omega
    · omega

private noncomputable def stepRaw (l : List ℕ) (q a : ℕ) : Option (ℕ × Bool × ℕ) :=
  let n := l.length
  let rev := l.reverse
  match q with
  | 0 =>
    if 0 < n then
      some (if 1 < n then 3 else 1 + 2 * n, false, rev.getD 0 0)
    else
      ((univFinMatrix[0]?.bind (·[a]?)).join).map fun p ↦ (1 + 2 * n + p.1, p.2)
  | m + 1 =>
    if m < 2 * n then
      if m.bodd then
        some (if m.div2 + 1 < n then 1 + 2 * (m.div2 + 1) else 1 + 2 * n,
          false, rev.getD m.div2 0)
      else
        some (m + 2, true, 0)
    else
      ((univFinMatrix[m - 2 * n]?.bind (·[a]?)).join).map fun p ↦ (1 + 2 * n + p.1, p.2)

private lemma primrec_stepRaw :
    Primrec (fun p : List ℕ × ℕ × ℕ ↦ stepRaw p.1 p.2.1 p.2.2) := by
  let l : List ℕ × ℕ × ℕ → List ℕ := Prod.fst
  let q : List ℕ × ℕ × ℕ → ℕ := fun p ↦ p.2.1
  let a : List ℕ × ℕ × ℕ → ℕ := fun p ↦ p.2.2
  have hl : Primrec l := Primrec.fst
  have hq : Primrec q := Primrec.fst.comp Primrec.snd
  have ha : Primrec a := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun p ↦ (l p).length) := Primrec.list_length.comp hl
  have hrev : Primrec (fun p ↦ (l p).reverse) := Primrec.list_reverse.comp hl
  have hget : Primrec₂ (fun p k ↦ (l p).reverse.getD k 0) :=
    Primrec₂.mk <| (Primrec.list_getD 0).comp (hrev.comp Primrec.fst) Primrec.snd
  have hmat : Primrec₂ (fun (p : List ℕ × ℕ × ℕ) (r : ℕ) ↦
      ((univFinMatrix[r]?.bind (·[a p]?)).join).map fun (e : ℕ × Bool × ℕ) ↦
        (1 + 2 * (l p).length + e.1, e.2)) := by
    have hrow : Primrec (fun x : (List ℕ × ℕ × ℕ) × ℕ ↦ univFinMatrix[x.2]?) :=
      Primrec.list_getElem?.comp (Primrec.const univFinMatrix) Primrec.snd
    have hcell_fn :
        Primrec₂ (fun (x : (List ℕ × ℕ × ℕ) × ℕ) (row : List (Option (ℕ × Bool × ℕ))) ↦
          row[a x.1]?) :=
      Primrec₂.mk <| Primrec.list_getElem?.comp Primrec.snd (ha.comp (Primrec.fst.comp Primrec.fst))
    have hcell : Primrec (fun x : (List ℕ × ℕ × ℕ) × ℕ ↦
        univFinMatrix[x.2]?.bind (·[a x.1]?)) :=
      Primrec.option_bind hrow hcell_fn
    have hjoin : Primrec (fun x : (List ℕ × ℕ × ℕ) × ℕ ↦
        (univFinMatrix[x.2]?.bind (·[a x.1]?)).join) :=
      (Primrec.option_bind hcell Primrec.snd.to₂).of_eq fun _ ↦ rfl
    have he_pair : Primrec₂ (fun (x : (List ℕ × ℕ × ℕ) × ℕ) (e : ℕ × Bool × ℕ) ↦
        (1 + 2 * (l x.1).length + e.1, e.2)) :=
      Primrec₂.mk <| Primrec.pair
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 1)
            (Primrec.nat_mul.comp (Primrec.const 2)
              (hn.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    exact Primrec₂.mk <| Primrec.option_map hjoin he_pair
  have hzero : Primrec (fun p : List ℕ × ℕ × ℕ ↦
      if 0 < (l p).length then
        some (if 1 < (l p).length then 3 else 1 + 2 * (l p).length,
          false, (l p).reverse.getD 0 0)
      else
        ((univFinMatrix[0]?.bind (·[a p]?)).join).map
          fun e ↦ (1 + 2 * (l p).length + e.1, e.2)) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hn)
      (Primrec.option_some.comp (Primrec.pair
        (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 1) hn) (Primrec.const 3)
          (Primrec.nat_add.comp (Primrec.const 1)
            (Primrec.nat_mul.comp (Primrec.const 2) hn)))
        (Primrec.pair (Primrec.const false) (hget.comp Primrec.id (Primrec.const 0)))))
      (hmat.comp Primrec.id (Primrec.const 0))
  have hsucc : Primrec₂ (fun p m ↦
      if m < 2 * (l p).length then
        if m.bodd then
          some (if m.div2 + 1 < (l p).length then 1 + 2 * (m.div2 + 1)
            else 1 + 2 * (l p).length, false, (l p).reverse.getD m.div2 0)
        else
          some (m + 2, true, 0)
      else
        ((univFinMatrix[m - 2 * (l p).length]?.bind (·[a p]?)).join).map
          fun e ↦ (1 + 2 * (l p).length + e.1, e.2)) := by
    refine Primrec₂.mk ?_
    have hp : Primrec (fun x : (List ℕ × ℕ × ℕ) × ℕ ↦ x.1) := Primrec.fst
    have hm : Primrec (fun x : (List ℕ × ℕ × ℕ) × ℕ ↦ x.2) := Primrec.snd
    have hdiv := Primrec.nat_div2.comp hm
    exact Primrec.ite
      (Primrec.nat_lt.comp hm (Primrec.nat_mul.comp (Primrec.const 2) (hn.comp hp)))
      ((Primrec.cond (Primrec.nat_bodd.comp hm)
        (Primrec.option_some.comp (Primrec.pair
          (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp hdiv) (hn.comp hp))
            (Primrec.nat_add.comp (Primrec.const 1)
              (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hdiv)))
            (Primrec.nat_add.comp (Primrec.const 1)
              (Primrec.nat_mul.comp (Primrec.const 2) (hn.comp hp))))
          (Primrec.pair (Primrec.const false) (hget.comp hp hdiv))))
        (Primrec.option_some.comp (Primrec.pair (Primrec.nat_add.comp hm (Primrec.const 2))
          (Primrec.const (true, 0))))).of_eq fun x ↦ by cases (x.2).bodd <;> rfl)
      (hmat.comp hp
        (Primrec.nat_sub.comp hm (Primrec.nat_mul.comp (Primrec.const 2) (hn.comp hp))))
  exact (Primrec.nat_casesOn hq hzero hsucc).of_eq fun p ↦ by
    rcases p with ⟨l', q', a'⟩; cases q' <;> rfl

private lemma stepRaw_eq (l : List (Fin (univGammaCardPred + 1)))
    {q : ℕ} (hq : q < 1 + 2 * l.length + (univStateCardPred + 1))
    (a : Fin (univGammaCardPred + 1)) :
    stepRaw (l.map Fin.val) q a.1 =
      ((prependInput univFinTM0 l) (stateDecode l.length q) a).map
        fun p ↦ ((stateEncode l.length p.1).1, stmtToNat p.2) := by
  have hrev : ∀ k (hk : k < l.length),
      (l.map Fin.val).reverse.getD k 0 = (l.reverse[k]'(by simpa using hk)).1 := by
    intro k hk
    have hk' : k < (l.map Fin.val).reverse.length := by simpa using hk
    rw [List.getD_eq_getElem _ _ hk']
    simp only [← List.map_reverse, List.getElem_map]
  rcases q with - | m
  · simp only [stepRaw, List.length_map, stateDecode, prependInput_init]
    split_ifs with h0 h1
    · simp only [Option.map_some, stateEncode, stmtToNat_write]
      rw [hrev 0 h0]
    · simp only [Option.map_some, stateEncode, stmtToNat_write]
      rw [hrev 0 h0]; simp
    · have hlookup : (univFinMatrix[0]?.bind (·[a.1]?)).join =
          (univFinTM0 0 a).map fun p ↦ (p.1.1, stmtToNat p.2) := by
        simpa using univFinMatrix_lookup 0 a
      simp only [Fin.default_eq_zero]
      refine (congrArg (Option.map fun p : ℕ × Bool × ℕ ↦ (1 + 2 * l.length + p.1, p.2))
        hlookup).trans ?_
      cases univFinTM0 0 a with
      | none => rfl
      | some e => rfl
  · simp only [stepRaw, List.length_map, stateDecode]
    split_ifs with hm hb hsucc hr
    · simp only [prependInput_stepWrite, hsucc, ↓reduceDIte, Option.map_some, stateEncode,
        stmtToNat_write]
      have hd : m.div2 < l.length := by rw [Nat.div2_val]; omega
      rw [hrev m.div2 hd]
    · simp only [prependInput_stepWrite, hsucc, ↓reduceDIte, Option.map_some, stateEncode,
        stmtToNat_write]
      have hd : m.div2 < l.length := by rw [Nat.div2_val]; omega
      rw [hrev m.div2 hd]; simp
    · simp only [prependInput_stepMove, Option.map_some, stateEncode, stmtToNat_move_left]
      have hmod := Nat.mod_two_of_bodd m
      rw [Bool.eq_false_iff.mpr hb, Bool.toNat_false] at hmod
      rw [Nat.div2_val]
      refine congrArg (fun x ↦ some (x, true, 0)) ?_; omega
    · simp only [prependInput_run]
      have hlookup :
          (univFinMatrix[m - 2 * l.length]?.bind (·[a.1]?)).join =
            (univFinTM0 ⟨m - 2 * l.length, hr⟩ a).map fun p ↦ (p.1.1, stmtToNat p.2) := by
        simpa using univFinMatrix_lookup ⟨m - 2 * l.length, hr⟩ a
      refine (congrArg (Option.map fun p : ℕ × Bool × ℕ ↦ (1 + 2 * l.length + p.1, p.2))
        hlookup).trans ?_
      cases univFinTM0 ⟨m - 2 * l.length, hr⟩ a with
      | none => rfl
      | some e => rfl
    · omega

end RawMachine

/-! ### 2. Raw Tiles, Kari Tables, and Raw Domino Relations -/

section RawTiles

private abbrev RawFlags := (Bool × ℕ × ℕ) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool)
private abbrev RawCell := Option ℕ × ℕ
private abbrev RawTile := (ℕ × RawFlags) × (RawCell × RawCell × RawCell)

private def rKariIdx (r : RawTile) : ℕ := r.1.1
private def rIsInitRow (r : RawTile) : Bool := r.1.2.1.1
private def rDigit (r : RawTile) : ℕ := r.1.2.1.2.1
private def rNextDigit (r : RawTile) : ℕ := r.1.2.1.2.2
private def rCarryIn (r : RawTile) : Bool := r.1.2.2.1.1
private def rCarryOut (r : RawTile) : Bool := r.1.2.2.1.2
private def rIsLastCol (r : RawTile) : Bool := r.1.2.2.2.1.1
private def rPrevIsLastCol (r : RawTile) : Bool := r.1.2.2.2.1.2
private def rSeenHaltIn (r : RawTile) : Bool := r.1.2.2.2.2.1
private def rSeenHaltOut (r : RawTile) : Bool := r.1.2.2.2.2.2
private def rLeftCell (r : RawTile) : RawCell := r.2.1
private def rCenterCell (r : RawTile) : RawCell := r.2.2.1
private def rRightCell (r : RawTile) : RawCell := r.2.2.2

private lemma primrec_rKariIdx : Primrec rKariIdx := Primrec.fst.comp Primrec.fst
private lemma primrec_rIsInitRow : Primrec rIsInitRow :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
private lemma primrec_rDigit : Primrec rDigit :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
private lemma primrec_rNextDigit : Primrec rNextDigit :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
private lemma primrec_rCarryIn : Primrec rCarryIn :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
private lemma primrec_rCarryOut : Primrec rCarryOut :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
private lemma primrec_rIsLastCol : Primrec rIsLastCol :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
private lemma primrec_rPrevIsLastCol : Primrec rPrevIsLastCol :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
private lemma primrec_rSeenHaltIn : Primrec rSeenHaltIn :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
private lemma primrec_rSeenHaltOut : Primrec rSeenHaltOut :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
private lemma primrec_rLeftCell : Primrec rLeftCell := Primrec.fst.comp Primrec.snd
private lemma primrec_rCenterCell : Primrec rCenterCell :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
private lemma primrec_rRightCell : Primrec rRightCell :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

private noncomputable def decodeCell (n : ℕ) (c : RawCell) :
    Option (PrependState (Fin (univStateCardPred + 1)) n) × Fin (univGammaCardPred + 1) :=
  (c.1.map (stateDecode n),
    if h : c.2 < univGammaCardPred + 1 then ⟨c.2, h⟩ else 0)

private def encodeCell (n : ℕ)
    (c : Option (PrependState (Fin (univStateCardPred + 1)) n) × Fin (univGammaCardPred + 1)) :
    RawCell :=
  (c.1.map (fun s ↦ (stateEncode n s).1), c.2.1)

private lemma decodeCell_encodeCell (n : ℕ)
    (c : Option (PrependState (Fin (univStateCardPred + 1)) n) × Fin (univGammaCardPred + 1)) :
    decodeCell n (encodeCell n c) = c := by
  rcases c with ⟨o, a⟩
  refine Prod.ext ?_ (by simp [decodeCell, encodeCell, a.2])
  cases o with
  | none => rfl
  | some s => simp [decodeCell, encodeCell, stateDecode_stateEncode]

private lemma encodeCell_injective (n : ℕ) : Function.Injective (encodeCell n) :=
  fun _ _ h ↦ by
    have := congrArg (decodeCell n) h
    simpa [decodeCell_encodeCell] using this

private lemma encodeCell_decodeCell (n : ℕ) {c : RawCell}
    (hc1 : ∀ q ∈ c.1, q < 1 + 2 * n + (univStateCardPred + 1))
    (hc2 : c.2 < univGammaCardPred + 1) :
    encodeCell n (decodeCell n c) = c := by
  rcases c with ⟨o, a⟩
  refine Prod.ext ?_ (by simp [encodeCell, decodeCell, hc2])
  cases o with
  | none => rfl
  | some q =>
    simp only [encodeCell, decodeCell, Option.map_some]
    exact congrArg some (stateEncode_stateDecode n q (hc1 q rfl))

private noncomputable def hereHaltedRaw (l : List ℕ) (c : RawCell) : Bool :=
  match c.1 with
  | none => false
  | some q => (stepRaw l q c.2).isNone

private lemma primrec_hereHaltedRaw :
    Primrec (fun p : List ℕ × RawCell ↦ hereHaltedRaw p.1 p.2) := by
  have hsome : Primrec₂ (fun (p : List ℕ × RawCell) (q : ℕ) ↦ (stepRaw p.1 q p.2.2).isNone) :=
    Primrec₂.mk <| (Primrec.not.comp (Primrec.option_isSome.comp (primrec_stepRaw.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))).of_eq
      fun x ↦ by cases stepRaw x.1.1 x.2 x.1.2.2 <;> rfl
  exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const false)
    hsome).of_eq fun p ↦ by rcases p with ⟨l, o, a⟩; cases o <;> rfl

private noncomputable def tmStepCellRaw (l : List ℕ) (lc cc rc : RawCell) : Option RawCell :=
  match cc.1 with
  | some q =>
    match stepRaw l q cc.2 with
    | none => none
    | some (q', false, b) => some (some q', b)
    | some (_, true, _) => some (none, cc.2)
  | none =>
    let fromLeft : Option ℕ :=
      match lc.1 with
      | some q =>
        match stepRaw l q lc.2 with
        | some (q', true, 1) => some q'
        | _ => none
      | none => none
    let fromRight : Option ℕ :=
      match rc.1 with
      | some q =>
        match stepRaw l q rc.2 with
        | some (q', true, 0) => some q'
        | _ => none
      | none => none
    match fromLeft, fromRight with
    | some q', _ => some (some q', cc.2)
    | none, some q' => some (some q', cc.2)
    | none, none => some (none, cc.2)

private lemma primrec_tmStepCellRaw :
    Primrec (fun p : List ℕ × RawCell × RawCell × RawCell ↦
      tmStepCellRaw p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let lFn : List ℕ × RawCell × RawCell × RawCell → List ℕ := Prod.fst
  let lcFn : List ℕ × RawCell × RawCell × RawCell → RawCell := fun p ↦ p.2.1
  let ccFn : List ℕ × RawCell × RawCell × RawCell → RawCell := fun p ↦ p.2.2.1
  let rcFn : List ℕ × RawCell × RawCell × RawCell → RawCell := fun p ↦ p.2.2.2
  have hl : Primrec lFn := Primrec.fst
  have hlc : Primrec lcFn := Primrec.fst.comp Primrec.snd
  have hcc : Primrec ccFn := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hrc : Primrec rcFn := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : ∀ cFn : List ℕ × RawCell × RawCell × RawCell → RawCell, Primrec cFn →
      Primrec (fun p ↦ (cFn p).1.bind fun q ↦ stepRaw (lFn p) q (cFn p).2) :=
    fun cFn hcFn ↦
      Primrec.option_bind (Primrec.fst.comp hcFn)
        (primrec_stepRaw.comp (Primrec.pair (hl.comp Primrec.fst)
          (Primrec.pair Primrec.snd (Primrec.snd.comp (hcFn.comp Primrec.fst))))).to₂
  let fl : List ℕ × RawCell × RawCell × RawCell → Option ℕ := fun p ↦
    match (lcFn p).1 with
    | some q => match stepRaw (lFn p) q (lcFn p).2 with | some (q', true, 1) => some q' | _ => none
    | none => none
  let fr : List ℕ × RawCell × RawCell × RawCell → Option ℕ := fun p ↦
    match (rcFn p).1 with
    | some q => match stepRaw (lFn p) q (rcFn p).2 with | some (q', true, 0) => some q' | _ => none
    | none => none
  have hleft : Primrec fl :=
    (Primrec.option_bind (hstep lcFn hlc)
      (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const 1))
          (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none))
        (Primrec.const none)).to₂).of_eq fun p ↦ by
      cases h1 : (lcFn p).1 with
      | none => simp only [fl, h1, Option.bind_none]
      | some q =>
        simp only [Option.bind_some, fl, h1]
        cases stepRaw (lFn p) q (lcFn p).2 with
        | none => rfl
        | some x =>
          rcases x with ⟨q', b, d⟩
          cases b
          · rfl
          · by_cases hd : d = 1
            · subst hd; rfl
            · simp [hd]
  have hright : Primrec fr :=
    (Primrec.option_bind (hstep rcFn hrc)
      (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const 0))
          (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none))
        (Primrec.const none)).to₂).of_eq fun p ↦ by
      cases h1 : (rcFn p).1 with
      | none => simp only [fr, h1, Option.bind_none]
      | some q =>
        simp only [Option.bind_some, fr, h1]
        cases stepRaw (lFn p) q (rcFn p).2 with
        | none => rfl
        | some x =>
          rcases x with ⟨q', b, d⟩
          cases b
          · rfl
          · by_cases hd : d = 0
            · subst hd; rfl
            · simp [hd]
  have hsome : Primrec (fun p ↦
      Option.bind ((ccFn p).1.bind fun q ↦ stepRaw (lFn p) q (ccFn p).2) fun x ↦
        bif x.2.1 then some (none, (ccFn p).2) else some (some x.1, x.2.2)) :=
    Primrec.option_bind (hstep ccFn hcc)
      (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.option_some.comp (Primrec.pair (Primrec.const none)
          (Primrec.snd.comp (hcc.comp Primrec.fst))))
        (Primrec.option_some.comp (Primrec.pair
          (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  have hnone_top : Primrec₂ (fun (_ : List ℕ × RawCell × RawCell × RawCell) (q' : ℕ) ↦ some q') :=
    Primrec₂.mk <| Primrec.option_some.comp Primrec.snd
  have hnone : Primrec (fun p ↦
      some (Option.casesOn (motive := fun _ ↦ Option ℕ) (fl p) (fr p) (fun q' ↦ some q'),
        (ccFn p).2)) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.option_casesOn hleft hright hnone_top) (Primrec.snd.comp hcc))
  exact (Primrec.option_casesOn (Primrec.fst.comp hcc) hnone
    (hsome.comp Primrec.fst).to₂).of_eq fun p ↦ by
    dsimp only [lFn, lcFn, ccFn, rcFn, fl, fr]
    simp only [tmStepCellRaw]
    cases h1 : p.2.2.1.1 with
    | none =>
      cases (match p.2.1.1 with
        | some q => match stepRaw p.1 q p.2.1.2 with | some (q', true, 1) => some q' | _ => none
        | none => none) <;>
      cases (match p.2.2.2.1 with
        | some q => match stepRaw p.1 q p.2.2.2.2 with | some (q', true, 0) => some q' | _ => none
        | none => none) <;> rfl
    | some q =>
      simp only [Option.bind_some]
      cases h2 : stepRaw p.1 q p.2.2.1.2 with
      | none => rfl
      | some x => rcases x with ⟨q', b, d⟩; cases b <;> rfl

private def kariMatchHTable : List (List Bool) :=
  allKariTiles.map fun k₁ ↦
    allKariTiles.map fun k₂ ↦
      (k₁.isDouble == k₂.isDouble) && (k₁.right == k₂.left)

private def kariMatchVTable : List (List Bool) :=
  allKariTiles.map fun k₁ ↦
    allKariTiles.map fun k₂ ↦
      k₁.bottom == k₂.top

private def kariMatchH (i j : ℕ) : Bool :=
  (kariMatchHTable[i]?.bind (·[j]?)).getD false

private def kariMatchV (i j : ℕ) : Bool :=
  (kariMatchVTable[i]?.bind (·[j]?)).getD false

private lemma primrec_kariMatchH : Primrec (fun p : ℕ × ℕ ↦ kariMatchH p.1 p.2) := by
  have hrow : Primrec (fun p : ℕ × ℕ ↦ kariMatchHTable[p.1]?) :=
    Primrec.list_getElem?.comp (Primrec.const kariMatchHTable) Primrec.fst
  have hidx : Primrec₂ (fun (p : ℕ × ℕ) (row : List Bool) ↦ row[p.2]?) :=
    Primrec₂.mk <| Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hcell : Primrec (fun p : ℕ × ℕ ↦ kariMatchHTable[p.1]?.bind (·[p.2]?)) :=
    Primrec.option_bind hrow hidx
  exact (Primrec.option_casesOn hcell (Primrec.const false) Primrec.snd.to₂).of_eq fun p ↦ by
    change _ = (kariMatchHTable[p.1]?.bind (·[p.2]?)).getD false
    cases (kariMatchHTable[p.1]?.bind (·[p.2]?)) <;> rfl

private lemma primrec_kariMatchV : Primrec (fun p : ℕ × ℕ ↦ kariMatchV p.1 p.2) := by
  have hrow : Primrec (fun p : ℕ × ℕ ↦ kariMatchVTable[p.1]?) :=
    Primrec.list_getElem?.comp (Primrec.const kariMatchVTable) Primrec.fst
  have hidx : Primrec₂ (fun (p : ℕ × ℕ) (row : List Bool) ↦ row[p.2]?) :=
    Primrec₂.mk <| Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hcell : Primrec (fun p : ℕ × ℕ ↦ kariMatchVTable[p.1]?.bind (·[p.2]?)) :=
    Primrec.option_bind hrow hidx
  exact (Primrec.option_casesOn hcell (Primrec.const false) Primrec.snd.to₂).of_eq fun p ↦ by
    change _ = (kariMatchVTable[p.1]?.bind (·[p.2]?)).getD false
    cases (kariMatchVTable[p.1]?.bind (·[p.2]?)) <;> rfl

private lemma kariMatchH_eq {i j : ℕ} (hi : i < allKariTiles.length)
    (hj : j < allKariTiles.length) :
    kariMatchH i j =
      ((allKariTiles[i].isDouble == allKariTiles[j].isDouble) &&
        (allKariTiles[i].right == allKariTiles[j].left)) := by
  simp only [kariMatchH, kariMatchHTable, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.bind_some, List.getElem?_eq_getElem hj, Option.getD_some]

private lemma kariMatchV_eq {i j : ℕ} (hi : i < allKariTiles.length)
    (hj : j < allKariTiles.length) :
    kariMatchV i j = (allKariTiles[i].bottom == allKariTiles[j].top) := by
  simp only [kariMatchV, kariMatchVTable, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.bind_some, List.getElem?_eq_getElem hj, Option.getD_some]

private def allFlagTuples : List RawFlags :=
  [false, true].flatMap fun isInitRow ↦
    [0, 1, 2].flatMap fun digit ↦
      [0, 1, 2].flatMap fun nextDigit ↦
        [false, true].flatMap fun carryIn ↦
          [false, true].flatMap fun carryOut ↦
            [false, true].flatMap fun isLastCol ↦
              [false, true].flatMap fun prevIsLastCol ↦
                [false, true].flatMap fun seenHaltIn ↦
                  [false, true].map fun seenHaltOut ↦
                    ((isInitRow, digit, nextDigit), (carryIn, carryOut),
                      (isLastCol, prevIsLastCol), (seenHaltIn, seenHaltOut))

private def allKariFlags : List (ℕ × RawFlags) :=
  (List.range allKariTiles.length).flatMap fun kIdx ↦
    allFlagTuples.map fun f ↦ (kIdx, f)

private noncomputable def allRawCells (n : ℕ) : List RawCell :=
  let S := 1 + 2 * n + (univStateCardPred + 1)
  let G := univGammaCardPred + 1
  (none :: (List.range S).map some).flatMap fun o ↦
    (List.range G).map fun a ↦ (o, a)

private noncomputable def allRawTiles (n : ℕ) : List RawTile :=
  let cells := allRawCells n
  allKariFlags.flatMap fun kf ↦
    cells.flatMap fun lc ↦
      cells.flatMap fun cc ↦
        cells.map fun rc ↦ (kf, lc, cc, rc)

private lemma primrec_allRawCells : Primrec allRawCells := by
  let S : ℕ → ℕ := fun n ↦ 1 + 2 * n + (univStateCardPred + 1)
  have hS : Primrec S :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
      (Primrec.const (univStateCardPred + 1))
  have ho : Primrec (fun n ↦ (none :: (List.range (S n)).map some : List (Option ℕ))) :=
    Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map (Primrec.list_range.comp hS) (Primrec.option_some.comp Primrec.snd).to₂)
  exact Primrec.list_flatMap ho
    (Primrec.list_map (Primrec.const (List.range (univGammaCardPred + 1)))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

private lemma primrec_allRawTiles : Primrec allRawTiles :=
  Primrec.list_flatMap (Primrec.const allKariFlags)
    (Primrec.list_flatMap (primrec_allRawCells.comp Primrec.fst).to₂
      (Primrec.list_flatMap (primrec_allRawCells.comp (Primrec.fst.comp Primrec.fst)).to₂
        (Primrec.list_map
          (primrec_allRawCells.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to₂
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂).to₂).to₂

private noncomputable def tileValidRaw (l : List ℕ) (r : RawTile) : Bool :=
  (rDigit r + (rCarryIn r).toNat == rNextDigit r + 3 * (rCarryOut r).toNat) &&
  (!rIsInitRow r ||
    (rCarryIn r && (rCenterCell r == (bif rPrevIsLastCol r then some 0 else none, 0)))) &&
  (rSeenHaltOut r ==
    bif rPrevIsLastCol r then hereHaltedRaw l (rCenterCell r)
    else rSeenHaltIn r || hereHaltedRaw l (rCenterCell r))

private noncomputable def horizRelRaw (l : List ℕ) (r₁ r₂ : RawTile) : Bool :=
  tileValidRaw l r₁ && tileValidRaw l r₂ &&
  kariMatchH (rKariIdx r₁) (rKariIdx r₂) &&
  (rIsInitRow r₁ == rIsInitRow r₂) &&
  (rNextDigit r₁ == rDigit r₂) &&
  (rIsLastCol r₁ == rPrevIsLastCol r₂) &&
  (rCenterCell r₁ == rLeftCell r₂) &&
  (rRightCell r₁ == rCenterCell r₂) &&
  (rSeenHaltOut r₁ == rSeenHaltIn r₂)

private noncomputable def vertRelRaw (l : List ℕ) (r₁ r₂ : RawTile) : Bool :=
  tileValidRaw l r₁ && tileValidRaw l r₂ &&
  bif rIsInitRow r₂ then
    (rCarryOut r₁ == rIsLastCol r₁) && (!rIsLastCol r₁ || rSeenHaltOut r₁)
  else
    kariMatchV (rKariIdx r₁) (rKariIdx r₂) &&
    (rCarryIn r₂ == rCarryOut r₁) &&
    (rIsLastCol r₁ == rIsLastCol r₂) &&
    (tmStepCellRaw l (rLeftCell r₁) (rCenterCell r₁) (rRightCell r₁) == some (rCenterCell r₂))

private lemma primrec_bool_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl

private lemma primrec_beq {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun a b : α ↦ a == b) := by
  classical
  exact Primrec₂.mk <| (Primrec.ite (Primrec.eq.comp (Primrec.fst (α := α)) (Primrec.snd (β := α)))
    (Primrec.const true) (Primrec.const false)).of_eq fun p ↦ by
    by_cases h : p.1 = p.2 <;> simp [h]

private lemma primrec_band : Primrec₂ (· && ·) :=
  Primrec₂.mk <| (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq fun p ↦ by
    cases p.1 <;> rfl

private lemma primrec_bor : Primrec₂ (· || ·) :=
  Primrec₂.mk <| (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).of_eq fun p ↦ by
    cases p.1 <;> rfl

private lemma primrec_tileValidRaw : Primrec (fun p : List ℕ × RawTile ↦ tileValidRaw p.1 p.2) := by
  let lFn : List ℕ × RawTile → List ℕ := Prod.fst
  let rFn : List ℕ × RawTile → RawTile := Prod.snd
  have hl : Primrec lFn := Primrec.fst
  have hr : Primrec rFn := Primrec.snd
  have hhh : Primrec (fun p ↦ hereHaltedRaw (lFn p) (rCenterCell (rFn p))) :=
    primrec_hereHaltedRaw.comp (Primrec.pair hl (primrec_rCenterCell.comp hr))
  have hc1 : Primrec (fun p ↦
      rDigit (rFn p) + (rCarryIn (rFn p)).toNat ==
        rNextDigit (rFn p) + 3 * (rCarryOut (rFn p)).toNat) :=
    primrec_beq.comp
      (Primrec.nat_add.comp (primrec_rDigit.comp hr)
        (primrec_bool_toNat.comp (primrec_rCarryIn.comp hr)))
      (Primrec.nat_add.comp (primrec_rNextDigit.comp hr)
        (Primrec.nat_mul.comp (Primrec.const 3)
          (primrec_bool_toNat.comp (primrec_rCarryOut.comp hr))))
  have hc2 : Primrec (fun p ↦
      !(rIsInitRow (rFn p)) ||
        (rCarryIn (rFn p) && (rCenterCell (rFn p) ==
          (bif rPrevIsLastCol (rFn p) then some 0 else none, 0)))) :=
    primrec_bor.comp (Primrec.not.comp (primrec_rIsInitRow.comp hr))
      (primrec_band.comp (primrec_rCarryIn.comp hr)
        (primrec_beq.comp (primrec_rCenterCell.comp hr)
          (Primrec.pair
            (Primrec.cond (primrec_rPrevIsLastCol.comp hr) (Primrec.const (some 0))
              (Primrec.const none))
            (Primrec.const 0))))
  have hc3 : Primrec (fun p ↦
      rSeenHaltOut (rFn p) ==
        bif rPrevIsLastCol (rFn p) then hereHaltedRaw (lFn p) (rCenterCell (rFn p))
        else rSeenHaltIn (rFn p) || hereHaltedRaw (lFn p) (rCenterCell (rFn p))) :=
    primrec_beq.comp (primrec_rSeenHaltOut.comp hr)
      (Primrec.cond (primrec_rPrevIsLastCol.comp hr) hhh
        (primrec_bor.comp (primrec_rSeenHaltIn.comp hr) hhh))
  exact (primrec_band.comp (primrec_band.comp hc1 hc2) hc3).of_eq fun _ ↦ rfl

private lemma primrec_horizRelRaw :
    Primrec (fun p : List ℕ × RawTile × RawTile ↦ horizRelRaw p.1 p.2.1 p.2.2) := by
  let lFn : List ℕ × RawTile × RawTile → List ℕ := Prod.fst
  let r1Fn : List ℕ × RawTile × RawTile → RawTile := fun p ↦ p.2.1
  let r2Fn : List ℕ × RawTile × RawTile → RawTile := fun p ↦ p.2.2
  have hl : Primrec lFn := Primrec.fst
  have hr1 : Primrec r1Fn := Primrec.fst.comp Primrec.snd
  have hr2 : Primrec r2Fn := Primrec.snd.comp Primrec.snd
  have h1 := primrec_tileValidRaw.comp (Primrec.pair hl hr1)
  have h2 := primrec_tileValidRaw.comp (Primrec.pair hl hr2)
  have h3 := primrec_kariMatchH.comp
    (Primrec.pair (primrec_rKariIdx.comp hr1) (primrec_rKariIdx.comp hr2))
  have h4 := primrec_beq.comp (primrec_rIsInitRow.comp hr1) (primrec_rIsInitRow.comp hr2)
  have h5 := primrec_beq.comp (primrec_rNextDigit.comp hr1) (primrec_rDigit.comp hr2)
  have h6 := primrec_beq.comp (primrec_rIsLastCol.comp hr1) (primrec_rPrevIsLastCol.comp hr2)
  have h7 := primrec_beq.comp (primrec_rCenterCell.comp hr1) (primrec_rLeftCell.comp hr2)
  have h8 := primrec_beq.comp (primrec_rRightCell.comp hr1) (primrec_rCenterCell.comp hr2)
  have h9 := primrec_beq.comp (primrec_rSeenHaltOut.comp hr1) (primrec_rSeenHaltIn.comp hr2)
  exact (primrec_band.comp (primrec_band.comp (primrec_band.comp (primrec_band.comp
    (primrec_band.comp (primrec_band.comp (primrec_band.comp (primrec_band.comp h1 h2) h3) h4)
    h5) h6) h7) h8) h9).of_eq fun p ↦ by dsimp only [lFn, r1Fn, r2Fn, horizRelRaw]

private lemma primrec_vertRelRaw :
    Primrec (fun p : List ℕ × RawTile × RawTile ↦ vertRelRaw p.1 p.2.1 p.2.2) := by
  let lFn : List ℕ × RawTile × RawTile → List ℕ := Prod.fst
  let r1Fn : List ℕ × RawTile × RawTile → RawTile := fun p ↦ p.2.1
  let r2Fn : List ℕ × RawTile × RawTile → RawTile := fun p ↦ p.2.2
  have hl : Primrec lFn := Primrec.fst
  have hr1 : Primrec r1Fn := Primrec.fst.comp Primrec.snd
  have hr2 : Primrec r2Fn := Primrec.snd.comp Primrec.snd
  have h1 := primrec_tileValidRaw.comp (Primrec.pair hl hr1)
  have h2 := primrec_tileValidRaw.comp (Primrec.pair hl hr2)
  have hthen := primrec_band.comp
    (primrec_beq.comp (primrec_rCarryOut.comp hr1) (primrec_rIsLastCol.comp hr1))
    (primrec_bor.comp (Primrec.not.comp (primrec_rIsLastCol.comp hr1))
      (primrec_rSeenHaltOut.comp hr1))
  have hstep := primrec_tmStepCellRaw.comp
    (Primrec.pair hl (Primrec.pair (primrec_rLeftCell.comp hr1)
      (Primrec.pair (primrec_rCenterCell.comp hr1) (primrec_rRightCell.comp hr1))))
  have helse := primrec_band.comp (primrec_band.comp (primrec_band.comp
    (primrec_kariMatchV.comp
      (Primrec.pair (primrec_rKariIdx.comp hr1) (primrec_rKariIdx.comp hr2)))
    (primrec_beq.comp (primrec_rCarryIn.comp hr2) (primrec_rCarryOut.comp hr1)))
    (primrec_beq.comp (primrec_rIsLastCol.comp hr1) (primrec_rIsLastCol.comp hr2)))
    (primrec_beq.comp hstep (Primrec.option_some.comp (primrec_rCenterCell.comp hr2)))
  exact (primrec_band.comp (primrec_band.comp h1 h2)
    (Primrec.cond (primrec_rIsInitRow.comp hr2) hthen helse)).of_eq fun p ↦ by
    dsimp only [lFn, r1Fn, r2Fn, vertRelRaw]

end RawTiles

/-! ### 3. Exact Correspondence Between Raw Tiles and `PeriodicDominoTile` -/

section TileEquivalence

private lemma allKariTiles_length_pos : 0 < allKariTiles.length :=
  List.length_pos_of_mem (mem_allKariTiles default)

private lemma mem_allRawCells_iff {n : ℕ} {c : RawCell} :
    c ∈ allRawCells n ↔
      (∀ q ∈ c.1, q < 1 + 2 * n + (univStateCardPred + 1)) ∧ c.2 < univGammaCardPred + 1 := by
  simp only [allRawCells, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨o, ho, a, ha, rfl⟩
    refine ⟨?_, ha⟩
    intro q hq
    rcases ho with rfl | ⟨k, hk, rfl⟩
    · cases hq
    · cases hq; exact hk
  · rintro ⟨h1, h2⟩
    rcases c with ⟨o, a⟩
    refine ⟨o, ?_, a, h2, rfl⟩
    cases o with
    | none => exact Or.inl rfl
    | some q => exact Or.inr ⟨q, h1 q rfl, rfl⟩

private lemma allRawTiles_length_pos (n : ℕ) : 0 < (allRawTiles n).length := by
  have hk0 : 0 ∈ List.range allKariTiles.length := List.mem_range.mpr allKariTiles_length_pos
  have hf0 : ((false, 0, 0), (false, false), (false, false), (false, false)) ∈ allFlagTuples := by
    decide
  have hkf0 :
      (0, ((false, 0, 0), (false, false), (false, false), (false, false))) ∈ allKariFlags := by
    simp only [allKariFlags, List.mem_flatMap, List.mem_map]
    exact ⟨0, hk0, _, hf0, rfl⟩
  have hc0 : (none, 0) ∈ allRawCells n :=
    mem_allRawCells_iff.mpr ⟨fun _ h ↦ by simp at h, Nat.zero_lt_succ _⟩
  apply List.length_pos_of_mem (a := ((0, ((false, 0, 0), (false, false), (false, false),
    (false, false))), (none, 0), (none, 0), (none, 0)))
  simp only [allRawTiles, List.mem_flatMap, List.mem_map]
  exact ⟨_, hkf0, (none, 0), hc0, (none, 0), hc0, (none, 0), hc0, rfl⟩

private lemma mem_allRawTiles_bounds {n : ℕ} {r : RawTile} (hr : r ∈ allRawTiles n) :
    rKariIdx r < allKariTiles.length ∧
    rDigit r < 3 ∧
    rNextDigit r < 3 ∧
    (∀ q ∈ (rLeftCell r).1, q < 1 + 2 * n + (univStateCardPred + 1)) ∧
    (rLeftCell r).2 < univGammaCardPred + 1 ∧
    (∀ q ∈ (rCenterCell r).1, q < 1 + 2 * n + (univStateCardPred + 1)) ∧
    (rCenterCell r).2 < univGammaCardPred + 1 ∧
    (∀ q ∈ (rRightCell r).1, q < 1 + 2 * n + (univStateCardPred + 1)) ∧
    (rRightCell r).2 < univGammaCardPred + 1 := by
  simp only [allRawTiles, allKariFlags, List.mem_flatMap, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨kf, ⟨kIdx, hkIdx, f, hf, rfl⟩, lc, hlc, cc, hcc, rc, hrc, rfl⟩
  have hfl : f.1.2.1 < 3 ∧ f.1.2.2 < 3 := by
    simp only [allFlagTuples, List.mem_flatMap, List.mem_map] at hf
    rcases hf with ⟨_, _, d, hd, nd, hnd, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd hnd
    constructor <;> rcases hd with rfl | rfl | rfl <;> rcases hnd with rfl | rfl | rfl <;> simp
  obtain ⟨hl1, hl2⟩ := mem_allRawCells_iff.mp hlc
  obtain ⟨hc1, hc2⟩ := mem_allRawCells_iff.mp hcc
  obtain ⟨hr1, hr2⟩ := mem_allRawCells_iff.mp hrc
  exact ⟨hkIdx, hfl.1, hfl.2, hl1, hl2, hc1, hc2, hr1, hr2⟩

private noncomputable def decodeTile (n : ℕ) (r : RawTile) :
    PeriodicDominoTile (Fin (univGammaCardPred + 1)) (PrependState (Fin (univStateCardPred + 1)) n)
  where
  kari := allKariTiles.getD (rKariIdx r) default
  isInitRow := rIsInitRow r
  digit := if h : rDigit r < 3 then ⟨rDigit r, h⟩ else 0
  nextDigit := if h : rNextDigit r < 3 then ⟨rNextDigit r, h⟩ else 0
  carryIn := rCarryIn r
  carryOut := rCarryOut r
  isLastCol := rIsLastCol r
  prevIsLastCol := rPrevIsLastCol r
  leftCell := decodeCell n (rLeftCell r)
  centerCell := decodeCell n (rCenterCell r)
  rightCell := decodeCell n (rRightCell r)
  seenHaltIn := rSeenHaltIn r
  seenHaltOut := rSeenHaltOut r

private def encodeTile (n : ℕ)
    (t : PeriodicDominoTile (Fin (univGammaCardPred + 1))
      (PrependState (Fin (univStateCardPred + 1)) n)) : RawTile :=
  ((allKariTiles.idxOf t.kari,
    ((t.isInitRow, t.digit.1, t.nextDigit.1),
      (t.carryIn, t.carryOut),
      (t.isLastCol, t.prevIsLastCol),
      (t.seenHaltIn, t.seenHaltOut))),
    (encodeCell n t.leftCell, encodeCell n t.centerCell, encodeCell n t.rightCell))

private lemma decodeTile_encodeTile (n : ℕ)
    (t : PeriodicDominoTile (Fin (univGammaCardPred + 1))
      (PrependState (Fin (univStateCardPred + 1)) n)) :
    decodeTile n (encodeTile n t) = t := by
  have hklt : allKariTiles.idxOf t.kari < allKariTiles.length :=
    List.idxOf_lt_length_of_mem (mem_allKariTiles t.kari)
  have hk_eq : allKariTiles.getD (allKariTiles.idxOf t.kari) default = t.kari := by
    rw [List.getD_eq_getElem _ _ hklt, List.getElem_idxOf]
  refine PeriodicDominoTile.ext hk_eq rfl ?_ ?_ rfl rfl rfl rfl
    (decodeCell_encodeCell n t.leftCell) (decodeCell_encodeCell n t.centerCell)
    (decodeCell_encodeCell n t.rightCell) rfl rfl
  · simp [decodeTile, encodeTile, rDigit, t.digit.2]
  · simp [decodeTile, encodeTile, rNextDigit, t.nextDigit.2]

private lemma encodeCell_mem_allRawCells (n : ℕ)
    (c : Option (PrependState (Fin (univStateCardPred + 1)) n) × Fin (univGammaCardPred + 1)) :
    encodeCell n c ∈ allRawCells n := by
  refine mem_allRawCells_iff.mpr ⟨?_, c.2.2⟩
  intro q hq
  cases h : c.1 with
  | none => simp [encodeCell, h] at hq
  | some s =>
    simp only [encodeCell, h, Option.map_some, Option.mem_def, Option.some.injEq] at hq
    subst hq; exact (stateEncode n s).2

private lemma encodeTile_mem_allRawTiles (n : ℕ)
    (t : PeriodicDominoTile (Fin (univGammaCardPred + 1))
      (PrependState (Fin (univStateCardPred + 1)) n)) :
    encodeTile n t ∈ allRawTiles n := by
  have hk : allKariTiles.idxOf t.kari ∈ List.range allKariTiles.length :=
    List.mem_range.mpr (List.idxOf_lt_length_of_mem (mem_allKariTiles t.kari))
  have hf :
      ((t.isInitRow, t.digit.1, t.nextDigit.1), (t.carryIn, t.carryOut),
        (t.isLastCol, t.prevIsLastCol), (t.seenHaltIn, t.seenHaltOut)) ∈ allFlagTuples := by
    have hd : t.digit.1 ∈ ([0, 1, 2] : List ℕ) := by have := t.digit.2; simp; omega
    have hnd : t.nextDigit.1 ∈ ([0, 1, 2] : List ℕ) := by have := t.nextDigit.2; simp; omega
    have hb : ∀ b : Bool, b ∈ ([false, true] : List Bool) := fun b ↦ by cases b <;> simp
    simp only [allFlagTuples, List.mem_flatMap, List.mem_map]
    exact ⟨t.isInitRow, hb _, t.digit.1, hd, t.nextDigit.1, hnd, t.carryIn, hb _,
      t.carryOut, hb _, t.isLastCol, hb _, t.prevIsLastCol, hb _, t.seenHaltIn, hb _,
      t.seenHaltOut, hb _, rfl⟩
  have hkf :
      (allKariTiles.idxOf t.kari,
        ((t.isInitRow, t.digit.1, t.nextDigit.1), (t.carryIn, t.carryOut),
          (t.isLastCol, t.prevIsLastCol), (t.seenHaltIn, t.seenHaltOut))) ∈ allKariFlags := by
    simp only [allKariFlags, List.mem_flatMap, List.mem_map]
    exact ⟨allKariTiles.idxOf t.kari, hk, _, hf, rfl⟩
  simp only [allRawTiles, List.mem_flatMap, List.mem_map]
  exact ⟨_, hkf, encodeCell n t.leftCell, encodeCell_mem_allRawCells n t.leftCell,
    encodeCell n t.centerCell, encodeCell_mem_allRawCells n t.centerCell,
    encodeCell n t.rightCell, encodeCell_mem_allRawCells n t.rightCell, rfl⟩

private lemma hereHaltedRaw_eq (l : List (Fin (univGammaCardPred + 1))) {c : RawCell}
    (hc1 : ∀ q ∈ c.1, q < 1 + 2 * l.length + (univStateCardPred + 1))
    (hc2 : c.2 < univGammaCardPred + 1) :
    hereHaltedRaw (l.map Fin.val) c =
      hereHalted (prependInput univFinTM0 l) (decodeCell l.length c) := by
  rcases c with ⟨o, a⟩
  cases o with
  | none => simp [hereHaltedRaw, hereHalted_def, decodeCell]
  | some q =>
    have hq : q < 1 + 2 * l.length + (univStateCardPred + 1) := hc1 q rfl
    simp only [hereHaltedRaw, hereHalted_def, decodeCell, Option.map_some, hc2, ↓reduceDIte]
    rw [stepRaw_eq l hq ⟨a, hc2⟩]
    simp

private noncomputable def rawFromLeft (l : List ℕ) (lc : RawCell) : Option ℕ :=
  match lc.1 with
  | some q => match stepRaw l q lc.2 with | some (q', true, 1) => some q' | _ => none
  | none => none

private noncomputable def rawFromRight (l : List ℕ) (rc : RawCell) : Option ℕ :=
  match rc.1 with
  | some q => match stepRaw l q rc.2 with | some (q', true, 0) => some q' | _ => none
  | none => none

private def extractMoveRight {Γ Λ : Type*} (o : Option (Λ × TM0.Stmt Γ)) : Option Λ :=
  match o with | some (q', .move .right) => some q' | _ => none

private def extractMoveLeft {Γ Λ : Type*} (o : Option (Λ × TM0.Stmt Γ)) : Option Λ :=
  match o with | some (q', .move .left) => some q' | _ => none

private def tmFromLeft {Γ Λ : Type*} [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (lc : Option Λ × Γ) : Option Λ :=
  match lc.1 with
  | some q => extractMoveRight (M q lc.2)
  | none => none

private def tmFromRight {Γ Λ : Type*} [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (rc : Option Λ × Γ) : Option Λ :=
  match rc.1 with
  | some q => extractMoveLeft (M q rc.2)
  | none => none

private lemma tmStepCellRaw_none_aux (l : List ℕ) (ol : Option ℕ) (al ac : ℕ)
    (or' : Option ℕ) (ar : ℕ) :
    tmStepCellRaw l (ol, al) (none, ac) (or', ar) =
      (rawFromLeft l (ol, al)).elim
        ((rawFromRight l (or', ar)).elim
          (some (none, ac)) (fun q' ↦ some (some q', ac)))
        (fun q' ↦ some (some q', ac)) := by
  simp only [tmStepCellRaw]
  change (let fromLeft := rawFromLeft l (ol, al); let fromRight := rawFromRight l (or', ar);
    match fromLeft, fromRight with
    | some q', _ => some (some q', ac)
    | none, some q' => some (some q', ac)
    | none, none => some (none, ac)) = _
  cases rawFromLeft l (ol, al) <;> cases rawFromRight l (or', ar) <;> rfl

private lemma tmStepCell_none_aux {Γ Λ : Type*} [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (lc rc : Option Λ × Γ) (ac : Γ) :
    tmStepCell M lc (none, ac) rc =
      (tmFromLeft M lc).elim
        ((tmFromRight M rc).elim (some (none, ac)) (fun q' ↦ some (some q', ac)))
        (fun q' ↦ some (some q', ac)) := by
  rw [tmStepCell_def]
  change (let fromLeft := tmFromLeft M lc; let fromRight := tmFromRight M rc;
    match fromLeft, fromRight with
    | some q', _ => some (some q', ac)
    | none, some q' => some (some q', ac)
    | none, none => some (none, ac)) = _
  cases tmFromLeft M lc <;> cases tmFromRight M rc <;> rfl

private lemma match_fromLeft_map {Λ : Type*} (f : Λ → ℕ)
    (o : Option (Λ × TM0.Stmt (Fin (univGammaCardPred + 1)))) :
    (match o.map (fun p ↦ (f p.1, stmtToNat p.2)) with
      | some (q', true, 1) => some q' | _ => none) =
    (extractMoveRight o).map f := by
  cases o with
  | none => rfl
  | some p =>
    rcases p with ⟨q', s⟩
    cases s with
    | move d => cases d <;> simp [extractMoveRight]
    | write _ => simp [extractMoveRight]

private lemma match_fromRight_map {Λ : Type*} (f : Λ → ℕ)
    (o : Option (Λ × TM0.Stmt (Fin (univGammaCardPred + 1)))) :
    (match o.map (fun p ↦ (f p.1, stmtToNat p.2)) with
      | some (q', true, 0) => some q' | _ => none) =
    (extractMoveLeft o).map f := by
  cases o with
  | none => rfl
  | some p =>
    rcases p with ⟨q', s⟩
    cases s with
    | move d => cases d <;> simp [extractMoveLeft]
    | write _ => simp [extractMoveLeft]

private lemma rawFromLeft_eq (l : List (Fin (univGammaCardPred + 1))) {lc : RawCell}
    (hl1 : ∀ q ∈ lc.1, q < 1 + 2 * l.length + (univStateCardPred + 1))
    (hl2 : lc.2 < univGammaCardPred + 1) :
    rawFromLeft (l.map Fin.val) lc =
      (tmFromLeft (prependInput univFinTM0 l) (decodeCell l.length lc)).map
        fun s ↦ (stateEncode l.length s).1 := by
  rcases lc with ⟨ol, al⟩
  cases ol with
  | none => rfl
  | some q =>
    have hq : q < 1 + 2 * l.length + (univStateCardPred + 1) := hl1 q rfl
    have hdec_l :
        decodeCell l.length (some q, al) = (some (stateDecode l.length q), ⟨al, hl2⟩) := by
      simp [decodeCell, hl2]
    rw [hdec_l]
    exact (congrArg (fun o ↦ match o with | some (q', true, 1) => some q' | _ => none)
      (stepRaw_eq l hq ⟨al, hl2⟩)).trans
        (match_fromLeft_map (fun s ↦ (stateEncode l.length s).1) _)

private lemma rawFromRight_eq (l : List (Fin (univGammaCardPred + 1))) {rc : RawCell}
    (hr1 : ∀ q ∈ rc.1, q < 1 + 2 * l.length + (univStateCardPred + 1))
    (hr2 : rc.2 < univGammaCardPred + 1) :
    rawFromRight (l.map Fin.val) rc =
      (tmFromRight (prependInput univFinTM0 l) (decodeCell l.length rc)).map
        fun s ↦ (stateEncode l.length s).1 := by
  rcases rc with ⟨or', ar⟩
  cases or' with
  | none => rfl
  | some q =>
    have hq : q < 1 + 2 * l.length + (univStateCardPred + 1) := hr1 q rfl
    have hdec_r :
        decodeCell l.length (some q, ar) = (some (stateDecode l.length q), ⟨ar, hr2⟩) := by
      simp [decodeCell, hr2]
    rw [hdec_r]
    exact (congrArg (fun o ↦ match o with | some (q', true, 0) => some q' | _ => none)
      (stepRaw_eq l hq ⟨ar, hr2⟩)).trans
        (match_fromRight_map (fun s ↦ (stateEncode l.length s).1) _)

private lemma tmStepCellRaw_eq (l : List (Fin (univGammaCardPred + 1))) {lc cc rc : RawCell}
    (hl1 : ∀ q ∈ lc.1, q < 1 + 2 * l.length + (univStateCardPred + 1))
    (hl2 : lc.2 < univGammaCardPred + 1)
    (hc1 : ∀ q ∈ cc.1, q < 1 + 2 * l.length + (univStateCardPred + 1))
    (hc2 : cc.2 < univGammaCardPred + 1)
    (hr1 : ∀ q ∈ rc.1, q < 1 + 2 * l.length + (univStateCardPred + 1))
    (hr2 : rc.2 < univGammaCardPred + 1) :
    tmStepCellRaw (l.map Fin.val) lc cc rc =
      (tmStepCell (prependInput univFinTM0 l)
        (decodeCell l.length lc) (decodeCell l.length cc) (decodeCell l.length rc)).map
          (encodeCell l.length) := by
  rcases lc with ⟨ol, al⟩
  rcases cc with ⟨oc, ac⟩
  rcases rc with ⟨or', ar⟩
  cases oc with
  | some q =>
    have hq : q < 1 + 2 * l.length + (univStateCardPred + 1) := hc1 q rfl
    simp only [tmStepCellRaw, tmStepCell_def, decodeCell, Option.map_some, hc2, ↓reduceDIte]
    rw [stepRaw_eq l hq ⟨ac, hc2⟩]
    cases (prependInput univFinTM0 l (stateDecode l.length q) ⟨ac, hc2⟩) with
    | none => rfl
    | some p =>
      rcases p with ⟨q', s⟩
      cases s with
      | move d => cases d <;> simp [encodeCell]
      | write b => simp [encodeCell]
  | none =>
    have hdec_c_eq : decodeCell l.length (none, ac) = (none, ⟨ac, hc2⟩) := by
      simp [decodeCell, hc2]
    rw [tmStepCellRaw_none_aux, hdec_c_eq, tmStepCell_none_aux,
      rawFromLeft_eq l hl1 hl2, rawFromRight_eq l hr1 hr2]
    have h_elim_map :
        ∀ (a b : Option (PrependState (Fin (univStateCardPred + 1)) l.length)),
          (a.map fun s ↦ (stateEncode l.length s).1).elim
            ((b.map fun s ↦ (stateEncode l.length s).1).elim
              (some (none, ac)) (fun q' ↦ some (some q', ac)))
            (fun q' ↦ some (some q', ac)) =
          (a.elim
            (b.elim (some (none, (⟨ac, hc2⟩ : Fin (univGammaCardPred + 1))))
              (fun q' ↦ some (some q', (⟨ac, hc2⟩ : Fin (univGammaCardPred + 1)))))
            (fun q' ↦ some (some q', (⟨ac, hc2⟩ : Fin (univGammaCardPred + 1))))).map
            (encodeCell l.length) := fun a b ↦ by
      cases a <;> cases b <;> rfl
    exact h_elim_map _ _

private lemma tileValidRaw_eq (l : List (Fin (univGammaCardPred + 1))) {r : RawTile}
    (hr : r ∈ allRawTiles l.length) :
    tileValidRaw (l.map Fin.val) r =
      tileValid (prependInput univFinTM0 l) (decodeTile l.length r) := by
  obtain ⟨_, hd, hnd, _, _, hc1, hc2, _, _⟩ := mem_allRawTiles_bounds hr
  have henc_c : encodeCell l.length (decodeCell l.length (rCenterCell r)) = rCenterCell r :=
    encodeCell_decodeCell l.length hc1 hc2
  have hzero_cell :
      encodeCell l.length (if rPrevIsLastCol r then some default else none, default) =
        (bif rPrevIsLastCol r then some 0 else none, 0) := by
    cases rPrevIsLastCol r <;>
      simp [encodeCell, PrependState.default_eq_init, stateEncode, Fin.default_eq_zero]
  have hbeq_init :
      (rCenterCell r == (bif rPrevIsLastCol r then some 0 else none, 0)) =
        (decodeCell l.length (rCenterCell r) ==
          (if rPrevIsLastCol r then some default else none, default)) := by
    conv_lhs => rw [← henc_c, ← hzero_cell]
    exact Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq]
      exact (encodeCell_injective l.length).eq_iff)
  have hhh := hereHaltedRaw_eq l hc1 hc2
  simp only [tileValidRaw, tileValid_def, decodeTile, hd, hnd, ↓reduceDIte, hbeq_init, hhh]
  cases rPrevIsLastCol r <;> rfl

private lemma horizRelRaw_eq (l : List (Fin (univGammaCardPred + 1))) {r₁ r₂ : RawTile}
    (hr₁ : r₁ ∈ allRawTiles l.length) (hr₂ : r₂ ∈ allRawTiles l.length) :
    horizRelRaw (l.map Fin.val) r₁ r₂ =
      horizRel (prependInput univFinTM0 l) (decodeTile l.length r₁) (decodeTile l.length r₂) := by
  obtain ⟨hk1, hd1, hnd1, _, _, hc11, hc12, hr11, hr12⟩ := mem_allRawTiles_bounds hr₁
  obtain ⟨hk2, hd2, hnd2, hl21, hl22, hc21, hc22, _, _⟩ := mem_allRawTiles_bounds hr₂
  have hk := kariMatchH_eq hk1 hk2
  rw [← List.getD_eq_getElem _ default hk1, ← List.getD_eq_getElem _ default hk2] at hk
  have hec1 : encodeCell l.length (decodeCell l.length (rCenterCell r₁)) = rCenterCell r₁ :=
    encodeCell_decodeCell l.length hc11 hc12
  have hel2 : encodeCell l.length (decodeCell l.length (rLeftCell r₂)) = rLeftCell r₂ :=
    encodeCell_decodeCell l.length hl21 hl22
  have her1 : encodeCell l.length (decodeCell l.length (rRightCell r₁)) = rRightCell r₁ :=
    encodeCell_decodeCell l.length hr11 hr12
  have hec2 : encodeCell l.length (decodeCell l.length (rCenterCell r₂)) = rCenterCell r₂ :=
    encodeCell_decodeCell l.length hc21 hc22
  have hcl :
      (rCenterCell r₁ == rLeftCell r₂) =
        (decodeCell l.length (rCenterCell r₁) == decodeCell l.length (rLeftCell r₂)) := by
    conv_lhs => rw [← hec1, ← hel2]
    exact Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq]
      exact (encodeCell_injective l.length).eq_iff)
  have hrc :
      (rRightCell r₁ == rCenterCell r₂) =
        (decodeCell l.length (rRightCell r₁) == decodeCell l.length (rCenterCell r₂)) := by
    conv_lhs => rw [← her1, ← hec2]
    exact Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq]
      exact (encodeCell_injective l.length).eq_iff)
  have hnd_eq :
      (rNextDigit r₁ == rDigit r₂) =
        ((⟨rNextDigit r₁, hnd1⟩ : Fin 3) == ⟨rDigit r₂, hd2⟩) := by
    simp [Fin.ext_iff]
  rw [horizRelRaw, horizRel_def, tileValidRaw_eq l hr₁, tileValidRaw_eq l hr₂, hk, hcl, hrc]
  simp only [decodeTile, hd2, hnd1, ↓reduceDIte, ← hnd_eq, Bool.and_assoc]

private lemma vertRelRaw_eq (l : List (Fin (univGammaCardPred + 1))) {r₁ r₂ : RawTile}
    (hr₁ : r₁ ∈ allRawTiles l.length) (hr₂ : r₂ ∈ allRawTiles l.length) :
    vertRelRaw (l.map Fin.val) r₁ r₂ =
      vertRel (prependInput univFinTM0 l) (decodeTile l.length r₁) (decodeTile l.length r₂) := by
  obtain ⟨hk1, _, _, hl11, hl12, hc11, hc12, hr11, hr12⟩ := mem_allRawTiles_bounds hr₁
  obtain ⟨hk2, _, _, _, _, hc21, hc22, _, _⟩ := mem_allRawTiles_bounds hr₂
  have hk := kariMatchV_eq hk1 hk2
  rw [← List.getD_eq_getElem _ default hk1, ← List.getD_eq_getElem _ default hk2] at hk
  have hstep := tmStepCellRaw_eq l hl11 hl12 hc11 hc12 hr11 hr12
  have hec2 : encodeCell l.length (decodeCell l.length (rCenterCell r₂)) = rCenterCell r₂ :=
    encodeCell_decodeCell l.length hc21 hc22
  have hstep_eq :
      (tmStepCellRaw (l.map Fin.val) (rLeftCell r₁) (rCenterCell r₁) (rRightCell r₁) ==
          some (rCenterCell r₂)) =
        (tmStepCell (prependInput univFinTM0 l) (decodeCell l.length (rLeftCell r₁))
          (decodeCell l.length (rCenterCell r₁)) (decodeCell l.length (rRightCell r₁)) ==
            some (decodeCell l.length (rCenterCell r₂))) := by
    rw [hstep]
    conv_lhs => rw [← hec2]
    change (_ == Option.map (encodeCell l.length) (some (decodeCell l.length (rCenterCell r₂)))) = _
    exact Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq]
      exact (Option.map_injective (encodeCell_injective l.length)).eq_iff)
  rw [vertRelRaw, vertRel_def, tileValidRaw_eq l hr₁, tileValidRaw_eq l hr₂]
  simp only [decodeTile]
  by_cases hrinit : rIsInitRow r₂ = true <;> simp [hrinit, hk, hstep_eq, Bool.and_assoc]

end TileEquivalence

/-! ### 4. `codeToFinWang`, Computability, and `thm:import` -/

section CodeToWang

private noncomputable def rawWangOfInput (l : List ℕ) : FinWangSystem :=
  let tiles := allRawTiles l.length
  let idxs := List.range tiles.length
  let horizPairs := idxs.flatMap fun i ↦
    idxs.flatMap fun j ↦
      match tiles[i]?, tiles[j]? with
      | some r₁, some r₂ => if horizRelRaw l r₁ r₂ then [(i, j)] else []
      | _, _ => []
  let vertPairs := idxs.flatMap fun i ↦
    idxs.flatMap fun j ↦
      match tiles[i]?, tiles[j]? with
      | some r₁, some r₂ => if vertRelRaw l r₁ r₂ then [(i, j)] else []
      | _, _ => []
  ⟨tiles.length - 1, horizPairs, vertPairs⟩

private lemma primrec_rawWangOfInput : Primrec rawWangOfInput := by
  have htiles : Primrec (fun l : List ℕ ↦ allRawTiles l.length) :=
    primrec_allRawTiles.comp Primrec.list_length
  have hidxs : Primrec (fun l : List ℕ ↦ List.range (allRawTiles l.length).length) :=
    Primrec.list_range.comp (Primrec.list_length.comp htiles)
  have hmkPairs : ∀ rel : List ℕ × RawTile × RawTile → Bool,
      Primrec rel →
      Primrec (fun l : List ℕ ↦
        (List.range (allRawTiles l.length).length).flatMap fun i ↦
          (List.range (allRawTiles l.length).length).flatMap fun j ↦
            match (allRawTiles l.length)[i]?, (allRawTiles l.length)[j]? with
            | some r₁, some r₂ => if rel (l, r₁, r₂) then [(i, j)] else []
            | _, _ => []) := fun rel hrel ↦ by
    have hinner :
        Primrec₂ (fun (p : List ℕ × ℕ) (j : ℕ) ↦
          match (allRawTiles p.1.length)[p.2]?, (allRawTiles p.1.length)[j]? with
          | some r₁, some r₂ => if rel (p.1, r₁, r₂) then [(p.2, j)] else []
          | _, _ => []) := by
      have hr₁ : Primrec (fun x : (List ℕ × ℕ) × ℕ ↦ (allRawTiles x.1.1.length)[x.1.2]?) :=
        Primrec.list_getElem?.comp (htiles.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)
      have hr₂ : Primrec (fun x : (List ℕ × ℕ) × ℕ ↦ (allRawTiles x.1.1.length)[x.2]?) :=
        Primrec.list_getElem?.comp (htiles.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
      have hboth :
          Primrec₂ (fun (x : (List ℕ × ℕ) × ℕ) (r₁ : RawTile) ↦
            Option.casesOn (motive := fun _ ↦ List (ℕ × ℕ)) (allRawTiles x.1.1.length)[x.2]? []
              fun r₂ ↦ if rel (x.1.1, r₁, r₂) = true then [(x.1.2, x.2)] else []) :=
        Primrec₂.mk <| Primrec.option_casesOn (hr₂.comp Primrec.fst) (Primrec.const [])
          (Primrec.ite
            (Primrec.eq.comp
              (hrel.comp (Primrec.pair
                (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
                (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
              (Primrec.const true))
            (Primrec₂.comp Primrec.list_cons
              (Primrec.pair
                (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
                (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.const []))
            (Primrec.const [])).to₂
      refine Primrec₂.mk <| (Primrec.option_casesOn hr₁ (Primrec.const []) hboth).of_eq fun x ↦ ?_
      cases (allRawTiles x.1.1.length)[x.1.2]? <;>
      cases (allRawTiles x.1.1.length)[x.2]? <;> rfl
    have houter :
        Primrec₂ (fun (l : List ℕ) (i : ℕ) ↦
          (List.range (allRawTiles l.length).length).flatMap fun j ↦
            match (allRawTiles l.length)[i]?, (allRawTiles l.length)[j]? with
            | some r₁, some r₂ => if rel (l, r₁, r₂) then [(i, j)] else []
            | _, _ => []) :=
      Primrec₂.mk <| Primrec.list_flatMap (hidxs.comp Primrec.fst) hinner
    exact Primrec.list_flatMap hidxs houter
  exact (primrec_finWangSystem_mk
    (Primrec.nat_sub.comp (Primrec.list_length.comp htiles) (Primrec.const 1))
    (hmkPairs (fun p ↦ horizRelRaw p.1 p.2.1 p.2.2) primrec_horizRelRaw)
    (hmkPairs (fun p ↦ vertRelRaw p.1 p.2.1 p.2.2) primrec_vertRelRaw)).of_eq fun _ ↦ rfl

private lemma rawWangOfInput_sizePred_succ (l : List ℕ) :
    (rawWangOfInput l).sizePred + 1 = (allRawTiles l.length).length :=
  Nat.sub_add_cancel (allRawTiles_length_pos l.length)

private lemma mem_rawWangOfInput_horizPairs {l : List ℕ} {i j : ℕ} :
    (i, j) ∈ (rawWangOfInput l).horizPairs ↔
      ∃ (hi : i < (allRawTiles l.length).length) (hj : j < (allRawTiles l.length).length),
        horizRelRaw l ((allRawTiles l.length)[i]'hi) ((allRawTiles l.length)[j]'hj) = true := by
  simp only [rawWangOfInput, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h
    split_ifs at h with hrel
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨ha, hb, hrel⟩
    · simp at h
  · rintro ⟨hi, hj, hrel⟩
    refine ⟨i, hi, j, hj, ?_⟩
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hrel]

private lemma mem_rawWangOfInput_vertPairs {l : List ℕ} {i j : ℕ} :
    (i, j) ∈ (rawWangOfInput l).vertPairs ↔
      ∃ (hi : i < (allRawTiles l.length).length) (hj : j < (allRawTiles l.length).length),
        vertRelRaw l ((allRawTiles l.length)[i]'hi) ((allRawTiles l.length)[j]'hj) = true := by
  simp only [rawWangOfInput, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h
    split_ifs at h with hrel
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨ha, hb, hrel⟩
    · simp at h
  · rintro ⟨hi, hj, hrel⟩
    refine ⟨i, hi, j, hj, ?_⟩
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hrel]

private lemma tilesTorus_tm0EmptyWang_iff_finWang (l : List (Fin (univGammaCardPred + 1))) :
    TilesTorus (tm0EmptyWang (prependInput univFinTM0 l)) ↔
      TilesTorus (rawWangOfInput (l.map Fin.val)).toWangSystem := by
  let D := rawWangOfInput (l.map Fin.val)
  let tiles := allRawTiles l.length
  have hlen : D.sizePred + 1 = tiles.length := by
    simpa [D, tiles, List.length_map] using rawWangOfInput_sizePred_succ (l.map Fin.val)
  have hmem_get : ∀ {i : ℕ} (hi : i < tiles.length), tiles[i] ∈ allRawTiles l.length :=
    fun hi ↦ List.getElem_mem hi
  constructor
  · rw [tilesTorus_iff]
    rintro ⟨m, n, τ, hτ⟩
    rw [isTorusTiling_iff] at hτ
    rcases hτ with ⟨hm, hn, hτ⟩
    let encIdx : ZMod m × ZMod n → Fin (D.sizePred + 1) := fun xy ↦
      let k := tiles.idxOf (encodeTile l.length (τ xy))
      ⟨k, by
        rw [hlen]
        exact List.idxOf_lt_length_of_mem (encodeTile_mem_allRawTiles l.length (τ xy))⟩
    refine tilesTorus_iff.mpr ⟨m, n, encIdx, isTorusTiling_iff.mpr ⟨hm, hn, fun i j ↦ ?_⟩⟩
    obtain ⟨hh, hv⟩ := hτ i j
    rw [mem_tm0EmptyWang_horiz] at hh
    rw [mem_tm0EmptyWang_vert] at hv
    have hi1 : (encIdx (i, j)).1 < (allRawTiles (l.map Fin.val).length).length := by
      simpa [List.length_map, tiles] using Nat.lt_of_lt_of_eq (encIdx (i, j)).2 hlen
    have hi2 : (encIdx (i + 1, j)).1 < (allRawTiles (l.map Fin.val).length).length := by
      simpa [List.length_map, tiles] using Nat.lt_of_lt_of_eq (encIdx (i + 1, j)).2 hlen
    have hj1 : (encIdx (i, j + 1)).1 < (allRawTiles (l.map Fin.val).length).length := by
      simpa [List.length_map, tiles] using Nat.lt_of_lt_of_eq (encIdx (i, j + 1)).2 hlen
    have hget : ∀ xy,
        (allRawTiles l.length)[(encIdx xy).1]'(Nat.lt_of_lt_of_eq (encIdx xy).2 hlen) =
          encodeTile l.length (τ xy) := fun xy ↦ by
      simp only [encIdx, tiles]
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem
        (encodeTile_mem_allRawTiles l.length (τ xy)))
    have hm1 : encodeTile l.length (τ (i, j)) ∈ allRawTiles l.length :=
      encodeTile_mem_allRawTiles l.length _
    have hm2 : encodeTile l.length (τ (i + 1, j)) ∈ allRawTiles l.length :=
      encodeTile_mem_allRawTiles l.length _
    have hm3 : encodeTile l.length (τ (i, j + 1)) ∈ allRawTiles l.length :=
      encodeTile_mem_allRawTiles l.length _
    have hh_raw :
        horizRelRaw (l.map Fin.val) (encodeTile l.length (τ (i, j)))
          (encodeTile l.length (τ (i + 1, j))) = true := by
      rw [horizRelRaw_eq l hm1 hm2, decodeTile_encodeTile, decodeTile_encodeTile]
      exact hh
    have hv_raw :
        vertRelRaw (l.map Fin.val) (encodeTile l.length (τ (i, j)))
          (encodeTile l.length (τ (i, j + 1))) = true := by
      rw [vertRelRaw_eq l hm1 hm3, decodeTile_encodeTile, decodeTile_encodeTile]
      exact hv
    rw [D.mem_toWangSystem_horiz, D.mem_toWangSystem_vert]
    constructor
    · refine mem_rawWangOfInput_horizPairs.mpr ⟨hi1, hi2, ?_⟩
      simpa [hget] using hh_raw
    · refine mem_rawWangOfInput_vertPairs.mpr ⟨hi1, hj1, ?_⟩
      simpa [hget] using hv_raw
  · rw [tilesTorus_iff]
    rintro ⟨m, n, σ, hσ⟩
    rw [isTorusTiling_iff] at hσ
    rcases hσ with ⟨hm, hn, hσ⟩
    let τ : ZMod m × ZMod n → PeriodicDominoTile (Fin (univGammaCardPred + 1))
        (PrependState (Fin (univStateCardPred + 1)) l.length) := fun xy ↦
      decodeTile l.length (tiles[(σ xy).1]'(Nat.lt_of_lt_of_eq (σ xy).2 hlen))
    refine tilesTorus_iff.mpr ⟨m, n, τ, isTorusTiling_iff.mpr ⟨hm, hn, fun i j ↦ ?_⟩⟩
    obtain ⟨hh, hv⟩ := hσ i j
    rw [D.mem_toWangSystem_horiz] at hh
    rw [D.mem_toWangSystem_vert] at hv
    obtain ⟨_, _, hh'⟩ := mem_rawWangOfInput_horizPairs.mp hh
    obtain ⟨_, _, hv'⟩ := mem_rawWangOfInput_vertPairs.mp hv
    have hmh := hmem_get (Nat.lt_of_lt_of_eq (σ (i, j)).2 hlen)
    have hmh1 := hmem_get (Nat.lt_of_lt_of_eq (σ (i + 1, j)).2 hlen)
    have hmv1 := hmem_get (Nat.lt_of_lt_of_eq (σ (i, j + 1)).2 hlen)
    rw [mem_tm0EmptyWang_horiz, mem_tm0EmptyWang_vert]
    constructor
    · rw [← horizRelRaw_eq l hmh hmh1]
      simpa [tiles, List.length_map] using hh'
    · rw [← vertRelRaw_eq l hmh hmv1]
      simpa [tiles, List.length_map] using hv'

/-- Effective construction computing a finite Wang system `D_q : FinWangSystem` from a
pair `q = (c, x) : Nat.Partrec.Code × ℕ`. -/
noncomputable def codeToFinWang (q : Nat.Partrec.Code × ℕ) : FinWangSystem :=
  rawWangOfInput ((univInputFin q).map Fin.val)

/-- `codeToFinWang` is primitive recursive. -/
theorem primrec_codeToFinWang : Primrec codeToFinWang :=
  primrec_rawWangOfInput.comp primrec_univInputFin_map_val

/-- `codeToFinWang` is computable. -/
theorem computable_codeToFinWang : Computable codeToFinWang :=
  primrec_codeToFinWang.to_comp

/-- **Effective Periodic Domino Theorem** (`thm:import`):
for any `q = (c, x) : Nat.Partrec.Code × ℕ`, `c` halts on `x` if and only if
`codeToFinWang q` tiles a finite torus. -/
theorem tilesTorus_codeToFinWang_iff (q : Nat.Partrec.Code × ℕ) :
    (q.1.eval q.2).Dom ↔ TilesTorus (codeToFinWang q).toWangSystem := by
  have h1 : (q.1.eval q.2).Dom ↔ (TM0.eval univFinTM0 (univInputFin q)).Dom :=
    (univFinTM0_eval_dom_iff q).symm
  have h2 : (TM0.eval univFinTM0 (univInputFin q)).Dom ↔
      (TM0.eval (prependInput univFinTM0 (univInputFin q)) []).Dom :=
    (tm0_eval_prependInput_dom univFinTM0 (univInputFin q)).symm
  have h3 : (TM0.eval (prependInput univFinTM0 (univInputFin q)) []).Dom ↔
      TilesTorus (tm0EmptyWang (prependInput univFinTM0 (univInputFin q))) :=
    tm0_eval_nil_dom_iff_tilesTorus (prependInput univFinTM0 (univInputFin q))
  have h4 : TilesTorus (tm0EmptyWang (prependInput univFinTM0 (univInputFin q))) ↔
      TilesTorus (codeToFinWang q).toWangSystem :=
    tilesTorus_tm0EmptyWang_iff_finWang (univInputFin q)
  exact h1.trans (h2.trans (h3.trans h4))

end CodeToWang

end Papers.arxiv_2609_11576
