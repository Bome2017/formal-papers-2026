module

public import Papers.arxiv_2609_11576.UpperBound
public import Papers.arxiv_2609_11576.PrependTM0

import PaperLib.Logic.Intuitionistic.Intermediate
import Mathlib.Computability.Primrec.List
import Papers.arxiv_2609_11576.RealizationToTorus
import Papers.arxiv_2609_11576.TorusToRealization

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
# Computable Recognizing Formula Reduction (`D ↦ α_D`)

Formalizes the primitive recursive coding of `WM(D)` over `ℕ`, the computable reduction
`finWangToAlphaNat : FinWangSystem → IntFormula ℕ` (`D ↦ α_D`), and the torus-tiling equivalence
`\eqref{eq:old-5-6}` in Section 6 of Pawel Pawlowski, *Medvedev Logic is
Not Decidable. It is $\Pi^0_1$-complete. Who Would Have Guessed?* (`arXiv:2609.11576v1`).

## Main declarations

- `Papers.arxiv_2609_11576.encodeWMGen`, `decodeWMGen`, `wmGenEquivNat`,
  `instPrimcodableWMGenNat`, `encodeWMMax`, `decodeWMMax`, `wmMaxEquivNat`,
  `instPrimcodableWMMaxNat`, `encodeWMMid`, `decodeWMMid`, `wmMidEquivNat`,
  `instPrimcodableWMMidNat`, `encodeWMRole`, `decodeWMRole`, `wmRoleEquivNat`,
  `instPrimcodableWMRoleNat`: primitive recursive codings of Wang–Medvedev role types over `ℕ`.
- `Papers.arxiv_2609_11576.finWangTs`, `finWangDemands`: explicit tile-index and demand lists
  for `FinWangSystem`.
- `Papers.arxiv_2609_11576.finWangToAlphaNat`, `primrec_finWangToAlphaNat`,
  `computable_finWangToAlphaNat`: primitive recursive recognizing formula `α_D`.
- `Papers.arxiv_2609_11576.tilesTorus_finWang_iff_not_mem_mlLogic`: torus-tiling equivalence
  `\eqref{eq:old-5-6}` (`TilesTorus D.toWangSystem ↔ finWangToAlphaNat D ∉ mlLogic`).

## Source correspondence

- `The_one.tex` (`\label{sec:assembly}`, `\eqref{eq:old-5-6}`):
  `finWangToAlphaNat`, `primrec_finWangToAlphaNat`, `computable_finWangToAlphaNat`,
  `tilesTorus_finWang_iff_not_mem_mlLogic`.
-/

public section

namespace Papers.arxiv_2609_11576

universe u v

/-! ### 1. Primitive Recursive Coding of `WM(D)` over `ℕ` -/

section WMCoding

private lemma primrec_list_any' {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).any (p a)) := by
  let step : α → β × Bool → Bool := fun a q ↦ p a q.1 || q.2
  have hstep : Primrec₂ step :=
    (Primrec.or.comp (hp.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂
  refine (Primrec.list_foldr hf (Primrec.const false) hstep).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => simp [List.any_cons, step, ih]

private lemma primrec₂_list_elem' {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (l : List α) (x : α) ↦ l.elem x) := by
  let p : List α × α → α → Bool := fun a y ↦ decide (y = a.2)
  have hp : Primrec₂ p :=
    Primrec₂.mk (Primrec.beq.comp .snd (Primrec.snd.comp .fst))
  refine Primrec₂.mk <| (primrec_list_any' .fst hp).of_eq fun ⟨l, x⟩ ↦ ?_
  rw [Bool.eq_iff_iff]
  simp only [p, List.any_eq_true, decide_eq_true_eq, List.elem_eq_mem]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Effective natural-number encoding of `WMGen ℕ`. -/
def encodeWMGen : WMGen ℕ → ℕ
  | .colStep => 0
  | .rowStep => 1
  | .hSource t => 4 * t + 2
  | .hCandidate t => 4 * t + 3
  | .vSource t => 4 * t + 4
  | .vCandidate t => 4 * t + 5

/-- Effective inverse decoder `ℕ → WMGen ℕ`. -/
def decodeWMGen (n : ℕ) : WMGen ℕ :=
  match n with
  | 0 => .colStep
  | 1 => .rowStep
  | k + 2 =>
    match k % 4 with
    | 0 => .hSource (k / 4)
    | 1 => .hCandidate (k / 4)
    | 2 => .vSource (k / 4)
    | _ => .vCandidate (k / 4)

@[simp]
lemma decodeWMGen_encodeWMGen (g : WMGen ℕ) : decodeWMGen (encodeWMGen g) = g := by
  cases g with
  | colStep => rfl
  | rowStep => rfl
  | hSource t =>
    dsimp only [encodeWMGen, decodeWMGen]
    have hq : (4 * t) / 4 = t := by omega
    have hr : (4 * t) % 4 = 0 := by omega
    simp [hq, hr]
  | hCandidate t =>
    dsimp only [encodeWMGen, decodeWMGen]
    have hq : (4 * t + 1) / 4 = t := by omega
    have hr : (4 * t + 1) % 4 = 1 := by omega
    simp [hq, hr]
  | vSource t =>
    dsimp only [encodeWMGen, decodeWMGen]
    have hq : (4 * t + 2) / 4 = t := by omega
    have hr : (4 * t + 2) % 4 = 2 := by omega
    simp [hq, hr]
  | vCandidate t =>
    dsimp only [encodeWMGen, decodeWMGen]
    have hq : (4 * t + 3) / 4 = t := by omega
    have hr : (4 * t + 3) % 4 = 3 := by omega
    simp [hq, hr]

@[simp]
lemma encodeWMGen_decodeWMGen (n : ℕ) : encodeWMGen (decodeWMGen n) = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    dsimp only [decodeWMGen]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with hr | hr | hr | hr <;> simp [hr, encodeWMGen] <;> omega

/-- Explicit bijection `WMGen ℕ ≃ ℕ` backing `instPrimcodableWMGenNat`. -/
def wmGenEquivNat : WMGen ℕ ≃ ℕ where
  toFun := encodeWMGen
  invFun := decodeWMGen
  left_inv := decodeWMGen_encodeWMGen
  right_inv := encodeWMGen_decodeWMGen

/-- Scoped `Primcodable` instance on `WMGen ℕ`. -/
scoped instance instPrimcodableWMGenNat : Primcodable (WMGen ℕ) :=
  Primcodable.ofEquiv ℕ wmGenEquivNat

@[simp]
lemma encode_wmGen_eq (g : WMGen ℕ) : Encodable.encode g = encodeWMGen g := by rfl

private lemma primrec_wmGen_lin (f : ℕ → WMGen ℕ) (k : ℕ)
    (hk : ∀ t : ℕ, encodeWMGen (f t) = 4 * t + k) : Primrec f := by
  rw [← Primrec.encode_iff]
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) .id)
    (Primrec.const k)).of_eq fun t ↦ by simp [hk t]

private lemma primrec_wmGen_hSource : Primrec (WMGen.hSource : ℕ → WMGen ℕ) :=
  primrec_wmGen_lin WMGen.hSource 2 fun _ ↦ rfl

private lemma primrec_wmGen_hCandidate : Primrec (WMGen.hCandidate : ℕ → WMGen ℕ) :=
  primrec_wmGen_lin WMGen.hCandidate 3 fun _ ↦ rfl

private lemma primrec_wmGen_vSource : Primrec (WMGen.vSource : ℕ → WMGen ℕ) :=
  primrec_wmGen_lin WMGen.vSource 4 fun _ ↦ rfl

private lemma primrec_wmGen_vCandidate : Primrec (WMGen.vCandidate : ℕ → WMGen ℕ) :=
  primrec_wmGen_lin WMGen.vCandidate 5 fun _ ↦ rfl

private lemma primrec_decodeWMGen : Primrec decodeWMGen := by
  rw [← Primrec.encode_iff]
  exact Primrec.id.of_eq fun n ↦ by simp

/-- Effective natural-number encoding of `WMMax ℕ`. -/
def encodeWMMax : WMMax ℕ → ℕ
  | .sameCol => 0
  | .nextCol => 1
  | .tagCol => 2
  | .sameRow => 3
  | .nextRow => 4
  | .tagRow => 5
  | .key g => encodeWMGen g + 6

/-- Effective inverse decoder `ℕ → WMMax ℕ`. -/
def decodeWMMax (n : ℕ) : WMMax ℕ :=
  match n with
  | 0 => .sameCol
  | 1 => .nextCol
  | 2 => .tagCol
  | 3 => .sameRow
  | 4 => .nextRow
  | 5 => .tagRow
  | k + 6 => .key (decodeWMGen k)

@[simp]
lemma decodeWMMax_encodeWMMax (x : WMMax ℕ) : decodeWMMax (encodeWMMax x) = x := by
  cases x with
  | sameCol | nextCol | tagCol | sameRow | nextRow | tagRow => rfl
  | key g => simp [encodeWMMax, decodeWMMax]

@[simp]
lemma encodeWMMax_decodeWMMax (n : ℕ) : encodeWMMax (decodeWMMax n) = n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => simp [decodeWMMax, encodeWMMax]

/-- Explicit bijection `WMMax ℕ ≃ ℕ` backing `instPrimcodableWMMaxNat`. -/
def wmMaxEquivNat : WMMax ℕ ≃ ℕ where
  toFun := encodeWMMax
  invFun := decodeWMMax
  left_inv := decodeWMMax_encodeWMMax
  right_inv := encodeWMMax_decodeWMMax

/-- Scoped `Primcodable` instance on `WMMax ℕ`. -/
scoped instance instPrimcodableWMMaxNat : Primcodable (WMMax ℕ) :=
  Primcodable.ofEquiv ℕ wmMaxEquivNat

@[simp]
lemma encode_wmMax_eq (x : WMMax ℕ) : Encodable.encode x = encodeWMMax x := by rfl

private lemma primrec_wmMax_key : Primrec (WMMax.key : WMGen ℕ → WMMax ℕ) := by
  rw [← Primrec.encode_iff]
  exact (Primrec.nat_add.comp Primrec.encode (Primrec.const 6)).of_eq fun g ↦ by
    simp [encodeWMMax]

private lemma primrec_decodeWMMax : Primrec decodeWMMax := by
  rw [← Primrec.encode_iff]
  exact Primrec.id.of_eq fun n ↦ by simp

/-- Effective natural-number encoding of `WMMid ℕ`. -/
def encodeWMMid : WMMid ℕ → ℕ
  | .col => 0
  | .colSep => 1
  | .notNextCol => 2
  | .notSameCol => 3
  | .row => 4
  | .rowSep => 5
  | .notNextRow => 6
  | .notSameRow => 7
  | .cell t => 5 * t + 8
  | .hExpected t => 5 * t + 9
  | .vExpected t => 5 * t + 10
  | .gen g => 5 * encodeWMGen g + 11
  | .provider g => 5 * encodeWMGen g + 12

/-- Effective inverse decoder `ℕ → WMMid ℕ`. -/
def decodeWMMid (n : ℕ) : WMMid ℕ :=
  match n with
  | 0 => .col
  | 1 => .colSep
  | 2 => .notNextCol
  | 3 => .notSameCol
  | 4 => .row
  | 5 => .rowSep
  | 6 => .notNextRow
  | 7 => .notSameRow
  | k + 8 =>
    match k % 5 with
    | 0 => .cell (k / 5)
    | 1 => .hExpected (k / 5)
    | 2 => .vExpected (k / 5)
    | 3 => .gen (decodeWMGen (k / 5))
    | _ => .provider (decodeWMGen (k / 5))

@[simp]
lemma decodeWMMid_encodeWMMid (m : WMMid ℕ) : decodeWMMid (encodeWMMid m) = m := by
  cases m with
  | col | colSep | notNextCol | notSameCol | row | rowSep | notNextRow | notSameRow => rfl
  | cell t =>
    dsimp only [encodeWMMid, decodeWMMid]
    have hq : (5 * t) / 5 = t := by omega
    have hr : (5 * t) % 5 = 0 := by omega
    simp [hq, hr]
  | hExpected t =>
    dsimp only [encodeWMMid, decodeWMMid]
    have hq : (5 * t + 1) / 5 = t := by omega
    have hr : (5 * t + 1) % 5 = 1 := by omega
    simp [hq, hr]
  | vExpected t =>
    dsimp only [encodeWMMid, decodeWMMid]
    have hq : (5 * t + 2) / 5 = t := by omega
    have hr : (5 * t + 2) % 5 = 2 := by omega
    simp [hq, hr]
  | gen g =>
    dsimp only [encodeWMMid, decodeWMMid]
    have hq : (5 * encodeWMGen g + 3) / 5 = encodeWMGen g := by omega
    have hr : (5 * encodeWMGen g + 3) % 5 = 3 := by omega
    simp [hq, hr]
  | provider g =>
    dsimp only [encodeWMMid, decodeWMMid]
    have hq : (5 * encodeWMGen g + 4) / 5 = encodeWMGen g := by omega
    have hr : (5 * encodeWMGen g + 4) % 5 = 4 := by omega
    simp [hq, hr]

@[simp]
lemma encodeWMMid_decodeWMMid (n : ℕ) : encodeWMMid (decodeWMMid n) = n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | k + 8 =>
    dsimp only [decodeWMMid]
    have hmod : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hmod with hr | hr | hr | hr | hr <;> simp [hr, encodeWMMid] <;> omega

/-- Explicit bijection `WMMid ℕ ≃ ℕ` backing `instPrimcodableWMMidNat`. -/
def wmMidEquivNat : WMMid ℕ ≃ ℕ where
  toFun := encodeWMMid
  invFun := decodeWMMid
  left_inv := decodeWMMid_encodeWMMid
  right_inv := encodeWMMid_decodeWMMid

/-- Scoped `Primcodable` instance on `WMMid ℕ`. -/
scoped instance instPrimcodableWMMidNat : Primcodable (WMMid ℕ) :=
  Primcodable.ofEquiv ℕ wmMidEquivNat

@[simp]
lemma encode_wmMid_eq (m : WMMid ℕ) : Encodable.encode m = encodeWMMid m := by rfl

private lemma primrec_wmMid_lin {α : Type*} [Primcodable α] (f : α → WMMid ℕ)
    (k : ℕ) (hk : ∀ a : α, encodeWMMid (f a) = 5 * Encodable.encode a + k) : Primrec f := by
  rw [← Primrec.encode_iff]
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode)
    (Primrec.const k)).of_eq fun a ↦ by simp [hk a]

private lemma primrec_wmMid_cell : Primrec (WMMid.cell : ℕ → WMMid ℕ) :=
  primrec_wmMid_lin WMMid.cell 8 fun _ ↦ rfl

private lemma primrec_wmMid_hExpected : Primrec (WMMid.hExpected : ℕ → WMMid ℕ) :=
  primrec_wmMid_lin WMMid.hExpected 9 fun _ ↦ rfl

private lemma primrec_wmMid_vExpected : Primrec (WMMid.vExpected : ℕ → WMMid ℕ) :=
  primrec_wmMid_lin WMMid.vExpected 10 fun _ ↦ rfl

private lemma primrec_wmMid_gen : Primrec (WMMid.gen : WMGen ℕ → WMMid ℕ) :=
  primrec_wmMid_lin WMMid.gen 11 fun _ ↦ rfl

private lemma primrec_wmMid_provider : Primrec (WMMid.provider : WMGen ℕ → WMMid ℕ) :=
  primrec_wmMid_lin WMMid.provider 12 fun _ ↦ rfl

private lemma primrec_decodeWMMid : Primrec decodeWMMid := by
  rw [← Primrec.encode_iff]
  exact Primrec.id.of_eq fun n ↦ by simp

/-- Effective natural-number encoding of `WMRole ℕ`. -/
def encodeWMRole : WMRole ℕ → ℕ
  | .root => 0
  | .mid m => 2 * encodeWMMid m + 1
  | .max x => 2 * encodeWMMax x + 2

/-- Effective inverse decoder `ℕ → WMRole ℕ`. -/
def decodeWMRole (n : ℕ) : WMRole ℕ :=
  match n with
  | 0 => .root
  | k + 1 =>
    if k % 2 = 0 then .mid (decodeWMMid (k / 2))
    else .max (decodeWMMax (k / 2))

@[simp]
lemma decodeWMRole_encodeWMRole (r : WMRole ℕ) : decodeWMRole (encodeWMRole r) = r := by
  cases r with
  | root => rfl
  | mid m =>
    dsimp only [encodeWMRole, decodeWMRole]
    have hq : (2 * encodeWMMid m) / 2 = encodeWMMid m := by omega
    have hr : (2 * encodeWMMid m) % 2 = 0 := by omega
    simp [hq, hr]
  | max x =>
    dsimp only [encodeWMRole, decodeWMRole]
    have hq : (2 * encodeWMMax x + 1) / 2 = encodeWMMax x := by omega
    have hr : (2 * encodeWMMax x + 1) % 2 = 1 := by omega
    simp [hq, hr]

@[simp]
lemma encodeWMRole_decodeWMRole (n : ℕ) : encodeWMRole (decodeWMRole n) = n := by
  match n with
  | 0 => rfl
  | k + 1 =>
    dsimp only [decodeWMRole]
    by_cases hr : k % 2 = 0
    · simp [hr, encodeWMRole]; omega
    · simp [hr, encodeWMRole]; omega

/-- Explicit bijection `WMRole ℕ ≃ ℕ` backing `instPrimcodableWMRoleNat`. -/
def wmRoleEquivNat : WMRole ℕ ≃ ℕ where
  toFun := encodeWMRole
  invFun := decodeWMRole
  left_inv := decodeWMRole_encodeWMRole
  right_inv := encodeWMRole_decodeWMRole

/-- Scoped `Primcodable` instance on `WMRole ℕ`. -/
scoped instance instPrimcodableWMRoleNat : Primcodable (WMRole ℕ) :=
  Primcodable.ofEquiv ℕ wmRoleEquivNat

@[simp]
lemma encode_wmRole_eq (r : WMRole ℕ) : Encodable.encode r = encodeWMRole r := by rfl

private lemma primrec_wmRole_mid : Primrec (WMRole.mid : WMMid ℕ → WMRole ℕ) := by
  rw [← Primrec.encode_iff]
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode)
    (Primrec.const 1)).of_eq fun m ↦ by simp [encodeWMRole]

private lemma primrec_wmRole_max : Primrec (WMRole.max : WMMax ℕ → WMRole ℕ) := by
  rw [← Primrec.encode_iff]
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode)
    (Primrec.const 2)).of_eq fun x ↦ by simp [encodeWMRole]

private lemma primrec_decodeWMRole : Primrec decodeWMRole := by
  rw [← Primrec.encode_iff]
  exact Primrec.id.of_eq fun n ↦ by simp

end WMCoding

/-! ### 2. Primitive Recursive Order, Supports, and `finWangToAlphaNat` -/

section ComputableAlpha

private def genSupportRaw (q : ℕ) : List (WMMax ℕ) :=
  if q = 0 then [.sameCol, .nextCol, .key .colStep]
  else if q = 1 then [.sameRow, .nextRow, .key .rowStep]
  else
    let t := (q - 2) / 4
    let s := (q - 2) % 4
    if s = 0 then [.sameCol, .sameRow, .key (.hSource t)]
    else if s = 1 then [.nextCol, .sameRow, .key (.hCandidate t)]
    else if s = 2 then [.sameRow, .sameCol, .key (.vSource t)]
    else [.nextRow, .sameCol, .key (.vCandidate t)]

private lemma primrec_genSupportRaw : Primrec genSupportRaw := by
  have ht : Primrec (fun q : ℕ ↦ (q - 2) / 4) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp .id (Primrec.const 2)) (Primrec.const 4)
  have hs : Primrec (fun q : ℕ ↦ (q - 2) % 4) :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp .id (Primrec.const 2)) (Primrec.const 4)
  have hlist : ∀ (a b : WMMax ℕ) (f : ℕ → WMGen ℕ), Primrec f →
      Primrec (fun q : ℕ ↦ [a, b, WMMax.key (f ((q - 2) / 4))]) := fun a b f hf ↦
    Primrec.list_cons.comp (Primrec.const a)
      (Primrec.list_cons.comp (Primrec.const b)
        (Primrec.list_cons.comp (primrec_wmMax_key.comp (hf.comp ht)) (Primrec.const [])))
  refine (Primrec.ite (Primrec.eq.comp .id (Primrec.const 0))
    (Primrec.const ([.sameCol, .nextCol, .key .colStep] : List (WMMax ℕ)))
    (Primrec.ite (Primrec.eq.comp .id (Primrec.const 1))
      (Primrec.const ([.sameRow, .nextRow, .key .rowStep] : List (WMMax ℕ)))
      (Primrec.ite (Primrec.eq.comp hs (Primrec.const 0))
        (hlist .sameCol .sameRow WMGen.hSource primrec_wmGen_hSource)
        (Primrec.ite (Primrec.eq.comp hs (Primrec.const 1))
          (hlist .nextCol .sameRow WMGen.hCandidate primrec_wmGen_hCandidate)
          (Primrec.ite (Primrec.eq.comp hs (Primrec.const 2))
            (hlist .sameRow .sameCol WMGen.vSource primrec_wmGen_vSource)
            (hlist .nextRow .sameCol WMGen.vCandidate primrec_wmGen_vCandidate)))))).of_eq
    fun _ ↦ rfl

private def maxSupportRaw (n : ℕ) : List (WMMax ℕ) :=
  if n = 0 then [.sameCol, .nextCol, .tagCol]
  else if n = 1 then [.sameCol, .nextCol, .tagCol]
  else if n = 2 then [.nextCol]
  else if n = 3 then [.sameCol]
  else if n = 4 then [.sameRow, .nextRow, .tagRow]
  else if n = 5 then [.sameRow, .nextRow, .tagRow]
  else if n = 6 then [.nextRow]
  else if n = 7 then [.sameRow]
  else
    let q := (n - 8) / 5
    let r := (n - 8) % 5
    if r = 0 then [.sameCol, .nextCol, .sameRow, .nextRow]
    else if r = 1 then [.nextCol, .sameRow, .key (.hSource q), .key .colStep]
    else if r = 2 then [.nextRow, .sameCol, .key (.vSource q), .key .rowStep]
    else if r = 3 then genSupportRaw q
    else [.key (decodeWMGen q)]

private lemma primrec_maxSupportRaw : Primrec maxSupportRaw := by
  have hq : Primrec (fun n : ℕ ↦ (n - 8) / 5) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp .id (Primrec.const 8)) (Primrec.const 5)
  have hr : Primrec (fun n : ℕ ↦ (n - 8) % 5) :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp .id (Primrec.const 8)) (Primrec.const 5)
  have hhexp : Primrec (fun n : ℕ ↦
      [WMMax.nextCol, WMMax.sameRow, WMMax.key (.hSource ((n - 8) / 5)),
        WMMax.key .colStep]) :=
    Primrec.list_cons.comp (Primrec.const (WMMax.nextCol : WMMax ℕ))
      (Primrec.list_cons.comp (Primrec.const (WMMax.sameRow : WMMax ℕ))
        (Primrec.list_cons.comp (primrec_wmMax_key.comp (primrec_wmGen_hSource.comp hq))
          (Primrec.const ([WMMax.key .colStep] : List (WMMax ℕ)))))
  have hvexp : Primrec (fun n : ℕ ↦
      [WMMax.nextRow, WMMax.sameCol, WMMax.key (.vSource ((n - 8) / 5)),
        WMMax.key .rowStep]) :=
    Primrec.list_cons.comp (Primrec.const (WMMax.nextRow : WMMax ℕ))
      (Primrec.list_cons.comp (Primrec.const (WMMax.sameCol : WMMax ℕ))
        (Primrec.list_cons.comp (primrec_wmMax_key.comp (primrec_wmGen_vSource.comp hq))
          (Primrec.const ([WMMax.key .rowStep] : List (WMMax ℕ)))))
  have hprov : Primrec (fun n : ℕ ↦ [WMMax.key (decodeWMGen ((n - 8) / 5))]) :=
    Primrec.list_cons.comp (primrec_wmMax_key.comp (primrec_decodeWMGen.comp hq))
      (Primrec.const ([] : List (WMMax ℕ)))
  have hbranch := Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
    (Primrec.const ([.sameCol, .nextCol, .sameRow, .nextRow] : List (WMMax ℕ)))
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hhexp
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) hvexp
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3))
          (primrec_genSupportRaw.comp hq) hprov)))
  exact (Primrec.ite (Primrec.eq.comp .id (Primrec.const 0))
    (Primrec.const ([.sameCol, .nextCol, .tagCol] : List (WMMax ℕ)))
    (Primrec.ite (Primrec.eq.comp .id (Primrec.const 1))
      (Primrec.const ([.sameCol, .nextCol, .tagCol] : List (WMMax ℕ)))
      (Primrec.ite (Primrec.eq.comp .id (Primrec.const 2))
        (Primrec.const ([.nextCol] : List (WMMax ℕ)))
        (Primrec.ite (Primrec.eq.comp .id (Primrec.const 3))
          (Primrec.const ([.sameCol] : List (WMMax ℕ)))
          (Primrec.ite (Primrec.eq.comp .id (Primrec.const 4))
            (Primrec.const ([.sameRow, .nextRow, .tagRow] : List (WMMax ℕ)))
            (Primrec.ite (Primrec.eq.comp .id (Primrec.const 5))
              (Primrec.const ([.sameRow, .nextRow, .tagRow] : List (WMMax ℕ)))
              (Primrec.ite (Primrec.eq.comp .id (Primrec.const 6))
                (Primrec.const ([.nextRow] : List (WMMax ℕ)))
                (Primrec.ite (Primrec.eq.comp .id (Primrec.const 7))
                  (Primrec.const ([.sameRow] : List (WMMax ℕ))) hbranch)))))))).of_eq
    fun _ ↦ rfl

private def hasMaxBool (m : WMMid ℕ) (x : WMMax ℕ) : Bool :=
  (maxSupportRaw (encodeWMMid m)).elem x

private lemma primrec₂_hasMaxBool : Primrec₂ hasMaxBool :=
  Primrec₂.mk <|
    (primrec₂_list_elem'.comp (primrec_maxSupportRaw.comp (Primrec.encode.comp .fst)) .snd).of_eq
      fun ⟨m, x⟩ ↦ by simp [hasMaxBool]

private lemma mem_maxSupportRaw_iff (m : WMMid ℕ) (x : WMMax ℕ) :
    x ∈ maxSupportRaw (encodeWMMid m) ↔ m.HasMax x := by
  cases m with
  | col | colSep | notNextCol | notSameCol | row | rowSep | notNextRow | notSameRow =>
    simp [encodeWMMid, maxSupportRaw]
  | cell t =>
    dsimp only [encodeWMMid, maxSupportRaw]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp
  | hExpected t =>
    dsimp only [encodeWMMid, maxSupportRaw]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show (5 * t + 9 - 8) / 5 = t by omega]
    simp
  | vExpected t =>
    dsimp only [encodeWMMid, maxSupportRaw]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show (5 * t + 10 - 8) / 5 = t by omega]
    simp
  | provider g =>
    dsimp only [encodeWMMid, maxSupportRaw]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (5 * encodeWMGen g + 12 - 8) / 5 = encodeWMGen g by omega, decodeWMGen_encodeWMGen]
    simp
  | gen g =>
    dsimp only [encodeWMMid, maxSupportRaw]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (5 * encodeWMGen g + 11 - 8) / 5 = encodeWMGen g by omega]
    cases g with
    | colStep | rowStep => simp [encodeWMGen, genSupportRaw]
    | hSource t =>
      dsimp only [encodeWMGen, genSupportRaw]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show (4 * t + 2 - 2) / 4 = t by omega]
      simp
    | hCandidate t =>
      dsimp only [encodeWMGen, genSupportRaw]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), show (4 * t + 3 - 2) / 4 = t by omega]
      simp
    | vSource t =>
      dsimp only [encodeWMGen, genSupportRaw]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), show (4 * t + 4 - 2) / 4 = t by omega]
      simp
    | vCandidate t =>
      dsimp only [encodeWMGen, genSupportRaw]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (4 * t + 5 - 2) / 4 = t by omega]
      simp

private lemma hasMaxBool_eq_true_iff (m : WMMid ℕ) (x : WMMax ℕ) :
    hasMaxBool m x = true ↔ m.HasMax x := by
  simp [hasMaxBool, mem_maxSupportRaw_iff]

private def roleLeRaw (n₁ n₂ : ℕ) : Bool :=
  if n₁ = 0 then true
  else if n₂ = 0 then false
  else if n₁ % 2 = 1 then
    if n₂ % 2 = 1 then decide (n₁ = n₂)
    else hasMaxBool (decodeWMMid ((n₁ - 1) / 2)) (decodeWMMax ((n₂ - 2) / 2))
  else if n₂ % 2 = 0 then decide (n₁ = n₂)
  else false

private def roleLeBool (r₁ r₂ : WMRole ℕ) : Bool :=
  roleLeRaw (encodeWMRole r₁) (encodeWMRole r₂)

private lemma primrec₂_roleLeBool : Primrec₂ roleLeBool := by
  have hn₁ : Primrec (fun p : WMRole ℕ × WMRole ℕ ↦ Encodable.encode p.1) :=
    Primrec.encode.comp .fst
  have hn₂ : Primrec (fun p : WMRole ℕ × WMRole ℕ ↦ Encodable.encode p.2) :=
    Primrec.encode.comp .snd
  have hm₁ : Primrec (fun p : WMRole ℕ × WMRole ℕ ↦ decodeWMMid ((Encodable.encode p.1 - 1) / 2)) :=
    primrec_decodeWMMid.comp
      (Primrec.nat_div.comp (Primrec.nat_sub.comp hn₁ (Primrec.const 1)) (Primrec.const 2))
  have hx₂ : Primrec (fun p : WMRole ℕ × WMRole ℕ ↦ decodeWMMax ((Encodable.encode p.2 - 2) / 2)) :=
    primrec_decodeWMMax.comp
      (Primrec.nat_div.comp (Primrec.nat_sub.comp hn₂ (Primrec.const 2)) (Primrec.const 2))
  have hraw : Primrec (fun p : WMRole ℕ × WMRole ℕ ↦
      roleLeRaw (Encodable.encode p.1) (Encodable.encode p.2)) :=
    (Primrec.ite (Primrec.eq.comp hn₁ (Primrec.const 0)) (Primrec.const true)
      (Primrec.ite (Primrec.eq.comp hn₂ (Primrec.const 0)) (Primrec.const false)
        (Primrec.ite
          (Primrec.eq.comp (Primrec.nat_mod.comp hn₁ (Primrec.const 2)) (Primrec.const 1))
          (Primrec.ite
            (Primrec.eq.comp (Primrec.nat_mod.comp hn₂ (Primrec.const 2)) (Primrec.const 1))
            (Primrec.beq.comp hn₁ hn₂)
            (primrec₂_hasMaxBool.comp hm₁ hx₂))
          (Primrec.ite
            (Primrec.eq.comp (Primrec.nat_mod.comp hn₂ (Primrec.const 2)) (Primrec.const 0))
            (Primrec.beq.comp hn₁ hn₂)
            (Primrec.const false))))).of_eq fun _ ↦ rfl
  exact Primrec₂.mk <| hraw.of_eq fun ⟨r₁, r₂⟩ ↦ by simp [roleLeBool]

private lemma roleLeBool_eq_true_iff (r₁ r₂ : WMRole ℕ) : roleLeBool r₁ r₂ = true ↔ r₁ ≤ r₂ := by
  cases r₁ with
  | root => simp [roleLeBool, roleLeRaw, encodeWMRole]
  | mid m₁ =>
    cases r₂ with
    | root =>
      rw [roleLeBool, roleLeRaw, ite_eq_right (by simp [encodeWMRole]),
        ite_eq_left (show encodeWMRole .root = 0 from rfl)]
      simp
    | mid m₂ =>
      rw [roleLeBool, roleLeRaw, ite_eq_right (by simp [encodeWMRole]),
        ite_eq_right (by simp [encodeWMRole]), ite_eq_left (by simp [encodeWMRole]),
        ite_eq_left (by simp [encodeWMRole]), decide_eq_true_eq, WMRole.mid_le_mid_iff]
      refine ⟨fun h ↦ wmMidEquivNat.injective ?_, fun h ↦ by subst h; rfl⟩
      change encodeWMMid m₁ = encodeWMMid m₂
      simp only [encodeWMRole] at h
      omega
    | max x₂ =>
      rw [roleLeBool, roleLeRaw, ite_eq_right (by simp [encodeWMRole]),
        ite_eq_right (by simp [encodeWMRole]), ite_eq_left (by simp [encodeWMRole]),
        ite_eq_right (by simp [encodeWMRole])]
      simp only [encodeWMRole]
      rw [show (2 * encodeWMMid m₁ + 1 - 1) / 2 = encodeWMMid m₁ by omega,
        show (2 * encodeWMMax x₂ + 2 - 2) / 2 = encodeWMMax x₂ by omega,
        decodeWMMid_encodeWMMid, decodeWMMax_encodeWMMax, hasMaxBool_eq_true_iff,
        WMRole.mid_le_max_iff]
  | max x₁ =>
    cases r₂ with
    | root =>
      rw [roleLeBool, roleLeRaw, ite_eq_right (by simp [encodeWMRole]),
        ite_eq_left (show encodeWMRole .root = 0 from rfl)]
      simp
    | mid m₂ =>
      rw [roleLeBool, roleLeRaw, ite_eq_right (by simp [encodeWMRole]),
        ite_eq_right (by simp [encodeWMRole]), ite_eq_right (by simp [encodeWMRole]),
        ite_eq_right (by simp [encodeWMRole])]
      simp
    | max x₂ =>
      rw [roleLeBool, roleLeRaw, ite_eq_right (by simp [encodeWMRole]),
        ite_eq_right (by simp [encodeWMRole]), ite_eq_right (by simp [encodeWMRole]),
        ite_eq_left (by simp [encodeWMRole]), decide_eq_true_eq, WMRole.max_le_max_iff]
      refine ⟨fun h ↦ wmMaxEquivNat.injective ?_, fun h ↦ by subst h; rfl⟩
      change encodeWMMax x₁ = encodeWMMax x₂
      simp only [encodeWMRole] at h
      omega

private lemma primrec_wmGenListOf_nat : Primrec (wmGenListOf : List ℕ → List (WMGen ℕ)) := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (t : ℕ) ↦
      [WMGen.hSource t, .hCandidate t, .vSource t, .vCandidate t]) :=
    Primrec₂.mk <| Primrec.list_cons.comp (primrec_wmGen_hSource.comp .snd)
      (Primrec.list_cons.comp (primrec_wmGen_hCandidate.comp .snd)
        (Primrec.list_cons.comp (primrec_wmGen_vSource.comp .snd)
          (Primrec.list_cons.comp (primrec_wmGen_vCandidate.comp .snd) (Primrec.const []))))
  exact (Primrec.list_append.comp (Primrec.const [.colStep, .rowStep])
    (Primrec.list_flatMap .id hstep)).of_eq fun ts ↦ (wmGenListOf_def ts).symm

private lemma primrec_wmMaxListOf_nat : Primrec (wmMaxListOf : List ℕ → List (WMMax ℕ)) :=
  (Primrec.list_append.comp
    (Primrec.const [.sameCol, .nextCol, .tagCol, .sameRow, .nextRow, .tagRow])
    (Primrec.list_map primrec_wmGenListOf_nat (primrec_wmMax_key.comp .snd).to₂)).of_eq
    fun ts ↦ (wmMaxListOf_def ts).symm

private lemma primrec_wmMidListOf_nat : Primrec (wmMidListOf : List ℕ → List (WMMid ℕ)) := by
  have hcs : Primrec₂ (fun (_ : List ℕ) (t : ℕ) ↦
      [WMMid.cell t, .hExpected t, .vExpected t]) :=
    Primrec₂.mk <| Primrec.list_cons.comp (primrec_wmMid_cell.comp .snd)
      (Primrec.list_cons.comp (primrec_wmMid_hExpected.comp .snd)
        (Primrec.list_cons.comp (primrec_wmMid_vExpected.comp .snd) (Primrec.const [])))
  have hgs : Primrec₂ (fun (_ : List ℕ) (g : WMGen ℕ) ↦ [WMMid.gen g, .provider g]) :=
    Primrec₂.mk <| Primrec.list_cons.comp (primrec_wmMid_gen.comp .snd)
      (Primrec.list_cons.comp (primrec_wmMid_provider.comp .snd) (Primrec.const []))
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.const [.col, .colSep, .notNextCol, .notSameCol, .row, .rowSep,
        .notNextRow, .notSameRow])
      (Primrec.list_flatMap .id hcs))
    (Primrec.list_flatMap primrec_wmGenListOf_nat hgs)).of_eq fun ts ↦ (wmMidListOf_def ts).symm

private lemma primrec_wmRoleListOf_nat : Primrec (wmRoleListOf : List ℕ → List (WMRole ℕ)) :=
  (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [.root])
      (Primrec.list_map primrec_wmMidListOf_nat (primrec_wmRole_mid.comp .snd).to₂))
    (Primrec.list_map primrec_wmMaxListOf_nat (primrec_wmRole_max.comp .snd).to₂)).of_eq
    fun ts ↦ (wmRoleListOf_def ts).symm

/-- Canonical list of tile indices `0, ..., D.sizePred` for `D : FinWangSystem`. -/
def finWangTs (D : FinWangSystem) : List ℕ :=
  List.range (D.sizePred + 1)

/-- Explicit list of demanded `WMMid ℕ` pairs for `D : FinWangSystem`. -/
def finWangDemands (D : FinWangSystem) : List (WMMid ℕ × WMMid ℕ) :=
  wmDemandsListOfBool (finWangTs D)
    (fun t u ↦ D.horizPairs.elem (t, u)) (fun t u ↦ D.vertPairs.elem (t, u))

private lemma primrec_finWang_sizePred : Primrec (fun D : FinWangSystem ↦ D.sizePred) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := FinWangSystem.equivProd))).of_eq fun _ ↦ by simp

private lemma primrec_finWang_horizPairs :
    Primrec (fun D : FinWangSystem ↦ D.horizPairs) :=
  (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := FinWangSystem.equivProd)))).of_eq fun _ ↦ by simp

private lemma primrec_finWang_vertPairs :
    Primrec (fun D : FinWangSystem ↦ D.vertPairs) :=
  (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := FinWangSystem.equivProd)))).of_eq fun _ ↦ by simp

private lemma primrec_finWangTs : Primrec finWangTs :=
  Primrec.list_range.comp (Primrec.succ.comp primrec_finWang_sizePred)

private lemma primrec_finWangDemands : Primrec finWangDemands := by
  let hhead : List (WMMid ℕ × WMMid ℕ) :=
    [(.col, .notNextCol), (.colSep, .notSameCol), (.row, .notNextRow), (.rowSep, .notSameRow),
      (.col, .row), (.colSep, .provider .colStep), (.rowSep, .provider .rowStep)]
  have h1 : Primrec (fun D : FinWangSystem ↦ (finWangTs D).flatMap fun t ↦
      [(WMMid.cell t, WMMid.provider (.hSource t)), (.cell t, .provider (.hCandidate t)),
       (.cell t, .provider (.vSource t)), (.cell t, .provider (.vCandidate t)),
       (.gen (.hSource t), .gen .colStep), (.gen (.vSource t), .gen .rowStep)]) := by
    have hp1 : Primrec (fun t : ℕ ↦ (WMMid.cell t, WMMid.provider (.hSource t))) :=
      Primrec.pair primrec_wmMid_cell (primrec_wmMid_provider.comp primrec_wmGen_hSource)
    have hp2 : Primrec (fun t : ℕ ↦ (WMMid.cell t, WMMid.provider (.hCandidate t))) :=
      Primrec.pair primrec_wmMid_cell (primrec_wmMid_provider.comp primrec_wmGen_hCandidate)
    have hp3 : Primrec (fun t : ℕ ↦ (WMMid.cell t, WMMid.provider (.vSource t))) :=
      Primrec.pair primrec_wmMid_cell (primrec_wmMid_provider.comp primrec_wmGen_vSource)
    have hp4 : Primrec (fun t : ℕ ↦ (WMMid.cell t, WMMid.provider (.vCandidate t))) :=
      Primrec.pair primrec_wmMid_cell (primrec_wmMid_provider.comp primrec_wmGen_vCandidate)
    have hp5 : Primrec (fun t : ℕ ↦ (WMMid.gen (.hSource t), WMMid.gen .colStep)) :=
      Primrec.pair (primrec_wmMid_gen.comp primrec_wmGen_hSource)
        (Primrec.const (WMMid.gen .colStep : WMMid ℕ))
    have hp6 : Primrec (fun t : ℕ ↦ (WMMid.gen (.vSource t), WMMid.gen .rowStep)) :=
      Primrec.pair (primrec_wmMid_gen.comp primrec_wmGen_vSource)
        (Primrec.const (WMMid.gen .rowStep : WMMid ℕ))
    have hbody : Primrec (fun t : ℕ ↦
        [(WMMid.cell t, WMMid.provider (.hSource t)), (.cell t, .provider (.hCandidate t)),
         (.cell t, .provider (.vSource t)), (.cell t, .provider (.vCandidate t)),
         (.gen (.hSource t), .gen .colStep), (.gen (.vSource t), .gen .rowStep)]) :=
      Primrec.list_cons.comp hp1 (Primrec.list_cons.comp hp2 (Primrec.list_cons.comp hp3
        (Primrec.list_cons.comp hp4 (Primrec.list_cons.comp hp5
          (Primrec.list_cons.comp hp6 (Primrec.const []))))))
    exact Primrec.list_flatMap primrec_finWangTs (hbody.comp .snd).to₂
  have hrelH : PrimrecRel (fun (u : ℕ) (p : FinWangSystem × ℕ) ↦
      !p.1.horizPairs.elem (p.2, u) = true) :=
    show PrimrecPred (fun q : ℕ × (FinWangSystem × ℕ) ↦
        !q.2.1.horizPairs.elem (q.2.2, q.1) = true) from
      Primrec.eq.comp (Primrec.not.comp (primrec₂_list_elem'.comp
        (primrec_finWang_horizPairs.comp (Primrec.fst.comp .snd))
        (Primrec.pair (Primrec.snd.comp .snd) .fst))) (Primrec.const true)
  have hrelV : PrimrecRel (fun (u : ℕ) (p : FinWangSystem × ℕ) ↦
      !p.1.vertPairs.elem (p.2, u) = true) :=
    show PrimrecPred (fun q : ℕ × (FinWangSystem × ℕ) ↦
        !q.2.1.vertPairs.elem (q.2.2, q.1) = true) from
      Primrec.eq.comp (Primrec.not.comp (primrec₂_list_elem'.comp
        (primrec_finWang_vertPairs.comp (Primrec.fst.comp .snd))
        (Primrec.pair (Primrec.snd.comp .snd) .fst))) (Primrec.const true)
  let mkPairs : (ℕ → WMMid ℕ) → (ℕ → WMMid ℕ) →
      (FinWangSystem → ℕ → List ℕ) → FinWangSystem → List (WMMid ℕ × WMMid ℕ) :=
    fun fL fR flt D ↦ (finWangTs D).flatMap fun t ↦ (flt D t).map fun u ↦ (fL t, fR u)
  have hmk : ∀ (fL fR : ℕ → WMMid ℕ) (flt : FinWangSystem → ℕ → List ℕ),
      Primrec fL → Primrec fR → Primrec₂ flt → Primrec (mkPairs fL fR flt) :=
    fun fL fR flt hfL hfR hflt ↦ Primrec.list_flatMap primrec_finWangTs <|
      Primrec₂.mk <| Primrec.list_map hflt
        (Primrec₂.mk <| Primrec.pair (hfL.comp (Primrec.snd.comp .fst)) (hfR.comp .snd))
  have hfltH : Primrec₂ (fun (D : FinWangSystem) (t : ℕ) ↦
      (finWangTs D).filter (fun u ↦ !D.horizPairs.elem (t, u))) :=
    Primrec₂.mk <| (hrelH.listFilter.comp (primrec_finWangTs.comp .fst) .id).of_eq fun ⟨D, t⟩ ↦ by
      simp
  have hfltV : Primrec₂ (fun (D : FinWangSystem) (t : ℕ) ↦
      (finWangTs D).filter (fun u ↦ !D.vertPairs.elem (t, u))) :=
    Primrec₂.mk <| (hrelV.listFilter.comp (primrec_finWangTs.comp .fst) .id).of_eq fun ⟨D, t⟩ ↦ by
      simp
  have h2 := hmk WMMid.hExpected (fun u ↦ WMMid.gen (.hCandidate u)) _
    primrec_wmMid_hExpected (primrec_wmMid_gen.comp primrec_wmGen_hCandidate) hfltH
  have h3 := hmk WMMid.vExpected (fun u ↦ WMMid.gen (.vCandidate u)) _
    primrec_wmMid_vExpected (primrec_wmMid_gen.comp primrec_wmGen_vCandidate) hfltV
  exact (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const hhead) h1) h2) h3).of_eq fun D ↦
    (wmDemandsListOfBool_def (finWangTs D) _ _).symm

private def varNat (r : WMRole ℕ) : IntFormula ℕ := .var (Encodable.encode r)

private lemma primrec_varNat : Primrec varNat :=
  primrec_intFormula_var.comp Primrec.encode

private def formulaNNat (ts : List ℕ) : IntFormula ℕ :=
  bigAnd ((wmRoleListOf ts).map varNat)

private def formulaANat (ts : List ℕ) (lam : WMRole ℕ) : IntFormula ℕ :=
  bigAnd (((wmRoleListOf ts).filter (fun d ↦ !roleLeBool lam d)).map varNat)

private def formulaAPairNat (ts : List ℕ) (lam gam : WMRole ℕ) : IntFormula ℕ :=
  bigAnd (((wmRoleListOf ts).filter (fun d ↦ !roleLeBool lam d && !roleLeBool gam d)).map varNat)

private def clauseNNat (ts : List ℕ) : IntFormula ℕ :=
  (formulaNNat ts).neg

private def clauseONat (ts : List ℕ) : IntFormula ℕ :=
  bigAnd
    (((wmMidListOf ts).map (fun m ↦ (varNat (.mid m)).imp (varNat .root))) ++
     (wmMidListOf ts).flatMap (fun m ↦
       ((wmMaxListOf ts).filter (fun x ↦ hasMaxBool m x)).map
         (fun x ↦ (varNat (.max x)).imp (varNat (.mid m)))))

private def clauseBNat (ts : List ℕ) : IntFormula ℕ :=
  bigAnd (((wmRoleListOf ts).filter (fun r ↦ !(r == .root))).map
    (fun lam ↦ ((formulaANat ts lam).imp (varNat lam)).imp (varNat lam)))

private def clauseSNat (ts : List ℕ) (demands : List (WMMid ℕ × WMMid ℕ)) : IntFormula ℕ :=
  bigAnd (demands.map (fun p ↦
    (formulaAPairNat ts (.mid p.1) (.mid p.2)).imp
      ((varNat (.mid p.1)).or (varNat (.mid p.2)))))

private def alphaNatDirect (ts : List ℕ) (demands : List (WMMid ℕ × WMMid ℕ)) : IntFormula ℕ :=
  (((clauseNNat ts).and (clauseONat ts)).and
    ((clauseBNat ts).and (clauseSNat ts demands))).imp (varNat .root)

private lemma primrec_formulaNNat : Primrec formulaNNat :=
  primrec_bigAnd_nat.comp (Primrec.list_map primrec_wmRoleListOf_nat (primrec_varNat.comp .snd).to₂)

private lemma primrec₂_formulaANat : Primrec₂ formulaANat := by
  have hrel : PrimrecRel (fun (d : WMRole ℕ) (p : List ℕ × WMRole ℕ) ↦
      !roleLeBool p.2 d = true) :=
    show PrimrecPred (fun q : WMRole ℕ × (List ℕ × WMRole ℕ) ↦ !roleLeBool q.2.2 q.1 = true) from
      Primrec.eq.comp (Primrec.not.comp (primrec₂_roleLeBool.comp (Primrec.snd.comp .snd) .fst))
        (Primrec.const true)
  have hflt : Primrec (fun p : List ℕ × WMRole ℕ ↦
      (wmRoleListOf p.1).filter (fun d ↦ !roleLeBool p.2 d)) :=
    (hrel.listFilter.comp (primrec_wmRoleListOf_nat.comp .fst) .id).of_eq fun ⟨_, _⟩ ↦ by
      simp
  exact Primrec₂.mk <| primrec_bigAnd_nat.comp (Primrec.list_map hflt
    (primrec_varNat.comp .snd).to₂)

private lemma primrec_formulaAPairNat :
    Primrec (fun x : List ℕ × WMRole ℕ × WMRole ℕ ↦ formulaAPairNat x.1 x.2.1 x.2.2) := by
  have hrel : PrimrecRel (fun (d : WMRole ℕ) (p : List ℕ × WMRole ℕ × WMRole ℕ) ↦
      (!roleLeBool p.2.1 d && !roleLeBool p.2.2 d) = true) :=
    show PrimrecPred (fun q : WMRole ℕ × (List ℕ × WMRole ℕ × WMRole ℕ) ↦
        (!roleLeBool q.2.2.1 q.1 && !roleLeBool q.2.2.2 q.1) = true) from
      Primrec.eq.comp
        (Primrec.and.comp
          (Primrec.not.comp (primrec₂_roleLeBool.comp
            (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst))
          (Primrec.not.comp (primrec₂_roleLeBool.comp
            (Primrec.snd.comp (Primrec.snd.comp .snd)) .fst)))
        (Primrec.const true)
  have hflt : Primrec (fun x : List ℕ × WMRole ℕ × WMRole ℕ ↦
      (wmRoleListOf x.1).filter (fun d ↦ !roleLeBool x.2.1 d && !roleLeBool x.2.2 d)) :=
    (hrel.listFilter.comp (primrec_wmRoleListOf_nat.comp .fst) .id).of_eq fun ⟨_, _, _⟩ ↦ by
      simp
  exact (primrec_bigAnd_nat.comp (Primrec.list_map hflt (primrec_varNat.comp .snd).to₂)).of_eq
    fun ⟨_, _, _⟩ ↦ rfl

private lemma primrec_clauseNNat : Primrec clauseNNat :=
  primrec_intFormula_neg.comp primrec_formulaNNat

private lemma primrec_clauseONat : Primrec clauseONat := by
  have h1 : Primrec (fun ts : List ℕ ↦
      (wmMidListOf ts).map (fun m ↦ (varNat (.mid m)).imp (varNat .root))) :=
    Primrec.list_map primrec_wmMidListOf_nat
      (primrec₂_intFormula_imp.comp (primrec_varNat.comp (primrec_wmRole_mid.comp .snd))
        (Primrec.const (varNat .root))).to₂
  have hrel : PrimrecRel (fun (x : WMMax ℕ) (p : List ℕ × WMMid ℕ) ↦
      hasMaxBool p.2 x = true) :=
    show PrimrecPred (fun q : WMMax ℕ × (List ℕ × WMMid ℕ) ↦ hasMaxBool q.2.2 q.1 = true) from
      Primrec.eq.comp (primrec₂_hasMaxBool.comp (Primrec.snd.comp .snd) .fst) (Primrec.const true)
  have hflt : Primrec (fun p : List ℕ × WMMid ℕ ↦
      (wmMaxListOf p.1).filter (fun x ↦ hasMaxBool p.2 x)) :=
    (hrel.listFilter.comp (primrec_wmMaxListOf_nat.comp .fst) .id).of_eq fun ⟨_, _⟩ ↦ by
      simp
  have h2 : Primrec (fun ts : List ℕ ↦
      (wmMidListOf ts).flatMap (fun m ↦
        ((wmMaxListOf ts).filter (fun x ↦ hasMaxBool m x)).map
          (fun x ↦ (varNat (.max x)).imp (varNat (.mid m))))) :=
    Primrec.list_flatMap primrec_wmMidListOf_nat <| Primrec₂.mk <|
      Primrec.list_map hflt <| Primrec₂.mk <|
        primrec₂_intFormula_imp.comp
          (primrec_varNat.comp (primrec_wmRole_max.comp .snd))
          (primrec_varNat.comp (primrec_wmRole_mid.comp (Primrec.snd.comp .fst)))
  exact primrec_bigAnd_nat.comp (Primrec.list_append.comp h1 h2)

private lemma primrec_clauseBNat : Primrec clauseBNat := by
  have hrel : PrimrecRel (fun (r : WMRole ℕ) (_ : List ℕ) ↦ !(r == .root) = true) :=
    ((Primrec.eq.comp (Primrec.fst (α := WMRole ℕ) (β := List ℕ))
      (Primrec.const (WMRole.root : WMRole ℕ))).not).of_eq fun ⟨r, _⟩ ↦ by simp
  have hflt : Primrec (fun ts : List ℕ ↦ (wmRoleListOf ts).filter (fun r ↦ !(r == .root))) :=
    (hrel.listFilter.comp primrec_wmRoleListOf_nat .id).of_eq fun ts ↦ by congr 2
  have hbody : Primrec₂ (fun (ts : List ℕ) (lam : WMRole ℕ) ↦
      ((formulaANat ts lam).imp (varNat lam)).imp (varNat lam)) :=
    Primrec₂.mk <| primrec₂_intFormula_imp.comp
      (primrec₂_intFormula_imp.comp primrec₂_formulaANat (primrec_varNat.comp .snd))
      (primrec_varNat.comp .snd)
  exact primrec_bigAnd_nat.comp (Primrec.list_map hflt hbody)

private lemma primrec₂_clauseSNat : Primrec₂ clauseSNat := by
  have hbody : Primrec₂ (fun (x : List ℕ × List (WMMid ℕ × WMMid ℕ))
      (p : WMMid ℕ × WMMid ℕ) ↦
      (formulaAPairNat x.1 (.mid p.1) (.mid p.2)).imp
        ((varNat (.mid p.1)).or (varNat (.mid p.2)))) :=
    Primrec₂.mk <| primrec₂_intFormula_imp.comp
      (primrec_formulaAPairNat.comp
        (Primrec.pair (Primrec.fst.comp .fst)
          (Primrec.pair (primrec_wmRole_mid.comp (Primrec.fst.comp .snd))
            (primrec_wmRole_mid.comp (Primrec.snd.comp .snd)))))
      (primrec₂_intFormula_or.comp
        (primrec_varNat.comp (primrec_wmRole_mid.comp (Primrec.fst.comp .snd)))
        (primrec_varNat.comp (primrec_wmRole_mid.comp (Primrec.snd.comp .snd))))
  exact Primrec₂.mk <| primrec_bigAnd_nat.comp (Primrec.list_map .snd hbody)

private lemma primrec₂_alphaNatDirect : Primrec₂ alphaNatDirect :=
  Primrec₂.mk <| primrec₂_intFormula_imp.comp
    (primrec₂_intFormula_and.comp
      (primrec₂_intFormula_and.comp (primrec_clauseNNat.comp .fst) (primrec_clauseONat.comp .fst))
      (primrec₂_intFormula_and.comp (primrec_clauseBNat.comp .fst) primrec₂_clauseSNat))
    (Primrec.const (varNat .root))

private lemma alphaNatDirect_eq_alphaNat (ts : List ℕ) (demands : List (WMMid ℕ × WMMid ℕ)) :
    alphaNatDirect ts demands = alphaNat ts demands Encodable.encode := by
  have hfltA : ∀ lam : WMRole ℕ,
      (wmRoleListOf ts).filter (fun d ↦ !roleLeBool lam d) =
        (wmRoleListOf ts).filter (fun d ↦ decide (¬ lam ≤ d)) := fun lam ↦ by
    congr 1; funext d; rw [Bool.eq_iff_iff]
    simp [Bool.eq_false_iff, roleLeBool_eq_true_iff]
  have hfltAP : ∀ lam gam : WMRole ℕ,
      (wmRoleListOf ts).filter (fun d ↦ !roleLeBool lam d && !roleLeBool gam d) =
        (wmRoleListOf ts).filter (fun d ↦ decide (¬ lam ≤ d ∧ ¬ gam ≤ d)) := fun lam gam ↦ by
    congr 1; funext d; rw [Bool.eq_iff_iff]
    simp [Bool.eq_false_iff, roleLeBool_eq_true_iff]
  have hfltO : ∀ m : WMMid ℕ,
      (wmMaxListOf ts).filter (fun x ↦ hasMaxBool m x) =
        (wmMaxListOf ts).filter (fun x ↦ decide (m.HasMax x)) := fun m ↦ by
    congr 1; funext x; rw [Bool.eq_iff_iff]; simp [hasMaxBool_eq_true_iff]
  have hfltB :
      (wmRoleListOf ts).filter (fun r ↦ !(r == .root)) =
        (wmRoleListOf ts).filter (fun r ↦ decide (r ≠ .root)) := by
    congr 1
  have hvar : varNat = fun r ↦ IntFormula.var (Encodable.encode r) := rfl
  have hA : ∀ lam : WMRole ℕ,
      formulaANat ts lam = (formulaA ts lam).map Encodable.encode := fun lam ↦ by
    simp [formulaANat, formulaA_def, hfltA, map_bigAnd, List.map_map, Function.comp_def, hvar]
  have hAP : ∀ lam gam : WMRole ℕ,
      formulaAPairNat ts lam gam = (formulaAPair ts lam gam).map Encodable.encode :=
    fun lam gam ↦ by
      simp [formulaAPairNat, formulaAPair_def, hfltAP, map_bigAnd, List.map_map,
        Function.comp_def, hvar]
  have hN : clauseNNat ts = (clauseN ts).map Encodable.encode := by
    simp [clauseNNat, clauseN_def, formulaNNat, formulaN_def, map_bigAnd, List.map_map,
      Function.comp_def, hvar]
  have hO : clauseONat ts = (clauseO ts).map Encodable.encode := by
    simp [clauseONat, clauseO_def, hfltO, map_bigAnd, List.map_append, List.map_flatMap,
      List.map_map, Function.comp_def, hvar]
  have hB : clauseBNat ts = (clauseB ts).map Encodable.encode := by
    simp [clauseBNat, clauseB_def, hfltB, hA, map_bigAnd, List.map_map, Function.comp_def, hvar]
  have hS : clauseSNat ts demands = (clauseS ts demands).map Encodable.encode := by
    simp [clauseSNat, clauseS_def, hAP, map_bigAnd, List.map_map, Function.comp_def, hvar]
  simp only [alphaNatDirect, alphaNat_def, alphaRole_def, gammaFormula_def,
    IntFormula.map_imp, IntFormula.map_and, IntFormula.map_var, hN, hO, hB, hS, hvar]

/-- Computable recognizing formula `α_D : IntFormula ℕ` associated to `D : FinWangSystem`. -/
def finWangToAlphaNat (D : FinWangSystem) : IntFormula ℕ :=
  alphaNat (finWangTs D) (finWangDemands D) Encodable.encode

lemma finWangToAlphaNat_def (D : FinWangSystem) :
    finWangToAlphaNat D = alphaNat (finWangTs D) (finWangDemands D) Encodable.encode := by rfl

/-- `finWangToAlphaNat` is primitive recursive. -/
theorem primrec_finWangToAlphaNat : Primrec finWangToAlphaNat :=
  (primrec₂_alphaNatDirect.comp primrec_finWangTs primrec_finWangDemands).of_eq fun D ↦ by
    rw [finWangToAlphaNat_def, alphaNatDirect_eq_alphaNat]

/-- `finWangToAlphaNat` is computable. -/
theorem computable_finWangToAlphaNat : Computable finWangToAlphaNat :=
  primrec_finWangToAlphaNat.to_comp

private def wmGenMap {α : Type u} {β : Type v} (f : α → β) : WMGen α → WMGen β
  | .colStep => .colStep
  | .rowStep => .rowStep
  | .hSource t => .hSource (f t)
  | .hCandidate t => .hCandidate (f t)
  | .vSource t => .vSource (f t)
  | .vCandidate t => .vCandidate (f t)

private def wmMaxMap {α : Type u} {β : Type v} (f : α → β) : WMMax α → WMMax β
  | .sameCol => .sameCol
  | .nextCol => .nextCol
  | .tagCol => .tagCol
  | .sameRow => .sameRow
  | .nextRow => .nextRow
  | .tagRow => .tagRow
  | .key g => .key (wmGenMap f g)

private def wmMidMap {α : Type u} {β : Type v} (f : α → β) : WMMid α → WMMid β
  | .col => .col
  | .colSep => .colSep
  | .notNextCol => .notNextCol
  | .notSameCol => .notSameCol
  | .row => .row
  | .rowSep => .rowSep
  | .notNextRow => .notNextRow
  | .notSameRow => .notSameRow
  | .cell t => .cell (f t)
  | .hExpected t => .hExpected (f t)
  | .vExpected t => .vExpected (f t)
  | .gen g => .gen (wmGenMap f g)
  | .provider g => .provider (wmGenMap f g)

private def wmRoleMap {α : Type u} {β : Type v} (f : α → β) : WMRole α → WMRole β
  | .root => .root
  | .mid m => .mid (wmMidMap f m)
  | .max x => .max (wmMaxMap f x)

private lemma wmGenMap_injective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (wmGenMap f) := by
  rintro a b hab
  cases a <;> cases b <;> simp only [wmGenMap, reduceCtorEq] at hab <;> try rfl
  · exact congrArg WMGen.hSource (hf (WMGen.hSource.inj hab))
  · exact congrArg WMGen.hCandidate (hf (WMGen.hCandidate.inj hab))
  · exact congrArg WMGen.vSource (hf (WMGen.vSource.inj hab))
  · exact congrArg WMGen.vCandidate (hf (WMGen.vCandidate.inj hab))

private lemma wmMaxMap_injective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (wmMaxMap f) := by
  rintro a b hab
  cases a <;> cases b <;> simp only [wmMaxMap, reduceCtorEq] at hab <;> try rfl
  exact congrArg WMMax.key (wmGenMap_injective hf (WMMax.key.inj hab))

private lemma wmMidMap_injective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (wmMidMap f) := by
  rintro a b hab
  cases a <;> cases b <;> simp only [wmMidMap, reduceCtorEq] at hab <;> try rfl
  · exact congrArg WMMid.cell (hf (WMMid.cell.inj hab))
  · exact congrArg WMMid.hExpected (hf (WMMid.hExpected.inj hab))
  · exact congrArg WMMid.vExpected (hf (WMMid.vExpected.inj hab))
  · exact congrArg WMMid.gen (wmGenMap_injective hf (WMMid.gen.inj hab))
  · exact congrArg WMMid.provider (wmGenMap_injective hf (WMMid.provider.inj hab))

private lemma wmRoleMap_injective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (wmRoleMap f) := by
  rintro a b hab
  cases a <;> cases b <;> simp only [wmRoleMap, reduceCtorEq] at hab
  · rfl
  · exact congrArg WMRole.mid (wmMidMap_injective hf (WMRole.mid.inj hab))
  · exact congrArg WMRole.max (wmMaxMap_injective hf (WMRole.max.inj hab))

private lemma hasMax_wmMidMap_iff {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) (m : WMMid α) (x : WMMax α) :
    (wmMidMap f m).HasMax (wmMaxMap f x) ↔ m.HasMax x := by
  have hc {b : WMMax α} {b' : WMMax β} (hb : wmMaxMap f b = b') :
      wmMaxMap f x = b' ↔ x = b := hb ▸ (wmMaxMap_injective hf).eq_iff
  have h1 : wmMaxMap f x = .sameCol ↔ x = .sameCol :=
    hc (show wmMaxMap f .sameCol = .sameCol from rfl)
  have h2 : wmMaxMap f x = .nextCol ↔ x = .nextCol :=
    hc (show wmMaxMap f .nextCol = .nextCol from rfl)
  have h3 : wmMaxMap f x = .tagCol ↔ x = .tagCol :=
    hc (show wmMaxMap f .tagCol = .tagCol from rfl)
  have h4 : wmMaxMap f x = .sameRow ↔ x = .sameRow :=
    hc (show wmMaxMap f .sameRow = .sameRow from rfl)
  have h5 : wmMaxMap f x = .nextRow ↔ x = .nextRow :=
    hc (show wmMaxMap f .nextRow = .nextRow from rfl)
  have h6 : wmMaxMap f x = .tagRow ↔ x = .tagRow :=
    hc (show wmMaxMap f .tagRow = .tagRow from rfl)
  have hkcol : wmMaxMap f x = .key .colStep ↔ x = .key .colStep :=
    hc (show wmMaxMap f (.key .colStep) = .key .colStep from rfl)
  have hkrow : wmMaxMap f x = .key .rowStep ↔ x = .key .rowStep :=
    hc (show wmMaxMap f (.key .rowStep) = .key .rowStep from rfl)
  have hkhs : ∀ t : α, wmMaxMap f x = .key (.hSource (f t)) ↔ x = .key (.hSource t) :=
    fun t ↦ hc (show wmMaxMap f (.key (.hSource t)) = .key (.hSource (f t)) from rfl)
  have hkhc : ∀ t : α, wmMaxMap f x = .key (.hCandidate (f t)) ↔ x = .key (.hCandidate t) :=
    fun t ↦ hc (show wmMaxMap f (.key (.hCandidate t)) = .key (.hCandidate (f t)) from rfl)
  have hkvs : ∀ t : α, wmMaxMap f x = .key (.vSource (f t)) ↔ x = .key (.vSource t) :=
    fun t ↦ hc (show wmMaxMap f (.key (.vSource t)) = .key (.vSource (f t)) from rfl)
  have hkvc : ∀ t : α, wmMaxMap f x = .key (.vCandidate (f t)) ↔ x = .key (.vCandidate t) :=
    fun t ↦ hc (show wmMaxMap f (.key (.vCandidate t)) = .key (.vCandidate (f t)) from rfl)
  cases m with
  | col | colSep => simp [wmMidMap, h1, h2, h3]
  | notNextCol => simp [wmMidMap, h2]
  | notSameCol => simp [wmMidMap, h1]
  | row | rowSep => simp [wmMidMap, h4, h5, h6]
  | notNextRow => simp [wmMidMap, h5]
  | notSameRow => simp [wmMidMap, h4]
  | cell _ => simp [wmMidMap, h1, h2, h4, h5]
  | hExpected t => simp [wmMidMap, h2, h4, hkhs t, hkcol]
  | vExpected t => simp [wmMidMap, h5, h1, hkvs t, hkrow]
  | provider g =>
    have hkg : wmMaxMap f x = .key (wmGenMap f g) ↔ x = .key g :=
      hc (show wmMaxMap f (.key g) = .key (wmGenMap f g) from rfl)
    simp [wmMidMap, hkg]
  | gen g =>
    cases g with
    | colStep => simp [wmMidMap, wmGenMap, h1, h2, hkcol]
    | rowStep => simp [wmMidMap, wmGenMap, h4, h5, hkrow]
    | hSource t => simp [wmMidMap, wmGenMap, h1, h4, hkhs t]
    | hCandidate t => simp [wmMidMap, wmGenMap, h2, h4, hkhc t]
    | vSource t => simp [wmMidMap, wmGenMap, h4, h1, hkvs t]
    | vCandidate t => simp [wmMidMap, wmGenMap, h5, h1, hkvc t]

private lemma wmRoleMap_le_iff {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) (r₁ r₂ : WMRole α) :
    wmRoleMap f r₁ ≤ wmRoleMap f r₂ ↔ r₁ ≤ r₂ := by
  cases r₁ <;> cases r₂ <;> simp [wmRoleMap, hasMax_wmMidMap_iff hf,
    (wmMidMap_injective hf).eq_iff, (wmMaxMap_injective hf).eq_iff]

private lemma wmGenListOf_map {α : Type u} {β : Type v} (f : α → β) (ts : List α) :
    wmGenListOf (ts.map f) = (wmGenListOf ts).map (wmGenMap f) := by
  simp [wmGenListOf_def, List.flatMap_map, List.map_flatMap, wmGenMap]

private lemma wmMaxListOf_map {α : Type u} {β : Type v} (f : α → β) (ts : List α) :
    wmMaxListOf (ts.map f) = (wmMaxListOf ts).map (wmMaxMap f) := by
  simp [wmMaxListOf_def, wmGenListOf_map, List.map_map, Function.comp_def, wmMaxMap]

private lemma wmMidListOf_map {α : Type u} {β : Type v} (f : α → β) (ts : List α) :
    wmMidListOf (ts.map f) = (wmMidListOf ts).map (wmMidMap f) := by
  simp [wmMidListOf_def, wmGenListOf_map, List.flatMap_map, List.map_flatMap, wmMidMap]

private lemma wmRoleListOf_map {α : Type u} {β : Type v} (f : α → β) (ts : List α) :
    wmRoleListOf (ts.map f) = (wmRoleListOf ts).map (wmRoleMap f) := by
  simp [wmRoleListOf_def, wmMidListOf_map, wmMaxListOf_map, List.map_map,
    Function.comp_def, wmRoleMap]

private lemma wmDemandsListOfBool_map {α : Type u} {β : Type v} (f : α → β) (ts : List α)
    (inH inV : α → α → Bool) (inH' inV' : β → β → Bool)
    (hh : ∀ x y, inH' (f x) (f y) = inH x y) (hv : ∀ x y, inV' (f x) (f y) = inV x y) :
    wmDemandsListOfBool (ts.map f) inH' inV' =
      (wmDemandsListOfBool ts inH inV).map (Prod.map (wmMidMap f) (wmMidMap f)) := by
  have hfH : ∀ t : α,
      ((ts.map f).filter (fun u ↦ !inH' (f t) u)).map
          (fun u ↦ (WMMid.hExpected (f t), WMMid.gen (.hCandidate u))) =
        ((ts.filter (fun u ↦ !inH t u)).map
            (fun u ↦ (WMMid.hExpected t, WMMid.gen (.hCandidate u)))).map
          (Prod.map (wmMidMap f) (wmMidMap f)) := fun t ↦ by
    rw [List.filter_map, List.map_map, List.map_map]
    simp [Function.comp_def, hh, wmMidMap, wmGenMap]
  have hfV : ∀ t : α,
      ((ts.map f).filter (fun u ↦ !inV' (f t) u)).map
          (fun u ↦ (WMMid.vExpected (f t), WMMid.gen (.vCandidate u))) =
        ((ts.filter (fun u ↦ !inV t u)).map
            (fun u ↦ (WMMid.vExpected t, WMMid.gen (.vCandidate u)))).map
          (Prod.map (wmMidMap f) (wmMidMap f)) := fun t ↦ by
    rw [List.filter_map, List.map_map, List.map_map]
    simp [Function.comp_def, hv, wmMidMap, wmGenMap]
  simp only [wmDemandsListOfBool_def, List.map_append, List.map_flatMap, List.flatMap_map]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_) ?_
  · simp [wmMidMap, wmGenMap]
  · congr 1; funext t; exact hfH t
  · congr 1; funext t; exact hfV t

private lemma alphaRole_map {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (ts : List α)
    (demands : List (WMMid α × WMMid α)) :
    alphaRole (ts.map f) (demands.map (Prod.map (wmMidMap f) (wmMidMap f))) =
      (alphaRole ts demands).map (wmRoleMap f) := by
  have hN : formulaN (ts.map f) = (formulaN ts).map (wmRoleMap f) := by
    simp [formulaN_def, wmRoleListOf_map, map_bigAnd, List.map_map, Function.comp_def]
  have hA : ∀ lam : WMRole α,
      formulaA (ts.map f) (wmRoleMap f lam) = (formulaA ts lam).map (wmRoleMap f) := fun lam ↦ by
    simp only [formulaA_def, wmRoleListOf_map, List.filter_map, map_bigAnd, List.map_map]
    congr 2; congr 1; funext d
    simp [wmRoleMap_le_iff hf]
  have hAP : ∀ lam gam : WMRole α,
      formulaAPair (ts.map f) (wmRoleMap f lam) (wmRoleMap f gam) =
        (formulaAPair ts lam gam).map (wmRoleMap f) := fun lam gam ↦ by
    simp only [formulaAPair_def, wmRoleListOf_map, List.filter_map, map_bigAnd, List.map_map]
    congr 2; congr 1; funext d
    simp [wmRoleMap_le_iff hf]
  have hcN : clauseN (ts.map f) = (clauseN ts).map (wmRoleMap f) := by
    simp [clauseN_def, hN]
  have hcO : clauseO (ts.map f) = (clauseO ts).map (wmRoleMap f) := by
    simp only [clauseO_def, wmMidListOf_map, wmMaxListOf_map, List.filter_map, map_bigAnd,
      List.map_append, List.map_flatMap, List.flatMap_map, List.map_map]
    refine congrArg bigAnd (congrArg₂ (· ++ ·) rfl ?_)
    congr 1; funext m
    have hflt : (wmMaxListOf ts).filter ((fun x ↦ decide ((wmMidMap f m).HasMax x)) ∘
          wmMaxMap f) =
        (wmMaxListOf ts).filter (fun x ↦ decide (m.HasMax x)) := by
      congr 1; funext x; rw [Bool.eq_iff_iff]; simp [hasMax_wmMidMap_iff hf]
    rw [hflt]
    rfl
  have hcB : clauseB (ts.map f) = (clauseB ts).map (wmRoleMap f) := by
    simp only [clauseB_def, wmRoleListOf_map, List.filter_map, map_bigAnd, List.map_map]
    have hflt : (wmRoleListOf ts).filter ((fun r ↦ decide (r ≠ .root)) ∘ wmRoleMap f) =
        (wmRoleListOf ts).filter (fun r ↦ decide (r ≠ .root)) := by
      congr 1; funext r; cases r <;> simp [wmRoleMap]
    rw [hflt]
    congr 2; funext r; dsimp only [Function.comp_apply]; rw [hA]; rfl
  have hcS :
      clauseS (ts.map f) (demands.map (Prod.map (wmMidMap f) (wmMidMap f))) =
        (clauseS ts demands).map (wmRoleMap f) := by
    simp only [clauseS_def, map_bigAnd, List.map_map]
    congr 2; funext ⟨a, b⟩
    change (formulaAPair (ts.map f) (wmRoleMap f (.mid a)) (wmRoleMap f (.mid b))).imp
        ((IntFormula.var (wmRoleMap f (.mid a))).or (IntFormula.var (wmRoleMap f (.mid b)))) =
      ((formulaAPair ts (.mid a) (.mid b)).imp
        ((IntFormula.var (.mid a)).or (IntFormula.var (.mid b)))).map (wmRoleMap f)
    rw [hAP]
    rfl
  simp only [alphaRole_def, gammaFormula_def, IntFormula.map_imp, IntFormula.map_and,
    hcN, hcO, hcB, hcS]
  rfl

private lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ by simp

/-- Torus-tiling equivalence (`\eqref{eq:old-5-6}`) for `finWangToAlphaNat D`. -/
theorem tilesTorus_finWang_iff_not_mem_mlLogic (D : FinWangSystem) :
    TilesTorus D.toWangSystem ↔ finWangToAlphaNat D ∉ mlLogic := by
  have hreal : TilesTorus D.toWangSystem ↔ HasFiniteRealization D.toWangSystem :=
    ⟨fun h ↦ torusTiling_hasFiniteRealization h, fun h ↦ tilesTorus_of_hasFiniteRealization _ h⟩
  let tsFin : List (Fin (D.sizePred + 1)) := List.finRange (D.sizePred + 1)
  let inHFin : Fin (D.sizePred + 1) → Fin (D.sizePred + 1) → Bool :=
    fun t u ↦ D.horizPairs.elem (t.1, u.1)
  let inVFin : Fin (D.sizePred + 1) → Fin (D.sizePred + 1) → Bool :=
    fun t u ↦ D.vertPairs.elem (t.1, u.1)
  let demandsFin := wmDemandsListOfBool tsFin inHFin inVFin
  have hts : IsRoleCovering tsFin := isRoleCovering_iff.mpr fun t ↦ List.mem_finRange t
  have hh : ∀ t u : Fin (D.sizePred + 1), inHFin t u = true ↔ (t, u) ∈ D.toWangSystem.horiz := by
    intro t u
    simp [inHFin, D.mem_toWangSystem_horiz]
  have hv : ∀ t u : Fin (D.sizePred + 1), inVFin t u = true ↔ (t, u) ∈ D.toWangSystem.vert := by
    intro t u
    simp [inVFin, D.mem_toWangSystem_vert]
  have hdem : IsDemandCovering D.toWangSystem demandsFin :=
    isDemandCovering_wmDemandsListOfBool D.toWangSystem hts hh hv
  let enc : WMRole (Fin (D.sizePred + 1)) → ℕ := Encodable.encode ∘ wmRoleMap Fin.val
  have henc : Function.Injective enc :=
    Encodable.encode_injective.comp (wmRoleMap_injective Fin.val_injective)
  have halpha : finWangToAlphaNat D = alphaNat tsFin demandsFin enc := by
    rw [finWangToAlphaNat_def, alphaNat_def, alphaNat_def]
    have hdem_eq : finWangDemands D =
        demandsFin.map (Prod.map (wmMidMap Fin.val) (wmMidMap Fin.val)) := by
      simp only [finWangDemands, finWangTs, ← finRange_map_val (D.sizePred + 1)]
      exact wmDemandsListOfBool_map Fin.val tsFin inHFin inVFin
        (fun t u ↦ D.horizPairs.elem (t, u)) (fun t u ↦ D.vertPairs.elem (t, u))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hts_eq : finWangTs D = tsFin.map Fin.val := (finRange_map_val (D.sizePred + 1)).symm
    rw [hts_eq, hdem_eq, alphaRole_map Fin.val_injective tsFin demandsFin, ← IntFormula.map_comp]
  rw [halpha]
  exact hreal.trans (hasFiniteRealization_iff_alphaNat_not_mem_mlLogic hts hdem henc)

end ComputableAlpha

end Papers.arxiv_2609_11576
