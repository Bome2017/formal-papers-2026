module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cousot, "Nonstandard Axiomatic
   Semantics", arXiv:2608.22998, https://arxiv.org/abs/2608.22998. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22998.Defs
public import Papers.arxiv_2608_22998.NonstandardArithmetic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Logic.Function.Basic

/-!
# Nonstandard Trace Domains (`ℕ^{+δ}`, `ℕ^{-δ}`, `ℕ^{-δ+δ'}`, `Σ^{\tilde{∞}}`)

Section 6 (`sec:nonstandard:Traces`, `main.tex:133-161`) of Patrick Cousot, *Nonstandard
Axiomatic Semantics* (`arXiv:2608.22998`).

## Main definitions

- `Papers.arxiv_2608_22998.NatPlus`, `NatMinus`, `NatBidir`, `NatPM`: linearly ordered
  nonstandard time domains `ℕ^{+δ}`, `ℕ^{-δ}`, `ℕ^{-δ+δ'}`, and `ℕ^{±δ}` (`main.tex:134-152`).
- `Papers.arxiv_2608_22998.NonstdTrace`: nonstandard traces `Σ^{\tilde{∞}}` (`main.tex:155-158`).
- `Papers.arxiv_2608_22998.BackSeq`, `BiSeq`: backward-infinite (`ℕ^{-0} → σ`) and bi-infinite
  (`ℤ → σ`) trace sequences with slicing, appending, and shifting APIs.

## Main results

- `Papers.arxiv_2608_22998.NatPlus.orderIsoNat`: order isomorphism `ℕ^{+0} ≃o ℕ` (`main.tex:136`).
- `Papers.arxiv_2608_22998.NatPlus.peanoIsoSkolem`: Peano isomorphism `ℕ^{+1} ≃ Skolem`
  (`main.tex:136`).
- `Papers.arxiv_2608_22998.NatMinus.orderIsoDualNatPlus`: order isomorphism
  `ℕ^{-δ} ≃o (ℕ^{+δ})ᵒᵈ` (`main.tex:145`).
-/

public section

namespace Papers.arxiv_2608_22998

universe u

/-! ### Nonstandard forward index domain `ℕ^{+δ}` (`main.tex:134-136`) -/

/-- Nonstandard forward index domain `ℕ^{+δ}`: standard naturals `ℕ` followed by `δ` copies of `ℤ`
ordered lexicographically (`main.tex:134-136`). -/
inductive NatPlus (δ : ℕ) : Type where
  /-- Standard natural index `n_0`. -/
  | std (n : ℕ)
  /-- Nonstandard integer index `z_{i+1}` in the `(i+1)`-th copy of `ℤ`. -/
  | nonstd (i : Fin δ) (z : ℤ)
  deriving DecidableEq

namespace NatPlus

/-- Immediate successor on `ℕ^{+δ}` (`n_0 ↦ (n+1)_0`, `z_i ↦ (z+1)_i`). -/
def succ {δ : ℕ} : NatPlus δ → NatPlus δ
  | std n => std (n + 1)
  | nonstd i z => nonstd i (z + 1)

/-- Canonical lexicographic coordinate embedding `ℕ^{+δ} → ℤ ×ₗ ℤ` (`std n ↦ (0, n)`,
`nonstd i z ↦ (i + 1, z)`). -/
@[expose] def toLexPair {δ : ℕ} : NatPlus δ → ℤ ×ₗ ℤ
  | std n => toLex ((0 : ℤ), (n : ℤ))
  | nonstd i z => toLex (((i.val + 1 : ℕ) : ℤ), z)

/-- `toLexPair` is injective on `NatPlus δ`. -/
theorem toLexPair_injective {δ : ℕ} : Function.Injective (toLexPair (δ := δ)) := by
  intro a b h
  cases a <;> cases b <;> simp only [toLexPair, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  · exact congrArg std (Int.ofNat.inj h.2)
  · omega
  · omega
  · rename_i i z₁ j z₂
    rcases h with ⟨hi, hz⟩
    have hfi : i = j := Fin.ext (by omega)
    subst hfi hz
    rfl

/-- Lexicographic linear order on `ℕ^{+δ}` induced from `ℤ ×ₗ ℤ` (`main.tex:134-136`). -/
noncomputable instance instLinearOrder (δ : ℕ) : LinearOrder (NatPlus δ) :=
  LinearOrder.lift' toLexPair toLexPair_injective

@[simp]
theorem succ_std {δ : ℕ} (n : ℕ) : succ (std (δ := δ) n) = std (n + 1) := by rfl

@[simp]
theorem succ_nonstd {δ : ℕ} (i : Fin δ) (z : ℤ) :
    succ (nonstd i z) = nonstd i (z + 1) := by rfl

/-- Order characterization via lexicographic coordinates. -/
theorem le_iff_toLexPair {δ : ℕ} {a b : NatPlus δ} :
    a ≤ b ↔ toLexPair a ≤ toLexPair b := Iff.rfl

/-- Strict order characterization via lexicographic coordinates. -/
theorem lt_iff_toLexPair {δ : ℕ} {a b : NatPlus δ} :
    a < b ↔ toLexPair a < toLexPair b := Iff.rfl

/-- `std n < nonstd i z` for every standard index `n` and nonstandard index `z_i`. -/
theorem std_lt_nonstd {δ : ℕ} (n : ℕ) (i : Fin δ) (z : ℤ) :
    std n < nonstd i z := by
  rw [lt_iff_toLexPair, toLexPair, toLexPair, Prod.Lex.toLex_lt_toLex]
  left; omega

/-- `std` is strictly monotone. -/
theorem std_strictMono (δ : ℕ) : StrictMono (std : ℕ → NatPlus δ) := by
  intro n m h
  rw [lt_iff_toLexPair, toLexPair, toLexPair, Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, Int.ofNat_lt.mpr h⟩

/-- `nonstd i` is strictly monotone in `z : ℤ`. -/
theorem nonstd_strictMono {δ : ℕ} (i : Fin δ) : StrictMono (nonstd i) := by
  intro z₁ z₂ h
  rw [lt_iff_toLexPair, toLexPair, toLexPair, Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, h⟩

/-- Every `ℕ^{+δ}` is a Peano model under `(std 0, succ)` (`main.tex:136`). -/
@[expose] def peanoModel (δ : ℕ) : PeanoModel.{0} where
  Carrier := NatPlus δ
  zero := std 0
  succ := succ
  succ_ne_zero x := by cases x <;> simp [succ]
  succ_injective x y h := by
    cases x <;> cases y
    · simp only [succ_std, std.injEq] at h
      exact congrArg std (Nat.succ.inj h)
    · cases h
    · cases h
    · simp only [succ_nonstd, nonstd.injEq] at h
      rcases h with ⟨rfl, hz⟩
      exact congrArg (nonstd _) (by omega)

/-- Order isomorphism `ℕ^{+0} ≃o ℕ` (`main.tex:136`). -/
def orderIsoNat : NatPlus 0 ≃o ℕ where
  toFun
    | std n => n
    | nonstd i _ => i.elim0
  invFun := std
  left_inv x := by
    cases x with
    | std _ => rfl
    | nonstd i _ => exact i.elim0
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    cases a with
    | std n =>
      cases b with
      | std m =>
        change n ≤ m ↔ toLexPair (std (δ := 0) n) ≤ toLexPair (std (δ := 0) m)
        simp [toLexPair, Prod.Lex.toLex_le_toLex]
      | nonstd j _ => exact j.elim0
    | nonstd i _ => exact i.elim0

/-- Peano isomorphism between `ℕ^{+1}` and Skolem's model `ℕ ⊕ ℤ` (`main.tex:136`). -/
def peanoIsoSkolem : PeanoIso (peanoModel 1) skolemModel where
  toEquiv :=
    { toFun := fun
        | std n => Sum.inl n
        | nonstd _ z => Sum.inr z
      invFun := fun
        | Sum.inl n => std n
        | Sum.inr z => nonstd 0 z
      left_inv := fun x => by
        cases x with
        | std _ => rfl
        | nonstd i _ =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; rfl
      right_inv := fun x => by cases x <;> rfl }
  map_zero := rfl
  map_succ x := by cases x <;> rfl

end NatPlus

/-! ### Nonstandard backward index domain `ℕ^{-δ}` (`main.tex:145-151`) -/

/-- Nonstandard backward index domain `ℕ^{-δ}`: `δ` copies of `ℤ` followed by the standard
backward naturals `… < -2_0 < -1_0 < 0_0` (`main.tex:145-151`). Here `std n` denotes `(-n)_0`. -/
inductive NatMinus (δ : ℕ) : Type where
  /-- Nonstandard integer index in copy `i` (`0` is copy `-δ`, `δ - 1` is copy `-1`). -/
  | nonstd (i : Fin δ) (z : ℤ)
  /-- Standard backward index `(-n)_0`, with `std 0` the maximum element `0_0`. -/
  | std (n : ℕ)
  deriving DecidableEq

namespace NatMinus

/-- One-step backward move on `ℕ^{-δ}` (`(-n)_0 ↦ (-(n+1))_0`, `z_i ↦ (z-1)_i`). -/
def prev {δ : ℕ} : NatMinus δ → NatMinus δ
  | nonstd i z => nonstd i (z - 1)
  | std n => std (n + 1)

/-- One-step forward move on `ℕ^{-δ}` (clamped at the final index `std 0`). -/
def step {δ : ℕ} : NatMinus δ → NatMinus δ
  | nonstd i z => nonstd i (z + 1)
  | std 0 => std 0
  | std (n + 1) => std n

/-- Canonical lexicographic coordinate embedding `ℕ^{-δ} → ℤ ×ₗ ℤ` (`std n ↦ (0, -n)`,
`nonstd i z ↦ (i - δ, z)`). -/
@[expose] def toLexPair {δ : ℕ} : NatMinus δ → ℤ ×ₗ ℤ
  | nonstd i z => toLex ((i.val : ℤ) - (δ : ℤ), z)
  | std n => toLex ((0 : ℤ), -(n : ℤ))

/-- `toLexPair` is injective on `NatMinus δ`. -/
theorem toLexPair_injective {δ : ℕ} : Function.Injective (toLexPair (δ := δ)) := by
  intro a b h
  cases a <;> cases b <;> simp only [toLexPair, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  · rename_i i z₁ j z₂
    have hi : i = j := Fin.ext (by omega)
    subst hi
    exact congrArg (nonstd i) h.2
  · rename_i i z n
    have := i.isLt
    omega
  · rename_i n j z
    have := j.isLt
    omega
  · exact congrArg std (by omega)

/-- Lexicographic linear order on `ℕ^{-δ}` induced from `ℤ ×ₗ ℤ` (`main.tex:145-151`). -/
noncomputable instance instLinearOrder (δ : ℕ) : LinearOrder (NatMinus δ) :=
  LinearOrder.lift' toLexPair toLexPair_injective

/-- Order characterization via lexicographic coordinates. -/
theorem le_iff_toLexPair {δ : ℕ} {a b : NatMinus δ} :
    a ≤ b ↔ toLexPair a ≤ toLexPair b := Iff.rfl

/-- Strict order characterization via lexicographic coordinates. -/
theorem lt_iff_toLexPair {δ : ℕ} {a b : NatMinus δ} :
    a < b ↔ toLexPair a < toLexPair b := Iff.rfl

/-- Order isomorphism `ℕ^{-δ} ≃o (ℕ^{+δ})ᵒᵈ`, formalizing
`ℕ^{-δ} ≜ {-m_{-i} | m_i ∈ ℕ^{+δ}}` (`main.tex:145`). -/
def orderIsoDualNatPlus (δ : ℕ) : NatMinus δ ≃o (NatPlus δ)ᵒᵈ where
  toFun
    | nonstd i z => OrderDual.toDual (NatPlus.nonstd i.rev (-z))
    | std n => OrderDual.toDual (NatPlus.std n)
  invFun x := match OrderDual.ofDual x with
    | NatPlus.nonstd i z => nonstd i.rev (-z)
    | NatPlus.std n => std n
  left_inv x := by
    cases x with
    | nonstd i z => simp [Fin.rev_rev]
    | std n => rfl
  right_inv x := by
    cases x with
    | nonstd i z =>
      change OrderDual.toDual (NatPlus.nonstd i.rev.rev (-(-z))) =
        OrderDual.toDual (NatPlus.nonstd i z)
      simp [Fin.rev_rev]
    | std n => rfl
  map_rel_iff' {a b} := by
    cases a <;> cases b
    · rename_i i z₁ j z₂
      change NatPlus.toLexPair (NatPlus.nonstd j.rev (-z₂)) ≤
          NatPlus.toLexPair (NatPlus.nonstd i.rev (-z₁)) ↔
        toLexPair (nonstd i z₁) ≤ toLexPair (nonstd j z₂)
      simp only [NatPlus.toLexPair, toLexPair, Prod.Lex.toLex_le_toLex]
      have hi := i.isLt
      have hj := j.isLt
      have hrev_i : (i.rev : ℕ) = δ - (i.val + 1) := Fin.val_rev i
      have hrev_j : (j.rev : ℕ) = δ - (j.val + 1) := Fin.val_rev j
      omega
    · rename_i i z₁ m
      change NatPlus.toLexPair (NatPlus.std m) ≤
          NatPlus.toLexPair (NatPlus.nonstd i.rev (-z₁)) ↔
        toLexPair (nonstd i z₁) ≤ toLexPair (std m)
      simp only [NatPlus.toLexPair, toLexPair, Prod.Lex.toLex_le_toLex]
      have hi := i.isLt
      omega
    · rename_i n j z₂
      change NatPlus.toLexPair (NatPlus.nonstd j.rev (-z₂)) ≤
          NatPlus.toLexPair (NatPlus.std n) ↔
        toLexPair (std n) ≤ toLexPair (nonstd j z₂)
      simp only [NatPlus.toLexPair, toLexPair, Prod.Lex.toLex_le_toLex]
      have hj := j.isLt
      omega
    · rename_i n m
      change NatPlus.toLexPair (NatPlus.std m) ≤ NatPlus.toLexPair (NatPlus.std n) ↔
        toLexPair (std (δ := δ) n) ≤ toLexPair (std (δ := δ) m)
      simp [NatPlus.toLexPair, toLexPair, Prod.Lex.toLex_le_toLex]

/-- `std 0` is the maximum element `0_0` of `ℕ^{-δ}`. -/
theorem le_std_zero {δ : ℕ} (x : NatMinus δ) : x ≤ std 0 := by
  rw [le_iff_toLexPair]
  cases x with
  | nonstd i z =>
    simp only [toLexPair, Prod.Lex.toLex_le_toLex]
    left; have := i.isLt; omega
  | std n =>
    simp [toLexPair, Prod.Lex.toLex_le_toLex]

/-- `nonstd i` is strictly monotone in `z : ℤ`. -/
theorem nonstd_strictMono {δ : ℕ} (i : Fin δ) : StrictMono (nonstd i) := by
  intro z₁ z₂ h
  rw [lt_iff_toLexPair, toLexPair, toLexPair, Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, h⟩

/-- `std` is strictly antitone (`std (n + 1) < std n`). -/
theorem std_strictAnti (δ : ℕ) : StrictAnti (std : ℕ → NatMinus δ) := by
  intro n m h
  rw [lt_iff_toLexPair, toLexPair, toLexPair, Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by omega⟩

@[simp]
theorem step_std_succ {δ : ℕ} (n : ℕ) : step (std (δ := δ) (n + 1)) = std n := by rfl

@[simp]
theorem step_nonstd {δ : ℕ} (i : Fin δ) (z : ℤ) :
    step (nonstd i z) = nonstd i (z + 1) := by rfl

end NatMinus

/-! ### Bidirectional index domain `ℕ^{-δ+δ'}` and `NonstdTrace` (`main.tex:152-160`) -/

/-- Nonstandard backward/forward index domain `ℕ^{-δ+δ'}` (`main.tex:152`): `δ` negative
nonstandard copies of `ℤ`, a central copy `ℤ_0 = ℕ^{-0} ∪ ℕ^{+0}`, and `δ'` positive
nonstandard copies of `ℤ`. -/
inductive NatBidir (δ δ' : ℕ) : Type where
  /-- Negative nonstandard copy `i : Fin δ`. -/
  | negNonstd (i : Fin δ) (z : ℤ)
  /-- Central standard copy `ℤ_0` glued at `0_0`. -/
  | center (z : ℤ)
  /-- Positive nonstandard copy `j : Fin δ'`. -/
  | posNonstd (j : Fin δ') (z : ℤ)
  deriving DecidableEq

/-- Symmetric backward/forward index domain `ℕ^{±δ} ≜ ℕ^{-δ+δ}` (`main.tex:152`). -/
abbrev NatPM (δ : ℕ) : Type := NatBidir δ δ

namespace NatBidir

/-- Canonical lexicographic coordinate embedding `ℕ^{-δ+δ'} → ℤ ×ₗ ℤ`. -/
@[expose] def toLexPair {δ δ' : ℕ} : NatBidir δ δ' → ℤ ×ₗ ℤ
  | negNonstd i z => toLex ((i.val : ℤ) - (δ : ℤ), z)
  | center z => toLex ((0 : ℤ), z)
  | posNonstd j z => toLex (((j.val + 1 : ℕ) : ℤ), z)

/-- `toLexPair` is injective on `NatBidir δ δ'`. -/
theorem toLexPair_injective {δ δ' : ℕ} : Function.Injective (toLexPair (δ := δ) (δ' := δ')) := by
  intro a b h
  cases a <;> cases b <;> simp only [toLexPair, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  · rename_i i z₁ j z₂
    have hi : i = j := Fin.ext (by omega)
    subst hi; exact congrArg (negNonstd i) h.2
  · rename_i i _ _; have := i.isLt; omega
  · rename_i i _ _ _; have := i.isLt; omega
  · rename_i _ j _; have := j.isLt; omega
  · exact congrArg center h.2
  · omega
  · rename_i _ _ j _; have := j.isLt; omega
  · omega
  · rename_i i z₁ j z₂
    have hi : i = j := Fin.ext (by omega)
    subst hi; exact congrArg (posNonstd i) h.2

/-- Lexicographic linear order on `ℕ^{-δ+δ'}` induced from `ℤ ×ₗ ℤ` (`main.tex:152`). -/
noncomputable instance instLinearOrder (δ δ' : ℕ) : LinearOrder (NatBidir δ δ') :=
  LinearOrder.lift' toLexPair toLexPair_injective

/-- Order embedding `ℕ^{-δ} ↪o ℕ^{-δ+δ'}` identifying `std n` with `center (-n)`. -/
def ofMinus (δ δ' : ℕ) : NatMinus δ ↪o NatBidir δ δ' where
  toFun
    | .nonstd i z => negNonstd i z
    | .std n => center (-(n : ℤ))
  inj' a b h := by
    cases a <;> cases b <;> simp only [negNonstd.injEq, center.injEq, reduceCtorEq] at h
    · exact congrArg₂ NatMinus.nonstd h.1 h.2
    · exact congrArg NatMinus.std (by omega)
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> rfl

/-- Order embedding `ℕ^{+δ'} ↪o ℕ^{-δ+δ'}` identifying `std n` with `center n`. -/
def ofPlus (δ δ' : ℕ) : NatPlus δ' ↪o NatBidir δ δ' where
  toFun
    | .std n => center (n : ℤ)
    | .nonstd j z => posNonstd j z
  inj' a b h := by
    cases a <;> cases b <;> simp only [center.injEq, posNonstd.injEq, reduceCtorEq] at h
    · exact congrArg NatPlus.std (by omega)
    · exact congrArg₂ NatPlus.nonstd h.1 h.2
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> rfl

@[simp]
theorem ofMinus_std (δ δ' n : ℕ) : ofMinus δ δ' (.std n) = center (-(n : ℤ)) := by rfl

@[simp]
theorem ofMinus_nonstd (δ δ' : ℕ) (i : Fin δ) (z : ℤ) :
    ofMinus δ δ' (.nonstd i z) = negNonstd i z := by rfl

@[simp]
theorem ofPlus_std (δ δ' n : ℕ) : ofPlus δ δ' (.std n) = center (n : ℤ) := by rfl

@[simp]
theorem ofPlus_nonstd (δ δ' : ℕ) (j : Fin δ') (z : ℤ) :
    ofPlus δ δ' (.nonstd j z) = posNonstd j z := by rfl

/-- Glue a backward trace `τ₁ : ℕ^{-δ} → σ` and a forward trace `τ₂ : ℕ^{+δ'} → σ` at `center 0`
to form a backward/forward trace `ℕ^{-δ+δ'} → σ` (`main.tex:224-227`). -/
def glue {δ δ' : ℕ} {σ : Type u} (τ₁ : NatMinus δ → σ) (τ₂ : NatPlus δ' → σ) :
    NatBidir δ δ' → σ
  | negNonstd i z => τ₁ (.nonstd i z)
  | center z => if 0 ≤ z then τ₂ (.std z.toNat) else τ₁ (.std (-z).toNat)
  | posNonstd j z => τ₂ (.nonstd j z)

@[simp]
theorem glue_ofPlus {δ δ' : ℕ} {σ : Type u} (τ₁ : NatMinus δ → σ) (τ₂ : NatPlus δ' → σ)
    (x : NatPlus δ') : glue τ₁ τ₂ (ofPlus δ δ' x) = τ₂ x := by
  cases x with
  | std n =>
    rw [ofPlus_std]
    simp [glue]
  | nonstd j z =>
    rw [ofPlus_nonstd]
    rfl

/-- Gluing agrees with `τ₁` on `ofMinus` whenever `τ₁ (.std 0) = τ₂ (.std 0)`. -/
theorem glue_ofMinus {δ δ' : ℕ} {σ : Type u} {τ₁ : NatMinus δ → σ} {τ₂ : NatPlus δ' → σ}
    (hjoin : τ₁ (.std 0) = τ₂ (.std 0)) (x : NatMinus δ) :
    glue τ₁ τ₂ (ofMinus δ δ' x) = τ₁ x := by
  cases x with
  | nonstd i z =>
    rw [ofMinus_nonstd]
    rfl
  | std n =>
    rw [ofMinus_std]
    cases n with
    | zero =>
      simp only [glue]
      exact hjoin.symm
    | succ k =>
      have hneg : ¬ (0 ≤ -((k + 1 : ℕ) : ℤ)) := by omega
      simp only [glue, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]

end NatBidir

/-- Nonstandard traces `Σ^{\tilde{∞}} ≜ Σ* ∪ (ℕ^{-δ} → Σ) ∪ (ℕ^{+δ'} → Σ) ∪ (ℕ^{-δ+δ'} → Σ)`
(`main.tex:155-158`). -/
inductive NonstdTrace (δ δ' : ℕ) (σ : Type u) : Type u where
  /-- Standard finite trace in `Σ*`. -/
  | fin (t : FinTrace σ)
  /-- Nonstandard backward trace in `ℕ^{-δ} → Σ` that never starts but terminates. -/
  | back (t : NatMinus δ → σ)
  /-- Nonstandard forward trace in `ℕ^{+δ'} → Σ` that starts but never terminates. -/
  | fwd (t : NatPlus δ' → σ)
  /-- Nonstandard backward/forward trace in `ℕ^{-δ+δ'} → Σ`. -/
  | bidir (t : NatBidir δ δ' → σ)

/-! ### Backward-infinite and bi-infinite sequence helpers -/

/-- Backward-infinite sequence `ℕ^{-0} → σ` indexed by distance `k` from the final state `0_0`. -/
abbrev BackSeq (σ : Type u) : Type u := ℕ → σ

namespace BackSeq

variable {σ : Type u}

/-- Drop the last `k` states of a backward sequence, shifting `-k_0` to `0_0`. -/
def dropBack (k : ℕ) (τ : BackSeq σ) : BackSeq σ := fun n => τ (n + k)

/-- Extract the finite trace `[τ k, τ (k-1), ..., τ 0]` of length `k + 1` from `τ`. -/
def sliceFin (τ : BackSeq σ) (k : ℕ) : FinTrace σ :=
  ⟨τ k, List.ofFn fun i : Fin k => τ (k - 1 - i.val)⟩

/-- Predicate stating that the final `t.length` states of `τ` equal the finite trace `t`. -/
@[expose] def matchesFinSuffix (τ : BackSeq σ) (t : FinTrace σ) : Prop :=
  ∀ i : Fin t.length, τ (t.tail.length - i.val) = t.get i

@[simp]
theorem dropBack_apply (k : ℕ) (τ : BackSeq σ) (n : ℕ) : dropBack k τ n = τ (n + k) := by rfl

@[simp]
theorem sliceFin_head (τ : BackSeq σ) (k : ℕ) : (sliceFin τ k).head = τ k := by rfl

@[simp]
theorem sliceFin_zero_tail (τ : BackSeq σ) : (sliceFin τ 0).tail = [] := by rfl

@[simp]
theorem sliceFin_tail_length (τ : BackSeq σ) (k : ℕ) : (sliceFin τ k).tail.length = k := by
  simp [sliceFin]

@[simp]
theorem sliceFin_length (τ : BackSeq σ) (k : ℕ) : (sliceFin τ k).length = k + 1 := by
  simp [FinTrace.length_eq_succ, sliceFin_tail_length]

/-- Indexing `sliceFin τ k` at position `i` returns `τ (k - i)`. -/
theorem sliceFin_get (τ : BackSeq σ) (k : ℕ) (i : Fin (sliceFin τ k).length) :
    (sliceFin τ k).get i = τ (k - i.val) := by
  cases i with
  | mk m hm =>
    cases m with
    | zero =>
      simp [FinTrace.get_zero, sliceFin_head]
    | succ m' =>
      have hm' : m' < (sliceFin τ k).tail.length := by
        rw [FinTrace.length_eq_succ] at hm
        omega
      rw [FinTrace.get_succ (sliceFin τ k) m' hm']
      simp only [sliceFin, List.getElem_ofFn]
      congr 1
      omega

/-- The final state of `sliceFin τ k` is `τ 0`. -/
theorem sliceFin_last (τ : BackSeq σ) (k : ℕ) : (sliceFin τ k).last = τ 0 := by
  rw [← FinTrace.get_last, sliceFin_get]
  simp only [sliceFin_tail_length, Nat.sub_self]

/-- Every `sliceFin τ k` matches the suffix of `τ`. -/
theorem matchesFinSuffix_sliceFin (τ : BackSeq σ) (k : ℕ) :
    matchesFinSuffix τ (sliceFin τ k) := by
  intro i
  rw [sliceFin_tail_length, sliceFin_get]

/-- If `τ` matches finite suffix `t`, then `sliceFin τ t.tail.length = t`. -/
theorem sliceFin_eq_of_matchesFinSuffix {τ : BackSeq σ} {t : FinTrace σ}
    (h : matchesFinSuffix τ t) : sliceFin τ t.tail.length = t := by
  apply FinTrace.ext
  · have h0 := h ⟨0, t.length_pos⟩
    simpa [sliceFin_head, FinTrace.get_zero] using h0
  · apply List.ext_getElem
    · simp [sliceFin]
    · intro i h1 h2
      have h1' : i < (sliceFin τ t.tail.length).tail.length := h1
      rw [← FinTrace.get_succ (sliceFin τ t.tail.length) i h1', sliceFin_get,
        ← FinTrace.get_succ t i h2]
      exact h ⟨i + 1, Nat.succ_lt_succ h2⟩

/-- If `τ` matches finite suffix `t` and `t.tail.length ≤ k`, then `sliceFin τ k` decomposes as
`(sliceFin (dropBack t.tail.length τ) (k - t.tail.length)).coalesce t`. -/
theorem sliceFin_coalesce_of_matchesFinSuffix {τ : BackSeq σ} {t : FinTrace σ}
    (h : matchesFinSuffix τ t) {k : ℕ} (hk : t.tail.length ≤ k) :
    sliceFin τ k = (sliceFin (dropBack t.tail.length τ) (k - t.tail.length)).coalesce t := by
  apply FinTrace.ext
  · simp only [sliceFin_head, FinTrace.coalesce_head, dropBack_apply]
    congr 1; omega
  · apply List.ext_getElem
    · simp only [sliceFin_tail_length, FinTrace.coalesce_tail, List.length_append]
      omega
    · intro i h1 h2
      have hi : i < k := by simpa [sliceFin_tail_length] using h1
      simp only [sliceFin, FinTrace.coalesce_tail, List.getElem_ofFn]
      by_cases hlt : i < k - t.tail.length
      · have hlt' : i < (List.ofFn fun j : Fin (k - t.tail.length) =>
            dropBack t.tail.length τ (k - t.tail.length - 1 - j.val)).length := by
          simpa using hlt
        rw [List.getElem_append_left hlt', List.getElem_ofFn, dropBack_apply]
        congr 1
        dsimp only
        omega
      · have hle : (List.ofFn fun j : Fin (k - t.tail.length) =>
            dropBack t.tail.length τ (k - t.tail.length - 1 - j.val)).length ≤ i := by
          simpa using Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hle]
        set j := i - (k - t.tail.length)
        have hj : j < t.tail.length := by omega
        have hlen : (List.ofFn fun m : Fin (k - t.tail.length) =>
            dropBack t.tail.length τ (k - t.tail.length - 1 - m.val)).length =
            k - t.tail.length := List.length_ofFn
        have hget := h ⟨j + 1, Nat.succ_lt_succ hj⟩
        rw [FinTrace.get_succ t j hj] at hget
        have hsub : k - 1 - i = t.tail.length - (j + 1) := by omega
        simp only [hlen]
        rw [hsub]
        exact hget

/-- Appending a finite trace `t` at the right end of a backward sequence `τ` (assuming
`τ 0 = t.head`). -/
def appendFin (τ : BackSeq σ) (t : FinTrace σ) : BackSeq σ :=
  fun n =>
    if h : n < t.length then
      t.get ⟨t.tail.length - n, by simp [FinTrace.length_eq_succ]⟩
    else
      τ (n - t.tail.length)

/-- `appendFin τ t` matches the finite suffix `t`. -/
theorem matchesFinSuffix_appendFin (τ : BackSeq σ) (t : FinTrace σ) :
    matchesFinSuffix (appendFin τ t) t := by
  intro i
  have hi := i.isLt
  simp only [FinTrace.length_eq_succ] at hi
  have hlt : t.tail.length - i.val < t.length := by simp [FinTrace.length_eq_succ]
  simp only [appendFin, hlt, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

/-- Dropping `t.tail.length` states from `appendFin τ t` recovers `τ` when `τ 0 = t.head`. -/
theorem dropBack_appendFin {τ : BackSeq σ} {t : FinTrace σ} (hjoin : τ 0 = t.head) :
    dropBack t.tail.length (appendFin τ t) = τ := by
  funext n
  cases n with
  | zero =>
    have hlt : t.tail.length < t.length := Nat.lt_succ_self _
    simp only [dropBack_apply, Nat.zero_add, appendFin, hlt, ↓reduceDIte, Nat.sub_self,
      FinTrace.get_zero, hjoin]
  | succ k =>
    have hnlt : ¬ (k + 1 + t.tail.length < t.length) := by simp [FinTrace.length_eq_succ]
    simp only [dropBack_apply, appendFin, hnlt, ↓reduceDIte, Nat.add_sub_cancel]

end BackSeq

/-- Bi-infinite sequence `ℤ → σ` representing a nonstandard integer copy. -/
abbrev BiSeq (σ : Type u) : Type u := ℤ → σ

namespace BiSeq

variable {σ : Type u}

/-- Shift a bi-infinite sequence by `k : ℤ`. -/
def shift (k : ℤ) (τ : BiSeq σ) : BiSeq σ := fun z => τ (z + k)

/-- Predicate stating that `τ` agrees with the finite trace `t` starting at integer position `p`. -/
@[expose] def matchesFinAt (τ : BiSeq σ) (p : ℤ) (t : FinTrace σ) : Prop :=
  ∀ i : Fin t.length, τ (p + i.val) = t.get i

@[simp]
theorem shift_apply (k : ℤ) (τ : BiSeq σ) (z : ℤ) : shift k τ z = τ (z + k) := by rfl

@[simp]
theorem shift_zero (τ : BiSeq σ) : shift 0 τ = τ := by
  funext z; simp [shift]

theorem shift_shift (k₁ k₂ : ℤ) (τ : BiSeq σ) :
    shift k₁ (shift k₂ τ) = shift (k₁ + k₂) τ := by
  funext z; simp [shift, add_assoc]

end BiSeq

end Papers.arxiv_2608_22998
