module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Chaitin and of the surprise incompleteness Theorem", arXiv:2606.12462,
   https://arxiv.org/abs/2606.12462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Cantor Pairing, Tagged Tree Coding, and Base-3 Program Length

Foundational natural-number coding primitives for the formalization of Guard's Basic Recursive
Arithmetic, Gödel numbering of syntax and derivations, and ternary program representations
(`arXiv:2606.12462`, Section 7.1).

## Main definitions

- `cantorPair`, `cantorLeft`, `cantorRight`: bijective Cantor pairing on `ℕ` with recursive
  defining equations in terms of `0` and `Nat.succ`.
- `tagCode`, `consCode`, `encodeList`: injective encodings of tagged nodes and lists in `ℕ`.
- `progLen`: base-3 program length `⌊log₃ p⌋`, satisfying `progLen p ≤ n ↔ p < 3 ^ (n + 1)`.
-/

public section

namespace Papers.arxiv_2606_12462

/-- Triangular number `∑_{i=0}^n i`. -/
public def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

@[simp]
public theorem tri_zero : tri 0 = 0 := by rfl

@[simp]
public theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by rfl

/-- Every triangular number dominates its argument. -/
public theorem le_tri (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [tri_succ]
    omega

/-- Bijective Cantor pairing `⟨a, b⟩ = tri (a + b) + b` on `Nat`. -/
public def cantorPair (a b : Nat) : Nat := tri (a + b) + b

/-- Inverse of `cantorPair`, defined by primitive recursion on `k : Nat`. -/
public def cantorUnpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let p := cantorUnpair k
    if p.1 = 0 then (p.2 + 1, 0) else (p.1 - 1, p.2 + 1)

/-- First projection of `cantorPair`. -/
public def cantorLeft (k : Nat) : Nat := (cantorUnpair k).1

/-- Second projection of `cantorPair`. -/
public def cantorRight (k : Nat) : Nat := (cantorUnpair k).2

@[simp]
public theorem cantorPair_zero_zero : cantorPair 0 0 = 0 := by unfold cantorPair tri; rfl

public theorem cantorPair_succ_zero (a : Nat) : cantorPair (a + 1) 0 = cantorPair 0 a + 1 := by
  unfold cantorPair
  simp only [Nat.add_zero, Nat.zero_add, tri_succ]
  omega

public theorem cantorPair_succ_right (a b : Nat) :
    cantorPair a (b + 1) = cantorPair (a + 1) b + 1 := by
  unfold cantorPair
  have h : a + (b + 1) = (a + 1) + b := by omega
  rw [h]
  omega

@[simp]
public theorem cantorLeft_zero : cantorLeft 0 = 0 := by unfold cantorLeft cantorUnpair; rfl

@[simp]
public theorem cantorRight_zero : cantorRight 0 = 0 := by unfold cantorRight cantorUnpair; rfl

public theorem cantorLeft_succ_of_eq_zero {k : Nat} (h : cantorLeft k = 0) :
    cantorLeft (k + 1) = cantorRight k + 1 := by
  simp only [cantorLeft, cantorRight, cantorUnpair] at h ⊢
  simp only [h, ↓reduceIte]

public theorem cantorLeft_succ_of_eq_succ {k a : Nat} (h : cantorLeft k = a + 1) :
    cantorLeft (k + 1) = a := by
  simp only [cantorLeft, cantorUnpair] at h ⊢
  simp only [h, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]

public theorem cantorRight_succ_of_eq_zero {k : Nat} (h : cantorLeft k = 0) :
    cantorRight (k + 1) = 0 := by
  simp only [cantorLeft, cantorRight, cantorUnpair] at h ⊢
  simp only [h, ↓reduceIte]

public theorem cantorRight_succ_of_eq_succ {k a : Nat} (h : cantorLeft k = a + 1) :
    cantorRight (k + 1) = cantorRight k + 1 := by
  simp only [cantorLeft, cantorRight, cantorUnpair] at h ⊢
  simp only [h, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]

/-- Round-trip law `⟨left k, right k⟩ = k`. -/
@[simp]
public theorem cantorPair_cantorLeft_cantorRight (k : Nat) :
    cantorPair (cantorLeft k) (cantorRight k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : cantorLeft k with
    | zero =>
      rw [cantorLeft_succ_of_eq_zero h, cantorRight_succ_of_eq_zero h, cantorPair_succ_zero]
      rw [h] at ih
      omega
    | succ a =>
      rw [cantorLeft_succ_of_eq_succ h, cantorRight_succ_of_eq_succ h, cantorPair_succ_right]
      rw [h] at ih
      omega

private theorem cantorUnpair_cantorPair_aux (d : Nat) :
    ∀ a b : Nat, a + b = d → cantorUnpair (cantorPair a b) = (a, b) := by
  induction d with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ d ih =>
    intro a b h
    induction b generalizing a with
    | zero =>
      have ha : a = d + 1 := by omega
      subst ha
      rw [cantorPair_succ_zero]
      have hprev := ih 0 d (by omega)
      simp only [cantorUnpair, hprev, ↓reduceIte]
    | succ b ihb =>
      rw [cantorPair_succ_right]
      have hprev := ihb (a + 1) (by omega)
      simp only [cantorUnpair, hprev, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]

/-- Unpairing reverses `cantorPair`. -/
@[simp]
public theorem cantorUnpair_cantorPair (a b : Nat) : cantorUnpair (cantorPair a b) = (a, b) :=
  cantorUnpair_cantorPair_aux (a + b) a b rfl

/-- Left projection recovers the first component of a Cantor pair. -/
@[simp]
public theorem cantorLeft_cantorPair (a b : Nat) : cantorLeft (cantorPair a b) = a := by
  simp only [cantorLeft, cantorUnpair_cantorPair]

/-- Right projection recovers the second component of a Cantor pair. -/
@[simp]
public theorem cantorRight_cantorPair (a b : Nat) : cantorRight (cantorPair a b) = b := by
  simp only [cantorRight, cantorUnpair_cantorPair]

/-- Injectivity of `cantorPair`. -/
public theorem cantorPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg cantorLeft h
  have h2 := congrArg cantorRight h
  simp only [cantorLeft_cantorPair, cantorRight_cantorPair] at h1 h2
  exact ⟨h1, h2⟩

/-- Cantor pair dominates the sum of its components. -/
public theorem add_le_cantorPair (a b : Nat) : a + b ≤ cantorPair a b := by
  unfold cantorPair
  have h := le_tri (a + b)
  omega

/-- First component is bounded by its Cantor pair. -/
public theorem left_le_cantorPair (a b : Nat) : a ≤ cantorPair a b := by
  have h := add_le_cantorPair a b
  omega

/-- Second component is bounded by its Cantor pair. -/
public theorem right_le_cantorPair (a b : Nat) : b ≤ cantorPair a b := by
  have h := add_le_cantorPair a b
  omega

/-- Nonzero tagged-node code `⟨tag, body⟩ + 1` used for AST constructors. -/
public def tagCode (tag body : Nat) : Nat := cantorPair tag body + 1

public theorem tagCode_eq (tag body : Nat) : tagCode tag body = cantorPair tag body + 1 := by rfl

public theorem tagCode_pos (tag body : Nat) : 0 < tagCode tag body :=
  Nat.succ_pos _

public theorem tagCode_ne_zero (tag body : Nat) : tagCode tag body ≠ 0 :=
  Nat.succ_ne_zero _

public theorem tagCode_inj {t₁ b₁ t₂ b₂ : Nat} (h : tagCode t₁ b₁ = tagCode t₂ b₂) :
    t₁ = t₂ ∧ b₁ = b₂ :=
  cantorPair_inj (Nat.succ.inj h)

public theorem add_lt_tagCode (tag body : Nat) : tag + body < tagCode tag body := by
  unfold tagCode
  have h := add_le_cantorPair tag body
  omega

public theorem body_lt_tagCode (tag body : Nat) : body < tagCode tag body := by
  have h := add_lt_tagCode tag body
  omega

/-- Code of the empty list. -/
public def nilCode : Nat := 0

public theorem nilCode_eq : nilCode = 0 := by rfl

/-- Code of a list cons cell `h :: t`. -/
public def consCode (h t : Nat) : Nat := cantorPair h t + 1

public theorem consCode_eq (h t : Nat) : consCode h t = cantorPair h t + 1 := by rfl

public theorem consCode_ne_zero (h t : Nat) : consCode h t ≠ 0 :=
  Nat.succ_ne_zero _

public theorem consCode_inj {h₁ t₁ h₂ t₂ : Nat} (h : consCode h₁ t₁ = consCode h₂ t₂) :
    h₁ = h₂ ∧ t₁ = t₂ :=
  cantorPair_inj (Nat.succ.inj h)

/-- Encode a `List Nat` as a natural number using `nilCode` and `consCode`. -/
public def encodeList : List Nat → Nat
  | [] => nilCode
  | h :: t => consCode h (encodeList t)

@[simp]
public theorem encodeList_nil : encodeList [] = 0 := by rfl

@[simp]
public theorem encodeList_cons (h : Nat) (t : List Nat) :
    encodeList (h :: t) = consCode h (encodeList t) := by rfl

public theorem encodeList_injective : ∀ {l₁ l₂ : List Nat}, encodeList l₁ = encodeList l₂ →
    l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => exact absurd h.symm (consCode_ne_zero _ _)
  | cons a t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => exact absurd h (consCode_ne_zero _ _)
    | cons b t₂ =>
      obtain ⟨rfl, ht⟩ := consCode_inj h
      rw [ih ht]

/-- Base-3 floor logarithm `⌊log₃ p⌋` (`0` for `p < 3`), giving the ternary program length
`|p|` of `arXiv:2606.12462`, Section 7.1. -/
public def progLen (p : Nat) : Nat :=
  if p < 3 then 0 else progLen (p / 3) + 1

/-- Exact characterization `|p| ≤ n ↔ p < 3 ^ (n + 1)` (`arXiv:2606.12462`, §7.1). -/
public theorem progLen_le_iff (p n : Nat) : progLen p ≤ n ↔ p < 3 ^ (n + 1) := by
  induction n generalizing p with
  | zero =>
    unfold progLen
    by_cases h : p < 3
    · simp only [h, ↓reduceIte, Nat.zero_add, Nat.pow_one]
      exact ⟨fun _ ↦ trivial, fun _ ↦ Nat.le_refl 0⟩
    · simp only [h, ↓reduceIte, Nat.zero_add, Nat.pow_one]
      constructor
      · intro hle
        exact False.elim (Nat.not_succ_le_zero _ hle)
      · intro hlt
        exact False.elim hlt
  | succ n ih =>
    unfold progLen
    by_cases h : p < 3
    · simp only [h, ↓reduceIte]
      have hpow : 3 ≤ 3 ^ (n + 2) := by
        have h1 : 1 ≤ 3 ^ (n + 1) := Nat.pow_pos (by omega)
        rw [Nat.pow_succ]
        omega
      exact ⟨fun _ ↦ Nat.lt_of_lt_of_le h hpow, fun _ ↦ Nat.zero_le _⟩
    · simp only [h, ↓reduceIte]
      have hsub : progLen (p / 3) + 1 ≤ n + 1 ↔ progLen (p / 3) ≤ n := by omega
      rw [hsub, ih (p / 3), Nat.pow_succ]
      omega

/-- Ternary encoding of a trit list (digits in `{0, 1, 2}` representing alphabet `{1, 2, 3}`)
with a leading sentinel `1` at the most significant digit, so `tritsToNat l < 3 ^ (l.length +
  1)`. -/
public def tritsToNat : List Nat → Nat
  | [] => 1
  | d :: ds => d + 3 * tritsToNat ds

@[simp]
public theorem tritsToNat_nil : tritsToNat [] = 1 := by rfl

@[simp]
public theorem tritsToNat_cons (d : Nat) (ds : List Nat) :
    tritsToNat (d :: ds) = d + 3 * tritsToNat ds := by rfl

public theorem tritsToNat_pos (ds : List Nat) : 1 ≤ tritsToNat ds := by
  induction ds with
  | nil => exact Nat.le_refl 1
  | cons d ds ih =>
    rw [tritsToNat_cons]
    omega

public theorem tritsToNat_gt_one {d : Nat} {ds : List Nat} : 1 < tritsToNat (d :: ds) := by
  have h := tritsToNat_pos ds
  rw [tritsToNat_cons]
  omega

/-- If every digit is `< 3`, then `tritsToNat ds < 2 * 3 ^ ds.length`. -/
public theorem tritsToNat_lt_two_mul_pow {ds : List Nat} (h : ∀ d ∈ ds, d < 3) :
    tritsToNat ds < 2 * 3 ^ ds.length := by
  induction ds with
  | nil => simp only [tritsToNat_nil, List.length_nil, Nat.pow_zero, Nat.mul_one]; omega
  | cons d ds ih =>
    have hd : d < 3 := h d (List.mem_cons_self ..)
    have hds : ∀ x ∈ ds, x < 3 := fun x hx ↦ h x (List.mem_cons_of_mem d hx)
    have ih' := ih hds
    simp only [tritsToNat_cons, List.length_cons, Nat.pow_succ]
    omega

public theorem tritsToNat_lt_pow_succ {ds : List Nat} (h : ∀ d ∈ ds, d < 3) :
    tritsToNat ds < 3 ^ (ds.length + 1) := by
  have h1 := tritsToNat_lt_two_mul_pow h
  rw [Nat.pow_succ]
  omega

public theorem progLen_tritsToNat_le {ds : List Nat} (h : ∀ d ∈ ds, d < 3) :
    progLen (tritsToNat ds) ≤ ds.length :=
  (progLen_le_iff _ _).mpr (tritsToNat_lt_pow_succ h)

/-- Finite pigeonhole principle on `Nat`: any map from `{0, ..., N}` into `{0, ..., N - 1}`
collides on two distinct inputs. -/
public theorem pigeonhole_nat (N : Nat) :
    ∀ f : Nat → Nat, (∀ d, d ≤ N → f d < N) → ∃ i j, i ≤ N ∧ j ≤ N ∧ i ≠ j ∧ f i = f j := by
  induction N with
  | zero =>
    intro f hf
    have h0 := hf 0 (Nat.le_refl 0)
    omega
  | succ N ih =>
    intro f hf
    by_cases hhit : ∃ i, i ≤ N ∧ f i = f (N + 1)
    · obtain ⟨i, hi, heq⟩ := hhit
      exact ⟨i, N + 1, Nat.le_succ_of_le hi, Nat.le_refl _, by omega, heq⟩
    · have hne : ∀ i, i ≤ N → f i ≠ f (N + 1) := by
        intro i hi heq
        exact hhit ⟨i, hi, heq⟩
      let g : Nat → Nat := fun d ↦
        if f d < f (N + 1) then f d else f d - 1
      have hg : ∀ d, d ≤ N → g d < N := by
        intro d hd
        have hfd : f d < N + 1 := hf d (Nat.le_succ_of_le hd)
        have hfn : f (N + 1) < N + 1 := hf (N + 1) (Nat.le_refl _)
        have hne_d := hne d hd
        simp only [g]
        split <;> omega
      obtain ⟨i, j, hi, hj, hij, hge⟩ := ih g hg
      have hne_i := hne i hi
      have hne_j := hne j hj
      have hfeq : f i = f j := by
        simp only [g] at hge
        split at hge <;> split at hge <;> omega
      exact ⟨i, j, Nat.le_succ_of_le hi, Nat.le_succ_of_le hj, hij, hfeq⟩

end Papers.arxiv_2606_12462
