module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Soumya Nalli, Karthikeya Polisetty,
   Jayalal Sarma, "On Condensation of Block Sensitivity, Certificate Complexity and the
   $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity", arXiv:2602.01042,
   https://arxiv.org/abs/2602.01042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01042.TribesZeroDepth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# The Cheat Sheet Function $(\mathsf{TRIBES}_n)_{CS}$ and Its Zero-Depth Lower Bound

This module defines the cheat sheet function $(\mathsf{TRIBES}_n)_{CS}$ from Section 4 of
`arXiv:2602.01042` (`mainv2.tex:382-400`), proves its unrestricted decision-tree upper bound
$\mathsf{D}((\mathsf{TRIBES}_n)_{CS}) \le c n^2 + 2 c n \lceil \log_2 n \rceil$, and proves
Theorem 4.2 ($\mathsf{D}_0((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$, hence
$\mathsf{D}_\wedge((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$).

## Main definitions

* `Papers.arxiv_2602_01042.decodeNat`, `encodeNat`: `b`-bit unsigned binary encoding.
* `Papers.arxiv_2602_01042.CheatSheetIdx`: input and cheat-sheet coordinate index type for
  $(\mathsf{TRIBES}_n)_{CS}$ with `c` copies of $\mathsf{TRIBES}_n$ and `2 ^ c` cheat-sheet cells.
* `Papers.arxiv_2602_01042.ValidCopyCert`, `ValidCell`, `tribesCheatSheet`: certificate
  verification and the cheat sheet function $(\mathsf{TRIBES}_n)_{CS}$.

## Main results

* `Papers.arxiv_2602_01042.zeroComplexity_tribesCheatSheet_ge`: Theorem 4.2,
  $\mathsf{D}_0((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$ for $n \ge 2$, $c \ge 1$, $n^2 < 2^c$.
* `Papers.arxiv_2602_01042.andComplexity_tribesCheatSheet_ge`:
  $\mathsf{D}_\wedge((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$.
* `Papers.arxiv_2602_01042.decisionTree_complexity_tribesCheatSheet_le`:
  $\mathsf{D}((\mathsf{TRIBES}_n)_{CS}) \le c n^2 + c (2 \lceil \log_2 n \rceil n)$.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.DecisionTree Finset

/-! ## Binary Encoding of Coordinates -/

/-- Decode a `b`-bit little-endian Boolean vector into a natural number `< 2 ^ b`. -/
@[expose] def decodeNat (b : ℕ) (bits : Fin b → Bool) : ℕ :=
  ∑ k : Fin b, if bits k then 2 ^ k.val else 0

/-- Encode a natural number into `b` little-endian bits. -/
@[expose] def encodeNat (b : ℕ) (v : ℕ) : Fin b → Bool :=
  fun k ↦ decide ((v / 2 ^ k.val) % 2 = 1)

/-- Decoding `encodeNat b v` recovers `v` whenever `v < 2 ^ b`. -/
theorem decodeNat_encodeNat : ∀ {b v : ℕ}, v < 2 ^ b → decodeNat b (encodeNat b v) = v := by
  intro b
  induction b with
  | zero =>
    intro v hv
    simp only [pow_zero] at hv
    simp [decodeNat]
    omega
  | succ b ih =>
    intro v hv
    rw [decodeNat, Fin.sum_univ_castSucc]
    have hlo : v % 2 ^ b < 2 ^ b := Nat.mod_lt v (Nat.two_pow_pos b)
    have hhi : v / 2 ^ b < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)]
      simpa [pow_succ, mul_comm] using hv
    have hsum : ∑ k : Fin b, (if encodeNat (b + 1) v k.castSucc then 2 ^ k.castSucc.val else 0) =
        decodeNat b (encodeNat b (v % 2 ^ b)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : 2 ^ k.val ∣ 2 ^ b := Nat.pow_dvd_pow 2 k.isLt.le
      have hmod : (v % 2 ^ b) / 2 ^ k.val % 2 = (v / 2 ^ k.val) % 2 := by
        obtain ⟨q, hq⟩ := hpow
        have hq_even : 2 ∣ q := by
          have hpow1 : 2 ^ (k.val + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 k.isLt
          obtain ⟨r, hr⟩ := hpow1
          have : 2 ^ k.val * (2 * r) = 2 ^ k.val * q := by
            rw [← mul_assoc, ← pow_succ, ← hr, hq]
          exact ⟨r, (Nat.mul_left_cancel (Nat.two_pow_pos k.val) this).symm⟩
        obtain ⟨m, rfl⟩ := hq_even
        have hdiv : v = v % 2 ^ b + (2 ^ k.val * (2 * m)) * (v / 2 ^ b) := by
          rw [← hq]
          exact (Nat.mod_add_div v (2 ^ b)).symm
        have hstep : v / 2 ^ k.val = (v % 2 ^ b) / 2 ^ k.val + 2 * (m * (v / 2 ^ b)) := by
          conv_lhs => rw [hdiv]
          rw [show (2 ^ k.val * (2 * m)) * (v / 2 ^ b) =
            2 ^ k.val * (2 * (m * (v / 2 ^ b))) by ring]
          exact Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.val)
        rw [hstep, Nat.add_mul_mod_self_left]
      simp [encodeNat, hmod]
    rw [hsum, ih hlo]
    simp only [encodeNat, Fin.val_last]
    have hdiv_mod := Nat.mod_add_div v (2 ^ b)
    have h01 : v / 2 ^ b = 0 ∨ v / 2 ^ b = 1 := by
      cases hvq : v / 2 ^ b with
      | zero => exact Or.inl rfl
      | succ k =>
        rw [hvq] at hhi
        exact Or.inr (by omega)
    rcases h01 with h0 | h1
    · simp only [h0, Nat.zero_mod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte,
        add_zero]
      rw [h0, mul_zero, add_zero] at hdiv_mod
      exact hdiv_mod
    · simp only [h1, Nat.one_mod, decide_true, ↓reduceIte]
      rw [h1, mul_one] at hdiv_mod
      exact hdiv_mod

/-! ## Definition of $(\mathsf{TRIBES}_n)_{CS}$ -/

/-- Input coordinates of $(\mathsf{TRIBES}_n)_{CS}$: `c` copies of `Fin n × Fin n`. -/
abbrev InIdx (n c : ℕ) : Type := Fin c × Fin n × Fin n

/-- Cheat-sheet table coordinates of $(\mathsf{TRIBES}_n)_{CS}$: for each cell `ℓ : Fin c → Bool`,
each copy `a : Fin c`, each certificate slot `s : Fin n`, a flag `isCol : Bool` selecting row
(`false`) vs. column (`true`), and bit index `k : Fin (Nat.clog 2 n)`. -/
abbrev CsIdx (n c : ℕ) : Type :=
  (Fin c → Bool) × Fin c × Fin n × Bool × Fin (Nat.clog 2 n)

/-- Full coordinate type of $(\mathsf{TRIBES}_n)_{CS}$. -/
abbrev CheatSheetIdx (n c : ℕ) : Type := InIdx n c ⊕ CsIdx n c

/-- Extract the `a`-th $\mathsf{TRIBES}_n$ input copy from an assignment to `CheatSheetIdx n c`. -/
@[expose] def csInputCopy {n c : ℕ} (z : CheatSheetIdx n c → Bool) (a : Fin c) :
    BitString (n * n) :=
  fun idx ↦ z (Sum.inl (a, (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))

/-- Decoded row index stored in slot `s` of copy `a` in cheat-sheet cell `ℓ`. -/
@[expose] def csSlotRow {n c : ℕ} (z : CheatSheetIdx n c → Bool)
    (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) : ℕ :=
  decodeNat (Nat.clog 2 n) (fun k ↦ z (Sum.inr (ℓ, a, s, false, k)))

/-- Decoded column index stored in slot `s` of copy `a` in cheat-sheet cell `ℓ`. -/
@[expose] def csSlotCol {n c : ℕ} (z : CheatSheetIdx n c → Bool)
    (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) : ℕ :=
  decodeNat (Nat.clog 2 n) (fun k ↦ z (Sum.inr (ℓ, a, s, true, k)))

/-- Validity of the certificate stored in cell `ℓ` for copy `a`:
- if `ℓ a = true`, slot `s` must encode `(s, j_s)` with `j_s < n` and `x^{(a)}[s, j_s] = true`;
- if `ℓ a = false`, there must be a row `i` such that slot `s` encodes `(i, s)` for every `s`,
  and `x^{(a)}[i, j] = false` for every `j`. -/
@[expose] def ValidCopyCert (n : ℕ) {c : ℕ} (z : CheatSheetIdx n c → Bool)
    (ℓ : Fin c → Bool) (a : Fin c) : Prop :=
  if ℓ a = true then
    ∀ s : Fin n, csSlotRow z ℓ a s = s.val ∧
      ∃ hj : csSlotCol z ℓ a s < n, z (Sum.inl (a, s, ⟨csSlotCol z ℓ a s, hj⟩)) = true
  else
    ∃ i : Fin n,
      (∀ s : Fin n, csSlotRow z ℓ a s = i.val ∧ csSlotCol z ℓ a s = s.val) ∧
      (∀ j : Fin n, z (Sum.inl (a, i, j)) = false)

/-- Evaluation of `csInputCopy` at a grid index `idx`. -/
theorem csInputCopy_apply {n c : ℕ} (z : CheatSheetIdx n c → Bool) (a : Fin c)
    (idx : Fin (n * n)) :
    csInputCopy z a idx =
      z (Sum.inl (a, (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) := rfl

/-- Congruence for `csSlotRow` when the row-encoding bits agree. -/
theorem csSlotRow_congr {n c : ℕ} {z₁ z₂ : CheatSheetIdx n c → Bool}
    {ℓ : Fin c → Bool} {a : Fin c} {s : Fin n}
    (h : ∀ k : Fin (Nat.clog 2 n),
      z₁ (Sum.inr (ℓ, a, s, false, k)) = z₂ (Sum.inr (ℓ, a, s, false, k))) :
    csSlotRow z₁ ℓ a s = csSlotRow z₂ ℓ a s := by
  simp only [csSlotRow]
  congr 1
  exact funext h

/-- Congruence for `csSlotCol` when the column-encoding bits agree. -/
theorem csSlotCol_congr {n c : ℕ} {z₁ z₂ : CheatSheetIdx n c → Bool}
    {ℓ : Fin c → Bool} {a : Fin c} {s : Fin n}
    (h : ∀ k : Fin (Nat.clog 2 n),
      z₁ (Sum.inr (ℓ, a, s, true, k)) = z₂ (Sum.inr (ℓ, a, s, true, k))) :
    csSlotCol z₁ ℓ a s = csSlotCol z₂ ℓ a s := by
  simp only [csSlotCol]
  congr 1
  exact funext h

/-- Semantic characterization of `ValidCopyCert` when `ℓ a = true`. -/
theorem validCopyCert_true_iff {n c : ℕ} {z : CheatSheetIdx n c → Bool}
    {ℓ : Fin c → Bool} {a : Fin c} (h : ℓ a = true) :
    ValidCopyCert n z ℓ a ↔
      ∀ s : Fin n, csSlotRow z ℓ a s = s.val ∧
        ∃ hj : csSlotCol z ℓ a s < n, z (Sum.inl (a, s, ⟨csSlotCol z ℓ a s, hj⟩)) = true := by
  simp only [ValidCopyCert, h, ↓reduceIte]

/-- Semantic characterization of `ValidCopyCert` when `ℓ a = false`. -/
theorem validCopyCert_false_iff {n c : ℕ} {z : CheatSheetIdx n c → Bool}
    {ℓ : Fin c → Bool} {a : Fin c} (h : ℓ a = false) :
    ValidCopyCert n z ℓ a ↔
      ∃ i : Fin n,
        (∀ s : Fin n, csSlotRow z ℓ a s = i.val ∧ csSlotCol z ℓ a s = s.val) ∧
        (∀ j : Fin n, z (Sum.inl (a, i, j)) = false) := by
  simp only [ValidCopyCert, h, Bool.false_eq_true, ↓reduceIte]

instance (n : ℕ) {c : ℕ} (z : CheatSheetIdx n c → Bool) (ℓ : Fin c → Bool) (a : Fin c) :
    Decidable (ValidCopyCert n z ℓ a) := by
  unfold ValidCopyCert
  infer_instance

/-- Cell `ℓ` is valid for `z` iff it stores valid certificates for all `c` copies. -/
@[expose] def ValidCell (n c : ℕ) (z : CheatSheetIdx n c → Bool) (ℓ : Fin c → Bool) : Prop :=
  ∀ a : Fin c, ValidCopyCert n z ℓ a

instance (n c : ℕ) (z : CheatSheetIdx n c → Bool) (ℓ : Fin c → Bool) :
    Decidable (ValidCell n c z ℓ) := by
  unfold ValidCell
  infer_instance

/-- The cheat sheet function $(\mathsf{TRIBES}_n)_{CS}$ with `c` copies
(Section 4 of `arXiv:2602.01042`): accepts iff the cell indexed by
$(\mathsf{TRIBES}_n(x^{(1)}), \dots, \mathsf{TRIBES}_n(x^{(c)}))$ contains valid certificates. -/
@[expose] def tribesCheatSheet (n c : ℕ) (z : CheatSheetIdx n c → Bool) : Bool :=
  decide (ValidCell n c z (fun a ↦ tribesAndOr n (csInputCopy z a)))

/-- Soundness: a valid copy certificate forces $\mathsf{TRIBES}_n(x^{(a)}) = \ell_a$. -/
theorem tribesAndOr_eq_of_validCopyCert {n c : ℕ} {z : CheatSheetIdx n c → Bool}
    {ℓ : Fin c → Bool} {a : Fin c} (h : ValidCopyCert n z ℓ a) :
    tribesAndOr n (csInputCopy z a) = ℓ a := by
  unfold ValidCopyCert at h
  cases hℓ : ℓ a with
  | true =>
    simp only [hℓ, ↓reduceIte] at h
    rw [tribesAndOr_eq_true_iff]
    intro s
    obtain ⟨_, hj, hbit⟩ := h s
    refine ⟨⟨csSlotCol z ℓ a s, hj⟩, ?_⟩
    simpa only [csInputCopy, Equiv.symm_apply_apply] using hbit
  | false =>
    simp only [hℓ, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i, _, hzero⟩ := h
    rw [← Bool.not_eq_true, tribesAndOr_eq_true_iff]
    intro hall
    obtain ⟨j, hj⟩ := hall i
    simp only [csInputCopy, Equiv.symm_apply_apply] at hj
    rw [hzero j] at hj
    exact Bool.false_ne_true hj

/-- Soundness at cell level: if `ValidCell n c z ℓ`, then `ℓ` MUST be the true index vector. -/
theorem eq_index_of_validCell {n c : ℕ} {z : CheatSheetIdx n c → Bool} {ℓ : Fin c → Bool}
    (h : ValidCell n c z ℓ) : (fun a ↦ tribesAndOr n (csInputCopy z a)) = ℓ :=
  funext fun a ↦ tribesAndOr_eq_of_validCopyCert (h a)

/-- `tribesCheatSheet n c z = true` iff SOME cell `ℓ` satisfies `ValidCell n c z ℓ`. -/
theorem tribesCheatSheet_eq_true_iff {n c : ℕ} {z : CheatSheetIdx n c → Bool} :
    tribesCheatSheet n c z = true ↔ ∃ ℓ : Fin c → Bool, ValidCell n c z ℓ := by
  simp only [tribesCheatSheet, decide_eq_true_iff]
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨ℓ, hℓ⟩
    rwa [eq_index_of_validCell hℓ]

/-- Given any input part `x` and letting `ℓ = (TRIBES_n(x_a))_a`, we can modify only cell `ℓ`
to obtain a valid assignment (making `tribesCheatSheet = true`). -/
theorem exists_valid_cell_fill {n c : ℕ} (x : CheatSheetIdx n c → Bool) :
    let ℓ := fun a ↦ tribesAndOr n (csInputCopy x a)
    ∃ z : CheatSheetIdx n c → Bool,
      (∀ p : InIdx n c, z (Sum.inl p) = x (Sum.inl p)) ∧
      (∀ ℓ' : Fin c → Bool, ℓ' ≠ ℓ → ∀ a s isCol k,
        z (Sum.inr (ℓ', a, s, isCol, k)) = x (Sum.inr (ℓ', a, s, isCol, k))) ∧
      tribesCheatSheet n c z = true := by
  classical
  intro ℓ
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  -- For each copy `a`, pick either a witness column per row (if `ℓ a = true`) or a witness
  -- all-`false` row (if `ℓ a = false`).
  have h1 : ∀ a : Fin c, ℓ a = true → ∀ s : Fin n, ∃ j : Fin n, x (Sum.inl (a, s, j)) = true := by
    intro a ha s
    obtain ⟨j, hj⟩ := tribesAndOr_eq_true_iff.mp ha s
    exact ⟨j, by simpa only [csInputCopy, Equiv.symm_apply_apply] using hj⟩
  have h0 : ∀ a : Fin c, ℓ a = false → ∃ i : Fin n, ∀ j : Fin n, x (Sum.inl (a, i, j)) = false := by
    intro a ha
    rw [← Bool.not_eq_true, tribesAndOr_eq_true_iff] at ha
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    refine ⟨i, fun j ↦ ?_⟩
    cases hx : x (Sum.inl (a, i, j))
    · rfl
    · exfalso
      have := hi j
      simp only [csInputCopy, Equiv.symm_apply_apply, hx] at this
      exact this rfl
  let z : CheatSheetIdx n c → Bool := fun idx ↦
    match idx with
    | Sum.inl p => x (Sum.inl p)
    | Sum.inr (ℓ', a, s, isCol, k) =>
      if ℓ' = ℓ then
        if ha : ℓ a = true then
          if isCol then encodeNat (Nat.clog 2 n) (h1 a ha s).choose.val k
          else encodeNat (Nat.clog 2 n) s.val k
        else
          have haf : ℓ a = false := by
            cases hv : ℓ a <;> simp_all
          if isCol then encodeNat (Nat.clog 2 n) s.val k
          else encodeNat (Nat.clog 2 n) (h0 a haf).choose.val k
      else x (Sum.inr (ℓ', a, s, isCol, k))
  refine ⟨z, fun _ ↦ rfl, fun ℓ' hne a s isCol k ↦ by simp [z, hne], ?_⟩
  rw [tribesCheatSheet_eq_true_iff]
  refine ⟨ℓ, fun a ↦ ?_⟩
  unfold ValidCopyCert
  cases ha : ℓ a with
  | true =>
    simp only [↓reduceIte]
    intro s
    have hrow : csSlotRow z ℓ a s = s.val := by
      have hbits : (fun k ↦ z (Sum.inr (ℓ, a, s, false, k))) = encodeNat (Nat.clog 2 n) s.val := by
        funext k; simp [z, ha]
      rw [csSlotRow, hbits]
      exact decodeNat_encodeNat (lt_of_lt_of_le s.isLt hpow)
    have hcol : csSlotCol z ℓ a s = (h1 a ha s).choose.val := by
      have hbits : (fun k ↦ z (Sum.inr (ℓ, a, s, true, k))) =
          encodeNat (Nat.clog 2 n) (h1 a ha s).choose.val := by
        funext k; simp [z, ha]
      rw [csSlotCol, hbits]
      exact decodeNat_encodeNat (lt_of_lt_of_le (h1 a ha s).choose.isLt hpow)
    refine ⟨hrow, hcol.symm ▸ (h1 a ha s).choose.isLt, ?_⟩
    have hfin : (⟨csSlotCol z ℓ a s, hcol.symm ▸ (h1 a ha s).choose.isLt⟩ : Fin n) =
        (h1 a ha s).choose := Fin.ext hcol
    rw [hfin]
    exact (h1 a ha s).choose_spec
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨(h0 a ha).choose, fun s ↦ ⟨?_, ?_⟩, (h0 a ha).choose_spec⟩
    · have hbits : (fun k ↦ z (Sum.inr (ℓ, a, s, false, k))) =
          encodeNat (Nat.clog 2 n) (h0 a ha).choose.val := by
        funext k; simp [z, ha]
      rw [csSlotRow, hbits]
      exact decodeNat_encodeNat (lt_of_lt_of_le (h0 a ha).choose.isLt hpow)
    · have hbits : (fun k ↦ z (Sum.inr (ℓ, a, s, true, k))) =
          encodeNat (Nat.clog 2 n) s.val := by
        funext k; simp [z, ha]
      rw [csSlotCol, hbits]
      exact decodeNat_encodeNat (lt_of_lt_of_le s.isLt hpow)

/-- Given any input part `x` (`n ≥ 2`, `c ≥ 1`), modifying only cell `ℓ = (TRIBES_n(x_a))_a`
can always make `tribesCheatSheet = false`. -/
theorem exists_invalid_cell_fill {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (x : CheatSheetIdx n c → Bool) :
    let ℓ := fun a ↦ tribesAndOr n (csInputCopy x a)
    ∃ z : CheatSheetIdx n c → Bool,
      (∀ p : InIdx n c, z (Sum.inl p) = x (Sum.inl p)) ∧
      (∀ ℓ' : Fin c → Bool, ℓ' ≠ ℓ → ∀ a s isCol k,
        z (Sum.inr (ℓ', a, s, isCol, k)) = x (Sum.inr (ℓ', a, s, isCol, k))) ∧
      tribesCheatSheet n c z = false := by
  intro ℓ
  have hpow : 1 < 2 ^ Nat.clog 2 n := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by decide) n)
  let z : CheatSheetIdx n c → Bool := fun idx ↦
    match idx with
    | Sum.inl p => x (Sum.inl p)
    | Sum.inr (ℓ', a, s, isCol, k) =>
      if ℓ' = ℓ then encodeNat (Nat.clog 2 n) 1 k else x (Sum.inr (ℓ', a, s, isCol, k))
  refine ⟨z, fun _ ↦ rfl, fun ℓ' hne a s isCol k ↦ by simp [z, hne], ?_⟩
  rw [← Bool.not_eq_true, tribesCheatSheet_eq_true_iff]
  rintro ⟨ℓ', hℓ'⟩
  have hidx_eq : ℓ' = ℓ := by
    rw [← eq_index_of_validCell hℓ']
    funext a
    rfl
  subst hidx_eq
  have hcopy := hℓ' ⟨0, hc⟩
  unfold ValidCopyCert at hcopy
  have hrow0 : csSlotRow z ℓ ⟨0, hc⟩ ⟨0, by omega⟩ = 1 := by
    have hbits : (fun k ↦ z (Sum.inr (ℓ, ⟨0, hc⟩, ⟨0, by omega⟩, false, k))) =
        encodeNat (Nat.clog 2 n) 1 := by funext k; simp [z]
    rw [csSlotRow, hbits]
    exact decodeNat_encodeNat hpow
  have hcol0 : csSlotCol z ℓ ⟨0, hc⟩ ⟨0, by omega⟩ = 1 := by
    have hbits : (fun k ↦ z (Sum.inr (ℓ, ⟨0, hc⟩, ⟨0, by omega⟩, true, k))) =
        encodeNat (Nat.clog 2 n) 1 := by funext k; simp [z]
    rw [csSlotCol, hbits]
    exact decodeNat_encodeNat hpow
  cases hval : ℓ ⟨0, hc⟩ with
  | true =>
    simp only [hval, ↓reduceIte] at hcopy
    have := (hcopy ⟨0, by omega⟩).1
    rw [hrow0] at this
    simp at this
  | false =>
    simp only [hval, Bool.false_eq_true, ↓reduceIte] at hcopy
    obtain ⟨i, hi, _⟩ := hcopy
    have := (hi ⟨0, by omega⟩).2
    rw [hcol0] at this
    simp at this

/-! ## Unrestricted Decision Tree Upper Bound for $(\mathsf{TRIBES}_n)_{CS}$ -/

/-- Querying all `c * n ^ 2` input bits and then all `c * (2 * ⌈log₂ n⌉ * n)` bits of the indexed
cheat-sheet cell computes $(\mathsf{TRIBES}_n)_{CS}$. -/
theorem decisionTree_complexity_tribesCheatSheet_le (n c : ℕ) :
    DecisionTree.complexity (tribesCheatSheet n c) ≤
      c * n ^ 2 + c * (2 * Nat.clog 2 n * n) := by
  classical
  let inList : List (CheatSheetIdx n c) :=
    (Finset.univ.image (Sum.inl : InIdx n c → CheatSheetIdx n c)).toList
  have hinLen : inList.length = c * n ^ 2 := by
    rw [Finset.length_toList, Finset.card_image_of_injective _ Sum.inl_injective,
      card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sq]
  let cellFinset (ℓ : Fin c → Bool) : Finset (CheatSheetIdx n c) :=
    (Finset.univ (α := Fin c × Fin n × Bool × Fin (Nat.clog 2 n))).image
      fun p ↦ Sum.inr (ℓ, p.1, p.2.1, p.2.2.1, p.2.2.2)
  have hcellCard (ℓ : Fin c → Bool) : (cellFinset ℓ).card = c * (2 * Nat.clog 2 n * n) := by
    rw [Finset.card_image_of_injective _ (by
      intro a b h
      have h' := Sum.inr.inj h
      cases a; cases b
      simp_all)]
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  let stage2 (a : CheatSheetIdx n c → Bool) : DecisionTree (CheatSheetIdx n c) Bool :=
    let ℓ := fun i ↦ tribesAndOr n (csInputCopy a i)
    DecisionTree.queryAll (tribesCheatSheet n c) (cellFinset ℓ).toList a
  let t : DecisionTree (CheatSheetIdx n c) Bool :=
    DecisionTree.graft inList stage2 (fun _ ↦ false)
  have ht_comp : t.Computes (tribesCheatSheet n c) := by
    intro z
    dsimp only [t]
    rw [DecisionTree.eval_graft]
    dsimp only [stage2]
    rw [DecisionTree.eval_queryAll]
    let a : CheatSheetIdx n c → Bool := fun idx ↦ if idx ∈ inList then z idx else false
    have ha_inl : ∀ p : InIdx n c, a (Sum.inl p) = z (Sum.inl p) := fun p ↦ by
      have hmem : Sum.inl p ∈ inList := by
        rw [Finset.mem_toList]
        exact mem_image.mpr ⟨p, mem_univ _, rfl⟩
      simp only [a, hmem, ↓reduceIte]
    have hcopy : ∀ i : Fin c, csInputCopy a i = csInputCopy z i := fun i ↦ by
      funext idx; exact ha_inl _
    let ℓ := fun i ↦ tribesAndOr n (csInputCopy a i)
    let z' : CheatSheetIdx n c → Bool :=
      fun idx ↦ if idx ∈ (cellFinset ℓ).toList then z idx else a idx
    suffices hres : tribesCheatSheet n c z' = tribesCheatSheet n c z by
      rw [← hres]
      congr 1
      funext j
      dsimp only [z', ℓ, a]
      refine ite_congr ?_ (fun _ ↦ rfl) (fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
      congr 3
      funext i
      congr 2
      funext k
      exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hz'_inl : ∀ p : InIdx n c, z' (Sum.inl p) = z (Sum.inl p) := fun p ↦ by
      have hnot : Sum.inl p ∉ (cellFinset ℓ).toList := by
        rw [Finset.mem_toList]
        intro hmem
        obtain ⟨_, _, h⟩ := mem_image.mp hmem
        exact Sum.inr_ne_inl h
      simp only [z', hnot, ↓reduceIte, ha_inl]
    have hz'_cell : ∀ i s isCol k,
        z' (Sum.inr (ℓ, i, s, isCol, k)) = z (Sum.inr (ℓ, i, s, isCol, k)) := fun i s isCol k ↦ by
      have hmem : Sum.inr (ℓ, i, s, isCol, k) ∈ (cellFinset ℓ).toList := by
        rw [Finset.mem_toList]
        exact mem_image.mpr ⟨(i, s, isCol, k), mem_univ _, rfl⟩
      simp only [z', hmem, ↓reduceIte]
    have hidx_eq : (fun i ↦ tribesAndOr n (csInputCopy z' i)) = ℓ := by
      funext i
      have : csInputCopy z' i = csInputCopy a i := by
        funext idx; rw [csInputCopy, hz'_inl, ← ha_inl]; rfl
      rw [this]
    have hidx_z : (fun i ↦ tribesAndOr n (csInputCopy z i)) = ℓ := by
      funext i; simp only [ℓ, hcopy]
    rw [tribesCheatSheet, tribesCheatSheet, hidx_eq, hidx_z]
    congr 1
    apply propext
    refine forall_congr' fun i ↦ ?_
    unfold ValidCopyCert
    have hrow (s : Fin n) : csSlotRow z' ℓ i s = csSlotRow z ℓ i s := by
      simp only [csSlotRow]; congr 1; funext k; exact hz'_cell i s false k
    have hcol (s : Fin n) : csSlotCol z' ℓ i s = csSlotCol z ℓ i s := by
      simp only [csSlotCol]; congr 1; funext k; exact hz'_cell i s true k
    cases hℓi : ℓ i with
    | true =>
      simp only [↓reduceIte, hrow, hcol, hz'_inl]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hrow, hcol, hz'_inl]
  have hdepth : t.depth ≤ c * n ^ 2 + c * (2 * Nat.clog 2 n * n) := by
    have h1 := DecisionTree.depth_graft_le inList stage2 (fun _ ↦ false)
      (d := c * (2 * Nat.clog 2 n * n)) fun a ↦ by
        exact (DecisionTree.depth_queryAll_le _ _ _).trans_eq
          ((Finset.length_toList _).trans (hcellCard _))
    rwa [hinLen] at h1
  exact (DecisionTree.complexity_le_depth ht_comp).trans hdepth

/-! ## Theorem 4.2: Zero-Depth Lower Bound $\mathsf{D}_0((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$ -/

/-- Extract the restriction on the `a`-th input copy from a partial assignment on
`CheatSheetIdx n c`. -/
@[expose] def csPartialCopy {n c : ℕ} (ρ : PartialAssignment (CheatSheetIdx n c)) (a : Fin c) :
    PartialAssignment (Fin (n * n)) :=
  fun idx ↦ ρ (Sum.inl (a, (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))

/-- Adversary invariant for $(\mathsf{TRIBES}_n)_{CS}$: each input copy obeys `IsTribesAdv` and
every fixed cheat-sheet bit is `some false`. -/
structure IsCheatSheetAdv {n c : ℕ} (ρ : PartialAssignment (CheatSheetIdx n c)) : Prop where
  copy_adv : ∀ a : Fin c, IsTribesAdv (csPartialCopy ρ a)
  cs_no_true : ∀ p : CsIdx n c, ρ (Sum.inr p) ≠ some true

/-- The empty assignment satisfies `IsCheatSheetAdv` for `n ≥ 1`. -/
theorem isCheatSheetAdv_empty {n c : ℕ} (hn : 1 ≤ n) :
    IsCheatSheetAdv (PartialAssignment.empty : PartialAssignment (CheatSheetIdx n c)) where
  copy_adv := fun _ ↦ isTribesAdv_empty hn
  cs_no_true := fun _ h ↦ by simp at h

/-- Key counting inequality for `IsCheatSheetAdv`: every `some true` bit lies in a completely
fixed row of some input copy that has `n - 1` `some false` bits, so
`(n - 1) * trueCount ρ ≤ falseCount ρ`. -/
theorem mul_trueCount_le_falseCount_of_isCheatSheetAdv {n c : ℕ}
    {ρ : PartialAssignment (CheatSheetIdx n c)} (hadv : IsCheatSheetAdv ρ) :
    (n - 1) * trueCount ρ ≤ falseCount ρ := by
  let rowT (a : Fin c) (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ ρ (Sum.inl (a, i, j)) = some true
  let rowF (a : Fin c) (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ ρ (Sum.inl (a, i, j)) = some false
  have hrow_ineq (a : Fin c) (i : Fin n) : (n - 1) * (rowT a i).card ≤ (rowF a i).card := by
    by_cases h0 : (rowT a i).card = 0
    · simp [h0]
    · obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hj₁' : csPartialCopy ρ a (finProdFinEquiv (i, j₁)) = some true := by
        simpa only [rowT, mem_filter, mem_univ, true_and, csPartialCopy,
          Equiv.symm_apply_apply] using hj₁
      have hcard_le1 : (rowT a i).card ≤ 1 := by
        have h := (hadv.copy_adv a).row_at_most_one_true i
        convert h using 2
        ext j
        simp only [rowT, mem_filter, mem_univ, true_and, csPartialCopy, Equiv.symm_apply_apply]
      have hcard1 : (rowT a i).card = 1 := le_antisymm hcard_le1 (Nat.pos_of_ne_zero h0)
      have hno_none : ∀ j : Fin n, ρ (Sum.inl (a, i, j)) ≠ none := fun j hnone ↦ by
        have hnone' : csPartialCopy ρ a (finProdFinEquiv (i, j)) = none := by
          simpa only [csPartialCopy, Equiv.symm_apply_apply] using hnone
        exact (hadv.copy_adv a).row_open_no_true i ⟨j, hnone'⟩ j₁ hj₁'
      have hdisj : Disjoint (rowT a i) (rowF a i) := disjoint_left.mpr fun j h1 h2 ↦ by
        have h1' := (mem_filter.mp h1).2
        have h2' := (mem_filter.mp h2).2
        simp_all
      have hunion : rowT a i ∪ rowF a i = Finset.univ := by
        ext j
        simp only [mem_union, rowT, rowF, mem_filter, mem_univ, true_and, iff_true]
        cases hρ : ρ (Sum.inl (a, i, j)) with
        | none => exact absurd hρ (hno_none j)
        | some v =>
          cases v with
          | true => exact Or.inl rfl
          | false => exact Or.inr rfl
      have hsum := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hsum
      have h01 : (rowT a i).card = 0 ∨ (rowT a i).card = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]; omega
  have hT_eq : trueCount ρ = ∑ p : Fin c × Fin n, (rowT p.1 p.2).card := by
    let T := Finset.univ.filter fun idx : CheatSheetIdx n c ↦ ρ idx = some true
    have hbij : T.card = (Finset.univ.sigma fun p : Fin c × Fin n ↦ rowT p.1 p.2).card := by
      refine Finset.card_bij
        (fun idx hidx ↦ match h : idx with
          | Sum.inl (a, i, j) => ⟨(a, i), j⟩
          | Sum.inr p => absurd (h ▸ (mem_filter.mp hidx).2) (hadv.cs_no_true p)) ?_ ?_ ?_
      · intro idx hidx
        cases idx with
        | inl p =>
          rcases p with ⟨a, i, j⟩
          simpa only [mem_sigma, mem_univ, true_and, rowT, mem_filter] using (mem_filter.mp hidx).2
        | inr p => exact absurd (mem_filter.mp hidx).2 (hadv.cs_no_true p)
      · intro idx₁ h₁ idx₂ h₂ heq
        cases idx₁ with
        | inr p => exact absurd (mem_filter.mp h₁).2 (hadv.cs_no_true p)
        | inl p₁ =>
          cases idx₂ with
          | inr p => exact absurd (mem_filter.mp h₂).2 (hadv.cs_no_true p)
          | inl p₂ =>
            rcases p₁ with ⟨a₁, i₁, j₁⟩
            rcases p₂ with ⟨a₂, i₂, j₂⟩
            simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
            rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
            rfl
      · intro ⟨⟨a, i⟩, j⟩ hmem
        simp only [mem_sigma, mem_univ, true_and, rowT, mem_filter] at hmem
        exact ⟨Sum.inl (a, i, j), mem_filter.mpr ⟨mem_univ _, hmem⟩, rfl⟩
    rw [trueCount_eq_card_filter, hbij, card_sigma]
  have hF_le : ∑ p : Fin c × Fin n, (rowF p.1 p.2).card ≤ falseCount ρ := by
    have hcard_sigma : (Finset.univ.sigma fun p : Fin c × Fin n ↦ rowF p.1 p.2).card ≤
        (Finset.univ.filter fun idx : CheatSheetIdx n c ↦ ρ idx = some false).card := by
      refine Finset.card_le_card_of_injOn
        (fun q : (p : Fin c × Fin n) × Fin n ↦ Sum.inl (q.1.1, q.1.2, q.2)) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, mem_sigma, mem_univ, true_and, rowF, mem_filter] at hq ⊢
        exact hq
      · intro q₁ _ q₂ _ heq
        rcases q₁ with ⟨⟨a₁, i₁⟩, j₁⟩
        rcases q₂ with ⟨⟨a₂, i₂⟩, j₂⟩
        simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rfl
    simpa only [card_sigma, ← falseCount_eq_card_filter] using hcard_sigma
  calc (n - 1) * trueCount ρ = ∑ p : Fin c × Fin n, (n - 1) * (rowT p.1 p.2).card := by
        rw [hT_eq, Finset.mul_sum]
    _ ≤ ∑ p : Fin c × Fin n, (rowF p.1 p.2).card :=
        Finset.sum_le_sum fun p _ ↦ hrow_ineq p.1 p.2
    _ ≤ falseCount ρ := hF_le

/-- If `IsCheatSheetAdv ρ` and `ρ.support.card < n ^ 2 < 2 ^ c` (`n ≥ 2`, `c ≥ 1`), then `ρ`
cannot force `tribesCheatSheet n c`: it has agreeing completions for both `false` and `true`. -/
theorem isCheatSheetAdv_not_forced {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c) (hpow : n ^ 2 < 2 ^ c)
    {ρ : PartialAssignment (CheatSheetIdx n c)} (hadv : IsCheatSheetAdv ρ)
    (hlt : ρ.support.card < n ^ 2) :
    (∃ z₀, ρ.Agrees z₀ ∧ tribesCheatSheet n c z₀ = false) ∧
    (∃ z₁, ρ.Agrees z₁ ∧ tribesCheatSheet n c z₁ = true) := by
  classical
  -- Step 1: Find an untouched cheat-sheet cell `ℓ*` (by pigeonhole since `support.card < 2 ^ c`).
  let touchedCells : Finset (Fin c → Bool) :=
    Finset.univ.filter fun ℓ : Fin c → Bool ↦
      ∃ (a : Fin c) (s : Fin n) (isCol : Bool) (k : Fin (Nat.clog 2 n)),
        (ρ (Sum.inr (ℓ, a, s, isCol, k))).isSome
  have htouched_le : touchedCells.card ≤ ρ.support.card := by
    have hex : ∀ ℓ ∈ touchedCells, ∃ p : CsIdx n c, p.1 = ℓ ∧ Sum.inr p ∈ ρ.support := by
      intro ℓ hℓ
      obtain ⟨a, s, isCol, k, hk⟩ := (mem_filter.mp hℓ).2
      exact ⟨(ℓ, a, s, isCol, k), rfl, PartialAssignment.mem_support.mpr hk⟩
    choose f hf1 hf2 using hex
    by_cases he : touchedCells = ∅
    · simp [he]
    obtain ⟨ℓ₀, hℓ₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
    refine Finset.card_le_card_of_injOn
      (fun ℓ ↦ Sum.inr (if h : ℓ ∈ touchedCells then f ℓ h else f ℓ₀ hℓ₀)) ?_ ?_
    · intro ℓ hℓ
      have hℓ' : ℓ ∈ touchedCells := Finset.mem_coe.mp hℓ
      simp only [Finset.mem_coe, dite_eq_left hℓ']
      exact hf2 ℓ hℓ'
    · intro ℓ₁ h₁ ℓ₂ h₂ heq
      have h₁' : ℓ₁ ∈ touchedCells := Finset.mem_coe.mp h₁
      have h₂' : ℓ₂ ∈ touchedCells := Finset.mem_coe.mp h₂
      simp only [dite_eq_left h₁', dite_eq_left h₂', Sum.inr.injEq] at heq
      have := congrArg Prod.fst heq
      rwa [hf1 ℓ₁ h₁', hf1 ℓ₂ h₂'] at this
  have hex_untouched : ∃ ℓ : Fin c → Bool, ℓ ∉ touchedCells := by
    by_contra hall
    push Not at hall
    have huniv : touchedCells = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard : touchedCells.card = 2 ^ c := by
      rw [huniv, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨ℓ, hℓ_untouched⟩ := hex_untouched
  have hℓ_free : ∀ a s isCol k, ρ (Sum.inr (ℓ, a, s, isCol, k)) = none := by
    intro a s isCol k
    cases hρ : ρ (Sum.inr (ℓ, a, s, isCol, k)) with
    | none => rfl
    | some b =>
      exfalso
      apply hℓ_untouched
      exact mem_filter.mpr ⟨mem_univ _, ⟨a, s, isCol, k, by simp [hρ]⟩⟩
  -- Step 2: Complete each input copy `a` to agree with `csPartialCopy ρ a` and have
  -- `tribesAndOr n = ℓ a`.
  have hcopy_free : ∀ a : Fin c, (csPartialCopy ρ a).free.Nonempty := by
    intro a
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsupp_eq : (csPartialCopy ρ a).support.card = n * n := by
      have hcomp := Finset.card_add_card_compl (csPartialCopy ρ a).free
      rw [PartialAssignment.compl_free, hemp, card_empty, zero_add, Fintype.card_fin] at hcomp
      exact hcomp
    have hle : (csPartialCopy ρ a).support.card ≤ ρ.support.card := by
      refine Finset.card_le_card_of_injOn
        (fun idx : Fin (n * n) ↦
          Sum.inl (a, (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) ?_ ?_
      · intro idx hidx
        simpa only [Finset.mem_coe, PartialAssignment.mem_support, csPartialCopy] using hidx
      · intro i₁ _ i₂ _ heq
        simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
        exact finProdFinEquiv.symm.injective (Prod.ext heq.2.1 heq.2.2)
    have hsq : n ^ 2 = n * n := sq n
    omega
  have hcomp_copy : ∀ a : Fin c,
      ∃ xa : BitString (n * n), (csPartialCopy ρ a).Agrees xa ∧ tribesAndOr n xa = ℓ a :=
    fun a ↦ isTribesAdv_exists_completion (hadv.copy_adv a) (hcopy_free a) (ℓ a)
  choose xa hxa_agrees hxa_val using hcomp_copy
  let base : CheatSheetIdx n c → Bool := fun idx ↦
    match idx with
    | Sum.inl (a, i, j) => xa a (finProdFinEquiv (i, j))
    | Sum.inr p => (ρ (Sum.inr p)).getD false
  have hbase_idx : (fun a ↦ tribesAndOr n (csInputCopy base a)) = ℓ := by
    funext a
    have hcopy_eq : csInputCopy base a = xa a := by
      funext idx
      simp only [csInputCopy, base, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hcopy_eq, hxa_val a]
  have hbase_agrees : ρ.Agrees base := by
    intro idx v hρ
    cases idx with
    | inl p =>
      rcases p with ⟨a, i, j⟩
      have h' : csPartialCopy ρ a (finProdFinEquiv (i, j)) = some v := by
        simpa only [csPartialCopy, Equiv.symm_apply_apply] using hρ
      exact hxa_agrees a (finProdFinEquiv (i, j)) v h'
    | inr p =>
      simp [base, hρ]
  -- Step 3: Fill cell `ℓ` validly for `z₁` and invalidly for `z₀`, keeping all fixed bits intact.
  obtain ⟨z₀, hz₀_in, hz₀_out, hz₀_val⟩ := exists_invalid_cell_fill hn hc base
  obtain ⟨z₁, hz₁_in, hz₁_out, hz₁_val⟩ := exists_valid_cell_fill base
  refine ⟨⟨z₀, ?_, hz₀_val⟩, ⟨z₁, ?_, hz₁_val⟩⟩
  · intro idx v hρ
    cases idx with
    | inl p => rw [hz₀_in p]; exact hbase_agrees (Sum.inl p) v hρ
    | inr p =>
      rcases p with ⟨ℓ', a, s, isCol, k⟩
      by_cases heq : ℓ' = ℓ
      · subst heq
        rw [hℓ_free a s isCol k] at hρ
        simp at hρ
      · rw [hz₀_out ℓ' (by rwa [hbase_idx]) a s isCol k]
        exact hbase_agrees (Sum.inr (ℓ', a, s, isCol, k)) v hρ
  · intro idx v hρ
    cases idx with
    | inl p => rw [hz₁_in p]; exact hbase_agrees (Sum.inl p) v hρ
    | inr p =>
      rcases p with ⟨ℓ', a, s, isCol, k⟩
      by_cases heq : ℓ' = ℓ
      · subst heq
        rw [hℓ_free a s isCol k] at hρ
        simp at hρ
      · rw [hz₁_out ℓ' (by rwa [hbase_idx]) a s isCol k]
        exact hbase_agrees (Sum.inr (ℓ', a, s, isCol, k)) v hρ

/-- Updating `ρ` on a free coordinate according to the cheat-sheet adversary preserves
`IsCheatSheetAdv`. -/
private theorem isCheatSheetAdv_step {n c : ℕ} [DecidableEq (CheatSheetIdx n c)]
    {ρ : PartialAssignment (CheatSheetIdx n c)} (hadv : IsCheatSheetAdv ρ)
    (idx : CheatSheetIdx n c) (hfree : ρ idx = none) :
    ∃ b : Bool, IsCheatSheetAdv (Function.update ρ idx (some b)) := by
  cases idx with
  | inr p =>
    refine ⟨false, ⟨fun a ↦ ?_, fun q hq ↦ ?_⟩⟩
    · have hcopy : csPartialCopy (Function.update ρ (Sum.inr p) (some false)) a =
          csPartialCopy ρ a := by
        funext i
        simp only [csPartialCopy, Function.update_of_ne Sum.inl_ne_inr]
      rw [hcopy]
      exact hadv.copy_adv a
    · by_cases hqp : q = p
      · subst hqp; simp at hq
      · have hne : (Sum.inr q : CheatSheetIdx n c) ≠ Sum.inr p := fun h ↦ hqp (Sum.inr.inj h)
        rw [Function.update_of_ne hne] at hq
        exact hadv.cs_no_true q hq
  | inl p =>
    rcases p with ⟨a₀, i₀, j₀⟩
    let b := tribesAdvReply (csPartialCopy ρ a₀) (finProdFinEquiv (i₀, j₀))
    refine ⟨b, ⟨fun a ↦ ?_, fun q hq ↦ ?_⟩⟩
    · by_cases ha : a = a₀
      · subst ha
        have hcopy : csPartialCopy (Function.update ρ (Sum.inl (a, i₀, j₀)) (some b)) a =
            Function.update (csPartialCopy ρ a) (finProdFinEquiv (i₀, j₀)) (some b) := by
          funext k
          obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
          by_cases hk : (i, j) = (i₀, j₀)
          · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
            simp [csPartialCopy]
          · have hne1 : (Sum.inl (a, i, j) : CheatSheetIdx n c) ≠ Sum.inl (a, i₀, j₀) := by
              intro h
              have := Sum.inl.inj h
              exact hk (Prod.ext (congrArg Prod.fst (congrArg Prod.snd this))
                (congrArg Prod.snd (congrArg Prod.snd this)))
            have hne2 : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) :=
              fun h ↦ hk (finProdFinEquiv.injective h)
            simp [csPartialCopy, Function.update_of_ne hne1, Function.update_of_ne hne2]
        rw [hcopy]
        have hfree' : csPartialCopy ρ a (finProdFinEquiv (i₀, j₀)) = none := by
          simpa only [csPartialCopy, Equiv.symm_apply_apply] using hfree
        exact isTribesAdv_update (hadv.copy_adv a) hfree'
      · have hcopy : csPartialCopy (Function.update ρ (Sum.inl (a₀, i₀, j₀)) (some b)) a =
            csPartialCopy ρ a := by
          funext k
          have hne : (Sum.inl (a, (finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) :
              CheatSheetIdx n c) ≠ Sum.inl (a₀, i₀, j₀) := by
            intro h; exact ha (congrArg Prod.fst (Sum.inl.inj h))
          simp only [csPartialCopy]
          exact Function.update_of_ne hne (some b) ρ
        rw [hcopy]
        exact hadv.copy_adv a
    · rw [Function.update_of_ne (Sum.inr_ne_inl)] at hq
      exact hadv.cs_no_true q hq

/-- Inductive lower bound along the cheat-sheet adversary:
`zeroDepth t + falseCount ρ ≥ n ^ 2 - n`. -/
private theorem tribesCheatSheet_zeroDepth_add_falseCount_ge {n c : ℕ}
    (hn : 2 ≤ n) (hc : 1 ≤ c) (hpow : n ^ 2 < 2 ^ c)
    (t : DecisionTree (CheatSheetIdx n c) Bool) :
    ∀ ρ : PartialAssignment (CheatSheetIdx n c), IsCheatSheetAdv ρ →
      (∀ z, ρ.Agrees z → t.eval z = tribesCheatSheet n c z) →
      n ^ 2 - n ≤ zeroDepth t + falseCount ρ := by
  classical
  induction t with
  | leaf v =>
    intro ρ hadv hcomp
    have hsupp_ge : n ^ 2 ≤ ρ.support.card := by
      by_contra hlt
      push Not at hlt
      obtain ⟨⟨z₀, hz₀A, hz₀⟩, ⟨z₁, hz₁A, hz₁⟩⟩ :=
        isCheatSheetAdv_not_forced hn hc hpow hadv hlt
      have h0 := hcomp z₀ hz₀A
      have h1 := hcomp z₁ hz₁A
      simp only [eval_leaf] at h0 h1
      rw [hz₀] at h0; rw [hz₁] at h1
      exact Bool.false_ne_true (h0.symm.trans h1)
    have hsum : falseCount ρ + trueCount ρ = ρ.support.card := by
      have htot := card_free_add_falseCount_add_trueCount ρ
      have hcompl := Finset.card_add_card_compl ρ.free
      rw [PartialAssignment.compl_free] at hcompl
      omega
    have hmul := mul_trueCount_le_falseCount_of_isCheatSheetAdv hadv
    have hkey : n * (n - 1) ≤ falseCount ρ := by
      have h1 : n * falseCount ρ ≥ (n - 1) * n ^ 2 := by
        have hstep : (n - 1) * (falseCount ρ + trueCount ρ) ≤ n * falseCount ρ := by
          have : (n - 1) * falseCount ρ + falseCount ρ = n * falseCount ρ := by
            cases n with
            | zero => omega
            | succ m => simp [Nat.succ_mul]
          nlinarith
        calc (n - 1) * n ^ 2 ≤ (n - 1) * (falseCount ρ + trueCount ρ) :=
              Nat.mul_le_mul_left _ (hsum ▸ hsupp_ge)
          _ ≤ n * falseCount ρ := hstep
      have hsq : (n - 1) * n ^ 2 = n * (n * (n - 1)) := by ring
      rw [hsq] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hsub : n * (n - 1) = n ^ 2 - n := by
      rw [Nat.mul_sub_left_distrib, sq, Nat.mul_one]
    simp only [zeroDepth_leaf, zero_add]
    omega
  | node idx t₀ t₁ ih₀ ih₁ =>
    intro ρ hadv hcomp
    cases hρ : ρ idx with
    | some v =>
      cases v with
      | false =>
        have h0 := ih₀ ρ hadv fun z hz ↦ by
          have := hcomp z hz
          simpa only [DecisionTree.eval_node, hz idx false hρ, Bool.cond_false] using this
        simp only [zeroDepth_node]; omega
      | true =>
        have h1 := ih₁ ρ hadv fun z hz ↦ by
          have := hcomp z hz
          simpa only [DecisionTree.eval_node, hz idx true hρ, Bool.cond_true] using this
        simp only [zeroDepth_node]; omega
    | none =>
      obtain ⟨b, hadv'⟩ := isCheatSheetAdv_step hadv idx hρ
      cases b with
      | false =>
        have h0 := ih₀ (Function.update ρ idx (some false)) hadv' fun z hz ↦ by
          have hA : ρ.Agrees z := fun j v hj ↦
            hz j v (by
              have hne : j ≠ idx := fun h ↦ by subst h; simp [hρ] at hj
              rw [Function.update_of_ne hne]; exact hj)
          have hzi : z idx = false := hz idx false (by simp)
          have := hcomp z hA
          simpa only [DecisionTree.eval_node, hzi, Bool.cond_false] using this
        rw [falseCount_update_false ρ hρ] at h0
        simp only [zeroDepth_node]; omega
      | true =>
        have h1 := ih₁ (Function.update ρ idx (some true)) hadv' fun z hz ↦ by
          have hA : ρ.Agrees z := fun j v hj ↦
            hz j v (by
              have hne : j ≠ idx := fun h ↦ by subst h; simp [hρ] at hj
              rw [Function.update_of_ne hne]; exact hj)
          have hzi : z idx = true := hz idx true (by simp)
          have := hcomp z hA
          simpa only [DecisionTree.eval_node, hzi, Bool.cond_true] using this
        rw [falseCount_update_true ρ hρ] at h1
        simp only [zeroDepth_node]; omega

/-- **Theorem 4.2** (Section 4 of `arXiv:2602.01042`):
$\mathsf{D}_0((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$ for all $n \ge 2$, $c \ge 1$ with
$n^2 < 2^c$ (in particular for $c = 10 \lceil \log_2(n^2) \rceil$). -/
theorem zeroComplexity_tribesCheatSheet_ge {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hpow : n ^ 2 < 2 ^ c) :
    n ^ 2 - n ≤ zeroComplexity (tribesCheatSheet n c) := by
  rw [le_zeroComplexity_iff]
  intro t ht
  have h := tribesCheatSheet_zeroDepth_add_falseCount_ge hn hc hpow t PartialAssignment.empty
    (isCheatSheetAdv_empty (by omega)) (fun z _ ↦ ht z)
  have h0 : falseCount (PartialAssignment.empty : PartialAssignment (CheatSheetIdx n c)) = 0 :=
    falseCount_empty
  omega

/-- Immediate consequence of Theorem 4.2 and Loff–Mukhopadhyay:
$\mathsf{D}_\wedge((\mathsf{TRIBES}_n)_{CS}) \ge n^2 - n$. -/
theorem andComplexity_tribesCheatSheet_ge {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hpow : n ^ 2 < 2 ^ c) :
    n ^ 2 - n ≤ AndDecisionTree.complexity (tribesCheatSheet n c) :=
  (zeroComplexity_tribesCheatSheet_ge hn hc hpow).trans (zeroComplexity_le_andComplexity _)

/-- The paper's canonical copy count $c(n) = 10 \lceil \log_2(n^2) \rceil$ satisfies
$n^2 < 2^{c(n)}$ for every $n \ge 2$. -/
theorem sq_lt_two_pow_paperCopies {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 < 2 ^ (10 * Nat.clog 2 (n ^ 2)) := by
  have hle : n ^ 2 ≤ 2 ^ Nat.clog 2 (n ^ 2) := Nat.le_pow_clog (by decide) (n ^ 2)
  have hclog : 1 ≤ Nat.clog 2 (n ^ 2) := by
    by_contra h
    have h0 : Nat.clog 2 (n ^ 2) = 0 := by omega
    rw [h0, pow_zero] at hle
    nlinarith
  have hlt : 2 ^ Nat.clog 2 (n ^ 2) < 2 ^ (10 * Nat.clog 2 (n ^ 2)) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact lt_of_le_of_lt hle hlt

end Papers.arxiv_2602_01042
