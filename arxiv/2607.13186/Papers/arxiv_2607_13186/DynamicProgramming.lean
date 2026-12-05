module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.AlgebraicBranchingProgram
public import Papers.arxiv_2607_13186.Factorization

/-!
# Dynamic Programming Algebraic Branching Program for the $\mathbf{q}$-Valiant Determinant

This module formalizes the Mahajan–Vinay dynamic programming construction for the multiparameter
$\mathbf{q}$-Valiant determinant in the free associative algebra $\mathcal{F}_n$, proving Lemma
4.4 and Section 6 of `arXiv:2607.13186v1` under standard Lean
axioms.

## Main declarations

- `DPState`, `card_dpState`: dynamic programming vertex states `(head, curr, oddFinished)` with
  `head ≤ curr` (`head < curr` for an active open clow; `head = curr` for a just-closed clow),
  of cardinality `n * (n + 1)` per internal layer.
- `PartialClowSeq`, `pweightQ`, `pweightQ_extend`, `pweightQ_close`, `pweightQ_openNew`,
  `pweightQ_appendSingleton`, `pweightQ_closed_eq_clowSeqBqWeight`: partial clow sequences of
  prescribed arc length `ℓ`, their partial $\mathbf{q}$-weight, one-step transition identities,
  agreement with `clowSeqBqWeight` on closed sequences via the Factorization Lemma, and the
  open-clow separation witness from the remark in `\label{s:DP}`.
- `valiantABP`, `size_valiantABP_le_cube`, `size_valiantABP_le`, `size_valiantABP_le_succ`:
  homogeneous degree-`n` algebraic branching program of size at most `n ^ 3` for `n ≥ 2` (and
  at most `2 * n ^ 3` for `n ≥ 1`, `n ^ 3 + 1` for all `n`).
- `valiantABP_vertexVal_eq_sum_pweightQ`: layer-by-layer dynamic programming invariant matching
  each internal vertex value `vertexVal` to the sum of `pweightQ` over partial clow sequences
  at that state.
- `valiantABP_evalAlgebra`, `valiantABP_evalFree`, `valiantABP_computes`,
  `valiantABP_computesInAlgebra`, `exists_abp_vdetQ`, and specializations to `QRQAlgebra`,
  `vdet` (`RQAlgebra`), and `vper` (`ARQAlgebra`).

## Source correspondence

Formalizes `arXiv:2607.13186v1` (`main.tex`):
- Lemma 4.4 (`\label{lem:DP}`, `main.tex:1873-1880`): `valiantABP`, `size_valiantABP_le`,
  `valiantABP_computes`, `valiantABP_computesInAlgebra`, `valiantABP_computesInAlgebra_qrq`,
  `valiantABP_oneParam_computesInAlgebra`, `valiantABP_negOneParam_computesInAlgebra`,
  `exists_abp_vdetQ`.
- Section 6 (`\label{s:DP}`, `main.tex:2005-2102`): `PartialClowSeq`, `pweightQ`,
  `pweightQ_extend`, `pweightQ_close`, `pweightQ_closed_eq_clowSeqBqWeight`,
  `valiantABP_vertexVal_eq_sum_pweightQ`, `pweightQ_ne_bqWordWeight_openClow`.

Note on layer indexing: `valiantABP` implements the homogeneous degree-`n` Mahajan–Vinay ABP on
layers `0, 1, ..., n` with states `(head, curr, oddFinished)` (`head ≤ curr`, allowing both open
clows `head < curr` and closed clows `head = curr`, with initial edges from layer `0` to both
closed-clow and open-clow level-`1` states), preserving the partial $\mathbf{q}$-weight invariant
and cubic vertex bound from Section 6 (`main.tex:2036-2057`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13186

open Computability

/-! ### Dynamic programming states and parity signs -/

/-- Internal dynamic programming state at a layer `1 ≤ ℓ < n`: `head < curr` represents an active
open clow with head `head` currently standing at `curr` after `oddFinished` parity of finished
clows; `head = curr` represents a just-closed clow whose head is `head` with total finished-clow
parity `oddFinished`. -/
@[ext]
structure DPState (n : ℕ) where
  /-- Head of the open clow (`head < curr`) or of the last closed clow (`head = curr`). -/
  head : Fin n
  /-- Current vertex (`head < curr`) or last closed head (`head = curr`). -/
  curr : Fin n
  /-- Ordering invariant `head ≤ curr`. -/
  le : head ≤ curr
  /-- Parity of the number of completed clows (`true` iff odd). -/
  oddFinished : Bool
  deriving DecidableEq

/-- Canonical equivalence between `DPState n` and `{p : Fin n × Fin n // p.1 ≤ p.2} × Bool`. -/
def dpStateEquiv (n : ℕ) : DPState n ≃ {p : Fin n × Fin n // p.1 ≤ p.2} × Bool where
  toFun s := (⟨(s.head, s.curr), s.le⟩, s.oddFinished)
  invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness of `DPState n`. -/
instance instFintypeDPState (n : ℕ) : Fintype (DPState n) :=
  Fintype.ofEquiv _ (dpStateEquiv n).symm

private theorem two_mul_card_le_pairs (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) := by
  have hlt_eq : Fintype.card {p : Fin n × Fin n // p.2 < p.1} =
      Fintype.card {p : Fin n × Fin n // p.1 < p.2} :=
    Fintype.card_congr
      { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
        invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpart_all : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} +
      Fintype.card {p : Fin n × Fin n // p.2 < p.1} = n * n := by
    have hnot : Fintype.card {p : Fin n × Fin n // ¬ p.1 ≤ p.2} =
        Fintype.card {p : Fin n × Fin n // p.2 < p.1} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_le)
    have hle := Fintype.card_subtype_le (p := fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
    rw [← hnot, Fintype.card_subtype_compl, Nat.add_sub_of_le hle,
      Fintype.card_prod, Fintype.card_fin]
  have hpart_le : Fintype.card {p : Fin n × Fin n // p.1 < p.2} +
      Fintype.card {p : Fin n × Fin n // p.1 = p.2} =
      Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} := by
    have hsum := Fintype.card_sum (α := {p : Fin n × Fin n // p.1 < p.2})
      (β := {p : Fin n × Fin n // p.1 = p.2})
    rw [← hsum]
    exact Fintype.card_congr
      { toFun := Sum.elim (fun p ↦ ⟨p.1, p.2.le⟩) (fun p ↦ ⟨p.1, p.2.le⟩)
        invFun := fun p ↦ if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩
          else Sum.inr ⟨p.1, le_antisymm p.2 (not_lt.mp h)⟩
        left_inv := fun s ↦ by rcases s with ⟨p, h⟩ | ⟨p, h⟩ <;> simp [h]
        right_inv := fun p ↦ by by_cases h : p.1.1 < p.1.2 <;> simp [h] }
  have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
    refine (Fintype.card_congr
      { toFun := fun p ↦ p.1.1
        invFun := fun i ↦ ⟨(i, i), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by cases h; rfl
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin n)
  rw [mul_add_one]; omega

/-- Each internal layer `DPState n` has exactly `n * (n + 1)` vertices. -/
theorem card_dpState (n : ℕ) : Fintype.card (DPState n) = n * (n + 1) := by
  rw [Fintype.card_congr (dpStateEquiv n), Fintype.card_prod, Fintype.card_bool, mul_comm]
  exact two_mul_card_le_pairs n

/-- Sign factor `(-1)^n * (-1)^k` expressed from the parity `oddK` of `k`. -/
def signOfOdd {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (oddK : Bool) : 𝕜 :=
  (-1 : 𝕜) ^ n * if oddK then (-1 : 𝕜) else 1

theorem signOfOdd_def {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (oddK : Bool) :
    signOfOdd n oddK = (-1 : 𝕜) ^ n * if oddK then (-1 : 𝕜) else 1 := by rfl

private theorem neg_one_pow_eq_ite_odd {𝕜 : Type*} [Ring 𝕜] (k : ℕ) :
    (-1 : 𝕜) ^ k = if decide (Odd k) then (-1 : 𝕜) else 1 := by
  by_cases h : Odd k
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_odd_iff_even.mp h).neg_one_pow]

private theorem decide_odd_succ (k : ℕ) : decide (Odd (k + 1)) = !decide (Odd k) := by
  by_cases h : Odd k <;> simp [h, Nat.odd_add_one]

/-- For a complete clow sequence `C : ClowSeqN n`, scaling by `signOfOdd n (decide (Odd k))`
agrees with the combinatorial sign `(C.1.sign : ℤ)`. -/
theorem signOfOdd_smul_eq_clowSeq_sign {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} (C : ClowSeqN n) (x : A) :
    signOfOdd (𝕜 := 𝕜) n (decide (Odd C.1.numClows)) • x = (C.1.sign : ℤ) • x := by
  have hle : C.1.numClows ≤ n := C.1.numClows_le_totalLen.trans_eq C.2
  rw [ClowSeq.sign_def, C.2, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    ← Int.cast_smul_eq_zsmul 𝕜, Int.cast_pow, Int.cast_neg, Int.cast_one, signOfOdd_def,
    ← neg_one_pow_eq_ite_odd]
  congr 1
  have hsplit : (-1 : 𝕜) ^ n = (-1 : 𝕜) ^ (n - C.1.numClows) * (-1 : 𝕜) ^ C.1.numClows := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

/-! ### Partial clow sequences and partial $\mathbf{q}$-weights -/

/-- A length-one clow on a single vertex `a : Fin n`. -/
@[expose]
def singletonClow {n : ℕ} (a : Fin n) : Clow n where
  verts := [a]
  verts_ne_nil := List.cons_ne_nil a []
  head_lt_tail _ hx := absurd hx List.not_mem_nil

@[simp] theorem singletonClow_verts {n : ℕ} (a : Fin n) : (singletonClow a).verts = [a] := by rfl
@[simp] theorem singletonClow_head {n : ℕ} (a : Fin n) : (singletonClow a).head = a := by
  rw [Clow.head_def]; rfl
@[simp] theorem singletonClow_len {n : ℕ} (a : Fin n) : (singletonClow a).len = 1 := by
  rw [Clow.len_def]; rfl

/-- A length-one clow on `a` has $\mathbf{q}$-weight `M a a`. -/
theorem clowBqWeight_singletonClow {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (a : Fin n) :
    clowBqWeight q M (singletonClow a) = M a a :=
  clowBqWeight_of_verts_singleton q M (a := a) rfl

private theorem clows_eq_nil_of_totalLen_eq_zero {n : ℕ} {seq : ClowSeq n}
    (h : seq.totalLen = 0) : seq.clows = [] := by
  have hlen : seq.clows.length = 0 := by
    have := seq.numClows_le_totalLen; rw [ClowSeq.numClows_def] at this; omega
  exact List.eq_nil_of_length_eq_zero hlen

private theorem clows_ne_nil_of_totalLen_pos {n : ℕ} {seq : ClowSeq n}
    (h : 0 < seq.totalLen) : seq.clows ≠ [] := by
  intro hnil
  have h0 : seq.totalLen = 0 := by rw [ClowSeq.totalLen_def, hnil]; rfl
  omega

private theorem heads_lt_of_getLast_lt {n : ℕ} {seq : ClowSeq n} (hne : seq.clows ≠ [])
    {x : Fin n} (hlast : (seq.clows.getLast hne).head < x) :
    ∀ c ∈ seq.clows, c.head < x := by
  intro c hc
  have hsplit : seq.clows = seq.clows.dropLast ++ [seq.clows.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hpw := seq.heads_strictMono
  rw [hsplit, List.map_append, List.map_singleton, List.pairwise_append] at hpw
  rw [hsplit, List.mem_append, List.mem_singleton] at hc
  rcases hc with hc' | rfl
  · exact (hpw.2.2 c.head (List.mem_map_of_mem hc') _ (List.mem_singleton_self _)).trans hlast
  · exact hlast

private theorem clowSeq_append_clow_pairwise {n : ℕ} (finished : ClowSeq n) (C : Clow n)
    (hheads : ∀ c ∈ finished.clows, c.head < C.head) :
    ((finished.clows ++ [C]).map Clow.head).Pairwise (· < ·) := by
  rw [List.map_append, List.map_singleton, List.pairwise_append]
  refine ⟨finished.heads_strictMono, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_singleton.mp hb]
  exact hheads c hc

/-- Append a clow `C` whose head exceeds every finished clow head to `finished : ClowSeq n`. -/
def ClowSeq.snocClow {n : ℕ} (finished : ClowSeq n) (C : Clow n)
    (hheads : ∀ c ∈ finished.clows, c.head < C.head) : ClowSeq n where
  clows := finished.clows ++ [C]
  heads_strictMono := clowSeq_append_clow_pairwise finished C hheads

@[simp] theorem ClowSeq.snocClow_clows {n : ℕ} (finished : ClowSeq n) (C : Clow n)
    (hheads : ∀ c ∈ finished.clows, c.head < C.head) :
    (finished.snocClow C hheads).clows = finished.clows ++ [C] := by rfl

theorem ClowSeq.snocClow_totalLen {n : ℕ} (finished : ClowSeq n) (C : Clow n)
    (hheads : ∀ c ∈ finished.clows, c.head < C.head) :
    (finished.snocClow C hheads).totalLen = finished.totalLen + C.len := by
  simp [ClowSeq.totalLen_def]

theorem ClowSeq.snocClow_numClows {n : ℕ} (finished : ClowSeq n) (C : Clow n)
    (hheads : ∀ c ∈ finished.clows, c.head < C.head) :
    (finished.snocClow C hheads).numClows = finished.numClows + 1 := by
  simp [ClowSeq.numClows_def]

/-- A partial clow sequence of exact arc length `ℓ` on `Fin n`: either a completed clow sequence
`C_1 ⋯ C_s` of total length `ℓ` (`.closed`), or completed clows `C_1 ⋯ C_s` trailed by a nonempty
open clow `(c_0, c_1, ..., c_t` with `t ≥ 1` open arcs and total arc count `ℓ` (`.openClow`). -/
inductive PartialClowSeq (n ℓ : ℕ) : Type where
  /-- A completed clow sequence of total length `ℓ`. -/
  | closed (seq : ClowSeq n) (hlen : seq.totalLen = ℓ) : PartialClowSeq n ℓ
  /-- Completed clows followed by an open clow `(head, tail)` with `tail ≠ []`. -/
  | openClow (finished : ClowSeq n) (head : Fin n) (tail : List (Fin n))
      (htail : tail ≠ []) (hheads : ∀ c ∈ finished.clows, c.head < head)
      (hlt : ∀ x ∈ tail, head < x) (hlen : finished.totalLen + tail.length = ℓ) :
      PartialClowSeq n ℓ

/-- Decidable equality on `PartialClowSeq n ℓ`. -/
instance instDecidableEqPartialClowSeq (n ℓ : ℕ) : DecidableEq (PartialClowSeq n ℓ) := fun a b ↦
  match a, b with
  | .closed s₁ _, .closed s₂ _ =>
      if h : s₁ = s₂ then isTrue (by subst h; rfl)
      else isFalse (fun heq ↦ h (by cases heq; rfl))
  | .closed _ _, .openClow _ _ _ _ _ _ _ => isFalse (fun h ↦ by cases h)
  | .openClow _ _ _ _ _ _ _, .closed _ _ => isFalse (fun h ↦ by cases h)
  | .openClow f₁ h₁ t₁ _ _ _ _, .openClow f₂ h₂ t₂ _ _ _ _ =>
      if h : f₁ = f₂ ∧ h₁ = h₂ ∧ t₁ = t₂ then
        isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
      else isFalse (fun heq ↦ h (by cases heq; exact ⟨rfl, rfl, rfl⟩))

/-- Predicate asserting that a partial clow sequence has no active open clow. -/
def PartialClowSeq.IsClosed {n ℓ : ℕ} : PartialClowSeq n ℓ → Prop
  | .closed _ _ => True
  | .openClow _ _ _ _ _ _ _ => False

@[simp] theorem PartialClowSeq.isClosed_closed {n ℓ : ℕ} (seq : ClowSeq n)
    (hlen : seq.totalLen = ℓ) : (PartialClowSeq.closed seq hlen).IsClosed := trivial

@[simp] theorem PartialClowSeq.not_isClosed_openClow {n ℓ : ℕ} (finished : ClowSeq n)
    (head : Fin n) (tail : List (Fin n)) (htail : tail ≠ [])
    (hheads : ∀ c ∈ finished.clows, c.head < head) (hlt : ∀ x ∈ tail, head < x)
    (hlen : finished.totalLen + tail.length = ℓ) :
    ¬ (PartialClowSeq.openClow finished head tail htail hheads hlt hlen).IsClosed := id

/-- Dynamic programming state `(head, curr, oddFinished)` reached by a nonempty partial clow
sequence of arc length `ℓ > 0`. -/
def PartialClowSeq.state {n ℓ : ℕ} (hℓ : 0 < ℓ) : PartialClowSeq n ℓ → DPState n
  | .closed seq hlen =>
      have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (hlen.symm ▸ hℓ)
      let c₀ := (seq.clows.getLast hne).head
      ⟨c₀, c₀, le_rfl, decide (Odd seq.numClows)⟩
  | .openClow finished head tail htail _ hlt _ =>
      ⟨head, tail.getLast htail, (hlt _ (List.getLast_mem htail)).le,
        decide (Odd finished.numClows)⟩

/-- A nonempty partial clow sequence is closed iff its dynamic programming state has
`head = curr`. -/
theorem PartialClowSeq.isClosed_iff_state_head_eq_curr {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (P : PartialClowSeq n ℓ) : P.IsClosed ↔ (P.state hℓ).head = (P.state hℓ).curr := by
  cases P with
  | closed seq hlen => simp [PartialClowSeq.state]
  | openClow finished head tail htail hheads hlt hlen =>
      simp only [PartialClowSeq.not_isClosed_openClow, false_iff, PartialClowSeq.state]
      exact (hlt _ (List.getLast_mem htail)).ne

private def encodePartialClowSeq (n ℓ : ℕ) :
    PartialClowSeq n ℓ →
      ClowSeqOfLen n ℓ ⊕
        (Σ k : Fin ℓ, ClowSeqOfLen n k.val × Fin n × (Fin (ℓ - k.val) → Fin n))
  | .closed seq hlen => Sum.inl ⟨seq, hlen⟩
  | .openClow finished head tail htail _ _ hlen =>
      have hk : finished.totalLen < ℓ := by
        have := List.length_pos_of_ne_nil htail; omega
      Sum.inr ⟨⟨finished.totalLen, hk⟩, ⟨finished, rfl⟩, head,
        fun j ↦ tail[j.val]'(by have := j.isLt; dsimp at this; omega)⟩

/-- Existence of an injection from `PartialClowSeq n ℓ` into a finite type. -/
theorem exists_injective_partialClowSeq (n ℓ : ℕ) :
    ∃ f : PartialClowSeq n ℓ →
      ClowSeqOfLen n ℓ ⊕
        (Σ k : Fin ℓ, ClowSeqOfLen n k.val × Fin n × (Fin (ℓ - k.val) → Fin n)),
      Function.Injective f := by
  refine ⟨encodePartialClowSeq n ℓ, ?_⟩
  intro a b hab
  cases a with
  | closed s₁ h₁ =>
      cases b with
      | closed s₂ h₂ =>
          simp only [encodePartialClowSeq, Sum.inl.injEq, Subtype.mk.injEq] at hab
          subst hab; rfl
      | openClow _ _ _ _ _ _ _ => simp [encodePartialClowSeq] at hab
  | openClow f₁ hd₁ t₁ ht₁ hh₁ hlt₁ hl₁ =>
      cases b with
      | closed _ _ => simp [encodePartialClowSeq] at hab
      | openClow f₂ hd₂ t₂ ht₂ hh₂ hlt₂ hl₂ =>
          simp only [encodePartialClowSeq, Sum.inr.injEq] at hab
          have haux : ∀ {k₁ k₂ : Fin ℓ}
              {a₁ : ClowSeqOfLen n k₁.val} {a₂ : ClowSeqOfLen n k₂.val} {b₁ b₂ : Fin n}
              {g₁ : Fin (ℓ - k₁.val) → Fin n} {g₂ : Fin (ℓ - k₂.val) → Fin n},
              (⟨k₁, a₁, b₁, g₁⟩ :
                Σ k : Fin ℓ, ClowSeqOfLen n k.val × Fin n × (Fin (ℓ - k.val) → Fin n)) =
                ⟨k₂, a₂, b₂, g₂⟩ →
              a₁.1 = a₂.1 ∧ b₁ = b₂ ∧
                ∀ (i : ℕ) (h₁ : i < ℓ - k₁.val) (h₂ : i < ℓ - k₂.val),
                  g₁ ⟨i, h₁⟩ = g₂ ⟨i, h₂⟩ := by
            rintro k₁ _ a₁ a₂ b₁ b₂ g₁ g₂ h; cases h; exact ⟨rfl, rfl, fun _ _ _ ↦ rfl⟩
          obtain ⟨hf, hhd, hfn⟩ := haux hab
          dsimp only at hf hfn
          have hlen_t : t₁.length = t₂.length := by rw [hf] at hl₁; omega
          have ht : t₁ = t₂ := List.ext_getElem hlen_t fun i hi₁ hi₂ ↦
            hfn i (by omega) (by omega)
          subst hf; subst hhd; subst ht; rfl

/-- Finiteness of `PartialClowSeq n ℓ`. -/
noncomputable instance instFintypePartialClowSeq (n ℓ : ℕ) : Fintype (PartialClowSeq n ℓ) :=
  Fintype.ofInjective (exists_injective_partialClowSeq n ℓ).choose
    (exists_injective_partialClowSeq n ℓ).choose_spec

/-- Canonical bijection between closed partial clow sequences of length `n` and `ClowSeqN n`. -/
def closedPartialClowSeqEquivClowSeqN (n : ℕ) :
    {P : PartialClowSeq n n // P.IsClosed} ≃ ClowSeqN n where
  toFun
    | ⟨.closed seq hlen, _⟩ => ⟨seq, hlen⟩
    | ⟨.openClow _ _ _ _ _ _ _, h⟩ => False.elim h
  invFun C := ⟨.closed C.1 C.2, trivial⟩
  left_inv
    | ⟨.closed _ _, _⟩ => rfl
    | ⟨.openClow _ _ _ _ _ _ _, h⟩ => False.elim h
  right_inv _ := rfl

/-- Directed arcs `(c_0, c_1), (c_1, c_2), ..., (c_{t-1}, c_t)` of an open clow `(head, tail)`. -/
def openClowArcs {n : ℕ} (head : Fin n) (tail : List (Fin n)) : List (Fin n × Fin n) :=
  List.zip (head :: tail) tail

theorem openClowArcs_def {n : ℕ} (head : Fin n) (tail : List (Fin n)) :
    openClowArcs head tail = List.zip (head :: tail) tail := by rfl

/-- Scalar correction `\prod_{j=1}^t q_{c_0 c_j}^{-1}` of an open clow `(head, tail)`. -/
def openClowScalar {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q : StrictPair n → 𝕜)
    (head : Fin n) (tail : List (Fin n)) : 𝕜 :=
  (tail.map fun x ↦ if h : head < x then (q ⟨(head, x), h⟩)⁻¹ else 1).prod

theorem openClowScalar_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q : StrictPair n → 𝕜)
    (head : Fin n) (tail : List (Fin n)) :
    openClowScalar q head tail =
      (tail.map fun x ↦ if h : head < x then (q ⟨(head, x), h⟩)⁻¹ else 1).prod := by rfl

/-- Partial $\mathbf{q}$-weight of a partial clow sequence (`main.tex:2022-2025`): the ordered
product of $\mathbf{q}$-weights of finished clows times the open-clow scalar correction and open
arc product. -/
def pweightQ {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n ℓ : ℕ}
    (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : PartialClowSeq n ℓ → A
  | .closed seq _ => (seq.clows.map (clowBqWeight q M)).prod
  | .openClow finished head tail _ _ _ _ =>
      (finished.clows.map (clowBqWeight q M)).prod *
        (openClowScalar q head tail • matrixWordProd M (openClowArcs head tail))

theorem pweightQ_closed {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n ℓ : ℕ}
    (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (seq : ClowSeq n)
    (hlen : seq.totalLen = ℓ) :
    pweightQ q M (PartialClowSeq.closed seq hlen) =
      (seq.clows.map (clowBqWeight q M)).prod := by rfl

theorem pweightQ_openClow {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n ℓ : ℕ}
    (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (finished : ClowSeq n)
    (head : Fin n) (tail : List (Fin n)) (htail : tail ≠ [])
    (hheads : ∀ c ∈ finished.clows, c.head < head) (hlt : ∀ x ∈ tail, head < x)
    (hlen : finished.totalLen + tail.length = ℓ) :
    pweightQ q M (PartialClowSeq.openClow finished head tail htail hheads hlt hlen) =
      (finished.clows.map (clowBqWeight q M)).prod *
        (openClowScalar q head tail • matrixWordProd M (openClowArcs head tail)) := by rfl

/-- By the Factorization Lemma (`clowSeqBqWeight_eq_listProd_clowBqWeight`), `pweightQ` agrees
with `clowSeqBqWeight` on every completed clow sequence when `q` is everywhere nonzero. -/
theorem pweightQ_closed_eq_clowSeqBqWeight {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n ℓ : ℕ} {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (M : Matrix (Fin n) (Fin n) A)
    (seq : ClowSeq n) (hlen : seq.totalLen = ℓ) :
    pweightQ q M (PartialClowSeq.closed seq hlen) = clowSeqBqWeight q M seq := by
  rw [pweightQ_closed, clowSeqBqWeight_eq_listProd_clowBqWeight hq]

private theorem zip_append_left_of_length_le {α β : Type*} :
    ∀ {u v : List α} {w : List β}, w.length ≤ u.length →
      List.zip (u ++ v) w = List.zip u w
  | [], _, [], _ => by simp
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], _ => by simp
  | a :: u, v, b :: w, h => by
      simp only [List.cons_append, List.zip_cons_cons]
      exact congrArg _ (zip_append_left_of_length_le (Nat.le_of_succ_le_succ h))

private theorem zip_cons_snoc {α : Type*} :
    ∀ (a : α) (ts : List α) (b : α),
      List.zip (a :: ts) (ts ++ [b]) =
        List.zip (a :: ts) ts ++ [((a :: ts).getLast (List.cons_ne_nil a ts), b)]
  | a, [], b => rfl
  | a, x :: ts, b => by
      simp only [List.cons_append, List.zip_cons_cons, List.getLast_cons (List.cons_ne_nil x ts)]
      rw [zip_cons_snoc x ts b]

private theorem openClowArcs_snoc {n : ℕ} (head : Fin n) (tail : List (Fin n)) (htail : tail ≠ [])
    (c' : Fin n) :
    openClowArcs head (tail ++ [c']) = openClowArcs head tail ++ [(tail.getLast htail, c')] := by
  rw [openClowArcs_def, openClowArcs_def]
  have hlen : (tail ++ [c']).length ≤ (head :: tail).length := by simp
  have h1 : List.zip (head :: (tail ++ [c'])) (tail ++ [c']) =
      List.zip (head :: tail) (tail ++ [c']) := by
    simpa [List.cons_append] using zip_append_left_of_length_le (u := head :: tail) (v := [c']) hlen
  rw [h1, zip_cons_snoc, List.getLast_cons htail]

private theorem clow_arcs_eq_openClowArcs_snoc {n : ℕ} (head : Fin n) (tail : List (Fin n))
    (htail : tail ≠ []) (hlt : ∀ x ∈ tail, head < x) :
    let C : Clow n := ⟨head :: tail, List.cons_ne_nil head tail, by simpa using hlt⟩
    C.arcs = openClowArcs head tail ++ [(tail.getLast htail, head)] := by
  intro C
  rw [Clow.arcs_def, Clow.lambdaWord_def, Clow.muWord_def, openClowArcs_def]
  change List.zip (head :: tail) (tail ++ [head]) = _
  rw [zip_cons_snoc, List.getLast_cons htail]

/-- Extending an open clow `(head, tail)` by `c' > head` multiplies `pweightQ` on the right by
`q_{head, c'}^{-1} • M (tail.getLast htail) c'`. -/
theorem pweightQ_extend {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n ℓ : ℕ}
    (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (finished : ClowSeq n)
    (head : Fin n) (tail : List (Fin n)) (htail : tail ≠ [])
    (hheads : ∀ c ∈ finished.clows, c.head < head) (hlt : ∀ x ∈ tail, head < x)
    (hlen : finished.totalLen + tail.length = ℓ) (c' : Fin n) (hc' : head < c') :
    pweightQ q M (PartialClowSeq.openClow (ℓ := ℓ + 1) finished head (tail ++ [c'])
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c' [])) hheads
      (fun x hx ↦ by
        rcases List.mem_append.mp hx with hx | hx
        · exact hlt x hx
        · rwa [List.mem_singleton.mp hx])
      (by simp; omega)) =
      pweightQ q M (PartialClowSeq.openClow finished head tail htail hheads hlt hlen) *
        ((q ⟨(head, c'), hc'⟩)⁻¹ • M (tail.getLast htail) c') := by
  rw [pweightQ_openClow, pweightQ_openClow, openClowScalar_def, openClowScalar_def,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    openClowArcs_snoc head tail htail c', matrixWordProd_append, matrixWordProd_singleton,
    mul_assoc, smul_mul_smul_comm]
  simp only [hc', ↓reduceDIte]

/-- Closing an open clow `(head, tail)` back to `head` multiplies `pweightQ` on the right by
`M (tail.getLast htail) head` (using the single-clow formula `clowBqWeight_eq_prod_tail`). -/
theorem pweightQ_close {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n ℓ : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (M : Matrix (Fin n) (Fin n) A)
    (finished : ClowSeq n) (head : Fin n) (tail : List (Fin n)) (htail : tail ≠ [])
    (hheads : ∀ c ∈ finished.clows, c.head < head) (hlt : ∀ x ∈ tail, head < x)
    (hlen : finished.totalLen + tail.length = ℓ) :
    let C : Clow n := ⟨head :: tail, List.cons_ne_nil head tail, by simpa using hlt⟩
    pweightQ q M (PartialClowSeq.closed (ℓ := ℓ + 1)
      (finished.snocClow C (by simpa [C, Clow.head_def] using hheads))
      (by rw [ClowSeq.snocClow_totalLen, Clow.len_def]; simp [C]; omega)) =
      pweightQ q M (PartialClowSeq.openClow finished head tail htail hheads hlt hlen) *
        M (tail.getLast htail) head := by
  intro C
  rw [pweightQ_closed, pweightQ_openClow, ClowSeq.snocClow_clows, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
  congr 1
  rw [clowBqWeight_eq_prod_tail hq M C, clowWeight_def,
    clow_arcs_eq_openClowArcs_snoc head tail htail hlt, matrixWordProd_append,
    matrixWordProd_singleton, smul_mul_assoc]
  rfl

/-- Opening a new length-≥2 open clow `(c₀', c')` after a completed sequence multiplies `pweightQ`
on the right by `q_{c₀', c'}^{-1} • M c₀' c'`. -/
theorem pweightQ_openNew {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n ℓ : ℕ}
    (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (seq : ClowSeq n)
    (hlen : seq.totalLen = ℓ) (c₀' c' : Fin n) (hheads : ∀ c ∈ seq.clows, c.head < c₀')
    (hc' : c₀' < c') :
    pweightQ q M (PartialClowSeq.openClow (ℓ := ℓ + 1) seq c₀' [c'] (List.cons_ne_nil c' [])
      hheads (fun x hx ↦ by rwa [List.mem_singleton.mp hx]) (by simp [hlen])) =
      pweightQ q M (PartialClowSeq.closed seq hlen) * ((q ⟨(c₀', c'), hc'⟩)⁻¹ • M c₀' c') := by
  rw [pweightQ_openClow, pweightQ_closed, openClowScalar_def, openClowArcs_def]
  simp [hc']

/-- Appending a new length-1 clow `(c₀')` to a completed sequence multiplies `pweightQ` on the
right by `M c₀' c₀'`. -/
theorem pweightQ_appendSingleton {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n ℓ : ℕ}
    (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (seq : ClowSeq n)
    (hlen : seq.totalLen = ℓ) (c₀' : Fin n) (hheads : ∀ c ∈ seq.clows, c.head < c₀') :
    pweightQ q M (PartialClowSeq.closed (ℓ := ℓ + 1)
      (seq.snocClow (singletonClow c₀') (by simpa using hheads))
      (by rw [ClowSeq.snocClow_totalLen, singletonClow_len, hlen])) =
      pweightQ q M (PartialClowSeq.closed seq hlen) * M c₀' c₀' := by
  rw [pweightQ_closed, pweightQ_closed, ClowSeq.snocClow_clows, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, clowBqWeight_singletonClow]

/-- Remark witness (`main.tex:2086-2096`): on the open partial clow `(0, 2, 1` (0-indexed version
of `(1, 3, 2`) with `q = constParam 3 2` over `ℚ` and the all-ones matrix, `pweightQ` equals
`(1/4 : ℚ)` while `bqWordWeight` of the open biword equals `(1/2 : ℚ)`. -/
theorem pweightQ_ne_bqWordWeight_openClow :
    let q : StrictPair 3 → ℚ := constParam 3 2
    let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun _ _ ↦ 1
    let P : PartialClowSeq 3 2 :=
      PartialClowSeq.openClow ⟨[], List.Pairwise.nil⟩ (0 : Fin 3) [(2 : Fin 3), (1 : Fin 3)]
        (List.cons_ne_nil _ _) (fun _ h ↦ absurd h List.not_mem_nil)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> decide)
        (by simp [ClowSeq.totalLen_def])
    pweightQ q M P ≠ bqWordWeight q M [(0 : Fin 3), (2 : Fin 3)] [(2 : Fin 3), (1 : Fin 3)] := by
  intro q M P
  have hp : pweightQ q M P = (4 : ℚ)⁻¹ := by
    dsimp only [P]
    rw [pweightQ_openClow, openClowScalar_def, openClowArcs_def]
    simp only [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons, List.prod_nil,
      mul_one, List.zip_cons_cons, List.zip_nil_right, matrixWordProd_cons, matrixWordProd_nil,
      smul_eq_mul]
    have h02 : (0 : Fin 3) < 2 := by decide
    have h01 : (0 : Fin 3) < 1 := by decide
    simp [q, M, h02, h01]; norm_num
  have hbw :
      bqWordWeight q M [(0 : Fin 3), (2 : Fin 3)] [(2 : Fin 3), (1 : Fin 3)] = (2 : ℚ)⁻¹ := by
    rw [bqWordWeight_def, biwordProd_cons, biwordProd_cons, biwordProd_nil_left,
      bqInvProd_cons, bqInvProd_singleton, bqInvProd_cons, bqInvProd_singleton]
    have h12 : (1 : Fin 3) < 2 := by decide
    simp [q, M, h12]
  rw [hp, hbw]; norm_num

/-! ### One-step dynamic programming transitions and exact predecessor bijection -/

/-- Adjacency predicate between consecutive internal states `u` and `v` of the Mahajan–Vinay
dynamic programming graph. -/
def CanStepState {n : ℕ} (u v : DPState n) : Prop :=
  ((u.head < u.curr ∧ v.head = u.head) ∨ (u.head = u.curr ∧ u.head < v.head)) ∧
    ((v.head < v.curr ∧ v.oddFinished = u.oddFinished) ∨
      (v.head = v.curr ∧ v.oddFinished = !u.oddFinished))

/-- Edge linear form from the source vertex `S` (layer `0`) to an internal state `v` (layer `1`). -/
noncomputable def sourceWeight {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (q : StrictPair n → 𝕜) (v : DPState n) : (Fin n × Fin n) →₀ 𝕜 :=
  if h : v.head < v.curr then
    if v.oddFinished = false then Finsupp.single (v.head, v.curr) (q ⟨(v.head, v.curr), h⟩)⁻¹
    else 0
  else
    if v.oddFinished = true then Finsupp.single (v.head, v.head) 1 else 0

/-- Edge linear form between consecutive internal states `u` and `v`. -/
noncomputable def dpStepWeight {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (q : StrictPair n → 𝕜) (u v : DPState n) : (Fin n × Fin n) →₀ 𝕜 :=
  if _ : u.head < u.curr then
    if v.head = u.head then
      if hv : v.head < v.curr then
        if v.oddFinished = u.oddFinished then
          Finsupp.single (u.curr, v.curr) (q ⟨(v.head, v.curr), hv⟩)⁻¹
        else 0
      else
        if v.oddFinished = !u.oddFinished then Finsupp.single (u.curr, u.head) 1 else 0
    else 0
  else
    if u.head < v.head then
      if hv : v.head < v.curr then
        if v.oddFinished = u.oddFinished then
          Finsupp.single (v.head, v.curr) (q ⟨(v.head, v.curr), hv⟩)⁻¹
        else 0
      else
        if v.oddFinished = !u.oddFinished then Finsupp.single (v.head, v.head) 1 else 0
    else 0

/-- Edge linear form from an internal state `u` (layer `n - 1`) to the sink vertex `T` (layer `n`),
incorporating the combinatorial sign `signOfOdd n b'` over all closing transitions. -/
noncomputable def sinkWeight {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (q : StrictPair n → 𝕜) (u : DPState n) : (Fin n × Fin n) →₀ 𝕜 :=
  ∑ c₀' : Fin n, ∑ b' : Bool,
    signOfOdd (𝕜 := 𝕜) n b' • dpStepWeight q u ⟨c₀', c₀', le_rfl, b'⟩

private theorem dpStepWeight_eq_zero_of_not_canStepState {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (q : StrictPair n → 𝕜) {u v : DPState n} (h : ¬ CanStepState u v) :
    dpStepWeight q u v = 0 := by
  unfold CanStepState at h
  unfold dpStepWeight
  by_cases hu : u.head < u.curr
  · simp only [hu, ↓reduceDIte]
    by_cases hvh : v.head = u.head
    · simp only [hvh, ↓reduceIte]
      by_cases hv : v.head < v.curr
      · have hv' : u.head < v.curr := hvh ▸ hv
        simp only [hv', ↓reduceDIte]
        have hne : v.oddFinished ≠ u.oddFinished := fun heq ↦
          h ⟨Or.inl ⟨hu, hvh⟩, Or.inl ⟨hv, heq⟩⟩
        simp only [hne, ↓reduceIte]
      · have hveq : v.head = v.curr := le_antisymm v.le (not_lt.mp hv)
        have hv' : ¬ u.head < v.curr := hvh ▸ hv
        simp only [hv', ↓reduceDIte]
        have hne : v.oddFinished ≠ !u.oddFinished := fun heq ↦
          h ⟨Or.inl ⟨hu, hvh⟩, Or.inr ⟨hveq, heq⟩⟩
        simp only [hne, ↓reduceIte]
    · simp only [hvh, ↓reduceIte]
  · have hueq : u.head = u.curr := le_antisymm u.le (not_lt.mp hu)
    simp only [hu, ↓reduceDIte]
    by_cases hlt : u.head < v.head
    · simp only [hlt, ↓reduceIte]
      by_cases hv : v.head < v.curr
      · simp only [hv, ↓reduceDIte]
        have hne : v.oddFinished ≠ u.oddFinished := fun heq ↦
          h ⟨Or.inr ⟨hueq, hlt⟩, Or.inl ⟨hv, heq⟩⟩
        simp only [hne, ↓reduceIte]
      · have hveq : v.head = v.curr := le_antisymm v.le (not_lt.mp hv)
        simp only [hv, ↓reduceDIte]
        have hne : v.oddFinished ≠ !u.oddFinished := fun heq ↦
          h ⟨Or.inr ⟨hueq, hlt⟩, Or.inr ⟨hveq, heq⟩⟩
        simp only [hne, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]

private def stepPartialClowSeq {n m : ℕ} (v : DPState n)
    (P : PartialClowSeq n (m + 1)) (hstep : CanStepState (P.state (Nat.succ_pos m)) v) :
    {Q : PartialClowSeq n (m + 2) // Q.state (Nat.succ_pos (m + 1)) = v} :=
  match P with
  | .openClow finished head tail htail hheads hlt hlen =>
      have hu : head < tail.getLast htail := hlt _ (List.getLast_mem htail)
      have hvhead : v.head = head := by
        rcases hstep.1 with ⟨_, h⟩ | ⟨heq, _⟩
        · exact h
        · exact absurd heq hu.ne
      if hv : v.head < v.curr then
        have hvc' : head < v.curr := hvhead ▸ hv
        have hodd : v.oddFinished = decide (Odd finished.numClows) := by
          rcases hstep.2 with ⟨_, h⟩ | ⟨heq, _⟩
          · exact h
          · exact absurd heq hv.ne
        ⟨.openClow finished head (tail ++ [v.curr])
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hheads
            (fun x hx ↦ by
              rcases List.mem_append.mp hx with hx | hx
              · exact hlt x hx
              · rwa [List.mem_singleton.mp hx])
            (by simp; omega),
          by ext <;> simp [PartialClowSeq.state, hvhead, hodd]⟩
      else
        have hveq : v.head = v.curr := le_antisymm v.le (not_lt.mp hv)
        have hodd : v.oddFinished = !decide (Odd finished.numClows) := by
          rcases hstep.2 with ⟨hlt', _⟩ | ⟨_, h⟩
          · exact absurd hlt' hv
          · exact h
        ⟨.closed (finished.snocClow
            ⟨head :: tail, List.cons_ne_nil head tail, by simpa using hlt⟩
            (by simpa [Clow.head_def] using hheads))
            (by rw [ClowSeq.snocClow_totalLen, Clow.len_def]; simp; omega),
          by
            rw [PartialClowSeq.state]
            ext
            · simp [Clow.head_def, hvhead]
            · simp [Clow.head_def, hvhead, ← hveq]
            · rw [ClowSeq.snocClow_numClows, hodd]; exact decide_odd_succ _⟩
  | .closed seq hlen =>
      have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (hlen.symm ▸ Nat.succ_pos m)
      have hlt_last : (seq.clows.getLast hne).head < v.head := by
        rcases hstep.1 with ⟨hlt', _⟩ | ⟨_, h⟩
        · exact absurd hlt' (lt_irrefl _)
        · exact h
      have hheads : ∀ c ∈ seq.clows, c.head < v.head := heads_lt_of_getLast_lt hne hlt_last
      if hv : v.head < v.curr then
        have hodd : v.oddFinished = decide (Odd seq.numClows) := by
          rcases hstep.2 with ⟨_, h⟩ | ⟨heq, _⟩
          · exact h
          · exact absurd heq hv.ne
        ⟨.openClow seq v.head [v.curr] (List.cons_ne_nil _ _) hheads
            (fun x hx ↦ by rwa [List.mem_singleton.mp hx]) (by simp [hlen]),
          by ext <;> simp [PartialClowSeq.state, hodd]⟩
      else
        have hveq : v.head = v.curr := le_antisymm v.le (not_lt.mp hv)
        have hodd : v.oddFinished = !decide (Odd seq.numClows) := by
          rcases hstep.2 with ⟨hlt', _⟩ | ⟨_, h⟩
          · exact absurd hlt' hv
          · exact h
        ⟨.closed (seq.snocClow (singletonClow v.head) (by simpa using hheads))
            (by rw [ClowSeq.snocClow_totalLen, singletonClow_len, hlen]),
          by
            rw [PartialClowSeq.state]
            ext
            · simp
            · simp [← hveq]
            · rw [ClowSeq.snocClow_numClows, hodd]; exact decide_odd_succ _⟩

private def prevPartialClowSeq {n m : ℕ} (v : DPState n)
    (Q : PartialClowSeq n (m + 2)) (hv : Q.state (Nat.succ_pos (m + 1)) = v) :
    {P : PartialClowSeq n (m + 1) // CanStepState (P.state (Nat.succ_pos m)) v} :=
  match Q with
  | .openClow finished head tail htail hheads hlt hlen =>
      have hsplit : tail = tail.dropLast ++ [tail.getLast htail] :=
        (List.dropLast_append_getLast htail).symm
      have hdl_len : tail.dropLast.length + 1 = tail.length := by
        simpa using congrArg List.length hsplit.symm
      if hdl : tail.dropLast = [] then
        have hfl : finished.totalLen = m + 1 := by
          have : tail.dropLast.length = 0 := by simp [hdl]
          omega
        have hne : finished.clows ≠ [] := clows_ne_nil_of_totalLen_pos (by omega)
        ⟨.closed finished hfl, by
          subst hv
          refine ⟨Or.inr ⟨rfl, hheads _ (List.getLast_mem hne)⟩,
            Or.inl ⟨hlt _ (List.getLast_mem htail), rfl⟩⟩⟩
      else
        have hdl_lt : ∀ x ∈ tail.dropLast, head < x := fun x hx ↦
          hlt x (hsplit ▸ List.mem_append_left _ hx)
        ⟨.openClow finished head tail.dropLast hdl hheads hdl_lt (by omega), by
          subst hv
          refine ⟨Or.inl ⟨hdl_lt _ (List.getLast_mem hdl), rfl⟩,
            Or.inl ⟨hlt _ (List.getLast_mem htail), rfl⟩⟩⟩
  | .closed seq hlen =>
      have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (by omega)
      let init := seq.clows.dropLast
      let last := seq.clows.getLast hne
      have hsplit : seq.clows = init ++ [last] := (List.dropLast_append_getLast hne).symm
      have hpw := seq.heads_strictMono
      have hinit_pw : (init.map Clow.head).Pairwise (· < ·) := by
        rw [hsplit, List.map_append, List.map_singleton, List.pairwise_append] at hpw
        exact hpw.1
      have hinit_lt : ∀ c ∈ init, c.head < last.head := by
        rw [hsplit, List.map_append, List.map_singleton, List.pairwise_append] at hpw
        intro c hc
        exact hpw.2.2 c.head (List.mem_map_of_mem hc) _ (List.mem_singleton_self _)
      let initSeq : ClowSeq n := ⟨init, hinit_pw⟩
      have htot : initSeq.totalLen + last.len = m + 2 := by
        have h1 : seq.totalLen = initSeq.totalLen + last.len := by
          simp only [ClowSeq.totalLen_def, initSeq, hsplit, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
        omega
      have hnum : seq.numClows = initSeq.numClows + 1 := by
        simp only [ClowSeq.numClows_def, initSeq, hsplit, List.length_append, List.length_singleton]
      if htl : last.verts.tail = [] then
        have hlast_len : last.len = 1 := by
          conv_lhs => rw [Clow.len_def, last.verts_eq_head_cons_tail, htl]
          rfl
        have hinit_len : initSeq.totalLen = m + 1 := by omega
        have hinit_ne : initSeq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (by omega)
        ⟨.closed initSeq hinit_len, by
          subst hv
          refine ⟨Or.inr ⟨rfl, hinit_lt _ (List.getLast_mem hinit_ne)⟩,
            Or.inr ⟨rfl, ?_⟩⟩
          simp only [PartialClowSeq.state, hnum]; exact decide_odd_succ _⟩
      else
        have hlast_len : last.len = last.verts.tail.length + 1 := by
          conv_lhs => rw [Clow.len_def, last.verts_eq_head_cons_tail, List.length_cons]
        ⟨.openClow initSeq last.head last.verts.tail htl hinit_lt last.head_lt_tail (by omega), by
          subst hv
          refine ⟨Or.inl ⟨last.head_lt_tail _ (List.getLast_mem htl), rfl⟩,
            Or.inr ⟨rfl, ?_⟩⟩
          simp only [PartialClowSeq.state, hnum]; exact decide_odd_succ _⟩

private def partialClowSeqStepEquiv {n : ℕ} (m : ℕ) (v : DPState n) :
    {P : PartialClowSeq n (m + 1) // CanStepState (P.state (Nat.succ_pos m)) v} ≃
      {Q : PartialClowSeq n (m + 2) // Q.state (Nat.succ_pos (m + 1)) = v} where
  toFun P := stepPartialClowSeq v P.1 P.2
  invFun Q := prevPartialClowSeq v Q.1 Q.2
  left_inv P := by
    rcases P with ⟨P, hstep⟩
    ext1
    cases P with
    | openClow finished head tail htail hheads hlt hlen =>
        unfold stepPartialClowSeq
        split_ifs with hv
        · dsimp only [prevPartialClowSeq]
          simp only [List.dropLast_concat, htail, ↓reduceDIte]
        · dsimp only [prevPartialClowSeq]
          simp only [ClowSeq.snocClow_clows, List.dropLast_concat, List.getLast_concat,
            List.tail_cons, htail, ↓reduceDIte]
          rfl
    | closed seq hlen =>
        unfold stepPartialClowSeq
        split_ifs with hv
        · dsimp only [prevPartialClowSeq]
          simp only [List.dropLast_singleton, ↓reduceDIte]
        · dsimp only [prevPartialClowSeq]
          simp only [ClowSeq.snocClow_clows, List.dropLast_concat, List.getLast_concat,
            singletonClow_verts, List.tail_cons, ↓reduceDIte]
  right_inv Q := by
    rcases Q with ⟨Q, hv⟩
    ext1
    cases Q with
    | openClow finished head tail htail hheads hlt hlen =>
        have hhd_eq : v.head = head := by rw [← hv]; rfl
        have hcurr_eq : v.curr = tail.getLast htail := by rw [← hv]; rfl
        have hvlt : v.head < v.curr := by
          rw [hhd_eq, hcurr_eq]; exact hlt _ (List.getLast_mem htail)
        dsimp only [prevPartialClowSeq]
        split_ifs with hdl
        · simp only [stepPartialClowSeq, hvlt, ↓reduceDIte]
          have htail_eq : tail = [v.curr] := by
            have := (List.dropLast_append_getLast htail).symm
            rw [hdl, List.nil_append, ← hcurr_eq] at this; exact this
          subst hhd_eq; subst htail_eq; rfl
        · simp only [stepPartialClowSeq, hvlt, ↓reduceDIte]
          have htail_eq : tail.dropLast ++ [v.curr] = tail := by
            rw [hcurr_eq]; exact List.dropLast_append_getLast htail
          congr 1
    | closed seq hlen =>
        have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (by omega)
        have hveq : v.head = v.curr := by rw [← hv]; rfl
        have hnotlt : ¬ v.head < v.curr := by rw [hveq]; exact lt_irrefl _
        have hhd_eq : v.head = (seq.clows.getLast hne).head := by rw [← hv]; rfl
        dsimp only [prevPartialClowSeq]
        split_ifs with htl
        · simp only [stepPartialClowSeq, hnotlt, ↓reduceDIte]
          have hlast_eq : singletonClow v.head = seq.clows.getLast hne := by
            ext1
            rw [(seq.clows.getLast hne).verts_eq_head_cons_tail, htl, hhd_eq]; rfl
          have hclows : seq.clows.dropLast ++ [singletonClow v.head] = seq.clows := by
            rw [hlast_eq]; exact List.dropLast_append_getLast hne
          congr 1; exact ClowSeq.ext hclows
        · simp only [stepPartialClowSeq, hnotlt, ↓reduceDIte]
          have hlast_eq : (⟨(seq.clows.getLast hne).head :: (seq.clows.getLast hne).verts.tail,
              List.cons_ne_nil _ _, (seq.clows.getLast hne).head_lt_tail⟩ : Clow n) =
              seq.clows.getLast hne := by
            ext1; exact (seq.clows.getLast hne).verts_eq_head_cons_tail.symm
          have hclows : seq.clows.dropLast ++
              [⟨(seq.clows.getLast hne).head :: (seq.clows.getLast hne).verts.tail,
                List.cons_ne_nil _ _, (seq.clows.getLast hne).head_lt_tail⟩] = seq.clows := by
            rw [hlast_eq]; exact List.dropLast_append_getLast hne
          congr 1; exact ClowSeq.ext hclows

private theorem pweightQ_stepPartialClowSeq {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n m : ℕ} {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (M : Matrix (Fin n) (Fin n) A)
    (v : DPState n) (P : PartialClowSeq n (m + 1))
    (hstep : CanStepState (P.state (Nat.succ_pos m)) v) :
    pweightQ q M (stepPartialClowSeq v P hstep).1 =
      pweightQ q M P *
        AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
          (dpStepWeight q (P.state (Nat.succ_pos m)) v) := by
  cases P with
  | openClow finished head tail htail hheads hlt hlen =>
      have hu : head < tail.getLast htail := hlt _ (List.getLast_mem htail)
      have hstep' : CanStepState ⟨head, tail.getLast htail, hu.le,
          decide (Odd finished.numClows)⟩ v := hstep
      unfold CanStepState at hstep'
      dsimp only [DPState.head, DPState.curr, DPState.oddFinished] at hstep'
      have hvhead : v.head = head := hstep'.1.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hu.ne)
      unfold stepPartialClowSeq dpStepWeight
      simp only [PartialClowSeq.state, hu, ↓reduceDIte, hvhead, ↓reduceIte]
      by_cases hv : v.head < v.curr
      · have hodd : v.oddFinished = decide (Odd finished.numClows) :=
          hstep'.2.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hv.ne)
        have hv' : head < v.curr := hvhead ▸ hv
        simp only [hv', hodd, ↓reduceDIte, ↓reduceIte,
          AlgebraicBranchingProgram.evalLinearForm_single]
        exact pweightQ_extend q M finished head tail htail hheads hlt hlen v.curr hv'
      · have hodd : v.oddFinished = !decide (Odd finished.numClows) :=
          hstep'.2.elim (fun h ↦ absurd h.1 hv) (fun h ↦ h.2)
        have hv' : ¬ head < v.curr := hvhead ▸ hv
        simp only [hv', hodd, ↓reduceDIte, ↓reduceIte,
          AlgebraicBranchingProgram.evalLinearForm_single, one_smul]
        exact pweightQ_close hq M finished head tail htail hheads hlt hlen
  | closed seq hlen =>
      have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (hlen.symm ▸ Nat.succ_pos m)
      have hstep' : CanStepState ⟨(seq.clows.getLast hne).head, (seq.clows.getLast hne).head,
          le_rfl, decide (Odd seq.numClows)⟩ v := hstep
      unfold CanStepState at hstep'
      dsimp only [DPState.head, DPState.curr, DPState.oddFinished] at hstep'
      have hlt_last : (seq.clows.getLast hne).head < v.head :=
        hstep'.1.elim (fun h ↦ absurd h.1 (lt_irrefl _)) (fun h ↦ h.2)
      unfold stepPartialClowSeq dpStepWeight
      simp only [PartialClowSeq.state, lt_irrefl, ↓reduceDIte, hlt_last, ↓reduceIte]
      by_cases hv : v.head < v.curr
      · have hodd : v.oddFinished = decide (Odd seq.numClows) := by
          rcases hstep'.2 with ⟨_, h⟩ | ⟨heq, _⟩
          · exact h
          · exact absurd heq hv.ne
        simp only [hv, hodd, ↓reduceDIte, ↓reduceIte,
          AlgebraicBranchingProgram.evalLinearForm_single]
        exact pweightQ_openNew q M seq hlen v.head v.curr (heads_lt_of_getLast_lt hne hlt_last) hv
      · have hodd : v.oddFinished = !decide (Odd seq.numClows) := by
          rcases hstep'.2 with ⟨hlt', _⟩ | ⟨_, h⟩
          · exact absurd hlt' hv
          · exact h
        simp only [hv, hodd, ↓reduceDIte, ↓reduceIte,
          AlgebraicBranchingProgram.evalLinearForm_single, one_smul]
        exact pweightQ_appendSingleton q M seq hlen v.head (heads_lt_of_getLast_lt hne hlt_last)

private theorem sum_dpStepWeight_eq_sum_partialClowSeq {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (M : Matrix (Fin n) (Fin n) A) (m : ℕ) (v : DPState n) :
    (∑ u : DPState n,
      (∑ P : {P : PartialClowSeq n (m + 1) // P.state (Nat.succ_pos m) = u},
        pweightQ q M P.1) *
        AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2) (dpStepWeight q u v)) =
      ∑ Q : {Q : PartialClowSeq n (m + 2) // Q.state (Nat.succ_pos (m + 1)) = v},
        pweightQ q M Q.1 := by
  classical
  have hcollapse :
      (∑ u : DPState n,
        (∑ P : {P : PartialClowSeq n (m + 1) // P.state (Nat.succ_pos m) = u},
          pweightQ q M P.1) *
          AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2) (dpStepWeight q u v)) =
        ∑ P : PartialClowSeq n (m + 1),
          pweightQ q M P *
            AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
              (dpStepWeight q (P.state (Nat.succ_pos m)) v) := by
    have h1 : ∀ u : DPState n,
        (∑ P : {P : PartialClowSeq n (m + 1) // P.state (Nat.succ_pos m) = u},
          pweightQ q M P.1) *
          AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2) (dpStepWeight q u v) =
          ∑ P ∈ Finset.univ.filter (fun P : PartialClowSeq n (m + 1) ↦
            P.state (Nat.succ_pos m) = u),
            pweightQ q M P *
              AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
                (dpStepWeight q (P.state (Nat.succ_pos m)) v) := fun u ↦ by
      rw [Finset.sum_mul, ← Finset.sum_subtype
        (Finset.univ.filter fun P : PartialClowSeq n (m + 1) ↦ P.state (Nat.succ_pos m) = u)
        (fun _ ↦ by simp)
        (fun P ↦ pweightQ q M P *
          AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2) (dpStepWeight q u v))]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [(Finset.mem_filter.mp hP).2]
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hcollapse, ← Fintype.sum_subtype_add_sum_subtype
    (fun P : PartialClowSeq n (m + 1) ↦ CanStepState (P.state (Nat.succ_pos m)) v)]
  have hzero :
      (∑ P : {P : PartialClowSeq n (m + 1) // ¬ CanStepState (P.state (Nat.succ_pos m)) v},
        pweightQ q M P.1 *
          AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
            (dpStepWeight q (P.1.state (Nat.succ_pos m)) v)) = 0 :=
    Finset.sum_eq_zero fun P _ ↦ by
      rw [dpStepWeight_eq_zero_of_not_canStepState q P.2,
        AlgebraicBranchingProgram.evalLinearForm_zero, mul_zero]
  rw [hzero, add_zero]
  refine Fintype.sum_equiv (partialClowSeqStepEquiv m v) _ _ fun P ↦ ?_
  exact (pweightQ_stepPartialClowSeq hq M v P.1 P.2).symm

private theorem evalLinearForm_sourceWeight_eq_sum_partialClowSeq {𝕜 A : Type*} [Field 𝕜]
    [Ring A] [Algebra 𝕜 A] {n : ℕ} (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (v : DPState n) :
    AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2) (sourceWeight q v) =
      ∑ P : {P : PartialClowSeq n 1 // P.state Nat.one_pos = v}, pweightQ q M P.1 := by
  unfold sourceWeight
  by_cases hv : v.head < v.curr
  · simp only [hv, ↓reduceDIte]
    cases hb : v.oddFinished
    · simp only [↓reduceIte, AlgebraicBranchingProgram.evalLinearForm_single]
      let P₀ : {P : PartialClowSeq n 1 // P.state Nat.one_pos = v} :=
        ⟨.openClow ⟨[], List.Pairwise.nil⟩ v.head [v.curr] (List.cons_ne_nil _ _)
          (fun _ h ↦ absurd h List.not_mem_nil)
          (fun x hx ↦ by rwa [List.mem_singleton.mp hx]) (by simp [ClowSeq.totalLen_def]),
          by ext <;> simp [PartialClowSeq.state, ClowSeq.numClows_def, hb]⟩
      have huniq : ∀ P : {P : PartialClowSeq n 1 // P.state Nat.one_pos = v}, P = P₀ := by
        rintro ⟨P, hP⟩; ext1
        cases P with
        | closed seq hlen =>
            have hne : v.head ≠ v.curr := hv.ne
            exact absurd (by rw [← hP]; rfl) hne
        | openClow finished head tail htail hheads hlt hlen =>
            have htl_pos : 0 < tail.length := List.length_pos_of_ne_nil htail
            have hfl : finished.totalLen = 0 := by omega
            have htlen : tail.length = 1 := by omega
            have hf_nil : finished = ⟨[], List.Pairwise.nil⟩ :=
              ClowSeq.ext (clows_eq_nil_of_totalLen_eq_zero hfl)
            have hhd : head = v.head := by rw [← hP]; rfl
            have hlast : tail.getLast htail = v.curr := by rw [← hP]; rfl
            obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp htlen
            have hx : x = v.curr := by simpa using hlast
            subst hf_nil; subst hhd; subst hx; rfl
      let _ : Unique {P : PartialClowSeq n 1 // P.state Nat.one_pos = v} := ⟨⟨P₀⟩, huniq⟩
      rw [Fintype.sum_unique]
      change (q ⟨(v.head, v.curr), hv⟩)⁻¹ • M v.head v.curr = pweightQ q M P₀.1
      dsimp only [P₀]
      rw [pweightQ_openClow, openClowScalar_def, openClowArcs_def]
      simp [hv]
    · simp only [Bool.true_eq_false, ↓reduceIte, AlgebraicBranchingProgram.evalLinearForm_zero]
      symm
      refine Finset.sum_eq_zero fun P _ ↦ False.elim ?_
      rcases P with ⟨P, hP⟩
      cases P with
      | closed _ _ => exact hv.ne (by rw [← hP]; rfl)
      | openClow finished head tail htail _ _ hlen =>
          have htl_pos : 0 < tail.length := List.length_pos_of_ne_nil htail
          have hf_nil : finished.clows = [] := clows_eq_nil_of_totalLen_eq_zero (by omega)
          have hodd : v.oddFinished = false := by
            rw [← hP]; simp [PartialClowSeq.state, ClowSeq.numClows_def, hf_nil]
          rw [hb] at hodd; exact Bool.noConfusion hodd
  · have hveq : v.head = v.curr := le_antisymm v.le (not_lt.mp hv)
    simp only [hv, ↓reduceDIte]
    cases hb : v.oddFinished
    · simp only [Bool.false_eq_true, ↓reduceIte, AlgebraicBranchingProgram.evalLinearForm_zero]
      symm
      refine Finset.sum_eq_zero fun P _ ↦ False.elim ?_
      rcases P with ⟨P, hP⟩
      cases P with
      | openClow _ _ _ htail _ hlt _ =>
          exact (hlt _ (List.getLast_mem htail)).ne
            ((congrArg DPState.head hP).trans (hveq.trans (congrArg DPState.curr hP).symm))
      | closed seq hlen =>
          have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (by omega)
          obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
          have hsum : c.len + (cs.map Clow.len).sum = 1 := by
            simpa [ClowSeq.totalLen_def, hcs] using hlen
          have hcs_nil : cs = [] := by
            have h0 : (cs.map Clow.len).sum = 0 := by have := c.len_pos; omega
            rcases cs with _ | ⟨d, ds⟩
            · rfl
            · simp only [List.map_cons, List.sum_cons] at h0; have := d.len_pos; omega
          subst hcs_nil
          have hodd : v.oddFinished = true := by
            rw [← hP]; simp [PartialClowSeq.state, ClowSeq.numClows_def, hcs]
          rw [hb] at hodd; exact Bool.noConfusion hodd
    · simp only [↓reduceIte, AlgebraicBranchingProgram.evalLinearForm_single, one_smul]
      let P₀ : {P : PartialClowSeq n 1 // P.state Nat.one_pos = v} :=
        ⟨.closed ⟨[singletonClow v.head], List.pairwise_singleton _ _⟩
          (by simp [ClowSeq.totalLen_def, singletonClow_len]),
          by ext <;> simp [PartialClowSeq.state, ClowSeq.numClows_def, hveq, hb]⟩
      have huniq : ∀ P : {P : PartialClowSeq n 1 // P.state Nat.one_pos = v}, P = P₀ := by
        rintro ⟨P, hP⟩; ext1
        cases P with
        | openClow _ _ _ htail _ hlt _ =>
            exact absurd
              ((congrArg DPState.head hP).trans (hveq.trans (congrArg DPState.curr hP).symm))
              (hlt _ (List.getLast_mem htail)).ne
        | closed seq hlen =>
            have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (by omega)
            obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
            have hsum : c.len + (cs.map Clow.len).sum = 1 := by
              simpa [ClowSeq.totalLen_def, hcs] using hlen
            have hc1 : c.len = 1 := by have := c.len_pos; omega
            have hcs_nil : cs = [] := by
              have h0 : (cs.map Clow.len).sum = 0 := by omega
              rcases cs with _ | ⟨d, ds⟩
              · rfl
              · simp only [List.map_cons, List.sum_cons] at h0; have := d.len_pos; omega
            subst hcs_nil
            have hhd : c.head = v.head := by
              have := congrArg DPState.head hP
              simpa [PartialClowSeq.state, hcs] using this
            have hc_eq : c = singletonClow v.head := by
              ext1
              obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by rwa [← Clow.len_def])
              have ha_eq : a = v.head := by
                rw [← hhd, Clow.head_def]; simp [ha]
              rw [ha, ha_eq]; rfl
            have hseq : seq = ⟨[singletonClow v.head], List.pairwise_singleton _ _⟩ :=
              ClowSeq.ext (by rw [hcs, hc_eq])
            subst hseq; rfl
      let _ : Unique {P : PartialClowSeq n 1 // P.state Nat.one_pos = v} := ⟨⟨P₀⟩, huniq⟩
      rw [Fintype.sum_unique]
      change M v.head v.head = pweightQ q M P₀.1
      dsimp only [P₀]
      rw [pweightQ_closed, List.map_singleton, List.prod_singleton, clowBqWeight_singletonClow]

/-! ### The Mahajan–Vinay dynamic programming ABP and Lemma 4.4 (`lem:DP`) -/

/-- Layer vertex type of `valiantABP`: `Unit` at the source (`i = 0`) and sink (`i = n`), and
`DPState n` at every internal layer `0 < i < n`. -/
@[expose]
def ValiantVertex (n : ℕ) (i : Fin (n + 1)) : Type :=
  if i.val = 0 ∨ i.val = n then Unit else DPState n

/-- Canonical equivalence between `DPState n` and `ValiantVertex n i` at any internal layer
`0 < i < n`. -/
def dpStateEquivVertex {n : ℕ} {i : Fin (n + 1)} (h0 : i.val ≠ 0) (hn : i.val ≠ n) :
    DPState n ≃ ValiantVertex n i :=
  Equiv.cast (by simp [ValiantVertex, h0, hn])

/-- Finiteness of each vertex layer of `valiantABP`. -/
instance instFintypeValiantVertex (n : ℕ) (i : Fin (n + 1)) :
    Fintype (ValiantVertex n i) := by
  unfold ValiantVertex; split_ifs <;> infer_instance

/-- Uniqueness of the source vertex layer of `valiantABP`. -/
instance instUniqueValiantVertexZero (n : ℕ) : Unique (ValiantVertex n 0) := by
  unfold ValiantVertex; simp only [Fin.val_zero, true_or, ↓reduceIte]; infer_instance

/-- Uniqueness of the sink vertex layer of `valiantABP`. -/
instance instUniqueValiantVertexLast (n : ℕ) : Unique (ValiantVertex n (Fin.last n)) := by
  unfold ValiantVertex; simp only [Fin.val_last, or_true, ↓reduceIte]; infer_instance

/-- Edge linear form of `valiantABP` from layer `i` to layer `i + 1`. -/
noncomputable def valiantEdgeWeight {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (q : StrictPair n → 𝕜) (i : Fin n)
    (u : ValiantVertex n i.castSucc) (v : ValiantVertex n i.succ) : (Fin n × Fin n) →₀ 𝕜 :=
  if _ : i.val = 0 then
    if h1 : i.val + 1 = n then
      Finsupp.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1
    else
      sourceWeight q ((dpStateEquivVertex (i := i.succ) (by simp) (by simpa)).symm v)
  else
    let u' := (dpStateEquivVertex (i := i.castSucc) (by simpa) (by simp; omega)).symm u
    if _ : i.val + 1 = n then
      sinkWeight q u'
    else
      dpStepWeight q u' ((dpStateEquivVertex (i := i.succ) (by simp) (by simpa)).symm v)

/-- The homogeneous degree-`n` Mahajan–Vinay dynamic programming algebraic branching program
computing `vdetQ q` universally in `FreeMatrixAlg 𝕜 n` (Lemma 4.4 `\label{lem:DP}`). -/
@[expose]
noncomputable def valiantABP (𝕜 : Type*) [Field 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    AlgebraicBranchingProgram 𝕜 (Fin n × Fin n) n where
  Vertex := ValiantVertex n
  fintypeVertex := instFintypeValiantVertex n
  uniqueSource := instUniqueValiantVertexZero n
  uniqueSink := instUniqueValiantVertexLast n
  edgeWeight := valiantEdgeWeight q

/-- For `n = 0`, `valiantABP 𝕜 0 q` has size `1`. -/
theorem size_valiantABP_zero (𝕜 : Type*) [Field 𝕜] (q : StrictPair 0 → 𝕜) :
    (valiantABP 𝕜 0 q).size = 1 := by
  rw [AlgebraicBranchingProgram.size_eq_sum, Fin.sum_univ_one]
  exact Fintype.card_unique

/-- For `n = 1`, `valiantABP 𝕜 1 q` has size `2`. -/
theorem size_valiantABP_one (𝕜 : Type*) [Field 𝕜] (q : StrictPair 1 → 𝕜) :
    (valiantABP 𝕜 1 q).size = 2 := by
  rw [AlgebraicBranchingProgram.size_eq_sum, Fin.sum_univ_two]
  have h0 : Fintype.card ((valiantABP 𝕜 1 q).Vertex 0) = 1 := Fintype.card_unique
  have h1 : Fintype.card ((valiantABP 𝕜 1 q).Vertex (Fin.last 1)) = 1 := Fintype.card_unique
  exact congrArg₂ (· + ·) h0 h1

/-- Exact vertex count of `valiantABP 𝕜 n q` for `n ≥ 2`: `2 + (n - 1) * (n * (n + 1))`. -/
theorem size_valiantABP_eq (𝕜 : Type*) [Field 𝕜] {n : ℕ} (hn : 2 ≤ n) (q : StrictPair n → 𝕜) :
    (valiantABP 𝕜 n q).size = 2 + (n - 1) * (n * (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [AlgebraicBranchingProgram.size_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hfirst : Fintype.card ((valiantABP 𝕜 (m + 1) q).Vertex 0) = 1 := Fintype.card_unique
  have hlast : Fintype.card ((valiantABP 𝕜 (m + 1) q).Vertex (Fin.last m).succ) = 1 := by
    have heq : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [heq]; exact Fintype.card_unique
  have hmid : ∀ i : Fin m,
      Fintype.card ((valiantABP 𝕜 (m + 1) q).Vertex i.castSucc.succ) = (m + 1) * (m + 2) :=
    fun i ↦ (Fintype.card_congr
      (dpStateEquivVertex (n := m + 1) (i := i.castSucc.succ) (by simp)
        (by simp; omega)).symm).trans (card_dpState (m + 1))
  simp_rw [hfirst, hlast, hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Nat.add_sub_cancel]; ring

/-- Cubic size bound: for `n ≥ 2`, `(valiantABP 𝕜 n q).size ≤ n ^ 3`. -/
theorem size_valiantABP_le_cube (𝕜 : Type*) [Field 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (q : StrictPair n → 𝕜) : (valiantABP 𝕜 n q).size ≤ n ^ 3 := by
  rw [size_valiantABP_eq 𝕜 hn q]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
  have hcube : (m + 2) ^ 3 = (m + 1) * ((m + 2) * (m + 2 + 1)) + (m + 2) := by ring
  rw [hsub, hcube]
  omega

/-- Explicit $O(n^3)$ size bound for all `n ≥ 1`: `(valiantABP 𝕜 n q).size ≤ 2 * n ^ 3`. -/
theorem size_valiantABP_le (𝕜 : Type*) [Field 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (q : StrictPair n → 𝕜) : (valiantABP 𝕜 n q).size ≤ 2 * n ^ 3 := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · rw [size_valiantABP_one]; norm_num
  · exact (size_valiantABP_le_cube 𝕜 h2 q).trans (by omega)

/-- Uniform size bound for all `n : ℕ`: `(valiantABP 𝕜 n q).size ≤ n ^ 3 + 1`. -/
theorem size_valiantABP_le_succ (𝕜 : Type*) [Field 𝕜] (n : ℕ) (q : StrictPair n → 𝕜) :
    (valiantABP 𝕜 n q).size ≤ n ^ 3 + 1 := by
  rcases n with _ | _ | m
  · rw [size_valiantABP_zero]; norm_num
  · rw [size_valiantABP_one]; norm_num
  · exact (size_valiantABP_le_cube 𝕜 (by omega) q).trans (Nat.le_succ _)

private theorem evalLinearForm_sum {𝕜 A ι X : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    (val : X → A) (s : Finset ι) (f : ι → (X →₀ 𝕜)) :
    AlgebraicBranchingProgram.evalLinearForm val (∑ i ∈ s, f i) =
      ∑ i ∈ s, AlgebraicBranchingProgram.evalLinearForm val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        AlgebraicBranchingProgram.evalLinearForm_add, ih]

/-- Dynamic programming vertex-value invariant (`main.tex:2040-2043`): for everywhere-nonzero `q`,
every internal layer `1 ≤ ℓ < n`, and every state `v : DPState n`, the recursive DP value
`(valiantABP 𝕜 n q).vertexVal` at `(ℓ, v)` equals the sum of `pweightQ q M P` over all partial
clow sequences `P` of length `ℓ` reaching state `v`. -/
theorem valiantABP_vertexVal_eq_sum_pweightQ {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (M : Matrix (Fin n) (Fin n) A)
    {ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓ_lt : ℓ < n) (v : DPState n) :
    (valiantABP 𝕜 n q).vertexVal (fun p ↦ M p.1 p.2) ⟨ℓ, by omega⟩
        (dpStateEquivVertex (i := ⟨ℓ, by omega⟩) (by simp; omega) (by simp; omega) v) =
      ∑ P : {P : PartialClowSeq n ℓ // P.state (by omega) = v}, pweightQ q M P.1 := by
  induction ℓ generalizing v with
  | zero => omega
  | succ k ih =>
      rcases k with _ | m
      · have hidx : (⟨0 + 1, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ := rfl
        have hstep :
            (valiantABP 𝕜 n q).vertexVal (fun p ↦ M p.1 p.2) ⟨0 + 1, by omega⟩
              (dpStateEquivVertex (i := ⟨0 + 1, by omega⟩) (by simp) (by simp; omega) v) =
              ∑ u : (valiantABP 𝕜 n q).Vertex 0,
                (valiantABP 𝕜 n q).vertexVal (fun p ↦ M p.1 p.2) 0 u *
                  AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
                    ((valiantABP 𝕜 n q).edgeWeight ⟨0, by omega⟩ u
                      (dpStateEquivVertex (i := ⟨0 + 1, by omega⟩) (by simp) (by simp; omega) v)) :=
          (valiantABP 𝕜 n q).vertexVal_succ (fun p ↦ M p.1 p.2) ⟨0, by omega⟩ _
        rw [hstep, Fintype.sum_unique, AlgebraicBranchingProgram.vertexVal_zero, one_mul]
        change AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
          (valiantEdgeWeight q ⟨0, by omega⟩ (default : ValiantVertex n 0)
            (dpStateEquivVertex (i := (⟨0, by omega⟩ : Fin n).succ) (by simp)
              (by simp; omega) v)) = _
        have h1 : (0 : ℕ) + 1 ≠ n := by omega
        simp only [valiantEdgeWeight, ↓reduceDIte, h1, Equiv.symm_apply_apply]
        exact evalLinearForm_sourceWeight_eq_sum_partialClowSeq q M v
      · have hstep :
            (valiantABP 𝕜 n q).vertexVal (fun p ↦ M p.1 p.2) ⟨m + 1 + 1, by omega⟩
              (dpStateEquivVertex (i := ⟨m + 1 + 1, by omega⟩) (by simp) (by simp; omega) v) =
              ∑ u : (valiantABP 𝕜 n q).Vertex (⟨m + 1, by omega⟩ : Fin n).castSucc,
                (valiantABP 𝕜 n q).vertexVal (fun p ↦ M p.1 p.2)
                  (⟨m + 1, by omega⟩ : Fin n).castSucc u *
                  AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
                    ((valiantABP 𝕜 n q).edgeWeight ⟨m + 1, by omega⟩ u
                      (dpStateEquivVertex (i := ⟨m + 1 + 1, by omega⟩) (by simp)
                        (by simp; omega) v)) :=
          (valiantABP 𝕜 n q).vertexVal_succ (fun p ↦ M p.1 p.2) ⟨m + 1, by omega⟩ _
        rw [hstep]
        let e := dpStateEquivVertex (n := n) (i := (⟨m + 1, by omega⟩ : Fin n).castSucc)
          (by simp) (by simp; omega)
        refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm.trans
          (sum_dpStepWeight_eq_sum_partialClowSeq hq M m v)
        symm
        change (valiantABP 𝕜 n q).vertexVal (fun p ↦ M p.1 p.2) ⟨m + 1, by omega⟩ (e u) *
          AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
            (valiantEdgeWeight q ⟨m + 1, by omega⟩ (e u)
              (dpStateEquivVertex (i := (⟨m + 1, by omega⟩ : Fin n).succ) (by simp)
                (by simp; omega) v)) = _
        rw [ih (by omega) (by omega) u]
        have h0 : (m + 1 : ℕ) ≠ 0 := by omega
        have h1 : (m + 1 : ℕ) + 1 ≠ n := by omega
        simp only [valiantEdgeWeight, h0, h1, ↓reduceDIte, e, Equiv.symm_apply_apply]

/-- Main algebra evaluation theorem: for everywhere-nonzero `q`, `valiantABP 𝕜 n q` evaluates on
any matrix `M` over any associative unital `𝕜`-algebra `A` to `vdetQ q M`. -/
theorem valiantABP_evalAlgebra {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (M : Matrix (Fin n) (Fin n) A) :
    (valiantABP 𝕜 n q).evalAlgebra (fun p ↦ M p.1 p.2) = vdetQ q M := by
  rw [AlgebraicBranchingProgram.evalAlgebra_eq_vertexVal_sink]
  rcases n with _ | _ | m
  · change (valiantABP 𝕜 0 q).vertexVal (fun p ↦ M p.1 p.2) 0 default = vdetQ q M
    rw [AlgebraicBranchingProgram.vertexVal_zero, vdetQ_def]
    let C₀ : ClowSeqN 0 := ⟨⟨[], List.Pairwise.nil⟩, rfl⟩
    have huniq : ∀ C : ClowSeqN 0, C = C₀ := fun ⟨seq, hlen⟩ ↦
      Subtype.ext (ClowSeq.ext (clows_eq_nil_of_totalLen_eq_zero hlen))
    let _ : Unique (ClowSeqN 0) := ⟨⟨C₀⟩, huniq⟩
    rw [Fintype.sum_unique]
    change (1 : A) = (C₀.1.sign : ℤ) • clowSeqBqWeight q M C₀.1
    rw [clowSeqBqWeight_of_clows_nil q M rfl, ClowSeq.sign_def]
    simp [C₀, ClowSeq.totalLen_def, ClowSeq.numClows_def]
  · have hstep :
        (valiantABP 𝕜 1 q).vertexVal (fun p ↦ M p.1 p.2) (Fin.last 1) default =
          ∑ u : (valiantABP 𝕜 1 q).Vertex 0,
            (valiantABP 𝕜 1 q).vertexVal (fun p ↦ M p.1 p.2) 0 u *
              AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
                ((valiantABP 𝕜 1 q).edgeWeight 0 u (default : ValiantVertex 1 (Fin.last 1))) :=
      (valiantABP 𝕜 1 q).vertexVal_succ (fun p ↦ M p.1 p.2) 0
        (default : ValiantVertex 1 (Fin.last 1))
    rw [hstep, Fintype.sum_unique, AlgebraicBranchingProgram.vertexVal_zero, one_mul]
    change AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
      (valiantEdgeWeight q (0 : Fin 1) (default : ValiantVertex 1 0)
        (default : ValiantVertex 1 (Fin.last 1))) = _
    simp only [valiantEdgeWeight, Fin.val_zero, zero_add, ↓reduceDIte,
      AlgebraicBranchingProgram.evalLinearForm_single, one_smul]
    rw [vdetQ_def]
    let C₁ : ClowSeqN 1 := ⟨⟨[singletonClow (0 : Fin 1)], List.pairwise_singleton _ _⟩, rfl⟩
    have huniq : ∀ C : ClowSeqN 1, C = C₁ := fun ⟨seq, hlen⟩ ↦ by
      have hne : seq.clows ≠ [] := clows_ne_nil_of_totalLen_pos (by omega)
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
      have hsum : c.len + (cs.map Clow.len).sum = 1 := by
        simpa [ClowSeq.totalLen_def, hcs] using hlen
      have hc1 : c.len = 1 := by have := c.len_pos; omega
      have hcs_nil : cs = [] := by
        have h0 : (cs.map Clow.len).sum = 0 := by omega
        rcases cs with _ | ⟨d, ds⟩; · rfl
        · simp only [List.map_cons, List.sum_cons] at h0; have := d.len_pos; omega
      subst hcs_nil
      have hc_eq : c = singletonClow (0 : Fin 1) := by
        ext1
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by rwa [← Clow.len_def])
        rw [ha, Fin.eq_zero a]; rfl
      exact Subtype.ext (ClowSeq.ext (by rw [hcs, hc_eq]))
    let _ : Unique (ClowSeqN 1) := ⟨⟨C₁⟩, huniq⟩
    rw [Fintype.sum_unique]
    change M 0 0 = (C₁.1.sign : ℤ) • clowSeqBqWeight q M C₁.1
    rw [clowSeqBqWeight_of_clows_singleton q M (c := singletonClow 0) rfl,
      clowBqWeight_singletonClow, ClowSeq.sign_def]
    simp [C₁, ClowSeq.totalLen_def, ClowSeq.numClows_def]
  · have hstep :
        (valiantABP 𝕜 (m + 2) q).vertexVal (fun p ↦ M p.1 p.2) (Fin.last (m + 2)) default =
          ∑ u : (valiantABP 𝕜 (m + 2) q).Vertex (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc,
            (valiantABP 𝕜 (m + 2) q).vertexVal (fun p ↦ M p.1 p.2)
              (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc u *
              AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
                ((valiantABP 𝕜 (m + 2) q).edgeWeight ⟨m + 1, by omega⟩ u
                  (default : ValiantVertex (m + 2) (Fin.last (m + 2)))) :=
      (valiantABP 𝕜 (m + 2) q).vertexVal_succ (fun p ↦ M p.1 p.2) ⟨m + 1, by omega⟩
        (default : ValiantVertex (m + 2) (Fin.last (m + 2)))
    rw [hstep]
    let e := dpStateEquivVertex (n := m + 2)
      (i := (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc) (by simp) (by simp)
    trans (∑ u : DPState (m + 2),
      (∑ P : {P : PartialClowSeq (m + 2) (m + 1) // P.state (Nat.succ_pos m) = u},
        pweightQ q M P.1) *
        AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2) (sinkWeight q u))
    · refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm
      symm
      change (valiantABP 𝕜 (m + 2) q).vertexVal (fun p ↦ M p.1 p.2) ⟨m + 1, by omega⟩ (e u) *
        AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
          (valiantEdgeWeight q ⟨m + 1, by omega⟩ (e u)
            (default : ValiantVertex (m + 2) (Fin.last (m + 2)))) = _
      rw [valiantABP_vertexVal_eq_sum_pweightQ hq M (by omega) (by omega) u]
      simp only [valiantEdgeWeight, Nat.succ_ne_zero, ↓reduceDIte, e, Equiv.symm_apply_apply]
    have hsink : ∀ u : DPState (m + 2),
        AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2) (sinkWeight q u) =
          ∑ c₀' : Fin (m + 2), ∑ b' : Bool,
            signOfOdd (𝕜 := 𝕜) (m + 2) b' •
              AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
                (dpStepWeight q u ⟨c₀', c₀', le_rfl, b'⟩) := fun u ↦ by
      unfold sinkWeight
      simp_rw [evalLinearForm_sum, AlgebraicBranchingProgram.evalLinearForm_smul]
    simp_rw [hsink, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    have hswap : ∀ c₀' : Fin (m + 2),
        (∑ u : DPState (m + 2), ∑ b' : Bool,
          signOfOdd (𝕜 := 𝕜) (m + 2) b' •
            ((∑ P : {P : PartialClowSeq (m + 2) (m + 1) // P.state (Nat.succ_pos m) = u},
                pweightQ q M P.1) *
              AlgebraicBranchingProgram.evalLinearForm (fun p ↦ M p.1 p.2)
                (dpStepWeight q u ⟨c₀', c₀', le_rfl, b'⟩))) =
          ∑ b' : Bool, signOfOdd (𝕜 := 𝕜) (m + 2) b' •
            ∑ Q : {Q : PartialClowSeq (m + 2) (m + 2) //
                Q.state (Nat.succ_pos (m + 1)) = ⟨c₀', c₀', le_rfl, b'⟩},
              pweightQ q M Q.1 := fun c₀' ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [← Finset.smul_sum, sum_dpStepWeight_eq_sum_partialClowSeq hq M m ⟨c₀', c₀', le_rfl, b'⟩]
    simp_rw [hswap, Finset.smul_sum]
    simp_rw [← Fintype.sum_sigma']
    let eClosed :
        (Σ c₀' : Fin (m + 2), Σ b' : Bool,
          {Q : PartialClowSeq (m + 2) (m + 2) //
            Q.state (Nat.succ_pos (m + 1)) = ⟨c₀', c₀', le_rfl, b'⟩}) ≃ ClowSeqN (m + 2) :=
      { toFun := fun ⟨c₀', b', Q, hQ⟩ ↦
          closedPartialClowSeqEquivClowSeqN (m + 2)
            ⟨Q, (Q.isClosed_iff_state_head_eq_curr (Nat.succ_pos (m + 1))).mpr (by rw [hQ])⟩
        invFun := fun C ↦
          let P := (closedPartialClowSeqEquivClowSeqN (m + 2)).symm C
          let st := P.1.state (Nat.succ_pos (m + 1))
          have hst : st.head = st.curr :=
            (P.1.isClosed_iff_state_head_eq_curr (Nat.succ_pos (m + 1))).mp P.2
          ⟨st.head, st.oddFinished, P.1, by ext <;> simp [st, hst]⟩
        left_inv := fun ⟨c₀', b', Q, hQ⟩ ↦ by
          have hcl : Q.IsClosed :=
            (Q.isClosed_iff_state_head_eq_curr (Nat.succ_pos (m + 1))).mpr (by rw [hQ])
          have hsymm : (closedPartialClowSeqEquivClowSeqN (m + 2)).symm
              (closedPartialClowSeqEquivClowSeqN (m + 2) ⟨Q, hcl⟩) = ⟨Q, hcl⟩ :=
            Equiv.symm_apply_apply _ _
          have h1 : (Q.state (Nat.succ_pos (m + 1))).head = c₀' := congrArg DPState.head hQ
          have h2 : (Q.state (Nat.succ_pos (m + 1))).oddFinished = b' :=
            congrArg DPState.oddFinished hQ
          dsimp only; rw [hsymm]; cases h1; cases h2; rfl
        right_inv := fun C ↦ Equiv.apply_symm_apply (closedPartialClowSeqEquivClowSeqN (m + 2)) C }
    rw [vdetQ_def]
    refine Fintype.sum_equiv eClosed _ _ fun ⟨c₀', b', Q, hQ⟩ ↦ ?_
    cases Q with
    | openClow _ _ _ htail _ hlt _ =>
        exact absurd ((congrArg DPState.head hQ).trans (congrArg DPState.curr hQ).symm)
          (hlt _ (List.getLast_mem htail)).ne
    | closed seq hlen =>
        have hb' : b' = decide (Odd seq.numClows) := by
          have := congrArg DPState.oddFinished hQ
          simpa [PartialClowSeq.state] using this.symm
        change signOfOdd (𝕜 := 𝕜) (m + 2) b' • pweightQ q M (PartialClowSeq.closed seq hlen) =
          (seq.sign : ℤ) • clowSeqBqWeight q M seq
        rw [hb', pweightQ_closed_eq_clowSeqBqWeight hq]
        exact signOfOdd_smul_eq_clowSeq_sign ⟨seq, hlen⟩ (clowSeqBqWeight q M seq)

/-- Universal evaluation in `FreeMatrixAlg 𝕜 n` (Lemma 4.4 `\label{lem:DP}`): for
everywhere-nonzero `q`, `(valiantABP 𝕜 n q).evalFree = vdetQ q (freeGenMatrix 𝕜 n)`. -/
theorem valiantABP_evalFree {𝕜 : Type*} [Field 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    (hq : NonzeroParam q) :
    (valiantABP 𝕜 n q).evalFree = vdetQ q (freeGenMatrix 𝕜 n) := by
  have hval : (fun p : Fin n × Fin n ↦ freeGenMatrix 𝕜 n p.1 p.2) = FreeAlgebra.ι 𝕜 :=
    funext fun p ↦ freeGenMatrix_apply 𝕜 n p.1 p.2
  rw [AlgebraicBranchingProgram.evalFree_def, ← hval]
  exact valiantABP_evalAlgebra hq (freeGenMatrix 𝕜 n)

/-- Universal `Computes` statement for `valiantABP` (Lemma 4.4 `\label{lem:DP}`). -/
theorem valiantABP_computes {𝕜 : Type*} [Field 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    (hq : NonzeroParam q) :
    (valiantABP 𝕜 n q).Computes (vdetQ q (freeGenMatrix 𝕜 n)) :=
  (AlgebraicBranchingProgram.computes_iff _ _).mpr (valiantABP_evalFree hq)

/-- `ComputesInAlgebra` statement for `valiantABP` on any matrix `M` over any `𝕜`-algebra `A`. -/
theorem valiantABP_computesInAlgebra {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (M : Matrix (Fin n) (Fin n) A) :
    (valiantABP 𝕜 n q).ComputesInAlgebra (fun p ↦ M p.1 p.2) (vdetQ q M) :=
  (AlgebraicBranchingProgram.computesInAlgebra_iff _ _ _).mpr (valiantABP_evalAlgebra hq M)

/-- In particular, `valiantABP 𝕜 n q` computes the $\mathbf{q}$-Valiant determinant of the
universal $\mathbf{q}$-RQ matrix in `QRQAlgebra 𝕜 n q` (Lemma 4.4 `\label{lem:DP}`). -/
theorem valiantABP_computesInAlgebra_qrq {𝕜 : Type*} [Field 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    (hq : NonzeroParam q) :
    (valiantABP 𝕜 n q).ComputesInAlgebra
      (fun p ↦ qrqGenMatrix 𝕜 n q p.1 p.2) (vdetQ q (qrqGenMatrix 𝕜 n q)) :=
  valiantABP_computesInAlgebra hq (qrqGenMatrix 𝕜 n q)

/-- At `q = oneParam n`, `valiantABP` universally computes the Valiant determinant `vdet`. -/
theorem valiantABP_oneParam_computes (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    (valiantABP 𝕜 n (oneParam n)).Computes (vdet (freeGenMatrix 𝕜 n)) := by
  rw [← vdetQ_oneParam (𝕜 := 𝕜)]
  exact valiantABP_computes (nonzeroParam_oneParam n)

/-- At `q = oneParam n`, `valiantABP` computes `vdet M` for any matrix `M` over any
`𝕜`-algebra `A`. -/
theorem valiantABP_oneParam_computesInAlgebra {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    (valiantABP 𝕜 n (oneParam n)).ComputesInAlgebra (fun p ↦ M p.1 p.2) (vdet M) := by
  rw [← vdetQ_oneParam (𝕜 := 𝕜)]
  exact valiantABP_computesInAlgebra (nonzeroParam_oneParam n) M

/-- In particular, `valiantABP 𝕜 n (oneParam n)` computes `vdet` of the universal RQ matrix in
`RQAlgebra 𝕜 n` (Lemma 4.4 `\label{lem:DP}`). -/
theorem valiantABP_oneParam_computesInAlgebra_rq (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    (valiantABP 𝕜 n (oneParam n)).ComputesInAlgebra
      (fun p ↦ rqGenMatrix 𝕜 n p.1 p.2) (vdet (rqGenMatrix 𝕜 n)) :=
  valiantABP_oneParam_computesInAlgebra (rqGenMatrix 𝕜 n)

/-- At `q = negOneParam n`, `valiantABP` universally computes the Valiant permanent `vper`. -/
theorem valiantABP_negOneParam_computes (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    (valiantABP 𝕜 n (negOneParam n)).Computes (vper (freeGenMatrix 𝕜 n)) := by
  rw [vper_eq_vdetQ_negOneParam (𝕜 := 𝕜)]
  exact valiantABP_computes (nonzeroParam_negOneParam n)

/-- At `q = negOneParam n`, `valiantABP` computes `vper M` for any matrix `M` over any
`𝕜`-algebra `A`. -/
theorem valiantABP_negOneParam_computesInAlgebra {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    (valiantABP 𝕜 n (negOneParam n)).ComputesInAlgebra (fun p ↦ M p.1 p.2) (vper M) := by
  rw [vper_eq_vdetQ_negOneParam (𝕜 := 𝕜)]
  exact valiantABP_computesInAlgebra (nonzeroParam_negOneParam n) M

/-- In particular, `valiantABP 𝕜 n (negOneParam n)` computes `vper` of the universal ARQ matrix in
`ARQAlgebra 𝕜 n` (Lemma 4.4 `\label{lem:DP}`). -/
theorem valiantABP_negOneParam_computesInAlgebra_arq (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    (valiantABP 𝕜 n (negOneParam n)).ComputesInAlgebra
      (fun p ↦ arqGenMatrix 𝕜 n p.1 p.2) (vper (arqGenMatrix 𝕜 n)) :=
  valiantABP_negOneParam_computesInAlgebra (arqGenMatrix 𝕜 n)

/-- Lemma 4.4: for every everywhere-nonzero parameter array `q`, there exists
a homogeneous degree-`n` algebraic branching program of size at most `n ^ 3 + 1` (and at most
`2 * n ^ 3` whenever `1 ≤ n`) that universally computes `vdetQ q (freeGenMatrix 𝕜 n)` in
`FreeMatrixAlg 𝕜 n`. -/
theorem exists_abp_vdetQ {𝕜 : Type*} [Field 𝕜] {n : ℕ} {q : StrictPair n → 𝕜}
    (hq : NonzeroParam q) :
    ∃ P : AlgebraicBranchingProgram.{_, 0, 0} 𝕜 (Fin n × Fin n) n,
      P.size ≤ n ^ 3 + 1 ∧ (1 ≤ n → P.size ≤ 2 * n ^ 3) ∧
        P.Computes (vdetQ q (freeGenMatrix 𝕜 n)) :=
  ⟨valiantABP 𝕜 n q, size_valiantABP_le_succ 𝕜 n q, fun hn ↦ size_valiantABP_le 𝕜 hn q,
    valiantABP_computes hq⟩

end Papers.arxiv_2607_13186
