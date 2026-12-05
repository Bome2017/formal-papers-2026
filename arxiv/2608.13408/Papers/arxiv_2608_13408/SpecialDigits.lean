module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Carfagna, Giovanni Manzini,
   "Solving Square-Submatrix Equation Systems", arXiv:2608.13408,
   https://arxiv.org/abs/2608.13408. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2608_13408.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-16 k-Special Integers, Lemma 1 (`fact:type-a`), and Lemma 7 (`lemma:l1`)

Formalizes the hexadecimal $k$-special integer theory and technical lemmas of
*Solving Square-Submatrix Equation Systems* (`arXiv:2608.13408`):

* Properties of `IsKSpecial` ($\mathbb{S}_k$) and `repDigit` ($\cifre{d}{k}$): monotonicity
  $\mathbb{S}_{k+1} \subseteq \mathbb{S}_k$, invariance modulo $16^k$, geometric decay
  $|\mathbb{S}_k^n| \le (15/16)^k n$ (`card_specialSet_le`, `main.tex:251`), and emptiness
  $\mathbb{S}_k^n = \emptyset$ for $k \ge \lfloor \log_{16} n \rfloor + 2$ (`main.tex:414`).
* **Lemma 1 (`fact:type-a`, `main.tex:289-291`)**: if `E` is `k`-special and type-acyclic on
  an `m × n` matrix (`m, n ≥ 1`), then `|E| < 4 (15/16)^(2k) m n`
  (`card_lt_of_isKSpecial_of_isTypeAcyclic`).
* **Lemma 7 (`lemma:l1`, `main.tex:538-567`)**: an explicit iterative `O(k)`-time, `O(1)`-space
  procedure (`findSpecialShiftLoop` / `findSpecialShiftM`) in `Cslib.Algorithms.Lean.TimeM`
  producing `d` with `(y⋯y)^k_{16} ≤ d ≤ (z⋯z)^k_{16}` (`z = y + 4`, `y ≤ 11`) making four
  shifted integers `k`-special under all three sign combinations (a), (b), and (c).

All declarations live in `namespace Papers.arxiv_2608_13408` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_13408

open Finset Cslib.Algorithms.Lean

/-! ## Properties of `IsKSpecial` and `repDigit` -/

/-- Every non-negative integer is `0`-special (`𝕊_0 = ℕ`, `main.tex:250`). -/
@[simp]
theorem isKSpecial_zero (i : ℕ) : IsKSpecial 0 i :=
  isKSpecial_iff.mpr fun _ hj => (Nat.not_lt_zero _ hj).elim

/-- `𝕊_{k₂} ⊆ 𝕊_{k₁}` whenever `k₁ ≤ k₂` (`main.tex:251`). -/
theorem isKSpecial_mono {k₁ k₂ i : ℕ} (h : k₁ ≤ k₂) (hi : IsKSpecial k₂ i) :
    IsKSpecial k₁ i :=
  isKSpecial_iff.mpr fun j hj => (isKSpecial_iff.mp hi) j (Nat.lt_of_lt_of_le hj h)

/-- Inductive characterization of `(k + 1)`-specialness. -/
theorem isKSpecial_succ_iff {k i : ℕ} :
    IsKSpecial (k + 1) i ↔ IsKSpecial k i ∧ (i / 16 ^ k) % 16 ≠ 0 := by
  constructor
  · intro h
    exact ⟨isKSpecial_mono (Nat.le_succ k) h, (isKSpecial_iff.mp h) k (Nat.lt_succ_self k)⟩
  · rintro ⟨hk, hlast⟩
    rw [isKSpecial_iff]
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact (isKSpecial_iff.mp hk) j hlt
    · exact hlast

private theorem digit_eq_mod_pow {j k i : ℕ} (hj : j < k) :
    (i / 16 ^ j) % 16 = ((i % 16 ^ k) / 16 ^ j) % 16 := by
  have hpow : 16 ^ k = 16 ^ j * (16 * 16 ^ (k - j - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hdiv : i = 16 ^ j * (16 * 16 ^ (k - j - 1) * (i / 16 ^ k)) + i % 16 ^ k := by
    rw [← mul_assoc, ← hpow]
    exact (Nat.div_add_mod i (16 ^ k)).symm
  conv_lhs => rw [hdiv]
  rw [Nat.mul_add_div (by positivity : 0 < 16 ^ j), mul_assoc, Nat.mul_add_mod]

/-- `k`-specialness depends only on the residue modulo `16^k` (`main.tex:264`). -/
theorem isKSpecial_congr_mod {k i₁ i₂ : ℕ} (h : i₁ % 16 ^ k = i₂ % 16 ^ k) :
    IsKSpecial k i₁ ↔ IsKSpecial k i₂ := by
  simp only [isKSpecial_iff]
  constructor <;> intro hi j hj
  · rw [digit_eq_mod_pow hj, ← h, ← digit_eq_mod_pow hj]
    exact hi j hj
  · rw [digit_eq_mod_pow hj, h, ← digit_eq_mod_pow hj]
    exact hi j hj

/-- Adding a multiple of `16^k` preserves `k`-specialness (`main.tex:648`). -/
theorem isKSpecial_add_mul_pow {k i q : ℕ} :
    IsKSpecial k (i + q * 16 ^ k) ↔ IsKSpecial k i :=
  isKSpecial_congr_mod (by rw [Nat.add_mul_mod_self_right])

/-- Subtracting a multiple of `16^k` (without underflow) preserves `k`-specialness. -/
theorem isKSpecial_sub_mul_pow {k i q : ℕ} (hle : q * 16 ^ k ≤ i) :
    IsKSpecial k (i - q * 16 ^ k) ↔ IsKSpecial k i := by
  have h := isKSpecial_add_mul_pow (k := k) (i := i - q * 16 ^ k) (q := q)
  rw [Nat.sub_add_cancel hle] at h
  exact h.symm

/-- Monotonicity of `repDigit` in the digit `d`. -/
theorem repDigit_mono_digit {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (k : ℕ) :
    repDigit d₁ k ≤ repDigit d₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repDigit_succ, repDigit_succ]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ h)

/-- Monotonicity of `repDigit` in the digit count `k`. -/
theorem repDigit_mono_len (d : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    repDigit d k₁ ≤ repDigit d k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [repDigit_succ]
    exact ih.trans (Nat.le_add_right _ _)

/-- Closed form `15 * (d⋯d)^k_{16} = d * (16^k - 1)`. -/
theorem fifteen_mul_repDigit (d k : ℕ) : 15 * repDigit d k = d * (16 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repDigit_succ, mul_add, ih]
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by omega)
    have h16 : 16 ^ (k + 1) = 16 ^ k * 16 := pow_succ 16 k
    have h2 : d * (16 ^ k - 1) + d = d * 16 ^ k := by
      rw [← mul_add_one, Nat.sub_add_cancel h1]
    have h3 : d * (16 ^ (k + 1) - 1) + d = d * 16 ^ (k + 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (Nat.one_le_pow (k + 1) 16 (by omega))]
    have h4 : (d * (16 ^ k - 1) + 15 * (d * 16 ^ k)) + d = d * (16 ^ (k + 1) - 1) + d := by
      rw [h3, h16]
      calc d * (16 ^ k - 1) + 15 * (d * 16 ^ k) + d
          = (d * (16 ^ k - 1) + d) + 15 * (d * 16 ^ k) := by ring
        _ = d * 16 ^ k + 15 * (d * 16 ^ k) := by rw [h2]
        _ = d * (16 ^ k * 16) := by ring
    exact Nat.add_right_cancel h4

/-- Upper bound `(9⋯9)^{k+1}_{16} < 10 · 16^k` (`main.tex:587`). -/
theorem repDigit_nine_lt (k : ℕ) : repDigit 9 (k + 1) < 10 * 16 ^ k := by
  have h := fifteen_mul_repDigit 9 (k + 1)
  have hpow : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have h16 : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [pow_succ']
  omega

/-- Strict gap `(4⋯4)^k_{16} < (5⋯5)^k_{16}` for `k > 0` (`main.tex:615`). -/
theorem repDigit_four_lt_five {k : ℕ} (hk : 0 < k) : repDigit 4 k < repDigit 5 k := by
  have h4 := fifteen_mul_repDigit 4 k
  have h5 := fifteen_mul_repDigit 5 k
  have hpow : 16 ≤ 16 ^ k := by
    calc 16 = 16 ^ 1 := (pow_one 16).symm
      _ ≤ 16 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Upper bound `(4⋯4)^k_{16} < 5 · 16^(k - 1)` for `k > 0` (`main.tex:656`). -/
theorem repDigit_four_lt (k : ℕ) (hk : 0 < k) : repDigit 4 k < 5 * 16 ^ (k - 1) := by
  have h := fifteen_mul_repDigit 4 k
  have h16 : 16 ^ k = 16 * 16 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hpow : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Lower bound `16^(k - 1) ≤ (1⋯1)^k_{16}` for `k > 0`. -/
theorem pow_pred_le_repDigit_one {k : ℕ} (hk : 0 < k) : 16 ^ (k - 1) ≤ repDigit 1 k := by
  have h := fifteen_mul_repDigit 1 k
  have h16 : 16 ^ k = 16 * 16 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hpow : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

private theorem mod_pow_succ_eq (i m : ℕ) :
    i % 16 ^ (m + 1) = i % 16 ^ m + ((i / 16 ^ m) % 16) * 16 ^ m := by
  have h1 : 16 ^ m * (i / 16 ^ m) + i % 16 ^ m = i := Nat.div_add_mod i (16 ^ m)
  have h2 : 16 * ((i / 16 ^ m) / 16) + (i / 16 ^ m) % 16 = i / 16 ^ m :=
    Nat.div_add_mod (i / 16 ^ m) 16
  have h3 : i = 16 ^ (m + 1) * ((i / 16 ^ m) / 16) +
      (i % 16 ^ m + ((i / 16 ^ m) % 16) * 16 ^ m) := by
    rw [pow_succ]
    linarith [congrArg (16 ^ m * ·) h2]
  have hlt : i % 16 ^ m + ((i / 16 ^ m) % 16) * 16 ^ m < 16 ^ (m + 1) := by
    have ha : i % 16 ^ m < 16 ^ m := Nat.mod_lt _ (by positivity)
    have hb : (i / 16 ^ m) % 16 ≤ 15 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have hc : ((i / 16 ^ m) % 16) * 16 ^ m ≤ 15 * 16 ^ m := Nat.mul_le_mul_right _ hb
    rw [pow_succ]
    omega
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Every `k`-special integer is at least `(1⋯1)^k_{16}`. -/
theorem repDigit_one_le_of_isKSpecial {k i : ℕ} (hi : IsKSpecial k i) :
    repDigit 1 k ≤ i := by
  have haux : ∀ m, m ≤ k → repDigit 1 m ≤ i % 16 ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have hdigit : 1 ≤ (i / 16 ^ m) % 16 := Nat.pos_of_ne_zero ((isKSpecial_iff.mp hi) m hm)
      rw [repDigit_succ, mod_pow_succ_eq]
      have h1 := ih hm'
      have h2 : 1 * 16 ^ m ≤ ((i / 16 ^ m) % 16) * 16 ^ m := Nat.mul_le_mul_right _ hdigit
      omega
  exact (haux k le_rfl).trans (Nat.mod_le i (16 ^ k))

/-- If `k ≥ ⌊log_16 n⌋ + 2`, then no integer in `[n]` is `k`-special (`main.tex:414`). -/
theorem specialSet_eq_empty_of_log_le {k n : ℕ} (hk : Nat.log 16 n + 2 ≤ k) :
    specialSet k n = ∅ := by
  ext x
  simp only [mem_specialSet, notMem_empty, iff_false]
  intro hx
  have h1 : repDigit 1 k ≤ x.val := repDigit_one_le_of_isKSpecial hx
  have h2 : 16 ^ (k - 1) ≤ repDigit 1 k := pow_pred_le_repDigit_one (by omega)
  have h3 : n < 16 ^ (Nat.log 16 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have h4 : 16 ^ (Nat.log 16 n + 1) ≤ 16 ^ (k - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- If `E` is `k`-special on an `m × n` matrix and `k ≥ ⌊log_16 (min m n)⌋ + 2`, then `E = ∅`
(`main.tex:414`). -/
theorem eq_empty_of_isKSpecial_of_log_le {m n k : ℕ} {E : Finset (TypedEquation m n)}
    (hspec : SysIsKSpecial k E) (hk : Nat.log 16 (min m n) + 2 ≤ k) : E = ∅ := by
  ext e
  simp only [notMem_empty, iff_false]
  intro he
  have hrm : e.r₁ < m := e.r₁_bound.lt_bound e.len_pos
  have hcn : e.c₁ < n := e.c₁_bound.lt_bound e.len_pos
  have hemp := specialSet_eq_empty_of_log_le (n := min m n) hk
  rcases isKSpecialEq_iff.mp ((sysIsKSpecial_iff.mp hspec) e he) with ⟨hr, hc, _, _⟩
  by_cases hmn : m ≤ n
  · have hmem : (⟨e.r₁, by omega⟩ : Fin (min m n)) ∈ specialSet k (min m n) :=
      mem_specialSet.mpr hr
    rw [hemp] at hmem
    exact notMem_empty _ hmem
  · have hmem : (⟨e.c₁, by omega⟩ : Fin (min m n)) ∈ specialSet k (min m n) :=
      mem_specialSet.mpr hc
    rw [hemp] at hmem
    exact notMem_empty _ hmem

/-! ## Geometric Decay of `|𝕊_k^n|` and Lemma 1 (`fact:type-a`) -/

private def clearHexDigit (k x : ℕ) : ℕ :=
  x - ((x / 16 ^ k) % 16) * 16 ^ k

private theorem clearHexDigit_le (k x : ℕ) : clearHexDigit k x ≤ x :=
  Nat.sub_le _ _

private theorem clearHexDigit_add_back (k x : ℕ) :
    clearHexDigit k x + ((x / 16 ^ k) % 16) * 16 ^ k = x := by
  unfold clearHexDigit
  apply Nat.sub_add_cancel
  have h1 : (x / 16 ^ k) % 16 ≤ x / 16 ^ k := Nat.mod_le _ _
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self x (16 ^ k))

private theorem clearHexDigit_digit_zero (k x : ℕ) :
    (clearHexDigit k x / 16 ^ k) % 16 = 0 := by
  have hpos : 0 < 16 ^ k := by positivity
  have hdiv : clearHexDigit k x / 16 ^ k = x / 16 ^ k - (x / 16 ^ k) % 16 := by
    have hmul : clearHexDigit k x + ((x / 16 ^ k) % 16) * 16 ^ k = x :=
      clearHexDigit_add_back k x
    have hd := congrArg (· / 16 ^ k) hmul
    rw [Nat.add_mul_div_right _ _ hpos] at hd
    exact Nat.eq_sub_of_add_eq hd
  rw [hdiv]
  have hq : x / 16 ^ k - (x / 16 ^ k) % 16 = 16 * ((x / 16 ^ k) / 16) := by
    have hdm := Nat.div_add_mod (x / 16 ^ k) 16
    exact (Nat.eq_sub_of_add_eq hdm).symm
  rw [hq, Nat.mul_mod_right]

private theorem clearHexDigit_isKSpecial {k x : ℕ} (hx : IsKSpecial k x) :
    IsKSpecial k (clearHexDigit k x) := by
  have hle : ((x / 16 ^ k) % 16) * 16 ^ k ≤ x := by
    have h1 : (x / 16 ^ k) % 16 ≤ x / 16 ^ k := Nat.mod_le _ _
    exact (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self x (16 ^ k))
  exact (isKSpecial_sub_mul_pow hle).mpr hx

/-- Exact integer form of the geometric decay bound `16^k · |𝕊_k^n| ≤ 15^k · n`
(`main.tex:251`, Fact 11a). -/
theorem card_specialSet_le_nat (k n : ℕ) :
    16 ^ k * (specialSet k n).card ≤ 15 ^ k * n := by
  induction k with
  | zero =>
    have h0 : specialSet 0 n = Finset.univ := by
      ext x; simp
    rw [h0, card_univ, Fintype.card_fin]
    simp
  | succ k ih =>
    let S := specialSet k n
    let T := specialSet (k + 1) n
    let D := S \ T
    have hsub : T ⊆ S := by
      intro x hx
      rw [mem_specialSet] at hx ⊢
      exact isKSpecial_mono (Nat.le_succ k) hx
    have hstep : S.card ≤ 16 * D.card := by
      let f : Fin n → Fin n := fun x ↦ ⟨clearHexDigit k x.val,
        Nat.lt_of_le_of_lt (clearHexDigit_le k x.val) x.isLt⟩
      have hf_maps : ∀ x ∈ S, f x ∈ D := by
        intro x hx
        rw [mem_specialSet] at hx
        simp only [D, S, T, mem_sdiff, mem_specialSet]
        refine ⟨clearHexDigit_isKSpecial hx, ?_⟩
        intro hsucc
        exact (isKSpecial_iff.mp hsucc) k (Nat.lt_succ_self k) (clearHexDigit_digit_zero k x.val)
      have hcard_fiber : ∀ y ∈ D, ({x ∈ S | f x = y}).card ≤ 16 := by
        intro y _
        let g : Fin 16 → ℕ := fun d ↦ y.val + d.val * 16 ^ k
        have hsub_img : ({x ∈ S | f x = y}).image Fin.val ⊆ Finset.univ.image g := by
          intro v hv
          rcases mem_image.mp hv with ⟨x, hx, rfl⟩
          have hfx : clearHexDigit k x.val = y.val :=
            congrArg Fin.val (mem_filter.mp hx).2
          refine mem_image.mpr ⟨⟨(x.val / 16 ^ k) % 16, Nat.mod_lt _ (by omega)⟩,
            mem_univ _, ?_⟩
          dsimp [g]
          rw [← hfx, clearHexDigit_add_back]
        calc ({x ∈ S | f x = y}).card
            = (({x ∈ S | f x = y}).image Fin.val).card :=
              (card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.univ.image g).card := card_le_card hsub_img
          _ ≤ (Finset.univ : Finset (Fin 16)).card := card_image_le
          _ = 16 := by simp
      have hpart := card_eq_sum_card_fiberwise hf_maps
      calc S.card = ∑ y ∈ D, ({x ∈ S | f x = y}).card := hpart
        _ ≤ ∑ _y ∈ D, 16 := sum_le_sum hcard_fiber
        _ = 16 * D.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hdiff : D.card = S.card - T.card := card_sdiff_of_subset hsub
    have hle : T.card ≤ S.card := card_le_card hsub
    have hrec : 16 * T.card ≤ 15 * S.card := by omega
    calc 16 ^ (k + 1) * T.card
        = 16 ^ k * (16 * T.card) := by rw [pow_succ]; ring
      _ ≤ 16 ^ k * (15 * S.card) := Nat.mul_le_mul_left _ hrec
      _ = 15 * (16 ^ k * S.card) := by ring
      _ ≤ 15 * (15 ^ k * n) := Nat.mul_le_mul_left 15 ih
      _ = 15 ^ (k + 1) * n := by rw [pow_succ]; ring

/-- Real-valued geometric decay bound `|𝕊_k^n| ≤ (15/16)^k · n` (`main.tex:251`, Fact 11a). -/
theorem card_specialSet_le (k n : ℕ) :
    ((specialSet k n).card : ℝ) ≤ (15 / 16 : ℝ) ^ k * n := by
  have hnat : ((16 ^ k * (specialSet k n).card : ℕ) : ℝ) ≤ ((15 ^ k * n : ℕ) : ℝ) := by
    exact_mod_cast card_specialSet_le_nat k n
  push_cast at hnat
  have hpos : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- **Lemma 1 (`fact:type-a`, `main.tex:289-291`)**: if a typed equation system `E` on an
`m × n` matrix (`m ≥ 1, n ≥ 1`) is `k`-special and type-acyclic, then
`|E| < 4 (15/16)^{2k} m n`. -/
theorem card_lt_of_isKSpecial_of_isTypeAcyclic {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    {E : Finset (TypedEquation m n)} (hspec : SysIsKSpecial k E) (hacyc : IsTypeAcyclic E) :
    (E.card : ℝ) < 4 * (15 / 16 : ℝ) ^ (2 * k) * (m * n) := by
  let X : Finset (Fin m × Fin n) := specialSet k m ×ˢ specialSet k n
  have hpart : E.card = ∑ t : Fin 4, (typeSlice E t).card := by
    have hunion : E = Finset.univ.biUnion (typeSlice E) := by
      ext e
      simp only [mem_biUnion, mem_univ, true_and, mem_typeSlice]
      exact ⟨fun he => ⟨e.corner, he, rfl⟩, fun ⟨_, he, _⟩ => he⟩
    conv_lhs => rw [hunion]
    rw [card_biUnion]
    intro t₁ _ t₂ _ hne
    change Disjoint (typeSlice E t₁) (typeSlice E t₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hne ((mem_typeSlice.mp he1).2.symm.trans (mem_typeSlice.mp he2).2)
  have hX_ends : ∀ t : Fin 4, ∀ e ∈ typeSlice E t, ∀ v ∈ typedEnds e, v ∈ X := by
    intro t e he v hv
    have heE : e ∈ E := (mem_typeSlice.mp he).1
    rcases isKSpecialEq_iff.mp ((sysIsKSpecial_iff.mp hspec) e heE) with ⟨hr1, hc1, hr2, hc2⟩
    rw [typedEnds_eq, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact mem_product.mpr ⟨mem_specialSet.mpr hr1, mem_specialSet.mpr hc1⟩
    · exact mem_product.mpr ⟨mem_specialSet.mpr hr2, mem_specialSet.mpr hc2⟩
  have hX_bound : (X.card : ℝ) ≤ (15 / 16 : ℝ) ^ (2 * k) * (m * n) := by
    have hprod : (X.card : ℝ) = ((specialSet k m).card : ℝ) * ((specialSet k n).card : ℝ) := by
      simp [X, card_product]
    rw [hprod]
    have hm_le := card_specialSet_le k m
    have hn_le := card_specialSet_le k n
    have h1 := mul_le_mul hm_le hn_le (by positivity) (by positivity)
    calc ((specialSet k m).card : ℝ) * ((specialSet k n).card : ℝ)
        ≤ ((15 / 16 : ℝ) ^ k * m) * ((15 / 16 : ℝ) ^ k * n) := h1
      _ = (15 / 16 : ℝ) ^ (2 * k) * (m * n) := by rw [two_mul, pow_add]; ring
  by_cases hX0 : X.card = 0
  · have hE0 : E.card = 0 := by
      rw [hpart]
      refine sum_eq_zero fun t _ =>
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => ?_)
      have hv : (⟨e.r₁, e.r₁_bound.lt_bound e.len_pos⟩,
          ⟨e.c₁, e.c₁_bound.lt_bound e.len_pos⟩) ∈ X :=
        hX_ends t e he _ (by rw [typedEnds_eq]; exact Sym2.mem_mk_left _ _)
      rw [card_eq_zero.mp hX0] at hv
      exact notMem_empty _ hv
    rw [hE0]
    simp only [Nat.cast_zero]
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  · have hXpos : 1 ≤ X.card := Nat.pos_of_ne_zero hX0
    have hslice_le : ∀ t : Fin 4, (typeSlice E t).card ≤ X.card - 1 := fun t =>
      ((isTypeAcyclic_iff.mp hacyc) t).card_le (hX_ends t)
    have hE_lt : E.card < 4 * X.card := by
      have hsum : E.card ≤ 4 * (X.card - 1) := by
        rw [hpart]
        calc ∑ t : Fin 4, (typeSlice E t).card
            ≤ ∑ _t : Fin 4, (X.card - 1) := sum_le_sum fun t _ => hslice_le t
          _ = 4 * (X.card - 1) := by simp
      omega
    have hE_lt_real : (E.card : ℝ) < 4 * (X.card : ℝ) := by exact_mod_cast hE_lt
    linarith

/-! ## Lemma 7 (`lemma:l1`, `main.tex:538-567`): Finding `k`-Special Shifts in `O(k)` Time -/

/-- Single hexadecimal digit admissibility check for `w ∈ [y, y + 4]` against four hex digits
`h₁..h₄` with sign flags `s₁..s₄` (`false` = add `w`, `true` = subtract `w`)
(`main.tex:551-553`). -/
@[expose] def goodDigitCond (s : Bool) (h w : ℕ) : Bool :=
  if s then (16 + h - w) % 16 != 0 else (h + w) % 16 != 0

/-- Given four hexadecimal digits `h₁..h₄`, sign flags `s₁..s₄`, and `y ∈ [0, 11]`, returns the
least `w ∈ [y, y + 4]` satisfying all four non-zero digit constraints (`main.tex:551-553`). -/
def pickGoodDigit (y : ℕ) (s₁ s₂ s₃ s₄ : Bool) (h₁ h₂ h₃ h₄ : ℕ) : ℕ :=
  let ok (w : ℕ) : Bool :=
    goodDigitCond s₁ h₁ w && goodDigitCond s₂ h₂ w &&
    goodDigitCond s₃ h₃ w && goodDigitCond s₄ h₄ w
  if ok y then y
  else if ok (y + 1) then y + 1
  else if ok (y + 2) then y + 2
  else if ok (y + 3) then y + 3
  else y + 4

private def forbiddenDigit (s : Bool) (h : ℕ) : ℕ :=
  if s then h else (16 - h) % 16

private theorem eq_forbiddenDigit_of_false {s : Bool} {h w : ℕ}
    (hh : h < 16) (hw : w < 16) (hf : goodDigitCond s h w = false) :
    w = forbiddenDigit s h := by
  cases s <;>
    simp only [goodDigitCond, forbiddenDigit, Bool.false_eq_true, ↓reduceIte,
      bne_eq_false_iff_eq] at hf ⊢ <;> omega

private theorem pickGoodDigit_spec {y : ℕ} (hy : y ≤ 11) (s₁ s₂ s₃ s₄ : Bool)
    {h₁ h₂ h₃ h₄ : ℕ} (hh₁ : h₁ < 16) (hh₂ : h₂ < 16) (hh₃ : h₃ < 16) (hh₄ : h₄ < 16) :
    let w := pickGoodDigit y s₁ s₂ s₃ s₄ h₁ h₂ h₃ h₄
    y ≤ w ∧ w ≤ y + 4 ∧
      goodDigitCond s₁ h₁ w = true ∧ goodDigitCond s₂ h₂ w = true ∧
      goodDigitCond s₃ h₃ w = true ∧ goodDigitCond s₄ h₄ w = true := by
  let ok (w : ℕ) : Bool :=
    goodDigitCond s₁ h₁ w && goodDigitCond s₂ h₂ w &&
    goodDigitCond s₃ h₃ w && goodDigitCond s₄ h₄ w
  have hex : ∃ w ∈ Finset.Icc y (y + 4), ok w = true := by
    let B : Finset ℕ := {forbiddenDigit s₁ h₁, forbiddenDigit s₂ h₂,
      forbiddenDigit s₃ h₃, forbiddenDigit s₄ h₄}
    have hB : B.card ≤ 4 := by
      calc B.card ≤ ({forbiddenDigit s₂ h₂, forbiddenDigit s₃ h₃,
              forbiddenDigit s₄ h₄} : Finset ℕ).card + 1 := card_insert_le _ _
        _ ≤ ({forbiddenDigit s₃ h₃, forbiddenDigit s₄ h₄} : Finset ℕ).card + 1 + 1 := by
            have := card_insert_le (forbiddenDigit s₂ h₂)
              ({forbiddenDigit s₃ h₃, forbiddenDigit s₄ h₄} : Finset ℕ)
            omega
        _ ≤ ({forbiddenDigit s₄ h₄} : Finset ℕ).card + 1 + 1 + 1 := by
            have := card_insert_le (forbiddenDigit s₃ h₃) ({forbiddenDigit s₄ h₄} : Finset ℕ)
            omega
        _ = 4 := by simp
    have hI : (Finset.Icc y (y + 4)).card = 5 := by
      rw [Nat.card_Icc]; omega
    have hne : (Finset.Icc y (y + 4) \ B).Nonempty := by
      rw [← card_pos]
      have hle : (Finset.Icc y (y + 4)).card - B.card ≤ (Finset.Icc y (y + 4) \ B).card :=
        le_card_sdiff B (Finset.Icc y (y + 4))
      omega
    obtain ⟨w, hw⟩ := hne
    rw [mem_sdiff] at hw
    have hwI : y ≤ w ∧ w ≤ y + 4 := Finset.mem_Icc.mp hw.1
    have hw16 : w < 16 := by omega
    have hwB : w ≠ forbiddenDigit s₁ h₁ ∧ w ≠ forbiddenDigit s₂ h₂ ∧
        w ≠ forbiddenDigit s₃ h₃ ∧ w ≠ forbiddenDigit s₄ h₄ := by
      simpa [B, not_or] using hw.2
    have hc1 : goodDigitCond s₁ h₁ w = true := by
      cases h : goodDigitCond s₁ h₁ w
      · exact absurd (eq_forbiddenDigit_of_false hh₁ hw16 h) hwB.1
      · rfl
    have hc2 : goodDigitCond s₂ h₂ w = true := by
      cases h : goodDigitCond s₂ h₂ w
      · exact absurd (eq_forbiddenDigit_of_false hh₂ hw16 h) hwB.2.1
      · rfl
    have hc3 : goodDigitCond s₃ h₃ w = true := by
      cases h : goodDigitCond s₃ h₃ w
      · exact absurd (eq_forbiddenDigit_of_false hh₃ hw16 h) hwB.2.2.1
      · rfl
    have hc4 : goodDigitCond s₄ h₄ w = true := by
      cases h : goodDigitCond s₄ h₄ w
      · exact absurd (eq_forbiddenDigit_of_false hh₄ hw16 h) hwB.2.2.2
      · rfl
    exact ⟨w, hw.1, by simp [ok, hc1, hc2, hc3, hc4]⟩
  have hsplit : ∀ w, ok w = true →
      goodDigitCond s₁ h₁ w = true ∧ goodDigitCond s₂ h₂ w = true ∧
      goodDigitCond s₃ h₃ w = true ∧ goodDigitCond s₄ h₄ w = true := by
    intro w hw
    dsimp [ok] at hw
    simp only [Bool.and_eq_true] at hw
    exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2, hw.2⟩
  dsimp only [pickGoodDigit]
  change (let w := if ok y then y else if ok (y + 1) then y + 1
    else if ok (y + 2) then y + 2 else if ok (y + 3) then y + 3 else y + 4; _)
  split_ifs with h0 h1 h2 h3
  · exact ⟨le_rfl, by omega, hsplit _ h0⟩
  · exact ⟨by omega, by omega, hsplit _ h1⟩
  · exact ⟨by omega, by omega, hsplit _ h2⟩
  · exact ⟨by omega, by omega, hsplit _ h3⟩
  · obtain ⟨w, hwI, hwok⟩ := hex
    rw [Finset.mem_Icc] at hwI
    have h4 : ok (y + 4) = true := by
      have : w = y ∨ w = y + 1 ∨ w = y + 2 ∨ w = y + 3 ∨ w = y + 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact absurd hwok h0
      · exact absurd hwok h1
      · exact absurd hwok h2
      · exact absurd hwok h3
      · exact hwok
    exact ⟨by omega, le_rfl, hsplit _ h4⟩

/-- Iterative `O(k)`-time, `O(1)`-space digit-by-digit shift construction of Lemma 7
(`lemma:l1`, `main.tex:555-566`), returning `(d, 16^k)` in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
def findSpecialShiftLoop (y : ℕ) (s₁ s₂ s₃ s₄ : Bool) (i₁ i₂ i₃ i₄ : ℕ) :
    ℕ → TimeM ℕ (ℕ × ℕ)
  | 0 => pure (0, 1)
  | k + 1 => do
    let st ← findSpecialShiftLoop y s₁ s₂ s₃ s₄ i₁ i₂ i₃ i₄ k
    let d := st.1
    let p := st.2
    let h₁ := (shiftBy s₁ i₁ d / p) % 16
    let h₂ := (shiftBy s₂ i₂ d / p) % 16
    let h₃ := (shiftBy s₃ i₃ d / p) % 16
    let h₄ := (shiftBy s₄ i₄ d / p) % 16
    let w := pickGoodDigit y s₁ s₂ s₃ s₄ h₁ h₂ h₃ h₄
    let _ ← TimeM.tick 1
    pure (d + w * p, p * 16)

/-- Main entry point for Lemma 7 (`lemma:l1`), returning the shift `d` in `TimeM ℕ ℕ`. -/
def findSpecialShiftM (y : ℕ) (s₁ s₂ s₃ s₄ : Bool) (i₁ i₂ i₃ i₄ k : ℕ) : TimeM ℕ ℕ := do
  let st ← findSpecialShiftLoop y s₁ s₂ s₃ s₄ i₁ i₂ i₃ i₄ k
  pure st.1

/-- Pure return value of `findSpecialShiftM`. -/
def findSpecialShift (y : ℕ) (s₁ s₂ s₃ s₄ : Bool) (i₁ i₂ i₃ i₄ k : ℕ) : ℕ :=
  (findSpecialShiftM y s₁ s₂ s₃ s₄ i₁ i₂ i₃ i₄ k).ret

/-- `findSpecialShiftLoop` runs in exact time `k` (`O(k)` steps, `O(1)` auxiliary words). -/
@[simp]
theorem findSpecialShiftLoop_time (y : ℕ) (s₁ s₂ s₃ s₄ : Bool) (i₁ i₂ i₃ i₄ k : ℕ) :
    (findSpecialShiftLoop y s₁ s₂ s₃ s₄ i₁ i₂ i₃ i₄ k).time = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [findSpecialShiftLoop, TimeM.time_bind, TimeM.time_tick, ih]

/-- `findSpecialShiftM` runs in exact time `k`. -/
@[simp]
theorem findSpecialShiftM_time (y : ℕ) (s₁ s₂ s₃ s₄ : Bool) (i₁ i₂ i₃ i₄ k : ℕ) :
    (findSpecialShiftM y s₁ s₂ s₃ s₄ i₁ i₂ i₃ i₄ k).time = k := by
  simp [findSpecialShiftM]

private theorem shiftBy_step_isKSpecial {s : Bool} {i d w k : ℕ}
    (hw_lt : w < 16)
    (hspec : IsKSpecial k (shiftBy s i d))
    (hbound : s = true → d + w * 16 ^ k ≤ i)
    (hcond : goodDigitCond s ((shiftBy s i d / 16 ^ k) % 16) w = true) :
    IsKSpecial (k + 1) (shiftBy s i (d + w * 16 ^ k)) := by
  have hpos : 0 < 16 ^ k := by positivity
  rw [isKSpecial_succ_iff]
  cases s with
  | false =>
    simp only [shiftBy_false] at hspec hcond ⊢
    simp only [goodDigitCond, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hcond
    have hassoc : i + (d + w * 16 ^ k) = (i + d) + w * 16 ^ k := by ring
    rw [hassoc]
    refine ⟨isKSpecial_add_mul_pow.mpr hspec, ?_⟩
    rw [Nat.add_mul_div_right _ _ hpos, ← Nat.mod_add_mod]
    exact hcond
  | true =>
    simp only [shiftBy_true] at hspec hcond ⊢
    simp only [goodDigitCond, ↓reduceIte, bne_iff_ne] at hcond
    have hle : d + w * 16 ^ k ≤ i := hbound rfl
    have hsub : i - (d + w * 16 ^ k) = (i - d) - w * 16 ^ k := by omega
    have hle2 : w * 16 ^ k ≤ i - d := by omega
    rw [hsub]
    refine ⟨(isKSpecial_sub_mul_pow hle2).mpr hspec, ?_⟩
    have hq_ge : w ≤ (i - d) / 16 ^ k := by
      rw [Nat.le_div_iff_mul_le hpos]
      exact hle2
    have hdiv : ((i - d) - w * 16 ^ k) / 16 ^ k = (i - d) / 16 ^ k - w := by
      have hback : ((i - d) - w * 16 ^ k) + w * 16 ^ k = i - d := Nat.sub_add_cancel hle2
      have hd := congrArg (· / 16 ^ k) hback
      rw [Nat.add_mul_div_right _ _ hpos] at hd
      omega
    rw [hdiv]
    intro hzero
    have hdvd : 16 ∣ ((i - d) / 16 ^ k - w) := Nat.dvd_of_mod_eq_zero hzero
    obtain ⟨q, hq⟩ := hdvd
    have hmod_eq : ((i - d) / 16 ^ k) % 16 = w := by
      have h1 : (i - d) / 16 ^ k = 16 * q + w := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]
    apply hcond
    rw [hmod_eq]
    omega

/-- Unified correctness theorem for `findSpecialShiftLoop` across all sign flags. -/
theorem findSpecialShiftLoop_spec {y : ℕ} (hy : y ≤ 11) (s₁ s₂ s₃ s₄ : Bool)
    {i₁ i₂ i₃ i₄ k : ℕ}
    (hb₁ : s₁ = true → repDigit (y + 4) k ≤ i₁)
    (hb₂ : s₂ = true → repDigit (y + 4) k ≤ i₂)
    (hb₃ : s₃ = true → repDigit (y + 4) k ≤ i₃)
    (hb₄ : s₄ = true → repDigit (y + 4) k ≤ i₄) :
    let st := (findSpecialShiftLoop y s₁ s₂ s₃ s₄ i₁ i₂ i₃ i₄ k).ret
    st.2 = 16 ^ k ∧
    repDigit y k ≤ st.1 ∧ st.1 ≤ repDigit (y + 4) k ∧
    IsKSpecial k (shiftBy s₁ i₁ st.1) ∧ IsKSpecial k (shiftBy s₂ i₂ st.1) ∧
    IsKSpecial k (shiftBy s₃ i₃ st.1) ∧ IsKSpecial k (shiftBy s₄ i₄ st.1) := by
  induction k with
  | zero =>
    simp [findSpecialShiftLoop, TimeM.ret_pure]
  | succ k ih =>
    have hmono : repDigit (y + 4) k ≤ repDigit (y + 4) (k + 1) :=
      repDigit_mono_len (y + 4) (Nat.le_succ k)
    obtain ⟨hp, hlo, hhi, hs₁, hs₂, hs₃, hs₄⟩ := ih
      (fun h => hmono.trans (hb₁ h))
      (fun h => hmono.trans (hb₂ h))
      (fun h => hmono.trans (hb₃ h))
      (fun h => hmono.trans (hb₄ h))
    simp only [findSpecialShiftLoop, TimeM.ret_bind, TimeM.ret_pure]
    set st := (findSpecialShiftLoop y s₁ s₂ s₃ s₄ i₁ i₂ i₃ i₄ k).ret
    rw [hp]
    set h₁ := (shiftBy s₁ i₁ st.1 / 16 ^ k) % 16
    set h₂ := (shiftBy s₂ i₂ st.1 / 16 ^ k) % 16
    set h₃ := (shiftBy s₃ i₃ st.1 / 16 ^ k) % 16
    set h₄ := (shiftBy s₄ i₄ st.1 / 16 ^ k) % 16
    have hw := pickGoodDigit_spec hy s₁ s₂ s₃ s₄
      (Nat.mod_lt _ (by omega) : h₁ < 16) (Nat.mod_lt _ (by omega) : h₂ < 16)
      (Nat.mod_lt _ (by omega) : h₃ < 16) (Nat.mod_lt _ (by omega) : h₄ < 16)
    set w := pickGoodDigit y s₁ s₂ s₃ s₄ h₁ h₂ h₃ h₄
    have hw_lt : w < 16 := by omega
    have hlo' : repDigit y (k + 1) ≤ st.1 + w * 16 ^ k := by
      rw [repDigit_succ]
      exact Nat.add_le_add hlo (Nat.mul_le_mul_right _ hw.1)
    have hhi' : st.1 + w * 16 ^ k ≤ repDigit (y + 4) (k + 1) := by
      rw [repDigit_succ]
      exact Nat.add_le_add hhi (Nat.mul_le_mul_right _ hw.2.1)
    refine ⟨by rw [pow_succ], hlo', hhi',
      shiftBy_step_isKSpecial hw_lt hs₁ (fun h => hhi'.trans (hb₁ h)) hw.2.2.1,
      shiftBy_step_isKSpecial hw_lt hs₂ (fun h => hhi'.trans (hb₂ h)) hw.2.2.2.1,
      shiftBy_step_isKSpecial hw_lt hs₃ (fun h => hhi'.trans (hb₃ h)) hw.2.2.2.2.1,
      shiftBy_step_isKSpecial hw_lt hs₄ (fun h => hhi'.trans (hb₄ h)) hw.2.2.2.2.2⟩

/-- **Lemma 7(a) (`lemma:l1:1`, `main.tex:538-541`)**: for `y ≤ 11` and `k ≥ 0`, computes
`d ∈ [(y⋯y)^k_{16}, ((y+4)⋯(y+4))^k_{16}]` in `k` steps (`O(k)` time, `O(1)` space) such that
`i₁ + d, i₂ + d, i₃ + d, i₄ + d` are all `k`-special. -/
theorem lemma_l1_a {y k : ℕ} (hy : y ≤ 11) (i₁ i₂ i₃ i₄ : ℕ) :
    let res := findSpecialShiftM y false false false false i₁ i₂ i₃ i₄ k
    res.time = k ∧
    repDigit y k ≤ res.ret ∧ res.ret ≤ repDigit (y + 4) k ∧
    IsKSpecial k (i₁ + res.ret) ∧ IsKSpecial k (i₂ + res.ret) ∧
    IsKSpecial k (i₃ + res.ret) ∧ IsKSpecial k (i₄ + res.ret) := by
  have h := findSpecialShiftLoop_spec hy false false false false
    (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (i₄ := i₄) (k := k)
    (by simp) (by simp) (by simp) (by simp)
  refine ⟨findSpecialShiftM_time y false false false false i₁ i₂ i₃ i₄ k, ?_⟩
  simpa [findSpecialShiftM, TimeM.ret_bind, TimeM.ret_pure] using h.2

/-- **Lemma 7(b) (`lemma:l1:2`, `main.tex:538-542`)**: for `y ≤ 11`, `z = y + 4`, and
`i₃, i₄ > (z⋯z)^k_{16}`, computes `d ∈ [(y⋯y)^k_{16}, (z⋯z)^k_{16}]` in `k` steps
(`O(k)` time, `O(1)` space) such that `i₁ + d, i₂ + d, i₃ - d, i₄ - d` are `k`-special. -/
theorem lemma_l1_b {y k : ℕ} (hy : y ≤ 11) {i₁ i₂ i₃ i₄ : ℕ}
    (hi₃ : repDigit (y + 4) k < i₃) (hi₄ : repDigit (y + 4) k < i₄) :
    let res := findSpecialShiftM y false false true true i₁ i₂ i₃ i₄ k
    res.time = k ∧
    repDigit y k ≤ res.ret ∧ res.ret ≤ repDigit (y + 4) k ∧
    IsKSpecial k (i₁ + res.ret) ∧ IsKSpecial k (i₂ + res.ret) ∧
    IsKSpecial k (i₃ - res.ret) ∧ IsKSpecial k (i₄ - res.ret) := by
  have h := findSpecialShiftLoop_spec hy false false true true
    (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (i₄ := i₄) (k := k)
    (by simp) (by simp) (fun _ => Nat.le_of_lt hi₃) (fun _ => Nat.le_of_lt hi₄)
  refine ⟨findSpecialShiftM_time y false false true true i₁ i₂ i₃ i₄ k, ?_⟩
  simpa [findSpecialShiftM, TimeM.ret_bind, TimeM.ret_pure] using h.2

/-- **Lemma 7(c) (`lemma:l1:3`, `main.tex:538-543`)**: for `y ≤ 11`, `z = y + 4`, and
`i₁, i₂, i₃, i₄ > (z⋯z)^k_{16}`, computes `d ∈ [(y⋯y)^k_{16}, (z⋯z)^k_{16}]` in `k` steps
(`O(k)` time, `O(1)` space) such that `i₁ - d, i₂ - d, i₃ - d, i₄ - d` are `k`-special. -/
theorem lemma_l1_c {y k : ℕ} (hy : y ≤ 11) {i₁ i₂ i₃ i₄ : ℕ}
    (hi₁ : repDigit (y + 4) k < i₁) (hi₂ : repDigit (y + 4) k < i₂)
    (hi₃ : repDigit (y + 4) k < i₃) (hi₄ : repDigit (y + 4) k < i₄) :
    let res := findSpecialShiftM y true true true true i₁ i₂ i₃ i₄ k
    res.time = k ∧
    repDigit y k ≤ res.ret ∧ res.ret ≤ repDigit (y + 4) k ∧
    IsKSpecial k (i₁ - res.ret) ∧ IsKSpecial k (i₂ - res.ret) ∧
    IsKSpecial k (i₃ - res.ret) ∧ IsKSpecial k (i₄ - res.ret) := by
  have h := findSpecialShiftLoop_spec hy true true true true
    (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (i₄ := i₄) (k := k)
    (fun _ => Nat.le_of_lt hi₁) (fun _ => Nat.le_of_lt hi₂)
    (fun _ => Nat.le_of_lt hi₃) (fun _ => Nat.le_of_lt hi₄)
  refine ⟨findSpecialShiftM_time y true true true true i₁ i₂ i₃ i₄ k, ?_⟩
  simpa [findSpecialShiftM, TimeM.ret_bind, TimeM.ret_pure] using h.2

/-- Unified directional wrapper of Lemma 7 for shifting two corners `(r₁, c₁)` and `(r₂, c₂)`
along `(sr, sc)` (`false` = `+ d`, `true` = `- d`), used uniformly across all 4 corner types. -/
theorem findSpecialShiftDir_spec {y k : ℕ} (hy : y ≤ 11) (sr sc : Bool) {r₁ c₁ r₂ c₂ : ℕ}
    (hr₁ : sr = true → repDigit (y + 4) k ≤ r₁)
    (hc₁ : sc = true → repDigit (y + 4) k ≤ c₁)
    (hr₂ : sr = true → repDigit (y + 4) k ≤ r₂)
    (hc₂ : sc = true → repDigit (y + 4) k ≤ c₂) :
    let res := findSpecialShiftM y sr sc sr sc r₁ c₁ r₂ c₂ k
    res.time = k ∧
    repDigit y k ≤ res.ret ∧ res.ret ≤ repDigit (y + 4) k ∧
    IsKSpecial k (shiftBy sr r₁ res.ret) ∧ IsKSpecial k (shiftBy sc c₁ res.ret) ∧
    IsKSpecial k (shiftBy sr r₂ res.ret) ∧ IsKSpecial k (shiftBy sc c₂ res.ret) := by
  have h := findSpecialShiftLoop_spec hy sr sc sr sc
    (i₁ := r₁) (i₂ := c₁) (i₃ := r₂) (i₄ := c₂) (k := k) hr₁ hc₁ hr₂ hc₂
  refine ⟨findSpecialShiftM_time y sr sc sr sc r₁ c₁ r₂ c₂ k, ?_⟩
  simpa [findSpecialShiftM, TimeM.ret_bind, TimeM.ret_pure] using h.2

end Papers.arxiv_2608_13408
