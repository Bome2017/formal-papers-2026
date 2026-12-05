module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "A proper Euler magic
   matrix of order 6", arXiv:2608.15318 (v1), https://arxiv.org/abs/2608.15318. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15318.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Lower Bound on the Constant of Proper Euler Magic Matrices

Formalizes the elementary counting lower bound from Section 3 of Sanjit Singh Mehat,
*A proper Euler magic matrix of order 6* (`arXiv:2608.15318v1`):

## Main declarations

- `sum_sq_finset_ge_range`: the sum of squares of `N` distinct natural numbers is at least
  `∑ k ∈ Finset.range N, k ^ 2`.
- `order_mul_constant_ge_sum_range_sq`: for any proper Euler magic matrix of order `n` with
  constant `γ`, `∑ k ∈ Finset.range (n ^ 2), (k : ℤ) ^ 2 ≤ (n : ℤ) * γ`.
- `constant_ge_of_order_six`: for any proper Euler magic matrix of order `6` with constant `γ`,
  `2485 ≤ γ`.

## Source correspondence

- `order6_euler_magic.tex`: Proposition (`prop:bound`) and its proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15318

/-- The sum of squares of the elements of any finite set `S ⊂ ℕ` is bounded below by the sum of
squares of `{0, 1, ..., S.card - 1}`. -/
theorem sum_sq_finset_ge_range (S : Finset ℕ) :
    ∑ k ∈ Finset.range S.card, k ^ 2 ≤ ∑ k ∈ S, k ^ 2 := by
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hle : ∀ i : Fin S.card, i.val ≤ e i := by
    intro i
    obtain ⟨v, hv⟩ : ∃ v, i.val = v := ⟨i.val, rfl⟩
    induction v generalizing i with
    | zero => omega
    | succ v ih =>
      let j : Fin S.card := ⟨v, by omega⟩
      have hji : j < i := Fin.mk_lt_mk.mpr (by omega)
      have hlt : e j < e i := e.strictMono hji
      have hjv : v ≤ e j := ih j rfl
      omega
  have hsum_range : ∑ k ∈ Finset.range S.card, k ^ 2 = ∑ i : Fin S.card, i.val ^ 2 :=
    (Fin.sum_univ_eq_sum_range (fun k ↦ k ^ 2) S.card).symm
  have hsum_S : ∑ i : Fin S.card, (e i) ^ 2 = ∑ k ∈ S, k ^ 2 := by
    rw [← Finset.sum_image (f := fun x ↦ x ^ 2) (g := fun i : Fin S.card ↦ e i)
      (fun a _ b _ hab ↦ e.injective hab)]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    · intro hx
      exact ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩,
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
  rw [hsum_range, ← hsum_S]
  exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hle i) 2

/-- Closed-form identity `6 * ∑ k ∈ Finset.range m, k ^ 2 = (m - 1) * m * (2 * m - 1)` in `ℤ`. -/
theorem six_mul_sum_range_sq (m : ℕ) :
    6 * (∑ k ∈ Finset.range m, (k : ℤ) ^ 2) = ((m : ℤ) - 1) * (m : ℤ) * (2 * (m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The sum of squares of all `n²` entries of an Euler magic matrix of order `n` with constant
`γ` equals `n * γ`. -/
theorem sum_sq_all_entries_eq_order_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) :
    ∑ p : Fin n × Fin n, (M p.1 p.2) ^ 2 = (n : ℤ) * γ := by
  rw [Fintype.sum_prod_type]
  simp [hM.row_sq_sum]

/-- For any proper Euler magic matrix of order `n` with constant `γ`,
`∑ k ∈ Finset.range (n ^ 2), (k : ℤ) ^ 2 ≤ (n : ℤ) * γ`. -/
theorem order_mul_constant_ge_sum_range_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) (hP : IsProper M) :
    ∑ k ∈ Finset.range (n ^ 2), (k : ℤ) ^ 2 ≤ (n : ℤ) * γ := by
  let f : Fin n × Fin n → ℕ := fun p ↦ (M p.1 p.2).natAbs
  have hf : Function.Injective f := (isProper_iff_injective_natAbs M).mp hP
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = n ^ 2 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hNat : ∑ k ∈ Finset.range (n ^ 2), k ^ 2 ≤ ∑ k ∈ S, k ^ 2 := by
    rw [← hScard]
    exact sum_sq_finset_ge_range S
  have hInt : ∑ k ∈ Finset.range (n ^ 2), (k : ℤ) ^ 2 ≤ ∑ k ∈ S, (k : ℤ) ^ 2 := by
    exact_mod_cast hNat
  have hSsum : ∑ k ∈ S, (k : ℤ) ^ 2 = (n : ℤ) * γ := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
    simp only [f, Int.natAbs_sq]
    exact sum_sq_all_entries_eq_order_mul hM
  linarith

/-- Elementary lower bound for order `6`: if `M` is a proper Euler magic matrix of order `6` with
constant `γ`, then `2485 ≤ γ`. -/
theorem constant_ge_of_order_six {M : Matrix (Fin 6) (Fin 6) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) (hP : IsProper M) :
    2485 ≤ γ := by
  have hbound := order_mul_constant_ge_sum_range_sq hM hP
  have hsum : ∑ k ∈ Finset.range 36, (k : ℤ) ^ 2 = 14910 := by decide
  norm_num at hbound
  linarith

end Papers.arxiv_2608_15318
