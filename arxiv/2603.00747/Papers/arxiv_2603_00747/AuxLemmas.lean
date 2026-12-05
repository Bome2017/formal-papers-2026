module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00747.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Auxiliary Statements (Lemmas 1 and 2) for `arXiv:2603.00747`

Formalization of the auxiliary algebraic and measure-theoretic lemmas in Section 2.3 of Anna
Kazakova's `arXiv:2603.00747`, proved under standard Lean axioms:

* Bitwise evaluation of multidimensional Walsh–Paley characters at shifted generator vectors
  `dyadicGenVec k σ` and Plotnikov's base-case character sum over `parityZeroVecs d`.
* Lemma 1 (`lem_1_character`, `lem_1`): character and cubic partial-sum cancellation identity over
  `parityZeroVecs d` for strictly decreasing dyadic block exponents `k_0 > ⋯ > k_{l-1}` (with the
  corrected generator index `k j` matching 0-based `e_k` and `W_n`).
* Alternating-sign Lemma 1 variants (`sum_sigmaWeight_cubicPartialSum_sub`, `lem_1_alt_split`)
  over `Fin d → ZMod 2` and split coordinates `Fin d ≃ ι₁ ⊕ ι₂`, used in Theorem 1 (`th-2-1`).
* Lemma 2 (`lem_2`, `lem_2_fintype`): Haar-measure density argument yielding shifted dyadic grid
  constellations inside any positive-measure Borel subset of a dyadic cube.
* Errata counterexamples (`lem_1_shifted_index_counterexample`, `th_2_1_proof_sum_counterexample`,
  `contraction_literal_eq_counterexample`) documenting literal source discrepancies.

## Source correspondence

* `Kazakova.tex`, Section 2.3 (`lem-1`, `eq-0-0`, `eq-0-2`,
  `lem-2`, `eq-lem-2`), and Section 3.2 (`Eq:1:4` setup).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h11, hv0, hv1]

private theorem neg_one_pow_sum_val {ι : Type*} [Fintype ι] (σ : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ l : ι, σ l).val = (-1 : ℂ) ^ (∑ l : ι, (σ l).val) := by
  have h1 : ∀ s : Finset ι, (-1 : ℂ) ^ (∑ l ∈ s, σ l).val = ∏ l ∈ s, (-1 : ℂ) ^ (σ l).val := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, neg_one_pow_val_add, ih]
  have h2 : ∀ s : Finset ι,
      (-1 : ℂ) ^ (∑ l ∈ s, (σ l).val) = ∏ l ∈ s, (-1 : ℂ) ^ (σ l).val := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, pow_add, ih]
  exact (h1 Finset.univ).trans (h2 Finset.univ).symm

private theorem sum_parityZeroVecs_eq {d : ℕ} (f : (Fin d → ZMod 2) → ℂ) :
    ∑ σ ∈ parityZeroVecs d, f σ =
      (2 : ℂ)⁻¹ * (∑ σ : Fin d → ZMod 2, f σ +
        ∑ σ : Fin d → ZMod 2, (∏ l : Fin d, (-1 : ℂ) ^ (σ l).val) * f σ) := by
  rw [parityZeroVecs_def, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : ∏ l : Fin d, (-1 : ℂ) ^ (σ l).val = (-1 : ℂ) ^ (∑ l : Fin d, σ l).val := by
    rw [neg_one_pow_sum_val]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction with
    | empty => simp
    | @insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, pow_add, ih]
  rw [hprod]
  rcases zmod2_cases (∑ l : Fin d, σ l) with h0 | h1
  · simp [h0]; ring
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hv : (1 : ZMod 2).val = 1 := rfl
    simp [h1, hne, hv]

/-- Evaluation of the 1D Walsh character `w_n` at the generator `e_k`. -/
theorem walsh_dyadicGen (n k : ℕ) :
    CantorDyadicGroup.walsh n (dyadicGen k) = (-1 : ℝ) ^ ((n / 2 ^ k) % 2) := by
  let m := max k n + 1
  have hn_lt : n < 2 ^ m := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hk_lt : k < m := by omega
  rw [CantorDyadicGroup.walsh_eq_prod_of_lt_two_pow hn_lt]
  rw [Finset.prod_eq_single k]
  · have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp [dyadicGen_apply, hv1]
  · intro i _ hik
    simp [dyadicGen_apply, hik]
  · intro hk_mem
    exact absurd (Finset.mem_range.mpr hk_lt) hk_mem

private theorem walsh_ite_dyadicGen (n k : ℕ) (s : ZMod 2) :
    (CantorDyadicGroup.walsh n (if s = 0 then 0 else dyadicGen k) : ℂ) =
      (-1 : ℂ) ^ (((n / 2 ^ k) % 2) * s.val) := by
  rcases zmod2_cases s with rfl | rfl
  · simp
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hv : (1 : ZMod 2).val = 1 := rfl
    simp [hne, hv, walsh_dyadicGen]

/-- Evaluation of `W_n` at the shifted generator vector `e_k^σ`. -/
theorem walshVec_dyadicGenVec {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (σ : Fin d → ZMod 2) :
    walshVec n (dyadicGenVec k σ) =
      ∏ l : Fin d, (-1 : ℂ) ^ (((n l / 2 ^ k) % 2) * (σ l).val) := by
  rw [walshVec_def]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [dyadicGenVec_apply, walsh_ite_dyadicGen]

private theorem sum_zmod2_eq (f : ZMod 2 → ℂ) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  rw [Finset.sum_pair (by decide)]

private theorem div_two_pow_mod_two_of_lt {n k : ℕ} (hn : n < 2 ^ (k + 1)) :
    (n / 2 ^ k) % 2 = if 2 ^ k ≤ n then 1 else 0 := by
  have h2k : 0 < 2 ^ k := by positivity
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  split_ifs with hle
  · have hsub : n - 2 ^ k < 2 ^ k := by omega
    have hdiv : n / 2 ^ k = 1 := by
      have heq : n = (n - 2 ^ k) + 1 * 2 ^ k := by omega
      rw [heq, Nat.add_mul_div_right _ _ h2k, Nat.div_eq_of_lt hsub]
    rw [hdiv]
  · have hlt : n < 2 ^ k := by omega
    rw [Nat.div_eq_of_lt hlt]

/-- Base case (`l = 1`) of Lemma 1 (`lem-1`, Plotnikov 2010 Lemma 3): sum of `W_n(e_k^σ)`
over even-parity bit vectors `σ ∈ Σ^d_2` when `n l < 2^(k+1)` for all `l` and
`2^k ≤ n l₀` for at least one `l₀`. -/
theorem sum_parityZeroVecs_walshVec_dyadicGenVec {d : ℕ} (k : ℕ) {n : Fin d → ℕ}
    (hn_hi : ∀ l : Fin d, n l < 2 ^ (k + 1)) (hn_lo : ∃ l₀ : Fin d, 2 ^ k ≤ n l₀) :
    ∑ σ ∈ parityZeroVecs d, walshVec n (dyadicGenVec k σ) =
      if ∀ l : Fin d, 2 ^ k ≤ n l then (2 : ℂ) ^ (d - 1) else 0 := by
  obtain ⟨l₀, hl₀⟩ := hn_lo
  have hd : 0 < d := l₀.pos
  simp_rw [walshVec_dyadicGenVec]
  rw [sum_parityZeroVecs_eq]
  let b : Fin d → ℕ := fun l ↦ (n l / 2 ^ k) % 2
  have hb_eq : ∀ l : Fin d, b l = if 2 ^ k ≤ n l then 1 else 0 := fun l ↦
    div_two_pow_mod_two_of_lt (hn_hi l)
  have hsum1 :
      (∑ σ : Fin d → ZMod 2, ∏ l : Fin d, (-1 : ℂ) ^ (b l * (σ l).val)) = 0 := by
    have hprod := (Finset.prod_univ_sum (t := fun _ : Fin d ↦ (Finset.univ : Finset (ZMod 2)))
      (f := fun l (x : ZMod 2) ↦ (-1 : ℂ) ^ (b l * x.val))).symm
    rw [Fintype.piFinset_univ] at hprod
    rw [hprod]
    refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    rw [sum_zmod2_eq]
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hb0 : b l₀ = 1 := by rw [hb_eq l₀, ite_eq_left hl₀]
    simp [hv0, hv1, hb0]
  have hsum2 :
      (∑ σ : Fin d → ZMod 2,
        (∏ l : Fin d, (-1 : ℂ) ^ (σ l).val) * ∏ l : Fin d, (-1 : ℂ) ^ (b l * (σ l).val)) =
      ∏ l : Fin d, (1 - (-1 : ℂ) ^ (b l)) := by
    have hrew : ∀ σ : Fin d → ZMod 2,
        (∏ l : Fin d, (-1 : ℂ) ^ (σ l).val) * ∏ l : Fin d, (-1 : ℂ) ^ (b l * (σ l).val) =
        ∏ l : Fin d, (-1 : ℂ) ^ ((1 + b l) * (σ l).val) := fun σ ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← pow_add, ← one_add_mul]
    simp_rw [hrew]
    have hprod := (Finset.prod_univ_sum (t := fun _ : Fin d ↦ (Finset.univ : Finset (ZMod 2)))
      (f := fun l (x : ZMod 2) ↦ (-1 : ℂ) ^ ((1 + b l) * x.val))).symm
    rw [Fintype.piFinset_univ] at hprod
    rw [hprod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [sum_zmod2_eq]
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [hv0, mul_zero, pow_zero, hv1, mul_one, pow_add, pow_one]
    ring
  rw [hsum1, zero_add, hsum2]
  split_ifs with h_all
  · have hprod_two : ∏ l : Fin d, (1 - (-1 : ℂ) ^ (b l)) = (2 : ℂ) ^ d := by
      have hterm : ∀ l : Fin d, (1 - (-1 : ℂ) ^ (b l)) = 2 := fun l ↦ by
        rw [hb_eq l, ite_eq_left (h_all l)]; norm_num
      simp [hterm]
    rw [hprod_two]
    have hpow : (2 : ℂ) ^ d = 2 * (2 : ℂ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  · push Not at h_all
    obtain ⟨l₁, hl₁⟩ := h_all
    have hzero : ∏ l : Fin d, (1 - (-1 : ℂ) ^ (b l)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ l₁) ?_
      rw [hb_eq l₁, ite_eq_right (not_le.mpr hl₁)]
      norm_num
    rw [hzero, mul_zero]

private theorem sum_piFinset_succ {α : Type*} (m : ℕ) (s : Finset α)
    (F : (Fin (m + 1) → α) → ℂ) :
    (∑ σ ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ s), F σ) =
      ∑ x ∈ s, ∑ τ ∈ Fintype.piFinset (fun _ : Fin m ↦ s), F (Fin.snoc τ x) := by
  classical
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro j
    refine Fin.lastCases (by simpa [Fin.snoc_last] using hp.1) (fun i ↦ ?_) j
    simpa [Fin.snoc_castSucc] using hp.2 i
  · intro p₁ _ p₂ _ heq
    have hlast : p₁.1 = p₂.1 := by
      have := congrFun heq (Fin.last m)
      simpa [Fin.snoc_last] using this
    have hinit : p₁.2 = p₂.2 := by
      ext j
      have := congrFun heq (Fin.castSucc j)
      simpa [Fin.snoc_castSucc] using this
    exact Prod.ext hlast hinit
  · intro σ hσ
    rw [Fintype.mem_piFinset] at hσ
    refine ⟨(σ (Fin.last m), Fin.init σ), ?_, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨hσ (Fin.last m), fun j ↦ hσ (Fin.castSucc j)⟩
    · exact Fin.snoc_init_self σ
  · intro p _
    rfl

private theorem lem_1_character_aux (m : ℕ) :
    ∀ {d : ℕ} (_ : 0 < d) (k : Fin (m + 1) → ℕ) (_ : StrictAnti k) (r : ℕ)
      (_ : r < 2 ^ k (Fin.last m)) (n : Fin d → ℕ) (g : DyadicVec d)
      (_ : ∀ q : Fin d, n q ≤ (∑ j : Fin (m + 1), 2 ^ k j) + r)
      (_ : ∃ q : Fin d, (∑ j : Fin (m + 1), 2 ^ k j) ≤ n q),
      (∑ σ ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ parityZeroVecs d),
        walshVec n (g + ∑ j : Fin (m + 1), dyadicGenVec (k j) (σ j))) =
      if ∀ q : Fin d, (∑ j : Fin (m + 1), 2 ^ k j) ≤ n q then
        (2 : ℂ) ^ ((m + 1) * (d - 1)) * walshVec n g
      else 0 := by
  induction m with
  | zero =>
    intro d hd k hk r hr n g hn_hi hn_lo
    have hr' : r < 2 ^ k 0 := hr
    have hsum_k : (∑ j : Fin 1, 2 ^ k j) = 2 ^ k 0 := Fin.sum_univ_one _
    have hn_hi' : ∀ q : Fin d, n q < 2 ^ (k 0 + 1) := fun q ↦ by
      have hq := hn_hi q
      rw [hsum_k] at hq
      rw [pow_succ']
      omega
    have hn_lo' : ∃ q : Fin d, 2 ^ k 0 ≤ n q := by simpa [hsum_k] using hn_lo
    have hbij :
        (∑ σ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ parityZeroVecs d),
          walshVec n (g + ∑ j : Fin 1, dyadicGenVec (k j) (σ j))) =
        ∑ τ ∈ parityZeroVecs d, walshVec n (g + dyadicGenVec (k 0) τ) := by
      refine Finset.sum_bij (fun σ _ ↦ σ 0) ?_ ?_ ?_ ?_
      · intro σ hσ; exact Fintype.mem_piFinset.mp hσ 0
      · intro σ₁ _ σ₂ _ h; funext i; rw [Fin.eq_zero i]; exact h
      · intro τ hτ; exact ⟨fun _ ↦ τ, Fintype.mem_piFinset.mpr fun _ ↦ hτ, rfl⟩
      · intro σ _; simp
    rw [hbij]
    have hmul :
        (∑ τ ∈ parityZeroVecs d, walshVec n (g + dyadicGenVec (k 0) τ)) =
        walshVec n g * ∑ τ ∈ parityZeroVecs d, walshVec n (dyadicGenVec (k 0) τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ walshVec_add n g (dyadicGenVec (k 0) τ)
    rw [hmul, sum_parityZeroVecs_walshVec_dyadicGenVec (k 0) hn_hi' hn_lo']
    simp only [hsum_k]
    split_ifs <;> ring
  | succ m ih =>
    intro d hd k hk r hr n g hn_hi hn_lo
    let k' : Fin (m + 1) → ℕ := fun j ↦ k (Fin.castSucc j)
    have hk' : StrictAnti k' := fun _ _ h ↦ hk (Fin.castSucc_lt_castSucc_iff.mpr h)
    let k_last : ℕ := k (Fin.last (m + 1))
    let M1' : ℕ := ∑ j : Fin (m + 1), 2 ^ k' j
    have hM1_eq : (∑ j : Fin (m + 2), 2 ^ k j) = M1' + 2 ^ k_last := by
      rw [Fin.sum_univ_castSucc]
    let r' : ℕ := 2 ^ k_last + r
    have hk_lt_last : k_last < k' (Fin.last m) := by
      apply hk
      change (Fin.castSucc (Fin.last m) : Fin (m + 2)) < Fin.last (m + 1)
      simp [Fin.lt_def]
    have hr_lt : r < 2 ^ k_last := hr
    have hr' : r' < 2 ^ k' (Fin.last m) := by
      have h1 : k_last + 1 ≤ k' (Fin.last m) := hk_lt_last
      have h2 : 2 ^ (k_last + 1) ≤ 2 ^ k' (Fin.last m) := Nat.pow_le_pow_right (by decide) h1
      have h3 : r' < 2 ^ (k_last + 1) := by dsimp [r']; rw [pow_succ']; omega
      exact lt_of_lt_of_le h3 h2
    have hn_hi' : ∀ q : Fin d, n q ≤ M1' + r' := fun q ↦ by
      have hq := hn_hi q
      rw [hM1_eq] at hq
      dsimp [r']
      omega
    have hn_lo' : ∃ q : Fin d, M1' ≤ n q := by
      obtain ⟨q, hq⟩ := hn_lo
      rw [hM1_eq] at hq
      exact ⟨q, le_trans (Nat.le_add_right M1' _) hq⟩
    rw [sum_piFinset_succ]
    have hinner : ∀ σ_last ∈ parityZeroVecs d,
        (∑ τ ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ parityZeroVecs d),
          walshVec n (g + ∑ j : Fin (m + 2),
            dyadicGenVec (k j) (Fin.snoc (α := fun _ ↦ Fin d → ZMod 2) τ σ_last j))) =
        if ∀ q : Fin d, M1' ≤ n q then
          (2 : ℂ) ^ ((m + 1) * (d - 1)) * walshVec n (g + dyadicGenVec k_last σ_last)
        else 0 := fun σ_last _ ↦ by
      have hsplit : ∀ τ : Fin (m + 1) → Fin d → ZMod 2,
          g + ∑ j : Fin (m + 2),
            dyadicGenVec (k j) (Fin.snoc (α := fun _ ↦ Fin d → ZMod 2) τ σ_last j) =
          (g + dyadicGenVec k_last σ_last) +
            ∑ j : Fin (m + 1), dyadicGenVec (k' j) (τ j) := fun τ ↦ by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        change g + ((∑ j : Fin (m + 1), dyadicGenVec (k' j) (τ j)) + dyadicGenVec k_last σ_last) =
          (g + dyadicGenVec k_last σ_last) + ∑ j : Fin (m + 1), dyadicGenVec (k' j) (τ j)
        abel
      simp_rw [hsplit]
      exact ih hd k' hk' r' hr' n (g + dyadicGenVec k_last σ_last) hn_hi' hn_lo'
    rw [Finset.sum_congr rfl hinner]
    by_cases hM1'_all : ∀ q : Fin d, M1' ≤ n q
    · simp only [ite_eq_left hM1'_all]
      rw [← Finset.mul_sum]
      let s : Fin d → ℕ := fun q ↦ n q - M1'
      have hn_eq : ∀ q : Fin d, n q = M1' + s q := fun q ↦ (Nat.add_sub_of_le (hM1'_all q)).symm
      have hs_hi : ∀ q : Fin d, s q < 2 ^ (k_last + 1) := fun q ↦ by
        have hq := hn_hi q
        rw [hM1_eq] at hq
        have hs_le : s q ≤ 2 ^ k_last + r := by dsimp only [s]; omega
        rw [pow_succ']
        omega
      have hs_lo : ∃ q : Fin d, 2 ^ k_last ≤ s q := by
        obtain ⟨q, hq⟩ := hn_lo
        rw [hM1_eq] at hq
        exact ⟨q, by dsimp only [s]; have := hM1'_all q; omega⟩
      have hdvd : 2 ^ (k_last + 1) ∣ M1' := by
        refine Finset.dvd_sum fun j _ ↦ ?_
        apply Nat.pow_dvd_pow
        have hj : Fin.castSucc j < Fin.last (m + 1) := Fin.castSucc_lt_last j
        exact hk hj
      have hbit_eq : ∀ q : Fin d, (n q / 2 ^ k_last) % 2 = (s q / 2 ^ k_last) % 2 := fun q ↦ by
        rcases hdvd with ⟨t, ht⟩
        have hdiv : n q / 2 ^ k_last = 2 * t + s q / 2 ^ k_last := by
          have heq : n q = s q + (2 * t) * 2 ^ k_last := by
            rw [hn_eq q, ht, pow_succ']; ring
          rw [heq, Nat.add_mul_div_right _ _ (by positivity)]
          omega
        rw [hdiv, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      have hwalsh_eq : ∀ σ_last : Fin d → ZMod 2,
          walshVec n (g + dyadicGenVec k_last σ_last) =
          walshVec n g * walshVec s (dyadicGenVec k_last σ_last) := fun σ_last ↦ by
        rw [walshVec_add, walshVec_dyadicGenVec, walshVec_dyadicGenVec]
        congr 1
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [hbit_eq q]
      simp_rw [hwalsh_eq, ← Finset.mul_sum]
      rw [sum_parityZeroVecs_walshVec_dyadicGenVec k_last hs_hi hs_lo]
      have hcond : (∀ q : Fin d, 2 ^ k_last ≤ s q) ↔
          (∀ q : Fin d, (∑ j : Fin (m + 2), 2 ^ k j) ≤ n q) := by
        simp only [hM1_eq]
        constructor <;> intro h q <;> have hq := h q <;> have hle := hM1'_all q <;>
          dsimp only [s] at * <;> omega
      simp only [hcond]
      split_ifs
      · have hpow : (2 : ℂ) ^ ((m + 2) * (d - 1)) =
            (2 : ℂ) ^ ((m + 1) * (d - 1)) * (2 : ℂ) ^ (d - 1) := by
          rw [← pow_add]; congr 1; ring
        rw [hpow]; ring
      · simp
    · simp only [ite_eq_right hM1'_all, Finset.sum_const_zero]
      have hnot : ¬ (∀ q : Fin d, (∑ j : Fin (m + 2), 2 ^ k j) ≤ n q) := fun h ↦
        hM1'_all fun q ↦ by have hq := h q; rw [hM1_eq] at hq; omega
      rw [ite_eq_right hnot]

/-- Character identity `(2.12)` (`eq-0-2`) from Lemma 1 (`lem-1`), with the corrected
generator index `k j` matching 0-based `e_k` and `W_n`. -/
theorem lem_1_character {d l : ℕ} (hd : 0 < d) (hl : 1 ≤ l) (k : Fin l → ℕ)
    (hk : StrictAnti k) (r : ℕ) (hr : r < 2 ^ k ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩)
    (n : Fin d → ℕ) (g : DyadicVec d)
    (hn_hi : ∀ q : Fin d, n q ≤ (∑ j : Fin l, 2 ^ k j) + r)
    (hn_lo : ∃ q : Fin d, (∑ j : Fin l, 2 ^ k j) ≤ n q) :
    (∑ σ ∈ Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d),
      walshVec n (g + ∑ j : Fin l, dyadicGenVec (k j) (σ j))) =
    if ∀ q : Fin d, (∑ j : Fin l, 2 ^ k j) ≤ n q then
      (2 : ℂ) ^ (l * (d - 1)) * walshVec n g
    else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact lem_1_character_aux m hd k hk r hr n g hn_hi hn_lo

/-- Lemma 1 (`lem-1`, eq. `(2.11)`) with the corrected generator index `k j` matching 0-based
`e_k` and `W_n`. -/
theorem lem_1 {d l : ℕ} (hd : 0 < d) (hl : 1 ≤ l) (k : Fin l → ℕ) (hk : StrictAnti k)
    (r : ℕ) (hr : r < 2 ^ k ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩)
    (c : WalshSeries d) (g : DyadicVec d) :
    let M1 := ∑ j : Fin l, 2 ^ k j
    let M2 := M1 + r
    (∑ σ ∈ Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d),
      (cubicPartialSum c (M2 + 1) (g + ∑ j : Fin l, dyadicGenVec (k j) (σ j)) -
       cubicPartialSum c M1 (g + ∑ j : Fin l, dyadicGenVec (k j) (σ j)))) =
    (2 : ℂ) ^ (l * (d - 1)) *
      ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc M1 M2),
        c n * walshVec n g := by
  intro M1 M2
  let S_hi := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (M2 + 1))
  let S_lo := Fintype.piFinset (fun _ : Fin d ↦ Finset.range M1)
  let V := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc M1 M2)
  have hS_sub : S_lo ⊆ S_hi := by
    intro n hn
    rw [Fintype.mem_piFinset] at hn ⊢
    intro q
    exact Finset.mem_range.mpr ((Finset.mem_range.mp (hn q)).trans_le (by omega))
  have hdiff : ∀ h : DyadicVec d,
      cubicPartialSum c (M2 + 1) h - cubicPartialSum c M1 h =
      ∑ n ∈ S_hi \ S_lo, c n * walshVec n h := fun h ↦ by
    simp only [cubicPartialSum_def, partialSum_def]
    exact eq_sub_of_add_eq (Finset.sum_sdiff hS_sub) |>.symm
  simp_rw [hdiff]
  rw [Finset.sum_comm]
  have hV_sub : V ⊆ S_hi \ S_lo := by
    intro n hn
    rw [Fintype.mem_piFinset] at hn
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun q ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hn q)).2), ?_⟩
    push Not
    refine ⟨⟨0, hd⟩, ?_⟩
    rw [Finset.mem_range, not_lt]
    exact (Finset.mem_Icc.mp (hn ⟨0, hd⟩)).1
  have hterm : ∀ n ∈ S_hi \ S_lo,
      (∑ σ ∈ Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d),
        c n * walshVec n (g + ∑ j : Fin l, dyadicGenVec (k j) (σ j))) =
      if n ∈ V then (2 : ℂ) ^ (l * (d - 1)) * (c n * walshVec n g) else 0 := fun n hn ↦ by
    rw [← Finset.mul_sum]
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hn
    rcases hn with ⟨hn_hi', hn_lo'⟩
    push Not at hn_lo'
    have hn_hi : ∀ q : Fin d, n q ≤ M2 := fun q ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (hn_hi' q))
    have hn_lo : ∃ q : Fin d, M1 ≤ n q := by
      obtain ⟨q, hq⟩ := hn_lo'
      exact ⟨q, not_lt.mp (by simpa [Finset.mem_range] using hq)⟩
    rw [lem_1_character hd hl k hk r hr n g hn_hi hn_lo]
    have hmem : n ∈ V ↔ ∀ q : Fin d, M1 ≤ n q := by
      rw [Fintype.mem_piFinset]
      exact ⟨fun h q ↦ (Finset.mem_Icc.mp (h q)).1,
        fun h q ↦ Finset.mem_Icc.mpr ⟨h q, hn_hi q⟩⟩
    simp only [hmem]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_sdiff hV_sub]
  have hsdiff0 :
      ∑ n ∈ (S_hi \ S_lo) \ V,
          (if n ∈ V then (2 : ℂ) ^ (l * (d - 1)) * (c n * walshVec n g) else 0) =
        0 :=
    Finset.sum_eq_zero fun n hn ↦ by rw [ite_eq_right (Finset.mem_sdiff.mp hn).2]
  have hV_sum :
      ∑ n ∈ V, (if n ∈ V then (2 : ℂ) ^ (l * (d - 1)) * (c n * walshVec n g) else 0) =
        (2 : ℂ) ^ (l * (d - 1)) * ∑ n ∈ V, c n * walshVec n g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left hn]
  rw [hsdiff0, zero_add, hV_sum]

/-- Alternating parity sign `(-1)^{|σ|}` for bit-flip vectors `σ : ι → ZMod 2`. -/
def sigmaWeight {ι : Type*} [Fintype ι] (σ : ι → ZMod 2) : ℂ :=
  (-1 : ℂ) ^ (∑ l : ι, (σ l).val)

theorem sigmaWeight_def {ι : Type*} [Fintype ι] (σ : ι → ZMod 2) :
    sigmaWeight σ = (-1 : ℂ) ^ (∑ l : ι, (σ l).val) := by
  unfold sigmaWeight; rfl

theorem sigmaWeight_eq_prod {ι : Type*} [Fintype ι] (σ : ι → ZMod 2) :
    sigmaWeight σ = ∏ l : ι, (-1 : ℂ) ^ (σ l).val := by
  classical
  rw [sigmaWeight_def]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.prod_insert has, pow_add, ih]

private theorem sum_sigmaWeight_prod_walsh_dyadicGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {n : ι → ℕ} (hn : ∀ a : ι, n a < 2 ^ (k + 1)) :
    (∑ σ : ι → ZMod 2, sigmaWeight σ *
      ∏ a : ι, (CantorDyadicGroup.walsh (n a)
        (if σ a = 0 then 0 else dyadicGen k) : ℂ)) =
    if ∀ a : ι, 2 ^ k ≤ n a then (2 : ℂ) ^ (Fintype.card ι) else 0 := by
  let b : ι → ℕ := fun a ↦ (n a / 2 ^ k) % 2
  have hb_eq : ∀ a : ι, b a = if 2 ^ k ≤ n a then 1 else 0 := fun a ↦
    div_two_pow_mod_two_of_lt (hn a)
  have hrew : ∀ σ : ι → ZMod 2,
      sigmaWeight σ * ∏ a : ι, (CantorDyadicGroup.walsh (n a)
        (if σ a = 0 then 0 else dyadicGen k) : ℂ) =
      ∏ a : ι, (-1 : ℂ) ^ ((1 + b a) * (σ a).val) := fun σ ↦ by
    rw [sigmaWeight_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [walsh_ite_dyadicGen, ← pow_add, ← one_add_mul]
  simp_rw [hrew]
  have hprod := (Finset.prod_univ_sum (t := fun _ : ι ↦ (Finset.univ : Finset (ZMod 2)))
    (f := fun a (x : ZMod 2) ↦ (-1 : ℂ) ^ ((1 + b a) * x.val))).symm
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod]
  have hfac :
      (∏ a : ι, ∑ x : ZMod 2, (-1 : ℂ) ^ ((1 + b a) * x.val)) =
      ∏ a : ι, (1 - (-1 : ℂ) ^ (b a)) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [sum_zmod2_eq]
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [hv0, mul_zero, pow_zero, hv1, mul_one, pow_add, pow_one]
    ring
  rw [hfac]
  split_ifs with h_all
  · have hterm : ∀ a : ι, (1 - (-1 : ℂ) ^ (b a)) = 2 := fun a ↦ by
      rw [hb_eq a, ite_eq_left (h_all a)]; norm_num
    simp [hterm]
  · push Not at h_all
    obtain ⟨a₀, ha₀⟩ := h_all
    refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
    rw [hb_eq a₀, ite_eq_right (not_le.mpr ha₀)]
    norm_num

/-- Alternating-sign character identity for `dyadicGenVec k σ` over `σ : Fin d → ZMod 2`. -/
theorem sum_sigmaWeight_walshVec_dyadicGenVec {d : ℕ} (k : ℕ) {n : Fin d → ℕ}
    (hn : ∀ l : Fin d, n l < 2 ^ (k + 1)) (g : DyadicVec d) :
    (∑ σ : Fin d → ZMod 2, sigmaWeight σ * walshVec n (g + dyadicGenVec k σ)) =
      if ∀ l : Fin d, 2 ^ k ≤ n l then (2 : ℂ) ^ d * walshVec n g else 0 := by
  have hrew : ∀ σ : Fin d → ZMod 2,
      sigmaWeight σ * walshVec n (g + dyadicGenVec k σ) =
      walshVec n g * (sigmaWeight σ *
        ∏ l : Fin d, (CantorDyadicGroup.walsh (n l)
          (if σ l = 0 then 0 else dyadicGen k) : ℂ)) := fun σ ↦ by
    rw [walshVec_add, walshVec_def, walshVec_def]
    have hprod : ∏ l : Fin d, (CantorDyadicGroup.walsh (n l) (dyadicGenVec k σ l) : ℂ) =
        ∏ l : Fin d, (CantorDyadicGroup.walsh (n l)
          (if σ l = 0 then 0 else dyadicGen k) : ℂ) :=
      Finset.prod_congr rfl fun l _ ↦ by rw [dyadicGenVec_apply]
    rw [hprod]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [sum_sigmaWeight_prod_walsh_dyadicGen k hn, Fintype.card_fin]
  split_ifs <;> ring

/-- Alternating-sign Lemma 1 variant (`lem_1_alt`) on cubic partial sums `S_{2^k + m} - S_{2^k}`
for `m ≤ 2^k`. -/
theorem sum_sigmaWeight_cubicPartialSum_sub {d : ℕ} (k m : ℕ) (hm : m ≤ 2 ^ k)
    (c : WalshSeries d) (g : DyadicVec d) :
    (∑ σ : Fin d → ZMod 2, sigmaWeight σ *
      (cubicPartialSum c (2 ^ k + m) (g + dyadicGenVec k σ) -
       cubicPartialSum c (2 ^ k) (g + dyadicGenVec k σ))) =
    if d = 0 then 0 else
    (2 : ℂ) ^ d * ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (2 ^ k) (2 ^ k + m)),
      c n * walshVec n g := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [cubicPartialSum_def, partialSum_def]
  · rw [ite_eq_right hd0]
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let S_hi := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k + m))
    let S_lo := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k))
    let V := Fintype.piFinset (fun _ : Fin d ↦ Finset.Ico (2 ^ k) (2 ^ k + m))
    have hS_sub : S_lo ⊆ S_hi := by
      intro n hn
      rw [Fintype.mem_piFinset] at hn ⊢
      intro l
      exact Finset.mem_range.mpr ((Finset.mem_range.mp (hn l)).trans_le (by omega))
    have hdiff : ∀ h : DyadicVec d,
        cubicPartialSum c (2 ^ k + m) h - cubicPartialSum c (2 ^ k) h =
        ∑ n ∈ S_hi \ S_lo, c n * walshVec n h := fun h ↦ by
      simp only [cubicPartialSum_def, partialSum_def]
      exact (eq_sub_of_add_eq (Finset.sum_sdiff hS_sub)).symm
    simp_rw [hdiff]
    conv_lhs =>
      arg 2; ext σ
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hV_sub : V ⊆ S_hi \ S_lo := by
      intro n hn
      rw [Fintype.mem_piFinset] at hn
      rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun l ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp (hn l)).2, ?_⟩
      push Not
      refine ⟨⟨0, hd⟩, ?_⟩
      rw [Finset.mem_range, not_lt]
      exact (Finset.mem_Ico.mp (hn ⟨0, hd⟩)).1
    have hterm : ∀ n ∈ S_hi \ S_lo,
        (∑ σ : Fin d → ZMod 2, sigmaWeight σ * (c n * walshVec n (g + dyadicGenVec k σ))) =
        if n ∈ V then (2 : ℂ) ^ d * (c n * walshVec n g) else 0 := fun n hn ↦ by
      have hmul : ∀ σ : Fin d → ZMod 2,
          sigmaWeight σ * (c n * walshVec n (g + dyadicGenVec k σ)) =
          c n * (sigmaWeight σ * walshVec n (g + dyadicGenVec k σ)) := fun σ ↦ by ring
      simp_rw [hmul, ← Finset.mul_sum]
      rw [Finset.mem_sdiff, Fintype.mem_piFinset] at hn
      have hn_hi : ∀ l : Fin d, n l < 2 ^ (k + 1) := fun l ↦ by
        have hl := Finset.mem_range.mp (hn.1 l)
        rw [pow_succ']
        omega
      rw [sum_sigmaWeight_walshVec_dyadicGenVec k hn_hi g]
      have hmem : n ∈ V ↔ ∀ l : Fin d, 2 ^ k ≤ n l := by
        rw [Fintype.mem_piFinset]
        exact ⟨fun h l ↦ (Finset.mem_Ico.mp (h l)).1,
          fun h l ↦ Finset.mem_Ico.mpr ⟨h l, Finset.mem_range.mp (hn.1 l)⟩⟩
      simp only [hmem]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_sdiff hV_sub]
    have h0 : ∑ n ∈ (S_hi \ S_lo) \ V,
        (if n ∈ V then (2 : ℂ) ^ d * (c n * walshVec n g) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by rw [ite_eq_right (Finset.mem_sdiff.mp hn).2]
    have hV : ∑ n ∈ V, (if n ∈ V then (2 : ℂ) ^ d * (c n * walshVec n g) else 0) =
        (2 : ℂ) ^ d * ∑ n ∈ V, c n * walshVec n g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left hn]
    rw [h0, zero_add, hV]

/-- Combine two coordinate vectors indexed by `ι₁` and `ι₂` along an equivalence
`e : ι ≃ ι₁ ⊕ ι₂`. -/
def combine {ι ι₁ ι₂ α : Type*} (e : ι ≃ ι₁ ⊕ ι₂) (x₁ : ι₁ → α) (x₂ : ι₂ → α) : ι → α :=
  fun i ↦ Sum.elim x₁ x₂ (e i)

theorem combine_def {ι ι₁ ι₂ α : Type*} (e : ι ≃ ι₁ ⊕ ι₂) (x₁ : ι₁ → α) (x₂ : ι₂ → α) :
    combine e x₁ x₂ = fun i ↦ Sum.elim x₁ x₂ (e i) := by
  unfold combine; rfl

@[simp, grind =]
theorem combine_apply {ι ι₁ ι₂ α : Type*} (e : ι ≃ ι₁ ⊕ ι₂) (x₁ : ι₁ → α) (x₂ : ι₂ → α)
    (i : ι) :
    combine e x₁ x₂ i = Sum.elim x₁ x₂ (e i) := by
  rw [combine_def]

theorem combine_symm_inl {ι ι₁ ι₂ α : Type*} (e : ι ≃ ι₁ ⊕ ι₂) (x₁ : ι₁ → α) (x₂ : ι₂ → α)
    (a : ι₁) :
    combine e x₁ x₂ (e.symm (.inl a)) = x₁ a := by
  simp [combine_apply]

theorem combine_symm_inr {ι ι₁ ι₂ α : Type*} (e : ι ≃ ι₁ ⊕ ι₂) (x₁ : ι₁ → α) (x₂ : ι₂ → α)
    (b : ι₂) :
    combine e x₁ x₂ (e.symm (.inr b)) = x₂ b := by
  simp [combine_apply]

@[simp]
theorem combine_add {ι ι₁ ι₂ α : Type*} [Add α] (e : ι ≃ ι₁ ⊕ ι₂)
    (x₁ y₁ : ι₁ → α) (x₂ y₂ : ι₂ → α) :
    combine e (x₁ + y₁) (x₂ + y₂) = combine e x₁ x₂ + combine e y₁ y₂ := by
  ext i
  rcases hi : e i with a | b <;> simp [hi]

theorem walshVec_combine {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : Fin d ≃ ι₁ ⊕ ι₂) (n₁ : ι₁ → ℕ) (n₂ : ι₂ → ℕ)
    (x₁ : ι₁ → CantorDyadicGroup) (x₂ : ι₂ → CantorDyadicGroup) :
    walshVec (combine e n₁ n₂) (combine e x₁ x₂) =
      (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (x₁ a) : ℂ)) *
        (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (x₂ b) : ℂ)) := by
  rw [walshVec_def, Fintype.prod_equiv e _ (fun z ↦ match z with
    | .inl a => (CantorDyadicGroup.walsh (n₁ a) (x₁ a) : ℂ)
    | .inr b => (CantorDyadicGroup.walsh (n₂ b) (x₂ b) : ℂ)) (fun l ↦ by
      rcases hl : e l with a | b <;> simp [combine_apply, hl])]
  exact Fintype.prod_sum_type _

private theorem sum_piFinset_split {d : ℕ} {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : Fin d ≃ ι₁ ⊕ ι₂)
    (s : Finset α) (f : (Fin d → α) → ℂ) :
    (∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ s), f n) =
      ∑ n₁ ∈ Fintype.piFinset (fun _ : ι₁ ↦ s),
        ∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ s), f (combine e n₁ n₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ combine e p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    rcases hi : e i with a | b
    · simpa [combine_apply, hi] using hp.1 a
    · simpa [combine_apply, hi] using hp.2 b
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := by
      ext a
      have := congrFun heq (e.symm (.inl a))
      simpa using this
    have h2 : p₁.2 = p₂.2 := by
      ext b
      have := congrFun heq (e.symm (.inr b))
      simpa using this
    exact Prod.ext h1 h2
  · intro n hn
    rw [Fintype.mem_piFinset] at hn
    refine ⟨(fun a ↦ n (e.symm (.inl a)), fun b ↦ n (e.symm (.inr b))), ?_, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      exact ⟨fun a ↦ hn _, fun b ↦ hn _⟩
    · ext i
      rcases hi : e i with a | b
      · have : e.symm (.inl a) = i := by simp [← hi]
        simp [combine_apply, hi, this]
      · have : e.symm (.inr b) = i := by simp [← hi]
        simp [combine_apply, hi, this]
  · intro _ _
    rfl

/-- Split-coordinate alternating-sign Lemma 1 variant (`lem_1_alt_split`) for a partition
`e : Fin d ≃ ι₁ ⊕ ι₂` with `Nonempty ι₁`, fixed `ξ : ι₂ → CantorDyadicGroup`, and `m ≤ 2^k`. -/
theorem lem_1_alt_split {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [Nonempty ι₁] (e : Fin d ≃ ι₁ ⊕ ι₂)
    (k m : ℕ) (hm : m ≤ 2 ^ k) (c : WalshSeries d)
    (η : ι₁ → CantorDyadicGroup) (ξ : ι₂ → CantorDyadicGroup) :
    (∑ σ : ι₁ → ZMod 2, (-1 : ℂ) ^ (∑ a : ι₁, (σ a).val) *
      (cubicPartialSum c (2 ^ k + m)
          (combine e (η + fun a ↦ if σ a = 0 then 0 else dyadicGen k) ξ) -
       cubicPartialSum c (2 ^ k)
          (combine e (η + fun a ↦ if σ a = 0 then 0 else dyadicGen k) ξ))) =
    (2 : ℂ) ^ (Fintype.card ι₁) *
      ∑ n₁ ∈ Fintype.piFinset (fun _ : ι₁ ↦ Finset.Ico (2 ^ k) (2 ^ k + m)),
        (∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range (2 ^ k + m)),
          c (combine e n₁ n₂) * (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (ξ b) : ℂ))) *
        (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ)) := by
  let δ : (ι₁ → ZMod 2) → (ι₁ → CantorDyadicGroup) := fun σ a ↦
    if σ a = 0 then 0 else dyadicGen k
  have hsub_sum : ∀ N : ℕ, (∀ n₁ : ℕ, n₁ ∈ Finset.range N → n₁ < 2 ^ (k + 1)) →
      (∑ σ : ι₁ → ZMod 2, sigmaWeight σ *
        cubicPartialSum c N (combine e (η + δ σ) ξ)) =
      ∑ n₁ ∈ Fintype.piFinset (fun _ : ι₁ ↦ Finset.range N),
        if ∀ a : ι₁, 2 ^ k ≤ n₁ a then
          (2 : ℂ) ^ (Fintype.card ι₁) *
            (∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range N),
              c (combine e n₁ n₂) * (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (ξ b) : ℂ))) *
            (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ))
        else 0 := fun N hN ↦ by
    simp only [cubicPartialSum_def, partialSum_def]
    have hsplit : ∀ σ : ι₁ → ZMod 2,
        (∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
          c n * walshVec n (combine e (η + δ σ) ξ)) =
        ∑ n₁ ∈ Fintype.piFinset (fun _ : ι₁ ↦ Finset.range N),
          ∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range N),
            c (combine e n₁ n₂) * walshVec (combine e n₁ n₂) (combine e (η + δ σ) ξ) := fun σ ↦
      sum_piFinset_split e (Finset.range N)
        (fun n ↦ c n * walshVec n (combine e (η + δ σ) ξ))
    simp_rw [hsplit]
    conv_lhs =>
      arg 2; ext σ
      simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    have hn₁_lt : ∀ a : ι₁, n₁ a < 2 ^ (k + 1) := fun a ↦
      hN (n₁ a) (Fintype.mem_piFinset.mp hn₁ a)
    have hprod_add : ∀ σ : ι₁ → ZMod 2, ∀ n₂ : ι₂ → ℕ,
        sigmaWeight σ * (c (combine e n₁ n₂) *
          walshVec (combine e n₁ n₂) (combine e (η + δ σ) ξ)) =
        (c (combine e n₁ n₂) * (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (ξ b) : ℂ)) *
          (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ))) *
        (sigmaWeight σ * ∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (δ σ a) : ℂ)) :=
      fun σ n₂ ↦ by
        rw [walshVec_combine]
        have hadd :
            (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) ((η + δ σ) a) : ℂ)) =
            (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ)) *
              (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (δ σ a) : ℂ)) := by
          simp only [Pi.add_apply, CantorDyadicGroup.walsh_add, Complex.ofReal_mul,
            Finset.prod_mul_distrib]
        rw [hadd]
        ring
    rw [Finset.sum_comm]
    have hsum_n₂ :
        (∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range N),
          ∑ σ : ι₁ → ZMod 2,
            sigmaWeight σ * (c (combine e n₁ n₂) *
              walshVec (combine e n₁ n₂) (combine e (η + δ σ) ξ))) =
        (∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range N),
          c (combine e n₁ n₂) * (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (ξ b) : ℂ)) *
            (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ))) *
        (∑ σ : ι₁ → ZMod 2, sigmaWeight σ *
          ∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (δ σ a) : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ hprod_add σ n₂
    rw [hsum_n₂, sum_sigmaWeight_prod_walsh_dyadicGen k hn₁_lt]
    split_ifs with h_all
    · rw [← Finset.sum_mul]; ring
    · simp
  have h1 : ∀ σ : ι₁ → ZMod 2,
      (-1 : ℂ) ^ (∑ a : ι₁, (σ a).val) *
        (cubicPartialSum c (2 ^ k + m) (combine e (η + δ σ) ξ) -
         cubicPartialSum c (2 ^ k) (combine e (η + δ σ) ξ)) =
      sigmaWeight σ * cubicPartialSum c (2 ^ k + m) (combine e (η + δ σ) ξ) -
        sigmaWeight σ * cubicPartialSum c (2 ^ k) (combine e (η + δ σ) ξ) := fun σ ↦ by
    rw [← sigmaWeight_def]; ring
  rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, Finset.sum_sub_distrib]
  have hhi_lt : ∀ n₁ ∈ Finset.range (2 ^ k + m), n₁ < 2 ^ (k + 1) := fun n₁ hn₁ ↦ by
    rw [Finset.mem_range] at hn₁; rw [pow_succ']; omega
  have hlo_lt : ∀ n₁ ∈ Finset.range (2 ^ k), n₁ < 2 ^ (k + 1) := fun n₁ hn₁ ↦ by
    rw [Finset.mem_range] at hn₁; rw [pow_succ']; omega
  rw [hsub_sum (2 ^ k + m) hhi_lt, hsub_sum (2 ^ k) hlo_lt]
  have hzero :
      (∑ n₁ ∈ Fintype.piFinset (fun _ : ι₁ ↦ Finset.range (2 ^ k)),
        if ∀ a : ι₁, 2 ^ k ≤ n₁ a then
          (2 : ℂ) ^ (Fintype.card ι₁) *
            (∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range (2 ^ k)),
              c (combine e n₁ n₂) *
                (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (ξ b) : ℂ))) *
            (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun n₁ hn₁ ↦ ?_
    obtain ⟨a₀⟩ := ‹Nonempty ι₁›
    have ha₀ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hn₁ a₀)
    have hnot : ¬ (∀ a : ι₁, 2 ^ k ≤ n₁ a) := fun h ↦ by have := h a₀; omega
    rw [ite_eq_right hnot]
  rw [hzero, sub_zero]
  let V := Fintype.piFinset (fun _ : ι₁ ↦ Finset.Ico (2 ^ k) (2 ^ k + m))
  let U := Fintype.piFinset (fun _ : ι₁ ↦ Finset.range (2 ^ k + m))
  have hVU : V ⊆ U := by
    intro n₁ hn₁
    rw [Fintype.mem_piFinset] at hn₁ ⊢
    exact fun a ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp (hn₁ a)).2
  rw [← Finset.sum_sdiff hVU]
  have hsdiff0 :
      (∑ n₁ ∈ U \ V,
        if ∀ a : ι₁, 2 ^ k ≤ n₁ a then
          (2 : ℂ) ^ (Fintype.card ι₁) *
            (∑ n₂ ∈ Fintype.piFinset (fun _ : ι₂ ↦ Finset.range (2 ^ k + m)),
              c (combine e n₁ n₂) * (∏ b : ι₂, (CantorDyadicGroup.walsh (n₂ b) (ξ b) : ℂ))) *
            (∏ a : ι₁, (CantorDyadicGroup.walsh (n₁ a) (η a) : ℂ))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun n₁ hn₁ ↦ ?_
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hn₁
    have hnot : ¬ (∀ a : ι₁, 2 ^ k ≤ n₁ a) := fun h ↦
      hn₁.2 fun a ↦ Finset.mem_Ico.mpr ⟨h a, Finset.mem_range.mp (hn₁.1 a)⟩
    rw [ite_eq_right hnot]
  rw [hsdiff0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hcond : ∀ a : ι₁, 2 ^ k ≤ n₁ a := fun a ↦
    (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hn₁ a)).1
  rw [ite_eq_left hcond]
  ring

/-- Translation invariance of the product Haar measure `dyadicVecHaar d` on `DyadicVec d`. -/
theorem dyadicVecHaar_add_left_invariant {d : ℕ} (v : DyadicVec d) :
    MeasurePreserving (fun g ↦ g + v) (dyadicVecHaar d) (dyadicVecHaar d) := by
  rw [dyadicVecHaar_def]
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin d ↦ CantorDyadicGroup.haar)
    (fun _ : Fin d ↦ CantorDyadicGroup.haar)
    (fun l ↦ MeasureTheory.measurePreserving_add_right CantorDyadicGroup.haar (v l))

private theorem dyadicCubeAround_eq_dyadicCube_of_mem {d : ℕ} (k : ℕ) (x : DyadicVec d) :
    ∃ m' : Fin d → Fin (2 ^ k), x ∈ dyadicCube k m' ∧ dyadicCube k m' = dyadicCubeAround k x := by
  have hx : ∀ l : Fin d, ∃ j : Fin (2 ^ k), x l ∈ CantorDyadicGroup.dyadicEnumCoset k j :=
    fun l ↦ Set.mem_iUnion.mp (by
      rw [CantorDyadicGroup.iUnion_dyadicEnumCoset k]; exact Set.mem_univ (x l))
  choose m' hm' using hx
  refine ⟨m', mem_dyadicCube.mpr hm', ?_⟩
  ext y
  simp only [mem_dyadicCube, mem_dyadicCubeAround]
  refine forall_congr' fun l ↦ ?_
  have heq : CantorDyadicGroup.dyadicEnumCoset k (m' l) =
      CantorDyadicGroup.dyadicCoset k (x l) := by
    rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
    refine (CantorDyadicGroup.dyadicCoset_eq_iff).mpr ?_
    rw [← CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
    exact hm' l
  rw [heq]

private theorem exists_dyadicCube_subset_of_isOpen {d : ℕ} (s : ℕ) {U : Set (DyadicVec d)}
    (hU : IsOpen U) {x : DyadicVec d} (hx : x ∈ U) :
    ∃ k ≥ s, ∃ m' : Fin d → Fin (2 ^ k), x ∈ dyadicCube k m' ∧ dyadicCube k m' ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨k', hk'⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  let k := max s k'
  have hk_le : k' ≤ k := le_max_right s k'
  have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ k' :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
  have hpow_lt : (2 : ℝ)⁻¹ ^ k < ε := lt_of_le_of_lt hpow_le hk'
  obtain ⟨m', hxm', hcube_eq⟩ := dyadicCubeAround_eq_dyadicCube_of_mem k x
  refine ⟨k, le_max_left s k', m', hxm', ?_⟩
  intro y hy
  rw [hcube_eq, mem_dyadicCubeAround] at hy
  refine hball ?_
  rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hε]
  intro l
  exact lt_of_le_of_lt (CantorDyadicGroup.dist_le_of_mem_dyadicCoset (hy l)) hpow_lt

private theorem disjoint_dyadicCube_of_ne {d : ℕ} (K : ℕ) {m₁ m₂ : Fin d → Fin (2 ^ K)}
    (hne : m₁ ≠ m₂) : Disjoint (dyadicCube K m₁) (dyadicCube K m₂) := by
  have hl : ∃ l : Fin d, m₁ l ≠ m₂ l := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨l, hl⟩ := hl
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hdisj := CantorDyadicGroup.pairwise_disjoint_dyadicEnumCoset K hl
  exact Set.disjoint_left.mp hdisj (mem_dyadicCube.mp hx₁ l) (mem_dyadicCube.mp hx₂ l)

/-- Density-cube approximation lemma: any positive-measure measurable subset `E` of a rank-`s`
dyadic cube `dyadicCube s m` contains a subcube `dyadicCube k₀ m₀` (`k₀ ≥ s`) whose relative
missing measure `(k₀, m₀) \ E` is smaller than any prescribed fraction `r > 0`. -/
theorem exists_dyadicCube_mem_measure_gt {d : ℕ} (s : ℕ) (m : Fin d → Fin (2 ^ s))
    {E : Set (DyadicVec d)} (hE_sub : E ⊆ dyadicCube s m) (hE_meas : MeasurableSet E)
    (hE_pos : 0 < dyadicVecHaar d E) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ k₀ : ℕ, s ≤ k₀ ∧ ∃ m₀ : Fin d → Fin (2 ^ k₀),
      dyadicCube k₀ m₀ ⊆ dyadicCube s m ∧
        dyadicVecHaar d (dyadicCube k₀ m₀ \ E) < r * dyadicVecHaar d (dyadicCube k₀ m₀) := by
  classical
  let μ := dyadicVecHaar d
  have hδ_pos : 0 < min 1 r * μ E := ENNReal.mul_pos (lt_min one_pos hr).ne' hE_pos.ne'
  obtain ⟨U₀, hEU₀, hU₀_open, _, hU₀_lt⟩ :=
    hE_meas.exists_isOpen_sdiff_lt (measure_ne_top μ E) (ε := min 1 r * μ E) hδ_pos.ne'
  let U := U₀ ∩ dyadicCube s m
  have hU_open : IsOpen U := hU₀_open.inter (dyadicCube_isOpen s m)
  have hEU : E ⊆ U := Set.subset_inter hEU₀ hE_sub
  have hU_sub : U ⊆ dyadicCube s m := Set.inter_subset_right
  have hU_diff_lt : μ (U \ E) < min 1 r * μ U := by
    have hs1 : U \ E ⊆ U₀ \ E := fun x hx ↦ ⟨hx.1.1, hx.2⟩
    have hlt1 : μ (U \ E) < min 1 r * μ E := (measure_mono hs1).trans_lt hU₀_lt
    exact hlt1.trans_le (mul_le_mul_right (measure_mono hEU) _)
  let S : ∀ K : ℕ, Finset (Fin d → Fin (2 ^ K)) := fun K ↦
    Finset.univ.filter fun m' : Fin d → Fin (2 ^ K) ↦ dyadicCube K m' ⊆ U
  let Uk : ℕ → Set (DyadicVec d) := fun K ↦ ⋃ m' ∈ S K, dyadicCube K m'
  have hUk_mono : Monotone Uk := by
    intro K₁ K₂ hK x hx
    simp only [Uk, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨m₁, hm₁, hxm₁⟩ := hx
    have hm₁_sub : dyadicCube K₁ m₁ ⊆ U := (Finset.mem_filter.mp hm₁).2
    obtain ⟨m₂, hxm₂, hcube₂⟩ := dyadicCubeAround_eq_dyadicCube_of_mem K₂ x
    have hcube₁ : dyadicCube K₁ m₁ = dyadicCubeAround K₁ x := by
      ext y
      simp only [mem_dyadicCube, mem_dyadicCubeAround]
      refine forall_congr' fun l ↦ ?_
      have heq : CantorDyadicGroup.dyadicEnumCoset K₁ (m₁ l) =
          CantorDyadicGroup.dyadicCoset K₁ (x l) := by
        rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
        refine CantorDyadicGroup.dyadicCoset_eq_iff.mpr ?_
        rw [← CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
        exact mem_dyadicCube.mp hxm₁ l
      rw [heq]
    have hsub : dyadicCube K₂ m₂ ⊆ dyadicCube K₁ m₁ := by
      intro y hy
      rw [hcube₂, mem_dyadicCubeAround] at hy
      rw [hcube₁, mem_dyadicCubeAround]
      exact fun l ↦ CantorDyadicGroup.dyadicCoset_antitone (x l) hK (hy l)
    exact ⟨m₂, Finset.mem_filter.mpr ⟨Finset.mem_univ m₂, hsub.trans hm₁_sub⟩, hxm₂⟩
  have hU_eq : U = ⋃ n : ℕ, Uk (s + n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, m', hxm', hsub⟩ := exists_dyadicCube_subset_of_isOpen s hU_open hx
      refine Set.mem_iUnion.mpr ⟨k - s, ?_⟩
      simp only [Uk, Set.mem_iUnion, exists_prop]
      rw [Nat.add_sub_of_le hk]
      exact ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_univ m', hsub⟩, hxm'⟩
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      simp only [Uk, Set.mem_iUnion, exists_prop] at hn
      obtain ⟨m', hm', hxm'⟩ := hn
      exact (Finset.mem_filter.mp hm').2 hxm'
  have htend : Tendsto (fun n : ℕ ↦ μ (Uk (s + n))) atTop (𝓝 (μ U)) := by
    rw [hU_eq]
    exact MeasureTheory.tendsto_measure_iUnion_atTop (fun a b hab ↦ hUk_mono (by omega))
  have hU_pos : 0 < μ U := lt_of_lt_of_le hE_pos (measure_mono hEU)
  have hU_ne_top : μ U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ U)).trans (by rw [measure_univ]))
  have htend_mul : Tendsto (fun n : ℕ ↦ min 1 r * μ (Uk (s + n))) atTop (𝓝 (min 1 r * μ U)) :=
    ENNReal.Tendsto.const_mul htend (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top
      (min_le_left 1 r)))
  obtain ⟨n, hn⟩ := (htend_mul.eventually (eventually_gt_nhds hU_diff_lt)).exists
  let K := s + n
  have hUk_sub : Uk K ⊆ U := by
    intro x hx
    simp only [Uk, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨m', hm', hxm'⟩ := hx
    exact (Finset.mem_filter.mp hm').2 hxm'
  have hμ_Uk : μ (Uk K) = ∑ m' ∈ S K, μ (dyadicCube K m') := by
    refine MeasureTheory.measure_biUnion_finset ?_ (fun m' _ ↦ dyadicCube_measurableSet K m')
    intro m₁ _ m₂ _ hne
    exact disjoint_dyadicCube_of_ne K hne
  have hμ_Uk_diff : μ (Uk K \ E) = ∑ m' ∈ S K, μ (dyadicCube K m' \ E) := by
    have heq : Uk K \ E = ⋃ m' ∈ S K, (dyadicCube K m' \ E) := by
      ext x
      simp only [Uk, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨m', hm', hxm'⟩, hxE⟩
        exact ⟨m', hm', hxm', hxE⟩
      · rintro ⟨m', hm', hxm', hxE⟩
        exact ⟨⟨m', hm', hxm'⟩, hxE⟩
    rw [heq]
    refine MeasureTheory.measure_biUnion_finset ?_
      (fun m' _ ↦ (dyadicCube_measurableSet K m').diff hE_meas)
    intro m₁ _ m₂ _ hne
    exact (disjoint_dyadicCube_of_ne K hne).mono Set.sdiff_subset Set.sdiff_subset
  by_contra hcon
  push Not at hcon
  have hge : min 1 r * μ (Uk K) ≤ μ (Uk K \ E) := by
    rw [hμ_Uk, hμ_Uk_diff, Finset.mul_sum]
    refine Finset.sum_le_sum fun m' hm' ↦ ?_
    have hsub_s : dyadicCube K m' ⊆ dyadicCube s m :=
      (Finset.mem_filter.mp hm').2.trans hU_sub
    have hle := hcon K (Nat.le_add_right s n) m' hsub_s
    exact (mul_le_mul_left (min_le_right 1 r) _).trans hle
  have hle2 : μ (Uk K \ E) ≤ μ (U \ E) := measure_mono (Set.sdiff_subset_sdiff_left hUk_sub)
  exact absurd (hge.trans hle2) (not_le_of_gt hn)

/-- Lemma 2 (`lem-2`, eq. `(2.14)`): for any `l : ℕ` and positive-measure Borel subset `E`
of a rank-`s` cube `dyadicCube s m`, there exists `k₀ ≥ s` such that for any `k : Fin l → ℕ`
with `k i ≥ k₀`, some point `g ∈ dyadicCube s m` has all shifted grid points
`g + ∑ i, dyadicGenVec (k i) (σ i)` inside `E`. -/
theorem lem_2 {d : ℕ} (s : ℕ) (m : Fin d → Fin (2 ^ s))
    {E : Set (DyadicVec d)} (hE_sub : E ⊆ dyadicCube s m) (hE_meas : MeasurableSet E)
    (hE_pos : 0 < dyadicVecHaar d E) (l : ℕ) :
    ∃ k₀ : ℕ, s ≤ k₀ ∧
      ∀ (k : Fin l → ℕ), (∀ i, k₀ ≤ k i) →
        ∃ g ∈ dyadicCube s m,
          ∀ (σ : Fin l → Fin d → ZMod 2),
            g + ∑ i : Fin l, dyadicGenVec (k i) (σ i) ∈ E := by
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (l * d)
  have hr : 0 < r := ENNReal.pow_pos (by simp) _
  obtain ⟨k₀, hk₀_ge, m₀, hm₀_sub, hlt⟩ :=
    exists_dyadicCube_mem_measure_gt s m hE_sub hE_meas hE_pos hr
  refine ⟨k₀, hk₀_ge, fun k hk ↦ ?_⟩
  let Δ₀ := dyadicCube k₀ m₀
  let v : (Fin l → Fin d → ZMod 2) → DyadicVec d := fun σ ↦
    ∑ i : Fin l, dyadicGenVec (k i) (σ i)
  have hv_mem : ∀ σ, ∀ g ∈ Δ₀, g + v σ ∈ Δ₀ := fun σ g hg ↦ by
    rw [mem_dyadicCube] at hg ⊢
    intro q
    have hgq := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp (hg q)
    rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff]
    intro j hj
    have hkj : ∀ i : Fin l, dyadicGenVec (k i) (σ i) q j = 0 := fun i ↦ by
      rw [dyadicGenVec_apply]
      split_ifs
      · rfl
      · have hne : j ≠ k i := by have := hk i; omega
        simp [dyadicGen_apply, hne]
    have hvq : v σ q j = 0 := by
      have hsum : (∑ i : Fin l, dyadicGenVec (k i) (σ i)) q j =
          ∑ i : Fin l, dyadicGenVec (k i) (σ i) q j := by
        induction (Finset.univ : Finset (Fin l)) using Finset.induction with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat, Pi.add_apply,
            CantorDyadicGroup.add_apply, ih]
      dsimp only [v]
      rw [hsum]
      exact Finset.sum_eq_zero fun i _ ↦ hkj i
    rw [Pi.add_apply, CantorDyadicGroup.add_apply, hvq, add_zero]
    exact hgq j hj
  let E_σ : (Fin l → Fin d → ZMod 2) → Set (DyadicVec d) := fun σ ↦
    (fun g ↦ g + v σ) '' (Δ₀ ∩ E)
  have hEσ_sub : ∀ σ, E_σ σ ⊆ Δ₀ := fun σ ↦ by
    rintro _ ⟨g, hg, rfl⟩
    exact hv_mem σ g hg.1
  have hEσ_diff : ∀ σ, Δ₀ \ E_σ σ = (fun g ↦ g + v σ) ⁻¹' (Δ₀ \ E) := fun σ ↦ by
    ext g
    simp only [Set.mem_sdiff, Set.mem_preimage, E_σ, Set.mem_image]
    constructor
    · rintro ⟨hgΔ, hnot⟩
      refine ⟨hv_mem σ g hgΔ, fun hgE ↦ hnot ⟨g + v σ, ⟨hv_mem σ g hgΔ, hgE⟩, ?_⟩⟩
      simp [add_assoc]
    · rintro ⟨hgvΔ, hnotE⟩
      have hgΔ : g ∈ Δ₀ := by
        have := hv_mem σ (g + v σ) hgvΔ
        simpa [add_assoc] using this
      refine ⟨hgΔ, ?_⟩
      rintro ⟨x, hx, hxg⟩
      have hxg' : g + v σ = x := by rw [← hxg, add_assoc, dyadicVec_add_self, add_zero]
      exact hnotE (hxg' ▸ hx.2)
  have hΔ₀_meas : MeasurableSet Δ₀ := dyadicCube_measurableSet k₀ m₀
  have hEσ_diff_meas : ∀ σ, MeasurableSet (Δ₀ \ E_σ σ) := fun σ ↦ by
    rw [hEσ_diff σ]
    exact (hΔ₀_meas.diff hE_meas).preimage (dyadicVecHaar_add_left_invariant (v σ)).measurable
  have hμ_diff : ∀ σ, dyadicVecHaar d (Δ₀ \ E_σ σ) < r * dyadicVecHaar d Δ₀ := fun σ ↦ by
    rw [hEσ_diff σ, (dyadicVecHaar_add_left_invariant (v σ)).measure_preimage
      (hΔ₀_meas.diff hE_meas).nullMeasurableSet]
    exact hlt
  let L : Set (DyadicVec d) := Δ₀ ∩ ⋂ σ : Fin l → Fin d → ZMod 2, E_σ σ
  have hL_meas : MeasurableSet L :=
    hΔ₀_meas.inter (MeasurableSet.iInter fun σ ↦ by
      have : E_σ σ = Δ₀ \ (Δ₀ \ E_σ σ) := by
        ext x; constructor
        · intro hx; exact ⟨hEσ_sub σ hx, fun h ↦ h.2 hx⟩
        · intro hx; by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩
      rw [this]
      exact hΔ₀_meas.diff (hEσ_diff_meas σ))
  have hΔ₀_split : Δ₀ \ L = ⋃ σ : Fin l → Fin d → ZMod 2, (Δ₀ \ E_σ σ) := by
    ext x
    simp [L]
  have hμ_real_lt : ∀ σ,
      (dyadicVecHaar d).real (Δ₀ \ E_σ σ) < (2 : ℝ)⁻¹ ^ (l * d) * (dyadicVecHaar d).real Δ₀ :=
    fun σ ↦ by
      have hne : r * dyadicVecHaar d Δ₀ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (measure_ne_top _ _)
      have hreal := ENNReal.toReal_strict_mono hne (hμ_diff σ)
      simpa [Measure.real, r, ENNReal.toReal_mul, ENNReal.toReal_pow] using hreal
  have hreal_diff_lt : (dyadicVecHaar d).real (Δ₀ \ L) < (dyadicVecHaar d).real Δ₀ := by
    have hle1 : (dyadicVecHaar d).real (Δ₀ \ L) ≤
        ∑ σ : Fin l → Fin d → ZMod 2, (dyadicVecHaar d).real (Δ₀ \ E_σ σ) := by
      rw [hΔ₀_split]
      exact measureReal_iUnion_fintype_le _
    have hlt2 : (∑ σ : Fin l → Fin d → ZMod 2, (dyadicVecHaar d).real (Δ₀ \ E_σ σ)) <
        ∑ _σ : Fin l → Fin d → ZMod 2, (2 : ℝ)⁻¹ ^ (l * d) * (dyadicVecHaar d).real Δ₀ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hμ_real_lt σ
    have hsum_eq :
        (∑ _σ : Fin l → Fin d → ZMod 2, (2 : ℝ)⁻¹ ^ (l * d) * (dyadicVecHaar d).real Δ₀) =
        (dyadicVecHaar d).real Δ₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul, mul_comm d l,
        Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity),
        one_mul]
    exact (hle1.trans_lt hlt2).trans_eq hsum_eq
  have hL_nonempty : L.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Set.sdiff_empty] at hreal_diff_lt
    exact (lt_irrefl _) hreal_diff_lt
  obtain ⟨g, hg⟩ := hL_nonempty
  refine ⟨g, hm₀_sub hg.1, fun σ ↦ ?_⟩
  have hgE := Set.mem_iInter.mp hg.2 σ
  obtain ⟨x, hx, hxg⟩ := hgE
  have hxg' : g + v σ = x := by rw [← hxg, add_assoc, dyadicVec_add_self, add_zero]
  rw [hxg']
  exact hx.2

/-- Arbitrary `Fintype`-indexed version of Lemma 2 (`lem_2`) on `ι → CantorDyadicGroup`. -/
theorem lem_2_fintype {ι : Type*} [Fintype ι] (s : ℕ) (m : ι → Fin (2 ^ s))
    {E : Set (ι → CantorDyadicGroup)}
    (hE_sub : E ⊆ Set.univ.pi fun a ↦ CantorDyadicGroup.dyadicEnumCoset s (m a))
    (hE_meas : MeasurableSet E)
    (hE_pos : 0 < Measure.pi (fun _ : ι ↦ CantorDyadicGroup.haar) E) (l : ℕ) :
    ∃ k₀ : ℕ, s ≤ k₀ ∧
      ∀ (k : Fin l → ℕ), (∀ i, k₀ ≤ k i) →
        ∃ g ∈ Set.univ.pi (fun a ↦ CantorDyadicGroup.dyadicEnumCoset s (m a)),
          ∀ (σ : Fin l → ι → ZMod 2),
            g + ∑ i : Fin l, (fun a ↦ if σ i a = 0 then 0 else dyadicGen (k i)) ∈ E := by
  let d := Fintype.card ι
  let e : Fin d ≃ ι := (Fintype.equivFin ι).symm
  let Φ : DyadicVec d ≃ᵐ (ι → CantorDyadicGroup) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ CantorDyadicGroup) e
  have hmp : MeasurePreserving Φ (dyadicVecHaar d)
      (Measure.pi (fun _ : ι ↦ CantorDyadicGroup.haar)) := by
    rw [dyadicVecHaar_def]
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ ↦ CantorDyadicGroup.haar) e
  have hΦ_apply : ∀ (g : DyadicVec d) (q : Fin d), Φ g (e q) = g q := fun g q ↦ by
    simp [Φ, MeasurableEquiv.piCongrLeft_apply_apply]
  have hΦ_apply' : ∀ (g : DyadicVec d) (a : ι), Φ g a = g (e.symm a) := fun g a ↦ by
    have := hΦ_apply g (e.symm a)
    simpa using this
  have hΦ_add : ∀ g₁ g₂ : DyadicVec d, Φ (g₁ + g₂) = Φ g₁ + Φ g₂ := fun g₁ g₂ ↦ by
    ext a; simp [hΦ_apply']
  let E' : Set (DyadicVec d) := Φ ⁻¹' E
  have hE'_sub : E' ⊆ dyadicCube s (m ∘ e) := fun g hg ↦ by
    rw [mem_dyadicCube]
    intro q
    have hmem := hE_sub hg (e q) (Set.mem_univ _)
    rwa [hΦ_apply] at hmem
  have hE'_meas : MeasurableSet E' := hE_meas.preimage Φ.measurable
  have hE'_pos : 0 < dyadicVecHaar d E' := by
    rwa [hmp.measure_preimage hE_meas.nullMeasurableSet]
  obtain ⟨k₀, hk₀, hlem⟩ := lem_2 s (m ∘ e) hE'_sub hE'_meas hE'_pos l
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨g', hg'cube, hg'E⟩ := hlem k hk
  refine ⟨Φ g', ?_, fun σ ↦ ?_⟩
  · intro a _
    have hmem := mem_dyadicCube.mp hg'cube (e.symm a)
    simpa [hΦ_apply'] using hmem
  · let σ' : Fin l → Fin d → ZMod 2 := fun i q ↦ σ i (e q)
    have hv_eq :
        Φ (∑ i : Fin l, dyadicGenVec (k i) (σ' i)) =
        ∑ i : Fin l, (fun a ↦ if σ i a = 0 then 0 else dyadicGen (k i)) := by
      funext a
      have hsum_Φ :
          Φ (∑ i : Fin l, dyadicGenVec (k i) (σ' i)) a =
          ∑ i : Fin l, dyadicGenVec (k i) (σ' i) (e.symm a) := by
        rw [hΦ_apply']
        induction (Finset.univ : Finset (Fin l)) using Finset.induction with
        | empty => simp
        | @insert j t hjt ih =>
          rw [Finset.sum_insert hjt, Finset.sum_insert hjt, Pi.add_apply, ih]
      have hsum_rhs :
          (∑ i : Fin l, (fun a ↦ if σ i a = 0 then 0 else dyadicGen (k i))) a =
          ∑ i : Fin l, (if σ i a = 0 then 0 else dyadicGen (k i)) := by
        induction (Finset.univ : Finset (Fin l)) using Finset.induction with
        | empty => simp
        | @insert j t hjt ih =>
          rw [Finset.sum_insert hjt, Finset.sum_insert hjt, Pi.add_apply, ih]
      rw [hsum_Φ, hsum_rhs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [dyadicGenVec_apply, σ']
    rw [← hv_eq, ← hΦ_add]
    exact hg'E σ'

/-- Erratum counterexample for Lemma 1 (`lem-1`): with the paper's shifted generator index
`k j + 1`, for `d = 2, l = 1, k = 0, r = 0, c = 1_{![1,0]}, g = 0`, the LHS equals `2 ≠ 0`
while the RHS equals `0`. -/
theorem lem_1_shifted_index_counterexample :
    let d := 2
    let l := 1
    let k : Fin l → ℕ := fun _ ↦ 0
    let r := 0
    let M1 := ∑ j : Fin l, 2 ^ k j
    let M2 := M1 + r
    let c : WalshSeries d := fun n ↦ if n = ![1, 0] then 1 else 0
    let g : DyadicVec d := 0
    (∑ σ ∈ Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d),
      (cubicPartialSum c (M2 + 1) (g + ∑ j : Fin l, dyadicGenVec (k j + 1) (σ j)) -
       cubicPartialSum c M1 (g + ∑ j : Fin l, dyadicGenVec (k j + 1) (σ j)))) ≠
    (2 : ℂ) ^ (l * (d - 1)) *
      ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc M1 M2),
        c n * walshVec n g := by
  intro d l k r M1 M2 c g
  have hM1 : M1 = 1 := by simp [M1, k]
  have hM2 : M2 = 1 := by simp [M2, hM1, r]
  have hrhs :
      (2 : ℂ) ^ (l * (d - 1)) *
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc M1 M2),
          c n * walshVec n g = 0 := by
    have hc0 : ∀ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc M1 M2), c n = 0 := by
      intro n hn
      rw [Fintype.mem_piFinset] at hn
      have h0 : n 0 = 1 := by have := Finset.mem_Icc.mp (hn 0); omega
      have h1 : n 1 = 1 := by have := Finset.mem_Icc.mp (hn 1); omega
      have hne : n ≠ ![1, 0] := fun heq ↦ by have := congrFun heq 1; simp [h1] at this
      simp [c, hne]
    have hsum0 :
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc M1 M2), c n * walshVec n g = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by rw [hc0 n hn, zero_mul]
    rw [hsum0, mul_zero]
  have hlhs_term : ∀ σ : Fin 1 → Fin 2 → ZMod 2,
      cubicPartialSum c (M2 + 1) (g + ∑ j : Fin 1, dyadicGenVec (k j + 1) (σ j)) -
        cubicPartialSum c M1 (g + ∑ j : Fin 1, dyadicGenVec (k j + 1) (σ j)) = 1 := fun σ ↦ by
    let h := g + ∑ j : Fin 1, dyadicGenVec (k j + 1) (σ j)
    have hhi : cubicPartialSum c (M2 + 1) h = walshVec ![1, 0] h := by
      simp only [cubicPartialSum_def, partialSum_def, hM2]
      rw [Finset.sum_eq_single ![1, 0]]
      · simp [c]
      · intro n _ hne; simp [c, hne]
      · intro hnot
        exfalso
        apply hnot
        rw [Fintype.mem_piFinset]
        intro q; fin_cases q <;> simp
    have hlo : cubicPartialSum c M1 h = 0 := by
      simp only [cubicPartialSum_def, partialSum_def, hM1]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Fintype.mem_piFinset] at hn
      have h0 : n 0 = 0 := by have := Finset.mem_range.mp (hn 0); omega
      have hne : n ≠ ![1, 0] := fun heq ↦ by have := congrFun heq 0; simp [h0] at this
      simp [c, hne]
    have hw : walshVec ![1, 0] h = 1 := by
      have hh : h = dyadicGenVec 1 (σ 0) := by
        simp [h, g, k]
      rw [hh, walshVec_dyadicGenVec, Fin.prod_univ_two]
      simp
    rw [hhi, hlo, hw, sub_zero]
  have hcard : (Fintype.piFinset (fun _ : Fin l ↦ parityZeroVecs d)).card = 2 := by
    rw [Fintype.card_piFinset]
    have hp : (parityZeroVecs 2).card = 2 := by rw [parityZeroVecs_def]; decide
    simp [l, d, hp]
  rw [Finset.sum_congr rfl fun σ _ ↦ hlhs_term σ, Finset.sum_const, hcard, hrhs]
  norm_num

/-- Erratum counterexample for the proof sum `T_k` in Theorem 1 (`th-2-1`, eq. `(3.8)`):
summing `S_{2^1 + 2^0} - S_{2^1}` over `parityZeroVecs 1` with `c = 1_{![0, 2]}` gives `1 ≠ 0`
even though no index has `2^1 ≤ n^*`. -/
theorem th_2_1_proof_sum_counterexample :
    let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
    let c : WalshSeries 2 := fun n ↦ if n = ![0, 2] then 1 else 0
    let η : Fin 1 → CantorDyadicGroup := 0
    let ξ : Fin 1 → CantorDyadicGroup := 0
    let k : ℕ := 1
    let s : ℕ := 0
    (∑ σ ∈ parityZeroVecs 1,
      (cubicPartialSum c (2 ^ k + 2 ^ s) (combine e (η + dyadicGenVec (k + 1) σ) ξ) -
       cubicPartialSum c (2 ^ k) (combine e (η + dyadicGenVec (k + 1) σ) ξ))) ≠ 0 := by
  intro e c η ξ k s
  have hp : parityZeroVecs 1 = {0} := by rw [parityZeroVecs_def]; decide
  rw [hp, Finset.sum_singleton]
  have hzero : combine e (η + dyadicGenVec (k + 1) 0) ξ = 0 := by
    ext i
    have h0 : dyadicGenVec (k + 1) (0 : Fin 1 → ZMod 2) = 0 := by
      ext q; simp [dyadicGenVec_apply]
    rcases hi : e i with a | b <;> simp [combine_apply, hi, η, ξ, h0]
  rw [hzero]
  have hhi : cubicPartialSum c (2 ^ k + 2 ^ s) 0 = 1 := by
    simp only [cubicPartialSum_def, partialSum_def, k, s]
    rw [Finset.sum_eq_single ![0, 2]]
    · simp [c]
    · intro n _ hne; simp [c, hne]
    · intro hnot
      exfalso
      apply hnot
      rw [Fintype.mem_piFinset]
      intro q; fin_cases q <;> simp
  have hlo : cubicPartialSum c (2 ^ k) 0 = 0 := by
    simp only [cubicPartialSum_def, partialSum_def, k]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Fintype.mem_piFinset] at hn
    have h1 : n 1 < 2 := Finset.mem_range.mp (hn 1)
    have hne : n ≠ ![0, 2] := fun heq ↦ by
      have := congrFun heq 1; simp at this; omega
    simp [c, hne]
  rw [hhi, hlo, sub_zero]
  norm_num

/-- Erratum counterexample for `(2.13)` (`r_2`): `C_0(0) = {0}` is strictly contained in
`C_1(0) = {0, e_0}`, so literal set equality `C_q(g) = C_p(x)` fails even when
`g ∈ C_{p-q}(x)`. -/
theorem contraction_literal_eq_counterexample :
    contraction 0 (0 : CantorDyadicGroup) ≠ contraction 1 (0 : CantorDyadicGroup) := by
  intro heq
  have h1 : dyadicGen 0 ∈ contraction 1 (0 : CantorDyadicGroup) := by
    rw [mem_contraction]
    intro k
    simp [dyadicGen_apply]
  have h0 : dyadicGen 0 ∈ contraction 0 (0 : CantorDyadicGroup) := heq ▸ h1
  rw [mem_contraction] at h0
  have hval := h0 0
  simp only [add_zero, dyadicGen_apply, ↓reduceIte, CantorDyadicGroup.zero_apply] at hval
  exact (by decide : (1 : ZMod 2) ≠ 0) hval

end Papers.arxiv_2603_00747
