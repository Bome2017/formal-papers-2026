module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Zejun Huang, Qifan Wang,
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   arXiv:2606.20043, https://arxiv.org/abs/2606.20043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov
public import Papers.arxiv_2606_20043.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SetFamily.Shifting
import Papers.arxiv_2606_20043.Estimates
import Papers.arxiv_2606_20043.Tools

/-!
# Diversity Upper Bound in the Logarithmic Range (Lemma 4.1)

Formalization of Lemma 4.1 (`\ref{lem3}`, `wqf1.tex:545-551, 699-800`) of L. Feng, Z. Huang,
Q. Wang, and Y. Wu, *Improved bound on symmetric differences of intersecting families*
(`arXiv:2606.20043`).

## Main declarations

- `lemma_lem3`: in the logarithmic range `100 k ln k ≤ n < 60 k^(3/2)` (`k ≥ 50`), any
  intersecting `k`-uniform family `ℱ ⊆ ([n] choose k)` with
  `|𝒮𝒟(ℱ)| ≥ ∑_{ℓ=0}^{k-1} C(n - 1, 2ℓ)` satisfies
  `γ(∇^(2k-1) ℱ) ≤ C(n - ⌊n / (30k)⌋ - 1, n - 2k)`.
-/

namespace Papers.arxiv_2606_20043

open Finset
open scoped FinsetFamily

public section

/-! ### Elementary Numerical and Combinatorial Helpers -/

/-- For `k ≥ 50`, `3 < log k`. -/
private lemma log_k_gt_three {k : ℕ} (hk : 50 ≤ k) : (3 : ℝ) < Real.log (k : ℝ) := by
  have hk50 : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog50 : (3 : ℝ) < Real.log (50 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    have hpow : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 3 < 50 by norm_num]
  exact hlog50.trans_le (Real.log_le_log (by norm_num) hk50)

/-- In the logarithmic range, `C = n / k > 300`. -/
private lemma C_gt_300 {n k : ℕ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ)) :
    (300 : ℝ) < (n : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog := log_k_gt_three hk
  rw [lt_div_iff₀ hk_pos]
  nlinarith

/-- Weierstrass product inequality: `1 - ∑ f_i ≤ ∏ (1 - f_i)` for `f_i ∈ [0, 1]`. -/
private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hih := ih hfs
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ (hfs i hi).1
    have h1 : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

/-- Lower bound `C(m - r, ℓ) / C(m, ℓ) ≥ 1 - r ℓ / (m - ℓ + 1)` when `r + ℓ ≤ m`. -/
private lemma choose_sub_div_choose_ge {m r ℓ : ℕ} (hrm : r + ℓ ≤ m) :
    1 - (r : ℝ) * (ℓ : ℝ) / ((m - ℓ + 1 : ℕ) : ℝ) ≤
      ((m - r).choose ℓ : ℝ) / (m.choose ℓ : ℝ) := by
  have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hprod_eq : ((m - r).choose ℓ : ℝ) / (m.choose ℓ : ℝ) =
      ∏ i ∈ range ℓ, (1 - (r : ℝ) / ((m - i : ℕ) : ℝ)) := by
    have h1 : ((m - r).choose ℓ : ℝ) * (ℓ.factorial : ℝ) =
        ∏ i ∈ range ℓ, ((m - r - i : ℕ) : ℝ) := by
      have hNat : (m - r).choose ℓ * ℓ.factorial = (m - r).descFactorial ℓ := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      rw [← Nat.cast_mul, hNat, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have h2 : (m.choose ℓ : ℝ) * (ℓ.factorial : ℝ) =
        ∏ i ∈ range ℓ, ((m - i : ℕ) : ℝ) := by
      have hNat : m.choose ℓ * ℓ.factorial = m.descFactorial ℓ := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      rw [← Nat.cast_mul, hNat, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hratio : ((m - r).choose ℓ : ℝ) / (m.choose ℓ : ℝ) =
        (∏ i ∈ range ℓ, ((m - r - i : ℕ) : ℝ)) / (∏ i ∈ range ℓ, ((m - i : ℕ) : ℝ)) := by
      rw [← h1, ← h2, mul_div_mul_right _ _ hfac_pos.ne']
    rw [hratio, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < ℓ := mem_range.mp hi
    have hmi_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - i by omega)
    have hsub : ((m - r - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) - (r : ℝ) := by
      have hNat : m - r - i + r = m - i := by omega
      have hR : ((m - r - i : ℕ) : ℝ) + (r : ℝ) = ((m - i : ℕ) : ℝ) := by exact_mod_cast hNat
      linarith
    rw [hsub, sub_div, div_self hmi_pos.ne']
  rw [hprod_eq]
  have hW : 1 - ∑ i ∈ range ℓ, (r : ℝ) / ((m - i : ℕ) : ℝ) ≤
      ∏ i ∈ range ℓ, (1 - (r : ℝ) / ((m - i : ℕ) : ℝ)) := by
    refine one_sub_sum_le_prod_one_sub (range ℓ) _ fun i hi ↦ ?_
    have hi_lt : i < ℓ := mem_range.mp hi
    have hmi_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - i by omega)
    refine ⟨div_nonneg (Nat.cast_nonneg r) hmi_pos.le, ?_⟩
    rw [div_le_one hmi_pos]
    exact_mod_cast (show r ≤ m - i by omega)
  have hsum : ∑ i ∈ range ℓ, (r : ℝ) / ((m - i : ℕ) : ℝ) ≤
      (r : ℝ) * (ℓ : ℝ) / ((m - ℓ + 1 : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < ((m - ℓ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - ℓ + 1 by omega)
    have hle : ∑ i ∈ range ℓ, (r : ℝ) / ((m - i : ℕ) : ℝ) ≤
        ∑ _i ∈ range ℓ, (r : ℝ) / ((m - ℓ + 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : i < ℓ := mem_range.mp hi
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) hden_pos
        (by exact_mod_cast (show m - ℓ + 1 ≤ m - i by omega))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    linarith [show (ℓ : ℝ) * ((r : ℝ) / ((m - ℓ + 1 : ℕ) : ℝ)) =
      (r : ℝ) * (ℓ : ℝ) / ((m - ℓ + 1 : ℕ) : ℝ) by ring]
  linarith

/-- If every element of `U` has weight `≤ p` and total weight `> p`, there is a subset `I ⊆ U`
whose total weight lies in `(p, 2p]`. -/
private lemma exists_subset_sum_between {α : Type*} (U : Finset α)
    (w : α → ℕ) {p : ℕ} (hle : ∀ x ∈ U, w x ≤ p) (hgt : p < ∑ x ∈ U, w x) :
    ∃ I ⊆ U, p < ∑ x ∈ I, w x ∧ ∑ x ∈ I, w x ≤ 2 * p := by
  classical
  induction U using Finset.induction_on with
  | empty => simp at hgt
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hgt
    by_cases hs : p < ∑ x ∈ s, w x
    · rcases ih (fun x hx ↦ hle x (mem_insert_of_mem hx)) hs with ⟨I, hIs, hI1, hI2⟩
      exact ⟨I, hIs.trans (subset_insert a s), hI1, hI2⟩
    · refine ⟨insert a s, subset_rfl, ?_, ?_⟩
      · rw [Finset.sum_insert ha]; exact hgt
      · rw [Finset.sum_insert ha]
        have hwa := hle a (mem_insert_self a s)
        omega

/-- Shifted Chu–Vandermonde identity for binomial section summation:
`∑_{b=0}^{2k-2} C(2k - 2, b) * C(n - 2k + 1 - r, b + 1) = C(n - r - 1, n - 2k)`. -/
private lemma chu_vandermonde_shift {n k r : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n)
    (hr : r ≤ n - 2 * k + 1) :
    ∑ b ∈ range (2 * k - 1),
      (2 * k - 2).choose b * (n - 2 * k + 1 - r).choose (n - 2 * k + 1 - 2 * k + 1 + b) =
      (n - r - 1).choose (n - 2 * k) := by
  have hsum_eq : (2 * k - 2) + (n - 2 * k + 1 - r) = n - r - 1 := by omega
  rw [← hsum_eq, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (2 * k - 2).choose i * (n - 2 * k + 1 - r).choose j) (n - 2 * k)]
  have htrunc : ∑ i ∈ range (n - 2 * k + 1),
      (2 * k - 2).choose i * (n - 2 * k + 1 - r).choose (n - 2 * k - i) =
      ∑ i ∈ range (2 * k - 1),
        (2 * k - 2).choose i * (n - 2 * k + 1 - r).choose (n - 2 * k - i) := by
    symm
    refine Finset.sum_subset (range_mono (by omega)) fun i hi1 hi2 ↦ ?_
    simp only [mem_range] at hi1 hi2
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [htrunc]
  refine Finset.sum_bij (fun b _ ↦ (2 * k - 2) - b) ?_ ?_ ?_ ?_
  · intro b hb; simp only [mem_range] at hb ⊢; omega
  · intro b₁ hb₁ b₂ hb₂ heq; simp only [mem_range] at hb₁ hb₂; omega
  · intro i hi
    refine ⟨(2 * k - 2) - i, ?_, ?_⟩
    · simp only [mem_range] at hi ⊢; omega
    · simp only [mem_range] at hi; omega
  · intro b hb
    simp only [mem_range] at hb
    rw [Nat.choose_symm (by omega)]
    congr 2
    omega

/-- Restriction of a family of subsets of `Fin n` disjoint from `F'` to `{u : Fin n // u ∉ F'}`. -/
private def restrictAvoid {n : ℕ} (F' : Finset (Fin n)) (ℋ : Finset (Finset (Fin n))) :
    Finset (Finset {u : Fin n // u ∉ F'}) :=
  ℋ.image (fun A ↦ A.subtype (· ∉ F'))

/-- Lifting `A.subtype (· ∉ F')` back via `Finset.map` recovers `A` when `Disjoint A F'`. -/
private lemma map_subtype_eq_self {n : ℕ} {F' A : Finset (Fin n)} (hdisj : Disjoint A F') :
    (A.subtype (· ∉ F')).map (Function.Embedding.subtype (· ∉ F')) = A := by
  ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists, exists_and_left]
  constructor
  · rintro ⟨a, haA, _, rfl⟩; exact haA
  · intro hx; exact ⟨x, hx, Finset.disjoint_left.mp hdisj hx, rfl⟩

/-- `restrictAvoid` preserves cardinality on families whose members are disjoint from `F'`. -/
private lemma card_restrictAvoid {n : ℕ} {F' : Finset (Fin n)} {ℋ : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ ℋ, Disjoint A F') :
    #(restrictAvoid F' ℋ) = #ℋ := by
  rw [restrictAvoid, Finset.card_image_of_injOn]
  intro A hA B hB heq
  dsimp only at heq
  have hA' := map_subtype_eq_self (hdisj A hA)
  have hB' := map_subtype_eq_self (hdisj B hB)
  rw [← hA', ← hB', heq]

/-- `restrictAvoid` preserves uniformity on families whose members are disjoint from `F'`. -/
private lemma sized_restrictAvoid {n s : ℕ} {F' : Finset (Fin n)} {ℋ : Finset (Finset (Fin n))}
    (hdisj : ∀ A ∈ ℋ, Disjoint A F') (hsz : (ℋ : Set (Finset (Fin n))).Sized s) :
    (restrictAvoid F' ℋ : Set (Finset {u : Fin n // u ∉ F'})).Sized s := by
  intro T hT
  rcases mem_image.mp hT with ⟨A, hA, rfl⟩
  have hmap := map_subtype_eq_self (hdisj A hA)
  have hcard : #(A.subtype (· ∉ F')) = #A := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∉ F')), hmap]
  rw [hcard]
  exact hsz hA

/-- `restrictAvoid` preserves cross-intersection on families disjoint from `F'`. -/
private lemma crossIntersecting_restrictAvoid {n : ℕ} {F' : Finset (Fin n)}
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (hA : ∀ A ∈ 𝒜, Disjoint A F')
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    Set.CrossIntersecting (restrictAvoid F' 𝒜 : Set (Finset {u : Fin n // u ∉ F'}))
      (restrictAvoid F' ℬ : Set (Finset {u : Fin n // u ∉ F'})) := by
  rw [Set.crossIntersecting_iff] at hcross ⊢
  intro S hS T hT hdisj
  rcases mem_image.mp hS with ⟨A, hA_mem, rfl⟩
  rcases mem_image.mp hT with ⟨B, hB_mem, rfl⟩
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a haA haB
    have haF' : a ∉ F' := Finset.disjoint_left.mp (hA A hA_mem) haA
    exact Finset.disjoint_left.mp hdisj (mem_subtype.mpr haA)
      (show (⟨a, haF'⟩ : {u : Fin n // u ∉ F'}) ∈ B.subtype (· ∉ F') from mem_subtype.mpr haB)
  exact hcross hA_mem hB_mem hdisjAB

/-- Cardinality of `{u : Fin n // u ∉ F'}` equals `n - #F'`. -/
private lemma card_subtype_notMem {n : ℕ} (F' : Finset (Fin n)) :
    Fintype.card {u : Fin n // u ∉ F'} = n - #F' := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Symmetric difference identity: `#(F₁ ∆ F₂) + 2 * #(F₁ ∩ F₂) = #F₁ + #F₂`. -/
private lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (F₁ F₂ : Finset α) :
    #(symmDiff F₁ F₂) + 2 * #(F₁ ∩ F₂) = #F₁ + #F₂ := by
  have h1 : #(F₁ \ F₂) + #(F₁ ∩ F₂) = #F₁ := Finset.card_sdiff_add_card_inter F₁ F₂
  have h2 : #(F₂ \ F₁) + #(F₂ ∩ F₁) = #F₂ := Finset.card_sdiff_add_card_inter F₂ F₁
  have h3 : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
    rw [symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [Finset.inter_comm] at h2
  omega

/-- If `F₁, F₂` have size `k` and `#(F₁ ∆ F₂) = 2k - 2`, there is a unique `z ∈ F₁ ∩ F₂`, and
`F₁ ⊆ insert z (F₁ ∆ F₂)` with `z ∉ F₁ ∆ F₂`. -/
private lemma exists_insert_mem_of_card_symmDiff_top {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) {F₁ F₂ : Finset α} (h1 : #F₁ = k) (h2 : #F₂ = k)
    (hD : #(symmDiff F₁ F₂) = 2 * k - 2) :
    ∃ z ∈ F₁ ∩ F₂, z ∉ symmDiff F₁ F₂ ∧ F₁ ⊆ insert z (symmDiff F₁ F₂) := by
  have hcard := card_symmDiff_add_two_mul_inter F₁ F₂
  have hinter : #(F₁ ∩ F₂) = 1 := by omega
  rcases Finset.card_eq_one.mp hinter with ⟨z, hz⟩
  refine ⟨z, by rw [hz]; exact mem_singleton_self z, ?_, ?_⟩
  · intro hmem
    have hz12 : z ∈ F₁ ∧ z ∈ F₂ := mem_inter.mp (by rw [hz]; exact mem_singleton_self z)
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by tauto)
  · intro y hy
    by_cases hy2 : y ∈ F₂
    · have hyz : y ∈ F₁ ∩ F₂ := mem_inter.mpr ⟨hy, hy2⟩
      rw [hz, mem_singleton] at hyz
      rw [hyz]
      exact mem_insert_self z _
    · exact mem_insert_of_mem (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hy2⟩))

/-- Cross-intersecting section bound outside `F'`: given a large `ℓ`-uniform family `ℰ₀`
disjoint from `F'` with `|ℰ₀| > C(m, ℓ) - C(m - r, ℓ)`, any `s`-uniform family `𝒢B` disjoint
from `F'` and cross-intersecting with `ℰ₀` satisfies `|𝒢B| ≤ C(m - r, m - s)`. -/
private lemma section_card_le_of_cross_large {n m ℓ r s : ℕ} {F' : Finset (Fin n)}
    (hcard_sub : Fintype.card {u : Fin n // u ∉ F'} = m)
    (hsℓ : s + ℓ ≤ m) (hrm : r ≤ m)
    {ℰ₀ 𝒢B : Finset (Finset (Fin n))}
    (hℰ_disj : ∀ A ∈ ℰ₀, Disjoint A F') (h𝒢_disj : ∀ T ∈ 𝒢B, Disjoint T F')
    (hℰ_sz : (ℰ₀ : Set (Finset (Fin n))).Sized ℓ)
    (h𝒢_sz : (𝒢B : Set (Finset (Fin n))).Sized s)
    (hcross : Set.CrossIntersecting (𝒢B : Set (Finset (Fin n))) (ℰ₀ : Set (Finset (Fin n))))
    (hℰ_large : (m.choose ℓ : ℝ) - ((m - r).choose ℓ : ℝ) < (#ℰ₀ : ℝ)) :
    #𝒢B ≤ (m - r).choose (m - s) := by
  by_cases hrs : r ≤ s
  · by_contra hgt
    push Not at hgt
    have hcros := theorem_cros (α := {u : Fin n // u ∉ F'}) (k := s) (ℓ := ℓ)
      (by rw [hcard_sub]; exact hsℓ)
      (x := ((m - r : ℕ) : ℝ))
      (by rw [hcard_sub]; exact_mod_cast (show m - s ≤ m - r by omega))
      (sized_restrictAvoid h𝒢_disj h𝒢_sz)
      (sized_restrictAvoid hℰ_disj hℰ_sz)
      (crossIntersecting_restrictAvoid h𝒢_disj hcross)
      (by
        rw [hcard_sub, Ring.choose_natCast, card_restrictAvoid h𝒢_disj]
        exact_mod_cast hgt.le)
    rw [hcard_sub, Ring.choose_natCast, card_restrictAvoid hℰ_disj] at hcros
    linarith
  · push Not at hrs
    have hempty : 𝒢B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      let ℰ' := restrictAvoid F' ℰ₀
      let T' := T.subtype (· ∉ F')
      have hT'card : #T' = s := by
        have := map_subtype_eq_self (h𝒢_disj T hT)
        rw [← Finset.card_map (Function.Embedding.subtype (· ∉ F')), this]
        exact h𝒢_sz hT
      have hdisj_pow : Disjoint ℰ'
          (((Finset.univ : Finset {u : Fin n // u ∉ F'}) \ T').powersetCard ℓ) := by
        rw [Finset.disjoint_left]
        intro A' hA' hApow
        rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
        have hAsub : A.subtype (· ∉ F') ⊆ Finset.univ \ T' := (mem_powersetCard.mp hApow).1
        have hdisjAT' : Disjoint (A.subtype (· ∉ F')) T' :=
          disjoint_sdiff_self_left.mono_left hAsub
        have hdisjAT : Disjoint A T := by
          rw [Finset.disjoint_left]
          intro a haA haT
          have haF' : a ∉ F' := Finset.disjoint_left.mp (hℰ_disj A hA) haA
          exact Finset.disjoint_left.mp hdisjAT' (mem_subtype.mpr haA)
            (show (⟨a, haF'⟩ : {u : Fin n // u ∉ F'}) ∈ T' from mem_subtype.mpr haT)
        exact (Set.crossIntersecting_iff.mp hcross hT hA) hdisjAT.symm
      have hunion_sub : ℰ' ∪ ((Finset.univ \ T').powersetCard ℓ) ⊆
          (Finset.univ : Finset {u : Fin n // u ∉ F'}).powersetCard ℓ := by
        refine Finset.union_subset ?_ (Finset.powersetCard_mono (subset_univ _))
        intro A' hA'
        exact mem_powersetCard.mpr ⟨subset_univ A', sized_restrictAvoid hℰ_disj hℰ_sz hA'⟩
      have hcard_le := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj_pow, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ T'),
        Finset.card_univ, hcard_sub, hT'card, card_restrictAvoid hℰ_disj] at hcard_le
      have hch_mono : (m - r).choose ℓ ≤ (m - s).choose ℓ := Nat.choose_le_choose ℓ (by omega)
      have hR : (#ℰ₀ : ℝ) + ((m - r).choose ℓ : ℝ) ≤ (m.choose ℓ : ℝ) := by
        exact_mod_cast (show #ℰ₀ + (m - r).choose ℓ ≤ m.choose ℓ by omega)
      linarith
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Concentration step in the logarithmic range: produces `F' ∈ ∇^(2k-1) ℱ` avoiding at least
`(11 / 100) * C(n - 2k + 1, 2k - 2)` members of `𝒮𝒟(ℱ)^(2k-2)`. -/
private lemma exists_shade_avoidFamily_log {n k : ℕ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ))
    (hn_hi : (n : ℝ) < 60 * (k : ℝ) * Real.sqrt k)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ)) :
    ∃ F' ∈ shade (2 * k - 1) ℱ,
      (11 / 100 : ℝ) * ((n - 2 * k + 1).choose (2 * k - 2) : ℝ) ≤
        (#(avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F') : ℝ) := by
  classical
  set C : ℝ := (n : ℝ) / (k : ℝ)
  set ℱ' : Finset (Finset (Fin n)) := shade (2 * k - 1) ℱ
  set 𝒢 : Finset (Finset (Fin n)) := levelSlice (symmDiffSet ℱ) (2 * k - 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hC_lo : 100 * Real.log k ≤ C := by rw [le_div_iff₀ hk_pos]; linarith
  have hC_hi : C < 60 * Real.sqrt k := by rw [div_lt_iff₀ hk_pos]; linarith
  have hC_gt : (300 : ℝ) < C := C_gt_300 hk hn_lo
  have hC_pos : 0 < C := by linarith
  have hCk : C * (k : ℝ) = (n : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
  have hn_gt : 300 * k < n := by
    have : 300 * (k : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hShadeLow := card_shade_lower (by omega) (by omega) hℱ hInt hSD
  have hDens : 1 - 3 / C ≤ (#𝒢 : ℝ) / (n.choose (2 * k - 2) : ℝ) :=
    density_symmDiffSet_top_lower (by omega) (by omega) hℱ hInt hSD
  set t : ℕ := Nat.floor (C / 2) - 1
  set a : ℝ := Real.sqrt (2 * Real.log (8 * (n : ℝ)))
  have ht_ge1 : 1 ≤ t := by
    have hfl : 150 ≤ Nat.floor (C / 2) := by rw [Nat.le_floor_iff (by positivity)]; linarith
    dsimp [t]; omega
  have htm : t * (2 * k - 2) + (2 * k - 1) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have hfl1 : 1 ≤ Nat.floor (C / 2) := by rw [Nat.le_floor_iff (by positivity)]; linarith
    have ht1 : t + 1 = Nat.floor (C / 2) := by dsimp [t]; omega
    have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ C / 2 := by rw [ht1]; exact Nat.floor_le (by positivity)
    have hnat : (t + 1) * (2 * k) ≤ n := by
      have : ((t + 1 : ℕ) : ℝ) * (2 * (k : ℝ)) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    rw [Nat.add_mul, one_mul] at hnat
    have hle : t * (2 * k - 2) ≤ t * (2 * k) := Nat.mul_le_mul_left t (by omega)
    omega
  have ha_pos : 0 < a := by
    apply Real.sqrt_pos.mpr
    have : (1 : ℝ) < 8 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    linarith [Real.log_pos this]
  have hconc := card_avoidFamily_concentration (α := Fin n) (ℓ := 2 * k - 2) (ℓ' := 2 * k - 1)
    ht_ge1 htm ha_pos (sized_levelSlice (symmDiffSet ℱ) (2 * k - 2))
  simp only [Fintype.card_fin] at hconc
  set α₀ : ℝ := (#𝒢 : ℝ) / (n.choose (2 * k - 2) : ℝ)
  set ε : ℝ := (2 * a + Real.sqrt (8 * Real.log 2)) / Real.sqrt (t : ℝ)
  have hε_lt : ε < 88 / 100 := by
    have h8Ck : 8 * C * (k : ℝ) = 8 * (n : ℝ) := by linarith
    have hle5 := lemma_le5_part1 hk hC_lo hC_hi
    rw [h8Ck] at hle5
    exact hle5
  have hαε : (11 / 100 : ℝ) < α₀ - ε := by
    have h3C : 3 / C < 1 / 100 := by rw [div_lt_div_iff₀ hC_pos (by norm_num)]; linarith
    linarith
  have h2exp : 2 * Real.exp (-a ^ 2 / 2) = 1 / (4 * (n : ℝ)) := by
    have hlog_nn : 0 ≤ 2 * Real.log (8 * (n : ℝ)) := by
      have : (1 : ℝ) ≤ 8 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      linarith [Real.log_nonneg this]
    have ha2 : a ^ 2 = 2 * Real.log (8 * (n : ℝ)) := Real.sq_sqrt hlog_nn
    rw [ha2, show -(2 * Real.log (8 * (n : ℝ))) / 2 = -Real.log (8 * (n : ℝ)) by ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    ring
  set bad : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (2 * k - 1)).filter
      (fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((n - (2 * k - 1)).choose (2 * k - 2) : ℝ))
  have hch_pos : (0 : ℝ) < (n.choose (2 * k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hbad_lt : #bad < #ℱ' := by
    have hbadR : (#bad : ℝ) / (n.choose (2 * k - 1) : ℝ) < 1 / (4 * (n : ℝ)) := by
      simpa [bad, α₀, ε, 𝒢, h2exp] using hconc
    have h14_lt : 1 / (4 * (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have hF'R : 1 / (2 * (n : ℝ)) ≤ (#ℱ' : ℝ) / (n.choose (2 * k - 1) : ℝ) := by
      rw [le_div_iff₀ hch_pos]; linarith
    have hltR : (#bad : ℝ) / (n.choose (2 * k - 1) : ℝ) < (#ℱ' : ℝ) / (n.choose (2 * k - 1) : ℝ) :=
      lt_of_lt_of_le (hbadR.trans h14_lt) hF'R
    have hltR' : (#bad : ℝ) < (#ℱ' : ℝ) := (div_lt_div_iff_of_pos_right hch_pos).mp hltR
    exact_mod_cast hltR'
  have hexF' : ∃ F' ∈ ℱ', F' ∉ bad := by
    by_contra h
    push Not at h
    exact (not_le_of_gt hbad_lt) (Finset.card_le_card h)
  rcases hexF' with ⟨F', hF'mem, hF'nbad⟩
  have hF'card : #F' = 2 * k - 1 := (mem_shade.mp hF'mem).1
  refine ⟨F', hF'mem, ?_⟩
  have hnotlt : ¬ (#(avoidFamily 𝒢 F') : ℝ) <
      (α₀ - ε) * ((n - (2 * k - 1)).choose (2 * k - 2) : ℝ) := by
    intro hlt
    apply hF'nbad
    rw [mem_filter]
    exact ⟨mem_powersetCard.mpr ⟨subset_univ F', hF'card⟩, hlt⟩
  have hge := not_lt.mp hnotlt
  rw [show n - (2 * k - 1) = n - 2 * k + 1 by omega] at hge
  have hch_nn : (0 : ℝ) ≤ ((n - 2 * k + 1).choose (2 * k - 2) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Binomial ratio bound `0.93 * C(m, ℓ) < C(m - r, ℓ)` for `r = ⌊n / (30k)⌋`, `m = n - 2k + 1`,
`ℓ = 2k - 2` when `k ≥ 50` and `n > 300 k`. -/
private lemma choose_sub_gt_93_100 {n k : ℕ} (hk : 50 ≤ k) (hn_gt : 300 * k < n) :
    let m := n - 2 * k + 1
    let ℓ := 2 * k - 2
    let r := Nat.floor ((n : ℝ) / (30 * (k : ℝ)))
    (93 / 100 : ℝ) * (m.choose ℓ : ℝ) < ((m - r).choose ℓ : ℝ) := by
  intro m ℓ r
  set C : ℝ := (n : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hCk : C * (k : ℝ) = (n : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
  have hC_gt : (300 : ℝ) < C := by
    rw [lt_div_iff₀ hk_pos]
    exact_mod_cast hn_gt
  have hr_eq : r = Nat.floor (C / 30) := by dsimp [r, C]; congr 1; ring
  have hr_le : (r : ℝ) ≤ C / 30 := by rw [hr_eq]; exact Nat.floor_le (by positivity)
  have hr_le_nat : r ≤ n - 4 * k := by
    have hk_ge : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (r : ℝ) ≤ (n : ℝ) - 4 * (k : ℝ) := by nlinarith
    have h2 : (r : ℝ) ≤ ((n - 4 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    exact_mod_cast h2
  have hM₀_pos : (0 : ℝ) < (m.choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (show ℓ ≤ m by dsimp [m, ℓ]; omega)
  have hrat := choose_sub_div_choose_ge (m := m) (r := r) (ℓ := ℓ) (by dsimp [m, ℓ]; omega)
  have hrl_lt : (r : ℝ) * (ℓ : ℝ) / ((m - ℓ + 1 : ℕ) : ℝ) < 7 / 100 := by
    have hden_pos : (0 : ℝ) < ((m - ℓ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - ℓ + 1 by dsimp [m, ℓ]; omega)
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    have hℓ_le : (ℓ : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (show ℓ ≤ 2 * k by dsimp [ℓ]; omega)
    have hden_ge : (C - 4) * (k : ℝ) ≤ ((m - ℓ + 1 : ℕ) : ℝ) := by
      have hR : ((n - 4 * k : ℕ) : ℝ) ≤ ((m - ℓ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n - 4 * k ≤ m - ℓ + 1 by dsimp [m, ℓ]; omega)
      have hsub : ((n - 4 * k : ℕ) : ℝ) = (n : ℝ) - 4 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      linarith [hCk, hR, hsub]
    have hrl_le : (r : ℝ) * (ℓ : ℝ) ≤ (C / 30) * (2 * (k : ℝ)) :=
      mul_le_mul hr_le hℓ_le (Nat.cast_nonneg _) (by positivity)
    have h100 : (r : ℝ) * (ℓ : ℝ) * 100 ≤ (20 / 3 : ℝ) * C * (k : ℝ) := by linarith
    have h7 : (20 / 3 : ℝ) * C * (k : ℝ) < 7 * ((C - 4) * (k : ℝ)) := by
      have hdiff : (0 : ℝ) < (1 / 3 * C - 28) * (k : ℝ) := mul_pos (by linarith) hk_pos
      linarith
    linarith
  have hgt : (93 / 100 : ℝ) < ((m - r).choose ℓ : ℝ) / (m.choose ℓ : ℝ) := by linarith
  rwa [lt_div_iff₀ hM₀_pos] at hgt

/-! ### Lemma 4.1 (`\ref{lem3}`, `wqf1.tex:545-551, 699-800`) -/

/-- Logarithmic-range diversity upper bound: for `k ≥ 50` and `100 k ln k ≤ n < 60 k √k`, if
`|𝒮𝒟(ℱ)| ≥ ∑_{ℓ=0}^{k-1} C(n - 1, 2ℓ)` then `γ(∇^(2k-1) ℱ) ≤ C(n - ⌊n / (30k)⌋ - 1, n - 2k)`. -/
theorem lemma_lem3 {n k : ℕ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ))
    (hn_hi : (n : ℝ) < 60 * (k : ℝ) * Real.sqrt k)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ)) :
    (shade (2 * k - 1) ℱ).diversity ≤
      (n - Nat.floor ((n : ℝ) / (30 * (k : ℝ))) - 1).choose (n - 2 * k) := by
  classical
  set C : ℝ := (n : ℝ) / (k : ℝ)
  set r : ℕ := Nat.floor ((n : ℝ) / (30 * (k : ℝ)))
  set ℱ' : Finset (Finset (Fin n)) := shade (2 * k - 1) ℱ
  set 𝒢 : Finset (Finset (Fin n)) := levelSlice (symmDiffSet ℱ) (2 * k - 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hC_gt : (300 : ℝ) < C := C_gt_300 hk hn_lo
  have hCk : C * (k : ℝ) = (n : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
  have hn_gt : 300 * k < n := by
    have : 300 * (k : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hr_eq : r = Nat.floor (C / 30) := by dsimp [r, C]; congr 1; ring
  have hr_le : (r : ℝ) ≤ C / 30 := by rw [hr_eq]; exact Nat.floor_le (by positivity)
  have hr_le_nat : r ≤ n - 4 * k := by
    have hk_ge : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (r : ℝ) ≤ (n : ℝ) - 4 * (k : ℝ) := by nlinarith
    have h2 : (r : ℝ) ≤ ((n - 4 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    exact_mod_cast h2
  -- Step 1: Concentration gives F' ∈ ℱ' with |𝒢(overline{F'})| ≥ 0.11 * C(n - 2k + 1, 2k - 2)
  obtain ⟨F', hF'mem, hF'avoid⟩ := exists_shade_avoidFamily_log hk hn_lo hn_hi hℱ hInt hSD
  have hF'card : #F' = 2 * k - 1 := (mem_shade.mp hF'mem).1
  -- Step 2: Partition avoidFamily 𝒢 F' into pairwise cross-intersecting families ℰ x (x ∈ F')
  set m : ℕ := n - 2 * k + 1
  set ℓ : ℕ := 2 * k - 2
  set M₀ : ℕ := m.choose ℓ
  have hInt' : (ℱ' : Set (Finset (Fin n))).Intersecting := intersecting_shade (2 * k - 1) hInt
  have hex_x : ∀ A ∈ avoidFamily 𝒢 F', ∃ x ∈ F', insert x A ∈ ℱ' := by
    intro A hA
    rw [mem_avoidFamily, mem_levelSlice] at hA
    rcases hA with ⟨⟨hASD, hAcard⟩, hAdisj⟩
    rcases mem_symmDiffSet.mp hASD with ⟨F₁, hF₁, F₂, hF₂, rfl⟩
    rcases exists_insert_mem_of_card_symmDiff_top (by omega) (hℱ hF₁) (hℱ hF₂) hAcard with
      ⟨x, _, hx_not, hF₁sub⟩
    have hins_mem : insert x (symmDiff F₁ F₂) ∈ ℱ' := by
      rw [mem_shade]
      refine ⟨?_, F₁, hF₁, hF₁sub⟩
      rw [Finset.card_insert_of_notMem hx_not, hAcard]; omega
    have hnotdisj : ¬ Disjoint (insert x (symmDiff F₁ F₂)) F' := hInt' hins_mem hF'mem
    have hxF' : x ∈ F' := by
      by_contra hnx
      apply hnotdisj
      rw [Finset.disjoint_insert_left]
      exact ⟨hnx, hAdisj⟩
    exact ⟨x, hxF', hins_mem⟩
  let pick : Finset (Fin n) → Fin n := fun A ↦
    if h : A ∈ avoidFamily 𝒢 F' then (hex_x A h).choose else ⟨0, by omega⟩
  have hpick_mem : ∀ A ∈ avoidFamily 𝒢 F', pick A ∈ F' ∧ insert (pick A) A ∈ ℱ' := by
    intro A hA
    dsimp [pick]
    split_ifs
    exact (hex_x A hA).choose_spec
  let ℰ : Fin n → Finset (Finset (Fin n)) := fun x ↦ (avoidFamily 𝒢 F').filter (fun A ↦ pick A = x)
  have hsum_ℰ : ∑ x ∈ F', #(ℰ x) = #(avoidFamily 𝒢 F') := by
    simpa [ℰ] using (Finset.card_eq_sum_card_fiberwise (f := pick)
      (s := avoidFamily 𝒢 F') (t := F') (fun A hA ↦ (hpick_mem A hA).1)).symm
  have hℰ_disjF' : ∀ x, ∀ A ∈ ℰ x, Disjoint A F' := fun x A hA ↦
    (mem_avoidFamily.mp (mem_filter.mp hA).1).2
  have hℰ_sz : ∀ x, (ℰ x : Set (Finset (Fin n))).Sized ℓ := fun x A hA ↦
    (mem_levelSlice.mp (mem_avoidFamily.mp (mem_filter.mp hA).1).1).2
  have hℰ_ins : ∀ x, ∀ A ∈ ℰ x, insert x A ∈ ℱ' := by
    intro x A hA
    rcases mem_filter.mp hA with ⟨hA', hpx⟩
    rw [← hpx]
    exact (hpick_mem A hA').2
  have hℰ_pwDisj : (F' : Set (Fin n)).PairwiseDisjoint ℰ := by
    intro x _ y _ hxy
    change Disjoint (ℰ x) (ℰ y)
    rw [Finset.disjoint_left]
    intro A hAx hAy
    exact hxy ((mem_filter.mp hAx).2.symm.trans (mem_filter.mp hAy).2)
  have hℰ_cross : ∀ x ∈ F', ∀ y ∈ F', x ≠ y →
      Set.CrossIntersecting (ℰ x : Set (Finset (Fin n))) (ℰ y : Set (Finset (Fin n))) := by
    intro x hx y hy hxy
    rw [Set.crossIntersecting_iff]
    intro A hA B hB hAB
    have hxB : x ∉ B := Finset.disjoint_right.mp (hℰ_disjF' y B hB) hx
    have hyA : y ∉ A := Finset.disjoint_right.mp (hℰ_disjF' x A hA) hy
    have hdisj : Disjoint (insert x A) (insert y B) := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      exact ⟨by simp [hxy, hxB], hyA, hAB⟩
    exact hInt' (hℰ_ins x A hA) (hℰ_ins y B hB) hdisj
  -- Step 3: Find x₀ ∈ F' with |ℰ x₀| > 0.10 * M₀
  set p : ℕ := (m - 1).choose (ℓ - 1)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast Nat.choose_pos (show ℓ ≤ m by omega)
  have hp_lt : (p : ℝ) < (1 / 100 : ℝ) * (M₀ : ℝ) := by
    have hNat : m * p = M₀ * ℓ := by
      have h1 := Nat.add_one_mul_choose_eq (m - 1) (ℓ - 1)
      have hm1 : m - 1 + 1 = m := by omega
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      rw [hm1, hℓ1] at h1
      exact h1
    have hR : (m : ℝ) * (p : ℝ) = (M₀ : ℝ) * (ℓ : ℝ) := by exact_mod_cast hNat
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hℓm : (ℓ : ℝ) / (m : ℝ) < 1 / 100 := by
      rw [div_lt_div_iff₀ hm_pos (by norm_num)]
      have hℓ_le : (ℓ : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (show ℓ ≤ 2 * k by dsimp [ℓ]; omega)
      have hm_ge : (n : ℝ) - 2 * (k : ℝ) ≤ (m : ℝ) := by
        dsimp [m]; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
      nlinarith
    have hp_eq : (p : ℝ) = (M₀ : ℝ) * ((ℓ : ℝ) / (m : ℝ)) := by
      rw [mul_div_assoc', eq_div_iff hm_pos.ne', mul_comm (p : ℝ)]; exact hR
    rw [hp_eq]
    nlinarith
  set S : ℕ := ∑ y ∈ F', #(ℰ y)
  have hS_ge : (11 / 100 : ℝ) * (M₀ : ℝ) ≤ (S : ℝ) := by
    rw [show S = #(avoidFamily 𝒢 F') from hsum_ℰ]
    exact hF'avoid
  have hS_gt_3p : 3 * p < S := by
    have : (3 * (p : ℝ)) < (S : ℝ) := by linarith
    exact_mod_cast this
  have hcard_sub : Fintype.card {u : Fin n // u ∉ F'} = m := by
    rw [card_subtype_notMem, hF'card]; dsimp [m]; omega
  have hex_large : ∃ x ∈ F', S ≤ #(ℰ x) + p := by
    by_contra hcontra
    push Not at hcontra
    have hex_part : ∃ I₁ ⊆ F', p < ∑ x ∈ I₁, #(ℰ x) ∧ p < ∑ x ∈ F' \ I₁, #(ℰ x) := by
      by_cases hexp : ∃ x ∈ F', p < #(ℰ x)
      · rcases hexp with ⟨x, hxF', hxp⟩
        refine ⟨{x}, singleton_subset_iff.mpr hxF', by simpa using hxp, ?_⟩
        have hadd := Finset.add_sum_erase F' (fun y ↦ #(ℰ y)) hxF'
        rw [Finset.sdiff_singleton_eq_erase]
        have hlt := hcontra x hxF'
        omega
      · push Not at hexp
        rcases exists_subset_sum_between F' (fun x ↦ #(ℰ x)) hexp (by omega) with
          ⟨I₁, hI₁F', hI₁_gt, hI₁_le⟩
        refine ⟨I₁, hI₁F', hI₁_gt, ?_⟩
        have hsum_add : ∑ x ∈ F' \ I₁, #(ℰ x) + ∑ x ∈ I₁, #(ℰ x) = S :=
          Finset.sum_sdiff hI₁F'
        omega
    rcases hex_part with ⟨I₁, hI₁F', hI₁_gt, hI₂_gt⟩
    set 𝒜 := I₁.biUnion ℰ
    set ℬ := (F' \ I₁).biUnion ℰ
    have h𝒜_card : #𝒜 = ∑ x ∈ I₁, #(ℰ x) := Finset.card_biUnion (hℰ_pwDisj.subset hI₁F')
    have hℬ_card : #ℬ = ∑ x ∈ F' \ I₁, #(ℰ x) := Finset.card_biUnion (hℰ_pwDisj.subset sdiff_subset)
    have h𝒜_disj : ∀ A ∈ 𝒜, Disjoint A F' := fun A hA ↦ by
      rcases mem_biUnion.mp hA with ⟨x, _, hAx⟩; exact hℰ_disjF' x A hAx
    have hℬ_disj : ∀ B ∈ ℬ, Disjoint B F' := fun B hB ↦ by
      rcases mem_biUnion.mp hB with ⟨y, _, hBy⟩; exact hℰ_disjF' y B hBy
    have h𝒜_sz : (𝒜 : Set (Finset (Fin n))).Sized ℓ := fun A hA ↦ by
      rcases mem_biUnion.mp hA with ⟨x, _, hAx⟩; exact hℰ_sz x hAx
    have hℬ_sz : (ℬ : Set (Finset (Fin n))).Sized ℓ := fun B hB ↦ by
      rcases mem_biUnion.mp hB with ⟨y, _, hBy⟩; exact hℰ_sz y hBy
    have h𝒜ℬ_cross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n)))
        (ℬ : Set (Finset (Fin n))) := by
      rw [Set.crossIntersecting_iff]
      intro A hA B hB
      rcases mem_biUnion.mp hA with ⟨x, hxI₁, hAx⟩
      rcases mem_biUnion.mp hB with ⟨y, hyI₂, hBy⟩
      have hxy : x ≠ y := fun heq ↦ (mem_sdiff.mp hyI₂).2 (heq ▸ hxI₁)
      exact Set.crossIntersecting_iff.mp (hℰ_cross x (hI₁F' hxI₁) y (mem_sdiff.mp hyI₂).1 hxy)
        hAx hBy
    have hmin := Finset.min_card_le_choose_pred_of_sized_crossIntersecting
      (α := {u : Fin n // u ∉ F'}) (r := ℓ) (by dsimp [ℓ]; omega)
      (by rw [hcard_sub]; dsimp [ℓ, m]; omega)
      (sized_restrictAvoid h𝒜_disj h𝒜_sz) (sized_restrictAvoid hℬ_disj hℬ_sz)
      (crossIntersecting_restrictAvoid h𝒜_disj h𝒜ℬ_cross)
    rw [hcard_sub, card_restrictAvoid h𝒜_disj, card_restrictAvoid hℬ_disj,
      h𝒜_card, hℬ_card] at hmin
    exact not_le_of_gt (lt_min hI₁_gt hI₂_gt) hmin
  rcases hex_large with ⟨x₀, hx₀F', hℰ_ge⟩
  have hℰ_gt_tenth : (1 / 10 : ℝ) * (M₀ : ℝ) < (#(ℰ x₀) : ℝ) := by
    have hR : (S : ℝ) ≤ (#(ℰ x₀) : ℝ) + (p : ℝ) := by exact_mod_cast hℰ_ge
    linarith
  -- Step 4: |ℰ x₀| > M₀ - C(m - r, ℓ)
  have hℰ_gt_sub : (M₀ : ℝ) - ((m - r).choose ℓ : ℝ) < (#(ℰ x₀) : ℝ) := by
    have hch_gt : (93 / 100 : ℝ) * (M₀ : ℝ) < ((m - r).choose ℓ : ℝ) :=
      choose_sub_gt_93_100 hk hn_gt
    linarith
  -- Step 5: Bound each sectionFamily ℱ' B F' for B ⊆ F'.erase x₀
  have hsec_bound : ∀ B ∈ (F'.erase x₀).powerset,
      #(sectionFamily ℱ' B F') ≤ (m - r).choose (m - 2 * k + 1 + #B) := by
    intro B hBpow
    have hB_erase : B ⊆ F'.erase x₀ := mem_powerset.mp hBpow
    have hB_sub : B ⊆ F' := hB_erase.trans (erase_subset x₀ F')
    have hx₀B : x₀ ∉ B := fun hmem ↦ (mem_erase.mp (hB_erase hmem)).1 rfl
    have hB_card_le : #B ≤ 2 * k - 2 := by
      have := Finset.card_le_card hB_erase
      rw [Finset.card_erase_of_mem hx₀F', hF'card] at this
      omega
    set s : ℕ := 2 * k - 1 - #B
    have hms_eq : m - s = m - 2 * k + 1 + #B := by dsimp [m, s]; omega
    rw [← hms_eq]
    refine section_card_le_of_cross_large hcard_sub (by dsimp [m, s, ℓ]; omega)
      (by dsimp [m]; omega) (hℰ_disjF' x₀) (fun T hT ↦ ((mem_sectionFamily hB_sub).mp hT).1)
      (hℰ_sz x₀) ?_ ?_ hℰ_gt_sub
    · intro T hT
      rcases (mem_sectionFamily hB_sub).mp hT with ⟨hTF', hTB⟩
      have hcardTB : #(T ∪ B) = 2 * k - 1 := (mem_shade.mp hTB).1
      rw [Finset.card_union_of_disjoint (hTF'.mono_right hB_sub)] at hcardTB
      dsimp [s]; omega
    · rw [Set.crossIntersecting_iff]
      intro T hT A hA hTA
      rcases (mem_sectionFamily hB_sub).mp hT with ⟨hTF', hTB⟩
      have hAF' : Disjoint A F' := hℰ_disjF' x₀ A hA
      have hx₀T : x₀ ∉ T := Finset.disjoint_right.mp hTF' hx₀F'
      have hAB : Disjoint A B := hAF'.mono_right hB_sub
      have hdisj : Disjoint (T ∪ B) (insert x₀ A) := by
        rw [Finset.disjoint_insert_right, Finset.disjoint_union_left]
        exact ⟨by simp [hx₀T, hx₀B], hTA, hAB.symm⟩
      exact hInt' hTB (hℰ_ins x₀ A hA) hdisj
  -- Step 6: Sum over B ⊆ F'.erase x₀ and apply Chu–Vandermonde
  have havoid_eq : #(avoidElem ℱ' x₀) = ∑ B ∈ (F'.erase x₀).powerset, #(sectionFamily ℱ' B F') := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun Q ↦ Q ∩ F')
      (s := avoidElem ℱ' x₀) (t := (F'.erase x₀).powerset) (by
        intro Q hQ
        rw [Finset.mem_coe, mem_powerset]
        intro u hu
        rcases mem_inter.mp hu with ⟨huQ, huF'⟩
        exact mem_erase.mpr ⟨fun heq ↦ (mem_avoidElem.mp hQ).2 (heq ▸ huQ), huF'⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [card_sectionFamily]
    congr 1
    ext Q
    simp only [mem_filter, mem_avoidElem]
    constructor
    · rintro ⟨⟨hQ, _⟩, hQF'⟩; exact ⟨hQ, hQF'⟩
    · rintro ⟨hQ, hQF'⟩
      refine ⟨⟨hQ, ?_⟩, hQF'⟩
      intro hx₀Q
      have hx₀B : x₀ ∈ B := hQF' ▸ mem_inter.mpr ⟨hx₀Q, hx₀F'⟩
      exact (mem_erase.mp (mem_powerset.mp hB hx₀B)).1 rfl
  have hsum_le : #(avoidElem ℱ' x₀) ≤
      ∑ B ∈ (F'.erase x₀).powerset, (m - r).choose (m - 2 * k + 1 + #B) := by
    rw [havoid_eq]
    exact Finset.sum_le_sum hsec_bound
  have hgroup : ∑ B ∈ (F'.erase x₀).powerset, (m - r).choose (m - 2 * k + 1 + #B) =
      ∑ b ∈ range (2 * k - 1), (2 * k - 2).choose b * (m - r).choose (m - 2 * k + 1 + b) := by
    have hcard_erase : #(F'.erase x₀) = 2 * k - 2 := by
      rw [Finset.card_erase_of_mem hx₀F', hF'card]; omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun B ↦ #B)
      (s := (F'.erase x₀).powerset) (t := range (2 * k - 1)) (by
        intro B hB
        rw [mem_range]
        have := Finset.card_le_card (mem_powerset.mp hB)
        omega)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hconst : ∑ B ∈ (F'.erase x₀).powerset with #B = b, (m - r).choose (m - 2 * k + 1 + #B) =
        ∑ B ∈ (F'.erase x₀).powerset with #B = b, (m - r).choose (m - 2 * k + 1 + b) :=
      Finset.sum_congr rfl fun B hB ↦ by rw [(mem_filter.mp hB).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    have hfilter_eq : (F'.erase x₀).powerset.filter (fun B ↦ #B = b) =
        (F'.erase x₀).powersetCard b := by
      ext B; simp [mem_powersetCard, mem_powerset]
    rw [hfilter_eq, Finset.card_powersetCard, hcard_erase]
  have hdiv_le : ℱ'.diversity ≤ #(avoidElem ℱ' x₀) := by
    rw [avoidElem_def]
    exact Finset.diversity_le_card_filter_notMem ℱ' x₀
  calc
    ℱ'.diversity ≤ #(avoidElem ℱ' x₀) := hdiv_le
    _ ≤ ∑ b ∈ range (2 * k - 1), (2 * k - 2).choose b * (m - r).choose (m - 2 * k + 1 + b) :=
      hsum_le.trans_eq hgroup
    _ = (n - r - 1).choose (n - 2 * k) :=
      chu_vandermonde_shift (by omega) (by omega) (by omega)

end

end Papers.arxiv_2606_20043
