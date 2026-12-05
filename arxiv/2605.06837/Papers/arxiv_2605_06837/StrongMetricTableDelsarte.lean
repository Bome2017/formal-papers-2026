module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Slice
public import Papers.arxiv_2605_06837.StrongMetricTable

import PaperLib.Combinatorics.SetFamily.Wilson

/-!
# Spectral Delsarte and Set-Family Exact Strong Metric Dimensions of Small Kneser Graphs

This module establishes a general reduction from exact strong metric dimensions of Kneser graphs to
upper bounds on diameter-avoiding set families, proves a reusable spectral Delsarte linear
programming bound on the Johnson association scheme, and upgrades the upper bounds for $K_{10,4}$
and $K_{12,5}$ from `StrongMetricTable` to exact equalities for Kratica, Čangalović, and
Kovačević-Vujčić (*The strong and doubly metric dimensions of Johnson and Kneser graphs*,
`arXiv:2605.06837v1`), under standard Lean axioms:

1. **General reduction and spectral Delsarte bound on the Johnson scheme**:
   - `eq_of_strongMetricDim_le_and_indep_bound`: upgrades an upper bound
     `strongMetricDim (K_{n,k}) ≤ m` to equality once every family of $k$-subsets with no pair at
     graph distance equal to the diameter has cardinality at most $\binom{n}{k} - m$.
   - `delsarte_card_bound`: bounds the cardinality of a $k$-uniform family on `Fin n` via a
     linear combination of disjointness-intersection operators in the Bose–Mesner algebra of
     `Johnson.Space (Fin n) k` that is nonpositive off the diagonal on the family and bounded below
     on the harmonic eigenspaces.
2. **Exact strong metric dimensions of $K_{10,4}$ and $K_{12,5}$**:
   - `strongMetricDim_kneserGraph_fin_ten_four`: `strongMetricDim (K_{10,4}) = 182`, proved via
     `delsarte_card_bound` showing `indepNum ((K_{10,4})_{SR}) ≤ 28`.
   - `strongMetricDim_kneserGraph_fin_twelve_five`: `strongMetricDim (K_{12,5}) = 756`, proved via
     Wilson's exact $3$-intersecting theorem (`Finset.card_le_choose_sub_of_sized_isTIntersecting`)
     when no disjoint pair occurs and an extremal partition bound otherwise, showing
     `indepNum ((K_{12,5})_{SR}) ≤ 36`.

## Main declarations

* `Papers.arxiv_2605_06837.eq_of_strongMetricDim_le_and_indep_bound`
* `Papers.arxiv_2605_06837.delsarte_card_bound`
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin_ten_four`
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin_twelve_five`

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`), Section 2, Table `\ref{gurk}`
  (lines 465–484), entries $K_{10,4}$ and $K_{12,5}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06837

open Finset
open scoped RealInnerProductSpace

/-! ### 1. General Reduction to Forbidden-Intersection Set Families and Delsarte Bound -/

section GeneralReductionAndDelsarte

/-- If `strongMetricDim (K_{n,k}) ≤ m`, `n.choose k - α = m`, and every family of `k`-subsets of
`Fin n` containing no pair of distinct vertices at distance equal to the diameter of `K_{n,k}` has
cardinality at most `α`, then `strongMetricDim (K_{n,k}) = m`. -/
lemma eq_of_strongMetricDim_le_and_indep_bound {n k α m : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < n) (hsub : n.choose k - α = m)
    (hle : strongMetricDim (SimpleGraph.kneserGraph (Fin n) k) ≤ m)
    (hind : ∀ I : Finset {s : Finset (Fin n) // s.card = k},
      (∀ A ∈ I, ∀ B ∈ I, A ≠ B →
        (SimpleGraph.kneserGraph (Fin n) k).dist A B ≠
          (SimpleGraph.kneserGraph (Fin n) k).diam) →
      I.card ≤ α) :
    strongMetricDim (SimpleGraph.kneserGraph (Fin n) k) = m := by
  apply le_antisymm hle
  have hconn := connected_kneserGraph (V := Fin n) (k := k) hk (by simpa using hn)
  rw [strongMetricDim_eq_card_sub_indepNum hconn, SimpleGraph.card_finset_card_eq,
    Fintype.card_fin]
  obtain ⟨I, hI_ind⟩ :=
    (strongResolvingGraph (SimpleGraph.kneserGraph (Fin n) k)).exists_isNIndepSet_indepNum
  have hI_le : I.card ≤ α := hind I fun A hA B hB hne hdist ↦
    hI_ind.isIndepSet hA hB hne
      ((strongResolvingGraph_adj _ A B).mpr
        ⟨hne, mutuallyMaximallyDistant_of_dist_eq_diam hconn hdist⟩)
  rw [← hI_ind.card_eq]
  omega

/-- Spectral Delsarte linear-programming bound for a `k`-uniform set family `ℱ` on `Fin n`: if
weights `w : ℕ → ℝ` with `0 ≤ w k` define a Bose–Mesner kernel that is nonpositive on all distinct
pairs in `ℱ`, has `0`-th harmonic eigenvalue at least `μ₀`, and has nonnegative `i`-th harmonic
eigenvalues for `1 ≤ i ≤ k`, then `μ₀ * #ℱ ≤ n.choose k * w k`. -/
lemma delsarte_card_bound {n k : ℕ} (h2k : 2 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (w : ℕ → ℝ) {μ₀ : ℝ} (hwk : 0 ≤ w k)
    (hkern : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B →
      ∑ r ∈ Finset.range (k + 1), w r * ((k - #(A ∩ B)).choose (k - r) : ℝ) ≤ 0)
    (hμ₀ : μ₀ ≤ ∑ r ∈ Finset.range (k + 1),
      w r * ((k.choose r : ℝ) * ((n - k + r).choose k : ℝ)))
    (hμ : ∀ i, 1 ≤ i → i ≤ k →
      0 ≤ ∑ r ∈ Finset.range (k + 1),
        w r * ((-1 : ℝ) ^ i * ((k - i).choose r : ℝ) *
          ((n - k - i + r).choose (k - i) : ℝ))) :
    μ₀ * (#ℱ : ℝ) ≤ (n.choose k : ℝ) * w k := by
  let v : Johnson.Space (Fin n) k := Johnson.sliceIndicator k ℱ
  let Mv : Johnson.Space (Fin n) k :=
    ∑ r ∈ Finset.range (k + 1), w r • Johnson.disjPairOp k r v
  have h2k_fin : 2 * k ≤ Fintype.card (Fin n) := by simpa using h2k
  have hupper : ⟪v, Mv⟫ ≤ (#ℱ : ℝ) * w k := by
    have hexp : ⟪v, Mv⟫ = ∑ A : Johnson.Slice (Fin n) k, ∑ B : Johnson.Slice (Fin n) k,
        v.ofLp A * v.ofLp B * ∑ r ∈ Finset.range (k + 1),
          w r * ((k - #(A.1 ∩ B.1)).choose (k - r) : ℝ) := by
      simp only [Mv, inner_sum, inner_smul_right, Johnson.inner_space_eq,
        Johnson.disjPairOp_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hexp, ← Johnson.sum_sliceIndicator hsz, Finset.sum_mul]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    have hterm : ∀ B : Johnson.Slice (Fin n) k,
        v.ofLp A * v.ofLp B * (∑ r ∈ Finset.range (k + 1),
          w r * ((k - #(A.1 ∩ B.1)).choose (k - r) : ℝ)) ≤
        if B = A then v.ofLp A * w k else 0 := by
      intro B
      by_cases hBA : B = A
      · subst B
        simp only [↓reduceIte]
        have hvA_sq : v.ofLp A * v.ofLp A = v.ofLp A := by
          simp only [v, Johnson.sliceIndicator_apply]; split_ifs <;> ring
        have hdiag : ∑ r ∈ Finset.range (k + 1),
            w r * ((k - #(A.1 ∩ A.1)).choose (k - r) : ℝ) = w k := by
          rw [Finset.inter_self, A.2, Nat.sub_self,
            Finset.sum_eq_single k (fun r hr hrk ↦ ?_)
              (fun hk_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not)]
          · simp
          · have hlt : r < k := by have := Finset.mem_range.mp hr; omega
            rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k - r), Nat.cast_zero, mul_zero]
        rw [hvA_sq, hdiag]
      · simp only [hBA, ↓reduceIte]
        by_cases hA_mem : A.1 ∈ ℱ
        · by_cases hB_mem : B.1 ∈ ℱ
          · have hne : A.1 ≠ B.1 := fun h ↦ hBA (Subtype.ext h).symm
            have hvAB : v.ofLp A * v.ofLp B = 1 := by simp [v, hA_mem, hB_mem]
            rw [hvAB, one_mul]
            exact hkern A.1 hA_mem B.1 hB_mem hne
          · simp [v, hB_mem]
        · simp [v, hA_mem]
    refine (Finset.sum_le_sum fun B _ ↦ hterm B).trans_eq ?_
    rw [Finset.sum_ite_eq' Finset.univ A]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  obtain ⟨f, hfV, hfsum⟩ := Johnson.exists_decomp_space k v
  let μ : ℕ → ℝ := fun i ↦ ∑ r ∈ Finset.range (k + 1),
    w r * ((-1 : ℝ) ^ i * ((k - i).choose r : ℝ) *
      ((n - k - i + r).choose (k - i) : ℝ))
  have hMv_eq : Mv = ∑ j ∈ Finset.range (k + 1), μ j • f j := by
    simp only [Mv]
    conv_lhs => enter [2, r, 2, 2]; rw [hfsum]
    simp_rw [map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hr_eq : ∀ r ∈ Finset.range (k + 1),
        w r • Johnson.disjPairOp k r (f j) =
          (w r * ((-1 : ℝ) ^ j * ((k - j).choose r : ℝ) *
            ((n - k - j + r).choose (k - j) : ℝ))) • f j := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Johnson.disjPairOp_apply_of_mem_harmonicSubspace h2k_fin hrk hjk (hfV j hjk),
        Fintype.card_fin, smul_smul]
    rw [Finset.sum_congr rfl hr_eq, ← Finset.sum_smul]
  have hspec : ⟪v, Mv⟫ = ∑ i ∈ Finset.range (k + 1), μ i * ‖f i‖ ^ 2 := by
    conv_lhs => rw [hfsum, hMv_eq]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    · intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [inner_smul_right, Johnson.harmonicSubspace_orthogonal hik hjk (Ne.symm hji)
        (hfV i hik) (hfV j hjk), mul_zero]
    · intro hnot; exact absurd hi hnot
  have hlower : μ₀ * ‖f 0‖ ^ 2 ≤ ⟪v, Mv⟫ := by
    rw [hspec, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos k))]
    have hrest : 0 ≤ ∑ i ∈ (Finset.range (k + 1)).erase 0, μ i * ‖f i‖ ^ 2 :=
      Finset.sum_nonneg fun i hi ↦ by
        obtain ⟨hi0, hir⟩ := Finset.mem_erase.mp hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
        exact mul_nonneg (hμ i (by omega) hik) (sq_nonneg _)
    have hμ0_eq : μ 0 = ∑ r ∈ Finset.range (k + 1),
        w r * ((k.choose r : ℝ) * ((n - k + r).choose k : ℝ)) := by
      simp [μ]
    have h0_le : μ₀ * ‖f 0‖ ^ 2 ≤ μ 0 * ‖f 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hμ₀.trans_eq hμ0_eq.symm) (sq_nonneg _)
    linarith
  have hf0 : ‖f 0‖ ^ 2 = (#ℱ : ℝ) ^ 2 / (n.choose k : ℝ) := by
    rw [Johnson.norm_sq_harmonic_zero le_rfl (by simpa using (by omega : k ≤ n)) hfV hfsum,
      Johnson.sum_sliceIndicator hsz, Fintype.card_fin]
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hcomb : μ₀ * ((#ℱ : ℝ) ^ 2 / (n.choose k : ℝ)) ≤ (#ℱ : ℝ) * w k :=
    (hf0 ▸ hlower).trans hupper
  have hmul : μ₀ * (#ℱ : ℝ) ^ 2 ≤ (n.choose k : ℝ) * w k * (#ℱ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hchoose_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hchoose_pos.ne'] at h1
    linarith
  by_cases hF0 : #ℱ = 0
  · rw [hF0, Nat.cast_zero, mul_zero]
    exact mul_nonneg hchoose_pos.le hwk
  · have hF_pos : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hF0
    nlinarith

end GeneralReductionAndDelsarte

/-! ### 2. Exact Strong Metric Dimension of `K_{10,4}` (`= 182`) -/

section TenFour

private lemma rat_ceil_half : ⌈(1 : ℚ) / 2⌉₊ = 1 := by
  rw [Nat.ceil_eq_iff (by omega)]; norm_num

private lemma rat_ceil_three_halves : ⌈(3 : ℚ) / 2⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by omega)]; norm_num

private lemma kneser104_dist_eq_diam_of_inter_one
    {A B : {s : Finset (Fin 10) // s.card = 4}} (h1 : (A.1 ∩ B.1).card = 1) :
    (SimpleGraph.kneserGraph (Fin 10) 4).dist A B =
      (SimpleGraph.kneserGraph (Fin 10) 4).diam := by
  have hdiam : (SimpleGraph.kneserGraph (Fin 10) 4).diam = 3 := by
    rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]
    norm_num [rat_ceil_three_halves]
  rw [hdiam, dist_kneserGraph_eq_min_ceil (by omega) (by simp) A B, Fintype.card_fin, h1]
  norm_num [rat_ceil_half, rat_ceil_three_halves]

private def w104 : ℕ → ℝ
  | 0 => 5
  | 1 => -9
  | 2 => 10
  | 3 => -10
  | 4 => 10
  | _ => 0

/-- Exact strong metric dimension of the Kneser graph on `4`-subsets of `Fin 10`:
$\beta_S(K_{10,4}) = 182$. -/
theorem strongMetricDim_kneserGraph_fin_ten_four :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 10) 4) = 182 := by
  refine eq_of_strongMetricDim_le_and_indep_bound (α := 28) (by omega) (by omega)
    (by decide) table1_upper_bounds.1 fun I hI ↦ ?_
  let ℱ : Finset (Finset (Fin 10)) := I.image Subtype.val
  have hcard : ℱ.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsz : (ℱ : Set (Finset (Fin 10))).Sized 4 := by
    rintro s hs
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hs
    exact A.2
  have hno1 : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → #(A ∩ B) ≠ 1 := by
    intro s hs t ht hne h1
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
    exact hI A hA B hB (fun h ↦ hne (congrArg Subtype.val h))
      (kneser104_dist_eq_diam_of_inter_one h1)
  have hdels := delsarte_card_bound (n := 10) (k := 4) (by omega) hsz w104 (μ₀ := 75)
    (by norm_num [w104])
    (fun A hA B hB hne ↦ by
      have hle : #(A ∩ B) ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (hsz hA)
      have hne4 : #(A ∩ B) ≠ 4 := fun h4 ↦ hne <| by
        have hAcard : #A ≤ #(A ∩ B) := by simp [h4, hsz hA]
        have hBcard : #B ≤ #(A ∩ B) := by simp [h4, hsz hB]
        have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hAcard
        have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hBcard
        exact h1.symm.trans h2
      have hne1 := hno1 A hA B hB hne
      rcases (show #(A ∩ B) = 0 ∨ #(A ∩ B) = 2 ∨ #(A ∩ B) = 3 by omega) with hs | hs | hs <;>
        · rw [hs]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w104]
          norm_num [Nat.choose])
    (by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w104]
      norm_num [Nat.choose])
    (fun i hi1 hik ↦ by
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl <;>
        · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w104]
          norm_num [Nat.choose])
  have hchoose : (Nat.choose 10 4 : ℝ) = 210 := by norm_num [Nat.choose]
  rw [hchoose, show w104 4 = 10 from rfl] at hdels
  have hle28 : (#ℱ : ℝ) ≤ 28 := by linarith
  rw [← hcard]
  exact_mod_cast hle28

end TenFour

/-! ### 3. Exact Strong Metric Dimension of `K_{12,5}` (`= 756`) -/

section TwelveFive

private lemma kneser125_dist_eq_diam_of_inter_one_or_two
    {A B : {s : Finset (Fin 12) // s.card = 5}}
    (h12 : (A.1 ∩ B.1).card = 1 ∨ (A.1 ∩ B.1).card = 2) :
    (SimpleGraph.kneserGraph (Fin 12) 5).dist A B =
      (SimpleGraph.kneserGraph (Fin 12) 5).diam := by
  have hdiam : (SimpleGraph.kneserGraph (Fin 12) 5).diam = 3 := by
    rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]
    norm_num
  rw [hdiam, dist_kneserGraph_eq_min_ceil (by omega) (by simp) A B, Fintype.card_fin]
  rcases h12 with h1 | h2
  · rw [h1]; norm_num [rat_ceil_half]
  · rw [h2]; norm_num [rat_ceil_three_halves]

/-- Exact strong metric dimension of the Kneser graph on `5`-subsets of `Fin 12`:
$\beta_S(K_{12,5}) = 756$. -/
theorem strongMetricDim_kneserGraph_fin_twelve_five :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 12) 5) = 756 := by
  refine eq_of_strongMetricDim_le_and_indep_bound (α := 36) (by omega) (by omega)
    (by decide) table1_upper_bounds.2.1 fun I hI ↦ ?_
  let ℱ : Finset (Finset (Fin 12)) := I.image Subtype.val
  have hcard : ℱ.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsz : (ℱ : Set (Finset (Fin 12))).Sized 5 := by
    rintro s hs; obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hs; exact A.2
  have hno12 : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∩ B) ≠ 1 ∧ #(A ∩ B) ≠ 2 := by
    intro s hs t ht
    by_cases hst : s = t
    · subst hst; rw [Finset.inter_self, hsz hs]; omega
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
      have hAB : A ≠ B := fun h ↦ hst (congrArg Subtype.val h)
      exact ⟨fun h1 ↦ hI A hA B hB hAB (kneser125_dist_eq_diam_of_inter_one_or_two (Or.inl h1)),
        fun h2 ↦ hI A hA B hB hAB (kneser125_dist_eq_diam_of_inter_one_or_two (Or.inr h2))⟩
  rw [← hcard]
  by_cases hdisj_ex : ∃ A ∈ ℱ, ∃ B ∈ ℱ, Disjoint A B
  · obtain ⟨A₀, hA₀, B₀, hB₀, hAB_disj⟩ := hdisj_ex
    let R : Finset (Fin 12) := Finset.univ \ (A₀ ∪ B₀)
    have hAB_card : #(A₀ ∪ B₀) = 10 := by
      rw [Finset.card_union_of_disjoint hAB_disj, hsz hA₀, hsz hB₀]
    have hR_card : #R = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hAB_card]
    have hAR_disj : Disjoint A₀ R :=
      Finset.disjoint_left.mpr fun x hxA hxR ↦
        (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ hxA)
    have hBR_disj : Disjoint B₀ R :=
      Finset.disjoint_left.mpr fun x hxB hxR ↦
        (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right _ hxB)
    have hAR_card : #(A₀ ∪ R) = 7 := by
      rw [Finset.card_union_of_disjoint hAR_disj, hsz hA₀, hR_card]
    have hBR_card : #(B₀ ∪ R) = 7 := by
      rw [Finset.card_union_of_disjoint hBR_disj, hsz hB₀, hR_card]
    have hpart : ∀ x : Fin 12, x ∈ A₀ ∨ x ∈ B₀ ∨ x ∈ R := fun x ↦ by
      by_cases hxA : x ∈ A₀
      · exact Or.inl hxA
      · by_cases hxB : x ∈ B₀
        · exact Or.inr (Or.inl hxB)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
            by simp [hxA, hxB]⟩))
    have hsub_or : ∀ C ∈ ℱ, C ⊆ A₀ ∪ R ∨ C ⊆ B₀ ∪ R := by
      intro C hC
      have hCA := hno12 C hC A₀ hA₀
      have hCB := hno12 C hC B₀ hB₀
      have hdj1 : Disjoint (C ∩ A₀) (C ∩ B₀) :=
        hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hdj2 : Disjoint ((C ∩ A₀) ∪ (C ∩ B₀)) (C ∩ R) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rcases Finset.mem_union.mp hx1 with h1 | h1
          · exact Finset.disjoint_left.mp hAR_disj (Finset.mem_inter.mp h1).2
              (Finset.mem_inter.mp hx2).2
          · exact Finset.disjoint_left.mp hBR_disj (Finset.mem_inter.mp h1).2
              (Finset.mem_inter.mp hx2).2
      have hC_eq : C = ((C ∩ A₀) ∪ (C ∩ B₀)) ∪ (C ∩ R) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx ↦ by
          rcases hpart x with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
          · exact Or.inr ⟨hx, h3⟩,
          by rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx⟩
      have hsum : #(C ∩ A₀) + #(C ∩ B₀) + #(C ∩ R) = 5 := by
        have hc := congrArg Finset.card hC_eq
        rw [hsz hC, Finset.card_union_of_disjoint hdj2,
          Finset.card_union_of_disjoint hdj1] at hc
        omega
      have hCR_le : #(C ∩ R) ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq hR_card
      have h0 : #(C ∩ B₀) = 0 ∨ #(C ∩ A₀) = 0 := by omega
      rcases h0 with hB0 | hA0
      · left
        intro x hxC
        rcases hpart x with hxA | hxB | hxR
        · exact Finset.mem_union_left _ hxA
        · exfalso
          have : 0 < #(C ∩ B₀) := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxC, hxB⟩⟩
          omega
        · exact Finset.mem_union_right _ hxR
      · right
        intro x hxC
        rcases hpart x with hxA | hxB | hxR
        · exfalso
          have : 0 < #(C ∩ A₀) := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxC, hxA⟩⟩
          omega
        · exact Finset.mem_union_left _ hxB
        · exact Finset.mem_union_right _ hxR
    let ℱA := ℱ.filter (· ⊆ A₀ ∪ R)
    let ℱB := ℱ.filter (· ⊆ B₀ ∪ R)
    have hℱ_sub : ℱ ⊆ ℱA ∪ ℱB := fun C hC ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact (hsub_or C hC).imp (fun h ↦ ⟨hC, h⟩) (fun h ↦ ⟨hC, h⟩)
    have hcross_disj : ∀ C ∈ ℱA, ∀ D ∈ ℱB, Disjoint C D := by
      intro C hC D hD
      obtain ⟨hCℱ, hCsub⟩ := Finset.mem_filter.mp hC
      obtain ⟨hDℱ, hDsub⟩ := Finset.mem_filter.mp hD
      have hCD_sub : C ∩ D ⊆ R := fun x hx ↦ by
        rcases Finset.mem_union.mp (hCsub (Finset.mem_inter.mp hx).1) with hxA | hxR
        · rcases Finset.mem_union.mp (hDsub (Finset.mem_inter.mp hx).2) with hxB | hxR
          · exact (Finset.disjoint_left.mp hAB_disj hxA hxB).elim
          · exact hxR
        · exact hxR
      have hCD_le : #(C ∩ D) ≤ 2 := (Finset.card_le_card hCD_sub).trans_eq hR_card
      have hCD_no := hno12 C hCℱ D hDℱ
      exact Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp (by omega : #(C ∩ D) = 0))
    by_cases hR_ex : ∃ D ∈ ℱB, (D ∩ R).Nonempty
    · obtain ⟨D, hD, r₀, hr₀⟩ := hR_ex
      obtain ⟨hr₀D, hr₀R⟩ := Finset.mem_inter.mp hr₀
      have hℱA_sub : ℱA ⊆ ((A₀ ∪ R).erase r₀).powersetCard 5 := fun C hC ↦ by
        obtain ⟨hCℱ, hCsub⟩ := Finset.mem_filter.mp hC
        have hr₀_not : r₀ ∉ C := fun h ↦ Finset.disjoint_left.mp (hcross_disj C hC D hD) h hr₀D
        exact Finset.mem_powersetCard.mpr
          ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxr ↦ hr₀_not (hxr ▸ hx), hCsub hx⟩, hsz hCℱ⟩
      have hℱB_sub : ℱB ⊆ (B₀ ∪ R).powersetCard 5 := fun C hC ↦
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hC).2, hsz (Finset.mem_filter.mp hC).1⟩
      have hA_le : #ℱA ≤ 6 := by
        calc #ℱA ≤ #(((A₀ ∪ R).erase r₀).powersetCard 5) := Finset.card_le_card hℱA_sub
          _ = ((A₀ ∪ R).erase r₀).card.choose 5 := Finset.card_powersetCard _ _
          _ = 6 := by
            rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hr₀R), hAR_card]; decide
      have hB_le : #ℱB ≤ 21 := by
        calc #ℱB ≤ #((B₀ ∪ R).powersetCard 5) := Finset.card_le_card hℱB_sub
          _ = (B₀ ∪ R).card.choose 5 := Finset.card_powersetCard _ _
          _ = 21 := by rw [hBR_card]; decide
      calc #ℱ ≤ #(ℱA ∪ ℱB) := Finset.card_le_card hℱ_sub
        _ ≤ #ℱA + #ℱB := Finset.card_union_le _ _
        _ ≤ 36 := by omega
    · push Not at hR_ex
      have hℱA_sub : ℱA ⊆ (A₀ ∪ R).powersetCard 5 := fun C hC ↦
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hC).2, hsz (Finset.mem_filter.mp hC).1⟩
      have hℱB_sub : ℱB ⊆ B₀.powersetCard 5 := fun D hD ↦ by
        obtain ⟨hDℱ, hDsub⟩ := Finset.mem_filter.mp hD
        have hempty : D ∩ R = ∅ := hR_ex D hD
        refine Finset.mem_powersetCard.mpr ⟨fun x hxD ↦ ?_, hsz hDℱ⟩
        rcases Finset.mem_union.mp (hDsub hxD) with hxB | hxR
        · exact hxB
        · exfalso
          have : x ∈ (∅ : Finset (Fin 12)) := hempty ▸ Finset.mem_inter.mpr ⟨hxD, hxR⟩
          exact Finset.notMem_empty x this
      have hA_le : #ℱA ≤ 21 := by
        calc #ℱA ≤ #((A₀ ∪ R).powersetCard 5) := Finset.card_le_card hℱA_sub
          _ = (A₀ ∪ R).card.choose 5 := Finset.card_powersetCard _ _
          _ = 21 := by rw [hAR_card]; decide
      have hB_le : #ℱB ≤ 1 := by
        calc #ℱB ≤ #(B₀.powersetCard 5) := Finset.card_le_card hℱB_sub
          _ = B₀.card.choose 5 := Finset.card_powersetCard _ _
          _ = 1 := by rw [hsz hB₀]; decide
      calc #ℱ ≤ #(ℱA ∪ ℱB) := Finset.card_le_card hℱ_sub
        _ ≤ #ℱA + #ℱB := Finset.card_union_le _ _
        _ ≤ 36 := by omega
  · push Not at hdisj_ex
    have hint : (ℱ : Set (Finset (Fin 12))).IsTIntersecting 3 := by
      intro A hA B hB
      have h0 : #(A ∩ B) ≠ 0 := fun h ↦
        hdisj_ex A hA B hB (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h))
      have h12 := hno12 A hA B hB
      omega
    have hle := Finset.card_le_choose_sub_of_sized_isTIntersecting (t := 3) (k := 5)
      (by omega) (by simp) hsz hint
    exact hle.trans_eq (by decide)

end TwelveFive

end Papers.arxiv_2605_06837
