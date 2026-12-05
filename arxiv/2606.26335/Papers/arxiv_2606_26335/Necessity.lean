module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26335.FeasibleSeq

import Mathlib.Tactic.Linarith

/-!
# Necessity of the Completion Conditions and Transpose Symmetry

Formalizes transpose symmetry of rectangular/square arrays and saturation counters, the algebraic
equivalence between the two forms of equation (2), and Section 2.2 necessity of Theorem 1.3
(`main2_necessity`): every `n × n` equitable `ρ`-Latin square extending an `r × s` array `M`
produces a feasible sequence `(a, b)` satisfying equations (1) and (2) (without assuming `M`
satisfies the lower bounds, so necessity holds under both the intended and literal rectangle
definitions).

## Source correspondence

Corresponds to Section 2.2 (`arXiv_Embedding_Equitable_Rectangles.tex:263-358`) and equations
(1)–(2) (`arXiv_Embedding_Equitable_Rectangles.tex:210-219`) of `arXiv:2606.26335`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

section TransposeSymmetry

/-- Transpose of an `r × s` array `M`. -/
def arrayTranspose {r s k : ℕ} (M : Fin r → Fin s → Fin k) : Fin s → Fin r → Fin k :=
  fun j i ↦ M i j

lemma arrayTranspose_def {r s k : ℕ} (M : Fin r → Fin s → Fin k) :
    arrayTranspose M = fun j i ↦ M i j := (rfl)

@[simp]
lemma arrayTranspose_apply {r s k : ℕ} (M : Fin r → Fin s → Fin k) (j : Fin s) (i : Fin r) :
    arrayTranspose M j i = M i j := (rfl)

@[simp]
lemma arrayTranspose_transpose {r s k : ℕ} (M : Fin r → Fin s → Fin k) :
    arrayTranspose (arrayTranspose M) = M := by
  funext i j
  simp [arrayTranspose_apply]

@[simp]
theorem rowCount_arrayTranspose {r s k : ℕ} (M : Fin r → Fin s → Fin k) (j : Fin s) (ℓ : Fin k) :
    rowCount (arrayTranspose M) j ℓ = colCount M j ℓ := by
  rw [rowCount_def, colCount_def]
  simp_rw [arrayTranspose_apply]

@[simp]
theorem colCount_arrayTranspose {r s k : ℕ} (M : Fin r → Fin s → Fin k) (i : Fin r) (ℓ : Fin k) :
    colCount (arrayTranspose M) i ℓ = rowCount M i ℓ := by
  rw [colCount_def, rowCount_def]
  simp_rw [arrayTranspose_apply]

@[simp]
theorem totalCount_arrayTranspose {r s k : ℕ} (M : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    totalCount (arrayTranspose M) ℓ = totalCount M ℓ := by
  rw [totalCount_eq_sum_rowCount, totalCount_eq_sum_colCount]
  exact Finset.sum_congr rfl fun j _ ↦ rowCount_arrayTranspose M j ℓ

@[simp]
theorem etaRow_arrayTranspose {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) (ℓ : Fin k) :
    etaRow n ρ (arrayTranspose M) J ℓ = etaCol n ρ M J ℓ := by
  simp only [etaRow_def, etaCol_def, rowCount_arrayTranspose]

@[simp]
theorem etaCol_arrayTranspose {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (ℓ : Fin k) :
    etaCol n ρ (arrayTranspose M) I ℓ = etaRow n ρ M I ℓ := by
  simp only [etaCol_def, etaRow_def, colCount_arrayTranspose]

theorem isStandingParams_swap {r s n k : ℕ} {ρ : Fin k → ℕ} :
    IsStandingParams s r n k ρ ↔ IsStandingParams r s n k ρ := by
  simp only [isStandingParams_iff, min_comm, max_comm]
  tauto

theorem isEquitableRhoLatinRect_arrayTranspose_iff {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) :
    IsEquitableRhoLatinRect n ρ (arrayTranspose M) ↔ IsEquitableRhoLatinRect n ρ M := by
  simp only [isEquitableRhoLatinRect_iff, rowCount_arrayTranspose, colCount_arrayTranspose,
    totalCount_arrayTranspose]
  tauto

theorem isEquitableRhoLatinSquare_arrayTranspose_iff {k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (N : Fin n → Fin n → Fin k) :
    IsEquitableRhoLatinSquare n ρ (arrayTranspose N) ↔ IsEquitableRhoLatinSquare n ρ N := by
  simp only [isEquitableRhoLatinSquare_iff, rowCount_arrayTranspose, colCount_arrayTranspose,
    totalCount_arrayTranspose]
  tauto

theorem extendsRect_arrayTranspose_iff {r s n k : ℕ} {hr : r ≤ n} {hs : s ≤ n}
    {M : Fin r → Fin s → Fin k} {N : Fin n → Fin n → Fin k} :
    ExtendsRect hs hr (arrayTranspose M) (arrayTranspose N) ↔ ExtendsRect hr hs M N := by
  simp only [extendsRect_iff, arrayTranspose_apply]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

theorem isFeasibleSeq_arrayTranspose_iff {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} {a b : Fin k → ℕ} :
    IsFeasibleSeq n ρ (arrayTranspose M) b a ↔ IsFeasibleSeq n ρ M a b := by
  simp only [isFeasibleSeq_iff, etaRow_arrayTranspose, etaCol_arrayTranspose,
    totalCount_arrayTranspose]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h2, h1, h4, h3, fun ℓ ↦ ?_, h7, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h2, h1, h4, h3, fun ℓ ↦ ?_, h7, h6⟩⟩
  · have := h5 ℓ; linarith
  · have := h5 ℓ; linarith

end TransposeSymmetry

section ConditionEquivalence

/-- Algebraic equivalence between the `n |Z| ≥ ∑ (|Z| ⌈ρ_ℓ/n⌉ - min{f_t(ℓ), η_Z(ℓ)})` form of
equation (2) (`arXiv_Embedding_Equitable_Rectangles.tex:215-218`) and the
`|Z| (∑ ⌈ρ_ℓ/n⌉ - n) ≤ ∑ min{f_t(ℓ), η_Z(ℓ)}` form
(`arXiv_Embedding_Equitable_Rectangles.tex:336-343`). -/
theorem ncond2_row_iff {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) (I : Finset (Fin r)) :
    ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤
        (n : ℤ) * I.card ↔
      (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
  constructor <;> intro h <;> linarith

/-- Column analogue of `ncond2_row_iff`. -/
theorem ncond2_col_iff {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) (J : Finset (Fin s)) :
    ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤
        (n : ℤ) * J.card ↔
      (J.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) ≤
        ∑ ℓ : Fin k, min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ) := by
  simpa only [etaRow_arrayTranspose] using ncond2_row_iff n ρ (arrayTranspose M) b J

end ConditionEquivalence

section NecessityProofs

/-- Number `a_ℓ` of `ℓ`-saturated rows among the last `n - r` rows of `N` for free `ℓ`, and `0`
for forced `ℓ` (`arXiv_Embedding_Equitable_Rectangles.tex:280`). -/
def satTailRowCount {k : ℕ} (n r : ℕ) (ρ : Fin k → ℕ) (N : Fin n → Fin n → Fin k)
    (ℓ : Fin k) : ℕ :=
  if n ∣ ρ ℓ then 0
  else ((Finset.univ : Finset (Fin n)).filter fun i ↦
    r ≤ i.1 ∧ (rowCount N i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉).card

lemma satTailRowCount_def {k : ℕ} (n r : ℕ) (ρ : Fin k → ℕ) (N : Fin n → Fin n → Fin k)
    (ℓ : Fin k) :
    satTailRowCount n r ρ N ℓ =
      if n ∣ ρ ℓ then 0
      else ((Finset.univ : Finset (Fin n)).filter fun i ↦
        r ≤ i.1 ∧ (rowCount N i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉).card := (rfl)

private lemma card_fin_filter_ge {n r : ℕ} (hr : r ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦ r ≤ i.1).card = n - r := by
  rw [← Finset.card_fin (n - r)]
  refine Finset.card_bij
    (fun i hi ↦ (⟨i.1 - r, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - r)))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_filter] at hi₁ hi₂
    have hv : i₁.1 - r = i₂.1 - r := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro t _
    refine ⟨⟨r + t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
      Fin.ext (by simp)⟩

private lemma rowCount_eq_ceil_of_dvd {k n : ℕ} {ρ : Fin k → ℕ} {N : Fin n → Fin n → Fin k}
    (hN : IsEquitableRhoLatinSquare n ρ N) (i : Fin n) {ℓ : Fin k} (hd : n ∣ ρ ℓ) :
    (rowCount N i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ := by
  have hlo := hN.floor_le_rowCount i ℓ
  have hhi := hN.rowCount_le_ceil i ℓ
  have hce := ceil_rat_div_eq_floor_of_dvd hN.n_pos hd
  omega

private lemma sum_tail_rowCount {k n r : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (hN : IsEquitableRhoLatinSquare n ρ N) (ℓ : Fin k) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1), (rowCount N i ℓ : ℤ)) =
      ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ + satTailRowCount n r ρ N ℓ := by
  let T := (Finset.univ : Finset (Fin n)).filter fun i ↦ r ≤ i.1
  have hTcard : T.card = n - r := card_fin_filter_ge hr
  have hsub : ((n : ℤ) - r) = (T.card : ℤ) := by rw [hTcard]; omega
  rw [hsub]
  by_cases hd : n ∣ ρ ℓ
  · have hce := ceil_rat_div_eq_floor_of_dvd hN.n_pos hd
    simp only [satTailRowCount_def, hd, ↓reduceIte, Nat.cast_zero, add_zero]
    calc
      ∑ i ∈ T, (rowCount N i ℓ : ℤ) = ∑ _ ∈ T, ⌊(ρ ℓ : ℚ) / n⌋ :=
        Finset.sum_congr rfl fun i _ ↦ (rowCount_eq_ceil_of_dvd hN i hd).trans hce
      _ = (T.card : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ := by simp
  · have hce := ceil_rat_div_eq_floor_add_one_of_not_dvd hN.n_pos hd
    have hsat : ((Finset.univ : Finset (Fin n)).filter fun i ↦
          r ≤ i.1 ∧ (rowCount N i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉) =
        T.filter fun i ↦ (rowCount N i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ := by
      ext i; simp [T]
    rw [satTailRowCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd, hsat]
    have hpt : ∀ i ∈ T, (rowCount N i ℓ : ℤ) =
        ⌊(ρ ℓ : ℚ) / n⌋ + if (rowCount N i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ then 1 else 0 := by
      intro i _
      have hlo := hN.floor_le_rowCount i ℓ
      have hhi := hN.rowCount_le_ceil i ℓ
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_filter, Nat.cast_sum]
    simp

private lemma sum_fin_eq_head_add_tail {M₀ : Type*} [AddCommMonoid M₀] {r n : ℕ} (hr : r ≤ n)
    (g : Fin n → M₀) :
    ∑ i : Fin n, g i =
      (∑ i : Fin r, g (Fin.castLE hr i)) +
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1), g i := by
  have hsplit : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < r) ∪
        (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1) := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun _ ↦ lt_or_ge i.1 r, fun _ ↦ trivial⟩
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < r)
      (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; omega
  have hhead : ∑ i : Fin r, g (Fin.castLE hr i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), g i :=
    Finset.sum_bij (fun (i : Fin r) _ ↦ Fin.castLE hr i)
      (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun i hi ↦ ⟨⟨i.1, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  conv_lhs => rw [hsplit, Finset.sum_union hdisj, ← hhead]

private lemma totalCount_sub_eq_sum_tail_rows {r s k n : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k} {N : Fin n → Fin n → Fin k}
    (hExt : ExtendsRect hr hs M N) (hN : IsEquitableRhoLatinSquare n ρ N) (ℓ : Fin k) :
    (totalCount M ℓ : ℤ) +
        ((∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1), (rowCount N i ℓ : ℤ)) +
          ∑ i ∈ (Finset.univ : Finset (Fin r)),
            (((Finset.univ : Finset (Fin n)).filter fun j ↦
              s ≤ j.1 ∧ N (Fin.castLE hr i) j = ℓ).card : ℤ)) =
      ρ ℓ := by
  rw [← hN.totalCount_eq ℓ]
  have hpart_i :
      (totalCount N ℓ : ℤ) =
        (∑ i : Fin r, (rowCount N (Fin.castLE hr i) ℓ : ℤ)) +
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1), (rowCount N i ℓ : ℤ) := by
    rw [totalCount_eq_sum_rowCount, Nat.cast_sum,
      sum_fin_eq_head_add_tail hr (fun i ↦ (rowCount N i ℓ : ℤ))]
  have hpart_j : ∀ i : Fin r,
      (rowCount N (Fin.castLE hr i) ℓ : ℤ) =
        (rowCount M i ℓ : ℤ) +
          (((Finset.univ : Finset (Fin n)).filter fun j ↦
            s ≤ j.1 ∧ N (Fin.castLE hr i) j = ℓ).card : ℤ) := by
    intro i
    rw [rowCount_def, rowCount_def]
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ N (Fin.castLE hr i) j = ℓ) =
        (Finset.univ.filter fun j : Fin n ↦ j.1 < s ∧ N (Fin.castLE hr i) j = ℓ) ∪
          (Finset.univ.filter fun j : Fin n ↦ s ≤ j.1 ∧ N (Fin.castLE hr i) j = ℓ) := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin n ↦ j.1 < s ∧ N (Fin.castLE hr i) j = ℓ)
        (Finset.univ.filter fun j : Fin n ↦ s ≤ j.1 ∧ N (Fin.castLE hr i) j = ℓ) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_filter] at h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    congr 1
    have hcard : (Finset.univ.filter fun j : Fin s ↦ M i j = ℓ).card =
        (Finset.univ.filter fun j : Fin n ↦ j.1 < s ∧ N (Fin.castLE hr i) j = ℓ).card := by
      refine Finset.card_bij (fun (j : Fin s) _ ↦ Fin.castLE hs j) ?_ ?_ ?_
      · intro j hj
        rw [mem_filter] at hj ⊢
        exact ⟨mem_univ _, j.2, (extendsRect_iff.mp hExt i j).trans hj.2⟩
      · intro _ _ _ _ h; exact Fin.castLE_injective hs h
      · intro j hj
        rw [mem_filter] at hj
        refine ⟨⟨j.1, hj.2.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        exact (extendsRect_iff.mp hExt i ⟨j.1, hj.2.1⟩).symm.trans hj.2.2
    rw [hcard]
  rw [hpart_i]
  simp_rw [hpart_j, Finset.sum_add_distrib]
  rw [totalCount_eq_sum_rowCount, Nat.cast_sum]
  ring

private lemma rowCount_le_castLE {r s k n : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {M : Fin r → Fin s → Fin k} {N : Fin n → Fin n → Fin k}
    (hExt : ExtendsRect hr hs M N) (i : Fin r) (ℓ : Fin k) :
    rowCount M i ℓ ≤ rowCount N (Fin.castLE hr i) ℓ := by
  rw [rowCount_def, rowCount_def]
  refine Finset.card_le_card_of_injOn (Fin.castLE hs) ?_ (Fin.castLE_injective hs).injOn
  intro j hj
  rw [mem_coe, mem_filter] at hj ⊢
  exact ⟨mem_univ _, (extendsRect_iff.mp hExt i j).trans hj.2⟩

private lemma tail_row_eq_sub_head {k n r : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (hN : IsEquitableRhoLatinSquare n ρ N) (ℓ : Fin k) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1), (rowCount N i ℓ : ℤ)) =
      (ρ ℓ : ℤ) - ∑ i : Fin r, (rowCount N (Fin.castLE hr i) ℓ : ℤ) := by
  rw [← hN.totalCount_eq ℓ, totalCount_eq_sum_rowCount, Nat.cast_sum,
    sum_fin_eq_head_add_tail hr (fun i ↦ (rowCount N i ℓ : ℤ))]
  ring

private lemma head_unsat_props {r s k n : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {M : Fin r → Fin s → Fin k} {N : Fin n → Fin n → Fin k}
    (hExt : ExtendsRect hr hs M N) {ρ : Fin k → ℕ} (hN : IsEquitableRhoLatinSquare n ρ N) :
    let a := satTailRowCount n r ρ N
    (∀ ℓ : Fin k,
      ((Finset.univ : Finset (Fin r)).filter fun i ↦
        (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card =
        fSeq r n ρ a ℓ) ∧
    (∀ (I : Finset (Fin r)) (ℓ : Fin k),
      ((I.filter fun i ↦ (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card : ℤ) ≤
        min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ∧
    (∀ I : Finset (Fin r),
      (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) =
        ∑ ℓ : Fin k,
          ((I.filter fun i ↦
            (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card : ℤ)) := by
  intro a
  have hpt : ∀ (i : Fin r) (ℓ : Fin k),
      (rowCount N (Fin.castLE hr i) ℓ : ℤ) =
        ⌈(ρ ℓ : ℚ) / n⌉ -
          if (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉ then 1 else 0 := by
    intro i ℓ
    by_cases hd : n ∣ ρ ℓ
    · have hrc := rowCount_eq_ceil_of_dvd hN (Fin.castLE hr i) hd
      simp [hrc]
    · have hce := ceil_rat_div_eq_floor_add_one_of_not_dvd hN.n_pos hd
      have hlo := hN.floor_le_rowCount (Fin.castLE hr i) ℓ
      have hhi := hN.rowCount_le_ceil (Fin.castLE hr i) ℓ
      split_ifs <;> omega
  have hhead : ∀ ℓ : Fin k,
      ((Finset.univ : Finset (Fin r)).filter fun i ↦
        (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card =
        fSeq r n ρ a ℓ := by
    intro ℓ
    have hsum : ∑ i : Fin r, (rowCount N (Fin.castLE hr i) ℓ : ℤ) =
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
          ((Finset.univ : Finset (Fin r)).filter fun i ↦
            (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card := by
      calc
        ∑ i : Fin r, (rowCount N (Fin.castLE hr i) ℓ : ℤ)
            = ∑ i : Fin r, (⌈(ρ ℓ : ℚ) / n⌉ -
                if (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉ then 1 else 0) :=
              Finset.sum_congr rfl fun i _ ↦ hpt i ℓ
        _ = (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
              ((Finset.univ : Finset (Fin r)).filter fun i ↦
                (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                Finset.card_filter, Nat.cast_sum]
              simp
    have htail := sum_tail_rowCount hr hN ℓ
    have hsub := tail_row_eq_sub_head hr hN ℓ
    rw [fSeq_def]
    change _ = (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ + ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ - (ρ ℓ : ℤ) + a ℓ
    dsimp only [a]
    linarith
  refine ⟨hhead, fun I ℓ ↦ le_min ?_ ?_, fun I ↦ ?_⟩
  · rw [← hhead ℓ]
    exact Int.ofNat_le.mpr
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
  · by_cases hd : n ∣ ρ ℓ
    · rw [etaRow_of_dvd _ _ _ _ hd]
      have hempty : I.filter (fun i ↦ (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉) =
          ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        rw [rowCount_eq_ceil_of_dvd hN (Fin.castLE hr i) hd]
        exact lt_irrefl _
      rw [hempty, Finset.card_empty]
    · rw [etaRow_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
      refine Int.ofNat_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
      rw [mem_filter] at hi ⊢
      have hle : (rowCount M i ℓ : ℤ) ≤ rowCount N (Fin.castLE hr i) ℓ :=
        Int.ofNat_le.mpr (rowCount_le_castLE hr hs hExt i ℓ)
      exact ⟨hi.1, lt_of_le_of_lt hle hi.2⟩
  · have hrow_n : ∀ i : Fin r,
        ∑ ℓ : Fin k, (rowCount N (Fin.castLE hr i) ℓ : ℤ) = n := fun i ↦ by
      rw [← Nat.cast_sum, sum_rowCount_eq]
    calc
      (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n)
          = ∑ _i ∈ I, (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ I, ∑ ℓ : Fin k, (⌈(ρ ℓ : ℚ) / n⌉ - (rowCount N (Fin.castLE hr i) ℓ : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_sub_distrib, hrow_n i]
      _ = ∑ ℓ : Fin k, ∑ i ∈ I, (⌈(ρ ℓ : ℚ) / n⌉ - (rowCount N (Fin.castLE hr i) ℓ : ℤ)) :=
          Finset.sum_comm
      _ = ∑ ℓ : Fin k,
            ((I.filter fun i ↦
              (rowCount N (Fin.castLE hr i) ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card : ℤ) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          have := hpt i ℓ
          split_ifs <;> omega

/-- **Necessity of Theorem 1.3** (`arXiv_Embedding_Equitable_Rectangles.tex:263-358`):
if an `r × s` array `M` extends to an `n × n` equitable `ρ`-Latin square `N`, then
`(a, b) := (satTailRowCount n r ρ N, satTailRowCount n s ρ (arrayTranspose N))` is a feasible
sequence satisfying equations (1) and (2) for both rows and columns.
Notice this holds without assuming `IsEquitableRhoLatinRect n ρ M` (nor `1 ≤ r, s`). -/
theorem main2_necessity {r s k n : ℕ} (hr : r ≤ n) (hs : s ≤ n) {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) {M : Fin r → Fin s → Fin k} {N : Fin n → Fin n → Fin k}
    (hExt : ExtendsRect hr hs M N) (hN : IsEquitableRhoLatinSquare n ρ N) :
    ∃ a b : Fin k → ℕ, IsFeasibleSeq n ρ M a b ∧
      (∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ) ∧
      (∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ) ∧
      (∀ I : Finset (Fin r),
        ∑ ℓ : Fin k,
            ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤
          (n : ℤ) * I.card) ∧
      (∀ J : Finset (Fin s),
        ∑ ℓ : Fin k,
            ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤
          (n : ℤ) * J.card) := by
  let a := satTailRowCount n r ρ N
  let b := satTailRowCount n s ρ (arrayTranspose N)
  have hNT : IsEquitableRhoLatinSquare n ρ (arrayTranspose N) :=
    (isEquitableRhoLatinSquare_arrayTranspose_iff n ρ N).mpr hN
  have hExtT : ExtendsRect hs hr (arrayTranspose M) (arrayTranspose N) :=
    extendsRect_arrayTranspose_iff.mpr hExt
  obtain ⟨hheadR, hminR, hsumR⟩ := head_unsat_props hr hs hExt hN
  obtain ⟨hheadC, hminC, hsumC⟩ := head_unsat_props hs hr hExtT hNT
  have hsat_a_le : ∀ ℓ : Fin k,
      (a ℓ : ℤ) ≤ ((n : ℤ) - r) * (⌈(ρ ℓ : ℚ) / n⌉ - ⌊(ρ ℓ : ℚ) / n⌋) := by
    intro ℓ
    by_cases hd : n ∣ ρ ℓ
    · rw [ceil_rat_div_eq_floor_of_dvd hp.n_pos hd, sub_self, mul_zero]
      dsimp only [a]
      rw [satTailRowCount_def]
      split_ifs
      exact le_rfl
    · rw [ceil_rat_div_eq_floor_add_one_of_not_dvd hp.n_pos hd, add_sub_cancel_left, mul_one]
      have hcard_le : (a ℓ : ℤ) ≤ ((n - r : ℕ) : ℤ) := by
        dsimp only [a]
        rw [satTailRowCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd, ← card_fin_filter_ge hr]
        exact Int.ofNat_le.mpr (Finset.card_le_card fun i hi ↦
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩)
      omega
  have hsat_b_le : ∀ ℓ : Fin k,
      (b ℓ : ℤ) ≤ ((n : ℤ) - s) * (⌈(ρ ℓ : ℚ) / n⌉ - ⌊(ρ ℓ : ℚ) / n⌋) := by
    intro ℓ
    by_cases hd : n ∣ ρ ℓ
    · rw [ceil_rat_div_eq_floor_of_dvd hp.n_pos hd, sub_self, mul_zero]
      dsimp only [b]
      rw [satTailRowCount_def]
      split_ifs
      exact le_rfl
    · rw [ceil_rat_div_eq_floor_add_one_of_not_dvd hp.n_pos hd, add_sub_cancel_left, mul_one]
      have hcard_le : (b ℓ : ℤ) ≤ ((n - s : ℕ) : ℤ) := by
        dsimp only [b]
        rw [satTailRowCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd, ← card_fin_filter_ge hs]
        exact Int.ofNat_le.mpr (Finset.card_le_card fun i hi ↦
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩)
      omega
  have ha_lo : ∀ ℓ : Fin k,
      (ρ ℓ : ℤ) - (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (a ℓ : ℤ) := by
    intro ℓ
    have h0 : (0 : ℤ) ≤ fSeq r n ρ a ℓ := by
      rw [← hheadR ℓ]
      exact Int.natCast_nonneg _
    rw [fSeq_def] at h0
    linarith
  have hb_lo : ∀ ℓ : Fin k,
      (ρ ℓ : ℤ) - (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (b ℓ : ℤ) := by
    intro ℓ
    have h0 : (0 : ℤ) ≤ fSeq s n ρ b ℓ := by
      rw [← hheadC ℓ]
      exact Int.natCast_nonneg _
    rw [fSeq_def] at h0
    linarith
  have ha_hi : ∀ ℓ : Fin k,
      (a ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ) -
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ := by
    intro ℓ
    have hm1 := hsat_a_le ℓ
    have hm2 := (hminR Finset.univ ℓ).trans (min_le_right _ _)
    rw [hheadR ℓ] at hm2
    have h1 : (a ℓ : ℤ) ≤ (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ := by linarith
    have h2 : (a ℓ : ℤ) ≤ (ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ -
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ := by
      rw [fSeq_def] at hm2
      dsimp only [a]
      linarith
    have hmin : min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ) -
        (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ =
        min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
            ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋)
          ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ - (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
            ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋) := by omega
    rw [hmin]
    exact le_min h1 h2
  have hb_hi : ∀ ℓ : Fin k,
      (b ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ) -
        (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ := by
    intro ℓ
    have hm1 := hsat_b_le ℓ
    have hm2 := (hminC Finset.univ ℓ).trans (min_le_right _ _)
    rw [hheadC ℓ] at hm2
    simp only [etaRow_arrayTranspose] at hm2
    have h1 : (b ℓ : ℤ) ≤ (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ := by linarith
    have h2 : (b ℓ : ℤ) ≤ (ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ -
        (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ := by
      rw [fSeq_def] at hm2
      dsimp only [b]
      linarith
    have hmin : min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ) -
        (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ =
        min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
            ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋)
          ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ - (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
            ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋) := by omega
    rw [hmin]
    exact le_min h1 h2
  have h_sum_a : ∑ ℓ : Fin k, (a ℓ : ℤ) =
      ((n : ℤ) - r) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋) := by
    have hsum_rows :
        ∑ ℓ : Fin k, ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1),
          (rowCount N i ℓ : ℤ) = ((n : ℤ) - r) * n := by
      rw [Finset.sum_comm]
      calc
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1),
            ∑ ℓ : Fin k, (rowCount N i ℓ : ℤ)
            = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1), (n : ℤ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Nat.cast_sum, sum_rowCount_eq]
        _ = ((n - r : ℕ) : ℤ) * n := by
              rw [Finset.sum_const, card_fin_filter_ge hr, nsmul_eq_mul]
        _ = ((n : ℤ) - r) * n := by congr 1; omega
    simp_rw [sum_tail_rowCount hr hN, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_rows
    linarith
  have h_sum_b : ∑ ℓ : Fin k, (b ℓ : ℤ) =
      ((n : ℤ) - s) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋) := by
    have hsum_cols :
        ∑ ℓ : Fin k, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ s ≤ j.1),
          (rowCount (arrayTranspose N) j ℓ : ℤ) = ((n : ℤ) - s) * n := by
      rw [Finset.sum_comm]
      calc
        ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ s ≤ j.1),
            ∑ ℓ : Fin k, (rowCount (arrayTranspose N) j ℓ : ℤ)
            = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ s ≤ j.1), (n : ℤ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Nat.cast_sum, sum_rowCount_eq]
        _ = ((n - s : ℕ) : ℤ) * n := by
              rw [Finset.sum_const, card_fin_filter_ge hs, nsmul_eq_mul]
        _ = ((n : ℤ) - s) * n := by congr 1; omega
    simp_rw [sum_tail_rowCount hs hNT, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_cols
    linarith
  have hMainR : ∀ ℓ : Fin k,
      ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ := by
    intro ℓ
    have hpart := totalCount_sub_eq_sum_tail_rows hr hs hExt hN ℓ
    have htail := sum_tail_rowCount hr hN ℓ
    have ha_nn : (0 : ℤ) ≤ a ℓ := Int.natCast_nonneg _
    have hc_nn : (0 : ℤ) ≤ ∑ i : Fin r,
        (((Finset.univ : Finset (Fin n)).filter fun j ↦
          s ≤ j.1 ∧ N (Fin.castLE hr i) j = ℓ).card : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    linarith
  have hMainC : ∀ ℓ : Fin k,
      ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ := by
    intro ℓ
    have hpart := totalCount_sub_eq_sum_tail_rows hs hr hExtT hNT ℓ
    have htail := sum_tail_rowCount hs hNT ℓ
    have hb_nn : (0 : ℤ) ≤ b ℓ := Int.natCast_nonneg _
    have hr_nn : (0 : ℤ) ≤ ∑ j : Fin s,
        (((Finset.univ : Finset (Fin n)).filter fun i ↦
          r ≤ i.1 ∧ arrayTranspose N (Fin.castLE hs j) i = ℓ).card : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    rw [totalCount_arrayTranspose] at hpart
    linarith
  have hab_sum : ∀ ℓ : Fin k,
      (ρ ℓ : ℤ) - totalCount M ℓ - (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤
        (a ℓ : ℤ) + b ℓ := by
    intro ℓ
    have hpart := totalCount_sub_eq_sum_tail_rows hr hs hExt hN ℓ
    have htailR := sum_tail_rowCount hr hN ℓ
    have htailC := sum_tail_rowCount hs hNT ℓ
    have hle : (∑ i : Fin r,
        (((Finset.univ : Finset (Fin n)).filter fun j ↦
          s ≤ j.1 ∧ N (Fin.castLE hr i) j = ℓ).card : ℤ)) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ s ≤ j.1),
          (rowCount (arrayTranspose N) j ℓ : ℤ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      refine Int.ofNat_le.mpr ?_
      calc
        ∑ i : Fin r,
            ((Finset.univ : Finset (Fin n)).filter fun j ↦
              s ≤ j.1 ∧ N (Fin.castLE hr i) j = ℓ).card
            = ∑ i : Fin r, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ s ≤ j.1),
                if N (Fin.castLE hr i) j = ℓ then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.card_filter]
              simp_rw [← Finset.sum_filter]
              congr 1
              ext j; simp only [mem_filter, mem_univ, true_and]
        _ = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ s ≤ j.1),
              ∑ i : Fin r, if N (Fin.castLE hr i) j = ℓ then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ s ≤ j.1),
              rowCount (arrayTranspose N) j ℓ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [rowCount_eq_sum_ite]
            simp_rw [← arrayTranspose_apply (M := N) j]
            rw [sum_fin_eq_head_add_tail hr (fun i ↦ if arrayTranspose N j i = ℓ then 1 else 0)]
            exact Nat.le_add_right _ _
    linarith
  refine ⟨a, b, isFeasibleSeq_iff.mpr ⟨ha_lo, hb_lo, ha_hi, hb_hi, hab_sum, h_sum_a, h_sum_b⟩,
    hMainR, hMainC, fun I ↦ ?_, fun J ↦ ?_⟩
  · rw [ncond2_row_iff, hsumR I]
    exact Finset.sum_le_sum fun ℓ _ ↦ hminR I ℓ
  · rw [ncond2_col_iff, hsumC J]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    simpa only [etaRow_arrayTranspose] using hminC J ℓ

end NecessityProofs

end Papers.arxiv_2606_26335
