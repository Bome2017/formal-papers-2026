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

public import Papers.arxiv_2606_26335.Claim1

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.Linarith

/-!
# Main Theorem (Theorem 1.3) and Combinatorial Consequences

Formalizes Theorem 1.3 and Section 3 consequences for Bahmanian and Johnsen-Yu, *Embedding
Equitable Rectangles* (`arXiv:2606.26335`), proved under standard Lean axioms:

1. `main2`: Theorem 1.3, characterizing when an `r × s` equitable `ρ`-Latin rectangle extends to an
   `n × n` equitable `ρ`-Latin square.
2. `exists_equitableRhoLatinSquare`: Corollary 3.1 (the `r = s = 0` corollary), establishing
   existence of an equitable `ρ`-Latin square of order `n` for every valid profile `ρ`.
3. `cor_main1`: repaired Corollaries 1.4 and 3.2 characterizing extension of an `r × n` equitable
   `ρ`-Latin rectangle.
4. `cor_ndivrhoi_hall` and `hall_of_cor_ndivrhoi_hall`: forced-symbol Hall corollary (Corollary 3.3)
   and classical Hall theorem (Theorem 1.1).
5. `cor_ndivrhoi_ryser` and `ryser_of_cor_ndivrhoi_ryser`: forced-symbol Ryser corollary
   (Corollary 3.4) and classical Ryser theorem (Theorem 1.2).
6. `nonvacuity_standing_main2` and `nonvacuity_standing_cor_main1`: concrete non-vacuity witnesses
   satisfying all standing and local hypotheses of `main2` and `cor_main1` with free symbols.

## Source correspondence

Corresponds to Theorem 1.3 (`arXiv_Embedding_Equitable_Rectangles.tex:208-220`), Corollary 1.4
(`225-231`), Theorems 1.1 (`158-160`) and 1.2 (`162-164`), and Section 3 (`592-665`) of
`arXiv:2606.26335`. Here `cor_main1` and `cor_ndivrhoi_hall` use the repaired
`IsEquitableRhoLatinRect` and `J : Finset (Fin n)`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

/-! ### 1. Main Theorem (Theorem 1.3) and `r = s = 0` Construction (Corollary 3.1) -/

section Main2AndZeroBase

/-- **Theorem 1.3** (`arXiv_Embedding_Equitable_Rectangles.tex:208-220`):
an `r × s` equitable `ρ`-Latin rectangle `M` extends to an `n × n` equitable `ρ`-Latin square
if and only if there exists a feasible sequence `(a, b)` satisfying equations (1) and (2) for
both rows and columns. -/
theorem main2 {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) {M : Fin r → Fin s → Fin k}
    (hM : IsEquitableRhoLatinRect n ρ M) :
    (∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hsp.r_le hsp.s_le M N ∧ IsEquitableRhoLatinSquare n ρ N) ↔
      ∃ a b : Fin k → ℕ, IsFeasibleSeq n ρ M a b ∧
        (∀ ℓ : Fin k, ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ) ∧
        (∀ ℓ : Fin k, ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ) ∧
        (∀ I : Finset (Fin r),
          ∑ ℓ : Fin k, ((I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
            min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ)) ≤ (n : ℤ) * I.card) ∧
        (∀ J : Finset (Fin s),
          ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
            min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤ (n : ℤ) * J.card) := by
  constructor
  · rintro ⟨N, hExt, hN⟩
    exact main2_necessity hsp.r_le hsp.s_le hsp.profile hExt hN
  · rintro ⟨a, b, hFeas, hMainR, hMainC, hncondR, hncondC⟩
    exact main2_sufficiency hsp hM hFeas hMainR hMainC hncondR hncondC

private lemma count_sum_replicate {k : ℕ} (c : Fin k → ℕ) (ℓ : Fin k) :
    (∑ ℓ' : Fin k, Multiset.replicate (c ℓ') ℓ').count ℓ = c ℓ := by
  classical
  have hsum : ∀ (S : Finset (Fin k)),
      (∑ ℓ' ∈ S, Multiset.replicate (c ℓ') ℓ').count ℓ =
        ∑ ℓ' ∈ S, (Multiset.replicate (c ℓ') ℓ').count ℓ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => simp [hx, ih]
  rw [hsum]
  simp [Multiset.count_replicate]

private lemma card_sum_replicate {k : ℕ} (c : Fin k → ℕ) :
    (∑ ℓ' : Fin k, Multiset.replicate (c ℓ') ℓ').card = ∑ ℓ' : Fin k, c ℓ' := by
  classical
  have hsum : ∀ (S : Finset (Fin k)),
      (∑ ℓ' ∈ S, Multiset.replicate (c ℓ') ℓ').card =
        ∑ ℓ' ∈ S, (Multiset.replicate (c ℓ') ℓ').card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => simp [hx, ih]
  rw [hsum]
  simp [Multiset.card_replicate]

/-- **Existence of equitable `ρ`-Latin squares** (`arXiv_Embedding_Equitable_Rectangles.tex:
598-601`): for every valid equitable profile `ρ`, there exists an `n × n` equitable `ρ`-Latin
square. -/
theorem exists_equitableRhoLatinSquare {n k : ℕ} {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) :
    ∃ N : Fin n → Fin n → Fin k, IsEquitableRhoLatinSquare n ρ N := by
  have hn_pos : 0 < n := hp.n_pos
  have hmin : min 1 n = 1 := min_eq_left hn_pos
  let M : Fin 0 → Fin 0 → Fin k := fun i ↦ Fin.elim0 i
  let T : Fin (0 + min 1 (n - 0)) → Fin (0 + min 1 (n - 0)) → Multiset (Fin k) :=
    fun _ _ ↦ ∑ ℓ : Fin k, Multiset.replicate (ρ ℓ) ℓ
  have hw_row : ∀ i : Fin (0 + min 1 (n - 0)), multiRowWeight n 0 (min 1 (n - 0)) i = n := by
    intro i
    have hi : i.1 + 1 = 0 + min 1 (n - 0) := by have := i.2; omega
    rw [multiRowWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    omega
  have hw_col : ∀ j : Fin (0 + min 1 (n - 0)), multiColWeight n 0 (min 1 (n - 0)) j = n := by
    intro j
    have hj : j.1 + 1 = 0 + min 1 (n - 0) := by have := j.2; omega
    rw [multiColWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    omega
  have hT : IsValidMultiCompletion (Nat.le_add_right 0 (min 1 (n - 0)))
      (Nat.le_add_right 0 (min 1 (n - 0))) n ρ M T := by
    rw [isValidMultiCompletion_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [multiExtendsRect_iff]
      intro i
      exact Fin.elim0 i
    · intro ℓ
      rw [multiTotalCount_def]
      simp_rw [T, count_sum_replicate]
      simp [hmin]
    · intro i j
      rw [multiCellCard_def, hw_row i, hw_col j, card_sum_replicate, hp.sum_rho, sq]
    · intro i ℓ
      have hrc : multiRowCount T i ℓ = ρ ℓ := by
        rw [multiRowCount_def]
        simp_rw [T, count_sum_replicate]
        simp [hmin]
      rw [hrc, hw_row i]
      exact FloorRing.approxEq_self ((ρ ℓ : ℚ) / n)
    · intro j ℓ
      have hcc : multiColCount T j ℓ = ρ ℓ := by
        rw [multiColCount_def]
        simp_rw [T, count_sum_replicate]
        simp [hmin]
      rw [hcc, hw_col j]
      exact FloorRing.approxEq_self ((ρ ℓ : ℚ) / n)
  obtain ⟨N, _, hN⟩ :=
    exists_square_of_valid_initial_multiCompletion hn_pos (Nat.zero_le n) (Nat.zero_le n) hT
  exact ⟨N, hN⟩

end Main2AndZeroBase

/-! ### 2. Repaired Corollaries 1.4 and 3.2 (`s = n`) -/

section CorollaryMain1

private lemma sum_rowCount_subset_eq {r k n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin n → Fin k}
    (hM : IsEquitableRhoLatinRect n ρ M) (I : Finset (Fin r)) (ℓ : Fin k) :
    ∑ i ∈ I, (rowCount M i ℓ : ℤ) =
      (I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - (etaRow n ρ M I ℓ : ℤ) := by
  have hpt : ∀ i : Fin r,
      (rowCount M i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ - etaRow n ρ M {i} ℓ := fun i ↦
    rowCount_eq_ceil_sub_etaRow_singleton hM.n_pos (hM.floor_le_rowCount i ℓ)
      (hM.rowCount_le_ceil i ℓ)
  calc
    ∑ i ∈ I, (rowCount M i ℓ : ℤ)
        = ∑ i ∈ I, (⌈(ρ ℓ : ℚ) / n⌉ - (etaRow n ρ M {i} ℓ : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = (I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ∑ i ∈ I, (etaRow n ρ M {i} ℓ : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (I.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - (etaRow n ρ M I ℓ : ℤ) := by
          rw [← Nat.cast_sum, ← etaRow_eq_sum]

private lemma totalCount_eq_ceil_sub_etaRow_univ {r k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin n → Fin k} (hM : IsEquitableRhoLatinRect n ρ M) (ℓ : Fin k) :
    (totalCount M ℓ : ℤ) =
      (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - (etaRow n ρ M Finset.univ ℓ : ℤ) := by
  rw [totalCount_eq_sum_rowCount, Nat.cast_sum]
  simpa using sum_rowCount_subset_eq hM Finset.univ ℓ

private lemma n_mul_ceil_sub_le_etaCol_univ {r k n : ℕ} {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) {M : Fin r → Fin n → Fin k}
    (hJ : ∀ J : Finset (Fin n),
      ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
        min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ρ ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤
        (n : ℤ) * J.card) (ℓ : Fin k) :
    (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - (ρ ℓ : ℤ) ≤ (etaCol n ρ M Finset.univ ℓ : ℤ) := by
  have huniv := hJ Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at huniv
  have hsum_rhoZ : ∑ ℓ' : Fin k, (ρ ℓ' : ℤ) = (n : ℤ) * n := by
    rw [← Nat.cast_sum, hp.sum_rho, sq, Nat.cast_mul]
  have hsum_ge :
      ∑ ℓ' : Fin k, ((n : ℤ) * ⌈(ρ ℓ' : ℚ) / n⌉ - (ρ ℓ' : ℤ)) ≤
        ∑ ℓ' : Fin k,
          min ((n : ℤ) * ⌈(ρ ℓ' : ℚ) / n⌉ - (ρ ℓ' : ℤ)) (etaCol n ρ M Finset.univ ℓ' : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_rhoZ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at huniv
    linarith
  have hpt : ∀ ℓ' : Fin k,
      min ((n : ℤ) * ⌈(ρ ℓ' : ℚ) / n⌉ - (ρ ℓ' : ℤ)) (etaCol n ρ M Finset.univ ℓ' : ℤ) ≤
        (n : ℤ) * ⌈(ρ ℓ' : ℚ) / n⌉ - (ρ ℓ' : ℤ) := fun _ ↦ min_le_left _ _
  have hsum_eq :
      ∑ ℓ' : Fin k,
          min ((n : ℤ) * ⌈(ρ ℓ' : ℚ) / n⌉ - (ρ ℓ' : ℤ)) (etaCol n ρ M Finset.univ ℓ' : ℤ) =
        ∑ ℓ' : Fin k, ((n : ℤ) * ⌈(ρ ℓ' : ℚ) / n⌉ - (ρ ℓ' : ℤ)) :=
    le_antisymm (Finset.sum_le_sum fun ℓ' _ ↦ hpt ℓ') hsum_ge
  have hmin_eq := (Finset.sum_eq_sum_iff_of_le fun ℓ' _ ↦ hpt ℓ').mp hsum_eq ℓ (Finset.mem_univ _)
  exact (hmin_eq ▸ min_le_right _ _ : _)

/-- **Repaired Corollaries 1.4 and 3.2** (`arXiv_Embedding_Equitable_Rectangles.tex:
225-231, 605-646`): an `r × n` equitable `ρ`-Latin rectangle `M` extends to an `n × n` equitable
`ρ`-Latin square if and only if `(ρ ℓ - |M_ℓ|) / (n - r) ≈ ρ ℓ / n` for all `ℓ` and
equation (2) holds for column subsets `J ⊆ Fin n` with `b = 0`. -/
theorem cor_main1 {r k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r n n k ρ) {M : Fin r → Fin n → Fin k}
    (hM : IsEquitableRhoLatinRect n ρ M) :
    (∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hsp.r_le le_rfl M N ∧ IsEquitableRhoLatinSquare n ρ N) ↔
      (∀ ℓ : Fin k,
        FloorRing.ApproxEq (((ρ ℓ - totalCount M ℓ : ℕ) : ℚ) / ((n - r : ℕ) : ℚ))
          ((ρ ℓ : ℚ) / n)) ∧
      (∀ J : Finset (Fin n),
        ∑ ℓ : Fin k, ((J.card : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ -
          min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ρ ℓ) (etaCol n ρ M J ℓ : ℤ)) ≤
          (n : ℤ) * J.card) := by
  have hr_lt : r < n := by
    have := hsp.min_lt_n
    have := hsp.r_le
    omega
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hr_lt
  have hnr_cast : ((n - r : ℕ) : ℤ) = (n : ℤ) - r := by omega
  rw [main2 hsp hM]
  constructor
  · rintro ⟨a, b, hFeas, hMainR, _, _, hncondC⟩
    have hb0 : ∀ ℓ : Fin k, b ℓ = 0 := hFeas.b_eq_zero_of_s_eq
    have hf_eq : ∀ ℓ : Fin k, fSeq n n ρ b ℓ = (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ρ ℓ := fun ℓ ↦ by
      rw [fSeq_def, hb0 ℓ, Nat.cast_zero]
      ring
    refine ⟨fun ℓ ↦ ?_, fun J ↦ ?_⟩
    · rw [approxEq_div_nat_iff hnr_pos, hnr_cast]
      have htot_le : totalCount M ℓ ≤ ρ ℓ := hM.totalCount_le ℓ
      have hcast : ((ρ ℓ - totalCount M ℓ : ℕ) : ℤ) = (ρ ℓ : ℤ) - totalCount M ℓ := by omega
      rw [hcast]
      have hlo := hMainR ℓ
      have h5 := (isFeasibleSeq_iff.mp hFeas).2.2.2.2.1 ℓ
      have ha_le := hFeas.a_le_sub ℓ
      rw [hb0 ℓ, Nat.cast_zero, add_zero] at h5
      exact ⟨hlo, by linarith⟩
    · simpa only [hf_eq] using hncondC J
  · rintro ⟨hApprox, hJ⟩
    let a : Fin k → ℕ := fun ℓ ↦ ρ ℓ - totalCount M ℓ - (n - r) * (ρ ℓ / n)
    let b : Fin k → ℕ := fun _ ↦ 0
    have hbounds : ∀ ℓ : Fin k,
        ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ ∧
          (ρ ℓ : ℤ) - totalCount M ℓ ≤ ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / n⌉ := fun ℓ ↦ by
      have ha_eq := hApprox ℓ
      rw [approxEq_div_nat_iff hnr_pos, hnr_cast] at ha_eq
      have htot_le : totalCount M ℓ ≤ ρ ℓ := hM.totalCount_le ℓ
      have hcast : ((ρ ℓ - totalCount M ℓ : ℕ) : ℤ) = (ρ ℓ : ℤ) - totalCount M ℓ := by omega
      rwa [hcast] at ha_eq
    have ha_val : ∀ ℓ : Fin k,
        (a ℓ : ℤ) = (ρ ℓ : ℤ) - totalCount M ℓ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ := fun ℓ ↦ by
      have hlo := (hbounds ℓ).1
      have htot_le : totalCount M ℓ ≤ ρ ℓ := hM.totalCount_le ℓ
      rw [floor_rat_div_eq_nat_div hsp.n_pos] at hlo ⊢
      have hle_nat : (n - r) * (ρ ℓ / n) ≤ ρ ℓ - totalCount M ℓ := by
        have h1 : (((n - r) * (ρ ℓ / n) : ℕ) : ℤ) ≤ ((ρ ℓ - totalCount M ℓ : ℕ) : ℤ) := by
          rw [Nat.cast_mul, hnr_cast]
          omega
        exact Int.ofNat_le.mp h1
      dsimp only [a]
      rw [Nat.cast_sub hle_nat, Nat.cast_sub htot_le, Nat.cast_mul, hnr_cast]
    have htot_eta : ∀ ℓ : Fin k,
        (totalCount M ℓ : ℤ) = (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - (etaRow n ρ M Finset.univ ℓ : ℤ) :=
      totalCount_eq_ceil_sub_etaRow_univ hM
    have hcol_eta : ∀ ℓ : Fin k,
        (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ ≤ (ρ ℓ : ℤ) + (etaCol n ρ M Finset.univ ℓ : ℤ) := fun ℓ ↦ by
      linarith [n_mul_ceil_sub_le_etaCol_univ hsp.profile hJ ℓ]
    have hFeas : IsFeasibleSeq n ρ M a b := by
      rw [isFeasibleSeq_iff]
      refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, ?_, ?_⟩
      · rw [ha_val ℓ, htot_eta ℓ]
        linarith
      · have hceil := le_n_mul_ceil (m := ρ ℓ) hsp.n_pos
        dsimp only [b]
        linarith
      · have hmin : (ρ ℓ : ℤ) - totalCount M ℓ + (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ ≤
            min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ) := by
          refine le_min ?_ ?_
          · linarith [(hbounds ℓ).2]
          · rw [htot_eta ℓ]
            linarith
        rw [ha_val ℓ]
        linarith
      · dsimp only [b]
        rw [Nat.cast_zero]
        have h1 : (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ ≤
            min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ) :=
          le_min le_rfl (hcol_eta ℓ)
        linarith
      · rw [ha_val ℓ]
        dsimp only [b]
        rw [Nat.cast_zero, add_zero]
        linarith
      · simp_rw [ha_val, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hsum_rhoZ : ∑ ℓ : Fin k, (ρ ℓ : ℤ) = (n : ℤ) * n := by
          rw [← Nat.cast_sum, hsp.sum_rho, sq, Nat.cast_mul]
        have hsum_totZ : ∑ ℓ : Fin k, (totalCount M ℓ : ℤ) = (r : ℤ) * n := by
          rw [← Nat.cast_sum, sum_totalCount_eq, Nat.cast_mul]
        rw [hsum_rhoZ, hsum_totZ]
        ring
      · simp [b]
    have hf_a : ∀ ℓ : Fin k, fSeq r n ρ a ℓ = (etaRow n ρ M Finset.univ ℓ : ℤ) := fun ℓ ↦ by
      rw [fSeq_def, ha_val ℓ, htot_eta ℓ]
      ring
    have hf_b : ∀ ℓ : Fin k, fSeq n n ρ b ℓ = (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ρ ℓ := fun ℓ ↦ by
      rw [fSeq_def]
      dsimp only [b]
      rw [Nat.cast_zero]
      ring
    refine ⟨a, b, hFeas, fun ℓ ↦ (hbounds ℓ).1, fun ℓ ↦ ?_, fun I ↦ ?_, fun J ↦ ?_⟩
    · have := hM.totalCount_le ℓ
      omega
    · have hmin_eq : ∀ ℓ : Fin k,
          min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ) = (etaRow n ρ M I ℓ : ℤ) := fun ℓ ↦ by
        rw [hf_a ℓ]
        exact min_eq_right (Int.ofNat_le.mpr (etaRow_mono n ρ M (Finset.subset_univ I) ℓ))
      simp_rw [hmin_eq, ← sum_rowCount_subset_eq hM I]
      rw [Finset.sum_comm]
      have hrow_n : ∀ i : Fin r, ∑ ℓ : Fin k, (rowCount M i ℓ : ℤ) = n := fun i ↦ by
        rw [← Nat.cast_sum, sum_rowCount_eq]
      simp_rw [hrow_n, Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]
    · simpa only [hf_b] using hJ J

end CorollaryMain1

/-! ### 3. Forced-Symbol Corollaries and Classical Hall / Ryser Theorems -/

section ForcedSymbolCorollaries

private lemma n_mul_floor_eq_of_dvd {m n : ℕ} (hn : 0 < n) (hd : n ∣ m) :
    (n : ℤ) * ⌊(m : ℚ) / n⌋ = m := by
  have hlo := n_mul_floor_le (m := m) hn
  have hhi := le_n_mul_ceil (m := m) hn
  rw [ceil_rat_div_eq_floor_of_dvd hn hd] at hhi
  omega

private lemma rat_div_eq_floor_of_dvd {m n : ℕ} (hn : 0 < n) (hd : n ∣ m) :
    (m : ℚ) / n = (⌊(m : ℚ) / n⌋ : ℚ) := by
  have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hmul : (n : ℚ) * (⌊(m : ℚ) / n⌋ : ℚ) = m := by
    have h : ((n : ℤ) * ⌊(m : ℚ) / n⌋ : ℤ) = (m : ℤ) := n_mul_floor_eq_of_dvd hn hd
    exact_mod_cast h
  rw [div_eq_iff hnQ.ne']
  linarith

private lemma sum_floor_eq_n_of_dvd {n k : ℕ} {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) (hdvd : ∀ ℓ : Fin k, n ∣ ρ ℓ) :
    ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ = n := by
  have hmul : (n : ℤ) * ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ = (n : ℤ) * n := by
    rw [Finset.mul_sum]
    calc
      ∑ ℓ : Fin k, (n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ = ∑ ℓ : Fin k, (ρ ℓ : ℤ) :=
        Finset.sum_congr rfl fun ℓ _ ↦ n_mul_floor_eq_of_dvd hp.n_pos (hdvd ℓ)
      _ = (n : ℤ) * n := by rw [← Nat.cast_sum, hp.sum_rho, sq, Nat.cast_mul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.n_pos.ne') hmul

private lemma sum_ceil_eq_n_of_dvd {n k : ℕ} {ρ : Fin k → ℕ}
    (hp : IsEquitableProfile n k ρ) (hdvd : ∀ ℓ : Fin k, n ∣ ρ ℓ) :
    ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ = n := by
  calc
    ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ = ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ :=
      Finset.sum_congr rfl fun ℓ _ ↦ ceil_rat_div_eq_floor_of_dvd hp.n_pos (hdvd ℓ)
    _ = n := sum_floor_eq_n_of_dvd hp hdvd

private lemma isEquitableProfile_uniform (n : ℕ) (hn : 0 < n) :
    IsEquitableProfile n n (fun _ : Fin n ↦ n) := by
  rw [isEquitableProfile_iff]
  have hn_sq : n ≤ n ^ 2 := by
    calc
      n = n * 1 := (mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := (sq n).symm
  refine ⟨hn, hn, hn_sq, fun _ ↦ ⟨hn, hn_sq⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]

/-- **Forced-symbol Hall corollary (Corollary 3.3)**
(`arXiv_Embedding_Equitable_Rectangles.tex:649-654`): when `n ∣ ρ ℓ` for every `ℓ : Fin k`,
any `r × n` equitable `ρ`-Latin rectangle extends to an `n × n` equitable `ρ`-Latin square. -/
theorem cor_ndivrhoi_hall {r k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r n n k ρ) (hdvd : ∀ ℓ : Fin k, n ∣ ρ ℓ)
    {M : Fin r → Fin n → Fin k} (hM : IsEquitableRhoLatinRect n ρ M) :
    ∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hsp.r_le le_rfl M N ∧ IsEquitableRhoLatinSquare n ρ N := by
  rw [cor_main1 hsp hM]
  have hr_lt : r < n := by
    have := hsp.min_lt_n
    have := hsp.r_le
    omega
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hr_lt
  have hnr_cast : ((n - r : ℕ) : ℤ) = (n : ℤ) - r := by omega
  have hmul : ∀ ℓ : Fin k, (n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ = ρ ℓ := fun ℓ ↦
    n_mul_floor_eq_of_dvd hsp.n_pos (hdvd ℓ)
  have hce : ∀ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ = ⌊(ρ ℓ : ℚ) / n⌋ := fun ℓ ↦
    ceil_rat_div_eq_floor_of_dvd hsp.n_pos (hdvd ℓ)
  constructor
  · intro ℓ
    have hrow : ∀ i : Fin r, (rowCount M i ℓ : ℤ) = ⌊(ρ ℓ : ℚ) / n⌋ := fun i ↦ by
      have hlo := hM.floor_le_rowCount i ℓ
      have hhi := hM.rowCount_le_ceil i ℓ
      rw [hce ℓ] at hhi
      omega
    have htot : (totalCount M ℓ : ℤ) = (r : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ := by
      rw [totalCount_eq_sum_rowCount, Nat.cast_sum]
      simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have htot_le : totalCount M ℓ ≤ ρ ℓ := hM.totalCount_le ℓ
    have hcast : ((ρ ℓ - totalCount M ℓ : ℕ) : ℤ) = (ρ ℓ : ℤ) - totalCount M ℓ := by omega
    rw [approxEq_div_nat_iff hnr_pos, hnr_cast, hcast, hce ℓ, htot, ← hmul ℓ]
    constructor <;> linarith
  · intro J
    have hterm : ∀ ℓ : Fin k,
        min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ρ ℓ) (etaCol n ρ M J ℓ : ℤ) = 0 := fun ℓ ↦ by
      rw [hce ℓ, hmul ℓ, sub_self, etaCol_of_dvd _ _ _ _ (hdvd ℓ), Nat.cast_zero, min_self]
    simp_rw [hterm, sub_zero]
    rw [← Finset.mul_sum, sum_ceil_eq_n_of_dvd hsp.profile hdvd, mul_comm]

/-- **Hall's Latin-rectangle completion theorem (Theorem 1.1)**
(`arXiv_Embedding_Equitable_Rectangles.tex:158-160`), deduced from `cor_ndivrhoi_hall`. -/
theorem hall_of_cor_ndivrhoi_hall {r n : ℕ} (hn : 0 < n) (hr : r ≤ n)
    {M : Fin r → Fin n → Fin n} (hM : IsLatinRectangle M) :
    ∃ L : LatinSquare (Fin n), ∀ (i : Fin r) (j : Fin n), L (Fin.castLE hr i) j = M i j := by
  by_cases hr0 : r = 0
  · subst hr0
    have : NeZero n := ⟨hn.ne'⟩
    exact ⟨LatinSquare.add (Fin n), fun i ↦ Fin.elim0 i⟩
  · by_cases hrn : r = n
    · subst hrn
      exact ⟨LatinSquare.ofIsLatinRectangle hM, fun i j ↦ rfl⟩
    · have hsp : IsStandingParams r n n n (fun _ : Fin n ↦ n) := by
        rw [isStandingParams_iff]
        refine ⟨by omega, hn, by omega, by omega, isEquitableProfile_uniform n hn⟩
      have hM' : IsEquitableRhoLatinRect n (fun _ : Fin n ↦ n) M :=
        (isEquitableRhoLatinRect_iff_isLatinRectangle hn hr le_rfl M).mpr hM
      obtain ⟨N, hExt, hN⟩ := cor_ndivrhoi_hall hsp (fun _ ↦ dvd_rfl) hM'
      have hN_ls : IsLatinSquare N := (isEquitableRhoLatinSquare_iff_isLatinSquare hn N).mp hN
      refine ⟨LatinSquare.ofIsLatinRectangle hN_ls.isLatinRectangle, fun i j ↦ ?_⟩
      simpa [LatinSquare.ofIsLatinRectangle_apply] using extendsRect_iff.mp hExt i j

/-- **Forced-symbol Ryser corollary (Corollary 3.4)**
(`arXiv_Embedding_Equitable_Rectangles.tex:657-665`): when `n ∣ ρ ℓ` for every `ℓ : Fin k`,
an `r × s` equitable `ρ`-Latin rectangle `M` extends to an `n × n` equitable `ρ`-Latin square
if and only if `max (n - r) (n - s) * (ρ ℓ / n) ≤ ρ ℓ - |M_ℓ| ≤ (2n - r - s) * (ρ ℓ / n)` for
all `ℓ : Fin k`. -/
theorem cor_ndivrhoi_ryser {r s k n : ℕ} {ρ : Fin k → ℕ}
    (hsp : IsStandingParams r s n k ρ) (hdvd : ∀ ℓ : Fin k, n ∣ ρ ℓ)
    {M : Fin r → Fin s → Fin k} (hM : IsEquitableRhoLatinRect n ρ M) :
    (∃ N : Fin n → Fin n → Fin k,
      ExtendsRect hsp.r_le hsp.s_le M N ∧ IsEquitableRhoLatinSquare n ρ N) ↔
      ∀ ℓ : Fin k,
        max ((n : ℚ) - r) ((n : ℚ) - s) * ((ρ ℓ : ℚ) / n) ≤ (ρ ℓ : ℚ) - totalCount M ℓ ∧
          (ρ ℓ : ℚ) - totalCount M ℓ ≤ (2 * (n : ℚ) - r - s) * ((ρ ℓ : ℚ) / n) := by
  have hmul : ∀ ℓ : Fin k, (n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ = ρ ℓ := fun ℓ ↦
    n_mul_floor_eq_of_dvd hsp.n_pos (hdvd ℓ)
  have hce : ∀ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ = ⌊(ρ ℓ : ℚ) / n⌋ := fun ℓ ↦
    ceil_rat_div_eq_floor_of_dvd hsp.n_pos (hdvd ℓ)
  have hq : ∀ ℓ : Fin k, ((ρ ℓ : ℚ) / n) = (⌊(ρ ℓ : ℚ) / n⌋ : ℚ) := fun ℓ ↦
    rat_div_eq_floor_of_dvd hsp.n_pos (hdvd ℓ)
  have hfl_nn : ∀ ℓ : Fin k, (0 : ℤ) ≤ ⌊(ρ ℓ : ℚ) / n⌋ := fun ℓ ↦
    Int.floor_nonneg.mpr (by positivity)
  rw [main2 hsp hM]
  constructor
  · rintro ⟨a, b, hFeas, hMainR, hMainC, _, _⟩ ℓ
    have ha0 : a ℓ = 0 := hFeas.a_forced_eq_zero hsp.n_pos (hdvd ℓ)
    have hb0 : b ℓ = 0 := hFeas.b_forced_eq_zero hsp.n_pos (hdvd ℓ)
    have h5 := (isFeasibleSeq_iff.mp hFeas).2.2.2.2.1 ℓ
    rw [ha0, hb0, Nat.cast_zero, add_zero] at h5
    have hR : (((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ : ℚ) ≤ ((ρ ℓ : ℤ) - totalCount M ℓ : ℚ) := by
      exact_mod_cast hMainR ℓ
    have hC : (((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ : ℚ) ≤ ((ρ ℓ : ℤ) - totalCount M ℓ : ℚ) := by
      exact_mod_cast hMainC ℓ
    have hU : ((ρ ℓ : ℤ) - totalCount M ℓ : ℚ) ≤
        ((2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ : ℚ) := by
      exact_mod_cast (by linarith : (ρ ℓ : ℤ) - totalCount M ℓ ≤
        (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋)
    rw [hq ℓ]
    push_cast at hR hC hU ⊢
    constructor
    · rcases le_total ((n : ℚ) - r) ((n : ℚ) - s) with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
    · exact hU
  · intro hcond
    let a : Fin k → ℕ := fun _ ↦ 0
    let b : Fin k → ℕ := fun _ ↦ 0
    have hZ : ∀ ℓ : Fin k,
        ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ ∧
        ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (ρ ℓ : ℤ) - totalCount M ℓ ∧
        (ρ ℓ : ℤ) - totalCount M ℓ ≤ (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ := fun ℓ ↦ by
      obtain ⟨hlo, hhi⟩ := hcond ℓ
      rw [hq ℓ] at hlo hhi
      have hq_nn : (0 : ℚ) ≤ (⌊(ρ ℓ : ℚ) / n⌋ : ℚ) := by exact_mod_cast hfl_nn ℓ
      have hloR : ((n : ℚ) - r) * (⌊(ρ ℓ : ℚ) / n⌋ : ℚ) ≤ (ρ ℓ : ℚ) - totalCount M ℓ :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hq_nn).trans hlo
      have hloC : ((n : ℚ) - s) * (⌊(ρ ℓ : ℚ) / n⌋ : ℚ) ≤ (ρ ℓ : ℚ) - totalCount M ℓ :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hq_nn).trans hlo
      exact ⟨by exact_mod_cast hloR, by exact_mod_cast hloC, by exact_mod_cast hhi⟩
    have hsum_fl := sum_floor_eq_n_of_dvd hsp.profile hdvd
    have hsum_ce := sum_ceil_eq_n_of_dvd hsp.profile hdvd
    have hFeas : IsFeasibleSeq n ρ M a b := by
      rw [isFeasibleSeq_iff]
      refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, ?_, ?_⟩
      · have := hmul ℓ; rw [hce ℓ]; dsimp only [a]; rw [Nat.cast_zero]; linarith
      · have := hmul ℓ; rw [hce ℓ]; dsimp only [b]; rw [Nat.cast_zero]; linarith
      · have := hmul ℓ
        rw [hce ℓ, etaRow_of_dvd _ _ _ _ (hdvd ℓ)]
        simp only [a, Nat.cast_zero, add_zero]
        have h1 : (n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ ≤
            min ((n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋) (ρ ℓ : ℤ) := le_min le_rfl (by omega)
        linarith
      · have := hmul ℓ
        rw [hce ℓ, etaCol_of_dvd _ _ _ _ (hdvd ℓ)]
        simp only [b, Nat.cast_zero, add_zero]
        have h1 : (n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ ≤
            min ((n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋) (ρ ℓ : ℤ) := le_min le_rfl (by omega)
        linarith
      · have := (hZ ℓ).2.2; simp only [a, b, Nat.cast_zero, add_zero]; linarith
      · simp [a, hsum_fl]
      · simp [b, hsum_fl]
    refine ⟨a, b, hFeas, fun ℓ ↦ (hZ ℓ).1, fun ℓ ↦ (hZ ℓ).2.1, fun I ↦ ?_, fun J ↦ ?_⟩
    · have hmin : ∀ ℓ : Fin k, min (fSeq r n ρ a ℓ) (etaRow n ρ M I ℓ : ℤ) = 0 := fun ℓ ↦ by
        rw [fSeq_def, hce ℓ, etaRow_of_dvd _ _ _ _ (hdvd ℓ)]
        have := hmul ℓ
        simp only [a, Nat.cast_zero]
        rw [show (r : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ + ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ - ρ ℓ + 0 = 0 by
          linarith, min_self]
      simp_rw [hmin, sub_zero]
      rw [← Finset.mul_sum, hsum_ce, mul_comm]
    · have hmin : ∀ ℓ : Fin k, min (fSeq s n ρ b ℓ) (etaCol n ρ M J ℓ : ℤ) = 0 := fun ℓ ↦ by
        rw [fSeq_def, hce ℓ, etaCol_of_dvd _ _ _ _ (hdvd ℓ)]
        have := hmul ℓ
        simp only [b, Nat.cast_zero]
        rw [show (s : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ + ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ - ρ ℓ + 0 = 0 by
          linarith, min_self]
      simp_rw [hmin, sub_zero]
      rw [← Finset.mul_sum, hsum_ce, mul_comm]

/-- **Ryser's Latin-rectangle completion theorem (Theorem 1.2)**
(`arXiv_Embedding_Equitable_Rectangles.tex:162-164`), deduced from `cor_ndivrhoi_ryser`. -/
theorem ryser_of_cor_ndivrhoi_ryser {r s n : ℕ} (hn : 0 < n) (hr : r ≤ n) (hs : s ≤ n)
    {M : Fin r → Fin s → Fin n} (hM : IsLatinRectangle M) :
    (∃ L : LatinSquare (Fin n),
      ∀ (i : Fin r) (j : Fin s), L (Fin.castLE hr i) (Fin.castLE hs j) = M i j) ↔
      ∀ ℓ : Fin n, r + s ≤ totalCount M ℓ + n := by
  by_cases hr0 : r = 0
  · subst hr0
    have : NeZero n := ⟨hn.ne'⟩
    constructor
    · intro _ ℓ; omega
    · intro _; exact ⟨LatinSquare.add (Fin n), fun i ↦ Fin.elim0 i⟩
  · by_cases hs0 : s = 0
    · subst hs0
      have : NeZero n := ⟨hn.ne'⟩
      constructor
      · intro _ ℓ; omega
      · intro _; exact ⟨LatinSquare.add (Fin n), fun _ j ↦ Fin.elim0 j⟩
    · by_cases hrs : r = n ∧ s = n
      · rcases hrs with ⟨hrn, hsn⟩
        subst r
        subst s
        have hM' : IsEquitableRhoLatinRect n (fun _ : Fin n ↦ n) M :=
          (isEquitableRhoLatinRect_iff_isLatinRectangle hn le_rfl le_rfl M).mpr hM
        constructor
        · intro _ ℓ
          have htot := (isEquitableRhoLatinRect_iff.mp hM').2.2.2.2.2.2 rfl rfl ℓ
          omega
        · intro _; exact ⟨LatinSquare.ofIsLatinRectangle hM, fun i j ↦ rfl⟩
      · have hsp : IsStandingParams r s n n (fun _ : Fin n ↦ n) := by
          rw [isStandingParams_iff]
          refine ⟨by omega, by omega, by omega, max_le hr hs, isEquitableProfile_uniform n hn⟩
        have hM' : IsEquitableRhoLatinRect n (fun _ : Fin n ↦ n) M :=
          (isEquitableRhoLatinRect_iff_isLatinRectangle hn hr hs M).mpr hM
        have hce : (⌈(n : ℚ) / n⌉ : ℤ) = 1 := by
          rw [div_self (Nat.cast_ne_zero.mpr hn.ne'), Int.ceil_one]
        have htot_le_r : ∀ ℓ : Fin n, totalCount M ℓ ≤ r := fun ℓ ↦ by
          have hrow : ∀ i : Fin r, rowCount M i ℓ ≤ 1 := fun i ↦ by
            have := hM'.rowCount_le_ceil i ℓ
            rw [hce] at this
            exact_mod_cast this
          calc
            totalCount M ℓ = ∑ i : Fin r, rowCount M i ℓ := totalCount_eq_sum_rowCount M ℓ
            _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ hrow i
            _ = r := by simp
        have htot_le_s : ∀ ℓ : Fin n, totalCount M ℓ ≤ s := fun ℓ ↦ by
          have hcol : ∀ j : Fin s, colCount M j ℓ ≤ 1 := fun j ↦ by
            have := hM'.colCount_le_ceil j ℓ
            rw [hce] at this
            exact_mod_cast this
          calc
            totalCount M ℓ = ∑ j : Fin s, colCount M j ℓ := totalCount_eq_sum_colCount M ℓ
            _ ≤ ∑ _ : Fin s, 1 := Finset.sum_le_sum fun j _ ↦ hcol j
            _ = s := by simp
        have heqv :
            (∃ L : LatinSquare (Fin n),
              ∀ (i : Fin r) (j : Fin s), L (Fin.castLE hr i) (Fin.castLE hs j) = M i j) ↔
              (∃ N : Fin n → Fin n → Fin n,
                ExtendsRect hr hs M N ∧ IsEquitableRhoLatinSquare n (fun _ : Fin n ↦ n) N) := by
          constructor
          · rintro ⟨L, hL⟩
            exact ⟨L, extendsRect_iff.mpr hL,
              (isEquitableRhoLatinSquare_iff_isLatinSquare hn L).mpr L.isLatinSquare⟩
          · rintro ⟨N, hExt, hN⟩
            have hN_ls : IsLatinSquare N :=
              (isEquitableRhoLatinSquare_iff_isLatinSquare hn N).mp hN
            exact ⟨LatinSquare.ofIsLatinRectangle hN_ls.isLatinRectangle, fun i j ↦
              by simpa [LatinSquare.ofIsLatinRectangle_apply] using extendsRect_iff.mp hExt i j⟩
        rw [heqv, cor_ndivrhoi_ryser hsp (fun _ ↦ dvd_rfl) hM']
        have hdiv1 : (n : ℚ) / n = 1 := div_self (Nat.cast_ne_zero.mpr hn.ne')
        simp_rw [hdiv1, mul_one]
        refine ⟨fun h ℓ ↦ ?_, fun h ℓ ↦ ?_⟩
        · have hhi := (h ℓ).2
          have hnat : ((r + s : ℕ) : ℚ) ≤ ((totalCount M ℓ + n : ℕ) : ℚ) := by
            push_cast
            linarith
          exact_mod_cast hnat
        · have hr1 := htot_le_r ℓ
          have hs1 := htot_le_s ℓ
          have hℓ := h ℓ
          have hcast : ((r + s : ℕ) : ℚ) ≤ ((totalCount M ℓ + n : ℕ) : ℚ) := by
            exact_mod_cast hℓ
          push_cast at hcast
          have hrQ : (n : ℚ) - r ≤ (n : ℚ) - totalCount M ℓ := by
            have hrZ : (n : ℤ) - r ≤ (n : ℤ) - totalCount M ℓ := by omega
            exact_mod_cast hrZ
          have hsQ : (n : ℚ) - s ≤ (n : ℚ) - totalCount M ℓ := by
            have hsZ : (n : ℤ) - s ≤ (n : ℤ) - totalCount M ℓ := by omega
            exact_mod_cast hsZ
          exact ⟨max_le hrQ hsQ, by linarith⟩

end ForcedSymbolCorollaries

/-! ### 4. Standing-Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete standing-hypothesis non-vacuity witness for Theorem 1.3 (`main2`) with `r = 2, s = 4,
n = 5, k = 4`, `ρ = ![7, 7, 7, 4]`, free symbols (`¬ 5 ∣ ρ 0`), and explicit `5 × 5` extension
`N`. -/
theorem nonvacuity_standing_main2 :
    ∃ (ρ : Fin 4 → ℕ) (M : Fin 2 → Fin 4 → Fin 4) (N : Fin 5 → Fin 5 → Fin 4),
      IsStandingParams 2 4 5 4 ρ ∧
      IsEquitableRhoLatinRect 5 ρ M ∧
      ExtendsRect (by decide : 2 ≤ 5) (by decide : 4 ≤ 5) M N ∧
      IsEquitableRhoLatinSquare 5 ρ N ∧
      ¬ 5 ∣ ρ 0 := by
  let ρ : Fin 4 → ℕ := ![7, 7, 7, 4]
  let M : Fin 2 → Fin 4 → Fin 4 :=
    ![![0, 0, 1, 2],
      ![0, 0, 1, 2]]
  let N : Fin 5 → Fin 5 → Fin 4 :=
    ![![0, 0, 1, 2, 1],
      ![0, 0, 1, 2, 3],
      ![1, 1, 0, 3, 2],
      ![1, 2, 3, 0, 2],
      ![2, 3, 2, 1, 0]]
  refine ⟨ρ, M, N, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStandingParams_iff, isEquitableProfile_iff]
    decide
  · rw [isEquitableRhoLatinRect_iff_nat (by decide)]
    simp_rw [rowCount_eq_sum_ite, colCount_eq_sum_ite, totalCount_eq_sum_rowCount,
      rowCount_eq_sum_ite]
    decide
  · rw [extendsRect_iff]
    decide
  · rw [isEquitableRhoLatinSquare_iff_nat (by decide)]
    simp_rw [rowCount_eq_sum_ite, colCount_eq_sum_ite, totalCount_eq_sum_rowCount,
      rowCount_eq_sum_ite]
    decide
  · decide

/-- Concrete standing-hypothesis non-vacuity witness for Corollary `cor_main1` with `r = 3,
s = 4, n = 4, k = 5`, `ρ = ![5, 3, 3, 3, 2]`, and explicit `4 × 4` extension `N`. -/
theorem nonvacuity_standing_cor_main1 :
    ∃ (ρ : Fin 5 → ℕ) (M : Fin 3 → Fin 4 → Fin 5) (N : Fin 4 → Fin 4 → Fin 5),
      IsStandingParams 3 4 4 5 ρ ∧
      IsEquitableRhoLatinRect 4 ρ M ∧
      ExtendsRect (by decide : 3 ≤ 4) le_rfl M N ∧
      IsEquitableRhoLatinSquare 4 ρ N := by
  let ρ : Fin 5 → ℕ := ![5, 3, 3, 3, 2]
  let N : Fin 4 → Fin 4 → Fin 5 :=
    ![![0, 0, 1, 2],
      ![0, 1, 2, 3],
      ![1, 3, 0, 4],
      ![2, 4, 3, 0]]
  let M : Fin 3 → Fin 4 → Fin 5 := fun i j ↦ N (Fin.castLE (by decide : 3 ≤ 4) i) j
  refine ⟨ρ, M, N, ?_, ?_, ?_, ?_⟩
  · rw [isStandingParams_iff, isEquitableProfile_iff]
    decide
  · rw [isEquitableRhoLatinRect_iff_nat (by decide)]
    simp_rw [rowCount_eq_sum_ite, colCount_eq_sum_ite, totalCount_eq_sum_rowCount,
      rowCount_eq_sum_ite]
    decide
  · rw [extendsRect_iff]
    decide
  · rw [isEquitableRhoLatinSquare_iff_nat (by decide)]
    simp_rw [rowCount_eq_sum_ite, colCount_eq_sum_ite, totalCount_eq_sum_rowCount,
      rowCount_eq_sum_ite]
    decide

end NonVacuity

end Papers.arxiv_2606_26335
