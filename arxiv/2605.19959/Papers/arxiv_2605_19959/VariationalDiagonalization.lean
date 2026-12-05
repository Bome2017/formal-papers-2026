module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19959.SpectralAlignment

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Variational Diagonalization of Positive Trace-Class Operators

This module formalizes Section 5 (`neurips_sections/theory2.tex`, `\label{sec:variational}`,
Eq. 7, Theorem 2 `\label{thm:diagonalization}`) and Appendix B.1
(`appendix/diagonalization-theory.tex`, `\label{appx:diagonalization-theory}`) of Kamkari,
Nabizadeh, and Solomon (`arXiv:2605.19959v1`).

## Main declarations

- `Papers.«arxiv-2605.19959».variationalDiagObjective_le_eigenvalue_sum`,
  `Papers.«arxiv-2605.19959».sSup_variationalDiagObjective_eq`: trace upper bound and `soHS H`
  supremum `∑' k, p k * lam k`.
- `Papers.«arxiv-2605.19959».variational_diagonalization_eigenvectors`: **Theorem 2**
  (`\label{thm:diagonalization}`, Eq. 7), eigenvector rigidity for `Q_opt ∈ soHS H`.
- `Papers.«arxiv-2605.19959».exists_unitary_maximizer_variationalDiagObjective`,
  `Papers.«arxiv-2605.19959».exists_soFin_maximizing_seq_variationalDiagObjective`: unitary
  rigidity, unitary attainment iff `ker A = ⊥ ∨ FiniteDimensional ℝ (range A)`, and `soFin H`
  maximizing sequence.
- `Papers.«arxiv-2605.19959».exists_nontrivial_soHS_maximizer_witness`,
  `Papers.«arxiv-2605.19959».exists_traceClass_pos_no_soHS_maximizer`: non-identity `soHS H`
  maximizer witness and positive trace-class counterexample with no `soHS H` maximizer.

## Source correspondence

- `neurips_sections/theory2.tex` (`\label{thm:diagonalization}`, Eq. 7) and
  `appendix/diagonalization-theory.tex` (`\label{appx:diagonalization-theory}`, lines 5–15).
- Formalization note: Theorem 2 and line 13 of `appendix/diagonalization-theory.tex` in
  `arXiv:2605.19959v1` assert attainment in $\mathcal{SO}(HS)$;
  `exists_traceClass_pos_no_soHS_maximizer` exhibits a positive trace-class operator with no
  maximizer in `soHS H` (attained asymptotically in `soFin H`, and in `unitary (H →L[ℝ] H)` iff
  `ker A = ⊥ ∨ FiniteDimensional ℝ (range A)`).
-/

public section

open Filter Finset Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_19959

section VariationalBoundsAndRigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma eq_zero_of_tsum_eq_zero {f : ℕ → ℝ} (hs : Summable f) (hnn : ∀ n, 0 ≤ f n)
    (h0 : (∑' n, f n) = 0) (n : ℕ) : f n = 0 :=
  le_antisymm ((hs.le_tsum n fun k _ ↦ hnn k).trans_eq h0) (hnn n)

private lemma summable_mul_of_antitone {p lam : ℕ → ℝ} (hp₀ : ∀ k, 0 ≤ p k) (hp : Summable p)
    (hlam_anti : Antitone lam) (hlam₀ : ∀ k, 0 ≤ lam k) : Summable fun k ↦ p k * lam k :=
  .of_nonneg_of_le (fun k ↦ mul_nonneg (hp₀ k) (hlam₀ k))
    (fun k ↦ mul_le_mul_of_nonneg_left (hlam_anti (Nat.zero_le k)) (hp₀ k)) (hp.mul_right (lam 0))

private lemma hasSum_comm_of_nonneg {G : ℕ → ℕ → ℝ} {R C : ℕ → ℝ}
    (hG : ∀ a b, 0 ≤ G a b) (hR : ∀ a, HasSum (fun b ↦ G a b) (R a))
    (hC : ∀ b, HasSum (fun a ↦ G a b) (C b)) (hR_sum : Summable R) : HasSum C (∑' a, R a) := by
  have hR₀ (a : ℕ) : 0 ≤ R a := (hR a).tsum_eq ▸ tsum_nonneg (hG a)
  have hC₀ (b : ℕ) : 0 ≤ C b := (hC b).tsum_eq ▸ tsum_nonneg fun a ↦ hG a b
  have henn : (∑' b : ℕ, ENNReal.ofReal (C b)) = ENNReal.ofReal (∑' a : ℕ, R a) := by
    have hCb (b : ℕ) : ENNReal.ofReal (C b) = ∑' a : ℕ, ENNReal.ofReal (G a b) := by
      rw [← (hC b).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hG a b) (hC b).summable]
    have hRa (a : ℕ) : (∑' b : ℕ, ENNReal.ofReal (G a b)) = ENNReal.ofReal (R a) := by
      rw [← (hR a).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hG a) (hR a).summable]
    simp_rw [hCb]; rw [tsum_comm]; simp_rw [hRa]
    exact (ENNReal.ofReal_tsum_of_nonneg hR₀ hR_sum).symm
  have hne : (∑' b : ℕ, ENNReal.ofReal (C b)) ≠ ∞ := henn ▸ ENNReal.ofReal_ne_top
  have hC_sum : Summable C := by
    simpa [ENNReal.toReal_ofReal (hC₀ _)] using ENNReal.summable_toReal hne
  rw [← ENNReal.ofReal_tsum_of_nonneg hC₀ hC_sum] at henn
  exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hC₀) (tsum_nonneg hR₀)).mp henn) ▸ hC_sum.hasSum

private lemma hasSum_antitone_jumps {lam : ℕ → ℝ} (hanti : Antitone lam)
    (hsum : Summable lam) (k : ℕ) :
    HasSum (fun m : ℕ ↦ if k ≤ m then lam m - lam (m + 1) else 0) (lam k) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun m ↦ by
    split_ifs
    · exact sub_nonneg.mpr (hanti (Nat.le_succ m))
    · exact le_rfl]
  have hpart : ∀ᶠ N in atTop,
      (∑ m ∈ range N, if k ≤ m then lam m - lam (m + 1) else 0) = lam k - lam N := by
    filter_upwards [eventually_ge_atTop k] with N hN
    induction N, hN using Nat.le_induction with
    | base => rw [sum_eq_zero (fun m hm ↦ by simp [not_le.mpr (mem_range.mp hm)]), sub_self]
    | succ N hN ih => rw [sum_range_succ, ih]; simp only [hN, ↓reduceIte]; ring
  exact Tendsto.congr' (hpart.mono fun _ h ↦ h.symm)
    (by simpa using tendsto_const_nhds.sub hsum.tendsto_atTop_zero)

private lemma tsum_weighted_prefix_identity {p S : ℕ → ℝ} (hp_sum : Summable p)
    (hS₀ : ∀ i, 0 ≤ S i) (hS₁ : ∀ i, S i ≤ 1) (m : ℕ) (hS_tot : HasSum S (m + 1 : ℝ)) :
    (∑ i ∈ range (m + 1), p i) - (∑' i : ℕ, p i * S i) =
      (∑ i ∈ range (m + 1), (p i - p m) * (1 - S i)) +
        ∑' j : ℕ, (p m - p (m + 1 + j)) * S (m + 1 + j) := by
  have hpS_sum : Summable fun i ↦ p i * S i :=
    .of_norm_bounded (g := fun i ↦ |p i|) hp_sum.abs fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS₀ i)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hS₁ i)
  have hS_tail : HasSum (fun j ↦ S (j + (m + 1))) ((m + 1 : ℝ) - ∑ i ∈ range (m + 1), S i) :=
    (hasSum_nat_add_iff (f := S) (m + 1)).mpr (by simpa [sub_add_cancel] using hS_tot)
  have hpS_tail : HasSum (fun j ↦ p (j + (m + 1)) * S (j + (m + 1)))
      ((∑' i : ℕ, p i * S i) - ∑ i ∈ range (m + 1), p i * S i) :=
    (hasSum_nat_add_iff (f := fun i ↦ p i * S i) (m + 1)).mpr
      (by simpa [sub_add_cancel] using hpS_sum.hasSum)
  have htail_eq : (∑' j : ℕ, (p m - p (m + 1 + j)) * S (m + 1 + j)) =
      p m * ((m + 1 : ℝ) - ∑ i ∈ range (m + 1), S i) -
        ((∑' i : ℕ, p i * S i) - ∑ i ∈ range (m + 1), p i * S i) :=
    (((hS_tail.mul_left (p m)).sub hpS_tail).congr_fun fun j ↦ by
      simp only [Nat.add_comm j (m + 1)]; ring).tsum_eq
  have hfin_eq : (∑ i ∈ range (m + 1), (p i - p m) * (1 - S i)) =
      (∑ i ∈ range (m + 1), p i) - (∑ i ∈ range (m + 1), p i * S i) -
        p m * ((m + 1 : ℝ) - ∑ i ∈ range (m + 1), S i) := by
    simp_rw [show ∀ i, (p i - p m) * (1 - S i) = p i - p i * S i - p m + p m * S i
      from fun _ ↦ by ring]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum]; push_cast; ring
  rw [hfin_eq, htail_eq]; ring

private lemma variationalDiagObjective_gap_formula {p : ℕ → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : Summable p) {A : H →L[ℝ] H} (φ : HilbertBasis ℕ ℝ H) {e : ℕ → H} {lam : ℕ → ℝ}
    (he : Orthonormal ℝ e) (hlam_anti : Antitone lam) (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hlam_sum : Summable lam) (hexp : ∀ x, HasSum (fun k ↦ (lam k * ⟪e k, x⟫_ℝ) • e k) (A x))
    {Q : H →L[ℝ] H} (hQ : Q ∈ unitary (H →L[ℝ] H)) :
    let S : ℕ → ℕ → ℝ := fun m i ↦ ∑ k ∈ range (m + 1), ⟪e k, Q (φ i)⟫_ℝ ^ 2
    (∀ m i, 0 ≤ S m i ∧ S m i ≤ 1) ∧ (∀ m, HasSum (S m) (m + 1 : ℝ)) ∧
    HasSum (fun m ↦ (lam m - lam (m + 1)) *
        ((∑ i ∈ range (m + 1), (p i - p m) * (1 - S m i)) +
          ∑' j : ℕ, (p m - p (m + 1 + j)) * S m (m + 1 + j)))
      ((∑' k : ℕ, p k * lam k) - variationalDiagObjective p A φ Q) := by
  obtain ⟨ψ, hψ⟩ := hilbertBasis_of_mem_unitary φ hQ
  let w : ℕ → ℕ → ℝ := fun i k ↦ ⟪e k, Q (φ i)⟫_ℝ ^ 2
  let S : ℕ → ℕ → ℝ := fun m i ↦ ∑ k ∈ range (m + 1), w i k
  let Δ : ℕ → ℝ := fun m ↦ lam m - lam (m + 1)
  have hΔ₀ (m : ℕ) : 0 ≤ Δ m := sub_nonneg.mpr (hlam_anti (Nat.le_succ m))
  have hS_bounds (m i : ℕ) : 0 ≤ S m i ∧ S m i ≤ 1 := by
    refine ⟨sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
    have hbessel := he.sum_inner_products_le (s := range (m + 1)) (x := Q (φ i))
    rw [← hψ i, ψ.orthonormal.1 i, one_pow] at hbessel
    exact (le_of_eq (sum_congr rfl fun k _ ↦ by rw [hψ i, Real.norm_eq_abs, sq_abs])).trans hbessel
  have hw_col (k : ℕ) : HasSum (fun i ↦ w i k) 1 := by
    have hp := ψ.hasSum_inner_mul_inner (e k) (e k)
    rw [real_inner_self_eq_norm_sq, he.1 k, one_pow] at hp
    exact hp.congr_fun fun i ↦ by dsimp only [w]; rw [hψ i, real_inner_comm (Q (φ i)) (e k), sq]
  have hS_tot (m : ℕ) : HasSum (S m) (m + 1 : ℝ) := by
    simpa [S] using hasSum_sum (s := range (m + 1)) fun k _ ↦ hw_col k
  have h_rhs : HasSum (fun m ↦ Δ m * ∑ k ∈ range (m + 1), p k) (∑' k : ℕ, p k * lam k) := by
    refine hasSum_comm_of_nonneg (G := fun k m ↦ if k ≤ m then p k * Δ m else 0)
      (fun k m ↦ by
        split_ifs
        · exact mul_nonneg (hp_nonneg k) (hΔ₀ m)
        · exact le_rfl)
      (fun k ↦ ((hasSum_antitone_jumps hlam_anti hlam_sum k).mul_left (p k)).congr_fun
        fun m ↦ by split_ifs <;> simp [Δ])
      (fun m ↦ ?_) (summable_mul_of_antitone hp_nonneg hp_sum hlam_anti hlam_nonneg)
    rw [show Δ m * ∑ k ∈ range (m + 1), p k =
        ∑ k ∈ range (m + 1), if k ≤ m then p k * Δ m else 0 by
      rw [mul_sum]
      exact sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hk), mul_comm]]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hnk : ¬ k ≤ m := not_le.mpr (not_lt.mp fun hlt ↦ hk (mem_range.mpr hlt)); simp [hnk]
  have h_inner (x : H) : HasSum (fun k ↦ lam k * ⟪e k, x⟫_ℝ ^ 2) ⟪x, A x⟫_ℝ :=
    ((hexp x).mapL (innerSL ℝ x)).congr_fun fun k ↦ by simp [real_inner_comm x (e k), sq, mul_assoc]
  have h_row_i (i : ℕ) :
      HasSum (fun m ↦ p i * (Δ m * S m i)) (p i * ⟪Q (φ i), A (Q (φ i))⟫_ℝ) := by
    suffices h1 : HasSum (fun m ↦ Δ m * S m i) ⟪Q (φ i), A (Q (φ i))⟫_ℝ from h1.mul_left (p i)
    have hsum_k := h_inner (Q (φ i)); rw [← hsum_k.tsum_eq]
    refine hasSum_comm_of_nonneg (G := fun k m ↦ if k ≤ m then Δ m * w i k else 0)
      (fun k m ↦ by
        split_ifs
        · exact mul_nonneg (hΔ₀ m) (sq_nonneg _)
        · exact le_rfl)
      (fun k ↦ ((hasSum_antitone_jumps hlam_anti hlam_sum k).mul_right (w i k)).congr_fun
        fun m ↦ by split_ifs <;> simp [Δ])
      (fun m ↦ ?_) hsum_k.summable
    rw [show Δ m * S m i = ∑ k ∈ range (m + 1), if k ≤ m then Δ m * w i k else 0 by
      simp only [S, mul_sum]
      exact sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hk)]]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hnk : ¬ k ≤ m := not_le.mpr (not_lt.mp fun hlt ↦ hk (mem_range.mpr hlt)); simp [hnk]
  have h_obj_sum : Summable fun i ↦ p i * ⟪Q (φ i), A (Q (φ i))⟫_ℝ := by
    refine .of_nonneg_of_le
      (fun i ↦ mul_nonneg (hp_nonneg i)
        ((h_inner _).tsum_eq ▸ tsum_nonneg fun k ↦ mul_nonneg (hlam_nonneg k) (sq_nonneg _)))
      (fun i ↦ mul_le_mul_of_nonneg_left ?_ (hp_nonneg i)) (hp_sum.mul_right (lam 0))
    have hle : (∑' k, lam k * w i k) ≤ ∑' k, lam 0 * w i k :=
      Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hlam_anti (Nat.zero_le k))
        (sq_nonneg _)) (h_inner (Q (φ i))).summable
        ((he.inner_products_summable (x := Q (φ i))).congr
          (fun k ↦ by rw [Real.norm_eq_abs, sq_abs]) |>.mul_left (lam 0))
    rw [(h_inner (Q (φ i))).tsum_eq, tsum_mul_left] at hle
    have hb := he.tsum_inner_products_le (x := Q (φ i))
    rw [← hψ i, ψ.orthonormal.1 i, one_pow] at hb
    exact hle.trans (mul_le_of_le_one_right (hlam_nonneg 0)
      ((le_of_eq (tsum_congr fun k ↦ by rw [hψ i, Real.norm_eq_abs, sq_abs])).trans hb))
  have h_lhs : HasSum (fun m ↦ Δ m * ∑' i : ℕ, p i * S m i) (variationalDiagObjective p A φ Q) := by
    rw [variationalDiagObjective_def]
    refine hasSum_comm_of_nonneg (G := fun i m ↦ p i * (Δ m * S m i))
      (fun i m ↦ mul_nonneg (hp_nonneg i) (mul_nonneg (hΔ₀ m) (hS_bounds m i).1))
      h_row_i (fun m ↦ ?_) h_obj_sum
    have hpS_sum : Summable fun i ↦ p i * S m i :=
      .of_nonneg_of_le (fun i ↦ mul_nonneg (hp_nonneg i) (hS_bounds m i).1)
        (fun i ↦ mul_le_of_le_one_right (hp_nonneg i) (hS_bounds m i).2) hp_sum
    exact (hpS_sum.hasSum.mul_left (Δ m)).congr_fun fun i ↦ by ring
  refine ⟨hS_bounds, hS_tot, (h_rhs.sub h_lhs).congr_fun fun m ↦ ?_⟩
  rw [← mul_sub, tsum_weighted_prefix_identity hp_sum (fun i ↦ (hS_bounds m i).1)
    (fun i ↦ (hS_bounds m i).2) m (hS_tot m)]

private lemma variationalDiagObjective_le_eigenvalue_sum_of_mem_unitary {p : ℕ → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : Summable p) {A : H →L[ℝ] H}
    (φ : HilbertBasis ℕ ℝ H) {e : ℕ → H} {lam : ℕ → ℝ} (he : Orthonormal ℝ e)
    (hlam_anti : Antitone lam) (hlam_nonneg : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam)
    (hexp : ∀ x, HasSum (fun k ↦ (lam k * ⟪e k, x⟫_ℝ) • e k) (A x))
    {Q : H →L[ℝ] H} (hQ : Q ∈ unitary (H →L[ℝ] H)) :
    variationalDiagObjective p A φ Q ≤ ∑' k : ℕ, p k * lam k := by
  obtain ⟨hS_bounds, -, hgap⟩ := variationalDiagObjective_gap_formula hp_nonneg hp_sum φ
    he hlam_anti hlam_nonneg hlam_sum hexp hQ
  rw [← sub_nonneg, ← hgap.tsum_eq]
  exact tsum_nonneg fun m ↦ mul_nonneg (sub_nonneg.mpr (hlam_anti (Nat.le_succ m)))
    (add_nonneg (sum_nonneg fun i hi ↦ mul_nonneg
      (sub_nonneg.mpr (hp_anti (Nat.lt_succ_iff.mp (mem_range.mp hi))))
      (sub_nonneg.mpr (hS_bounds m i).2))
      (tsum_nonneg fun j ↦ mul_nonneg (sub_nonneg.mpr (hp_anti (by omega)))
        (hS_bounds m (m + 1 + j)).1))

/-- **Infinite-dimensional von Neumann / Abel trace upper bound** for `Q ∈ soHS H`. -/
theorem variationalDiagObjective_le_eigenvalue_sum {p : ℕ → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : Summable p) {A : H →L[ℝ] H}
    (φ : HilbertBasis ℕ ℝ H) {e : ℕ → H} {lam : ℕ → ℝ} (he : Orthonormal ℝ e)
    (hlam_anti : Antitone lam) (hlam_nonneg : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam)
    (hexp : ∀ x, HasSum (fun k ↦ (lam k * ⟪e k, x⟫_ℝ) • e k) (A x)) {Q : H →L[ℝ] H}
    (hQ : Q ∈ soHS H) : variationalDiagObjective p A φ Q ≤ ∑' k : ℕ, p k * lam k :=
  variationalDiagObjective_le_eigenvalue_sum_of_mem_unitary hp_anti hp_nonneg hp_sum φ
    he hlam_anti hlam_nonneg hlam_sum hexp (mem_unitary_of_mem_soHS hQ)

private lemma sum_range_le_variationalDiagObjective_of_prefix {p : ℕ → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : Summable p) {A : H →L[ℝ] H} (hA_pos : A.IsPositive)
    (φ : HilbertBasis ℕ ℝ H) {e : ℕ → H} {lam : ℕ → ℝ} (he : Orthonormal ℝ e)
    (heig : ∀ k, A (e k) = lam k • e k) {Q : H →L[ℝ] H} (hQ_hs : Q ∈ soHS H) {M : ℕ}
    (hQ_eq : ∀ k ≤ M, Q (φ k) = e k) :
    (∑ k ∈ range (M + 1), p k * lam k) ≤ variationalDiagObjective p A φ Q := by
  rw [variationalDiagObjective_def]
  have hobj_sum : Summable fun i ↦ p i * ⟪Q (φ i), A (Q (φ i))⟫_ℝ := by
    refine .of_nonneg_of_le (fun i ↦ mul_nonneg (hp_nonneg i) (hA_pos.inner_nonneg_right _))
      (fun i ↦ mul_le_mul_of_nonneg_left ?_ (hp_nonneg i)) (hp_sum.mul_right ‖A‖)
    calc ⟪Q (φ i), A (Q (φ i))⟫_ℝ ≤ ‖Q (φ i)‖ * ‖A (Q (φ i))‖ := real_inner_le_norm _ _
      _ ≤ ‖Q (φ i)‖ * (‖A‖ * ‖Q (φ i)‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ := by rw [norm_of_mem_soHS hQ_hs, φ.orthonormal.1 i]; ring
  refine le_trans (le_of_eq (sum_congr rfl fun k hk ↦ ?_))
    (hobj_sum.sum_le_tsum (range (M + 1)) fun i _ ↦
      mul_nonneg (hp_nonneg i) (hA_pos.inner_nonneg_right _))
  rw [hQ_eq k (Nat.lt_succ_iff.mp (mem_range.mp hk)), heig k, inner_smul_right,
    real_inner_self_eq_norm_sq, he.1 k, one_pow, mul_one]

/-- **Supremum value over `soHS H`:** `sSup (variationalDiagObjective p A φ '' soHS H)` equals
`∑' k : ℕ, p k * lam k` for positive `A` (`A.IsPositive`) and antitone summable `p ≥ 0`. -/
theorem sSup_variationalDiagObjective_eq {p : ℕ → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : Summable p) {A : H →L[ℝ] H}
    (hA_pos : A.IsPositive) (φ : HilbertBasis ℕ ℝ H) {e : ℕ → H} {lam : ℕ → ℝ}
    (he : Orthonormal ℝ e) (hlam_anti : Antitone lam) (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hlam_sum : Summable lam) (heig : ∀ k, A (e k) = lam k • e k)
    (hexp : ∀ x, HasSum (fun k ↦ (lam k * ⟪e k, x⟫_ℝ) • e k) (A x)) :
    sSup (variationalDiagObjective p A φ '' soHS H) = ∑' k : ℕ, p k * lam k := by
  have hbdd : BddAbove (variationalDiagObjective p A φ '' soHS H) :=
    ⟨∑' k, p k * lam k, fun _ ⟨Q, hQ, h⟩ ↦ h ▸
      variationalDiagObjective_le_eigenvalue_sum hp_anti hp_nonneg hp_sum φ
        he hlam_anti hlam_nonneg hlam_sum hexp hQ⟩
  refine le_antisymm (csSup_le ⟨_, 1, one_mem_soHS, rfl⟩ fun _ ⟨Q, hQ, h_eq⟩ ↦
    h_eq ▸ variationalDiagObjective_le_eigenvalue_sum hp_anti hp_nonneg hp_sum φ
      he hlam_anti hlam_nonneg hlam_sum hexp hQ) ?_
  refine (summable_mul_of_antitone hp_nonneg hp_sum hlam_anti hlam_nonneg).tsum_le_of_sum_range_le
    fun N ↦ ?_
  rcases N with _ | M
  · simp only [range_zero, sum_empty]
    have h1_nn : 0 ≤ variationalDiagObjective p A φ 1 := by
      rw [variationalDiagObjective_def]
      exact tsum_nonneg fun i ↦ mul_nonneg (hp_nonneg i) (hA_pos.inner_nonneg_right _)
    exact h1_nn.trans (le_csSup hbdd ⟨1, one_mem_soHS, rfl⟩)
  · obtain ⟨Q, hQ_fin, hQ_eq⟩ := exists_mem_soFin_apply_hilbertBasis_eq φ he M
    have hQ_hs : Q ∈ soHS H := soFin_subset_soHS hQ_fin
    exact (sum_range_le_variationalDiagObjective_of_prefix hp_nonneg hp_sum hA_pos φ
      he heig hQ_hs hQ_eq).trans (le_csSup hbdd ⟨Q, hQ_hs, rfl⟩)

private lemma eig_of_mem_unitary_of_eq_tsum {p : ℕ → ℝ} (hp_strict : StrictAnti p)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : Summable p) {A : H →L[ℝ] H} (φ : HilbertBasis ℕ ℝ H)
    {e : ℕ → H} {lam : ℕ → ℝ} (he : Orthonormal ℝ e) (hlam_anti : Antitone lam)
    (hlam_nonneg : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) (heig : ∀ k, A (e k) = lam k • e k)
    (hexp : ∀ x, HasSum (fun k ↦ (lam k * ⟪e k, x⟫_ℝ) • e k) (A x))
    {Q_opt : H →L[ℝ] H} (hQ_unit : Q_opt ∈ unitary (H →L[ℝ] H))
    (h_eq : variationalDiagObjective p A φ Q_opt = ∑' k : ℕ, p k * lam k) :
    ∀ i : ℕ, A (Q_opt (φ i)) = lam i • Q_opt (φ i) := by
  have hp_anti : Antitone p := hp_strict.antitone
  have hp_nonneg (i : ℕ) : 0 ≤ p i := (hp_pos i).le
  obtain ⟨hS_bounds, hS_tot, hgap⟩ := variationalDiagObjective_gap_formula hp_nonneg hp_sum φ
    he hlam_anti hlam_nonneg hlam_sum hexp hQ_unit
  let S : ℕ → ℕ → ℝ := fun m i ↦ ∑ k ∈ range (m + 1), ⟪e k, Q_opt (φ i)⟫_ℝ ^ 2
  have hgap_zero : (∑' m : ℕ, (lam m - lam (m + 1)) *
      ((∑ i ∈ range (m + 1), (p i - p m) * (1 - S m i)) +
        ∑' j : ℕ, (p m - p (m + 1 + j)) * S m (m + 1 + j))) = 0 := by
    rw [hgap.tsum_eq, h_eq, sub_self]
  have hterm_nn (m : ℕ) : 0 ≤ (lam m - lam (m + 1)) *
      ((∑ i ∈ range (m + 1), (p i - p m) * (1 - S m i)) +
        ∑' j : ℕ, (p m - p (m + 1 + j)) * S m (m + 1 + j)) :=
    mul_nonneg (sub_nonneg.mpr (hlam_anti (Nat.le_succ m)))
      (add_nonneg (sum_nonneg fun i hi ↦ mul_nonneg
        (sub_nonneg.mpr (hp_anti (Nat.lt_succ_iff.mp (mem_range.mp hi))))
        (sub_nonneg.mpr (hS_bounds m i).2))
        (tsum_nonneg fun j ↦ mul_nonneg (sub_nonneg.mpr (hp_anti (by omega)))
          (hS_bounds m (m + 1 + j)).1))
  have hjump (m : ℕ) (hm : lam (m + 1) < lam m) :
      (∀ i ≤ m, S m i = 1) ∧ (∀ i > m, S m i = 0) := by
    have hm_zero := eq_zero_of_tsum_eq_zero hgap.summable hterm_nn hgap_zero m
    have hdiff_zero := (mul_eq_zero.mp hm_zero).resolve_left (sub_pos.mpr hm).ne'
    have h1_nn : 0 ≤ ∑ i ∈ range (m + 1), (p i - p m) * (1 - S m i) :=
      sum_nonneg fun i hi ↦ mul_nonneg
        (sub_nonneg.mpr (hp_anti (Nat.lt_succ_iff.mp (mem_range.mp hi))))
        (sub_nonneg.mpr (hS_bounds m i).2)
    have htail_nn (k : ℕ) : 0 ≤ (p m - p (m + 1 + k)) * S m (m + 1 + k) :=
      mul_nonneg (sub_nonneg.mpr (hp_anti (by omega))) (hS_bounds m (m + 1 + k)).1
    have h2_nn : 0 ≤ ∑' j : ℕ, (p m - p (m + 1 + j)) * S m (m + 1 + j) := tsum_nonneg htail_nn
    have htail_zero : (∑' j : ℕ, (p m - p (m + 1 + j)) * S m (m + 1 + j)) = 0 := by linarith
    have htail_summable : Summable fun j ↦ (p m - p (m + 1 + j)) * S m (m + 1 + j) :=
      .of_nonneg_of_le htail_nn
        (fun j ↦ mul_le_mul_of_nonneg_right (sub_le_self _ (hp_nonneg _)) (hS_bounds m _).1)
        ((((summable_nat_add_iff (m + 1)).mpr (hS_tot m).summable).congr
          fun j ↦ by rw [Nat.add_comm]).mul_left (p m))
    have hgt (i : ℕ) (hi : m < i) : S m i = 0 := by
      have hj0 := eq_zero_of_tsum_eq_zero htail_summable htail_nn htail_zero (i - (m + 1))
      rw [show m + 1 + (i - (m + 1)) = i by omega] at hj0
      exact (mul_eq_zero.mp hj0).resolve_left (sub_pos.mpr (hp_strict hi)).ne'
    refine ⟨fun i hi ↦ ?_, hgt⟩
    have hsum_m : (∑ k ∈ range (m + 1), S m k) = (m + 1 : ℝ) :=
      (hasSum_sum_of_ne_finset_zero fun k hk ↦
        hgt k (not_lt.mp fun hlt ↦ hk (mem_range.mpr hlt))).unique (hS_tot m)
    have hones : (∑ k ∈ range (m + 1), (1 - S m k)) = 0 := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hsum_m]; push_cast; ring
    linarith [(sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (hS_bounds m k).2).mp hones i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  have horth_gt {k i : ℕ} (hgt : lam i < lam k) : ⟪e k, Q_opt (φ i)⟫_ℝ = 0 := by
    have hki : k < i := not_le.mp fun hle ↦ (hlam_anti hle).not_gt hgt
    have hex_jump : ∃ m, k ≤ m ∧ m < i ∧ lam (m + 1) < lam m := by
      by_contra hno; simp only [not_exists, not_and, not_lt] at hno
      have hconst : ∀ n, k ≤ n → n ≤ i → lam k ≤ lam n := fun n hkn hni ↦ by
        induction n, hkn using Nat.le_induction with
        | base => exact le_rfl
        | succ n hkn ih => exact (ih (Nat.le_of_succ_le hni)).trans (hno n hkn hni)
      exact hgt.not_ge (hconst i hki.le le_rfl)
    obtain ⟨m, hkm, hmi, hm_lt⟩ := hex_jump
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
      ((hjump m hm_lt).2 i hmi) k (mem_range.mpr (Nat.lt_succ_of_le hkm)))
  intro i
  let u := Q_opt (φ i)
  have hu_norm : ‖u‖ = 1 := by rw [norm_of_mem_unitary hQ_unit, φ.orthonormal.1 i]
  rcases (hlam_nonneg i).eq_or_lt with hlam_zero | hlam_pos
  · rw [← hlam_zero, zero_smul]
    have hterm0 (k : ℕ) : (lam k * ⟪e k, u⟫_ℝ) • e k = 0 := by
      rcases (hlam_nonneg k).eq_or_lt with hk0 | hkpos
      · simp [← hk0]
      · have h0 : ⟪e k, u⟫_ℝ = 0 := horth_gt (hlam_zero.symm.trans_lt hkpos); simp [h0]
    exact (hexp u).unique (by simp [hterm0])
  · have hex_drop : ∃ n, i < n ∧ lam n < lam i := by
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (hlam_sum.tendsto_atTop_zero.eventually_lt_const hlam_pos)
      exact ⟨max (i + 1) N, by omega, hN _ (le_max_right _ _)⟩
    classical
    let n₀ := Nat.find hex_drop; have hn₀_spec : i < n₀ ∧ lam n₀ < lam i := Nat.find_spec hex_drop
    let m₂ := n₀ - 1; have him₂ : i ≤ m₂ := by omega
    have hm₂_eq : lam m₂ = lam i := by
      refine le_antisymm (hlam_anti him₂) ?_
      rcases him₂.eq_or_lt with heq_im | hlt
      · rw [heq_im]
      · exact not_lt.mp fun hlt' ↦ Nat.find_min hex_drop (by omega) ⟨hlt, hlt'⟩
    have hm₂_jump : lam (m₂ + 1) < lam m₂ := by
      rw [show m₂ + 1 = n₀ by omega, hm₂_eq]; exact hn₀_spec.2
    have hSm₂ : S m₂ i = 1 := (hjump m₂ hm₂_jump).1 i him₂
    let v : H := ∑ k ∈ range (m₂ + 1), ⟪e k, u⟫_ℝ • e k
    have huv_sq : ‖u - v‖ ^ 2 = 0 := by
      have hv_inner : ⟪u, v⟫_ℝ = S m₂ i := by
        simp only [v, S, inner_sum, inner_smul_right]
        exact sum_congr rfl fun k _ ↦ by rw [real_inner_comm u (e k), ← sq]
      have hv_sq : ‖v‖ ^ 2 = S m₂ i := by
        rw [← real_inner_self_eq_norm_sq v, he.inner_sum]
        exact sum_congr rfl fun k _ ↦ by simp [u, sq]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm u v, real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v,
        hu_norm, hv_inner, hv_sq, hSm₂]; ring
    have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp huv_sq))
    calc A u = ∑ k ∈ range (m₂ + 1), (⟪e k, u⟫_ℝ * lam k) • e k := by
          (conv_lhs => rw [huv]); simp only [v, map_sum, map_smul]
          exact sum_congr rfl fun k _ ↦ by rw [heig k, smul_smul]
      _ = ∑ k ∈ range (m₂ + 1), (⟪e k, u⟫_ℝ * lam i) • e k :=
          sum_congr rfl fun k hk ↦ by
            rcases (hm₂_eq ▸ hlam_anti (Nat.lt_succ_iff.mp (mem_range.mp hk))).eq_or_lt with h1 | h2
            · rw [← h1]
            · rw [horth_gt h2, zero_mul, zero_mul]
      _ = lam i • u := by (conv_rhs => rw [huv]); simp [v, smul_sum, smul_smul, mul_comm]

/-- **Theorem 2 (`\label{thm:diagonalization}`, Eq. 7): Variational Operator Diagonalization.**
Any maximizer `Q_opt ∈ soHS H` under positive trace-class `A` and strictly decreasing positive
probability weights `p` maps `φ` to eigenfunctions of `A` with antitone eigenvalues `lam ≥ 0`. -/
theorem variational_diagonalization_eigenvectors {A : H →L[ℝ] H} (hA_pos : A.IsPositive)
    (hA_tr : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {p : ℕ → ℝ} (hp_strict : StrictAnti p) (hp_pos : ∀ i, 0 < p i) (hp_hasSum : HasSum p 1)
    (φ : HilbertBasis ℕ ℝ H) {Q_opt : H →L[ℝ] H} (hQ_mem : Q_opt ∈ soHS H)
    (hQ_max : ∀ Q ∈ soHS H,
      variationalDiagObjective p A φ Q ≤ variationalDiagObjective p A φ Q_opt) :
    ∃ lam : ℕ → ℝ, Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
      ∀ i : ℕ, A (Q_opt (φ i)) = lam i • Q_opt (φ i) := by
  obtain ⟨e, lam, he, hlam_anti, hlam_nonneg, heig, hexp, _, hlam_sum, _, _⟩ :=
    exists_spectral_expansion_of_psd_traceClass φ hA_pos hA_tr
  have h_sup := sSup_variationalDiagObjective_eq hp_strict.antitone (fun i ↦ (hp_pos i).le)
    hp_hasSum.summable hA_pos φ he hlam_anti hlam_nonneg hlam_sum heig hexp
  have h_eq : variationalDiagObjective p A φ Q_opt = ∑' k : ℕ, p k * lam k :=
    le_antisymm (variationalDiagObjective_le_eigenvalue_sum hp_strict.antitone
        (fun i ↦ (hp_pos i).le) hp_hasSum.summable φ he hlam_anti hlam_nonneg hlam_sum hexp hQ_mem)
      (h_sup ▸ csSup_le ⟨_, 1, one_mem_soHS, rfl⟩ fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hQ_max Q hQ)
  exact ⟨lam, hlam_anti, hlam_nonneg, eig_of_mem_unitary_of_eq_tsum hp_strict hp_pos
    hp_hasSum.summable φ he hlam_anti hlam_nonneg hlam_sum heig hexp
    (mem_unitary_of_mem_soHS hQ_mem) h_eq⟩

end VariationalBoundsAndRigidity

section AttainmentWitnessAndCounterexample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Unitary variational diagonalization, rigidity, and attainment characterization.**
The `unitary` and `soHS` suprema coincide, every unitary maximizer aligns `φ` with eigenvectors of
`A`, and a unitary maximizer exists iff `ker A = ⊥ ∨ FiniteDimensional ℝ (range A)`. -/
theorem exists_unitary_maximizer_variationalDiagObjective {A : H →L[ℝ] H} (hA_pos : A.IsPositive)
    (hA_tr : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {p : ℕ → ℝ} (hp_strict : StrictAnti p) (hp_pos : ∀ i, 0 < p i) (hp_hasSum : HasSum p 1)
    (φ : HilbertBasis ℕ ℝ H) :
    sSup (variationalDiagObjective p A φ '' unitary (H →L[ℝ] H)) =
      sSup (variationalDiagObjective p A φ '' soHS H) ∧
    (∀ Q_opt ∈ unitary (H →L[ℝ] H),
      (∀ Q ∈ unitary (H →L[ℝ] H),
        variationalDiagObjective p A φ Q ≤ variationalDiagObjective p A φ Q_opt) →
      ∀ i : ℕ, A (Q_opt (φ i)) = (A.singularValue i : ℝ) • Q_opt (φ i)) ∧
    ((∃ U ∈ unitary (H →L[ℝ] H),
        variationalDiagObjective p A φ U = sSup (variationalDiagObjective p A φ '' soHS H) ∧
        (∀ Q ∈ unitary (H →L[ℝ] H),
          variationalDiagObjective p A φ Q ≤ variationalDiagObjective p A φ U) ∧
        ∀ i : ℕ, A (U (φ i)) = (A.singularValue i : ℝ) • U (φ i)) ↔
      LinearMap.ker (A : H →ₗ[ℝ] H) = ⊥ ∨
        FiniteDimensional ℝ (LinearMap.range (A : H →ₗ[ℝ] H))) := by
  have hp_anti : Antitone p := hp_strict.antitone; have hp_sum : Summable p := hp_hasSum.summable
  have hp_nonneg (i : ℕ) : 0 ≤ p i := (hp_pos i).le
  have h1_u : (1 : H →L[ℝ] H) ∈ unitary (H →L[ℝ] H) := mem_unitary_of_mem_soHS one_mem_soHS
  obtain ⟨e, lam, he, hlam_anti, hlam_nonneg, heig, hexp, _, hlam_sum, _, hlam_sing⟩ :=
    exists_spectral_expansion_of_psd_traceClass φ hA_pos hA_tr
  have h_sup_hs := sSup_variationalDiagObjective_eq hp_anti hp_nonneg hp_sum hA_pos φ
    he hlam_anti hlam_nonneg hlam_sum heig hexp
  have hbdd_u : BddAbove (variationalDiagObjective p A φ '' unitary (H →L[ℝ] H)) :=
    ⟨∑' k, p k * lam k, fun _ ⟨Q, hQ, h⟩ ↦ h ▸
      variationalDiagObjective_le_eigenvalue_sum_of_mem_unitary hp_anti hp_nonneg hp_sum φ
        he hlam_anti hlam_nonneg hlam_sum hexp hQ⟩
  have h_sup_u : sSup (variationalDiagObjective p A φ '' unitary (H →L[ℝ] H)) =
      ∑' k : ℕ, p k * lam k :=
    le_antisymm (csSup_le ⟨_, 1, h1_u, rfl⟩ fun _ ⟨Q, hQ, h⟩ ↦ h ▸
        variationalDiagObjective_le_eigenvalue_sum_of_mem_unitary hp_anti hp_nonneg hp_sum φ
          he hlam_anti hlam_nonneg hlam_sum hexp hQ)
      (h_sup_hs ▸ csSup_le_csSup hbdd_u ⟨_, 1, one_mem_soHS, rfl⟩
        (Set.image_mono fun _ ↦ mem_unitary_of_mem_soHS))
  refine ⟨h_sup_u.trans h_sup_hs.symm, fun Q_opt hQ_u hQ_max i ↦ ?_, ⟨?_, ?_⟩⟩
  · have h_eq : variationalDiagObjective p A φ Q_opt = ∑' k : ℕ, p k * lam k :=
      le_antisymm (variationalDiagObjective_le_eigenvalue_sum_of_mem_unitary hp_anti hp_nonneg
          hp_sum φ he hlam_anti hlam_nonneg hlam_sum hexp hQ_u)
        (h_sup_u ▸ csSup_le ⟨_, 1, h1_u, rfl⟩ fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hQ_max Q hQ)
    rw [← hlam_sing i]
    exact eig_of_mem_unitary_of_eq_tsum hp_strict hp_pos hp_sum φ
      he hlam_anti hlam_nonneg hlam_sum heig hexp hQ_u h_eq i
  · rintro ⟨U, hU_u, -, -, hU_eig⟩
    by_cases hker : LinearMap.ker (A : H →ₗ[ℝ] H) = ⊥
    · exact Or.inl hker
    · refine Or.inr ?_
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      obtain ⟨ψ, hψ⟩ := hilbertBasis_of_mem_unitary φ hU_u; have hAv : A v = 0 := hv_ker
      have hψ_eig (i : ℕ) : A (ψ i) = lam i • ψ i := by rw [hψ i, hU_eig i, ← hlam_sing i]
      have hex_zero : ∃ m : ℕ, lam m = 0 := by
        by_contra hno; push Not at hno
        have horth (i : ℕ) : ⟪ψ i, v⟫_ℝ = 0 := by
          have h0 : lam i * ⟪ψ i, v⟫_ℝ = 0 := by
            calc lam i * ⟪ψ i, v⟫_ℝ = ⟪A (ψ i), v⟫_ℝ := by
                  rw [hψ_eig i, inner_smul_left, conj_trivial]
              _ = ⟪ψ i, A v⟫_ℝ := hA_pos.inner_left_eq_inner_right (ψ i) v
              _ = 0 := by rw [hAv, inner_zero_right]
          exact (mul_eq_zero.mp h0).resolve_left (hno i)
        have hrepr : ψ.repr v = 0 := by ext i; simp [ψ.repr_apply_apply, horth i]
        exact hv_ne (ψ.repr.injective (by simp [hrepr]))
      obtain ⟨m, hm0⟩ := hex_zero
      let W : Submodule ℝ H := Submodule.span ℝ (ψ '' ↑(range m))
      have : FiniteDimensional ℝ W :=
        FiniteDimensional.span_of_finite ℝ ((range m).finite_toSet.image ψ)
      refine Submodule.finiteDimensional_of_le (S₂ := W) ?_
      rintro _ ⟨x, rfl⟩; change A x ∈ W
      have hAx_sum : HasSum (fun i : ℕ ↦ (⟪ψ i, x⟫_ℝ * lam i) • ψ i) (A x) :=
        ((ψ.hasSum_repr x).mapL A).congr_fun fun i ↦ by
          rw [ψ.repr_apply_apply, map_smul, hψ_eig i, smul_smul]
      have hAx_fin : HasSum (fun i : ℕ ↦ (⟪ψ i, x⟫_ℝ * lam i) • ψ i)
          (∑ i ∈ range m, (⟪ψ i, x⟫_ℝ * lam i) • ψ i) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ by
          have hmi : m ≤ i := not_lt.mp fun hlt ↦ hi (mem_range.mpr hlt)
          rw [le_antisymm (hm0 ▸ hlam_anti hmi) (hlam_nonneg i), mul_zero, zero_smul]
      rw [hAx_sum.unique hAx_fin]
      exact sum_mem fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro hker_or_fin
    obtain ⟨ψ, hψ_eig⟩ :=
      exists_antitone_hilbertBasis_eigenvectors_of_psd_traceClass φ hA_pos hA_tr hker_or_fin
    let Uiso : H ≃ₗᵢ[ℝ] H := φ.repr.trans ψ.repr.symm
    let U : H →L[ℝ] H := Uiso.toLinearIsometry.toContinuousLinearMap
    let Uinv : H →L[ℝ] H := Uiso.symm.toLinearIsometry.toContinuousLinearMap
    have hadj : ContinuousLinearMap.adjoint U = Uinv := by
      symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
      change ⟪Uiso.symm x, y⟫_ℝ = ⟪x, Uiso y⟫_ℝ
      rw [← Uiso.inner_map_map (Uiso.symm x) y, Uiso.apply_symm_apply]
    have hU_u : U ∈ unitary (H →L[ℝ] H) := by
      rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]
      refine ⟨?_, ?_⟩ <;> (ext x; simp [U, Uinv, ContinuousLinearMap.mul_def])
    have hU_φ (i : ℕ) : U (φ i) = ψ i := by
      have hφi : φ.repr (φ i) = lp.single 2 i (1 : ℝ) :=
        φ.repr.symm.injective (by rw [φ.repr.symm_apply_apply, φ.repr_symm_single])
      change ψ.repr.symm (φ.repr (φ i)) = ψ i; rw [hφi, ψ.repr_symm_single]
    have hU_val : variationalDiagObjective p A φ U = ∑' k : ℕ, p k * lam k := by
      rw [variationalDiagObjective_def]; refine tsum_congr fun i ↦ ?_
      rw [hU_φ i, hψ_eig i, ← hlam_sing i, inner_smul_right, real_inner_self_eq_norm_sq,
        ψ.orthonormal.1 i, one_pow, mul_one]
    exact ⟨U, hU_u, hU_val.trans h_sup_hs.symm, fun Q hQ ↦
      hU_val ▸ variationalDiagObjective_le_eigenvalue_sum_of_mem_unitary hp_anti hp_nonneg hp_sum φ
        he hlam_anti hlam_nonneg hlam_sum hexp hQ, fun i ↦ by rw [hU_φ i, hψ_eig i]⟩

/-- **Unconditional `soFin H` maximizing sequence** converging to the `soHS H` supremum and
stabilizing componentwise to the ordered eigenvectors of `A`. -/
theorem exists_soFin_maximizing_seq_variationalDiagObjective {A : H →L[ℝ] H} (hA_pos : A.IsPositive)
    (hA_tr : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {p : ℕ → ℝ} (hp_anti : Antitone p) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : Summable p)
    (φ : HilbertBasis ℕ ℝ H) :
    ∃ Q_seq : ℕ → H →L[ℝ] H, (∀ n, Q_seq n ∈ soFin H) ∧
      Tendsto (fun n ↦ variationalDiagObjective p A φ (Q_seq n))
        atTop (𝓝 (sSup (variationalDiagObjective p A φ '' soHS H))) ∧
      ∃ (e : ℕ → H) (lam : ℕ → ℝ),
        Orthonormal ℝ e ∧ Antitone lam ∧ (∀ k, 0 ≤ lam k) ∧ (∀ k, A (e k) = lam k • e k) ∧
        ∀ i n, i ≤ n → Q_seq n (φ i) = e i := by
  obtain ⟨e, lam, he, hlam_anti, hlam_nonneg, heig, hexp, _, hlam_sum, _, _⟩ :=
    exists_spectral_expansion_of_psd_traceClass φ hA_pos hA_tr
  choose Q_seq hQ_fin hQ_eq using fun n ↦ exists_mem_soFin_apply_hilbertBasis_eq φ he n
  have h_sup := sSup_variationalDiagObjective_eq hp_anti hp_nonneg hp_sum hA_pos φ
    he hlam_anti hlam_nonneg hlam_sum heig hexp
  have hplam_sum := summable_mul_of_antitone hp_nonneg hp_sum hlam_anti hlam_nonneg
  refine ⟨Q_seq, hQ_fin, ?_, e, lam, he, hlam_anti, hlam_nonneg, heig, fun i n h ↦ hQ_eq n i h⟩
  rw [h_sup]; exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hplam_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) tendsto_const_nhds
    (fun n ↦ sum_range_le_variationalDiagObjective_of_prefix hp_nonneg hp_sum hA_pos φ
      he heig (soFin_subset_soHS (hQ_fin n)) (hQ_eq n))
    fun n ↦ variationalDiagObjective_le_eigenvalue_sum hp_anti hp_nonneg hp_sum φ
      he hlam_anti hlam_nonneg hlam_sum hexp (soFin_subset_soHS (hQ_fin n))

private lemma geometric_half_weights :
    StrictAnti (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) ∧
    (∀ i : ℕ, 0 < (1 / 2 : ℝ) ^ (i + 1)) ∧ HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) 1 := by
  refine ⟨strictAnti_nat_of_succ_lt fun i ↦ ?_, fun i ↦ pow_pos (by norm_num) _, ?_⟩
  · rw [pow_succ']; linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (i + 1)]
  · have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at h
    exact h.congr_fun fun i ↦ by rw [pow_succ']

/-- **Non-vacuity witness for Theorem 2 (`variational_diagonalization_eigenvectors`):** explicit
non-zero positive trace-class `A`, weights `p`, and `Q_opt ∈ soHS H` (`Q_opt ≠ 1`) attaining the
supremum on `soHS H`. -/
theorem exists_nontrivial_soHS_maximizer_witness (φ : HilbertBasis ℕ ℝ H) :
    ∃ (A : H →L[ℝ] H) (p : ℕ → ℝ) (Q_opt : H →L[ℝ] H),
      A.IsPositive ∧
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule ∧
      A ≠ 0 ∧ StrictAnti p ∧ (∀ i, 0 < p i) ∧ HasSum p 1 ∧ Q_opt ∈ soHS H ∧ Q_opt ≠ 1 ∧
      ∀ Q ∈ soHS H, variationalDiagObjective p A φ Q ≤ variationalDiagObjective p A φ Q_opt := by
  obtain ⟨hp_strict, hp_pos, hp_hasSum⟩ := geometric_half_weights
  let K : H →L[ℝ] H := (Real.pi / 4) • rankTwoSkewOp (φ 1) (φ 0)
  let p : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1); let Q_opt : H →L[ℝ] H := NormedSpace.exp K
  have hQ_mem : Q_opt ∈ soHS H := mem_soHS_iff.mpr
    ⟨K, (isSkewAdjoint_rankTwoSkewOp _ _).smul _, (isHilbertSchmidt_rankTwoSkewOp _ _).smul _, rfl⟩
  have hQ_ne : Q_opt ≠ 1 := fun h1 ↦ by
    have h01 : ⟪φ 0, φ 1⟫_ℝ = 0 := φ.orthonormal.2 (by decide)
    have h10 : ⟪φ 1, φ 0⟫_ℝ = 0 := φ.orthonormal.2 (by decide)
    have rapp :=
      exp_smul_rankTwoSkewOp_left (φ.orthonormal.1 0) (φ.orthonormal.1 1) h01 (Real.pi / 4)
    have hin : ⟪φ 1, Q_opt (φ 0)⟫_ℝ = 0 := by rw [show Q_opt (φ 0) = φ 0 by rw [h1]; rfl, h10]
    rw [show Q_opt = NormedSpace.exp K from rfl, rapp, inner_add_right, inner_smul_right,
      inner_smul_right, h10, real_inner_self_eq_norm_sq, φ.orthonormal.1 1,
      Real.sin_pi_div_four] at hin
    linarith [show (0 : ℝ) < √2 / 2 by positivity]
  let v₀ : H := Q_opt (φ 0); let A : H →L[ℝ] H := InnerProductSpace.rankOne ℝ v₀ v₀
  have hv₀_norm : ‖v₀‖ = 1 := by rw [norm_of_mem_soHS hQ_mem, φ.orthonormal.1 0]
  have hA_pos : A.IsPositive := (ContinuousLinearMap.isPositive_iff A).mpr
    ⟨fun x y ↦ by
      change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ; dsimp only [A]
      rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
        inner_smul_right, conj_trivial, real_inner_comm v₀ x, mul_comm],
     fun x ↦ by
      rw [InnerProductSpace.rankOne_apply, inner_smul_left, conj_trivial]; exact mul_self_nonneg _⟩
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have hv : A v₀ = v₀ := by simp [A, InnerProductSpace.rankOne_apply, hv₀_norm]
    rw [h0, zero_apply] at hv; exact one_ne_zero (hv₀_norm.symm.trans (by simp [← hv]))
  have hQ_opt_val : variationalDiagObjective p A φ Q_opt = p 0 := by
    rw [variationalDiagObjective_def, tsum_eq_single 0]
    · simp [A, v₀, InnerProductSpace.rankOne_apply, hv₀_norm]
    · intro i hi
      have horth : ⟪v₀, Q_opt (φ i)⟫_ℝ = 0 := by
        rw [show v₀ = Q_opt (φ 0) from rfl, inner_of_mem_soHS hQ_mem]; exact φ.orthonormal.2 hi.symm
      simp [A, InnerProductSpace.rankOne_apply, horth]
  refine ⟨A, p, Q_opt, hA_pos, ContinuousLinearMap.rankOne_mem_traceClass v₀ v₀, hA_ne,
    hp_strict, hp_pos, hp_hasSum, hQ_mem, hQ_ne, fun Q hQ ↦ ?_⟩
  rw [hQ_opt_val, variationalDiagObjective_def]
  obtain ⟨ψ, hψ⟩ := hilbertBasis_of_mem_unitary φ (mem_unitary_of_mem_soHS hQ)
  have hparseval : HasSum (fun i : ℕ ↦ ⟪v₀, ψ i⟫_ℝ ^ 2) 1 := by
    have hp0 := ψ.hasSum_inner_mul_inner v₀ v₀
    rw [real_inner_self_eq_norm_sq, hv₀_norm, one_pow] at hp0
    exact hp0.congr_fun fun i ↦ by rw [real_inner_comm (ψ i) v₀, sq]
  simp_rw [show ∀ i : ℕ, ⟪Q (φ i), A (Q (φ i))⟫_ℝ = ⟪v₀, ψ i⟫_ℝ ^ 2 from fun i ↦ by
    dsimp only [A]
    rw [← hψ i, InnerProductSpace.rankOne_apply, inner_smul_right, real_inner_comm (ψ i) v₀, sq]]
  have hle_sum : Summable fun i ↦ p i * ⟪v₀, ψ i⟫_ℝ ^ 2 :=
    .of_nonneg_of_le (fun i ↦ mul_nonneg (hp_pos i).le (sq_nonneg _))
      (fun i ↦ mul_le_mul_of_nonneg_right (hp_strict.antitone (Nat.zero_le i)) (sq_nonneg _))
      (hparseval.summable.mul_left (p 0))
  exact (Summable.tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_right (hp_strict.antitone (Nat.zero_le i)) (sq_nonneg _))
    hle_sum (hparseval.summable.mul_left (p 0))).trans_eq
    (by rw [tsum_mul_left, hparseval.tsum_eq, mul_one])

/-- **Non-attainment of the variational supremum in `soHS H` (`README.md#formalization-notes` Item
3):** positive
trace-class `A` and probability weights `p` admitting no maximizer inside `soHS H`. -/
theorem exists_traceClass_pos_no_soHS_maximizer (φ : HilbertBasis ℕ ℝ H) :
    ∃ (A : H →L[ℝ] H) (p : ℕ → ℝ),
      A.IsPositive ∧
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule ∧
      StrictAnti p ∧ (∀ i, 0 < p i) ∧ HasSum p 1 ∧
      ∀ Q ∈ soHS H, ∃ Q' ∈ soHS H,
        variationalDiagObjective p A φ Q < variationalDiagObjective p A φ Q' := by
  obtain ⟨hp_strict, hp_pos, hp_hasSum⟩ := geometric_half_weights
  let p : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1); let c : ℝ := 1 / √2
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_sq : c ^ 2 = 1 / 2 := by dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hc_lt_one : c < 1 := by
    dsimp only [c]; rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.one_lt_sqrt_two
  have hφ_ite := orthonormal_iff_ite.mp φ.orthonormal
  let ψ : ℕ → H := fun n ↦ if n % 2 = 0 then c • φ (2 * (n / 2)) + c • φ (2 * (n / 2) + 1)
    else (-c) • φ (2 * (n / 2)) + c • φ (2 * (n / 2) + 1)
  have hψ_ortho : Orthonormal ℝ ψ := by
    refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · have hsq : ‖ψ n‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]; dsimp only [ψ]; split_ifs <;>
          · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              map_neg, conj_trivial, hφ_ite, show ¬ 2 * (n / 2) = 2 * (n / 2) + 1 by omega,
              show ¬ 2 * (n / 2) + 1 = 2 * (n / 2) by omega, ↓reduceIte]; nlinarith [hc_sq]
      nlinarith [norm_nonneg (ψ n)]
    · by_cases hdiv : i / 2 = j / 2
      · have hpar : (i % 2 = 0 ∧ j % 2 ≠ 0) ∨ (i % 2 ≠ 0 ∧ j % 2 = 0) := by omega
        dsimp only [ψ]; rw [hdiv]
        rcases hpar with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
        · simp only [hi0, hj1, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, conj_trivial, hφ_ite, show ¬ 2 * (j / 2) = 2 * (j / 2) + 1 by omega,
            show ¬ 2 * (j / 2) + 1 = 2 * (j / 2) by omega]; ring
        · simp only [hi1, hj0, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, map_neg, conj_trivial, hφ_ite,
            show ¬ 2 * (j / 2) = 2 * (j / 2) + 1 by omega,
            show ¬ 2 * (j / 2) + 1 = 2 * (j / 2) by omega]; ring
      · dsimp only [ψ]; split_ifs <;>
          simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hφ_ite,
            show ¬ 2 * (i / 2) = 2 * (j / 2) by omega,
            show ¬ 2 * (i / 2) = 2 * (j / 2) + 1 by omega,
            show ¬ 2 * (i / 2) + 1 = 2 * (j / 2) by omega]
  have hψ_total {x : H} (hx : ∀ n : ℕ, ⟪ψ n, x⟫_ℝ = 0) : x = 0 := by
    have hφx (n : ℕ) : ⟪φ n, x⟫_ℝ = 0 := by
      let k := n / 2; have hev := hx (2 * k); have hod := hx (2 * k + 1)
      have hm0 : (2 * k) % 2 = 0 ∧ (2 * k) / 2 = k := ⟨by omega, by omega⟩
      have hm1 : (2 * k + 1) % 2 = 1 ∧ (2 * k + 1) / 2 = k := ⟨by omega, by omega⟩
      dsimp only [ψ] at hev hod
      simp only [hm0.1, hm0.2, ↓reduceIte, inner_add_left, inner_smul_left, conj_trivial] at hev
      simp only [hm1.1, hm1.2, one_ne_zero, ↓reduceIte, inner_add_left, inner_smul_left,
        map_neg, conj_trivial] at hod
      rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
      · rw [show n = 2 * k by omega]; exact mul_left_cancel₀ hc_pos.ne' (by linarith)
      · rw [show n = 2 * k + 1 by omega]; exact mul_left_cancel₀ hc_pos.ne' (by linarith)
    have hrepr : φ.repr x = 0 := by ext n; simp [φ.repr_apply_apply, hφx n]
    exact φ.repr.injective (by simp [hrepr])
  let T : ℕ → H →L[ℝ] H := fun i ↦ p i • InnerProductSpace.rankOne ℝ (ψ i) (ψ i)
  have hT_sum : Summable T := Summable.of_norm_bounded hp_hasSum.summable fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hp_pos i).le]
    refine mul_le_of_le_one_right (hp_pos i).le
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_)
    rw [InnerProductSpace.rankOne_apply, norm_smul, hψ_ortho.1 i, mul_one, one_mul,
      Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (ψ i) x).trans_eq (by rw [hψ_ortho.1 i, one_mul])
  let A : H →L[ℝ] H := ∑' i : ℕ, T i
  have hAx (x : H) : HasSum (fun i : ℕ ↦ (p i * ⟪ψ i, x⟫_ℝ) • ψ i) (A x) :=
    (hT_sum.hasSum.mapL (ContinuousLinearMap.apply ℝ H x)).congr_fun fun i ↦ by
      simp [T, InnerProductSpace.rankOne_apply, smul_smul]
  have hA_eig (j : ℕ) : A (ψ j) = p j • ψ j := by
    refine (hAx (ψ j)).unique ?_; convert hasSum_ite_eq j (p j • ψ j) with i
    by_cases hij : i = j
    · subst hij; simp [hψ_ortho.1 i]
    · simp [hij, hψ_ortho.2 hij]
  have hA_pos : A.IsPositive := (ContinuousLinearMap.isPositive_iff A).mpr ⟨fun x y ↦ by
      have hx : HasSum (fun i ↦ p i * (⟪x, ψ i⟫_ℝ * ⟪ψ i, y⟫_ℝ)) ⟪x, A y⟫_ℝ :=
        ((hAx y).mapL (innerSL ℝ x)).congr_fun fun i ↦ by
          simp only [innerSL_apply_apply, inner_smul_right]; ring
      have hy : HasSum (fun i ↦ p i * (⟪x, ψ i⟫_ℝ * ⟪ψ i, y⟫_ℝ)) ⟪y, A x⟫_ℝ :=
        ((hAx x).mapL (innerSL ℝ y)).congr_fun fun i ↦ by
          simp only [innerSL_apply_apply, inner_smul_right,
            real_inner_comm y (ψ i), real_inner_comm (ψ i) x]; ring
      change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ; rw [real_inner_comm y (A x)]; exact hy.unique hx,
    fun x ↦ by
      have hx : HasSum (fun i ↦ p i * ⟪ψ i, x⟫_ℝ ^ 2) ⟪x, A x⟫_ℝ :=
        ((hAx x).mapL (innerSL ℝ x)).congr_fun fun i ↦ by
          simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm x (ψ i)]; ring
      rw [real_inner_comm x (A x), ← hx.tsum_eq]
      exact tsum_nonneg fun i ↦ mul_nonneg (hp_pos i).le (sq_nonneg _)⟩
  have hA_tr :
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rw [← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
      TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top]
    refine (ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum hT_sum.hasSum).trans_lt ?_
    simp_rw [show ∀ i : ℕ, (T i).nuclearENorm = ENNReal.ofReal (p i) from fun i ↦ by
      dsimp only [T]
      rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne,
        ← ofReal_norm, ← ofReal_norm, hψ_ortho.1 i, ENNReal.ofReal_one, mul_one, mul_one,
        Real.norm_of_nonneg (hp_pos i).le]]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hp_pos i).le) hp_hasSum.summable]
    exact ENNReal.ofReal_lt_top
  refine ⟨A, p, hA_pos, hA_tr, hp_strict, hp_pos, hp_hasSum, fun Q hQ ↦ ?_⟩; by_contra! hmax
  obtain ⟨lam, _, _, hQ_eig⟩ :=
    variational_diagonalization_eigenvectors hA_pos hA_tr hp_strict hp_pos hp_hasSum φ hQ hmax
  have hbound_even (k : ℕ) : 2 - 2 * c ≤ ‖(Q - 1) (φ (2 * k))‖ ^ 2 := by
    let u := Q (φ (2 * k)); have hu_norm : ‖u‖ = 1 := by rw [norm_of_mem_soHS hQ, φ.orthonormal.1 _]
    have ⟨m, hm⟩ : ∃ m : ℕ, ⟪ψ m, u⟫_ℝ ≠ 0 := by
      by_contra h0; push Not at h0; exact one_ne_zero (hu_norm.symm.trans (by simp [hψ_total h0]))
    have heq_m (j : ℕ) : p j * ⟪ψ j, u⟫_ℝ = lam (2 * k) * ⟪ψ j, u⟫_ℝ := by
      calc p j * ⟪ψ j, u⟫_ℝ = ⟪A (ψ j), u⟫_ℝ := by rw [hA_eig j, inner_smul_left, conj_trivial]
        _ = ⟪ψ j, A u⟫_ℝ := hA_pos.inner_left_eq_inner_right (ψ j) u
        _ = lam (2 * k) * ⟪ψ j, u⟫_ℝ := by rw [hQ_eig (2 * k), inner_smul_right]
    have hlam_eq : lam (2 * k) = p m := mul_right_cancel₀ hm (heq_m m).symm
    have horth_other {j : ℕ} (hj : j ≠ m) : ⟪ψ j, u⟫_ℝ = 0 :=
      (mul_eq_zero.mp (show (p j - p m) * ⟪ψ j, u⟫_ℝ = 0 by
        rw [sub_mul, ← hlam_eq, heq_m j, sub_self])).resolve_left
        (sub_ne_zero.mpr (hp_strict.injective.ne hj))
    have hu_col : u = ⟪ψ m, u⟫_ℝ • ψ m := sub_eq_zero.mp <| hψ_total fun j ↦ by
      rw [inner_sub_right, inner_smul_right]
      by_cases hjm : j = m
      · subst hjm; simp [hψ_ortho.1 j]
      · simp [horth_other hjm, hψ_ortho.2 hjm]
    have habs_s : |⟪ψ m, u⟫_ℝ| = 1 := by
      have hn : ‖u‖ = |⟪ψ m, u⟫_ℝ| := by
        conv_lhs => rw [hu_col]; rw [norm_smul, Real.norm_eq_abs, hψ_ortho.1 m, mul_one]
      linarith [hu_norm]
    have hinner_le : ⟪u, φ (2 * k)⟫_ℝ ≤ c := by
      refine (le_abs_self _).trans ?_
      rw [hu_col, inner_smul_left, conj_trivial, abs_mul, habs_s, one_mul]
      by_cases hmk : m / 2 = k
      · dsimp only [ψ]; rw [hmk]; split_ifs <;>
          · simp only [inner_add_left, inner_smul_left, map_neg, conj_trivial, hφ_ite,
              show ¬ 2 * k + 1 = 2 * k by omega, ↓reduceIte, mul_one, mul_zero, add_zero]
            try rw [abs_neg]
            exact le_of_eq (abs_of_nonneg hc_pos.le)
      · dsimp only [ψ]; split_ifs <;>
          simp [inner_add_left, inner_smul_left, hφ_ite,
            show ¬ 2 * (m / 2) = 2 * k by omega, show ¬ 2 * (m / 2) + 1 = 2 * k by omega, hc_pos.le]
    have hexp_sq : ‖(Q - 1) (φ (2 * k))‖ ^ 2 = 2 - 2 * ⟪u, φ (2 * k)⟫_ℝ := by
      change ‖u - φ (2 * k)‖ ^ 2 = 2 - 2 * ⟪u, φ (2 * k)⟫_ℝ
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (φ (2 * k)) u, real_inner_self_eq_norm_sq u,
        real_inner_self_eq_norm_sq (φ (2 * k)), hu_norm, φ.orthonormal.1 (2 * k)]; ring
    linarith
  obtain ⟨K, _, hK_hs, rfl⟩ := mem_soHS_iff.mp hQ
  have htend : Tendsto (fun k : ℕ ↦ ‖(NormedSpace.exp K - 1) (φ (2 * k))‖ ^ 2) atTop (𝓝 0) :=
    ((isHilbertSchmidt_exp_sub_one hK_hs).summable_norm_sq_apply φ).tendsto_atTop_zero.comp
      (tendsto_atTop_mono (f := id) (fun k ↦ by dsimp; omega) tendsto_id)
  linarith [ge_of_tendsto htend (Eventually.of_forall hbound_even), hc_lt_one]

end AttainmentWitnessAndCounterexample

end Papers.arxiv_2605_19959
