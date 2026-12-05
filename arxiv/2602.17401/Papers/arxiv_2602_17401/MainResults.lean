module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "On a Quadratic Relation
   Between Stanley-Wilf Limits and Füredi-Hajnal Limits", arXiv:2602.17401 (v2),
   https://arxiv.org/abs/2602.17401v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.StanleyWilf
public import Papers.arxiv_2602_17401.ContractionFactorBounds
public import Papers.arxiv_2602_17401.MarcusTardos

import Mathlib.Analysis.Subadditive

/-!
# Füredi–Hajnal Limits, Stanley–Wilf Limits, and the Quadratic Block-Contraction Bound

This module formalizes the Füredi–Hajnal limit `c_P`, Klazar's `15^{c_P n}` upper bound on the
number of pattern-avoiding `0`–`1` matrices, the Stanley–Wilf limit `s_P`, and Omar's refined
quadratic bound `s_P ≤ F(c_P) c_P^2` from *On a Quadratic Relation Between Stanley-Wilf limits
and Füredi-Hajnal limits* (`arXiv:2602.17401v2`), proved unconditionally in Lean with standard
axioms.

## Main declarations

- `furediHajnalLimit`, `tendsto_furediHajnalLimit`, `extremalOnes_le_furediHajnalLimit_mul`,
  `nat_pred_le_furediHajnalLimit`, `furediHajnalLimit_nonneg`, `one_le_furediHajnalLimit`,
  `furediHajnalLimit_pos`, `one_le_of_furediHajnalLimit_pos`: the Füredi–Hajnal limit
  `c_P = \lim_{n \to \infty} \mathrm{ex}(n, P) / n`, Fekete convergence via superadditivity and
  the Marcus–Tardos linear bound, finite-`n` upper inequality `\mathrm{ex}(n, P) ≤ c_P n`,
  sharp lower bounds `k - 1 ≤ c_P`, and positivity-domain characterization `0 < c_P → 1 ≤ k`.
- `card_avoidingZeroOneMatrices_le`: Klazar's exponential bound `|T_n(P)| ≤ 15^{c_P n}` for all
  `n ≥ 1`, proved via `2 × 2` dyadic block contraction (`2^4 - 1 = 15` nonzero blocks) and
  supermultiplicative amplification.
- `stanleyWilfLimit`, `tendsto_stanleyWilfLimit`, `stanleyWilfCount_le_stanleyWilfLimit_pow`,
  `tendsto_card_avoidsFinset_rpow`, `stanleyWilfLimit_permMatrix_eq_patternPerm_stanleyWilfLimit`:
  the Stanley–Wilf limit `s_P = \lim_{n \to \infty} S_P(n)^{1/n}`, logarithmic Fekete
  convergence, finite-`n` upper bound `S_P(n) ≤ s_P^n`, and agreement with
  `PatternPerm.stanleyWilfLimit` and `|\mathrm{Av}_n(\pi)|^{1/n}`.
- `stanleyWilfCount_rpow_le`, `stanleyWilfLimit_le_contractionFactor_mul_sq`,
  `stanleyWilfLimit_le_sInf_contraction`, `stanleyWilfLimit_le_contractionFactor_mul_sq_of_pos`,
  `stanleyWilfLimit_le_contractionFactor_mul_sq_of_two_le`,
  `quadratic_stanleyWilf_bound_and_asymptotics`,
  `stanleyWilfLimit_le_and_contractionFactor_lt_of_seventeen_le`,
  `stanleyWilfLimit_le_of_eighteen_le`, `stanleyWilfLimit_perm_le_contractionFactor_mul_sq`,
  `stanleyWilfLimit_perm_le_and_contractionFactor_lt_of_seventeen_le`,
  `stanleyWilfLimit_perm_le_of_eighteen_le`: the finite-`N` block-contraction root estimate,
  the division-free infimum and quadratic bounds `s_P ≤ F(c_P) c_P^2`, bundled Theorem 1
  with `F(c) = \log 15 + o(1)`, the `c_P ≥ 17` and `18 ≤ k` threshold corollaries
  `F(c_P) < 2.88`, and `PatternPerm` viewpoint corollaries.
- `extremalOnes_permMatrix_one_two`, `furediHajnalLimit_permMatrix_one_two`,
  `stanleyWilfCount_permMatrix_one_two`, `stanleyWilfLimit_permMatrix_one_two`,
  `stanleyWilfLimit_perm213`, `exists_nonmonotone_permMatrix_seventeen_le_witness`,
  `exists_nonmonotone_patternPerm_seventeen_le_witness`: exact evaluations for the `2 × 2`
  identity pattern `I₂` (`\mathrm{ex}(n, I₂) = 2n - 1`, `c_{I₂} = 2`, `S_{I₂}(n) = 1`,
  `s_{I₂} = 1`), the Catalan pattern `213` (`s_{213} = 4`), and explicit non-monotone
  `18 × 18` matrix and `PatternPerm` witnesses in the `c_P ≥ 17` regime.

## Source correspondence

Corresponds to Sections 1–3 of `main__8_.tex`
(`arXiv:2602.17401v2`):
- Section 1 (lines 44–58): `stanleyWilfLimit`, `tendsto_stanleyWilfLimit`,
  `tendsto_card_avoidsFinset_rpow`, `stanleyWilfLimit_permMatrix_eq_patternPerm_stanleyWilfLimit`,
  `furediHajnalLimit`, `tendsto_furediHajnalLimit`, `one_le_of_furediHajnalLimit_pos`.
- Section 2, `\label{lem:15}` (lines 140–145): `card_avoidingZeroOneMatrices_le`.
- Section 1, `\label{thm:main}` (lines 66–76) and Section 3 (lines 150–173):
  `stanleyWilfCount_rpow_le`, `stanleyWilfLimit_le_contractionFactor_mul_sq`,
  `stanleyWilfLimit_le_sInf_contraction`, `stanleyWilfLimit_le_contractionFactor_mul_sq_of_pos`,
  `stanleyWilfLimit_le_contractionFactor_mul_sq_of_two_le`,
  `quadratic_stanleyWilf_bound_and_asymptotics`,
  `stanleyWilfLimit_perm_le_contractionFactor_mul_sq`.
- Section 1, `\label{cor:288}` (lines 80–82) and Section 3 (lines 176–198):
  `stanleyWilfLimit_le_and_contractionFactor_lt_of_seventeen_le`,
  `stanleyWilfLimit_le_of_eighteen_le`,
  `stanleyWilfLimit_perm_le_and_contractionFactor_lt_of_seventeen_le`,
  `stanleyWilfLimit_perm_le_of_eighteen_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17401

open Finset Filter
open scoped Topology Asymptotics

/-! ### Section 1: The Füredi–Hajnal Limit `c_P` -/

/-- The Füredi–Hajnal limit `c_P = \lim_{n \to \infty} \mathrm{ex}(n, P) / n` of a pattern
matrix `P`. -/
noncomputable def furediHajnalLimit {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ ↦ (extremalOnes P n : ℝ) / (n : ℝ))

/-- Definitional unfolding of `furediHajnalLimit`. -/
theorem furediHajnalLimit_def {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) :
    furediHajnalLimit P =
      limUnder Filter.atTop (fun n : ℕ ↦ (extremalOnes P n : ℝ) / (n : ℝ)) := by
  rfl

private theorem subadditive_neg_extremalOnes {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    Subadditive (fun n : ℕ ↦ -(extremalOnes P n : ℝ)) := fun m n ↦ by
  have hadd : (extremalOnes P m : ℝ) + (extremalOnes P n : ℝ) ≤ (extremalOnes P (m + n) : ℝ) := by
    exact_mod_cast extremalOnes_add_le hk hP m n
  linarith

private theorem bddBelow_neg_extremalOnes_div {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    BddBelow (Set.range fun n : ℕ ↦ (-(extremalOnes P n : ℝ)) / (n : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_bound_extremalOnes hk hP
  refine ⟨-C, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hC0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv : (extremalOnes P n : ℝ) / (n : ℝ) ≤ C := (div_le_iff₀ hn_pos).mpr (hC n)
    dsimp only; rw [neg_div]; linarith

private theorem tendsto_and_eq_neg_subadditive_lim_extremalOnes {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    Filter.Tendsto (fun n : ℕ ↦ (extremalOnes P n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (-(subadditive_neg_extremalOnes hk hP).lim)) ∧
      furediHajnalLimit P = -(subadditive_neg_extremalOnes hk hP).lim := by
  have hu := subadditive_neg_extremalOnes hk hP
  have htend : Filter.Tendsto (fun n : ℕ ↦ (extremalOnes P n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (-hu.lim)) :=
    ((hu.tendsto_lim (bddBelow_neg_extremalOnes_div (by omega) hP)).neg).congr fun n ↦ by
      rw [neg_div, neg_neg]
  exact ⟨htend, by rw [furediHajnalLimit_def, htend.limUnder_eq]⟩

/-- For a `1 × 1` permutation matrix `P`, `furediHajnalLimit P = 0`. -/
theorem furediHajnalLimit_of_size_one {P : Matrix (Fin 1) (Fin 1) ℕ} (hP : IsPermMatrix P) :
    furediHajnalLimit P = 0 := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (extremalOnes P n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ by simp [extremalOnes_of_size_one hP n]
  rw [furediHajnalLimit_def, htend.limUnder_eq]

/-- Convergence of the normalized extremal sequence `\mathrm{ex}(n, P) / n` to the Füredi–Hajnal
limit `furediHajnalLimit P` for every nonempty permutation matrix `P` (`1 ≤ k`). -/
theorem tendsto_furediHajnalLimit {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    Filter.Tendsto (fun n : ℕ ↦ (extremalOnes P n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (furediHajnalLimit P)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [furediHajnalLimit_of_size_one hP]
    exact tendsto_const_nhds.congr fun n ↦ by simp [extremalOnes_of_size_one hP n]
  · obtain ⟨htend, heq⟩ := tendsto_and_eq_neg_subadditive_lim_extremalOnes hk2 hP
    rwa [heq]

/-- Superadditivity upper bound `\mathrm{ex}(n, P) ≤ c_P n` for every nonempty permutation matrix
`P` (`1 ≤ k`) and every `n : ℕ`. -/
theorem extremalOnes_le_furediHajnalLimit_mul {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (n : ℕ) :
    (extremalOnes P n : ℝ) ≤ furediHajnalLimit P * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hex0 : extremalOnes P 0 ≤ 0 := by
      rw [extremalOnes_def]; refine Finset.sup_le fun A _ ↦ ?_; rw [matrixOnes_def]; simp
    simp [Nat.eq_zero_of_le_zero hex0]
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [extremalOnes_of_size_one hP n, furediHajnalLimit_of_size_one hP]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      obtain ⟨-, heq⟩ := tendsto_and_eq_neg_subadditive_lim_extremalOnes hk2 hP
      have hlim := (subadditive_neg_extremalOnes hk2 hP).lim_le_div
        (bddBelow_neg_extremalOnes_div hk hP) hn.ne'
      rw [neg_div] at hlim
      exact (div_le_iff₀ hn_pos).mp (by rw [heq]; linarith)

/-- Every `k × k` permutation matrix `P` (`1 ≤ k`) satisfies `k - 1 ≤ furediHajnalLimit P`. -/
theorem nat_pred_le_furediHajnalLimit {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    ((k - 1 : ℕ) : ℝ) ≤ furediHajnalLimit P := by
  refine ge_of_tendsto (tendsto_furediHajnalLimit hk hP) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (k - 1))] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 (k - 1)).trans hn)
  rw [le_div_iff₀ hn_pos]
  exact_mod_cast pred_mul_le_extremalOnes hk hP ((le_max_right 1 (k - 1)).trans hn)

/-- Nonnegativity of `furediHajnalLimit P` for every nonempty permutation matrix `P` (`1 ≤ k`). -/
theorem furediHajnalLimit_nonneg {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    0 ≤ furediHajnalLimit P :=
  (Nat.cast_nonneg (k - 1)).trans (nat_pred_le_furediHajnalLimit hk hP)

/-- Every `k × k` permutation matrix `P` of size `2 ≤ k` satisfies `1 ≤ furediHajnalLimit P`. -/
theorem one_le_furediHajnalLimit {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    1 ≤ furediHajnalLimit P := by
  have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  exact hk1.trans (nat_pred_le_furediHajnalLimit (by omega) hP)

/-- Strict positivity of `furediHajnalLimit P` for every `k × k` permutation matrix `P` of size
`2 ≤ k`. -/
theorem furediHajnalLimit_pos {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    0 < furediHajnalLimit P :=
  zero_lt_one.trans_le (one_le_furediHajnalLimit hk hP)

/-- If `0 < furediHajnalLimit P`, then `P` has nonempty size `1 ≤ k` (since `0 × 0` pattern
matrices are vacuously contained in every matrix, giving `\mathrm{ex}(n, P) = 0` and `c_P = 0`).
-/
theorem one_le_of_furediHajnalLimit_pos {k : ℕ} {P : Matrix (Fin k) (Fin k) ℕ}
    (hc : 0 < furediHajnalLimit P) : 1 ≤ k := by
  by_contra hk
  obtain rfl : k = 0 := by omega
  have hemp : ∀ n : ℕ, avoidingZeroOneMatrices P n = ∅ := fun n ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro A hA
    refine (matrixAvoids_def A P).mp (mem_avoidingZeroOneMatrices.mp hA).2 ?_
    rw [matrixContains_def]
    let e : Fin 0 ↪o Fin n :=
      OrderEmbedding.ofStrictMono Fin.elim0 fun a ↦ Fin.elim0 a
    exact ⟨e, e, fun i ↦ Fin.elim0 i⟩
  have hex0 : ∀ n : ℕ, extremalOnes P n = 0 := fun n ↦ by
    rw [extremalOnes_def, hemp n, Finset.sup_empty]
    rfl
  have hc0 : furediHajnalLimit P = 0 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ (extremalOnes P n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.congr fun n ↦ by simp [hex0 n]
    rw [furediHajnalLimit_def, htend.limUnder_eq]
  linarith

/-! ### Section 2: Klazar's Exponential Bound on Avoiding `0`–`1` Matrices -/

private def dyadicIdx (m : ℕ) (a : Fin m) (u : Fin 2) : Fin (2 * m) :=
  ⟨a.val * 2 + u.val, by have := a.isLt; have := u.isLt; omega⟩

private theorem dyadicIdx_mem_blockInterval {m : ℕ} (a : Fin m) (u : Fin 2) :
    dyadicIdx m a u ∈ blockInterval 2 m a := by
  rw [mem_blockInterval]
  change a.val * 2 ≤ a.val * 2 + u.val ∧ a.val * 2 + u.val < (a.val + 1) * 2
  have := u.isLt; omega

private theorem exists_dyadicIdx_of_mem_blockInterval {m : ℕ} {a : Fin m} {r : Fin (2 * m)}
    (hr : r ∈ blockInterval 2 m a) : ∃ u : Fin 2, dyadicIdx m a u = r := by
  rw [mem_blockInterval] at hr
  refine ⟨⟨r.val - a.val * 2, by omega⟩, Fin.ext ?_⟩
  change a.val * 2 + (r.val - a.val * 2) = r.val; omega

private theorem exists_dyadicIdx_eq {m : ℕ} (r : Fin (2 * m)) :
    ∃ (a : Fin m) (u : Fin 2), dyadicIdx m a u = r := by
  refine ⟨⟨r.val / 2, by have := r.isLt; omega⟩, ⟨r.val % 2, by omega⟩, Fin.ext ?_⟩
  change r.val / 2 * 2 + r.val % 2 = r.val; omega

private noncomputable def dyadicFiber (m : ℕ) (B : Matrix (Fin m) (Fin m) ℕ) :
    Finset (Matrix (Fin (2 * m)) (Fin (2 * m)) ℕ) := by
  classical exact (zeroOneMatrices (2 * m)).filter fun A ↦ blockContract 2 m A = B

private def onesPairs {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ) : Finset (Fin m × Fin m) :=
  {p : Fin m × Fin m | B p.1 p.2 = 1}

private def nonzeroSubblocks2 : Finset (Finset (Fin 2 × Fin 2)) :=
  (Finset.univ : Finset (Finset (Fin 2 × Fin 2))).erase ∅

private theorem card_nonzeroSubblocks2 : #nonzeroSubblocks2 = 15 := by
  dsimp only [nonzeroSubblocks2]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_prod, Fintype.card_fin]
  norm_num

private def localSupport {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℕ)
    (a b : Fin m) : Finset (Fin 2 × Fin 2) :=
  {q : Fin 2 × Fin 2 | A (dyadicIdx m a q.1) (dyadicIdx m b q.2) = 1}

private theorem localSupport_mem_nonzeroSubblocks2 {m : ℕ} {B : Matrix (Fin m) (Fin m) ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℕ} (hcon : blockContract 2 m A = B)
    {a b : Fin m} (hab : B a b = 1) : localSupport A a b ∈ nonzeroSubblocks2 := by
  obtain ⟨r, hr, c, hc, hrc⟩ := blockContract_apply_eq_one_iff.mp (hcon.symm ▸ hab)
  obtain ⟨u, rfl⟩ := exists_dyadicIdx_of_mem_blockInterval hr
  obtain ⟨v, rfl⟩ := exists_dyadicIdx_of_mem_blockInterval hc
  refine Finset.mem_erase.mpr ⟨fun hemp ↦ ?_, Finset.mem_univ _⟩
  have hmem : (u, v) ∈ localSupport A a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
  exact Finset.notMem_empty (u, v) (hemp ▸ hmem)

private theorem dyadic_entry_eq_zero_of_ne_one {m : ℕ} {B : Matrix (Fin m) (Fin m) ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℕ} (hA01 : IsZeroOneMatrix A)
    (hcon : blockContract 2 m A = B) {a b : Fin m} (hab : B a b ≠ 1) (u v : Fin 2) :
    A (dyadicIdx m a u) (dyadicIdx m b v) = 0 := by
  have hcon0 : blockContract 2 m A a b = 0 := by
    rcases (isZeroOneMatrix_def _).mp (isZeroOneMatrix_blockContract 2 m A) a b with h0 | h1
    · exact h0
    · exact absurd h1 (fun h1' ↦ hab (hcon ▸ h1'))
  have hne1 := blockContract_apply_eq_zero_iff.mp hcon0
    (dyadicIdx m a u) (dyadicIdx_mem_blockInterval a u)
    (dyadicIdx m b v) (dyadicIdx_mem_blockInterval b v)
  rcases (isZeroOneMatrix_def A).mp hA01 (dyadicIdx m a u) (dyadicIdx m b v) with h0 | h1
  · exact h0
  · exact absurd h1 hne1

private theorem card_dyadicFiber_le (m : ℕ) (B : Matrix (Fin m) (Fin m) ℕ) :
    #(dyadicFiber m B) ≤ 15 ^ matrixOnes B := by
  classical
  have hmem_iff : ∀ A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℕ,
      A ∈ dyadicFiber m B ↔ IsZeroOneMatrix A ∧ blockContract 2 m A = B := fun A ↦ by
    simp [dyadicFiber]
  let enc : dyadicFiber m B → (onesPairs B → nonzeroSubblocks2) := fun A p ↦
    ⟨localSupport A.1 p.1.1 p.1.2,
      localSupport_mem_nonzeroSubblocks2 ((hmem_iff A.1).mp A.2).2 (Finset.mem_filter.mp p.2).2⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ heq
    obtain ⟨h01₁, hcon₁⟩ := (hmem_iff A₁).mp hA₁
    obtain ⟨h01₂, hcon₂⟩ := (hmem_iff A₂).mp hA₂
    apply Subtype.ext; change A₁ = A₂; ext r c
    obtain ⟨a, u, rfl⟩ := exists_dyadicIdx_eq r
    obtain ⟨b, v, rfl⟩ := exists_dyadicIdx_eq c
    by_cases hab : B a b = 1
    · let p : onesPairs B := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      have hsup : localSupport A₁ a b = localSupport A₂ a b :=
        congrArg Subtype.val (congrFun heq p)
      have hiff : A₁ (dyadicIdx m a u) (dyadicIdx m b v) = 1 ↔
          A₂ (dyadicIdx m a u) (dyadicIdx m b v) = 1 := by
        simpa [localSupport] using congrArg ((u, v) ∈ ·) hsup
      rcases (isZeroOneMatrix_def A₁).mp h01₁ (dyadicIdx m a u) (dyadicIdx m b v) with
          hz₁ | ho₁ <;>
        rcases (isZeroOneMatrix_def A₂).mp h01₂ (dyadicIdx m a u) (dyadicIdx m b v) with
          hz₂ | ho₂
      · rw [hz₁, hz₂]
      · exact absurd (hiff.mpr ho₂) (by omega)
      · exact absurd (hiff.mp ho₁) (by omega)
      · rw [ho₁, ho₂]
    · rw [dyadic_entry_eq_zero_of_ne_one h01₁ hcon₁ hab u v,
        dyadic_entry_eq_zero_of_ne_one h01₂ hcon₂ hab u v]
  have hle := Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    card_nonzeroSubblocks2] at hle
  have hones : #(onesPairs B) = matrixOnes B := by rw [matrixOnes_def]; rfl
  rwa [hones] at hle

private theorem card_avoidingZeroOneMatrices_two_mul_le {k m : ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    #(avoidingZeroOneMatrices P (2 * m)) ≤
      #(avoidingZeroOneMatrices P m) * 15 ^ extremalOnes P m := by
  classical
  have hsub : avoidingZeroOneMatrices P (2 * m) ⊆
      (avoidingZeroOneMatrices P m).biUnion (dyadicFiber m) := fun A hA ↦ by
    obtain ⟨hA01, hAav⟩ := mem_avoidingZeroOneMatrices.mp hA
    refine Finset.mem_biUnion.mpr ⟨blockContract 2 m A,
      blockContract_mem_avoidingZeroOneMatrices hP hAav, ?_⟩
    simp [dyadicFiber, hA01]
  calc #(avoidingZeroOneMatrices P (2 * m))
    _ ≤ ∑ B ∈ avoidingZeroOneMatrices P m, #(dyadicFiber m B) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ B ∈ avoidingZeroOneMatrices P m, 15 ^ matrixOnes B :=
      Finset.sum_le_sum fun B _ ↦ card_dyadicFiber_le m B
    _ ≤ ∑ _B ∈ avoidingZeroOneMatrices P m, 15 ^ extremalOnes P m :=
      Finset.sum_le_sum fun B hB ↦
        Nat.pow_le_pow_right (by norm_num) (matrixOnes_le_extremalOnes hB)
    _ = #(avoidingZeroOneMatrices P m) * 15 ^ extremalOnes P m := by simp

private theorem card_avoidingZeroOneMatrices_two_pow_le {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (d : ℕ) :
    (#(avoidingZeroOneMatrices P (2 ^ d)) : ℝ) ≤
      (15 : ℝ) ^ (furediHajnalLimit P * ((2 ^ d : ℕ) : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  induction d with
  | zero =>
    rw [pow_zero]
    have hsub : avoidingZeroOneMatrices P 1 ⊆ zeroOneMatrices 1 := fun A hA ↦
      mem_zeroOneMatrices.mpr (mem_avoidingZeroOneMatrices.mp hA).1
    have hcard_nat : #(avoidingZeroOneMatrices P 1) ≤ 2 := by
      have hle := Finset.card_le_card hsub; rw [card_zeroOneMatrices] at hle; norm_num at hle
      exact hle
    have hcard : (#(avoidingZeroOneMatrices P 1) : ℝ) ≤ (15 : ℝ) ^ (1 : ℝ) := by
      have hcast : (#(avoidingZeroOneMatrices P 1) : ℝ) ≤ 2 := by exact_mod_cast hcard_nat
      norm_num; linarith
    exact hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa using one_le_furediHajnalLimit hk hP))
  | succ d ih =>
    rw [pow_succ']
    have hstep : (#(avoidingZeroOneMatrices P (2 * 2 ^ d)) : ℝ) ≤
        (#(avoidingZeroOneMatrices P (2 ^ d)) : ℝ) *
          (15 : ℝ) ^ ((extremalOnes P (2 ^ d) : ℝ)) := by
      rw [Real.rpow_natCast]
      exact_mod_cast card_avoidingZeroOneMatrices_two_mul_le hP (m := 2 ^ d)
    have hex_le : (15 : ℝ) ^ ((extremalOnes P (2 ^ d) : ℝ)) ≤
        (15 : ℝ) ^ (furediHajnalLimit P * ((2 ^ d : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (extremalOnes_le_furediHajnalLimit_mul hk1 hP (2 ^ d))
    calc (#(avoidingZeroOneMatrices P (2 * 2 ^ d)) : ℝ)
      _ ≤ (#(avoidingZeroOneMatrices P (2 ^ d)) : ℝ) *
          (15 : ℝ) ^ ((extremalOnes P (2 ^ d) : ℝ)) := hstep
      _ ≤ (15 : ℝ) ^ (furediHajnalLimit P * ((2 ^ d : ℕ) : ℝ)) *
          (15 : ℝ) ^ (furediHajnalLimit P * ((2 ^ d : ℕ) : ℝ)) :=
        mul_le_mul ih hex_le (by positivity) (by positivity)
      _ = (15 : ℝ) ^ (furediHajnalLimit P * ((2 * 2 ^ d : ℕ) : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 15)]; congr 1; push_cast; ring

/-- Klazar's exponential upper bound on pattern-avoiding `0`–`1` matrices: for every nonempty
permutation matrix `P` (`1 ≤ k`) and every `1 ≤ n`, `#(avoidingZeroOneMatrices P n) ≤ 15^{c_P n}`.
-/
theorem card_avoidingZeroOneMatrices_le {k n : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (hn : 1 ≤ n) :
    (#(avoidingZeroOneMatrices P n) : ℝ) ≤
      (15 : ℝ) ^ (furediHajnalLimit P * (n : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [card_avoidingZeroOneMatrices_of_size_one hP n, furediHajnalLimit_of_size_one hP]; norm_num
  · have hc_nonneg : 0 ≤ furediHajnalLimit P := furediHajnalLimit_nonneg hk hP
    have hstep : ∀ m : ℕ, (#(avoidingZeroOneMatrices P n) : ℝ) ≤
        (15 : ℝ) ^ (furediHajnalLimit P * ((n : ℝ) + (n : ℝ) / ((m : ℝ) + 1))) := fun m ↦ by
      let d : ℕ := n * (m + 1)
      let r : ℕ := 2 ^ d / n
      have hd_le : d ≤ 2 ^ d := (Nat.lt_pow_self one_lt_two).le
      have hmr_nat : m + 1 ≤ r := (Nat.le_div_iff_mul_le hn).mpr (by dsimp [d] at hd_le; linarith)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ r)
      have hmr : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hmr_nat
      have h2d_le_nat : 2 ^ d ≤ (r + 1) * n := by
        have hdiv_mod := Nat.div_add_mod (2 ^ d) n
        have hmod : 2 ^ d % n < n := Nat.mod_lt (2 ^ d) hn
        dsimp only [r]; nlinarith
      have hpow_nat : (#(avoidingZeroOneMatrices P n)) ^ r ≤ #(avoidingZeroOneMatrices P (2 ^ d)) :=
        (card_avoidingZeroOneMatrices_pow_le hk2 hP n r).trans
          (card_avoidingZeroOneMatrices_mono hk hP (Nat.div_mul_le_self (2 ^ d) n))
      have hpow_real : (#(avoidingZeroOneMatrices P n) : ℝ) ^ r ≤
          (15 : ℝ) ^ (furediHajnalLimit P * ((2 ^ d : ℕ) : ℝ)) :=
        (by exact_mod_cast hpow_nat :
          (#(avoidingZeroOneMatrices P n) : ℝ) ^ r ≤
            (#(avoidingZeroOneMatrices P (2 ^ d)) : ℝ)).trans
          (card_avoidingZeroOneMatrices_two_pow_le hk2 hP d)
      have hrpow := Real.rpow_le_rpow (by positivity) hpow_real
        (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
      have hlhs : ((#(avoidingZeroOneMatrices P n) : ℝ) ^ r) ^ (1 / (r : ℝ)) =
          (#(avoidingZeroOneMatrices P n) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      have hrhs : ((15 : ℝ) ^ (furediHajnalLimit P * ((2 ^ d : ℕ) : ℝ))) ^ (1 / (r : ℝ)) =
          (15 : ℝ) ^ (furediHajnalLimit P * (((2 ^ d : ℕ) / (r : ℝ)))) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15)]; congr 1; ring
      rw [hlhs, hrhs] at hrpow
      have h2d_real : ((2 ^ d : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * (n : ℝ) := by exact_mod_cast h2d_le_nat
      have hquot : (((2 ^ d : ℕ) : ℝ) / (r : ℝ)) ≤ (n : ℝ) + (n : ℝ) / ((m : ℝ) + 1) := by
        calc (((2 ^ d : ℕ) : ℝ) / (r : ℝ))
          _ ≤ (((r : ℝ) + 1) * (n : ℝ)) / (r : ℝ) :=
            div_le_div_of_nonneg_right h2d_real hr_pos.le
          _ = (n : ℝ) + (n : ℝ) / (r : ℝ) := by field_simp [hr_pos.ne']
          _ ≤ (n : ℝ) + (n : ℝ) / ((m : ℝ) + 1) := by gcongr
      exact hrpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hquot hc_nonneg))
    have htend : Filter.Tendsto
        (fun m : ℕ ↦ (15 : ℝ) ^ (furediHajnalLimit P * ((n : ℝ) + (n : ℝ) / ((m : ℝ) + 1))))
        Filter.atTop (nhds ((15 : ℝ) ^ (furediHajnalLimit P * (n : ℝ)))) := by
      have hdiv0 : Filter.Tendsto (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      have hexp : Filter.Tendsto
          (fun m : ℕ ↦ furediHajnalLimit P * ((n : ℝ) + (n : ℝ) / ((m : ℝ) + 1)))
          Filter.atTop (nhds (furediHajnalLimit P * (n : ℝ))) := by
        simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hdiv0)
      exact ((Real.continuous_const_rpow (by norm_num : (15 : ℝ) ≠ 0)).continuousAt.tendsto).comp
        hexp
    exact ge_of_tendsto' htend hstep

/-! ### Section 3: The Stanley–Wilf Limit `s_P` -/

/-- The Stanley–Wilf limit `s_P = \lim_{n \to \infty} S_P(n)^{1/n}` of a pattern matrix `P`. -/
noncomputable def stanleyWilfLimit {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ ↦ (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ)))

/-- Definitional unfolding of `stanleyWilfLimit`. -/
theorem stanleyWilfLimit_def {k : ℕ} (P : Matrix (Fin k) (Fin k) ℕ) :
    stanleyWilfLimit P =
      limUnder Filter.atTop (fun n : ℕ ↦ (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ))) := by
  rfl

private theorem subadditive_neg_log_stanleyWilfCount {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    Subadditive (fun n : ℕ ↦ -Real.log (stanleyWilfCount P n : ℝ)) := fun m n ↦ by
  have hm_pos : (0 : ℝ) < (stanleyWilfCount P m : ℝ) :=
    Nat.cast_pos.mpr (one_le_stanleyWilfCount hk hP m)
  have hn_pos : (0 : ℝ) < (stanleyWilfCount P n : ℝ) :=
    Nat.cast_pos.mpr (one_le_stanleyWilfCount hk hP n)
  have hmul : (stanleyWilfCount P m : ℝ) * (stanleyWilfCount P n : ℝ) ≤
      (stanleyWilfCount P (m + n) : ℝ) := by exact_mod_cast stanleyWilfCount_mul_le hk hP m n
  have hlog := Real.log_le_log (mul_pos hm_pos hn_pos) hmul
  rw [Real.log_mul hm_pos.ne' hn_pos.ne'] at hlog
  linarith

private theorem bddBelow_neg_log_stanleyWilfCount_div {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    BddBelow (Set.range fun n : ℕ ↦ (-Real.log (stanleyWilfCount P n : ℝ)) / (n : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hc_nonneg : 0 ≤ furediHajnalLimit P := furediHajnalLimit_nonneg hk1 hP
  refine ⟨-(furediHajnalLimit P * Real.log 15), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mul_nonneg hc_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 15))]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsw_pos : (0 : ℝ) < (stanleyWilfCount P n : ℝ) :=
      Nat.cast_pos.mpr (one_le_stanleyWilfCount hk hP n)
    have hle : (stanleyWilfCount P n : ℝ) ≤ (15 : ℝ) ^ (furediHajnalLimit P * (n : ℝ)) :=
      (Nat.cast_le.mpr (stanleyWilfCount_le_card_avoidingZeroOneMatrices P n)).trans
        (card_avoidingZeroOneMatrices_le hk1 hP hn)
    have hlog := Real.log_le_log hsw_pos hle
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 15)] at hlog
    have hdiv : Real.log (stanleyWilfCount P n : ℝ) / (n : ℝ) ≤
        furediHajnalLimit P * Real.log 15 := by rw [div_le_iff₀ hn_pos]; linarith
    dsimp only; rw [neg_div]; linarith

private theorem tendsto_and_eq_exp_neg_subadditive_lim_stanleyWilfCount {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    Filter.Tendsto (fun n : ℕ ↦ (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds (Real.exp (-(subadditive_neg_log_stanleyWilfCount hk hP).lim))) ∧
      stanleyWilfLimit P = Real.exp (-(subadditive_neg_log_stanleyWilfCount hk hP).lim) := by
  have hu := subadditive_neg_log_stanleyWilfCount hk hP
  have hexp_tend := ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto).comp
    (hu.tendsto_lim (bddBelow_neg_log_stanleyWilfCount_div hk hP))
  have htend : Filter.Tendsto (fun n : ℕ ↦ (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (Real.exp (-hu.lim))) := by
    refine hexp_tend.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (stanleyWilfCount P n : ℝ) :=
      Nat.cast_pos.mpr (one_le_stanleyWilfCount hk hP n)
    change Real.exp (-((-Real.log (stanleyWilfCount P n : ℝ)) / (n : ℝ))) =
      (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ))
    rw [Real.rpow_def_of_pos hpos, neg_div, neg_neg, mul_one_div]
  exact ⟨htend, by rw [stanleyWilfLimit_def, htend.limUnder_eq]⟩

/-- For a `1 × 1` permutation matrix `P`, `stanleyWilfLimit P = 0`. -/
theorem stanleyWilfLimit_of_size_one {P : Matrix (Fin 1) (Fin 1) ℕ} (hP : IsPermMatrix P) :
    stanleyWilfLimit P = 0 := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [stanleyWilfCount_of_size_one hP hn, Nat.cast_zero, Real.zero_rpow (by positivity)]
  rw [stanleyWilfLimit_def, htend.limUnder_eq]

/-- Convergence of `S_P(n)^{1/n}` to `stanleyWilfLimit P` for every nonempty permutation matrix `P`
(`1 ≤ k`). -/
theorem tendsto_stanleyWilfLimit {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    Filter.Tendsto (fun n : ℕ ↦ (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (stanleyWilfLimit P)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [stanleyWilfLimit_of_size_one hP]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [stanleyWilfCount_of_size_one hP hn, Nat.cast_zero, Real.zero_rpow (by positivity)]
  · obtain ⟨htend, heq⟩ := tendsto_and_eq_exp_neg_subadditive_lim_stanleyWilfCount hk2 hP
    rwa [heq]

/-- Every `k × k` permutation matrix `P` of size `2 ≤ k` satisfies `1 ≤ stanleyWilfLimit P`. -/
theorem one_le_stanleyWilfLimit {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    1 ≤ stanleyWilfLimit P := by
  refine ge_of_tendsto' (tendsto_stanleyWilfLimit (by omega) hP) fun n ↦ ?_
  exact Real.one_le_rpow (by exact_mod_cast one_le_stanleyWilfCount hk hP n) (by positivity)

/-- Nonnegativity of `stanleyWilfLimit P` for every nonempty permutation matrix `P` (`1 ≤ k`). -/
theorem stanleyWilfLimit_nonneg {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    0 ≤ stanleyWilfLimit P := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [stanleyWilfLimit_of_size_one hP]
  · exact zero_le_one.trans (one_le_stanleyWilfLimit hk2 hP)

/-- Supermultiplicativity upper bound `S_P(n) ≤ s_P^n` for every nonempty permutation matrix `P`
(`1 ≤ k`) and every `1 ≤ n`. -/
theorem stanleyWilfCount_le_stanleyWilfLimit_pow {k n : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (hn : 1 ≤ n) :
    (stanleyWilfCount P n : ℝ) ≤ stanleyWilfLimit P ^ n := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [stanleyWilfCount_of_size_one hP hn, stanleyWilfLimit_of_size_one hP]
    simp [zero_pow (by omega : n ≠ 0)]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsw_pos : (0 : ℝ) < (stanleyWilfCount P n : ℝ) :=
      Nat.cast_pos.mpr (one_le_stanleyWilfCount hk2 hP n)
    obtain ⟨-, heq⟩ := tendsto_and_eq_exp_neg_subadditive_lim_stanleyWilfCount hk2 hP
    have hlim := (subadditive_neg_log_stanleyWilfCount hk2 hP).lim_le_div
      (bddBelow_neg_log_stanleyWilfCount_div hk2 hP) (by omega : n ≠ 0)
    rw [neg_div] at hlim
    have hdiv : Real.log (stanleyWilfCount P n : ℝ) / (n : ℝ) ≤
        -(subadditive_neg_log_stanleyWilfCount hk2 hP).lim := by linarith
    have hmul := (div_le_iff₀ hn_pos).mp hdiv
    have hexp := Real.exp_le_exp.mpr
      (by linarith : Real.log (stanleyWilfCount P n : ℝ) ≤
        (n : ℝ) * (-(subadditive_neg_log_stanleyWilfCount hk2 hP).lim))
    rw [Real.exp_log hsw_pos, Real.exp_nat_mul] at hexp
    rwa [heq]

/-- Permutation-pattern formulation of the Stanley–Wilf limit: for every `π : PatternPerm`,
`(#(Equiv.Perm.avoidsFinset n π)) ^ (1 / n)` converges to `stanleyWilfLimit (π.perm.permMatrix ℕ)`
as `n → ∞`. -/
theorem tendsto_card_avoidsFinset_rpow (π : PatternPerm) :
    Filter.Tendsto
      (fun n : ℕ ↦ (#(Equiv.Perm.avoidsFinset n π) : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (stanleyWilfLimit (π.perm.permMatrix ℕ))) := by
  refine (tendsto_stanleyWilfLimit π.size_pos (isPermMatrix_permMatrix π.perm)).congr fun n ↦ ?_
  rw [stanleyWilfCount_permMatrix_eq_card_avoidsFinset]

/-- Agreement between the matrix Stanley–Wilf limit `stanleyWilfLimit (π.perm.permMatrix ℕ)`
and the canonical permutation-pattern limit `π.stanleyWilfLimit` from
`PaperLib.Combinatorics.PermutationPattern.StanleyWilf`. -/
theorem stanleyWilfLimit_permMatrix_eq_patternPerm_stanleyWilfLimit (π : PatternPerm) :
    stanleyWilfLimit (π.perm.permMatrix ℕ) = π.stanleyWilfLimit := by
  have htend₁ : Filter.Tendsto
      (fun n : ℕ ↦
        (Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern π} : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (stanleyWilfLimit (π.perm.permMatrix ℕ))) := by
    refine (tendsto_card_avoidsFinset_rpow π).congr fun n ↦ ?_
    rw [Equiv.Perm.avoidsFinset_def, Fintype.card_subtype]
  exact tendsto_nhds_unique htend₁ π.tendsto_card_avoidsPattern_rpow

/-! ### Section 4: Finite-`N` Contraction Bound, Main Quadratic Bound, and Threshold Corollary -/

/-- Finite-`N` (`N = t * n`) block-contraction root bound:
`S_P(t n)^{1 / (t n)} ≤ 15^{c_P / t} (t!)^{1 / t} (\mathrm{ex}(n, P) / n)` for `1 ≤ k`, `1 ≤ t`,
and `1 ≤ n`. -/
theorem stanleyWilfCount_rpow_le {k t n : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    (stanleyWilfCount P (t * n) : ℝ) ^ (1 / ((t * n : ℕ) : ℝ)) ≤
      ((15 : ℝ) ^ (furediHajnalLimit P / (t : ℝ))) *
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) *
        ((extremalOnes P n : ℝ) / (n : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htn_pos : (0 : ℝ) < ((t * n : ℕ) : ℝ) := by positivity
  have hsum : (stanleyWilfCount P (t * n) : ℝ) ≤
      ∑ B ∈ avoidingZeroOneMatrices P n, (#(permLifts t n B) : ℝ) := by
    exact_mod_cast stanleyWilfCount_le_sum_card_permLifts ht hP (n := n)
  have hlifts : (∑ B ∈ avoidingZeroOneMatrices P n, (#(permLifts t n B) : ℝ)) ≤
      (#(avoidingZeroOneMatrices P n) : ℝ) *
        (((t.factorial : ℝ) ^ n) * (((extremalOnes P n : ℝ) / (n : ℝ)) ^ (t * n))) := by
    calc (∑ B ∈ avoidingZeroOneMatrices P n, (#(permLifts t n B) : ℝ))
      _ ≤ ∑ _B ∈ avoidingZeroOneMatrices P n,
          ((t.factorial : ℝ) ^ n) * (((extremalOnes P n : ℝ) / (n : ℝ)) ^ (t * n)) := by
        refine Finset.sum_le_sum fun B hB ↦ ?_
        have hones : (matrixOnes B : ℝ) ≤ (extremalOnes P n : ℝ) :=
          Nat.cast_le.mpr (matrixOnes_le_extremalOnes hB)
        refine (card_permLifts_le ht hn (mem_avoidingZeroOneMatrices.mp hB).1).trans ?_
        gcongr
      _ = (#(avoidingZeroOneMatrices P n) : ℝ) *
          (((t.factorial : ℝ) ^ n) * (((extremalOnes P n : ℝ) / (n : ℝ)) ^ (t * n))) := by simp
  let R : ℝ := ((15 : ℝ) ^ (furediHajnalLimit P / (t : ℝ))) *
    ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((extremalOnes P n : ℝ) / (n : ℝ))
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; positivity
  have hR_pow : R ^ (t * n) = ((15 : ℝ) ^ (furediHajnalLimit P * (n : ℝ))) *
      (((t.factorial : ℝ) ^ n) * (((extremalOnes P n : ℝ) / (n : ℝ)) ^ (t * n))) := by
    dsimp only [R]; rw [mul_pow, mul_pow]
    have h15_pow : (((15 : ℝ) ^ (furediHajnalLimit P / (t : ℝ))) ^ (t * n)) =
        (15 : ℝ) ^ (furediHajnalLimit P * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15)]
      congr 1; push_cast; field_simp [ht_pos.ne']
    have hfac_pow : (((t.factorial : ℝ) ^ (1 / (t : ℝ))) ^ (t * n)) = (t.factorial : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (t.factorial : ℝ))]
      have hexp : (1 / (t : ℝ)) * ((t * n : ℕ) : ℝ) = (n : ℝ) := by
        push_cast; field_simp [ht_pos.ne']
      rw [hexp, Real.rpow_natCast]
    rw [h15_pow, hfac_pow, mul_assoc]
  have hcount_le_Rpow : (stanleyWilfCount P (t * n) : ℝ) ≤ R ^ (t * n) := by
    rw [hR_pow]
    exact hsum.trans (hlifts.trans
      (mul_le_mul_of_nonneg_right (card_avoidingZeroOneMatrices_le hk hP hn) (by positivity)))
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcount_le_Rpow
    (by positivity : (0 : ℝ) ≤ 1 / ((t * n : ℕ) : ℝ))
  have hrhs : (R ^ (t * n)) ^ (1 / ((t * n : ℕ) : ℝ)) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_nonneg, mul_one_div_cancel htn_pos.ne',
      Real.rpow_one]
  rwa [hrhs] at hrpow

/-- Omar's quadratic relation between the Stanley–Wilf limit and the Füredi–Hajnal limit: for every
nonempty permutation matrix `P` (`1 ≤ k`), `s_P ≤ F(c_P) c_P^2`. -/
theorem stanleyWilfLimit_le_contractionFactor_mul_sq {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    stanleyWilfLimit P ≤
      contractionFactor (furediHajnalLimit P) * furediHajnalLimit P ^ 2 := by
  rw [le_contractionFactor_mul_sq_iff (furediHajnalLimit_nonneg hk hP)]
  intro t ht
  have hlhs : Filter.Tendsto
      (fun n : ℕ ↦ (stanleyWilfCount P (t * n) : ℝ) ^ (1 / ((t * n : ℕ) : ℝ)))
      Filter.atTop (nhds (stanleyWilfLimit P)) :=
    (tendsto_stanleyWilfLimit hk hP).comp
      (Filter.tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n ht) Filter.tendsto_id)
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦ ((15 : ℝ) ^ (furediHajnalLimit P / (t : ℝ))) *
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((extremalOnes P n : ℝ) / (n : ℝ)))
      Filter.atTop
      (nhds (((15 : ℝ) ^ (furediHajnalLimit P / (t : ℝ))) *
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * furediHajnalLimit P)) :=
    tendsto_const_nhds.mul (tendsto_furediHajnalLimit hk hP)
  have hlim_le : stanleyWilfLimit P ≤ ((15 : ℝ) ^ (furediHajnalLimit P / (t : ℝ))) *
      ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * furediHajnalLimit P := by
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact stanleyWilfCount_rpow_le hk hP ht hn
  linarith

/-- Threshold corollary: whenever `P` is a nonempty permutation matrix (`1 ≤ k`) with
`17 ≤ furediHajnalLimit P`, one has `s_P ≤ F(c_P) c_P^2` with `F(c_P) < 2.88`. -/
theorem stanleyWilfLimit_le_and_contractionFactor_lt_of_seventeen_le {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P)
    (hc : 17 ≤ furediHajnalLimit P) :
    stanleyWilfLimit P ≤
        contractionFactor (furediHajnalLimit P) * furediHajnalLimit P ^ 2 ∧
      contractionFactor (furediHajnalLimit P) < 2.88 :=
  ⟨stanleyWilfLimit_le_contractionFactor_mul_sq hk hP,
    contractionFactor_lt_two_point_eight_eight hc⟩

/-- Division-free infimum bound from Theorem 1: for every nonempty
permutation matrix `P` (`1 ≤ k`),
`s_P ≤ \inf_{t \in \mathbb{N}_{\ge 1}} (t!)^{1/t} 15^{c_P / t} c_P`. -/
theorem stanleyWilfLimit_le_sInf_contraction {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    stanleyWilfLimit P ≤
      sInf ((fun t : ℕ ↦
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) *
          ((15 : ℝ) ^ (furediHajnalLimit P / (t : ℝ))) *
          furediHajnalLimit P) '' Set.Ici 1) := by
  rw [← contractionFactor_mul_sq_eq_sInf_of_nonneg (furediHajnalLimit_nonneg hk hP)]
  exact stanleyWilfLimit_le_contractionFactor_mul_sq hk hP

/-- Strict-positive-domain formulation of Theorem 1: whenever `P` is a
permutation matrix with `0 < c_P` (and hence `1 ≤ k`), `s_P ≤ F(c_P) c_P^2`. -/
theorem stanleyWilfLimit_le_contractionFactor_mul_sq_of_pos {k : ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P)
    (hc : 0 < furediHajnalLimit P) :
    stanleyWilfLimit P ≤
      contractionFactor (furediHajnalLimit P) * furediHajnalLimit P ^ 2 :=
  stanleyWilfLimit_le_contractionFactor_mul_sq (one_le_of_furediHajnalLimit_pos hc) hP

/-- Non-trivial pattern formulation of Theorem 1: for every `k × k`
permutation matrix `P` of size `2 ≤ k`, `0 < c_P` and `s_P ≤ F(c_P) c_P^2`. -/
theorem stanleyWilfLimit_le_contractionFactor_mul_sq_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    0 < furediHajnalLimit P ∧
      stanleyWilfLimit P ≤
        contractionFactor (furediHajnalLimit P) * furediHajnalLimit P ^ 2 :=
  ⟨furediHajnalLimit_pos hk hP, stanleyWilfLimit_le_contractionFactor_mul_sq (by omega) hP⟩

/-- Combined statement of Omar's Theorem 1: for every nonempty `k × k`
permutation matrix `P` (`1 ≤ k`), `s_P ≤ F(c_P) c_P^2`, and `F(c) = \log 15 + o(1)` as
`c → ∞`. -/
theorem quadratic_stanleyWilf_bound_and_asymptotics :
    (∀ {k : ℕ}, 1 ≤ k → ∀ {P : Matrix (Fin k) (Fin k) ℕ}, IsPermMatrix P →
      stanleyWilfLimit P ≤
        contractionFactor (furediHajnalLimit P) * furediHajnalLimit P ^ 2) ∧
    Filter.Tendsto contractionFactor Filter.atTop (nhds (Real.log 15)) ∧
    (fun c : ℝ ↦ contractionFactor c - Real.log 15) =o[Filter.atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  ⟨fun hk _ hP ↦ stanleyWilfLimit_le_contractionFactor_mul_sq hk hP,
    tendsto_contractionFactor_atTop, contractionFactor_sub_log_isLittleO⟩

/-- Dimension-threshold corollary of `\label{cor:288}`: every `k × k` permutation matrix `P`
of size `18 ≤ k` satisfies `17 ≤ c_P`, `s_P ≤ F(c_P) c_P^2`, and `F(c_P) < 2.88`. -/
theorem stanleyWilfLimit_le_of_eighteen_le {k : ℕ} (hk : 18 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    17 ≤ furediHajnalLimit P ∧
      stanleyWilfLimit P ≤
        contractionFactor (furediHajnalLimit P) * furediHajnalLimit P ^ 2 ∧
      contractionFactor (furediHajnalLimit P) < 2.88 := by
  have hc : 17 ≤ furediHajnalLimit P := by
    have hpred := nat_pred_le_furediHajnalLimit (by omega) hP
    have h17 : (17 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 17 ≤ k - 1)
    exact h17.trans hpred
  have hcor := stanleyWilfLimit_le_and_contractionFactor_lt_of_seventeen_le (by omega) hP hc
  exact ⟨hc, hcor.1, hcor.2⟩

/-- `PatternPerm` viewpoint of Theorem 1: for every nonempty permutation
pattern `π : PatternPerm` with permutation matrix `P = π.perm.permMatrix ℕ`,
`π.stanleyWilfLimit ≤ F(c_P) c_P^2`. -/
theorem stanleyWilfLimit_perm_le_contractionFactor_mul_sq (π : PatternPerm) :
    π.stanleyWilfLimit ≤
      contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) *
        furediHajnalLimit (π.perm.permMatrix ℕ) ^ 2 := by
  rw [← stanleyWilfLimit_permMatrix_eq_patternPerm_stanleyWilfLimit π]
  exact stanleyWilfLimit_le_contractionFactor_mul_sq π.size_pos
    (isPermMatrix_permMatrix π.perm)

/-- `PatternPerm` viewpoint of Corollary 2: whenever `π : PatternPerm`
satisfies `17 ≤ c_P` for `P = π.perm.permMatrix ℕ`, one has `π.stanleyWilfLimit ≤ F(c_P) c_P^2`
with `F(c_P) < 2.88`. -/
theorem stanleyWilfLimit_perm_le_and_contractionFactor_lt_of_seventeen_le (π : PatternPerm)
    (hc : 17 ≤ furediHajnalLimit (π.perm.permMatrix ℕ)) :
    π.stanleyWilfLimit ≤
        contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) *
          furediHajnalLimit (π.perm.permMatrix ℕ) ^ 2 ∧
      contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) < 2.88 :=
  ⟨stanleyWilfLimit_perm_le_contractionFactor_mul_sq π,
    contractionFactor_lt_two_point_eight_eight hc⟩

/-- Dimension-threshold `PatternPerm` corollary of `\label{cor:288}`: every `π : PatternPerm`
of size `18 ≤ π.size` satisfies `17 ≤ c_P`, `π.stanleyWilfLimit ≤ F(c_P) c_P^2`, and
`F(c_P) < 2.88`. -/
theorem stanleyWilfLimit_perm_le_of_eighteen_le (π : PatternPerm) (hπ : 18 ≤ π.size) :
    17 ≤ furediHajnalLimit (π.perm.permMatrix ℕ) ∧
      π.stanleyWilfLimit ≤
        contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) *
          furediHajnalLimit (π.perm.permMatrix ℕ) ^ 2 ∧
      contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) < 2.88 := by
  rw [← stanleyWilfLimit_permMatrix_eq_patternPerm_stanleyWilfLimit π]
  exact stanleyWilfLimit_le_of_eighteen_le hπ (isPermMatrix_permMatrix π.perm)

/-! ### Section 5: Concrete Literature Benchmarks and Intended-Domain Non-Vacuity -/

private theorem permMatrix_nat_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    π.permMatrix ℕ i j = if π i = j then 1 else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]

private theorem permMatrix_nat_apply_eq_one_iff {k : ℕ} (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    π.permMatrix ℕ i j = 1 ↔ π i = j := by
  rw [permMatrix_nat_apply]; split_ifs with h <;> simp [h]

private def pairOrderEmb {n : ℕ} {x₀ x₁ : Fin n} (h : x₀ < x₁) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i.val = 0 then x₀ else x₁) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp <;> first | exact absurd hij (by decide) | exact h

private theorem matrixContains_permMatrix_one_two_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {r₀ r₁ c₀ c₁ : Fin n} (hr : r₀ < r₁) (hc : c₀ < c₁)
    (h₀ : A r₀ c₀ = 1) (h₁ : A r₁ c₁ = 1) :
    MatrixContains A ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) := by
  rw [matrixContains_def]; refine ⟨pairOrderEmb hr, pairOrderEmb hc, fun i j hp ↦ ?_⟩
  obtain rfl : i = j := (permMatrix_nat_apply_eq_one_iff 1 i j).mp hp
  fin_cases i
  · exact h₀
  · exact h₁

/-- Exact Füredi–Hajnal extremal number for the `2 × 2` identity pattern `I₂`: for every `1 ≤ n`,
`\mathrm{ex}(n, I₂) = 2n - 1`. -/
theorem extremalOnes_permMatrix_one_two {n : ℕ} (hn : 1 ≤ n) :
    extremalOnes ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) n = 2 * n - 1 := by
  let P₂ : Matrix (Fin 2) (Fin 2) ℕ := (1 : Equiv.Perm (Fin 2)).permMatrix ℕ
  apply le_antisymm
  · rw [extremalOnes_def]; refine Finset.sup_le fun A hA ↦ ?_
    obtain ⟨_, hAav⟩ := mem_avoidingZeroOneMatrices.mp hA
    let S : Finset (Fin n × Fin n) := {p : Fin n × Fin n | A p.1 p.2 = 1}
    let φ : S → Fin (2 * n - 1) := fun p ↦
      ⟨p.1.1.val + p.1.2.rev.val, by have := p.1.1.isLt; have := p.1.2.rev.isLt; omega⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨r₁, c₁⟩, hp₁⟩ ⟨⟨r₂, c₂⟩, hp₂⟩ heq
      have hval : r₁.val + c₁.rev.val = r₂.val + c₂.rev.val := congrArg Fin.val heq
      have hA₁ : A r₁ c₁ = 1 := (Finset.mem_filter.mp hp₁).2
      have hA₂ : A r₂ c₂ = 1 := (Finset.mem_filter.mp hp₂).2
      rcases lt_trichotomy r₁ r₂ with hr_lt | rfl | hr_gt
      · have hr_val : r₁.val < r₂.val := hr_lt
        have hc_lt : c₁ < c₂ := Fin.rev_lt_rev.mp (Fin.lt_def.mpr (by omega))
        exact absurd (matrixContains_permMatrix_one_two_of_lt hr_lt hc_lt hA₁ hA₂)
          ((matrixAvoids_def A P₂).mp hAav)
      · obtain rfl : c₁ = c₂ := Fin.rev_injective (Fin.ext (by omega)); rfl
      · have hr_val : r₂.val < r₁.val := hr_gt
        have hc_gt : c₂ < c₁ := Fin.rev_lt_rev.mp (Fin.lt_def.mpr (by omega))
        exact absurd (matrixContains_permMatrix_one_two_of_lt hr_gt hc_gt hA₂ hA₁)
          ((matrixAvoids_def A P₂).mp hAav)
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, Fintype.card_fin] at hcard; rwa [matrixOnes_def]
  · let z : Fin n := ⟨0, hn⟩
    let L : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun r c ↦ if r = z ∨ c = z then 1 else 0
    have hL01 : IsZeroOneMatrix L := by
      rw [isZeroOneMatrix_def]; intro r c; dsimp only [L, Matrix.of_apply]; split_ifs <;> simp
    have hLav : MatrixAvoids L P₂ := by
      rw [matrixAvoids_def, matrixContains_def]; rintro ⟨r, c, hrc⟩
      have hL11 : L (r 1) (c 1) = 1 := hrc 1 1 ((permMatrix_nat_apply_eq_one_iff 1 1 1).mpr rfl)
      have hr_pos : 0 < (r 1).val :=
        lt_of_le_of_lt (Nat.zero_le _) (r.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1))
      have hc_pos : 0 < (c 1).val :=
        lt_of_le_of_lt (Nat.zero_le _) (c.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1))
      have hrz : r 1 ≠ z := fun h ↦ by have := congrArg Fin.val h; dsimp [z] at this; omega
      have hcz : c 1 ≠ z := fun h ↦ by have := congrArg Fin.val h; dsimp [z] at this; omega
      dsimp only [L, Matrix.of_apply] at hL11; simp [hrz, hcz] at hL11
    have hLones : matrixOnes L = 2 * n - 1 := by
      rw [← hL01.sum_eq_matrixOnes, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have hz_row : (∑ c : Fin n, L z c) = n := by simp [L]
      have hne_row : ∀ r ∈ (Finset.univ : Finset (Fin n)).erase z,
          (∑ c : Fin n, L r c) = 1 := fun r hr ↦ by
        have hrz : r ≠ z := (Finset.mem_erase.mp hr).1
        have hfun : (fun c : Fin n ↦ L r c) = fun c : Fin n ↦ if c = z then 1 else 0 := by
          ext c; simp [L, hrz]
        rw [hfun]; simp
      rw [hz_row, Finset.sum_congr rfl hne_row, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]; omega
    rw [← hLones]; exact matrixOnes_le_extremalOnes (mem_avoidingZeroOneMatrices.mpr ⟨hL01, hLav⟩)

/-- Exact Füredi–Hajnal limit for the `2 × 2` identity pattern `I₂`: `c_{I₂} = 2`. -/
theorem furediHajnalLimit_permMatrix_one_two :
    furediHajnalLimit ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) = 2 := by
  let P₂ : Matrix (Fin 2) (Fin 2) ℕ := (1 : Equiv.Perm (Fin 2)).permMatrix ℕ
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (nhds (2 : ℝ)) := by
    simpa using
      tendsto_const_nhds.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
  have htend₂ : Filter.Tendsto (fun n : ℕ ↦ (extremalOnes P₂ n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (2 : ℝ)) := by
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [extremalOnes_permMatrix_one_two hn, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast; field_simp [hn_pos.ne']
  exact tendsto_nhds_unique
    (tendsto_furediHajnalLimit (by norm_num : 1 ≤ 2) (isPermMatrix_permMatrix 1)) htend₂

private theorem strictMono_fin_eq_id {n : ℕ} (τ : Equiv.Perm (Fin n)) (hmono : StrictMono τ) :
    ∀ i : Fin n, τ i = i := by
  have hle : ∀ {f : Fin n → Fin n}, StrictMono f → ∀ i : Fin n, i.val ≤ (f i).val := by
    intro f hf ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
        (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
  have hsymm : StrictMono τ.symm := fun j₁ j₂ hj ↦ by
    by_contra hge; push Not at hge
    have hle_j : τ (τ.symm j₂) ≤ τ (τ.symm j₁) := hmono.monotone hge
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle_j
    exact not_lt_of_ge hle_j hj
  refine fun i ↦ Fin.ext (le_antisymm ?_ (hle hmono i))
  have h := hle hsymm (τ i); rwa [Equiv.symm_apply_apply] at h

/-- Exact Stanley–Wilf count for the `2 × 2` identity pattern `I₂`: for every `n : ℕ`, the reverse
identity matrix is the unique `I₂`-avoiding `n × n` permutation matrix, so `S_{I₂}(n) = 1`. -/
theorem stanleyWilfCount_permMatrix_one_two (n : ℕ) :
    stanleyWilfCount ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) n = 1 := by
  let P₂ : Matrix (Fin 2) (Fin 2) ℕ := (1 : Equiv.Perm (Fin 2)).permMatrix ℕ
  let revM : Matrix (Fin n) (Fin n) ℕ := (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix ℕ
  have heq : avoidingPermMatrices P₂ n = {revM} := by
    ext A; rw [mem_avoidingPermMatrices, Finset.mem_singleton]
    constructor
    · rintro ⟨hAperm, hAav⟩
      rcases (isPermMatrix_def A).mp hAperm with ⟨σ, rfl⟩
      have hanti : ∀ i₁ i₂ : Fin n, i₁ < i₂ → σ i₂ < σ i₁ := fun i₁ i₂ hi ↦ by
        rcases lt_trichotomy (σ i₁) (σ i₂) with hlt | heq_σ | hgt
        · exact False.elim ((matrixAvoids_def _ P₂).mp hAav
            (matrixContains_permMatrix_one_two_of_lt hi hlt
              ((permMatrix_nat_apply_eq_one_iff σ i₁ (σ i₁)).mpr rfl)
              ((permMatrix_nat_apply_eq_one_iff σ i₂ (σ i₂)).mpr rfl)))
        · exact absurd (σ.injective heq_σ) hi.ne
        · exact hgt
      have hmono : StrictMono (σ.trans Fin.revPerm) := fun i₁ i₂ hi ↦ by
        simp only [Equiv.trans_apply, Fin.revPerm_apply]; exact Fin.rev_lt_rev.mpr (hanti i₁ i₂ hi)
      have hσ : σ = Fin.revPerm := by
        ext i
        have hid : (σ i).rev = i := by
          simpa [Equiv.trans_apply, Fin.revPerm_apply] using
            strictMono_fin_eq_id (σ.trans Fin.revPerm) hmono i
        have hrev := congrArg Fin.rev hid; rw [Fin.rev_rev] at hrev
        exact congrArg Fin.val hrev
      rw [hσ]
    · rintro rfl
      refine ⟨isPermMatrix_permMatrix Fin.revPerm, ?_⟩
      rw [matrixAvoids_def, matrixContains_def]; rintro ⟨r, c, hrc⟩
      have h0 : (r 0).rev = c 0 := (permMatrix_nat_apply_eq_one_iff Fin.revPerm (r 0) (c 0)).mp
        (hrc 0 0 ((permMatrix_nat_apply_eq_one_iff 1 0 0).mpr rfl))
      have h1 : (r 1).rev = c 1 := (permMatrix_nat_apply_eq_one_iff Fin.revPerm (r 1) (c 1)).mp
        (hrc 1 1 ((permMatrix_nat_apply_eq_one_iff 1 1 1).mpr rfl))
      have hr : r 0 < r 1 := r.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1)
      have hc : c 0 < c 1 := c.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1)
      exact lt_asymm hc (by rw [← h0, ← h1]; exact Fin.rev_lt_rev.mpr hr)
  rw [stanleyWilfCount_def, heq, Finset.card_singleton]

/-- Exact Stanley–Wilf limit for the `2 × 2` identity pattern `I₂`: `s_{I₂} = 1`. -/
theorem stanleyWilfLimit_permMatrix_one_two :
    stanleyWilfLimit ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) = 1 := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦
        (stanleyWilfCount ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ by rw [stanleyWilfCount_permMatrix_one_two n]; simp
  rw [stanleyWilfLimit_def, htend.limUnder_eq]

/-- Exact Stanley–Wilf limit for the classical Catalan pattern `213`:
`stanleyWilfLimit (PatternPerm.perm213.perm.permMatrix ℕ) = 4`. -/
theorem stanleyWilfLimit_perm213 :
    stanleyWilfLimit (PatternPerm.perm213.perm.permMatrix ℕ) = 4 := by
  let P := PatternPerm.perm213.perm.permMatrix ℕ
  have hcount : ∀ n : ℕ, stanleyWilfCount P n = catalan n := fun n ↦ by
    rw [stanleyWilfCount_permMatrix_eq_card_avoidsFinset, Equiv.Perm.card_avoidsFinset_perm213]
  have h4pow : ∀ {n : ℕ}, 1 ≤ n → ((4 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 4 := fun {n} hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hn_pos.ne',
      Real.rpow_one]
  have hlower : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) * ((2 * (n : ℝ)) ^ (-(2 : ℝ) / (n : ℝ))))
      Filter.atTop (nhds (4 : ℝ)) := by
    have hrpow_base := ((tendsto_rpow_div_mul_add (1 : ℝ) 1 0 zero_ne_one).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)).comp
        tendsto_natCast_atTop_atTop
    have hsq : Filter.Tendsto
        (fun n : ℕ ↦ (((2 * (n : ℝ)) ^ ((1 : ℝ) / (2 * (n : ℝ)))) ^ (4 : ℕ))⁻¹)
        Filter.atTop (nhds (1 : ℝ)) := by simpa using (hrpow_base.pow 4).inv₀ (by norm_num)
    have hrpow_inv : Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) ^ (-(2 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (1 : ℝ)) := by
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; push_cast; field_simp [hn_pos.ne']; ring
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hrpow_inv
  have htend_cat : Filter.Tendsto (fun n : ℕ ↦ (stanleyWilfCount P n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (4 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have hcat_nat : 4 ^ n ≤ (2 * n) ^ 2 * catalan n := by
        have hcb := (Nat.four_pow_lt_mul_centralBinom n hn).le
        rw [← succ_mul_catalan_eq_centralBinom n, ← Nat.mul_assoc] at hcb
        exact hcb.trans (Nat.mul_le_mul_right _ (by nlinarith))
      have hcat_real : (4 : ℝ) ^ n * (2 * (n : ℝ)) ^ (-(2 : ℝ)) ≤ (catalan n : ℝ) := by
        have hcast : (4 : ℝ) ^ n ≤ (2 * (n : ℝ)) ^ 2 * (catalan n : ℝ) := by
          exact_mod_cast hcat_nat
        rw [Real.rpow_neg (by positivity), Real.rpow_two, mul_inv_le_iff₀ (by positivity), mul_comm]
        exact hcast
      have hrpow := Real.rpow_le_rpow (by positivity) hcat_real
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rw [Real.mul_rpow (by positivity) (by positivity), h4pow (by omega),
        ← Real.rpow_mul (by positivity), mul_one_div] at hrpow
      rwa [hcount n]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hcat_le : catalan n ≤ 4 ^ n := by
        rw [catalan_eq_centralBinom_div]
        exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
      have hreal : (stanleyWilfCount P n : ℝ) ≤ (4 : ℝ) ^ n := by
        rw [hcount n]; exact_mod_cast hcat_le
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hreal
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rwa [h4pow hn] at hrpow
  exact tendsto_nhds_unique
    (tendsto_stanleyWilfLimit PatternPerm.perm213.size_pos
      (isPermMatrix_permMatrix PatternPerm.perm213.perm)) htend_cat

/-- Non-degenerate intended-domain witness in the `c_P ≥ 17` threshold regime: the `18 × 18`
non-identity permutation matrix `P₁₈ = (Equiv.swap 0 1).permMatrix ℕ` satisfies `17 ≤ c_{P₁₈}`,
`\log 15 ≤ F(c_{P₁₈}) < 2.88`, and `1 ≤ s_{P₁₈} ≤ F(c_{P₁₈}) c_{P₁₈}^2`. -/
theorem exists_nonmonotone_permMatrix_seventeen_le_witness :
    ∃ P : Matrix (Fin 18) (Fin 18) ℕ,
      IsPermMatrix P ∧
      P ≠ (1 : Equiv.Perm (Fin 18)).permMatrix ℕ ∧
      17 ≤ furediHajnalLimit P ∧
      Real.log 15 ≤ contractionFactor (furediHajnalLimit P) ∧
      contractionFactor (furediHajnalLimit P) < 2.88 ∧
      1 ≤ stanleyWilfLimit P ∧
      stanleyWilfLimit P ≤ contractionFactor (furediHajnalLimit P) * furediHajnalLimit P ^ 2 := by
  let P : Matrix (Fin 18) (Fin 18) ℕ := (Equiv.swap (0 : Fin 18) 1).permMatrix ℕ
  have hP : IsPermMatrix P := isPermMatrix_permMatrix (Equiv.swap (0 : Fin 18) 1)
  have hne : P ≠ (1 : Equiv.Perm (Fin 18)).permMatrix ℕ := fun heq ↦ by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 18) ↦ σ 0) (permMatrix_nat_injective 18 heq)
    revert h0; decide
  have hc : 17 ≤ furediHajnalLimit P := by
    have hpred := nat_pred_le_furediHajnalLimit (by norm_num : 1 ≤ 18) hP
    norm_num at hpred; exact hpred
  have hcor := stanleyWilfLimit_le_and_contractionFactor_lt_of_seventeen_le (by norm_num) hP hc
  exact ⟨P, hP, hne, hc, log_fifteen_le_contractionFactor (by linarith), hcor.2,
    one_le_stanleyWilfLimit (by norm_num : 2 ≤ 18) hP, hcor.1⟩

/-- Non-degenerate `PatternPerm` witness in the `c_P ≥ 17` threshold regime: the size-`18`
non-monotone pattern `π₁₈ = PatternPerm.ofPerm (by norm_num) (Equiv.swap 0 1)` satisfies
`π₁₈.size = 18`, `17 ≤ c_{P_{π₁₈}}`, `\log 15 ≤ F(c_{P_{π₁₈}}) < 2.88`, and
`1 ≤ π₁₈.stanleyWilfLimit ≤ F(c_{P_{π₁₈}}) c_{P_{π₁₈}}^2`. -/
theorem exists_nonmonotone_patternPerm_seventeen_le_witness :
    ∃ π : PatternPerm,
      π.size = 18 ∧
      π.perm ≠ 1 ∧
      17 ≤ furediHajnalLimit (π.perm.permMatrix ℕ) ∧
      Real.log 15 ≤ contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) ∧
      contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) < 2.88 ∧
      1 ≤ π.stanleyWilfLimit ∧
      π.stanleyWilfLimit ≤
        contractionFactor (furediHajnalLimit (π.perm.permMatrix ℕ)) *
          furediHajnalLimit (π.perm.permMatrix ℕ) ^ 2 := by
  let π : PatternPerm := PatternPerm.ofPerm (by norm_num : 0 < 18) (Equiv.swap (0 : Fin 18) 1)
  have hsz : π.size = 18 := rfl
  have hne : π.perm ≠ 1 := by
    intro heq
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 18) ↦ σ 0) heq
    revert h0; decide
  have h18 := stanleyWilfLimit_perm_le_of_eighteen_le π (by omega)
  have hsw : 1 ≤ π.stanleyWilfLimit := by
    rw [← stanleyWilfLimit_permMatrix_eq_patternPerm_stanleyWilfLimit π]
    exact one_le_stanleyWilfLimit (by omega) (isPermMatrix_permMatrix π.perm)
  exact ⟨π, hsz, hne, h18.1, log_fifteen_le_contractionFactor (by linarith), h18.2.2,
    hsw, h18.2.1⟩

end Papers.arxiv_2602_17401
