/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Terpai, "A note on numerical symmetry
   of the product-zero variety", arXiv:2607.09386 (v1), https://arxiv.org/abs/2607.09386.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09386.LeadingOrder

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.Ring

/-!
# Tail Replacement and Commutation of `Φ_L` (`arXiv:2607.09386`, Sec. 2–3)

This module completes the combinatorial reduction of Tamás Terpai's
*A note on numerical symmetry of the product-zero variety* (`symm.tex`, `arXiv:2607.09386v1`),
proving `\label{lemma:symm}` (`genPoly_perm_sim`):

1. **Large-`N` tail replacement** (`\label{sec:trunk}`, lines 100–109): replacing `x^{d_0}` by
   `Φ_{d_0}(x^N)` for sufficiently large `N` preserves `~` (`foldl_phiOp_X_pow_sim_tail`).
2. **Basis change and lattice rectangles** (`\label{sec:comm}`, `\eqref{eq:qSymm}`, Figure 1):
   changing basis `x^n ↦ x^n y^{\binom{n}{2}}` and scaling by `y^{\binom{L}{2}}` identifies the
   `x^r`-coefficients of `Φ_L(Φ_M(x^j))` and `Φ_M(Φ_L(x^j))` with sums over the rectangles
   `U = [L, M + L - r] × [M, ∞)` and `V = [L, ∞) × [M, M + L - r]` on `u + v = j - r + L + M`.
   Strict convexity of `u ↦ \binom{u}{2}` yields `qRectangles_polyLeadingEq`, hence
   `phiOp_phiOp_sim` (`Φ_a(Φ_b(f)) ~ Φ_b(Φ_a(f))`) and `genPoly_perm_sim` (`F_d ~ F_{d ∘ σ}`).

## Source correspondence

- Large-`N` tail stabilization (`symm.tex` lines 100–103): `foldl_phiOp_X_pow_sim_tail`.
- Basis change and matrix `C_L` (`symm.tex` lines 131–145): `choose_two_basis_identity`,
  `scaledMatrixEntry`, `coeff_phiOp_phiOp_X_pow_scaled`.
- Equation `(B)` (`\label{eq:qSymm}`, Figure 1): `coeff_phiOp_phiOp_X_pow_choose_two_eq`,
  `qRectangles_polyLeadingEq`.
- Commutation (`symm.tex` line 108): `phiOp_phiOp_sim`.
- `\label{lemma:symm}`: `genPoly_perm_sim`.

-/

@[expose] public section

namespace Papers.arxiv_2607_09386

open scoped BigOperators
open Polynomial

/-! ### Large-`N` tail replacement for iterated `Φ_L` -/

section TailReplacement

private noncomputable def evalPhiList (Ls : List ℕ) (f : Polynomial (ℤ[X])) :
    Polynomial (ℤ[X]) :=
  Ls.foldl (fun acc L ↦ phiOp L acc) f

@[simp]
private lemma evalPhiList_nil (f : Polynomial (ℤ[X])) : evalPhiList [] f = f :=
  rfl

@[simp]
private lemma evalPhiList_cons (L : ℕ) (Ls : List ℕ) (f : Polynomial (ℤ[X])) :
    evalPhiList (L :: Ls) f = evalPhiList Ls (phiOp L f) :=
  rfl

private lemma evalPhiList_add (Ls : List ℕ) (a b : Polynomial (ℤ[X])) :
    evalPhiList Ls (a + b) = evalPhiList Ls a + evalPhiList Ls b := by
  induction Ls generalizing a b with
  | nil => rfl
  | cons L Ls ih =>
    simp only [evalPhiList_cons, map_add, ih]

private lemma min_ydeg_evalPhiList (Ls : List ℕ) (f : Polynomial (ℤ[X])) (hf : BivarNonneg f)
    {M : ℕ} (hM : ∀ i k, (f.coeff i).coeff k ≠ 0 → M ≤ k) :
    ∀ i k, ((evalPhiList Ls f).coeff i).coeff k ≠ 0 → M ≤ k := by
  induction Ls generalizing f with
  | nil => exact hM
  | cons L Ls ih =>
    apply ih (phiOp L f) (phiOp_bivarNonneg hf)
    intro i k hik
    rw [coeff_phiOp_support] at hik
    split_ifs at hik with hiL
    · rw [finsetSum_coeff] at hik
      have hex : ∃ s ∈ f.support.filter (i ≤ ·),
          (f.coeff s * (X : ℤ[X]) ^ ((s - i) * (L - i))).coeff k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hik (Finset.sum_eq_zero hall)
      obtain ⟨s, -, hne⟩ := hex
      rw [coeff_mul_X_pow'] at hne
      split_ifs at hne with hk
      · exact (hM s (k - (s - i) * (L - i)) hne).trans (Nat.sub_le k _)
      · exact absurd rfl hne
    · simp at hik

private lemma coeff_phiOp_eq_zero_of_lt {L : ℕ} {f : Polynomial (ℤ[X])} {r : ℕ}
    (hf : ∀ s ≥ r, f.coeff s = 0) : (phiOp L f).coeff r = 0 := by
  rw [coeff_phiOp_support]
  split_ifs
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_filter] at hs
    rw [hf s hs.2, zero_mul]
  · rfl

private lemma coeff_evalPhiList_eq_zero_of_forall_ge (Ls : List ℕ) (f : Polynomial (ℤ[X]))
    (M : ℕ) (hf : ∀ s ≥ M, f.coeff s = 0) :
    ∀ i ≥ M, (evalPhiList Ls f).coeff i = 0 := by
  induction Ls generalizing f with
  | nil => exact hf
  | cons L Ls ih =>
    refine ih (phiOp L f) fun s hs ↦ coeff_phiOp_eq_zero_of_lt fun t ht ↦ hf t (hs.trans ht)

private lemma coeff_evalPhiList_eq_zero_of_not_le (Ls : List ℕ) (f : Polynomial (ℤ[X]))
    (i : ℕ) (hnot : ¬ ∀ L ∈ Ls, i ≤ L) :
    (evalPhiList Ls f).coeff i = 0 := by
  induction Ls generalizing f with
  | nil => simp at hnot
  | cons L Ls ih =>
    simp only [List.mem_cons, forall_eq_or_imp, not_and] at hnot
    by_cases hiL : i ≤ L
    · exact ih (phiOp L f) (hnot hiL)
    · refine coeff_evalPhiList_eq_zero_of_forall_ge Ls (phiOp L f) i (fun s hs ↦ ?_) i le_rfl
      rw [coeff_phiOp_support]
      have hsL : ¬ s ≤ L := by omega
      simp [hsL]

private lemma coeff_evalPhiList_X_pow_ne_zero (L : ℕ) (Ls : List ℕ) (d₀ i : ℕ) (hid : i ≤ d₀)
    (hiLs : ∀ M ∈ L :: Ls, i ≤ M) :
    ((evalPhiList (L :: Ls) (monomial d₀ (1 : ℤ[X]))).coeff i) ≠ 0 := by
  have hbase : ∀ (Ls' : List ℕ) (f : Polynomial (ℤ[X])), BivarNonneg f →
      (∀ M ∈ Ls', i ≤ M) → (∃ s ≥ i, f.coeff s ≠ 0) →
      Ls' = [] ∨ ((evalPhiList Ls' f).coeff i) ≠ 0 := by
    intro Ls'
    induction Ls' with
    | nil => intro _ _ _ _; exact Or.inl rfl
    | cons M Ls' ih =>
      intro f hf hLs' ⟨s, hsi, hfs⟩
      have hiM : i ≤ M := hLs' M List.mem_cons_self
      have hphi_ne : (phiOp M f).coeff i ≠ 0 := by
        rw [coeff_phiOp_support]
        simp only [hiM, ↓reduceIte]
        have hpos : ∀ a ∈ f.support.filter (i ≤ ·),
            HasNonnegCoeffs (f.coeff a * (X : ℤ[X]) ^ ((a - i) * (M - i))) :=
          fun a _ ↦ hasNonnegCoeffs_mul ((bivarNonneg_def.1 hf) a) (hasNonnegCoeffs_X_pow _)
        intro hsum0
        have hterm0 : f.coeff s * (X : ℤ[X]) ^ ((s - i) * (M - i)) = 0 := by
          have hs_mem : s ∈ f.support.filter (i ≤ ·) := by
            simp only [Finset.mem_filter, mem_support_iff, ne_eq]
            exact ⟨hfs, hsi⟩
          have hcoeff_sum (k : ℕ) :
              (∑ a ∈ f.support with i ≤ a,
                f.coeff a * (X : ℤ[X]) ^ ((a - i) * (M - i))).coeff k = 0 := by
            rw [hsum0, coeff_zero]
          ext k
          have hk0 := hcoeff_sum k
          rw [finsetSum_coeff] at hk0
          have hge0 : ∀ a ∈ f.support.filter (i ≤ ·),
              0 ≤ (f.coeff a * (X : ℤ[X]) ^ ((a - i) * (M - i))).coeff k :=
            fun a ha ↦ (hasNonnegCoeffs_def.1 (hpos a ha)) k
          have hsingle := Finset.single_le_sum hge0 hs_mem
          have hs0 := hge0 s hs_mem
          rw [hk0] at hsingle
          rw [coeff_zero]
          omega
        have hmul0 : (f.coeff s * (X : ℤ[X]) ^ ((s - i) * (M - i))).coeff
            ((f.coeff s).natTrailingDegree + (s - i) * (M - i)) = 0 := by
          rw [hterm0, coeff_zero]
        rw [coeff_mul_X_pow'] at hmul0
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte,
          Nat.add_sub_cancel] at hmul0
        exact coeff_natTrailingDegree_ne_zero.2 hfs hmul0
      rcases ih (phiOp M f) (phiOp_bivarNonneg hf)
          (fun x hx ↦ hLs' x (List.mem_cons_of_mem M hx)) ⟨i, le_rfl, hphi_ne⟩ with hnil | hne
      · right; simpa [hnil] using hphi_ne
      · right; exact hne
  have hres := hbase (L :: Ls) (monomial d₀ 1)
    (bivarNonneg_monomial (hasNonnegCoeffs_X_pow 0)) hiLs
    ⟨d₀, hid, by simp⟩
  exact hres.resolve_left (List.cons_ne_nil L Ls)

/-- For nonempty operator tail `Ls ≠ []` and `N ≥ d₀` such that `N - d₀ + 1` exceeds the
`natTrailingDegree` of every nonzero coefficient of `foldl Φ_j (x^{d₀})`,
`foldl Φ_j (x^{d₀}) ~ foldl Φ_j (Φ_{d₀}(x^N))`. -/
theorem foldl_phiOp_X_pow_sim_tail {Ls : List ℕ} (hLs : Ls ≠ []) (d₀ N : ℕ) (hN : d₀ ≤ N)
    (hbig : ∀ i,
      (Ls.foldl (fun acc L ↦ phiOp L acc) (monomial d₀ (1 : ℤ[X]))).coeff i ≠ 0 →
      ((Ls.foldl (fun acc L ↦ phiOp L acc) (monomial d₀ (1 : ℤ[X]))).coeff i).natTrailingDegree <
        N - d₀ + 1) :
    LeadingSim
      (Ls.foldl (fun acc L ↦ phiOp L acc) (monomial d₀ (1 : ℤ[X])))
      (Ls.foldl (fun acc L ↦ phiOp L acc) (phiOp d₀ (monomial N (1 : ℤ[X])))) := by
  change LeadingSim (evalPhiList Ls (monomial d₀ (1 : ℤ[X])))
    (evalPhiList Ls (phiOp d₀ (monomial N (1 : ℤ[X]))))
  rw [phiOp_X_pow_large d₀ N hN]
  let F : Polynomial (ℤ[X]) := monomial d₀ (1 : ℤ[X])
  let R : Polynomial (ℤ[X]) :=
    ∑ r ∈ Finset.range d₀, monomial r ((X : ℤ[X]) ^ ((N - r) * (d₀ - r)))
  rw [evalPhiList_add Ls F R, leadingSim_def]
  intro i
  rw [coeff_add]
  have hR_deg : ∀ k, ((evalPhiList Ls R).coeff i).coeff k ≠ 0 → N - d₀ + 1 ≤ k := by
    apply min_ydeg_evalPhiList Ls R
    · exact bivarNonneg_sum _ _ fun r _ ↦ bivarNonneg_monomial (hasNonnegCoeffs_X_pow _)
    · intro i' k' hk'
      simp only [R, finsetSum_coeff, coeff_monomial, Finsupp.single_apply] at hk'
      have hex : ∃ r ∈ Finset.range d₀,
          ((if r = i' then (X : ℤ[X]) ^ ((N - r) * (d₀ - r)) else 0 : ℤ[X])).coeff k' ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hk' (Finset.sum_eq_zero hall)
      obtain ⟨r, hr, hrne⟩ := hex
      rw [Finset.mem_range] at hr
      split_ifs at hrne with hri
      · rw [coeff_X_pow] at hrne
        split_ifs at hrne with hk_eq
        · rw [hk_eq]
          have hd0r : 1 ≤ d₀ - r := by omega
          have hNr : N - d₀ + 1 ≤ N - r := by omega
          calc N - d₀ + 1 ≤ N - r := hNr
            _ = (N - r) * 1 := (mul_one _).symm
            _ ≤ (N - r) * (d₀ - r) := Nat.mul_le_mul_left _ hd0r
        · exact absurd rfl hrne
      · simp at hrne
  by_cases hi : (evalPhiList Ls F).coeff i = 0
  · have hR_ge : ∀ s ≥ d₀, R.coeff s = 0 := fun s hs ↦ by
      simp only [R, finsetSum_coeff, coeff_monomial]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      simp [show r ≠ s by omega]
    have hRi : (evalPhiList Ls R).coeff i = 0 := by
      rcases le_or_gt d₀ i with hdi | hid
      · exact coeff_evalPhiList_eq_zero_of_forall_ge Ls R d₀ hR_ge i hdi
      · by_cases hiLs : ∀ L ∈ Ls, i ≤ L
        · exfalso
          rcases List.exists_cons_of_ne_nil hLs with ⟨L, Ls', rfl⟩
          exact coeff_evalPhiList_X_pow_ne_zero L Ls' d₀ i hid.le hiLs hi
        · exact coeff_evalPhiList_eq_zero_of_not_le Ls R i hiLs
    rw [hi, hRi, add_zero]
  · by_cases hRi : (evalPhiList Ls R).coeff i = 0
    · rw [hRi, add_zero]
    · refine polyLeadingEq_self_add_of_natTrailingDegree_lt hi (Or.inr ?_)
      have hmin := hR_deg ((evalPhiList Ls R).coeff i).natTrailingDegree
        (coeff_natTrailingDegree_ne_zero.2 hRi)
      exact lt_of_lt_of_le (hbig i hi) hmin

end TailReplacement

/-! ### Section 3 (`\label{sec:comm}`): Basis change, lattice rectangles, `\label{lemma:symm}` -/

section Commutation

/-- `y`-weight exponent `(L - i) * (j - i)` for `a_{i,j}^{(L)}`, after changing basis
`x^n ↦ x^n y^{\binom{n}{2}}` and scaling by `y^{\binom{L}{2}}`:
`(L - i)(j - i) + \binom{j}{2} - \binom{i}{2} + \binom{L}{2} = \binom{j - i + L}{2}`. -/
theorem choose_two_basis_identity {i j L : ℕ} (hij : i ≤ j) (hiL : i ≤ L) :
    (L - i) * (j - i) + j.choose 2 + L.choose 2 = (j - i + L).choose 2 + i.choose 2 := by
  have h2 (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      omega
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel] at hnat
      zify at hnat
      push_cast
      linarith
  have h1 := h2 j
  have h2' := h2 L
  have h3 := h2 (j - i + L)
  have h4 := h2 i
  zify [hij, hiL] at h3 ⊢
  nlinarith

/-- Matrix entry `c_{i,j}^{(L)} ∈ ℤ[y]` (`0` when `i > j` or `i > L`, else
`y^{\binom{j - i + L}{2}}`). -/
noncomputable def scaledMatrixEntry (L i j : ℕ) : ℤ[X] :=
  if i ≤ j ∧ i ≤ L then (X : ℤ[X]) ^ (j - i + L).choose 2 else 0

/-- Exact matrix-entry formula for `Φ_L(Φ_M(x^j))` after basis rescaling by `y^{\binom{r}{2}}` and
multiplying by `y^{\binom{L}{2} + \binom{M}{2}}`. -/
theorem coeff_phiOp_phiOp_X_pow_scaled (L M j r : ℕ) :
    ((phiOp L (phiOp M (monomial j (1 : ℤ[X])))).coeff r) *
        (X : ℤ[X]) ^ (j.choose 2 + L.choose 2 + M.choose 2) =
      (X : ℤ[X]) ^ r.choose 2 *
        (if r ≤ L then
          ∑ s ∈ Finset.Icc r (min j M),
            (X : ℤ[X]) ^ ((s - r + L).choose 2 + (j - s + M).choose 2)
        else 0) := by
  have hM : phiOp M (monomial j (1 : ℤ[X])) =
      ∑ s ∈ Finset.range (min j M + 1), monomial s ((X : ℤ[X]) ^ ((j - s) * (M - s))) :=
    phiOp_X_pow M j
  have hdegM : (phiOp M (monomial j (1 : ℤ[X]))).natDegree ≤ min j M := by
    rw [hM]
    exact natDegree_sum_le_of_forall_le _ _ fun s hs ↦
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
  have hcoeffM (s : ℕ) : (phiOp M (monomial j (1 : ℤ[X]))).coeff s =
      if s ≤ min j M then (X : ℤ[X]) ^ ((j - s) * (M - s)) else 0 := by
    rw [hM, finsetSum_coeff]
    simp_rw [coeff_monomial, Finsupp.single_apply]
    by_cases hs : s ≤ min j M
    · rw [Finset.sum_eq_single s]
      · simp [hs]
      · intro k _ hks; simp [hks]
      · intro hmem; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hs)) hmem
    · rw [Finset.sum_eq_zero]
      · simp [hs]
      · intro k hk
        rw [Finset.mem_range] at hk
        simp [show k ≠ s by omega]
  rw [coeff_phiOp]
  split_ifs with hrL
  · have hfilt : ∑ s ∈ Finset.Icc r (phiOp M (monomial j (1 : ℤ[X]))).natDegree,
        (phiOp M (monomial j (1 : ℤ[X]))).coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) =
      ∑ s ∈ Finset.Icc r (min j M),
        (X : ℤ[X]) ^ ((j - s) * (M - s)) * (X : ℤ[X]) ^ ((s - r) * (L - r)) := by
      let T := Finset.Icc r (phiOp M (monomial j (1 : ℤ[X]))).natDegree
      have hT_sub : T ⊆ Finset.Icc r (min j M) := fun s hs ↦ by
        simp only [T, Finset.mem_Icc] at hs ⊢
        exact ⟨hs.1, hs.2.trans hdegM⟩
      have hcong : ∑ s ∈ T, (phiOp M (monomial j (1 : ℤ[X]))).coeff s *
            (X : ℤ[X]) ^ ((s - r) * (L - r)) =
          ∑ s ∈ T, (X : ℤ[X]) ^ ((j - s) * (M - s)) * (X : ℤ[X]) ^ ((s - r) * (L - r)) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' := hT_sub hs
        simp only [Finset.mem_Icc] at hs'
        simp only [hcoeffM s, hs'.2, ↓reduceIte]
      rw [hcong]
      refine Finset.sum_subset hT_sub fun s hs1 hs2 ↦ ?_
      simp only [Finset.mem_Icc] at hs1
      simp only [T, Finset.mem_Icc, not_and, not_le] at hs2
      have hgt : (phiOp M (monomial j (1 : ℤ[X]))).natDegree < s := hs2 hs1.1
      have hc0 := coeff_eq_zero_of_natDegree_lt hgt
      simp only [hcoeffM s, hs1.2, ↓reduceIte] at hc0
      exfalso
      have h0 : ((X : ℤ[X]) ^ ((j - s) * (M - s))).coeff ((j - s) * (M - s)) = 0 := by
        rw [hc0, coeff_zero]
      simp [coeff_X_pow] at h0
    rw [hfilt, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have hsj : s ≤ j := hs.2.trans (min_le_left j M)
    have hsM : s ≤ M := hs.2.trans (min_le_right j M)
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    have h1 := choose_two_basis_identity hsj hsM
    have h2 := choose_two_basis_identity hs.1 hrL
    rw [mul_comm] at h1 h2
    omega
  · simp

/-- Rewrites `Φ_L(Φ_M(x^j))`'s `x^r`-coefficient as a sum over `U ∩ {u + v = j - r + L + M}`,
where `U = [L, M + L - r] × [M, ∞)` is the Figure 1 rectangle. -/
theorem coeff_phiOp_phiOp_X_pow_choose_two_eq (L M j r : ℕ) (hrL : r ≤ L) (hrM : r ≤ M)
    (hrj : r ≤ j) :
    let U : Finset (ℕ × ℕ) :=
      (Finset.Icc L (M + L - r)).map
        ⟨fun u ↦ (u, j - r + L + M - u), fun _ _ hab ↦ (Prod.ext_iff.1 hab).1⟩
        |>.filter (fun p ↦ M ≤ p.2)
    ((phiOp L (phiOp M (monomial j (1 : ℤ[X])))).coeff r) *
        (X : ℤ[X]) ^ (j.choose 2 + L.choose 2 + M.choose 2) =
      (X : ℤ[X]) ^ r.choose 2 *
        ∑ p ∈ U, (X : ℤ[X]) ^ (p.1.choose 2 + p.2.choose 2) := by
  dsimp only
  simp only [coeff_phiOp_phiOp_X_pow_scaled, hrL, ↓reduceIte]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ (s - r + L, j - s + M)) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_Icc] at hs
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Icc]
    refine ⟨⟨s - r + L, ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · change (s - r + L, j - r + L + M - (s - r + L)) = (s - r + L, j - s + M)
      exact Prod.ext rfl (by omega)
    · omega
  · intro s₁ hs₁ s₂ hs₂ h
    rw [Finset.mem_Icc] at hs₁ hs₂
    have h1 := (Prod.ext_iff.1 h).1
    omega
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨u', hu', heq⟩, hv⟩
    change (u', j - r + L + M - u') = (u, v) at heq
    change M ≤ v at hv
    rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩
    refine ⟨u' - L + r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    exact Prod.ext (by omega) (by omega)
  · intro s hs
    rfl

private lemma choose_two_add_lt_of_abs_sub_lt {u v u' v' : ℕ} (hsum : u + v = u' + v')
    (habs : |(u' : ℤ) - v'| < |(u : ℤ) - v|) :
    u'.choose 2 + v'.choose 2 < u.choose 2 + v.choose 2 := by
  have h2 (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      omega
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel] at hnat
      zify at hnat
      push_cast
      linarith
  have hsq : ((u' : ℤ) - v') ^ 2 < ((u : ℤ) - v) ^ 2 := by
    rcases abs_cases ((u' : ℤ) - v') with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases ((u : ℤ) - v) with ⟨h2', _⟩ | ⟨h2', _⟩ <;> nlinarith
  have h1 := h2 u; have h2' := h2 v; have h3 := h2 u'; have h4 := h2 v'
  have hz_sum : (u : ℤ) + (v : ℤ) = (u' : ℤ) + (v' : ℤ) := by exact_mod_cast hsum
  zify
  nlinarith

/-- **Equation `(B)` (`\eqref{eq:qSymm}`) on diagonal line `u + v = D` over the Figure 1 rectangles
`U = [L, M + L - r] × [M, ∞)` and `V = [L, ∞) × [M, M + L - r]`**:
`∑_{(u,v) ∈ U ∩ {u+v=D}} y^{\binom{u}{2}+\binom{v}{2}}` and
`∑_{(u,v) ∈ V ∩ {u+v=D}} y^{\binom{u}{2}+\binom{v}{2}}` have the same minimal `y`-degree term. -/
theorem qRectangles_polyLeadingEq (L M r j : ℕ) (hrL : r ≤ L) (hrM : r ≤ M) (hrj : r ≤ j) :
    let U : Finset (ℕ × ℕ) :=
      (Finset.Icc L (M + L - r)).map
        ⟨fun u ↦ (u, j - r + L + M - u), fun _ _ hab ↦ (Prod.ext_iff.1 hab).1⟩
        |>.filter (fun p ↦ M ≤ p.2)
    let V : Finset (ℕ × ℕ) :=
      (Finset.Icc M (M + L - r)).map
        ⟨fun v ↦ (j - r + L + M - v, v), fun _ _ hab ↦ (Prod.ext_iff.1 hab).2⟩
        |>.filter (fun p ↦ L ≤ p.1)
    PolyLeadingEq
      (∑ p ∈ U, (X : ℤ[X]) ^ (p.1.choose 2 + p.2.choose 2))
      (∑ p ∈ V, (X : ℤ[X]) ^ (p.1.choose 2 + p.2.choose 2)) := by
  intro U V
  let D : ℕ := j - r + L + M
  have hU_mem (p : ℕ × ℕ) : p ∈ U ↔ L ≤ p.1 ∧ M ≤ p.2 ∧ p.1 ≤ M + L - r ∧ p.1 + p.2 = D := by
    simp only [U, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨u, ⟨huL, huR⟩, heq⟩, hM⟩
      change (u, j - r + L + M - u) = p at heq
      rcases Prod.ext_iff.1 heq with ⟨hu1, hu2⟩
      exact ⟨hu1 ▸ huL, hM, hu1 ▸ huR, by dsimp only [D] at *; omega⟩
    · rintro ⟨hp1, hp2, hpR, hsum⟩
      refine ⟨⟨p.1, ⟨hp1, hpR⟩, ?_⟩, hp2⟩
      change (p.1, j - r + L + M - p.1) = p
      exact Prod.ext rfl (by dsimp only [D] at *; omega)
  have hV_mem (p : ℕ × ℕ) : p ∈ V ↔ L ≤ p.1 ∧ M ≤ p.2 ∧ p.2 ≤ M + L - r ∧ p.1 + p.2 = D := by
    simp only [V, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨v, ⟨hvM, hvR⟩, heq⟩, hL⟩
      change (j - r + L + M - v, v) = p at heq
      rcases Prod.ext_iff.1 heq with ⟨hv1, hv2⟩
      exact ⟨hL, hv2 ▸ hvM, hv2 ▸ hvR, by dsimp only [D] at *; omega⟩
    · rintro ⟨hp1, hp2, hpR, hsum⟩
      refine ⟨⟨p.2, ⟨hp2, hpR⟩, ?_⟩, hp1⟩
      change (j - r + L + M - p.2, p.2) = p
      exact Prod.ext (by dsimp only [D] at *; omega) rfl
  have hU_ne : U.Nonempty :=
    ⟨(L, j - r + M), (hU_mem _).2 ⟨le_rfl, by omega, by omega, by dsimp only [D]; omega⟩⟩
  have hV_ne : V.Nonempty :=
    ⟨(j - r + L, M), (hV_mem _).2 ⟨by omega, le_rfl, by omega, by dsimp only [D]⟩⟩
  let w : ℕ × ℕ → ℕ := fun p ↦ p.1.choose 2 + p.2.choose 2
  by_cases hD : D ≤ 2 * (M + L - r)
  · have hcommon (p : ℕ × ℕ) (hpU : p ∈ U) (hp_notV : p ∉ V) :
        ∃ q ∈ U ∩ V, w q < w p := by
      have hp := (hU_mem p).1 hpU
      have hp2_gt : M + L - r < p.2 := by
        by_contra hle
        exact hp_notV ((hV_mem p).2 ⟨hp.1, hp.2.1, not_lt.1 hle, hp.2.2.2⟩)
      dsimp only [D] at *
      have hp1_lt : p.1 < M + L - r := by omega
      by_cases hM_case : M ≤ j - r + L + M - (M + L - r)
      · refine ⟨(M + L - r, j - r + L + M - (M + L - r)), Finset.mem_inter.2
          ⟨(hU_mem _).2 ⟨by omega, hM_case, le_rfl, by omega⟩,
           (hV_mem _).2 ⟨by omega, hM_case, by omega, by omega⟩⟩, ?_⟩
        refine choose_two_add_lt_of_abs_sub_lt (by omega) ?_
        rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]
        omega
      · refine ⟨(j - r + L + M - M, M), Finset.mem_inter.2
          ⟨(hU_mem _).2 ⟨by omega, le_rfl, by omega, by omega⟩,
           (hV_mem _).2 ⟨by omega, le_rfl, by omega, by omega⟩⟩, ?_⟩
        refine choose_two_add_lt_of_abs_sub_lt (by omega) ?_
        rw [abs_of_neg (a := (p.1 : ℤ) - p.2) (by omega)]
        rcases le_or_gt M (j - r + L + M - M) with hm | hm
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
    have hcommonV (p : ℕ × ℕ) (hpV : p ∈ V) (hp_notU : p ∉ U) :
        ∃ q ∈ U ∩ V, w q < w p := by
      have hp := (hV_mem p).1 hpV
      have hp1_gt : M + L - r < p.1 := by
        by_contra hle
        exact hp_notU ((hU_mem p).2 ⟨hp.1, hp.2.1, not_lt.1 hle, hp.2.2.2⟩)
      dsimp only [D] at *
      have hp2_lt : p.2 < M + L - r := by omega
      by_cases hL_case : L ≤ j - r + L + M - (M + L - r)
      · refine ⟨(j - r + L + M - (M + L - r), M + L - r), Finset.mem_inter.2
          ⟨(hU_mem _).2 ⟨hL_case, by omega, by omega, by omega⟩,
           (hV_mem _).2 ⟨hL_case, by omega, le_rfl, by omega⟩⟩, ?_⟩
        refine choose_two_add_lt_of_abs_sub_lt (by omega) ?_
        rw [abs_of_nonpos (by omega), abs_of_pos (by omega)]
        omega
      · refine ⟨(L, j - r + L + M - L), Finset.mem_inter.2
          ⟨(hU_mem _).2 ⟨le_rfl, by omega, by omega, by omega⟩,
           (hV_mem _).2 ⟨le_rfl, by omega, by omega, by omega⟩⟩, ?_⟩
        refine choose_two_add_lt_of_abs_sub_lt (by omega) ?_
        rw [abs_of_pos (a := (p.1 : ℤ) - p.2) (by omega)]
        rcases le_or_gt L (j - r + L + M - L) with hl | hl
        · rw [abs_of_nonpos (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
    obtain ⟨pU, hpU, hpU_min⟩ := U.exists_min_image w hU_ne
    obtain ⟨pV, hpV, hpV_min⟩ := V.exists_min_image w hV_ne
    have hpU_inV : pU ∈ V := by
      by_contra hnot
      obtain ⟨q, hq, hlt⟩ := hcommon pU hpU hnot
      exact absurd (hpU_min q (Finset.mem_inter.1 hq).1) (not_le_of_gt hlt)
    have hpV_inU : pV ∈ U := by
      by_contra hnot
      obtain ⟨q, hq, hlt⟩ := hcommonV pV hpV hnot
      exact absurd (hpV_min q (Finset.mem_inter.1 hq).2) (not_le_of_gt hlt)
    have heq_min : w pU = w pV := le_antisymm (hpU_min pV hpV_inU) (hpV_min pU hpU_inV)
    refine polyLeadingEq_sum_X_pow_iff U V hU_ne hV_ne w w
      ⟨pU, hpU, pV, hpV, heq_min, hpU_min, hpV_min⟩ ⟨⟨fun x ↦ ⟨x.1, ?_, ?_⟩,
        fun y ↦ ⟨y.1, ?_, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, trivial⟩
    · by_contra hnot
      obtain ⟨q, hq, hlt⟩ := hcommon x.1 x.2.1 hnot
      exact absurd (x.2.2 q (Finset.mem_inter.1 hq).1) (not_le_of_gt hlt)
    · intro q hq
      have hx_min : w x.1 = w pU := le_antisymm (x.2.2 pU hpU) (hpU_min _ x.2.1)
      have hq_ge : w pV ≤ w q := hpV_min q hq
      omega
    · by_contra hnot
      obtain ⟨q, hq, hlt⟩ := hcommonV y.1 y.2.1 hnot
      exact absurd (y.2.2 q (Finset.mem_inter.1 hq).2) (not_le_of_gt hlt)
    · intro q hq
      have hy_min : w y.1 = w pV := le_antisymm (y.2.2 pV hpV) (hpV_min _ y.2.1)
      have hq_ge : w pU ≤ w q := hpU_min q hq
      omega
  · have hD_gt : 2 * (M + L - r) < D := not_le.1 hD
    let pU₀ : ℕ × ℕ := (M + L - r, D - (M + L - r))
    let pV₀ : ℕ × ℕ := (D - (M + L - r), M + L - r)
    have hpU₀ : pU₀ ∈ U := (hU_mem pU₀).2 ⟨by dsimp only [D, pU₀]; omega,
      by dsimp only [D, pU₀]; omega, le_rfl, by dsimp only [D, pU₀]; omega⟩
    have hpV₀ : pV₀ ∈ V := (hV_mem pV₀).2 ⟨by dsimp only [D, pV₀]; omega,
      by dsimp only [D, pV₀]; omega, le_rfl, by dsimp only [D, pV₀]; omega⟩
    have hminU : ∀ q ∈ U, w pU₀ ≤ w q := fun q hq ↦ by
      have hqp := (hU_mem q).1 hq
      rcases eq_or_lt_of_le hqp.2.2.1 with hq_eq | hq_lt
      · have : q = pU₀ := by ext <;> dsimp [pU₀] <;> omega
        rw [this]
      · refine (choose_two_add_lt_of_abs_sub_lt (by dsimp [pU₀]; omega) ?_).le
        have hq1 : q.1 ≤ M + L - r := hqp.2.2.1
        have hsum : q.1 + q.2 = D := hqp.2.2.2
        rw [abs_of_neg (by dsimp [pU₀]; omega), abs_of_neg (by omega)]
        dsimp [pU₀]; omega
    have hminV : ∀ q ∈ V, w pV₀ ≤ w q := fun q hq ↦ by
      have hqp := (hV_mem q).1 hq
      rcases eq_or_lt_of_le hqp.2.2.1 with hq_eq | hq_lt
      · have : q = pV₀ := by ext <;> dsimp [pV₀] <;> omega
        rw [this]
      · refine (choose_two_add_lt_of_abs_sub_lt (by dsimp [pV₀]; omega) ?_).le
        have hq2 : q.2 ≤ M + L - r := hqp.2.2.1
        have hsum : q.1 + q.2 = D := hqp.2.2.2
        rw [abs_of_pos (by dsimp [pV₀]; omega), abs_of_pos (by omega)]
        dsimp [pV₀]; omega
    have huniqU : ∀ q ∈ U, (∀ p ∈ U, w q ≤ w p) → q = pU₀ := fun q hq hqmin ↦ by
      have hqp := (hU_mem q).1 hq
      by_contra hne
      have hq_lt : q.1 < M + L - r := lt_of_le_of_ne hqp.2.2.1 fun h ↦ hne (by
        ext <;> dsimp [pU₀] <;> omega)
      have hlt : w pU₀ < w q := choose_two_add_lt_of_abs_sub_lt (by dsimp [pU₀]; omega) (by
        have hsum : q.1 + q.2 = D := hqp.2.2.2
        rw [abs_of_neg (by dsimp [pU₀]; omega), abs_of_neg (by omega)]
        dsimp [pU₀]; omega)
      exact absurd (hqmin pU₀ hpU₀) (not_le_of_gt hlt)
    have huniqV : ∀ q ∈ V, (∀ p ∈ V, w q ≤ w p) → q = pV₀ := fun q hq hqmin ↦ by
      have hqp := (hV_mem q).1 hq
      by_contra hne
      have hq_lt : q.2 < M + L - r := lt_of_le_of_ne hqp.2.2.1 fun h ↦ hne (by
        ext <;> dsimp [pV₀] <;> omega)
      have hlt : w pV₀ < w q := choose_two_add_lt_of_abs_sub_lt (by dsimp [pV₀]; omega) (by
        have hsum : q.1 + q.2 = D := hqp.2.2.2
        rw [abs_of_pos (by dsimp [pV₀]; omega), abs_of_pos (by omega)]
        dsimp [pV₀]; omega)
      exact absurd (hqmin pV₀ hpV₀) (not_le_of_gt hlt)
    have heq_w : w pU₀ = w pV₀ := add_comm _ _
    refine polyLeadingEq_sum_X_pow_iff U V hU_ne hV_ne w w
      ⟨pU₀, hpU₀, pV₀, hpV₀, heq_w, hminU, hminV⟩
      ⟨⟨fun _ ↦ ⟨pV₀, hpV₀, hminV⟩, fun _ ↦ ⟨pU₀, hpU₀, hminU⟩,
        fun x ↦ Subtype.ext (huniqU x.1 x.2.1 x.2.2).symm,
        fun y ↦ Subtype.ext (huniqV y.1 y.2.1 y.2.2).symm⟩, trivial⟩

private lemma polyLeadingEq_cancel_X_pow_right {m : ℕ} {p q : ℤ[X]}
    (h : PolyLeadingEq (p * (X : ℤ[X]) ^ m) (q * (X : ℤ[X]) ^ m)) : PolyLeadingEq p q := by
  have hm0 : (X : ℤ[X]) ^ m ≠ 0 := pow_ne_zero m X_ne_zero
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq, hd, hc⟩
  · exact Or.inl ⟨(mul_eq_zero.1 hp).resolve_right hm0, (mul_eq_zero.1 hq).resolve_right hm0⟩
  · have hp0 : p ≠ 0 := fun h0 ↦ hp (by simp [h0])
    have hq0 : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
    have hd' : p.natTrailingDegree = q.natTrailingDegree := by
      rw [natTrailingDegree_mul_X_pow hp0, natTrailingDegree_mul_X_pow hq0] at hd
      omega
    have htc (a : ℤ[X]) (ha0 : a ≠ 0) : (a * (X : ℤ[X]) ^ m).trailingCoeff = a.trailingCoeff := by
      rw [trailingCoeff, natTrailingDegree_mul_X_pow ha0, coeff_mul_X_pow]
      rfl
    rw [htc p hp0, htc q hq0] at hc
    exact Or.inr ⟨hp0, hq0, hd', hc⟩

/-- Commutation relation on basis monomials: `Φ_L(Φ_M(x^j)) ~ Φ_M(Φ_L(x^j))`. -/
theorem phiOp_phiOp_X_pow_sim (L M j : ℕ) :
    LeadingSim
      (phiOp L (phiOp M (monomial j (1 : ℤ[X]))))
      (phiOp M (phiOp L (monomial j (1 : ℤ[X])))) := by
  rw [leadingSim_def]
  intro r
  by_cases hr : r ≤ L ∧ r ≤ M ∧ r ≤ j
  · refine polyLeadingEq_cancel_X_pow_right (m := j.choose 2 + L.choose 2 + M.choose 2) ?_
    rw [coeff_phiOp_phiOp_X_pow_choose_two_eq L M j r hr.1 hr.2.1 hr.2.2]
    have hswap : j.choose 2 + L.choose 2 + M.choose 2 = j.choose 2 + M.choose 2 + L.choose 2 := by
      omega
    rw [hswap, coeff_phiOp_phiOp_X_pow_choose_two_eq M L j r hr.2.1 hr.1 hr.2.2]
    refine polyLeadingEq_X_pow_mul ?_
    have hrect := qRectangles_polyLeadingEq L M r j hr.1 hr.2.1 hr.2.2
    refine polyLeadingEq_trans hrect ?_
    have hsum_eq :
        ∑ p ∈ (Finset.Icc M (M + L - r)).map
            ⟨fun v ↦ (j - r + L + M - v, v), fun _ _ hab ↦ (Prod.ext_iff.1 hab).2⟩
            |>.filter (fun p ↦ L ≤ p.1),
          (X : ℤ[X]) ^ (p.1.choose 2 + p.2.choose 2) =
        ∑ p ∈ (Finset.Icc M (L + M - r)).map
            ⟨fun u ↦ (u, j - r + M + L - u), fun _ _ hab ↦ (Prod.ext_iff.1 hab).1⟩
            |>.filter (fun p ↦ L ≤ p.2),
          (X : ℤ[X]) ^ (p.1.choose 2 + p.2.choose 2) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨v', hv', heq⟩, hL⟩
        change (j - r + L + M - v', v') = (u, v) at heq
        change L ≤ u at hL
        rcases Prod.ext_iff.1 heq with ⟨hv1, hv2⟩
        dsimp only at hv1 hv2
        rw [hv2] at hv' hv1
        refine ⟨⟨v, ⟨hv'.1, by omega⟩, ?_⟩, ?_⟩
        · change (v, j - r + M + L - v) = (v, u)
          exact Prod.ext rfl (by omega)
        · change L ≤ (v, u).2
          exact hL
      · intro _ _ _ _ hab
        rcases Prod.ext_iff.1 hab with ⟨h1, h2⟩
        exact Prod.ext h2 h1
      · rintro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨u', hu', heq⟩, hL⟩
        change (u', j - r + M + L - u') = (u, v) at heq
        change L ≤ v at hL
        rcases Prod.ext_iff.1 heq with ⟨hu1, hu2⟩
        dsimp only at hu1 hu2
        rw [hu1] at hu' hu2
        refine ⟨(v, u), ⟨⟨u, ⟨hu'.1, by omega⟩, ?_⟩, ?_⟩, rfl⟩
        · change (j - r + L + M - u, u) = (v, u)
          exact Prod.ext (by omega) rfl
        · exact hL
      · intro p _; simp [add_comm]
    rw [hsum_eq]
  · have hzero (a b : ℕ) (hnot : ¬ (r ≤ a ∧ r ≤ b ∧ r ≤ j)) :
        (phiOp a (phiOp b (monomial j (1 : ℤ[X])))).coeff r = 0 := by
      by_cases hra : r ≤ a
      · rw [phiOp_X_pow, map_sum, finsetSum_coeff]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        rw [phiOp_monomial, finsetSum_coeff]
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        rw [coeff_monomial, Finsupp.single_apply]
        split_ifs with htr
        · exfalso; subst htr; omega
        · rfl
      · simp only [coeff_phiOp, hra, ↓reduceIte]
    have hnot2 : ¬ (r ≤ M ∧ r ≤ L ∧ r ≤ j) := fun ⟨h1, h2, h3⟩ ↦ hr ⟨h2, h1, h3⟩
    rw [hzero L M hr, hzero M L hnot2]

/-- **Key commutation lemma (`\label{sec:comm}`)**: for any `f ∈ ℤ_{≥ 0}[y][x]` and any `a, b : ℕ`,
`Φ_a(Φ_b(f)) ~ Φ_b(Φ_a(f))`. -/
theorem phiOp_phiOp_sim (a b : ℕ) {f : Polynomial (ℤ[X])} (hf : BivarNonneg f) :
    LeadingSim (phiOp a (phiOp b f)) (phiOp b (phiOp a f)) := by
  have hexp (L M : ℕ) :
      phiOp L (phiOp M f) =
        ∑ s ∈ f.support, (f.coeff s) • phiOp L (phiOp M (monomial s (1 : ℤ[X]))) := by
    conv_lhs => rw [as_sum_support_C_mul_X_pow f]
    simp_rw [C_mul_X_pow_eq_monomial]
    have hsm (s : ℕ) : monomial s (f.coeff s) = (f.coeff s) • monomial s (1 : ℤ[X]) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    simp_rw [hsm, map_sum, map_smul]
  rw [hexp a b, hexp b a]
  refine leadingSim_sum_of_nonneg f.support _ _ ?_ ?_ ?_
  · intro s _
    rw [bivarNonneg_def]
    intro i
    rw [smul_eq_C_mul, coeff_C_mul]
    exact hasNonnegCoeffs_mul ((bivarNonneg_def.1 hf) s)
      ((bivarNonneg_def.1 (phiOp_bivarNonneg (phiOp_bivarNonneg
        (bivarNonneg_monomial (hasNonnegCoeffs_X_pow 0))))) i)
  · intro s _
    rw [bivarNonneg_def]
    intro i
    rw [smul_eq_C_mul, coeff_C_mul]
    exact hasNonnegCoeffs_mul ((bivarNonneg_def.1 hf) s)
      ((bivarNonneg_def.1 (phiOp_bivarNonneg (phiOp_bivarNonneg
        (bivarNonneg_monomial (hasNonnegCoeffs_X_pow 0))))) i)
  · intro s _
    rw [leadingSim_def]
    intro i
    rw [smul_eq_C_mul, smul_eq_C_mul, coeff_C_mul, coeff_C_mul]
    exact polyLeadingEq_mul (polyLeadingEq_refl _)
      ((leadingSim_def _ _).1 (phiOp_phiOp_X_pow_sim a b s) i)

private lemma evalPhiList_leadingSim_of_nonneg (Ls : List ℕ) {f g : Polynomial (ℤ[X])}
    (hf : BivarNonneg f) (hg : BivarNonneg g) (hfg : LeadingSim f g) :
    LeadingSim (evalPhiList Ls f) (evalPhiList Ls g) := by
  induction Ls generalizing f g with
  | nil => exact hfg
  | cons L Ls ih =>
    simp only [evalPhiList_cons]
    exact ih (phiOp_bivarNonneg hf) (phiOp_bivarNonneg hg)
      (phiOp_leadingSim_of_nonneg L hf hg hfg)

private lemma evalPhiList_perm_sim {L₁ L₂ : List ℕ} (hperm : L₁.Perm L₂)
    {f : Polynomial (ℤ[X])} (hf : BivarNonneg f) :
    LeadingSim (evalPhiList L₁ f) (evalPhiList L₂ f) := by
  induction hperm generalizing f with
  | nil => exact leadingSim_refl f
  | @cons x l₁ l₂ _ ih =>
    simp only [evalPhiList_cons]
    exact ih (phiOp_bivarNonneg hf)
  | @swap x y l =>
    simp only [evalPhiList_cons]
    refine evalPhiList_leadingSim_of_nonneg l
      (phiOp_bivarNonneg (phiOp_bivarNonneg hf))
      (phiOp_bivarNonneg (phiOp_bivarNonneg hf)) ?_
    exact phiOp_phiOp_sim x y hf
  | @trans l₁ l₂ l₃ _ _ ih1 ih2 =>
    exact leadingSim_trans (ih1 hf) (ih2 hf)

private lemma exists_large_N {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ∃ N : ℕ, d 0 ≤ N ∧
      ∀ i, ((List.ofFn (fun j : Fin n ↦ d j.succ)).foldl (fun acc L ↦ phiOp L acc)
          (monomial (d 0) (1 : ℤ[X]))).coeff i ≠ 0 →
        (((List.ofFn (fun j : Fin n ↦ d j.succ)).foldl (fun acc L ↦ phiOp L acc)
            (monomial (d 0) (1 : ℤ[X]))).coeff i).natTrailingDegree < N - d 0 + 1 := by
  let F := (List.ofFn (fun j : Fin n ↦ d j.succ)).foldl (fun acc L ↦ phiOp L acc)
    (monomial (d 0) (1 : ℤ[X]))
  let M : ℕ := F.support.sup fun i ↦ (F.coeff i).natTrailingDegree
  refine ⟨d 0 + M + 1, by omega, fun i hi ↦ ?_⟩
  have hi_supp : i ∈ F.support := mem_support_iff.2 hi
  have hle : (F.coeff i).natTrailingDegree ≤ M :=
    Finset.le_sup (f := fun j ↦ (F.coeff j).natTrailingDegree) hi_supp
  dsimp only [F] at hle
  omega

/-- **Symmetry of `F_d` (`\label{lemma:symm}`)**: the minimal-`y`-degree terms of the
coefficients of `F_d(x, y)` are invariant under permuting the entries of `d` by any
`σ : Equiv.Perm (Fin (n + 1))`. -/
theorem genPoly_perm_sim {n : ℕ} (d : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    LeadingSim (genPoly d) (genPoly (d ∘ σ)) := by
  cases n with
  | zero =>
    have hσ0 : σ 0 = 0 := Fin.eq_zero (σ 0)
    rw [genPoly_zero, genPoly_zero, Function.comp_apply, hσ0]
  | succ m =>
    let n := m + 1
    let dσ : Fin (n + 1) → ℕ := d ∘ σ
    obtain ⟨N₁, hN₁_ge, hN₁⟩ := exists_large_N d
    obtain ⟨N₂, hN₂_ge, hN₂⟩ := exists_large_N dσ
    let N := max N₁ N₂
    have hN1 : d 0 ≤ N := hN₁_ge.trans (le_max_left _ _)
    have hN2 : dσ 0 ≤ N := hN₂_ge.trans (le_max_right _ _)
    let tail₁ : List ℕ := List.ofFn (fun j : Fin n ↦ d j.succ)
    let tail₂ : List ℕ := List.ofFn (fun j : Fin n ↦ dσ j.succ)
    have hne₁ : tail₁ ≠ [] := by
      simp [tail₁, List.ofFn_succ, n]
    have hne₂ : tail₂ ≠ [] := by
      simp [tail₂, List.ofFn_succ, n]
    have hsim₁ : LeadingSim (genPoly d)
        ((d 0 :: tail₁).foldl (fun acc L ↦ phiOp L acc) (monomial N (1 : ℤ[X]))) := by
      rw [genPoly_eq_foldl_phiOp]
      refine foldl_phiOp_X_pow_sim_tail hne₁ (d 0) N hN1 fun i hi ↦ ?_
      exact (hN₁ i hi).trans_le (by omega)
    have hsim₂ : LeadingSim (genPoly dσ)
        ((dσ 0 :: tail₂).foldl (fun acc L ↦ phiOp L acc) (monomial N (1 : ℤ[X]))) := by
      rw [genPoly_eq_foldl_phiOp]
      refine foldl_phiOp_X_pow_sim_tail hne₂ (dσ 0) N hN2 fun i hi ↦ ?_
      exact (hN₂ i hi).trans_le (by omega)
    have hlist_eq (g : Fin (n + 1) → ℕ) :
        g 0 :: List.ofFn (fun j : Fin n ↦ g j.succ) = List.ofFn g := by
      conv_rhs => rw [List.ofFn_succ]
    have hperm_full : (d 0 :: tail₁).Perm (dσ 0 :: tail₂) := by
      rw [hlist_eq d, hlist_eq dσ]
      exact (Equiv.Perm.ofFn_comp_perm σ d).symm
    have hperm_sim : LeadingSim
        ((d 0 :: tail₁).foldl (fun acc L ↦ phiOp L acc) (monomial N (1 : ℤ[X])))
        ((dσ 0 :: tail₂).foldl (fun acc L ↦ phiOp L acc) (monomial N (1 : ℤ[X]))) :=
      evalPhiList_perm_sim hperm_full (f := monomial N (1 : ℤ[X]))
        (bivarNonneg_monomial (hasNonnegCoeffs_X_pow 0))
    exact leadingSim_trans hsim₁ (leadingSim_trans hperm_sim (leadingSim_symm hsim₂))

end Commutation

end Papers.arxiv_2607_09386
