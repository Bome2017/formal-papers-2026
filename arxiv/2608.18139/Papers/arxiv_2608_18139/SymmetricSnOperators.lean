module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18139.SymmetricSnBasic
public import Papers.arxiv_2608_18139.TransferPrinciple

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Symmetric Operators $D_I$, Divided Differences $\delta_{ij}$, and Symmetrized $D_d$

This module formalizes the symmetric $S_n$ operator calculus from Section 3.1 of
`arXiv:2608.18139`: the $S_n$-side subset differential operators $D_I$, divided-difference
operators $\delta_{ij}$, and symmetrized operators $D_d = d! \sum_{|I|=d} D_I$, along with their
actions on $e_l(y_I)$, $e_h$, $\tilde{e}_h$, and $\tilde{e}_\lambda$.

## Main declarations

- `diffOpY`, `dividedDiffY`, `symmDiffOpY`: $S_n$-side operators $D_I$, $\delta_{ij}$, and $D_d$.
- `fact_C_diffOpY_esymmSubset`: $D_I e_l(y_I) = \delta_{l, |I|}$.
- `fact_D_diffOpY_esymm`: $D_I e_h = e_{h - |I|}(y_{I^c})$ for $|I| \le h$ and $0$ otherwise.
- `fact_E_dividedDiffY_diffOpY`: $\delta_{ij} D_I \eta = D_{I \cup \{i\}} \eta$ for $S_n$-symmetric
  $\eta$.
- `fact_F_symmDiffOpY_esymm`, `fact_G_symmDiffOpY_normEsymm`, `fact_H_symmDiffOpY_normEsymmPart`:
  action of $D_d$ on $e_h$, $\tilde{e}_h$, and $\tilde{e}_\lambda$.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 3.1):
  - `\label{fact:C}`: `fact_C_diffOpY_esymmSubset`.
  - `\label{fact:D}`: `fact_D_diffOpY_esymm`.
  - `\label{fact:E}`: `fact_E_dividedDiffY_diffOpY`.
  - `\label{fact:F}`: `fact_F_symmDiffOpY_esymm`.
  - `\label{fact:G}`: `fact_G_symmDiffOpY_normEsymm`.
  - `\label{fact:H}`: `fact_H_symmDiffOpY_normEsymmPart`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section FactCtoH

/-- The operator $D_I \eta(y) := \sum_{i \in I} \frac{\partial_{y_i}\eta(y)}
{\prod_{i \neq j \in I} (y_j - y_i)}$ acting on functions $\mathbb{C}^n \to \mathbb{C}$. -/
noncomputable def diffOpY {n : ℕ} (I : Finset (Fin n)) (η : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) : ℂ :=
  ∑ i ∈ I, partialDeriv i η y / ∏ j ∈ I.erase i, (y j - y i)

theorem diffOpY_def {n : ℕ} (I : Finset (Fin n)) (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    diffOpY I η y = ∑ i ∈ I, partialDeriv i η y / ∏ j ∈ I.erase i, (y j - y i) := rfl

/-- The divided-difference operator $\delta_{ij} \eta := (\eta - s_{ij}\eta)/(y_i - y_j)$. -/
noncomputable def dividedDiffY {n : ℕ} (i j : Fin n) (η : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) : ℂ :=
  (η y - η (fun k ↦ y (Equiv.swap i j k))) / (y i - y j)

theorem dividedDiffY_def {n : ℕ} (i j : Fin n) (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    dividedDiffY i j η y = (η y - η (fun k ↦ y (Equiv.swap i j k))) / (y i - y j) := rfl

/-- The symmetrized differential operator $D_d := d! \sum_{|I|=d} D_I$. -/
noncomputable def symmDiffOpY (d : ℕ) {n : ℕ} (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  (d.factorial : ℂ) * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d, diffOpY I η y

theorem symmDiffOpY_def (d : ℕ) {n : ℕ} (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    symmDiffOpY d η y =
      (d.factorial : ℂ) * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d, diffOpY I η y := rfl

private lemma eval_esymmSubset_erase_eq_alt_sum {n : ℕ} (I : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ I) (y : Fin n → ℂ) (m : ℕ) :
    MvPolynomial.eval y (esymmSubset (I.erase i) ℂ m) =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ r * y i ^ r * MvPolynomial.eval y (esymmSubset I ℂ (m - r)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit := congrArg (MvPolynomial.eval y) (esymmSubset_erase_add hi ℂ (k + 1))
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, map_add, map_mul,
      MvPolynomial.eval_X] at hsplit
    have heq : MvPolynomial.eval y (esymmSubset (I.erase i) ℂ (k + 1)) =
        MvPolynomial.eval y (esymmSubset I ℂ (k + 1)) -
          y i * MvPolynomial.eval y (esymmSubset (I.erase i) ℂ k) := by
      linear_combination hsplit.symm
    rw [heq, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.succ_sub_succ_eq_sub]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ, pow_succ]
    ring

/-- For nonempty $I \subseteq \{1,\dots,n\}$ with $|I| = d$ and pairwise distinct $y_i$
($i \in I$), $D_I e_l(y_I) = \delta_{l, d}$. -/
theorem fact_C_diffOpY_esymmSubset {n : ℕ} {I : Finset (Fin n)} (hI : I.Nonempty) (l : ℕ)
    {y : Fin n → ℂ} (hy : Set.InjOn y I) :
    diffOpY I (fun z ↦ MvPolynomial.eval z (esymmSubset I ℂ l)) y =
      if l = I.card then 1 else 0 := by
  classical
  have hd_pos : 0 < I.card := Finset.card_pos.mpr hI
  by_cases hl0 : l = 0
  · subst hl0
    have hne : (0 : ℕ) ≠ I.card := by omega
    simp [esymmSubset_zero, partialDeriv_const, diffOpY, hne]
  · by_cases hgt : I.card < l
    · have hne : l ≠ I.card := by omega
      simp [esymmSubset_eq_zero_of_card_lt ℂ hgt, partialDeriv_const, diffOpY, hne]
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hle : l ≤ I.card := Nat.le_of_not_lt hgt
      let m : ℕ := l - 1
      let P : Polynomial ℂ :=
        ∑ r ∈ Finset.range l,
          Polynomial.C ((-1 : ℂ) ^ r * MvPolynomial.eval y (esymmSubset I ℂ (m - r))) *
            Polynomial.X ^ r
      have hdeg : P.degree < (I.card : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (I.card : WithBot ℕ))]
        intro r hr
        have hr_lt : r < l := Finset.mem_range.mp hr
        calc (Polynomial.C ((-1 : ℂ) ^ r * MvPolynomial.eval y (esymmSubset I ℂ (m - r))) *
              Polynomial.X ^ r).degree
            ≤ (Polynomial.C ((-1 : ℂ) ^ r * MvPolynomial.eval y (esymmSubset I ℂ (m - r)))).degree +
              (Polynomial.X ^ r).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (r : WithBot ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · simp
          _ < (I.card : WithBot ℕ) := by
            rw [zero_add]
            exact Nat.cast_lt.mpr (hr_lt.trans_le hle)
      have hlag := Lagrange.coeff_eq_sum hy hdeg
      have hterm : ∀ i ∈ I, partialDeriv i (fun z ↦ MvPolynomial.eval z (esymmSubset I ℂ l)) y /
            ∏ j ∈ I.erase i, (y j - y i) =
          (-1 : ℂ) ^ (I.card - 1) * (P.eval (y i) / ∏ j ∈ I.erase i, (y i - y j)) := by
        intro i hi
        rw [partialDeriv_eval, pderiv_esymmSubset]
        simp only [hi, hl1, ↓reduceIte]
        have hev := eval_esymmSubset_erase_eq_alt_sum I hi y (l - 1)
        have hP : P.eval (y i) =
            ∑ r ∈ Finset.range l, (-1 : ℂ) ^ r * y i ^ r *
              MvPolynomial.eval y (esymmSubset I ℂ (m - r)) := by
          simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hev, show l - 1 + 1 = l from Nat.sub_add_cancel hl1, ← hP]
        have hprod_neg : ∏ j ∈ I.erase i, (y j - y i) =
            (-1 : ℂ) ^ (I.card - 1) * ∏ j ∈ I.erase i, (y i - y j) := by
          have hcard : (I.erase i).card = I.card - 1 := Finset.card_erase_of_mem hi
          rw [← hcard, ← Finset.prod_neg]
          refine Finset.prod_congr rfl fun j _ ↦ by ring
        rw [hprod_neg]
        have hinv : ((-1 : ℂ) ^ (I.card - 1))⁻¹ = (-1 : ℂ) ^ (I.card - 1) :=
          inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)
        calc P.eval (y i) / ((-1 : ℂ) ^ (I.card - 1) * ∏ j ∈ I.erase i, (y i - y j))
            = ((-1 : ℂ) ^ (I.card - 1))⁻¹ * (P.eval (y i) / ∏ j ∈ I.erase i, (y i - y j)) := by ring
          _ = (-1 : ℂ) ^ (I.card - 1) * (P.eval (y i) / ∏ j ∈ I.erase i, (y i - y j)) := by
              rw [hinv]
      rw [diffOpY_def, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hlag]
      have hcoeff : P.coeff (I.card - 1) =
          if I.card - 1 < l then (-1 : ℂ) ^ (I.card - 1) *
            MvPolynomial.eval y (esymmSubset I ℂ (m - (I.card - 1))) else 0 := by
        rw [Polynomial.finsetSum_coeff]
        have hterm_c : ∀ r : ℕ,
            (Polynomial.C ((-1 : ℂ) ^ r * MvPolynomial.eval y (esymmSubset I ℂ (m - r))) *
              Polynomial.X ^ r).coeff (I.card - 1) =
            if I.card - 1 = r then (-1 : ℂ) ^ r * MvPolynomial.eval y (esymmSubset I ℂ (m - r))
            else 0 := fun r ↦ Polynomial.coeff_C_mul_X_pow _ _ _
        simp_rw [hterm_c, Finset.sum_ite_eq, Finset.mem_range]
      rw [hcoeff]
      split_ifs with hlt heq heq
      · have heq' : I.card = l := by omega
        subst heq'
        simp only [m, Nat.sub_self, esymmSubset_zero, map_one, mul_one, ← pow_add, ← two_mul,
          pow_mul]
        norm_num
      · omega
      · omega
      · simp

/-- Action of $D_I$ on $e_h$: $D_I e_h = e_{h - d}(y_{I^c})$ for $h \ge d$ and $0$ for $h < d$
(with $I$ nonempty, $|I| = d$, and $y$ injective on $I$). -/
theorem fact_D_diffOpY_esymm {n : ℕ} {I : Finset (Fin n)} (hI : I.Nonempty) (h : ℕ)
    {y : Fin n → ℂ} (hy : Set.InjOn y I) :
    diffOpY I (fun z ↦ MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ h)) y =
      if I.card ≤ h then MvPolynomial.eval y (esymmSubset Iᶜ ℂ (h - I.card)) else 0 := by
  classical
  have hsplit : (fun z ↦ MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ h)) =
      fun z ↦ ∑ l ∈ Finset.range (h + 1),
        MvPolynomial.eval z (esymmSubset I ℂ l) *
          MvPolynomial.eval z (esymmSubset Iᶜ ℂ (h - l)) := by
    ext z
    rw [esymm_eq_sum_esymmSubset I ℂ h, map_sum]
    simp
  have hindep : ∀ (i : Fin n), i ∈ I → ∀ m,
      partialDeriv i (fun z ↦ MvPolynomial.eval z (esymmSubset Iᶜ ℂ m)) y = 0 := by
    intro i hi m
    rw [partialDeriv_eval, pderiv_esymmSubset]
    simp [Finset.notMem_compl.mpr hi]
  have hup_diff : ∀ (i : Fin n) (p : MvPolynomial (Fin n) ℂ),
      DifferentiableAt ℂ (fun t ↦ MvPolynomial.eval (Function.update y i t) p) (y i) := by
    intro i p
    have hup : DifferentiableAt ℂ (Function.update y i) (y i) :=
      differentiableAt_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, differentiableAt_const]
    have heval : DifferentiableAt ℂ (fun z ↦ MvPolynomial.eval z p) (Function.update y i (y i)) :=
      (MvPolynomial.hasFDerivAt_eval p _).differentiableAt
    exact heval.comp (y i) hup
  have hp : ∀ i ∈ I,
      partialDeriv i (fun z ↦ MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ h)) y =
        ∑ l ∈ Finset.range (h + 1),
          partialDeriv i (fun z ↦ MvPolynomial.eval z (esymmSubset I ℂ l)) y *
            MvPolynomial.eval y (esymmSubset Iᶜ ℂ (h - l)) := by
    intro i hi
    rw [hsplit]
    have hpd : partialDeriv i (fun z ↦ ∑ l ∈ Finset.range (h + 1),
        MvPolynomial.eval z (esymmSubset I ℂ l) *
          MvPolynomial.eval z (esymmSubset Iᶜ ℂ (h - l))) y =
        ∑ l ∈ Finset.range (h + 1), partialDeriv i (fun z ↦
          MvPolynomial.eval z (esymmSubset I ℂ l) *
            MvPolynomial.eval z (esymmSubset Iᶜ ℂ (h - l))) y := by
      simp only [partialDeriv_def]
      have hsum_fn : (fun t ↦ ∑ l ∈ Finset.range (h + 1),
          MvPolynomial.eval (Function.update y i t) (esymmSubset I ℂ l) *
            MvPolynomial.eval (Function.update y i t) (esymmSubset Iᶜ ℂ (h - l))) =
          ∑ l ∈ Finset.range (h + 1), fun t ↦
            MvPolynomial.eval (Function.update y i t) (esymmSubset I ℂ l) *
              MvPolynomial.eval (Function.update y i t) (esymmSubset Iᶜ ℂ (h - l)) := by
        ext t; simp
      rw [hsum_fn]
      exact deriv_sum fun l _ ↦ (hup_diff i (esymmSubset I ℂ l)).mul
        (hup_diff i (esymmSubset Iᶜ ℂ (h - l)))
    rw [hpd]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [partialDeriv_mul i (hup_diff i _) (hup_diff i _), hindep i hi (h - l), mul_zero, add_zero]
  rw [diffOpY_def]
  calc ∑ i ∈ I, partialDeriv i (fun z ↦ MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ h)) y /
          ∏ j ∈ I.erase i, (y j - y i)
      = ∑ i ∈ I, (∑ l ∈ Finset.range (h + 1),
          partialDeriv i (fun z ↦ MvPolynomial.eval z (esymmSubset I ℂ l)) y *
            MvPolynomial.eval y (esymmSubset Iᶜ ℂ (h - l))) /
          ∏ j ∈ I.erase i, (y j - y i) := Finset.sum_congr rfl fun i hi ↦ by rw [hp i hi]
    _ = ∑ l ∈ Finset.range (h + 1),
          diffOpY I (fun z ↦ MvPolynomial.eval z (esymmSubset I ℂ l)) y *
            MvPolynomial.eval y (esymmSubset Iᶜ ℂ (h - l)) := by
      simp_rw [Finset.sum_div, diffOpY_def, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l ∈ Finset.range (h + 1),
          (if l = I.card then 1 else 0) * MvPolynomial.eval y (esymmSubset Iᶜ ℂ (h - l)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [fact_C_diffOpY_esymmSubset hI l hy]
    _ = if I.card ≤ h then MvPolynomial.eval y (esymmSubset Iᶜ ℂ (h - I.card)) else 0 := by
      split_ifs with hle
      · rw [Finset.sum_eq_single I.card]
        · simp
        · intro l _ hl; simp [hl]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem
      · refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl_lt : l < h + 1 := Finset.mem_range.mp hl
        have hne : l ≠ I.card := by omega
        simp [hne]

/-- Divided difference relation $\delta_{ij} D_I \eta = D_J \eta$ for $i \notin I$, $j \in I$,
$J = I \cup \{i\}$, and symmetric $\eta$ differentiable on an $S_n$-invariant open neighborhood
$U$ of $y$ (with $y$ injective on $J$). -/
theorem fact_E_dividedDiffY_diffOpY {n : ℕ} {I : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ I) (hj : j ∈ I) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {η : (Fin n → ℂ) → ℂ}
    (hη_symm : ∀ σ : Equiv.Perm (Fin n), ∀ z ∈ U, η (fun k ↦ z (σ⁻¹ k)) = η z)
    {y : Fin n → ℂ} (hyU : y ∈ U) (hy : Set.InjOn y (insert i I)) :
    dividedDiffY i j (diffOpY I η) y = diffOpY (insert i I) η y := by
  classical
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  have hy_sub_ne : y i - y j ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hij (hy (Set.mem_insert i ↑I)
      (Set.mem_insert_of_mem i hj) h)
  have hsym_pderiv : ∀ k : Fin n,
      partialDeriv k η (fun m ↦ y (Equiv.swap i j m)) =
        partialDeriv (Equiv.swap i j k) η y := by
    intro k
    have heq2 : partialDeriv (Equiv.swap i j k) η y =
        partialDeriv (Equiv.swap i j k) (fun z ↦ η (fun m ↦ z (Equiv.swap i j m))) y :=
      partialDeriv_congr_nhds _ (Filter.eventually_of_mem (hU.mem_nhds hyU) fun z hz ↦ by
        have hinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
        simpa [hinv] using (hη_symm (Equiv.swap i j) z hz).symm)
    rw [heq2, partialDeriv_comp_swap, Equiv.swap_apply_self]
  let ys : Fin n → ℂ := fun m ↦ y (Equiv.swap i j m)
  have hI_sum : I = insert j (I.erase j) := (Finset.insert_erase hj).symm
  have hi_ne : i ∉ I.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
  have hj_ne : j ∉ I.erase j := Finset.notMem_erase j I
  rw [dividedDiffY_def, diffOpY_def, diffOpY_def]
  conv_lhs => rw [hI_sum, Finset.sum_insert hj_ne, Finset.sum_insert hj_ne]
  have hRHS : diffOpY (insert i I) η y =
      partialDeriv i η y / ∏ l ∈ (insert i I).erase i, (y l - y i) +
      partialDeriv j η y / ∏ l ∈ (insert i I).erase j, (y l - y j) +
      ∑ k ∈ I.erase j, partialDeriv k η y / ∏ l ∈ (insert i I).erase k, (y l - y k) := by
    rw [diffOpY_def, Finset.sum_insert hi,
      ← Finset.add_sum_erase I (fun k ↦ partialDeriv k η y / ∏ l ∈ (insert i I).erase k,
        (y l - y k)) hj]
    ring
  rw [hRHS]
  have hperm_prod_j : ∏ l ∈ I.erase j, (ys l - ys j) = ∏ l ∈ I.erase j, (y l - y i) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hli : l ≠ i := fun h ↦ hi_ne (h ▸ hl)
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    simp [ys, Equiv.swap_apply_of_ne_of_ne hli hlj]
  have hterm_j :
      (partialDeriv j η y / ∏ l ∈ I.erase j, (y l - y j) -
        partialDeriv j η ys / ∏ l ∈ I.erase j, (ys l - ys j)) / (y i - y j) =
      partialDeriv i η y / ∏ l ∈ (insert i I).erase i, (y l - y i) +
      partialDeriv j η y / ∏ l ∈ (insert i I).erase j, (y l - y j) := by
    rw [hsym_pderiv j, Equiv.swap_apply_right, hperm_prod_j]
    have hEi : (insert i I).erase i = I := Finset.erase_insert hi
    have hEj : (insert i I).erase j = insert i (I.erase j) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | hxI⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hxI⟩
      · rintro (rfl | ⟨hxj, hxI⟩)
        · exact ⟨hij, Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hxI⟩
    have hprod_i : ∏ l ∈ I, (y l - y i) = (y j - y i) * ∏ l ∈ I.erase j, (y l - y i) := by
      rw [← Finset.mul_prod_erase I _ hj]
    rw [hEi, hEj, Finset.prod_insert hi_ne, hprod_i]
    have hpj : ∏ l ∈ I.erase j, (y l - y j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l hl ↦
      sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hl)
        (hy (Set.mem_insert_of_mem i (Finset.mem_of_mem_erase hl))
          (Set.mem_insert_of_mem i hj) h)
    have hpi : ∏ l ∈ I.erase j, (y l - y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l hl ↦
      sub_ne_zero.mpr fun h ↦ hi_ne ((hy (Set.mem_insert_of_mem i (Finset.mem_of_mem_erase hl))
        (Set.mem_insert i ↑I) h) ▸ hl)
    have hji_ne : y j - y i ≠ 0 := by intro h; apply hy_sub_ne; linear_combination -h
    change (partialDeriv j η y / (∏ l ∈ I.erase j, (y l - y j)) -
        partialDeriv i η y / (∏ l ∈ I.erase j, (y l - y i))) / (y i - y j) =
      partialDeriv i η y / ((y j - y i) * (∏ l ∈ I.erase j, (y l - y i))) +
      partialDeriv j η y / ((y i - y j) * (∏ l ∈ I.erase j, (y l - y j)))
    set P : ℂ := ∏ l ∈ I.erase j, (y l - y i)
    set Q : ℂ := ∏ l ∈ I.erase j, (y l - y j)
    field_simp [hy_sub_ne, hji_ne, hpj, hpi]
    ring
  have hterm_k : ∀ k ∈ I.erase j,
      (partialDeriv k η y / ∏ l ∈ (insert j (I.erase j)).erase k, (y l - y k) -
        partialDeriv k η ys / ∏ l ∈ (insert j (I.erase j)).erase k, (ys l - ys k)) / (y i - y j) =
      partialDeriv k η y / ∏ l ∈ (insert i I).erase k, (y l - y k) := by
    intro k hk
    have hki : k ≠ i := fun h ↦ hi_ne (h ▸ hk)
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    rw [hsym_pderiv k, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hsub1 : (insert j (I.erase j)).erase k = insert j ((I.erase j).erase k) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxk, rfl | hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxk, hx⟩
      · rintro (rfl | ⟨hxk, hx⟩)
        · exact ⟨hkj.symm, Or.inl rfl⟩
        · exact ⟨hxk, Or.inr hx⟩
    have hsub2 : (insert i I).erase k = insert i (insert j ((I.erase j).erase k)) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor <;> intro hx
      · rcases hx with ⟨hxk, rfl | hxI⟩
        · exact Or.inl rfl
        · right; by_cases hxj : x = j
          · exact Or.inl hxj
          · exact Or.inr ⟨hxk, hxj, hxI⟩
      · rcases hx with rfl | rfl | ⟨hxk, hxj, hxI⟩
        · exact ⟨hki.symm, Or.inl rfl⟩
        · exact ⟨hkj.symm, Or.inr hj⟩
        · exact ⟨hxk, Or.inr hxI⟩
    have hj_not : j ∉ (I.erase j).erase k := fun h ↦
      Finset.notMem_erase j I (Finset.mem_of_mem_erase h)
    have hi_not : i ∉ insert j ((I.erase j).erase k) := by
      simp only [Finset.mem_insert, Finset.mem_erase]
      rintro (rfl | ⟨_, _, h⟩)
      · exact hij rfl
      · exact hi h
    rw [hsub1, hsub2, Finset.prod_insert hj_not, Finset.prod_insert hj_not,
      Finset.prod_insert hi_not, Finset.prod_insert hj_not]
    have hys_k : ys k = y k := by simp [ys, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hys_j : ys j = y i := by simp [ys]
    have hprod_rest : ∏ l ∈ (I.erase j).erase k, (ys l - ys k) =
        ∏ l ∈ (I.erase j).erase k, (y l - y k) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hli : l ≠ i := fun h ↦ hi_ne (h ▸ Finset.mem_of_mem_erase hl)
      have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      rw [hys_k]
      simp [ys, Equiv.swap_apply_of_ne_of_ne hli hlj]
    rw [hys_j, hprod_rest, hys_k]
    have hne1 : y j - y k ≠ 0 := sub_ne_zero.mpr fun h ↦ hkj.symm
      (hy (Set.mem_insert_of_mem i hj)
        (Set.mem_insert_of_mem i (Finset.mem_of_mem_erase hk)) h)
    have hne2 : y i - y k ≠ 0 := sub_ne_zero.mpr fun h ↦ hki.symm
      (hy (Set.mem_insert i ↑I)
        (Set.mem_insert_of_mem i (Finset.mem_of_mem_erase hk)) h)
    have hne3 : ∏ l ∈ (I.erase j).erase k, (y l - y k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr fun h ↦
        (Finset.ne_of_mem_erase hl) (hy
          (Set.mem_insert_of_mem i
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)))
          (Set.mem_insert_of_mem i (Finset.mem_of_mem_erase hk)) h)
    field_simp [hy_sub_ne, hne1, hne2, hne3]
    ring
  simp only [← hI_sum] at hterm_k ⊢
  dsimp only [ys] at hterm_j hterm_k
  rw [← hterm_j, ← Finset.sum_congr rfl hterm_k, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← add_div]
  congr 1
  ring

/-- Action of $D_d$ on $e_h$: $D_d e_h = \frac{(n-h+d)!}{(n-h)!} e_{h-d}$ for $d \le h \le n$,
and $0$ for $h < d$. -/
theorem fact_F_symmDiffOpY_esymm {n d : ℕ} (hd : 1 ≤ d) {h : ℕ} (hh : h ≤ n)
    {y : Fin n → ℂ} (hy : Function.Injective y) :
    symmDiffOpY d (fun z ↦ MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ h)) y =
      if d ≤ h then
        (((n - h + d).factorial : ℂ) / ((n - h).factorial : ℂ)) *
          MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℂ (h - d))
      else 0 := by
  classical
  rw [symmDiffOpY_def]
  have hsum : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      diffOpY I (fun z ↦ MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ h)) y =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        if d ≤ h then MvPolynomial.eval y (esymmSubset Iᶜ ℂ (h - d)) else 0 := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hcard : I.card = d := (Finset.mem_powersetCard.mp hI).2
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    rw [fact_D_diffOpY_esymm hIne h (hy.injOn), hcard]
  rw [hsum]
  split_ifs with hdh
  · simp only [esymmSubset_def, map_sum, map_prod, MvPolynomial.eval_X]
    rw [Finset.sum_comm' (t' := (Finset.univ : Finset (Fin n)).powersetCard (h - d))
      (s' := fun t ↦ (tᶜ).powersetCard d) (fun I t ↦ ?_)]
    swap
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_compl_iff_disjoint_right]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2.symm, h1⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1.symm, h3⟩⟩
    have hcount : ∀ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (h - d),
        ((tᶜ : Finset (Fin n)).powersetCard d).card = Nat.choose (n - h + d) d := by
      intro t ht
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
        (Finset.mem_powersetCard.mp ht).2]
      congr 1; omega
    simp_rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [hcount t ht]]
    rw [← Finset.mul_sum, ← mul_assoc]
    have hcomb : (d.factorial : ℂ) * (Nat.choose (n - h + d) d : ℂ) =
        ((n - h + d).factorial : ℂ) / ((n - h).factorial : ℂ) := by
      have hle_sub : d ≤ n - h + d := Nat.le_add_left d (n - h)
      have hmul : d.factorial * Nat.choose (n - h + d) d =
          (n - h + d).factorial / (n - h).factorial := by
        have h1 := Nat.choose_mul_factorial_mul_factorial hle_sub
        rw [Nat.add_sub_cancel_right] at h1
        have hpos : 0 < (n - h).factorial := Nat.factorial_pos _
        calc d.factorial * Nat.choose (n - h + d) d
            = (Nat.choose (n - h + d) d * d.factorial * (n - h).factorial) /
                (n - h).factorial := by rw [Nat.mul_div_cancel _ hpos, mul_comm]
          _ = (n - h + d).factorial / (n - h).factorial := by rw [h1]
      have hdiv_exact : (n - h).factorial ∣ (n - h + d).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hcast : ((d.factorial * Nat.choose (n - h + d) d : ℕ) : ℂ) =
          ((n - h + d).factorial : ℂ) / ((n - h).factorial : ℂ) := by
        rw [hmul, Nat.cast_div hdiv_exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      simpa using hcast
    rw [hcomb]
    congr 1
    rw [← esymmSubset_univ, esymmSubset_def, map_sum]
    simp
  · simp

/-- Action of $D_d$ on $\tilde{e}_h$: $D_d \tilde{e}_h = \tilde{e}_{h - d}$ for
$d \le h \le n$ and $0$ for $h < d$. -/
theorem fact_G_symmDiffOpY_normEsymm {n d : ℕ} (hd : 1 ≤ d) {h : ℕ} (hh : h ≤ n)
    {y : Fin n → ℂ} (hy : Function.Injective y) :
    symmDiffOpY d (fun z ↦ MvPolynomial.eval z (normEsymm n ℂ h)) y =
      if d ≤ h then MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0 := by
  classical
  have hsc : (fun z ↦ MvPolynomial.eval z (normEsymm n ℂ h)) =
      fun z ↦ (((n - h).factorial : ℂ) / (n.factorial : ℂ)) *
        MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ h) := by
    ext z; simp [normEsymm_of_le n ℂ hh, MvPolynomial.smul_eq_C_mul]
  have hlin : ∀ (c : ℂ) (f : (Fin n → ℂ) → ℂ),
      symmDiffOpY d (fun z ↦ c * f z) y = c * symmDiffOpY d f y := by
    intro c f
    simp only [symmDiffOpY_def, diffOpY_def, partialDeriv_smul, mul_div_assoc,
      ← Finset.mul_sum, mul_left_comm]
  rw [hsc, hlin, fact_F_symmDiffOpY_esymm hd hh hy]
  split_ifs with hdh
  · rw [normEsymm_of_le n ℂ (by omega), MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    have hfac1 : ((n - h).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show n - (h - d) = n - h + d by omega]
    field_simp [hfac1, hfac2]
  · simp

private lemma symmDiffOpY_add {n d : ℕ} {f g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f y) (hg : DifferentiableAt ℂ g y) :
    symmDiffOpY d (fun z ↦ f z + g z) y = symmDiffOpY d f y + symmDiffOpY d g y := by
  have hcoord : ∀ i : Fin n,
      DifferentiableAt ℂ (fun t ↦ f (Function.update y i t)) (y i) ∧
      DifferentiableAt ℂ (fun t ↦ g (Function.update y i t)) (y i) := fun i ↦ by
    have hup : DifferentiableAt ℂ (Function.update y i) (y i) :=
      differentiableAt_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, differentiableAt_const]
    have hf' : DifferentiableAt ℂ f (Function.update y i (y i)) := by
      rwa [Function.update_eq_self]
    have hg' : DifferentiableAt ℂ g (Function.update y i (y i)) := by
      rwa [Function.update_eq_self]
    exact ⟨hf'.comp (y i) hup, hg'.comp (y i) hup⟩
  simp only [symmDiffOpY_def, diffOpY_def]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_div, ← partialDeriv_add i (hcoord i).1 (hcoord i).2]
  rfl

private lemma symmDiffOpY_mul {n d : ℕ} {f g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f y) (hg : DifferentiableAt ℂ g y) :
    symmDiffOpY d (fun z ↦ f z * g z) y =
      symmDiffOpY d f y * g y + f y * symmDiffOpY d g y := by
  have hcoord : ∀ i : Fin n,
      DifferentiableAt ℂ (fun t ↦ f (Function.update y i t)) (y i) ∧
      DifferentiableAt ℂ (fun t ↦ g (Function.update y i t)) (y i) := fun i ↦ by
    have hup : DifferentiableAt ℂ (Function.update y i) (y i) :=
      differentiableAt_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, differentiableAt_const]
    have hf' : DifferentiableAt ℂ f (Function.update y i (y i)) := by
      rwa [Function.update_eq_self]
    have hg' : DifferentiableAt ℂ g (Function.update y i (y i)) := by
      rwa [Function.update_eq_self]
    exact ⟨hf'.comp (y i) hup, hg'.comp (y i) hup⟩
  simp only [symmDiffOpY_def, diffOpY_def]
  have hI : ∀ I : Finset (Fin n),
      (∑ i ∈ I, partialDeriv i (fun z ↦ f z * g z) y / ∏ j ∈ I.erase i, (y j - y i)) =
        (∑ i ∈ I, partialDeriv i f y / ∏ j ∈ I.erase i, (y j - y i)) * g y +
          f y * (∑ i ∈ I, partialDeriv i g y / ∏ j ∈ I.erase i, (y j - y i)) := by
    intro I
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_mul i (hcoord i).1 (hcoord i).2]
    ring
  rw [Finset.sum_congr rfl fun I _ ↦ hI I, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

private lemma symmDiffOpY_multiset {n d : ℕ} (hd : 1 ≤ d)
    (m : Multiset ℕ) (hm : ∀ p ∈ m, p ≤ n) {y : Fin n → ℂ} (hy : Function.Injective y) :
    symmDiffOpY d (fun z ↦ MvPolynomial.eval z (m.map (normEsymm n ℂ)).prod) y =
      (m.map fun h ↦ if d ≤ h then
        MvPolynomial.eval y ((m.erase h).map (normEsymm n ℂ)).prod *
          MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0).sum := by
  classical
  induction m using Multiset.induction with
  | empty =>
    simp [symmDiffOpY_def, diffOpY_def, partialDeriv_const]
  | @cons a m ih =>
    have ha : a ≤ n := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ p ∈ m, p ≤ n := fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp)
    have hfn : (fun z ↦ MvPolynomial.eval z ((a ::ₘ m).map (normEsymm n ℂ)).prod) =
        fun z ↦ MvPolynomial.eval z (normEsymm n ℂ a) *
          MvPolynomial.eval z (m.map (normEsymm n ℂ)).prod := by
      ext z; simp [Multiset.map_cons, Multiset.prod_cons, map_mul]
    rw [hfn, symmDiffOpY_mul ((MvPolynomial.hasFDerivAt_eval _ _).differentiableAt)
      ((MvPolynomial.hasFDerivAt_eval _ _).differentiableAt)]
    rw [fact_G_symmDiffOpY_normEsymm hd ha hy, ih hm']
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    have hrest : (m.map fun h ↦ MvPolynomial.eval y (normEsymm n ℂ a) *
        if d ≤ h then MvPolynomial.eval y ((m.erase h).map (normEsymm n ℂ)).prod *
          MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0).sum =
        (m.map fun h ↦ if d ≤ h then
          MvPolynomial.eval y (((a ::ₘ m).erase h).map (normEsymm n ℂ)).prod *
            MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0).sum := by
      congr 1
      refine Multiset.map_congr rfl fun h hh ↦ ?_
      split_ifs with hdh
      · rw [Multiset.erase_cons_tail_of_mem hh, Multiset.map_cons, Multiset.prod_cons, map_mul]
        ring
      · ring
    have hrest' : MvPolynomial.eval y (normEsymm n ℂ a) *
        (m.map fun h ↦ if d ≤ h then
          MvPolynomial.eval y ((m.erase h).map (normEsymm n ℂ)).prod *
            MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0).sum =
        (m.map fun h ↦ if d ≤ h then
          MvPolynomial.eval y (((a ::ₘ m).erase h).map (normEsymm n ℂ)).prod *
            MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0).sum := by
      rw [← Multiset.sum_map_mul_left, hrest]
    rw [hrest']
    split_ifs <;> ring

private lemma multiset_map_sum_eq_sum_count {k : ℕ} (f : ℕ → ℂ) :
    ∀ m : Multiset ℕ, (∀ p ∈ m, p ∈ Finset.Icc 1 k) →
      (m.map f).sum = ∑ h ∈ Finset.Icc 1 k, (m.count h : ℂ) * f h := by
  classical
  intro m
  induction m using Multiset.induction with
  | empty => intro _; simp
  | @cons a m ih =>
    intro hm
    have ha : a ∈ Finset.Icc 1 k := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ p ∈ m, p ∈ Finset.Icc 1 k := fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hm',
      ← Finset.add_sum_erase (Finset.Icc 1 k) _ ha,
      ← Finset.add_sum_erase (Finset.Icc 1 k) (fun h ↦ ((a ::ₘ m).count h : ℂ) * f h) ha]
    simp only [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_assoc, add_left_comm (f a)]
    congr 2
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hh)]

/-- Action of $D_d$ on $\tilde{e}_\lambda$: $D_d \tilde{e}_\lambda = \sum_{h=d}^k m_h
\tilde{e}_{\lambda - d \varepsilon_h}$ for $\lambda \vdash k$ with all parts $\le n$. -/
theorem fact_H_symmDiffOpY_normEsymmPart {n d k : ℕ} (hd : 1 ≤ d)
    (lam : k.Partition) (hlam : ∀ p ∈ lam.parts, p ≤ n)
    {y : Fin n → ℂ} (hy : Function.Injective y) :
    symmDiffOpY d (fun z ↦ MvPolynomial.eval z (normEsymmPart n ℂ lam)) y =
      ∑ h ∈ Finset.Icc d k, (lam.parts.count h : ℂ) *
        MvPolynomial.eval y (normEsymmPart n ℂ (partitionReplace₀ lam h d)) := by
  classical
  rw [normEsymmPart_def, symmDiffOpY_multiset hd lam.parts hlam hy,
    multiset_map_sum_eq_sum_count _ lam.parts
      fun p hp ↦ Finset.mem_Icc.mpr ⟨lam.parts_pos hp, lam.le_of_mem_parts hp⟩]
  have hsplit : ∑ h ∈ Finset.Icc 1 k, (lam.parts.count h : ℂ) *
      (if d ≤ h then MvPolynomial.eval y ((lam.parts.erase h).map (normEsymm n ℂ)).prod *
        MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0) =
      ∑ h ∈ Finset.Icc d k, (lam.parts.count h : ℂ) *
        (if d ≤ h then MvPolynomial.eval y ((lam.parts.erase h).map (normEsymm n ℂ)).prod *
          MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0) := by
    have hzero : ∀ h ∈ Finset.Icc 1 k, h ∉ Finset.Icc d k →
        (lam.parts.count h : ℂ) *
          (if d ≤ h then MvPolynomial.eval y ((lam.parts.erase h).map (normEsymm n ℂ)).prod *
            MvPolynomial.eval y (normEsymm n ℂ (h - d)) else 0) = 0 := by
      intro h hh hnot
      have hnd : ¬ d ≤ h := by simp only [Finset.mem_Icc] at hh hnot; omega
      simp [hnd]
    exact (Finset.sum_subset (Finset.Icc_subset_Icc hd le_rfl) hzero).symm
  rw [hsplit]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hdh : d ≤ h := (Finset.mem_Icc.mp hh).1
  simp only [hdh, ↓reduceIte]
  by_cases hmem : h ∈ lam.parts
  · rw [partitionReplace₀_of_mem lam hdh hmem,
      normEsymmPart_partitionReplace ℂ lam hdh hmem, map_mul]
  · simp [Multiset.count_eq_zero.mpr hmem]

end FactCtoH

end Papers.arxiv_2608_18139

end
