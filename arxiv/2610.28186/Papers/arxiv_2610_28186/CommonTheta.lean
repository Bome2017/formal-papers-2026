module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.SeriesTools
public import Papers.arxiv_2610_28186.ThetaKernel

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common Theta-Index Transformations

Formalization of Section 7.1 (`lem:common-theta-index-transformations`) of `arXiv:2610.28186`:
reflections and translations on BG-slices of $U_{d,k}(u,q)$, quartic slice reductions, and the
quintic three-slice positivity reduction.

## Main declarations

- `coeffU_thetaU_refl1`, `coeffU_thetaU_refl2`, `coeffU_thetaU_shift`,
  `coeffU_comb_refl1`, `coeffU_comb_refl2`, `coeffU_comb_shift`,
  `coeffU_quartic_comb_even`, `coeffU_quartic_comb_one_mod_four`,
  `coeffU_quartic_comb_neg_one_mod_four`, `isNonnegUQ_quintic_comb_of_three`:
  Lemma `lem:common-theta-index-transformations`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 7:
  Lemma `lem:common-theta-index-transformations`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Section 7.1: Common theta-index transformations -/

private noncomputable def thetaFactor (σ : ℤ) : SeriesUQ := if σ = 1 then thetaS else thetaSInv
private def signVec (d k : ℕ) (i : Fin d) : ℤ := if i.1 < d - k then 1 else -1

private lemma signVec_pm (d k : ℕ) (i : Fin d) : signVec d k i = 1 ∨ signVec d k i = -1 := by
  dsimp only [signVec]; split_ifs <;> simp

private lemma card_filter_lt_sub {d k : ℕ} (hk : k ≤ d) :
    (univ.filter fun i : Fin d ↦ i.1 < d - k).card = d - k := by
  rw [card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := mem_range.mp hm; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩), card_range]

private lemma card_filter_not_lt_sub {d k : ℕ} (hk : k ≤ d) :
    (univ.filter fun i : Fin d ↦ ¬ i.1 < d - k).card = k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
    (p := fun i : Fin d ↦ i.1 < d - k)
  rw [card_filter_lt_sub hk, card_univ, Fintype.card_fin] at h; omega

private lemma sum_signVec {d k : ℕ} (hk : k ≤ d) :
    ∑ i : Fin d, signVec d k i = (d : ℤ) - 2 * (k : ℤ) := by
  have h1 : ∑ i : Fin d, signVec d k i = (∑ i : Fin d, if i.1 < d - k then (1 : ℤ) else 0) -
      ∑ i : Fin d, if ¬ i.1 < d - k then (1 : ℤ) else 0 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by dsimp only [signVec]; split_ifs <;> ring
  rw [h1, sum_boole, sum_boole, card_filter_lt_sub hk, card_filter_not_lt_sub hk]; omega

private lemma prod_thetaFactor_signVec {d k : ℕ} (hk : k ≤ d) :
    ∏ i : Fin d, thetaFactor (signVec d k i) = thetaS ^ (d - k) * thetaSInv ^ k := by
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin d ↦ i.1 < d - k)]; congr 1
  · rw [prod_congr rfl fun i hi ↦ show thetaFactor (signVec d k i) = thetaS by
        simp [thetaFactor, signVec, (mem_filter.mp hi).2], prod_const, card_filter_lt_sub hk]
  · rw [prod_congr rfl fun i hi ↦ show thetaFactor (signVec d k i) = thetaSInv by
        simp [thetaFactor, signVec, (mem_filter.mp hi).2, show (-1 : ℤ) ≠ 1 by decide],
      prod_const, card_filter_not_lt_sub hk]

private lemma thetaFactor_support_le {σ : ℤ} {n N : ℕ} (hn : n ≤ N) {h : ℤ}
    (hh : ((thetaFactor σ).coeff n).coeff h ≠ 0) : h ∈ Icc (-(N : ℤ)) (N : ℤ) := by
  dsimp only [thetaFactor] at hh; split_ifs at hh
  · exact thetaS_support_le hn hh
  · rw [thetaSInv_def, coeff_coeff_invertU] at hh
    have hm := thetaS_support_le hn hh; rw [mem_Icc] at hm ⊢; omega

private lemma coeffU_thetaFactor_eq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (r : ℤ) :
    coeffU r (thetaFactor σ) = X ^ ((σ * r) * (2 * (σ * r) - 1)).toNat := by
  rcases hσ with rfl | rfl
  · simp [thetaFactor, coeffU_thetaS]
  · simp only [thetaFactor, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, thetaSInv_def,
      coeffU_invertU, coeffU_thetaS, neg_one_mul]

private lemma coeff_coeffU_prod_thetaFactor {m : ℕ} (σ : Fin m → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (L : ℤ) (N : ℕ) :
    (coeffU L (∏ i : Fin m, thetaFactor (σ i))).coeff N =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin m ↦ Icc (-(N : ℤ)) (N : ℤ)),
        if (∑ i : Fin m, σ i * j i = L) ∧ (∑ i : Fin m, j i * (2 * j i - 1) = (N : ℤ))
        then (1 : ℤ) else 0 := by
  induction m generalizing L N with
  | zero =>
    simp only [univ_eq_empty, prod_empty, sum_empty]
    have hlhs : (coeffU L (1 : SeriesUQ)).coeff N = if L = 0 ∧ N = 0 then (1 : ℤ) else 0 := by
      rw [coeff_coeffU, PowerSeries.coeff_one]; by_cases hN : N = 0
      · subst hN; simp [LaurentPolynomial.coeff_one]
      · simp [hN]
    have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ Icc (-(N : ℤ)) (N : ℤ)) = {Fin.elim0} := by
      ext f; simp only [Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim f Fin.elim0, fun _ i ↦ i.elim0⟩
    rw [hlhs, hpi, sum_singleton]
    simp [show (0 = L ∧ (0 : ℤ) = (N : ℤ)) ↔ (L = 0 ∧ N = 0) by omega]
  | succ m ih =>
    rw [Fin.prod_univ_succ, coeff_coeffU_mul_of_support
      (fun _ hn _ hh ↦ thetaFactor_support_le hn hh) L]
    have hterm : ∀ r ∈ Icc (-(N : ℤ)) (N : ℤ),
        (coeffU r (thetaFactor (σ 0)) *
            coeffU (L - r) (∏ i : Fin m, thetaFactor (σ i.succ))).coeff N =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ Icc (-(N : ℤ)) (N : ℤ)),
            if (σ 0 * (σ 0 * r) + ∑ i : Fin m, σ i.succ * f i = L) ∧
              ((σ 0 * r) * (2 * (σ 0 * r) - 1) + ∑ i : Fin m, f i * (2 * f i - 1) = (N : ℤ))
            then (1 : ℤ) else 0 := by
      intro r _
      have hr : σ 0 * (σ 0 * r) = r := by rcases hσ 0 with h | h <;> simp [h]
      have hj0nn := quad_nonneg_2h (σ 0 * r)
      rw [coeffU_thetaFactor_eq (hσ 0) r, coeff_X_pow_mul']
      by_cases hle : ((σ 0 * r) * (2 * (σ 0 * r) - 1)).toNat ≤ N
      · simp only [hle, ↓reduceIte]
        rw [ih (fun i ↦ σ i.succ) (fun i ↦ hσ i.succ) (L - r)
          (N - ((σ 0 * r) * (2 * (σ 0 * r) - 1)).toNat)]
        have hsub : Fintype.piFinset (fun _ : Fin m ↦
            Icc (-((N - ((σ 0 * r) * (2 * (σ 0 * r) - 1)).toNat : ℕ) : ℤ))
              ((N - ((σ 0 * r) * (2 * (σ 0 * r) - 1)).toNat : ℕ) : ℤ)) ⊆
          Fintype.piFinset (fun _ : Fin m ↦ Icc (-(N : ℤ)) (N : ℤ)) := fun f hf ↦ by
          rw [Fintype.mem_piFinset] at hf ⊢; intro i; have := mem_Icc.mp (hf i); rw [mem_Icc]; omega
        rw [← sum_subset hsub]
        · exact sum_congr rfl fun f _ ↦ by
            simp only [show ((∑ i : Fin m, σ i.succ * f i = L - r) ∧
                (∑ i : Fin m, f i * (2 * f i - 1) =
                  ((N - ((σ 0 * r) * (2 * (σ 0 * r) - 1)).toNat : ℕ) : ℤ))) ↔
              ((σ 0 * (σ 0 * r) + ∑ i : Fin m, σ i.succ * f i = L) ∧
                ((σ 0 * r) * (2 * (σ 0 * r) - 1) +
                  ∑ i : Fin m, f i * (2 * f i - 1) = (N : ℤ))) by rw [hr]; omega]
        · intro f _ hnot; refine ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ False.elim (hnot ?_)
          rw [Fintype.mem_piFinset]; intro i
          have hle_i : f i * (2 * f i - 1) ≤ ∑ k : Fin m, f k * (2 * f k - 1) :=
            single_le_sum (fun k _ ↦ quad_nonneg_2h (f k)) (mem_univ i)
          have hN : ((N - ((σ 0 * r) * (2 * (σ 0 * r) - 1)).toNat : ℕ) : ℤ) =
              (N : ℤ) - (σ 0 * r) * (2 * (σ 0 * r) - 1) := by omega
          rw [mem_Icc, hN]; constructor <;> nlinarith
      · simp only [hle, ↓reduceIte]; symm
        refine sum_eq_zero fun f _ ↦ ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ False.elim (by
          have : 0 ≤ ∑ i : Fin m, f i * (2 * f i - 1) :=
            sum_nonneg fun i _ ↦ quad_nonneg_2h (f i)
          omega)
    rw [sum_congr rfl hterm, ← sum_product']
    refine sum_bij (fun p _ ↦ Fin.cons (σ 0 * p.1) p.2) ?_ ?_ ?_ fun p _ ↦ by
      simp [Fin.sum_univ_succ]
    · intro p hp; obtain ⟨hp1, hp2⟩ := mem_product.mp hp; rw [Fintype.mem_piFinset] at hp2 ⊢
      refine Fin.cases ?_ (fun k ↦ hp2 k)
      simp only [Fin.cons_zero]; rw [mem_Icc] at hp1 ⊢
      rcases hσ 0 with h | h <;> simp [h] <;> omega
    · intro p₁ _ p₂ _ heq; have h0 : σ 0 * p₁.1 = σ 0 * p₂.1 := by simpa using congrFun heq 0
      exact Prod.ext (by rcases hσ 0 with h | h <;> simp [h] at h0 <;> omega)
        (funext fun k ↦ by simpa using congrFun heq k.succ)
    · intro j hj; rw [Fintype.mem_piFinset] at hj
      refine ⟨(σ 0 * j 0, fun k ↦ j k.succ), mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr
        fun k ↦ hj k.succ⟩, ?_⟩
      · have h0 := mem_Icc.mp (hj 0); rw [mem_Icc]; rcases hσ 0 with h | h <;> simp [h] <;> omega
      · ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
        simp only [Fin.cons_zero]; rcases hσ 0 with h | h <;> simp [h]

private lemma coeff_coeffU_thetaU {d k : ℕ} (hk : k ≤ d) (J : ℤ) (N : ℕ) :
    (coeffU J (thetaU d k)).coeff N =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Icc (-(N : ℤ)) (N : ℤ)),
        if ((k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * j i = J) ∧
          (∑ i : Fin d, j i * (2 * j i - 1) = (N : ℤ))
        then (1 : ℤ) else 0 := by
  rw [thetaU_def, mul_assoc, ← prod_thetaFactor_signVec hk, coeffU_C_T_mul,
    coeff_coeffU_prod_thetaFactor (signVec d k) (signVec_pm d k)]
  exact sum_congr rfl fun j _ ↦ by
    simp only [show ∑ i : Fin d, signVec d k i * j i = J - ((k : ℤ) / 2 - 1) ↔
      (k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * j i = J by omega]

private lemma sum_pi_indicator_bij {d N N' : ℕ} {P Q : (Fin d → ℤ) → Prop}
    [DecidablePred P] [DecidablePred Q] (e : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (he : ∀ j, P j ↔ Q (e j))
    (hP : ∀ j, P j → ∀ i, -(N : ℤ) ≤ j i ∧ j i ≤ (N : ℤ))
    (hQ : ∀ j', Q j' → ∀ i, -(N' : ℤ) ≤ j' i ∧ j' i ≤ (N' : ℤ)) :
    (∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Icc (-(N : ℤ)) (N : ℤ)),
        if P j then (1 : ℤ) else 0) =
      ∑ j' ∈ Fintype.piFinset (fun _ : Fin d ↦ Icc (-(N' : ℤ)) (N' : ℤ)),
        if Q j' then (1 : ℤ) else 0 := by
  refine sum_bij_ne_zero (fun j _ _ ↦ e j) ?_ (fun _ _ _ _ _ _ h ↦ e.injective h) ?_ ?_
  · intro j _ hj; have hpj : P j := by by_contra h; exact hj (by simp [h])
    exact Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr (hQ (e j) ((he j).mp hpj) i)
  · intro j' _ hj'; have hqj' : Q j' := by by_contra h; exact hj' (by simp [h])
    have hpj : P (e.symm j') := (he (e.symm j')).mpr (by simpa using hqj')
    exact ⟨e.symm j', Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr (hP _ hpj i),
      by simp [hpj], e.apply_symm_apply j'⟩
  · intro j _ hj; have hpj : P j := by by_contra h; exact hj (by simp [h])
    simp only [hpj, (he j).mp hpj, ↓reduceIte]

private lemma shifted_coeffU_of_bij {d k : ℕ} (hk : k ≤ d) {J J' Δ : ℤ}
    (e : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (hJ : ∀ j, (k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * j i = J →
      (k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * e j i = J')
    (hJinv : ∀ j', (k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * j' i = J' →
      (k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * e.symm j' i = J)
    (hN : ∀ j, (k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * j i = J →
      (∑ i : Fin d, e j i * (2 * e j i - 1)) - ∑ i : Fin d, j i * (2 * j i - 1) = Δ) :
    if 0 ≤ Δ then coeffU J' (thetaU d k) = X ^ Δ.toNat * coeffU J (thetaU d k)
    else X ^ (-Δ).toNat * coeffU J' (thetaU d k) = coeffU J (thetaU d k) := by
  have hbd : ∀ (M : ℕ) (j : Fin d → ℤ), ∑ i : Fin d, j i * (2 * j i - 1) = (M : ℤ) →
      ∀ i, -(M : ℤ) ≤ j i ∧ j i ≤ (M : ℤ) := fun M j hs i ↦ by
    have hle : j i * (2 * j i - 1) ≤ (M : ℤ) := by
      rw [← hs]; exact single_le_sum (fun r _ ↦ quad_nonneg_2h (j r)) (mem_univ i)
    constructor <;> nlinarith
  have hpair : ∀ N N' : ℕ, (N' : ℤ) - (N : ℤ) = Δ →
      (coeffU J' (thetaU d k)).coeff N' = (coeffU J (thetaU d k)).coeff N := fun N N' hdiff ↦ by
    rw [coeff_coeffU_thetaU hk, coeff_coeffU_thetaU hk]; symm
    refine sum_pi_indicator_bij e (fun j ↦ ⟨fun ⟨h1, _⟩ ↦ ⟨hJ j h1, by have := hN j h1; linarith⟩,
      fun ⟨h1, _⟩ ↦ by
        have h1' : (k : ℤ) / 2 - 1 + ∑ i : Fin d, signVec d k i * j i = J := by
          simpa using hJinv (e j) h1
        exact ⟨h1', by have := hN j h1'; linarith⟩⟩)
      (fun j hj ↦ hbd N j hj.2) (fun j' hj' ↦ hbd N' j' hj'.2)
  split_ifs with hΔ
  · ext N'; rw [coeff_X_pow_mul']; split_ifs with hle
    · exact hpair (N' - Δ.toNat) N' (by omega)
    · rw [coeff_coeffU_thetaU hk]
      exact sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ False.elim (by
        have hdiff := hN (e.symm j') (hJinv j' h1); simp only [Equiv.apply_symm_apply] at hdiff
        have : 0 ≤ ∑ i : Fin d, e.symm j' i * (2 * e.symm j' i - 1) :=
          sum_nonneg fun i _ ↦ quad_nonneg_2h _
        omega)
  · ext N; rw [coeff_X_pow_mul']; split_ifs with hle
    · exact hpair N (N - (-Δ).toNat) (by omega)
    · rw [coeff_coeffU_thetaU hk]; symm
      exact sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ False.elim (by
        have hdiff := hN j h1
        have : 0 ≤ ∑ i : Fin d, e j i * (2 * e j i - 1) := sum_nonneg fun i _ ↦ quad_nonneg_2h _
        omega)

private lemma sum_signVec_eq_one {d k : ℕ} (hk : k ≤ d) :
    ∑ i : Fin d, (if signVec d k i = 1 then (1 : ℤ) else 0) = (d : ℤ) - (k : ℤ) := by
  have hS := sum_signVec hk
  have h2 : ∑ i : Fin d, (2 * (if signVec d k i = 1 then (1 : ℤ) else 0) - 1) =
      ∑ i : Fin d, signVec d k i :=
    sum_congr rfl fun i _ ↦ by rcases signVec_pm d k i with h | h <;> simp [h]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hS] at h2; linarith

/-- **Lemma `lem:common-theta-index-transformations`** (first reflection): the involution
$j_i \mapsto (1 + \sigma_i)/2 - j_i$ sends $(J, N) \mapsto (d - 2 - J, N + d - 2 - 2J)$
independently of even $k \le d$. -/
theorem coeffU_thetaU_refl1 {d k : ℕ} (hk : k ≤ d) (hkeven : Even k) (J : ℤ) :
    if 0 ≤ (d : ℤ) - 2 - 2 * J then
      coeffU ((d : ℤ) - 2 - J) (thetaU d k) =
        X ^ ((d : ℤ) - 2 - 2 * J).toNat * coeffU J (thetaU d k)
    else
      X ^ (2 * J + 2 - (d : ℤ)).toNat * coeffU ((d : ℤ) - 2 - J) (thetaU d k) =
        coeffU J (thetaU d k) := by
  obtain ⟨m, rfl⟩ := hkeven
  have hm : ((m + m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun j i ↦ (if signVec d (m + m) i = 1 then 1 else 0) - j i
      invFun := fun j i ↦ (if signVec d (m + m) i = 1 then 1 else 0) - j i
      left_inv := fun _ ↦ funext fun _ ↦ by ring
      right_inv := fun _ ↦ funext fun _ ↦ by ring }
  have hsum : ∀ j : Fin d → ℤ, ∑ i : Fin d, signVec d (m + m) i * e j i =
      (d : ℤ) - (m + m : ℕ) - ∑ i : Fin d, signVec d (m + m) i * j i := fun j ↦ by
    rw [sum_congr rfl fun i _ ↦ show signVec d (m + m) i * e j i =
          (if signVec d (m + m) i = 1 then (1 : ℤ) else 0) - signVec d (m + m) i * j i by
        dsimp only [e]; rcases signVec_pm d (m + m) i with h | h <;> simp [h],
      sum_sub_distrib, sum_signVec_eq_one hk]
  have hres := shifted_coeffU_of_bij hk (J := J) (J' := (d : ℤ) - 2 - J)
    (Δ := (d : ℤ) - 2 - 2 * J) e
    (fun j hj ↦ by rw [hsum]; rw [hm] at hj ⊢; push_cast; linarith)
    (fun j' hj' ↦ by
      change (m + m : ℕ) / 2 - 1 + ∑ i, signVec d (m + m) i * e j' i = J
      rw [hsum]; rw [hm] at hj' ⊢; push_cast; linarith)
    (fun j hj ↦ by
      rw [← sum_sub_distrib, sum_congr rfl fun i _ ↦
          show e j i * (2 * e j i - 1) - j i * (2 * j i - 1) =
            (if signVec d (m + m) i = 1 then (1 : ℤ) else 0) - 2 * (signVec d (m + m) i * j i) by
          dsimp only [e]; rcases signVec_pm d (m + m) i with h | h <;> simp [h] <;> ring,
        sum_sub_distrib, ← mul_sum, sum_signVec_eq_one hk]
      rw [hm] at hj; push_cast; linarith)
  simpa only [show -((d : ℤ) - 2 - 2 * J) = 2 * J + 2 - (d : ℤ) by ring] using hres

/-- **Lemma `lem:common-theta-index-transformations`** (second reflection): the involution
$j_i \mapsto (1 - \sigma_i)/2 - j_i$ sends $(J, N) \mapsto (-2 - J, N + 2J + 2)$
independently of even $k \le d$. -/
theorem coeffU_thetaU_refl2 {d k : ℕ} (hk : k ≤ d) (hkeven : Even k) (J : ℤ) :
    if 0 ≤ 2 * J + 2 then
      coeffU (-2 - J) (thetaU d k) = X ^ (2 * J + 2).toNat * coeffU J (thetaU d k)
    else
      X ^ (-(2 * J + 2)).toNat * coeffU (-2 - J) (thetaU d k) = coeffU J (thetaU d k) := by
  obtain ⟨m, rfl⟩ := hkeven
  have hm : ((m + m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun j i ↦ (if signVec d (m + m) i = 1 then 0 else 1) - j i
      invFun := fun j i ↦ (if signVec d (m + m) i = 1 then 0 else 1) - j i
      left_inv := fun _ ↦ funext fun _ ↦ by ring
      right_inv := fun _ ↦ funext fun _ ↦ by ring }
  have hcount : ∑ i : Fin d, (if signVec d (m + m) i = 1 then (0 : ℤ) else 1) = (m + m : ℕ) := by
    have h1 := sum_signVec_eq_one hk
    have h2 : ∑ i : Fin d, ((if signVec d (m + m) i = 1 then (1 : ℤ) else 0) +
        (if signVec d (m + m) i = 1 then (0 : ℤ) else 1)) = (d : ℤ) := by
      rw [sum_congr rfl fun i _ ↦ show (if signVec d (m + m) i = 1 then (1 : ℤ) else 0) +
            (if signVec d (m + m) i = 1 then (0 : ℤ) else 1) = 1 by split_ifs <;> ring,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sum_add_distrib, h1] at h2; linarith
  have hsum : ∀ j : Fin d → ℤ, ∑ i : Fin d, signVec d (m + m) i * e j i =
      -((m + m : ℕ) : ℤ) - ∑ i : Fin d, signVec d (m + m) i * j i := fun j ↦ by
    rw [sum_congr rfl fun i _ ↦ show signVec d (m + m) i * e j i =
          -(if signVec d (m + m) i = 1 then (0 : ℤ) else 1) - signVec d (m + m) i * j i by
        dsimp only [e]; rcases signVec_pm d (m + m) i with h | h <;> simp [h]; ring,
      sum_sub_distrib, sum_neg_distrib, hcount]
  exact shifted_coeffU_of_bij hk (J := J) (J' := -2 - J) (Δ := 2 * J + 2) e
    (fun j hj ↦ by rw [hsum]; rw [hm] at hj ⊢; push_cast; linarith)
    (fun j' hj' ↦ by
      change (m + m : ℕ) / 2 - 1 + ∑ i, signVec d (m + m) i * e j' i = J
      rw [hsum]; rw [hm] at hj' ⊢; push_cast; linarith)
    (fun j hj ↦ by
      rw [← sum_sub_distrib, sum_congr rfl fun i _ ↦
          show e j i * (2 * e j i - 1) - j i * (2 * j i - 1) =
            (if signVec d (m + m) i = 1 then (0 : ℤ) else 1) + 2 * (signVec d (m + m) i * j i) by
          dsimp only [e]; rcases signVec_pm d (m + m) i with h | h <;> simp [h] <;> ring,
        sum_add_distrib, ← mul_sum, hcount]
      rw [hm] at hj; push_cast; linarith)

/-- **Lemma `lem:common-theta-index-transformations`** (translation): for every $h \in \mathbb{Z}$,
the bijection $j_i \mapsto j_i + h \sigma_i$ sends
$(J, N) \mapsto (J + d h, N + 2 d h^2 + (4 J + 4 - d) h)$ independently of even $k \le d$. -/
theorem coeffU_thetaU_shift {d k : ℕ} (hk : k ≤ d) (hkeven : Even k) (J h : ℤ) :
    let Δ : ℤ := 2 * (d : ℤ) * h ^ 2 + (4 * J + 4 - (d : ℤ)) * h
    if 0 ≤ Δ then
      coeffU (J + (d : ℤ) * h) (thetaU d k) = X ^ Δ.toNat * coeffU J (thetaU d k)
    else
      X ^ (-Δ).toNat * coeffU (J + (d : ℤ) * h) (thetaU d k) = coeffU J (thetaU d k) := by
  obtain ⟨m, rfl⟩ := hkeven
  have hm : ((m + m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun j i ↦ j i + h * signVec d (m + m) i
      invFun := fun j i ↦ j i - h * signVec d (m + m) i
      left_inv := fun _ ↦ funext fun _ ↦ by ring
      right_inv := fun _ ↦ funext fun _ ↦ by ring }
  have hS := sum_signVec hk
  have hsum : ∀ (s : ℤ) (j : Fin d → ℤ),
      ∑ i : Fin d, signVec d (m + m) i * (j i + s * signVec d (m + m) i) =
        (∑ i : Fin d, signVec d (m + m) i * j i) + (d : ℤ) * s := fun s j ↦ by
    rw [sum_congr rfl fun i _ ↦ show signVec d (m + m) i * (j i + s * signVec d (m + m) i) =
          signVec d (m + m) i * j i + s by
        rcases signVec_pm d (m + m) i with hs | hs <;> (rw [hs]; ring),
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact shifted_coeffU_of_bij hk (J := J) (J' := J + (d : ℤ) * h)
    (Δ := 2 * (d : ℤ) * h ^ 2 + (4 * J + 4 - (d : ℤ)) * h) e
    (fun j hj ↦ by
      rw [sum_congr rfl fun i _ ↦ show signVec d (m + m) i * e j i =
        signVec d (m + m) i * (j i + h * signVec d (m + m) i) from rfl, hsum h]; linarith)
    (fun j' hj' ↦ by
      rw [sum_congr rfl fun i _ ↦ show signVec d (m + m) i * e.symm j' i =
          signVec d (m + m) i * (j' i + (-h) * signVec d (m + m) i) by
        change signVec d (m + m) i * (j' i - h * signVec d (m + m) i) =
          signVec d (m + m) i * (j' i + (-h) * signVec d (m + m) i); ring,
        hsum (-h)]; linarith)
    (fun j hj ↦ by
      rw [← sum_sub_distrib, sum_congr rfl fun i _ ↦
          show e j i * (2 * e j i - 1) - j i * (2 * j i - 1) =
            4 * h * (signVec d (m + m) i * j i) + 2 * h ^ 2 - h * signVec d (m + m) i by
          simp only [e, Equiv.coe_fn_mk]
          rcases signVec_pm d (m + m) i with hs | hs <;> (rw [hs]; ring),
        sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum, hS]
      rw [hm] at hj; push_cast; linear_combination 4 * h * hj)

private lemma shifted_comb_of_basis {J J' Δ : ℤ} {c0 c2 c4 : SeriesZ} {U0 U2 U4 : SeriesUQ}
    (h0 : if 0 ≤ Δ then coeffU J' U0 = X ^ Δ.toNat * coeffU J U0
      else X ^ (-Δ).toNat * coeffU J' U0 = coeffU J U0)
    (h2 : if 0 ≤ Δ then coeffU J' U2 = X ^ Δ.toNat * coeffU J U2
      else X ^ (-Δ).toNat * coeffU J' U2 = coeffU J U2)
    (h4 : if 0 ≤ Δ then coeffU J' U4 = X ^ Δ.toNat * coeffU J U4
      else X ^ (-Δ).toNat * coeffU J' U4 = coeffU J U4) :
    let F := liftZToUQ c0 * U0 + liftZToUQ c2 * U2 + liftZToUQ c4 * U4
    if 0 ≤ Δ then coeffU J' F = X ^ Δ.toNat * coeffU J F
    else X ^ (-Δ).toNat * coeffU J' F = coeffU J F := by
  intro F
  have hFJ' : coeffU J' F = c0 * coeffU J' U0 + c2 * coeffU J' U2 + c4 * coeffU J' U4 := by
    simp only [F, coeffU_add, coeffU_liftZToUQ_mul]
  have hFJ : coeffU J F = c0 * coeffU J U0 + c2 * coeffU J U2 + c4 * coeffU J U4 := by
    simp only [F, coeffU_add, coeffU_liftZToUQ_mul]
  split_ifs with hΔ
  · simp only [hΔ, ↓reduceIte] at h0 h2 h4; rw [hFJ', hFJ, h0, h2, h4]; ring
  · simp only [hΔ, ↓reduceIte] at h0 h2 h4; rw [hFJ', hFJ]
    linear_combination c0 * h0 + c2 * h2 + c4 * h4

/-- First reflection for any scalar linear combination of $U_{d,0}, U_{d,2}, U_{d,4}$ ($d \ge 4$).
-/
theorem coeffU_comb_refl1 {d : ℕ} (hd : 4 ≤ d) (c0 c2 c4 : SeriesZ) (J : ℤ) :
    let F := liftZToUQ c0 * thetaU d 0 + liftZToUQ c2 * thetaU d 2 + liftZToUQ c4 * thetaU d 4
    if 0 ≤ (d : ℤ) - 2 - 2 * J then
      coeffU ((d : ℤ) - 2 - J) F = X ^ ((d : ℤ) - 2 - 2 * J).toNat * coeffU J F
    else
      X ^ (2 * J + 2 - (d : ℤ)).toNat * coeffU ((d : ℤ) - 2 - J) F = coeffU J F := by
  have hneg : 2 * J + 2 - (d : ℤ) = -((d : ℤ) - 2 - 2 * J) := by ring
  have h := shifted_comb_of_basis (c0 := c0) (c2 := c2) (c4 := c4)
    (by simpa only [hneg] using coeffU_thetaU_refl1 (by omega : 0 ≤ d) ⟨0, rfl⟩ J)
    (by simpa only [hneg] using coeffU_thetaU_refl1 (by omega : 2 ≤ d) ⟨1, rfl⟩ J)
    (by simpa only [hneg] using coeffU_thetaU_refl1 hd ⟨2, rfl⟩ J)
  dsimp only at h ⊢
  rw [hneg]; exact h

/-- Second reflection for any scalar linear combination of $U_{d,0}, U_{d,2}, U_{d,4}$ ($d \ge 4$).
-/
theorem coeffU_comb_refl2 {d : ℕ} (hd : 4 ≤ d) (c0 c2 c4 : SeriesZ) (J : ℤ) :
    let F := liftZToUQ c0 * thetaU d 0 + liftZToUQ c2 * thetaU d 2 + liftZToUQ c4 * thetaU d 4
    if 0 ≤ 2 * J + 2 then
      coeffU (-2 - J) F = X ^ (2 * J + 2).toNat * coeffU J F
    else
      X ^ (-(2 * J + 2)).toNat * coeffU (-2 - J) F = coeffU J F :=
  shifted_comb_of_basis (c0 := c0) (c2 := c2) (c4 := c4)
    (coeffU_thetaU_refl2 (by omega : 0 ≤ d) ⟨0, rfl⟩ J)
    (coeffU_thetaU_refl2 (by omega : 2 ≤ d) ⟨1, rfl⟩ J)
    (coeffU_thetaU_refl2 hd ⟨2, rfl⟩ J)

/-- Translation for any scalar linear combination of $U_{d,0}, U_{d,2}, U_{d,4}$ ($d \ge 4$). -/
theorem coeffU_comb_shift {d : ℕ} (hd : 4 ≤ d) (c0 c2 c4 : SeriesZ) (J h : ℤ) :
    let F := liftZToUQ c0 * thetaU d 0 + liftZToUQ c2 * thetaU d 2 + liftZToUQ c4 * thetaU d 4
    let Δ : ℤ := 2 * (d : ℤ) * h ^ 2 + (4 * J + 4 - (d : ℤ)) * h
    if 0 ≤ Δ then
      coeffU (J + (d : ℤ) * h) F = X ^ Δ.toNat * coeffU J F
    else
      X ^ (-Δ).toNat * coeffU (J + (d : ℤ) * h) F = coeffU J F :=
  shifted_comb_of_basis (c0 := c0) (c2 := c2) (c4 := c4)
    (coeffU_thetaU_shift (by omega : 0 ≤ d) ⟨0, rfl⟩ J h)
    (coeffU_thetaU_shift (by omega : 2 ≤ d) ⟨1, rfl⟩ J h)
    (coeffU_thetaU_shift hd ⟨2, rfl⟩ J h)

private lemma coeffU_comb_shift4 (c0 c2 c4 : SeriesZ) (J h : ℤ) (Δ : ℤ)
    (hΔ : 8 * h ^ 2 + 4 * J * h = Δ) (hnn : 0 ≤ Δ) :
    let F := liftZToUQ c0 * thetaU 4 0 + liftZToUQ c2 * thetaU 4 2 + liftZToUQ c4 * thetaU 4 4
    coeffU (J + 4 * h) F = X ^ Δ.toNat * coeffU J F := by
  have hsh := coeffU_comb_shift (d := 4) le_rfl c0 c2 c4 J h; dsimp only at hsh
  rw [show 2 * ((4 : ℕ) : ℤ) * h ^ 2 + (4 * J + 4 - ((4 : ℕ) : ℤ)) * h = Δ by
      push_cast; linarith,
    show J + ((4 : ℕ) : ℤ) * h = J + 4 * h by norm_num] at hsh
  simpa only [hnn, ↓reduceIte] using hsh

/-- Quartic slice reduction for even $s$: every even $u$-slice of a scalar linear combination of
$U_{4,0}, U_{4,2}, U_{4,4}$ equals $q^{s^2 / 2}$ times the $s = 0$ slice. -/
theorem coeffU_quartic_comb_even (c0 c2 c4 : SeriesZ) {s : ℤ} (hs : Even s) :
    let F := liftZToUQ c0 * thetaU 4 0 + liftZToUQ c2 * thetaU 4 2 + liftZToUQ c4 * thetaU 4 4
    coeffU s F = X ^ (s ^ 2 / 2).toNat * coeffU 0 F := by
  intro F; obtain ⟨m, rfl⟩ := hs
  rcases Int.even_or_odd m with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hsh := coeffU_comb_shift4 c0 c2 c4 0 h (8 * h ^ 2) (by ring) (by nlinarith)
    dsimp only at hsh
    rw [show h + h + (h + h) = 0 + 4 * h by ring, show (0 + 4 * h) ^ 2 / 2 = 8 * h ^ 2 by
      rw [show (0 + 4 * h) ^ 2 = 2 * (8 * h ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]]
    exact hsh
  · have href := coeffU_comb_refl1 (d := 4) le_rfl c0 c2 c4 0; dsimp only at href
    rw [show ((4 : ℕ) : ℤ) - 2 - 2 * 0 = 2 by norm_num,
      show ((4 : ℕ) : ℤ) - 2 - 0 = 2 by norm_num] at href
    simp only [show (0 : ℤ) ≤ 2 by norm_num, ↓reduceIte] at href
    have hnn2 : (0 : ℤ) ≤ 8 * h ^ 2 + 8 * h := by rcases le_or_gt h (-1) with hh | hh <;> nlinarith
    have hsh := coeffU_comb_shift4 c0 c2 c4 2 h (8 * h ^ 2 + 8 * h) (by ring) hnn2
    dsimp only at hsh
    have hexpZ : (2 + 4 * h) ^ 2 / 2 = 8 * h ^ 2 + 8 * h + 2 := by
      rw [show (2 + 4 * h) ^ 2 = 2 * (8 * h ^ 2 + 8 * h + 2) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    have htoNat : ((2 + 4 * h) ^ 2 / 2).toNat = (8 * h ^ 2 + 8 * h).toNat + (2 : ℤ).toNat := by
      rw [hexpZ]; omega
    rw [show (2 * h + 1 + (2 * h + 1)) = 2 + 4 * h by ring, htoNat, pow_add, mul_assoc, ← href]
    exact hsh

/-- Quartic slice reduction for $s \equiv 1 \pmod 4$: every such $u$-slice equals
$q^{(s^2 - 1)/2}$ times the $s = 1$ slice. -/
theorem coeffU_quartic_comb_one_mod_four (c0 c2 c4 : SeriesZ) (h : ℤ) :
    let F := liftZToUQ c0 * thetaU 4 0 + liftZToUQ c2 * thetaU 4 2 + liftZToUQ c4 * thetaU 4 4
    coeffU (1 + 4 * h) F = X ^ (((1 + 4 * h) ^ 2 - 1) / 2).toNat * coeffU 1 F := by
  have hsh := coeffU_comb_shift4 c0 c2 c4 1 h (8 * h ^ 2 + 4 * h) (by ring)
    (by rcases le_or_gt h (-1) with hh | hh <;> nlinarith)
  rw [show ((1 + 4 * h) ^ 2 - 1) / 2 = 8 * h ^ 2 + 4 * h by
    rw [show (1 + 4 * h) ^ 2 - 1 = 2 * (8 * h ^ 2 + 4 * h) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]]
  exact hsh

/-- Quartic slice reduction for $s \equiv -1 \pmod 4$: every such $u$-slice equals
$q^{(s^2 - 1)/2}$ times the $s = -1$ slice. -/
theorem coeffU_quartic_comb_neg_one_mod_four (c0 c2 c4 : SeriesZ) (h : ℤ) :
    let F := liftZToUQ c0 * thetaU 4 0 + liftZToUQ c2 * thetaU 4 2 + liftZToUQ c4 * thetaU 4 4
    coeffU (-1 + 4 * h) F = X ^ (((-1 + 4 * h) ^ 2 - 1) / 2).toNat * coeffU (-1) F := by
  have hsh := coeffU_comb_shift4 c0 c2 c4 (-1) h (8 * h ^ 2 - 4 * h) (by ring)
    (by rcases le_or_gt h 0 with hh | hh <;> nlinarith)
  rw [show ((-1 + 4 * h) ^ 2 - 1) / 2 = 8 * h ^ 2 - 4 * h by
    rw [show (-1 + 4 * h) ^ 2 - 1 = 2 * (8 * h ^ 2 - 4 * h) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]]
  exact hsh

private lemma isNonnegZ_of_X_pow_mul {m : ℕ} {f : SeriesZ} (h : IsNonnegZ (X ^ m * f)) :
    IsNonnegZ f :=
  isNonnegZ_iff.mpr fun n ↦ by
    have := isNonnegZ_iff.mp h (m + n)
    rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun hlt ↦ False.elim (hlt (Nat.le_add_right m n)),
      Nat.add_sub_cancel_left] at this; exact this

private lemma isNonnegZ_iff_of_shifted {Δ : ℤ} {f g : SeriesZ}
    (h : if 0 ≤ Δ then g = X ^ Δ.toNat * f else X ^ (-Δ).toNat * g = f) :
    IsNonnegZ g ↔ IsNonnegZ f := by
  split_ifs at h with hΔ
  · rw [h]; exact ⟨isNonnegZ_of_X_pow_mul, isNonnegZ_mul (isNonnegZ_X_pow _)⟩
  · rw [← h]; exact ⟨isNonnegZ_mul (isNonnegZ_X_pow _), isNonnegZ_of_X_pow_mul⟩

/-- **Lemma `lem:common-theta-index-transformations`** (quintic consequence): for any scalar
linear combination $F = c_0 \Theta^{(0)} + c_2 \Theta^{(2)} + c_4 \Theta^{(4)}$,
coefficientwise nonnegativity at $J \in \{-1, 0, 1\}$ implies `IsNonnegUQ F`. -/
theorem isNonnegUQ_quintic_comb_of_three (c0 c2 c4 : SeriesZ)
    (hneg1 : IsNonnegZ (coeffU (-1)
      (liftZToUQ c0 * thetaK 0 + liftZToUQ c2 * thetaK 2 + liftZToUQ c4 * thetaK 4)))
    (h0 : IsNonnegZ (coeffU 0
      (liftZToUQ c0 * thetaK 0 + liftZToUQ c2 * thetaK 2 + liftZToUQ c4 * thetaK 4)))
    (h1 : IsNonnegZ (coeffU 1
      (liftZToUQ c0 * thetaK 0 + liftZToUQ c2 * thetaK 2 + liftZToUQ c4 * thetaK 4))) :
    IsNonnegUQ (liftZToUQ c0 * thetaK 0 + liftZToUQ c2 * thetaK 2 + liftZToUQ c4 * thetaK 4) := by
  set F := liftZToUQ c0 * thetaU 5 0 + liftZToUQ c2 * thetaU 5 2 + liftZToUQ c4 * thetaU 5 4
  have hFeq : liftZToUQ c0 * thetaK 0 + liftZToUQ c2 * thetaK 2 + liftZToUQ c4 * thetaK 4 = F := by
    simp only [F, thetaK_def]
  rw [hFeq] at hneg1 h0 h1 ⊢; rw [isNonnegUQ_iff_forall_coeffU]
  have h2 : IsNonnegZ (coeffU 2 F) := by
    have href := coeffU_comb_refl1 (d := 5) (by omega) c0 c2 c4 1; dsimp only at href
    rw [show ((5 : ℕ) : ℤ) - 2 - 1 = 2 by norm_num] at href
    exact (isNonnegZ_iff_of_shifted href).mpr h1
  have h3 : IsNonnegZ (coeffU 3 F) := by
    have href := coeffU_comb_refl1 (d := 5) (by omega) c0 c2 c4 0; dsimp only at href
    rw [show ((5 : ℕ) : ℤ) - 2 - 0 = 3 by norm_num] at href
    exact (isNonnegZ_iff_of_shifted href).mpr h0
  intro J; let r : ℤ := (J + 1) % 5 - 1; let h : ℤ := (J + 1) / 5
  have hsh := coeffU_comb_shift (d := 5) (by omega) c0 c2 c4 r h; dsimp only at hsh
  rw [show r + ((5 : ℕ) : ℤ) * h = J by dsimp only [r, h]; omega] at hsh
  refine (isNonnegZ_iff_of_shifted hsh).mpr ?_
  have hr : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by dsimp only [r]; omega
  rcases hr with hr | hr | hr | hr | hr <;> rw [hr]
  · exact hneg1
  · exact h0
  · exact h1
  · exact h2
  · exact h3


end Papers.arxiv_2610_28186
