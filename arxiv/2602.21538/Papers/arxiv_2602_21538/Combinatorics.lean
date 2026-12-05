module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendry M. Lim, "Normal-ordered equivalent
   of the Weyl ordering of $\hat{q}^j \hat{p}^k$", arXiv:2602.21538 (v1),
   https://arxiv.org/abs/2602.21538v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21538.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identities for Normal-Ordered Weyl Coefficients

This module proves the core combinatorial identities of Hendry M. Lim, *Normal-ordered equivalent
of the Weyl ordering of $\hat{q}^j \hat{p}^k$* (`arXiv:2602.21538v1`, §2.3 and Supplementary
Materials):

- **Permutation sum of `\eta_{n,u,v}` (`Eq. (163)`)**: `etaPoly_eq_zero_of_lt`, the generalized
  induction theorem `sum_perm_aeval_etaPoly` for arbitrary weights `t : Fin n → R` over any
  `[CommRing R]`, its specialization `sum_perm_aeval_etaPoly_stdSignInt`, and the multiplicity
  formula `lambdaCoeff_eq_factorial_div` (`Eq. (297)`).
- **Worked `j + k = 3` examples (`preprint_1.tex:161, 267-291`)**: `aeval_etaPoly_three_one_zero`,
  `aeval_etaPoly_three_one_one`, `sum_perm_aeval_etaPoly_three_one_one`, and the counterexample
  `etaPoly_three_one_one_sum_ne_typo` exposing the `(1,3,2)` term typo at `preprint_1.tex:275`.
- **Evaluation of `\zeta_{jkuv}`**: `zetaSum_eq_coeff_poly` (`Eq. (191)`),
  `zetaSum_eq_alternating_vandermonde` (`Eq. (186)`), `zetaSum_eq_stepIndicator` (`Eq. (443)`),
  `zetaSum_eq_truncChoose` (`Eq. (448)`), `zetaSum_eq_Icc` (`Eq. (460)`), `zetaSum_eq_descFactorial`
  (`Eq. (441)`), and the explicit Supplementary cases `zetaSum_case_zero` .. `zetaSum_case_five`
  (`preprint_1.tex:341-432`).
- **Closed form of `h_{jkuv}`**: `hCoeffUnit_eq_lambda_xi_zeta` linking `hCoeffUnit` directly to
  `lambdaCoeff * xiCoeff * zetaSum`.

## Main declarations

- `Papers.arxiv_2602_21538.etaPoly_eq_zero_of_lt`,
  `Papers.arxiv_2602_21538.sum_perm_aeval_etaPoly`,
  `Papers.arxiv_2602_21538.sum_perm_aeval_etaPoly_stdSignInt`,
  `Papers.arxiv_2602_21538.lambdaCoeff_eq_factorial_div`.
- `Papers.arxiv_2602_21538.zetaSum_eq_coeff_poly`,
  `Papers.arxiv_2602_21538.zetaSum_eq_alternating_vandermonde`,
  `Papers.arxiv_2602_21538.zetaSum_eq_stepIndicator`,
  `Papers.arxiv_2602_21538.zetaSum_eq_truncChoose`,
  `Papers.arxiv_2602_21538.zetaSum_eq_Icc`,
  `Papers.arxiv_2602_21538.hCoeffUnit_eq_lambda_xi_zeta`.

## Source correspondence

- `preprint_1.tex:157-174,297` — `etaPoly_eq_zero_of_lt`, `sum_perm_aeval_etaPoly`,
  `sum_perm_aeval_etaPoly_stdSignInt`, `lambdaCoeff_eq_factorial_div`.
- `preprint_1.tex:161,267-291` — `aeval_etaPoly_three_one_zero`, `aeval_etaPoly_three_one_one`,
  `sum_perm_aeval_etaPoly_three_one_one`, `etaPoly_three_one_one_sum_ne_typo`.
- `preprint_1.tex:186-200,341-460` — `zetaSum_*`, `hCoeffUnit_eq_lambda_xi_zeta`.

## Formalization Notes

- `preprint_1.tex:275` writes `+(2s_1s_2+s_1s_2+0s_3s_2)` for the `(1,3,2)` permutation of
  `2s_{\sigma(1)}s_{\sigma(2)} + s_{\sigma(1)}s_{\sigma(3)} + 0s_{\sigma(2)}s_{\sigma(3)}` instead
  of `+(2s_1s_3+s_1s_2+0s_3s_2)`; refuted at `t = ![1, 1, -1]` in
  `etaPoly_three_one_one_sum_ne_typo`.
-/

public section

namespace Papers.arxiv_2602_21538

open scoped Nat

/-! ### 1. Vanishing and Generalized Permutation Sum of `etaPoly` -/

section EtaPolyPermutationSum

/-- Vanishing of `etaPoly n u v` whenever `n < 2 * u + v`. -/
theorem etaPoly_eq_zero_of_lt {n u v : ℕ} (h : n < 2 * u + v) : etaPoly n u v = 0 := by
  induction n generalizing u v with
  | zero =>
    rw [etaPoly_zero, ite_eq_right_iff]
    intro h0
    omega
  | succ n ih =>
    rw [etaPoly_succ, ih (by omega), map_zero, zero_add]
    have h2 : (if 1 ≤ u then
        ((v + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℤ) *
          MvPolynomial.rename Fin.castSucc (etaPoly n (u - 1) (v + 1))
      else 0) = 0 := by
      split_ifs with hu
      · rw [ih (by omega), map_zero, mul_zero]
      · rfl
    have h3 : (if 1 ≤ v then
        MvPolynomial.X (Fin.last n) *
          MvPolynomial.rename Fin.castSucc (etaPoly n u (v - 1))
      else 0) = 0 := by
      split_ifs with hv
      · rw [ih (by omega), map_zero, mul_zero]
      · rfl
    rw [h2, h3, add_zero]

private def permFinSuccLastEquiv (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) where
  toFun σ :=
    (σ (Fin.last n),
      (Equiv.Perm.decomposeOption
        ((finSuccEquivLast.symm.trans σ).trans (finSuccEquiv' (σ (Fin.last n))))).2)
  invFun p := (finSuccEquivLast.trans p.2.optionCongr).trans (finSuccEquiv' p.1).symm
  left_inv σ := by
    have hψnone :
        ((finSuccEquivLast.symm.trans σ).trans (finSuccEquiv' (σ (Fin.last n)))) none = none := by
      simp
    have hopt :
        (Equiv.Perm.decomposeOption ((finSuccEquivLast.symm.trans σ).trans
          (finSuccEquiv' (σ (Fin.last n))))).2.optionCongr =
          (finSuccEquivLast.symm.trans σ).trans (finSuccEquiv' (σ (Fin.last n))) := by
      change (Equiv.removeNone _).optionCongr = _
      rw [map_equiv_removeNone, hψnone, Equiv.swap_self]
      change (1 : Equiv.Perm (Option (Fin n))) * _ = _
      exact one_mul _
    ext x
    dsimp only [Equiv.trans_apply]
    have hcongr := congrArg (fun f : Equiv.Perm (Option (Fin n)) ↦ f (finSuccEquivLast x)) hopt
    dsimp only [Equiv.trans_apply] at hcongr
    rw [hcongr]
    simp
  right_inv p := by
    rcases p with ⟨i, τ⟩
    have hlast :
        ((finSuccEquivLast.trans τ.optionCongr).trans (finSuccEquiv' i).symm) (Fin.last n) = i :=
      by simp
    have hψ :
        ((finSuccEquivLast.symm.trans
          ((finSuccEquivLast.trans τ.optionCongr).trans (finSuccEquiv' i).symm)).trans
            (finSuccEquiv' i)) = τ.optionCongr := by
      ext x
      simp
    have hdec : (Equiv.Perm.decomposeOption τ.optionCongr).2 = τ := by
      change Equiv.removeNone τ.optionCongr = τ
      exact Equiv.optionCongr_injective (by
        rw [map_equiv_removeNone, Equiv.optionCongr_apply, Option.map_none, Equiv.swap_self]
        rfl)
    ext1
    · exact hlast
    · dsimp only
      rw [hlast, hψ, hdec]

private lemma permFinSuccLastEquiv_symm_last (n : ℕ) (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (permFinSuccLastEquiv n).symm (i, τ) (Fin.last n) = i := by
  simp [permFinSuccLastEquiv]

private lemma permFinSuccLastEquiv_symm_castSucc (n : ℕ) (i : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    (permFinSuccLastEquiv n).symm (i, τ) (Fin.castSucc j) = i.succAbove (τ j) := by
  simp [permFinSuccLastEquiv]

private lemma sum_powersetCard_succAbove {R : Type*} [CommRing R] (n m : ℕ)
    (i : Fin (n + 1)) (f : Fin (n + 1) → R) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ r ∈ s, f (i.succAbove r)) =
      ∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m,
        if i ∉ T then ∏ x ∈ T, f x else 0 := by
  classical
  let emb : Fin n ↪ Fin (n + 1) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
  have himg :
      ((Finset.univ : Finset (Fin n)).powersetCard m).map (Finset.mapEmbedding emb).toEmbedding =
        ((Finset.univ : Finset (Fin (n + 1))).powersetCard m).filter (fun T ↦ i ∉ T) := by
    ext T
    simp only [Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨by simpa using hs, ?_⟩
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      rintro ⟨r, _, hr⟩
      exact Fin.succAbove_ne i r hr
    · rintro ⟨hcard, hiT⟩
      refine ⟨T.preimage i.succAbove (Fin.succAbove_right_injective (p := i)).injOn, ?_, ?_⟩
      · have hfilt : T.filter (· ∈ Set.range i.succAbove) = T :=
          Finset.filter_eq_self.mpr fun x hx ↦
            Fin.exists_succAbove_eq (show x ≠ i from fun h ↦ hiT (h ▸ hx))
        rw [Finset.card_preimage, hfilt]
        exact hcard
      · ext x
        simp only [Finset.mem_map, Finset.mem_preimage, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact hr
        · intro hx
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (show x ≠ i from fun h ↦ hiT (h ▸ hx))
          exact ⟨r, hr.symm ▸ hx, hr⟩
  rw [← Finset.sum_filter, ← himg, Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [emb]

private lemma sum_univ_esymm_succAbove {R : Type*} [CommRing R] (n m : ℕ) (t : Fin (n + 1) → R) :
    (∑ i : Fin (n + 1), (Finset.univ.val.map (t ∘ i.succAbove)).esymm m) =
      ((n + 1 - m : ℕ) : R) * (Finset.univ.val.map t).esymm m := by
  classical
  simp only [Finset.esymm_map_val, Function.comp_apply]
  trans ∑ i : Fin (n + 1),
      ∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m,
        if i ∉ T then ∏ x ∈ T, t x else 0
  · exact Finset.sum_congr rfl fun i _ ↦ sum_powersetCard_succAbove n m i t
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hcardT : T.card = m := (Finset.mem_powersetCard.mp hT).2
    have hnot : (Finset.univ.filter fun i : Fin (n + 1) ↦ i ∉ T).card = n + 1 - m := by
      have hpart : Finset.univ.filter (fun i : Fin (n + 1) ↦ i ∉ T) = Finset.univ \ T := by
        ext i; simp
      rw [hpart, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcardT]
    rw [← Finset.sum_filter, Finset.sum_const, hnot, nsmul_eq_mul]

private lemma sum_univ_mul_esymm_succAbove {R : Type*} [CommRing R] (n m : ℕ)
    (t : Fin (n + 1) → R) :
    (∑ i : Fin (n + 1), t i * (Finset.univ.val.map (t ∘ i.succAbove)).esymm m) =
      ((m + 1 : ℕ) : R) * (Finset.univ.val.map t).esymm (m + 1) := by
  classical
  simp only [Finset.esymm_map_val, Function.comp_apply]
  trans ∑ i : Fin (n + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m,
        if i ∉ S then t i * ∏ x ∈ S, t x else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_powersetCard_succAbove n m i t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  · rw [Finset.mul_sum]
    have hrhs : (∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (m + 1),
          ((m + 1 : ℕ) : R) * ∏ x ∈ T, t x) =
        ∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (m + 1),
          ∑ _i ∈ T, ∏ x ∈ T, t x := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
    rw [hrhs]
    simp only [← Finset.sum_filter]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun (p : Σ _ : Fin (n + 1), Finset (Fin (n + 1))) ↦ ⟨insert p.1 p.2, p.1⟩)
      (fun (q : Σ _ : Finset (Fin (n + 1)), Fin (n + 1)) ↦ ⟨q.2, q.1.erase q.2⟩)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hp ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self p.1 p.2⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, Finset.mem_filter] at hq ⊢
      exact ⟨by rw [Finset.card_erase_of_mem hq.2, hq.1]; omega, Finset.notMem_erase q.2 q.1⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hp
      exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hp.2))
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
      exact Sigma.ext (Finset.insert_erase hq.2) (heq_of_eq rfl)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hp
      exact (Finset.prod_insert hp.2).symm

private def etaSumCoeff (n u v : ℕ) : ℕ :=
  if 2 * u + v ≤ n then
    (n - u - v).factorial * (u + v).factorial *
      (n.choose v * PaperLib.Nat.besselNumber (n - v - u) u)
  else 0

private lemma etaSumCoeff_mul_denom {m u v : ℕ} (h : 2 * u + v ≤ m) :
    2 ^ u * u.factorial * v.factorial * (m - 2 * u - v).factorial * etaSumCoeff m u v =
      (m - u - v).factorial * (u + v).factorial * m.factorial := by
  have hbes := PaperLib.Nat.two_pow_mul_factorial_mul_factorial_mul_besselNumber
    (by omega : u ≤ m - v - u)
  rw [show m - v - u - u = m - 2 * u - v by omega, show m - v - u + u = m - v by omega] at hbes
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : v ≤ m)
  rw [etaSumCoeff, ite_eq_left_iff.mpr (fun h0 ↦ (h0 h).elim)]
  calc
    2 ^ u * u.factorial * v.factorial * (m - 2 * u - v).factorial *
        ((m - u - v).factorial * (u + v).factorial *
          (m.choose v * PaperLib.Nat.besselNumber (m - v - u) u))
        = (m - u - v).factorial * (u + v).factorial * (m.choose v * v.factorial *
            (2 ^ u * u.factorial * (m - 2 * u - v).factorial *
              PaperLib.Nat.besselNumber (m - v - u) u)) := by ring
    _ = (m - u - v).factorial * (u + v).factorial * (m.choose v * v.factorial *
          (m - v).factorial) := by rw [hbes]
    _ = (m - u - v).factorial * (u + v).factorial * m.factorial := by rw [hch]

private lemma etaSumCoeff_succ (n u v : ℕ) :
    etaSumCoeff (n + 1) u v =
      (n + 1 - (u + v)) * etaSumCoeff n u v +
        (if 1 ≤ u then (v + 1) * (n + 1 - (u + v)) * etaSumCoeff n (u - 1) (v + 1) else 0) +
        (if 1 ≤ v then (u + v) * etaSumCoeff n u (v - 1) else 0) := by
  by_cases hle : 2 * u + v ≤ n + 1
  · set D : ℕ := 2 ^ u * u.factorial * v.factorial * (n + 1 - 2 * u - v).factorial
    refine Nat.eq_of_mul_eq_mul_left (by positivity : 0 < D) ?_
    have hL : D * etaSumCoeff (n + 1) u v =
        (n + 1 - u - v).factorial * (u + v).factorial * (n + 1).factorial :=
      etaSumCoeff_mul_denom hle
    have hT1 : D * ((n + 1 - (u + v)) * etaSumCoeff n u v) =
        (n + 1 - 2 * u - v) * (n + 1 - u - v).factorial * (u + v).factorial * n.factorial := by
      by_cases hle0 : 2 * u + v ≤ n
      · have h1 : n + 1 - 2 * u - v = (n - 2 * u - v) + 1 := by omega
        have h2 : n + 1 - u - v = (n - u - v) + 1 := by omega
        have h3 : n + 1 - (u + v) = n + 1 - u - v := by omega
        have hD0 := etaSumCoeff_mul_denom hle0
        calc
          D * ((n + 1 - (u + v)) * etaSumCoeff n u v)
              = (n + 1 - 2 * u - v) * (n + 1 - (u + v)) *
                  (2 ^ u * u.factorial * v.factorial * (n - 2 * u - v).factorial *
                    etaSumCoeff n u v) := by
                  dsimp [D]; rw [h1, Nat.factorial_succ]; ring
          _ = (n + 1 - 2 * u - v) * (n + 1 - u - v) *
                ((n - u - v).factorial * (u + v).factorial * n.factorial) := by rw [h3, hD0]
          _ = (n + 1 - 2 * u - v) * (((n - u - v) + 1) * (n - u - v).factorial) *
                (u + v).factorial * n.factorial := by rw [h2]; ring
          _ = (n + 1 - 2 * u - v) * (n + 1 - u - v).factorial *
                (u + v).factorial * n.factorial := by rw [← Nat.factorial_succ, ← h2]
      · have hc0 : etaSumCoeff n u v = 0 :=
          by rw [etaSumCoeff, ite_eq_right_iff]; exact fun h0 ↦ (hle0 h0).elim
        rw [hc0, show n + 1 - 2 * u - v = 0 by omega]; simp
    have hT2 : D * (if 1 ≤ u then
          (v + 1) * (n + 1 - (u + v)) * etaSumCoeff n (u - 1) (v + 1)
        else 0) = 2 * u * (n + 1 - u - v).factorial * (u + v).factorial * n.factorial := by
      by_cases hu : 1 ≤ u
      · rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 hu).elim)]
        have hD2 := etaSumCoeff_mul_denom (by omega : 2 * (u - 1) + (v + 1) ≤ n)
        have hpow : 2 ^ u = 2 * 2 ^ (u - 1) := by
          obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu; rw [Nat.add_sub_cancel, pow_succ']
        have huf : u.factorial = u * (u - 1).factorial := by
          obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu
          rw [Nat.add_sub_cancel]; exact Nat.factorial_succ u'
        have hsub3 : n + 1 - u - v = (n - u - v) + 1 := by omega
        rw [show n - 2 * (u - 1) - (v + 1) = n + 1 - 2 * u - v by omega,
          show n - (u - 1) - (v + 1) = n - u - v by omega,
          show (u - 1) + (v + 1) = u + v by omega] at hD2
        calc
          D * ((v + 1) * (n + 1 - (u + v)) * etaSumCoeff n (u - 1) (v + 1))
              = 2 * u * (n + 1 - (u + v)) *
                  (2 ^ (u - 1) * (u - 1).factorial * (v + 1).factorial *
                    (n + 1 - 2 * u - v).factorial * etaSumCoeff n (u - 1) (v + 1)) := by
                  dsimp [D]; rw [hpow, huf, Nat.factorial_succ v]; ring
          _ = 2 * u * (n + 1 - u - v) *
                ((n - u - v).factorial * (u + v).factorial * n.factorial) := by
                rw [show n + 1 - (u + v) = n + 1 - u - v by omega, hD2]
          _ = 2 * u * (((n - u - v) + 1) * (n - u - v).factorial) *
                (u + v).factorial * n.factorial := by rw [← hsub3]; ring
          _ = 2 * u * (n + 1 - u - v).factorial * (u + v).factorial * n.factorial := by
                rw [← Nat.factorial_succ, ← hsub3]
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ (hu h0).elim), show u = 0 by omega]; simp
    have hT3 : D * (if 1 ≤ v then (u + v) * etaSumCoeff n u (v - 1) else 0) =
        v * (n + 1 - u - v).factorial * (u + v).factorial * n.factorial := by
      by_cases hv : 1 ≤ v
      · rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 hv).elim)]
        have hD3 := etaSumCoeff_mul_denom (by omega : 2 * u + (v - 1) ≤ n)
        have hvf : v.factorial = v * (v - 1).factorial := by
          obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' hv
          rw [Nat.add_sub_cancel]; exact Nat.factorial_succ v'
        have hadd1 : u + (v - 1) + 1 = u + v := by omega
        rw [show n - 2 * u - (v - 1) = n + 1 - 2 * u - v by omega,
          show n - u - (v - 1) = n + 1 - u - v by omega] at hD3
        calc
          D * ((u + v) * etaSumCoeff n u (v - 1))
              = v * (u + v) * (2 ^ u * u.factorial * (v - 1).factorial *
                  (n + 1 - 2 * u - v).factorial * etaSumCoeff n u (v - 1)) := by
                  dsimp [D]; rw [hvf]; ring
          _ = v * ((u + (v - 1) + 1) * (u + (v - 1)).factorial) *
                (n + 1 - u - v).factorial * n.factorial := by rw [hD3, hadd1]; ring
          _ = v * (n + 1 - u - v).factorial * (u + v).factorial * n.factorial := by
                rw [← Nat.factorial_succ, hadd1]; ring
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ (hv h0).elim), show v = 0 by omega]; simp
    rw [mul_add, mul_add, hL, hT1, hT2, hT3]
    calc
      (n + 1 - u - v).factorial * (u + v).factorial * (n + 1).factorial
          = (n + 1 - u - v).factorial * (u + v).factorial * ((n + 1) * n.factorial) := by
            rw [Nat.factorial_succ]
      _ = ((n + 1 - 2 * u - v) + 2 * u + v) *
            (n + 1 - u - v).factorial * (u + v).factorial * n.factorial := by
            rw [show (n + 1 - 2 * u - v) + 2 * u + v = n + 1 by omega]; ring
      _ = _ := by ring
  · have hcL : etaSumCoeff (n + 1) u v = 0 :=
      by rw [etaSumCoeff, ite_eq_right_iff]; exact fun h0 ↦ (hle h0).elim
    have hc1 : etaSumCoeff n u v = 0 :=
      by rw [etaSumCoeff, ite_eq_right_iff]; intro h0; omega
    have hc2 : (if 1 ≤ u then
        (v + 1) * (n + 1 - (u + v)) * etaSumCoeff n (u - 1) (v + 1) else 0) = 0 := by
      split_ifs with hu
      · rw [etaSumCoeff, ite_eq_right_iff.mpr (fun h0 ↦ by omega), mul_zero]
      · rfl
    have hc3 : (if 1 ≤ v then (u + v) * etaSumCoeff n u (v - 1) else 0) = 0 := by
      split_ifs with hv
      · rw [etaSumCoeff, ite_eq_right_iff.mpr (fun h0 ↦ by omega), mul_zero]
      · rfl
    rw [hcL, hc1, hc2, hc3, mul_zero, add_zero, add_zero]

/-- Generalized induction theorem (`Eq. (163)`): for arbitrary weights `t : Fin n → R` over any
commutative ring `R`, the permutation sum of `etaPoly n u v` evaluates to
`((n - u - v)! (u + v)! C(n, v) a(n - v - u, u)) * e_{u+v}(t)` when `2u + v ≤ n` and `0`
otherwise. -/
theorem sum_perm_aeval_etaPoly {R : Type*} [CommRing R] (n u v : ℕ) (t : Fin n → R) :
    (∑ σ : Equiv.Perm (Fin n), MvPolynomial.aeval (t ∘ σ) (etaPoly n u v)) =
      (if 2 * u + v ≤ n then
        ((n - u - v).factorial * (u + v).factorial *
          (n.choose v * PaperLib.Nat.besselNumber (n - v - u) u) : R)
      else 0) * (Finset.univ.val.map t).esymm (u + v) := by
  have hcast :
      (if 2 * u + v ≤ n then
        ((n - u - v).factorial * (u + v).factorial *
          (n.choose v * PaperLib.Nat.besselNumber (n - v - u) u) : R)
      else 0) = (etaSumCoeff n u v : R) := by
    rw [etaSumCoeff]
    split_ifs <;> simp
  rw [hcast]
  clear hcast
  induction n generalizing u v with
  | zero =>
    rw [etaPoly_zero, etaSumCoeff]
    by_cases huv : u = 0 ∧ v = 0
    · obtain ⟨rfl, rfl⟩ := huv; simp
    · have hlt : ¬ (2 * u + v ≤ 0) := by omega
      simp [huv, hlt]
  | succ n ih =>
    rw [Fintype.sum_equiv (permFinSuccLastEquiv n) _
      (fun p ↦ MvPolynomial.aeval (t ∘ (permFinSuccLastEquiv n).symm p)
        (etaPoly (n + 1) u v))
      (fun σ ↦ by simp)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
        MvPolynomial.aeval (t ∘ (permFinSuccLastEquiv n).symm (i, τ))
            (etaPoly (n + 1) u v) =
          MvPolynomial.aeval ((t ∘ i.succAbove) ∘ τ) (etaPoly n u v) +
            (if 1 ≤ u then
              ((v + 1 : ℕ) : R) *
                MvPolynomial.aeval ((t ∘ i.succAbove) ∘ τ) (etaPoly n (u - 1) (v + 1))
            else 0) +
            (if 1 ≤ v then
              t i * MvPolynomial.aeval ((t ∘ i.succAbove) ∘ τ) (etaPoly n u (v - 1))
            else 0) := by
      intro i τ
      have hcomp : (t ∘ (permFinSuccLastEquiv n).symm (i, τ)) ∘ Fin.castSucc =
          (t ∘ i.succAbove) ∘ τ := by
        ext j; simp [permFinSuccLastEquiv_symm_castSucc]
      have hlast : (t ∘ (permFinSuccLastEquiv n).symm (i, τ)) (Fin.last n) = t i := by
        simp [permFinSuccLastEquiv_symm_last]
      rw [etaPoly_succ, map_add, map_add, MvPolynomial.aeval_rename, hcomp]
      congr 1
      · congr 1
        split_ifs
        · rw [map_mul, map_natCast, MvPolynomial.aeval_rename, hcomp]
        · rw [map_zero]
      · split_ifs
        · rw [map_mul, MvPolynomial.aeval_X, hlast, MvPolynomial.aeval_rename, hcomp]
        · rw [map_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin (n + 1),
          ∑ τ : Equiv.Perm (Fin n),
            MvPolynomial.aeval ((t ∘ i.succAbove) ∘ τ) (etaPoly n u v)) =
        (etaSumCoeff n u v : R) * ((n + 1 - (u + v) : ℕ) : R) *
          (Finset.univ.val.map t).esymm (u + v) := by
      simp_rw [ih]; rw [← Finset.mul_sum, sum_univ_esymm_succAbove, mul_assoc]
    have h2 : (∑ i : Fin (n + 1),
          ∑ τ : Equiv.Perm (Fin n),
            (if 1 ≤ u then
              ((v + 1 : ℕ) : R) *
                MvPolynomial.aeval ((t ∘ i.succAbove) ∘ τ) (etaPoly n (u - 1) (v + 1))
            else 0)) =
        (if 1 ≤ u then
          ((v + 1 : ℕ) : R) * ((n + 1 - (u + v) : ℕ) : R) *
            (etaSumCoeff n (u - 1) (v + 1) : R)
        else 0) * (Finset.univ.val.map t).esymm (u + v) := by
      by_cases hu : 1 ≤ u
      · simp only [hu, ↓reduceIte]
        have huv : u - 1 + (v + 1) = u + v := by omega
        simp_rw [← Finset.mul_sum, ih, huv, ← Finset.mul_sum, sum_univ_esymm_succAbove]
        ring
      · simp [hu]
    have h3 : (∑ i : Fin (n + 1),
          ∑ τ : Equiv.Perm (Fin n),
            (if 1 ≤ v then
              t i * MvPolynomial.aeval ((t ∘ i.succAbove) ∘ τ) (etaPoly n u (v - 1))
            else 0)) =
        (if 1 ≤ v then ((u + v : ℕ) : R) * (etaSumCoeff n u (v - 1) : R) else 0) *
          (Finset.univ.val.map t).esymm (u + v) := by
      by_cases hv : 1 ≤ v
      · simp only [hv, ↓reduceIte]
        have huv : u + (v - 1) + 1 = u + v := by omega
        have hstep : ∀ i : Fin (n + 1),
            (∑ τ : Equiv.Perm (Fin n),
              t i * MvPolynomial.aeval ((t ∘ i.succAbove) ∘ τ) (etaPoly n u (v - 1))) =
            (etaSumCoeff n u (v - 1) : R) *
              (t i * (Finset.univ.val.map (t ∘ i.succAbove)).esymm (u + (v - 1))) := by
          intro i; rw [← Finset.mul_sum, ih]; ring
        simp_rw [hstep, ← Finset.mul_sum, sum_univ_mul_esymm_succAbove, huv]
        ring
      · simp [hv]
    rw [h1, h2, h3, etaSumCoeff_succ]
    push_cast
    split_ifs <;> ring

/-- Specialization of `sum_perm_aeval_etaPoly` to `stdSignInt j k` (`Eq. (163)`):
`∑ σ, etaPoly (j + k) u v (s_σ) = λ_{jkuv} ξ_{jkuv} ζ_{jkuv}`. -/
theorem sum_perm_aeval_etaPoly_stdSignInt {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    ∑ σ : Equiv.Perm (Fin (j + k)),
      MvPolynomial.aeval (stdSignInt j k ∘ σ) (etaPoly (j + k) u v) =
        (lambdaCoeff j k u v : ℤ) * (xiCoeff j k u v : ℤ) * zetaSum j k u v := by
  rw [sum_perm_aeval_etaPoly, ite_eq_left_iff.mpr (fun h0 ↦ (h0 huv).elim)]
  rw [lambdaCoeff_def, xiCoeff_def, zetaSum_def]
  push_cast
  ring

/-- Multiplicity formula `λ_{jkuv} = (j + k)! / C(j + k, u + v)` (`Eq. (297)`). -/
theorem lambdaCoeff_eq_factorial_div {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    lambdaCoeff j k u v = (j + k).factorial / (j + k).choose (u + v) := by
  have huvle : u + v ≤ j + k := by omega
  refine Nat.eq_div_of_mul_eq_right (Nat.choose_pos huvle).ne' ?_
  rw [lambdaCoeff_def, Nat.sub_sub]
  calc
    (j + k).choose (u + v) * ((j + k - (u + v)).factorial * (u + v).factorial)
        = (j + k).choose (u + v) * (u + v).factorial * (j + k - (u + v)).factorial := by ring
    _ = (j + k).factorial := Nat.choose_mul_factorial_mul_factorial huvle

end EtaPolyPermutationSum

/-! ### 2. Worked Example for `j + k = 3` (`preprint_1.tex:161, 267-291`) -/

section ThreeVarExample

/-- Explicit `j + k = 3`, `(u, v) = (1, 0)` polynomial evaluation: `η_{3,1,0}(t) = 2 t_0 + t_1`
(`preprint_1.tex:269`). -/
theorem aeval_etaPoly_three_one_zero {R : Type*} [CommRing R] (t : Fin 3 → R) :
    MvPolynomial.aeval t (etaPoly 3 1 0) = 2 * t 0 + t 1 := by
  simp only [etaPoly_succ, etaPoly_zero]
  norm_num [MvPolynomial.aeval_rename]
  ring

/-- Explicit `j + k = 3`, `(u, v) = (1, 1)` polynomial evaluation:
`η_{3,1,1}(t) = 2 t_0 t_1 + t_0 t_2` (`preprint_1.tex:161, 269`). -/
theorem aeval_etaPoly_three_one_one {R : Type*} [CommRing R] (t : Fin 3 → R) :
    MvPolynomial.aeval t (etaPoly 3 1 1) = 2 * t 0 * t 1 + t 0 * t 2 := by
  simp only [etaPoly_succ, etaPoly_zero]
  norm_num [MvPolynomial.aeval_rename]
  ring

/-- Explicit permutation sum for `j + k = 3`, `(u, v) = (1, 1)` (`preprint_1.tex:291`):
`∑ σ, η_{3,1,1}(t ∘ σ) = 2 * (2 + 1 + 0) * (t_0 t_1 + t_0 t_2 + t_1 t_2)`. -/
theorem sum_perm_aeval_etaPoly_three_one_one {R : Type*} [CommRing R] (t : Fin 3 → R) :
    (∑ σ : Equiv.Perm (Fin 3), MvPolynomial.aeval (t ∘ σ) (etaPoly 3 1 1)) =
      2 * (2 + 1 + 0) * (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) := by
  rw [sum_perm_aeval_etaPoly]
  have hle : 2 * 1 + 1 ≤ 3 := by omega
  rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 hle).elim), Finset.esymm_map_val]
  have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  rw [hpc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  rw [show PaperLib.Nat.besselNumber (3 - 1 - 1) 1 = 1 by decide]
  norm_num
  ring

/-- Case-1 counterexample (`preprint_1.tex:275`): at `t = ![1, 1, -1]`, the printed `(1,3,2)` term
typo `+(2 s_1 s_2 + s_1 s_2 + 0 s_3 s_2)` makes the right-hand side equal `-2`, disagreeing with
the true permutation sum `-6`. -/
theorem etaPoly_three_one_one_sum_ne_typo :
    let t : Fin 3 → ℤ := ![1, 1, -1]
    (∑ σ : Equiv.Perm (Fin 3), MvPolynomial.aeval (t ∘ σ) (etaPoly 3 1 1)) ≠
      (2 * t 0 * t 1 + t 0 * t 2 + 0 * t 1 * t 2) +
        (2 * t 0 * t 1 + t 0 * t 1 + 0 * t 2 * t 1) +
        (2 * t 1 * t 0 + t 1 * t 2 + 0 * t 0 * t 2) +
        (2 * t 1 * t 2 + t 1 * t 0 + 0 * t 2 * t 0) +
        (2 * t 2 * t 0 + t 2 * t 1 + 0 * t 0 * t 1) +
        (2 * t 2 * t 1 + t 2 * t 0 + 0 * t 1 * t 0) := by
  intro t
  rw [sum_perm_aeval_etaPoly_three_one_one]
  norm_num [t]

end ThreeVarExample

/-! ### 3. Evaluation of `zetaSum` and Closed Form of `hCoeffUnit` -/

section ZetaAndHCoeff

private lemma esymm_insert_succ {R ι : Type*} [CommRing R] [DecidableEq ι]
    (a : ι) (s : Finset ι) (ha : a ∉ s) (t : ι → R) (m : ℕ) :
    ((insert a s).val.map t).esymm (m + 1) =
      (s.val.map t).esymm (m + 1) + t a * (s.val.map t).esymm m := by
  simp only [Finset.esymm_map_val]
  rw [Finset.powersetCard_succ_insert ha m, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun u hu ↦ ?_)
      exact Finset.prod_insert (fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h))
    · intro u hu v hv huv
      have hau : a ∉ u := fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)
      have hav : a ∉ v := fun h ↦ ha ((Finset.mem_powersetCard.mp hv).1 h)
      simpa [Finset.erase_insert hau, Finset.erase_insert hav] using
        congrArg (fun w ↦ Finset.erase w a) huv
  · refine Finset.disjoint_left.mpr fun u hu him ↦ ?_
    rcases Finset.mem_image.mp him with ⟨v, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_insert_self a v))

private lemma prod_one_add_C_mul_X_coeff {R ι : Type*} [CommRing R]
    (s : Finset ι) (t : ι → R) (m : ℕ) :
    (∏ r ∈ s, (1 + Polynomial.C (t r) * Polynomial.X)).coeff m = (s.val.map t).esymm m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [Finset.prod_empty, Polynomial.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Finset.empty_val, Multiset.map_zero]
      exact (Multiset.esymm_of_card_lt (by simp)).symm
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases m with
    | zero => simp [ih 0]
    | succ m =>
      have hcoeff :
          ((1 + Polynomial.C (t a) * Polynomial.X) *
              ∏ r ∈ s, (1 + Polynomial.C (t r) * Polynomial.X)).coeff (m + 1) =
            (∏ r ∈ s, (1 + Polynomial.C (t r) * Polynomial.X)).coeff (m + 1) +
              t a * (∏ r ∈ s, (1 + Polynomial.C (t r) * Polynomial.X)).coeff m := by
        rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hcoeff, ih (m + 1), ih m, esymm_insert_succ a s ha t m]

private lemma coeff_one_sub_X_pow {R : Type*} [CommRing R] (k m : ℕ) :
    ((1 - Polynomial.X : Polynomial R) ^ k).coeff m = (-1 : R) ^ m * (k.choose m : R) := by
  have hsub : (1 - Polynomial.X : Polynomial R) = -Polynomial.X + 1 := sub_eq_neg_add 1 _
  rw [hsub, (Commute.one_right (-Polynomial.X : Polynomial R)).add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((-Polynomial.X : Polynomial R) ^ i * (1 : Polynomial R) ^ (k - i) *
          (k.choose i : Polynomial R)).coeff m =
        if m = i then (-1 : R) ^ i * (k.choose i : R) else 0 := by
    intro i _
    have hpow : (-Polynomial.X : Polynomial R) ^ i =
        Polynomial.C ((-1 : R) ^ i) * Polynomial.X ^ i := by
      rw [neg_eq_neg_one_mul, mul_pow]; simp [Polynomial.C_pow]
    rw [one_pow, mul_one, hpow, ← Polynomial.C_eq_natCast, mul_assoc,
      mul_comm (Polynomial.X ^ i), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with hm
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < m), Nat.cast_zero, mul_zero]

/-- Generating-function formula for `\zeta_{jkuv}` (`Eq. (191)`):
`\zeta_{jkuv} = [x^{u+v}] (1 + x)^j (1 - x)^k`. -/
theorem zetaSum_eq_coeff_poly (j k u v : ℕ) :
    zetaSum j k u v =
      ((1 + Polynomial.X : Polynomial ℤ) ^ j * (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff
        (u + v) := by
  rw [zetaSum_def, ← prod_one_add_C_mul_X_coeff Finset.univ (stdSignInt j k) (u + v)]
  congr 1
  rw [Fin.prod_univ_add]
  have hleft :
      (∏ r : Fin j, (1 + Polynomial.C (stdSignInt j k (Fin.castAdd k r)) * Polynomial.X)) =
        (1 + Polynomial.X : Polynomial ℤ) ^ j := by
    trans ∏ _r : Fin j, (1 + Polynomial.X : Polynomial ℤ)
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [stdSignInt_def]
    · simp
  have hright :
      (∏ r : Fin k, (1 + Polynomial.C (stdSignInt j k (Fin.natAdd j r)) * Polynomial.X)) =
        (1 - Polynomial.X : Polynomial ℤ) ^ k := by
    trans ∏ _r : Fin k, (1 - Polynomial.X : Polynomial ℤ)
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [stdSignInt_def, sub_eq_add_neg]
    · simp
  rw [hleft, hright]

/-- Alternating Vandermonde convolution for `\zeta_{jkuv}` (`Eq. (186)`). -/
theorem zetaSum_eq_alternating_vandermonde (j k u v : ℕ) :
    zetaSum j k u v =
      ∑ m ∈ Finset.range (u + v + 1),
        (-1 : ℤ) ^ m * (j.choose (u + v - m) : ℤ) * (k.choose m : ℤ) := by
  rw [zetaSum_eq_coeff_poly, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle : m ≤ u + v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show u + v + 1 - 1 - m = u + v - m by omega, show u + v - (u + v - m) = m by omega,
    Polynomial.coeff_one_add_X_pow, coeff_one_sub_X_pow]
  ring

/-- Step-indicator form of `\zeta_{jkuv}` (`Eq. (443)`). -/
theorem zetaSum_eq_stepIndicator (j k u v : ℕ) :
    zetaSum j k u v =
      ∑ m ∈ Finset.range (u + v + 1),
        (-1 : ℤ) ^ m * stepIndicator j (u + v - m) * (j.choose (u + v - m) : ℤ) *
          stepIndicator k m * (k.choose m : ℤ) := by
  rw [zetaSum_eq_alternating_vandermonde]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : stepIndicator j (u + v - m) * (j.choose (u + v - m) : ℤ) =
      (j.choose (u + v - m) : ℤ) := by rw [← truncChoose_def, truncChoose_eq_choose]
  have h2 : stepIndicator k m * (k.choose m : ℤ) = (k.choose m : ℤ) := by
    rw [← truncChoose_def, truncChoose_eq_choose]
  calc
    (-1 : ℤ) ^ m * (j.choose (u + v - m) : ℤ) * (k.choose m : ℤ)
        = (-1 : ℤ) ^ m * (stepIndicator j (u + v - m) * (j.choose (u + v - m) : ℤ)) *
            (stepIndicator k m * (k.choose m : ℤ)) := by rw [h1, h2]
    _ = _ := by ring

/-- Truncated-binomial form of `\zeta_{jkuv}` (`Eq. (448)`). -/
theorem zetaSum_eq_truncChoose (j k u v : ℕ) :
    zetaSum j k u v =
      ∑ m ∈ Finset.range (u + v + 1),
        (-1 : ℤ) ^ m * truncChoose j (u + v - m) * truncChoose k m := by
  simp [zetaSum_eq_alternating_vandermonde]

/-- Nonzero-support summation range for `\zeta_{jkuv}` (`Eq. (460)`):
`\sum_{m = \max(0, u+v-j)}^{\min(k, u+v)} (-1)^m \binom{j}{u+v-m} \binom{k}{m}`. -/
theorem zetaSum_eq_Icc (j k u v : ℕ) :
    zetaSum j k u v =
      ∑ m ∈ Finset.Icc (u + v - j) (min k (u + v)),
        (-1 : ℤ) ^ m * (j.choose (u + v - m) : ℤ) * (k.choose m : ℤ) := by
  rw [zetaSum_eq_alternating_vandermonde]
  symm
  refine Finset.sum_subset ?_ fun m hm hnot ↦ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [Nat.choose_eq_zero_of_lt (by omega : j < u + v - m)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < m)]; simp

private lemma stepIndicator_mul_descFactorial_div (a b : ℕ) :
    (stepIndicator a b : ℚ) * (a.descFactorial b : ℚ) / (b.factorial : ℚ) =
      (a.choose b : ℚ) := by
  rw [stepIndicator_def]
  split_ifs with h
  · rw [Int.cast_one, one_mul,
      div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos b).ne')]
    have hdf := Nat.descFactorial_eq_factorial_mul_choose a b
    rw [mul_comm] at hdf
    exact_mod_cast hdf
  · rw [Int.cast_zero, zero_mul, zero_div,
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]

/-- Falling-factorial / step-indicator rational form of `\zeta_{jkuv}` (`Eq. (441)`). -/
theorem zetaSum_eq_descFactorial (j k u v : ℕ) :
    (zetaSum j k u v : ℚ) =
      ∑ m ∈ Finset.range (u + v + 1),
        (-1 : ℚ) ^ m *
          ((stepIndicator j (u + v - m) : ℚ) * (j.descFactorial (u + v - m) : ℚ) /
            ((u + v - m).factorial : ℚ)) *
          ((stepIndicator k m : ℚ) * (k.descFactorial m : ℚ) / (m.factorial : ℚ)) := by
  rw [zetaSum_eq_alternating_vandermonde]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [stepIndicator_mul_descFactorial_div j (u + v - m), stepIndicator_mul_descFactorial_div k m]

private lemma choose_eq_stepIndicator_falling1 (a : ℕ) :
    (a.choose 1 : ℚ) = (stepIndicator a 1 : ℚ) * (a : ℚ) := by
  simpa [Nat.descFactorial_one] using (stepIndicator_mul_descFactorial_div a 1).symm

private lemma choose_eq_stepIndicator_falling2 (a : ℕ) :
    (a.choose 2 : ℚ) = (stepIndicator a 2 : ℚ) * ((a : ℚ) * ((a : ℚ) - 1) / 2) := by
  rw [← stepIndicator_mul_descFactorial_div a 2, stepIndicator_def]
  split_ifs with h
  · have ha : (a.descFactorial 2 : ℚ) = (a : ℚ) * ((a : ℚ) - 1) := by
      rw [show a.descFactorial 2 = a * (a - 1) by simp [Nat.descFactorial_succ, mul_comm],
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    rw [ha]; norm_num [Nat.factorial]
  · simp

private lemma choose_eq_stepIndicator_falling3 (a : ℕ) :
    (a.choose 3 : ℚ) =
      (stepIndicator a 3 : ℚ) * ((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) / 6) := by
  rw [← stepIndicator_mul_descFactorial_div a 3, stepIndicator_def]
  split_ifs with h
  · have ha : (a.descFactorial 3 : ℚ) = (a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) := by
      rw [show a.descFactorial 3 = a * (a - 1) * (a - 2) by simp [Nat.descFactorial_succ]; ring,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    rw [ha]; norm_num [Nat.factorial]
  · simp

private lemma choose_eq_stepIndicator_falling4 (a : ℕ) :
    (a.choose 4 : ℚ) =
      (stepIndicator a 4 : ℚ) *
        ((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) * ((a : ℚ) - 3) / 24) := by
  rw [← stepIndicator_mul_descFactorial_div a 4, stepIndicator_def]
  split_ifs with h
  · have ha : (a.descFactorial 4 : ℚ) =
        (a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) * ((a : ℚ) - 3) := by
      rw [show a.descFactorial 4 = a * (a - 1) * (a - 2) * (a - 3) by
          simp [Nat.descFactorial_succ]; ring,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    rw [ha]; norm_num [Nat.factorial]
  · simp

/-- Supplementary case `u + v = 0` (`preprint_1.tex:341`): `\zeta_{jk00} = 1`. -/
theorem zetaSum_case_zero {j k u v : ℕ} (huv : u + v = 0) :
    (zetaSum j k u v : ℚ) = 1 := by
  obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := by omega
  simp

/-- Supplementary case `u + v = 1` (`preprint_1.tex:348`). -/
theorem zetaSum_case_one {j k u v : ℕ} (huv : u + v = 1) :
    (zetaSum j k u v : ℚ) =
      (stepIndicator j 1 : ℚ) * (j : ℚ) - (stepIndicator k 1 : ℚ) * (k : ℚ) := by
  rw [zetaSum_eq_alternating_vandermonde, huv]
  push_cast
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right]
  rw [choose_eq_stepIndicator_falling1 j, choose_eq_stepIndicator_falling1 k]
  norm_num; ring

/-- Supplementary case `u + v = 2` (`preprint_1.tex:361`). -/
theorem zetaSum_case_two {j k u v : ℕ} (huv : u + v = 2) :
    (zetaSum j k u v : ℚ) =
      (stepIndicator j 2 : ℚ) * ((j : ℚ) * ((j : ℚ) - 1) / 2) -
        (stepIndicator j 1 : ℚ) * (stepIndicator k 1 : ℚ) * ((j : ℚ) * (k : ℚ)) +
        (stepIndicator k 2 : ℚ) * ((k : ℚ) * ((k : ℚ) - 1) / 2) := by
  rw [zetaSum_eq_alternating_vandermonde, huv]
  push_cast
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.choose_zero_right]
  rw [choose_eq_stepIndicator_falling1 j, choose_eq_stepIndicator_falling1 k,
    choose_eq_stepIndicator_falling2 j, choose_eq_stepIndicator_falling2 k]
  norm_num; ring

/-- Supplementary case `u + v = 3` (`preprint_1.tex:381`). -/
theorem zetaSum_case_three {j k u v : ℕ} (huv : u + v = 3) :
    (zetaSum j k u v : ℚ) =
      (stepIndicator j 3 : ℚ) * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) / 6) -
        (stepIndicator j 2 : ℚ) * (stepIndicator k 1 : ℚ) *
          ((j : ℚ) * ((j : ℚ) - 1) * (k : ℚ) / 2) +
        (stepIndicator j 1 : ℚ) * (stepIndicator k 2 : ℚ) *
          ((j : ℚ) * (k : ℚ) * ((k : ℚ) - 1) / 2) -
        (stepIndicator k 3 : ℚ) * ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) := by
  rw [zetaSum_eq_alternating_vandermonde, huv]
  push_cast
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.choose_zero_right]
  rw [choose_eq_stepIndicator_falling1 j, choose_eq_stepIndicator_falling1 k,
    choose_eq_stepIndicator_falling2 j, choose_eq_stepIndicator_falling2 k,
    choose_eq_stepIndicator_falling3 j, choose_eq_stepIndicator_falling3 k]
  norm_num; ring

/-- Supplementary case `u + v = 4` (`preprint_1.tex:401-405`). -/
theorem zetaSum_case_four {j k u v : ℕ} (huv : u + v = 4) :
    (zetaSum j k u v : ℚ) =
      (stepIndicator j 4 : ℚ) *
          ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) * ((j : ℚ) - 3) / 24) -
        (stepIndicator j 3 : ℚ) * (stepIndicator k 1 : ℚ) *
          ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) * (k : ℚ) / 6) +
        (stepIndicator j 2 : ℚ) * (stepIndicator k 2 : ℚ) *
          ((j : ℚ) * ((j : ℚ) - 1) * (k : ℚ) * ((k : ℚ) - 1) / 4) -
        (stepIndicator j 1 : ℚ) * (stepIndicator k 3 : ℚ) *
          ((j : ℚ) * (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) +
        (stepIndicator k 4 : ℚ) *
          ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3) / 24) := by
  rw [zetaSum_eq_alternating_vandermonde, huv]
  push_cast
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.choose_zero_right]
  rw [choose_eq_stepIndicator_falling1 j, choose_eq_stepIndicator_falling1 k,
    choose_eq_stepIndicator_falling2 j, choose_eq_stepIndicator_falling2 k,
    choose_eq_stepIndicator_falling3 j, choose_eq_stepIndicator_falling3 k,
    choose_eq_stepIndicator_falling4 j, choose_eq_stepIndicator_falling4 k]
  norm_num; ring

/-- Supplementary case `u + v = 5` (`preprint_1.tex:427-431`), expressed via `Nat.descFactorial`
and `stepIndicator` in `ℚ` so terms with `j < a` or `k < b` vanish identically. -/
theorem zetaSum_case_five {j k u v : ℕ} (huv : u + v = 5) :
    (zetaSum j k u v : ℚ) =
      (stepIndicator j 5 : ℚ) * (stepIndicator k 0 : ℚ) *
          ((j.descFactorial 5 : ℚ) * (k.descFactorial 0 : ℚ) / ((5! : ℚ) * (0! : ℚ))) -
        (stepIndicator j 4 : ℚ) * (stepIndicator k 1 : ℚ) *
          ((j.descFactorial 4 : ℚ) * (k.descFactorial 1 : ℚ) / ((4! : ℚ) * (1! : ℚ))) +
        (stepIndicator j 3 : ℚ) * (stepIndicator k 2 : ℚ) *
          ((j.descFactorial 3 : ℚ) * (k.descFactorial 2 : ℚ) / ((3! : ℚ) * (2! : ℚ))) -
        (stepIndicator j 2 : ℚ) * (stepIndicator k 3 : ℚ) *
          ((j.descFactorial 2 : ℚ) * (k.descFactorial 3 : ℚ) / ((2! : ℚ) * (3! : ℚ))) +
        (stepIndicator j 1 : ℚ) * (stepIndicator k 4 : ℚ) *
          ((j.descFactorial 1 : ℚ) * (k.descFactorial 4 : ℚ) / ((1! : ℚ) * (4! : ℚ))) -
        (stepIndicator j 0 : ℚ) * (stepIndicator k 5 : ℚ) *
          ((j.descFactorial 0 : ℚ) * (k.descFactorial 5 : ℚ) / ((0! : ℚ) * (5! : ℚ))) := by
  rw [zetaSum_eq_descFactorial, huv]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num; ring

/-- Factorization of `hCoeffUnit` (`Eq. (199)`) in terms of `lambdaCoeff`, `xiCoeff`, and
`zetaSum` whenever `2 * u + v ≤ j + k`. -/
theorem hCoeffUnit_eq_lambda_xi_zeta {j k u v : ℕ} (huv : 2 * u + v ≤ j + k) :
    hCoeffUnit j k u v =
      (Complex.I ^ k / ((Real.sqrt 2 : ℂ) ^ (j + k) * ((j + k).factorial : ℂ))) *
        ((lambdaCoeff j k u v : ℂ) * (xiCoeff j k u v : ℂ) * (zetaSum j k u v : ℂ)) := by
  have h1 : (j + k - (u + v)).choose u * u.factorial * (j + k - 2 * u - v).factorial =
      (j + k - (u + v)).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : u ≤ j + k - (u + v))
    rwa [show j + k - (u + v) - u = j + k - 2 * u - v by omega] at hch
  have h2 : (u + v).choose u * u.factorial * v.factorial = (u + v).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : u ≤ u + v)
    rwa [show u + v - u = v by omega] at hch
  have hxi := xiCoeff_factorial huv
  have hnat :
      u.factorial * (j + k - (u + v)).choose u * (u + v).choose u * (j + k).factorial =
        2 ^ u * (lambdaCoeff j k u v * xiCoeff j k u v) := by
    rw [lambdaCoeff_def, Nat.sub_sub]
    calc
      u.factorial * (j + k - (u + v)).choose u * (u + v).choose u * (j + k).factorial
          = u.factorial * (j + k - (u + v)).choose u * (u + v).choose u *
              (2 ^ u * u.factorial * v.factorial * (j + k - 2 * u - v).factorial *
                xiCoeff j k u v) := by rw [hxi]
      _ = 2 ^ u *
            (((j + k - (u + v)).choose u * u.factorial * (j + k - 2 * u - v).factorial) *
              ((u + v).choose u * u.factorial * v.factorial)) * xiCoeff j k u v := by ring
      _ = 2 ^ u * ((j + k - (u + v)).factorial * (u + v).factorial * xiCoeff j k u v) := by
            rw [h1, h2]; ring
  have hC :
      (u.factorial : ℂ) * (((j + k - (u + v)).choose u : ℕ) : ℂ) *
          (((u + v).choose u : ℕ) : ℂ) * ((j + k).factorial : ℂ) =
        (2 : ℂ) ^ u * ((lambdaCoeff j k u v : ℂ) * (xiCoeff j k u v : ℂ)) := by
    exact_mod_cast hnat
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hfac_ne : ((j + k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (j + k)).ne'
  rw [hCoeffUnit_def, ← zetaSum_eq_coeff_poly]
  field_simp [pow_ne_zero (j + k) hs2, pow_ne_zero u (two_ne_zero : (2 : ℂ) ≠ 0), hfac_ne]
  calc
    (u.factorial : ℂ) * (((j + k - (u + v)).choose u : ℕ) : ℂ) *
        (((u + v).choose u : ℕ) : ℂ) * (zetaSum j k u v : ℂ) * ((j + k).factorial : ℂ)
        = (u.factorial : ℂ) * (((j + k - (u + v)).choose u : ℕ) : ℂ) *
            (((u + v).choose u : ℕ) : ℂ) * ((j + k).factorial : ℂ) *
            (zetaSum j k u v : ℂ) := by ring
    _ = (2 : ℂ) ^ u * ((lambdaCoeff j k u v : ℂ) * (xiCoeff j k u v : ℂ)) *
          (zetaSum j k u v : ℂ) := by rw [hC]
    _ = _ := by ring

end ZetaAndHCoeff

end Papers.arxiv_2602_21538

end
