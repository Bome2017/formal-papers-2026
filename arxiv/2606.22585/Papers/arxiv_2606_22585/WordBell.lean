module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Lahcen Oussi, Matthias
   Schork, "Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic
   Framework and Combinatorial Identities", arXiv:2606.22585 (v3),
   https://arxiv.org/abs/2606.22585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22585.WordStirling

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\Psi$-Product Formulas, Word-Indexed Bell Polynomials, and Source Counterexamples

This module formalizes the $\Psi$-product formulas for word-indexed generalized $(p, q)$-Stirling
numbers, word-indexed $(p, q)$-Bell polynomials and numbers, concrete operator/polynomial
counterexamples for source discrepancies, and a joint non-vacuity witness for Sections 2.3.4 and
3.2 of Toufik Mansour, Lahcen Oussi, and Matthias Schork, *Normal ordering in the $(p,q)$-deformed
generalized Weyl algebra. I: Algebraic Framework and Combinatorial Identities*
(`arXiv:2606.22585v3`).

## Main declarations

- `psiFactor`, `psiFactorOfPos`, `psiArgK`, `psiArgKOfPos`, `psiArgL`,
  `IsPQGenWeylTriple.wordYX_eq_sum_psi`, `wordPQStirling_eq_sum_psi_box`,
  `wordPQStirling_eq_sum_psi`, `wordPQStirlingOfPos_eq_sum_psi`, `genPQStirling_eq_sum_psi`,
  `genPQStirling_eq_sum_psiOfPos`: repaired $\Psi$-product formulas.
- `wordPQBellPoly`, `wordPQBellNumber`, `wordPQBellPolyOfPos`, `wordPQBellNumberOfPos`:
  word-indexed Bell polynomials and numbers, $h$-scaling, and specialization to `genPQBellPoly`
  and `Nat.bell`.
- `counterexample_s3_xmyns3`, `psiPaper`, `psiExpSwap`, `counterexample_prop39_psi`,
  `counterexample_cor310_psi`, `counterexample_rookform1_sign`, `wordStirling_nonvacuous_witness`:
  counterexamples for source discrepancies and joint non-vacuity witness.

## Source correspondence (`TLM_Part_I_arXiv_v3.tex`, `arXiv:2606.22585v3`)

- Section 2.3.4: eq. `\label{xmyns3}` & Proposition 2.20
  `\label{structurepqdgWeyl}`: `counterexample_s3_xmyns3`.
- Section 3.2:
  - Proposition 3.9 (`\label{pqrookfor}`, eqs. `\label{rookform2}` & `\label{rookform1}`, repaired)
    and Corollary 3.10: `psiFactor`, `psiFactorOfPos`, `psiArgK`, `psiArgKOfPos`, `psiArgL`,
    `IsPQGenWeylTriple.wordYX_eq_sum_psi`, `wordPQStirling_eq_sum_psi_box`,
    `wordPQStirling_eq_sum_psi`, `wordPQStirlingOfPos_eq_sum_psi`, `genPQStirling_eq_sum_psi`,
    `genPQStirling_eq_sum_psiOfPos`.
  - Word-indexed $(p, q)$-Bell polynomials and numbers (`TLM_Part_I_arXiv_v3.tex:842--845`):
    `wordPQBellPoly`, `wordPQBellNumber`, `wordPQBellPolyOfPos`, `wordPQBellNumberOfPos`, and
    scaling/specialization theorems.

## Formalization notes

See `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`) for full details on:
- Section 2.3.4, eq. `\label{xmyns3}`, and Proposition 2.20
  `\label{structurepqdgWeyl}` (`counterexample_s3_xmyns3`).
- Proposition 3.9 (`\label{pqrookfor}`, eqs. `\label{rookform2}`) and
  Corollary 3.10 (`psiPaper`, `psiExpSwap`, `counterexample_prop39_psi`,
  `counterexample_cor310_psi`, `counterexample_rookform1_sign`).
-/

public section

namespace Papers.arxiv_2606_22585

open scoped BigOperators Polynomial
open IsPQGenWeylTriple (wordCoeffJZ)

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma eval_sum_finset {R ι : Type*} [CommSemiring R] (x : R) (s : Finset ι)
    (f : ι → R[X]) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma coeff_sum_finset {R ι : Type*} [Semiring R] (k : ℕ) (s : Finset ι)
    (f : ι → R[X]) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma filter_le_zero_fin (r : ℕ) :
    Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (0 : Fin (r + 1)).1) = {0} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Nat.le_zero,
    Finset.mem_singleton, Fin.ext_iff]

private lemma filter_lt_zero_fin (r : ℕ) :
    Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < (0 : Fin (r + 1)).1) = ∅ := by
  ext u; simp

private lemma wordYX_sum_range_eq_Icc {A : Type*} [AddCommMonoid A] (r : ℕ) (m : Fin r → ℕ)
    (f : ℕ → A) (hf : ∀ k < headWordM r m, f k = 0) :
    ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1), f k =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j), f k := by
  have hsub : Finset.Icc (headWordM r m) (∑ j : Fin r, m j) ⊆
      Finset.range ((∑ j : Fin r, m j) + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  refine (Finset.sum_subset hsub fun k hk hnot ↦ ?_).symm
  have hle : k ≤ ∑ j : Fin r, m j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine hf k ?_
  by_contra hge
  exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hle⟩)

private lemma sum_range_sub_reindex {A : Type*} [AddCommMonoid A] {M : ℕ} (f g : ℕ → A)
    (hfg : ∀ d ≤ M, f d = g (M - d)) :
    ∑ d ∈ Finset.range (M + 1), f d = ∑ k ∈ Finset.range (M + 1), g k := by
  refine Finset.sum_nbij (fun d ↦ M - d)
    (fun d hd ↦ Finset.mem_range.mpr (by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd); omega))
    (fun a ha b hb hab ↦ by
      dsimp only at hab
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); omega)
    (fun k hk ↦ ⟨M - k, Finset.mem_range.mpr (by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega), by
      dsimp only; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega⟩)
    (fun d hd ↦ hfg d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))

private lemma eval3_eq_of_away_eq {R : Type*} [CommRing R] (h p q : R)
    {x y : MvPolynomial (Fin 3) ℤ}
    (hL : algebraMap (MvPolynomial (Fin 3) ℤ)
        (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)) x =
      algebraMap (MvPolynomial (Fin 3) ℤ)
        (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)) y) :
    MvPolynomial.eval₂Hom (Int.castRingHom R)
        (fun i : Fin 3 ↦ if i = 0 then h else if i = 1 then p else q) x =
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (fun i : Fin 3 ↦ if i = 0 then h else if i = 1 then p else q) y := by
  have hxy : x = y :=
    IsLocalization.injective (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 2))) hL
  rw [hxy]

section PsiProductFormulas

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Repaired $\Psi$-factor $\Psi_{s; p, q}[j, k, l, m]$ for all $s \in \mathbb{N}$ over a unit
`q : Rˣ`, carrying $p^{l (m - j)} q^{k (m - j)} \binom{m}{j}_{p q^{s - 1}}$ times the
$(p, q)$-step product at $(k, j)$. -/
noncomputable def psiFactor (s : ℕ) (p : R) (q : Rˣ) (j : ℕ) (k : ℤ) (l m : ℕ) : R :=
  p ^ (l * (m - j)) * ((q ^ (k * ((m - j : ℕ) : ℤ)) : Rˣ) : R) *
    QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) m j *
    (if 0 ≤ k then pqStepProd p (q : R) s k.toNat j else if j = 0 then 1 else 0)

/-- Explicit unfolding of `psiFactor`. -/
lemma psiFactor_def (s : ℕ) (p : R) (q : Rˣ) (j : ℕ) (k : ℤ) (l m : ℕ) :
    psiFactor s p q j k l m =
      p ^ (l * (m - j)) * ((q ^ (k * ((m - j : ℕ) : ℤ)) : Rˣ) : R) *
        QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) m j *
        (if 0 ≤ k then pqStepProd p (q : R) s k.toNat j else if j = 0 then 1 else 0) := by rfl

/-- Repaired $\Psi$-factor $\Psi_{s; p, q}[j, k, l, m]$ for $s \ge 1$ over any commutative ring
`R` without unit assumptions on `q`. -/
noncomputable def psiFactorOfPos (s : ℕ) (p q : R) (j k l m : ℕ) : R :=
  p ^ (l * (m - j)) * q ^ (k * (m - j)) * QAnalogue.qBinom (p * q ^ (s - 1)) m j *
    pqStepProd p q s k j

/-- Explicit unfolding of `psiFactorOfPos`. -/
lemma psiFactorOfPos_def (s : ℕ) (p q : R) (j k l m : ℕ) :
    psiFactorOfPos s p q j k l m =
      p ^ (l * (m - j)) * q ^ (k * (m - j)) * QAnalogue.qBinom (p * q ^ (s - 1)) m j *
        pqStepProd p q s k j := by rfl

/-- For $s \ge 1$ and $k \in \mathbb{N}$, `psiFactor` agrees with `psiFactorOfPos`. -/
@[simp, grind =] lemma psiFactor_of_pos {s : ℕ} (hs : 1 ≤ s) (p : R) (q : Rˣ) (j k l m : ℕ) :
    psiFactor s p q j (k : ℤ) l m = psiFactorOfPos s p (q : R) j k l m := by
  rw [psiFactor_def, psiFactorOfPos_def, ite_true_of (Int.natCast_nonneg k), Int.toNat_natCast,
    show ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val,
    ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Vanishing of `psiFactor` whenever $m < j$. -/
@[simp low, grind =] lemma psiFactor_eq_zero_of_lt (s : ℕ) (p : R) (q : Rˣ) {j m : ℕ}
    (hlt : m < j) (k : ℤ) (l : ℕ) : psiFactor s p q j k l m = 0 := by
  rw [psiFactor_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero, zero_mul]

/-- Vanishing of `psiFactorOfPos` whenever $m < j$. -/
@[simp low, grind =] lemma psiFactorOfPos_eq_zero_of_lt (s : ℕ) (p q : R) {j m : ℕ}
    (hlt : m < j) (k l : ℕ) : psiFactorOfPos s p q j k l m = 0 := by
  rw [psiFactorOfPos_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero, zero_mul]

private lemma map_psiFactorOfPos (f : R →+* S) (s : ℕ) (p q : R) (j k l m : ℕ) :
    f (psiFactorOfPos s p q j k l m) = psiFactorOfPos s (f p) (f q) j k l m := by
  simp only [psiFactorOfPos_def, map_mul, map_pow, map_pqStepProd]
  congr 2
  rw [← pqBinom_one_left, map_pqBinom, map_one, map_mul, map_pow, pqBinom_one_left]

/-- Prefix contraction sum $\sum_{j < i} \kappa_j$ entering the third argument of $\Psi$. -/
def psiArgL (r : ℕ) (κ : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < i.1), κ j

/-- Explicit unfolding of `psiArgL`. -/
lemma psiArgL_def (r : ℕ) (κ : Fin r → ℕ) (i : Fin r) :
    psiArgL r κ i = ∑ j ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < i.1), κ j := by rfl

/-- Natural-number second argument $\sum_{j \le i} n_j + (s - 1) \sum_{j < i} \kappa_j$ of $\Psi$
for $s \ge 1$. -/
def psiArgKOfPos (r s : ℕ) (n : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) (i : Fin r) : ℕ :=
  (∑ j ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ i.1), n j.castSucc) + (s - 1) * psiArgL r κ i

/-- Explicit unfolding of `psiArgKOfPos`. -/
lemma psiArgKOfPos_def (r s : ℕ) (n : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) (i : Fin r) :
    psiArgKOfPos r s n κ i =
      (∑ j ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ i.1), n j.castSucc) +
        (s - 1) * psiArgL r κ i := by rfl

/-- Signed integer second argument $\sum_{j \le i} n_j + (s - 1) \sum_{j < i} \kappa_j$ of $\Psi$
valid for all $s \in \mathbb{N}$. -/
def psiArgK (r s : ℕ) (n : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) (i : Fin r) : ℤ :=
  ((∑ j ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ i.1), n j.castSucc : ℕ) : ℤ) +
    ((s : ℤ) - 1) * (psiArgL r κ i : ℤ)

/-- Explicit unfolding of `psiArgK`. -/
lemma psiArgK_def (r s : ℕ) (n : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) (i : Fin r) :
    psiArgK r s n κ i =
      ((∑ j ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ i.1), n j.castSucc : ℕ) : ℤ) +
        ((s : ℤ) - 1) * (psiArgL r κ i : ℤ) := by rfl

/-- For $s \ge 1$, `psiArgK` is the integer cast of `psiArgKOfPos`. -/
@[simp, grind =] lemma psiArgK_of_pos {s : ℕ} (hs : 1 ≤ s) (r : ℕ) (n : Fin (r + 1) → ℕ)
    (κ : Fin r → ℕ) (i : Fin r) :
    psiArgK r s n κ i = (psiArgKOfPos r s n κ i : ℤ) := by
  rw [psiArgK_def, psiArgKOfPos_def]; zify [hs]

private lemma prod_units_zpow {ι : Type*} (q : Rˣ) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, ((q ^ f i : Rˣ) : R) = ((q ^ (∑ i ∈ s, f i) : Rˣ) : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, zpow_add, Units.val_mul]

private lemma prod_psiFactor_eq_word_term (s : ℕ) (p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) :
    ∏ i : Fin r, psiFactor s p q (κ i) (psiArgK r s n κ i) (psiArgL r κ i) (m i.succ) =
      p ^ wordP r (fun i ↦ m i.succ) κ *
        ((q ^ wordQZ r s (fun i ↦ m i.succ) (fun i ↦ n i.castSucc) κ : Rˣ) : R) *
        wordBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) r (fun i ↦ m i.succ) κ *
        wordAZ p (q : R) r s (fun i ↦ n i.castSucc) κ := by
  simp only [psiFactor_def, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_units_zpow,
    wordP_def, wordQZ_def, wordBinom_def, wordAZ_def, psiArgK_def, psiArgL_def]
  congr 2
  · congr 1
    · exact congrArg (p ^ ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    · exact congrArg (fun e : ℤ ↦ ((q ^ e : Rˣ) : R))
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- Repaired $\Psi$-product normal ordering of `wordYX X Y (r + 1) m n` over the multi-index
box `WordBox r (fun i ↦ m i.succ)`, valid for all $s \in \mathbb{N}$ and unit `q : Rˣ`. -/
theorem IsPQGenWeylTriple.wordYX_eq_sum_psi {A : Type*} [Ring A] [Algebra R A]
    {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (r : ℕ) (m n : Fin (r + 1) → ℕ) :
    wordYX X Y (r + 1) m n =
      ∑ κ : WordBox r (fun i ↦ m i.succ),
        (h ^ (∑ i : Fin r, κ.1 i) *
          ∏ i : Fin r,
            psiFactor s p q (κ.1 i) (psiArgK r s n κ.1 i) (psiArgL r κ.1 i) (m i.succ)) •
          (Y ^ ((∑ j : Fin (r + 1), n j) + s * (∑ i : Fin r, κ.1 i) - (∑ i : Fin r, κ.1 i)) *
            Z ^ (∑ i : Fin r, κ.1 i) *
            X ^ ((∑ j : Fin (r + 1), m j) - (∑ i : Fin r, κ.1 i))) := by
  rw [ht.wordYX_eq_sum_wordPQStirling q (r + 1) m n,
    ← wordYX_sum_range_eq_Icc (r + 1) m _ (fun k hk ↦ by
      rw [wordPQStirling_eq_zero_of_lt_head s h p q m n hk, zero_smul])]
  let M : ℕ := ∑ j : Fin (r + 1), m j
  rw [← sum_range_sub_reindex (M := M) (f := fun d ↦
      (h ^ d * wordCoeffJZ p q (r + 1) s m (shiftedWordN (r + 1) n) d) •
        (Y ^ ((∑ j : Fin (r + 1), n j) + s * d - d) * Z ^ d * X ^ (M - d))) _
      (fun d hd ↦ by
        rw [wordPQStirling_def, ite_true_of (Nat.sub_le M d),
          show ∑ j : Fin (r + 1), m j = M from rfl, show M - (M - d) = d by omega])]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1))
    (g := fun κ : WordBox r (fun i ↦ m i.succ) ↦ ∑ i : Fin r, κ.1 i)
    (fun κ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le <| by
      calc ∑ i : Fin r, κ.1 i ≤ ∑ i : Fin r, m i.succ := Finset.sum_le_sum fun i _ ↦ κ.2 i
        _ ≤ m 0 + ∑ i : Fin r, m i.succ := Nat.le_add_left _ _
        _ = M := (Fin.sum_univ_succ m).symm))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [wordCoeffJZ_succ_eq_sum_cons, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  rw [(Finset.mem_filter.mp hκ).2, prod_psiFactor_eq_word_term]

/-- Repaired $\Psi$-product formula for `wordPQStirling` over the multi-index box
`WordBox r (fun i ↦ m i.succ)` with total contraction sum $|\mathbf{m}| - k$. -/
theorem wordPQStirling_eq_sum_psi_box (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin (r + 1) → ℕ) {k : ℕ} (hk : k ≤ ∑ j : Fin (r + 1), m j) :
    wordPQStirling s h p q (r + 1) m n k =
      h ^ ((∑ j : Fin (r + 1), m j) - k) *
        ∑ κ ∈ Finset.univ.filter (fun κ : WordBox r (fun i ↦ m i.succ) ↦
            ∑ i : Fin r, κ.1 i = (∑ j : Fin (r + 1), m j) - k),
          ∏ i : Fin r,
            psiFactor s p q (κ.1 i) (psiArgK r s n κ.1 i) (psiArgL r κ.1 i) (m i.succ) := by
  rw [wordPQStirling_def, ite_true_of hk, wordCoeffJZ_succ_eq_sum_cons]
  congr 1
  exact Finset.sum_congr rfl fun κ _ ↦ (prod_psiFactor_eq_word_term s p q r m n κ.1).symm

/-- Repaired $\Psi$-product formula for `wordPQStirling` summed over all compositions
$\kappa : \mathrm{Fin}\, r \to \mathrm{Fin}(|\mathbf{m}| - k + 1)$ with
$\sum_i \kappa_i = |\mathbf{m}| - k$. -/
theorem wordPQStirling_eq_sum_psi (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin (r + 1) → ℕ) {k : ℕ} (hk : k ≤ ∑ j : Fin (r + 1), m j) :
    wordPQStirling s h p q (r + 1) m n k =
      h ^ ((∑ j : Fin (r + 1), m j) - k) *
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin ((∑ j : Fin (r + 1), m j) - k + 1) ↦
            ∑ i : Fin r, (κ i).1 = (∑ j : Fin (r + 1), m j) - k),
          ∏ i : Fin r,
            psiFactor s p q (κ i).1 (psiArgK r s n (fun j ↦ (κ j).1) i)
              (psiArgL r (fun j ↦ (κ j).1) i) (m i.succ) := by
  rw [wordPQStirling_eq_sum_psi_box s h p q r m n hk]
  congr 1
  let d : ℕ := (∑ j : Fin (r + 1), m j) - k
  let S := Finset.univ.filter (fun κ : Fin r → Fin (d + 1) ↦ ∑ i : Fin r, (κ i).1 = d)
  let Sbox := S.filter (fun κ : Fin r → Fin (d + 1) ↦ ∀ i : Fin r, (κ i).1 ≤ m i.succ)
  have hdrop :
      ∑ κ ∈ S, ∏ i : Fin r, psiFactor s p q (κ i).1 (psiArgK r s n (fun j ↦ (κ j).1) i)
          (psiArgL r (fun j ↦ (κ j).1) i) (m i.succ) =
      ∑ κ ∈ Sbox, ∏ i : Fin r, psiFactor s p q (κ i).1 (psiArgK r s n (fun j ↦ (κ j).1) i)
          (psiArgL r (fun j ↦ (κ j).1) i) (m i.succ) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun κ hκ hnot ↦ ?_).symm
    have hex : ∃ i : Fin r, m i.succ < (κ i).1 := by
      by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨hκ, hall⟩)
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (psiFactor_eq_zero_of_lt s p q hi0 _ _)
  change _ = ∑ κ ∈ S, _
  rw [hdrop]
  refine Finset.sum_bij
    (fun κ hκ ↦ (fun i : Fin r ↦ ⟨κ.1 i, Nat.lt_succ_of_le (by
      have hsum : ∑ j : Fin r, κ.1 j = d := (Finset.mem_filter.mp hκ).2
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))⟩))
    (fun κ hκ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hκ).2⟩, fun i ↦ κ.2 i⟩)
    (fun a _ b _ hab ↦ WordBox.ext (funext fun i ↦ congrArg (fun f : Fin r → Fin (d + 1) ↦ (f i).1)
      hab))
    (fun κ hκ ↦ by
      rcases Finset.mem_filter.mp hκ with ⟨hκS, hbox⟩
      exact ⟨⟨fun i ↦ (κ i).1, hbox⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hκS).2⟩,
        funext fun i ↦ Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Repaired $\Psi$-product formula for `wordPQStirlingOfPos` when $s \ge 1$ over any
commutative ring `R`, without unit assumptions on `q`. -/
theorem wordPQStirlingOfPos_eq_sum_psi {s : ℕ} (hs : 1 ≤ s) (h p q : R) (r : ℕ)
    (m n : Fin (r + 1) → ℕ) {k : ℕ} (hk : k ≤ ∑ j : Fin (r + 1), m j) :
    wordPQStirlingOfPos s h p q (r + 1) m n k =
      h ^ ((∑ j : Fin (r + 1), m j) - k) *
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin ((∑ j : Fin (r + 1), m j) - k + 1) ↦
            ∑ i : Fin r, (κ i).1 = (∑ j : Fin (r + 1), m j) - k),
          ∏ i : Fin r,
            psiFactorOfPos s p q (κ i).1 (psiArgKOfPos r s n (fun j ↦ (κ j).1) i)
              (psiArgL r (fun j ↦ (κ j).1) i) (m i.succ) := by
  let P := MvPolynomial (Fin 3) ℤ
  let L := Localization.Away (MvPolynomial.X 2 : P)
  let qL : Lˣ := (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 2 : P)).unit
  have hidL :
      algebraMap P L (wordPQStirlingOfPos s (MvPolynomial.X 0 : P) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (r + 1) m n k) =
      algebraMap P L ((MvPolynomial.X 0 : P) ^ ((∑ j : Fin (r + 1), m j) - k) *
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin ((∑ j : Fin (r + 1), m j) - k + 1) ↦
            ∑ i : Fin r, (κ i).1 = (∑ j : Fin (r + 1), m j) - k),
          ∏ i : Fin r, psiFactorOfPos s (MvPolynomial.X 1 : P) (MvPolynomial.X 2) (κ i).1
            (psiArgKOfPos r s n (fun j ↦ (κ j).1) i) (psiArgL r (fun j ↦ (κ j).1) i)
            (m i.succ)) := by
    simp only [map_wordPQStirlingOfPos, map_mul, map_pow, map_sum, map_prod, map_psiFactorOfPos]
    change wordPQStirlingOfPos s _ _ (qL : L) _ _ _ _ = _ * ∑ κ ∈ _, ∏ i : Fin r,
      psiFactorOfPos s _ (qL : L) _ _ _ _
    rw [← wordPQStirling_of_pos hs, wordPQStirling_eq_sum_psi s _ _ qL r m n hk]
    congr 1; refine Finset.sum_congr rfl fun κ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [psiArgK_of_pos hs, psiFactor_of_pos hs]
  simpa only [map_wordPQStirlingOfPos, map_mul, map_pow, map_sum, map_prod, map_psiFactorOfPos,
    MvPolynomial.eval₂Hom_X', ite_true, ite_false_of (by decide : (1 : Fin 3) ≠ 0),
    ite_false_of (by decide : (2 : Fin 3) ≠ 0),
    ite_false_of (by decide : (2 : Fin 3) ≠ 1)] using eval3_eq_of_away_eq h p q hidL

/-- Repaired $\Psi$-product specialization for `genPQStirling` at $n = r + 1$ for all
$s \in \mathbb{N}$ and unit `q : Rˣ`. -/
theorem genPQStirling_eq_sum_psi (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) {k : ℕ} (hk : k ≤ r + 1) :
    genPQStirling s h p (q : R) (r + 1) k =
      h ^ (r + 1 - k) *
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin (r + 1 - k + 1) ↦
            ∑ i : Fin r, (κ i).1 = r + 1 - k),
          ∏ i : Fin r,
            psiFactor s p q (κ i).1 (psiArgK r s (fun _ ↦ 1) (fun j ↦ (κ j).1) i)
              (psiArgL r (fun j ↦ (κ j).1) i) 1 := by
  have h1 : (∑ _ : Fin (r + 1), (1 : ℕ)) = r + 1 := by simp
  have hmain := wordPQStirling_eq_sum_psi s h p q r (fun _ ↦ 1) (fun _ ↦ 1) (h1.symm ▸ hk)
  rw [wordPQStirling_ones_eq_genPQStirling] at hmain
  revert hmain
  generalize (∑ _ : Fin (r + 1), (1 : ℕ)) = S at h1 ⊢
  subst h1
  exact id

/-- Repaired $\Psi$-product specialization for `genPQStirling` at $n = r + 1$ when $s \ge 1$ over
any commutative ring `R`. -/
theorem genPQStirling_eq_sum_psiOfPos {s : ℕ} (hs : 1 ≤ s) (h p q : R) (r : ℕ) {k : ℕ}
    (hk : k ≤ r + 1) :
    genPQStirling s h p q (r + 1) k =
      h ^ (r + 1 - k) *
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin r → Fin (r + 1 - k + 1) ↦
            ∑ i : Fin r, (κ i).1 = r + 1 - k),
          ∏ i : Fin r,
            psiFactorOfPos s p q (κ i).1 (psiArgKOfPos r s (fun _ ↦ 1) (fun j ↦ (κ j).1) i)
              (psiArgL r (fun j ↦ (κ j).1) i) 1 := by
  have h1 : (∑ _ : Fin (r + 1), (1 : ℕ)) = r + 1 := by simp
  have hmain := wordPQStirlingOfPos_eq_sum_psi hs h p q r (fun _ ↦ 1) (fun _ ↦ 1) (h1.symm ▸ hk)
  rw [wordPQStirlingOfPos_ones_eq_genPQStirling hs] at hmain
  revert hmain
  generalize (∑ _ : Fin (r + 1), (1 : ℕ)) = S at h1 ⊢
  subst h1
  exact id

end PsiProductFormulas

section WordBellPolynomials

section RingBell

variable {R : Type*} [CommRing R]

/-- Word-indexed generalized $(p, q)$-Bell polynomial
$B_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}(X) =
\sum_{k = 0}^{|\mathbf{m}|} S_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}[k] X^k$ in `R[X]`. -/
noncomputable def wordPQBellPoly (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) : R[X] :=
  ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1),
    Polynomial.monomial k (wordPQStirling s h p q r m n k)

/-- Explicit finite-sum unfolding of `wordPQBellPoly`. -/
lemma wordPQBellPoly_def (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellPoly s h p q r m n =
      ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1),
        Polynomial.monomial k (wordPQStirling s h p q r m n k) := by rfl

/-- Word-indexed generalized $(p, q)$-Bell number
$B_{s, h; p, q}^{\mathbf{m}, \mathbf{n}} = B_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}(1)$. -/
noncomputable def wordPQBellNumber (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) : R :=
  (wordPQBellPoly s h p q r m n).eval 1

/-- Explicit evaluation unfolding of `wordPQBellNumber`. -/
lemma wordPQBellNumber_def (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellNumber s h p q r m n = (wordPQBellPoly s h p q r m n).eval 1 := by rfl

/-- Word-indexed generalized $(p, q)$-Bell polynomial for $s \ge 1$ without unit assumptions on
`q`. -/
noncomputable def wordPQBellPolyOfPos (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) : R[X] :=
  ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1),
    Polynomial.monomial k (wordPQStirlingOfPos s h p q r m n k)

/-- Explicit finite-sum unfolding of `wordPQBellPolyOfPos`. -/
lemma wordPQBellPolyOfPos_def (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellPolyOfPos s h p q r m n =
      ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1),
        Polynomial.monomial k (wordPQStirlingOfPos s h p q r m n k) := by rfl

/-- Word-indexed generalized $(p, q)$-Bell number for $s \ge 1$ without unit assumptions on `q`. -/
noncomputable def wordPQBellNumberOfPos (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) : R :=
  (wordPQBellPolyOfPos s h p q r m n).eval 1

/-- Explicit evaluation unfolding of `wordPQBellNumberOfPos`. -/
lemma wordPQBellNumberOfPos_def (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellNumberOfPos s h p q r m n = (wordPQBellPolyOfPos s h p q r m n).eval 1 := by rfl

/-- For $s \ge 1$, `wordPQBellPoly` agrees with `wordPQBellPolyOfPos`. -/
@[simp, grind =] lemma wordPQBellPoly_of_pos {s : ℕ} (hs : 1 ≤ s) (h p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin r → ℕ) :
    wordPQBellPoly s h p q r m n = wordPQBellPolyOfPos s h p (q : R) r m n := by
  simp only [wordPQBellPoly_def, wordPQBellPolyOfPos_def, wordPQStirling_of_pos hs]

/-- For $s \ge 1$, `wordPQBellNumber` agrees with `wordPQBellNumberOfPos`. -/
@[simp, grind =] lemma wordPQBellNumber_of_pos {s : ℕ} (hs : 1 ≤ s) (h p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin r → ℕ) :
    wordPQBellNumber s h p q r m n = wordPQBellNumberOfPos s h p (q : R) r m n := by
  rw [wordPQBellNumber_def, wordPQBellNumberOfPos_def, wordPQBellPoly_of_pos hs]

private lemma coeff_bellSum (M : ℕ) (c : ℕ → R) (hc : ∀ k, M < k → c k = 0) (k : ℕ) :
    (∑ i ∈ Finset.range (M + 1), Polynomial.monomial i (c i)).coeff k = c k := by
  rw [coeff_sum_finset]; simp only [Polynomial.coeff_monomial_apply]
  rcases le_or_gt k M with hkM | hlt
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ ite_false_of (fun h ↦ hik h) _ _)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkM)) hnot)]; simp
  · rw [hc k hlt]
    exact Finset.sum_eq_zero fun i hi ↦
      ite_false_of (by have := Finset.mem_range.mp hi; omega) _ _

/-- Coefficient extraction from `wordPQBellPoly`. -/
@[simp, grind =] lemma coeff_wordPQBellPoly (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin r → ℕ) (k : ℕ) :
    (wordPQBellPoly s h p q r m n).coeff k = wordPQStirling s h p q r m n k :=
  coeff_bellSum _ _ (fun _ hlt ↦ wordPQStirling_eq_zero_of_sum_lt s h p q r m n hlt) k

/-- Coefficient extraction from `wordPQBellPolyOfPos`. -/
@[simp, grind =] lemma coeff_wordPQBellPolyOfPos (s : ℕ) (h p q : R) (r : ℕ)
    (m n : Fin r → ℕ) (k : ℕ) :
    (wordPQBellPolyOfPos s h p q r m n).coeff k = wordPQStirlingOfPos s h p q r m n k :=
  coeff_bellSum _ _ (fun _ hlt ↦ wordPQStirlingOfPos_eq_zero_of_sum_lt s h p q r m n hlt) k

/-- Pointwise evaluation of `wordPQBellPoly`. -/
@[simp, grind =] lemma eval_wordPQBellPoly (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin r → ℕ) (x : R) :
    (wordPQBellPoly s h p q r m n).eval x =
      ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1), wordPQStirling s h p q r m n k * x ^ k := by
  simp [wordPQBellPoly_def, eval_sum_finset]

/-- Pointwise evaluation of `wordPQBellPolyOfPos`. -/
@[simp, grind =] lemma eval_wordPQBellPolyOfPos (s : ℕ) (h p q : R) (r : ℕ)
    (m n : Fin r → ℕ) (x : R) :
    (wordPQBellPolyOfPos s h p q r m n).eval x =
      ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1),
        wordPQStirlingOfPos s h p q r m n k * x ^ k := by
  simp [wordPQBellPolyOfPos_def, eval_sum_finset]

/-- Sum form of `wordPQBellPoly` over `Finset.Icc (headWordM r m) (∑ j, m j)`. -/
theorem wordPQBellPoly_eq_sum_Icc (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellPoly s h p q r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        Polynomial.monomial k (wordPQStirling s h p q r m n k) := by
  rw [wordPQBellPoly_def]
  exact wordYX_sum_range_eq_Icc r m _ fun k hk ↦ by
    rw [wordPQStirling_eq_zero_of_lt_head s h p q m n hk, map_zero]

/-- Sum form of `wordPQBellNumber` over `Finset.Icc (headWordM r m) (∑ j, m j)`. -/
theorem wordPQBellNumber_eq_sum_Icc (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellNumber s h p q r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j), wordPQStirling s h p q r m n k := by
  rw [wordPQBellNumber_def, wordPQBellPoly_eq_sum_Icc, eval_sum_finset]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Sum form of `wordPQBellPolyOfPos` over `Finset.Icc (headWordM r m) (∑ j, m j)`. -/
theorem wordPQBellPolyOfPos_eq_sum_Icc (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellPolyOfPos s h p q r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        Polynomial.monomial k (wordPQStirlingOfPos s h p q r m n k) := by
  rw [wordPQBellPolyOfPos_def]
  exact wordYX_sum_range_eq_Icc r m _ fun k hk ↦ by
    rw [wordPQStirlingOfPos_eq_zero_of_lt_head s h p q m n hk, map_zero]

/-- Sum form of `wordPQBellNumberOfPos` over `Finset.Icc (headWordM r m) (∑ j, m j)`. -/
theorem wordPQBellNumberOfPos_eq_sum_Icc (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellNumberOfPos s h p q r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        wordPQStirlingOfPos s h p q r m n k := by
  rw [wordPQBellNumberOfPos_def, wordPQBellPolyOfPos_eq_sum_Icc, eval_sum_finset]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Recovery of `genPQBellPoly` from `wordPQBellPoly` at $\mathbf{m} = \mathbf{n} =
\mathbf{1}_r$. -/
theorem wordPQBellPoly_ones_eq_genPQBellPoly (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) :
    wordPQBellPoly s h p q r (fun _ ↦ 1) (fun _ ↦ 1) = genPQBellPoly s h p (q : R) r := by
  rw [wordPQBellPoly_def, genPQBellPoly_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [wordPQStirling_ones_eq_genPQStirling]

/-- Recovery of `genPQBellPoly` from `wordPQBellPolyOfPos` at $\mathbf{m} = \mathbf{n} =
\mathbf{1}_r$ when $s \ge 1$. -/
theorem wordPQBellPolyOfPos_ones_eq_genPQBellPoly {s : ℕ} (hs : 1 ≤ s) (h p q : R) (r : ℕ) :
    wordPQBellPolyOfPos s h p q r (fun _ ↦ 1) (fun _ ↦ 1) = genPQBellPoly s h p q r := by
  rw [wordPQBellPolyOfPos_def, genPQBellPoly_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [wordPQStirlingOfPos_ones_eq_genPQStirling hs]

/-- Classical Bell-number specialization of `wordPQBellNumber` at $(s, h, p, q) = (0, 1, 1, 1)$
and $\mathbf{m} = \mathbf{n} = \mathbf{1}_r$, bridging to `Nat.bell`. -/
theorem wordPQBellNumber_ones_eq_classical (r : ℕ) :
    wordPQBellNumber 0 (1 : R) 1 (1 : Rˣ) r (fun _ ↦ 1) (fun _ ↦ 1) = (Nat.bell r : R) := by
  rw [wordPQBellNumber_def, wordPQBellPoly_ones_eq_genPQBellPoly, Units.val_one,
    eval_genPQBellPoly_classical]

private lemma comp_bellSum_C_mul_X (M : ℕ) (h : R) (c c1 : ℕ → R)
    (hscale : ∀ k, c k = h ^ (M - k) * c1 k) :
    (∑ k ∈ Finset.range (M + 1), Polynomial.monomial k (c k)).comp (Polynomial.C h * Polynomial.X) =
      Polynomial.C (h ^ M) * ∑ k ∈ Finset.range (M + 1), Polynomial.monomial k (c1 k) := by
  rw [Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial, hscale k]
  simp only [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  calc h ^ (M - k) * c1 k * h ^ k = (h ^ (M - k) * h ^ k) * c1 k := by ring
    _ = h ^ M * c1 k := by rw [← pow_add, Nat.sub_add_cancel hkM]

/-- Polynomial composition scaling
$B_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}(h X) =
h^{|\mathbf{m}|} B_{s, 1; p, q}^{\mathbf{m}, \mathbf{n}}(X)$. -/
theorem comp_wordPQBellPoly_C_mul_X (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) :
    (wordPQBellPoly s h p q r m n).comp (Polynomial.C h * Polynomial.X) =
      Polynomial.C (h ^ (∑ j : Fin r, m j)) * wordPQBellPoly s 1 p q r m n :=
  comp_bellSum_C_mul_X _ h _ _ (wordPQStirling_scale_h s h p q r m n)

/-- Multiplicative evaluation scaling
$B_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}(h x) =
h^{|\mathbf{m}|} B_{s, 1; p, q}^{\mathbf{m}, \mathbf{n}}(x)$. -/
theorem eval_wordPQBellPoly_mul_h (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) (x : R) :
    (wordPQBellPoly s h p q r m n).eval (h * x) =
      h ^ (∑ j : Fin r, m j) * (wordPQBellPoly s 1 p q r m n).eval x := by
  simpa [Polynomial.eval_comp] using
    congrArg (Polynomial.eval x) (comp_wordPQBellPoly_C_mul_X s h p q r m n)

/-- Polynomial composition scaling for `wordPQBellPolyOfPos`. -/
theorem comp_wordPQBellPolyOfPos_C_mul_X (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) :
    (wordPQBellPolyOfPos s h p q r m n).comp (Polynomial.C h * Polynomial.X) =
      Polynomial.C (h ^ (∑ j : Fin r, m j)) * wordPQBellPolyOfPos s 1 p q r m n :=
  comp_bellSum_C_mul_X _ h _ _ (wordPQStirlingOfPos_scale_h s h p q r m n)

/-- Multiplicative evaluation scaling for `wordPQBellPolyOfPos`. -/
theorem eval_wordPQBellPolyOfPos_mul_h (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) (x : R) :
    (wordPQBellPolyOfPos s h p q r m n).eval (h * x) =
      h ^ (∑ j : Fin r, m j) * (wordPQBellPolyOfPos s 1 p q r m n).eval x := by
  simpa [Polynomial.eval_comp] using
    congrArg (Polynomial.eval x) (comp_wordPQBellPolyOfPos_C_mul_X s h p q r m n)

end RingBell

section FieldBell

variable {K : Type*} [Field K]

/-- Field-division scaling identity
$B_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}(x) =
h^{|\mathbf{m}|} B_{s, 1; p, q}^{\mathbf{m}, \mathbf{n}}(x / h)$ for $h \neq 0$. -/
theorem eval_wordPQBellPoly_eq_scale {h p : K} (hh : h ≠ 0) (q : Kˣ) (s r : ℕ)
    (m n : Fin r → ℕ) (x : K) :
    (wordPQBellPoly s h p q r m n).eval x =
      h ^ (∑ j : Fin r, m j) * (wordPQBellPoly s 1 p q r m n).eval (x / h) := by
  conv_lhs => rw [← mul_div_cancel₀ x hh]
  exact eval_wordPQBellPoly_mul_h s h p q r m n (x / h)

/-- Field-division scaling of the word-indexed Bell number:
$B_{s, h; p, q}^{\mathbf{m}, \mathbf{n}} =
h^{|\mathbf{m}|} B_{s, 1; p, q}^{\mathbf{m}, \mathbf{n}}(1 / h)$ for $h \neq 0$. -/
theorem wordPQBellNumber_scale_h {h p : K} (hh : h ≠ 0) (q : Kˣ) (s r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellNumber s h p q r m n =
      h ^ (∑ j : Fin r, m j) * (wordPQBellPoly s 1 p q r m n).eval (1 / h) :=
  eval_wordPQBellPoly_eq_scale hh q s r m n 1

/-- Field-division scaling identity for `wordPQBellPolyOfPos`. -/
theorem eval_wordPQBellPolyOfPos_eq_scale {h p q : K} (hh : h ≠ 0) (s r : ℕ)
    (m n : Fin r → ℕ) (x : K) :
    (wordPQBellPolyOfPos s h p q r m n).eval x =
      h ^ (∑ j : Fin r, m j) * (wordPQBellPolyOfPos s 1 p q r m n).eval (x / h) := by
  conv_lhs => rw [← mul_div_cancel₀ x hh]
  exact eval_wordPQBellPolyOfPos_mul_h s h p q r m n (x / h)

/-- Field-division scaling of `wordPQBellNumberOfPos` for $h \neq 0$. -/
theorem wordPQBellNumberOfPos_scale_h {h p q : K} (hh : h ≠ 0) (s r : ℕ) (m n : Fin r → ℕ) :
    wordPQBellNumberOfPos s h p q r m n =
      h ^ (∑ j : Fin r, m j) * (wordPQBellPolyOfPos s 1 p q r m n).eval (1 / h) :=
  eval_wordPQBellPolyOfPos_eq_scale hh s r m n 1

end FieldBell

end WordBellPolynomials

section CounterexamplesAndWitness

private abbrev CubeRootRing : Type :=
  ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1}

private noncomputable def omegaP : CubeRootRing :=
  Ideal.Quotient.mk _ Polynomial.X

private lemma omegaP_sq_add_omegaP_add_one : omegaP ^ 2 + omegaP + 1 = 0 := by
  have hmem : (Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1 ∈
      Ideal.span {(Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1} :=
    Ideal.subset_span (Set.mem_singleton _)
  have hq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1})
      ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simpa only [omegaP, map_add, map_pow, map_one] using hq

private lemma omegaP_pow_three : omegaP ^ 3 = 1 := by
  have hmem : (Polynomial.X : ℚ[X]) ^ 3 - 1 ∈
      Ideal.span {(Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1} := by
    rw [Ideal.mem_span_singleton]
    exact ⟨Polynomial.X - 1, by ring⟩
  have hq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1})
      ((Polynomial.X : ℚ[X]) ^ 3 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow, map_one] at hq
  exact sub_eq_zero.mp hq

private lemma one_add_four_omegaP_ne : 1 + 4 * omegaP ≠ omegaP + 4 := by
  intro heq
  have hzero : (3 : CubeRootRing) * omegaP - 3 = 0 := by
    calc (3 : CubeRootRing) * omegaP - 3
        = (1 + 4 * omegaP) - (omegaP + 4) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  have hmem : (3 * Polynomial.X - 3 : ℚ[X]) ∈
      Ideal.span {(Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa only [omegaP, map_sub, map_mul, map_ofNat] using hzero
  rw [Ideal.mem_span_singleton] at hmem
  have hnz : (3 * Polynomial.X - 3 : ℚ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hdeg_dvd : ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1).natDegree ≤
      (3 * Polynomial.X - 3 : ℚ[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hmem hnz
  have hdeg_lhs : ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
    have hlt : (Polynomial.X + 1 : ℚ[X]).natDegree < ((Polynomial.X : ℚ[X]) ^ 2).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (Polynomial.X + 1 : ℚ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      omega
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hdeg_rhs : (3 * Polynomial.X - 3 : ℚ[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    have h3x : (3 * Polynomial.X : ℚ[X]).natDegree ≤ 1 := by
      simpa only [← map_ofNat Polynomial.C 3, Polynomial.natDegree_X] using
        Polynomial.natDegree_C_mul_le (3 : ℚ) Polynomial.X
    have h3 : (3 : ℚ[X]).natDegree ≤ 0 := by
      simpa only [← map_ofNat Polynomial.C 3] using le_of_eq (Polynomial.natDegree_C (3 : ℚ))
    omega
  omega

private lemma counterexample_s3_xmyns3_aux :
    omegaP ^ 3 = 1 ∧
      truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ 2 * truncBivYOp CubeRootRing ≠
        ∑ k ∈ Finset.range 3,
          ((1 : CubeRootRing) ^ k * (2 : CubeRootRing) ^ (1 * (2 - k)) *
            pqBinom omegaP ((2 : CubeRootRing) ^ 2) 2 k *
            pqStepProd omegaP (2 : CubeRootRing) 3 1 k) •
            (truncBivYOp CubeRootRing ^ (1 + 2 * k) * truncBivZOp omegaP ^ k *
              truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ (2 - k)) := by
  refine ⟨omegaP_pow_three, ?_⟩
  have ht := isPQGenWeylTriple_truncBivOp 3 omegaP (2 : CubeRootRing) 1
  have ht1 := isPQGenWeylTriple_truncBivOp 1 omegaP (1 : CubeRootRing) 1
  let inv3 : CubeRootRing := Ideal.Quotient.mk _ (Polynomial.C (1 / 3 : ℚ))
  have h3inv : (3 : CubeRootRing) * inv3 = 1 := by
    have hpoly : ((3 : ℚ[X]) * Polynomial.C (1 / 3 : ℚ)) = 1 := by
      rw [← map_ofNat Polynomial.C 3, ← Polynomial.C_mul]
      norm_num
    calc (3 : CubeRootRing) * inv3
        = Ideal.Quotient.mk _ ((3 : ℚ[X]) * Polynomial.C (1 / 3 : ℚ)) := by
          rw [map_mul, map_ofNat]
      _ = 1 := by rw [hpoly, map_one]
  have hov1 : truncBivYOp CubeRootRing * truncBivZOp omegaP ^ 2 = 0 := by
    have hov := congrArg ((omegaP ^ 2 * -(omegaP + 2) * inv3) • ·) ht1.overlap_zero
    have hcoeff :
        (omegaP ^ 2 * -(omegaP + 2) * inv3) * (omegaP * (omegaP ^ 1 - 1) * 1) = 1 := by
      have hrel : (omegaP ^ 2 * -(omegaP + 2)) * (omegaP * (omegaP ^ 1 - 1) * 1) = 3 := by
        calc (omegaP ^ 2 * -(omegaP + 2)) * (omegaP * (omegaP ^ 1 - 1) * 1)
            = omegaP ^ 3 * (-(omegaP ^ 2 + omegaP + 1) + 3) := by ring
          _ = 1 * (-0 + 3) := by rw [omegaP_pow_three, omegaP_sq_add_omegaP_add_one]
          _ = 3 := by ring
      calc (omegaP ^ 2 * -(omegaP + 2) * inv3) * (omegaP * (omegaP ^ 1 - 1) * 1)
          = ((omegaP ^ 2 * -(omegaP + 2)) * (omegaP * (omegaP ^ 1 - 1) * 1)) * inv3 := by ring
        _ = (3 : CubeRootRing) * inv3 := by rw [hrel]
        _ = 1 := h3inv
    rw [smul_smul, hcoeff, one_smul, smul_zero, pow_one] at hov
    exact hov
  have hov0 : truncBivYOp CubeRootRing ^ 3 * truncBivZOp omegaP ^ 2 = 0 := by
    rw [pow_succ (truncBivYOp CubeRootRing) 2, mul_assoc, hov1, mul_zero]
  have hYZ2 : truncBivYOp CubeRootRing ^ (1 + 2 * 2) * truncBivZOp omegaP ^ 2 *
      truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ (2 - 2) = 0 := by
    rw [Nat.sub_self, pow_zero, mul_one, show (1 + 2 * 2 : ℕ) = 2 + 3 by rfl, pow_add, mul_assoc,
      hov0, mul_zero]
  have hk0_snd : ((truncBivYOp CubeRootRing ^ (1 + 2 * 0) * truncBivZOp omegaP ^ 0 *
      truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ (2 - 0)) (1, 0)).2 = 0 := by
    rw [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one, Nat.sub_zero,
      truncBivOp_Y_pow_X_pow_apply 3 omegaP (2 : CubeRootRing) 1 1 2]
  have hk1_snd : (((truncBivYOp CubeRootRing ^ (1 + 2 * 1) * truncBivZOp omegaP ^ 1 *
      truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ (2 - 1)) (1, 0)).2).coeff
      (Finsupp.single 0 3 + Finsupp.single 1 1) = omegaP := by
    rw [show (1 + 2 * 1 : ℕ) = 3 by rfl, pow_one (truncBivZOp omegaP),
      show (2 - 1 : ℕ) = 1 by rfl,
      truncBivOp_Y_pow_Z_X_pow_apply 3 omegaP (2 : CubeRootRing) 1 3 1,
      MvPolynomial.coeff_monomial, ite_true_of rfl, pow_one]
  have hsum3 (g : ℕ → CubeRootRing) : (((∑ k ∈ Finset.range 3, g k •
      (truncBivYOp CubeRootRing ^ (1 + 2 * k) * truncBivZOp omegaP ^ k *
        truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ (2 - k))) (1, 0)).2).coeff
      (Finsupp.single 0 3 + Finsupp.single 1 1) = g 1 * omegaP := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hYZ2, smul_zero,
      add_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Prod.snd_add,
      Prod.smul_snd, Prod.smul_snd, hk0_snd, smul_zero, zero_add, MvPolynomial.coeff_smul,
      hk1_snd, smul_eq_mul]
  have hL : (((truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ 2 * truncBivYOp CubeRootRing)
      (1, 0)).2).coeff (Finsupp.single 0 3 + Finsupp.single 1 1) =
      (1 + 4 * omegaP) * 2 * omegaP := by
    have h3 := ht.X_pow_mul_Y_pow_s3 2 1
    rw [pow_one] at h3
    rw [h3, hsum3, ← pqBinom_one_left, pqBinom_one_right, pqInt_two, pqStepProd_one_right,
      pqInt_one]
    ring
  intro heq
  have hv := congrArg (fun F ↦ ((F (1, 0)).2).coeff (Finsupp.single 0 3 + Finsupp.single 1 1)) heq
  rw [hL, hsum3, pqBinom_one_right, pqInt_two, pqStepProd_one_right, pqInt_one] at hv
  let inv2 : CubeRootRing := Ideal.Quotient.mk _ (Polynomial.C (1 / 2 : ℚ))
  have h2inv : (2 : CubeRootRing) * inv2 = 1 := by
    have hpoly : ((2 : ℚ[X]) * Polynomial.C (1 / 2 : ℚ)) = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
      norm_num
    calc (2 : CubeRootRing) * inv2
        = Ideal.Quotient.mk _ ((2 : ℚ[X]) * Polynomial.C (1 / 2 : ℚ)) := by
          rw [map_mul, map_ofNat]
      _ = 1 := by rw [hpoly, map_one]
  have hlin : 1 + 4 * omegaP = omegaP + 4 := by
    calc 1 + 4 * omegaP
        = (1 + 4 * omegaP) * ((2 : CubeRootRing) * inv2) * (omegaP * omegaP ^ 2) := by
          rw [h2inv, ← pow_succ', omegaP_pow_three, mul_one, mul_one]
      _ = ((1 + 4 * omegaP) * 2 * omegaP) * (inv2 * omegaP ^ 2) := by ring
      _ = ((1 : CubeRootRing) ^ 1 * (2 : CubeRootRing) ^ (1 * (2 - 1)) *
            (omegaP + (2 : CubeRootRing) ^ 2) * 1 * omegaP) * (inv2 * omegaP ^ 2) := by
          rw [hv]
      _ = (omegaP + 4) * ((2 : CubeRootRing) * inv2) * (omegaP * omegaP ^ 2) := by ring
      _ = omegaP + 4 := by rw [h2inv, ← pow_succ', omegaP_pow_three, mul_one, mul_one]
  exact one_add_four_omegaP_ne hlin

/-- Counterexample in the bivariate operator representation
`isPQGenWeylTriple_truncBivOp 3 omegaP (2 : CubeRootRing) 1` (with `omegaP ^ 3 = 1`) showing that
replacing the single-base Gaussian binomial $\binom{2}{k}_{p q^2}$ by the twin-basic binomial
$\binom{2}{k}_{p, q^2}$ in the $s = 3$ normal ordering of $X^2 Y$ (eq. `\label{xmyns3}`,
Proposition 2.20 `\label{structurepqdgWeyl}`) fails: on $(1, 0)$, the second component at
$x_0^3 x_1$ has coefficient $(1 + 4 \omega) \cdot 2 \omega$ versus
$(\omega + 4) \cdot 2 \omega$, which differ since $2$ and $\omega$ are units and
$1 + 4 \omega \neq \omega + 4$. -/
theorem counterexample_s3_xmyns3 :
    let CubeRootRing : Type :=
      ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2 + Polynomial.X + 1}
    let omegaP : CubeRootRing := Ideal.Quotient.mk _ Polynomial.X
    omegaP ^ 3 = 1 ∧
      truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ 2 * truncBivYOp CubeRootRing ≠
        ∑ k ∈ Finset.range 3,
          ((1 : CubeRootRing) ^ k * (2 : CubeRootRing) ^ (1 * (2 - k)) *
            pqBinom omegaP ((2 : CubeRootRing) ^ 2) 2 k *
            pqStepProd omegaP (2 : CubeRootRing) 3 1 k) •
            (truncBivYOp CubeRootRing ^ (1 + 2 * k) * truncBivZOp omegaP ^ k *
              truncBivXOp 3 omegaP (2 : CubeRootRing) 1 ^ (2 - k)) :=
  counterexample_s3_xmyns3_aux

/-- Uncorrected $\Psi$-factor carrying swapped $(l, m)$ roles in both the exponents
$p^{(l - j) m} q^{k (l - j)}$ (evaluated with integer powers to avoid natural-number truncation)
and the twin-basic binomial $\binom{l}{j}_{p, q^{s - 1}}$. -/
noncomputable def psiPaper {K : Type*} [Field K] (s : ℕ) (p q : K) (j k l m : ℕ) : K :=
  p ^ (((l : ℤ) - (j : ℤ)) * (m : ℤ)) * q ^ ((k : ℤ) * ((l : ℤ) - (j : ℤ))) *
    pqBinom p (q ^ (s - 1)) l j * pqStepProd p q s k j

/-- Explicit unfolding of `psiPaper`. -/
lemma psiPaper_def {K : Type*} [Field K] (s : ℕ) (p q : K) (j k l m : ℕ) :
    psiPaper s p q j k l m =
      p ^ (((l : ℤ) - (j : ℤ)) * (m : ℤ)) * q ^ ((k : ℤ) * ((l : ℤ) - (j : ℤ))) *
        pqBinom p (q ^ (s - 1)) l j * pqStepProd p q s k j := by rfl

/-- Partially corrected $\Psi$-factor using the single-base binomial $\binom{m}{j}_{p q^{s - 1}}$
but retaining the swapped exponents $p^{(l - j) m} q^{k (l - j)}$. -/
noncomputable def psiExpSwap {K : Type*} [Field K] (s : ℕ) (p q : K) (j k l m : ℕ) : K :=
  p ^ (((l : ℤ) - (j : ℤ)) * (m : ℤ)) * q ^ ((k : ℤ) * ((l : ℤ) - (j : ℤ))) *
    QAnalogue.qBinom (p * q ^ (s - 1)) m j * pqStepProd p q s k j

/-- Explicit unfolding of `psiExpSwap`. -/
lemma psiExpSwap_def {K : Type*} [Field K] (s : ℕ) (p q : K) (j k l m : ℕ) :
    psiExpSwap s p q j k l m =
      p ^ (((l : ℤ) - (j : ℤ)) * (m : ℤ)) * q ^ ((k : ℤ) * ((l : ℤ) - (j : ℤ))) *
        QAnalogue.qBinom (p * q ^ (s - 1)) m j * pqStepProd p q s k j := by rfl

private lemma sum_fin1_eq_single {R : Type*} [AddCommMonoid R] (d : ℕ)
    (f : (Fin 1 → Fin (d + 1)) → R) :
    ∑ κ ∈ Finset.univ.filter (fun κ : Fin 1 → Fin (d + 1) ↦ ∑ i : Fin 1, (κ i).1 = d), f κ =
      f (fun _ ↦ ⟨d, Nat.lt_succ_self d⟩) := by
  let g0 : Fin 1 → Fin (d + 1) := fun _ ↦ ⟨d, Nat.lt_succ_self d⟩
  refine Finset.sum_eq_single g0 (fun κ hκ hne ↦ ?_) (fun hnot ↦ ?_)
  · exfalso; apply hne; funext i
    have hi : i = 0 := Fin.eq_zero i
    have hsum := (Finset.mem_filter.mp hκ).2
    simp only [Fin.sum_univ_one] at hsum
    exact Fin.ext (by rw [hi]; exact hsum)
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g0]⟩) hnot

/-- Counterexample to both the original `psiPaper` and exponent-swapped `psiExpSwap` forms of the
$\Psi$-product formula (Proposition 3.9 `\label{pqrookfor}`) for `wordPQStirlingOfPos` at $s = 2$,
$(h, p, q) = (1, -1, 3)$ (with $p^2 = 1$), $\mathbf{m} = (1, 2)$, $\mathbf{n} = (1, 1)$, $k = 2$:
the true Stirling number is $-6$, whereas `psiPaper` gives $0$ and `psiExpSwap` gives $-2 / 3$. -/
theorem counterexample_prop39_psi :
    (-1 : ℚ) ^ 2 = 1 ∧
      wordPQStirlingOfPos 2 (1 : ℚ) (-1) 3 2 ![1, 2] ![1, 1] 2 = -6 ∧
      wordPQStirlingOfPos 2 (1 : ℚ) (-1) 3 2 ![1, 2] ![1, 1] 2 ≠
        (1 : ℚ) ^ ((∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) - 2) *
          ∑ κ ∈ Finset.univ.filter
              (fun κ : Fin 1 → Fin ((∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) - 2 + 1) ↦
                ∑ i : Fin 1, (κ i).1 = (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) - 2),
            ∏ i : Fin 1, psiPaper 2 (-1 : ℚ) 3 (κ i).1
              (psiArgKOfPos 1 2 ![1, 1] (fun j ↦ (κ j).1) i)
              (psiArgL 1 (fun j ↦ (κ j).1) i) ((![1, 2] : Fin 2 → ℕ) i.succ) ∧
      wordPQStirlingOfPos 2 (1 : ℚ) (-1) 3 2 ![1, 2] ![1, 1] 2 ≠
        (1 : ℚ) ^ ((∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) - 2) *
          ∑ κ ∈ Finset.univ.filter
              (fun κ : Fin 1 → Fin ((∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) - 2 + 1) ↦
                ∑ i : Fin 1, (κ i).1 = (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) - 2),
            ∏ i : Fin 1, psiExpSwap 2 (-1 : ℚ) 3 (κ i).1
              (psiArgKOfPos 1 2 ![1, 1] (fun j ↦ (κ j).1) i)
              (psiArgL 1 (fun j ↦ (κ j).1) i) ((![1, 2] : Fin 2 → ℕ) i.succ) := by
  have hm : (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) = 3 := by decide
  have hL : wordPQStirlingOfPos 2 (1 : ℚ) (-1) 3 2 ![1, 2] ![1, 1] 2 = -6 := by
    have hmain := wordPQStirlingOfPos_eq_sum_psi (s := 2) (by decide) (1 : ℚ) (-1) 3 1
      ![1, 2] ![1, 1] (k := 2) (by rw [hm]; decide)
    rw [hmain]
    generalize hS : (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) = S
    have hS3 : S = 3 := hS.symm.trans hm
    subst hS3
    rw [show (3 - 2 : ℕ) = 1 by rfl, sum_fin1_eq_single 1, Fin.prod_univ_one]
    rw [psiFactorOfPos_def, psiArgKOfPos_def, psiArgL_def]
    simp only [zero_mul, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, filter_lt_zero_fin, filter_le_zero_fin,
      Finset.sum_empty, Finset.sum_singleton, ← pqBinom_one_left, pqBinom_one_right, pqInt_two,
      pqStepProd_one_right]
    norm_num
  refine ⟨by norm_num, hL, ?_, ?_⟩
  · rw [hL]
    generalize hS : (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) = S
    have hS3 : S = 3 := hS.symm.trans hm
    subst hS3
    rw [show (3 - 2 : ℕ) = 1 by rfl, sum_fin1_eq_single 1, Fin.prod_univ_one,
      psiPaper_def, psiArgL_def, filter_lt_zero_fin, Finset.sum_empty,
      pqBinom_eq_zero_of_lt _ _ (by decide : 0 < 1)]
    norm_num
  · rw [hL]
    generalize hS : (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j) = S
    have hS3 : S = 3 := hS.symm.trans hm
    subst hS3
    rw [show (3 - 2 : ℕ) = 1 by rfl, sum_fin1_eq_single 1, Fin.prod_univ_one,
      psiExpSwap_def, psiArgKOfPos_def, psiArgL_def]
    simp only [filter_lt_zero_fin, filter_le_zero_fin, Finset.sum_empty, Finset.sum_singleton,
      Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← pqBinom_one_left, pqBinom_one_right, pqInt_two, pqStepProd_one_right]
    norm_num

/-- Counterexample to the Corollary 3.10 specialization of the $\Psi$-product formula:
`genPQStirling 1 1 1 1 2 1 = 1` disagrees with `psiPaper` (which yields $0$), and
`genPQStirling 2 1 (-1) 3 2 1 = 1` (with $p^2 = 1$) disagrees with both `psiPaper` (which yields
$0$) and `psiExpSwap` (which yields $-1 / 3$). -/
theorem counterexample_cor310_psi :
    genPQStirling 1 (1 : ℚ) 1 1 2 1 = 1 ∧
      genPQStirling 1 (1 : ℚ) 1 1 2 1 ≠
        (1 : ℚ) ^ (2 - 1) *
          ∑ κ ∈ Finset.univ.filter
              (fun κ : Fin 1 → Fin (2 - 1 + 1) ↦ ∑ i : Fin 1, (κ i).1 = 2 - 1),
            ∏ i : Fin 1, psiPaper 1 (1 : ℚ) 1 (κ i).1
              (psiArgKOfPos 1 1 (fun _ ↦ 1) (fun j ↦ (κ j).1) i)
              (psiArgL 1 (fun j ↦ (κ j).1) i) 1 ∧
      (-1 : ℚ) ^ 2 = 1 ∧
      genPQStirling 2 (1 : ℚ) (-1) 3 2 1 = 1 ∧
      genPQStirling 2 (1 : ℚ) (-1) 3 2 1 ≠
        (1 : ℚ) ^ (2 - 1) *
          ∑ κ ∈ Finset.univ.filter
              (fun κ : Fin 1 → Fin (2 - 1 + 1) ↦ ∑ i : Fin 1, (κ i).1 = 2 - 1),
            ∏ i : Fin 1, psiPaper 2 (-1 : ℚ) 3 (κ i).1
              (psiArgKOfPos 1 2 (fun _ ↦ 1) (fun j ↦ (κ j).1) i)
              (psiArgL 1 (fun j ↦ (κ j).1) i) 1 ∧
      genPQStirling 2 (1 : ℚ) (-1) 3 2 1 ≠
        (1 : ℚ) ^ (2 - 1) *
          ∑ κ ∈ Finset.univ.filter
              (fun κ : Fin 1 → Fin (2 - 1 + 1) ↦ ∑ i : Fin 1, (κ i).1 = 2 - 1),
            ∏ i : Fin 1, psiExpSwap 2 (-1 : ℚ) 3 (κ i).1
              (psiArgKOfPos 1 2 (fun _ ↦ 1) (fun j ↦ (κ j).1) i)
              (psiArgL 1 (fun j ↦ (κ j).1) i) 1 := by
  have h1 : genPQStirling 1 (1 : ℚ) 1 1 2 1 = 1 := by
    rw [genPQStirling_succ_succ, genPQStirling_succ_zero, genPQStirling_self]; simp
  have h2 : genPQStirling 2 (1 : ℚ) (-1) 3 2 1 = 1 := by
    rw [genPQStirling_succ_succ, genPQStirling_succ_zero, genPQStirling_self]; simp
  refine ⟨h1, ?_, by norm_num, h2, ?_, ?_⟩
  · rw [h1, show (2 - 1 : ℕ) = 1 by rfl, sum_fin1_eq_single 1]
    simp only [Fin.prod_univ_one, psiPaper_def, psiArgL_def, filter_lt_zero_fin, Finset.sum_empty,
      pqBinom_eq_zero_of_lt _ _ (by decide : 0 < 1)]
    norm_num
  · rw [h2, show (2 - 1 : ℕ) = 1 by rfl, sum_fin1_eq_single 1]
    simp only [Fin.prod_univ_one, psiPaper_def, psiArgL_def, filter_lt_zero_fin, Finset.sum_empty,
      pqBinom_eq_zero_of_lt _ _ (by decide : 0 < 1)]
    norm_num
  · rw [h2, show (2 - 1 : ℕ) = 1 by rfl, sum_fin1_eq_single 1]
    simp only [Fin.prod_univ_one, psiExpSwap_def, psiArgKOfPos_def, psiArgL_def,
      filter_lt_zero_fin, filter_le_zero_fin, Finset.sum_empty, Finset.sum_singleton,
      QAnalogue.qBinom_self, pqStepProd_one_right]
    norm_num

/-- Counterexample in the bivariate operator representation
`isPQGenWeylTriple_truncBivOp 2 (-1 : ℚ) 1 1` ($s = 2, p = -1, q = 1, h = 1$, satisfying
$p^2 = 1$) showing that the sign typo $-(s - 1)$ in the $Y$-exponent of eq. `\label{rookform1}`
fails at $\mathbf{m} = (0, 1)$, $\mathbf{n} = (1, 0)$: the true operator produces $x_0^2$ in the
second component on $(1, 0)$, whereas the sign-flipped sum produces $1$. -/
theorem counterexample_rookform1_sign :
    (-1 : ℚ) ^ 2 = 1 ∧
      wordYX (truncBivXOp 2 (-1 : ℚ) 1 1) (truncBivYOp ℚ) 2 ![0, 1] ![1, 0] ≠
        ∑ κ : WordBox 1 (fun i ↦ (![0, 1] : Fin 2 → ℕ) i.succ),
          ((1 : ℚ) ^ (∑ i : Fin 1, κ.1 i) *
            ∏ i : Fin 1,
              psiFactor 2 (-1 : ℚ) (1 : ℚˣ) (κ.1 i) (psiArgK 1 2 ![1, 0] κ.1 i)
                (psiArgL 1 κ.1 i) ((![0, 1] : Fin 2 → ℕ) i.succ)) •
            (truncBivYOp ℚ ^ ((∑ j : Fin 2, (![1, 0] : Fin 2 → ℕ) j) -
                (2 - 1) * (∑ i : Fin 1, κ.1 i)) *
              truncBivZOp (-1 : ℚ) ^ (∑ i : Fin 1, κ.1 i) *
              truncBivXOp 2 (-1 : ℚ) 1 1 ^ ((∑ j : Fin 2, (![0, 1] : Fin 2 → ℕ) j) -
                (∑ i : Fin 1, κ.1 i))) := by
  refine ⟨by norm_num, ?_⟩
  have ht := isPQGenWeylTriple_truncBivOp 2 (-1 : ℚ) 1 1
  have htrue := ht.wordYX_eq_sum_psi (1 : ℚˣ) 1 ![0, 1] ![1, 0]
  have hm : (∑ j : Fin 2, (![0, 1] : Fin 2 → ℕ) j) = 1 := by decide
  have hn : (∑ j : Fin 2, (![1, 0] : Fin 2 → ℕ) j) = 1 := by decide
  have hm1 : (![0, 1] : Fin 2 → ℕ) (Fin.succ 0) = 1 := by decide
  let κ0 : WordBox 1 (fun i ↦ (![0, 1] : Fin 2 → ℕ) i.succ) := ⟨fun _ ↦ 0, by intro i; simp⟩
  let κ1 : WordBox 1 (fun i ↦ (![0, 1] : Fin 2 → ℕ) i.succ) := ⟨fun _ ↦ 1, by intro i; simp⟩
  have huniv : (Finset.univ : Finset (WordBox 1 (fun i ↦ (![0, 1] : Fin 2 → ℕ) i.succ))) =
      {κ0, κ1} := by
    ext κ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 : κ.1 0 ≤ 1 := κ.2 0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h01 with h0 | h1
    · left; exact WordBox.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    · right; exact WordBox.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h1)
  have hne : κ0 ≠ κ1 := fun h ↦ by
    have := congrArg (fun κ : WordBox 1 (fun i ↦ (![0, 1] : Fin 2 → ℕ) i.succ) ↦ κ.1 0) h
    norm_num [κ0, κ1] at this
  have hpsi0 : psiFactor 2 (-1 : ℚ) (1 : ℚˣ) 0 (psiArgK 1 2 ![1, 0] (fun _ ↦ 0) 0)
      (psiArgL 1 (fun _ ↦ 0) 0) 1 = 1 := by
    rw [psiArgK_of_pos (by decide), psiFactor_of_pos (by decide), psiFactorOfPos_def]
    simp [psiArgL_def, QAnalogue.qBinom_zero_right]
  have hpsi1 : psiFactor 2 (-1 : ℚ) (1 : ℚˣ) 1 (psiArgK 1 2 ![1, 0] (fun _ ↦ 1) 0)
      (psiArgL 1 (fun _ ↦ 1) 0) 1 = 1 := by
    rw [psiArgK_of_pos (by decide), psiFactor_of_pos (by decide), psiFactorOfPos_def,
      psiArgKOfPos_def, psiArgL_def]
    simp [QAnalogue.qBinom_self]
  intro heq
  have hcomb := htrue.symm.trans heq
  simp only [huniv, Finset.sum_pair hne, Fin.sum_univ_one, Fin.prod_univ_one, hm, hn, hm1,
    κ0, κ1, hpsi0, hpsi1] at hcomb
  have hv := congrArg (fun F ↦ ((F (1, 0)).2).coeff (Finsupp.single 0 2)) hcomb
  simp only [one_mul, one_smul, pow_zero, mul_one, pow_one, Nat.mul_zero, Nat.add_zero,
    Nat.sub_zero, Nat.sub_self, LinearMap.add_apply, Prod.snd_add] at hv
  have h00 : ((truncBivYOp ℚ * truncBivXOp 2 (-1 : ℚ) 1 1) (1, 0)).2 = 0 := by
    simpa [pow_one] using congrArg Prod.snd (truncBivOp_Y_pow_X_pow_apply 2 (-1 : ℚ) 1 1 1 1)
  have h20 : ((truncBivYOp ℚ ^ 2 * truncBivZOp (-1 : ℚ)) (1, 0)).2 =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 0) (1 : ℚ) := by
    simpa [pow_zero, mul_one] using
      congrArg Prod.snd (truncBivOp_Y_pow_Z_X_pow_apply 2 (-1 : ℚ) 1 1 2 0)
  have h01 : ((truncBivZOp (-1 : ℚ)) (1, 0)).2 =
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0) (1 : ℚ) := by
    simpa [pow_zero, one_mul, mul_one] using
      congrArg Prod.snd (truncBivOp_Y_pow_Z_X_pow_apply 2 (-1 : ℚ) 1 1 0 0)
  rw [show (1 + 2 * 1 - 1 : ℕ) = 2 by rfl, h00, zero_add, zero_add, h20, h01,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hv
  have hne0 : (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0) ≠ Finsupp.single 0 2 := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have heq2 : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0) = Finsupp.single 0 2 := by simp
  rw [heq2, ite_true_of rfl, ite_false_of hne0] at hv
  norm_num at hv

/-- Joint non-vacuity witness in the bivariate operator representation
`isPQGenWeylTriple_truncBivOp 2 (-1 : ℚ) 3 1` at $(s, p, q, h) = (2, -1, 3, 1)$ (satisfying
$p^2 = 1$), $r = 2$, $\mathbf{m} = (1, 2)$, $\mathbf{n} = (1, 1)$, simultaneously satisfying
`IsPQGenWeylTriple`, `wordYX_eq_sum_wordPQStirling`, `wordYX_eq_sum_psi`, and evaluating
`wordPQBellNumber` to $5$. -/
theorem wordStirling_nonvacuous_witness :
    let q : ℚˣ := Units.mk0 3 (by norm_num)
    let m : Fin 2 → ℕ := ![1, 2]
    let n : Fin 2 → ℕ := ![1, 1]
    (-1 : ℚ) ^ 2 = 1 ∧
      IsPQGenWeylTriple 2 (1 : ℚ) (-1) (q : ℚ) (truncBivXOp 2 (-1 : ℚ) 3 1) (truncBivYOp ℚ)
        (truncBivZOp (-1)) ∧
      wordYX (truncBivXOp 2 (-1 : ℚ) 3 1) (truncBivYOp ℚ) 2 m n =
        ∑ k ∈ Finset.Icc (headWordM 2 m) (∑ j : Fin 2, m j),
          wordPQStirling 2 (1 : ℚ) (-1) q 2 m n k •
            (truncBivYOp ℚ ^ ((∑ j : Fin 2, n j) + 2 * ((∑ j : Fin 2, m j) - k) -
                ((∑ j : Fin 2, m j) - k)) *
              truncBivZOp (-1 : ℚ) ^ ((∑ j : Fin 2, m j) - k) *
              truncBivXOp 2 (-1 : ℚ) 3 1 ^ k) ∧
      wordYX (truncBivXOp 2 (-1 : ℚ) 3 1) (truncBivYOp ℚ) 2 m n =
        ∑ κ : WordBox 1 (fun i ↦ m i.succ),
          ((1 : ℚ) ^ (∑ i : Fin 1, κ.1 i) *
            ∏ i : Fin 1, psiFactor 2 (-1 : ℚ) q (κ.1 i) (psiArgK 1 2 n κ.1 i)
              (psiArgL 1 κ.1 i) (m i.succ)) •
            (truncBivYOp ℚ ^ ((∑ j : Fin 2, n j) + 2 * (∑ i : Fin 1, κ.1 i) -
                (∑ i : Fin 1, κ.1 i)) *
              truncBivZOp (-1 : ℚ) ^ (∑ i : Fin 1, κ.1 i) *
              truncBivXOp 2 (-1 : ℚ) 3 1 ^ ((∑ j : Fin 2, m j) - (∑ i : Fin 1, κ.1 i))) ∧
      wordPQBellNumber 2 (1 : ℚ) (-1) q 2 m n = 5 := by
  let q : ℚˣ := Units.mk0 3 (by norm_num)
  let m : Fin 2 → ℕ := ![1, 2]
  let n : Fin 2 → ℕ := ![1, 1]
  have ht : IsPQGenWeylTriple 2 (1 : ℚ) (-1) (q : ℚ) (truncBivXOp 2 (-1 : ℚ) 3 1) (truncBivYOp ℚ)
      (truncBivZOp (-1)) := isPQGenWeylTriple_truncBivOp 2 (-1 : ℚ) 3 1
  refine ⟨by norm_num, ht, ht.wordYX_eq_sum_wordPQStirling q 2 m n, ht.wordYX_eq_sum_psi q 1 m n,
    ?_⟩
  have hm : (∑ j : Fin 2, m j) = 3 := by decide
  rw [wordPQBellNumber_eq_sum_Icc, headWordM_succ, hm]
  change ∑ k ∈ Finset.Icc 1 3, wordPQStirling 2 (1 : ℚ) (-1) q 2 m n k = 5
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have heval (k : ℕ) (hk : k ≤ 3) :
      wordPQStirling 2 (1 : ℚ) (-1) q 2 m n k =
        psiFactorOfPos 2 (-1 : ℚ) 3 (3 - k) 1 0 2 := by
    rw [wordPQStirling_of_pos (by decide),
      wordPQStirlingOfPos_eq_sum_psi (s := 2) (by decide) (1 : ℚ) (-1) (q : ℚ) 1 m n
        (by rw [hm]; exact hk)]
    change (1 : ℚ) ^ ((∑ j : Fin 2, m j) - k) *
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin 1 → Fin ((∑ j : Fin 2, m j) - k + 1) ↦
            ∑ i : Fin 1, (κ i).1 = (∑ j : Fin 2, m j) - k),
          ∏ i : Fin 1, psiFactorOfPos 2 (-1 : ℚ) 3 (κ i).1
            (psiArgKOfPos 1 2 n (fun j ↦ (κ j).1) i)
            (psiArgL 1 (fun j ↦ (κ j).1) i) (m i.succ) = _
    generalize hS : (∑ j : Fin 2, m j) = S
    have hS3 : S = 3 := hS.symm.trans hm
    subst hS3
    rw [one_pow, one_mul, sum_fin1_eq_single (3 - k), Fin.prod_univ_one]
    simp only [psiArgKOfPos_def, psiArgL_def, filter_lt_zero_fin, filter_le_zero_fin,
      Finset.sum_empty, Finset.sum_singleton, mul_zero, add_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_zero, m, n, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [heval 1 (by decide), heval 2 (by decide), heval 3 (by decide)]
  simp only [psiFactorOfPos_def, ← pqBinom_one_left, pqBinom_self,
    pqStepProd_of_pos (s := 2) (-1 : ℚ) 3 (by decide), Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num [pqInt_two, ← pqInt_one_left]

end CounterexamplesAndWitness

end Papers.arxiv_2606_22585
