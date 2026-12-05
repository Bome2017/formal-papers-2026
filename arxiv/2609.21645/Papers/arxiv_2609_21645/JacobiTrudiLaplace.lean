module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21645.JacobiTrudiDet

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Jacobi--Trudi Laplace Expansion and Leading Coefficient Formula

This module formalizes the Laplace expansion of the Jacobi--Trudi determinant for the fixed-point
transform $\Phi_\lambda(1 + t)$ from *Even-Intersecting Families of Permutations*
(`arXiv:2609.21645`), proving:
$$
\Phi_\lambda(1 + t) = \sum_{i=0}^{r-1} (-1)^i c_i t^{d + \delta_i} E_{\ell - \delta_i}(t),
$$
positivity $c_i > 0$, and the leading-coefficient identity $c_0 = f^{\overline{\lambda}} / d!$.

## Main declarations

* `Papers.arxiv_2609_21645.fixedPointTransform_eq_sum_jtCoeff`
* `Papers.arxiv_2609_21645.jtCoeff_pos`
* `Papers.arxiv_2609_21645.jtCoeff_zero_eq`

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):

* Lemma `lem:Jacobu-Trudi` (L788--887): `fixedPointTransform_eq_sum_jtCoeff`, `jtCoeff_pos`,
  `jtCoeff_zero_eq`.

## Formalization Notes

None (the proof of `lem:Jacobu-Trudi` at `main.tex:879,884` contains a minor sign typo
$t^{d - \delta_i}$ in the intermediate display, whereas the lemma statement at `main.tex:807`
has the true exponent $t^{d + \delta_i}$ proved here).
-/

public section

namespace Papers.arxiv_2609_21645

open Finset TauCeti

section JacobiTrudiLaplace

private theorem prod_Ioi_sub_flip {r' : ℕ} (x : Fin r' → ℝ) :
    ∏ p : Fin r', ∏ q ∈ Finset.Ioi p, (x q - x p) =
      (-1 : ℝ) ^ (r'.choose 2) * ∏ p : Fin r', ∏ q ∈ Finset.Ioi p, (x p - x q) := by
  have h1 : ∀ p : Fin r', ∏ q ∈ Finset.Ioi p, (x q - x p) =
      (-1 : ℝ) ^ #(Finset.Ioi p) * ∏ q ∈ Finset.Ioi p, (x p - x q) := fun p ↦ by
    calc ∏ q ∈ Finset.Ioi p, (x q - x p)
        = ∏ q ∈ Finset.Ioi p, ((-1 : ℝ) * (x p - x q)) :=
          Finset.prod_congr rfl fun q _ ↦ by ring
      _ = (-1 : ℝ) ^ #(Finset.Ioi p) * ∏ q ∈ Finset.Ioi p, (x p - x q) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 2
  simp_rw [Fin.card_Ioi]
  have hsum : ∑ p : Fin r', (r' - 1 - (p : ℕ)) = ∑ p ∈ Finset.range r', p := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ r' - 1 - k),
      ← Finset.sum_range_reflect (fun k ↦ k) r']
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right]

private theorem sign_revPerm_real (r' : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := r')) : ℤ) : ℝ) = (-1 : ℝ) ^ (r'.choose 2) := by
  let y : Fin r' → ℝ := fun p ↦ (p : ℝ)
  have hsub : (Matrix.vandermonde y).submatrix (Fin.revPerm (n := r')) id =
      Matrix.vandermonde (y ∘ Fin.revPerm (n := r')) := by
    ext p q
    simp [Matrix.vandermonde_apply]
  have hperm := Matrix.det_permute (Fin.revPerm (n := r')) (Matrix.vandermonde y)
  rw [hsub, Matrix.det_vandermonde, Matrix.det_vandermonde] at hperm
  have hlhs : ∏ i : Fin r', ∏ j ∈ Finset.Ioi i, ((y ∘ Fin.revPerm) j - (y ∘ Fin.revPerm) i) =
      ∏ i : Fin r', ∏ j ∈ Finset.Ioi i, (y i - y j) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, y, Fin.revPerm_apply, Fin.val_rev]
    have hi : (i : ℕ) + 1 ≤ r' := i.isLt
    have hj : (j : ℕ) + 1 ≤ r' := j.isLt
    have hi' : ((r' - ((i : ℕ) + 1) : ℕ) : ℝ) = (r' : ℝ) - ((i : ℝ) + 1) := by
      rw [Nat.cast_sub hi]; push_cast; ring
    have hj' : ((r' - ((j : ℕ) + 1) : ℕ) : ℝ) = (r' : ℝ) - ((j : ℝ) + 1) := by
      rw [Nat.cast_sub hj]; push_cast; ring
    rw [hi', hj']
    ring
  have hprod_ne : (∏ i : Fin r', ∏ j ∈ Finset.Ioi i, (y i - y j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr (ne_of_lt (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))))
  rw [hlhs, prod_Ioi_sub_flip y] at hperm
  have h1 : (1 : ℝ) = ((Equiv.Perm.sign (Fin.revPerm (n := r')) : ℤ) : ℝ) *
      (-1 : ℝ) ^ (r'.choose 2) :=
    mul_right_cancel₀ hprod_ne (by simpa [one_mul, mul_assoc] using hperm)
  have hsq : (-1 : ℝ) ^ (r'.choose 2) * (-1 : ℝ) ^ (r'.choose 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc ((Equiv.Perm.sign (Fin.revPerm (n := r')) : ℤ) : ℝ)
      = ((Equiv.Perm.sign (Fin.revPerm (n := r')) : ℤ) : ℝ) *
          ((-1 : ℝ) ^ (r'.choose 2) * (-1 : ℝ) ^ (r'.choose 2)) := by rw [hsq, mul_one]
    _ = 1 * (-1 : ℝ) ^ (r'.choose 2) := by rw [← mul_assoc, ← h1]
    _ = (-1 : ℝ) ^ (r'.choose 2) := one_mul _

private theorem det_descPochhammer_eval {r' : ℕ} (x : Fin r' → ℝ) :
    (Matrix.of fun p q : Fin r' ↦
        (descPochhammer ℝ (r' - 1 - (q : ℕ))).eval (x p)).det =
      ∏ p : Fin r', ∏ q ∈ Finset.Ioi p, (x p - x q) := by
  let M : Matrix (Fin r') (Fin r') ℝ :=
    Matrix.of fun p q : Fin r' ↦ (descPochhammer ℝ (r' - 1 - (q : ℕ))).eval (x p)
  have hsub : M.submatrix id (Fin.revPerm (n := r')) =
      Matrix.of fun p q : Fin r' ↦ (descPochhammer ℝ (q : ℕ)).eval (x p) := by
    ext p q
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  have hdet := Matrix.det_permute' (Fin.revPerm (n := r')) M
  rw [hsub, det_eval_polynomial_eq_prod_mul_vandermonde x (fun q ↦ descPochhammer ℝ (q : ℕ))
      (fun _ ↦ 1) (fun j ↦ (descPochhammer_natDegree ℝ (j : ℕ)).le) fun j ↦ by
        have h := (monic_descPochhammer ℝ (j : ℕ)).coeff_natDegree
        rwa [descPochhammer_natDegree] at h,
    Finset.prod_const_one, one_mul, sign_revPerm_real] at hdet
  rw [prod_Ioi_sub_flip x] at hdet
  have hmul := congrArg (fun z : ℝ ↦ (-1 : ℝ) ^ r'.choose 2 * z) hdet
  have hsq : (-1 : ℝ) ^ r'.choose 2 * (-1 : ℝ) ^ r'.choose 2 = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, hsq, one_mul, ← mul_assoc, hsq, one_mul] at hmul
  exact hmul.symm

private theorem descFactorial_mul_factorial_sub (b d : ℕ) (hd : d ≤ b) :
    b.descFactorial d * Nat.factorial (b - d) = Nat.factorial b := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  calc Nat.factorial d * b.choose d * Nat.factorial (b - d)
      = b.choose d * Nat.factorial d * Nat.factorial (b - d) := by ring
    _ = Nat.factorial b := Nat.choose_mul_factorial_mul_factorial hd

private theorem truncExp_sub_truncExp_pred_eq_descPochhammer {n : ℕ} (μ : n.Partition)
    {r' : ℕ} (hr : rowCount μ = r' + 1) (p : Fin (r' + 1)) (j : Fin r') {t : ℝ} (ht : t ≠ 0) :
    let k_p : ℤ := ((YoungDiagram.ofPartition μ).rowLen (p : ℕ) : ℤ) - (p : ℤ)
    let p₀ : Fin (rowCount μ) := p.cast hr.symm
    truncExp (k_p + ((j : ℤ) + 1)) t - truncExp (k_p + (j : ℤ)) t =
      t ^ k_p * t ^ ((j : ℤ) + 1) *
        ((descPochhammer ℝ (r' - 1 - (j : ℕ))).eval (jtBeta μ p₀ : ℝ) /
          (((jtBeta μ p₀).factorial : ℕ) : ℝ)) := by
  intro k_p p₀
  let m : ℤ := k_p + ((j : ℤ) + 1)
  have hβ_int : (jtBeta μ p₀ : ℤ) = m + ((r' - 1 - (j : ℕ) : ℕ) : ℤ) := by
    rw [jtBeta_eq]
    have hp₀ : (p₀ : ℕ) = (p : ℕ) := rfl
    rw [hp₀]
    have hp : (p : ℕ) ≤ r' := Nat.lt_succ_iff.mp p.isLt
    have hj : (j : ℕ) + 1 ≤ r' := j.isLt
    omega
  by_cases hm : 0 ≤ m
  · have hm_sub : k_p + (j : ℤ) = m - 1 := by omega
    rw [hm_sub, truncExp_sub_truncExp_pred hm t]
    have hpow : t ^ m.toNat = t ^ k_p * t ^ ((j : ℤ) + 1) := by
      rw [← zpow_natCast t m.toNat, Int.toNat_of_nonneg hm, ← zpow_add₀ ht]
    have hβ_nat : jtBeta μ p₀ = m.toNat + (r' - 1 - (j : ℕ)) := by
      have := hβ_int
      rw [← Int.toNat_of_nonneg hm] at this
      exact_mod_cast this
    have hd_le : r' - 1 - (j : ℕ) ≤ jtBeta μ p₀ := by omega
    have hm_eq : jtBeta μ p₀ - (r' - 1 - (j : ℕ)) = m.toNat := by omega
    have hdesc := descFactorial_mul_factorial_sub (jtBeta μ p₀) (r' - 1 - (j : ℕ)) hd_le
    rw [hm_eq] at hdesc
    have hdescR : ((jtBeta μ p₀).descFactorial (r' - 1 - (j : ℕ)) : ℝ) *
        ((m.toNat).factorial : ℝ) = ((jtBeta μ p₀).factorial : ℝ) := by
      exact_mod_cast hdesc
    have hβfac : ((jtBeta μ p₀).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmfac : ((m.toNat).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have heq : ((m.toNat).factorial : ℝ)⁻¹ =
        ((jtBeta μ p₀).descFactorial (r' - 1 - (j : ℕ)) : ℝ) /
          ((jtBeta μ p₀).factorial : ℝ) := by
      rw [← one_div, div_eq_div_iff hmfac hβfac, one_mul, ← hdescR, mul_comm]
    rw [descPochhammer_eval_eq_descFactorial, hpow, div_eq_mul_inv, heq, mul_assoc]
  · have hm_lt : m < 0 := not_le.mp hm
    have hm1_lt : k_p + (j : ℤ) < 0 := by omega
    rw [truncExp_of_neg hm_lt t, truncExp_of_neg hm1_lt t, sub_zero]
    have hβ_lt : jtBeta μ p₀ < r' - 1 - (j : ℕ) := by omega
    rw [descPochhammer_eval_natCast_of_lt hβ_lt, zero_div, mul_zero]

private theorem jtCoeff_minor_prod_eq {r' : ℕ} (f : Fin (r' + 1) → ℝ) (i : Fin (r' + 1)) :
    (∏ p' : Fin r', ∏ q' ∈ Finset.Ioi p', (f (i.succAbove p') - f (i.succAbove q'))) =
      ∏ p : Fin (r' + 1), ∏ q ∈ Finset.Ioi p,
        if p ≠ i ∧ q ≠ i then f p - f q else 1 := by
  have hrewrite : ∀ (n : ℕ) (g : Fin n → Fin n → ℝ),
      (∏ p : Fin n, ∏ q ∈ Finset.Ioi p, g p q) =
        ∏ p : Fin n, ∏ q : Fin n, if p < q then g p q else 1 := fun n g ↦ by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext q
    simp [Finset.mem_Ioi]
  rw [hrewrite r' _, hrewrite (r' + 1) _]
  rw [Fin.prod_univ_succAbove (fun p ↦ ∏ q : Fin (r' + 1),
    if p < q then (if p ≠ i ∧ q ≠ i then f p - f q else 1) else 1) i]
  have hi_self : (∏ q : Fin (r' + 1),
      if i < q then (if i ≠ i ∧ q ≠ i then f i - f q else 1) else 1) = 1 :=
    Finset.prod_eq_one fun q _ ↦ by split_ifs <;> simp_all
  rw [hi_self, one_mul]
  refine Finset.prod_congr rfl fun p' _ ↦ ?_
  rw [Fin.prod_univ_succAbove (fun q ↦ if i.succAbove p' < q then
    (if i.succAbove p' ≠ i ∧ q ≠ i then f (i.succAbove p') - f q else 1) else 1) i]
  have hqi : (if i.succAbove p' < i then
      (if i.succAbove p' ≠ i ∧ i ≠ i then f (i.succAbove p') - f i else 1) else 1) = 1 := by
    split_ifs <;> simp_all
  rw [hqi, one_mul]
  refine Finset.prod_congr rfl fun q' _ ↦ ?_
  simp only [Fin.succAbove_lt_succAbove_iff, Fin.succAbove_ne, ne_eq, not_false_eq_true,
    and_self, ↓reduceIte]

private theorem jtCoeff_denom_prod_eq {r' : ℕ} (f : Fin (r' + 1) → ℝ) (i : Fin (r' + 1)) :
    (∏ p' : Fin r', f (i.succAbove p')) =
      ∏ p : Fin (r' + 1), if p ≠ i then f p else 1 := by
  rw [Fin.prod_univ_succAbove (fun p ↦ if p ≠ i then f p else 1) i,
    ite_eq_right (not_not.mpr rfl), one_mul]
  exact Finset.prod_congr rfl fun p' _ ↦ (ite_eq_left (Fin.succAbove_ne i p')).symm

private theorem jtCoeff_eq_succAbove {n : ℕ} (μ : n.Partition) {r' : ℕ}
    (hr' : rowCount μ = r' + 1) (i' : Fin (r' + 1)) :
    jtCoeff μ (i'.cast hr'.symm) =
      (∏ p' : Fin r', ∏ q' ∈ Finset.Ioi p',
        ((jtBeta μ ((i'.succAbove p').cast hr'.symm) : ℝ) -
          (jtBeta μ ((i'.succAbove q').cast hr'.symm) : ℝ))) /
      ∏ p' : Fin r', ((jtBeta μ ((i'.succAbove p').cast hr'.symm)).factorial : ℝ) := by
  let f : Fin (r' + 1) → ℝ := fun p ↦ (jtBeta μ (p.cast hr'.symm) : ℝ)
  let g : Fin (r' + 1) → ℝ := fun p ↦ ((jtBeta μ (p.cast hr'.symm)).factorial : ℝ)
  have hnum : (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
        if p ≠ i'.cast hr'.symm ∧ q ≠ i'.cast hr'.symm then
          (jtBeta μ p : ℝ) - (jtBeta μ q : ℝ) else 1) =
      ∏ p' : Fin r', ∏ q' ∈ Finset.Ioi p', (f (i'.succAbove p') - f (i'.succAbove q')) := by
    rw [jtCoeff_minor_prod_eq f i']
    refine Fintype.prod_equiv (finCongr hr') _ _ fun p ↦ ?_
    refine Finset.prod_bij (fun q _ ↦ q.cast hr')
      (fun q (hq : q ∈ Finset.Ioi p) ↦
        Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hq))))
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun q (hq : q ∈ Finset.Ioi (p.cast hr')) ↦
        ⟨q.cast hr'.symm,
          Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hq))),
          Fin.ext rfl⟩)
      fun q _ ↦ ?_
    have hp_ne : p ≠ i'.cast hr'.symm ↔ p.cast hr' ≠ i' := by simp [Fin.ext_iff]
    have hq_ne : q ≠ i'.cast hr'.symm ↔ q.cast hr' ≠ i' := by simp [Fin.ext_iff]
    simp only [f, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, hp_ne, hq_ne]
  have hden : (∏ p : Fin (rowCount μ),
        if p ≠ i'.cast hr'.symm then ((jtBeta μ p).factorial : ℝ) else 1) =
      ∏ p' : Fin r', g (i'.succAbove p') := by
    rw [jtCoeff_denom_prod_eq g i']
    refine Fintype.prod_equiv (finCongr hr') _ _ fun p ↦ ?_
    have hp_ne : p ≠ i'.cast hr'.symm ↔ p.cast hr' ≠ i' := by simp [Fin.ext_iff]
    simp only [g, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, hp_ne]
  rw [jtCoeff_def, hnum, hden]

private theorem sum_rowLen_sub_idx {n : ℕ} (μ : n.Partition) {r' : ℕ} (hr : rowCount μ = r' + 1)
    (i : Fin (r' + 1)) :
    let k_fn : Fin (r' + 1) → ℤ :=
      fun p ↦ ((YoungDiagram.ofPartition μ).rowLen (p : ℕ) : ℤ) - (p : ℤ)
    (∑ p' : Fin r', k_fn (i.succAbove p')) + ∑ j : Fin r', ((j : ℤ) + 1) =
      (tailSum μ + jtDelta μ (i.cast hr.symm) : ℕ) := by
  intro k_fn
  have hsum_all := Fin.sum_univ_succAbove k_fn i
  have hrow_sum : ∑ p : Fin (r' + 1), ((YoungDiagram.ofPartition μ).rowLen (p : ℕ) : ℤ) =
      (n : ℤ) := by
    have hcard := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition μ)
      (N := rowCount μ) (by rw [rowCount_def])
    rw [YoungDiagram.card_ofPartition, hr, ← Fin.sum_univ_eq_sum_range] at hcard
    exact_mod_cast hcard.symm
  have hidx_sum : ∑ p : Fin (r' + 1), (p : ℤ) = ∑ j : Fin r', ((j : ℤ) + 1) := by
    rw [Fin.sum_univ_succ]; simp
  have hsum_k : ∑ p : Fin (r' + 1), k_fn p =
      (n : ℤ) - ∑ j : Fin r', ((j : ℤ) + 1) := by
    simp only [k_fn, Finset.sum_sub_distrib, hrow_sum, hidx_sum]
  have hδ := rowLen_int_sub_eq_firstRowLen_sub_jtDelta μ (i.cast hr.symm)
  have hℓd := firstRowLen_add_tailSum μ
  change _ = ((tailSum μ + jtDelta μ (i.cast hr.symm) : ℕ) : ℤ)
  have hk_eq : k_fn i = (firstRowLen μ : ℤ) - (jtDelta μ (i.cast hr.symm) : ℤ) := by
    simpa [k_fn] using hδ
  omega

private theorem prod_zpow₀ {ι : Type*} (s : Finset ι) {t : ℝ} (ht : t ≠ 0) (f : ι → ℤ) :
    ∏ x ∈ s, t ^ (f x) = t ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht]

private theorem fixedPointTransform_eq_sum_jtCoeff_of_ne_zero {n : ℕ} (hn : 0 < n)
    (μ : n.Partition) {t : ℝ} (ht : t ≠ 0) :
    fixedPointTransform μ (1 + t) =
      ∑ i : Fin (rowCount μ),
        (-1 : ℝ) ^ (i : ℕ) * jtCoeff μ i * t ^ (tailSum μ + jtDelta μ i) *
          truncExp ((firstRowLen μ : ℤ) - (jtDelta μ i : ℤ)) t := by
  have hrpos := rowCount_pos hn μ
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
  let k_fn : Fin (r' + 1) → ℤ :=
    fun p ↦ ((YoungDiagram.ofPartition μ).rowLen (p : ℕ) : ℤ) - (p : ℤ)
  let A : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ :=
    Matrix.of fun p j ↦ truncExp (k_fn p + (j : ℤ)) t
  let B : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ :=
    Matrix.of fun p j ↦
      if (j : ℕ) = 0 then truncExp (k_fn p) t
      else truncExp (k_fn p + (j : ℤ)) t - truncExp (k_fn p + (j : ℤ) - 1) t
  have hA_eq : fixedPointTransform μ (1 + t) = A.det := by
    rw [fixedPointTransform_eq_det_truncExp]
    have hre := Matrix.det_reindex_self (finCongr hr')
      (Matrix.of fun p j : Fin (rowCount μ) ↦
        truncExp (((YoungDiagram.ofPartition μ).rowLen p : ℤ) - (p : ℤ) + (j : ℤ)) t)
    rw [← hre]
    congr 1
  have hAB : A.det = B.det := by
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ ↦ 1) (fun p ↦ ?_) (fun p j ↦ ?_)
    · simp [A, B]
    · simp only [A, B, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        Fin.val_castSucc, one_mul]
      push_cast; ring_nf
  rw [hA_eq, hAB, Matrix.det_succ_column_zero B]
  refine Fintype.sum_equiv (finCongr hr'.symm) _ _ fun i' ↦ ?_
  let i : Fin (rowCount μ) := i'.cast hr'.symm
  have hB0 : B i' 0 = truncExp ((firstRowLen μ : ℤ) - (jtDelta μ i : ℤ)) t := by
    simp only [B, Matrix.of_apply, Fin.val_zero, ↓reduceIte]
    rw [show k_fn i' = (firstRowLen μ : ℤ) - (jtDelta μ i : ℤ) from by
      simpa [k_fn, i] using rowLen_int_sub_eq_firstRowLen_sub_jtDelta μ i]
  have hminor : (B.submatrix i'.succAbove Fin.succ).det =
      jtCoeff μ i * t ^ (tailSum μ + jtDelta μ i) := by
    let rowFac : Fin r' → ℝ := fun p' ↦
      t ^ k_fn (i'.succAbove p') * ((jtBeta μ ((i'.succAbove p').cast hr'.symm)).factorial : ℝ)⁻¹
    let colFac : Fin r' → ℝ := fun j ↦ t ^ ((j : ℤ) + 1)
    let M₂ : Matrix (Fin r') (Fin r') ℝ := Matrix.of fun p' j ↦
      (descPochhammer ℝ (r' - 1 - (j : ℕ))).eval
        (jtBeta μ ((i'.succAbove p').cast hr'.symm) : ℝ)
    let M₃ : Matrix (Fin r') (Fin r') ℝ := Matrix.of fun p' j ↦ colFac j * M₂ p' j
    have hMat : B.submatrix i'.succAbove Fin.succ =
        Matrix.of fun p' j ↦ rowFac p' * M₃ p' j := by
      ext p' j
      simp only [B, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero,
        ↓reduceIte, rowFac, colFac, M₃, M₂]
      have hdiff := truncExp_sub_truncExp_pred_eq_descPochhammer μ hr' (i'.succAbove p') j ht
      push_cast at hdiff ⊢
      rw [show k_fn (i'.succAbove p') + ((j : ℤ) + 1) - 1 = k_fn (i'.succAbove p') + (j : ℤ) by
        ring, hdiff, div_eq_mul_inv]
      ring
    rw [hMat, Matrix.det_mul_column rowFac M₃, show M₃.det = (∏ j : Fin r', colFac j) * M₂.det from
      Matrix.det_mul_row colFac M₂]
    have hM₂ : M₂.det = ∏ p' : Fin r', ∏ q' ∈ Finset.Ioi p',
        ((jtBeta μ ((i'.succAbove p').cast hr'.symm) : ℝ) -
          (jtBeta μ ((i'.succAbove q').cast hr'.symm) : ℝ)) := by
      dsimp only [M₂]; exact det_descPochhammer_eval _
    have hpow : (∏ p' : Fin r', t ^ k_fn (i'.succAbove p')) * (∏ j : Fin r', colFac j) =
        t ^ (tailSum μ + jtDelta μ i) := by
      simp only [colFac]
      rw [prod_zpow₀ Finset.univ ht, prod_zpow₀ Finset.univ ht, ← zpow_add₀ ht,
        sum_rowLen_sub_idx μ hr' i', zpow_natCast]
    have hcoeff : M₂.det *
          (∏ p' : Fin r', ((jtBeta μ ((i'.succAbove p').cast hr'.symm)).factorial : ℝ))⁻¹ =
        jtCoeff μ i := by
      rw [hM₂, jtCoeff_eq_succAbove μ hr' i', div_eq_mul_inv]
    simp only [rowFac, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    calc (∏ p' : Fin r', t ^ k_fn (i'.succAbove p')) *
          (∏ p' : Fin r', ((jtBeta μ ((i'.succAbove p').cast hr'.symm)).factorial : ℝ))⁻¹ *
          ((∏ j : Fin r', colFac j) * M₂.det)
        = (M₂.det *
            (∏ p' : Fin r', ((jtBeta μ ((i'.succAbove p').cast hr'.symm)).factorial : ℝ))⁻¹) *
            ((∏ p' : Fin r', t ^ k_fn (i'.succAbove p')) * (∏ j : Fin r', colFac j)) := by ring
      _ = jtCoeff μ i * t ^ (tailSum μ + jtDelta μ i) := by rw [hcoeff, hpow]
  rw [hB0, hminor]
  change (-1 : ℝ) ^ (i' : ℕ) * truncExp ((firstRowLen μ : ℤ) - (jtDelta μ i : ℤ)) t *
      (jtCoeff μ i * t ^ (tailSum μ + jtDelta μ i)) =
    (-1 : ℝ) ^ (i : ℕ) * jtCoeff μ i * t ^ (tailSum μ + jtDelta μ i) *
      truncExp ((firstRowLen μ : ℤ) - (jtDelta μ i : ℤ)) t
  have hi_val : (i' : ℕ) = (i : ℕ) := rfl
  rw [hi_val]
  ring

/-- **Jacobi--Trudi Laplace expansion of `Φ_λ(1 + t)`** (`lem:Jacobu-Trudi`, part 2):
`Φ_μ(1 + t) = ∑_{i=0}^{r-1} (-1)^i c_i t^{d + δ_i} E_{ℓ - δ_i}(t)`. -/
theorem fixedPointTransform_eq_sum_jtCoeff {n : ℕ} (hn : 0 < n) (μ : n.Partition) (t : ℝ) :
    fixedPointTransform μ (1 + t) =
      ∑ i : Fin (rowCount μ),
        (-1 : ℝ) ^ (i : ℕ) * jtCoeff μ i * t ^ (tailSum μ + jtDelta μ i) *
          truncExp ((firstRowLen μ : ℤ) - (jtDelta μ i : ℤ)) t := by
  let P : Polynomial ℝ :=
    (Matrix.of fun i j : Fin (rowCount μ) ↦
      truncExpPoly (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det
  let Q : Polynomial ℝ :=
    ∑ i : Fin (rowCount μ),
      Polynomial.C ((-1 : ℝ) ^ (i : ℕ) * jtCoeff μ i) *
        Polynomial.X ^ (tailSum μ + jtDelta μ i) *
        truncExpPoly ((firstRowLen μ : ℤ) - (jtDelta μ i : ℤ))
  have hP_eval : ∀ x : ℝ, P.eval x = fixedPointTransform μ (1 + x) := fun x ↦ by
    rw [fixedPointTransform_eq_det_truncExp]
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hQ_eval : ∀ x : ℝ, Q.eval x =
      ∑ i : Fin (rowCount μ),
        (-1 : ℝ) ^ (i : ℕ) * jtCoeff μ i * x ^ (tailSum μ + jtDelta μ i) *
          truncExp ((firstRowLen μ : ℤ) - (jtDelta μ i : ℤ)) x := fun x ↦ by
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q ?_
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
      (fun (a b : ℕ) (h : (a : ℝ) + 1 = (b : ℝ) + 1) ↦ Nat.cast_injective (add_right_cancel h)))
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, hP_eval, hQ_eval]
    exact fixedPointTransform_eq_sum_jtCoeff_of_ne_zero hn μ (by positivity)
  rw [← hP_eval t, hPQ, hQ_eval t]

/-- Positivity of the Jacobi--Trudi coefficients `c_i > 0` (`lem:Jacobu-Trudi`, part 3). -/
theorem jtCoeff_pos {n : ℕ} (_hn : 0 < n) (μ : n.Partition) (i : Fin (rowCount μ)) :
    0 < jtCoeff μ i := by
  rw [jtCoeff_def]
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun p _ ↦ Finset.prod_pos fun q hq ↦ ?_
    split_ifs
    · exact sub_pos.mpr (Nat.cast_lt.mpr (strictAnti_jtBeta μ (Finset.mem_Ioi.mp hq)))
    · exact zero_lt_one
  · refine Finset.prod_pos fun p _ ↦ ?_
    split_ifs
    · exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    · exact zero_lt_one

/-- Formula for the leading coefficient: `c_0 = f^{\overline{μ}} / d!` (`lem:Jacobu-Trudi`,
part 4). -/
theorem jtCoeff_zero_eq {n : ℕ} (hn : 0 < n) (μ : n.Partition) :
    jtCoeff μ ⟨0, rowCount_pos hn μ⟩ =
      (standardCount (YoungDiagram.ofPartition (tailPartition μ)) : ℝ) /
        ((tailSum μ).factorial : ℝ) := by
  have hrpos := rowCount_pos hn μ
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
  have hrow_tail : (YoungDiagram.ofPartition (tailPartition μ)).colLen 0 = r' := by
    have hcol := colLen_zero_ofPartition_tailPartition hn μ
    have hr'' : (YoungDiagram.ofPartition μ).colLen 0 = r' + 1 := by simpa [rowCount_def] using hr'
    omega
  have hbeta_tail : ∀ p' : Fin r',
      (YoungDiagram.ofPartition (tailPartition μ)).betaNumber r' p' =
        jtBeta μ (((0 : Fin (r' + 1)).succAbove p').cast hr'.symm) := fun p' ↦ by
    rw [Fin.succAbove_zero, YoungDiagram.betaNumber_def, rowLen_ofPartition_tailPartition,
      jtBeta_eq]
    have hlt : (p' : ℕ) + 1 < rowCount μ := by rw [hr']; omega
    change (YoungDiagram.ofPartition μ).rowLen (p' + 1) + (r' - 1 - p') =
      (YoungDiagram.ofPartition μ).rowLen (p' + 1) + (rowCount μ - 1 - (p' + 1))
    omega
  have hhook := TauCeti.standardCount_mul_prod_factorial_betaNumber
    (YoungDiagram.ofPartition (tailPartition μ)) (r := r') (le_of_eq hrow_tail)
  rw [YoungDiagram.card_ofPartition] at hhook
  have hhookR : (standardCount (YoungDiagram.ofPartition (tailPartition μ)) : ℝ) *
      (∏ p' : Fin r',
        ((jtBeta μ (((0 : Fin (r' + 1)).succAbove p').cast hr'.symm)).factorial : ℝ)) =
      ((tailSum μ).factorial : ℝ) *
        ∏ p' : Fin r', ∏ q' ∈ Finset.Ioi p',
          ((jtBeta μ (((0 : Fin (r' + 1)).succAbove p').cast hr'.symm) : ℝ) -
            (jtBeta μ (((0 : Fin (r' + 1)).succAbove q').cast hr'.symm) : ℝ)) := by
    have hcast_prod := YoungDiagram.cast_prod_betaNumber_sub
      (YoungDiagram.ofPartition (tailPartition μ)) r'
    have hhookZ := congrArg (fun x : ℕ ↦ (x : ℝ)) hhook
    push_cast at hhookZ
    have hcastR := congrArg (fun x : ℤ ↦ (x : ℝ)) hcast_prod
    push_cast at hcastR
    have hden_eq : (∏ p' : Fin r',
          ((jtBeta μ (((0 : Fin (r' + 1)).succAbove p').cast hr'.symm)).factorial : ℝ)) =
        ∏ k ∈ Finset.range r',
          (((YoungDiagram.ofPartition (tailPartition μ)).betaNumber r' k).factorial : ℝ) := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun p' _ ↦ by rw [hbeta_tail p']
    have hnum_eq : (∏ p' : Fin r', ∏ q' ∈ Finset.Ioi p',
          ((jtBeta μ (((0 : Fin (r' + 1)).succAbove p').cast hr'.symm) : ℝ) -
            (jtBeta μ (((0 : Fin (r' + 1)).succAbove q').cast hr'.symm) : ℝ))) =
        ∏ k ∈ Finset.range r', ∏ l ∈ Finset.Ico (k + 1) r',
          (((YoungDiagram.ofPartition (tailPartition μ)).betaNumber r' k : ℝ) -
            ((YoungDiagram.ofPartition (tailPartition μ)).betaNumber r' l : ℝ)) := by
      rw [Finset.prod_range (fun k ↦ ∏ l ∈ Finset.Ico (k + 1) r',
        (((YoungDiagram.ofPartition (tailPartition μ)).betaNumber r' k : ℝ) -
          ((YoungDiagram.ofPartition (tailPartition μ)).betaNumber r' l : ℝ)))]
      refine Finset.prod_congr rfl fun p' _ ↦ ?_
      refine Finset.prod_bij (fun q' _ ↦ (q' : ℕ))
        (fun q' hq' ↦ Finset.mem_Ico.mpr ⟨Finset.mem_Ioi.mp hq', q'.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun l hl ↦ ⟨⟨l, (Finset.mem_Ico.mp hl).2⟩,
          Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (Finset.mem_Ico.mp hl).1), rfl⟩)
        fun q' _ ↦ by rw [hbeta_tail p', hbeta_tail q']
    rw [hden_eq, hnum_eq, hhookZ, hcastR]
  have hden_ne : (∏ p' : Fin r',
      ((jtBeta μ (((0 : Fin (r' + 1)).succAbove p').cast hr'.symm)).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_ne : ((tailSum μ).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change jtCoeff μ ((0 : Fin (r' + 1)).cast hr'.symm) = _
  rw [jtCoeff_eq_succAbove μ hr' 0, div_eq_div_iff hden_ne hfac_ne]
  linarith [hhookR]

end JacobiTrudiLaplace

end Papers.arxiv_2609_21645
