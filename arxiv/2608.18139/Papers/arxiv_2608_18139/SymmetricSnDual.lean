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
public import Papers.arxiv_2608_18139.SymmetricSnOperators
public import Papers.arxiv_2608_18139.TransferPrinciple

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Dual Symmetric Coordinates $u_k$, Cancellation, Existence, and Uniqueness

This module formalizes the dual symmetric coordinates from Section 3.1 and the combinatorial
cancellation identity from Section 5.2 of `arXiv:2608.18139`: the dual coordinate polynomials
$u_k(y)$, their symmetry, homogeneity, base change, explicit formula for $u_1$, triangularity,
combinatorial cancellation, and existence and uniqueness under $D_d u_k = \delta_{d, k}$.

## Main declarations

- `dualCoeff`, `dualSymmY`: dual symmetric coordinate polynomials $u_k$ and their coefficients.
- `dualSymmY_isSymmetric`, `isHomogeneous_dualSymmY`, `map_dualSymmY`, `dualSymmY_one`,
  `dualSymmY_triangular`: structural properties of $u_k$.
- `sn_dual_cancel_sum`: combinatorial cancellation identity.
- `mvPolynomial_eq_of_eval_injOn`: polynomial identity from agreement on injective tuples.
- `fact_I_symmDiffOpY_dualSymmY`, `fact_I_dualSymmY_unique_complex`, `fact_I_dualSymmY_unique`:
  duality $D_d u_k = \delta_{d, k}$ and uniqueness of $u_k$.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`):
  - Section 3.1 (`\label{fact:I}`): `dualSymmY`, `fact_I_symmDiffOpY_dualSymmY`,
    `fact_I_dualSymmY_unique`, `fact_I_dualSymmY_unique_complex`.
  - Section 5.2 (`\label{lem:cancel}`): `sn_dual_cancel_sum`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section DualCoordinates

/-- Dual coordinate coefficient
$(-1)^{l(\lambda)-1} \frac{(l(\lambda)-1)!}{\prod_{h=1}^k m_h(\lambda)!}$
for a partition $\lambda \vdash k$. -/
noncomputable def dualCoeff (k : ℕ) (R : Type*) [Field R] (lam : k.Partition) : R :=
  (-1 : R) ^ (lam.parts.card - 1) * (((lam.parts.card - 1).factorial : R) /
    ∏ h ∈ Finset.Icc 1 k, ((lam.parts.count h).factorial : R))

theorem dualCoeff_def (k : ℕ) (R : Type*) [Field R] (lam : k.Partition) :
    dualCoeff k R lam = (-1 : R) ^ (lam.parts.card - 1) * (((lam.parts.card - 1).factorial : R) /
      ∏ h ∈ Finset.Icc 1 k, ((lam.parts.count h).factorial : R)) := rfl

/-- The $k$-th dual symmetric coordinate polynomial
$u_k(y) = \sum_{\lambda \vdash k} (-1)^{l(\lambda)-1}
\frac{(l(\lambda)-1)!}{\prod_{h=1}^k m_h(\lambda)!} \tilde{e}_\lambda(y)$. -/
noncomputable def dualSymmY (n k : ℕ) (R : Type*) [Field R] : MvPolynomial (Fin n) R :=
  ∑ lam : k.Partition, dualCoeff k R lam • normEsymmPart n R lam

theorem dualSymmY_def (n k : ℕ) (R : Type*) [Field R] :
    dualSymmY n k R = ∑ lam : k.Partition, dualCoeff k R lam • normEsymmPart n R lam := rfl

/-- Symmetry of the normalized partition elementary symmetric polynomial $\tilde{e}_\lambda$. -/
theorem normEsymmPart_isSymmetric (n k : ℕ) (R : Type*) [Field R] (lam : k.Partition) :
    (normEsymmPart n R lam).IsSymmetric := by
  rw [normEsymmPart_def]
  exact Multiset.induction_on lam.parts (by simp [MvPolynomial.IsSymmetric.one]) fun a _ ih ↦ by
    rw [Multiset.map_cons, Multiset.prod_cons]; exact (normEsymm_isSymmetric n R a).mul ih

/-- Homogeneity of degree $k$ for $\tilde{e}_\lambda$ when $\lambda \vdash k$. -/
theorem isHomogeneous_normEsymmPart (n k : ℕ) (R : Type*) [Field R] (lam : k.Partition) :
    (normEsymmPart n R lam).IsHomogeneous k := by
  have hprod : ∀ m : Multiset ℕ, (m.map (normEsymm n R)).prod.IsHomogeneous m.sum := fun m ↦
    Multiset.induction_on m (by simp [MvPolynomial.isHomogeneous_one]) fun a _ ih ↦ by
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      exact (isHomogeneous_normEsymm n R a).mul ih
  simpa [normEsymmPart_def, lam.parts_sum] using hprod lam.parts

/-- Base change of $\tilde{e}_h$ along `algebraMap ℚ R`. -/
theorem map_normEsymm (n h : ℕ) (R : Type*) [Field R] [CharZero R] :
    MvPolynomial.map (algebraMap ℚ R) (normEsymm n ℚ h) = normEsymm n R h := by
  by_cases hh : h ≤ n
  · rw [normEsymm_of_le n ℚ hh, normEsymm_of_le n R hh, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_esymm]; simp
  · simp [normEsymm_of_gt n ℚ (Nat.lt_of_not_ge hh), normEsymm_of_gt n R (Nat.lt_of_not_ge hh)]

/-- Base change of $\tilde{e}_\lambda$ along `algebraMap ℚ R`. -/
theorem map_normEsymmPart (n k : ℕ) (R : Type*) [Field R] [CharZero R] (lam : k.Partition) :
    MvPolynomial.map (algebraMap ℚ R) (normEsymmPart n ℚ lam) = normEsymmPart n R lam := by
  rw [normEsymmPart_def, normEsymmPart_def, map_multiset_prod, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun h _ ↦ map_normEsymm n h R

/-- The dual coordinate polynomial $u_k$ is symmetric under coordinate permutations. -/
theorem dualSymmY_isSymmetric (n k : ℕ) (R : Type*) [Field R] : (dualSymmY n k R).IsSymmetric := by
  rw [dualSymmY_def]; intro e; rw [map_sum]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C,
    normEsymmPart_isSymmetric n k R lam e, ← MvPolynomial.smul_eq_C_mul]

/-- The dual coordinate polynomial $u_k$ is homogeneous of degree $k$. -/
theorem isHomogeneous_dualSymmY (n k : ℕ) (R : Type*) [Field R] :
    (dualSymmY n k R).IsHomogeneous k :=
  dualSymmY_def n k R ▸ MvPolynomial.IsHomogeneous.sum _ _ k fun lam _ ↦ by
    rw [MvPolynomial.smul_eq_C_mul]; exact (isHomogeneous_normEsymmPart n k R lam).C_mul _

/-- Base change of $u_k$ along `algebraMap ℚ R`. -/
theorem map_dualSymmY (n k : ℕ) (R : Type*) [Field R] [CharZero R] :
    MvPolynomial.map (algebraMap ℚ R) (dualSymmY n k ℚ) = dualSymmY n k R := by
  rw [dualSymmY_def, dualSymmY_def, map_sum]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_normEsymmPart,
    ← MvPolynomial.smul_eq_C_mul]
  congr 1; simp [dualCoeff]

private lemma dualCoeff_indiscrete {k : ℕ} (R : Type*) [Field R] (hk : 1 ≤ k) :
    dualCoeff k R (Nat.Partition.indiscrete k) = 1 := by
  classical
  have hp : ∏ h ∈ Finset.Icc 1 k, (({k} : Multiset ℕ).count h).factorial = 1 :=
    Finset.prod_eq_one fun h _ ↦ by by_cases heq : h = k <;> simp [heq]
  rw [dualCoeff_def, Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]
  norm_cast; simp [hp]

private lemma eq_indiscrete_of_mem {k : ℕ} (lam : k.Partition) (hk : k ∈ lam.parts) :
    lam = Nat.Partition.indiscrete k := by
  have hsum := congr_arg Multiset.sum (Multiset.cons_erase hk)
  rw [Multiset.sum_cons, lam.parts_sum] at hsum
  have her0 : lam.parts.erase k = 0 := Multiset.eq_zero_of_forall_notMem fun q hq ↦ by
    have := Multiset.le_sum_of_mem hq; have := lam.parts_pos (Multiset.mem_of_mem_erase hq); omega
  ext q; rw [← Multiset.cons_erase hk, her0,
    Nat.Partition.indiscrete_parts (Nat.pos_iff_ne_zero.mp (lam.parts_pos hk))]; simp

/-- Explicit formula $u_1 = (y_1 + \dots + y_n) / n$ when $1 \le n$. -/
theorem dualSymmY_one {n : ℕ} (R : Type*) [Field R] [CharZero R] (hn : 1 ≤ n) :
    dualSymmY n 1 R = ((n : R)⁻¹) • ∑ i : Fin n, MvPolynomial.X i := by
  rw [dualSymmY_def, Fintype.sum_unique, show (default : (1 : ℕ).Partition) =
      Nat.Partition.indiscrete 1 from Subsingleton.elim _ _, dualCoeff_indiscrete R le_rfl,
    one_smul, normEsymmPart_indiscrete n R le_rfl, normEsymm_of_le n R hn, MvPolynomial.esymm_one]
  congr 1; rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))]

/-- Triangularity: $u_k - \tilde{e}_k$ lies in the $R$-algebra generated by
$\tilde{e}_1, \dots, \tilde{e}_{k-1}$. -/
theorem dualSymmY_triangular (n k : ℕ) (R : Type*) [Field R] (hk : 1 ≤ k) :
    dualSymmY n k R - normEsymm n R k ∈
      Algebra.adjoin R (Set.range fun j : Fin (k - 1) ↦ normEsymm n R (j.1 + 1)) := by
  classical
  rw [dualSymmY_def, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ (Nat.Partition.indiscrete k)), dualCoeff_indiscrete R hk, one_smul,
    normEsymmPart_indiscrete n R hk, add_sub_cancel_left]
  refine Subalgebra.sum_mem _ fun lam hlam ↦ Subalgebra.smul_mem _
    (Subalgebra.multiset_prod_mem _ fun x hx ↦ ?_) _
  rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hp_pos := lam.parts_pos hp
  have hp_lt : p < k := lt_of_le_of_ne (lam.le_of_mem_parts hp) fun hpk ↦
    Finset.ne_of_mem_erase hlam (eq_indiscrete_of_mem lam (hpk ▸ hp))
  exact Algebra.subset_adjoin ⟨⟨p - 1, by omega⟩, by dsimp only; congr 1; omega⟩

end DualCoordinates

section Cancellation

private lemma partitionReplace_parts {k h d : ℕ} (lam : k.Partition) (hd : d ≤ h)
    (hh : h ∈ lam.parts) :
    (partitionReplace lam hd hh).parts =
      if h = d then lam.parts.erase h else (h - d) ::ₘ lam.parts.erase h := rfl

private lemma prod_Icc_cast_ne_zero {k : ℕ} (R : Type*) [Field R] [CharZero R] (m : Multiset ℕ) :
    (∏ g ∈ Finset.Icc 1 k, ((m.count g).factorial : R)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma prod_Icc_count_cons_factorial {k : ℕ} (a : ℕ) (R : Type*) [CommSemiring R]
    (ha : a ∈ Finset.Icc 1 k) (m : Multiset ℕ) :
    ∏ g ∈ Finset.Icc 1 k, (((a ::ₘ m).count g).factorial : R) =
      ((m.count a + 1 : ℕ) : R) * ∏ g ∈ Finset.Icc 1 k, ((m.count g).factorial : R) := by
  classical
  rw [← Finset.mul_prod_erase (Finset.Icc 1 k) _ ha,
    ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun g ↦ ((m.count g).factorial : R)) ha, ← mul_assoc]
  congr 1
  · rw [Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul]
  · exact Finset.prod_congr rfl fun g hg ↦ by
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hg)]

private def partitionAddPart {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (ρ : (k - d).Partition) : k.Partition where
  parts := d ::ₘ ρ.parts
  parts_pos {p} hp := (Multiset.mem_cons.mp hp).elim (fun h ↦ h ▸ hd) (fun hp' ↦ ρ.parts_pos hp')
  parts_sum := by rw [Multiset.sum_cons, ρ.parts_sum]; omega

private def partitionSwapPart {k d h : ℕ} (hdh : d < h) (hhk : h ≤ k)
    (ρ : (k - d).Partition) (hmem : h - d ∈ ρ.parts) : k.Partition where
  parts := h ::ₘ ρ.parts.erase (h - d)
  parts_pos {p} hp := (Multiset.mem_cons.mp hp).elim (fun e ↦ by omega)
    (fun hp' ↦ ρ.parts_pos (Multiset.mem_of_mem_erase hp'))
  parts_sum := by
    have := congr_arg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_cons, ρ.parts_sum] at this; rw [Multiset.sum_cons]; omega

private lemma cancel_term_eq_d {k d : ℕ} (R : Type*) [Field R] [CharZero R]
    (hd : 1 ≤ d) (hdk : d < k) (ρ : (k - d).Partition) :
    (∑ lam : k.Partition,
      if d ∈ lam.parts ∧ partitionReplace₀ lam d d = ρ then
        (lam.parts.count d : R) * dualCoeff k R lam else 0) =
      -(ρ.parts.card : R) * ((-1 : R) ^ (ρ.parts.card - 1) *
        (((ρ.parts.card - 1).factorial : R) /
          ∏ g ∈ Finset.Icc 1 k, ((ρ.parts.count g).factorial : R))) := by
  classical
  let lam_d := partitionAddPart hd hdk.le ρ
  have hlam : lam_d.parts = d ::ₘ ρ.parts := rfl
  have hmem : d ∈ lam_d.parts := Multiset.mem_cons_self d ρ.parts
  have hiff : ∀ lam : k.Partition,
      (d ∈ lam.parts ∧ partitionReplace₀ lam d d = ρ) ↔ lam = lam_d := fun lam ↦ by
    refine ⟨fun ⟨hm, hr⟩ ↦ ?_, fun h ↦ h ▸ ⟨hmem, ?_⟩⟩
    · rw [partitionReplace₀_of_mem lam le_rfl hm] at hr
      have hp := congrArg Nat.Partition.parts hr
      simp only [partitionReplace_parts, ↓reduceIte] at hp
      ext q; rw [← Multiset.cons_erase hm, hp, hlam]
    · rw [partitionReplace₀_of_mem lam_d le_rfl hmem]
      ext q; simp only [partitionReplace_parts, ↓reduceIte, hlam, Multiset.erase_cons_head]
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dualCoeff_def]
  have hpos : 1 ≤ ρ.parts.card := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp fun h0 ↦ by
    have hs := ρ.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega)
  have hpred : lam_d.parts.card - 1 = ρ.parts.card := by
    rw [hlam, Multiset.card_cons, Nat.add_sub_cancel]
  have hprod := prod_Icc_count_cons_factorial (k := k) d R
    (Finset.mem_Icc.mpr ⟨hd, hdk.le⟩) ρ.parts
  rw [← hlam] at hprod
  have hratio : ((lam_d.parts.count d : R) /
      ∏ g ∈ Finset.Icc 1 k, ((lam_d.parts.count g).factorial : R)) =
      1 / ∏ g ∈ Finset.Icc 1 k, ((ρ.parts.count g).factorial : R) := by
    rw [hprod, show lam_d.parts.count d = ρ.parts.count d + 1 by
      rw [hlam, Multiset.count_cons_self]]
    field_simp [prod_Icc_cast_ne_zero (k := k) R ρ.parts,
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) : ((ρ.parts.count d + 1 : ℕ) : R) ≠ 0)]
  have hfac : (ρ.parts.card.factorial : R) =
      (ρ.parts.card : R) * ((ρ.parts.card - 1).factorial : R) := by
    rw [← Nat.mul_factorial_pred (by omega : ρ.parts.card ≠ 0), Nat.cast_mul]
  have hpow : (-1 : R) ^ (lam_d.parts.card - 1) = -(-1 : R) ^ (ρ.parts.card - 1) := by
    conv_lhs => rw [hpred, ← Nat.sub_add_cancel hpos, pow_succ]
    ring
  have h1 : (lam_d.parts.count d : R) * ((-1 : R) ^ (lam_d.parts.card - 1) *
      (((lam_d.parts.card - 1).factorial : R) /
        ∏ g ∈ Finset.Icc 1 k, ((lam_d.parts.count g).factorial : R))) =
      -(ρ.parts.card : R) * ((-1 : R) ^ (ρ.parts.card - 1) *
        (((ρ.parts.card - 1).factorial : R) * ((lam_d.parts.count d : R) /
          ∏ g ∈ Finset.Icc 1 k, ((lam_d.parts.count g).factorial : R)))) := by
    rw [hpow, hpred, hfac]; ring
  rw [h1, hratio]; ring

private lemma cancel_term_eq_gt {k d h : ℕ} (R : Type*) [Field R] [CharZero R]
    (hd : 1 ≤ d) (hdh : d < h) (hhk : h ≤ k) (ρ : (k - d).Partition) :
    (∑ lam : k.Partition,
      if h ∈ lam.parts ∧ partitionReplace₀ lam h d = ρ then
        (lam.parts.count h : R) * dualCoeff k R lam else 0) =
      (ρ.parts.count (h - d) : R) * ((-1 : R) ^ (ρ.parts.card - 1) *
        (((ρ.parts.card - 1).factorial : R) /
          ∏ g ∈ Finset.Icc 1 k, ((ρ.parts.count g).factorial : R))) := by
  classical
  have hne_hd : h ≠ d := by omega
  by_cases hmem : h - d ∈ ρ.parts
  · let lam_h := partitionSwapPart hdh hhk ρ hmem
    let m₀ : Multiset ℕ := ρ.parts.erase (h - d)
    have hlam : lam_h.parts = h ::ₘ m₀ := rfl
    have hρ : ρ.parts = (h - d) ::ₘ m₀ := (Multiset.cons_erase hmem).symm
    have hm_h : h ∈ lam_h.parts := Multiset.mem_cons_self h _
    have hiff : ∀ lam : k.Partition,
        (h ∈ lam.parts ∧ partitionReplace₀ lam h d = ρ) ↔ lam = lam_h := fun lam ↦ by
      refine ⟨fun ⟨hh, hr⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨hm_h, ?_⟩⟩
      · rw [partitionReplace₀_of_mem lam hdh.le hh] at hr
        have hp := congrArg Nat.Partition.parts hr
        simp only [partitionReplace_parts, hne_hd, ↓reduceIte] at hp
        have her : lam.parts.erase h = m₀ := by
          simpa [Multiset.erase_cons_head] using congrArg (Multiset.erase · (h - d)) hp
        ext q; rw [← Multiset.cons_erase hh, her, hlam]
      · rw [partitionReplace₀_of_mem lam_h hdh.le hm_h]
        ext q; simp only [partitionReplace_parts, hne_hd, ↓reduceIte, hlam,
          Multiset.erase_cons_head, ← hρ]
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dualCoeff_def]
    have hcard : lam_h.parts.card = ρ.parts.card := by
      have hpos : 1 ≤ ρ.parts.card := Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hmem
      rw [hlam, Multiset.card_cons, Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]; omega
    have hpl := prod_Icc_count_cons_factorial (k := k) h R
      (Finset.mem_Icc.mpr ⟨by omega, hhk⟩) m₀
    have hpρ := prod_Icc_count_cons_factorial (k := k) (h - d) R
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) m₀
    rw [← hlam] at hpl; rw [← hρ] at hpρ
    have hratio : ((lam_h.parts.count h : R) /
        ∏ g ∈ Finset.Icc 1 k, ((lam_h.parts.count g).factorial : R)) =
        (ρ.parts.count (h - d) : R) /
          ∏ g ∈ Finset.Icc 1 k, ((ρ.parts.count g).factorial : R) := by
      rw [hpl, hpρ,
        show lam_h.parts.count h = m₀.count h + 1 by rw [hlam, Multiset.count_cons_self],
        show ρ.parts.count (h - d) = m₀.count (h - d) + 1 by rw [hρ, Multiset.count_cons_self]]
      field_simp [prod_Icc_cast_ne_zero (k := k) R m₀,
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) : ((m₀.count h + 1 : ℕ) : R) ≠ 0),
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) : ((m₀.count (h - d) + 1 : ℕ) : R) ≠ 0)]
    have h1 : (lam_h.parts.count h : R) * ((-1 : R) ^ (lam_h.parts.card - 1) *
        (((lam_h.parts.card - 1).factorial : R) /
          ∏ g ∈ Finset.Icc 1 k, ((lam_h.parts.count g).factorial : R))) =
        (-1 : R) ^ (ρ.parts.card - 1) * (((ρ.parts.card - 1).factorial : R) *
          ((lam_h.parts.count h : R) /
            ∏ g ∈ Finset.Icc 1 k, ((lam_h.parts.count g).factorial : R))) := by
      rw [hcard]; ring
    rw [h1, hratio]; ring
  · rw [Multiset.count_eq_zero.mpr hmem, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun lam _ ↦ ?_
    split_ifs with hc
    · exfalso; apply hmem
      have hp := congrArg Nat.Partition.parts (partitionReplace₀_of_mem lam hdh.le hc.1 ▸ hc.2)
      simp only [partitionReplace_parts, hne_hd, ↓reduceIte] at hp
      rw [← hp]; exact Multiset.mem_cons_self _ _
    · rfl

private lemma sum_Icc_count_eq_card {m : ℕ} (ρ : m.Partition) :
    ∑ g ∈ Finset.Icc 1 m, ρ.parts.count g = ρ.parts.card := by
  classical
  have hgen : ∀ s : Multiset ℕ, (∀ p ∈ s, p ∈ Finset.Icc 1 m) →
      ∑ g ∈ Finset.Icc 1 m, s.count g = s.card := fun s ↦
    Multiset.induction_on s (by simp) fun a s ih hs ↦ by
      have ha := hs a (Multiset.mem_cons_self a s)
      rw [← Finset.add_sum_erase (Finset.Icc 1 m) _ ha, Multiset.count_cons_self,
        Multiset.card_cons, ← ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp),
        ← Finset.add_sum_erase (Finset.Icc 1 m) s.count ha,
        Finset.sum_congr rfl fun g hg ↦ Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hg) s]
      omega
  exact hgen ρ.parts fun p hp ↦ Finset.mem_Icc.mpr ⟨ρ.parts_pos hp, ρ.le_of_mem_parts hp⟩

/-- Combinatorial cancellation identity: for $1 \le d < k$ and $\rho \vdash (k - d)$,
the sum of $m_h(\lambda) (-1)^{l(\lambda)-1} \frac{(l(\lambda)-1)!}{\prod_g m_g(\lambda)!}$
over all $d \le h \le k$ and $\lambda \vdash k$ with $h \in \lambda$ and
$\lambda - d\varepsilon_h = \rho$ vanishes. -/
theorem sn_dual_cancel_sum {k d : ℕ} (R : Type*) [Field R] [CharZero R]
    (hd : 1 ≤ d) (hdk : d < k) (ρ : (k - d).Partition) :
    ∑ h ∈ Finset.Icc d k, ∑ lam : k.Partition,
      (if h ∈ lam.parts ∧ partitionReplace₀ lam h d = ρ then
        (lam.parts.count h : R) * dualCoeff k R lam else 0) = 0 := by
  let C : R := (-1 : R) ^ (ρ.parts.card - 1) * (((ρ.parts.card - 1).factorial : R) /
    ∏ g ∈ Finset.Icc 1 k, ((ρ.parts.count g).factorial : R))
  have hsplit : Finset.Icc d k = insert d (Finset.Icc (d + 1) k) := by
    ext h; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), cancel_term_eq_d R hd hdk ρ]
  have hgt : ∑ h ∈ Finset.Icc (d + 1) k, ∑ lam : k.Partition,
      (if h ∈ lam.parts ∧ partitionReplace₀ lam h d = ρ then
        (lam.parts.count h : R) * dualCoeff k R lam else 0) =
      ∑ h ∈ Finset.Icc (d + 1) k, (ρ.parts.count (h - d) : R) * C :=
    Finset.sum_congr rfl fun h hh ↦ cancel_term_eq_gt R hd
      (by have := (Finset.mem_Icc.mp hh).1; omega) (Finset.mem_Icc.mp hh).2 ρ
  have hbij : ∑ h ∈ Finset.Icc (d + 1) k, (ρ.parts.count (h - d) : R) =
      ∑ g ∈ Finset.Icc 1 (k - d), (ρ.parts.count g : R) :=
    Finset.sum_bij (fun h _ ↦ h - d) (fun h hh ↦ by simp only [Finset.mem_Icc] at hh ⊢; omega)
      (fun h₁ hh₁ h₂ hh₂ _ ↦ by simp only [Finset.mem_Icc] at hh₁ hh₂; omega)
      (fun g hg ↦ ⟨g + d, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hg).1; omega,
        by have := (Finset.mem_Icc.mp hg).2; omega⟩, by omega⟩)
      fun _ _ ↦ rfl
  rw [hgt, ← Finset.sum_mul, hbij, ← Nat.cast_sum, sum_Icc_count_eq_card ρ]
  change -(ρ.parts.card : R) * C + (ρ.parts.card : R) * C = 0; ring

end Cancellation

section FactI

/-- Two multivariate polynomials over a characteristic-zero field that agree on all injective
tuples $\mathbb{N}_n \to R$ are equal as polynomials. -/
theorem mvPolynomial_eq_of_eval_injOn {n : ℕ} {R : Type*} [Field R] [CharZero R]
    {p q : MvPolynomial (Fin n) R}
    (h : ∀ y : Fin n → R, Function.Injective y → MvPolynomial.eval y p = MvPolynomial.eval y q) :
    p = q := by
  classical
  let F := Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 < x.2)
  let disc : MvPolynomial (Fin n) R := ∏ x ∈ F, (MvPolynomial.X x.1 - MvPolynomial.X x.2)
  have hdisc_ne : disc ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval fun i : Fin n ↦ (i.1 : R)) h0
    simp only [disc, map_prod, map_sub, MvPolynomial.eval_X, map_zero,
      Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨⟨i, j⟩, hij, hd⟩
    exact Nat.ne_of_lt (Finset.mem_filter.mp hij).2 (Nat.cast_injective (sub_eq_zero.mp hd))
  by_contra hpq
  have hex : ∃ y : Fin n → R, MvPolynomial.eval y ((p - q) * disc) ≠ 0 := by
    have hinf : Infinite R := Infinite.of_injective Nat.cast Nat.cast_injective
    by_contra hall; push Not at hall
    exact mul_ne_zero (sub_ne_zero.mpr hpq) hdisc_ne (@MvPolynomial.funext R _ _ hinf (Fin n)
      ((p - q) * disc) 0 fun y ↦ by rw [hall y, map_zero])
  rcases hex with ⟨y, hy⟩
  rw [map_mul, map_sub] at hy
  refine left_ne_zero_of_mul hy (sub_eq_zero.mpr (h y fun i j hij ↦ ?_))
  by_contra hne; apply right_ne_zero_of_mul hy; rw [map_prod]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
      (by simp [hij])
  · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩)
      (by simp [hij])

private lemma symmDiffOpY_smul {n d : ℕ} (c : ℂ) (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    symmDiffOpY d (fun z ↦ c * f z) y = c * symmDiffOpY d f y := by
  simp only [symmDiffOpY_def, diffOpY_def, partialDeriv_smul, mul_div_assoc,
    ← Finset.mul_sum, mul_left_comm]

private lemma symmDiffOpY_eval_sum {n d : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    symmDiffOpY d (fun z ↦ MvPolynomial.eval z (∑ a ∈ s, f a)) y =
      ∑ a ∈ s, symmDiffOpY d (fun z ↦ MvPolynomial.eval z (f a)) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [symmDiffOpY_def, diffOpY_def, partialDeriv_const]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [symmDiffOpY_def, diffOpY_def]
    simp_rw [partialDeriv_eval, map_add, add_div, Finset.sum_add_distrib, mul_add]

private lemma symmDiffOpY_eval_sub {n d : ℕ} (f g : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    symmDiffOpY d (fun z ↦ MvPolynomial.eval z (f - g)) y =
      symmDiffOpY d (fun z ↦ MvPolynomial.eval z f) y -
        symmDiffOpY d (fun z ↦ MvPolynomial.eval z g) y := by
  simp only [symmDiffOpY_def, diffOpY_def]
  simp_rw [partialDeriv_eval, map_sub, sub_div, Finset.sum_sub_distrib, mul_sub]

private lemma normEsymmPart_eq_one_of_eq_zero {n m : ℕ} (R : Type*) [Field R] (hm : m = 0)
    (mu : m.Partition) : normEsymmPart n R mu = 1 := by
  subst hm; exact normEsymmPart_zero n R mu

/-- Duality relation for $u_k$: for $1 \le k \le n$, $1 \le d$, and injective
$y \in \mathbb{C}^n$, $D_d u_k(y) = \delta_{d, k}$. -/
theorem fact_I_symmDiffOpY_dualSymmY {n k d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d)
    {y : Fin n → ℂ} (hy : Function.Injective y) :
    symmDiffOpY d (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) y =
      if d = k then 1 else 0 := by
  classical
  have hlin : symmDiffOpY d (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) y =
      ∑ lam : k.Partition, dualCoeff k ℂ lam *
        symmDiffOpY d (fun z ↦ MvPolynomial.eval z (normEsymmPart n ℂ lam)) y := by
    rw [dualSymmY_def, symmDiffOpY_eval_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [show (fun z ↦ MvPolynomial.eval z (dualCoeff k ℂ lam • normEsymmPart n ℂ lam)) =
      fun z ↦ dualCoeff k ℂ lam * MvPolynomial.eval z (normEsymmPart n ℂ lam) from
        funext fun z ↦ by simp [MvPolynomial.smul_eq_C_mul], symmDiffOpY_smul]
  rw [hlin]
  simp_rw [fun lam : k.Partition ↦ fact_H_symmDiffOpY_normEsymmPart hd lam
    (fun _ hp ↦ (lam.le_of_mem_parts hp).trans hkn) hy]
  rcases lt_trichotomy d k with hdk | heq | hkd
  · simp only [Nat.ne_of_lt hdk, ↓reduceIte]
    have hsplit : (∑ lam : k.Partition, dualCoeff k ℂ lam *
          ∑ h ∈ Finset.Icc d k, (lam.parts.count h : ℂ) *
            MvPolynomial.eval y (normEsymmPart n ℂ (partitionReplace₀ lam h d))) =
        ∑ ρ : (k - d).Partition,
          (∑ h ∈ Finset.Icc d k, ∑ lam : k.Partition,
            if h ∈ lam.parts ∧ partitionReplace₀ lam h d = ρ then
              (lam.parts.count h : ℂ) * dualCoeff k ℂ lam else 0) *
            MvPolynomial.eval y (normEsymmPart n ℂ ρ) := by
      symm; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (k - d).Partition))]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hmem : h ∈ lam.parts
      · simp only [hmem, true_and, ite_mul, zero_mul, eq_comm, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]; ring
      · simp [hmem]
    rw [hsplit]
    exact Finset.sum_eq_zero fun ρ _ ↦ by rw [sn_dual_cancel_sum ℂ hd hdk ρ, zero_mul]
  · subst heq; simp only [↓reduceIte]
    rw [Finset.sum_eq_single (Nat.Partition.indiscrete d)]
    · have hcnt : (Nat.Partition.indiscrete d).parts.count d = 1 := by
        simp [Nat.Partition.indiscrete_parts (by omega : d ≠ 0)]
      rw [Finset.Icc_self, Finset.sum_singleton, hcnt, Nat.cast_one, one_mul,
        dualCoeff_indiscrete ℂ hk, normEsymmPart_eq_one_of_eq_zero ℂ (Nat.sub_self d),
        map_one, mul_one]
    · intro lam _ hne; simp only [Finset.Icc_self, Finset.sum_singleton]
      exact by simp [Multiset.count_eq_zero.mpr fun hm ↦ hne (eq_indiscrete_of_mem lam hm)]
    · intro hmiss; exact absurd (Finset.mem_univ (Nat.Partition.indiscrete d)) hmiss
  · simp [Nat.ne_of_gt hkd, Finset.Icc_eq_empty (not_le.mpr hkd)]

private noncomputable def normEsymmScale (n k : ℕ) (lam : k.Partition) : ℂ :=
  (lam.parts.map fun h ↦ (((n - h).factorial : ℂ) / (n.factorial : ℂ))).prod

private lemma normEsymmPart_eq_scale_esymmPart {n k : ℕ} (hkn : k ≤ n) (lam : k.Partition) :
    normEsymmPart n ℂ lam = normEsymmScale n k lam • MvPolynomial.esymmPart (Fin n) ℂ lam := by
  have hgen : ∀ m : Multiset ℕ, (∀ h ∈ m, h ≤ n) → (m.map (normEsymm n ℂ)).prod =
      (m.map fun h ↦ (((n - h).factorial : ℂ) / (n.factorial : ℂ))).prod •
        (m.map (MvPolynomial.esymm (Fin n) ℂ)).prod := fun m ↦
    Multiset.induction_on m (fun _ ↦ by simp) fun a m ih hm ↦ by
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons,
        normEsymm_of_le n ℂ (hm a (Multiset.mem_cons_self a m)),
        ih fun h hh ↦ hm h (Multiset.mem_cons_of_mem hh)]
      simp only [MvPolynomial.smul_eq_C_mul, map_mul]; ring
  rw [normEsymmPart_def, normEsymmScale, MvPolynomial.esymmPart]
  exact hgen lam.parts fun h hh ↦ (lam.le_of_mem_parts hh).trans hkn

private lemma normEsymmPart_scale_ne_zero {n k : ℕ} (lam : k.Partition) :
    normEsymmScale n k lam ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ by
  rcases Multiset.mem_map.mp h0 with ⟨h, _, hdiv⟩
  exact absurd hdiv (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

private def partitionEquivLE {n k : ℕ} (hkn : k ≤ n) : k.Partition ≃ PartitionLE n k :=
  ⟨fun lam ↦ ⟨lam, fun _ hp ↦ (lam.le_of_mem_parts hp).trans hkn⟩, Subtype.val, fun _ ↦ rfl,
    fun _ ↦ rfl⟩

private lemma sum_partitionLE_eq {n k : ℕ} (hkn : k ≤ n) (d : k.Partition → ℂ) :
    ∑ mu : PartitionLE n k,
        (d mu.1 * normEsymmScale n k mu.1) • MvPolynomial.esymmPart (Fin n) ℂ mu.1 =
      ∑ lam : k.Partition, d lam • normEsymmPart n ℂ lam := by
  rw [← (partitionEquivLE hkn).sum_comp]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
  change (d lam * normEsymmScale n k lam) • MvPolynomial.esymmPart (Fin n) ℂ lam = _
  rw [normEsymmPart_eq_scale_esymmPart hkn lam, smul_smul]

private lemma normEsymmPart_linearIndependent {n k : ℕ} (hkn : k ≤ n) :
    LinearIndependent ℂ (fun lam : k.Partition ↦ normEsymmPart n ℂ lam) := by
  rw [Fintype.linearIndependent_iff]; intro c hc lam
  have hsub : ∑ mu : PartitionLE n k,
      (c mu.1 * normEsymmScale n k mu.1) • esymmPart_basis n k ℂ mu = 0 := by
    apply Subtype.ext; apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, esymmPart_basis_apply,
      ZeroMemClass.coe_zero]
    rw [sum_partitionLE_eq hkn c, hc]
  exact eq_zero_of_ne_zero_of_mul_right_eq_zero (normEsymmPart_scale_ne_zero lam)
    (Fintype.linearIndependent_iff.mp (esymmPart_basis n k ℂ).linearIndependent _ hsub
      (partitionEquivLE hkn lam))

private lemma exists_normEsymmPart_coords {n k : ℕ} (hkn : k ≤ n) {q : MvPolynomial (Fin n) ℂ}
    (hq_symm : q.IsSymmetric) (hq_hom : q.IsHomogeneous k) :
    ∃ c : k.Partition → ℂ, q = ∑ lam : k.Partition, c lam • normEsymmPart n ℂ lam := by
  let q_elem : esymmPartHomogeneousSubmodule n k ℂ :=
    ⟨⟨q, hq_symm⟩, (mem_esymmPartHomogeneousSubmodule_iff _).mpr hq_hom⟩
  let c₀ := (esymmPart_basis n k ℂ).repr q_elem
  refine ⟨fun lam ↦ c₀ (partitionEquivLE hkn lam) / normEsymmScale n k lam, ?_⟩
  have hv := congrArg (fun x : esymmPartHomogeneousSubmodule n k ℂ ↦ x.1.1)
    ((esymmPart_basis n k ℂ).sum_repr q_elem)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, esymmPart_basis_apply] at hv
  change ∑ mu : PartitionLE n k, c₀ mu • MvPolynomial.esymmPart (Fin n) ℂ mu.1 = q at hv
  rw [← hv, ← sum_partitionLE_eq hkn]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [show partitionEquivLE hkn mu.1 = mu from Subtype.ext rfl,
    div_mul_cancel₀ _ (normEsymmPart_scale_ne_zero mu.1)]

private def maxPart {k : ℕ} (lam : k.Partition) : ℕ := lam.parts.toFinset.sup id

private lemma le_maxPart {k : ℕ} {lam : k.Partition} {p : ℕ} (hp : p ∈ lam.parts) :
    p ≤ maxPart lam := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hp)

private lemma maxPart_mem {k : ℕ} (hk : 1 ≤ k) (lam : k.Partition) : maxPart lam ∈ lam.parts := by
  have hne : lam.parts.toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hs := lam.parts_sum; rw [Multiset.toFinset_eq_empty.mp hemp, Multiset.sum_zero] at hs
    omega
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup lam.parts.toFinset hne id
  rw [maxPart, hsup]; exact Multiset.mem_toFinset.mp hm

/-- Uniqueness of $u_k$ over $\mathbb{C}$: a homogeneous symmetric polynomial
$p \in \mathbb{C}[y]^{S_n}$ of degree $k$ ($1 \le k \le n$) satisfying $D_d p = \delta_{d, k}$ for
$1 \le d \le n$ equals $u_k$. -/
theorem fact_I_dualSymmY_unique_complex {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {p : MvPolynomial (Fin n) ℂ} (hp_symm : p.IsSymmetric) (hp_hom : p.IsHomogeneous k)
    (hp_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ y : Fin n → ℂ, Function.Injective y →
      symmDiffOpY d (fun z ↦ MvPolynomial.eval z p) y = if d = k then 1 else 0) :
    p = dualSymmY n k ℂ := by
  classical
  let q : MvPolynomial (Fin n) ℂ := p - dualSymmY n k ℂ
  have hq_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ y : Fin n → ℂ, Function.Injective y →
      symmDiffOpY d (fun z ↦ MvPolynomial.eval z q) y = 0 := fun d hd hdn y hy ↦ by
    rw [symmDiffOpY_eval_sub, hp_diff d hd hdn y hy,
      fact_I_symmDiffOpY_dualSymmY hk hkn hd hy, sub_self]
  obtain ⟨c, hq_expand⟩ := exists_normEsymmPart_coords hkn (q := q)
    (hp_symm.sub (dualSymmY_isSymmetric n k ℂ)) (hp_hom.sub (isHomogeneous_dualSymmY n k ℂ))
  have hc_step : ∀ d : ℕ, 1 ≤ d → d ≤ k →
      (∀ lam : k.Partition, d < maxPart lam → c lam = 0) →
      ∀ lam : k.Partition, maxPart lam = d → c lam = 0 := by
    intro d hd hdk hgt lam hlam
    have hpoly : ∑ mu : k.Partition with maxPart mu = d,
        (c mu * (mu.parts.count d : ℂ)) • normEsymmPart n ℂ (partitionReplace₀ mu d d) = 0 := by
      refine mvPolynomial_eq_of_eval_injOn fun y hy ↦ ?_
      rw [map_zero, map_sum]
      have hzero := hq_diff d hd (hdk.trans hkn) y hy
      rw [hq_expand, symmDiffOpY_eval_sum] at hzero
      have hza : ∀ mu : k.Partition, ∀ h : ℕ, maxPart mu < h → (mu.parts.count h : ℂ) *
          MvPolynomial.eval y (normEsymmPart n ℂ (partitionReplace₀ mu h d)) = 0 := fun mu h _ ↦ by
        have hnot : h ∉ mu.parts := fun hm ↦ by have := le_maxPart hm; omega
        simp [Multiset.count_eq_zero.mpr hnot]
      have hterm : ∀ mu : k.Partition,
          symmDiffOpY d (fun z ↦ MvPolynomial.eval z (c mu • normEsymmPart n ℂ mu)) y =
            if maxPart mu = d then MvPolynomial.eval y ((c mu * (mu.parts.count d : ℂ)) •
              normEsymmPart n ℂ (partitionReplace₀ mu d d)) else 0 := fun mu ↦ by
        rw [show (fun z ↦ MvPolynomial.eval z (c mu • normEsymmPart n ℂ mu)) =
            fun z ↦ c mu * MvPolynomial.eval z (normEsymmPart n ℂ mu) from
              funext fun z ↦ by simp [MvPolynomial.smul_eq_C_mul],
          symmDiffOpY_smul, fact_H_symmDiffOpY_normEsymmPart hd mu
            (fun _ hr ↦ (mu.le_of_mem_parts hr).trans hkn) hy]
        rcases lt_trichotomy (maxPart mu) d with hlt | heq | hbig
        · rw [Finset.sum_eq_zero fun h hh ↦ hza mu h (by have := (Finset.mem_Icc.mp hh).1; omega)]
          simp [Nat.ne_of_lt hlt]
        · rw [Finset.sum_eq_single d]
          · simp [heq, MvPolynomial.smul_eq_C_mul, mul_assoc]
          · intro h hh _; exact hza mu h (by have := (Finset.mem_Icc.mp hh).1; omega)
          · intro hmiss; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hdk⟩) hmiss
        · simp [Nat.ne_of_gt hbig, hgt mu hbig]
      simp_rw [hterm] at hzero; rwa [Finset.sum_filter]
    let S := Finset.univ.filter (fun mu : k.Partition ↦ maxPart mu = d)
    have hinj : Function.Injective (fun mu : {mu : k.Partition // mu ∈ S} ↦
        partitionReplace₀ mu.1 d d) := fun mu₁ mu₂ heq ↦ by
      dsimp only at heq
      have hm₁ : d ∈ mu₁.1.parts := (Finset.mem_filter.mp mu₁.2).2 ▸ maxPart_mem hk mu₁.1
      have hm₂ : d ∈ mu₂.1.parts := (Finset.mem_filter.mp mu₂.2).2 ▸ maxPart_mem hk mu₂.1
      rw [partitionReplace₀_of_mem mu₁.1 le_rfl hm₁,
        partitionReplace₀_of_mem mu₂.1 le_rfl hm₂] at heq
      have hp := congrArg Nat.Partition.parts heq
      simp only [partitionReplace_parts, ↓reduceIte] at hp
      apply Subtype.ext; ext r; rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hp]
    have hc_eq := Fintype.linearIndependent_iff.mp ((normEsymmPart_linearIndependent (n := n)
      (k := k - d) ((Nat.sub_le k d).trans hkn)).comp _ hinj)
      (fun mu : {mu : k.Partition // mu ∈ S} ↦ c mu.1 * (mu.1.parts.count d : ℂ))
      ((Finset.sum_coe_sort S _).trans hpoly)
      ⟨lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩⟩
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      (Multiset.count_pos.mpr (hlam ▸ maxPart_mem hk lam)))) hc_eq
  have hc_zero : ∀ m : ℕ, ∀ lam : k.Partition, k - maxPart lam = m → c lam = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro lam hm; subst hm
      exact hc_step (maxPart lam) (lam.parts_pos (maxPart_mem hk lam))
        (lam.le_of_mem_parts (maxPart_mem hk lam)) (fun mu hbig ↦ by
          have := mu.le_of_mem_parts (maxPart_mem hk mu)
          exact ih (k - maxPart mu) (by omega) mu rfl) lam rfl
  exact sub_eq_zero.mp (hq_expand.trans (Finset.sum_eq_zero fun lam _ ↦ by
    rw [hc_zero (k - maxPart lam) lam rfl, zero_smul]))

/-- Uniqueness of $u_k$ over $\mathbb{Q}$: a homogeneous symmetric polynomial
$p \in \mathbb{Q}[y]^{S_n}$ of degree $k$ ($1 \le k \le n$) satisfying $D_d p = \delta_{d, k}$ for
$1 \le d \le n$ equals $u_k$. -/
theorem fact_I_dualSymmY_unique {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {p : MvPolynomial (Fin n) ℚ} (hp_symm : p.IsSymmetric) (hp_hom : p.IsHomogeneous k)
    (hp_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ y : Fin n → ℂ, Function.Injective y →
      symmDiffOpY d (fun z ↦ MvPolynomial.eval z (MvPolynomial.map (algebraMap ℚ ℂ) p)) y =
        if d = k then 1 else 0) :
    p = dualSymmY n k ℚ :=
  MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    ((fact_I_dualSymmY_unique_complex hk hkn (hp_symm.map (algebraMap ℚ ℂ))
      (hp_hom.map (algebraMap ℚ ℂ)) hp_diff).trans (map_dualSymmY n k ℂ).symm)

end FactI

end Papers.arxiv_2608_18139

end
