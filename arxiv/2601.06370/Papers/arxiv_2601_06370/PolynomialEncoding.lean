module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hogancamp, Reuben Demirdjian, Daniel
   Gunlycke, "A Linear Combination of Unitaries Decomposition for the Laplace Operator",
   arXiv:2601.06370 (v1), https://arxiv.org/abs/2601.06370. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06370.GateOperators
public import Papers.arxiv_2601_06370.LaplacianOperators
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial Grid Encoding and Recursive LCU Decomposition

Formalization of Appendix C and Section 8.2 polynomial encoding from Hogancamp, Demirdjian, and
Gunlycke (`arXiv:2601.06370v1`):
- Linear grid encoding `M_poly_X_eq` (Eq. `basic_mx`) and rescaled operator `JMat`,
- Recursive polynomial LCU coefficients `polyRecCoeff` (Eq. `rr_px`), power expansion
  `JMat_pow_eq` (Eq. `KP_exp_2`), and general LCU `M_poly_lcu` (Eq. `MP_final`),
- Combinatorial term-count bound `sum_choose_le_exp_bound` (Eq. `bound_on_poly`),
- Explicit cubic coefficients and formula `M_poly_cubic_eq` (Eqs. `exp_c1`–`final_cub_poly`).
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups

/-! ### 1. Linear Grid Encoding $M(x)$ and Operator $J$ -/

/-- Single-site coefficient $c_{j+1} = -\frac{2^n}{2^n + 1} 2^{-(j+1)}$ (Eq. `basic_px_2`). -/
noncomputable def polySiteCoeff (n j : ℕ) : ℝ :=
  -((2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1)) * (2 : ℝ)⁻¹ ^ (j + 1)

theorem polySiteCoeff_def (n j : ℕ) :
    polySiteCoeff n j = -((2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1)) * (2 : ℝ)⁻¹ ^ (j + 1) := by rfl

private lemma sum_two_pow_bit (n : ℕ) {i : ℕ} (hi : i < 2 ^ n) :
    ∑ j : Fin n, 2 ^ (n - 1 - j.1) * ((i / 2 ^ (n - 1 - j.1)) % 2) = i := by
  induction n generalizing i with
  | zero => simp only [pow_zero] at hi; simp [show i = 0 by omega]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Nat.div_one, Fin.val_castSucc]
    have hdiv : i / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hi)
    have hrest : (∑ j : Fin k, 2 ^ (k - j.1) * ((i / 2 ^ (k - j.1)) % 2)) = 2 * (i / 2) := by
      rw [← ih hdiv, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k - j.1 = (k - 1 - j.1) + 1 by omega, pow_succ', Nat.div_div_eq_div_mul,
        mul_comm 2 (2 ^ (k - 1 - j.1)), ← Nat.div_div_eq_div_mul]; ring
    rw [hrest]; exact Nat.div_add_mod i 2

private lemma sum_two_pow_rev (n : ℕ) :
    ∑ j : Fin n, (2 : ℝ) ^ (n - 1 - j.1) = (2 : ℝ) ^ n - 1 := by
  rw [Fintype.sum_equiv Fin.revPerm _ (fun j : Fin n ↦ (2 : ℝ) ^ j.1) fun j ↦ by
    have := j.isLt; simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega]
  induction n with | zero => simp | succ k ih => simp [Fin.sum_univ_castSucc, ih, pow_succ]; ring

/-- Exact linear grid Pauli-$Z$ expansion $M(x) = \frac{1}{2}(I^{\otimes n} - \frac{2^n}{2^n+1}
\sum_{j=1}^n 2^{-j} Z_j)$ (Eq. `basic_mx`). -/
theorem M_poly_X_eq (n : ℕ) :
    M_poly n Polynomial.X =
      (1 / 2 : ℂ) • (pauliI n + ∑ j : Fin n, (polySiteCoeff n j.1 : ℂ) • pauliZSite n j) := by
  ext a b; rw [M_poly_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, pauliI_apply,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp only [ite_true, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul,
      pauliZSite_apply]
    have hterm : ∀ j : Fin n, (polySiteCoeff n j.1 : ℂ) *
        (-1 : ℂ) ^ (if (a.1 / 2 ^ (n - 1 - j.1)) % 2 = 1 then 1 else 0) =
        Complex.ofReal (-(((2 : ℝ) ^ (n - 1 - j.1)) / ((2 : ℝ) ^ n + 1)) *
          (1 - 2 * (((a.1 / 2 ^ (n - 1 - j.1)) % 2 : ℕ) : ℝ))) := fun j ↦ by
      have hpow : (2 : ℝ) ^ n / (2 : ℝ) ^ (j.1 + 1) = (2 : ℝ) ^ (n - 1 - j.1) := by
        have hj : j.1 + 1 ≤ n := j.isLt
        rw [div_eq_iff (by positivity), ← pow_add, show n - 1 - j.1 + (j.1 + 1) = n by omega]
      have hbit : ((-1 : ℂ) ^ (if (a.1 / 2 ^ (n - 1 - j.1)) % 2 = 1 then 1 else 0)) =
          Complex.ofReal (1 - 2 * (((a.1 / 2 ^ (n - 1 - j.1)) % 2 : ℕ) : ℝ)) := by
        rcases Nat.mod_two_eq_zero_or_one (a.1 / 2 ^ (n - 1 - j.1)) with h | h <;>
          simp [h]; norm_num
      rw [hbit, ← Complex.ofReal_mul]; congr 1; rw [polySiteCoeff_def, inv_pow, ← hpow]
      have h2n : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
      have h2j : (2 : ℝ) ^ (j.1 + 1) ≠ 0 := by positivity
      field_simp
    have hdiag : (∑ j : Fin n, (polySiteCoeff n j.1 : ℂ) *
        (-1 : ℂ) ^ (if (a.1 / 2 ^ (n - 1 - j.1)) % 2 = 1 then 1 else 0)) =
        Complex.ofReal (2 * ((a.1 + 1 : ℕ) : ℝ) * hDir n - 1) := by
      simp_rw [hterm, ← Complex.ofReal_sum]; congr 1
      have hsum_nat := congrArg (Nat.cast (R :=
        ℝ)) (sum_two_pow_bit n a.isLt); push_cast at hsum_nat
      have hsep : (∑ j : Fin n, -((2 : ℝ) ^ (n - 1 - j.1) / ((2 : ℝ) ^ n + 1)) *
            (1 - 2 * (((a.1 / 2 ^ (n - 1 - j.1)) % 2 : ℕ) : ℝ))) =
          (-(∑ j : Fin n, (2 : ℝ) ^ (n - 1 - j.1)) + 2 * ∑ j : Fin n,
            (2 : ℝ) ^ (n - 1 - j.1) *
              (((a.1 / 2 ^ (n - 1 - j.1)) % 2 : ℕ) : ℝ)) / ((2 : ℝ) ^ n + 1) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hsep, sum_two_pow_rev, hsum_nat, hDir_def]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
      field_simp; push_cast; ring
    rw [hdiag]; push_cast; ring
  · rw [ite_eq_right hab, ite_eq_right hab, zero_add, Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.smul_apply, pauliZSite_apply, ite_eq_right hab, smul_zero], mul_zero]

/-- Rescaled linear grid matrix $J = 2 M(x)$ (Eq. `basic_px_2`). -/
noncomputable def JMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (2 : ℂ) • M_poly n Polynomial.X

theorem JMat_def (n : ℕ) : JMat n = (2 : ℂ) • M_poly n Polynomial.X := by rfl

/-- Pauli-$Z$ expansion $J = I^{\otimes n} + \sum_{j=1}^n c_j Z_j$ (Eq. `basic_px_2`). -/
theorem JMat_eq (n : ℕ) :
    JMat n = pauliI n + ∑ j : Fin n, (polySiteCoeff n j.1 : ℂ) • pauliZSite n j := by
  rw [JMat_def, M_poly_X_eq, smul_smul]; norm_num

/-! ### 2. Subset Products, Recursive Relation, and General Polynomial LCU -/

/-- Multi-index scalar product $c_\alpha = \prod_{j \in \alpha} c_j$ (Eq. `Z_alpha_coeffs`). -/
noncomputable def polySubsetCoeff (n : ℕ) (α : Finset (Fin n)) : ℝ :=
  ∏ j ∈ α, polySiteCoeff n j.1

theorem polySubsetCoeff_def (n : ℕ) (α : Finset (Fin n)) :
    polySubsetCoeff n α = ∏ j ∈ α, polySiteCoeff n j.1 := by rfl

@[simp] theorem polySubsetCoeff_empty (n : ℕ) : polySubsetCoeff n ∅ = 1 := by
  simp [polySubsetCoeff_def]

@[simp] theorem polySubsetCoeff_singleton (n : ℕ) (j : Fin n) :
    polySubsetCoeff n {j} = polySiteCoeff n j.1 := by simp [polySubsetCoeff_def]

theorem polySubsetCoeff_insert {n : ℕ} {l : Fin n} {α : Finset (Fin n)} (hl : l ∉ α) :
    polySubsetCoeff n (insert l α) = polySiteCoeff n l.1 * polySubsetCoeff n α := by
  simp [polySubsetCoeff_def, hl]

theorem polySubsetCoeff_erase {n : ℕ} {l : Fin n} {α : Finset (Fin n)} (hl : l ∈ α) :
    polySiteCoeff n l.1 * polySubsetCoeff n (α.erase l) = polySubsetCoeff n α :=
  Finset.mul_prod_erase α (fun j : Fin n ↦ polySiteCoeff n j.1) hl

/-- Multi-index Pauli-$Z$ product $Z_\alpha = \prod_{j \in \alpha} Z_j$ (Eq. `Z_alpha_coeffs`). -/
def pauliZSubset (n : ℕ) (α : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  α.noncommProd (pauliZSite n) fun _ _ _ _ _ ↦ pauliZSite_comm n _ _

theorem pauliZSubset_def (n : ℕ) (α : Finset (Fin n)) :
    pauliZSubset n α = α.noncommProd (pauliZSite n) (fun _ _ _ _ _ ↦ pauliZSite_comm n _ _) := by
  rfl

@[simp] theorem pauliZSubset_empty (n : ℕ) : pauliZSubset n ∅ = 1 := by
  rw [pauliZSubset_def]; exact Finset.noncommProd_empty _ _

@[simp] theorem pauliZSubset_singleton (n : ℕ) (j : Fin n) :
    pauliZSubset n {j} = pauliZSite n j := by
  rw [pauliZSubset_def]; exact Finset.noncommProd_singleton _ _

theorem pauliZSubset_mem_unitaryGroup (n : ℕ) (α : Finset (Fin n)) :
    pauliZSubset n α ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [pauliZSubset_def]
  exact Submonoid.noncommProd_mem (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) α (pauliZSite n) _
    fun j _ ↦ pauliZSite_mem_unitaryGroup n j

theorem pauliZSite_mul_pauliZSubset_of_notMem {n : ℕ} {l : Fin n} {α : Finset (Fin n)}
    (hl : l ∉ α) : pauliZSite n l * pauliZSubset n α = pauliZSubset n (insert l α) := by
  rw [pauliZSubset_def, pauliZSubset_def]
  exact (Finset.noncommProd_insert_of_notMem α l (pauliZSite n) _ hl).symm

theorem pauliZSite_mul_pauliZSubset_of_mem {n : ℕ} {l : Fin n} {α : Finset (Fin n)} (hl : l ∈ α) :
    pauliZSite n l * pauliZSubset n α = pauliZSubset n (α.erase l) := by
  rw [pauliZSubset_def, pauliZSubset_def]
  have he := Finset.noncommProd_erase_mul α hl (pauliZSite n)
    (fun _ _ _ _ _ ↦ pauliZSite_comm n _ _)
  have hc := Finset.noncommProd_commute (α.erase l) (pauliZSite n)
    (fun _ _ _ _ _ ↦ pauliZSite_comm n _ _) (pauliZSite n l) fun x _ ↦ pauliZSite_comm n l x
  rw [← he, ← mul_assoc, hc.eq, mul_assoc, pauliZSite_mul_self, mul_one]

/-- Recursive polynomial LCU coefficients $c_\alpha(p)$ (Eq. `rr_px`). -/
noncomputable def polyRecCoeff (n : ℕ) : ℕ → Finset (Fin n) → ℝ
  | 0, α => if α = ∅ then 1 else 0
  | p + 1, α =>
    if p + 1 < α.card then 0
    else if α.card = p + 1 then ((p + 1).factorial : ℝ)
    else polyRecCoeff n p α + ∑ l ∈ α, polyRecCoeff n p (α.erase l) +
      ∑ l ∈ αᶜ, polySiteCoeff n l.1 ^ 2 * polyRecCoeff n p (insert l α)

theorem polyRecCoeff_zero (n : ℕ) (α : Finset (Fin n)) :
    polyRecCoeff n 0 α = if α = ∅ then 1 else 0 := by rfl

theorem polyRecCoeff_succ (n p : ℕ) (α : Finset (Fin n)) :
    polyRecCoeff n (p + 1) α =
      if p + 1 < α.card then 0
      else if α.card = p + 1 then ((p + 1).factorial : ℝ)
      else polyRecCoeff n p α + ∑ l ∈ α, polyRecCoeff n p (α.erase l) +
        ∑ l ∈ αᶜ, polySiteCoeff n l.1 ^ 2 * polyRecCoeff n p (insert l α) := by rfl

theorem polyRecCoeff_eq_zero_of_lt {n p : ℕ} {α : Finset (Fin n)} (h : p < α.card) :
    polyRecCoeff n p α = 0 := by
  cases p with
  | zero =>
    by_cases h0 : α = ∅
    · subst h0; simp at h
    · simp [polyRecCoeff_zero, h0]
  | succ k => rw [polyRecCoeff_succ, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

theorem polyRecCoeff_eq_factorial {n p : ℕ} {α : Finset (Fin n)} (h : α.card = p) :
    polyRecCoeff n p α = (p.factorial : ℝ) := by
  cases p with
  | zero => rw [polyRecCoeff_zero, Finset.card_eq_zero.mp h]; simp
  | succ k => rw [polyRecCoeff_succ, ite_eq_right_iff.mpr (fun h' ↦ by omega),
      ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

theorem polyRecCoeff_succ_eq (n p : ℕ) (α : Finset (Fin n)) :
    polyRecCoeff n (p + 1) α =
      polyRecCoeff n p α + ∑ l ∈ α, polyRecCoeff n p (α.erase l) +
        ∑ l ∈ αᶜ, polySiteCoeff n l.1 ^ 2 * polyRecCoeff n p (insert l α) := by
  by_cases hlt : p + 1 < α.card
  · rw [polyRecCoeff_eq_zero_of_lt hlt, polyRecCoeff_eq_zero_of_lt (by omega),
      Finset.sum_eq_zero (fun l hl ↦
        polyRecCoeff_eq_zero_of_lt (by rw [Finset.card_erase_of_mem hl]; omega)),
      Finset.sum_eq_zero (fun l hl ↦ by
        rw [polyRecCoeff_eq_zero_of_lt (by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hl)]; omega), mul_zero])]; ring
  · by_cases heq : α.card = p + 1
    · rw [polyRecCoeff_eq_factorial heq, polyRecCoeff_eq_zero_of_lt (by omega),
        Finset.sum_congr rfl (fun l hl ↦ polyRecCoeff_eq_factorial
          (by rw [Finset.card_erase_of_mem hl, heq]; omega)),
        Finset.sum_const, heq, nsmul_eq_mul,
        Finset.sum_eq_zero (fun l hl ↦ by
          rw [polyRecCoeff_eq_zero_of_lt (by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hl)]; omega), mul_zero]),
        Nat.factorial_succ]; push_cast; ring
    · rw [polyRecCoeff_succ, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlt),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' heq)]

/-- Inductive matrix power expansion for $J^p$ (Eq. `KP_exp_2`). -/
theorem JMat_pow_eq (n p : ℕ) :
    JMat n ^ p =
      ∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ p),
        ((polyRecCoeff n p α * polySubsetCoeff n α : ℝ) : ℂ) • pauliZSubset n α := by
  induction p with
  | zero =>
    have hf : Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ 0) = {∅} := by
      ext s; simp [Finset.card_eq_zero]
    rw [pow_zero, hf, Finset.sum_singleton, polyRecCoeff_zero]; simp [pauliZSubset_empty]
  | succ p ih =>
    have huniv : ∀ k, (∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ k),
          ((polyRecCoeff n k α * polySubsetCoeff n α : ℝ) : ℂ) • pauliZSubset n α) =
        ∑ α : Finset (Fin n),
          ((polyRecCoeff n k α * polySubsetCoeff n α : ℝ) : ℂ) • pauliZSubset n α := fun k ↦ by
      have hz : (∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ ¬s.card ≤ k),
          ((polyRecCoeff n k α * polySubsetCoeff n α : ℝ) : ℂ) • pauliZSubset n α) = 0 :=
        Finset.sum_eq_zero fun α hα ↦ by
          rw [polyRecCoeff_eq_zero_of_lt (not_le.mp (Finset.mem_filter.mp hα).2), zero_mul,
            Complex.ofReal_zero, zero_smul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin n) ↦ s.card ≤ k),
        hz, add_zero]
    rw [pow_succ', ih, huniv p, huniv (p + 1), JMat_eq, Matrix.add_mul, pauliI_def, one_mul,
      Finset.sum_mul]
    have hmul_sum : ∀ l : Fin n, ((polySiteCoeff n l.1 : ℂ) • pauliZSite n l) *
        ∑ β : Finset (Fin n),
          ((polyRecCoeff n p β * polySubsetCoeff n β : ℝ) : ℂ) • pauliZSubset n β =
        (∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ l ∈ s),
          ((polyRecCoeff n p (α.erase l) * polySubsetCoeff n α : ℝ) : ℂ) • pauliZSubset n α) +
        (∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ l ∉ s),
          ((polySiteCoeff n l.1 ^ 2 * polyRecCoeff n p (insert l α) *
            polySubsetCoeff n α : ℝ) : ℂ) • pauliZSubset n α) := fun l ↦ by
      rw [Matrix.mul_sum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun s : Finset (Fin n) ↦ l ∉ s)]
      congr 1
      · refine Finset.sum_bij' (fun β _ ↦ insert l β) (fun α _ ↦ α.erase l) (fun _ _ ↦ by simp)
          (fun _ _ ↦ by simp) (fun _ hβ ↦ Finset.erase_insert (Finset.mem_filter.mp hβ).2)
          (fun _ hα ↦ Finset.insert_erase (Finset.mem_filter.mp hα).2) fun β hβ ↦ ?_
        have hl := (Finset.mem_filter.mp hβ).2
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZSite_mul_pauliZSubset_of_notMem hl,
          polySubsetCoeff_insert hl, Finset.erase_insert hl]; congr 1; push_cast; ring
      · refine Finset.sum_bij' (fun β _ ↦ β.erase l) (fun α _ ↦ insert l α) (fun _ _ ↦ by simp)
          (fun _ _ ↦ by simp)
          (fun _ hβ ↦ Finset.insert_erase (by simpa using (Finset.mem_filter.mp hβ).2))
          (fun _ hα ↦ Finset.erase_insert (Finset.mem_filter.mp hα).2) fun β hβ ↦ ?_
        have hl : l ∈ β := by simpa using (Finset.mem_filter.mp hβ).2
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZSite_mul_pauliZSubset_of_mem hl,
          ← polySubsetCoeff_erase hl, Finset.insert_erase hl]; congr 1; push_cast; ring
    simp_rw [hmul_sum, Finset.sum_add_distrib, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l α ↦ if l ∉ α then _ else 0),
      ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      show Finset.univ.filter (fun l : Fin n ↦ l ∉ α) = αᶜ by ext l; simp, ← Finset.sum_smul]
    rw [← add_smul, ← add_smul]; congr 1; rw [polyRecCoeff_succ_eq]
    push_cast; simp only [Finset.sum_mul, add_mul]

private lemma M_poly_eq_sum (n : ℕ) (p : Polynomial ℝ) :
    M_poly n p = ∑ j ∈ Finset.range (p.natDegree + 1),
      ((p.coeff j / 2 ^ j : ℝ) : ℂ) • JMat n ^ j := by
  have hdiag : ∀ k : ℕ, ∀ a b : Fin (2 ^ n), (M_poly n Polynomial.X ^ k) a b =
      if a = b then ((((a.1 + 1 : ℕ) : ℝ) * hDir n : ℝ) : ℂ) ^ k else 0 := fun k a b ↦ by
    induction k generalizing b with | zero => simp [Matrix.one_apply] | succ m ihm =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single b]
      · rw [ihm b, M_poly_apply, Polynomial.eval_X]; by_cases hab : a = b <;> simp [hab, pow_succ]
      · intro c _ hcb; rw [M_poly_apply, ite_eq_right hcb, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  ext a b; rw [M_poly_apply, Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, p.eval_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, JMat_def, smul_pow, Matrix.smul_apply, smul_eq_mul,
      hdiag j a a, ite_eq_left rfl]
    have h2 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num); push_cast; field_simp
  · rw [ite_eq_right hab]; exact (Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, JMat_def, smul_pow, Matrix.smul_apply, smul_eq_mul,
        hdiag j a b, ite_eq_right hab, mul_zero, mul_zero]).symm

/-- Polynomial LCU decomposition summed up to any degree bound $d \ge \deg p$. -/
theorem M_poly_lcu_of_le (n : ℕ) (p : Polynomial ℝ) {d : ℕ} (hd : p.natDegree ≤ d) :
    M_poly n p =
      ∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ d),
        ((∑ j ∈ Finset.Icc α.card d, p.coeff j * polyRecCoeff n j α / 2 ^ j) *
          polySubsetCoeff n α : ℂ) • pauliZSubset n α := by
  have hsub : (∑ j ∈ Finset.range (p.natDegree + 1), ((p.coeff j / 2 ^ j : ℝ) : ℂ) • JMat n ^ j) =
      ∑ j ∈ Finset.range (d + 1), ((p.coeff j / 2 ^ j : ℝ) : ℂ) • JMat n ^ j :=
    Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1)) fun j _ hnj ↦ by
      rw [Finset.mem_range, not_lt] at hnj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div,
        Complex.ofReal_zero, zero_smul]
  rw [M_poly_eq_sum, hsub]
  have hext : ∀ j ∈ Finset.range (d + 1),
      ((p.coeff j / 2 ^ j : ℝ) : ℂ) • JMat n ^ j =
      ∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ d),
        ((p.coeff j * polyRecCoeff n j α / 2 ^ j * polySubsetCoeff n α : ℝ) : ℂ) •
          pauliZSubset n α := fun j hj ↦ by
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [JMat_pow_eq, Finset.smul_sum, Finset.sum_subset (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.trans hj_le⟩)]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [smul_smul]; congr 1; push_cast; ring
    · intro α _ hnα; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnα
      rw [polyRecCoeff_eq_zero_of_lt hnα, zero_mul, Complex.ofReal_zero, zero_smul, smul_zero]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_le : α.card ≤ d := (Finset.mem_filter.mp hα).2
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Finset.sum_mul]; congr 2
  refine (Finset.sum_subset (fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega) fun j hj hnj ↦ ?_).symm
  rw [Finset.mem_range] at hj; rw [Finset.mem_Icc, not_and_or, not_le] at hnj
  rw [polyRecCoeff_eq_zero_of_lt (hnj.resolve_right (by omega)), mul_zero, zero_div, zero_mul]

/-- General polynomial LCU decomposition for $M(p(x))$ (Eq. `MP_final`). -/
theorem M_poly_lcu (n : ℕ) (p : Polynomial ℝ) :
    M_poly n p =
      ∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ p.natDegree),
        ((∑ j ∈ Finset.Icc α.card p.natDegree,
            p.coeff j * polyRecCoeff n j α / 2 ^ j) * polySubsetCoeff n α : ℂ) •
          pauliZSubset n α :=
  M_poly_lcu_of_le n p le_rfl

/-! ### 3. Combinatorial Term-Count Bound (`bound_on_poly`) -/

/-- Cardinality of $\{ \alpha \subseteq \mathrm{Fin}\, n \mid |\alpha| \le k \}$. -/
theorem card_filter_card_le (n k : ℕ) :
    (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ k)).card =
      ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
  have heq : Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ k) =
      (Finset.range (k + 1)).biUnion fun j ↦ Finset.powersetCard j Finset.univ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨s.card, by omega, rfl⟩, fun ⟨j, hj, hcard⟩ ↦ by omega⟩
  rw [heq, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · exact fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rw [Finset.mem_powersetCard] at h1 h2; exact hij (h1.2.symm.trans h2.2)

/-- Exponential upper bound $\sum_{j=0}^k \binom{n}{j} \le (ne / k)^k$ (Eq. `bound_on_poly`). -/
theorem sum_choose_le_exp_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1), (Nat.choose n j : ℝ) ≤ (n * Real.exp 1 / k) ^ k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (k : ℝ) / n
  have hx0 : 0 < x := div_pos hk0 hn0
  have hx1 : x ≤ 1 := (div_le_one hn0).mpr (Nat.cast_le.mpr hkn)
  have hmul : x ^ k * ∑ j ∈ Finset.range (k + 1), (Nat.choose n j : ℝ) ≤ (Real.exp 1) ^ k := by
    rw [Finset.mul_sum]
    have h1 : (∑ j ∈ Finset.range (k + 1), x ^ k * (Nat.choose n j : ℝ)) ≤
        ∑ j ∈ Finset.range (k + 1), x ^ j * (Nat.choose n j : ℝ) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hx0.le hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Nat.cast_nonneg _)
    have h2 : (∑ j ∈ Finset.range (k + 1), x ^ j * (Nat.choose n j : ℝ)) ≤
        ∑ j ∈ Finset.range (n + 1), x ^ j * (Nat.choose n j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkn 1))
        fun j _ _ ↦ by positivity
    have hbin : (∑ j ∈ Finset.range (n + 1), x ^ j * (Nat.choose n j : ℝ)) = (x + 1) ^ n := by
      rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hexp : (x + 1) ^ n ≤ (Real.exp x) ^ n :=
      pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) n
    rw [← Real.exp_nat_mul, show (n : ℝ) * x = (k : ℝ) * 1 by dsimp [x]; field_simp,
      Real.exp_nat_mul] at hexp
    exact h1.trans (h2.trans (hbin ▸ hexp))
  calc ∑ j ∈ Finset.range (k + 1), (Nat.choose n j : ℝ)
      ≤ (Real.exp 1) ^ k / x ^ k := (le_div_iff₀' (pow_pos hx0 k)).mpr hmul
    _ = (n * Real.exp 1 / k) ^ k := by
      dsimp [x]; rw [div_pow, div_div_eq_mul_div, div_pow,
        mul_comm ((Real.exp 1) ^ k) ((n : ℝ) ^ k)]; ring

/-! ### 4. Appendix C Explicit Cubic Formulas (`exp_c1`–`final_cub_poly`) -/

theorem polyRecCoeff_one_empty (n : ℕ) : polyRecCoeff n 1 ∅ = 1 := by
  rw [polyRecCoeff_succ_eq]; simp [polyRecCoeff_zero]

theorem polyRecCoeff_one_singleton (n : ℕ) (i : Fin n) : polyRecCoeff n 1 {i} = 1 := by
  simpa using polyRecCoeff_eq_factorial (n := n) (Finset.card_singleton i)

theorem sum_polySiteCoeff_sq (n : ℕ) :
    ∑ l : Fin n, polySiteCoeff n l.1 ^ 2 = ((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1)) := by
  have hgeom : ∑ l : Fin n, (1 / 4 : ℝ) ^ (l.1 + 1) = (1 - (1 / 4 : ℝ) ^ n) / 3 := by
    induction n with | zero => simp | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih]; ring
  have hterm : ∀ l : Fin n, polySiteCoeff n l.1 ^ 2 =
      ((2 : ℝ) ^ (2 * n) / ((2 : ℝ) ^ n + 1) ^ 2) * (1 / 4 : ℝ) ^ (l.1 + 1) := fun l ↦ by
    rw [polySiteCoeff_def, mul_pow, neg_sq, div_pow, ← pow_mul, mul_comm n 2]
    congr 1; rw [← pow_mul, mul_comm (l.1 + 1) 2, pow_mul]; norm_num
  simp_rw [hterm, ← Finset.mul_sum, hgeom]
  have hmul4 : (2 : ℝ) ^ (2 * n) * (1 / 4 : ℝ) ^ n = 1 := by rw [pow_mul, ← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  calc ((2 : ℝ) ^ (2 * n) / ((2 : ℝ) ^ n + 1) ^ 2) * ((1 - (1 / 4 : ℝ) ^ n) / 3)
      = ((2 : ℝ) ^ (2 * n) - (2 : ℝ) ^ (2 * n) * (1 / 4 : ℝ) ^ n) /
          (3 * ((2 : ℝ) ^ n + 1) ^ 2) := by field_simp
    _ = (((2 : ℝ) ^ n) ^ 2 - 1) / (3 * ((2 : ℝ) ^ n + 1) ^ 2) := by
        rw [hmul4, show (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
    _ = ((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1)) := by field_simp; ring

theorem polyRecCoeff_two_empty (n : ℕ) :
    polyRecCoeff n 2 ∅ = 1 + ((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1)) := by
  rw [polyRecCoeff_succ_eq, polyRecCoeff_one_empty]
  simp only [Finset.sum_empty, add_zero, Finset.compl_empty]
  have hins : ∀ l : Fin n, insert l (∅ : Finset (Fin n)) = {l} := fun _ ↦ rfl
  simp_rw [hins, polyRecCoeff_one_singleton, mul_one, sum_polySiteCoeff_sq]

theorem polyRecCoeff_two_singleton (n : ℕ) (i : Fin n) : polyRecCoeff n 2 {i} = 2 := by
  rw [polyRecCoeff_succ_eq, polyRecCoeff_one_singleton]
  simp only [Finset.sum_singleton, Finset.erase_singleton, polyRecCoeff_one_empty]
  rw [Finset.sum_eq_zero (fun l hl ↦ by
    rw [polyRecCoeff_eq_zero_of_lt (by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hl)]; simp), mul_zero]),
    add_zero]; norm_num

theorem polyRecCoeff_two_pair (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    polyRecCoeff n 2 {i, j} = 2 := by
  simpa using polyRecCoeff_eq_factorial (n := n) (Finset.card_pair hij)

theorem polyRecCoeff_three_empty (n : ℕ) :
    polyRecCoeff n 3 ∅ = 1 + ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) := by
  rw [polyRecCoeff_succ_eq, polyRecCoeff_two_empty]
  simp only [Finset.sum_empty, add_zero, Finset.compl_empty]
  have hins : ∀ l : Fin n, insert l (∅ : Finset (Fin n)) = {l} := fun _ ↦ rfl
  simp_rw [hins, polyRecCoeff_two_singleton, mul_comm _ (2 : ℝ), ← Finset.mul_sum,
    sum_polySiteCoeff_sq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  field_simp; ring

theorem polyRecCoeff_three_singleton (n : ℕ) (i : Fin n) :
    polyRecCoeff n 3 {i} =
      2 * ((2 : ℝ) ^ (n + 1) + 1) / ((2 : ℝ) ^ n + 1) -
        (2 : ℝ) ^ (2 * n - 2 * (i.1 + 1) + 1) / ((2 : ℝ) ^ n + 1) ^ 2 := by
  rw [polyRecCoeff_succ_eq, polyRecCoeff_two_singleton]
  simp only [Finset.sum_singleton, Finset.erase_singleton, polyRecCoeff_two_empty]
  have hcompl : ∑ l ∈ ({i} : Finset (Fin n))ᶜ,
      polySiteCoeff n l.1 ^ 2 * polyRecCoeff n 2 (insert l {i}) =
      2 * (∑ l : Fin n, polySiteCoeff n l.1 ^ 2 - polySiteCoeff n i.1 ^ 2) := by
    have h1 : ∀ l ∈ ({i} : Finset (Fin n))ᶜ,
        polySiteCoeff n l.1 ^ 2 * polyRecCoeff n 2 (insert l {i}) = 2 * polySiteCoeff n l.1 ^ 2 :=
      fun l hl ↦ by rw [show insert l {i} = ({l, i} : Finset (Fin n)) from rfl,
        polyRecCoeff_two_pair n (by simpa using Finset.mem_compl.mp hl), mul_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; congr 1; rw [eq_sub_iff_add_eq]
    have hs := Finset.add_sum_erase Finset.univ (fun l ↦ polySiteCoeff n l.1 ^ 2)
      (Finset.mem_univ i)
    rwa [show Finset.univ.erase i = ({i} : Finset (Fin n))ᶜ by ext x; simp, add_comm] at hs
  rw [hcompl, sum_polySiteCoeff_sq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (2 * (i.1 + 1)) := by positivity
  have hci : 2 * polySiteCoeff n i.1 ^ 2 =
      (2 : ℝ) ^ (2 * n - 2 * (i.1 + 1) + 1) / ((2 : ℝ) ^ n + 1) ^ 2 := by
    have hi : 2 * (i.1 + 1) ≤ 2 * n := by have := i.isLt; omega
    have hpow2 : (2 : ℝ) ^ (2 * n - 2 * (i.1 + 1) + 1) * (2 : ℝ) ^ (2 * (i.1 + 1)) =
        2 * (2 : ℝ) ^ (2 * n) := by
      rw [← pow_add, show 2 * n - 2 * (i.1 + 1) + 1 + 2 * (i.1 + 1) = 2 * n + 1 by omega, pow_succ']
    rw [polySiteCoeff_def, mul_pow, neg_sq, div_pow, ← pow_mul, mul_comm n 2, ← pow_mul,
      mul_comm (i.1 + 1) 2, inv_pow, eq_div_iff (pow_pos hpos 2).ne']
    calc 2 * ((2 : ℝ) ^ (2 * n) / ((2 : ℝ) ^ n + 1) ^ 2 * ((2 : ℝ) ^ (2 * (i.1 + 1)))⁻¹) *
            ((2 : ℝ) ^ n + 1) ^ 2
        = 2 * (2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ (2 * (i.1 + 1)) := by field_simp
      _ = (2 : ℝ) ^ (2 * n - 2 * (i.1 + 1) + 1) := by rw [div_eq_iff h2pow.ne', hpow2]
  rw [show 2 + (1 + ((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1))) +
      2 * (((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1)) - polySiteCoeff n i.1 ^ 2) =
      (2 + (1 + ((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1))) +
        2 * (((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1)))) - 2 * polySiteCoeff n i.1 ^ 2 by ring,
    hci]; congr 1; rw [pow_succ']; field_simp; ring

theorem polyRecCoeff_three_pair (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    polyRecCoeff n 3 {i, j} = 6 := by
  rw [polyRecCoeff_succ_eq, polyRecCoeff_two_pair n hij, Finset.sum_pair hij,
    Finset.erase_insert (by simp [hij]), Finset.pair_comm,
    Finset.erase_insert (by simp [hij.symm]), polyRecCoeff_two_singleton,
    polyRecCoeff_two_singleton, Finset.sum_eq_zero (fun l hl ↦ by
      rw [polyRecCoeff_eq_zero_of_lt (by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hl),
          Finset.card_pair hij.symm]; omega), mul_zero])]; norm_num

theorem polyRecCoeff_three_triple (n : ℕ) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) : polyRecCoeff n 3 {i, j, l} = 6 := by
  rw [polyRecCoeff_eq_factorial (by
    rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl])]; norm_num

private lemma sum_filter_le_three (n : ℕ)
    (f : Finset (Fin n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ 3), f α =
      f ∅ + ∑ i : Fin n, f {i} +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f {i, j} +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j < l), f {i, j, l} := by
  have h2 : ∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 2), f α =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f {i, j} := by
    let S2 := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
    rw [show Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 2) =
        S2.image fun p ↦ ({p.1, p.2} : Finset (Fin n)) by
      ext α; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists]
      refine ⟨fun h ↦ ?_, fun ⟨a, b, hab, heq⟩ ↦ heq ▸ Finset.card_pair hab.ne⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
      rcases lt_or_gt_of_ne hab with h1 | h1
      · exact ⟨a, b, h1, rfl⟩
      · exact ⟨b, a, h1, (Finset.pair_comm a b).symm⟩,
      Finset.sum_image (fun ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq heq ↦ by
        have hp' : p1 < p2 := (Finset.mem_filter.mp hp).2
        have hq' : q1 < q2 := (Finset.mem_filter.mp hq).2
        have h' := Finset.ext_iff.mp heq
        have hp1 : p1 = q1 ∨ p1 = q2 := by simpa using (h' p1).mp (by simp)
        have hp2 : p2 = q1 ∨ p2 = q2 := by simpa using (h' p2).mp (by simp)
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · rw [h1, h2] at hp'; exact absurd hp' (lt_irrefl _)
        · subst h1 h2; rfl
        · rw [h1, h2] at hp'; exact absurd (hp'.trans hq') (lt_irrefl _)
        · rw [h1, h2] at hp'; exact absurd hp' (lt_irrefl _))]
    simp_rw [S2, Finset.sum_filter, Fintype.sum_prod_type]
  have h3 : ∑ α ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 3), f α =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j < l), f {i, j, l} := by
    let S3 := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      fun p ↦ p.1 < p.2.1 ∧ p.2.1 < p.2.2
    rw [show Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 3) =
        S3.image fun p ↦ ({p.1, p.2.1, p.2.2} : Finset (Fin n)) by
      ext α; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists]
      refine ⟨fun h ↦ ?_, fun ⟨a, b, c, ⟨hab, hbc⟩, heq⟩ ↦ heq ▸ by
        rw [Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
          Finset.card_pair hbc.ne]⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
      rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a, b, c, ⟨h1, h3⟩, rfl⟩
      · exact ⟨a, c, b, ⟨h2, h3⟩, by ext x; simp; tauto⟩
      · exact absurd (h1.trans h3) h2.asymm
      · exact ⟨c, a, b, ⟨h2, h1⟩, by ext x; simp; tauto⟩
      · exact ⟨b, a, c, ⟨h1, h2⟩, by ext x; simp; tauto⟩
      · exact absurd (h2.trans h3) h1.asymm
      · exact ⟨b, c, a, ⟨h3, h2⟩, by ext x; simp; tauto⟩
      · exact ⟨c, b, a, ⟨h3, h1⟩, by ext x; simp; tauto⟩,
      Finset.sum_image (fun ⟨p1, p2, p3⟩ hp ⟨q1, q2, q3⟩ hq heq ↦ by
        have hp' : p1 < p2 ∧ p2 < p3 := (Finset.mem_filter.mp hp).2
        have hq' : q1 < q2 ∧ q2 < q3 := (Finset.mem_filter.mp hq).2
        have h := Finset.ext_iff.mp heq
        have hp1 : p1 = q1 ∨ p1 = q2 ∨ p1 = q3 := by simpa using (h p1).mp (by simp)
        have hp2 : p2 = q1 ∨ p2 = q2 ∨ p2 = q3 := by simpa using (h p2).mp (by simp)
        have hp3 : p3 = q1 ∨ p3 = q2 ∨ p3 = q3 := by simpa using (h p3).mp (by simp)
        have hq1 : q1 = p1 ∨ q1 = p2 ∨ q1 = p3 := by simpa using (h q1).mpr (by simp)
        have hq3 : q3 = p1 ∨ q3 = p2 ∨ q3 = p3 := by simpa using (h q3).mpr (by simp)
        have ha : p1 = q1 := le_antisymm
          (by
            rcases hq1 with h' | h' | h'
            · exact h'.symm.le
            · rw [h']; exact hp'.1.le
            · rw [h']; exact (hp'.1.trans hp'.2).le)
          (by
            rcases hp1 with h' | h' | h'
            · exact h'.symm.le
            · rw [h']; exact hq'.1.le
            · rw [h']; exact (hq'.1.trans hq'.2).le)
        have hc : p3 = q3 := le_antisymm
          (by
            rcases hp3 with h' | h' | h'
            · rw [h']; exact (hq'.1.trans hq'.2).le
            · rw [h']; exact hq'.2.le
            · exact h'.le)
          (by
            rcases hq3 with h' | h' | h'
            · rw [h']; exact (hp'.1.trans hp'.2).le
            · rw [h']; exact hp'.2.le
            · exact h'.le)
        subst ha hc
        have hb : p2 = q2 := by
          rcases hp2 with h2 | rfl | h2
          · exact absurd (h2 ▸ hp'.1) (lt_irrefl _)
          · rfl
          · exact absurd (h2 ▸ hp'.2) (lt_irrefl _)
        subst hb; rfl)]
    simp_rw [S3, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij]
  rw [Finset.sum_filter]
  have hsp : ∀ s : Finset (Fin n), (if s.card ≤ 3 then f s else 0) =
      (if s.card = 0 then f s else 0) + (if s.card = 1 then f s else 0) +
      (if s.card = 2 then f s else 0) + (if s.card = 3 then f s else 0) :=
    fun s ↦ by split_ifs <;> first | omega | abel
  simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 0) = {∅} by
        ext s; simp [Finset.card_eq_zero],
    show Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 1) =
        Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) by
      ext s; simp [Finset.card_eq_one, eq_comm],
    Finset.sum_singleton, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h), h2, h3]

/-- Explicit cubic polynomial LCU decomposition (Appendix C Eq. `final_cub_poly`). -/
theorem M_poly_cubic_eq (n : ℕ) (a₀ a₁ a₂ a₃ : ℝ) :
    let p : Polynomial ℝ :=
      Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3
    let A₀ : ℝ :=
      a₀ + a₁ / 2 + a₂ / 4 * (1 + ((2 : ℝ) ^ n - 1) / (3 * ((2 : ℝ) ^ n + 1))) +
        a₃ / 8 * (1 + ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1))
    let A₁ : Fin n → ℝ := fun i ↦
      (a₁ / 2 + a₂ / 2 + a₃ / 8 * (2 * ((2 : ℝ) ^ (n + 1) + 1) / ((2 : ℝ) ^ n + 1) -
        (2 : ℝ) ^ (2 * n - 2 * (i.1 + 1) + 1) / ((2 : ℝ) ^ n + 1) ^ 2)) * polySiteCoeff n i.1
    let A₂ : Fin n → Fin n → ℝ := fun i j ↦
      (a₂ / 2 + 3 * a₃ / 4) * polySiteCoeff n i.1 * polySiteCoeff n j.1
    let A₃ : Fin n → Fin n → Fin n → ℝ := fun i j l ↦
      (3 * a₃ / 4) * polySiteCoeff n i.1 * polySiteCoeff n j.1 * polySiteCoeff n l.1
    M_poly n p =
      (A₀ : ℂ) • pauliI n + ∑ i : Fin n, (A₁ i : ℂ) • pauliZSite n i +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (A₂ i j : ℂ) • (pauliZSite n i * pauliZSite n j) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ j < l),
          (A₃ i j l : ℂ) • (pauliZSite n i * pauliZSite n j * pauliZSite n l) := by
  intro p A₀ A₁ A₂ A₃
  have hdeg : p.natDegree ≤ 3 := by dsimp [p]; compute_degree!
  have hp0 : p.coeff 0 = a₀ := by
    dsimp [p]; simp [Polynomial.coeff_X_pow]
  have hp1 : p.coeff 1 = a₁ := by
    dsimp [p]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hp2 : p.coeff 2 = a₂ := by
    dsimp [p]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hp3 : p.coeff 3 = a₃ := by
    dsimp [p]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hz2 : ∀ i j : Fin n, i ≠ j → pauliZSubset n {i, j} = pauliZSite n i * pauliZSite n j :=
    fun i j hij ↦ by
      rw [← pauliZSubset_singleton n j, pauliZSite_mul_pauliZSubset_of_notMem (by simp [hij])]
  have hc_pair : ∀ i j : Fin n, i ≠ j →
      polySubsetCoeff n {i, j} = polySiteCoeff n i.1 * polySiteCoeff n j.1 :=
    fun i j hij ↦ by rw [← polySubsetCoeff_singleton n j, polySubsetCoeff_insert (by simp [hij])]
  rw [M_poly_lcu_of_le n p (d := 3) hdeg, sum_filter_le_three]
  simp only [Finset.card_empty, Finset.card_singleton]
  have hI03 : (Finset.Icc 0 3 : Finset ℕ) = {0, 1, 2, 3} := by decide
  have hI13 : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  have hI23 : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [hI03, polySubsetCoeff_empty, Complex.ofReal_one, mul_one, pauliZSubset_empty, ← pauliI_def]
    refine congrArg (· • _) (congrArg Complex.ofReal ?_); dsimp [A₀]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      polyRecCoeff_zero, ite_true, polyRecCoeff_one_empty, polyRecCoeff_two_empty,
      polyRecCoeff_three_empty, hp0, hp1, hp2, hp3]
    norm_num; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hI13, polySubsetCoeff_singleton, pauliZSubset_singleton, ← Complex.ofReal_mul]
    refine congrArg (· • pauliZSite n i) (congrArg Complex.ofReal ?_); dsimp [A₁]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      polyRecCoeff_one_singleton, polyRecCoeff_two_singleton, polyRecCoeff_three_singleton,
      hp1, hp2, hp3]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij := (Finset.mem_filter.mp hj).2
    rw [Finset.card_pair hij.ne, hI23, hc_pair i j hij.ne, hz2 i j hij.ne, ← Complex.ofReal_mul]
    refine congrArg (· • (pauliZSite n i * pauliZSite n j)) (congrArg Complex.ofReal ?_)
    dsimp [A₂]
    simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
      Finset.sum_singleton, polyRecCoeff_two_pair n hij.ne, polyRecCoeff_three_pair n hij.ne,
      hp2, hp3]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      Finset.sum_congr rfl fun l hl ↦ ?_
    have hij := (Finset.mem_filter.mp hj).2; have hjl := (Finset.mem_filter.mp hl).2
    have hil := hij.trans hjl
    have hcard : ({i, j, l} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij.ne, hil.ne]), Finset.card_pair hjl.ne]
    rw [hcard, Finset.Icc_self, Finset.sum_singleton,
      polyRecCoeff_three_triple n hij.ne hil.ne hjl.ne,
      polySubsetCoeff_insert (by simp [hij.ne, hil.ne]), hc_pair j l hjl.ne,
      ← pauliZSite_mul_pauliZSubset_of_notMem (by simp [hij.ne, hil.ne]), hz2 j l hjl.ne,
      ← mul_assoc (pauliZSite n i) (pauliZSite n j) (pauliZSite n l), ← Complex.ofReal_mul]
    refine congrArg (· • (pauliZSite n i * pauliZSite n j * pauliZSite n l))
      (congrArg Complex.ofReal ?_)
    dsimp [A₃]
    rw [hp3]
    ring

end Papers.arxiv_2601_06370
