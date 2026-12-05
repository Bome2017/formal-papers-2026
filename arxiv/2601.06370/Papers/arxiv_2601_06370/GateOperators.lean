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

public import Papers.arxiv_2601_06370.Defs

/-!
# Quantum Gate Matrix Identities and Unitarity

Entrywise formulas, algebraic identities (including Eq. `CNOT_def` and Eq. `tau_0_rels`), Kronecker
embedding laws, and `Matrix.unitaryGroup` membership for all elementary, controlled, shift, and
multi-qubit gates in Hogancamp, Demirdjian, and Gunlycke (`arXiv:2601.06370v1`).
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups
open PaperLib

private lemma signedPerm_mem_unitaryGroup {N : ℕ} (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ)
    (hs : ∀ j, s j * star (s j) = 1) :
    Matrix.of (fun i j : Fin N ↦ if i = σ j then s j else 0) ∈
      Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ite_true]
    by_cases hik : i = k
    · subst hik; simpa using hs (σ.symm i)
    · simp [hik, Ne.symm hik]
  · intro j _ hj; simp [show i ≠ σ j from fun h ↦ hj (σ.symm_apply_eq.mpr h).symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma reindex_mem_unitaryGroup {m n : ℕ} (e : Fin m ≃ Fin n)
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    Matrix.reindex e e M ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hM ⊢
  rw [Matrix.conjTranspose_reindex]
  change (Matrix.reindexRingEquiv ℂ e M) * (Matrix.reindexRingEquiv ℂ e Mᴴ) = 1
  rw [← map_mul, hM, map_one]

/-! ### 1. Single-Qubit and Tau-Basis Identities -/

@[simp] theorem gateX_conjTranspose : gateXᴴ = gateX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem gateX_mul_gateX : gateX * gateX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem gateZ_conjTranspose : gateZᴴ = gateZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem gateZ_mul_gateZ : gateZ * gateZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem gateH_conjTranspose : gateHᴴ = gateH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp] theorem gateH_mul_gateH : gateH * gateH = 1 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]; field_simp; rw [hsq]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]; field_simp; rw [hsq]; norm_num

theorem gateI_mem_unitaryGroup : gateI ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [gateI_def]; exact one_mem _

theorem gateX_mem_unitaryGroup : gateX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gateX_conjTranspose,
    gateX_mul_gateX]

theorem gateZ_mem_unitaryGroup : gateZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gateZ_conjTranspose,
    gateZ_mul_gateZ]

theorem gateH_mem_unitaryGroup : gateH ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gateH_conjTranspose,
    gateH_mul_gateH]

theorem gateX_mul_tauZero : gateX * tauZero = tauTwo := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem tauZero_mul_gateX : tauZero * gateX = tauOne := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem gateX_mul_tauZero_mul_gateX : gateX * tauZero * gateX = tauThree := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem tauZero_add_tauThree : tauZero + tauThree = gateI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem tauZero_sub_tauThree : tauZero - tauThree = gateZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem tauOne_add_tauTwo : tauOne + tauTwo = gateX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem tauZero_conjTranspose : tauZeroᴴ = tauZero := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp] theorem tauThree_conjTranspose : tauThreeᴴ = tauThree := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp] theorem tauOne_conjTranspose : tauOneᴴ = tauTwo := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp] theorem tauTwo_conjTranspose : tauTwoᴴ = tauOne := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-! ### 2. Kronecker Products and Tensor Powers -/

@[simp] theorem kronMat_one_one {a b : ℕ} :
    kronMat (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
  rw [kronMat_def]; exact Matrix.kroneckerReindex_one_one

theorem kronMat_mul {a b : ℕ} (A₁ A₂ : Matrix (Fin a) (Fin a) ℂ)
    (B₁ B₂ : Matrix (Fin b) (Fin b) ℂ) :
    kronMat (A₁ * A₂) (B₁ * B₂) = kronMat A₁ B₁ * kronMat A₂ B₂ := by
  rw [kronMat_def, kronMat_def, kronMat_def]
  exact Matrix.kroneckerReindex_mul A₁ A₂ B₁ B₂

@[simp] theorem kronMat_conjTranspose {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ) : (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext i j; rw [Matrix.conjTranspose_apply, kronMat_apply, kronMat_apply,
    Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, star_mul']

theorem kronMat_mem_unitaryGroup {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℂ}
    {B : Matrix (Fin b) (Fin b) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin a) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin b) ℂ) :
    kronMat A B ∈ Matrix.unitaryGroup (Fin (a * b)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA hB ⊢
  rw [kronMat_conjTranspose, ← kronMat_mul, hA, hB, kronMat_one_one]

theorem kronMat_add_left {a b : ℕ} (A₁ A₂ : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ) :
    kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B := by
  rw [kronMat_def, kronMat_def, kronMat_def]
  exact Matrix.kroneckerReindex_add_left A₁ A₂ B

theorem kronMat_add_right {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (B₁ B₂ : Matrix (Fin b) (Fin b) ℂ) :
    kronMat A (B₁ + B₂) = kronMat A B₁ + kronMat A B₂ := by
  rw [kronMat_def, kronMat_def, kronMat_def]
  exact Matrix.kroneckerReindex_add_right A B₁ B₂

theorem kronMat_smul_left {a b : ℕ} (c : ℂ) (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ) :
    kronMat (c • A) B = c • kronMat A B := by
  rw [kronMat_def, kronMat_def]; exact Matrix.smul_kroneckerReindex c A B

theorem kronMat_smul_right {a b : ℕ} (c : ℂ) (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ) :
    kronMat A (c • B) = c • kronMat A B := by
  rw [kronMat_def, kronMat_def]; exact Matrix.kroneckerReindex_smul c A B

@[simp, grind =] theorem tensorPow_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ)
    (i j : Fin (2 ^ k)) :
    tensorPow A k i j = ∏ r : Fin k,
      A ⟨(i.1 / 2 ^ (k - 1 - r.1)) % 2, Nat.mod_lt _ (by decide)⟩
        ⟨(j.1 / 2 ^ (k - 1 - r.1)) % 2, Nat.mod_lt _ (by decide)⟩ := by
  induction k with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj; simp [tensorPow_zero]
  | succ k ih =>
    rw [tensorPow_def]
    let i' : Fin (2 ^ k * 2) := i; let j' : Fin (2 ^ k * 2) := j
    change kronMat (tensorPow A k) A i' j' = _
    rw [kronMat_apply, ih, Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ ?_) ?_
    · have hd : ∀ x : Fin (2 ^ k * 2),
          (x.divNat : Fin (2 ^ k)).1 / 2 ^ (k - 1 - r.1) % 2 =
            x.1 / 2 ^ (k + 1 - 1 - r.castSucc.1) % 2 := fun x ↦ by
        rw [Fin.coe_divNat, Nat.div_div_eq_div_mul,
          show k + 1 - 1 - r.castSucc.1 = (k - 1 - r.1) + 1 by simp; omega, pow_succ']
      exact congrArg₂ A (Fin.ext (hd i')) (Fin.ext (hd j'))
    · refine congrArg₂ A (Fin.ext ?_) (Fin.ext ?_) <;> (simp [Fin.coe_modNat]; rfl)

@[simp] theorem tensorPow_one (A : Matrix (Fin 2) (Fin 2) ℂ) : tensorPow A 1 = A := by
  ext i j; rw [tensorPow_apply, Fin.prod_univ_one]
  have hi : i.1 < 2 := i.isLt; have hj : j.1 < 2 := j.isLt
  refine congrArg₂ A (Fin.ext ?_) (Fin.ext ?_)
  · simp [Nat.mod_eq_of_lt hi]
  · simp [Nat.mod_eq_of_lt hj]

theorem tensorPow_succ_left (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    tensorPow A (k + 1) =
      Matrix.reindex (finCongr (Nat.pow_succ' (m := 2) (n := k)).symm)
        (finCongr (Nat.pow_succ' (m := 2) (n := k)).symm) (kronMat A (tensorPow A k)) := by
  ext i j
  rw [tensorPow_apply, Fin.prod_univ_succ, Matrix.reindex_apply, Matrix.submatrix_apply,
    kronMat_apply, tensorPow_apply, Fin.val_zero, Nat.sub_zero, finCongr_symm_apply,
    finCongr_symm_apply]
  have hh : ∀ x : Fin (2 ^ (k + 1)),
      ((x.cast (Nat.pow_succ' (m := 2) (n := k))).divNat : Fin 2).1 =
        (x.1 / 2 ^ k) % 2 := fun x ↦ by
    rw [Fin.coe_divNat, Fin.val_cast]
    exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact x.isLt))).symm
  have ht : ∀ (x : Fin (2 ^ (k + 1))) (r : Fin k),
      ((x.cast (Nat.pow_succ' (m := 2) (n := k))).modNat : Fin (2 ^ k)).1 / 2 ^ (k - 1 - r.1) % 2 =
        x.1 / 2 ^ (k - r.succ.1) % 2 := fun x r ↦ by
    rw [Fin.coe_modNat, Fin.val_cast]
    have hpow : 2 ^ k = 2 ^ (k - r.succ.1) * 2 ^ (r.1 + 1) := by
      rw [← pow_add]; congr 1; rw [Fin.val_succ]; omega
    rw [hpow, show k - 1 - r.1 = k - r.succ.1 by rw [Fin.val_succ]; omega,
      Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ r.1, pow_succ' 2 r.1⟩
  refine congrArg₂ (· * ·) (congrArg₂ A (Fin.ext (hh i).symm) (Fin.ext (hh j).symm))
    (Finset.prod_congr rfl fun r _ ↦
      congrArg₂ A (Fin.ext (ht i r).symm) (Fin.ext (ht j r).symm))

theorem tensorPow_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    tensorPow (A * B) k = tensorPow A k * tensorPow B k := by
  induction k with
  | zero => simp [tensorPow_zero]
  | succ k ih => rw [tensorPow_def, tensorPow_def, tensorPow_def, ih, kronMat_mul]; rfl

@[simp] theorem tensorPow_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    (tensorPow A k)ᴴ = tensorPow Aᴴ k := by
  induction k with
  | zero => simp [tensorPow_zero]
  | succ k ih =>
    rw [tensorPow_def, tensorPow_def]; change (kronMat (tensorPow A k) A)ᴴ = _
    rw [kronMat_conjTranspose, ih]

theorem tensorPow_mem_unitaryGroup {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℕ) :
    tensorPow A k ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  induction k with
  | zero => rw [tensorPow_zero]; exact one_mem _
  | succ k ih => rw [tensorPow_def]; exact kronMat_mem_unitaryGroup ih hA

theorem tensorPow_gateI (k : ℕ) : tensorPow gateI k = 1 := by
  induction k with
  | zero => rw [tensorPow_zero]
  | succ k ih => rw [tensorPow_def, ih, gateI_def, kronMat_one_one]; rfl

/-! ### 3. Multi-Qubit Pauli, Controlled, and Shift Gates -/

theorem pauliI_eq_tensorPow (n : ℕ) : pauliI n = tensorPow gateI n := by
  rw [pauliI_def]; exact (tensorPow_gateI n).symm

theorem pauliI_mem_unitaryGroup (n : ℕ) : pauliI n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [pauliI_def]; exact one_mem _

theorem pauliX_eq_reversal (n : ℕ) : pauliX n = Matrix.reversal (2 ^ n) ℂ := by
  induction n with
  | zero =>
    ext i j; have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj; rw [pauliX_def, tensorPow_zero]; simp
  | succ n ih =>
    rw [pauliX_def, tensorPow_def, ← pauliX_def, ih]; ext i j
    let i' : Fin (2 ^ n * 2) := i; let j' : Fin (2 ^ n * 2) := j
    have hrhs : Matrix.reversal (2 ^ (n + 1)) ℂ i j =
        if (i : Fin (2 ^ (n + 1))).rev = j then 1 else 0 :=
      Matrix.reversal_apply (i : Fin (2 ^ (n + 1))) (j : Fin (2 ^ (n + 1)))
    have hk : kronMat (Matrix.reversal (2 ^ n) ℂ) gateX i j =
        kronMat (Matrix.reversal (2 ^ n) ℂ) gateX i' j' := rfl
    rw [hrhs, hk, kronMat_apply, Matrix.reversal_apply]
    simp_rw [Fin.ext_iff, Fin.val_rev]
    have hpow := Nat.two_pow_pos n
    have hi : i.1 < 2 ^ n * 2 := by simp
    have hj : j.1 < 2 ^ n * 2 := by simp
    have hid : (i'.divNat : Fin (2 ^ n)).1 = i.1 / 2 := Fin.coe_divNat i'
    have hjd : (j'.divNat : Fin (2 ^ n)).1 = j.1 / 2 := Fin.coe_divNat j'
    have hdi_lt : i.1 / 2 < 2 ^ n := hid ▸ i'.divNat.isLt
    have hdj_lt : j.1 / 2 < 2 ^ n := hjd ▸ j'.divNat.isLt
    obtain ⟨mi, hmi⟩ : ∃ mi, i'.modNat = mi := ⟨_, rfl⟩
    obtain ⟨mj, hmj⟩ : ∃ mj, j'.modNat = mj := ⟨_, rfl⟩
    have him : i.1 % 2 = mi.1 := (Fin.coe_modNat i').symm.trans (congrArg Fin.val hmi)
    have hjm : j.1 % 2 = mj.1 := (Fin.coe_modNat j').symm.trans (congrArg Fin.val hmj)
    rw [hmi, hmj]
    have hdi := Nat.div_add_mod i.1 2; have hdj := Nat.div_add_mod j.1 2
    have hpow_eq : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    fin_cases mi <;> fin_cases mj <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, gateX_apply,
        QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
        QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
        Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one]
    · have hi0 : i.1 % 2 = 0 := him; have hj0 : j.1 % 2 = 0 := hjm
      rw [ite_eq_right]; omega
    · have hi0 : i.1 % 2 = 0 := him; have hj1 : j.1 % 2 = 1 := hjm
      have hiff : 2 ^ n - (i.1 / 2 + 1) = j.1 / 2 ↔ 2 ^ n * 2 - (i.1 + 1) = j.1 := by
        have hmul : 2 * (2 ^ n - (i.1 / 2 + 1)) = 2 ^ n * 2 - 2 * (i.1 / 2 + 1) := by
          rw [Nat.mul_sub_left_distrib, mul_comm 2 (2 ^ n)]
        omega
      simp_rw [hid, hjd, hiff]
    · have hi1 : i.1 % 2 = 1 := him; have hj0 : j.1 % 2 = 0 := hjm
      have hiff : 2 ^ n - (i.1 / 2 + 1) = j.1 / 2 ↔ 2 ^ n * 2 - (i.1 + 1) = j.1 := by
        have hmul : 2 * (2 ^ n - (i.1 / 2 + 1)) = 2 ^ n * 2 - 2 * (i.1 / 2 + 1) := by
          rw [Nat.mul_sub_left_distrib, mul_comm 2 (2 ^ n)]
        omega
      simp_rw [hid, hjd, hiff]
    · have hi1 : i.1 % 2 = 1 := him; have hj1 : j.1 % 2 = 1 := hjm
      rw [ite_eq_right]; omega

@[simp, grind =] theorem pauliX_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    pauliX n i j = if i.1 + j.1 + 1 = 2 ^ n then 1 else 0 := by
  rw [pauliX_eq_reversal, Matrix.reversal_apply]
  have hi := i.isLt
  have hiff : i.rev = j ↔ i.1 + j.1 + 1 = 2 ^ n := by rw [Fin.ext_iff, Fin.val_rev]; omega
  simp only [hiff]

@[simp] theorem pauliX_conjTranspose (n : ℕ) : (pauliX n)ᴴ = pauliX n := by
  rw [pauliX_def, tensorPow_conjTranspose, gateX_conjTranspose]

@[simp] theorem pauliX_mul_self (n : ℕ) : pauliX n * pauliX n = 1 := by
  rw [pauliX_eq_reversal, Matrix.reversal_mul_self]

theorem pauliX_mem_unitaryGroup (n : ℕ) : pauliX n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [pauliX_def]; exact tensorPow_mem_unitaryGroup gateX_mem_unitaryGroup n

private lemma threeKron_apply {L K R N : ℕ} (h : L * (K * R) = N)
    (B : Matrix (Fin K) (Fin K) ℂ) (hK : 0 < K) (a b : Fin N) :
    Matrix.reindex (finCongr h) (finCongr h)
      (kronMat (1 : Matrix (Fin L) (Fin L) ℂ)
        (kronMat B (1 : Matrix (Fin R) (Fin R) ℂ))) a b =
      if a.1 / (K * R) = b.1 / (K * R) ∧ a.1 % R = b.1 % R then
        B ⟨(a.1 / R) % K, Nat.mod_lt _ hK⟩ ⟨(b.1 / R) % K, Nat.mod_lt _ hK⟩
      else 0 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, kronMat_apply, kronMat_apply,
    finCongr_symm_apply, finCongr_symm_apply]
  have ha1 : ((a.cast h.symm).divNat : Fin L).1 = a.1 / (K * R) := by rw [Fin.coe_divNat]; rfl
  have hb1 : ((b.cast h.symm).divNat : Fin L).1 = b.1 / (K * R) := by rw [Fin.coe_divNat]; rfl
  have ha2 : ((a.cast h.symm).modNat.divNat : Fin K).1 = (a.1 / R) % K := by
    rw [Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, mul_comm K R, Nat.mod_mul_right_div_self]
  have hb2 : ((b.cast h.symm).modNat.divNat : Fin K).1 = (b.1 / R) % K := by
    rw [Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, mul_comm K R, Nat.mod_mul_right_div_self]
  have ha3 : ((a.cast h.symm).modNat.modNat : Fin R).1 = a.1 % R := by
    rw [Fin.coe_modNat, Fin.coe_modNat, Fin.val_cast, Nat.mod_mod_of_dvd _ ⟨K, mul_comm K R⟩]
  have hb3 : ((b.cast h.symm).modNat.modNat : Fin R).1 = b.1 % R := by
    rw [Fin.coe_modNat, Fin.coe_modNat, Fin.val_cast, Nat.mod_mod_of_dvd _ ⟨K, mul_comm K R⟩]
  by_cases h1 : a.1 / (K * R) = b.1 / (K * R)
  · have h1' : (a.cast h.symm).divNat = (b.cast h.symm).divNat :=
      Fin.ext (ha1.trans (h1.trans hb1.symm))
    by_cases h3 : a.1 % R = b.1 % R
    · have h3' : (a.cast h.symm).modNat.modNat = (b.cast h.symm).modNat.modNat :=
        Fin.ext (ha3.trans (h3.trans hb3.symm))
      rw [ite_eq_left ⟨h1, h3⟩, h1', h3', Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul,
        mul_one]
      exact congrArg₂ B (Fin.ext ha2) (Fin.ext hb2)
    · have h3' : (a.cast h.symm).modNat.modNat ≠ (b.cast h.symm).modNat.modNat :=
        fun e ↦ h3 (ha3.symm.trans ((congrArg Fin.val e).trans hb3))
      rw [ite_eq_right (fun h' ↦ h3 h'.2), Matrix.one_apply_ne h3', mul_zero, mul_zero]
  · have h1' : (a.cast h.symm).divNat ≠ (b.cast h.symm).divNat :=
      fun e ↦ h1 (ha1.symm.trans ((congrArg Fin.val e).trans hb1))
    rw [ite_eq_right (fun h' ↦ h1 h'.1), Matrix.one_apply_ne h1', zero_mul]

@[simp, grind =] theorem pauliZSite_apply (n : ℕ) (j : Fin n) (a b : Fin (2 ^ n)) :
    pauliZSite n j a b =
      if a = b then (-1 : ℂ) ^ (if (a.1 / 2 ^ (n - 1 - j.1)) % 2 = 1 then 1 else 0) else 0 := by
  have hz : ∀ x y : Fin 2, gateZ x y = if x = y then (-1 : ℂ) ^ x.1 else 0 := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> simp
  rw [pauliZSite_def, threeKron_apply _ gateZ (by decide), hz]
  set R := 2 ^ (n - 1 - j.1)
  have hde : ∀ x : ℕ, x = (x / (2 * R)) * (2 * R) + ((x / R) % 2) * R + x % R := fun x ↦ by
    have h1 := Nat.div_add_mod x R; have h2 := Nat.div_add_mod (x / R) 2
    have hdiv : x / (2 * R) = x / R / 2 := by rw [mul_comm 2 R, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    calc x = R * (x / R) + x % R := h1.symm
      _ = R * (2 * (x / R / 2) + x / R % 2) + x % R := by nth_rw 1 [← h2]
      _ = (x / R / 2) * (2 * R) + (x / R % 2) * R + x % R := by ring
  by_cases hab : a = b
  · subst hab; simp only [ite_true, and_self]
    rcases Nat.mod_two_eq_zero_or_one (a.1 / R) with h | h <;> simp [h]
  · rw [ite_eq_right hab]; split_ifs with h1 h2
    · exfalso; apply hab; ext
      have h2' : a.1 / R % 2 = b.1 / R % 2 := by simpa using congrArg Fin.val h2
      rw [hde a.1, hde b.1, h1.1, h1.2, h2']
    · rfl
    · rfl

@[simp] theorem pauliZSite_conjTranspose (n : ℕ) (j : Fin n) :
    (pauliZSite n j)ᴴ = pauliZSite n j := by
  ext a b; rw [Matrix.conjTranspose_apply, pauliZSite_apply, pauliZSite_apply]
  by_cases hab : a = b
  · subst hab; simp only [ite_true]; split_ifs <;> simp
  · simp [hab, Ne.symm hab]

@[simp] theorem pauliZSite_mul_self (n : ℕ) (j : Fin n) : pauliZSite n j * pauliZSite n j = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · rw [pauliZSite_apply, ite_eq_left rfl]
    by_cases hab : a = b
    · subst hab; rw [pauliZSite_apply, ite_eq_left rfl, ite_eq_left rfl]
      by_cases h : (a.1 / 2 ^ (n - 1 - j.1)) % 2 = 1
      · simp [h]
      · simp [h]
    · rw [pauliZSite_apply, ite_eq_right hab, mul_zero, ite_eq_right hab]
  · intro c _ hca; rw [pauliZSite_apply, ite_eq_right hca.symm, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

theorem pauliZSite_comm (n : ℕ) (j k : Fin n) :
    pauliZSite n j * pauliZSite n k = pauliZSite n k * pauliZSite n j := by
  ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · ring
    · intro c _ hca; rw [pauliZSite_apply, ite_eq_right hca.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro c _ hca; rw [pauliZSite_apply, ite_eq_right hca.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have h0 : ∀ u v : Fin n, ∑ c : Fin (2 ^ n), pauliZSite n u a c * pauliZSite n v c b = 0 :=
      fun u v ↦ Finset.sum_eq_zero fun c _ ↦ by
        by_cases hac : a = c
        · subst hac; rw [pauliZSite_apply n v a b, ite_eq_right hab, mul_zero]
        · rw [pauliZSite_apply n u a c, ite_eq_right hac, zero_mul]
    rw [h0 j k, h0 k j]

theorem pauliZSite_mem_unitaryGroup (n : ℕ) (j : Fin n) :
    pauliZSite n j ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliZSite_conjTranspose,
    pauliZSite_mul_self]

@[simp, grind =] theorem lastZ_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    lastZ n i j = if n = 0 then (if i = j then 1 else 0)
      else if i = j then (if i.1 % 2 = 1 then -1 else 1) else 0 := by
  cases n with
  | zero => rw [lastZ_zero, Matrix.one_apply]; simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, lastZ_def]
    by_cases hij : i = j
    · subst hij
      let i' : Fin (2 ^ k * 2) := i
      change kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) gateZ i' i' = _
      rw [kronMat_apply]
      rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
      · have hz : i'.modNat = 0 := Fin.ext (by rw [Fin.coe_modNat, h0]; rfl)
        rw [hz, Matrix.one_apply_eq]; simp [h0]
      · have ho : i'.modNat = 1 := Fin.ext (by rw [Fin.coe_modNat, h1]; rfl)
        rw [ho, Matrix.one_apply_eq]; simp [h1]
    · rw [ite_eq_right hij]
      let i' : Fin (2 ^ k * 2) := i; let j' : Fin (2 ^ k * 2) := j
      change kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) gateZ i' j' = 0
      rw [kronMat_apply]
      by_cases hd : i'.divNat = j'.divNat
      · have hi' : i'.1 = i.1 := rfl; have hj' : j'.1 = j.1 := rfl
        have hm : i'.modNat ≠ j'.modNat := fun h ↦ hij <| Fin.ext <| by
          have := Nat.div_add_mod i.1 2; have := Nat.div_add_mod j.1 2
          have := Fin.coe_divNat i'; have := Fin.coe_divNat j'
          have := Fin.coe_modNat i'; have := Fin.coe_modNat j'; omega
        have hgateZ_ne : ∀ x y : Fin 2, x ≠ y → gateZ x y = 0 := fun x y h ↦ by
          fin_cases x <;> fin_cases y <;> simp_all
        rw [hd, Matrix.one_apply_eq, one_mul, hgateZ_ne _ _ hm]
      · simp [Matrix.one_apply_ne hd]

theorem lastZ_eq_pauliZSite {n : ℕ} (hn : 1 ≤ n) :
    lastZ n = pauliZSite n ⟨n - 1, by omega⟩ := by
  ext i j
  rw [lastZ_apply, pauliZSite_apply, ite_eq_right (by omega), show n - 1 - (n - 1) = 0 by omega]
  by_cases hij : i = j
  · subst hij; rcases Nat.mod_two_eq_zero_or_one i.1 with h | h <;> simp [h]
  · simp [hij]

theorem lastZ_mem_unitaryGroup (n : ℕ) : lastZ n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  cases n with
  | zero => rw [lastZ_zero]; exact one_mem _
  | succ k => rw [lastZ_def]; exact kronMat_mem_unitaryGroup (one_mem _) gateZ_mem_unitaryGroup

@[simp, grind =] theorem lastX_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    lastX n i j = if n = 0 then (if i = j then 1 else 0)
      else if i.1 / 2 = j.1 / 2 ∧ i.1 % 2 ≠ j.1 % 2 then 1 else 0 := by
  cases n with
  | zero => rw [lastX_zero, Matrix.one_apply]; simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, lastX_def]
    let i' : Fin (2 ^ k * 2) := i; let j' : Fin (2 ^ k * 2) := j
    change kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) gateX i' j' = _
    rw [kronMat_apply]
    have hi' : i'.1 = i.1 := rfl; have hj' : j'.1 = j.1 := rfl
    by_cases hdiv : i'.divNat = j'.divNat
    · have hd : i.1 / 2 = j.1 / 2 := by
        simpa [Fin.ext_iff, Fin.coe_divNat, hi', hj'] using hdiv
      obtain ⟨mi, hmi⟩ : ∃ mi, i'.modNat = mi := ⟨_, rfl⟩
      obtain ⟨mj, hmj⟩ : ∃ mj, j'.modNat = mj := ⟨_, rfl⟩
      rw [hdiv, Matrix.one_apply_eq, one_mul, hmi, hmj]
      fin_cases mi <;> fin_cases mj <;>
        simp only [Fin.ext_iff, Fin.coe_modNat, hi', hj', Fin.zero_eta, Fin.isValue, Fin.mk_one,
          gateX_apply, QuantumInformation.pauliXMat_apply_zero_zero,
          QuantumInformation.pauliXMat_apply_zero_one, QuantumInformation.pauliXMat_apply_one_zero,
          QuantumInformation.pauliXMat_apply_one_one, Complex.ofReal_zero, Complex.ofReal_one,
          left_eq_ite_iff, one_ne_zero, imp_false, not_and,
          Decidable.not_not, ne_eq] at hmi hmj ⊢ <;>
        simp [hd, hmi, hmj]
    · have hd : i.1 / 2 ≠ j.1 / 2 := by
        simpa [Fin.ext_iff, Fin.coe_divNat, hi', hj'] using hdiv
      simp [Matrix.one_apply_ne hdiv, hd]

theorem lastX_mem_unitaryGroup (n : ℕ) : lastX n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  cases n with
  | zero => rw [lastX_zero]; exact one_mem _
  | succ k => rw [lastX_def]; exact kronMat_mem_unitaryGroup (one_mem _) gateX_mem_unitaryGroup

@[simp, grind =] theorem firstX_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    firstX n i j = if n = 0 then (if i = j then 1 else 0)
      else if (i.1 + 2 ^ (n - 1)) % 2 ^ n = j.1 then 1 else 0 := by
  cases n with
  | zero => rw [firstX_zero, Matrix.one_apply]; simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, firstX_def,
      Matrix.reindex_apply, Matrix.submatrix_apply, kronMat_apply, finCongr_symm_apply,
      Nat.add_sub_cancel]
    have hi : i.1 < 2 * 2 ^ k := by simpa [Nat.pow_succ'] using i.isLt
    have hj : j.1 < 2 * 2 ^ k := by simpa [Nat.pow_succ'] using j.isLt
    by_cases hmod : (i.cast (Nat.pow_succ' (m := 2) (n := k))).modNat =
        (j.cast (Nat.pow_succ' (m := 2) (n := k))).modNat
    · have hm : i.1 % 2 ^ k = j.1 % 2 ^ k := by
        simpa [Fin.ext_iff, Fin.coe_modNat, Fin.val_cast] using hmod
      obtain ⟨idv, hid⟩ :
          ∃ idv, (i.cast (Nat.pow_succ' (m := 2) (n := k))).divNat = idv := ⟨_, rfl⟩
      obtain ⟨jdv, hjd⟩ :
          ∃ jdv, (j.cast (Nat.pow_succ' (m := 2) (n := k))).divNat = jdv := ⟨_, rfl⟩
      rw [hmod, Matrix.one_apply_eq, mul_one, hid, hjd]
      have hpow := Nat.two_pow_pos k
      have hpow_k : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ' (m := 2) (n := k)
      have hmod_rew : (i.1 + 2 ^ k) % 2 ^ (k + 1) = (i.1 + 2 ^ k) % (2 * 2 ^ k) :=
        congrArg ((i.1 + 2 ^ k) % ·) hpow_k
      have hmi_lt := Nat.mod_lt i.1 hpow
      have hmj_lt := Nat.mod_lt j.1 hpow
      fin_cases idv <;> fin_cases jdv <;>
        (simp only [Fin.ext_iff, Fin.coe_divNat, Fin.val_cast] at hid hjd
         dsimp at hid hjd
         have hdi := Nat.div_add_mod i.1 (2 ^ k); have hdj := Nat.div_add_mod j.1 (2 ^ k)
         rw [hid] at hdi; rw [hjd] at hdj
         simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, gateX_apply,
           QuantumInformation.pauliXMat_apply_zero_zero,
             QuantumInformation.pauliXMat_apply_zero_one,
           QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
           Complex.ofReal_zero, Complex.ofReal_one, left_eq_ite_iff, right_eq_ite_iff,
           one_ne_zero, zero_ne_one, imp_false, Decidable.not_not]
         rw [hmod_rew])
      · rw [Nat.mod_eq_of_lt (by omega : i.1 + 2 ^ k < 2 * 2 ^ k)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.1 + 2 ^ k < 2 * 2 ^ k)]; omega
      · rw [show i.1 + 2 ^ k = 2 * 2 ^ k + j.1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.1 < 2 * 2 ^ k)]
      · rw [show i.1 + 2 ^ k = 2 * 2 ^ k + (i.1 % 2 ^ k) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 % 2 ^ k < 2 * 2 ^ k)]; omega
    · have hm : i.1 % 2 ^ k ≠ j.1 % 2 ^ k := by
        simpa [Fin.ext_iff, Fin.coe_modNat, Fin.val_cast] using hmod
      simp only [Matrix.one_apply_ne hmod, mul_zero]; rw [eq_comm, ite_eq_right]
      intro heq; apply hm
      have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ', mul_comm]⟩
      have : j.1 % 2 ^ k = (i.1 + 2 ^ k) % 2 ^ k := by rw [← heq, Nat.mod_mod_of_dvd _ hdvd]
      rw [this, Nat.add_mod_right]

theorem firstX_mem_unitaryGroup (n : ℕ) : firstX n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  cases n with
  | zero => rw [firstX_zero]; exact one_mem _
  | succ k =>
    rw [firstX_def]
    exact reindex_mem_unitaryGroup _ (kronMat_mem_unitaryGroup gateX_mem_unitaryGroup (one_mem _))

private lemma xor_two_pow_div (x b : ℕ) : (x ^^^ 2 ^ b) / 2 ^ b = (x / 2 ^ b) ^^^ 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  congr 1; simp only [decide_eq_decide]; omega

private lemma xor_two_pow_mod (x b : ℕ) : (x ^^^ 2 ^ b) % 2 ^ b = x % 2 ^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i < b
  · simp [h, Nat.ne_of_gt h]
  · simp [h]

private def flipBit (k : ℕ) (t : Fin k) (x : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨x.1 ^^^ 2 ^ (k - 1 - t.1),
    Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

private def cnotPerm (k : ℕ) (c t : Fin k) : Equiv.Perm (Fin (2 ^ k)) where
  toFun x := if c ≠ t ∧ x.1.testBit (k - 1 - c.1) then flipBit k t x else x
  invFun x := if c ≠ t ∧ x.1.testBit (k - 1 - c.1) then flipBit k t x else x
  left_inv x := by
    dsimp only
    by_cases hc : c ≠ t ∧ x.1.testBit (k - 1 - c.1)
    · have hne : k - 1 - t.1 ≠ k - 1 - c.1 := by have := hc.1; omega
      have htb : (flipBit k t x).1.testBit (k - 1 - c.1) = x.1.testBit (k - 1 - c.1) := by
        simp [flipBit, Nat.testBit_xor, hne]
      rw [ite_eq_left hc, ite_eq_left ⟨hc.1, htb.trans hc.2⟩]
      simp [flipBit, Nat.xor_assoc]
    · simp [hc]
  right_inv x := by
    dsimp only
    by_cases hc : c ≠ t ∧ x.1.testBit (k - 1 - c.1)
    · have hne : k - 1 - t.1 ≠ k - 1 - c.1 := by have := hc.1; omega
      have htb : (flipBit k t x).1.testBit (k - 1 - c.1) = x.1.testBit (k - 1 - c.1) := by
        simp [flipBit, Nat.testBit_xor, hne]
      rw [ite_eq_left hc, ite_eq_left ⟨hc.1, htb.trans hc.2⟩]
      simp [flipBit, Nat.xor_assoc]
    · simp [hc]

private lemma cnotMat_eq_perm (k : ℕ) (c t : Fin k) :
    cnotMat k c t = Matrix.of fun i j ↦ if i = cnotPerm k c t j then 1 else 0 := by
  ext i j; rw [cnotMat_apply, Matrix.of_apply]
  by_cases hct : c = t
  · simp [cnotPerm, hct]
  · by_cases hb : j.1.testBit (k - 1 - c.1)
    · simp [cnotPerm, hct, hb, flipBit, Fin.ext_iff]
    · simp [cnotPerm, hct, hb]

theorem cnotMat_mem_unitaryGroup (k : ℕ) (c t : Fin k) :
    cnotMat k c t ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  rw [cnotMat_eq_perm]; exact signedPerm_mem_unitaryGroup _ _ (fun _ ↦ by simp)

theorem ckzMat_mem_unitaryGroup (k : ℕ) : ckzMat k ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  have h : ckzMat k = Matrix.of fun i j ↦ if i = Equiv.refl _ j then
      (if j.1 + 1 = 2 ^ k then -1 else 1) else 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h]; exact signedPerm_mem_unitaryGroup _ _ (fun j ↦ by split_ifs <;> norm_num)

@[simp, grind =] theorem tkMat_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    tkMat k i j =
      if k = 0 then (if i = j then 1 else 0)
      else if i.1 + 2 = 2 ^ k ∧ j.1 + 1 = 2 ^ k then 1
      else if i.1 + 1 = 2 ^ k ∧ j.1 + 2 = 2 ^ k then 1
      else if i = j ∧ i.1 + 2 < 2 ^ k then 1 else 0 := by
  cases k with
  | zero => rw [tkMat_zero, Matrix.one_apply]; simp
  | succ m =>
    rw [tkMat_def, Matrix.of_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Equiv.swap_apply_def,
      Fin.ext_iff]
    have hp : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ']; have := Nat.two_pow_pos m; omega
    have hi := i.isLt; have hj := j.isLt
    split_ifs <;> (try dsimp only at *) <;> omega

theorem tkMat_mem_unitaryGroup (k : ℕ) : tkMat k ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  cases k with
  | zero => rw [tkMat_zero]; exact one_mem _
  | succ m => rw [tkMat_def]; exact signedPerm_mem_unitaryGroup _ _ (fun _ ↦ by simp)

private def incPerm (k : ℕ) : Equiv.Perm (Fin (2 ^ k)) where
  toFun j := ⟨(j.1 + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  invFun i := ⟨(i.1 + (2 ^ k - 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  left_inv j := Fin.ext <| by
    have hp := Nat.two_pow_pos k; have hj := j.isLt
    simp only [Nat.mod_add_mod, show j.1 + 1 + (2 ^ k - 1) = j.1 + 2 ^ k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  right_inv i := Fin.ext <| by
    have hp := Nat.two_pow_pos k; have hi := i.isLt
    simp only [Nat.mod_add_mod, show i.1 + (2 ^ k - 1) + 1 = i.1 + 2 ^ k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem decMat_eq_conjTranspose (k : ℕ) : decMat k = (incMat k)ᴴ := by
  ext i j; rw [decMat_apply, Matrix.conjTranspose_apply, incMat_apply]; split_ifs <;> simp

theorem incMat_mem_unitaryGroup (k : ℕ) : incMat k ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  have h : incMat k = Matrix.of fun i j ↦ if i = incPerm k j then 1 else 0 := by
    ext i j; simp [incPerm, Fin.ext_iff]
  rw [h]; exact signedPerm_mem_unitaryGroup _ _ (fun _ ↦ by simp)

theorem decMat_mem_unitaryGroup (k : ℕ) : decMat k ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  rw [decMat_eq_conjTranspose, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact (incMat_mem_unitaryGroup k).1

@[simp] theorem incMat_mul_decMat (k : ℕ) : incMat k * decMat k = 1 := by
  rw [decMat_eq_conjTranspose]; exact (incMat_mem_unitaryGroup k).2

@[simp] theorem decMat_mul_incMat (k : ℕ) : decMat k * incMat k = 1 := by
  rw [decMat_eq_conjTranspose]; exact (incMat_mem_unitaryGroup k).1

theorem cMinusMat_mem_unitaryGroup (n : ℕ) :
    cMinusMat n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have h : cMinusMat n = Matrix.of fun i j ↦
      if i = Fin.rev j then (if j.1 = 0 ∨ j.1 + 1 = 2 ^ n then 1 else -1) else 0 := by
    ext i j; rw [cMinusMat_apply, Matrix.of_apply]
    have hi := i.isLt; have hj := j.isLt
    have hrev : (Fin.rev j).1 = 2 ^ n - 1 - j.1 := by rw [Fin.val_rev]; omega
    have hiff : i = Fin.rev j ↔ i.1 + j.1 + 1 = 2 ^ n := by rw [Fin.ext_iff, hrev]; omega
    by_cases hij : i = Fin.rev j
    · simp only [hij, ite_true]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp only [hij, mt hiff.mpr hij, ite_false]
  rw [h]; exact signedPerm_mem_unitaryGroup Fin.revPerm _ (fun j ↦ by split_ifs <;> norm_num)

theorem bMat_mem_unitaryGroup (n : ℕ) : bMat n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [bMat_def]
  have hfold : ∀ (l : List (Fin (n - 1))) (init : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      init ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ →
      l.foldl (fun acc (t : Fin (n - 1)) ↦ acc * cnotMat n ⟨0, by have := t.isLt; omega⟩
        ⟨t.1 + 1, by have := t.isLt; omega⟩) init ∈
        Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
    intro l; induction l with
    | nil => exact fun _ hi ↦ hi
    | cons a t ih => exact fun init hi ↦ ih _ (mul_mem hi (cnotMat_mem_unitaryGroup n _ _))
  exact hfold _ 1 (one_mem _)

private lemma bMat_foldl_apply (k m : ℕ) (hm : m ≤ k) (i j : Fin (2 ^ (k + 1))) :
    ((List.finRange m).foldl
      (fun (acc : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ) (t : Fin m) ↦
        acc * cnotMat (k + 1) ⟨0, by omega⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩) 1) i j =
    if 2 ^ k ≤ j.1 then
      if i.1 / 2 ^ (k - m) + j.1 / 2 ^ (k - m) + 1 = 3 * 2 ^ m ∧
          i.1 % 2 ^ (k - m) = j.1 % 2 ^ (k - m) then 1 else 0
    else if i = j then 1 else 0 := by
  induction m generalizing j with
  | zero =>
    rw [List.finRange_zero, List.foldl_nil, Matrix.one_apply]
    simp only [Nat.sub_zero, pow_zero, mul_one]
    by_cases hj : 2 ^ k ≤ j.1
    · rw [ite_eq_left hj]
      have hiff : i = j ↔ i.1 / 2 ^ k + j.1 / 2 ^ k + 1 = 3 ∧ i.1 % 2 ^ k = j.1 % 2 ^ k := by
        have hi : i.1 < 2 * 2 ^ k := by simpa [Nat.pow_succ'] using i.isLt
        have hj' : j.1 < 2 * 2 ^ k := by simpa [Nat.pow_succ'] using j.isLt
        have hdi := Nat.div_add_mod i.1 (2 ^ k); have hdj := Nat.div_add_mod j.1 (2 ^ k)
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hi_lt : i.1 / 2 ^ k ≤ 1 := by
          by_contra h
          have h2 : 2 * 2 ^ k ≤ 2 ^ k * (i.1 / 2 ^ k) := by
            rw [mul_comm 2 (2 ^ k)]; exact Nat.mul_le_mul_left (2 ^ k) (by omega)
          omega
        have hj1 : j.1 / 2 ^ k = 1 := by
          have hj_le : j.1 / 2 ^ k ≤ 1 := by
            by_contra h
            have h2 : 2 * 2 ^ k ≤ 2 ^ k * (j.1 / 2 ^ k) := by
              rw [mul_comm 2 (2 ^ k)]; exact Nat.mul_le_mul_left (2 ^ k) (by omega)
            omega
          have hj_ge : 1 ≤ j.1 / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hj)
          omega
        constructor
        · intro h; subst h; rw [hj1]; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩; ext
          have hid1 : i.1 / 2 ^ k = 1 := by omega
          rw [← hdi, ← hdj, hid1, hj1, h2]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left (hiff.mp hij)]
      · rw [ite_eq_right hij, ite_eq_right (mt hiff.mpr hij)]
    · rw [ite_eq_right hj]
  | succ m ih =>
    rw [List.finRange_succ_last, List.foldl_concat, List.foldl_map]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : ∀ (A : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ) (c t : Fin (k + 1))
        (a b : Fin (2 ^ (k + 1))),
        (A * cnotMat (k + 1) c t) a b = A a (cnotPerm (k + 1) c t b) := by
      intro A c t a b; rw [Matrix.mul_apply, Finset.sum_eq_single (cnotPerm (k + 1) c t b)]
      · rw [cnotMat_eq_perm, Matrix.of_apply, ite_eq_left rfl, mul_one]
      · intro x _ hx; rw [cnotMat_eq_perm, Matrix.of_apply, ite_eq_right hx, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hmul, ih (by omega) (cnotPerm (k + 1) ⟨0, by omega⟩ ⟨m + 1, by omega⟩ j)]
    have hc0 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]
    have htop : ∀ x : Fin (2 ^ (k + 1)), x.1.testBit k = true ↔ 2 ^ k ≤ x.1 := fun x ↦ by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
      have hdiv_lt : x.1 / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ] using x.isLt)
      rw [Nat.mod_eq_of_lt hdiv_lt]
      have hge : 1 ≤ x.1 / 2 ^ k ↔ 2 ^ k ≤ x.1 := by
        simpa using Nat.le_div_iff_mul_le (x := 1) (y := x.1) (k := 2 ^ k) (Nat.two_pow_pos k)
      rw [← hge]; omega
    by_cases hj : 2 ^ k ≤ j.1
    · have hjb : j.1.testBit k = true := (htop j).mpr hj
      have hjv : (cnotPerm (k + 1) ⟨0, by omega⟩ ⟨m + 1, by omega⟩ j).1 =
          j.1 ^^^ 2 ^ (k - 1 - m) := by
        change (if (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨m + 1, by omega⟩ ∧
            j.1.testBit (k + 1 - 1 - 0) = true then
          flipBit (k + 1) ⟨m + 1, by omega⟩ j else j).1 = j.1 ^^^ 2 ^ (k - 1 - m)
        have hcond : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨m + 1, by omega⟩ ∧
            j.1.testBit (k + 1 - 1 - 0) = true :=
          ⟨hc0, by simpa [show k + 1 - 1 - 0 = k by omega] using hjb⟩
        rw [ite_eq_left hcond]
        dsimp [flipBit]; congr 2; omega
      have hj' : 2 ^ k ≤ (cnotPerm (k + 1) ⟨0, by omega⟩ ⟨m + 1, by omega⟩ j).1 := by
        rw [← htop, hjv, Nat.testBit_xor, Nat.testBit_two_pow,
          decide_eq_false (by omega), Bool.xor_false]
        exact hjb
      rw [ite_eq_left hj, ite_eq_left hj', hjv]
      set B := 2 ^ (k - (m + 1))
      have hB : 2 ^ (k - m) = 2 * B := by dsimp [B]; rw [← pow_succ']; congr 1; omega
      rw [show k - 1 - m = k - (m + 1) by omega, hB]
      have hxmod : (j.1 ^^^ B) % B = j.1 % B := xor_two_pow_mod j.1 (k - (m + 1))
      have hxdiv : (j.1 ^^^ B) / B = (j.1 / B) ^^^ 1 := xor_two_pow_div j.1 (k - (m + 1))
      have hxdiv2 : (j.1 ^^^ B) / (2 * B) = j.1 / (2 * B) := by
        rw [mul_comm 2 B, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxdiv]
        apply Nat.eq_of_testBit_eq; intro b
        have hdiv1 : ∀ m, m / 2 = m / 2 ^ 1 := fun _ ↦ rfl
        rw [hdiv1, hdiv1, Nat.testBit_div_two_pow (n := 1), Nat.testBit_div_two_pow (n := 1),
          Nat.testBit_xor]
        have hbit : (1 : ℕ).testBit (b + 1) = false := by
          rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_false (by omega)]
        rw [hbit, Bool.xor_false]
      have hmod2 : ((j.1 ^^^ B) / B) % 2 = 1 - (j.1 / B) % 2 := by
        rw [hxdiv]
        have h1 := Nat.testBit_zero ((j.1 / B) ^^^ 1)
        rw [Nat.testBit_xor, Nat.testBit_zero] at h1
        rcases Nat.mod_two_eq_zero_or_one (j.1 / B) with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one ((j.1 / B) ^^^ 1) with h' | h' <;> simp_all
      have hiff : (i.1 / (2 * B) + (j.1 ^^^ B) / (2 * B) + 1 = 3 * 2 ^ m ∧
            i.1 % (2 * B) = (j.1 ^^^ B) % (2 * B)) ↔
          (i.1 / B + j.1 / B + 1 = 3 * 2 ^ (m + 1) ∧ i.1 % B = j.1 % B) := by
        have hdi := Nat.div_add_mod (i.1 / B) 2; have hdj := Nat.div_add_mod (j.1 / B) 2
        have hmi := Nat.div_add_mod (i.1 % (2 * B)) B
        have hmj := Nat.div_add_mod ((j.1 ^^^ B) % (2 * B)) B
        have hmi' : i.1 % (2 * B) / B = (i.1 / B) % 2 := by
          rw [mul_comm 2 B, Nat.mod_mul_right_div_self]
        have hmj' : (j.1 ^^^ B) % (2 * B) / B = ((j.1 ^^^ B) / B) % 2 := by
          rw [mul_comm 2 B, Nat.mod_mul_right_div_self]
        have hmib : i.1 % (2 * B) % B = i.1 % B := Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 B⟩
        have hmjb : (j.1 ^^^ B) % (2 * B) % B = (j.1 ^^^ B) % B :=
          Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 B⟩
        rw [Nat.div_div_eq_div_mul, mul_comm B 2] at hdi hdj
        rw [hxdiv2]
        rw [hmi', hmib] at hmi
        rw [hmj', hmjb, hxmod, hmod2] at hmj
        have hmod_eq : i.1 % (2 * B) = (j.1 ^^^ B) % (2 * B) ↔
            (i.1 / B) % 2 + (j.1 / B) % 2 = 1 ∧ i.1 % B = j.1 % B := by
          constructor
          · intro h; have h1 := congrArg (· / B) h; have h2 := congrArg (· % B) h
            rw [hmi', hmj', hmod2] at h1; rw [hmib, hmjb, hxmod] at h2; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            have h1' : j.1 / B % 2 = 1 - i.1 / B % 2 := by omega
            have hle : i.1 / B % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
            have hsub_cancel : 1 - (1 - i.1 / B % 2) = i.1 / B % 2 := by omega
            rw [h1', hsub_cancel, ← h2] at hmj
            exact hmi.symm.trans hmj
        rw [hmod_eq, Nat.pow_succ 2 m]
        constructor <;> [rintro ⟨ha, hb, hc⟩; rintro ⟨ha, hc⟩] <;>
          [exact ⟨by omega, hc⟩; exact ⟨by omega, by omega, hc⟩]
      by_cases hc : i.1 / B + j.1 / B + 1 = 3 * 2 ^ (m + 1) ∧ i.1 % B = j.1 % B
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    · have hjb : j.1.testBit k = false := by
        by_contra h; exact hj ((htop j).mp (by simpa using h))
      have hp : cnotPerm (k + 1) ⟨0, by omega⟩ ⟨m + 1, by omega⟩ j = j := by
        dsimp only [cnotPerm, Equiv.coe_fn_mk]
        rw [ite_eq_right (fun h ↦ by simp [hjb] at h)]
      rw [hp, ite_eq_right hj, ite_eq_right hj]

@[simp, grind =] theorem bMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    bMat n i j =
      if i.1 < 2 ^ (n - 1) ∧ j.1 < 2 ^ (n - 1) then (if i = j then 1 else 0)
      else if 2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ j.1 then
        (if i.1 + j.1 + 1 = 3 * 2 ^ (n - 1) then 1 else 0)
      else 0 := by
  cases n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hi; subst hj
    rw [bMat_def]; simp
  | succ k =>
    rw [bMat_def]
    change ((List.finRange k).foldl
      (fun (acc : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) ℂ) (t : Fin k) ↦
        acc * cnotMat (k + 1) ⟨0, by omega⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩)
      1) i j = _
    rw [bMat_foldl_apply k k le_rfl i j]
    simp only [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_one, and_true, Nat.add_sub_cancel]
    by_cases hj : 2 ^ k ≤ j.1 <;> by_cases hi : 2 ^ k ≤ i.1
    · simp [hj, hi, show ¬(i.1 < 2 ^ k) by omega]
    · have hjlt : j.1 < 2 * 2 ^ k := by simpa [Nat.pow_succ'] using j.isLt
      simp [hj, hi, show ¬(j.1 < 2 ^ k) by omega, show i.1 + j.1 + 1 ≠ 3 * 2 ^ k by omega]
    · simp [hj, show ¬(i.1 < 2 ^ k) by omega, show i ≠ j by intro h; subst h; omega]
    · have hlti : i.1 < 2 ^ k := by omega
      have hltj : j.1 < 2 ^ k := by omega
      simp [hj, hlti, hltj]

private lemma div_two_pow_eq_iff {x y s : ℕ} :
    x / 2 ^ s = y / 2 ^ s ↔ ∀ b, x.testBit (b + s) = y.testBit (b + s) := by
  constructor
  · intro h b
    have h1 : (x / 2 ^ s).testBit b = (y / 2 ^ s).testBit b := congrArg (fun m ↦ m.testBit b) h
    rwa [Nat.testBit_div_two_pow (n := s), Nat.testBit_div_two_pow (n := s)] at h1
  · intro h
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_div_two_pow (n := s), Nat.testBit_div_two_pow (n := s)]
    exact h b

private lemma mod_two_pow_eq_iff {x y s : ℕ} :
    x % 2 ^ s = y % 2 ^ s ↔ ∀ b < s, x.testBit b = y.testBit b := by
  constructor
  · intro h b hb
    have h1 := congrArg (fun n ↦ n.testBit b) h
    rwa [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hb,
      Bool.true_and, Bool.true_and] at h1
  · intro h
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hb : b < s
    · simp [hb, h b hb]
    · simp [hb]

private lemma div_mod_two_pow_eq_iff {x y r s : ℕ} :
    (x / 2 ^ r) % 2 ^ s = (y / 2 ^ r) % 2 ^ s ↔
      ∀ b, r ≤ b → b < r + s → x.testBit b = y.testBit b := by
  rw [mod_two_pow_eq_iff]
  constructor
  · intro h b hrb hbs
    have h1 : (x / 2 ^ r).testBit (b - r) = (y / 2 ^ r).testBit (b - r) := h (b - r) (by omega)
    rwa [Nat.testBit_div_two_pow (n := r), Nat.testBit_div_two_pow (n := r),
      Nat.sub_add_cancel hrb] at h1
  · intro h b hb
    rw [Nat.testBit_div_two_pow (n := r), Nat.testBit_div_two_pow (n := r)]
    exact h (b + r) (by omega) (by omega)

/-- Tensor-product formula for $CNOT(c, t)$ (Eq. `CNOT_def`). -/
theorem cnotMat_eq_tensor {k : ℕ} (c t : Fin k) (hct : c.1 < t.1) :
    have hexp1 : 2 * 2 ^ (t.1 - c.1) = 2 * (2 ^ (t.1 - c.1 - 1) * 2) := by
      rw [show t.1 - c.1 = (t.1 - c.1 - 1) + 1 by omega, Nat.pow_succ]
      congr 3
    have hexp2 : 2 ^ c.1 * (2 * 2 ^ (t.1 - c.1) * 2 ^ (k - t.1 - 1)) = 2 ^ k := by
      rw [← pow_succ' 2 (t.1 - c.1), ← pow_add, ← pow_add]; congr 1; omega
    cnotMat k c t = Matrix.reindex (finCongr hexp2) (finCongr hexp2)
      (kronMat (1 : Matrix (Fin (2 ^ c.1)) (Fin (2 ^ c.1)) ℂ)
        (kronMat
          (kronMat tauZero (1 : Matrix (Fin (2 ^ (t.1 - c.1))) (Fin (2 ^ (t.1 - c.1))) ℂ) +
            Matrix.reindex (finCongr hexp1.symm) (finCongr hexp1.symm)
              (kronMat tauThree
                (kronMat (1 : Matrix (Fin (2 ^ (t.1 - c.1 - 1))) (Fin (2 ^ (t.1 - c.1 - 1))) ℂ)
                  gateX)))
          (1 : Matrix (Fin (2 ^ (k - t.1 - 1))) (Fin (2 ^ (k - t.1 - 1))) ℂ))) := by
  intro hexp1 hexp2
  set M := 2 ^ (t.1 - c.1)
  set M' := 2 ^ (t.1 - c.1 - 1)
  set R := 2 ^ (k - t.1 - 1)
  have hM : M = 2 * M' := by dsimp [M, M']; rw [← pow_succ' 2 (t.1 - c.1 - 1)]; congr 1; omega
  have hexp_mr : M * R = 2 ^ (k - 1 - c.1) := by
    dsimp [M, R]; rw [← pow_add]; congr 1; omega
  have hexp_2mr : 2 * M * R = 2 ^ (k - c.1) := by
    rw [mul_assoc, hexp_mr, ← pow_succ' 2 (k - 1 - c.1)]; congr 1; omega
  have hgateX_iff : ∀ a b : Fin 2, gateX a b = if a.1 ≠ b.1 then 1 else 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp
  have hmid_eval : ∀ u v : Fin (2 * M),
      (kronMat tauZero (1 : Matrix (Fin M) (Fin M) ℂ) +
        Matrix.reindex (finCongr hexp1.symm) (finCongr hexp1.symm)
          (kronMat tauThree (kronMat (1 : Matrix (Fin M') (Fin M') ℂ) gateX))) u v =
      if (u.1 / M) % 2 = 0 ∧ (v.1 / M) % 2 = 0 ∧ u.1 % M = v.1 % M then 1
      else if (u.1 / M) % 2 = 1 ∧ (v.1 / M) % 2 = 1 ∧
          (u.1 % M) / 2 = (v.1 % M) / 2 ∧ (u.1 % M) % 2 ≠ (v.1 % M) % 2 then 1
      else 0 := fun u v ↦ by
    have hu_lt : u.1 < 2 * M := u.isLt; have hv_lt : v.1 < 2 * M := v.isLt
    have hu_div_lt : u.1 / M < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hv_div_lt : v.1 / M < 2 := Nat.div_lt_of_lt_mul (by omega)
    have h1 : kronMat tauZero (1 : Matrix (Fin M) (Fin M) ℂ) u v =
        if u.1 / M = 0 ∧ v.1 / M = 0 ∧ u.1 % M = v.1 % M then 1 else 0 := by
      have hud0 : u.divNat = 0 ↔ u.1 / M = 0 := by
        rw [Fin.ext_iff, Fin.coe_divNat, Fin.val_zero]
      have hvd0 : v.divNat = 0 ↔ v.1 / M = 0 := by
        rw [Fin.ext_iff, Fin.coe_divNat, Fin.val_zero]
      have humv : u.modNat = v.modNat ↔ u.1 % M = v.1 % M := by
        rw [Fin.ext_iff, Fin.coe_modNat, Fin.coe_modNat]
      have huv : (u.divNat = 0 ∧ v.divNat = 0) ∧ u.modNat = v.modNat ↔
          u.1 / M = 0 ∧ v.1 / M = 0 ∧ u.1 % M = v.1 % M := by
        rw [hud0, hvd0, humv, and_assoc]
      rw [kronMat_apply, tauZero_apply, Matrix.one_apply]
      by_cases ha : u.divNat = 0 ∧ v.divNat = 0 <;> by_cases hb : u.modNat = v.modNat
      · rw [ite_eq_left ha, ite_eq_left hb, one_mul, ite_eq_left (huv.mp ⟨ha, hb⟩)]
      · rw [ite_eq_right hb, mul_zero,
          ite_eq_right (fun h ↦ hb (huv.mpr h).2)]
      · rw [ite_eq_right ha, zero_mul,
          ite_eq_right (fun h ↦ ha (huv.mpr h).1)]
      · rw [ite_eq_right ha, zero_mul,
          ite_eq_right (fun h ↦ ha (huv.mpr h).1)]
    have h2 : Matrix.reindex (finCongr hexp1.symm) (finCongr hexp1.symm)
          (kronMat tauThree (kronMat (1 : Matrix (Fin M') (Fin M') ℂ) gateX)) u v =
        if u.1 / M = 1 ∧ v.1 / M = 1 ∧
            (u.1 % M) / 2 = (v.1 % M) / 2 ∧ (u.1 % M) % 2 ≠ (v.1 % M) % 2 then 1
        else 0 := by
      have hm2 : M' * 2 = M := by rw [mul_comm, ← hM]
      have hud : ((u.cast hexp1).divNat : Fin 2).1 = u.1 / M := by
        rw [Fin.coe_divNat, Fin.val_cast, show M' * 2 = M from hm2]
      have hvd : ((v.cast hexp1).divNat : Fin 2).1 = v.1 / M := by
        rw [Fin.coe_divNat, Fin.val_cast, show M' * 2 = M from hm2]
      have hum : (((u.cast hexp1).modNat).divNat : Fin M').1 = (u.1 % M) / 2 := by
        rw [Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, show M' * 2 = M from hm2]
      have hvm : (((v.cast hexp1).modNat).divNat : Fin M').1 = (v.1 % M) / 2 := by
        rw [Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, show M' * 2 = M from hm2]
      have hmu : (((u.cast hexp1).modNat).modNat : Fin 2).1 = (u.1 % M) % 2 := by
        rw [Fin.coe_modNat, Fin.coe_modNat, Fin.val_cast, show M' * 2 = M from hm2]
      have hmv : (((v.cast hexp1).modNat).modNat : Fin 2).1 = (v.1 % M) % 2 := by
        rw [Fin.coe_modNat, Fin.coe_modNat, Fin.val_cast, show M' * 2 = M from hm2]
      have htop : (u.cast hexp1).divNat = 1 ∧ (v.cast hexp1).divNat = 1 ↔
          u.1 / M = 1 ∧ v.1 / M = 1 := by
        rw [Fin.ext_iff, Fin.ext_iff, hud, hvd, Fin.val_one]
      have hmid : ((u.cast hexp1).modNat).divNat = ((v.cast hexp1).modNat).divNat ↔
          (u.1 % M) / 2 = (v.1 % M) / 2 := by
        rw [Fin.ext_iff, hum, hvm]
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, kronMat_apply, kronMat_apply,
        finCongr_symm_apply, finCongr_symm_apply, tauThree_apply, Matrix.one_apply, hgateX_iff,
        hmu, hmv]
      by_cases hA : (u.cast hexp1).divNat = 1 ∧ (v.cast hexp1).divNat = 1 <;>
        by_cases hB : ((u.cast hexp1).modNat).divNat = ((v.cast hexp1).modNat).divNat <;>
        by_cases hC : (u.1 % M) % 2 ≠ (v.1 % M) % 2
      · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, one_mul, one_mul,
          ite_eq_left ⟨(htop.mp hA).1, (htop.mp hA).2, hmid.mp hB, hC⟩]
      · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_right hC, one_mul, mul_zero,
          ite_eq_right (fun h ↦ hC h.2.2.2)]
      · rw [ite_eq_left hA, ite_eq_right hB, zero_mul, mul_zero,
          ite_eq_right (fun h ↦ hB (hmid.mpr h.2.2.1))]
      · rw [ite_eq_left hA, ite_eq_right hB, zero_mul, mul_zero,
          ite_eq_right (fun h ↦ hB (hmid.mpr h.2.2.1))]
      · rw [ite_eq_right hA, zero_mul, ite_eq_right (fun h ↦ hA (htop.mpr ⟨h.1, h.2.1⟩))]
      · rw [ite_eq_right hA, zero_mul, ite_eq_right (fun h ↦ hA (htop.mpr ⟨h.1, h.2.1⟩))]
      · rw [ite_eq_right hA, zero_mul, ite_eq_right (fun h ↦ hA (htop.mpr ⟨h.1, h.2.1⟩))]
      · rw [ite_eq_right hA, zero_mul, ite_eq_right (fun h ↦ hA (htop.mpr ⟨h.1, h.2.1⟩))]
    rw [Matrix.add_apply, h1, h2]
    have hdu := Nat.div_add_mod (u.1 / M) 2
    have hdv := Nat.div_add_mod (v.1 / M) 2
    rcases Nat.mod_two_eq_zero_or_one (u.1 / M) with hu_mod | hu_mod <;>
      rcases Nat.mod_two_eq_zero_or_one (v.1 / M) with hv_mod | hv_mod <;>
      rw [hu_mod, hv_mod]
    · have hu0 : u.1 / M = 0 := by omega
      have hv0 : v.1 / M = 0 := by omega
      by_cases hm : u.1 % M = v.1 % M <;> simp [hu0, hv0, hm]
    · have hu0 : u.1 / M = 0 := by omega
      have hv1 : v.1 / M = 1 := by omega
      simp [hu0, hv1]
    · have hu1 : u.1 / M = 1 := by omega
      have hv0 : v.1 / M = 0 := by omega
      simp [hu1, hv0]
    · have hu1 : u.1 / M = 1 := by omega
      have hv1 : v.1 / M = 1 := by omega
      by_cases hb : (u.1 % M) / 2 = (v.1 % M) / 2 ∧ (u.1 % M) % 2 ≠ (v.1 % M) % 2 <;>
        simp [hu1, hv1, hb]
  ext i j
  rw [cnotMat_apply, ite_eq_right (Fin.ne_of_val_ne (by omega)),
    threeKron_apply hexp2 _ (by positivity) i j, hmid_eval]
  have hi := i.isLt; have hj := j.isLt
  have hu_mod : ((i.1 / R) % (2 * M)) % M = (i.1 / R) % M :=
    Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩
  have hv_mod : ((j.1 / R) % (2 * M)) % M = (j.1 / R) % M :=
    Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩
  have hu_div : (((i.1 / R) % (2 * M)) / M) % 2 = (i.1 / (M * R)) % 2 := by
    have hm : (i.1 / R) % (2 * M) = (i.1 / R) % (M * 2) := by rw [mul_comm 2 M]
    rw [hm, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_comm R M]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have hv_div : (((j.1 / R) % (2 * M)) / M) % 2 = (j.1 / (M * R)) % 2 := by
    have hm : (j.1 / R) % (2 * M) = (j.1 / R) % (M * 2) := by rw [mul_comm 2 M]
    rw [hm, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_comm R M]
    exact Nat.mod_mod_of_dvd _ (by decide)
  rw [hu_mod, hv_mod, hu_div, hv_div]
  have htop_iff : i.1 / (2 * M * R) = j.1 / (2 * M * R) ↔
      ∀ b, k - c.1 ≤ b → i.1.testBit b = j.1.testBit b := by
    rw [hexp_2mr, div_two_pow_eq_iff]
    constructor
    · intro h b hb; have := h (b - (k - c.1)); rwa [Nat.sub_add_cancel hb] at this
    · intro h b; exact h (b + (k - c.1)) (by omega)
  have hbot_iff : i.1 % R = j.1 % R ↔
      ∀ b < k - 1 - t.1, i.1.testBit b = j.1.testBit b := by
    have hsub : k - t.1 - 1 = k - 1 - t.1 := by omega
    dsimp [R]; rw [hsub]; exact mod_two_pow_eq_iff
  have hmidM_iff : (i.1 / R) % M = (j.1 / R) % M ↔
      ∀ b, k - 1 - t.1 ≤ b → b < k - 1 - c.1 → i.1.testBit b = j.1.testBit b := by
    dsimp [R, M]; rw [div_mod_two_pow_eq_iff]
    have hadd : k - t.1 - 1 + (t.1 - c.1) = k - 1 - c.1 := by omega
    have hsub : k - t.1 - 1 = k - 1 - t.1 := by omega
    rw [hadd, hsub]
  have hmidM'_iff : ((i.1 / R) % M) / 2 = ((j.1 / R) % M) / 2 ↔
      ∀ b, k - t.1 ≤ b → b < k - 1 - c.1 → i.1.testBit b = j.1.testBit b := by
    have hdiv2 : ∀ x, ((x / R) % M) / 2 = (x / (2 * R)) % M' := fun x ↦ by
      rw [hM, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_comm R 2]
    rw [hdiv2 i.1, hdiv2 j.1]
    have h2R : 2 * R = 2 ^ (k - t.1) := by
      dsimp [R]; rw [← pow_succ' 2 (k - t.1 - 1)]; congr 1; omega
    dsimp [M']; rw [h2R, div_mod_two_pow_eq_iff]
    have hadd : k - t.1 + (t.1 - c.1 - 1) = k - 1 - c.1 := by omega
    rw [hadd]
  have htbit_iff : ((i.1 / R) % M) % 2 ≠ ((j.1 / R) % M) % 2 ↔
      i.1.testBit (k - 1 - t.1) ≠ j.1.testBit (k - 1 - t.1) := by
    have hmod2 : ∀ x, ((x / R) % M) % 2 = (x / R) % 2 := fun x ↦ by
      rw [hM]; exact Nat.mod_mod_of_dvd _ ⟨M', by ring⟩
    rw [hmod2 i.1, hmod2 j.1]
    have htb : ∀ x, Nat.testBit x (k - 1 - t.1) = decide ((x / R) % 2 = 1) := fun x ↦ by
      have hsub : k - t.1 - 1 = k - 1 - t.1 := by omega
      dsimp [R]; rw [← hsub, Nat.testBit_eq_decide_div_mod_eq]
    rw [htb i.1, htb j.1]
    rcases Nat.mod_two_eq_zero_or_one (i.1 / R) with hi2 | hi2 <;>
      rcases Nat.mod_two_eq_zero_or_one (j.1 / R) with hj2 | hj2 <;>
      rw [hi2, hj2] <;> decide
  have hcbit : ∀ x, Nat.testBit x (k - 1 - c.1) = decide ((x / (M * R)) % 2 = 1) := fun x ↦ by
    rw [hexp_mr, Nat.testBit_eq_decide_div_mod_eq]
  have htest_eq : ∀ x y : ℕ, x = y ↔ ∀ b, x.testBit b = y.testBit b :=
    fun x y ↦ ⟨fun h b ↦ h ▸ rfl, Nat.eq_of_testBit_eq⟩
  by_cases hjb : j.1.testBit (k - 1 - c.1) = true
  · have hj1 : (j.1 / (M * R)) % 2 = 1 :=
      decide_eq_true_eq.mp ((hcbit j.1).symm.trans hjb)
    rw [ite_eq_left hjb]
    have hij_iff : i.1 = j.1 ^^^ 2 ^ (k - 1 - t.1) ↔
        (i.1 / (2 * M * R) = j.1 / (2 * M * R) ∧ i.1 % R = j.1 % R) ∧
        (i.1 / (M * R)) % 2 = 1 ∧ (j.1 / (M * R)) % 2 = 1 ∧
        ((i.1 / R) % M) / 2 = ((j.1 / R) % M) / 2 ∧
        ((i.1 / R) % M) % 2 ≠ ((j.1 / R) % M) % 2 := by
      rw [htop_iff, hbot_iff, hmidM'_iff, htbit_iff, htest_eq]
      constructor
      · intro h
        have hbit : ∀ b, i.1.testBit b = (j.1.testBit b ^^ decide (b = k - 1 - t.1)) := fun b ↦ by
          rw [h b, Nat.testBit_xor, Nat.testBit_two_pow,
            decide_eq_decide.mpr (eq_comm : (b = k - 1 - t.1) ↔ (k - 1 - t.1 = b))]
        have hi1 : (i.1 / (M * R)) % 2 = 1 := by
          have hdec : decide (k - 1 - c.1 = k - 1 - t.1) = false :=
            decide_eq_false (by omega)
          have hib : i.1.testBit (k - 1 - c.1) = true := by
            rw [hbit (k - 1 - c.1), hjb, hdec]; decide
          exact decide_eq_true_eq.mp ((hcbit i.1).symm.trans hib)
        refine ⟨⟨fun b hb ↦ by
            have hdec : decide (b = k - 1 - t.1) = false := decide_eq_false (by omega)
            rw [hbit b, hdec, Bool.xor_false],
          fun b hb ↦ by
            have hdec : decide (b = k - 1 - t.1) = false := decide_eq_false (by omega)
            rw [hbit b, hdec, Bool.xor_false]⟩,
          hi1, hj1,
          fun b hb1 hb2 ↦ by
            have hdec : decide (b = k - 1 - t.1) = false := decide_eq_false (by omega)
            rw [hbit b, hdec, Bool.xor_false],
          by rw [hbit (k - 1 - t.1), decide_eq_true rfl, Bool.xor_true]; exact Bool.not_ne_self _⟩
      · rintro ⟨⟨htop, hbot⟩, hi1, _, hmid, htne⟩ b
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hbk : b < k
        · by_cases hb_top : k - c.1 ≤ b
          · rw [htop b hb_top, decide_eq_false (by omega), Bool.xor_false]
          · by_cases hb_c : b = k - 1 - c.1
            · subst hb_c
              have hib : i.1.testBit (k - 1 - c.1) = true := by
                have hcb := hcbit i.1
                rw [hi1, decide_eq_true rfl] at hcb
                exact hcb
              rw [hib, hjb, decide_eq_false (by omega), Bool.xor_false]
            · by_cases hb_mid : k - t.1 ≤ b
              · rw [hmid b hb_mid (by omega), decide_eq_false (by omega), Bool.xor_false]
              · by_cases hb_t : b = k - 1 - t.1
                · subst hb_t
                  rw [decide_eq_true rfl, Bool.xor_true]
                  cases hi_b : i.1.testBit (k - 1 - t.1) <;>
                    cases hj_b : j.1.testBit (k - 1 - t.1)
                  · exact False.elim (htne (hi_b.trans hj_b.symm))
                  · rfl
                  · rfl
                  · exact False.elim (htne (hi_b.trans hj_b.symm))
                · rw [hbot b (by omega), decide_eq_false (Ne.symm hb_t), Bool.xor_false]
        · have hi_out : i.1.testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
          have hj_out : j.1.testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hi_out, hj_out, decide_eq_false (by omega), Bool.xor_false]
    have hne0 : ¬((i.1 / (M * R)) % 2 = 0 ∧ (j.1 / (M * R)) % 2 = 0 ∧
        (i.1 / R) % M = (j.1 / R) % M) := fun h ↦ absurd h.2.1 (by omega)
    by_cases hc : i.1 = j.1 ^^^ 2 ^ (k - 1 - t.1)
    · have hr := hij_iff.mp hc
      rw [ite_eq_left hc, ite_eq_left ⟨hr.1.1, hr.1.2⟩, ite_eq_right hne0,
        ite_eq_left ⟨hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩]
    · have hr := mt hij_iff.mpr hc
      rw [ite_eq_right hc, ite_eq_right hne0]
      by_cases h1 : i.1 / (2 * M * R) = j.1 / (2 * M * R) ∧ i.1 % R = j.1 % R
      · rw [ite_eq_left h1,
          ite_eq_right (fun h ↦ hr ⟨h1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩)]
      · rw [ite_eq_right h1]
  · have hjb_f : j.1.testBit (k - 1 - c.1) = false := Bool.eq_false_iff.mpr hjb
    have hj0 : (j.1 / (M * R)) % 2 = 0 := by
      have hcb := (hcbit j.1).symm.trans hjb_f
      have hlt := Nat.mod_lt (j.1 / (M * R)) (by decide : 0 < 2)
      by_contra hne
      have h1' : (j.1 / (M * R)) % 2 = 1 := by omega
      rw [h1'] at hcb; cases hcb
    rw [ite_eq_right (by simp [hjb_f])]
    have hij_iff : i = j ↔
        (i.1 / (2 * M * R) = j.1 / (2 * M * R) ∧ i.1 % R = j.1 % R) ∧
        (i.1 / (M * R)) % 2 = 0 ∧ (j.1 / (M * R)) % 2 = 0 ∧
        (i.1 / R) % M = (j.1 / R) % M := by
      rw [Fin.ext_iff, htest_eq, htop_iff, hbot_iff, hmidM_iff]
      constructor
      · intro h
        have hi0 : (i.1 / (M * R)) % 2 = 0 := by
          have hib : i.1.testBit (k - 1 - c.1) = false := (h (k - 1 - c.1)).trans hjb_f
          have hcb := (hcbit i.1).symm.trans hib
          have hlt := Nat.mod_lt (i.1 / (M * R)) (by decide : 0 < 2)
          by_contra hne
          have h1' : (i.1 / (M * R)) % 2 = 1 := by omega
          rw [h1'] at hcb; cases hcb
        exact ⟨⟨fun b _ ↦ h b, fun b _ ↦ h b⟩, hi0, hj0, fun b _ _ ↦ h b⟩
      · rintro ⟨⟨htop, hbot⟩, hi0, _, hmid⟩ b
        by_cases hbk : b < k
        · by_cases hb_top : k - c.1 ≤ b
          · exact htop b hb_top
          · by_cases hb_c : b = k - 1 - c.1
            · subst hb_c
              have hib : i.1.testBit (k - 1 - c.1) = false := by
                rw [hcbit i.1]; simp [hi0]
              exact hib.trans hjb_f.symm
            · by_cases hb_mid : k - 1 - t.1 ≤ b
              · exact hmid b hb_mid (by omega)
              · exact hbot b (by omega)
        · have hi_out : i.1.testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
          have hj_out : j.1.testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
          exact hi_out.trans hj_out.symm
    by_cases hc : i = j
    · have hr := hij_iff.mp hc
      rw [ite_eq_left hc, ite_eq_left ⟨hr.1.1, hr.1.2⟩,
        ite_eq_left ⟨hr.2.1, ⟨hr.2.2.1, hr.2.2.2⟩⟩]
    · have hr := mt hij_iff.mpr hc
      rw [ite_eq_right hc]
      by_cases h1 : i.1 / (2 * M * R) = j.1 / (2 * M * R) ∧ i.1 % R = j.1 % R
      · rw [ite_eq_left h1, ite_eq_right (fun h ↦ hr ⟨h1, h.1, h.2.1, h.2.2⟩),
          ite_eq_right (fun h ↦ absurd h.2.1 (by omega))]
      · rw [ite_eq_right h1]

@[simp, grind =] theorem kronEmbed_apply (d : ℕ) (n : Fin d → ℕ) (i : Fin d)
    (M : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) (a b : Fin (2 ^ ∑ j, n j)) :
    kronEmbed d n i M a b =
      if a.1 / (2 ^ n i * 2 ^ ∑ j with j < i, n j) =
           b.1 / (2 ^ n i * 2 ^ ∑ j with j < i, n j) ∧
         a.1 % 2 ^ ∑ j with j < i, n j = b.1 % 2 ^ ∑ j with j < i, n j then
        M ⟨(a.1 / 2 ^ ∑ j with j < i, n j) % 2 ^ n i, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
          ⟨(b.1 / 2 ^ ∑ j with j < i, n j) % 2 ^ n i, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      else 0 := by
  rw [kronEmbed_def]; exact threeKron_apply _ M (Nat.two_pow_pos _) a b

theorem kronEmbed_one (d : ℕ) (n : Fin d → ℕ) (i : Fin d) : kronEmbed d n i 1 = 1 := by
  rw [kronEmbed_def, kronMat_one_one, kronMat_one_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

theorem kronEmbed_mul (d : ℕ) (n : Fin d → ℕ) (i : Fin d)
    (A B : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) :
    kronEmbed d n i (A * B) = kronEmbed d n i A * kronEmbed d n i B := by
  rw [kronEmbed_def, kronEmbed_def, kronEmbed_def]
  let e := finCongr (kronEmbed_exp_eq n i)
  change Matrix.reindexRingEquiv ℂ e _ =
    Matrix.reindexRingEquiv ℂ e _ * Matrix.reindexRingEquiv ℂ e _
  rw [← map_mul]; congr 1
  rw [← kronMat_mul, ← kronMat_mul, Matrix.mul_one, Matrix.one_mul]

theorem kronEmbed_conjTranspose (d : ℕ) (n : Fin d → ℕ) (i : Fin d)
    (M : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) :
    (kronEmbed d n i M)ᴴ = kronEmbed d n i Mᴴ := by
  rw [kronEmbed_def, kronEmbed_def, Matrix.conjTranspose_reindex, kronMat_conjTranspose,
    kronMat_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_one]

theorem kronEmbed_mem_unitaryGroup {d : ℕ} {n : Fin d → ℕ} {i : Fin d}
    {M : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin (2 ^ n i)) ℂ) :
    kronEmbed d n i M ∈ Matrix.unitaryGroup (Fin (2 ^ ∑ j, n j)) ℂ := by
  rw [kronEmbed_def]
  exact reindex_mem_unitaryGroup _
    (kronMat_mem_unitaryGroup (one_mem _) (kronMat_mem_unitaryGroup hM (one_mem _)))

@[simp] theorem kronEmbed_zero (d : ℕ) (n : Fin d → ℕ) (i : Fin d) :
    kronEmbed d n i 0 = 0 := by
  ext a b; simp

theorem kronEmbed_add (d : ℕ) (n : Fin d → ℕ) (i : Fin d)
    (A B : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) :
    kronEmbed d n i (A + B) = kronEmbed d n i A + kronEmbed d n i B := by
  ext a b; simp only [kronEmbed_apply, Matrix.add_apply]; split_ifs <;> simp

theorem kronEmbed_smul (d : ℕ) (n : Fin d → ℕ) (i : Fin d) (c : ℂ)
    (A : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) :
    kronEmbed d n i (c • A) = c • kronEmbed d n i A := by
  ext a b; simp only [kronEmbed_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem kronEmbed_sum {ι : Type*} (d : ℕ) (n : Fin d → ℕ) (i : Fin d) (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) :
    kronEmbed d n i (∑ j ∈ s, f j) = ∑ j ∈ s, kronEmbed d n i (f j) := by
  induction s using Finset.cons_induction with
  | empty => simp [kronEmbed_zero]
  | cons a s ha ih => simp [kronEmbed_add, ih]

end Papers.arxiv_2601_06370
