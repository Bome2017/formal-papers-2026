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

public import Papers.arxiv_2601_06370.Decompositions
public import Papers.arxiv_2601_06370.Complexity

/-!
# Main Theorems and Resource Complexity Bounds (Sections 4, 6.1, and Appendix A)

Formalization of:
- Appendix A Eq. `tau_3` (`tauOne_tensorPow_lcu`, `tauTwo_tensorPow_lcu`) and Eq. `tau_6` circuit
  realization and resource bounds (`tauWordCircuit_matrix`, `appendixA_tauWord_lcu_cost`),
- Matrix realizations and gate/depth bounds for `cMinusDirtyCircuit`, `dirCircuit`, `perCircuit`,
  and `nrCircuit`,
- Lemma 6.1 (`lm1DLCU`) and Lemma 6.2 (`HD_lem`, ancilla-free via borrowed-coordinate qubits),
- Theorems 4.1--4.3 (`thm1`, `thm2`, `thm3`) and their accompanying remarks.
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups InnerProductSpace

/-! ### 1. Appendix A `tau_3` LCU Identities (`tauOne` and `tauTwo`) -/

private lemma pauliX_mul_lastZ_eq {n : ℕ} (hn : 1 ≤ n) :
    pauliX n * lastZ n = -(lastZ n * pauliX n) := by
  have hn0 : n ≠ 0 := by omega
  set M := 2 ^ (n - 1)
  have heven2 : (2 ^ n : ℕ) = 2 * M := by
    cases n with
    | zero => omega
    | succ m => simp [M, Nat.pow_succ']
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i),
    Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · have hi := i.isLt; have hj := j.isLt
    have hri : i.1 + (Fin.rev i).1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
    have hrj : (Fin.rev j).1 + j.1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
    rw [pauliX_apply, ite_eq_left hri, one_mul, pauliX_apply, ite_eq_left hrj, mul_one,
      lastZ_apply, ite_eq_right hn0, lastZ_apply, ite_eq_right hn0]
    by_cases hij : Fin.rev i = j
    · have hij' : i = Fin.rev j :=
        Fin.ext (by rw [Fin.val_rev]; rw [Fin.ext_iff, Fin.val_rev] at hij; omega)
      rw [ite_eq_left hij, ite_eq_left hij']
      have hiv : i.1 + (Fin.rev i).1 + 1 = 2 * M := by rw [Fin.val_rev]; omega
      rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
      · have hne : ¬(i.1 % 2 = 1) := by omega
        have hm' : (Fin.rev i).1 % 2 = 1 := by omega
        rw [ite_eq_left hm', ite_eq_right hne]
      · have hne' : ¬((Fin.rev i).1 % 2 = 1) := by omega
        rw [ite_eq_right hne', ite_eq_left hm]; norm_num
    · have hij' : i ≠ Fin.rev j :=
        fun h ↦ hij (Fin.ext (by rw [Fin.val_rev]; rw [Fin.ext_iff, Fin.val_rev] at h; omega))
      simp only [hij, hij', ite_false, neg_zero]
  · intro k _ hk; have hj := j.isLt
    have hne : k.1 + j.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
    rw [pauliX_apply, ite_eq_right hne, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro k _ hk; have hi := i.isLt
    have hne : i.1 + k.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
    rw [pauliX_apply, ite_eq_right hne, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma cMinusMat_mul_pauliX_eq (n : ℕ) :
    cMinusMat n * pauliX n = pauliX n * cMinusMat n := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j),
    Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · have hi := i.isLt; have hj := j.isLt
    have hri : i.1 + (Fin.rev i).1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
    have hrj : (Fin.rev j).1 + j.1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
    rw [pauliX_apply, ite_eq_left hrj, mul_one, pauliX_apply, ite_eq_left hri, one_mul,
      cMinusMat_apply, cMinusMat_apply]
    have hiff : (i.1 + (Fin.rev j).1 + 1 = 2 ^ n) ↔ ((Fin.rev i).1 + j.1 + 1 = 2 ^ n) := by
      rw [Fin.val_rev, Fin.val_rev]; omega
    have h0 : (i.1 = 0 ∨ i.1 + 1 = 2 ^ n) ↔
        ((Fin.rev i).1 = 0 ∨ (Fin.rev i).1 + 1 = 2 ^ n) := by rw [Fin.val_rev]; omega
    simp_rw [hiff, h0]
  · intro k _ hk; have hi := i.isLt
    have hne : i.1 + k.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
    rw [pauliX_apply, ite_eq_right hne, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro k _ hk; have hj := j.isLt
    have hne : k.1 + j.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
    rw [pauliX_apply, ite_eq_right hne, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- 4-term LCU decomposition of $\tau_1^{\otimes n}$ (Appendix A Eq. `tau_3`). -/
theorem tauOne_tensorPow_lcu {n : ℕ} (hn : 1 ≤ n) :
    tensorPow tauOne n =
      (1 / 4 : ℂ) • (cMinusMat n + pauliX n -
        cMinusMat n * lastZ n + lastZ n * pauliX n) := by
  rw [← tauZero_mul_gateX, tensorPow_mul, ← pauliX_def, tauZero_tensorPow_lcu hn, Matrix.smul_mul]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_assoc, pauliI_def, Matrix.one_mul]
  have h1 : pauliX n * (cMinusMat n * pauliX n) = cMinusMat n := by
    rw [cMinusMat_mul_pauliX_eq, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]
  have h2 : pauliX n * (cMinusMat n * (lastZ n * pauliX n)) = -(cMinusMat n * lastZ n) := by
    have hcom : lastZ n * pauliX n = -(pauliX n * lastZ n) := by
      rw [pauliX_mul_lastZ_eq hn, neg_neg]
    rw [hcom, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc (pauliX n) (cMinusMat n),
      ← cMinusMat_mul_pauliX_eq, Matrix.mul_assoc (cMinusMat n) (pauliX n),
      ← Matrix.mul_assoc (pauliX n) (pauliX n), pauliX_mul_self, Matrix.one_mul]
  rw [h1, h2]; abel

/-- 4-term LCU decomposition of $\tau_2^{\otimes n}$ (Appendix A Eq. `tau_3`). -/
theorem tauTwo_tensorPow_lcu {n : ℕ} (hn : 1 ≤ n) :
    tensorPow tauTwo n =
      (1 / 4 : ℂ) • (cMinusMat n + pauliX n +
        cMinusMat n * lastZ n + pauliX n * lastZ n) := by
  rw [← gateX_mul_tauZero, tensorPow_mul, ← pauliX_def, tauZero_tensorPow_lcu hn, Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, pauliI_def, Matrix.mul_one, pauliX_mul_self,
    Matrix.one_mul]

/-! ### 2. Matrix Realizations & Counts for `cMinusDirtyCircuit`, `dirCircuit`, `perCircuit`,
`nrCircuit`, `tauWordCircuit` -/

private lemma ActsAsSystem.nil (n : ℕ) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary
      ([] : List (QuantumInformation.ElementaryGate (n + 1)))) (pauliI n) := by
  rw [ActsAsSystem_def]; intro x y g g'
  rw [QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.coe_refl, id_eq,
    QuantumInformation.inner_ket_ket, pauliI_apply]
  simp_rw [(QuantumInformation.qubitIndexEquiv n).injective.eq_iff]
  have heq : ancillaExtendBool y g' = ancillaExtendBool x g ↔ y = x ∧ g' = g := by
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
    · simpa using congrFun h i.castSucc
    · simpa using congrFun h (Fin.last n)
  by_cases hgg : g' = g <;> by_cases hyx : y = x
  · rw [ite_eq_left (heq.mpr ⟨hyx, hgg⟩), ite_eq_left hgg, ite_eq_left hyx]
  · rw [ite_eq_right (fun h ↦ hyx (heq.mp h).1), ite_eq_left hgg, ite_eq_right hyx]
  · rw [ite_eq_right (fun h ↦ hgg (heq.mp h).2), ite_eq_right hgg]
  · rw [ite_eq_right (fun h ↦ hgg (heq.mp h).2), ite_eq_right hgg]

private lemma pauliXMask_apply_equiv (n : ℕ) (b : Fin n → Bool) (i j : Fin (2 ^ n)) :
    pauliXMask n b i j =
      if i = QuantumInformation.qubitIndexEquiv n
          (fun q ↦ xor ((QuantumInformation.qubitIndexEquiv n).symm j q) (b q))
      then 1 else 0 := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega)
    have hq : QuantumInformation.qubitIndexEquiv 0
        (fun q ↦ xor ((QuantumInformation.qubitIndexEquiv 0).symm j q) (b q)) = 0 :=
      Fin.ext (by omega)
    subst hi; subst hj; rw [pauliXMask_zero, hq, Matrix.one_apply_eq, ite_eq_left rfl]
  | succ k ih =>
    rw [pauliXMask_succ]
    let e := finCongr (Nat.pow_succ (n := 2) (m := k))
    let i' : Fin (2 ^ k * 2) := e i
    let j' : Fin (2 ^ k * 2) := e j
    change kronMat (pauliXMask k (fun q ↦ b q.castSucc))
      (if b (Fin.last k) then gateX else gateI) i' j' = _
    rw [kronMat_apply, ih]
    have hdiv_symm : ∀ (x : Fin (2 ^ (k + 1))) (m : Fin k),
        (QuantumInformation.qubitIndexEquiv (k + 1)).symm x m.castSucc =
          (QuantumInformation.qubitIndexEquiv k).symm (e x).divNat m := fun x m ↦ by
      rw [QuantumInformation.qubitIndexEquiv_symm_testBit,
        QuantumInformation.qubitIndexEquiv_symm_testBit, Fin.coe_divNat,
        show (e x).1 = x.1 from rfl,
        show k + 1 - 1 - m.castSucc.1 = (k - 1 - m.1) + 1 by simp; omega,
        Nat.testBit_succ]
    have hmod_symm : ∀ (x : Fin (2 ^ (k + 1))),
        (QuantumInformation.qubitIndexEquiv (k + 1)).symm x (Fin.last k) =
          decide (((e x).modNat : Fin 2) = 1) := fun x ↦ by
      rw [QuantumInformation.qubitIndexEquiv_symm_testBit, Fin.val_last,
        show k + 1 - 1 - k = 0 by omega, Nat.testBit_zero]
      simp only [Fin.ext_iff, Fin.coe_modNat, Fin.val_one, show (e x).1 = x.1 from rfl]
    have hiff : (i = QuantumInformation.qubitIndexEquiv (k + 1)
          (fun q ↦ xor ((QuantumInformation.qubitIndexEquiv (k + 1)).symm j q) (b q))) ↔
        (i'.divNat = QuantumInformation.qubitIndexEquiv k
            (fun m ↦ xor ((QuantumInformation.qubitIndexEquiv k).symm j'.divNat m)
              (b m.castSucc)) ∧
          decide ((i'.modNat : Fin 2) = 1) =
            xor (decide ((j'.modNat : Fin 2) = 1)) (b (Fin.last k))) := by
      rw [← (QuantumInformation.qubitIndexEquiv (k + 1)).symm.injective.eq_iff,
        Equiv.symm_apply_apply, funext_iff, Fin.forall_fin_succ',
        ← (QuantumInformation.qubitIndexEquiv k).symm.injective.eq_iff,
        Equiv.symm_apply_apply, funext_iff]
      simp only [hdiv_symm, hmod_symm]; rfl
    by_cases htop : i'.divNat = QuantumInformation.qubitIndexEquiv k
        (fun m ↦ xor ((QuantumInformation.qubitIndexEquiv k).symm j'.divNat m) (b m.castSucc))
    · rw [ite_eq_left htop, one_mul]
      have hgate : (if b (Fin.last k) then gateX else gateI) i'.modNat j'.modNat =
          if decide ((i'.modNat : Fin 2) = 1) =
              xor (decide ((j'.modNat : Fin 2) = 1)) (b (Fin.last k)) then 1 else 0 := by
        obtain ⟨mi, hmi⟩ : ∃ mi, i'.modNat = mi := ⟨_, rfl⟩
        obtain ⟨mj, hmj⟩ : ∃ mj, j'.modNat = mj := ⟨_, rfl⟩
        rw [hmi, hmj]
        cases b (Fin.last k) <;> fin_cases mi <;> fin_cases mj <;> simp
      rw [hgate]
      by_cases hbot : decide ((i'.modNat : Fin 2) = 1) =
          xor (decide ((j'.modNat : Fin 2) = 1)) (b (Fin.last k))
      · rw [ite_eq_left hbot, ite_eq_left (hiff.mpr ⟨htop, hbot⟩)]
      · rw [ite_eq_right hbot, ite_eq_right (fun h ↦ hbot (hiff.mp h).2)]
    · rw [ite_eq_right htop, zero_mul, ite_eq_right (fun h ↦ htop (hiff.mp h).1)]

theorem pauliXMaskCircuit_matrix (n : ℕ) (b : Fin n → Bool) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (pauliXMaskCircuit n b)).toLinearMap =
      pauliXMask n b := by
  ext i j
  rw [qubitOpToMatrix_of_isClassical (pauliXMaskCircuit_isClassical n b), pauliXMask_apply_equiv]
  simp_rw [pauliXMaskCircuit_equiv]

private lemma negLastZCircuit_matrix {n : ℕ} (hn : 1 ≤ n) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (negLastZCircuit n)).toLinearMap =
      -lastZ n := by
  have hn0 : 0 < n := by omega
  have hneg : negLastZCircuit n =
      [.x ⟨n - 1, by omega⟩] ++ [.z ⟨n - 1, by omega⟩] ++ [.x ⟨n - 1, by omega⟩] := by
    rw [negLastZCircuit_def, dite_eq_left hn0]; rfl
  rw [hneg, qubitOpToMatrix_elemCircuit_append, qubitOpToMatrix_elemCircuit_append]
  have hx : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary ([.x ⟨n - 1, by omega⟩] :
        List (QuantumInformation.ElementaryGate n))).toLinearMap = lastX n := by
    have hm := lastXCircuit_matrix n
    rwa [lastXCircuit_def, dite_eq_left hn0] at hm
  have hz : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary ([.z ⟨n - 1, by omega⟩] :
        List (QuantumInformation.ElementaryGate n))).toLinearMap = lastZ n := by
    have hm := lastZCircuit_matrix n
    rwa [lastZCircuit_def, dite_eq_left hn0] at hm
  rw [hx, hz]
  ext i j; rw [Matrix.neg_apply, Matrix.mul_apply]
  have hi := i.isLt; have hj := j.isLt
  let k : Fin (2 ^ n) := ⟨i.1 ^^^ 1, Nat.xor_lt_two_pow hi (by
    have : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    omega)⟩
  have htwo : ∀ m : ℕ, (2 * m) ^^^ 1 = 2 * m + 1 := fun m ↦ by
    apply Nat.eq_of_testBit_eq; rintro (_ | b)
    · simp [Nat.testBit_zero]
    · have h1b : (1 : ℕ).testBit (b + 1) = false := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      rw [Nat.testBit_xor, h1b, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
        Nat.mul_div_right _ (by decide), show (2 * m + 1) / 2 = m by omega]
  have hk_div_mod : k.1 / 2 = i.1 / 2 ∧ k.1 % 2 ≠ i.1 % 2 := by
    have := Nat.div_add_mod i.1 2
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · have hx1 : k.1 = 2 * (i.1 / 2) + 1 := by
        dsimp [k]; conv_lhs => rw [show i.1 = 2 * (i.1 / 2) by omega, htwo]
      omega
    · have hxx : (2 * (i.1 / 2)) ^^^ 1 ^^^ 1 = 2 * (i.1 / 2) := by
        apply Nat.eq_of_testBit_eq; intro b; simp [Nat.testBit_xor]
      have hx0 : k.1 = 2 * (i.1 / 2) := by
        dsimp [k]; conv_lhs => rw [show i.1 = 2 * (i.1 / 2) + 1 by omega, ← htwo, hxx]
      omega
  have hlx : ∀ b : Fin (2 ^ n), lastX n i b = if b = k then 1 else 0 := fun b ↦ by
    rw [lastX_apply, ite_eq_right (by omega)]
    have := Nat.div_add_mod i.1 2; have := Nat.div_add_mod b.1 2; have := Nat.div_add_mod k.1 2
    have hiff : (i.1 / 2 = b.1 / 2 ∧ i.1 % 2 ≠ b.1 % 2) ↔ b = k := by
      rw [Fin.ext_iff]; constructor <;> intro <;> omega
    rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  rw [Finset.sum_eq_single k]
  · rw [hlx k, ite_eq_left rfl, one_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [lastZ_apply, ite_eq_right hn0.ne', ite_eq_left rfl, lastX_apply,
        ite_eq_right hn0.ne']
      have := Nat.div_add_mod i.1 2; have := Nat.div_add_mod j.1 2; have := Nat.div_add_mod k.1 2
      have hiff : (k.1 / 2 = j.1 / 2 ∧ k.1 % 2 ≠ j.1 % 2) ↔ i = j := by
        rw [Fin.ext_iff]; constructor <;> intro <;> omega
      rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl), lastZ_apply,
        ite_eq_right hn0.ne']
      by_cases hij : i = j
      · subst hij; rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
        · have hkm : k.1 % 2 = 1 := by omega
          simp [hm, hkm]
        · have hkm : k.1 % 2 = 0 := by omega
          simp [hm, hkm]
      · simp [hij]
    · intro x _ hxk; rw [lastZ_apply, ite_eq_right hn0.ne', ite_eq_right hxk.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro x _ hxk; rw [hlx x, ite_eq_right hxk, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma elemCircuitUnitary_trans₃ {m : ℕ}
    (a b c : List (QuantumInformation.ElementaryGate m)) :
    ((QuantumInformation.elemCircuitUnitary a).trans
        (QuantumInformation.elemCircuitUnitary b)).trans
      (QuantumInformation.elemCircuitUnitary c) =
      QuantumInformation.elemCircuitUnitary (a ++ b ++ c) := by
  simp only [QuantumInformation.elemCircuitUnitary_append]

private lemma firstX_b_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
      (firstXCircuit n ++ bCircuit n)).toLinearMap = bMat n * firstX n := by
  rw [qubitOpToMatrix_elemCircuit_append, firstXCircuit_matrix, bCircuit_matrix]

private lemma firstX_b_firstX_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
      (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)).toLinearMap =
      firstX n * bMat n * firstX n := by
  rw [qubitOpToMatrix_elemCircuit_append, firstX_b_matrix, firstXCircuit_matrix, Matrix.mul_assoc]

private lemma firstXCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (firstXCircuit n) = 0 ∧
      QuantumInformation.elemCountZ (firstXCircuit n) = 0 ∧
      QuantumInformation.elemCountX (firstXCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountCX (firstXCircuit n) = 0 ∧
      QuantumInformation.elemCountToffoli (firstXCircuit n) = 0 := by
  rw [firstXCircuit_def]; split_ifs <;> simp

private lemma firstX_b_append_counts (n : ℕ)
    (gs : List (QuantumInformation.ElementaryGate n)) :
    QuantumInformation.elemCountH (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ gs)) = QuantumInformation.elemCountH gs ∧
      QuantumInformation.elemCountZ (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ gs)) = QuantumInformation.elemCountZ gs ∧
      QuantumInformation.elemCountX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ gs)) ≤ 1 + QuantumInformation.elemCountX gs ∧
      QuantumInformation.elemCountCX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ gs)) = (n - 1) + QuantumInformation.elemCountCX gs ∧
      QuantumInformation.elemCountToffoli (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ gs)) = QuantumInformation.elemCountToffoli gs := by
  obtain ⟨fh, fz, fx, fcx, ft⟩ := firstXCircuit_counts n
  obtain ⟨bh, bz, bx, bcx, bt⟩ := bCircuit_counts n
  simp only [QuantumInformation.elemCountH_embedElemCircuit,
    QuantumInformation.elemCountZ_embedElemCircuit,
    QuantumInformation.elemCountX_embedElemCircuit,
    QuantumInformation.elemCountCX_embedElemCircuit,
    QuantumInformation.elemCountToffoli_embedElemCircuit,
    QuantumInformation.elemCountH_append, QuantumInformation.elemCountZ_append,
    QuantumInformation.elemCountX_append, QuantumInformation.elemCountCX_append,
    QuantumInformation.elemCountToffoli_append,
    fh, fz, fcx, ft, bh, bz, bx, bcx, bt]
  omega

private lemma firstX_b_counts (n : ℕ) :
    QuantumInformation.elemCountH (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n)) ≤ 1 ∧
      QuantumInformation.elemCountCX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n)) = n - 1 ∧
      QuantumInformation.elemCountToffoli (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n)) = 0 := by
  simpa using firstX_b_append_counts n []

private lemma firstX_b_firstX_counts (n : ℕ) :
    QuantumInformation.elemCountH (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)) ≤ 2 ∧
      QuantumInformation.elemCountCX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)) = n - 1 ∧
      QuantumInformation.elemCountToffoli (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)) = 0 := by
  obtain ⟨fh, fz, fx, fcx, ft⟩ := firstXCircuit_counts n
  obtain ⟨h1, z1, x1, cx1, t1⟩ := firstX_b_append_counts n (firstXCircuit n)
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma pauliXCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (pauliXCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (pauliXCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (pauliXCircuit n)) ≤ n ∧
      QuantumInformation.elemCountCX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (pauliXCircuit n)) = 0 ∧
      QuantumInformation.elemCountToffoli (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (pauliXCircuit n)) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pauliXMaskCircuit_counts n (fun _ ↦ true)
  rw [pauliXCircuit_def]
  simp only [QuantumInformation.elemCountH_embedElemCircuit,
    QuantumInformation.elemCountZ_embedElemCircuit,
    QuantumInformation.elemCountX_embedElemCircuit,
    QuantumInformation.elemCountCX_embedElemCircuit,
    QuantumInformation.elemCountToffoli_embedElemCircuit]
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma idKronCkzAncCircuit_acts_mat {n : ℕ} (hn : 2 ≤ n) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (idKronCkzAncCircuit n))
      (idKronCkz n) := by
  rw [idKronCkzAncCircuit_def, dite_eq_right (by omega)]
  refine ActsAsSystem.embed (idKronCkzCore n) ?_
  rw [idKronCkzCore_matrix hn]
  ext i j; rw [Matrix.diagonal_apply, idKronCkz_apply (by omega)]

private lemma idKronCkzAncCircuit_actsOnZeroAnc_mat {n : ℕ} (hn : 1 ≤ n) :
    ActsOnZeroAnc (QuantumInformation.elemCircuitUnitary (idKronCkzAncCircuit n))
      (idKronCkz n) := by
  have := idKronCkzAncCircuit_acts hn
  have hdiag : (Matrix.diagonal fun i : Fin (2 ^ n) ↦
      if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1) = idKronCkz n := by
    ext i j; rw [Matrix.diagonal_apply, idKronCkz_apply hn]
  rwa [hdiag] at this

theorem cMinusDirtyCircuit_acts {n : ℕ} (hn : 1 ≤ n) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (cMinusDirtyCircuit n))
      (cMinusMat n) := by
  have hc := ((ActsAsSystem.embed _ (firstX_b_matrix n)).trans
    (negIdKronCkzDirtyCircuit_acts hn)).trans (ActsAsSystem.embed _ (firstX_b_firstX_matrix n))
  rw [elemCircuitUnitary_trans₃, ← cMinusDirtyCircuit_def] at hc
  have hmat : firstX n * bMat n * firstX n *
      ((-Matrix.diagonal fun i : Fin (2 ^ n) ↦
        if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1) *
      (bMat n * firstX n)) = cMinusMat n := by
    have hdiag : (Matrix.diagonal fun i : Fin (2 ^ n) ↦
        if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1) = idKronCkz n := by
      ext i j; rw [Matrix.diagonal_apply, idKronCkz_apply hn]
    rw [hdiag, Matrix.neg_mul, Matrix.mul_neg]
    simp only [← Matrix.mul_assoc]
    rw [← neg_cMinusMat_eq hn, neg_neg]
  rwa [hmat] at hc

theorem cMinusDirtyCircuit_counts {n : ℕ} (hn : 1 ≤ n) :
    QuantumInformation.elemCountH (cMinusDirtyCircuit n) ≤ 2 ∧
      QuantumInformation.elemCountZ (cMinusDirtyCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountX (cMinusDirtyCircuit n) ≤ 8 ∧
      QuantumInformation.elemCountCX (cMinusDirtyCircuit n) ≤ 2 * n ∧
      QuantumInformation.elemCountToffoli (cMinusDirtyCircuit n) ≤ 16 * n + 48 ∧
      QuantumInformation.elemCircuitDepth (cMinusDirtyCircuit n) ≤ 18 * n + 59 := by
  obtain ⟨nh, nz, nx, ncx, nt⟩ := negIdKronCkzDirtyCircuit_counts n
  obtain ⟨h1, z1, x1, cx1, t1⟩ := firstX_b_counts n
  obtain ⟨h2, z2, x2, cx2, t2⟩ := firstX_b_firstX_counts n
  have hd := elemCircuitDepth_le_sum_counts (cMinusDirtyCircuit n)
  rw [cMinusDirtyCircuit_def] at hd ⊢
  simp only [QuantumInformation.elemCountH_append,
    QuantumInformation.elemCountZ_append, QuantumInformation.elemCountX_append,
    QuantumInformation.elemCountCX_append, QuantumInformation.elemCountToffoli_append] at hd ⊢
  omega

theorem dirCircuit_acts {n : ℕ} (hn : 2 ≤ n) (l : Fin 5) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (dirCircuit n l)) (dirUnitary n l) := by
  rw [dirCircuit_def, dirUnitary_def]
  fin_cases l <;> dsimp only
  · exact ActsAsSystem.nil n
  · exact ActsAsSystem.incrementCircuit n
  · exact ActsAsSystem.decrementCircuit n
  · exact ActsAsSystem.embed _ (pauliXCircuit_matrix n)
  · have hc := ((ActsAsSystem.embed _ (firstX_b_matrix n)).trans
      (idKronCkzAncCircuit_acts_mat hn)).trans (ActsAsSystem.embed _ (firstX_b_firstX_matrix n))
    rw [elemCircuitUnitary_trans₃] at hc
    simpa [Matrix.mul_assoc] using hc

theorem dirCircuit_matrix {n : ℕ} (hn : 1 ≤ n) (l : Fin 5) :
    ancillaRestrictMat (QuantumInformation.elemCircuitUnitary (dirCircuit n l)).toLinearMap =
      dirUnitary n l := by
  by_cases hn2 : 2 ≤ n
  · exact (dirCircuit_acts hn2 l).toZeroAnc.ancillaRestrictMat
  · rw [dirCircuit_def, dirUnitary_def]
    fin_cases l <;> dsimp only
    · exact (ActsAsSystem.nil n).toZeroAnc.ancillaRestrictMat
    · exact (ActsAsSystem.incrementCircuit n).toZeroAnc.ancillaRestrictMat
    · exact (ActsAsSystem.decrementCircuit n).toZeroAnc.ancillaRestrictMat
    · exact (ActsAsSystem.embed _ (pauliXCircuit_matrix n)).toZeroAnc.ancillaRestrictMat
    · have hc := ((ActsAsSystem.embed _ (firstX_b_matrix n)).toZeroAnc.trans
        (idKronCkzAncCircuit_actsOnZeroAnc_mat hn)).trans
        (ActsAsSystem.embed _ (firstX_b_firstX_matrix n)).toZeroAnc
      rw [elemCircuitUnitary_trans₃] at hc
      simpa [Matrix.mul_assoc] using hc.ancillaRestrictMat

theorem dirCircuit_counts {n : ℕ} (hn : 1 ≤ n) (l : Fin 5) :
    QuantumInformation.elemCountH (dirCircuit n l) ≤ 2 ∧
      QuantumInformation.elemCountZ (dirCircuit n l) = 0 ∧
      QuantumInformation.elemCountX (dirCircuit n l) ≤ 300 * n + 6 ∧
      QuantumInformation.elemCountCX (dirCircuit n l) ≤ 300 * n + 2 * n ∧
      QuantumInformation.elemCountToffoli (dirCircuit n l) ≤ 308 * n + 16 ∧
      QuantumInformation.elemCircuitDepth (dirCircuit n l) ≤ 910 * n + 24 := by
  have hd := elemCircuitDepth_le_sum_counts (dirCircuit n l)
  rw [dirCircuit_def] at hd ⊢
  fin_cases l <;> dsimp only at hd ⊢
  · simp
  · have h1 := QuantumInformation.incrementCircuit_countH n
    have h2 := QuantumInformation.incrementCircuit_countZ n
    have h3 := QuantumInformation.incrementCircuit_countX_le n
    have h4 := QuantumInformation.incrementCircuit_countCX_le n
    have h5 := QuantumInformation.incrementCircuit_countToffoli_le n
    have h6 := QuantumInformation.incrementCircuit_depth_le n
    omega
  · have h1 := QuantumInformation.decrementCircuit_countH n
    have h2 := QuantumInformation.decrementCircuit_countZ n
    have h3 := QuantumInformation.decrementCircuit_countX_le n
    have h4 := QuantumInformation.decrementCircuit_countCX_le n
    have h5 := QuantumInformation.decrementCircuit_countToffoli_le n
    have h6 := QuantumInformation.decrementCircuit_depth_le n
    omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pauliXCircuit_counts n
    omega
  · obtain ⟨ih, iz, ix, icx, it⟩ := idKronCkzAncCircuit_counts n
    obtain ⟨h1, z1, x1, cx1, t1⟩ := firstX_b_counts n
    obtain ⟨h2, z2, x2, cx2, t2⟩ := firstX_b_firstX_counts n
    simp only [QuantumInformation.elemCountH_append,
      QuantumInformation.elemCountZ_append, QuantumInformation.elemCountX_append,
      QuantumInformation.elemCountCX_append, QuantumInformation.elemCountToffoli_append] at hd ⊢
    omega

theorem perCircuit_acts (n : ℕ) (l : Fin 3) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (perCircuit n l)) (perUnitary n l) := by
  rw [perCircuit_def, dirCircuit_def, perUnitary_def]
  fin_cases l <;> dsimp only
  · exact ActsAsSystem.nil n
  · exact ActsAsSystem.incrementCircuit n
  · exact ActsAsSystem.decrementCircuit n

theorem perCircuit_matrix (n : ℕ) (l : Fin 3) :
    ancillaRestrictMat (QuantumInformation.elemCircuitUnitary (perCircuit n l)).toLinearMap =
      perUnitary n l :=
  (perCircuit_acts n l).toZeroAnc.ancillaRestrictMat

theorem perCircuit_counts (n : ℕ) (l : Fin 3) :
    QuantumInformation.elemCountH (perCircuit n l) = 0 ∧
      QuantumInformation.elemCountZ (perCircuit n l) = 0 ∧
      QuantumInformation.elemCountX (perCircuit n l) ≤ 300 * n ∧
      QuantumInformation.elemCountCX (perCircuit n l) ≤ 300 * n ∧
      QuantumInformation.elemCountToffoli (perCircuit n l) ≤ 300 * n ∧
      QuantumInformation.elemCircuitDepth (perCircuit n l) ≤ 300 * n := by
  rw [perCircuit_def, dirCircuit_def]
  fin_cases l <;> dsimp only
  · simp
  · exact ⟨QuantumInformation.incrementCircuit_countH n,
      QuantumInformation.incrementCircuit_countZ n,
      QuantumInformation.incrementCircuit_countX_le n,
      QuantumInformation.incrementCircuit_countCX_le n,
      QuantumInformation.incrementCircuit_countToffoli_le n,
      QuantumInformation.incrementCircuit_depth_le n⟩
  · exact ⟨QuantumInformation.decrementCircuit_countH n,
      QuantumInformation.decrementCircuit_countZ n,
      QuantumInformation.decrementCircuit_countX_le n,
      QuantumInformation.decrementCircuit_countCX_le n,
      QuantumInformation.decrementCircuit_countToffoli_le n,
      QuantumInformation.decrementCircuit_depth_le n⟩

private lemma nr_eight_left_matrix {n : ℕ} (hn : 1 ≤ n) :
    QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
      (negLastZCircuit n ++ firstXCircuit n ++ bCircuit n)).toLinearMap =
      bMat n * firstX n * (-lastZ n) := by
  rw [qubitOpToMatrix_elemCircuit_append, qubitOpToMatrix_elemCircuit_append,
    negLastZCircuit_matrix hn, firstXCircuit_matrix, bCircuit_matrix, Matrix.mul_assoc]

private lemma nr_eight_right_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
      (firstXCircuit n ++ bCircuit n ++ firstXCircuit n ++ pauliXCircuit n)).toLinearMap =
      pauliX n * (firstX n * bMat n * firstX n) := by
  rw [qubitOpToMatrix_elemCircuit_append, firstX_b_firstX_matrix, pauliXCircuit_matrix]

private lemma nr_eight_mat_eq {n : ℕ} (hn : 1 ≤ n) :
    pauliX n * (firstX n * bMat n * firstX n) * (idKronCkz n * (bMat n * firstX n * -lastZ n)) =
      pauliX n * cMinusMat n * lastZ n := by
  have hneg : firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n =
      -cMinusMat n := (neg_cMinusMat_eq hn).symm
  calc pauliX n * (firstX n * bMat n * firstX n) * (idKronCkz n *
        (bMat n * firstX n * -lastZ n))
      = pauliX n * (firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n) *
          (-lastZ n) := by simp only [Matrix.mul_assoc]
    _ = pauliX n * (-cMinusMat n) * (-lastZ n) := by rw [hneg]
    _ = pauliX n * cMinusMat n * lastZ n := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

theorem nrCircuit_acts {n : ℕ} (hn : 2 ≤ n) (l : Fin 10) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (nrCircuit n l)) (nrUnitary n l) := by
  have hn1 : 1 ≤ n := by omega
  rw [nrCircuit_def, nrUnitary_def]
  fin_cases l <;> dsimp only
  · exact ActsAsSystem.nil n
  · exact ActsAsSystem.embed _ (lastXCircuit_matrix n)
  · exact ActsAsSystem.embed _ (pauliXCircuit_matrix n)
  · exact ActsAsSystem.embed _ (lastZCircuit_matrix n)
  · exact ActsAsSystem.incrementCircuit n
  · exact ActsAsSystem.decrementCircuit n
  · exact cMinusDirtyCircuit_acts hn1
  · have hc := (cMinusDirtyCircuit_acts hn1).trans
      (ActsAsSystem.embed _ (pauliXCircuit_matrix n))
    simpa [QuantumInformation.elemCircuitUnitary_append] using hc
  · have hc := ((ActsAsSystem.embed _ (nr_eight_left_matrix hn1)).trans
      (idKronCkzAncCircuit_acts_mat hn)).trans (ActsAsSystem.embed _ (nr_eight_right_matrix n))
    rw [elemCircuitUnitary_trans₃, nr_eight_mat_eq hn1] at hc
    exact hc
  · have hc := ((ActsAsSystem.embed _ (lastXCircuit_matrix n)).trans
        (cMinusDirtyCircuit_acts hn1)).trans (ActsAsSystem.embed _ (pauliXCircuit_matrix n))
    rw [elemCircuitUnitary_trans₃] at hc
    simpa [Matrix.mul_assoc] using hc

private lemma nrCircuit_actsOnZeroAnc {n : ℕ} (hn : 1 ≤ n) (l : Fin 10) :
    ActsOnZeroAnc (QuantumInformation.elemCircuitUnitary (nrCircuit n l)) (nrUnitary n l) := by
  by_cases hn2 : 2 ≤ n
  · exact (nrCircuit_acts hn2 l).toZeroAnc
  · rw [nrCircuit_def, nrUnitary_def]
    fin_cases l <;> dsimp only
    · exact (ActsAsSystem.nil n).toZeroAnc
    · exact (ActsAsSystem.embed _ (lastXCircuit_matrix n)).toZeroAnc
    · exact (ActsAsSystem.embed _ (pauliXCircuit_matrix n)).toZeroAnc
    · exact (ActsAsSystem.embed _ (lastZCircuit_matrix n)).toZeroAnc
    · exact (ActsAsSystem.incrementCircuit n).toZeroAnc
    · exact (ActsAsSystem.decrementCircuit n).toZeroAnc
    · exact (cMinusDirtyCircuit_acts hn).toZeroAnc
    · have hc := (cMinusDirtyCircuit_acts hn).toZeroAnc.trans
        (ActsAsSystem.embed _ (pauliXCircuit_matrix n)).toZeroAnc
      simpa [QuantumInformation.elemCircuitUnitary_append] using hc
    · have hc := ((ActsAsSystem.embed _ (nr_eight_left_matrix hn)).toZeroAnc.trans
        (idKronCkzAncCircuit_actsOnZeroAnc_mat hn)).trans
        (ActsAsSystem.embed _ (nr_eight_right_matrix n)).toZeroAnc
      rw [elemCircuitUnitary_trans₃, nr_eight_mat_eq hn] at hc
      exact hc
    · have hc := ((ActsAsSystem.embed _ (lastXCircuit_matrix n)).toZeroAnc.trans
          (cMinusDirtyCircuit_acts hn).toZeroAnc).trans
          (ActsAsSystem.embed _ (pauliXCircuit_matrix n)).toZeroAnc
      rw [elemCircuitUnitary_trans₃] at hc
      simpa [Matrix.mul_assoc] using hc

theorem nrCircuit_matrix {n : ℕ} (hn : 1 ≤ n) (l : Fin 10) :
    ancillaRestrictMat (QuantumInformation.elemCircuitUnitary (nrCircuit n l)).toLinearMap =
      nrUnitary n l :=
  (nrCircuit_actsOnZeroAnc hn l).ancillaRestrictMat

private lemma lastXCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastXCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastXCircuit n)) = 0 ∧
      QuantumInformation.elemCountX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastXCircuit n)) ≤ 1 ∧
      QuantumInformation.elemCountCX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastXCircuit n)) = 0 ∧
      QuantumInformation.elemCountToffoli (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastXCircuit n)) = 0 := by
  rw [lastXCircuit_def]; split_ifs <;> simp

private lemma lastZCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastZCircuit n)) = 0 ∧
      QuantumInformation.elemCountZ (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastZCircuit n)) ≤ 1 ∧
      QuantumInformation.elemCountX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastZCircuit n)) = 0 ∧
      QuantumInformation.elemCountCX (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastZCircuit n)) = 0 ∧
      QuantumInformation.elemCountToffoli (QuantumInformation.embedElemCircuit (castSuccEmb n)
        (lastZCircuit n)) = 0 := by
  rw [lastZCircuit_def]; split_ifs <;> simp

private lemma nrCircuit_eight_counts {n : ℕ} (hn : 1 ≤ n) :
    QuantumInformation.elemCountH (nrCircuit n 8) ≤ 2 ∧
      QuantumInformation.elemCountZ (nrCircuit n 8) ≤ 1 ∧
      QuantumInformation.elemCountX (nrCircuit n 8) ≤ n + 8 ∧
      QuantumInformation.elemCountCX (nrCircuit n 8) ≤ 2 * n ∧
      QuantumInformation.elemCountToffoli (nrCircuit n 8) ≤ 8 * n + 16 ∧
      QuantumInformation.elemCircuitDepth (nrCircuit n 8) ≤ 11 * n + 27 := by
  have hd := elemCircuitDepth_le_sum_counts (nrCircuit n 8)
  obtain ⟨pxH, pxZ, pxX, pxCX, pxT⟩ := pauliXMaskCircuit_counts n (fun _ ↦ true)
  obtain ⟨ih, iz, ix, icx, it⟩ := idKronCkzAncCircuit_counts n
  obtain ⟨bh, bz, bx, bcx, bt⟩ := bCircuit_counts n
  obtain ⟨fh, fz, fx, fcx, ft⟩ := firstXCircuit_counts n
  have hnlz : QuantumInformation.elemCountH (negLastZCircuit n) = 0 ∧
      QuantumInformation.elemCountZ (negLastZCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountX (negLastZCircuit n) ≤ 2 ∧
      QuantumInformation.elemCountCX (negLastZCircuit n) = 0 ∧
      QuantumInformation.elemCountToffoli (negLastZCircuit n) = 0 := by
    rw [negLastZCircuit_def]; split_ifs <;> simp
  rw [nrCircuit_def, pauliXCircuit_def] at hd ⊢; dsimp only at hd ⊢
  simp only [QuantumInformation.elemCountH_append, QuantumInformation.elemCountZ_append,
    QuantumInformation.elemCountX_append, QuantumInformation.elemCountCX_append,
    QuantumInformation.elemCountToffoli_append, QuantumInformation.elemCountH_embedElemCircuit,
    QuantumInformation.elemCountZ_embedElemCircuit, QuantumInformation.elemCountX_embedElemCircuit,
    QuantumInformation.elemCountCX_embedElemCircuit,
    QuantumInformation.elemCountToffoli_embedElemCircuit, fh, fz, fcx, ft, hnlz.1, hnlz.2.2.2.1,
    hnlz.2.2.2.2, bh, bz, bx, bcx, bt, pxH, pxZ, pxCX, pxT] at hd ⊢
  omega

theorem nrCircuit_counts {n : ℕ} (hn : 1 ≤ n) (l : Fin 10) :
    QuantumInformation.elemCountH (nrCircuit n l) ≤ 2 ∧
      QuantumInformation.elemCountZ (nrCircuit n l) ≤ 1 ∧
      QuantumInformation.elemCountX (nrCircuit n l) ≤ 300 * n + 9 ∧
      QuantumInformation.elemCountCX (nrCircuit n l) ≤ 300 * n + 2 * n ∧
      QuantumInformation.elemCountToffoli (nrCircuit n l) ≤ 308 * n + 48 ∧
      QuantumInformation.elemCircuitDepth (nrCircuit n l) ≤ 910 * n + 60 := by
  have hd := elemCircuitDepth_le_sum_counts (nrCircuit n l)
  obtain ⟨cmH, cmZ, cmX, cmCX, cmT, _⟩ := cMinusDirtyCircuit_counts hn
  obtain ⟨pxH, pxZ, pxX, pxCX, pxT⟩ := pauliXCircuit_counts n
  obtain ⟨lxH, lxZ, lxX, lxCX, lxT⟩ := lastXCircuit_counts n
  obtain ⟨lzH, lzZ, lzX, lzCX, lzT⟩ := lastZCircuit_counts n
  have h8 := nrCircuit_eight_counts hn
  by_cases hl8 : l = 8
  · subst hl8; exact ⟨h8.1, h8.2.1, by omega, by omega, by omega, by omega⟩
  rw [nrCircuit_def] at hd ⊢
  fin_cases l <;> dsimp only at hd ⊢
  · simp
  · omega
  · omega
  · omega
  · have h1 := QuantumInformation.incrementCircuit_countH n
    have h2 := QuantumInformation.incrementCircuit_countZ n
    have h3 := QuantumInformation.incrementCircuit_countX_le n
    have h4 := QuantumInformation.incrementCircuit_countCX_le n
    have h5 := QuantumInformation.incrementCircuit_countToffoli_le n
    have h6 := QuantumInformation.incrementCircuit_depth_le n
    omega
  · have h1 := QuantumInformation.decrementCircuit_countH n
    have h2 := QuantumInformation.decrementCircuit_countZ n
    have h3 := QuantumInformation.decrementCircuit_countX_le n
    have h4 := QuantumInformation.decrementCircuit_countCX_le n
    have h5 := QuantumInformation.decrementCircuit_countToffoli_le n
    have h6 := QuantumInformation.decrementCircuit_depth_le n
    omega
  · omega
  · simp only [QuantumInformation.elemCountH_append, QuantumInformation.elemCountZ_append,
      QuantumInformation.elemCountX_append, QuantumInformation.elemCountCX_append,
      QuantumInformation.elemCountToffoli_append] at hd ⊢; omega
  · exact absurd rfl hl8
  · simp only [QuantumInformation.elemCountH_append, QuantumInformation.elemCountZ_append,
      QuantumInformation.elemCountX_append, QuantumInformation.elemCountCX_append,
      QuantumInformation.elemCountToffoli_append] at hd ⊢; omega

/-- Unitary operators of the 4-term Appendix A Eq. `tau_6` LCU decomposition of `tauWord n r`. -/
def tauWordUnitary (n : ℕ) (r : Fin n → Fin 4) :
    Fin 4 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => pauliXMask n (fun i ↦ decide (r i = 2 ∨ r i = 3)) * pauliI n *
      pauliXMask n (fun i ↦ decide (r i = 1 ∨ r i = 3))
  | 1 => pauliXMask n (fun i ↦ decide (r i = 2 ∨ r i = 3)) * lastZ n *
      pauliXMask n (fun i ↦ decide (r i = 1 ∨ r i = 3))
  | 2 => pauliXMask n (fun i ↦ decide (r i = 2 ∨ r i = 3)) * (pauliX n * cMinusMat n) *
      pauliXMask n (fun i ↦ decide (r i = 1 ∨ r i = 3))
  | 3 => pauliXMask n (fun i ↦ decide (r i = 2 ∨ r i = 3)) *
      (pauliX n * cMinusMat n * lastZ n) *
      pauliXMask n (fun i ↦ decide (r i = 1 ∨ r i = 3))

theorem tauWordUnitary_mem_unitaryGroup (n : ℕ) (r : Fin n → Fin 4) (l : Fin 4) :
    tauWordUnitary n r l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hν := pauliXMask_mem_unitaryGroup n (fun i ↦ decide (r i = 2 ∨ r i = 3))
  have hσ := pauliXMask_mem_unitaryGroup n (fun i ↦ decide (r i = 1 ∨ r i = 3))
  fin_cases l
  · exact mul_mem (mul_mem hν (pauliI_mem_unitaryGroup n)) hσ
  · exact mul_mem (mul_mem hν (lastZ_mem_unitaryGroup n)) hσ
  · exact mul_mem (mul_mem hν (mul_mem (pauliX_mem_unitaryGroup n)
      (cMinusMat_mem_unitaryGroup n))) hσ
  · exact mul_mem (mul_mem hν (mul_mem (mul_mem (pauliX_mem_unitaryGroup n)
      (cMinusMat_mem_unitaryGroup n)) (lastZ_mem_unitaryGroup n))) hσ

theorem tauWordCircuit_matrix {n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin 4) (l : Fin 4) :
    ancillaRestrictMat (QuantumInformation.elemCircuitUnitary (tauWordCircuit n r l)).toLinearMap =
      tauWordUnitary n r l := by
  let ν : Fin n → Bool := fun i ↦ decide (r i = 2 ∨ r i = 3)
  let σ : Fin n → Bool := fun i ↦ decide (r i = 1 ∨ r i = 3)
  have hν : ActsAsSystem (QuantumInformation.elemCircuitUnitary
      (QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXMaskCircuit n ν)))
      (pauliXMask n ν) := ActsAsSystem.embed _ (pauliXMaskCircuit_matrix n ν)
  have hσ : ActsAsSystem (QuantumInformation.elemCircuitUnitary
      (QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXMaskCircuit n σ)))
      (pauliXMask n σ) := ActsAsSystem.embed _ (pauliXMaskCircuit_matrix n σ)
  rw [tauWordCircuit_def]
  fin_cases l <;> dsimp only
  · have hmat : QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
        (pauliXMaskCircuit n σ ++ pauliXMaskCircuit n ν)).toLinearMap =
        pauliXMask n ν * pauliXMask n σ := by
      rw [qubitOpToMatrix_elemCircuit_append, pauliXMaskCircuit_matrix, pauliXMaskCircuit_matrix]
    have ha := (ActsAsSystem.embed _ hmat).toZeroAnc.ancillaRestrictMat
    simpa [tauWordUnitary, ν, σ, pauliI_def, Matrix.mul_one] using ha
  · have hmat : QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
        (pauliXMaskCircuit n σ ++ lastZCircuit n ++ pauliXMaskCircuit n ν)).toLinearMap =
        pauliXMask n ν * lastZ n * pauliXMask n σ := by
      rw [qubitOpToMatrix_elemCircuit_append, qubitOpToMatrix_elemCircuit_append,
        pauliXMaskCircuit_matrix, lastZCircuit_matrix, pauliXMaskCircuit_matrix, Matrix.mul_assoc]
    have ha := (ActsAsSystem.embed _ hmat).toZeroAnc.ancillaRestrictMat
    simpa [tauWordUnitary, ν, σ] using ha
  · have hright : ActsAsSystem (QuantumInformation.elemCircuitUnitary
        (QuantumInformation.embedElemCircuit (castSuccEmb n)
          (pauliXCircuit n ++ pauliXMaskCircuit n ν)))
        (pauliXMask n ν * pauliX n) := by
      refine ActsAsSystem.embed _ ?_
      rw [qubitOpToMatrix_elemCircuit_append, pauliXCircuit_matrix, pauliXMaskCircuit_matrix]
    have hc := (hσ.trans (cMinusDirtyCircuit_acts hn)).trans hright
    rw [elemCircuitUnitary_trans₃] at hc
    have ha := hc.toZeroAnc.ancillaRestrictMat
    simpa [tauWordUnitary, ν, σ, Matrix.mul_assoc] using ha
  · have hc := (hσ.toZeroAnc.trans (nrCircuit_actsOnZeroAnc hn 8)).trans hν.toZeroAnc
    have hnr8 : nrUnitary n 8 = pauliX n * cMinusMat n * lastZ n := by rw [nrUnitary_def]
    rw [elemCircuitUnitary_trans₃, hnr8] at hc
    simpa [tauWordUnitary, ν, σ, Matrix.mul_assoc] using hc.ancillaRestrictMat

theorem tauWordCircuit_counts {n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin 4) (l : Fin 4) :
    QuantumInformation.elemCountH (tauWordCircuit n r l) ≤ 2 ∧
      QuantumInformation.elemCountZ (tauWordCircuit n r l) ≤ 1 ∧
      QuantumInformation.elemCountX (tauWordCircuit n r l) ≤ 300 * n + 11 ∧
      QuantumInformation.elemCountCX (tauWordCircuit n r l) ≤ 302 * n ∧
      QuantumInformation.elemCountToffoli (tauWordCircuit n r l) ≤ 308 * n + 48 ∧
      QuantumInformation.elemCircuitDepth (tauWordCircuit n r l) ≤ 910 * n + 62 := by
  have hd := elemCircuitDepth_le_sum_counts (tauWordCircuit n r l)
  obtain ⟨cmH, cmZ, cmX, cmCX, cmT, _⟩ := cMinusDirtyCircuit_counts hn
  obtain ⟨pxH, pxZ, pxX, pxCX, pxT⟩ := pauliXMaskCircuit_counts n (fun _ ↦ true)
  obtain ⟨νH, νZ, νX, νCX, νT⟩ :=
    pauliXMaskCircuit_counts n (fun i ↦ decide (r i = 2 ∨ r i = 3))
  obtain ⟨σH, σZ, σX, σCX, σT⟩ :=
    pauliXMaskCircuit_counts n (fun i ↦ decide (r i = 1 ∨ r i = 3))
  have hlz : QuantumInformation.elemCountH (lastZCircuit n) = 0 ∧
      QuantumInformation.elemCountZ (lastZCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountX (lastZCircuit n) = 0 ∧
      QuantumInformation.elemCountCX (lastZCircuit n) = 0 ∧
      QuantumInformation.elemCountToffoli (lastZCircuit n) = 0 := by
    rw [lastZCircuit_def]; split_ifs <;> simp
  obtain ⟨n8H, n8Z, n8X, n8CX, n8T, _⟩ := nrCircuit_eight_counts hn
  rw [tauWordCircuit_def, pauliXCircuit_def] at hd ⊢
  fin_cases l <;>
    (dsimp only at hd ⊢
     simp only [QuantumInformation.elemCountH_embedElemCircuit,
       QuantumInformation.elemCountZ_embedElemCircuit,
       QuantumInformation.elemCountX_embedElemCircuit,
       QuantumInformation.elemCountCX_embedElemCircuit,
       QuantumInformation.elemCountToffoli_embedElemCircuit,
       QuantumInformation.elemCountH_append, QuantumInformation.elemCountZ_append,
       QuantumInformation.elemCountX_append, QuantumInformation.elemCountCX_append,
       QuantumInformation.elemCountToffoli_append] at hd ⊢
     omega)

/-- Appendix A Eq. `tau_6` LCU and 1-ancilla gate/depth cost for $\bigotimes_{j=1}^n \tau_{r_j}$.
-/
theorem appendixA_tauWord_lcu_cost {n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin 4) :
    tauWord n r = ∑ l : Fin 4, (1 / 4 : ℂ) • tauWordUnitary n r l ∧
      (∀ l, tauWordUnitary n r l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ancillaRestrictMat
        (QuantumInformation.elemCircuitUnitary (tauWordCircuit n r l)).toLinearMap =
        tauWordUnitary n r l) ∧
      (∀ l, QuantumInformation.elemCountH (tauWordCircuit n r l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (tauWordCircuit n r l) ≤ 1) ∧
      (∀ l, QuantumInformation.elemCountX (tauWordCircuit n r l) ≤ 300 * n + 11) ∧
      (∀ l, QuantumInformation.elemCountCX (tauWordCircuit n r l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (tauWordCircuit n r l) ≤ 308 * n + 48) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (tauWordCircuit n r l) ≤ 910 * n + 62) := by
  refine ⟨?_, tauWordUnitary_mem_unitaryGroup n r, tauWordCircuit_matrix hn r,
    fun l ↦ (tauWordCircuit_counts hn r l).1,
    fun l ↦ (tauWordCircuit_counts hn r l).2.1,
    fun l ↦ (tauWordCircuit_counts hn r l).2.2.1,
    fun l ↦ (tauWordCircuit_counts hn r l).2.2.2.1,
    fun l ↦ (tauWordCircuit_counts hn r l).2.2.2.2.1,
    fun l ↦ (tauWordCircuit_counts hn r l).2.2.2.2.2⟩
  rw [tauWord_lcu hn r, Fin.sum_univ_four]
  simp only [tauWordUnitary, Matrix.mul_assoc, pauliI_def, Matrix.mul_one, ← smul_add]
  congr 1; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul]

/-! ### 3. Ancilla-Free Higher-Dimensional Embedding (`HD_lem`) -/

private lemma kronEmbed_sum_decomp {d : ℕ} (n : Fin d → ℕ) (i : Fin d) :
    (∑ k with i < k, n k) + n i + (∑ k with k < i, n k) = ∑ k, n k := by
  rw [Finset.sum_filter, Finset.sum_filter,
    show ∑ k : Fin d, (if i < k then n k else 0) + n i +
        ∑ k : Fin d, (if k < i then n k else 0) =
      ∑ k : Fin d, ((if i < k then n k else 0) + (if k = i then n k else 0) +
        (if k < i then n k else 0)) by
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, lt_asymm h, h.ne]
    · simp
    · simp [h, lt_asymm h, h.ne']

/-- Embedding of `(n i + 1)` qubits (system axis `i` plus one borrowed qubit `b₀` from another
coordinate) into the full `(∑ k, n k)`-qubit register. -/
def blockAncEmbed {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (b₀ : Fin (∑ k, n k))
    (hb : b₀.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ b₀.1) :
    Fin (n i + 1) ↪ Fin (∑ k, n k) where
  toFun q := if hq : q.1 < n i then
    ⟨(∑ k with i < k, n k) + q.1, by have hsum := kronEmbed_sum_decomp n i; omega⟩
    else b₀
  inj' p q h := by
    dsimp only at h
    split_ifs at h with hp hq
    · ext; have hv := congrArg Fin.val h; dsimp at hv; omega
    · exfalso; have hv := congrArg Fin.val h; dsimp at hv; omega
    · exfalso; have hv := congrArg Fin.val h; dsimp at hv; omega
    · ext; omega

private lemma blockAncEmbed_apply {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (b₀ : Fin (∑ k, n k))
    (hb : b₀.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ b₀.1)
    (q : Fin (n i + 1)) :
    blockAncEmbed n i b₀ hb q = if hq : q.1 < n i then
      ⟨(∑ k with i < k, n k) + q.1, by have hsum := kronEmbed_sum_decomp n i; omega⟩
      else b₀ := by rfl

private lemma blockAncEmbed_mem_block {d : ℕ} (n : Fin d → ℕ) (i : Fin d)
    (b₀ : Fin (∑ k, n k))
    (hb : b₀.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ b₀.1)
    {q : Fin (∑ k, n k)} (hq : q ∉ Set.range (blockAncEmbed n i b₀ hb)) :
    q.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ q.1 := by
  by_contra h
  push Not at h
  apply hq
  refine ⟨⟨q.1 - (∑ k with i < k, n k), by omega⟩, ?_⟩
  ext; rw [blockAncEmbed_apply, dite_eq_left (by dsimp; omega)]
  dsimp; omega

private lemma blockAncEmbed_ne_b0 {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (b₀ : Fin (∑ k, n k))
    (hb : b₀.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ b₀.1)
    {q : Fin (∑ k, n k)} (hq : q.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ q.1)
    (hqb : q ≠ b₀) :
    q ∉ Set.range (blockAncEmbed n i b₀ hb) := by
  rintro ⟨r, rfl⟩
  rw [blockAncEmbed_apply] at hq hqb
  split_ifs at hq hqb with hr
  · dsimp at hq; omega
  · exact hqb rfl

private lemma qubitIndexEquiv_block {d : ℕ} (n : Fin d → ℕ) (i : Fin d)
    (k : Fin (2 ^ ∑ j, n j)) :
    let off := ∑ j with i < j, n j
    let low := ∑ j with j < i, n j
    let hsum : off + n i + low = ∑ j, n j := kronEmbed_sum_decomp n i
    (QuantumInformation.qubitIndexEquiv (n i) (fun q : Fin (n i) ↦
      (QuantumInformation.qubitIndexEquiv (∑ j, n j)).symm k
        ⟨off + q.1, by omega⟩)).1 = (k.1 / 2 ^ low) % 2 ^ n i := by
  intro off low hsum
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < n i
  · let q₀ : Fin (n i) := ⟨n i - 1 - r, by omega⟩
    have htb1 := QuantumInformation.qubitIndexEquiv_symm_testBit (n i)
      (QuantumInformation.qubitIndexEquiv (n i) (fun q : Fin (n i) ↦
        (QuantumInformation.qubitIndexEquiv (∑ j, n j)).symm k ⟨off + q.1, by omega⟩)) q₀
    rw [Equiv.symm_apply_apply] at htb1
    have hidx : n i - 1 - q₀.1 = r := by dsimp [q₀]; omega
    rw [hidx] at htb1
    rw [← htb1, QuantumInformation.qubitIndexEquiv_symm_testBit, Nat.testBit_mod_two_pow,
      decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow]
    congr 1; dsimp [q₀]; omega
  · have hlt1 := (QuantumInformation.qubitIndexEquiv (n i) (fun q : Fin (n i) ↦
      (QuantumInformation.qubitIndexEquiv (∑ j, n j)).symm k ⟨off + q.1, by omega⟩)).isLt
    have hlt2 := Nat.mod_lt (k.1 / 2 ^ low) (Nat.two_pow_pos (n i))
    have hpow : 2 ^ n i ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 hpow)]

private lemma restrictSlice_ket_outside {p m : ℕ} (f : Fin p ↪ Fin m) (xa xb : Fin m → Bool) :
    (∀ q, q ∉ Set.range f → xa q = xb q) →
      QuantumInformation.restrictSlice f xa (QuantumInformation.ket xb) =
        QuantumInformation.ket (xb ∘ f) := by
  intro hout; ext u; rw [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply,
    QuantumInformation.ket_apply]
  have hiff : Function.extend f u xa = xb ↔ u = xb ∘ f := by
    refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ funext fun q ↦ ?_⟩
    · have := congrFun h (f r); rwa [f.injective.extend_apply] at this
    · subst h; by_cases hq : q ∈ Set.range f
      · rcases hq with ⟨r, rfl⟩; rw [f.injective.extend_apply]; rfl
      · rw [Function.extend_apply' _ _ _ hq]; exact hout q hq
  simp [hiff]

private lemma restrictSlice_ket_zero_of_ne {p m : ℕ} (f : Fin p ↪ Fin m) (xa xb : Fin m → Bool)
    (q₀ : Fin m) (hq₀ : q₀ ∉ Set.range f) (hne : xa q₀ ≠ xb q₀) :
    QuantumInformation.restrictSlice f xa (QuantumInformation.ket xb) = 0 := by
  ext u; rw [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply, PiLp.zero_apply,
    ite_eq_right_iff]
  intro he; have := congrFun he q₀
  rw [Function.extend_apply' _ _ _ hq₀] at this; exact absurd this hne

theorem ActsAsSystem.kronEmbed {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (b₀ : Fin (∑ k, n k))
    (hb : b₀.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ b₀.1)
    {gs : List (QuantumInformation.ElementaryGate (n i + 1))}
    {M : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ}
    (hgs : ActsAsSystem (QuantumInformation.elemCircuitUnitary gs) M) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary
          (QuantumInformation.embedElemCircuit (blockAncEmbed n i b₀ hb) gs)).toLinearMap =
      kronEmbed d n i M := by
  let f := blockAncEmbed n i b₀ hb
  let off := ∑ k with i < k, n k
  let low := ∑ k with k < i, n k
  have hsum : off + n i + low = ∑ k, n k := kronEmbed_sum_decomp n i
  ext a b
  rw [QuantumInformation.qubitOpToMatrix_apply, kronEmbed_apply]
  change (QuantumInformation.elemCircuitUnitary (QuantumInformation.embedElemCircuit f gs)
      (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv (∑ k, n k)).symm b))).ofLp
      ((QuantumInformation.qubitIndexEquiv (∑ k, n k)).symm a) = _
  rw [QuantumInformation.elemCircuitUnitary_embedElemCircuit]
  let xa := (QuantumInformation.qubitIndexEquiv (∑ k, n k)).symm a
  let xb := (QuantumInformation.qubitIndexEquiv (∑ k, n k)).symm b
  let x_blk : Fin (n i) → Bool := fun q ↦ xb ⟨off + q.1, by omega⟩
  let y_blk : Fin (n i) → Bool := fun q ↦ xa ⟨off + q.1, by omega⟩
  have hx_comp : xb ∘ f = ancillaExtendBool x_blk (xb b₀) := by
    ext q; rw [Function.comp_apply, ancillaExtendBool_def]; dsimp [f]
    rw [blockAncEmbed_apply]; split_ifs <;> rfl
  have hy_comp : xa ∘ f = ancillaExtendBool y_blk (xa b₀) := by
    ext q; rw [Function.comp_apply, ancillaExtendBool_def]; dsimp [f]
    rw [blockAncEmbed_apply]; split_ifs <;> rfl
  have hdiv_iff : a.1 / (2 ^ n i * 2 ^ low) = b.1 / (2 ^ n i * 2 ^ low) ↔
      ∀ q : Fin (∑ k, n k), q.1 < off → xa q = xb q := by
    rw [← pow_add]
    constructor
    · intro hd q hq
      dsimp [xa, xb]
      rw [QuantumInformation.qubitIndexEquiv_symm_testBit,
        QuantumInformation.qubitIndexEquiv_symm_testBit]
      have hge : n i + low ≤ (∑ k, n k) - 1 - q.1 := by omega
      have hsub := congrArg (fun z : ℕ ↦ z.testBit ((∑ k, n k) - 1 - q.1 - (n i + low))) hd
      simpa [Nat.testBit_div_two_pow, Nat.sub_add_cancel hge] using hsub
    · intro hall; apply Nat.eq_of_testBit_eq; intro r
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      by_cases hr : r + (n i + low) < ∑ k, n k
      · let q : Fin (∑ k, n k) := ⟨(∑ k, n k) - 1 - (r + (n i + low)), by omega⟩
        have hq := hall q (by dsimp [q]; omega)
        dsimp [xa, xb] at hq
        rw [QuantumInformation.qubitIndexEquiv_symm_testBit,
          QuantumInformation.qubitIndexEquiv_symm_testBit] at hq
        have hidx : (∑ k, n k) - 1 - q.1 = r + (n i + low) := by dsimp [q]; omega
        rwa [hidx] at hq
      · have hpow : 2 ^ (∑ k, n k) ≤ 2 ^ (r + (n i + low)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hpow)]
  have hmod_iff : a.1 % 2 ^ low = b.1 % 2 ^ low ↔
      ∀ q : Fin (∑ k, n k), off + n i ≤ q.1 → xa q = xb q := by
    constructor
    · intro hm q hq
      dsimp [xa, xb]
      rw [QuantumInformation.qubitIndexEquiv_symm_testBit,
        QuantumInformation.qubitIndexEquiv_symm_testBit]
      have hlt : (∑ k, n k) - 1 - q.1 < low := by omega
      have hsub := congrArg (fun z : ℕ ↦ z.testBit ((∑ k, n k) - 1 - q.1)) hm
      simpa [Nat.testBit_mod_two_pow, decide_eq_true hlt] using hsub
    · intro hall; apply Nat.eq_of_testBit_eq; intro r
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hr : r < low
      · let q : Fin (∑ k, n k) := ⟨(∑ k, n k) - 1 - r, by omega⟩
        have hq := hall q (by dsimp [q]; omega)
        dsimp [xa, xb] at hq
        rw [QuantumInformation.qubitIndexEquiv_symm_testBit,
          QuantumInformation.qubitIndexEquiv_symm_testBit] at hq
        have hidx : (∑ k, n k) - 1 - q.1 = r := by dsimp [q]; omega
        rw [decide_eq_true hr, Bool.true_and]; rwa [hidx] at hq
      · simp [decide_eq_false hr]
  have heq_out : (a.1 / (2 ^ n i * 2 ^ low) = b.1 / (2 ^ n i * 2 ^ low) ∧
      a.1 % 2 ^ low = b.1 % 2 ^ low) ↔
      ((∀ q, q ∉ Set.range f → xa q = xb q) ∧ xa b₀ = xb b₀) := by
    rw [hdiv_iff, hmod_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun q hq ↦ ?_, ?_⟩
      · rcases blockAncEmbed_mem_block n i b₀ hb hq with hlt | hge
        · exact h1 q hlt
        · exact h2 q hge
      · rcases hb with hlt | hge
        · exact h1 b₀ hlt
        · exact h2 b₀ hge
    · rintro ⟨hout, hb0⟩
      refine ⟨fun q hlt ↦ ?_, fun q hge ↦ ?_⟩
      · by_cases hqb : q = b₀
        · subst hqb; exact hb0
        · exact hout q (blockAncEmbed_ne_b0 n i b₀ hb (Or.inl hlt) hqb)
      · by_cases hqb : q = b₀
        · subst hqb; exact hb0
        · exact hout q (blockAncEmbed_ne_b0 n i b₀ hb (Or.inr hge) hqb)
  by_cases hout : ∀ q, q ∉ Set.range f → xa q = xb q
  · rw [restrictSlice_ket_outside f xa xb hout, hx_comp, hy_comp]
    rw [ActsAsSystem_def] at hgs
    have hact := hgs x_blk y_blk (xb b₀) (xa b₀)
    rw [QuantumInformation.inner_ket_left] at hact
    change ((QuantumInformation.elemCircuitUnitary gs)
        (QuantumInformation.ket (ancillaExtendBool x_blk (xb b₀)))).ofLp
        (ancillaExtendBool y_blk (xa b₀)) = _
    rw [hact]
    by_cases hb0 : xa b₀ = xb b₀
    · have hcond : a.1 / (2 ^ n i * 2 ^ low) = b.1 / (2 ^ n i * 2 ^ low) ∧
          a.1 % 2 ^ low = b.1 % 2 ^ low := heq_out.mpr ⟨hout, hb0⟩
      rw [ite_eq_left hb0, ite_eq_left hcond]
      congr 1
      · exact Fin.ext (qubitIndexEquiv_block n i a)
      · exact Fin.ext (qubitIndexEquiv_block n i b)
    · have hcond : ¬(a.1 / (2 ^ n i * 2 ^ low) = b.1 / (2 ^ n i * 2 ^ low) ∧
          a.1 % 2 ^ low = b.1 % 2 ^ low) := fun h ↦ hb0 (heq_out.mp h).2
      rw [ite_eq_right hb0, ite_eq_right hcond]
  · push Not at hout; rcases hout with ⟨q₀, hq₀, hne⟩
    rw [restrictSlice_ket_zero_of_ne f xa xb q₀ hq₀ hne, map_zero, PiLp.zero_apply]
    have hcond : ¬(a.1 / (2 ^ n i * 2 ^ low) = b.1 / (2 ^ n i * 2 ^ low) ∧
        a.1 % 2 ^ low = b.1 % 2 ^ low) := fun h ↦ hne ((heq_out.mp h).1 q₀ hq₀)
    rw [ite_eq_right hcond]

private lemma borrow_qubit_exists {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ)
    (hn : ∀ k, 1 ≤ n k) (i : Fin d) :
    ∃ b₀ : Fin (∑ k, n k),
      b₀.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ b₀.1 := by
  let k₀ : Fin d := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hk₀_ne : k₀ ≠ i := by
    intro h; have hv := congrArg Fin.val h; dsimp [k₀] at hv; split_ifs at hv <;> omega
  let off_k₀ := ∑ k with k₀ < k, n k
  have hsum_k₀ := kronEmbed_sum_decomp n k₀
  have hnk : 1 ≤ n k₀ := hn k₀
  let b₀ : Fin (∑ k, n k) := ⟨off_k₀, by omega⟩
  refine ⟨b₀, ?_⟩
  rcases lt_or_gt_of_ne hk₀_ne with hklt | hkgt
  · right
    have hsub : insert i (Finset.univ.filter fun k : Fin d ↦ i < k) ⊆
        Finset.univ.filter fun k : Fin d ↦ k₀ < k := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hk ⊢
      rcases hk with rfl | hki
      · exact hklt
      · exact lt_trans hklt hki
    have hnotin : i ∉ Finset.univ.filter (fun k : Fin d ↦ i < k) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := n) hsub
    rw [Finset.sum_insert hnotin] at hle
    dsimp [b₀, off_k₀]; omega
  · left
    have hsub : insert k₀ (Finset.univ.filter fun k : Fin d ↦ k₀ < k) ⊆
        Finset.univ.filter fun k : Fin d ↦ i < k := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hk ⊢
      rcases hk with rfl | hkk
      · exact hkgt
      · exact lt_trans hkgt hkk
    have hnotin : k₀ ∉ Finset.univ.filter (fun k : Fin d ↦ k₀ < k) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := n) hsub
    rw [Finset.sum_insert hnotin] at hle
    dsimp [b₀, off_k₀]; omega

/-! ### 4. Main Complexity Lemmas (`lm1DLCU`, `HD_lem`) and Theorems (`thm1`--`thm3`) -/

/-- Lemma 6.1 (`lm1DLCU`): Given access to a single ancilla qubit, every LCU unitary term of
$A_{n,1}$ (`α = 0`), $A_{n,2}$ (`α = 1`), and $A_{n,3}$ (`α = 2`) can be implemented using at most
$1$ $Z$ gate, $2$ Hadamard gates, and $O(n)$ $X$, CNOT, and Toffoli gates with circuit depth $O(n)$.
-/
theorem lemma_1d_lcu_cost {n : ℕ} (hn : 1 ≤ n) (α : Fin 3)
    (l : Fin (highDimNumTerms α)) :
    ∃ (gs : List (QuantumInformation.ElementaryGate (n + 1))),
      (let R := if h0 : α = 0 then dirUnitary n ⟨l.1, by simpa [h0] using l.isLt⟩
        else if h1 : α = 1 then perUnitary n ⟨l.1, by simpa [h1] using l.isLt⟩
        else nrUnitary n ⟨l.1, by
          have h2 : α = 2 := by omega
          simpa [h2] using l.isLt⟩
       ancillaRestrictMat (QuantumInformation.elemCircuitUnitary gs).toLinearMap = R) ∧
      QuantumInformation.elemCountH gs ≤ 2 ∧
      QuantumInformation.elemCountZ gs ≤ 1 ∧
      QuantumInformation.elemCountX gs ≤ 300 * n + 9 ∧
      QuantumInformation.elemCountCX gs ≤ 302 * n ∧
      QuantumInformation.elemCountToffoli gs ≤ 308 * n + 48 ∧
      QuantumInformation.elemCircuitDepth gs ≤ 910 * n + 60 := by
  by_cases h0 : α = 0
  · let l' : Fin 5 := ⟨l.1, by simpa [h0] using l.isLt⟩
    refine ⟨dirCircuit n l', ?_, ?_⟩
    · simp only [h0, ↓reduceDIte]; exact dirCircuit_matrix hn l'
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dirCircuit_counts hn l'
      exact ⟨h1, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h1 : α = 1
    · let l' : Fin 3 := ⟨l.1, by simpa [h1] using l.isLt⟩
      refine ⟨perCircuit n l', ?_, ?_⟩
      · simp only [h1, ↓reduceDIte]; exact perCircuit_matrix n l'
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := perCircuit_counts n l'
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have h2 : α = 2 := by omega
      let l' : Fin 10 := ⟨l.1, by simpa [h2] using l.isLt⟩
      refine ⟨nrCircuit n l', ?_, ?_⟩
      · simp only [h0, h1, ↓reduceDIte]; exact nrCircuit_matrix hn l'
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := nrCircuit_counts hn l'
        exact ⟨c1, c2, c3, by omega, c5, c6⟩

/-- Alias for `lemma_1d_lcu_cost` matching paper label `lm1DLCU`. -/
theorem lm1DLCU {n : ℕ} (hn : 1 ≤ n) (α : Fin 3) (l : Fin (highDimNumTerms α)) :
    ∃ (gs : List (QuantumInformation.ElementaryGate (n + 1))),
      (let R := if h0 : α = 0 then dirUnitary n ⟨l.1, by simpa [h0] using l.isLt⟩
        else if h1 : α = 1 then perUnitary n ⟨l.1, by simpa [h1] using l.isLt⟩
        else nrUnitary n ⟨l.1, by
          have h2 : α = 2 := by omega
          simpa [h2] using l.isLt⟩
       ancillaRestrictMat (QuantumInformation.elemCircuitUnitary gs).toLinearMap = R) ∧
      QuantumInformation.elemCountH gs ≤ 2 ∧
      QuantumInformation.elemCountZ gs ≤ 1 ∧
      QuantumInformation.elemCountX gs ≤ 300 * n + 9 ∧
      QuantumInformation.elemCountCX gs ≤ 302 * n ∧
      QuantumInformation.elemCountToffoli gs ≤ 308 * n + 48 ∧
      QuantumInformation.elemCircuitDepth gs ≤ 910 * n + 60 :=
  lemma_1d_lcu_cost hn α l

private lemma embed_blockAnc_counts {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (b₀ : Fin (∑ k, n k))
    (hb : b₀.1 < (∑ k with i < k, n k) ∨ (∑ k with i < k, n k) + n i ≤ b₀.1)
    {gs : List (QuantumInformation.ElementaryGate (n i + 1))} {nStar : ℕ} (hle : n i ≤ nStar)
    (hc : QuantumInformation.elemCountH gs ≤ 2 ∧ QuantumInformation.elemCountZ gs ≤ 1 ∧
      QuantumInformation.elemCountX gs ≤ 300 * n i + 9 ∧
      QuantumInformation.elemCountCX gs ≤ 302 * n i ∧
      QuantumInformation.elemCountToffoli gs ≤ 308 * n i + 48 ∧
      QuantumInformation.elemCircuitDepth gs ≤ 910 * n i + 60) :
    let gs' := QuantumInformation.embedElemCircuit (blockAncEmbed n i b₀ hb) gs
    QuantumInformation.elemCountH gs' ≤ 2 ∧ QuantumInformation.elemCountZ gs' ≤ 1 ∧
      QuantumInformation.elemCountX gs' ≤ 300 * nStar + 9 ∧
      QuantumInformation.elemCountCX gs' ≤ 302 * nStar ∧
      QuantumInformation.elemCountToffoli gs' ≤ 308 * nStar + 48 ∧
      QuantumInformation.elemCircuitDepth gs' ≤ 910 * nStar + 60 := by
  have hd' := (QuantumInformation.elemCircuitDepth_embedElemCircuit_le
    (blockAncEmbed n i b₀ hb) gs).trans hc.2.2.2.2.2
  simp only [QuantumInformation.elemCountH_embedElemCircuit,
    QuantumInformation.elemCountZ_embedElemCircuit, QuantumInformation.elemCountX_embedElemCircuit,
    QuantumInformation.elemCountCX_embedElemCircuit,
    QuantumInformation.elemCountToffoli_embedElemCircuit]
  refine ⟨hc.1, hc.2.1, by omega, by omega, by omega, hd'.trans (by omega)⟩

/-- Lemma 6.2 (`HD_lem`): For $d \ge 2$ and $n_i > 2$, every unitary $R^i_{\alpha_i, j}$ in the
higher-dimensional LCU decomposition of $L^d_{\mathbf{n}, \boldsymbol{\alpha}}$ can be implemented
without any ancilla qubits (borrowing a qubit from another axis $k_0 \ne i$) using at most $1$ $Z$
gate, $2$ Hadamard gates, and $O(n^*)$ $X$, CNOT, and Toffoli gates with circuit depth $O(n^*)$,
where $n^* = \max_k n_k$. -/
theorem lemma_highDim_lcu_cost {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ) (hn : ∀ i, 2 < n i)
    (α : Fin d → Fin 3) (i : Fin d) (j : Fin (highDimNumTerms (α i))) :
    let nStar := Finset.univ.sup n
    ∃ (gs : List (QuantumInformation.ElementaryGate (∑ k, n k))),
      QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary gs).toLinearMap =
        highDimUnitary n α i j ∧
      QuantumInformation.elemCountH gs ≤ 2 ∧
      QuantumInformation.elemCountZ gs ≤ 1 ∧
      QuantumInformation.elemCountX gs ≤ 300 * nStar + 9 ∧
      QuantumInformation.elemCountCX gs ≤ 302 * nStar ∧
      QuantumInformation.elemCountToffoli gs ≤ 308 * nStar + 48 ∧
      QuantumInformation.elemCircuitDepth gs ≤ 910 * nStar + 60 := by
  intro nStar
  have hle : n i ≤ nStar := Finset.le_sup (Finset.mem_univ i)
  have hni2 : 2 ≤ n i := by have := hn i; omega
  have hni1 : 1 ≤ n i := by omega
  obtain ⟨b₀, hb⟩ := borrow_qubit_exists hd n (fun k ↦ by have := hn k; omega) i
  by_cases h0 : α i = 0
  · let j' : Fin 5 := ⟨j.1, by simpa [h0] using j.isLt⟩
    refine ⟨QuantumInformation.embedElemCircuit (blockAncEmbed n i b₀ hb) (dirCircuit (n i) j'),
      ?_, ?_⟩
    · rw [highDimUnitary_def, dite_eq_left h0]
      exact ActsAsSystem.kronEmbed n i b₀ hb (dirCircuit_acts hni2 j')
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := dirCircuit_counts hni1 j'
      exact embed_blockAnc_counts n i b₀ hb hle
        ⟨c1, by omega, by omega, by omega, by omega, c6.trans (by omega)⟩
  · by_cases h1 : α i = 1
    · let j' : Fin 3 := ⟨j.1, by simpa [h1] using j.isLt⟩
      refine ⟨QuantumInformation.embedElemCircuit (blockAncEmbed n i b₀ hb) (perCircuit (n i) j'),
        ?_, ?_⟩
      · rw [highDimUnitary_def, dite_eq_right h0, dite_eq_left h1]
        exact ActsAsSystem.kronEmbed n i b₀ hb (perCircuit_acts (n i) j')
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := perCircuit_counts (n i) j'
        exact embed_blockAnc_counts n i b₀ hb hle
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have h2 : α i = 2 := by omega
      let j' : Fin 10 := ⟨j.1, by simpa [h2] using j.isLt⟩
      refine ⟨QuantumInformation.embedElemCircuit (blockAncEmbed n i b₀ hb) (nrCircuit (n i) j'),
        ?_, ?_⟩
      · rw [highDimUnitary_def, dite_eq_right h0, dite_eq_right h1]
        exact ActsAsSystem.kronEmbed n i b₀ hb (nrCircuit_acts hni2 j')
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := nrCircuit_counts hni1 j'
        exact embed_blockAnc_counts n i b₀ hb hle ⟨c1, c2, c3, by omega, c5, c6⟩

/-- Alias for `lemma_highDim_lcu_cost` matching paper label `HD_lem`. -/
theorem HD_lem {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ) (hn : ∀ i, 2 < n i)
    (α : Fin d → Fin 3) (i : Fin d) (j : Fin (highDimNumTerms (α i))) :
    let nStar := Finset.univ.sup n
    ∃ (gs : List (QuantumInformation.ElementaryGate (∑ k, n k))),
      QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary gs).toLinearMap =
        highDimUnitary n α i j ∧
      QuantumInformation.elemCountH gs ≤ 2 ∧ QuantumInformation.elemCountZ gs ≤ 1 ∧
      QuantumInformation.elemCountX gs ≤ 300 * nStar + 9 ∧
      QuantumInformation.elemCountCX gs ≤ 302 * nStar ∧
      QuantumInformation.elemCountToffoli gs ≤ 308 * nStar + 48 ∧
      QuantumInformation.elemCircuitDepth gs ≤ 910 * nStar + 60 :=
  lemma_highDim_lcu_cost hd n hn α i j

/-- Theorem 4.1 (`thm1`, Dirichlet Case): $A_{n,1} = \sum_{l=1}^5 c_{1,l} R_{1,l}$ with
$c_{1,l} \in \{1, -2, \pm \frac{1}{2}\}$ and each $R_{1,l}$ unitary, implemented with a single
ancilla using at most $2$ Hadamard gates and $O(n)$ $X$, CNOT, and Toffoli gates (and linear depth).
-/
theorem thm1 {n : ℕ} (hn : 1 ≤ n) :
    A_dir n = ∑ l : Fin 5, (dirCoeff l : ℂ) • dirUnitary n l ∧
      (∀ l, dirCoeff l = 1 ∨ dirCoeff l = -2 ∨ dirCoeff l = 1 / 2 ∨ dirCoeff l = -1 / 2) ∧
      (∀ l, dirUnitary n l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ancillaRestrictMat
        (QuantumInformation.elemCircuitUnitary (dirCircuit n l)).toLinearMap = dirUnitary n l) ∧
      (∀ l, QuantumInformation.elemCountH (dirCircuit n l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (dirCircuit n l) = 0) ∧
      (∀ l, QuantumInformation.elemCountX (dirCircuit n l) ≤ 300 * n + 6) ∧
      (∀ l, QuantumInformation.elemCountCX (dirCircuit n l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (dirCircuit n l) ≤ 308 * n + 16) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (dirCircuit n l) ≤ 910 * n + 24) := by
  refine ⟨?_, ?_, dirUnitary_mem_unitaryGroup n, dirCircuit_matrix hn,
    fun l ↦ (dirCircuit_counts hn l).1,
    fun l ↦ (dirCircuit_counts hn l).2.1,
    fun l ↦ (dirCircuit_counts hn l).2.2.1,
    fun l ↦ by have := (dirCircuit_counts hn l).2.2.2.1; omega,
    fun l ↦ (dirCircuit_counts hn l).2.2.2.2.1,
    fun l ↦ (dirCircuit_counts hn l).2.2.2.2.2⟩
  · rw [A_dir_lcu hn, Fin.sum_univ_five]
    simp only [dirCoeff_def, dirUnitary_def]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  · intro l; rw [dirCoeff_def]; fin_cases l <;> simp

/-- Remark following Theorem 4.1 (`thm1`): Two of the five `dirUnitary` terms (`l = 0` and
`l = 3`) are tensor products of single-qubit Pauli matrices ($I^{\otimes n}$ and $X^{\otimes n}$).
-/
theorem thm1_remark_pauli_terms (n : ℕ) :
    dirUnitary n 0 = tensorPow gateI n ∧ dirUnitary n 3 = tensorPow gateX n := by
  rw [dirUnitary_def, dirUnitary_def]; dsimp only
  exact ⟨pauliI_eq_tensorPow n, pauliX_def n⟩

/-- Theorem 4.2 (`thm2`, Neumann/Robin Case): $A_{n,3} = \sum_{l=1}^{10} c_{3,l} R_{3,l}$ with
$c_{3,l} \in \mathbb{R}$ and each $R_{3,l}$ unitary, implemented with a single ancilla using at
most $1$ $Z$ gate, $2$ Hadamard gates, and $O(n)$ $X$, CNOT, and Toffoli gates (and linear depth).
-/
theorem thm2 {n : ℕ} (hn : 1 ≤ n) (a₀ a₁ : ℝ) :
    A_nr n a₀ a₁ = ∑ l : Fin 10, (nrCoeff n a₀ a₁ l : ℂ) • nrUnitary n l ∧
      (∀ l, nrUnitary n l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) ∧
      (∀ l, ancillaRestrictMat
        (QuantumInformation.elemCircuitUnitary (nrCircuit n l)).toLinearMap = nrUnitary n l) ∧
      (∀ l, QuantumInformation.elemCountH (nrCircuit n l) ≤ 2) ∧
      (∀ l, QuantumInformation.elemCountZ (nrCircuit n l) ≤ 1) ∧
      (∀ l, QuantumInformation.elemCountX (nrCircuit n l) ≤ 300 * n + 9) ∧
      (∀ l, QuantumInformation.elemCountCX (nrCircuit n l) ≤ 302 * n) ∧
      (∀ l, QuantumInformation.elemCountToffoli (nrCircuit n l) ≤ 308 * n + 48) ∧
      (∀ l, QuantumInformation.elemCircuitDepth (nrCircuit n l) ≤ 910 * n + 60) :=
  ⟨A_nr_lcu hn a₀ a₁, nrUnitary_mem_unitaryGroup n, nrCircuit_matrix hn,
    fun l ↦ (nrCircuit_counts hn l).1,
    fun l ↦ (nrCircuit_counts hn l).2.1,
    fun l ↦ (nrCircuit_counts hn l).2.2.1,
    fun l ↦ by have := (nrCircuit_counts hn l).2.2.2.1; omega,
    fun l ↦ (nrCircuit_counts hn l).2.2.2.2.1,
    fun l ↦ (nrCircuit_counts hn l).2.2.2.2.2⟩

/-- Remark following Theorem 4.2 (`thm2`): Under pure Neumann boundary conditions ($a_0 = a_1 = 0$),
three coefficients vanish, leaving only $7$ nontrivial unitary terms. -/
theorem thm2_remark_neumann_seven (n : ℕ) :
    nrCoeff n 0 0 3 = 0 ∧ nrCoeff n 0 0 7 = 0 ∧ nrCoeff n 0 0 8 = 0 :=
  nrCoeff_neumann_vanish n

/-- Theorem 4.3 (`thm3`, Higher-Dimensions) and Remark: For $d \ge 2$ and $n_i > 2$,
$L^d_{\mathbf{n}, \boldsymbol{\alpha}}$ admits an LCU decomposition with $L_{\alpha_i} \le 10$
real-weighted unitary terms per axis, each implemented without any ancilla qubits using at most
$1$ $Z$ gate, $2$ Hadamard gates, and $O(n^*)$ $X$, CNOT, and Toffoli gates with depth $O(n^*)$,
where $n^* = \max_k n_k$. -/
theorem thm3 {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ) (hn : ∀ i, 2 < n i) (α : Fin d → Fin 3)
    (a₀ a₁ : Fin d → ℝ) :
    let nStar := Finset.univ.sup n
    L_highDim d n α a₀ a₁ =
      ∑ i : Fin d, ∑ j : Fin (highDimNumTerms (α i)),
        (highDimCoeff n α a₀ a₁ i j : ℂ) • highDimUnitary n α i j ∧
      (∀ i, highDimNumTerms (α i) ≤ 10) ∧
      (∀ i j, highDimUnitary n α i j ∈ Matrix.unitaryGroup (Fin (2 ^ ∑ k, n k)) ℂ) ∧
      (∀ i j, ∃ (gs : List (QuantumInformation.ElementaryGate (∑ k, n k))),
        QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary gs).toLinearMap =
          highDimUnitary n α i j ∧
        QuantumInformation.elemCountH gs ≤ 2 ∧
        QuantumInformation.elemCountZ gs ≤ 1 ∧
        QuantumInformation.elemCountX gs ≤ 300 * nStar + 9 ∧
        QuantumInformation.elemCountCX gs ≤ 302 * nStar ∧
        QuantumInformation.elemCountToffoli gs ≤ 308 * nStar + 48 ∧
        QuantumInformation.elemCircuitDepth gs ≤ 910 * nStar + 60) := by
  intro nStar
  refine ⟨L_highDim_lcu n (fun k ↦ by have := hn k; omega) α a₀ a₁, ?_,
    highDimUnitary_mem_unitaryGroup n α, fun i j ↦ lemma_highDim_lcu_cost hd n hn α i j⟩
  intro i
  rcases Nat.lt_trichotomy (α i).1 1 with h0 | h1 | h2
  · have : α i = 0 := Fin.ext (by omega); simp [this]
  · have : α i = 1 := Fin.ext h1; simp [this]
  · have : α i = 2 := Fin.ext (by omega); simp [this]

/-- Asymptotic `IsBigO` confirmation for `lm1DLCU` / `thm1` / `thm2`: gate counts and depths of
`dirCircuit n l` and `nrCircuit n l` are `O(n)` as `n → ∞`. -/
theorem oneDim_circuits_isBigO :
    (∀ l : Fin 5, (fun n ↦ (QuantumInformation.elemCountX (dirCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ)) ∧
      (fun n ↦ (QuantumInformation.elemCountCX (dirCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ)) ∧
      (fun n ↦ (QuantumInformation.elemCountToffoli (dirCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ)) ∧
      (fun n ↦ (QuantumInformation.elemCircuitDepth (dirCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ))) ∧
    (∀ l : Fin 10, (fun n ↦ (QuantumInformation.elemCountX (nrCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ)) ∧
      (fun n ↦ (QuantumInformation.elemCountCX (nrCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ)) ∧
      (fun n ↦ (QuantumInformation.elemCountToffoli (nrCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ)) ∧
      (fun n ↦ (QuantumInformation.elemCircuitDepth (nrCircuit n l) : ℝ)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ))) := by
  have hbound : ∀ (f : ℕ → ℕ) (c₁ c₀ : ℕ), (∀ n, 1 ≤ n → f n ≤ c₁ * n + c₀) →
      (fun n ↦ (f n : ℝ)) =O[Filter.atTop] (fun n ↦ (n : ℝ)) := by
    intro f c₁ c₀ hf
    refine Asymptotics.IsBigO.of_bound (c₁ + c₀ : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : (f n : ℝ) ≤ (c₁ : ℝ) * n + c₀ := by exact_mod_cast hf n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    nlinarith
  refine ⟨fun l ↦ ⟨hbound _ 300 6 fun n hn ↦ (dirCircuit_counts hn l).2.2.1,
      hbound _ 302 0 fun n hn ↦ by have := (dirCircuit_counts hn l).2.2.2.1; omega,
      hbound _ 308 16 fun n hn ↦ (dirCircuit_counts hn l).2.2.2.2.1,
      hbound _ 910 24 fun n hn ↦ (dirCircuit_counts hn l).2.2.2.2.2⟩,
    fun l ↦ ⟨hbound _ 300 9 fun n hn ↦ (nrCircuit_counts hn l).2.2.1,
      hbound _ 302 0 fun n hn ↦ by have := (nrCircuit_counts hn l).2.2.2.1; omega,
      hbound _ 308 48 fun n hn ↦ (nrCircuit_counts hn l).2.2.2.2.1,
      hbound _ 910 60 fun n hn ↦ (nrCircuit_counts hn l).2.2.2.2.2⟩⟩

end Papers.arxiv_2601_06370
