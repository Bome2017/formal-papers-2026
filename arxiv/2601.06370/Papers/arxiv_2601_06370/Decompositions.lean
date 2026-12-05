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

/-!
# Linear Combination of Unitaries (LCU) Decompositions

Exact matrix LCU identities from Section 5, Appendix A, and Appendix B of Hogancamp, Demirdjian,
and Gunlycke (`arXiv:2601.06370v1`):
- 1D periodic LCU `A_per_lcu` (Eq. `periodic_LCU`),
- 1D Dirichlet LCU `A_dir_lcu` and $C_n^-$ gate factorization `neg_cMinusMat_eq`
  (Eqs. `Cnd`–`DL3`),
- $\mathbb{T}$-basis tensor-product decompositions `tauZero_tensorPow_lcu`,
  `tauThree_tensorPow_lcu`, `tauWord_lcu` (Appendix A Eqs. `tau_zero`–`tau_6`), plus the
  refutation `tauWord_unscaled_ne` of the unscaled Eq. `tau_6`,
- 1D Neumann/Robin 10-term LCU `A_nr_lcu` (Eq. `NR_LCU`),
- Higher-dimensional mixed LCU `L_highDim_lcu` (Eqs. `higher_dim_LCU`–`High_D_rel_low`) and
  Appendix B 2D mixed Dirichlet--Robin boundary-vector verification.
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups

/-! ### 1. 1D Periodic and Dirichlet Decompositions (Sections 5.1–5.2) -/

/-- Exact 3-term LCU decomposition $A_{n,2} = -2 I^{\otimes n} + S_n + S_n^\dagger$
(Eq. `periodic_LCU`). -/
theorem A_per_lcu (n : ℕ) :
    A_per n = (-2 : ℂ) • pauliI n + incMat n + decMat n := by
  let _hnz : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
  have hpow := Nat.two_pow_pos n
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    A_per_apply, pauliI_apply, incMat_apply, decMat_apply]
  have h1 : (j = i + 1) ↔ j.1 = (i.1 + 1) % 2 ^ n := by
    simp [Fin.ext_iff, Fin.val_add]
  have h2 : (i = j + 1) ↔ i.1 = (j.1 + 1) % 2 ^ n := by
    simp [Fin.ext_iff, Fin.val_add]
  simp only [h1, h2]
  split_ifs <;> ring

/-- Decomposition $C_n = \frac{1}{2} C_n^- + \frac{1}{2} X^{\otimes n}$ (Eq. `Cnd`). -/
theorem cMat_eq_half_cMinus_add_pauliX (n : ℕ) :
    cMat n = (1 / 2 : ℂ) • cMinusMat n + (1 / 2 : ℂ) • pauliX n := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    cMat_apply, cMinusMat_apply, pauliX_apply]
  by_cases hsum : i.1 + j.1 + 1 = 2 ^ n
  · simp only [hsum, ↓reduceIte]
    by_cases h0 : i.1 = 0 ∨ i.1 + 1 = 2 ^ n
    · have hcond : (i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0) := by
        rcases h0 with h | h
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr ⟨h, by omega⟩
      simp only [hcond, ↓reduceIte, h0]
      norm_num
    · have hcond : ¬((i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0)) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact h0 (Or.inl h)
        · exact h0 (Or.inr h)
      simp only [hcond, ↓reduceIte, h0]
      norm_num
  · have hcond : ¬((i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    simp only [ite_eq_right hcond, ite_eq_right hsum]; norm_num

/-- Relation $A_{n,1} = A_{n,2} - \frac{1}{2} X^{\otimes n} - \frac{1}{2} C_n^-$
(Eq. `A2d`). -/
theorem A_dir_eq_A_per_sub {n : ℕ} (hn : 1 ≤ n) :
    A_dir n = A_per n - (1 / 2 : ℂ) • pauliX n - (1 / 2 : ℂ) • cMinusMat n := by
  let _hnz : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hsub : A_dir n = A_per n - cMat n := by
    ext i j
    have hi := i.isLt; have hj := j.isLt
    rw [Matrix.sub_apply, A_dir_apply, Matrix.poissonTridiag_apply, A_per_apply, cMat_apply]
    have hone : ((1 : Fin (2 ^ n)) : ℕ) = 1 :=
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ n)
    have h1 : (j = i + 1) ↔ (j.1 = i.1 + 1) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0) := by
      rw [Fin.ext_iff, Fin.val_add, hone]
      rcases Nat.lt_or_ge (i.1 + 1) (2 ^ n) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; constructor <;> intro h <;> [exact Or.inl h; omega]
      · have hil : i.1 + 1 = 2 ^ n := by omega
        constructor
        · intro h; exact Or.inr ⟨hil, h.trans (by rw [hil, Nat.mod_self])⟩
        · rintro (h | ⟨_, h⟩)
          · omega
          · exact h.trans (by rw [hil, Nat.mod_self])
    have h2' : (i = j + 1) ↔ (i.1 = j.1 + 1) ∨ (j.1 + 1 = 2 ^ n ∧ i.1 = 0) := by
      rw [Fin.ext_iff, Fin.val_add, hone]
      rcases Nat.lt_or_ge (j.1 + 1) (2 ^ n) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; constructor <;> intro h <;> [exact Or.inl h; omega]
      · have hjl : j.1 + 1 = 2 ^ n := by omega
        constructor
        · intro h; exact Or.inr ⟨hjl, h.trans (by rw [hjl, Nat.mod_self])⟩
        · rintro (h | ⟨_, h⟩)
          · omega
          · exact h.trans (by rw [hjl, Nat.mod_self])
    by_cases hij : i = j
    · subst hij
      have hne1 : ¬(i.1 = i.1 + 1 ∨ i.1 + 1 = 2 ^ n ∧ i.1 = 0) := by omega
      have hne2 : ¬((i.1 = 0 ∧ i.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ i.1 = 0)) := by omega
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne2]
      have h1f : (if i = i + 1 then (1 : ℂ) else 0) = 0 :=
        ite_eq_right (fun h ↦ hne1 (h1.mp h))
      rw [h1f]; norm_num
    · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      have hPR : ¬(i.1 + 1 = j.1 ∧ (i.1 + 1 = 2 ^ n ∧ j.1 = 0)) := by omega
      have hQS : ¬(j.1 + 1 = i.1 ∧ (i.1 = 0 ∧ j.1 + 1 = 2 ^ n)) := by omega
      have hPQ : ¬(i.1 + 1 = j.1 ∧ j.1 + 1 = i.1) := by omega
      have hRS : ¬((i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∧ (i.1 + 1 = 2 ^ n ∧ j.1 = 0)) := by omega
      have hsplit : ∀ (p q : Prop) [Decidable p] [Decidable q],
          ¬(p ∧ q) →
          (if p then (1 : ℂ) else 0) + (if q then 1 else 0) =
            if p ∨ q then 1 else 0 := by
        intro p q _ _ hpq
        by_cases hp : p
        · have hnq : ¬q := fun hq ↦ hpq ⟨hp, hq⟩
          simp only [hp, hnq, ↓reduceIte]; norm_num
        · by_cases hq : q
          · simp only [hp, hq, ↓reduceIte]; norm_num
          · simp only [hp, hq, ↓reduceIte]; norm_num
      have hP1 : (if j = i + 1 then (1 : ℂ) else 0) =
          (if i.1 + 1 = j.1 then 1 else 0) + if i.1 + 1 = 2 ^ n ∧ j.1 = 0 then 1 else 0 := by
        rw [hsplit _ _ hPR]
        by_cases h : j = i + 1
        · rw [ite_eq_left h, ite_eq_left ((h1.mp h).imp_left eq_comm.mp)]
        · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (h1.mpr (h'.imp_left eq_comm.mp))]
      have hP2 : (if i = j + 1 then (1 : ℂ) else 0) =
          (if j.1 + 1 = i.1 then 1 else 0) + if i.1 = 0 ∧ j.1 + 1 = 2 ^ n then 1 else 0 := by
        rw [hsplit _ _ hQS]
        by_cases h : i = j + 1
        · rw [ite_eq_left h, ite_eq_left ((h2'.mp h).imp eq_comm.mp And.comm.mp)]
        · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (h2'.mpr (h'.imp eq_comm.mp And.comm.mp))]
      have hA : (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (-1 : ℂ) else 0) =
          -(if i.1 + 1 = j.1 then 1 else 0) - if j.1 + 1 = i.1 then 1 else 0 := by
        by_cases hp : i.1 + 1 = j.1
        · have hnq : ¬(j.1 + 1 = i.1) := fun hq ↦ hPQ ⟨hp, hq⟩
          have hpq : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inl hp
          rw [ite_eq_left hpq, ite_eq_left hp, ite_eq_right hnq]; ring
        · by_cases hq : j.1 + 1 = i.1
          · have hpq : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inr hq
            rw [ite_eq_left hpq, ite_eq_right hp, ite_eq_left hq]; ring
          · have hpq : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by rintro (h | h) <;> contradiction
            rw [ite_eq_right hpq, ite_eq_right hp, ite_eq_right hq]; ring
      have hC : (if (i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0) then (1 : ℂ)
            else 0) =
          (if i.1 = 0 ∧ j.1 + 1 = 2 ^ n then 1 else 0) +
            if i.1 + 1 = 2 ^ n ∧ j.1 = 0 then 1 else 0 :=
        (hsplit _ _ hRS).symm
      rw [ite_eq_right hij', apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_zero, hA, hP1, hP2, hC, ite_eq_right hij]
      ring
  rw [hsub, cMat_eq_half_cMinus_add_pauliX]; ext i j; simp; ring

/-- Block matrix identity $(X \otimes I^{\otimes (n-1)}) B (X \otimes I^{\otimes (n-1)})$
(Eq. `int1`). -/
theorem firstX_mul_bMat_mul_firstX {n : ℕ} (hn : 1 ≤ n) (i j : Fin (2 ^ n)) :
    (firstX n * bMat n * firstX n) i j =
      if i.1 < 2 ^ (n - 1) ∧ j.1 < 2 ^ (n - 1) then
        (if i.1 + j.1 + 1 = 2 ^ (n - 1) then 1 else 0)
      else if 2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ j.1 then
        (if i = j then 1 else 0)
      else 0 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ']
  have hi := i.isLt; have hj := j.isLt
  have hi2 : i.1 < 2 * 2 ^ (n - 1) := hpow ▸ hi
  have hj2 : j.1 < 2 * 2 ^ (n - 1) := hpow ▸ hj
  let si : Fin (2 ^ n) := ⟨(i.1 + 2 ^ (n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  let sj : Fin (2 ^ n) := ⟨(j.1 + 2 ^ (n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  have hmul : (firstX n * bMat n * firstX n) i j = bMat n si sj := by
    rw [Matrix.mul_apply, Finset.sum_eq_single sj]
    · rw [Matrix.mul_apply, Finset.sum_eq_single si]
      · have h1 : firstX n i si = 1 := by
          rw [firstX_apply, ite_eq_right (by omega), ite_eq_left rfl]
        have h2 : firstX n sj j = 1 := by
          rw [firstX_apply, ite_eq_right (by omega)]
          have hmod : (sj.1 + 2 ^ (n - 1)) % 2 ^ n = j.1 := by
            dsimp [sj]; rw [Nat.mod_add_mod,
              show j.1 + 2 ^ (n - 1) + 2 ^ (n - 1) = j.1 + 2 ^ n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [ite_eq_left hmod]
        rw [h1, h2, one_mul, mul_one]
      · intro k _ hki
        have h1 : firstX n i k = 0 := by
          rw [firstX_apply, ite_eq_right (by omega), ite_eq_right (Fin.val_ne_of_ne hki.symm)]
        rw [h1, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k _ hkj
      have h2 : firstX n k j = 0 := by
        rw [firstX_apply, ite_eq_right (by omega), ite_eq_right]
        intro heq; apply hkj; ext; dsimp [sj]
        have hmod : (k.1 + 2 ^ (n - 1) + 2 ^ (n - 1)) % 2 ^ n =
            (j.1 + 2 ^ (n - 1)) % 2 ^ n := by rw [← Nat.mod_add_mod, heq]
        rwa [show k.1 + 2 ^ (n - 1) + 2 ^ (n - 1) = k.1 + 2 ^ n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] at hmod
      rw [h2, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hmul, bMat_apply]
  have hsi : si.1 = if i.1 < 2 ^ (n - 1) then i.1 + 2 ^ (n - 1) else i.1 - 2 ^ (n - 1) := by
    dsimp [si]; split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show i.1 + 2 ^ (n - 1) = 2 ^ n + (i.1 - 2 ^ (n - 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsj : sj.1 = if j.1 < 2 ^ (n - 1) then j.1 + 2 ^ (n - 1) else j.1 - 2 ^ (n - 1) := by
    dsimp [sj]; split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show j.1 + 2 ^ (n - 1) = 2 ^ n + (j.1 - 2 ^ (n - 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  by_cases hi_top : i.1 < 2 ^ (n - 1) <;> by_cases hj_top : j.1 < 2 ^ (n - 1) <;>
    simp only [hi_top, hj_top, ite_true, ite_false] at hsi hsj
  · have h1 : ¬(si.1 < 2 ^ (n - 1) ∧ sj.1 < 2 ^ (n - 1)) := by omega
    have h2 : 2 ^ (n - 1) ≤ si.1 ∧ 2 ^ (n - 1) ≤ sj.1 := by omega
    have h3 : (si.1 + sj.1 + 1 = 3 * 2 ^ (n - 1)) ↔ (i.1 + j.1 + 1 = 2 ^ (n - 1)) := by omega
    simp only [ite_eq_left (⟨hi_top, hj_top⟩ : i.1 < 2 ^ (n - 1) ∧ j.1 < 2 ^ (n - 1)),
      ite_eq_right h1, ite_eq_left h2, h3]
  · have h1 : ¬(si.1 < 2 ^ (n - 1) ∧ sj.1 < 2 ^ (n - 1)) := by omega
    have h2 : ¬(2 ^ (n - 1) ≤ si.1 ∧ 2 ^ (n - 1) ≤ sj.1) := by omega
    have h3 : ¬(i.1 < 2 ^ (n - 1) ∧ j.1 < 2 ^ (n - 1)) := by omega
    have h4 : ¬(2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ j.1) := by omega
    simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  · have h1 : ¬(si.1 < 2 ^ (n - 1) ∧ sj.1 < 2 ^ (n - 1)) := by omega
    have h2 : ¬(2 ^ (n - 1) ≤ si.1 ∧ 2 ^ (n - 1) ≤ sj.1) := by omega
    have h3 : ¬(i.1 < 2 ^ (n - 1) ∧ j.1 < 2 ^ (n - 1)) := by omega
    have h4 : ¬(2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ j.1) := by omega
    simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  · have h1 : si.1 < 2 ^ (n - 1) ∧ sj.1 < 2 ^ (n - 1) := by omega
    have h2 : ¬(i.1 < 2 ^ (n - 1) ∧ j.1 < 2 ^ (n - 1)) := by omega
    have h3 : 2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ j.1 := by omega
    have hsij : (si = sj) ↔ (i = j) := by
      rw [Fin.ext_iff, Fin.ext_iff, hsi, hsj]; constructor <;> intro <;> omega
    simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, hsij]

/-- Embedding $I \otimes C_{n-1}(Z)$ on `Fin (2 ^ n)` for $n \ge 1$ (Eq. `basic_decomp_1`). -/
def idKronCkz (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if hn : 1 ≤ n then
    Matrix.reindex
      (finCongr (by cases n with | zero => omega | succ m => simp [Nat.pow_succ'] :
        2 * 2 ^ (n - 1) = 2 ^ n))
      (finCongr (by cases n with | zero => omega | succ m => simp [Nat.pow_succ'] :
        2 * 2 ^ (n - 1) = 2 ^ n))
      (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (ckzMat (n - 1)))
  else 1

theorem idKronCkz_def (n : ℕ) :
    idKronCkz n = if hn : 1 ≤ n then
      Matrix.reindex
        (finCongr (by cases n with | zero => omega | succ m => simp [Nat.pow_succ'] :
          2 * 2 ^ (n - 1) = 2 ^ n))
        (finCongr (by cases n with | zero => omega | succ m => simp [Nat.pow_succ'] :
          2 * 2 ^ (n - 1) = 2 ^ n))
        (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (ckzMat (n - 1)))
    else 1 := by rfl

theorem idKronCkz_mem_unitaryGroup (n : ℕ) :
    idKronCkz n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [idKronCkz_def]; split_ifs with hn
  · have h := kronMat_mem_unitaryGroup (one_mem (Matrix.unitaryGroup (Fin 2) ℂ))
      (ckzMat_mem_unitaryGroup (n - 1))
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h ⊢
    rw [Matrix.conjTranspose_reindex]
    let e := finCongr (by cases n with | zero => omega | succ m => simp [Nat.pow_succ'] :
      2 * 2 ^ (n - 1) = 2 ^ n)
    change (Matrix.reindexRingEquiv ℂ e _) * (Matrix.reindexRingEquiv ℂ e _ᴴ) = 1
    rw [← map_mul, h, map_one]
  · exact one_mem _

@[simp, grind =] theorem idKronCkz_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin (2 ^ n)) :
    idKronCkz n i j =
      if i = j then
        (if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then -1 else 1)
      else 0 := by
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ']
  rw [idKronCkz_def, dite_eq_left hn, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat_apply,
    finCongr_symm_apply, finCongr_symm_apply]
  set i' := i.cast hpow.symm
  set j' := j.cast hpow.symm
  have hid : (i'.divNat : Fin 2).1 = i.1 / 2 ^ (n - 1) := by rw [Fin.coe_divNat]; rfl
  have hjd : (j'.divNat : Fin 2).1 = j.1 / 2 ^ (n - 1) := by rw [Fin.coe_divNat]; rfl
  have him : (i'.modNat : Fin (2 ^ (n - 1))).1 = i.1 % 2 ^ (n - 1) := by
    rw [Fin.coe_modNat]; rfl
  have hjm : (j'.modNat : Fin (2 ^ (n - 1))).1 = j.1 % 2 ^ (n - 1) := by
    rw [Fin.coe_modNat]; rfl
  rw [Matrix.one_apply, ckzMat_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hjm, one_mul]
  · have hne : i'.divNat ≠ j'.divNat ∨ i'.modNat ≠ j'.modNat := by
      by_contra h; push Not at h; apply hij; ext
      have h1 := Nat.div_add_mod i.1 (2 ^ (n - 1))
      have h2 := Nat.div_add_mod j.1 (2 ^ (n - 1))
      have hd : i.1 / 2 ^ (n - 1) = j.1 / 2 ^ (n - 1) :=
        hid.symm.trans ((congrArg Fin.val h.1).trans hjd)
      have hm : i.1 % 2 ^ (n - 1) = j.1 % 2 ^ (n - 1) :=
        him.symm.trans ((congrArg Fin.val h.2).trans hjm)
      rw [hd, hm] at h1
      exact h1.symm.trans h2
    rcases hne with hd | hm
    · simp [hij, hd]
    · simp [hij, hm]

/-- Factorization $-C_n^- = (X \otimes I^{\otimes (n-1)}) B (X \otimes I^{\otimes (n-1)})
(I \otimes C_{n-1}(Z)) B (X \otimes I^{\otimes (n-1)})$ (Eq. `basic_decomp_1`). -/
theorem neg_cMinusMat_eq {n : ℕ} (hn : 1 ≤ n) :
    -cMinusMat n =
      firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ']
  have hbfx : ∀ a b : Fin (2 ^ n), (bMat n * firstX n) a b =
      if a.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ b.1 then
        (if b.1 - 2 ^ (n - 1) = a.1 then 1 else 0)
      else if 2 ^ (n - 1) ≤ a.1 ∧ b.1 < 2 ^ (n - 1) then
        (if a.1 + b.1 + 1 = 2 * 2 ^ (n - 1) then 1 else 0)
      else 0 := fun a b ↦ by
    let sb : Fin (2 ^ n) := ⟨(b.1 + 2 ^ (n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    have hmul : (bMat n * firstX n) a b = bMat n a sb := by
      rw [Matrix.mul_apply, Finset.sum_eq_single sb]
      · have h2 : firstX n sb b = 1 := by
          rw [firstX_apply, ite_eq_right (by omega)]
          have hmod : (sb.1 + 2 ^ (n - 1)) % 2 ^ n = b.1 := by
            dsimp [sb]; rw [Nat.mod_add_mod,
              show b.1 + 2 ^ (n - 1) + 2 ^ (n - 1) = b.1 + 2 ^ n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
          rw [ite_eq_left hmod]
        rw [h2, mul_one]
      · intro k _ hkb
        have h2 : firstX n k b = 0 := by
          rw [firstX_apply, ite_eq_right (by omega), ite_eq_right]
          intro heq; apply hkb; ext; dsimp [sb]
          have hmod : (k.1 + 2 ^ (n - 1) + 2 ^ (n - 1)) % 2 ^ n =
              (b.1 + 2 ^ (n - 1)) % 2 ^ n := by rw [← Nat.mod_add_mod, heq]
          rwa [show k.1 + 2 ^ (n - 1) + 2 ^ (n - 1) = k.1 + 2 ^ n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] at hmod
        rw [h2, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hmul, bMat_apply]
    have ha := a.isLt; have hb := b.isLt
    have ha2 : a.1 < 2 * 2 ^ (n - 1) := hpow ▸ ha
    have hb2 : b.1 < 2 * 2 ^ (n - 1) := hpow ▸ hb
    have hsb2 : sb.1 < 2 * 2 ^ (n - 1) := hpow ▸ sb.isLt
    have hsb : sb.1 = if b.1 < 2 ^ (n - 1) then b.1 + 2 ^ (n - 1) else b.1 - 2 ^ (n - 1) := by
      dsimp [sb]; split_ifs with h
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show b.1 + 2 ^ (n - 1) = 2 ^ n + (b.1 - 2 ^ (n - 1)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    by_cases ha_top : a.1 < 2 ^ (n - 1) <;> by_cases hb_top : b.1 < 2 ^ (n - 1) <;>
      simp only [hb_top, ite_true, ite_false] at hsb
    · have h1 : ¬(a.1 < 2 ^ (n - 1) ∧ sb.1 < 2 ^ (n - 1)) := by omega
      have h2 : ¬(2 ^ (n - 1) ≤ a.1 ∧ 2 ^ (n - 1) ≤ sb.1) := by omega
      have h3 : ¬(a.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ b.1) := by omega
      have h4 : ¬(2 ^ (n - 1) ≤ a.1 ∧ b.1 < 2 ^ (n - 1)) := by omega
      simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    · have h1 : a.1 < 2 ^ (n - 1) ∧ sb.1 < 2 ^ (n - 1) := by omega
      have h2 : a.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ b.1 := by omega
      have hasb : (a = sb) ↔ (b.1 - 2 ^ (n - 1) = a.1) := by
        rw [Fin.ext_iff, hsb]; constructor <;> intro <;> omega
      simp only [ite_eq_left h1, ite_eq_left h2, hasb]
    · have h1 : ¬(a.1 < 2 ^ (n - 1) ∧ sb.1 < 2 ^ (n - 1)) := by omega
      have h2 : 2 ^ (n - 1) ≤ a.1 ∧ 2 ^ (n - 1) ≤ sb.1 := by omega
      have h3 : ¬(a.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ b.1) := by omega
      have h4 : 2 ^ (n - 1) ≤ a.1 ∧ b.1 < 2 ^ (n - 1) := by omega
      have h5 : (a.1 + sb.1 + 1 = 3 * 2 ^ (n - 1)) ↔ (a.1 + b.1 + 1 = 2 * 2 ^ (n - 1)) := by
        rw [hsb]; omega
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, h5]
    · have h1 : ¬(a.1 < 2 ^ (n - 1) ∧ sb.1 < 2 ^ (n - 1)) := by omega
      have h2 : ¬(2 ^ (n - 1) ≤ a.1 ∧ 2 ^ (n - 1) ≤ sb.1) := by omega
      have h3 : ¬(a.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ b.1) := by omega
      have h4 : ¬(2 ^ (n - 1) ≤ a.1 ∧ b.1 < 2 ^ (n - 1)) := by omega
      simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  ext i j
  have hi := i.isLt; have hj := j.isLt
  have hi2 : i.1 < 2 * 2 ^ (n - 1) := hpow ▸ hi
  have hj2 : j.1 < 2 * 2 ^ (n - 1) := hpow ▸ hj
  have hassoc : firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n =
      (firstX n * bMat n * firstX n) * (idKronCkz n * (bMat n * firstX n)) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Matrix.neg_apply, cMinusMat_apply]
  have hmid : ∀ k : Fin (2 ^ n), (idKronCkz n * (bMat n * firstX n)) k j =
      (if k.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then -1 else 1) *
        (bMat n * firstX n) k j := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [idKronCkz_apply hn, ite_eq_left rfl]
    · intro x _ hxk; rw [idKronCkz_apply hn, ite_eq_right hxk.symm, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hmid, firstX_mul_bMat_mul_firstX hn, hbfx]
  by_cases hi_top : i.1 < 2 ^ (n - 1)
  · by_cases hj_top : j.1 < 2 ^ (n - 1)
    · calc
        (-if i.1 + j.1 + 1 = 2 ^ n then
            (if i.1 = 0 ∨ i.1 + 1 = 2 ^ n then (1 : ℂ) else -1) else 0) = 0 := by
          rw [ite_eq_right (show ¬(i.1 + j.1 + 1 = 2 ^ n) by omega), neg_zero]
        _ = ∑ x : Fin (2 ^ n),
            (if i.1 < 2 ^ (n - 1) ∧ x.1 < 2 ^ (n - 1) then
              if i.1 + x.1 + 1 = 2 ^ (n - 1) then (1 : ℂ) else 0
            else if 2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ x.1 then if i = x then 1 else 0 else 0) *
            ((if x.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then -1 else 1) *
              if x.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ j.1 then
                if j.1 - 2 ^ (n - 1) = x.1 then 1 else 0
              else if 2 ^ (n - 1) ≤ x.1 ∧ j.1 < 2 ^ (n - 1) then
                if x.1 + j.1 + 1 = 2 * 2 ^ (n - 1) then 1 else 0 else 0) := by
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k.1 < 2 ^ (n - 1)
          · rw [ite_eq_right (show ¬(k.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ j.1) by omega),
              ite_eq_right (show ¬(2 ^ (n - 1) ≤ k.1 ∧ j.1 < 2 ^ (n - 1)) by omega),
              mul_zero, mul_zero]
          · rw [ite_eq_right (show ¬(i.1 < 2 ^ (n - 1) ∧ k.1 < 2 ^ (n - 1)) by omega),
              ite_eq_right (show ¬(2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ k.1) by omega),
              zero_mul]
    · have hj_ge : 2 ^ (n - 1) ≤ j.1 := by omega
      let k₀ : Fin (2 ^ n) := ⟨j.1 - 2 ^ (n - 1), by omega⟩
      have hk₀_lt : k₀.1 < 2 ^ (n - 1) := by dsimp [k₀]; omega
      rw [Finset.sum_eq_single k₀]
      · rw [ite_eq_left (⟨hi_top, hk₀_lt⟩ : i.1 < 2 ^ (n - 1) ∧ k₀.1 < 2 ^ (n - 1)),
          ite_eq_left (⟨hk₀_lt, hj_ge⟩ : k₀.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ j.1)]
        have hk₀_mod : k₀.1 % 2 ^ (n - 1) = j.1 - 2 ^ (n - 1) :=
          Nat.mod_eq_of_lt (by dsimp [k₀]; omega)
        have hk₀_eq : j.1 - 2 ^ (n - 1) = k₀.1 := rfl
        rw [hk₀_mod, ite_eq_left hk₀_eq, mul_one]
        by_cases hsum : i.1 + j.1 + 1 = 2 ^ n
        · have h1 : i.1 + k₀.1 + 1 = 2 ^ (n - 1) := by dsimp [k₀]; omega
          rw [ite_eq_left hsum, ite_eq_left h1, one_mul]
          by_cases hi0 : i.1 = 0
          · have h2 : j.1 - 2 ^ (n - 1) + 1 = 2 ^ (n - 1) := by omega
            rw [ite_eq_left h2, ite_eq_left (Or.inl hi0)]
          · have h2 : ¬(j.1 - 2 ^ (n - 1) + 1 = 2 ^ (n - 1)) := by omega
            have h3 : ¬(i.1 = 0 ∨ i.1 + 1 = 2 ^ n) := by omega
            rw [ite_eq_right h2, ite_eq_right h3]; norm_num
        · have h1 : ¬(i.1 + k₀.1 + 1 = 2 ^ (n - 1)) := by dsimp [k₀]; omega
          rw [ite_eq_right hsum, ite_eq_right h1, zero_mul, neg_zero]
      · intro k _ hkk₀
        by_cases hk : k.1 < 2 ^ (n - 1)
        · have hne : ¬(j.1 - 2 ^ (n - 1) = k.1) := fun h ↦ hkk₀ (Fin.ext h.symm)
          rw [ite_eq_left (⟨hk, hj_ge⟩ : k.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ j.1),
            ite_eq_right hne, mul_zero, mul_zero]
        · rw [ite_eq_right (show ¬(i.1 < 2 ^ (n - 1) ∧ k.1 < 2 ^ (n - 1)) by omega),
            ite_eq_right (show ¬(2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ k.1) by omega),
            zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hi_ge : 2 ^ (n - 1) ≤ i.1 := by omega
    by_cases hj_top : j.1 < 2 ^ (n - 1)
    · rw [Finset.sum_eq_single i]
      · rw [ite_eq_right (show ¬(i.1 < 2 ^ (n - 1) ∧ i.1 < 2 ^ (n - 1)) by omega),
          ite_eq_left (⟨hi_ge, hi_ge⟩ : 2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ i.1),
          ite_eq_left rfl, one_mul,
          ite_eq_right (show ¬(i.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ j.1) by omega),
          ite_eq_left (⟨hi_ge, hj_top⟩ : 2 ^ (n - 1) ≤ i.1 ∧ j.1 < 2 ^ (n - 1))]
        have hmod : i.1 % 2 ^ (n - 1) = i.1 - 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hi_ge]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        by_cases hsum : i.1 + j.1 + 1 = 2 ^ n
        · have h1 : i.1 + j.1 + 1 = 2 * 2 ^ (n - 1) := by omega
          rw [ite_eq_left hsum, ite_eq_left h1, mul_one]
          by_cases hil : i.1 + 1 = 2 ^ n
          · have h2 : i.1 - 2 ^ (n - 1) + 1 = 2 ^ (n - 1) := by omega
            rw [ite_eq_left h2, ite_eq_left (Or.inr hil)]
          · have h2 : ¬(i.1 - 2 ^ (n - 1) + 1 = 2 ^ (n - 1)) := by omega
            have h3 : ¬(i.1 = 0 ∨ i.1 + 1 = 2 ^ n) := by omega
            rw [ite_eq_right h2, ite_eq_right h3]; norm_num
        · have h1 : ¬(i.1 + j.1 + 1 = 2 * 2 ^ (n - 1)) := by omega
          rw [ite_eq_right hsum, ite_eq_right h1, mul_zero, neg_zero]
      · intro k _ hki
        by_cases hk : k.1 < 2 ^ (n - 1)
        · rw [ite_eq_right (show ¬(i.1 < 2 ^ (n - 1) ∧ k.1 < 2 ^ (n - 1)) by omega),
            ite_eq_right (show ¬(2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ k.1) by omega),
            zero_mul]
        · have hk_ge : 2 ^ (n - 1) ≤ k.1 := by omega
          rw [ite_eq_right (show ¬(i.1 < 2 ^ (n - 1) ∧ k.1 < 2 ^ (n - 1)) by omega),
            ite_eq_left (⟨hi_ge, hk_ge⟩ : 2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ k.1),
            ite_eq_right hki.symm, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · calc
        (-if i.1 + j.1 + 1 = 2 ^ n then
            (if i.1 = 0 ∨ i.1 + 1 = 2 ^ n then (1 : ℂ) else -1) else 0) = 0 := by
          rw [ite_eq_right (show ¬(i.1 + j.1 + 1 = 2 ^ n) by omega), neg_zero]
        _ = ∑ x : Fin (2 ^ n),
            (if i.1 < 2 ^ (n - 1) ∧ x.1 < 2 ^ (n - 1) then
              if i.1 + x.1 + 1 = 2 ^ (n - 1) then (1 : ℂ) else 0
            else if 2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ x.1 then if i = x then 1 else 0 else 0) *
            ((if x.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then -1 else 1) *
              if x.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ j.1 then
                if j.1 - 2 ^ (n - 1) = x.1 then 1 else 0
              else if 2 ^ (n - 1) ≤ x.1 ∧ j.1 < 2 ^ (n - 1) then
                if x.1 + j.1 + 1 = 2 * 2 ^ (n - 1) then 1 else 0 else 0) := by
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k.1 < 2 ^ (n - 1)
          · rw [ite_eq_right (show ¬(i.1 < 2 ^ (n - 1) ∧ k.1 < 2 ^ (n - 1)) by omega),
              ite_eq_right (show ¬(2 ^ (n - 1) ≤ i.1 ∧ 2 ^ (n - 1) ≤ k.1) by omega),
              zero_mul]
          · rw [ite_eq_right (show ¬(k.1 < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ j.1) by omega),
              ite_eq_right (show ¬(2 ^ (n - 1) ≤ k.1 ∧ j.1 < 2 ^ (n - 1)) by omega),
              mul_zero, mul_zero]

/-- Fundamental 5-term LCU decomposition of the 1D Dirichlet Laplacian $A_{n,1}$ (Eq. `DL3`). -/
theorem A_dir_lcu {n : ℕ} (hn : 1 ≤ n) :
    A_dir n =
      (-2 : ℂ) • pauliI n + incMat n + decMat n + (-1 / 2 : ℂ) • pauliX n +
        (1 / 2 : ℂ) • (firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n) := by
  rw [A_dir_eq_A_per_sub hn, A_per_lcu, ← neg_cMinusMat_eq hn]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### 2. $\mathbb{T}$-Basis Decompositions and 1D Neumann/Robin LCU (Section 5.3 & Appendix A) -/

private lemma tensorPow_tauZero_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    tensorPow tauZero n i j = if i.1 = 0 ∧ j.1 = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj; simp
  | succ k ih =>
    rw [tensorPow_def]
    let i' : Fin (2 ^ k * 2) := i; let j' : Fin (2 ^ k * 2) := j
    change kronMat (tensorPow tauZero k) tauZero i' j' = _
    rw [kronMat_apply, ih]
    have hi' : i'.1 = i.1 := rfl; have hj' : j'.1 = j.1 := rfl
    have hid : (i'.divNat : Fin (2 ^ k)).1 = i.1 / 2 := by rw [Fin.coe_divNat, hi']
    have hjd : (j'.divNat : Fin (2 ^ k)).1 = j.1 / 2 := by rw [Fin.coe_divNat, hj']
    have him : (i'.modNat : Fin 2).1 = i.1 % 2 := by rw [Fin.coe_modNat, hi']
    have hjm : (j'.modNat : Fin 2).1 = j.1 % 2 := by rw [Fin.coe_modNat, hj']
    have h3 : i'.modNat = 0 ↔ i.1 % 2 = 0 := by rw [Fin.ext_iff, Fin.val_zero, him]
    have h4 : j'.modNat = 0 ↔ j.1 % 2 = 0 := by rw [Fin.ext_iff, Fin.val_zero, hjm]
    have hconj : (i'.modNat = 0 ∧ j'.modNat = 0) ↔ (i.1 % 2 = 0 ∧ j.1 % 2 = 0) :=
      and_congr h3 h4
    have hite2 : (if i'.modNat = 0 ∧ j'.modNat = 0 then (1 : ℂ) else 0) =
        if i.1 % 2 = 0 ∧ j.1 % 2 = 0 then 1 else 0 := by
      by_cases h : i'.modNat = 0 ∧ j'.modNat = 0
      · rw [ite_eq_left h, ite_eq_left (hconj.mp h)]
      · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hconj.mpr h')]
    rw [tauZero_apply, hid, hjd, hite2]
    have hdi := Nat.div_add_mod i.1 2; have hdj := Nat.div_add_mod j.1 2
    by_cases hA : i.1 / 2 = 0 ∧ j.1 / 2 = 0
    · by_cases hB : i.1 % 2 = 0 ∧ j.1 % 2 = 0
      · have hC : i.1 = 0 ∧ j.1 = 0 := ⟨by omega, by omega⟩
        rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, mul_one]
      · have hC : ¬(i.1 = 0 ∧ j.1 = 0) := by omega
        rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, mul_zero]
    · have hC : ¬(i.1 = 0 ∧ j.1 = 0) := by omega
      rw [ite_eq_right hA, ite_eq_right hC, zero_mul]

/-- 4-term LCU decomposition of $\tau_0^{\otimes n}$ (Eq. `tau_zero`). -/
theorem tauZero_tensorPow_lcu {n : ℕ} (hn : 1 ≤ n) :
    tensorPow tauZero n =
      (1 / 4 : ℂ) • (pauliX n * cMinusMat n + pauliI n +
        pauliX n * cMinusMat n * lastZ n + lastZ n) := by
  have hn0 : n ≠ 0 := by omega
  set M := 2 ^ (n - 1)
  have hpow : (2 ^ n : ℕ) = 2 * M := by
    cases n with
    | zero => omega
    | succ m => simp [M, Nat.pow_succ']
  have hxc : ∀ a b : Fin (2 ^ n), (pauliX n * cMinusMat n) a b =
      if a = b then (if a.1 = 0 ∨ a.1 + 1 = 2 ^ n then 1 else -1) else 0 := fun a b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
    · have ha := a.isLt; have hb := b.isLt
      have hrev : a.1 + (Fin.rev a).1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
      rw [pauliX_apply, ite_eq_left hrev, one_mul, cMinusMat_apply]
      have hiff : ((Fin.rev a).1 + b.1 + 1 = 2 ^ n) ↔ (a = b) := by
        rw [Fin.ext_iff, Fin.val_rev]; omega
      have h0 : ((Fin.rev a).1 = 0 ∨ (Fin.rev a).1 + 1 = 2 ^ n) ↔
          (a.1 = 0 ∨ a.1 + 1 = 2 ^ n) := by rw [Fin.val_rev]; omega
      simp_rw [hiff, h0]
    · intro k _ hk
      have ha := a.isLt
      have hne : a.1 + k.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
      rw [pauliX_apply, ite_eq_right hne, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  ext i j
  rw [tensorPow_tauZero_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, smul_eq_mul]
  have hxcz : (pauliX n * cMinusMat n * lastZ n) i j =
      (pauliX n * cMinusMat n) i j * lastZ n j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hkj; rw [lastZ_apply, ite_eq_right hn0, ite_eq_right hkj, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hxcz, hxc, pauliI_apply, lastZ_apply, ite_eq_right hn0]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hi0 : i.1 = 0
    · have hlhs : i.1 = 0 ∧ i.1 = 0 := ⟨hi0, hi0⟩
      have hmod : ¬(i.1 % 2 = 1) := by omega
      rw [ite_eq_left hlhs, ite_eq_left (Or.inl hi0), ite_eq_right hmod]; norm_num
    · by_cases hil : i.1 + 1 = 2 ^ n
      · have hlhs : ¬(i.1 = 0 ∧ i.1 = 0) := fun h ↦ hi0 h.1
        have hmod : i.1 % 2 = 1 := by omega
        rw [ite_eq_right hlhs, ite_eq_left (Or.inr hil), ite_eq_left hmod]; norm_num
      · have hlhs : ¬(i.1 = 0 ∧ i.1 = 0) := fun h ↦ hi0 h.1
        have hor : ¬(i.1 = 0 ∨ i.1 + 1 = 2 ^ n) := not_or.mpr ⟨hi0, hil⟩
        rw [ite_eq_right hlhs, ite_eq_right hor]
        rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
        · have hmod : ¬(i.1 % 2 = 1) := by omega
          rw [ite_eq_right hmod]; norm_num
        · rw [ite_eq_left hm]; norm_num
  · have hlhs : ¬(i.1 = 0 ∧ j.1 = 0) := fun ⟨h1, h2⟩ ↦ hij (Fin.ext (by omega))
    simp only [ite_eq_right hlhs, ite_eq_right hij]; norm_num

/-- 4-term LCU decomposition of $\tau_3^{\otimes n}$ (Eq. `tau_3`). -/
theorem tauThree_tensorPow_lcu {n : ℕ} (hn : 1 ≤ n) :
    tensorPow tauThree n =
      (1 / 4 : ℂ) • (pauliX n * cMinusMat n + pauliI n -
        pauliX n * cMinusMat n * lastZ n - lastZ n) := by
  have hn0 : n ≠ 0 := by omega
  set M := 2 ^ (n - 1)
  have heven2 : (2 ^ n : ℕ) = 2 * M := by
    cases n with
    | zero => omega
    | succ m => simp [M, Nat.pow_succ']
  rw [← gateX_mul_tauZero_mul_gateX, tensorPow_mul, tensorPow_mul, ← pauliX_def,
    tauZero_tensorPow_lcu hn]
  have hcom : pauliX n * lastZ n = -(lastZ n * pauliX n) := by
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
  have hsym : cMinusMat n * pauliX n = pauliX n * cMinusMat n := by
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
  have hxc : pauliX n * (pauliX n * cMinusMat n) * pauliX n = pauliX n * cMinusMat n := by
    calc pauliX n * (pauliX n * cMinusMat n) * pauliX n
        = (pauliX n * pauliX n) * (cMinusMat n * pauliX n) := by simp only [Matrix.mul_assoc]
      _ = pauliX n * cMinusMat n := by rw [pauliX_mul_self, one_mul, hsym]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [pauliI_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, pauliX_mul_self]
  have h1 : pauliX n * (pauliX n * cMinusMat n * lastZ n) * pauliX n =
      -(pauliX n * cMinusMat n * lastZ n) := by
    calc pauliX n * (pauliX n * cMinusMat n * lastZ n) * pauliX n
        = (pauliX n * pauliX n) * (cMinusMat n * (lastZ n * pauliX n)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * (cMinusMat n * -(pauliX n * lastZ n)) := by
          have hcom' : lastZ n * pauliX n = -(pauliX n * lastZ n) := by rw [hcom, neg_neg]
          rw [pauliX_mul_self, hcom']
      _ = -(cMinusMat n * pauliX n * lastZ n) := by
          simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(pauliX n * cMinusMat n * lastZ n) := by rw [hsym]
  have h2 : pauliX n * lastZ n * pauliX n = -lastZ n := by
    rw [hcom, Matrix.neg_mul, Matrix.mul_assoc, pauliX_mul_self, Matrix.mul_one]
  rw [hxc, h1, h2]; abel

/-- Selector for $\tau_r \in \mathbb{T}$ (`0..3` $\mapsto \tau_0..\tau_3$). -/
def tauChoice : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => tauZero | 1 => tauOne | 2 => tauTwo | 3 => tauThree

/-- Tensor product $\bigotimes_{j=1}^n \tau_{r_j}$ on `Fin (2 ^ n)` (Appendix A Eq. `tau_4`). -/
def tauWord : (n : ℕ) → (Fin n → Fin 4) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _ => 1
  | k + 1, r => kronMat (tauWord k (fun i ↦ r i.castSucc)) (tauChoice (r (Fin.last k)))

/-- Tensor product of single-qubit $X$ and $I$ gates indexed by a Boolean mask. -/
def pauliXMask : (n : ℕ) → (Fin n → Bool) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _ => 1
  | k + 1, b =>
    kronMat (pauliXMask k (fun i ↦ b i.castSucc)) (if b (Fin.last k) then gateX else gateI)

theorem pauliXMask_zero (b : Fin 0 → Bool) : pauliXMask 0 b = 1 := by rfl

theorem pauliXMask_succ (k : ℕ) (b : Fin (k + 1) → Bool) :
    pauliXMask (k + 1) b =
      kronMat (pauliXMask k (fun i ↦ b i.castSucc)) (if b (Fin.last k) then gateX else gateI) := by
  rfl

theorem pauliXMask_mem_unitaryGroup (n : ℕ) (b : Fin n → Bool) :
    pauliXMask n b ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  induction n with
  | zero => change (1 : Matrix _ _ ℂ) ∈ _; exact one_mem _
  | succ k ih =>
    apply kronMat_mem_unitaryGroup (ih _)
    split_ifs
    · exact gateX_mem_unitaryGroup
    · exact gateI_mem_unitaryGroup

/-- Factorization $\bigotimes_{j=1}^n \tau_{r_j} = (\bigotimes X^{\nu_{r_j}}) \tau_0^{\otimes n}
(\bigotimes X^{\sigma_{r_j}})$ (Appendix A Eqs. `tau_4`–`tau_5`). -/
theorem tauWord_factor (n : ℕ) (r : Fin n → Fin 4) :
    tauWord n r =
      pauliXMask n (fun i ↦ decide (r i = 2 ∨ r i = 3)) *
        tensorPow tauZero n *
        pauliXMask n (fun i ↦ decide (r i = 1 ∨ r i = 3)) := by
  induction n with
  | zero => simp [tauWord, pauliXMask, tensorPow_zero]
  | succ k ih =>
    rw [tauWord.eq_2, pauliXMask.eq_2, pauliXMask.eq_2, tensorPow_def, ih]
    set X1 := pauliXMask k fun i ↦ decide (r i.castSucc = 2 ∨ r i.castSucc = 3)
    set X2 := pauliXMask k fun i ↦ decide (r i.castSucc = 1 ∨ r i.castSucc = 3)
    set g1 := if decide (r (Fin.last k) = 2 ∨ r (Fin.last k) = 3) = true then gateX else gateI
    set g2 := if decide (r (Fin.last k) = 1 ∨ r (Fin.last k) = 3) = true then gateX else gateI
    have hsingle : tauChoice (r (Fin.last k)) = g1 * tauZero * g2 := by
      have hcase : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      rcases hcase (r (Fin.last k)) with h | h | h | h
      · simp [g1, g2, h, tauChoice, gateI_def]
      · simp [g1, g2, h, tauChoice, gateI_def, tauZero_mul_gateX]
      · simp [g1, g2, h, tauChoice, gateI_def, gateX_mul_tauZero]
      · simp [g1, g2, h, tauChoice, gateX_mul_tauZero_mul_gateX]
    have hk : kronMat (X1 * tensorPow tauZero k * X2) (g1 * tauZero * g2) =
        kronMat X1 g1 * kronMat (tensorPow tauZero k) tauZero * kronMat X2 g2 := by
      rw [kronMat_mul, kronMat_mul X1 (tensorPow tauZero k) g1 tauZero]
    rw [hsingle]
    exact hk

/-- Repaired 4-term LCU decomposition for $\bigotimes_{j=1}^n \tau_{r_j}$ with the required
$\frac{1}{4}$ prefactor (Appendix A Eq. `tau_6`). -/
theorem tauWord_lcu {n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin 4) :
    tauWord n r =
      (1 / 4 : ℂ) •
        (pauliXMask n (fun i ↦ decide (r i = 2 ∨ r i = 3)) *
          (pauliI n + lastZ n + pauliX n * cMinusMat n +
            pauliX n * cMinusMat n * lastZ n) *
          pauliXMask n (fun i ↦ decide (r i = 1 ∨ r i = 3))) := by
  rw [tauWord_factor, tauZero_tensorPow_lcu hn, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; congr 1; abel_nf

/-- Counterexample showing that the unscaled formula in Eq. `tau_6` (missing the $\frac{1}{4}$
prefactor) does not equal $\bigotimes_{j=1}^n \tau_{r_j}$ (e.g., for $n = 1$, $r = 0$, the $(0,0)$
entry is $4 \ne 1$). -/
theorem tauWord_unscaled_ne :
    let r : Fin 1 → Fin 4 := fun _ ↦ 0
    tauWord 1 r ≠
      pauliXMask 1 (fun i ↦ decide (r i = 2 ∨ r i = 3)) *
        (pauliI 1 + lastZ 1 + pauliX 1 * cMinusMat 1 +
          pauliX 1 * cMinusMat 1 * lastZ 1) *
        pauliXMask 1 (fun i ↦ decide (r i = 1 ∨ r i = 3)) := by
  intro r h
  have h1 : tauWord 1 r =
      (1 / 4 : ℂ) •
        (pauliXMask 1 (fun i ↦ decide (r i = 2 ∨ r i = 3)) *
          (pauliI 1 + lastZ 1 + pauliX 1 * cMinusMat 1 +
            pauliX 1 * cMinusMat 1 * lastZ 1) *
          pauliXMask 1 (fun i ↦ decide (r i = 1 ∨ r i = 3))) :=
    tauWord_lcu (by decide) r
  have h00 := congrArg (fun M : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ ↦ M 0 0) (h1.symm.trans h)
  have htau : tauWord 1 r 0 0 = 1 := by
    rw [tauWord.eq_2, tauWord.eq_1, kronMat_apply]; simp [tauChoice, r]; rfl
  rw [Matrix.smul_apply, smul_eq_mul, ← h] at h00
  rw [htau] at h00
  norm_num at h00

/-- Difference identity $E_n = A_{n,3} - A_{n,1}$ (Eq. `E_n+1`). -/
theorem E_nr_eq {n : ℕ} (hn : 1 ≤ n) (a₀ a₁ : ℝ) :
    A_nr n a₀ a₁ - A_dir n =
      ((2 * a₀ * hNR n : ℝ) : ℂ) • tensorPow tauZero n -
        ((2 * a₁ * hNR n : ℝ) : ℂ) • tensorPow tauThree n +
        pauliX n * cMat n * lastX n := by
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hthree : ∀ a b : Fin (2 ^ n), tensorPow tauThree n a b =
      if a.1 + 1 = 2 ^ n ∧ b.1 + 1 = 2 ^ n then 1 else 0 := fun a b ↦ by
    rw [← gateX_mul_tauZero_mul_gateX, tensorPow_mul, tensorPow_mul, ← pauliX_def]
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
      · have ha := a.isLt; have hb := b.isLt
        have hri : a.1 + (Fin.rev a).1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
        have hrj : (Fin.rev b).1 + b.1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
        rw [pauliX_apply, ite_eq_left hri, one_mul, pauliX_apply, ite_eq_left hrj, mul_one,
          tensorPow_tauZero_apply, Fin.val_rev, Fin.val_rev]
        have hiff : (2 ^ n - (a.1 + 1) = 0 ∧ 2 ^ n - (b.1 + 1) = 0) ↔
            (a.1 + 1 = 2 ^ n ∧ b.1 + 1 = 2 ^ n) := by omega
        simp_rw [hiff]
      · intro k _ hk; have ha := a.isLt
        have hne : a.1 + k.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
        rw [pauliX_apply, ite_eq_right hne, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k _ hk; have hb := b.isLt
      have hne : k.1 + b.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
      rw [pauliX_apply, ite_eq_right hne, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hxcx : ∀ a b : Fin (2 ^ n), (pauliX n * cMat n * lastX n) a b =
      if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 + 1 = 2 ^ n ∧ b.1 + 2 = 2 ^ n) then 1 else 0 := fun a b ↦ by
    have ha := a.isLt; have hb := b.isLt
    have hxc : ∀ x y : Fin (2 ^ n), (pauliX n * cMat n) x y =
        if (x.1 + 1 = 2 ^ n ∧ y.1 + 1 = 2 ^ n) ∨ (x.1 = 0 ∧ y.1 = 0) then 1 else 0 := fun x y ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev x)]
      · have hx := x.isLt; have hy := y.isLt
        have hrx : x.1 + (Fin.rev x).1 + 1 = 2 ^ n := by rw [Fin.val_rev]; omega
        rw [pauliX_apply, ite_eq_left hrx, one_mul, cMat_apply, Fin.val_rev]
        have hiff : ((2 ^ n - (x.1 + 1) = 0 ∧ y.1 + 1 = 2 ^ n) ∨
            (2 ^ n - (x.1 + 1) + 1 = 2 ^ n ∧ y.1 = 0)) ↔
            ((x.1 + 1 = 2 ^ n ∧ y.1 + 1 = 2 ^ n) ∨ (x.1 = 0 ∧ y.1 = 0)) := by omega
        simp_rw [hiff]
      · intro k _ hk; have hx := x.isLt
        have hne : x.1 + k.1 + 1 ≠ 2 ^ n := fun h ↦ hk (Fin.ext (by rw [Fin.val_rev]; omega))
        rw [pauliX_apply, ite_eq_right hne, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [Matrix.mul_apply]
    simp_rw [hxc]
    have hn0 : n ≠ 0 := by omega
    by_cases ha0 : a.1 = 0
    · have hiffk : ∀ k : Fin (2 ^ n),
          ((a.1 + 1 = 2 ^ n ∧ k.1 + 1 = 2 ^ n) ∨ (a.1 = 0 ∧ k.1 = 0)) ↔
            k = ⟨0, by omega⟩ := fun k ↦ by
        rw [Fin.ext_iff]; dsimp; omega
      simp_rw [hiffk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [lastX_apply, ite_eq_right hn0]; dsimp only
      have hiff : (0 / 2 = b.1 / 2 ∧ 0 % 2 ≠ b.1 % 2) ↔ b.1 = 1 := by omega
      have h01_ne : ¬(0 + 1 = 2 ^ n) := by omega
      simp_rw [hiff]
      simp only [ha0, h01_ne, true_and, false_and, or_false]
    · by_cases hal : a.1 + 1 = 2 ^ n
      · have hiffk : ∀ k : Fin (2 ^ n),
            ((a.1 + 1 = 2 ^ n ∧ k.1 + 1 = 2 ^ n) ∨ (a.1 = 0 ∧ k.1 = 0)) ↔
              k = ⟨2 ^ n - 1, by omega⟩ := fun k ↦ by
          rw [Fin.ext_iff]; dsimp; omega
        simp_rw [hiffk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [lastX_apply, ite_eq_right hn0]; dsimp only
        set M := 2 ^ (n - 1)
        have heven : (2 ^ n : ℕ) = 2 * M := by
          cases n with
          | zero => omega
          | succ m => simp [M, Nat.pow_succ']
        have hM : 1 ≤ M := Nat.one_le_two_pow
        have hiff : ((2 ^ n - 1) / 2 = b.1 / 2 ∧ (2 ^ n - 1) % 2 ≠ b.1 % 2) ↔
            b.1 + 2 = 2 ^ n := by omega
        simp_rw [hiff]
        simp only [ha0, hal, false_and, true_and, false_or]
      · have hiffk : ∀ k : Fin (2 ^ n),
            ¬((a.1 + 1 = 2 ^ n ∧ k.1 + 1 = 2 ^ n) ∨ (a.1 = 0 ∧ k.1 = 0)) := fun k ↦ by omega
        simp_rw [hiffk, ite_false, zero_mul, Finset.sum_const_zero]
        simp only [ha0, hal, false_and, or_self, ite_false]
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, A_nr_apply, tensorPow_tauZero_apply, hthree, hxcx]
  have hi := i.isLt; have hj := j.isLt
  by_cases h00 : i.1 = 0 ∧ j.1 = 0
  · have h1 : ¬(i.1 + 1 = 2 ^ n ∧ j.1 + 1 = 2 ^ n) := by omega
    have h2 : ¬((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n)) := by omega
    have hij : i.1 = j.1 := by omega
    rw [ite_eq_left h00, ite_eq_left h00, ite_eq_right h1, ite_eq_right h2, A_dir_apply,
      Matrix.poissonTridiag_apply, ite_eq_left hij]
    push_cast; ring
  · rw [ite_eq_right h00, ite_eq_right h00]
    by_cases h01 : i.1 = 0 ∧ j.1 = 1
    · have h1 : ¬(i.1 + 1 = 2 ^ n ∧ j.1 + 1 = 2 ^ n) := by omega
      have h2 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n) := Or.inl h01
      have hij : i.1 ≠ j.1 := by omega
      have hor : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inl (by omega)
      rw [ite_eq_left h01, ite_eq_right h1, ite_eq_left h2, A_dir_apply,
        Matrix.poissonTridiag_apply, ite_eq_right hij, ite_eq_left hor]
      norm_num
    · rw [ite_eq_right h01]
      by_cases hl2 : i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n
      · have h1 : ¬(i.1 + 1 = 2 ^ n ∧ j.1 + 1 = 2 ^ n) := by omega
        have h2 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n) := Or.inr hl2
        have hij : i.1 ≠ j.1 := by omega
        have hor : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inr (by omega)
        rw [ite_eq_left hl2, ite_eq_right h1, ite_eq_left h2, A_dir_apply,
          Matrix.poissonTridiag_apply, ite_eq_right hij, ite_eq_left hor]
        norm_num
      · rw [ite_eq_right hl2]
        by_cases hl1 : i.1 + 1 = 2 ^ n ∧ j.1 + 1 = 2 ^ n
        · have h2 : ¬((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n)) :=
            not_or.mpr ⟨h01, hl2⟩
          have hij : i.1 = j.1 := by omega
          rw [ite_eq_left hl1, ite_eq_left hl1, ite_eq_right h2, A_dir_apply,
            Matrix.poissonTridiag_apply, ite_eq_left hij]
          push_cast; ring
        · have h2 : ¬((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n)) :=
            not_or.mpr ⟨h01, hl2⟩
          rw [ite_eq_right hl1, ite_eq_right hl1, ite_eq_right h2]
          ring

/-- Coefficients for the 10-term Neumann/Robin LCU (Eq. `NR_LCU`). -/
noncomputable def nrCoeff (n : ℕ) (a₀ a₁ : ℝ) : Fin 10 → ℝ
  | 0 => (-4 + (a₀ - a₁) * hNR n) / 2
  | 1 => 1 / 2
  | 2 => -1 / 2
  | 3 => (a₀ + a₁) * hNR n / 2
  | 4 => 1
  | 5 => 1
  | 6 => -1 / 2
  | 7 => (a₀ - a₁) * hNR n / 2
  | 8 => (a₀ + a₁) * hNR n / 2
  | 9 => 1 / 2

/-- Unitary operators for the 10-term Neumann/Robin LCU (Eq. `NR_LCU`). -/
def nrUnitary (n : ℕ) : Fin 10 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => pauliI n
  | 1 => lastX n
  | 2 => pauliX n
  | 3 => lastZ n
  | 4 => incMat n
  | 5 => decMat n
  | 6 => cMinusMat n
  | 7 => pauliX n * cMinusMat n
  | 8 => pauliX n * cMinusMat n * lastZ n
  | 9 => pauliX n * cMinusMat n * lastX n

theorem nrUnitary_def (n : ℕ) (l : Fin 10) :
    nrUnitary n l = match l with
      | 0 => pauliI n | 1 => lastX n | 2 => pauliX n | 3 => lastZ n
      | 4 => incMat n | 5 => decMat n | 6 => cMinusMat n
      | 7 => pauliX n * cMinusMat n | 8 => pauliX n * cMinusMat n * lastZ n
      | 9 => pauliX n * cMinusMat n * lastX n := by rfl

theorem nrUnitary_mem_unitaryGroup (n : ℕ) (l : Fin 10) :
    nrUnitary n l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  fin_cases l
  · exact pauliI_mem_unitaryGroup n
  · exact lastX_mem_unitaryGroup n
  · exact pauliX_mem_unitaryGroup n
  · exact lastZ_mem_unitaryGroup n
  · exact incMat_mem_unitaryGroup n
  · exact decMat_mem_unitaryGroup n
  · exact cMinusMat_mem_unitaryGroup n
  · exact mul_mem (pauliX_mem_unitaryGroup n) (cMinusMat_mem_unitaryGroup n)
  · exact mul_mem (mul_mem (pauliX_mem_unitaryGroup n) (cMinusMat_mem_unitaryGroup n))
      (lastZ_mem_unitaryGroup n)
  · exact mul_mem (mul_mem (pauliX_mem_unitaryGroup n) (cMinusMat_mem_unitaryGroup n))
      (lastX_mem_unitaryGroup n)

/-- Complete 10-term LCU decomposition of the 1D Neumann/Robin Laplacian $A_{n,3}$
(Eq. `NR_LCU`). -/
theorem A_nr_lcu {n : ℕ} (hn : 1 ≤ n) (a₀ a₁ : ℝ) :
    A_nr n a₀ a₁ = ∑ l : Fin 10, (nrCoeff n a₀ a₁ l : ℂ) • nrUnitary n l := by
  have hsub : A_nr n a₀ a₁ = A_dir n + (A_nr n a₀ a₁ - A_dir n) := by abel
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  have hxcx_eq : pauliX n * cMat n * lastX n =
      (1 / 2 : ℂ) • (pauliX n * cMinusMat n * lastX n) + (1 / 2 : ℂ) • lastX n := by
    rw [cMat_eq_half_cMinus_add_pauliX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, pauliX_mul_self, Matrix.one_mul]
  rw [hsub, E_nr_eq hn, hxcx_eq, A_dir_eq_A_per_sub hn, A_per_lcu, tauZero_tensorPow_lcu hn,
    tauThree_tensorPow_lcu hn, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, nrCoeff, nrUnitary]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Under pure Neumann boundary conditions ($a_0 = a_1 = 0$), three of the ten Neumann/Robin LCU
coefficients vanish, leaving seven nontrivial unitary terms (Remark following Theorem 4.2). -/
theorem nrCoeff_neumann_vanish (n : ℕ) :
    nrCoeff n 0 0 3 = 0 ∧ nrCoeff n 0 0 7 = 0 ∧ nrCoeff n 0 0 8 = 0 := by
  simp [nrCoeff]

/-! ### 3. Higher-Dimensional Mixed LCU and Appendix B Example (Section 5.4 & Appendix B) -/

/-- Number of 1D LCU terms per boundary-condition type (`0` Dirichlet: 5, `1` Periodic: 3,
`2` Neumann/Robin: 10). -/
def highDimNumTerms : Fin 3 → ℕ
  | 0 => 5 | 1 => 3 | 2 => 10

@[simp] theorem highDimNumTerms_zero : highDimNumTerms 0 = 5 := by rfl
@[simp] theorem highDimNumTerms_one : highDimNumTerms 1 = 3 := by rfl
@[simp] theorem highDimNumTerms_two : highDimNumTerms 2 = 10 := by rfl

/-- 1D normalized LCU coefficients $c_{\alpha, j}$. -/
noncomputable def dirCoeff : Fin 5 → ℝ
  | 0 => -2 | 1 => 1 | 2 => 1 | 3 => -1 / 2 | 4 => 1 / 2

theorem dirCoeff_def (j : Fin 5) :
    dirCoeff j = match j with
      | 0 => -2 | 1 => 1 | 2 => 1 | 3 => -1 / 2 | 4 => 1 / 2 := by rfl

/-- 1D normalized Dirichlet unitary factors $R_{1, j}$ (Eq. `DL3`). -/
def dirUnitary (n : ℕ) : Fin 5 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => pauliI n
  | 1 => incMat n
  | 2 => decMat n
  | 3 => pauliX n
  | 4 => firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n

theorem dirUnitary_def (n : ℕ) (j : Fin 5) :
    dirUnitary n j = match j with
      | 0 => pauliI n | 1 => incMat n | 2 => decMat n | 3 => pauliX n
      | 4 => firstX n * bMat n * firstX n * idKronCkz n * bMat n * firstX n := by rfl

theorem dirUnitary_mem_unitaryGroup (n : ℕ) (j : Fin 5) :
    dirUnitary n j ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  fin_cases j
  · exact pauliI_mem_unitaryGroup n
  · exact incMat_mem_unitaryGroup n
  · exact decMat_mem_unitaryGroup n
  · exact pauliX_mem_unitaryGroup n
  · exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (firstX_mem_unitaryGroup n)
      (bMat_mem_unitaryGroup n)) (firstX_mem_unitaryGroup n)) (idKronCkz_mem_unitaryGroup n))
      (bMat_mem_unitaryGroup n)) (firstX_mem_unitaryGroup n)

/-- 1D periodic LCU coefficients $c_{2, j}$. -/
noncomputable def perCoeff : Fin 3 → ℝ
  | 0 => -2 | 1 => 1 | 2 => 1

/-- 1D periodic unitary factors $R_{2, j}$ (Eq. `periodic_LCU`). -/
def perUnitary (n : ℕ) : Fin 3 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => pauliI n | 1 => incMat n | 2 => decMat n

theorem perUnitary_def (n : ℕ) (j : Fin 3) :
    perUnitary n j = match j with | 0 => pauliI n | 1 => incMat n | 2 => decMat n := by rfl

theorem perUnitary_mem_unitaryGroup (n : ℕ) (j : Fin 3) :
    perUnitary n j ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  fin_cases j
  · exact pauliI_mem_unitaryGroup n
  · exact incMat_mem_unitaryGroup n
  · exact decMat_mem_unitaryGroup n

/-- Higher-dimensional LCU coefficient $c^i_{\alpha_i, j} = c_{\alpha_i, j} / h_{\alpha_i}^2$
(Eq. `High_D_rel_low`). -/
noncomputable def highDimCoeff {d : ℕ} (n : Fin d → ℕ) (α : Fin d → Fin 3) (a₀ a₁ : Fin d → ℝ)
    (i : Fin d) : Fin (highDimNumTerms (α i)) → ℝ :=
  if h0 : α i = 0 then
    fun j ↦ dirCoeff ⟨j.1, by simpa [h0, highDimNumTerms] using j.isLt⟩ / hDir (n i) ^ 2
  else if h1 : α i = 1 then
    fun j ↦ perCoeff ⟨j.1, by simpa [h1, highDimNumTerms] using j.isLt⟩ / hPer (n i) ^ 2
  else
    fun j ↦
      nrCoeff (n i) (a₀ i) (a₁ i) ⟨j.1, by
        have h2 : α i = 2 := by omega
        simpa [h2, highDimNumTerms] using j.isLt⟩ /
        hNR (n i) ^ 2

/-- Higher-dimensional LCU unitary $R^i_{\alpha_i, j}$ (Eq. `High_D_rel_low`). -/
def highDimUnitary {d : ℕ} (n : Fin d → ℕ) (α : Fin d → Fin 3) (i : Fin d) :
    Fin (highDimNumTerms (α i)) →
      Matrix (Fin (2 ^ ∑ k, n k)) (Fin (2 ^ ∑ k, n k)) ℂ :=
  if h0 : α i = 0 then
    fun j ↦ kronEmbed d n i (dirUnitary (n i) ⟨j.1, by simpa [h0, highDimNumTerms] using j.isLt⟩)
  else if h1 : α i = 1 then
    fun j ↦ kronEmbed d n i (perUnitary (n i) ⟨j.1, by simpa [h1, highDimNumTerms] using j.isLt⟩)
  else
    fun j ↦ kronEmbed d n i (nrUnitary (n i) ⟨j.1, by
      have h2 : α i = 2 := by omega
      simpa [h2, highDimNumTerms] using j.isLt⟩)

theorem highDimUnitary_def {d : ℕ} (n : Fin d → ℕ) (α : Fin d → Fin 3) (i : Fin d) :
    highDimUnitary n α i =
      if h0 : α i = 0 then
        fun j ↦ kronEmbed d n i
          (dirUnitary (n i) ⟨j.1, by simpa [h0, highDimNumTerms] using j.isLt⟩)
      else if h1 : α i = 1 then
        fun j ↦ kronEmbed d n i
          (perUnitary (n i) ⟨j.1, by simpa [h1, highDimNumTerms] using j.isLt⟩)
      else
        fun j ↦ kronEmbed d n i (nrUnitary (n i) ⟨j.1, by
          have h2 : α i = 2 := by omega
          simpa [h2, highDimNumTerms] using j.isLt⟩) := by rfl

theorem highDimUnitary_mem_unitaryGroup {d : ℕ} (n : Fin d → ℕ) (α : Fin d → Fin 3)
    (i : Fin d) (j : Fin (highDimNumTerms (α i))) :
    highDimUnitary n α i j ∈ Matrix.unitaryGroup (Fin (2 ^ ∑ k, n k)) ℂ := by
  by_cases h0 : α i = 0
  · simp only [highDimUnitary, dite_eq_left h0]
    exact kronEmbed_mem_unitaryGroup (dirUnitary_mem_unitaryGroup _ _)
  · by_cases h1 : α i = 1
    · simp only [highDimUnitary, dite_eq_right h0, dite_eq_left h1]
      exact kronEmbed_mem_unitaryGroup (perUnitary_mem_unitaryGroup _ _)
    · simp only [highDimUnitary, dite_eq_right h0, dite_eq_right h1]
      exact kronEmbed_mem_unitaryGroup (nrUnitary_mem_unitaryGroup _ _)

/-- Higher-dimensional mixed LCU decomposition $L^d_{\mathbf{n}, \boldsymbol{\alpha}} =
\sum_{i=1}^d \sum_{j=1}^{L_{\alpha_i}} c^i_{\alpha_i, j} R^i_{\alpha_i, j}$
(Eq. `higher_dim_LCU`). -/
theorem L_highDim_lcu {d : ℕ} (n : Fin d → ℕ) (hn : ∀ i, 1 ≤ n i) (α : Fin d → Fin 3)
    (a₀ a₁ : Fin d → ℝ) :
    L_highDim d n α a₀ a₁ =
      ∑ i : Fin d, ∑ j : Fin (highDimNumTerms (α i)),
        (highDimCoeff n α a₀ a₁ i j : ℂ) • highDimUnitary n α i j := by
  rw [L_highDim_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : α i = 0
  · have h1d : laplacian1D (n i) (α i) (a₀ i) (a₁ i) =
        ∑ j : Fin (highDimNumTerms (α i)), (highDimCoeff n α a₀ a₁ i j : ℂ) •
          dirUnitary (n i) ⟨j.1, by simpa [h0, highDimNumTerms] using j.isLt⟩ := by
      have hcard : highDimNumTerms (α i) = 5 := by simp [h0, highDimNumTerms]
      have hrhs : (∑ j : Fin (highDimNumTerms (α i)), (highDimCoeff n α a₀ a₁ i j : ℂ) •
          dirUnitary (n i) ⟨j.1, by simpa [h0, highDimNumTerms] using j.isLt⟩) =
          ∑ j : Fin 5, ((dirCoeff j / hDir (n i) ^ 2 : ℝ) : ℂ) • dirUnitary (n i) j := by
        refine Fintype.sum_equiv (finCongr hcard) _ _ fun j ↦ ?_
        simp only [highDimCoeff, dite_eq_left h0, finCongr_apply]
        rfl
      rw [hrhs, laplacian1D_def]
      rw [h0]
      rw [L_dir_eq_smul_A_dir, A_dir_lcu (hn i), Fin.sum_univ_five]
      simp only [dirCoeff, dirUnitary]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [h1d, kronEmbed_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kronEmbed_smul]
    simp only [highDimUnitary, dite_eq_left h0]
  · by_cases h1 : α i = 1
    · have h1d : laplacian1D (n i) (α i) (a₀ i) (a₁ i) =
          ∑ j : Fin (highDimNumTerms (α i)), (highDimCoeff n α a₀ a₁ i j : ℂ) •
            perUnitary (n i) ⟨j.1, by simpa [h1, highDimNumTerms] using j.isLt⟩ := by
        have hcard : highDimNumTerms (α i) = 3 := by simp [h1, highDimNumTerms]
        have hrhs : (∑ j : Fin (highDimNumTerms (α i)), (highDimCoeff n α a₀ a₁ i j : ℂ) •
            perUnitary (n i) ⟨j.1, by simpa [h1, highDimNumTerms] using j.isLt⟩) =
            ∑ j : Fin 3, ((perCoeff j / hPer (n i) ^ 2 : ℝ) : ℂ) • perUnitary (n i) j := by
          refine Fintype.sum_equiv (finCongr hcard) _ _ fun j ↦ ?_
          simp only [highDimCoeff, dite_eq_right h0, dite_eq_left h1, finCongr_apply]
          rfl
        rw [hrhs, laplacian1D_def]
        rw [h1]
        rw [L_per_eq_smul_A_per, A_per_lcu, Fin.sum_univ_three]
        simp only [perCoeff, perUnitary]
        ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [h1d, kronEmbed_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [kronEmbed_smul]
      simp only [highDimUnitary, dite_eq_right h0, dite_eq_left h1]
    · have h2 : α i = 2 := by omega
      have h1d : laplacian1D (n i) (α i) (a₀ i) (a₁ i) =
          ∑ j : Fin (highDimNumTerms (α i)), (highDimCoeff n α a₀ a₁ i j : ℂ) •
            nrUnitary (n i) ⟨j.1, by simpa [h2, highDimNumTerms] using j.isLt⟩ := by
        have hcard : highDimNumTerms (α i) = 10 := by simp [h2, highDimNumTerms]
        have hrhs : (∑ j : Fin (highDimNumTerms (α i)), (highDimCoeff n α a₀ a₁ i j : ℂ) •
            nrUnitary (n i) ⟨j.1, by simpa [h2, highDimNumTerms] using j.isLt⟩) =
            ∑ j : Fin 10, ((nrCoeff (n i) (a₀ i) (a₁ i) j / hNR (n i) ^ 2 : ℝ) : ℂ) •
              nrUnitary (n i) j := by
          refine Fintype.sum_equiv (finCongr hcard) _ _ fun j ↦ ?_
          simp only [highDimCoeff, dite_eq_right h0, dite_eq_right h1, finCongr_apply]
          rfl
        rw [hrhs, laplacian1D_def]
        rw [h2]
        rw [L_nr_def, A_nr_lcu (hn i), Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]; congr 1; push_cast; ring
      rw [h1d, kronEmbed_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [kronEmbed_smul]
      simp only [highDimUnitary, dite_eq_right h0, dite_eq_right h1]

/-- Appendix B: explicit 2D mixed Dirichlet--Robin operator decomposition
$L^2_{\mathbf{n}, (1, 3)} =
  I^{\otimes n_2} \otimes L_{n_1, 1} + L_{n_2, 3} \otimes I^{\otimes n_1}$. -/
theorem L_highDim_twoDim_mixed (n : Fin 2 → ℕ) (a₀ a₁ : Fin 2 → ℝ) :
    L_highDim 2 n ![0, 2] a₀ a₁ =
      kronEmbed 2 n 0 (L_dir (n 0)) + kronEmbed 2 n 1 (L_nr (n 1) (a₀ 1) (a₁ 1)) := by
  rw [L_highDim_def]
  simp only [Fin.sum_univ_two, laplacian1D_def]
  rfl

end Papers.arxiv_2601_06370
