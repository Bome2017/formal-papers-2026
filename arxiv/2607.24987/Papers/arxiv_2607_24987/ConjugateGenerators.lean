module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Giovanni Natale, Christopher
   S. P. Wever, Philipp A. Hoehn, "An algebraically closed family of informational n-qubit
   purity invariants", arXiv:2607.24987 (v1), https://arxiv.org/abs/2607.24987. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24987.CliffordSymplectic

/-!
# Concrete Clifford Generators and Conjugate Generator Pairs

Formalizes the concrete Clifford generators $S_i, H_i, \Lambda X_{ij}, V_{ij}$, symplectic dual
bases, and simultaneous Clifford conjugation of disjoint maximal Abelian subgroups and generalized
purity-invariant data onto the canonical form for `arXiv:2607.24987v1`.

## Main declarations
- `phaseGate`, `hadamardGate`, `cnotGate`, `swapGate`: concrete Clifford unitary generators and
  their conjugation actions on `hermPauli` and `SympVec n`.
- `exists_symp_dual_basis`, `exists_clifford_conj_maxAbelian`: dual symplectic basis construction
  and simultaneous Clifford conjugation of disjoint maximal Abelian subgroups to `stdAZ n` and
  `stdAX n`.
- `canonicalPurityPair`, `canonicalPurityData`, `exists_clifford_conj_genPurityData`,
  `exists_clifford_conj_genPurityData_exact`: canonical purity-invariant data and Clifford
  conjugation of arbitrary generalized data onto the canonical generators (including exact `+1`
  matrix phases).

## Source correspondence
- `App-AbelianPauliGroup.tex:34-55` (Eqs. (6)–(8)): `phaseGate`, `hadamardGate`, `cnotGate`,
  `swapGate`.
- `\label{lm: conjugate pairs}` (`App-AbelianPauliGroup.tex:65-75`):
  `exists_clifford_conj_maxAbelian`.
- `\label{lm: conjugate generators}` (`ExplicitConstruction.tex:67-75`,
  `App-AbelianPauliGroup.tex:81-93`): `exists_clifford_conj_genPurityData`,
  `exists_clifford_conj_genPurityData_exact`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_24987

open _root_.Matrix

/-! ### 0. Internal algebraic and Pauli helpers -/

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hz : (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
    fin_cases a <;> fin_cases b <;> decide
  exact_mod_cast hz

private lemma coe_unitary_inv' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = U.1ᴴ := by
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  calc ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ)
      = ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (U.1 * U.1ᴴ) := by rw [hU, Matrix.mul_one]
    _ = ((U⁻¹ * U : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * U.1ᴴ := by
        rw [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = U.1ᴴ := by simp

private lemma complex_I_pow_mod_four' (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]

private lemma complex_I_pow_val_add' (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  rw [← pow_add, ZMod.val_add, complex_I_pow_mod_four']

private lemma unitary_conj_eq_of_mul_eq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (P Q : Matrix ι ι ℂ) (h : U.1 * P = Q * U.1) :
    U.1 * P * U.1ᴴ = Q := by
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  rw [h, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Coordinate form of `pauliXi i` as `(Pi.single i 1, 0)`. -/
theorem pauliXi_eq {n : ℕ} (i : Fin n) : pauliXi i = (Pi.single i 1, 0) :=
  hermPauli_injective (by
    rw [hermPauli_pauliXi, hermPauli_def, pauliHermOp_eq_smul_pauliOp]; simp)

/-- Coordinate form of `pauliZi i` as `(0, Pi.single i 1)`. -/
theorem pauliZi_eq {n : ℕ} (i : Fin n) : pauliZi i = (0, Pi.single i 1) :=
  hermPauli_injective (by
    rw [hermPauli_pauliZi, hermPauli_def, pauliHermOp_eq_smul_pauliOp]; simp)

private lemma hermPauli_zero_left {n : ℕ} (b : PauliVec n) :
    hermPauli (0, b) = pauliOp 0 b := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp]; simp

private lemma hermPauli_zero_right {n : ℕ} (a : PauliVec n) :
    hermPauli (a, 0) = pauliOp a 0 := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp]; simp

private lemma sympAction_of_conj_pauliOp {n : ℕ} (U : cliffordGroup n)
    (a b a' b' : PauliVec n) (r : ZMod 4)
    (hconj : U.1.1 * pauliOp a b * U.1.1ᴴ = (Complex.I ^ r.val) • pauliOp a' b') :
    sympAction U (a, b) = (a', b') := by
  obtain ⟨s, hs, hc⟩ := conj_hermPauli_eq_sign_smul U (a, b)
  set e₁ : ZMod 4 := ((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4)
  set w := sympAction U (a, b)
  set e₂ : ZMod 4 := ((∑ i : Fin n, (w.1 i * w.2 i).val : ℕ) : ZMod 4)
  have h1 : hermPauli (a, b) = (Complex.I ^ e₁.val) • pauliOp a b := by
    rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast, complex_I_pow_mod_four']
  have h2 : hermPauli w = (Complex.I ^ e₂.val) • pauliOp w.1 w.2 := by
    rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast, complex_I_pow_mod_four']
  have hs_pow : ∃ rs : ZMod 4, (s : ℂ) = Complex.I ^ rs.val := by
    rcases hs with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp [show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq]⟩
  obtain ⟨rs, hrs⟩ := hs_pow
  have hL : U.1.1 * hermPauli (a, b) * U.1.1ᴴ =
      (Complex.I ^ (e₁ + r).val) • pauliOp a' b' := by
    rw [h1, mul_smul_comm, smul_mul_assoc, hconj, smul_smul, complex_I_pow_val_add']
  have hR : U.1.1 * hermPauli (a, b) * U.1.1ᴴ =
      (Complex.I ^ (rs + e₂).val) • pauliOp w.1 w.2 := by
    rw [hc, hrs, h2, smul_smul, complex_I_pow_val_add']
  obtain ⟨_, ha, hb⟩ := pauliGroup_repr_unique (hR.symm.trans hL)
  exact Prod.ext ha hb

private lemma mem_cliffordGroup_of_conj_pauliOp {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ)
    (h : ∀ a b : PauliVec n, ∃ (r : ZMod 4) (a' b' : PauliVec n),
      U.1 * pauliOp a b * U.1ᴴ = (Complex.I ^ r.val) • pauliOp a' b') :
    U ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff_conj]
  intro P hP
  obtain ⟨r₀, a, b, hPmat⟩ := mem_pauliGroup_iff.mp hP
  obtain ⟨r₁, a', b', hconj⟩ := h a b
  rw [mem_pauliGroup_iff]
  refine ⟨r₀ + r₁, a', b', ?_⟩
  change ((U * P * U⁻¹ : unitaryGroup (PauliVec n) ℂ).1 : Matrix _ _ ℂ) = _
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_unitary_inv', hPmat, mul_smul_comm, smul_mul_assoc,
    hconj, smul_smul, complex_I_pow_val_add']

private lemma eq_sum_pauliXi {n : ℕ} {v : SympVec n} (hv : v ∈ stdAX n) :
    v = ∑ i : Fin n, v.1 i • pauliXi i := by
  rw [mem_stdAX_iff] at hv
  ext k
  · rw [Prod.fst_sum, Finset.sum_apply]
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, pauliXi_eq]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp
  · rw [Prod.snd_sum, Finset.sum_apply, hv]
    simp [pauliXi_eq]

private lemma eq_sum_pauliZi {n : ℕ} {v : SympVec n} (hv : v ∈ stdAZ n) :
    v = ∑ i : Fin n, v.2 i • pauliZi i := by
  rw [mem_stdAZ_iff] at hv
  ext k
  · rw [Prod.fst_sum, Finset.sum_apply, hv]
    simp [pauliZi_eq]
  · rw [Prod.snd_sum, Finset.sum_apply]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, pauliZi_eq]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp

/-! ### 1. Concrete Clifford generators (Eqs. (6)–(8), `App-AbelianPauliGroup.tex:34-55`) -/

/-- Single-qubit phase gate $S_i = \mathrm{diag}(1, i)$ on qubit `i` (Eq. (6)). -/
noncomputable def phaseGate {n : ℕ} (i : Fin n) : unitaryGroup (PauliVec n) ℂ :=
  ⟨Matrix.diagonal (fun x : PauliVec n ↦ if x i = 0 then (1 : ℂ) else Complex.I), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext y x
    rw [Matrix.mul_apply, Finset.sum_eq_single y
      (fun k _ hk ↦ by rw [Matrix.diagonal_apply_ne _ hk.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ y)).elim)]
    by_cases h : y = x
    · subst h
      rw [conjTranspose_apply, Matrix.diagonal_apply_eq, one_apply_eq]
      by_cases hx : y i = 0 <;> simp [hx]
    · rw [conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero, mul_zero,
        one_apply_ne h]⟩

theorem phaseGate_apply {n : ℕ} (i : Fin n) (y x : PauliVec n) :
    (phaseGate i).1 y x = if y = x then (if x i = 0 then (1 : ℂ) else Complex.I) else 0 := by
  change Matrix.diagonal (fun x : PauliVec n ↦ if x i = 0 then (1 : ℂ) else Complex.I) y x = _
  by_cases h : y = x
  · subst h; simp
  · simp [h]

private lemma phaseGate_conj_pauliOp {n : ℕ} (i : Fin n) (a b : PauliVec n) :
    (phaseGate i).1 * pauliOp a b * (phaseGate i).1ᴴ =
      (Complex.I ^ (a i).val) • pauliOp a (b + a i • Pi.single i 1) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x (fun k _ hk ↦ by
    rw [conjTranspose_apply, phaseGate_apply, ite_eq_right hk.symm, star_zero, mul_zero])
    (fun h ↦ (h (Finset.mem_univ x)).elim)]
  rw [Matrix.mul_apply, Finset.sum_eq_single y (fun k _ hk ↦ by
    rw [phaseGate_apply, ite_eq_right hk.symm, zero_mul])
    (fun h ↦ (h (Finset.mem_univ y)).elim)]
  simp only [conjTranspose_apply, phaseGate_apply, ↓reduceIte, Matrix.smul_apply, pauliOp_apply,
    smul_eq_mul]
  by_cases hyx : y = x + a
  · subst hyx
    have hsI : star (Complex.I : ℂ) = -Complex.I := by simp
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_cases' (a i) with ha0 | ha1 <;> rcases zmod2_cases' (x i) with hx0 | hx1
    · simp [ha0, hx0]
    · simp only [ha0, hx1, Pi.add_apply, add_zero, zero_smul, ZMod.val_zero, pow_zero, one_mul,
        one_ne_zero, ↓reduceIte, hsI]
      ring_nf; rw [Complex.I_sq]; ring
    · simp only [ha1, hx0, Pi.add_apply, zero_add, one_smul, hval1, mul_zero,
        pow_one, one_ne_zero, ↓reduceIte, star_one, mul_one, add_dotProduct, single_dotProduct]
      rw [neg_one_pow_zmod2_add, ZMod.val_zero, pow_zero]; ring
    · simp only [ha1, hx1, Pi.add_apply, show (1 : ZMod 2) + 1 = 0 by decide, one_smul, hval1,
        pow_one, one_ne_zero, ↓reduceIte, hsI, add_dotProduct, single_dotProduct, one_mul]
      rw [neg_one_pow_zmod2_add, hval1, pow_one]; ring
  · simp [hyx]

theorem phaseGate_mem_cliffordGroup {n : ℕ} (i : Fin n) : phaseGate i ∈ cliffordGroup n :=
  mem_cliffordGroup_of_conj_pauliOp (phaseGate i) fun a b ↦
    ⟨((a i).val : ZMod 4), a, b + a i • Pi.single i 1, by
      have hlt : (a i).val < 4 := lt_trans (ZMod.val_lt _) (by decide)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact phaseGate_conj_pauliOp i a b⟩

/-- Clifford group element for `phaseGate i`. -/
noncomputable def phaseGateElem {n : ℕ} (i : Fin n) : cliffordGroup n :=
  ⟨phaseGate i, phaseGate_mem_cliffordGroup i⟩

theorem sympAction_phaseGate {n : ℕ} (i : Fin n) (v : SympVec n) :
    sympAction (phaseGateElem i) v = (v.1, v.2 + v.1 i • Pi.single i 1) := by
  have hlt : (v.1 i).val < 4 := lt_trans (ZMod.val_lt _) (by decide)
  exact sympAction_of_conj_pauliOp (phaseGateElem i) v.1 v.2 v.1
    (v.2 + v.1 i • Pi.single i 1) ((v.1 i).val : ZMod 4)
    (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact phaseGate_conj_pauliOp i v.1 v.2)

theorem phaseGate_conj_pauliZi {n : ℕ} (i k : Fin n) :
    (phaseGate i).1 * hermPauli (pauliZi k) * (phaseGate i).1ᴴ = hermPauli (pauliZi k) := by
  rw [hermPauli_pauliZi, phaseGate_conj_pauliOp]; simp

theorem phaseGate_conj_pauliXi_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) :
    (phaseGate i).1 * hermPauli (pauliXi k) * (phaseGate i).1ᴴ = hermPauli (pauliXi k) := by
  rw [hermPauli_pauliXi, phaseGate_conj_pauliOp]; simp [Pi.single_eq_of_ne hki.symm]

theorem phaseGate_conj_pauliXi_self {n : ℕ} (i : Fin n) :
    (phaseGate i).1 * hermPauli (pauliXi i) * (phaseGate i).1ᴴ =
      hermPauli (pauliXi i + pauliZi i) := by
  rw [hermPauli_pauliXi, phaseGate_conj_pauliOp, hermPauli_def, pauliHermOp_eq_smul_pauliOp,
    pauliXi_eq, pauliZi_eq]
  simp only [Prod.mk_add_mk, Pi.single_eq_same, one_smul, add_zero, zero_add,
    show (1 : ZMod 2).val = 1 by rfl, pow_one]
  have hsum : (∑ j : Fin n,
      ((Pi.single i (1 : ZMod 2) : PauliVec n) j *
        (Pi.single i (1 : ZMod 2) : PauliVec n) j).val) = 1 := by
    rw [Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj]; simp)
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp; rfl
  rw [hsum, pow_one]

/-- Single-qubit Hadamard gate $H_i = \frac{1}{\sqrt{2}}\begin{pmatrix}1 & 1\\1 & -1\end{pmatrix}$
acting on qubit `i` and identity on all other qubits (Eq. (6)). -/
noncomputable def hadamardGate {n : ℕ} (i : Fin n) : unitaryGroup (PauliVec n) ℂ :=
  let M : Matrix (PauliVec n) (PauliVec n) ℂ :=
    Matrix.of fun y x ↦
      if ∀ k ≠ i, y k = x k then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (y i * x i).val else 0
  have hH : Mᴴ = M := by
    ext y x
    simp only [M, conjTranspose_apply, of_apply]
    split_ifs with h₁ h₂ h₂
    · have hst : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [star_inv₀]; congr 1; exact Complex.conj_ofReal _
      simp [hst, mul_comm (x i)]
    · exact absurd (fun k hk ↦ (h₁ k hk).symm) h₂
    · exact absurd (fun k hk ↦ (h₂ k hk).symm) h₁
    · simp
  have hU : M * Mᴴ = 1 := by
    rw [hH]; ext y x; rw [Matrix.mul_apply]
    by_cases hr : ∀ k ≠ i, y k = x k
    · set x₀ := Function.update x i 0
      set x₁ := Function.update x i 1
      have hne : x₀ ≠ x₁ := fun h ↦ by have := congrFun h i; simp [x₀, x₁] at this
      have hsub : ∀ k ∉ ({x₀, x₁} : Finset (PauliVec n)), M y k * M k x = 0 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hnot : ¬ ∀ j ≠ i, k j = x j := fun hall ↦ by
          rcases zmod2_cases' (k i) with hki | hki
          · apply hk.1; ext j; by_cases hj : j = i <;> simp [x₀, hj, hki, hall]
          · apply hk.2; ext j; by_cases hj : j = i <;> simp [x₁, hj, hki, hall]
        simp [M, hnot]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun k _ hk ↦ hsub k hk),
        Finset.sum_pair hne]
      have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
        have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num)
        rw [← mul_inv, hs, one_div]
      have hcond : ∀ c : ZMod 2, (∀ k ≠ i, y k = Function.update x i c k) ∧
          (∀ k ≠ i, Function.update x i c k = x k) := fun c ↦
        ⟨fun k hk ↦ by simp [hk, hr k hk], fun k hk ↦ by simp [hk]⟩
      dsimp only [M, x₀, x₁]
      rw [of_apply, of_apply, of_apply, of_apply,
        ite_eq_left (hcond 0).1, ite_eq_left (hcond 0).2,
        ite_eq_left (hcond 1).1, ite_eq_left (hcond 1).2]
      simp only [Function.update_self, mul_zero, zero_mul, ZMod.val_zero, pow_zero, mul_one,
        one_mul]
      by_cases hyx : y = x
      · subst hyx
        rw [one_apply_eq]
        rcases zmod2_cases' (y i) with hy | hy <;>
          simp only [hy, mul_one, ZMod.val_zero, pow_zero,
            show (1 : ZMod 2).val = 1 by rfl, pow_one] <;>
          linear_combination hsq2 * 2
      · rw [one_apply_ne hyx]
        have hyi_ne : y i ≠ x i := fun heq ↦ hyx (funext fun k ↦ by
          by_cases hk : k = i
          · exact hk ▸ heq
          · exact hr k hk)
        rcases zmod2_cases' (y i) with hy | hy <;> rcases zmod2_cases' (x i) with hx | hx
        · exact absurd (hy.trans hx.symm) hyi_ne
        · simp only [hy, hx, mul_one, ZMod.val_zero, pow_zero,
            show (1 : ZMod 2).val = 1 by rfl, pow_one]; ring
        · simp only [hy, hx, ZMod.val_zero, pow_zero,
            show (1 : ZMod 2).val = 1 by rfl, pow_one]; ring
        · exact absurd (hy.trans hx.symm) hyi_ne
    · have hyx : y ≠ x := fun h ↦ hr fun k _ ↦ congrFun h k
      rw [one_apply_ne hyx]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : ∀ j ≠ i, y j = k j
      · have h2 : ¬ ∀ j ≠ i, k j = x j := fun h2 ↦ hr fun j hj ↦ (h1 j hj).trans (h2 j hj)
        simp [M, h2]
      · simp [M, h1]
  ⟨M, mem_unitaryGroup_iff.mpr hU⟩

theorem hadamardGate_apply {n : ℕ} (i : Fin n) (y x : PauliVec n) :
    (hadamardGate i).1 y x =
      if ∀ k ≠ i, y k = x k then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (y i * x i).val else 0 := by
  rfl

private lemma hadamardGate_conj_pauliOp {n : ℕ} (i : Fin n) (a b : PauliVec n) :
    (hadamardGate i).1 * pauliOp a b * (hadamardGate i).1ᴴ =
      (-1 : ℂ) ^ (a i * b i).val •
        pauliOp (Function.update a i (b i)) (Function.update b i (a i)) := by
  set a' := Function.update a i (b i)
  set b' := Function.update b i (a i)
  apply unitary_conj_eq_of_mul_eq'
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + a)
    (fun k _ hk ↦ by simp [pauliOp_apply, hk]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (y + a')
    (fun k _ hk ↦ by
      have hne : y ≠ k + a' := fun h ↦ hk (by
        ext j; have := congrFun h j; simp [this, add_assoc, CharTwo.add_self_eq_zero])
      simp [pauliOp_apply, hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hy_eq : y = y + a' + a' := funext fun j ↦ by simp [add_assoc, CharTwo.add_self_eq_zero]
  simp only [pauliOp_apply, ↓reduceIte, ← hy_eq, hadamardGate_apply, smul_eq_mul]
  have hcond : (∀ k ≠ i, y k = (x + a) k) ↔ (∀ k ≠ i, (y + a') k = x k) := by
    constructor <;> intro h k hk
    · have := h k hk; simp only [Pi.add_apply, a', Function.update_of_ne hk] at this ⊢
      rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · have := h k hk; simp only [Pi.add_apply, a', Function.update_of_ne hk] at this ⊢
      rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  split_ifs with hc hc' hc'
  · have hexp : y i * (x + a) i + b ⬝ᵥ x =
        a i * b i + b' ⬝ᵥ (y + a') + (y + a') i * x i := by
      have hdot : b' ⬝ᵥ (y + a') = a i * (y i + b i) + ∑ k ∈ Finset.univ.erase i, b k * x k := by
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [a', b']
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki := (Finset.mem_erase.mp hk).1
          rw [show b' k = b k from Function.update_of_ne hki _ _, hc' k hki]
      have hbx : b ⬝ᵥ x = b i * x i + ∑ k ∈ Finset.univ.erase i, b k * x k := by
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [hdot, hbx]; simp only [Pi.add_apply, a', Function.update_self]
      have h2 : (2 : ZMod 2) = 0 := by decide
      ring_nf; simp [h2]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (y i * (x + a) i).val * (-1 : ℂ) ^ (b ⬝ᵥ x).val
        = (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (y i * (x + a) i + b ⬝ᵥ x).val := by
            rw [neg_one_pow_zmod2_add]; ring
      _ = (Real.sqrt 2 : ℂ)⁻¹ *
            (-1 : ℂ) ^ (a i * b i + b' ⬝ᵥ (y + a') + (y + a') i * x i).val := by rw [hexp]
      _ = (-1 : ℂ) ^ (a i * b i).val * ((-1 : ℂ) ^ (b' ⬝ᵥ (y + a')).val *
            ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((y + a') i * x i).val)) := by
            rw [neg_one_pow_zmod2_add, neg_one_pow_zmod2_add]; ring
  · exact absurd (hcond.mp hc) hc'
  · exact absurd (hcond.mpr hc') hc
  · simp

theorem hadamardGate_mem_cliffordGroup {n : ℕ} (i : Fin n) : hadamardGate i ∈ cliffordGroup n :=
  mem_cliffordGroup_of_conj_pauliOp (hadamardGate i) fun a b ↦ by
    refine ⟨if a i * b i = 0 then 0 else 2, Function.update a i (b i),
      Function.update b i (a i), ?_⟩
    rw [hadamardGate_conj_pauliOp]
    rcases zmod2_cases' (a i * b i) with h0 | h1
    · simp [h0]
    · simp [h1, show (1 : ZMod 2).val = 1 by rfl, show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq]

/-- Clifford group element for `hadamardGate i`. -/
noncomputable def hadamardGateElem {n : ℕ} (i : Fin n) : cliffordGroup n :=
  ⟨hadamardGate i, hadamardGate_mem_cliffordGroup i⟩

theorem sympAction_hadamardGate {n : ℕ} (i : Fin n) (v : SympVec n) :
    sympAction (hadamardGateElem i) v =
      (Function.update v.1 i (v.2 i), Function.update v.2 i (v.1 i)) := by
  refine sympAction_of_conj_pauliOp (hadamardGateElem i) v.1 v.2 _ _
    (if v.1 i * v.2 i = 0 then 0 else 2) ?_
  change (hadamardGate i).1 * pauliOp v.1 v.2 * (hadamardGate i).1ᴴ = _
  rw [hadamardGate_conj_pauliOp]
  rcases zmod2_cases' (v.1 i * v.2 i) with h0 | h1
  · simp [h0]
  · simp [h1, show (1 : ZMod 2).val = 1 by rfl, show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq]

theorem hadamardGate_conj_pauliXi_self {n : ℕ} (i : Fin n) :
    (hadamardGate i).1 * hermPauli (pauliXi i) * (hadamardGate i).1ᴴ = hermPauli (pauliZi i) := by
  rw [hermPauli_pauliXi, hermPauli_pauliZi, hadamardGate_conj_pauliOp]
  have hu1 : Function.update (Pi.single i (1 : ZMod 2) : PauliVec n) i 0 = 0 := by
    ext k; by_cases h : k = i <;> simp [h]
  have hu2 : Function.update (0 : PauliVec n) i 1 = (Pi.single i 1 : PauliVec n) := by
    ext k; by_cases h : k = i <;> simp [h]
  simp [hu1, hu2]

theorem hadamardGate_conj_pauliZi_self {n : ℕ} (i : Fin n) :
    (hadamardGate i).1 * hermPauli (pauliZi i) * (hadamardGate i).1ᴴ = hermPauli (pauliXi i) := by
  rw [hermPauli_pauliZi, hermPauli_pauliXi, hadamardGate_conj_pauliOp]
  have hu1 : Function.update (0 : PauliVec n) i 1 = (Pi.single i 1 : PauliVec n) := by
    ext k; by_cases h : k = i <;> simp [h]
  have hu2 : Function.update (Pi.single i (1 : ZMod 2) : PauliVec n) i 0 = 0 := by
    ext k; by_cases h : k = i <;> simp [h]
  simp [hu1, hu2]

theorem hadamardGate_conj_pauliXi_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) :
    (hadamardGate i).1 * hermPauli (pauliXi k) * (hadamardGate i).1ᴴ = hermPauli (pauliXi k) := by
  rw [hermPauli_pauliXi, hadamardGate_conj_pauliOp]
  have hu : Function.update (Pi.single k (1 : ZMod 2) : PauliVec n) i 0 =
      (Pi.single k 1 : PauliVec n) := by
    ext m; by_cases h : m = i <;> simp [h, hki.symm]
  simp [Pi.single_eq_of_ne hki.symm, hu]

theorem hadamardGate_conj_pauliZi_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) :
    (hadamardGate i).1 * hermPauli (pauliZi k) * (hadamardGate i).1ᴴ = hermPauli (pauliZi k) := by
  rw [hermPauli_pauliZi, hadamardGate_conj_pauliOp]
  have hu : Function.update (Pi.single k (1 : ZMod 2) : PauliVec n) i 0 =
      (Pi.single k 1 : PauliVec n) := by
    ext m; by_cases h : m = i <;> simp [h, hki.symm]
  simp [Pi.single_eq_of_ne hki.symm, hu]

private def cnotMap {n : ℕ} (i j : Fin n) (x : PauliVec n) : PauliVec n :=
  Function.update x j (x j + x i)

private lemma cnotMap_involutive {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : PauliVec n) :
    cnotMap i j (cnotMap i j x) = x := by
  ext k; by_cases hk : k = j
  · subst hk; simp [cnotMap, Function.update_of_ne hij, add_assoc, CharTwo.add_self_eq_zero]
  · simp [cnotMap, hk]

private lemma cnotMap_add {n : ℕ} (i j : Fin n) (x y : PauliVec n) :
    cnotMap i j (x + y) = cnotMap i j x + cnotMap i j y := by
  ext k; by_cases hk : k = j
  · subst hk; simp [cnotMap]; ring
  · simp [cnotMap, hk]

/-- Two-qubit CNOT gate $\Lambda X_{ij}$ with control `i` and target `j` (`i ≠ j`, Eq. (7)). -/
noncomputable def cnotGate {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    unitaryGroup (PauliVec n) ℂ :=
  let M : Matrix (PauliVec n) (PauliVec n) ℂ :=
    Matrix.of fun y x ↦ if y = cnotMap i j x then (1 : ℂ) else 0
  have hsym : ∀ y x, y = cnotMap i j x ↔ x = cnotMap i j y := fun y x ↦
    ⟨fun h ↦ by rw [h, cnotMap_involutive hij], fun h ↦ by rw [h, cnotMap_involutive hij]⟩
  have hH : Mᴴ = M := by
    ext y x; simp only [M, conjTranspose_apply, of_apply]
    split_ifs with h₁ h₂ h₂
    · simp
    · exact absurd ((hsym y x).mpr h₁) h₂
    · exact absurd ((hsym y x).mp h₂) h₁
    · simp
  have hU : M * Mᴴ = 1 := by
    rw [hH]; ext y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (cnotMap i j y)
      (fun k _ hk ↦ by
        have hne : y ≠ cnotMap i j k := fun h ↦ hk ((hsym y k).mp h)
        simp [M, hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [M, of_apply, cnotMap_involutive hij, ↓reduceIte, one_mul]
    by_cases h : y = x
    · subst h; simp
    · have hne : cnotMap i j y ≠ cnotMap i j x := fun heq ↦ h <| by
        have := congrArg (cnotMap i j) heq; simpa [cnotMap_involutive hij] using this
      simp [h, hne]
  ⟨M, mem_unitaryGroup_iff.mpr hU⟩

theorem cnotGate_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (y x : PauliVec n) :
    (cnotGate i j hij).1 y x =
      if y = Function.update x j (x j + x i) then (1 : ℂ) else 0 := by
  rfl

private lemma cnotGate_conj_pauliOp {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : PauliVec n) :
    (cnotGate i j hij).1 * pauliOp a b * (cnotGate i j hij).1ᴴ =
      pauliOp (cnotMap i j a) (cnotMap j i b) := by
  apply unitary_conj_eq_of_mul_eq'
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + a)
    (fun k _ hk ↦ by simp [pauliOp_apply, hk]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Matrix.mul_apply, Finset.sum_eq_single (cnotMap i j x)
    (fun k _ hk ↦ by
      have hne : k ≠ Function.update x j (x j + x i) := hk
      simp [cnotGate_apply, hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hcself : cnotMap i j x = Function.update x j (x j + x i) := rfl
  simp only [pauliOp_apply, cnotGate_apply, hcself, ↓reduceIte]
  have hcond : y = cnotMap i j (x + a) ↔ y = cnotMap i j x + cnotMap i j a := by
    rw [cnotMap_add]
  have hdot : b ⬝ᵥ x = cnotMap j i b ⬝ᵥ cnotMap i j x := by
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, b k * x k =
        ∑ k ∈ (Finset.univ.erase i).erase j, cnotMap j i b k * cnotMap i j x k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj := (Finset.mem_erase.mp hk).1
      have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [cnotMap, hki, hkj]
    rw [hrest]; simp only [cnotMap, Function.update_self, Function.update_of_ne hij,
      Function.update_of_ne hij.symm]
    have h2 : (2 : ZMod 2) = 0 := by decide
    ring_nf; simp [h2]
  change (if y = cnotMap i j (x + a) then (1 : ℂ) else 0) * (-1 : ℂ) ^ (b ⬝ᵥ x).val =
    (if y = cnotMap i j x + cnotMap i j a then (-1 : ℂ) ^ (cnotMap j i b ⬝ᵥ cnotMap i j x).val
      else 0) * 1
  split_ifs with h₁ h₂ h₂
  · rw [hdot]; simp
  · exact absurd (hcond.mp h₁) h₂
  · exact absurd (hcond.mpr h₂) h₁
  · simp

theorem cnotGate_mem_cliffordGroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    cnotGate i j hij ∈ cliffordGroup n :=
  mem_cliffordGroup_of_conj_pauliOp (cnotGate i j hij) fun a b ↦
    ⟨0, cnotMap i j a, cnotMap j i b, by simpa using cnotGate_conj_pauliOp i j hij a b⟩

/-- Clifford group element for `cnotGate i j hij`. -/
noncomputable def cnotGateElem {n : ℕ} (i j : Fin n) (hij : i ≠ j) : cliffordGroup n :=
  ⟨cnotGate i j hij, cnotGate_mem_cliffordGroup i j hij⟩

theorem sympAction_cnotGate {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : SympVec n) :
    sympAction (cnotGateElem i j hij) v =
      (Function.update v.1 j (v.1 j + v.1 i), Function.update v.2 i (v.2 i + v.2 j)) :=
  sympAction_of_conj_pauliOp (cnotGateElem i j hij) v.1 v.2 _ _ 0 (by
    change (cnotGate i j hij).1 * pauliOp v.1 v.2 * (cnotGate i j hij).1ᴴ = _
    simpa [cnotMap] using cnotGate_conj_pauliOp i j hij v.1 v.2)

theorem cnotGate_conj_pauliZi_ctrl {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (cnotGate i j hij).1 * hermPauli (pauliZi i) * (cnotGate i j hij).1ᴴ =
      hermPauli (pauliZi i) := by
  rw [hermPauli_pauliZi, cnotGate_conj_pauliOp]
  have h1 : cnotMap i j (0 : PauliVec n) = 0 := by ext k; by_cases h : k = j <;> simp [cnotMap, h]
  have h2 : cnotMap j i (Pi.single i (1 : ZMod 2) : PauliVec n) = Pi.single i 1 := by
    ext k; by_cases h : k = i <;> simp [cnotMap, h, hij.symm]
  rw [h1, h2]

theorem cnotGate_conj_pauliZi_targ {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (cnotGate i j hij).1 * hermPauli (pauliZi j) * (cnotGate i j hij).1ᴴ =
      hermPauli (pauliZi i + pauliZi j) := by
  rw [hermPauli_pauliZi, cnotGate_conj_pauliOp, pauliZi_eq, pauliZi_eq, Prod.mk_add_mk,
    add_zero, hermPauli_zero_left]
  have h1 : cnotMap i j (0 : PauliVec n) = 0 := by ext k; by_cases h : k = j <;> simp [cnotMap, h]
  have h2 : cnotMap j i (Pi.single j (1 : ZMod 2) : PauliVec n) =
      Pi.single i 1 + Pi.single j 1 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [cnotMap, hki, hkj, hij, hij.symm]
  rw [h1, h2]

theorem cnotGate_conj_pauliXi_ctrl {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (cnotGate i j hij).1 * hermPauli (pauliXi i) * (cnotGate i j hij).1ᴴ =
      hermPauli (pauliXi i + pauliXi j) := by
  rw [hermPauli_pauliXi, cnotGate_conj_pauliOp, pauliXi_eq, pauliXi_eq, Prod.mk_add_mk,
    add_zero, hermPauli_zero_right]
  have h1 : cnotMap i j (Pi.single i (1 : ZMod 2) : PauliVec n) =
      Pi.single i 1 + Pi.single j 1 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [cnotMap, hki, hkj, hij, hij.symm]
  have h2 : cnotMap j i (0 : PauliVec n) = 0 := by ext k; by_cases h : k = i <;> simp [cnotMap, h]
  rw [h1, h2]

theorem cnotGate_conj_pauliXi_targ {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (cnotGate i j hij).1 * hermPauli (pauliXi j) * (cnotGate i j hij).1ᴴ =
      hermPauli (pauliXi j) := by
  rw [hermPauli_pauliXi, cnotGate_conj_pauliOp]
  have h1 : cnotMap i j (Pi.single j (1 : ZMod 2) : PauliVec n) = Pi.single j 1 := by
    ext k; by_cases h : k = j <;> simp [cnotMap, h, hij]
  have h2 : cnotMap j i (0 : PauliVec n) = 0 := by ext k; by_cases h : k = i <;> simp [cnotMap, h]
  rw [h1, h2]

theorem cnotGate_conj_pauliXi_other {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (cnotGate i j hij).1 * hermPauli (pauliXi k) * (cnotGate i j hij).1ᴴ =
      hermPauli (pauliXi k) := by
  rw [hermPauli_pauliXi, cnotGate_conj_pauliOp]
  have h1 : cnotMap i j (Pi.single k (1 : ZMod 2) : PauliVec n) = Pi.single k 1 := by
    ext m; by_cases h : m = j <;> simp [cnotMap, h, hki.symm, hkj.symm]
  have h2 : cnotMap j i (0 : PauliVec n) = 0 := by ext m; by_cases h : m = i <;> simp [cnotMap, h]
  rw [h1, h2]

theorem cnotGate_conj_pauliZi_other {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (cnotGate i j hij).1 * hermPauli (pauliZi k) * (cnotGate i j hij).1ᴴ =
      hermPauli (pauliZi k) := by
  rw [hermPauli_pauliZi, cnotGate_conj_pauliOp]
  have h1 : cnotMap i j (0 : PauliVec n) = 0 := by ext m; by_cases h : m = j <;> simp [cnotMap, h]
  have h2 : cnotMap j i (Pi.single k (1 : ZMod 2) : PauliVec n) = Pi.single k 1 := by
    ext m; by_cases h : m = i <;> simp [cnotMap, h, hki.symm, hkj.symm]
  rw [h1, h2]

/-- Two-qubit SWAP gate $V_{ij} = \Lambda X_{ij} \Lambda X_{ji} \Lambda X_{ij}$ (Eq. (8)). -/
noncomputable def swapGate {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    unitaryGroup (PauliVec n) ℂ :=
  cnotGate i j hij * cnotGate j i hij.symm * cnotGate i j hij

theorem swapGate_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    swapGate i j hij = cnotGate i j hij * cnotGate j i hij.symm * cnotGate i j hij := by
  rfl

theorem swapGate_mem_cliffordGroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    swapGate i j hij ∈ cliffordGroup n :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (cnotGate_mem_cliffordGroup i j hij)
    (cnotGate_mem_cliffordGroup j i hij.symm)) (cnotGate_mem_cliffordGroup i j hij)

/-- Clifford group element for `swapGate i j hij`. -/
noncomputable def swapGateElem {n : ℕ} (i j : Fin n) (hij : i ≠ j) : cliffordGroup n :=
  ⟨swapGate i j hij, swapGate_mem_cliffordGroup i j hij⟩

private lemma cnotMap_triple {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : PauliVec n) :
    cnotMap i j (cnotMap j i (cnotMap i j x)) = x ∘ Equiv.swap i j := by
  have hadd2 : ∀ a b : ZMod 2, a + (b + a) = b := by decide
  have hadd3 : ∀ a b : ZMod 2, b + a + (a + (b + a)) = a := by decide
  ext k
  by_cases hki : k = i
  · subst hki
    simp only [cnotMap, Function.update_self, Function.update_of_ne hij, Function.comp_apply,
      Equiv.swap_apply_left]
    exact hadd2 (x k) (x j)
  · by_cases hkj : k = j
    · subst hkj
      simp only [cnotMap, Function.update_self, Function.update_of_ne hij,
        Function.update_of_ne hij.symm, Function.comp_apply, Equiv.swap_apply_right]
      exact hadd3 (x i) (x k)
    · simp [cnotMap, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma swapGate_conj_pauliOp {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : PauliVec n) :
    (swapGate i j hij).1 * pauliOp a b * (swapGate i j hij).1ᴴ =
      pauliOp (a ∘ Equiv.swap i j) (b ∘ Equiv.swap i j) := by
  rw [swapGate_def, Submonoid.coe_mul, Submonoid.coe_mul, conjTranspose_mul, conjTranspose_mul]
  calc (cnotGate i j hij).1 * (cnotGate j i hij.symm).1 * (cnotGate i j hij).1 * pauliOp a b *
          ((cnotGate i j hij).1ᴴ * ((cnotGate j i hij.symm).1ᴴ * (cnotGate i j hij).1ᴴ))
      = (cnotGate i j hij).1 * ((cnotGate j i hij.symm).1 *
          ((cnotGate i j hij).1 * pauliOp a b * (cnotGate i j hij).1ᴴ) *
            (cnotGate j i hij.symm).1ᴴ) * (cnotGate i j hij).1ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = pauliOp (cnotMap i j (cnotMap j i (cnotMap i j a)))
          (cnotMap j i (cnotMap i j (cnotMap j i b))) := by
          rw [cnotGate_conj_pauliOp, cnotGate_conj_pauliOp, cnotGate_conj_pauliOp]
    _ = pauliOp (a ∘ Equiv.swap i j) (b ∘ Equiv.swap i j) := by
          rw [cnotMap_triple hij, cnotMap_triple hij.symm, Equiv.swap_comm]

theorem sympAction_swapGate {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : SympVec n) :
    sympAction (swapGateElem i j hij) v = (v.1 ∘ Equiv.swap i j, v.2 ∘ Equiv.swap i j) :=
  sympAction_of_conj_pauliOp (swapGateElem i j hij) v.1 v.2 _ _ 0 (by
    change (swapGate i j hij).1 * pauliOp v.1 v.2 * (swapGate i j hij).1ᴴ = _
    simpa using swapGate_conj_pauliOp i j hij v.1 v.2)

theorem swapGate_conj_pauliZi {n : ℕ} (i j k : Fin n) (hij : i ≠ j) :
    (swapGate i j hij).1 * hermPauli (pauliZi k) * (swapGate i j hij).1ᴴ =
      hermPauli (pauliZi (Equiv.swap i j k)) := by
  rw [hermPauli_pauliZi, hermPauli_pauliZi, swapGate_conj_pauliOp]
  congr 1; ext m; simp [Pi.single_apply, Equiv.swap_apply_eq_iff]

theorem swapGate_conj_pauliXi {n : ℕ} (i j k : Fin n) (hij : i ≠ j) :
    (swapGate i j hij).1 * hermPauli (pauliXi k) * (swapGate i j hij).1ᴴ =
      hermPauli (pauliXi (Equiv.swap i j k)) := by
  rw [hermPauli_pauliXi, hermPauli_pauliXi, swapGate_conj_pauliOp]
  congr 1; ext m; simp [Pi.single_apply, Equiv.swap_apply_eq_iff]

/-! ### 2. Symplectic dual bases and Lemma 7 (`lm: conjugate pairs`) -/

/-- Existence of a symplectic dual basis `f` of `W₂` paired with any basis `e` of `W₁`
when `W₁, W₂` have equal dimension and `sympOmega` pairs `W₁` nondegenerately with `W₂`. -/
theorem exists_symp_dual_basis {n m : ℕ} (W₁ W₂ : Submodule (ZMod 2) (SympVec n))
    (h2 : Module.finrank (ZMod 2) W₂ = m)
    (hnd : ∀ y ∈ W₂, (∀ x ∈ W₁, sympOmega x y = 0) → y = 0)
    (e : Module.Basis (Fin m) (ZMod 2) W₁) :
    ∃ f : Module.Basis (Fin m) (ZMod 2) W₂,
      ∀ i j : Fin m, sympOmega (e i).1 (f j).1 = if i = j then 1 else 0 := by
  let Φ : W₂ →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun y i ↦ sympOmega (e i).1 y.1
      map_add' := fun _ _ ↦ funext fun _ ↦ sympOmega_add_right _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine Subtype.ext (hnd y.1 y.2 fun x hx ↦ ?_)
    have hx_eq : x = ∑ i : Fin m, (e.repr ⟨x, hx⟩ i) • (e i).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (e.sum_repr ⟨x, hx⟩).symm
    have hsum_left : ∀ (s : Finset (Fin m)) (F : Fin m → SympVec n),
        sympOmega (∑ i ∈ s, F i) y.1 = ∑ i ∈ s, sympOmega (F i) y.1 := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, sympOmega_add_left, ih, Finset.sum_insert ha]
    rw [hx_eq, hsum_left]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi : sympOmega (e i).1 y.1 = 0 := congrFun hy i
      simp [hi]
  have hfin : Module.finrank (ZMod 2) W₂ = Module.finrank (ZMod 2) (Fin m → ZMod 2) := by
    rw [h2, Module.finrank_pi, Fintype.card_fin]
  let eΦ : W₂ ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofBijective Φ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hfin).mp hinj⟩
  refine ⟨(Pi.basisFun (ZMod 2) (Fin m)).map eΦ.symm, fun i j ↦ ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact (congrFun (eΦ.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _)

private lemma sympOmega_sum_smul {n : ℕ} (g h : Fin n → SympVec n) (c d : PauliVec n) :
    sympOmega (∑ i, c i • g i) (∑ j, d j • h j) =
      ∑ i, ∑ j, c i * d j * sympOmega (g i) (h j) := by
  have hleft : ∀ (s : Finset (Fin n)) (v : SympVec n),
      sympOmega (∑ i ∈ s, c i • g i) v = ∑ i ∈ s, c i * sympOmega (g i) v := by
    intro s v
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, sympOmega_add_left, sympOmega_smul_left, ih, Finset.sum_insert ha]
  have hright : ∀ (u : SympVec n) (s : Finset (Fin n)),
      sympOmega u (∑ j ∈ s, d j • h j) = ∑ j ∈ s, d j * sympOmega u (h j) := by
    intro u s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, sympOmega_add_right, sympOmega_smul_right, ih, Finset.sum_insert ha]
  rw [hleft]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hright, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_clifford_of_symp_bases {n : ℕ} (e f : Fin n → SympVec n)
    (hee : ∀ i j, sympOmega (e i) (e j) = 0)
    (hff : ∀ i j, sympOmega (f i) (f j) = 0)
    (hef : ∀ i j, sympOmega (e i) (f j) = if i = j then 1 else 0) :
    ∃ U : cliffordGroup n,
      (∀ i, sympAction U (e i) = pauliZi i) ∧ (∀ i, sympAction U (f i) = pauliXi i) := by
  let S : SympVec n →ₗ[ZMod 2] SympVec n :=
    { toFun := fun v ↦ (∑ i : Fin n, v.1 i • f i) + (∑ i : Fin n, v.2 i • e i)
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, ← smul_add, RingHom.id_apply] }
  have hS_omega : ∀ u v : SympVec n, sympOmega (S u) (S v) = sympOmega u v := fun u v ↦ by
    change sympOmega ((∑ i, u.1 i • f i) + (∑ i, u.2 i • e i))
      ((∑ j, v.1 j • f j) + (∑ j, v.2 j • e j)) = sympOmega u v
    rw [sympOmega_add_left, sympOmega_add_right, sympOmega_add_right,
      sympOmega_sum_smul, sympOmega_sum_smul, sympOmega_sum_smul, sympOmega_sum_smul]
    have h1 : ∑ i, ∑ j, u.1 i * v.1 j * sympOmega (f i) (f j) = 0 := by simp [hff]
    have h4 : ∑ i, ∑ j, u.2 i * v.2 j * sympOmega (e i) (e j) = 0 := by simp [hee]
    have h2 : ∑ i, ∑ j, u.1 i * v.2 j * sympOmega (f i) (e j) = u.1 ⬝ᵥ v.2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [sympOmega_comm, hef j i, ite_eq_right hji, mul_zero])
          (fun h ↦ (h (Finset.mem_univ i)).elim), sympOmega_comm, hef i i, ite_eq_left rfl, mul_one]
    have h3 : ∑ i, ∑ j, u.2 i * v.1 j * sympOmega (e i) (f j) = u.2 ⬝ᵥ v.1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [hef i j, ite_eq_right hji.symm, mul_zero])
          (fun h ↦ (h (Finset.mem_univ i)).elim), hef i i, ite_eq_left rfl, mul_one]
    rw [h1, h2, h3, h4, zero_add, add_zero, sympOmega_def]
  have hS_inj : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun u hu ↦
    sympOmega_nondegenerate fun v ↦ by rw [← hS_omega u v, hu, sympOmega_zero_left]
  let eS : SympVec n ≃ₗ[ZMod 2] SympVec n :=
    LinearEquiv.ofBijective S ⟨hS_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hS_inj⟩
  obtain ⟨U, hU⟩ := exists_clifford_of_sympEquiv eS.symm fun u v ↦ by
    rw [← hS_omega (eS.symm u) (eS.symm v)]
    change sympOmega (eS (eS.symm u)) (eS (eS.symm v)) = _
    rw [eS.apply_symm_apply, eS.apply_symm_apply]
  have hS_Z : ∀ i, eS (pauliZi i) = e i := fun i ↦ by
    change (∑ j, (pauliZi i).1 j • f j) + (∑ j, (pauliZi i).2 j • e j) = e i
    simp [pauliZi_eq, Finset.sum_eq_single i]
  have hS_X : ∀ i, eS (pauliXi i) = f i := fun i ↦ by
    change (∑ j, (pauliXi i).1 j • f j) + (∑ j, (pauliXi i).2 j • e j) = f i
    simp [pauliXi_eq, Finset.sum_eq_single i]
  exact ⟨U, fun i ↦ by rw [hU, ← hS_Z i]; exact eS.symm_apply_apply _,
    fun i ↦ by rw [hU, ← hS_X i]; exact eS.symm_apply_apply _⟩

/-- Any two disjoint maximal Abelian subgroups `A, B` of `SympVec n` are simultaneously
Clifford-conjugate to `stdAZ n` and `stdAX n`, both at the symplectic subspace level and at the
Hermitian Pauli matrix conjugation level. -/
theorem exists_clifford_conj_maxAbelian {n : ℕ}
    (A B : Submodule (ZMod 2) (SympVec n))
    (hA : IsMaxAbelian A) (hB : IsMaxAbelian B) (hAB : A ⊓ B = ⊥) :
    ∃ U : cliffordGroup n,
      A.map (conjSympEquiv U).toLinearMap = stdAZ n ∧
      B.map (conjSympEquiv U).toLinearMap = stdAX n ∧
      (∀ v ∈ A, ∃ w ∈ stdAZ n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        U.1.1 * hermPauli v * U.1.1ᴴ = (s : ℂ) • hermPauli w) ∧
      (∀ w ∈ stdAZ n, ∃ v ∈ A, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        U.1.1 * hermPauli v * U.1.1ᴴ = (s : ℂ) • hermPauli w) ∧
      (∀ v ∈ B, ∃ w ∈ stdAX n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        U.1.1 * hermPauli v * U.1.1ᴴ = (s : ℂ) • hermPauli w) ∧
      (∀ w ∈ stdAX n, ∃ v ∈ B, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        U.1.1 * hermPauli v * U.1.1ᴴ = (s : ℂ) • hermPauli w) := by
  have hsup : A ⊔ B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hAB, finrank_bot, add_zero, hA.finrank, hB.finrank, ← two_mul, ← finrank_sympVec n] at hdim
    exact hdim
  have hnd : ∀ y ∈ B, (∀ x ∈ A, sympOmega x y = 0) → y = 0 := fun y hyB hAy ↦
    sympOmega_nondegenerate fun v ↦ by
      have hv : v ∈ A ⊔ B := by rw [hsup]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨x, hxA, z, hzB, rfl⟩
      rw [sympOmega_add_right, sympOmega_comm y x, hAy x hxA, zero_add, hB.abelian hyB hzB]
  let e : Module.Basis (Fin n) (ZMod 2) A := Module.finBasisOfFinrankEq (ZMod 2) A hA.finrank
  obtain ⟨f, hef⟩ := exists_symp_dual_basis A B hB.finrank hnd e
  obtain ⟨U, hUe, hUf⟩ := exists_clifford_of_symp_bases (fun i ↦ (e i).1) (fun i ↦ (f i).1)
    (fun i j ↦ hA.abelian (e i).2 (e j).2) (fun i j ↦ hB.abelian (f i).2 (f j).2) hef
  have hAmap : A.map (conjSympEquiv U).toLinearMap = stdAZ n := by
    apply le_antisymm
    · rintro w ⟨v, hvA, rfl⟩
      have hv_eq : v = ∑ i : Fin n, (e.repr ⟨v, hvA⟩ i) • (e i).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (e.sum_repr ⟨v, hvA⟩).symm
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      change conjSympEquiv U (e i).1 ∈ stdAZ n
      rw [conjSympEquiv_apply, hUe i, pauliZi_eq]; exact (mem_stdAZ_iff _).mpr rfl
    · intro w hw
      rw [eq_sum_pauliZi hw]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ⟨(e i).1, (e i).2, ?_⟩
      change conjSympEquiv U (e i).1 = pauliZi i
      rw [conjSympEquiv_apply, hUe i]
  have hBmap : B.map (conjSympEquiv U).toLinearMap = stdAX n := by
    apply le_antisymm
    · rintro w ⟨v, hvB, rfl⟩
      have hv_eq : v = ∑ i : Fin n, (f.repr ⟨v, hvB⟩ i) • (f i).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (f.sum_repr ⟨v, hvB⟩).symm
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      change conjSympEquiv U (f i).1 ∈ stdAX n
      rw [conjSympEquiv_apply, hUf i, pauliXi_eq]; exact (mem_stdAX_iff _).mpr rfl
    · intro w hw
      rw [eq_sum_pauliXi hw]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ⟨(f i).1, (f i).2, ?_⟩
      change conjSympEquiv U (f i).1 = pauliXi i
      rw [conjSympEquiv_apply, hUf i]
  refine ⟨U, hAmap, hBmap, ?_, ?_, ?_, ?_⟩
  · intro v hv; obtain ⟨s, hs, hconj⟩ := conj_hermPauli_eq_sign_smul U v
    exact ⟨sympAction U v, hAmap ▸ ⟨v, hv, conjSympEquiv_apply U v⟩, s, hs, hconj⟩
  · intro w hw; rw [← hAmap] at hw; rcases hw with ⟨v, hv, rfl⟩
    obtain ⟨s, hs, hconj⟩ := conj_hermPauli_eq_sign_smul U v
    exact ⟨v, hv, s, hs, by simpa using hconj⟩
  · intro v hv; obtain ⟨s, hs, hconj⟩ := conj_hermPauli_eq_sign_smul U v
    exact ⟨sympAction U v, hBmap ▸ ⟨v, hv, conjSympEquiv_apply U v⟩, s, hs, hconj⟩
  · intro w hw; rw [← hBmap] at hw; rcases hw with ⟨v, hv, rfl⟩
    obtain ⟨s, hs, hconj⟩ := conj_hermPauli_eq_sign_smul U v
    exact ⟨v, hv, s, hs, by simpa using hconj⟩

/-! ### 3. Canonical purity data and Lemma 1 (`lm: conjugate generators`) -/

/-- Canonical dual pair `(e_{n-1}, e_{n-1})` with `gXZ = X_n`, `gZX = Z_n`,
`tAX = ⟨X_1, ..., X_{n-1}⟩`, `tAZ = ⟨Z_1, ..., Z_{n-1}⟩`. -/
def canonicalPurityPair {n : ℕ} (hn : 1 ≤ n) : PurityPair n where
  u := Pi.single ⟨n - 1, by omega⟩ 1
  v := Pi.single ⟨n - 1, by omega⟩ 1
  huv := by simp

private def canXCoord {n : ℕ} (hn : 1 ≤ n) : SympVec n →ₗ[ZMod 2] ZMod 2 where
  toFun w := w.1 ⟨n - 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def canZCoord {n : ℕ} (hn : 1 ≤ n) : SympVec n →ₗ[ZMod 2] ZMod 2 where
  toFun w := w.2 ⟨n - 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `PurityData n` corresponding to `canonicalPurityPair hn`, with
`tAX = ⟨X_1, ..., X_{n-1}⟩`, `tAZ = ⟨Z_1, ..., Z_{n-1}⟩`, `gXZ = X_n`, `gZX = Z_n`. -/
def canonicalPurityData {n : ℕ} (hn : 1 ≤ n) : PurityData n where
  hn := hn
  tAX := LinearMap.ker (canXCoord hn) ⊓ stdAX n
  tAZ := LinearMap.ker (canZCoord hn) ⊓ stdAZ n
  htAX_le := inf_le_right
  htAZ_le := inf_le_right
  htAX_dim := by
    let last : Fin n := ⟨n - 1, by omega⟩
    have hlast : last.val = n - 1 := rfl
    let e : ↥(LinearMap.ker (canXCoord hn) ⊓ stdAX n) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2) :=
      { toFun := fun w i ↦ w.1.1 ⟨i.val, by omega⟩
        invFun := fun x ↦ ⟨(fun j ↦ if h : j.val < n - 1 then x ⟨j.val, h⟩ else 0, 0),
          by change (if h : last.val < n - 1 then x ⟨last.val, h⟩ else 0) = 0; simp [hlast],
          (mem_stdAX_iff _).mpr rfl⟩
        left_inv := fun w ↦ Subtype.ext <| Prod.ext (funext fun j ↦ by
          by_cases hj : j.val < n - 1
          · simp [hj]
          · have heq : j = last := Fin.ext (by have := j.isLt; omega)
            have hw0 : w.1.1 last = 0 := w.2.1
            simp [heq, hw0]) ((mem_stdAX_iff _).mp w.2.2).symm
        right_inv := fun x ↦ funext fun i ↦ by simp [i.isLt]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  htAZ_dim := by
    let last : Fin n := ⟨n - 1, by omega⟩
    have hlast : last.val = n - 1 := rfl
    let e : ↥(LinearMap.ker (canZCoord hn) ⊓ stdAZ n) ≃ₗ[ZMod 2] (Fin (n - 1) → ZMod 2) :=
      { toFun := fun w i ↦ w.1.2 ⟨i.val, by omega⟩
        invFun := fun z ↦ ⟨(0, fun j ↦ if h : j.val < n - 1 then z ⟨j.val, h⟩ else 0),
          by change (if h : last.val < n - 1 then z ⟨last.val, h⟩ else 0) = 0; simp [hlast],
          (mem_stdAZ_iff _).mpr rfl⟩
        left_inv := fun w ↦ Subtype.ext <| Prod.ext ((mem_stdAZ_iff _).mp w.2.2).symm
          (funext fun j ↦ by
            by_cases hj : j.val < n - 1
            · simp [hj]
            · have heq : j = last := Fin.ext (by have := j.isLt; omega)
              have hw0 : w.1.2 last = 0 := w.2.1
              simp [heq, hw0])
        right_inv := fun z ↦ funext fun i ↦ by simp [i.isLt]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  gXZ := pauliXi ⟨n - 1, by omega⟩
  gZX := pauliZi ⟨n - 1, by omega⟩
  hgXZ_mem := by rw [pauliXi_eq]; exact (mem_stdAX_iff _).mpr rfl
  hgZX_mem := by rw [pauliZi_eq]; exact (mem_stdAZ_iff _).mpr rfl
  hgXZ_not_mem := fun h ↦ by
    let last : Fin n := ⟨n - 1, by omega⟩
    have h0 : (pauliXi last).1 last = 0 := h.1
    rw [pauliXi_eq] at h0; simp at h0
  hgZX_not_mem := fun h ↦ by
    let last : Fin n := ⟨n - 1, by omega⟩
    have h0 : (pauliZi last).2 last = 0 := h.1
    rw [pauliZi_eq] at h0; simp at h0
  hgXZ_comm := fun z hz ↦ by
    have h1 := (mem_stdAZ_iff z).mp hz.2
    have h2 : z.2 ⟨n - 1, by omega⟩ = 0 := hz.1
    simp [sympOmega_def, pauliXi_eq, h1, h2]
  hgZX_comm := fun x hx ↦ by
    have h1 := (mem_stdAX_iff x).mp hx.2
    have h2 : x.1 ⟨n - 1, by omega⟩ = 0 := hx.1
    simp [sympOmega_def, pauliZi_eq, h1, h2]

@[simp]
theorem canonicalPurityData_gXZ {n : ℕ} (hn : 1 ≤ n) :
    (canonicalPurityData hn).gXZ = pauliXi ⟨n - 1, by omega⟩ := by rfl

@[simp]
theorem canonicalPurityData_gZX {n : ℕ} (hn : 1 ≤ n) :
    (canonicalPurityData hn).gZX = pauliZi ⟨n - 1, by omega⟩ := by rfl

theorem mem_canonicalPurityData_tAX_iff {n : ℕ} (hn : 1 ≤ n) (w : SympVec n) :
    w ∈ (canonicalPurityData hn).tAX ↔ w.2 = 0 ∧ w.1 ⟨n - 1, by omega⟩ = 0 := by
  change w.1 ⟨n - 1, by omega⟩ = 0 ∧ w ∈ stdAX n ↔ _
  rw [mem_stdAX_iff, and_comm]

theorem mem_canonicalPurityData_tAZ_iff {n : ℕ} (hn : 1 ≤ n) (w : SympVec n) :
    w ∈ (canonicalPurityData hn).tAZ ↔ w.1 = 0 ∧ w.2 ⟨n - 1, by omega⟩ = 0 := by
  change w.2 ⟨n - 1, by omega⟩ = 0 ∧ w ∈ stdAZ n ↔ _
  rw [mem_stdAZ_iff, and_comm]

theorem canonicalPurityData_phiZeroOne {n : ℕ} (hn : 1 ≤ n) (w : SympVec n) :
    (canonicalPurityData hn).toGen.phiZeroOne w =
      ((canonicalPurityPair hn).toData hn).toGen.phiZeroOne w := by
  rw [PurityPair.phiZeroOne_toData]
  let last : Fin n := ⟨n - 1, by omega⟩
  set c₁ := w.1 last
  set c₂ := w.2 last
  set c := (canonicalPurityData hn).toGen
  set ta : SympVec n := (w.1 - c₁ • Pi.single last 1, 0)
  set tb : SympVec n := (0, w.2 - c₂ • Pi.single last 1)
  have hta : ta ∈ c.tA := by
    rw [PurityData.toGen_tA]
    exact (mem_canonicalPurityData_tAX_iff hn ta).mpr ⟨rfl, by simp [ta, c₁, last]⟩
  have htb : tb ∈ c.tB := by
    rw [PurityData.toGen_tB]
    exact (mem_canonicalPurityData_tAZ_iff hn tb).mpr ⟨rfl, by simp [tb, c₂, last]⟩
  have hca_eq : c.a = pauliXi last := by rw [PurityData.toGen_a, canonicalPurityData_gXZ]
  have hcb_eq : c.b = pauliZi last := by rw [PurityData.toGen_b, canonicalPurityData_gZX]
  have hw : (c₁ • c.a + ta) + (c₂ • c.b + tb) = w := by
    ext k <;> simp [hca_eq, hcb_eq, pauliXi_eq, pauliZi_eq, ta, tb]
  conv_lhs => rw [← hw]
  rw [c.phiZeroOne_decomp hta htb]
  have hca : (c₁ • c.a + ta).1 = w.1 ∧ (c₁ • c.a + ta).2 = 0 := by
    constructor <;> simp [hca_eq, pauliXi_eq, ta]
  have hcb : (c₂ • c.b + tb).1 = 0 ∧ (c₂ • c.b + tb).2 = w.2 := by
    constructor <;> simp [hcb_eq, pauliZi_eq, tb]
  simp [sympOmega_def, hca.1, hca.2, hcb.1, hcb.2, canonicalPurityPair, c₁, c₂, last]

private lemma nondeg_tA_tB {n : ℕ} (d : GenPurityData n) :
    ∀ y ∈ d.tB, (∀ x ∈ d.tA, sympOmega x y = 0) → y = 0 := fun y hyB htAy ↦
  sympOmega_nondegenerate fun v ↦ by
    have hv : v ∈ d.A ⊔ d.B := by rw [d.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨x, hxA, z, hzB, rfl⟩
    rw [sympOmega_add_right, d.hB.abelian (d.htB_le hyB) hzB, add_zero, ← d.span_tA_a] at *
    rcases Submodule.mem_sup.mp hxA with ⟨ta, hta, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [sympOmega_add_right, sympOmega_comm y ta, htAy ta hta, zero_add,
      sympOmega_smul_right, sympOmega_comm y d.a, d.ha_comm y hyB, mul_zero]

/-- Any generalized purity-invariant datum `d : GenPurityData n` is Clifford-conjugate to
`canonicalPurityData d.hn`. -/
theorem exists_clifford_conj_genPurityData {n : ℕ} (d : GenPurityData n) :
    ∃ U : cliffordGroup n,
      d.A.map (conjSympEquiv U).toLinearMap = stdAZ n ∧
      d.B.map (conjSympEquiv U).toLinearMap = stdAX n ∧
      d.tA.map (conjSympEquiv U).toLinearMap = (canonicalPurityData d.hn).tAZ ∧
      sympAction U d.a = (canonicalPurityData d.hn).gZX ∧
      d.tB.map (conjSympEquiv U).toLinearMap = (canonicalPurityData d.hn).tAX ∧
      sympAction U d.b = (canonicalPurityData d.hn).gXZ ∧
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        U.1.1 * hermPauli d.a * U.1.1ᴴ = (s : ℂ) • hermPauli (canonicalPurityData d.hn).gZX) ∧
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        U.1.1 * hermPauli d.b * U.1.1ᴴ = (s : ℂ) • hermPauli (canonicalPurityData d.hn).gXZ) := by
  let last : Fin n := ⟨n - 1, by have := d.hn; omega⟩
  have hlast : last.val = n - 1 := rfl
  let e₀ : Module.Basis (Fin (n - 1)) (ZMod 2) d.tA :=
    Module.finBasisOfFinrankEq (ZMod 2) d.tA d.htA_dim
  obtain ⟨f₀, hef₀⟩ := exists_symp_dual_basis d.tA d.tB d.htB_dim (nondeg_tA_tB d) e₀
  let e : Fin n → SympVec n := fun i ↦ if h : i.val < n - 1 then (e₀ ⟨i.val, h⟩).1 else d.a
  let f : Fin n → SympVec n := fun i ↦ if h : i.val < n - 1 then (f₀ ⟨i.val, h⟩).1 else d.b
  have heA : ∀ i, e i ∈ d.A := fun i ↦ by
    dsimp only [e]; split_ifs with h
    · exact d.htA_le (e₀ ⟨i.val, h⟩).2
    · exact d.ha_mem
  have hfB : ∀ i, f i ∈ d.B := fun i ↦ by
    dsimp only [f]; split_ifs with h
    · exact d.htB_le (f₀ ⟨i.val, h⟩).2
    · exact d.hb_mem
  have hef : ∀ i j, sympOmega (e i) (f j) = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1 <;>
      simp only [e, f, hi, hj, ↓reduceDIte]
    · rw [hef₀]; by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin (n - 1)) ≠ ⟨j.val, hj⟩ := fun h ↦ by
          have := congrArg Fin.val h; exact hij (Fin.ext this)
        simp [hij, hne]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [ite_eq_right hij]; exact d.hb_comm _ (e₀ ⟨i.val, hi⟩).2
    · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      rw [ite_eq_right hij]; exact d.ha_comm _ (f₀ ⟨j.val, hj⟩).2
    · have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      rw [ite_eq_left hij]; exact d.omega_a_b
  obtain ⟨U, hUe, hUf⟩ := exists_clifford_of_symp_bases e f
    (fun i j ↦ d.hA.abelian (heA i) (heA j)) (fun i j ↦ d.hB.abelian (hfB i) (hfB j)) hef
  have hUa : sympAction U d.a = (canonicalPurityData d.hn).gZX := by
    simpa [e, last, hlast, lt_irrefl] using hUe last
  have hUb : sympAction U d.b = (canonicalPurityData d.hn).gXZ := by
    simpa [f, last, hlast, lt_irrefl] using hUf last
  let emb : Fin (n - 1) → Fin n := fun i ↦ ⟨i.val, by have := d.hn; omega⟩
  have hUe₀ : ∀ i : Fin (n - 1), sympAction U (e₀ i).1 = pauliZi (emb i) :=
    fun i ↦ by simpa [e, emb, i.isLt] using hUe (emb i)
  have hUf₀ : ∀ i : Fin (n - 1), sympAction U (f₀ i).1 = pauliXi (emb i) :=
    fun i ↦ by simpa [f, emb, i.isLt] using hUf (emb i)
  have htAmap : d.tA.map (conjSympEquiv U).toLinearMap = (canonicalPurityData d.hn).tAZ := by
    apply le_antisymm
    · rintro w ⟨v, hv, rfl⟩
      have hv_eq : v = ∑ i : Fin (n - 1), (e₀.repr ⟨v, hv⟩ i) • (e₀ i).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (e₀.sum_repr ⟨v, hv⟩).symm
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      change conjSympEquiv U (e₀ i).1 ∈ (canonicalPurityData d.hn).tAZ
      rw [conjSympEquiv_apply, hUe₀ i, mem_canonicalPurityData_tAZ_iff, pauliZi_eq]
      have hne : last ≠ emb i := fun h ↦ by
        have := congrArg Fin.val h; dsimp [last, emb] at this; have := i.isLt; omega
      exact ⟨rfl, by simp [last, Pi.single_eq_of_ne hne]⟩
    · intro w hw
      rw [mem_canonicalPurityData_tAZ_iff] at hw
      have hw_sum : w = ∑ i : Fin (n - 1), w.2 (emb i) • pauliZi (emb i) := by
        ext k
        · rw [Prod.fst_sum, Finset.sum_apply, hw.1]; simp [pauliZi_eq]
        · rw [Prod.snd_sum, Finset.sum_apply]
          simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, pauliZi_eq]
          by_cases hk : k.val < n - 1
          · rw [Finset.sum_eq_single ⟨k.val, hk⟩ (fun j _ hj ↦ by
              have hne : k ≠ emb j := fun h ↦ by
                have := congrArg Fin.val h; exact hj (Fin.ext this.symm)
              simp [Pi.single_eq_of_ne hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp [emb]
          · have hk_eq : k = last := Fin.ext (by have := k.isLt; omega)
            rw [hk_eq, hw.2]
            exact (Finset.sum_eq_zero fun j _ ↦ by
              have hne : last ≠ emb j := fun h ↦ by
                have := congrArg Fin.val h; dsimp [last, emb] at this; have := j.isLt; omega
              simp [Pi.single_eq_of_ne hne]).symm
      rw [hw_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ⟨(e₀ i).1, (e₀ i).2, ?_⟩
      change conjSympEquiv U (e₀ i).1 = _; rw [conjSympEquiv_apply]; exact hUe₀ i
  have htBmap : d.tB.map (conjSympEquiv U).toLinearMap = (canonicalPurityData d.hn).tAX := by
    apply le_antisymm
    · rintro w ⟨v, hv, rfl⟩
      have hv_eq : v = ∑ i : Fin (n - 1), (f₀.repr ⟨v, hv⟩ i) • (f₀ i).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (f₀.sum_repr ⟨v, hv⟩).symm
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      change conjSympEquiv U (f₀ i).1 ∈ (canonicalPurityData d.hn).tAX
      rw [conjSympEquiv_apply, hUf₀ i, mem_canonicalPurityData_tAX_iff, pauliXi_eq]
      have hne : last ≠ emb i := fun h ↦ by
        have := congrArg Fin.val h; dsimp [last, emb] at this; have := i.isLt; omega
      exact ⟨rfl, by simp [last, Pi.single_eq_of_ne hne]⟩
    · intro w hw
      rw [mem_canonicalPurityData_tAX_iff] at hw
      have hw_sum : w = ∑ i : Fin (n - 1), w.1 (emb i) • pauliXi (emb i) := by
        ext k
        · rw [Prod.fst_sum, Finset.sum_apply]
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, pauliXi_eq]
          by_cases hk : k.val < n - 1
          · rw [Finset.sum_eq_single ⟨k.val, hk⟩ (fun j _ hj ↦ by
              have hne : k ≠ emb j := fun h ↦ by
                have := congrArg Fin.val h; exact hj (Fin.ext this.symm)
              simp [Pi.single_eq_of_ne hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp [emb]
          · have hk_eq : k = last := Fin.ext (by have := k.isLt; omega)
            rw [hk_eq, hw.2]
            exact (Finset.sum_eq_zero fun j _ ↦ by
              have hne : last ≠ emb j := fun h ↦ by
                have := congrArg Fin.val h; dsimp [last, emb] at this; have := j.isLt; omega
              simp [Pi.single_eq_of_ne hne]).symm
        · rw [Prod.snd_sum, Finset.sum_apply, hw.1]; simp [pauliXi_eq]
      rw [hw_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ⟨(f₀ i).1, (f₀ i).2, ?_⟩
      change conjSympEquiv U (f₀ i).1 = _; rw [conjSympEquiv_apply]; exact hUf₀ i
  have hAmap : d.A.map (conjSympEquiv U).toLinearMap = stdAZ n := by
    rw [← d.span_tA_a, Submodule.map_sup, htAmap, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, conjSympEquiv_apply, hUa, ← PurityData.toGen_tB, ← PurityData.toGen_b,
      ← PurityData.toGen_B (canonicalPurityData d.hn)]
    exact (canonicalPurityData d.hn).toGen.span_tB_b
  have hBmap : d.B.map (conjSympEquiv U).toLinearMap = stdAX n := by
    rw [← d.span_tB_b, Submodule.map_sup, htBmap, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, conjSympEquiv_apply, hUb, ← PurityData.toGen_tA, ← PurityData.toGen_a,
      ← PurityData.toGen_A (canonicalPurityData d.hn)]
    exact (canonicalPurityData d.hn).toGen.span_tA_a
  obtain ⟨sa, hsa, hca⟩ := conj_hermPauli_eq_sign_smul U d.a
  obtain ⟨sb, hsb, hcb⟩ := conj_hermPauli_eq_sign_smul U d.b
  exact ⟨U, hAmap, hBmap, htAmap, hUa, htBmap, hUb,
    ⟨sa, hsa, hUa ▸ hca⟩, ⟨sb, hsb, hUb ▸ hcb⟩⟩

/-- Exact matrix-sign refinement of `exists_clifford_conj_genPurityData`: multiplying on the left
by a suitable Pauli operator on qubit `n` achieves exact matrix conjugation
`U * hermPauli d.a * Uᴴ = hermPauli Z_n` and `U * hermPauli d.b * Uᴴ = hermPauli X_n` with `+1`
signs alongside the subgroup conjugation identities. -/
theorem exists_clifford_conj_genPurityData_exact {n : ℕ} (d : GenPurityData n) :
    ∃ U : cliffordGroup n,
      d.A.map (conjSympEquiv U).toLinearMap = stdAZ n ∧
      d.B.map (conjSympEquiv U).toLinearMap = stdAX n ∧
      d.tA.map (conjSympEquiv U).toLinearMap = (canonicalPurityData d.hn).tAZ ∧
      sympAction U d.a = (canonicalPurityData d.hn).gZX ∧
      d.tB.map (conjSympEquiv U).toLinearMap = (canonicalPurityData d.hn).tAX ∧
      sympAction U d.b = (canonicalPurityData d.hn).gXZ ∧
      U.1.1 * hermPauli d.a * U.1.1ᴴ = hermPauli (canonicalPurityData d.hn).gZX ∧
      U.1.1 * hermPauli d.b * U.1.1ᴴ = hermPauli (canonicalPurityData d.hn).gXZ := by
  obtain ⟨U₀, hA, hB, htA, hUa, htB, hUb, ⟨sa, hsa, hca⟩, ⟨sb, hsb, hcb⟩⟩ :=
    exists_clifford_conj_genPurityData d
  let last : Fin n := ⟨n - 1, by have := d.hn; omega⟩
  let v : SympVec n :=
    (if sa = 1 then 0 else pauliXi last) + (if sb = 1 then 0 else pauliZi last)
  let Pv : cliffordGroup n :=
    ⟨hermPauliUnitary v, pauliGroup_le_cliffordGroup n (hermPauliUnitary_mem_pauliGroup v)⟩
  have hPv_phase : Pv ∈ phasePauliSubgroup n :=
    (mem_phasePauliSubgroup_iff_hermPauli Pv).mpr ⟨1, v, norm_one, by simp [Pv]⟩
  have hPv_act : ∀ w : SympVec n, sympAction Pv w = w := fun w ↦ by
    have hker : cliffordToSympHom n Pv = 1 :=
      MonoidHom.mem_ker.mp ((ker_cliffordToSympHom n).symm ▸ hPv_phase)
    have hm := congrArg (fun S : Matrix.symplecticGroup (Fin n) (ZMod 2) ↦
      S.1.mulVec (sympToSumLinearEquiv n w)) hker
    rw [cliffordToSympHom_mulVec] at hm
    exact (sympToSumLinearEquiv n).injective (by simpa using hm)
  let U : cliffordGroup n := Pv * U₀
  have hU_act : sympAction U = sympAction U₀ := funext fun w ↦ by
    rw [sympAction_mul, hPv_act]
  have hU_equiv : (conjSympEquiv U).toLinearMap = (conjSympEquiv U₀).toLinearMap :=
    LinearMap.ext fun w ↦ by simp only [LinearEquiv.coe_coe, conjSympEquiv_apply, hU_act]
  have hPv_conj : ∀ w : SympVec n,
      (hermPauli v) * hermPauli w * (hermPauli v)ᴴ =
        (-1 : ℂ) ^ (sympOmega v w).val • hermPauli w := fun w ↦ by
    rw [(hermPauli_isHermitian v).eq, hermPauli_mul_comm v w, smul_mul_assoc, Matrix.mul_assoc,
      hermPauli_mul_self, Matrix.mul_one]
  have hU_mat : U.1.1 = hermPauli v * U₀.1.1 := by
    change (Pv.1 * U₀.1).1 = _; rw [Submonoid.coe_mul, coe_hermPauliUnitary]
  have hω_XZ : sympOmega (pauliXi last) (pauliZi last) = 1 := by
    simp [sympOmega_def, pauliXi_eq, pauliZi_eq]
  have hω_ZX : sympOmega (pauliZi last) (pauliXi last) = 1 := by
    rw [sympOmega_comm]; exact hω_XZ
  refine ⟨U, hU_equiv ▸ hA, hU_equiv ▸ hB, hU_equiv ▸ htA, by rw [hU_act, hUa],
    hU_equiv ▸ htB, by rw [hU_act, hUb], ?_, ?_⟩
  · calc U.1.1 * hermPauli d.a * U.1.1ᴴ
        = hermPauli v * (U₀.1.1 * hermPauli d.a * U₀.1.1ᴴ) * (hermPauli v)ᴴ := by
            rw [hU_mat, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (sa : ℂ) • (hermPauli v * hermPauli (pauliZi last) * (hermPauli v)ᴴ) := by
            rw [hca, canonicalPurityData_gZX, mul_smul_comm, smul_mul_assoc]
      _ = ((sa : ℂ) * (-1 : ℂ) ^ (sympOmega v (pauliZi last)).val) • hermPauli (pauliZi last) := by
            rw [hPv_conj, smul_smul]
      _ = hermPauli (canonicalPurityData d.hn).gZX := by
            rw [canonicalPurityData_gZX]
            rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;>
              simp [v, hω_XZ, last, show (1 : ZMod 2).val = 1 by rfl]
  · calc U.1.1 * hermPauli d.b * U.1.1ᴴ
        = hermPauli v * (U₀.1.1 * hermPauli d.b * U₀.1.1ᴴ) * (hermPauli v)ᴴ := by
            rw [hU_mat, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (sb : ℂ) • (hermPauli v * hermPauli (pauliXi last) * (hermPauli v)ᴴ) := by
            rw [hcb, canonicalPurityData_gXZ, mul_smul_comm, smul_mul_assoc]
      _ = ((sb : ℂ) * (-1 : ℂ) ^ (sympOmega v (pauliXi last)).val) • hermPauli (pauliXi last) := by
            rw [hPv_conj, smul_smul]
      _ = hermPauli (canonicalPurityData d.hn).gXZ := by
            rw [canonicalPurityData_gXZ]
            rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;>
              simp [v, hω_ZX, last, show (1 : ZMod 2).val = 1 by rfl]

end Papers.arxiv_2607_24987
