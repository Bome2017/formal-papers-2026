module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Giovanni Natale, Christopher
   S. P. Wever, Philipp A. Höhn, "An algebraically closed family of informational n-qubit
   purity invariants", arXiv:2607.24987 (v1), https://arxiv.org/abs/2607.24987. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24987.PuritySet
public import PaperLib.LinearAlgebra.SymplecticGroup.TransvectionGen

/-!
# Clifford Group and Symplectic Automorphism Isomorphism

Formalizes the $n$-qubit Clifford group $\mathrm{Cl}_n$, the phase-Pauli normal subgroup
$U(1)\mathcal{P}_n$, the induced symplectic action on $\mathbb{Z}_2^{2n}$, and the quotient group
isomorphism $\mathrm{Cl}_n / (U(1)\mathcal{P}_n) \cong \mathrm{Sp}(2n, \mathbb{Z}_2)$ for
`arXiv:2607.24987v1`.

## Main declarations
- `cliffordGroup`, `phasePauliSubgroup`: $n$-qubit Clifford group and its phase-Pauli normal
  subgroup $U(1)\mathcal{P}_n$.
- `sympAction`, `conjSympEquiv`, `cliffordToSympHom`: symplectic action of Clifford conjugation on
  `SympVec n` and group homomorphism to `Matrix.symplecticGroup (Fin n) (ZMod 2)`.
- `ker_cliffordToSympHom`, `cliffordToSympHom_surjective`, `cliffordQuotEquivSymp`: exactness at
  `phasePauliSubgroup n`, surjectivity via symplectic transvections, and quotient isomorphism.

## Source correspondence
- `App-AbelianPauliGroup.tex:33-57`: `cliffordGroup`, `phasePauliSubgroup`, `sympAction`.
- Theorem 3 (`App-AbelianPauliGroup.tex:59-61`):
  `cliffordQuotEquivSymp`, `exists_clifford_of_sympEquiv`.
-/

public section

namespace Papers.arxiv_2607_24987

open _root_.Matrix

/-! ### 0. Internal algebraic and matrix helpers -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma complex_I_pow_mod_four (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]

private lemma complex_I_pow_val_add (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  rw [← pow_add, ZMod.val_add, complex_I_pow_mod_four]

private lemma coe_unitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = U.1ᴴ := by
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  calc ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ)
      = ((U⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (U.1 * U.1ᴴ) := by rw [hU, Matrix.mul_one]
    _ = ((U⁻¹ * U : unitaryGroup ι ℂ) : Matrix ι ι ℂ) * U.1ᴴ := by
        rw [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = U.1ᴴ := by simp

private lemma unitary_conj_eq_of_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (P Q : Matrix ι ι ℂ) (h : U.1 * P = Q * U.1) :
    U.1 * P * U.1ᴴ = Q := by
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  rw [h, Matrix.mul_assoc, hU, Matrix.mul_one]

private lemma complex_norm_eq_one_iff_mul_star (z : ℂ) : ‖z‖ = 1 ↔ z * star z = 1 := by
  have hs : star z = starRingEnd ℂ z := rfl
  rw [hs, Complex.mul_conj]
  refine ⟨fun h ↦ by rw [Complex.normSq_eq_norm_sq, h]; norm_num, fun h ↦ ?_⟩
  have h1 : Complex.normSq z = 1 := by exact_mod_cast h
  rw [Complex.normSq_eq_norm_sq] at h1; nlinarith [norm_nonneg z]

private lemma hermPauli_eq_I_pow_smul_pauliOp {n : ℕ} (v : SympVec n) :
    ∃ e : ZMod 4, hermPauli v = (Complex.I ^ e.val) • pauliOp v.1 v.2 := by
  refine ⟨((∑ i : Fin n, (v.1 i * v.2 i).val : ℕ) : ZMod 4), ?_⟩
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast, complex_I_pow_mod_four]

private lemma pauliOp_eq_I_pow_smul_hermPauli {n : ℕ} (v : SympVec n) :
    ∃ e : ZMod 4, pauliOp v.1 v.2 = (Complex.I ^ e.val) • hermPauli v := by
  obtain ⟨k, hk⟩ := hermPauli_eq_I_pow_smul_pauliOp v
  exact ⟨-k, by
    rw [hk, smul_smul, complex_I_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero, one_smul]⟩

private lemma star_complex_I_pow_eq_self_cases (k : ZMod 4)
    (h : star (Complex.I ^ k.val) = Complex.I ^ k.val) :
    Complex.I ^ k.val = 1 ∨ Complex.I ^ k.val = -1 := by
  have hs : star Complex.I = -Complex.I := by simp [RCLike.star_def]
  rcases zmod4_cases k with rfl | rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exfalso; rw [show (1 : ZMod 4).val = 1 by rfl, pow_one, hs] at h
    exact absurd (congrArg Complex.im h) (by norm_num)
  · exact Or.inr (by rw [show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq])
  · exfalso; rw [show (3 : ZMod 4).val = 3 by rfl, pow_succ, Complex.I_sq, star_mul, hs] at h
    have h4 : (-1 : ℂ) * (-Complex.I) = (-1 : ℂ) * Complex.I := by simpa using h
    exact absurd (congrArg Complex.im h4) (by norm_num)

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hsq, one_div]

private lemma star_inv_sqrt_two : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [star_inv₀]; congr 1; exact Complex.conj_ofReal _

private lemma mulVec_single_one_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι R) (i j : ι) : (M.mulVec (Pi.single j 1)) i = M i j := by
  rw [Matrix.mulVec, dotProduct_single, mul_one]

private lemma zmod2_vec_eq_add_iff {n : ℕ} (y k a : PauliVec n) : y = k + a ↔ k = y + a := by
  constructor <;> rintro rfl <;> ext i <;> simp [add_assoc, CharTwo.add_self_eq_zero]

private lemma mul_pauliZ_apply {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ)
    (i : Fin n) (y x : PauliVec n) :
    (M * pauliOp 0 (Pi.single i 1)) y x = M y x * (-1 : ℂ) ^ (x i).val := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x (fun k _ hk ↦ by simp [pauliOp_apply, hk])
    (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
  simp [pauliOp_apply]

private lemma pauliZ_mul_apply {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ)
    (i : Fin n) (y x : PauliVec n) :
    (pauliOp 0 (Pi.single i 1) * M) y x = (-1 : ℂ) ^ (y i).val * M y x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y (fun k _ hk ↦ by simp [pauliOp_apply, hk.symm])
    (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
  simp [pauliOp_apply]

private lemma mul_pauliX_apply {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ)
    (a y x : PauliVec n) : (M * pauliOp a 0) y x = M y (x + a) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + a) (fun k _ hk ↦ by simp [pauliOp_apply, hk])
    (fun hx ↦ (hx (Finset.mem_univ _)).elim)]
  simp [pauliOp_apply]

private lemma pauliX_mul_apply {n : ℕ} (M : Matrix (PauliVec n) (PauliVec n) ℂ)
    (a y x : PauliVec n) : (pauliOp a 0 * M) y x = M (y + a) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + a)
    (fun k _ hk ↦ by simp [pauliOp_apply, zmod2_vec_eq_add_iff, hk])
    (fun hy ↦ (hy (Finset.mem_univ _)).elim)]
  simp [pauliOp_apply, zmod2_vec_eq_add_iff]

/-! ### 1. The Clifford group and `thm: Pauli automorphism group` -/

/-- Single-qubit Pauli $X_i$ vector `(Pi.single i 1, 0)` in `SympVec n`. -/
def pauliXi {n : ℕ} (i : Fin n) : SympVec n := (Pi.single i 1, 0)

/-- Single-qubit Pauli $Z_i$ vector `(0, Pi.single i 1)` in `SympVec n`. -/
def pauliZi {n : ℕ} (i : Fin n) : SympVec n := (0, Pi.single i 1)

@[simp]
theorem hermPauli_pauliXi {n : ℕ} (i : Fin n) :
    hermPauli (pauliXi i) = pauliOp (Pi.single i 1) 0 := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp]; simp [pauliXi]

@[simp]
theorem hermPauli_pauliZi {n : ℕ} (i : Fin n) :
    hermPauli (pauliZi i) = pauliOp 0 (Pi.single i 1) := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp]; simp [pauliZi]

/-- The $n$-qubit Clifford group $\mathrm{Cl}_n = N_{U(2^n)}(\mathcal{P}_n)$, defined as the
normalizer of `pauliGroup (Fin n)` inside `unitaryGroup (PauliVec n) ℂ`. -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (unitaryGroup (PauliVec n) ℂ) :=
  Subgroup.normalizer (pauliGroup (Fin n) : Set (unitaryGroup (PauliVec n) ℂ))

theorem cliffordGroup_def (n : ℕ) :
    cliffordGroup n =
      Subgroup.normalizer (pauliGroup (Fin n) : Set (unitaryGroup (PauliVec n) ℂ)) := by
  rfl

theorem mem_cliffordGroup_iff {n : ℕ} {U : unitaryGroup (PauliVec n) ℂ} :
    U ∈ cliffordGroup n ↔
      ∀ P : unitaryGroup (PauliVec n) ℂ,
        P ∈ pauliGroup (Fin n) ↔ U * P * U⁻¹ ∈ pauliGroup (Fin n) := by
  rw [cliffordGroup_def]; exact Subgroup.mem_normalizer_iff

theorem mem_cliffordGroup_iff_conj {n : ℕ} {U : unitaryGroup (PauliVec n) ℂ} :
    U ∈ cliffordGroup n ↔ ∀ P ∈ pauliGroup (Fin n), U * P * U⁻¹ ∈ pauliGroup (Fin n) := by
  refine ⟨fun h P hP ↦ (mem_cliffordGroup_iff.mp h P).mp hP, fun h ↦ ?_⟩
  rw [mem_cliffordGroup_iff]
  have : Finite (pauliGroup (Fin n)) := finite_pauliGroup (Fin n)
  let f : pauliGroup (Fin n) → pauliGroup (Fin n) := fun P ↦ ⟨U * P.1 * U⁻¹, h P.1 P.2⟩
  have hinj : Function.Injective f := fun P Q hpq ↦ Subtype.ext <| by
    have h1 : U * P.1 * U⁻¹ = U * Q.1 * U⁻¹ := congrArg Subtype.val hpq
    simpa [mul_assoc] using congrArg (fun X ↦ U⁻¹ * X * U) h1
  intro P
  refine ⟨fun hP ↦ h P hP, fun hconj ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := (Finite.surjective_of_injective hinj) ⟨U * P * U⁻¹, hconj⟩
  have hQP : Q.1 = P := by
    have h1 : U * Q.1 * U⁻¹ = U * P * U⁻¹ := congrArg Subtype.val hQ
    simpa [mul_assoc] using congrArg (fun X ↦ U⁻¹ * X * U) h1
  exact hQP ▸ Q.2

theorem pauliGroup_le_cliffordGroup (n : ℕ) : pauliGroup (Fin n) ≤ cliffordGroup n := by
  rw [cliffordGroup_def]; exact Subgroup.le_normalizer

theorem cliffordGroup_conj_mem_pauliGroup {n : ℕ} (U : cliffordGroup n)
    {P : unitaryGroup (PauliVec n) ℂ} (hP : P ∈ pauliGroup (Fin n)) :
    U.1 * P * U.1⁻¹ ∈ pauliGroup (Fin n) :=
  (mem_cliffordGroup_iff.mp U.2 P).mp hP

private noncomputable def conjPauli {n : ℕ} (U : cliffordGroup n) (P : pauliGroup (Fin n)) :
    pauliGroup (Fin n) :=
  ⟨U.1 * P.1 * U.1⁻¹, cliffordGroup_conj_mem_pauliGroup U P.2⟩

/-- The phase-Pauli normal subgroup $U(1)\mathcal{P}_n \le \mathrm{Cl}_n$, consisting of
Clifford unitaries equal to `z • P` for a unit scalar `z : ℂ` and `P ∈ pauliGroup (Fin n)`. -/
noncomputable def phasePauliSubgroup (n : ℕ) : Subgroup (cliffordGroup n) where
  carrier := {U | ∃ (z : ℂ) (P : pauliGroup (Fin n)), ‖z‖ = 1 ∧ U.1.1 = z • P.1.1}
  one_mem' := ⟨1, 1, norm_one, by simp⟩
  mul_mem' := by
    rintro U₁ U₂ ⟨z₁, P₁, hz₁, h₁⟩ ⟨z₂, P₂, hz₂, h₂⟩
    refine ⟨z₁ * z₂, P₁ * P₂, by rw [norm_mul, hz₁, hz₂, mul_one], ?_⟩
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Subgroup.coe_mul, Submonoid.coe_mul, h₁, h₂,
      smul_mul_smul_comm]
  inv_mem' := by
    rintro U ⟨z, P, hz, h⟩
    refine ⟨star z, P⁻¹, by simpa using hz, ?_⟩
    change ((U.1⁻¹ : unitaryGroup (PauliVec n) ℂ) : Matrix (PauliVec n) (PauliVec n) ℂ) =
      star z • ((P⁻¹ : pauliGroup (Fin n)) : Matrix (PauliVec n) (PauliVec n) ℂ)
    rw [coe_unitary_inv, h, conjTranspose_smul, Subgroup.coe_inv, coe_unitary_inv]

@[simp]
theorem mem_phasePauliSubgroup_iff {n : ℕ} (U : cliffordGroup n) :
    U ∈ phasePauliSubgroup n ↔
      ∃ (z : ℂ) (P : pauliGroup (Fin n)), ‖z‖ = 1 ∧ U.1.1 = z • P.1.1 := by
  rfl

theorem mem_phasePauliSubgroup_iff_hermPauli {n : ℕ} (U : cliffordGroup n) :
    U ∈ phasePauliSubgroup n ↔
      ∃ (z : ℂ) (v : SympVec n), ‖z‖ = 1 ∧ U.1.1 = z • hermPauli v := by
  constructor
  · rintro ⟨z, P, hz, h⟩
    obtain ⟨r, a, b, hP⟩ := mem_pauliGroup_iff.mp P.2
    obtain ⟨e, he⟩ := pauliOp_eq_I_pow_smul_hermPauli (a, b)
    exact ⟨z * Complex.I ^ r.val * Complex.I ^ e.val, (a, b), by simp [hz],
      by rw [h, hP, he, smul_smul, smul_smul, mul_assoc]⟩
  · rintro ⟨z, v, hz, h⟩
    exact ⟨z, ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩, hz, by simpa using h⟩

/-- Symplectic vector action `sympAction U v` induced by Clifford conjugation
`U * hermPauliUnitary v * U⁻¹`. -/
noncomputable def sympAction {n : ℕ} (U : cliffordGroup n) (v : SympVec n) : SympVec n :=
  pauliSymplecticRepr
    (conjPauli U ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩)

private lemma pauliSymplecticRepr_conj {n : ℕ} (U : cliffordGroup n) (P : pauliGroup (Fin n)) :
    pauliSymplecticRepr (conjPauli U P) = sympAction U (pauliSymplecticRepr P) := by
  set v := pauliSymplecticRepr P
  obtain ⟨e, he⟩ := pauliOp_eq_I_pow_smul_hermPauli v
  have hP : P.1.1 = (Complex.I ^ (pauliPhase P + e).val) • hermPauli v := by
    rw [pauliGroup_coe_eq_phase_smul_pauliOp P, show pauliSymplecticRepr P = v from rfl, he,
      smul_smul, complex_I_pow_val_add]
  set Q := conjPauli U ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  rw [pauliSymplecticRepr_eq_iff]
  refine ⟨(pauliPhase P + e) + pauliPhase Q, ?_⟩
  have hC : (conjPauli U P).1.1 =
      U.1.1 * P.1.1 * ((U.1⁻¹ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) := by
    change ((U.1 * P.1 * U.1⁻¹ : unitaryGroup _ ℂ).1 : Matrix _ _ ℂ) = _
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
  have hQmat : U.1.1 * hermPauli v * ((U.1⁻¹ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) = Q.1.1 := by
    change _ = ((U.1 * hermPauliUnitary v * U.1⁻¹ : unitaryGroup _ ℂ).1 : Matrix _ _ ℂ)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_hermPauliUnitary]
  rw [hC, hP, mul_smul_comm, smul_mul_assoc, hQmat, pauliGroup_coe_eq_phase_smul_pauliOp Q,
    smul_smul, complex_I_pow_val_add]; rfl

theorem sympAction_one {n : ℕ} (v : SympVec n) : sympAction (1 : cliffordGroup n) v = v := by
  simp [sympAction, conjPauli, pauliSymplecticRepr_hermPauli]

theorem sympAction_mul {n : ℕ} (U V : cliffordGroup n) (v : SympVec n) :
    sympAction (U * V) v = sympAction U (sympAction V v) := by
  set P : pauliGroup (Fin n) := ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  have hsub : conjPauli (U * V) P = conjPauli U (conjPauli V P) := by
    apply Subtype.ext; change (U * V).1 * P.1 * (U * V).1⁻¹ = U.1 * (V.1 * P.1 * V.1⁻¹) * U.1⁻¹
    simp [mul_assoc]
  change pauliSymplecticRepr (conjPauli (U * V) P) =
    sympAction U (pauliSymplecticRepr (conjPauli V P))
  rw [hsub]; exact pauliSymplecticRepr_conj U (conjPauli V P)

theorem sympAction_add {n : ℕ} (U : cliffordGroup n) (u v : SympVec n) :
    sympAction U (u + v) = sympAction U u + sympAction U v := by
  set Pu : pauliGroup (Fin n) := ⟨hermPauliUnitary u, hermPauliUnitary_mem_pauliGroup u⟩
  set Pv : pauliGroup (Fin n) := ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  have huv : pauliSymplecticRepr (Pu * Pv) = u + v := by
    rw [pauliSymplecticRepr_mul, pauliSymplecticRepr_hermPauli, pauliSymplecticRepr_hermPauli]
  rw [← huv, ← pauliSymplecticRepr_conj U (Pu * Pv)]
  have hconj : conjPauli U (Pu * Pv) = conjPauli U Pu * conjPauli U Pv := by
    apply Subtype.ext
    change U.1 * (Pu * Pv).1 * U.1⁻¹ = (U.1 * Pu.1 * U.1⁻¹) * (U.1 * Pv.1 * U.1⁻¹)
    simp [mul_assoc]
  rw [hconj, pauliSymplecticRepr_mul]; rfl

theorem sympAction_zero {n : ℕ} (U : cliffordGroup n) : sympAction U 0 = 0 := by
  simpa [CharTwo.add_self_eq_zero] using sympAction_add U 0 0

theorem sympOmega_sympAction {n : ℕ} (U : cliffordGroup n) (u v : SympVec n) :
    sympOmega (sympAction U u) (sympAction U v) = sympOmega u v := by
  set Pu : pauliGroup (Fin n) := ⟨hermPauliUnitary u, hermPauliUnitary_mem_pauliGroup u⟩
  set Pv : pauliGroup (Fin n) := ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  set Qu := conjPauli U Pu
  set Qv := conjPauli U Pv
  have hcomm : Commute Qu Qv ↔ Commute Pu Pv := by
    have hq : Commute Qu Qv ↔ U.1 * Pu.1 * U.1⁻¹ * (U.1 * Pv.1 * U.1⁻¹) =
        U.1 * Pv.1 * U.1⁻¹ * (U.1 * Pu.1 * U.1⁻¹) := by
      simp [Commute, SemiconjBy, Subtype.ext_iff, Qu, Qv, conjPauli]
    have hp : Commute Pu Pv ↔ Pu.1 * Pv.1 = Pv.1 * Pu.1 := by
      simp [Commute, SemiconjBy, Subtype.ext_iff]
    rw [hq, hp]; constructor <;> intro h
    · simpa [mul_assoc] using congrArg (fun X ↦ U.1⁻¹ * X * U.1) h
    · calc U.1 * Pu.1 * U.1⁻¹ * (U.1 * Pv.1 * U.1⁻¹)
          = U.1 * (Pu.1 * Pv.1) * U.1⁻¹ := by group
        _ = U.1 * (Pv.1 * Pu.1) * U.1⁻¹ := by rw [h]
        _ = U.1 * Pv.1 * U.1⁻¹ * (U.1 * Pu.1 * U.1⁻¹) := by group
  have h1 : Commute Qu Qv ↔ sympOmega (sympAction U u) (sympAction U v) = 0 := by
    simpa [Qu, Qv, sympOmega_def, ← QuantumCode.symplecticPairing_def, sympAction] using
      mem_pauliGroup_comm_iff Qu Qv
  have h2 : Commute Pu Pv ↔ sympOmega u v = 0 := by
    simpa [Pu, Pv, sympOmega_def, ← QuantumCode.symplecticPairing_def,
      pauliSymplecticRepr_hermPauli] using mem_pauliGroup_comm_iff Pu Pv
  have hzero : sympOmega (sympAction U u) (sympAction U v) = 0 ↔ sympOmega u v = 0 :=
    h1.symm.trans (hcomm.trans h2)
  rcases zmod2_cases (sympOmega u v) with hz | ho
  · rw [hz, hzero.mpr hz]
  · rw [ho]; exact (zmod2_cases _).resolve_left fun h0 ↦ zero_ne_one (hzero.mp h0 ▸ ho)

theorem conj_hermPauli_eq_sign_smul {n : ℕ} (U : cliffordGroup n) (v : SympVec n) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      U.1.1 * hermPauli v * U.1.1ᴴ = (s : ℂ) • hermPauli (sympAction U v) := by
  set Q := conjPauli U ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  set w := sympAction U v
  obtain ⟨e, he⟩ := pauliOp_eq_I_pow_smul_hermPauli w
  set k : ZMod 4 := pauliPhase Q + e
  have hQk : Q.1.1 = (Complex.I ^ k.val) • hermPauli w := by
    rw [pauliGroup_coe_eq_phase_smul_pauliOp Q]
    change (Complex.I ^ (pauliPhase Q).val) • pauliOp w.1 w.2 = _
    rw [he, smul_smul, complex_I_pow_val_add]
  have hM : Q.1.1 = U.1.1 * hermPauli v * U.1.1ᴴ := by
    change ((U.1 * hermPauliUnitary v * U.1⁻¹ : unitaryGroup (PauliVec n) ℂ) :
      Matrix (PauliVec n) (PauliVec n) ℂ) = U.1.1 * hermPauli v * U.1.1ᴴ
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_unitary_inv, coe_hermPauliUnitary]
  have hH : Q.1.1ᴴ = Q.1.1 := by
    rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (hermPauli_isHermitian v).eq, Matrix.mul_assoc]
  have hstar : star (Complex.I ^ k.val) • hermPauli w = (Complex.I ^ k.val) • hermPauli w := by
    calc star (Complex.I ^ k.val) • hermPauli w
        = ((Complex.I ^ k.val) • hermPauli w)ᴴ := by
            rw [conjTranspose_smul, (hermPauli_isHermitian w).eq]
      _ = Q.1.1ᴴ := by rw [← hQk]
      _ = Q.1.1 := hH
      _ = (Complex.I ^ k.val) • hermPauli w := hQk
  have hdiff : (star (Complex.I ^ k.val) - Complex.I ^ k.val) • hermPauli w = 0 := by
    rw [sub_smul, hstar, sub_self]
  have hceq := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hermPauli_ne_zero w))
  rw [← hM, hQk]
  rcases star_complex_I_pow_eq_self_cases k hceq with hc | hc
  · exact ⟨1, Or.inl rfl, by simp [hc]⟩
  · exact ⟨-1, Or.inr rfl, by simp [hc]⟩

/-- Symplectic linear automorphism of `SympVec n` induced by `U : cliffordGroup n`. -/
noncomputable def conjSympEquiv {n : ℕ} (U : cliffordGroup n) :
    SympVec n ≃ₗ[ZMod 2] SympVec n where
  toFun := sympAction U
  invFun := sympAction U⁻¹
  left_inv v := by rw [← sympAction_mul, inv_mul_cancel, sympAction_one]
  right_inv v := by rw [← sympAction_mul, mul_inv_cancel, sympAction_one]
  map_add' u v := sympAction_add U u v
  map_smul' c v := by rcases zmod2_cases c with rfl | rfl <;> simp [sympAction_zero]

@[simp]
theorem conjSympEquiv_apply {n : ℕ} (U : cliffordGroup n) (v : SympVec n) :
    conjSympEquiv U v = sympAction U v := by
  rfl

@[simp]
theorem conjSympEquiv_symm_apply {n : ℕ} (U : cliffordGroup n) (v : SympVec n) :
    (conjSympEquiv U).symm v = sympAction U⁻¹ v := by
  rfl

private noncomputable def sympEquivToLin {n : ℕ} (T : SympVec n ≃ₗ[ZMod 2] SympVec n) :
    ((Fin n ⊕ Fin n) → ZMod 2) →ₗ[ZMod 2] ((Fin n ⊕ Fin n) → ZMod 2) :=
  ((sympToSumLinearEquiv n).symm.trans (T.trans (sympToSumLinearEquiv n))).toLinearMap

private noncomputable def sympEquivToMat {n : ℕ} (T : SympVec n ≃ₗ[ZMod 2] SympVec n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  LinearMap.toMatrix' (sympEquivToLin T)

private lemma sympEquivToMat_mulVec {n : ℕ} (T : SympVec n ≃ₗ[ZMod 2] SympVec n)
    (v : (Fin n ⊕ Fin n) → ZMod 2) :
    (sympEquivToMat T).mulVec v = sympToSumLinearEquiv n (T ((sympToSumLinearEquiv n).symm v)) :=
  LinearMap.toMatrix'_mulVec _ v

private lemma sympEquivToMat_mem_symp {n : ℕ} (T : SympVec n ≃ₗ[ZMod 2] SympVec n)
    (hT : ∀ u v, sympOmega (T u) (T v) = sympOmega u v) :
    sympEquivToMat T ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  set M := sympEquivToMat T
  rw [_root_.SymplecticGroup.mem_iff']
  ext x y
  have h1 : (Mᵀ * Matrix.J (Fin n) (ZMod 2) * M) x y =
      PaperLib.Matrix.SymplecticGroup.stdSympForm n (ZMod 2)
        (M.mulVec (Pi.single x 1)) (M.mulVec (Pi.single y 1)) := by
    rw [PaperLib.Matrix.SymplecticGroup.stdSympForm_def]
    calc (Mᵀ * Matrix.J (Fin n) (ZMod 2) * M) x y
        = ((Mᵀ * Matrix.J (Fin n) (ZMod 2) * M).mulVec (Pi.single y 1)) x :=
            (mulVec_single_one_apply _ x y).symm
      _ = dotProduct (Pi.single x (1 : ZMod 2))
            ((Mᵀ * Matrix.J (Fin n) (ZMod 2) * M).mulVec (Pi.single y 1)) := by
            rw [single_dotProduct, one_mul]
      _ = dotProduct (Pi.single x (1 : ZMod 2))
            (Mᵀ.mulVec ((Matrix.J (Fin n) (ZMod 2)).mulVec (M.mulVec (Pi.single y 1)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (M.mulVec (Pi.single x 1))
            ((Matrix.J (Fin n) (ZMod 2)).mulVec (M.mulVec (Pi.single y 1))) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, sympEquivToMat_mulVec, sympEquivToMat_mulVec, ← sympOmega_eq_stdSympForm, hT,
    sympOmega_eq_stdSympForm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    PaperLib.Matrix.SymplecticGroup.stdSympForm_def, single_dotProduct, one_mul,
    mulVec_single_one_apply]

/-- Group homomorphism $\mathrm{Cl}_n \to \mathrm{Sp}(2n, \mathbb{Z}_2)$ sending `U` to the
symplectic matrix of `conjSympEquiv U`. -/
noncomputable def cliffordToSympHom (n : ℕ) :
    cliffordGroup n →* Matrix.symplecticGroup (Fin n) (ZMod 2) where
  toFun U := ⟨sympEquivToMat (conjSympEquiv U),
    sympEquivToMat_mem_symp (conjSympEquiv U) (sympOmega_sympAction U)⟩
  map_one' := Subtype.ext <| by
    change sympEquivToMat (conjSympEquiv (1 : cliffordGroup n)) = 1
    rw [sympEquivToMat, ← LinearMap.toMatrix'_id]
    congr 1; ext v i; simp [sympEquivToLin, sympAction_one]
  map_mul' U V := Subtype.ext <| by
    change sympEquivToMat (conjSympEquiv (U * V)) =
      sympEquivToMat (conjSympEquiv U) * sympEquivToMat (conjSympEquiv V)
    rw [sympEquivToMat, sympEquivToMat, sympEquivToMat, ← LinearMap.toMatrix'_comp]
    congr 1; ext v i; simp [sympEquivToLin, sympAction_mul]

theorem cliffordToSympHom_mulVec {n : ℕ} (U : cliffordGroup n) (v : SympVec n) :
    (cliffordToSympHom n U).1.mulVec (sympToSumLinearEquiv n v) =
      sympToSumLinearEquiv n (sympAction U v) := by
  change (sympEquivToMat (conjSympEquiv U)).mulVec (sympToSumLinearEquiv n v) = _
  rw [sympEquivToMat_mulVec]; simp

private lemma matrix_eq_scalar_of_commute_pauliGen {n : ℕ}
    (M : Matrix (PauliVec n) (PauliVec n) ℂ)
    (hZ : ∀ i : Fin n, M * pauliOp 0 (Pi.single i 1) = pauliOp 0 (Pi.single i 1) * M)
    (hX : ∀ i : Fin n, M * pauliOp (Pi.single i 1) 0 = pauliOp (Pi.single i 1) 0 * M) :
    M = M 0 0 • (1 : Matrix (PauliVec n) (PauliVec n) ℂ) := by
  have hdiag : ∀ y x : PauliVec n, y ≠ x → M y x = 0 := by
    intro y x hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h := congr_fun₂ (hZ i) y x
    rw [mul_pauliZ_apply, pauliZ_mul_apply] at h
    have hopp : (-1 : ℂ) ^ (y i).val = -((-1 : ℂ) ^ (x i).val) := by
      rcases zmod2_cases (y i) with hy0 | hy1 <;> rcases zmod2_cases (x i) with hx0 | hx1
      · exact absurd (hy0.trans hx0.symm) hi
      · rw [hy0, hx1]; simp [show (1 : ZMod 2).val = 1 by rfl]
      · rw [hy1, hx0]; simp [show (1 : ZMod 2).val = 1 by rfl]
      · exact absurd (hy1.trans hx1.symm) hi
    rw [hopp] at h
    have h2 : (2 : ℂ) * (M y x * (-1 : ℂ) ^ (x i).val) = 0 := by
      calc (2 : ℂ) * (M y x * (-1 : ℂ) ^ (x i).val)
          = M y x * (-1 : ℂ) ^ (x i).val - (-((-1 : ℂ) ^ (x i).val) * M y x) := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_right
      (pow_ne_zero _ (by norm_num))
  have hshift : ∀ x : PauliVec n, ∀ i : Fin n,
      M (x + Pi.single i 1) (x + Pi.single i 1) = M x x := by
    intro x i
    have h := congr_fun₂ (hX i) (x + Pi.single i 1) x
    rwa [mul_pauliX_apply, pauliX_mul_apply,
      show (x + Pi.single i 1 + Pi.single i 1 : PauliVec n) = x from
        funext fun j ↦ by simp [add_assoc, CharTwo.add_self_eq_zero]] at h
  have hconst_card : ∀ k : ℕ, ∀ x : PauliVec n,
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card = k → M x x = M 0 0 := by
    intro k; induction k with
    | zero =>
      intro x hk
      have hx0 : x = 0 := funext fun i ↦ by
        by_contra hne
        have hm : i ∈ Finset.univ.filter fun j ↦ x j ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [Finset.card_eq_zero.mp hk] at hm; exact Finset.notMem_empty i hm
      subst hx0; rfl
    | succ k ih =>
      intro x hk
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hk]; omega)
      have hx_i₀ : x i₀ = 1 := (zmod2_cases _).resolve_left (Finset.mem_filter.mp hi₀).2
      set x' : PauliVec n := x + Pi.single i₀ 1
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ x' i ≠ 0) =
          (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).erase i₀ := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [x', hx_i₀, show (1 : ZMod 2) + 1 = 0 by decide]
        · simp [x', hj, Pi.single_eq_of_ne]
      have hx_eq : x' + Pi.single i₀ 1 = x := funext fun j ↦ by
        simp [x', add_assoc, CharTwo.add_self_eq_zero]
      rw [← hx_eq, hshift x' i₀]
      exact ih x' (by rw [hfilt, Finset.card_erase_of_mem hi₀, hk]; omega)
  ext y x
  by_cases hyx : y = x
  · subst hyx; simp [hconst_card _ y rfl]
  · simp [hdiag y x hyx, hyx]

private lemma unitary_comm_of_sign_conj {n : ℕ} (U : unitaryGroup (PauliVec n) ℂ)
    (P : pauliGroup (Fin n)) (a b : PauliVec n) (c : ZMod 2)
    (hU : U.1 * pauliOp a b * U.1ᴴ = (-1 : ℂ) ^ c.val • pauliOp a b)
    (hP : P.1.1 = pauliOp (pauliSymplecticRepr P).1 (pauliSymplecticRepr P).2)
    (hpair : QuantumCode.symplecticPairing (pauliSymplecticRepr P).1 (pauliSymplecticRepr P).2 a b =
      c) :
    (P.1⁻¹ * U).1 * pauliOp a b = pauliOp a b * (P.1⁻¹ * U).1 := by
  set V : unitaryGroup (PauliVec n) ℂ := P.1⁻¹ * U
  have hV1 : V.1 = P.1.1ᴴ * U.1 := by rw [Submonoid.coe_mul, coe_unitary_inv]
  have hcomm : pauliOp a b * pauliOp (pauliSymplecticRepr P).1 (pauliSymplecticRepr P).2 =
      (-1 : ℂ) ^ c.val •
        (pauliOp (pauliSymplecticRepr P).1 (pauliSymplecticRepr P).2 * pauliOp a b) := by
    rw [pauliOp_mul_comm, QuantumCode.symplecticPairing_comm, hpair]
  have hconjV : V.1 * pauliOp a b * V.1ᴴ = pauliOp a b := by
    calc V.1 * pauliOp a b * V.1ᴴ
        = P.1.1ᴴ * (U.1 * pauliOp a b * U.1ᴴ) * P.1.1 := by
            rw [hV1, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = (-1 : ℂ) ^ c.val • (P.1.1ᴴ * (pauliOp a b * P.1.1)) := by
            rw [hU, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ c.val * (-1 : ℂ) ^ c.val) •
            ((pauliOp (pauliSymplecticRepr P).1 (pauliSymplecticRepr P).2)ᴴ *
              pauliOp (pauliSymplecticRepr P).1 (pauliSymplecticRepr P).2 * pauliOp a b) := by
            rw [hP, hcomm, mul_smul_comm, smul_smul, Matrix.mul_assoc]
      _ = pauliOp a b := by rw [pauliOp_conjTranspose_mul_self, Matrix.one_mul, ← mul_pow]; norm_num
  have hVV : V.1ᴴ * V.1 = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.2
  calc V.1 * pauliOp a b
      = (V.1 * pauliOp a b * V.1ᴴ) * V.1 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
    _ = pauliOp a b * V.1 := by rw [hconjV]

theorem ker_cliffordToSympHom (n : ℕ) :
    (cliffordToSympHom n).ker = phasePauliSubgroup n := by
  apply le_antisymm
  · intro U hker
    have hU1 : cliffordToSympHom n U = 1 := (MonoidHom.mem_ker).mp hker
    have hfix : ∀ v : SympVec n, sympAction U v = v := fun v ↦ by
      have hm := congrArg
        (fun S : Matrix.symplecticGroup (Fin n) (ZMod 2) ↦
          S.1.mulVec (sympToSumLinearEquiv n v)) hU1
      rw [cliffordToSympHom_mulVec] at hm
      exact (sympToSumLinearEquiv n).injective (by simpa using hm)
    let xvec : PauliVec n := fun i ↦ by
      classical
      exact if U.1.1 * pauliOp 0 (Pi.single i 1) * U.1.1ᴴ = pauliOp 0 (Pi.single i 1)
        then 0 else 1
    let zvec : PauliVec n := fun i ↦ by
      classical
      exact if U.1.1 * pauliOp (Pi.single i 1) 0 * U.1.1ᴴ = pauliOp (Pi.single i 1) 0
        then 0 else 1
    let P : pauliGroup (Fin n) :=
      ⟨pauliOpUnitary xvec zvec, pauliOpUnitary_mem_pauliGroup xvec zvec⟩
    let V : unitaryGroup (PauliVec n) ℂ := P.1⁻¹ * U.1
    have hUZ : ∀ i : Fin n, U.1.1 * pauliOp 0 (Pi.single i 1) * U.1.1ᴴ =
        (-1 : ℂ) ^ (xvec i).val • pauliOp 0 (Pi.single i 1) := by
      intro i; classical
      obtain ⟨s, hs, hconj⟩ := conj_hermPauli_eq_sign_smul U (pauliZi i)
      rw [hermPauli_pauliZi, hfix (pauliZi i), hermPauli_pauliZi] at hconj
      by_cases heq : U.1.1 * pauliOp 0 (Pi.single i 1) * U.1.1ᴴ = pauliOp 0 (Pi.single i 1)
      · simp [xvec, heq]
      · have hsn1 : s = -1 := hs.resolve_left fun h1 ↦ heq (by simpa [h1] using hconj)
        simpa [xvec, heq, hsn1, show (1 : ZMod 2).val = 1 by rfl] using hconj
    have hUX : ∀ i : Fin n, U.1.1 * pauliOp (Pi.single i 1) 0 * U.1.1ᴴ =
        (-1 : ℂ) ^ (zvec i).val • pauliOp (Pi.single i 1) 0 := by
      intro i; classical
      obtain ⟨s, hs, hconj⟩ := conj_hermPauli_eq_sign_smul U (pauliXi i)
      rw [hermPauli_pauliXi, hfix (pauliXi i), hermPauli_pauliXi] at hconj
      by_cases heq : U.1.1 * pauliOp (Pi.single i 1) 0 * U.1.1ᴴ = pauliOp (Pi.single i 1) 0
      · simp [zvec, heq]
      · have hsn1 : s = -1 := hs.resolve_left fun h1 ↦ heq (by simpa [h1] using hconj)
        simpa [zvec, heq, hsn1, show (1 : ZMod 2).val = 1 by rfl] using hconj
    have hPrepr : pauliSymplecticRepr P = (xvec, zvec) := by
      rw [pauliSymplecticRepr_eq_iff]; exact ⟨0, by simp [P, pauliOpUnitary]⟩
    have hVZ : ∀ i, V.1 * pauliOp 0 (Pi.single i 1) = pauliOp 0 (Pi.single i 1) * V.1 := fun i ↦
      unitary_comm_of_sign_conj U.1 P 0 (Pi.single i 1) (xvec i) (hUZ i)
        (by rw [hPrepr]; rfl) (by rw [hPrepr, QuantumCode.symplecticPairing_def]; simp)
    have hVX : ∀ i, V.1 * pauliOp (Pi.single i 1) 0 = pauliOp (Pi.single i 1) 0 * V.1 := fun i ↦
      unitary_comm_of_sign_conj U.1 P (Pi.single i 1) 0 (zvec i) (hUX i)
        (by rw [hPrepr]; rfl) (by rw [hPrepr, QuantumCode.symplecticPairing_def]; simp)
    have hVscal := matrix_eq_scalar_of_commute_pauliGen V.1 hVZ hVX
    have hz : ‖V.1 0 0‖ = 1 := by
      rw [complex_norm_eq_one_iff_mul_star]
      have hunit : V.1 * V.1ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.2
      rw [hVscal, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one] at hunit
      simpa using congr_fun₂ hunit 0 0
    rw [mem_phasePauliSubgroup_iff]
    refine ⟨V.1 0 0, P, hz, ?_⟩
    have hUeq : U.1.1 = P.1.1 * V.1 := by
      have hPU : P.1 * V = U.1 := by simp [V]
      simpa [Submonoid.coe_mul] using congrArg Subtype.val hPU.symm
    conv_lhs => rw [hUeq, hVscal]
    rw [mul_smul_comm, Matrix.mul_one]
  · intro U hmem
    obtain ⟨z, P, hz, hU⟩ := (mem_phasePauliSubgroup_iff U).mp hmem
    rw [MonoidHom.mem_ker]; apply Subtype.ext; ext i j
    have haction : ∀ v : SympVec n, sympAction U v = v := fun v ↦ by
      set Q := conjPauli U ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
      set Q' := P * ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩ * P⁻¹
      have hQeq : Q = Q' := by
        apply Subtype.ext; apply Subtype.ext
        change ((U.1 * hermPauliUnitary v * U.1⁻¹ : unitaryGroup _ ℂ).1 : Matrix _ _ ℂ) =
          ((P * ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩ * P⁻¹ :
            pauliGroup (Fin n)).1.1 : Matrix _ _ ℂ)
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
        simp only [Submonoid.coe_mul, coe_unitary_inv, hU, conjTranspose_smul]
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
          (complex_norm_eq_one_iff_mul_star z).mp hz, one_smul]
      have hsum : pauliSymplecticRepr P + pauliSymplecticRepr P⁻¹ = 0 := by
        rw [← pauliSymplecticRepr_mul, mul_inv_cancel, pauliSymplecticRepr_one]; rfl
      change pauliSymplecticRepr Q = v
      rw [hQeq, pauliSymplecticRepr_mul, pauliSymplecticRepr_mul, pauliSymplecticRepr_hermPauli,
        add_right_comm, hsum, zero_add]
    have h1 := congrFun
      (cliffordToSympHom_mulVec U ((sympToSumLinearEquiv n).symm (Pi.single j 1))) i
    rw [LinearEquiv.apply_symm_apply, mulVec_single_one_apply] at h1
    change (cliffordToSympHom n U).1 i j =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) i j
    rw [h1, haction]; simp [Matrix.one_apply, Pi.single_apply]

/-- Normal subgroup instance for `phasePauliSubgroup n`. -/
instance instNormalPhasePauliSubgroup (n : ℕ) : (phasePauliSubgroup n).Normal := by
  rw [← ker_cliffordToSympHom n]; infer_instance

private lemma transvection_factor_mul_conj {n : ℕ} (v : SympVec n) :
    (1 + Complex.I • hermPauli v) * (1 + (-Complex.I) • hermPauli v) =
      (2 : ℂ) • (1 : Matrix (PauliVec n) (PauliVec n) ℂ) := by
  have hII : Complex.I * (-Complex.I) = (1 : ℂ) := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, hII,
    hermPauli_mul_self, one_smul]
  rw [neg_smul, two_smul]; abel

private lemma transvection_factor_mul_neg_self {n : ℕ} (v : SympVec n) :
    (1 + (-Complex.I) • hermPauli v) * (1 + (-Complex.I) • hermPauli v) =
      ((-2 : ℂ) * Complex.I) • hermPauli v := by
  have hII : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, hII,
    hermPauli_mul_self]
  rw [neg_smul, neg_one_smul]
  have h1 : (1 : Matrix (PauliVec n) (PauliVec n) ℂ) + -(Complex.I • hermPauli v) +
      (-(Complex.I • hermPauli v) + -1) = -((2 : ℂ) • (Complex.I • hermPauli v)) := by
    rw [two_smul]; abel
  rw [h1, smul_smul, ← neg_smul]; congr 1; ring

/-- Clifford unitary transvection $U_v = \frac{1}{\sqrt{2}}(1 + i \widetilde{P}(v))$
for `v : SympVec n`. -/
noncomputable def cliffordTransvection {n : ℕ} (v : SympVec n) :
    unitaryGroup (PauliVec n) ℂ :=
  ⟨((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • hermPauli v), by
    rw [mem_unitaryGroup_iff]
    change (((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • hermPauli v)) *
        (((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • hermPauli v))ᴴ = 1
    have hsI : star Complex.I = -Complex.I := by simp [RCLike.star_def]
    rw [conjTranspose_smul, star_inv_sqrt_two, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, hsI, (hermPauli_isHermitian v).eq, smul_mul_smul_comm,
      inv_sqrt_two_mul_self, transvection_factor_mul_conj, smul_smul]
    norm_num⟩

theorem cliffordTransvection_coe {n : ℕ} (v : SympVec n) :
    (cliffordTransvection v : Matrix (PauliVec n) (PauliVec n) ℂ) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • hermPauli v) := by
  rfl

private lemma cliffordTransvection_conj_hermPauli_phase {n : ℕ} (v w : SympVec n) :
    ∃ e : ZMod 4,
      (cliffordTransvection v).1 * hermPauli w * (cliffordTransvection v).1ᴴ =
        (Complex.I ^ e.val) • hermPauli (w + sympOmega v w • v) := by
  rw [cliffordTransvection_coe]
  have hsI : star Complex.I = -Complex.I := by simp [RCLike.star_def]
  have hH : (((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • hermPauli v))ᴴ =
      ((Real.sqrt 2 : ℂ)⁻¹) • (1 + (-Complex.I) • hermPauli v) := by
    rw [conjTranspose_smul, star_inv_sqrt_two, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, hsI, (hermPauli_isHermitian v).eq]
  rw [hH]
  by_cases hω : sympOmega v w = 0
  · refine ⟨0, ?_⟩
    have hc := ((commute_hermPauli_iff v w).mpr hω).eq
    have hcomm : (1 + Complex.I • hermPauli v) * hermPauli w =
        hermPauli w * (1 + Complex.I • hermPauli v) := by
      rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, hc]
    have hconj : ((Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • hermPauli v)) * hermPauli w *
        ((Real.sqrt 2 : ℂ)⁻¹ • (1 + (-Complex.I) • hermPauli v)) = hermPauli w := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_mul_self]
      rw [hcomm, Matrix.mul_assoc, transvection_factor_mul_conj, mul_smul_comm, Matrix.mul_one,
        smul_smul]
      norm_num
    simpa [hω] using hconj
  · have ho : sympOmega v w = 1 := (zmod2_cases _).resolve_left hω
    have ha := (anticommute_hermPauli_iff v w).mpr ho
    have hanti : (1 + Complex.I • hermPauli v) * hermPauli w =
        hermPauli w * (1 + (-Complex.I) • hermPauli v) := by
      rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, ha,
        smul_neg, neg_smul]
    have hconj : ((Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • hermPauli v)) * hermPauli w *
        ((Real.sqrt 2 : ℂ)⁻¹ • (1 + (-Complex.I) • hermPauli v)) =
        (-Complex.I) • (hermPauli w * hermPauli v) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_mul_self]
      rw [hanti, Matrix.mul_assoc, transvection_factor_mul_neg_self, mul_smul_comm, smul_smul]
      congr 1; ring
    obtain ⟨r', hr'⟩ := hermPauli_mul_phase w v
    have hnegI : (-Complex.I : ℂ) = Complex.I ^ (3 : ZMod 4).val := by
      rw [show (3 : ZMod 4).val = 3 by rfl, pow_succ, Complex.I_sq]; ring
    refine ⟨3 + r', ?_⟩
    rw [hconj, hr', smul_smul, hnegI, complex_I_pow_val_add, ho, one_smul]

theorem cliffordTransvection_mem_cliffordGroup {n : ℕ} (v : SympVec n) :
    cliffordTransvection v ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff_conj]
  intro P hP
  obtain ⟨r, a, b, hPmat⟩ := mem_pauliGroup_iff.mp hP
  obtain ⟨e₁, he₁⟩ := pauliOp_eq_I_pow_smul_hermPauli (a, b)
  obtain ⟨e₂, he₂⟩ := cliffordTransvection_conj_hermPauli_phase v (a, b)
  set w := (a, b) + sympOmega v (a, b) • v
  obtain ⟨k, hk⟩ := hermPauli_eq_I_pow_smul_pauliOp w
  rw [mem_pauliGroup_iff]
  refine ⟨r + e₁ + e₂ + k, w.1, w.2, ?_⟩
  have hPh : P.1 = (Complex.I ^ (r + e₁).val) • hermPauli (a, b) := by
    rw [hPmat, he₁, smul_smul, complex_I_pow_val_add]
  calc ((cliffordTransvection v * P * (cliffordTransvection v)⁻¹ :
        unitaryGroup (PauliVec n) ℂ) : Matrix (PauliVec n) (PauliVec n) ℂ)
      = (Complex.I ^ (r + e₁).val) •
          ((cliffordTransvection v).1 * hermPauli (a, b) * (cliffordTransvection v).1ᴴ) := by
          rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_unitary_inv, hPh, mul_smul_comm,
            smul_mul_assoc]
    _ = (Complex.I ^ (r + e₁ + e₂ + k).val) • pauliOp w.1 w.2 := by
          rw [he₂, hk, smul_smul, smul_smul, complex_I_pow_val_add, complex_I_pow_val_add,
            add_assoc (r + e₁)]

/-- Clifford group element wrapping `cliffordTransvection v`. -/
noncomputable def cliffordTransvectionElem {n : ℕ} (v : SympVec n) : cliffordGroup n :=
  ⟨cliffordTransvection v, cliffordTransvection_mem_cliffordGroup v⟩

theorem cliffordToSympHom_cliffordTransvection {n : ℕ} (v : SympVec n) :
    cliffordToSympHom n ⟨cliffordTransvection v, cliffordTransvection_mem_cliffordGroup v⟩ =
      Matrix.SymplecticGroup.symplecticTransvectionElem (sympToSumLinearEquiv n v) 1 := by
  set U : cliffordGroup n := cliffordTransvectionElem v
  have hact : ∀ w : SympVec n, sympAction U w = w + sympOmega v w • v := fun w ↦ by
    set Q := conjPauli U ⟨hermPauliUnitary w, hermPauliUnitary_mem_pauliGroup w⟩
    obtain ⟨e, he⟩ := cliffordTransvection_conj_hermPauli_phase v w
    obtain ⟨k, hk⟩ := hermPauli_eq_I_pow_smul_pauliOp (w + sympOmega v w • v)
    change pauliSymplecticRepr Q = w + sympOmega v w • v
    rw [pauliSymplecticRepr_eq_iff]; refine ⟨e + k, ?_⟩
    have hQmat : Q.1.1 =
        (cliffordTransvection v).1 * hermPauli w * (cliffordTransvection v).1ᴴ := by
      change ((U.1 * hermPauliUnitary w * U.1⁻¹ : unitaryGroup _ ℂ).1 : Matrix _ _ ℂ) = _
      rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_unitary_inv, coe_hermPauliUnitary]; rfl
    rw [hQmat, he, hk, smul_smul, complex_I_pow_val_add]
  apply Subtype.ext; ext i j
  rw [Matrix.SymplecticGroup.coe_symplecticTransvectionElem]
  have hL := congrFun
    (cliffordToSympHom_mulVec U ((sympToSumLinearEquiv n).symm (Pi.single j 1))) i
  rw [LinearEquiv.apply_symm_apply, mulVec_single_one_apply] at hL
  have hR := congrFun
    (Matrix.symplecticTransvection_mulVec (sympToSumLinearEquiv n v) 1 (Pi.single j 1)) i
  rw [mulVec_single_one_apply, ← PaperLib.Matrix.SymplecticGroup.stdSympForm_def] at hR
  change (cliffordToSympHom n U).1 i j =
    Matrix.symplecticTransvection (sympToSumLinearEquiv n v) 1 i j
  rw [hL, hR, hact, sympOmega_eq_stdSympForm]
  rcases i with i | i <;> simp [Pi.single_apply]

theorem cliffordToSympHom_surjective (n : ℕ) :
    Function.Surjective (cliffordToSympHom n) := by
  rw [← MonoidHom.range_eq_top]
  have hle :
      Matrix.SymplecticGroup.transvectionSubgroup n (ZMod 2) ≤ (cliffordToSympHom n).range := by
    rw [Matrix.SymplecticGroup.transvectionSubgroup_def, Subgroup.closure_le]
    rintro A ⟨u, c, hA⟩
    have hA' : A = Matrix.SymplecticGroup.symplecticTransvectionElem u c := Subtype.ext hA
    rw [hA']
    rcases zmod2_cases c with rfl | rfl
    · rw [Matrix.SymplecticGroup.symplecticTransvectionElem_zero_right]
      exact (cliffordToSympHom n).range.one_mem
    · refine ⟨cliffordTransvectionElem ((sympToSumLinearEquiv n).symm u), ?_⟩
      simpa [cliffordTransvectionElem] using
        cliffordToSympHom_cliffordTransvection ((sympToSumLinearEquiv n).symm u)
  rw [Matrix.SymplecticGroup.transvectionSubgroup_eq_top] at hle
  exact top_unique hle

/-- Quotient group isomorphism $\mathrm{Cl}_n / (U(1)\mathcal{P}_n) \cong
\mathrm{Sp}(2n, \mathbb{Z}_2)$ induced by Clifford conjugation on the projective Pauli group. -/
noncomputable def cliffordQuotEquivSymp (n : ℕ) :
    (cliffordGroup n ⧸ phasePauliSubgroup n) ≃* Matrix.symplecticGroup (Fin n) (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_cliffordToSympHom n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (cliffordToSympHom n)
      (cliffordToSympHom_surjective n))

theorem exists_clifford_of_sympEquiv {n : ℕ} (T : SympVec n ≃ₗ[ZMod 2] SympVec n)
    (hT : ∀ u v, sympOmega (T u) (T v) = sympOmega u v) :
    ∃ U : cliffordGroup n, ∀ v, sympAction U v = T v := by
  set S : Matrix.symplecticGroup (Fin n) (ZMod 2) :=
    ⟨sympEquivToMat T, sympEquivToMat_mem_symp T hT⟩
  obtain ⟨U, hU⟩ := cliffordToSympHom_surjective n S
  refine ⟨U, fun v ↦ ?_⟩
  have hm := congrArg (fun M : Matrix.symplecticGroup (Fin n) (ZMod 2) ↦
    M.1.mulVec (sympToSumLinearEquiv n v)) hU
  rw [cliffordToSympHom_mulVec] at hm
  change sympToSumLinearEquiv n (sympAction U v) =
    (sympEquivToMat T).mulVec (sympToSumLinearEquiv n v) at hm
  rw [sympEquivToMat_mulVec] at hm
  exact (sympToSumLinearEquiv n).injective (by simpa using hm)

end Papers.arxiv_2607_24987
