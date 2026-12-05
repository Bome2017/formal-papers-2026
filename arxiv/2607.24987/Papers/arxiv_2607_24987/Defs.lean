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

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import PaperLib.LinearAlgebra.SymplecticGroup.Card

/-!
# Symplectic Phase Space, Hermitian Pauli Operators, and Maximal Abelian Subgroups

Foundational definitions for `arXiv:2607.24987v1` built on `PaperLib`'s canonical Pauli and
symplectic infrastructure (`Matrix.pauliHermOp`, `Matrix.pauliGroup`,
`QuantumCode.symplecticPairing`, and `Matrix.SymplecticGroup.stdSympForm`).

## Main declarations
- `PauliVec`, `SympVec`, `sympToSumLinearEquiv`: binary phase space $\mathbb{Z}_2^n \times
  \mathbb{Z}_2^n$ and equivalence with `(Fin n ⊕ Fin n) → ZMod 2`.
- `hermPauli`, `sympOmega`, `commute_hermPauli_iff`, `anticommute_hermPauli_iff`: Hermitian
  $n$-qubit Pauli representatives $\widetilde{\mathcal{P}}_n$ and symplectic commutation pairing.
- `setAntiComm`, `setComm`, `nested_commutativity`, `nested_commutativity_prod`: set-level
  normalized (anti-)commutators and nested commutativity of Pauli operator products.
- `pauliCommutant`, `subsetCommutant`, `IsAbelianSubgroup`, `IsMaxAbelian`, `stdAX`, `stdAZ`:
  commutants, Lagrangian (maximal Abelian) subspaces, and canonical $X$- and $Z$-subgroups.

## Source correspondence
- `Background.tex:5-10`, `App-AbelianPauliGroup.tex:1-30`: `hermPauli`, `sympOmega`,
  `setAntiComm`, `setComm`, `pauliCommutant`, `card_pauliCommutant_ne_zero`.
- `\label{lm: nested commutativity}` (`App-AbelianPauliGroup.tex:11-17`): `nested_commutativity`,
  `nested_commutativity_prod`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_24987

open _root_.Matrix PaperLib.Matrix
open QuantumCode

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma complex_I_pow_mod_four (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]

private lemma complex_I_pow_star (k : ℕ) :
    star (Complex.I ^ k) = (-1 : ℂ) ^ k * Complex.I ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, star_mul, ih]
    have hs : star Complex.I = -Complex.I := by simp [RCLike.star_def]
    rw [hs]
    ring

/-! ### 1. Symplectic phase space and Hermitian Pauli representatives -/

/-- Binary vector space $\mathbb{Z}_2^n$ indexing $X$- or $Z$-type Pauli strings on `n` qubits. -/
abbrev PauliVec (n : ℕ) : Type := Fin n → ZMod 2

/-- Symplectic phase space $V = \mathbb{Z}_2^n \times \mathbb{Z}_2^n$ parameterizing the
projective $n$-qubit Pauli group $\mathcal{P}_n / K \cong \widetilde{\mathcal{P}}_n$. -/
abbrev SympVec (n : ℕ) : Type := PauliVec n × PauliVec n

/-- Linear equivalence between `SympVec n` and `(Fin n ⊕ Fin n) → ZMod 2`. -/
def sympToSumLinearEquiv (n : ℕ) : SympVec n ≃ₗ[ZMod 2] ((Fin n ⊕ Fin n) → ZMod 2) where
  toFun v := Sum.elim v.1 v.2
  invFun w := (w ∘ Sum.inl, w ∘ Sum.inr)
  left_inv v := by ext i <;> rfl
  right_inv w := by ext x; rcases x with i | i <;> rfl
  map_add' u v := by ext x; rcases x with i | i <;> rfl
  map_smul' c v := by ext x; rcases x with i | i <;> rfl

@[simp]
theorem sympToSumLinearEquiv_apply {n : ℕ} (v : SympVec n) :
    sympToSumLinearEquiv n v = Sum.elim v.1 v.2 := by
  rfl

@[simp]
theorem sympToSumLinearEquiv_symm_apply {n : ℕ} (w : (Fin n ⊕ Fin n) → ZMod 2) :
    (sympToSumLinearEquiv n).symm w = (w ∘ Sum.inl, w ∘ Sum.inr) := by
  rfl

/-- Canonical Hermitian $n$-qubit Pauli operator $\widetilde{P}(x, z) \in \widetilde{\mathcal{P}}_n$
for `v = (x, z) : SympVec n`, built directly from `Matrix.pauliHermOp`. -/
noncomputable def hermPauli {n : ℕ} (v : SympVec n) :
    Matrix (PauliVec n) (PauliVec n) ℂ :=
  pauliHermOp v.1 v.2

theorem hermPauli_def {n : ℕ} (v : SympVec n) :
    hermPauli v = pauliHermOp v.1 v.2 := by
  rfl

@[simp]
theorem hermPauli_zero (n : ℕ) : hermPauli (0 : SympVec n) = 1 := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp]
  simp [pauliOp_zero_zero]

@[simp]
theorem hermPauli_mul_self {n : ℕ} (v : SympVec n) :
    hermPauli v * hermPauli v = 1 := by
  rw [hermPauli_def]
  exact pauliHermOp_mul_self v.1 v.2

theorem hermPauli_isHermitian {n : ℕ} (v : SympVec n) : (hermPauli v).IsHermitian := by
  rw [hermPauli_def, pauliHermOp_eq_smul_pauliOp]
  set e : ℕ := ∑ i : Fin n, (v.1 i * v.2 i).val
  have heq : (pauliOp v.1 v.2)ᴴ = (-1 : ℂ) ^ (v.1 ⬝ᵥ v.2).val • pauliOp v.1 v.2 :=
    pauliOp_conjTranspose v.1 v.2
  have hdot : v.1 ⬝ᵥ v.2 = ((e : ℕ) : ZMod 2) := by
    simp only [dotProduct, e, Nat.cast_sum, ZMod.natCast_zmod_val]
  have hval : (v.1 ⬝ᵥ v.2).val = e % 2 := by
    rw [hdot, ZMod.val_natCast]
  have hstar : star (Complex.I ^ e) * ((-1 : ℂ) ^ (v.1 ⬝ᵥ v.2).val) = Complex.I ^ e := by
    rw [complex_I_pow_star e, mul_assoc, mul_comm (Complex.I ^ e), ← mul_assoc, ← pow_add]
    have heven : Even (e + (v.1 ⬝ᵥ v.2).val) := by
      rw [Nat.even_iff, Nat.add_mod, hval, Nat.mod_mod, ← two_mul, Nat.mul_mod_right]
    rw [heven.neg_one_pow, one_mul]
  change ((Complex.I ^ e) • pauliOp v.1 v.2)ᴴ = (Complex.I ^ e) • pauliOp v.1 v.2
  rw [conjTranspose_smul, heq, smul_smul, hstar]

theorem hermPauli_mem_unitaryGroup {n : ℕ} (v : SympVec n) :
    hermPauli v ∈ unitaryGroup (PauliVec n) ℂ := by
  rw [mem_unitaryGroup_iff]
  change hermPauli v * (hermPauli v)ᴴ = 1
  rw [(hermPauli_isHermitian v).eq, hermPauli_mul_self]

/-- Unitary element corresponding to `hermPauli v`. -/
noncomputable def hermPauliUnitary {n : ℕ} (v : SympVec n) :
    unitaryGroup (PauliVec n) ℂ :=
  ⟨hermPauli v, hermPauli_mem_unitaryGroup v⟩

@[simp]
theorem coe_hermPauliUnitary {n : ℕ} (v : SympVec n) :
    (hermPauliUnitary v : Matrix (PauliVec n) (PauliVec n) ℂ) = hermPauli v := by
  rfl

theorem hermPauliUnitary_mem_pauliGroup {n : ℕ} (v : SympVec n) :
    hermPauliUnitary v ∈ pauliGroup (Fin n) := by
  rw [mem_pauliGroup_iff]
  set e : ℕ := ∑ i : Fin n, (v.1 i * v.2 i).val
  refine ⟨(e : ZMod 4), v.1, v.2, ?_⟩
  rw [coe_hermPauliUnitary, hermPauli_def, pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast,
    complex_I_pow_mod_four]

theorem pauliSymplecticRepr_hermPauli {n : ℕ} (v : SympVec n) :
    pauliSymplecticRepr ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩ = v := by
  rw [pauliSymplecticRepr_eq_iff]
  set e : ℕ := ∑ i : Fin n, (v.1 i * v.2 i).val
  refine ⟨(e : ZMod 4), ?_⟩
  change (hermPauliUnitary v : Matrix (PauliVec n) (PauliVec n) ℂ) =
    (Complex.I ^ ((e : ZMod 4).val)) • pauliOp v.1 v.2
  rw [coe_hermPauliUnitary, hermPauli_def, pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast,
    complex_I_pow_mod_four]

theorem hermPauli_injective {n : ℕ} : Function.Injective (hermPauli (n := n)) := by
  intro u v h
  have hunit : (⟨hermPauliUnitary u, hermPauliUnitary_mem_pauliGroup u⟩ : pauliGroup (Fin n)) =
      ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩ :=
    Subtype.ext (Subtype.ext h)
  have hu := congrArg pauliSymplecticRepr hunit
  simpa [pauliSymplecticRepr_hermPauli] using hu

theorem hermPauli_ne_zero {n : ℕ} (v : SympVec n) : hermPauli v ≠ 0 := by
  intro h0
  have hsq := congrArg (fun M ↦ M * M) h0
  rw [hermPauli_mul_self, zero_mul] at hsq
  have h00 := congr_fun₂ hsq 0 0
  simp at h00

/-- Symplectic pairing $\omega(u, v) = u_X \cdot v_Z + u_Z \cdot v_X \pmod 2$. -/
def sympOmega {n : ℕ} (u v : SympVec n) : ZMod 2 :=
  symplecticPairing u.1 u.2 v.1 v.2

theorem sympOmega_def {n : ℕ} (u v : SympVec n) :
    sympOmega u v = u.1 ⬝ᵥ v.2 + u.2 ⬝ᵥ v.1 := by
  rfl

@[simp]
theorem sympOmega_self {n : ℕ} (u : SympVec n) : sympOmega u u = 0 := by
  rw [sympOmega_def]
  exact symplecticPairing_self u.1 u.2

theorem sympOmega_comm {n : ℕ} (u v : SympVec n) : sympOmega u v = sympOmega v u := by
  rw [sympOmega_def, sympOmega_def]
  exact symplecticPairing_comm u.1 u.2 v.1 v.2

@[simp]
theorem sympOmega_zero_left {n : ℕ} (v : SympVec n) : sympOmega 0 v = 0 := by
  rw [sympOmega_def]
  exact symplecticPairing_zero_left v.1 v.2

@[simp]
theorem sympOmega_zero_right {n : ℕ} (u : SympVec n) : sympOmega u 0 = 0 := by
  rw [sympOmega_def]
  exact symplecticPairing_zero_right u.1 u.2

@[simp]
theorem sympOmega_add_left {n : ℕ} (u₁ u₂ v : SympVec n) :
    sympOmega (u₁ + u₂) v = sympOmega u₁ v + sympOmega u₂ v := by
  simp only [sympOmega_def, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

@[simp]
theorem sympOmega_add_right {n : ℕ} (u v₁ v₂ : SympVec n) :
    sympOmega u (v₁ + v₂) = sympOmega u v₁ + sympOmega u v₂ := by
  simp only [sympOmega_def, Prod.fst_add, Prod.snd_add, dotProduct_add]
  ring

@[simp]
theorem sympOmega_smul_left {n : ℕ} (c : ZMod 2) (u v : SympVec n) :
    sympOmega (c • u) v = c * sympOmega u v := by
  simp only [sympOmega_def, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

@[simp]
theorem sympOmega_smul_right {n : ℕ} (c : ZMod 2) (u v : SympVec n) :
    sympOmega u (c • v) = c * sympOmega u v := by
  simp only [sympOmega_def, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
  ring

theorem sympOmega_eq_stdSympForm {n : ℕ} (u v : SympVec n) :
    sympOmega u v = SymplecticGroup.stdSympForm n (ZMod 2)
      (sympToSumLinearEquiv n u) (sympToSumLinearEquiv n v) := by
  rw [sympOmega_def, SymplecticGroup.stdSympForm_def]
  have hneg : ∀ x : ZMod 2, -x = x := fun x ↦ by fin_cases x <;> rfl
  simp only [sympToSumLinearEquiv_apply, dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.one_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul,
    one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hneg]

theorem sympOmega_nondegenerate {n : ℕ} {u : SympVec n}
    (h : ∀ v : SympVec n, sympOmega u v = 0) : u = 0 := by
  have h' : ∀ a' b' : PauliVec n, symplecticPairing u.1 u.2 a' b' = 0 :=
    fun a' b' ↦ h (a', b')
  exact Prod.ext (symplecticPairing_nondegenerate h').1 (symplecticPairing_nondegenerate h').2

/-- Symplectic pairing as a `LinearMap.BilinForm` on `SympVec n`. -/
def sympOmegaBilin (n : ℕ) : LinearMap.BilinForm (ZMod 2) (SympVec n) :=
  LinearMap.mk₂ (ZMod 2) sympOmega
    sympOmega_add_left sympOmega_smul_left sympOmega_add_right sympOmega_smul_right

@[simp]
theorem sympOmegaBilin_apply {n : ℕ} (u v : SympVec n) :
    sympOmegaBilin n u v = sympOmega u v := by
  rfl

theorem isAlt_sympOmegaBilin (n : ℕ) : (sympOmegaBilin n).IsAlt :=
  fun u ↦ sympOmega_self u

theorem nondegenerate_sympOmegaBilin (n : ℕ) : (sympOmegaBilin n).Nondegenerate :=
  ⟨fun _ hu ↦ sympOmega_nondegenerate hu,
   fun x hu ↦ sympOmega_nondegenerate fun y ↦ (sympOmega_comm x y).trans (hu y)⟩

theorem hermPauli_mul_phase {n : ℕ} (u v : SympVec n) :
    ∃ r : ZMod 4, hermPauli u * hermPauli v = (Complex.I ^ r.val) • hermPauli (u + v) := by
  let g₁ : pauliGroup (Fin n) := ⟨hermPauliUnitary u, hermPauliUnitary_mem_pauliGroup u⟩
  let g₂ : pauliGroup (Fin n) := ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  let g₃ : pauliGroup (Fin n) := ⟨hermPauliUnitary (u + v), hermPauliUnitary_mem_pauliGroup (u + v)⟩
  have hr : pauliSymplecticRepr (g₁ * g₂) = pauliSymplecticRepr g₃ := by
    rw [pauliSymplecticRepr_mul, pauliSymplecticRepr_hermPauli, pauliSymplecticRepr_hermPauli,
      pauliSymplecticRepr_hermPauli]
  have h12 := pauliGroup_coe_eq_phase_smul_pauliOp (g₁ * g₂)
  have h3 := pauliGroup_coe_eq_phase_smul_pauliOp g₃
  rw [hr] at h12
  refine ⟨pauliPhase (g₁ * g₂) - pauliPhase g₃, ?_⟩
  have hmul : ((g₁ * g₂ : pauliGroup (Fin n)) : Matrix _ _ ℂ) = hermPauli u * hermPauli v := by
    rfl
  have hcoe3 : (g₃ : Matrix _ _ ℂ) = hermPauli (u + v) := by rfl
  rw [← hmul, h12, ← hcoe3, h3, smul_smul]
  congr 1
  have hpow : ∀ a b : ZMod 4, Complex.I ^ (a - b).val * Complex.I ^ b.val = Complex.I ^ a.val := by
    intro a b
    have hc : Complex.I ^ ((a - b).val + b.val) = Complex.I ^ a.val := by
      have hsum : ((a - b).val + b.val) % 4 = a.val := by
        rw [← ZMod.val_add, sub_add_cancel]
      rw [← complex_I_pow_mod_four ((a - b).val + b.val), hsum]
    rwa [pow_add] at hc
  exact (hpow (pauliPhase (g₁ * g₂)) (pauliPhase g₃)).symm

theorem hermPauli_mul_comm {n : ℕ} (u v : SympVec n) :
    hermPauli u * hermPauli v = (-1 : ℂ) ^ (sympOmega u v).val • (hermPauli v * hermPauli u) := by
  let g₁ : pauliGroup (Fin n) := ⟨hermPauliUnitary u, hermPauliUnitary_mem_pauliGroup u⟩
  let g₂ : pauliGroup (Fin n) := ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  simpa [g₁, g₂, sympOmega, pauliSymplecticRepr_hermPauli] using pauliGroup_mul_comm g₁ g₂

theorem commute_hermPauli_iff {n : ℕ} (u v : SympVec n) :
    Commute (hermPauli u) (hermPauli v) ↔ sympOmega u v = 0 := by
  let g₁ : pauliGroup (Fin n) := ⟨hermPauliUnitary u, hermPauliUnitary_mem_pauliGroup u⟩
  let g₂ : pauliGroup (Fin n) := ⟨hermPauliUnitary v, hermPauliUnitary_mem_pauliGroup v⟩
  have hc : Commute (hermPauli u) (hermPauli v) ↔ Commute g₁ g₂ :=
    ⟨fun h ↦ Subtype.ext (Subtype.ext h.eq),
     fun h ↦ congrArg (fun g : pauliGroup (Fin n) ↦ g.1.1) h.eq⟩
  rw [hc, mem_pauliGroup_comm_iff]
  simp [g₁, g₂, sympOmega, pauliSymplecticRepr_hermPauli]

theorem anticommute_hermPauli_iff {n : ℕ} (u v : SympVec n) :
    hermPauli u * hermPauli v = -(hermPauli v * hermPauli u) ↔ sympOmega u v = 1 := by
  have hmul := hermPauli_mul_comm u v
  rcases zmod2_eq_zero_or_one (sympOmega u v) with hz | ho
  · rw [hz] at hmul
    simp only [ZMod.val_zero, pow_zero, one_smul] at hmul
    refine ⟨fun h ↦ ?_, fun h ↦ absurd (hz.symm.trans h) zero_ne_one⟩
    have hM : hermPauli v * hermPauli u ≠ 0 := by
      intro h0'
      have hsq := congrArg (fun M ↦ hermPauli v * M * hermPauli u) h0'
      simp [Matrix.mul_assoc] at hsq
    have heq : hermPauli v * hermPauli u = -(hermPauli v * hermPauli u) := hmul.symm.trans h
    have h2 : (2 : ℂ) • (hermPauli v * hermPauli u) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr heq
    exact (hM ((smul_eq_zero.mp h2).resolve_left (by norm_num))).elim
  · rw [ho] at hmul
    simp only [ZMod.val_one, pow_one, neg_smul, one_smul] at hmul
    exact ⟨fun _ ↦ ho, fun _ ↦ hmul⟩

theorem hermPauli_antiComm_matrix {n : ℕ} (u v : SympVec n) :
    ((1 / 2 : ℂ) • (hermPauli u * hermPauli v + hermPauli v * hermPauli u) ≠ 0 ↔
      sympOmega u v = 0) ∧
    (sympOmega u v = 0 →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (1 / 2 : ℂ) • (hermPauli u * hermPauli v + hermPauli v * hermPauli u) =
          (s : ℂ) • hermPauli (u + v)) := by
  constructor
  · by_cases h : sympOmega u v = 0
    · simp only [h, iff_true]
      have hc : hermPauli v * hermPauli u = hermPauli u * hermPauli v :=
        ((commute_hermPauli_iff u v).mpr h).symm.eq
      rw [hc, ← two_smul ℂ, smul_smul]
      norm_num
      intro h0
      have h1 : hermPauli u * (hermPauli u * hermPauli v) * hermPauli v = 0 := by simp [h0]
      simp [← Matrix.mul_assoc] at h1
    · have ho : sympOmega u v = 1 := (zmod2_eq_zero_or_one _).resolve_left h
      simp only [h, iff_false, not_not]
      have ha := (anticommute_hermPauli_iff u v).mpr ho
      rw [ha, neg_add_cancel, smul_zero]
  · intro h
    have hc : hermPauli v * hermPauli u = hermPauli u * hermPauli v :=
      ((commute_hermPauli_iff u v).mpr h).symm.eq
    have hcoeff : ((1 / 2 : ℂ) • (hermPauli u * hermPauli v + hermPauli u * hermPauli v)) =
        hermPauli u * hermPauli v := by
      rw [← two_smul ℂ, smul_smul]
      norm_num
    rw [hc, hcoeff]
    obtain ⟨r, hr⟩ := hermPauli_mul_phase u v
    rw [hr]
    have hH : (hermPauli u * hermPauli v)ᴴ = hermPauli u * hermPauli v := by
      rw [conjTranspose_mul, (hermPauli_isHermitian v).eq, (hermPauli_isHermitian u).eq, ← hc]
    have hr' : (star (Complex.I ^ r.val)) • hermPauli (u + v) =
        (Complex.I ^ r.val) • hermPauli (u + v) := by
      calc (star (Complex.I ^ r.val)) • hermPauli (u + v)
          = ((Complex.I ^ r.val) • hermPauli (u + v))ᴴ := by
            rw [conjTranspose_smul, (hermPauli_isHermitian (u + v)).eq]
        _ = (hermPauli u * hermPauli v)ᴴ := by rw [← hr]
        _ = hermPauli u * hermPauli v := hH
        _ = (Complex.I ^ r.val) • hermPauli (u + v) := hr
    have hstar : star (Complex.I ^ r.val) = Complex.I ^ r.val := by
      have hdiff : (star (Complex.I ^ r.val) - Complex.I ^ r.val) • hermPauli (u + v) = 0 := by
        rw [sub_smul, hr', sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hermPauli_ne_zero (u + v)))
    have hr4 : r.val < 4 := ZMod.val_lt r
    interval_cases hr0 : r.val
    · refine ⟨1, Or.inl rfl, ?_⟩; simp
    · exfalso
      have hs1 : -Complex.I = Complex.I := by simpa using hstar
      have := congrArg Complex.im hs1; norm_num at this
    · refine ⟨-1, Or.inr rfl, ?_⟩; simp [Complex.I_sq]
    · exfalso
      have hs3 : Complex.I = -Complex.I := by simpa [pow_succ, Complex.I_sq] using hstar
      have := congrArg Complex.im hs3; norm_num at this

theorem hermPauli_comm_matrix {n : ℕ} (u v : SympVec n) :
    ((1 / (2 * Complex.I)) • (hermPauli u * hermPauli v - hermPauli v * hermPauli u) ≠ 0 ↔
      sympOmega u v = 1) ∧
    (sympOmega u v = 1 →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (1 / (2 * Complex.I)) • (hermPauli u * hermPauli v - hermPauli v * hermPauli u) =
          (s : ℂ) • hermPauli (u + v)) := by
  have hac := anticommute_hermPauli_iff u v
  constructor
  · by_cases h : sympOmega u v = 1
    · simp only [h, iff_true]
      have ha := hac.mpr h
      rw [ha, neg_sub_left, ← two_smul ℂ, smul_neg, neg_ne_zero, smul_smul]
      have hnz : (1 / (2 * Complex.I)) * (2 : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      intro h0
      have hmul0 : hermPauli v * hermPauli u = 0 := (smul_eq_zero.mp h0).resolve_left hnz
      have h1 : hermPauli v * (hermPauli v * hermPauli u) * hermPauli u = 0 := by simp [hmul0]
      simp [← Matrix.mul_assoc] at h1
    · have hz : sympOmega u v = 0 := (zmod2_eq_zero_or_one _).resolve_right h
      simp only [h, iff_false, not_not]
      have hc := (commute_hermPauli_iff u v).mpr hz
      rw [hc.eq, sub_self, smul_zero]
  · intro h
    have ha := hac.mpr h
    have ha' : hermPauli v * hermPauli u = -(hermPauli u * hermPauli v) := by
      rw [ha, neg_neg]
    rw [ha', sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    have hcoeff : (1 / (2 * Complex.I)) * (2 : ℂ) = -Complex.I := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hcoeff]
    obtain ⟨r, hr⟩ := hermPauli_mul_phase u v
    rw [hr, smul_smul]
    have hH : (-Complex.I • (hermPauli u * hermPauli v))ᴴ =
        -Complex.I • (hermPauli u * hermPauli v) := by
      rw [conjTranspose_smul, conjTranspose_mul, (hermPauli_isHermitian v).eq,
        (hermPauli_isHermitian u).eq, ha']
      have hs : star (-Complex.I) = Complex.I := by simp [RCLike.star_def]
      rw [hs, smul_neg, neg_smul]
    have hr' : star (-Complex.I * Complex.I ^ r.val) • hermPauli (u + v) =
        (-Complex.I * Complex.I ^ r.val) • hermPauli (u + v) := by
      calc star (-Complex.I * Complex.I ^ r.val) • hermPauli (u + v)
          = ((-Complex.I * Complex.I ^ r.val) • hermPauli (u + v))ᴴ := by
            rw [conjTranspose_smul, (hermPauli_isHermitian (u + v)).eq]
        _ = (-Complex.I • (hermPauli u * hermPauli v))ᴴ := by rw [← smul_smul, ← hr]
        _ = -Complex.I • (hermPauli u * hermPauli v) := hH
        _ = (-Complex.I * Complex.I ^ r.val) • hermPauli (u + v) := by rw [hr, smul_smul]
    have hstar : star (-Complex.I * Complex.I ^ r.val) = -Complex.I * Complex.I ^ r.val := by
      have hdiff : (star (-Complex.I * Complex.I ^ r.val) -
          (-Complex.I * Complex.I ^ r.val)) • hermPauli (u + v) = 0 := by
        rw [sub_smul, hr', sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hermPauli_ne_zero (u + v)))
    have hr4 : r.val < 4 := ZMod.val_lt r
    interval_cases hr0 : r.val
    · exfalso
      have hs0 : Complex.I = -Complex.I := by simpa using hstar
      have := congrArg Complex.im hs0; norm_num at this
    · refine ⟨1, Or.inl rfl, ?_⟩; simp [Complex.I_mul_I]
    · exfalso
      have hs2 : -Complex.I = Complex.I := by simpa [Complex.I_sq] using hstar
      have := congrArg Complex.im hs2; norm_num at this
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hc : (-Complex.I * (Complex.I : ℂ) ^ 3) = ((-1 : ℤ) : ℂ) := by
        have h4 : (-Complex.I * (Complex.I : ℂ) ^ 3) = -(Complex.I ^ 2) ^ 2 := by ring
        rw [h4, Complex.I_sq]
        norm_num
      rw [hc]

/-! ### 2. Normalized projective (anti-)commutator sets and nested commutativity -/

/-- Set-level normalized anti-commutator `{A, B} := {u + v | u ∈ A, v ∈ B, ω(u, v) = 0}`. -/
def setAntiComm {n : ℕ} (A B : Set (SympVec n)) : Set (SympVec n) :=
  {w | ∃ u ∈ A, ∃ v ∈ B, sympOmega u v = 0 ∧ u + v = w}

/-- Set-level normalized commutator `[A, B] := {u + v | u ∈ A, v ∈ B, ω(u, v) = 1}`. -/
def setComm {n : ℕ} (A B : Set (SympVec n)) : Set (SympVec n) :=
  {w | ∃ u ∈ A, ∃ v ∈ B, sympOmega u v = 1 ∧ u + v = w}

@[simp]
theorem mem_setAntiComm_iff {n : ℕ} (A B : Set (SympVec n)) (w : SympVec n) :
    w ∈ setAntiComm A B ↔ ∃ u ∈ A, ∃ v ∈ B, sympOmega u v = 0 ∧ u + v = w := by
  rfl

@[simp]
theorem mem_setComm_iff {n : ℕ} (A B : Set (SympVec n)) (w : SympVec n) :
    w ∈ setComm A B ↔ ∃ u ∈ A, ∃ v ∈ B, sympOmega u v = 1 ∧ u + v = w := by
  rfl

/-- Two composite Hermitian Pauli operators `hermPauli (∑ i, v i)` and `hermPauli (∑ j, w j)`
commute if and only if the double sum of pairwise symplectic pairings `sympOmega (v i) (w j)`
vanishes in `ZMod 2`. -/
theorem nested_commutativity {n m r : ℕ} (v : Fin m → SympVec n) (w : Fin r → SympVec n) :
    Commute (hermPauli (∑ i : Fin m, v i)) (hermPauli (∑ j : Fin r, w j)) ↔
      ∑ i : Fin m, ∑ j : Fin r, sympOmega (v i) (w j) = 0 := by
  rw [commute_hermPauli_iff]
  have hsum : sympOmega (∑ i : Fin m, v i) (∑ j : Fin r, w j) =
      ∑ i : Fin m, ∑ j : Fin r, sympOmega (v i) (w j) := by
    rw [← sympOmegaBilin_apply, map_sum]
    simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, sympOmegaBilin_apply]
    exact Finset.sum_comm
  rw [hsum]

private lemma hermPauli_list_prod_phase {n : ℕ} (L : List (SympVec n)) :
    ∃ r : ZMod 4, (L.map hermPauli).prod = (Complex.I ^ r.val) • hermPauli L.sum := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons u tl ih =>
    obtain ⟨r₁, hr₁⟩ := ih
    obtain ⟨r₂, hr₂⟩ := hermPauli_mul_phase u tl.sum
    refine ⟨r₁ + r₂, ?_⟩
    rw [List.map_cons, List.prod_cons, List.sum_cons, hr₁, mul_smul_comm, hr₂, smul_smul,
      ← pow_add, ZMod.val_add, complex_I_pow_mod_four]

/-- Matrix-product form of nested commutativity: the ordered matrix products
`∏ i, hermPauli (v i)` and `∏ j, hermPauli (w j)` commute if and only if
`∑ i, ∑ j, sympOmega (v i) (w j) = 0`. -/
theorem nested_commutativity_prod {n m r : ℕ} (v : Fin m → SympVec n) (w : Fin r → SympVec n) :
    Commute ((List.ofFn fun i : Fin m ↦ hermPauli (v i)).prod)
        ((List.ofFn fun j : Fin r ↦ hermPauli (w j)).prod) ↔
      ∑ i : Fin m, ∑ j : Fin r, sympOmega (v i) (w j) = 0 := by
  have hmap_v : (List.ofFn fun i : Fin m ↦ hermPauli (v i)) = (List.ofFn v).map hermPauli := by
    rw [List.map_ofFn]; rfl
  have hmap_w : (List.ofFn fun j : Fin r ↦ hermPauli (w j)) = (List.ofFn w).map hermPauli := by
    rw [List.map_ofFn]; rfl
  obtain ⟨r₁, hr₁⟩ := hermPauli_list_prod_phase (List.ofFn v)
  obtain ⟨r₂, hr₂⟩ := hermPauli_list_prod_phase (List.ofFn w)
  rw [hmap_v, hmap_w, hr₁, hr₂, List.sum_ofFn, List.sum_ofFn, ← nested_commutativity v w]
  have hc₁ : (Complex.I : ℂ) ^ r₁.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hc₂ : (Complex.I : ℂ) ^ r₂.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  constructor
  · intro h
    have heq : ((Complex.I : ℂ) ^ r₁.val * (Complex.I : ℂ) ^ r₂.val) •
        (hermPauli (∑ i, v i) * hermPauli (∑ j, w j)) =
        ((Complex.I : ℂ) ^ r₁.val * (Complex.I : ℂ) ^ r₂.val) •
        (hermPauli (∑ j, w j) * hermPauli (∑ i, v i)) := by
      have h' : (Complex.I ^ r₁.val • hermPauli (∑ i, v i)) *
          (Complex.I ^ r₂.val • hermPauli (∑ j, w j)) =
          (Complex.I ^ r₂.val • hermPauli (∑ j, w j)) *
          (Complex.I ^ r₁.val • hermPauli (∑ i, v i)) := h.eq
      rwa [smul_mul_smul_comm, smul_mul_smul_comm,
        mul_comm ((Complex.I : ℂ) ^ r₂.val) ((Complex.I : ℂ) ^ r₁.val)] at h'
    exact smul_right_injective _ (mul_ne_zero hc₁ hc₂) heq
  · intro h
    exact (h.smul_left _).smul_right _

/-- Commutant `C(u) = {v ∈ \widetilde{\mathcal{P}}_n | ω(u, v) = 0}`. -/
def pauliCommutant {n : ℕ} (u : SympVec n) : Finset (SympVec n) :=
  Finset.univ.filter fun v ↦ sympOmega u v = 0

/-- Subset commutant `C_S(u) = C(u) ∩ S`. -/
def subsetCommutant {n : ℕ} (S : Finset (SympVec n)) (u : SympVec n) : Finset (SympVec n) :=
  S.filter fun v ↦ sympOmega u v = 0

@[simp]
theorem mem_pauliCommutant_iff {n : ℕ} (u v : SympVec n) :
    v ∈ pauliCommutant u ↔ sympOmega u v = 0 := by
  simp [pauliCommutant]

@[simp]
theorem mem_subsetCommutant_iff {n : ℕ} (S : Finset (SympVec n)) (u v : SympVec n) :
    v ∈ subsetCommutant S u ↔ v ∈ S ∧ sympOmega u v = 0 := by
  simp [subsetCommutant]

theorem card_sympVec (n : ℕ) : Fintype.card (SympVec n) = 4 ^ n := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← mul_pow]
  norm_num

theorem card_pauliCommutant_ne_zero {n : ℕ} (hn : 1 ≤ n) {u : SympVec n} (hu : u ≠ 0) :
    (pauliCommutant u).card = 2 * 4 ^ (n - 1) := by
  have hne : ∃ v : SympVec n, sympOmega u v = 1 := by
    by_contra hnone
    push Not at hnone
    apply hu
    apply sympOmega_nondegenerate
    intro v
    exact (zmod2_eq_zero_or_one (sympOmega u v)).resolve_right (hnone v)
  obtain ⟨v₀, hv₀⟩ := hne
  let f : SympVec n ≃ SympVec n :=
    { toFun := (· + v₀)
      invFun := (· + v₀)
      left_inv := fun x ↦ by
        ext i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
      right_inv := fun x ↦ by
        ext i <;> simp [add_assoc, CharTwo.add_self_eq_zero] }
  let anti : Finset (SympVec n) := Finset.univ.filter fun v ↦ sympOmega u v = 1
  have hbij : (pauliCommutant u).card = anti.card := by
    refine Finset.card_bij (fun x _ ↦ x + v₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliCommutant, anti] at hx ⊢
      rw [sympOmega_add_right, hx, hv₀, zero_add]
    · intro x₁ _ x₂ _ h
      exact f.injective h
    · intro y hy
      refine ⟨y + v₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliCommutant, anti] at hy ⊢
        rw [sympOmega_add_right, hy, hv₀]
        decide
      · exact f.right_inv y
  have hdisj : Disjoint (pauliCommutant u) anti := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [pauliCommutant, anti, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rw [hx₁] at hx₂
    exact zero_ne_one hx₂
  have hunion : pauliCommutant u ∪ anti = Finset.univ := by
    ext x
    simp only [Finset.mem_union, pauliCommutant, anti, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact zmod2_eq_zero_or_one (sympOmega u x)
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hbij, Finset.card_univ, card_sympVec,
    ← two_mul] at htot
  have hpow : 4 ^ n = 4 * 4 ^ (n - 1) := by
    have hn' : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn', pow_succ']
  rw [hpow] at htot
  omega

/-! ### 3. Abelian and maximal Abelian subgroups -/

/-- A subspace `A : Submodule (ZMod 2) (SympVec n)` is Abelian (isotropic)
if the symplectic form `ω` vanishes identically on `A`. -/
def IsAbelianSubgroup {n : ℕ} (A : Submodule (ZMod 2) (SympVec n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, sympOmega u v = 0

/-- A subspace `A` is maximal Abelian (Lagrangian) if it is Abelian and has
$\mathbb{Z}_2$-dimension equal to `n`. -/
def IsMaxAbelian {n : ℕ} (A : Submodule (ZMod 2) (SympVec n)) : Prop :=
  IsAbelianSubgroup A ∧ Module.finrank (ZMod 2) A = n

theorem finrank_sympVec (n : ℕ) : Module.finrank (ZMod 2) (SympVec n) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]

/-- Canonical $X$-type subgroup $A_X = \langle X_i \rangle_{i=1}^n$. -/
def stdAX (n : ℕ) : Submodule (ZMod 2) (SympVec n) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin n ↦ (Pi.single i 1, 0))

/-- Canonical $Z$-type subgroup $A_Z = \langle Z_i \rangle_{i=1}^n$. -/
def stdAZ (n : ℕ) : Submodule (ZMod 2) (SympVec n) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin n ↦ (0, Pi.single i 1))

theorem mem_stdAX_iff {n : ℕ} (v : SympVec n) : v ∈ stdAX n ↔ v.2 = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      rfl
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · intro hv
    have hdec : v = ∑ i : Fin n, v.1 i • (Pi.single i 1, (0 : PauliVec n)) := by
      ext j
      · rw [Prod.fst_sum, Finset.sum_apply]
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
        simp
      · rw [Prod.snd_sum, Finset.sum_apply]; simp [hv]
    rw [hdec]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem mem_stdAZ_iff {n : ℕ} (v : SympVec n) : v ∈ stdAZ n ↔ v.1 = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      rfl
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · intro hv
    have hdec : v = ∑ i : Fin n, v.2 i • ((0 : PauliVec n), Pi.single i 1) := by
      ext j
      · rw [Prod.fst_sum, Finset.sum_apply]; simp [hv]
      · rw [Prod.snd_sum, Finset.sum_apply]
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
        simp
    rw [hdec]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem stdAX_inf_stdAZ (n : ℕ) : stdAX n ⊓ stdAZ n = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hX, hZ⟩
  change v ∈ stdAX n at hX
  change v ∈ stdAZ n at hZ
  rw [mem_stdAX_iff] at hX
  rw [mem_stdAZ_iff] at hZ
  exact Prod.ext hZ hX

theorem stdAX_sup_stdAZ (n : ℕ) : stdAX n ⊔ stdAZ n = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hsum : v = (v.1, 0) + (0, v.2) := by ext i <;> simp
  rw [hsum]
  exact Submodule.add_mem_sup ((mem_stdAX_iff _).mpr rfl) ((mem_stdAZ_iff _).mpr rfl)

theorem isMaxAbelian_stdAX (n : ℕ) : IsMaxAbelian (stdAX n) := by
  constructor
  · intro u hu v hv
    rw [mem_stdAX_iff] at hu hv
    simp [sympOmega_def, hu, hv]
  · let e : stdAX n ≃ₗ[ZMod 2] PauliVec n :=
      { toFun := fun v ↦ v.1.1
        invFun := fun x ↦ ⟨(x, 0), (mem_stdAX_iff _).mpr rfl⟩
        left_inv := fun v ↦ Subtype.ext (Prod.ext rfl ((mem_stdAX_iff v.1).mp v.2).symm)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem isMaxAbelian_stdAZ (n : ℕ) : IsMaxAbelian (stdAZ n) := by
  constructor
  · intro u hu v hv
    rw [mem_stdAZ_iff] at hu hv
    simp [sympOmega_def, hu, hv]
  · let e : stdAZ n ≃ₗ[ZMod 2] PauliVec n :=
      { toFun := fun v ↦ v.1.2
        invFun := fun z ↦ ⟨(0, z), (mem_stdAZ_iff _).mpr rfl⟩
        left_inv := fun v ↦ Subtype.ext (Prod.ext ((mem_stdAZ_iff v.1).mp v.2).symm rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem IsAbelianSubgroup.apply {n : ℕ} {A : Submodule (ZMod 2) (SympVec n)}
    (h : IsAbelianSubgroup A) {u v : SympVec n} (hu : u ∈ A) (hv : v ∈ A) :
    sympOmega u v = 0 :=
  h u hu v hv

theorem isAbelianSubgroup_iff {n : ℕ} (A : Submodule (ZMod 2) (SympVec n)) :
    IsAbelianSubgroup A ↔ ∀ u ∈ A, ∀ v ∈ A, sympOmega u v = 0 := by
  rfl

theorem IsMaxAbelian.abelian {n : ℕ} {A : Submodule (ZMod 2) (SympVec n)}
    (h : IsMaxAbelian A) {u v : SympVec n} (hu : u ∈ A) (hv : v ∈ A) :
    sympOmega u v = 0 :=
  h.1 u hu v hv

theorem IsMaxAbelian.finrank {n : ℕ} {A : Submodule (ZMod 2) (SympVec n)}
    (h : IsMaxAbelian A) : Module.finrank (ZMod 2) A = n :=
  h.2

theorem isMaxAbelian_iff {n : ℕ} (A : Submodule (ZMod 2) (SympVec n)) :
    IsMaxAbelian A ↔ IsAbelianSubgroup A ∧ Module.finrank (ZMod 2) A = n := by
  rfl

end Papers.arxiv_2607_24987
