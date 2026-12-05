module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.Circuits
public import Papers.arxiv_2608_13528.MainTheorems

/-!
# The Symplectic Subgroup and Generators (Section 3.2 of `arXiv:2608.13528`)

This module defines the canonical symplectic form `Ω_Sp = i Y ⊗ I_{2^{n-1}}`, the compact
symplectic subgroup `Sp(2^{n-1}) ≤ U(2^n)`, its maximally entangled invariant state
`|Ψ_Sp⟩ = (I ⊗ Ω_Sp) |Φ_d⟩`, and the explicit symplectic generators used to evaluate the
symplectic Pauli OTOC in `Papers.arxiv_2608_13528.Symplectic`.

## Main definitions

* `Papers.arxiv_2608_13528.symplecticForm`: the canonical `2^n × 2^n` symplectic form
  `Ω_Sp = i Y ⊗ I_{2^{n-1}}` (`main.tex:965`).
* `Papers.arxiv_2608_13528.symplecticSubgroup`: the compact symplectic subgroup
  `Sp(2^{n-1}) = {W ∈ U(2^n) : W Ω_Sp Wᵀ = Ω_Sp}` (`main.tex:961–964`).
* `Papers.arxiv_2608_13528.symplecticInvariantState`: the maximally entangled `Sp(2^{n-1})`-
  invariant state `|Ψ_Sp⟩ = (I ⊗ Ω_Sp) |Φ_d⟩` (`main.tex:967`).

## Main results

* `Papers.arxiv_2608_13528.isClosed_symplecticSubgroup`,
  `Papers.arxiv_2608_13528.isMaximallyEntangled_symplecticInvariantState`,
  `Papers.arxiv_2608_13528.symplecticInvariantState_invariant`: compactness, maximal entanglement,
  and `W ⊗ W`-invariance of `|Ψ_Sp⟩`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix Cslib.Quantum Cslib.BitString Finset
open scoped Kronecker BigOperators

/-! ### Canonical symplectic form `Ω_Sp`, subgroup `Sp(2^{n-1})`, and invariant state -/

/-- Flip the first qubit bit of a basis bitstring `x : Fin n → Bool`. -/
def spFlip {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))

/-- Sign factor `s(x) = (-1)^{x_0} ∈ {±1}` attached to the first qubit bit of `x`. -/
def spSign {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : ℂ :=
  if x ⟨0, by omega⟩ then -1 else 1

theorem spSign_apply {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    spSign hn x = if x ⟨0, by omega⟩ then -1 else 1 := by rfl

theorem spFlip_apply_zero {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    spFlip hn x ⟨0, by omega⟩ = !(x ⟨0, by omega⟩) := by
  simp [spFlip]

theorem spFlip_apply_ne {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) {k : Fin n}
    (hk : k ≠ ⟨0, by omega⟩) : spFlip hn x k = x k := by
  simp [spFlip, hk]

theorem spFlip_spFlip {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    spFlip hn (spFlip hn x) = x := by
  ext k
  by_cases hk : k = ⟨0, by omega⟩
  · subst hk; simp [spFlip]
  · simp [spFlip, hk]

theorem spFlip_ne {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    spFlip hn x ≠ x := by
  intro h
  have h0 := congr_fun h ⟨0, by omega⟩
  rw [spFlip_apply_zero] at h0
  cases hx : x ⟨0, by omega⟩ <;> simp [hx] at h0

theorem spFlip_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (spFlip hn) :=
  Function.LeftInverse.injective (spFlip_spFlip hn)

theorem spFlip_eq_iff {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → Bool) :
    spFlip hn x = y ↔ x = spFlip hn y := by
  constructor
  · rintro rfl; exact (spFlip_spFlip hn _).symm
  · rintro rfl; exact spFlip_spFlip hn _

theorem spSign_spFlip {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    spSign hn (spFlip hn x) = -spSign hn x := by
  simp only [spSign, spFlip_apply_zero]
  cases x ⟨0, by omega⟩ <;> simp

theorem spSign_mul_self {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    spSign hn x * spSign hn x = 1 := by
  simp only [spSign]
  cases x ⟨0, by omega⟩ <;> simp

theorem spSign_star {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    star (spSign hn x) = spSign hn x := by
  simp only [spSign]
  cases x ⟨0, by omega⟩ <;> simp

theorem spSign_mul_spSign_spFlip {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    spSign hn x * spSign hn (spFlip hn x) = -1 := by
  rw [spSign_spFlip, mul_neg, spSign_mul_self]

/-- **Canonical symplectic form `Ω_Sp = i Y ⊗ I_{2^{n-1}}`** (`main.tex:965`), realized via
`i Y_0 = - X_0 Z_0`. -/
noncomputable def symplecticForm (n : ℕ) (hn : 1 ≤ n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  -pauliString (Pi.single (⟨0, by omega⟩ : Fin n) true)
    (Pi.single (⟨0, by omega⟩ : Fin n) true)

private theorem symplecticForm_apply {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → Bool) :
    symplecticForm n hn x y = if y = spFlip hn x then spSign hn x else 0 := by
  let q0 : Fin n := ⟨0, by omega⟩
  have hxy_sym : (y = x + Pi.single q0 true) ↔ (x = y + Pi.single q0 true) := by
    constructor <;> intro h <;> ext k <;> have hk := congr_fun h k <;> rw [Pi.add_apply] at hk ⊢
    · revert hk; cases x k <;> cases y k <;> cases (Pi.single q0 true : Fin n → Bool) k <;> decide
    · revert hk; cases x k <;> cases y k <;> cases (Pi.single q0 true : Fin n → Bool) k <;> decide
  have hpauli : pauliString (Pi.single q0 true) (Pi.single q0 true) x y =
      if x = y + Pi.single q0 true then (signVal (y ⬝ᵥ Pi.single q0 true) : ℂ) else 0 := by
    rw [pauliString, Matrix.mul_apply]
    rw [Finset.sum_eq_single y (fun k _ hk ↦ by simp [pauliZPow_apply, hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [pauliXPow_apply, pauliZPow_apply, ↓reduceIte]
    have hdot_eq : (Pi.single q0 true : Fin n → Bool) ⬝ᵥ y = y ⬝ᵥ Pi.single q0 true :=
      dotProduct_comm _ _
    rw [hdot_eq]
    by_cases h1 : y = x + Pi.single q0 true <;> by_cases h2 : x = y + Pi.single q0 true
    · simp only [eq_true h1, eq_true h2, ↓reduceIte, one_mul]
    · exact (h2 (hxy_sym.mp h1)).elim
    · exact (h1 (hxy_sym.mpr h2)).elim
    · simp only [eq_false h1, eq_false h2, ↓reduceIte, zero_mul]
  have hiff : (x = y + Pi.single q0 true) ↔ (y = spFlip hn x) := by
    constructor
    · intro h
      ext k
      have hk := congr_fun h k
      rw [Pi.add_apply] at hk
      by_cases h0 : k = q0
      · subst h0
        simp only [Pi.single_eq_same] at hk
        rw [spFlip_apply_zero, hk]
        cases y q0 <;> rfl
      · simp only [Pi.single_eq_of_ne h0] at hk
        rw [spFlip_apply_ne hn x h0, hk]
        cases y k <;> rfl
    · intro h
      ext k
      have hk := congr_fun h k
      rw [Pi.add_apply]
      by_cases h0 : k = q0
      · subst h0
        simp only [Pi.single_eq_same]
        rw [hk, spFlip_apply_zero]
        cases x q0 <;> rfl
      · simp only [Pi.single_eq_of_ne h0]
        rw [hk, spFlip_apply_ne hn x h0]
        cases x k <;> rfl
  have hdot : y ⬝ᵥ Pi.single q0 true = y q0 := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single q0 (fun k _ hk ↦ by
        simp only [Pi.single_eq_of_ne hk]; cases y k <;> rfl)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Pi.single_eq_same]
    cases y q0 <;> rfl
  rw [symplecticForm, Matrix.neg_apply, hpauli, hdot]
  by_cases hx : x = y + Pi.single q0 true <;> by_cases hy : y = spFlip hn x
  · simp only [eq_true hx, eq_true hy, ↓reduceIte]
    rw [hy, spFlip_apply_zero, spSign]
    cases x q0 <;> simp [signVal_false, signVal_true]
  · exact (hy (hiff.mp hx)).elim
  · exact (hx (hiff.mpr hy)).elim
  · simp only [eq_false hx, eq_false hy, ↓reduceIte, neg_zero]

theorem symplecticForm_transpose {n : ℕ} (hn : 1 ≤ n) :
    (symplecticForm n hn)ᵀ = -symplecticForm n hn := by
  ext x y
  rw [transpose_apply, Matrix.neg_apply, symplecticForm_apply, symplecticForm_apply]
  by_cases h : y = spFlip hn x
  · subst h
    simp only [spFlip_spFlip, ↓reduceIte, spSign_spFlip]
  · have h' : x ≠ spFlip hn y := fun hx ↦ h ((spFlip_eq_iff hn x y).mpr hx).symm
    simp [h, h']

theorem symplecticForm_conjTranspose {n : ℕ} (hn : 1 ≤ n) :
    (symplecticForm n hn)ᴴ = -symplecticForm n hn := by
  ext x y
  rw [conjTranspose_apply, Matrix.neg_apply, symplecticForm_apply, symplecticForm_apply]
  by_cases h : y = spFlip hn x
  · subst h
    simp only [spFlip_spFlip, ↓reduceIte, spSign_spFlip, star_neg, spSign_star]
  · have h' : x ≠ spFlip hn y := fun hx ↦ h ((spFlip_eq_iff hn x y).mpr hx).symm
    simp [h, h']

theorem symplecticForm_mul_self {n : ℕ} (hn : 1 ≤ n) :
    symplecticForm n hn * symplecticForm n hn = -1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (spFlip hn x)
    (fun k _ hk ↦ by rw [symplecticForm_apply]; simp [hk])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [symplecticForm_apply, symplecticForm_apply]
  simp only [↓reduceIte, spFlip_spFlip]
  by_cases hxy : x = y
  · subst hxy; simp [spSign_mul_spSign_spFlip]
  · simp [hxy, Ne.symm hxy]

theorem symplecticForm_mem_unitaryGroup {n : ℕ} (hn : 1 ≤ n) :
    symplecticForm n hn ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, symplecticForm_conjTranspose, Matrix.mul_neg,
    symplecticForm_mul_self, neg_neg]

/-- **The compact symplectic subgroup `Sp(2^{n-1}) = {W ∈ U(2^n) : W Ω_Sp Wᵀ = Ω_Sp}`**
(`main.tex:961–964`). -/
noncomputable def symplecticSubgroup (n : ℕ) (hn : 1 ≤ n) :
    Subgroup (unitaryGroup (Fin n → Bool) ℂ) where
  carrier := {W | (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * symplecticForm n hn *
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ = symplecticForm n hn}
  one_mem' := by simp
  mul_mem' {W₁ W₂} h₁ h₂ := by
    let M₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W₁
    let M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W₂
    have hm₁ : M₁ * symplecticForm n hn * M₁ᵀ = symplecticForm n hn := h₁
    have hm₂ : M₂ * symplecticForm n hn * M₂ᵀ = symplecticForm n hn := h₂
    change (M₁ * M₂) * symplecticForm n hn * (M₁ * M₂)ᵀ = symplecticForm n hn
    rw [transpose_mul]
    calc
      (M₁ * M₂) * symplecticForm n hn * (M₂ᵀ * M₁ᵀ)
        = M₁ * (M₂ * symplecticForm n hn * M₂ᵀ) * M₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = M₁ * symplecticForm n hn * M₁ᵀ := by rw [hm₂]
      _ = symplecticForm n hn := hm₁
  inv_mem' {W} hW := by
    let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W
    have hM : M * symplecticForm n hn * Mᵀ = symplecticForm n hn := hW
    have hMM : Mᴴ * M = 1 := (mem_unitaryGroup_iff').mp W.prop
    have hMT : Mᵀ * (Mᴴ)ᵀ = 1 := by rw [← transpose_mul, hMM, transpose_one]
    change Mᴴ * symplecticForm n hn * (Mᴴ)ᵀ = symplecticForm n hn
    calc
      Mᴴ * symplecticForm n hn * (Mᴴ)ᵀ
        = Mᴴ * (M * symplecticForm n hn * Mᵀ) * (Mᴴ)ᵀ := by rw [hM]
      _ = (Mᴴ * M) * symplecticForm n hn * (Mᵀ * (Mᴴ)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = symplecticForm n hn := by rw [hMM, hMT, Matrix.one_mul, Matrix.mul_one]

theorem isClosed_symplecticSubgroup (n : ℕ) (hn : 1 ≤ n) :
    IsClosed (symplecticSubgroup n hn : Set (unitaryGroup (Fin n → Bool) ℂ)) := by
  have hval : ∀ i j, Continuous fun W : unitaryGroup (Fin n → Bool) ℂ ↦
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j := fun i j ↦
    ((continuous_apply j).comp
      ((continuous_apply i : Continuous fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦ M i).comp
        continuous_subtype_val))
  have heq : (symplecticSubgroup n hn : Set (unitaryGroup (Fin n → Bool) ℂ)) =
      ⋂ i, ⋂ j, {W : unitaryGroup (Fin n → Bool) ℂ |
        ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * symplecticForm n hn *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ) i j =
          symplecticForm n hn i j} := by
    ext W
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i j ↦ congr_fun (congr_fun h i) j, fun h ↦ by ext i j; exact h i j⟩
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
  simp only [Matrix.mul_apply, transpose_apply]
  refine continuous_finsetSum _ fun a _ ↦ ?_
  refine (continuous_finsetSum _ fun b _ ↦ ?_).mul (hval j a)
  exact (hval i b).mul continuous_const

instance compactSpace_symplecticSubgroup (n : ℕ) (hn : 1 ≤ n) :
    CompactSpace (symplecticSubgroup n hn) :=
  isCompact_iff_compactSpace.mp (isClosed_symplecticSubgroup n hn).isCompact

/-- **The symplectic invariant state `|Ψ_Sp⟩ = (I ⊗ Ω_Sp) |Φ_d⟩`** (`main.tex:967`). -/
noncomputable def symplecticInvariantState (n : ℕ) (hn : 1 ≤ n) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2 (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ symplecticForm n hn) *ᵥ
    (maxEntangled (Fin n → Bool)).ofLp)

theorem isMaximallyEntangled_symplecticInvariantState (n : ℕ) (hn : 1 ≤ n) :
    IsMaximallyEntangled (symplecticInvariantState n hn) :=
  isMaximallyEntangled_one_kronecker_unitary (symplecticForm_mem_unitaryGroup hn)

/-- Every `W ∈ Sp(2^{n-1})` leaves `|Ψ_Sp⟩` invariant under `W ⊗ W` (`main.tex:967`). -/
theorem symplecticInvariantState_invariant (n : ℕ) (hn : 1 ≤ n)
    (W : symplecticSubgroup n hn) :
    adMatrix ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      (pureState (symplecticInvariantState n hn)) =
      pureState (symplecticInvariantState n hn) := by
  let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W
  have hM : M * symplecticForm n hn * Mᵀ = symplecticForm n hn := W.prop
  have hvec : (M ⊗ₖ M) *ᵥ (symplecticInvariantState n hn).ofLp =
      (symplecticInvariantState n hn).ofLp := by
    change (M ⊗ₖ M) *ᵥ (((1 : Matrix _ _ ℂ) ⊗ₖ symplecticForm n hn) *ᵥ
        (maxEntangled (Fin n → Bool)).ofLp) =
      ((1 : Matrix _ _ ℂ) ⊗ₖ symplecticForm n hn) *ᵥ (maxEntangled (Fin n → Bool)).ofLp
    rw [Matrix.mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]
    conv_lhs => rw [kronecker_mulVec_maxEntangled]
    conv_rhs => rw [kronecker_mulVec_maxEntangled]
    rw [Matrix.one_mul, transpose_mul, symplecticForm_transpose, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, hM]
  rw [adMatrix_apply, ← densityConj_apply, densityConj_pureState]
  congr 1
  ext p
  exact congr_fun hvec p

/-! ### Entry conjugation identity and explicit generators in `Sp(2^{n-1})` -/

private theorem symplecticSubgroup_star_entry {n : ℕ} {hn : 1 ≤ n}
    (W : symplecticSubgroup n hn) (x y : Fin n → Bool) :
    star ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y) =
      spSign hn x * spSign hn y *
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (spFlip hn x) (spFlip hn y) := by
  let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W
  have hM : M * symplecticForm n hn * Mᵀ = symplecticForm n hn := W.prop
  have hMM : Mᴴ * M = 1 := (mem_unitaryGroup_iff').mp W.1.prop
  have hMh : Mᴴ = -(symplecticForm n hn * Mᵀ * symplecticForm n hn) := by
    calc
      Mᴴ = -(Mᴴ * (symplecticForm n hn * symplecticForm n hn)) := by
            rw [symplecticForm_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]
      _ = -(Mᴴ * ((M * symplecticForm n hn * Mᵀ) * symplecticForm n hn)) := by rw [hM]
      _ = -((Mᴴ * M) * symplecticForm n hn * Mᵀ * symplecticForm n hn) := by
            simp only [Matrix.mul_assoc]
      _ = -(symplecticForm n hn * Mᵀ * symplecticForm n hn) := by rw [hMM, Matrix.one_mul]
  have hent := congr_fun (congr_fun hMh y) x
  rw [conjTranspose_apply, Matrix.neg_apply, Matrix.mul_apply] at hent
  rw [Finset.sum_eq_single (spFlip hn x)
    (fun b _ hb ↦ by
      rw [symplecticForm_apply]
      have hne : x ≠ spFlip hn b := fun hx ↦ hb ((spFlip_eq_iff hn x b).mpr hx).symm
      simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)] at hent
  rw [Matrix.mul_apply, Finset.sum_eq_single (spFlip hn y)
    (fun a _ ha ↦ by rw [symplecticForm_apply]; simp [ha])
    (fun h ↦ (h (Finset.mem_univ _)).elim)] at hent
  rw [symplecticForm_apply, symplecticForm_apply, transpose_apply] at hent
  simp only [↓reduceIte, spFlip_spFlip, spSign_spFlip] at hent
  rw [hent]
  ring

/-- Symplectic adjoint-basis element `T_{x, y} = E_{x, y} - s(x) s(y) E_{τy, τx}`. -/
noncomputable def spBasis {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  matrixUnit x y - (spSign hn x * spSign hn y) • matrixUnit (spFlip hn y) (spFlip hn x)

theorem spBasis_apply {n : ℕ} (hn : 1 ≤ n) (x y i j : Fin n → Bool) :
    spBasis hn x y i j =
      (if x = i ∧ y = j then 1 else 0) -
        (spSign hn x * spSign hn y) * (if spFlip hn y = i ∧ spFlip hn x = j then 1 else 0) := by
  simp [spBasis, matrixUnit_apply]

theorem adMatrix_spBasis_apply {n : ℕ} {hn : 1 ≤ n} (W : symplecticSubgroup n hn)
    (x y k l : Fin n → Bool) :
    let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W
    adMatrix M (spBasis hn x y) k l =
      M k x * star (M l y) -
        spSign hn k * spSign hn l * (M (spFlip hn l) x * star (M (spFlip hn k) y)) := by
  intro M
  have hmu : ∀ a b : Fin n → Bool, adMatrix M (matrixUnit a b) k l = M k a * star (M l b) := by
    intro a b
    rw [adMatrix_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by
      have : (M * matrixUnit a b) k c = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun d _ ↦ by simp [matrixUnit_apply, Ne.symm hc]
      rw [this, zero_mul]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_eq_single a
      (fun d _ hd ↦ by simp [matrixUnit_apply, Ne.symm hd])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [matrixUnit_apply]
  rw [spBasis, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmu, hmu]
  have h1 : M k (spFlip hn y) =
      -spSign hn k * spSign hn y * star (M (spFlip hn k) y) := by
    have h := congrArg star (symplecticSubgroup_star_entry W k (spFlip hn y))
    simp only [star_star, star_mul', star_neg, spSign_star, spSign_spFlip, spFlip_spFlip] at h
    dsimp only [M]
    rw [h]; ring
  have h2 : star (M l (spFlip hn x)) = -spSign hn l * spSign hn x * M (spFlip hn l) x := by
    have h := symplecticSubgroup_star_entry W l (spFlip hn x)
    simp only [spSign_spFlip, spFlip_spFlip] at h
    dsimp only [M]
    rw [h]; ring
  rw [h1, h2]
  have hsx : spSign hn x * spSign hn x = 1 := spSign_mul_self hn x
  have hsy : spSign hn y * spSign hn y = 1 := spSign_mul_self hn y
  calc
    M k x * star (M l y) -
        spSign hn x * spSign hn y *
          ((-spSign hn k * spSign hn y * star (M (spFlip hn k) y)) *
            (-spSign hn l * spSign hn x * M (spFlip hn l) x))
      = M k x * star (M l y) -
          (spSign hn x * spSign hn x) * (spSign hn y * spSign hn y) *
            (spSign hn k * spSign hn l * (M (spFlip hn l) x * star (M (spFlip hn k) y))) := by ring
    _ = M k x * star (M l y) -
          spSign hn k * spSign hn l * (M (spFlip hn l) x * star (M (spFlip hn k) y)) := by
          rw [hsx, hsy, one_mul, one_mul]

/-- Diagonal symplectic phase gate `diag(θ)` with `|θ(z)| = 1` and `θ(τz) = star (θ(z))`. -/
noncomputable def spPhase {n : ℕ} (hn : 1 ≤ n) (θ : (Fin n → Bool) → ℂ)
    (hnorm : ∀ z, star (θ z) * θ z = 1) (hpair : ∀ z, θ (spFlip hn z) = star (θ z)) :
    symplecticSubgroup n hn :=
  let D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.diagonal θ
  have hDU : D ∈ unitaryGroup (Fin n → Bool) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i
      (fun k _ hk ↦ by simp [D, Matrix.diagonal_apply, hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hij : i = j
    · subst hij
      simp only [D, conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      simpa only [Complex.star_def] using hnorm i
    · simp [D, conjTranspose_apply, hij]
  have hDsp : D * symplecticForm n hn * Dᵀ = symplecticForm n hn := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun b _ hb ↦ by simp [D, transpose_apply, Ne.symm hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun a _ ha ↦ by simp [D, Ne.symm ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [D, transpose_apply, Matrix.diagonal_apply, ↓reduceIte, symplecticForm_apply]
    split_ifs with h
    · subst h
      rw [hpair i]
      calc
        θ i * spSign hn i * star (θ i) = (star (θ i) * θ i) * spSign hn i := by ring
        _ = spSign hn i := by rw [hnorm, one_mul]
    · simp
  ⟨⟨D, hDU⟩, hDsp⟩

theorem adMatrix_spPhase_spBasis {n : ℕ} {hn : 1 ≤ n} (θ : (Fin n → Bool) → ℂ)
    (hnorm : ∀ z, star (θ z) * θ z = 1) (hpair : ∀ z, θ (spFlip hn z) = star (θ z))
    (x y : Fin n → Bool) :
    adMatrix ((spPhase hn θ hnorm hpair : symplecticSubgroup n hn) : Matrix _ _ ℂ)
        (spBasis hn x y) =
      (θ x * star (θ y)) • spBasis hn x y := by
  ext i j
  rw [adMatrix_spBasis_apply, Matrix.smul_apply, smul_eq_mul, spBasis_apply]
  have hD : ∀ a b, ((spPhase hn θ hnorm hpair : symplecticSubgroup n hn) : Matrix _ _ ℂ) a b =
      if a = b then θ a else 0 := fun a b ↦ Matrix.diagonal_apply θ a b
  simp only [hD]
  by_cases h1 : i = x ∧ j = y
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h2 : spFlip hn j = i ∧ spFlip hn i = j
    · obtain ⟨h21, h22⟩ := h2
      simp only [h21, h22, ↓reduceIte, and_self]
      ring
    · have hne : spFlip hn j ≠ i ∨ spFlip hn i ≠ j := not_and_or.mp h2
      rcases hne with hne | hne
      · simp only [↓reduceIte, hne, false_and, zero_mul, mul_zero, sub_zero, and_self, mul_one]
      · simp only [↓reduceIte, hne, and_false, star_zero, mul_zero, sub_zero, and_self, mul_one]
  · have h1' : ¬ (x = i ∧ y = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
    have hfirst : (if i = x then θ i else 0) * star (if j = y then θ j else 0) = 0 := by
      rcases not_and_or.mp h1 with hne | hne <;> simp [hne]
    by_cases h2 : spFlip hn y = i ∧ spFlip hn x = j
    · obtain ⟨h21, h22⟩ := h2
      have ha : spFlip hn j = x := by rw [← h22, spFlip_spFlip]
      have hb : spFlip hn i = y := by rw [← h21, spFlip_spFlip]
      have hs : spSign hn i * spSign hn j = spSign hn x * spSign hn y := by
        rw [← h21, ← h22, spSign_spFlip, spSign_spFlip]; ring
      rw [hfirst]
      simp only [h1', ↓reduceIte, ha, hb, h21, h22, and_self, hs]
      ring
    · have hsec : (if spFlip hn j = x then θ (spFlip hn j) else 0) *
          star (if spFlip hn i = y then θ (spFlip hn i) else 0) = 0 := by
        rcases not_and_or.mp h2 with hne | hne
        · have : spFlip hn i ≠ y := fun h ↦ hne (by rw [← h, spFlip_spFlip])
          simp [this]
        · have : spFlip hn j ≠ x := fun h ↦ hne (by rw [← h, spFlip_spFlip])
          simp [this]
      rw [hfirst, hsec]
      simp [h1', h2]

/-- Symplectic 90° swap `J_x ∈ Sp(2^{n-1})` on the pair `{x, τx}` (where `x_0 = false`):
sends `|x⟩ ↦ |τx⟩`, `|τx⟩ ↦ -|x⟩`, and fixes all other basis states. -/
noncomputable def spSwap {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool)
    (hx : x ⟨0, by omega⟩ = false) : symplecticSubgroup n hn :=
  let J : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun i j ↦
    if j = x then (if i = spFlip hn x then 1 else 0)
    else if j = spFlip hn x then (if i = x then -1 else 0)
    else if i = j then 1 else 0
  have hne : x ≠ spFlip hn x := (spFlip_ne hn x).symm
  have hsx : spSign hn x = 1 := by simp [spSign, hx]
  have hstx : spSign hn (spFlip hn x) = -1 := by rw [spSign_spFlip, hsx]
  have hJTJ : Jᵀ * J = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply]
    by_cases hix : i = x
    · subst hix
      rw [Finset.sum_eq_single (spFlip hn i) (fun k _ hk ↦ by simp [J, Matrix.of_apply, hk])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      by_cases hjx : j = i
      · subst hjx; simp [J, Matrix.of_apply]
      · by_cases hjtx : j = spFlip hn i
        · subst hjtx; simp [J, Matrix.of_apply, hne, hne.symm]
        · simp [J, Matrix.of_apply, hjx, hjtx, Ne.symm hjx, Ne.symm hjtx]
    · by_cases hitx : i = spFlip hn x
      · subst hitx
        rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [J, Matrix.of_apply, hne.symm, hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hjx : j = x
        · subst hjx; simp [J, Matrix.of_apply, hne, hne.symm]
        · by_cases hjtx : j = spFlip hn x
          · subst hjtx; simp [J, Matrix.of_apply, hne.symm]
          · simp [J, Matrix.of_apply, hjx, hjtx, Ne.symm hjx, Ne.symm hjtx, hne.symm]
      · rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [J, Matrix.of_apply, hix, hitx, hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hjx : j = x
        · subst hjx; simp [J, Matrix.of_apply, hix, hitx]
        · by_cases hjtx : j = spFlip hn x
          · subst hjtx; simp [J, Matrix.of_apply, hix, hitx]
          · by_cases hij : i = j
            · subst hij; simp [J, Matrix.of_apply, hix, hitx]
            · simp [J, Matrix.of_apply, hix, hitx, hjx, hjtx, hij]
  have hJH : Jᴴ = Jᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    simp only [J, Matrix.of_apply]
    split_ifs <;> simp
  have hJsp : J * symplecticForm n hn * Jᵀ = symplecticForm n hn := by
    ext i j
    rw [Matrix.mul_apply]
    have hrow : ∀ b, (J * symplecticForm n hn) i b =
        J i (spFlip hn b) * spSign hn (spFlip hn b) := by
      intro b
      rw [Matrix.mul_apply, Finset.sum_eq_single (spFlip hn b)
        (fun a _ ha ↦ by
          rw [symplecticForm_apply]
          have : b ≠ spFlip hn a := fun h ↦ ha ((spFlip_eq_iff hn b a).mpr h).symm
          simp [this])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [symplecticForm_apply]
      simp [spFlip_spFlip]
    simp_rw [hrow, transpose_apply]
    by_cases hix : i = x
    · subst hix
      rw [Finset.sum_eq_single i
        (fun b _ hb ↦ by
          have h1 : spFlip hn b ≠ spFlip hn i := fun h ↦ hb (spFlip_injective hn h)
          by_cases hbi : spFlip hn b = i
          · simp [J, Matrix.of_apply, hbi, hne]
          · simp [J, Matrix.of_apply, hbi, h1, Ne.symm hbi])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [J, Matrix.of_apply, hne.symm, ↓reduceIte, hstx, symplecticForm_apply, hsx]
      by_cases hj : j = spFlip hn i
      · subst hj; simp
      · by_cases hji : j = i
        · subst hji; simp [hne]
        · simp [hj]
    · by_cases hitx : i = spFlip hn x
      · subst hitx
        rw [Finset.sum_eq_single (spFlip hn x)
          (fun b _ hb ↦ by
            have h1 : spFlip hn b ≠ x := fun h ↦ hb ((spFlip_eq_iff hn b x).mp h)
            by_cases h2 : spFlip hn b = spFlip hn x
            · simp [J, Matrix.of_apply, h2, hne.symm]
            · simp [J, Matrix.of_apply, h1, h2, Ne.symm h2])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [J, Matrix.of_apply, spFlip_spFlip, ↓reduceIte, hsx, symplecticForm_apply, hstx]
        by_cases hj : j = x
        · subst hj; simp [hne.symm]
        · by_cases hjtx : j = spFlip hn x
          · subst hjtx; simp [hne.symm]
          · simp [hj, hjtx]
      · have hti_x : spFlip hn i ≠ x := fun h ↦ hitx ((spFlip_eq_iff hn i x).mp h)
        have hti_tx : spFlip hn i ≠ spFlip hn x := fun h ↦ hix (spFlip_injective hn h)
        rw [Finset.sum_eq_single (spFlip hn i)
          (fun b _ hb ↦ by
            have hne_i : spFlip hn b ≠ i := fun h ↦ hb ((spFlip_eq_iff hn b i).mp h)
            by_cases h1 : spFlip hn b = x
            · simp [J, Matrix.of_apply, h1, hitx]
            · by_cases h2 : spFlip hn b = spFlip hn x
              · simp [J, Matrix.of_apply, h2, hix, hne.symm]
              · simp [J, Matrix.of_apply, h1, h2, Ne.symm hne_i])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [J, Matrix.of_apply, spFlip_spFlip, hix, hitx, hti_x, hti_tx, ↓reduceIte,
          symplecticForm_apply]
        by_cases hj : j = spFlip hn i
        · subst hj; simp
        · simp [hj]
  ⟨⟨J, by rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hJH]; exact hJTJ⟩, hJsp⟩

theorem spSwap_apply {n : ℕ} {hn : 1 ≤ n} {x : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) (i j : Fin n → Bool) :
    ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) i j =
      if j = x then (if i = spFlip hn x then 1 else 0)
      else if j = spFlip hn x then (if i = x then -1 else 0)
      else if i = j then 1 else 0 := by rfl

theorem adMatrix_spSwap_spBasis_diag {n : ℕ} {hn : 1 ≤ n} {x : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) :
    adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) (spBasis hn x x) =
      -spBasis hn x x := by
  have hne : x ≠ spFlip hn x := (spFlip_ne hn x).symm
  ext i j
  rw [adMatrix_spBasis_apply, Matrix.neg_apply, spBasis_apply]
  simp only [spSwap_apply, ↓reduceIte, spSign_mul_self, one_mul]
  by_cases hi : i = x
  · rw [hi]
    by_cases hj : j = x
    · rw [hj]; simp [hne, hne.symm, spSign_mul_self]
    · by_cases hj' : j = spFlip hn x
      · rw [hj']; simp [hne, hne.symm, spFlip_spFlip]
      · have htj' : spFlip hn j ≠ spFlip hn x := fun h ↦ hj (spFlip_injective hn h)
        simp [hj', Ne.symm hj, Ne.symm hj', htj', hne, hne.symm]
  · by_cases hi' : i = spFlip hn x
    · rw [hi']
      by_cases hj : j = x
      · rw [hj]; simp [hne, hne.symm, spFlip_spFlip]
      · by_cases hj' : j = spFlip hn x
        · rw [hj']; simp [hne, spSign_mul_self, spFlip_spFlip]
        · have htj' : spFlip hn j ≠ spFlip hn x := fun h ↦ hj (spFlip_injective hn h)
          simp [hj', Ne.symm hj, Ne.symm hj', htj', hne, spFlip_spFlip]
    · have hti' : spFlip hn i ≠ spFlip hn x := fun h ↦ hi (spFlip_injective hn h)
      simp [hi', Ne.symm hi, Ne.symm hi', hti']

theorem adMatrix_spSwap_spBasis_diag_other {n : ℕ} {hn : 1 ≤ n} {x y : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) (hyx : y ≠ x) (hytx : y ≠ spFlip hn x) :
    adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) (spBasis hn y y) =
      spBasis hn y y := by
  ext i j
  rw [adMatrix_spBasis_apply, spBasis_apply]
  simp only [spSwap_apply, hyx, hytx, ↓reduceIte, spSign_mul_self, one_mul]
  by_cases hi : i = y
  · rw [hi]
    by_cases hj : j = y
    · rw [hj]; simp [spFlip_ne hn y]
    · by_cases hj' : j = spFlip hn y
      · rw [hj']; simp [spFlip_ne hn y, (spFlip_ne hn y).symm, spFlip_spFlip]
      · have htj : spFlip hn j ≠ y := fun h ↦ hj' ((spFlip_eq_iff hn j y).mp h)
        simp [hj, Ne.symm hj, Ne.symm hj', htj, spFlip_ne hn y]
  · by_cases hi' : i = spFlip hn y
    · rw [hi']
      by_cases hj : j = y
      · rw [hj]; simp [spFlip_ne hn y, (spFlip_ne hn y).symm, spFlip_spFlip]
      · by_cases hj' : j = spFlip hn y
        · rw [hj']; simp [spFlip_ne hn y, (spFlip_ne hn y).symm, spSign_mul_self, spFlip_spFlip]
        · have htj : spFlip hn j ≠ y := fun h ↦ hj' ((spFlip_eq_iff hn j y).mp h)
          simp [hj, Ne.symm hj, Ne.symm hj', htj, spFlip_ne hn y, (spFlip_ne hn y).symm]
    · have hti : spFlip hn i ≠ y := fun h ↦ hi' ((spFlip_eq_iff hn i y).mp h)
      simp [hi, Ne.symm hi, Ne.symm hi', hti]

theorem adMatrix_spSwap_spBasis_flip {n : ℕ} {hn : 1 ≤ n} {x : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) :
    adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ)
        (spBasis hn x (spFlip hn x)) =
      -spBasis hn (spFlip hn x) x := by
  have hne : x ≠ spFlip hn x := (spFlip_ne hn x).symm
  ext i j
  rw [adMatrix_spBasis_apply, Matrix.neg_apply, spBasis_apply]
  simp only [spSwap_apply, hne.symm, ↓reduceIte, spFlip_spFlip, spSign_spFlip]
  by_cases hi : i = spFlip hn x
  · rw [hi]
    by_cases hj : j = x
    · rw [hj]; simp [spFlip_spFlip, spSign_spFlip, spSign_mul_self]; ring
    · have htj : spFlip hn j ≠ spFlip hn x := fun h ↦ hj (spFlip_injective hn h)
      simp [hj, Ne.symm hj, htj, spFlip_spFlip]
  · have hti : spFlip hn i ≠ x := fun h ↦ hi ((spFlip_eq_iff hn i x).mp h)
    simp [hi, Ne.symm hi, hti]

theorem adMatrix_spSwap_spBasis_left {n : ℕ} {hn : 1 ≤ n} {x y : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) (hyx : y ≠ x) (hytx : y ≠ spFlip hn x) :
    adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) (spBasis hn x y) =
      spBasis hn (spFlip hn x) y := by
  have htytx : spFlip hn y ≠ spFlip hn x := fun h ↦ hyx (spFlip_injective hn h)
  ext i j
  rw [adMatrix_spBasis_apply, spBasis_apply]
  simp only [spSwap_apply, hyx, hytx, ↓reduceIte, spFlip_spFlip]
  by_cases hi : i = spFlip hn x
  · rw [hi]
    by_cases hj : j = y
    · rw [hj]; simp [htytx, spFlip_spFlip]
    · simp [hj, Ne.symm hj, hyx.symm, htytx, spFlip_spFlip]
  · by_cases hi' : i = spFlip hn y
    · rw [hi']
      by_cases hj : j = x
      · rw [hj]
        have hs : spSign hn (spFlip hn y) * spSign hn x =
            spSign hn (spFlip hn x) * spSign hn y := by
          rw [spSign_spFlip, spSign_spFlip]; ring
        simp [htytx, htytx.symm, spFlip_spFlip, hs]
      · have htj : spFlip hn j ≠ spFlip hn x := fun h ↦ hj (spFlip_injective hn h)
        simp [Ne.symm hj, htj, htytx, htytx.symm, spFlip_spFlip]
    · have hti : spFlip hn i ≠ y := fun h ↦ hi' ((spFlip_eq_iff hn i y).mp h)
      simp [hi, Ne.symm hi, Ne.symm hi', hti]

theorem adMatrix_spSwap_spBasis_right {n : ℕ} {hn : 1 ≤ n} {x y : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) (hyx : y ≠ x) (hytx : y ≠ spFlip hn x) :
    adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) (spBasis hn y x) =
      spBasis hn y (spFlip hn x) := by
  have htytx : spFlip hn y ≠ spFlip hn x := fun h ↦ hyx (spFlip_injective hn h)
  ext i j
  rw [adMatrix_spBasis_apply, spBasis_apply]
  simp only [spSwap_apply, hyx, hytx, ↓reduceIte, spFlip_spFlip]
  by_cases hi : i = y
  · rw [hi]
    by_cases hj : j = spFlip hn x
    · rw [hj]; simp [htytx, spFlip_spFlip]
    · simp [hj, Ne.symm hj, hyx.symm, htytx]
  · by_cases hi' : i = x
    · rw [hi']
      by_cases hj : j = spFlip hn y
      · rw [hj]
        have hs : spSign hn x * spSign hn (spFlip hn y) =
            spSign hn y * spSign hn (spFlip hn x) := by
          rw [spSign_spFlip, spSign_spFlip]; ring
        simp [hyx, htytx, spFlip_spFlip, hs]
      · have htj : spFlip hn j ≠ y := fun h ↦ hj ((spFlip_eq_iff hn j y).mp h)
        simp [Ne.symm hj, htj, hyx, hyx.symm]
    · have hti : spFlip hn i ≠ spFlip hn x := fun h ↦ hi' (spFlip_injective hn h)
      simp [hi, Ne.symm hi, Ne.symm hi', hti]

/-- Symplectic 45° rotation `R_x ∈ Sp(2^{n-1})` on the pair `{x, τx}` (where `x_0 = false`). -/
noncomputable def spSingleRot45 {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool)
    (hx : x ⟨0, by omega⟩ = false) : symplecticSubgroup n hn :=
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  let R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun i j ↦
    if j = x then (if i = x then c else if i = spFlip hn x then c else 0)
    else if j = spFlip hn x then (if i = x then -c else if i = spFlip hn x then c else 0)
    else if i = j then 1 else 0
  have hne : x ≠ spFlip hn x := (spFlip_ne hn x).symm
  have hsx : spSign hn x = 1 := by simp [spSign, hx]
  have hstx : spSign hn (spFlip hn x) = -1 := by rw [spSign_spFlip, hsx]
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hRT : Rᵀ * R = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply]
    by_cases hix : i = x
    · subst hix
      rw [Finset.sum_eq_add i (spFlip hn i) hne
        (fun k _ hk ↦ by simp [R, Matrix.of_apply, hk.1, hk.2])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      by_cases hj : j = i
      · subst hj; simp only [R, Matrix.of_apply, hne.symm, ↓reduceIte]; rw [hc2]; ring
      · by_cases hj' : j = spFlip hn i
        · subst hj'; simp only [R, Matrix.of_apply, hne, hne.symm, ↓reduceIte]; ring
        · simp [R, Matrix.of_apply, hj, Ne.symm hj, hj', Ne.symm hj', hne.symm]
    · by_cases hitx : i = spFlip hn x
      · subst hitx
        rw [Finset.sum_eq_add x (spFlip hn x) hne
          (fun k _ hk ↦ by simp [R, Matrix.of_apply, hne.symm, hk.1, hk.2])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hj : j = x
        · subst hj; simp only [R, Matrix.of_apply, hne.symm, ↓reduceIte]; ring
        · by_cases hj' : j = spFlip hn x
          · subst hj'; simp only [R, Matrix.of_apply, hne.symm, ↓reduceIte]
            rw [mul_neg, neg_mul, neg_neg, hc2]; ring
          · simp [R, Matrix.of_apply, hj, Ne.symm hj, hj', Ne.symm hj', hne.symm]
      · rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [R, Matrix.of_apply, hix, hitx, hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hjx : j = x
        · subst hjx; simp [R, Matrix.of_apply, hix, hitx]
        · by_cases hjtx : j = spFlip hn x
          · subst hjtx; simp [R, Matrix.of_apply, hix, hitx]
          · by_cases hij : i = j
            · subst hij; simp [R, Matrix.of_apply, hix, hitx]
            · simp [R, Matrix.of_apply, hix, hitx, hjx, hjtx, hij]
  have hRH : Rᴴ = Rᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    simp only [R, Matrix.of_apply]
    split_ifs <;> simp [c]
  have hRsp : R * symplecticForm n hn * Rᵀ = symplecticForm n hn := by
    ext i j
    rw [Matrix.mul_apply]
    have hrow : ∀ b, (R * symplecticForm n hn) i b =
        R i (spFlip hn b) * spSign hn (spFlip hn b) := by
      intro b
      rw [Matrix.mul_apply, Finset.sum_eq_single (spFlip hn b)
        (fun a _ ha ↦ by
          rw [symplecticForm_apply]
          have : b ≠ spFlip hn a := fun h ↦ ha ((spFlip_eq_iff hn b a).mpr h).symm
          simp [this])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [symplecticForm_apply]
      simp [spFlip_spFlip]
    simp_rw [hrow, transpose_apply]
    by_cases hix : i = x
    · rw [hix]
      rw [Finset.sum_eq_add x (spFlip hn x) hne
        (fun b _ hb ↦ by
          have h1 : spFlip hn b ≠ x := fun h ↦ hb.2 ((spFlip_eq_iff hn b x).mp h)
          have h2 : spFlip hn b ≠ spFlip hn x := fun h ↦ hb.1 (spFlip_injective hn h)
          simp [R, Matrix.of_apply, h1, h2, Ne.symm h1])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [R, Matrix.of_apply, spFlip_spFlip, hne.symm, ↓reduceIte, hsx, hstx,
        symplecticForm_apply]
      by_cases hj : j = spFlip hn x
      · rw [hj]; simp only [hne.symm, ↓reduceIte]; linear_combination 2 * hc2
      · by_cases hji : j = x
        · rw [hji]; simp only [hne, ↓reduceIte]; ring
        · simp [hj, hji]
    · by_cases hitx : i = spFlip hn x
      · rw [hitx]
        rw [Finset.sum_eq_add x (spFlip hn x) hne
          (fun b _ hb ↦ by
            have h1 : spFlip hn b ≠ x := fun h ↦ hb.2 ((spFlip_eq_iff hn b x).mp h)
            have h2 : spFlip hn b ≠ spFlip hn x := fun h ↦ hb.1 (spFlip_injective hn h)
            simp [R, Matrix.of_apply, h1, h2, Ne.symm h2])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [R, Matrix.of_apply, spFlip_spFlip, hne.symm, ↓reduceIte, hsx, hstx,
          symplecticForm_apply]
        by_cases hj : j = x
        · rw [hj]; simp only [↓reduceIte]; linear_combination -2 * hc2
        · by_cases hjtx : j = spFlip hn x
          · rw [hjtx]; simp only [hne.symm, ↓reduceIte]; ring
          · simp [hj, hjtx]
      · have hti_x : spFlip hn i ≠ x := fun h ↦ hitx ((spFlip_eq_iff hn i x).mp h)
        have hti_tx : spFlip hn i ≠ spFlip hn x := fun h ↦ hix (spFlip_injective hn h)
        rw [Finset.sum_eq_single (spFlip hn i)
          (fun b _ hb ↦ by
            have hne_i : spFlip hn b ≠ i := fun h ↦ hb ((spFlip_eq_iff hn b i).mp h)
            by_cases h1 : spFlip hn b = x
            · simp [R, Matrix.of_apply, h1, hix, hitx]
            · by_cases h2 : spFlip hn b = spFlip hn x
              · simp [R, Matrix.of_apply, h2, hix, hitx]
              · simp [R, Matrix.of_apply, h1, h2, Ne.symm hne_i])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [R, Matrix.of_apply, spFlip_spFlip, hix, hitx, hti_x, hti_tx, ↓reduceIte,
          symplecticForm_apply]
        by_cases hj : j = spFlip hn i
        · subst hj; simp
        · simp [hj]
  ⟨⟨R, by rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hRH]; exact hRT⟩, hRsp⟩

theorem adMatrix_spSingleRot45_diag {n : ℕ} {hn : 1 ≤ n} {x : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) :
    adMatrix ((spSingleRot45 hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) (spBasis hn x x) =
      ((1 / 2 : ℝ) : ℂ) • (spBasis hn x (spFlip hn x) + spBasis hn (spFlip hn x) x) := by
  have hne : x ≠ spFlip hn x := (spFlip_ne hn x).symm
  have hc2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hR_app : ∀ i j,
      ((spSingleRot45 hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) i j =
        if j = x then (if i = x then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else
          if i = spFlip hn x then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0)
        else if j = spFlip hn x then (if i = x then -(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else
          if i = spFlip hn x then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0)
        else if i = j then 1 else 0 := fun _ _ ↦ rfl
  ext i j
  rw [adMatrix_spBasis_apply, Matrix.smul_apply, Matrix.add_apply, spBasis_apply, spBasis_apply]
  simp only [hR_app, ↓reduceIte, smul_eq_mul, spFlip_spFlip, spSign_spFlip]
  by_cases hi : i = x
  · rw [hi]
    by_cases hj : j = x
    · rw [hj]
      simp only [hne.symm, ↓reduceIte, spSign_mul_self, Complex.star_def,
        Complex.conj_ofReal, and_false, false_and, add_zero, mul_zero, sub_zero]
      ring
    · by_cases hj' : j = spFlip hn x
      · rw [hj']
        simp only [hne, hne.symm, ↓reduceIte, spFlip_spFlip, spSign_spFlip, Complex.star_def,
          Complex.conj_ofReal, and_self, mul_one, mul_zero, sub_zero]
        push_cast at hc2 ⊢
        rw [mul_neg, spSign_mul_self]
        linear_combination 2 * hc2
      · have htj : spFlip hn j ≠ x := fun h ↦ hj' ((spFlip_eq_iff hn j x).mp h)
        have htj' : spFlip hn j ≠ spFlip hn x := fun h ↦ hj (spFlip_injective hn h)
        simp [hj, hj', Ne.symm hj, Ne.symm hj', htj, htj', hne.symm]
  · by_cases hi' : i = spFlip hn x
    · rw [hi']
      by_cases hj : j = x
      · rw [hj]
        simp only [hne, hne.symm, ↓reduceIte, spFlip_spFlip, spSign_spFlip, Complex.star_def,
          Complex.conj_ofReal, and_self, mul_one, mul_zero, sub_zero]
        push_cast at hc2 ⊢
        rw [neg_mul, spSign_mul_self]
        linear_combination 2 * hc2
      · by_cases hj' : j = spFlip hn x
        · rw [hj']
          simp only [hne, hne.symm, ↓reduceIte, spFlip_spFlip, spSign_spFlip, Complex.star_def,
            Complex.conj_ofReal, and_false, false_and, add_zero, mul_zero, sub_zero]
          rw [neg_mul, mul_neg, neg_neg, spSign_mul_self]
          ring
        · have htj : spFlip hn j ≠ x := fun h ↦ hj' ((spFlip_eq_iff hn j x).mp h)
          have htj' : spFlip hn j ≠ spFlip hn x := fun h ↦ hj (spFlip_injective hn h)
          simp [hj, hj', Ne.symm hj, Ne.symm hj', htj, htj', hne, hne.symm]
    · have hti : spFlip hn i ≠ x := fun h ↦ hi' ((spFlip_eq_iff hn i x).mp h)
      have hti' : spFlip hn i ≠ spFlip hn x := fun h ↦ hi (spFlip_injective hn h)
      simp [hi, hi', Ne.symm hi, Ne.symm hi', hti, hti']

/-- Paired symplectic swap permuting `(x, τx) ↔ (y, τy)` for `x_0 = y_0 = false`. -/
noncomputable def spPairSwap {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → Bool)
    (hx : x ⟨0, by omega⟩ = false) (hy : y ⟨0, by omega⟩ = false) :
    symplecticSubgroup n hn :=
  let π : Equiv.Perm (Fin n → Bool) := Equiv.swap x y * Equiv.swap (spFlip hn x) (spFlip hn y)
  have hdisj : ∀ a b : Fin n → Bool, a ⟨0, by omega⟩ = false → b ⟨0, by omega⟩ = false →
      a ≠ spFlip hn b := fun a b ha hb heq ↦ by
    have h0 := congr_fun heq ⟨0, by omega⟩
    rw [spFlip_apply_zero, ha, hb] at h0
    cases h0
  have hπ_flip : ∀ z, π (spFlip hn z) = spFlip hn (π z) := by
    intro z
    simp only [π, Equiv.Perm.mul_apply]
    by_cases hz1 : z = x
    · rw [hz1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hdisj x y hx hy).symm (hdisj y y hy hy).symm,
        Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx) (hdisj x y hx hy),
        Equiv.swap_apply_left]
    · by_cases hz2 : z = y
      · rw [hz2, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx).symm (hdisj y x hy hx).symm,
          Equiv.swap_apply_of_ne_of_ne (hdisj y x hy hx) (hdisj y y hy hy),
          Equiv.swap_apply_right]
      · by_cases hz3 : z = spFlip hn x
        · rw [hz3, spFlip_spFlip,
            Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx) (hdisj x y hx hy),
            Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (hdisj x y hx hy).symm (hdisj y y hy hy).symm,
            spFlip_spFlip]
        · by_cases hz4 : z = spFlip hn y
          · rw [hz4, spFlip_spFlip,
              Equiv.swap_apply_of_ne_of_ne (hdisj y x hy hx) (hdisj y y hy hy),
              Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx).symm (hdisj y x hy hx).symm,
              spFlip_spFlip]
          · have h1 : spFlip hn z ≠ spFlip hn x := fun h ↦ hz1 (spFlip_injective hn h)
            have h2 : spFlip hn z ≠ spFlip hn y := fun h ↦ hz2 (spFlip_injective hn h)
            have h3 : spFlip hn z ≠ x := fun h ↦ hz3 ((spFlip_eq_iff hn z x).mp h)
            have h4 : spFlip hn z ≠ y := fun h ↦ hz4 ((spFlip_eq_iff hn z y).mp h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
              Equiv.swap_apply_of_ne_of_ne hz3 hz4, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  have hπ_sign : ∀ z, spSign hn (π z) = spSign hn z := by
    intro z
    simp only [π, Equiv.Perm.mul_apply]
    by_cases hz1 : z = spFlip hn x
    · subst hz1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hdisj x y hx hy).symm
        (hdisj y y hy hy).symm, spSign_spFlip, spSign_spFlip]
      simp [spSign, hx, hy]
    · by_cases hz2 : z = spFlip hn y
      · subst hz2
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx).symm
          (hdisj y x hy hx).symm, spSign_spFlip, spSign_spFlip]
        simp [spSign, hx, hy]
      · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
        by_cases hzx : z = x
        · subst hzx; rw [Equiv.swap_apply_left]; simp [spSign, hx, hy]
        · by_cases hzy : z = y
          · subst hzy; rw [Equiv.swap_apply_right]; simp [spSign, hx, hy]
          · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun i j ↦ if i = π j then 1 else 0
  have hPT : Pᵀ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (π i) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [π.injective.eq_iff]
  have hPH : Pᴴ = Pᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    simp only [P, Matrix.of_apply]
    split_ifs <;> simp
  have hPsp : P * symplecticForm n hn * Pᵀ = symplecticForm n hn := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm j)
      (fun b _ hb ↦ by
        simp only [transpose_apply, P, Matrix.of_apply]
        have : j ≠ π b := fun h ↦ hb (π.symm_apply_eq.mpr h).symm
        simp [this])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm i)
      (fun a _ ha ↦ by
        simp only [P, Matrix.of_apply]
        have : i ≠ π a := fun h ↦ ha (π.symm_apply_eq.mpr h).symm
        simp [this])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [P, transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul,
      mul_one, symplecticForm_apply]
    have hfl : π.symm (spFlip hn i) = spFlip hn (π.symm i) :=
      π.injective (by rw [Equiv.apply_symm_apply, hπ_flip, Equiv.apply_symm_apply])
    have hs : spSign hn (π.symm i) = spSign hn i := by
      simpa [Equiv.apply_symm_apply] using (hπ_sign (π.symm i)).symm
    simp only [← hfl, π.symm.injective.eq_iff, hs]
  ⟨⟨P, by rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hPH]; exact hPT⟩, hPsp⟩

theorem adMatrix_spPairSwap_spBasis {n : ℕ} {hn : 1 ≤ n} {x y : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) (hy : y ⟨0, by omega⟩ = false) (a b : Fin n → Bool) :
    let π : Equiv.Perm (Fin n → Bool) := Equiv.swap x y * Equiv.swap (spFlip hn x) (spFlip hn y)
    adMatrix ((spPairSwap hn x y hx hy : symplecticSubgroup n hn) : Matrix _ _ ℂ)
        (spBasis hn a b) =
      spBasis hn (π a) (π b) := by
  intro π
  have hdisj : ∀ u v : Fin n → Bool, u ⟨0, by omega⟩ = false → v ⟨0, by omega⟩ = false →
      u ≠ spFlip hn v := fun u v hu hv heq ↦ by
    have h0 := congr_fun heq ⟨0, by omega⟩
    rw [spFlip_apply_zero, hu, hv] at h0
    cases h0
  have hπ_flip : ∀ z, π (spFlip hn z) = spFlip hn (π z) := by
    intro z
    simp only [π, Equiv.Perm.mul_apply]
    by_cases hz1 : z = x
    · rw [hz1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hdisj x y hx hy).symm (hdisj y y hy hy).symm,
        Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx) (hdisj x y hx hy),
        Equiv.swap_apply_left]
    · by_cases hz2 : z = y
      · rw [hz2, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx).symm (hdisj y x hy hx).symm,
          Equiv.swap_apply_of_ne_of_ne (hdisj y x hy hx) (hdisj y y hy hy),
          Equiv.swap_apply_right]
      · by_cases hz3 : z = spFlip hn x
        · rw [hz3, spFlip_spFlip,
            Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx) (hdisj x y hx hy),
            Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (hdisj x y hx hy).symm (hdisj y y hy hy).symm,
            spFlip_spFlip]
        · by_cases hz4 : z = spFlip hn y
          · rw [hz4, spFlip_spFlip,
              Equiv.swap_apply_of_ne_of_ne (hdisj y x hy hx) (hdisj y y hy hy),
              Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx).symm (hdisj y x hy hx).symm,
              spFlip_spFlip]
          · have h1 : spFlip hn z ≠ spFlip hn x := fun h ↦ hz1 (spFlip_injective hn h)
            have h2 : spFlip hn z ≠ spFlip hn y := fun h ↦ hz2 (spFlip_injective hn h)
            have h3 : spFlip hn z ≠ x := fun h ↦ hz3 ((spFlip_eq_iff hn z x).mp h)
            have h4 : spFlip hn z ≠ y := fun h ↦ hz4 ((spFlip_eq_iff hn z y).mp h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
              Equiv.swap_apply_of_ne_of_ne hz3 hz4, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  have hP : ∀ i j, ((spPairSwap hn x y hx hy : symplecticSubgroup n hn) : Matrix _ _ ℂ) i j =
      if i = π j then 1 else 0 := fun _ _ ↦ rfl
  ext i j
  rw [adMatrix_spBasis_apply, spBasis_apply]
  simp only [hP]
  have h1 : (if i = π a then (1 : ℂ) else 0) * star (if j = π b then (1 : ℂ) else 0) =
      if π a = i ∧ π b = j then 1 else 0 := by
    by_cases hi : π a = i <;> by_cases hj : π b = j <;> simp [hi, hj, Ne.symm]
  have h2 : spSign hn i * spSign hn j *
        ((if spFlip hn j = π a then (1 : ℂ) else 0) *
          star (if spFlip hn i = π b then (1 : ℂ) else 0)) =
      spSign hn (π a) * spSign hn (π b) *
        (if spFlip hn (π b) = i ∧ spFlip hn (π a) = j then 1 else 0) := by
    by_cases hi : spFlip hn (π b) = i
    · by_cases hj : spFlip hn (π a) = j
      · subst hi hj
        simp only [spFlip_spFlip, ↓reduceIte, star_one, mul_one, and_self, spSign_spFlip]
        ring
      · have hj' : spFlip hn j ≠ π a := fun h ↦ hj ((spFlip_eq_iff hn j (π a)).mp h).symm
        simp [hj, hj']
    · have hi' : spFlip hn i ≠ π b := fun h ↦ hi ((spFlip_eq_iff hn i (π b)).mp h).symm
      simp [hi, hi']
  rw [h1, h2]

/-- Paired 45° rotation `R_{x,y} ∈ Sp(2^{n-1})` rotating both `{x, y}` and `{τx, τy}` identically,
for distinct `x, y` with `x_0 = y_0 = false`. -/
noncomputable def spPairRot45 {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) (hy : y ⟨0, by omega⟩ = false) (hxy : x ≠ y) :
    symplecticSubgroup n hn :=
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  let R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun i j ↦
    if j = x then (if i = x then c else if i = y then c else 0)
    else if j = y then (if i = x then -c else if i = y then c else 0)
    else if j = spFlip hn x then (if i = spFlip hn x then c else if i = spFlip hn y then c else 0)
    else if j = spFlip hn y then (if i = spFlip hn x then -c else if i = spFlip hn y then c else 0)
    else if i = j then 1 else 0
  have hdisj : ∀ a b : Fin n → Bool, a ⟨0, by omega⟩ = false → b ⟨0, by omega⟩ = false →
      a ≠ spFlip hn b := fun a b ha hb heq ↦ by
    have h0 := congr_fun heq ⟨0, by omega⟩
    rw [spFlip_apply_zero, ha, hb] at h0
    cases h0
  have hxtx : x ≠ spFlip hn x := hdisj x x hx hx
  have hxty : x ≠ spFlip hn y := hdisj x y hx hy
  have hytx : y ≠ spFlip hn x := hdisj y x hy hx
  have hyty : y ≠ spFlip hn y := hdisj y y hy hy
  have htxty : spFlip hn x ≠ spFlip hn y := fun h ↦ hxy (spFlip_injective hn h)
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hR_flip : ∀ i j, R (spFlip hn i) (spFlip hn j) = R i j := by
    intro i j
    simp only [R, Matrix.of_apply, spFlip_injective hn |>.eq_iff]
    by_cases hj1 : j = x
    · rw [hj1]
      simp only [hxtx.symm, hytx.symm, ↓reduceIte]
    · by_cases hj2 : j = y
      · rw [hj2]
        simp only [hxty.symm, hyty.symm, hxy.symm, ↓reduceIte]
      · by_cases hj3 : j = spFlip hn x
        · rw [hj3]
          simp only [spFlip_spFlip, hxtx.symm, hytx.symm, ↓reduceIte]
          by_cases hi1 : i = spFlip hn x
          · rw [hi1]; simp [spFlip_spFlip]
          · by_cases hi2 : i = spFlip hn y
            · rw [hi2]; simp [spFlip_spFlip, hxy.symm]
            · have ha : spFlip hn i ≠ x := fun h ↦ hi1 ((spFlip_eq_iff hn i x).mp h)
              have hb : spFlip hn i ≠ y := fun h ↦ hi2 ((spFlip_eq_iff hn i y).mp h)
              simp [hi1, hi2, ha, hb]
        · by_cases hj4 : j = spFlip hn y
          · rw [hj4]
            simp only [spFlip_spFlip, hxty.symm, hyty.symm, hxy.symm, htxty.symm, ↓reduceIte]
            by_cases hi1 : i = spFlip hn x
            · rw [hi1]; simp [spFlip_spFlip]
            · by_cases hi2 : i = spFlip hn y
              · rw [hi2]; simp [spFlip_spFlip, hxy.symm, htxty.symm]
              · have ha : spFlip hn i ≠ x := fun h ↦ hi1 ((spFlip_eq_iff hn i x).mp h)
                have hb : spFlip hn i ≠ y := fun h ↦ hi2 ((spFlip_eq_iff hn i y).mp h)
                simp [hi1, hi2, ha, hb]
          · have h1 : spFlip hn j ≠ x := fun h ↦ hj3 ((spFlip_eq_iff hn j x).mp h)
            have h2 : spFlip hn j ≠ y := fun h ↦ hj4 ((spFlip_eq_iff hn j y).mp h)
            simp [hj1, hj2, hj3, hj4, h1, h2]
  have hR_sign : ∀ i j, R i j ≠ 0 → spSign hn i = spSign hn j := by
    intro i j hne
    simp only [R, Matrix.of_apply] at hne
    split_ifs at hne with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    all_goals try exact (hne rfl).elim
    all_goals (subst_vars; simp [spSign, spFlip_apply_zero, hx, hy])
  have hRT : Rᵀ * R = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply]
    have hblock : ∀ (u v : Fin n → Bool) (huv : u ≠ v),
        (∀ k, R k u = if k = u then c else if k = v then c else 0) →
        (∀ k, R k v = if k = u then -c else if k = v then c else 0) →
        (∀ w, w ≠ u → w ≠ v → R u w = 0 ∧ R v w = 0) →
        (∑ k, R k u * R k j = if u = j then 1 else 0) ∧
        (∑ k, R k v * R k j = if v = j then 1 else 0) := by
      intro u v huv hRu hRv hRo
      constructor
      · rw [Finset.sum_eq_add u v huv (fun k _ hk ↦ by rw [hRu]; simp [hk.1, hk.2])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        rw [hRu u, hRu v]
        simp only [huv.symm, ↓reduceIte]
        by_cases hj1 : j = u
        · rw [hj1, hRu u, hRu v]; simp only [huv.symm, ↓reduceIte]; rw [hc2]; ring
        · by_cases hj2 : j = v
          · rw [hj2, hRv u, hRv v]; simp only [huv, huv.symm, ↓reduceIte]; ring
          · rw [(hRo j hj1 hj2).1, (hRo j hj1 hj2).2]; simp [Ne.symm hj1]
      · rw [Finset.sum_eq_add u v huv (fun k _ hk ↦ by rw [hRv]; simp [hk.1, hk.2])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        rw [hRv u, hRv v]
        simp only [huv.symm, ↓reduceIte]
        by_cases hj1 : j = u
        · rw [hj1, hRu u, hRu v]; simp only [huv.symm, ↓reduceIte]; ring
        · by_cases hj2 : j = v
          · rw [hj2, hRv u, hRv v]; simp only [huv.symm, ↓reduceIte]
            rw [mul_neg, neg_mul, neg_neg, hc2]; ring
          · rw [(hRo j hj1 hj2).1, (hRo j hj1 hj2).2]; simp [Ne.symm hj2]
    have hB1 := hblock x y hxy
      (fun k ↦ by simp [R, Matrix.of_apply])
      (fun k ↦ by simp [R, Matrix.of_apply, hxy.symm])
      (fun w h1 h2 ↦ ⟨by by_cases h3 : w = spFlip hn x <;> by_cases h4 : w = spFlip hn y <;>
          simp [R, Matrix.of_apply, h1, h2, h3, h4, hxtx, hxtx.symm, hxty, hxty.symm, hytx.symm,
            hyty.symm, h1.symm],
        by by_cases h3 : w = spFlip hn x <;> by_cases h4 : w = spFlip hn y <;>
          simp [R, Matrix.of_apply, h1, h2, h3, h4, hxtx.symm, hxty.symm, hytx, hytx.symm, hyty,
            hyty.symm, h2.symm]⟩)
    have hB2 := hblock (spFlip hn x) (spFlip hn y) htxty
      (fun k ↦ by simp [R, Matrix.of_apply, hxtx.symm, hytx.symm])
      (fun k ↦ by simp [R, Matrix.of_apply, hxty.symm, hyty.symm, htxty.symm])
      (fun w h1 h2 ↦ ⟨by by_cases h3 : w = x <;> by_cases h4 : w = y <;>
          simp [R, Matrix.of_apply, h1, h2, h3, h4, hxtx.symm, hytx.symm, h1.symm],
        by by_cases h3 : w = x <;> by_cases h4 : w = y <;>
          simp [R, Matrix.of_apply, h1, h2, h3, h4, hxty.symm, hyty.symm, h2.symm]⟩)
    by_cases h1 : i = x
    · subst h1; exact hB1.1
    · by_cases h2 : i = y
      · subst h2; exact hB1.2
      · by_cases h3 : i = spFlip hn x
        · subst h3; exact hB2.1
        · by_cases h4 : i = spFlip hn y
          · subst h4; exact hB2.2
          · rw [Finset.sum_eq_single i (fun k _ hk ↦ by
                simp [R, Matrix.of_apply, h1, h2, h3, h4, hk])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp only [R, Matrix.of_apply, h1, h2, h3, h4, ↓reduceIte, one_mul]
            by_cases hj1 : j = x
            · subst hj1; simp [h1]
            · by_cases hj2 : j = y
              · subst hj2; simp [h2]
              · by_cases hj3 : j = spFlip hn x
                · subst hj3; simp [h3]
                · by_cases hj4 : j = spFlip hn y
                  · subst hj4; simp [h4]
                  · by_cases hij : i = j <;> simp [hj1, hj2, hj3, hj4, hij]
  have hRH : Rᴴ = Rᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    simp only [R, Matrix.of_apply]
    split_ifs <;> simp [c]
  have hRRT : R * Rᵀ = 1 := by
    have hU : R ∈ unitaryGroup (Fin n → Bool) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hRH]; exact hRT
    rw [← hRH]
    exact (mem_unitaryGroup_iff).mp hU
  have hRsp : R * symplecticForm n hn * Rᵀ = symplecticForm n hn := by
    ext i j
    rw [Matrix.mul_apply]
    have hrow : ∀ b, (R * symplecticForm n hn) i b =
        R i (spFlip hn b) * spSign hn (spFlip hn b) := by
      intro b
      rw [Matrix.mul_apply, Finset.sum_eq_single (spFlip hn b)
        (fun a _ ha ↦ by
          rw [symplecticForm_apply]
          have : b ≠ spFlip hn a := fun h ↦ ha ((spFlip_eq_iff hn b a).mpr h).symm
          simp [this])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [symplecticForm_apply]
      simp [spFlip_spFlip]
    simp_rw [hrow, transpose_apply]
    have hsum : ∑ b, R i (spFlip hn b) * spSign hn (spFlip hn b) * R j b =
        spSign hn i * (R * Rᵀ) i (spFlip hn j) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        ⟨spFlip hn, spFlip hn, spFlip_spFlip hn, spFlip_spFlip hn⟩
      refine Fintype.sum_equiv eFlip _ _ fun b ↦ ?_
      change R i (spFlip hn b) * spSign hn (spFlip hn b) * R j b =
        spSign hn i * (R i (spFlip hn b) * Rᵀ (spFlip hn b) (spFlip hn j))
      rw [transpose_apply, hR_flip j b]
      by_cases hRb : R i (spFlip hn b) = 0
      · simp [hRb]
      · rw [← hR_sign i (spFlip hn b) hRb]; ring
    rw [hsum, hRRT, Matrix.one_apply, symplecticForm_apply]
    by_cases h : j = spFlip hn i
    · subst h; simp [spFlip_spFlip]
    · have h' : i ≠ spFlip hn j := fun hi ↦ h ((spFlip_eq_iff hn i j).mpr hi).symm
      simp [h, h']
  ⟨⟨R, by rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hRH]; exact hRT⟩, hRsp⟩

theorem adMatrix_spPairRot45_sub {n : ℕ} {hn : 1 ≤ n} {x y : Fin n → Bool}
    (hx : x ⟨0, by omega⟩ = false) (hy : y ⟨0, by omega⟩ = false) (hxy : x ≠ y) :
    adMatrix ((spPairRot45 hn hx hy hxy : symplecticSubgroup n hn) : Matrix _ _ ℂ)
        (spBasis hn x x - spBasis hn y y) =
      spBasis hn x y + spBasis hn y x := by
  have hdisj : ∀ a b : Fin n → Bool, a ⟨0, by omega⟩ = false → b ⟨0, by omega⟩ = false →
      a ≠ spFlip hn b := fun a b ha hb heq ↦ by
    have h0 := congr_fun heq ⟨0, by omega⟩
    rw [spFlip_apply_zero, ha, hb] at h0
    cases h0
  have hxtx : x ≠ spFlip hn x := hdisj x x hx hx
  have hxty : x ≠ spFlip hn y := hdisj x y hx hy
  have hytx : y ≠ spFlip hn x := hdisj y x hy hx
  have hyty : y ≠ spFlip hn y := hdisj y y hy hy
  have htxty : spFlip hn x ≠ spFlip hn y := fun h ↦ hxy (spFlip_injective hn h)
  have hc2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hRx : ∀ i, ((spPairRot45 hn hx hy hxy : symplecticSubgroup n hn) : Matrix _ _ ℂ) i x =
      if i = x then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else
      if i = y then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := fun i ↦ by
    simp [spPairRot45, Matrix.of_apply]
  have hRy : ∀ i, ((spPairRot45 hn hx hy hxy : symplecticSubgroup n hn) : Matrix _ _ ℂ) i y =
      if i = x then -(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else
      if i = y then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := fun i ↦ by
    simp [spPairRot45, Matrix.of_apply, hxy.symm]
  have hsx : spSign hn x = 1 := by simp [spSign, hx]
  have hsy : spSign hn y = 1 := by simp [spSign, hy]
  ext i j
  rw [map_sub, Matrix.sub_apply, adMatrix_spBasis_apply, adMatrix_spBasis_apply,
    Matrix.add_apply, spBasis_apply, spBasis_apply]
  simp only [hRx, hRy, hsx, hsy, one_mul, Complex.star_def]
  by_cases hi : i = x
  · rw [hi]
    by_cases hj : j = y
    · rw [hj]
      simp only [hxy, hxy.symm, hxtx.symm, hytx.symm, ↓reduceIte,
        and_self, and_false, false_and, add_zero, sub_zero, mul_zero,
        Complex.conj_ofReal, map_zero]
      linear_combination 2 * hc2
    · by_cases hji : j = x
      · rw [hji]
        simp only [hxy.symm, hxtx.symm, hytx.symm, ↓reduceIte, and_false,
          false_and, add_zero, sub_zero, mul_zero, Complex.conj_ofReal, map_neg, map_zero]
        ring
      · simp [hji, hj, Ne.symm hj, hxy.symm, hxtx.symm, hxty.symm, hytx.symm]
  · by_cases hiy : i = y
    · rw [hiy]
      by_cases hj : j = x
      · rw [hj]
        simp only [hxy, hxy.symm, hxty.symm, hyty.symm, ↓reduceIte,
          and_self, and_false, false_and, zero_add, sub_zero, mul_zero,
          Complex.conj_ofReal, map_neg, map_zero]
        linear_combination 2 * hc2
      · by_cases hjy : j = y
        · rw [hjy]
          simp only [hxy, hxy.symm, hxty.symm, hyty.symm, ↓reduceIte, and_false,
            false_and, add_zero, sub_zero, mul_zero, Complex.conj_ofReal, map_zero]
          ring
        · simp [hj, Ne.symm hj, hjy, hxy, hxy.symm, hxty.symm, hytx.symm, hyty.symm]
    · by_cases hitx : i = spFlip hn x
      · rw [hitx]
        by_cases hj : j = spFlip hn y
        · rw [hj]
          simp only [spFlip_spFlip, hxy.symm, hxtx, hxtx.symm, hxty.symm, hytx, hytx.symm,
            hyty.symm, htxty, htxty.symm, ↓reduceIte, spSign_spFlip, hsx, hsy, and_self,
            false_and, zero_sub, mul_zero, Complex.conj_ofReal, map_neg,
            map_zero]
          linear_combination -2 * hc2
        · by_cases hj' : j = spFlip hn x
          · rw [hj']
            simp only [spFlip_spFlip, hxtx, hxtx.symm, hytx, hytx.symm, htxty.symm,
              ↓reduceIte, spSign_spFlip, hsx, and_false, false_and, add_zero, sub_zero, mul_zero,
              Complex.conj_ofReal, map_neg, map_zero]
            ring
          · have htjx : spFlip hn j ≠ x := fun h ↦ hj' ((spFlip_eq_iff hn j x).mp h)
            have htj_y : spFlip hn j ≠ y := fun h ↦ hj ((spFlip_eq_iff hn j y).mp h)
            simp [Ne.symm hj, Ne.symm hj', htjx, htj_y, hxtx, hxtx.symm, hytx, hytx.symm,
              htxty.symm]
      · by_cases hity : i = spFlip hn y
        · rw [hity]
          by_cases hj : j = spFlip hn x
          · rw [hj]
            simp only [spFlip_spFlip, hxy.symm, hxtx.symm, hxty, hxty.symm, hytx.symm, hyty,
              hyty.symm, htxty, htxty.symm, ↓reduceIte, spSign_spFlip, hsx, hsy, and_self,
              false_and, zero_sub, mul_zero, Complex.conj_ofReal, map_zero]
            linear_combination -2 * hc2
          · by_cases hj' : j = spFlip hn y
            · rw [hj']
              simp only [spFlip_spFlip, hxy.symm, hxty, hxty.symm, hyty, hyty.symm, htxty,
                ↓reduceIte, spSign_spFlip, hsy, and_false, false_and, add_zero, sub_zero, mul_zero,
                Complex.conj_ofReal, map_zero]
              ring
            · have htjx : spFlip hn j ≠ x := fun h ↦ hj ((spFlip_eq_iff hn j x).mp h)
              have htj_y : spFlip hn j ≠ y := fun h ↦ hj' ((spFlip_eq_iff hn j y).mp h)
              simp [Ne.symm hj, Ne.symm hj', htjx, htj_y, hxty, hxty.symm, hyty, hyty.symm, htxty]
        · have htix : spFlip hn i ≠ x := fun h ↦ hitx ((spFlip_eq_iff hn i x).mp h)
          have htiy : spFlip hn i ≠ y := fun h ↦ hity ((spFlip_eq_iff hn i y).mp h)
          simp [hi, Ne.symm hi, hiy, Ne.symm hiy, Ne.symm hitx, Ne.symm hity, htix, htiy]

end Papers.arxiv_2608_13528
