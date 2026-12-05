module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.DiagonalNormalForm

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduced Density Matrices and Local Stabilizer Subgroups

This module develops the reduced density matrix $\rho_M(\psi) = \mathrm{Tr}_{M^c}(|\psi\rangle
\langle\psi|)$ for multi-qubit states and proves its local-unitary equivariance and stabilizer
expansion on graph states, yielding LU-invariance of the local stabilizer subgroup cardinalities
`|localStabFinset G M|`:

* `joinBits`, `splitEquiv`: splitting bitstrings across `M` and `Mᶜ`.
* `reducedDensity`, `reducedDensity_tensorLin`: LU-equivariance of partial trace.
* `pauliHermPhase`, `localStabFinset`, `restrictPauliMat`: Pauli stabilizer restrictions on `M`.
* `graphState_projector`, `reducedDensity_graphState`: stabilizer expansion of $\rho_M(|G\rangle)$.
* `localStab_card_eq_of_luEquiv`: $|S_{G_1}(M)| = |S_{G_2}(M)|$ for all $M \subseteq V$.
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma val_one_zmod2 : (1 : ZMod 2).val = 1 := by decide

private lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair zmod2_zero_ne_one]

/-- Trace of the product of two single-qubit Hermitian Pauli matrices. -/
theorem pauli1_trace_mul (x₁ z₁ x₂ z₂ : ZMod 2) :
    Matrix.trace (pauli1 x₁ z₁ * pauli1 x₂ z₂) = if x₁ = x₂ ∧ z₁ = z₂ then 2 else 0 := by
  simp only [Matrix.trace, Matrix.diag, sum_zmod_two, Matrix.mul_apply, pauli1_apply]
  rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases z₁ with rfl | rfl <;>
    rcases zmod2_cases x₂ with rfl | rfl <;> rcases zmod2_cases z₂ with rfl | rfl <;>
    simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm] <;>
    ring

/-- Trace of a single-qubit Hermitian Pauli matrix. -/
theorem pauli1_trace_eq (x z : ZMod 2) :
    Matrix.trace (pauli1 x z) = if x = 0 ∧ z = 0 then 2 else 0 := by
  have h := pauli1_trace_mul x z 0 0
  simpa [pauli1_zero_zero] using h

section ReducedDensity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Join bitstrings on `M` and `Mᶜ` into a bitstring on `V`. -/
def joinBits (M : Finset V) (a : M → ZMod 2) (c : (Mᶜ : Finset V) → ZMod 2) :
    V → ZMod 2 :=
  fun v ↦ if hv : v ∈ M then a ⟨v, hv⟩ else c ⟨v, Finset.mem_compl.mpr hv⟩

/-- Evaluation of `joinBits` on `v ∈ M`. -/
theorem joinBits_of_mem (M : Finset V) (a : M → ZMod 2) (c : (Mᶜ : Finset V) → ZMod 2)
    {v : V} (hv : v ∈ M) : joinBits M a c v = a ⟨v, hv⟩ := by
  simp [joinBits, hv]

/-- Evaluation of `joinBits` on `v ∉ M`. -/
theorem joinBits_of_notMem (M : Finset V) (a : M → ZMod 2) (c : (Mᶜ : Finset V) → ZMod 2)
    {v : V} (hv : v ∉ M) : joinBits M a c v = c ⟨v, Finset.mem_compl.mpr hv⟩ := by
  simp [joinBits, hv]

/-- Equivalence splitting `V → ZMod 2` across `M` and `Mᶜ`. -/
def splitEquiv (M : Finset V) :
    ((M → ZMod 2) × ((Mᶜ : Finset V) → ZMod 2)) ≃ (V → ZMod 2) where
  toFun p := joinBits M p.1 p.2
  invFun x := (fun v ↦ x v.1, fun v ↦ x v.1)
  left_inv p := by
    rcases p with ⟨a, c⟩
    ext ⟨v, hv⟩
    · simp [joinBits, hv]
    · have hv' : v ∉ M := Finset.mem_compl.mp hv
      simp [joinBits, hv']
  right_inv x := by
    ext v; by_cases hv : v ∈ M <;> simp [joinBits, hv]

/-- Application formula for `splitEquiv`. -/
theorem splitEquiv_apply (M : Finset V) (p : (M → ZMod 2) × ((Mᶜ : Finset V) → ZMod 2)) :
    splitEquiv M p = joinBits M p.1 p.2 := by rfl

/-- Reduced density matrix $\rho_M(\psi) = \mathrm{Tr}_{M^c}(|\psi\rangle\langle\psi|)$. -/
def reducedDensity (ψ : QubitHilbert V) (M : Finset V) :
    Matrix (M → ZMod 2) (M → ZMod 2) ℂ :=
  Matrix.of fun a b ↦
    ∑ c : (Mᶜ : Finset V) → ZMod 2,
      ψ.ofLp (joinBits M a c) * conj (ψ.ofLp (joinBits M b c))

/-- Entrywise formula for `reducedDensity`. -/
theorem reducedDensity_apply (ψ : QubitHilbert V) (M : Finset V) (a b : M → ZMod 2) :
    reducedDensity ψ M a b =
      ∑ c : (Mᶜ : Finset V) → ZMod 2,
        ψ.ofLp (joinBits M a c) * conj (ψ.ofLp (joinBits M b c)) := by rfl

/-- Local unitary equivariance of the reduced density matrix. -/
theorem reducedDensity_tensorLin (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (φ : ℝ) {ψ₁ ψ₂ : QubitHilbert V}
    (h : Complex.exp (Complex.I * φ) • tensorLin U ψ₁ = ψ₂) (M : Finset V) :
    reducedDensity ψ₂ M =
      tensorMatrix (fun v : M ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *
        reducedDensity ψ₁ M *
        (tensorMatrix fun v : M ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ))ᴴ := by
  have hUMc_unit :
      (tensorMatrix fun v : (Mᶜ : Finset V) ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ))ᴴ *
        tensorMatrix (fun v : (Mᶜ : Finset V) ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 :=
    tensorMatrix_conjTranspose_mul_self (fun v : (Mᶜ : Finset V) ↦ U v.1)
  have hsplit_prod : ∀ (a x : M → ZMod 2) (c z : (Mᶜ : Finset V) → ZMod 2),
      (∏ v : V, (U v : Matrix (ZMod 2) (ZMod 2) ℂ) (joinBits M a c v) (joinBits M x z v)) =
        tensorMatrix (fun v : M ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) a x *
        tensorMatrix (fun v : (Mᶜ : Finset V) ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) c z := by
    intro a x c z
    rw [← Finset.prod_mul_prod_compl M, tensorMatrix_apply, tensorMatrix_apply]
    congr 1
    · rw [← Finset.prod_coe_sort M]
      refine Finset.prod_congr rfl fun v _ ↦ by simp [joinBits, v.2]
    · rw [← Finset.prod_coe_sort Mᶜ]
      refine Finset.prod_congr rfl fun v _ ↦ by
        have hv : v.1 ∉ M := Finset.mem_compl.mp v.2
        simp [joinBits, hv]
  have hψ₂_val : ∀ (a : M → ZMod 2) (c : (Mᶜ : Finset V) → ZMod 2),
      ψ₂.ofLp (joinBits M a c) =
        Complex.exp (Complex.I * φ) *
          ∑ x : M → ZMod 2, ∑ z : (Mᶜ : Finset V) → ZMod 2,
            tensorMatrix (fun v : M ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) a x *
            tensorMatrix (fun v : (Mᶜ : Finset V) ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ)) c z *
            ψ₁.ofLp (joinBits M x z) := by
    intro a c
    have hx := congrFun (congrArg WithLp.ofLp h.symm) (joinBits M a c)
    rw [PiLp.smul_apply, smul_eq_mul, tensorLin_ofLp] at hx
    rw [hx]; congr 1
    rw [← Equiv.sum_comp (splitEquiv M), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    change (∏ v : V, (U v : Matrix (ZMod 2) (ZMod 2) ℂ) (joinBits M a c v) (joinBits M x z v)) *
        ψ₁.ofLp (joinBits M x z) = _
    rw [hsplit_prod]
  have hphase_norm : Complex.exp (Complex.I * φ) * conj (Complex.exp (Complex.I * φ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have : Complex.I * ↑φ + -Complex.I * ↑φ = 0 := by ring
    rw [this, Complex.exp_zero]
  set UM : Matrix (M → ZMod 2) (M → ZMod 2) ℂ :=
    tensorMatrix (fun v : M ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ))
  set UMc : Matrix ((Mᶜ : Finset V) → ZMod 2) ((Mᶜ : Finset V) → ZMod 2) ℂ :=
    tensorMatrix (fun v : (Mᶜ : Finset V) ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ))
  ext a b
  rw [reducedDensity_apply]
  have hterm : ∀ c : (Mᶜ : Finset V) → ZMod 2,
      ψ₂.ofLp (joinBits M a c) * conj (ψ₂.ofLp (joinBits M b c)) =
      ∑ x : M → ZMod 2, ∑ y : M → ZMod 2, ∑ z : (Mᶜ : Finset V) → ZMod 2,
        ∑ w : (Mᶜ : Finset V) → ZMod 2,
          UM a x * conj (UM b y) * ((conj (UMc c w) * UMc c z) *
            (ψ₁.ofLp (joinBits M x z) * conj (ψ₁.ofLp (joinBits M y w)))) := fun c ↦ by
    rw [hψ₂_val a c, hψ₂_val b c, map_mul]
    have h1 : conj (∑ y : M → ZMod 2, ∑ w : (Mᶜ : Finset V) → ZMod 2,
          UM b y * UMc c w * ψ₁.ofLp (joinBits M y w)) =
        ∑ y : M → ZMod 2, ∑ w : (Mᶜ : Finset V) → ZMod 2,
          conj (UM b y) * conj (UMc c w) * conj (ψ₁.ofLp (joinBits M y w)) := by
      simp only [map_sum, map_mul]
    rw [h1]
    have hp :
        (Complex.exp (Complex.I * φ) *
          ∑ x, ∑ z, UM a x * UMc c z * ψ₁.ofLp (joinBits M x z)) *
        (conj (Complex.exp (Complex.I * φ)) *
          ∑ y, ∑ w, conj (UM b y) * conj (UMc c w) * conj (ψ₁.ofLp (joinBits M y w))) =
        (∑ x, ∑ z, UM a x * UMc c z * ψ₁.ofLp (joinBits M x z)) *
        (∑ y, ∑ w, conj (UM b y) * conj (UMc c w) * conj (ψ₁.ofLp (joinBits M y w))) := by
      linear_combination (∑ x, ∑ z, UM a x * UMc c z * ψ₁.ofLp (joinBits M x z)) *
        (∑ y, ∑ w, conj (UM b y) * conj (UMc c w) * conj (ψ₁.ofLp (joinBits M y w))) *
        hphase_norm
    rw [hp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  have hrhs_expand :
      (UM * reducedDensity ψ₁ M * UMᴴ) a b =
      ∑ x : M → ZMod 2, ∑ y : M → ZMod 2,
        UM a x * conj (UM b y) *
          ∑ z : (Mᶜ : Finset V) → ZMod 2,
            ψ₁.ofLp (joinBits M x z) * conj (ψ₁.ofLp (joinBits M y z)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, reducedDensity_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hrhs_expand]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]
  have hdelta : ∀ w : (Mᶜ : Finset V) → ZMod 2,
      (∑ c : (Mᶜ : Finset V) → ZMod 2,
        UM a x * conj (UM b y) * ((conj (UMc c w) * UMc c z) *
          (ψ₁.ofLp (joinBits M x z) * conj (ψ₁.ofLp (joinBits M y w))))) =
      if w = z then
        UM a x * conj (UM b y) * (ψ₁.ofLp (joinBits M x z) * conj (ψ₁.ofLp (joinBits M y z)))
      else 0 := fun w ↦ by
    have h1 := congrFun (congrFun hUMc_unit w) z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Complex.star_def] at h1
    have hpull :
        (∑ c : (Mᶜ : Finset V) → ZMod 2,
          UM a x * conj (UM b y) * ((conj (UMc c w) * UMc c z) *
            (ψ₁.ofLp (joinBits M x z) * conj (ψ₁.ofLp (joinBits M y w))))) =
        (∑ c : (Mᶜ : Finset V) → ZMod 2, conj (UMc c w) * UMc c z) *
          (UM a x * conj (UM b y) * (ψ₁.ofLp (joinBits M x z) *
            conj (ψ₁.ofLp (joinBits M y w)))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hpull, h1]
    split_ifs with hw
    · subst hw; rw [one_mul]
    · rw [zero_mul]
  simp_rw [hdelta]
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The phase factor $\varepsilon(P) \in \mathbb{C}$ relating `P.toMatrix` to the tensor product
of Hermitian `pauli1` matrices. -/
def pauliHermPhase (P : PauliOp V) : ℂ :=
  Complex.I ^ (P.phase - ∑ q : V, ((P.xVec q * P.zVec q).val : ZMod 4)).val

omit [DecidableEq V] in
/-- Factorization of `P.toMatrix` using `pauliHermPhase`. -/
theorem pauliOp_toMatrix_eq_hermPhase_smul (P : PauliOp V) :
    P.toMatrix = pauliHermPhase P • tensorMatrix fun q ↦ pauli1 (P.xVec q) (P.zVec q) :=
  pauliOp_toMatrix_eq_tensorMatrix P

/-- Elements of `(graphStabilizerCode G).stabilizer` are uniquely determined by `(xVec, zVec)`. -/
theorem graphStab_symplectic_injective (G : SimpleGraph V) {P Q : PauliOp V}
    (hP : P ∈ (graphStabilizerCode G).stabilizer) (hQ : Q ∈ (graphStabilizerCode G).stabilizer)
    (hx : P.xVec = Q.xVec) (hz : P.zVec = Q.zVec) : P = Q := by
  have hmem : P * Q⁻¹ ∈ (graphStabilizerCode G).stabilizer :=
    (graphStabilizerCode G).stabilizer.mul_mem hP ((graphStabilizerCode G).stabilizer.inv_mem hQ)
  have hQinv_x : (Q⁻¹).xVec = Q.xVec := by
    have h := PauliOp.symplecticVec_inv Q
    ext v; have hv := congrArg Prod.fst (congrFun h v)
    simp only [PauliOp.symplecticVec_apply] at hv; exact hv
  have hQinv_z : (Q⁻¹).zVec = Q.zVec := by
    have h := PauliOp.symplecticVec_inv Q
    ext v; have hv := congrArg Prod.snd (congrFun h v)
    simp only [PauliOp.symplecticVec_apply] at hv; exact hv
  have hx0 : (P * Q⁻¹).xVec = 0 := by
    ext v
    have h := congrArg Prod.fst (congrFun (PauliOp.symplecticVec_mul P Q⁻¹) v)
    simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.fst_add, hQinv_x, hx,
      zmod2_add_self] at h
    exact h
  have hz0 : (P * Q⁻¹).zVec = 0 := by
    ext v
    have h := congrArg Prod.snd (congrFun (PauliOp.symplecticVec_mul P Q⁻¹) v)
    simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.snd_add, hQinv_z, hz,
      zmod2_add_self] at h
    exact h
  have hphase0 : (P * Q⁻¹).phase = 0 := by
    have hfix := (StabilizerCode.mem_codeSubspace_iff.mp (graphState_mem_codeSubspace G))
      (P * Q⁻¹) hmem
    have h0 := congrFun (congrArg WithLp.ofLp hfix) 0
    rw [PauliOp.toLin_def] at h0
    change ((P * Q⁻¹).toMatrix *ᵥ (graphState G).ofLp) 0 = (graphState G).ofLp 0 at h0
    simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, hx0, hz0, add_zero,
      Pi.zero_apply] at h0
    rw [Finset.sum_eq_single (0 : V → ZMod 2)] at h0
    · simp only [↓reduceIte, zero_mul, ZMod.val_zero, pow_zero, Finset.prod_const_one,
        mul_one] at h0
      have hne0 : (graphState G).ofLp 0 ≠ 0 := by
        rw [graphState_ofLp_eq_graphPhase, graphPhase_zero, mul_one]
        have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
        exact pow_ne_zero _ (inv_ne_zero hsq2)
      have hI1 : Complex.I ^ (P * Q⁻¹).phase.val = 1 :=
        mul_right_cancel₀ hne0 (by rwa [one_mul])
      have hcases : (P * Q⁻¹).phase = 0 ∨ (P * Q⁻¹).phase = 1 ∨ (P * Q⁻¹).phase = 2 ∨
          (P * Q⁻¹).phase = 3 := by
        generalize (P * Q⁻¹).phase = p; revert p; decide
      rcases hcases with h | h | h | h
      · exact h
      · rw [h, show (1 : ZMod 4).val = 1 by decide, pow_one] at hI1
        have him := congrArg Complex.im hI1; norm_num at him
      · rw [h, show (2 : ZMod 4).val = 2 by decide, Complex.I_sq] at hI1
        norm_num at hI1
      · rw [h, show (3 : ZMod 4).val = 3 by decide, pow_succ, pow_two, Complex.I_mul_I] at hI1
        have him := congrArg Complex.im hI1; norm_num at him
    · intro x _ hx'; rw [ite_eq_right hx'.symm, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPQ1 : P * Q⁻¹ = 1 := by
    cases hPQ : P * Q⁻¹ with
    | mk ph xv zv =>
      simp only [hPQ] at hphase0 hx0 hz0
      subst hphase0 hx0 hz0; rfl
  exact mul_inv_eq_one.mp hPQ1

/-- Every element of `(graphStabilizerCode G).stabilizer` squares to `1`. -/
theorem graphStab_sq_eq_one (G : SimpleGraph V) {P : PauliOp V}
    (hP : P ∈ (graphStabilizerCode G).stabilizer) : P * P = 1 := by
  have hmem : P * P ∈ (graphStabilizerCode G).stabilizer :=
    (graphStabilizerCode G).stabilizer.mul_mem hP hP
  have hx0 : (P * P).xVec = 0 := by
    ext v
    have h := congrArg Prod.fst (congrFun (PauliOp.symplecticVec_mul P P) v)
    simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.fst_add, zmod2_add_self] at h
    exact h
  have hz0 : (P * P).zVec = 0 := by
    ext v
    have h := congrArg Prod.snd (congrFun (PauliOp.symplecticVec_mul P P) v)
    simp only [PauliOp.symplecticVec_apply, Pi.add_apply, Prod.snd_add, zmod2_add_self] at h
    exact h
  exact graphStab_symplectic_injective G hmem (graphStabilizerCode G).stabilizer.one_mem hx0 hz0

/-- Every element of `(graphStabilizerCode G).stabilizer` has real sign
`pauliHermPhase P ∈ {±1}`. -/
theorem pauliHermPhase_mem_pm_one_of_mem_graphStab (G : SimpleGraph V) {P : PauliOp V}
    (hP : P ∈ (graphStabilizerCode G).stabilizer) :
    pauliHermPhase P = 1 ∨ pauliHermPhase P = -1 := by
  have hP_sq : P.toMatrix * P.toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, graphStab_sq_eq_one G hP, PauliOp.toMatrix_one]
  rw [pauliOp_toMatrix_eq_hermPhase_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    tensorMatrix_mul] at hP_sq
  have h1 : (fun q : V ↦ pauli1 (P.xVec q) (P.zVec q) * pauli1 (P.xVec q) (P.zVec q)) =
      fun _ ↦ 1 := funext fun q ↦ pauli1_mul_self _ _
  rw [h1, tensorMatrix_one] at hP_sq
  have h00 := congrFun (congrFun hP_sq 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hfac : (pauliHermPhase P - 1) * (pauliHermPhase P + 1) = 0 := by linear_combination h00
  rcases mul_eq_zero.mp hfac with h1' | hm1'
  · exact Or.inl (sub_eq_zero.mp h1')
  · exact Or.inr (eq_neg_of_add_eq_zero_left hm1')

/-- Every element of `(graphStabilizerCode G).stabilizer` has a Hermitian matrix. -/
theorem pauliOp_conjTranspose_of_mem_graphStab (G : SimpleGraph V) {P : PauliOp V}
    (hP : P ∈ (graphStabilizerCode G).stabilizer) : P.toMatrixᴴ = P.toMatrix := by
  rw [pauliOp_toMatrix_eq_hermPhase_smul, Matrix.conjTranspose_smul]
  have htm : (tensorMatrix fun q : V ↦ pauli1 (P.xVec q) (P.zVec q))ᴴ =
      tensorMatrix fun q : V ↦ pauli1 (P.xVec q) (P.zVec q) := by
    ext x y
    rw [Matrix.conjTranspose_apply, tensorMatrix_apply, tensorMatrix_apply, star_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hq := congrFun (congrFun (pauli1_conjTranspose (P.xVec q) (P.zVec q)) (x q)) (y q)
    simpa [Matrix.conjTranspose_apply] using hq
  rw [htm]
  rcases pauliHermPhase_mem_pm_one_of_mem_graphStab G hP with h1 | hm1
  · rw [h1]; simp
  · rw [hm1]; simp

/-- Projector formula: $|\psi\rangle\langle\psi| = 2^{-|V|} \sum_{P \in S_G} P$ for any graph state
$|G\rangle$. -/
theorem graphState_projector (G : SimpleGraph V) :
    let : Fintype (graphStabilizerCode G).stabilizer := Fintype.ofFinite _
    ((2 : ℂ) ^ Fintype.card V)⁻¹ •
      ∑ P : (graphStabilizerCode G).stabilizer, (P.1 : PauliOp V).toMatrix =
      Matrix.of fun x y ↦ (graphState G).ofLp x * conj ((graphState G).ofLp y) := by
  classical
  let : Fintype (graphStabilizerCode G).stabilizer := Fintype.ofFinite _
  let C := graphStabilizerCode G
  let ψ := graphState G
  have hcard : Fintype.card C.stabilizer = 2 ^ Fintype.card V := by
    have hfin : Module.finrank (ZMod 2) C.symplecticSubspace = Fintype.card V := by
      have h0 := numLogicalQubits_graphStabilizerCode G
      rw [StabilizerCode.numLogicalQubits_def] at h0
      have hle := C.finrank_symplecticSubspace_le_card
      change Fintype.card V - Module.finrank (ZMod 2) C.symplecticSubspace = 0 at h0
      omega
    have h1 : Fintype.card C.stabilizer = Fintype.card C.symplecticSubspace :=
      Fintype.card_congr C.stabilizerEquivSymplecticSubspace
    let b := Module.finBasisOfFinrankEq (ZMod 2) C.symplecticSubspace hfin
    have h2 : Fintype.card C.symplecticSubspace = Fintype.card (Fin (Fintype.card V) → ZMod 2) :=
      Fintype.card_congr b.equivFun.toEquiv
    rw [h1, h2]
    simp [Fintype.card_pi, ZMod.card]
  let Proj : Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
    ((2 : ℂ) ^ Fintype.card V)⁻¹ • ∑ P : C.stabilizer, P.1.toMatrix
  have hProj_herm : Projᴴ = Proj := by
    simp only [Proj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hreal : star (((2 : ℂ) ^ Fintype.card V)⁻¹) = ((2 : ℂ) ^ Fintype.card V)⁻¹ := by simp
    rw [hreal]
    congr 1
    exact Finset.sum_congr rfl fun P _ ↦ pauliOp_conjTranspose_of_mem_graphStab G P.2
  have hProj_fix_ψ : Proj *ᵥ ψ.ofLp = ψ.ofLp := by
    simp only [Proj, Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hterm : ∀ P : C.stabilizer, P.1.toMatrix *ᵥ ψ.ofLp = ψ.ofLp := fun P ↦ by
      have h := (StabilizerCode.mem_codeSubspace_iff.mp (graphState_mem_codeSubspace G)) P.1 P.2
      rw [PauliOp.toLin_def] at h
      exact congrArg WithLp.ofLp h
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcard]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), one_smul]
  have hProj_in_code : ∀ w : (V → ZMod 2) → ℂ, WithLp.toLp 2 (Proj *ᵥ w) ∈ C.codeSubspace := by
    intro w
    rw [StabilizerCode.mem_codeSubspace_iff]
    intro Q hQ
    ext x
    rw [PauliOp.toLin_def]
    change (Q.toMatrix *ᵥ (Proj *ᵥ w)) x = (Proj *ᵥ w) x
    rw [Matrix.mulVec_mulVec]
    have hQProj : Q.toMatrix * Proj = Proj := by
      simp only [Proj, Matrix.mul_smul, Finset.mul_sum]
      congr 1
      let eQ : C.stabilizer ≃ C.stabilizer := Equiv.mulLeft (⟨Q, hQ⟩ : C.stabilizer)
      have hreidx : ∑ P : C.stabilizer, (eQ P).1.toMatrix = ∑ P : C.stabilizer, P.1.toMatrix :=
        Equiv.sum_comp eQ (fun P : C.stabilizer ↦ P.1.toMatrix)
      rw [← hreidx]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      change Q.toMatrix * P.1.toMatrix = (Q * P.1).toMatrix
      rw [PauliOp.toMatrix_mul]
    rw [hQProj]
  have hProj_col : ∀ y : V → ZMod 2, ∃ c : ℂ, Proj *ᵥ Pi.single y 1 = c • ψ.ofLp := by
    intro y
    set u : QubitHilbert V := WithLp.toLp 2 (Proj *ᵥ Pi.single y 1)
    have hu_mem : u ∈ C.codeSubspace := hProj_in_code (Pi.single y 1)
    by_cases hu0 : u = 0
    · refine ⟨0, ?_⟩
      have h' := congrArg WithLp.ofLp hu0
      simpa [u] using h'
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let u' : QubitHilbert V := ((‖u‖ : ℂ)⁻¹) • u
      have hu'_mem : u' ∈ C.codeSubspace := C.codeSubspace.smul_mem _ hu_mem
      have hu'_norm : ‖u'‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨θ, hθ⟩ := exists_phase_eq_of_mem_maximal_codeSubspace C
        (numLogicalQubits_graphStabilizerCode G) (graphState_norm G) hu'_norm
        (graphState_mem_codeSubspace G) hu'_mem
      refine ⟨(‖u‖ : ℂ) * Complex.exp (Complex.I * θ), ?_⟩
      have hu_eq : u = ((‖u‖ : ℂ) * Complex.exp (Complex.I * θ)) • ψ := by
        rw [mul_smul, hθ]
        simp only [u', smul_smul]
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'), one_smul]
      exact congrArg WithLp.ofLp hu_eq
  ext x y
  obtain ⟨c, hc⟩ := hProj_col y
  have hProj_xy : Proj x y = c * ψ.ofLp x := by
    have h1 := congrFun hc x
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  have hc_val : c = conj (ψ.ofLp y) := by
    have hdot : ∑ z : V → ZMod 2, conj (ψ.ofLp z) * (Proj *ᵥ Pi.single y 1) z =
        conj (ψ.ofLp y) := by
      have h1 : ∀ z, (Proj *ᵥ Pi.single y 1) z = Proj z y := fun z ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp_rw [h1]
      have h2 : ∑ z : V → ZMod 2, conj (ψ.ofLp z) * Proj z y =
          conj (∑ z : V → ZMod 2, Projᴴ y z * ψ.ofLp z) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Matrix.conjTranspose_apply, map_mul, Complex.star_def, starRingEnd_self_apply,
          mul_comm]
      rw [h2, hProj_herm]
      have hfix_y := congrFun hProj_fix_ψ y
      simpa [Matrix.mulVec, dotProduct] using congrArg conj hfix_y
    rw [hc] at hdot
    simp only [Pi.smul_apply, smul_eq_mul] at hdot
    have hnorm_sq : ∑ z : V → ZMod 2, conj (ψ.ofLp z) * ψ.ofLp z = 1 := by
      have hn : ‖ψ‖ ^ 2 = 1 := by rw [graphState_norm G]; norm_num
      have hsum : (∑ z : V → ZMod 2, ‖ψ.ofLp z‖ ^ 2) = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq ψ
        simpa [hn, Real.norm_eq_abs, sq_abs] using hsq.symm
      have hC : ((∑ z : V → ZMod 2, ‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hsum
      rw [← hC]; push_cast
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hlhs : ∑ z : V → ZMod 2, conj (ψ.ofLp z) * (c * ψ.ofLp z) = c := by
      calc ∑ z, conj (ψ.ofLp z) * (c * ψ.ofLp z)
          = c * ∑ z, conj (ψ.ofLp z) * ψ.ofLp z := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ = c := by rw [hnorm_sq, mul_one]
    rw [hlhs] at hdot; exact hdot
  change Proj x y = ψ.ofLp x * conj (ψ.ofLp y)
  rw [hProj_xy, hc_val, mul_comm]

/-- Elements of `(graphStabilizerCode G).stabilizer` supported inside `M`. -/
def localStabFinset (G : SimpleGraph V) (M : Finset V) : Finset (PauliOp V) :=
  let : DecidablePred (· ∈ (graphStabilizerCode G).stabilizer) :=
    Classical.decPred (· ∈ (graphStabilizerCode G).stabilizer)
  Finset.univ.filter fun P : PauliOp V ↦
    P ∈ (graphStabilizerCode G).stabilizer ∧ ∀ v ∉ M, P.xVec v = 0 ∧ P.zVec v = 0

/-- Membership characterization for `localStabFinset`. -/
theorem mem_localStabFinset_iff (G : SimpleGraph V) (M : Finset V) (P : PauliOp V) :
    P ∈ localStabFinset G M ↔
      P ∈ (graphStabilizerCode G).stabilizer ∧ ∀ v ∉ M, P.xVec v = 0 ∧ P.zVec v = 0 := by
  classical
  simp [localStabFinset]

/-- Restriction of a Pauli operator `P` to the qubits in `M`, keeping its Hermitian sign. -/
def restrictPauliMat (M : Finset V) (P : PauliOp V) :
    Matrix (M → ZMod 2) (M → ZMod 2) ℂ :=
  pauliHermPhase P • tensorMatrix fun v : M ↦ pauli1 (P.xVec v.1) (P.zVec v.1)

omit [DecidableEq V] in
/-- Explicit tensor-product formula for `restrictPauliMat`. -/
theorem restrictPauliMat_eq (M : Finset V) (P : PauliOp V) :
    restrictPauliMat M P =
      pauliHermPhase P • tensorMatrix fun v : M ↦ pauli1 (P.xVec v.1) (P.zVec v.1) := by rfl

omit [DecidableEq V] in
/-- The restricted Pauli operator of `1 : PauliOp V` is the identity matrix. -/
theorem restrictPauliMat_one (M : Finset V) :
    restrictPauliMat M (1 : PauliOp V) = 1 := by
  have hph : pauliHermPhase (1 : PauliOp V) = 1 := by
    simp only [pauliHermPhase]
    have hx : ∀ v : V, (1 : PauliOp V).xVec v = 0 := fun _ ↦ rfl
    have hz : ∀ v : V, (1 : PauliOp V).zVec v = 0 := fun _ ↦ rfl
    simp [hx, hz]
  have hmat : (fun v : M ↦ pauli1 ((1 : PauliOp V).xVec v.1) ((1 : PauliOp V).zVec v.1)) =
      fun _ : M ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := funext fun v ↦ by
    change pauli1 0 0 = 1; exact pauli1_zero_zero
  rw [restrictPauliMat_eq, hph, one_smul, hmat, tensorMatrix_one]

/-- Exact stabilizer expansion of the reduced density matrix of a graph state. -/
theorem reducedDensity_graphState (G : SimpleGraph V) (M : Finset V) :
    reducedDensity (graphState G) M =
      ((2 : ℂ) ^ M.card)⁻¹ • ∑ P ∈ localStabFinset G M, restrictPauliMat M P := by
  classical
  let : Fintype (graphStabilizerCode G).stabilizer := Fintype.ofFinite _
  have hproj := graphState_projector G
  ext a b
  rw [reducedDensity_apply]
  have hterm : ∀ c : (Mᶜ : Finset V) → ZMod 2,
      (graphState G).ofLp (joinBits M a c) * conj ((graphState G).ofLp (joinBits M b c)) =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ *
        ∑ P : (graphStabilizerCode G).stabilizer,
          pauliHermPhase P.1 *
            (∏ v : M, pauli1 (P.1.xVec v.1) (P.1.zVec v.1) (a v) (b v)) *
            (∏ v : (Mᶜ : Finset V), pauli1 (P.1.xVec v.1) (P.1.zVec v.1) (c v) (c v)) := by
    intro c
    have h1 := congrFun (congrFun hproj.symm (joinBits M a c)) (joinBits M b c)
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h1
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [pauliOp_toMatrix_eq_hermPhase_smul, Matrix.smul_apply, smul_eq_mul, tensorMatrix_apply,
      ← Finset.prod_mul_prod_compl M, ← mul_assoc]
    congr 1
    · congr 1
      rw [← Finset.prod_coe_sort M]
      refine Finset.prod_congr rfl fun v _ ↦ by
        rw [joinBits_of_mem M a c v.2, joinBits_of_mem M b c v.2]
    · rw [← Finset.prod_coe_sort Mᶜ]
      refine Finset.prod_congr rfl fun v _ ↦ by
        have hv : v.1 ∉ M := Finset.mem_compl.mp v.2
        rw [joinBits_of_notMem M a c hv, joinBits_of_notMem M b c hv]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have htrace_compl : ∀ P : (graphStabilizerCode G).stabilizer,
      (∑ c : (Mᶜ : Finset V) → ZMod 2,
        pauliHermPhase P.1 * (∏ v : M, pauli1 (P.1.xVec v.1) (P.1.zVec v.1) (a v) (b v)) *
          (∏ v : (Mᶜ : Finset V), pauli1 (P.1.xVec v.1) (P.1.zVec v.1) (c v) (c v))) =
      if ∀ v ∉ M, P.1.xVec v = 0 ∧ P.1.zVec v = 0 then
        ((2 : ℂ) ^ Mᶜ.card) * restrictPauliMat M P.1 a b
      else 0 := by
    intro P
    rw [← Finset.mul_sum]
    have hprod_sum :
        (∑ c : (Mᶜ : Finset V) → ZMod 2,
          ∏ v : (Mᶜ : Finset V), pauli1 (P.1.xVec v.1) (P.1.zVec v.1) (c v) (c v)) =
        ∏ v : (Mᶜ : Finset V), Matrix.trace (pauli1 (P.1.xVec v.1) (P.1.zVec v.1)) := by
      simp only [Matrix.trace, Matrix.diag]
      exact (Fintype.prod_sum (fun (v : (Mᶜ : Finset V)) (b : ZMod 2) ↦
        pauli1 (P.1.xVec v.1) (P.1.zVec v.1) b b)).symm
    rw [hprod_sum]
    by_cases hsupp : ∀ v ∉ M, P.1.xVec v = 0 ∧ P.1.zVec v = 0
    · rw [ite_eq_left hsupp]
      have h2 : (∏ v : (Mᶜ : Finset V), Matrix.trace (pauli1 (P.1.xVec v.1) (P.1.zVec v.1))) =
          (2 : ℂ) ^ Mᶜ.card := by
        have hterm2 : ∀ v : (Mᶜ : Finset V),
            Matrix.trace (pauli1 (P.1.xVec v.1) (P.1.zVec v.1)) = 2 := fun v ↦ by
          rw [pauli1_trace_eq, ite_eq_left (hsupp v.1 (Finset.mem_compl.mp v.2))]
        simp_rw [hterm2, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [h2, restrictPauliMat, Matrix.smul_apply, smul_eq_mul, tensorMatrix_apply]; ring
    · rw [ite_eq_right hsupp]
      push Not at hsupp
      obtain ⟨v, hv, hne⟩ := hsupp
      have h0 :
          (∏ u : (Mᶜ : Finset V), Matrix.trace (pauli1 (P.1.xVec u.1) (P.1.zVec u.1))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨v, Finset.mem_compl.mpr hv⟩ : (Mᶜ : Finset V))) (by
          rw [pauli1_trace_eq]
          have hnot : ¬ (P.1.xVec v = 0 ∧ P.1.zVec v = 0) := fun ⟨h1, h2⟩ ↦ hne h1 h2
          simp [hnot])
      rw [h0, mul_zero]
  simp_rw [htrace_compl]
  rw [← Finset.sum_filter]
  have hsum_eq :
      (∑ P ∈ Finset.univ.filter (fun P : (graphStabilizerCode G).stabilizer ↦
          ∀ v ∉ M, P.1.xVec v = 0 ∧ P.1.zVec v = 0),
        ((2 : ℂ) ^ Mᶜ.card) * restrictPauliMat M P.1 a b) =
      ((2 : ℂ) ^ Mᶜ.card) * ∑ P ∈ localStabFinset G M, restrictPauliMat M P a b := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun P ↦ P.1) ?_ ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      exact (mem_localStabFinset_iff G M P.1).mpr ⟨P.2, hP⟩
    · intro P₁ _ P₂ _ h; exact Subtype.ext h
    · intro P hP
      rw [Finset.mem_coe, mem_localStabFinset_iff] at hP
      exact ⟨⟨P, hP.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2⟩), rfl⟩
    · intro _ _; rfl
  rw [hsum_eq, ← mul_assoc, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  have hcard_sum : M.card + Mᶜ.card = Fintype.card V := Finset.card_add_card_compl M
  rw [← hcard_sum, pow_add, mul_inv, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_one]

/-- Trace orthogonality of restricted local stabilizer operators. -/
theorem trace_restrictPauliMat_mul (G : SimpleGraph V) (M : Finset V) {P Q : PauliOp V}
    (hP : P ∈ localStabFinset G M) (hQ : Q ∈ localStabFinset G M) :
    Matrix.trace (restrictPauliMat M P * restrictPauliMat M Q) =
      if P = Q then (2 : ℂ) ^ M.card else 0 := by
  rw [mem_localStabFinset_iff] at hP hQ
  simp only [restrictPauliMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, tensorMatrix_mul]
  rw [Matrix.trace_smul]
  have htr : Matrix.trace (tensorMatrix fun v : M ↦
      pauli1 (P.xVec v.1) (P.zVec v.1) * pauli1 (Q.xVec v.1) (Q.zVec v.1)) =
      ∏ v : M, Matrix.trace (pauli1 (P.xVec v.1) (P.zVec v.1) *
        pauli1 (Q.xVec v.1) (Q.zVec v.1)) := by
    simp only [Matrix.trace, Matrix.diag, tensorMatrix_apply]
    exact (Fintype.prod_sum (fun (v : M) (b : ZMod 2) ↦
      (pauli1 (P.xVec v.1) (P.zVec v.1) * pauli1 (Q.xVec v.1) (Q.zVec v.1)) b b)).symm
  rw [htr]
  by_cases hPQ : P = Q
  · subst hPQ
    rw [ite_eq_left rfl]
    have hph : pauliHermPhase P * pauliHermPhase P = 1 := by
      rcases pauliHermPhase_mem_pm_one_of_mem_graphStab G hP.1 with h | h <;> simp [h]
    have h2 : (∏ v : M, Matrix.trace (pauli1 (P.xVec v.1) (P.zVec v.1) *
        pauli1 (P.xVec v.1) (P.zVec v.1))) = (2 : ℂ) ^ M.card := by
      have hterm : ∀ v : M,
          Matrix.trace (pauli1 (P.xVec v.1) (P.zVec v.1) * pauli1 (P.xVec v.1) (P.zVec v.1)) =
            2 := fun v ↦ by rw [pauli1_trace_mul]; simp
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [hph, h2, smul_eq_mul, one_mul]
  · rw [ite_eq_right hPQ]
    have hdiff : ∃ v : M, P.xVec v.1 ≠ Q.xVec v.1 ∨ P.zVec v.1 ≠ Q.zVec v.1 := by
      by_contra hall; push Not at hall
      refine hPQ (graphStab_symplectic_injective G hP.1 hQ.1 ?_ ?_)
      · ext v
        by_cases hv : v ∈ M
        · exact (hall ⟨v, hv⟩).1
        · rw [(hP.2 v hv).1, (hQ.2 v hv).1]
      · ext v
        by_cases hv : v ∈ M
        · exact (hall ⟨v, hv⟩).2
        · rw [(hP.2 v hv).2, (hQ.2 v hv).2]
    obtain ⟨v, hv⟩ := hdiff
    have h0 : (∏ u : M, Matrix.trace (pauli1 (P.xVec u.1) (P.zVec u.1) *
        pauli1 (Q.xVec u.1) (Q.zVec u.1))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by
        rw [pauli1_trace_mul]
        have hnot : ¬ (P.xVec v.1 = Q.xVec v.1 ∧ P.zVec v.1 = Q.zVec v.1) := fun ⟨h1, h2⟩ ↦
          hv.elim (fun h ↦ h h1) (fun h ↦ h h2)
        simp [hnot])
    rw [h0, smul_zero]

/-- LU-invariance of the local stabilizer subgroup cardinalities: for every subset `M ⊆ V`,
`(localStabFinset G₁ M).card = (localStabFinset G₂ M).card`. -/
theorem localStab_card_eq_of_luEquiv (G₁ G₂ : SimpleGraph V)
    (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (φ : ℝ)
    (h : Complex.exp (Complex.I * φ) • tensorLin U (graphState G₁) = graphState G₂)
    (M : Finset V) :
    (localStabFinset G₁ M).card = (localStabFinset G₂ M).card := by
  have hρ := reducedDensity_tensorLin U φ h M
  have htr_sq : Matrix.trace (reducedDensity (graphState G₂) M *
      reducedDensity (graphState G₂) M) =
      Matrix.trace (reducedDensity (graphState G₁) M * reducedDensity (graphState G₁) M) := by
    let UM := tensorMatrix (fun v : M ↦ (U v.1 : Matrix (ZMod 2) (ZMod 2) ℂ))
    have hUM : UMᴴ * UM = 1 := tensorMatrix_conjTranspose_mul_self (fun v : M ↦ U v.1)
    rw [hρ]
    change Matrix.trace ((UM * reducedDensity (graphState G₁) M * UMᴴ) *
      (UM * reducedDensity (graphState G₁) M * UMᴴ)) = _
    calc Matrix.trace ((UM * reducedDensity (graphState G₁) M * UMᴴ) *
            (UM * reducedDensity (graphState G₁) M * UMᴴ))
        = Matrix.trace (UM * (reducedDensity (graphState G₁) M * (UMᴴ * UM) *
            reducedDensity (graphState G₁) M) * UMᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((UM * (reducedDensity (graphState G₁) M *
            reducedDensity (graphState G₁) M)) * UMᴴ) := by
          rw [hUM, Matrix.mul_one]
      _ = Matrix.trace (UMᴴ * (UM * (reducedDensity (graphState G₁) M *
            reducedDensity (graphState G₁) M))) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc, hUM, Matrix.one_mul]
  have htr_val : ∀ G : SimpleGraph V,
      Matrix.trace (reducedDensity (graphState G) M * reducedDensity (graphState G) M) =
        ((2 : ℂ) ^ M.card)⁻¹ * ((localStabFinset G M).card : ℂ) := fun G ↦ by
    rw [reducedDensity_graphState G M, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
    have hsum :
        (∑ P ∈ localStabFinset G M,
          Matrix.trace (restrictPauliMat M P * ∑ Q ∈ localStabFinset G M, restrictPauliMat M Q)) =
        ((localStabFinset G M).card : ℂ) * (2 : ℂ) ^ M.card := by
      have hinner : ∀ P ∈ localStabFinset G M,
          Matrix.trace (restrictPauliMat M P * ∑ Q ∈ localStabFinset G M, restrictPauliMat M Q) =
            (2 : ℂ) ^ M.card := fun P hP ↦ by
        rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single P]
        · rw [trace_restrictPauliMat_mul G M hP hP, ite_eq_left rfl]
        · intro Q hQ hne; rw [trace_restrictPauliMat_mul G M hP hQ, ite_eq_right hne.symm]
        · intro h; exact (h hP).elim
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, smul_eq_mul]
    have h2ne : (2 : ℂ) ^ M.card ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2ne]
  rw [htr_val G₂, htr_val G₁] at htr_sq
  have hne : ((2 : ℂ) ^ M.card)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  have hC := mul_left_cancel₀ hne htr_sq
  exact_mod_cast hC.symm

end ReducedDensity

end Papers.arxiv_2603_25219

end

