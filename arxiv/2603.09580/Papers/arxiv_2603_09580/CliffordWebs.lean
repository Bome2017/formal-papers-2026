module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.Symplectic
import Mathlib.Tactic.Ring

/-!
# Clifford Pauli Webs: Lemma D.1 and Theorem 2.7

Using the Lagrangian symplectic reduction established in `Symplectic`, this module proves:

- Exact coincidence of `ZXDiagram.boundaryWebSubspace` with the Pauli stabilisers of `D.eval`
  for any nonzero Clifford diagram (`ZXDiagram.stabilizesMatrix_iff_mem_boundaryWebSubspace`);
- **Lemma D.1 (`lem:clifford-zx-pres`)**: semantically equal nonzero Clifford diagrams have the
  same boundary Pauli webs (`ZXDiagram.clifford_boundary_pauliWeb_preserved`), together with a
  compiling unit-scalar counterexample when `D.eval = 0`
  (`clifford_boundary_zero_counterexample`);
- **Theorem 2.7**: a nonzero Clifford diagram is a proportional isometry iff it admits logical
  Pauli webs `{ℓ_Z(i), ℓ_X(i)}` generating all logical Pauli webs modulo stabilisers
  (`ZXDiagram.clifford_isProportionalIsometry_iff_logicalPauliWebs`,
  `ZXDiagram.clifford_logical_generated_by_basis`), together with a compiling unit-scalar
  counterexample when `D.eval = 0` (`clifford_isometry_zero_counterexample`).

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Theorem 2.7 and Lemma D.1.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding
open scoped Matrix

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-- A boundary symplectic vector `v : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2` stabilizes a matrix `A`
if `A = ±(Q * A * P)` for the Hermitian Pauli operators `P` (inputs) and `Q` (outputs) induced by
`v`. -/
def StabilizesMatrix (A : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ)
    (v : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) : Prop :=
  ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
    A = s • ((PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * A *
      (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix)

/-- Any two boundary Pauli stabilisers of a nonzero matrix `A` have zero symplectic inner
product. -/
theorem symplecticInner_eq_zero_of_stabilizesMatrix
    {A : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ} (hA : A ≠ 0)
    {u v : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2}
    (hu : StabilizesMatrix A u) (hv : StabilizesMatrix A v) :
    PauliOp.symplecticInner u v = 0 := by
  obtain ⟨su, _, hAu⟩ := hu
  obtain ⟨sv, _, hAv⟩ := hv
  let Pu := PauliOp.ofLocalFactors 0 (fun i ↦ u (.inl i))
  let Qu := PauliOp.ofLocalFactors 0 (fun j ↦ u (.inr j))
  let Pv := PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))
  let Qv := PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))
  have h1 : A = (su * sv) • (Qu.toMatrix * Qv.toMatrix * A * (Pv.toMatrix * Pu.toMatrix)) := by
    calc
      A = su • (Qu.toMatrix * A * Pu.toMatrix) := hAu
      _ = su • (Qu.toMatrix * (sv • (Qv.toMatrix * A * Pv.toMatrix)) * Pu.toMatrix) := by
          conv_lhs => rw [hAv]
      _ = (su * sv) • (Qu.toMatrix * Qv.toMatrix * A * (Pv.toMatrix * Pu.toMatrix)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have h2 : A = (sv * su) • (Qv.toMatrix * Qu.toMatrix * A * (Pu.toMatrix * Pv.toMatrix)) := by
    calc
      A = sv • (Qv.toMatrix * A * Pv.toMatrix) := hAv
      _ = sv • (Qv.toMatrix * (su • (Qu.toMatrix * A * Pu.toMatrix)) * Pv.toMatrix) := by
          conv_lhs => rw [hAu]
      _ = (sv * su) • (Qv.toMatrix * Qu.toMatrix * A * (Pu.toMatrix * Pv.toMatrix)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have hQcomm := pauliOp_toMatrix_mul_comm_sign Qv Qu
  have hPcomm := pauliOp_toMatrix_mul_comm_sign Pu Pv
  have hsplit : PauliOp.symplecticInner u v =
      PauliOp.symplecticInner Qv.symplecticVec Qu.symplecticVec +
        PauliOp.symplecticInner Pu.symplecticVec Pv.symplecticVec := by
    rw [PauliOp.symplecticInner_def, Fintype.sum_sum_type, add_comm]
    congr 1
    · rw [PauliOp.symplecticInner_comm, PauliOp.symplecticInner_def]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Qu, Qv]
    · rw [PauliOp.symplecticInner_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Pu, Pv]
  have hsign : A = ((-1 : ℂ) ^ (PauliOp.symplecticInner u v).val) • A := by
    calc
      A = (sv * su) • (Qv.toMatrix * Qu.toMatrix * A * (Pu.toMatrix * Pv.toMatrix)) := h2
      _ = (sv * su) •
            ((((-1 : ℂ) ^ (PauliOp.symplecticInner Qv.symplecticVec Qu.symplecticVec).val) •
              (Qu.toMatrix * Qv.toMatrix)) * A *
            (((-1 : ℂ) ^ (PauliOp.symplecticInner Pu.symplecticVec Pv.symplecticVec).val) •
              (Pv.toMatrix * Pu.toMatrix))) := by rw [hQcomm, hPcomm]
      _ = (((-1 : ℂ) ^ (PauliOp.symplecticInner Qv.symplecticVec Qu.symplecticVec).val) *
            ((-1 : ℂ) ^ (PauliOp.symplecticInner Pu.symplecticVec Pv.symplecticVec).val)) •
            ((su * sv) • (Qu.toMatrix * Qv.toMatrix * A * (Pv.toMatrix * Pu.toMatrix))) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; ring
      _ = ((-1 : ℂ) ^ (PauliOp.symplecticInner u v).val) • A := by
          rw [← h1, ← neg_one_pow_zmod2_add, ← hsplit]
  have hne0 : ∃ y x, A y x ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun y x ↦ h y x)
  obtain ⟨y, x, hyx⟩ := hne0
  have hval := congrFun (congrFun hsign y) x
  simp only [Matrix.smul_apply, smul_eq_mul] at hval
  have hone : (-1 : ℂ) ^ (PauliOp.symplecticInner u v).val = 1 :=
    mul_right_cancel₀ hyx (by simpa [one_mul] using hval.symm)
  exact (neg_one_pow_zmod2_eq_iff _ 0).mp (by simpa using hone)

/-- For a nonzero Clifford diagram `D`, a boundary symplectic vector stabilizes `D.eval` if and
only if it lies in `D.boundaryWebSubspace`. -/
theorem stabilizesMatrix_iff_mem_boundaryWebSubspace (D : ZXDiagram.{u} n m)
    (hC : D.IsClifford) (hne : D.eval ≠ 0) (v : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) :
    StabilizesMatrix D.eval v ↔ v ∈ D.boundaryWebSubspace := by
  constructor
  · intro hv
    rw [← D.boundaryWebSubspace_orthogonal_eq hC]
    intro u hu
    obtain ⟨w, hw, rfl⟩ := (D.mem_boundaryWebSubspace_iff u).mp hu
    obtain ⟨s, hs, hstab⟩ := D.pauliWeb_stabilizes_eval_sign hw
    have hu_stab : StabilizesMatrix D.eval (D.boundarySymplectic w) := by
      refine ⟨s, hs, ?_⟩
      rwa [← D.inputPauli_eq_ofLocalFactors_boundary, ← D.outputPauli_eq_ofLocalFactors_boundary]
    rw [PauliOp.symplecticBilin_apply]
    exact symplecticInner_eq_zero_of_stabilizesMatrix hne hu_stab hv
  · intro hv
    obtain ⟨w, hw, rfl⟩ := (D.mem_boundaryWebSubspace_iff v).mp hv
    obtain ⟨s, hs, hstab⟩ := D.pauliWeb_stabilizes_eval_sign hw
    refine ⟨s, hs, ?_⟩
    rwa [← D.inputPauli_eq_ofLocalFactors_boundary, ← D.outputPauli_eq_ofLocalFactors_boundary]

/-- **Lemma D.1 (`lem:clifford-zx-pres`)**: for two Clifford ZX-diagrams `D, D'` with equal
nonzero semantics `⟦D⟧ = ⟦D'⟧ ≠ 0`, every Pauli web `w` on `D` has a corresponding Pauli web `w'`
on `D'` with identical boundary colouring. -/
theorem clifford_boundary_pauliWeb_preserved {D D' : ZXDiagram.{u} n m}
    (hC : D.IsClifford) (hC' : D'.IsClifford) (heval : D.eval = D'.eval) (hne : D.eval ≠ 0)
    {w : PauliOp D.Wire} (hweb : D.IsPauliWeb w) :
    ∃ w' : PauliOp D'.Wire,
      D'.IsPauliWeb w' ∧ D'.boundarySymplectic w' = D.boundarySymplectic w := by
  have hmem : D.boundarySymplectic w ∈ D.boundaryWebSubspace :=
    (D.mem_boundaryWebSubspace_iff _).mpr ⟨w, hweb, rfl⟩
  have hstab : StabilizesMatrix D.eval (D.boundarySymplectic w) :=
    (D.stabilizesMatrix_iff_mem_boundaryWebSubspace hC hne _).mpr hmem
  rw [heval] at hstab hne
  have hmem' : D.boundarySymplectic w ∈ D'.boundaryWebSubspace :=
    (D'.stabilizesMatrix_iff_mem_boundaryWebSubspace hC' hne _).mp hstab
  exact (D'.mem_boundaryWebSubspace_iff _).mp hmem'

/-- A ZX-diagram `D` is a proportional isometry if `⟦D⟧ᴴ ⟦D⟧ = c • 1` for some `c > 0`
(i.e. `⟦D⟧` is an isometry up to a positive scalar normalization). -/
def IsProportionalIsometry (D : ZXDiagram.{u} n m) : Prop :=
  ∃ c : ℝ, 0 < c ∧ D.eval.conjTranspose * D.eval = (c : ℂ) • 1

/-- Semantic unfolding of `IsProportionalIsometry`. -/
theorem isProportionalIsometry_iff (D : ZXDiagram.{u} n m) :
    D.IsProportionalIsometry ↔
      ∃ c : ℝ, 0 < c ∧ D.eval.conjTranspose * D.eval = (c : ℂ) • 1 :=
  Iff.rfl

/-- Any proportional isometry has nonzero semantics `⟦D⟧ ≠ 0`. -/
theorem IsProportionalIsometry.eval_ne_zero {D : ZXDiagram.{u} n m}
    (h : D.IsProportionalIsometry) : D.eval ≠ 0 := by
  obtain ⟨c, hc, hmul⟩ := h
  intro h0
  rw [h0, Matrix.mul_zero] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact (ne_of_gt hc) (Complex.ofReal_eq_zero.mp h00.symm)

/-- A proportional isometry has no nontrivial costabiliser Pauli web (any Pauli web with no output
support also has no input support). -/
theorem no_costabiliser_of_isProportionalIsometry {D : ZXDiagram.{u} n m}
    (hiso : D.IsProportionalIsometry) {w : PauliOp D.Wire} (hweb : D.IsPauliWeb w)
    (hnoO : D.noOutputSupport w) : D.noInputSupport w := by
  obtain ⟨c, hc, hmul⟩ := hiso
  obtain ⟨s, _, hstab⟩ := D.pauliWeb_stabilizes_eval_sign hweb
  have hQ1 : D.outputPauli w = 1 := by
    ext j
    · rw [outputPauli_phase, PauliOp.phase_one]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hk := (D.noOutputSupport_iff w).mp hnoO k
        rw [PauliOp.symplecticVec_apply] at hk
        have hxk : w.xVec (D.outputs k) = 0 := congrArg Prod.fst hk
        rw [hxk]; simp
    · rw [outputPauli_xVec, PauliOp.xVec_one, Pi.zero_apply]
      have hj := (D.noOutputSupport_iff w).mp hnoO j
      rw [PauliOp.symplecticVec_apply] at hj
      exact congrArg Prod.fst hj
    · rw [outputPauli_zVec, PauliOp.zVec_one, Pi.zero_apply]
      have hj := (D.noOutputSupport_iff w).mp hnoO j
      rw [PauliOp.symplecticVec_apply] at hj
      exact congrArg Prod.snd hj
  rw [hQ1, PauliOp.toMatrix_one, Matrix.one_mul] at hstab
  have hPeq : (c : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
      (s * (c : ℂ)) • (D.inputPauli w).toMatrix := by
    calc
      (c : ℂ) • 1 = D.eval.conjTranspose * D.eval := hmul.symm
      _ = D.eval.conjTranspose * (s • (D.eval * (D.inputPauli w).toMatrix)) := by
          conv_lhs => arg 2; rw [hstab]
      _ = s • ((D.eval.conjTranspose * D.eval) * (D.inputPauli w).toMatrix) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (s * (c : ℂ)) • (D.inputPauli w).toMatrix := by
          rw [hmul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have htr := congrArg Matrix.trace hPeq
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, PauliOp.trace_toMatrix] at htr
  by_cases hxz : (D.inputPauli w).xVec = 0 ∧ (D.inputPauli w).zVec = 0
  · rw [D.noInputSupport_iff]
    intro i
    have hx := congrFun hxz.1 i; have hz := congrFun hxz.2 i
    simp only [inputPauli_xVec, inputPauli_zVec, Pi.zero_apply] at hx hz
    rw [PauliOp.symplecticVec_apply]; exact Prod.ext hx hz
  · rw [ite_eq_right_iff.mpr (fun h' ↦ (hxz h').elim), mul_zero] at htr
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
    have h2_ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
    exact (mul_ne_zero hc_ne h2_ne htr).elim

/-- **Theorem 2.7** (characterization of Clifford isometries via logical Pauli webs):
a nonzero Clifford ZX-diagram `D` is an isometry (up to a positive scalar) if and only if there
exist logical Pauli webs `{ℓ_Z(i), ℓ_X(i)}_{i ∈ I}` restricting to `Z_i` and `X_i` on inputs
(in which case every Pauli web's boundary colouring is generated by `{ℓ_Z(i), ℓ_X(i)}` modulo
stabiliser Pauli webs, with no nontrivial costabilisers). -/
theorem clifford_isProportionalIsometry_iff_logicalPauliWebs (D : ZXDiagram.{u} n m)
    (hC : D.IsClifford) (hne : D.eval ≠ 0) :
    D.IsProportionalIsometry ↔
      (∃ (lZ lX : Fin n → PauliOp D.Wire),
        (∀ i, D.IsPauliWeb (lZ i) ∧ D.isInputZ i (lZ i)) ∧
        (∀ i, D.IsPauliWeb (lX i) ∧ D.isInputX i (lX i))) := by
  constructor
  · intro hiso
    let πI : ((Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) :=
      { toFun := fun b i ↦ b (.inl i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsurj : D.boundaryWebSubspace.map πI = ⊤ := by
      have horth : PauliOp.symplecticBilin.orthogonal (D.boundaryWebSubspace.map πI) = ⊥ := by
        ext p
        simp only [Submodule.mem_bot]
        constructor
        · intro hp
          have hmem : Sum.elim p (0 : Fin m → ZMod 2 × ZMod 2) ∈
              PauliOp.symplecticBilin.orthogonal D.boundaryWebSubspace := by
            intro b hb
            rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_sum_type]
            have h1 := hp (πI b) ⟨b, hb, rfl⟩
            rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at h1
            have h2 : (∑ j : Fin m, ((b (.inr j)).1 * ((0 : Fin m → ZMod 2 × ZMod 2) j).2 +
                (b (.inr j)).2 * ((0 : Fin m → ZMod 2 × ZMod 2) j).1)) = 0 := by simp
            simpa only [πI, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, h2,
              add_zero] using h1
          rw [D.boundaryWebSubspace_orthogonal_eq hC] at hmem
          obtain ⟨w, hw, hbw⟩ := (D.mem_boundaryWebSubspace_iff _).mp hmem
          have hnoO : D.noOutputSupport w := (D.noOutputSupport_iff w).mpr fun j ↦ by
            have hj := congrFun hbw (.inr j)
            rw [boundarySymplectic_inr] at hj; exact hj
          have hnoI := (D.noInputSupport_iff w).mp
            (no_costabiliser_of_isProportionalIsometry hiso hw hnoO)
          funext i
          have hi := congrFun hbw (.inl i)
          rw [boundarySymplectic_inl, hnoI i] at hi
          exact hi.symm
        · rintro rfl; exact (PauliOp.symplecticBilin.orthogonal _).zero_mem
      have hfr := congrArg (fun S : Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2) ↦
        Module.finrank (ZMod 2) S) horth
      rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
        finrank_bot] at hfr
      have hle : Module.finrank (ZMod 2) (D.boundaryWebSubspace.map πI) ≤
          Module.finrank (ZMod 2) (Fin n → ZMod 2 × ZMod 2) := Submodule.finrank_le _
      exact Submodule.eq_top_of_finrank_eq (by omega)
    have hex : ∀ p : Fin n → ZMod 2 × ZMod 2,
        ∃ w : PauliOp D.Wire, D.IsPauliWeb w ∧ ∀ i, w.symplecticVec (D.inputs i) = p i := by
      intro p
      have hp : p ∈ D.boundaryWebSubspace.map πI := by rw [hsurj]; trivial
      rcases hp with ⟨b, hb, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (D.mem_boundaryWebSubspace_iff b).mp hb
      exact ⟨w, hw, fun i ↦ by simp [πI]⟩
    choose lZ hlZ using fun i : Fin n ↦ hex (fun i' ↦ if i' = i then (0, 1) else (0, 0))
    choose lX hlX using fun i : Fin n ↦ hex (fun i' ↦ if i' = i then (1, 0) else (0, 0))
    exact ⟨lZ, lX, fun i ↦ ⟨(hlZ i).1, (D.isInputZ_iff i _).mpr (hlZ i).2⟩,
      fun i ↦ ⟨(hlX i).1, (D.isInputX_iff i _).mpr (hlX i).2⟩⟩
  · rintro ⟨lZ, lX, hlZ, hlX⟩
    have hcomm : ∀ w : PauliOp D.Wire, D.IsPauliWeb w →
        (D.inputPauli w).toMatrix * (D.eval.conjTranspose * D.eval) =
          (D.eval.conjTranspose * D.eval) * (D.inputPauli w).toMatrix := by
      intro w hweb
      obtain ⟨s, hs, hstab⟩ := D.pauliWeb_stabilizes_eval_sign hweb
      set P := D.inputPauli w
      set Q := D.outputPauli w
      have hP_herm : P.toMatrix.conjTranspose = P.toMatrix := by
        dsimp only [P]
        rw [D.inputPauli_eq_ofLocalFactors_boundary]
        exact ofLocalFactors_zero_toMatrix_conjTranspose _
      have hP_sq : P.toMatrix * P.toMatrix = 1 := by
        dsimp only [P]
        rw [D.inputPauli_eq_ofLocalFactors_boundary, ← PauliOp.toMatrix_mul,
          PauliOp.ofLocalFactors_zero_mul_self, PauliOp.toMatrix_one]
      have hQ_unit : Q.toMatrix.conjTranspose * Q.toMatrix = 1 :=
        PauliOp.toMatrix_conjTranspose_mul_self Q
      have hs_sq : star s * s = 1 := by rcases hs with rfl | rfl <;> simp
      have hconj : P.toMatrix * (D.eval.conjTranspose * D.eval) * P.toMatrix =
          D.eval.conjTranspose * D.eval := by
        calc
          P.toMatrix * (D.eval.conjTranspose * D.eval) * P.toMatrix
            = (star s * s) • (P.toMatrix.conjTranspose * D.eval.conjTranspose *
                (Q.toMatrix.conjTranspose * Q.toMatrix) * D.eval * P.toMatrix) := by
              rw [hs_sq, one_smul, hP_herm, hQ_unit, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = (s • (Q.toMatrix * D.eval * P.toMatrix)).conjTranspose *
                (s • (Q.toMatrix * D.eval * P.toMatrix)) := by
              simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
                Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm s (star s)]
          _ = D.eval.conjTranspose * D.eval := by rw [← hstab]
      calc
        P.toMatrix * (D.eval.conjTranspose * D.eval)
          = P.toMatrix * (D.eval.conjTranspose * D.eval) * (P.toMatrix * P.toMatrix) := by
            rw [hP_sq, Matrix.mul_one]
        _ = (P.toMatrix * (D.eval.conjTranspose * D.eval) * P.toMatrix) * P.toMatrix := by
            simp only [Matrix.mul_assoc]
        _ = (D.eval.conjTranspose * D.eval) * P.toMatrix := by rw [hconj]
    have hZ : ∀ i : Fin n,
        (PauliOp.pauliZ (Function.update 0 i 1)).toMatrix * (D.eval.conjTranspose * D.eval) =
          (D.eval.conjTranspose * D.eval) * (PauliOp.pauliZ (Function.update 0 i 1)).toMatrix := by
      intro i
      have hEq : D.inputPauli (lZ i) = PauliOp.pauliZ (Function.update 0 i 1) := by
        ext k
        · rw [inputPauli_phase, PauliOp.phase_pauliZ]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hj := (D.isInputZ_iff i _).mp (hlZ i).2 j; rw [PauliOp.symplecticVec_apply] at hj
            have hxj : (lZ i).xVec (D.inputs j) = 0 := by
              have h1 := congrArg Prod.fst hj; split_ifs at h1 <;> exact h1
            rw [hxj]; simp
        · rw [inputPauli_xVec, PauliOp.xVec_pauliZ, Pi.zero_apply]
          have hk := (D.isInputZ_iff i _).mp (hlZ i).2 k; rw [PauliOp.symplecticVec_apply] at hk
          have hxk := congrArg Prod.fst hk; split_ifs at hxk <;> exact hxk
        · rw [inputPauli_zVec, PauliOp.zVec_pauliZ]
          have hk := (D.isInputZ_iff i _).mp (hlZ i).2 k; rw [PauliOp.symplecticVec_apply] at hk
          have hzk := congrArg Prod.snd hk
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte] at hzk; rw [hzk]; simp
          · simp only [hki, ↓reduceIte] at hzk; rw [hzk]; simp [hki]
      rw [← hEq]; exact hcomm (lZ i) (hlZ i).1
    have hX : ∀ i : Fin n,
        (PauliOp.pauliX (Function.update 0 i 1)).toMatrix * (D.eval.conjTranspose * D.eval) =
          (D.eval.conjTranspose * D.eval) * (PauliOp.pauliX (Function.update 0 i 1)).toMatrix := by
      intro i
      have hEq : D.inputPauli (lX i) = PauliOp.pauliX (Function.update 0 i 1) := by
        ext k
        · rw [inputPauli_phase, PauliOp.phase_pauliX]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hj := (D.isInputX_iff i _).mp (hlX i).2 j; rw [PauliOp.symplecticVec_apply] at hj
            have hzj : (lX i).zVec (D.inputs j) = 0 := by
              have h2 := congrArg Prod.snd hj; split_ifs at h2 <;> exact h2
            rw [hzj]; simp
        · rw [inputPauli_xVec, PauliOp.xVec_pauliX]
          have hk := (D.isInputX_iff i _).mp (hlX i).2 k; rw [PauliOp.symplecticVec_apply] at hk
          have hxk := congrArg Prod.fst hk
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte] at hxk; rw [hxk]; simp
          · simp only [hki, ↓reduceIte] at hxk; rw [hxk]; simp [hki]
        · rw [inputPauli_zVec, PauliOp.zVec_pauliX, Pi.zero_apply]
          have hk := (D.isInputX_iff i _).mp (hlX i).2 k; rw [PauliOp.symplecticVec_apply] at hk
          have hzk := congrArg Prod.snd hk; split_ifs at hzk <;> exact hzk
      rw [← hEq]; exact hcomm (lX i) (hlX i).1
    have hscal := eq_smul_one_of_commute_pauliZX hZ hX
    let c : ℝ := ∑ y : Fin m → ZMod 2, Complex.normSq (D.eval y 0)
    have hc_eq : (D.eval.conjTranspose * D.eval) 0 0 = (c : ℂ) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, c, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hmul : D.eval.conjTranspose * D.eval = (c : ℂ) • 1 := by rwa [← hc_eq]
    have hc_pos : 0 < c := by
      have hne0 : ∃ y x, D.eval y x ≠ 0 := by
        by_contra h; push Not at h; exact hne (Matrix.ext fun y x ↦ h y x)
      obtain ⟨y₀, x₀, hyx⟩ := hne0
      have hdiag : (D.eval.conjTranspose * D.eval) x₀ x₀ = (c : ℂ) := by
        rw [hmul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hx_eq : (D.eval.conjTranspose * D.eval) x₀ x₀ =
          ((∑ y : Fin m → ZMod 2, Complex.normSq (D.eval y x₀) : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hc_real : c = ∑ y : Fin m → ZMod 2, Complex.normSq (D.eval y x₀) :=
        Complex.ofReal_injective (hdiag.symm.trans hx_eq)
      rw [hc_real]
      exact Finset.sum_pos' (fun y _ ↦ Complex.normSq_nonneg _)
        ⟨y₀, Finset.mem_univ _, Complex.normSq_pos.mpr hyx⟩
    exact ⟨c, hc_pos, hmul⟩

/-- Corollary of Theorem 2.7: given logical Pauli webs `{ℓ_Z(i), ℓ_X(i)}` on a Clifford diagram,
every Pauli web `w` decomposes (up to phase) as a product of `{ℓ_Z(i), ℓ_X(i)}` and a stabiliser
(no-input-support) Pauli web. -/
theorem clifford_logical_generated_by_basis (D : ZXDiagram.{u} n m)
    {lZ lX : Fin n → PauliOp D.Wire}
    (hlZ : ∀ i, D.IsPauliWeb (lZ i) ∧ D.isInputZ i (lZ i))
    (hlX : ∀ i, D.IsPauliWeb (lX i) ∧ D.isInputX i (lX i))
    {w : PauliOp D.Wire} (hweb : D.IsPauliWeb w) :
    ∃ s : PauliOp D.Wire, D.IsPauliWeb s ∧ D.noInputSupport s ∧
      w.symplecticVec =
        (((List.finRange n).map fun i ↦ if w.zVec (D.inputs i) = 1 then lZ i else 1).prod *
          ((List.finRange n).map fun i ↦ if w.xVec (D.inputs i) = 1 then lX i else 1).prod *
          s).symplecticVec := by
  let fZ : Fin n → PauliOp D.Wire := fun i ↦ if w.zVec (D.inputs i) = 1 then lZ i else 1
  let fX : Fin n → PauliOp D.Wire := fun i ↦ if w.xVec (D.inputs i) = 1 then lX i else 1
  let gZ : PauliOp D.Wire := ((List.finRange n).map fZ).prod
  let gX : PauliOp D.Wire := ((List.finRange n).map fX).prod
  have hlist_web : ∀ (L : List (Fin n)) (f : Fin n → PauliOp D.Wire),
      (∀ i, D.IsPauliWeb (f i)) → D.IsPauliWeb (L.map f).prod := by
    intro L f hf
    induction L with
    | nil => simpa using D.isPauliWeb_one
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hf a).mul ih
  have hgZ_web : D.IsPauliWeb gZ := hlist_web _ fZ fun i ↦ by
    dsimp only [fZ]; split_ifs
    · exact (hlZ i).1
    · exact D.isPauliWeb_one
  have hgX_web : D.IsPauliWeb gX := hlist_web _ fX fun i ↦ by
    dsimp only [fX]; split_ifs
    · exact (hlX i).1
    · exact D.isPauliWeb_one
  have hlist_symp : ∀ (L : List (Fin n)) (f : Fin n → PauliOp D.Wire),
      (L.map f).prod.symplecticVec = (L.map fun i ↦ (f i).symplecticVec).sum := by
    intro L f
    induction L with
    | nil => simp [PauliOp.symplecticVec_one]
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, PauliOp.symplecticVec_mul, ih, List.sum_cons]
  have hsum_finRange : ∀ (g : Fin n → D.Wire → ZMod 2 × ZMod 2),
      ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
    intro g
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    congr 1; ext i; simp
  let s : PauliOp D.Wire := (gZ * gX) * w
  refine ⟨s, (hgZ_web.mul hgX_web).mul hweb, ?_, ?_⟩
  · rw [D.noInputSupport_iff]
    intro i
    rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul, Pi.add_apply, Pi.add_apply,
      hlist_symp, hlist_symp, hsum_finRange, hsum_finRange, Finset.sum_apply, Finset.sum_apply]
    have h1 : (∑ k : Fin n, (fZ k).symplecticVec (D.inputs i)) = (0, w.zVec (D.inputs i)) := by
      rw [Fintype.sum_eq_single i]
      · dsimp only [fZ]
        rcases zmod2_cases (w.zVec (D.inputs i)) with h0 | h1
        · simp [h0]
        · have hi := (D.isInputZ_iff i _).mp (hlZ i).2 i
          simp only [↓reduceIte] at hi
          rw [h1]; simp only [↓reduceIte]; exact hi
      · intro k hki
        dsimp only [fZ]; split_ifs
        · rw [(D.isInputZ_iff k _).mp (hlZ k).2 i,
            ite_eq_right_iff.mpr (fun h' ↦ (hki h'.symm).elim)]; rfl
        · simp
    have h2 : (∑ k : Fin n, (fX k).symplecticVec (D.inputs i)) = (w.xVec (D.inputs i), 0) := by
      rw [Fintype.sum_eq_single i]
      · dsimp only [fX]
        rcases zmod2_cases (w.xVec (D.inputs i)) with h0 | h1
        · simp [h0]
        · have hi := (D.isInputX_iff i _).mp (hlX i).2 i
          simp only [↓reduceIte] at hi
          rw [h1]; simp only [↓reduceIte]; exact hi
      · intro k hki
        dsimp only [fX]; split_ifs
        · rw [(D.isInputX_iff k _).mp (hlX k).2 i,
            ite_eq_right_iff.mpr (fun h' ↦ (hki h'.symm).elim)]; rfl
        · simp
    rw [h1, h2, PauliOp.symplecticVec_apply]
    ext <;> simp [zmod2_add_self]
  · change w.symplecticVec = (gZ * gX * s).symplecticVec
    simp only [s, PauliOp.symplecticVec_mul]
    funext e; ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add,
      PauliOp.symplecticVec_apply] <;>
      rw [← add_assoc, zmod2_add_self, zero_add]

end ZXDiagram

/-! ### Compiling counterexamples when `⟦D⟧ = 0` (see `README.md` `## Formalization Notes`) -/

/-- A `1 → 1` Clifford ZX-diagram with unit scalar `1` consisting of one identity wire plus a
disconnected 0-legged `Z(π)` spider (so `⟦D⟧ = 0`, yet logical `Z` and `X` Pauli webs exist). -/
noncomputable def zeroEvalIdentityDiagram : ZXDiagram.{0} 1 1 where
  Node := PUnit
  Wire := PUnit
  adj _ _ := False
  nodeType _ := .Z
  phase _ := Real.pi
  inputs := ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  outputs := ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  scalar := 1
  phase_H _ h := nomatch h
  card_adj_H _ h := nomatch h
  wire_endpoints e := by
    cases e
    have h0 : (Finset.univ.filter fun _ : PUnit.{1} ↦ False).card = 0 := rfl
    have hI : (PUnit.unit : PUnit.{1}) ∈
        Set.range (⟨fun _ : Fin 1 ↦ (PUnit.unit : PUnit.{1}),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ PUnit.{1}) := ⟨0, rfl⟩
    simp only [h0, hI, ↓reduceIte]

/-- A `1 → 1` Clifford ZX-diagram with unit scalar `1` consisting of two 1-legged `Z(0)` spiders
(one on the input, one on the output) plus a disconnected 0-legged `Z(π)` spider (so `⟦D⟧ = 0`,
and no Pauli web has `Z`-support on the input wire). -/
noncomputable def zeroEvalBrokenDiagram : ZXDiagram.{0} 1 1 where
  Node := Fin 3
  Wire := Fin 2
  adj ν e := (ν = 0 ∧ e = 0) ∨ (ν = 1 ∧ e = 1)
  nodeType _ := .Z
  phase ν := if ν = 2 then Real.pi else 0
  inputs := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  outputs := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  scalar := 1
  phase_H _ h := nomatch h
  card_adj_H _ h := nomatch h
  wire_endpoints e := by
    fin_cases e
    · have h0 : (Finset.univ.filter fun ν : Fin 3 ↦
          (ν = 0 ∧ (⟨0, by decide⟩ : Fin 2) = 0) ∨
          (ν = 1 ∧ (⟨0, by decide⟩ : Fin 2) = 1)).card = 1 := by decide
      have hI : (⟨0, by decide⟩ : Fin 2) ∈ Set.range (⟨fun _ : Fin 1 ↦ (0 : Fin 2),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) := ⟨0, rfl⟩
      have hO : (⟨0, by decide⟩ : Fin 2) ∉ Set.range (⟨fun _ : Fin 1 ↦ (1 : Fin 2),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) := by
        rintro ⟨_, h⟩; exact (by decide : (1 : Fin 2) ≠ 0) h
      simp only [h0, hI, hO, ↓reduceIte]
    · have h0 : (Finset.univ.filter fun ν : Fin 3 ↦
          (ν = 0 ∧ (⟨1, by decide⟩ : Fin 2) = 0) ∨
          (ν = 1 ∧ (⟨1, by decide⟩ : Fin 2) = 1)).card = 1 := by decide
      have hI : (⟨1, by decide⟩ : Fin 2) ∉ Set.range (⟨fun _ : Fin 1 ↦ (0 : Fin 2),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) := by
        rintro ⟨_, h⟩; exact (by decide : (0 : Fin 2) ≠ 1) h
      have hO : (⟨1, by decide⟩ : Fin 2) ∈ Set.range (⟨fun _ : Fin 1 ↦ (1 : Fin 2),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) := ⟨0, rfl⟩
      simp only [h0, hI, hO, ↓reduceIte]

/-- **Counterexample to Lemma D.1 without `⟦D⟧ ≠ 0`**: `zeroEvalIdentityDiagram` and
`zeroEvalBrokenDiagram` are Clifford diagrams with unit scalar and identical semantics (`0`), yet
the boundary colouring `(Z, Z)` is realized by a Pauli web on the first diagram and by no Pauli
web on the second. -/
theorem clifford_boundary_zero_counterexample :
    zeroEvalIdentityDiagram.IsClifford ∧
    zeroEvalBrokenDiagram.IsClifford ∧
    zeroEvalIdentityDiagram.eval = zeroEvalBrokenDiagram.eval ∧
    ∃ w : PauliOp zeroEvalIdentityDiagram.Wire,
      zeroEvalIdentityDiagram.IsPauliWeb w ∧
      ¬ ∃ w' : PauliOp zeroEvalBrokenDiagram.Wire,
          zeroEvalBrokenDiagram.IsPauliWeb w' ∧
          zeroEvalBrokenDiagram.boundarySymplectic w' =
            zeroEvalIdentityDiagram.boundarySymplectic w := by
  let u0 : zeroEvalIdentityDiagram.Node := PUnit.unit
  let n0 : zeroEvalBrokenDiagram.Node := (0 : Fin 3)
  let n1 : zeroEvalBrokenDiagram.Node := (1 : Fin 3)
  let n2 : zeroEvalBrokenDiagram.Node := (2 : Fin 3)
  let w0 : zeroEvalBrokenDiagram.Wire := (0 : Fin 2)
  let w1 : zeroEvalBrokenDiagram.Wire := (1 : Fin 2)
  have hC1 : zeroEvalIdentityDiagram.IsClifford :=
    (zeroEvalIdentityDiagram.isClifford_iff).mpr fun _ _ ↦ by
      rw [isCliffordPhase_iff]; left; exact isPiMultiple_pi
  have hC2 : zeroEvalBrokenDiagram.IsClifford :=
    (zeroEvalBrokenDiagram.isClifford_iff).mpr fun ν _ ↦ by
      rw [isCliffordPhase_iff]; left
      have hν : ν = n0 ∨ ν = n1 ∨ ν = n2 := by
        rcases ν with ⟨k, hk⟩; interval_cases k
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      rcases hν with rfl | rfl | rfl
      · exact isPiMultiple_zero
      · exact isPiMultiple_zero
      · exact isPiMultiple_pi
  have hempty1 : zeroEvalIdentityDiagram.adjWires u0 = ∅ := by
    ext e; rw [ZXDiagram.mem_adjWires_iff]
    simp only [Finset.notMem_empty, iff_false]; exact id
  have hempty2 : zeroEvalBrokenDiagram.adjWires n2 = ∅ := by
    ext e; rw [ZXDiagram.mem_adjWires_iff]; simp only [Finset.notMem_empty, iff_false]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (show (2 : Fin 3) ≠ _ by decide)
  have hev1 : zeroEvalIdentityDiagram.eval = 0 := by
    ext y x
    rw [ZXDiagram.eval_apply, Matrix.zero_apply]
    simp only [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs
    · refine Finset.prod_eq_zero (Finset.mem_univ u0) ?_
      rw [zeroEvalIdentityDiagram.localAmp_Z rfl, hempty1]
      have h0 : ∀ w ∈ (∅ : Finset zeroEvalIdentityDiagram.Wire), c w = 0 :=
        fun _ h ↦ (Finset.notMem_empty _ h).elim
      have h1 : ∀ w ∈ (∅ : Finset zeroEvalIdentityDiagram.Wire), c w = 1 :=
        fun _ h ↦ (Finset.notMem_empty _ h).elim
      rw [ite_eq_left h0, ite_eq_left h1]
      simp [zeroEvalIdentityDiagram, u0, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    · rfl
  have hev2 : zeroEvalBrokenDiagram.eval = 0 := by
    ext y x
    rw [ZXDiagram.eval_apply, Matrix.zero_apply]
    simp only [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs
    · refine Finset.prod_eq_zero (Finset.mem_univ n2) ?_
      rw [zeroEvalBrokenDiagram.localAmp_Z rfl, hempty2]
      have h0 : ∀ w ∈ (∅ : Finset zeroEvalBrokenDiagram.Wire), c w = 0 :=
        fun _ h ↦ (Finset.notMem_empty _ h).elim
      have h1 : ∀ w ∈ (∅ : Finset zeroEvalBrokenDiagram.Wire), c w = 1 :=
        fun _ h ↦ (Finset.notMem_empty _ h).elim
      rw [ite_eq_left h0, ite_eq_left h1]
      simp [zeroEvalBrokenDiagram, n2, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    · rfl
  refine ⟨hC1, hC2, hev1.trans hev2.symm, PauliOp.pauliZ (fun _ ↦ 1), ?_, ?_⟩
  · rw [zeroEvalIdentityDiagram.isPauliWeb_iff_conds, zeroEvalIdentityDiagram.condH_iff,
      zeroEvalIdentityDiagram.condAllOrNothing_iff, zeroEvalIdentityDiagram.condParity_iff,
      zeroEvalIdentityDiagram.condClifford_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h _ _ hh; have h' := (zeroEvalIdentityDiagram.isHGate_iff h).mp hh; nomatch h'
    · intro ν _; left; intro e he
      have hν : ν = u0 := by cases ν; rfl
      rw [hν, hempty1] at he; exact (Finset.notMem_empty e he).elim
    · intro ν _
      have hν : ν = u0 := by cases ν; rfl
      rw [hν, zeroEvalIdentityDiagram.condParityAt_iff]
      exact ⟨fun _ ↦ by simp [hempty1], fun _ ↦ by simp [hempty1]⟩
    · intro ν hsp _; exact (zeroEvalIdentityDiagram.isClifford_iff).mp hC1 ν hsp
  · rintro ⟨w', hw', hbd⟩
    have hcond := (zeroEvalBrokenDiagram.isPauliWeb_iff_conds w').mp hw'
    have h0sp : zeroEvalBrokenDiagram.IsSpider n0 :=
      (zeroEvalBrokenDiagram.isSpider_iff n0).mpr (.inl rfl)
    have h0notOdd : ¬ IsOddHalfPiMultiple (zeroEvalBrokenDiagram.phase n0) :=
      fun h ↦ not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨isPiMultiple_zero, h⟩
    have hev := ((zeroEvalBrokenDiagram.condParityAt_iff n0 w').mp
      ((zeroEvalBrokenDiagram.condParity_iff w').mp hcond.2.2.1 n0 h0sp)).2 h0notOdd
    have hadj0 : zeroEvalBrokenDiagram.adjWires n0 = {w0} := by
      ext e; simp only [ZXDiagram.mem_adjWires_iff, Finset.mem_singleton]
      have he : e = w0 ∨ e = w1 := by
        rcases e with ⟨k, hk⟩; interval_cases k
        · left; rfl
        · right; rfl
      rcases he with rfl | rfl <;> simp [zeroEvalBrokenDiagram, n0, w0, w1]
    have hz0 : w'.zVec w0 = 1 := by
      have h := congrFun hbd (.inl 0)
      rw [ZXDiagram.boundarySymplectic_inl, ZXDiagram.boundarySymplectic_inl,
        PauliOp.symplecticVec_apply, PauliOp.symplecticVec_apply] at h
      have h2 := congrArg Prod.snd h
      have hin0 : zeroEvalBrokenDiagram.inputs 0 = w0 := rfl
      rw [hin0] at h2
      simpa [PauliOp.zVec_pauliZ] using h2
    have hfilt : (zeroEvalBrokenDiagram.adjWires n0).filter
        (zeroEvalBrokenDiagram.hasSameSupport n0 w') = {w0} := by
      rw [hadj0]
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      rw [zeroEvalBrokenDiagram.hasSameSupport_Z rfl, hasZSupport_iff_ne_zero, hz0]
      decide
    rw [hfilt, Finset.card_singleton] at hev
    exact (by decide : ¬ Even (1 : ℕ)) hev

/-- **Counterexample to Theorem 2.7 without `⟦D⟧ ≠ 0`**: `zeroEvalIdentityDiagram` is a Clifford
ZX-diagram with unit scalar and complete logical Pauli webs `ℓ_Z(0), ℓ_X(0)`, yet `⟦D⟧ = 0` so it
is not a proportional isometry. -/
theorem clifford_isometry_zero_counterexample :
    zeroEvalIdentityDiagram.IsClifford ∧
    (∃ (lZ lX : Fin 1 → PauliOp zeroEvalIdentityDiagram.Wire),
      (∀ i, zeroEvalIdentityDiagram.IsPauliWeb (lZ i) ∧
        zeroEvalIdentityDiagram.isInputZ i (lZ i)) ∧
      (∀ i, zeroEvalIdentityDiagram.IsPauliWeb (lX i) ∧
        zeroEvalIdentityDiagram.isInputX i (lX i))) ∧
    ¬ zeroEvalIdentityDiagram.IsProportionalIsometry := by
  let u0 : zeroEvalIdentityDiagram.Node := PUnit.unit
  have hC : zeroEvalIdentityDiagram.IsClifford :=
    (zeroEvalIdentityDiagram.isClifford_iff).mpr fun _ _ ↦ by
      rw [isCliffordPhase_iff]; left; exact isPiMultiple_pi
  have hempty : zeroEvalIdentityDiagram.adjWires u0 = ∅ := by
    ext e; rw [ZXDiagram.mem_adjWires_iff]
    simp only [Finset.notMem_empty, iff_false]; exact id
  have hweb : ∀ w : PauliOp zeroEvalIdentityDiagram.Wire, zeroEvalIdentityDiagram.IsPauliWeb w :=
    fun w ↦ by
      rw [zeroEvalIdentityDiagram.isPauliWeb_iff_conds, zeroEvalIdentityDiagram.condH_iff,
        zeroEvalIdentityDiagram.condAllOrNothing_iff, zeroEvalIdentityDiagram.condParity_iff,
        zeroEvalIdentityDiagram.condClifford_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h _ _ hh; have h' := (zeroEvalIdentityDiagram.isHGate_iff h).mp hh; nomatch h'
      · intro ν _; left; intro e he
        have hν : ν = u0 := by cases ν; rfl
        rw [hν, hempty] at he; exact (Finset.notMem_empty e he).elim
      · intro ν _
        have hν : ν = u0 := by cases ν; rfl
        rw [hν, zeroEvalIdentityDiagram.condParityAt_iff]
        exact ⟨fun _ ↦ by simp [hempty], fun _ ↦ by simp [hempty]⟩
      · intro ν hsp _; exact (zeroEvalIdentityDiagram.isClifford_iff).mp hC ν hsp
  have hev : zeroEvalIdentityDiagram.eval = 0 := by
    ext y x
    rw [ZXDiagram.eval_apply, Matrix.zero_apply]
    simp only [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs
    · refine Finset.prod_eq_zero (Finset.mem_univ u0) ?_
      rw [zeroEvalIdentityDiagram.localAmp_Z rfl, hempty]
      have h0 : ∀ w ∈ (∅ : Finset zeroEvalIdentityDiagram.Wire), c w = 0 :=
        fun _ h ↦ (Finset.notMem_empty _ h).elim
      have h1 : ∀ w ∈ (∅ : Finset zeroEvalIdentityDiagram.Wire), c w = 1 :=
        fun _ h ↦ (Finset.notMem_empty _ h).elim
      rw [ite_eq_left h0, ite_eq_left h1]
      simp [zeroEvalIdentityDiagram, u0, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    · rfl
  refine ⟨hC, ⟨fun _ ↦ PauliOp.pauliZ (fun _ ↦ 1), fun _ ↦ PauliOp.pauliX (fun _ ↦ 1),
    fun i ↦ ⟨hweb _, (zeroEvalIdentityDiagram.isInputZ_iff i _).mpr fun i' ↦ by
      have : i' = i := Subsingleton.elim _ _
      simp [this, PauliOp.symplecticVec_apply, zeroEvalIdentityDiagram]⟩,
    fun i ↦ ⟨hweb _, (zeroEvalIdentityDiagram.isInputX_iff i _).mpr fun i' ↦ by
      have : i' = i := Subsingleton.elim _ _
      simp [this, PauliOp.symplecticVec_apply, zeroEvalIdentityDiagram]⟩⟩,
    fun hiso ↦ hiso.eval_ne_zero hev⟩

end Papers.arxiv_2603_09580
