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
public import PaperLib.LinearAlgebra.QuantumInformation.IncrementCircuit
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Quantum Circuit Constructions and Complexity Analysis (Sections 4, 6.1, and Appendix A)

Circuit-to-matrix bridge, elementary gate and parallel depth bounds (`lm1DLCU`, `HD_lem`),
main LCU complexity theorems (`thm1`, `thm2`, `thm3`), and Appendix A $\tau$-word cost
for Hogancamp, Demirdjian, and Gunlycke (`arXiv:2601.06370v1`).
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups InnerProductSpace

/-! ### 1. Circuit-to-Matrix Bridge, Ancilla Composition, and Register Embedding -/

/-- Extend an $n$-qubit computational basis bitstring by an ancilla bit `g` at site `n`. -/
def ancillaExtendBool {n : ℕ} (x : Fin n → Bool) (g : Bool) : Fin (n + 1) → Bool :=
  fun q ↦ if h : q.1 < n then x ⟨q.1, h⟩ else g

theorem ancillaExtendBool_def {n : ℕ} (x : Fin n → Bool) (g : Bool) :
    ancillaExtendBool x g = fun q ↦ if h : q.1 < n then x ⟨q.1, h⟩ else g := by rfl

@[simp] theorem ancillaExtendBool_castSucc {n : ℕ} (x : Fin n → Bool) (g : Bool) (i : Fin n) :
    ancillaExtendBool x g i.castSucc = x i := by rw [ancillaExtendBool_def]; simp [i.isLt]

@[simp] theorem ancillaExtendBool_last {n : ℕ} (x : Fin n → Bool) (g : Bool) :
    ancillaExtendBool x g (Fin.last n) = g := by rw [ancillaExtendBool_def]; simp

private lemma ancillaExtendBool_eq_iff {n : ℕ} (x₁ x₂ : Fin n → Bool) (g₁ g₂ : Bool) :
    ancillaExtendBool x₁ g₁ = ancillaExtendBool x₂ g₂ ↔ x₁ = x₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h i.castSucc,
    by simpa using congrFun h (Fin.last n)⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

private def ancillaEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := ancillaExtendBool p.1 p.2
  invFun z := (fun i ↦ z i.castSucc, z (Fin.last n))
  left_inv _ := Prod.ext (funext fun _ ↦ ancillaExtendBool_castSucc _ _ _)
    (ancillaExtendBool_last _ _)
  right_inv _ := funext fun q ↦
    Fin.lastCases (ancillaExtendBool_last _ _) (fun _ ↦ ancillaExtendBool_castSucc _ _ _) q

/-- Project an $(n+1)$-qubit linear operator onto the $n$-qubit system register when ancilla
qubit `n` is initialized and returned in state `|0⟩` (`false`). -/
noncomputable def ancillaRestrictMat {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 1) →ₗ[ℂ]
      QuantumInformation.QubitSpace (n + 1)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦
    (U (QuantumInformation.ket
        (ancillaExtendBool ((QuantumInformation.qubitIndexEquiv n).symm j) false))).ofLp
      (ancillaExtendBool ((QuantumInformation.qubitIndexEquiv n).symm i) false)

theorem ancillaRestrictMat_def {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 1) →ₗ[ℂ]
      QuantumInformation.QubitSpace (n + 1)) :
    ancillaRestrictMat U = Matrix.of fun i j ↦
      (U (QuantumInformation.ket
          (ancillaExtendBool ((QuantumInformation.qubitIndexEquiv n).symm j) false))).ofLp
        (ancillaExtendBool ((QuantumInformation.qubitIndexEquiv n).symm i) false) := by rfl

@[simp] theorem ancillaRestrictMat_apply {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 1) →ₗ[ℂ]
      QuantumInformation.QubitSpace (n + 1)) (i j : Fin (2 ^ n)) :
    ancillaRestrictMat U i j =
      (U (QuantumInformation.ket
          (ancillaExtendBool ((QuantumInformation.qubitIndexEquiv n).symm j) false))).ofLp
        (ancillaExtendBool ((QuantumInformation.qubitIndexEquiv n).symm i) false) := by rfl

/-- Predicate expressing that `(n + 1)`-qubit unitary `U` realizes matrix `M` on the system
register when the ancilla qubit `n` starts in `|0⟩` and returns to `|0⟩`. -/
def ActsOnZeroAnc {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ (x y : Fin n → Bool) (g' : Bool),
    ⟪QuantumInformation.ket (ancillaExtendBool y g'),
        U (QuantumInformation.ket (ancillaExtendBool x false))⟫_ℂ =
      if g' = false then M (QuantumInformation.qubitIndexEquiv n y)
        (QuantumInformation.qubitIndexEquiv n x) else 0

theorem ActsOnZeroAnc_def {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ActsOnZeroAnc U M ↔
      ∀ (x y : Fin n → Bool) (g' : Bool),
        ⟪QuantumInformation.ket (ancillaExtendBool y g'),
            U (QuantumInformation.ket (ancillaExtendBool x false))⟫_ℂ =
          if g' = false then M (QuantumInformation.qubitIndexEquiv n y)
            (QuantumInformation.qubitIndexEquiv n x) else 0 := by rfl

/-- Predicate expressing that `(n + 1)`-qubit unitary `U` realizes `M ⊗ I_2` (acts as `M` on
system qubits `0..n-1` and preserves any dirty ancilla state on qubit `n`). -/
def ActsAsSystem {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ (x y : Fin n → Bool) (g g' : Bool),
    ⟪QuantumInformation.ket (ancillaExtendBool y g'),
        U (QuantumInformation.ket (ancillaExtendBool x g))⟫_ℂ =
      if g' = g then M (QuantumInformation.qubitIndexEquiv n y)
        (QuantumInformation.qubitIndexEquiv n x) else 0

theorem ActsAsSystem_def {n : ℕ}
    (U : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ActsAsSystem U M ↔
      ∀ (x y : Fin n → Bool) (g g' : Bool),
        ⟪QuantumInformation.ket (ancillaExtendBool y g'),
            U (QuantumInformation.ket (ancillaExtendBool x g))⟫_ℂ =
          if g' = g then M (QuantumInformation.qubitIndexEquiv n y)
            (QuantumInformation.qubitIndexEquiv n x) else 0 := by rfl

theorem ActsAsSystem.toZeroAnc {n : ℕ}
    {U : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1)}
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ActsAsSystem U M) :
    ActsOnZeroAnc U M := fun x y g' ↦ hU x y false g'

theorem ActsOnZeroAnc.ancillaRestrictMat {n : ℕ}
    {U : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1)}
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ActsOnZeroAnc U M) :
    ancillaRestrictMat U.toLinearMap = M := by
  ext i j; rw [ancillaRestrictMat_apply, ← QuantumInformation.inner_ket_left]
  simpa using hU ((QuantumInformation.qubitIndexEquiv n).symm j)
    ((QuantumInformation.qubitIndexEquiv n).symm i) false

private lemma ket_ancilla_expand {n : ℕ} (ψ : QuantumInformation.QubitSpace (n + 1))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x : Fin n → Bool) (g : Bool)
    (hψ : ∀ (y : Fin n → Bool) (g' : Bool),
      ⟪QuantumInformation.ket (ancillaExtendBool y g'), ψ⟫_ℂ =
        if g' = g then M (QuantumInformation.qubitIndexEquiv n y)
          (QuantumInformation.qubitIndexEquiv n x) else 0) :
    ψ = ∑ z : Fin n → Bool,
      M (QuantumInformation.qubitIndexEquiv n z) (QuantumInformation.qubitIndexEquiv n x) •
        QuantumInformation.ket (ancillaExtendBool z g) := by
  ext w; rw [← QuantumInformation.inner_ket_left]
  obtain ⟨⟨zw, gw⟩, hw⟩ := (ancillaEquiv n).surjective w
  change ancillaExtendBool zw gw = w at hw; subst hw
  have h1 : ∀ z : Fin n → Bool, (QuantumInformation.ket (ancillaExtendBool z g)).ofLp
      (ancillaExtendBool zw gw) = if zw = z ∧ gw = g then 1 else 0 := fun z ↦ by
    simp only [QuantumInformation.ket_apply, ancillaExtendBool_eq_iff]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, h1]
  rw [hψ zw gw]; by_cases hgg : gw = g <;> simp [hgg]

theorem ActsAsSystem.trans {n : ℕ}
    {U₁ U₂ : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1)}
    {M₁ M₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h₁ : ActsAsSystem U₁ M₁) (h₂ : ActsAsSystem U₂ M₂) :
    ActsAsSystem (U₁.trans U₂) (M₂ * M₁) := by
  intro x y g g'
  rw [LinearIsometryEquiv.trans_apply,
    ket_ancilla_expand (U₁ _) M₁ x g (fun z g'' ↦ h₁ x z g g''), map_sum]
  simp only [map_smul, inner_sum, inner_smul_right, h₂ _ y g g']
  split_ifs with hgg
  · rw [Matrix.mul_apply]
    exact Fintype.sum_equiv (QuantumInformation.qubitIndexEquiv n) _ _ fun _ ↦ mul_comm _ _
  · simp

theorem ActsOnZeroAnc.trans {n : ℕ}
    {U₁ U₂ : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1)}
    {M₁ M₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h₁ : ActsOnZeroAnc U₁ M₁) (h₂ : ActsOnZeroAnc U₂ M₂) :
    ActsOnZeroAnc (U₁.trans U₂) (M₂ * M₁) := by
  intro x y g'
  rw [LinearIsometryEquiv.trans_apply,
    ket_ancilla_expand (U₁ _) M₁ x false (h₁ x), map_sum]
  simp only [map_smul, inner_sum, inner_smul_right, h₂ _ y g']
  split_ifs with hgg
  · rw [Matrix.mul_apply]
    exact Fintype.sum_equiv (QuantumInformation.qubitIndexEquiv n) _ _ fun _ ↦ mul_comm _ _
  · simp

/-- Canonical embedding `Fin n ↪ Fin (n + 1)` as `Fin.castSucc`. -/
def castSuccEmb (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.castSucc, Fin.castSucc_injective n⟩

@[simp] theorem castSuccEmb_apply (n : ℕ) (i : Fin n) : castSuccEmb n i = i.castSucc := by rfl

theorem ActsAsSystem.embed {n : ℕ} (gs : List (QuantumInformation.ElementaryGate n))
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : QuantumInformation.qubitOpToMatrix
      (QuantumInformation.elemCircuitUnitary gs).toLinearMap = M) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary
      (QuantumInformation.embedElemCircuit (castSuccEmb n) gs)) M := by
  intro x y g g'
  rw [QuantumInformation.inner_ket_left, QuantumInformation.elemCircuitUnitary_embedElemCircuit]
  have hy0 : ancillaExtendBool y g' ∘ castSuccEmb n = y :=
    funext fun i ↦ ancillaExtendBool_castSucc y g' i
  rw [hy0]; by_cases hgg : g' = g
  · subst hgg
    have hslice : QuantumInformation.restrictSlice (castSuccEmb n) (ancillaExtendBool y g')
        (QuantumInformation.ket (ancillaExtendBool x g')) = QuantumInformation.ket x := by
      ext u; rw [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply,
        QuantumInformation.ket_apply]
      have hiff : Function.extend (castSuccEmb n) u (ancillaExtendBool y g') =
          ancillaExtendBool x g' ↔ u = x := by
        refine ⟨fun he ↦ funext fun i ↦ ?_, fun he ↦ ?_⟩
        · have := congrFun he (castSuccEmb n i)
          rw [(castSuccEmb n).injective.extend_apply] at this; simpa [castSuccEmb] using this
        · subst he; ext q; refine Fin.lastCases ?_ (fun i ↦ ?_) q
          · rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi)]
            simp
          · exact ((castSuccEmb n).injective.extend_apply _ _ i).trans
              (ancillaExtendBool_castSucc _ _ _).symm
      simp [hiff]
    rw [hslice, ← QuantumInformation.inner_ket_left,
      show (QuantumInformation.elemCircuitUnitary gs) (QuantumInformation.ket x) =
        (QuantumInformation.elemCircuitUnitary gs).toLinearMap (QuantumInformation.ket x) from rfl,
      QuantumInformation.qubitOpToMatrix_ket_inner, h, ite_eq_left rfl]
  · have hslice : QuantumInformation.restrictSlice (castSuccEmb n) (ancillaExtendBool y g')
        (QuantumInformation.ket (ancillaExtendBool x g)) = 0 := by
      ext u; rw [QuantumInformation.restrictSlice_apply, QuantumInformation.ket_apply,
        PiLp.zero_apply,
        ite_eq_right_iff]
      intro he; have hl := congrFun he (Fin.last n)
      rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi)] at hl
      simp only [ancillaExtendBool_last] at hl; exact absurd hl hgg
    rw [hslice, map_zero, PiLp.zero_apply, ite_eq_right hgg]

private lemma ActsAsSystem.of_ket_shift {n : ℕ}
    {U : QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1)}
    (d : ℕ)
    (hket : ∀ (k : Fin (2 ^ n)) (g : Bool),
      let x : Fin (n + 1) → Bool := fun q ↦
        if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm k ⟨q.1, h⟩ else g
      let k' : Fin (2 ^ n) := ⟨(k.1 + d) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      U (QuantumInformation.ket x) = QuantumInformation.ket fun q ↦
        if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm k' ⟨q.1, h⟩ else g)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hM : ∀ i j : Fin (2 ^ n), M i j = if i.1 = (j.1 + d) % 2 ^ n then 1 else 0) :
    ActsAsSystem U M := by
  intro x y g g'
  let k := QuantumInformation.qubitIndexEquiv n x
  let k' : Fin (2 ^ n) := ⟨(k.1 + d) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  have hx : ancillaExtendBool x g = fun q ↦
      if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm k ⟨q.1, h⟩ else g := by
    ext q; rw [ancillaExtendBool_def]; dsimp only
    split_ifs with h <;> [exact (congrFun (Equiv.symm_apply_apply _ x) ⟨q.1, h⟩).symm; rfl]
  rw [hx, hket k g, QuantumInformation.inner_ket_ket]
  have heq : (ancillaExtendBool y g' = fun q ↦
      if h : q.1 < n then (QuantumInformation.qubitIndexEquiv n).symm k' ⟨q.1, h⟩ else g) ↔
      (g' = g ∧ QuantumInformation.qubitIndexEquiv n y = k') := by
    refine ⟨fun h ↦ ⟨by simpa using congrFun h (Fin.last n),
      (QuantumInformation.qubitIndexEquiv n).symm.injective (funext fun i ↦ ?_)⟩,
      fun ⟨hg, hy⟩ ↦ hg ▸ funext fun q ↦ ?_⟩
    · have hi := congrFun h i.castSucc
      simp only [ancillaExtendBool_castSucc, Fin.val_castSucc, i.isLt, ↓reduceDIte] at hi
      rw [Equiv.symm_apply_apply]; exact hi
    · rw [ancillaExtendBool_def]; dsimp only
      split_ifs with h <;> [rw [← hy, Equiv.symm_apply_apply]; rfl]
  rw [hM]; by_cases hgg : g' = g
  · subst hgg; by_cases hyk : QuantumInformation.qubitIndexEquiv n y = k'
    · have hyk' : (QuantumInformation.qubitIndexEquiv n y).1 =
          ((QuantumInformation.qubitIndexEquiv n x).1 + d) % 2 ^ n := by rw [hyk]
      rw [ite_eq_left (heq.mpr ⟨rfl, hyk⟩), ite_eq_left rfl, ite_eq_left hyk']
    · have hne : ¬((QuantumInformation.qubitIndexEquiv n y).1 =
          ((QuantumInformation.qubitIndexEquiv n x).1 + d) % 2 ^ n) := fun h ↦ hyk (Fin.ext h)
      rw [ite_eq_right (fun h ↦ hyk (heq.mp h).2), ite_eq_left rfl, ite_eq_right hne]
  · rw [ite_eq_right (fun h ↦ hgg (heq.mp h).1), ite_eq_right hgg]

theorem ActsAsSystem.incrementCircuit (n : ℕ) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (QuantumInformation.incrementCircuit n))
      (incMat n) :=
  ActsAsSystem.of_ket_shift 1 (QuantumInformation.incrementCircuit_ket n) (incMat n)
    (incMat_apply n)

theorem ActsAsSystem.decrementCircuit (n : ℕ) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (QuantumInformation.decrementCircuit n))
      (decMat n) :=
  ActsAsSystem.of_ket_shift (2 ^ n - 1) (QuantumInformation.decrementCircuit_ket n) (decMat n)
    fun i j ↦ by
      rw [decMat_apply]
      have hi := i.isLt; have hj := j.isLt; have hp := Nat.two_pow_pos n
      have hiff : j.1 = (i.1 + 1) % 2 ^ n ↔ i.1 = (j.1 + (2 ^ n - 1)) % 2 ^ n := by
        constructor <;> intro h <;>
          [rw [h, Nat.mod_add_mod, show i.1 + 1 + (2 ^ n - 1) = i.1 + 2 ^ n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi];
           rw [h, Nat.mod_add_mod, show j.1 + (2 ^ n - 1) + 1 = j.1 + 2 ^ n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]]
      simp [hiff]

/-- Matrix agreement for Gidney's 1-dirty-ancilla `incrementCircuit`. -/
theorem incrementCircuit_matrix (n : ℕ) :
    ancillaRestrictMat
      (QuantumInformation.elemCircuitUnitary (QuantumInformation.incrementCircuit n)).toLinearMap =
      incMat n :=
  (ActsAsSystem.incrementCircuit n).toZeroAnc.ancillaRestrictMat

/-- Matrix agreement for Gidney's 1-dirty-ancilla `decrementCircuit`. -/
theorem decrementCircuit_matrix (n : ℕ) :
    ancillaRestrictMat
      (QuantumInformation.elemCircuitUnitary (QuantumInformation.decrementCircuit n)).toLinearMap =
      decMat n :=
  (ActsAsSystem.decrementCircuit n).toZeroAnc.ancillaRestrictMat

/-! ### 2. Elementary Gate Circuits for Pauli, $B$, and Multi-Controlled-$Z$ Operators -/

theorem qubitOpToMatrix_elemCircuit_nil (n : ℕ) :
    QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
        ([] : List (QuantumInformation.ElementaryGate n))).toLinearMap =
      1 := by
  rw [QuantumInformation.elemCircuitUnitary_nil]
  change QuantumInformation.qubitOpToMatrix LinearMap.id = 1
  exact QuantumInformation.qubitOpToMatrix_id n

theorem qubitOpToMatrix_elemCircuit_append {n : ℕ}
    (gs₁ gs₂ : List (QuantumInformation.ElementaryGate n)) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (gs₁ ++ gs₂)).toLinearMap =
      QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemCircuitUnitary gs₂).toLinearMap *
        QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemCircuitUnitary gs₁).toLinearMap := by
  have h : (QuantumInformation.elemCircuitUnitary (gs₁ ++ gs₂)).toLinearMap =
      (QuantumInformation.elemCircuitUnitary gs₂).toLinearMap ∘ₗ
        (QuantumInformation.elemCircuitUnitary gs₁).toLinearMap := by
    ext ψ w; simp [QuantumInformation.elemCircuitUnitary_append]
  rw [h, QuantumInformation.qubitOpToMatrix_comp]

private lemma qubitOpToMatrix_elemCircuit_cons {n : ℕ} (g : QuantumInformation.ElementaryGate n)
    (gs : List (QuantumInformation.ElementaryGate n)) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (g :: gs)).toLinearMap =
      QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemCircuitUnitary gs).toLinearMap *
        QuantumInformation.qubitOpToMatrix
          (QuantumInformation.elemGateUnitary g).toLinearMap := by
  have h : (QuantumInformation.elemCircuitUnitary (g :: gs)).toLinearMap =
      (QuantumInformation.elemCircuitUnitary gs).toLinearMap ∘ₗ
        (QuantumInformation.elemGateUnitary g).toLinearMap := by
    ext ψ w; simp [QuantumInformation.elemCircuitUnitary_cons]
  rw [h, QuantumInformation.qubitOpToMatrix_comp]

theorem qubitOpToMatrix_of_isClassical {n : ℕ}
    {gs : List (QuantumInformation.ElementaryGate n)}
    (hgs : QuantumInformation.elemCircuitIsClassical gs) (i j : Fin (2 ^ n)) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary gs).toLinearMap i j =
      if i = QuantumInformation.qubitIndexEquiv n
          (QuantumInformation.elemCircuitEquiv gs ((QuantumInformation.qubitIndexEquiv n).symm j))
      then 1 else 0 := by
  rw [QuantumInformation.qubitOpToMatrix_apply]
  change (QuantumInformation.elemCircuitUnitary gs
      (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm j))).ofLp
    ((QuantumInformation.qubitIndexEquiv n).symm i) = _
  rw [QuantumInformation.elemCircuitUnitary_ket_of_isClassical hgs, QuantumInformation.ket_apply]
  simp only [Equiv.symm_apply_eq]

private lemma qubitIndexEquiv_flip_bit {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip t x)).1 =
      (QuantumInformation.qubitIndexEquiv n x).1 ^^^ 2 ^ (n - 1 - t.1) := by
  apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hb : b < n
  · have hq : n - 1 - (n - 1 - b) = b := by omega
    have h1 := QuantumInformation.qubitIndexEquiv_symm_testBit n
      (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip t x)) ⟨n - 1 - b, by omega⟩
    have h2 := QuantumInformation.qubitIndexEquiv_symm_testBit n
      (QuantumInformation.qubitIndexEquiv n x) ⟨n - 1 - b, by omega⟩
    simp only [Equiv.symm_apply_apply, QuantumInformation.bitFlip_eval, hq] at h1 h2
    rw [← h1, ← h2]
    by_cases hbt : n - 1 - t.1 = b
    · subst hbt; simp [show (⟨n - 1 - (n - 1 - t.1), by omega⟩ : Fin n) = t from
        Fin.ext (by dsimp; omega)]
    · have hne : (⟨n - 1 - b, by omega⟩ : Fin n) ≠ t := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, hbt]
  · have ha := (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip t x)).isLt
    have hc := (QuantumInformation.qubitIndexEquiv n x).isLt
    have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hpow), decide_eq_false (by omega), Bool.false_xor]

private lemma sum_two_pow_fin (n : ℕ) : ∑ i : Fin n, 2 ^ (n - 1 - i.1) = 2 ^ n - 1 := by
  rw [Fintype.sum_equiv Fin.revPerm _ (fun i : Fin n ↦ 2 ^ i.1)
    (fun i ↦ by simp [Fin.rev, show n - 1 - i.1 = n - (i.1 + 1) by omega])]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ']; have := Nat.one_le_two_pow (n := k); omega

private lemma qubitIndexEquiv_not {n : ℕ} (j : Fin (2 ^ n)) :
    (QuantumInformation.qubitIndexEquiv n
      (fun q ↦ !((QuantumInformation.qubitIndexEquiv n).symm j q))).1 = 2 ^ n - 1 - j.1 := by
  let y := (QuantumInformation.qubitIndexEquiv n).symm j
  have hyj : (QuantumInformation.qubitIndexEquiv n y).1 = j.1 :=
    congrArg Fin.val (Equiv.apply_symm_apply _ j)
  have hsum : (QuantumInformation.qubitIndexEquiv n fun q ↦ !y q).1 +
      (QuantumInformation.qubitIndexEquiv n y).1 = 2 ^ n - 1 := by
    rw [QuantumInformation.qubitIndexEquiv_def, QuantumInformation.qubitIndexEquiv_def,
      ← Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ((if !y i then 2 ^ (n - 1 - i.1) else 0) +
        (if y i then 2 ^ (n - 1 - i.1) else 0))) = ∑ i : Fin n, 2 ^ (n - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ ↦ by cases y i <;> simp
    rw [h1, sum_two_pow_fin]
  change (QuantumInformation.qubitIndexEquiv n fun q ↦ !y q).1 = 2 ^ n - 1 - j.1
  rw [hyj] at hsum; omega

private lemma xor_two_pow_eq_add_mod (k a : ℕ) (ha : a < 2 ^ (k + 1)) :
    a ^^^ 2 ^ k = (a + 2 ^ k) % 2 ^ (k + 1) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hmod : (a ^^^ 2 ^ k) % 2 ^ k = a % 2 ^ k := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hb : b < k <;> simp [hb, Nat.ne_of_gt]
  have hdiv : (a ^^^ 2 ^ k) / 2 ^ k = (a / 2 ^ k) ^^^ 1 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two_pow,
      Nat.testBit_two_pow]
    cases b with
    | zero => simp
    | succ m =>
      have h1 : (1 : ℕ).testBit (m + 1) = false := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      simp [h1]
  have hda := Nat.div_add_mod a (2 ^ k)
  have hdx := Nat.div_add_mod (a ^^^ 2 ^ k) (2 ^ k)
  have hd_lt : a / 2 ^ k < 2 :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm (2 ^ k) 2, ← hpow]; exact ha)
  rcases Nat.lt_or_ge (a / 2 ^ k) 1 with h0 | h1
  · have ha0 : a / 2 ^ k = 0 := Nat.lt_one_iff.mp h0
    have hx1 : (a ^^^ 2 ^ k) / 2 ^ k = 1 := by rw [hdiv, ha0]; rfl
    rw [ha0] at hda; rw [hx1] at hdx; rw [hmod] at hdx
    have hlt : a + 2 ^ k < 2 ^ (k + 1) := by have := Nat.mod_lt a (Nat.two_pow_pos k); omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have ha1 : a / 2 ^ k = 1 := le_antisymm (Nat.le_of_lt_succ hd_lt) h1
    have hx0 : (a ^^^ 2 ^ k) / 2 ^ k = 0 := by rw [hdiv, ha1]; rfl
    rw [ha1] at hda; rw [hx0] at hdx; rw [hmod] at hdx
    have hmlt := Nat.mod_lt a (Nat.two_pow_pos k)
    have hsub : a + 2 ^ k = 2 ^ (k + 1) + (a % 2 ^ k) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

/-- Single-qubit $X$ circuit on qubit `0` realizing `firstX n`. -/
def firstXCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate n) :=
  if hn : 0 < n then [.x ⟨0, hn⟩] else []

theorem firstXCircuit_def (n : ℕ) :
    firstXCircuit n = if hn : 0 < n then [.x ⟨0, hn⟩] else [] := by rfl

theorem firstXCircuit_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (firstXCircuit n)).toLinearMap =
      firstX n := by
  cases n with
  | zero => simp [firstXCircuit, firstX_zero]
  | succ k =>
    have hcl : QuantumInformation.elemCircuitIsClassical (firstXCircuit (k + 1)) := by
      simp [firstXCircuit]
    ext i j; rw [qubitOpToMatrix_of_isClassical hcl, firstX_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      firstXCircuit, Nat.zero_lt_succ, ↓reduceDIte, QuantumInformation.elemCircuitEquiv_cons,
      QuantumInformation.elemCircuitEquiv_nil, Equiv.trans_refl,
      QuantumInformation.elemGateEquiv_x]
    have hflip : (QuantumInformation.qubitIndexEquiv (k + 1)
        (QuantumInformation.bitFlip ⟨0, Nat.zero_lt_succ k⟩
          ((QuantumInformation.qubitIndexEquiv (k + 1)).symm j))).1 =
        (j.1 + 2 ^ k) % 2 ^ (k + 1) := by
      rw [qubitIndexEquiv_flip_bit, Equiv.apply_symm_apply]
      simpa using xor_two_pow_eq_add_mod k j.1 j.isLt
    have hxor_inv : ∀ a : ℕ, (a ^^^ 2 ^ k) ^^^ 2 ^ k = a := fun a ↦ by
      apply Nat.eq_of_testBit_eq; intro b; simp [Nat.testBit_xor]
    have hiff : (i = QuantumInformation.qubitIndexEquiv (k + 1)
        (QuantumInformation.bitFlip ⟨0, Nat.zero_lt_succ k⟩
          ((QuantumInformation.qubitIndexEquiv (k + 1)).symm j))) ↔
        (i.1 + 2 ^ k) % 2 ^ (k + 1) = j.1 := by
      rw [Fin.ext_iff, hflip, ← xor_two_pow_eq_add_mod k i.1 i.isLt,
        ← xor_two_pow_eq_add_mod k j.1 j.isLt]
      exact ⟨fun h ↦ by rw [h, hxor_inv], fun h ↦ by rw [← h, hxor_inv]⟩
    rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- Single-qubit $X$ circuit on qubit `n - 1` realizing `lastX n`. -/
def lastXCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate n) :=
  if hn : 0 < n then [.x ⟨n - 1, by omega⟩] else []

theorem lastXCircuit_def (n : ℕ) :
    lastXCircuit n = if hn : 0 < n then [.x ⟨n - 1, by omega⟩] else [] := by rfl

theorem lastXCircuit_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (lastXCircuit n)).toLinearMap =
      lastX n := by
  cases n with
  | zero => simp [lastXCircuit, lastX_zero]
  | succ k =>
    have hcl : QuantumInformation.elemCircuitIsClassical (lastXCircuit (k + 1)) := by
      simp [lastXCircuit]
    ext i j; rw [qubitOpToMatrix_of_isClassical hcl, lastX_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, lastXCircuit,
      Nat.zero_lt_succ, ↓reduceDIte, QuantumInformation.elemCircuitEquiv_cons,
      QuantumInformation.elemCircuitEquiv_nil, Equiv.trans_refl,
      QuantumInformation.elemGateEquiv_x, Nat.add_sub_cancel]
    have hflip : (QuantumInformation.qubitIndexEquiv (k + 1)
        (QuantumInformation.bitFlip ⟨k, Nat.lt_succ_self k⟩
          ((QuantumInformation.qubitIndexEquiv (k + 1)).symm j))).1 = j.1 ^^^ 1 := by
      rw [qubitIndexEquiv_flip_bit, Equiv.apply_symm_apply]; simp
    have htwo : ∀ m : ℕ, (2 * m) ^^^ 1 = 2 * m + 1 := fun m ↦ by
      apply Nat.eq_of_testBit_eq; rintro (_ | b)
      · simp [Nat.testBit_zero]
      · have h1b : (1 : ℕ).testBit (b + 1) = false := by
          rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)
        rw [Nat.testBit_xor, h1b, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
          Nat.mul_div_right _ (by decide), show (2 * m + 1) / 2 = m by omega]
    have hxor1 : (j.1 ^^^ 1) / 2 = j.1 / 2 ∧ (j.1 ^^^ 1) % 2 = 1 - j.1 % 2 := by
      have hj := Nat.div_add_mod j.1 2
      rcases Nat.mod_two_eq_zero_or_one j.1 with hm | hm
      · have hje : j.1 = 2 * (j.1 / 2) := by omega
        have hx : j.1 ^^^ 1 = 2 * (j.1 / 2) + 1 := hje ▸ htwo (j.1 / 2)
        omega
      · have hje : j.1 = 2 * (j.1 / 2) + 1 := by omega
        have hx : j.1 ^^^ 1 = 2 * (j.1 / 2) := by
          have hxx : (2 * (j.1 / 2)) ^^^ 1 ^^^ 1 = 2 * (j.1 / 2) := by
            apply Nat.eq_of_testBit_eq; intro b; simp [Nat.testBit_xor]
          rw [← htwo (j.1 / 2)] at hje; nth_rw 1 [hje]; rw [hxx]
        omega
    have hiff : (i = QuantumInformation.qubitIndexEquiv (k + 1)
        (QuantumInformation.bitFlip ⟨k, Nat.lt_succ_self k⟩
          ((QuantumInformation.qubitIndexEquiv (k + 1)).symm j))) ↔
        (i.1 / 2 = j.1 / 2 ∧ i.1 % 2 ≠ j.1 % 2) := by
      rw [Fin.ext_iff, hflip]; have := Nat.div_add_mod i.1 2; have := Nat.div_add_mod j.1 2
      have := Nat.div_add_mod (j.1 ^^^ 1) 2; omega
    rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- Single-qubit $Z$ circuit realizing `pauliZSite n j`. -/
def pauliZSiteCircuit (n : ℕ) (j : Fin n) : List (QuantumInformation.ElementaryGate n) :=
  [.z j]

theorem pauliZSiteCircuit_matrix (n : ℕ) (j : Fin n) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (pauliZSiteCircuit n j)).toLinearMap =
      pauliZSite n j := by
  ext a b; rw [QuantumInformation.qubitOpToMatrix_apply, pauliZSite_apply]
  simp only [pauliZSiteCircuit, QuantumInformation.elemCircuitUnitary_cons,
    QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
    QuantumInformation.elemGateUnitary_z]
  change ((QuantumInformation.pauliZLinearIsometryEquiv j)
    (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm b))).ofLp
    ((QuantumInformation.qubitIndexEquiv n).symm a) = _
  rw [QuantumInformation.pauliZLinearIsometryEquiv_ket, PiLp.smul_apply, smul_eq_mul,
    QuantumInformation.ket_apply]
  simp only [Equiv.symm_apply_eq, QuantumInformation.qubitIndexEquiv_symm_testBit,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (b.1 / 2 ^ (n - 1 - j.1)) with h | h <;>
    by_cases hab : a = b <;>
    simp [h, hab, QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]

/-- Single-qubit $Z$ circuit on qubit `n - 1` realizing `lastZ n`. -/
def lastZCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate n) :=
  if hn : 0 < n then [.z ⟨n - 1, by omega⟩] else []

theorem lastZCircuit_def (n : ℕ) :
    lastZCircuit n = if hn : 0 < n then [.z ⟨n - 1, by omega⟩] else [] := by rfl

theorem lastZCircuit_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (lastZCircuit n)).toLinearMap =
      lastZ n := by
  cases n with
  | zero => simp [lastZCircuit, lastZ_zero]
  | succ k =>
    have hlz : lastZ (k + 1) = pauliZSite (k + 1) ⟨k, Nat.lt_succ_self k⟩ := by
      ext i j; rw [lastZ_apply, pauliZSite_apply]; simp
    rw [hlz, lastZCircuit, dite_eq_left (Nat.zero_lt_succ k)]
    exact pauliZSiteCircuit_matrix (k + 1) ⟨k, Nat.lt_succ_self k⟩

/-- Tensor product of $X$/$I$ gates indexed by a Boolean mask `b : Fin n → Bool`. -/
def pauliXMaskCircuit (n : ℕ) (b : Fin n → Bool) :
    List (QuantumInformation.ElementaryGate n) :=
  (List.finRange n).flatMap fun j ↦ if b j then [.x j] else []

/-- Full $n$-qubit Pauli-$X$ circuit realizing `pauliX n`. -/
def pauliXCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate n) :=
  pauliXMaskCircuit n (fun _ ↦ true)

theorem pauliXCircuit_def (n : ℕ) :
    pauliXCircuit n = pauliXMaskCircuit n (fun _ ↦ true) := by rfl

theorem pauliXMaskCircuit_counts (n : ℕ) (b : Fin n → Bool) :
    QuantumInformation.elemCountH (pauliXMaskCircuit n b) = 0 ∧
      QuantumInformation.elemCountZ (pauliXMaskCircuit n b) = 0 ∧
      QuantumInformation.elemCountX (pauliXMaskCircuit n b) ≤ n ∧
      QuantumInformation.elemCountCX (pauliXMaskCircuit n b) = 0 ∧
      QuantumInformation.elemCountToffoli (pauliXMaskCircuit n b) = 0 := by
  have hgen : ∀ (l : List (Fin n)),
      let c : List (QuantumInformation.ElementaryGate n) :=
        l.flatMap fun j ↦ if b j then [.x j] else []
      QuantumInformation.elemCountH c = 0 ∧ QuantumInformation.elemCountZ c = 0 ∧
      QuantumInformation.elemCountX c ≤ l.length ∧ QuantumInformation.elemCountCX c = 0 ∧
      QuantumInformation.elemCountToffoli c = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      by_cases hb : b a <;> simp [hb, h1, h2, h4, h5] <;> omega
  simpa [pauliXMaskCircuit, List.length_finRange] using hgen (List.finRange n)

theorem pauliXMaskCircuit_isClassical (n : ℕ) (b : Fin n → Bool) :
    QuantumInformation.elemCircuitIsClassical (pauliXMaskCircuit n b) :=
  (QuantumInformation.elemCircuitIsClassical_iff_countH_countZ _).mpr
    ⟨(pauliXMaskCircuit_counts n b).1, (pauliXMaskCircuit_counts n b).2.1⟩

theorem pauliXMaskCircuit_equiv (n : ℕ) (b : Fin n → Bool) (x : Fin n → Bool) :
    QuantumInformation.elemCircuitEquiv (pauliXMaskCircuit n b) x =
      fun q ↦ xor (x q) (b q) := by
  have hgen : ∀ (l : List (Fin n)) (_ : l.Nodup) (y : Fin n → Bool),
      QuantumInformation.elemCircuitEquiv
        (l.flatMap fun j ↦ if b j then [.x j] else []) y =
      fun q ↦ if q ∈ l then xor (y q) (b q) else y q := fun l hl y ↦ by
    induction l generalizing y with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      by_cases hba : b a
      · simp only [List.flatMap_cons, hba, ↓reduceIte, List.singleton_append,
          QuantumInformation.elemCircuitEquiv_cons, Equiv.trans_apply,
          QuantumInformation.elemGateEquiv_x, ih hl.2]
        ext q; by_cases hqa : q = a
        · subst hqa; simp [hl.1, hba, QuantumInformation.bitFlip_same]
        · simp [hqa, QuantumInformation.bitFlip_ne _ hqa]
      · simp only [List.flatMap_cons, hba, Bool.false_eq_true, ↓reduceIte, List.nil_append,
          ih hl.2]
        ext q; by_cases hqa : q = a <;> simp [hqa, hl.1, hba]
  ext q; simpa [pauliXMaskCircuit, List.mem_finRange] using
    congrFun (hgen (List.finRange n) (List.nodup_finRange n) x) q

theorem pauliXCircuit_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (pauliXCircuit n)).toLinearMap =
      pauliX n := by
  ext i j
  rw [pauliXCircuit, qubitOpToMatrix_of_isClassical (pauliXMaskCircuit_isClassical n _),
    pauliX_apply]
  have hflip : (QuantumInformation.qubitIndexEquiv n
      (QuantumInformation.elemCircuitEquiv (pauliXMaskCircuit n fun _ ↦ true)
        ((QuantumInformation.qubitIndexEquiv n).symm j))).1 = 2 ^ n - 1 - j.1 := by
    rw [pauliXMaskCircuit_equiv]; simpa [Bool.xor_true] using qubitIndexEquiv_not j
  have hi := i.isLt; have hj := j.isLt
  have hiff : (i = QuantumInformation.qubitIndexEquiv n
      (QuantumInformation.elemCircuitEquiv (pauliXMaskCircuit n fun _ ↦ true)
        ((QuantumInformation.qubitIndexEquiv n).symm j))) ↔
      i.1 + j.1 + 1 = 2 ^ n := by rw [Fin.ext_iff, hflip]; omega
  rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]

private lemma cnotGate_matrix (n : ℕ) (c t : Fin n) (hc : c ≠ t) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemGateUnitary
          (QuantumInformation.ElementaryGate.cx c t hc)).toLinearMap =
      cnotMat n c t := by
  have hcl : QuantumInformation.elemCircuitIsClassical [.cx c t hc] := by simp
  ext i j; have hm := qubitOpToMatrix_of_isClassical hcl i j
  simp only [QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
    LinearIsometryEquiv.trans_refl, QuantumInformation.elemCircuitEquiv_cons,
    QuantumInformation.elemCircuitEquiv_nil, Equiv.trans_refl,
    QuantumInformation.elemGateEquiv_cx] at hm
  rw [hm, cnotMat_apply, ite_eq_right hc, QuantumInformation.qubitIndexEquiv_symm_testBit]
  by_cases hbit : j.1.testBit (n - 1 - c.1)
  · simp only [hbit, ↓reduceIte]
    have hflip : (QuantumInformation.qubitIndexEquiv n (QuantumInformation.bitFlip t
        ((QuantumInformation.qubitIndexEquiv n).symm j))).1 = j.1 ^^^ 2 ^ (n - 1 - t.1) := by
      rw [qubitIndexEquiv_flip_bit, Equiv.apply_symm_apply]
    rw [ite_congr (propext (by rw [Fin.ext_iff, hflip])) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  · simp [hbit]

/-- Multi-CNOT circuit $B = \prod_{t=1}^{n-1} \mathrm{CNOT}(0, t)$ realizing `bMat n`. -/
def bCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate n) :=
  ((List.finRange (n - 1)).map fun t ↦
    .cx ⟨0, by have := t.isLt; omega⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩
      (Fin.ne_of_val_ne (by simp))).reverse

theorem bCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (bCircuit n) = 0 ∧
      QuantumInformation.elemCountZ (bCircuit n) = 0 ∧
      QuantumInformation.elemCountX (bCircuit n) = 0 ∧
      QuantumInformation.elemCountCX (bCircuit n) = n - 1 ∧
      QuantumInformation.elemCountToffoli (bCircuit n) = 0 := by
  have hgen : ∀ (l : List (Fin (n - 1))),
      let c : List (QuantumInformation.ElementaryGate n) := l.map fun t ↦
        .cx ⟨0, by have := t.isLt; omega⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩
          (Fin.ne_of_val_ne (by simp))
      QuantumInformation.elemCountH c = 0 ∧ QuantumInformation.elemCountZ c = 0 ∧
      QuantumInformation.elemCountX c = 0 ∧ QuantumInformation.elemCountCX c = l.length ∧
      QuantumInformation.elemCountToffoli c = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, QuantumInformation.elemCountH_cons_cx,
        QuantumInformation.elemCountZ_cons_cx, QuantumInformation.elemCountX_cons_cx,
        QuantumInformation.elemCountCX_cons_cx, QuantumInformation.elemCountToffoli_cons_cx,
        List.length_cons]
      exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega, ih.2.2.2.2⟩
  simpa [bCircuit, List.length_finRange] using hgen (List.finRange (n - 1))

theorem bCircuit_matrix (n : ℕ) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (bCircuit n)).toLinearMap =
      bMat n := by
  have hfold : ∀ (l : List (Fin (n - 1))),
      QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
        ((l.map fun t ↦ QuantumInformation.ElementaryGate.cx ⟨0, by have := t.isLt; omega⟩
          ⟨t.1 + 1, by have := t.isLt; omega⟩ (Fin.ne_of_val_ne (by simp))).reverse)).toLinearMap =
      l.foldl (fun acc (t : Fin (n - 1)) ↦
        acc * cnotMat n ⟨0, by have := t.isLt; omega⟩ ⟨t.1 + 1, by have := t.isLt; omega⟩) 1 := by
    intro l; induction l using List.reverseRecOn with
    | nil => exact qubitOpToMatrix_elemCircuit_nil n
    | append_singleton l a ih =>
      rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.foldl_concat, qubitOpToMatrix_elemCircuit_cons, ih]
      congr 1; exact cnotGate_matrix n ⟨0, by have := a.isLt; omega⟩
        ⟨a.1 + 1, by have := a.isLt; omega⟩ (Fin.ne_of_val_ne (by simp))
  rw [bCircuit, bMat_def]; exact hfold (List.finRange (n - 1))

/-! ### 3. Multi-Controlled-$Z$ Negation, $C_n^-$, and LCU Circuit Families -/

theorem elemCircuitDepth_le_sum_counts {n : ℕ}
    (gs : List (QuantumInformation.ElementaryGate n)) :
    QuantumInformation.elemCircuitDepth gs ≤
      QuantumInformation.elemCountH gs + QuantumInformation.elemCountZ gs +
        QuantumInformation.elemCountX gs + QuantumInformation.elemCountCX gs +
        QuantumInformation.elemCountToffoli gs := by
  rw [QuantumInformation.elemCount_sum_eq_length]
  exact QuantumInformation.elemCircuitDepth_le_length gs

/-- Zero-ancilla circuit realizing `-multiControlledZ C` using one borrowed qubit `c ∉ C`
(and Barenco borrowable qubit `anc ∉ insert c C` when `3 ≤ C.card`), with `2` Hadamards and
`1` $Z$ gate. -/
noncomputable def negMCZCircuit {n : ℕ} (C : Finset (Fin n)) (c anc : Fin n) :
    List (QuantumInformation.ElementaryGate n) :=
  QuantumInformation.barencoSingleAncilla C c anc ++ [.x c, .h c, .x c, .h c, .x c] ++
    QuantumInformation.barencoSingleAncilla C c anc ++ [.z c]

private lemma negMCZCircuit_counts {n : ℕ} (C : Finset (Fin n)) (c anc : Fin n) :
    QuantumInformation.elemCountH (negMCZCircuit C c anc) = 2 ∧
      QuantumInformation.elemCountZ (negMCZCircuit C c anc) = 1 ∧
      QuantumInformation.elemCountX (negMCZCircuit C c anc) ≤ 5 ∧
      QuantumInformation.elemCountCX (negMCZCircuit C c anc) ≤ 2 ∧
      QuantumInformation.elemCountToffoli (negMCZCircuit C c anc) ≤ 16 * n + 32 := by
  obtain ⟨hbH, hbZ, hbX, hbCX, hbT⟩ := QuantumInformation.barencoSingleAncilla_counts C c anc
  have hcx := QuantumInformation.barencoSingleAncilla_countCX_le C c anc
  have ht := QuantumInformation.barencoSingleAncilla_countToffoli_le C c anc
  simp only [negMCZCircuit, QuantumInformation.elemCountH_append,
    QuantumInformation.elemCountZ_append, QuantumInformation.elemCountX_append,
    QuantumInformation.elemCountCX_append, QuantumInformation.elemCountToffoli_append,
    QuantumInformation.elemCountH_cons_x, QuantumInformation.elemCountH_cons_h,
    QuantumInformation.elemCountH_cons_z, QuantumInformation.elemCountH_nil,
    QuantumInformation.elemCountZ_cons_x, QuantumInformation.elemCountZ_cons_h,
    QuantumInformation.elemCountZ_cons_z, QuantumInformation.elemCountZ_nil,
    QuantumInformation.elemCountX_cons_x, QuantumInformation.elemCountX_cons_h,
    QuantumInformation.elemCountX_cons_z, QuantumInformation.elemCountX_nil,
    QuantumInformation.elemCountCX_cons_x, QuantumInformation.elemCountCX_cons_h,
    QuantumInformation.elemCountCX_cons_z, QuantumInformation.elemCountCX_nil,
    QuantumInformation.elemCountToffoli_cons_x, QuantumInformation.elemCountToffoli_cons_h,
    QuantumInformation.elemCountToffoli_cons_z, QuantumInformation.elemCountToffoli_nil,
    hbH, hbZ, hbX]
  refine ⟨trivial, trivial, ?_, by omega, by omega⟩
  split_ifs <;> omega

private lemma negMCZCircuit_ket {n : ℕ} {C : Finset (Fin n)} {c anc : Fin n}
    (hc : c ∉ C) (hanc : 3 ≤ C.card → anc ∉ insert c C) (x : Fin n → Bool) :
    QuantumInformation.elemCircuitUnitary (negMCZCircuit C c anc) (QuantumInformation.ket x) =
      -(QuantumInformation.multiControlledZ C (QuantumInformation.ket x)) := by
  have hmcx := QuantumInformation.barencoSingleAncilla_elemCircuitUnitary hc hanc
  have hzh : QuantumInformation.elemCircuitUnitary [.h c, .x c, .h c] =
      QuantumInformation.pauliZLinearIsometryEquiv c := by
    simp only [QuantumInformation.elemCircuitUnitary_cons,
      QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
      QuantumInformation.elemGateUnitary_h, QuantumInformation.elemGateUnitary_x]
    exact QuantumInformation.hadamardOp_trans_pauliXLinearIsometryEquiv_trans_hadamardOp c
  have hmid : ∀ y : Fin n → Bool,
      QuantumInformation.elemCircuitUnitary ([.x c, .h c, .x c, .h c, .x c])
        (QuantumInformation.ket y) = -(QuantumInformation.bitSpin (y c) : ℂ) •
          QuantumInformation.ket y := fun y ↦ by
    change QuantumInformation.elemCircuitUnitary
        ([.x c] ++ [.h c, .x c, .h c] ++ [.x c]) (QuantumInformation.ket y) = _
    simp only [QuantumInformation.elemCircuitUnitary_append, LinearIsometryEquiv.trans_apply,
      QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
      LinearIsometryEquiv.trans_refl, QuantumInformation.elemGateUnitary_x, hzh,
      QuantumInformation.pauliXLinearIsometryEquiv_ket,
      QuantumInformation.pauliZLinearIsometryEquiv_ket, map_smul, QuantumInformation.bitFlip_same,
      QuantumInformation.bitSpin_not, QuantumInformation.bitFlip_bitFlip, Complex.ofReal_neg]
  have hassoc : negMCZCircuit C c anc =
      (QuantumInformation.barencoSingleAncilla C c anc ++
        ([.x c, .h c, .x c, .h c, .x c] ++
          QuantumInformation.barencoSingleAncilla C c anc)) ++ [.z c] := by
    simp [negMCZCircuit, List.append_assoc]
  rw [hassoc]
  simp only [QuantumInformation.elemCircuitUnitary_append, LinearIsometryEquiv.trans_apply, hmcx]
  rw [QuantumInformation.multiControlledX_ket, hmid, map_smul,
    QuantumInformation.multiControlledX_ket]
  simp only [QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
    LinearIsometryEquiv.trans_refl, QuantumInformation.elemGateUnitary_z, map_smul,
    QuantumInformation.pauliZLinearIsometryEquiv_ket, smul_smul,
    QuantumInformation.multiControlledZ_ket]
  by_cases hx : ∀ q ∈ C, x q = true
  · have hcond : QuantumInformation.ctrlCond C ∅ x = true := by
      simp only [QuantumInformation.ctrlCond_eq_true, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true]
      exact hx
    have hc2 : QuantumInformation.ctrlCond C ∅ (QuantumInformation.bitFlip c x) = true := by
      simp only [QuantumInformation.ctrlCond_def, Finset.notMem_empty, false_implies,
        implies_true, and_true, decide_eq_true_eq]
      intro q hq; rw [QuantumInformation.bitFlip_ne x (ne_of_mem_of_not_mem hq hc)]; exact hx q hq
    simp only [QuantumInformation.ctrlFlipEquiv_apply, hcond, ↓reduceIte, hc2,
      QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_bitFlip, ite_eq_left hx]
    cases x c <;> simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
  · have hcond : QuantumInformation.ctrlCond C ∅ x = false := by
      simp only [QuantumInformation.ctrlCond_def, Finset.notMem_empty, false_implies,
        implies_true, and_true, decide_eq_false_iff_not]
      exact hx
    simp only [QuantumInformation.ctrlFlipEquiv_apply, hcond, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right hx]
    cases x c <;> simp [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]

private lemma negMCZCircuit_actsAsSystem {n : ℕ} {C : Finset (Fin (n + 1))}
    (hC : ∀ q ∈ C, q.1 < n) (hanc : 3 ≤ C.card → ⟨0, Nat.zero_lt_succ n⟩ ∉ insert (Fin.last n) C) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary
        (negMCZCircuit C (Fin.last n) ⟨0, Nat.zero_lt_succ n⟩))
      (-QuantumInformation.qubitOpToMatrix
        (QuantumInformation.multiControlledZ
          (C.attach.image fun q ↦ ⟨q.1.1, hC q.1 q.2⟩)).toLinearMap) := by
  have hc : Fin.last n ∉ C := fun h ↦ absurd (hC _ h) (by simp)
  intro x y g g'
  rw [negMCZCircuit_ket hc hanc, inner_neg_right, QuantumInformation.multiControlledZ_ket,
    inner_smul_right, QuantumInformation.inner_ket_ket, Matrix.neg_apply,
    ← QuantumInformation.qubitOpToMatrix_ket_inner]
  change -((if ∀ c ∈ C, ancillaExtendBool x g c = true then (-1 : ℂ) else 1) *
    if ancillaExtendBool y g' = ancillaExtendBool x g then 1 else 0) =
    if g' = g then -⟪QuantumInformation.ket y,
      QuantumInformation.multiControlledZ (C.attach.image fun q ↦ ⟨q.1.1, hC q.1 q.2⟩)
        (QuantumInformation.ket x)⟫_ℂ else 0
  rw [QuantumInformation.multiControlledZ_ket, inner_smul_right, QuantumInformation.inner_ket_ket]
  have hiff : (∀ q ∈ C, ancillaExtendBool x g q = true) ↔
      ∀ q ∈ C.attach.image (fun q ↦ (⟨q.1.1, hC q.1 q.2⟩ : Fin n)), x q = true := by
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, forall_exists_index]
    refine ⟨fun h a q hq ha ↦ ?_, fun h q hq ↦ ?_⟩
    · rw [← ha]; simpa [ancillaExtendBool_def, hC q hq] using h q hq
    · simpa [ancillaExtendBool_def, hC q hq] using h ⟨q.1, hC q hq⟩ q hq rfl
  simp only [ancillaExtendBool_eq_iff, hiff]
  by_cases hgg : g' = g <;> by_cases hyx : y = x <;> simp [hgg, hyx]

private lemma mczBasis_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 ^ n)) :
    (∀ q ∈ Finset.univ.filter (fun q : Fin n ↦ 1 ≤ q.1),
      ((QuantumInformation.qubitIndexEquiv n).symm i) q = true) ↔
      i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    QuantumInformation.qubitIndexEquiv_symm_testBit]
  have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hmlt := Nat.mod_lt i.1 (Nat.two_pow_pos (n - 1))
  constructor
  · intro h
    have hall : i.1 % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := by
      apply Nat.eq_of_testBit_eq; intro b
      by_cases hb : b < n - 1
      · rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
          Nat.testBit_two_pow_sub_one, decide_eq_true hb]
        simpa [show n - 1 - (n - 1 - b) = b by omega] using
          h ⟨n - 1 - b, by omega⟩ (by dsimp; omega)
      · have hp : 2 ^ (n - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hmlt hp),
          Nat.testBit_two_pow_sub_one, decide_eq_false hb]
    omega
  · intro h q hq
    have hall : i.1 % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := by omega
    have hb : n - 1 - q.1 < n - 1 := by omega
    have h1 := Nat.testBit_mod_two_pow i.1 (n - 1) (n - 1 - q.1)
    rw [decide_eq_true hb, Bool.true_and, hall, Nat.testBit_two_pow_sub_one,
      decide_eq_true hb] at h1
    exact h1.symm

private lemma mcz_idKronCkz_matrix {n : ℕ} (hn : 2 ≤ n) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.multiControlledZ
          (Finset.univ.filter fun q : Fin n ↦ 1 ≤ q.1)).toLinearMap =
      Matrix.diagonal (fun i : Fin (2 ^ n) ↦
        if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1) := by
  ext i j; rw [QuantumInformation.qubitOpToMatrix_apply, Matrix.diagonal_apply]
  change (QuantumInformation.multiControlledZ (Finset.univ.filter fun q : Fin n ↦ 1 ≤ q.1)
    (QuantumInformation.ket ((QuantumInformation.qubitIndexEquiv n).symm j))).ofLp
    ((QuantumInformation.qubitIndexEquiv n).symm i) = _
  rw [QuantumInformation.multiControlledZ_ket, PiLp.smul_apply, smul_eq_mul]
  simp only [QuantumInformation.ket_apply,
    (QuantumInformation.qubitIndexEquiv n).symm.injective.eq_iff]
  by_cases hij : i = j
  · subst hij; simp only [ite_true, mul_one, ← mczBasis_iff hn i]
  · simp [hij]

/-- Core ancilla-free circuit for $I \otimes C_{n-1}(Z)$ on `n ≥ 2` qubits with `0` $Z$ gates and
`2` Hadamards. -/
noncomputable def idKronCkzCore (n : ℕ) : List (QuantumInformation.ElementaryGate n) :=
  if h2 : n = 2 then [.h ⟨1, by omega⟩, .x ⟨1, by omega⟩, .h ⟨1, by omega⟩]
  else if h3 : 3 ≤ n then
    QuantumInformation.mczCircuit (Finset.univ.filter fun q : Fin n ↦ 1 ≤ q.1)
      ⟨n - 1, by omega⟩ ⟨0, by omega⟩
  else []

theorem idKronCkzCore_counts (n : ℕ) :
    QuantumInformation.elemCountH (idKronCkzCore n) ≤ 2 ∧
      QuantumInformation.elemCountZ (idKronCkzCore n) = 0 ∧
      QuantumInformation.elemCountX (idKronCkzCore n) ≤ 1 ∧
      QuantumInformation.elemCountCX (idKronCkzCore n) ≤ 1 ∧
      QuantumInformation.elemCountToffoli (idKronCkzCore n) ≤ 8 * n + 16 := by
  by_cases h2 : n = 2
  · simp [idKronCkzCore, h2]
  · by_cases h3 : 3 ≤ n
    · have hC : 2 ≤ (Finset.univ.filter fun q : Fin n ↦ 1 ≤ q.1).card := by
        have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ⊆
            Finset.univ.filter fun q : Fin n ↦ 1 ≤ q.1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp
        have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ :=
          Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 from by omega)
        exact Finset.card_pair hne ▸ Finset.card_le_card hsub
      rw [idKronCkzCore, dite_eq_right h2, dite_eq_left h3]
      have hX := QuantumInformation.mczCircuit_countX
        (Finset.univ.filter fun q : Fin n ↦ 1 ≤ q.1) ⟨n - 1, by omega⟩ ⟨0, by omega⟩
      refine ⟨QuantumInformation.mczCircuit_countH_le _ _ _, ?_, by omega,
        QuantumInformation.mczCircuit_countCX_le _ _ _,
        QuantumInformation.mczCircuit_countToffoli_le _ _ _⟩
      rw [QuantumInformation.mczCircuit_def, ite_eq_right (by omega)]
      simp [(QuantumInformation.barencoSingleAncilla_counts _ _ _).2.1]
    · simp [idKronCkzCore, h2, h3]

theorem idKronCkzCore_matrix {n : ℕ} (hn : 2 ≤ n) :
    QuantumInformation.qubitOpToMatrix
        (QuantumInformation.elemCircuitUnitary (idKronCkzCore n)).toLinearMap =
      Matrix.diagonal (fun i : Fin (2 ^ n) ↦
        if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1) := by
  rw [← mcz_idKronCkz_matrix hn]
  by_cases h2 : n = 2
  · subst h2; rw [idKronCkzCore, dite_eq_left rfl]
    have hC2 : (Finset.univ.filter fun q : Fin 2 ↦ 1 ≤ q.1) = {⟨1, by omega⟩} := by
      ext q; fin_cases q <;> simp
    have hu : QuantumInformation.elemCircuitUnitary
        ([.h ⟨1, by omega⟩, .x ⟨1, by omega⟩, .h ⟨1, by omega⟩] :
          List (QuantumInformation.ElementaryGate 2)) =
        QuantumInformation.multiControlledZ (Finset.univ.filter fun q : Fin 2 ↦ 1 ≤ q.1) := by
      rw [hC2, QuantumInformation.multiControlledZ_singleton]
      simp only [QuantumInformation.elemCircuitUnitary_cons,
        QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
        QuantumInformation.elemGateUnitary_h, QuantumInformation.elemGateUnitary_x]
      exact QuantumInformation.hadamardOp_trans_pauliXLinearIsometryEquiv_trans_hadamardOp _
    rw [hu]
  · have h3 : 3 ≤ n := by omega
    rw [idKronCkzCore, dite_eq_right h2, dite_eq_left h3]
    have ht : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun q : Fin n ↦ 1 ≤ q.1) := by
      simp [show 1 ≤ n - 1 by omega]
    have hb : 4 ≤ (Finset.univ.filter (fun q : Fin n ↦ 1 ≤ q.1)).card →
        (⟨0, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun q : Fin n ↦ 1 ≤ q.1) := by
      intro _; simp
    rw [QuantumInformation.mczCircuit_elemCircuitUnitary ht hb]

/-- Ancilla-assisted circuit realizing `idKronCkz n` for `1 ≤ n` with `0` $Z$ gates and `≤ 2` $H$.
-/
noncomputable def idKronCkzAncCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate (n + 1)) :=
  if h1 : n = 1 then
    [.x ⟨1, by omega⟩, .h ⟨1, by omega⟩, .x ⟨1, by omega⟩, .h ⟨1, by omega⟩, .x ⟨1, by omega⟩]
  else QuantumInformation.embedElemCircuit (castSuccEmb n) (idKronCkzCore n)

theorem idKronCkzAncCircuit_def (n : ℕ) :
    idKronCkzAncCircuit n =
      if h1 : n = 1 then
        [.x ⟨1, by omega⟩, .h ⟨1, by omega⟩, .x ⟨1, by omega⟩, .h ⟨1, by omega⟩, .x ⟨1, by omega⟩]
      else QuantumInformation.embedElemCircuit (castSuccEmb n) (idKronCkzCore n) := by rfl

theorem idKronCkzAncCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (idKronCkzAncCircuit n) ≤ 2 ∧
      QuantumInformation.elemCountZ (idKronCkzAncCircuit n) = 0 ∧
      QuantumInformation.elemCountX (idKronCkzAncCircuit n) ≤ 3 ∧
      QuantumInformation.elemCountCX (idKronCkzAncCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountToffoli (idKronCkzAncCircuit n) ≤ 8 * n + 16 := by
  by_cases h1 : n = 1
  · simp [idKronCkzAncCircuit, h1]
  · have hc := idKronCkzCore_counts n
    simp only [idKronCkzAncCircuit, dite_eq_right h1,
      QuantumInformation.elemCountH_embedElemCircuit,
      QuantumInformation.elemCountZ_embedElemCircuit,
      QuantumInformation.elemCountX_embedElemCircuit,
      QuantumInformation.elemCountCX_embedElemCircuit,
      QuantumInformation.elemCountToffoli_embedElemCircuit]
    omega

theorem idKronCkzAncCircuit_acts {n : ℕ} (hn : 1 ≤ n) :
    ActsOnZeroAnc (QuantumInformation.elemCircuitUnitary (idKronCkzAncCircuit n))
      (Matrix.diagonal (fun i : Fin (2 ^ n) ↦
        if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1)) := by
  by_cases h1 : n = 1
  · subst h1
    have hzh : QuantumInformation.elemCircuitUnitary
        ([.h ⟨1, by omega⟩, .x ⟨1, by omega⟩, .h ⟨1, by omega⟩] :
          List (QuantumInformation.ElementaryGate 2)) =
        QuantumInformation.pauliZLinearIsometryEquiv ⟨1, by omega⟩ := by
      simp only [QuantumInformation.elemCircuitUnitary_cons,
        QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
        QuantumInformation.elemGateUnitary_h, QuantumInformation.elemGateUnitary_x]
      exact QuantumInformation.hadamardOp_trans_pauliXLinearIsometryEquiv_trans_hadamardOp _
    intro x y g'
    rw [idKronCkzAncCircuit, dite_eq_left rfl,
      show ([.x ⟨1, by omega⟩, .h ⟨1, by omega⟩, .x ⟨1, by omega⟩, .h ⟨1, by omega⟩,
        .x ⟨1, by omega⟩] : List (QuantumInformation.ElementaryGate 2)) =
        [.x ⟨1, by omega⟩] ++ [.h ⟨1, by omega⟩, .x ⟨1, by omega⟩, .h ⟨1, by omega⟩] ++
          [.x ⟨1, by omega⟩] from rfl,
      QuantumInformation.elemCircuitUnitary_append, QuantumInformation.elemCircuitUnitary_append,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      QuantumInformation.elemCircuitUnitary_cons, QuantumInformation.elemCircuitUnitary_nil,
      LinearIsometryEquiv.trans_refl, QuantumInformation.elemGateUnitary_x, hzh,
      QuantumInformation.pauliXLinearIsometryEquiv_ket,
      QuantumInformation.pauliZLinearIsometryEquiv_ket, map_smul,
      QuantumInformation.pauliXLinearIsometryEquiv_ket]
    have hxb : (QuantumInformation.bitFlip ⟨1, by omega⟩ (ancillaExtendBool x false))
        ⟨1, by omega⟩ = true := by
      rw [QuantumInformation.bitFlip_same, show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl,
        ancillaExtendBool_last]; rfl
    rw [hxb, QuantumInformation.bitSpin_true, QuantumInformation.bitFlip_bitFlip, inner_smul_right,
      QuantumInformation.inner_ket_ket, Matrix.diagonal_apply]
    simp only [ancillaExtendBool_eq_iff, Nat.sub_self, pow_zero, Nat.mod_one, zero_add, ite_true,
      Complex.ofReal_neg, Complex.ofReal_one]
    by_cases hg' : g' = false <;> by_cases hyx : y = x <;>
      simp [hg', hyx, (QuantumInformation.qubitIndexEquiv 1).injective.eq_iff]
  · rw [idKronCkzAncCircuit, dite_eq_right h1]
    exact (ActsAsSystem.embed (idKronCkzCore n) (idKronCkzCore_matrix (by omega))).toZeroAnc

/-- Dirty-ancilla circuit realizing `-idKronCkz n` for `1 ≤ n` with `≤ 2` $H$ and `≤ 1` $Z$. -/
noncomputable def negIdKronCkzDirtyCircuit (n : ℕ) :
    List (QuantumInformation.ElementaryGate (n + 1)) :=
  if h1 : n ≤ 1 then []
  else if h2 : n = 2 then
    QuantumInformation.embedElemCircuit (castSuccEmb n)
      [.x ⟨1, by omega⟩, .z ⟨1, by omega⟩, .x ⟨1, by omega⟩]
  else negMCZCircuit (Finset.univ.filter fun q : Fin (n + 1) ↦ 1 ≤ q.1 ∧ q.1 < n)
    (Fin.last n) ⟨0, Nat.zero_lt_succ n⟩

theorem negIdKronCkzDirtyCircuit_counts (n : ℕ) :
    QuantumInformation.elemCountH (negIdKronCkzDirtyCircuit n) ≤ 2 ∧
      QuantumInformation.elemCountZ (negIdKronCkzDirtyCircuit n) ≤ 1 ∧
      QuantumInformation.elemCountX (negIdKronCkzDirtyCircuit n) ≤ 5 ∧
      QuantumInformation.elemCountCX (negIdKronCkzDirtyCircuit n) ≤ 2 ∧
      QuantumInformation.elemCountToffoli (negIdKronCkzDirtyCircuit n) ≤ 16 * n + 48 := by
  by_cases h1 : n ≤ 1
  · simp [negIdKronCkzDirtyCircuit, h1]
  · by_cases h2 : n = 2
    · simp [negIdKronCkzDirtyCircuit, h2]
    · rw [negIdKronCkzDirtyCircuit, dite_eq_right h1, dite_eq_right h2]
      have hc := negMCZCircuit_counts
        (Finset.univ.filter fun q : Fin (n + 1) ↦ 1 ≤ q.1 ∧ q.1 < n)
        (Fin.last n) ⟨0, Nat.zero_lt_succ n⟩
      omega

theorem negIdKronCkzDirtyCircuit_acts {n : ℕ} (hn : 1 ≤ n) :
    ActsAsSystem (QuantumInformation.elemCircuitUnitary (negIdKronCkzDirtyCircuit n))
      (-Matrix.diagonal (fun i : Fin (2 ^ n) ↦
        if i.1 % 2 ^ (n - 1) + 1 = 2 ^ (n - 1) then (-1 : ℂ) else 1)) := by
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1; intro x y g g'
    rw [negIdKronCkzDirtyCircuit, dite_eq_left le_rfl, QuantumInformation.elemCircuitUnitary_nil,
      LinearIsometryEquiv.coe_refl, id_eq, QuantumInformation.inner_ket_ket,
      Matrix.neg_apply, Matrix.diagonal_apply]
    simp only [ancillaExtendBool_eq_iff, Nat.sub_self, pow_zero, Nat.mod_one, zero_add, ite_true]
    by_cases hgg : g' = g <;> by_cases hyx : y = x <;>
      simp [hgg, hyx, (QuantumInformation.qubitIndexEquiv 1).injective.eq_iff]
  · by_cases h2 : n = 2
    · subst h2
      have hm : QuantumInformation.qubitOpToMatrix (QuantumInformation.elemCircuitUnitary
          ([.x ⟨1, by omega⟩, .z ⟨1, by omega⟩, .x ⟨1, by omega⟩] :
            List (QuantumInformation.ElementaryGate 2))).toLinearMap =
          -(Matrix.diagonal fun i : Fin (2 ^ 2) ↦
            if i.1 % 2 ^ (2 - 1) + 1 = 2 ^ (2 - 1) then (-1 : ℂ) else 1) := by
        rw [← mcz_idKronCkz_matrix (by omega)]; ext i j
        have hxz : QuantumInformation.elemCircuitUnitary
            ([.x ⟨1, by omega⟩, .z ⟨1, by omega⟩, .x ⟨1, by omega⟩] :
              List (QuantumInformation.ElementaryGate 2)) (QuantumInformation.ket
              ((QuantumInformation.qubitIndexEquiv 2).symm j)) =
            -(QuantumInformation.multiControlledZ
              (Finset.univ.filter fun q : Fin 2 ↦ 1 ≤ q.1) (QuantumInformation.ket
              ((QuantumInformation.qubitIndexEquiv 2).symm j))) := by
          have hC2 : (Finset.univ.filter fun q : Fin 2 ↦ 1 ≤ q.1) = {⟨1, by omega⟩} := by
            ext q; fin_cases q <;> simp
          rw [hC2, QuantumInformation.multiControlledZ_singleton]
          simp only [QuantumInformation.elemCircuitUnitary_cons,
            QuantumInformation.elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl,
            QuantumInformation.elemGateUnitary_x, QuantumInformation.elemGateUnitary_z,
            LinearIsometryEquiv.trans_apply, QuantumInformation.pauliXLinearIsometryEquiv_ket,
            QuantumInformation.pauliZLinearIsometryEquiv_ket, map_smul,
            QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not,
            QuantumInformation.bitFlip_bitFlip, Complex.ofReal_neg, ← neg_smul]
        rw [QuantumInformation.qubitOpToMatrix_apply, Matrix.neg_apply,
          QuantumInformation.qubitOpToMatrix_apply]
        change (QuantumInformation.elemCircuitUnitary _ _).ofLp _ =
          -(QuantumInformation.multiControlledZ _ _).ofLp _
        rw [hxz]; rfl
      rw [negIdKronCkzDirtyCircuit, dite_eq_right h1, dite_eq_left rfl]
      exact ActsAsSystem.embed _ hm
    · rw [negIdKronCkzDirtyCircuit, dite_eq_right h1, dite_eq_right h2]
      let C : Finset (Fin (n + 1)) := Finset.univ.filter fun q ↦ 1 ≤ q.1 ∧ q.1 < n
      have hC : ∀ q ∈ C, q.1 < n := fun q hq ↦ (Finset.mem_filter.mp hq).2.2
      have hanc : 3 ≤ C.card → ⟨0, Nat.zero_lt_succ n⟩ ∉ insert (Fin.last n) C := fun _ h ↦ by
        simp only [Finset.mem_insert, Fin.ext_iff, Fin.val_last, C, Finset.mem_filter,
          Finset.mem_univ, true_and] at h
        omega
      have himg : C.attach.image (fun q ↦ (⟨q.1.1, hC q.1 q.2⟩ : Fin n)) =
          Finset.univ.filter fun q : Fin n ↦ 1 ≤ q.1 := by
        ext q; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Fin.ext_iff, C, Finset.mem_filter, Finset.mem_univ]
        exact ⟨fun ⟨a, ⟨ha1, _⟩, ha⟩ ↦ ha ▸ ha1,
          fun hq ↦ ⟨⟨q.1, by omega⟩, ⟨hq, q.isLt⟩, rfl⟩⟩
      have hact := negMCZCircuit_actsAsSystem hC hanc
      rwa [himg, mcz_idKronCkz_matrix (by omega)] at hact

/-- Dirty-ancilla circuit implementing $+C_n^-$ on `Fin (n + 1)`. -/
noncomputable def cMinusDirtyCircuit (n : ℕ) :
    List (QuantumInformation.ElementaryGate (n + 1)) :=
  let cs := castSuccEmb n
  QuantumInformation.embedElemCircuit cs (firstXCircuit n ++ bCircuit n) ++
    negIdKronCkzDirtyCircuit n ++
    QuantumInformation.embedElemCircuit cs (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)

theorem cMinusDirtyCircuit_def (n : ℕ) :
    cMinusDirtyCircuit n =
      let cs := castSuccEmb n
      QuantumInformation.embedElemCircuit cs (firstXCircuit n ++ bCircuit n) ++
        negIdKronCkzDirtyCircuit n ++
        QuantumInformation.embedElemCircuit cs
          (firstXCircuit n ++ bCircuit n ++ firstXCircuit n) := by rfl

/-- Negated-last-$Z$ circuit $X_{n-1} Z_{n-1} X_{n-1} = -(I^{\otimes (n-1)} \otimes Z)$ on `n`. -/
def negLastZCircuit (n : ℕ) : List (QuantumInformation.ElementaryGate n) :=
  if hn : 0 < n then [.x ⟨n - 1, by omega⟩, .z ⟨n - 1, by omega⟩, .x ⟨n - 1, by omega⟩] else []

theorem negLastZCircuit_def (n : ℕ) :
    negLastZCircuit n =
      if hn : 0 < n then [.x ⟨n - 1, by omega⟩, .z ⟨n - 1, by omega⟩, .x ⟨n - 1, by omega⟩]
      else [] := by rfl

/-- 1-ancilla circuit family implementing `dirUnitary n l` ($l \in \mathrm{Fin}\ 5$) with `0` $Z$
gates and `≤ 2` $H$ gates. -/
noncomputable def dirCircuit (n : ℕ) :
    Fin 5 → List (QuantumInformation.ElementaryGate (n + 1))
  | 0 => []
  | 1 => QuantumInformation.incrementCircuit n
  | 2 => QuantumInformation.decrementCircuit n
  | 3 => QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n)
  | 4 =>
    let cs := castSuccEmb n
    QuantumInformation.embedElemCircuit cs (firstXCircuit n ++ bCircuit n) ++
      idKronCkzAncCircuit n ++
      QuantumInformation.embedElemCircuit cs (firstXCircuit n ++ bCircuit n ++ firstXCircuit n)

theorem dirCircuit_def (n : ℕ) (l : Fin 5) :
    dirCircuit n l = match l with
      | 0 => []
      | 1 => QuantumInformation.incrementCircuit n
      | 2 => QuantumInformation.decrementCircuit n
      | 3 => QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n)
      | 4 =>
        let cs := castSuccEmb n
        QuantumInformation.embedElemCircuit cs (firstXCircuit n ++ bCircuit n) ++
          idKronCkzAncCircuit n ++
          QuantumInformation.embedElemCircuit cs
            (firstXCircuit n ++ bCircuit n ++ firstXCircuit n) := by rfl

/-- 1-ancilla circuit family implementing `perUnitary n l` ($l \in \mathrm{Fin}\ 3$) with `0` $Z$
and `0` $H$ gates. -/
noncomputable def perCircuit (n : ℕ) (l : Fin 3) :
    List (QuantumInformation.ElementaryGate (n + 1)) :=
  dirCircuit n ⟨l.1, by omega⟩

theorem perCircuit_def (n : ℕ) (l : Fin 3) :
    perCircuit n l = dirCircuit n ⟨l.1, by omega⟩ := by rfl

/-- 1-ancilla circuit family implementing `nrUnitary n l` ($l \in \mathrm{Fin}\ 10$) with `≤ 1` $Z$
and `≤ 2` $H$ gates. -/
noncomputable def nrCircuit (n : ℕ) :
    Fin 10 → List (QuantumInformation.ElementaryGate (n + 1))
  | 0 => []
  | 1 => QuantumInformation.embedElemCircuit (castSuccEmb n) (lastXCircuit n)
  | 2 => QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n)
  | 3 => QuantumInformation.embedElemCircuit (castSuccEmb n) (lastZCircuit n)
  | 4 => QuantumInformation.incrementCircuit n
  | 5 => QuantumInformation.decrementCircuit n
  | 6 => cMinusDirtyCircuit n
  | 7 => cMinusDirtyCircuit n ++
      QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n)
  | 8 =>
    let cs := castSuccEmb n
    QuantumInformation.embedElemCircuit cs (negLastZCircuit n ++ firstXCircuit n ++ bCircuit n) ++
      idKronCkzAncCircuit n ++
      QuantumInformation.embedElemCircuit cs
        (firstXCircuit n ++ bCircuit n ++ firstXCircuit n ++ pauliXCircuit n)
  | 9 => QuantumInformation.embedElemCircuit (castSuccEmb n) (lastXCircuit n) ++
      cMinusDirtyCircuit n ++
      QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n)

theorem nrCircuit_def (n : ℕ) (l : Fin 10) :
    nrCircuit n l = match l with
      | 0 => []
      | 1 => QuantumInformation.embedElemCircuit (castSuccEmb n) (lastXCircuit n)
      | 2 => QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n)
      | 3 => QuantumInformation.embedElemCircuit (castSuccEmb n) (lastZCircuit n)
      | 4 => QuantumInformation.incrementCircuit n
      | 5 => QuantumInformation.decrementCircuit n
      | 6 => cMinusDirtyCircuit n
      | 7 => cMinusDirtyCircuit n ++
          QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n)
      | 8 =>
        let cs := castSuccEmb n
        QuantumInformation.embedElemCircuit cs
            (negLastZCircuit n ++ firstXCircuit n ++ bCircuit n) ++
          idKronCkzAncCircuit n ++
          QuantumInformation.embedElemCircuit cs
            (firstXCircuit n ++ bCircuit n ++ firstXCircuit n ++ pauliXCircuit n)
      | 9 => QuantumInformation.embedElemCircuit (castSuccEmb n) (lastXCircuit n) ++
          cMinusDirtyCircuit n ++
          QuantumInformation.embedElemCircuit (castSuccEmb n) (pauliXCircuit n) := by rfl

/-- 1-ancilla circuit family implementing the 4 Appendix A $\tau$-word LCU terms. -/
noncomputable def tauWordCircuit (n : ℕ) (r : Fin n → Fin 4) :
    Fin 4 → List (QuantumInformation.ElementaryGate (n + 1))
  | 0 => QuantumInformation.embedElemCircuit (castSuccEmb n)
      (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3)) ++
        pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3)))
  | 1 => QuantumInformation.embedElemCircuit (castSuccEmb n)
      (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3)) ++ lastZCircuit n ++
        pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3)))
  | 2 => QuantumInformation.embedElemCircuit (castSuccEmb n)
      (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3))) ++
      cMinusDirtyCircuit n ++
      QuantumInformation.embedElemCircuit (castSuccEmb n)
        (pauliXCircuit n ++ pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3)))
  | 3 => QuantumInformation.embedElemCircuit (castSuccEmb n)
      (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3))) ++
      nrCircuit n 8 ++
      QuantumInformation.embedElemCircuit (castSuccEmb n)
        (pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3)))

theorem tauWordCircuit_def (n : ℕ) (r : Fin n → Fin 4) (l : Fin 4) :
    tauWordCircuit n r l = match l with
      | 0 => QuantumInformation.embedElemCircuit (castSuccEmb n)
          (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3)) ++
            pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3)))
      | 1 => QuantumInformation.embedElemCircuit (castSuccEmb n)
          (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3)) ++ lastZCircuit n ++
            pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3)))
      | 2 => QuantumInformation.embedElemCircuit (castSuccEmb n)
          (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3))) ++
          cMinusDirtyCircuit n ++
          QuantumInformation.embedElemCircuit (castSuccEmb n)
            (pauliXCircuit n ++ pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3)))
      | 3 => QuantumInformation.embedElemCircuit (castSuccEmb n)
          (pauliXMaskCircuit n (fun i ↦ decide (r i = 1 ∨ r i = 3))) ++
          nrCircuit n 8 ++
          QuantumInformation.embedElemCircuit (castSuccEmb n)
            (pauliXMaskCircuit n (fun i ↦ decide (r i = 2 ∨ r i = 3))) := by rfl

end Papers.arxiv_2601_06370
