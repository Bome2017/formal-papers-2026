module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Burke, Ciaran McGoldrick, "Quantum
   Search without Global Diffusion", arXiv:2604.15435, https://arxiv.org/abs/2604.15435.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Search without Global Diffusion — Core Definitions

Core Hilbert-space carriers, tensor-product states, local register operators, the global phase
oracle, local (partial) diffusion operators, the recursive reflection construction `W_k`, the
recursively defined rotation angles `γ_k`, and the invariant `2 ^ m`-dimensional subspace
embedding for John Burke and Ciaran McGoldrick, *"Quantum Search without Global Diffusion"*
(`arXiv:2604.15435`).

## Main definitions

- `RegSpace`: the complex Hilbert space `EuclideanSpace ℂ (∀ i : Fin m, ι i)` of an
  `m`-register partitioned quantum search space.
- `tensorState`: product state `⨂ i, ψ i` across the `m` registers.
- `liftLocalOp`, `liftLocalIsometryEquiv`: lifts a linear map or unitary acting strictly on a
  single register `j` to `RegSpace ι` with the identity on all other registers `i ≠ j`.
- `tensorUnitary`: product state-preparation unitary `A = ⨂ i, A i`.
- `phaseOracle`: global phase reflection `S_x` flipping the phase of the target product state
  `⨂ i, x i` (`main.tex:88,211`).
- `localDiffuser`: local (partial) diffusion reflection `S_{ψ_j}` reflecting about `ψ j` strictly
  on register `j` (`main.tex:90,207`).
- `recursiveReflection`: recursive unitary reflection `W_k` constructed strictly from `S_x` and
  local diffusers `S_{ψ_0}, …, S_{ψ_{k-1}}` (`main.tex:79,94,187,189`).
- `stageIterate`: stage search iterate `G_k = S_{ψ_k} ∘ W_k`.
- `regTargetProb`: probability of measuring target state `x j` on register `j`, bridged directly
  to `Cslib.Quantum.measureProb` on computational basis states.
- `recursiveAngle`, `stageProbFormula`, `oracleCalls`: the scalar angle recursion `γ_k`, closed-
  form stage probability formula, and oracle call count (`main.tex:123,127,189,205`).
- `reducedEmbed`: isometric embedding of `EuclideanSpace ℂ (Fin m → Bool)` onto the
  `2 ^ m`-dimensional invariant tensor product of the local target/initial 2D planes.

## Formalization note

In the staged `main.tex`, Section 2 (`main.tex:99`) and Section 3
(`main.tex:102-103`) have empty bodies; all constructions here are uniquely anchored to the
compiled prose specifications, eigenspace dimensions, asymptotic formulas, and numerical
predictions in `main.tex:79-96,123-154,187-215`.
-/

public section

namespace Papers.arxiv_2604_15435

open scoped ComplexOrder InnerProductSpace

/-! ### Private submodule congruence helpers -/

private theorem starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K L : Submodule ℂ E} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (h : K = L) : K.starProjection = L.starProjection := by
  subst h; rfl

private theorem reflection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K L : Submodule ℂ E} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (h : K = L) : K.reflection = L.reflection := by
  subst h; rfl

private theorem linearIsometryEquiv_mul_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U V : E ≃ₗᵢ[ℂ] E) (v : E) :
    (U * V) v = U (V v) := rfl

private theorem linearIsometryEquiv_symm_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U V : E ≃ₗᵢ[ℂ] E) :
    (U * V).symm = V.symm * U.symm := by
  rw [← LinearIsometryEquiv.inv_def, mul_inv_rev, LinearIsometryEquiv.inv_def,
    LinearIsometryEquiv.inv_def]

private theorem linearIsometryEquiv_symm_mul_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) :
    U.symm * U = 1 := by
  rw [← LinearIsometryEquiv.inv_def, inv_mul_cancel]

private theorem linearIsometryEquiv_pow_symm_of_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (n : ℕ) (A B : E ≃ₗᵢ[ℂ] E) (hA : A.symm = A) (hB : B.symm = B) :
    ((A * B) ^ n).symm = (B * A) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero]
      rfl
  | succ n ihn =>
      rw [pow_succ, linearIsometryEquiv_symm_mul, ihn, linearIsometryEquiv_symm_mul,
        hA, hB, pow_succ']

/-! ### Partitioned register Hilbert space and tensor-product states -/

/-- The complex Hilbert space of a search register partitioned into `m` non-overlapping registers
indexed by `i : Fin m`, where register `i` has finite basis type `ι i`. -/
public abbrev RegSpace {m : ℕ} (ι : Fin m → Type*) :=
  EuclideanSpace ℂ (∀ i : Fin m, ι i)

section RegSpaceAPI

variable {m : ℕ} {ι : Fin m → Type*}

/-- Tensor-product state `⨂ i, ψ i` in `RegSpace ι`. -/
public def tensorState (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) : RegSpace ι :=
  WithLp.toLp 2 fun c ↦ ∏ i : Fin m, (ψ i).ofLp (c i)

@[simp]
public theorem tensorState_apply (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (c : ∀ i, ι i) :
    (tensorState ψ).ofLp c = ∏ i : Fin m, (ψ i).ofLp (c i) := by rfl

/-- Tensor product of computational basis kets equals the product basis ket. -/
public theorem tensorState_ket [∀ i, DecidableEq (ι i)] (t : ∀ i : Fin m, ι i) :
    tensorState (fun i ↦ Cslib.Quantum.ket (t i)) = Cslib.Quantum.ket t := by
  ext c
  simp only [tensorState_apply, Cslib.Quantum.ket_apply]
  by_cases h : c = t
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, c i ≠ t i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Updating one tensor factor is linear in the updated factor (addition). -/
public theorem tensorState_update_add (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (j : Fin m)
    (u v : EuclideanSpace ℂ (ι j)) :
    tensorState (Function.update ψ j (u + v)) =
      tensorState (Function.update ψ j u) + tensorState (Function.update ψ j v) := by
  ext c
  simp only [tensorState_apply, PiLp.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∀ f : EuclideanSpace ℂ (ι j),
      ∏ i ∈ Finset.univ.erase j, (Function.update ψ j f i).ofLp (c i) =
        ∏ i ∈ Finset.univ.erase j, (ψ i).ofLp (c i) := fun f ↦
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, hrest, hrest, Function.update_self, Function.update_self, Function.update_self,
    PiLp.add_apply, add_mul]

/-- Updating one tensor factor is linear in the updated factor (scalar multiplication). -/
public theorem tensorState_update_smul (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (j : Fin m)
    (a : ℂ) (u : EuclideanSpace ℂ (ι j)) :
    tensorState (Function.update ψ j (a • u)) = a • tensorState (Function.update ψ j u) := by
  ext c
  simp only [tensorState_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∀ f : EuclideanSpace ℂ (ι j),
      ∏ i ∈ Finset.univ.erase j, (Function.update ψ j f i).ofLp (c i) =
        ∏ i ∈ Finset.univ.erase j, (ψ i).ofLp (c i) := fun f ↦
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, hrest, Function.update_self, Function.update_self, PiLp.smul_apply, smul_eq_mul,
    mul_assoc]

/-- Inner product of two tensor-product states factors as the product of register inner products. -/
public theorem inner_tensorState [∀ i, Fintype (ι i)]
    (φ ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    ⟪tensorState φ, tensorState ψ⟫_ℂ = ∏ i : Fin m, ⟪φ i, ψ i⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    tensorState_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a ↦ (ψ i).ofLp a * star ((φ i).ofLp a))).symm

/-- Norm of a tensor-product state factors as the product of register norms. -/
public theorem norm_tensorState [∀ i, Fintype (ι i)]
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    ‖tensorState ψ‖ = ∏ i : Fin m, ‖ψ i‖ := by
  have hsq : ‖tensorState ψ‖ ^ 2 = (∏ i : Fin m, ‖ψ i‖) ^ 2 := by
    have hc : ((‖tensorState ψ‖ : ℂ) ^ 2) = (((∏ i : Fin m, ‖ψ i‖) : ℂ) ^ 2) := by
      calc ((‖tensorState ψ‖ : ℂ) ^ 2)
          = ⟪tensorState ψ, tensorState ψ⟫_ℂ := (inner_self_eq_norm_sq_to_K (tensorState ψ)).symm
        _ = ∏ i : Fin m, ⟪ψ i, ψ i⟫_ℂ := inner_tensorState ψ ψ
        _ = ∏ i : Fin m, ((‖ψ i‖ : ℂ) ^ 2) :=
            Finset.prod_congr rfl fun i _ ↦ inner_self_eq_norm_sq_to_K (ψ i)
        _ = (∏ i : Fin m, (‖ψ i‖ : ℂ)) ^ 2 := by rw [Finset.prod_pow]
        _ = (((∏ i : Fin m, ‖ψ i‖) : ℂ) ^ 2) := by rfl
    exact_mod_cast hc
  have h1 : 0 ≤ ‖tensorState ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ∏ i : Fin m, ‖ψ i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  nlinarith

/-- A tensor product of unit register states is a unit state. -/
public theorem norm_tensorState_eq_one [∀ i, Fintype (ι i)]
    {ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)} (hψ : ∀ i, ‖ψ i‖ = 1) :
    ‖tensorState ψ‖ = 1 := by
  rw [norm_tensorState]
  exact Finset.prod_eq_one fun i _ ↦ hψ i

/-- Register-`j` slice of a multi-register vector `v` with all other coordinates fixed to `c`. -/
public def registerSlice (j : Fin m) (c : ∀ i, ι i) (v : RegSpace ι) : EuclideanSpace ℂ (ι j) :=
  WithLp.toLp 2 fun a ↦ v.ofLp (Function.update c j a)

@[simp]
public theorem registerSlice_apply (j : Fin m) (c : ∀ i, ι i) (v : RegSpace ι) (a : ι j) :
    (registerSlice j c v).ofLp a = v.ofLp (Function.update c j a) := by rfl

private theorem registerSlice_add (j : Fin m) (c : ∀ i, ι i) (v w : RegSpace ι) :
    registerSlice j c (v + w) = registerSlice j c v + registerSlice j c w := by
  ext a; rfl

private theorem registerSlice_smul (j : Fin m) (c : ∀ i, ι i) (a : ℂ) (v : RegSpace ι) :
    registerSlice j c (a • v) = a • registerSlice j c v := by
  ext x; rfl

private theorem registerSlice_tensorState (j : Fin m) (c : ∀ i, ι i)
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    registerSlice j c (tensorState ψ) =
      (∏ i ∈ Finset.univ.erase j, (ψ i).ofLp (c i)) • ψ j := by
  ext a
  simp only [registerSlice_apply, tensorState_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Lifts a linear operator `T` on register `j` to `RegSpace ι`, acting strictly locally on
register `j` and as the identity on all other registers `i ≠ j`. -/
public def liftLocalOp (j : Fin m)
    (T : EuclideanSpace ℂ (ι j) →ₗ[ℂ] EuclideanSpace ℂ (ι j)) :
    RegSpace ι →ₗ[ℂ] RegSpace ι where
  toFun v := WithLp.toLp 2 fun c ↦ (T (registerSlice j c v)).ofLp (c j)
  map_add' v w := by
    ext c
    simp only [registerSlice_add, map_add, PiLp.add_apply]
  map_smul' a v := by
    ext c
    simp only [registerSlice_smul, map_smul, PiLp.smul_apply, RingHom.id_apply]

/-- Coordinate evaluation of `liftLocalOp j T v`. -/
public theorem liftLocalOp_apply_ofLp (j : Fin m)
    (T : EuclideanSpace ℂ (ι j) →ₗ[ℂ] EuclideanSpace ℂ (ι j)) (v : RegSpace ι) (c : ∀ i, ι i) :
    (liftLocalOp j T v).ofLp c = (T (registerSlice j c v)).ofLp (c j) := by rfl

/-- Action of `liftLocalOp j T` on a tensor-product state updates only factor `j`. -/
@[simp]
public theorem liftLocalOp_tensorState (j : Fin m)
    (T : EuclideanSpace ℂ (ι j) →ₗ[ℂ] EuclideanSpace ℂ (ι j))
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    liftLocalOp j T (tensorState ψ) = tensorState (Function.update ψ j (T (ψ j))) := by
  ext c
  simp only [liftLocalOp, LinearMap.coe_mk, AddHom.coe_mk, registerSlice_tensorState, map_smul,
    PiLp.smul_apply, smul_eq_mul, tensorState_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Extensionality for linear maps on `RegSpace ι` via their action on tensor-product states. -/
public theorem regSpace_linearMap_ext_tensorState [∀ i, Finite (ι i)]
    {A B : RegSpace ι →ₗ[ℂ] RegSpace ι}
    (h : ∀ ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i), A (tensorState ψ) = B (tensorState ψ)) :
    A = B := by
  classical
  let _ : ∀ i, Fintype (ι i) := fun i ↦ Fintype.ofFinite (ι i)
  refine LinearMap.ext fun v ↦ ?_
  rw [← Cslib.Quantum.sum_smul_ket v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, map_smul, ← tensorState_ket c, h]

/-- Lifting the identity operator gives the identity on `RegSpace ι`. -/
@[simp]
public theorem liftLocalOp_id (j : Fin m) :
    liftLocalOp (ι := ι) j LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  ext c
  simp only [liftLocalOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    registerSlice_apply, Function.update_eq_self]

/-- Lifting local operators on the same register is functorial. -/
public theorem liftLocalOp_comp (j : Fin m)
    (S T : EuclideanSpace ℂ (ι j) →ₗ[ℂ] EuclideanSpace ℂ (ι j)) :
    liftLocalOp j (S ∘ₗ T) = liftLocalOp j S ∘ₗ liftLocalOp j T := by
  refine LinearMap.ext fun v ↦ ?_
  ext c
  have hslice : registerSlice j c (liftLocalOp j T v) = T (registerSlice j c v) := by
    ext a
    simp only [registerSlice_apply, liftLocalOp, LinearMap.coe_mk, AddHom.coe_mk,
      Function.update_self]
    have hinner : registerSlice j (Function.update c j a) v = registerSlice j c v := by
      ext b
      simp only [registerSlice_apply, Function.update_idem]
    rw [hinner]
  simp only [liftLocalOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  exact congrArg (fun w : EuclideanSpace ℂ (ι j) ↦ (S w).ofLp (c j)) hslice.symm

/-- Local operators acting on distinct registers `i ≠ j` commute. -/
public theorem liftLocalOp_comm [∀ i, Finite (ι i)] {i j : Fin m} (hij : i ≠ j)
    (S : EuclideanSpace ℂ (ι i) →ₗ[ℂ] EuclideanSpace ℂ (ι i))
    (T : EuclideanSpace ℂ (ι j) →ₗ[ℂ] EuclideanSpace ℂ (ι j)) :
    liftLocalOp i S ∘ₗ liftLocalOp j T = liftLocalOp j T ∘ₗ liftLocalOp i S :=
  regSpace_linearMap_ext_tensorState fun ψ ↦ by
    simp only [LinearMap.comp_apply, liftLocalOp_tensorState,
      Function.update_of_ne hij, Function.update_of_ne hij.symm]
    rw [Function.update_comm hij]

/-- Lifting preserves Hilbert-space adjoints. -/
public theorem liftLocalOp_adjoint [∀ i, Fintype (ι i)] (j : Fin m)
    (T : EuclideanSpace ℂ (ι j) →ₗ[ℂ] EuclideanSpace ℂ (ι j)) :
    LinearMap.adjoint (liftLocalOp j T) = liftLocalOp j (LinearMap.adjoint T) := by
  classical
  refine ((LinearMap.eq_adjoint_iff (liftLocalOp j (LinearMap.adjoint T)) (liftLocalOp j T)).2
    fun u v ↦ ?_).symm
  rw [← Cslib.Quantum.sum_smul_ket u, ← Cslib.Quantum.sum_smul_ket v]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [← tensorState_ket a, ← tensorState_ket b, liftLocalOp_tensorState, liftLocalOp_tensorState,
    inner_tensorState, inner_tensorState]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self, LinearMap.adjoint_inner_left]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
      Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Lifting preserves inner products for adjoint pairs. -/
public theorem inner_liftLocalOp [∀ i, Fintype (ι i)] (j : Fin m)
    (T : EuclideanSpace ℂ (ι j) →ₗ[ℂ] EuclideanSpace ℂ (ι j)) (u v : RegSpace ι) :
    ⟪u, liftLocalOp j T v⟫_ℂ = ⟪liftLocalOp j (LinearMap.adjoint T) u, v⟫_ℂ := by
  rw [← liftLocalOp_adjoint, LinearMap.adjoint_inner_left]

/-- Lifts a local unitary `U : EuclideanSpace ℂ (ι j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι j)` to a unitary
on `RegSpace ι` acting strictly on register `j`. -/
public noncomputable def liftLocalIsometryEquiv [∀ i, Fintype (ι i)] (j : Fin m)
    (U : EuclideanSpace ℂ (ι j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι j)) :
    RegSpace ι ≃ₗᵢ[ℂ] RegSpace ι :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := liftLocalOp j U.toLinearMap
      norm_map' := fun v ↦ by
        have hadj : LinearMap.adjoint U.toLinearMap = U.symm.toLinearMap := by
          refine ((LinearMap.eq_adjoint_iff U.symm.toLinearMap U.toLinearMap).2 fun a b ↦ ?_).symm
          calc ⟪U.symm a, b⟫_ℂ = ⟪U (U.symm a), U b⟫_ℂ := (U.inner_map_map _ _).symm
            _ = ⟪a, U b⟫_ℂ := by rw [U.apply_symm_apply]
        have hsq : ((‖liftLocalOp j U.toLinearMap v‖ : ℂ) ^ 2) = ((‖v‖ : ℂ) ^ 2) := by
          calc ((‖liftLocalOp j U.toLinearMap v‖ : ℂ) ^ 2)
              = ⟪liftLocalOp j U.toLinearMap v, liftLocalOp j U.toLinearMap v⟫_ℂ :=
                  (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (liftLocalOp j U.toLinearMap v)).symm
            _ = ⟪liftLocalOp j (LinearMap.adjoint U.toLinearMap) (liftLocalOp j U.toLinearMap v),
                  v⟫_ℂ := inner_liftLocalOp j U.toLinearMap _ _
            _ = ⟪(liftLocalOp j U.symm.toLinearMap ∘ₗ liftLocalOp j U.toLinearMap) v, v⟫_ℂ := by
                  rw [hadj]; rfl
            _ = ⟪v, v⟫_ℂ := by
                  rw [← liftLocalOp_comp]
                  have h : U.symm.toLinearMap ∘ₗ U.toLinearMap = LinearMap.id :=
                    LinearMap.ext fun w ↦ U.symm_apply_apply w
                  rw [h, liftLocalOp_id, LinearMap.id_apply]
            _ = ((‖v‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
        have hsqR : ‖liftLocalOp j U.toLinearMap v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hsq
        have h1 := norm_nonneg (liftLocalOp j U.toLinearMap v)
        have h2 := norm_nonneg v
        nlinarith }
    (liftLocalOp j U.symm.toLinearMap)
    (by
      change liftLocalOp j U.toLinearMap ∘ₗ liftLocalOp j U.symm.toLinearMap = LinearMap.id
      rw [← liftLocalOp_comp]
      have h : U.toLinearMap ∘ₗ U.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ U.apply_symm_apply v
      rw [h, liftLocalOp_id])
    (by
      change liftLocalOp j U.symm.toLinearMap ∘ₗ liftLocalOp j U.toLinearMap = LinearMap.id
      rw [← liftLocalOp_comp]
      have h : U.symm.toLinearMap ∘ₗ U.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v ↦ U.symm_apply_apply v
      rw [h, liftLocalOp_id])

@[simp]
public theorem liftLocalIsometryEquiv_apply [∀ i, Fintype (ι i)] (j : Fin m)
    (U : EuclideanSpace ℂ (ι j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι j)) (v : RegSpace ι) :
    liftLocalIsometryEquiv j U v = liftLocalOp j U.toLinearMap v := by rfl

@[simp]
public theorem liftLocalIsometryEquiv_symm [∀ i, Fintype (ι i)] (j : Fin m)
    (U : EuclideanSpace ℂ (ι j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι j)) :
    (liftLocalIsometryEquiv j U).symm = liftLocalIsometryEquiv j U.symm := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  rfl

public theorem liftLocalIsometryEquiv_tensorState [∀ i, Fintype (ι i)] (j : Fin m)
    (U : EuclideanSpace ℂ (ι j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι j))
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    liftLocalIsometryEquiv j U (tensorState ψ) = tensorState (Function.update ψ j (U (ψ j))) :=
  liftLocalOp_tensorState j U.toLinearMap ψ

/-- Local unitaries acting on distinct registers commute. -/
public theorem liftLocalIsometryEquiv_comm [∀ i, Fintype (ι i)] {i j : Fin m} (hij : i ≠ j)
    (U : EuclideanSpace ℂ (ι i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι i))
    (V : EuclideanSpace ℂ (ι j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι j)) :
    liftLocalIsometryEquiv i U * liftLocalIsometryEquiv j V =
      liftLocalIsometryEquiv j V * liftLocalIsometryEquiv i U := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  exact LinearMap.congr_fun (liftLocalOp_comm hij U.toLinearMap V.toLinearMap) v

/-- Product state-preparation unitary `A = ⨂ i, A i` on `RegSpace ι` (`main.tex:207,211`). -/
public noncomputable def tensorUnitary [∀ i, Fintype (ι i)]
    (A : ∀ i : Fin m, EuclideanSpace ℂ (ι i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι i)) :
    RegSpace ι ≃ₗᵢ[ℂ] RegSpace ι :=
  (List.finRange m).foldr (fun i acc ↦ liftLocalIsometryEquiv i (A i) * acc)
    (LinearIsometryEquiv.refl ℂ (RegSpace ι))

private theorem foldr_liftLocal_tensorState [∀ i, Fintype (ι i)]
    (A : ∀ i : Fin m, EuclideanSpace ℂ (ι i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι i))
    (l : List (Fin m)) (hl : l.Nodup) (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    (l.foldr (fun i acc ↦ liftLocalIsometryEquiv i (A i) * acc)
      (LinearIsometryEquiv.refl ℂ (RegSpace ι))) (tensorState ψ) =
        tensorState (fun i ↦ if i ∈ l then A i (ψ i) else ψ i) := by
  induction l with
  | nil =>
      simp
  | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, linearIsometryEquiv_mul_apply, ih hl.2,
        liftLocalIsometryEquiv_tensorState]
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia
        simp [hl.1]
      · simp [hia]

/-- The product unitary `A = ⨂ i, A i` maps a product state `⨂ i, e₀ i` to `⨂ i, A i (e₀ i)`. -/
public theorem tensorUnitary_tensorState [∀ i, Fintype (ι i)]
    (A : ∀ i : Fin m, EuclideanSpace ℂ (ι i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι i))
    (e₀ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    tensorUnitary A (tensorState e₀) = tensorState (fun i ↦ A i (e₀ i)) := by
  rw [tensorUnitary, foldr_liftLocal_tensorState A (List.finRange m) (List.nodup_finRange m)]
  congr 1
  funext i
  simp [List.mem_finRange]

/-! ### Phase oracle, local diffusers, and recursive reflections -/

/-- Global phase oracle `S_x = I - 2 |x⟩⟨x|` flipping the sign of the target product state
`tensorState x` and acting as the identity on its orthogonal complement (`main.tex:88,211`). -/
public noncomputable def phaseOracle [∀ i, Fintype (ι i)]
    (x : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    RegSpace ι ≃ₗᵢ[ℂ] RegSpace ι :=
  (ℂ ∙ tensorState x)ᗮ.reflection

/-- `phaseOracle x` flips the sign of the target product state `tensorState x`. -/
@[simp]
public theorem phaseOracle_target [∀ i, Fintype (ι i)]
    (x : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    phaseOracle x (tensorState x) = -tensorState x :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg (tensorState x)

/-- `phaseOracle x` acts as the identity on every state orthogonal to `tensorState x`. -/
public theorem phaseOracle_of_ortho [∀ i, Fintype (ι i)]
    (x : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) {v : RegSpace ι}
    (hv : ⟪tensorState x, v⟫_ℂ = 0) :
    phaseOracle x v = v := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact hv

/-- Closed-form action of `phaseOracle x` on any state `v : RegSpace ι`. -/
public theorem phaseOracle_apply [∀ i, Fintype (ι i)]
    (x : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (v : RegSpace ι) :
    phaseOracle x v =
      v - ((2 : ℂ) * (⟪tensorState x, v⟫_ℂ / ((‖tensorState x‖ : ℂ) ^ 2))) • tensorState x := by
  rw [phaseOracle, Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply]
  change -((ℂ ∙ tensorState x).reflection v) = _
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, neg_sub]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, two_smul, two_mul, add_smul]

/-- `phaseOracle x` is an involution (`S_x² = I`). -/
@[simp]
public theorem phaseOracle_symm [∀ i, Fintype (ι i)]
    (x : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) :
    (phaseOracle x).symm = phaseOracle x :=
  Submodule.reflection_symm

/-- `phaseOracle x` acts identically to the standard sign-flip oracle on computational basis
states when `x i = ket (t i)`. -/
public theorem phaseOracle_ket [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (t c : ∀ i : Fin m, ι i) :
    phaseOracle (fun i ↦ Cslib.Quantum.ket (t i)) (Cslib.Quantum.ket c) =
      if c = t then -Cslib.Quantum.ket c else Cslib.Quantum.ket c := by
  by_cases h : c = t
  · subst h
    simp only [↓reduceIte]
    rw [← tensorState_ket c, phaseOracle_target]
  · simp only [h, ↓reduceIte]
    apply phaseOracle_of_ortho
    rw [tensorState_ket t]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Cslib.Quantum.ket_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hat : a = t
    · subst hat
      simp [Ne.symm h]
    · simp [hat]

/-- Local (partial) diffusion operator `S_{ψ_j}` reflecting about `ψ j` strictly on register `j`
and acting as the identity on all other registers (`main.tex:90,207`). -/
public noncomputable def localDiffuser [∀ i, Fintype (ι i)]
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (j : Fin m) :
    RegSpace ι ≃ₗᵢ[ℂ] RegSpace ι :=
  liftLocalIsometryEquiv j (ℂ ∙ ψ j).reflection

/-- Coordinate evaluation of `localDiffuser ψ j v`. -/
public theorem localDiffuser_apply_ofLp [∀ i, Fintype (ι i)]
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (j : Fin m)
    (v : RegSpace ι) (c : ∀ i : Fin m, ι i) :
    (localDiffuser ψ j v).ofLp c =
      ((ℂ ∙ ψ j).reflection (registerSlice j c v)).ofLp (c j) := by rfl

/-- `localDiffuser ψ j` is an involution (`S_{ψ_j}² = I`). -/
@[simp]
public theorem localDiffuser_symm [∀ i, Fintype (ι i)]
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (j : Fin m) :
    (localDiffuser ψ j).symm = localDiffuser ψ j := by
  simp [localDiffuser]

/-- Local diffusers on distinct registers commute. -/
public theorem localDiffuser_comm [∀ i, Fintype (ι i)]
    (ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) {i j : Fin m} (hij : i ≠ j) :
    localDiffuser ψ i * localDiffuser ψ j = localDiffuser ψ j * localDiffuser ψ i :=
  liftLocalIsometryEquiv_comm hij _ _

/-- When `ψ i = A i (e₀ i)` via a product state-preparation unitary `A = ⨂ i, A i`, the local
diffuser `S_{ψ_j}` conjugates the local reflection about `e₀ j` purely within register `j`
(`main.tex:207`). -/
public theorem localDiffuser_conj_product [∀ i, Fintype (ι i)]
    (A : ∀ i : Fin m, EuclideanSpace ℂ (ι i) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι i))
    (e₀ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (j : Fin m) :
    localDiffuser (fun i ↦ A i (e₀ i)) j =
      liftLocalIsometryEquiv j (A j) * localDiffuser e₀ j *
        liftLocalIsometryEquiv j (A j).symm := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  have hmap : (ℂ ∙ A j (e₀ j)) = (ℂ ∙ e₀ j).map (A j).toLinearEquiv.toLinearMap := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hrefl : (ℂ ∙ A j (e₀ j)).reflection =
      ((A j).symm.trans (ℂ ∙ e₀ j).reflection).trans (A j) := by
    rw [reflection_congr hmap, Submodule.reflection_map]
    refine LinearIsometryEquiv.ext fun w ↦ ?_
    rfl
  have hcomp : liftLocalOp j (ℂ ∙ A j (e₀ j)).reflection.toLinearMap =
      liftLocalOp j (A j).toLinearMap ∘ₗ liftLocalOp j (ℂ ∙ e₀ j).reflection.toLinearMap ∘ₗ
        liftLocalOp j (A j).symm.toLinearMap := by
    rw [← liftLocalOp_comp, ← liftLocalOp_comp]
    congr 1
    refine LinearMap.ext fun w ↦ ?_
    simpa [LinearIsometryEquiv.trans_apply] using congrArg (fun f ↦ f w) hrefl
  simpa [localDiffuser, linearIsometryEquiv_mul_apply] using LinearMap.congr_fun hcomp v

/-- Recursive reflection operator `W_k` (`k < m`) built strictly from the global phase oracle
`S_x` and local diffusers `S_{ψ_0}, …, S_{ψ_{k-1}}` with intermediate amplification counts
`ts : Fin m → ℕ` (`main.tex:79,94,187,189`).

- `W_0 = S_x`
- `W_{k+1} = (W_k S_{ψ_k})^{t_k} S_{ψ_k} (S_{ψ_k} W_k)^{t_k}`
  (which simplifies to `W_k S_{ψ_k} W_k` for fixed intermediate amplification `t_k = 1`). -/
public noncomputable def recursiveReflection [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ) :
    (k : ℕ) → k < m → RegSpace ι ≃ₗᵢ[ℂ] RegSpace ι
  | 0, _ => phaseOracle x
  | k + 1, hk =>
      let hk' : k < m := Nat.lt_of_succ_lt hk
      let W := recursiveReflection x ψ ts k hk'
      let S := localDiffuser ψ ⟨k, hk'⟩
      let U := (W * S) ^ (ts ⟨k, hk'⟩)
      U * S * U.symm

/-- Every recursive operator `W_k` is itself a unitary reflection (involution) (`main.tex:189`). -/
public theorem recursiveReflection_symm [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k < m),
      (recursiveReflection x ψ ts k hk).symm = recursiveReflection x ψ ts k hk
  | 0, _ => phaseOracle_symm x
  | k + 1, hk => by
      simp only [recursiveReflection]
      rw [linearIsometryEquiv_symm_mul, linearIsometryEquiv_symm_mul, localDiffuser_symm,
        LinearIsometryEquiv.symm_symm, mul_assoc]

/-- Every recursive operator `W_k` satisfies `W_k * W_k = 1`. -/
public theorem recursiveReflection_mul_self [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ) (k : ℕ) (hk : k < m) :
    recursiveReflection x ψ ts k hk * recursiveReflection x ψ ts k hk = 1 := by
  conv_lhs => arg 1; rw [← recursiveReflection_symm x ψ ts k hk]
  exact linearIsometryEquiv_symm_mul_self (recursiveReflection x ψ ts k hk)

/-- For `t_k = 1` (fixed intermediate amplification, `main.tex:189`), the recursion simplifies to
`W_{k+1} = W_k * S_{ψ_k} * W_k`. -/
public theorem recursiveReflection_succ_one [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ)
    (k : ℕ) (hk : k + 1 < m) (ht : ts ⟨k, Nat.lt_of_succ_lt hk⟩ = 1) :
    recursiveReflection x ψ ts (k + 1) hk =
      recursiveReflection x ψ ts k (Nat.lt_of_succ_lt hk) *
        localDiffuser ψ ⟨k, Nat.lt_of_succ_lt hk⟩ *
        recursiveReflection x ψ ts k (Nat.lt_of_succ_lt hk) := by
  have hk' := Nat.lt_of_succ_lt hk
  let W := recursiveReflection x ψ ts k hk'
  let S := localDiffuser ψ ⟨k, hk'⟩
  have hS : S * S = 1 := by
    have hSsymm : S.symm = S := localDiffuser_symm ψ ⟨k, hk'⟩
    conv_lhs => arg 1; rw [← hSsymm]
    exact linearIsometryEquiv_symm_mul_self S
  change (W * S) ^ (ts ⟨k, hk'⟩) * S * ((W * S) ^ (ts ⟨k, hk'⟩)).symm = W * S * W
  rw [ht, pow_one, linearIsometryEquiv_symm_mul,
    show W.symm = W from recursiveReflection_symm x ψ ts k hk',
    show S.symm = S from localDiffuser_symm ψ ⟨k, hk'⟩]
  calc W * S * S * (S * W)
      = W * (S * S) * S * W := by simp [mul_assoc]
    _ = W * S * W := by rw [hS, mul_one]

/-- Base equation `recursiveReflection x ψ ts 0 hk = phaseOracle x`. -/
@[simp]
public theorem recursiveReflection_zero [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ) (hk : 0 < m) :
    recursiveReflection x ψ ts 0 hk = phaseOracle x := by rfl

/-- Step equation for `recursiveReflection`. -/
public theorem recursiveReflection_succ [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ) (k : ℕ) (hk : k + 1 < m) :
    let hk' : k < m := Nat.lt_of_succ_lt hk
    let W := recursiveReflection x ψ ts k hk'
    let S := localDiffuser ψ ⟨k, hk'⟩
    let U := (W * S) ^ (ts ⟨k, hk'⟩)
    recursiveReflection x ψ ts (k + 1) hk = U * S * U.symm := by rfl

/-- Stage search iterate `G_k = S_{ψ_k} ∘ W_k` amplifying the target component on register `k`. -/
public noncomputable def stageIterate [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ)
    (k : ℕ) (hk : k < m) : RegSpace ι ≃ₗᵢ[ℂ] RegSpace ι :=
  localDiffuser ψ ⟨k, hk⟩ * recursiveReflection x ψ ts k hk

/-- Factorization of `stageIterate`. -/
public theorem stageIterate_eq [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (ts : Fin m → ℕ) (k : ℕ) (hk : k < m) :
    stageIterate x ψ ts k hk = localDiffuser ψ ⟨k, hk⟩ * recursiveReflection x ψ ts k hk := by rfl

/-! ### Measurement probabilities on a single register -/

/-- Probability of projecting state `Φ` onto the 1D span `ℂ ∙ u` on register `j`. -/
public noncomputable def regTargetProb [∀ i, Fintype (ι i)] (j : Fin m)
    (u : EuclideanSpace ℂ (ι j)) (Φ : RegSpace ι) : ℝ :=
  ‖liftLocalOp j (ℂ ∙ u).starProjection.toLinearMap Φ‖ ^ 2

/-- When `u = Cslib.Quantum.ket a` is a computational basis state on register `j`,
`regTargetProb j (ket a) Φ` equals `Cslib.Quantum.measureProb Φ {c | c j = a}`. -/
public theorem regTargetProb_ket [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (j : Fin m) (a : ι j) (Φ : RegSpace ι) :
    regTargetProb j (Cslib.Quantum.ket a) Φ =
      Cslib.Quantum.measureProb Φ (Finset.univ.filter fun c : ∀ i, ι i ↦ c j = a) := by
  have hproj : ∀ v : EuclideanSpace ℂ (ι j),
      ((ℂ ∙ Cslib.Quantum.ket a).starProjection v) = v.ofLp a • Cslib.Quantum.ket a := by
    intro v
    rw [Submodule.starProjection_singleton]
    have hnorm : ‖Cslib.Quantum.ket a‖ = 1 := Cslib.Quantum.norm_ket a
    have hinner : ⟪Cslib.Quantum.ket a, v⟫_ℂ = v.ofLp a := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Cslib.Quantum.ket_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hnorm, hinner]
    simp
  have hlift : ∀ c : ∀ i, ι i,
      (liftLocalOp j (ℂ ∙ Cslib.Quantum.ket a).starProjection.toLinearMap Φ).ofLp c =
        if c j = a then Φ.ofLp c else 0 := by
    intro c
    simp only [liftLocalOp, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe, hproj,
      PiLp.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply, registerSlice_apply]
    by_cases h : c j = a
    · simp only [h, ↓reduceIte, mul_one]
      have hupd : Function.update c j a = c := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [h]
        · exact Function.update_of_ne hij _ _
      rw [hupd]
    · simp [h]
  rw [regTargetProb, EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb]
  simp only [hlift, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : c j = a <;> simp [h]

/-! ### Scalar angle recursion, closed-form stage probability, and oracle complexity -/

/-- Recursively defined rotation angle `γ_k` (`k < m`) governed by local overlap angles
`θ : Fin m → ℝ` and intermediate iteration counts `ts : Fin m → ℕ` (`main.tex:79,94,189,197`). -/
public noncomputable def recursiveAngle (θ : Fin m → ℝ) (ts : Fin m → ℕ) :
    (k : ℕ) → k < m → ℝ
  | 0, hk => θ ⟨0, hk⟩
  | k + 1, hk =>
      let hk' : k < m := Nat.lt_of_succ_lt hk
      (1 / 2 : ℝ) *
        Real.arcsin
          (|Real.sin (2 * (ts ⟨k, hk'⟩ : ℝ) * recursiveAngle θ ts k hk')| *
            Real.sin (2 * θ ⟨k + 1, hk⟩))

/-- Base equation `γ_0 = θ_0` for `recursiveAngle`. -/
@[simp]
public theorem recursiveAngle_zero (θ : Fin m → ℝ) (ts : Fin m → ℕ) (hk : 0 < m) :
    recursiveAngle θ ts 0 hk = θ ⟨0, hk⟩ := by rfl

/-- Step equation for `recursiveAngle`. -/
public theorem recursiveAngle_succ (θ : Fin m → ℝ) (ts : Fin m → ℕ) (k : ℕ) (hk : k + 1 < m) :
    recursiveAngle θ ts (k + 1) hk =
      (1 / 2 : ℝ) *
        Real.arcsin
          (|Real.sin (2 * (ts ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) *
              recursiveAngle θ ts k (Nat.lt_of_succ_lt hk))| *
            Real.sin (2 * θ ⟨k + 1, hk⟩)) := by rfl

/-- Closed-form stage success probability formula depending solely on `(γ, θ, t)`
(`main.tex:123,127,205`). -/
public noncomputable def stageProbFormula (γ θ : ℝ) (t : ℕ) : ℝ :=
  (1 - (Real.cos (2 * θ) / Real.cos (2 * γ)) * Real.cos (2 * (2 * (t : ℝ) + 1) * γ)) / 2

/-- Definitional expansion of `stageProbFormula`. -/
public theorem stageProbFormula_eq (γ θ : ℝ) (t : ℕ) :
    stageProbFormula γ θ t =
      (1 - (Real.cos (2 * θ) / Real.cos (2 * γ)) * Real.cos (2 * (2 * (t : ℝ) + 1) * γ)) / 2 := by
  rfl

/-- For `γ = θ` (a single register `m = 1`), `stageProbFormula` reduces to standard amplitude
amplification `sin²((2t + 1) θ)`. -/
public theorem stageProbFormula_self {θ : ℝ} (hcos : Real.cos (2 * θ) ≠ 0) (t : ℕ) :
    stageProbFormula θ θ t = Real.sin ((2 * (t : ℝ) + 1) * θ) ^ 2 := by
  rw [stageProbFormula, div_self hcos, one_mul, Real.sin_sq_eq_half_sub]
  ring_nf

/-- Number of global phase oracle calls inside a single application of `W_k`:
`oracleCalls ts 0 = 1` and `oracleCalls ts (k + 1) = (2 * ts k) * oracleCalls ts k`. -/
public def oracleCalls (ts : Fin m → ℕ) : (k : ℕ) → k < m → ℕ
  | 0, _ => 1
  | k + 1, hk =>
      let hk' : k < m := Nat.lt_of_succ_lt hk
      2 * ts ⟨k, hk'⟩ * oracleCalls ts k hk'

@[simp]
public theorem oracleCalls_zero (ts : Fin m → ℕ) (hk : 0 < m) :
    oracleCalls ts 0 hk = 1 := by rfl

public theorem oracleCalls_succ (ts : Fin m → ℕ) (k : ℕ) (hk : k + 1 < m) :
    oracleCalls ts (k + 1) hk =
      2 * ts ⟨k, Nat.lt_of_succ_lt hk⟩ * oracleCalls ts k (Nat.lt_of_succ_lt hk) := by rfl

/-- For fixed intermediate amplification `ts = fun _ ↦ 1`, one application of `W_k` uses exactly
`2 ^ k` oracle calls. -/
public theorem oracleCalls_ones (k : ℕ) (hk : k < m) :
    oracleCalls (fun _ : Fin m ↦ 1) k hk = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [oracleCalls, mul_one, ih (Nat.lt_of_succ_lt hk)]
      ring

/-- Total number of oracle calls across all `m` sequential stages with per-stage outer iteration
counts `tStage : Fin m → ℕ` and intermediate counts `ts : Fin m → ℕ`. -/
public def totalOracleCalls (ts tStage : Fin m → ℕ) : ℕ :=
  ∑ k : Fin m, tStage k * oracleCalls ts k.1 k.2

/-- Definitional sum expansion of `totalOracleCalls`. -/
public theorem totalOracleCalls_eq (ts tStage : Fin m → ℕ) :
    totalOracleCalls ts tStage = ∑ k : Fin m, tStage k * oracleCalls ts k.1 k.2 := by rfl

/-! ### Local 2D target/initial planes and the `2 ^ m`-dimensional invariant subspace -/

/-- Local overlap angle `θ i = arcsin ‖⟪x i, ψ i⟫_ℂ‖` on register `i`. -/
public noncomputable def localAngle [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (i : Fin m) : ℝ :=
  Real.arcsin ‖⟪x i, ψ i⟫_ℂ‖

/-- Evaluation of `localAngle`. -/
public theorem localAngle_eq [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (i : Fin m) :
    localAngle x ψ i = Real.arcsin ‖⟪x i, ψ i⟫_ℂ‖ := by rfl

/-- Phase-aligned target unit vector `u i = (⟪x i, ψ i⟫ / ‖⟪x i, ψ i⟫‖) • x i` on register `i`,
spanning the same 1D subspace `ℂ ∙ x i` with real inner product `⟪u i, ψ i⟫ = sin θ_i`. -/
public noncomputable def alignedTarget [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (i : Fin m) : EuclideanSpace ℂ (ι i) :=
  (⟪x i, ψ i⟫_ℂ / (‖⟪x i, ψ i⟫_ℂ‖ : ℂ)) • x i

/-- Unit vector orthogonal to `alignedTarget x ψ i` completing the 2D local plane
`span {x i, ψ i}` on register `i`. -/
public noncomputable def orthoTarget [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) (i : Fin m) : EuclideanSpace ℂ (ι i) :=
  ((Real.cos (localAngle x ψ i))⁻¹ : ℂ) •
    (ψ i - (Real.sin (localAngle x ψ i) : ℂ) • alignedTarget x ψ i)

/-- Standard non-degeneracy hypotheses on the local register target and prepared states: unit
norms and strict interior overlap `0 < ‖⟪x i, ψ i⟫‖ < 1` on every register `i`. -/
public structure RegisterSetup [∀ i, Fintype (ι i)]
    (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)) : Prop where
  /-- Each local target state `x i` is normalized. -/
  norm_x : ∀ i, ‖x i‖ = 1
  /-- Each local prepared state `ψ i` is normalized. -/
  norm_psi : ∀ i, ‖ψ i‖ = 1
  /-- Nonzero local overlap on every register. -/
  overlap_pos : ∀ i, 0 < ‖⟪x i, ψ i⟫_ℂ‖
  /-- Non-trivial (strictly less than `1`) local overlap on every register. -/
  overlap_lt_one : ∀ i, ‖⟪x i, ψ i⟫_ℂ‖ < 1

section SetupAPI

variable [∀ i, Fintype (ι i)] {x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i)}

/-- `sin (localAngle x ψ i) = ‖⟪x i, ψ i⟫‖`. -/
public theorem sin_localAngle (h : RegisterSetup x ψ) (i : Fin m) :
    Real.sin (localAngle x ψ i) = ‖⟪x i, ψ i⟫_ℂ‖ := by
  rw [localAngle, Real.sin_arcsin]
  · linarith [h.overlap_pos i]
  · exact le_of_lt (h.overlap_lt_one i)

/-- `localAngle x ψ i ∈ (0, π / 2)`. -/
public theorem localAngle_mem_Ioo (h : RegisterSetup x ψ) (i : Fin m) :
    localAngle x ψ i ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · rw [localAngle, Real.arcsin_pos]
    exact h.overlap_pos i
  · rw [localAngle, ← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith [h.overlap_pos i]) (h.overlap_lt_one i) le_rfl

/-- `0 < cos (localAngle x ψ i)`. -/
public theorem cos_localAngle_pos (h : RegisterSetup x ψ) (i : Fin m) :
    0 < Real.cos (localAngle x ψ i) := by
  have hmem := localAngle_mem_Ioo h i
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩

/-- `alignedTarget x ψ i` is a unit vector. -/
public theorem norm_alignedTarget (h : RegisterSetup x ψ) (i : Fin m) :
    ‖alignedTarget x ψ i‖ = 1 := by
  rw [alignedTarget, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (ne_of_gt (h.overlap_pos i)), one_mul, h.norm_x i]

/-- `alignedTarget x ψ i` spans the same 1D subspace as `x i`. -/
public theorem span_alignedTarget (h : RegisterSetup x ψ) (i : Fin m) :
    (ℂ ∙ alignedTarget x ψ i) = (ℂ ∙ x i) := by
  have hα : ⟪x i, ψ i⟫_ℂ / (‖⟪x i, ψ i⟫_ℂ‖ : ℂ) ≠ 0 := by
    apply div_ne_zero
    · exact norm_ne_zero_iff.mp (ne_of_gt (h.overlap_pos i))
    · exact_mod_cast (ne_of_gt (h.overlap_pos i))
  exact Submodule.span_singleton_smul_eq hα.isUnit (x i)

/-- `⟪alignedTarget x ψ i, ψ i⟫_ℂ = sin (localAngle x ψ i)`. -/
public theorem inner_alignedTarget_psi (h : RegisterSetup x ψ) (i : Fin m) :
    ⟪alignedTarget x ψ i, ψ i⟫_ℂ = (Real.sin (localAngle x ψ i) : ℂ) := by
  rw [alignedTarget, inner_smul_left, starRingEnd_apply, star_div₀, Complex.star_def,
    Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul, mul_div_cancel_right₀]
  · exact_mod_cast (sin_localAngle h i).symm
  · exact_mod_cast (ne_of_gt (h.overlap_pos i))

/-- `alignedTarget x ψ i` and `orthoTarget x ψ i` are orthogonal. -/
public theorem inner_alignedTarget_orthoTarget (h : RegisterSetup x ψ) (i : Fin m) :
    ⟪alignedTarget x ψ i, orthoTarget x ψ i⟫_ℂ = 0 := by
  rw [orthoTarget, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_alignedTarget_psi h i, inner_self_eq_norm_sq_to_K, norm_alignedTarget h i]
  simp

/-- `orthoTarget x ψ i` is a unit vector. -/
public theorem norm_orthoTarget (h : RegisterSetup x ψ) (i : Fin m) :
    ‖orthoTarget x ψ i‖ = 1 := by
  have hcos := cos_localAngle_pos h i
  let w := ψ i - (Real.sin (localAngle x ψ i) : ℂ) • alignedTarget x ψ i
  have hsq : ((‖w‖ : ℂ) ^ 2) = ((Real.cos (localAngle x ψ i) : ℂ) ^ 2) := by
    calc ((‖w‖ : ℂ) ^ 2)
        = ⟪w, w⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
      _ = ((Real.cos (localAngle x ψ i) : ℂ) ^ 2) := by
          dsimp only [w]
          rw [inner_sub_left, inner_sub_right, inner_sub_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), h.norm_psi i,
            norm_alignedTarget h i, inner_alignedTarget_psi h i]
          have hconj : ⟪ψ i, alignedTarget x ψ i⟫_ℂ = (Real.sin (localAngle x ψ i) : ℂ) := by
            rw [← inner_conj_symm, inner_alignedTarget_psi h i, Complex.conj_ofReal]
          rw [hconj, Complex.conj_ofReal]
          simp only [map_one, one_pow, mul_one]
          have hsc : (Real.sin (localAngle x ψ i) : ℂ) ^ 2 +
              (Real.cos (localAngle x ψ i) : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.sin_sq_add_cos_sq (localAngle x ψ i)
          linear_combination -hsc
  have hsqR : ‖w‖ ^ 2 = Real.cos (localAngle x ψ i) ^ 2 := by exact_mod_cast hsq
  have hnorm : ‖w‖ = Real.cos (localAngle x ψ i) := by
    have h1 := norm_nonneg w
    nlinarith
  rw [orthoTarget, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcos.le]
  change (Real.cos (localAngle x ψ i))⁻¹ * ‖w‖ = 1
  rw [hnorm, inv_mul_cancel₀ hcos.ne']

/-- Decomposition `ψ i = sin θ_i • u_i + cos θ_i • u_i^⊥`. -/
public theorem psi_eq_sin_aligned_add_cos_ortho (h : RegisterSetup x ψ) (i : Fin m) :
    ψ i = (Real.sin (localAngle x ψ i) : ℂ) • alignedTarget x ψ i +
      (Real.cos (localAngle x ψ i) : ℂ) • orthoTarget x ψ i := by
  have hcos : (Real.cos (localAngle x ψ i) : ℂ) ≠ 0 := by
    exact_mod_cast (cos_localAngle_pos h i).ne'
  rw [orthoTarget, smul_smul, mul_inv_cancel₀ hcos, one_smul, add_sub_cancel]

/-- Basis vector of the `2 ^ m`-dimensional invariant subspace indexed by `b : Fin m → Bool`,
where `b i = true` selects `alignedTarget x ψ i` and `b i = false` selects `orthoTarget x ψ i`. -/
public noncomputable def invBasisVec (x ψ : ∀ i : Fin m, EuclideanSpace ℂ (ι i))
    (b : Fin m → Bool) : RegSpace ι :=
  tensorState fun i ↦ if b i then alignedTarget x ψ i else orthoTarget x ψ i

/-- The vectors `invBasisVec x ψ b` (`b : Fin m → Bool`) are orthonormal in `RegSpace ι`. -/
public theorem orthonormal_invBasisVec (h : RegisterSetup x ψ) :
    Orthonormal ℂ (invBasisVec x ψ) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [invBasisVec, invBasisVec, inner_tensorState]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases ha : a i
    · simp [inner_self_eq_norm_sq_to_K, norm_orthoTarget h i]
    · simp [inner_self_eq_norm_sq_to_K, norm_alignedTarget h i]
  · simp only [hab, ↓reduceIte]
    have hex : ∃ i, a i ≠ b i := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases ha : a i <;> cases hb : b i
    · exact absurd (ha.trans hb.symm) hi
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← inner_conj_symm, inner_alignedTarget_orthoTarget h i, map_zero]
    · simp only [↓reduceIte, Bool.false_eq_true]
      exact inner_alignedTarget_orthoTarget h i
    · exact absurd (ha.trans hb.symm) hi

/-- Isometric embedding of the reduced `2 ^ m`-dimensional qubit space
`EuclideanSpace ℂ (Fin m → Bool)` onto the invariant tensor-product subspace
`span {invBasisVec x ψ b}` of `RegSpace ι`. -/
public noncomputable def reducedEmbed (h : RegisterSetup x ψ) :
    EuclideanSpace ℂ (Fin m → Bool) →ₗᵢ[ℂ] RegSpace ι :=
  LinearIsometry.mk
    { toFun := fun v ↦ ∑ b : Fin m → Bool, v.ofLp b • invBasisVec x ψ b
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    (by
      intro v
      let S : RegSpace ι := ∑ b : Fin m → Bool, v.ofLp b • invBasisVec x ψ b
      change ‖S‖ = ‖v‖
      have horth := orthonormal_invBasisVec h
      have hsq : ((‖S‖ : ℂ) ^ 2) = ((‖v‖ : ℂ) ^ 2) := by
        calc ((‖S‖ : ℂ) ^ 2)
            = ⟪S, S⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) S).symm
          _ = ⟪v, v⟫_ℂ := by
              dsimp only [S]
              rw [sum_inner]
              simp only [inner_sum, inner_smul_left, inner_smul_right]
              have hinner : ∀ a b : Fin m → Bool,
                  ⟪invBasisVec x ψ a, invBasisVec x ψ b⟫_ℂ = if a = b then 1 else 0 :=
                orthonormal_iff_ite.mp horth
              simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte]
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp only [Pi.star_apply, Complex.star_def]
          _ = ((‖v‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
      have hsqR : ‖S‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hsq
      have h1 := norm_nonneg S
      have h2 := norm_nonneg v
      nlinarith)

/-- The `2 ^ m`-dimensional invariant subspace `V = ⨂ i, span {x i, ψ i} ≤ RegSpace ι`. -/
public noncomputable def invariantSubspace (h : RegisterSetup x ψ) : Submodule ℂ (RegSpace ι) :=
  (reducedEmbed h).toLinearMap.range

/-- The canonical unitary equivalence `EuclideanSpace ℂ (Fin m → Bool) ≃ₗᵢ[ℂ] invariantSubspace h`
induced by `reducedEmbed h`. -/
public noncomputable def reducedEmbedEquiv (h : RegisterSetup x ψ) :
    EuclideanSpace ℂ (Fin m → Bool) ≃ₗᵢ[ℂ] invariantSubspace h :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (reducedEmbed h).toLinearMap.rangeRestrict
      norm_map' := fun v ↦ (reducedEmbed h).norm_map v }
    (LinearMap.surjective_rangeRestrict _)

/-- Coercion of `reducedEmbedEquiv h w` back into `RegSpace ι` is `reducedEmbed h w`. -/
@[simp]
public theorem coe_reducedEmbedEquiv (h : RegisterSetup x ψ)
    (w : EuclideanSpace ℂ (Fin m → Bool)) :
    ((reducedEmbedEquiv h w : invariantSubspace h) : RegSpace ι) = reducedEmbed h w := by rfl

/-- Applying `reducedEmbed h` to `(reducedEmbedEquiv h).symm v` recovers `(v : RegSpace ι)`. -/
@[simp]
public theorem reducedEmbed_reducedEmbedEquiv_symm (h : RegisterSetup x ψ)
    (v : invariantSubspace h) :
    reducedEmbed h ((reducedEmbedEquiv h).symm v) = (v : RegSpace ι) := by
  have h1 := congrArg Subtype.val ((reducedEmbedEquiv h).apply_symm_apply v)
  simpa only [coe_reducedEmbedEquiv] using h1

/-- `reducedEmbed h` maps the basis vector `ket b` to `invBasisVec x ψ b`. -/
@[simp]
public theorem reducedEmbed_ket (h : RegisterSetup x ψ) (b : Fin m → Bool) :
    reducedEmbed h (Cslib.Quantum.ket b) = invBasisVec x ψ b := by
  simp only [reducedEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [hab]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- The invariant subspace has dimension `2 ^ m` (`main.tex:187`). -/
public theorem finrank_invariantSubspace (h : RegisterSetup x ψ) :
    Module.finrank ℂ (invariantSubspace h) = 2 ^ m := by
  rw [invariantSubspace, LinearMap.finrank_range_of_inj (reducedEmbed h).injective,
    finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### Reduced operators on `EuclideanSpace ℂ (Fin m → Bool)` -/

/-- Reduced initial product state `⨂ i, (sin θ_i |true⟩ + cos θ_i |false⟩)` in
`EuclideanSpace ℂ (Fin m → Bool)`. -/
public noncomputable def reducedInitState (θ : Fin m → ℝ) : EuclideanSpace ℂ (Fin m → Bool) :=
  WithLp.toLp 2 fun b ↦ ∏ i : Fin m, if b i then (Real.sin (θ i) : ℂ) else (Real.cos (θ i) : ℂ)

/-- `reducedEmbed h` maps `reducedInitState (localAngle x ψ)` to `tensorState ψ`. -/
public theorem reducedEmbed_initState (h : RegisterSetup x ψ) :
    reducedEmbed h (reducedInitState (localAngle x ψ)) = tensorState ψ := by
  ext c
  simp only [reducedEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    reducedInitState, invBasisVec, tensorState_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ b : Fin m → Bool,
      ((∏ i : Fin m, if b i = true then (Real.sin (localAngle x ψ i) : ℂ)
          else (Real.cos (localAngle x ψ i) : ℂ)) •
        tensorState (fun i ↦ if b i = true then alignedTarget x ψ i
          else orthoTarget x ψ i)).ofLp c =
      ∏ i : Fin m,
        (if b i = true then (Real.sin (localAngle x ψ i) : ℂ)
          else (Real.cos (localAngle x ψ i) : ℂ)) *
        (if b i = true then (alignedTarget x ψ i).ofLp (c i)
          else (orthoTarget x ψ i).ofLp (c i)) := by
    intro b
    simp only [PiLp.smul_apply, smul_eq_mul, tensorState_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases b i <;> rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (i : Fin m) (d : Bool) ↦
      (if d = true then (Real.sin (localAngle x ψ i) : ℂ)
        else (Real.cos (localAngle x ψ i) : ℂ)) *
      (if d = true then (alignedTarget x ψ i).ofLp (c i)
        else (orthoTarget x ψ i).ofLp (c i)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, psi_eq_sin_aligned_add_cos_ortho h i]
  simp

/-- Reduced global phase oracle on `EuclideanSpace ℂ (Fin m → Bool)`, flipping the sign of the
all-`true` basis vector `ket (fun _ ↦ true)`. -/
public noncomputable def reducedOracle (m : ℕ) :
    EuclideanSpace ℂ (Fin m → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m → Bool) :=
  (ℂ ∙ Cslib.Quantum.ket (fun _ : Fin m ↦ true))ᗮ.reflection

/-- `reducedEmbed h` intertwines `phaseOracle x` and `reducedOracle m`. -/
public theorem phaseOracle_reducedEmbed (h : RegisterSetup x ψ)
    (v : EuclideanSpace ℂ (Fin m → Bool)) :
    phaseOracle x (reducedEmbed h v) = reducedEmbed h (reducedOracle m v) := by
  have hspan : (ℂ ∙ tensorState x) = (ℂ ∙ invBasisVec x ψ (fun _ ↦ true)) := by
    have hprod : tensorState (alignedTarget x ψ) =
        (∏ i : Fin m, ⟪x i, ψ i⟫_ℂ / (‖⟪x i, ψ i⟫_ℂ‖ : ℂ)) • tensorState x := by
      ext c
      simp only [tensorState_apply, alignedTarget, PiLp.smul_apply, smul_eq_mul,
        Finset.prod_mul_distrib]
    have hunit : (∏ i : Fin m, ⟪x i, ψ i⟫_ℂ / (‖⟪x i, ψ i⟫_ℂ‖ : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ ↦ div_ne_zero ?_ ?_
      · exact norm_ne_zero_iff.mp (ne_of_gt (h.overlap_pos i))
      · exact_mod_cast (ne_of_gt (h.overlap_pos i))
    have hinv : invBasisVec x ψ (fun _ ↦ true) = tensorState (alignedTarget x ψ) := by
      simp [invBasisVec]
    rw [hinv, hprod]
    exact (Submodule.span_singleton_smul_eq hunit.isUnit (tensorState x)).symm
  have hrefl : phaseOracle x = (ℂ ∙ invBasisVec x ψ (fun _ ↦ true))ᗮ.reflection :=
    reflection_congr (congrArg Submodule.orthogonal hspan)
  rw [← Cslib.Quantum.sum_smul_ket v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [reducedEmbed_ket]
  by_cases hb : b = fun _ ↦ true
  · subst hb
    have h1 : reducedOracle m (Cslib.Quantum.ket (fun _ : Fin m ↦ true)) =
        -Cslib.Quantum.ket (fun _ : Fin m ↦ true) :=
      Submodule.reflection_orthogonalComplement_singleton_eq_neg _
    rw [h1, map_neg, reducedEmbed_ket, hrefl]
    exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  · have h1 : reducedOracle m (Cslib.Quantum.ket b) = Cslib.Quantum.ket b := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Cslib.Quantum.ket_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : a = fun _ ↦ true
      · subst ha; simp [Ne.symm hb]
      · simp [ha]
    rw [h1, reducedEmbed_ket, hrefl]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (orthonormal_iff_ite.mp (orthonormal_invBasisVec h) b _).trans (by simp [hb])

/-- Local 1-qubit state `sin α |true⟩ + cos α |false⟩` in `EuclideanSpace ℂ Bool`. -/
public noncomputable def qubitState (α : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ if b then (Real.sin α : ℂ) else (Real.cos α : ℂ)

/-- `qubitState α` is a unit vector for all `α : ℝ`. -/
public theorem norm_qubitState (α : ℝ) : ‖qubitState α‖ = 1 := by
  have hsq : ‖qubitState α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [qubitState, ↓reduceIte, Bool.false_eq_true, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    exact Real.sin_sq_add_cos_sq α
  have h1 := norm_nonneg (qubitState α)
  nlinarith

/-- Reduced local diffuser on coordinate `j` of `EuclideanSpace ℂ (Fin m → Bool)`. -/
public noncomputable def reducedLocalDiffuser (θ : Fin m → ℝ) (j : Fin m) :
    EuclideanSpace ℂ (Fin m → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m → Bool) :=
  localDiffuser (fun i ↦ qubitState (θ i)) j

/-- `reducedEmbed h` intertwines `localDiffuser ψ j` and
`reducedLocalDiffuser (localAngle x ψ) j`. -/
public theorem localDiffuser_reducedEmbed (h : RegisterSetup x ψ) (j : Fin m)
    (v : EuclideanSpace ℂ (Fin m → Bool)) :
    localDiffuser ψ j (reducedEmbed h v) =
      reducedEmbed h (reducedLocalDiffuser (localAngle x ψ) j v) := by
  let θ := localAngle x ψ
  have h2d : ∀ b : Bool,
      (ℂ ∙ ψ j).reflection (if b then alignedTarget x ψ j else orthoTarget x ψ j) =
        ((ℂ ∙ qubitState (θ j)).reflection (Cslib.Quantum.ket b)).ofLp true • alignedTarget x ψ j +
        ((ℂ ∙ qubitState (θ j)).reflection (Cslib.Quantum.ket b)).ofLp false •
          orthoTarget x ψ j := by
    intro b
    rw [Submodule.reflection_singleton_apply, Submodule.reflection_singleton_apply,
      h.norm_psi j, norm_qubitState (θ j)]
    have hinner : ⟪ψ j, if b then alignedTarget x ψ j else orthoTarget x ψ j⟫_ℂ =
        ⟪qubitState (θ j), Cslib.Quantum.ket b⟫_ℂ := by
      have hψ := psi_eq_sin_aligned_add_cos_ortho h j
      have hket : ⟪qubitState (θ j), Cslib.Quantum.ket b⟫_ℂ =
          if b then (Real.sin (θ j) : ℂ) else (Real.cos (θ j) : ℂ) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Cslib.Quantum.ket_apply, qubitState, Fintype.sum_bool]
        cases b
        · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul,
            zero_add, Complex.star_def, Complex.conj_ofReal]
        · simp only [↓reduceIte, Bool.false_eq_true, one_mul, zero_mul, add_zero,
            Complex.star_def, Complex.conj_ofReal]
      rw [hket, hψ, inner_add_left, inner_smul_left, inner_smul_left]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, inner_alignedTarget_orthoTarget h j, mul_zero,
          zero_add, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_orthoTarget h j,
          Complex.conj_ofReal]
        norm_num
        rfl
      · have horth : ⟪orthoTarget x ψ j, alignedTarget x ψ j⟫_ℂ = 0 := by
          rw [← inner_conj_symm, inner_alignedTarget_orthoTarget h j, map_zero]
        simp only [↓reduceIte, horth, mul_zero, add_zero, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          norm_alignedTarget h j, Complex.conj_ofReal]
        norm_num
        rfl
    rw [hinner, psi_eq_sin_aligned_add_cos_ortho h j]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qubitState, Cslib.Quantum.ket_apply]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> module
  rw [← Cslib.Quantum.sum_smul_ket v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [reducedEmbed_ket]
  have hketb : Cslib.Quantum.ket b = tensorState (fun i ↦ Cslib.Quantum.ket (b i)) :=
    (tensorState_ket b).symm
  rw [reducedLocalDiffuser]
  conv_rhs => rw [hketb, localDiffuser, liftLocalIsometryEquiv_tensorState]
  have hdecomp : (ℂ ∙ qubitState (θ j)).reflection (Cslib.Quantum.ket (b j)) =
      ((ℂ ∙ qubitState (θ j)).reflection (Cslib.Quantum.ket (b j))).ofLp true •
        Cslib.Quantum.ket true +
      ((ℂ ∙ qubitState (θ j)).reflection (Cslib.Quantum.ket (b j))).ofLp false •
        Cslib.Quantum.ket false := by
    ext a
    cases a <;> simp [Cslib.Quantum.ket_apply]
  rw [hdecomp, tensorState_update_add, tensorState_update_smul, tensorState_update_smul,
    map_add, map_smul, map_smul]
  have hupd_ket : ∀ d : Bool,
      tensorState (Function.update (fun i ↦ Cslib.Quantum.ket (b i)) j (Cslib.Quantum.ket d)) =
        Cslib.Quantum.ket (Function.update b j d) := fun d ↦ by
    rw [← tensorState_ket (Function.update b j d)]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]
  rw [hupd_ket true, hupd_ket false, reducedEmbed_ket, reducedEmbed_ket]
  rw [localDiffuser, invBasisVec, liftLocalIsometryEquiv_tensorState, h2d (b j),
    tensorState_update_add, tensorState_update_smul, tensorState_update_smul]
  congr 2 <;>
  · rw [invBasisVec]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]

/-- Reduced recursive reflection operator on `EuclideanSpace ℂ (Fin m → Bool)`. -/
public noncomputable def reducedRecursiveReflection (θ : Fin m → ℝ) (ts : Fin m → ℕ) :
    (k : ℕ) → k < m →
      EuclideanSpace ℂ (Fin m → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m → Bool)
  | 0, _ => reducedOracle m
  | k + 1, hk =>
      let hk' : k < m := Nat.lt_of_succ_lt hk
      let W := reducedRecursiveReflection θ ts k hk'
      let S := reducedLocalDiffuser θ ⟨k, hk'⟩
      let U := (W * S) ^ (ts ⟨k, hk'⟩)
      U * S * U.symm

/-- Every reduced recursive operator is an involution. -/
public theorem reducedRecursiveReflection_symm (θ : Fin m → ℝ) (ts : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k < m),
      (reducedRecursiveReflection θ ts k hk).symm = reducedRecursiveReflection θ ts k hk
  | 0, _ => Submodule.reflection_symm
  | k + 1, hk => by
      simp only [reducedRecursiveReflection]
      rw [linearIsometryEquiv_symm_mul, linearIsometryEquiv_symm_mul, reducedLocalDiffuser,
        localDiffuser_symm, LinearIsometryEquiv.symm_symm, mul_assoc]

/-- `reducedEmbed h` intertwines `recursiveReflection x ψ ts k hk` and
`reducedRecursiveReflection (localAngle x ψ) ts k hk`. -/
public theorem recursiveReflection_reducedEmbed (h : RegisterSetup x ψ) (ts : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k < m) (v : EuclideanSpace ℂ (Fin m → Bool)),
      recursiveReflection x ψ ts k hk (reducedEmbed h v) =
        reducedEmbed h (reducedRecursiveReflection (localAngle x ψ) ts k hk v)
  | 0, _, v => phaseOracle_reducedEmbed h v
  | k + 1, hk, v => by
      have hk' := Nat.lt_of_succ_lt hk
      have ihW : ∀ w, recursiveReflection x ψ ts k hk' (reducedEmbed h w) =
          reducedEmbed h (reducedRecursiveReflection (localAngle x ψ) ts k hk' w) :=
        recursiveReflection_reducedEmbed h ts k hk'
      have ihS : ∀ w, localDiffuser ψ ⟨k, hk'⟩ (reducedEmbed h w) =
          reducedEmbed h (reducedLocalDiffuser (localAngle x ψ) ⟨k, hk'⟩ w) :=
        localDiffuser_reducedEmbed h ⟨k, hk'⟩
      have ihPow : ∀ (n : ℕ) (A B : RegSpace ι ≃ₗᵢ[ℂ] RegSpace ι)
          (A' B' : EuclideanSpace ℂ (Fin m → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m → Bool)),
          (∀ w, A (reducedEmbed h w) = reducedEmbed h (A' w)) →
          (∀ w, B (reducedEmbed h w) = reducedEmbed h (B' w)) →
          ∀ w, ((A * B) ^ n) (reducedEmbed h w) = reducedEmbed h (((A' * B') ^ n) w) := by
        intro n A B A' B' hA hB
        induction n with
        | zero => intro w; simp
        | succ n ihn =>
            intro w
            rw [pow_succ, pow_succ, linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply,
              linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply, hB, hA, ihn]
      simp only [recursiveReflection, reducedRecursiveReflection, linearIsometryEquiv_mul_apply]
      have hS' : (reducedLocalDiffuser (localAngle x ψ) ⟨k, hk'⟩).symm =
          reducedLocalDiffuser (localAngle x ψ) ⟨k, hk'⟩ :=
        localDiffuser_symm (fun i ↦ qubitState (localAngle x ψ i)) ⟨k, hk'⟩
      rw [linearIsometryEquiv_pow_symm_of_symm _ _ _
            (recursiveReflection_symm x ψ ts k hk') (localDiffuser_symm ψ ⟨k, hk'⟩),
          linearIsometryEquiv_pow_symm_of_symm _ _ _
            (reducedRecursiveReflection_symm (localAngle x ψ) ts k hk') hS']
      rw [ihPow _ _ _ _ _ ihS ihW, ihS, ihPow _ _ _ _ _ ihW ihS]

/-- Reduced stage iterate `reducedG_k = reducedS_k ∘ reducedW_k`. -/
public noncomputable def reducedStageIterate (θ : Fin m → ℝ) (ts : Fin m → ℕ)
    (k : ℕ) (hk : k < m) :
    EuclideanSpace ℂ (Fin m → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m → Bool) :=
  reducedLocalDiffuser θ ⟨k, hk⟩ * reducedRecursiveReflection θ ts k hk

/-- `reducedEmbed h` intertwines `stageIterate ^ t` and `reducedStageIterate ^ t`. -/
public theorem stageIterate_pow_reducedEmbed (h : RegisterSetup x ψ) (ts : Fin m → ℕ)
    (k : ℕ) (hk : k < m) (t : ℕ) (v : EuclideanSpace ℂ (Fin m → Bool)) :
    ((stageIterate x ψ ts k hk) ^ t) (reducedEmbed h v) =
      reducedEmbed h (((reducedStageIterate (localAngle x ψ) ts k hk) ^ t) v) := by
  induction t generalizing v with
  | zero => simp
  | succ t iht =>
      rw [pow_succ, pow_succ, linearIsometryEquiv_mul_apply, linearIsometryEquiv_mul_apply]
      have h1 : stageIterate x ψ ts k hk (reducedEmbed h v) =
          reducedEmbed h (reducedStageIterate (localAngle x ψ) ts k hk v) := by
        rw [stageIterate, reducedStageIterate, linearIsometryEquiv_mul_apply,
          linearIsometryEquiv_mul_apply, recursiveReflection_reducedEmbed h ts k hk,
          localDiffuser_reducedEmbed h ⟨k, hk⟩]
      rw [h1, iht]

/-- `regTargetProb j (x j)` on `reducedEmbed h v` equals `measureProb v {b | b j = true}`. -/
public theorem regTargetProb_reducedEmbed (h : RegisterSetup x ψ) (j : Fin m)
    (v : EuclideanSpace ℂ (Fin m → Bool)) :
    regTargetProb j (x j) (reducedEmbed h v) =
      Cslib.Quantum.measureProb v (Finset.univ.filter fun b : Fin m → Bool ↦ b j = true) := by
  rw [regTargetProb, starProjection_congr (span_alignedTarget h j).symm]
  have hproj : ∀ b : Fin m → Bool,
      liftLocalOp j (ℂ ∙ alignedTarget x ψ j).starProjection.toLinearMap (invBasisVec x ψ b) =
        if b j = true then invBasisVec x ψ b else 0 := by
    intro b
    rw [invBasisVec, liftLocalOp_tensorState]
    cases hb : b j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : (ℂ ∙ alignedTarget x ψ j).starProjection (orthoTarget x ψ j) = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff,
          Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact inner_alignedTarget_orthoTarget h j
      ext c
      simp only [ContinuousLinearMap.coe_coe, h0, tensorState_apply, PiLp.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    · simp only [↓reduceIte]
      have h1 : (ℂ ∙ alignedTarget x ψ j).starProjection (alignedTarget x ψ j) =
          alignedTarget x ψ j :=
        Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self _)
      ext c
      simp only [ContinuousLinearMap.coe_coe, h1, tensorState_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hb]
      · simp [Function.update_of_ne hij]
  have hmap : liftLocalOp j (ℂ ∙ alignedTarget x ψ j).starProjection.toLinearMap
      (reducedEmbed h v) =
      reducedEmbed h (WithLp.toLp 2 fun b ↦ if b j = true then v.ofLp b else 0) := by
    conv_lhs => rw [← Cslib.Quantum.sum_smul_ket v]
    simp only [map_sum, map_smul, reducedEmbed_ket, hproj]
    have hvec : (WithLp.toLp 2 fun b : Fin m → Bool ↦ if b j = true then v.ofLp b else 0) =
        ∑ b : Fin m → Bool,
          (if b j = true then v.ofLp b else 0) • Cslib.Quantum.ket b := by
      exact (Cslib.Quantum.sum_smul_ket
        (WithLp.toLp 2 fun b : Fin m → Bool ↦ if b j = true then v.ofLp b else 0)).symm
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, reducedEmbed_ket]
    by_cases hb : b j = true <;> simp [hb]
  rw [hmap, (reducedEmbed h).norm_map, EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b j = true <;> simp [hb]

/-- Coordinate evaluation of `reducedInitState θ`. -/
@[simp]
public theorem reducedInitState_apply (θ : Fin m → ℝ) (b : Fin m → Bool) :
    (reducedInitState θ).ofLp b =
      ∏ i : Fin m, if b i then (Real.sin (θ i) : ℂ) else (Real.cos (θ i) : ℂ) := by rfl

/-- Coordinate evaluation of `qubitState α`. -/
@[simp]
public theorem qubitState_apply (α : ℝ) (b : Bool) :
    (qubitState α).ofLp b = if b then (Real.sin α : ℂ) else (Real.cos α : ℂ) := by rfl

/-- Explicit 2×2 action of the 1-qubit reflection about `qubitState α`. -/
public theorem reflection_qubitState_apply (α : ℝ) (w : EuclideanSpace ℂ Bool) :
    ((ℂ ∙ qubitState α).reflection w).ofLp true =
      -(Real.cos (2 * α) : ℂ) * w.ofLp true + (Real.sin (2 * α) : ℂ) * w.ofLp false ∧
    ((ℂ ∙ qubitState α).reflection w).ofLp false =
      (Real.sin (2 * α) : ℂ) * w.ofLp true + (Real.cos (2 * α) : ℂ) * w.ofLp false := by
  rw [Submodule.reflection_singleton_apply, norm_qubitState α]
  have hinner : ⟪qubitState α, w⟫_ℂ =
      (Real.sin α : ℂ) * w.ofLp true + (Real.cos α : ℂ) * w.ofLp false := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      qubitState_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Complex.star_def,
      Complex.conj_ofReal]
    ring
  have hcos2 : (Real.cos (2 * α) : ℂ) = (Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' α
  have hsin2 : (Real.sin (2 * α) : ℂ) = 2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) := by
    exact_mod_cast Real.sin_two_mul α
  have hsc : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  rw [hinner]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qubitState_apply, ↓reduceIte,
    Bool.false_eq_true, hcos2, hsin2, map_one, one_pow, div_one]
  constructor
  · linear_combination w.ofLp true * hsc
  · linear_combination w.ofLp false * hsc

/-- Action of `reducedOracle m` on computational basis vectors `ket b`. -/
public theorem reducedOracle_ket (m : ℕ) (b : Fin m → Bool) :
    reducedOracle m (Cslib.Quantum.ket b) =
      if b = fun _ ↦ true then -Cslib.Quantum.ket b else Cslib.Quantum.ket b := by
  by_cases hb : b = fun _ ↦ true
  · subst hb
    simp only [↓reduceIte, reducedOracle]
    exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  · simp only [hb, ↓reduceIte, reducedOracle]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Cslib.Quantum.ket_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a = fun _ ↦ true
    · subst ha; simp [Ne.symm hb]
    · simp [ha]

/-- `reducedLocalDiffuser θ j` is an involution. -/
@[simp]
public theorem reducedLocalDiffuser_symm (θ : Fin m → ℝ) (j : Fin m) :
    (reducedLocalDiffuser θ j).symm = reducedLocalDiffuser θ j :=
  localDiffuser_symm (fun i ↦ qubitState (θ i)) j

/-- Reduced local diffusers on distinct registers commute. -/
public theorem reducedLocalDiffuser_comm (θ : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    reducedLocalDiffuser θ i * reducedLocalDiffuser θ j =
      reducedLocalDiffuser θ j * reducedLocalDiffuser θ i :=
  localDiffuser_comm (fun k ↦ qubitState (θ k)) hij

/-- Coordinate evaluation of `reducedLocalDiffuser θ j v`. -/
public theorem reducedLocalDiffuser_apply_ofLp (θ : Fin m → ℝ) (j : Fin m)
    (v : EuclideanSpace ℂ (Fin m → Bool)) (c : Fin m → Bool) :
    (reducedLocalDiffuser θ j v).ofLp c =
      ((ℂ ∙ qubitState (θ j)).reflection (registerSlice j c v)).ofLp (c j) := by rfl

/-- Action of `reducedLocalDiffuser θ j` on a tensor-product state. -/
public theorem reducedLocalDiffuser_tensorState (θ : Fin m → ℝ) (j : Fin m)
    (φ : Fin m → EuclideanSpace ℂ Bool) :
    reducedLocalDiffuser θ j (tensorState φ) =
      tensorState (Function.update φ j ((ℂ ∙ qubitState (θ j)).reflection (φ j))) := by
  rw [reducedLocalDiffuser, localDiffuser]
  exact liftLocalIsometryEquiv_tensorState j (ℂ ∙ qubitState (θ j)).reflection φ

/-- Base equation `reducedRecursiveReflection θ ts 0 hk = reducedOracle m`. -/
@[simp]
public theorem reducedRecursiveReflection_zero (θ : Fin m → ℝ) (ts : Fin m → ℕ) (hk : 0 < m) :
    reducedRecursiveReflection θ ts 0 hk = reducedOracle m := by rfl

/-- Step equation for `reducedRecursiveReflection`. -/
public theorem reducedRecursiveReflection_succ (θ : Fin m → ℝ) (ts : Fin m → ℕ) (k : ℕ)
    (hk : k + 1 < m) :
    let hk' : k < m := Nat.lt_of_succ_lt hk
    let W := reducedRecursiveReflection θ ts k hk'
    let S := reducedLocalDiffuser θ ⟨k, hk'⟩
    let U := (W * S) ^ (ts ⟨k, hk'⟩)
    reducedRecursiveReflection θ ts (k + 1) hk = U * S * U.symm := by rfl

/-- Factorization of `reducedStageIterate`. -/
public theorem reducedStageIterate_eq (θ : Fin m → ℝ) (ts : Fin m → ℕ) (k : ℕ) (hk : k < m) :
    reducedStageIterate θ ts k hk =
      reducedLocalDiffuser θ ⟨k, hk⟩ * reducedRecursiveReflection θ ts k hk := by rfl

end SetupAPI

end RegSpaceAPI

end Papers.arxiv_2604_15435
