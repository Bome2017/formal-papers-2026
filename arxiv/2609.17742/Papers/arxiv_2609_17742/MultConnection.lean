module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2609_17742.VermaRMatrix

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multiplicative Discrete Flat Connections, qKZ Operators, and the Master Function Connection

This module formalizes multiplicative discrete flat connections with step `p`, their monodromy
operators at `k`-th roots of unity, the lattice lifting isomorphism `\Gamma(\mathcal{O}_{z^0})
\simeq V`, rank-`1` multiplicative connections and the master function connection `(\Phi_l, \Psi_m)`
with its explicit monodromy formulas, the trigonometric qKZ operators `K_m(z)` on `WeightSpace`
(with twist `\kappa^{r_m}` and invertible packaging `qkzGL`), and the explicit `n = 2, r = 1`
motivating example. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators
open TauCeti.UqSl2.VermaModule (vec)

/-! ### Part 1: Multiplicative Shifts, Orbits, Flat Connections, and Lattice Lifting -/

section MulShiftsAndOrbits
variable {r n : ℕ}

/-- Single-coordinate multiplicative shift of `z : Fin n → ℂ` at index `m` by factor `p`. -/
def mulShift (z : Fin n → ℂ) (m : Fin n) (p : ℂ) : Fin n → ℂ := Function.update z m (p * z m)
theorem mulShift_def :
    @mulShift n = fun (z : Fin n → ℂ) m p ↦ Function.update z m (p * z m) := by rfl
@[simp] theorem mulShift_apply (z : Fin n → ℂ) (m i : Fin n) (p : ℂ) :
    mulShift z m p i = if i = m then p * z m else z i := by simp [mulShift, Function.update]
theorem mulShift_same (z : Fin n → ℂ) (m : Fin n) (p : ℂ) : mulShift z m p m = p * z m := by simp
theorem mulShift_ne (z : Fin n → ℂ) {m i : Fin n} (h : i ≠ m) (p : ℂ) :
    mulShift z m p i = z i := by simp [h]
@[simp] theorem mulShift_one (z : Fin n → ℂ) (m : Fin n) : mulShift z m 1 = z := by
  ext i; by_cases h : i = m <;> simp [h]
@[simp] theorem mulShift_mulShift_same (z : Fin n → ℂ) (m : Fin n) (p₁ p₂ : ℂ) :
    mulShift (mulShift z m p₁) m p₂ = mulShift z m (p₁ * p₂) := by
  ext i; by_cases h : i = m <;> simp [h]; ring
theorem mulShift_comm (z : Fin n → ℂ) {l m : Fin n} (h : l ≠ m) (p₁ p₂ : ℂ) :
    mulShift (mulShift z l p₁) m p₂ = mulShift (mulShift z m p₂) l p₁ := by
  ext i; by_cases hil : i = l
  · subst hil; simp [h]
  · by_cases him : i = m
    · subst him; simp [h.symm]
    · simp [hil, him]

private def partialZ (u : Fin n → ℤ) (k : ℕ) : Fin n → ℤ := fun j ↦ if (j : ℕ) < k then u j else 0
private lemma partialZ_of_le (u : Fin n → ℤ) {k : ℕ} (hk : n ≤ k) : partialZ u k = u := by
  ext j; simp [partialZ, lt_of_lt_of_le j.isLt hk]
private lemma zOf_partialZ_succ (p : ℂ) (z0 : Fin n → ℂ) (u : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    (fun i ↦ p ^ partialZ u (k + 1) i * z0 i) =
      mulShift (fun i ↦ p ^ partialZ u k i * z0 i) ⟨k, hk⟩ (p ^ u ⟨k, hk⟩) := by
  ext j; by_cases hjk : (j : ℕ) = k
  · have hj : j = ⟨k, hk⟩ := Fin.ext hjk; subst hj; simp [partialZ]
  · simp [partialZ, show j ≠ ⟨k, hk⟩ from fun h ↦ hjk (congrArg Fin.val h), le_iff_lt_or_eq, hjk]

/-- A subset `D ⊆ (Fin n → ℂ)` invariant under multiplicative shifts by `p` and `p⁻¹`. -/
def IsMulShiftInvariant (p : ℂ) (D : Set (Fin n → ℂ)) : Prop :=
  ∀ z ∈ D, ∀ m : Fin n, mulShift z m p ∈ D ∧ mulShift z m p⁻¹ ∈ D
theorem isMulShiftInvariant_def : @IsMulShiftInvariant n = fun p D ↦
    ∀ z ∈ D, ∀ m : Fin n, mulShift z m p ∈ D ∧ mulShift z m p⁻¹ ∈ D := by rfl
@[simp] theorem isMulShiftInvariant_iff (p : ℂ) (D : Set (Fin n → ℂ)) :
    IsMulShiftInvariant p D ↔
      ∀ z ∈ D, ∀ m : Fin n, mulShift z m p ∈ D ∧ mulShift z m p⁻¹ ∈ D := Iff.rfl
theorem isMulShiftInvariant_univ (p : ℂ) :
    IsMulShiftInvariant p (Set.univ : Set (Fin n → ℂ)) := by simp
theorem IsMulShiftInvariant.mulShift_pow {p : ℂ} {D : Set (Fin n → ℂ)}
    (hD : IsMulShiftInvariant p D) {z : Fin n → ℂ} (hz : z ∈ D) (m : Fin n) (k : ℕ) :
    mulShift z m (p ^ k) ∈ D := by
  induction k with
  | zero => simpa using hz
  | succ k ih => simpa [pow_succ] using (hD _ ih m).1
theorem IsMulShiftInvariant.mulShift_zpow {p : ℂ} (hp : p ≠ 0) {D : Set (Fin n → ℂ)}
    (hD : IsMulShiftInvariant p D) {z : Fin n → ℂ} (hz : z ∈ D) (m : Fin n) (u : ℤ) :
    mulShift z m (p ^ u) ∈ D := by
  induction u using Int.induction_on with
  | zero => simpa using hz
  | succ k ih => have h := (hD _ ih m).1; rwa [mulShift_mulShift_same, ← zpow_add_one₀ hp] at h
  | pred k ih => have h := (hD _ ih m).2; rwa [mulShift_mulShift_same, ← zpow_sub_one₀ hp] at h

/-- A subset of `(Fin r → ℂ) × (Fin n → ℂ)` invariant under multiplicative shifts by `p, p⁻¹`. -/
def IsJointMulShiftInvariant (p : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ))) : Prop :=
  ∀ q ∈ D, (∀ l : Fin r, (mulShift q.1 l p, q.2) ∈ D ∧ (mulShift q.1 l p⁻¹, q.2) ∈ D) ∧
    (∀ m : Fin n, (q.1, mulShift q.2 m p) ∈ D ∧ (q.1, mulShift q.2 m p⁻¹) ∈ D)
theorem isJointMulShiftInvariant_def : @IsJointMulShiftInvariant r n = fun p D ↦ ∀ q ∈ D,
    (∀ l : Fin r, (mulShift q.1 l p, q.2) ∈ D ∧ (mulShift q.1 l p⁻¹, q.2) ∈ D) ∧
    (∀ m : Fin n, (q.1, mulShift q.2 m p) ∈ D ∧ (q.1, mulShift q.2 m p⁻¹) ∈ D) := by rfl
@[simp] theorem isJointMulShiftInvariant_iff (p : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ))) :
    IsJointMulShiftInvariant p D ↔ ∀ q ∈ D,
      (∀ l : Fin r, (mulShift q.1 l p, q.2) ∈ D ∧ (mulShift q.1 l p⁻¹, q.2) ∈ D) ∧
      (∀ m : Fin n, (q.1, mulShift q.2 m p) ∈ D ∧ (q.1, mulShift q.2 m p⁻¹) ∈ D) := Iff.rfl
theorem isJointMulShiftInvariant_univ (p : ℂ) :
    IsJointMulShiftInvariant p (Set.univ : Set ((Fin r → ℂ) × (Fin n → ℂ))) := by simp

/-- Orbit of `z0` under the multiplicative action of `ℤ^n` with step `p`. -/
def mulOrbit (p : ℂ) (z0 : Fin n → ℂ) : Set (Fin n → ℂ) :=
  { z | ∃ u : Fin n → ℤ, z = fun i ↦ p ^ u i * z0 i }
theorem mulOrbit_def :
    @mulOrbit n = fun p z0 ↦ { z | ∃ u : Fin n → ℤ, z = fun i ↦ p ^ u i * z0 i } := by rfl
@[simp] theorem mem_mulOrbit_iff (p : ℂ) (z0 z : Fin n → ℂ) :
    z ∈ mulOrbit p z0 ↔ ∃ u : Fin n → ℤ, z = fun i ↦ p ^ u i * z0 i := Iff.rfl
theorem mem_mulOrbit_self (p : ℂ) (z0 : Fin n → ℂ) : z0 ∈ mulOrbit p z0 := ⟨0, by ext i; simp⟩
theorem mulShift_zpow_mem_mulOrbit {p : ℂ} (hp : p ≠ 0) {z0 z : Fin n → ℂ} (hz : z ∈ mulOrbit p z0)
    (m : Fin n) (c : ℤ) : mulShift z m (p ^ c) ∈ mulOrbit p z0 := by
  rcases hz with ⟨u, rfl⟩; refine ⟨Function.update u m (u m + c), funext fun i ↦ ?_⟩
  by_cases h : i = m
  · subst h; simp [zpow_add₀ hp]; ring
  · simp [h]
theorem mulShift_mem_mulOrbit {p : ℂ} (hp : p ≠ 0) {z0 z : Fin n → ℂ} (hz : z ∈ mulOrbit p z0)
    (m : Fin n) : mulShift z m p ∈ mulOrbit p z0 := by
  simpa using mulShift_zpow_mem_mulOrbit hp hz m 1
theorem isMulShiftInvariant_mulOrbit {p : ℂ} (hp : p ≠ 0) (z0 : Fin n → ℂ) :
    IsMulShiftInvariant p (mulOrbit p z0) := fun _ hz m ↦
  ⟨mulShift_mem_mulOrbit hp hz m, by simpa using mulShift_zpow_mem_mulOrbit hp hz m (-1)⟩
theorem mulOrbit_subset {p : ℂ} (hp : p ≠ 0) {D : Set (Fin n → ℂ)} (hD : IsMulShiftInvariant p D)
    {z0 : Fin n → ℂ} (hz0 : z0 ∈ D) : mulOrbit p z0 ⊆ D := by
  rintro z ⟨u, rfl⟩
  suffices ∀ k ≤ n, (fun i ↦ p ^ partialZ u k i * z0 i) ∈ D by
    simpa [partialZ_of_le u le_rfl] using this n le_rfl
  intro k hk; induction k with
  | zero => simpa [partialZ] using hz0
  | succ k ih =>
    rw [zOf_partialZ_succ p z0 u hk]
    exact hD.mulShift_zpow hp (ih (Nat.le_of_succ_le hk)) ⟨k, hk⟩ (u ⟨k, hk⟩)
theorem mulOrbit_eq_of_mem {p : ℂ} (hp : p ≠ 0) {z0 z1 : Fin n → ℂ} (h : z1 ∈ mulOrbit p z0) :
    mulOrbit p z1 = mulOrbit p z0 := by
  ext y; rcases h with ⟨u, rfl⟩
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨u + v, by subst hv; ext i; simp [zpow_add₀ hp]; ring⟩,
    fun ⟨w, hw⟩ ↦ ⟨w - u, ?_⟩⟩
  subst hw; ext i; simp only [Pi.sub_apply, zpow_sub₀ hp]
  rw [← mul_assoc, div_mul_cancel₀ _ (zpow_ne_zero (u i) hp)]

/-- Joint orbit of `(t0, z0)` under the multiplicative action of `ℤ^r × ℤ^n` with step `p`. -/
def mulJointOrbit (p : ℂ) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    Set ((Fin r → ℂ) × (Fin n → ℂ)) := { q | q.1 ∈ mulOrbit p t0 ∧ q.2 ∈ mulOrbit p z0 }
theorem mulJointOrbit_def :
    @mulJointOrbit r n = fun p t0 z0 ↦ { q | q.1 ∈ mulOrbit p t0 ∧ q.2 ∈ mulOrbit p z0 } := by rfl
@[simp] theorem mem_mulJointOrbit_iff (p : ℂ) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ)
    (q : (Fin r → ℂ) × (Fin n → ℂ)) :
    q ∈ mulJointOrbit p t0 z0 ↔ q.1 ∈ mulOrbit p t0 ∧ q.2 ∈ mulOrbit p z0 := Iff.rfl
theorem mem_mulJointOrbit_self (p : ℂ) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    (t0, z0) ∈ mulJointOrbit p t0 z0 := ⟨mem_mulOrbit_self p t0, mem_mulOrbit_self p z0⟩
theorem isJointMulShiftInvariant_mulJointOrbit {p : ℂ} (hp : p ≠ 0) (t0 : Fin r → ℂ)
    (z0 : Fin n → ℂ) : IsJointMulShiftInvariant p (mulJointOrbit p t0 z0) := fun _ hq ↦
  ⟨fun l ↦ ⟨⟨mulShift_mem_mulOrbit hp hq.1 l, hq.2⟩,
      ⟨by simpa using mulShift_zpow_mem_mulOrbit hp hq.1 l (-1), hq.2⟩⟩,
   fun m ↦ ⟨⟨hq.1, mulShift_mem_mulOrbit hp hq.2 m⟩,
      ⟨hq.1, by simpa using mulShift_zpow_mem_mulOrbit hp hq.2 m (-1)⟩⟩⟩
theorem mulJointOrbit_subset {p : ℂ} (hp : p ≠ 0) {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
    (hD : IsJointMulShiftInvariant p D) {t0 : Fin r → ℂ} {z0 : Fin n → ℂ} (hq0 : (t0, z0) ∈ D) :
    mulJointOrbit p t0 z0 ⊆ D := fun ⟨t, _⟩ ⟨ht, hz⟩ ↦
  mulOrbit_subset hp (D := { z' | (t, z') ∈ D }) (fun z' hz' m ↦ (hD (t, z') hz').2 m)
    (mulOrbit_subset hp (D := { t' | (t', z0) ∈ D })
      (fun t' ht' l ↦ (hD (t', z0) ht').1 l) hq0 ht) hz
theorem mulJointOrbit_eq_of_mem {p : ℂ} (hp : p ≠ 0) {t0 t1 : Fin r → ℂ} {z0 z1 : Fin n → ℂ}
    (h : (t1, z1) ∈ mulJointOrbit p t0 z0) : mulJointOrbit p t1 z1 = mulJointOrbit p t0 z0 := by
  ext ⟨t, z⟩; simp [mulOrbit_eq_of_mem hp h.1, mulOrbit_eq_of_mem hp h.2]
end MulShiftsAndOrbits

section MulFlatConnection
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- A multiplicative discrete flat connection with step `p` on a domain `D`. -/
def IsMulFlatConnOn (p : ℂ) (D : Set (Fin n → ℂ))
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) : Prop :=
  ∀ z ∈ D, ∀ l m : Fin n, K m (mulShift z l p) * K l z = K l (mulShift z m p) * K m z
theorem isMulFlatConnOn_def : @IsMulFlatConnOn V _ _ n = fun p D K ↦
    ∀ z ∈ D, ∀ l m : Fin n, K m (mulShift z l p) * K l z = K l (mulShift z m p) * K m z := by rfl
@[simp] theorem isMulFlatConnOn_iff (p : ℂ) (D : Set (Fin n → ℂ))
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) :
    IsMulFlatConnOn p D K ↔ ∀ z ∈ D, ∀ l m : Fin n,
      K m (mulShift z l p) * K l z = K l (mulShift z m p) * K m z := Iff.rfl

/-- A flat section of a multiplicative discrete connection on a domain `D`. -/
def IsMulFlatSectionOn (p : ℂ) (D : Set (Fin n → ℂ))
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (I : (Fin n → ℂ) → V) : Prop :=
  ∀ z ∈ D, ∀ m : Fin n, I (mulShift z m p) = (K m z : V →ₗ[ℂ] V) (I z)
theorem isMulFlatSectionOn_def : @IsMulFlatSectionOn V _ _ n = fun p D K I ↦
    ∀ z ∈ D, ∀ m : Fin n, I (mulShift z m p) = (K m z : V →ₗ[ℂ] V) (I z) := by rfl
@[simp] theorem isMulFlatSectionOn_iff (p : ℂ) (D : Set (Fin n → ℂ))
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (I : (Fin n → ℂ) → V) :
    IsMulFlatSectionOn p D K I ↔
      ∀ z ∈ D, ∀ m : Fin n, I (mulShift z m p) = (K m z : V →ₗ[ℂ] V) (I z) := Iff.rfl

/-- Ordered `k`-step multiplicative monodromy `K_m(p^{k-1} z_m) ⋯ K_m(p z_m) K_m(z)`. -/
def mulMonodromy (p : ℂ) : ℕ → (Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) →
    Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V
  | 0, _, _, _ => 1
  | k + 1, K, m, z => K m (mulShift z m (p ^ k)) * mulMonodromy p k K m z
@[simp] theorem mulMonodromy_zero (p : ℂ)
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (z : Fin n → ℂ) :
    mulMonodromy p 0 K m z = 1 := by rfl
@[simp] theorem mulMonodromy_succ (p : ℂ) (k : ℕ)
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (z : Fin n → ℂ) :
    mulMonodromy p (k + 1) K m z = K m (mulShift z m (p ^ k)) * mulMonodromy p k K m z := by rfl
theorem mulMonodromy_succ_left (p : ℂ) (k : ℕ)
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (z : Fin n → ℂ) :
    mulMonodromy p (k + 1) K m z = mulMonodromy p k K m (mulShift z m p) * K m z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mulMonodromy_succ, ih, mulMonodromy_succ, ← mul_assoc, mulShift_mulShift_same, pow_succ']

section MulMonodromyProps
variable {p : ℂ} {D : Set (Fin n → ℂ)}
  {K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}

/-- Intertwining relation `\tilde K_l(p z_m) K_m(z) = K_m(z) \tilde K_l(z)` (eq. `\eqref{Klm=ml}`).
-/
theorem mulMonodromy_shift_mul_on (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {k : ℕ} (hp : p ^ k = 1) (l m : Fin n) {z : Fin n → ℂ} (hz : z ∈ D) :
    mulMonodromy p k K l (mulShift z m p) * K m z = K m z * mulMonodromy p k K l z := by
  by_cases hlm : l = m
  · subst hlm; rw [← mulMonodromy_succ_left, mulMonodromy_succ, hp, mulShift_one]
  · suffices ∀ j : ℕ, mulMonodromy p j K l (mulShift z m p) * K m z =
        K m (mulShift z l (p ^ j)) * mulMonodromy p j K l z by simpa [hp] using this k
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [mulMonodromy_succ, mul_assoc, ih, ← mul_assoc, mulShift_comm z (Ne.symm hlm),
        ← hK _ (hD.mulShift_pow hz l j) l m, mul_assoc, mulShift_mulShift_same, ← pow_succ,
        mulMonodromy_succ]

/-- Commutativity of multiplicative monodromy operators (eq. `\eqref{KLL=LL}`). -/
theorem mulMonodromy_comm_on (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {k : ℕ} (hp : p ^ k = 1) (l m : Fin n) {z : Fin n → ℂ} (hz : z ∈ D) :
    mulMonodromy p k K l z * mulMonodromy p k K m z =
      mulMonodromy p k K m z * mulMonodromy p k K l z := by
  suffices ∀ j : ℕ, mulMonodromy p k K l (mulShift z m (p ^ j)) * mulMonodromy p j K m z =
      mulMonodromy p j K m z * mulMonodromy p k K l z by
    have h := this k; rwa [hp, mulShift_one] at h
  intro j; induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mulShift_mulShift_same, mulMonodromy_succ, ← mul_assoc,
      mulMonodromy_shift_mul_on hD hK hp l m (hD.mulShift_pow hz m j), mul_assoc, ih, ← mul_assoc]

/-- Applying a monodromy operator preserves flat sections on `D` (Corollary, Sec. 4.4). -/
theorem isMulFlatSectionOn_mulMonodromy (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {k : ℕ} (hp : p ^ k = 1) (l : Fin n) {I : (Fin n → ℂ) → V} (hI : IsMulFlatSectionOn p D K I) :
    IsMulFlatSectionOn p D K (fun z ↦ (mulMonodromy p k K l z : V →ₗ[ℂ] V) (I z)) := fun z hz m ↦ by
  dsimp only; rw [hI z hz m]
  simpa [Units.val_mul, mul_apply_eq_comp] using congrArg
    (fun g : LinearMap.GeneralLinearGroup ℂ V ↦ (g : V →ₗ[ℂ] V) (I z))
    (mulMonodromy_shift_mul_on hD hK hp l m hz)
end MulMonodromyProps

/-! #### Lifting Flat Sections to the Orbit Lattice `ℤ^n` -/

section OrbitLatticeLift

/-- Subspace `\Gamma(\mathcal{O}_{z^0})` of flat sections of the lifted connection on `ℤ^n`. -/
def flatSectionOnLattice (p : ℂ)
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (z0 : Fin n → ℂ) :
    Submodule ℂ ((Fin n → ℤ) → V) where
  carrier := { I | ∀ u : Fin n → ℤ, ∀ m : Fin n,
    I (Function.update u m (u m + 1)) = (K m (fun i ↦ p ^ u i * z0 i) : V →ₗ[ℂ] V) (I u) }
  add_mem' ha hb u m := by simp [ha u m, hb u m]
  zero_mem' u m := by simp
  smul_mem' c _ ha u m := by simp [ha u m]
@[simp] theorem mem_flatSectionOnLattice_iff (p : ℂ)
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (z0 : Fin n → ℂ)
    (I : (Fin n → ℤ) → V) :
    I ∈ flatSectionOnLattice p K z0 ↔ ∀ u : Fin n → ℤ, ∀ m : Fin n,
      I (Function.update u m (u m + 1)) =
        (K m (fun i ↦ p ^ u i * z0 i) : V →ₗ[ℂ] V) (I u) := Iff.rfl

private def stepGLPos {G : Type*} [Group G] (f : ℤ → G) : ℕ → G
  | 0 => 1 | m + 1 => f (m : ℤ) * stepGLPos f m
private def stepGLNeg {G : Type*} [Group G] (f : ℤ → G) : ℕ → G
  | 0 => (f (-1))⁻¹ | m + 1 => (f (-((m + 2 : ℕ) : ℤ)))⁻¹ * stepGLNeg f m
private def stepGL {G : Type*} [Group G] (f : ℤ → G) : ℤ → G
  | Int.ofNat m => stepGLPos f m | Int.negSucc m => stepGLNeg f m
private lemma stepGL_add_one {G : Type*} [Group G] (f : ℤ → G) (d : ℤ) :
    stepGL f (d + 1) = f d * stepGL f d := by
  cases d with
  | ofNat m => rfl
  | negSucc m =>
    cases m with
    | zero => exact (mul_inv_cancel (f (-1))).symm
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega,
        show Int.negSucc (m + 1) = -((m + 2 : ℕ) : ℤ) by omega]
      exact (mul_inv_cancel_left (f (-((m + 2 : ℕ) : ℤ))) (stepGLNeg f m)).symm

private lemma stepGL_shift_comm {p : ℂ} (hp : p ≠ 0) {D : Set (Fin n → ℂ)}
    {K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
    (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {z : Fin n → ℂ} (hz : z ∈ D) {m k : Fin n} (hmk : m ≠ k) (d : ℤ) :
    stepGL (fun t ↦ K k (mulShift (mulShift z m p) k (p ^ t))) d * K m z =
      K m (mulShift z k (p ^ d)) * stepGL (fun t ↦ K k (mulShift z k (p ^ t))) d := by
  induction d using Int.induction_on with
  | zero => simp [stepGL, stepGLPos]
  | succ t ih =>
    rw [stepGL_add_one, stepGL_add_one, mul_assoc, ih, ← mul_assoc, mulShift_comm z hmk,
      hK _ (hD.mulShift_zpow hp hz k (t : ℤ)) m k, mul_assoc, mulShift_mulShift_same,
      ← zpow_add_one₀ hp]
  | pred t ih =>
    apply mul_left_cancel (a := K k (mulShift (mulShift z m p) k (p ^ (-(t : ℤ) - 1))))
    have h1 := stepGL_add_one (fun s ↦ K k (mulShift (mulShift z m p) k (p ^ s))) (-(t : ℤ) - 1)
    have h2 := stepGL_add_one (fun s ↦ K k (mulShift z k (p ^ s))) (-(t : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    have hflat := hK _ (hD.mulShift_zpow hp hz k (-(t : ℤ) - 1)) m k
    rw [mulShift_mulShift_same, ← zpow_add_one₀ hp, sub_add_cancel, ← mulShift_comm z hmk] at hflat
    rw [← mul_assoc, ← h1, ih, h2, ← mul_assoc, ← hflat, mul_assoc]

private noncomputable def coordGL (p : ℂ)
    (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (z0 : Fin n → ℂ)
    (u : Fin n → ℤ) : ℕ → LinearMap.GeneralLinearGroup ℂ V
  | 0 => 1
  | k + 1 => if hk : k < n then
      stepGL (fun t ↦ K ⟨k, hk⟩ (mulShift (fun i ↦ p ^ partialZ u k i * z0 i) ⟨k, hk⟩ (p ^ t)))
        (u ⟨k, hk⟩) * coordGL p K z0 u k
    else coordGL p K z0 u k
private lemma coordGL_zero_u (p : ℂ) (K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (z0 : Fin n → ℂ) (k : ℕ) : coordGL p K z0 0 k = 1 := by
  induction k with | zero => rfl | succ k ih => simp only [coordGL, ih, mul_one]; split_ifs <;> rfl

private lemma coordGL_update_add_one {p : ℂ} (hp : p ≠ 0) {D : Set (Fin n → ℂ)}
    {K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
    (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {z0 : Fin n → ℂ} (hz0 : z0 ∈ D) (u : Fin n → ℤ) (m : Fin n) :
    coordGL p K z0 (Function.update u m (u m + 1)) n =
      K m (fun i ↦ p ^ u i * z0 i) * coordGL p K z0 u n := by
  let u' := Function.update u m (u m + 1)
  have hup_le : ∀ {k}, k ≤ m.1 → (fun i ↦ p ^ partialZ u' k i * z0 i) =
      fun i ↦ p ^ partialZ u k i * z0 i := fun {k} hk ↦ funext fun j ↦ by
    by_cases hj : (j : ℕ) < k
    · simp [partialZ, u', hj, show j ≠ m from fun h ↦ by subst h; omega]
    · simp [partialZ, hj]
  have hup_lt : ∀ {k}, m.1 < k → (fun i ↦ p ^ partialZ u' k i * z0 i) =
      mulShift (fun i ↦ p ^ partialZ u k i * z0 i) m p := fun {k} hk ↦ funext fun j ↦ by
    by_cases hjm : j = m
    · subst hjm; simp [partialZ, u', hk, zpow_add_one₀ hp]; ring
    · simp [partialZ, u', hjm]
  have hle : ∀ k ≤ m.1, coordGL p K z0 u' k = coordGL p K z0 u k := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkn : k < n := lt_trans hk m.isLt
      have hne : (⟨k, hkn⟩ : Fin n) ≠ m := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [coordGL, hkn, dite_true, ih (Nat.le_of_succ_le hk), u', Function.update_of_ne hne,
        hup_le (le_of_lt hk)]
  have hgt : ∀ k, m.1 < k → k ≤ n →
      coordGL p K z0 u' k = K m (fun i ↦ p ^ partialZ u k i * z0 i) * coordGL p K z0 u k := by
    intro k hmk hkn; induction k with
    | zero => omega
    | succ k ih =>
      have hklt : k < n := Nat.lt_of_succ_le hkn; simp only [coordGL, hklt, dite_true]
      by_cases hkm : k = m.1
      · subst hkm; have hm' : (⟨m.1, hklt⟩ : Fin n) = m := rfl
        rw [hle m.1 le_rfl, hm', show u' m = u m + 1 from Function.update_self m (u m + 1) u,
          hup_le le_rfl, stepGL_add_one, mul_assoc, ← zOf_partialZ_succ p z0 u hklt]
      · have hlt : m.1 < k := by omega
        have hne : m ≠ ⟨k, hklt⟩ := fun h ↦ hkm (congrArg Fin.val h).symm
        rw [ih hlt (Nat.le_of_succ_le hkn),
          show u' ⟨k, hklt⟩ = u ⟨k, hklt⟩ from Function.update_of_ne hne.symm (u m + 1) u,
          hup_lt hlt, ← mul_assoc, stepGL_shift_comm hp hD hK
            (mulOrbit_subset hp hD hz0 ⟨partialZ u k, rfl⟩) hne (u ⟨k, hklt⟩),
          mul_assoc, ← zOf_partialZ_succ p z0 u hklt]
  have h := hgt n m.isLt le_rfl; rwa [partialZ_of_le u le_rfl] at h

/-- Lifting isomorphism `\Gamma(\mathcal{O}_{z^0}) \simeq_{\mathbb{C}} V` via evaluation at `0`
(Sec. 4.4). -/
noncomputable def flatSectionOnLatticeEquiv {p : ℂ} (hp : p ≠ 0) {D : Set (Fin n → ℂ)}
    {K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
    (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {z0 : Fin n → ℂ} (hz0 : z0 ∈ D) : flatSectionOnLattice p K z0 ≃ₗ[ℂ] V where
  toFun I := I.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun u ↦ (coordGL p K z0 u n : V →ₗ[ℂ] V) v, fun u m ↦ by
    dsimp only; rw [coordGL_update_add_one hp hD hK hz0 u m]
    simp [Units.val_mul, mul_apply_eq_comp]⟩
  left_inv I := by
    apply Subtype.ext; ext u
    let T := fun w ↦ coordGL p K z0 w n
    let J : (Fin n → ℤ) → V := fun w ↦ ((T w)⁻¹ : LinearMap.GeneralLinearGroup ℂ V).val (I.1 w)
    have hJstep : ∀ w m, J (Function.update w m (w m + 1)) = J w := fun w m ↦ by
      have hT := coordGL_update_add_one hp hD hK hz0 w m
      have hc := congrArg
        (fun g : LinearMap.GeneralLinearGroup ℂ V ↦ (g : V →ₗ[ℂ] V) (I.1 w))
        (show (T (Function.update w m (w m + 1)))⁻¹ * K m (fun i ↦ p ^ w i * z0 i) = (T w)⁻¹ by
          change (coordGL p K z0 (Function.update w m (w m + 1)) n)⁻¹ * _ = _
          rw [hT, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])
      simpa only [J, I.2 w m, Units.val_mul, mul_apply_eq_comp, LinearMap.comp_apply] using hc
    have hJsub : ∀ w m, J (Function.update w m (w m - 1)) = J w := fun w m ↦ by
      have h := hJstep (Function.update w m (w m - 1)) m
      simpa [Function.update_idem] using h.symm
    have hJconst : ∀ k ≤ n, J (partialZ u k) = J 0 := fun k hk ↦ by
      induction k with
      | zero => exact congrArg J (by ext i; simp [partialZ])
      | succ k ih =>
        let m : Fin n := ⟨k, hk⟩
        have hstep : ∀ d : ℤ, J (Function.update (partialZ u k) m d) = J (partialZ u k) := by
          intro d; induction d using Int.induction_on with
          | zero => exact congrArg J (by ext i; by_cases hi : i = m <;> simp [partialZ, hi, m])
          | succ t iht =>
            simpa [Function.update_idem, iht] using hJstep (Function.update (partialZ u k) m t) m
          | pred t iht =>
            simpa [Function.update_idem, iht] using
              hJsub (Function.update (partialZ u k) m (-(t : ℤ))) m
        have hpk : partialZ u (k + 1) = Function.update (partialZ u k) m (u m) := by
          ext j; by_cases hjm : j = m
          · subst hjm; simp [partialZ, m]
          · simp [partialZ, hjm, le_iff_lt_or_eq, show (j : ℕ) ≠ k from fun h ↦ hjm (Fin.ext h)]
        rw [hpk, hstep (u m), ih (Nat.le_of_succ_le hk)]
    have hJu : J u = I.1 0 := by
      have h := hJconst n le_rfl; rw [partialZ_of_le u le_rfl] at h
      simpa [J, T, coordGL_zero_u] using h
    have hact : (T u : V →ₗ[ℂ] V) (J u) = I.1 u := by
      simpa only [J, Units.val_mul, Units.val_one, mul_apply_eq_comp, LinearMap.comp_apply,
        one_apply_eq_self] using congrArg
          (fun g : LinearMap.GeneralLinearGroup ℂ V ↦ (g : V →ₗ[ℂ] V) (I.1 u))
          (mul_inv_cancel (T u))
    dsimp only; rw [← hJu, hact]
  right_inv v := by simp [coordGL_zero_u]
@[simp] theorem flatSectionOnLatticeEquiv_apply {p : ℂ} (hp : p ≠ 0) {D : Set (Fin n → ℂ)}
    {K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
    (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {z0 : Fin n → ℂ} (hz0 : z0 ∈ D) (I : flatSectionOnLattice p K z0) :
    flatSectionOnLatticeEquiv hp hD hK hz0 I = I.1 0 := by rfl

/-- Monodromy operator `\tilde K_l` acting as a linear endomorphism of `\Gamma(\mathcal{O}_{z^0})`.
-/
noncomputable def flatSectionOnLatticeMonodromy {p : ℂ} (hp0 : p ≠ 0) {D : Set (Fin n → ℂ)}
    {K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
    (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {k : ℕ} (hp : p ^ k = 1) {z0 : Fin n → ℂ} (hz0 : z0 ∈ D) (l : Fin n) :
    Module.End ℂ (flatSectionOnLattice p K z0) where
  toFun I := ⟨fun u ↦ (mulMonodromy p k K l (fun i ↦ p ^ u i * z0 i) : V →ₗ[ℂ] V) (I.1 u),
    fun u m ↦ by
      have hpt : (fun i ↦ p ^ Function.update u m (u m + 1) i * z0 i) =
          mulShift (fun i ↦ p ^ u i * z0 i) m p := by
        ext i; by_cases hi : i = m
        · subst hi; simp [zpow_add_one₀ hp0]; ring
        · simp [hi]
      dsimp only; rw [hpt, I.2 u m]
      simpa [Units.val_mul, mul_apply_eq_comp] using congrArg
        (fun g : LinearMap.GeneralLinearGroup ℂ V ↦ (g : V →ₗ[ℂ] V) (I.1 u))
        (mulMonodromy_shift_mul_on hD hK hp l m (mulOrbit_subset hp0 hD hz0 ⟨u, rfl⟩))⟩
  map_add' _ _ := by apply Subtype.ext; ext u; simp
  map_smul' _ _ := by apply Subtype.ext; ext u; simp

/-- Monodromy operators restricted to `\Gamma(\mathcal{O}_{z^0})` pairwise commute (Sec. 4.4). -/
theorem flatSectionOnLatticeMonodromy_comm {p : ℂ} (hp0 : p ≠ 0) {D : Set (Fin n → ℂ)}
    {K : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
    (hD : IsMulShiftInvariant p D) (hK : IsMulFlatConnOn p D K)
    {k : ℕ} (hp : p ^ k = 1) {z0 : Fin n → ℂ} (hz0 : z0 ∈ D) (l m : Fin n) :
    Commute (flatSectionOnLatticeMonodromy hp0 hD hK hp hz0 l)
      (flatSectionOnLatticeMonodromy hp0 hD hK hp hz0 m) := by
  ext I u
  simpa [flatSectionOnLatticeMonodromy, Units.val_mul, mul_apply_eq_comp] using congrArg
    (fun g : LinearMap.GeneralLinearGroup ℂ V ↦ (g : V →ₗ[ℂ] V) (I.1 u))
    (mulMonodromy_comm_on hD hK hp l m (mulOrbit_subset hp0 hD hz0 ⟨u, rfl⟩))
end OrbitLatticeLift
end MulFlatConnection

/-! ### Part 2: Rank-1 Multiplicative Connections and Master Function Connection -/

section RankOneMulConnection
variable {r n : ℕ}

/-- A rank-`1` multiplicative discrete flat connection with step `p` on `D` (eq. `\eqref{flats}`).
-/
structure IsRankOneMulFlatConnOn (p : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ)))
    (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (Ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) : Prop where
  phi_ne_zero : ∀ t z, (t, z) ∈ D → ∀ l : Fin r, Φ l t z ≠ 0
  psi_ne_zero : ∀ t z, (t, z) ∈ D → ∀ m : Fin n, Ψ m t z ≠ 0
  phi_phi : ∀ t z, (t, z) ∈ D → ∀ l i : Fin r,
    Φ l (mulShift t i p) z * Φ i t z = Φ i (mulShift t l p) z * Φ l t z
  psi_psi : ∀ t z, (t, z) ∈ D → ∀ m j : Fin n,
    Ψ m t (mulShift z j p) * Ψ j t z = Ψ j t (mulShift z m p) * Ψ m t z
  psi_phi : ∀ t z, (t, z) ∈ D → ∀ i : Fin r, ∀ m : Fin n,
    Ψ m (mulShift t i p) z * Φ i t z = Φ i t (mulShift z m p) * Ψ m t z

/-- Rank-`1` multiplicative monodromy `\tilde\Phi_l(t; z)` in the `t_l`-direction. -/
def rankOneMulMonodromyT (p : ℂ) (k : ℕ) (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ c ∈ Finset.range k, Φ l (mulShift t l (p ^ c)) z
theorem rankOneMulMonodromyT_def : @rankOneMulMonodromyT r n = fun p k Φ l t z ↦
    ∏ c ∈ Finset.range k, Φ l (mulShift t l (p ^ c)) z := by rfl
theorem rankOneMulMonodromyT_apply (p : ℂ) (k : ℕ) (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    rankOneMulMonodromyT p k Φ l t z = ∏ c ∈ Finset.range k, Φ l (mulShift t l (p ^ c)) z := by rfl

/-- Rank-`1` multiplicative monodromy `\tilde\Psi_m(t; z)` in the `z_m`-direction. -/
def rankOneMulMonodromyZ (p : ℂ) (k : ℕ) (Ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ c ∈ Finset.range k, Ψ m t (mulShift z m (p ^ c))
theorem rankOneMulMonodromyZ_def : @rankOneMulMonodromyZ r n = fun p k Ψ m t z ↦
    ∏ c ∈ Finset.range k, Ψ m t (mulShift z m (p ^ c)) := by rfl
theorem rankOneMulMonodromyZ_apply (p : ℂ) (k : ℕ) (Ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    rankOneMulMonodromyZ p k Ψ m t z = ∏ c ∈ Finset.range k, Ψ m t (mulShift z m (p ^ c)) := by rfl

/-- Multiplicative Bethe ansatz equations `\tilde\Phi_l(t; z) = 1` (eq. `\eqref{m BAE}`). -/
def SatisfiesMulBAE (p : ℂ) (k : ℕ) (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (t : Fin r → ℂ) (z : Fin n → ℂ) : Prop :=
  ∀ l : Fin r, rankOneMulMonodromyT p k Φ l t z = 1
theorem satisfiesMulBAE_def : @SatisfiesMulBAE r n =
    fun p k Φ t z ↦ ∀ l : Fin r, rankOneMulMonodromyT p k Φ l t z = 1 := by rfl
@[simp] theorem satisfiesMulBAE_iff (p : ℂ) (k : ℕ) (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (t : Fin r → ℂ) (z : Fin n → ℂ) :
    SatisfiesMulBAE p k Φ t z ↔ ∀ l : Fin r, rankOneMulMonodromyT p k Φ l t z = 1 := Iff.rfl

private def splitTZ (w : Fin (r + n) → ℂ) : (Fin r → ℂ) × (Fin n → ℂ) :=
  (fun i ↦ w (Fin.castAdd n i), fun m ↦ w (Fin.natAdd r m))
private def combineMulConn (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (Ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) : Fin (r + n) → (Fin (r + n) → ℂ) → ℂ :=
  Fin.addCases (fun l w ↦ Φ l (splitTZ w).1 (splitTZ w).2)
    (fun m w ↦ Ψ m (splitTZ w).1 (splitTZ w).2)
private lemma splitTZ_append (t : Fin r → ℂ) (z : Fin n → ℂ) :
    splitTZ (Fin.append t z) = (t, z) := by ext i <;> simp [splitTZ]
private lemma append_splitTZ (w : Fin (r + n) → ℂ) :
    Fin.append (splitTZ w).1 (splitTZ w).2 = w := by
  ext i; exact Fin.addCases (fun _ ↦ by simp [splitTZ]) (fun _ ↦ by simp [splitTZ]) i
private lemma mulShift_append_left (t : Fin r → ℂ) (z : Fin n → ℂ) (l : Fin r) (c : ℂ) :
    mulShift (Fin.append t z) (Fin.castAdd n l) c = Fin.append (mulShift t l c) z := by
  ext i; refine Fin.addCases (fun j ↦ by by_cases h : j = l <;> simp [h]) (fun m ↦ ?_) i
  simp [Fin.ext_iff, Nat.ne_of_gt (lt_of_lt_of_le l.isLt (Nat.le_add_right r m.1))]
private lemma mulShift_append_right (t : Fin r → ℂ) (z : Fin n → ℂ) (m : Fin n) (c : ℂ) :
    mulShift (Fin.append t z) (Fin.natAdd r m) c = Fin.append t (mulShift z m c) := by
  ext i; refine Fin.addCases (fun l ↦ ?_) (fun j ↦ by by_cases h : j = m <;> simp [h]) i
  simp [Fin.ext_iff, Nat.ne_of_lt (lt_of_lt_of_le l.isLt (Nat.le_add_right r m.1))]

private lemma scalarMulMonodromy_shift_on {N : ℕ} {p : ℂ} {D : Set (Fin N → ℂ)}
    {θ : Fin N → (Fin N → ℂ) → ℂ} (hD : IsMulShiftInvariant p D) (hne : ∀ y ∈ D, ∀ i, θ i y ≠ 0)
    (hflat : ∀ y ∈ D, ∀ i j, θ j (mulShift y i p) * θ i y = θ i (mulShift y j p) * θ j y)
    {k : ℕ} (hp : p ^ k = 1) (l m : Fin N) {y : Fin N → ℂ} (hy : y ∈ D) :
    ∏ c ∈ Finset.range k, θ l (mulShift (mulShift y m p) l (p ^ c)) =
      ∏ c ∈ Finset.range k, θ l (mulShift y l (p ^ c)) := by
  apply mul_right_cancel₀ (hne y hy m)
  by_cases hlm : l = m
  · subst hlm
    have h1 : (∏ c ∈ Finset.range k, θ l (mulShift (mulShift y l p) l (p ^ c))) * θ l y =
        ∏ c ∈ Finset.range (k + 1), θ l (mulShift y l (p ^ c)) := by
      rw [Finset.prod_range_succ']; simp only [pow_zero, mulShift_one]
      congr 1; exact Finset.prod_congr rfl fun c _ ↦ by rw [mulShift_mulShift_same, pow_succ']
    rw [h1, Finset.prod_range_succ, hp, mulShift_one, mul_comm]
  · suffices ∀ s : ℕ,
        (∏ c ∈ Finset.range s, θ l (mulShift (mulShift y m p) l (p ^ c))) * θ m y =
          θ m (mulShift y l (p ^ s)) * ∏ c ∈ Finset.range s, θ l (mulShift y l (p ^ c)) by
      have h := this k; rw [hp, mulShift_one] at h; rw [h, mul_comm]
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      have hstep : θ l (mulShift (mulShift y l (p ^ s)) m p) * θ m (mulShift y l (p ^ s)) =
          θ m (mulShift y l (p ^ (s + 1))) * θ l (mulShift y l (p ^ s)) := by
        rw [← hflat _ (hD.mulShift_pow hy l s) l m, mulShift_mulShift_same, ← pow_succ]
      rw [Finset.prod_range_succ, mul_right_comm, ih, mulShift_comm y (Ne.symm hlm),
        Finset.prod_range_succ, mul_right_comm, mul_comm (θ m _) (θ l _), hstep]; ring

section RankOneMulMonodromyProps
variable {p : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {Ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}

private lemma combineMulConn_monodromy_shift (hD : IsJointMulShiftInvariant p D)
    (h : IsRankOneMulFlatConnOn p D Φ Ψ) {k : ℕ} (hp : p ^ k = 1)
    (i j : Fin (r + n)) {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : (t, z) ∈ D) :
    ∏ c ∈ Finset.range k,
        combineMulConn Φ Ψ i (mulShift (mulShift (Fin.append t z) j p) i (p ^ c)) =
      ∏ c ∈ Finset.range k, combineMulConn Φ Ψ i (mulShift (Fin.append t z) i (p ^ c)) := by
  refine scalarMulMonodromy_shift_on (D := splitTZ ⁻¹' D) (fun w hw a ↦ ?_) (fun w hw a ↦ ?_)
    (fun w hw a b ↦ ?_) hp i j (by simpa [splitTZ_append] using htz)
  · rw [← append_splitTZ w]; refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) a
    · simp only [Set.mem_preimage, mulShift_append_left, splitTZ_append]; exact (hD _ hw).1 l
    · simp only [Set.mem_preimage, mulShift_append_right, splitTZ_append]; exact (hD _ hw).2 m
  · refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) a
    · simpa [combineMulConn] using h.phi_ne_zero (splitTZ w).1 (splitTZ w).2 hw l
    · simpa [combineMulConn] using h.psi_ne_zero (splitTZ w).1 (splitTZ w).2 hw m
  · set tz := splitTZ w; rw [← append_splitTZ w]
    refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) a <;>
      refine Fin.addCases (fun l' ↦ ?_) (fun m' ↦ ?_) b
    · simpa [combineMulConn, mulShift_append_left, splitTZ_append] using h.phi_phi tz.1 tz.2 hw l' l
    · simpa [combineMulConn, mulShift_append_left, mulShift_append_right, splitTZ_append] using
        h.psi_phi tz.1 tz.2 hw l m'
    · simpa [combineMulConn, mulShift_append_left, mulShift_append_right, splitTZ_append] using
        (h.psi_phi tz.1 tz.2 hw l' m).symm
    · simpa [combineMulConn, mulShift_append_right, splitTZ_append] using
        h.psi_psi tz.1 tz.2 hw m' m

/-- `p`-periodicity of `\tilde\Phi_l(t; z)` in `t` on `D` (Lemma `\ref{lem 5.1}`). -/
theorem rankOneMulMonodromyT_shift_t_on (hD : IsJointMulShiftInvariant p D)
    (h : IsRankOneMulFlatConnOn p D Φ Ψ) {k : ℕ} (hp : p ^ k = 1) (l i : Fin r)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : (t, z) ∈ D) :
    rankOneMulMonodromyT p k Φ l (mulShift t i p) z = rankOneMulMonodromyT p k Φ l t z := by
  simpa [rankOneMulMonodromyT, combineMulConn, mulShift_append_left, splitTZ_append] using
    combineMulConn_monodromy_shift hD h hp (Fin.castAdd n l) (Fin.castAdd n i) htz

/-- `p`-periodicity of `\tilde\Phi_l(t; z)` in `z` on `D` (Lemma `\ref{lem 5.1}`). -/
theorem rankOneMulMonodromyT_shift_z_on (hD : IsJointMulShiftInvariant p D)
    (h : IsRankOneMulFlatConnOn p D Φ Ψ) {k : ℕ} (hp : p ^ k = 1) (l : Fin r) (j : Fin n)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : (t, z) ∈ D) :
    rankOneMulMonodromyT p k Φ l t (mulShift z j p) = rankOneMulMonodromyT p k Φ l t z := by
  simpa [rankOneMulMonodromyT, combineMulConn, mulShift_append_left, mulShift_append_right,
    splitTZ_append] using
    combineMulConn_monodromy_shift hD h hp (Fin.castAdd n l) (Fin.natAdd r j) htz

/-- `p`-periodicity of `\tilde\Psi_m(t; z)` in `t` on `D` (Lemma `\ref{lem 5.1}`). -/
theorem rankOneMulMonodromyZ_shift_t_on (hD : IsJointMulShiftInvariant p D)
    (h : IsRankOneMulFlatConnOn p D Φ Ψ) {k : ℕ} (hp : p ^ k = 1) (m : Fin n) (i : Fin r)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : (t, z) ∈ D) :
    rankOneMulMonodromyZ p k Ψ m (mulShift t i p) z = rankOneMulMonodromyZ p k Ψ m t z := by
  simpa [rankOneMulMonodromyZ, combineMulConn, mulShift_append_left, mulShift_append_right,
    splitTZ_append] using
    combineMulConn_monodromy_shift hD h hp (Fin.natAdd r m) (Fin.castAdd n i) htz

/-- `p`-periodicity of `\tilde\Psi_m(t; z)` in `z` on `D` (Lemma `\ref{lem 5.1}`). -/
theorem rankOneMulMonodromyZ_shift_z_on (hD : IsJointMulShiftInvariant p D)
    (h : IsRankOneMulFlatConnOn p D Φ Ψ) {k : ℕ} (hp : p ^ k = 1) (m j : Fin n)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : (t, z) ∈ D) :
    rankOneMulMonodromyZ p k Ψ m t (mulShift z j p) = rankOneMulMonodromyZ p k Ψ m t z := by
  simpa [rankOneMulMonodromyZ, combineMulConn, mulShift_append_right, splitTZ_append] using
    combineMulConn_monodromy_shift hD h hp (Fin.natAdd r m) (Fin.natAdd r j) htz
end RankOneMulMonodromyProps

/-! #### Master Function Multiplicative Connection (Sec. 5.2) -/

/-- Master function transition function `\Phi_l(t; z)` (eq. `\eqref{Phi}`). -/
noncomputable def masterPhi (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  κ * (∏ i : Fin n, (1 - μ i * (t l / z i)) / (μ i - p * (t l / z i))) *
    ∏ j ∈ Finset.univ.erase l,
      ((1 - p * (t l / t j)) * (q ^ 2 - t l / t j)) /
        ((1 - t l / t j) * (1 - p * q ^ 2 * (t l / t j)))
theorem masterPhi_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ)
    (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    masterPhi q μ κ p l t z =
      κ * (∏ i : Fin n, (1 - μ i * (t l / z i)) / (μ i - p * (t l / z i))) *
        ∏ j ∈ Finset.univ.erase l,
          ((1 - p * (t l / t j)) * (q ^ 2 - t l / t j)) /
            ((1 - t l / t j) * (1 - p * q ^ 2 * (t l / t j))) := by rfl

/-- Master function transition function `\Psi_m(t; z)` (eq. `\eqref{Psi}`). -/
noncomputable def masterPsi {n r : ℕ} (μ : Fin n → ℂ) (p : ℂ)
    (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ j : Fin r, (μ m - t j / z m) / (1 - μ m * t j / (p * z m))
theorem masterPsi_def {n r : ℕ} (μ : Fin n → ℂ) (p : ℂ)
    (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    masterPsi μ p m t z = ∏ j : Fin r, (μ m - t j / z m) / (1 - μ m * t j / (p * z m)) := by rfl

/-- Shift-invariant non-pole / non-zero domain of the master function connection. -/
def masterDomain (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (p : ℂ) :
    Set ((Fin r → ℂ) × (Fin n → ℂ)) :=
  { tz | (∀ l : Fin r, tz.1 l ≠ 0) ∧ (∀ i : Fin n, tz.2 i ≠ 0) ∧
    (∀ (l : Fin r) (i : Fin n) (c : ℤ),
      1 - μ i * (p ^ c * (tz.1 l / tz.2 i)) ≠ 0 ∧ μ i - p ^ c * (tz.1 l / tz.2 i) ≠ 0) ∧
    (∀ (l j : Fin r), l ≠ j → ∀ c : ℤ,
      1 - p ^ c * (tz.1 l / tz.1 j) ≠ 0 ∧ q ^ 2 - p ^ c * (tz.1 l / tz.1 j) ≠ 0 ∧
      1 - q ^ 2 * (p ^ c * (tz.1 l / tz.1 j)) ≠ 0) }

theorem isJointMulShiftInvariant_masterDomain {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ} {p : ℂ}
    (hp : p ≠ 0) : IsJointMulShiftInvariant p (masterDomain q μ p (r := r)) := by
  have hdiv : ∀ (a b : ℂ) (c ε : ℤ), p ^ c * (a / (p ^ ε * b)) = p ^ (c - ε) * (a / b) :=
    fun a b c ε ↦ by rw [zpow_sub₀ hp]; field_simp [zpow_ne_zero ε hp]
  have hshiftT : ∀ {t : Fin r → ℂ} {z : Fin n → ℂ}, (t, z) ∈ masterDomain q μ p →
      ∀ (l₀ : Fin r) (ε : ℤ), (mulShift t l₀ (p ^ ε), z) ∈ masterDomain q μ p := by
    rintro t z ⟨ht, hz, htz, htt⟩ l₀ ε
    refine ⟨fun l ↦ by by_cases h : l = l₀ <;> simp [h, zpow_ne_zero ε hp, ht], hz,
      fun l i c ↦ ?_, fun l j hlj c ↦ ?_⟩
    · by_cases h : l = l₀ <;> [subst h; skip]
      · simpa [mul_div_assoc, ← mul_assoc, ← zpow_add₀ hp] using htz l i (c + ε)
      · simpa [h] using htz l i c
    · by_cases hl : l = l₀
      · subst hl; simpa [hlj.symm, mul_div_assoc, ← mul_assoc, ← zpow_add₀ hp] using
          htt l j hlj (c + ε)
      · by_cases hj : j = l₀
        · subst hj; simpa [hl, hdiv] using htt l j hlj (c - ε)
        · simpa [hl, hj] using htt l j hlj c
  have hshiftZ : ∀ {t : Fin r → ℂ} {z : Fin n → ℂ}, (t, z) ∈ masterDomain q μ p →
      ∀ (m₀ : Fin n) (ε : ℤ), (t, mulShift z m₀ (p ^ ε)) ∈ masterDomain q μ p := by
    rintro t z ⟨ht, hz, htz, htt⟩ m₀ ε
    refine ⟨ht, fun i ↦ by by_cases h : i = m₀ <;> simp [h, zpow_ne_zero ε hp, hz],
      fun l i c ↦ ?_, htt⟩
    by_cases h : i = m₀
    · subst h; simpa [hdiv] using htz l i (c - ε)
    · simpa [h] using htz l i c
  rintro ⟨t, z⟩ hmem
  exact ⟨fun l ↦ ⟨by simpa using hshiftT hmem l 1, by simpa using hshiftT hmem l (-1)⟩,
    fun m ↦ ⟨by simpa using hshiftZ hmem m 1, by simpa using hshiftZ hmem m (-1)⟩⟩

private lemma masterPair_tt_cancel {q p u : ℂ} (hp : p ≠ 0) (hu : u ≠ 0)
    (hd1 : 1 - u / p ≠ 0) (hd2 : 1 - q ^ 2 * u ≠ 0) (hd3 : 1 - u⁻¹ ≠ 0)
    (hd4 : 1 - p * q ^ 2 * u⁻¹ ≠ 0) :
    (((1 - p * (u / p)) * (q ^ 2 - u / p)) / ((1 - u / p) * (1 - p * q ^ 2 * (u / p)))) *
      (((1 - p * u⁻¹) * (q ^ 2 - u⁻¹)) / ((1 - u⁻¹) * (1 - p * q ^ 2 * u⁻¹))) = 1 := by
  have e1 : 1 - p * (u / p) = -u * (1 - u⁻¹) := by field_simp [hp, hu]; ring
  have e2 : q ^ 2 - u / p = -(p⁻¹ * u) * (1 - p * q ^ 2 * u⁻¹) := by field_simp [hp, hu]; ring
  have e3 : 1 - u / p = -(p⁻¹ * u) * (1 - p * u⁻¹) := by field_simp [hp, hu]; ring
  have e4 : 1 - p * q ^ 2 * (u / p) = -u * (q ^ 2 - u⁻¹) := by field_simp [hp, hu]; ring
  have hpu : 1 - p * u⁻¹ ≠ 0 := fun h0 ↦ hd1 (by rw [h0, mul_zero] at e3; exact e3)
  have hqu : q ^ 2 - u⁻¹ ≠ 0 := fun h0 ↦
    hd2 (by rw [h0, mul_zero] at e4; convert e4 using 1; field_simp [hp])
  rw [e1, e2, e3, e4, div_mul_div_comm]
  rw [show -u * (1 - u⁻¹) * (-(p⁻¹ * u) * (1 - p * q ^ 2 * u⁻¹)) * ((1 - p * u⁻¹) * (q ^ 2 - u⁻¹)) =
      (-(p⁻¹ * u) * (1 - p * u⁻¹) * (-u * (q ^ 2 - u⁻¹))) * ((1 - u⁻¹) * (1 - p * q ^ 2 * u⁻¹))
      by ring, div_self (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (inv_ne_zero hp) hu)) hpu) (mul_ne_zero (neg_ne_zero.mpr hu) hqu)) (mul_ne_zero hd3 hd4))]

/-- The master function transition functions `(\Phi_l, \Psi_m)` form a multiplicative discrete flat
connection of rank `1` on `masterDomain` (Lemma, Sec. 5.2). -/
theorem isRankOneMulFlatConnOn_master {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ} {κ p : ℂ}
    (hκ : κ ≠ 0) (hp : p ≠ 0) :
    IsRankOneMulFlatConnOn p (masterDomain q μ p (r := r))
      (masterPhi q μ κ p) (masterPsi μ p) where
  phi_ne_zero t z hmem l := by
    rcases hmem with ⟨_, _, htz, htt⟩
    refine mul_ne_zero (mul_ne_zero hκ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      div_ne_zero (by simpa using (htz l i 0).1) (by simpa using (htz l i 1).2)))
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    have hlj : l ≠ j := (Finset.mem_erase.mp hj).1.symm
    have h0 := htt l j hlj 0; have h1 := htt l j hlj 1
    simp only [zpow_zero, one_mul, zpow_one] at h0 h1
    exact div_ne_zero (mul_ne_zero h1.1 h0.2.1)
      (mul_ne_zero h0.1 (by simpa [mul_assoc, mul_left_comm] using h1.2.2))
  psi_ne_zero t z hmem m := Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    have h0 := (hmem.2.2.1 j m 0).2; have hm1 := (hmem.2.2.1 j m (-1)).1
    simp only [zpow_zero, one_mul, zpow_neg_one] at h0 hm1
    exact div_ne_zero h0 (by convert hm1 using 1; field_simp [hp])
  phi_phi t z hmem l i := by
    by_cases hli : l = i
    · subst hli; rfl
    rcases hmem with ⟨ht, _, _, htt⟩
    let F : ℂ → ℂ := fun u ↦ ((1 - p * u) * (q ^ 2 - u)) / ((1 - u) * (1 - p * q ^ 2 * u))
    have hF1 : ∀ a b : Fin r, a ≠ b → F (t a / (p * t b)) * F (t b / t a) = 1 := fun a b hab ↦ by
      rw [show t a / (p * t b) = (t a / t b) / p by rw [div_mul_eq_div_div_swap],
        show t b / t a = (t a / t b)⁻¹ from (inv_div (t a) (t b)).symm]
      refine masterPair_tt_cancel hp (div_ne_zero (ht a) (ht b)) ?_
        (by simpa using (htt a b hab 0).2.2) (by simpa [inv_div] using (htt b a hab.symm 0).1) ?_
      · have h := (htt a b hab (-1)).1; rw [zpow_neg_one] at h; convert h using 1; ring
      · have h := (htt b a hab.symm 1).2.2
        rw [zpow_one] at h; convert h using 1; simp [inv_div]; ring
    change κ * (∏ m, _) * (∏ j ∈ Finset.univ.erase l, F (mulShift t i p l / mulShift t i p j)) *
        (κ * (∏ m, _) * (∏ j ∈ Finset.univ.erase i, F (t i / t j))) =
      κ * (∏ m, _) * (∏ j ∈ Finset.univ.erase i, F (mulShift t l p i / mulShift t l p j)) *
        (κ * (∏ m, _) * (∏ j ∈ Finset.univ.erase l, F (t l / t j)))
    rw [← Finset.mul_prod_erase (Finset.univ.erase l)
        (fun j ↦ F (mulShift t i p l / mulShift t i p j))
        (Finset.mem_erase.mpr ⟨Ne.symm hli, Finset.mem_univ i⟩),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ F (t i / t j))
        (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩),
      ← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun j ↦ F (mulShift t l p i / mulShift t l p j))
        (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩),
      ← Finset.mul_prod_erase (Finset.univ.erase l) (fun j ↦ F (t l / t j))
        (Finset.mem_erase.mpr ⟨Ne.symm hli, Finset.mem_univ i⟩),
      Finset.prod_congr rfl (fun j hj ↦ by simp [hli, (Finset.mem_erase.mp hj).1] :
        ∀ j ∈ (Finset.univ.erase l).erase i,
          F (mulShift t i p l / mulShift t i p j) = F (t l / t j)),
      Finset.prod_congr rfl (fun j hj ↦ by simp [Ne.symm hli, (Finset.mem_erase.mp hj).1] :
        ∀ j ∈ (Finset.univ.erase i).erase l,
          F (mulShift t l p i / mulShift t l p j) = F (t i / t j)),
      mulShift_same, mulShift_ne t hli, mulShift_same, mulShift_ne t (Ne.symm hli)]
    set PL := ∏ j ∈ (Finset.univ.erase l).erase i, F (t l / t j)
    set PI := ∏ j ∈ (Finset.univ.erase i).erase l, F (t i / t j)
    set ZL := ∏ m : Fin n, (1 - μ m * (t l / z m)) / (μ m - p * (t l / z m))
    set ZI := ∏ m : Fin n, (1 - μ m * (t i / z m)) / (μ m - p * (t i / z m))
    linear_combination (κ * ZL * PL) * (κ * ZI * PI) * (hF1 l i hli) -
      (κ * ZI * PI) * (κ * ZL * PL) * (hF1 i l (Ne.symm hli))
  psi_psi t z _ m j := by
    by_cases hmj : m = j
    · subst hmj; rfl
    · simp only [masterPsi, mulShift_ne z hmj, mulShift_ne z (Ne.symm hmj)]; ring
  psi_phi t z hmem i m := by
    rcases hmem with ⟨_, hz, htz, _⟩; have hzm : z m ≠ 0 := hz m
    have hdm1 : 1 - μ m * t i / (p * z m) ≠ 0 := by
      have h := (htz i m (-1)).1; rw [zpow_neg_one] at h; convert h using 1; field_simp [hp, hzm]
    have hpairL : ((μ m - p * t i / z m) / (1 - μ m * (p * t i) / (p * z m))) *
        ((1 - μ m * (t i / z m)) / (μ m - p * (t i / z m))) = 1 := by
      rw [show μ m * (p * t i) / (p * z m) = μ m * (t i / z m) by field_simp [hp, hzm],
        mul_div_assoc p (t i) (z m), div_mul_div_cancel₀ (by simpa using (htz i m 0).1),
        div_self (by simpa using (htz i m 1).2)]
    have hpairR : ((1 - μ m * (t i / (p * z m))) / (μ m - p * (t i / (p * z m)))) *
        ((μ m - t i / z m) / (1 - μ m * t i / (p * z m))) = 1 := by
      rw [show μ m * (t i / (p * z m)) = μ m * t i / (p * z m) from (mul_div_assoc ..).symm,
        show p * (t i / (p * z m)) = t i / z m by field_simp [hp, hzm],
        div_mul_div_cancel₀ (by simpa using (htz i m 0).2), div_self hdm1]
    simp only [masterPsi, masterPhi]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (μ m - mulShift t i p j / z m) / (1 - μ m * mulShift t i p j / (p * z m)))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (μ m - t j / z m) / (1 - μ m * t j / (p * z m))) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun l ↦ (1 - μ l * (t i / z l)) / (μ l - p * (t i / z l))) (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ
        (fun l ↦ (1 - μ l * (t i / mulShift z m p l)) / (μ l - p * (t i / mulShift z m p l)))
        (Finset.mem_univ m),
      Finset.prod_congr rfl (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1] :
        ∀ j ∈ Finset.univ.erase i,
          (μ m - mulShift t i p j / z m) / (1 - μ m * mulShift t i p j / (p * z m)) =
            (μ m - t j / z m) / (1 - μ m * t j / (p * z m))),
      Finset.prod_congr rfl (fun l hl ↦ by simp [(Finset.mem_erase.mp hl).1] :
        ∀ l ∈ Finset.univ.erase m,
          (1 - μ l * (t i / mulShift z m p l)) / (μ l - p * (t i / mulShift z m p l)) =
            (1 - μ l * (t i / z l)) / (μ l - p * (t i / z l))),
      mulShift_same, mulShift_same]
    set PPsi := ∏ j ∈ Finset.univ.erase i, (μ m - t j / z m) / (1 - μ m * t j / (p * z m))
    set PPhi := ∏ l ∈ Finset.univ.erase m, (1 - μ l * (t i / z l)) / (μ l - p * (t i / z l))
    set PT := ∏ j ∈ Finset.univ.erase i, ((1 - p * (t i / t j)) * (q ^ 2 - t i / t j)) /
        ((1 - t i / t j) * (1 - p * q ^ 2 * (t i / t j)))
    linear_combination (PPsi * (κ * PPhi * PT)) * (hpairL - hpairR)

/-- Root-of-unity factorization `\prod_{c=0}^{k-1} (A - p^c B) = A^k - B^k` for any primitive
`k`-th root of unity `p`. -/
theorem prod_range_sub_primitiveRoot_mul {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : k ≠ 0) (A B : ℂ) : ∏ c ∈ Finset.range k, (A - p ^ c * B) = A ^ k - B ^ k := by
  by_cases hB : B = 0
  · subst hB; simp [zero_pow hk]
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hinj : Set.InjOn (fun c : ℕ ↦ p ^ c) (Finset.range k : Set ℕ) := fun a ha b hb hab ↦
      hp.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    have himg : (Finset.range k).image (fun c : ℕ ↦ p ^ c) =
        Polynomial.nthRootsFinset k (1 : ℂ) := by
      refine Finset.eq_of_subset_of_card_le (fun ζ hζ ↦ ?_)
        (by rw [hp.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range])
      rcases Finset.mem_image.mp hζ with ⟨c, _, rfl⟩
      rw [Polynomial.mem_nthRootsFinset hpos, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    have heval := congrArg (Polynomial.eval (A / B))
      (show (Polynomial.X : Polynomial ℂ) ^ k - 1 =
          ∏ c ∈ Finset.range k, (Polynomial.X - Polynomial.C (p ^ c)) by
        rw [Polynomial.X_pow_sub_one_eq_prod hpos hp, ← himg, Finset.prod_image hinj])
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul : (∏ c ∈ Finset.range k, (A - p ^ c * B)) =
        B ^ k * ∏ c ∈ Finset.range k, (A / B - p ^ c) := by
      rw [show B ^ k = ∏ _c ∈ Finset.range k, B by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by field_simp [hB]
    rw [hmul, ← heval, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ A hB]

private lemma isPrimitiveRoot_inv_complex {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) :
    IsPrimitiveRoot p⁻¹ k :=
  ⟨by rw [inv_pow, hp.pow_eq_one, inv_one], fun l hl ↦ by
    rw [inv_pow, inv_eq_one] at hl; exact hp.dvd_of_pow_eq_one l hl⟩

/-- Explicit monodromy formula `\tilde\Phi_l(t; z)` for the master function connection
(Lemma `\ref{lem 7.3}`, eq. `\eqref{mon phi no}`). -/
theorem masterMonodromyPhi_eq {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ} {κ p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ)
    (ht : ∀ j ≠ l, 1 - (t l / t j) ^ k ≠ 0) :
    rankOneMulMonodromyT p k (masterPhi q μ κ p) l t z =
      κ ^ k * (∏ i : Fin n, (1 - μ i ^ k * (t l ^ k / z i ^ k)) /
          (μ i ^ k - t l ^ k / z i ^ k)) *
        ∏ j ∈ Finset.univ.erase l,
          (q ^ (2 * k) - t l ^ k / t j ^ k) / (1 - q ^ (2 * k) * (t l ^ k / t j ^ k)) := by
  have hpk : p ^ k = 1 := hp.pow_eq_one
  have hfac := prod_range_sub_primitiveRoot_mul hp hk
  simp only [rankOneMulMonodromyT, masterPhi, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, mulShift_same]
  congr 1
  · congr 1; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_div_distrib,
      Finset.prod_congr rfl (fun c _ ↦ show 1 - μ i * (p ^ c * t l / z i) =
        1 - p ^ c * (μ i * (t l / z i)) by ring), hfac, one_pow, mul_pow, div_pow,
      Finset.prod_congr rfl (fun c _ ↦ show μ i - p * (p ^ c * t l / z i) =
        μ i - p ^ c * (p * (t l / z i)) by ring), hfac, mul_pow, hpk, one_mul, div_pow]
  · rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
    simp only [mulShift_ne t hjl, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun c _ ↦ show 1 - p * (p ^ c * t l / t j) =
        1 - p ^ c * (p * (t l / t j)) by ring), hfac, one_pow, mul_pow, hpk, one_mul,
      Finset.prod_congr rfl (fun c _ ↦ show q ^ 2 - p ^ c * t l / t j =
        q ^ 2 - p ^ c * (t l / t j) by ring), hfac, ← pow_mul, div_pow,
      Finset.prod_congr rfl (fun c _ ↦ show 1 - p ^ c * t l / t j =
        1 - p ^ c * (t l / t j) by ring), hfac, one_pow,
      Finset.prod_congr rfl (fun c _ ↦ show 1 - p * q ^ 2 * (p ^ c * t l / t j) =
        1 - p ^ c * (p * q ^ 2 * (t l / t j)) by ring), hfac, one_pow, mul_pow, mul_pow, hpk,
      one_mul, ← pow_mul, div_pow, mul_div_mul_left _ _ (by rw [← div_pow]; exact ht j hjl)]

/-- Explicit monodromy formula `\tilde\Phi_l(t; z)` specialized to points in `masterDomain`. -/
theorem masterMonodromyPhi_eq_of_mem {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ} {κ p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (l : Fin r) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hmem : (t, z) ∈ masterDomain q μ p) :
    rankOneMulMonodromyT p k (masterPhi q μ κ p) l t z =
      κ ^ k * (∏ i : Fin n, (1 - μ i ^ k * (t l ^ k / z i ^ k)) /
          (μ i ^ k - t l ^ k / z i ^ k)) *
        ∏ j ∈ Finset.univ.erase l,
          (q ^ (2 * k) - t l ^ k / t j ^ k) / (1 - q ^ (2 * k) * (t l ^ k / t j ^ k)) := by
  refine masterMonodromyPhi_eq hp hk l t z fun j hjl ↦ ?_
  rw [← one_pow k, ← prod_range_sub_primitiveRoot_mul hp hk 1 (t l / t j)]
  exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ by simpa using (hmem.2.2.2 l j hjl.symm (c : ℤ)).1

/-- Explicit monodromy formula `\tilde\Psi_m(t; z)` for the master function connection
(Lemma `\ref{lem 7.3}`, eq. `\eqref{mon psi no}`). -/
theorem masterMonodromyPsi_eq {n r : ℕ} {μ : Fin n → ℂ} {p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    rankOneMulMonodromyZ p k (masterPsi μ p) m t z =
      ∏ j : Fin r, (μ m ^ k - t j ^ k / z m ^ k) / (1 - μ m ^ k * (t j ^ k / z m ^ k)) := by
  have hpi : IsPrimitiveRoot p⁻¹ k := isPrimitiveRoot_inv_complex hp
  have hfac := prod_range_sub_primitiveRoot_mul hpi hk
  simp only [rankOneMulMonodromyZ, masterPsi, mulShift_same]
  rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_div_distrib,
    Finset.prod_congr rfl (fun c _ ↦ show μ m - t j / (p ^ c * z m) =
      μ m - p⁻¹ ^ c * (t j / z m) by rw [inv_pow, div_mul_eq_div_div_swap, div_eq_inv_mul]),
    hfac, div_pow,
    Finset.prod_congr rfl (fun c _ ↦ show 1 - μ m * t j / (p * (p ^ c * z m)) =
      1 - p⁻¹ ^ c * (p⁻¹ * (μ m * (t j / z m))) by
        rw [inv_pow, ← mul_assoc, div_mul_eq_div_div, div_mul_eq_div_div, div_eq_inv_mul,
          div_eq_inv_mul, div_eq_inv_mul]; ring),
    hfac, one_pow, mul_pow, hpi.pow_eq_one, one_mul, mul_pow, div_pow]
end RankOneMulConnection

/-! ### Part 3: Twist Operators, qKZ Operators, and Invertibility on `qkzDomain` -/

section QKZOperators
variable {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}

/-- Twist operator `\kappa^{(\Lambda_m - h^{(m)})/2} = \kappa^{r_m}` on `WeightSpace`
(eq. `\eqref{qkz op}`). -/
noncomputable def twistOp (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ) (m : Fin n) :
    Module.End ℂ (WeightSpace q μ r) :=
  (weightSpaceBasis hq hμ r).constr ℂ fun idx ↦ κ ^ (idx.1 m) • weightSpaceBasis hq hμ r idx
theorem twistOp_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ) (m : Fin n) :
    twistOp hq hμ κ r m = (weightSpaceBasis hq hμ r).constr ℂ fun idx ↦
      κ ^ (idx.1 m) • weightSpaceBasis hq hμ r idx := by rfl
@[simp] theorem twistOp_basis_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ) (m : Fin n)
    (idx : WeightIdx n r) : twistOp hq hμ κ r m (weightSpaceBasis hq hμ r idx) =
      κ ^ (idx.1 m) • weightSpaceBasis hq hμ r idx := by rw [twistOp, Module.Basis.constr_basis]

/-- Doubled-exponent twist operator `\kappa^{2 r_m} = \kappa^{\Lambda_m - h^{(m)}}` (from the
`v1` printing of eq. `\eqref{qkz op}`, updated to `\kappa^{(\Lambda_m - h^{(m)})/2}` in `v2`).
-/
noncomputable def twistOpLiteral (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ) (m : Fin n) :
    Module.End ℂ (WeightSpace q μ r) :=
  (weightSpaceBasis hq hμ r).constr ℂ fun idx ↦ κ ^ (2 * idx.1 m) • weightSpaceBasis hq hμ r idx
theorem twistOpLiteral_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ) (m : Fin n) :
    twistOpLiteral hq hμ κ r m = (weightSpaceBasis hq hμ r).constr ℂ fun idx ↦
      κ ^ (2 * idx.1 m) • weightSpaceBasis hq hμ r idx := by rfl
@[simp] theorem twistOpLiteral_basis_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ)
    (m : Fin n) (idx : WeightIdx n r) :
    twistOpLiteral hq hμ κ r m (weightSpaceBasis hq hμ r idx) =
      κ ^ (2 * idx.1 m) • weightSpaceBasis hq hμ r idx := by
  rw [twistOpLiteral, Module.Basis.constr_basis]
theorem twistOpLiteral_eq_twistOp_sq (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ)
    (m : Fin n) : twistOpLiteral hq hμ κ r m = twistOp hq hμ (κ ^ 2) r m := by
  apply (weightSpaceBasis hq hμ r).ext; intro idx; simp [pow_mul]

theorem twistOp_mul (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ₁ κ₂ : ℂ) (r : ℕ) (m : Fin n) :
    twistOp hq hμ κ₁ r m * twistOp hq hμ κ₂ r m = twistOp hq hμ (κ₁ * κ₂) r m := by
  apply (weightSpaceBasis hq hμ r).ext; intro idx
  simp [mul_apply_eq_comp, smul_smul, mul_pow, mul_comm]
@[simp] theorem twistOp_one (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (m : Fin n) :
    twistOp hq hμ 1 r m = 1 := by apply (weightSpaceBasis hq hμ r).ext; intro idx; simp
theorem twistOp_isUnit (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ : ℂ} (hκ : κ ≠ 0) (r : ℕ) (m : Fin n) :
    IsUnit (twistOp hq hμ κ r m) :=
  ⟨⟨twistOp hq hμ κ r m, twistOp hq hμ κ⁻¹ r m,
    by rw [twistOp_mul, mul_inv_cancel₀ hκ, twistOp_one],
    by rw [twistOp_mul, inv_mul_cancel₀ hκ, twistOp_one]⟩, rfl⟩
theorem twistOp_comm (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ₁ κ₂ : ℂ) (r : ℕ) (l m : Fin n) :
    twistOp hq hμ κ₁ r l * twistOp hq hμ κ₂ r m =
      twistOp hq hμ κ₂ r m * twistOp hq hμ κ₁ r l := by
  apply (weightSpaceBasis hq hμ r).ext; intro idx; simp [mul_apply_eq_comp, smul_smul, mul_comm]

private theorem sum_update_pair_idx (rv : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) {c : ℕ}
    (hc : c ≤ rv a + rv b) :
    ∑ j : Fin n, Function.update (Function.update rv a c) b (rv a + rv b - c) j =
      ∑ j : Fin n, rv j := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 := Finset.add_sum_erase Finset.univ
    (Function.update (Function.update rv a c) b (rv a + rv b - c)) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a)
    (Function.update (Function.update rv a c) b (rv a + rv b - c)) hb
  have h3 := Finset.add_sum_erase Finset.univ rv (Finset.mem_univ a)
  have h4 := Finset.add_sum_erase (Finset.univ.erase a) rv hb
  have hrest : ∑ j ∈ (Finset.univ.erase a).erase b,
      Function.update (Function.update rv a c) b (rv a + rv b - c) j =
      ∑ j ∈ (Finset.univ.erase a).erase b, rv j := Finset.sum_congr rfl fun j hj ↦ by
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1,
      Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
  simp only [Function.update_self, Function.update_of_ne hab] at h1 h2; omega

private theorem rMatrixOnWeight_basis_eq_sum (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {a b : Fin n} (hab : a ≠ b) (x : ℂ) (idx : WeightIdx n r) :
    rMatrixOnWeight hq hμ r a b hab x (weightSpaceBasis hq hμ r idx) =
      ∑ c ∈ (Finset.range (idx.1 a + idx.1 b + 1)).attach,
        rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) c.1 (idx.1 a + idx.1 b - c.1) •
          weightSpaceBasis hq hμ r ⟨Function.update (Function.update idx.1 a c.1) b
            (idx.1 a + idx.1 b - c.1),
            (sum_update_pair_idx idx.1 hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp c.2))).trans
              idx.2⟩ := by
  apply Subtype.ext; rw [rMatrixOnWeight_basis_apply, Submodule.coe_sum, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

/-- A twist operator at site `c ∉ {a, b}` commutes with `R^{(a, b)}(x)` on `WeightSpace q μ r`. -/
theorem twistOp_comm_rMatrixOnWeight_of_ne (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ)
    {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (x : ℂ) :
    twistOp hq hμ κ r c * rMatrixOnWeight hq hμ r a b hab x =
      rMatrixOnWeight hq hμ r a b hab x * twistOp hq hμ κ r c := by
  apply (weightSpaceBasis hq hμ r).ext; intro idx
  simp only [mul_apply_eq_comp, twistOp_basis_apply, map_smul,
    rMatrixOnWeight_basis_eq_sum, map_sum, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp [Function.update_of_ne hcb, Function.update_of_ne hca, mul_comm]

/-- The product `\kappa^{r_a} \kappa^{r_b}` commutes with `R^{(a, b)}(x)` on `WeightSpace q μ r`. -/
theorem twistOp_pair_comm_rMatrixOnWeight (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ : ℂ) (r : ℕ)
    {a b : Fin n} (hab : a ≠ b) (x : ℂ) :
    (twistOp hq hμ κ r a * twistOp hq hμ κ r b) * rMatrixOnWeight hq hμ r a b hab x =
      rMatrixOnWeight hq hμ r a b hab x * (twistOp hq hμ κ r a * twistOp hq hμ κ r b) := by
  apply (weightSpaceBasis hq hμ r).ext; intro idx
  simp only [mul_apply_eq_comp, twistOp_basis_apply, map_smul,
    rMatrixOnWeight_basis_eq_sum, map_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : κ ^ (Function.update (Function.update idx.1 a k.1) b (idx.1 a + idx.1 b - k.1) a) *
      κ ^ (Function.update (Function.update idx.1 a k.1) b (idx.1 a + idx.1 b - k.1) b) =
      κ ^ idx.1 a * κ ^ idx.1 b := by
    rw [Function.update_of_ne hab, Function.update_self, Function.update_self, ← pow_add,
      ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))]
  congr 1; linear_combination rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) k.1
    (idx.1 a + idx.1 b - k.1) * hpow

/-- Partial left product `R^{(m, s-1)}(p z_m / z_{s-1}) ⋯ R^{(m, 0)}(p z_m / z_0)` for `s ≤ m`. -/
noncomputable def qkzLeftProdUpto (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : ℕ → Module.End ℂ (WeightSpace q μ r)
  | 0 => 1
  | s + 1 => if hs : s < m.1 then
      let j : Fin n := ⟨s, lt_trans hs m.isLt⟩
      rMatrixOnWeight hq hμ r m j
        (fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega) (p * z m / z j) *
        qkzLeftProdUpto hq hμ p r m z s
    else qkzLeftProdUpto hq hμ p r m z s
@[simp] theorem qkzLeftProdUpto_zero (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzLeftProdUpto hq hμ p r m z 0 = 1 := by rfl
theorem qkzLeftProdUpto_succ_of_lt (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) {s : ℕ} (hs : s < m.1) :
    qkzLeftProdUpto hq hμ p r m z (s + 1) =
      rMatrixOnWeight hq hμ r m ⟨s, lt_trans hs m.isLt⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (p * z m / z ⟨s, lt_trans hs m.isLt⟩) * qkzLeftProdUpto hq hμ p r m z s := by
  simp [qkzLeftProdUpto, hs]

/-- Left `R`-matrix product `R^{(m, m-1)}(p z_m / z_{m-1}) ⋯ R^{(m, 0)}(p z_m / z_0)`. -/
noncomputable def qkzLeftProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : Module.End ℂ (WeightSpace q μ r) := qkzLeftProdUpto hq hμ p r m z m.1
theorem qkzLeftProd_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzLeftProd hq hμ p r m z = qkzLeftProdUpto hq hμ p r m z m.1 := by rfl

/-- Partial right product `R^{(m, m+d)}(z_m / z_{m+d}) ⋯ R^{(m, m+1)}(z_m / z_{m+1})`. -/
noncomputable def qkzRightProdUpto (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : ℕ → Module.End ℂ (WeightSpace q μ r)
  | 0 => 1
  | d + 1 => if hd : m.1 + 1 + d < n then
      let j : Fin n := ⟨m.1 + 1 + d, hd⟩
      rMatrixOnWeight hq hμ r m j
        (fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega) (z m / z j) *
        qkzRightProdUpto hq hμ r m z d
    else qkzRightProdUpto hq hμ r m z d
@[simp] theorem qkzRightProdUpto_zero (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzRightProdUpto hq hμ r m z 0 = 1 := by rfl
theorem qkzRightProdUpto_succ_of_lt (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) {d : ℕ} (hd : m.1 + 1 + d < n) :
    qkzRightProdUpto hq hμ r m z (d + 1) =
      rMatrixOnWeight hq hμ r m ⟨m.1 + 1 + d, hd⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (z m / z ⟨m.1 + 1 + d, hd⟩) * qkzRightProdUpto hq hμ r m z d := by
  simp [qkzRightProdUpto, hd]

/-- Right `R`-matrix product `R^{(m, n-1)}(z_m / z_{n-1}) ⋯ R^{(m, m+1)}(z_m / z_{m+1})`. -/
noncomputable def qkzRightProd (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : Module.End ℂ (WeightSpace q μ r) :=
  qkzRightProdUpto hq hμ r m z (n - (m.1 + 1))
theorem qkzRightProd_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (m : Fin n) (z : Fin n → ℂ) :
    qkzRightProd hq hμ r m z = qkzRightProdUpto hq hμ r m z (n - (m.1 + 1)) := by rfl

/-- Trigonometric qKZ operator `K_m(z)` on `WeightSpace q μ r` (eq. `\eqref{qkz op}`,
twist `\kappa^{r_m}`). -/
noncomputable def qkzOp (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : Module.End ℂ (WeightSpace q μ r) :=
  qkzLeftProd hq hμ p r m z * twistOp hq hμ κ r m * qkzRightProd hq hμ r m z
theorem qkzOp_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : qkzOp hq hμ κ p r m z =
      qkzLeftProd hq hμ p r m z * twistOp hq hμ κ r m * qkzRightProd hq hμ r m z := by rfl

/-- Shift-invariant non-pole domain of the qKZ connection `K_m(z)` on `WeightSpace q μ r`. -/
def qkzDomain (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (p : ℂ) (r : ℕ) : Set (Fin n → ℂ) :=
  { z | (∀ i : Fin n, z i ≠ 0) ∧
    ∀ (i j : Fin n), i ≠ j → ∀ c : ℤ, rMatrixDenom q (μ i) (μ j) (p ^ c * z i / z j) r ≠ 0 }

theorem isMulShiftInvariant_qkzDomain {p : ℂ} (hp : p ≠ 0) (r : ℕ) :
    IsMulShiftInvariant p (qkzDomain q μ p r) := by
  have hshift : ∀ {z : Fin n → ℂ}, z ∈ qkzDomain q μ p r → ∀ (m : Fin n) (ε : ℤ),
      mulShift z m (p ^ ε) ∈ qkzDomain q μ p r := by
    rintro z ⟨hz, hden⟩ m ε
    refine ⟨fun i ↦ by by_cases h : i = m <;> simp [h, zpow_ne_zero ε hp, hz], fun i j hij c ↦ ?_⟩
    by_cases hi : i = m
    · subst hi; simpa [hij.symm, show p ^ c * (p ^ ε * z i) / z j = p ^ (c + ε) * z i / z j by
        rw [zpow_add₀ hp]; ring] using hden i j hij (c + ε)
    · by_cases hj : j = m
      · subst hj; simpa [hi, show p ^ c * z i / (p ^ ε * z j) = p ^ (c - ε) * z i / z j by
          rw [zpow_sub₀ hp]; field_simp [zpow_ne_zero ε hp]] using hden i j hij (c - ε)
      · simpa [hi, hj] using hden i j hij c
  intro z hz m; exact ⟨by simpa using hshift hz m 1, by simpa using hshift hz m (-1)⟩

/-- Invertibility of `rMatrixOnWeight` away from poles via `rMatrixOnWeight_unitarity`. -/
theorem rMatrixOnWeight_isUnit (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) {a b : Fin n}
    (hab : a ≠ b) {x : ℂ} (hx : x ≠ 0) (hd1 : rMatrixDenom q (μ a) (μ b) x r ≠ 0)
    (hd2 : rMatrixDenom q (μ b) (μ a) x⁻¹ r ≠ 0) :
    IsUnit (rMatrixOnWeight hq hμ r a b hab x) := by
  refine ⟨⟨rMatrixOnWeight hq hμ r a b hab x, rMatrixOnWeight hq hμ r b a hab.symm x⁻¹,
    rMatrixOnWeight_unitarity hq hμ r hab hx hd1 hd2, ?_⟩, rfl⟩
  have h2 := rMatrixOnWeight_unitarity hq hμ r hab.symm (inv_ne_zero hx) hd2 (by simpa using hd1)
  rwa [inv_inv] at h2

/-- Every qKZ operator `K_m(z)` is invertible on `qkzDomain` when `κ ≠ 0` and `p ≠ 0`. -/
theorem qkzOp_isUnit (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0) (hp : p ≠ 0)
    (r : ℕ) (m : Fin n) {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) :
    IsUnit (qkzOp hq hμ κ p r m z) := by
  have hL : ∀ s, IsUnit (qkzLeftProdUpto hq hμ p r m z s) := fun s ↦ by
    induction s with
    | zero => exact isUnit_one
    | succ s ih =>
      by_cases hs : s < m.1
      · rw [qkzLeftProdUpto_succ_of_lt hq hμ p r m z hs]
        let j : Fin n := ⟨s, lt_trans hs m.isLt⟩
        have hmj : m ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
        exact (rMatrixOnWeight_isUnit hq hμ r hmj
          (div_ne_zero (mul_ne_zero hp (hz.1 m)) (hz.1 j)) (by simpa using hz.2 m j hmj 1)
          (by rw [show (p * z m / z j)⁻¹ = p ^ (-1 : ℤ) * z j / z m by
                rw [zpow_neg_one]; field_simp [hp, hz.1 m, hz.1 j]]
              exact hz.2 j m hmj.symm (-1))).mul ih
      · simpa [qkzLeftProdUpto, hs] using ih
  have hR : ∀ d, IsUnit (qkzRightProdUpto hq hμ r m z d) := fun d ↦ by
    induction d with
    | zero => exact isUnit_one
    | succ d ih =>
      by_cases hd : m.1 + 1 + d < n
      · rw [qkzRightProdUpto_succ_of_lt hq hμ r m z hd]
        let j : Fin n := ⟨m.1 + 1 + d, hd⟩
        have hmj : m ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
        exact (rMatrixOnWeight_isUnit hq hμ r hmj (div_ne_zero (hz.1 m) (hz.1 j))
          (by simpa using hz.2 m j hmj 0)
          (by rw [show (z m / z j)⁻¹ = p ^ (0 : ℤ) * z j / z m by rw [zpow_zero, one_mul, inv_div]]
              exact hz.2 j m hmj.symm 0)).mul ih
      · simpa [qkzRightProdUpto, hd] using ih
  exact ((hL m.1).mul (twistOp_isUnit hq hμ hκ r m)).mul (hR (n - (m.1 + 1)))

/-- The qKZ operator `K_m(z)` packaged in `GL(WeightSpace q μ r)`. -/
noncomputable def qkzGL (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) : LinearMap.GeneralLinearGroup ℂ (WeightSpace q μ r) :=
  @dite _ (IsUnit (qkzOp hq hμ κ p r m z)) (Classical.propDecidable _) (fun h ↦ h.unit) (fun _ ↦ 1)
@[simp] theorem qkzGL_coe_of_isUnit (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ) (m : Fin n)
    (z : Fin n → ℂ) (h : IsUnit (qkzOp hq hμ κ p r m z)) :
    (qkzGL hq hμ κ p r m z : Module.End ℂ (WeightSpace q μ r)) = qkzOp hq hμ κ p r m z := by
  simp [qkzGL, h]
theorem qkzGL_coe_of_mem (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {κ p : ℂ} (hκ : κ ≠ 0) (hp : p ≠ 0)
    (r : ℕ) (m : Fin n) {z : Fin n → ℂ} (hz : z ∈ qkzDomain q μ p r) :
    (qkzGL hq hμ κ p r m z : Module.End ℂ (WeightSpace q μ r)) = qkzOp hq hμ κ p r m z :=
  qkzGL_coe_of_isUnit hq hμ κ p r m z (qkzOp_isUnit hq hμ hκ hp r m hz)
end QKZOperators

/-! ### Part 4: Motivating Example (`n = 2`, `r = 1`, `p = -1`, Sec. 1.1) -/

section MotivatingExample

/-- Explicit `2 × 2` action of `R^{(1,2)}(x)` on `(f^{(1,0)}, f^{(0,1)})` (Sec. 1.1, L429–431). -/
theorem rMatrixOnWeight_n2_r1_zero_one {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (x : ℂ) :
    let hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
    let e0 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 0)
    let e1 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 1)
    rMatrixOnWeight hq hμ 1 0 1 (by decide) x e0 =
        ((μ₁ - x * μ₂) / (μ₁ * μ₂ - x)) • e0 + (x * (μ₁ ^ 2 - 1) / (μ₁ * μ₂ - x)) • e1 ∧
      rMatrixOnWeight hq hμ 1 0 1 (by decide) x e1 =
        ((μ₂ ^ 2 - 1) / (μ₁ * μ₂ - x)) • e0 + ((μ₂ - μ₁ * x) / (μ₁ * μ₂ - x)) • e1 := by
  intro hμ e0 e1
  have he0 : vermaTensorTwoEquiv hq hμ₁ hμ₂ (e0 : VermaTensor q ![μ₁, μ₂]) =
      vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0 := by simp [e0]
  have he1 : vermaTensorTwoEquiv hq hμ₁ hμ₂ (e1 : VermaTensor q ![μ₁, μ₂]) =
      vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1 := by simp [e1]
  constructor <;> (apply Subtype.ext; apply (vermaTensorTwoEquiv hq hμ₁ hμ₂).injective)
  · rw [rMatrixOnWeight_coe, vermaTensorTwoEquiv_rMatrixOnTensor_zero_one, he0, rMatrix_one_zero]
    simp [he0, he1]
  · rw [rMatrixOnWeight_coe, vermaTensorTwoEquiv_rMatrixOnTensor_zero_one, he1, rMatrix_zero_one]
    simp [he0, he1]

/-- Explicit `2 × 2` action of `R^{(2,1)}(x)` on `(f^{(1,0)}, f^{(0,1)})` (Sec. 1.1, L435–437). -/
theorem rMatrixOnWeight_n2_r1_one_zero {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (x : ℂ) :
    let hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
    let e0 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 0)
    let e1 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 1)
    rMatrixOnWeight hq hμ 1 1 0 (by decide) x e0 =
        ((μ₁ - x * μ₂) / (μ₁ * μ₂ - x)) • e0 + ((μ₁ ^ 2 - 1) / (μ₁ * μ₂ - x)) • e1 ∧
      rMatrixOnWeight hq hμ 1 1 0 (by decide) x e1 =
        (x * (μ₂ ^ 2 - 1) / (μ₁ * μ₂ - x)) • e0 + ((μ₂ - μ₁ * x) / (μ₁ * μ₂ - x)) • e1 := by
  intro hμ e0 e1
  have he0 : vermaTensorTwoEquiv hq hμ₁ hμ₂ (e0 : VermaTensor q ![μ₁, μ₂]) =
      vec q μ₁ 1 ⊗ₜ[ℂ] vec q μ₂ 0 := by simp [e0]
  have he1 : vermaTensorTwoEquiv hq hμ₁ hμ₂ (e1 : VermaTensor q ![μ₁, μ₂]) =
      vec q μ₁ 0 ⊗ₜ[ℂ] vec q μ₂ 1 := by simp [e1]
  constructor <;> (apply Subtype.ext; apply (vermaTensorTwoEquiv hq hμ₁ hμ₂).injective)
  · rw [rMatrixOnWeight_coe, vermaTensorTwoEquiv_rMatrixOnTensor_one_zero, he0, rMatrix21_one_zero]
    simp [he0, he1]
  · rw [rMatrixOnWeight_coe, vermaTensorTwoEquiv_rMatrixOnTensor_one_zero, he1, rMatrix21_zero_one]
    simp [he0, he1]

/-- Explicit matrices `\mathrm{diag}(\kappa, 1)` and `\mathrm{diag}(1, \kappa)` (Sec. 1.1, L447). -/
theorem twistOp_n2_r1 {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (κ : ℂ) :
    let hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
    let e0 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 0)
    let e1 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 1)
    twistOp hq hμ κ 1 0 e0 = κ • e0 ∧ twistOp hq hμ κ 1 0 e1 = e1 ∧
      twistOp hq hμ κ 1 1 e0 = e0 ∧ twistOp hq hμ κ 1 1 e1 = κ • e1 := by
  intro hμ e0 e1; exact ⟨by simp [e0], by simp [e1], by simp [e0], by simp [e1]⟩

/-- For `n = 2`, `K_1 = \kappa^{r_1} R^{(1,2)}(z_1/z_2)` and
`K_2 = R^{(2,1)}(p z_2/z_1) \kappa^{r_2}`. -/
theorem qkzOp_n2 {q : ℂ} {μ : Fin 2 → ℂ} (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (r : ℕ)
    (z : Fin 2 → ℂ) :
    qkzOp hq hμ κ p r 0 z =
        twistOp hq hμ κ r 0 * rMatrixOnWeight hq hμ r 0 1 (by decide) (z 0 / z 1) ∧
      qkzOp hq hμ κ p r 1 z =
        rMatrixOnWeight hq hμ r 1 0 (by decide) (p * z 1 / z 0) * twistOp hq hμ κ r 1 :=
  ⟨by rw [qkzOp_def, qkzLeftProd_def, qkzRightProd_def]; simp [qkzLeftProdUpto, qkzRightProdUpto],
   by rw [qkzOp_def, qkzLeftProd_def, qkzRightProd_def]; simp [qkzLeftProdUpto]⟩

/-- Explicit `2 × 2` action of `K_1, K_2` on `WeightSpace q ![μ₁, μ₂] 1` (Sec. 1.1, L441–448). -/
theorem qkzOp_n2_r1_basis {q μ₁ μ₂ : ℂ} (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (κ p z₁ z₂ : ℂ) :
    let hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
    let e0 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 0)
    let e1 := weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne 2 1)
    let x1 := z₁ / z₂
    let x2 := p * z₂ / z₁
    qkzOp hq hμ κ p 1 0 ![z₁, z₂] e0 =
        (κ * ((μ₁ - x1 * μ₂) / (μ₁ * μ₂ - x1))) • e0 +
          (x1 * (μ₁ ^ 2 - 1) / (μ₁ * μ₂ - x1)) • e1 ∧
      qkzOp hq hμ κ p 1 0 ![z₁, z₂] e1 =
        (κ * ((μ₂ ^ 2 - 1) / (μ₁ * μ₂ - x1))) • e0 +
          ((μ₂ - μ₁ * x1) / (μ₁ * μ₂ - x1)) • e1 ∧
      qkzOp hq hμ κ p 1 1 ![z₁, z₂] e0 =
        ((μ₁ - x2 * μ₂) / (μ₁ * μ₂ - x2)) • e0 + ((μ₁ ^ 2 - 1) / (μ₁ * μ₂ - x2)) • e1 ∧
      qkzOp hq hμ κ p 1 1 ![z₁, z₂] e1 =
        (κ * (x2 * (μ₂ ^ 2 - 1) / (μ₁ * μ₂ - x2))) • e0 +
          (κ * ((μ₂ - μ₁ * x2) / (μ₁ * μ₂ - x2))) • e1 := by
  intro hμ e0 e1 x1 x2
  obtain ⟨hK0, hK1⟩ := qkzOp_n2 hq hμ κ p 1 ![z₁, z₂]
  obtain ⟨hR12_0, hR12_1⟩ := rMatrixOnWeight_n2_r1_zero_one hq hμ₁ hμ₂ x1
  obtain ⟨hR21_0, hR21_1⟩ := rMatrixOnWeight_n2_r1_one_zero hq hμ₁ hμ₂ x2
  obtain ⟨hT00, hT01, hT10, hT11⟩ := twistOp_n2_r1 hq hμ₁ hμ₂ κ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK0, mul_apply_eq_comp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hR12_0, map_add, map_smul, map_smul, hT00, hT01, smul_smul, mul_comm _ κ]
  · rw [hK0, mul_apply_eq_comp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hR12_1, map_add, map_smul, map_smul, hT00, hT01, smul_smul, mul_comm _ κ]
  · rw [hK1, mul_apply_eq_comp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hT10, hR21_0]
  · rw [hK1, mul_apply_eq_comp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hT11, map_smul, hR21_1, smul_add, smul_smul, smul_smul]

/-- `-1` is a primitive `2`-nd root of unity in `ℂ`. -/
theorem isPrimitiveRoot_neg_one : IsPrimitiveRoot (-1 : ℂ) 2 := by
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, by omega⟩
  · exfalso; simp [pow_add, pow_mul] at hl; norm_num at hl

/-- Explicit `n = 2, r = 1` formulas for `\Phi` and `\Psi_m` (Sec. 1.1, L452–455). -/
theorem masterPhi_masterPsi_n2_r1 (q μ₁ μ₂ κ p t z₁ z₂ : ℂ) (m : Fin 2) :
    masterPhi q ![μ₁, μ₂] κ p 0 ![t] ![z₁, z₂] =
        κ * ((1 - μ₁ * (t / z₁)) * (1 - μ₂ * (t / z₂))) /
          ((μ₁ - p * (t / z₁)) * (μ₂ - p * (t / z₂))) ∧
      masterPsi ![μ₁, μ₂] p m ![t] ![z₁, z₂] =
        (![μ₁, μ₂] m - t / ![z₁, z₂] m) / (1 - ![μ₁, μ₂] m * t / (p * ![z₁, z₂] m)) :=
  ⟨by simp [masterPhi, Fin.prod_univ_two]; ring, by simp [masterPsi]⟩

/-- Explicit `p = -1` monodromy formulas for `n = 2, r = 1` (Sec. 1.1, L464–476). -/
theorem motivatingExample_monodromy_neg_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (K : Fin 2 → (Fin 2 → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (q μ₁ μ₂ κ t z₁ z₂ : ℂ) (m : Fin 2) :
    mulMonodromy (-1) 2 K 0 ![z₁, z₂] = K 0 ![-z₁, z₂] * K 0 ![z₁, z₂] ∧
      mulMonodromy (-1) 2 K 1 ![z₁, z₂] = K 1 ![z₁, -z₂] * K 1 ![z₁, z₂] ∧
      rankOneMulMonodromyT (-1) 2 (masterPhi q ![μ₁, μ₂] κ (-1)) 0 ![t] ![z₁, z₂] =
        κ ^ 2 * ((1 - μ₁ ^ 2 * (t ^ 2 / z₁ ^ 2)) * (1 - μ₂ ^ 2 * (t ^ 2 / z₂ ^ 2))) /
          ((μ₁ ^ 2 - t ^ 2 / z₁ ^ 2) * (μ₂ ^ 2 - t ^ 2 / z₂ ^ 2)) ∧
      rankOneMulMonodromyZ (-1) 2 (masterPsi ![μ₁, μ₂] (-1)) m ![t] ![z₁, z₂] =
        (![μ₁, μ₂] m ^ 2 - t ^ 2 / ![z₁, z₂] m ^ 2) /
          (1 - ![μ₁, μ₂] m ^ 2 * (t ^ 2 / ![z₁, z₂] m ^ 2)) := by
  have hs0 : mulShift ![z₁, z₂] 0 (-1) = ![-z₁, z₂] := by ext i; fin_cases i <;> simp
  have hs1 : mulShift ![z₁, z₂] 1 (-1) = ![z₁, -z₂] := by ext i; fin_cases i <;> simp
  refine ⟨by simp [mulMonodromy, hs0], by simp [mulMonodromy, hs1], ?_, ?_⟩
  · rw [masterMonodromyPhi_eq isPrimitiveRoot_neg_one (by decide) 0 ![t] ![z₁, z₂]
      (fun j hj ↦ absurd (Subsingleton.elim j 0) hj)]
    simp [Fin.prod_univ_two]; ring
  · rw [masterMonodromyPsi_eq isPrimitiveRoot_neg_one (by decide) m ![t] ![z₁, z₂]]; simp
end MotivatingExample

end

end Papers.arxiv_2609_17742
