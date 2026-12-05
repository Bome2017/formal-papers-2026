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
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Invariant Discrete Flat Connections, Parallel Transport, and Integral Representations

This module formalizes $k$-resonant $b$-periodic discrete flat connections with additive step $a$
on a complex vector space $V$, their commuting monodromy operators, rank-$1$ discrete flat
connections and canonical parallel transport along integer-step orbits, discrete integrals and
the discrete Stokes formula, and integral representations yielding flat eigensections under the
Bethe ansatz equations. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742
public section
open scoped BigOperators

section ShiftsAndOrbits

variable {r n : ℕ}

/-- Single-coordinate additive shift of a tuple `x : Fin n → ℂ` at index `m` by `c`. -/
def addShift (x : Fin n → ℂ) (m : Fin n) (c : ℂ) : Fin n → ℂ := Function.update x m (x m + c)
theorem addShift_def :
    @addShift n = fun (x : Fin n → ℂ) m c ↦ Function.update x m (x m + c) := by rfl
@[simp] theorem addShift_apply (x : Fin n → ℂ) (m i : Fin n) (c : ℂ) :
    addShift x m c i = if i = m then x m + c else x i := by simp [addShift, Function.update]
theorem addShift_same (x : Fin n → ℂ) (m : Fin n) (c : ℂ) : addShift x m c m = x m + c := by simp
theorem addShift_ne (x : Fin n → ℂ) {m i : Fin n} (h : i ≠ m) (c : ℂ) :
    addShift x m c i = x i := by simp [h]
@[simp] theorem addShift_zero (x : Fin n → ℂ) (m : Fin n) : addShift x m 0 = x := by
  ext i; by_cases h : i = m <;> simp [h]
@[simp] theorem addShift_addShift_same (x : Fin n → ℂ) (m : Fin n) (c₁ c₂ : ℂ) :
    addShift (addShift x m c₁) m c₂ = addShift x m (c₁ + c₂) := by
  ext i; by_cases h : i = m <;> simp [h, add_assoc]
theorem addShift_comm (x : Fin n → ℂ) {l m : Fin n} (h : l ≠ m) (c₁ c₂ : ℂ) :
    addShift (addShift x l c₁) m c₂ = addShift (addShift x m c₂) l c₁ := by
  ext i; by_cases hil : i = l
  · subst hil; simp [h]
  · by_cases him : i = m <;> simp [hil, him, h.symm]

private def partialShift (x : Fin n → ℂ) (u : Fin n → ℤ) (a : ℂ) (k : ℕ) : Fin n → ℂ :=
  fun j ↦ if (j : ℕ) < k then x j + (u j : ℂ) * a else x j
private lemma partialShift_zero (x : Fin n → ℂ) (u : Fin n → ℤ) (a : ℂ) :
    partialShift x u a 0 = x := by ext j; simp [partialShift]
private lemma partialShift_of_le (x : Fin n → ℂ) (u : Fin n → ℤ) (a : ℂ) {k : ℕ} (hk : n ≤ k) :
    partialShift x u a k = fun j ↦ x j + (u j : ℂ) * a := by
  ext j; simp [partialShift, lt_of_lt_of_le j.isLt hk]
private lemma partialShift_succ (x : Fin n → ℂ) (u : Fin n → ℤ) (a : ℂ) {k : ℕ} (hk : k < n) :
    partialShift x u a (k + 1) = addShift (partialShift x u a k) ⟨k, hk⟩ ((u ⟨k, hk⟩ : ℂ) * a) := by
  ext j; by_cases hjk : (j : ℕ) = k
  · have hj : j = ⟨k, hk⟩ := Fin.ext hjk; subst hj; simp [partialShift]
  · have hj : j ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Fin.val h)
    simp [partialShift, hj, le_iff_lt_or_eq, hjk]

/-- A subset `D ⊆ (Fin n → ℂ)` is invariant under coordinate shifts by `± a`. -/
def IsAddShiftInvariant (a : ℂ) (D : Set (Fin n → ℂ)) : Prop :=
  ∀ x ∈ D, ∀ m : Fin n, addShift x m a ∈ D ∧ addShift x m (-a) ∈ D
theorem isAddShiftInvariant_def : @IsAddShiftInvariant n = fun a D ↦
    ∀ x ∈ D, ∀ m : Fin n, addShift x m a ∈ D ∧ addShift x m (-a) ∈ D := by rfl
@[simp] theorem isAddShiftInvariant_iff (a : ℂ) (D : Set (Fin n → ℂ)) : IsAddShiftInvariant a D ↔
    ∀ x ∈ D, ∀ m : Fin n, addShift x m a ∈ D ∧ addShift x m (-a) ∈ D := Iff.rfl
theorem isAddShiftInvariant_univ (a : ℂ) :
    IsAddShiftInvariant a (Set.univ : Set (Fin n → ℂ)) := by simp [IsAddShiftInvariant]

theorem IsAddShiftInvariant.addShift_int {a : ℂ} {D : Set (Fin n → ℂ)}
    (hD : IsAddShiftInvariant a D) {x : Fin n → ℂ} (hx : x ∈ D) (m : Fin n) (z : ℤ) :
    addShift x m ((z : ℂ) * a) ∈ D := by induction z using Int.induction_on with
  | zero => simpa using hx
  | succ k ih => have h := (hD _ ih m).1; rw [addShift_addShift_same] at h; convert h using 2
                 push_cast; ring
  | pred k ih => have h := (hD _ ih m).2; rw [addShift_addShift_same] at h; convert h using 2
                 push_cast; ring
theorem IsAddShiftInvariant.addShift_nat {a : ℂ} {D : Set (Fin n → ℂ)}
    (hD : IsAddShiftInvariant a D) {x : Fin n → ℂ} (hx : x ∈ D) (m : Fin n) (k : ℕ) :
    addShift x m ((k : ℂ) * a) ∈ D := by simpa using hD.addShift_int hx m k

/-- A subset of `(Fin r → ℂ) × (Fin n → ℂ)` invariant under shifts by `± a` in all coordinates. -/
def IsJointAddShiftInvariant (a : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ))) : Prop := ∀ p ∈ D,
  (∀ l : Fin r, (addShift p.1 l a, p.2) ∈ D ∧ (addShift p.1 l (-a), p.2) ∈ D) ∧
  (∀ m : Fin n, (p.1, addShift p.2 m a) ∈ D ∧ (p.1, addShift p.2 m (-a)) ∈ D)
theorem isJointAddShiftInvariant_def : @IsJointAddShiftInvariant r n = fun a D ↦ ∀ p ∈ D,
    (∀ l : Fin r, (addShift p.1 l a, p.2) ∈ D ∧ (addShift p.1 l (-a), p.2) ∈ D) ∧
    (∀ m : Fin n, (p.1, addShift p.2 m a) ∈ D ∧ (p.1, addShift p.2 m (-a)) ∈ D) := by rfl
@[simp] theorem isJointAddShiftInvariant_iff (a : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ))) :
    IsJointAddShiftInvariant a D ↔ ∀ p ∈ D,
      (∀ l : Fin r, (addShift p.1 l a, p.2) ∈ D ∧ (addShift p.1 l (-a), p.2) ∈ D) ∧
      (∀ m : Fin n, (p.1, addShift p.2 m a) ∈ D ∧ (p.1, addShift p.2 m (-a)) ∈ D) := Iff.rfl
theorem isJointAddShiftInvariant_univ (a : ℂ) :
    IsJointAddShiftInvariant a (Set.univ : Set ((Fin r → ℂ) × (Fin n → ℂ))) := by
  simp [IsJointAddShiftInvariant]

/-- Orbit of `x0` under the additive action of `ℤ^n` with step `a`. -/
def addOrbit (a : ℂ) (x0 : Fin n → ℂ) : Set (Fin n → ℂ) :=
  { x | ∃ u : Fin n → ℤ, x = fun i ↦ x0 i + (u i : ℂ) * a }
theorem addOrbit_def :
    @addOrbit n = fun a x0 ↦ { x | ∃ u : Fin n → ℤ, x = fun i ↦ x0 i + (u i : ℂ) * a } := by rfl
@[simp] theorem mem_addOrbit_iff (a : ℂ) (x0 x : Fin n → ℂ) :
    x ∈ addOrbit a x0 ↔ ∃ u : Fin n → ℤ, x = fun i ↦ x0 i + (u i : ℂ) * a := Iff.rfl
theorem mem_addOrbit_self (a : ℂ) (x0 : Fin n → ℂ) : x0 ∈ addOrbit a x0 := ⟨0, by ext i; simp⟩
theorem addShift_int_mem_addOrbit {a : ℂ} {x0 x : Fin n → ℂ} (hx : x ∈ addOrbit a x0)
    (m : Fin n) (z : ℤ) : addShift x m ((z : ℂ) * a) ∈ addOrbit a x0 := by
  rcases hx with ⟨u, rfl⟩; refine ⟨Function.update u m (u m + z), funext fun i ↦ ?_⟩
  by_cases h : i = m <;> simp [h, add_mul, add_assoc]
theorem addShift_mem_addOrbit {a : ℂ} {x0 x : Fin n → ℂ} (hx : x ∈ addOrbit a x0) (m : Fin n) :
    addShift x m a ∈ addOrbit a x0 := by simpa using addShift_int_mem_addOrbit hx m 1
theorem isAddShiftInvariant_addOrbit (a : ℂ) (x0 : Fin n → ℂ) :
    IsAddShiftInvariant a (addOrbit a x0) := fun _ hx m ↦
  ⟨addShift_mem_addOrbit hx m, by simpa using addShift_int_mem_addOrbit hx m (-1)⟩
theorem addOrbit_subset {a : ℂ} {D : Set (Fin n → ℂ)} (hD : IsAddShiftInvariant a D)
    {x0 : Fin n → ℂ} (hx0 : x0 ∈ D) : addOrbit a x0 ⊆ D := by
  rintro x ⟨u, rfl⟩
  suffices ∀ k ≤ n, partialShift x0 u a k ∈ D by
    simpa [partialShift_of_le _ _ _ le_rfl] using this n le_rfl
  intro k hk; induction k with | zero => simpa [partialShift_zero] using hx0 | succ k ih =>
    rw [partialShift_succ _ _ _ hk]
    exact hD.addShift_int (ih (Nat.le_of_succ_le hk)) ⟨k, hk⟩ (u ⟨k, hk⟩)
theorem addOrbit_eq_of_mem {a : ℂ} {x0 x1 : Fin n → ℂ} (h : x1 ∈ addOrbit a x0) :
    addOrbit a x1 = addOrbit a x0 := by
  ext y; rcases h with ⟨u, rfl⟩
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨u + v, by subst hv; ext i; simp [add_mul, add_assoc]⟩,
    fun ⟨w, hw⟩ ↦ ⟨w - u, by subst hw; ext i; simp [sub_mul]⟩⟩

/-- Joint orbit of `(s0, x0)` under the additive action of `ℤ^r × ℤ^n` with step `a`. -/
def addJointOrbit (a : ℂ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) :
    Set ((Fin r → ℂ) × (Fin n → ℂ)) := { p | p.1 ∈ addOrbit a s0 ∧ p.2 ∈ addOrbit a x0 }
theorem addJointOrbit_def :
    @addJointOrbit r n = fun a s0 x0 ↦ { p | p.1 ∈ addOrbit a s0 ∧ p.2 ∈ addOrbit a x0 } := by rfl
@[simp] theorem mem_addJointOrbit_iff (a : ℂ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ)
    (p : (Fin r → ℂ) × (Fin n → ℂ)) :
    p ∈ addJointOrbit a s0 x0 ↔ p.1 ∈ addOrbit a s0 ∧ p.2 ∈ addOrbit a x0 := Iff.rfl
theorem mem_addJointOrbit_self (a : ℂ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) :
    (s0, x0) ∈ addJointOrbit a s0 x0 := ⟨mem_addOrbit_self a s0, mem_addOrbit_self a x0⟩
theorem isJointAddShiftInvariant_addJointOrbit (a : ℂ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) :
    IsJointAddShiftInvariant a (addJointOrbit a s0 x0) := fun _ hp ↦
  ⟨fun l ↦ ⟨⟨addShift_mem_addOrbit hp.1 l, hp.2⟩,
      ⟨by simpa using addShift_int_mem_addOrbit hp.1 l (-1), hp.2⟩⟩,
   fun m ↦ ⟨⟨hp.1, addShift_mem_addOrbit hp.2 m⟩,
      ⟨hp.1, by simpa using addShift_int_mem_addOrbit hp.2 m (-1)⟩⟩⟩
theorem addJointOrbit_subset {a : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
    (hD : IsJointAddShiftInvariant a D) {s0 : Fin r → ℂ} {x0 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) : addJointOrbit a s0 x0 ⊆ D := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  have hsD : (s, x0) ∈ D := addOrbit_subset (D := { s' | (s', x0) ∈ D })
    (fun s' hs' l ↦ (hD (s', x0) hs').1 l) hp0 hs
  exact addOrbit_subset (D := { x' | (s, x') ∈ D }) (fun x' hx' m ↦ (hD (s, x') hx').2 m) hsD hx
theorem addJointOrbit_eq_of_mem {a : ℂ} {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (h : (s1, x1) ∈ addJointOrbit a s0 x0) : addJointOrbit a s1 x1 = addJointOrbit a s0 x0 := by
  ext ⟨s, x⟩; simp [addOrbit_eq_of_mem h.1, addOrbit_eq_of_mem h.2]

end ShiftsAndOrbits

section DiscreteFlatConnection
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
/-- A `b`-periodic discrete flat connection with additive step `a` on a domain `D`. -/
structure IsAddFlatConnOn (a b : ℂ) (D : Set (Fin n → ℂ))
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) : Prop where
  flat : ∀ x ∈ D, ∀ l m : Fin n, L m (addShift x l a) * L l x = L l (addShift x m a) * L m x
  per : ∀ x ∈ D, ∀ l m : Fin n, L l (addShift x m b) = L l x
theorem isAddFlatConnOn_iff (a b : ℂ) (D : Set (Fin n → ℂ))
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) : IsAddFlatConnOn a b D L ↔
      (∀ x ∈ D, ∀ l m : Fin n, L m (addShift x l a) * L l x = L l (addShift x m a) * L m x) ∧
      (∀ x ∈ D, ∀ l m : Fin n, L l (addShift x m b) = L l x) :=
  ⟨fun h ↦ ⟨h.flat, h.per⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
/-- Global `b`-periodic discrete flat connection with additive step `a`. -/
def IsAddFlatConn (a b : ℂ) (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) : Prop :=
  IsAddFlatConnOn a b Set.univ L
theorem isAddFlatConn_def :
    @IsAddFlatConn V _ _ n = fun a b L ↦ IsAddFlatConnOn a b Set.univ L := by rfl
theorem isAddFlatConn_iff (a b : ℂ) (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) :
    IsAddFlatConn a b L ↔ (∀ x : Fin n → ℂ, ∀ l m : Fin n,
      L m (addShift x l a) * L l x = L l (addShift x m a) * L m x) ∧
      (∀ x : Fin n → ℂ, ∀ l m : Fin n, L l (addShift x m b) = L l x) := by
  simp [IsAddFlatConn, isAddFlatConnOn_iff]
/-- A flat section of a discrete connection on a domain `D`. -/
def IsAddFlatSectionOn (a : ℂ) (D : Set (Fin n → ℂ))
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (I : (Fin n → ℂ) → V) : Prop :=
  ∀ x ∈ D, ∀ l : Fin n, I (addShift x l a) = (L l x : V →ₗ[ℂ] V) (I x)
theorem isAddFlatSectionOn_def : @IsAddFlatSectionOn V _ _ n = fun a D L I ↦
    ∀ x ∈ D, ∀ l : Fin n, I (addShift x l a) = (L l x : V →ₗ[ℂ] V) (I x) := by rfl
@[simp] theorem isAddFlatSectionOn_iff (a : ℂ) (D : Set (Fin n → ℂ))
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (I : (Fin n → ℂ) → V) :
    IsAddFlatSectionOn a D L I ↔
      ∀ x ∈ D, ∀ l : Fin n, I (addShift x l a) = (L l x : V →ₗ[ℂ] V) (I x) := Iff.rfl
/-- A global flat section of a discrete connection. -/
def IsAddFlatSection (a : ℂ) (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (I : (Fin n → ℂ) → V) : Prop := IsAddFlatSectionOn a Set.univ L I
theorem isAddFlatSection_def :
    @IsAddFlatSection V _ _ n = fun a L I ↦ IsAddFlatSectionOn a Set.univ L I := by rfl
@[simp] theorem isAddFlatSection_iff (a : ℂ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (I : (Fin n → ℂ) → V) :
    IsAddFlatSection a L I ↔ ∀ x : Fin n → ℂ, ∀ l : Fin n,
      I (addShift x l a) = (L l x : V →ₗ[ℂ] V) (I x) := by simp [IsAddFlatSection]
/-- Ordered `k`-step monodromy operator `L_m(x_m + (k-1)a) ⋯ L_m(x_m + a) L_m(x)`. -/
def addMonodromy (a : ℂ) : ℕ → (Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) →
      Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V
  | 0, _, _, _ => 1
  | k + 1, L, m, x => L m (addShift x m ((k : ℂ) * a)) * addMonodromy a k L m x
@[simp] theorem addMonodromy_zero (a : ℂ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (x : Fin n → ℂ) :
    addMonodromy a 0 L m x = 1 := by rfl
@[simp] theorem addMonodromy_succ (a : ℂ) (k : ℕ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (x : Fin n → ℂ) :
    addMonodromy a (k + 1) L m x =
      L m (addShift x m ((k : ℂ) * a)) * addMonodromy a k L m x := by rfl
theorem addMonodromy_succ_left (a : ℂ) (k : ℕ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (x : Fin n → ℂ) :
    addMonodromy a (k + 1) L m x = addMonodromy a k L m (addShift x m a) * L m x := by
  induction k with | zero => simp | succ k ih =>
    rw [addMonodromy_succ, ih, addMonodromy_succ, ← mul_assoc, addShift_addShift_same,
      show ((k + 1 : ℕ) : ℂ) * a = a + (k : ℂ) * a by push_cast; ring]
/-- Truncated ordered monodromy product `L_m(x_m + (k-1)a) ⋯ L_m(x_m + j a)`. -/
def addMonodromyFrom (a : ℂ) (k j : ℕ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (m : Fin n) (x : Fin n → ℂ) : LinearMap.GeneralLinearGroup ℂ V :=
  addMonodromy a (k - j) L m (addShift x m ((j : ℂ) * a))
theorem addMonodromyFrom_def : @addMonodromyFrom V _ _ n = fun a k j L m x ↦
    addMonodromy a (k - j) L m (addShift x m ((j : ℂ) * a)) := by rfl
theorem addMonodromyFrom_apply (a : ℂ) (k j : ℕ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (x : Fin n → ℂ) :
    addMonodromyFrom a k j L m x =
      addMonodromy a (k - j) L m (addShift x m ((j : ℂ) * a)) := by rfl
@[simp] theorem addMonodromyFrom_self (a : ℂ) (k : ℕ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (x : Fin n → ℂ) :
    addMonodromyFrom a k k L m x = 1 := by simp [addMonodromyFrom]
@[simp] theorem addMonodromyFrom_zero (a : ℂ) (k : ℕ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V) (m : Fin n) (x : Fin n → ℂ) :
    addMonodromyFrom a k 0 L m x = addMonodromy a k L m x := by simp [addMonodromyFrom]

section MonodromyProps
variable {a b : ℂ} {D : Set (Fin n → ℂ)}
  {L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}

/-- Monodromy operators of a `b`-periodic discrete flat connection are `b`-periodic on `D`. -/
theorem addMonodromy_periodic_on (hD : IsAddShiftInvariant a D) (hL : IsAddFlatConnOn a b D L)
    (k : ℕ) (l m : Fin n) {x : Fin n → ℂ} (hx : x ∈ D) :
    addMonodromy a k L l (addShift x m b) = addMonodromy a k L l x := by
  induction k with | zero => rfl | succ k ih =>
    rw [addMonodromy_succ, addMonodromy_succ, ih]; congr 1
    have hxk : addShift x l ((k : ℂ) * a) ∈ D := hD.addShift_nat hx l k; by_cases hlm : l = m
    · subst hlm; rw [addShift_addShift_same, add_comm, ← addShift_addShift_same]
      exact hL.per _ hxk l l
    · rw [addShift_comm x (Ne.symm hlm)]; exact hL.per _ hxk l m
/-- Global `b`-periodicity of monodromy operators. -/
theorem addMonodromy_periodic (hL : IsAddFlatConn a b L) (k : ℕ) (l m : Fin n) (x : Fin n → ℂ) :
    addMonodromy a k L l (addShift x m b) = addMonodromy a k L l x :=
  addMonodromy_periodic_on (isAddShiftInvariant_univ a) hL k l m (Set.mem_univ x)
private theorem addMonodromy_shift_mul_aux (hD : IsAddShiftInvariant a D)
    (hL : IsAddFlatConnOn a b D L) (j : ℕ) {l m : Fin n} (hlm : l ≠ m)
    {x : Fin n → ℂ} (hx : x ∈ D) :
    addMonodromy a j L l (addShift x m a) * L m x =
      L m (addShift x l ((j : ℂ) * a)) * addMonodromy a j L l x := by
  induction j with | zero => simp | succ j ih =>
    rw [addMonodromy_succ, mul_assoc, ih, ← mul_assoc, addShift_comm x (Ne.symm hlm),
      ← hL.flat _ (hD.addShift_nat hx l j) l m, mul_assoc, addShift_addShift_same,
      show (j : ℂ) * a + a = ((j + 1 : ℕ) : ℂ) * a by push_cast; ring, addMonodromy_succ]
/-- Intertwining relation `\tilde L_l(x_m + a) L_m(x) = L_m(x) \tilde L_l(x)` on `D`. -/
theorem addMonodromy_shift_mul_on (hD : IsAddShiftInvariant a D) (hL : IsAddFlatConnOn a b D L)
    {k : ℕ} (hb : b = (k : ℂ) * a) (l m : Fin n) {x : Fin n → ℂ} (hx : x ∈ D) :
    addMonodromy a k L l (addShift x m a) * L m x = L m x * addMonodromy a k L l x := by
  by_cases hlm : l = m
  · subst hlm; rw [← addMonodromy_succ_left, addMonodromy_succ, ← hb, hL.per x hx l l]
  · rw [addMonodromy_shift_mul_aux hD hL k hlm hx, ← hb, hL.per x hx m l]
/-- Global intertwining relation for monodromy operators. -/
theorem addMonodromy_shift_mul (hL : IsAddFlatConn a b L) {k : ℕ} (hb : b = (k : ℂ) * a)
    (l m : Fin n) (x : Fin n → ℂ) :
    addMonodromy a k L l (addShift x m a) * L m x = L m x * addMonodromy a k L l x :=
  addMonodromy_shift_mul_on (isAddShiftInvariant_univ a) hL hb l m (Set.mem_univ x)
/-- Monodromy operators of a `k`-resonant `b`-periodic discrete flat connection commute on `D`. -/
theorem addMonodromy_comm_on (hD : IsAddShiftInvariant a D) (hL : IsAddFlatConnOn a b D L)
    {k : ℕ} (hb : b = (k : ℂ) * a) (l m : Fin n) {x : Fin n → ℂ} (hx : x ∈ D) :
    addMonodromy a k L l x * addMonodromy a k L m x =
      addMonodromy a k L m x * addMonodromy a k L l x := by
  suffices ∀ j : ℕ, addMonodromy a k L l (addShift x m ((j : ℂ) * a)) * addMonodromy a j L m x =
      addMonodromy a j L m x * addMonodromy a k L l x by
    have h := this k; rwa [← hb, addMonodromy_periodic_on hD hL k l m hx] at h
  intro j; induction j with | zero => simp | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℂ) * a = (j : ℂ) * a + a by push_cast; ring, ← addShift_addShift_same,
      addMonodromy_succ, ← mul_assoc,
      addMonodromy_shift_mul_on hD hL hb l m (hD.addShift_nat hx m j), mul_assoc, ih, ← mul_assoc]
/-- Global commutativity of monodromy operators. -/
theorem addMonodromy_comm (hL : IsAddFlatConn a b L) {k : ℕ} (hb : b = (k : ℂ) * a)
    (l m : Fin n) (x : Fin n → ℂ) : addMonodromy a k L l x * addMonodromy a k L m x =
      addMonodromy a k L m x * addMonodromy a k L l x :=
  addMonodromy_comm_on (isAddShiftInvariant_univ a) hL hb l m (Set.mem_univ x)
/-- Applying a monodromy operator preserves flat sections on `D`. -/
theorem isAddFlatSectionOn_addMonodromy (hD : IsAddShiftInvariant a D)
    (hL : IsAddFlatConnOn a b D L) {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin n)
    {I : (Fin n → ℂ) → V} (hI : IsAddFlatSectionOn a D L I) :
    IsAddFlatSectionOn a D L (fun x ↦ (addMonodromy a k L l x : V →ₗ[ℂ] V) (I x)) := by
  intro x hx m; dsimp only; rw [hI x hx m]
  have hmul := congrArg (fun g : LinearMap.GeneralLinearGroup ℂ V ↦ (g : V →ₗ[ℂ] V) (I x))
    (addMonodromy_shift_mul_on hD hL hb l m hx)
  simpa [Units.val_mul, mul_apply_eq_comp] using hmul
/-- Applying a monodromy operator preserves global flat sections. -/
theorem isAddFlatSection_addMonodromy (hL : IsAddFlatConn a b L) {k : ℕ} (hb : b = (k : ℂ) * a)
    (l : Fin n) {I : (Fin n → ℂ) → V} (hI : IsAddFlatSection a L I) :
    IsAddFlatSection a L (fun x ↦ (addMonodromy a k L l x : V →ₗ[ℂ] V) (I x)) :=
  isAddFlatSectionOn_addMonodromy (isAddShiftInvariant_univ a) hL hb l hI
end MonodromyProps
end DiscreteFlatConnection

section RankOneConnection
variable {r n : ℕ}
/-- A `b`-periodic discrete flat connection of rank `1` with step `a` on a domain `D`. -/
structure IsRankOneAddFlatConnOn (a b : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ)))
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) : Prop where
  phi_ne_zero : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, φ l s x ≠ 0
  psi_ne_zero : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, ψ m s x ≠ 0
  phi_per_s : ∀ s x, (s, x) ∈ D → ∀ l i : Fin r, φ l (addShift s i b) x = φ l s x
  phi_per_x : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, ∀ m : Fin n, φ l s (addShift x m b) = φ l s x
  psi_per_s : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, ∀ i : Fin r, ψ m (addShift s i b) x = ψ m s x
  psi_per_x : ∀ s x, (s, x) ∈ D → ∀ m j : Fin n, ψ m s (addShift x j b) = ψ m s x
  phi_phi : ∀ s x, (s, x) ∈ D → ∀ l i : Fin r,
    φ l (addShift s i a) x * φ i s x = φ i (addShift s l a) x * φ l s x
  psi_psi : ∀ s x, (s, x) ∈ D → ∀ m j : Fin n,
    ψ m s (addShift x j a) * ψ j s x = ψ j s (addShift x m a) * ψ m s x
  psi_phi : ∀ s x, (s, x) ∈ D → ∀ i : Fin r, ∀ m : Fin n,
    ψ m (addShift s i a) x * φ i s x = φ i s (addShift x m a) * ψ m s x
/-- Global `b`-periodic discrete flat connection of rank `1` with step `a`. -/
def IsRankOneAddFlatConn (a b : ℂ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) : Prop := IsRankOneAddFlatConnOn a b Set.univ φ ψ
theorem isRankOneAddFlatConn_def :
    @IsRankOneAddFlatConn r n = fun a b φ ψ ↦ IsRankOneAddFlatConnOn a b Set.univ φ ψ := by rfl
/-- Rank-`1` monodromy function `\tilde \phi_l(s; x)` in the `s_l`-direction. -/
def rankOneMonodromyS (a : ℂ) (k : ℕ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, φ l (addShift s l ((j : ℂ) * a)) x
theorem rankOneMonodromyS_def : @rankOneMonodromyS r n = fun a k φ l s x ↦
    ∏ j ∈ Finset.range k, φ l (addShift s l ((j : ℂ) * a)) x := by rfl
theorem rankOneMonodromyS_apply (a : ℂ) (k : ℕ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) : rankOneMonodromyS a k φ l s x =
      ∏ j ∈ Finset.range k, φ l (addShift s l ((j : ℂ) * a)) x := by rfl
/-- Rank-`1` monodromy function `\tilde \psi_m(s; x)` in the `x_m`-direction. -/
def rankOneMonodromyX (a : ℂ) (k : ℕ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, ψ m s (addShift x m ((j : ℂ) * a))
theorem rankOneMonodromyX_def : @rankOneMonodromyX r n = fun a k ψ m s x ↦
    ∏ j ∈ Finset.range k, ψ m s (addShift x m ((j : ℂ) * a)) := by rfl
theorem rankOneMonodromyX_apply (a : ℂ) (k : ℕ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) : rankOneMonodromyX a k ψ m s x =
      ∏ j ∈ Finset.range k, ψ m s (addShift x m ((j : ℂ) * a)) := by rfl

private def splitSX (p : Fin (r + n) → ℂ) : (Fin r → ℂ) × (Fin n → ℂ) :=
  (fun i ↦ p (Fin.castAdd n i), fun m ↦ p (Fin.natAdd r m))
private def combineConn (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) : Fin (r + n) → (Fin (r + n) → ℂ) → ℂ :=
  Fin.addCases (fun l p ↦ φ l (splitSX p).1 (splitSX p).2)
    (fun m p ↦ ψ m (splitSX p).1 (splitSX p).2)
private lemma splitSX_append (s : Fin r → ℂ) (x : Fin n → ℂ) :
    splitSX (Fin.append s x) = (s, x) := by ext i <;> simp [splitSX]
private lemma append_splitSX (p : Fin (r + n) → ℂ) :
    Fin.append (splitSX p).1 (splitSX p).2 = p := by
  ext i; exact Fin.addCases (fun _ ↦ by simp [splitSX]) (fun _ ↦ by simp [splitSX]) i
private lemma addShift_append_left (s : Fin r → ℂ) (x : Fin n → ℂ) (l : Fin r) (c : ℂ) :
    addShift (Fin.append s x) (Fin.castAdd n l) c = Fin.append (addShift s l c) x := by
  ext i; refine Fin.addCases (fun j ↦ by by_cases h : j = l <;> simp [h]) (fun m ↦ ?_) i
  simp [Fin.ext_iff, Nat.ne_of_gt (lt_of_lt_of_le l.isLt (Nat.le_add_right r m.1))]
private lemma addShift_append_right (s : Fin r → ℂ) (x : Fin n → ℂ) (m : Fin n) (c : ℂ) :
    addShift (Fin.append s x) (Fin.natAdd r m) c = Fin.append s (addShift x m c) := by
  ext i; refine Fin.addCases (fun l ↦ ?_) (fun j ↦ by by_cases h : j = m <;> simp [h]) i
  simp [Fin.ext_iff, Nat.ne_of_lt (lt_of_lt_of_le l.isLt (Nat.le_add_right r m.1))]

section CombineConn
variable {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}

private lemma isAddShiftInvariant_splitSX (hD : IsJointAddShiftInvariant a D) :
    IsAddShiftInvariant a (splitSX ⁻¹' D) := fun p hp k ↦ by
  rw [← append_splitSX p]; refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) k
  · simp only [Set.mem_preimage, addShift_append_left, splitSX_append]; exact (hD _ hp).1 l
  · simp only [Set.mem_preimage, addShift_append_right, splitSX_append]; exact (hD _ hp).2 m
private lemma combineConn_ne_zero (h : IsRankOneAddFlatConnOn a b D φ ψ)
    {p : Fin (r + n) → ℂ} (hp : splitSX p ∈ D) (i : Fin (r + n)) : combineConn φ ψ i p ≠ 0 := by
  refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) i
  · simpa [combineConn] using h.phi_ne_zero (splitSX p).1 (splitSX p).2 hp l
  · simpa [combineConn] using h.psi_ne_zero (splitSX p).1 (splitSX p).2 hp m
private lemma combineConn_per (h : IsRankOneAddFlatConnOn a b D φ ψ) {p : Fin (r + n) → ℂ}
    (hp : splitSX p ∈ D) (i j : Fin (r + n)) :
    combineConn φ ψ i (addShift p j b) = combineConn φ ψ i p := by
  set sx := splitSX p; rw [← append_splitSX p]
  refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) i <;>
    refine Fin.addCases (fun l' ↦ ?_) (fun m' ↦ ?_) j
  · simpa [combineConn, addShift_append_left, splitSX_append] using h.phi_per_s sx.1 sx.2 hp l l'
  · simpa [combineConn, addShift_append_right, splitSX_append] using h.phi_per_x sx.1 sx.2 hp l m'
  · simpa [combineConn, addShift_append_left, splitSX_append] using h.psi_per_s sx.1 sx.2 hp m l'
  · simpa [combineConn, addShift_append_right, splitSX_append] using h.psi_per_x sx.1 sx.2 hp m m'
private lemma combineConn_flat (h : IsRankOneAddFlatConnOn a b D φ ψ) {p : Fin (r + n) → ℂ}
    (hp : splitSX p ∈ D) (i j : Fin (r + n)) :
    combineConn φ ψ j (addShift p i a) * combineConn φ ψ i p =
      combineConn φ ψ i (addShift p j a) * combineConn φ ψ j p := by
  set sx := splitSX p; rw [← append_splitSX p]
  refine Fin.addCases (fun l ↦ ?_) (fun m ↦ ?_) i <;>
    refine Fin.addCases (fun l' ↦ ?_) (fun m' ↦ ?_) j
  · simpa [combineConn, addShift_append_left, splitSX_append] using h.phi_phi sx.1 sx.2 hp l' l
  · simpa [combineConn, addShift_append_left, addShift_append_right, splitSX_append] using
      h.psi_phi sx.1 sx.2 hp l m'
  · simpa [combineConn, addShift_append_left, addShift_append_right, splitSX_append] using
      (h.psi_phi sx.1 sx.2 hp l' m).symm
  · simpa [combineConn, addShift_append_right, splitSX_append] using h.psi_psi sx.1 sx.2 hp m' m
end CombineConn

private lemma scalarMonodromy_shift_on {N : ℕ} {a b : ℂ} {D : Set (Fin N → ℂ)}
    {θ : Fin N → (Fin N → ℂ) → ℂ} (hD : IsAddShiftInvariant a D)
    (hne : ∀ y ∈ D, ∀ i, θ i y ≠ 0) (hper : ∀ y ∈ D, ∀ i j, θ i (addShift y j b) = θ i y)
    (hflat : ∀ y ∈ D, ∀ i j, θ j (addShift y i a) * θ i y = θ i (addShift y j a) * θ j y)
    {k : ℕ} (hb : b = (k : ℂ) * a) (l m : Fin N) {y : Fin N → ℂ} (hy : y ∈ D) :
    ∏ j ∈ Finset.range k, θ l (addShift (addShift y m a) l ((j : ℂ) * a)) =
      ∏ j ∈ Finset.range k, θ l (addShift y l ((j : ℂ) * a)) := by
  apply mul_right_cancel₀ (hne y hy m); by_cases hlm : l = m
  · subst hlm
    have h1 : (∏ j ∈ Finset.range k, θ l (addShift (addShift y l a) l ((j : ℂ) * a))) * θ l y =
        ∏ j ∈ Finset.range (k + 1), θ l (addShift y l ((j : ℂ) * a)) := by
      rw [Finset.prod_range_succ']; simp only [Nat.cast_zero, zero_mul, addShift_zero]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ by
        rw [addShift_addShift_same]; congr 2; push_cast; ring
    rw [h1, Finset.prod_range_succ, ← hb, hper y hy l l, mul_comm]
  · suffices ∀ t : ℕ,
        (∏ j ∈ Finset.range t, θ l (addShift (addShift y m a) l ((j : ℂ) * a))) * θ m y =
          θ m (addShift y l ((t : ℂ) * a)) *
            ∏ j ∈ Finset.range t, θ l (addShift y l ((j : ℂ) * a)) by
      have h := this k; rw [← hb, hper y hy m l] at h; rw [h, mul_comm]
    intro t; induction t with | zero => simp | succ t ih =>
      have hstep : θ l (addShift (addShift y l ((t : ℂ) * a)) m a) *
          θ m (addShift y l ((t : ℂ) * a)) =
          θ m (addShift y l (((t + 1 : ℕ) : ℂ) * a)) * θ l (addShift y l ((t : ℂ) * a)) := by
        rw [← hflat _ (hD.addShift_nat hy l t) l m, addShift_addShift_same,
          show (t : ℂ) * a + a = ((t + 1 : ℕ) : ℂ) * a by push_cast; ring]
      rw [Finset.prod_range_succ, mul_right_comm, ih, addShift_comm y (Ne.symm hlm),
        Finset.prod_range_succ, mul_right_comm, mul_comm (θ m _) (θ l _), hstep]; ring

section RankOneMonodromyProps
variable {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}

private lemma combineConn_monodromy_shift (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a)
    (i j : Fin (r + n)) {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) :
    ∏ t ∈ Finset.range k,
        combineConn φ ψ i (addShift (addShift (Fin.append s x) j a) i ((t : ℂ) * a)) =
      ∏ t ∈ Finset.range k, combineConn φ ψ i (addShift (Fin.append s x) i ((t : ℂ) * a)) :=
  scalarMonodromy_shift_on (isAddShiftInvariant_splitSX hD)
    (fun _ hy ↦ combineConn_ne_zero h hy) (fun _ hy ↦ combineConn_per h hy)
    (fun _ hy ↦ combineConn_flat h hy) hb i j (by simpa [splitSX_append] using hp)

/-- `a`-periodicity of `\tilde \phi_l(s; x)` in `s` on `D`. -/
theorem rankOneMonodromyS_shift_s_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a) (l i : Fin r)
    {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) :
    rankOneMonodromyS a k φ l (addShift s i a) x = rankOneMonodromyS a k φ l s x := by
  simpa [rankOneMonodromyS, combineConn, addShift_append_left, splitSX_append] using
    combineConn_monodromy_shift hD h hb (Fin.castAdd n l) (Fin.castAdd n i) hp
/-- Global `a`-periodicity of `\tilde \phi_l(s; x)` in `s`. -/
theorem rankOneMonodromyS_shift_s (h : IsRankOneAddFlatConn a b φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a)
    (l i : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneMonodromyS a k φ l (addShift s i a) x = rankOneMonodromyS a k φ l s x :=
  rankOneMonodromyS_shift_s_on (isJointAddShiftInvariant_univ a) h hb l i (Set.mem_univ _)
/-- `a`-periodicity of `\tilde \phi_l(s; x)` in `x` on `D`. -/
theorem rankOneMonodromyS_shift_x_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin r) (m : Fin n)
    {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) :
    rankOneMonodromyS a k φ l s (addShift x m a) = rankOneMonodromyS a k φ l s x := by
  simpa [rankOneMonodromyS, combineConn, addShift_append_left, addShift_append_right,
    splitSX_append] using combineConn_monodromy_shift hD h hb (Fin.castAdd n l) (Fin.natAdd r m) hp
/-- Global `a`-periodicity of `\tilde \phi_l(s; x)` in `x`. -/
theorem rankOneMonodromyS_shift_x (h : IsRankOneAddFlatConn a b φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a)
    (l : Fin r) (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneMonodromyS a k φ l s (addShift x m a) = rankOneMonodromyS a k φ l s x :=
  rankOneMonodromyS_shift_x_on (isJointAddShiftInvariant_univ a) h hb l m (Set.mem_univ _)
/-- `a`-periodicity of `\tilde \psi_m(s; x)` in `s` on `D`. -/
theorem rankOneMonodromyX_shift_s_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a) (m : Fin n) (i : Fin r)
    {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) :
    rankOneMonodromyX a k ψ m (addShift s i a) x = rankOneMonodromyX a k ψ m s x := by
  simpa [rankOneMonodromyX, combineConn, addShift_append_left, addShift_append_right,
    splitSX_append] using combineConn_monodromy_shift hD h hb (Fin.natAdd r m) (Fin.castAdd n i) hp
/-- Global `a`-periodicity of `\tilde \psi_m(s; x)` in `s`. -/
theorem rankOneMonodromyX_shift_s (h : IsRankOneAddFlatConn a b φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a)
    (m : Fin n) (i : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneMonodromyX a k ψ m (addShift s i a) x = rankOneMonodromyX a k ψ m s x :=
  rankOneMonodromyX_shift_s_on (isJointAddShiftInvariant_univ a) h hb m i (Set.mem_univ _)
/-- `a`-periodicity of `\tilde \psi_m(s; x)` in `x` on `D`. -/
theorem rankOneMonodromyX_shift_x_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a) (m j : Fin n)
    {s : Fin r → ℂ} {x : Fin n → ℂ} (hp : (s, x) ∈ D) :
    rankOneMonodromyX a k ψ m s (addShift x j a) = rankOneMonodromyX a k ψ m s x := by
  simpa [rankOneMonodromyX, combineConn, addShift_append_right, splitSX_append] using
    combineConn_monodromy_shift hD h hb (Fin.natAdd r m) (Fin.natAdd r j) hp
/-- Global `a`-periodicity of `\tilde \psi_m(s; x)` in `x`. -/
theorem rankOneMonodromyX_shift_x (h : IsRankOneAddFlatConn a b φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a)
    (m j : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneMonodromyX a k ψ m s (addShift x j a) = rankOneMonodromyX a k ψ m s x :=
  rankOneMonodromyX_shift_x_on (isJointAddShiftInvariant_univ a) h hb m j (Set.mem_univ _)

private lemma eq_on_jointOrbit_of_shift {α : Type*} {f : (Fin r → ℂ) → (Fin n → ℂ) → α}
    (hD : IsJointAddShiftInvariant a D)
    (hfs : ∀ s x, (s, x) ∈ D → ∀ i, f (addShift s i a) x = f s x)
    (hfx : ∀ s x, (s, x) ∈ D → ∀ m, f s (addShift x m a) = f s x)
    {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) : f s1 x1 = f s0 x0 := by
  have hS : IsJointAddShiftInvariant a { p | p ∈ D ∧ f p.1 p.2 = f s0 x0 } := by
    rintro ⟨s, x⟩ ⟨hp, hfp⟩
    refine ⟨fun i ↦ ⟨⟨(hD _ hp).1 i |>.1, (hfs s x hp i).trans hfp⟩,
      ⟨(hD _ hp).1 i |>.2, ?_⟩⟩, fun m ↦ ⟨⟨(hD _ hp).2 m |>.1, (hfx s x hp m).trans hfp⟩,
      ⟨(hD _ hp).2 m |>.2, ?_⟩⟩⟩
    · have h1 := hfs _ x ((hD _ hp).1 i).2 i
      rw [addShift_addShift_same, neg_add_cancel, addShift_zero] at h1; exact h1.symm.trans hfp
    · have h1 := hfx s _ ((hD _ hp).2 m).2 m
      rw [addShift_addShift_same, neg_add_cancel, addShift_zero] at h1; exact h1.symm.trans hfp
  exact (addJointOrbit_subset hS ⟨hp0, rfl⟩ hp1).2
/-- `\tilde \phi_l(s; x)` is constant on every joint orbit inside `D`. -/
theorem rankOneMonodromyS_eq_on_orbit (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin r)
    {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    rankOneMonodromyS a k φ l s1 x1 = rankOneMonodromyS a k φ l s0 x0 :=
  eq_on_jointOrbit_of_shift hD (fun _ _ hp i ↦ rankOneMonodromyS_shift_s_on hD h hb l i hp)
    (fun _ _ hp m ↦ rankOneMonodromyS_shift_x_on hD h hb l m hp) hp0 hp1
/-- `\tilde \psi_m(s; x)` is constant on every joint orbit inside `D`. -/
theorem rankOneMonodromyX_eq_on_orbit (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a) (m : Fin n)
    {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) :
    rankOneMonodromyX a k ψ m s1 x1 = rankOneMonodromyX a k ψ m s0 x0 :=
  eq_on_jointOrbit_of_shift hD (fun _ _ hp i ↦ rankOneMonodromyX_shift_s_on hD h hb m i hp)
    (fun _ _ hp j ↦ rankOneMonodromyX_shift_x_on hD h hb m j hp) hp0 hp1

end RankOneMonodromyProps

end RankOneConnection

section ParallelTransportAndStokes

private noncomputable def stepProdZ (f : ℤ → ℂ) : ℤ → ℂ
  | Int.ofNat m => ∏ j ∈ Finset.range m, f (j : ℤ)
  | Int.negSucc m => (∏ j ∈ Finset.range (m + 1), f (-((j + 1 : ℕ) : ℤ)))⁻¹
private lemma stepProdZ_zero (f : ℤ → ℂ) : stepProdZ f 0 = 1 := by simp [stepProdZ]
private lemma stepProdZ_ne_zero {f : ℤ → ℂ} (hf : ∀ z, f z ≠ 0) (d : ℤ) : stepProdZ f d ≠ 0 := by
  cases d with
  | ofNat m => exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hf _
  | negSucc m => exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hf _)
private lemma stepProdZ_add_one {f : ℤ → ℂ} (hf : ∀ z, f z ≠ 0) (d : ℤ) :
    stepProdZ f (d + 1) = f d * stepProdZ f d := by cases d with
  | ofNat m => change stepProdZ f ((m + 1 : ℕ) : ℤ) = f (m : ℤ) * stepProdZ f (m : ℤ)
               simp [stepProdZ, Finset.prod_range_succ, mul_comm]
  | negSucc m => cases m with
    | zero => rw [show Int.negSucc 0 + 1 = 0 from rfl, stepProdZ_zero]
              simp [stepProdZ, mul_inv_cancel₀ (hf (-1))]
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      simp only [stepProdZ, Finset.prod_range_succ, mul_inv]
      rw [show Int.negSucc (m + 1) = -((m + 1 + 1 : ℕ) : ℤ) by omega]
      have hne : f (-((m + 1 + 1 : ℕ) : ℤ)) ≠ 0 := hf _; field_simp [hne]

section CoordTransport
variable {N : ℕ} {a : ℂ} {D : Set (Fin N → ℂ)} {θ : Fin N → (Fin N → ℂ) → ℂ}
private noncomputable def coordTransportZ (a : ℂ) (θ : Fin N → (Fin N → ℂ) → ℂ)
    (y : Fin N → ℂ) (u : Fin N → ℤ) : ℂ :=
  ∏ i : Fin N, stepProdZ (fun d ↦ θ i (addShift (partialShift y u a i.1) i ((d : ℂ) * a))) (u i)
private lemma partialShift_mem (hD : IsAddShiftInvariant a D) {y : Fin N → ℂ} (hy : y ∈ D)
    (u : Fin N → ℤ) (k : ℕ) : partialShift y u a k ∈ D := addOrbit_subset hD hy
  ⟨fun j ↦ if (j : ℕ) < k then u j else 0, by
    ext j; by_cases h : (j : ℕ) < k <;> simp [partialShift, h]⟩
private lemma partialShift_update_add_one_of_le (y : Fin N → ℂ) (u : Fin N → ℤ) (a : ℂ)
    (m : Fin N) {k : ℕ} (hk : k ≤ m.1) :
    partialShift y (Function.update u m (u m + 1)) a k = partialShift y u a k := by
  ext j; by_cases hj : (j : ℕ) < k
  · simp [partialShift, hj, show j ≠ m from fun h ↦ by subst h; omega]
  · simp [partialShift, hj]
private lemma partialShift_update_add_one_of_lt (y : Fin N → ℂ) (u : Fin N → ℤ) (a : ℂ)
    (m : Fin N) {k : ℕ} (hk : m.1 < k) :
    partialShift y (Function.update u m (u m + 1)) a k = addShift (partialShift y u a k) m a := by
  ext j; by_cases hjm : j = m
  · subst hjm; simp [partialShift, hk, add_mul, add_assoc]
  · simp [partialShift, hjm]

private lemma stepProdZ_shift_comm (hD : IsAddShiftInvariant a D) (hne : ∀ y ∈ D, ∀ i, θ i y ≠ 0)
    (hflat : ∀ y ∈ D, ∀ i j, θ j (addShift y i a) * θ i y = θ i (addShift y j a) * θ j y)
    {y : Fin N → ℂ} (hy : y ∈ D) {m k : Fin N} (hmk : m ≠ k) (d : ℤ) :
    stepProdZ (fun t ↦ θ k (addShift (addShift y m a) k ((t : ℂ) * a))) d * θ m y =
      θ m (addShift y k ((d : ℂ) * a)) *
        stepProdZ (fun t ↦ θ k (addShift y k ((t : ℂ) * a))) d := by
  have hf1 : ∀ t : ℤ, θ k (addShift (addShift y m a) k ((t : ℂ) * a)) ≠ 0 :=
    fun t ↦ hne _ (hD.addShift_int (hD y hy m).1 k t) k
  have hf2 : ∀ t : ℤ, θ k (addShift y k ((t : ℂ) * a)) ≠ 0 :=
    fun t ↦ hne _ (hD.addShift_int hy k t) k
  induction d using Int.induction_on with
  | zero => simp [stepProdZ_zero]
  | succ t ih => have heq : (((t : ℤ) + 1 : ℤ) : ℂ) * a = (t : ℂ) * a + a := by push_cast; ring
                 rw [stepProdZ_add_one hf1, stepProdZ_add_one hf2, mul_assoc, ih,
                   addShift_comm y hmk, ← mul_assoc, Int.cast_natCast,
                   hflat _ (hD.addShift_nat hy k t) m k, addShift_addShift_same, heq]; ring
  | pred t ih => apply mul_left_cancel₀ (hf1 (-(t : ℤ) - 1))
                 have h1 := stepProdZ_add_one hf1 (-(t : ℤ) - 1)
                 have h2 := stepProdZ_add_one hf2 (-(t : ℤ) - 1)
                 rw [sub_add_cancel] at h1 h2
                 have heq : ((-(t : ℤ) - 1 : ℤ) : ℂ) * a + a = ((-(t : ℤ) : ℤ) : ℂ) * a := by
                   push_cast; ring
                 have hf := hflat _ (hD.addShift_int hy k (-(t : ℤ) - 1)) m k
                 rw [addShift_addShift_same, heq, ← addShift_comm y hmk] at hf
                 rw [← mul_assoc, ← h1, ih, h2, ← mul_assoc, ← hf]; ring

private lemma coordTransportZ_zero (a : ℂ) (θ : Fin N → (Fin N → ℂ) → ℂ) (y : Fin N → ℂ) :
    coordTransportZ a θ y 0 = 1 := by simp [coordTransportZ, stepProdZ_zero]
private lemma coordTransportZ_ne_zero (hD : IsAddShiftInvariant a D) (hne : ∀ y ∈ D, ∀ i, θ i y ≠ 0)
    {y : Fin N → ℂ} (hy : y ∈ D) (u : Fin N → ℤ) : coordTransportZ a θ y u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦
    stepProdZ_ne_zero (fun d ↦ hne _ (hD.addShift_int (partialShift_mem hD hy u i.1) i d) i) _

private lemma coordTransportZ_update_add_one (hD : IsAddShiftInvariant a D)
    (hne : ∀ y ∈ D, ∀ i, θ i y ≠ 0)
    (hflat : ∀ y ∈ D, ∀ i j, θ j (addShift y i a) * θ i y = θ i (addShift y j a) * θ j y)
    {y : Fin N → ℂ} (hy : y ∈ D) (u : Fin N → ℤ) (m : Fin N) :
    coordTransportZ a θ y (Function.update u m (u m + 1)) =
      θ m (fun i ↦ y i + (u i : ℂ) * a) * coordTransportZ a θ y u := by
  let u' := Function.update u m (u m + 1)
  let F : (Fin N → ℤ) → ℕ → ℂ := fun w j ↦ if hj : j < N then
    stepProdZ (fun t ↦ θ ⟨j, hj⟩ (addShift (partialShift y w a j) ⟨j, hj⟩ ((t : ℂ) * a)))
      (w ⟨j, hj⟩) else 1
  have hprod : ∀ w, coordTransportZ a θ y w = ∏ j ∈ Finset.range N, F w j := fun w ↦ by
    rw [coordTransportZ, ← Fin.prod_univ_eq_prod_range (F w) N]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [F]
  rw [hprod u', hprod u]
  have hle : ∀ k ≤ m.1, ∏ j ∈ Finset.range k, F u' j = ∏ j ∈ Finset.range k, F u j := fun k hk ↦
    Finset.prod_congr rfl fun j hj ↦ by
      have hjm : j < m.1 := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      have hjN : j < N := lt_trans hjm m.isLt
      have hne' : (⟨j, hjN⟩ : Fin N) ≠ m := fun h ↦ hjm.ne (congrArg Fin.val h)
      simp [F, hjN, u', hne', partialShift_update_add_one_of_le y u a m (le_of_lt hjm)]
  have hgt : ∀ k, m.1 < k → k ≤ N → ∏ j ∈ Finset.range k, F u' j =
      θ m (partialShift y u a k) * ∏ j ∈ Finset.range k, F u j := by
    intro k hmk hkN; induction k with | zero => omega | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hklt : k < N := Nat.lt_of_succ_le hkN; by_cases hkm : k = m.1
      · subst hkm; have hFu' : F u' m.1 = θ m (partialShift y u a (m.1 + 1)) * F u m.1 := by
          have hf : ∀ t : ℤ, θ m (addShift (partialShift y u a m.1) m ((t : ℂ) * a)) ≠ 0 :=
            fun t ↦ hne _ (hD.addShift_int (partialShift_mem hD hy u m.1) m t) m
          simp only [F, hklt, dite_true, (rfl : (⟨m.1, hklt⟩ : Fin N) = m), u',
            Function.update_self, partialShift_update_add_one_of_le y u a m le_rfl]
          rw [stepProdZ_add_one hf (u m), partialShift_succ y u a hklt]
        rw [hle m.1 le_rfl, hFu']; ring
      · have hlt : m.1 < k := by omega
        have hne' : m ≠ ⟨k, hklt⟩ := fun h ↦ hkm (congrArg Fin.val h).symm
        have hstep : F u' k * θ m (partialShift y u a k) =
            θ m (partialShift y u a (k + 1)) * F u k := by
          simp only [F, hklt, dite_true, u', Function.update_of_ne hne'.symm,
            partialShift_update_add_one_of_lt y u a m hlt]; rw [partialShift_succ y u a hklt]
          exact stepProdZ_shift_comm hD hne hflat (partialShift_mem hD hy u k) hne' (u ⟨k, hklt⟩)
        rw [ih hlt (Nat.le_of_succ_le hkN), mul_right_comm, mul_comm (θ m _), hstep]; ring
  have h := hgt N m.isLt le_rfl; rwa [partialShift_of_le y u a le_rfl] at h

private lemma coordTransportZ_update_sub_one (hD : IsAddShiftInvariant a D)
    (hne : ∀ y ∈ D, ∀ i, θ i y ≠ 0)
    (hflat : ∀ y ∈ D, ∀ i j, θ j (addShift y i a) * θ i y = θ i (addShift y j a) * θ j y)
    {y : Fin N → ℂ} (hy : y ∈ D) (u : Fin N → ℤ) (m : Fin N) :
    coordTransportZ a θ y (Function.update u m (u m - 1)) =
      (θ m (addShift (fun i ↦ y i + (u i : ℂ) * a) m (-a)))⁻¹ * coordTransportZ a θ y u := by
  have h := coordTransportZ_update_add_one hD hne hflat hy (Function.update u m (u m - 1)) m
  have hupd : Function.update (Function.update u m (u m - 1)) m
      (Function.update u m (u m - 1) m + 1) = u := by ext i; by_cases hi : i = m <;> simp [hi]
  have hpt : (fun i ↦ y i + (Function.update u m (u m - 1) i : ℂ) * a) =
      addShift (fun i ↦ y i + (u i : ℂ) * a) m (-a) := by
    ext i; by_cases hi : i = m
    · subst hi; simp [sub_mul]; ring
    · simp [hi]
  rw [hupd, hpt] at h
  rw [h, inv_mul_cancel_left₀ (hne _ (hD _ (addOrbit_subset hD hy ⟨u, rfl⟩) m).2 m)]

private lemma coordTransportZ_add (hD : IsAddShiftInvariant a D) (hne : ∀ y ∈ D, ∀ i, θ i y ≠ 0)
    (hflat : ∀ y ∈ D, ∀ i j, θ j (addShift y i a) * θ i y = θ i (addShift y j a) * θ j y)
    {y : Fin N → ℂ} (hy : y ∈ D) (u₁ u₂ : Fin N → ℤ) : coordTransportZ a θ y (u₁ + u₂) =
      coordTransportZ a θ y u₁ * coordTransportZ a θ (fun i ↦ y i + (u₁ i : ℂ) * a) u₂ := by
  have hy1 : (fun i ↦ y i + (u₁ i : ℂ) * a) ∈ D := addOrbit_subset hD hy ⟨u₁, rfl⟩
  have hpt : ∀ v : Fin N → ℤ, (fun i ↦ y i + ((u₁ + v) i : ℂ) * a) =
      fun i ↦ (y i + (u₁ i : ℂ) * a) + (v i : ℂ) * a := fun v ↦ by ext i; simp [add_mul, add_assoc]
  suffices ∀ k ≤ N, ∀ w : Fin N → ℤ, (∀ i : Fin N, k ≤ i.1 → w i = 0) →
      coordTransportZ a θ y (u₁ + w) = coordTransportZ a θ y u₁ *
        coordTransportZ a θ (fun i ↦ y i + (u₁ i : ℂ) * a) w from
    this N le_rfl u₂ fun i hi ↦ absurd hi (not_le_of_gt i.isLt)
  intro k hk; induction k with
  | zero => intro w hw; have hw0 : w = 0 := funext fun i ↦ hw i (Nat.zero_le _); subst hw0
            simp [coordTransportZ_zero]
  | succ k ih =>
    intro w hw; let m : Fin N := ⟨k, hk⟩; let w0 := Function.update w m 0
    have hw0 : ∀ i : Fin N, k ≤ i.1 → w0 i = 0 := fun i hi ↦ by
      by_cases him : i = m
      · simp [w0, him]
      · simp [w0, him, hw i (by have : i.1 ≠ k := fun h ↦ him (Fin.ext h); omega)]
    have hstep : ∀ z : ℤ, coordTransportZ a θ y (u₁ + Function.update w0 m z) =
        coordTransportZ a θ y u₁ *
          coordTransportZ a θ (fun i ↦ y i + (u₁ i : ℂ) * a) (Function.update w0 m z) := by
      intro z; induction z using Int.induction_on with
      | zero => simpa [w0] using ih (Nat.le_of_succ_le hk) w0 hw0
      | succ t iht => rw [show u₁ + Function.update w0 m ((t : ℤ) + 1) =
            Function.update (u₁ + Function.update w0 m t) m ((u₁ + Function.update w0 m t) m + 1)
            by ext i; by_cases hi : i = m <;> simp [hi, add_assoc],
          coordTransportZ_update_add_one hD hne hflat hy, iht,
          show Function.update w0 m ((t : ℤ) + 1) = Function.update (Function.update w0 m t) m
            (Function.update w0 m t m + 1) by ext i; by_cases hi : i = m <;> simp [hi],
          coordTransportZ_update_add_one hD hne hflat hy1, hpt]; ring
      | pred t iht => rw [show u₁ + Function.update w0 m (-(t : ℤ) - 1) =
            Function.update (u₁ + Function.update w0 m (-(t : ℤ))) m
              ((u₁ + Function.update w0 m (-(t : ℤ))) m - 1) by
              ext i; by_cases hi : i = m <;> simp [hi, add_sub_assoc],
          coordTransportZ_update_sub_one hD hne hflat hy, iht,
          show Function.update w0 m (-(t : ℤ) - 1) = Function.update (Function.update w0 m
            (-(t : ℤ))) m (Function.update w0 m (-(t : ℤ)) m - 1) by
              ext i; by_cases hi : i = m <;> simp [hi],
          coordTransportZ_update_sub_one hD hne hflat hy1, hpt]; ring
    simpa [w0] using hstep (w m)

end CoordTransport

variable {r n : ℕ}
/-- Canonical parallel transport `\mu_{(s^1; x^1), (s^2; x^2)}` along a joint orbit. -/
noncomputable def parallelTransport (a : ℂ)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (p1 p2 : (Fin r → ℂ) × (Fin n → ℂ)) : ℂ :=
  @dite ℂ (p2 ∈ addJointOrbit a p1.1 p1.2) (Classical.propDecidable _)
    (fun h ↦ coordTransportZ a (combineConn φ ψ) (Fin.append p1.1 p1.2)
      (Fin.append h.1.choose h.2.choose)) (fun _ ↦ 0)

private lemma parallelTransport_eq_coord {a : ℂ} (ha : a ≠ 0)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (s1 : Fin r → ℂ) (x1 : Fin n → ℂ) (u : Fin r → ℤ) (v : Fin n → ℤ) :
    parallelTransport a φ ψ (s1, x1)
      (fun i ↦ s1 i + (u i : ℂ) * a, fun m ↦ x1 m + (v m : ℂ) * a) =
      coordTransportZ a (combineConn φ ψ) (Fin.append s1 x1) (Fin.append u v) := by
  have hmem : (fun i ↦ s1 i + (u i : ℂ) * a, fun m ↦ x1 m + (v m : ℂ) * a) ∈
      addJointOrbit a s1 x1 := ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  simp only [parallelTransport, hmem, ↓reduceDIte]
  have hu : hmem.1.choose = u := funext fun i ↦
    Int.cast_injective (mul_right_cancel₀ ha (add_left_cancel (congrFun hmem.1.choose_spec i)).symm)
  have hv : hmem.2.choose = v := funext fun m ↦
    Int.cast_injective (mul_right_cancel₀ ha (add_left_cancel (congrFun hmem.2.choose_spec m)).symm)
  rw [hu, hv]

@[simp] theorem parallelTransport_self {a : ℂ} (ha : a ≠ 0)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (p : (Fin r → ℂ) × (Fin n → ℂ)) : parallelTransport a φ ψ p p = 1 := by
  have h0 : Fin.append (0 : Fin r → ℤ) (0 : Fin n → ℤ) = 0 := by
    ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  simpa [h0, coordTransportZ_zero] using parallelTransport_eq_coord ha φ ψ p.1 p.2 0 0

/-- Explicit product formula for parallel transport with nonnegative `s`-shifts. -/
theorem parallelTransport_nat_eq_prod {a : ℂ} (ha : a ≠ 0)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) (j : Fin r → ℕ) :
    parallelTransport a φ ψ (s0, x0) (fun i ↦ s0 i + (j i : ℂ) * a, x0) =
      ∏ i : Fin r, ∏ d ∈ Finset.range (j i),
        φ i (fun t ↦ if (t : ℕ) < (i : ℕ) then s0 t + (j t : ℂ) * a
          else if t = i then s0 i + (d : ℂ) * a else s0 t) x0 := by
  have h := parallelTransport_eq_coord ha φ ψ s0 x0 (fun i ↦ (j i : ℤ)) 0
  have hx : (fun m ↦ x0 m + ((0 : Fin n → ℤ) m : ℂ) * a) = x0 := by ext m; simp
  simp only [Int.cast_natCast, hx] at h; rw [h, coordTransportZ, Fin.prod_univ_add]
  simp only [Fin.append_right, Pi.zero_apply, stepProdZ_zero, Finset.prod_const_one, mul_one,
    Fin.append_left]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hps : partialShift (Fin.append s0 x0) (Fin.append (fun i ↦ (j i : ℤ)) 0) a i.1 =
      Fin.append (partialShift s0 (fun i ↦ (j i : ℤ)) a i.1) x0 := by
    ext q; refine Fin.addCases (fun _ ↦ by simp [partialShift]) (fun m ↦ ?_) q
    simp [partialShift, show ¬ (r + m.1 < i.1) by omega]
  change (∏ d ∈ Finset.range (j i), _) = _; refine Finset.prod_congr rfl fun d _ ↦ ?_
  simp only [Fin.val_castAdd, hps, addShift_append_left, combineConn, Fin.addCases_left,
    splitSX_append]
  refine congrArg (fun s ↦ φ i s x0) (funext fun t ↦ ?_); by_cases hti : t = i
  · subst hti; simp [partialShift]
  · by_cases hlt : (t : ℕ) < (i : ℕ) <;> simp [partialShift, hti, hlt]

section ParallelTransportProps
variable {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}

private lemma append_add_mul (s1 : Fin r → ℂ) (x1 : Fin n → ℂ) (u : Fin r → ℤ) (v : Fin n → ℤ) :
    (fun i ↦ Fin.append s1 x1 i + ((Fin.append u v i : ℤ) : ℂ) * a) =
      Fin.append (fun i ↦ s1 i + (u i : ℂ) * a) (fun m ↦ x1 m + (v m : ℂ) * a) := by
  ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
private lemma addShift_lin_update {N : ℕ} (y : Fin N → ℂ) (u : Fin N → ℤ) (m : Fin N) :
    addShift (fun i ↦ y i + (u i : ℂ) * a) m a =
      fun i ↦ y i + (Function.update u m (u m + 1) i : ℂ) * a := by
  ext i; by_cases hi : i = m <;> simp [hi, add_mul, add_assoc]

/-- Parallel transport along an orbit inside `D` is nonzero. -/
theorem parallelTransport_ne_zero_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0)
    {p1 p2 : (Fin r → ℂ) × (Fin n → ℂ)} (hp1 : p1 ∈ D) (hp2 : p2 ∈ addJointOrbit a p1.1 p1.2) :
    parallelTransport a φ ψ p1 p2 ≠ 0 := by
  rcases p1 with ⟨s1, x1⟩; rcases p2 with ⟨s2, x2⟩; dsimp only at hp2
  rcases hp2 with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩; rw [parallelTransport_eq_coord ha]
  exact coordTransportZ_ne_zero (isAddShiftInvariant_splitSX hD)
    (fun _ hy ↦ combineConn_ne_zero h hy) (by simpa [splitSX_append] using hp1) _
/-- Global nonvanishing of parallel transport along any joint orbit. -/
theorem parallelTransport_ne_zero (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {p1 p2 : (Fin r → ℂ) × (Fin n → ℂ)} (hp2 : p2 ∈ addJointOrbit a p1.1 p1.2) :
    parallelTransport a φ ψ p1 p2 ≠ 0 :=
  parallelTransport_ne_zero_on (isJointAddShiftInvariant_univ a) h ha (Set.mem_univ _) hp2
/-- Elementary `s_l`-step transport law on `D`. -/
theorem parallelTransport_step_s_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp1 : (s1, x1) ∈ D)
    (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (l : Fin r) :
    parallelTransport a φ ψ (s1, x1) (addShift s2 l a, x2) =
      φ l s2 x2 * parallelTransport a φ ψ (s1, x1) (s2, x2) := by
  rcases hp2 with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  have hupd : Fin.append (Function.update u l (u l + 1)) v = Function.update (Fin.append u v)
      (Fin.castAdd n l) (Fin.append u v (Fin.castAdd n l) + 1) := by
    ext i; refine Fin.addCases (fun j ↦ by by_cases hj : j = l <;> simp [hj]) (fun m ↦ ?_) i
    simp [show Fin.natAdd r m ≠ Fin.castAdd n l by simp [Fin.ext_iff]; omega]
  rw [addShift_lin_update, parallelTransport_eq_coord ha, parallelTransport_eq_coord ha, hupd,
    coordTransportZ_update_add_one (isAddShiftInvariant_splitSX hD)
      (fun _ hy ↦ combineConn_ne_zero h hy) (fun _ hy ↦ combineConn_flat h hy)
      (by simpa [splitSX_append] using hp1), append_add_mul]
  congr 1; simp [combineConn, splitSX_append]
/-- Global elementary `s_l`-step transport law. -/
theorem parallelTransport_step_s (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (l : Fin r) :
    parallelTransport a φ ψ (s1, x1) (addShift s2 l a, x2) =
      φ l s2 x2 * parallelTransport a φ ψ (s1, x1) (s2, x2) :=
  parallelTransport_step_s_on (isJointAddShiftInvariant_univ a) h ha (Set.mem_univ _) hp2 l
/-- Elementary `x_m`-step transport law on `D`. -/
theorem parallelTransport_step_x_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp1 : (s1, x1) ∈ D)
    (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (m : Fin n) :
    parallelTransport a φ ψ (s1, x1) (s2, addShift x2 m a) =
      ψ m s2 x2 * parallelTransport a φ ψ (s1, x1) (s2, x2) := by
  rcases hp2 with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  have hupd : Fin.append u (Function.update v m (v m + 1)) =
      Function.update (Fin.append u v) (Fin.natAdd r m) (Fin.append u v (Fin.natAdd r m) + 1) := by
    ext i; refine Fin.addCases (fun l ↦ ?_) (fun j ↦ by by_cases hj : j = m <;> simp [hj]) i
    simp [show Fin.castAdd n l ≠ Fin.natAdd r m by simp [Fin.ext_iff]; omega]
  rw [addShift_lin_update, parallelTransport_eq_coord ha, parallelTransport_eq_coord ha, hupd,
    coordTransportZ_update_add_one (isAddShiftInvariant_splitSX hD)
      (fun _ hy ↦ combineConn_ne_zero h hy) (fun _ hy ↦ combineConn_flat h hy)
      (by simpa [splitSX_append] using hp1), append_add_mul]
  congr 1; simp [combineConn, splitSX_append]
/-- Global elementary `x_m`-step transport law. -/
theorem parallelTransport_step_x (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (m : Fin n) :
    parallelTransport a φ ψ (s1, x1) (s2, addShift x2 m a) =
      ψ m s2 x2 * parallelTransport a φ ψ (s1, x1) (s2, x2) :=
  parallelTransport_step_x_on (isJointAddShiftInvariant_univ a) h ha (Set.mem_univ _) hp2 m
/-- Cocycle (multiplicativity) law for parallel transport on `D`. -/
theorem parallelTransport_mul_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0)
    {p1 p2 p3 : (Fin r → ℂ) × (Fin n → ℂ)} (hp1 : p1 ∈ D)
    (hp2 : p2 ∈ addJointOrbit a p1.1 p1.2) (hp3 : p3 ∈ addJointOrbit a p2.1 p2.2) :
    parallelTransport a φ ψ p1 p3 =
      parallelTransport a φ ψ p1 p2 * parallelTransport a φ ψ p2 p3 := by
  rcases p1 with ⟨s1, x1⟩; rcases p2 with ⟨s2, x2⟩; rcases p3 with ⟨s3, x3⟩; dsimp only at hp2 hp3
  rcases hp2 with ⟨⟨u1, rfl⟩, ⟨v1, rfl⟩⟩; rcases hp3 with ⟨⟨u2, rfl⟩, ⟨v2, rfl⟩⟩
  rw [parallelTransport_eq_coord ha, parallelTransport_eq_coord ha,
    show (fun i ↦ (s1 i + (u1 i : ℂ) * a) + (u2 i : ℂ) * a) =
      fun i ↦ s1 i + ((u1 + u2) i : ℂ) * a by ext i; simp [add_mul, add_assoc],
    show (fun m ↦ (x1 m + (v1 m : ℂ) * a) + (v2 m : ℂ) * a) =
      fun m ↦ x1 m + ((v1 + v2) m : ℂ) * a by ext m; simp [add_mul, add_assoc],
    parallelTransport_eq_coord ha,
    show Fin.append (u1 + u2) (v1 + v2) = Fin.append u1 v1 + Fin.append u2 v2 by
      ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i,
    coordTransportZ_add (isAddShiftInvariant_splitSX hD) (fun _ hy ↦ combineConn_ne_zero h hy)
      (fun _ hy ↦ combineConn_flat h hy) (by simpa [splitSX_append] using hp1), append_add_mul]
/-- Global cocycle law for parallel transport. -/
theorem parallelTransport_mul (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {p1 p2 p3 : (Fin r → ℂ) × (Fin n → ℂ)} (hp2 : p2 ∈ addJointOrbit a p1.1 p1.2)
    (hp3 : p3 ∈ addJointOrbit a p2.1 p2.2) : parallelTransport a φ ψ p1 p3 =
      parallelTransport a φ ψ p1 p2 * parallelTransport a φ ψ p2 p3 :=
  parallelTransport_mul_on (isJointAddShiftInvariant_univ a) h ha (Set.mem_univ _) hp2 hp3
/-- Shifting the starting point in `s_l` extracts a factor `\phi_l(s^1; x^1)` on `D`. -/
theorem parallelTransport_shift_start_s_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp1 : (s1, x1) ∈ D)
    (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (l : Fin r) :
    parallelTransport a φ ψ (s1, x1) (s2, x2) =
      φ l s1 x1 * parallelTransport a φ ψ (addShift s1 l a, x1) (s2, x2) := by
  have hmid : (addShift s1 l a, x1) ∈ addJointOrbit a s1 x1 :=
    ⟨addShift_mem_addOrbit (mem_addOrbit_self a s1) l, mem_addOrbit_self a x1⟩
  rw [parallelTransport_mul_on hD h ha hp1 hmid (by rwa [addJointOrbit_eq_of_mem hmid]),
    parallelTransport_step_s_on hD h ha hp1 (mem_addJointOrbit_self a s1 x1) l,
    parallelTransport_self ha, mul_one]
/-- Global starting-point `s_l`-shift law for parallel transport. -/
theorem parallelTransport_shift_start_s (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (l : Fin r) :
    parallelTransport a φ ψ (s1, x1) (s2, x2) =
      φ l s1 x1 * parallelTransport a φ ψ (addShift s1 l a, x1) (s2, x2) :=
  parallelTransport_shift_start_s_on (isJointAddShiftInvariant_univ a) h ha (Set.mem_univ _) hp2 l
/-- Shifting the starting point in `x_m` extracts a factor `\psi_m(s^1; x^1)` on `D`. -/
theorem parallelTransport_shift_start_x_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp1 : (s1, x1) ∈ D)
    (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (m : Fin n) :
    parallelTransport a φ ψ (s1, x1) (s2, x2) =
      ψ m s1 x1 * parallelTransport a φ ψ (s1, addShift x1 m a) (s2, x2) := by
  have hmid : (s1, addShift x1 m a) ∈ addJointOrbit a s1 x1 :=
    ⟨mem_addOrbit_self a s1, addShift_mem_addOrbit (mem_addOrbit_self a x1) m⟩
  rw [parallelTransport_mul_on hD h ha hp1 hmid (by rwa [addJointOrbit_eq_of_mem hmid]),
    parallelTransport_step_x_on hD h ha hp1 (mem_addJointOrbit_self a s1 x1) m,
    parallelTransport_self ha, mul_one]
/-- Global starting-point `x_m`-shift law for parallel transport. -/
theorem parallelTransport_shift_start_x (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {s1 s2 : Fin r → ℂ} {x1 x2 : Fin n → ℂ} (hp2 : (s2, x2) ∈ addJointOrbit a s1 x1) (m : Fin n) :
    parallelTransport a φ ψ (s1, x1) (s2, x2) =
      ψ m s1 x1 * parallelTransport a φ ψ (s1, addShift x1 m a) (s2, x2) :=
  parallelTransport_shift_start_x_on (isJointAddShiftInvariant_univ a) h ha (Set.mem_univ _) hp2 m
/-- Shifting the endpoint by `k a` in `s_l` multiplies transport by `\tilde \phi_l(s^0; x^0)`. -/
theorem parallelTransport_shift_k_s_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a)
    {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) (l : Fin r) :
    parallelTransport a φ ψ (s0, x0) (addShift s1 l ((k : ℂ) * a), x1) =
      rankOneMonodromyS a k φ l s0 x0 * parallelTransport a φ ψ (s0, x0) (s1, x1) := by
  rw [← rankOneMonodromyS_eq_on_orbit hD h hb l hp0 hp1, rankOneMonodromyS]; clear hb
  induction k with | zero => simp | succ t ih =>
    have hmem : (addShift s1 l ((t : ℂ) * a), x1) ∈ addJointOrbit a s0 x0 :=
      ⟨by simpa using addShift_int_mem_addOrbit hp1.1 l t, hp1.2⟩
    rw [show ((t + 1 : ℕ) : ℂ) * a = (t : ℂ) * a + a by push_cast; ring, ← addShift_addShift_same,
      parallelTransport_step_s_on hD h ha hp0 hmem l, ih, Finset.prod_range_succ]; ring
/-- Global `k a`-shift transport law in `s_l`. -/
theorem parallelTransport_shift_k_s (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {k : ℕ} (hb : b = (k : ℂ) * a) {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) (l : Fin r) :
    parallelTransport a φ ψ (s0, x0) (addShift s1 l ((k : ℂ) * a), x1) =
      rankOneMonodromyS a k φ l s0 x0 * parallelTransport a φ ψ (s0, x0) (s1, x1) :=
  parallelTransport_shift_k_s_on (isJointAddShiftInvariant_univ a) h ha hb (Set.mem_univ _) hp1 l
/-- Shifting the endpoint by `k a` in `x_m` multiplies transport by `\tilde \psi_m(s^0; x^0)`. -/
theorem parallelTransport_shift_k_x_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a)
    {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) (m : Fin n) :
    parallelTransport a φ ψ (s0, x0) (s1, addShift x1 m ((k : ℂ) * a)) =
      rankOneMonodromyX a k ψ m s0 x0 * parallelTransport a φ ψ (s0, x0) (s1, x1) := by
  rw [← rankOneMonodromyX_eq_on_orbit hD h hb m hp0 hp1, rankOneMonodromyX]; clear hb
  induction k with | zero => simp | succ t ih =>
    have hmem : (s1, addShift x1 m ((t : ℂ) * a)) ∈ addJointOrbit a s0 x0 :=
      ⟨hp1.1, by simpa using addShift_int_mem_addOrbit hp1.2 m t⟩
    rw [show ((t + 1 : ℕ) : ℂ) * a = (t : ℂ) * a + a by push_cast; ring, ← addShift_addShift_same,
      parallelTransport_step_x_on hD h ha hp0 hmem m, ih, Finset.prod_range_succ]; ring
/-- Global `k a`-shift transport law in `x_m`. -/
theorem parallelTransport_shift_k_x (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {k : ℕ} (hb : b = (k : ℂ) * a) {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) (m : Fin n) :
    parallelTransport a φ ψ (s0, x0) (s1, addShift x1 m ((k : ℂ) * a)) =
      rankOneMonodromyX a k ψ m s0 x0 * parallelTransport a φ ψ (s0, x0) (s1, x1) :=
  parallelTransport_shift_k_x_on (isJointAddShiftInvariant_univ a) h ha hb (Set.mem_univ _) hp1 m
end ParallelTransportProps

section DiscreteIntegrals
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Discrete integral over `s` along the `k`-grid based at `(s0, x0)` evaluated at `x1`. -/
noncomputable def discreteIntegral (a : ℂ) (k : ℕ)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) (f : (Fin r → ℂ) → (Fin n → ℂ) → V) (x1 : Fin n → ℂ) : V :=
  ∑ j : Fin r → Fin k,
    parallelTransport a φ ψ (s0, x0) (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a, x1) •
      f (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a) x1
theorem discreteIntegral_def : @discreteIntegral r n V _ _ = fun a k φ ψ s0 x0 f x1 ↦
    ∑ j : Fin r → Fin k,
      parallelTransport a φ ψ (s0, x0) (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a, x1) •
        f (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a) x1 := by rfl
theorem discreteIntegral_apply (a : ℂ) (k : ℕ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ)
    (f : (Fin r → ℂ) → (Fin n → ℂ) → V) (x1 : Fin n → ℂ) : discreteIntegral a k φ ψ s0 x0 f x1 =
      ∑ j : Fin r → Fin k, parallelTransport a φ ψ (s0, x0)
        (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a, x1) • f (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a) x1 := by
  rfl
/-- Discrete integral over `s` with the `l`-th variable fixed at `j_l = 0`. -/
noncomputable def discreteIntegralFixed (a : ℂ) (k : ℕ)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) (l : Fin r) (f : (Fin r → ℂ) → (Fin n → ℂ) → V)
    (x1 : Fin n → ℂ) : V := ∑ j ∈ Finset.univ.filter (fun j : Fin r → Fin k ↦ (j l : ℕ) = 0),
  parallelTransport a φ ψ (s0, x0) (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a, x1) •
    f (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a) x1
theorem discreteIntegralFixed_def : @discreteIntegralFixed r n V _ _ = fun a k φ ψ s0 x0 l f x1 ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin r → Fin k ↦ (j l : ℕ) = 0),
      parallelTransport a φ ψ (s0, x0) (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a, x1) •
        f (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a) x1 := by rfl
theorem discreteIntegralFixed_apply (a : ℂ) (k : ℕ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) (l : Fin r)
    (f : (Fin r → ℂ) → (Fin n → ℂ) → V) (x1 : Fin n → ℂ) :
    discreteIntegralFixed a k φ ψ s0 x0 l f x1 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r → Fin k ↦ (j l : ℕ) = 0),
        parallelTransport a φ ψ (s0, x0) (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a, x1) •
          f (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a) x1 := by rfl

omit [Module ℂ V] in
private lemma sum_pi_fin_split (k : ℕ) (l : Fin r) (F : (Fin r → Fin k) → V) :
    ∑ j : Fin r → Fin k, F j = ∑ j ∈ Finset.univ.filter (fun j : Fin r → Fin k ↦ (j l : ℕ) = 0),
      ∑ t : Fin k, F (Function.update j l t) := by cases k with
  | zero => have : IsEmpty (Fin r → Fin 0) := ⟨fun f ↦ Fin.elim0 (f l)⟩; simp
  | succ k =>
    rw [← Finset.sum_product']; symm
    refine Finset.sum_nbij (fun p ↦ Function.update p.1 l p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro p1 hp1 p2 hp2 heq
      have h1 : (p1.1 l : ℕ) = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have h2 : (p2.1 l : ℕ) = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      refine Prod.ext (funext fun i ↦ ?_) (by simpa using congrFun heq l); by_cases hi : i = l
      · subst hi; exact Fin.ext (h1.trans h2.symm)
      · simpa [hi] using congrFun heq i
    · intro j _; exact ⟨(Function.update j l 0, j l), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Finset.mem_univ _⟩,
        funext fun i ↦ by by_cases hi : i = l <;> simp [hi]⟩
private lemma gridPt_update (a : ℂ) (s : Fin r → ℂ) {k : ℕ} (j : Fin r → Fin k) (l : Fin r)
    (hjl : (j l : ℕ) = 0) (t : Fin k) :
    (fun i ↦ s i + ((Function.update j l t i : ℕ) : ℂ) * a) =
      addShift (fun i ↦ s i + ((j i : ℕ) : ℂ) * a) l ((t.1 : ℂ) * a) := by
  ext i; by_cases hi : i = l <;> simp [hi, hjl]

/-- Discrete Stokes theorem on a shift-invariant domain `D`. -/
theorem discreteStokes_on {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
    {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
    (hD : IsJointAddShiftInvariant a D) (h : IsRankOneAddFlatConnOn a b D φ ψ)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin r)
    {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D) (hx1 : x1 ∈ addOrbit a x0)
    {g : (Fin r → ℂ) → (Fin n → ℂ) → V}
    (hg : ∀ s x, (s, x) ∈ D → g (addShift s l b) x = g s x) :
    discreteIntegral a k φ ψ s0 x0 (fun s x ↦ φ l s x • g (addShift s l a) x - g s x) x1 =
      (rankOneMonodromyS a k φ l s0 x0 - 1) • discreteIntegralFixed a k φ ψ s0 x0 l g x1 := by
  rw [discreteIntegral, discreteIntegralFixed, Finset.smul_sum, sum_pi_fin_split k l]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : (j l : ℕ) = 0 := (Finset.mem_filter.mp hj).2
  let s : Fin r → ℂ := fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a
  have hs_mem : (s, x1) ∈ addJointOrbit a s0 x0 := ⟨⟨fun i ↦ (j i : ℕ), by ext i; simp [s]⟩, hx1⟩
  let F : ℕ → V := fun t ↦ parallelTransport a φ ψ (s0, x0)
    (addShift s l ((t : ℂ) * a), x1) • g (addShift s l ((t : ℂ) * a)) x1
  refine (Finset.sum_congr rfl fun t _ ↦ ?_ : _ = ∑ t : Fin k, (F (t.1 + 1) - F t.1)).trans ?_
  · have hmt : (addShift s l ((t.1 : ℂ) * a), x1) ∈ addJointOrbit a s0 x0 :=
      ⟨by simpa using addShift_int_mem_addOrbit hs_mem.1 l t.1, hx1⟩
    rw [gridPt_update a s0 j l hjl t, smul_sub, smul_smul, mul_comm (parallelTransport _ _ _ _ _),
      ← parallelTransport_step_s_on hD h ha hp0 hmt l,
      show addShift (addShift s l ((t.1 : ℂ) * a)) l a = addShift s l (((t.1 + 1 : ℕ) : ℂ) * a)
        by rw [addShift_addShift_same]; congr 1; push_cast; ring]
  · rw [Fin.sum_univ_eq_sum_range (fun t ↦ F (t + 1) - F t) k, Finset.sum_range_sub F k]
    have hF0 : F 0 = parallelTransport a φ ψ (s0, x0) (s, x1) • g s x1 := by simp [F]
    have hFk : F k = rankOneMonodromyS a k φ l s0 x0 • F 0 := by
      simp only [F, hF0, smul_smul]; rw [parallelTransport_shift_k_s_on hD h ha hb hp0 hs_mem l,
        ← hb, hg s x1 (addJointOrbit_subset hD hp0 hs_mem)]
    rw [hFk, hF0, sub_smul, one_smul]
/-- Global discrete Stokes theorem. -/
theorem discreteStokes {a b : ℂ}
    {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
    (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) (l : Fin r)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0)
    {g : (Fin r → ℂ) → (Fin n → ℂ) → V} (hg : ∀ s x, g (addShift s l b) x = g s x) :
    discreteIntegral a k φ ψ s0 x0 (fun s x ↦ φ l s x • g (addShift s l a) x - g s x) x1 =
      (rankOneMonodromyS a k φ l s0 x0 - 1) • discreteIntegralFixed a k φ ψ s0 x0 l g x1 :=
  discreteStokes_on (isJointAddShiftInvariant_univ a) h ha hb l (Set.mem_univ _) hx1
    fun s x _ ↦ hg s x
end DiscreteIntegrals
end ParallelTransportAndStokes

section IntegralRepresentation
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {r n : ℕ}
/-- Integral representation for a discrete flat connection on a shift-invariant domain `D`. -/
structure IsIntegralRepOn (a b : ℂ) (D : Set ((Fin r → ℂ) × (Fin n → ℂ)))
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (w : (Fin r → ℂ) → (Fin n → ℂ) → V)
    (g : Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V) : Prop where
  w_per_s : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, w (addShift s l b) x = w s x
  w_per_x : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, w s (addShift x m b) = w s x
  g_per_s : ∀ s x, (s, x) ∈ D → ∀ l i : Fin r, ∀ m : Fin n, g l m (addShift s i b) x = g l m s x
  g_per_x : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, ∀ m j : Fin n, g l m s (addShift x j b) = g l m s x
  eq : ∀ s x, (s, x) ∈ D → ∀ m : Fin n, ψ m s x • w s (addShift x m a) =
    (L m x : V →ₗ[ℂ] V) (w s x) + ∑ l : Fin r, (φ l s x • g l m (addShift s l a) x - g l m s x)
/-- Global integral representation for a discrete flat connection. -/
def IsIntegralRep (a b : ℂ) (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (w : (Fin r → ℂ) → (Fin n → ℂ) → V)
    (g : Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V) : Prop :=
  IsIntegralRepOn a b Set.univ L φ ψ w g
theorem isIntegralRep_def :
    @IsIntegralRep V _ _ r n = fun a b L φ ψ w g ↦ IsIntegralRepOn a b Set.univ L φ ψ w g := by rfl
/-- Section `I_{(s^0; x^0)}(x^1)` defined by discrete integration of the weight function `w`. -/
noncomputable def integralSection (a : ℂ) (k : ℕ)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (w : (Fin r → ℂ) → (Fin n → ℂ) → V) (s0 : Fin r → ℂ) (x0 x1 : Fin n → ℂ) : V :=
  discreteIntegral a k φ ψ s0 x0 w x1
theorem integralSection_def : @integralSection V _ _ r n =
    fun a k φ ψ w s0 x0 x1 ↦ discreteIntegral a k φ ψ s0 x0 w x1 := by rfl
theorem integralSection_apply (a : ℂ) (k : ℕ)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (w : (Fin r → ℂ) → (Fin n → ℂ) → V) (s0 : Fin r → ℂ) (x0 x1 : Fin n → ℂ) :
    integralSection a k φ ψ w s0 x0 x1 = discreteIntegral a k φ ψ s0 x0 w x1 := by rfl
/-- Boundary error term `\tilde g_{l,m}(s^0; x^1)` in the monodromy action on `I(x^1)`. -/
noncomputable def tildeG (a : ℂ) (k : ℕ)
    (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (g : Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) (l : Fin r) (m : Fin n) (x1 : Fin n → ℂ) : V :=
  ∑ j : Fin k, (addMonodromyFrom a k (j.1 + 1) L m x1 : V →ₗ[ℂ] V)
    (discreteIntegralFixed a k φ ψ s0 x0 l (g l m) (addShift x1 m ((j.1 : ℂ) * a)))
theorem tildeG_def : @tildeG V _ _ r n = fun a k L φ ψ g s0 x0 l m x1 ↦
    ∑ j : Fin k, (addMonodromyFrom a k (j.1 + 1) L m x1 : V →ₗ[ℂ] V)
      (discreteIntegralFixed a k φ ψ s0 x0 l (g l m) (addShift x1 m ((j.1 : ℂ) * a))) := by rfl
theorem tildeG_apply (a : ℂ) (k : ℕ) (L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V)
    (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (g : Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ)
    (l : Fin r) (m : Fin n) (x1 : Fin n → ℂ) : tildeG a k L φ ψ g s0 x0 l m x1 =
      ∑ j : Fin k, (addMonodromyFrom a k (j.1 + 1) L m x1 : V →ₗ[ℂ] V)
        (discreteIntegralFixed a k φ ψ s0 x0 l (g l m) (addShift x1 m ((j.1 : ℂ) * a))) := by rfl
/-- Bethe ansatz equations `\tilde \phi_l(s^0; x^0) = 1` for all `l : Fin r`. -/
def SatisfiesAddBAE (a : ℂ) (k : ℕ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) : Prop := ∀ l : Fin r, rankOneMonodromyS a k φ l s0 x0 = 1
theorem satisfiesAddBAE_def : @SatisfiesAddBAE r n =
    fun a k φ s0 x0 ↦ ∀ l : Fin r, rankOneMonodromyS a k φ l s0 x0 = 1 := by rfl
@[simp] theorem satisfiesAddBAE_iff (a : ℂ) (k : ℕ) (φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) :
    SatisfiesAddBAE a k φ s0 x0 ↔ ∀ l : Fin r, rankOneMonodromyS a k φ l s0 x0 = 1 := Iff.rfl

section IntegralRepTheorems
variable {a b : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {L : Fin n → (Fin n → ℂ) → LinearMap.GeneralLinearGroup ℂ V}
  {φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}
  {w : (Fin r → ℂ) → (Fin n → ℂ) → V} {g : Fin r → Fin n → (Fin r → ℂ) → (Fin n → ℂ) → V}

/-- Solutions to the Bethe ansatz equations are closed under orbits inside `D`. -/
theorem satisfiesAddBAE_of_mem_orbit (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) {k : ℕ} (hb : b = (k : ℂ) * a)
    {s0 s1 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hp1 : (s1, x1) ∈ addJointOrbit a s0 x0) (hbae : SatisfiesAddBAE a k φ s0 x0) :
    SatisfiesAddBAE a k φ s1 x1 := fun l ↦ by
  rw [rankOneMonodromyS_eq_on_orbit hD h hb l hp0 hp1, hbae l]
/-- Difference relation for `I(x^1)` with boundary Stokes terms on `D`. -/
theorem integralSection_shift_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (hIR : IsIntegralRepOn a b D L φ ψ w g)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hx1 : x1 ∈ addOrbit a x0) (m : Fin n) :
    integralSection a k φ ψ w s0 x0 (addShift x1 m a) =
      (L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1) +
        ∑ l : Fin r, (rankOneMonodromyS a k φ l s0 x0 - 1) •
          discreteIntegralFixed a k φ ψ s0 x0 l (g l m) x1 := by
  have hstokes : ∀ l : Fin r, (rankOneMonodromyS a k φ l s0 x0 - 1) •
      discreteIntegralFixed a k φ ψ s0 x0 l (g l m) x1 = discreteIntegral a k φ ψ s0 x0
      (fun s x ↦ φ l s x • g l m (addShift s l a) x - g l m s x) x1 := fun l ↦
    (discreteStokes_on hD h ha hb l hp0 hx1 fun s x hmem ↦ hIR.g_per_s s x hmem l l m).symm
  simp_rw [hstokes]; rw [integralSection, integralSection, discreteIntegral, discreteIntegral,
    map_sum]; simp_rw [discreteIntegral]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let s : Fin r → ℂ := fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a
  have hs_mem : (s, x1) ∈ addJointOrbit a s0 x0 := ⟨⟨fun i ↦ (j i : ℕ), by ext i; simp [s]⟩, hx1⟩
  rw [parallelTransport_step_x_on hD h ha hp0 hs_mem m, mul_comm, mul_smul,
    hIR.eq s x1 (addJointOrbit_subset hD hp0 hs_mem) m, smul_add, map_smul, Finset.smul_sum]
/-- Global difference relation for `I(x^1)` with boundary Stokes terms. -/
theorem integralSection_shift (h : IsRankOneAddFlatConn a b φ ψ) (hIR : IsIntegralRep a b L φ ψ w g)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ)
    {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0) (m : Fin n) :
    integralSection a k φ ψ w s0 x0 (addShift x1 m a) =
      (L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1) +
        ∑ l : Fin r, (rankOneMonodromyS a k φ l s0 x0 - 1) •
          discreteIntegralFixed a k φ ψ s0 x0 l (g l m) x1 :=
  integralSection_shift_on (isJointAddShiftInvariant_univ a) h hIR ha hb (Set.mem_univ _) hx1 m
/-- Monodromy action on `I(x^1)` with boundary error terms `\tilde g_{l,m}` on `D`. -/
theorem addMonodromy_integralSection_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (hIR : IsIntegralRepOn a b D L φ ψ w g)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hx1 : x1 ∈ addOrbit a x0) (m : Fin n) :
    (addMonodromy a k L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1) =
      rankOneMonodromyX a k ψ m s0 x0 • integralSection a k φ ψ w s0 x0 x1 -
        ∑ l : Fin r, (rankOneMonodromyS a k φ l s0 x0 - 1) •
          tildeG a k L φ ψ g s0 x0 l m x1 := by
  have hshift_k : integralSection a k φ ψ w s0 x0 (addShift x1 m ((k : ℂ) * a)) =
      rankOneMonodromyX a k ψ m s0 x0 • integralSection a k φ ψ w s0 x0 x1 := by
    rw [integralSection, integralSection, discreteIntegral, discreteIntegral, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let s : Fin r → ℂ := fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a
    have hs_mem : (s, x1) ∈ addJointOrbit a s0 x0 := ⟨⟨fun i ↦ (j i : ℕ), by ext i; simp [s]⟩, hx1⟩
    rw [parallelTransport_shift_k_x_on hD h ha hb hp0 hs_mem m, ← hb,
      hIR.w_per_x s x1 (addJointOrbit_subset hD hp0 hs_mem) m, smul_smul]
  suffices ∀ t : ℕ, (addMonodromy a t L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1) =
      integralSection a k φ ψ w s0 x0 (addShift x1 m ((t : ℂ) * a)) -
        ∑ l : Fin r, (rankOneMonodromyS a k φ l s0 x0 - 1) •
          ∑ j ∈ Finset.range t, (addMonodromyFrom a t (j + 1) L m x1 : V →ₗ[ℂ] V)
            (discreteIntegralFixed a k φ ψ s0 x0 l (g l m) (addShift x1 m ((j : ℂ) * a))) by
    rw [this k, hshift_k]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tildeG, Fin.sum_univ_eq_sum_range (fun j ↦ (addMonodromyFrom a k (j + 1) L m x1 : V →ₗ[ℂ] V)
      (discreteIntegralFixed a k φ ψ s0 x0 l (g l m) (addShift x1 m ((j : ℂ) * a)))) k]
  intro t; induction t with | zero => simp | succ t ih =>
    have hmul : ((addMonodromy a (t + 1) L m x1 : LinearMap.GeneralLinearGroup ℂ V) : V →ₗ[ℂ] V)
        (integralSection a k φ ψ w s0 x0 x1) = (L m (addShift x1 m ((t : ℂ) * a)) : V →ₗ[ℂ] V)
          ((addMonodromy a t L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1)) := by
      simp [addMonodromy_succ, Units.val_mul, mul_apply_eq_comp]
    have hstep := integralSection_shift_on hD h hIR ha hb hp0
      (by simpa using addShift_int_mem_addOrbit hx1 m t) m
    rw [show addShift (addShift x1 m ((t : ℂ) * a)) m a = addShift x1 m (((t + 1 : ℕ) : ℂ) * a) by
      rw [addShift_addShift_same]; congr 1; push_cast; ring] at hstep
    rw [hmul, ih, map_sub, map_sum, eq_sub_of_add_eq hstep.symm, sub_sub, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, map_sum, ← smul_add, Finset.sum_range_succ, addMonodromyFrom_self, add_comm]
    simp only [Units.val_one, one_apply_eq_self]; congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjt : j + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hcast : ((j + 1 : ℕ) : ℂ) + ((t - (j + 1) : ℕ) : ℂ) = (t : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le hjt
    have hmf : L m (addShift x1 m ((t : ℂ) * a)) * addMonodromyFrom a t (j + 1) L m x1 =
        addMonodromyFrom a (t + 1) (j + 1) L m x1 := by
      rw [addMonodromyFrom, addMonodromyFrom, show t + 1 - (j + 1) = (t - (j + 1)) + 1 by omega,
        addMonodromy_succ, addShift_addShift_same, ← add_mul, hcast]
    rw [← hmf]; simp [Units.val_mul, mul_apply_eq_comp]
/-- Global monodromy action on `I(x^1)` with boundary error terms. -/
theorem addMonodromy_integralSection (h : IsRankOneAddFlatConn a b φ ψ)
    (hIR : IsIntegralRep a b L φ ψ w g) (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a)
    (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) {x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0) (m : Fin n) :
    (addMonodromy a k L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1) =
      rankOneMonodromyX a k ψ m s0 x0 • integralSection a k φ ψ w s0 x0 x1 -
        ∑ l : Fin r, (rankOneMonodromyS a k φ l s0 x0 - 1) • tildeG a k L φ ψ g s0 x0 l m x1 :=
  addMonodromy_integralSection_on (isJointAddShiftInvariant_univ a) h hIR ha hb (Set.mem_univ _)
    hx1 m
/-- Under the Bethe ansatz equations, `I` is a flat section over the orbit `\mathcal{O}_{x^0}`. -/
theorem integralSection_flat_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (hIR : IsIntegralRepOn a b D L φ ψ w g)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) {s0 : Fin r → ℂ} {x0 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hbae : SatisfiesAddBAE a k φ s0 x0) :
    IsAddFlatSectionOn a (addOrbit a x0) L (integralSection a k φ ψ w s0 x0) := fun x1 hx1 m ↦ by
  rw [integralSection_shift_on hD h hIR ha hb hp0 hx1 m]
  simp [(satisfiesAddBAE_iff a k φ s0 x0).mp hbae]
/-- Global flat-section theorem under the Bethe ansatz equations. -/
theorem integralSection_flat (h : IsRankOneAddFlatConn a b φ ψ) (hIR : IsIntegralRep a b L φ ψ w g)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) {s0 : Fin r → ℂ} {x0 : Fin n → ℂ}
    (hbae : SatisfiesAddBAE a k φ s0 x0) :
    IsAddFlatSectionOn a (addOrbit a x0) L (integralSection a k φ ψ w s0 x0) :=
  integralSection_flat_on (isJointAddShiftInvariant_univ a) h hIR ha hb (Set.mem_univ _) hbae
/-- Under the Bethe ansatz equations, `I` is an eigensection of all monodromy operators on `D`. -/
theorem integralSection_eigen_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (hIR : IsIntegralRepOn a b D L φ ψ w g)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hx1 : x1 ∈ addOrbit a x0) (hbae : SatisfiesAddBAE a k φ s0 x0)
    (m : Fin n) :
    (addMonodromy a k L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1) =
      rankOneMonodromyX a k ψ m s0 x0 • integralSection a k φ ψ w s0 x0 x1 := by
  rw [addMonodromy_integralSection_on hD h hIR ha hb hp0 hx1 m]
  simp [(satisfiesAddBAE_iff a k φ s0 x0).mp hbae]
/-- Global monodromy eigensection theorem under the Bethe ansatz equations. -/
theorem integralSection_eigen (h : IsRankOneAddFlatConn a b φ ψ)
    (hIR : IsIntegralRep a b L φ ψ w g) (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a)
    {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ} (hx1 : x1 ∈ addOrbit a x0)
    (hbae : SatisfiesAddBAE a k φ s0 x0) (m : Fin n) :
    (addMonodromy a k L m x1 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x1) =
      rankOneMonodromyX a k ψ m s0 x0 • integralSection a k φ ψ w s0 x0 x1 :=
  integralSection_eigen_on (isJointAddShiftInvariant_univ a) h hIR ha hb (Set.mem_univ _) hx1 hbae m
/-- Explicit product expansion of the basepoint eigenvector `I(x^0)`. -/
theorem integralSection_base_eq_prod (ha : a ≠ 0) (k : ℕ) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) :
    integralSection a k φ ψ w s0 x0 x0 = ∑ j : Fin r → Fin k,
      (∏ i : Fin r, ∏ d ∈ Finset.range (j i : ℕ),
        φ i (fun t ↦ if (t : ℕ) < (i : ℕ) then s0 t + ((j t : ℕ) : ℂ) * a
          else if t = i then s0 i + (d : ℂ) * a else s0 t) x0) •
        w (fun i ↦ s0 i + ((j i : ℕ) : ℂ) * a) x0 := by
  rw [integralSection, discreteIntegral]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [parallelTransport_nat_eq_prod ha]
/-- At `x^0`, `I(x^0)` is an eigenvector of `\tilde L_m(x^0)` with eigenvalue `\tilde \psi_m`. -/
theorem integralSection_eigen_at_base_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (hIR : IsIntegralRepOn a b D L φ ψ w g)
    (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a) {s0 : Fin r → ℂ} {x0 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ D) (hbae : SatisfiesAddBAE a k φ s0 x0) (m : Fin n) :
    (addMonodromy a k L m x0 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x0) =
      rankOneMonodromyX a k ψ m s0 x0 • integralSection a k φ ψ w s0 x0 x0 :=
  integralSection_eigen_on hD h hIR ha hb hp0 (mem_addOrbit_self a x0) hbae m
/-- Global basepoint eigenvector corollary. -/
theorem integralSection_eigen_at_base (h : IsRankOneAddFlatConn a b φ ψ)
    (hIR : IsIntegralRep a b L φ ψ w g) (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a)
    {s0 : Fin r → ℂ} {x0 : Fin n → ℂ} (hbae : SatisfiesAddBAE a k φ s0 x0) (m : Fin n) :
    (addMonodromy a k L m x0 : V →ₗ[ℂ] V) (integralSection a k φ ψ w s0 x0 x0) =
      rankOneMonodromyX a k ψ m s0 x0 • integralSection a k φ ψ w s0 x0 x0 :=
  integralSection_eigen_at_base_on (isJointAddShiftInvariant_univ a) h hIR ha hb (Set.mem_univ _)
    hbae m
/-- Independence of `I_{(s^0; x^0)}` on basepoint `(s^0; x^0)` up to nonzero transport on `D`. -/
theorem integralSection_indep_on (hD : IsJointAddShiftInvariant a D)
    (h : IsRankOneAddFlatConnOn a b D φ ψ) (ha : a ≠ 0) {k : ℕ} (hb : b = (k : ℂ) * a)
    {s0 sBar : Fin r → ℂ} {x0 xBar x1 : Fin n → ℂ} (hp0 : (s0, x0) ∈ D)
    (hBar : (sBar, xBar) ∈ addJointOrbit a s0 x0) (hx1 : x1 ∈ addOrbit a x0)
    (hbae : SatisfiesAddBAE a k φ s0 x0)
    (hw : ∀ s x, (s, x) ∈ D → ∀ l : Fin r, w (addShift s l b) x = w s x) :
    integralSection a k φ ψ w s0 x0 x1 =
      parallelTransport a φ ψ (s0, x0) (sBar, xBar) • integralSection a k φ ψ w sBar xBar x1 := by
  let G : (Fin r → ℂ) → (Fin n → ℂ) → V := fun s x ↦
    parallelTransport a φ ψ (s0, x0) (s, x) • integralSection a k φ ψ w s x x1
  have hGx : ∀ s x, (s, x) ∈ addJointOrbit a s0 x0 → ∀ m : Fin n,
      G s (addShift x m a) = G s x := fun s x hp m ↦ by
    have hpD := addJointOrbit_subset hD hp0 hp
    have hx1' : x1 ∈ addOrbit a x := addOrbit_eq_of_mem hp.2 ▸ hx1
    have hst : integralSection a k φ ψ w s x x1 =
        ψ m s x • integralSection a k φ ψ w s (addShift x m a) x1 := by
      rw [integralSection, integralSection, discreteIntegral, discreteIntegral, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, parallelTransport_shift_start_x_on
        hD h ha hpD ⟨⟨fun i ↦ (j i : ℕ), by ext i; simp⟩, hx1'⟩ m]
    simp only [G, parallelTransport_step_x_on hD h ha hp0 hp m, mul_comm (ψ m s x), mul_smul, ← hst]
  have hGs : ∀ s x, (s, x) ∈ addJointOrbit a s0 x0 → ∀ l : Fin r,
      G (addShift s l a) x = G s x := fun s x hp l ↦ by
    have hpD := addJointOrbit_subset hD hp0 hp
    have hx1' : x1 ∈ addOrbit a x := addOrbit_eq_of_mem hp.2 ▸ hx1
    have hbaep := satisfiesAddBAE_of_mem_orbit hD h hb hp0 hp hbae
    have hst : integralSection a k φ ψ w s x x1 =
        φ l s x • integralSection a k φ ψ w (addShift s l a) x x1 := by
      rw [integralSection, integralSection, discreteIntegral, discreteIntegral, Finset.smul_sum,
        sum_pi_fin_split k l, sum_pi_fin_split k l]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjl : (j l : ℕ) = 0 := (Finset.mem_filter.mp hj).2
      let s' : Fin r → ℂ := fun i ↦ s i + ((j i : ℕ) : ℂ) * a
      have hs'_mem : (s', x1) ∈ addJointOrbit a s x :=
        ⟨⟨fun i ↦ (j i : ℕ), by ext i; simp [s']⟩, hx1'⟩
      let F : ℕ → V := fun t ↦ parallelTransport a φ ψ (s, x)
        (addShift s' l ((t : ℂ) * a), x1) • w (addShift s' l ((t : ℂ) * a)) x1
      have hL : (∑ t : Fin k, parallelTransport a φ ψ (s, x) (fun i ↦ s i + ((Function.update j l t
          i : ℕ) : ℂ) * a, x1) • w (fun i ↦ s i + ((Function.update j l t i : ℕ) : ℂ) * a) x1) =
          ∑ t : Fin k, F t.1 := Finset.sum_congr rfl fun t _ ↦ by rw [gridPt_update a s j l hjl t]
      have hR : (∑ t : Fin k, φ l s x • (parallelTransport a φ ψ (addShift s l a, x)
          (fun i ↦ addShift s l a i + ((Function.update j l t i : ℕ) : ℂ) * a, x1) •
          w (fun i ↦ addShift s l a i + ((Function.update j l t i : ℕ) : ℂ) * a) x1)) =
          ∑ t : Fin k, F (t.1 + 1) := Finset.sum_congr rfl fun t _ ↦ by
        have hpt : (fun i ↦ addShift s l a i + ((Function.update j l t i : ℕ) : ℂ) * a) =
            addShift s' l (((t.1 + 1 : ℕ) : ℂ) * a) := funext fun i ↦ by
          by_cases hi : i = l
          · subst hi; simp only [s', hjl, addShift_apply, ↓reduceIte, Function.update_self,
              Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]; ring
          · simp [s', hi]
        have hmt : (addShift s' l (((t.1 + 1 : ℕ) : ℂ) * a), x1) ∈ addJointOrbit a s x :=
          ⟨by simpa using addShift_int_mem_addOrbit hs'_mem.1 l (t.1 + 1 : ℕ), hx1'⟩
        rw [hpt, smul_smul, ← parallelTransport_shift_start_s_on hD h ha hpD hmt l]
      rw [hL, hR, Fin.sum_univ_eq_sum_range F k, Fin.sum_univ_eq_sum_range (fun t ↦ F (t + 1)) k]
      have hFk : F k = F 0 := by simp only [F, Nat.cast_zero, zero_mul, addShift_zero]; rw
        [parallelTransport_shift_k_s_on hD h ha hb hpD hs'_mem l, hbaep l, one_mul, ← hb,
          hw s' x1 (addJointOrbit_subset hD hpD hs'_mem) l]
      exact (sub_eq_zero.mp ((by rw [← Finset.sum_sub_distrib, Finset.sum_range_sub F k] :
        ∑ t ∈ Finset.range k, F (t + 1) - ∑ t ∈ Finset.range k, F t = F k - F 0).trans
        (sub_eq_zero.mpr hFk))).symm
    simp only [G, parallelTransport_step_s_on hD h ha hp0 hp l, mul_comm (φ l s x), mul_smul, ← hst]
  have heq := eq_on_jointOrbit_of_shift (f := G) (isJointAddShiftInvariant_addJointOrbit a s0 x0)
    hGs hGx (mem_addJointOrbit_self a s0 x0) hBar; simpa [G, ha] using heq.symm
/-- Global basepoint-independence theorem for `I_{(s^0; x^0)}`. -/
theorem integralSection_indep (h : IsRankOneAddFlatConn a b φ ψ) (ha : a ≠ 0)
    {k : ℕ} (hb : b = (k : ℂ) * a) {s0 sBar : Fin r → ℂ} {x0 xBar x1 : Fin n → ℂ}
    (hBar : (sBar, xBar) ∈ addJointOrbit a s0 x0) (hx1 : x1 ∈ addOrbit a x0)
    (hbae : SatisfiesAddBAE a k φ s0 x0) (hw : ∀ s x, ∀ l : Fin r, w (addShift s l b) x = w s x) :
    integralSection a k φ ψ w s0 x0 x1 =
      parallelTransport a φ ψ (s0, x0) (sBar, xBar) • integralSection a k φ ψ w sBar xBar x1 :=
  integralSection_indep_on (isJointAddShiftInvariant_univ a) h ha hb (Set.mem_univ _) hBar hx1 hbae
    fun s x _ l ↦ hw s x l
end IntegralRepTheorems
end IntegralRepresentation

/-- Unconditional non-degenerate (`n = 2, r = 1, k = 2`) global witness on `Fin 2 → ℂ` for
Sections 2–3.7 (`IsAddFlatConn`, `IsRankOneAddFlatConn`, `IsIntegralRep`, `SatisfiesAddBAE`,
`IsAddFlatSection`, `discreteStokes`, and `integralSection_indep`). -/
theorem exists_joint_witness_addConn_univ :
    ∃ (a b : ℂ) (L : Fin 2 → (Fin 2 → ℂ) → LinearMap.GeneralLinearGroup ℂ (Fin 2 → ℂ))
      (φ : Fin 1 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ) (ψ : Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ)
      (w : (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ) (s0 sBar : Fin 1 → ℂ)
      (g : Fin 1 → Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ) (x0 xBar x1 : Fin 2 → ℂ),
      a ≠ 0 ∧ b = 2 * a ∧ IsAddShiftInvariant a (Set.univ : Set (Fin 2 → ℂ)) ∧
      IsJointAddShiftInvariant a (Set.univ : Set ((Fin 1 → ℂ) × (Fin 2 → ℂ))) ∧
      IsAddFlatConn a b L ∧ L 0 ≠ L 1 ∧
      (∀ m (c : ℂ), (L m x0 : Module.End ℂ (Fin 2 → ℂ)) ≠ c • 1) ∧
      IsRankOneAddFlatConn a b φ ψ ∧ φ 0 ≠ 1 ∧ ψ 0 ≠ ψ 1 ∧ IsIntegralRep a b L φ ψ w g ∧
      (∀ s x, w s x ≠ 0) ∧ (∀ l m s x, g l m s x ≠ 0) ∧ SatisfiesAddBAE a 2 φ s0 x0 ∧
      IsAddFlatSection a L (integralSection a 2 φ ψ w s0 x0) ∧
      integralSection a 2 φ ψ w s0 x0 x0 ≠ 0 ∧ integralSection a 2 φ ψ w s0 x0 x1 ≠ 0 ∧
      sBar ≠ s0 ∧ xBar ≠ x0 ∧ x1 ≠ x0 ∧ (sBar, xBar) ∈ addJointOrbit a s0 x0 ∧
      x1 ∈ addOrbit a x0 ∧ parallelTransport a φ ψ (s0, x0) (sBar, xBar) ≠ 0 ∧
      parallelTransport a φ ψ (s0, x0) (sBar, xBar) ≠ 1 ∧
      integralSection a 2 φ ψ w s0 x0 x1 =
        parallelTransport a φ ψ (s0, x0) (sBar, xBar) • integralSection a 2 φ ψ w sBar xBar x1 ∧
      discreteIntegralFixed a 2 φ ψ s0 x0 0 (g 0 0) x1 ≠ 0 ∧
      (∀ m, (addMonodromy a 2 L m x1 : Module.End ℂ (Fin 2 → ℂ))
        (integralSection a 2 φ ψ w s0 x0 x1) =
        rankOneMonodromyX a 2 ψ m s0 x0 • integralSection a 2 φ ψ w s0 x0 x1) := by
  classical
  let E : ℂ → ℂ := fun z ↦ if ∃ n : ℤ, z = 2 * n then 1 else -1
  have hE2 (z : ℂ) : E (z + 2) = E z := if_congr
    ⟨fun ⟨n, h⟩ ↦ ⟨n - 1, by rw [← add_sub_cancel_right z 2, h]; push_cast; ring⟩,
     fun ⟨n, h⟩ ↦ ⟨n + 1, by rw [h]; push_cast; ring⟩⟩ rfl rfl
  let mk (d₀ d₁ : ℂ) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) : LinearMap.GeneralLinearGroup ℂ (Fin 2 → ℂ) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin 2 → ℂ)).symm
      { toFun := fun v ↦ ![d₀ * v 0, d₁ * v 1], invFun := fun v ↦ ![d₀⁻¹ * v 0, d₁⁻¹ * v 1]
        map_add' := fun u v ↦ by ext i; match i with | 0 | 1 => simp [mul_add]
        map_smul' := fun c u ↦ by ext i; match i with | 0 | 1 => simp; ring
        left_inv := fun v ↦ by ext i; match i with | 0 => simp [h₀] | 1 => simp [h₁]
        right_inv := fun v ↦ by ext i; match i with | 0 => simp [h₀] | 1 => simp [h₁] }
  have hmk (d₀ d₁ : ℂ) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) (v : Fin 2 → ℂ) (i : Fin 2) :
      (mk d₀ d₁ h₀ h₁ : Module.End ℂ (Fin 2 → ℂ)) v i = ![d₀, d₁] i * v i := by
    rw [← LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]; match i with | 0 | 1 => rfl
  let L : Fin 2 → (Fin 2 → ℂ) → LinearMap.GeneralLinearGroup ℂ (Fin 2 → ℂ) :=
    fun m _ ↦ ![mk 2 3 (by norm_num) (by norm_num), mk 5 7 (by norm_num) (by norm_num)] m
  let φ : Fin 1 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ := fun _ _ _ ↦ -1
  let ψ : Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → ℂ := fun m _ _ ↦ ![2, 5] m
  let w : (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ := fun s _ ↦ ![E (s 0), 1]
  let g : Fin 1 → Fin 2 → (Fin 1 → ℂ) → (Fin 2 → ℂ) → Fin 2 → ℂ := fun _ m _ _ ↦ ![0, ![1/2, 1] m]
  let s0 : Fin 1 → ℂ := ![0]; let sBar : Fin 1 → ℂ := ![1]
  let x0 : Fin 2 → ℂ := ![0, 0]; let xBar : Fin 2 → ℂ := ![1, 1]; let x1 : Fin 2 → ℂ := ![1, 0]
  have hL : IsAddFlatConn 1 2 L := (isAddFlatConn_iff 1 2 L).mpr
    ⟨fun _ l m ↦ Units.ext (LinearMap.ext fun v ↦ by
      ext i; simp only [Units.val_mul, mul_apply_eq_comp, L]
      match l, m with | 0, 0 | 1, 1 => rfl | 0, 1 | 1, 0 => simp [hmk]; ring), fun _ _ _ ↦ rfl⟩
  have h1r : IsRankOneAddFlatConn 1 2 φ ψ := ⟨fun _ _ _ _ ↦ by norm_num [φ],
    fun _ _ _ m ↦ (by match m with | 0 | 1 => norm_num [ψ]), fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ by simp [φ],
    fun _ _ _ _ _ ↦ by simp [ψ, mul_comm], fun _ _ _ _ _ ↦ by simp [φ, ψ, mul_comm]⟩
  have hIR : IsIntegralRep 1 2 L φ ψ w g := ⟨fun s _ _ l ↦ (by
      rw [Fin.eq_zero l]; ext i; match i with | 0 => simp [w, hE2] | 1 => rfl),
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun s x _ m ↦ (by
      ext i; match m, i with
        | 0, 0 | 1, 0 => simp [ψ, L, hmk, w, φ, g]
        | 0, 1 | 1, 1 => simp [ψ, L, hmk, w, φ, g]; norm_num)⟩
  have hbae : SatisfiesAddBAE 1 2 φ s0 x0 := fun _ ↦ by simp [rankOneMonodromyS, φ]
  have hsB : sBar = addShift s0 0 1 := by ext i; rw [Fin.eq_zero i]; simp [sBar, s0]
  have hx1' : x1 = addShift x0 0 1 := by ext i; match i with | 0 | 1 => simp [x1, x0]
  have hxB : xBar = addShift x1 1 1 := by ext i; match i with | 0 | 1 => simp [xBar, x1]
  have hBar : (sBar, xBar) ∈ addJointOrbit 1 s0 x0 :=
    ⟨⟨![1], by rw [hsB]; ext i; rw [Fin.eq_zero i]; simp⟩,
      ⟨![1, 1], by ext i; match i with | 0 | 1 => simp [xBar, x0]⟩⟩
  have hx1_orb : x1 ∈ addOrbit 1 x0 := ⟨![1, 0], by ext i; match i with | 0 | 1 => simp [x1, x0]⟩
  have hpt10 : parallelTransport 1 φ ψ (s0, x0) (s0, x1) = 2 := by
    rw [hx1', parallelTransport_step_x h1r one_ne_zero (mem_addJointOrbit_self 1 s0 x0) 0,
      parallelTransport_self one_ne_zero]; simp [ψ]
  have hptB : parallelTransport 1 φ ψ (s0, x0) (sBar, xBar) = -10 := by
    rw [hxB, parallelTransport_step_x h1r one_ne_zero (⟨hBar.1, hx1_orb⟩ :
      (sBar, x1) ∈ addJointOrbit 1 s0 x0) 1, hx1', parallelTransport_step_x h1r one_ne_zero
      (⟨hBar.1, mem_addOrbit_self 1 x0⟩ : (sBar, x0) ∈ addJointOrbit 1 s0 x0) 0, hsB,
      parallelTransport_step_s h1r one_ne_zero (mem_addJointOrbit_self 1 s0 x0) 0,
      parallelTransport_self one_ne_zero]; simp [φ, ψ]; norm_num
  have hsum (f : (Fin 1 → Fin 2) → Fin 2 → ℂ) : (∑ j, f j) = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ (fun c ↦ f fun _ ↦ c)
      (fun j ↦ congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)), Fin.sum_univ_two]
  have hE0 : E 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, by simp⟩ h
  have hE1 : E 1 = -1 := ite_eq_right_iff.mpr
    fun ⟨n, h⟩ ↦ absurd (by exact_mod_cast h : (1 : ℤ) = 2 * n) (by omega)
  have hint0_ne : integralSection 1 2 φ ψ w s0 x0 x0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; rw [integralSection_base_eq_prod one_ne_zero, hsum] at h0
    simp [φ, w, s0, hE0, hE1] at h0; norm_num at h0
  have hflat : IsAddFlatSection 1 L (integralSection 1 2 φ ψ w s0 x0) := fun x _ l ↦ by
    by_cases hx : x ∈ addOrbit 1 x0
    · exact integralSection_flat h1r hIR one_ne_zero (by norm_num) hbae x hx l
    · have hzero : ∀ y ∉ addOrbit 1 x0, integralSection 1 2 φ ψ w s0 x0 y = 0 := fun y hy ↦ by
        simp only [integralSection, discreteIntegral]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [parallelTransport]; split_ifs with hm <;> [exact absurd hm.2 hy; exact zero_smul _ _]
      rw [hzero _ fun h ↦ hx (by simpa using addShift_int_mem_addOrbit h l (-1)),
        hzero _ hx, map_zero]
  have hint1_ne : integralSection 1 2 φ ψ w s0 x0 x1 ≠ 0 := fun h ↦ hint0_ne <| by
    have heq := hflat x0 (Set.mem_univ _) 0; rw [← hx1', h] at heq
    exact (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin 2 → ℂ) (L 0 x0)).injective
      (by simpa [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv] using heq.symm)
  have hfix : (discreteIntegralFixed 1 2 φ ψ s0 x0 0 (g 0 0) x1) 1 = 1 := by
    rw [discreteIntegralFixed, Finset.sum_filter, hsum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, ↓reduceIte, Fin.val_one]
    rw [show (fun i : Fin 1 ↦ s0 i + ((0 : ℕ) : ℂ) * (1 : ℂ)) = s0 by ext i; simp, hpt10]; simp [g]
  refine ⟨1, 2, L, φ, ψ, w, s0, sBar, g, x0, xBar, x1, one_ne_zero, by norm_num,
    isAddShiftInvariant_univ 1, isJointAddShiftInvariant_univ 1, hL,
    fun h ↦ absurd (congrFun (congrArg (fun f ↦ (f x0 : Module.End ℂ (Fin 2 → ℂ)) ![1, 0]) h) 0)
      (by simp [L, hmk]),
    fun m c h ↦ by
      have h0 := congrFun (congrArg (fun f : Module.End ℂ _ ↦ f ![1, 0]) h) 0
      have h1 := congrFun (congrArg (fun f : Module.End ℂ _ ↦ f ![0, 1]) h) 1
      match m with | 0 | 1 => simp [L, hmk] at h0 h1; norm_num [← h0] at h1,
    h1r,
    fun h ↦ absurd (congrFun (congrFun h s0) x0)
      (by change (-1 : ℂ) ≠ 1; rw [← sub_ne_zero]; norm_num),
    fun h ↦ absurd (congrFun (congrFun h s0) x0) (by simp [ψ]), hIR,
    fun s x h ↦ absurd (congrFun h 0) (by simp only [w]; dsimp [E]; split_ifs <;> norm_num),
    fun l m s x h ↦ absurd (congrFun h 1) (by match m with | 0 | 1 => simp [g]),
    hbae, hflat, hint0_ne, hint1_ne, fun h ↦ absurd (congrFun h 0) (by simp [sBar, s0]),
    fun h ↦ absurd (congrFun h 0) (by simp [xBar, x0]),
    fun h ↦ absurd (congrFun h 0) (by simp [x1, x0]), hBar, hx1_orb,
    by rw [hptB]; norm_num, by rw [hptB, ← sub_ne_zero]; norm_num,
    integralSection_indep h1r one_ne_zero (by norm_num) hBar hx1_orb hbae
      (fun s x l ↦ hIR.w_per_s s x (Set.mem_univ _) l),
    fun h ↦ absurd (congrFun h 1) (by simp [hfix]),
    fun m ↦ integralSection_eigen h1r hIR one_ne_zero (by norm_num) hx1_orb hbae m⟩
end
end Papers.arxiv_2609_17742
