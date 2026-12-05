module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard and Luca Sabatini,
"Expanding groups with large diameter", arXiv:2602.13582 (v1),
https://arxiv.org/abs/2602.13582. Original paper copyright (c) 2026 Sean Eberhard and
Luca Sabatini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import PaperLib.GroupTheory.KazhdanConstant.CayleyGap
public import PaperLib.InformationTheory.Coding.LeeMetric.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.FullyDeletedModule
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Probability.UniformOn

/-!
# Core Definitions for Expanding Groups with Large Diameter (`arXiv:2602.13582v1`)

Shared definitions, canonical carrier aliases, and `@[simp]` / equation API for the formalization
of Sean Eberhard and Luca Sabatini, *Expanding groups with large diameter* (`arXiv:2602.13582v1`).
-/

open scoped BigOperators

namespace Papers.arxiv_2602_13582

/-- The `2|S|`-regular Cayley multigraph `Cay(G, S)` of a group `G` with respect to `S ⊆ G`. -/
public abbrev cayleyMultigraph := Group.cayleyMultigraph

/-- Spectral gap of the normalized adjacency matrix of `cayleyMultigraph G S`. -/
public noncomputable abbrev cayleySpectralGap := Group.cayleySpectralGap

/-- A finite Serre multigraph is an `ε`-expander if its spectral gap is at least `ε`. -/
public abbrev IsExpander := TauCeti.SerreGraph.IsExpander

/-- Kazhdan constant `κ(G, S)` over unitary representations with no nonzero invariant vectors. -/
public noncomputable abbrev kazhdanConstant := Group.kazhdanConstant

/-- Almost-invariance predicate `‖π(s)ξ - ξ‖ < ε‖ξ‖` for all `s ∈ S`. -/
public abbrev IsAlmostInvariant {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V) (S : Set G) (ε : ℝ) (ξ : V) : Prop :=
  ContRepresentation.IsAlmostInvariant π S ε ξ

/-- The `ZMod p`-submodule of constant vectors in `(ℤ/pℤ)^n`, `Equiv.Perm.diagSubmodule`. -/
public abbrev constSubmodule (n p : ℕ) : Submodule (ZMod p) (Fin n → ZMod p) :=
  Equiv.Perm.diagSubmodule (ZMod p) n

/-- The deleted permutation submodule `V₀ = {v ∈ (ℤ/pℤ)^n | ∑ i, v i = 0}`,
`Equiv.Perm.zeroSumSubmodule`. -/
public abbrev deletedPermSubmodule (n p : ℕ) : Submodule (ZMod p) (Fin n → ZMod p) :=
  Equiv.Perm.zeroSumSubmodule (ZMod p) n

/-- The canonical complex additive character `e_p(x) = exp(2πi x / p)` on `ZMod p`
(`ZMod.stdAddChar`). -/
public noncomputable abbrev expChar (p : ℕ) [NeZero p] (x : ZMod p) : ℂ :=
  ZMod.stdAddChar x

public section

/-- The all-ones vector `(1, …, 1)` in `(ℤ/pℤ)^n`. -/
def allOnesVec (n p : ℕ) : Fin n → ZMod p := fun _ ↦ 1

lemma allOnesVec_def (n p : ℕ) : allOnesVec n p = fun _ ↦ 1 := (rfl)

@[simp, grind =]
lemma allOnesVec_apply (n p : ℕ) (i : Fin n) : allOnesVec n p i = 1 := (rfl)

lemma constSubmodule_def (n p : ℕ) :
    constSubmodule n p = Submodule.span (ZMod p) {allOnesVec n p} := (rfl)

lemma mem_constSubmodule_iff {n p : ℕ} {w : Fin n → ZMod p} :
    w ∈ constSubmodule n p ↔ ∃ c : ZMod p, w = Function.const (Fin n) c := by
  rw [constSubmodule, Equiv.Perm.mem_diagSubmodule_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun i ↦ congrFun hc i⟩⟩

lemma deletedPermSubmodule_def (n p : ℕ) :
    deletedPermSubmodule n p = Equiv.Perm.zeroSumSubmodule (ZMod p) n := (rfl)

lemma mem_deletedPermSubmodule_iff {n p : ℕ} {v : Fin n → ZMod p} :
    v ∈ deletedPermSubmodule n p ↔ ∑ i : Fin n, v i = 0 :=
  Equiv.Perm.mem_zeroSumSubmodule_iff (ZMod p) n

lemma mem_deletedPermSubmodule_iff_dotProduct {n p : ℕ} {v : Fin n → ZMod p} :
    v ∈ deletedPermSubmodule n p ↔ dotProduct v (allOnesVec n p) = 0 := by
  simp [dotProduct]

/-- Scoped decidable membership predicate for `deletedPermSubmodule n p`. -/
scoped instance instDecidablePredMemDeletedPermSubmodule (n p : ℕ) :
    DecidablePred (· ∈ deletedPermSubmodule n p) :=
  fun v ↦ decidable_of_iff (∑ i : Fin n, v i = 0) mem_deletedPermSubmodule_iff.symm

/-- Right coordinate action of `σ : Equiv.Perm (Fin n)` on `w : Fin n → ZMod p`, `i ↦ w (σ i)`,
defined via `Equiv.Perm.permActionEquiv`. -/
def permActVec {n p : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ZMod p) : Fin n → ZMod p :=
  Equiv.Perm.permActionEquiv (ZMod p) n σ⁻¹ w

lemma permActVec_def {n p : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ZMod p) :
    permActVec σ w = fun i ↦ w (σ i) := (rfl)

@[simp, grind =]
lemma permActVec_apply {n p : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ZMod p) (i : Fin n) :
    permActVec σ w i = w (σ i) := (rfl)

@[simp] lemma permActVec_one {n p : ℕ} (w : Fin n → ZMod p) : permActVec 1 w = w := (rfl)

@[simp]
lemma permActVec_mul {n p : ℕ} (τ σ : Equiv.Perm (Fin n)) (w : Fin n → ZMod p) :
    permActVec (τ * σ) w = permActVec σ (permActVec τ w) := (rfl)

/-- The deleted permutation submodule is invariant under coordinate permutations. -/
lemma permActVec_mem_deletedPermSubmodule {n p : ℕ} (σ : Equiv.Perm (Fin n))
    {v : Fin n → ZMod p} (hv : v ∈ deletedPermSubmodule n p) :
    permActVec σ v ∈ deletedPermSubmodule n p :=
  Equiv.Perm.permActionEquiv_mem_zeroSumSubmodule (ZMod p) n σ⁻¹ hv

lemma expChar_def (p : ℕ) [NeZero p] (x : ZMod p) :
    expChar p x = ZMod.stdAddChar x := (rfl)

lemma expChar_zero (p : ℕ) [NeZero p] : expChar p 0 = 1 :=
  AddChar.map_zero_eq_one ZMod.stdAddChar

lemma norm_expChar (p : ℕ) [NeZero p] (x : ZMod p) : ‖expChar p x‖ = 1 := by
  rw [expChar_def, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- The normalized permutational exponential sum `λ_{v, w} = (n!)⁻¹ ∑_{σ ∈ S_n} e_p(⟨v, w^σ⟩)`. -/
noncomputable def permExpSum {n p : ℕ} [NeZero p] (v w : Fin n → ZMod p) : ℂ :=
  (Nat.factorial n : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), expChar p (dotProduct v (permActVec σ w))

lemma permExpSum_def {n p : ℕ} [NeZero p] (v w : Fin n → ZMod p) :
    permExpSum v w =
      (Nat.factorial n : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), expChar p (dotProduct v (permActVec σ w)) := (rfl)

/-- The support-one coordinate vector `(u, 0, …, 0) ∈ (ℤ/pℤ)^n`. -/
def singleCoordVec (n p : ℕ) (u : ZMod p) : Fin n → ZMod p :=
  fun i ↦ if (i : ℕ) = 0 then u else 0

lemma singleCoordVec_def (n p : ℕ) (u : ZMod p) :
    singleCoordVec n p u = fun i : Fin n ↦ if (i : ℕ) = 0 then u else 0 := (rfl)

@[simp]
lemma singleCoordVec_apply (n p : ℕ) (u : ZMod p) (i : Fin n) :
    singleCoordVec n p u i = if (i : ℕ) = 0 then u else 0 := (rfl)

/-- The support-one permutational exponential sum `λ_v(u) = permExpSum v (singleCoordVec n p u)`. -/
noncomputable def singleExpSum {n p : ℕ} [NeZero p] (v : Fin n → ZMod p) (u : ZMod p) : ℂ :=
  permExpSum v (singleCoordVec n p u)

lemma singleExpSum_def {n p : ℕ} [NeZero p] (v : Fin n → ZMod p) (u : ZMod p) :
    singleExpSum v u = permExpSum v (singleCoordVec n p u) := (rfl)

/-- The `Finset` of nonzero elements of `ZMod p`. -/
def nonzeroZModFinset (p : ℕ) [NeZero p] : Finset (ZMod p) := Finset.univ.erase 0

lemma nonzeroZModFinset_def (p : ℕ) [NeZero p] : nonzeroZModFinset p = Finset.univ.erase 0 := (rfl)

@[simp, grind =]
lemma mem_nonzeroZModFinset_iff {p : ℕ} [NeZero p] {u : ZMod p} :
    u ∈ nonzeroZModFinset p ↔ u ≠ 0 := by simp [nonzeroZModFinset_def]

/-- The `Finset` of nonconstant vectors `(ℤ/pℤ)^n \ constSubmodule n p`. -/
noncomputable def nonconstVecFinset (n p : ℕ) [NeZero p] : Finset (Fin n → ZMod p) := by
  classical exact Finset.univ.filter (· ∉ constSubmodule n p)

@[simp, grind =]
lemma mem_nonconstVecFinset_iff {n p : ℕ} [NeZero p] {w : Fin n → ZMod p} :
    w ∈ nonconstVecFinset n p ↔ w ∉ constSubmodule n p := by
  classical simp [nonconstVecFinset]

/-- Uniform counting probability measure on `deletedPermSubmodule n p`. -/
noncomputable def uniformDeletedPermProb (n p : ℕ) [NeZero p]
    (E : Set (deletedPermSubmodule n p)) : ℝ :=
  (@ProbabilityTheory.uniformOn (deletedPermSubmodule n p) ⊤
    ((Finset.univ : Finset (deletedPermSubmodule n p)) : Set (deletedPermSubmodule n p))).real E

lemma uniformDeletedPermProb_def (n p : ℕ) [NeZero p] (E : Set (deletedPermSubmodule n p)) :
    uniformDeletedPermProb n p E =
      (@ProbabilityTheory.uniformOn (deletedPermSubmodule n p) ⊤
        ((Finset.univ : Finset (deletedPermSubmodule n p)) :
          Set (deletedPermSubmodule n p))).real E := (rfl)

/-- Left coordinate-permutation action of `Equiv.Perm (Fin n)` by group automorphisms on
`Multiplicative (deletedPermSubmodule n p)`, induced by `Equiv.Perm.permZeroSumMap`. -/
def deletedPermMulAction (n p : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (Multiplicative (deletedPermSubmodule n p)) where
  toFun σ :=
    { toFun := fun v ↦ Multiplicative.ofAdd (Equiv.Perm.permZeroSumMap (ZMod p) n σ
        (Multiplicative.toAdd v))
      invFun := fun v ↦ Multiplicative.ofAdd (Equiv.Perm.permZeroSumMap (ZMod p) n σ⁻¹
        (Multiplicative.toAdd v))
      left_inv := fun v ↦ Multiplicative.toAdd.injective (by
        ext i
        change (Multiplicative.toAdd v).1 (σ⁻¹ ((σ⁻¹)⁻¹ i)) = (Multiplicative.toAdd v).1 i
        simp)
      right_inv := fun v ↦ Multiplicative.toAdd.injective (by
        ext i
        change (Multiplicative.toAdd v).1 ((σ⁻¹)⁻¹ (σ⁻¹ i)) = (Multiplicative.toAdd v).1 i
        simp)
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (by ext i; rfl) }
  map_one' := by
    ext v : 1
    exact Multiplicative.toAdd.injective (by
      ext i
      change (Multiplicative.toAdd v).1 ((1 : Equiv.Perm (Fin n))⁻¹ i) =
        (Multiplicative.toAdd v).1 i
      simp)
  map_mul' σ τ := by
    ext v : 1
    exact Multiplicative.toAdd.injective (by
      ext i
      change (Multiplicative.toAdd v).1 ((σ * τ)⁻¹ i) = (Multiplicative.toAdd v).1 (τ⁻¹ (σ⁻¹ i))
      simp [mul_inv_rev])

lemma deletedPermMulAction_apply (n p : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Multiplicative (deletedPermSubmodule n p)) :
    deletedPermMulAction n p σ v =
      Multiplicative.ofAdd (Equiv.Perm.permZeroSumMap (ZMod p) n σ
        (Multiplicative.toAdd v)) := (rfl)

@[simp, grind =]
lemma toAdd_deletedPermMulAction_coe_apply (n p : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Multiplicative (deletedPermSubmodule n p)) (i : Fin n) :
    (Multiplicative.toAdd (deletedPermMulAction n p σ v)).1 i =
      (Multiplicative.toAdd v).1 (σ⁻¹ i) := (rfl)

end

/-- The finite semidirect product group `G_{n, p} = V₀(n, p) ⋊ S_n`. -/
public abbrev EberhardSabatiniGroup (n p : ℕ) : Type :=
  Multiplicative (deletedPermSubmodule n p) ⋊[deletedPermMulAction n p] Equiv.Perm (Fin n)

end Papers.arxiv_2602_13582
