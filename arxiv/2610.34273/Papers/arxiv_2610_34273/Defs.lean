module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.LinearAlgebra.Tensor.TensorDegeneration
public import PaperLib.Optimization.Conic.StrongDuality

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Weighted Graph Tensors, Spectral Edge Weights, and Cut Bounds

This module formalizes Section 2 (`sec:preliminaries`) and Appendix A (`app:cuts`) of Huanyi Zhou,
*Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`),
recalling shared tensor-semiring and conic-duality foundations from `PaperLib` and proving the
properties of edge tensors, weighted graph tensors `WT(Q)`, ordinary graph tensors `GT_q(G)`,
spectral edge weights `P^{(φ)}`, weighted graph and edge exponents `Γ_F(W)` and `τ_F(W)`, and
weighted maximum-cut flattening bounds.
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib
open scoped RealInnerProductSpace

theorem ifPos {P : Prop} {_ : Decidable P} {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

theorem ifNeg {P : Prop} {_ : Decidable P} {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

theorem difPos {P : Prop} {_ : Decidable P} {α : Sort*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if h' : P then a h' else b h') = a h := by split_ifs; rfl

theorem difNeg {P : Prop} {_ : Decidable P} {α : Sort*} {a : P → α} {b : ¬ P → α}
    (h : ¬ P) : (if h' : P then a h' else b h') = b h := by split_ifs; rfl

theorem continuous_finset_sum {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {f : ι → X → M} (s : Finset ι)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a :=
  continuous_finsetSum s hf

theorem continuous_finset_prod {ι X M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] {f : ι → X → M} (s : Finset ι)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∏ i ∈ s, f i a :=
  continuous_finsetProd s hf

theorem spectralPoint_map_prod {S : Type*} [CommSemiring S] [Preorder S]
    (φ : PaperLib.SpectralPoint S) {ι : Type*} (s : Finset ι) (f : ι → S) :
    φ (∏ i ∈ s, f i) = ∏ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, φ.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, φ.map_mul, ih, Finset.prod_insert ha]

theorem applyLocal_eq_of_entry {k : ℕ} {R : Type*} [CommSemiring R]
    {S T : PaperLib.TensorArray k R}
    (L : ∀ d : Fin k, Matrix (Fin (S.dims d)) (Fin (T.dims d)) R)
    (h : ∀ j : ∀ d, Fin (S.dims d),
      (∑ i : ∀ d, Fin (T.dims d), T.entry i * ∏ d : Fin k, L d (j d) (i d)) = S.entry j) :
    T.applyLocal S.dims_pos L = S :=
  (congrArg (PaperLib.TensorArray.mk S.dims S.dims_pos) (funext h)).trans (by cases S; rfl)

/-! ### Section 2.1–2.2 & 2.4 Recalls (`def:arrays` – `def:general-conic-cover`) -/

/-- **Definition 2.1 (`def:arrays`)**: `k`-th order tensor arrays with positive dimensions. -/
abbrev TensorArray := PaperLib.TensorArray

/-- **Definition 2.2 (`def:kronecker`)**: Kronecker direct sum `⊕_K` on tensor arrays. -/
abbrev kroneckerAdd := @PaperLib.TensorArray.kroneckerAdd

/-- **Definition 2.2 (`def:kronecker`)**: Kronecker product `⊗_K` on tensor arrays. -/
abbrev kroneckerMul := @PaperLib.TensorArray.kroneckerMul

/-- **Definition 2.3 (`def:construction`)**: leg-concatenation tensor construction `⊗_C`. -/
abbrev tensorConstruct := @PaperLib.TensorArray.tensorConstruct

/-- **Definition 2.3 (`def:construction`)**: diagonal tensor array `Id_k(q)`. -/
abbrev diagArray := @PaperLib.TensorArray.diagArray

/-- **Definition 2.4 (`def:restriction`)**: multilinear local matrix action `L · T`. -/
abbrev applyLocal := @PaperLib.TensorArray.applyLocal

/-- **Definition 2.4 (`def:restriction`)**: array restriction `S ≼ T`. -/
abbrev RestrictsTo := @PaperLib.TensorArray.RestrictsTo

/-- **Definition 2.4 (`def:restriction`)**: invertible local isomorphism `S ≅ T` on arrays. -/
abbrev ArrayIsomorphic := @PaperLib.TensorArray.Isomorphic

/-- **Definition 2.4 (`def:restriction`)**: mutual restriction `S ∼ T` on arrays. -/
abbrev ArrayMutuallyRestricts := @PaperLib.TensorArray.MutuallyRestricts

/-- **Definition 2.5 (`def:coordinate-permutations`)**: within-leg coordinate-permutation
equivalence `A ≡_perm B`. -/
abbrev CoordPermEquiv := @PaperLib.TensorArray.CoordPermEquiv

/-- **Definition 2.6 (`def:semiring`)**: the `k`-th order tensor semiring `Tens_k(R)`. -/
abbrev TensorSemiring := PaperLib.TensorSemiring

/-- Projection from `TensorArray k R` into `TensorSemiring k R`. -/
noncomputable abbrev ofArray := @PaperLib.TensorSemiring.ofArray

/-- Diagonal tensor `Id_k(q)` in `TensorSemiring k R`. -/
noncomputable abbrev diagTensor := @PaperLib.TensorSemiring.diagTensor

/-- Local isomorphism `S ≅ T` on `TensorSemiring k R`. -/
abbrev TensorIsomorphic := @PaperLib.TensorSemiring.Isomorphic

/-- Mutual restriction `S ∼ T` on `TensorSemiring k R`. -/
abbrev TensorMutuallyRestricts := @PaperLib.TensorSemiring.MutuallyRestricts

/-- **Definition 2.9 (`def:partial-direct-sum`)**: aligned partial direct sum `⊞_e`. -/
abbrev partialDirectSum := @PaperLib.TensorArray.partialDirectSum

/-- **Definition 2.10 (`def:multilinear-notation`)**: formal multilinear evaluation of an array `T`
on legwise symbol assignments `x : ∀ d : Fin k, Fin (T.dims d) → R`. -/
@[expose] def formalMultilinearEval {k : ℕ} {R : Type*} [CommSemiring R] (T : TensorArray k R)
    (x : ∀ d : Fin k, Fin (T.dims d) → R) : R :=
  ∑ i : ∀ d, Fin (T.dims d), T.entry i * ∏ d : Fin k, x d (i d)

theorem formalMultilinearEval_subst {k : ℕ} {R : Type*} [CommSemiring R]
    (T : TensorArray k R) {m : Fin k → ℕ} (hm : ∀ d, 0 < m d)
    (L : ∀ d : Fin k, Matrix (Fin (m d)) (Fin (T.dims d)) R)
    (y : ∀ d : Fin k, Fin (m d) → R) :
    formalMultilinearEval T (fun d i ↦ ∑ j : Fin (m d), L d j i * y d j) =
      formalMultilinearEval (applyLocal T hm L) y := by
  dsimp [formalMultilinearEval]
  simp_rw [PaperLib.TensorArray.applyLocal_entry, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.prod_mul_distrib, ← mul_assoc]

/-- **Definition 2.11 (`def:leg-permutation`)**: permutation of tensor legs `π T`. -/
noncomputable abbrev permuteLegs := @PaperLib.TensorSemiring.permuteLegs

/-- **Definition 2.12 (`def:rank`)**: tensor rank `R_F(T)`. -/
noncomputable abbrev tensorRank := @PaperLib.TensorSemiring.tensorRank

/-- **Definition 2.12 (`def:rank`)**: tensor subrank `Q_F(T)`. -/
noncomputable abbrev tensorSubrank := @PaperLib.TensorSemiring.tensorSubrank

/-- **Definition 2.13 (`def:asymptotic-rank`)**: asymptotic rank `aR_F(T)`. -/
noncomputable abbrev asymptoticRank := @PaperLib.TensorSemiring.asymptoticRank

/-- **Definition 2.13 (`def:asymptotic-rank`)**: asymptotic subrank `aQ_F(T)`. -/
noncomputable abbrev asymptoticSubrank := @PaperLib.TensorSemiring.asymptoticSubrank

/-- **Definition 2.14 (`def:strassen-preorder`)**: Strassen preordered semiring typeclass. -/
abbrev IsStrassenPreorder := PaperLib.IsStrassenPreorder

/-- **Definition 2.14 (`def:strassen-preorder`)**: asymptotic restriction `S ≲ T`. -/
abbrev AsymptoticLe := @PaperLib.StrassenPreorder.AsymptoticLe

/-- **Definition 2.15 (`def:degeneration`)**: degeneration `S ⊴ T` with leading degree `a`. -/
abbrev DegeneratesToWithOrder := @PaperLib.TensorSemiring.DegeneratesToWithOrder

/-- **Definition 2.15 (`def:degeneration`)**: polynomial degeneration `S ⊴ T`. -/
abbrev DegeneratesTo := @PaperLib.TensorSemiring.DegeneratesTo

/-- **Lemma 2.17 (`lem:degeneration-asymptotic`)**: Bini coefficient extraction `S ⊴ T → S ≲ T`
with explicit binomial overhead `Nat.choose (a * N + k - 1) (k - 1)`. -/
theorem lem_degeneration_asymptotic {k : ℕ} [Fact (2 ≤ k)] {F : Type*} [Field F]
    {S T : TensorSemiring k F} :
    (∀ a : ℕ, DegeneratesToWithOrder a S T → ∀ N : ℕ,
      S ^ N ≤ (Nat.choose (a * N + k - 1) (k - 1) : TensorSemiring k F) * T ^ N) ∧
    (DegeneratesTo S T → AsymptoticLe S T) :=
  ⟨fun _ h N ↦ h.pow_le_choose_mul N, fun h ↦ h.asymptoticLe⟩

/-- **Lemma 2.18 (`lem:rational-specialization`)**: rational rank bound over `RatFunc F` implies
degeneration over `F`. -/
theorem lem_rational_specialization {k : ℕ} [Fact (2 ≤ k)] {F : Type*} [Field F]
    (T : TensorSemiring k F) (r : ℕ)
    (hle : PaperLib.TensorSemiring.mapRingHom (algebraMap F (RatFunc F))
      (FaithfulSMul.algebraMap_injective F (RatFunc F)) T ≤
      (r : TensorSemiring k (RatFunc F))) :
    DegeneratesTo T (r : TensorSemiring k F) :=
  PaperLib.TensorSemiring.degeneratesTo_natCast_of_rank_ratFunc_le T r hle

/-- **Definition 2.19 (`def:spectrum`)**: the asymptotic spectrum `Φ_{k, F}` of `k`-th order
tensors over `F`. -/
abbrev TensorSpectrum (k : ℕ) (F : Type*) [Field F] : Type _ :=
  PaperLib.SpectralPoint (PaperLib.TensorSemiring k F)

/-- **Theorem 2.20 (`thm:spectral-duality`)**: Strassen's spectral duality on `Tens_k(F)`. -/
theorem thm_spectral_duality {k : ℕ} [Fact (2 ≤ k)] {F : Type*} [Field F] :
    (∀ T : TensorSemiring k F,
      IsGreatest (Set.range fun φ : TensorSpectrum k F ↦ φ T) (asymptoticRank T)) ∧
    (∀ S T : TensorSemiring k F,
      AsymptoticLe S T ↔ ∀ φ : TensorSpectrum k F, φ S ≤ φ T) :=
  ⟨PaperLib.TensorSemiring.isGreatest_spectralPoint_eval,
   PaperLib.TensorSemiring.asymptoticLe_iff_forall_spectralPoint_le⟩

/-- **Definition 2.27 (`def:conic-program`)**: closed convex cones and dual cones. -/
abbrev IsClosedConvexCone := @PaperLib.ConicOptimization.IsClosedConvexCone

/-- Dual cone `K*` in an inner-product space (`def:conic-program`). -/
abbrev dualCone := @PaperLib.ConicOptimization.dualCone

/-- **Theorem 2.28 (`thm:conic-strong-duality`)**: finite-dimensional conic strong duality under
primal or dual Slater strict feasibility. -/
theorem thm_conic_strong_duality {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set V} (hK : IsClosedConvexCone K) {A : V →ₗ[ℝ] W} {b : W} {c : V} :
    ((BddBelow ((fun x : V ↦ ⟪c, x⟫) '' PaperLib.ConicOptimization.primalFeasible K A b)) →
      (∃ x₀ ∈ interior K, A x₀ = b) →
      (∃ y ∈ PaperLib.ConicOptimization.dualFeasible K A c,
        ⟪b, y⟫ = PaperLib.ConicOptimization.primalVal K A b c) ∧
      PaperLib.ConicOptimization.primalVal K A b c =
        PaperLib.ConicOptimization.dualVal K A b c) ∧
    ((PaperLib.ConicOptimization.primalFeasible K A b).Nonempty →
      (∃ y₀ : W, c - A.adjoint y₀ ∈ interior (dualCone K)) →
      (∃ x ∈ PaperLib.ConicOptimization.primalFeasible K A b,
        ⟪c, x⟫ = PaperLib.ConicOptimization.primalVal K A b c) ∧
      PaperLib.ConicOptimization.primalVal K A b c =
        PaperLib.ConicOptimization.dualVal K A b c) :=
  ⟨fun hbdd ⟨_, hx₀, hAx₀⟩ ↦
    PaperLib.ConicOptimization.strong_duality_of_primal_slater hK hbdd hx₀ hAx₀,
   fun hfeas ⟨_, hy₀⟩ ↦
    PaperLib.ConicOptimization.strong_duality_of_dual_slater hK hfeas hy₀⟩

/-- **Definition 2.29 (`def:matrix-cones`)**: real symmetric `n × n` matrices `𝕊^n`. -/
abbrev SymmMat := PaperLib.ConicOptimization.SymmMat

/-- Positive semidefinite cone `𝕊_+^n` (`def:matrix-cones`). -/
abbrev psdCone := PaperLib.ConicOptimization.SymmMat.psdCone

/-- Completely positive cone `CP_n` (`def:matrix-cones`). -/
abbrev cpCone := PaperLib.ConicOptimization.SymmMat.cpCone

/-- Copositive cone `COP_n` (`def:matrix-cones`). -/
abbrev copCone := PaperLib.ConicOptimization.SymmMat.copCone

/-- **Definition 2.30 (`def:general-conic-cover`)**: general conic matrix covering value
`inf {⟪C, Z⟫ | Z ∈ K, A Z = b, ∀ i < j, W i j ≤ Z.1 i j}`. -/
@[expose] noncomputable def generalConicCoverVal {n r : ℕ}
    (K : Set (SymmMat n)) (C : SymmMat n) (W : Matrix (Fin n) (Fin n) ℝ)
    (A : SymmMat n →ₗ[ℝ] (Fin r → ℝ)) (b : Fin r → ℝ) : ℝ :=
  sInf ((fun Z : SymmMat n ↦ ⟪C, Z⟫) ''
    {Z : SymmMat n | Z ∈ K ∧ A Z = b ∧ ∀ i j : Fin n, i < j → W i j ≤ Z.1 i j})

/-- **Definition A.1 (`def:flattening-rank`)**: matrix flattening rank `FR_S(T)` on `Tens_k(F)`. -/
noncomputable abbrev flatteningRank := @PaperLib.TensorSemiring.flatteningRank

/-- **Lemma A.2 (`lem:flattening-properties`)**: subrank/rank bounds, additivity, multiplicativity,
monotonicity, and diagonal-tensor evaluation of flattening rank. -/
theorem lem_flattening_properties {k : ℕ} [Fact (2 ≤ k)] {F : Type*} [Field F]
    {S : Set (Fin k)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (∀ A : TensorSemiring k F,
      tensorSubrank A ≤ flatteningRank S A ∧ flatteningRank S A ≤ tensorRank A) ∧
    (∀ A B : TensorSemiring k F,
      have : NeZero k := ⟨by have : 2 ≤ k := Fact.out; omega⟩
      flatteningRank S (A + B) = flatteningRank S A + flatteningRank S B) ∧
    (∀ A B : TensorSemiring k F,
      flatteningRank S (A * B) = flatteningRank S A * flatteningRank S B) ∧
    (∀ {A B : TensorSemiring k F}, A ≤ B → flatteningRank S A ≤ flatteningRank S B) ∧
    (∀ q : ℕ,
      have : NeZero k := ⟨by have : 2 ≤ k := Fact.out; omega⟩
      flatteningRank S (q : TensorSemiring k F) = q) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun A ↦ ⟨PaperLib.TensorSemiring.tensorSubrank_le_flatteningRank hS hSc A, ?_⟩,
    PaperLib.TensorSemiring.flatteningRank_add hS hSc,
    PaperLib.TensorSemiring.flatteningRank_mul S,
    fun h ↦ PaperLib.TensorSemiring.flatteningRank_mono S h,
    PaperLib.TensorSemiring.flatteningRank_natCast hS hSc⟩
  have hle := PaperLib.TensorSemiring.flatteningRank_mono S
    (PaperLib.StrassenPreorder.le_natCast_abstractRank A)
  rwa [PaperLib.TensorSemiring.flatteningRank_natCast hS hSc] at hle

/-! ### Subset-GHZ & Edge Tensors (`def:graph-tensor`, `def:weighted-tensor`) -/

/-- Upper-triangular vertex pairs `{(i, j) | i < j}` on `Fin n`. -/
@[expose] def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

@[simp]
theorem mem_upperPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperPairs n ↔ p.1 < p.2 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

/-- Subset-GHZ tensor array supported on `U : Finset (Fin n)` with dimension `q` on `d ∈ U` and `1`
outside `U`: `∑_{a < q} ⨂_{d ∈ U} e_a^{(q)} ⨂_{d ∉ U} e_0^{(1)}`. -/
@[expose] def subsetGhzArray {F : Type*} [CommSemiring F] (n : ℕ) (U : Finset (Fin n)) (q : ℕ)
    (hq : 0 < q) : TensorArray n F where
  dims d := if d ∈ U then q else 1
  dims_pos d := by split_ifs <;> omega
  entry idx :=
    ∑ a : Fin q, ∏ d : Fin n,
      if d ∈ U then (if (idx d).1 = a.1 then (1 : F) else 0) else 1

@[simp] theorem subsetGhzArray_dims {F : Type*} [CommSemiring F] (n : ℕ) (U : Finset (Fin n))
    (q : ℕ) (hq : 0 < q) (d : Fin n) :
    (subsetGhzArray (F := F) n U q hq).dims d = if d ∈ U then q else 1 := rfl

theorem subsetGhzArray_entry_eq_ite {F : Type*} [CommSemiring F] {n : ℕ}
    {U : Finset (Fin n)} {v₀ : Fin n} (hv₀ : v₀ ∈ U) {q : ℕ} (hq : 0 < q)
    (idx : ∀ d : Fin n, Fin ((subsetGhzArray (F := F) n U q hq).dims d)) :
    (subsetGhzArray (F := F) n U q hq).entry idx =
      if ∀ d ∈ U, (idx d).1 = (idx v₀).1 then 1 else 0 := by
  dsimp [subsetGhzArray]
  have hv₀_lt : (idx v₀).1 < q := by simpa [subsetGhzArray, hv₀] using (idx v₀).2
  let a₀ : Fin q := ⟨(idx v₀).1, hv₀_lt⟩
  by_cases hall : ∀ d ∈ U, (idx d).1 = a₀.1
  · rw [ifPos hall, Finset.sum_eq_single a₀]
    · refine Finset.prod_eq_one fun d _ ↦ ?_
      by_cases hd : d ∈ U
      · simp [hd, hall d hd]
      · simp [hd]
    · intro b _ hb
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      have hne : a₀.1 ≠ b.1 := Fin.val_ne_of_ne (Ne.symm hb)
      simp [hv₀, a₀, hne]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · rw [ifNeg hall]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = a₀
    · subst hb
      push Not at hall
      obtain ⟨d₁, hd₁U, hd₁_ne⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ d₁) (by simp [hd₁U, hd₁_ne])
    · have hne : a₀.1 ≠ b.1 := Fin.val_ne_of_ne (Ne.symm hb)
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀, a₀, hne])

theorem subsetGhzArray_isNonzero {F : Type*} [CommSemiring F] [Nontrivial F] {n : ℕ}
    {U : Finset (Fin n)} (hU : U.Nonempty) {q : ℕ} (hq : 0 < q) :
    (subsetGhzArray (F := F) n U q hq).IsNonzero := by
  obtain ⟨v₀, hv₀⟩ := hU
  rw [PaperLib.TensorArray.isNonzero_iff]
  refine ⟨fun d ↦ ⟨0, by dsimp [subsetGhzArray]; split_ifs <;> omega⟩, ?_⟩
  rw [subsetGhzArray_entry_eq_ite hv₀ hq, ifPos (fun _ _ ↦ rfl)]
  exact one_ne_zero

theorem subsetGhzArray_univ_eq_diagArray {F : Type*} [CommSemiring F] (n : ℕ) [NeZero n]
    {q : ℕ} (hq : 0 < q) :
    (subsetGhzArray (F := F) n Finset.univ q hq).CoordPermEquiv (diagArray n q hq) := by
  have hdims : ∀ d : Fin n,
      (diagArray (R := F) n q hq).dims d = (subsetGhzArray (F := F) n Finset.univ q hq).dims d :=
    fun d ↦ by simp [PaperLib.TensorArray.diagArray_dims, subsetGhzArray_dims]
  refine ⟨fun d ↦ finCongr (hdims d), fun i ↦ ?_⟩
  let i' : Fin n → Fin q := fun d ↦ Fin.cast rfl (i d)
  have hi : (diagArray (R := F) n q hq).entry i =
      if ∀ d : Fin n, i' d = i' ⟨0, NeZero.pos n⟩ then 1 else 0 :=
    PaperLib.TensorArray.diagArray_entry_eq_ite hq i'
  rw [hi, subsetGhzArray_entry_eq_ite (Finset.mem_univ (⟨0, NeZero.pos n⟩ : Fin n)) hq]
  by_cases hall : ∀ h : Fin n, i' h = i' ⟨0, NeZero.pos n⟩
  · rw [ifPos hall, ifPos (fun d _ ↦ by
      change (i d).1 = (i ⟨0, NeZero.pos n⟩).1
      exact congrArg Fin.val (hall d))]
  · rw [ifNeg hall, ifNeg]
    intro hall'; exact hall fun h ↦ Fin.ext (hall' h (Finset.mem_univ h))

/-- Merging two overlapping subset-GHZ arrays (`v₀ ∈ U ∩ V`) via local matching on `U ∩ V`. -/
theorem subsetGhzArray_union_restrictsTo {F : Type*} [CommSemiring F] {n : ℕ}
    {U V : Finset (Fin n)} {v₀ : Fin n} (hvU : v₀ ∈ U) (hvV : v₀ ∈ V)
    {q : ℕ} (hq : 0 < q) :
    (subsetGhzArray (F := F) n (U ∪ V) q hq).RestrictsTo
      ((subsetGhzArray n U q hq).kroneckerMul (subsetGhzArray n V q hq)) := by
  classical
  set AU := subsetGhzArray (F := F) n U q hq
  set AV := subsetGhzArray (F := F) n V q hq
  set AUV := subsetGhzArray (F := F) n (U ∪ V) q hq
  let L : ∀ d : Fin n, Matrix (Fin (AUV.dims d)) (Fin (AU.dims d * AV.dims d)) F :=
    fun d ↦ Matrix.of fun j u ↦
      let p := finProdFinEquiv.symm u
      if hdU : d ∈ U then
        if hdV : d ∈ V then
          if p.1.1 = j.1 ∧ p.2.1 = j.1 then 1 else 0
        else
          if p.1.1 = j.1 then 1 else 0
      else
        if hdV : d ∈ V then
          if p.2.1 = j.1 then 1 else 0
        else 1
  refine ⟨L, ?_⟩
  apply applyLocal_eq_of_entry
  intro j
  let pairEquiv : ((∀ d, Fin (AU.dims d)) × (∀ d, Fin (AV.dims d))) ≃
      (∀ d, Fin (AU.dims d * AV.dims d)) :=
    { toFun := fun p d ↦ finProdFinEquiv (p.1 d, p.2 d)
      invFun := fun u ↦ (fun d ↦ (finProdFinEquiv.symm (u d)).1,
        fun d ↦ (finProdFinEquiv.symm (u d)).2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun d ↦ by simp) (funext fun d ↦ by simp)
      right_inv := fun u ↦ funext fun d ↦ finProdFinEquiv.apply_symm_apply (u d) }
  have hpair : ∀ p, pairEquiv p = fun d ↦ finProdFinEquiv (p.1 d, p.2 d) := fun _ ↦ rfl
  change (∑ i : ∀ d, Fin (AU.dims d * AV.dims d),
      (AU.kroneckerMul AV).entry i * ∏ d, L d (j d) (i d)) = AUV.entry j
  rw [← pairEquiv.sum_comp, ← Finset.univ_product_univ, Finset.sum_product]
  have hvUV : v₀ ∈ U ∪ V := Finset.mem_union_left V hvU
  rw [subsetGhzArray_entry_eq_ite hvUV hq]
  have hv_lt : (j v₀).1 < q := by simpa [AUV, subsetGhzArray, hvUV] using (j v₀).2
  by_cases hall : ∀ d ∈ U ∪ V, (j d).1 = (j v₀).1
  · rw [ifPos hall]
    let iU₀ : ∀ d, Fin (AU.dims d) := fun d ↦
      if hd : d ∈ U then ⟨(j v₀).1, by simpa [AU, subsetGhzArray, hd] using hv_lt⟩
      else ⟨0, by simp [AU, subsetGhzArray, hd]⟩
    let iV₀ : ∀ d, Fin (AV.dims d) := fun d ↦
      if hd : d ∈ V then ⟨(j v₀).1, by simpa [AV, subsetGhzArray, hd] using hv_lt⟩
      else ⟨0, by simp [AV, subsetGhzArray, hd]⟩
    rw [Finset.sum_eq_single iU₀]
    · rw [Finset.sum_eq_single iV₀]
      · rw [hpair, PaperLib.TensorArray.kroneckerMul_entry_pair]
        have h1 : AU.entry iU₀ = 1 := by
          rw [subsetGhzArray_entry_eq_ite hvU hq, ifPos]
          intro d hd; simp [iU₀, hd, hvU]
        have h2 : AV.entry iV₀ = 1 := by
          rw [subsetGhzArray_entry_eq_ite hvV hq, ifPos]
          intro d hd; simp [iV₀, hd, hvV]
        rw [h1, h2, one_mul, one_mul]
        refine Finset.prod_eq_one fun d _ ↦ ?_
        simp only [L, Matrix.of_apply, Equiv.symm_apply_apply]
        by_cases hdU : d ∈ U <;> by_cases hdV : d ∈ V
        · simp [hdU, hdV, iU₀, iV₀, hall d (Finset.mem_union_left V hdU)]
        · simp [hdU, hdV, iU₀, hall d (Finset.mem_union_left V hdU)]
        · simp [hdU, hdV, iV₀, hall d (Finset.mem_union_right U hdV)]
        · simp [hdU, hdV]
      · intro iV _ hneV
        rw [hpair, PaperLib.TensorArray.kroneckerMul_entry_pair]
        by_cases hcV : ∀ d ∈ V, (iV d).1 = (iV v₀).1
        · -- Then iV v₀ ≠ j v₀ (else iV = iV₀!).
          have hne_v0 : (iV v₀).1 ≠ (j v₀).1 := by
            intro heq; apply hneV; funext d
            by_cases hd : d ∈ V
            · ext; simp [iV₀, hd, hcV d hd, heq]
            · have hsub : AV.dims d = 1 := by simp [AV, subsetGhzArray, hd]
              ext; have := (iV d).2; have := (iV₀ d).2; omega
          have hL0 : L v₀ (j v₀) (finProdFinEquiv (iU₀ v₀, iV v₀)) = 0 := by
            simp only [L, Matrix.of_apply, Equiv.symm_apply_apply]; simp [hvU, hvV, hne_v0]
          rw [Finset.prod_eq_zero (Finset.mem_univ v₀) hL0, mul_zero]
        · rw [show AV.entry iV = 0 by rw [subsetGhzArray_entry_eq_ite hvV hq, ifNeg hcV],
            mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro iU _ hneU
      refine Finset.sum_eq_zero fun iV _ ↦ ?_
      rw [hpair, PaperLib.TensorArray.kroneckerMul_entry_pair]
      by_cases hcU : ∀ d ∈ U, (iU d).1 = (iU v₀).1
      · have hne_v0 : (iU v₀).1 ≠ (j v₀).1 := by
          intro heq; apply hneU; funext d
          by_cases hd : d ∈ U
          · ext; simp [iU₀, hd, hcU d hd, heq]
          · have hsub : AU.dims d = 1 := by simp [AU, subsetGhzArray, hd]
            ext; have := (iU d).2; have := (iU₀ d).2; omega
        have hL0 : L v₀ (j v₀) (finProdFinEquiv (iU v₀, iV v₀)) = 0 := by
          simp only [L, Matrix.of_apply, Equiv.symm_apply_apply]; simp [hvU, hvV, hne_v0]
        rw [Finset.prod_eq_zero (Finset.mem_univ v₀) hL0, mul_zero]
      · rw [show AU.entry iU = 0 by rw [subsetGhzArray_entry_eq_ite hvU hq, ifNeg hcU],
          zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ifNeg hall]
    push Not at hall
    obtain ⟨d₁, hd₁UV, hd₁_ne⟩ := hall
    refine Finset.sum_eq_zero fun iU _ ↦ Finset.sum_eq_zero fun iV _ ↦ ?_
    rw [hpair, PaperLib.TensorArray.kroneckerMul_entry_pair]
    by_cases hcU : ∀ d ∈ U, (iU d).1 = (iU v₀).1
    · by_cases hcV : ∀ d ∈ V, (iV d).1 = (iV v₀).1
      · by_cases hv0_eq : (iU v₀).1 = (j v₀).1 ∧ (iV v₀).1 = (j v₀).1
        · -- Then at d₁ ∈ U ∪ V, L d₁ (j d₁) (iU d₁, iV d₁) = 0 since j d₁ ≠ j v₀!
          rw [Finset.prod_eq_zero (Finset.mem_univ d₁), mul_zero]
          simp only [L, Matrix.of_apply, Equiv.symm_apply_apply]
          rcases Finset.mem_union.mp hd₁UV with hd₁U | hd₁V
          · by_cases hd₁V' : d₁ ∈ V <;>
              simp [hd₁U, hd₁V', hcU d₁ hd₁U, hv0_eq.1, hd₁_ne.symm]
          · by_cases hd₁U' : d₁ ∈ U
            · simp [hd₁U', hd₁V, hcU d₁ hd₁U', hv0_eq.1, hd₁_ne.symm]
            · simp [hd₁U', hd₁V, hcV d₁ hd₁V, hv0_eq.2, hd₁_ne.symm]
        · rw [Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
          simp only [L, Matrix.of_apply, Equiv.symm_apply_apply]
          simp [hvU, hvV, hv0_eq]
      · rw [show AV.entry iV = 0 by rw [subsetGhzArray_entry_eq_ite hvV hq, ifNeg hcV],
          mul_zero, zero_mul]
    · rw [show AU.entry iU = 0 by rw [subsetGhzArray_entry_eq_ite hvU hq, ifNeg hcU],
        zero_mul, zero_mul]

/-- Projecting out vertices (`U ⊆ V`, `U.Nonempty`) restricts `subsetGhzArray V` to
`subsetGhzArray U`. -/
theorem subsetGhzArray_subset_restrictsTo {F : Type*} [CommSemiring F] {n : ℕ}
    {U V : Finset (Fin n)} {v₀ : Fin n} (hvU : v₀ ∈ U) (hUV : U ⊆ V) {q : ℕ} (hq : 0 < q) :
    (subsetGhzArray (F := F) n U q hq).RestrictsTo (subsetGhzArray n V q hq) := by
  classical
  set AU := subsetGhzArray (F := F) n U q hq
  set AV := subsetGhzArray (F := F) n V q hq
  let L : ∀ d : Fin n, Matrix (Fin (AU.dims d)) (Fin (AV.dims d)) F := fun d ↦
    Matrix.of fun j i ↦
      if d ∈ U then (if i.1 = j.1 then 1 else 0) else 1
  refine ⟨L, applyLocal_eq_of_entry L fun j ↦ ?_⟩
  rw [subsetGhzArray_entry_eq_ite hvU hq]
  have hvV : v₀ ∈ V := hUV hvU
  have hv_lt : (j v₀).1 < q := by simpa [AU, subsetGhzArray, hvU] using (j v₀).2
  by_cases hall : ∀ d ∈ U, (j d).1 = (j v₀).1
  · rw [ifPos hall]
    let i₀ : ∀ d, Fin (AV.dims d) := fun d ↦
      if hd : d ∈ V then ⟨(j v₀).1, by simpa [AV, subsetGhzArray, hd] using hv_lt⟩
      else ⟨0, by simp [AV, subsetGhzArray, hd]⟩
    rw [Finset.sum_eq_single i₀]
    · rw [subsetGhzArray_entry_eq_ite hvV hq,
        ifPos (fun d hd ↦ by simp [i₀, hd, hvV]), one_mul]
      refine Finset.prod_eq_one fun d _ ↦ ?_
      by_cases hdU : d ∈ U
      · simp [L, hdU, i₀, hUV hdU, hall d hdU]
      · simp [L, hdU]
    · intro i _ hne
      by_cases hcV : ∀ d ∈ V, (i d).1 = (i v₀).1
      · have hne_v0 : (i v₀).1 ≠ (j v₀).1 := by
          intro heq; apply hne; funext d
          by_cases hd : d ∈ V
          · ext; simp [i₀, hd, hcV d hd, heq]
          · have hsub : AV.dims d = 1 := by simp [AV, subsetGhzArray, hd]
            ext; have := (i d).2; have := (i₀ d).2; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [L, hvU, hne_v0]), mul_zero]
      · rw [subsetGhzArray_entry_eq_ite hvV hq, ifNeg hcV, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ifNeg hall]
    push Not at hall
    obtain ⟨d₁, hd₁U, hd₁_ne⟩ := hall
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hcV : ∀ d ∈ V, (i d).1 = (i v₀).1
    · by_cases hv0_eq : (i v₀).1 = (j v₀).1
      · have hd₁_i : (i d₁).1 ≠ (j d₁).1 := by rw [hcV d₁ (hUV hd₁U), hv0_eq]; exact hd₁_ne.symm
        rw [Finset.prod_eq_zero (Finset.mem_univ d₁) (by simp [L, hd₁U, hd₁_i]), mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [L, hvU, hv0_eq]), mul_zero]
    · rw [subsetGhzArray_entry_eq_ite hvV hq, ifNeg hcV, zero_mul]

/-- **Definition 2.21 (`def:graph-tensor`)**: the `n`-th order edge tensor `E_{i,j}^{(q)}`. -/
@[expose] noncomputable def edgeTensor (F : Type*) [Field F] (n : ℕ) (i j : Fin n) (q : ℕ) :
    TensorSemiring n F :=
  if hq : 0 < q then ofArray (subsetGhzArray n ({i, j} : Finset (Fin n)) q hq) else 0

theorem edgeTensor_pos (F : Type*) [Field F] (n : ℕ) (i j : Fin n) {q : ℕ} (hq : 0 < q) :
    edgeTensor F n i j q = ofArray (subsetGhzArray n ({i, j} : Finset (Fin n)) q hq) := difPos hq

theorem edgeTensor_symm (F : Type*) [Field F] (n : ℕ) (i j : Fin n) (q : ℕ) :
    edgeTensor F n i j q = edgeTensor F n j i q := by
  simp [edgeTensor, Finset.pair_comm]

@[simp]
theorem edgeTensor_one (F : Type*) [Field F] {n : ℕ} (i j : Fin n) :
    edgeTensor F n i j 1 = 1 := by
  have h1 : (1 : TensorSemiring n F) = ofArray (diagArray (R := F) n 1 Nat.one_pos) :=
    PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
  rw [edgeTensor_pos F n i j Nat.one_pos, h1]
  have hdims : ∀ d : Fin n,
      (diagArray (R := F) n 1 Nat.one_pos).dims d =
        (subsetGhzArray (F := F) n {i, j} 1 Nat.one_pos).dims d :=
    fun d ↦ by simp [PaperLib.TensorArray.diagArray_dims, subsetGhzArray_dims]
  refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ⟨fun d ↦ finCongr (hdims d), ?_⟩
  intro idx
  have h1e : (diagArray (R := F) n 1 Nat.one_pos).entry idx = 1 :=
    PaperLib.TensorArray.diagArray_one_entry n idx
  rw [h1e, subsetGhzArray_entry_eq_ite (Finset.mem_insert_self i {j}) Nat.one_pos, ifPos]
  intro d _
  have hlt1 : (idx d).1 < 1 := (idx d).2
  have hlt2 : (idx i).1 < 1 := (idx i).2
  change (idx d).1 = (idx i).1
  omega

theorem edgeTensor_mul_eq (F : Type*) [Field F] {n : ℕ} {i j : Fin n}
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    edgeTensor F n i j p * edgeTensor F n i j q = edgeTensor F n i j (p * q) := by
  dsimp [edgeTensor]
  rw [difPos hp, difPos hq, difPos (Nat.mul_pos hp hq),
    ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
  refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
  set Ap := subsetGhzArray (F := F) n {i, j} p hp
  set Aq := subsetGhzArray (F := F) n {i, j} q hq
  set Apq := subsetGhzArray (F := F) n {i, j} (p * q) (Nat.mul_pos hp hq)
  have hdim : ∀ d : Fin n, Apq.dims d = Ap.dims d * Aq.dims d := fun d ↦ by
    dsimp [Apq, Ap, Aq, subsetGhzArray]; split_ifs <;> simp
  refine ⟨fun d ↦ finCongr (hdim d), fun idx ↦ ?_⟩
  have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i {j}
  have hj_mem : j ∈ ({i, j} : Finset (Fin n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hprod_iff : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (x : Fin (a₁ * b₁)) (y : Fin (a₂ * b₂)),
      ((finProdFinEquiv.symm x).1.1 = (finProdFinEquiv.symm y).1.1 ∧
       (finProdFinEquiv.symm x).2.1 = (finProdFinEquiv.symm y).2.1) ↔ x.1 = y.1 := by
    rintro a₁ b₁ a₂ b₂ rfl rfl x y
    refine ⟨fun ⟨h1, h2⟩ ↦ congrArg Fin.val
        (finProdFinEquiv.symm.injective (Prod.ext (Fin.ext h1) (Fin.ext h2))),
      fun hxy ↦ by obtain rfl : x = y := Fin.ext hxy; exact ⟨rfl, rfl⟩⟩
  have ha_ji : Ap.dims j = Ap.dims i := by dsimp [Ap, subsetGhzArray]; simp [hj_mem, hi_mem]
  have hb_ji : Aq.dims j = Aq.dims i := by dsimp [Aq, subsetGhzArray]; simp [hj_mem, hi_mem]
  let cIdx : ∀ d : Fin n, Fin (Ap.dims d * Aq.dims d) := fun d ↦ Fin.cast (hdim d) (idx d)
  change Apq.entry idx =
    Ap.entry (fun d ↦ (finProdFinEquiv.symm (cIdx d)).1) *
      Aq.entry (fun d ↦ (finProdFinEquiv.symm (cIdx d)).2)
  rw [subsetGhzArray_entry_eq_ite hi_mem hp, subsetGhzArray_entry_eq_ite hi_mem hq,
    subsetGhzArray_entry_eq_ite hi_mem (Nat.mul_pos hp hq)]
  by_cases heq : (idx j).1 = (idx i).1
  · obtain ⟨h1, h2⟩ := (hprod_iff ha_ji hb_ji (cIdx j) (cIdx i)).mpr (by simpa [cIdx] using heq)
    have hall : ∀ d ∈ ({i, j} : Finset (Fin n)), (idx d).1 = (idx i).1 := by
      intro d hd; rcases Finset.mem_insert.mp hd with rfl | hdj
      · rfl
      · rw [Finset.mem_singleton.mp hdj]; exact heq
    rw [ifPos hall, ifPos, ifPos, one_mul]
    · intro d hd; rcases Finset.mem_insert.mp hd with rfl | hdj
      · rfl
      · rw [Finset.mem_singleton.mp hdj]; exact h2
    · intro d hd; rcases Finset.mem_insert.mp hd with rfl | hdj
      · rfl
      · rw [Finset.mem_singleton.mp hdj]; exact h1
  · rw [ifNeg (fun hall ↦ heq (hall j hj_mem))]
    have hnb := mt (hprod_iff ha_ji hb_ji (cIdx j) (cIdx i)).mp (by simpa [cIdx] using heq)
    by_cases h1 : (finProdFinEquiv.symm (cIdx j)).1.1 = (finProdFinEquiv.symm (cIdx i)).1.1
    · have hall1 : ∀ d ∈ ({i, j} : Finset (Fin n)),
          (finProdFinEquiv.symm (cIdx d)).1.1 = (finProdFinEquiv.symm (cIdx i)).1.1 := by
        intro d hd; rcases Finset.mem_insert.mp hd with rfl | hdj
        · rfl
        · rw [Finset.mem_singleton.mp hdj]; exact h1
      rw [ifPos hall1, one_mul, ifNeg (fun hall ↦ hnb ⟨h1, hall j hj_mem⟩)]
    · rw [ifNeg (fun hall ↦ h1 (hall j hj_mem)), zero_mul]

theorem edgeTensor_mono (F : Type*) [Field F] {n : ℕ} {i j : Fin n}
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    edgeTensor F n i j p ≤ edgeTensor F n i j q := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  dsimp [edgeTensor]
  rw [difPos hp, difPos hq]
  refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
  set Ap := subsetGhzArray (F := F) n {i, j} p hp
  set Aq := subsetGhzArray (F := F) n {i, j} q hq
  let L : ∀ d : Fin n, Matrix (Fin (Ap.dims d)) (Fin (Aq.dims d)) F := fun d ↦
    Matrix.of fun b a ↦ if a.1 = b.1 then 1 else 0
  refine ⟨L, applyLocal_eq_of_entry L fun idx ↦ ?_⟩
  have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i {j}
  rw [subsetGhzArray_entry_eq_ite hi_mem hp]
  let liftIdx : ∀ d : Fin n, Fin (Aq.dims d) := fun d ↦
    ⟨(idx d).1, by
      have h2 := (idx d).2
      dsimp [Ap, Aq, subsetGhzArray] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega⟩
  rw [Finset.sum_eq_single liftIdx]
  · rw [subsetGhzArray_entry_eq_ite hi_mem hq]
    have hprod1 : ∏ d : Fin n, L d (idx d) (liftIdx d) = 1 :=
      Finset.prod_eq_one fun d _ ↦ by simp [L, liftIdx]
    rw [hprod1, mul_one]
  · intro a _ hne
    have hex : ∃ d, (a d).1 ≠ (idx d).1 := by
      by_contra h'; push Not at h'
      exact hne (funext fun d ↦ Fin.ext (h' d))
    obtain ⟨d, hd⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, hd]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem edgeTensor_ne_zero (F : Type*) [Field F] {n : ℕ} (i j : Fin n) {q : ℕ} (hq : 0 < q) :
    edgeTensor F n i j q ≠ 0 := by
  dsimp [edgeTensor]; rw [difPos hq]
  exact PaperLib.TensorSemiring.ofArray_ne_zero_iff.mpr
    (subsetGhzArray_isNonzero ⟨i, Finset.mem_insert_self i {j}⟩ hq)

theorem edgeTensor_le_natCast (F : Type*) [Field F] {n : ℕ} [NeZero n]
    (i j : Fin n) (q : ℕ) : edgeTensor F n i j q ≤ (q : TensorSemiring n F) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [edgeTensor]
  · dsimp [edgeTensor]
    rw [difPos hq, PaperLib.TensorSemiring.natCast_eq_diagTensor,
      PaperLib.TensorSemiring.diagTensor_pos hq]
    exact PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo <|
      (subsetGhzArray_subset_restrictsTo (Finset.mem_insert_self i {j})
        (Finset.subset_univ _) hq).trans (subsetGhzArray_univ_eq_diagArray n hq).restrictsTo

private theorem flatteningRank_edgeTensor_of_mem_notMem (F : Type*) [Field F] {n : ℕ}
    {S : Set (Fin n)} {i j : Fin n} (hiS : i ∈ S) (hjS : j ∉ S) {q : ℕ} (hq : 0 < q) :
    flatteningRank S (edgeTensor F n i j q) = q := by
  classical
  rw [edgeTensor_pos F n i j hq]; dsimp only [flatteningRank, ofArray]
  rw [PaperLib.TensorSemiring.flatteningRank_ofArray, PaperLib.TensorArray.flatteningRank_eq_rank]
  set A := subsetGhzArray (F := F) n {i, j} q hq
  have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i {j}
  have hj_mem : j ∈ ({i, j} : Finset (Fin n)) := by simp
  let eRow : PaperLib.TensorArray.FlatteningRow S A.dims ≃ Fin q :=
    ⟨fun r ↦ Fin.cast (by simp [A, hi_mem]) (r ⟨i, hiS⟩),
      fun a d ↦ if hd : d.1 = i then Fin.cast (by simp [A, hd, hi_mem]) a
        else ⟨0, by have hdj : d.1 ≠ j := fun h' ↦ hjS (h' ▸ d.2); simp [A, hd, hdj]⟩,
      fun r ↦ by
        ext d; by_cases hd : d.1 = i
        · have hdeq : d = ⟨i, hiS⟩ := Subtype.ext hd; subst hdeq; simp
        · have hdj : d.1 ≠ j := fun h' ↦ hjS (h' ▸ d.2)
          have hdim1 : A.dims d.1 = 1 := by simp [A, hd, hdj]
          have := (r d).2; dsimp; omega,
      fun _ ↦ by simp⟩
  let eCol : PaperLib.TensorArray.FlatteningCol S A.dims ≃ Fin q :=
    ⟨fun c ↦ Fin.cast (by simp [A, hj_mem]) (c ⟨j, hjS⟩),
      fun b d ↦ if hd : d.1 = j then Fin.cast (by simp [A, hd, hj_mem]) b
        else ⟨0, by have hdi : d.1 ≠ i := fun h' ↦ d.2 (h' ▸ hiS); simp [A, hd, hdi]⟩,
      fun c ↦ by
        ext d; by_cases hd : d.1 = j
        · have hdeq : d = ⟨j, hjS⟩ := Subtype.ext hd; subst hdeq; simp
        · have hdi : d.1 ≠ i := fun h' ↦ d.2 (h' ▸ hiS)
          have hdim1 : A.dims d.1 = 1 := by simp [A, hd, hdi]
          have := (c d).2; dsimp; omega,
      fun _ ↦ by simp⟩
  rw [← Matrix.rank_submatrix _ eRow.symm eCol.symm]
  have hid : (A.flatteningMatrix S).submatrix eRow.symm eCol.symm =
      (1 : Matrix (Fin q) (Fin q) F) := by
    ext a b
    rw [Matrix.submatrix_apply, PaperLib.TensorArray.flatteningMatrix_apply, Matrix.one_apply]
    rw [subsetGhzArray_entry_eq_ite hi_mem hq]
    have hvi : (PaperLib.TensorArray.joinFlatteningIdx S (eRow.symm a) (eCol.symm b) i).1 = a.1 :=
      by simp [hiS, eRow]
    have hvj : (PaperLib.TensorArray.joinFlatteningIdx S (eRow.symm a) (eCol.symm b) j).1 = b.1 :=
      by simp [hjS, eCol]
    by_cases hab : a = b
    · subst hab; rw [ifPos ?_, ifPos rfl]; intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdj
      · rfl
      · rw [Finset.mem_singleton.mp hdj, hvj, hvi]
    · rw [ifNeg (fun hall ↦ hab (Fin.ext (by have := hall j hj_mem; omega))), ifNeg hab]
  rw [hid, Matrix.rank_one, Fintype.card_fin]

theorem flatteningRank_edgeTensor (F : Type*) [Field F] {n : ℕ} {i j : Fin n}
    {q : ℕ} (hq : 0 < q) (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    flatteningRank S (edgeTensor F n i j q) =
      if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then q else 1 := by
  by_cases hcross : (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)
  · rw [ifPos hcross]
    rcases hcross with ⟨hiS, hjS⟩ | ⟨hiS, hjS⟩
    · exact flatteningRank_edgeTensor_of_mem_notMem F hiS hjS hq
    · rw [edgeTensor_symm]; exact flatteningRank_edgeTensor_of_mem_notMem F hjS hiS hq
  · rw [ifNeg hcross, edgeTensor_pos F n i j hq]; dsimp only [flatteningRank, ofArray]
    rw [PaperLib.TensorSemiring.flatteningRank_ofArray, PaperLib.TensorArray.flatteningRank_eq_rank]
    set A := subsetGhzArray (F := F) n {i, j} q hq
    have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i {j}
    have hboth : (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S) := by tauto
    have hrk_pos : 1 ≤ (A.flatteningMatrix S).rank := by
      obtain ⟨idx, hidx⟩ := PaperLib.TensorArray.isNonzero_iff.mp
        (subsetGhzArray_isNonzero (F := F) ⟨i, hi_mem⟩ hq)
      let r₀ : PaperLib.TensorArray.FlatteningRow S A.dims := fun d ↦ idx d.1
      let c₀ : PaperLib.TensorArray.FlatteningCol S A.dims := fun d ↦ idx d.1
      have hrc : A.flatteningMatrix S r₀ c₀ ≠ 0 := by
        rw [PaperLib.TensorArray.flatteningMatrix_apply]
        have hjoin : PaperLib.TensorArray.joinFlatteningIdx S r₀ c₀ = idx := funext fun d ↦ by
          by_cases hd : d ∈ S <;> simp [hd, r₀, c₀]
        rwa [hjoin]
      let P : Matrix (Fin 1) (PaperLib.TensorArray.FlatteningRow S A.dims) F :=
        Matrix.of fun _ r ↦ if r = r₀ then (A.flatteningMatrix S r₀ c₀)⁻¹ else 0
      let Q : Matrix (PaperLib.TensorArray.FlatteningCol S A.dims) (Fin 1) F :=
        Matrix.of fun c _ ↦ if c = c₀ then 1 else 0
      have hPMQ : P * A.flatteningMatrix S * Q = (1 : Matrix (Fin 1) (Fin 1) F) := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        have hrc' : A.entry (PaperLib.TensorArray.joinFlatteningIdx S r₀ c₀) ≠ 0 := by
          simpa using hrc
        simp [Matrix.mul_apply, P, Q, inv_mul_cancel₀ hrc']
      exact (show 1 = (P * A.flatteningMatrix S * Q).rank by
        rw [hPMQ, Matrix.rank_one, Fintype.card_fin]).trans_le
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    rcases hboth with ⟨hiS, hjS⟩ | ⟨hiS, hjS⟩
    · have hcard1 : Fintype.card (PaperLib.TensorArray.FlatteningCol S A.dims) = 1 := by
        rw [Fintype.card_pi]; refine Finset.prod_eq_one fun d _ ↦ ?_
        have hdi : d.1 ≠ i := fun h ↦ d.2 (h ▸ hiS); have hdj : d.1 ≠ j := fun h ↦ d.2 (h ▸ hjS)
        simp [A, hdi, hdj]
      exact le_antisymm ((Matrix.rank_le_card_width _).trans_eq hcard1) hrk_pos
    · have hcard1 : Fintype.card (PaperLib.TensorArray.FlatteningRow S A.dims) = 1 := by
        rw [Fintype.card_pi]; refine Finset.prod_eq_one fun d _ ↦ ?_
        have hdi : d.1 ≠ i := fun h ↦ hiS (h ▸ d.2); have hdj : d.1 ≠ j := fun h ↦ hjS (h ▸ d.2)
        simp [A, hdi, hdj]
      exact le_antisymm ((Matrix.rank_le_card_height _).trans_eq hcard1) hrk_pos

/-! ### Dimension Matrices, Weighted Graph Tensors `WT(Q)`, and Graph Tensors `GT_q(G)` -/

/-- **Definition 2.21 (`def:weighted-tensor`)**: a *dimension matrix* of order `n` is a symmetric
positive integer matrix `Q : Matrix (Fin n) (Fin n) ℕ` with unit diagonal. -/
structure IsDimMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) : Prop where
  /-- Symmetry `Q i j = Q j i`. -/
  symm : Q.IsSymm
  /-- Diagonal entries equal `1`. -/
  diag_one : ∀ i : Fin n, Q i i = 1
  /-- Positive integer entries `1 ≤ Q i j`. -/
  entry_pos : ∀ i j : Fin n, 1 ≤ Q i j

/-- **Definition 2.21 (`def:weighted-tensor`)**: the *weighted graph tensor*
`WT(Q) = ⨂_{(i, j) ∈ upperPairs n} E_{i,j}^{(Q_{i,j})}` over `F`. -/
@[expose] noncomputable def weightedGraphTensor (F : Type*) [Field F] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℕ) : TensorSemiring n F :=
  ∏ p ∈ upperPairs n, edgeTensor F n p.1 p.2 (Q p.1 p.2)

theorem weightedGraphTensor_eq_prod (F : Type*) [Field F] {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) :
    weightedGraphTensor F Q = ∏ p ∈ upperPairs n, edgeTensor F n p.1 p.2 (Q p.1 p.2) := rfl

/-- **Definition 2.21 (`def:weighted-tensor`)**: logarithmic edge-weight matrix
`W_{i,j} = log_2(Q_{i,j})`. -/
@[expose] noncomputable def logWeightMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.logb 2 (Q i j : ℝ)

@[simp] theorem logWeightMatrix_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    logWeightMatrix Q i j = Real.logb 2 (Q i j : ℝ) := rfl

/-- Dimension matrix associated to a simple graph `G : SimpleGraph (Fin n)` and edge
dimension `q`. -/
@[expose] def graphDimMatrix {n : ℕ} (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if G.Adj i j then q else 1

@[simp] theorem graphDimMatrix_apply {n : ℕ} (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (i j : Fin n) : graphDimMatrix G q i j = if G.Adj i j then q else 1 := rfl

theorem isDimMatrix_graphDimMatrix {n : ℕ} (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {q : ℕ} (hq : 1 ≤ q) : IsDimMatrix (graphDimMatrix G q) where
  symm := by ext i j; simp [graphDimMatrix, G.adj_comm]
  diag_one i := by simp [graphDimMatrix]
  entry_pos i j := by dsimp [graphDimMatrix]; split_ifs <;> omega

/-- **Definition 2.21 (`def:graph-tensor`)**: the *graph tensor* `GT_q(G) = WT(graphDimMatrix G q)`
with edge dimension `q`. -/
@[expose] noncomputable def graphTensor (F : Type*) [Field F] {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) (q : ℕ) : TensorSemiring n F := by
  classical
  exact weightedGraphTensor F (graphDimMatrix G q)

theorem graphTensor_eq_weightedGraphTensor (F : Type*) [Field F] {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) [inst : DecidableRel G.Adj] (q : ℕ) :
    graphTensor F G q = weightedGraphTensor F (graphDimMatrix G q) := by
  cases Subsingleton.elim (fun a b ↦ Classical.propDecidable (G.Adj a b)) inst; rfl

theorem weightedGraphTensor_ne_zero (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    weightedGraphTensor F Q ≠ 0 := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  dsimp only
  obtain ⟨φ₀⟩ := PaperLib.StrassenPreorder.nonempty_spectralPoint (S := TensorSemiring n F)
  intro h0
  have hφ0 : φ₀ (weightedGraphTensor F Q) = 0 := by rw [h0, φ₀.map_zero]
  rw [weightedGraphTensor, spectralPoint_map_prod] at hφ0
  obtain ⟨p, hp, hfp0⟩ := Finset.prod_eq_zero_iff.mp hφ0
  have hne := edgeTensor_ne_zero F p.1 p.2 (hQ.entry_pos p.1 p.2)
  exact hne ((φ₀.apply_eq_zero_iff).mp hfp0)

theorem graphTensor_ne_zero (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (G : _root_.SimpleGraph (Fin n)) {q : ℕ} (hq : 1 ≤ q) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    graphTensor F G q ≠ 0 := by
  classical
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  exact weightedGraphTensor_ne_zero F (isDimMatrix_graphDimMatrix G hq)

/-- **Lemma 2.22 (`lem:graph-multiplicative`)**: pairing and monotonicity of weighted and ordinary
graph tensors. -/
theorem lem_graph_multiplicative (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)] :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    (∀ {Q Q' : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q → IsDimMatrix Q' →
      weightedGraphTensor F Q * weightedGraphTensor F Q' =
        weightedGraphTensor F (Matrix.of fun i j ↦ Q i j * Q' i j)) ∧
    (∀ {Q Q' : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      (∀ i j : Fin n, i < j → Q i j ≤ Q' i j) →
      weightedGraphTensor F Q ≤ weightedGraphTensor F Q') ∧
    (∀ (G : _root_.SimpleGraph (Fin n)) {p q : ℕ}, 1 ≤ p → 1 ≤ q →
      graphTensor F G p * graphTensor F G q = graphTensor F G (p * q)) ∧
    (∀ (G : _root_.SimpleGraph (Fin n)) {q : ℕ} (N : ℕ), 1 ≤ q →
      (graphTensor F G q) ^ N = graphTensor F G (q ^ N)) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have hmul : ∀ {Q Q' : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q → IsDimMatrix Q' →
      weightedGraphTensor F Q * weightedGraphTensor F Q' =
        weightedGraphTensor F (Matrix.of fun i j ↦ Q i j * Q' i j) := by
    intro Q Q' hQ hQ'
    dsimp [weightedGraphTensor]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    exact edgeTensor_mul_eq F (hQ.entry_pos _ _) (hQ'.entry_pos _ _)
  have hmono : ∀ {Q Q' : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      (∀ i j : Fin n, i < j → Q i j ≤ Q' i j) →
      weightedGraphTensor F Q ≤ weightedGraphTensor F Q' := by
    intro Q Q' hQ hle
    dsimp [weightedGraphTensor]
    have hprod_le : ∀ s : Finset (Fin n × Fin n), s ⊆ upperPairs n →
        ∏ p ∈ s, edgeTensor F n p.1 p.2 (Q p.1 p.2) ≤
          ∏ p ∈ s, edgeTensor F n p.1 p.2 (Q' p.1 p.2) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        have hlt := mem_upperPairs.mp (hs (Finset.mem_insert_self p s))
        exact PaperLib.StrassenPreorder.mul_le_mul
          (edgeTensor_mono F (hQ.entry_pos _ _) (hle p.1 p.2 hlt))
          (ih (fun x hx ↦ hs (Finset.mem_insert_of_mem hx)))
    exact hprod_le (upperPairs n) (Finset.Subset.refl _)
  have hgmul : ∀ (G : _root_.SimpleGraph (Fin n)) {p q : ℕ}, 1 ≤ p → 1 ≤ q →
      graphTensor F G p * graphTensor F G q = graphTensor F G (p * q) := by
    classical
    intro G p q hp hq
    dsimp [graphTensor]
    rw [hmul (isDimMatrix_graphDimMatrix G hp) (isDimMatrix_graphDimMatrix G hq)]
    congr 1; ext i j; dsimp [graphDimMatrix]; split_ifs <;> simp
  refine ⟨hmul, hmono, hgmul, fun G {q} N hq ↦ ?_⟩
  classical
  induction N with
  | zero =>
    simp only [pow_zero]
    dsimp [graphTensor, weightedGraphTensor]
    exact (Finset.prod_eq_one fun p _ ↦ by
      rw [ite_self]; exact edgeTensor_one F p.1 p.2).symm
  | succ N ih =>
    rw [pow_succ, ih, hgmul G (Nat.one_le_pow N q hq) hq, pow_succ]

private theorem dyadic_floor_bounds {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) :
    let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
    1 ≤ d ∧ 2 ^ d ≤ q ^ N ∧ q ^ N ≤ 2 ^ (d + 1) := by
  set Lq : ℝ := Real.logb 2 (q : ℝ)
  have hLq_ge1 : 1 ≤ Lq := by
    dsimp [Lq, Real.logb]
    rw [one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_le_log zero_lt_two (by exact_mod_cast hq)
  set d : ℕ := Nat.floor ((N : ℝ) * Lq)
  have hd_pos : 1 ≤ d := Nat.le_floor (by
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast; nlinarith)
  have hd_le_real : (d : ℝ) ≤ (N : ℝ) * Lq :=
    Nat.floor_le (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; positivity)
  have hd_lt_real : (N : ℝ) * Lq < ((d + 1 : ℕ) : ℝ) := by
    simpa [d] using Nat.lt_floor_add_one ((N : ℝ) * Lq)
  have hq_eq : (q : ℝ) = (2 : ℝ) ^ Lq :=
    (Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast (by omega : 0 < q))).symm
  have h2d_le : 2 ^ d ≤ q ^ N := by
    have hR : ((2 ^ d : ℕ) : ℝ) ≤ ((q ^ N : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 d,
        ← Real.rpow_natCast (q : ℝ) N, hq_eq, ← Real.rpow_mul zero_le_two, mul_comm Lq (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hd_le_real
    exact_mod_cast hR
  have hqN_le : q ^ N ≤ 2 ^ (d + 1) := by
    have hR : ((q ^ N : ℕ) : ℝ) ≤ ((2 ^ (d + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (q : ℝ) N,
        ← Real.rpow_natCast 2 (d + 1), hq_eq, ← Real.rpow_mul zero_le_two, mul_comm Lq (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hd_lt_real.le
    exact_mod_cast hR
  exact ⟨hd_pos, h2d_le, hqN_le⟩

private theorem logb_two_eq_mul_of_pow_sandwich {v₂ vq : ℝ} (hv₂ : 1 ≤ v₂) (hvq : 1 ≤ vq)
    {q : ℕ} (hq : 2 ≤ q)
    (hsand : ∀ N : ℕ, 1 ≤ N →
      let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
      v₂ ^ d ≤ vq ^ N ∧ vq ^ N ≤ v₂ ^ (d + 1)) :
    Real.logb 2 vq = Real.logb 2 (q : ℝ) * Real.logb 2 v₂ := by
  set Lq : ℝ := Real.logb 2 (q : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLq_pos : 0 < Lq := Real.logb_pos one_lt_two (by exact_mod_cast hq)
  have hnn : 0 ≤ Real.logb 2 v₂ := Real.logb_nonneg one_lt_two hv₂
  have hdiv_sand : ∀ N : ℕ, 1 ≤ N →
      (Nat.floor ((N : ℝ) * Lq) : ℝ) / (N : ℝ) * Real.logb 2 v₂ ≤ Real.logb 2 vq ∧
      Real.logb 2 vq ≤ ((Nat.floor ((N : ℝ) * Lq) + 1 : ℕ) : ℝ) / (N : ℝ) * Real.logb 2 v₂ := by
    intro N hN
    obtain ⟨hf1, hf2⟩ := hsand N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hl1 := Real.log_le_log (pow_pos (by linarith) _) hf1
    have hl2 := Real.log_le_log (pow_pos (by linarith) N) hf2
    rw [Real.log_pow, Real.log_pow] at hl1 hl2
    dsimp [Real.logb]
    have hcancel : Real.log vq / Real.log 2 * ((N : ℝ) * Real.log 2) = (N : ℝ) * Real.log vq := by
      field_simp [hlog2_pos.ne']
    exact ⟨by rw [div_mul_div_comm, div_le_iff₀ (mul_pos hNR_pos hlog2_pos), hcancel]; linarith,
      by rw [div_mul_div_comm, le_div_iff₀ (mul_pos hNR_pos hlog2_pos), hcancel]; linarith⟩
  set B : ℝ := Real.logb 2 v₂ + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hexN : ∀ {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, 1 ≤ N ∧ (0 : ℝ) < (N : ℝ) ∧ (1 / (N : ℝ)) * Real.logb 2 v₂ < ε := fun {ε} hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ε + 1)
    have hN1 : 1 ≤ N := by
      have : 0 < B / ε := div_pos hB_pos hε
      exact_mod_cast (show (1 : ℝ) < (N : ℝ) by linarith).le
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hmul := mul_lt_mul_of_pos_right hN hε; field_simp at hmul
    have hltB : Real.logb 2 v₂ < B := by dsimp [B]; linarith
    exact ⟨N, hN1, hNR_pos, by rw [one_div_mul_eq_div, div_lt_iff₀ hNR_pos]; linarith⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨N, hN1, hNR_pos, h1N⟩ := hexN hε
    have h2 := (hdiv_sand N hN1).2
    have hdiv_le : ((Nat.floor ((N : ℝ) * Lq) + 1 : ℕ) : ℝ) / (N : ℝ) ≤ Lq + 1 / (N : ℝ) := by
      have hfl_le : (Nat.floor ((N : ℝ) * Lq) : ℝ) ≤ (N : ℝ) * Lq := Nat.floor_le (by positivity)
      push_cast; rw [add_div]; gcongr; rw [div_le_iff₀ hNR_pos]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv_le hnn]
  · obtain ⟨N, hN1, hNR_pos, h1N⟩ := hexN hε
    have h1 := (hdiv_sand N hN1).1
    have hdiv_ge : Lq - 1 / (N : ℝ) ≤ (Nat.floor ((N : ℝ) * Lq) : ℝ) / (N : ℝ) := by
      have hfl_gt := Nat.lt_floor_add_one ((N : ℝ) * Lq)
      rw [le_div_iff₀ hNR_pos, sub_mul, div_mul_cancel₀ _ hNR_pos.ne']; linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv_ge hnn]

/-- **Corollary 2.23 (`cor:base-independence`)**: base independence of logarithmic asymptotic rank
and logarithmic asymptotic subrank on ordinary graph tensors. -/
theorem cor_base_independence (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (G : _root_.SimpleGraph (Fin n)) {q : ℕ} (hq : 2 ≤ q) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    Real.logb (q : ℝ) (asymptoticRank (graphTensor F G q)) =
      Real.logb 2 (asymptoticRank (graphTensor F G 2)) ∧
    Real.logb (q : ℝ) (asymptoticSubrank (graphTensor F G q)) =
      Real.logb 2 (asymptoticSubrank (graphTensor F G 2)) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have hqR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, hmono_wt, _, hpow_gt⟩ := lem_graph_multiplicative F (n := n)
  have hbase : ∀ (f : TensorSemiring n F → ℝ),
      (∀ {A B}, A ≤ B → f A ≤ f B) →
      (∀ (T : TensorSemiring n F) {m : ℕ}, 1 ≤ m → f (T ^ m) = (f T) ^ m) →
      1 ≤ f (graphTensor F G 2) → 1 ≤ f (graphTensor F G q) →
      Real.logb (q : ℝ) (f (graphTensor F G q)) = Real.logb 2 (f (graphTensor F G 2)) := by
    intro f hf_mono hf_pow hf2_ge1 hfq_ge1
    have heq_mul := logb_two_eq_mul_of_pow_sandwich hf2_ge1 hfq_ge1 hq fun N hN ↦ by
      obtain ⟨hd_pos, h2d_le, hqN_le⟩ := dyadic_floor_bounds hq hN
      set d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
      constructor
      · rw [← hf_pow _ hd_pos, ← hf_pow _ hN]
        refine hf_mono ?_
        classical
        rw [hpow_gt G d (by decide), hpow_gt G N (by omega)]
        exact hmono_wt (isDimMatrix_graphDimMatrix G (Nat.one_le_pow d 2 (by decide)))
          fun _ _ _ ↦ (by dsimp [graphDimMatrix]; split_ifs; exacts [h2d_le, le_rfl])
      · rw [← hf_pow _ hN, ← hf_pow _ (Nat.succ_pos d)]
        refine hf_mono ?_
        classical
        rw [hpow_gt G N (by omega), hpow_gt G (d + 1) (by decide)]
        exact hmono_wt (isDimMatrix_graphDimMatrix G (Nat.one_le_pow N q (by omega)))
          fun _ _ _ ↦ (by dsimp [graphDimMatrix]; split_ifs; exacts [hqN_le, le_rfl])
    dsimp [Real.logb] at heq_mul ⊢
    field_simp [hlogq_pos.ne', hlog2_pos.ne'] at heq_mul ⊢
    linarith
  exact ⟨hbase asymptoticRank
      (fun h ↦ PaperLib.TensorSemiring.asymptoticRank_mono h)
      (fun T {m} _ ↦ PaperLib.TensorSemiring.asymptoticRank_pow T m)
      (PaperLib.TensorSemiring.asymptoticRank_pos_of_ne_zero (graphTensor_ne_zero F G (by decide)))
      (PaperLib.TensorSemiring.asymptoticRank_pos_of_ne_zero
        (graphTensor_ne_zero F G (Nat.one_le_of_lt hq))),
    hbase asymptoticSubrank
      (fun h ↦ PaperLib.TensorSemiring.asymptoticSubrank_mono h)
      (fun T {m} hm ↦ PaperLib.TensorSemiring.asymptoticSubrank_pow hm)
      (PaperLib.TensorSemiring.asymptoticSubrank_pos_of_ne_zero
        (graphTensor_ne_zero F G (by decide)))
      (PaperLib.TensorSemiring.asymptoticSubrank_pos_of_ne_zero
        (graphTensor_ne_zero F G (Nat.one_le_of_lt hq)))⟩

/-! ### Spectral Edge Weights, Exponents, Cuts, and Flattening Lower Bounds -/

/-- **Definition 2.24 (`def:spectral-edge-weights`)**: symmetric zero-diagonal matrix `P^{(φ)}` of
spectral edge weights under `φ : TensorSpectrum n F`. -/
@[expose] noncomputable def spectralEdgeWeight {n : ℕ} {F : Type*} [Field F]
  (φ : TensorSpectrum n F) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else Real.logb 2 (φ (edgeTensor F n i j 2))

theorem spectralEdgeWeight_symm {n : ℕ} {F : Type*} [Field F] (φ : TensorSpectrum n F) :
    (spectralEdgeWeight φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, spectralEdgeWeight, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, edgeTensor_symm]

@[simp]
theorem spectralEdgeWeight_diag {n : ℕ} {F : Type*} [Field F] (φ : TensorSpectrum n F)
    (i : Fin n) : spectralEdgeWeight φ i i = 0 := by
  simp [spectralEdgeWeight]

theorem spectralEdgeWeight_apply {n : ℕ} {F : Type*} [Field F] (φ : TensorSpectrum n F)
    (i j : Fin n) :
    spectralEdgeWeight φ i j = if i = j then 0 else Real.logb 2 (φ (edgeTensor F n i j 2)) := rfl

/-- **Lemma 2.25 (`lem:edge-weights`)**: bounds, power law, product law, graph specialization, and
star inequality for spectral edge weights. -/
theorem lem_edge_weights {n : ℕ} [Fact (2 ≤ n)] {F : Type*} [Field F] (φ : TensorSpectrum n F) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    (∀ {i j : Fin n}, i ≠ j →
      0 ≤ spectralEdgeWeight φ i j ∧ spectralEdgeWeight φ i j ≤ 1 ∧
      ∀ {q : ℕ}, 1 ≤ q → φ (edgeTensor F n i j q) = (q : ℝ) ^ (spectralEdgeWeight φ i j)) ∧
    (∀ {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      φ (weightedGraphTensor F Q) =
        ∏ p ∈ upperPairs n, (Q p.1 p.2 : ℝ) ^ (spectralEdgeWeight φ p.1 p.2) ∧
      φ (weightedGraphTensor F Q) =
        (2 : ℝ) ^ (∑ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2 * spectralEdgeWeight φ p.1 p.2)) ∧
    (∀ (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] {q : ℕ}, 1 ≤ q →
      φ (graphTensor F G q) =
        (q : ℝ) ^ (∑ p ∈ (upperPairs n).filter (fun p ↦ G.Adj p.1 p.2),
          spectralEdgeWeight φ p.1 p.2)) ∧
    (∀ i : Fin n, 1 ≤ ∑ j ∈ Finset.univ.erase i, spectralEdgeWeight φ i j) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have hsingle : ∀ {i j : Fin n}, i ≠ j →
      0 ≤ spectralEdgeWeight φ i j ∧ spectralEdgeWeight φ i j ≤ 1 ∧
      ∀ {q : ℕ}, 1 ≤ q → φ (edgeTensor F n i j q) = (q : ℝ) ^ (spectralEdgeWeight φ i j) := by
    intro i j hij
    have h1_le : (1 : ℝ) ≤ φ (edgeTensor F n i j 2) := by
      simpa using φ.apply_mono (PaperLib.TensorSemiring.one_le_of_ne_zero
        (edgeTensor_ne_zero F i j zero_lt_two))
    have hle_2 : φ (edgeTensor F n i j 2) ≤ 2 := by
      have h2 := φ.apply_mono (edgeTensor_le_natCast F i j 2); rwa [φ.map_natCast] at h2
    have hP_eq : spectralEdgeWeight φ i j = Real.logb 2 (φ (edgeTensor F n i j 2)) := by
      simp [spectralEdgeWeight, hij]
    refine ⟨by rw [hP_eq]; exact Real.logb_nonneg one_lt_two h1_le,
      by rw [hP_eq, Real.logb, div_le_one (Real.log_pos one_lt_two)]
         exact Real.log_le_log (by linarith) hle_2, fun {q} hq ↦ ?_⟩
    rcases eq_or_lt_of_le hq with rfl | hq_gt1
    · rw [edgeTensor_one F i j, φ.map_one, Nat.cast_one, Real.one_rpow]
    · have hpow_f : ∀ {r : ℕ}, 1 ≤ r → ∀ m : ℕ, 1 ≤ m →
          φ (edgeTensor F n i j (r ^ m)) = (φ (edgeTensor F n i j r)) ^ m := fun {r} hr m hm ↦ by
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [pow_succ, ← edgeTensor_mul_eq F (Nat.one_le_pow m r hr) hr, φ.map_mul, ih, pow_succ]
      have hfq_ge1 : (1 : ℝ) ≤ φ (edgeTensor F n i j q) := by
        simpa using φ.apply_mono (PaperLib.TensorSemiring.one_le_of_ne_zero
          (edgeTensor_ne_zero F i j (by omega)))
      have hlog_eq : Real.logb 2 (φ (edgeTensor F n i j q)) =
          Real.logb 2 (q : ℝ) * spectralEdgeWeight φ i j := by
        rw [hP_eq]
        refine logb_two_eq_mul_of_pow_sandwich h1_le hfq_ge1 hq_gt1 fun N hN ↦ ?_
        obtain ⟨hd_pos, h2d_le, hqN_le⟩ := dyadic_floor_bounds hq_gt1 hN
        set d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
        exact ⟨by rw [← hpow_f (by decide) d hd_pos, ← hpow_f hq N hN]
                  exact φ.apply_mono (edgeTensor_mono F (Nat.one_le_pow d 2 (by decide)) h2d_le),
               by rw [← hpow_f hq N hN, ← hpow_f (by decide) (d + 1) (Nat.succ_pos d)]
                  exact φ.apply_mono (edgeTensor_mono F (Nat.one_le_pow N q hq) hqN_le)⟩
      have hexp := Real.rpow_logb zero_lt_two (by norm_num)
        (show 0 < φ (edgeTensor F n i j q) by linarith)
      rw [hlog_eq, Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))] at hexp
      exact hexp.symm
  refine ⟨hsingle, fun {Q} hQ ↦ ?_, fun G _ {q} hq ↦ ?_, fun i ↦ ?_⟩
  · have hprod : φ (weightedGraphTensor F Q) =
        ∏ p ∈ upperPairs n, (Q p.1 p.2 : ℝ) ^ (spectralEdgeWeight φ p.1 p.2) := by
      rw [weightedGraphTensor, spectralPoint_map_prod]
      exact Finset.prod_congr rfl fun p hp ↦
        (hsingle (mem_upperPairs.mp hp).ne).2.2 (hQ.entry_pos p.1 p.2)
    refine ⟨hprod, ?_⟩
    rw [hprod, Real.rpow_sum_of_pos zero_lt_two]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hQp : (0 : ℝ) < (Q p.1 p.2 : ℝ) := by exact_mod_cast hQ.entry_pos p.1 p.2
    dsimp [logWeightMatrix]
    rw [Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hQp]
  · have : DecidableRel G.Adj := ‹_›
    have hEq : graphTensor F G q = weightedGraphTensor F (graphDimMatrix G q) := by
      dsimp [graphTensor]; congr
    rw [hEq, weightedGraphTensor, spectralPoint_map_prod]
    have hsplit : ∏ p ∈ upperPairs n, φ (edgeTensor F n p.1 p.2 (graphDimMatrix G q p.1 p.2)) =
        ∏ p ∈ (upperPairs n).filter (fun p ↦ G.Adj p.1 p.2),
          (q : ℝ) ^ (spectralEdgeWeight φ p.1 p.2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (upperPairs n) (fun p ↦ G.Adj p.1 p.2)]
      have hrest : ∏ p ∈ (upperPairs n).filter (fun p ↦ ¬ G.Adj p.1 p.2),
          φ (edgeTensor F n p.1 p.2 (graphDimMatrix G q p.1 p.2)) = 1 := by
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hna := (Finset.mem_filter.mp hp).2
        simp [graphDimMatrix, hna]
      rw [hrest, mul_one]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hlt := mem_upperPairs.mp (Finset.mem_filter.mp hp).1
      have hadj := (Finset.mem_filter.mp hp).2
      simp only [graphDimMatrix, Matrix.of_apply, ifPos hadj]
      exact (hsingle hlt.ne).2.2 hq
    rw [hsplit, Real.rpow_sum_of_pos (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))]
    congr 1; ext p; simp
  · -- Star inequality: (2 : TensorSemiring n F) ≤ ∏ j ∈ univ.erase i, edgeTensor F n i j 2!
    have herase_ne : (Finset.univ.erase i : Finset (Fin n)).Nonempty := by
      have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    have hstar : ∀ s : Finset (Fin n), s ⊆ Finset.univ.erase i → s.Nonempty →
        ofArray (subsetGhzArray (F := F) n (insert i s) 2 zero_lt_two) ≤
          ∏ j ∈ s, edgeTensor F n i j 2 := by
      intro s hs hs_ne
      classical
      induction s using Finset.induction_on with
      | empty => exact absurd rfl hs_ne.ne_empty
      | insert j s hj ih =>
        have hij : i ≠ j :=
          (Finset.ne_of_mem_erase (hs (Finset.mem_insert_self j s))).symm
        rcases s.eq_empty_or_nonempty with rfl | hs_ne'
        · simp [edgeTensor]
        · rw [Finset.prod_insert hj]
          have hsub' : s ⊆ Finset.univ.erase i := fun x hx ↦ hs (Finset.mem_insert_of_mem hx)
          have hih := ih hsub' hs_ne'
          have hunion : insert i (insert j s) = ({i, j} : Finset (Fin n)) ∪ insert i s := by
            ext x; simp
          rw [hunion]
          have hmerge := PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo
            (subsetGhzArray_union_restrictsTo (F := F) (U := {i, j}) (V := insert i s)
              (v₀ := i) (Finset.mem_insert_self i {j}) (Finset.mem_insert_self i s) zero_lt_two)
          rw [PaperLib.TensorSemiring.ofArray_kroneckerMul] at hmerge
          have hedge : PaperLib.TensorSemiring.ofArray
              (subsetGhzArray (F := F) n {i, j} 2 zero_lt_two) = edgeTensor F n i j 2 := by
            simp [edgeTensor]
          rw [hedge] at hmerge
          exact hmerge.trans (PaperLib.StrassenPreorder.mul_le_mul_left hih _)
    have huniv : insert i (Finset.univ.erase i) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ i)
    have h2_le : ((2 : ℕ) : TensorSemiring n F) ≤
        ∏ j ∈ Finset.univ.erase i, edgeTensor F n i j 2 := by
      have h1 := hstar (Finset.univ.erase i) (Finset.Subset.refl _) herase_ne
      rw [huniv] at h1
      have h2_eq : ((2 : ℕ) : TensorSemiring n F) =
          ofArray (subsetGhzArray n Finset.univ 2 zero_lt_two) := by
        rw [PaperLib.TensorSemiring.natCast_eq_diagTensor,
          PaperLib.TensorSemiring.diagTensor_pos zero_lt_two]
        exact (PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
          (subsetGhzArray_univ_eq_diagArray n zero_lt_two)).symm
      rwa [← h2_eq] at h1
    have hφ_le := φ.apply_mono h2_le
    rw [φ.map_natCast, spectralPoint_map_prod] at hφ_le
    push_cast at hφ_le
    have hprod_eq : ∏ j ∈ Finset.univ.erase i, φ (edgeTensor F n i j 2) =
        (2 : ℝ) ^ (∑ j ∈ Finset.univ.erase i, spectralEdgeWeight φ i j) := by
      rw [Real.rpow_sum_of_pos zero_lt_two]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simpa using (hsingle hij).2.2 (by decide : 1 ≤ 2)
    rw [hprod_eq] at hφ_le
    by_contra hlt
    push Not at hlt
    have : (2 : ℝ) ^ (∑ j ∈ Finset.univ.erase i, spectralEdgeWeight φ i j) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
    rw [Real.rpow_one] at this
    linarith

/-- Symmetric nonnegative zero-diagonal real edge-weight matrix predicate. -/
structure IsWeightMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Symmetry `W i j = W j i`. -/
  symm : W.IsSymm
  /-- Diagonal entries vanish `W i i = 0`. -/
  diag_zero : ∀ i : Fin n, W i i = 0
  /-- Entrywise nonnegativity `0 ≤ W i j`. -/
  nonneg : ∀ i j : Fin n, 0 ≤ W i j

theorem isWeightMatrix_logWeightMatrix {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℕ}
    (hQ : IsDimMatrix Q) : IsWeightMatrix (logWeightMatrix Q) where
  symm := by ext i j; simp [logWeightMatrix, Matrix.IsSymm.ext_iff.mp hQ.symm j i]
  diag_zero i := by simp [logWeightMatrix, hQ.diag_one i]
  nonneg i j := Real.logb_nonneg one_lt_two (by exact_mod_cast hQ.entry_pos i j)

/-- Adjacency weight matrix `A_G` over `ℝ` of a simple graph `G : SimpleGraph (Fin n)`. -/
@[expose] noncomputable def graphWeightMatrix {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := by classical exact Matrix.of fun i j ↦ if G.Adj i j then 1 else 0

theorem graphWeightMatrix_apply {n : ℕ} (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : graphWeightMatrix G i j = if G.Adj i j then 1 else 0 := by
  dsimp [graphWeightMatrix]; split_ifs <;> rfl

theorem graphWeightMatrix_apply_of_adj {n : ℕ} {G : _root_.SimpleGraph (Fin n)} {i j : Fin n}
    (h : G.Adj i j) : graphWeightMatrix G i j = 1 := by
  classical rw [graphWeightMatrix_apply, ifPos h]

theorem graphWeightMatrix_apply_of_not_adj {n : ℕ} {G : _root_.SimpleGraph (Fin n)} {i j : Fin n}
    (h : ¬ G.Adj i j) : graphWeightMatrix G i j = 0 := by
  classical rw [graphWeightMatrix_apply, ifNeg h]

theorem isWeightMatrix_graphWeightMatrix {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    IsWeightMatrix (graphWeightMatrix G) where
  symm := by classical ext i j; simp [graphWeightMatrix, G.adj_comm]
  diag_zero i := by classical simp [graphWeightMatrix]
  nonneg i j := by classical dsimp [graphWeightMatrix]; split_ifs <;> norm_num

/-- **Definition 2.26 (`def:weighted-exponent`)**: support graph of a weight matrix `W`. -/
@[expose] def supportGraph {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsWeightMatrix W) :
    _root_.SimpleGraph (Fin n) where
  Adj i j := 0 < W i j
  symm := ⟨fun i j h ↦ by rwa [Matrix.IsSymm.ext_iff.mp hW.symm i j]⟩
  loopless := ⟨fun i h ↦ by rw [hW.diag_zero i] at h; exact lt_irrefl 0 h⟩

/-- **Definition 2.26 (`def:weighted-exponent`)**: weighted graph exponent
`Γ_F(W) = sup_{φ ∈ Φ_{n,F}} ∑_{i < j} W_{i,j} P_{i,j}^{(φ)}`. -/
@[expose] noncomputable def weightedGraphExponent (F : Type*) [Field F] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ φ : TensorSpectrum n F, ∑ p ∈ upperPairs n, W p.1 p.2 * spectralEdgeWeight φ p.1 p.2

/-- **Definition 2.26 (`def:edge-exponent`)**: weighted edge exponent
`τ_F(W) = Γ_F(W) / ∑_{i < j} W_{i,j}`. -/
@[expose] noncomputable def weightedEdgeExponent (F : Type*) [Field F] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  weightedGraphExponent F W / ∑ p ∈ upperPairs n, W p.1 p.2

/-- **Definition 2.26 (`def:weighted-exponent`)**: unweighted graph exponent `Γ_F(G) = Γ_F(A_G)`. -/
@[expose] noncomputable def graphExponent (F : Type*) [Field F] {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  weightedGraphExponent F (graphWeightMatrix G)

theorem graphExponent_eq_weightedGraphExponent (F : Type*) [Field F] {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) :
    graphExponent F G = weightedGraphExponent F (graphWeightMatrix G) := rfl

/-- **Definition 2.26 (`def:edge-exponent`)**: unweighted edge exponent `τ_F(G) = τ_F(A_G)`. -/
@[expose] noncomputable def edgeExponent (F : Type*) [Field F] {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  weightedEdgeExponent F (graphWeightMatrix G)

theorem isGreatest_weightedGraphExponent (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (W : Matrix (Fin n) (Fin n) ℝ) :
    IsGreatest (Set.range fun φ : TensorSpectrum n F ↦
      ∑ p ∈ upperPairs n, W p.1 p.2 * spectralEdgeWeight φ p.1 p.2)
      (weightedGraphExponent F W) := by
  have : Nonempty (TensorSpectrum n F) := PaperLib.StrassenPreorder.nonempty_spectralPoint
  have hcont : Continuous (fun φ : TensorSpectrum n F ↦
      ∑ p ∈ upperPairs n, W p.1 p.2 * spectralEdgeWeight φ p.1 p.2) := by
    refine continuous_finset_sum _ fun p hp ↦ continuous_const.mul ?_
    have hne : p.1 ≠ p.2 := (mem_upperPairs.mp hp).ne
    simp only [spectralEdgeWeight, Matrix.of_apply, ifNeg hne, Real.logb]
    refine Continuous.div_const ?_ _
    refine Real.continuousOn_log.comp_continuous
      (PaperLib.SpectralPoint.continuous_eval (edgeTensor F n p.1 p.2 2)) fun φ ↦ ?_
    have hn2 : 2 ≤ n := Fact.out
    have : NeZero n := ⟨by omega⟩
    exact (φ.apply_pos_of_ne_zero (edgeTensor_ne_zero F p.1 p.2 zero_lt_two)).ne'
  obtain ⟨φ_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hbdd : BddAbove (Set.range fun φ : TensorSpectrum n F ↦
      ∑ p ∈ upperPairs n, W p.1 p.2 * spectralEdgeWeight φ p.1 p.2) :=
    ⟨_, by rintro _ ⟨φ, rfl⟩; exact hmax (Set.mem_univ φ)⟩
  have heq : weightedGraphExponent F W =
      ∑ p ∈ upperPairs n, W p.1 p.2 * spectralEdgeWeight φ_max p.1 p.2 :=
    le_antisymm (ciSup_le fun φ ↦ hmax (Set.mem_univ φ)) (le_ciSup hbdd φ_max)
  exact ⟨⟨φ_max, heq.symm⟩, by rintro _ ⟨φ, rfl⟩; exact heq ▸ hmax (Set.mem_univ φ)⟩

/-- **Definition 2.27 (`def:cuts`)**: cut weight `cut_W(S)` of a vertex subset
`S : Finset (Fin n)`. -/
@[expose] def cutWeight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ p ∈ (upperPairs n).filter (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)), W p.1 p.2

theorem cutWeight_eq_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    cutWeight W S =
      ∑ p ∈ (upperPairs n).filter (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)),
        W p.1 p.2 := rfl

/-- Nonempty proper vertex subsets `{S : Finset (Fin n) | S.Nonempty ∧ S ≠ Finset.univ}`. -/
@[expose] def properCuts (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ S.Nonempty ∧ S ≠ Finset.univ

@[simp] theorem mem_properCuts {n : ℕ} {S : Finset (Fin n)} :
    S ∈ properCuts n ↔ S.Nonempty ∧ S ≠ Finset.univ :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ S))

theorem properCuts_nonempty {n : ℕ} [Fact (2 ≤ n)] : (properCuts n).Nonempty := by
  have hn2 : 2 ≤ n := Fact.out
  refine ⟨{⟨0, by omega⟩}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun heq ↦ ?_⟩⟩
  have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := heq ▸ Finset.mem_univ _
  simp at h1

/-- **Definition 2.27 (`def:cuts`)**: maximum-cut weight `MaxCut(W)` over nonempty proper cuts. -/
@[expose] noncomputable def maxCut {n : ℕ} [Fact (2 ≤ n)] (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (properCuts n).sup' properCuts_nonempty (cutWeight W)

theorem maxCut_eq_sup' {n : ℕ} [Fact (2 ≤ n)] (W : Matrix (Fin n) (Fin n) ℝ) :
    maxCut W = (properCuts n).sup' properCuts_nonempty (cutWeight W) := rfl

/-- **Definition 2.27 (`def:cuts`)**: minimum-cut weight `MinCut(W)` over nonempty proper cuts. -/
@[expose] noncomputable def minCut {n : ℕ} [Fact (2 ≤ n)] (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (properCuts n).inf' properCuts_nonempty (cutWeight W)

/-- Graph maximum cut `MaxCut(G) = MaxCut(A_G)`. -/
@[expose] noncomputable def graphMaxCut {n : ℕ} [Fact (2 ≤ n)]
    (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  maxCut (graphWeightMatrix G)

theorem graphMaxCut_eq_maxCut {n : ℕ} [Fact (2 ≤ n)] (G : _root_.SimpleGraph (Fin n)) :
    graphMaxCut G = maxCut (graphWeightMatrix G) := rfl

/-- Graph minimum cut `MinCut(G) = MinCut(A_G)`. -/
@[expose] noncomputable def graphMinCut {n : ℕ} [Fact (2 ≤
  n)] (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  minCut (graphWeightMatrix G)

/-- **Lemma 2.28 (`lem:weighted-spectral-formula`)**: exact equality
`Γ_F(W) = log_2 aR_F(WT(Q))` together with monotonicity, convexity, positive homogeneity,
subadditivity, and `ℓ_1` Lipschitz continuity of `Γ_F`. -/
theorem lem_weighted_spectral_formula (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)] :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    (∀ {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      weightedGraphExponent F (logWeightMatrix Q) =
        Real.logb 2 (asymptoticRank (weightedGraphTensor F Q))) ∧
    (∀ G : _root_.SimpleGraph (Fin n),
      graphExponent F G = Real.logb 2 (asymptoticRank (graphTensor F G 2))) ∧
    (∀ {W W' : Matrix (Fin n) (Fin n) ℝ},
      (∀ i j, i < j → W i j ≤ W' i j) →
      weightedGraphExponent F W ≤ weightedGraphExponent F W') ∧
    (∀ (c : ℝ) (W : Matrix (Fin n) (Fin n) ℝ), 0 ≤ c →
      weightedGraphExponent F (c • W) = c * weightedGraphExponent F W) ∧
    (∀ (W W' : Matrix (Fin n) (Fin n) ℝ),
      weightedGraphExponent F (W + W') ≤
        weightedGraphExponent F W + weightedGraphExponent F W') ∧
    (∀ (W W' : Matrix (Fin n) (Fin n) ℝ),
      |weightedGraphExponent F W - weightedGraphExponent F W'| ≤
        ∑ p ∈ upperPairs n, |W p.1 p.2 - W' p.1 p.2|) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have hwt : ∀ {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      weightedGraphExponent F (logWeightMatrix Q) =
        Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) := by
    intro Q hQ
    obtain ⟨⟨φ_w, hφ_w⟩, hmax_w⟩ := isGreatest_weightedGraphExponent F (logWeightMatrix Q)
    obtain ⟨⟨φ_r, hφ_r⟩, hmax_r⟩ :=
      PaperLib.TensorSemiring.isGreatest_spectralPoint_eval (weightedGraphTensor F Q)
    dsimp only at hφ_w hφ_r
    refine le_antisymm ?_ ?_
    · rw [← hφ_w]
      have hle : φ_w (weightedGraphTensor F Q) ≤ asymptoticRank (weightedGraphTensor F Q) :=
        hmax_r ⟨φ_w, rfl⟩
      rw [(lem_edge_weights φ_w).2.1 hQ |>.2] at hle
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_rpow zero_lt_two] at hlog
      dsimp [Real.logb]
      rwa [le_div_iff₀ (Real.log_pos one_lt_two)]
    · have hle : (∑ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2 * spectralEdgeWeight φ_r p.1 p.2) ≤
          weightedGraphExponent F (logWeightMatrix Q) := hmax_w ⟨φ_r, rfl⟩
      have hval := (lem_edge_weights φ_r).2.1 hQ |>.2
      rw [hφ_r] at hval
      change Real.logb 2 (PaperLib.TensorSemiring.asymptoticRank (weightedGraphTensor F Q)) ≤ _
      rw [hval, Real.logb_rpow zero_lt_two (by norm_num)]
      exact hle
  refine ⟨hwt, fun G ↦ ?_, fun {W W'} hle ↦ ?_, fun c W hc ↦ ?_, fun W W' ↦ ?_, fun W W' ↦ ?_⟩
  · classical
    have hlog_eq : weightedGraphExponent F (graphWeightMatrix G) =
        weightedGraphExponent F (logWeightMatrix (graphDimMatrix G 2)) := by
      congr 1; ext i j; dsimp [graphWeightMatrix, logWeightMatrix, graphDimMatrix]
      split_ifs <;> simp
    unfold graphExponent
    rw [hlog_eq, hwt (isDimMatrix_graphDimMatrix G (by decide))]
    rfl
  · obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F W
    obtain ⟨_, hmax'⟩ := isGreatest_weightedGraphExponent F W'
    dsimp only at hφ
    rw [← hφ]
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans (hmax' ⟨φ, rfl⟩)
    exact mul_le_mul_of_nonneg_right (hle _ _ (mem_upperPairs.mp hp))
      ((lem_edge_weights φ).1 (mem_upperPairs.mp hp).ne).1
  · obtain ⟨⟨φ₁, hφ₁⟩, hmax₁⟩ := isGreatest_weightedGraphExponent F (c • W)
    obtain ⟨⟨φ₂, hφ₂⟩, hmax₂⟩ := isGreatest_weightedGraphExponent F W
    dsimp only at hφ₁ hφ₂
    refine le_antisymm ?_ ?_
    · rw [← hφ₁]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmax₂ ⟨φ₁, rfl⟩) hc
    · rw [← hφ₂, Finset.mul_sum]
      exact (le_of_eq (Finset.sum_congr rfl fun p _ ↦ by simp [mul_assoc])).trans
        (hmax₁ ⟨φ₂, rfl⟩)
  · obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F (W + W')
    obtain ⟨_, hm₁⟩ := isGreatest_weightedGraphExponent F W
    obtain ⟨_, hm₂⟩ := isGreatest_weightedGraphExponent F W'
    dsimp only at hφ
    rw [← hφ]
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    exact add_le_add (hm₁ ⟨φ, rfl⟩) (hm₂ ⟨φ, rfl⟩)
  · have hbound : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
        weightedGraphExponent F A - weightedGraphExponent F B ≤
          ∑ p ∈ upperPairs n, |A p.1 p.2 - B p.1 p.2| := by
      intro A B
      obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F A
      obtain ⟨_, hmB⟩ := isGreatest_weightedGraphExponent F B
      dsimp only at hφ
      have hleB : (∑ p ∈ upperPairs n, B p.1 p.2 * spectralEdgeWeight φ p.1 p.2) ≤
          weightedGraphExponent F B := hmB ⟨φ, rfl⟩
      rw [← hφ]
      calc (∑ p ∈ upperPairs n, A p.1 p.2 * spectralEdgeWeight φ p.1 p.2) -
            weightedGraphExponent F B
          ≤ (∑ p ∈ upperPairs n, A p.1 p.2 * spectralEdgeWeight φ p.1 p.2) -
              ∑ p ∈ upperPairs n, B p.1 p.2 * spectralEdgeWeight φ p.1 p.2 :=
            sub_le_sub_left hleB _
        _ = ∑ p ∈ upperPairs n, (A p.1 p.2 - B p.1 p.2) * spectralEdgeWeight φ p.1 p.2 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun p _ ↦ (sub_mul _ _ _).symm
        _ ≤ ∑ p ∈ upperPairs n, |A p.1 p.2 - B p.1 p.2| := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨h0, h1, -⟩ := (lem_edge_weights φ).1 (mem_upperPairs.mp hp).ne
            calc (A p.1 p.2 - B p.1 p.2) * spectralEdgeWeight φ p.1 p.2
                ≤ |A p.1 p.2 - B p.1 p.2| * spectralEdgeWeight φ p.1 p.2 :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) h0
              _ ≤ |A p.1 p.2 - B p.1 p.2| * 1 :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = |A p.1 p.2 - B p.1 p.2| := mul_one _
    rw [abs_le]
    refine ⟨?_, hbound W W'⟩
    have h2 := hbound W' W
    have hsym : ∑ p ∈ upperPairs n, |W' p.1 p.2 - W p.1 p.2| =
        ∑ p ∈ upperPairs n, |W p.1 p.2 - W' p.1 p.2| :=
      Finset.sum_congr rfl fun p _ ↦ abs_sub_comm _ _
    linarith

end Papers.arxiv_2610_34273
