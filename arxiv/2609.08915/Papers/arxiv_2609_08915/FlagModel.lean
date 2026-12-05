module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.TransferMinor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordering-Face Flags, Chambers, and the Flag Bound

Ordered kernel cones, ordering faces, facet existence, `q`-relation chamber subdivision and
chamber extension (`M-lem:chamber-extension`), extreme-ray cofactor height estimates outside a
proper subspace, and the flag bound (`M-thmD`, `M-thm:flag-model`, `M-eq:rank-sensitive-sum`)
from Section 3 (`M-sec:flag`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`),
verified under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

section RowDotAndKernel

/-- The real linear functional on `Fin n → ℝ` given by pairing with an integer vector `v`. -/
def rowDotReal {n : ℕ} (v : Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (v j : ℝ) * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]
/-- Definitional unfolding of `rowDotReal`. -/
theorem rowDotReal_def {n : ℕ} (v : Fin n → ℤ) :
    (rowDotReal v : (Fin n → ℝ) → ℝ) = fun x ↦ ∑ j, (v j : ℝ) * x j := by rfl
/-- Evaluation of `rowDotReal v` at `x`. -/
@[simp, grind =] theorem rowDotReal_apply {n : ℕ} (v : Fin n → ℤ) (x : Fin n → ℝ) :
    rowDotReal v x = ∑ j, (v j : ℝ) * x j := by rfl
private lemma rowDotReal_zsmul {n : ℕ} (c : ℤ) (v : Fin n → ℤ) (x : Fin n → ℝ) :
    rowDotReal (c • v) x = (c : ℝ) * rowDotReal v x := by simp [Finset.mul_sum, mul_assoc]
private lemma rowDotReal_add_smul {n : ℕ} (v : Fin n → ℤ) (c : ℝ) (p y : Fin n → ℝ) :
    rowDotReal v (p + c • y) = rowDotReal v p + c * rowDotReal v y := by
  rw [map_add, map_smul, smul_eq_mul]
private lemma rowDotReal_sub_smul {n : ℕ} (v : Fin n → ℤ) (c : ℝ) (p y : Fin n → ℝ) :
    rowDotReal v (p - c • y) = rowDotReal v p - c * rowDotReal v y := by
  rw [map_sub, map_smul, smul_eq_mul]
private lemma restoreZero_zsmul {n : ℕ} (c : ℤ) (v : Fin n → ℤ) :
    restoreZero (c • v) = c • restoreZero v := by
  ext i; refine Fin.cases ?_ (fun j ↦ by simp [restoreZero_succ]) i
  simp [restoreZero_zero, Finset.mul_sum]

/-- The real kernel `ker_ℝ B ⊆ ℝ^n` cut out by `k` integer rows `B : Fin k → (Fin n → ℤ)`. -/
def realKernelOfRows {n k : ℕ} (B : Fin k → (Fin n → ℤ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ i : Fin k, ∑ j, (B i j : ℝ) * x j = 0}
  zero_mem' _ := by simp
  add_mem' hx hy i := by simp [mul_add, Finset.sum_add_distrib, hx i, hy i]
  smul_mem' c x hx i := by simp [mul_left_comm, ← Finset.mul_sum, hx i]
/-- Definitional unfolding of `realKernelOfRows`. -/
theorem realKernelOfRows_def {n k : ℕ} (B : Fin k → (Fin n → ℤ)) :
    (realKernelOfRows B : Set (Fin n → ℝ)) =
      {x | ∀ i : Fin k, ∑ j, (B i j : ℝ) * x j = 0} := by rfl
/-- Membership in `realKernelOfRows B`. -/
@[simp, grind =] theorem mem_realKernelOfRows_iff {n k : ℕ} {B : Fin k → (Fin n → ℤ)}
    {x : Fin n → ℝ} : x ∈ realKernelOfRows B ↔ ∀ i : Fin k, ∑ j, (B i j : ℝ) * x j = 0 := by
  exact Iff.rfl
/-- Consing a row `r` onto `B` intersects `realKernelOfRows B` with `ker (rowDotReal r)`. -/
theorem realKernelOfRows_cons {n k : ℕ} (r : Fin n → ℤ) (B : Fin k → (Fin n → ℤ)) :
    realKernelOfRows (Fin.cons r B) = realKernelOfRows B ⊓ LinearMap.ker (rowDotReal r) := by
  ext x; simp [Fin.forall_fin_succ, and_comm]
private def rowEval (K : Type*) [CommRing K] {n k : ℕ} (B : Fin k → (Fin n → ℤ)) :
    (Fin n → K) →ₗ[K] (Fin k → K) where
  toFun x i := ∑ j, (B i j : K) * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.mul_sum, mul_left_comm]

/-- For `k` `ℚ`-linearly independent rows `B : Fin k → (Fin n → ℤ)`, `k ≤ n` and
`Module.finrank ℝ (realKernelOfRows B) = n - k`. -/
theorem finrank_realKernelOfRows {n k : ℕ} {B : Fin k → (Fin n → ℤ)}
    (hB : LinearIndependent ℚ (fun i j ↦ (B i j : ℚ))) :
    k ≤ n ∧ Module.finrank ℝ (realKernelOfRows B) = n - k := by
  have hrange : LinearMap.range (rowEval ℚ B) = ⊤ := by
    by_contra hne
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (rowEval ℚ B))
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top] at hlt
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show
      (LinearMap.range (rowEval ℚ B)).dualAnnihilator ≠ ⊥ from fun hb ↦ by
      rw [hb, finrank_bot] at hsum; omega)
    have hc0 : (fun j ↦ f (Pi.single j 1)) = 0 := funext (Fintype.linearIndependent_iff.mp hB _
      (funext fun i ↦ by
        have hfi := (Submodule.mem_dualAnnihilator _).mp hf_mem _ ⟨Pi.single i 1, rfl⟩
        have hMx : rowEval ℚ B (Pi.single i 1) = ∑ j : Fin k, (B j i : ℚ) • Pi.single j 1 := by
          ext j; simp [rowEval, Finset.sum_apply, Pi.single_apply]
        rw [hMx, map_sum] at hfi; simpa [smul_eq_mul, mul_comm] using hfi))
    exact hf_ne (LinearMap.ext fun y ↦ by
      rw [show y = ∑ j : Fin k, y j • Pi.single j (1 : ℚ) from by
        ext l; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp [fun j ↦ congrFun hc0 j])
  choose w hw using fun l : Fin k ↦
    LinearMap.mem_range.mp (hrange.symm ▸ Submodule.mem_top : Pi.single l (1 : ℚ) ∈ _)
  have hev_range : LinearMap.range (rowEval ℝ B) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rw [show y = ∑ l : Fin k, y l • Pi.single l (1 : ℝ) from by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ⟨fun j ↦ (w l j : ℝ), ?_⟩
    ext i; simpa [rowEval, Pi.single_apply, apply_ite (Rat.cast (K := ℝ))] using
      congrArg (Rat.cast (K := ℝ)) (congrFun (hw l) i)
  have hrank := LinearMap.finrank_range_add_finrank_ker (rowEval ℝ B)
  rw [hev_range, show LinearMap.ker (rowEval ℝ B) = realKernelOfRows B from by
    ext x; simp [rowEval, LinearMap.mem_ker, funext_iff], finrank_top,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
  exact ⟨by omega, by omega⟩

/-- If `r` does not vanish identically on `realKernelOfRows B`, then `Fin.cons r B` remains
`ℚ`-linearly independent. -/
theorem linearIndependent_cons_of_exists_dot_ne_zero {n k : ℕ} {B : Fin k → (Fin n → ℤ)}
    (hB : LinearIndependent ℚ (fun i j ↦ (B i j : ℚ))) {r : Fin n → ℤ}
    (hr : ∃ x ∈ realKernelOfRows B, ∑ j, (r j : ℝ) * x j ≠ 0) :
    LinearIndependent ℚ
      (fun i j ↦ ((Fin.cons r B : Fin (k + 1) → Fin n → ℤ) i j : ℚ)) := by
  obtain ⟨x, hxB, hxr⟩ := hr; rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : ∑ j : Fin n, ((c 0 : ℝ) * (r j : ℝ) +
      ∑ i : Fin k, (c i.succ : ℝ) * (B i j : ℝ)) * x j = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hq := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hq
    rw [show (c 0 : ℝ) * (r j : ℝ) + ∑ i : Fin k, (c i.succ : ℝ) * (B i j : ℝ) = 0 from by
      exact_mod_cast hq, zero_mul]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum] at h0
  have hswap : ∑ j : Fin n, ∑ i : Fin k, (c i.succ : ℝ) * ((B i j : ℝ) * x j) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum, mem_realKernelOfRows_iff.mp hxB i, mul_zero]
  have hc0 : c 0 = 0 := by
    exact_mod_cast (mul_eq_zero.mp (by linarith : (c 0 : ℝ) * ∑ j, (r j : ℝ) * x j = 0))
      |>.resolve_right hxr
  exact fun i ↦ Fin.cases hc0 (Fintype.linearIndependent_iff.mp hB (fun j ↦ c j.succ) (by
    ext j; have hq := congrFun hc j; simpa [Fin.sum_univ_succ, hc0] using hq)) i

private lemma exists_forall_linearMap_ne_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : Finset (M →ₗ[ℝ] ℝ)) (hF : ∀ f ∈ F, f ≠ 0) : ∃ y : M, ∀ f ∈ F, f y ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s has ih =>
    obtain ⟨y, hy⟩ := ih fun f hf ↦ hF f (Finset.mem_insert_of_mem hf)
    by_cases hay : a y ≠ 0
    · exact ⟨y, fun f hf ↦ (Finset.mem_insert.mp hf).elim (· ▸ hay) (hy f)⟩
    · obtain ⟨u, hu⟩ : ∃ u : M, a u ≠ 0 := by_contra fun h ↦
        hF a (Finset.mem_insert_self a s) (LinearMap.ext fun x ↦ not_ne_iff.mp (not_exists.mp h x))
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 (s.image fun f ↦ -(f y) / f u))
      refine ⟨y + t • u, fun f hf ↦ ?_⟩
      rcases Finset.mem_insert.mp hf with rfl | hfs
      · rw [map_add, map_smul, smul_eq_mul, not_ne_iff.mp hay, zero_add]
        exact mul_ne_zero (fun h ↦ ht (h.symm ▸ Finset.mem_insert_self 0 _)) hu
      · rw [map_add, map_smul, smul_eq_mul]; by_cases hfu : f u = 0
        · rw [hfu, mul_zero, add_zero]; exact hy f hfs
        · intro hs; exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨f, hfs, (div_eq_iff hfu).mpr (by linarith)⟩))

private lemma realKernel_eq_realKernelOfRows_of_basis {n q : ℕ} {T : Fin (n + 1) → ℝ}
    {δ : Fin (shortRelRank q T) → (Fin (n + 1) → ℤ)} (hδ_mem : ∀ j, δ j ∈ zeroProfile q T)
    (hδ_li : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ))) :
    realKernel q T = realKernelOfRows (fun j ↦ deleteZero (δ j)) := by
  let u : Fin (shortRelRank q T) → (Fin n → ℚ) := fun j i ↦ (deleteZero (δ j) i : ℚ)
  have hspan_eq : Submodule.span ℚ (Set.range u) = shortRelSubspace q T :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ deleteZero_mem_shortRelSubspace (hδ_mem j))
      (by rw [finrank_span_eq_card hδ_li, Fintype.card_fin, ← shortRelRank_def])
  ext x; rw [mem_realKernel_iff, mem_realKernelOfRows_iff]
  refine ⟨fun hx j ↦ by exact_mod_cast hx (u j) (deleteZero_mem_shortRelSubspace (hδ_mem j)),
    fun hx v hv ↦ ?_⟩
  rw [← hspan_eq] at hv; induction hv using Submodule.span_induction with
  | mem _ hw => obtain ⟨j, rfl⟩ := hw; exact_mod_cast hx j
  | zero => simp
  | add _ _ _ _ hw₁ hw₂ => simp [add_mul, Finset.sum_add_distrib, hw₁, hw₂]
  | smul _ _ _ hw => simp [mul_assoc, ← Finset.mul_sum, hw]

end RowDotAndKernel

section OrderedConeAndFaces

/-- The ordered cone `K_0(L) = L ∩ {0 ≤ x_0 ≤ ... ≤ x_{n-1}}` defined via `orderBoundaryRow`. -/
def orderedCone {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ L | ∀ k : Fin n, 0 ≤ ∑ j, (orderBoundaryRow k j : ℝ) * x j}
/-- Definitional unfolding of `orderedCone`. -/
theorem orderedCone_def {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    orderedCone L = {x ∈ L | ∀ k : Fin n, 0 ≤ ∑ j, (orderBoundaryRow k j : ℝ) * x j} := by rfl
/-- Membership characterization of `orderedCone L`. -/
@[simp, grind =] theorem mem_orderedCone_iff {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)}
    {x : Fin n → ℝ} :
    x ∈ orderedCone L ↔ x ∈ L ∧ ∀ k : Fin n, 0 ≤ ∑ j, (orderBoundaryRow k j : ℝ) * x j := by
  exact Iff.rfl
/-- Equivalence between `orderedCone L` and nonnegative monotone vectors in `L`. -/
theorem mem_orderedCone_iff_monotone {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ orderedCone L ↔ x ∈ L ∧ (∀ j : Fin n, 0 ≤ x j) ∧ Monotone x := by
  rcases n with _ | m
  · simp [Subsingleton.monotone]
  · rw [mem_orderedCone_iff, Fin.forall_fin_succ]
    simp only [sum_orderBoundaryRow_zero_mul, sum_orderBoundaryRow_succ_mul, sub_nonneg]
    rw [← Fin.monotone_iff_le_succ]
    exact ⟨fun ⟨hxL, hx0, hm⟩ ↦ ⟨hxL, fun j ↦ hx0.trans (hm (Fin.zero_le j)), hm⟩,
      fun ⟨hxL, hnn, hm⟩ ↦ ⟨hxL, hnn 0, hm⟩⟩
/-- `0` lies in `orderedCone L`. -/
theorem zero_mem_orderedCone {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    (0 : Fin n → ℝ) ∈ orderedCone L := by simp
/-- `orderedCone L` is closed under addition. -/
theorem orderedCone_add_mem {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hx : x ∈ orderedCone L) (hy : y ∈ orderedCone L) : x + y ∈ orderedCone L :=
  ⟨L.add_mem hx.1 hy.1, fun k ↦ by
    simpa [mul_add, Finset.sum_add_distrib] using add_nonneg (hx.2 k) (hy.2 k)⟩
/-- `orderedCone L` is closed under nonnegative scalar multiplication. -/
theorem orderedCone_smul_mem {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)} {c : ℝ} (hc : 0 ≤ c)
    {x : Fin n → ℝ} (hx : x ∈ orderedCone L) : c • x ∈ orderedCone L :=
  ⟨L.smul_mem c hx.1, fun k ↦ by
    simpa [mul_left_comm, ← Finset.mul_sum] using mul_nonneg hc (hx.2 k)⟩
/-- Every nonzero point of `orderedCone L` has strictly positive last coordinate. -/
theorem height_pos_of_mem_orderedCone_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {L : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ orderedCone L) (hne : x ≠ 0) :
    0 < x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  obtain ⟨_, hnonneg, hmono⟩ := mem_orderedCone_iff_monotone.mp hx; by_contra hnp
  exact hne (funext fun j ↦ le_antisymm ((hmono (Fin.le_iff_val_le_val.mpr
    (by have := j.isLt; dsimp; omega))).trans (not_lt.mp hnp)) (hnonneg j))
/-- `orderedCone L` is pointed: if `x` and `-x` both lie in `orderedCone L`, then `x = 0`. -/
theorem orderedCone_pointed {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ orderedCone L) (hnx : -x ∈ orderedCone L) : x = 0 := by
  obtain ⟨_, hp, _⟩ := mem_orderedCone_iff_monotone.mp hx
  obtain ⟨_, hn, _⟩ := mem_orderedCone_iff_monotone.mp hnx
  ext j; have h1 := hn j; simp only [Pi.neg_apply] at h1; rw [Pi.zero_apply]
  exact le_antisymm (by linarith) (hp j)
private lemma eq_zero_of_forall_orderBoundaryRow_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ k : Fin n, rowDotReal (orderBoundaryRow k) x = 0) : x = 0 :=
  orderedCone_pointed (L := ⊤) ⟨Submodule.mem_top, fun k ↦ (hx k).ge⟩
    ⟨Submodule.mem_top, fun k ↦ by rw [← rowDotReal_apply, map_neg, hx k, neg_zero]⟩

/-- `W` has a relative interior point in `orderedCone W` on which every nonvanishing
`orderBoundaryRow` is strictly positive. -/
def HasOrderedRelint {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ z ∈ orderedCone W, ∀ k : Fin n,
    (∑ j, (orderBoundaryRow k j : ℝ) * z j = 0) →
    ∀ x ∈ W, ∑ j, (orderBoundaryRow k j : ℝ) * x j = 0
/-- Definitional unfolding of `HasOrderedRelint`. -/
theorem hasOrderedRelint_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    HasOrderedRelint W = (∃ z ∈ orderedCone W, ∀ k : Fin n,
      (∑ j, (orderBoundaryRow k j : ℝ) * z j = 0) →
      ∀ x ∈ W, ∑ j, (orderBoundaryRow k j : ℝ) * x j = 0) := by rfl
/-- Characterization of `HasOrderedRelint`. -/
theorem hasOrderedRelint_iff {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    HasOrderedRelint W ↔ ∃ z ∈ orderedCone W, ∀ k : Fin n,
      (∑ j, (orderBoundaryRow k j : ℝ) * z j = 0) →
      ∀ x ∈ W, ∑ j, (orderBoundaryRow k j : ℝ) * x j = 0 := by exact Iff.rfl
/-- `W ≤ L` is an ordering face of `L` if it is cut out inside `L` by a subset of
`orderBoundaryRow`s and has a relative interior point in `orderedCone W`. -/
def IsOrderingFace {n : ℕ} (L W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  (∃ I : Finset (Fin n), ∀ x : Fin n → ℝ,
    x ∈ W ↔ x ∈ L ∧ ∀ k ∈ I, ∑ j, (orderBoundaryRow k j : ℝ) * x j = 0) ∧ HasOrderedRelint W
/-- Definitional unfolding of `IsOrderingFace`. -/
theorem isOrderingFace_def {n : ℕ} (L W : Submodule ℝ (Fin n → ℝ)) :
    IsOrderingFace L W = ((∃ I : Finset (Fin n), ∀ x : Fin n → ℝ,
      x ∈ W ↔ x ∈ L ∧ ∀ k ∈ I, ∑ j, (orderBoundaryRow k j : ℝ) * x j = 0) ∧
    HasOrderedRelint W) := by rfl
/-- Characterization of `IsOrderingFace`. -/
theorem isOrderingFace_iff {n : ℕ} (L W : Submodule ℝ (Fin n → ℝ)) :
    IsOrderingFace L W ↔ (∃ I : Finset (Fin n), ∀ x : Fin n → ℝ,
      x ∈ W ↔ x ∈ L ∧ ∀ k ∈ I, ∑ j, (orderBoundaryRow k j : ℝ) * x j = 0) ∧
    HasOrderedRelint W := by exact Iff.rfl
/-- Every ordering face of `L` is a submodule of `L`. -/
theorem IsOrderingFace.le {n : ℕ} {L W : Submodule ℝ (Fin n → ℝ)} (hW : IsOrderingFace L W) :
    W ≤ L := fun _ hx ↦ ((hW.1.choose_spec _).mp hx).1
/-- Every ordering face has an ordered relative interior point. -/
theorem IsOrderingFace.hasOrderedRelint {n : ℕ} {L W : Submodule ℝ (Fin n → ℝ)}
    (hW : IsOrderingFace L W) : HasOrderedRelint W := hW.2
private lemma orderBoundaryRow_dot_translateZero_pos {n : ℕ} {T : Fin (n + 1) → ℝ}
    (hT : StrictMono T) (k : Fin n) :
    0 < ∑ j, (orderBoundaryRow k j : ℝ) * translateZero T j := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [sum_orderBoundaryRow_zero_mul]; exact translateZero_pos hT 0
    · rw [sum_orderBoundaryRow_succ_mul]
      exact sub_pos.mpr (translateZero_strictMono hT j.castSucc_lt_succ)
/-- Whenever `T : Fin (n + 1) → ℝ` is strictly monotone, `realKernel q T` is an ordering face of
itself via `translateZero T`. -/
theorem isOrderingFace_self_realKernel {n : ℕ} (q : ℕ) {T : Fin (n + 1) → ℝ}
    (hT : StrictMono T) : IsOrderingFace (realKernel q T) (realKernel q T) := by
  refine ⟨⟨∅, fun x ↦ by simp⟩, translateZero T, ?_, fun k hk ↦
    False.elim ((orderBoundaryRow_dot_translateZero_pos hT k).ne' hk)⟩
  rw [mem_orderedCone_iff_monotone]
  exact ⟨translateZero_mem_realKernel q T, fun j ↦ (translateZero_pos hT j).le,
    (translateZero_strictMono hT).monotone⟩
private lemma finrank_inter_ker_rowDotReal {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {r : Fin n → ℤ} (hr : ∃ x ∈ W, ∑ j, (r j : ℝ) * x j ≠ 0) :
    Module.finrank ℝ ↥(W ⊓ LinearMap.ker (rowDotReal r)) = Module.finrank ℝ W - 1 := by
  let g : W →ₗ[ℝ] ℝ := (rowDotReal r).comp W.subtype; obtain ⟨x₀, hx₀W, hx₀⟩ := hr
  have hrange : LinearMap.range g = ⊤ := eq_top_iff.mpr fun c _ ↦
    ⟨(c / rowDotReal r x₀) • ⟨x₀, hx₀W⟩, by simp [g, div_mul_cancel₀ c hx₀]⟩
  let e : LinearMap.ker g ≃ₗ[ℝ] ↥(W ⊓ LinearMap.ker (rowDotReal r)) :=
    ⟨⟨⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, finrank_top, Module.finrank_self, e.finrank_eq] at hrank; omega

/-- **Facet existence (`M-sec:flag`)**: for an ordering face `W` of `L` with `2 ≤ finrank W` and
`ℚ`-linearly independent rows `B`, there is `k₀` nonvanishing on `W` such that
`W ⊓ ker (rowDotReal (orderBoundaryRow k₀))` is an ordering face of `L` of dimension `finrank W - 1`
and `Fin.cons (orderBoundaryRow k₀) B` remains `ℚ`-linearly independent. -/
theorem exists_ordering_facet {n k : ℕ} {L W : Submodule ℝ (Fin n → ℝ)}
    (hW : IsOrderingFace L W) (hdim : 2 ≤ Module.finrank ℝ W)
    {B : Fin k → (Fin n → ℤ)} (hB_li : LinearIndependent ℚ (fun i j ↦ (B i j : ℚ)))
    (hB_ker : W = realKernelOfRows B) :
    ∃ k₀ : Fin n, (∃ x ∈ W, ∑ j, (orderBoundaryRow k₀ j : ℝ) * x j ≠ 0) ∧
      IsOrderingFace L (W ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))) ∧
      Module.finrank ℝ ↥(W ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))) =
        Module.finrank ℝ W - 1 ∧
      LinearIndependent ℚ
        (fun i j ↦ ((Fin.cons (orderBoundaryRow k₀) B : Fin (k + 1) → Fin n → ℤ) i j : ℚ)) := by
  classical
  obtain ⟨z, hz_cone, hz_rel⟩ := hW.hasOrderedRelint
  have hzW : z ∈ W := (mem_orderedCone_iff.mp hz_cone).1
  let f : Fin n → W →ₗ[ℝ] ℝ := fun j ↦ (rowDotReal (orderBoundaryRow j)).comp W.subtype
  let Iact := Finset.univ.filter fun j ↦ f j ≠ 0
  have hf0 : ∀ j ∉ Iact, f j = 0 := fun j hj ↦
    by_contra fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hf_pos : ∀ j ∈ Iact, 0 < f j ⟨z, hzW⟩ := fun j hj ↦
    lt_of_le_of_ne ((mem_orderedCone_iff.mp hz_cone).2 j) fun heq ↦
      (Finset.mem_filter.mp hj).2 (LinearMap.ext fun ⟨x, hxW⟩ ↦ hz_rel j heq.symm x hxW)
  let φ : Fin n × Fin n → W →ₗ[ℝ] ℝ := fun p ↦
    (f p.1 ⟨z, hzW⟩) • f p.2 - (f p.2 ⟨z, hzW⟩) • f p.1
  obtain ⟨y₀, hy₀⟩ := exists_forall_linearMap_ne_zero
    (((Iact.product Iact).filter fun p ↦ φ p ≠ 0).image φ) fun g hg ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg; exact (Finset.mem_filter.mp hp).2
  have hphi_y₀ : ∀ j₁ ∈ Iact, ∀ j₂ ∈ Iact, φ (j₁, j₂) ≠ 0 → φ (j₁, j₂) y₀ ≠ 0 :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ hy₀ _ (Finset.mem_image.mpr ⟨(j₁, j₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj₁, hj₂⟩, hne⟩, rfl⟩)
  obtain ⟨j₁, hj₁⟩ : Iact.Nonempty := by
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show W ≠ ⊥ from fun hb ↦ by rw [hb, finrank_bot] at hdim; omega)
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hw0 (eq_zero_of_forall_orderBoundaryRow_zero fun j ↦
      DFunLike.congr_fun (hf0 j (by simp [hemp])) ⟨w, hwW⟩)
  have hy₀_nz : ∃ j ∈ Iact, f j y₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have hy0 : y₀ = 0 := Subtype.ext (eq_zero_of_forall_orderBoundaryRow_zero fun j ↦
      if hj : j ∈ Iact then h0 j hj else DFunLike.congr_fun (hf0 j hj) y₀)
    have hK : LinearMap.ker (f j₁) = ⊥ := eq_bot_iff.mpr fun ⟨x, hxW⟩ hxK ↦
      Subtype.ext (eq_zero_of_forall_orderBoundaryRow_zero fun j ↦ by
        by_cases hj : j ∈ Iact
        · have hphi0 : φ (j₁, j) = 0 := by_contra fun hne ↦
            hphi_y₀ j₁ hj₁ j hj hne (by simp [hy0])
          have h := DFunLike.congr_fun hphi0 ⟨x, hxW⟩
          simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.zero_apply, show f j₁ ⟨x, hxW⟩ = 0 from hxK, mul_zero, sub_zero,
            mul_eq_zero] at h
          exact h.resolve_left (hf_pos j₁ hj₁).ne'
        · exact DFunLike.congr_fun (hf0 j hj) ⟨x, hxW⟩)
    have hfin := LinearMap.finrank_range_add_finrank_ker (f j₁)
    have hr_le : Module.finrank ℝ (LinearMap.range (f j₁)) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (f j₁))
    rw [hK, finrank_bot, add_zero] at hfin; omega
  obtain ⟨y, hy_phi, hy_neg⟩ : ∃ y : W,
      (∀ j₁ ∈ Iact, ∀ j₂ ∈ Iact, φ (j₁, j₂) ≠ 0 → φ (j₁, j₂) y ≠ 0) ∧
      ∃ j ∈ Iact, f j y < 0 := by
    by_cases hneg : ∃ j ∈ Iact, f j y₀ < 0
    · exact ⟨y₀, hphi_y₀, hneg⟩
    · push Not at hneg; obtain ⟨j, hj, hjnz⟩ := hy₀_nz
      exact ⟨-y₀, fun j₁ hj₁ j₂ hj₂ hne ↦ by
          rw [map_neg, neg_ne_zero]; exact hphi_y₀ _ hj₁ _ hj₂ hne,
        j, hj, by simp [lt_of_le_of_ne (hneg j hj) hjnz.symm]⟩
  obtain ⟨k₀, hk₀N, hk₀_min⟩ := Finset.exists_min_image (Iact.filter fun j ↦ f j y < 0)
    (fun j ↦ f j ⟨z, hzW⟩ / (-f j y))
    (by obtain ⟨j, hj, hlt⟩ := hy_neg; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hlt⟩⟩)
  have hk₀_act := (Finset.mem_filter.mp hk₀N).1; have hk₀_neg := (Finset.mem_filter.mp hk₀N).2
  let t₀ : ℝ := f k₀ ⟨z, hzW⟩ / (-f k₀ y)
  have ht₀_pos : 0 < t₀ := div_pos (hf_pos k₀ hk₀_act) (neg_pos.mpr hk₀_neg)
  have hk₀_mul : t₀ * (-f k₀ y) = f k₀ ⟨z, hzW⟩ := by dsimp [t₀]; field_simp [hk₀_neg.ne]
  have hk₀_nt : ∃ x ∈ W, ∑ j, (orderBoundaryRow k₀ j : ℝ) * x j ≠ 0 := by
    by_contra h; push Not at h
    exact (Finset.mem_filter.mp hk₀_act).2 (LinearMap.ext fun ⟨x, hxW⟩ ↦ h x hxW)
  obtain ⟨I, hI⟩ := hW.1
  have hface : IsOrderingFace L (W ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))) := by
    refine ⟨⟨insert k₀ I, fun x ↦ ?_⟩, z + t₀ • y.1, ⟨⟨W.add_mem hzW (W.smul_mem t₀ y.2), by
      change f k₀ (⟨z, hzW⟩ + t₀ • y) = 0; rw [map_add, map_smul, smul_eq_mul]; linarith⟩,
      fun j ↦ ?_⟩, fun j hzj x hxW' ↦ ?_⟩
    · simp only [Submodule.mem_inf, LinearMap.mem_ker, rowDotReal_apply, hI x, Finset.mem_insert]
      exact ⟨fun ⟨⟨hxL, hxI⟩, hxk⟩ ↦ ⟨hxL, fun k hk ↦ hk.elim (· ▸ hxk) (hxI k)⟩,
        fun ⟨hxL, hxk⟩ ↦ ⟨⟨hxL, fun k hk ↦ hxk k (Or.inr hk)⟩, hxk k₀ (Or.inl rfl)⟩⟩
    · change 0 ≤ f j (⟨z, hzW⟩ + t₀ • y); rw [map_add, map_smul, smul_eq_mul]
      by_cases hj : j ∈ Iact
      · by_cases hjy : 0 ≤ f j y
        · linarith [hf_pos j hj, mul_nonneg ht₀_pos.le hjy]
        · have hmul := (le_div_iff₀ (neg_pos.mpr (lt_of_not_ge hjy))).mp
            (hk₀_min j (Finset.mem_filter.mpr ⟨hj, lt_of_not_ge hjy⟩))
          dsimp [t₀]; linarith
      · simp [hf0 j hj]
    · by_cases hj : j ∈ Iact
      · have hzj' : f j ⟨z, hzW⟩ + t₀ * f j y = 0 := by
          simpa using show f j (⟨z, hzW⟩ + t₀ • y) = 0 from hzj
        have hphi0 : φ (k₀, j) = 0 := by_contra fun hne ↦ hy_phi k₀ hk₀_act j hj hne (by
          simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [show f j ⟨z, hzW⟩ = -(t₀ * f j y) by linarith,
            show f k₀ ⟨z, hzW⟩ = -(t₀ * f k₀ y) by linarith]; ring)
        have hx_eq := DFunLike.congr_fun hphi0 ⟨x, hxW'.1⟩
        simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
          show f k₀ ⟨x, hxW'.1⟩ = 0 from hxW'.2, mul_zero, sub_zero, mul_eq_zero] at hx_eq
        exact hx_eq.resolve_left (hf_pos k₀ hk₀_act).ne'
      · exact DFunLike.congr_fun (hf0 j hj) ⟨x, hxW'.1⟩
  exact ⟨k₀, hk₀_nt, hface, finrank_inter_ker_rowDotReal hk₀_nt,
    linearIndependent_cons_of_exists_dot_ne_zero hB_li (hB_ker ▸ hk₀_nt)⟩

end OrderedConeAndFaces

section ChambersAndExtension

/-- The finite set of all deleted short `q`-relation vectors `deleteZero δ`. -/
noncomputable def shortHyperplanes (n q : ℕ) : Finset (Fin n → ℤ) :=
  ((finite_isBalanced_balancedMass_le (n + 1) q).toFinset).image deleteZero
/-- Definitional unfolding of `shortHyperplanes`. -/
theorem shortHyperplanes_def (n q : ℕ) :
    shortHyperplanes n q =
      ((finite_isBalanced_balancedMass_le (n + 1) q).toFinset).image deleteZero := by rfl
/-- Characterization of membership in `shortHyperplanes n q`. -/
@[simp, grind =] theorem mem_shortHyperplanes_iff {n q : ℕ} {v : Fin n → ℤ} :
    v ∈ shortHyperplanes n q ↔ balancedMass (restoreZero v) ≤ q := by
  simp only [shortHyperplanes, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun ⟨δ, ⟨hbal, hmass⟩, hdv⟩ ↦ by rwa [← hdv, hbal.restoreZero_deleteZero],
    fun hmass ↦ ⟨restoreZero v, ⟨isBalanced_restoreZero v, hmass⟩, deleteZero_restoreZero v⟩⟩

/-- `C` is a chamber of `W` at order `q` (`M-sec:flag`). -/
def IsFaceChamber {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (q : ℕ) (C : Set (Fin n → ℝ)) : Prop :=
  (∃ σ : (Fin n → ℤ) → ℤ, (∀ v, σ v = 1 ∨ σ v = -1) ∧
    C = {x ∈ orderedCone W | ∀ v ∈ shortHyperplanes n q,
      (∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0) → 0 ≤ (σ v : ℝ) * ∑ j, (v j : ℝ) * x j}) ∧
  ∃ p ∈ C,
    (∀ k : Fin n, (∃ y ∈ W, ∑ j, (orderBoundaryRow k j : ℝ) * y j ≠ 0) →
      0 < ∑ j, (orderBoundaryRow k j : ℝ) * p j) ∧
    (∀ v ∈ shortHyperplanes n q, (∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0) →
      ∑ j, (v j : ℝ) * p j ≠ 0)
/-- Definitional unfolding of `IsFaceChamber`. -/
theorem isFaceChamber_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (q : ℕ) (C : Set (Fin n → ℝ)) :
    IsFaceChamber W q C =
      ((∃ σ : (Fin n → ℤ) → ℤ, (∀ v, σ v = 1 ∨ σ v = -1) ∧
        C = {x ∈ orderedCone W | ∀ v ∈ shortHyperplanes n q,
          (∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0) → 0 ≤ (σ v : ℝ) * ∑ j, (v j : ℝ) * x j}) ∧
      ∃ p ∈ C,
        (∀ k : Fin n, (∃ y ∈ W, ∑ j, (orderBoundaryRow k j : ℝ) * y j ≠ 0) →
          0 < ∑ j, (orderBoundaryRow k j : ℝ) * p j) ∧
        (∀ v ∈ shortHyperplanes n q, (∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0) →
          ∑ j, (v j : ℝ) * p j ≠ 0)) := by rfl
/-- Characterization of `IsFaceChamber`. -/
theorem isFaceChamber_iff {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (q : ℕ) (C : Set (Fin n → ℝ)) :
    IsFaceChamber W q C ↔
      (∃ σ : (Fin n → ℤ) → ℤ, (∀ v, σ v = 1 ∨ σ v = -1) ∧
        C = {x ∈ orderedCone W | ∀ v ∈ shortHyperplanes n q,
          (∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0) → 0 ≤ (σ v : ℝ) * ∑ j, (v j : ℝ) * x j}) ∧
      ∃ p ∈ C,
        (∀ k : Fin n, (∃ y ∈ W, ∑ j, (orderBoundaryRow k j : ℝ) * y j ≠ 0) →
          0 < ∑ j, (orderBoundaryRow k j : ℝ) * p j) ∧
        (∀ v ∈ shortHyperplanes n q, (∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0) →
          ∑ j, (v j : ℝ) * p j ≠ 0) := by exact Iff.rfl
/-- Every chamber of `W` is contained in `orderedCone W`. -/
theorem IsFaceChamber.subset_orderedCone {n q : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {C : Set (Fin n → ℝ)} (hC : IsFaceChamber W q C) : C ⊆ orderedCone W := by
  obtain ⟨⟨_, _, rfl⟩, _⟩ := hC; exact fun _ hx ↦ hx.1
/-- Every chamber contains `0`. -/
theorem IsFaceChamber.zero_mem {n q : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)}
    (hC : IsFaceChamber W q C) : (0 : Fin n → ℝ) ∈ C := by
  obtain ⟨⟨_, _, rfl⟩, _⟩ := hC; exact ⟨zero_mem_orderedCone W, fun _ _ _ ↦ by simp⟩
/-- Every chamber is closed under addition. -/
theorem IsFaceChamber.add_mem {n q : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)}
    (hC : IsFaceChamber W q C) {x y : Fin n → ℝ} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := by
  obtain ⟨⟨_, _, rfl⟩, _⟩ := hC
  exact ⟨orderedCone_add_mem hx.1 hy.1, fun v hv hnv ↦ by
    simpa [mul_add, Finset.sum_add_distrib] using add_nonneg (hx.2 v hv hnv) (hy.2 v hv hnv)⟩
/-- Every chamber is closed under nonnegative scalar multiplication. -/
theorem IsFaceChamber.smul_mem {n q : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)}
    (hC : IsFaceChamber W q C) {c : ℝ} (hc : 0 ≤ c) {x : Fin n → ℝ} (hx : x ∈ C) :
    c • x ∈ C := by
  obtain ⟨⟨_, _, rfl⟩, _⟩ := hC
  refine ⟨orderedCone_smul_mem hc hx.1, fun v hv hnv ↦ ?_⟩
  rw [← rowDotReal_apply, map_smul, smul_eq_mul, mul_left_comm, rowDotReal_apply]
  exact mul_nonneg hc (hx.2 v hv hnv)
/-- Every chamber is closed under finite sums. -/
theorem IsFaceChamber.sum_mem {n q : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)}
    (hC : IsFaceChamber W q C) {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ)}
    (hf : ∀ i ∈ s, f i ∈ C) : ∑ i ∈ s, f i ∈ C :=
  Finset.sum_induction f (· ∈ C) (fun _ _ ha hb ↦ hC.add_mem ha hb) hC.zero_mem hf

private lemma sign_mul_nonneg_of_iff {s : ℤ} (hs : s = 1 ∨ s = -1) {a b : ℝ}
    (ha : 0 ≤ (s : ℝ) * a) (hane : a ≠ 0) (hiff : 0 < b ↔ 0 < a) : 0 ≤ (s : ℝ) * b := by
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul] at ha ⊢; exact (hiff.mpr (lt_of_le_of_ne ha hane.symm)).le
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_nonneg] at ha ⊢
    exact le_of_not_gt fun hb ↦ not_lt.mpr ha (hiff.mp hb)
private lemma ite_sign_eq_of_iff {s : ℤ} (hs : s = 1 ∨ s = -1) {a b : ℝ}
    (ha : 0 ≤ (s : ℝ) * a) (hane : a ≠ 0) (hiff : 0 < b ↔ 0 < a) :
    (if 0 < b then (1 : ℤ) else -1) = s := by
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul] at ha
    exact ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr (lt_of_le_of_ne ha hane.symm)) h
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_nonneg] at ha
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) (not_lt.mpr ha)
private lemma exists_pos_smul_add_preserving {n : ℕ} (p w : Fin n → ℝ) (S : Finset (Fin n → ℤ))
    (hnz : ∀ u ∈ S, rowDotReal u p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ S,
      (0 < rowDotReal u (p + ε • w) ↔ 0 < rowDotReal u p) ∧ rowDotReal u (p + ε • w) ≠ 0 := by
  classical
  let gaps : Finset ℝ := insert 1 (S.image fun u ↦ |rowDotReal u p| / (|rowDotReal u w| + 1))
  let ε : ℝ := gaps.inf' ⟨1, Finset.mem_insert_self 1 _⟩ id / 2
  have hε : 0 < ε := div_pos ((Finset.lt_inf'_iff _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hm
    · exact zero_lt_one
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      exact div_pos (abs_pos.mpr (hnz u hu)) (by positivity)) two_pos
  refine ⟨ε, hε, fun u hu ↦ ?_⟩
  have hlt : ε * (|rowDotReal u w| + 1) < |rowDotReal u p| := (lt_div_iff₀ (by positivity)).mp
    (by have hr : 2 * ε ≤ |rowDotReal u p| / (|rowDotReal u w| + 1) :=
      (mul_div_cancel₀ _ two_ne_zero).trans_le (Finset.inf'_le id (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨u, hu, rfl⟩) : _ ∈ gaps)); linarith)
  rw [rowDotReal_add_smul]; have h1 := le_abs_self (rowDotReal u w)
  have h2 := neg_le_abs (rowDotReal u w)
  rcases lt_or_gt_of_ne (hnz u hu) with hn | hp
  · rw [abs_of_neg hn] at hlt; have hs : rowDotReal u p + ε * rowDotReal u w < 0 := by nlinarith
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, hs.ne⟩
  · rw [abs_of_pos hp] at hlt; have hs : 0 < rowDotReal u p + ε * rowDotReal u w := by nlinarith
    exact ⟨⟨fun _ ↦ hp, fun _ ↦ hs⟩, hs.ne'⟩

/-- Any chamber of `W` contains a point outside any subspace `W'` not containing `W`. -/
theorem IsFaceChamber.exists_not_mem {n q : ℕ} {W W' : Submodule ℝ (Fin n → ℝ)}
    {C : Set (Fin n → ℝ)} (hC : IsFaceChamber W q C) (hnot : ¬ W ≤ W') :
    ∃ v₀ ∈ C, v₀ ∉ W' := by
  classical
  obtain ⟨⟨σ, hσ, rfl⟩, p, hpC, hp_ord, hp_hyp⟩ := hC
  by_cases hpW' : p ∉ W'
  · exact ⟨p, hpC, hpW'⟩
  · obtain ⟨w, hwW, hwW'⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    let Spos := (Finset.univ.filter fun k : Fin n ↦
      ∃ y ∈ W, rowDotReal (orderBoundaryRow k) y ≠ 0).image orderBoundaryRow
    let Snz := (shortHyperplanes n q).filter fun v ↦ ∃ y ∈ W, rowDotReal v y ≠ 0
    obtain ⟨ε, hε, hε_nz⟩ := exists_pos_smul_add_preserving p w (Spos ∪ Snz) fun u hu ↦ by
      rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
        exact (hp_ord k (Finset.mem_filter.mp hk).2).ne'
      · exact hp_hyp u (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2
    refine ⟨p + ε • w, ⟨⟨W.add_mem (mem_orderedCone_iff.mp hpC.1).1 (W.smul_mem ε hwW),
        fun k ↦ ?_⟩, fun v hv hnv ↦ ?_⟩, fun hmem ↦ ?_⟩
    · by_cases hk : ∃ y ∈ W, rowDotReal (orderBoundaryRow k) y ≠ 0
      · exact ((hε_nz _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩))).1.mpr (hp_ord k hk)).le
      · push Not at hk; change 0 ≤ rowDotReal (orderBoundaryRow k) (p + ε • w)
        rw [rowDotReal_add_smul, hk p (mem_orderedCone_iff.mp hpC.1).1, hk w hwW]; simp
    · exact sign_mul_nonneg_of_iff (hσ v) (hpC.2 v hv hnv) (hp_hyp v hv hnv)
        (hε_nz v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hnv⟩))).1
    · have hsm := W'.smul_mem ε⁻¹ (by simpa using W'.sub_mem hmem (not_not.mp hpW'))
      rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at hsm; exact hwW' hsm

/-- On a 1-dimensional subspace `W` with `HasOrderedRelint W`, `orderedCone W` is itself a
chamber at any order `q`. -/
theorem isFaceChamber_orderedCone_of_finrank_eq_one {n q : ℕ}
    {W : Submodule ℝ (Fin n → ℝ)} (hrel : HasOrderedRelint W) (hdim : Module.finrank ℝ W = 1) :
    IsFaceChamber W q (orderedCone W) := by
  classical
  obtain ⟨z, hz_cone, hz_rel⟩ := hrel; have hzW : z ∈ W := (mem_orderedCone_iff.mp hz_cone).1
  have hz_ne : (⟨z, hzW⟩ : W) ≠ 0 := fun hz0 ↦ by
    have hz_eq0 : z = 0 := congrArg Subtype.val hz0
    have hbot : W = ⊥ := eq_bot_iff.mpr fun x hxW ↦ eq_zero_of_forall_orderBoundaryRow_zero
      fun k ↦ hz_rel k (by simp [hz_eq0]) x hxW
    rw [hbot, finrank_bot] at hdim; omega
  have hspan : ∀ x ∈ W, ∃ a : ℝ, x = a • z := fun x hxW ↦ by
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨z, hzW⟩ : W) hz_ne).mp hdim ⟨x, hxW⟩
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  let σ : (Fin n → ℤ) → ℤ := fun v ↦ if 0 < rowDotReal v z then 1 else -1
  have hv_nz : ∀ v : Fin n → ℤ, (∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0) →
      ∑ j, (v j : ℝ) * z j ≠ 0 := fun v ⟨y, hyW, hyv⟩ hvz ↦ by
    obtain ⟨a, rfl⟩ := hspan y hyW
    rw [← rowDotReal_apply, map_smul, smul_eq_mul, rowDotReal_apply, hvz, mul_zero] at hyv
    exact hyv rfl
  refine ⟨⟨σ, fun v ↦ by dsimp [σ]; split_ifs <;> simp, ?_⟩, z, hz_cone, fun k ⟨y, hyW, hyk⟩ ↦
    lt_of_le_of_ne ((mem_orderedCone_iff.mp hz_cone).2 k) fun h0 ↦ hyk (hz_rel k h0.symm y hyW),
    fun v _ hnv ↦ hv_nz v hnv⟩
  ext x; refine ⟨fun hx ↦ ⟨hx, fun v _ hnv ↦ ?_⟩, fun hx ↦ hx.1⟩
  obtain ⟨a, hx_eq⟩ := hspan x (mem_orderedCone_iff.mp hx).1
  have ha_nn : 0 ≤ a := by_contra fun ha_lt ↦ by
    obtain ⟨k, hk⟩ : ∃ k : Fin n, rowDotReal (orderBoundaryRow k) z ≠ 0 := by_contra fun h0 ↦
      hz_ne (Subtype.ext (eq_zero_of_forall_orderBoundaryRow_zero fun k ↦
        not_ne_iff.mp (not_exists.mp h0 k)))
    have hzk : 0 < rowDotReal (orderBoundaryRow k) z :=
      lt_of_le_of_ne ((mem_orderedCone_iff.mp hz_cone).2 k) hk.symm
    have hxk : 0 ≤ rowDotReal (orderBoundaryRow k) x := (mem_orderedCone_iff.mp hx).2 k
    rw [hx_eq, map_smul, smul_eq_mul] at hxk; nlinarith [not_le.mp ha_lt]
  change 0 ≤ (σ v : ℝ) * rowDotReal v x
  rw [show rowDotReal v x = a * rowDotReal v z from by rw [hx_eq, map_smul, smul_eq_mul],
    show (σ v : ℝ) * (a * rowDotReal v z) = a * ((σ v : ℝ) * rowDotReal v z) by ring]
  refine mul_nonneg ha_nn ?_; have hvz := hv_nz v hnv; dsimp [σ]; split_ifs with hpos
  · simpa using hpos.le
  · rw [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_nonneg]
    exact (lt_of_le_of_ne (not_lt.mp hpos) hvz).le

/-- **General chamber extension**: for `W' ≤ W` with `HasOrderedRelint W`, any chamber `CF` of
`W'` extends to a chamber `C` of `W` satisfying `C ∩ W' = CF`. -/
theorem chamber_extension_of_le {n q : ℕ} {W W' : Submodule ℝ (Fin n → ℝ)}
    (hW' : W' ≤ W) (hrel : HasOrderedRelint W) {CF : Set (Fin n → ℝ)}
    (hCF : IsFaceChamber W' q CF) :
    ∃ C : Set (Fin n → ℝ), IsFaceChamber W q C ∧ C ∩ (W' : Set (Fin n → ℝ)) = CF := by
  classical
  obtain ⟨y₀, hy₀_cone, hy₀_rel⟩ := hrel
  have hy₀W : y₀ ∈ W := (mem_orderedCone_iff.mp hy₀_cone).1
  let hypAct := (shortHyperplanes n q).filter fun v ↦ ∃ y ∈ W, rowDotReal v y ≠ 0
  let ordAct := Finset.univ.filter fun k : Fin n ↦ ∃ y ∈ W, rowDotReal (orderBoundaryRow k) y ≠ 0
  let fHyp : (Fin n → ℤ) → W →ₗ[ℝ] ℝ := fun v ↦ (rowDotReal v).comp W.subtype
  obtain ⟨w₀, hw₀⟩ := exists_forall_linearMap_ne_zero (hypAct.image fHyp) fun g hg ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg; intro h0
    obtain ⟨x, hxW, hxv⟩ := (Finset.mem_filter.mp hv).2; exact hxv (DFunLike.congr_fun h0 ⟨x, hxW⟩)
  let Sy₀ := ordAct.image orderBoundaryRow ∪ hypAct.filter fun v ↦ rowDotReal v y₀ ≠ 0
  obtain ⟨t, ht_pos, ht_nz⟩ := exists_pos_smul_add_preserving y₀ w₀.1 Sy₀ fun u hu ↦ by
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1; intro heq
      obtain ⟨x, hxW, hxk⟩ := (Finset.mem_filter.mp hk).2; exact hxk (hy₀_rel k heq x hxW)
    · exact (Finset.mem_filter.mp h2).2
  let y : Fin n → ℝ := y₀ + t • w₀.1; have hyW : y ∈ W := W.add_mem hy₀W (W.smul_mem t w₀.2)
  have hy_ord_pos : ∀ k : Fin n, (∃ x ∈ W, rowDotReal (orderBoundaryRow k) x ≠ 0) →
      0 < rowDotReal (orderBoundaryRow k) y := fun k hk ↦ by
    refine (ht_nz _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩))).1.mpr
      (lt_of_le_of_ne ((mem_orderedCone_iff.mp hy₀_cone).2 k) fun h0 ↦ ?_)
    obtain ⟨x, hxW, hxk⟩ := hk; exact hxk (hy₀_rel k h0.symm x hxW)
  have hy_ord : ∀ k : Fin n, 0 ≤ rowDotReal (orderBoundaryRow k) y := fun k ↦ by
    by_cases hk : ∃ x ∈ W, rowDotReal (orderBoundaryRow k) x ≠ 0
    · exact (hy_ord_pos k hk).le
    · push Not at hk; rw [rowDotReal_add_smul, hk y₀ hy₀W, hk w₀.1 w₀.2, mul_zero, add_zero]
  have hy_hyp : ∀ v ∈ hypAct, rowDotReal v y ≠ 0 := fun v hv ↦ by
    by_cases hy0 : rowDotReal v y₀ = 0
    · rw [rowDotReal_add_smul, hy0, zero_add]
      exact mul_ne_zero ht_pos.ne' (hw₀ (fHyp v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
    · exact (ht_nz v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hy0⟩))).2
  obtain ⟨⟨σF, hσF, rfl⟩, p, hpCF, _, hpF_hyp⟩ := hCF
  have hpW' : p ∈ W' := (mem_orderedCone_iff.mp hpCF.1).1
  let hypF := (shortHyperplanes n q).filter fun v ↦ ∃ x ∈ W', rowDotReal v x ≠ 0
  obtain ⟨ε, hε_pos, hε_nz⟩ := exists_pos_smul_add_preserving p y hypF fun v hv ↦
    hpF_hyp v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
  let p' : Fin n → ℝ := p + ε • y
  let σ : (Fin n → ℤ) → ℤ := fun v ↦ if 0 < rowDotReal v p' then 1 else -1
  let C : Set (Fin n → ℝ) := {x ∈ orderedCone W | ∀ v ∈ shortHyperplanes n q,
    (∃ z ∈ W, ∑ j, (v j : ℝ) * z j ≠ 0) → 0 ≤ (σ v : ℝ) * ∑ j, (v j : ℝ) * x j}
  have hp'_hyp : ∀ v ∈ shortHyperplanes n q, (∃ z ∈ W, ∑ j, (v j : ℝ) * z j ≠ 0) →
      ∑ j, (v j : ℝ) * p' j ≠ 0 := fun v hv hnv ↦ by
    by_cases hvF : v ∈ hypF
    · exact (hε_nz v hvF).2
    · have hv0 : rowDotReal v p = 0 :=
        by_contra fun hne ↦ hvF (Finset.mem_filter.mpr ⟨hv, p, hpW', hne⟩)
      change rowDotReal v p' ≠ 0; rw [rowDotReal_add_smul, hv0, zero_add]
      exact mul_ne_zero hε_pos.ne' (hy_hyp v (Finset.mem_filter.mpr ⟨hv, hnv⟩))
  have hp'_ord : ∀ k : Fin n, (∃ z ∈ W, ∑ j, (orderBoundaryRow k j : ℝ) * z j ≠ 0) →
      0 < ∑ j, (orderBoundaryRow k j : ℝ) * p' j := fun k hk ↦ by
    change 0 < rowDotReal (orderBoundaryRow k) p'; rw [rowDotReal_add_smul, rowDotReal_apply]
    linarith [(mem_orderedCone_iff.mp hpCF.1).2 k, mul_pos hε_pos (hy_ord_pos k hk)]
  have hσ_eq : ∀ v ∈ hypF, σ v = σF v := fun v hv ↦
    ite_sign_eq_of_iff (hσF v) (hpCF.2 v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
      (hpF_hyp v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2) (hε_nz v hv).1
  refine ⟨C, ⟨⟨σ, fun v ↦ by dsimp [σ]; split_ifs <;> simp, rfl⟩, p', ⟨orderedCone_add_mem
    ⟨hW' hpW', (mem_orderedCone_iff.mp hpCF.1).2⟩ (orderedCone_smul_mem hε_pos.le ⟨hyW, hy_ord⟩),
    fun v hv hnv ↦ ?_⟩, hp'_ord, hp'_hyp⟩, ?_⟩
  · have hne := hp'_hyp v hv hnv; dsimp [σ]; split_ifs with hpos
    · simpa [rowDotReal_apply] using hpos.le
    · rw [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_nonneg, ← rowDotReal_apply]
      exact (lt_of_le_of_ne (not_lt.mp hpos) hne).le
  · ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, C, Set.mem_ofPred_eq, mem_orderedCone_iff]
    refine ⟨fun ⟨⟨⟨_, hx_ord⟩, hx_hyp⟩, hxW'⟩ ↦ ⟨⟨hxW', hx_ord⟩, fun v hv ⟨z, hzW', hzv⟩ ↦ ?_⟩,
      fun ⟨⟨hxW', hx_ord⟩, hx_hyp⟩ ↦ ⟨⟨⟨hW' hxW', hx_ord⟩, fun v hv _ ↦ ?_⟩, hxW'⟩⟩
    · rw [← hσ_eq v (Finset.mem_filter.mpr ⟨hv, z, hzW', hzv⟩)]
      exact hx_hyp v hv ⟨z, hW' hzW', hzv⟩
    · by_cases hvF : v ∈ hypF
      · rw [hσ_eq v hvF]; exact hx_hyp v hv (Finset.mem_filter.mp hvF).2
      · have hx0 : ∑ j, (v j : ℝ) * x j = 0 :=
          by_contra fun hne ↦ hvF (Finset.mem_filter.mpr ⟨hv, x, hxW', hne⟩)
        rw [hx0, mul_zero]

/-- **Chamber extension (`M-lem:chamber-extension`)**: given an ordering face `W` of `L`,
`k₀ : Fin n`, and a chamber `CF` of `W' := W ⊓ ker (rowDotReal (orderBoundaryRow k₀))`, there is
a chamber `C` of `W` such that `C ∩ W' = CF`. -/
theorem chamber_extension {n q : ℕ} {L W : Submodule ℝ (Fin n → ℝ)}
    (hW : IsOrderingFace L W) (k₀ : Fin n) {CF : Set (Fin n → ℝ)}
    (hCF : IsFaceChamber (W ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))) q CF) :
    ∃ C : Set (Fin n → ℝ), IsFaceChamber W q C ∧
      C ∩ ((W ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀)) : Submodule ℝ (Fin n → ℝ)) :
        Set (Fin n → ℝ)) = CF :=
  chamber_extension_of_le inf_le_left hW.hasOrderedRelint hCF

end ChambersAndExtension

section ExtremeRayHeight

private lemma ray_hit_step {n : ℕ} {W U : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)}
    {F : Finset (Fin n → ℤ)} (hU : U ≤ W) (hFC : C = {x ∈ W | ∀ h ∈ F, 0 ≤ rowDotReal h x})
    {a z : Fin n → ℝ} (haU : a ∈ U) (hzU : z ∈ U) (haF : ∀ h ∈ F, 0 ≤ rowDotReal h a)
    (hy : (F.filter fun h ↦ 0 < rowDotReal h z).Nonempty)
    (hact : ∀ h ∈ F, 0 < rowDotReal h z → 0 < rowDotReal h a) :
    ∃ h ∈ F, ∃ t : ℝ, 0 < rowDotReal h z ∧ 0 < t ∧ (a - t • z) ∈ C ∧ (a - t • z) ∈ U ∧
      rowDotReal h (a - t • z) = 0 ∧ (∃ x ∈ U, rowDotReal h x ≠ 0) := by
  obtain ⟨h₀, hh₀N, hmin⟩ := Finset.exists_min_image (F.filter fun h ↦ 0 < rowDotReal h z)
    (fun h ↦ rowDotReal h a / rowDotReal h z) hy
  have hh₀F := (Finset.mem_filter.mp hh₀N).1; have hh₀_pos := (Finset.mem_filter.mp hh₀N).2
  let t := rowDotReal h₀ a / rowDotReal h₀ z
  have ht : 0 < t := div_pos (hact h₀ hh₀F hh₀_pos) hh₀_pos
  refine ⟨h₀, hh₀F, t, hh₀_pos, ht, ?_,
    U.sub_mem haU (U.smul_mem t hzU), ?_, ⟨z, hzU, hh₀_pos.ne'⟩⟩
  · rw [hFC]; refine ⟨W.sub_mem (hU haU) (W.smul_mem t (hU hzU)), fun h hhF ↦ ?_⟩
    rw [rowDotReal_sub_smul]
    by_cases hpos : 0 < rowDotReal h z
    · have hmul := (le_div_iff₀ hpos).mp (hmin h (Finset.mem_filter.mpr ⟨hhF, hpos⟩)); linarith
    · nlinarith [haF h hhF, not_lt.mp hpos, ht]
  · rw [rowDotReal_sub_smul]; dsimp [t]; field_simp [hh₀_pos.ne']; ring

private lemma exists_active_hyperplane_step {n q : ℕ} {W W' U : Submodule ℝ (Fin n → ℝ)}
    {C : Set (Fin n → ℝ)} (hC : IsFaceChamber W q C) (hU : U ≤ W)
    (hdim : 2 ≤ Module.finrank ℝ U) {F : Finset (Fin n → ℤ)}
    (hFC : C = {x ∈ W | ∀ h ∈ F, 0 ≤ rowDotReal h x})
    (hF_pt : ∀ x ∈ W, (∀ h ∈ F, rowDotReal h x = 0) → x = 0)
    {v : Fin n → ℝ} (hvC : v ∈ C) (hvU : v ∈ U) (hvW' : v ∉ W') :
    ∃ h ∈ F, (∃ x ∈ U, rowDotReal h x ≠ 0) ∧
      ∃ v₁ ∈ C ∩ ((U ⊓ LinearMap.ker (rowDotReal h) : Submodule ℝ (Fin n → ℝ)) :
        Set (Fin n → ℝ)), v₁ ∉ W' := by
  by_cases hbd : ∃ h ∈ F, rowDotReal h v = 0 ∧ ∃ x ∈ U, rowDotReal h x ≠ 0
  · obtain ⟨h, hhF, hhv, hxU⟩ := hbd; exact ⟨h, hhF, hxU, v, ⟨hvC, hvU, hhv⟩, hvW'⟩
  · push Not at hbd
    have hvF : ∀ h ∈ F, 0 ≤ rowDotReal h v := fun h hhF ↦ (hFC ▸ hvC).2 h hhF
    have hv_pos : ∀ h ∈ F, (∃ x ∈ U, rowDotReal h x ≠ 0) → 0 < rowDotReal h v :=
      fun h hhF ⟨x, hxU, hne⟩ ↦ lt_of_le_of_ne (hvF h hhF) fun heq ↦ hne (hbd h hhF heq.symm x hxU)
    have hne_pos : ∀ x : U, x ≠ 0 → (∀ h ∈ F, 0 ≤ rowDotReal h x.1) →
        (F.filter fun h ↦ 0 < rowDotReal h x.1).Nonempty := fun x hx0 hnn ↦ by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hx0 (Subtype.ext (hF_pt x.1 (hU x.2) fun h hh ↦ le_antisymm (not_lt.mp fun hgt ↦
        Finset.notMem_empty h (hemp ▸ Finset.mem_filter.mpr ⟨hh, hgt⟩)) (hnn h hh)))
    have hv0 : (⟨v, hvU⟩ : U) ≠ 0 := fun h0 ↦
      hvW' (by rw [show v = 0 from congrArg Subtype.val h0]; exact W'.zero_mem)
    obtain ⟨y₀, hy₀_not⟩ := SetLike.exists_notMem_of_ne_top (ℝ ∙ (⟨v, hvU⟩ : U)) fun htop ↦ by
      have h1 := finrank_span_singleton (K := ℝ) hv0; rw [htop, finrank_top] at h1; omega
    let Nneg := F.filter fun h ↦ 0 < rowDotReal h (-y₀.1)
    let Npos := F.filter fun h ↦ 0 < rowDotReal h y₀.1
    by_cases hboth : Nneg.Nonempty ∧ Npos.Nonempty
    · obtain ⟨h₁, hh₁F, t₁, _, _, hv₁C, hv₁U, hh₁_ker, ha₁⟩ :=
        ray_hit_step hU hFC hvU (U.neg_mem y₀.2) hvF hboth.1
          fun h hhF hlt ↦ hv_pos h hhF ⟨y₀.1, y₀.2, by simpa using hlt.ne'⟩
      obtain ⟨h₂, hh₂F, t₂, _, _, hv₂C, hv₂U, hh₂_ker, ha₂⟩ :=
        ray_hit_step hU hFC hvU y₀.2 hvF hboth.2
          fun h hhF hlt ↦ hv_pos h hhF ⟨y₀.1, y₀.2, hlt.ne'⟩
      by_cases hv₁W' : v - t₁ • (-y₀.1) ∉ W'
      · exact ⟨h₁, hh₁F, ha₁, _, ⟨hv₁C, hv₁U, hh₁_ker⟩, hv₁W'⟩
      · refine ⟨h₂, hh₂F, ha₂, _, ⟨hv₂C, hv₂U, hh₂_ker⟩, fun hv₂_in ↦ hvW' ?_⟩
        have hmem := W'.smul_mem (t₁ + t₂)⁻¹ ((by ext j; simp; ring : (t₁ + t₂) • v =
          t₂ • (v - t₁ • (-y₀.1)) + t₁ • (v - t₂ • y₀.1)) ▸ W'.add_mem
          (W'.smul_mem t₂ (not_not.mp hv₁W')) (W'.smul_mem t₁ hv₂_in))
        rwa [smul_smul, inv_mul_cancel₀ (by linarith), one_smul] at hmem
    · obtain ⟨z₀, hz₀_not, hz₀_nn⟩ :
          ∃ z₀ : U, z₀ ∉ (ℝ ∙ (⟨v, hvU⟩ : U)) ∧ ∀ h ∈ F, 0 ≤ rowDotReal h z₀.1 := by
        by_cases hpos : Npos.Nonempty
        · exact ⟨y₀, hy₀_not, fun h hhF ↦ by_contra fun hlt ↦
            hboth ⟨⟨h, Finset.mem_filter.mpr ⟨hhF, by simpa using not_le.mp hlt⟩⟩, hpos⟩⟩
        · exact ⟨-y₀, fun hm ↦ hy₀_not (by simpa using Submodule.neg_mem _ hm), fun h hhF ↦
            by_contra fun hlt ↦ hpos ⟨h, Finset.mem_filter.mpr ⟨hhF, by simpa using not_le.mp hlt⟩⟩⟩
      obtain ⟨h₁, hh₁F, t₁, _, ht₁_pos, hv₁C, hv₁U, hh₁_ker, ha₁⟩ :=
        ray_hit_step hU hFC hvU z₀.2 hvF (hne_pos z₀ (fun h0 ↦ hz₀_not (by simp [h0])) hz₀_nn)
          fun h hhF hlt ↦ hv_pos h hhF ⟨z₀.1, z₀.2, hlt.ne'⟩
      by_cases hv₁W' : v - t₁ • z₀.1 ∉ W'
      · exact ⟨h₁, hh₁F, ha₁, _, ⟨hv₁C, hv₁U, hh₁_ker⟩, hv₁W'⟩
      · have hz₀_out : z₀.1 ∉ W' := fun hzW' ↦ hvW' ((by ext j; simp :
          v = (v - t₁ • z₀.1) + t₁ • z₀.1) ▸ W'.add_mem (not_not.mp hv₁W') (W'.smul_mem t₁ hzW'))
        by_cases hz₀_bd : ∃ h ∈ F, rowDotReal h z₀.1 = 0 ∧ ∃ x ∈ U, rowDotReal h x ≠ 0
        · obtain ⟨h₀, hh₀F, hh₀z, hxU⟩ := hz₀_bd
          exact ⟨h₀, hh₀F, hxU, z₀.1, ⟨hFC ▸ ⟨hU z₀.2, hz₀_nn⟩, z₀.2, hh₀z⟩, hz₀_out⟩
        · push Not at hz₀_bd
          obtain ⟨h₂, hh₂F, t₂, _, _, hw₂C, hw₂U, hh₂_ker, ha₂⟩ :=
            ray_hit_step hU hFC z₀.2 hvU hz₀_nn (hne_pos ⟨v, hvU⟩ hv0 hvF)
              fun h hhF hlt ↦ lt_of_le_of_ne (hz₀_nn h hhF) fun heq ↦
                hlt.ne' (hz₀_bd h hhF heq.symm v hvU)
          refine ⟨h₂, hh₂F, ha₂, _, ⟨hw₂C, hw₂U, hh₂_ker⟩, fun hw₂_in ↦ hvW' ?_⟩
          have hc_ne0 : 1 - t₁ * t₂ ≠ 0 := fun h0 ↦ by
            have hneg : -(z₀.1 - t₂ • v) = t₁⁻¹ • (v - t₁ • z₀.1) := by
              ext j; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [ht₁_pos.ne']
              calc -((z₀.1 j - t₂ * v j) * t₁) = v j - z₀.1 j * t₁ - v j * (1 - t₁ * t₂) := by ring
                _ = v j - z₀.1 j * t₁ := by rw [h0, mul_zero, sub_zero]
            have hw₂0 := orderedCone_pointed (hC.subset_orderedCone hw₂C)
              (hneg ▸ orderedCone_smul_mem (inv_nonneg.mpr ht₁_pos.le) (hC.subset_orderedCone hv₁C))
            exact hz₀_not ((Subtype.ext (sub_eq_zero.mp hw₂0) : z₀ = t₂ • ⟨v, hvU⟩) ▸
              Submodule.smul_mem _ t₂ (Submodule.subset_span rfl))
          have h1 := W'.smul_mem (1 - t₁ * t₂)⁻¹ ((by ext j; simp; ring :
            (1 - t₁ * t₂) • v = t₁ • (z₀.1 - t₂ • v) + (v - t₁ • z₀.1)) ▸
            W'.add_mem (W'.smul_mem t₁ hw₂_in) (not_not.mp hv₁W'))
          rwa [smul_smul, inv_mul_cancel₀ hc_ne0, one_smul] at h1

private lemma ray_reduction_of_realKernelOfRows {n q : ℕ}
    {W W' : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)} (hC : IsFaceChamber W q C)
    {F : Finset (Fin n → ℤ)} (hFC : C = {x ∈ W | ∀ h ∈ F, 0 ≤ rowDotReal h x})
    (hF_mass : ∀ h ∈ F, balancedMass (restoreZero h) ≤ q)
    (hF_pt : ∀ x ∈ W, (∀ h ∈ F, rowDotReal h x = 0) → x = 0) :
    ∀ (m s : ℕ) (B : Fin s → (Fin n → ℤ)),
      LinearIndependent ℚ (fun i j ↦ (B i j : ℚ)) → realKernelOfRows B ≤ W →
      Module.finrank ℝ (realKernelOfRows B) = m + 1 →
      (∃ v ∈ C ∩ (realKernelOfRows B : Set (Fin n → ℝ)), v ∉ W') →
      ∃ (s' : ℕ) (B' : Fin s' → (Fin n → ℤ)),
        LinearIndependent ℚ (fun i j ↦ (B' i j : ℚ)) ∧ realKernelOfRows B' ≤ W ∧
        Module.finrank ℝ (realKernelOfRows B') = 1 ∧
        (∃ v' ∈ C ∩ (realKernelOfRows B' : Set (Fin n → ℝ)), v' ∉ W') ∧
        (∏ j : Fin s', (balancedMass (restoreZero (B' j)) : ℤ)) ≤
          (∏ j : Fin s, (balancedMass (restoreZero (B j)) : ℤ)) * (q : ℤ) ^ m := by
  intro m; induction m with
  | zero => intro s B hB hBW hdim hv; exact ⟨s, B, hB, hBW, hdim, hv, by simp⟩
  | succ m ih =>
    intro s B hB hBW hdim ⟨v, ⟨hvC, hvB⟩, hvW'⟩
    obtain ⟨h, hhF, hh_act, v₁, ⟨hv₁C, hv₁U⟩, hv₁W'⟩ :=
      exists_active_hyperplane_step hC hBW (by omega : 2 ≤ Module.finrank ℝ (realKernelOfRows B))
        hFC hF_pt hvC hvB hvW'
    have hker₁ : realKernelOfRows (Fin.cons h B) =
        realKernelOfRows B ⊓ LinearMap.ker (rowDotReal h) := realKernelOfRows_cons h B
    obtain ⟨s', B', hB', hB'W, hdim', hv', hprod'⟩ := ih (s + 1) (Fin.cons h B)
      (linearIndependent_cons_of_exists_dot_ne_zero hB hh_act) (hker₁ ▸ inf_le_left.trans hBW)
      (by rw [hker₁, finrank_inter_ker_rowDotReal hh_act, hdim]; omega)
      ⟨v₁, ⟨hv₁C, hker₁ ▸ hv₁U⟩, hv₁W'⟩
    refine ⟨s', B', hB', hB'W, hdim', hv', hprod'.trans ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [pow_succ', ← mul_assoc,
      mul_comm (∏ j : Fin s, (balancedMass (restoreZero (B j)) : ℤ)) (q : ℤ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr (hF_mass h hhF)) (Finset.prod_nonneg fun _ _ ↦ Int.natCast_nonneg _))
      (pow_nonneg (Int.natCast_nonneg q) m)

private lemma isFaceChamber_as_halfspaces {n q : ℕ} (hq : 1 ≤ q)
    {W : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)} (hC : IsFaceChamber W q C) :
    ∃ F : Finset (Fin n → ℤ), C = {x ∈ W | ∀ h ∈ F, 0 ≤ rowDotReal h x} ∧
      (∀ h ∈ F, balancedMass (restoreZero h) ≤ q) ∧
      (∀ x ∈ W, (∀ h ∈ F, rowDotReal h x = 0) → x = 0) := by
  classical
  obtain ⟨⟨σ, hσ, rfl⟩, _⟩ := hC
  refine ⟨Finset.univ.image orderBoundaryRow ∪
    ((shortHyperplanes n q).filter fun v ↦ ∃ y ∈ W, ∑ j, (v j : ℝ) * y j ≠ 0).image
      fun v ↦ σ v • v, ?_, fun h hh ↦ ?_, fun x _ hxF ↦ eq_zero_of_forall_orderBoundaryRow_zero
        fun i ↦ hxF _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))⟩
  · ext x; simp only [Set.mem_ofPred_eq, mem_orderedCone_iff, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨⟨hxW, hx_ord⟩, hx_hyp⟩ ↦ ⟨hxW, by
      rintro _ (⟨i, rfl⟩ | ⟨v, ⟨hv, hnv⟩, rfl⟩)
      · exact hx_ord i
      · rw [rowDotReal_zsmul]; exact hx_hyp v hv hnv⟩,
      fun ⟨hxW, hxF⟩ ↦ ⟨⟨hxW, fun i ↦ hxF _ (Or.inl ⟨i, rfl⟩)⟩, fun v hv hnv ↦ by
        have h := hxF (σ v • v) (Or.inr ⟨v, ⟨hv, hnv⟩, rfl⟩); rwa [rowDotReal_zsmul] at h⟩⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hh
    rcases hh with ⟨i, rfl⟩ | ⟨v, ⟨hv, _⟩, rfl⟩
    · rw [balancedMass_restoreZero_orderBoundaryRow i]; exact hq
    · rw [restoreZero_zsmul, (isBalanced_restoreZero v).balancedMass_zsmul]
      rcases hσ v with h1 | h1 <;> rw [h1] <;> simp [mem_shortHyperplanes_iff.mp hv]

/-- **Extreme-ray cofactor height lemma (`M-sec:flag`)**: given `1 ≤ n`, `1 ≤ q`, `W` cut out by
`k` `ℚ`-linearly independent rows `B`, a chamber `C` of `W`, and `v₀ ∈ C \ W'`, there is
`u : Fin n → ℤ` in `C \ W'` with positive height at most
`(∏ j, balancedMass (restoreZero (B j))) * q ^ (Module.finrank ℝ W - 1)`. -/
theorem exists_chamber_extreme_ray_outside {n k q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {B : Fin k → (Fin n → ℤ)} (hB_li : LinearIndependent ℚ (fun i j ↦ (B i j : ℚ)))
    {W W' : Submodule ℝ (Fin n → ℝ)} (hW : W = realKernelOfRows B)
    {C : Set (Fin n → ℝ)} (hC : IsFaceChamber W q C) {v₀ : Fin n → ℝ}
    (hv₀C : v₀ ∈ C) (hv₀W' : v₀ ∉ W') :
    ∃ u : Fin n → ℤ,
      (fun i ↦ (u i : ℝ)) ∈ C ∧ (fun i ↦ (u i : ℝ)) ∉ W' ∧
      0 < u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ∧
      u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤
        (∏ j : Fin k, (balancedMass (restoreZero (B j)) : ℤ)) *
          (q : ℤ) ^ (Module.finrank ℝ W - 1) := by
  classical
  obtain ⟨F, hFC, hF_mass, hF_pt⟩ := isFaceChamber_as_halfspaces hq hC
  have hv₀W : v₀ ∈ W := (mem_orderedCone_iff.mp (hC.subset_orderedCone hv₀C)).1
  have hW_pos : 0 < Module.finrank ℝ W := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨v₀, hv₀W⟩, fun h ↦ hv₀W' (by rw [show v₀ = 0 from congrArg Subtype.val h]; exact W'.zero_mem)⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hW_pos.ne'
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨s', B', hB'li, _, hdim', ⟨v', ⟨hv'C, hv'B⟩, hv'W'⟩, hprod⟩ :=
    ray_reduction_of_realKernelOfRows hC hFC hF_mass hF_pt m k B hB_li
      (hW ▸ le_rfl) (hW ▸ hm) ⟨v₀, ⟨hv₀C, hW ▸ hv₀W⟩, hv₀W'⟩
  have hs'_eq : s' = n₀ := by have hfr := finrank_realKernelOfRows hB'li; rw [hdim'] at hfr; omega
  subst s'
  let M : Matrix (Fin n₀) (Fin n₀.succ) ℤ := Matrix.of B'
  let c₀ : Fin n₀.succ → ℤ := cofactorVec M; let c₀R : Fin n₀.succ → ℝ := fun i ↦ (c₀ i : ℝ)
  have hc₀_mem : c₀R ∈ realKernelOfRows B' := mem_realKernelOfRows_iff.mpr fun i ↦ by
    simpa [M, c₀, c₀R] using congrArg (Int.cast (R := ℝ)) (row_dot_cofactorVec M i)
  have hc₀_ne : (⟨c₀R, hc₀_mem⟩ : realKernelOfRows B') ≠ 0 := fun h0 ↦
    cofactorVec_ne_zero (B := M) hB'li (funext fun j ↦
      Int.cast_eq_zero.mp (congrFun (congrArg Subtype.val h0) j))
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨c₀R, hc₀_mem⟩ : realKernelOfRows B')
    hc₀_ne).mp hdim' ⟨v', hv'B⟩
  have hv'_eq : v' = a • c₀R := (congrArg Subtype.val ha).symm
  have ha_ne : a ≠ 0 := fun ha0 ↦ hv'W' ((by rw [hv'_eq, ha0, zero_smul] : v' = 0) ▸ W'.zero_mem)
  let u : Fin n₀.succ → ℤ := if 0 < a then c₀ else -c₀
  have huR_eq : (fun i ↦ (u i : ℝ)) = |a|⁻¹ • v' := by
    ext i; dsimp [u]; have hvi : v' i = a * (c₀ i : ℝ) := by rw [hv'_eq]; rfl
    split_ifs with hpos
    · rw [hvi, abs_of_pos hpos, inv_mul_cancel_left₀ hpos.ne']
    · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha_ne
      rw [hvi, abs_of_neg hneg, Pi.neg_apply, Int.cast_neg]; field_simp [hneg.ne]
  have huC : (fun i ↦ (u i : ℝ)) ∈ C := huR_eq ▸ hC.smul_mem (inv_nonneg.mpr (abs_nonneg a)) hv'C
  have huW' : (fun i ↦ (u i : ℝ)) ∉ W' := fun hu_in ↦ hv'W'
    ((by rw [huR_eq, smul_smul, mul_inv_cancel₀ (abs_ne_zero.mpr ha_ne), one_smul] :
      v' = |a| • fun i ↦ (u i : ℝ)) ▸ W'.smul_mem |a| hu_in)
  have hu_last_pos : 0 < u (Fin.last n₀) := Int.cast_pos.mp
    (height_pos_of_mem_orderedCone_ne_zero hn (hC.subset_orderedCone huC)
      fun h0 ↦ huW' (h0 ▸ W'.zero_mem))
  have habs : u (Fin.last n₀) = |c₀ (Fin.last n₀)| := by
    dsimp [u] at hu_last_pos ⊢; split_ifs at hu_last_pos ⊢
    · exact (abs_of_pos hu_last_pos).symm
    · rw [Pi.neg_apply] at hu_last_pos ⊢; exact (abs_of_neg (by omega)).symm
  exact ⟨u, huC, huW', hu_last_pos, by
    change u (Fin.last n₀) ≤ _; rw [habs, hm]; exact (abs_cofactorVec_last_le M).trans hprod⟩

/-- **Primitive extreme-ray cofactor height lemma**: same conclusion as
`exists_chamber_extreme_ray_outside`, additionally ensuring `gcd` of entries of `u` is `1`. -/
theorem exists_primitive_chamber_extreme_ray_outside {n k q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {B : Fin k → (Fin n → ℤ)} (hB_li : LinearIndependent ℚ (fun i j ↦ (B i j : ℚ)))
    {W W' : Submodule ℝ (Fin n → ℝ)} (hW : W = realKernelOfRows B)
    {C : Set (Fin n → ℝ)} (hC : IsFaceChamber W q C) {v₀ : Fin n → ℝ}
    (hv₀C : v₀ ∈ C) (hv₀W' : v₀ ∉ W') :
    ∃ u : Fin n → ℤ,
      (Finset.univ.gcd fun i : Fin n ↦ (u i).natAbs) = 1 ∧
      (fun i ↦ (u i : ℝ)) ∈ C ∧ (fun i ↦ (u i : ℝ)) ∉ W' ∧
      0 < u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ∧
      u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤
        (∏ j : Fin k, (balancedMass (restoreZero (B j)) : ℤ)) *
          (q : ℤ) ^ (Module.finrank ℝ W - 1) := by
  obtain ⟨u₀, hu₀C, hu₀W', hu₀_pos, hu₀_le⟩ :=
    exists_chamber_extreme_ray_outside hn hq hB_li hW hC hv₀C hv₀W'
  let g : ℕ := Finset.univ.gcd fun i : Fin n ↦ (u₀ i).natAbs
  have hg_pos : 0 < g := Nat.pos_iff_ne_zero.mpr fun h0 ↦ by
    have h := (Finset.gcd_eq_zero_iff.mp h0) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      (Finset.mem_univ _)
    omega
  let u : Fin n → ℤ := fun i ↦ u₀ i / (g : ℤ)
  have hg_mul : ∀ i : Fin n, (g : ℤ) * u i = u₀ i := fun i ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  have huR_eq : (fun i ↦ (u i : ℝ)) = (g : ℝ)⁻¹ • fun i ↦ (u₀ i : ℝ) := by
    ext i; have h1 : (g : ℝ) * (u i : ℝ) = (u₀ i : ℝ) := by exact_mod_cast hg_mul i
    simp [smul_eq_mul, ← h1, (Nat.cast_ne_zero.mpr hg_pos.ne' : (g : ℝ) ≠ 0)]
  have hmul := hg_mul ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hgZ : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
  exact ⟨u, Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by
      simpa using Finset.dvd_gcd fun i _ ↦ by
        rw [show (u₀ i).natAbs = g * (u i).natAbs by
          rw [← hg_mul i, Int.natAbs_mul, Int.natAbs_natCast]]
        exact Nat.mul_dvd_mul_left _ (Finset.gcd_dvd (Finset.mem_univ i)))),
    huR_eq ▸ hC.smul_mem (inv_nonneg.mpr (Nat.cast_nonneg g)) hu₀C,
    fun hu_in ↦ hu₀W' ((by ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast
      (hg_mul i).symm : (fun i ↦ (u₀ i : ℝ)) = (g : ℝ) • fun i ↦ (u i : ℝ)) ▸
      W'.smul_mem (g : ℝ) hu_in),
    by nlinarith, by nlinarith⟩

end ExtremeRayHeight

section FlagModelBounds

private def HasKernelMassBound {n : ℕ} (H : ℤ) (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (B : Fin k → (Fin n → ℤ)),
    LinearIndependent ℚ (fun i j ↦ (B i j : ℚ)) ∧ W = realKernelOfRows B ∧
    (∏ j : Fin k, (balancedMass (restoreZero (B j)) : ℤ)) ≤ H

private lemma exists_ordering_flag {n : ℕ} {L : Submodule ℝ (Fin n → ℝ)} (H : ℤ) :
    ∀ (m : ℕ) (W_top : Submodule ℝ (Fin n → ℝ)),
      IsOrderingFace L W_top → Module.finrank ℝ W_top = m + 1 → HasKernelMassBound H W_top →
      ∃ W : Fin (m + 1) → Submodule ℝ (Fin n → ℝ), W (Fin.last m) = W_top ∧
        (∀ j : Fin (m + 1), IsOrderingFace L (W j) ∧ Module.finrank ℝ (W j) = j.val + 1 ∧
          HasKernelMassBound H (W j)) ∧ (∀ j : Fin m, W j.castSucc ≤ W j.succ) := by
  intro m; induction m with
  | zero =>
    intro W_top hW hdim hH; refine ⟨fun _ ↦ W_top, rfl, fun j ↦ ?_, fun j ↦ Fin.elim0 j⟩
    obtain rfl : j = 0 := Fin.ext (by omega); exact ⟨hW, hdim, hH⟩
  | succ m ih =>
    intro W_top hW hdim ⟨k, B, hB_li, hB_ker, hB_prod⟩
    obtain ⟨k₀, _, hW'_face, hW'_dim, hcons_li⟩ :=
      exists_ordering_facet hW (by omega : 2 ≤ Module.finrank ℝ W_top) hB_li hB_ker
    obtain ⟨Wsub, hsub_last, hsub_prop, hsub_le⟩ := ih
      (W_top ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))) hW'_face
      (by rw [hW'_dim, hdim]; omega)
      ⟨k + 1, Fin.cons (orderBoundaryRow k₀) B, hcons_li,
        by rw [realKernelOfRows_cons, hB_ker], by
        rw [Fin.prod_univ_succ]; simpa [balancedMass_restoreZero_orderBoundaryRow] using hB_prod⟩
    refine ⟨Fin.snoc Wsub W_top, Fin.snoc_last _ _,
      Fin.lastCases (by rw [Fin.snoc_last]; exact ⟨hW, hdim, ⟨k, B, hB_li, hB_ker, hB_prod⟩⟩)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact hsub_prop i),
      Fin.lastCases (by rw [Fin.snoc_castSucc, hsub_last,
        show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_last]; exact inf_le_left)
        fun i ↦ by
          rw [show i.castSucc.castSucc = (i.castSucc : Fin (m + 1)).castSucc from rfl,
            show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hsub_le i⟩

private lemma exists_flag_chambers {n q : ℕ} :
    ∀ (m : ℕ) (W : Fin (m + 1) → Submodule ℝ (Fin n → ℝ)),
      (∀ j, HasOrderedRelint (W j)) → Module.finrank ℝ (W 0) = 1 →
      (∀ j : Fin m, W j.castSucc ≤ W j.succ) →
      ∃ C : Fin (m + 1) → Set (Fin n → ℝ),
        (∀ j, IsFaceChamber (W j) q (C j)) ∧ (∀ j : Fin m, C j.castSucc ⊆ C j.succ) := by
  intro m; induction m with
  | zero =>
    intro W hrel hdim0 _; refine ⟨fun _ ↦ orderedCone (W 0), fun j ↦ ?_, fun j ↦ Fin.elim0 j⟩
    obtain rfl : j = 0 := Fin.ext (by omega)
    exact isFaceChamber_orderedCone_of_finrank_eq_one (hrel 0) hdim0
  | succ m ih =>
    intro W hrel hdim0 hle
    obtain ⟨Csub, hCsub, hCsub_le⟩ :=
      ih (fun j ↦ W j.castSucc) (fun j ↦ hrel j.castSucc) hdim0 fun j ↦ hle j.castSucc
    obtain ⟨Ctop, hCtop, hCinter⟩ := chamber_extension_of_le (by simpa using hle (Fin.last m))
      (hrel (Fin.last (m + 1))) (hCsub (Fin.last m))
    refine ⟨Fin.snoc Csub Ctop,
      Fin.lastCases (by rw [Fin.snoc_last]; exact hCtop)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact hCsub i),
      Fin.lastCases (by rw [Fin.snoc_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from rfl,
        Fin.snoc_last, ← hCinter]; exact Set.inter_subset_left) fun i ↦ by
        rw [show i.castSucc.castSucc = (i.castSucc : Fin (m + 1)).castSucc from rfl,
          show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hCsub_le i⟩

private lemma span_flag_rays_eq_top {n : ℕ} :
    ∀ (m : ℕ) (W : Fin (m + 1) → Submodule ℝ (Fin n → ℝ)),
      (∀ j : Fin (m + 1), Module.finrank ℝ (W j) = j.val + 1) →
      (∀ j : Fin m, W j.castSucc ≤ W j.succ) → ∀ {u : Fin (m + 1) → (Fin n → ℝ)},
      (∀ j, u j ∈ W j) → (∀ j : Fin m, u j.succ ∉ W j.castSucc) → u 0 ≠ 0 →
      Submodule.span ℝ (Set.range u) = W (Fin.last m) := by
  intro m; induction m with
  | zero =>
    intro W hdim _ u hu_mem _ hu0
    have hr : Set.range u = {u 0} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨0, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ congrArg u (Fin.ext (by omega))⟩
    rw [hr]; exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hu_mem 0)))
      (by rw [finrank_span_singleton hu0]; exact (hdim 0).symm)
  | succ m ih =>
    intro W hdim hle u hu_mem hu_out hu0
    have hr : Set.range u =
        insert (u (Fin.last (m + 1))) (Set.range fun j : Fin (m + 1) ↦ u j.castSucc) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff]
      exact ⟨fun ⟨j, hj⟩ ↦ Fin.lastCases (fun h ↦ Or.inl h.symm)
          (fun i h ↦ Or.inr ⟨i, h⟩) j hj,
        fun h ↦ h.elim (fun hx ↦ ⟨Fin.last _, hx.symm⟩) fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩⟩
    rw [hr, Submodule.span_insert, ih (fun j ↦ W j.castSucc) (fun j ↦ hdim j.castSucc)
      (fun j ↦ hle j.castSucc) (fun j ↦ hu_mem j.castSucc) (fun j ↦ hu_out j.castSucc) hu0]
    have hsup : (ℝ ∙ u (Fin.last (m + 1))) ⊔ W (Fin.last m).castSucc ≤ W (Fin.last (m + 1)) :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hu_mem _))) (hle (Fin.last m))
    have hfr1 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (le_sup_right : W (Fin.last m).castSucc ≤
        (ℝ ∙ u (Fin.last (m + 1))) ⊔ W (Fin.last m).castSucc)
      fun heq ↦ hu_out (Fin.last m)
        (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    have hfr2 := Submodule.finrank_mono hsup
    have h1 := hdim (Fin.last m).castSucc; have h2 := hdim (Fin.last (m + 1))
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2
    exact Submodule.eq_of_le_of_finrank_eq hsup (by omega)

/-- **Flag bound (`M-thmD`, `M-thm:flag-model`, basis form)**: for `1 ≤ n`, `2 ≤ q`, strictly
increasing `T`, and a basis `δ` of `shortRelSubspace q T` from `zeroProfile q T`, there is a
primitive `q`-model `w` of `T` with
`alphabetDiam w ≤ (∏ j, balancedMass (δ j)) * ∑ j ∈ Finset.range (kernelDim q T), q ^ j`. -/
theorem flag_primitive_model_of_basis {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T)
    {δ : Fin (shortRelRank q T) → (Fin (n + 1) → ℤ)}
    (hδ_mem : ∀ j, δ j ∈ zeroProfile q T)
    (hδ_li : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ))) :
    ∃ w : Fin (n + 1) → ℤ,
      IsPrimitiveAlphabet w ∧ IsOrderModel q T w ∧
      alphabetDiam w ≤
        (∏ j : Fin (shortRelRank q T), balancedMass (δ j)) *
          ∑ j ∈ Finset.range (kernelDim q T), q ^ j := by
  let L := realKernel q T; let H : ℤ := (∏ j : Fin (shortRelRank q T), balancedMass (δ j) : ℕ)
  have hd_pos := one_le_kernelDim hn q hT
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kernelDim q T ≠ 0)
  obtain ⟨W, hW_last, hW_prop, hW_le⟩ := exists_ordering_flag (L := L) H m L
    (isOrderingFace_self_realKernel q hT) ((finrank_realKernel q T).trans hm)
    ⟨shortRelRank q T, fun j ↦ deleteZero (δ j), hδ_li,
      realKernel_eq_realKernelOfRows_of_basis hδ_mem hδ_li, by
      simp only [H, Nat.cast_prod]
      exact le_of_eq (Finset.prod_congr rfl fun j _ ↦ by rw [(hδ_mem j).1.restoreZero_deleteZero])⟩
  obtain ⟨C, hC_prop, hC_le⟩ := exists_flag_chambers (q := q) m W
    (fun j ↦ (hW_prop j).1.hasOrderedRelint) (hW_prop 0).2.1 hW_le
  have hC_top : ∀ j : Fin (m + 1), C j ⊆ C (Fin.last m) := fun j ↦ by
    have hmono : ∀ d (hjd : j.val + d ≤ m), C j ⊆ C ⟨j.val + d, by omega⟩ := fun d ↦ by
      induction d with
      | zero => intro _; exact Set.Subset.rfl
      | succ d ih => intro hjd; exact (ih (by omega)).trans (hC_le ⟨j.val + d, by omega⟩)
    exact (hmono (m - j.val) (by omega)).trans_eq (congrArg C (Fin.ext (by dsimp; omega)))
  have hray_ex : ∀ j : Fin (m + 1), ∃ u : Fin n → ℤ, (fun i ↦ (u i : ℝ)) ∈ C j ∧
      (∀ j' : Fin m, j = j'.succ → (fun i ↦ (u i : ℝ)) ∉ W j'.castSucc) ∧
      (j = 0 → (fun i ↦ (u i : ℝ)) ≠ 0) ∧ 0 < u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ∧
      u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤ H * (q : ℤ) ^ j.val := fun j ↦ by
    obtain ⟨k, B, hB_li, hB_ker, hB_prod⟩ := (hW_prop j).2.2
    have hnot : ¬ W j ≤ Fin.cases ⊥ (fun i : Fin m ↦ W i.castSucc) j := fun hle ↦ by
      have h1 := Submodule.finrank_mono hle
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rw [Fin.cases_zero, finrank_bot, (hW_prop 0).2.1] at h1; omega
      · rw [Fin.cases_succ, (hW_prop i.castSucc).2.1, (hW_prop i.succ).2.1] at h1
        simp only [Fin.val_castSucc, Fin.val_succ] at h1; omega
    obtain ⟨v₀, hv₀C, hv₀W'⟩ := (hC_prop j).exists_not_mem hnot
    obtain ⟨u, huC, huW', hu_pos, hu_le⟩ := exists_chamber_extreme_ray_outside hn
      (by omega : 1 ≤ q) hB_li hB_ker (hC_prop j) hv₀C hv₀W'
    refine ⟨u, huC, fun j' hj' ↦ by subst hj'; exact huW',
      fun hj0 h0 ↦ by subst hj0; exact huW' (h0 ▸ Submodule.zero_mem _), hu_pos, ?_⟩
    rw [(hW_prop j).2.1] at hu_le; simp only [Nat.add_sub_cancel] at hu_le
    exact hu_le.trans (mul_le_mul_of_nonneg_right hB_prod (pow_nonneg (Int.natCast_nonneg q) _))
  choose u huC hu_out hu0_ne _ hu_le using hray_ex
  let uR : Fin (m + 1) → (Fin n → ℝ) := fun j i ↦ (u j i : ℝ)
  have hspan_L : Submodule.span ℝ (Set.range uR) = L :=
    hW_last ▸ span_flag_rays_eq_top m W (fun j ↦ (hW_prop j).2.1) hW_le
      (fun j ↦ (mem_orderedCone_iff.mp ((hC_prop j).subset_orderedCone (huC j))).1)
      (fun j ↦ hu_out j.succ j rfl) (hu0_ne 0 rfl)
  let uSum : Fin n → ℤ := ∑ j : Fin (m + 1), u j
  let uSumR : Fin n → ℝ := fun i ↦ (uSum i : ℝ)
  have huSumR_eq : uSumR = ∑ j : Fin (m + 1), uR j := by ext i; simp [uSumR, uSum, uR]
  have huSum_C : uSumR ∈ C (Fin.last m) :=
    huSumR_eq ▸ (hC_prop (Fin.last m)).sum_mem Finset.univ fun j _ ↦ hC_top j (huC j)
  have hvanish : ∀ r : Fin n → ℤ, (∀ j : Fin (m + 1), 0 ≤ rowDotReal r (uR j)) →
      rowDotReal r uSumR = 0 → rowDotReal r (translateZero T) = 0 := fun r hr_nn hr_sum ↦ by
    have hsum0 : ∑ j : Fin (m + 1), rowDotReal r (uR j) = 0 := by
      rw [← map_sum, ← huSumR_eq, hr_sum]
    have hker : L ≤ LinearMap.ker (rowDotReal r) := by
      rw [← hspan_L, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hr_nn j).mp hsum0 j (Finset.mem_univ j)
    exact hker (translateZero_mem_realKernel q T)
  have huSum_ord : ∀ k : Fin n, 0 < ∑ i, (orderBoundaryRow k i : ℝ) * uSumR i := fun k ↦
    lt_of_le_of_ne ((mem_orderedCone_iff.mp
      ((hC_prop (Fin.last m)).subset_orderedCone huSum_C)).2 k) fun heq ↦
      (orderBoundaryRow_dot_translateZero_pos hT k).ne' (hvanish (orderBoundaryRow k) (fun j ↦
        (mem_orderedCone_iff.mp ((hC_prop (Fin.last m)).subset_orderedCone (hC_top j (huC j)))).2 k)
        heq.symm)
  let S₀ : Fin (n + 1) → ℤ := Fin.cons 0 uSum
  have hS₀_sm : StrictMono S₀ := by
    rcases n with _ | n₀
    · omega
    · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ Fin.cases (by
        have h0R := huSum_ord 0; rw [sum_orderBoundaryRow_zero_mul] at h0R
        exact Int.cast_pos.mp h0R) (fun j ↦ by
        have hjR := huSum_ord j.succ; rw [sum_orderBoundaryRow_succ_mul] at hjR
        rw [Fin.castSucc_succ j]; simp only [S₀, Fin.cons_succ]
        exact (Int.cast_lt (R := ℝ)).mp (by dsimp [uSumR] at hjR; linarith)) i
  have hS₀_model : IsOrderModel q T S₀ := by
    refine isOrderModel_iff_int.mpr ⟨hT, hS₀_sm, fun γ hbal hmass ↦ ?_⟩
    have huSum_L : uSumR ∈ L :=
      hW_last ▸ (mem_orderedCone_iff.mp ((hC_prop (Fin.last m)).subset_orderedCone huSum_C)).1
    have hdot_eq : (dotInt S₀ γ : ℝ) = ∑ i : Fin n, (deleteZero γ i : ℝ) * uSumR i := by
      have h0 : γ 0 = -∑ i : Fin n, γ i.succ := by
        have hs : γ 0 + ∑ i : Fin n, γ i.succ = 0 := by
          rw [← Fin.sum_univ_succ]; exact (isBalanced_iff γ).mp hbal
        omega
      rw [dotInt_def, Fin.sum_univ_succ, h0]; simp [S₀, uSumR, deleteZero_apply]
    refine ⟨fun hdotT ↦ ?_, fun hdotS ↦ by_contra fun hdotT ↦ ?_⟩
    · have h0 : ∑ i : Fin n, (deleteZero γ i : ℝ) * uSumR i = 0 := by
        exact_mod_cast (mem_realKernel_iff.mp huSum_L) _
          (deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdotT⟩)
      rw [← hdot_eq, Int.cast_eq_zero] at h0; exact h0
    · obtain ⟨⟨σ, hσ, hC_eq⟩, _⟩ := hC_prop (Fin.last m); rw [hW_last] at hC_eq
      have hvan := hvanish (σ (deleteZero γ) • deleteZero γ) (fun j ↦ by
        have hjC := hC_top j (huC j); rw [hC_eq] at hjC; rw [rowDotReal_zsmul]
        exact hjC.2 _ (by rw [mem_shortHyperplanes_iff, hbal.restoreZero_deleteZero]; exact hmass)
          ⟨translateZero T, translateZero_mem_realKernel q T,
            by rw [← hbal.dotReal_eq_sum_translateZero T]; exact hdotT⟩)
        (by rw [rowDotReal_zsmul, rowDotReal_apply, ← hdot_eq, hdotS, Int.cast_zero, mul_zero])
      rw [rowDotReal_zsmul, rowDotReal_apply, ← hbal.dotReal_eq_sum_translateZero T,
        mul_eq_zero] at hvan
      exact hdotT (hvan.resolve_left (by rcases hσ (deleteZero γ) with h1 | h1 <;> simp [h1]))
  have hS₀_diam : (alphabetDiam S₀ : ℤ) = uSum ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    rw [intCast_alphabetDiam_succ hS₀_sm.monotone,
      show Fin.last n = (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).succ from by
        ext; simp; omega]
    dsimp only [S₀]; rw [Fin.cons_succ, Fin.cons_zero, sub_zero]
  have hsum_le : uSum ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤
      H * ∑ j ∈ Finset.range (kernelDim q T), (q : ℤ) ^ j := by
    dsimp [uSum]; rw [Finset.sum_apply, Finset.mul_sum, hm, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun j _ ↦ hu_le j
  exact ⟨gcdReduce S₀, isPrimitiveAlphabet_gcdReduce (by omega) hS₀_sm (Nat.succ_pos n) rfl,
    isOrderModel_gcdReduce (by omega) hS₀_model, Int.ofNat_le.mp (((Int.ofNat_le.mpr
      (alphabetDiam_gcdReduce_le hS₀_sm.monotone)).trans_eq hS₀_diam).trans hsum_le |>.trans_eq
      (by push_cast [H]; rfl))⟩

/-- **Flag bound (`M-thmD`, `M-thm:flag-model`)**: for `1 ≤ n`, `2 ≤ q`, and strictly increasing
`T : Fin (n + 1) → ℝ`, there exists a primitive order-preserving `q`-model `w` of `T` of diameter
at most `q ^ (shortRelRank q T) * ∑ j ∈ Finset.range (kernelDim q T), q ^ j`. -/
theorem flag_primitive_model {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) :
    ∃ w : Fin (n + 1) → ℤ,
      IsPrimitiveAlphabet w ∧ IsOrderModel q T w ∧
      alphabetDiam w ≤ q ^ (shortRelRank q T) * ∑ j ∈ Finset.range (kernelDim q T), q ^ j := by
  obtain ⟨δ, hδ_mem, hδ_li, _⟩ := exists_zeroProfile_basis q T
  obtain ⟨w, hw_prim, hw_model, hdiam⟩ := flag_primitive_model_of_basis hn hq hT hδ_mem hδ_li
  exact ⟨w, hw_prim, hw_model, hdiam.trans (Nat.mul_le_mul_right _
    ((Finset.prod_le_prod fun j _ ↦ (hδ_mem j).2.1).trans_eq (by simp)))⟩

/-- **Rank-sensitive geometric sum bound (`M-eq:rank-sensitive-sum`)**: for `1 ≤ n`, `2 ≤ q`,
and strictly increasing `T : Fin (n + 1) → ℝ`, there is a primitive `q`-model `w` of `T` with
`alphabetDiam w ≤ ∑ j ∈ Finset.Ico (shortRelRank q T) n, q ^ j ≤ ∑ j ∈ Finset.range n, q ^ j`. -/
theorem flag_rank_sensitive_bound {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) :
    ∃ w : Fin (n + 1) → ℤ,
      IsPrimitiveAlphabet w ∧ IsOrderModel q T w ∧
      alphabetDiam w ≤ ∑ j ∈ Finset.Ico (shortRelRank q T) n, q ^ j ∧
      ∑ j ∈ Finset.Ico (shortRelRank q T) n, q ^ j ≤ ∑ j ∈ Finset.range n, q ^ j := by
  obtain ⟨w, hw_prim, hw_model, hdiam⟩ := flag_primitive_model hn hq hT
  have hlt := shortRelRank_lt hn q hT
  have hkdim : n - shortRelRank q T = kernelDim q T := by rw [kernelDim_def]
  have hsum_eq : q ^ (shortRelRank q T) * ∑ j ∈ Finset.range (kernelDim q T), q ^ j =
      ∑ j ∈ Finset.Ico (shortRelRank q T) n, q ^ j := by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range, hkdim]
    exact Finset.sum_congr rfl fun j _ ↦ (pow_add q _ _).symm
  exact ⟨w, hw_prim, hw_model, hsum_eq ▸ hdiam,
    Finset.sum_le_sum_of_subset fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2⟩

/-- **Universal geometric sum bound (`M-eq:rank-sensitive-sum`)**: for `2 ≤ m` and `2 ≤ q`,
`H_m(q) ≤ ∑ j ∈ Finset.range (m - 1), q ^ j`. -/
theorem universalModelDiam_le_geom_sum {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    universalModelDiam m q ≤ ∑ j ∈ Finset.range (m - 1), q ^ j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine universalModelDiam_le fun T hT ↦ ?_
  obtain ⟨w, _, hw_model, hdiam, hle⟩ := flag_rank_sensitive_bound (by omega : 1 ≤ n) hq hT
  simpa using (minModelDiam_le hw_model).trans (hdiam.trans hle)

end FlagModelBounds

end Papers.arxiv_2609_08915
