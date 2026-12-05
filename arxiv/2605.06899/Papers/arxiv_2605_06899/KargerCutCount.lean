module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, Camille Richer,
   "Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks",
   arXiv:2605.06899, https://arxiv.org/abs/2605.06899. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.WeightedCut.Contraction
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karger's Bound on `α`-Minimum Cuts (`arXiv:2605.06899`, Section 4.2, Lemma 4.3)

Unconditional proof under standard Lean axioms of Karger's lemma (`main.tex:405-407`): in any
undirected nonnegatively real-weighted graph on `n ≥ 2` vertices with positive global minimum cut
value `λ > 0`, and for every real `α ≥ 1`, the number of non-trivial ordered cuts `S ⊂ V`
(`S ≠ ∅`, `S ≠ V`) of weight at most `α · λ` (and hence also those of weight strictly less than
`α · λ`) is at most `n ^ (2 * α)`.

Reuses `Cslib.WeightedCut.cutWeight`, `Cslib.WeightedCut.IsNonTrivialCut`, and the contraction
indexing primitives `Cslib.WeightedCut.embedCompact`, `Cslib.WeightedCut.compactIdx`, and
`Cslib.WeightedCut.contractCut` from `CslibFrontier`.

The proof proceeds via deterministic contraction double-counting on `Fin n` coupled with weighted
AM-GM (`Real.geom_mean_le_arith_mean2_weighted`) to handle arbitrary real `α ≥ 1` without invoking
gamma-function asymptotics.

## Main definitions

* `IsRealWeightedGraph`: symmetric, nonnegative, zero-diagonal real edge weight matrix `W`.
* `realMinCut`: global minimum cut value `λ = min_{∅ ≠ S ⊂ V} cutWeight W S`.
* `alphaMinCuts`, `strictAlphaMinCuts`: finite sets of non-trivial cuts of weight `≤ α · λ`
  (resp. `< α · λ`).

## Main results

* `karger_alpha_min_cuts_bound`: `(alphaMinCuts W α).card ≤ n ^ (2 * α)`.
* `karger_strict_alpha_min_cuts_bound`: Lemma 4.3 (`main.tex:405-407`),
  `(strictAlphaMinCuts W α).card ≤ n ^ (2 * α)`.
-/

public section

namespace Papers.arxiv_2605_06899

open Cslib.WeightedCut

section RealWeightedGraph

variable {V : Type*}

/-- An undirected nonnegatively real-weighted simple graph on vertex set `V`: symmetric weights
`W u v = W v u ≥ 0` with zero diagonal `W u u = 0`. -/
def IsRealWeightedGraph (W : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ W u v) ∧ (∀ u v, W u v = W v u) ∧ (∀ u, W u u = 0)

/-- Characterization of `IsRealWeightedGraph`. -/
theorem isRealWeightedGraph_iff (W : V → V → ℝ) :
    IsRealWeightedGraph W ↔
      (∀ u v, 0 ≤ W u v) ∧ (∀ u v, W u v = W v u) ∧ (∀ u, W u u = 0) :=
  Iff.rfl

/-- The finite set of all non-trivial cuts of `V`. -/
noncomputable def nonTrivialCuts (V : Type*) [Fintype V] : Finset (Finset V) :=
  have : DecidablePred (IsNonTrivialCut (V := V)) := Classical.decPred _
  Finset.univ.filter IsNonTrivialCut

variable [Fintype V]

/-- Membership characterization for `nonTrivialCuts`. -/
theorem mem_nonTrivialCuts {C : Finset V} : C ∈ nonTrivialCuts V ↔ IsNonTrivialCut C := by
  classical
  simp [nonTrivialCuts]

/-- On `n ≥ 2` vertices, `nonTrivialCuts V` is nonempty. -/
theorem nonTrivialCuts_nonempty (hV : 2 ≤ Fintype.card V) : (nonTrivialCuts V).Nonempty := by
  obtain ⟨C, hC⟩ := exists_isNonTrivialCut (V := V) hV
  exact ⟨C, mem_nonTrivialCuts.mpr hC⟩

variable [DecidableEq V]

/-- Global minimum cut value of a real-weighted graph `W` on `V` (`0` if `|V| < 2`). -/
noncomputable def realMinCut (W : V → V → ℝ) : ℝ :=
  if h : (nonTrivialCuts V).Nonempty then
    (nonTrivialCuts V).inf' h (cutWeight W)
  else 0

/-- Every non-trivial cut has weight at least `realMinCut W`. -/
theorem realMinCut_le_cutWeight (W : V → V → ℝ) {C : Finset V} (hC : IsNonTrivialCut C) :
    realMinCut W ≤ cutWeight W C := by
  have hmem : C ∈ nonTrivialCuts V := mem_nonTrivialCuts.mpr hC
  have hne : (nonTrivialCuts V).Nonempty := ⟨C, hmem⟩
  simp only [realMinCut, hne, ↓reduceDIte]
  exact Finset.inf'_le (cutWeight W) hmem

/-- On `n ≥ 2` vertices, `realMinCut W` is achieved by some non-trivial cut. -/
theorem exists_realMinCut_achiever (hV : 2 ≤ Fintype.card V) (W : V → V → ℝ) :
    ∃ C : Finset V, IsNonTrivialCut C ∧ cutWeight W C = realMinCut W := by
  have hne := nonTrivialCuts_nonempty (V := V) hV
  simp only [realMinCut, hne, ↓reduceDIte]
  obtain ⟨C, hC, hEq⟩ := Finset.exists_mem_eq_inf' hne (cutWeight W)
  exact ⟨C, mem_nonTrivialCuts.mp hC, hEq.symm⟩

/-- `λ ≤ realMinCut W` iff every non-trivial cut has weight at least `λ` (for `n ≥ 2`). -/
theorem le_realMinCut_iff (hV : 2 ≤ Fintype.card V) (W : V → V → ℝ) (m : ℝ) :
    m ≤ realMinCut W ↔ ∀ C : Finset V, IsNonTrivialCut C → m ≤ cutWeight W C := by
  have hne := nonTrivialCuts_nonempty (V := V) hV
  simp only [realMinCut, hne, ↓reduceDIte, Finset.le_inf'_iff, mem_nonTrivialCuts]

/-- Non-trivial ordered cuts of weight at most `α · realMinCut W`. -/
noncomputable def alphaMinCuts (W : V → V → ℝ) (α : ℝ) : Finset (Finset V) :=
  have : DecidablePred (fun C : Finset V ↦ IsNonTrivialCut C ∧ cutWeight W C ≤ α * realMinCut W) :=
    Classical.decPred _
  Finset.univ.filter fun C : Finset V ↦ IsNonTrivialCut C ∧ cutWeight W C ≤ α * realMinCut W

/-- Membership characterization for `alphaMinCuts`. -/
theorem mem_alphaMinCuts {W : V → V → ℝ} {α : ℝ} {C : Finset V} :
    C ∈ alphaMinCuts W α ↔ IsNonTrivialCut C ∧ cutWeight W C ≤ α * realMinCut W := by
  classical
  simp [alphaMinCuts]

/-- Non-trivial ordered cuts of weight strictly less than `α · realMinCut W` (`main.tex:403`). -/
noncomputable def strictAlphaMinCuts (W : V → V → ℝ) (α : ℝ) : Finset (Finset V) :=
  have : DecidablePred (fun C : Finset V ↦ IsNonTrivialCut C ∧ cutWeight W C < α * realMinCut W) :=
    Classical.decPred _
  Finset.univ.filter fun C : Finset V ↦ IsNonTrivialCut C ∧ cutWeight W C < α * realMinCut W

/-- Membership characterization for `strictAlphaMinCuts`. -/
theorem mem_strictAlphaMinCuts {W : V → V → ℝ} {α : ℝ} {C : Finset V} :
    C ∈ strictAlphaMinCuts W α ↔ IsNonTrivialCut C ∧ cutWeight W C < α * realMinCut W := by
  classical
  simp [strictAlphaMinCuts]

/-- `strictAlphaMinCuts W α ⊆ alphaMinCuts W α`. -/
theorem strictAlphaMinCuts_subset_alphaMinCuts (W : V → V → ℝ) (α : ℝ) :
    strictAlphaMinCuts W α ⊆ alphaMinCuts W α := fun _ hC ↦
  let h := mem_strictAlphaMinCuts.mp hC
  mem_alphaMinCuts.mpr ⟨h.1, h.2.le⟩

end RealWeightedGraph

section RealContraction

/-- Real-weighted matrix after merging supervertex `v` into `u` (`u ≠ v`). -/
private def mergePairReal {k : ℕ} (W : Fin k → Fin k → ℝ) (u v : Fin k) (i j : Fin k) : ℝ :=
  if i = j ∨ i = v ∨ j = v then 0
  else if i = u then W u j + W v j
  else if j = u then W i u + W i v
  else W i j

/-- Swap-compacted `m × m` real-weighted matrix after contracting `(u, v)` on `Fin (m + 1)`. -/
private def contractMatrixReal {m : ℕ} (W : Fin (m + 1) → Fin (m + 1) → ℝ)
    (u v : Fin (m + 1)) (i j : Fin m) : ℝ :=
  mergePairReal W u v (embedCompact v i) (embedCompact v j)

private theorem isRealWeightedGraph_mergePairReal {k : ℕ} {W : Fin k → Fin k → ℝ}
    (hW : IsRealWeightedGraph W) (u v : Fin k) :
    IsRealWeightedGraph (mergePairReal W u v) := by
  rw [isRealWeightedGraph_iff] at hW ⊢
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ by simp [mergePairReal]⟩
  · unfold mergePairReal
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hW.1 _ _) (hW.1 _ _)
    · exact add_nonneg (hW.1 _ _) (hW.1 _ _)
    · exact hW.1 _ _
  · unfold mergePairReal
    by_cases h : i = j ∨ i = v ∨ j = v
    · have h' : j = i ∨ j = v ∨ i = v := by tauto
      simp [h, h']
    · push Not at h
      obtain ⟨hij, hiv, hjv⟩ := h
      have hji : j ≠ i := hij.symm
      simp only [hij, hji, hiv, hjv, false_or, ↓reduceIte]
      by_cases hiu : i = u
      · have hju : j ≠ u := fun h ↦ hij (hiu.trans h.symm)
        simp [hiu, hju, hW.2.1 u j, hW.2.1 v j]
      · by_cases hju : j = u <;> simp [hiu, hju, hW.2.1 i u, hW.2.1 i v, hW.2.1 i j]

private theorem isRealWeightedGraph_contractMatrixReal {m : ℕ}
    {W : Fin (m + 1) → Fin (m + 1) → ℝ} (hW : IsRealWeightedGraph W) (u v : Fin (m + 1)) :
    IsRealWeightedGraph (contractMatrixReal W u v) := by
  have hm := isRealWeightedGraph_mergePairReal hW u v
  rw [isRealWeightedGraph_iff] at hm ⊢
  exact ⟨fun i j ↦ hm.1 _ _, fun i j ↦ hm.2.1 _ _, fun i ↦ hm.2.2 _⟩

private theorem sum_embedCompact_real {m : ℕ} (v : Fin (m + 1)) (S : Finset (Fin (m + 1)))
    (f : Fin (m + 1) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ embedCompact v i ∈ S), f (embedCompact v i) =
      ∑ a ∈ S.erase v, f a :=
  Finset.sum_bij (fun i _ ↦ embedCompact v i)
    (fun i hi ↦ Finset.mem_erase.mpr ⟨embedCompact_ne v i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ hij ↦ embedCompact_injective v hij)
    (fun a ha ↦ ⟨compactIdx v a (Finset.mem_erase.mp ha).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [embedCompact_compactIdx]; exact (Finset.mem_erase.mp ha).2⟩,
      embedCompact_compactIdx v a _⟩)
    fun _ _ ↦ rfl

private theorem cutWeight_contractCut_real_of_mem {m : ℕ} {W : Fin (m + 1) → Fin (m + 1) → ℝ}
    {u v : Fin (m + 1)} (huv : u ≠ v) {C : Finset (Fin (m + 1))} (hu : u ∈ C) (hv : v ∈ C) :
    cutWeight (contractMatrixReal W u v) (contractCut v C) = cutWeight W C := by
  have hcompl_eq : Finset.univ \ contractCut v C =
      Finset.univ.filter (fun j : Fin m ↦ embedCompact v j ∈ Finset.univ \ C) := by
    ext j
    simp [contractCut]
  have houter : ∀ x ∈ C.erase v,
      ∑ j ∈ Finset.univ \ contractCut v C,
        mergePairReal W u v x (embedCompact v j) =
      ∑ y ∈ (Finset.univ \ C).erase v, mergePairReal W u v x y := fun x _ ↦ by
    rw [hcompl_eq]
    exact sum_embedCompact_real v (Finset.univ \ C) (mergePairReal W u v x)
  have hvc_compl : (Finset.univ \ C).erase v = Finset.univ \ C := by
    apply Finset.erase_eq_of_notMem
    simp [hv]
  unfold cutWeight contractMatrixReal
  calc ∑ i ∈ contractCut v C, ∑ j ∈ Finset.univ \ contractCut v C,
          mergePairReal W u v (embedCompact v i) (embedCompact v j)
      = ∑ x ∈ C.erase v, ∑ j ∈ Finset.univ \ contractCut v C,
          mergePairReal W u v x (embedCompact v j) :=
        sum_embedCompact_real v C fun x ↦
          ∑ j ∈ Finset.univ \ contractCut v C, mergePairReal W u v x (embedCompact v j)
    _ = ∑ x ∈ C.erase v, ∑ y ∈ Finset.univ \ C, mergePairReal W u v x y := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [houter x hx, hvc_compl]
    _ = (∑ y ∈ Finset.univ \ C, mergePairReal W u v u y) +
          ∑ x ∈ (C.erase v).erase u, ∑ y ∈ Finset.univ \ C, mergePairReal W u v x y := by
        have hu_mem : u ∈ C.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
    _ = (∑ y ∈ Finset.univ \ C, (W u y + W v y)) +
          ∑ x ∈ (C.erase v).erase u, ∑ y ∈ Finset.univ \ C, W x y := by
        congr 1
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
          have huy : u ≠ y := fun h ↦ hyC (h ▸ hu)
          have hvy : y ≠ v := fun h ↦ hyC (h ▸ hv)
          simp [mergePairReal, huy, huv, hvy]
        · refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
          have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
          have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hxC : x ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
          have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
          have hxy : x ≠ y := fun h ↦ hyC (h ▸ hxC)
          have hyu : y ≠ u := fun h ↦ hyC (h ▸ hu)
          have hyv : y ≠ v := fun h ↦ hyC (h ▸ hv)
          simp [mergePairReal, hxy, hxv, hyv, hxu, hyu]
    _ = (∑ y ∈ Finset.univ \ C, W u y) + (∑ y ∈ Finset.univ \ C, W v y) +
          ∑ x ∈ (C.erase v).erase u, ∑ y ∈ Finset.univ \ C, W x y := by
        rw [Finset.sum_add_distrib]
    _ = ∑ x ∈ C, ∑ y ∈ Finset.univ \ C, W x y := by
        have hu_mem : u ∈ C.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
        rw [← Finset.add_sum_erase (s := C) _ hv, ← Finset.add_sum_erase (s := C.erase v) _ hu_mem]
        ring

private theorem cutWeight_contractCut_real {m : ℕ} {W : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hW : IsRealWeightedGraph W) {u v : Fin (m + 1)} (huv : u ≠ v)
    {C : Finset (Fin (m + 1))} (hsame : u ∈ C ↔ v ∈ C) :
    cutWeight (contractMatrixReal W u v) (contractCut v C) = cutWeight W C := by
  by_cases hu : u ∈ C
  · exact cutWeight_contractCut_real_of_mem huv hu (hsame.mp hu)
  · have hv : v ∉ C := fun h ↦ hu (hsame.mpr h)
    have hcomp_cut : contractCut v (Finset.univ \ C) = Finset.univ \ contractCut v C := by
      ext i; simp [contractCut]
    have hW' := isRealWeightedGraph_contractMatrixReal hW u v
    rw [isRealWeightedGraph_iff] at hW hW'
    rw [← cutWeight_univ_sdiff_of_symm hW'.2.1 (contractCut v C), ← hcomp_cut,
      cutWeight_contractCut_real_of_mem huv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩),
      cutWeight_univ_sdiff_of_symm hW.2.1 C]

private theorem isNonTrivialCut_contractCut {m : ℕ} {u v : Fin (m + 1)} (huv : u ≠ v)
    {C : Finset (Fin (m + 1))} (hC : IsNonTrivialCut C) (hsame : u ∈ C ↔ v ∈ C) :
    IsNonTrivialCut (contractCut v C) := by
  refine ⟨?_, ?_⟩
  · by_cases hv : v ∈ C
    · exact ⟨compactIdx v u huv, by simp [contractCut, hsame.mpr hv]⟩
    · obtain ⟨x, hx⟩ := hC.1
      have hxv : x ≠ v := fun h ↦ hv (h ▸ hx)
      exact ⟨compactIdx v x hxv, by simp [contractCut, hx]⟩
  · intro huniv
    have hne : (Finset.univ \ C).Nonempty := (isNonTrivialCut_compl hC).1
    obtain ⟨y, hy⟩ := hne
    have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
    by_cases hyv : y = v
    · subst y
      have huC : u ∉ C := fun h ↦ hyC (hsame.mp h)
      have hmem : compactIdx v u huv ∈ contractCut v C := huniv ▸ Finset.mem_univ _
      simp only [contractCut, Finset.mem_filter, Finset.mem_univ, true_and,
        embedCompact_compactIdx] at hmem
      exact huC hmem
    · have hmem : compactIdx v y hyv ∈ contractCut v C := huniv ▸ Finset.mem_univ _
      simp only [contractCut, Finset.mem_filter, Finset.mem_univ, true_and,
        embedCompact_compactIdx] at hmem
      exact hyC hmem

private theorem contractCut_inj_on_same {m : ℕ} {u v : Fin (m + 1)} (huv : u ≠ v)
    {C₁ C₂ : Finset (Fin (m + 1))} (h₁ : u ∈ C₁ ↔ v ∈ C₁) (h₂ : u ∈ C₂ ↔ v ∈ C₂)
    (heq : contractCut v C₁ = contractCut v C₂) : C₁ = C₂ := by
  have hne : ∀ x : Fin (m + 1), x ≠ v → (x ∈ C₁ ↔ x ∈ C₂) := by
    intro x hxv
    have hmem : compactIdx v x hxv ∈ contractCut v C₁ ↔ compactIdx v x hxv ∈ contractCut v C₂ := by
      rw [heq]
    simpa [contractCut] using hmem
  ext x
  by_cases hxv : x = v
  · subst hxv
    exact h₁.symm.trans ((hne u huv).trans h₂)
  · exact hne x hxv

private theorem realMinCut_le_contractMatrixReal {m : ℕ} (hm : 2 ≤ m)
    {W : Fin (m + 1) → Fin (m + 1) → ℝ} (hW : IsRealWeightedGraph W)
    {u v : Fin (m + 1)} (huv : u ≠ v) :
    realMinCut W ≤ realMinCut (contractMatrixReal W u v) := by
  have hcard : 2 ≤ Fintype.card (Fin m) := by simp [hm]
  rw [le_realMinCut_iff hcard]
  intro D hD
  let C : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun x ↦
      if hx : x = v then compactIdx v u huv ∈ D else compactIdx v x hx ∈ D
  have hsame : u ∈ C ↔ v ∈ C := by
    simp [C, huv]
  have hcut_eq : contractCut v C = D := by
    ext i
    simp [contractCut, C, embedCompact_ne v i]
  have hC_nt : IsNonTrivialCut C := by
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hD.1
      refine ⟨embedCompact v i, ?_⟩
      simp [C, embedCompact_ne v i, hi]
    · intro huniv
      obtain ⟨j, hj⟩ := (isNonTrivialCut_compl hD).1
      have hjD : j ∉ D := (Finset.mem_sdiff.mp hj).2
      have hmem : embedCompact v j ∈ C := huniv ▸ Finset.mem_univ _
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, embedCompact_ne v j, ↓reduceDIte,
        compactIdx_embedCompact] at hmem
      exact hjD hmem
  rw [← hcut_eq, cutWeight_contractCut_real hW huv hsame]
  exact realMinCut_le_cutWeight W hC_nt

end RealContraction

section ArithmeticHelpers

/-- For every `t ≥ 2`, `2 ^ t - 2 ≤ t!`. -/
private theorem two_pow_sub_two_le_factorial : ∀ t : ℕ, 2 ≤ t → 2 ^ t - 2 ≤ Nat.factorial t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
      rw [Nat.factorial_succ, pow_succ]
      have h2le : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ k * 2 - 2 ≤ 2 * (2 ^ k - 2) + 2 := by omega
      have h3 : 2 ≤ (k - 1) * Nat.factorial k := by
        have hfac : 2 ≤ Nat.factorial k := by
          have : Nat.factorial 2 ≤ Nat.factorial k := Nat.factorial_le hk
          norm_num [Nat.factorial] at this
          exact this
        have hk1 : 1 ≤ k - 1 := by omega
        calc 2 = 1 * 2 := (one_mul 2).symm
          _ ≤ (k - 1) * Nat.factorial k := Nat.mul_le_mul hk1 hfac
      calc 2 ^ k * 2 - 2 ≤ 2 * (2 ^ k - 2) + 2 := h2
        _ ≤ 2 * Nat.factorial k + (k - 1) * Nat.factorial k := by omega
        _ = (k + 1) * Nat.factorial k := by
          rw [← add_mul]
          congr 1
          omega

/-- For every `n ≥ 2`, `2 ^ n - 2 ≤ n ^ (n - 1)`. -/
private theorem two_pow_sub_two_le_pow_pred : ∀ n : ℕ, 2 ≤ n → 2 ^ n - 2 ≤ n ^ (n - 1) := by
  intro n hn
  match n with
  | 2 => norm_num
  | 3 => norm_num
  | k + 4 =>
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub]
      have h2le : 2 ^ (k + 4) ≤ 3 ^ (k + 3) := by
        induction k with
        | zero => norm_num
        | succ m ih =>
            calc 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by ring
              _ ≤ 3 * 3 ^ (m + 3) := by omega
              _ = 3 ^ (m + 1 + 3) := by ring
      have h3le : 3 ^ (k + 3) ≤ (k + 4) ^ (k + 3) :=
        Nat.pow_le_pow_left (by omega) _
      omega

/-- Exact telescoping product `∏_{r ∈ Icc (t+1) n} (r - t) = (n - t)!` in `ℝ`. -/
private theorem prod_Icc_sub_eq_factorial (t n : ℕ) (htn : t ≤ n) :
    ∏ r ∈ Finset.Icc (t + 1) n, ((r : ℝ) - (t : ℝ)) = ((Nat.factorial (n - t) : ℕ) : ℝ) := by
  induction n, htn using Nat.le_induction with
  | base =>
      simp
  | succ k hk ih =>
      have hIcc : Finset.Icc (t + 1) (k + 1) = insert (k + 1) (Finset.Icc (t + 1) k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc (t + 1) k := by simp
      rw [hIcc, Finset.prod_insert hnotmem, ih]
      have hsub : k + 1 - t = (k - t) + 1 := by omega
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hcast : (k : ℝ) + 1 - (t : ℝ) = ((k - t : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hk]
        ring
      push_cast
      rw [hcast]

/-- Exact product `∏_{r ∈ Icc (t+1) n} r * t! = n!` in `ℝ`. -/
private theorem prod_Icc_mul_factorial (t n : ℕ) (htn : t ≤ n) :
    (∏ r ∈ Finset.Icc (t + 1) n, (r : ℝ)) * ((Nat.factorial t : ℕ) : ℝ) =
      ((Nat.factorial n : ℕ) : ℝ) := by
  induction n, htn using Nat.le_induction with
  | base =>
      simp
  | succ k hk ih =>
      have hIcc : Finset.Icc (t + 1) (k + 1) = insert (k + 1) (Finset.Icc (t + 1) k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc (t + 1) k := by simp
      rw [hIcc, Finset.prod_insert hnotmem, mul_assoc, ih, Nat.factorial_succ, Nat.cast_mul]

/-- Factorial ratio upper bound: `n! / (n - m)! ≤ n ^ m` for `m ≤ n`. -/
private theorem factorial_le_factorial_mul_pow (m n : ℕ) (hmn : m ≤ n) :
    ((Nat.factorial n : ℕ) : ℝ) ≤ ((Nat.factorial (n - m) : ℕ) : ℝ) * (n : ℝ) ^ m := by
  have hnat : Nat.factorial n ≤ Nat.factorial (n - m) * n ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
        have hkn : k ≤ n := by omega
        have hstep : Nat.factorial (n - k) = (n - k) * Nat.factorial (n - (k + 1)) := by
          have h1 : n - k = (n - (k + 1)) + 1 := by omega
          conv_lhs => rw [h1, Nat.factorial_succ]
          rw [← h1]
        have hle1 : n - k ≤ n := Nat.sub_le n k
        calc Nat.factorial n ≤ Nat.factorial (n - k) * n ^ k := ih hkn
          _ = (n - k) * Nat.factorial (n - (k + 1)) * n ^ k := by rw [hstep]
          _ ≤ n * Nat.factorial (n - (k + 1)) * n ^ k := by gcongr
          _ = Nat.factorial (n - (k + 1)) * n ^ (k + 1) := by rw [pow_succ]; ring
  exact_mod_cast hnat

/-- Real power of a finite product of nonnegative reals. -/
private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Real.mul_rpow ha0 (Finset.prod_nonneg hs0), ih hs0]

/-- Weighted AM-GM product estimate for real `x ≥ 2`, `t = ⌈x⌉`, `t ≤ n`:
`(t! : ℝ) / n ^ x ≤ ∏_{r ∈ Icc (t+1) n} ((r - x) / r)`. -/
private theorem factorial_div_rpow_le_prod {x : ℝ} {t n : ℕ}
    (hx_gt : ((t - 1 : ℕ) : ℝ) < x) (hx_le : x ≤ (t : ℝ)) (ht : 2 ≤ t) (htn : t ≤ n) :
    ((Nat.factorial t : ℕ) : ℝ) / (n : ℝ) ^ x ≤
      ∏ r ∈ Finset.Icc (t + 1) n, (((r : ℝ) - x) / (r : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set θ : ℝ := x - ((t - 1 : ℕ) : ℝ)
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    linarith
  have h1θ0 : 0 ≤ 1 - θ := by linarith
  have hw : (1 - θ) + θ = 1 := by ring
  have hpt : ∀ r ∈ Finset.Icc (t + 1) n,
      ((r : ℝ) - ((t - 1 : ℕ) : ℝ)) ^ (1 - θ) * ((r : ℝ) - (t : ℝ)) ^ θ ≤ (r : ℝ) - x := by
    intro r hr
    have hrt : t + 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hp1 : 0 ≤ (r : ℝ) - ((t - 1 : ℕ) : ℝ) := by
      have : t - 1 ≤ r := by omega
      have : ((t - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    have hp2 : 0 ≤ (r : ℝ) - (t : ℝ) := by
      have : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : t ≤ r)
      linarith
    have hgm := Real.geom_mean_le_arith_mean2_weighted h1θ0 hθ0 hp1 hp2 hw
    refine hgm.trans_eq ?_
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    simp only [θ]
    rw [hcast]
    ring
  have hprod_num :
      (∏ r ∈ Finset.Icc (t + 1) n, ((r : ℝ) - ((t - 1 : ℕ) : ℝ))) ^ (1 - θ) *
        (∏ r ∈ Finset.Icc (t + 1) n, ((r : ℝ) - (t : ℝ))) ^ θ ≤
      ∏ r ∈ Finset.Icc (t + 1) n, ((r : ℝ) - x) := by
    have hnonneg1 : ∀ r ∈ Finset.Icc (t + 1) n, 0 ≤ (r : ℝ) - ((t - 1 : ℕ) : ℝ) := by
      intro r hr
      have hrt : t + 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have : ((t - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : t - 1 ≤ r)
      linarith
    have hnonneg2 : ∀ r ∈ Finset.Icc (t + 1) n, 0 ≤ (r : ℝ) - (t : ℝ) := by
      intro r hr
      have hrt : t + 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : t ≤ r)
      linarith
    rw [finset_prod_rpow _ _ _ hnonneg1, finset_prod_rpow _ _ _ hnonneg2,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun r hr ↦ mul_nonneg (Real.rpow_nonneg (hnonneg1 r hr) _)
        (Real.rpow_nonneg (hnonneg2 r hr) _))
      hpt
  have hprod_t : ∏ r ∈ Finset.Icc (t + 1) n, ((r : ℝ) - (t : ℝ)) =
      ((Nat.factorial (n - t) : ℕ) : ℝ) := prod_Icc_sub_eq_factorial t n htn
  have hprod_t1 : ∏ r ∈ Finset.Icc (t + 1) n, ((r : ℝ) - ((t - 1 : ℕ) : ℝ)) =
      ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) := by
    have ht1n : t - 1 ≤ n := by omega
    have hfull := prod_Icc_sub_eq_factorial (t - 1) n ht1n
    have hIcc : Finset.Icc (t - 1 + 1) n = insert t (Finset.Icc (t + 1) n) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : t ∉ Finset.Icc (t + 1) n := by simp
    rw [hIcc, Finset.prod_insert hnotmem] at hfull
    have h1 : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      ring
    rw [h1, one_mul] at hfull
    exact hfull
  have hprod_den : ∏ r ∈ Finset.Icc (t + 1) n, (r : ℝ) =
      ((Nat.factorial n : ℕ) : ℝ) / ((Nat.factorial t : ℕ) : ℝ) := by
    have hft : (0 : ℝ) < ((Nat.factorial t : ℕ) : ℝ) := by positivity
    rw [eq_div_iff hft.ne']
    exact prod_Icc_mul_factorial t n htn
  have hden_pos : 0 < ∏ r ∈ Finset.Icc (t + 1) n, (r : ℝ) := by
    rw [hprod_den]
    positivity
  have hstep_fac : ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) =
      ((n - t + 1 : ℕ) : ℝ) * ((Nat.factorial (n - t) : ℕ) : ℝ) := by
    have h1 : n - (t - 1) = (n - t) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.cast_mul]
  have hfac_n_le : ((Nat.factorial n : ℕ) : ℝ) ≤
      ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) * (n : ℝ) ^ (t - 1) :=
    factorial_le_factorial_mul_pow (t - 1) n (by omega)
  have hnt1_le_n : ((n - t + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : n - t + 1 ≤ n)
  have hpow_le : ((Nat.factorial n : ℕ) : ℝ) ≤
      ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) ^ (1 - θ) *
        ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ * (n : ℝ) ^ x := by
    have hnt_pos : (0 : ℝ) < ((Nat.factorial (n - t) : ℕ) : ℝ) := by positivity
    have hnt1_pos : (0 : ℝ) < ((n - t + 1 : ℕ) : ℝ) := by positivity
    have hfac_eq : ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) ^ (1 - θ) *
        ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ * ((n - t + 1 : ℕ) : ℝ) ^ θ =
        ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) := by
      rw [hstep_fac, Real.mul_rpow hnt1_pos.le hnt_pos.le]
      calc (((n - t + 1 : ℕ) : ℝ) ^ (1 - θ) * ((Nat.factorial (n - t) : ℕ) : ℝ) ^ (1 - θ)) *
            ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ * ((n - t + 1 : ℕ) : ℝ) ^ θ
          = (((n - t + 1 : ℕ) : ℝ) ^ (1 - θ) * ((n - t + 1 : ℕ) : ℝ) ^ θ) *
              (((Nat.factorial (n - t) : ℕ) : ℝ) ^ (1 - θ) *
                ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ) := by ring
        _ = ((n - t + 1 : ℕ) : ℝ) ^ ((1 - θ) + θ) *
              ((Nat.factorial (n - t) : ℕ) : ℝ) ^ ((1 - θ) + θ) := by
            rw [← Real.rpow_add hnt1_pos, ← Real.rpow_add hnt_pos]
        _ = ((n - t + 1 : ℕ) : ℝ) * ((Nat.factorial (n - t) : ℕ) : ℝ) := by
            rw [hw, Real.rpow_one, Real.rpow_one]
    have hx_split : (n : ℝ) ^ x = (n : ℝ) ^ (t - 1) * (n : ℝ) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
      congr 1
      simp only [θ]
      ring
    calc ((Nat.factorial n : ℕ) : ℝ)
        ≤ ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) * (n : ℝ) ^ (t - 1) := hfac_n_le
      _ = ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) ^ (1 - θ) *
            ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ *
            (((n - t + 1 : ℕ) : ℝ) ^ θ * (n : ℝ) ^ (t - 1)) := by
          conv_lhs => rw [← hfac_eq]
          ring
      _ ≤ ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) ^ (1 - θ) *
            ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ *
            ((n : ℝ) ^ θ * (n : ℝ) ^ (t - 1)) := by
          gcongr
      _ = ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) ^ (1 - θ) *
            ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ * (n : ℝ) ^ x := by
          rw [hx_split]; ring
  rw [Finset.prod_div_distrib, hprod_den, le_div_iff₀ (by positivity)]
  rw [hprod_t1, hprod_t] at hprod_num
  have hft_pos : (0 : ℝ) < ((Nat.factorial t : ℕ) : ℝ) := by positivity
  have hnx_pos : (0 : ℝ) < (n : ℝ) ^ x := Real.rpow_pos_of_pos hn_pos x
  have hmul : ((Nat.factorial t : ℕ) : ℝ) / (n : ℝ) ^ x *
      (((Nat.factorial n : ℕ) : ℝ) / ((Nat.factorial t : ℕ) : ℝ)) =
      ((Nat.factorial n : ℕ) : ℝ) / (n : ℝ) ^ x := by
    field_simp [hft_pos.ne', hnx_pos.ne']
  rw [hmul, div_le_iff₀ hnx_pos]
  calc ((Nat.factorial n : ℕ) : ℝ)
      ≤ ((Nat.factorial (n - (t - 1)) : ℕ) : ℝ) ^ (1 - θ) *
          ((Nat.factorial (n - t) : ℕ) : ℝ) ^ θ * (n : ℝ) ^ x := hpow_le
    _ ≤ (∏ r ∈ Finset.Icc (t + 1) n, ((r : ℝ) - x)) * (n : ℝ) ^ x :=
        mul_le_mul_of_nonneg_right hprod_num hnx_pos.le

end ArithmeticHelpers

section KargerBound

/-- Core double-counting contraction recurrence on `Fin n`: for `n ≥ t = ⌈2α⌉` (`α ≥ 1`) and any
real-weighted graph `W` on `Fin n` with positive min-cut, the number of `α`-minimum cuts satisfies
`(alphaMinCuts W α).card * ∏_{r ∈ Icc (t+1) n} ((r - 2α) / r) ≤ 2 ^ t - 2`. -/
private theorem karger_contraction_product_bound {α : ℝ} (hα : 1 ≤ α) {t : ℕ}
    (ht_ge : 2 * α ≤ (t : ℝ)) :
    ∀ n : ℕ, t ≤ n → ∀ W : Fin n → Fin n → ℝ,
      IsRealWeightedGraph W → 0 < realMinCut W →
      ((alphaMinCuts W α).card : ℝ) *
        ∏ r ∈ Finset.Icc (t + 1) n, (((r : ℝ) - 2 * α) / (r : ℝ)) ≤
        ((2 ^ t - 2 : ℕ) : ℝ) := by
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  intro n htn
  induction n, htn using Nat.le_induction with
  | base =>
      intro W _ _
      have hemp : Finset.Icc (t + 1) t = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty, mul_one]
      have hsub : alphaMinCuts W α ⊆ (Finset.univ.erase ∅).erase Finset.univ := by
        intro C hC
        have hnt := (mem_alphaMinCuts.mp hC).1
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨hnt.2, hnt.1.ne_empty, Finset.mem_univ C⟩
      have hcard_le : (alphaMinCuts W α).card ≤ 2 ^ t - 2 := by
        have h1 : (alphaMinCuts W α).card ≤ ((Finset.univ.erase ∅).erase Finset.univ).card :=
          Finset.card_le_card hsub
        have hne_eu : (Finset.univ : Finset (Fin t)) ≠ ∅ := by
          have : 0 < t := by omega
          exact Finset.univ_nonempty_iff.mpr ⟨⟨0, this⟩⟩ |>.ne_empty
        have h2 : ((Finset.univ.erase (∅ : Finset (Fin t))).erase Finset.univ).card =
            2 ^ t - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_eu, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin]
          omega
        omega
      exact_mod_cast hcard_le
  | succ k hk ih =>
      intro W hW hmin
      have hW_iff := (isRealWeightedGraph_iff W).mp hW
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_gt : 2 * α < ((k + 1 : ℕ) : ℝ) := by
        have : (t : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t < k + 1)
        linarith
      let S := alphaMinCuts W α
      let Wtot : ℝ := ∑ u : Fin (k + 1), ∑ v : Fin (k + 1), W u v
      have hdeg_ge : ∀ u : Fin (k + 1), realMinCut W ≤ ∑ v : Fin (k + 1), W u v := by
        intro u
        have hsing : IsNonTrivialCut ({u} : Finset (Fin (k + 1))) :=
          isNonTrivialCut_singleton (by simp; omega) u
        have hcut : cutWeight W ({u} : Finset (Fin (k + 1))) = ∑ v : Fin (k + 1), W u v := by
          unfold cutWeight
          rw [Finset.sum_singleton]
          have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1))) (W u)
            (Finset.mem_univ u)
          have hsdiff : Finset.univ \ ({u} : Finset (Fin (k + 1))) = Finset.univ.erase u := by
            ext x; simp [and_comm]
          rw [hsdiff]
          rw [hW_iff.2.2 u, zero_add] at hadd
          exact hadd
        rw [← hcut]
        exact realMinCut_le_cutWeight W hsing
      have hWtot_ge : ((k + 1 : ℕ) : ℝ) * realMinCut W ≤ Wtot := by
        calc ((k + 1 : ℕ) : ℝ) * realMinCut W
            = ∑ _u : Fin (k + 1), realMinCut W := by simp
          _ ≤ ∑ u : Fin (k + 1), ∑ v : Fin (k + 1), W u v :=
              Finset.sum_le_sum fun u _ ↦ hdeg_ge u
      have hWtot_pos : 0 < Wtot := by nlinarith
      have hpair_le : ∀ u v : Fin (k + 1), u ≠ v →
          ((S.filter fun C ↦ u ∈ C ↔ v ∈ C).card : ℝ) *
            ∏ r ∈ Finset.Icc (t + 1) k, (((r : ℝ) - 2 * α) / (r : ℝ)) ≤
          ((2 ^ t - 2 : ℕ) : ℝ) := by
        intro u v huv
        have hW' := isRealWeightedGraph_contractMatrixReal hW u v
        have hmin' : 0 < realMinCut (contractMatrixReal W u v) :=
          hmin.trans_le (realMinCut_le_contractMatrixReal (by omega) hW huv)
        have hmin_le : realMinCut W ≤ realMinCut (contractMatrixReal W u v) :=
          realMinCut_le_contractMatrixReal (by omega) hW huv
        have hcard_le : (S.filter fun C ↦ u ∈ C ↔ v ∈ C).card ≤
            (alphaMinCuts (contractMatrixReal W u v) α).card := by
          refine Finset.card_le_card_of_injOn (contractCut v) ?_ ?_
          · intro C hC
            have hCf := Finset.mem_filter.mp (Finset.mem_coe.mp hC)
            have hCS : C ∈ S := hCf.1
            have hsame : u ∈ C ↔ v ∈ C := hCf.2
            have hCm := mem_alphaMinCuts.mp hCS
            rw [Finset.mem_coe, mem_alphaMinCuts]
            refine ⟨isNonTrivialCut_contractCut huv hCm.1 hsame, ?_⟩
            rw [cutWeight_contractCut_real hW huv hsame]
            exact hCm.2.trans (mul_le_mul_of_nonneg_left hmin_le (by linarith))
          · intro C₁ h₁ C₂ h₂ heq
            exact contractCut_inj_on_same huv
              (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
              (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 heq
        have hprod_nn : 0 ≤ ∏ r ∈ Finset.Icc (t + 1) k, (((r : ℝ) - 2 * α) / (r : ℝ)) := by
          refine Finset.prod_nonneg fun r hr ↦ div_nonneg ?_ (by positivity)
          have hrt : t + 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have : (t : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : t < r)
          linarith
        calc ((S.filter fun C ↦ u ∈ C ↔ v ∈ C).card : ℝ) *
              ∏ r ∈ Finset.Icc (t + 1) k, (((r : ℝ) - 2 * α) / (r : ℝ))
            ≤ ((alphaMinCuts (contractMatrixReal W u v) α).card : ℝ) *
                ∏ r ∈ Finset.Icc (t + 1) k, (((r : ℝ) - 2 * α) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hprod_nn
          _ ≤ ((2 ^ t - 2 : ℕ) : ℝ) := ih (contractMatrixReal W u v) hW' hmin'
      have hcut_survive : ∀ C ∈ S,
          (((k + 1 : ℕ) : ℝ) - 2 * α) / ((k + 1 : ℕ) : ℝ) * Wtot ≤
            ∑ u : Fin (k + 1), ∑ v : Fin (k + 1), if (u ∈ C ↔ v ∈ C) then W u v else 0 := by
        intro C hC
        have hCw : cutWeight W C ≤ α * realMinCut W := (mem_alphaMinCuts.mp hC).2
        have hsplit : ∑ u : Fin (k + 1), ∑ v : Fin (k + 1), W u v =
            (∑ u : Fin (k + 1), ∑ v : Fin (k + 1), if (u ∈ C ↔ v ∈ C) then W u v else 0) +
              (∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
                if ¬(u ∈ C ↔ v ∈ C) then W u v else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
        have hcross_eq : (∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
            if ¬(u ∈ C ↔ v ∈ C) then W u v else 0) = 2 * cutWeight W C := by
          have hpart : (Finset.univ : Finset (Fin (k + 1))) = C ∪ (Finset.univ \ C) :=
            (Finset.union_sdiff_of_subset (Finset.subset_univ C)).symm
          have hsum_split : (∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
                if ¬(u ∈ C ↔ v ∈ C) then W u v else 0) =
              (∑ u ∈ C, ∑ v : Fin (k + 1), if ¬(u ∈ C ↔ v ∈ C) then W u v else 0) +
                ∑ u ∈ Finset.univ \ C, ∑ v : Fin (k + 1),
                  if ¬(u ∈ C ↔ v ∈ C) then W u v else 0 := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, ← hpart]
          rw [hsum_split]
          have h1 : (∑ u ∈ C, ∑ v : Fin (k + 1), if ¬(u ∈ C ↔ v ∈ C) then W u v else 0) =
              cutWeight W C := by
            unfold cutWeight
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            calc ∑ v : Fin (k + 1), (if ¬(u ∈ C ↔ v ∈ C) then W u v else 0)
                = ∑ v : Fin (k + 1), if v ∈ Finset.univ \ C then W u v else 0 :=
                  Finset.sum_congr rfl fun v _ ↦ by
                    by_cases hv : v ∈ C <;> simp [hu, hv]
              _ = ∑ v ∈ Finset.univ \ C, W u v := by
                  rw [Finset.sum_ite_mem, Finset.univ_inter]
          have h2 : (∑ u ∈ Finset.univ \ C, ∑ v : Fin (k + 1),
              if ¬(u ∈ C ↔ v ∈ C) then W u v else 0) = cutWeight W (Finset.univ \ C) := by
            unfold cutWeight
            rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
            calc ∑ v : Fin (k + 1), (if ¬(u ∈ C ↔ v ∈ C) then W u v else 0)
                = ∑ v : Fin (k + 1), if v ∈ C then W u v else 0 :=
                  Finset.sum_congr rfl fun v _ ↦ by
                    by_cases hv : v ∈ C <;> simp [huC, hv]
              _ = ∑ v ∈ C, W u v := by
                  rw [Finset.sum_ite_mem, Finset.univ_inter]
          rw [h1, h2, cutWeight_univ_sdiff_of_symm hW_iff.2.1 C]
          ring
        have h2cut_le : 2 * cutWeight W C ≤ (2 * α / ((k + 1 : ℕ) : ℝ)) * Wtot := by
          have h1 : 2 * cutWeight W C ≤ 2 * α * realMinCut W := by linarith
          have h2 : realMinCut W ≤ Wtot / ((k + 1 : ℕ) : ℝ) :=
            (le_div_iff₀ hk_pos).mpr (by linarith)
          calc 2 * cutWeight W C ≤ 2 * α * realMinCut W := h1
            _ ≤ 2 * α * (Wtot / ((k + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = (2 * α / ((k + 1 : ℕ) : ℝ)) * Wtot := by ring
        have heq_sub : (((k + 1 : ℕ) : ℝ) - 2 * α) / ((k + 1 : ℕ) : ℝ) * Wtot =
            Wtot - (2 * α / ((k + 1 : ℕ) : ℝ)) * Wtot := by
          field_simp [hk_pos.ne']
        rw [heq_sub]
        have hWtot_def : Wtot = (∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
            if (u ∈ C ↔ v ∈ C) then W u v else 0) + 2 * cutWeight W C := by
          rw [hcross_eq] at hsplit
          exact hsplit
        linarith
      set P : ℝ := ∏ r ∈ Finset.Icc (t + 1) k, (((r : ℝ) - 2 * α) / (r : ℝ))
      have hP_nn : 0 ≤ P := by
        refine Finset.prod_nonneg fun r hr ↦ div_nonneg ?_ (by positivity)
        have hrt : t + 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have : (t : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : t < r)
        linarith
      have hIcc_succ : Finset.Icc (t + 1) (k + 1) = insert (k + 1) (Finset.Icc (t + 1) k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem_k1 : k + 1 ∉ Finset.Icc (t + 1) k := by simp
      have hprod_succ : ∏ r ∈ Finset.Icc (t + 1) (k + 1), (((r : ℝ) - 2 * α) / (r : ℝ)) =
          ((((k + 1 : ℕ) : ℝ) - 2 * α) / ((k + 1 : ℕ) : ℝ)) * P := by
        rw [hIcc_succ, Finset.prod_insert hnotmem_k1]
      have hdouble :
          (∑ C ∈ S, ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
            if (u ∈ C ↔ v ∈ C) then W u v else 0) =
          ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
            W u v * ((S.filter fun C ↦ u ∈ C ↔ v ∈ C).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have htotal_le :
          Wtot * ((S.card : ℝ) * ((((k + 1 : ℕ) : ℝ) - 2 * α) / ((k + 1 : ℕ) : ℝ)) * P) ≤
            Wtot * ((2 ^ t - 2 : ℕ) : ℝ) := by
        calc Wtot * ((S.card : ℝ) * ((((k + 1 : ℕ) : ℝ) - 2 * α) / ((k + 1 : ℕ) : ℝ)) * P)
            = (∑ _C ∈ S, ((((k + 1 : ℕ) : ℝ) - 2 * α) / ((k + 1 : ℕ) : ℝ) * Wtot)) * P := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (∑ C ∈ S, ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
                if (u ∈ C ↔ v ∈ C) then W u v else 0) * P :=
                mul_le_mul_of_nonneg_right (Finset.sum_le_sum hcut_survive) hP_nn
          _ = ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
                W u v * (((S.filter fun C ↦ u ∈ C ↔ v ∈ C).card : ℝ) * P) := by
                rw [hdouble, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun v _ ↦ by ring
          _ ≤ ∑ u : Fin (k + 1), ∑ v : Fin (k + 1), W u v * ((2 ^ t - 2 : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
                by_cases huv : u = v
                · subst huv; simp [hW_iff.2.2 u]
                · exact mul_le_mul_of_nonneg_left (hpair_le u v huv) (hW_iff.1 u v)
          _ = Wtot * ((2 ^ t - 2 : ℕ) : ℝ) := by
                simp only [Wtot, Finset.sum_mul]
      have hcancel := le_of_mul_le_mul_left htotal_le hWtot_pos
      rw [hprod_succ, ← mul_assoc]
      exact hcancel

/-- **Karger's Lemma on `Fin n`**: for `n ≥ 2`, any real-weighted graph `W` on `Fin n` with
`0 < realMinCut W`, and any real `α ≥ 1`, `(alphaMinCuts W α).card ≤ n ^ (2 * α)`. -/
private theorem karger_alpha_min_cuts_fin {n : ℕ} (hn : 2 ≤ n) (W : Fin n → Fin n → ℝ)
    (hW : IsRealWeightedGraph W) (hmin : 0 < realMinCut W) {α : ℝ} (hα : 1 ≤ α) :
    ((alphaMinCuts W α).card : ℝ) ≤ (n : ℝ) ^ (2 * α) := by
  set t : ℕ := Nat.ceil (2 * α)
  have ht_ge : 2 * α ≤ (t : ℝ) := Nat.le_ceil (2 * α)
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have ht_lt : ((t - 1 : ℕ) : ℝ) < 2 * α := by
    have hlt : t - 1 < t := by omega
    have hnot : ¬ (2 * α ≤ ((t - 1 : ℕ) : ℝ)) := by
      intro hle
      have : t ≤ t - 1 := Nat.ceil_le.mpr hle
      omega
    exact lt_of_not_ge hnot
  by_cases htn : t ≤ n
  · have hcore := karger_contraction_product_bound hα ht_ge n htn W hW hmin
    have hprod_lb := factorial_div_rpow_le_prod ht_lt ht_ge ht2 htn
    have h2t_le : ((2 ^ t - 2 : ℕ) : ℝ) ≤ ((Nat.factorial t : ℕ) : ℝ) := by
      exact_mod_cast two_pow_sub_two_le_factorial t ht2
    have hft_pos : (0 : ℝ) < ((Nat.factorial t : ℕ) : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnx_pos : (0 : ℝ) < (n : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hn_pos (2 * α)
    have hmul_le : ((alphaMinCuts W α).card : ℝ) *
        (((Nat.factorial t : ℕ) : ℝ) / (n : ℝ) ^ (2 * α)) ≤ ((Nat.factorial t : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hprod_lb (Nat.cast_nonneg _)).trans (hcore.trans h2t_le)
    rw [mul_div_assoc', div_le_iff₀ hnx_pos] at hmul_le
    exact le_of_mul_le_mul_right (by linarith : ((alphaMinCuts W α).card : ℝ) *
      ((Nat.factorial t : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * α) * ((Nat.factorial t : ℕ) : ℝ)) hft_pos
  · have hnt : n ≤ t - 1 := by omega
    have hsub : alphaMinCuts W α ⊆ (Finset.univ.erase ∅).erase Finset.univ := by
      intro C hC
      have hntC := (mem_alphaMinCuts.mp hC).1
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨hntC.2, hntC.1.ne_empty, Finset.mem_univ C⟩
    have hne_eu : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
      have : 0 < n := by omega
      exact Finset.univ_nonempty_iff.mpr ⟨⟨0, this⟩⟩ |>.ne_empty
    have hcard_le : (alphaMinCuts W α).card ≤ 2 ^ n - 2 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_eu, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin] at h1
      omega
    have hpow_nat : ((2 ^ n - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (n - 1) := by
      exact_mod_cast two_pow_sub_two_le_pow_pred n hn
    have hlex : ((n - 1 : ℕ) : ℝ) ≤ 2 * α := by
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 ≤ t - 1)
      linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc ((alphaMinCuts W α).card : ℝ) ≤ ((2 ^ n - 2 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (n : ℝ) ^ (n - 1) := hpow_nat
      _ = (n : ℝ) ^ ((n - 1 : ℕ) : ℝ) := (Real.rpow_natCast (n : ℝ) (n - 1)).symm
      _ ≤ (n : ℝ) ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hlex

/-- **Karger's Lemma (weak inequality form, `main.tex:405-407`)**: in any finite nonnegatively
real-weighted undirected graph on `n ≥ 2` vertices with positive global minimum cut `λ > 0`, and
for any real `α ≥ 1`, there are at most `n ^ (2 * α)` non-trivial ordered cuts of weight at most
`α · λ`. -/
theorem karger_alpha_min_cuts_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (W : V → V → ℝ) (hW : IsRealWeightedGraph W)
    (hmin : 0 < realMinCut W) {α : ℝ} (hα : 1 ≤ α) :
    ((alphaMinCuts W α).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * α) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let W' : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ := fun i j ↦ W (e.symm i) (e.symm j)
  have hW' : IsRealWeightedGraph W' := by
    rw [isRealWeightedGraph_iff] at hW ⊢
    exact ⟨fun i j ↦ hW.1 _ _, fun i j ↦ hW.2.1 _ _, fun i ↦ hW.2.2 _⟩
  have hcut_map : ∀ C : Finset V, cutWeight W' (C.map e.toEmbedding) = cutWeight W C := by
    intro C
    unfold cutWeight W'
    have hcomp : Finset.univ \ C.map e.toEmbedding = (Finset.univ \ C).map e.toEmbedding := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hi
        refine ⟨e.symm i, fun hmem ↦ hi ⟨e.symm i, hmem, e.apply_symm_apply i⟩,
          e.apply_symm_apply i⟩
      · rintro ⟨x, hxC, rfl⟩ ⟨y, hyC, hyx⟩
        exact hxC (e.injective hyx ▸ hyC)
    rw [hcomp, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ by simp
  have hnt_map : ∀ C : Finset V, IsNonTrivialCut (C.map e.toEmbedding) ↔ IsNonTrivialCut C := by
    intro C
    rw [isNonTrivialCut_iff_card, isNonTrivialCut_iff_card, Finset.card_map, Fintype.card_fin]
  have hmin_eq : realMinCut W' = realMinCut W := by
    apply le_antisymm
    · obtain ⟨C, hC, hCeq⟩ := exists_realMinCut_achiever hV W
      rw [← hCeq, ← hcut_map C]
      exact realMinCut_le_cutWeight W' ((hnt_map C).mpr hC)
    · obtain ⟨D, hD, hDeq⟩ := exists_realMinCut_achiever (by simp [hV]) W'
      let C : Finset V := D.map e.symm.toEmbedding
      have hmapC : C.map e.toEmbedding = D := by
        ext i; simp [C]
      rw [← hDeq, ← hmapC, hcut_map C]
      exact realMinCut_le_cutWeight W ((hnt_map C).mp (hmapC.symm ▸ hD))
  have hcard_eq : (alphaMinCuts W α).card ≤ (alphaMinCuts W' α).card := by
    refine Finset.card_le_card_of_injOn (fun C ↦ C.map e.toEmbedding) ?_ ?_
    · intro C hC
      have hCm := mem_alphaMinCuts.mp (Finset.mem_coe.mp hC)
      dsimp only
      rw [Finset.mem_coe, mem_alphaMinCuts, hnt_map, hcut_map, hmin_eq]
      exact hCm
    · intro C₁ _ C₂ _ heq
      dsimp only at heq
      ext x
      have hmem : e x ∈ C₁.map e.toEmbedding ↔ e x ∈ C₂.map e.toEmbedding := by rw [heq]
      simpa using hmem
  calc ((alphaMinCuts W α).card : ℝ) ≤ ((alphaMinCuts W' α).card : ℝ) := by exact_mod_cast hcard_eq
    _ ≤ (Fintype.card V : ℝ) ^ (2 * α) :=
        karger_alpha_min_cuts_fin hV W' hW' (hmin_eq.symm ▸ hmin) hα

/-- **Lemma 4.3 (Karger's Lemma, strict inequality form, `main.tex:405-407`)**: in any finite
nonnegatively real-weighted undirected graph on `n ≥ 2` vertices with positive global minimum cut
value `λ > 0`, and for any real `α ≥ 1`, the number of `α`-minimum cuts (cuts of weight strictly
less than `α · λ`) is at most `n ^ (2 * α)`. -/
theorem karger_strict_alpha_min_cuts_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (W : V → V → ℝ) (hW : IsRealWeightedGraph W)
    (hmin : 0 < realMinCut W) {α : ℝ} (hα : 1 ≤ α) :
    ((strictAlphaMinCuts W α).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * α) := by
  have hle : (strictAlphaMinCuts W α).card ≤ (alphaMinCuts W α).card :=
    Finset.card_le_card (strictAlphaMinCuts_subset_alphaMinCuts W α)
  exact (Nat.cast_le.mpr hle).trans (karger_alpha_min_cuts_bound hV W hW hmin hα)

end KargerBound

end Papers.arxiv_2605_06899
