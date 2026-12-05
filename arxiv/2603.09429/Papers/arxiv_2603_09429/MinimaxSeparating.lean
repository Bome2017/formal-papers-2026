module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429, https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_09429.SolvablePairs

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Simplex Reduction, the Minimax Theorem, and Separating Hyperplane Theorems

This module formalizes the second half of Section 5 (`Corollary` on simplex solvability,
Lemma `efr-002X`, Corollary `efr-002Y`, Proposition `efr-002W`, Theorem `efr-001E`,
Theorem `efr-002Z`, and Theorem `efr-0030`) of Eigil Fjeldgren Rischel, *Convex Duality Made
Difficult* (`arXiv:2603.09429v1`).

## Main declarations

* `Papers.«arxiv-2603.09429».isSolvablePair_simplex`: Induction from $(X, [0, 1])$ to
  $(X, \Delta^n)$ for all $n \ge 0$ (`Corollary`, `convex.tex`, line 252).
* `Papers.«arxiv-2603.09429».isSolvablePair_of_compact_left`: Compact finite intersection
  reduction from $(X, \Delta^n)$ for all $n$ to $(X, A)$ for any topological convex space $A$
  when $X$ or $A$ is nonempty (Lemma `efr-002X`).
* `Papers.«arxiv-2603.09429».isSolvablePair_of_compact_left_general`: Every pair $(X, A)$ with $X$
  compact and $X$ or $A$ nonempty is solvable (Corollary `efr-002Y`).
* `Papers.«arxiv-2603.09429».IsSolvablePair.of_affine_surjection`: Full affine surjection
  descent without assuming `IsOpenMap f` (`Proposition efr-002W`), proved via Corollary
  `efr-002Y`.
* `Papers.«arxiv-2603.09429».minimax_theorem_compact_convex`,
  `Papers.«arxiv-2603.09429».minimax_theorem_compact_convex_state`, and
  `Papers.«arxiv-2603.09429».minimax_theorem_nondegenerate_witness`: Strong duality and existence of
  a Nash equilibrium $I \to L \otimes L^*$ for continuous minmax problems on compact convex sets
  (Theorem `efr-001E`), together with a non-degenerate witness.
* `Papers.«arxiv-2603.09429».separating_hyperplane_compact`,
  `Papers.«arxiv-2603.09429».separating_hyperplane_general`,
  `Papers.«arxiv-2603.09429».separating_hyperplane_general_ne_zero`, and
  `Papers.«arxiv-2603.09429».separating_hyperplane_nondegenerate_witness`: Compact strict and
  general weak separating hyperplane theorems in $\mathbb{R}^k$ (including unit-norm normal
  vectors when $X, Y$ are nonempty; Theorems `efr-002Z` and `efr-0030`), together with a
  non-degenerate witness in $\mathbb{R}^2$.

## Source correspondence

* Corollary (`convex.tex`, line 252): `isSolvablePair_simplex`.
* Lemma `efr-002X` (`convex.tex`, line 258): `isSolvablePair_of_compact_left`.
* Corollary `efr-002Y` (`convex.tex`, line 263): `isSolvablePair_of_compact_left_general`.
* Proposition `efr-002W` (`convex.tex`, line 218): `IsSolvablePair.of_affine_surjection`.
* Theorem `efr-001E` (`convex.tex`, line 207): `minimax_theorem_compact_convex`,
  `minimax_theorem_compact_convex_state`, `minimax_theorem_nondegenerate_witness`.
* Theorem `efr-002Z` (`convex.tex`, line 272): `separating_hyperplane_compact`.
* Theorem `efr-0030` (`convex.tex`, line 276): `separating_hyperplane_general`,
  `separating_hyperplane_general_ne_zero`, `separating_hyperplane_nondegenerate_witness`.

## Formalization notes

None in this module; see `Papers/arxiv-2603.09429/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Convexity Filter Topology

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

section SimplexInduction

private lemma isAffineMap_of_binary {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {f : X → Y}
    (hbin : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : X),
      f (convexCombPair a b ha hb hab x y) = convexCombPair a b ha hb hab (f x) (f y)) :
    IsAffineMap ℝ f := by
  classical
  refine ⟨fun s ↦ ?_⟩
  suffices h : ∀ (n : ℕ) (w : StdSimplex ℝ X),
      w.weights.support.card = n → f w.sConvexComb = (w.map f).sConvexComb from h _ s rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    exfalso
    have hemp : w.weights.support = ∅ := Finset.card_eq_zero.mp hw
    have htot := w.total
    rw [Finsupp.sum, hemp, Finset.sum_empty] at htot
    exact zero_ne_one htot
  | succ n ih =>
    intro w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hw
      have hw_single : w = StdSimplex.single (R := ℝ) x := by
        ext y
        by_cases hy : y = x
        · subst hy
          have htot := w.total
          rw [Finsupp.sum, hx, Finset.sum_singleton] at htot
          simp [StdSimplex.single, htot]
        · have hnot : y ∉ w.weights.support := by
            rw [hx, Finset.mem_singleton]
            exact hy
          rw [Finsupp.notMem_support_iff] at hnot
          simp [StdSimplex.single, hy, hnot]
      rw [hw_single, StdSimplex.map_single, sConvexComb_single, sConvexComb_single]
    · have hne : w.weights.support.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have hsub_card : (w.weights.support.filter (· ∉ ({x} : Set X))).card = n := by
        have hfilt : w.weights.support.filter (· ∉ ({x} : Set X)) = w.weights.support.erase x := by
          ext y
          simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem hx, hw, Nat.add_sub_cancel]
      have hsub_ne : ∃ y ∈ ({x} : Set X)ᶜ, w.weights y ≠ 0 := by
        have hpos_card : 0 < (w.weights.support.filter (· ∉ ({x} : Set X))).card := by omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos_card
        rw [Finset.mem_filter, Finsupp.mem_support_iff] at hy
        exact ⟨y, hy.2, hy.1⟩
      have hx_mem : ∃ y ∈ ({x} : Set X), w.weights y ≠ 0 :=
        ⟨x, Set.mem_singleton x, Finsupp.mem_support_iff.mp hx⟩
      have hdecomp := StdSimplex.convexCombPair_restrict_restrict_compl w {x} hx_mem hsub_ne
      let a : ℝ := (w.weights.filter (· ∈ ({x} : Set X))).sum fun _ k ↦ k
      let b : ℝ := (w.weights.filter (· ∉ ({x} : Set X))).sum fun _ k ↦ k
      have ha : 0 ≤ a := Finsupp.sum_nonneg fun i _ ↦ by
        rw [Finsupp.filter_apply]
        split_ifs
        · exact w.nonneg i
        · exact le_rfl
      have hb : 0 ≤ b := Finsupp.sum_nonneg fun i _ ↦ by
        rw [Finsupp.filter_apply]
        split_ifs
        · exact le_rfl
        · exact w.nonneg i
      have hab : a + b = 1 := by simp [a, b]
      let w₁ : StdSimplex ℝ X := w.restrict {x} hx_mem
      let w₂ : StdSimplex ℝ X := w.restrict ({x}ᶜ) hsub_ne
      have hw₁_eq : w₁ = StdSimplex.single (R := ℝ) x := StdSimplex.restrict_singleton w x hx_mem
      have hw₂_card : w₂.weights.support.card = n := by
        dsimp [w₂]
        rw [StdSimplex.support_weights_restrict]
        exact hsub_card
      conv_lhs => rw [← hdecomp]
      conv_rhs => rw [← hdecomp]
      rw [sConvexComb_convexCombPair, hbin a b ha hb hab w₁.sConvexComb w₂.sConvexComb,
        hw₁_eq, sConvexComb_single, ih w₂ hw₂_card,
        (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair ha hb hab w₁ w₂,
        sConvexComb_convexCombPair, hw₁_eq, StdSimplex.map_single, sConvexComb_single]

/-- Invariance of solvability under affine homeomorphisms in the right variable. -/
theorem IsSolvablePair.of_affine_homeomorph {X A₁ A₂ : Type*}
    [ConvexSpace ℝ X] [TopologicalSpace X]
    [ConvexSpace ℝ A₁] [TopologicalSpace A₁]
    [ConvexSpace ℝ A₂] [TopologicalSpace A₂]
    (e : A₁ ≃ₜ A₂) (he : IsAffineMap ℝ e)
    (h1 : IsSolvablePair X A₁) :
    IsSolvablePair X A₂ := by
  intro L hcont
  let L' : MinmaxProblem X A₁ :=
    { payoff := fun p ↦ L.payoff (p.1, e p.2)
      convex_left := fun a₁ ↦ L.convex_left (e a₁)
      concave_right := fun x ↦ (L.concave_right x).comp_affine he }
  have hcont' : Continuous L'.payoff :=
    hcont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  have hsd' : L'.HasStrongDuality := h1 L' hcont'
  have hprimal : L'.primalOptVal = L.primalOptVal := by
    rw [MinmaxProblem.primalOptVal_def, MinmaxProblem.primalOptVal_def]
    refine iInf_congr fun x ↦ ?_
    rw [MinmaxProblem.primalVal_def, MinmaxProblem.primalVal_def]
    exact e.surjective.iSup_congr _ fun _ ↦ rfl
  have hdual : L'.dualOptVal = L.dualOptVal := by
    rw [MinmaxProblem.dualOptVal_def, MinmaxProblem.dualOptVal_def]
    exact e.surjective.iSup_congr _ fun a₁ ↦ by
      rw [MinmaxProblem.dualVal_def, MinmaxProblem.dualVal_def]
  rw [MinmaxProblem.hasStrongDuality_def] at hsd' ⊢
  rw [← hprimal, ← hdual]
  exact hsd'

private lemma hasStrongDuality_of_isEmpty_left {X A : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [IsEmpty X] [Nonempty A] (L : MinmaxProblem X A) :
    L.HasStrongDuality := by
  rw [MinmaxProblem.hasStrongDuality_def, MinmaxProblem.primalOptVal_def,
    MinmaxProblem.dualOptVal_def]
  have hinf : (⨅ x : X, L.primalVal x) = ⊤ := iInf_of_empty _
  have hdual : ∀ a : A, L.dualVal a = ⊤ := fun a ↦ by
    rw [MinmaxProblem.dualVal_def]
    exact iInf_of_empty _
  simp_rw [hdual]
  rw [hinf, iSup_const]

/-- Any pair $(X, A)$ where $A$ is a singleton (`Unique`) is solvable. -/
theorem isSolvablePair_unique {X A : Type*}
    [ConvexSpace ℝ X] [TopologicalSpace X]
    [ConvexSpace ℝ A] [TopologicalSpace A]
    [Unique A] :
    IsSolvablePair X A := by
  intro L _
  rw [MinmaxProblem.hasStrongDuality_def, MinmaxProblem.primalOptVal_def,
    MinmaxProblem.dualOptVal_def]
  have hsup1 : ∀ x : X, L.primalVal x = (L.payoff (x, default) : EReal) := by
    intro x
    rw [MinmaxProblem.primalVal_def]
    exact @iSup_unique EReal A _ _ inferInstance (fun y ↦ (L.payoff (x, y) : EReal))
  have hsup2 : (⨆ y : A, L.dualVal y) = L.dualVal default :=
    @iSup_unique EReal A _ _ inferInstance (fun y ↦ L.dualVal y)
  simp_rw [hsup1]
  rw [hsup2, MinmaxProblem.dualVal_def]

private lemma fin1Simplex_eq_single_zero (w : StdSimplex ℝ (Fin 1)) :
    w = StdSimplex.single (R := ℝ) 0 := by
  refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
  fin_cases i
  have htot := w.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at htot
  simp [StdSimplex.single]

private lemma stdSimplex_eq_single_zero_of_weight_zero {n : ℕ}
    (w : StdSimplex ℝ (Fin (n + 1))) (hw0 : w.weights 0 = 1) :
    w = StdSimplex.single (R := ℝ) 0 := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simpa [StdSimplex.single] using hw0
  · have htot := w.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at htot
    have hsum0 : ∑ k : Fin n, w.weights k.succ = 0 := by linarith
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w.weights k.succ :=
      fun k _ ↦ w.nonneg k.succ
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have hk0 : w.weights k.succ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k (Finset.mem_univ k)
    simpa [StdSimplex.single, hi] using hk0

private noncomputable def simplexProj0 (m : ℕ) :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (m + 3))) (Set.Icc (0 : ℝ) 1) where
  toFun w := ⟨w.weights 0, w.nonneg 0, by simp⟩
  isAffineMap_toFun := isAffineMap_of_binary fun a b ha hb hab u v ↦ by
    apply Subtype.ext
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
    have hval := isAffineMap_subtypeVal (Set.Icc (0 : ℝ) 1)
      (IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd x hx y hy ↦ by
        rw [convexCombPair_eq_sum]
        exact convex_Icc (0 : ℝ) 1 hx hy hc hd hcd)
    rw [hval.map_convexCombPair, convexCombPair_eq_sum (x := u.weights 0)]
    simp [StdSimplex.weights_convexCombPair, smul_eq_mul]

private lemma continuous_simplexProj0 (m : ℕ) : Continuous (simplexProj0 m) := by
  refine Continuous.subtype_mk ?_ _
  have hemb := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 3))).continuous
  exact (continuous_apply 0).comp hemb

private lemma surjective_simplexProj0 (m : ℕ) : Function.Surjective (simplexProj0 m) := by
  intro t
  let w : StdSimplex ℝ (Fin (m + 3)) :=
    convexCombPair t.1 (1 - t.1) t.2.1 (sub_nonneg.mpr t.2.2) (add_sub_cancel t.1 1)
      (StdSimplex.single (R := ℝ) 0) (StdSimplex.single (R := ℝ) 1)
  refine ⟨w, Subtype.ext ?_⟩
  simp [simplexProj0, w, StdSimplex.weights_convexCombPair, StdSimplex.single]

private lemma isOpenMap_simplexProj0 (m : ℕ) : IsOpenMap (simplexProj0 m) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hwU, rfl⟩
  by_cases hw0 : w.weights 0 = 1
  · have hw_eq : w = StdSimplex.single (R := ℝ) 0 := stdSimplex_eq_single_zero_of_weight_zero w hw0
    let γ : Set.Icc (0 : ℝ) 1 → StdSimplex ℝ (Fin (m + 3)) := fun t ↦
      convexCombPair t.1 (1 - t.1) t.2.1 (sub_nonneg.mpr t.2.2) (add_sub_cancel t.1 1)
        (StdSimplex.single (R := ℝ) 0) (StdSimplex.single (R := ℝ) 1)
    have hγ_cont : Continuous γ := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 3))).continuous_iff]
      refine continuous_pi fun i ↦ ?_
      have hcoord : (fun t : Set.Icc (0 : ℝ) 1 ↦ (γ t).weights i) =
          fun t ↦ t.1 * (StdSimplex.single (R := ℝ) (0 : Fin (m + 3))).weights i +
            (1 - t.1) * (StdSimplex.single (R := ℝ) (1 : Fin (m + 3))).weights i := by
        ext t
        simp only [γ, StdSimplex.weights_convexCombPair, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul, StdSimplex.single, Finsupp.single_apply]
      change Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ (γ t).weights i
      rw [hcoord]
      fun_prop
    have hγ_one : γ ⟨(1 : ℝ), zero_le_one, le_rfl⟩ = w := by
      rw [hw_eq]
      ext i
      simp [γ]
    have hproj_one : simplexProj0 m w = ⟨(1 : ℝ), zero_le_one, le_rfl⟩ := Subtype.ext hw0
    rw [hproj_one]
    have hnhds : γ ⁻¹' U ∈ nhds ⟨(1 : ℝ), zero_le_one, le_rfl⟩ :=
      (hU.preimage hγ_cont).mem_nhds (by rw [Set.mem_preimage, hγ_one]; exact hwU)
    refine Filter.mem_of_superset hnhds fun t ht ↦ ?_
    refine ⟨γ t, ht, Subtype.ext ?_⟩
    simp [simplexProj0, γ, StdSimplex.weights_convexCombPair, StdSimplex.single]
  · have hw0_lt : w.weights 0 < 1 := lt_of_le_of_ne (by simp) hw0
    let t₀ : ℝ := w.weights 0
    have h1t₀ : 0 < 1 - t₀ := sub_pos.mpr hw0_lt
    let W₀ : Set (Set.Icc (0 : ℝ) 1) := {t | t.1 < 1}
    have hW₀_open : IsOpen W₀ := isOpen_lt continuous_subtype_val continuous_const
    let σ : W₀ → StdSimplex ℝ (Fin (m + 3)) := fun t ↦
      { weights := Finsupp.equivFunOnFinite.symm fun i : Fin (m + 3) ↦
          if i = 0 then t.1.1 else ((1 - t.1.1) / (1 - t₀)) * w.weights i
        nonneg := fun i ↦ by
          dsimp
          split_ifs with hi
          · exact t.1.2.1
          · exact mul_nonneg (div_nonneg (sub_nonneg.mpr t.1.2.2) h1t₀.le) (w.nonneg i)
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ↓reduceIte, Fin.succ_ne_zero]
          have htot := w.total
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at htot
          have hrest : ∑ x : Fin (m + 2), w.weights x.succ = 1 - t₀ := by
            dsimp [t₀]
            linarith
          rw [← Finset.mul_sum, hrest, div_mul_cancel₀ _ h1t₀.ne']
          ring }
    have hσ_cont : Continuous σ := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 3))).continuous_iff]
      refine continuous_pi fun i ↦ ?_
      change Continuous fun t : W₀ ↦
        if i = 0 then t.1.1 else ((1 - t.1.1) / (1 - t₀)) * w.weights i
      split_ifs with hi
      · exact continuous_subtype_val.comp continuous_subtype_val
      · fun_prop
    have hσ_init : σ ⟨simplexProj0 m w, hw0_lt⟩ = w := by
      ext i
      dsimp [σ, simplexProj0, t₀]
      split_ifs with hi
      · subst hi; rfl
      · rw [div_self h1t₀.ne', one_mul]
    have hV_open : IsOpen (Subtype.val '' (σ ⁻¹' U) : Set (Set.Icc (0 : ℝ) 1)) :=
      hW₀_open.isOpenMap_subtype_val _ (hU.preimage hσ_cont)
    have hV_mem : simplexProj0 m w ∈ (Subtype.val '' (σ ⁻¹' U) : Set (Set.Icc (0 : ℝ) 1)) :=
      ⟨⟨simplexProj0 m w, hw0_lt⟩, by simpa [hσ_init] using hwU, rfl⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hV_mem) ?_
    rintro t ⟨t', ht'U, rfl⟩
    refine ⟨σ t', ht'U, Subtype.ext ?_⟩
    simp [simplexProj0, σ]

private noncomputable def simplexProj0FiberOnePt (m : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (ht1 : t.1 = 1) :
    {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} :=
  ⟨StdSimplex.single (R := ℝ) 0, Subtype.ext (by simp [simplexProj0, ht1])⟩

private lemma simplexProj0FiberOne_eq (m : ℕ) (t : Set.Icc (0 : ℝ) 1) (ht1 : t.1 = 1)
    (w : {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t}) :
    w = simplexProj0FiberOnePt m t ht1 := by
  apply Subtype.ext
  have hw0 : w.1.weights 0 = 1 := by
    have h := congrArg Subtype.val w.2
    simpa [simplexProj0, ht1] using h
  exact stdSimplex_eq_single_zero_of_weight_zero w.1 hw0

private noncomputable def simplexProj0FiberEquiv (m : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (ht_lt : t.1 < 1) :
    StdSimplex ℝ (Fin (m + 2)) ≃ₜ {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} where
  toFun u :=
    ⟨{ weights := Finsupp.equivFunOnFinite.symm (Fin.cons t.1 fun i ↦ (1 - t.1) * u.weights i)
       nonneg := fun i ↦ by
         refine Fin.cases ?_ (fun k ↦ ?_) i
         · exact t.2.1
         · simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_succ]
           exact mul_nonneg (sub_nonneg.mpr t.2.2) (u.nonneg k)
       total := by
         rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
         simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ]
         have htot := u.total
         rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
         rw [← Finset.mul_sum, htot]
         ring },
     Subtype.ext (by simp [simplexProj0])⟩
  invFun w :=
    { weights := Finsupp.equivFunOnFinite.symm fun i : Fin (m + 2) ↦
        w.1.weights i.succ / (1 - t.1)
      nonneg := fun i ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        exact div_nonneg (w.1.nonneg i.succ) (sub_nonneg.mpr t.2.2)
      total := by
        have h1t : 0 < 1 - t.1 := sub_pos.mpr ht_lt
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        have htot := w.1.total
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at htot
        have hw0 : w.1.weights 0 = t.1 := congrArg Subtype.val w.2
        rw [← Finset.sum_div, div_eq_iff h1t.ne']
        linarith }
  left_inv u := by
    have h1t : 0 < 1 - t.1 := sub_pos.mpr ht_lt
    ext i
    simp [mul_div_cancel_left₀ _ h1t.ne']
  right_inv w := by
    have h1t : 0 < 1 - t.1 := sub_pos.mpr ht_lt
    have hw0 : w.1.weights 0 = t.1 := congrArg Subtype.val w.2
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using hw0.symm
    · simp [mul_div_cancel₀ _ h1t.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 3))).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · change Continuous fun _ : StdSimplex ℝ (Fin (m + 2)) ↦ t.1
      exact continuous_const
    · have hemb := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous
      have hk := (continuous_apply k).comp hemb
      change Continuous fun u : StdSimplex ℝ (Fin (m + 2)) ↦ (1 - t.1) * u.weights k
      exact continuous_const.mul hk
  continuous_invFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    have hemb := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 3))).continuous
    have hi : Continuous fun w : {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} ↦
        w.1.weights i.succ :=
      ((continuous_apply i.succ).comp hemb).comp continuous_subtype_val
    exact hi.div_const (1 - t.1)

private lemma isAffineMap_simplexProj0FiberEquiv (m : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (ht_lt : t.1 < 1) :
    let _ : ConvexSpace ℝ {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} :=
      fiberConvexSpace (simplexProj0 m) t
    IsAffineMap ℝ (simplexProj0FiberEquiv m t ht_lt) := by
  let _ : ConvexSpace ℝ {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} :=
    fiberConvexSpace (simplexProj0 m) t
  refine isAffineMap_of_binary fun a b ha hb hab u v ↦ ?_
  apply Subtype.ext
  have hval := isAffineMap_subtypeVal {w : StdSimplex ℝ (Fin (m + 3)) | simplexProj0 m w = t}
    (isConvexSet_affine_fiber (simplexProj0 m) t)
  have hmap := hval.map_convexCombPair ha hb hab
    (simplexProj0FiberEquiv m t ht_lt u) (simplexProj0FiberEquiv m t ht_lt v)
  rw [hmap]
  ext i
  rw [StdSimplex.weights_convexCombPair]
  change (Fin.cons (α := fun _ ↦ ℝ) t.1
      fun j ↦ (1 - t.1) * (convexCombPair a b ha hb hab u v).weights j) i =
    a * (Fin.cons (α := fun _ ↦ ℝ) t.1 fun j ↦ (1 - t.1) * u.weights j) i +
      b * (Fin.cons (α := fun _ ↦ ℝ) t.1 fun j ↦ (1 - t.1) * v.weights j) i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [Fin.cons_zero]
    calc
      t.1 = (a + b) * t.1 := by rw [hab, one_mul]
      _ = a * t.1 + b * t.1 := by ring
  · simp only [Fin.cons_succ, StdSimplex.weights_convexCombPair, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    ring

/-- **Corollary (`convex.tex`, line 252)**: If $(X, [0, 1])$ is solvable, then $(X, \Delta^n)$ is
solvable for every $n \ge 0$. -/
theorem isSolvablePair_simplex {X : Type*}
    [ConvexSpace ℝ X] [TopologicalSpace X]
    (h01 : IsSolvablePair X (Set.Icc (0 : ℝ) 1)) :
    ∀ n : ℕ, IsSolvablePair X (StdSimplex ℝ (Fin (n + 1))) := by
  intro n
  induction n with
  | zero =>
    let _ : Unique (StdSimplex ℝ (Fin 1)) :=
      { default := StdSimplex.single (R := ℝ) 0
        uniq := fin1Simplex_eq_single_zero }
    exact isSolvablePair_unique
  | succ n ih =>
    cases n with
    | zero =>
      exact IsSolvablePair.of_affine_homeomorph
        (X := X) (A₁ := Set.Icc (0 : ℝ) 1) (A₂ := StdSimplex ℝ (Fin 2))
        StdSimplex.homeomorphI.symm isAffineMap_homeomorphI_symm h01
    | succ m =>
      by_cases hX : IsEmpty X
      · exact fun L _ ↦ hasStrongDuality_of_isEmpty_left L
      rw [not_isEmpty_iff] at hX
      refine isSolvablePair_symm (IsSolvablePair.of_open_affine_surjection (A := X)
        (simplexProj0 m) (continuous_simplexProj0 m) (isOpenMap_simplexProj0 m)
        (surjective_simplexProj0 m) (isSolvablePair_symm h01) ?_)
      intro t
      by_cases ht1 : t.1 = 1
      · let _ : ConvexSpace ℝ {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} :=
          fiberConvexSpace (simplexProj0 m) t
        let _ : Unique {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} :=
          { default := simplexProj0FiberOnePt m t ht1
            uniq := simplexProj0FiberOne_eq m t ht1 }
        exact isSolvablePair_symm isSolvablePair_unique
      · have ht_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
        let _ : ConvexSpace ℝ {w : StdSimplex ℝ (Fin (m + 3)) // simplexProj0 m w = t} :=
          fiberConvexSpace (simplexProj0 m) t
        exact isSolvablePair_symm (IsSolvablePair.of_affine_homeomorph (X := X)
          (simplexProj0FiberEquiv m t ht_lt) (isAffineMap_simplexProj0FiberEquiv m t ht_lt) ih)

end SimplexInduction

section MinimaxTheorem

private lemma hasStrongDuality_of_isEmpty_right {X A : Type*}
    [ConvexSpace ℝ X] [ConvexSpace ℝ A] [Nonempty X] [IsEmpty A] (L : MinmaxProblem X A) :
    L.HasStrongDuality := by
  rw [MinmaxProblem.hasStrongDuality_def, MinmaxProblem.primalOptVal_def,
    MinmaxProblem.dualOptVal_def]
  have hprimal : ∀ x : X, L.primalVal x = ⊥ := fun x ↦ by
    rw [MinmaxProblem.primalVal_def]
    exact iSup_of_empty _
  simp_rw [hprimal]
  rw [iInf_const, iSup_of_empty]

private lemma exists_addConst_sep {X A : Type*}
    [ConvexSpace ℝ X] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ConvexSpace ℝ A] [TopologicalSpace A] [Nonempty A]
    (L : MinmaxProblem X A) (hcont : Continuous L.payoff) (hnot : ¬ L.HasStrongDuality) :
    ∃ c : ℝ, (L.addConst c).dualOptVal < 0 ∧ (0 : EReal) < (L.addConst c).primalOptVal := by
  have hlt : L.dualOptVal < L.primalOptVal := lt_of_le_of_ne L.weak_duality (Ne.symm hnot)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨x_min, _, hx_ge⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X))
    (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hdual_ne_bot : L.dualOptVal ≠ ⊥ := by
    have h0 : (L.payoff (x_min, a₀) : EReal) ≤ L.dualVal a₀ := by
      rw [MinmaxProblem.dualVal_def]
      exact le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hx_ge (Set.mem_univ x))
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
      (h0.trans (le_iSup (fun a : A ↦ L.dualVal a) a₀)))
  have hdual_ne_top : L.dualOptVal ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
  lift L.dualOptVal to ℝ using ⟨hdual_ne_top, hdual_ne_bot⟩ with d_val hd_val
  have hprimal_ne_bot : L.primalOptVal ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hlt)
  rcases eq_or_ne L.primalOptVal ⊤ with hp_top | hp_ntop
  · refine ⟨-(d_val + 1), ?_, ?_⟩
    · rw [L.addConst_dualOptVal, ← hd_val]
      exact_mod_cast (by linarith : d_val + -(d_val + 1) < 0)
    · rw [L.addConst_primalOptVal, hp_top, EReal.top_add_coe]
      exact EReal.coe_lt_top 0
  · lift L.primalOptVal to ℝ using ⟨hp_ntop, hprimal_ne_bot⟩ with p_val hp_val
    have hdp : d_val < p_val := by exact_mod_cast hlt
    refine ⟨-(d_val + p_val) / 2, ?_, ?_⟩
    · rw [L.addConst_dualOptVal, ← hd_val]
      exact_mod_cast (by linarith : d_val + -(d_val + p_val) / 2 < 0)
    · rw [L.addConst_primalOptVal, ← hp_val]
      exact_mod_cast (by linarith : 0 < p_val + -(d_val + p_val) / 2)

private lemma exists_le_zero_of_simplex {X A : Type*}
    [ConvexSpace ℝ X] [TopologicalSpace X]
    [ConvexSpace ℝ A] [TopologicalSpace A] [TopConvexSpace A]
    (L' : MinmaxProblem X A) (hcont' : Continuous L'.payoff) (hdual' : L'.dualOptVal < 0)
    (hΔ : ∀ n : ℕ, IsSolvablePair X (StdSimplex ℝ (Fin (n + 1))))
    {s : Finset A} (hs_ne : s.Nonempty) :
    ∃ x : X, ∀ a ∈ s, L'.payoff (x, a) ≤ 0 := by
  let n := s.card - 1
  have hn : n + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr hs_ne)
  let eFin : Fin (n + 1) ≃ s := (finCongr hn).trans s.equivFin.symm
  let φ : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 1))) A :=
    StdSimplex.affineMapMk (R := ℝ) fun k ↦ (eFin k).1
  let LΔ : MinmaxProblem X (StdSimplex ℝ (Fin (n + 1))) :=
    { payoff := fun p ↦ L'.payoff (p.1, φ p.2)
      convex_left := fun w ↦ L'.convex_left (φ w)
      concave_right := fun x ↦ (L'.concave_right x).comp_affine φ.isAffineMap }
  have hLΔ_cont : Continuous LΔ.payoff := hcont'.comp (continuous_fst.prodMk
    ((TopConvexSpace.continuous_affine_simplex n φ).comp continuous_snd))
  have hLΔ_sd : LΔ.HasStrongDuality := hΔ n LΔ hLΔ_cont
  have hLΔ_dual : LΔ.dualOptVal ≤ L'.dualOptVal := iSup_le fun w ↦ by
    have hle : LΔ.dualVal w ≤ L'.dualVal (φ w) := by
      rw [MinmaxProblem.dualVal_def, MinmaxProblem.dualVal_def]
    exact hle.trans (le_iSup (fun a : A ↦ L'.dualVal a) (φ w))
  have hLΔ_primal_neg : LΔ.primalOptVal < 0 := by
    rw [hLΔ_sd]; exact lt_of_le_of_lt hLΔ_dual hdual'
  obtain ⟨x_s, hx_s⟩ := iInf_lt_iff.mp hLΔ_primal_neg
  refine ⟨x_s, fun a ha ↦ ?_⟩
  let k : Fin (n + 1) := eFin.symm ⟨a, ha⟩
  have hsingle : φ (StdSimplex.single (R := ℝ) k) = a := by
    rw [StdSimplex.affineMapMk_single]; simp [k]
  have hle_k : (LΔ.payoff (x_s, StdSimplex.single (R := ℝ) k) : EReal) ≤ LΔ.primalVal x_s := by
    rw [MinmaxProblem.primalVal_def]
    exact le_iSup (fun w ↦ (LΔ.payoff (x_s, w) : EReal)) (StdSimplex.single (R := ℝ) k)
  have hlt_0 : (L'.payoff (x_s, a) : EReal) < 0 := by
    rw [← hsingle]; exact lt_of_le_of_lt hle_k hx_s
  exact (EReal.coe_lt_coe_iff.mp hlt_0).le

private lemma nonempty_iInter_of_fip {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : A → Set X) (hS_closed : ∀ a : A, IsClosed (S a))
    (hS_fip : ∀ s : Finset A, (⋂ a ∈ s, S a).Nonempty) :
    (⋂ a : A, S a).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov : (Set.univ : Set X) ⊆ ⋃ a : A, (S a)ᶜ := fun x _ ↦ by
    by_contra hnot_mem
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hnot_mem
    have hx_in : x ∈ ⋂ a : A, S a := Set.mem_iInter.mpr hnot_mem
    rw [hemp] at hx_in; exact hx_in
  obtain ⟨s_fin, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun a : A ↦ (S a)ᶜ) (fun a ↦ (hS_closed a).isOpen_compl) hcov
  obtain ⟨x_fip, hx_fip⟩ := hS_fip s_fin
  have hx_u := hs_cov (Set.mem_univ x_fip)
  simp only [Set.mem_iUnion, Set.mem_compl_iff] at hx_u
  obtain ⟨a, ha_s, ha_not⟩ := hx_u
  exact ha_not (Set.mem_iInter₂.mp hx_fip a ha_s)

/-- **Lemma `efr-002X`**: If $X$ is a compact topological convex space, $A$ is a
topological convex space, at least one of $X$ or $A$ is nonempty, and $(X, \Delta^n)$ is
solvable for every $n \ge 0$, then $(X, A)$ is solvable. -/
theorem isSolvablePair_of_compact_left {X A : Type*}
    [ConvexSpace ℝ X] [TopologicalSpace X] [CompactSpace X]
    [ConvexSpace ℝ A] [TopologicalSpace A] [TopConvexSpace A]
    (hne : Nonempty X ∨ Nonempty A)
    (hΔ : ∀ n : ℕ, IsSolvablePair X (StdSimplex ℝ (Fin (n + 1)))) :
    IsSolvablePair X A := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have hX : Nonempty X := hne.resolve_right (not_nonempty_iff.mpr hA)
    exact fun L _ ↦ hasStrongDuality_of_isEmpty_right L
  intro L hcont
  by_cases hX : IsEmpty X
  · exact hasStrongDuality_of_isEmpty_left L
  rw [not_isEmpty_iff] at hX
  by_contra hnot
  obtain ⟨c, hdual', hprimal'⟩ := exists_addConst_sep L hcont hnot
  let L' := L.addConst c
  have hcont' : Continuous L'.payoff := hcont.add continuous_const
  let X_sub : A → Set X := fun a ↦ {x : X | L'.payoff (x, a) ≤ 0}
  have hX_closed : ∀ a : A, IsClosed (X_sub a) := fun a ↦
    isClosed_le (hcont'.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hX_fip : ∀ s : Finset A, (⋂ a ∈ s, X_sub a).Nonempty := fun s ↦ by
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · obtain ⟨x₀⟩ := hX; exact ⟨x₀, by simp⟩
    · obtain ⟨x_s, hx_s⟩ := exists_le_zero_of_simplex L' hcont' hdual' hΔ hs_ne
      exact ⟨x_s, Set.mem_iInter₂.mpr hx_s⟩
  obtain ⟨xStar, hxStar⟩ := nonempty_iInter_of_fip X_sub hX_closed hX_fip
  have hle_xStar : L'.primalVal xStar ≤ 0 := by
    rw [MinmaxProblem.primalVal_def]
    exact iSup_le fun a ↦ EReal.coe_le_coe_iff.mpr (Set.mem_iInter.mp hxStar a)
  exact not_lt_of_ge ((iInf_le (fun x : X ↦ L'.primalVal x) xStar).trans hle_xStar) hprimal'

/-- **Corollary `efr-002Y`**: If $X$ is a compact topological convex space, $A$ is a
topological convex space, and at least one of $X$ or $A$ is nonempty, then $(X, A)$ is
solvable. -/
theorem isSolvablePair_of_compact_left_general {X A : Type*}
    [ConvexSpace ℝ X] [TopologicalSpace X] [TopConvexSpace X] [CompactSpace X]
    [ConvexSpace ℝ A] [TopologicalSpace A] [TopConvexSpace A]
    (hne : Nonempty X ∨ Nonempty A) :
    IsSolvablePair X A := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have hX : Nonempty X := hne.resolve_right (not_nonempty_iff.mpr hA)
    exact fun L _ ↦ hasStrongDuality_of_isEmpty_right L
  by_cases hX : IsEmpty X
  · exact fun L _ ↦ hasStrongDuality_of_isEmpty_left L
  rw [not_isEmpty_iff] at hX
  have h01_Δ : ∀ n : ℕ, IsSolvablePair (Set.Icc (0 : ℝ) 1) (StdSimplex ℝ (Fin (n + 1))) :=
    isSolvablePair_simplex isSolvablePair_unitInterval
  have h01_X : IsSolvablePair (Set.Icc (0 : ℝ) 1) X :=
    isSolvablePair_of_compact_left (Or.inl inferInstance) h01_Δ
  have hX_01 : IsSolvablePair X (Set.Icc (0 : ℝ) 1) :=
    isSolvablePair_symm h01_X
  have hX_Δ : ∀ n : ℕ, IsSolvablePair X (StdSimplex ℝ (Fin (n + 1))) :=
    isSolvablePair_simplex hX_01
  exact isSolvablePair_of_compact_left hne hX_Δ

/-- **Proposition `efr-002W`**: If $f : E \to B$ is a continuous affine surjection between
compact Hausdorff topological convex spaces, $(B, A)$ is solvable, and $(E_b, A)$ is solvable
for every fiber $E_b = f^{-1}(b)$, then $(E, A)$ is solvable (proved without assuming $f$ is
open via Corollary `efr-002Y`). -/
theorem IsSolvablePair.of_affine_surjection {E B A : Type*}
    [ConvexSpace ℝ E] [TopologicalSpace E] [TopConvexSpace E] [CompactSpace E]
    [ConvexSpace ℝ B] [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [ConvexSpace ℝ A] [TopologicalSpace A] [TopConvexSpace A]
    (f : ConvexSpace.AffineMap ℝ E B) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f)
    (hBA : IsSolvablePair B A)
    (hfib : ∀ b : B, @IsSolvablePair {e : E // f e = b} A
      (fiberConvexSpace f b) _ _ _) :
    IsSolvablePair E A := by
  rcases isEmpty_or_nonempty A with hA | hA
  · by_cases hE : IsEmpty E
    · let hB : IsEmpty B := ⟨fun b ↦ let ⟨e, _⟩ := hf_surj b; hE.false e⟩
      let _ : IsEmpty B := hB
      let L0 : MinmaxProblem B A :=
        { payoff := fun _ ↦ 0
          convex_left := fun a ↦ (hA.false a).elim
          concave_right := fun b ↦ (hB.false b).elim }
      have hsd : L0.HasStrongDuality := hBA L0 continuous_const
      rw [MinmaxProblem.hasStrongDuality_def, MinmaxProblem.primalOptVal_def,
        MinmaxProblem.dualOptVal_def, iInf_of_empty, iSup_of_empty] at hsd
      exact (top_ne_bot hsd).elim
    · have _ : Nonempty E := not_isEmpty_iff.mp hE
      exact fun L _ ↦ hasStrongDuality_of_isEmpty_right L
  · by_cases hE : IsEmpty E
    · exact fun L _ ↦ hasStrongDuality_of_isEmpty_left L
    · have hE' : Nonempty E := not_isEmpty_iff.mp hE
      intro L hL_cont
      by_contra hnot
      obtain ⟨c, hdual', hprimal'⟩ := exists_addConst_sep L hL_cont hnot
      let L' := L.addConst c
      have hcont' : Continuous L'.payoff := hL_cont.add continuous_const
      have hfib_ne : ∀ b : B, Nonempty {e : E // f e = b} := fun b ↦
        let ⟨e, he⟩ := hf_surj b; ⟨⟨e, he⟩⟩
      have hfib_comp : ∀ b : B, CompactSpace {e : E // f e = b} := fun b ↦
        isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hf_cont).isCompact
      let pushVal' : B × A → ℝ := fun ⟨b, a⟩ ↦ ⨅ e : {e : E // f e = b}, L'.payoff (e.1, a)
      have hpush_bdd : ∀ (b : B) (a : A),
          BddBelow (Set.range fun e : {e : E // f e = b} ↦ L'.payoff (e.1, a)) := fun b a ↦ by
        let _ := hfib_comp b
        exact (isCompact_range (hcont'.comp
          (continuous_subtype_val.prodMk continuous_const))).bddBelow
      have hpush_attained : ∀ (b : B) (a : A),
          ∃ e : {e : E // f e = b}, L'.payoff (e.1, a) = pushVal' (b, a) := fun b a ↦ by
        let _ := hfib_ne b; let _ := hfib_comp b
        obtain ⟨e₀, _, he₀⟩ := isCompact_univ.exists_isMinOn
          (Set.univ_nonempty (α := {e : E // f e = b}))
          (hcont'.comp (continuous_subtype_val.prodMk continuous_const)).continuousOn
        exact ⟨e₀, le_antisymm (le_ciInf fun e ↦ he₀ (Set.mem_univ e))
          (ciInf_le (hpush_bdd b a) e₀)⟩
      have hprimal_le : L'.primalOptVal ≤ ⨅ b : B, ⨆ a : A, (pushVal' (b, a) : EReal) := by
        rw [MinmaxProblem.primalOptVal_def]
        refine le_iInf fun b ↦ ?_
        let _ : ConvexSpace ℝ {e : E // f e = b} := fiberConvexSpace f b
        let Lb : MinmaxProblem {e : E // f e = b} A :=
          { payoff := fun p ↦ L'.payoff (p.1.1, p.2)
            convex_left := fun a ↦ (L'.convex_left a).comp_affine
              (isAffineMap_subtypeVal {e : E | f e = b} (isConvexSet_affine_fiber f b))
            concave_right := fun e ↦ L'.concave_right e.1 }
        have hLb_sd : Lb.HasStrongDuality := hfib b Lb
          (hcont'.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        have h_inf_le : (⨅ e : E, L'.primalVal e) ≤ Lb.primalOptVal := by
          rw [MinmaxProblem.primalOptVal_def]
          refine le_iInf fun e ↦ (iInf_le (fun e' : E ↦ L'.primalVal e') e.1).trans_eq ?_
          simp only [MinmaxProblem.primalVal_def, Lb]
        refine h_inf_le.trans ?_
        rw [hLb_sd, MinmaxProblem.dualOptVal_def]
        refine iSup_le fun a ↦ le_trans ?_ (le_iSup (fun a' : A ↦ (pushVal' (b, a') : EReal)) a)
        obtain ⟨e₀, he₀⟩ := hpush_attained b a
        rw [MinmaxProblem.dualVal_def, ← he₀]
        exact iInf_le (fun e : {e : E // f e = b} ↦ (L'.payoff (e.1, a) : EReal)) e₀
      let B_sub : A → Set B := fun a ↦ {b : B | pushVal' (b, a) ≤ 0}
      have hB_closed : ∀ a : A, IsClosed (B_sub a) := fun a ↦ by
        have himg : B_sub a = f '' {e : E | L'.payoff (e, a) ≤ 0} := by
          ext b
          refine ⟨fun hb ↦ ?_, ?_⟩
          · obtain ⟨e₀, he₀⟩ := hpush_attained b a
            exact ⟨e₀.1, by change L'.payoff (e₀.1, a) ≤ 0; rwa [he₀], e₀.2⟩
          · rintro ⟨e, he, rfl⟩
            exact (ciInf_le (hpush_bdd (f e) a) ⟨e, rfl⟩).trans he
        rw [himg]
        have hE_cl : IsClosed {e : E | L'.payoff (e, a) ≤ 0} :=
          isClosed_le (hcont'.comp (continuous_id.prodMk continuous_const)) continuous_const
        exact (hE_cl.isCompact.image hf_cont).isClosed
      have hB_fip : ∀ s : Finset A, (⋂ a ∈ s, B_sub a).Nonempty := fun s ↦ by
        rcases s.eq_empty_or_nonempty with rfl | hs_ne
        · exact ⟨f hE'.some, by simp⟩
        · obtain ⟨x_s, hx_s⟩ := exists_le_zero_of_simplex L' hcont' hdual'
            (fun _ ↦ isSolvablePair_of_compact_left_general (Or.inl hE')) hs_ne
          exact ⟨f x_s, Set.mem_iInter₂.mpr fun a ha ↦
            (ciInf_le (hpush_bdd (f x_s) a) ⟨x_s, rfl⟩).trans (hx_s a ha)⟩
      obtain ⟨bStar, hbStar⟩ := nonempty_iInter_of_fip B_sub hB_closed hB_fip
      have hle_bStar : (⨆ a : A, (pushVal' (bStar, a) : EReal)) ≤ 0 :=
        iSup_le fun a ↦ EReal.coe_le_coe_iff.mpr (Set.mem_iInter.mp hbStar a)
      have hle_opt : L'.primalOptVal ≤ 0 := hprimal_le.trans
        ((iInf_le (fun b : B ↦ ⨆ a : A, (pushVal' (b, a) : EReal)) bStar).trans hle_bStar)
      exact not_lt_of_ge hle_opt hprimal'

/-- **Minimax Theorem (Theorem `efr-001E`)**: If $X \subseteq V$ and $A \subseteq W$ are nonempty
compact convex subsets of real topological vector spaces and $L : X \times A \to \mathbb{R}$ is a
continuous minmax problem, then $L$ satisfies strong duality and admits a Nash equilibrium
$I \to L \otimes L^*$. -/
theorem minimax_theorem_compact_convex {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W]
    {X : Set V} {A : Set W}
    (hX_conv : Convex ℝ X) (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (L : @MinmaxProblem X A (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv))
    (hL_cont : Continuous (@MinmaxProblem.payoff X A
      (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv) L)) :
    @MinmaxProblem.HasStrongDuality X A (convexSpaceOfConvex hX_conv)
      (convexSpaceOfConvex hA_conv) L ∧
      ∃ (xStar : X) (aStar : A),
        @MinmaxProblem.IsNashEquilibrium X A (convexSpaceOfConvex hX_conv)
          (convexSpaceOfConvex hA_conv) L xStar aStar := by
  let _ : ConvexSpace ℝ X := convexSpaceOfConvex hX_conv
  let _ : TopConvexSpace X := topConvexSpaceOfConvex hX_conv
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  let _ : Nonempty X := hX_ne.to_subtype
  let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA_conv
  let _ : TopConvexSpace A := topConvexSpaceOfConvex hA_conv
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
  let _ : Nonempty A := hA_ne.to_subtype
  have hsd : L.HasStrongDuality :=
    isSolvablePair_of_compact_left_general (Or.inl inferInstance) L hL_cont
  refine ⟨hsd, ?_⟩
  let g_sup : X → ℝ := fun x ↦ ⨆ a : A, L.payoff (x, a)
  have hg_sup_bdd : ∀ x : X, BddAbove (Set.range fun a : A ↦ L.payoff (x, a)) := fun x ↦
    (isCompact_range (hL_cont.comp (continuous_const.prodMk continuous_id))).bddAbove
  have hg_sup_att : ∀ x : X, ∃ a : A, L.payoff (x, a) = g_sup x := fun x ↦ by
    obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := A))
      (hL_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨a₀, le_antisymm (le_ciSup (hg_sup_bdd x) a₀) ?_⟩
    exact ciSup_le fun a ↦ ha₀ (Set.mem_univ a)
  have hg_sup_lsc : LowerSemicontinuous g_sup := by
    intro x r hr
    obtain ⟨a₀, ha₀⟩ := hg_sup_att x
    have hlt : r < L.payoff (x, a₀) := ha₀.symm ▸ hr
    have hnhds : {x' : X | r < L.payoff (x', a₀)} ∈ nhds x :=
      (isOpen_lt continuous_const
        (hL_cont.comp (continuous_id.prodMk continuous_const))).mem_nhds hlt
    exact Filter.mem_of_superset hnhds fun x' hx' ↦
      lt_of_lt_of_le hx' (le_ciSup (hg_sup_bdd x') a₀)
  obtain ⟨xStar, _, hxStar_min⟩ :=
    (hg_sup_lsc.lowerSemicontinuousOn Set.univ).exists_isMinOn
      (Set.univ_nonempty (α := X)) isCompact_univ
  let g_inf : A → ℝ := fun a ↦ ⨅ x : X, L.payoff (x, a)
  have hg_inf_bdd : ∀ a : A, BddBelow (Set.range fun x : X ↦ L.payoff (x, a)) := fun a ↦
    (isCompact_range (hL_cont.comp (continuous_id.prodMk continuous_const))).bddBelow
  have hg_inf_att : ∀ a : A, ∃ x : X, L.payoff (x, a) = g_inf a := fun a ↦ by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X))
      (hL_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    refine ⟨x₀, le_antisymm ?_ (ciInf_le (hg_inf_bdd a) x₀)⟩
    exact le_ciInf fun x ↦ hx₀ (Set.mem_univ x)
  have hg_inf_usc : UpperSemicontinuous g_inf := by
    intro a r hr
    obtain ⟨x₀, hx₀⟩ := hg_inf_att a
    have hlt : L.payoff (x₀, a) < r := hx₀.symm ▸ hr
    have hnhds : {a' : A | L.payoff (x₀, a') < r} ∈ nhds a :=
      (isOpen_lt (hL_cont.comp (continuous_const.prodMk continuous_id))
        continuous_const).mem_nhds hlt
    exact Filter.mem_of_superset hnhds fun a' ha' ↦
      lt_of_le_of_lt (ciInf_le (hg_inf_bdd a') x₀) ha'
  obtain ⟨aStar, _, haStar_max⟩ :=
    (hg_inf_usc.upperSemicontinuousOn Set.univ).exists_isMaxOn
      (Set.univ_nonempty (α := A)) isCompact_univ
  have hprimal_xStar : L.primalVal xStar = L.primalOptVal := by
    refine le_antisymm ?_ (iInf_le (fun x : X ↦ L.primalVal x) xStar)
    refine le_iInf fun x ↦ ?_
    rw [L.primalVal_eq_coe_of_bddAbove (hg_sup_bdd xStar),
      L.primalVal_eq_coe_of_bddAbove (hg_sup_bdd x)]
    exact EReal.coe_le_coe_iff.mpr (hxStar_min (Set.mem_univ x))
  have hdual_aStar : L.dualVal aStar = L.dualOptVal := by
    refine le_antisymm (le_iSup (fun a : A ↦ L.dualVal a) aStar) ?_
    refine iSup_le fun a ↦ ?_
    rw [L.dualVal_eq_coe_of_bddBelow (hg_inf_bdd a),
      L.dualVal_eq_coe_of_bddBelow (hg_inf_bdd aStar)]
    exact EReal.coe_le_coe_iff.mpr (haStar_max (Set.mem_univ a))
  refine ⟨xStar, aStar, fun x a ↦ ?_⟩
  have h1 : (L.payoff (xStar, a) : EReal) ≤ L.primalVal xStar := by
    rw [MinmaxProblem.primalVal_def]
    exact le_iSup (fun a' : A ↦ (L.payoff (xStar, a') : EReal)) a
  have h2 : L.dualVal aStar ≤ (L.payoff (x, aStar) : EReal) := by
    rw [MinmaxProblem.dualVal_def]
    exact iInf_le (fun x' : X ↦ (L.payoff (x', aStar) : EReal)) x
  rw [hprimal_xStar, hsd, ← hdual_aStar] at h1
  exact EReal.coe_le_coe_iff.mp (h1.trans h2)

/-- **Minimax Theorem, categorical state form (Theorem `efr-001E`)**: Under the hypotheses of
`minimax_theorem_compact_convex`, strong duality holds for $L$ and there exists a state
$I \to L \otimes L^*$. -/
theorem minimax_theorem_compact_convex_state {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W]
    {X : Set V} {A : Set W}
    (hX_conv : Convex ℝ X) (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (L : @MinmaxProblem X A (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv))
    (hL_cont : Continuous (@MinmaxProblem.payoff X A
      (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv) L)) :
    @MinmaxProblem.HasStrongDuality X A (convexSpaceOfConvex hX_conv)
      (convexSpaceOfConvex hA_conv) L ∧
      Nonempty (@MinmaxHom Unit Unit (X × A) (A × X)
        _ _
        (@Prod.instConvexSpace ℝ _ _ _ X A
          (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv))
        (@Prod.instConvexSpace ℝ _ _ _ A X
          (convexSpaceOfConvex hA_conv) (convexSpaceOfConvex hX_conv))
        MinmaxProblem.unitProblem
        (@MinmaxProblem.tensorProd X A A X
          (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv)
          (convexSpaceOfConvex hA_conv) (convexSpaceOfConvex hX_conv)
          L (@MinmaxProblem.flipDual X A
            (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv) L))) := by
  obtain ⟨hsd, hne⟩ :=
    minimax_theorem_compact_convex hX_conv hX_comp hX_ne hA_conv hA_comp hA_ne L hL_cont
  exact ⟨hsd, (@MinmaxProblem.exists_isNashEquilibrium_iff_state X A
    (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv) L).mp hne⟩

/-- Non-degenerate witness for the Minimax Theorem (Theorem `efr-001E`): on the compact convex
intervals $X = [0, 2] \subseteq \mathbb{R}$ and $A = [0, 2] \subseteq \mathbb{R}$ with the
strictly convex-concave payoff $L(x, a) = (x - 1)^2 + (x - 1)(a - 1) - (a - 1)^2 + 3$,
`minimax_theorem_compact_convex` and `minimax_theorem_compact_convex_state` yield strong duality
with $(L^+)^- = (L^-)^+ = 3$, a Nash equilibrium $(x^*, a^*) = (1, 1)$, and a state
$I \to L \otimes L^*$. -/
theorem minimax_theorem_nondegenerate_witness :
    let X : Set ℝ := Set.Icc (0 : ℝ) 2
    let A : Set ℝ := Set.Icc (0 : ℝ) 2
    have hX_conv : Convex ℝ X := convex_Icc (0 : ℝ) 2
    have hA_conv : Convex ℝ A := convex_Icc (0 : ℝ) 2
    let _ : ConvexSpace ℝ X := convexSpaceOfConvex hX_conv
    let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA_conv
    ∃ (L : @MinmaxProblem X A (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv)),
      Continuous L.payoff ∧
      L.HasStrongDuality ∧
      L.primalOptVal = (3 : EReal) ∧
      L.dualOptVal = (3 : EReal) ∧
      (∃ (xStar : X) (aStar : A), L.IsNashEquilibrium xStar aStar) ∧
      Nonempty (@MinmaxHom Unit Unit (X × A) (A × X)
        _ _
        (@Prod.instConvexSpace ℝ _ _ _ X A
          (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv))
        (@Prod.instConvexSpace ℝ _ _ _ A X
          (convexSpaceOfConvex hA_conv) (convexSpaceOfConvex hX_conv))
        MinmaxProblem.unitProblem
        (@MinmaxProblem.tensorProd X A A X
          (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv)
          (convexSpaceOfConvex hA_conv) (convexSpaceOfConvex hX_conv)
          L (@MinmaxProblem.flipDual X A
            (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv) L))) := by
  let X : Set ℝ := Set.Icc (0 : ℝ) 2
  let A : Set ℝ := Set.Icc (0 : ℝ) 2
  have hX_conv : Convex ℝ X := convex_Icc (0 : ℝ) 2
  have hX_comp : IsCompact X := isCompact_Icc
  have hX_ne : X.Nonempty := ⟨1, zero_le_one, by norm_num⟩
  have hA_conv : Convex ℝ A := convex_Icc (0 : ℝ) 2
  have hA_comp : IsCompact A := isCompact_Icc
  have hA_ne : A.Nonempty := ⟨1, zero_le_one, by norm_num⟩
  let _ : ConvexSpace ℝ X := convexSpaceOfConvex hX_conv
  let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA_conv
  let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
  have hvalX : IsAffineMap ℝ (Subtype.val : X → ℝ) :=
    isAffineMap_subtypeVal X (IsConvexSet.of_convexCombPair_mem (K := ℝ)
      fun c d hc hd hcd u hu w hw ↦ by
        rw [convexCombPair_eq_sum]
        exact hX_conv hu hw hc hd hcd)
  have hvalA : IsAffineMap ℝ (Subtype.val : A → ℝ) :=
    isAffineMap_subtypeVal A (IsConvexSet.of_convexCombPair_mem (K := ℝ)
      fun c d hc hd hcd u hu w hw ↦ by
        rw [convexCombPair_eq_sum]
        exact hA_conv hu hw hc hd hcd)
  let L : @MinmaxProblem X A (convexSpaceOfConvex hX_conv) (convexSpaceOfConvex hA_conv) :=
    { payoff := fun p ↦
        (p.1.1 - 1) ^ 2 + (p.1.1 - 1) * (p.2.1 - 1) - (p.2.1 - 1) ^ 2 + 3
      convex_left := fun a x₁ x₂ θ h0 h1 ↦ by
        dsimp only
        have hcomb : ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
            x₁ x₂ : X) : ℝ) = θ * x₁.1 + (1 - θ) * x₂.1 := by
          rw [hvalX.map_convexCombPair, convexCombPair_eq_sum (x := (x₁ : ℝ))]
          simp only [smul_eq_mul]
        rw [hcomb]
        have hsq : 0 ≤ θ * (1 - θ) * (x₁.1 - x₂.1) ^ 2 :=
          mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (x₁.1 - x₂.1))
        have hid : θ * ((x₁.1 - 1) ^ 2 + (x₁.1 - 1) * (a.1 - 1) - (a.1 - 1) ^ 2 + 3) +
            (1 - θ) * ((x₂.1 - 1) ^ 2 + (x₂.1 - 1) * (a.1 - 1) - (a.1 - 1) ^ 2 + 3) -
            ((θ * x₁.1 + (1 - θ) * x₂.1 - 1) ^ 2 +
              (θ * x₁.1 + (1 - θ) * x₂.1 - 1) * (a.1 - 1) - (a.1 - 1) ^ 2 + 3) =
            θ * (1 - θ) * (x₁.1 - x₂.1) ^ 2 := by ring
        linarith
      concave_right := fun x ↦ by
        rw [isConcaveFn_iff]
        intro a₁ a₂ θ h0 h1
        dsimp only
        have hcomb : ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
            a₁ a₂ : A) : ℝ) = θ * a₁.1 + (1 - θ) * a₂.1 := by
          rw [hvalA.map_convexCombPair, convexCombPair_eq_sum (x := (a₁ : ℝ))]
          simp only [smul_eq_mul]
        rw [hcomb]
        have hsq : 0 ≤ θ * (1 - θ) * (a₁.1 - a₂.1) ^ 2 :=
          mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a₁.1 - a₂.1))
        have hid : ((x.1 - 1) ^ 2 + (x.1 - 1) * (θ * a₁.1 + (1 - θ) * a₂.1 - 1) -
            (θ * a₁.1 + (1 - θ) * a₂.1 - 1) ^ 2 + 3) -
            (θ * ((x.1 - 1) ^ 2 + (x.1 - 1) * (a₁.1 - 1) - (a₁.1 - 1) ^ 2 + 3) +
            (1 - θ) * ((x.1 - 1) ^ 2 + (x.1 - 1) * (a₂.1 - 1) - (a₂.1 - 1) ^ 2 + 3)) =
            θ * (1 - θ) * (a₁.1 - a₂.1) ^ 2 := by ring
        linarith }
  have h1 : Continuous fun p : X × A ↦ p.1.1 := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : X × A ↦ p.2.1 := continuous_subtype_val.comp continuous_snd
  have hL_cont : Continuous L.payoff :=
    ((((h1.sub continuous_const).pow 2).add
      ((h1.sub continuous_const).mul (h2.sub continuous_const))).sub
      ((h2.sub continuous_const).pow 2)).add continuous_const
  obtain ⟨hsd, hne⟩ :=
    minimax_theorem_compact_convex hX_conv hX_comp hX_ne hA_conv hA_comp hA_ne L hL_cont
  obtain ⟨_, hstate⟩ :=
    minimax_theorem_compact_convex_state hX_conv hX_comp hX_ne hA_conv hA_comp hA_ne L hL_cont
  let x₁ : X := ⟨1, zero_le_one, by norm_num⟩
  let a₁ : A := ⟨1, zero_le_one, by norm_num⟩
  have hsaddle : L.IsNashEquilibrium x₁ a₁ := by
    intro x a
    dsimp only [L, x₁, a₁]
    have hxsq : 0 ≤ (x.1 - 1) ^ 2 := sq_nonneg (x.1 - 1)
    have hasq : 0 ≤ (a.1 - 1) ^ 2 := sq_nonneg (a.1 - 1)
    linarith
  have hval11 : L.payoff (x₁, a₁) = 3 := by
    dsimp [L, x₁, a₁]
    norm_num
  have hprimal_le : L.primalOptVal ≤ (3 : EReal) := by
    refine (iInf_le (fun x : X ↦ L.primalVal x) x₁).trans ?_
    rw [MinmaxProblem.primalVal_def]
    refine iSup_le fun a ↦ EReal.coe_le_coe_iff.mpr ?_
    have hle := hsaddle x₁ a
    rwa [hval11] at hle
  have hdual_ge : (3 : EReal) ≤ L.dualOptVal := by
    refine le_trans ?_ (le_iSup (fun a : A ↦ L.dualVal a) a₁)
    rw [MinmaxProblem.dualVal_def]
    refine le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    have hle := hsaddle x a₁
    rwa [hval11] at hle
  have hprimal_eq : L.primalOptVal = (3 : EReal) :=
    le_antisymm hprimal_le (hdual_ge.trans L.weak_duality)
  have hdual_eq : L.dualOptVal = (3 : EReal) :=
    le_antisymm (L.weak_duality.trans hprimal_le) hdual_ge
  exact ⟨L, hL_cont, hsd, hprimal_eq, hdual_eq, hne, hstate⟩

end MinimaxTheorem

section SeparatingHyperplane

/-- **Separating Hyperplane Theorem, compact case (Theorem `efr-002Z`)**: If
$X, Y \subset \mathbb{R}^k$ are disjoint, compact, convex subsets, then there exist
$v \in \overline{B(0, 1)} \subseteq \mathbb{R}^k$ and $\alpha \in \mathbb{R}$ such that
$\langle v, x \rangle + \alpha < 0 < \langle v, y \rangle + \alpha$
for all $x \in X$ and $y \in Y$. -/
theorem separating_hyperplane_compact (k : ℕ)
    {X Y : Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Disjoint X Y)
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y) :
    ∃ (v : EuclideanSpace ℝ (Fin k)) (α : ℝ),
      ‖v‖ ≤ 1 ∧
      (∀ x ∈ X, inner ℝ v x + α < 0) ∧
      (∀ y ∈ Y, 0 < inner ℝ v y + α) := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · exact ⟨0, 1, by simp, by simp, by intro y _; simp⟩
  rcases Y.eq_empty_or_nonempty with rfl | hY_ne
  · exact ⟨0, -1, by simp, by intro x _; simp, by simp⟩
  let _ : ConvexSpace ℝ (EuclideanSpace ℝ (Fin k)) := ConvexSpace.ofModule
  let _ : IsModuleConvexSpace ℝ (EuclideanSpace ℝ (Fin k)) := IsModuleConvexSpace.of_module
  let B : Set (EuclideanSpace ℝ (Fin k)) := Metric.closedBall 0 1
  have hB_comp : IsCompact B := isCompact_closedBall 0 1
  have hB_conv : Convex ℝ B := convex_closedBall 0 1
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let XY : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) := X ×ˢ Y
  have hXY_comp : IsCompact XY := hX_comp.prod hY_comp
  have hXY_conv : Convex ℝ XY := hX_conv.prod hY_conv
  have hXY_ne : XY.Nonempty := hX_ne.prod hY_ne
  let _ : ConvexSpace ℝ XY := convexSpaceOfConvex hXY_conv
  let _ : ConvexSpace ℝ B := convexSpaceOfConvex hB_conv
  let L : MinmaxProblem XY B :=
    { payoff := fun p ↦ inner ℝ p.2.1 (p.1.1.2 - p.1.1.1)
      convex_left := fun v p₁ p₂ θ h0 h1 ↦ by
        dsimp only
        let _ : ConvexSpace ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
          ConvexSpace.ofModule
        have hval := isAffineMap_subtypeVal XY
          (IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu w hw ↦ by
            rw [convexCombPair_eq_sum]
            exact hXY_conv hu hw hc hd hcd)
        have hmap := hval.map_convexCombPair h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) p₁ p₂
        rw [hmap, convexCombPair_eq_sum
          (x := (p₁ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)))]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
        have hlin : (θ • p₁.1.2 + (1 - θ) • p₂.1.2) - (θ • p₁.1.1 + (1 - θ) • p₂.1.1) =
            θ • (p₁.1.2 - p₁.1.1) + (1 - θ) • (p₂.1.2 - p₂.1.1) := by module
        rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
      concave_right := fun p ↦ by
        rw [isConcaveFn_iff]
        intro v₁ v₂ θ h0 h1
        dsimp only
        have hval := isAffineMap_subtypeVal B
          (IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu w hw ↦ by
            rw [convexCombPair_eq_sum]
            exact hB_conv hu hw hc hd hcd)
        have hmap : ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
            v₁ v₂ : B) : EuclideanSpace ℝ (Fin k)) =
            convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
              (v₁ : EuclideanSpace ℝ (Fin k)) (v₂ : EuclideanSpace ℝ (Fin k)) :=
          hval.map_convexCombPair h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) v₁ v₂
        rw [hmap, convexCombPair_eq_sum (x := (v₁ : EuclideanSpace ℝ (Fin k)))]
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp }
  have hL_cont : Continuous L.payoff := by
    have hsub : Continuous fun p : XY × B ↦ p.1.1.2 - p.1.1.1 :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).sub
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    have hv : Continuous fun p : XY × B ↦ p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact hv.inner hsub
  obtain ⟨_, xyStar, vStar, heq⟩ :=
    minimax_theorem_compact_convex hXY_conv hXY_comp hXY_ne hB_conv hB_comp hB_ne L hL_cont
  let xStar := xyStar.1.1
  let yStar := xyStar.1.2
  have hne : yStar - xStar ≠ 0 := by
    intro h0
    have heq_xy : yStar = xStar := sub_eq_zero.mp h0
    have hmemY : yStar ∈ Y := xyStar.2.2
    rw [heq_xy] at hmemY
    exact Set.disjoint_left.mp hdisj xyStar.2.1 hmemY
  have hnorm_pos : 0 < ‖yStar - xStar‖ := norm_pos_iff.mpr hne
  let v_dir : EuclideanSpace ℝ (Fin k) := (‖yStar - xStar‖)⁻¹ • (yStar - xStar)
  have hv_dir_mem : v_dir ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  have hdir_pos : 0 < inner ℝ v_dir (yStar - xStar) := by
    dsimp [v_dir]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    positivity
  have hδ_pos : 0 < inner ℝ vStar.1 (yStar - xStar) := by
    have h1 := heq xyStar ⟨v_dir, hv_dir_mem⟩
    dsimp [L] at h1
    exact lt_of_lt_of_le hdir_pos h1
  have hδ_sub : 0 < inner ℝ vStar.1 yStar - inner ℝ vStar.1 xStar := by
    rwa [← inner_sub_right]
  let α : ℝ := -(inner ℝ vStar.1 yStar + inner ℝ vStar.1 xStar) / 2
  have hvStar_norm : ‖vStar.1‖ ≤ 1 := by
    have hv := vStar.2
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact hv
  refine ⟨vStar.1, α, hvStar_norm, ?_, ?_⟩
  · intro x hx
    have h2 := heq ⟨(x, yStar), hx, xyStar.2.2⟩ vStar
    dsimp [L] at h2
    rw [inner_sub_right, inner_sub_right] at h2
    have hle : inner ℝ vStar.1 x ≤ inner ℝ vStar.1 xStar := by linarith
    dsimp [α]
    linarith
  · intro y hy
    have h2 := heq ⟨(xStar, y), xyStar.2.1, hy⟩ vStar
    dsimp [L] at h2
    rw [inner_sub_right, inner_sub_right] at h2
    have hge : inner ℝ vStar.1 yStar ≤ inner ℝ vStar.1 y := by linarith
    dsimp [α]
    linarith

/-- **Separating Hyperplane Theorem, general case (Theorem `efr-0030`)**:
If $X, Y \subseteq \mathbb{R}^k$ are disjoint convex subsets, then there exist
$v \in \mathbb{R}^k$ and $\alpha \in \mathbb{R}$ such that
$\langle v, x \rangle + \alpha \le 0 \le \langle v, y \rangle + \alpha$
for all $x \in X$ and $y \in Y$. -/
theorem separating_hyperplane_general (k : ℕ)
    {X Y : Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Disjoint X Y) (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y) :
    ∃ (v : EuclideanSpace ℝ (Fin k)) (α : ℝ),
      (∀ x ∈ X, inner ℝ v x + α ≤ 0) ∧
      (∀ y ∈ Y, 0 ≤ inner ℝ v y + α) := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · exact ⟨0, 0, by simp, by simp⟩
  rcases Y.eq_empty_or_nonempty with rfl | hY_ne
  · exact ⟨0, 0, by simp, by simp⟩
  let _ : Nonempty X := hX_ne.to_subtype
  let _ : Nonempty Y := hY_ne.to_subtype
  obtain ⟨seqX, hseqX_dense⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨seqY, hseqY_dense⟩ := TopologicalSpace.exists_dense_seq Y
  let K : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i ↦
    convexHull ℝ (Finset.image (fun j : Fin (i + 1) ↦ (seqX j.1).1) Finset.univ)
  let Lset : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i ↦
    convexHull ℝ (Finset.image (fun j : Fin (i + 1) ↦ (seqY j.1).1) Finset.univ)
  have hK_sub : ∀ i : ℕ, K i ⊆ X := fun i ↦
    convexHull_min (fun _ hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
      exact (seqX j.1).2) hX_conv
  have hL_sub : ∀ i : ℕ, Lset i ⊆ Y := fun i ↦
    convexHull_min (fun _ hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
      exact (seqY j.1).2) hY_conv
  have hKL_step : ∀ i : ℕ, ∃ v : EuclideanSpace ℝ (Fin k),
      ‖v‖ ≤ 1 ∧ (∀ x ∈ K i, ∀ y ∈ Lset i, inner ℝ v x < inner ℝ v y) := by
    intro i
    have hKi_comp : IsCompact (K i) := (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)
    have hLi_comp : IsCompact (Lset i) := (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨v, α, hv, hx, hy⟩ := separating_hyperplane_compact k
      (hdisj.mono (hK_sub i) (hL_sub i))
      hKi_comp (convex_convexHull ℝ _)
      hLi_comp (convex_convexHull ℝ _)
    exact ⟨v, hv, fun x hxK y hyL ↦ by linarith [hx x hxK, hy y hyL]⟩
  choose v_seq hv_norm hv_sep using hKL_step
  have hball_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨vStar, _, φ, hφ_mono, hv_tendsto⟩ := hball_comp.tendsto_subseq fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv_norm i
  have h_dense_ineq : ∀ (m n : ℕ), inner ℝ vStar (seqX m).1 ≤ inner ℝ vStar (seqY n).1 := by
    intro m n
    have hcont_m : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦ inner ℝ v (seqX m).1 :=
      Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
    have hcont_n : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦ inner ℝ v (seqY n).1 :=
      Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
    refine le_of_tendsto_of_tendsto
      (hcont_m.continuousAt.tendsto.comp hv_tendsto)
      (hcont_n.continuousAt.tendsto.comp hv_tendsto)
      ?_
    refine Filter.eventually_atTop.mpr ⟨max m n, fun j hj ↦ ?_⟩
    have hφj : max m n ≤ φ j := le_trans hj (hφ_mono.id_le j)
    have hm_mem : (seqX m).1 ∈ K (φ j) := subset_convexHull ℝ _
      (Finset.mem_image.mpr ⟨⟨m, Nat.lt_succ_of_le ((le_max_left m n).trans hφj)⟩,
        Finset.mem_univ _, rfl⟩)
    have hn_mem : (seqY n).1 ∈ Lset (φ j) := subset_convexHull ℝ _
      (Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_of_le ((le_max_right m n).trans hφj)⟩,
        Finset.mem_univ _, rfl⟩)
    exact (hv_sep (φ j) _ hm_mem _ hn_mem).le
  have hXY_ineq : ∀ x ∈ X, ∀ y ∈ Y, inner ℝ vStar x ≤ inner ℝ vStar y := by
    intro x hx y hy
    have h_x_seqY : ∀ n : ℕ, inner ℝ vStar x ≤ inner ℝ vStar (seqY n).1 := by
      intro n
      have hcl : (⟨x, hx⟩ : X) ∈ closure (Set.range seqX) := hseqX_dense ⟨x, hx⟩
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨u, hu_mem, hu_lim⟩ := hcl
      have hu_val : Tendsto (fun i ↦ (u i).1) atTop (nhds x) :=
        continuous_subtype_val.continuousAt.tendsto.comp hu_lim
      have hcont_v : Continuous fun z : EuclideanSpace ℝ (Fin k) ↦ inner ℝ vStar z :=
        Continuous.inner (𝕜 := ℝ) continuous_const continuous_id
      refine le_of_tendsto_of_tendsto
        (hcont_v.continuousAt.tendsto.comp hu_val)
        tendsto_const_nhds
        (Filter.Eventually.of_forall fun i ↦ ?_)
      dsimp only [Function.comp_apply]
      obtain ⟨m, hm⟩ := hu_mem i
      rw [← hm]
      exact h_dense_ineq m n
    have hclY : (⟨y, hy⟩ : Y) ∈ closure (Set.range seqY) := hseqY_dense ⟨y, hy⟩
    rw [mem_closure_iff_seq_limit] at hclY
    obtain ⟨w, hw_mem, hw_lim⟩ := hclY
    have hw_val : Tendsto (fun i ↦ (w i).1) atTop (nhds y) :=
      continuous_subtype_val.continuousAt.tendsto.comp hw_lim
    have hcont_v : Continuous fun z : EuclideanSpace ℝ (Fin k) ↦ inner ℝ vStar z :=
      Continuous.inner (𝕜 := ℝ) continuous_const continuous_id
    refine le_of_tendsto_of_tendsto
      tendsto_const_nhds
      (hcont_v.continuousAt.tendsto.comp hw_val)
      (Filter.Eventually.of_forall fun i ↦ ?_)
    dsimp only [Function.comp_apply]
    obtain ⟨n, hn⟩ := hw_mem i
    rw [← hn]
    exact h_x_seqY n
  let S : Set ℝ := Set.range fun x : X ↦ inner ℝ vStar x.1
  have hS_ne : S.Nonempty := ⟨inner ℝ vStar hX_ne.some, ⟨hX_ne.some, hX_ne.some_mem⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨y₀, hy₀⟩ := hY_ne
    refine ⟨inner ℝ vStar y₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hXY_ineq x.1 x.2 y₀ hy₀
  let α : ℝ := -sSup S
  refine ⟨vStar, α, ?_, ?_⟩
  · intro x hx
    have hle : inner ℝ vStar x ≤ sSup S := le_csSup hS_bdd ⟨⟨x, hx⟩, rfl⟩
    dsimp [α]
    linarith
  · intro y hy
    have hge : sSup S ≤ inner ℝ vStar y := csSup_le hS_ne (by
      rintro _ ⟨x, rfl⟩
      exact hXY_ineq x.1 x.2 y hy)
    dsimp [α]
    linarith

/-- **Separating Hyperplane Theorem, general case with unit normal (Theorem `efr-0030`)**:
If $X, Y \subseteq \mathbb{R}^k$ are nonempty disjoint convex subsets, then there exist
$v \in \mathbb{R}^k$ with $\|v\| = 1$ (in particular $v \ne 0$) and $\alpha \in \mathbb{R}$
such that $\langle v, x \rangle + \alpha \le 0 \le \langle v, y \rangle + \alpha$ for all
$x \in X$ and $y \in Y$. -/
theorem separating_hyperplane_general_ne_zero (k : ℕ)
    {X Y : Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Disjoint X Y) (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) :
    ∃ (v : EuclideanSpace ℝ (Fin k)) (α : ℝ),
      ‖v‖ = 1 ∧
      (∀ x ∈ X, inner ℝ v x + α ≤ 0) ∧
      (∀ y ∈ Y, 0 ≤ inner ℝ v y + α) := by
  let _ : Nonempty X := hX_ne.to_subtype
  let _ : Nonempty Y := hY_ne.to_subtype
  obtain ⟨seqX, hseqX_dense⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨seqY, hseqY_dense⟩ := TopologicalSpace.exists_dense_seq Y
  let K : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i ↦
    convexHull ℝ (Finset.image (fun j : Fin (i + 1) ↦ (seqX j.1).1) Finset.univ)
  let Lset : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i ↦
    convexHull ℝ (Finset.image (fun j : Fin (i + 1) ↦ (seqY j.1).1) Finset.univ)
  have hK_sub : ∀ i : ℕ, K i ⊆ X := fun i ↦
    convexHull_min (fun _ hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
      exact (seqX j.1).2) hX_conv
  have hL_sub : ∀ i : ℕ, Lset i ⊆ Y := fun i ↦
    convexHull_min (fun _ hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
      exact (seqY j.1).2) hY_conv
  have hKL_step : ∀ i : ℕ, ∃ w : EuclideanSpace ℝ (Fin k),
      ‖w‖ = 1 ∧ (∀ x ∈ K i, ∀ y ∈ Lset i, inner ℝ w x < inner ℝ w y) := by
    intro i
    have hKi_comp : IsCompact (K i) := (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)
    have hLi_comp : IsCompact (Lset i) := (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨v, α, _, hx, hy⟩ := separating_hyperplane_compact k
      (hdisj.mono (hK_sub i) (hL_sub i))
      hKi_comp (convex_convexHull ℝ _)
      hLi_comp (convex_convexHull ℝ _)
    have hx0_mem : (seqX 0).1 ∈ K i := subset_convexHull ℝ _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    have hy0_mem : (seqY 0).1 ∈ Lset i := subset_convexHull ℝ _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    have hv_ne : v ≠ 0 := by
      rintro rfl
      have hx0 := hx (seqX 0).1 hx0_mem
      have hy0 := hy (seqY 0).1 hy0_mem
      simp only [inner_zero_left, zero_add] at hx0 hy0
      linarith
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let w : EuclideanSpace ℝ (Fin k) := (‖v‖)⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    refine ⟨w, hw_norm, fun x hxK y hyL ↦ ?_⟩
    have hv_lt : inner ℝ v x < inner ℝ v y := by linarith [hx x hxK, hy y hyL]
    dsimp [w]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    exact mul_lt_mul_of_pos_left hv_lt (inv_pos.mpr hnorm_pos)
  choose w_seq hw_norm hw_sep using hKL_step
  have hsphere_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨vStar, hvStar_mem, φ, hφ_mono, hv_tendsto⟩ := hsphere_comp.tendsto_subseq fun i ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hw_norm i
  have hvStar_norm : ‖vStar‖ = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hvStar_mem
    exact hvStar_mem
  have h_dense_ineq : ∀ (m n : ℕ), inner ℝ vStar (seqX m).1 ≤ inner ℝ vStar (seqY n).1 := by
    intro m n
    have hcont_m : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦ inner ℝ v (seqX m).1 :=
      Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
    have hcont_n : Continuous fun v : EuclideanSpace ℝ (Fin k) ↦ inner ℝ v (seqY n).1 :=
      Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
    refine le_of_tendsto_of_tendsto
      (hcont_m.continuousAt.tendsto.comp hv_tendsto)
      (hcont_n.continuousAt.tendsto.comp hv_tendsto)
      ?_
    refine Filter.eventually_atTop.mpr ⟨max m n, fun j hj ↦ ?_⟩
    have hφj : max m n ≤ φ j := le_trans hj (hφ_mono.id_le j)
    have hm_mem : (seqX m).1 ∈ K (φ j) := subset_convexHull ℝ _
      (Finset.mem_image.mpr ⟨⟨m, Nat.lt_succ_of_le ((le_max_left m n).trans hφj)⟩,
        Finset.mem_univ _, rfl⟩)
    have hn_mem : (seqY n).1 ∈ Lset (φ j) := subset_convexHull ℝ _
      (Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_of_le ((le_max_right m n).trans hφj)⟩,
        Finset.mem_univ _, rfl⟩)
    exact (hw_sep (φ j) _ hm_mem _ hn_mem).le
  have hXY_ineq : ∀ x ∈ X, ∀ y ∈ Y, inner ℝ vStar x ≤ inner ℝ vStar y := by
    intro x hx y hy
    have h_x_seqY : ∀ n : ℕ, inner ℝ vStar x ≤ inner ℝ vStar (seqY n).1 := by
      intro n
      have hcl : (⟨x, hx⟩ : X) ∈ closure (Set.range seqX) := hseqX_dense ⟨x, hx⟩
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨u, hu_mem, hu_lim⟩ := hcl
      have hu_val : Tendsto (fun i ↦ (u i).1) atTop (nhds x) :=
        continuous_subtype_val.continuousAt.tendsto.comp hu_lim
      have hcont_v : Continuous fun z : EuclideanSpace ℝ (Fin k) ↦ inner ℝ vStar z :=
        Continuous.inner (𝕜 := ℝ) continuous_const continuous_id
      refine le_of_tendsto_of_tendsto
        (hcont_v.continuousAt.tendsto.comp hu_val)
        tendsto_const_nhds
        (Filter.Eventually.of_forall fun i ↦ ?_)
      dsimp only [Function.comp_apply]
      obtain ⟨m, hm⟩ := hu_mem i
      rw [← hm]
      exact h_dense_ineq m n
    have hclY : (⟨y, hy⟩ : Y) ∈ closure (Set.range seqY) := hseqY_dense ⟨y, hy⟩
    rw [mem_closure_iff_seq_limit] at hclY
    obtain ⟨w, hw_mem, hw_lim⟩ := hclY
    have hw_val : Tendsto (fun i ↦ (w i).1) atTop (nhds y) :=
      continuous_subtype_val.continuousAt.tendsto.comp hw_lim
    have hcont_v : Continuous fun z : EuclideanSpace ℝ (Fin k) ↦ inner ℝ vStar z :=
      Continuous.inner (𝕜 := ℝ) continuous_const continuous_id
    refine le_of_tendsto_of_tendsto
      tendsto_const_nhds
      (hcont_v.continuousAt.tendsto.comp hw_val)
      (Filter.Eventually.of_forall fun i ↦ ?_)
    dsimp only [Function.comp_apply]
    obtain ⟨n, hn⟩ := hw_mem i
    rw [← hn]
    exact h_x_seqY n
  let S : Set ℝ := Set.range fun x : X ↦ inner ℝ vStar x.1
  have hS_ne : S.Nonempty := ⟨inner ℝ vStar hX_ne.some, ⟨hX_ne.some, hX_ne.some_mem⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨y₀, hy₀⟩ := hY_ne
    refine ⟨inner ℝ vStar y₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hXY_ineq x.1 x.2 y₀ hy₀
  let α : ℝ := -sSup S
  refine ⟨vStar, α, hvStar_norm, ?_, ?_⟩
  · intro x hx
    have hle : inner ℝ vStar x ≤ sSup S := le_csSup hS_bdd ⟨⟨x, hx⟩, rfl⟩
    dsimp [α]
    linarith
  · intro y hy
    have hge : sSup S ≤ inner ℝ vStar y := csSup_le hS_ne (by
      rintro _ ⟨x, rfl⟩
      exact hXY_ineq x.1 x.2 y hy)
    dsimp [α]
    linarith

/-- Non-degenerate witness for the compact and general Separating Hyperplane Theorems
(Theorems `efr-002Z` and `efr-0030`) in $\mathbb{R}^2$: for the disjoint nonempty compact convex
closed unit balls $X = \overline{B(0, 1)}$ and $Y = \overline{B((3, 0), 1)}$ in
`EuclideanSpace ℝ (Fin 2)`, `separating_hyperplane_compact` and
`separating_hyperplane_general_ne_zero` yield separating hyperplanes with strictly nonzero normal
vectors ($v \ne 0$ in the compact case and $w \ne 0$, $\|w\| = 1$ in the general case). -/
theorem separating_hyperplane_nondegenerate_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall !₂[3, 0] 1
    Disjoint X Y ∧
      X.Nonempty ∧
      Y.Nonempty ∧
      (∃ (v : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
        v ≠ 0 ∧ ‖v‖ ≤ 1 ∧
        (∀ x ∈ X, inner ℝ v x + α < 0) ∧
        (∀ y ∈ Y, 0 < inner ℝ v y + α)) ∧
      (∃ (w : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
        w ≠ 0 ∧ ‖w‖ = 1 ∧
        (∀ x ∈ X, inner ℝ w x + β ≤ 0) ∧
        (∀ y ∈ Y, 0 ≤ inner ℝ w y + β)) := by
  let c : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall c 1
  have hc_sq : ‖c‖ ^ 2 = 9 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdisj : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro z hzX hzY
    rw [Metric.mem_closedBall, dist_zero_right] at hzX
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hzY
    have htri : ‖c‖ ≤ ‖c - z‖ + ‖z‖ := by simpa using norm_add_le (c - z) z
    have hle2 : ‖c‖ ≤ 2 := by linarith
    have hsq_le : ‖c‖ ^ 2 ≤ 2 ^ 2 := by nlinarith [norm_nonneg c]
    linarith
  have hX_comp : IsCompact X := isCompact_closedBall 0 1
  have hX_conv : Convex ℝ X := convex_closedBall 0 1
  have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hY_comp : IsCompact Y := isCompact_closedBall c 1
  have hY_conv : Convex ℝ Y := convex_closedBall c 1
  have hY_ne : Y.Nonempty := ⟨c, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨v, α, hv_norm, hx_lt, hy_gt⟩ :=
    separating_hyperplane_compact 2 hdisj hX_comp hX_conv hY_comp hY_conv
  have hv_ne : v ≠ 0 := by
    rintro rfl
    have hx0 := hx_lt 0 (Metric.mem_closedBall_self zero_le_one)
    have hyc := hy_gt c (Metric.mem_closedBall_self zero_le_one)
    simp only [inner_zero_left, zero_add] at hx0 hyc
    linarith
  obtain ⟨w, β, hw_norm, hx_le, hy_ge⟩ :=
    separating_hyperplane_general_ne_zero 2 hdisj hX_conv hY_conv hX_ne hY_ne
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  exact ⟨hdisj, hX_ne, hY_ne, ⟨v, α, hv_ne, hv_norm, hx_lt, hy_gt⟩,
    ⟨w, β, hw_ne, hw_norm, hx_le, hy_ge⟩⟩

end SeparatingHyperplane

end Papers.arxiv_2603_09429
