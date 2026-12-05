module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Marty, "Counting Successor-Closed
   Subsets of Functional Digraphs", arXiv:2608.27145, https://arxiv.org/abs/2608.27145. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.CycleFactor
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.SetFamily.SetPair
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import PaperLib.Combinatorics.Polymatroid.Monotonicity
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order

/-!
# Preliminaries: Functional Digraphs, Counting Polynomials, and Set-Pair Lemmas

This module formalizes Section 2 of Mathias Marty, *Counting Successor-Closed Subsets of
Functional Digraphs* (`arXiv:2608.27145`), in Lean with standard Lean axioms: polynomial
coefficient-wise order `Polynomial.CoeffLe` (`≼`) and positive proportionality `PosProportional`
(`∝_+`); functional digraphs and out-active vertices; elementary digraphs, vertex-rooted trees, and
cycle-rooted trees; decomposition of finite loopless functional digraphs; successor-closed subsets
and counting polynomials `countingPoly`; and the Bollobás and skew set-pair combinatorial lemmas.

## Main declarations

- `instIsPartialOrderCoeffLe`, `coeffLe_sub_iff`, `coeffLe_mul_of_nonneg`,
  `coeffLe_mul_left_of_nonneg`, `coeffLe_mul_right_of_nonneg`, `coeffLe_mul`, `zero_coeffLe_one`,
  `zero_coeffLe_prod`, `coeffLe_prod`, `one_coeffLe_prod`, `PosProportional`
- `IsFunctional`, `IsOutActive`, `outActiveFinset`,
  `exists_functional_le_of_le_card_outActiveFinset`, `cycleDigraph`, `IsVertexRootedTree`,
  `vertexRootedStar`, `vertexRootedPath`, `cycleRootedOfTrees`, `IsCycleRootedTree`,
  `cycleVertexSet`, `cycleLen`, `arcCount_sigma`, `cycleRootedStar`, `cycleRootedPath`,
  `concentratedCycleRootedStar`, `concentratedCycleRootedPath`, `IsConcentratedCycleRootedTree`,
  `isConcentratedCycleRootedTree_iso_iff`,
  `isConcentratedCycleRootedTree_concentratedCycleRootedStar`,
  `isConcentratedCycleRootedTree_concentratedCycleRootedPath`,
  `isConcentratedCycleRootedTree_cycleDigraph`, `exists_functional_digraph_decomposition`
- `IsSuccessorClosed`, `successorClosedFinset`, `countingPoly`, `countingPoly_sum`,
  `countingPoly_sigma`, `countingPoly_anti`, `countingPoly_le_deleteArc`
- `bollobas_combinatorial_lemma`, `skew_combinatorial_lemma`, `skew_combinatorial_lemma_fin`

## Source correspondence

- `counting_successor_closed_subsets.tex`
  (Section 2, Propositions 2.10 and 2.13, Remark 2.15, Lemmas 2.16–2.19):
  `Polynomial.CoeffLe`, `instIsPartialOrderCoeffLe`, `PosProportional`, `IsFunctional`,
  `IsVertexRootedTree`, `IsCycleRootedTree`, `IsConcentratedCycleRootedTree`,
  `isConcentratedCycleRootedTree_concentratedCycleRootedStar`,
  `isConcentratedCycleRootedTree_concentratedCycleRootedPath`,
  `exists_functional_digraph_decomposition`, `countingPoly_concentratedCycleRootedStar_one`,
  `countingPoly_concentratedCycleRootedPath_one`, `countingPoly_sum`, `countingPoly_sigma`,
  `countingPoly_anti`, `countingPoly_le_deleteArc`, `bollobas_combinatorial_lemma`,
  `skew_combinatorial_lemma`.
-/

public section
open Finset Function Relation
namespace Papers.arxiv_2608_27145

/-! ### Section 1: Polynomial Coefficient-Wise Order & Positive Proportionality -/

section PolynomialOrder
/-- Scoped notation `P ≼ Q` for `Polynomial.CoeffLe P Q` on `ℝ[X]`. -/
scoped infix:50 " ≼ " => Polynomial.CoeffLe
/-- The coefficient-wise relation `Polynomial.CoeffLe` is a partial order over `ℝ[X]`. -/
scoped instance instIsPartialOrderCoeffLe : IsPartialOrder (Polynomial ℝ) Polynomial.CoeffLe where
  refl := Polynomial.CoeffLe.refl
  trans _ _ _ := Polynomial.CoeffLe.trans
  antisymm _ _ := Polynomial.CoeffLe.antisymm
/-- `P ≼ Q` holds if and only if `Q - P` has nonnegative coefficients. -/
theorem coeffLe_sub_iff {P Q : Polynomial ℝ} : 0 ≼ Q - P ↔ P ≼ Q := by
  simp [Polynomial.coeffLe_iff, sub_nonneg]
/-- The product of two polynomials with nonnegative coefficients has nonnegative coefficients. -/
theorem coeffLe_mul_of_nonneg {A B : Polynomial ℝ} (hA : 0 ≼ A) (hB : 0 ≼ B) : 0 ≼ A * B := by
  intro t; rw [Polynomial.coeff_zero, Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hA p.1) (hB p.2)
/-- Left multiplication by a polynomial with nonnegative coefficients preserves
`Polynomial.CoeffLe`. -/
theorem coeffLe_mul_left_of_nonneg {C P Q : Polynomial ℝ} (hC : 0 ≼ C) (hPQ : P ≼ Q) :
    C * P ≼ C * Q := by
  rw [← coeffLe_sub_iff, ← mul_sub]; exact coeffLe_mul_of_nonneg hC (coeffLe_sub_iff.mpr hPQ)
/-- Right multiplication by a polynomial with nonnegative coefficients preserves
`Polynomial.CoeffLe`. -/
theorem coeffLe_mul_right_of_nonneg {C P Q : Polynomial ℝ} (hC : 0 ≼ C) (hPQ : P ≼ Q) :
    P * C ≼ Q * C := by
  rw [mul_comm P C, mul_comm Q C]; exact coeffLe_mul_left_of_nonneg hC hPQ
/-- Multiplication of polynomials with nonnegative coefficients is monotone in both arguments. -/
theorem coeffLe_mul {A₁ A₂ B₁ B₂ : Polynomial ℝ} (hA₁ : 0 ≼ A₁) (hB₁ : 0 ≼ B₁)
    (hA : A₁ ≼ A₂) (hB : B₁ ≼ B₂) : A₁ * B₁ ≼ A₂ * B₂ :=
  Polynomial.CoeffLe.trans (coeffLe_mul_right_of_nonneg hB₁ hA)
    (coeffLe_mul_left_of_nonneg (Polynomial.CoeffLe.trans hA₁ hA) hB)
/-- A nonnegative real constant polynomial has nonnegative coefficients. -/
theorem zero_coeffLe_C {r : ℝ} (hr : 0 ≤ r) : 0 ≼ Polynomial.C r := by
  intro t; rw [Polynomial.coeff_zero, Polynomial.coeff_C]; split_ifs <;> linarith
/-- The constant polynomial `1` has nonnegative coefficients. -/
theorem zero_coeffLe_one : (0 : Polynomial ℝ) ≼ 1 := by simpa using zero_coeffLe_C zero_le_one
/-- Finite products of polynomials with nonnegative coefficients have nonnegative coefficients. -/
theorem zero_coeffLe_prod {ι : Type*} {s : Finset ι} {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, 0 ≼ f i) : 0 ≼ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_coeffLe_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffLe_mul_of_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Finite products of polynomials with nonnegative coefficients respect `Polynomial.CoeffLe`. -/
theorem coeffLe_prod {ι : Type*} {s : Finset ι} {f g : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, 0 ≼ f i) (hfg : ∀ i ∈ s, f i ≼ g i) :
    (∏ i ∈ s, f i) ≼ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs_f : ∀ i ∈ s, 0 ≼ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact coeffLe_mul (hf a (Finset.mem_insert_self a s)) (zero_coeffLe_prod hs_f)
      (hfg a (Finset.mem_insert_self a s))
      (ih hs_f fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
/-- The indeterminate `X` has nonnegative coefficients. -/
theorem zero_coeffLe_X : (0 : Polynomial ℝ) ≼ Polynomial.X := by
  intro t; rw [Polynomial.coeff_zero, Polynomial.coeff_X]; split_ifs <;> linarith
/-- Every monomial `X ^ n` has nonnegative coefficients. -/
theorem zero_coeffLe_X_pow (n : ℕ) : (0 : Polynomial ℝ) ≼ Polynomial.X ^ n := by
  intro t; rw [Polynomial.coeff_zero, Polynomial.coeff_X_pow]; split_ifs <;> linarith
/-- Every binomial power `(1 + X) ^ n` has nonnegative coefficients. -/
theorem zero_coeffLe_one_add_X_pow (n : ℕ) : (0 : Polynomial ℝ) ≼ (1 + Polynomial.X) ^ n := by
  induction n with
  | zero => simpa using zero_coeffLe_one
  | succ _ ih =>
    rw [pow_succ]
    exact coeffLe_mul_of_nonneg ih
      (by simpa using Polynomial.CoeffLe.add zero_coeffLe_one zero_coeffLe_X)
/-- Every binomial power `(1 + X) ^ n` coefficient-wise dominates `1`. -/
theorem one_coeffLe_one_add_X_pow (n : ℕ) : (1 : Polynomial ℝ) ≼ (1 + Polynomial.X) ^ n := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ]
    have h1 : (1 : Polynomial ℝ) ≼ 1 + Polynomial.X := by
      simpa using Polynomial.CoeffLe.add (Polynomial.CoeffLe.refl 1) zero_coeffLe_X
    simpa using coeffLe_mul zero_coeffLe_one zero_coeffLe_one ih h1
/-- A finite product of polynomials each dominating `1` dominates `1`. -/
theorem one_coeffLe_prod {ι : Type*} {s : Finset ι} {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, 1 ≼ f i) : 1 ≼ ∏ i ∈ s, f i := by
  simpa using coeffLe_prod (f := fun _ ↦ (1 : Polynomial ℝ)) (fun _ _ ↦ zero_coeffLe_one) hf
/-- Positive proportionality `PosProportional A B` (`A ∝_+ B`): `A = C * B` with `0 ≼ C`. -/
@[expose] def PosProportional (A B : Polynomial ℝ) : Prop := ∃ C : Polynomial ℝ, 0 ≼ C ∧ A = C * B
lemma posProportional_def (A B : Polynomial ℝ) :
    PosProportional A B = (∃ C : Polynomial ℝ, 0 ≼ C ∧ A = C * B) := by rfl
@[simp, grind =] theorem posProportional_iff {A B : Polynomial ℝ} :
    PosProportional A B ↔ ∃ C : Polynomial ℝ, 0 ≼ C ∧ A = C * B := .rfl
/-- If `0 ≼ B` and `PosProportional A B`, then `0 ≼ A`. -/
theorem coeffLe_zero_of_posProportional {A B : Polynomial ℝ} (hB : 0 ≼ B)
    (hAB : PosProportional A B) : 0 ≼ A := by
  rcases hAB with ⟨C, hC, rfl⟩; exact coeffLe_mul_of_nonneg hC hB
/-- Any polynomial positively proportional to `0` is `0`. -/
theorem eq_zero_of_posProportional_zero {A : Polynomial ℝ} (hA : PosProportional A 0) : A = 0 := by
  rcases hA with ⟨C, -, rfl⟩; exact mul_zero C
end PolynomialOrder

/-! ### Section 2: Functional Digraphs & Out-Active Vertices -/

section FunctionalDigraphs
/-- A digraph `G` is functional if every vertex has at most one outgoing neighbor. -/
@[expose] def IsFunctional {V : Type*} (G : Digraph V) : Prop :=
  ∀ u : V, (G.outNeighborSet u).Subsingleton
lemma isFunctional_def {V : Type*} (G : Digraph V) :
    IsFunctional G = ∀ u : V, (G.outNeighborSet u).Subsingleton := by rfl
@[grind =] theorem isFunctional_iff {V : Type*} {G : Digraph V} :
    IsFunctional G ↔ ∀ u : V, (G.outNeighborSet u).Subsingleton := .rfl
/-- In a functional digraph, outgoing neighbors of any vertex are unique. -/
theorem IsFunctional.eq_of_adj {V : Type*} {G : Digraph V} (h : IsFunctional G) {u v₁ v₂ : V}
    (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂) : v₁ = v₂ := h u h₁ h₂
/-- Being functional is downward closed under spanning subdigraph inclusion. -/
theorem IsFunctional.anti {V : Type*} {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) (h : IsFunctional G₂) :
    IsFunctional G₁ := fun u _ hv₁ _ hv₂ ↦ h u (hle hv₁) (hle hv₂)
@[simp] theorem isFunctional_bot {V : Type*} : IsFunctional (⊥ : Digraph V) := fun _ _ h ↦ h.elim
@[simp] theorem isFunctional_sum_iff {U W : Type*} {G : Digraph U} {H : Digraph W} :
    IsFunctional (G.sum H) ↔ IsFunctional G ∧ IsFunctional H := by
  refine ⟨fun h ↦ ⟨fun u _ hv₁ _ hv₂ ↦ Sum.inl.inj <| h (.inl u) hv₁ hv₂,
    fun w _ hv₁ _ hv₂ ↦ Sum.inr.inj <| h (.inr w) hv₁ hv₂⟩, ?_⟩
  rintro ⟨hG, hH⟩ (u | w) (x₁ | y₁) h₁ (x₂ | y₂) h₂ <;>
    first | exact h₁.elim | exact h₂.elim | exact congrArg Sum.inl (hG u h₁ h₂) |
      exact congrArg Sum.inr (hH w h₁ h₂)
@[simp] theorem isFunctional_sigma_iff {ι : Type*} {β : ι → Type*} {D : ∀ i, Digraph (β i)} :
    IsFunctional (Digraph.sigma D) ↔ ∀ i, IsFunctional (D i) := by
  refine ⟨fun h i u v₁ hv₁ v₂ hv₂ ↦ ?_, fun h ⟨i, u⟩ ⟨j₁, v₁⟩ ⟨hj₁, hv₁⟩ ⟨j₂, v₂⟩ ⟨hj₂, hv₂⟩ ↦ ?_⟩
  · have heq := h ⟨i, u⟩ ((Digraph.sigma_adj_mk_mk D i u v₁).mpr hv₁)
      ((Digraph.sigma_adj_mk_mk D i u v₂).mpr hv₂)
    exact eq_of_heq (Sigma.mk.inj heq).2
  · dsimp only at hj₁ hj₂ hv₁ hv₂; subst hj₁ hj₂; exact congrArg (Sigma.mk i) (h i u hv₁ hv₂)
/-- Every induced subdigraph of a functional digraph is functional. -/
theorem isFunctional_induce {V : Type*} {G : Digraph V} (h : IsFunctional G) (S : Set V) :
    IsFunctional (G.induce S) :=
  fun u _ hv₁ _ hv₂ ↦ Subtype.ext <| h u.1 (Digraph.induce_adj.mp hv₁) (Digraph.induce_adj.mp hv₂)
/-- Digraph isomorphisms preserve and reflect `IsFunctional`. -/
theorem isFunctional_iso_iff {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    IsFunctional G ↔ IsFunctional H := by
  refine ⟨fun h w y₁ hy₁ y₂ hy₂ ↦ ?_, fun h u v₁ hv₁ v₂ hv₂ ↦
    φ.injective (h (φ u) (φ.map_rel_iff.mpr hv₁) (φ.map_rel_iff.mpr hv₂))⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; obtain ⟨v₁, rfl⟩ := φ.surjective y₁
  obtain ⟨v₂, rfl⟩ := φ.surjective y₂
  exact congrArg φ (h u (φ.map_rel_iff.mp hy₁) (φ.map_rel_iff.mp hy₂))
/-- On a finite vertex type, a digraph is functional iff every vertex has out-degree at most `1`. -/
theorem isFunctional_iff_outDegree_le_one {V : Type*} [Fintype V] {G : Digraph V} :
    IsFunctional G ↔ ∀ u : V, G.outDegree u ≤ 1 := by
  refine forall_congr' fun u ↦ ?_; rw [Digraph.outDegree_def, Set.ncard_le_one_iff_eq]
  refine ⟨fun hsub ↦ ?_, fun h ↦ h.elim (fun he ↦ he ▸ Set.subsingleton_empty)
    fun ⟨v, hv⟩ ↦ hv ▸ Set.subsingleton_singleton⟩
  rcases (G.outNeighborSet u).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
  · exact .inl hemp
  · exact .inr ⟨v, Set.Subset.antisymm (fun x hx ↦ hsub hx hv) (Set.singleton_subset_iff.mpr hv)⟩
/-- A vertex `u` is out-active in `G` if it has at least one outgoing arc (`∃ v, G.Adj u v`). -/
@[expose] def IsOutActive {V : Type*} (G : Digraph V) (u : V) : Prop := ∃ v : V, G.Adj u v
lemma isOutActive_def {V : Type*} (G : Digraph V) (u : V) :
    IsOutActive G u = ∃ v, G.Adj u v := by rfl
@[simp, grind =] theorem isOutActive_iff {V : Type*} {G : Digraph V} {u : V} :
    IsOutActive G u ↔ ∃ v : V, G.Adj u v := .rfl
/-- The finite set of out-active vertices of a finite digraph `G`. -/
noncomputable def outActiveFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset V :=
  @Finset.filter V (IsOutActive G) (Classical.decPred _) Finset.univ
lemma outActiveFinset_def {V : Type*} [Fintype V] (G : Digraph V) :
    outActiveFinset G = @Finset.filter V (IsOutActive G) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_outActiveFinset_iff {V : Type*} [Fintype V] {G : Digraph V} {u : V} :
    u ∈ outActiveFinset G ↔ IsOutActive G u := by simp [outActiveFinset_def]
/-- In a finite functional digraph, the number of out-active vertices equals the arc count. -/
theorem IsFunctional.card_outActiveFinset_eq_arcCount {V : Type*} [Fintype V] {G : Digraph V}
    (h : IsFunctional G) : (outActiveFinset G).card = G.arcCount := by
  rw [← G.sum_outDegree_eq_arcCount, outActiveFinset_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hle : G.outDegree u ≤ 1 := isFunctional_iff_outDegree_le_one.mp h u
  by_cases hu : IsOutActive G u
  · have hpos : 0 < G.outDegree u := Digraph.outDegree_pos_iff.mpr hu
    rw [ite_eq_left hu]; omega
  · rw [ite_eq_right hu, Digraph.outDegree_eq_zero_iff.mpr fun w hvw ↦ hu ⟨w, hvw⟩]
/-- A finite functional digraph on `V` has at most `Fintype.card V` arcs. -/
theorem IsFunctional.arcCount_le_card {V : Type*} [Fintype V] {G : Digraph V}
    (h : IsFunctional G) : G.arcCount ≤ Fintype.card V := by
  rw [← h.card_outActiveFinset_eq_arcCount]; exact (outActiveFinset G).card_le_univ
/-- Every finite loopless digraph `G` admits a loopless functional spanning subdigraph `H ≤ G` of
any prescribed arc count `k ≤ (outActiveFinset G).card`. -/
theorem exists_functional_le_of_le_card_outActiveFinset {V : Type*} [Fintype V] {G : Digraph V}
    {k : ℕ} (hloop : G.IsLoopless) (hk : k ≤ (outActiveFinset G).card) :
    ∃ H : Digraph V, H ≤ G ∧ H.IsLoopless ∧ IsFunctional H ∧ H.arcCount = k := by
  classical
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
  choose next hnext using fun u : S ↦ mem_outActiveFinset_iff.mp (hSsub u.2)
  let H : Digraph V := ⟨fun u v ↦ ∃ hu : u ∈ S, next ⟨u, hu⟩ = v⟩
  have hle : H ≤ G := by rintro u v ⟨hu, rfl⟩; exact hnext ⟨u, hu⟩
  have hfunc : IsFunctional H := by rintro u v₁ ⟨hu₁, rfl⟩ v₂ ⟨hu₂, rfl⟩; rfl
  have hout : outActiveFinset H = S := by
    ext u; simp only [mem_outActiveFinset_iff, isOutActive_iff, H]
    exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨next ⟨u, hu⟩, hu, rfl⟩⟩
  refine ⟨H, hle, hloop.anti hle, hfunc, ?_⟩
  rw [← hfunc.card_outActiveFinset_eq_arcCount, hout, hScard]

end FunctionalDigraphs

/-! ### Section 3: Elementary Digraphs & Vertex- and Cycle-Rooted Trees -/

section ElementaryDigraphs

/-- The loopless directed `ℓ`-cycle `C_ℓ` on `Fin ℓ`, with arcs `u → (u + 1) mod ℓ` between
distinct vertices (reducing to the single edgeless vertex `S_0` at `ℓ = 1`). -/
def cycleDigraph (ℓ : ℕ) : Digraph (Fin ℓ) := (Digraph.directedCycle ℓ).loopless
lemma cycleDigraph_def (ℓ : ℕ) :
    cycleDigraph ℓ = (Digraph.directedCycle ℓ).loopless := by rfl
@[simp, grind =] theorem cycleDigraph_adj (ℓ : ℕ) (u v : Fin ℓ) :
    (cycleDigraph ℓ).Adj u v ↔ u ≠ v ∧ (u.val + 1) % ℓ = v.val := by
  rw [cycleDigraph_def, Digraph.loopless_adj, Digraph.directedCycle_adj, and_comm]
/-- `cycleDigraph ℓ` is loopless for every `ℓ : ℕ`. -/
theorem isLoopless_cycleDigraph (ℓ : ℕ) : (cycleDigraph ℓ).IsLoopless :=
  Digraph.isLoopless_loopless _
/-- `cycleDigraph ℓ` is functional for every `ℓ : ℕ`. -/
theorem isFunctional_cycleDigraph (ℓ : ℕ) : IsFunctional (cycleDigraph ℓ) :=
  fun _ _ hv₁ _ hv₂ ↦ Fin.ext
    (((cycleDigraph_adj _ _ _).mp hv₁).2.symm.trans ((cycleDigraph_adj _ _ _).mp hv₂).2)
private lemma mod_succ_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u : Fin ℓ) : (u.val + 1) % ℓ ≠ u.val := by
  have hu := u.isLt
  by_cases h : u.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt h]; omega
  · have heq : u.val + 1 = ℓ := by omega
    rw [heq, Nat.mod_self]; omega
/-- For `2 ≤ ℓ`, `cycleDigraph ℓ` has exactly `ℓ` directed arcs. -/
theorem arcCount_cycleDigraph_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (cycleDigraph ℓ).arcCount = ℓ := by
  rw [← (isFunctional_cycleDigraph ℓ).card_outActiveFinset_eq_arcCount]
  have huniv : outActiveFinset (cycleDigraph ℓ) = Finset.univ := by
    ext u; simp only [mem_outActiveFinset_iff, isOutActive_iff, cycleDigraph_adj, Finset.mem_univ,
      iff_true]
    exact ⟨⟨(u.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩,
      fun heq ↦ mod_succ_ne_self hℓ u (congrArg Fin.val heq).symm, rfl⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin]
@[simp] theorem arcCount_cycleDigraph_one : (cycleDigraph 1).arcCount = 0 := by
  have hbot : cycleDigraph 1 = ⊥ := by ext u v; simp [Subsingleton.elim u v]
  rw [hbot, Digraph.arcCount_bot]
/-- A vertex-rooted tree in the paper's sense: a loopless acyclic digraph with sink root `r` such
that every vertex has a unique directed walk flowing toward `r` (`Digraph.IsStrictRootedInTree`). -/
@[expose] def IsVertexRootedTree {V : Type*} (G : Digraph V) (r : V) : Prop :=
  G.IsStrictRootedInTree r
lemma isVertexRootedTree_def {V : Type*} (G : Digraph V) (r : V) :
    IsVertexRootedTree G r = G.IsStrictRootedInTree r := by rfl
@[grind =] theorem isVertexRootedTree_iff {V : Type*} {G : Digraph V} {r : V} :
    IsVertexRootedTree G r ↔ G.IsStrictRootedInTree r := .rfl
/-- Every vertex-rooted tree is loopless. -/
theorem IsVertexRootedTree.isLoopless {V : Type*} {G : Digraph V} {r : V}
    (h : IsVertexRootedTree G r) : G.IsLoopless := Digraph.IsStrictRootedInTree.isLoopless h
/-- Every vertex-rooted tree is functional. -/
theorem IsVertexRootedTree.isFunctional {V : Type*} {G : Digraph V} {r : V}
    (h : IsVertexRootedTree G r) : IsFunctional G :=
  fun _ _ hv₁ _ hv₂ ↦ Digraph.IsStrictRootedInTree.eq_of_adj_left h hv₁ hv₂
/-- Every vertex-rooted tree is directed-acyclic. -/
theorem IsVertexRootedTree.isAcyclic {V : Type*} {G : Digraph V} {r : V}
    (h : IsVertexRootedTree G r) : G.IsAcyclic := Digraph.IsStrictRootedInTree.isAcyclic h
/-- The root of a vertex-rooted tree is a sink. -/
theorem IsVertexRootedTree.isSink {V : Type*} {G : Digraph V} {r : V}
    (h : IsVertexRootedTree G r) : G.IsSink r := Digraph.IsStrictRootedInTree.isSink h
/-- A finite vertex-rooted tree on `V` has `G.arcCount + 1 = Fintype.card V`. -/
theorem IsVertexRootedTree.arcCount_add_one_eq_card {V : Type*} [Fintype V] {G : Digraph V}
    {r : V} (h : IsVertexRootedTree G r) : G.arcCount + 1 = Fintype.card V := by
  simpa [Digraph.arcCount_reverse] using
    (Digraph.IsStrictRootedInTree.isRootedTree_reverse h).arcCount_add_one_eq_card
private def mapIsoWalk {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → TauCeti.ArrowWalk H.AdjHom (φ u) (φ v)
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil (φ u)
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (mapIsoWalk φ p).cons ⟨φ.map_rel_iff.mpr e.down⟩
private lemma exists_mapIsoWalk_eq {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    ∀ {x y : W} (q : TauCeti.ArrowWalk H.AdjHom x y) (u v : V) (hx : φ u = x) (hy : φ v = y),
      ∃ p : TauCeti.ArrowWalk G.AdjHom u v, hx ▸ hy ▸ mapIsoWalk φ p = q := by
  intro x y q; induction q with
  | nil =>
    intro u v hx hy; subst hx; have hvu : v = u := φ.injective hy; subst hvu; cases hy
    exact ⟨TauCeti.ArrowWalk.nil v, rfl⟩
  | @cons z y' q' e ih =>
    intro u v hx hy; obtain ⟨m, hm⟩ := φ.surjective z; subst hx; subst hy; subst hm
    obtain ⟨p', rfl⟩ := ih u m rfl rfl
    exact ⟨p'.cons ⟨φ.map_rel_iff.mp e.down⟩, rfl⟩
private lemma isVertexRootedTree_of_iso {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) {r : V} (h : IsVertexRootedTree G r) : IsVertexRootedTree H (φ r) := by
  refine ⟨φ.isLoopless_iff.mp h.isLoopless, φ.isSink_iff.mpr h.isSink, fun w ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; obtain ⟨p, -, hp_uniq⟩ := h.2.2 u
  refine ⟨mapIsoWalk φ p, trivial, fun q _ ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := exists_mapIsoWalk_eq φ q u r rfl rfl
  exact hq₀.symm.trans (congrArg (mapIsoWalk φ) (hp_uniq q₀ trivial))
/-- Digraph isomorphisms preserve and reflect `IsVertexRootedTree`. -/
theorem isVertexRootedTree_iso_iff {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    {r : V} : IsVertexRootedTree G r ↔ IsVertexRootedTree H (φ r) :=
  ⟨isVertexRootedTree_of_iso φ, fun h ↦ by
    simpa [φ.symm_apply_apply] using isVertexRootedTree_of_iso φ.symm h⟩
/-- Finite characterization of vertex-rooted trees: functional, acyclic, sink `r`, reaching `r`. -/
theorem isVertexRootedTree_iff_functional_acyclic_sink_reach {V : Type*} [Finite V]
    {G : Digraph V} {r : V} : IsVertexRootedTree G r ↔
      IsFunctional G ∧ G.IsAcyclic ∧ G.IsSink r ∧ ∀ v : V, ReflTransGen G.Adj v r := by
  refine ⟨fun h ↦ ⟨h.isFunctional, h.isAcyclic, h.isSink, fun v ↦
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨(h.2.2 v).choose⟩⟩, ?_⟩
  rintro ⟨hfunc, hacyc, hsink, hreach⟩; cases nonempty_fintype V; classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  let parent (u : V) : V := if h : ∃ v : V, G.Adj u v then h.choose else r
  let rank (u : V) : ℕ := Fintype.card V - (σ u).val
  have hadj : ∀ u v : V, G.Adj u v ↔ u ≠ r ∧ parent u = v := fun u v ↦ by
    refine ⟨fun huv ↦ ⟨fun heq ↦ hsink v (heq ▸ huv), ?_⟩, ?_⟩
    · dsimp only [parent]; split_ifs with hex
      exacts [hfunc.eq_of_adj hex.choose_spec huv, (hex ⟨v, huv⟩).elim]
    · rintro ⟨hne, rfl⟩
      have hex : ∃ w, G.Adj u w := by
        rcases (ReflTransGen.head_induction_on (hreach u)
          (motive := fun x _ ↦ x = r ∨ ∃ w, G.Adj x w) (.inl rfl)
          fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with rfl | hex
        exacts [(hne rfl).elim, hex]
      dsimp only [parent]; split_ifs; exact hex.choose_spec
  have hrank : ∀ u : V, u ≠ r → rank (parent u) < rank u := fun u hne ↦ by
    have hlt := hσ ((hadj u (parent u)).mpr ⟨hne, rfl⟩)
    have hbound := (σ (parent u)).isLt; dsimp only [rank]; omega
  exact Digraph.isStrictRootedInTree_of_parentMap G r parent rank hadj hrank
/-- The vertex-rooted star `S_s` on `Fin (s + 1)` with root `0` and `s` leaves pointing into `0`. -/
def vertexRootedStar (s : ℕ) : Digraph (Fin (s + 1)) := Digraph.inStar s
lemma vertexRootedStar_def (s : ℕ) : vertexRootedStar s = Digraph.inStar s := by rfl
@[simp, grind =] theorem vertexRootedStar_adj (s : ℕ) (i j : Fin (s + 1)) :
    (vertexRootedStar s).Adj i j ↔ i ≠ 0 ∧ j = 0 := .rfl
/-- `vertexRootedStar s` is a vertex-rooted tree rooted at `0`. -/
theorem isVertexRootedTree_vertexRootedStar (s : ℕ) :
    IsVertexRootedTree (vertexRootedStar s) 0 :=
  Digraph.isStrictRootedInTree_of_parentMap (vertexRootedStar s) 0 (fun _ ↦ 0)
    (fun i : Fin (s + 1) ↦ if i = 0 then 0 else 1) (fun _ _ ↦ by simp [eq_comm])
    (fun _ hu ↦ by simp [hu])
/-- `vertexRootedStar s` is loopless. -/
theorem isLoopless_vertexRootedStar (s : ℕ) : (vertexRootedStar s).IsLoopless :=
  (isVertexRootedTree_vertexRootedStar s).isLoopless
/-- `vertexRootedStar s` is functional. -/
theorem isFunctional_vertexRootedStar (s : ℕ) : IsFunctional (vertexRootedStar s) :=
  (isVertexRootedTree_vertexRootedStar s).isFunctional
@[simp] theorem arcCount_vertexRootedStar (s : ℕ) : (vertexRootedStar s).arcCount = s := by
  have h := (isVertexRootedTree_vertexRootedStar s).arcCount_add_one_eq_card
  simp only [Fintype.card_fin] at h; omega
/-- Canonical isomorphism identifying `cycleDigraph 1` with `vertexRootedStar 0`. -/
def cycleDigraphOneIsoVertexRootedStarZero : (cycleDigraph 1).Iso (vertexRootedStar 0) where
  toEquiv := Equiv.refl (Fin 1); map_rel_iff' := by intro u v; simp [Subsingleton.elim u v]
/-- The vertex-rooted path `P_p` of length `p` on `Fin (p + 1)` with sink `0` and arcs `i + 1 → i`.
-/
def vertexRootedPath (p : ℕ) : Digraph (Fin (p + 1)) := (Digraph.orientedPath (p + 1)).reverse
lemma vertexRootedPath_def (p : ℕ) :
    vertexRootedPath p = (Digraph.orientedPath (p + 1)).reverse := by rfl
@[simp, grind =] theorem vertexRootedPath_adj (p : ℕ) (i j : Fin (p + 1)) :
    (vertexRootedPath p).Adj i j ↔ j.val + 1 = i.val := .rfl
/-- `vertexRootedPath p` is a vertex-rooted tree rooted at `0`. -/
theorem isVertexRootedTree_vertexRootedPath (p : ℕ) :
    IsVertexRootedTree (vertexRootedPath p) 0 := by
  refine Digraph.isStrictRootedInTree_of_parentMap (vertexRootedPath p) 0
    (fun i : Fin (p + 1) ↦ ⟨i.val - 1, by omega⟩) Fin.val ?_ ?_
  · intro u v; rw [vertexRootedPath_adj]
    refine ⟨fun huv ↦ ⟨fun hu0 ↦ by subst hu0; simp at huv, Fin.ext (by dsimp only; omega)⟩, ?_⟩
    rintro ⟨hu0, rfl⟩; have : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
    change (u.val - 1) + 1 = u.val; omega
  · intro u hu0; have : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h); change u.val - 1 < u.val; omega
/-- `vertexRootedPath p` is loopless. -/
theorem isLoopless_vertexRootedPath (p : ℕ) : (vertexRootedPath p).IsLoopless :=
  (isVertexRootedTree_vertexRootedPath p).isLoopless
/-- `vertexRootedPath p` is functional. -/
theorem isFunctional_vertexRootedPath (p : ℕ) : IsFunctional (vertexRootedPath p) :=
  (isVertexRootedTree_vertexRootedPath p).isFunctional
@[simp] theorem arcCount_vertexRootedPath (p : ℕ) : (vertexRootedPath p).arcCount = p := by
  have h := (isVertexRootedTree_vertexRootedPath p).arcCount_add_one_eq_card
  simp only [Fintype.card_fin] at h; omega
/-- Digraph obtained by connecting the roots `r i` of an `ℓ`-tuple of digraphs `T i` into a
directed cycle `⟨i, r i⟩ → ⟨(i + 1) mod ℓ, r ((i + 1) mod ℓ)⟩` (suppressing self-loops at `ℓ = 1`).
-/
def cycleRootedOfTrees {ℓ : ℕ} {β : Fin ℓ → Type*} (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) :
    Digraph (Σ i : Fin ℓ, β i) where
  Adj x y := (∃ h : x.1 = y.1, (T y.1).Adj (h ▸ x.2) y.2) ∨
    (x.2 = r x.1 ∧ x.1 ≠ y.1 ∧ (x.1.val + 1) % ℓ = y.1.val ∧ y.2 = r y.1)
lemma cycleRootedOfTrees_def {ℓ : ℕ} {β : Fin ℓ → Type*} (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) :
    cycleRootedOfTrees T r = ⟨fun x y ↦ (∃ h : x.1 = y.1, (T y.1).Adj (h ▸ x.2) y.2) ∨
      (x.2 = r x.1 ∧ x.1 ≠ y.1 ∧ (x.1.val + 1) % ℓ = y.1.val ∧ y.2 = r y.1)⟩ := by rfl
@[simp, grind =] theorem cycleRootedOfTrees_adj {ℓ : ℕ} {β : Fin ℓ → Type*}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (x y : Σ i : Fin ℓ, β i) :
    (cycleRootedOfTrees T r).Adj x y ↔ (∃ h : x.1 = y.1, (T y.1).Adj (h ▸ x.2) y.2) ∨
      (x.2 = r x.1 ∧ x.1 ≠ y.1 ∧ (x.1.val + 1) % ℓ = y.1.val ∧ y.2 = r y.1) := .rfl
/-- `cycleRootedOfTrees T r` is loopless whenever every fiber digraph `T i` is loopless. -/
theorem isLoopless_cycleRootedOfTrees {ℓ : ℕ} {β : Fin ℓ → Type*} {T : ∀ i, Digraph (β i)}
    {r : ∀ i, β i} (hT : ∀ i, (T i).IsLoopless) : (cycleRootedOfTrees T r).IsLoopless := by
  rintro ⟨i, u⟩ h; rcases h with ⟨_, hadj⟩ | ⟨-, hne, -⟩; exacts [hT i u hadj, hne rfl]
/-- `cycleRootedOfTrees T r` is functional whenever every `T i` is functional with sink `r i`. -/
theorem isFunctional_cycleRootedOfTrees {ℓ : ℕ} {β : Fin ℓ → Type*} {T : ∀ i, Digraph (β i)}
    {r : ∀ i, β i} (hfunc : ∀ i, IsFunctional (T i)) (hsink : ∀ i, (T i).IsSink (r i)) :
    IsFunctional (cycleRootedOfTrees T r) := by
  rintro ⟨i, u⟩ ⟨j₁, v₁⟩ h₁ ⟨j₂, v₂⟩ h₂
  rcases h₁ with ⟨hj₁, hv₁⟩ | ⟨hu₁, _, hmod₁, hv₁⟩
  · dsimp only at hj₁ hv₁; subst hj₁; rcases h₂ with ⟨hj₂, hv₂⟩ | ⟨hu₂, _, _, _⟩
    · dsimp only at hj₂ hv₂; subst hj₂; exact congrArg (Sigma.mk i) ((hfunc i).eq_of_adj hv₁ hv₂)
    · dsimp only at hu₂; exact (hsink i v₁ (hu₂ ▸ hv₁)).elim
  · dsimp only at hu₁ hmod₁ hv₁; rcases h₂ with ⟨hj₂, hv₂⟩ | ⟨_, _, hmod₂, hv₂⟩
    · dsimp only at hj₂ hv₂; subst hj₂; exact (hsink i v₂ (hu₁ ▸ hv₂)).elim
    · dsimp only at hmod₂ hv₂; have hj : j₁ = j₂ := Fin.ext (hmod₁.symm.trans hmod₂); subst hj
      exact congrArg (Sigma.mk j₁) (hv₁.trans hv₂.symm)
/-- The arc count of an indexed disjoint union `Digraph.sigma D` equals the sum of
`(D i).arcCount`. -/
theorem arcCount_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (D : ∀ i, Digraph (β i)) : (Digraph.sigma D).arcCount = ∑ i, (D i).arcCount := by
  simp_rw [← Digraph.sum_outDegree_eq_arcCount, Fintype.sum_sigma, Digraph.outDegree_sigma]
/-- For `2 ≤ ℓ`, `cycleRootedOfTrees T r` has `ℓ + ∑ i, (T i).arcCount` arcs. -/
theorem arcCount_cycleRootedOfTrees_of_two_le {ℓ : ℕ} {β : Fin ℓ → Type*} [∀ i, Fintype (β i)]
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (hℓ : 2 ≤ ℓ) :
    (cycleRootedOfTrees T r).arcCount = ℓ + ∑ i, (T i).arcCount := by
  let C : Digraph (Σ i : Fin ℓ, β i) :=
    ⟨fun x y ↦ x.2 = r x.1 ∧ x.1 ≠ y.1 ∧ (x.1.val + 1) % ℓ = y.1.val ∧ y.2 = r y.1⟩
  have hsup : cycleRootedOfTrees T r = C ⊔ Digraph.sigma T := by
    ext x y; simp [C, or_comm, Digraph.sigma_def]
  have hdisj : Disjoint C (Digraph.sigma T) := by
    rw [disjoint_iff]; ext x y
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and, C, Digraph.sigma_def]
    rintro ⟨-, hne, -⟩ ⟨heq, -⟩; exact hne heq
  have hC_func : IsFunctional C := by
    rintro x ⟨j₁, v₁⟩ ⟨-, -, hm₁, hv₁⟩ ⟨j₂, v₂⟩ ⟨-, -, hm₂, hv₂⟩
    dsimp only at hm₁ hv₁ hm₂ hv₂; have hj : j₁ = j₂ := Fin.ext (hm₁.symm.trans hm₂); subst hj
    exact congrArg (Sigma.mk j₁) (hv₁.trans hv₂.symm)
  have hC_arc : C.arcCount = ℓ := by
    rw [← hC_func.card_outActiveFinset_eq_arcCount]
    trans (Finset.univ : Finset (Fin ℓ)).card
    · refine Finset.card_bij (fun x _ ↦ x.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · rintro ⟨i₁, u₁⟩ h₁ ⟨i₂, u₂⟩ h₂ hij; dsimp only at hij; subst hij
        obtain ⟨_, hu₁, -⟩ := mem_outActiveFinset_iff.mp h₁
        obtain ⟨_, hu₂, -⟩ := mem_outActiveFinset_iff.mp h₂
        exact congrArg (Sigma.mk i₁) (hu₁.trans hu₂.symm)
      · intro i _; let j' : Fin ℓ := ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩
        have hne : i ≠ j' := fun heq ↦ mod_succ_ne_self hℓ i (congrArg Fin.val heq).symm
        exact ⟨⟨i, r i⟩, mem_outActiveFinset_iff.mpr ⟨⟨j', r j'⟩, rfl, hne, rfl, rfl⟩, rfl⟩
    · simp
  rw [hsup, Digraph.arcCount_sup_of_disjoint hdisj, hC_arc, arcCount_sigma]
/-- At `ℓ = 1`, `cycleRootedOfTrees T r` is canonically isomorphic to `T 0`. -/
def cycleRootedOfTreesOneIso {β : Fin 1 → Type*} (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) :
    (cycleRootedOfTrees T r).Iso (T 0) where
  toFun x := Subsingleton.elim x.1 0 ▸ x.2; invFun v := ⟨0, v⟩; right_inv _ := by rfl
  left_inv := by rintro ⟨i, u⟩; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩; have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0; subst hi hj; simp [cycleRootedOfTrees_adj]
@[simp] theorem arcCount_cycleRootedOfTrees_one {β : Fin 1 → Type*} [∀ i, Fintype (β i)]
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) :
    (cycleRootedOfTrees T r).arcCount = (T 0).arcCount :=
  (Digraph.Iso.arcCount_eq (cycleRootedOfTreesOneIso T r)).symm
/-- A loopless functional digraph `G` is a cycle-rooted tree if it contains a directed cycle
`c : Fin ℓ ↪ V` of length `2 ≤ ℓ` reachable from every vertex of `G`. -/
@[expose] def IsCycleRootedTree {V : Type*} (G : Digraph V) : Prop :=
  G.IsLoopless ∧ IsFunctional G ∧ ∃ (ℓ : ℕ) (c : Fin ℓ ↪ V), 2 ≤ ℓ ∧
    (∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩)) ∧
    ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i)
lemma isCycleRootedTree_def {V : Type*} (G : Digraph V) :
    IsCycleRootedTree G = (G.IsLoopless ∧ IsFunctional G ∧ ∃ (ℓ : ℕ) (c : Fin ℓ ↪ V), 2 ≤ ℓ ∧
      (∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩)) ∧
      ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i)) := by rfl
@[grind =] theorem isCycleRootedTree_iff {V : Type*} {G : Digraph V} :
    IsCycleRootedTree G ↔ G.IsLoopless ∧ IsFunctional G ∧ ∃ (ℓ : ℕ) (c : Fin ℓ ↪ V), 2 ≤ ℓ ∧
      (∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩)) ∧
      ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i) := .rfl
/-- Every cycle-rooted tree is loopless. -/
theorem IsCycleRootedTree.isLoopless {V : Type*} {G : Digraph V} (h : IsCycleRootedTree G) :
    G.IsLoopless := h.1
/-- Every cycle-rooted tree is functional. -/
theorem IsCycleRootedTree.isFunctional {V : Type*} {G : Digraph V} (h : IsCycleRootedTree G) :
    IsFunctional G := h.2.1
/-- The set of vertices of `G` lying on a directed cycle (`Relation.TransGen G.Adj v v`). -/
def cycleVertexSet {V : Type*} (G : Digraph V) : Set V := {v : V | TransGen G.Adj v v}
lemma cycleVertexSet_def {V : Type*} (G : Digraph V) :
    cycleVertexSet G = {v : V | TransGen G.Adj v v} := by rfl
@[simp, grind =] theorem mem_cycleVertexSet_iff {V : Type*} {G : Digraph V} {v : V} :
    v ∈ cycleVertexSet G ↔ TransGen G.Adj v v := .rfl
/-- The cycle length of a finite digraph `G` (`(cycleVertexSet G)` cardinality). -/
noncomputable def cycleLen {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  (@Finset.filter V (fun v ↦ v ∈ cycleVertexSet G) (Classical.decPred _) Finset.univ).card
lemma cycleLen_def {V : Type*} [Fintype V] (G : Digraph V) :
    cycleLen G =
      (@Finset.filter V (fun v ↦ v ∈ cycleVertexSet G) (Classical.decPred _) Finset.univ).card := by
  rfl
private lemma reflTransGen_cycle_step {V : Type*} {G : Digraph V} {ℓ : ℕ} {c : Fin ℓ ↪ V}
    (hc : ∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩)) (i : Fin ℓ) :
    ∀ k : ℕ, 1 ≤ k → TransGen G.Adj (c i) (c ⟨(i.val + k) % ℓ, Nat.mod_lt _ i.pos⟩) := by
  intro k hk; induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact .single (hc i)
    · have hprev := ih (by omega); let j : Fin ℓ := ⟨(i.val + m) % ℓ, Nat.mod_lt _ i.pos⟩
      have hstep : (⟨(j.val + 1) % ℓ, Nat.mod_lt _ j.pos⟩ : Fin ℓ) =
          ⟨(i.val + (m + 1)) % ℓ, Nat.mod_lt _ i.pos⟩ := by
        apply Fin.ext; dsimp only [j]; rw [Nat.mod_add_mod, Nat.add_assoc]
      exact hprev.tail (hstep ▸ hc j)
private lemma reflTransGen_back_of_transGen_self {V : Type*} {G : Digraph V}
    (hfunc : IsFunctional G) {u w : V} (hu : TransGen G.Adj u u)
    (huw : ReflTransGen G.Adj u w) : ReflTransGen G.Adj w u := by
  induction huw using ReflTransGen.head_induction_on with
  | refl => exact hu.to_reflTransGen
  | @head x y hxy _ ih =>
    obtain ⟨z, hxz, hzx⟩ := TransGen.head'_iff.mp hu
    have hzy : z = y := hfunc.eq_of_adj hxz hxy; subst hzy
    exact (ih (TransGen.tail' hzx hxz)).trans hzx
private lemma range_closed_of_cycle {V : Type*} {G : Digraph V} (hfunc : IsFunctional G) {ℓ : ℕ}
    {c : Fin ℓ ↪ V} (hc : ∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    {u w : V} (hu : u ∈ Set.range c) (huw : ReflTransGen G.Adj u w) : w ∈ Set.range c := by
  induction huw with
  | refl => exact hu
  | @tail _ y _ hxy ih =>
    rcases ih with ⟨i, rfl⟩
    exact ⟨⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩, (hfunc.eq_of_adj hxy (hc i)).symm⟩
private lemma cycleVertexSet_eq_range {V : Type*} {G : Digraph V} (hfunc : IsFunctional G)
    {ℓ : ℕ} {c : Fin ℓ ↪ V} (hℓ : 2 ≤ ℓ)
    (hc : ∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    (hreach : ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i)) :
    cycleVertexSet G = Set.range c := by
  ext v; simp only [mem_cycleVertexSet_iff]
  refine ⟨fun hv ↦ let ⟨i, hvi⟩ := hreach v
    range_closed_of_cycle hfunc hc ⟨i, rfl⟩ (reflTransGen_back_of_transGen_self hfunc hv hvi), ?_⟩
  rintro ⟨i, rfl⟩; have hstep := reflTransGen_cycle_step hc i ℓ (by omega)
  have hmod : (⟨(i.val + ℓ) % ℓ, Nat.mod_lt _ i.pos⟩ : Fin ℓ) = i := by
    apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rwa [hmod] at hstep
private lemma cycleLen_eq_of_cycle {V : Type*} [Fintype V] {G : Digraph V}
    (hfunc : IsFunctional G) {ℓ : ℕ} {c : Fin ℓ ↪ V} (hℓ : 2 ≤ ℓ)
    (hc : ∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    (hreach : ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i)) :
    cycleLen G = ℓ := by
  rw [cycleLen_def]; have hset := cycleVertexSet_eq_range hfunc hℓ hc hreach
  have hfin : @Finset.filter V (fun v ↦ v ∈ cycleVertexSet G) (Classical.decPred _) Finset.univ =
      Finset.univ.map c := by ext v; simp [hset]
  rw [hfin, Finset.card_map, Finset.card_univ, Fintype.card_fin]
private lemma isCycleRootedTree_of_iso {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) (h : IsCycleRootedTree G) : IsCycleRootedTree H := by
  obtain ⟨hloop, hfunc, ℓ, c, hℓ, hc, hreach⟩ := h
  refine ⟨φ.isLoopless_iff.mp hloop, (isFunctional_iso_iff φ).mp hfunc, ℓ,
    c.trans φ.toEquiv.toEmbedding, hℓ, fun i ↦ φ.map_rel_iff.mpr (hc i), fun w ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; obtain ⟨i, hui⟩ := hreach u
  exact ⟨i, ReflTransGen.head_induction_on hui .refl fun hxy _ ih ↦
    .head (φ.map_rel_iff.mpr hxy) ih⟩
/-- Digraph isomorphisms preserve and reflect `IsCycleRootedTree`. -/
theorem isCycleRootedTree_iso_iff {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    IsCycleRootedTree G ↔ IsCycleRootedTree H :=
  ⟨isCycleRootedTree_of_iso φ, isCycleRootedTree_of_iso φ.symm⟩
/-- Every finite cycle-rooted tree has cycle length `2 ≤ cycleLen G`. -/
theorem IsCycleRootedTree.two_le_cycleLen {V : Type*} [Fintype V] {G : Digraph V}
    (h : IsCycleRootedTree G) : 2 ≤ cycleLen G := by
  obtain ⟨_, hfunc, ℓ, c, hℓ, hc, hreach⟩ := h; rwa [cycleLen_eq_of_cycle hfunc hℓ hc hreach]
/-- Every finite cycle-rooted tree on `V` has `G.arcCount = Fintype.card V`. -/
theorem IsCycleRootedTree.arcCount_eq_card {V : Type*} [Fintype V] {G : Digraph V}
    (h : IsCycleRootedTree G) : G.arcCount = Fintype.card V := by
  obtain ⟨_, hfunc, ℓ, c, _, hc, hreach⟩ := h
  rw [← hfunc.card_outActiveFinset_eq_arcCount]
  have huniv : outActiveFinset G = Finset.univ := by
    ext v; simp only [mem_outActiveFinset_iff, isOutActive_iff, Finset.mem_univ, iff_true]
    obtain ⟨i, hvi⟩ := hreach v
    rcases ReflTransGen.head_induction_on hvi
      (motive := fun x _ ↦ x = c i ∨ ∃ w, G.Adj x w) (.inl rfl)
      (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with rfl | hex
    · exact ⟨_, hc i⟩
    · exact hex
  rw [huniv, Finset.card_univ]
private lemma reflTransGen_cycleRootedOfTrees_of_fiber {ℓ : ℕ} {β : Fin ℓ → Type*}
    {T : ∀ i, Digraph (β i)} {r : ∀ i, β i} {i : Fin ℓ} {u v : β i}
    (huv : ReflTransGen (T i).Adj u v) :
    ReflTransGen (cycleRootedOfTrees T r).Adj ⟨i, u⟩ ⟨i, v⟩ :=
  ReflTransGen.head_induction_on huv
    (motive := fun a _ ↦ ReflTransGen (cycleRootedOfTrees T r).Adj ⟨i, a⟩ ⟨i, v⟩) .refl
    fun {_ b} hab _ ih ↦ ReflTransGen.head (b := ⟨i, b⟩) (.inl ⟨rfl, hab⟩) ih
/-- For `2 ≤ ℓ` and vertex-rooted trees `(T i, r i)`, `cycleRootedOfTrees T r` is a cycle-rooted
tree. -/
theorem isCycleRootedTree_cycleRootedOfTrees {ℓ : ℕ} {β : Fin ℓ → Type*}
    {T : ∀ i, Digraph (β i)} {r : ∀ i, β i} (hℓ : 2 ≤ ℓ)
    (hT : ∀ i, IsVertexRootedTree (T i) (r i)) :
    IsCycleRootedTree (cycleRootedOfTrees T r) := by
  refine ⟨isLoopless_cycleRootedOfTrees fun i ↦ (hT i).isLoopless,
    isFunctional_cycleRootedOfTrees (fun i ↦ (hT i).isFunctional) (fun i ↦ (hT i).isSink),
    ℓ, ⟨fun i ↦ ⟨i, r i⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩, hℓ,
    fun i ↦ .inr ⟨rfl, fun heq ↦ mod_succ_ne_self hℓ i (congrArg Fin.val heq).symm, rfl, rfl⟩,
    fun ⟨i, u⟩ ↦ ⟨i, reflTransGen_cycleRootedOfTrees_of_fiber
      (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((hT i).2.2 u).choose⟩)⟩⟩
@[simp] theorem cycleLen_cycleRootedOfTrees {ℓ : ℕ} {β : Fin ℓ → Type*} [∀ i, Fintype (β i)]
    {T : ∀ i, Digraph (β i)} {r : ∀ i, β i} (hℓ : 2 ≤ ℓ)
    (hT : ∀ i, IsVertexRootedTree (T i) (r i)) :
    cycleLen (cycleRootedOfTrees T r) = ℓ :=
  cycleLen_eq_of_cycle (isCycleRootedTree_cycleRootedOfTrees hℓ hT).isFunctional hℓ
    (c := ⟨fun i ↦ ⟨i, r i⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩)
    (fun i ↦ .inr ⟨rfl, fun heq ↦ mod_succ_ne_self hℓ i (congrArg Fin.val heq).symm, rfl, rfl⟩)
    fun ⟨i, u⟩ ↦ ⟨i, reflTransGen_cycleRootedOfTrees_of_fiber
      (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((hT i).2.2 u).choose⟩)⟩
private lemma eq_sink_of_functional_reflTransGen {V : Type*} {G : Digraph V}
    (hfunc : IsFunctional G) {s₁ s₂ : V} (hs₁ : G.IsSink s₁) (hs₂ : G.IsSink s₂) {v : V}
    (h₁ : ReflTransGen G.Adj v s₁) (h₂ : ReflTransGen G.Adj v s₂) : s₁ = s₂ := by
  induction h₁ using ReflTransGen.head_induction_on with
  | refl => exact (hs₁.eq_of_reflTransGen h₂).symm
  | @head x y hxy _ ih =>
    rcases ReflTransGen.head_induction_on h₂
      (motive := fun a _ ↦ a = s₂ ∨ ∃ z, G.Adj a z ∧ ReflTransGen G.Adj z s₂) (.inl rfl)
      (fun {a b} hab hzb _ ↦ .inr ⟨b, hab, hzb⟩) with rfl | ⟨z, hxz, hzs₂⟩
    · exact (hs₂ y hxy).elim
    · exact ih ((hfunc.eq_of_adj hxy hxz) ▸ hzs₂)
/-- Every finite cycle-rooted tree `G` is isomorphic to `cycleRootedOfTrees T r` for a family of
finite vertex-rooted trees `(T i, r i)` indexed by `Fin (cycleLen G)`. -/
theorem IsCycleRootedTree.exists_iso_cycleRootedOfTrees.{u} {V : Type u} [Fintype V]
    {G : Digraph V} (h : IsCycleRootedTree G) :
    ∃ (β : Fin (cycleLen G) → Type u) (_ : ∀ i, Fintype (β i))
      (T : ∀ i, Digraph (β i)) (r : ∀ i, β i),
      (∀ i, IsVertexRootedTree (T i) (r i)) ∧
      Nonempty (G.Iso (cycleRootedOfTrees T r)) := by
  classical
  obtain ⟨hloop, hfunc, ℓ₀, c, hℓ, hc, hreach⟩ := h
  have hlen : ℓ₀ = cycleLen G := (cycleLen_eq_of_cycle hfunc hℓ hc hreach).symm; subst hlen
  let G' : Digraph V := ⟨fun u v ↦ G.Adj u v ∧ u ∉ Set.range c⟩
  have hG'_le : G' ≤ G := fun _ _ huv ↦ huv.1
  have hG'_func : IsFunctional G' := hfunc.anti hG'_le
  have hG'_sink : ∀ i : Fin (cycleLen G), G'.IsSink (c i) := fun i _ hw ↦ hw.2 ⟨i, rfl⟩
  have hG'_acyc : G'.IsAcyclic := fun v hvv ↦ by
    have hv_cyc : v ∈ cycleVertexSet G := TransGen.mono hG'_le v v hvv
    rw [cycleVertexSet_eq_range hfunc hℓ hc hreach] at hv_cyc
    rcases hv_cyc with ⟨i, rfl⟩; exact hG'_sink i _ (TransGen.head'_iff.mp hvv).choose_spec.1
  have hG'_reach : ∀ v : V, ∃! i : Fin (cycleLen G), ReflTransGen G'.Adj v (c i) := by
    have : IsTrans V (flip (TransGen G'.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
    have : Std.Irrefl (flip (TransGen G'.Adj)) := ⟨hG'_acyc⟩
    have hwf := Finite.wellFounded_of_trans_of_irrefl (flip (TransGen G'.Adj))
    have hex : ∀ v : V, ∃ i : Fin (cycleLen G), ReflTransGen G'.Adj v (c i) := fun v ↦
      hwf.induction (C := fun x ↦ ∃ i : Fin (cycleLen G), ReflTransGen G'.Adj x (c i)) v fun x ih ↦
        if hx : x ∈ Set.range c then by rcases hx with ⟨i, rfl⟩; exact ⟨i, .refl⟩
        else by
          obtain ⟨i₀, hxi₀⟩ := hreach x
          obtain ⟨y, hxy⟩ : ∃ y, G.Adj x y := by
            rcases ReflTransGen.head_induction_on hxi₀
              (motive := fun a _ ↦ a = c i₀ ∨ ∃ y, G.Adj a y) (.inl rfl)
              (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with rfl | hex'
            · exact (hx ⟨i₀, rfl⟩).elim
            · exact hex'
          obtain ⟨j, hyj⟩ := ih y (.single ⟨hxy, hx⟩); exact ⟨j, .head ⟨hxy, hx⟩ hyj⟩
    intro v; obtain ⟨i, hvi⟩ := hex v
    exact ⟨i, hvi, fun j hvj ↦ c.injective <|
      eq_sink_of_functional_reflTransGen hG'_func (hG'_sink j) (hG'_sink i) hvj hvi⟩
  let S (i : Fin (cycleLen G)) : Set V := {v : V | ReflTransGen G'.Adj v (c i)}
  let β (i : Fin (cycleLen G)) : Type u := ↥(S i)
  let T (i : Fin (cycleLen G)) : Digraph (β i) := G'.induce (S i)
  let r (i : Fin (cycleLen G)) : β i := ⟨c i, .refl⟩
  have htree : ∀ i : Fin (cycleLen G), IsVertexRootedTree (T i) (r i) := fun i ↦
    (isVertexRootedTree_iff_functional_acyclic_sink_reach (G := T i) (r := r i)).mpr
      ⟨isFunctional_induce hG'_func (S i), hG'_acyc.induce (S i),
        fun w hw ↦ hG'_sink i w.1 (Digraph.induce_adj.mp hw), fun x ↦
          ReflTransGen.head_induction_on x.2
            (motive := fun u hu ↦ ReflTransGen (T i).Adj ⟨u, hu⟩ (r i))
            .refl fun hab _ ih ↦ .head (Digraph.induce_adj.mpr hab) ih⟩
  let idx (v : V) : Fin (cycleLen G) := (hG'_reach v).choose
  have hidx_uniq {v : V} {i : Fin (cycleLen G)} (hv : ReflTransGen G'.Adj v (c i)) : i = idx v :=
    (hG'_reach v).choose_spec.2 i hv
  let φ : (cycleRootedOfTrees T r).Iso G :=
    { toFun := fun x ↦ x.2.1
      invFun := fun v ↦ ⟨idx v, ⟨v, (hG'_reach v).choose_spec.1⟩⟩
      left_inv := fun ⟨i, ⟨v, hv⟩⟩ ↦ by have hi : i = idx v := hidx_uniq hv; subst hi; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨v, hv⟩⟩
        change G.Adj u v ↔ (cycleRootedOfTrees T r).Adj ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨v, hv⟩⟩
        rw [cycleRootedOfTrees_adj]
        by_cases huc : u ∈ Set.range c
        · rcases huc with ⟨k, rfl⟩
          have hki : k = i := (hidx_uniq .refl).trans (hidx_uniq hu).symm; subst hki
          let j' : Fin (cycleLen G) := ⟨(k.val + 1) % cycleLen G, Nat.mod_lt _ k.pos⟩
          have hkj' : k ≠ j' := fun heq ↦ mod_succ_ne_self hℓ k (congrArg Fin.val heq).symm
          refine ⟨fun huv ↦ ?_, ?_⟩
          · have hv_eq : v = c j' := hfunc.eq_of_adj huv (hc k); subst hv_eq
            have hj'j : j' = j := (hidx_uniq .refl).trans (hidx_uniq hv).symm; subst hj'j
            exact .inr ⟨rfl, hkj', rfl, rfl⟩
          · rintro (⟨heq, hadj⟩ | ⟨-, -, hmod, hv_eq⟩)
            · dsimp only at heq hadj; subst heq
              exact (hG'_sink k v (Digraph.induce_adj.mp hadj)).elim
            · dsimp only at hmod hv_eq; have hj_eq : j = j' := Fin.ext hmod.symm; subst hj_eq
              have hv_c : v = c j' := congrArg Subtype.val hv_eq; exact hv_c ▸ hc k
        · refine ⟨fun huv ↦ ?_, ?_⟩
          · have hij : i = j := (hidx_uniq hu).trans (hidx_uniq (.head ⟨huv, huc⟩ hv)).symm
            subst hij; exact .inl ⟨rfl, Digraph.induce_adj.mpr ⟨huv, huc⟩⟩
          · rintro (⟨heq, hadj⟩ | ⟨hu_r, -⟩)
            · dsimp only at heq hadj; subst heq; exact (Digraph.induce_adj.mp hadj).1
            · exact (huc ⟨i, (congrArg Subtype.val hu_r).symm⟩).elim }
  exact ⟨β, fun i ↦ Fintype.ofFinite (β i), T, r, htree, ⟨φ.symm⟩⟩
/-- The cycle-rooted star `S_s` whose `i`-th cycle vertex is the root of `S_{s_i}`. -/
def cycleRootedStar {ℓ : ℕ} (s : Fin ℓ → ℕ) : Digraph (Σ i : Fin ℓ, Fin (s i + 1)) :=
  cycleRootedOfTrees (fun i ↦ vertexRootedStar (s i)) (fun _ ↦ 0)
lemma cycleRootedStar_def {ℓ : ℕ} (s : Fin ℓ → ℕ) :
    cycleRootedStar s = cycleRootedOfTrees (fun i ↦ vertexRootedStar (s i)) (fun _ ↦ 0) := by rfl
@[simp, grind =] theorem cycleRootedStar_adj {ℓ : ℕ} (s : Fin ℓ → ℕ)
    (x y : Σ i : Fin ℓ, Fin (s i + 1)) :
    (cycleRootedStar s).Adj x y ↔
      (∃ h : x.1 = y.1, (h ▸ x.2) ≠ 0 ∧ y.2 = 0) ∨
        (x.2 = 0 ∧ x.1 ≠ y.1 ∧ (x.1.val + 1) % ℓ = y.1.val ∧ y.2 = 0) := .rfl
/-- The cycle-rooted path `P_p` whose `i`-th cycle vertex is the root of `P_{p_i}`. -/
def cycleRootedPath {ℓ : ℕ} (p : Fin ℓ → ℕ) : Digraph (Σ i : Fin ℓ, Fin (p i + 1)) :=
  cycleRootedOfTrees (fun i ↦ vertexRootedPath (p i)) (fun _ ↦ 0)
lemma cycleRootedPath_def {ℓ : ℕ} (p : Fin ℓ → ℕ) :
    cycleRootedPath p = cycleRootedOfTrees (fun i ↦ vertexRootedPath (p i)) (fun _ ↦ 0) := by rfl
@[simp, grind =] theorem cycleRootedPath_adj {ℓ : ℕ} (p : Fin ℓ → ℕ)
    (x y : Σ i : Fin ℓ, Fin (p i + 1)) :
    (cycleRootedPath p).Adj x y ↔
      (∃ h : x.1 = y.1, y.2.val + 1 = (h ▸ x.2).val) ∨
        (x.2 = 0 ∧ x.1 ≠ y.1 ∧ (x.1.val + 1) % ℓ = y.1.val ∧ y.2 = 0) := .rfl
/-- The concentrated cycle-rooted star `S_{ℓ, s}` with `s` leaves at cycle vertex `0`. -/
def concentratedCycleRootedStar (ℓ s : ℕ) :
    Digraph (Σ i : Fin ℓ, Fin ((if i.val = 0 then s else 0) + 1)) :=
  cycleRootedStar (ℓ := ℓ) (fun i ↦ if i.val = 0 then s else 0)
lemma concentratedCycleRootedStar_def (ℓ s : ℕ) :
    concentratedCycleRootedStar ℓ s =
      cycleRootedStar (ℓ := ℓ) (fun i ↦ if i.val = 0 then s else 0) := by rfl
/-- The concentrated cycle-rooted path `P_{ℓ, p}` with path length `p` at cycle vertex `0`. -/
def concentratedCycleRootedPath (ℓ p : ℕ) :
    Digraph (Σ i : Fin ℓ, Fin ((if i.val = 0 then p else 0) + 1)) :=
  cycleRootedPath (ℓ := ℓ) (fun i ↦ if i.val = 0 then p else 0)
lemma concentratedCycleRootedPath_def (ℓ p : ℕ) :
    concentratedCycleRootedPath ℓ p =
      cycleRootedPath (ℓ := ℓ) (fun i ↦ if i.val = 0 then p else 0) := by rfl
/-- A cycle-rooted tree `G` is concentrated if at most one cycle vertex receives incoming arcs from
non-cycle vertices. -/
@[expose] def IsConcentratedCycleRootedTree {V : Type*} (G : Digraph V) : Prop :=
  IsCycleRootedTree G ∧
    Set.Subsingleton {w ∈ cycleVertexSet G | ∃ u ∉ cycleVertexSet G, G.Adj u w}
lemma isConcentratedCycleRootedTree_def {V : Type*} (G : Digraph V) :
    IsConcentratedCycleRootedTree G =
      (IsCycleRootedTree G ∧
        Set.Subsingleton {w ∈ cycleVertexSet G | ∃ u ∉ cycleVertexSet G, G.Adj u w}) := by rfl
@[grind =] theorem isConcentratedCycleRootedTree_iff {V : Type*} {G : Digraph V} :
    IsConcentratedCycleRootedTree G ↔
      IsCycleRootedTree G ∧
        Set.Subsingleton {w ∈ cycleVertexSet G | ∃ u ∉ cycleVertexSet G, G.Adj u w} := .rfl
/-- Canonical isomorphism identifying `concentratedCycleRootedStar 1 s` with `vertexRootedStar s`.
-/
def concentratedCycleRootedStarOneIso (s : ℕ) :
    (concentratedCycleRootedStar 1 s).Iso (vertexRootedStar s) :=
  cycleRootedOfTreesOneIso (fun i : Fin 1 ↦ vertexRootedStar (if i.val = 0 then s else 0))
    (fun _ ↦ 0)
/-- Canonical isomorphism identifying `concentratedCycleRootedPath 1 p` with `vertexRootedPath p`.
-/
def concentratedCycleRootedPathOneIso (p : ℕ) :
    (concentratedCycleRootedPath 1 p).Iso (vertexRootedPath p) :=
  cycleRootedOfTreesOneIso (fun i : Fin 1 ↦ vertexRootedPath (if i.val = 0 then p else 0))
    (fun _ ↦ 0)
/-- Canonical isomorphism identifying `cycleDigraph ℓ` with `concentratedCycleRootedStar ℓ 0`. -/
def cycleDigraphIsoConcentratedCycleRootedStarZero (ℓ : ℕ) :
    (cycleDigraph ℓ).Iso (concentratedCycleRootedStar ℓ 0) where
  toFun i := ⟨i, 0⟩; invFun x := x.1; left_inv _ := by rfl
  right_inv := by
    rintro ⟨i, v⟩; refine Sigma.ext rfl (heq_of_eq <| Fin.ext ?_)
    have hlt : v.val < 1 := by simpa only [ite_self] using v.isLt
    simp; omega
  map_rel_iff' := by
    intro i j
    change (concentratedCycleRootedStar ℓ 0).Adj ⟨i, 0⟩ ⟨j, 0⟩ ↔ (cycleDigraph ℓ).Adj i j
    rw [concentratedCycleRootedStar_def, cycleRootedStar_adj, cycleDigraph_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨heq, h0, _⟩ ↦ ?_) fun ⟨_, hne, hmod, _⟩ ↦ ⟨hne, hmod⟩,
      fun ⟨hne, hmod⟩ ↦ .inr ⟨rfl, hne, hmod, rfl⟩⟩
    dsimp only at heq h0; subst heq; exact (h0 rfl).elim
/-- For `2 ≤ ℓ`, `concentratedCycleRootedStar ℓ s` has `ℓ + s` arcs. -/
theorem arcCount_concentratedCycleRootedStar_of_two_le {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) :
    (concentratedCycleRootedStar ℓ s).arcCount = ℓ + s := by
  rw [concentratedCycleRootedStar_def, cycleRootedStar_def,
    arcCount_cycleRootedOfTrees_of_two_le _ _ hℓ]
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  simp_rw [arcCount_vertexRootedStar]
  have heq : (fun i : Fin ℓ ↦ if i.val = 0 then s else 0) = fun i ↦ if i = i₀ then s else 0 := by
    ext i; simp [i₀, Fin.ext_iff]
  rw [heq, Finset.sum_ite_eq' Finset.univ i₀]; simp
@[simp] theorem arcCount_concentratedCycleRootedStar_one (s : ℕ) :
    (concentratedCycleRootedStar 1 s).arcCount = s := by
  rw [(Digraph.Iso.arcCount_eq (concentratedCycleRootedStarOneIso s)).symm,
    arcCount_vertexRootedStar]
/-- For `1 ≤ ℓ`, `concentratedCycleRootedStar ℓ s` has `ℓ + s` vertices. -/
theorem card_concentratedCycleRootedStar {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (Σ i : Fin ℓ, Fin ((if i.val = 0 then s else 0) + 1)) = ℓ + s := by
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  have heq : (fun i : Fin ℓ ↦ if i.val = 0 then s else 0) = fun i ↦ if i = i₀ then s else 0 := by
    ext i; simp [i₀, Fin.ext_iff]
  rw [heq, Finset.sum_ite_eq' Finset.univ i₀]; simp [add_comm]
private lemma mem_cycleVertexSet_iso {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    {x : V} (hx : x ∈ cycleVertexSet G) : φ x ∈ cycleVertexSet H :=
  TransGen.head_induction_on (mem_cycleVertexSet_iff.mp hx)
    (motive := fun u _ ↦ TransGen H.Adj (φ u) (φ x))
    (fun hux ↦ .single (φ.map_rel_iff.mpr hux))
    fun hab _ ih ↦ .head (φ.map_rel_iff.mpr hab) ih
private lemma isConcentratedCycleRootedTree_of_iso {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) (h : IsConcentratedCycleRootedTree G) : IsConcentratedCycleRootedTree H := by
  refine ⟨(isCycleRootedTree_iso_iff φ).mp h.1, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  rcases hw₁ with ⟨hw₁c, u₁, hu₁c, hu₁w₁⟩; rcases hw₂ with ⟨hw₂c, u₂, hu₂c, hu₂w₂⟩
  have hmem : ∀ w ∈ cycleVertexSet H, ∀ u ∉ cycleVertexSet H, H.Adj u w →
      φ.symm w ∈ {v ∈ cycleVertexSet G | ∃ t ∉ cycleVertexSet G, G.Adj t v} :=
    fun w hw u hu huw ↦ ⟨mem_cycleVertexSet_iso φ.symm hw, φ.symm u,
      fun huc ↦ hu (φ.apply_symm_apply u ▸ mem_cycleVertexSet_iso φ huc),
      φ.symm.map_rel_iff.mpr huw⟩
  exact φ.symm.injective (h.2 (hmem w₁ hw₁c u₁ hu₁c hu₁w₁) (hmem w₂ hw₂c u₂ hu₂c hu₂w₂))
/-- Digraph isomorphisms preserve and reflect `IsConcentratedCycleRootedTree`. -/
theorem isConcentratedCycleRootedTree_iso_iff {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) : IsConcentratedCycleRootedTree G ↔ IsConcentratedCycleRootedTree H :=
  ⟨isConcentratedCycleRootedTree_of_iso φ, fun h ↦
    isConcentratedCycleRootedTree_of_iso φ.symm h⟩
private lemma isConcentratedCycleRootedTree_cycleRootedOfTrees {ℓ : ℕ} {β : Fin ℓ → Type*}
    {T : ∀ i, Digraph (β i)} {r : ∀ i, β i} (hℓ : 2 ≤ ℓ)
    (hT : ∀ i, IsVertexRootedTree (T i) (r i)) (i₀ : Fin ℓ)
    (htriv : ∀ i : Fin ℓ, i ≠ i₀ → ∀ u : β i, u = r i) :
    IsConcentratedCycleRootedTree (cycleRootedOfTrees T r) := by
  have hcyc := isCycleRootedTree_cycleRootedOfTrees hℓ hT
  have hrange := cycleVertexSet_eq_range hcyc.isFunctional hℓ
    (c := ⟨fun i ↦ ⟨i, r i⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩)
    (fun i ↦ .inr ⟨rfl, fun heq ↦ mod_succ_ne_self hℓ i (congrArg Fin.val heq).symm, rfl, rfl⟩)
    fun ⟨i, u⟩ ↦ ⟨i, reflTransGen_cycleRootedOfTrees_of_fiber
      (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((hT i).2.2 u).choose⟩)⟩
  refine ⟨hcyc, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have heq_root : ∀ w ∈ {x ∈ cycleVertexSet (cycleRootedOfTrees T r) |
      ∃ u ∉ cycleVertexSet (cycleRootedOfTrees T r), (cycleRootedOfTrees T r).Adj u x},
      w = ⟨i₀, r i₀⟩ := fun w ⟨hwc, u, huc, huw⟩ ↦ by
    rw [hrange] at hwc huc
    rcases hwc with ⟨iw, rfl⟩
    rcases (cycleRootedOfTrees_adj T r u ⟨iw, r iw⟩).mp huw with ⟨hfst, -⟩ | ⟨hu_r, -⟩
    · have hiw : iw = i₀ := by
        by_contra hne
        exact huc ⟨u.1, Sigma.ext rfl (heq_of_eq (htriv u.1 (hfst ▸ hne) u.2).symm)⟩
      subst hiw; rfl
    · exact (huc ⟨u.1, Sigma.ext rfl (heq_of_eq hu_r.symm)⟩).elim
  exact (heq_root w₁ hw₁).trans (heq_root w₂ hw₂).symm
/-- For `2 ≤ ℓ`, `concentratedCycleRootedStar ℓ s` is a concentrated cycle-rooted tree. -/
theorem isConcentratedCycleRootedTree_concentratedCycleRootedStar {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) :
    IsConcentratedCycleRootedTree (concentratedCycleRootedStar ℓ s) := by
  rw [concentratedCycleRootedStar_def, cycleRootedStar_def]
  refine isConcentratedCycleRootedTree_cycleRootedOfTrees hℓ
    (fun i ↦ isVertexRootedTree_vertexRootedStar _) ⟨0, by omega⟩ fun i hne u ↦ ?_
  have h0 : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
  have hu := u.isLt; simp only [h0, ↓reduceIte, zero_add] at hu
  exact Fin.ext (by simp only [Fin.val_zero]; omega)
/-- For `2 ≤ ℓ`, `concentratedCycleRootedPath ℓ p` is a concentrated cycle-rooted tree. -/
theorem isConcentratedCycleRootedTree_concentratedCycleRootedPath {ℓ p : ℕ} (hℓ : 2 ≤ ℓ) :
    IsConcentratedCycleRootedTree (concentratedCycleRootedPath ℓ p) := by
  rw [concentratedCycleRootedPath_def, cycleRootedPath_def]
  refine isConcentratedCycleRootedTree_cycleRootedOfTrees hℓ
    (fun i ↦ isVertexRootedTree_vertexRootedPath _) ⟨0, by omega⟩ fun i hne u ↦ ?_
  have h0 : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
  have hu := u.isLt; simp only [h0, ↓reduceIte, zero_add] at hu
  exact Fin.ext (by simp only [Fin.val_zero]; omega)
/-- For `2 ≤ ℓ`, `cycleDigraph ℓ` is a concentrated cycle-rooted tree. -/
theorem isConcentratedCycleRootedTree_cycleDigraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsConcentratedCycleRootedTree (cycleDigraph ℓ) :=
  (isConcentratedCycleRootedTree_iso_iff (cycleDigraphIsoConcentratedCycleRootedStarZero ℓ)).mpr
    (isConcentratedCycleRootedTree_concentratedCycleRootedStar hℓ)
end ElementaryDigraphs

/-! ### Section 4: Functional Digraph Decomposition -/

section FunctionalDecomposition
private lemma reflTransGen_comparable_of_functional {V : Type*} {G : Digraph V}
    (hfunc : IsFunctional G) {u z₁ z₂ : V} (h₁ : ReflTransGen G.Adj u z₁)
    (h₂ : ReflTransGen G.Adj u z₂) :
    ReflTransGen G.Adj z₁ z₂ ∨ ReflTransGen G.Adj z₂ z₁ := by
  induction h₁ using ReflTransGen.head_induction_on with
  | refl => exact .inl h₂
  | @head a b hab hbz₁ ih =>
    rcases ReflTransGen.head_induction_on h₂
      (motive := fun x _ ↦ x = z₂ ∨ ∃ b', G.Adj x b' ∧ ReflTransGen G.Adj b' z₂) (.inl rfl)
      (fun {x y} hxy hyz₂ _ ↦ .inr ⟨y, hxy, hyz₂⟩) with rfl | ⟨b', hab', hb'z₂⟩
    · exact .inr (.head hab hbz₁)
    · exact ih ((hfunc.eq_of_adj hab hab') ▸ hb'z₂)
private lemma confluent_of_toWCC_eq {V : Type*} {G : Digraph V} (hfunc : IsFunctional G) {u v : V}
    (h : G.toWCC u = G.toWCC v) : ∃ z : V, ReflTransGen G.Adj u z ∧ ReflTransGen G.Adj v z := by
  obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp h; clear h
  induction p with
  | nil => exact ⟨_, .refl, .refl⟩
  | @cons x y w hadj _ ih =>
    obtain ⟨z, hyz, hwz⟩ := ih
    rcases hadj.2 with hxy | hyx
    · exact ⟨z, .head hxy hyz, hwz⟩
    · rcases reflTransGen_comparable_of_functional hfunc (.single hyx) hyz with hxz | hzx
      · exact ⟨z, hxz, hwz⟩
      · exact ⟨x, .refl, hwz.trans hzx⟩
private lemma induce_wcc_reflTransGen {V : Type*} {G : Digraph V} {W : G.WCC} {u z : V}
    (hu : u ∈ W.carrier) (huz : ReflTransGen G.Adj u z) :
    ∃ hz : z ∈ W.carrier, ReflTransGen (G.induce W.carrier).Adj ⟨u, hu⟩ ⟨z, hz⟩ := by
  induction huz using ReflTransGen.head_induction_on with
  | refl => exact ⟨hu, .refl⟩
  | @head a b hab _ ih =>
    obtain ⟨hz, hbz'⟩ := ih (Digraph.WCC.mem_carrier_of_adj_left hu hab)
    exact ⟨hz, .head (Digraph.induce_adj.mpr hab) hbz'⟩
private lemma isVertexRootedTree_of_wcc_acyclic {V : Type*} [Finite V] {G : Digraph V}
    (hfunc : IsFunctional G) (W : G.WCC) (hacyc : (G.induce W.carrier).IsAcyclic) :
    ∃ r : ↥W.carrier, IsVertexRootedTree (G.induce W.carrier) r := by
  let D := G.induce W.carrier; have : Nonempty ↥W.carrier := W.carrier_nonempty.to_subtype
  obtain ⟨r, hr_src⟩ := (Digraph.isAcyclic_reverse_iff.mpr hacyc).exists_isSource
  have hr : D.IsSink r := Digraph.isSource_reverse_iff.mp hr_src
  refine ⟨r, (isVertexRootedTree_iff_functional_acyclic_sink_reach (G := D) (r := r)).mpr
    ⟨isFunctional_induce hfunc W.carrier, hacyc, hr, fun x ↦ ?_⟩⟩
  obtain ⟨z, hxz, hrz⟩ := confluent_of_toWCC_eq hfunc (x.2.trans r.2.symm)
  obtain ⟨hz, hxz'⟩ := induce_wcc_reflTransGen x.2 hxz
  obtain ⟨_, hrz'⟩ := induce_wcc_reflTransGen r.2 hrz
  exact (Subtype.ext (congrArg Subtype.val (hr.eq_of_reflTransGen hrz')).symm) ▸ hxz'
private lemma isCycleRootedTree_of_wcc_not_acyclic {V : Type*} {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) (W : G.WCC)
    (hnot : ¬ (G.induce W.carrier).IsAcyclic) :
    IsCycleRootedTree (G.induce W.carrier) := by
  classical
  let D := G.induce W.carrier
  have hD_loop : D.IsLoopless := hloop.induce W.carrier
  have hD_func : IsFunctional D := isFunctional_induce hfunc W.carrier
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ↥W.carrier, TransGen D.Adj w₀ w₀ := by
    by_contra hall; exact hnot fun w hw ↦ hall ⟨w, hw⟩
  let f (x : ↥W.carrier) : ↥W.carrier := if h : ∃ y, D.Adj x y then h.choose else x
  have hf_step : ∀ {x : ↥W.carrier}, TransGen D.Adj x x →
      D.Adj x (f x) ∧ TransGen D.Adj (f x) (f x) := fun {x} hxx ↦ by
    obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hxx; have hex : ∃ z, D.Adj x z := ⟨y, hxy⟩
    have hfx : D.Adj x (f x) := by dsimp only [f]; split_ifs; exact hex.choose_spec
    exact ⟨hfx, TransGen.tail' ((hD_func.eq_of_adj hxy hfx) ▸ hyx) hfx⟩
  have hf_cyc : ∀ {u : ↥W.carrier}, TransGen D.Adj u u → ∀ k : ℕ,
      TransGen D.Adj (f^[k] u) (f^[k] u) := fun huu k ↦
    Nat.rec huu (fun _ ih ↦ by rw [Function.iterate_succ_apply']; exact (hf_step ih).2) k
  have hex_ret : ∃ k : ℕ, 1 ≤ k ∧ f^[k] w₀ = w₀ := by
    have htrans : ∀ {u v : ↥W.carrier}, TransGen D.Adj u v → TransGen D.Adj u u →
        ∃ k : ℕ, 1 ≤ k ∧ f^[k] u = v := fun huv ↦ by
      induction huv with
      | single huz => exact fun huu ↦ ⟨1, le_rfl, hD_func.eq_of_adj (hf_step huu).1 huz⟩
      | @tail _ _ _ hxy ih =>
        intro huu; obtain ⟨k, hk, rfl⟩ := ih huu; refine ⟨k + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply']; exact hD_func.eq_of_adj (hf_step (hf_cyc huu k)).1 hxy
    exact htrans hw₀ hw₀
  let ℓ : ℕ := Nat.find hex_ret
  have hℓ_spec : 1 ≤ ℓ ∧ f^[ℓ] w₀ = w₀ := Nat.find_spec hex_ret
  have hℓ_two : 2 ≤ ℓ := by
    by_contra hlt; have hℓ1 : ℓ = 1 := by omega
    have hadj0 := (hf_step hw₀).1; rw [show f w₀ = w₀ by simpa [hℓ1] using hℓ_spec.2] at hadj0
    exact hD_loop w₀ hadj0
  let c : Fin ℓ ↪ ↥W.carrier :=
    { toFun := fun i ↦ f^[i.val] w₀
      inj' := fun i j hij ↦ by
        by_contra hne; have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij.symm (Ne.symm hne) (Ne.symm hne_val) (by omega)
        dsimp only at hij
        have hm_eq : f^[ℓ - j.val + i.val] w₀ = w₀ := by
          rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (le_of_lt j.isLt), hℓ_spec.2]
        exact Nat.find_min hex_ret (by have := j.isLt; omega) ⟨by have := j.isLt; omega, hm_eq⟩ }
  refine ⟨hD_loop, hD_func, ℓ, c, hℓ_two, fun i ↦ ?_, fun x ↦ ?_⟩
  · have hadj := (hf_step (hf_cyc hw₀ i.val)).1
    have hnext : c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ = f (f^[i.val] w₀) := by
      change f^[(i.val + 1) % ℓ] w₀ = f (f^[i.val] w₀)
      by_cases hi : i.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hi, Function.iterate_succ_apply']
      · have heq : i.val + 1 = ℓ := by have := i.isLt; omega
        calc f^[(i.val + 1) % ℓ] w₀ = w₀ := by rw [heq, Nat.mod_self, Function.iterate_zero_apply]
          _ = f^[ℓ] w₀ := hℓ_spec.2.symm
          _ = f^[i.val + 1] w₀ := by rw [heq]
          _ = f (f^[i.val] w₀) := Function.iterate_succ_apply' f i.val w₀
    exact hnext ▸ hadj
  · obtain ⟨z, hxz, hw₀z⟩ := confluent_of_toWCC_eq hfunc (x.2.trans w₀.2.symm)
    obtain ⟨_, hxz'⟩ := induce_wcc_reflTransGen x.2 hxz
    obtain ⟨_, hw₀z'⟩ := induce_wcc_reflTransGen w₀.2 hw₀z
    exact ⟨⟨0, by omega⟩, hxz'.trans (reflTransGen_back_of_transGen_self hD_func hw₀ hw₀z')⟩
/-- Every finite loopless functional digraph decomposes up to digraph isomorphism as a disjoint
union of vertex-rooted trees and cycle-rooted trees. -/
theorem exists_functional_digraph_decomposition.{u} {V : Type u} [Finite V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) :
    ∃ (sv sc : ℕ) (α : Fin sv → Type u) (γ : Fin sc → Type u)
      (_ : ∀ i, Fintype (α i)) (_ : ∀ j, Fintype (γ j))
      (Tv : ∀ i, Digraph (α i)) (rv : ∀ i, α i) (Tc : ∀ j, Digraph (γ j)),
      (∀ i, IsVertexRootedTree (Tv i) (rv i)) ∧
      (∀ j, IsCycleRootedTree (Tc j)) ∧
      Nonempty (G.Iso ((Digraph.sigma Tv).sum (Digraph.sigma Tc))) := by
  classical
  have : Fintype G.WCC := Fintype.ofFinite G.WCC
  let P (W : G.WCC) : Prop := (G.induce W.carrier).IsAcyclic
  let sv := Fintype.card {W : G.WCC // P W}; let sc := Fintype.card {W : G.WCC // ¬ P W}
  let eV : {W : G.WCC // P W} ≃ Fin sv := Fintype.equivFin _
  let eC : {W : G.WCC // ¬ P W} ≃ Fin sc := Fintype.equivFin _
  let α (i : Fin sv) : Type u := ↥(eV.symm i).1.carrier
  let γ (j : Fin sc) : Type u := ↥(eC.symm j).1.carrier
  let Tv (i : Fin sv) : Digraph (α i) := G.induce (eV.symm i).1.carrier
  let Tc (j : Fin sc) : Digraph (γ j) := G.induce (eC.symm j).1.carrier
  choose rv hrv using fun i : Fin sv ↦
    isVertexRootedTree_of_wcc_acyclic hfunc (eV.symm i).1 (eV.symm i).2
  let ψ : ((Digraph.sigma Tv).sum (Digraph.sigma Tc)).Iso G :=
    { toFun := Sum.elim (fun x ↦ x.2.1) (fun y ↦ y.2.1)
      invFun := fun v ↦
        if hp : P (G.toWCC v) then .inl ⟨eV ⟨G.toWCC v, hp⟩, ⟨v, by simp⟩⟩
        else .inr ⟨eC ⟨G.toWCC v, hp⟩, ⟨v, by simp⟩⟩
      left_inv := by
        rintro (⟨i, ⟨v, hv⟩⟩ | ⟨j, ⟨v, hv⟩⟩)
        · have hW : G.toWCC v = (eV.symm i).1 := hv; have hp : P (G.toWCC v) := hW ▸ (eV.symm i).2
          dsimp only [Sum.elim]; split_ifs
          have hi : eV ⟨G.toWCC v, hp⟩ = i := eV.symm.injective (by simp [hW]); subst hi; rfl
        · have hW : G.toWCC v = (eC.symm j).1 := hv; have hp : ¬ P (G.toWCC v) := hW ▸ (eC.symm j).2
          dsimp only [Sum.elim]; split_ifs
          have hj : eC ⟨G.toWCC v, hp⟩ = j := eC.symm.injective (by simp [hW]); subst hj; rfl
      right_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
      map_rel_iff' := by
        rintro (⟨i₁, ⟨u, hu⟩⟩ | ⟨j₁, ⟨u, hu⟩⟩) (⟨i₂, ⟨v, hv⟩⟩ | ⟨j₂, ⟨v, hv⟩⟩)
        · change G.Adj u v ↔ (Digraph.sigma Tv).Adj ⟨i₁, ⟨u, hu⟩⟩ ⟨i₂, ⟨v, hv⟩⟩
          refine ⟨fun huv ↦ ?_, fun ⟨hi, hadj⟩ ↦ by
            dsimp only at hi hadj; subst hi; exact Digraph.induce_adj.mp hadj⟩
          have hi : i₁ = i₂ := eV.symm.injective <| Subtype.ext <|
            hu.symm.trans ((Digraph.toWCC_eq_of_adj huv).trans hv)
          subst hi; exact ⟨rfl, Digraph.induce_adj.mpr huv⟩
        · change G.Adj u v ↔ False; simp only [iff_false]; intro huv
          exact (eC.symm j₂).2 ((hu.symm.trans ((Digraph.toWCC_eq_of_adj huv).trans hv)) ▸
            (eV.symm i₁).2)
        · change G.Adj u v ↔ False; simp only [iff_false]; intro huv
          exact (eC.symm j₁).2 ((hu.symm.trans ((Digraph.toWCC_eq_of_adj huv).trans hv)).symm ▸
            (eV.symm i₂).2)
        · change G.Adj u v ↔ (Digraph.sigma Tc).Adj ⟨j₁, ⟨u, hu⟩⟩ ⟨j₂, ⟨v, hv⟩⟩
          refine ⟨fun huv ↦ ?_, fun ⟨hj, hadj⟩ ↦ by
            dsimp only at hj hadj; subst hj; exact Digraph.induce_adj.mp hadj⟩
          have hj : j₁ = j₂ := eC.symm.injective <| Subtype.ext <|
            hu.symm.trans ((Digraph.toWCC_eq_of_adj huv).trans hv)
          subst hj; exact ⟨rfl, Digraph.induce_adj.mpr huv⟩ }
  exact ⟨sv, sc, α, γ, fun i ↦ Fintype.ofFinite (α i), fun j ↦ Fintype.ofFinite (γ j), Tv, rv, Tc,
    hrv, fun j ↦ isCycleRootedTree_of_wcc_not_acyclic hloop hfunc (eC.symm j).1 (eC.symm j).2,
    ⟨ψ.symm⟩⟩
end FunctionalDecomposition

/-! ### Section 5: Successor-Closed Subsets & Counting Polynomials -/

section CountingPolynomials
/-- A vertex subset `U ⊆ V` is successor-closed in `G` if every outgoing neighbor of a vertex in `U`
also belongs to `U`. -/
@[expose] def IsSuccessorClosed {V : Type*} (G : Digraph V) (U : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ U → G.Adj u v → v ∈ U
lemma isSuccessorClosed_def {V : Type*} (G : Digraph V) (U : Set V) :
    IsSuccessorClosed G U = ∀ ⦃u v : V⦄, u ∈ U → G.Adj u v → v ∈ U := by rfl
@[grind =] theorem isSuccessorClosed_iff {V : Type*} {G : Digraph V} {U : Set V} :
    IsSuccessorClosed G U ↔ ∀ ⦃u v : V⦄, u ∈ U → G.Adj u v → v ∈ U := .rfl
@[simp] theorem isSuccessorClosed_empty {V : Type*} (G : Digraph V) :
    IsSuccessorClosed G (∅ : Set V) := fun _ _ hu _ ↦ hu.elim
@[simp] theorem isSuccessorClosed_univ {V : Type*} (G : Digraph V) :
    IsSuccessorClosed G (Set.univ : Set V) := fun _ _ _ _ ↦ trivial
/-- Union of successor-closed subsets is successor-closed. -/
theorem IsSuccessorClosed.union {V : Type*} {G : Digraph V} {U₁ U₂ : Set V}
    (h₁ : IsSuccessorClosed G U₁) (h₂ : IsSuccessorClosed G U₂) :
    IsSuccessorClosed G (U₁ ∪ U₂) :=
  fun _ _ hu huv ↦ hu.elim (fun h ↦ .inl (h₁ h huv)) (fun h ↦ .inr (h₂ h huv))
/-- Intersection of successor-closed subsets is successor-closed. -/
theorem IsSuccessorClosed.inter {V : Type*} {G : Digraph V} {U₁ U₂ : Set V}
    (h₁ : IsSuccessorClosed G U₁) (h₂ : IsSuccessorClosed G U₂) :
    IsSuccessorClosed G (U₁ ∩ U₂) := fun _ _ hu huv ↦ ⟨h₁ hu.1 huv, h₂ hu.2 huv⟩
/-- Successor-closedness is antitone in the digraph: deleting arcs preserves successor-closedness.
-/
theorem IsSuccessorClosed.anti {V : Type*} {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {U : Set V}
    (h : IsSuccessorClosed G₂ U) : IsSuccessorClosed G₁ U := fun _ _ hu huv ↦ h hu (hle huv)
/-- The finite family `ℱ_G` of successor-closed subsets of a finite digraph `G`. -/
noncomputable def successorClosedFinset {V : Type*} [Fintype V] (G : Digraph V) :
    Finset (Finset V) := by
  classical exact Finset.univ.filter fun U : Finset V ↦ IsSuccessorClosed G (U : Set V)
lemma successorClosedFinset_def {V : Type*} [Fintype V] (G : Digraph V) :
    successorClosedFinset G =
      (by
        classical
        exact Finset.univ.filter fun U : Finset V ↦ IsSuccessorClosed G (U : Set V)) := by
  rfl
@[simp, grind =] theorem mem_successorClosedFinset_iff {V : Type*} [Fintype V] {G : Digraph V}
    {U : Finset V} : U ∈ successorClosedFinset G ↔ IsSuccessorClosed G (U : Set V) := by
  classical simp [successorClosedFinset]
/-- The successor-closed counting polynomial `P_G(X) = ∑_{U ∈ ℱ_G} X^{|U|}` in `ℝ[X]`. -/
noncomputable def countingPoly {V : Type*} [Fintype V] (G : Digraph V) : Polynomial ℝ :=
  ∑ U ∈ successorClosedFinset G, Polynomial.X ^ U.card
lemma countingPoly_def {V : Type*} [Fintype V] (G : Digraph V) :
    countingPoly G = ∑ U ∈ successorClosedFinset G, Polynomial.X ^ U.card := by rfl
/-- The `t`-th coefficient of `countingPoly G` counts successor-closed subsets of size `t`. -/
theorem coeff_countingPoly {V : Type*} [Fintype V] (G : Digraph V) (t : ℕ) :
    (countingPoly G).coeff t = ((successorClosedFinset G).filter (fun U ↦ U.card = t)).card := by
  rw [countingPoly_def,
    show (∑ U ∈ successorClosedFinset G, (Polynomial.X : Polynomial ℝ) ^ U.card).coeff t =
      ∑ U ∈ successorClosedFinset G, ((Polynomial.X : Polynomial ℝ) ^ U.card).coeff t from
      map_sum (Polynomial.lcoeff ℝ t) _ _, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases hUt : t = U.card
  · subst hUt; simp [Polynomial.coeff_X_pow]
  · have hUt' : U.card ≠ t := Ne.symm hUt; simp [Polynomial.coeff_X_pow, hUt, hUt']
/-- Every counting polynomial has nonnegative coefficients (`0 ≼ countingPoly G`). -/
theorem zero_coeffLe_countingPoly {V : Type*} [Fintype V] (G : Digraph V) :
    0 ≼ countingPoly G := fun t ↦ by
  rw [Polynomial.coeff_zero, coeff_countingPoly]; exact Nat.cast_nonneg _
/-- Every counting polynomial dominates `1` (`1 ≼ countingPoly G`), witnessed by `∅ ∈ ℱ_G`. -/
theorem one_coeffLe_countingPoly {V : Type*} [Fintype V] (G : Digraph V) :
    1 ≼ countingPoly G := fun t ↦ by
  rw [Polynomial.coeff_one, coeff_countingPoly]; split_ifs with ht
  · subst ht; exact_mod_cast Finset.card_pos.mpr ⟨∅, by simp⟩
  · exact Nat.cast_nonneg _
/-- Isomorphic finite digraphs have identical successor-closed counting polynomials. -/
theorem countingPoly_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : Digraph V}
    {H : Digraph W} (φ : G.Iso H) : countingPoly G = countingPoly H := by
  classical
  rw [countingPoly_def, countingPoly_def]
  refine Finset.sum_bij (fun U _ ↦ U.map φ.toEquiv.toEmbedding) ?_ ?_ ?_ (fun _ _ ↦ by simp)
  · intro U hU; rw [mem_successorClosedFinset_iff] at hU ⊢; intro x y hx hxy
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx ⊢
    rcases hx with ⟨u, hu, rfl⟩; obtain ⟨v, rfl⟩ := φ.surjective y
    exact ⟨v, hU hu (φ.map_rel_iff.mp hxy), rfl⟩
  · intro U₁ _ U₂ _ heq; ext u
    simpa only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      φ.injective.eq_iff, exists_eq_right] using Finset.ext_iff.mp heq (φ u)
  · intro U' hU'; refine ⟨U'.map φ.symm.toEquiv.toEmbedding, ?_, Finset.ext fun w ↦ ?_⟩
    · rw [mem_successorClosedFinset_iff] at hU' ⊢; intro u v hu huv
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hu ⊢
      rcases hu with ⟨x, hx, rfl⟩; obtain ⟨y, rfl⟩ := φ.symm.surjective v
      exact ⟨y, hU' hx (φ.symm.map_rel_iff.mp huv), rfl⟩
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨u, ⟨y, hy, hyu⟩, huw⟩ ↦ by subst huw; subst hyu; simpa using hy,
        fun hw ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩⟩
/-- Disjoint union product rule for successor-closed counting polynomials. -/
theorem countingPoly_sum {U W : Type*} [Fintype U] [Fintype W] (G : Digraph U) (H : Digraph W) :
    countingPoly (G.sum H) = countingPoly G * countingPoly H := by
  classical
  rw [countingPoly_def, countingPoly_def, countingPoly_def, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : Finset U × Finset W) _ ↦ p.1.disjSum p.2) ?_ ?_ ?_
    fun ⟨_, _⟩ _ ↦ by rw [Finset.card_disjSum, pow_add]).symm
  · rintro ⟨S₁, S₂⟩ hp; rcases Finset.mem_product.mp hp with ⟨hS₁, hS₂⟩
    rw [mem_successorClosedFinset_iff] at hS₁ hS₂ ⊢
    rintro (u₁ | w₁) (u₂ | w₂) hmem hadj
    · simp only [Finset.mem_coe, Finset.mem_disjSum, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
        and_false, exists_false, or_false] at hmem ⊢; exact hS₁ hmem hadj
    · exact hadj.elim
    · exact hadj.elim
    · simp only [Finset.mem_coe, Finset.mem_disjSum, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or] at hmem ⊢; exact hS₂ hmem hadj
  · rintro ⟨S₁, S₂⟩ _ ⟨T₁, T₂⟩ _ heq
    exact Prod.ext (Finset.ext fun u ↦ by simpa using Finset.ext_iff.mp heq (.inl u))
      (Finset.ext fun w ↦ by simpa using Finset.ext_iff.mp heq (.inr w))
  · intro S hS; rw [mem_successorClosedFinset_iff] at hS
    let S₁ : Finset U := Finset.univ.filter fun u ↦ Sum.inl u ∈ S
    let S₂ : Finset W := Finset.univ.filter fun w ↦ Sum.inr w ∈ S
    refine ⟨(S₁, S₂), Finset.mem_product.mpr ⟨?_, ?_⟩, by ext (u | w) <;> simp [S₁, S₂]⟩
    · rw [mem_successorClosedFinset_iff]; intro u₁ u₂ hu₁ hu₁₂
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hu₁ ⊢
      exact hS hu₁ hu₁₂
    · rw [mem_successorClosedFinset_iff]; intro w₁ w₂ hw₁ hw₁₂
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hw₁ ⊢
      exact hS hw₁ hw₁₂
/-- Indexed disjoint union product rule for successor-closed counting polynomials. -/
theorem countingPoly_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (D : ∀ i, Digraph (β i)) : countingPoly (Digraph.sigma D) = ∏ i, countingPoly (D i) := by
  classical
  have hsub : ∀ s : Finset ι,
      countingPoly (Digraph.sigma fun i : ↥s ↦ D i.1) = ∏ i ∈ s, countingPoly (D i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, countingPoly_def]
      have hsing : successorClosedFinset (Digraph.sigma fun i : ↥(∅ : Finset ι) ↦ D i.1) = {∅} := by
        ext U; simp only [mem_successorClosedFinset_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ Finset.eq_empty_of_isEmpty U, fun h ↦ by
          rw [h, Finset.coe_empty]; exact isSuccessorClosed_empty _⟩
      rw [hsing, Finset.sum_singleton, Finset.card_empty, pow_zero]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih, ← countingPoly_sum]
      let ESub : Digraph (Σ i : ↥s, β i.1) := Digraph.sigma fun i : ↥s ↦ D i.1
      let EIns : Digraph (Σ i : ↥(insert a s), β i.1) :=
        Digraph.sigma fun i : ↥(insert a s) ↦ D i.1
      let isoIns : ((D a).sum ESub).Iso EIns :=
        { toFun := Sum.elim (fun v ↦ ⟨⟨a, Finset.mem_insert_self a s⟩, v⟩)
            (fun ⟨⟨i, hi⟩, v⟩ ↦ ⟨⟨i, Finset.mem_insert_of_mem hi⟩, v⟩)
          invFun := fun ⟨⟨i, hi⟩, v⟩ ↦ if hia : i = a then .inl (hia ▸ v)
            else .inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩, v⟩
          left_inv := by
            rintro (v | ⟨⟨i, hi⟩, v⟩)
            · simp
            · have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
              dsimp only [Sum.elim]; split_ifs with hia; exacts [(hne hia).elim, rfl]
          right_inv := by
            rintro ⟨⟨i, hi⟩, v⟩; dsimp only; split_ifs with hia; · subst hia; rfl
            · rfl
          map_rel_iff' := by
            rintro (v₁ | ⟨⟨i₁, hi₁⟩, v₁⟩) (v₂ | ⟨⟨i₂, hi₂⟩, v₂⟩)
            · change EIns.Adj ⟨⟨a, _⟩, v₁⟩ ⟨⟨a, _⟩, v₂⟩ ↔ (D a).Adj v₁ v₂
              simp [EIns, Digraph.sigma_adj_mk_mk]
            · change EIns.Adj ⟨⟨a, _⟩, v₁⟩ ⟨⟨i₂, _⟩, v₂⟩ ↔ False
              simp only [iff_false, EIns, Digraph.sigma_def, Subtype.mk.injEq, not_exists]
              rintro rfl; exact (ha hi₂).elim
            · change EIns.Adj ⟨⟨i₁, _⟩, v₁⟩ ⟨⟨a, _⟩, v₂⟩ ↔ False
              simp only [iff_false, EIns, Digraph.sigma_def, Subtype.mk.injEq, not_exists]
              rintro rfl; exact (ha hi₁).elim
            · change EIns.Adj ⟨⟨i₁, _⟩, v₁⟩ ⟨⟨i₂, _⟩, v₂⟩ ↔
                ESub.Adj ⟨⟨i₁, hi₁⟩, v₁⟩ ⟨⟨i₂, hi₂⟩, v₂⟩
              by_cases hij : i₁ = i₂
              · subst hij; simp [EIns, ESub, Digraph.sigma_adj_mk_mk]
              · simp [EIns, ESub, Digraph.sigma_def, hij] }
      exact (countingPoly_eq_of_iso isoIns).symm
  rw [← hsub Finset.univ]
  let EUniv : Digraph (Σ i : ↥(Finset.univ : Finset ι), β i.1) :=
    Digraph.sigma fun i : ↥(Finset.univ : Finset ι) ↦ D i.1
  let isoUniv : (Digraph.sigma D).Iso EUniv :=
    { toFun := fun ⟨i, v⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, v⟩, invFun := fun ⟨i, v⟩ ↦ ⟨i.1, v⟩
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := by
        rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
        change EUniv.Adj ⟨⟨i₁, Finset.mem_univ i₁⟩, v₁⟩ ⟨⟨i₂, Finset.mem_univ i₂⟩, v₂⟩ ↔
          (Digraph.sigma D).Adj ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
        by_cases hij : i₁ = i₂
        · subst hij; simp [EUniv, Digraph.sigma_adj_mk_mk]
        · simp [EUniv, Digraph.sigma_def, hij] }
  exact countingPoly_eq_of_iso isoUniv
/-- An edgeless digraph on `V` has counting polynomial `(1 + X) ^ (Fintype.card V)`. -/
@[simp] theorem countingPoly_bot {V : Type*} [Fintype V] :
    countingPoly (⊥ : Digraph V) = (1 + Polynomial.X) ^ Fintype.card V := by
  classical
  let D : ∀ _ : V, Digraph Unit := fun _ ↦ ⊥
  have hiso : (⊥ : Digraph V).Iso (Digraph.sigma D) :=
    { toFun := fun v ↦ ⟨v, ()⟩, invFun := fun x ↦ x.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ()⟩ ↦ rfl, map_rel_iff' := by intro _ _; simp [D, Digraph.sigma_def] }
  have hunit : countingPoly (⊥ : Digraph Unit) = 1 + Polynomial.X := by
    have huniv : successorClosedFinset (⊥ : Digraph Unit) = {∅, {()}} := by
      ext U; simp only [mem_successorClosedFinset_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ ?_, fun _ _ _ _ h ↦ h.elim⟩
      by_cases hU : () ∈ U
      · right; ext x; cases x; simpa using hU
      · left; ext x; cases x; simpa using hU
    rw [countingPoly_def, huniv, Finset.sum_pair (by simp : (∅ : Finset Unit) ≠ {()})]; simp
  rw [countingPoly_eq_of_iso hiso, countingPoly_sigma]; simp [D, hunit]
/-- At `ℓ = 1`, `concentratedCycleRootedStar 1 s` has the same counting polynomial as
`vertexRootedStar s`. -/
theorem countingPoly_concentratedCycleRootedStar_one (s : ℕ) :
    countingPoly (concentratedCycleRootedStar 1 s) = countingPoly (vertexRootedStar s) :=
  countingPoly_eq_of_iso (concentratedCycleRootedStarOneIso s)
/-- At `ℓ = 1`, `concentratedCycleRootedPath 1 p` has the same counting polynomial as
`vertexRootedPath p`. -/
@[simp] theorem countingPoly_concentratedCycleRootedPath_one (p : ℕ) :
    countingPoly (concentratedCycleRootedPath 1 p) = countingPoly (vertexRootedPath p) :=
  countingPoly_eq_of_iso (concentratedCycleRootedPathOneIso p)
/-- Antitonicity of `countingPoly` with respect to spanning subdigraph inclusion. -/
theorem countingPoly_anti {V : Type*} [Fintype V] {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) :
    countingPoly G₂ ≼ countingPoly G₁ := fun t ↦ by
  rw [coeff_countingPoly, coeff_countingPoly]
  exact_mod_cast Finset.card_le_card fun U hU ↦ by
    simp only [Finset.mem_filter, mem_successorClosedFinset_iff] at hU ⊢
    exact ⟨hU.1.anti hle, hU.2⟩
/-- Deleting a single arc `(u, v)` from a finite digraph coefficient-wise increases `countingPoly`.
-/
theorem countingPoly_le_deleteArc {V : Type*} [Fintype V] (G : Digraph V) (u v : V) :
    countingPoly G ≼ countingPoly (G.deleteArc u v) :=
  countingPoly_anti (G.deleteArc_le u v)
end CountingPolynomials

/-! ### Section 6: Bollobás & Skew Set-Pair Combinatorial Lemmas -/

section BollobasSetPairLemmas
private lemma choose_middle_mono : Monotone (fun m : ℕ ↦ m.choose (m / 2)) :=
  monotone_nat_of_le_succ fun k ↦
    (Nat.choose_le_choose (k / 2) (Nat.le_succ k)).trans (Nat.choose_le_middle (k / 2) (k + 1))
private lemma exists_mem_of_not_inter_subset {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : ¬ A ∩ B ⊆ C) : ∃ x ∈ A, x ∈ B := by
  by_contra hall; refine h fun x hx ↦ False.elim ?_
  rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩; exact hall ⟨x, hxA, hxB⟩
/-- Bollobás's set-pair combinatorial lemma: if `A i` and `B i` are disjoint finite sets with
`(A i).card + (B i).card ≤ m` and `A i ∩ B j ⊈ B i` for all `i ≠ j`, then `n ≤ m.choose (m / 2)`. -/
theorem bollobas_combinatorial_lemma {α : Type*} [DecidableEq α] {n m : ℕ}
    {A B : Fin n → Finset α} (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcard : ∀ i, (A i).card + (B i).card ≤ m)
    (hcross : ∀ i j, i ≠ j → ¬ A i ∩ B j ⊆ B i) :
    n ≤ m.choose (m / 2) := by
  have hsum : (∑ i : Fin n, (((A i).card + (B i).card).choose (A i).card : ℚ)⁻¹) ≤ 1 :=
    PaperLib.Finset.sum_inv_choose_add_le_one_of_isCrossDisjointPairs ⟨hdisj, fun i j hij ↦
      Finset.not_disjoint_iff.mpr (exists_mem_of_not_inter_subset (hcross i j hij))⟩
  have hpos_M : (0 : ℚ) < (m.choose (m / 2) : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self m 2)
  have hterm : ∀ i : Fin n,
      (m.choose (m / 2) : ℚ)⁻¹ ≤ (((A i).card + (B i).card).choose (A i).card : ℚ)⁻¹ := fun i ↦
    inv_anti₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _))
      (by exact_mod_cast (Nat.choose_le_middle _ _).trans (choose_middle_mono (hcard i)))
  have hlow : (n : ℚ) * (m.choose (m / 2) : ℚ)⁻¹ ≤ 1 :=
    calc (n : ℚ) * (m.choose (m / 2) : ℚ)⁻¹ = ∑ _ : Fin n, (m.choose (m / 2) : ℚ)⁻¹ := by simp
      _ ≤ ∑ i : Fin n, (((A i).card + (B i).card).choose (A i).card : ℚ)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ 1 := hsum
  have hq := mul_le_mul_of_nonneg_right hlow hpos_M.le
  rw [mul_assoc, inv_mul_cancel₀ hpos_M.ne', mul_one, one_mul] at hq; exact_mod_cast hq
/-- Skew set-pair combinatorial lemma (Hegedűs–Frankl): if `A i, B i` are disjoint subsets of a
finite universe `α` of size `Fintype.card α ≤ m` satisfying `A i ∩ B j ⊈ B i` for all `i < j`,
then `n ≤ (m + 1) * m.choose (m / 2)`. -/
theorem skew_combinatorial_lemma {α : Type*} [Fintype α] [DecidableEq α] {n m : ℕ}
    {A B : Fin n → Finset α} (hm : Fintype.card α ≤ m) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i < j → ¬ A i ∩ B j ⊆ B i) :
    n ≤ (m + 1) * m.choose (m / 2) := by
  classical
  let M : ℕ := Fintype.card α
  let pos (π : Numbering α) (i : Fin n) : Fin (M + 1) :=
    if hA : (A i).Nonempty then ⟨(((A i).image π).max' (hA.image π)).val + 1, by
      have := (((A i).image π).max' (hA.image π)).isLt; omega⟩ else ⟨0, by omega⟩
  have hpos_lt : ∀ (π : Numbering α) (i : Fin n) {x : α}, x ∈ A i → (π x).val < (pos π i).val := by
    intro π i x hx; have hA : (A i).Nonempty := ⟨x, hx⟩; dsimp only [pos]; split_ifs
    exact Nat.lt_succ_of_le (Finset.le_max' _ _ (Finset.mem_image_of_mem π hx))
  have hpos_le : ∀ (π : Numbering α) (i : Fin n),
      PaperLib.Numbering.SeparatesPair π (A i) (B i) →
      ∀ {y : α}, y ∈ B i → (pos π i).val ≤ (π y).val := by
    intro π i hsep y hy; dsimp only [pos]; split_ifs with hA
    · change (((A i).image π).max' (hA.image π)).val + 1 ≤ (π y).val
      rcases Finset.mem_image.mp (Finset.max'_mem ((A i).image π) (hA.image π)) with ⟨a, ha, hπa⟩
      have hlt : (π a).val < (π y).val := hsep ha hy; have hval := congrArg Fin.val hπa; omega
    · exact Nat.zero_le _
  have hfiber : ∀ π : Numbering α,
      (Finset.univ.filter fun i : Fin n ↦
        PaperLib.Numbering.SeparatesPair π (A i) (B i)).card ≤ M + 1 := fun π ↦ by
    rw [← Fintype.card_fin (M + 1), ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (pos π) (fun _ _ ↦ Finset.mem_univ _) ?_
    intro i₁ hi₁ i₂ hi₂ h; by_contra hne; wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact this hi₂ hi₁ h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨x, hxA, hxB⟩ := exists_mem_of_not_inter_subset (hcross i₁ i₂ hlt)
    have h₁ := hpos_lt π i₁ hxA; have h₂ := hpos_le π i₂ (Finset.mem_filter.mp hi₂).2 hxB
    rw [h] at h₁; omega
  have hsum_sep :
      (∑ i : Fin n, (PaperLib.Numbering.separatingFinset (A i) (B i)).card) ≤
        (M + 1) * M.factorial := by
    calc (∑ i : Fin n, (PaperLib.Numbering.separatingFinset (A i) (B i)).card)
        = ∑ π : Numbering α,
            (Finset.univ.filter fun i : Fin n ↦
              PaperLib.Numbering.SeparatesPair π (A i) (B i)).card := by
          simp_rw [PaperLib.Numbering.separatingFinset_def, Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _ : Numbering α, (M + 1) := Finset.sum_le_sum fun π _ ↦ hfiber π
      _ = (M + 1) * M.factorial := by simp [Fintype.card_numbering, mul_comm, M]
  have hterm : ∀ i : Fin n, M.factorial ≤
      (PaperLib.Numbering.separatingFinset (A i) (B i)).card * m.choose (m / 2) := fun i ↦ by
    have hcard_i : (A i).card + (B i).card ≤ m := by
      rw [← Finset.card_union_of_disjoint (hdisj i)]; exact (Finset.card_le_univ _).trans hm
    rw [← PaperLib.Numbering.card_separatingFinset_mul_choose (hdisj i)]
    exact Nat.mul_le_mul_left _ ((Nat.choose_le_middle _ _).trans (choose_middle_mono hcard_i))
  have hmul : n * M.factorial ≤ ((m + 1) * m.choose (m / 2)) * M.factorial :=
    calc n * M.factorial = ∑ _ : Fin n, M.factorial := by simp
      _ ≤ ∑ i : Fin n,
            (PaperLib.Numbering.separatingFinset (A i) (B i)).card * m.choose (m / 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin n, (PaperLib.Numbering.separatingFinset (A i) (B i)).card) *
            m.choose (m / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((M + 1) * M.factorial) * m.choose (m / 2) := Nat.mul_le_mul_right _ hsum_sep
      _ = ((M + 1) * m.choose (m / 2)) * M.factorial := by ring
      _ ≤ ((m + 1) * m.choose (m / 2)) * M.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm 1))
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos M)
/-- Skew set-pair combinatorial lemma specialized to the canonical universe `Fin m`. -/
theorem skew_combinatorial_lemma_fin {n m : ℕ} {A B : Fin n → Finset (Fin m)}
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i < j → ¬ A i ∩ B j ⊆ B i) :
    n ≤ (m + 1) * m.choose (m / 2) :=
  skew_combinatorial_lemma (Fintype.card_fin m).le hdisj hcross
end BollobasSetPairLemmas
end Papers.arxiv_2608_27145
