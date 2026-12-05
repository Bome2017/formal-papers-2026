module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.Preliminaries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples for Uniform Broadcasting MERWs (Items 1a-1b)

Constructs concrete counterexamples on the canonical hypergraph, simplex, and tensor carriers
of `Defs.lean` witnessing the boundary-support failure of strictly positive scaling (`1a`) and the
mismatch between the unweighted `tensorKL` objective and unexponentiated outer-product scaling under
non-uniform stationary distributions (`1b`) in Problem 1 and Proposition 1
(`main.tex:233-300`), together with shared concrete finite-hypergraph helpers used across
downstream counterexample modules. All theorems use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Convexity

/-! ### Shared Concrete Finite-Tuple and Directed-Edge Helpers -/

/-- Builds a directed `2`-edge `({u}, {v})` with disjointness witness `u ≠ v`. -/
def mkDiEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : DirectedHyperedge (Fin n) :=
  ⟨{u}, {v}, Finset.singleton_nonempty u, Finset.singleton_nonempty v,
    Finset.disjoint_singleton.mpr h⟩

/-- Computable `Finset (DirectedHyperedge (Fin n))` induced by an irreflexive adjacency
predicate `R` on `Fin n`, avoiding any global `DecidableEq (DirectedHyperedge V)` instance. -/
def digraphEdgesFinset {n : ℕ} (R : Fin n → Fin n → Bool)
    (hR : ∀ u v, R u v = true → u ≠ v) : Finset (DirectedHyperedge (Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun x ↦ R x.1 x.2 = true)).attach.map
    ⟨fun x ↦ mkDiEdge x.1.1 x.1.2
        (hR _ _ ((Finset.mem_filter (p := fun y : Fin n × Fin n ↦ R y.1 y.2 = true)).mp x.2).2), by
      rintro ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ heq
      exact Subtype.ext (Prod.ext
        (Finset.singleton_injective (congrArg DirectedHyperedge.tail heq))
        (Finset.singleton_injective (congrArg DirectedHyperedge.head heq)))⟩

/-- Every digraph built from `digraphEdgesFinset` is `2`-uniform with one tail vertex per edge. -/
theorem isOneTailUniform_digraphEdgesFinset {n : ℕ} (R : Fin n → Fin n → Bool)
    (hR : ∀ u v, R u v = true → u ≠ v) :
    IsOneTailUniform 2 ⟨(digraphEdgesFinset R hR : Set (DirectedHyperedge (Fin n)))⟩ := by
  refine isOneTailUniform_iff.mpr ⟨le_rfl, fun e he ↦ ?_⟩
  rw [Finset.mem_coe, digraphEdgesFinset, Finset.mem_map] at he
  rcases he with ⟨x, _, rfl⟩
  exact ⟨Finset.card_singleton _, Finset.card_singleton _⟩

/-- Every digraph built from `digraphEdgesFinset` is `2`-uniform with one head vertex per edge. -/
theorem isOneHeadUniform_digraphEdgesFinset {n : ℕ} (R : Fin n → Fin n → Bool)
    (hR : ∀ u v, R u v = true → u ≠ v) :
    IsOneHeadUniform 2 ⟨(digraphEdgesFinset R hR : Set (DirectedHyperedge (Fin n)))⟩ := by
  refine isOneHeadUniform_iff.mpr ⟨le_rfl, fun e he ↦ ?_⟩
  rw [Finset.mem_coe, digraphEdgesFinset, Finset.mem_map] at he
  rcases he with ⟨x, _, rfl⟩
  exact ⟨Finset.card_singleton _, Finset.card_singleton _⟩

/-- Edge-membership criterion for digraphs built from `digraphEdgesFinset`. -/
theorem mem_digraphEdgesFinset_iff {n : ℕ} (R : Fin n → Fin n → Bool)
    (hR : ∀ u v, R u v = true → u ≠ v) (x y : Fin n) :
    (∃ e ∈ (digraphEdgesFinset R hR : Set (DirectedHyperedge (Fin n))),
      e.tail = {x} ∧ e.head = {y}) ↔ R x y = true := by
  constructor
  · rintro ⟨e, he, het, heh⟩
    rw [Finset.mem_coe, digraphEdgesFinset, Finset.mem_map] at he
    rcases he with ⟨⟨⟨u, v⟩, huv⟩, _, rfl⟩
    have hu : u = x := Finset.singleton_injective het
    have hv : v = y := Finset.singleton_injective heh
    simpa [hu, hv] using (Finset.mem_filter.mp huv).2
  · intro hxy
    refine ⟨mkDiEdge x y (hR x y hxy), ?_, rfl, rfl⟩
    rw [Finset.mem_coe, digraphEdgesFinset, Finset.mem_map]
    exact ⟨⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩,
      Finset.mem_attach _ _, rfl⟩

/-- Out-degree formula for digraphs built from `digraphEdgesFinset`. -/
theorem directedOutDegree_digraphEdgesFinset {n : ℕ} (R : Fin n → Fin n → Bool)
    (hR : ∀ u v, R u v = true → u ≠ v) (v : Fin n) :
    directedOutDegree ⟨(digraphEdgesFinset R hR : Set (DirectedHyperedge (Fin n)))⟩ v =
      #(Finset.univ.filter fun y : Fin n ↦ R v y) := by
  classical
  rw [directedOutDegree_apply, ncard_filter_coe_finset]
  symm
  refine Finset.card_bij (fun y hy ↦ mkDiEdge v y (hR v y (Finset.mem_filter.mp hy).2))
    (fun y hy ↦ Finset.mem_filter.mpr ⟨?_, rfl⟩)
    (fun y₁ _ y₂ _ heq ↦ Finset.singleton_injective (congrArg DirectedHyperedge.head heq))
    (fun e he ↦ ?_)
  · rw [digraphEdgesFinset, Finset.mem_map]
    exact ⟨⟨(v, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  · have he1 := (Finset.mem_filter.mp he).1
    have he2 := (Finset.mem_filter.mp he).2
    rw [digraphEdgesFinset, Finset.mem_map] at he1
    rcases he1 with ⟨⟨⟨u, y⟩, huy⟩, _, rfl⟩
    have hu : u = v := Finset.singleton_injective he2
    subst hu
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huy).2⟩, rfl⟩

/-- Eta-expansion for `Fin 2 → α`. -/
theorem fin2_eta {α : Type*} (j : Fin 2 → α) : ![j 0, j 1] = j := by
  funext i; fin_cases i <;> rfl

/-- Eta-expansion for `Fin 3 → α`. -/
theorem fin3_eta {α : Type*} (j : Fin 3 → α) : ![j 0, j 1, j 2] = j := by
  funext i; fin_cases i <;> rfl

/-- Eta-expansion for `Fin 4 → α`. -/
theorem fin4_eta {α : Type*} (j : Fin 4 → α) : ![j 0, j 1, j 2, j 3] = j := by
  funext i; fin_cases i <;> rfl

/-- Membership criterion in `PosProbSimplex 2`. -/
theorem posProb2_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1) :
    ![a, b] ∈ PosProbSimplex 2 :=
  mem_posProbSimplex_iff.mpr ⟨⟨fun i ↦ by fin_cases i <;> [exact ha.le; exact hb.le],
    by simpa [Fin.sum_univ_two] using hs⟩, fun i ↦ by fin_cases i <;> assumption⟩

/-- Membership criterion in `PosProbSimplex 3`. -/
theorem posProb3_mem {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 1) : ![a, b, c] ∈ PosProbSimplex 3 :=
  mem_posProbSimplex_iff.mpr ⟨⟨fun i ↦ by fin_cases i <;> [exact ha.le; exact hb.le; exact hc.le],
    by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       linarith⟩, fun i ↦ by fin_cases i <;> assumption⟩

/-- Every order-`2` cubical tensor is vacuously front-symmetric. -/
theorem isFrontSymmetric_two {n : ℕ} (T : CubicalTensor 2 n) : IsFrontSymmetric T := by
  rw [isFrontSymmetric_iff]; intro σ hσ j
  have h0 : σ 0 = 0 := hσ 0 rfl
  have h1 : σ 1 = 1 := Fin.ext (by
    have := (σ 1).isLt
    have hne : (σ 1).val ≠ 0 :=
      fun h ↦ absurd (σ.injective ((Fin.ext h).trans h0.symm)) (by decide)
    omega)
  congr 1; funext i; fin_cases i <;> simp [h0, h1]

/-- Every order-`2` cubical tensor is vacuously back-symmetric. -/
theorem isBackSymmetric_two {n : ℕ} (T : CubicalTensor 2 n) : IsBackSymmetric T := by
  rw [isBackSymmetric_iff]; intro σ hσ j
  have h1 : σ 1 = 1 := hσ 1 rfl
  have h0 : σ 0 = 0 := Fin.ext (by
    have := (σ 0).isLt
    have hne : (σ 0).val ≠ 1 :=
      fun h ↦ absurd (σ.injective ((Fin.ext h).trans h1.symm)) (by decide)
    omega)
  congr 1; funext i; fin_cases i <;> simp [h0, h1]

/-- An order-`3` cubical tensor invariant under swapping modes `1` and `2` is front-symmetric. -/
theorem isFrontSymmetric_three_of_swap {n : ℕ} (T : CubicalTensor 3 n)
    (hsw : ∀ a b c : Fin n, T ![a, c, b] = T ![a, b, c]) : IsFrontSymmetric T := by
  rw [isFrontSymmetric_iff]; intro σ hσ j
  have h0 : σ 0 = 0 := hσ 0 rfl
  have hne1 : (σ 1).val ≠ 0 :=
    fun h ↦ absurd (σ.injective ((Fin.ext h).trans h0.symm)) (by decide)
  have hne2 : (σ 2).val ≠ 0 :=
    fun h ↦ absurd (σ.injective ((Fin.ext h).trans h0.symm)) (by decide)
  have h12 : (σ 1).val ≠ (σ 2).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  have hv1 := (σ 1).isLt; have hv2 := (σ 2).isLt
  rcases (by omega : ((σ 1).val = 1 ∧ (σ 2).val = 2) ∨ ((σ 1).val = 2 ∧ (σ 2).val = 1)) with
    ⟨h1v, h2v⟩ | ⟨h1v, h2v⟩
  · have h1 : σ 1 = 1 := Fin.ext h1v; have h2 : σ 2 = 2 := Fin.ext h2v
    congr 1; funext i; fin_cases i <;> simp [h0, h1, h2]
  · have h1 : σ 1 = 2 := Fin.ext h1v; have h2 : σ 2 = 1 := Fin.ext h2v
    rw [← fin3_eta j, ← hsw (j 0) (j 1) (j 2)]
    congr 1; funext i; fin_cases i <;> simp [h0, h1, h2]

/-- Sum over `Fin 2 → Fin n` decomposed as nested sums. -/
theorem sum_fin2 {n : ℕ} (f : (Fin 2 → Fin n) → ℝ) :
    (∑ j : Fin 2 → Fin n, f j) = ∑ a : Fin n, ∑ b : Fin n, f ![a, b] := by
  let e : Fin n × Fin n ≃ (Fin 2 → Fin n) :=
    ⟨fun ab ↦ ![ab.1, ab.2], fun j ↦ (j 0, j 1), fun ⟨_, _⟩ ↦ rfl, fun j ↦ fin2_eta j⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl

/-- Sum over `Fin 3 → Fin n` decomposed as nested sums. -/
theorem sum_fin3 {n : ℕ} (f : (Fin 3 → Fin n) → ℝ) :
    (∑ j : Fin 3 → Fin n, f j) = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, f ![a, b, c] := by
  let e : Fin n × Fin n × Fin n ≃ (Fin 3 → Fin n) :=
    ⟨fun x ↦ ![x.1, x.2.1, x.2.2], fun j ↦ (j 0, j 1, j 2),
      fun ⟨_, _, _⟩ ↦ rfl, fun j ↦ fin3_eta j⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rfl

/-- Sum over `Fin 4 → Fin n` decomposed as nested sums. -/
theorem sum_fin4 {n : ℕ} (f : (Fin 4 → Fin n) → ℝ) :
    (∑ j : Fin 4 → Fin n, f j) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f ![a, b, c, d] := by
  let e : Fin n × Fin n × Fin n × Fin n ≃ (Fin 4 → Fin n) :=
    ⟨fun x ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2], fun j ↦ (j 0, j 1, j 2, j 3),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun j ↦ fin4_eta j⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rfl

/-- Explicit `k = 2` expansion of `broadcastRowSum`. -/
theorem broadcastRowSum_two {n : ℕ} (B : CubicalTensor 2 n) (a : Fin n) :
    broadcastRowSum B a = ∑ b : Fin n, B ![a, b] := by
  rw [broadcastRowSum_of_pos (by omega), Finset.sum_filter, sum_fin2]
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

/-- Explicit `k = 2` expansion of `broadcastStep`. -/
theorem broadcastStep_two {n : ℕ} (B : CubicalTensor 2 n) (p : Fin n → ℝ) (r : Fin n) :
    broadcastStep B p r = ∑ a : Fin n, p a * B ![a, r] := by
  rw [broadcastStep_of_two_le (by omega), Finset.sum_filter, sum_fin2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp

/-- Explicit `k = 3` expansion of `broadcastRowSum`. -/
theorem broadcastRowSum_three {n : ℕ} (B : CubicalTensor 3 n) (a : Fin n) :
    broadcastRowSum B a = ∑ b : Fin n, ∑ c : Fin n, B ![a, b, c] := by
  rw [broadcastRowSum_of_pos (by omega), Finset.sum_filter, sum_fin3]
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

/-- Explicit `k = 3` expansion of `broadcastStep`. -/
theorem broadcastStep_three {n : ℕ} (B : CubicalTensor 3 n) (p : Fin n → ℝ) (r : Fin n) :
    broadcastStep B p r = ∑ a : Fin n, ∑ c : Fin n, p a * B ![a, r, c] := by
  rw [broadcastStep_of_two_le (by omega), Finset.sum_filter, sum_fin3]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp

/-- Explicit `k = 4` expansion of `broadcastRowSum`. -/
theorem broadcastRowSum_four {n : ℕ} (B : CubicalTensor 4 n) (a : Fin n) :
    broadcastRowSum B a = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, B ![a, b, c, d] := by
  rw [broadcastRowSum_of_pos (by omega), Finset.sum_filter, sum_fin4]
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

/-- Explicit `k = 4` expansion of `broadcastStep`. -/
theorem broadcastStep_four {n : ℕ} (B : CubicalTensor 4 n) (p : Fin n → ℝ) (r : Fin n) :
    broadcastStep B p r = ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n, p a * B ![a, r, c, d] := by
  rw [broadcastStep_of_two_le (by omega), Finset.sum_filter, sum_fin4]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp

/-- Explicit `k = 2` evaluation of `broadcastScale`. -/
theorem broadcastScale_two_apply {n : ℕ} (K : CubicalTensor 2 n) (u v : Fin n → ℝ)
    (a b : Fin n) : broadcastScale K u v ![a, b] = K ![a, b] * u a * v b := by
  rw [broadcastScale_apply_of_pos (by omega)]
  have h : (Finset.univ.filter fun i : Fin 2 ↦ 0 < i.val) = {1} := by decide
  rw [h, Finset.prod_singleton]; rfl

/-- Explicit `k = 3` evaluation of `broadcastScale`. -/
theorem broadcastScale_three_apply {n : ℕ} (K : CubicalTensor 3 n) (u v : Fin n → ℝ)
    (a b c : Fin n) : broadcastScale K u v ![a, b, c] = K ![a, b, c] * u a * (v b * v c) := by
  rw [broadcastScale_apply_of_pos (by omega)]
  have h : (Finset.univ.filter fun i : Fin 3 ↦ 0 < i.val) = {1, 2} := by decide
  rw [h, Finset.prod_pair (by decide)]; rfl

/-- Explicit `k = 4` evaluation of `broadcastScale`. -/
theorem broadcastScale_four_apply {n : ℕ} (K : CubicalTensor 4 n) (u v : Fin n → ℝ)
    (a b c d : Fin n) :
    broadcastScale K u v ![a, b, c, d] = K ![a, b, c, d] * u a * (v b * v c * v d) := by
  rw [broadcastScale_apply_of_pos (by omega)]
  have h : (Finset.univ.filter fun i : Fin 4 ↦ 0 < i.val) = {1, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  change K ![a, b, c, d] * u a * (v b * (v c * v d)) = _; ring

/-- Explicit `k = 2` evaluation of `receiverFinset`. -/
theorem receiverFinset_two {n : ℕ} (j : Fin 2 → Fin n) : receiverFinset j = {j 1} := by
  have h : (Finset.univ.filter fun i : Fin 2 ↦ 0 < i.val) = {1} := by decide
  rw [receiverFinset_apply, h, Finset.image_singleton]

/-- Explicit `k = 2` evaluation of `tailFinset`. -/
theorem tailFinset_two {n : ℕ} (j : Fin 2 → Fin n) : tailFinset j = {j 0} := by
  have h : (Finset.univ.filter fun i : Fin 2 ↦ i.val + 1 < 2) = {0} := by decide
  rw [tailFinset_apply, h, Finset.image_singleton]

/-- Explicit `k = 2` evaluation of `snocTuple`. -/
theorem snocTuple_one_eq {n : ℕ} (a : Fin 1 → Fin n) (b : Fin n) :
    snocTuple a b = ![a 0, b] := by
  funext i; fin_cases i
  · exact snocTuple_apply_lt (k := 2) a b 0 (by decide)
  · exact snocTuple_apply_last (k := 2) a b 1 (by decide)

/-- Explicit `k = 2` expansion of `mergeOutSum`. -/
theorem mergeOutSum_two {n : ℕ} (M : CubicalTensor 2 n) (a : Fin 1 → Fin n) :
    mergeOutSum M a = ∑ b : Fin n, M ![a 0, b] := by
  rw [mergeOutSum_apply]; exact Finset.sum_congr rfl fun b _ ↦ congr_arg M (snocTuple_one_eq a b)

/-- Explicit `k = 2` expansion of `mergeStep`. -/
theorem mergeStep_two {n : ℕ} (M : CubicalTensor 2 n) (p : Fin n → ℝ) (r : Fin n) :
    mergeStep M p r = ∑ a : Fin n, p a * M ![a, r] := by
  rw [mergeStep_apply]
  let e : Fin n ≃ (Fin 1 → Fin n) := ⟨fun a _ ↦ a, fun a ↦ a 0, fun _ ↦ rfl,
    fun a ↦ funext fun q ↦ by fin_cases q; rfl⟩
  rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Fin.prod_univ_one, snocTuple_one_eq]; rfl

/-- At arity `k = 2`, `mergeAdjTensor` agrees with `broadcastAdjTensor`. -/
theorem mergeAdjTensor_two_eq_broadcastAdjTensor {n : ℕ} (H : DirectedHypergraph (Fin n)) :
    mergeAdjTensor 2 n H = broadcastAdjTensor 2 n H := by
  classical
  funext j
  rw [congr_fun (mergeAdjTensor_def 2 n H) j, congr_fun (broadcastAdjTensor_def 2 n H) j]
  dsimp only
  have h0 : ∀ h, (⟨0, h⟩ : Fin 2) = 0 := fun _ ↦ rfl
  have h1 : ∀ h, (⟨1, h⟩ : Fin 2) = 1 := fun _ ↦ rfl
  simp only [Nat.zero_lt_two, ↓reduceDIte, tailFinset_two, receiverFinset_two,
    Finset.card_singleton, Nat.reduceSub, Nat.factorial_one, Nat.cast_one, mul_one,
    directedTailSetDegree_apply, directedOutDegree_apply, h0, h1]

/-- At arity `k = 2`, `MergeFeasible` coincides with `BroadcastFeasible`. -/
theorem mem_mergeFeasible_two_iff {n : ℕ} {p : Fin n → ℝ} {A M : CubicalTensor 2 n} :
    M ∈ MergeFeasible 2 n p A ↔ M ∈ BroadcastFeasible 2 n p A := by
  rw [mem_mergeFeasible_iff, mem_mergeAdmissible_iff, isOutputStochasticMerge_iff,
    mem_broadcastFeasible_iff, mem_broadcastAdmissible_iff]
  refine ⟨fun ⟨⟨⟨hnn, _, hOut⟩, hSt⟩, hSup⟩ ↦ ⟨⟨hnn, isFrontSymmetric_two M, fun a ↦ ?_, ?_⟩, hSup⟩,
    fun ⟨⟨hnn, _, hRow, hSt⟩, hSup⟩ ↦ ⟨⟨⟨hnn, isBackSymmetric_two M, fun a ↦ ?_⟩, ?_⟩, hSup⟩⟩
  · rw [broadcastRowSum_two, ← mergeOutSum_two M (fun _ ↦ a)]; exact hOut (fun _ ↦ a)
  · ext r; rw [broadcastStep_two, ← mergeStep_two, hSt]
  · rw [mergeOutSum_two, ← broadcastRowSum_two]; exact hRow (a 0)
  · ext r; rw [mergeStep_two, ← broadcastStep_two, hSt]

/-- At arity `k = 2`, `mergePrior` agrees with `broadcastPrior`. -/
theorem mergePrior_two_eq_broadcastPrior {n : ℕ} (p : Fin n → ℝ) (A : CubicalTensor 2 n) :
    mergePrior p A = broadcastPrior p A := by
  funext j; rw [mergePrior_apply_of_le (by omega), broadcastPrior_apply_of_pos (by omega),
    Fin.prod_univ_one, initTuple_apply]; rfl

/-- Entrywise Bregman divergence `(x log(x / a) - y log(y / a)) - (x - y)(log(y / a) + 1)`. -/
noncomputable def bregDiff (x y a : ℝ) : ℝ :=
  (x * Real.log (x / a) - y * Real.log (y / a)) - (x - y) * (Real.log (y / a) + 1)

theorem bregDiff_def (x y a : ℝ) :
    bregDiff x y a =
      (x * Real.log (x / a) - y * Real.log (y / a)) - (x - y) * (Real.log (y / a) + 1) := by rfl

@[simp]
theorem bregDiff_zero_zero (a : ℝ) : bregDiff 0 0 a = 0 := by simp [bregDiff]

/-- Nonnegativity and strict positivity outside `x = y` of `bregDiff`. -/
theorem bregDiff_nonneg {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ha : 0 < a) :
    0 ≤ bregDiff x y a ∧ (bregDiff x y a = 0 → x = y) := by
  dsimp only [bregDiff]
  rcases eq_or_lt_of_le hx with rfl | hxp
  · simp only [zero_mul, zero_sub]; exact ⟨by linarith, fun h ↦ by linarith⟩
  · have hlog : Real.log (x / a) - Real.log (y / a) = -Real.log (y / x) := by
      rw [show y / x = (y / a) / (x / a) by field_simp,
        Real.log_div (div_pos hy ha).ne' (div_pos hxp ha).ne']; ring
    have hid : (x * Real.log (x / a) - y * Real.log (y / a)) -
        (x - y) * (Real.log (y / a) + 1) = x * ((y / x - 1) - Real.log (y / x)) := by
      have h1 : (x * Real.log (x / a) - y * Real.log (y / a)) -
          (x - y) * (Real.log (y / a) + 1) = x * (Real.log (x / a) - Real.log (y / a)) -
          (x - y) := by ring
      rw [h1, hlog]; field_simp; ring
    have hle := Real.log_le_sub_one_of_pos (div_pos hy hxp)
    refine ⟨by nlinarith, fun heq ↦ ?_⟩; by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hy hxp)
      (fun h1 ↦ hne ((div_eq_one_iff_eq hxp.ne').mp h1).symm)
    nlinarith

private lemma mul_log_div_sub_le {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    y * Real.log (y / a) - x * Real.log (x / a) ≤
      (y - x) + (y - x) ^ 2 / x + (y - x) * Real.log (x / a) := by
  rw [show y / a = (y / x) * (x / a) by field_simp,
    Real.log_mul (div_pos hy hx).ne' (div_pos hx ha).ne']
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hy.le
  have halg : y * (y / x - 1) = (y - x) + (y - x) ^ 2 / x := by field_simp; ring
  linarith

/-! ### Shared Concrete Counterexample Graphs (`bridgeHypergraph`, `K_3`, `K_2`) -/

private def bridgeRel (a b : Fin 4) : Bool :=
  decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))

private def completeRel {n : ℕ} (a b : Fin n) : Bool :=
  decide (a ≠ b)

/-- A `2`-uniform one-tail directed hypergraph on `4` vertices consisting of two directed
`2`-cycles `0 ↔ 1` and `2 ↔ 3` linked by a bridge `0 → 2`. -/
def bridgeHypergraph : DirectedHypergraph (Fin 4) where
  edges := (digraphEdgesFinset bridgeRel (by decide) : Set (DirectedHyperedge (Fin 4)))

/-- Uniform stationary distribution `(1/4, 1/4, 1/4, 1/4)` on `Fin 4`. -/
noncomputable def uniformProb4 : Fin 4 → ℝ := fun _ ↦ 1 / 4

/-- The unique stationary broadcasting transition kernel on `bridgeHypergraph` for `uniformProb4`,
which assigns zero transition probability to the bridge edge `(0, 2)`. -/
def bridgeOptimalKernel : CubicalTensor 2 4 := fun j ↦
  if (j 0 = 0 ∧ j 1 = 1) ∨ (j 0 = 1 ∧ j 1 = 0) ∨ (j 0 = 2 ∧ j 1 = 3) ∨ (j 0 = 3 ∧ j 1 = 2)
  then 1 else 0

/-- Complete `2`-uniform directed graph on `Fin 3` (`6` off-diagonal directed edges). -/
def completeDigraph3 : DirectedHypergraph (Fin 3) where
  edges := (digraphEdgesFinset (completeRel (n := 3)) (fun _ _ h ↦ of_decide_eq_true h) :
    Set (DirectedHyperedge (Fin 3)))

/-- Strictly positive non-uniform target distribution `(5/22, 8/22, 9/22)` on `Fin 3`. -/
noncomputable def nonuniformProb3 : Fin 3 → ℝ := ![5 / 22, 8 / 22, 9 / 22]

/-- The unique outer-product-scaled kernel in `BroadcastFeasible` on `completeDigraph3` for
`nonuniformProb3` (the minimizer of `pivotWeightedBroadcastKL`). -/
noncomputable def scaledKernelK3 : CubicalTensor 2 3 := fun j ↦
  match j 0, j 1 with
  | 0, 1 => 2 / 5 | 0, 2 => 3 / 5 | 1, 0 => 1 / 4
  | 1, 2 => 3 / 4 | 2, 0 => 1 / 3 | 2, 1 => 2 / 3 | _, _ => 0

/-- Complete `2`-uniform directed graph on `Fin 2` (`0 ↔ 1`). -/
def completeDigraph2 : DirectedHypergraph (Fin 2) where
  edges := (digraphEdgesFinset (completeRel (n := 2)) (fun _ _ h ↦ of_decide_eq_true h) :
    Set (DirectedHyperedge (Fin 2)))

/-- Explicit entrywise formula for `broadcastAdjTensor 2 4 bridgeHypergraph`. -/
theorem broadcastAdjTensor_bridge_apply (a b : Fin 4) :
    broadcastAdjTensor 2 4 bridgeHypergraph ![a, b] =
      if a = 0 ∧ b = 1 then 1 / 2 else if a = 0 ∧ b = 2 then 1 / 2
      else if (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1 else 0 := by
  have hdeg (v : Fin 4) : directedOutDegree bridgeHypergraph v = if v = 0 then 2 else 1 := by
    rw [bridgeHypergraph, directedOutDegree_digraphEdgesFinset]
    fin_cases v <;> decide
  have hmem (x y : Fin 4) : (∃ e ∈ bridgeHypergraph.edges, e.tail = {x} ∧ e.head = {y}) ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨
        (x = 3 ∧ y = 2) := by
    rw [bridgeHypergraph, mem_digraphEdgesFinset_iff]
    fin_cases x <;> fin_cases y <;> decide
  rw [congr_fun (broadcastAdjTensor_def 2 4 bridgeHypergraph) ![a, b]]
  simp only [Nat.zero_lt_two, ↓reduceDIte, receiverFinset_two, Finset.card_singleton,
    Nat.reduceSub, true_and, hdeg, hmem]
  fin_cases a <;> fin_cases b <;> norm_num

/-- Explicit entrywise formula for `broadcastAdjTensor 2 3 completeDigraph3`. -/
theorem broadcastAdjTensor_K3_apply (a b : Fin 3) :
    broadcastAdjTensor 2 3 completeDigraph3 ![a, b] = if a = b then 0 else 1 / 2 := by
  have hdeg (v : Fin 3) : directedOutDegree completeDigraph3 v = 2 := by
    rw [completeDigraph3, directedOutDegree_digraphEdgesFinset]
    fin_cases v <;> decide
  have hmem (x y : Fin 3) : (∃ e ∈ completeDigraph3.edges, e.tail = {x} ∧ e.head = {y}) ↔
      x ≠ y := by
    rw [completeDigraph3, mem_digraphEdgesFinset_iff]
    fin_cases x <;> fin_cases y <;> decide
  rw [congr_fun (broadcastAdjTensor_def 2 3 completeDigraph3) ![a, b]]
  simp only [Nat.zero_lt_two, ↓reduceDIte, receiverFinset_two, Finset.card_singleton,
    Nat.reduceSub, true_and, hdeg, hmem]
  fin_cases a <;> fin_cases b <;> norm_num

/-- Explicit entrywise formula for `broadcastAdjTensor 2 2 completeDigraph2`. -/
theorem broadcastAdjTensor_K2_apply (a b : Fin 2) :
    broadcastAdjTensor 2 2 completeDigraph2 ![a, b] = if a = b then 0 else 1 := by
  have hdeg (v : Fin 2) : directedOutDegree completeDigraph2 v = 1 := by
    rw [completeDigraph2, directedOutDegree_digraphEdgesFinset]
    fin_cases v <;> decide
  have hmem (x y : Fin 2) : (∃ e ∈ completeDigraph2.edges, e.tail = {x} ∧ e.head = {y}) ↔
      x ≠ y := by
    rw [completeDigraph2, mem_digraphEdgesFinset_iff]
    fin_cases x <;> fin_cases y <;> decide
  rw [congr_fun (broadcastAdjTensor_def 2 2 completeDigraph2) ![a, b]]
  simp only [Nat.zero_lt_two, ↓reduceDIte, receiverFinset_two, Finset.card_singleton,
    Nat.reduceSub, true_and, hdeg, hmem]
  fin_cases a <;> fin_cases b <;> norm_num

/-! ### Section 1 (Formalization Notes 1a & 1b): Uniform Broadcasting Counterexamples -/

/-- Counterexample to strict positivity of `(u, v)` under boundary support
(`main.tex:259-300`): `bridgeHypergraph` is `2`-uniform with positive out-degrees and
`bridgeOptimalKernel` is the unique feasible kernel in `BroadcastFeasible`, yet
`bridgeOptimalKernel ![0, 2] = 0` while `broadcastPrior` is strictly positive at `![0, 2]`,
precluding strictly positive `(u, v)` in `broadcastScale`. -/
theorem broadcast_boundary_no_pos_scaling :
    let A := broadcastAdjTensor 2 4 bridgeHypergraph
    IsOneTailUniform 2 bridgeHypergraph ∧
      (∀ v : Fin 4, 0 < directedOutDegree bridgeHypergraph v) ∧
      uniformProb4 ∈ PosProbSimplex 4 ∧
      bridgeOptimalKernel ∈ BroadcastFeasible 2 4 uniformProb4 A ∧
      (∀ B ∈ BroadcastFeasible 2 4 uniformProb4 A, B = bridgeOptimalKernel) ∧
      0 < broadcastPrior uniformProb4 A ![0, 2] ∧
      ¬ ∃ u v : Fin 4 → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
        bridgeOptimalKernel = broadcastScale (broadcastPrior uniformProb4 A) u v := by
  intro A
  have hu4 : uniformProb4 ∈ PosProbSimplex 4 := mem_posProbSimplex_iff.mpr
    ⟨⟨fun _ ↦ by norm_num [uniformProb4], by simp [uniformProb4]⟩,
      fun _ ↦ by norm_num [uniformProb4]⟩
  have hFeas : bridgeOptimalKernel ∈ BroadcastFeasible 2 4 uniformProb4 A := by
    rw [mem_broadcastFeasible_iff, mem_broadcastAdmissible_iff]
    refine ⟨⟨isNonnegTensor_iff.mpr fun j ↦ by
        dsimp only [bridgeOptimalKernel]; split_ifs <;> norm_num,
      isFrontSymmetric_two _, fun a ↦ by
        rw [broadcastRowSum_two]; fin_cases a <;> simp [bridgeOptimalKernel],
      by ext r; rw [broadcastStep_two]; fin_cases r <;> simp [bridgeOptimalKernel, uniformProb4]⟩,
      supportSubset_iff.mpr fun j hj0 ↦ by
        rw [← fin2_eta j] at hj0 ⊢
        have h (a b : Fin 4) (h0 : A ![a, b] = 0) : bridgeOptimalKernel ![a, b] = 0 := by
          dsimp only [A] at h0; rw [broadcastAdjTensor_bridge_apply] at h0
          fin_cases a <;> fin_cases b <;> simp_all [bridgeOptimalKernel]
        exact h (j 0) (j 1) hj0⟩
  have hUniq : ∀ B ∈ BroadcastFeasible 2 4 uniformProb4 A, B = bridgeOptimalKernel := by
    intro B hB
    rcases mem_broadcastFeasible_iff.mp hB with ⟨hAdm, hSupp⟩
    rcases mem_broadcastAdmissible_iff.mp hAdm with ⟨_, _, hRow, hStep⟩
    have hz (a b : Fin 4) (h0 : A ![a, b] = 0) : B ![a, b] = 0 :=
      supportSubset_iff.mp hSupp ![a, b] h0
    simp only [A, broadcastAdjTensor_bridge_apply] at hz
    have hr (a : Fin 4) : ∑ b : Fin 4, B ![a, b] = 1 := by rw [← broadcastRowSum_two]; exact hRow a
    have hs2 := congr_fun hStep 2; rw [broadcastStep_two, Fin.sum_univ_four] at hs2
    simp only [uniformProb4] at hs2
    have h00 := hz 0 0 (by simp); have h03 := hz 0 3 (by simp)
    have h11 := hz 1 1 (by simp); have h12 := hz 1 2 (by simp); have h13 := hz 1 3 (by simp)
    have h20 := hz 2 0 (by simp); have h21 := hz 2 1 (by simp); have h22 := hz 2 2 (by simp)
    have h30 := hz 3 0 (by simp); have h31 := hz 3 1 (by simp); have h33 := hz 3 3 (by simp)
    have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
    rw [Fin.sum_univ_four] at hr0 hr1 hr2 hr3
    have h02 : B ![0, 2] = 0 := by linarith
    have h01 : B ![0, 1] = 1 := by linarith
    have h10 : B ![1, 0] = 1 := by linarith
    have h23 : B ![2, 3] = 1 := by linarith
    have h32 : B ![3, 2] = 1 := by linarith
    have hpt (a b : Fin 4) : B ![a, b] = bridgeOptimalKernel ![a, b] := by
      fin_cases a <;> fin_cases b <;> simp [bridgeOptimalKernel, h00, h01, h02, h03, h10, h11,
        h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
    funext j; rw [← fin2_eta j]; exact hpt (j 0) (j 1)
  have hPriorPos : 0 < broadcastPrior uniformProb4 A ![0, 2] := by
    rw [broadcastPrior_apply_of_pos (by omega)]
    simp [A, broadcastAdjTensor_bridge_apply, uniformProb4]
  refine ⟨isOneTailUniform_digraphEdgesFinset _ _,
    fun v ↦ by rw [bridgeHypergraph, directedOutDegree_digraphEdgesFinset]; fin_cases v <;> decide,
    hu4, hFeas, hUniq, hPriorPos, ?_⟩
  rintro ⟨u, v, hu, hv, hEq⟩
  have hval := congr_fun hEq ![0, 2]; rw [broadcastScale_two_apply] at hval
  have hz : bridgeOptimalKernel ![0, 2] = 0 := by simp [bridgeOptimalKernel]
  linarith [mul_pos (mul_pos hPriorPos (hu 0)) (hv 2)]

private noncomputable def cycleDirK3 : CubicalTensor 2 3 := fun j ↦
  match j 0, j 1 with
  | 0, 1 => 72 | 0, 2 => -72 | 1, 0 => -45 | 1, 2 => 45 | 2, 0 => 40 | 2, 1 => -40 | _, _ => 0

private lemma eq_scaledKernelK3_of_broadcastScale {B : CubicalTensor 2 3}
    (hB : B ∈ BroadcastFeasible 2 3 nonuniformProb3 (broadcastAdjTensor 2 3 completeDigraph3))
    {u v : Fin 3 → ℝ}
    (hSc : B = broadcastScale
      (broadcastPrior nonuniformProb3 (broadcastAdjTensor 2 3 completeDigraph3)) u v) :
    B = scaledKernelK3 := by
  rcases mem_broadcastFeasible_iff.mp hB with ⟨hAdm, hSupp⟩
  rcases mem_broadcastAdmissible_iff.mp hAdm with ⟨_, _, hRow, hStep⟩
  have hdiag (i : Fin 3) : B ![i, i] = 0 :=
    supportSubset_iff.mp hSupp ![i, i] (by simp [broadcastAdjTensor_K3_apply])
  have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2
  have hr (a : Fin 3) : ∑ b : Fin 3, B ![a, b] = 1 := by rw [← broadcastRowSum_two]; exact hRow a
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2
  rw [Fin.sum_univ_three] at hr0 hr1 hr2
  have hs0 := congr_fun hStep 0; have hs1 := congr_fun hStep 1
  rw [broadcastStep_two, Fin.sum_univ_three] at hs0 hs1
  simp only [nonuniformProb3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs0
  simp only [nonuniformProb3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs1
  set t : ℝ := B ![0, 1]
  have h02 : B ![0, 2] = 1 - t := by linarith
  have h21 : B ![2, 1] = (8 - 5 * t) / 9 := by linarith
  have h20 : B ![2, 0] = (5 * t + 1) / 9 := by linarith
  have h10 : B ![1, 0] = (4 - 5 * t) / 8 := by linarith
  have h12 : B ![1, 2] = (4 + 5 * t) / 8 := by linarith
  have hentry (a b : Fin 3) (hab : a ≠ b) :
      B ![a, b] = nonuniformProb3 a * (1 / 2) * u a * v b := by
    rw [congr_fun hSc ![a, b], broadcastScale_two_apply,
      broadcastPrior_apply_of_pos (by omega), broadcastAdjTensor_K3_apply]; simp [hab]
  have hcyc : B ![0, 1] * B ![1, 2] * B ![2, 0] = B ![0, 2] * B ![2, 1] * B ![1, 0] := by
    rw [hentry 0 1 (by decide), hentry 1 2 (by decide), hentry 2 0 (by decide),
      hentry 0 2 (by decide), hentry 2 1 (by decide), hentry 1 0 (by decide)]; ring
  have ht_poly : (5 * t - 2) * (10 * t ^ 2 - 8 * t + 16) = 0 := by
    have hsub : t * ((4 + 5 * t) / 8) * ((5 * t + 1) / 9) -
        (1 - t) * ((8 - 5 * t) / 9) * ((4 - 5 * t) / 8) = 0 := by
      change B ![0, 1] * _ * _ - _ = 0
      rw [← h12, ← h20, ← h02, ← h21, ← h10, hcyc, sub_self]
    linarith [show (5 * t - 2) * (10 * t ^ 2 - 8 * t + 16) =
      72 * (t * ((4 + 5 * t) / 8) * ((5 * t + 1) / 9) -
        (1 - t) * ((8 - 5 * t) / 9) * ((4 - 5 * t) / 8)) by ring]
  have hquad_pos : 0 < 10 * t ^ 2 - 8 * t + 16 := by nlinarith [sq_nonneg (5 * t - 2)]
  have ht_eq : t = 2 / 5 := by rcases mul_eq_zero.mp ht_poly with h | h <;> linarith
  rw [ht_eq] at h02 h21 h20 h10 h12; norm_num at h02 h21 h20 h10 h12
  have h01 : B ![0, 1] = 2 / 5 := ht_eq
  have hpt (a b : Fin 3) : B ![a, b] = scaledKernelK3 ![a, b] := by
    fin_cases a <;> fin_cases b <;>
      simp [scaledKernelK3, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  funext j; rw [← fin2_eta j]; exact hpt (j 0) (j 1)

/-- Slater-interior counterexample for uniform broadcasting with non-uniform `p`
(`main.tex:251-300`): on `completeDigraph3` with `nonuniformProb3 = (5/22, 8/22, 9/22)`,
`scaledKernelK3` is in the Slater relative interior and is the unique feasible outer-product
scaling, yet is strictly suboptimal for the unweighted `tensorKL` objective. -/
theorem broadcast_nonuniform_p_no_outer_scaling :
    let A := broadcastAdjTensor 2 3 completeDigraph3
    IsOneTailUniform 2 completeDigraph3 ∧
      (∀ v : Fin 3, 0 < directedOutDegree completeDigraph3 v) ∧
      nonuniformProb3 ∈ PosProbSimplex 3 ∧
      scaledKernelK3 ∈ BroadcastFeasible 2 3 nonuniformProb3 A ∧
      HasSameSupport scaledKernelK3 A ∧
      (∀ B ∈ BroadcastFeasible 2 3 nonuniformProb3 A,
        (∃ u v : Fin 3 → ℝ, B = broadcastScale (broadcastPrior nonuniformProb3 A) u v) →
        B = scaledKernelK3) ∧
      (∃ B' ∈ BroadcastFeasible 2 3 nonuniformProb3 A,
        tensorKL B' A < tensorKL scaledKernelK3 A) ∧
      ¬ ∃ BStar ∈ BroadcastFeasible 2 3 nonuniformProb3 A,
        (∀ B ∈ BroadcastFeasible 2 3 nonuniformProb3 A, tensorKL BStar A ≤ tensorKL B A) ∧
        ∃ u v : Fin 3 → ℝ, BStar = broadcastScale (broadcastPrior nonuniformProb3 A) u v := by
  intro A
  have hp3 : nonuniformProb3 ∈ PosProbSimplex 3 := mem_posProbSimplex_iff.mpr
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num [nonuniformProb3],
      by simp [Fin.sum_univ_three, nonuniformProb3]; norm_num⟩,
      fun i ↦ by fin_cases i <;> norm_num [nonuniformProb3]⟩
  have mkFeas (B : CubicalTensor 2 3) (hnn : ∀ a b : Fin 3, 0 ≤ B ![a, b])
      (hdiag : ∀ i : Fin 3, B ![i, i] = 0) (hrow : ∀ a : Fin 3, ∑ b : Fin 3, B ![a, b] = 1)
      (hst : ∀ r : Fin 3, ∑ a : Fin 3, nonuniformProb3 a * B ![a, r] = nonuniformProb3 r) :
      B ∈ BroadcastFeasible 2 3 nonuniformProb3 A :=
    mem_broadcastFeasible_iff.mpr ⟨mem_broadcastAdmissible_iff.mpr
      ⟨isNonnegTensor_iff.mpr fun j ↦ by rw [← fin2_eta j]; exact hnn (j 0) (j 1),
        isFrontSymmetric_two _, fun a ↦ by rw [broadcastRowSum_two]; exact hrow a,
        by ext r; rw [broadcastStep_two]; exact hst r⟩,
      supportSubset_iff.mpr fun j hj0 ↦ by
        rw [← fin2_eta j] at hj0 ⊢
        have h : A ![j 0, j 1] = 0 → B ![j 0, j 1] = 0 := fun h0 ↦ by
          dsimp only [A] at h0; rw [broadcastAdjTensor_K3_apply] at h0
          have heq : j 0 = j 1 := by by_contra hne; simp [hne] at h0
          rw [heq]; exact hdiag (j 1)
        exact h hj0⟩
  have hFeas : scaledKernelK3 ∈ BroadcastFeasible 2 3 nonuniformProb3 A := mkFeas scaledKernelK3
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [scaledKernelK3])
    (fun i ↦ by fin_cases i <;> rfl)
    (fun a ↦ by fin_cases a <;> norm_num [Fin.sum_univ_three, scaledKernelK3])
    (fun r ↦ by fin_cases r <;> norm_num [Fin.sum_univ_three, scaledKernelK3, nonuniformProb3])
  have hSame : HasSameSupport scaledKernelK3 A := hasSameSupport_iff.mpr fun j ↦ by
    have hpt (a b : Fin 3) : scaledKernelK3 ![a, b] = 0 ↔ A ![a, b] = 0 := by
      dsimp only [A]; rw [broadcastAdjTensor_K3_apply]
      fin_cases a <;> fin_cases b <;> norm_num [scaledKernelK3]
    rw [← fin2_eta j]; exact hpt (j 0) (j 1)
  let ε : ℝ := 1 / 100000
  let B' : CubicalTensor 2 3 := scaledKernelK3 + ε • cycleDirK3
  have hB'_feas : B' ∈ BroadcastFeasible 2 3 nonuniformProb3 A := mkFeas B'
    (fun a b ↦ by
      change 0 ≤ scaledKernelK3 ![a, b] + ε * cycleDirK3 ![a, b]
      fin_cases a <;> fin_cases b <;> norm_num [scaledKernelK3, cycleDirK3, ε])
    (fun i ↦ by fin_cases i <;> simp [B', scaledKernelK3, cycleDirK3])
    (fun a ↦ by fin_cases a <;> norm_num [Fin.sum_univ_three, B', scaledKernelK3, cycleDirK3, ε])
    (fun r ↦ by
      fin_cases r <;> norm_num [Fin.sum_univ_three, B', scaledKernelK3, cycleDirK3,
        nonuniformProb3, ε])
  have hB'_lt : tensorKL B' A < tensorKL scaledKernelK3 A := by
    have hsub : tensorKL B' A - tensorKL scaledKernelK3 A =
        (B' ![0, 1] * Real.log (B' ![0, 1] / (1 / 2)) - (2 / 5) * Real.log ((2 / 5) / (1 / 2))) +
        (B' ![0, 2] * Real.log (B' ![0, 2] / (1 / 2)) - (3 / 5) * Real.log ((3 / 5) / (1 / 2))) +
        (B' ![1, 0] * Real.log (B' ![1, 0] / (1 / 2)) - (1 / 4) * Real.log ((1 / 4) / (1 / 2))) +
        (B' ![1, 2] * Real.log (B' ![1, 2] / (1 / 2)) - (3 / 4) * Real.log ((3 / 4) / (1 / 2))) +
        (B' ![2, 0] * Real.log (B' ![2, 0] / (1 / 2)) - (1 / 3) * Real.log ((1 / 3) / (1 / 2))) +
        (B' ![2, 1] * Real.log (B' ![2, 1] / (1 / 2)) -
          (2 / 3) * Real.log ((2 / 3) / (1 / 2))) := by
      rw [tensorKL_apply, tensorKL_apply, sum_fin2, sum_fin2, ← Finset.sum_sub_distrib]
      simp only [Fin.sum_univ_three, A, broadcastAdjTensor_K3_apply]
      have hz (i : Fin 3) : B' ![i, i] = 0 ∧ scaledKernelK3 ![i, i] = 0 := by
        fin_cases i <;> simp [B', scaledKernelK3, cycleDirK3]
      rw [(hz 0).1, (hz 0).2, (hz 1).1, (hz 1).2, (hz 2).1, (hz 2).2]
      norm_num [scaledKernelK3]; ring
    have hb01 := mul_log_div_sub_le (x := 2 / 5) (y := B' ![0, 1]) (a := 1 / 2)
      (by norm_num) (by norm_num [B', scaledKernelK3, cycleDirK3, ε]) (by norm_num)
    have hb02 := mul_log_div_sub_le (x := 3 / 5) (y := B' ![0, 2]) (a := 1 / 2)
      (by norm_num) (by norm_num [B', scaledKernelK3, cycleDirK3, ε]) (by norm_num)
    have hb10 := mul_log_div_sub_le (x := 1 / 4) (y := B' ![1, 0]) (a := 1 / 2)
      (by norm_num) (by norm_num [B', scaledKernelK3, cycleDirK3, ε]) (by norm_num)
    have hb12 := mul_log_div_sub_le (x := 3 / 4) (y := B' ![1, 2]) (a := 1 / 2)
      (by norm_num) (by norm_num [B', scaledKernelK3, cycleDirK3, ε]) (by norm_num)
    have hb20 := mul_log_div_sub_le (x := 1 / 3) (y := B' ![2, 0]) (a := 1 / 2)
      (by norm_num) (by norm_num [B', scaledKernelK3, cycleDirK3, ε]) (by norm_num)
    have hb21 := mul_log_div_sub_le (x := 2 / 3) (y := B' ![2, 1]) (a := 1 / 2)
      (by norm_num) (by norm_num [B', scaledKernelK3, cycleDirK3, ε]) (by norm_num)
    have hd : B' ![0, 1] - 2 / 5 = 72 * ε ∧ B' ![0, 2] - 3 / 5 = -72 * ε ∧
        B' ![1, 0] - 1 / 4 = -45 * ε ∧ B' ![1, 2] - 3 / 4 = 45 * ε ∧
        B' ![2, 0] - 1 / 3 = 40 * ε ∧ B' ![2, 1] - 2 / 3 = -40 * ε := by
      simp only [B', Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaledKernelK3, cycleDirK3]
      norm_num
    have hlog_eq :
        (B' ![0, 1] - 2 / 5) * Real.log ((2 / 5) / (1 / 2)) +
        (B' ![0, 2] - 3 / 5) * Real.log ((3 / 5) / (1 / 2)) +
        (B' ![1, 0] - 1 / 4) * Real.log ((1 / 4) / (1 / 2)) +
        (B' ![1, 2] - 3 / 4) * Real.log ((3 / 4) / (1 / 2)) +
        (B' ![2, 0] - 1 / 3) * Real.log ((1 / 3) / (1 / 2)) +
        (B' ![2, 1] - 2 / 3) * Real.log ((2 / 3) / (1 / 2)) =
        ε * Real.log ((2 : ℝ) ^ 32 / (3 : ℝ) ^ 27) := by
      rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
      have h0 : Real.log ((2 / 5 : ℝ) / (1 / 2)) - Real.log ((3 / 5 : ℝ) / (1 / 2)) =
          Real.log 2 - Real.log 3 := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          show ((2 / 5 : ℝ) / (1 / 2)) / ((3 / 5 : ℝ) / (1 / 2)) = 2 / 3 by norm_num,
          Real.log_div (by norm_num) (by norm_num)]
      have h1 : Real.log ((3 / 4 : ℝ) / (1 / 2)) - Real.log ((1 / 4 : ℝ) / (1 / 2)) =
          Real.log 3 := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          show ((3 / 4 : ℝ) / (1 / 2)) / ((1 / 4 : ℝ) / (1 / 2)) = 3 by norm_num]
      have h2 : Real.log ((1 / 3 : ℝ) / (1 / 2)) - Real.log ((2 / 3 : ℝ) / (1 / 2)) =
          -Real.log 2 := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          show ((1 / 3 : ℝ) / (1 / 2)) / ((2 / 3 : ℝ) / (1 / 2)) = 2⁻¹ by norm_num, Real.log_inv]
      have hrhs : Real.log ((2 : ℝ) ^ 32 / (3 : ℝ) ^ 27) = 32 * Real.log 2 - 27 * Real.log 3 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
      have hcomb :
          72 * (Real.log ((2 / 5 : ℝ) / (1 / 2)) - Real.log ((3 / 5 : ℝ) / (1 / 2))) +
          45 * (Real.log ((3 / 4 : ℝ) / (1 / 2)) - Real.log ((1 / 4 : ℝ) / (1 / 2))) +
          40 * (Real.log ((1 / 3 : ℝ) / (1 / 2)) - Real.log ((2 / 3 : ℝ) / (1 / 2))) =
          32 * Real.log 2 - 27 * Real.log 3 := by rw [h0, h1, h2]; ring
      rw [hrhs]; linarith
    have hlog_le : Real.log ((2 : ℝ) ^ 32 / (3 : ℝ) ^ 27) ≤ -1 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ) ^ 32 / (3 : ℝ) ^ 27) (by positivity),
        show (2 : ℝ) ^ 32 / (3 : ℝ) ^ 27 - 1 ≤ -1 / 2 by norm_num]
    have hq : ((B' ![0, 1] - 2 / 5) + (B' ![0, 1] - 2 / 5) ^ 2 / (2 / 5)) +
        ((B' ![0, 2] - 3 / 5) + (B' ![0, 2] - 3 / 5) ^ 2 / (3 / 5)) +
        ((B' ![1, 0] - 1 / 4) + (B' ![1, 0] - 1 / 4) ^ 2 / (1 / 4)) +
        ((B' ![1, 2] - 3 / 4) + (B' ![1, 2] - 3 / 4) ^ 2 / (3 / 4)) +
        ((B' ![2, 0] - 1 / 3) + (B' ![2, 0] - 1 / 3) ^ 2 / (1 / 3)) +
        ((B' ![2, 1] - 2 / 3) + (B' ![2, 1] - 2 / 3) ^ 2 / (2 / 3)) < ε / 2 := by
      norm_num [B', scaledKernelK3, cycleDirK3, ε]
    nlinarith [show (0 : ℝ) ≤ ε by norm_num [ε]]
  refine ⟨isOneTailUniform_digraphEdgesFinset _ _,
    fun v ↦ by rw [completeDigraph3, directedOutDegree_digraphEdgesFinset]; fin_cases v <;> decide,
    hp3, hFeas, hSame,
    fun B hB ⟨_, _, hSc⟩ ↦ eq_scaledKernelK3_of_broadcastScale hB hSc,
    ⟨B', hB'_feas, hB'_lt⟩, ?_⟩
  rintro ⟨BStar, hBS_feas, hBS_min, _, _, hBS_sc⟩
  rw [eq_scaledKernelK3_of_broadcastScale hBS_feas hBS_sc] at hBS_min
  linarith [hBS_min B' hB'_feas]

end Papers.arxiv_2603_12098
