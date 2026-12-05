module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2606_21363.ConstructionSystem
public import Papers.arxiv_2606_21363.ErrataWitnessesCore
public import Papers.arxiv_2606_21363.ToricMatroid
public import Papers.arxiv_2606_21363.ZombiePolytope

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Analytical Bounds on the Growth Function and Exact Growth Exponents

Formalization of Section 4 ("Analytical Bounds on the Growth Function") of
Vicent Ribas Ripoll, "Zombie Compositions in Assembly Algebras and an Upper Bound on the Size of
Chemical Space" (`arXiv:2606.21363v3`), proved in Lean under standard Lean axioms.

## Main declarations

* `individual_complexity_bounds`, `individual_lower_bound_sharp`, `sequentialUnitAlgebra`,
  `individual_upper_bound_sharp`: two-sided complexity bounds
  `⌈log₂ S(O)⌉ ≤ AI(O) ≤ S(O) - 1` (Proposition 2) and sharpness witnesses attaining
  both bounds for every size `S ≥ 1`.
* `doublingPartCount`, `growthFunction_ge_mul_prod_nu`, `growthFunction_lower_bound_vertex_id`,
  `LabelledGluingObj`, `labelledVertexIdAlgebra`,
  `labelledVertexIdAlgebra_growthFunction_lower_bound`:
  recursive self-joining product lower bound (Theorem 3), quadratic logarithmic lower
  bound `a^2 log 2 - a log 2 ≤ log N(a)` for `n₀ ≥ 2` and `ν(n, n) ≥ n^2`, and concrete
  instantiation on labelled vertex-identification histories.
* `growthFunction_eq_sum_compSlice`, `one_le_gamma_of_subDepthFiber_bound`,
  `growthFunction_le_sum_choose_mul_pow`, `growthFunction_upper_bound_per_fiber`,
  `reachableSizeSlice`, `growthFunction_upper_bound_sizeSlice`: stars-and-bars and size-slice
  exponential upper bounds (Theorem 4).
* `growthExponent`, `growthExponent_bounds`, `growthExponent_pos_of_iterated_exp`,
  `tendsto_rhoSeq_of_doubly_exponential`, `growthExponent_eq_log_two_iff`: the asymptotic growth
  exponent `ρ = limsup_{a → ∞} (log (log N(a))) / a` (Corollary 5) with explicit
  `IsBoundedUnder`/`IsCoboundedUnder` guards, doubly-exponential sufficiency, and sub-exponent
  characterization.
* `exact_growth_exponent_of_dyadic_subDepthFiber`, `exact_growth_exponent_of_efficient_fiber`,
  `growthExponent_wordAssemblyAlgebra`: exact doubly-exponential growth exponent `ρ = log 2` from
  exponential depth-bounded fibers at dyadic sizes (Theorem 6), together with an
  unconditional benchmark on `wordAssemblyAlgebra`.
* `extendComp`, `subDepthFiber_restrictBlocks_ncard_le`, `constrained_growth_upper_bound`,
  `blockMatroid_restrict_rank_lt_of_exists_isColoop`,
  `toricMatroid_subensemble_rank_lt_of_exists_isColoop`,
  `constrained_blockMatroid_rank_eq_iff_cocircuit`,
  `constrained_blockMatroid_singleton_compl_rank_eq_iff`, `IsEssentialBlock`,
  `isEssentialBlock_iff_isColoop`, `isEssentialBlock_iff_row_notMem_span`,
  `ncard_essentialBlocks_eq_coloops`: constrained growth and matroid rank characterizations under
  building-block restriction (Theorem 8).

## Source correspondence

Corresponds to Section 4 of `zombie_compositions_arxiv.tex` (`arXiv:2606.21363v3`):

* Proposition 2: `individual_complexity_bounds`, `individual_lower_bound_sharp`,
  `individual_upper_bound_sharp`.
* Theorem 3: `doublingPartCount`, `growthFunction_ge_mul_prod_nu`,
  `growthFunction_lower_bound_vertex_id`, `labelledVertexIdAlgebra_growthFunction_lower_bound`.
* Theorem 4: `growthFunction_le_sum_choose_mul_pow`,
  `growthFunction_upper_bound_per_fiber`, `growthFunction_upper_bound_sizeSlice`.
* Corollary 5: `growthExponent`, `growthExponent_bounds`,
  `growthExponent_pos_of_iterated_exp`, `tendsto_rhoSeq_of_doubly_exponential`,
  `growthExponent_eq_log_two_iff`.
* Theorem 6: `exact_growth_exponent_of_dyadic_subDepthFiber`,
  `exact_growth_exponent_of_efficient_fiber`.
* Theorem 8: `constrained_growth_upper_bound`,
  `blockMatroid_restrict_rank_lt_of_exists_isColoop`,
  `constrained_blockMatroid_rank_eq_iff_cocircuit`, `IsEssentialBlock`,
  `ncard_essentialBlocks_eq_coloops`.
-/

public section

namespace Papers.arxiv_2606_21363

open Filter Set
open scoped BigOperators Matroid Matrix Topology

/-! ### 1. Individual Complexity Bounds and Sharpness (`\label{prop:individual}`) -/

section IndividualBounds

/-- **Individual Complexity Bounds** (`\label{prop:individual}`): every constructible object `O`
satisfies `⌈log₂ S(O)⌉ ≤ AI(O) ≤ S(O) - 1` along any composition morphism `π`. -/
theorem individual_complexity_bounds {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {O : X} (hO : Constructible S O) :
    Nat.clog 2 (totalSize (π O)) ≤ assemblyIndex S O ∧
      assemblyIndex S O ≤ totalSize (π O) - 1 :=
  ⟨hπ.clog_totalSize_le_assemblyIndex hO, hπ.assemblyIndex_le_totalSize_sub_one hO⟩

private lemma exists_replicate_zero_tree :
    ∀ {a s : ℕ}, 1 ≤ s → s ≤ 2 ^ a →
      ∃ T : AssemblyTree wordAssemblyAlgebra,
        IsAssemblyTreeFor wordAssemblyAlgebra (List.replicate s (0 : Fin 2)) T ∧ T.depth ≤ a
  | 0, s, hs1, hsle => by
    have hs : s = 1 := by simp at hsle; omega
    subst hs; exact ⟨.leaf 0, isAssemblyTreeFor_leaf wordAssemblyAlgebra 0, le_rfl⟩
  | a + 1, s, hs1, hsle => by
    by_cases hhalf : s ≤ 2 ^ a
    · obtain ⟨T, hT, hd⟩ := exists_replicate_zero_tree hs1 hhalf
      exact ⟨T, hT, hd.trans (Nat.le_succ a)⟩
    · have hs2 : 2 ≤ s := by have := @Nat.one_le_two_pow a; omega
      obtain ⟨T₁, hT₁, hd₁⟩ := exists_replicate_zero_tree (a := a) (s := s / 2)
        (by omega) (by rw [pow_succ'] at hsle; omega)
      obtain ⟨T₂, hT₂, hd₂⟩ := exists_replicate_zero_tree (a := a) (s := s - s / 2)
        (by omega) (by rw [pow_succ'] at hsle; omega)
      have hjoin : List.replicate s (0 : Fin 2) ∈
          wordAssemblyAlgebra.join (List.replicate (s / 2) 0) (List.replicate (s - s / 2) 0) := by
        rw [wordAssemblyAlgebra_join, Set.mem_singleton_iff, ← List.replicate_add,
          Nat.add_sub_of_le (Nat.div_le_self s 2)]
      refine ⟨.node _ T₁ T₂, isAssemblyTreeFor_join hT₁ hT₂ hjoin, ?_⟩
      rw [AssemblyTree.depth_node]; omega

private lemma totalSize_wordComp_eq_length :
    ∀ w : List (Fin 2), totalSize (wordComp w) = w.length
  | [] => by
    have h0 : wordComp [] = 0 := by ext i; fin_cases i <;> rfl
    simp [totalSize_def, h0]
  | b :: t => by
    have hj : b :: t ∈ wordAssemblyAlgebra.join [b] t := by simp
    rw [isCompositionMorphism_wordComp.2 hj, totalSize_add, totalSize_wordComp_eq_length t,
      show ([b] : List (Fin 2)) = wordAssemblyAlgebra.blocks b from rfl,
      isCompositionMorphism_wordComp.1 b, totalSize_single, List.length_cons, add_comm]

/-- Sharpness of the lower bound in `individual_complexity_bounds`: for every size `s ≥ 1`,
`List.replicate s 0` in `wordAssemblyAlgebra` has total size `s` and assembly index
`Nat.clog 2 s`. -/
theorem individual_lower_bound_sharp {s : ℕ} (hs : 1 ≤ s) :
    Constructible wordAssemblyAlgebra (List.replicate s (0 : Fin 2)) ∧
      totalSize (wordComp (List.replicate s (0 : Fin 2))) = s ∧
      assemblyIndex wordAssemblyAlgebra (List.replicate s (0 : Fin 2)) = Nat.clog 2 s := by
  obtain ⟨T, hT, hd⟩ := exists_replicate_zero_tree hs (Nat.le_pow_clog (by decide : 1 < 2) s)
  have hcons : Constructible wordAssemblyAlgebra (List.replicate s 0) := ⟨T, hT⟩
  have hsz : totalSize (wordComp (List.replicate s (0 : Fin 2))) = s := by
    rw [totalSize_wordComp_eq_length, List.length_replicate]
  have hlo := isCompositionMorphism_wordComp.clog_totalSize_le_assemblyIndex hcons
  rw [hsz] at hlo
  exact ⟨hcons, hsz, le_antisymm ((assemblyIndex_le_depth hT).trans hd) hlo⟩

/-- Sequential unit-addition assembly algebra on `ℕ` with single building block `1` and binary
operation adjoining a unit `1` on the right (`x ⊕ 1 = {x + 1}`). -/
def sequentialUnitAlgebra : AssemblyAlgebra 1 ℕ where
  blocks := ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩
  join x y := if y = 1 then {x + 1} else ∅
  nu _ _ := 1
  n0 := 1

/-- Definitional unfolding of `sequentialUnitAlgebra`. -/
theorem sequentialUnitAlgebra_def :
    sequentialUnitAlgebra =
      ⟨⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩,
        fun x y ↦ if y = 1 then {x + 1} else ∅, fun _ _ ↦ 1, 1⟩ := by rfl

@[simp] theorem sequentialUnitAlgebra_blocks (i : Fin 1) :
    sequentialUnitAlgebra.blocks i = 1 := by rfl

@[simp] theorem sequentialUnitAlgebra_join (x y : ℕ) :
    sequentialUnitAlgebra.join x y = if y = 1 then {x + 1} else ∅ := by rfl

/-- Composition morphism for `sequentialUnitAlgebra` recording integer size on `Fin 1`. -/
def sequentialUnitComp (s : ℕ) : Fin 1 → ℕ := fun _ ↦ s

@[simp] theorem sequentialUnitComp_apply (s : ℕ) (i : Fin 1) :
    sequentialUnitComp s i = s := by rfl

/-- `sequentialUnitComp` is a composition morphism for `sequentialUnitAlgebra`. -/
theorem isCompositionMorphism_sequentialUnitComp :
    IsCompositionMorphism sequentialUnitAlgebra sequentialUnitComp := by
  refine ⟨fun i ↦ ?_, fun x y z hz ↦ ?_⟩
  · ext j; fin_cases i; fin_cases j; rfl
  · rw [sequentialUnitAlgebra_join] at hz
    split_ifs at hz with hy
    · subst hy; rw [Set.mem_singleton_iff] at hz; subst hz; ext j; simp
    · simp at hz

private lemma sequentialUnitAlgebra_tree_depth :
    ∀ {T : AssemblyTree sequentialUnitAlgebra}, T.IsRealizable →
      1 ≤ T.root ∧ T.depth = T.root - 1
  | .leaf _, _ => ⟨le_rfl, rfl⟩
  | .node val l r, hT => by
    rw [AssemblyTree.isRealizable_node, sequentialUnitAlgebra_join] at hT
    obtain ⟨hj, hl, hr⟩ := hT
    obtain ⟨hl1, hld⟩ := sequentialUnitAlgebra_tree_depth hl
    obtain ⟨_, hrd⟩ := sequentialUnitAlgebra_tree_depth hr
    split_ifs at hj with hry
    · rw [Set.mem_singleton_iff] at hj; subst hj; rw [hry] at hrd
      simp only [AssemblyTree.root_node, AssemblyTree.depth_node, hrd]; omega
    · simp at hj

private lemma exists_sequentialUnit_tree :
    ∀ {s : ℕ}, 1 ≤ s →
      ∃ T : AssemblyTree sequentialUnitAlgebra, IsAssemblyTreeFor sequentialUnitAlgebra s T
  | 0, hs => by omega
  | 1, _ => ⟨.leaf 0, isAssemblyTreeFor_leaf sequentialUnitAlgebra 0⟩
  | s + 2, _ => by
    obtain ⟨T, hT⟩ := exists_sequentialUnit_tree (s := s + 1) (by omega)
    exact ⟨.node (s + 2) T (.leaf 0),
      isAssemblyTreeFor_join hT (isAssemblyTreeFor_leaf sequentialUnitAlgebra 0) (by simp)⟩

/-- Sharpness of the upper bound in `individual_complexity_bounds`: in `sequentialUnitAlgebra`,
every size `s ≥ 1` is constructible with total size `s` and assembly index `s - 1`. -/
theorem individual_upper_bound_sharp {s : ℕ} (hs : 1 ≤ s) :
    Constructible sequentialUnitAlgebra s ∧
      totalSize (sequentialUnitComp s) = s ∧
      assemblyIndex sequentialUnitAlgebra s = s - 1 := by
  obtain ⟨T₀, hT₀⟩ := exists_sequentialUnit_tree hs
  have hcons : Constructible sequentialUnitAlgebra s := ⟨T₀, hT₀⟩
  obtain ⟨T, hT, hdepth⟩ := exists_assemblyTree_depth_eq_assemblyIndex hcons
  have hT' := (isAssemblyTreeFor_def _ _ _).1 hT
  have hd := hT'.2 ▸ (sequentialUnitAlgebra_tree_depth hT'.1).2
  exact ⟨hcons, by simp [totalSize_def], hdepth.symm.trans hd⟩

end IndividualBounds

/-! ### 2. Recursive Self-Joining Lower Bound (`\label{thm:lower}`) -/

section LowerBound

/-- Recursive part-count sequence `n_0 = n₀`, `n_{i + 1} = 2 * n_i - 1` under self-joining. -/
def doublingPartCount (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | i + 1 => 2 * doublingPartCount n₀ i - 1

@[simp] theorem doublingPartCount_zero (n₀ : ℕ) : doublingPartCount n₀ 0 = n₀ := by rfl

@[simp] theorem doublingPartCount_succ (n₀ i : ℕ) :
    doublingPartCount n₀ (i + 1) = 2 * doublingPartCount n₀ i - 1 := by rfl

/-- Closed-form formula `doublingPartCount n₀ i = 2 ^ i * (n₀ - 1) + 1` for `1 ≤ n₀`. -/
theorem doublingPartCount_eq {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (i : ℕ) :
    doublingPartCount n₀ i = 2 ^ i * (n₀ - 1) + 1 := by
  rcases n₀ with _ | n
  · omega
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [doublingPartCount_succ, ih, Nat.add_sub_cancel, pow_succ']
      have hsub : 2 * (2 ^ i * n + 1) - 1 = 2 * (2 ^ i * n) + 1 := by omega
      rw [hsub]; ring

@[simp] theorem doublingPartCount_one (i : ℕ) : doublingPartCount 1 i = 1 := by
  rw [doublingPartCount_eq le_rfl]; simp

/-- At atomic part-count `n₀ = 2`, `doublingPartCount 2 i = 2 ^ i + 1`. -/
theorem doublingPartCount_two (i : ℕ) : doublingPartCount 2 i = 2 ^ i + 1 := by
  rw [doublingPartCount_eq (by decide : 1 ≤ 2)]; simp

theorem two_pow_add_one_le_doublingPartCount {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (i : ℕ) :
    2 ^ i + 1 ≤ doublingPartCount n₀ i := by
  rw [doublingPartCount_eq (by omega)]
  have h1 : 1 ≤ n₀ - 1 := by omega
  nlinarith [Nat.mul_le_mul_left (2 ^ i) h1]

private lemma exists_finset_self_joining_layer {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (partCount : X → ℕ) {a : ℕ} (hfin : (reachableSet S a).Finite)
    (hblock : ∀ j : Fin m, partCount (S.blocks j) = S.n0)
    (hpart : ∀ ⦃x z : X⦄, z ∈ S.join x x → partCount z = 2 * partCount x - 1)
    (hnu : ∀ x : X, Constructible S x → S.nu (partCount x) (partCount x) ≤ (S.join x x).ncard)
    (hdisj : ∀ ⦃x₁ x₂ : X⦄, Constructible S x₁ → Constructible S x₂ →
      partCount x₁ = partCount x₂ → x₁ ≠ x₂ → Disjoint (S.join x₁ x₁) (S.join x₂ x₂)) :
    ∀ k ≤ a, ∃ F : Finset X,
      (F : Set X) ⊆ reachableSet S k ∧
        (∀ x ∈ F, partCount x = doublingPartCount S.n0 k) ∧
        m * (∏ i ∈ Finset.range k, S.nu (doublingPartCount S.n0 i) (doublingPartCount S.n0 i)) ≤
          F.card
  | 0, _ =>
    ⟨S.blockSet, by rw [reachableSet_zero],
      fun x hx ↦ by obtain ⟨j, rfl⟩ := (S.mem_blockSet_iff).1 hx; exact hblock j,
      by simp [S.card_blockSet]⟩
  | k + 1, hk => by
    classical
    obtain ⟨F, hFsub, hFpart, hFcard⟩ :=
      exists_finset_self_joining_layer S partCount hfin hblock hpart hnu hdisj k (by omega)
    have hjoin_sub : ∀ x ∈ F, S.join x x ⊆ reachableSet S (k + 1) := fun x hx z hz ↦ by
      have hxr := (mem_reachableSet_iff S k x).1 (hFsub hx)
      exact (mem_reachableSet_iff S (k + 1) z).2
        ⟨constructible_join hxr.1 hxr.1 hz,
          (assemblyIndex_join_le hxr.1 hxr.1 hz).trans (by omega)⟩
    have hjoin_fin : ∀ x ∈ F, (S.join x x).Finite := fun x hx ↦
      hfin.subset ((hjoin_sub x hx).trans (reachableSet_mono S hk))
    let G : X → Finset X := fun x ↦ if hx : x ∈ F then (hjoin_fin x hx).toFinset else ∅
    have hG_mem : ∀ {x : X} (hx : x ∈ F) {z : X}, z ∈ G x ↔ z ∈ S.join x x := fun hx ↦ by
      simp [G, hx]
    refine ⟨F.biUnion G, ?_, ?_, ?_⟩
    · intro z hz; rw [Finset.mem_coe, Finset.mem_biUnion] at hz
      obtain ⟨x, hx, hzx⟩ := hz; exact hjoin_sub x hx ((hG_mem hx).1 hzx)
    · intro z hz; rw [Finset.mem_biUnion] at hz
      obtain ⟨x, hx, hzx⟩ := hz; rw [doublingPartCount_succ, ← hFpart x hx]
      exact hpart ((hG_mem hx).1 hzx)
    · have hpdisj : (F : Set X).PairwiseDisjoint G := fun x₁ hx₁ x₂ hx₂ hne ↦ by
        change Disjoint (G x₁) (G x₂); rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        have hc₁ := ((mem_reachableSet_iff S k x₁).1 (hFsub hx₁)).1
        have hc₂ := ((mem_reachableSet_iff S k x₂).1 (hFsub hx₂)).1
        have hp_eq : partCount x₁ = partCount x₂ := (hFpart x₁ hx₁).trans (hFpart x₂ hx₂).symm
        exact Set.disjoint_left.1 (hdisj hc₁ hc₂ hp_eq hne)
          ((hG_mem hx₁).1 hz₁) ((hG_mem hx₂).1 hz₂)
      rw [Finset.card_biUnion hpdisj, Finset.prod_range_succ, ← mul_assoc]
      have hstep : ∀ x ∈ F,
          S.nu (doublingPartCount S.n0 k) (doublingPartCount S.n0 k) ≤ (G x).card := by
        intro x hx
        have hcx := ((mem_reachableSet_iff S k x).1 (hFsub hx)).1
        have hcardG : (G x).card = (S.join x x).ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext z; exact hG_mem hx
        rw [hcardG, ← hFpart x hx]; exact hnu x hcx
      calc
        m * (∏ i ∈ Finset.range k, S.nu (doublingPartCount S.n0 i) (doublingPartCount S.n0 i)) *
            S.nu (doublingPartCount S.n0 k) (doublingPartCount S.n0 k)
          ≤ F.card * S.nu (doublingPartCount S.n0 k) (doublingPartCount S.n0 k) :=
            Nat.mul_le_mul_right _ hFcard
        _ = ∑ _x ∈ F, S.nu (doublingPartCount S.n0 k) (doublingPartCount S.n0 k) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ F, (G x).card := Finset.sum_le_sum hstep

/-- **Recursive Self-Joining Lower Bound** (`\label{thm:lower}`): if blocks have part-count `S.n0`,
self-joining doubles part-count minus `1`, and self-joinings of distinct equal-part constructible
objects yield disjoint sets of cardinality at least `S.nu n n`, then
`m * ∏_{i < a} ν(n_i, n_i) ≤ growthFunction S a`. -/
theorem growthFunction_ge_mul_prod_nu {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (partCount : X → ℕ) {a : ℕ} (hfin : (reachableSet S a).Finite)
    (hblock : ∀ j : Fin m, partCount (S.blocks j) = S.n0)
    (hpart : ∀ ⦃x z : X⦄, z ∈ S.join x x → partCount z = 2 * partCount x - 1)
    (hnu : ∀ x : X, Constructible S x → S.nu (partCount x) (partCount x) ≤ (S.join x x).ncard)
    (hdisj : ∀ ⦃x₁ x₂ : X⦄, Constructible S x₁ → Constructible S x₂ →
      partCount x₁ = partCount x₂ → x₁ ≠ x₂ → Disjoint (S.join x₁ x₁) (S.join x₂ x₂)) :
    m * (∏ i ∈ Finset.range a, S.nu (doublingPartCount S.n0 i) (doublingPartCount S.n0 i)) ≤
      growthFunction S a := by
  obtain ⟨F, hFsub, _, hFcard⟩ :=
    exists_finset_self_joining_layer S partCount hfin hblock hpart hnu hdisj a le_rfl
  rw [growthFunction_def]
  exact hFcard.trans (by simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hFsub hfin)

private lemma sum_two_mul_range (a : ℕ) :
    (∑ i ∈ Finset.range a, 2 * i) = a * (a - 1) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases k with _ | k <;> simp only [Nat.add_sub_cancel, zero_add, mul_zero, add_zero]
    ring

/-- Under `2 ≤ n₀` and `∀ n, n ^ 2 ≤ nu n n`, the doubling product satisfies
`2 ^ (a * (a - 1)) ≤ ∏_{i < a} nu (doublingPartCount n₀ i) (doublingPartCount n₀ i)`. -/
theorem two_pow_mul_sub_one_le_prod_nu {n₀ : ℕ} {nu : ℕ → ℕ → ℕ} (hn₀ : 2 ≤ n₀)
    (hnu_sq : ∀ n : ℕ, n ^ 2 ≤ nu n n) (a : ℕ) :
    2 ^ (a * (a - 1)) ≤
      ∏ i ∈ Finset.range a, nu (doublingPartCount n₀ i) (doublingPartCount n₀ i) := by
  rw [← sum_two_mul_range, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hle := two_pow_add_one_le_doublingPartCount hn₀ i
  have hpow : 2 ^ (2 * i) ≤ (2 ^ i + 1) ^ 2 := by
    rw [pow_mul', sq, sq]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  exact hpow.trans ((Nat.pow_le_pow_left hle 2).trans (hnu_sq _))

/-- **Vertex-Identification Lower Bound** (`\label{thm:lower}`, quadratic specialization): when
`1 ≤ m`, `2 ≤ S.n0`, and `∀ n, n ^ 2 ≤ S.nu n n`, recursive self-joining yields both
`m * 2 ^ (a * (a - 1)) ≤ growthFunction S a` and
`a^2 * log 2 - a * log 2 ≤ log (growthFunction S a)`. -/
theorem growthFunction_lower_bound_vertex_id {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (partCount : X → ℕ) {a : ℕ} (hm : 1 ≤ m) (hn0 : 2 ≤ S.n0)
    (hnu_sq : ∀ n : ℕ, n ^ 2 ≤ S.nu n n) (hfin : (reachableSet S a).Finite)
    (hblock : ∀ j : Fin m, partCount (S.blocks j) = S.n0)
    (hpart : ∀ ⦃x z : X⦄, z ∈ S.join x x → partCount z = 2 * partCount x - 1)
    (hnu : ∀ x : X, Constructible S x → S.nu (partCount x) (partCount x) ≤ (S.join x x).ncard)
    (hdisj : ∀ ⦃x₁ x₂ : X⦄, Constructible S x₁ → Constructible S x₂ →
      partCount x₁ = partCount x₂ → x₁ ≠ x₂ → Disjoint (S.join x₁ x₁) (S.join x₂ x₂)) :
    m * 2 ^ (a * (a - 1)) ≤ growthFunction S a ∧
      (a : ℝ) ^ 2 * Real.log 2 - (a : ℝ) * Real.log 2 ≤ Real.log (growthFunction S a : ℝ) := by
  have hprod := growthFunction_ge_mul_prod_nu S partCount hfin hblock hpart hnu hdisj
  have hpow := (Nat.mul_le_mul_left m (two_pow_mul_sub_one_le_prod_nu hn0 hnu_sq a)).trans hprod
  refine ⟨hpow, ?_⟩
  have h2pow : 2 ^ (a * (a - 1)) ≤ growthFunction S a :=
    (Nat.le_mul_of_pos_left _ hm).trans hpow
  have hlog := Real.log_le_log (by positivity)
    (by exact_mod_cast h2pow : ((2 : ℝ) ^ (a * (a - 1))) ≤ (growthFunction S a : ℝ))
  rw [Real.log_pow] at hlog
  rcases a with _ | k
  · simpa using hlog
  · have hcast : (((k + 1) * k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    simp only [Nat.add_sub_cancel] at hlog; rw [hcast, sub_mul] at hlog; exact hlog

/-- Concrete labelled vertex-identification attachment history over `m` building blocks, where each
block starts with `2` vertices and each binary gluing identifies vertex `u` of `left` with vertex
`v` of `right`. -/
inductive LabelledGluingObj (m : ℕ) : Type
  | block (j : Fin m) : LabelledGluingObj m
  | glue (left right : LabelledGluingObj m) (u v : ℕ) : LabelledGluingObj m
  deriving DecidableEq

/-- Vertex count of a labelled vertex-gluing object (`2` on blocks, `n₁ + n₂ - 1` on gluings). -/
def LabelledGluingObj.partCount {m : ℕ} : LabelledGluingObj m → ℕ
  | .block _ => 2
  | .glue x y _ _ => x.partCount + y.partCount - 1

@[simp] theorem LabelledGluingObj.partCount_block {m : ℕ} (j : Fin m) :
    (LabelledGluingObj.block j).partCount = 2 := by rfl

@[simp] theorem LabelledGluingObj.partCount_glue {m : ℕ} (x y : LabelledGluingObj m) (u v : ℕ) :
    (LabelledGluingObj.glue x y u v).partCount = x.partCount + y.partCount - 1 := by rfl

theorem LabelledGluingObj.two_le_partCount {m : ℕ} :
    ∀ x : LabelledGluingObj m, 2 ≤ x.partCount
  | .block _ => le_rfl
  | .glue x y _ _ => by
    have hx := x.two_le_partCount; have hy := y.two_le_partCount
    simp only [partCount_glue]; omega

/-- Concrete labelled vertex-identification assembly algebra on `LabelledGluingObj m` with `n₀ = 2`
and `ν(n₁, n₂) = n₁ * n₂`. -/
def labelledVertexIdAlgebra (m : ℕ) : AssemblyAlgebra m (LabelledGluingObj m) where
  blocks := ⟨LabelledGluingObj.block, fun _ _ h ↦ by injection h⟩
  join x y := {z | ∃ u < x.partCount, ∃ v < y.partCount, z = .glue x y u v}
  nu n₁ n₂ := n₁ * n₂
  n0 := 2

/-- Definitional unfolding of `labelledVertexIdAlgebra`. -/
theorem labelledVertexIdAlgebra_def (m : ℕ) :
    labelledVertexIdAlgebra m =
      ⟨⟨LabelledGluingObj.block, fun _ _ h ↦ by injection h⟩,
        fun x y ↦ {z | ∃ u < x.partCount, ∃ v < y.partCount, z = .glue x y u v},
        fun n₁ n₂ ↦ n₁ * n₂, 2⟩ := by rfl

@[simp] theorem labelledVertexIdAlgebra_blocks (m : ℕ) (j : Fin m) :
    (labelledVertexIdAlgebra m).blocks j = .block j := by rfl

@[simp] theorem labelledVertexIdAlgebra_nu (m n₁ n₂ : ℕ) :
    (labelledVertexIdAlgebra m).nu n₁ n₂ = n₁ * n₂ := by rfl

@[simp] theorem labelledVertexIdAlgebra_n0 (m : ℕ) :
    (labelledVertexIdAlgebra m).n0 = 2 := by rfl

/-- Composition map on `LabelledGluingObj m` counting leaf occurrences of each building block. -/
def labelledGluingComp {m : ℕ} : LabelledGluingObj m → (Fin m → ℕ)
  | .block j => Pi.single j 1
  | .glue x y _ _ => labelledGluingComp x + labelledGluingComp y

@[simp] theorem labelledGluingComp_block {m : ℕ} (j : Fin m) :
    labelledGluingComp (LabelledGluingObj.block j) = Pi.single j 1 := by rfl

@[simp] theorem labelledGluingComp_glue {m : ℕ} (x y : LabelledGluingObj m) (u v : ℕ) :
    labelledGluingComp (LabelledGluingObj.glue x y u v) =
      labelledGluingComp x + labelledGluingComp y := by rfl

/-- `labelledGluingComp` is a composition morphism for `labelledVertexIdAlgebra m`. -/
theorem isCompositionMorphism_labelledGluingComp (m : ℕ) :
    IsCompositionMorphism (labelledVertexIdAlgebra m) labelledGluingComp := by
  refine ⟨fun _ ↦ by simp, fun x y z hz ↦ ?_⟩
  rw [labelledVertexIdAlgebra_def] at hz
  rcases hz with ⟨_, _, _, _, rfl⟩
  simp

private lemma labelledVertexIdAlgebra_join_eq_finset (m : ℕ) (x y : LabelledGluingObj m) :
    (labelledVertexIdAlgebra m).join x y =
      (((Finset.range x.partCount ×ˢ Finset.range y.partCount).map
        ⟨fun p : ℕ × ℕ ↦ LabelledGluingObj.glue x y p.1 p.2,
          fun p₁ p₂ h ↦ by injection h with _ _ hu hv; exact Prod.ext hu hv⟩ :
          Finset (LabelledGluingObj m)) : Set (LabelledGluingObj m)) := by
  ext z
  simp only [labelledVertexIdAlgebra_def, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨u, hu, v, hv, hz⟩ ↦ ⟨u, v, ⟨hu, hv⟩, hz.symm⟩,
    fun ⟨u, v, ⟨hu, hv⟩, hz⟩ ↦ ⟨u, hu, v, hv, hz.symm⟩⟩

/-- Every binary join in `labelledVertexIdAlgebra m` is finite. -/
theorem labelledVertexIdAlgebra_join_finite (m : ℕ) (x y : LabelledGluingObj m) :
    ((labelledVertexIdAlgebra m).join x y).Finite := by
  rw [labelledVertexIdAlgebra_join_eq_finset]; exact Finset.finite_toSet _

/-- Every binary join in `labelledVertexIdAlgebra m` has exact cardinality
`x.partCount * y.partCount`. -/
theorem labelledVertexIdAlgebra_join_ncard (m : ℕ) (x y : LabelledGluingObj m) :
    ((labelledVertexIdAlgebra m).join x y).ncard = x.partCount * y.partCount := by
  rw [labelledVertexIdAlgebra_join_eq_finset, Set.ncard_coe_finset, Finset.card_map,
    Finset.card_product, Finset.card_range, Finset.card_range]

/-- Joint non-vacuity and concrete instantiation of `growthFunction_ge_mul_prod_nu` and
`growthFunction_lower_bound_vertex_id` on `labelledVertexIdAlgebra m` for every `m ≥ 1`. -/
theorem labelledVertexIdAlgebra_growthFunction_lower_bound {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    m * (∏ i ∈ Finset.range a, (2 ^ i + 1) ^ 2) ≤ growthFunction (labelledVertexIdAlgebra m) a ∧
      m * 2 ^ (a * (a - 1)) ≤ growthFunction (labelledVertexIdAlgebra m) a ∧
      (a : ℝ) ^ 2 * Real.log 2 - (a : ℝ) * Real.log 2 ≤
        Real.log (growthFunction (labelledVertexIdAlgebra m) a : ℝ) := by
  have hfin := finite_reachableSet_of_finite_join (labelledVertexIdAlgebra m)
    (labelledVertexIdAlgebra_join_finite m) a
  have hpart : ∀ ⦃x z : LabelledGluingObj m⦄,
      z ∈ (labelledVertexIdAlgebra m).join x x → z.partCount = 2 * x.partCount - 1 := by
    intro x z hz; rw [labelledVertexIdAlgebra_def] at hz
    rcases hz with ⟨_, _, _, _, rfl⟩; simp only [LabelledGluingObj.partCount_glue]; omega
  have hnu : ∀ x : LabelledGluingObj m, Constructible (labelledVertexIdAlgebra m) x →
      (labelledVertexIdAlgebra m).nu x.partCount x.partCount ≤
        ((labelledVertexIdAlgebra m).join x x).ncard := fun x _ ↦ by
    rw [labelledVertexIdAlgebra_join_ncard, labelledVertexIdAlgebra_nu]
  have hdisj : ∀ ⦃x₁ x₂ : LabelledGluingObj m⦄,
      Constructible (labelledVertexIdAlgebra m) x₁ →
      Constructible (labelledVertexIdAlgebra m) x₂ →
      x₁.partCount = x₂.partCount → x₁ ≠ x₂ →
      Disjoint ((labelledVertexIdAlgebra m).join x₁ x₁)
        ((labelledVertexIdAlgebra m).join x₂ x₂) := by
    intro x₁ x₂ _ _ _ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [labelledVertexIdAlgebra_def] at hz₁ hz₂
    rcases hz₁ with ⟨_, _, _, _, rfl⟩; rcases hz₂ with ⟨_, _, _, _, h⟩
    injection h with hx; exact hne hx
  have hblk : ∀ j : Fin m,
      ((labelledVertexIdAlgebra m).blocks j).partCount = (labelledVertexIdAlgebra m).n0 := by
    intro j; simp
  have hprod := growthFunction_ge_mul_prod_nu (labelledVertexIdAlgebra m)
    LabelledGluingObj.partCount hfin hblk hpart hnu hdisj
  have hvid := growthFunction_lower_bound_vertex_id (labelledVertexIdAlgebra m)
    LabelledGluingObj.partCount hm (by simp) (fun n ↦ by simp [sq]) hfin hblk hpart hnu hdisj
  exact ⟨by simpa [doublingPartCount_two, sq] using hprod, hvid.1, hvid.2⟩

end LowerBound

/-! ### 3. Stars-and-Bars and Size-Slice Upper Bounds (`\label{thm:upper}`) -/

section UpperBound

private lemma subDepthFiber_zero_size_eq_empty {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) (a : ℕ) {α : Fin m → ℕ}
    (h0 : totalSize α = 0) : subDepthFiber S π a α = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro O hO; rw [mem_subDepthFiber_iff] at hO
  have h1 := hπ.one_le_totalSize hO.2.1; rw [hO.1, h0] at h1; omega

/-- Exact size-slice decomposition of `growthFunction S a` over `s ∈ [1, 2 ^ a]` and
`α ∈ compSlice m s`. -/
theorem growthFunction_eq_sum_compSlice {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {a : ℕ}
    (hfin : (reachableSet S a).Finite) :
    growthFunction S a =
      ∑ s ∈ Finset.Icc 1 (2 ^ a), ∑ α ∈ compSlice m s, (subDepthFiber S π a α).ncard := by
  classical
  rw [growthFunction_eq_sum_subDepthFiber hπ hfin]
  let Bpos := (boundedCompositions m (2 ^ a)).filter fun α ↦ 1 ≤ totalSize α
  have hdrop : (∑ α ∈ boundedCompositions m (2 ^ a), (subDepthFiber S π a α).ncard) =
      ∑ α ∈ Bpos, (subDepthFiber S π a α).ncard := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ ?_
    have h0 : totalSize α = 0 := by simp only [Bpos, Finset.mem_filter, hα, true_and] at hnot; omega
    rw [subDepthFiber_zero_size_eq_empty hπ a h0, Set.ncard_empty]
  have hbi : Bpos = (Finset.Icc 1 (2 ^ a)).biUnion (fun s ↦ compSlice m s) := by
    ext α; simp only [Bpos, Finset.mem_filter, mem_boundedCompositions_iff, Finset.mem_biUnion,
      Finset.mem_Icc, mem_compSlice, ← totalSize_def]
    exact ⟨fun ⟨hle, h1⟩ ↦ ⟨totalSize α, ⟨h1, hle⟩, rfl⟩,
      fun ⟨s, ⟨h1, hle⟩, hs⟩ ↦ ⟨hs ▸ hle, hs ▸ h1⟩⟩
  have hpdisj : ((Finset.Icc 1 (2 ^ a) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun s ↦ compSlice m s) := fun s₁ _ s₂ _ hne ↦ by
    change Disjoint (compSlice m s₁) (compSlice m s₂); rw [Finset.disjoint_left]
    intro α h₁ h₂; rw [mem_compSlice] at h₁ h₂; exact hne (h₁.symm.trans h₂)
  rw [hdrop, hbi, Finset.sum_biUnion hpdisj]

/-- Any per-fiber bound `|Fib_{≤ a}(α)| ≤ γ ^ |α|` on an assembly algebra with `1 ≤ m`
automatically forces `1 ≤ γ` via the size-`1` building-block fiber. -/
theorem one_le_gamma_of_subDepthFiber_bound {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} {a : ℕ} {γ : ℝ} (hm : 1 ≤ m) (hfin : (reachableSet S a).Finite)
    (hπ : IsCompositionMorphism S π)
    (hfib : ∀ s ∈ Finset.Icc 1 (2 ^ a), ∀ α ∈ compSlice m s,
      ((subDepthFiber S π a α).ncard : ℝ) ≤ γ ^ s) :
    1 ≤ γ := by
  let i₀ : Fin m := ⟨0, hm⟩
  have h1mem : 1 ∈ Finset.Icc 1 (2 ^ a) := Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_two_pow⟩
  have hαmem : Pi.single i₀ 1 ∈ compSlice m 1 := by
    rw [mem_compSlice, ← totalSize_def, totalSize_single]
  have hfib_fin : (subDepthFiber S π a (Pi.single i₀ 1)).Finite :=
    hfin.subset fun _ hO ↦ by rw [mem_subDepthFiber_iff] at hO; exact ⟨hO.2.1, hO.2.2⟩
  have hmem : S.blocks i₀ ∈ subDepthFiber S π a (Pi.single i₀ 1) := by
    rw [mem_subDepthFiber_iff]; exact ⟨hπ.1 i₀, constructible_block S i₀, by simp⟩
  have hpos : 1 ≤ (subDepthFiber S π a (Pi.single i₀ 1)).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hfib_fin).2 ⟨S.blocks i₀, hmem⟩)
  have hbd := hfib 1 h1mem (Pi.single i₀ 1) hαmem
  rw [pow_one] at hbd; exact (by exact_mod_cast hpos : (1 : ℝ) ≤ _).trans hbd

/-- **Stars-and-Bars Sum Upper Bound** (`\label{thm:upper}`, finite-sum form): if every cumulative
depth fiber of size `s ∈ [1, 2 ^ a]` has cardinality at most `γ ^ s`, then
`N(a) ≤ ∑_{s = 1}^{2 ^ a} C(s + m - 1, m - 1) * γ ^ s`. -/
theorem growthFunction_le_sum_choose_mul_pow {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} {a : ℕ} {γ : ℝ} (hm : 1 ≤ m) (hfin : (reachableSet S a).Finite)
    (hπ : IsCompositionMorphism S π)
    (hfib : ∀ s ∈ Finset.Icc 1 (2 ^ a), ∀ α ∈ compSlice m s,
      ((subDepthFiber S π a α).ncard : ℝ) ≤ γ ^ s) :
    (growthFunction S a : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 (2 ^ a), (((s + m - 1).choose (m - 1) : ℕ) : ℝ) * γ ^ s := by
  rw [growthFunction_eq_sum_compSlice hπ hfin, Nat.cast_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rw [Nat.cast_sum, ← card_compSlice_eq_choose hm s]
  exact (Finset.sum_le_sum fun α hα ↦ hfib s hs α hα).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])

private lemma sum_choose_le_pow_add_one (m B : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ Finset.Icc 1 B, (s + m - 1).choose (m - 1)) ≤ (B + 1) ^ m := by
  classical
  have hcard : ∀ s, (s + m - 1).choose (m - 1) = (compSlice m s).card := fun s ↦
    (card_compSlice_eq_choose hm s).symm
  simp_rw [hcard]
  have hpdisj : ((Finset.Icc 1 B : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun s ↦ compSlice m s) := fun s₁ _ s₂ _ hne ↦ by
    change Disjoint (compSlice m s₁) (compSlice m s₂); rw [Finset.disjoint_left]
    intro α h₁ h₂; rw [mem_compSlice] at h₁ h₂; exact hne (h₁.symm.trans h₂)
  rw [← Finset.card_biUnion hpdisj]
  have hsub : (Finset.Icc 1 B).biUnion (fun s ↦ compSlice m s) ⊆
      Fintype.piFinset (fun _ : Fin m ↦ Finset.range (B + 1)) := by
    intro α hα; rw [Finset.mem_biUnion] at hα; obtain ⟨s, hs, hαs⟩ := hα
    rw [Finset.mem_Icc] at hs; rw [mem_compSlice] at hαs; rw [Fintype.mem_piFinset]
    intro i; rw [Finset.mem_range]
    have hi := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hαs
    omega
  exact (Finset.card_le_card hsub).trans_eq (by simp [Fintype.card_piFinset])

private lemma one_le_growthFunction_of_one_le {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    {a : ℕ} (hm : 1 ≤ m) (hfin : (reachableSet S a).Finite) :
    1 ≤ growthFunction S a := by
  rw [growthFunction_def]
  exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).2
    ⟨S.blocks ⟨0, hm⟩, constructible_block S ⟨0, hm⟩, by simp⟩)

/-- **Analytical Upper Bound** (`\label{thm:upper}`, per-fiber form): under `1 ≤ m` and per-fiber
bound `|Fib_{≤ a}(α)| ≤ γ ^ |α|`, `1 ≤ γ`, `N(a) ≤ (2 ^ a + 1) ^ m * γ ^ (2 ^ a)`, and
`log N(a) ≤ 2 ^ a * log (m * γ) + m * log (2 ^ a + 1)`. -/
theorem growthFunction_upper_bound_per_fiber {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} {a : ℕ} {γ : ℝ} (hm : 1 ≤ m) (hfin : (reachableSet S a).Finite)
    (hπ : IsCompositionMorphism S π)
    (hfib : ∀ s ∈ Finset.Icc 1 (2 ^ a), ∀ α ∈ compSlice m s,
      ((subDepthFiber S π a α).ncard : ℝ) ≤ γ ^ s) :
    1 ≤ γ ∧
      (growthFunction S a : ℝ) ≤ ((2 ^ a + 1 : ℕ) : ℝ) ^ m * γ ^ (2 ^ a) ∧
      Real.log (growthFunction S a : ℝ) ≤
        (2 : ℝ) ^ a * Real.log ((m : ℝ) * γ) + (m : ℝ) * Real.log ((2 ^ a + 1 : ℕ) : ℝ) := by
  have hγ1 := one_le_gamma_of_subDepthFiber_bound hm hfin hπ hfib
  have hsum := growthFunction_le_sum_choose_mul_pow hm hfin hπ hfib
  have hprod : (growthFunction S a : ℝ) ≤ ((2 ^ a + 1 : ℕ) : ℝ) ^ m * γ ^ (2 ^ a) := by
    refine hsum.trans ?_
    calc
      ∑ s ∈ Finset.Icc 1 (2 ^ a), (((s + m - 1).choose (m - 1) : ℕ) : ℝ) * γ ^ s
        ≤ ∑ s ∈ Finset.Icc 1 (2 ^ a), (((s + m - 1).choose (m - 1) : ℕ) : ℝ) * γ ^ (2 ^ a) :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hγ1 (Finset.mem_Icc.1 hs).2) (Nat.cast_nonneg _)
      _ = (∑ s ∈ Finset.Icc 1 (2 ^ a), (((s + m - 1).choose (m - 1) : ℕ) : ℝ)) * γ ^ (2 ^ a) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((2 ^ a + 1 : ℕ) : ℝ) ^ m * γ ^ (2 ^ a) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_choose_le_pow_add_one m (2 ^ a) hm)
            (by positivity)
  refine ⟨hγ1, hprod, ?_⟩
  have hNpos : (0 : ℝ) < (growthFunction S a : ℝ) :=
    Nat.cast_pos.2 (one_le_growthFunction_of_one_le S hm hfin)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
  have hprod' : (growthFunction S a : ℝ) ≤
      ((2 ^ a + 1 : ℕ) : ℝ) ^ m * ((m : ℝ) * γ) ^ (2 ^ a) :=
    hprod.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hm1) (2 ^ a))
      (by positivity))
  have hlog := Real.log_le_log hNpos hprod'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hlog
  linarith

/-- The slice `{O ∈ reachableSet S a | totalSize (π O) = s}` of depth-`≤ a` constructible objects
realisable with `s` building-block instances. -/
def reachableSizeSlice {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (π : X → (Fin m → ℕ))
    (a s : ℕ) : Set X :=
  {O ∈ reachableSet S a | totalSize (π O) = s}

/-- Definitional unfolding of `reachableSizeSlice`. -/
theorem reachableSizeSlice_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (a s : ℕ) :
    reachableSizeSlice S π a s = {O ∈ reachableSet S a | totalSize (π O) = s} := by rfl

@[simp] theorem mem_reachableSizeSlice_iff {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (a s : ℕ) (O : X) :
    O ∈ reachableSizeSlice S π a s ↔
      (Constructible S O ∧ assemblyIndex S O ≤ a) ∧ totalSize (π O) = s := by rfl

private lemma ncard_reachableSizeSlice_eq_sum {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} {a s : ℕ} (hfin : (reachableSet S a).Finite) :
    (reachableSizeSlice S π a s).ncard =
      ∑ α ∈ compSlice m s, (subDepthFiber S π a α).ncard := by
  classical
  have heq : reachableSizeSlice S π a s = ⋃ α ∈ compSlice m s, subDepthFiber S π a α := by
    ext O
    simp only [mem_reachableSizeSlice_iff, Set.mem_iUnion, exists_prop, mem_compSlice,
      mem_subDepthFiber_iff, ← totalSize_def]
    exact ⟨fun ⟨⟨hc, hle⟩, hsz⟩ ↦ ⟨π O, hsz, rfl, hc, hle⟩,
      fun ⟨α, hsz, hπO, hc, hle⟩ ↦ ⟨⟨hc, hle⟩, hπO.symm ▸ hsz⟩⟩
  rw [heq]
  induction (compSlice m s) using Finset.induction_on with
  | empty => simp
  | insert β T hnot ih =>
    have hdisj : Disjoint (subDepthFiber S π a β) (⋃ α ∈ T, subDepthFiber S π a α) :=
      Set.disjoint_iUnion₂_right.2 fun α hα ↦
        subDepthFiber_pairwise_disjoint S π a (ne_of_mem_of_not_mem hα hnot).symm
    have hf₁ : (subDepthFiber S π a β).Finite := hfin.subset fun _ hO ↦ ⟨hO.2.1, hO.2.2⟩
    have hf₂ : (⋃ α ∈ T, subDepthFiber S π a α).Finite :=
      T.finite_toSet.biUnion fun α _ ↦ hfin.subset fun _ hO ↦ ⟨hO.2.1, hO.2.2⟩
    rw [Finset.set_biUnion_insert, Finset.sum_insert hnot, Set.ncard_union_eq hdisj hf₁ hf₂, ih]

/-- **Analytical Upper Bound** (`\label{thm:upper}`, total size-slice form `g(S) ≤ γ ^ S`): if the
number of depth-`≤ a` objects of size `s ∈ [1, 2 ^ a]` is at most `γ ^ s`, then `1 ≤ γ`,
`N(a) ≤ 2 ^ a * γ ^ (2 ^ a)`, and `log N(a) ≤ 2 ^ a * log (m * γ) + a * log 2`. -/
theorem growthFunction_upper_bound_sizeSlice {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} {a : ℕ} {γ : ℝ} (hm : 1 ≤ m) (hfin : (reachableSet S a).Finite)
    (hπ : IsCompositionMorphism S π)
    (hsize : ∀ s ∈ Finset.Icc 1 (2 ^ a), ((reachableSizeSlice S π a s).ncard : ℝ) ≤ γ ^ s) :
    1 ≤ γ ∧
      (growthFunction S a : ℝ) ≤ (2 : ℝ) ^ a * γ ^ (2 ^ a) ∧
      Real.log (growthFunction S a : ℝ) ≤
        (2 : ℝ) ^ a * Real.log ((m : ℝ) * γ) + (a : ℝ) * Real.log 2 := by
  have h1mem : 1 ∈ Finset.Icc 1 (2 ^ a) := Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_two_pow⟩
  have hslice_fin : (reachableSizeSlice S π a 1).Finite :=
    hfin.subset fun _ hO ↦ (mem_reachableSizeSlice_iff S π a 1 _).1 hO |>.1
  have hblk : S.blocks ⟨0, hm⟩ ∈ reachableSizeSlice S π a 1 := by
    rw [mem_reachableSizeSlice_iff]
    exact ⟨⟨constructible_block S ⟨0, hm⟩, by simp⟩, by rw [hπ.1 ⟨0, hm⟩, totalSize_single]⟩
  have h1le : 1 ≤ (reachableSizeSlice S π a 1).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hslice_fin).2 ⟨S.blocks ⟨0, hm⟩, hblk⟩)
  have hγ1 : 1 ≤ γ := by
    have hbd := hsize 1 h1mem; rw [pow_one] at hbd
    exact (by exact_mod_cast h1le : (1 : ℝ) ≤ _).trans hbd
  have hprod : (growthFunction S a : ℝ) ≤ (2 : ℝ) ^ a * γ ^ (2 ^ a) := by
    rw [growthFunction_eq_sum_compSlice hπ hfin, Nat.cast_sum]
    calc
      ∑ s ∈ Finset.Icc 1 (2 ^ a), ((∑ α ∈ compSlice m s, (subDepthFiber S π a α).ncard : ℕ) : ℝ)
        = ∑ s ∈ Finset.Icc 1 (2 ^ a), ((reachableSizeSlice S π a s).ncard : ℝ) :=
          Finset.sum_congr rfl fun s _ ↦ by
            exact_mod_cast (ncard_reachableSizeSlice_eq_sum hfin).symm
      _ ≤ ∑ s ∈ Finset.Icc 1 (2 ^ a), γ ^ (2 ^ a) :=
          Finset.sum_le_sum fun s hs ↦ (hsize s hs).trans
            (pow_le_pow_right₀ hγ1 (Finset.mem_Icc.1 hs).2)
      _ = (2 : ℝ) ^ a * γ ^ (2 ^ a) := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  refine ⟨hγ1, hprod, ?_⟩
  have hNpos : (0 : ℝ) < (growthFunction S a : ℝ) :=
    Nat.cast_pos.2 (one_le_growthFunction_of_one_le S hm hfin)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
  have hprod' : (growthFunction S a : ℝ) ≤ (2 : ℝ) ^ a * ((m : ℝ) * γ) ^ (2 ^ a) :=
    hprod.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hm1) _) (by positivity))
  have hlog := Real.log_le_log hNpos hprod'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hlog
  linarith

end UpperBound

/-! ### 4. Asymptotic Growth Exponent (`\label{cor:exponent}`) -/

section GrowthExponent

/-- The asymptotic growth exponent `ρ = limsup_{a → ∞} (log (log N(a))) / a` of an assembly
algebra `S`. -/
noncomputable def growthExponent {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) : ℝ :=
  Filter.limsup (rhoSeq (growthFunction S)) Filter.atTop

/-- Definitional unfolding of `growthExponent`. -/
theorem growthExponent_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) :
    growthExponent S = Filter.limsup (rhoSeq (growthFunction S)) Filter.atTop := by rfl

private lemma rhoSeq_le_of_exp_two_pow {N : ℕ → ℕ} {C : ℝ} (hC : 0 < C) {a : ℕ} (ha : 1 ≤ a)
    (hN : (N a : ℝ) ≤ Real.exp (C * (2 : ℝ) ^ a)) :
    rhoSeq N a ≤ max 0 (Real.log C) / (a : ℝ) + Real.log 2 := by
  rw [rhoSeq_def]
  rcases lt_or_ge (N a) 2 with hlt | hge
  · have h0 : Real.log (Real.log (N a : ℝ)) = 0 := by interval_cases N a <;> simp
    rw [h0, zero_div]
    have : 0 ≤ max 0 (Real.log C) / (a : ℝ) := div_nonneg (le_max_left 0 _) (Nat.cast_nonneg a)
    linarith [Real.log_pos one_lt_two]
  · have hNpos : (0 : ℝ) < (N a : ℝ) := by exact_mod_cast (by omega : 0 < N a)
    have hlogN_pos : 0 < Real.log (N a : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N a))
    have hlogN_le : Real.log (N a : ℝ) ≤ C * (2 : ℝ) ^ a := by
      simpa [Real.log_exp] using Real.log_le_log hNpos hN
    have hllog : Real.log (Real.log (N a : ℝ)) ≤ max 0 (Real.log C) + (a : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log hlogN_pos hlogN_le
      rw [Real.log_mul hC.ne' (by positivity), Real.log_pow] at h1
      linarith [le_max_right 0 (Real.log C)]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
    calc
      Real.log (Real.log (N a : ℝ)) / (a : ℝ)
        ≤ (max 0 (Real.log C) + (a : ℝ) * Real.log 2) / (a : ℝ) :=
          div_le_div_of_nonneg_right hllog ha_pos.le
      _ = max 0 (Real.log C) / (a : ℝ) + Real.log 2 := by
          rw [add_div, mul_div_cancel_left₀ _ ha_pos.ne']

private lemma upper_form_le_exp_two_pow (m : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) (a : ℕ) :
    ((2 ^ a + 1 : ℕ) : ℝ) ^ m * γ ^ (2 ^ a) ≤
      Real.exp (((m : ℝ) + Real.log γ + 1) * (2 : ℝ) ^ a) := by
  have h1 : ((2 ^ a + 1 : ℕ) : ℝ) ≤ Real.exp ((2 : ℝ) ^ a) := by
    push_cast; exact Real.add_one_le_exp ((2 : ℝ) ^ a)
  have h1m : ((2 ^ a + 1 : ℕ) : ℝ) ^ m ≤ Real.exp ((m : ℝ) * (2 : ℝ) ^ a) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 m).trans_eq (Real.exp_nat_mul _ m).symm
  have h2 : γ ^ (2 ^ a) = Real.exp (Real.log γ * (2 : ℝ) ^ a) := by
    have hγpos : 0 < γ := by linarith
    calc
      γ ^ (2 ^ a) = (Real.exp (Real.log γ)) ^ (2 ^ a) := by rw [Real.exp_log hγpos]
      _ = Real.exp (((2 ^ a : ℕ) : ℝ) * Real.log γ) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (Real.log γ * (2 : ℝ) ^ a) := by push_cast; ring_nf
  calc
    ((2 ^ a + 1 : ℕ) : ℝ) ^ m * γ ^ (2 ^ a)
      ≤ Real.exp ((m : ℝ) * (2 : ℝ) ^ a) * Real.exp (Real.log γ * (2 : ℝ) ^ a) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1m (Real.exp_pos _).le
    _ = Real.exp (((m : ℝ) + Real.log γ) * (2 : ℝ) ^ a) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (((m : ℝ) + Real.log γ + 1) * (2 : ℝ) ^ a) :=
        Real.exp_le_exp.2 (by nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) a])

/-- Doubly-exponential upper bounds ensure `rhoSeq (growthFunction S)` is bounded above along
`Filter.atTop`. -/
theorem isBoundedUnder_rhoSeq_of_exp_two_pow {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    (hhi : ∃ C > (0 : ℝ), ∀ᶠ a : ℕ in Filter.atTop,
      (growthFunction S a : ℝ) ≤ Real.exp (C * (2 : ℝ) ^ a)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (rhoSeq (growthFunction S)) := by
  obtain ⟨C, hC, hev⟩ := hhi
  refine Filter.isBoundedUnder_of_eventually_le (a := max 0 (Real.log C) + Real.log 2) ?_
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with a hNa ha
  have hdiv : max 0 (Real.log C) / (a : ℝ) ≤ max 0 (Real.log C) :=
    div_le_self (le_max_left 0 _) (Nat.one_le_cast.2 ha)
  linarith [rhoSeq_le_of_exp_two_pow hC ha hNa]

/-- Eventually having at least `2` reachable objects ensures `rhoSeq (growthFunction S)` is
cobounded under `(· ≤ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_rhoSeq_of_eventually_two_le {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} (hlo : ∀ᶠ a : ℕ in Filter.atTop, 2 ≤ growthFunction S a) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (rhoSeq (growthFunction S)) := by
  refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (x := -|Real.log (Real.log 2)|) ?_
  filter_upwards [hlo, Filter.eventually_ge_atTop 1] with a h2 ha
  rw [rhoSeq_def]
  have hll := Real.log_le_log (Real.log_pos one_lt_two)
    (Real.log_le_log zero_lt_two (by exact_mod_cast h2 : (2 : ℝ) ≤ (growthFunction S a : ℝ)))
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.2 ha
  have hneg : -|Real.log (Real.log 2)| ≤ Real.log (Real.log 2) / (a : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := neg_abs_le (Real.log (Real.log 2))
    have h2' := mul_le_mul_of_nonpos_left ha1 (neg_nonpos.2 (abs_nonneg (Real.log (Real.log 2))))
    linarith
  exact hneg.trans (div_le_div_of_nonneg_right hll (by positivity))

/-- **Growth Exponent Bounds** (`\label{cor:exponent}`): under the uniform upper bound of
`growthFunction_upper_bound_per_fiber` and `∀ᶠ a, 2 ≤ growthFunction S a`, `rhoSeq` is bounded and
cobounded along `Filter.atTop` and `0 ≤ growthExponent S ≤ Real.log 2`. -/
theorem growthExponent_bounds {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    (hhi : ∃ γ ≥ (1 : ℝ), ∀ a : ℕ,
      (growthFunction S a : ℝ) ≤ ((2 ^ a + 1 : ℕ) : ℝ) ^ m * γ ^ (2 ^ a))
    (hlo : ∀ᶠ a : ℕ in Filter.atTop, 2 ≤ growthFunction S a) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (rhoSeq (growthFunction S)) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (rhoSeq (growthFunction S)) ∧
      0 ≤ growthExponent S ∧
      growthExponent S ≤ Real.log 2 := by
  obtain ⟨γ, hγ1, hbd⟩ := hhi
  let C : ℝ := (m : ℝ) + Real.log γ + 1
  have hC : 0 < C := by have := Real.log_nonneg hγ1; positivity
  have hexp : ∀ᶠ a : ℕ in Filter.atTop, (growthFunction S a : ℝ) ≤ Real.exp (C * (2 : ℝ) ^ a) :=
    Filter.Eventually.of_forall fun a ↦ (hbd a).trans (upper_form_le_exp_two_pow m hγ1 a)
  have hbdd := isBoundedUnder_rhoSeq_of_exp_two_pow ⟨C, hC, hexp⟩
  have hcobdd := isCoboundedUnder_rhoSeq_of_eventually_two_le hlo
  refine ⟨hbdd, hcobdd, ?_, ?_⟩
  · rw [growthExponent_def]; by_contra! hneg
    have hlt : growthExponent S < 0 := by rwa [growthExponent_def]
    have htend0 : Filter.Tendsto
        (fun a : ℕ ↦ Real.log (Real.log 2) / (a : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := Real.log (Real.log 2))).div_atTop tendsto_natCast_atTop_atTop
    have hev_gt : ∀ᶠ a : ℕ in Filter.atTop,
        growthExponent S / 2 < Real.log (Real.log 2) / (a : ℝ) :=
      htend0.eventually (lt_mem_nhds (by linarith))
    have hev_le : ∀ᶠ a : ℕ in Filter.atTop,
        growthExponent S / 2 ≤ rhoSeq (growthFunction S) a := by
      filter_upwards [hev_gt, hlo, Filter.eventually_ge_atTop 1] with a hgt h2 _
      rw [rhoSeq_def]
      have hll := Real.log_le_log (Real.log_pos one_lt_two)
        (Real.log_le_log zero_lt_two (by exact_mod_cast h2 : (2 : ℝ) ≤ (growthFunction S a : ℝ)))
      exact hgt.le.trans (div_le_div_of_nonneg_right hll (Nat.cast_nonneg a))
    have hge := Filter.le_limsup_of_frequently_le hev_le.frequently hbdd
    rw [← growthExponent_def] at hge; linarith
  · rw [growthExponent_def]; by_contra! hgt
    let ε := (Filter.limsup (rhoSeq (growthFunction S)) Filter.atTop - Real.log 2) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have htendC : Filter.Tendsto
        (fun a : ℕ ↦ max 0 (Real.log C) / (a : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := max 0 (Real.log C))).div_atTop tendsto_natCast_atTop_atTop
    have hev_lt : ∀ᶠ a : ℕ in Filter.atTop, max 0 (Real.log C) / (a : ℝ) ≤ ε :=
      (htendC.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
    have hev_ub : ∀ᶠ a : ℕ in Filter.atTop,
        rhoSeq (growthFunction S) a ≤ Real.log 2 + ε := by
      filter_upwards [hexp, hev_lt, Filter.eventually_ge_atTop 1] with a hNa hle ha
      linarith [rhoSeq_le_of_exp_two_pow hC ha hNa]
    have hle := Filter.limsup_le_of_le hcobdd hev_ub
    dsimp [ε] at hle; linarith

/-- Super-exponential lower bound `exp (exp (δ * a)) ≤ N(a)` (`δ > 0`) implies strict positivity
`0 < growthExponent S` whenever `rhoSeq` is bounded above. -/
theorem growthExponent_pos_of_iterated_exp {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (rhoSeq (growthFunction S)))
    (hlo : ∃ δ > (0 : ℝ), ∀ᶠ a : ℕ in Filter.atTop,
      Real.exp (Real.exp (δ * (a : ℝ))) ≤ (growthFunction S a : ℝ)) :
    0 < growthExponent S := by
  obtain ⟨δ, hδ, hev⟩ := hlo
  have hev_δ : ∀ᶠ a : ℕ in Filter.atTop, δ ≤ rhoSeq (growthFunction S) a := by
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with a hNa ha
    rw [rhoSeq_def]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
    have hlog1 : Real.exp (δ * (a : ℝ)) ≤ Real.log (growthFunction S a : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hNa
    have hlog2 : δ * (a : ℝ) ≤ Real.log (Real.log (growthFunction S a : ℝ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog1
    rwa [le_div_iff₀ ha_pos]
  rw [growthExponent_def]
  exact hδ.trans_le (Filter.le_limsup_of_frequently_le hev_δ.frequently hbdd)

/-- **Doubly-Exponential Convergence** (`\label{cor:exponent}`, sufficiency): if
`exp (c * 2 ^ a) ≤ N(a) ≤ exp (C * 2 ^ a)` eventually for `0 < c` and `0 < C`, then
`rhoSeq (growthFunction S)` converges to `Real.log 2` and `growthExponent S = Real.log 2`. -/
theorem tendsto_rhoSeq_of_doubly_exponential {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    (hlo : ∃ c > (0 : ℝ), ∀ᶠ a : ℕ in Filter.atTop,
      Real.exp (c * (2 : ℝ) ^ a) ≤ (growthFunction S a : ℝ))
    (hhi : ∃ C > (0 : ℝ), ∀ᶠ a : ℕ in Filter.atTop,
      (growthFunction S a : ℝ) ≤ Real.exp (C * (2 : ℝ) ^ a)) :
    Filter.Tendsto (rhoSeq (growthFunction S)) Filter.atTop (nhds (Real.log 2)) ∧
      growthExponent S = Real.log 2 := by
  obtain ⟨c, hc, hev_lo⟩ := hlo
  obtain ⟨C, hC, hev_hi⟩ := hhi
  have htend_pow : Filter.Tendsto (fun a : ℕ ↦ c * (2 : ℝ) ^ a) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hev_ge1 : ∀ᶠ a : ℕ in Filter.atTop, 1 ≤ c * (2 : ℝ) ^ a :=
    htend_pow.eventually (Filter.eventually_ge_atTop 1)
  let low : ℕ → ℝ := fun a ↦ Real.log c / (a : ℝ) + Real.log 2
  let upp : ℕ → ℝ := fun a ↦ max 0 (Real.log C) / (a : ℝ) + Real.log 2
  have hlow_t : Filter.Tendsto low Filter.atTop (nhds (Real.log 2)) := by
    simpa [low] using ((tendsto_const_nhds (x := Real.log c)).div_atTop
      tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log 2))
  have hupp_t : Filter.Tendsto upp Filter.atTop (nhds (Real.log 2)) := by
    simpa [upp] using ((tendsto_const_nhds (x := max 0 (Real.log C))).div_atTop
      tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log 2))
  have htend : Filter.Tendsto (rhoSeq (growthFunction S)) Filter.atTop (nhds (Real.log 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hupp_t ?_ ?_
    · filter_upwards [hev_lo, hev_ge1, Filter.eventually_ge_atTop 1] with a hNa hc1 ha
      rw [rhoSeq_def]
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
      have hlog1 : c * (2 : ℝ) ^ a ≤ Real.log (growthFunction S a : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hNa
      have hlog2 : Real.log c + (a : ℝ) * Real.log 2 ≤
          Real.log (Real.log (growthFunction S a : ℝ)) := by
        rw [← Real.log_pow, ← Real.log_mul hc.ne' (by positivity)]
        exact Real.log_le_log (by linarith) hlog1
      calc
        low a = (Real.log c + (a : ℝ) * Real.log 2) / (a : ℝ) := by
          dsimp [low]; rw [add_div, mul_div_cancel_left₀ _ ha_pos.ne']
        _ ≤ Real.log (Real.log (growthFunction S a : ℝ)) / (a : ℝ) :=
          div_le_div_of_nonneg_right hlog2 ha_pos.le
    · filter_upwards [hev_hi, Filter.eventually_ge_atTop 1] with a hNa ha
      exact rhoSeq_le_of_exp_two_pow hC ha hNa
  exact ⟨htend, by rw [growthExponent_def, htend.limsup_eq]⟩

/-- **Exact Sub-Exponent Characterization of `ρ = log 2`** (`\label{cor:exponent}`, repaired `iff`):
under the upper bound of `growthFunction_upper_bound_per_fiber` and `∀ᶠ a, 2 ≤ growthFunction S a`,
`growthExponent S = Real.log 2` holds if and only if for every `1 < b < 2`, `exp (b ^ a) ≤ N(a)`
frequently as `a → ∞`. -/
theorem growthExponent_eq_log_two_iff {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    (hhi : ∃ γ ≥ (1 : ℝ), ∀ a : ℕ,
      (growthFunction S a : ℝ) ≤ ((2 ^ a + 1 : ℕ) : ℝ) ^ m * γ ^ (2 ^ a))
    (hlo : ∀ᶠ a : ℕ in Filter.atTop, 2 ≤ growthFunction S a) :
    growthExponent S = Real.log 2 ↔
      ∀ b : ℝ, 1 < b → b < 2 →
        ∃ᶠ a : ℕ in Filter.atTop, Real.exp (b ^ a) ≤ (growthFunction S a : ℝ) := by
  obtain ⟨hbdd, hcobdd, hge0, hle_log2⟩ := growthExponent_bounds hhi hlo
  constructor
  · intro heq b hb1 hb2
    have hlogb : Real.log b < growthExponent S := heq ▸ Real.log_lt_log (by linarith) hb2
    have hfreq : ∃ᶠ a : ℕ in Filter.atTop, Real.log b < rhoSeq (growthFunction S) a := by
      by_contra hnot; rw [Filter.not_frequently] at hnot
      have hls := Filter.limsup_le_of_le hcobdd (hnot.mono fun _ h ↦ not_lt.1 h)
      rw [← growthExponent_def] at hls; linarith
    refine (hfreq.and_eventually (hlo.and (Filter.eventually_ge_atTop 1))).mono ?_
    rintro a ⟨hgt, h2, ha⟩
    rw [rhoSeq_def] at hgt
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
    have hmul : (a : ℝ) * Real.log b < Real.log (Real.log (growthFunction S a : ℝ)) := by
      have := (lt_div_iff₀ ha_pos).1 hgt; linarith
    have hlogN_pos : 0 < Real.log (growthFunction S a : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < growthFunction S a))
    have hNpos : (0 : ℝ) < (growthFunction S a : ℝ) :=
      by exact_mod_cast (by omega : 0 < growthFunction S a)
    have hba : b ^ a ≤ Real.log (growthFunction S a : ℝ) := by
      have hexp := (Real.lt_log_iff_exp_lt hlogN_pos).1 hmul
      rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < b)] at hexp
      exact hexp.le
    exact (Real.le_log_iff_exp_le hNpos).1 hba
  · intro hfreq
    refine le_antisymm hle_log2 ?_
    by_contra! hlt
    let b : ℝ := Real.exp ((growthExponent S + Real.log 2) / 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hb1 : 1 < b := Real.one_lt_exp_iff.2 (by linarith)
    have hb2 : b < 2 := by rw [← Real.exp_log zero_lt_two]; exact Real.exp_lt_exp.2 (by linarith)
    have hfb := (hfreq b hb1 hb2).and_eventually (Filter.eventually_ge_atTop 1)
    have hfb' : ∃ᶠ a : ℕ in Filter.atTop, Real.log b ≤ rhoSeq (growthFunction S) a := by
      refine hfb.mono ?_
      rintro a ⟨hNa, ha⟩; rw [rhoSeq_def]
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
      have h1 : b ^ a ≤ Real.log (growthFunction S a : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hNa
      have h2 : (a : ℝ) * Real.log b ≤ Real.log (Real.log (growthFunction S a : ℝ)) := by
        simpa [Real.log_pow] using Real.log_le_log (pow_pos (by linarith) a) h1
      rw [le_div_iff₀ ha_pos]; linarith
    have hle := Filter.le_limsup_of_frequently_le hfb' hbdd
    rw [← growthExponent_def, Real.log_exp] at hle; linarith

end GrowthExponent

/-! ### 5. Exact Growth Exponent from Efficient Dyadic Fibers (`\label{thm:exact-exponent}`) -/

section ExactGrowthExponent

/-- **Exact Growth Exponent from Dyadic Sub-Depth Fibers** (`\label{thm:exact-exponent}`, general
form): if cumulative fibers have at most exponential size `γ ^ s` (`1 ≤ s`) and some dyadic
composition sequence `α k` of size `d * 2 ^ k` (`0 < d`) has depth-`(k + C)` fiber cardinality at
least `γ_min ^ totalSize (α k)` (`1 < γ_min`) for sufficiently large `k`, then
`rhoSeq (growthFunction S)` converges to `Real.log 2` and `growthExponent S = Real.log 2`. -/
theorem exact_growth_exponent_of_dyadic_subDepthFiber {m : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) {π : X → (Fin m → ℕ)} (hm : 1 ≤ m)
    (hfin : ∀ x y : X, (S.join x y).Finite) (hπ : IsCompositionMorphism S π)
    (hupper : ∃ γ : ℝ, ∀ a s : ℕ, 1 ≤ s → ∀ β ∈ compSlice m s,
      ((subDepthFiber S π a β).ncard : ℝ) ≤ γ ^ s)
    {d C : ℕ} (hd : 0 < d) {γ_min : ℝ} (hγ_min : 1 < γ_min) (α : ℕ → (Fin m → ℕ))
    (hlower : ∀ᶠ k : ℕ in Filter.atTop,
      totalSize (α k) = d * 2 ^ k ∧
        γ_min ^ totalSize (α k) ≤ ((subDepthFiber S π (k + C) (α k)).ncard : ℝ)) :
    Filter.Tendsto (rhoSeq (growthFunction S)) Filter.atTop (nhds (Real.log 2)) ∧
      growthExponent S = Real.log 2 := by
  obtain ⟨γ, hγ⟩ := hupper
  have hfin_reach : ∀ a : ℕ, (reachableSet S a).Finite := finite_reachableSet_of_finite_join S hfin
  have hfib_a : ∀ a : ℕ, ∀ s ∈ Finset.Icc 1 (2 ^ a), ∀ β ∈ compSlice m s,
      ((subDepthFiber S π a β).ncard : ℝ) ≤ γ ^ s := fun a s hs β hβ ↦
    hγ a s (Finset.mem_Icc.1 hs).1 β hβ
  have hγ1 : 1 ≤ γ := (growthFunction_upper_bound_per_fiber hm (hfin_reach 0) hπ (hfib_a 0)).1
  let C_up : ℝ := (m : ℝ) + Real.log γ + 1
  have hC_up : 0 < C_up := by have := Real.log_nonneg hγ1; positivity
  have hhi : ∃ C > (0 : ℝ), ∀ᶠ a : ℕ in Filter.atTop,
      (growthFunction S a : ℝ) ≤ Real.exp (C * (2 : ℝ) ^ a) :=
    ⟨C_up, hC_up, Filter.Eventually.of_forall fun a ↦
      (growthFunction_upper_bound_per_fiber hm (hfin_reach a) hπ (hfib_a a)).2.1.trans
        (upper_form_le_exp_two_pow m hγ1 a)⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 hlower
  let c_lo : ℝ := (d : ℝ) * Real.log γ_min / (2 : ℝ) ^ C
  have hc_lo : 0 < c_lo := by
    have := Real.log_pos hγ_min; have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd; positivity
  have hlo : ∃ c > (0 : ℝ), ∀ᶠ a : ℕ in Filter.atTop,
      Real.exp (c * (2 : ℝ) ^ a) ≤ (growthFunction S a : ℝ) := by
    refine ⟨c_lo, hc_lo, Filter.eventually_atTop.2 ⟨K₀ + C, fun a ha ↦ ?_⟩⟩
    let k : ℕ := a - C
    have hkC : k + C = a := by omega
    obtain ⟨hsz, hcard⟩ := hK₀ k (by omega)
    rw [hsz, hkC] at hcard
    have hsub : subDepthFiber S π a (α k) ⊆ reachableSet S a := fun _ hO ↦ by
      rw [mem_subDepthFiber_iff] at hO; exact ⟨hO.2.1, hO.2.2⟩
    have hncard_le : ((subDepthFiber S π a (α k)).ncard : ℝ) ≤ (growthFunction S a : ℝ) := by
      rw [growthFunction_def]; exact_mod_cast Set.ncard_le_ncard hsub (hfin_reach a)
    have hexp_eq : Real.exp (c_lo * (2 : ℝ) ^ a) = γ_min ^ (d * 2 ^ k) := by
      have ha_split : (2 : ℝ) ^ a = (2 : ℝ) ^ k * (2 : ℝ) ^ C := by rw [← hkC, pow_add]
      have harg : c_lo * (2 : ℝ) ^ a = ((d * 2 ^ k : ℕ) : ℝ) * Real.log γ_min := by
        dsimp [c_lo]; rw [ha_split]; push_cast; field_simp
      rw [harg, Real.exp_nat_mul, Real.exp_log (by linarith : 0 < γ_min)]
    exact (hexp_eq ▸ hcard).trans hncard_le
  exact tendsto_rhoSeq_of_doubly_exponential hlo hhi

/-- **Exact Growth Exponent** (`\label{thm:exact-exponent}`): if cumulative fibers satisfy the
exponential upper bound of `growthFunction_upper_bound_per_fiber` and a sequence `α k` of dyadic
size `d * 2 ^ k` (`0 < d`) has negative linear valence functional
`∑ i, linearCoeff V i * α k i < 0` and depth-`(k + C)` fiber cardinality at least
`γ_min ^ totalSize (α k)` (`1 < γ_min`), then `α k` eventually lies in `coneSlicePolytope V`,
`rhoSeq (growthFunction S)` converges to `Real.log 2`, and `growthExponent S = Real.log 2`. -/
theorem exact_growth_exponent_of_efficient_fiber {p m : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) {π : X → (Fin m → ℕ)} (V : ValenceSchema p m) (hm : 1 ≤ m)
    (hfin : ∀ x y : X, (S.join x y).Finite) (hπ : IsCompositionMorphism S π)
    (hupper : ∃ γ : ℝ, ∀ a s : ℕ, 1 ≤ s → ∀ β ∈ compSlice m s,
      ((subDepthFiber S π a β).ncard : ℝ) ≤ γ ^ s)
    {d C : ℕ} (hd : 0 < d) {γ_min : ℝ} (hγ_min : 1 < γ_min) (α : ℕ → (Fin m → ℕ))
    (heff : ∀ᶠ k : ℕ in Filter.atTop,
      totalSize (α k) = d * 2 ^ k ∧
        (∑ i : Fin m, linearCoeff V i * (α k i : ℝ)) < 0 ∧
        γ_min ^ totalSize (α k) ≤ ((subDepthFiber S π (k + C) (α k)).ncard : ℝ)) :
    (∀ᶠ k : ℕ in Filter.atTop, (fun i ↦ (α k i : ℝ)) ∈ coneSlicePolytope V) ∧
      Filter.Tendsto (rhoSeq (growthFunction S)) Filter.atTop (nhds (Real.log 2)) ∧
      growthExponent S = Real.log 2 := by
  have hcone : ∀ᶠ k : ℕ in Filter.atTop, (fun i ↦ (α k i : ℝ)) ∈ coneSlicePolytope V :=
    heff.mono fun _ hk ↦ (mem_coneSlicePolytope V).2 ⟨fun _ ↦ Nat.cast_nonneg _, hk.2.1.le⟩
  have hex := exact_growth_exponent_of_dyadic_subDepthFiber S hm hfin hπ hupper hd hγ_min α
    (heff.mono fun _ hk ↦ ⟨hk.1, hk.2.2⟩)
  exact ⟨hcone, hex.1, hex.2⟩

private def balancedPairWord : ∀ {k : ℕ}, (Fin (2 ^ k) → Bool) → List (Fin 2)
  | 0, f => if f 0 then [1, 0] else [0, 1]
  | k + 1, f =>
    balancedPairWord (fun i : Fin (2 ^ k) ↦ f ⟨i.1, by rw [pow_succ']; omega⟩) ++
      balancedPairWord (fun i : Fin (2 ^ k) ↦ f ⟨2 ^ k + i.1, by rw [pow_succ']; omega⟩)

private lemma balancedPairWord_length :
    ∀ {k : ℕ} (f : Fin (2 ^ k) → Bool), (balancedPairWord f).length = 2 * 2 ^ k
  | 0, f => by cases hf : f 0 <;> simp [balancedPairWord, hf]
  | k + 1, f => by
    rw [balancedPairWord, List.length_append, balancedPairWord_length, balancedPairWord_length,
      pow_succ']; ring

private lemma balancedPairWord_injective :
    ∀ {k : ℕ}, Function.Injective (@balancedPairWord k)
  | 0, f₁, f₂, h => by
    ext ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.1 (by simpa only [pow_zero] using hi)
    subst hi0
    change f₁ 0 = f₂ 0
    cases hf₁ : f₁ 0 <;> cases hf₂ : f₂ 0 <;> simp [balancedPairWord, hf₁, hf₂] at h ⊢
  | k + 1, f₁, f₂, h => by
    rw [balancedPairWord, balancedPairWord] at h
    have hl := List.append_inj h (by rw [balancedPairWord_length, balancedPairWord_length])
    have h1 := balancedPairWord_injective hl.1
    have h2 := balancedPairWord_injective hl.2
    ext ⟨j, hj⟩
    by_cases hlt : j < 2 ^ k
    · exact congrFun h1 ⟨j, hlt⟩
    · have h2j := congrFun h2 ⟨j - 2 ^ k, by rw [pow_succ'] at hj; omega⟩
      simpa [Nat.add_sub_of_le (Nat.le_of_not_lt hlt)] using h2j

private lemma balancedPairWord_tree :
    ∀ {k : ℕ} (f : Fin (2 ^ k) → Bool),
      wordComp (balancedPairWord f) = ![2 ^ k, 2 ^ k] ∧
        Constructible wordAssemblyAlgebra (balancedPairWord f) ∧
        assemblyIndex wordAssemblyAlgebra (balancedPairWord f) ≤ k + 1
  | 0, f => by
    cases hf : f 0
    · simp only [balancedPairWord, hf, Bool.false_eq_true, ↓reduceIte, pow_zero]
      have hT : IsAssemblyTreeFor wordAssemblyAlgebra [0, 1] (.node [0, 1] (.leaf 0) (.leaf 1)) :=
        isAssemblyTreeFor_join (isAssemblyTreeFor_leaf _ 0) (isAssemblyTreeFor_leaf _ 1) (by simp)
      exact ⟨by ext i; fin_cases i <;> rfl, ⟨_, hT⟩, by simpa using assemblyIndex_le_depth hT⟩
    · simp only [balancedPairWord, hf, ↓reduceIte, pow_zero]
      have hT : IsAssemblyTreeFor wordAssemblyAlgebra [1, 0] (.node [1, 0] (.leaf 1) (.leaf 0)) :=
        isAssemblyTreeFor_join (isAssemblyTreeFor_leaf _ 1) (isAssemblyTreeFor_leaf _ 0) (by simp)
      exact ⟨by ext i; fin_cases i <;> rfl, ⟨_, hT⟩, by simpa using assemblyIndex_le_depth hT⟩
  | k + 1, f => by
    let fL : Fin (2 ^ k) → Bool := fun i ↦ f ⟨i.1, by rw [pow_succ']; omega⟩
    let fR : Fin (2 ^ k) → Bool := fun i ↦ f ⟨2 ^ k + i.1, by rw [pow_succ']; omega⟩
    obtain ⟨hc₁, hcons₁, hd₁⟩ := balancedPairWord_tree fL
    obtain ⟨hc₂, hcons₂, hd₂⟩ := balancedPairWord_tree fR
    have hjoin : balancedPairWord f ∈
        wordAssemblyAlgebra.join (balancedPairWord fL) (balancedPairWord fR) := by
      simp [balancedPairWord, fL, fR]
    refine ⟨?_, constructible_join hcons₁ hcons₂ hjoin,
      (assemblyIndex_join_le hcons₁ hcons₂ hjoin).trans (by omega)⟩
    rw [isCompositionMorphism_wordComp.2 hjoin, hc₁, hc₂]
    ext i; fin_cases i <;> simp [pow_succ', two_mul]

/-- Unconditional concrete benchmark of `exact_growth_exponent_of_efficient_fiber`: the binary word
assembly algebra `wordAssemblyAlgebra` has exact growth exponent `Real.log 2`. -/
theorem growthExponent_wordAssemblyAlgebra :
    Filter.Tendsto (rhoSeq (growthFunction wordAssemblyAlgebra)) Filter.atTop
      (nhds (Real.log 2)) ∧
      growthExponent wordAssemblyAlgebra = Real.log 2 := by
  let V : ValenceSchema 1 2 := ⟨![4], fun t ↦ by fin_cases t; decide, !![1, 1]⟩
  have hupper : ∃ γ : ℝ, ∀ a s : ℕ, 1 ≤ s → ∀ β ∈ compSlice 2 s,
      ((subDepthFiber wordAssemblyAlgebra wordComp a β).ncard : ℝ) ≤ γ ^ s := by
    refine ⟨2, fun a s _ β hβ ↦ ?_⟩
    classical
    rw [mem_compSlice] at hβ
    let W : Finset (List (Fin 2)) :=
      (Fintype.piFinset fun _ : Fin s ↦ (Finset.univ : Finset (Fin 2))).map
        ⟨List.ofFn, List.ofFn_injective⟩
    have hsub : subDepthFiber wordAssemblyAlgebra wordComp a β ⊆ (W : Set (List (Fin 2))) := by
      intro w hw; rw [mem_subDepthFiber_iff] at hw
      have hlen : w.length = s := by
        rw [← totalSize_wordComp_eq_length w, hw.1, totalSize_def, hβ]
      rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨fun i : Fin s ↦ w[i.1]'(hlen ▸ i.2), by simp, ?_⟩
      apply List.ext_getElem (by simp [hlen])
      intro i _ _; simp
    have hncard := Set.ncard_le_ncard hsub W.finite_toSet
    rw [Set.ncard_coe_finset, show W.card = 2 ^ s by simp [W]] at hncard
    exact_mod_cast hncard
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hex := exact_growth_exponent_of_efficient_fiber wordAssemblyAlgebra V (by decide : 1 ≤ 2)
    (fun _ _ ↦ by simp) isCompositionMorphism_wordComp hupper (d := 2) (C := 1) (by decide)
    hsqrt (fun k ↦ ![2 ^ k, 2 ^ k]) ?_
  · exact ⟨hex.2.1, hex.2.2⟩
  · refine Filter.Eventually.of_forall fun k ↦ ⟨?_, ?_, ?_⟩
    · simp [totalSize_def, Fin.sum_univ_two, two_mul]
    · have hc : ∀ i : Fin 2, linearCoeff V i = -3 / 4 := fun i ↦ by
        fin_cases i <;> norm_num [V, linearCoeff_def]
      rw [Fin.sum_univ_two, hc 0, hc 1]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_pow,
        Nat.cast_ofNat]; linarith
    · classical
      let F : Finset (List (Fin 2)) :=
        Finset.univ.map ⟨@balancedPairWord k, balancedPairWord_injective⟩
      have hFsub : (F : Set (List (Fin 2))) ⊆
          subDepthFiber wordAssemblyAlgebra wordComp (k + 1) ![2 ^ k, 2 ^ k] := by
        intro w hw; rw [Finset.mem_coe, Finset.mem_map] at hw; obtain ⟨f, _, rfl⟩ := hw
        exact (mem_subDepthFiber_iff _ _ _ _ _).2 (balancedPairWord_tree f)
      have hfin_f : (subDepthFiber wordAssemblyAlgebra wordComp (k + 1) ![2 ^ k, 2 ^ k]).Finite :=
        (finite_reachableSet_of_finite_join wordAssemblyAlgebra (fun _ _ ↦ by simp) (k + 1)).subset
          fun _ hO ↦ ⟨hO.2.1, hO.2.2⟩
      have hle := Set.ncard_le_ncard hFsub hfin_f
      rw [Set.ncard_coe_finset, show F.card = 2 ^ (2 ^ k) by simp [F]] at hle
      have hsz : totalSize (![2 ^ k, 2 ^ k] : Fin 2 → ℕ) = 2 * 2 ^ k := by
        simp [totalSize_def, Fin.sum_univ_two, two_mul]
      have hpow : Real.sqrt 2 ^ totalSize (![2 ^ k, 2 ^ k] : Fin 2 → ℕ) =
          ((2 ^ (2 ^ k) : ℕ) : ℝ) := by
        rw [hsz, pow_mul, Real.sq_sqrt zero_le_two]; norm_cast
      rw [hpow]; exact_mod_cast hle

end ExactGrowthExponent

/-! ### 6. Constrained Growth via the Block Matroid (`\label{thm:constrained}`) -/

section ConstrainedGrowth

/-- Zero-extension of a composition `β : Fin m' → ℕ` along a block embedding `ι : Fin m' ↪ Fin m`.
-/
noncomputable def extendComp {m m' : ℕ} (ι : Fin m' ↪ Fin m) (β : Fin m' → ℕ) (i : Fin m) : ℕ :=
  let _ := Classical.propDecidable (i ∈ Set.range ι)
  if h : i ∈ Set.range ι then β h.choose else 0

/-- Definitional unfolding of `extendComp`. -/
theorem extendComp_def {m m' : ℕ} (ι : Fin m' ↪ Fin m) (β : Fin m' → ℕ) (i : Fin m) :
    extendComp ι β i =
      let _ := Classical.propDecidable (i ∈ Set.range ι)
      if h : i ∈ Set.range ι then β h.choose else 0 := by rfl

@[simp] theorem extendComp_apply_coe {m m' : ℕ} (ι : Fin m' ↪ Fin m) (β : Fin m' → ℕ)
    (k : Fin m') : extendComp ι β (ι k) = β k := by
  have hmem : ι k ∈ Set.range ι := ⟨k, rfl⟩
  rw [extendComp_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact congrArg β (ι.injective hmem.choose_spec)

theorem extendComp_apply_of_notMem {m m' : ℕ} (ι : Fin m' ↪ Fin m) (β : Fin m' → ℕ) {i : Fin m}
    (hi : i ∉ Set.range ι) : extendComp ι β i = 0 := by
  rw [extendComp_def]
  dsimp only
  exact dite_eq_right_of_eq_false (eq_false hi)

@[simp] theorem totalSize_extendComp {m m' : ℕ} (ι : Fin m' ↪ Fin m) (β : Fin m' → ℕ) :
    totalSize (extendComp ι β) = totalSize β := by
  classical
  rw [totalSize_def, totalSize_def, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
  · rw [Finset.sum_map]; simp
  · intro i _ hi
    exact extendComp_apply_of_notMem ι β fun ⟨k, hk⟩ ↦
      hi (hk ▸ Finset.mem_map_of_mem ι (Finset.mem_univ k))

/-- Every cumulative depth fiber of `S.restrictBlocks ι` embeds into the corresponding ambient
cumulative depth fiber over `extendComp ι β`. -/
theorem subDepthFiber_restrictBlocks_subset {m m' : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) (ι : Fin m' ↪ Fin m) (a : ℕ)
    (β : Fin m' → ℕ) :
    subDepthFiber (S.restrictBlocks ι) (fun x k ↦ π x (ι k)) a β ⊆
      subDepthFiber S π a (extendComp ι β) := by
  intro O hO; rw [mem_subDepthFiber_iff] at hO ⊢; obtain ⟨hproj, hcons, hle⟩ := hO
  refine ⟨?_, hcons.of_restrictBlocks, (assemblyIndex_le_restrictBlocks hcons).trans hle⟩
  ext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hi; rw [extendComp_apply_coe]; exact congrFun hproj k
  · rw [extendComp_apply_of_notMem ι β hi]
    exact hπ.eq_zero_of_constructible_restrictBlocks hcons hi

/-- Cardinality monotonicity for restricted cumulative depth fibers. -/
theorem subDepthFiber_restrictBlocks_ncard_le {m m' : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) (ι : Fin m' ↪ Fin m) {a : ℕ}
    (hfin : (reachableSet S a).Finite) (β : Fin m' → ℕ) :
    (subDepthFiber (S.restrictBlocks ι) (fun x k ↦ π x (ι k)) a β).ncard ≤
      (subDepthFiber S π a (extendComp ι β)).ncard :=
  Set.ncard_le_ncard (subDepthFiber_restrictBlocks_subset S hπ ι a β)
    (hfin.subset fun _ hO ↦ ⟨hO.2.1, hO.2.2⟩)

/-- **Constrained Growth Bound** (`\label{thm:constrained}`, analytical upper bound): restricting
`S` along `ι : Fin m' ↪ Fin m` (`1 ≤ m'`) with restricted per-fiber parameter `γ'` yields `1 ≤ γ'`,
the constrained stars-and-bars sum bound, and
`log N_{BB'}(a) ≤ 2 ^ a * log (m' * γ') + m' * log (2 ^ a + 1)`. -/
theorem constrained_growth_upper_bound {m m' : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    {π : X → (Fin m → ℕ)} (ι : Fin m' ↪ Fin m) {a : ℕ} {γ' : ℝ} (hm' : 1 ≤ m')
    (hfin : (reachableSet (S.restrictBlocks ι) a).Finite) (hπ : IsCompositionMorphism S π)
    (hfib' : ∀ s ∈ Finset.Icc 1 (2 ^ a), ∀ β ∈ compSlice m' s,
      ((subDepthFiber (S.restrictBlocks ι) (fun x k ↦ π x (ι k)) a β).ncard : ℝ) ≤ γ' ^ s) :
    1 ≤ γ' ∧
      (growthFunction (S.restrictBlocks ι) a : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 (2 ^ a), (((s + m' - 1).choose (m' - 1) : ℕ) : ℝ) * γ' ^ s ∧
      (growthFunction (S.restrictBlocks ι) a : ℝ) ≤
        ((2 ^ a + 1 : ℕ) : ℝ) ^ m' * γ' ^ (2 ^ a) ∧
      Real.log (growthFunction (S.restrictBlocks ι) a : ℝ) ≤
        (2 : ℝ) ^ a * Real.log ((m' : ℝ) * γ') + (m' : ℝ) * Real.log ((2 ^ a + 1 : ℕ) : ℝ) := by
  have hsum := growthFunction_le_sum_choose_mul_pow hm' hfin (hπ.restrictBlocks ι) hfib'
  obtain ⟨hγ'1, hprod, hlog⟩ :=
    growthFunction_upper_bound_per_fiber hm' hfin (hπ.restrictBlocks ι) hfib'
  exact ⟨hγ'1, hsum, hprod, hlog⟩

/-- **Constrained Growth via Block Matroid, Item (1)** (`\label{thm:constrained}` (1)): if the
removed block set `Set.univ \ BB'` contains a coloop of `blockMatroid α`, the restricted block
matroid rank drops strictly (`r' < r`). -/
theorem blockMatroid_restrict_rank_lt_of_exists_isColoop {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {BB' : Set (Fin m)} (hcol : ∃ e ∈ Set.univ \ BB', (blockMatroid α).IsColoop e) :
    ((blockMatroid α) ↾ BB').rank < (blockMatroid α).rank := by
  obtain ⟨e, he, hce⟩ := hcol
  exact lt_of_le_of_ne (blockMatroid_restrict_rank_le α BB') fun heq ↦
    blockMatroid_restrict_not_isColoop_of_rank_eq heq e he hce

/-- Toric-matroid dimension drop under coloop removal (`\label{thm:constrained}` (1)): for any
`BB'`-supported sub-ensemble `α ∘ f`, if `Set.univ \ BB'` contains a coloop of `blockMatroid α`,
then `(toricMatroid (α ∘ f)).rank < (toricMatroid α).rank`. -/
theorem toricMatroid_subensemble_rank_lt_of_exists_isColoop {m N N' : ℕ}
    {α : Fin N → (Fin m → ℕ)} {f : Fin N' → Fin N} {BB' : Set (Fin m)}
    (hsupp : ∀ j i, i ∉ BB' → α (f j) i = 0)
    (hcol : ∃ e ∈ Set.univ \ BB', (blockMatroid α).IsColoop e) :
    (toricMatroid (α ∘ f)).rank < (toricMatroid α).rank := by
  rw [← blockMatroid_rank_eq_toricMatroid_rank, ← blockMatroid_rank_eq_toricMatroid_rank]
  exact (blockMatroid_subensemble_rank_le hsupp).trans_lt
    (blockMatroid_restrict_rank_lt_of_exists_isColoop hcol)

/-- **Constrained Growth via Block Matroid, Item (2)** (`\label{thm:constrained}` (2), sharp
cocircuit criterion): `((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank` holds if and only if
`Set.univ \ BB'` contains no cocircuit of `blockMatroid α`. -/
theorem constrained_blockMatroid_rank_eq_iff_cocircuit {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (BB' : Set (Fin m)) :
    ((blockMatroid α) ↾ BB').rank = (blockMatroid α).rank ↔
      ∀ K, (blockMatroid α).IsCocircuit K → ¬ K ⊆ Set.univ \ BB' :=
  blockMatroid_restrict_rank_eq_iff_forall_isCocircuit α BB'

/-- Single-block removal case of `\label{thm:constrained}` (2): removing a single block `e`
preserves `(blockMatroid α).rank` if and only if `e` is not a coloop of `blockMatroid α`. -/
theorem constrained_blockMatroid_singleton_compl_rank_eq_iff {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (e : Fin m) :
    ((blockMatroid α) ↾ (Set.univ \ {e})).rank = (blockMatroid α).rank ↔
      ¬ (blockMatroid α).IsColoop e := by
  rw [← blockMatroid_delete_eq_restrict]
  refine ⟨fun heq hcol ↦ ?_, blockMatroid_deleteElem_rank_eq_of_not_isColoop⟩
  have hlt := (blockMatroid_deleteElem_rank_lt_iff α e).2 hcol; omega

/-- A building block `i : Fin m` is essential for an ensemble `α` when removing `i` strictly
reduces the rank of `blockMatroid α`. -/
def IsEssentialBlock {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (i : Fin m) : Prop :=
  ((blockMatroid α) ＼ {i}).rank < (blockMatroid α).rank

/-- Definitional unfolding of `IsEssentialBlock`. -/
theorem isEssentialBlock_def {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (i : Fin m) :
    IsEssentialBlock α i ↔ ((blockMatroid α) ＼ {i}).rank < (blockMatroid α).rank := by rfl

/-- Equivalence between `IsEssentialBlock α i` and `(blockMatroid α).IsColoop i`. -/
@[simp] theorem isEssentialBlock_iff_isColoop {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (i : Fin m) :
    IsEssentialBlock α i ↔ (blockMatroid α).IsColoop i :=
  blockMatroid_deleteElem_rank_lt_iff α i

/-- Linear-algebraic characterization of `IsEssentialBlock α i`: block `i` is essential if and only
if its row in `compositionMatrixRat α` is not a `ℚ`-linear combination of the remaining rows. -/
theorem isEssentialBlock_iff_row_notMem_span {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (i : Fin m) :
    IsEssentialBlock α i ↔
      (compositionMatrixRat α).row i ∉
        Submodule.span ℚ ((compositionMatrixRat α).row '' (Set.univ \ {i})) := by
  rw [isEssentialBlock_iff_isColoop,
    Matroid.isColoop_iff_notMem_closure_compl (by simp : i ∈ (blockMatroid α).E),
    blockMatroid_def, Matroid.vectorMatroid_ground, Matroid.vectorMatroid_closure_eq]
  simp

/-- The set of essential building blocks coincides with `(blockMatroid α).coloops`. -/
theorem setOf_isEssentialBlock_eq_coloops {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    {i : Fin m | IsEssentialBlock α i} = (blockMatroid α).coloops := by
  ext i; simp [Matroid.isColoop_iff_mem_coloops]

/-- **Constrained Growth via Block Matroid, Item (3)** (`\label{thm:constrained}` (3)): the number
of essential building blocks equals the number of coloops of `blockMatroid α`. -/
theorem ncard_essentialBlocks_eq_coloops {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    {i : Fin m | IsEssentialBlock α i}.ncard = (blockMatroid α).coloops.ncard := by
  rw [setOf_isEssentialBlock_eq_coloops]

end ConstrainedGrowth

end Papers.arxiv_2606_21363
