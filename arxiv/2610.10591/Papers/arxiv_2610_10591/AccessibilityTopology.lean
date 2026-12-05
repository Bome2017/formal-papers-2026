module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima, Jorge Vielma, "The Markov
   Accessibility Topology and its Probabilistic Structure", arXiv:2610.10591 (v1),
   https://arxiv.org/abs/2610.10591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10591.AlexandroffPrelims
public import Mathlib.Tactic.TFAE

import TauCeti.Probability.Kernel.PMF

/-!
# The Markov Accessibility Topology

This module formalizes Section 3 of Lourival Lima and Jorge Vielma, *The Markov Accessibility
Topology and its Probabilistic Structure* (`arXiv:2610.10591v1`):

1. **The one-step positive-reachability operator and topology $\tau_P$**:
   - `preimageStar κ U := {x : X | 0 < κ x U}` ($P^*(U)$) and its monotonicity, union, and
     intersection properties.
   - `markovAccessibilityTopology κ` ($\tau_P = \{U \subseteq X : P^*(U) \subseteq U\}$) and the
     proof that $(X, \tau_P)$ is an `AlexandrovDiscrete` topological space (Theorem 3.1).
2. **Coincidence with the Alexandroff topology of the accessibility preorder (`\label{T1}`)**:
   - Induction on $n$-step transitions `pow_preimageStar_subset` and the identity
     `markovAccessibilityTopology_eq_lowerSet` showing $\tau_P$ equals the downward-closed
     Alexandroff topology of `reachesPreorder κ` (Theorem 3.2).
3. **Irreducibility, connectedness, and triviality**:
   - Irreducibility implies topological connectedness of $(X, \tau_P)$ (Theorem 3.3).
   - `tfae_irreducible_markovAccessibilityTopology`: equivalence between irreducibility, global
     reachability `∀ x y, κ.Reaches x y`, and triviality `markovAccessibilityTopology κ = ⊤`
     (Theorem 3.4).
4. **Closed sets and absorbing sets**:
   - `isClosed_markovAccessibilityTopology_iff_isAbsorbingSet`: closed subsets of $(X, \tau_P)$
     are precisely absorbing subsets (Theorem 3.5).
   - `isClosed_singleton_markovAccessibilityTopology_iff`: singleton closed sets correspond to
     absorbing states (Corollary 3.7).
   - `eq_empty_or_univ_of_isClosed_of_isIrreducible`: an irreducible chain has only trivial
     closed subsets (Corollary 3.8).

## Main declarations

* `Papers.arxiv_2610_10591.preimageStar`,
  `Papers.arxiv_2610_10591.markovAccessibilityTopology`,
  `Papers.arxiv_2610_10591.alexandrovDiscrete_markovAccessibilityTopology`.
* `Papers.arxiv_2610_10591.pow_preimageStar_subset`,
  `Papers.arxiv_2610_10591.markovAccessibilityTopology_eq_lowerSet`,
  `Papers.arxiv_2610_10591.isOpen_markovAccessibilityTopology_iff_isLowerSet`.
* `Papers.arxiv_2610_10591.connectedSpace_markovAccessibilityTopology_of_isIrreducible`,
  `Papers.arxiv_2610_10591.tfae_irreducible_markovAccessibilityTopology`.
* `Papers.arxiv_2610_10591.isClosed_markovAccessibilityTopology_iff_isAbsorbingSet`,
  `Papers.arxiv_2610_10591.isClosed_singleton_markovAccessibilityTopology_iff`,
  `Papers.arxiv_2610_10591.eq_empty_or_univ_of_isClosed_of_isIrreducible`.

## Source correspondence

* `main.tex` (`arXiv:2610.10591v1`, Section 3, lines 295–735).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace Topology

namespace Papers.arxiv_2610_10591

section AccessibilityTopology

variable {X : Type*} [MeasurableSpace X]

/-- The one-step positive-probability preimage operator `P*(U) = {x ∈ X : κ x U > 0}`
(Section 3 of `arXiv:2610.10591v1`). -/
def preimageStar (κ : Kernel X X) (U : Set X) : Set X :=
  {x : X | 0 < κ x U}

/-- Membership characterization for `preimageStar κ U`. -/
@[simp, grind =]
theorem mem_preimageStar_iff (κ : Kernel X X) (U : Set X) (x : X) :
    x ∈ preimageStar κ U ↔ 0 < κ x U :=
  Iff.rfl

/-- `preimageStar κ` is monotone with respect to set inclusion. -/
theorem preimageStar_mono (κ : Kernel X X) {U V : Set X} (hUV : U ⊆ V) :
    preimageStar κ U ⊆ preimageStar κ V :=
  fun _ hx => lt_of_lt_of_le hx (measure_mono hUV)

/-- `preimageStar κ ∅ = ∅`. -/
@[simp]
theorem preimageStar_empty (κ : Kernel X X) :
    preimageStar κ ∅ = ∅ := by
  ext x
  simp

/-- `preimageStar κ univ ⊆ univ`. -/
theorem preimageStar_univ (κ : Kernel X X) :
    preimageStar κ univ ⊆ univ :=
  subset_univ _

/-- On a countable discrete state space, `preimageStar κ` commutes with arbitrary unions. -/
theorem preimageStar_sUnion [Countable X]
    (κ : Kernel X X) (S : Set (Set X)) :
    preimageStar κ (⋃₀ S) = ⋃ U ∈ S, preimageStar κ U := by
  ext x
  simp only [mem_preimageStar_iff, pos_iff_ne_zero, ne_eq, mem_iUnion, exists_prop]
  rw [MeasureTheory.measure_null_iff_singleton (Set.to_countable _)]
  push Not
  constructor
  · rintro ⟨y, ⟨U, hUS, hyU⟩, hypos⟩
    refine ⟨U, hUS, fun hzero => hypos ?_⟩
    exact le_antisymm ((measure_mono (singleton_subset_iff.mpr hyU)).trans_eq hzero) bot_le
  · rintro ⟨U, hUS, hUpos⟩
    have hUzero : κ x U ≠ 0 := hUpos
    rw [ne_eq, MeasureTheory.measure_null_iff_singleton (Set.to_countable U)] at hUzero
    push Not at hUzero
    obtain ⟨y, hyU, hypos⟩ := hUzero
    exact ⟨y, ⟨U, hUS, hyU⟩, hypos⟩

/-- `preimageStar κ` maps arbitrary intersections into intersections. -/
theorem preimageStar_sInter_subset (κ : Kernel X X) (S : Set (Set X)) :
    preimageStar κ (⋂₀ S) ⊆ ⋂ U ∈ S, preimageStar κ U := by
  intro x hx
  simp only [mem_iInter]
  intro U hUS
  exact preimageStar_mono κ (sInter_subset_of_mem hUS) hx

section CountableDiscrete

variable [Countable X]

/-- The Markov accessibility topology `τ_P = {U ⊆ X : P*(U) ⊆ U}` associated with a transition
kernel `κ` on a countable discrete state space (Theorem 3.1 of `arXiv:2610.10591v1`). -/
@[instance_reducible]
def markovAccessibilityTopology (κ : Kernel X X) : TopologicalSpace X where
  IsOpen U := preimageStar κ U ⊆ U
  isOpen_univ _ _ := mem_univ _
  isOpen_inter U V hU hV :=
    subset_inter ((preimageStar_mono κ inter_subset_left).trans hU)
      ((preimageStar_mono κ inter_subset_right).trans hV)
  isOpen_sUnion S hS := by
    rw [preimageStar_sUnion]
    exact iUnion₂_subset fun U hU => (hS U hU).trans (subset_sUnion_of_mem hU)

/-- Characterization of open sets in `markovAccessibilityTopology κ`. -/
theorem isOpen_markovAccessibilityTopology_iff (κ : Kernel X X) (U : Set X) :
    @IsOpen X (markovAccessibilityTopology κ) U ↔ preimageStar κ U ⊆ U :=
  Iff.rfl

/-- Theorem 3.1 of `arXiv:2610.10591v1`: `(X, τ_P)` is an Alexandroff topological space. -/
theorem alexandrovDiscrete_markovAccessibilityTopology (κ : Kernel X X) :
    @AlexandrovDiscrete X (markovAccessibilityTopology κ) :=
  @AlexandrovDiscrete.mk X (markovAccessibilityTopology κ) fun S hS x hx => by
    have hmem := preimageStar_sInter_subset κ S hx
    simp only [mem_iInter] at hmem
    exact mem_sInter.mpr fun U hU => hS U hU (hmem U hU)

variable [MeasurableSingletonClass X]

/-- Inductive multi-step invariance: if `P*(U) ⊆ U`, then `(P^n)*(U) ⊆ U` for every `n : ℕ`
(proof of Theorem 3.2 of `arXiv:2610.10591v1`). -/
theorem pow_preimageStar_subset (κ : Kernel X X) {U : Set X}
    (hU : preimageStar κ U ⊆ U) (n : ℕ) :
    preimageStar (κ ^ n) U ⊆ U := by
  induction n with
  | zero =>
    intro x hx
    rw [mem_preimageStar_iff, show (κ ^ 0 : Kernel X X) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply' _ (Set.to_countable U).measurableSet] at hx
    by_contra hxU
    simp [hxU] at hx
  | succ n ih =>
    intro x hx
    rw [mem_preimageStar_iff, pos_iff_ne_zero, ne_eq,
      MeasureTheory.measure_null_iff_singleton (Set.to_countable U)] at hx
    push Not at hx
    obtain ⟨y, hyU, hypos⟩ := hx
    have hpow : (κ ^ (n + 1)) x {y} = ∑' w : X, κ x {w} * (κ ^ n) w {y} := by
      rw [Nat.add_comm]
      simpa only [pow_one] using Kernel.pow_add_apply_singleton κ 1 n x y
    rw [hpow, ne_eq, tsum_eq_zero_iff] at hypos
    push Not at hypos
    obtain ⟨w, hwne⟩ := hypos
    have hxw : 0 < κ x {w} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hwne)
    have hwy : 0 < (κ ^ n) w {y} := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hwne)
    have hwU : w ∈ U := ih (lt_of_lt_of_le hwy (measure_mono (singleton_subset_iff.mpr hyU)))
    exact hU (lt_of_lt_of_le hxw (measure_mono (singleton_subset_iff.mpr hwU)))

/-- Theorem 3.2 (`\label{T1}`) of `arXiv:2610.10591v1`: `τ_P` coincides with the Alexandroff
topology `@Topology.lowerSet X (reachesPreorder κ)` associated with the accessibility preorder. -/
theorem markovAccessibilityTopology_eq_lowerSet (κ : Kernel X X) :
    markovAccessibilityTopology κ = @Topology.lowerSet X (reachesPreorder κ) := by
  ext U
  rw [isOpen_markovAccessibilityTopology_iff, isOpen_lowerSet_iff]
  constructor
  · intro hU x y hxy hyU
    obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp hxy
    exact pow_preimageStar_subset κ hU n
      (lt_of_lt_of_le hn (measure_mono (singleton_subset_iff.mpr hyU)))
  · intro hlow x hx
    rw [mem_preimageStar_iff, pos_iff_ne_zero, ne_eq,
      MeasureTheory.measure_null_iff_singleton (Set.to_countable U)] at hx
    push Not at hx
    obtain ⟨y, hyU, hypos⟩ := hx
    exact hlow (Kernel.reaches_of_pos (pos_iff_ne_zero.mpr hypos)) hyU

/-- Open sets in `markovAccessibilityTopology κ` are precisely the subsets downward closed under
`κ.Reaches` (Theorem 3.2 of `arXiv:2610.10591v1`). -/
theorem isOpen_markovAccessibilityTopology_iff_isLowerSet (κ : Kernel X X) (U : Set X) :
    @IsOpen X (markovAccessibilityTopology κ) U ↔
      ∀ ⦃x y : X⦄, κ.Reaches x y → y ∈ U → x ∈ U := by
  rw [markovAccessibilityTopology_eq_lowerSet, isOpen_lowerSet_iff]
  exact Iff.rfl

/-- Theorem 3.3 of `arXiv:2610.10591v1` (preconnectedness without nonemptiness): if `κ` is
irreducible with respect to counting measure, then `(X, τ_P)` is preconnected. -/
theorem preconnectedSpace_markovAccessibilityTopology_of_isIrreducible
    (κ : Kernel X X) [Kernel.IsIrreducible Measure.count κ] :
    @PreconnectedSpace X (markovAccessibilityTopology κ) := by
  refine @PreconnectedSpace.mk X (markovAccessibilityTopology κ) ?_
  intro U V hU hV _ ⟨u, _, huU⟩ ⟨v, _, hvV⟩
  have huv : κ.Reaches u v := Kernel.isIrreducible_count_iff_forall_reaches.mp inferInstance u v
  have huV : u ∈ V :=
    (isOpen_markovAccessibilityTopology_iff_isLowerSet κ V).mp hV huv hvV
  exact ⟨u, mem_univ u, huU, huV⟩

/-- Theorem 3.3 of `arXiv:2610.10591v1`: if `(X, P)` is an irreducible discrete-time Markov chain
on a nonempty state space, then `(X, τ_P)` is connected. -/
theorem connectedSpace_markovAccessibilityTopology_of_isIrreducible
    (κ : Kernel X X) [Nonempty X] [Kernel.IsIrreducible Measure.count κ] :
    @ConnectedSpace X (markovAccessibilityTopology κ) :=
  @ConnectedSpace.mk X (markovAccessibilityTopology κ)
    (preconnectedSpace_markovAccessibilityTopology_of_isIrreducible κ) inferInstance

/-- Theorem 3.4 of `arXiv:2610.10591v1`: for a transition kernel `κ` on a countable discrete
state space, the following are equivalent:
1. `(X, P)` is irreducible (`Kernel.IsIrreducible Measure.count κ`);
2. `x ≤ y` in the accessibility preorder for all `x, y : X`;
3. `τ_P` is the trivial (indiscrete) topology `⊤` on `X`. -/
theorem tfae_irreducible_markovAccessibilityTopology (κ : Kernel X X) :
    List.TFAE [
      Kernel.IsIrreducible Measure.count κ,
      ∀ x y : X, κ.Reaches x y,
      markovAccessibilityTopology κ = ⊤
    ] := by
  tfae_have 1 ↔ 2 := Kernel.isIrreducible_count_iff_forall_reaches
  tfae_have 2 → 3 := by
    intro hall
    ext U
    rw [@isOpen_top_iff X U]
    constructor
    · intro hU
      rcases eq_empty_or_nonempty U with rfl | ⟨y, hy⟩
      · exact Or.inl rfl
      · right
        ext x
        simp only [mem_univ, iff_true]
        exact (isOpen_markovAccessibilityTopology_iff_isLowerSet κ U).mp hU (hall x y) hy
    · rintro (rfl | rfl)
      · exact @isOpen_empty X (markovAccessibilityTopology κ)
      · exact @isOpen_univ X (markovAccessibilityTopology κ)
  tfae_have 3 → 2 := by
    intro htop x y
    let Uy : Set X := {z : X | κ.Reaches z y}
    have hUy_open : @IsOpen X (markovAccessibilityTopology κ) Uy := by
      rw [isOpen_markovAccessibilityTopology_iff_isLowerSet]
      intro a b hab hb
      exact hab.trans hb
    rw [htop, @isOpen_top_iff X Uy] at hUy_open
    rcases hUy_open with hemp | huniv
    · have hy : y ∈ Uy := Kernel.Reaches.refl y
      rw [hemp] at hy
      exact False.elim hy
    · have hx : x ∈ Uy := by
        rw [huniv]
        exact mem_univ x
      exact hx
  tfae_finish

/-- Theorem 3.5 of `arXiv:2610.10591v1`: for a Markov kernel `κ`, a subset `C ⊆ X` is closed in
`(X, τ_P)` if and only if `C` is absorbing (`∀ x ∈ C, κ x C = 1`). -/
theorem isClosed_markovAccessibilityTopology_iff_isAbsorbingSet
    (κ : Kernel X X) [IsMarkovKernel κ] (C : Set X) :
    @IsClosed X (markovAccessibilityTopology κ) C ↔ IsAbsorbingSet κ C := by
  rw [← @isOpen_compl_iff X C (markovAccessibilityTopology κ),
    isOpen_markovAccessibilityTopology_iff, isAbsorbingSet_iff]
  constructor
  · intro hcompl x hx
    have hxnot : x ∉ preimageStar κ Cᶜ := fun hxstar => hcompl hxstar hx
    rw [mem_preimageStar_iff, not_lt, nonpos_iff_eq_zero] at hxnot
    exact (prob_compl_eq_zero_iff (Set.to_countable C).measurableSet).mp hxnot
  · intro habs x hx
    rw [mem_preimageStar_iff] at hx
    by_contra hxC
    have hzero : κ x Cᶜ = 0 :=
      (prob_compl_eq_zero_iff (Set.to_countable C).measurableSet).mpr
        (habs x (by simpa using hxC))
    rw [hzero] at hx
    exact lt_irrefl 0 hx

/-- Corollary 3.7 of `arXiv:2610.10591v1`: for a Markov kernel `κ` and `x : X`, the singleton
`{x}` is closed in `(X, τ_P)` if and only if `x` is an absorbing state (`κ x {x} = 1`). -/
theorem isClosed_singleton_markovAccessibilityTopology_iff
    (κ : Kernel X X) [IsMarkovKernel κ] (x : X) :
    @IsClosed X (markovAccessibilityTopology κ) {x} ↔ IsAbsorbingState κ x := by
  rw [isClosed_markovAccessibilityTopology_iff_isAbsorbingSet,
    isAbsorbingState_iff_isAbsorbingSet_singleton]

/-- Corollary 3.8 of `arXiv:2610.10591v1`: if `(X, P)` is irreducible, then the only closed
subsets of `(X, τ_P)` are `∅` and `univ`. -/
theorem eq_empty_or_univ_of_isClosed_of_isIrreducible
    (κ : Kernel X X) [Kernel.IsIrreducible Measure.count κ]
    {C : Set X} (hC : @IsClosed X (markovAccessibilityTopology κ) C) :
    C = ∅ ∨ C = univ := by
  have htop : markovAccessibilityTopology κ = ⊤ :=
    ((tfae_irreducible_markovAccessibilityTopology κ).out 1 3).mp ‹_›
  have hopen : @IsOpen X (markovAccessibilityTopology κ) Cᶜ :=
    (@isOpen_compl_iff X C (markovAccessibilityTopology κ)).mpr hC
  rw [htop, @isOpen_top_iff X Cᶜ] at hopen
  rcases hopen with hemp | huniv
  · exact Or.inr (compl_empty_iff.mp hemp)
  · exact Or.inl (compl_univ_iff.mp huniv)

end CountableDiscrete

end AccessibilityTopology

end Papers.arxiv_2610_10591
