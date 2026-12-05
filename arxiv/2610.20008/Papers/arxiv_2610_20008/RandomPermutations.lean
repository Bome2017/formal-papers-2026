module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Ian M. Wanless,
   "Avoiding a partial Latin square with an isotope of a given Latin square",
   arXiv:2610.20008 (v1), https://arxiv.org/abs/2610.20008v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.Distributions.Uniform.Action

/-!
# Random Permutations Hitting Disjoint Matchings and Bounded Differences

Complete Lean 4 formalization of Section 2 (*Random permutations*) and the numerical threshold
inequality from Section 1 of Stijn Cambie and Ian M. Wanless, *Avoiding a partial Latin square with
an isotope of a given Latin square* (`arXiv:2610.20008v1`):

1. **Numerical threshold inequality**: $(1 - e^{-1})^3 < e^{-1}$
   (`LatinSquare.one_sub_exp_neg_one_pow_three_lt_exp_neg_one`).
2. **Bipartite matchings and random perfect matchings**: `LatinSquare.IsBipartiteMatching` on
   finite subsets of $\alpha \times \beta$, `LatinSquare.permMatching` realizing $\pi \in
   \mathrm{Perm}(\alpha)$ as the perfect matching $\{(i, \pi(i)) : i \in \alpha\}$, canonical
   equivalence `LatinSquare.permMatchingEquiv` between permutations and perfect matchings in
   $K_{\alpha, \alpha}$, and pushforward of `Equiv.Perm.uniformMeasure α` to the uniform measure
   on perfect matchings (`LatinSquare.map_permMatchingEquiv_uniformMeasure`).
3. **Rook / $k$-matching counts and containment probabilities**: `LatinSquare.kMatchingFinset`
   and `LatinSquare.kMatchingCount` ($q_k(F)$), exact finite upper and lower rook bounds on bounded
   degree edge sets (`LatinSquare.factorial_mul_kMatchingCount_le`,
   `LatinSquare.kMatchingCount_le_pow_div_factorial`,
   `LatinSquare.pow_sub_le_factorial_mul_kMatchingCount`), and exact containment probability
   $(n - k)! / n!$ under `Equiv.Perm.uniformMeasure α`
   (`LatinSquare.uniformMeasure_real_subset_permMatching`,
   `LatinSquare.uniformMeasure_real_subset_permMatching_of_mem_kMatchingFinset`).
4. **Bonferroni avoidance asymptotics**: Uniform convergence of
   $\mathbb{P}(\Pi \cap F = \varnothing)$ to $\exp(-|F| / n)$ across bounded-degree edge sets $F$
   (`LatinSquare.exists_nat_abs_uniformMeasure_real_disjoint_permMatching_sub_exp_le`).
5. **Simultaneous matching-hitting bound (Lemma 3)**: Uniform asymptotic upper bound
   $(1 - e^{-1})^r + \varepsilon$ for the probability that a uniform random perfect matching
   intersects $r$ pairwise edge-disjoint matchings, over both general finite types
   (`LatinSquare.uniformMeasure_real_forall_permMatching_inter_nonempty_le`) and `Fin n`
   (`LatinSquare.lemma_hit_random_perm_fin`).
6. **Bounded-differences inequality on `Perm (Fin n)`**: Exponential concentration for
   transposition-Lipschitz observables on `Fin n`
   (`LatinSquare.uniformMeasure_real_abs_sub_integral_gt_mul_le_fin`).

## Main declarations

- `LatinSquare.one_sub_exp_neg_one_pow_three_lt_exp_neg_one`
- `LatinSquare.IsBipartiteMatching`, `LatinSquare.isBipartiteMatching_def`,
  `LatinSquare.isBipartiteMatching_iff`, `LatinSquare.IsBipartiteMatching.subset`,
  `LatinSquare.IsBipartiteMatching.card_le_left`, `LatinSquare.IsBipartiteMatching.card_le_right`
- `LatinSquare.permMatching`, `LatinSquare.permMatching_def`, `LatinSquare.mem_permMatching_iff`,
  `LatinSquare.card_permMatching`, `LatinSquare.isBipartiteMatching_permMatching`,
  `LatinSquare.PerfectMatching`, `LatinSquare.permMatchingEquiv`,
  `LatinSquare.map_permMatchingEquiv_uniformMeasure`,
  `LatinSquare.nonempty_permMatching_inter_iff`, `LatinSquare.disjoint_permMatching_iff`
- `LatinSquare.kMatchingFinset`, `LatinSquare.kMatchingCount`,
  `LatinSquare.factorial_mul_kMatchingCount_le`, `LatinSquare.kMatchingCount_le_pow_div_factorial`,
  `LatinSquare.pow_sub_le_factorial_mul_kMatchingCount`,
  `LatinSquare.uniformMeasure_real_subset_permMatching`,
  `LatinSquare.uniformMeasure_real_subset_permMatching_of_mem_kMatchingFinset`
- `LatinSquare.exists_nat_abs_uniformMeasure_real_disjoint_permMatching_sub_exp_le`
- `LatinSquare.uniformMeasure_real_forall_permMatching_inter_nonempty_le`,
  `LatinSquare.lemma_hit_random_perm_fin`
- `LatinSquare.uniformMeasure_real_abs_sub_integral_gt_mul_le_fin`

## Source correspondence

Source file: `main_CW.tex` (`arXiv:2610.20008v1`)

- Section 1 numerical inequality (`(1 - e^{-1})^3 < e^{-1}`, lines 97–99 & 258–260):
  `LatinSquare.one_sub_exp_neg_one_pow_three_lt_exp_neg_one`.
- Section 2 bipartite matchings and random perfect matchings (lines 105–107 & 174–175):
  `LatinSquare.IsBipartiteMatching`, `LatinSquare.isBipartiteMatching_def`,
  `LatinSquare.isBipartiteMatching_iff`, `LatinSquare.IsBipartiteMatching.subset`,
  `LatinSquare.IsBipartiteMatching.injOn_fst`, `LatinSquare.IsBipartiteMatching.injOn_snd`,
  `LatinSquare.IsBipartiteMatching.card_le_left`, `LatinSquare.IsBipartiteMatching.card_le_right`,
  `LatinSquare.isBipartiteMatching_empty`, `LatinSquare.permMatching`,
  `LatinSquare.permMatching_def`, `LatinSquare.mem_permMatching_iff`,
  `LatinSquare.card_permMatching`, `LatinSquare.isBipartiteMatching_permMatching`,
  `LatinSquare.PerfectMatching`, `LatinSquare.permMatchingEquiv`,
  `LatinSquare.coe_permMatchingEquiv`, `LatinSquare.map_permMatchingEquiv_uniformMeasure`,
  `LatinSquare.nonempty_permMatching_inter_iff`, `LatinSquare.disjoint_permMatching_iff`.
- Equation `\eqref{eq:rook}` and $k$-matching probability (lines 115–125):
  `LatinSquare.kMatchingFinset`, `LatinSquare.kMatchingFinset_def`,
  `LatinSquare.mem_kMatchingFinset_iff`, `LatinSquare.kMatchingCount`,
  `LatinSquare.kMatchingCount_def`, `LatinSquare.kMatchingCount_zero`,
  `LatinSquare.card_filter_fst_biUnion_le`, `LatinSquare.card_filter_snd_biUnion_le`,
  `LatinSquare.factorial_mul_kMatchingCount_le`, `LatinSquare.kMatchingCount_le_pow_div_factorial`,
  `LatinSquare.pow_sub_le_factorial_mul_kMatchingCount`,
  `LatinSquare.uniformMeasure_real_subset_permMatching`,
  `LatinSquare.uniformMeasure_real_subset_permMatching_of_mem_kMatchingFinset`.
- Equation `\eqref{eq:avoid-union}` (lines 126–137):
  `LatinSquare.exists_nat_abs_uniformMeasure_real_disjoint_permMatching_sub_exp_le`.
- Lemma 3 (`\label{lem:hit}`, lines 105–144):
  `LatinSquare.uniformMeasure_real_forall_permMatching_inter_nonempty_le`,
  `LatinSquare.lemma_hit_random_perm_fin`.
- Equation `(3)` bounded-differences inequality (lines 158–167):
  `LatinSquare.uniformMeasure_real_abs_sub_integral_gt_mul_le_fin`.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped Finset

namespace Papers.arxiv_2610_20008

namespace LatinSquare

section NumericalHeart

/-- Numerical threshold inequality underlying the avoidance argument:
$(1 - e^{-1})^3 < e^{-1}$. -/
theorem one_sub_exp_neg_one_pow_three_lt_exp_neg_one :
    (1 - Real.exp (-1)) ^ 3 < Real.exp (-1) := by
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h_inv : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ he1_pos he1_lt3
  have h_sub_nonneg : 0 ≤ 1 - Real.exp (-1) := by
    have hle1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have h_sub_lt : 1 - Real.exp (-1) < 2 / 3 := by linarith
  have h_pow : (1 - Real.exp (-1)) ^ 3 < (2 / 3 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h_sub_lt h_sub_nonneg (by decide)
  linarith [show (2 / 3 : ℝ) ^ 3 = 8 / 27 by norm_num]

end NumericalHeart

section BipartiteMatchings

/-- A finite edge set $M \subseteq \alpha \times \beta$ is a bipartite matching if no two distinct
edges in $M$ share a left endpoint or share a right endpoint. -/
def IsBipartiteMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1)

/-- Definitional unfolding of `LatinSquare.IsBipartiteMatching`. -/
theorem isBipartiteMatching_def {α β : Type*} (M : Finset (α × β)) :
    IsBipartiteMatching M =
      ((∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1)) := by
  rfl

/-- Endpoint-uniqueness characterization of `LatinSquare.IsBipartiteMatching`. -/
@[simp, grind =]
theorem isBipartiteMatching_iff {α β : Type*} {M : Finset (α × β)} :
    IsBipartiteMatching M ↔
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1) := by
  rfl

/-- Decidability of `LatinSquare.IsBipartiteMatching` under decidable equality on vertices. -/
instance instDecidablePredIsBipartiteMatching {α β : Type*} [DecidableEq α] [DecidableEq β] :
    DecidablePred (IsBipartiteMatching (α := α) (β := β)) :=
  fun _ ↦ decidable_of_iff _ isBipartiteMatching_iff.symm

/-- The empty edge set is a bipartite matching. -/
theorem isBipartiteMatching_empty {α β : Type*} :
    IsBipartiteMatching (∅ : Finset (α × β)) := by
  simp

/-- Any subset of a bipartite matching is a bipartite matching. -/
theorem IsBipartiteMatching.subset {α β : Type*} {M N : Finset (α × β)}
    (hM : IsBipartiteMatching M) (hNM : N ⊆ M) : IsBipartiteMatching N :=
  ⟨fun e₁ he₁ e₂ he₂ ↦ hM.1 e₁ (hNM he₁) e₂ (hNM he₂),
    fun e₁ he₁ e₂ he₂ ↦ hM.2 e₁ (hNM he₁) e₂ (hNM he₂)⟩

/-- Left projection `Prod.fst` is injective on any bipartite matching. -/
theorem IsBipartiteMatching.injOn_fst {α β : Type*} {M : Finset (α × β)}
    (hM : IsBipartiteMatching M) : Set.InjOn Prod.fst (M : Set (α × β)) :=
  fun e₁ he₁ e₂ he₂ h1 ↦ Prod.ext h1 (hM.1 e₁ he₁ e₂ he₂ h1)

/-- Right projection `Prod.snd` is injective on any bipartite matching. -/
theorem IsBipartiteMatching.injOn_snd {α β : Type*} {M : Finset (α × β)}
    (hM : IsBipartiteMatching M) : Set.InjOn Prod.snd (M : Set (α × β)) :=
  fun e₁ he₁ e₂ he₂ h2 ↦ Prod.ext (hM.2 e₁ he₁ e₂ he₂ h2) h2

/-- A bipartite matching in $\alpha \times \beta$ has at most $|\alpha|$ edges. -/
theorem IsBipartiteMatching.card_le_left {α β : Type*} [Fintype α] {M : Finset (α × β)}
    (hM : IsBipartiteMatching M) : #M ≤ Fintype.card α := by
  classical
  rw [← Finset.card_image_of_injOn hM.injOn_fst]
  exact Finset.card_le_univ _

/-- A bipartite matching in $\alpha \times \beta$ has at most $|\beta|$ edges. -/
theorem IsBipartiteMatching.card_le_right {α β : Type*} [Fintype β] {M : Finset (α × β)}
    (hM : IsBipartiteMatching M) : #M ≤ Fintype.card β := by
  classical
  rw [← Finset.card_image_of_injOn hM.injOn_snd]
  exact Finset.card_le_univ _

/-- The perfect matching $\{(i, \pi(i)) : i \in \alpha\} \subseteq \alpha \times \alpha$
determined by a permutation $\pi \in \mathrm{Perm}(\alpha)$ on a finite type $\alpha$. -/
def permMatching {α : Type*} [Fintype α] (π : Equiv.Perm α) : Finset (α × α) :=
  Finset.univ.map ⟨fun i ↦ (i, π i), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Definitional unfolding of `LatinSquare.permMatching`. -/
theorem permMatching_def {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    permMatching π = Finset.univ.map ⟨fun i ↦ (i, π i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

/-- An ordered pair $e \in \alpha \times \alpha$ belongs to `permMatching π` iff
$\pi(e.1) = e.2$. -/
@[simp, grind =]
theorem mem_permMatching_iff {α : Type*} [Fintype α] {π : Equiv.Perm α} {e : α × α} :
    e ∈ permMatching π ↔ π e.1 = e.2 := by
  rcases e with ⟨i, j⟩
  rw [permMatching_def, Finset.mem_map]
  exact ⟨fun ⟨a, _, ha⟩ ↦ by cases ha; rfl, fun h ↦ ⟨i, Finset.mem_univ i, Prod.ext rfl h⟩⟩

/-- For every permutation $\pi \in \mathrm{Perm}(\alpha)$, `permMatching π` has cardinality
$|\alpha|$. -/
@[simp, grind =]
theorem card_permMatching {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    #(permMatching π) = Fintype.card α := by
  simp [permMatching_def]

/-- For every permutation $\pi \in \mathrm{Perm}(\alpha)$, `permMatching π` is a bipartite
matching. -/
theorem isBipartiteMatching_permMatching {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    IsBipartiteMatching (permMatching π) := by
  refine ⟨fun e₁ he₁ e₂ he₂ h1 ↦ ?_, fun e₁ he₁ e₂ he₂ h2 ↦ ?_⟩
  · rw [← mem_permMatching_iff.mp he₁, ← mem_permMatching_iff.mp he₂, h1]
  · exact π.injective
      ((mem_permMatching_iff.mp he₁).trans (h2.trans (mem_permMatching_iff.mp he₂).symm))

/-- The type of perfect bipartite matchings in $K_{\alpha, \alpha}$, i.e., bipartite matchings
$M \subseteq \alpha \times \alpha$ of cardinality $|\alpha|$. -/
abbrev PerfectMatching (α : Type*) [Fintype α] : Type _ :=
  {M : Finset (α × α) // IsBipartiteMatching M ∧ #M = Fintype.card α}

private lemma permMatching_bijective (α : Type*) [Fintype α] :
    Function.Bijective
      (fun π : Equiv.Perm α ↦
        (⟨permMatching π, isBipartiteMatching_permMatching π, card_permMatching π⟩ :
          PerfectMatching α)) := by
  refine ⟨fun π₁ π₂ h ↦ ?_, fun ⟨M, hM, hcard⟩ ↦ ?_⟩
  · have hset : permMatching π₁ = permMatching π₂ := congrArg Subtype.val h
    ext i
    have hmem : (i, π₁ i) ∈ permMatching π₂ := hset ▸ mem_permMatching_iff.mpr rfl
    exact (mem_permMatching_iff.mp hmem).symm
  · classical
    have hfst_card : #(M.image Prod.fst) = Fintype.card α := by
      rw [Finset.card_image_of_injOn hM.injOn_fst, hcard]
    have hfst_univ : M.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ hfst_card
    have hex (i : α) : ∃ e ∈ M, e.1 = i :=
      Finset.mem_image.mp (hfst_univ ▸ Finset.mem_univ i)
    let f : α → α := fun i ↦ (hex i).choose.2
    have hf_mem (i : α) : (i, f i) ∈ M := by
      have hspec := (hex i).choose_spec
      convert hspec.1
      exact hspec.2.symm
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      hM.2 (i₁, f i₁) (hf_mem i₁) (i₂, f i₂) (hf_mem i₂) h
    let π : Equiv.Perm α := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π, Subtype.ext ?_⟩
    have hsub : permMatching π ⊆ M := fun e he ↦ by
      have heq : π e.1 = e.2 := mem_permMatching_iff.mp he
      have hfe : f e.1 = e.2 := heq
      rcases e with ⟨i, j⟩
      dsimp only at hfe
      subst hfe
      exact hf_mem i
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_permMatching])

/-- Canonical equivalence between permutations $\pi \in \mathrm{Perm}(\alpha)$ and perfect
bipartite matchings in $K_{\alpha, \alpha}$. -/
noncomputable def permMatchingEquiv (α : Type*) [Fintype α] :
    Equiv.Perm α ≃ PerfectMatching α :=
  Equiv.ofBijective
    (fun π ↦ ⟨permMatching π, isBipartiteMatching_permMatching π, card_permMatching π⟩)
    (permMatching_bijective α)

/-- Underlying finset of `permMatchingEquiv α π` is `permMatching π`. -/
@[simp, grind =]
theorem coe_permMatchingEquiv {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    (permMatchingEquiv α π : Finset (α × α)) = permMatching π := by
  rfl

/-- Pushing forward `Equiv.Perm.uniformMeasure α` along `permMatchingEquiv α` yields the uniform
probability measure on perfect matchings in $K_{\alpha, \alpha}$. -/
theorem map_permMatchingEquiv_uniformMeasure (α : Type*) [Fintype α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    [MeasurableSpace (PerfectMatching α)] :
    (Equiv.Perm.uniformMeasure α).map (permMatchingEquiv α) =
      ProbabilityTheory.uniformOn Set.univ := by
  rw [Equiv.Perm.uniformMeasure_def]
  exact (permMatchingEquiv α).map_uniformOn_univ

/-- The intersection `permMatching π ∩ M` is nonempty iff some edge $e \in M$ satisfies
$\pi(e.1) = e.2$. -/
@[simp, grind =]
theorem nonempty_permMatching_inter_iff {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (M : Finset (α × α)) :
    (permMatching π ∩ M).Nonempty ↔ ∃ e ∈ M, π e.1 = e.2 := by
  simp [Finset.Nonempty, and_comm]

/-- `permMatching π` is disjoint from $F \subseteq \alpha \times \alpha$ iff $\pi(e.1) \ne e.2$
for every $e \in F$. -/
@[simp, grind =]
theorem disjoint_permMatching_iff {α : Type*} [Fintype α]
    (π : Equiv.Perm α) (F : Finset (α × α)) :
    Disjoint (permMatching π) F ↔ ∀ e ∈ F, π e.1 ≠ e.2 := by
  rw [Finset.disjoint_right]
  simp

end BipartiteMatchings

section RookCounts

/-- The finset of $k$-edge bipartite matchings contained in $F \subseteq \alpha \times \beta$. -/
def kMatchingFinset {α β : Type*} [DecidableEq α] [DecidableEq β] (F : Finset (α × β))
    (k : ℕ) : Finset (Finset (α × β)) :=
  (F.powersetCard k).filter IsBipartiteMatching

/-- Definitional unfolding of `LatinSquare.kMatchingFinset`. -/
theorem kMatchingFinset_def {α β : Type*} [DecidableEq α] [DecidableEq β] (F : Finset (α × β))
    (k : ℕ) :
    kMatchingFinset F k = (F.powersetCard k).filter IsBipartiteMatching := by
  rfl

/-- Membership characterization for `LatinSquare.kMatchingFinset`. -/
@[simp, grind =]
theorem mem_kMatchingFinset_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F S : Finset (α × β)} {k : ℕ} :
    S ∈ kMatchingFinset F k ↔ S ⊆ F ∧ #S = k ∧ IsBipartiteMatching S := by
  rw [kMatchingFinset_def, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- The rook number $q_k(F)$ counting $k$-edge bipartite matchings contained in $F$. -/
def kMatchingCount {α β : Type*} [DecidableEq α] [DecidableEq β] (F : Finset (α × β))
    (k : ℕ) : ℕ :=
  #(kMatchingFinset F k)

/-- Definitional unfolding of `LatinSquare.kMatchingCount`. -/
theorem kMatchingCount_def {α β : Type*} [DecidableEq α] [DecidableEq β] (F : Finset (α × β))
    (k : ℕ) :
    kMatchingCount F k = #(kMatchingFinset F k) := by
  rfl

/-- Every edge set $F$ contains exactly one $0$-edge matching (the empty matching). -/
@[simp]
theorem kMatchingCount_zero {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α × β)) : kMatchingCount F 0 = 1 := by
  have heq : kMatchingFinset F 0 = {∅} := by
    ext S
    simp only [mem_kMatchingFinset_iff, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2.1, fun h ↦ by subst h; simp⟩
  rw [kMatchingCount_def, heq, Finset.card_singleton]

/-- In a union $\bigcup_{j \in J} M_j$ of bipartite matchings, each left vertex has degree at
most $|J|$. -/
theorem card_filter_fst_biUnion_le {ι α β : Type*} [DecidableEq α] [DecidableEq β] (J : Finset ι)
    (M : ι → Finset (α × β)) (hM : ∀ j ∈ J, IsBipartiteMatching (M j)) (a : α) :
    #{e ∈ J.biUnion M | e.1 = a} ≤ #J := by
  have hsub : {e ∈ J.biUnion M | e.1 = a} ⊆ J.biUnion (fun j ↦ {e ∈ M j | e.1 = a}) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heU, hea⟩
    rcases Finset.mem_biUnion.mp heU with ⟨j, hj, hej⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hej, hea⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_one])
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have h1 : e₁.1 = e₂.1 := (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
  exact Prod.ext h1 ((hM j hj).1 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 h1)

/-- In a union $\bigcup_{j \in J} M_j$ of bipartite matchings, each right vertex has degree at
most $|J|$. -/
theorem card_filter_snd_biUnion_le {ι α β : Type*} [DecidableEq α] [DecidableEq β] (J : Finset ι)
    (M : ι → Finset (α × β)) (hM : ∀ j ∈ J, IsBipartiteMatching (M j)) (b : β) :
    #{e ∈ J.biUnion M | e.2 = b} ≤ #J := by
  have hsub : {e ∈ J.biUnion M | e.2 = b} ⊆ J.biUnion (fun j ↦ {e ∈ M j | e.2 = b}) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heU, heb⟩
    rcases Finset.mem_biUnion.mp heU with ⟨j, hj, hej⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hej, heb⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_one])
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have h2 : e₁.2 = e₂.2 := (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
  exact Prod.ext ((hM j hj).2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 h2) h2

private abbrev goodEdgeTuples {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α × β)) (k : ℕ) : Finset (Fin k → α × β) :=
  (Fintype.piFinset (fun _ : Fin k ↦ F)).filter fun t ↦
    Function.Injective (fun p ↦ (t p).1) ∧ Function.Injective (fun p ↦ (t p).2)

private lemma card_goodEdgeTuples_eq_factorial_mul_kMatchingCount {α β : Type*} [DecidableEq α]
    [DecidableEq β] (F : Finset (α × β)) (k : ℕ) :
    #(goodEdgeTuples F k) = k.factorial * kMatchingCount F k := by
  have hmaps :
      Set.MapsTo (fun t : Fin k → α × β ↦ Finset.univ.image t) (goodEdgeTuples F k)
        (kMatchingFinset F k) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htF, hinj1, hinj2⟩
    have hinj : Function.Injective t := fun p q h ↦ hinj1 (congrArg Prod.fst h)
    refine mem_kMatchingFinset_iff.mpr ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
      exact Fintype.mem_piFinset.mp htF p
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · refine ⟨fun e₁ he₁ e₂ he₂ h1 ↦ ?_, fun e₁ he₁ e₂ he₂ h2 ↦ ?_⟩
      · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp he₂
        rw [hinj1 h1]
      · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp he₂
        rw [hinj2 h2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib (S : Finset (α × β)) (hS : S ∈ kMatchingFinset F k) :
      #{t ∈ goodEdgeTuples F k | Finset.univ.image t = S} = k.factorial := by
    rcases mem_kMatchingFinset_iff.mp hS with ⟨hSF, hScard, hSmatch⟩
    have hcard_eq : Fintype.card S = Fintype.card (Fin k) := by
      rw [Fintype.card_coe, Fintype.card_fin, hScard]
    let eS : Fin k ≃ S := (Fintype.equivOfCardEq hcard_eq).symm
    have hperm : #(Finset.univ : Finset (Equiv.Perm (Fin k))) = k.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hperm]
    symm
    refine Finset.card_bij (fun σ _ p ↦ (eS (σ p)).1) (fun σ _ ↦ ?_) (fun σ₁ _ σ₂ _ heq ↦ ?_)
      (fun t ht ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p ↦
        hSF (eS (σ p)).2, ?_, ?_⟩, ?_⟩
      · intro p q h1
        have heqS : (eS (σ p)).1 = (eS (σ q)).1 :=
          hSmatch.injOn_fst (eS (σ p)).2 (eS (σ q)).2 h1
        exact σ.injective (eS.injective (Subtype.ext heqS))
      · intro p q h2
        have heqS : (eS (σ p)).1 = (eS (σ q)).1 :=
          hSmatch.injOn_snd (eS (σ p)).2 (eS (σ q)).2 h2
        exact σ.injective (eS.injective (Subtype.ext heqS))
      · ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (eS (σ p)).2, fun he ↦
          ⟨σ.symm (eS.symm ⟨e, he⟩), by simp⟩⟩
    · exact Equiv.ext fun p ↦ eS.injective (Subtype.ext (congrFun heq p))
    · rcases Finset.mem_filter.mp ht with ⟨htG, himg⟩
      rcases Finset.mem_filter.mp htG with ⟨_, hinj1, _⟩
      have hinj_t : Function.Injective t := fun p q h ↦ hinj1 (congrArg Prod.fst h)
      have htS (p : Fin k) : t p ∈ S := himg ▸ Finset.mem_image_of_mem t (Finset.mem_univ p)
      let g : Fin k → Fin k := fun p ↦ eS.symm ⟨t p, htS p⟩
      have hg_inj : Function.Injective g := fun p q h ↦ by
        have hsub : (⟨t p, htS p⟩ : S) = ⟨t q, htS q⟩ := eS.symm.injective h
        exact hinj_t (congrArg Subtype.val hsub)
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨σ, Finset.mem_univ σ, funext fun p ↦ ?_⟩
      change (eS (g p)).1 = t p
      simp [g]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, ← kMatchingCount_def, smul_eq_mul, mul_comm]

/-- Exact finite rook upper bound: $k! \, q_k(F) \le |F|^k$ for every edge set $F$ and $k \in
\mathbb{N}$. -/
theorem factorial_mul_kMatchingCount_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α × β)) (k : ℕ) :
    k.factorial * kMatchingCount F k ≤ #F ^ k := by
  rw [← card_goodEdgeTuples_eq_factorial_mul_kMatchingCount]
  calc
    #(goodEdgeTuples F k) ≤ #(Fintype.piFinset (fun _ : Fin k ↦ F)) :=
      Finset.card_filter_le _ _
    _ = #F ^ k := by simp [Fintype.card_piFinset]

/-- Real-valued rook upper bound: $q_k(F) \le |F|^k / k!$ for every edge set $F$ and $k \in
\mathbb{N}$. -/
theorem kMatchingCount_le_pow_div_factorial {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α × β)) (k : ℕ) :
    (kMatchingCount F k : ℝ) ≤ (#F : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hfac_pos, mul_comm]
  exact_mod_cast factorial_mul_kMatchingCount_le F k

private lemma card_piFinset_filter_proj_eq_le {α β γ : Type*} [DecidableEq γ]
    (F : Finset (α × β)) (hF : F.Nonempty) {k r : ℕ}
    (proj : α × β → γ) (hdeg : ∀ c : γ, #{e ∈ F | proj e = c} ≤ r) {p q : Fin k} (hpq : p ≠ q) :
    #((Fintype.piFinset (fun _ : Fin k ↦ F)).filter (fun t ↦ proj (t p) = proj (t q))) ≤
      r * #F ^ (k - 1) := by
  classical
  obtain ⟨e₀, he₀⟩ := hF
  let Ω := Fintype.piFinset (fun _ : Fin k ↦ F)
  let Ω' := Fintype.piFinset (fun i : Fin k ↦ if i = q then ({e₀} : Finset (α × β)) else F)
  let B := Ω.filter (fun t ↦ proj (t p) = proj (t q))
  have hcard_Ω' : #Ω' = #F ^ (k - 1) := by
    rw [Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    simp only [↓reduceIte, Finset.card_singleton, one_mul]
    have hcongr :
        ∏ x ∈ Finset.univ.erase q, #(if x = q then ({e₀} : Finset (α × β)) else F) =
          ∏ _x ∈ Finset.univ.erase q, #F :=
      Finset.prod_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.mem_erase.mp hx).1]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ q),
      Finset.card_univ, Fintype.card_fin]
  have hmaps : Set.MapsTo (fun t : Fin k → α × β ↦ Function.update t q e₀) B Ω' := by
    intro t ht
    have htΩ := (Finset.mem_filter.mp ht).1
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    by_cases hiq : i = q
    · subst hiq
      simp
    · dsimp only
      rw [Function.update_of_ne hiq, ite_eq_right hiq]
      exact Fintype.mem_piFinset.mp htΩ i
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib (t' : Fin k → α × β) (_ : t' ∈ Ω') :
      #{t ∈ B | Function.update t q e₀ = t'} ≤ r := by
    refine (Finset.card_le_card_of_injOn (fun t ↦ t q) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ hq ↦ ?_)).trans (hdeg (proj (t' p)))
    · rcases Finset.mem_filter.mp ht with ⟨htB, hupd⟩
      rcases Finset.mem_filter.mp htB with ⟨htΩ, hproj⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp htΩ q, ?_⟩
      have htp : t' p = t p := by
        rw [← hupd, Function.update_of_ne hpq]
      rw [htp, hproj]
    · have hupd₁ : Function.update t₁ q e₀ = t' := (Finset.mem_filter.mp ht₁).2
      have hupd₂ : Function.update t₂ q e₀ = t' := (Finset.mem_filter.mp ht₂).2
      funext i
      by_cases hiq : i = q
      · subst hiq
        exact hq
      · have h1 := congrFun hupd₁ i
        have h2 := congrFun hupd₂ i
        rw [Function.update_of_ne hiq] at h1 h2
        exact h1.trans h2.symm
  calc
    ∑ t' ∈ Ω', #{t ∈ B | Function.update t q e₀ = t'} ≤ ∑ _t' ∈ Ω', r :=
      Finset.sum_le_sum hfib
    _ = r * #F ^ (k - 1) := by rw [Finset.sum_const, hcard_Ω', smul_eq_mul, mul_comm]

/-- Finite rook lower bound: if $F \subseteq \alpha \times \beta$ satisfies $|F| \le r n$ and has
maximum left and right vertex degrees at most $r$, then for every $k \ge 1$,
$|F|^k - k^2 r^k n^{k - 1} \le k! \, q_k(F)$. -/
theorem pow_sub_le_factorial_mul_kMatchingCount {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (α × β)} {r n k : ℕ} (hk : 1 ≤ k) (hcard : #F ≤ r * n)
    (hleft : ∀ a : α, #{e ∈ F | e.1 = a} ≤ r) (hright : ∀ b : β, #{e ∈ F | e.2 = b} ≤ r) :
    (#F : ℝ) ^ k - ((k ^ 2 * r ^ k : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) ≤
      (k.factorial : ℝ) * (kMatchingCount F k : ℝ) := by
  by_cases hF : F.Nonempty
  · let Ω := Fintype.piFinset (fun _ : Fin k ↦ F)
    let P : Finset (Fin k × Fin k) := Finset.univ.filter fun pq ↦ pq.1 < pq.2
    have hP_card : 2 * #P ≤ k ^ 2 := by
      let P' : Finset (Fin k × Fin k) := P.map ⟨Prod.swap, Prod.swap_injective⟩
      have hdisj : Disjoint P P' := by
        rw [Finset.disjoint_left]
        intro pq hpq₁ hpq₂
        obtain ⟨qp, hqp, rfl⟩ := Finset.mem_map.mp hpq₂
        exact lt_asymm (Finset.mem_filter.mp hpq₁).2 (Finset.mem_filter.mp hqp).2
      calc
        2 * #P = #P + #P' := by rw [two_mul, Finset.card_map]
        _ = #(P ∪ P') := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ #(Finset.univ : Finset (Fin k × Fin k)) := Finset.card_le_univ _
        _ = k ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    let badPair (pq : Fin k × Fin k) : Finset (Fin k → α × β) :=
      Ω.filter (fun t ↦ (t pq.1).1 = (t pq.2).1 ∨ (t pq.1).2 = (t pq.2).2)
    have hbad_sub : Ω \ goodEdgeTuples F k ⊆ P.biUnion badPair := by
      intro t ht
      rcases Finset.mem_sdiff.mp ht with ⟨htΩ, hnotG⟩
      have hnot_inj :
          ¬ (Function.Injective (fun p ↦ (t p).1) ∧ Function.Injective (fun p ↦ (t p).2)) :=
        fun hinj ↦ hnotG (Finset.mem_filter.mpr ⟨htΩ, hinj⟩)
      rw [not_and_or] at hnot_inj
      rcases hnot_inj with h1 | h2
      · unfold Function.Injective at h1
        push Not at h1
        obtain ⟨p, q, heq, hne⟩ := h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Finset.mem_filter.mpr ⟨htΩ, Or.inl heq⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            Finset.mem_filter.mpr ⟨htΩ, Or.inl heq.symm⟩⟩
      · unfold Function.Injective at h2
        push Not at h2
        obtain ⟨p, q, heq, hne⟩ := h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Finset.mem_filter.mpr ⟨htΩ, Or.inr heq⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            Finset.mem_filter.mpr ⟨htΩ, Or.inr heq.symm⟩⟩
    have hbadPair_le (pq : Fin k × Fin k) (hpq : pq ∈ P) :
        #(badPair pq) ≤ 2 * r * #F ^ (k - 1) := by
      have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2.ne
      have hsub : badPair pq ⊆
          Ω.filter (fun t ↦ (t pq.1).1 = (t pq.2).1) ∪
            Ω.filter (fun t ↦ (t pq.1).2 = (t pq.2).2) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htΩ, h1 | h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htΩ, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htΩ, h2⟩)
      calc
        #(badPair pq) ≤ #(Ω.filter (fun t ↦ (t pq.1).1 = (t pq.2).1)) +
            #(Ω.filter (fun t ↦ (t pq.1).2 = (t pq.2).2)) :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ r * #F ^ (k - 1) + r * #F ^ (k - 1) :=
          Nat.add_le_add (card_piFinset_filter_proj_eq_le F hF Prod.fst hleft hne)
            (card_piFinset_filter_proj_eq_le F hF Prod.snd hright hne)
        _ = 2 * r * #F ^ (k - 1) := by ring
    have hsdiff_le : #(Ω \ goodEdgeTuples F k) ≤ k ^ 2 * r ^ k * n ^ (k - 1) := by
      calc
        #(Ω \ goodEdgeTuples F k) ≤ #(P.biUnion badPair) := Finset.card_le_card hbad_sub
        _ ≤ ∑ pq ∈ P, #(badPair pq) := Finset.card_biUnion_le
        _ ≤ ∑ _pq ∈ P, 2 * r * #F ^ (k - 1) := Finset.sum_le_sum hbadPair_le
        _ = (2 * #P) * (r * #F ^ (k - 1)) := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ k ^ 2 * (r * (r * n) ^ (k - 1)) :=
          Nat.mul_le_mul hP_card (Nat.mul_le_mul_left r (Nat.pow_le_pow_left hcard (k - 1)))
        _ = k ^ 2 * (r ^ 1 * r ^ (k - 1)) * n ^ (k - 1) := by rw [mul_pow]; ring
        _ = k ^ 2 * r ^ k * n ^ (k - 1) := by rw [← pow_add, Nat.add_sub_of_le hk]
    have hpart : #F ^ k = k.factorial * kMatchingCount F k + #(Ω \ goodEdgeTuples F k) := by
      have hΩ_card : #Ω = #F ^ k := by simp [Ω, Fintype.card_piFinset]
      have hsubG : goodEdgeTuples F k ⊆ Ω := Finset.filter_subset _ Ω
      rw [← hΩ_card, ← card_goodEdgeTuples_eq_factorial_mul_kMatchingCount, Nat.add_comm]
      exact (Finset.card_sdiff_add_card_eq_card hsubG).symm
    have hnat : #F ^ k ≤ k.factorial * kMatchingCount F k + k ^ 2 * r ^ k * n ^ (k - 1) := by
      rw [hpart]
      exact Nat.add_le_add_left hsdiff_le _
    have hreal : (#F : ℝ) ^ k ≤
        (k.factorial : ℝ) * (kMatchingCount F k : ℝ) +
          ((k ^ 2 * r ^ k : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) := by
      exact_mod_cast hnat
    linarith
  · have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    have h1 : (0 : ℝ) ≤ ((k ^ 2 * r ^ k : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) := by positivity
    have h2 : (0 : ℝ) ≤ (k.factorial : ℝ) * (kMatchingCount F k : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h0 : (#F : ℝ) ^ k = 0 := by rw [hF0, Finset.card_empty, Nat.cast_zero, zero_pow (by omega)]
    linarith

/-- Exact probability that a fixed bipartite matching $S \subseteq \alpha \times \alpha$ is
contained in a uniform random perfect matching `permMatching π`:
$\mathbb{P}(S \subseteq \Pi) = (|\alpha| - |S|)! / |\alpha|!$. -/
theorem uniformMeasure_real_subset_permMatching {α : Type*} [Fintype α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {S : Finset (α × α)} (hS : IsBipartiteMatching S) :
    (Equiv.Perm.uniformMeasure α).real {π : Equiv.Perm α | S ⊆ permMatching π} =
      ((Fintype.card α - #S).factorial : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  classical
  let dom : Finset α := S.image Prod.fst
  have hdom_card : #dom = #S := Finset.card_image_of_injOn hS.injOn_fst
  let g : α → α := fun x ↦ if hx : x ∈ dom then (Finset.mem_image.mp hx).choose.2 else x
  have hg_apply {e : α × α} (he : e ∈ S) : g e.1 = e.2 := by
    have hx : e.1 ∈ dom := Finset.mem_image_of_mem Prod.fst he
    have hspec := (Finset.mem_image.mp hx).choose_spec
    dsimp only [g]
    rw [dite_eq_left hx]
    exact hS.1 _ hspec.1 e he hspec.2
  have hg_inj : Set.InjOn g dom := by
    intro x₁ hx₁ x₂ hx₂ hgx
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hx₂
    rw [hg_apply he₁, hg_apply he₂] at hgx
    exact hS.2 e₁ he₁ e₂ he₂ hgx
  have hevent :
      {π : Equiv.Perm α | S ⊆ permMatching π} =
        {π : Equiv.Perm α | ∀ x ∈ dom, π x = g x} := by
    ext π
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h x hx ↦ ?_, fun h e he ↦ ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [hg_apply he]
      exact mem_permMatching_iff.mp (h he)
    · rw [mem_permMatching_iff, h e.1 (Finset.mem_image_of_mem Prod.fst he), hg_apply he]
  rw [hevent, Equiv.Perm.uniformMeasure_real_eqOn_finset dom g hg_inj, hdom_card]

/-- A fixed $k$-matching $S \in \mathrm{kMatchingFinset}(F, k)$ is contained in `permMatching π`
with probability $(|\alpha| - k)! / |\alpha|!$ under `Equiv.Perm.uniformMeasure α`. -/
theorem uniformMeasure_real_subset_permMatching_of_mem_kMatchingFinset {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {F S : Finset (α × α)} {k : ℕ} (hS : S ∈ kMatchingFinset F k) :
    (Equiv.Perm.uniformMeasure α).real {π : Equiv.Perm α | S ⊆ permMatching π} =
      ((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  rcases mem_kMatchingFinset_iff.mp hS with ⟨_, hcard, hmatch⟩
  rw [uniformMeasure_real_subset_permMatching hmatch, hcard]

end RookCounts

section BonferroniAvoidance

private lemma bonferroni_choose_sandwich (d K : ℕ) :
    ∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k * (d.choose k : ℝ) ≤
        (if d = 0 then (1 : ℝ) else 0) ∧
      (if d = 0 then (1 : ℝ) else 0) ≤
        ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) := by
  cases d with
  | zero =>
    constructor
    · rw [Finset.sum_range_succ']
      simp
    · rw [Finset.sum_range_succ']
      simp
  | succ m =>
    have hodd :
        ∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) =
          -(m.choose (2 * K + 1) : ℝ) := by
      have hint := Int.alternating_sum_range_choose_eq_choose (n := m) (m := 2 * K + 1)
      have hreal :
          ∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) =
            (-1 : ℝ) ^ (2 * K + 1) * (m.choose (2 * K + 1) : ℝ) := by
        exact_mod_cast hint
      rw [hreal, pow_succ, pow_mul]
      norm_num
    have heven :
        ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) =
          (m.choose (2 * K) : ℝ) := by
      have hint := Int.alternating_sum_range_choose_eq_choose (n := m) (m := 2 * K)
      have hreal :
          ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) =
            (-1 : ℝ) ^ (2 * K) * (m.choose (2 * K) : ℝ) := by
        exact_mod_cast hint
      rw [hreal, pow_mul]
      norm_num
    simp only [Nat.succ_ne_zero, ↓reduceIte, hodd, heven]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

private lemma mean_choose_inter_permMatching {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (F : Finset (α × α)) (k : ℕ) :
    (∑ π : Equiv.Perm α, ((#(permMatching π ∩ F)).choose k : ℝ)) /
        (((Fintype.card α).factorial : ℝ)) =
      (kMatchingCount F k : ℝ) *
        (((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ)) := by
  have hcard_eq (π : Equiv.Perm α) :
      (#(permMatching π ∩ F)).choose k =
        #((kMatchingFinset F k).filter (fun S ↦ S ⊆ permMatching π)) := by
    rw [← Finset.card_powersetCard k (permMatching π ∩ F)]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.subset_inter_iff, Finset.mem_filter,
      mem_kMatchingFinset_iff]
    refine ⟨fun ⟨⟨hSπ, hSF⟩, hSc⟩ ↦ ⟨⟨hSF, hSc, (isBipartiteMatching_permMatching π).subset hSπ⟩,
      hSπ⟩, fun ⟨⟨hSF, hSc, _⟩, hSπ⟩ ↦ ⟨⟨hSπ, hSF⟩, hSc⟩⟩
  have hsum :
      ∑ π : Equiv.Perm α, ((#(permMatching π ∩ F)).choose k : ℝ) =
        ∑ S ∈ kMatchingFinset F k,
          (#(Finset.univ.filter (fun π : Equiv.Perm α ↦ S ⊆ permMatching π)) : ℝ) := by
    simp_rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hsum, Finset.sum_div]
  have hterm (S : Finset (α × α)) (hS : S ∈ kMatchingFinset F k) :
      (#(Finset.univ.filter (fun π : Equiv.Perm α ↦ S ⊆ permMatching π)) : ℝ) /
          (((Fintype.card α).factorial : ℝ)) =
        ((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ) := by
    rw [← Equiv.Perm.uniformMeasure_real_setOf,
      uniformMeasure_real_subset_permMatching_of_mem_kMatchingFinset hS]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← kMatchingCount_def, nsmul_eq_mul]

private lemma bonferroni_avoid_sandwich {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (F : Finset (α × α)) (K : ℕ) :
    ∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k *
          ((kMatchingCount F k : ℝ) *
            (((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ))) ≤
        (Equiv.Perm.uniformMeasure α).real
          {π : Equiv.Perm α | Disjoint (permMatching π) F} ∧
      (Equiv.Perm.uniformMeasure α).real
          {π : Equiv.Perm α | Disjoint (permMatching π) F} ≤
        ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k *
          ((kMatchingCount F k : ℝ) *
            (((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ))) := by
  have hfac_pos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hind_eq :
      (Equiv.Perm.uniformMeasure α).real {π : Equiv.Perm α | Disjoint (permMatching π) F} =
        (∑ π : Equiv.Perm α, if #(permMatching π ∩ F) = 0 then (1 : ℝ) else 0) /
          (((Fintype.card α).factorial : ℝ)) := by
    rw [Equiv.Perm.uniformMeasure_real_setOf]
    congr 1
    rw [Finset.sum_boole]
    congr 2
    ext π
    simp only [Finset.disjoint_iff_inter_eq_empty, Finset.card_eq_zero]
  have hrewrite (M : ℕ) :
      (∑ π : Equiv.Perm α,
          ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * ((#(permMatching π ∩ F)).choose k : ℝ)) /
          (((Fintype.card α).factorial : ℝ)) =
        ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k *
          ((kMatchingCount F k : ℝ) *
            (((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ))) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc, mean_choose_inter_permMatching]
  rw [hind_eq]
  constructor
  · rw [← hrewrite (2 * K + 2)]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun π _ ↦ (bonferroni_choose_sandwich _ K).1) hfac_pos.le
  · rw [← hrewrite (2 * K + 1)]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun π _ ↦ (bonferroni_choose_sandwich _ K).2) hfac_pos.le

private lemma pow_sub_descFactorial_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n : ℝ) ^ k - (n.descFactorial k : ℝ) ≤ (k ^ 2 : ℝ) * (n : ℝ) ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hmn : m + 1 ≤ n := by omega
      have hstep : (n : ℝ) ^ (m + 1) - (n.descFactorial (m + 1) : ℝ) ≤
          (((m + 1 : ℕ) ^ 2 : ℝ)) * (n : ℝ) ^ m := by
        simpa using ih hm1 hmn
      have hdesc_le : (n.descFactorial (m + 1) : ℝ) ≤ (n : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.descFactorial_le_pow n (m + 1)
      have hsub : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) := Nat.cast_sub hmn
      rw [Nat.descFactorial_succ, Nat.cast_mul, hsub]
      have hid :
          (n : ℝ) ^ (m + 2) - ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) * (n.descFactorial (m + 1) : ℝ) =
            (n : ℝ) * ((n : ℝ) ^ (m + 1) - (n.descFactorial (m + 1) : ℝ)) +
              ((m + 1 : ℕ) : ℝ) * (n.descFactorial (m + 1) : ℝ) := by
        ring
      rw [hid]
      calc
        (n : ℝ) * ((n : ℝ) ^ (m + 1) - (n.descFactorial (m + 1) : ℝ)) +
            ((m + 1 : ℕ) : ℝ) * (n.descFactorial (m + 1) : ℝ)
          ≤ (n : ℝ) * (((m + 1 : ℕ) ^ 2 : ℝ) * (n : ℝ) ^ m) +
              ((m + 1 : ℕ) : ℝ) * (n : ℝ) ^ (m + 1) := by
            gcongr
        _ = (((m + 1 : ℕ) ^ 2 : ℝ) + ((m + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (m + 1) := by
            rw [pow_succ']
            ring
        _ ≤ (((m + 2 : ℕ) ^ 2 : ℝ)) * (n : ℝ) ^ (m + 1) := by
            gcongr
            push_cast
            nlinarith

private lemma half_pow_le_descFactorial {n k : ℕ} (h2k : 2 * k ≤ n) :
    ((n : ℝ) / 2) ^ k ≤ (n.descFactorial k : ℝ) := by
  have hlhs : ((n : ℝ) / 2) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hlhs]
  gcongr with i hi
  have hin : i ≤ n := le_trans (Finset.mem_range.mp hi).le (by omega)
  rw [Nat.cast_sub hin]
  have hi2 : (2 * i : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by have := Finset.mem_range.mp hi; omega : 2 * i ≤ n)
  linarith

private lemma abs_bonferroni_term_sub_pow_div_factorial_le {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset (α × α)} {r k : ℕ} (hn_pos : 1 ≤ Fintype.card α) (h2k : 2 * k ≤ Fintype.card α)
    (hcard : #F ≤ r * Fintype.card α) (hleft : ∀ a : α, #{e ∈ F | e.1 = a} ≤ r)
    (hright : ∀ b : α, #{e ∈ F | e.2 = b} ≤ r) :
    |(kMatchingCount F k : ℝ) *
          (((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ)) -
        ((#F : ℝ) / (Fintype.card α : ℝ)) ^ k / (k.factorial : ℝ)| ≤
      ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
  set n := Fintype.card α
  cases k with
  | zero =>
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hfac_ne]
  | succ m =>
    set k := m + 1
    have hk1 : 1 ≤ k := Nat.succ_pos m
    have hkn : k ≤ n := by omega
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdesc_pos : (0 : ℝ) < (n.descFactorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)
    have hratio :
        ((n - k).factorial : ℝ) / (n.factorial : ℝ) = (n.descFactorial k : ℝ)⁻¹ := by
      have hmul : ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hkn
      have hne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hmul, div_mul_eq_div_div, div_self hne, one_div]
    rw [hratio, ← div_eq_mul_inv, div_pow, div_div]
    rw [abs_le]
    constructor
    · -- Lower bound on T_k - (#F)^k / (n^k * k!)
      have hdesc_le : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
        exact_mod_cast Nat.descFactorial_le_pow n k
      have hle_T : (kMatchingCount F k : ℝ) / (n : ℝ) ^ k ≤
          (kMatchingCount F k : ℝ) / (n.descFactorial k : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdesc_pos hdesc_le
      have hrook_lo := pow_sub_le_factorial_mul_kMatchingCount hk1 hcard hleft hright
      have hdiff_lo :
          (#F : ℝ) ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) -
              (kMatchingCount F k : ℝ) / (n : ℝ) ^ k ≤
            ((k ^ 2 * r ^ k : ℕ) : ℝ) / ((k.factorial : ℝ) * (n : ℝ)) := by
        have hdenom_pos : (0 : ℝ) < (n : ℝ) ^ k * (k.factorial : ℝ) := by positivity
        have h1 :
            (#F : ℝ) ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) -
                (kMatchingCount F k : ℝ) / (n : ℝ) ^ k =
              ((#F : ℝ) ^ k - (k.factorial : ℝ) * (kMatchingCount F k : ℝ)) /
                ((n : ℝ) ^ k * (k.factorial : ℝ)) := by
          field_simp [hn_real_pos.ne', hfac_pos.ne']
        rw [h1]
        have hnum : (#F : ℝ) ^ k - (k.factorial : ℝ) * (kMatchingCount F k : ℝ) ≤
            ((k ^ 2 * r ^ k : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) := by linarith
        refine (div_le_div_of_nonneg_right hnum hdenom_pos.le).trans_eq ?_
        have hnk : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        rw [hnk]
        field_simp [hn_real_pos.ne', hfac_pos.ne']
      have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
      have hr2r : k ^ 2 * r ^ k ≤ k ^ 2 * (2 * r) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
      have hstep :
          ((k ^ 2 * r ^ k : ℕ) : ℝ) / ((k.factorial : ℝ) * (n : ℝ)) ≤
            ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ) / (n : ℝ) := by
        calc
          ((k ^ 2 * r ^ k : ℕ) : ℝ) / ((k.factorial : ℝ) * (n : ℝ))
              ≤ ((k ^ 2 * r ^ k : ℕ) : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_real_pos
                  (le_mul_of_one_le_left hn_real_pos.le hfac_ge1)
          _ ≤ ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hr2r) hn_real_pos.le
      linarith
    · -- Upper bound on T_k - (#F)^k / (n^k * k!)
      have hrook_hi := kMatchingCount_le_pow_div_factorial F k
      have hT_le :
          (kMatchingCount F k : ℝ) / (n.descFactorial k : ℝ) ≤
            (#F : ℝ) ^ k / ((k.factorial : ℝ) * (n.descFactorial k : ℝ)) := by
        calc
          (kMatchingCount F k : ℝ) / (n.descFactorial k : ℝ)
              ≤ ((#F : ℝ) ^ k / (k.factorial : ℝ)) / (n.descFactorial k : ℝ) :=
                div_le_div_of_nonneg_right hrook_hi hdesc_pos.le
          _ = (#F : ℝ) ^ k / ((k.factorial : ℝ) * (n.descFactorial k : ℝ)) := div_div _ _ _
      have hhalf := half_pow_le_descFactorial h2k
      have hdiff_pow := pow_sub_descFactorial_le hk1 hkn
      have hF_pow : (#F : ℝ) ^ k ≤ (r : ℝ) ^ k * (n : ℝ) ^ k := by
        have hF_real : (#F : ℝ) ≤ (r : ℝ) * (n : ℝ) := by exact_mod_cast hcard
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hF_real k).trans_eq (mul_pow _ _ _)
      have hinv_diff :
          ((n.descFactorial k : ℝ))⁻¹ - ((n : ℝ) ^ k)⁻¹ ≤
            (2 ^ k * k ^ 2 : ℝ) / (n : ℝ) ^ (k + 1) := by
        rw [inv_sub_inv hdesc_pos.ne' (pow_pos hn_real_pos k).ne']
        have hprod_ge : ((n : ℝ) ^ k / 2 ^ k) * (n : ℝ) ^ k ≤
            (n.descFactorial k : ℝ) * (n : ℝ) ^ k := by
          rw [← div_pow]
          exact mul_le_mul_of_nonneg_right hhalf (by positivity)
        calc
          ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) / ((n.descFactorial k : ℝ) * (n : ℝ) ^ k)
              ≤ ((k ^ 2 : ℝ) * (n : ℝ) ^ (k - 1)) / (((n : ℝ) ^ k / 2 ^ k) * (n : ℝ) ^ k) := by
                have hsub_nn : 0 ≤ (n : ℝ) ^ k - (n.descFactorial k : ℝ) :=
                  sub_nonneg.mpr (by exact_mod_cast Nat.descFactorial_le_pow n k)
                calc
                  ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) /
                      ((n.descFactorial k : ℝ) * (n : ℝ) ^ k)
                      ≤ ((n : ℝ) ^ k - (n.descFactorial k : ℝ)) /
                          (((n : ℝ) ^ k / 2 ^ k) * (n : ℝ) ^ k) :=
                        div_le_div_of_nonneg_left hsub_nn (by positivity) hprod_ge
                  _ ≤ ((k ^ 2 : ℝ) * (n : ℝ) ^ (k - 1)) /
                          (((n : ℝ) ^ k / 2 ^ k) * (n : ℝ) ^ k) :=
                        div_le_div_of_nonneg_right hdiff_pow (by positivity)
          _ = (2 ^ k * k ^ 2 : ℝ) / (n : ℝ) ^ (k + 1) := by
                have hnk : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
                nth_rw 1 [hnk]
                rw [pow_succ]
                field_simp [hn_real_pos.ne']
                ring
      have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
      have hFk_div : (#F : ℝ) ^ k / (k.factorial : ℝ) ≤ (r : ℝ) ^ k * (n : ℝ) ^ k := by
        calc
          (#F : ℝ) ^ k / (k.factorial : ℝ) ≤ (#F : ℝ) ^ k / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac_ge1
          _ ≤ (r : ℝ) ^ k * (n : ℝ) ^ k := by simpa using hF_pow
      have hsub_bound :
          (#F : ℝ) ^ k / ((k.factorial : ℝ) * (n.descFactorial k : ℝ)) -
              (#F : ℝ) ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) ≤
            ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ) / (n : ℝ) := by
        have heq :
            (#F : ℝ) ^ k / ((k.factorial : ℝ) * (n.descFactorial k : ℝ)) -
                (#F : ℝ) ^ k / ((n : ℝ) ^ k * (k.factorial : ℝ)) =
              ((#F : ℝ) ^ k / (k.factorial : ℝ)) *
                (((n.descFactorial k : ℝ))⁻¹ - ((n : ℝ) ^ k)⁻¹) := by
          rw [mul_comm ((n : ℝ) ^ k) (k.factorial : ℝ)]
          simp only [div_eq_mul_inv, mul_inv]
          ring
        rw [heq]
        have hinv_nn : 0 ≤ ((n.descFactorial k : ℝ))⁻¹ - ((n : ℝ) ^ k)⁻¹ :=
          sub_nonneg.mpr (inv_anti₀ hdesc_pos (by exact_mod_cast Nat.descFactorial_le_pow n k))
        calc
          ((#F : ℝ) ^ k / (k.factorial : ℝ)) * (((n.descFactorial k : ℝ))⁻¹ - ((n : ℝ) ^ k)⁻¹)
              ≤ ((r : ℝ) ^ k * (n : ℝ) ^ k) * ((2 ^ k * k ^ 2 : ℝ) / (n : ℝ) ^ (k + 1)) :=
                mul_le_mul hFk_div hinv_diff hinv_nn (by positivity)
          _ = ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ) / (n : ℝ) := by
                push_cast
                rw [mul_pow, pow_succ]
                field_simp [hn_real_pos.ne']
                ring
      linarith

private lemma abs_exp_neg_sub_sum_le {x : ℝ} {r m : ℕ} (hx0 : 0 ≤ x) (hxr : x ≤ r)
    (h2r : 2 * r ≤ m) :
    |Real.exp (-x) - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ))| ≤
      2 * (r : ℝ) ^ m / (m.factorial : ℝ) := by
  let z : ℂ := -(x : ℂ)
  have hznorm : ‖z‖ = x := by
    simp [z, abs_of_nonneg hx0]
  have hz_cond : ‖z‖ / (m.succ : ℝ) ≤ 1 / 2 := by
    rw [hznorm, div_le_iff₀ (by positivity)]
    have hm_real : (2 * r : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2r
    rw [Nat.cast_succ]
    linarith
  have hbound := Complex.exp_bound' hz_cond
  have hlhs :
      ‖Complex.exp z - ∑ k ∈ Finset.range m, z ^ k / (k.factorial : ℂ)‖ =
        |Real.exp (-x) - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ))| := by
    have hcast :
        Complex.exp z - ∑ k ∈ Finset.range m, z ^ k / (k.factorial : ℂ) =
          (((Real.exp (-x) -
            ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ))) : ℝ) : ℂ) := by
      simp only [z, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg : (-(x : ℂ)) ^ k = (-1 : ℂ) ^ k * (x : ℂ) ^ k := neg_eq_neg_one_mul (x : ℂ) ▸
        mul_pow (-1 : ℂ) (x : ℂ) k
      rw [hneg, mul_div_assoc]
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, hznorm] at hbound
  refine hbound.trans ?_
  rw [mul_comm _ 2, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxr m) zero_le_two) (Nat.cast_nonneg _)

/-- **Bonferroni avoidance estimate**: for every $r \in \mathbb{N}$ and $\varepsilon > 0$, there
exists $N \in \mathbb{N}$ such that for every finite type $\alpha$ with $|\alpha| \ge N$ and every
$F \subseteq \alpha \times \alpha$ with $|F| \le r |\alpha|$ and maximum left and right degrees at
most $r$,
$|\mathbb{P}(\Pi \cap F = \varnothing) - \exp(-|F| / |\alpha|)| \le \varepsilon$. -/
theorem exists_nat_abs_uniformMeasure_real_disjoint_permMatching_sub_exp_le (r : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace (Equiv.Perm α)]
      [MeasurableSingletonClass (Equiv.Perm α)], N ≤ Fintype.card α →
      ∀ (F : Finset (α × α)), #F ≤ r * Fintype.card α →
        (∀ a : α, #{e ∈ F | e.1 = a} ≤ r) →
        (∀ b : α, #{e ∈ F | e.2 = b} ≤ r) →
        |(Equiv.Perm.uniformMeasure α).real
            {π : Equiv.Perm α | Disjoint (permMatching π) F} -
          Real.exp (-(#F : ℝ) / (Fintype.card α : ℝ))| ≤ ε := by
  obtain ⟨M₀, hM₀⟩ :=
    Metric.tendsto_atTop.mp (FloorSemiring.tendsto_pow_div_factorial_atTop (r : ℝ)) (ε / 4)
      (by positivity)
  let K : ℕ := max r M₀
  let C : ℝ := ∑ k ∈ Finset.range (2 * K + 2), ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ)
  let N : ℕ := max (max 1 (2 * (2 * K + 2))) (⌈2 * C / ε⌉₊ + 1)
  refine ⟨N, fun {α} _ _ _ _ hN F hcard hleft hright ↦ ?_⟩
  have hn1 : 1 ≤ Fintype.card α := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn2K : 2 * (2 * K + 2) ≤ Fintype.card α :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hnC : ⌈2 * C / ε⌉₊ + 1 ≤ Fintype.card α := le_trans (le_max_right _ _) hN
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hn1
  set x : ℝ := (#F : ℝ) / (Fintype.card α : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hxr : x ≤ r := by
    rw [div_le_iff₀ hn_pos]
    exact_mod_cast hcard
  have hneg_div : -(#F : ℝ) / (Fintype.card α : ℝ) = -x := neg_div _ _
  rw [hneg_div]
  have hbonf := bonferroni_avoid_sandwich F K
  have htrunc_err (M : ℕ) (hM_le : M ≤ 2 * K + 2) :
      |∑ k ∈ Finset.range M, (-1 : ℝ) ^ k *
            ((kMatchingCount F k : ℝ) *
              (((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ))) -
          ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ))| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm_le :
        ∀ k ∈ Finset.range M,
          |(-1 : ℝ) ^ k *
              ((kMatchingCount F k : ℝ) *
                (((Fintype.card α - k).factorial : ℝ) / ((Fintype.card α).factorial : ℝ))) -
            (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ))| ≤
            ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
      intro k hk
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h2k : 2 * k ≤ Fintype.card α := by
        have hklt := Finset.mem_range.mp hk
        omega
      exact abs_bonferroni_term_sub_pow_div_factorial_le hn1 h2k hcard hleft hright
    have hsum_le :
        ∑ k ∈ Finset.range M, ((k ^ 2 * (2 * r) ^ k : ℕ) : ℝ) / (Fintype.card α : ℝ) ≤
          C / (Fintype.card α : ℝ) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_le) fun _ _ _ ↦ by positivity)
        hn_pos.le
    have hCn : C / (Fintype.card α : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hn_pos zero_lt_two]
      have hceil : 2 * C / ε ≤ (⌈2 * C / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hnC_real : (⌈2 * C / ε⌉₊ : ℝ) + 1 ≤ (Fintype.card α : ℝ) := by exact_mod_cast hnC
      have hlt : 2 * C / ε < (Fintype.card α : ℝ) := by linarith
      have hm := (div_lt_iff₀ hε).mp hlt
      linarith
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_le).trans
      (hsum_le.trans hCn))
  have htaylor_err (M : ℕ) (hMr : 2 * r ≤ M) (hMM₀ : M₀ ≤ M) :
      |Real.exp (-x) - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ))| ≤
        ε / 2 := by
    have h1 := abs_exp_neg_sub_sum_le hx0 hxr hMr
    have hd := hM₀ M hMM₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    rw [mul_div_assoc] at h1
    linarith
  have hK_r1 : 2 * r ≤ 2 * K + 1 := by have : r ≤ K := le_max_left r M₀; omega
  have hK_M1 : M₀ ≤ 2 * K + 1 := by have : M₀ ≤ K := le_max_right r M₀; omega
  have hK_r2 : 2 * r ≤ 2 * K + 2 := by omega
  have hK_M2 : M₀ ≤ 2 * K + 2 := by omega
  have herr_odd_trunc := (abs_le.mp (htrunc_err (2 * K + 1) (by omega))).2
  have herr_odd_taylor := (abs_le.mp (htaylor_err (2 * K + 1) hK_r1 hK_M1)).1
  have herr_even_trunc := (abs_le.mp (htrunc_err (2 * K + 2) le_rfl)).1
  have herr_even_taylor := (abs_le.mp (htaylor_err (2 * K + 2) hK_r2 hK_M2)).2
  rw [abs_le]
  exact ⟨by linarith [hbonf.1], by linarith [hbonf.2]⟩

end BonferroniAvoidance

section LemmaHitAndConcentration

private lemma prod_one_sub_eq_sum_powerset {ι : Type*} (s : Finset ι)
    (g : ι → ℝ) :
    ∏ i ∈ s, (1 - g i) = ∑ J ∈ s.powerset, (-1 : ℝ) ^ #J * ∏ j ∈ J, g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hins :
            ∑ J ∈ s.powerset, (-1 : ℝ) ^ #(insert a J) * ∏ j ∈ insert a J, g j =
              -g a * ∑ J ∈ s.powerset, (-1 : ℝ) ^ #J * ∏ j ∈ J, g j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          have haJ : a ∉ J := fun hm ↦ ha (Finset.mem_powerset.mp hJ hm)
          rw [Finset.card_insert_of_notMem haJ, Finset.prod_insert haJ, pow_succ]
          ring
        rw [hins]
        ring
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have ha₁ : a ∉ J₁ := fun hm ↦ ha (Finset.mem_powerset.mp hJ₁ hm)
        have ha₂ : a ∉ J₂ := fun hm ↦ ha (Finset.mem_powerset.mp hJ₂ hm)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun T ↦ T.erase a) heq
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hT₂
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a J))

/-- **Simultaneous disjoint-matching hitting bound (general finite carrier)**: for every
$r \in \mathbb{N}$ and $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for every
finite type $\alpha$ with $|\alpha| \ge N$ and every family $M_1, \dots, M_r$ of pairwise
edge-disjoint bipartite matchings in $\alpha \times \alpha$,
$\mathbb{P}(\forall i,\, \Pi \cap M_i \ne \varnothing) \le (1 - e^{-1})^r + \varepsilon$. -/
theorem uniformMeasure_real_forall_permMatching_inter_nonempty_le (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace (Equiv.Perm α)]
      [MeasurableSingletonClass (Equiv.Perm α)], N ≤ Fintype.card α →
      ∀ (M : Fin r → Finset (α × α)),
        (∀ i : Fin r, IsBipartiteMatching (M i)) →
        Pairwise (Disjoint on M) →
        (Equiv.Perm.uniformMeasure α).real
          {π : Equiv.Perm α | ∀ i : Fin r, (permMatching π ∩ M i).Nonempty} ≤
          (1 - Real.exp (-1)) ^ r + ε := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_abs_uniformMeasure_real_disjoint_permMatching_sub_exp_le r
      (show 0 < ε / (2 ^ r : ℝ) by positivity)
  refine ⟨max N₀ 1, fun {α} _ _ _ _ hN M hM hdisj ↦ ?_⟩
  have hN₀_le : N₀ ≤ Fintype.card α := le_trans (le_max_left _ _) hN
  have hn1 : 1 ≤ Fintype.card α := le_trans (le_max_right _ _) hN
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hn1
  -- Inclusion-exclusion over J ⊆ Fin r
  have hie :
      (Equiv.Perm.uniformMeasure α).real
          {π : Equiv.Perm α | ∀ i : Fin r, (permMatching π ∩ M i).Nonempty} =
        ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℝ) ^ #J *
            (Equiv.Perm.uniformMeasure α).real
              {π : Equiv.Perm α | Disjoint (permMatching π) (J.biUnion M)} := by
    have hpt (π : Equiv.Perm α) :
        (if ∀ i : Fin r, (permMatching π ∩ M i).Nonempty then (1 : ℝ) else 0) =
          ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
            (-1 : ℝ) ^ #J *
              (if Disjoint (permMatching π) (J.biUnion M) then (1 : ℝ) else 0) := by
      have hlhs :
          (if ∀ i : Fin r, (permMatching π ∩ M i).Nonempty then (1 : ℝ) else 0) =
            ∏ i ∈ (Finset.univ : Finset (Fin r)),
              (1 - if Disjoint (permMatching π) (M i) then (1 : ℝ) else 0) := by
        by_cases hall : ∀ i : Fin r, (permMatching π ∩ M i).Nonempty
        · rw [ite_eq_left hall, Finset.prod_eq_one]
          intro i _
          rw [ite_eq_right (Finset.not_disjoint_iff_nonempty_inter.mpr (hall i)), sub_zero]
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hdisj₀ : Disjoint (permMatching π) (M i₀) :=
            Finset.disjoint_iff_inter_eq_empty.mpr hi₀
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
          rw [ite_eq_left hdisj₀, sub_self]
      rw [hlhs, prod_one_sub_eq_sum_powerset]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      congr 1
      simp only [Finset.disjoint_biUnion_right]
      by_cases hJ : ∀ j ∈ J, Disjoint (permMatching π) (M j)
      · rw [ite_eq_left hJ]
        exact Finset.prod_eq_one fun j hj ↦ by rw [ite_eq_left (hJ j hj)]
      · rw [ite_eq_right hJ]
        push Not at hJ
        obtain ⟨j₀, hj₀, hnd⟩ := hJ
        exact Finset.prod_eq_zero hj₀ (by rw [ite_eq_right hnd])
    have hprob_all :
        (Equiv.Perm.uniformMeasure α).real
            {π : Equiv.Perm α | ∀ i : Fin r, (permMatching π ∩ M i).Nonempty} =
          (∑ π : Equiv.Perm α,
            if ∀ i : Fin r, (permMatching π ∩ M i).Nonempty then (1 : ℝ) else 0) /
            (((Fintype.card α).factorial : ℝ)) := by
      rw [Equiv.Perm.uniformMeasure_real_setOf, Finset.sum_boole]
    have hprob_J (J : Finset (Fin r)) :
        (Equiv.Perm.uniformMeasure α).real
            {π : Equiv.Perm α | Disjoint (permMatching π) (J.biUnion M)} =
          (∑ π : Equiv.Perm α,
            if Disjoint (permMatching π) (J.biUnion M) then (1 : ℝ) else 0) /
            (((Fintype.card α).factorial : ℝ)) := by
      rw [Equiv.Perm.uniformMeasure_real_setOf, Finset.sum_boole]
    rw [hprob_all]
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc, hprob_J]
  -- Exact product formula for the exponential sum
  have hexp_sum :
      ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℝ) ^ #J * Real.exp (-(#(J.biUnion M) : ℝ) / (Fintype.card α : ℝ)) =
        ∏ i ∈ (Finset.univ : Finset (Fin r)),
          (1 - Real.exp (-(#(M i) : ℝ) / (Fintype.card α : ℝ))) := by
    rw [prod_one_sub_eq_sum_powerset]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    congr 1
    have hcard_J : #(J.biUnion M) = ∑ j ∈ J, #(M j) :=
      Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij
    have hsum_div :
        -(∑ j ∈ J, (#(M j) : ℝ)) / (Fintype.card α : ℝ) =
          ∑ j ∈ J, -(#(M j) : ℝ) / (Fintype.card α : ℝ) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
    rw [hcard_J, Nat.cast_sum, hsum_div, Real.exp_sum]
  -- Bound the product by (1 - exp (-1)) ^ r
  have hprod_le :
      ∏ i ∈ (Finset.univ : Finset (Fin r)),
          (1 - Real.exp (-(#(M i) : ℝ) / (Fintype.card α : ℝ))) ≤
        (1 - Real.exp (-1)) ^ r := by
    have h1 : (1 - Real.exp (-1)) ^ r =
        ∏ _i ∈ (Finset.univ : Finset (Fin r)), (1 - Real.exp (-1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    gcongr with i _
    · intro j _
      have hle0 : -(#(M j) : ℝ) / (Fintype.card α : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hn_pos.le
      linarith [Real.exp_le_one_iff.mpr hle0]
    · have hMi : (#(M i) : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast (hM i).card_le_left
      have hge : -1 ≤ -(#(M i) : ℝ) / (Fintype.card α : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        linarith
      linarith [Real.exp_le_exp.mpr hge]
  -- Bound each J-term error by ε / 2 ^ r
  have hdiff_le :
      ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℝ) ^ #J *
            (Equiv.Perm.uniformMeasure α).real
              {π : Equiv.Perm α | Disjoint (permMatching π) (J.biUnion M)} -
        ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
          (-1 : ℝ) ^ #J * Real.exp (-(#(J.biUnion M) : ℝ) / (Fintype.card α : ℝ)) ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    have hJ_err (J : Finset (Fin r)) (_ : J ∈ (Finset.univ : Finset (Fin r)).powerset) :
        |(-1 : ℝ) ^ #J *
              (Equiv.Perm.uniformMeasure α).real
                {π : Equiv.Perm α | Disjoint (permMatching π) (J.biUnion M)} -
            (-1 : ℝ) ^ #J * Real.exp (-(#(J.biUnion M) : ℝ) / (Fintype.card α : ℝ))| ≤
          ε / (2 ^ r : ℝ) := by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hJr : #J ≤ r := by
        simpa [Fintype.card_fin] using Finset.card_le_univ J
      have hFJ_card : #(J.biUnion M) ≤ r * Fintype.card α := by
        calc
          #(J.biUnion M) ≤ ∑ j ∈ J, #(M j) := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ J, Fintype.card α := Finset.sum_le_sum fun j _ ↦ (hM j).card_le_left
          _ = #J * Fintype.card α := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ r * Fintype.card α := Nat.mul_le_mul_right _ hJr
      exact hN₀ hN₀_le (J.biUnion M) hFJ_card
        (fun a ↦ (card_filter_fst_biUnion_le J M (fun j _ ↦ hM j) a).trans hJr)
        (fun b ↦ (card_filter_snd_biUnion_le J M (fun j _ ↦ hM j) b).trans hJr)
    calc
      ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
          |(-1 : ℝ) ^ #J *
              (Equiv.Perm.uniformMeasure α).real
                {π : Equiv.Perm α | Disjoint (permMatching π) (J.biUnion M)} -
            (-1 : ℝ) ^ #J * Real.exp (-(#(J.biUnion M) : ℝ) / (Fintype.card α : ℝ))|
        ≤ ∑ _J ∈ (Finset.univ : Finset (Fin r)).powerset, ε / (2 ^ r : ℝ) :=
          Finset.sum_le_sum hJ_err
      _ = ε := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  rw [hie]
  linarith [hexp_sum, hprod_le, hdiff_le]

/-- **Simultaneous disjoint-matching hitting bound on `Fin n`**: for every $r \in \mathbb{N}$ and
$\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for every $n \ge N$ and every family
$M_1, \dots, M_r$ of pairwise edge-disjoint bipartite matchings in $\mathrm{Fin}(n) \times
\mathrm{Fin}(n)$,
$\mathbb{P}(\forall i,\, \Pi \cap M_i \ne \varnothing) \le (1 - e^{-1})^r + \varepsilon$. -/
theorem lemma_hit_random_perm_fin (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
      [MeasurableSingletonClass (Equiv.Perm (Fin n))], n ≥ N →
      ∀ (M : Fin r → Finset (Fin n × Fin n)),
        (∀ i : Fin r, IsBipartiteMatching (M i)) →
        Pairwise (Disjoint on M) →
        (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | ∀ i : Fin r, (permMatching π ∩ M i).Nonempty} ≤
          (1 - Real.exp (-1)) ^ r + ε := by
  obtain ⟨N, hN⟩ := uniformMeasure_real_forall_permMatching_inter_nonempty_le r hε
  refine ⟨N, fun n _ _ hn M hM hdisj ↦ ?_⟩
  exact hN (by simpa [Fintype.card_fin] using hn) M hM hdisj

/-- **Bounded-differences tail inequality on `Perm (Fin n)`**: for every $C \ge 0$ and
$\varepsilon > 0$, there exists $c > 0$ such that for every $n \in \mathbb{N}$ and every
$C$-transposition-Lipschitz observable $f : \mathrm{Perm}(\mathrm{Fin}(n)) \to \mathbb{R}$,
$\mathbb{P}(|f(\pi) - \mathbb{E}[f]| > \varepsilon n) \le 2 \exp(-c n)$. -/
theorem uniformMeasure_real_abs_sub_integral_gt_mul_le_fin {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ c > 0, ∀ (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
      [MeasurableSingletonClass (Equiv.Perm (Fin n))] (f : Equiv.Perm (Fin n) → ℝ),
      Equiv.Perm.IsTranspositionLipschitz C f →
      (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) |
          |f π - ∫ τ, f τ ∂Equiv.Perm.uniformMeasure (Fin n)| > ε * (n : ℝ)} ≤
        2 * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨c, hc, htail⟩ :=
    Equiv.Perm.exists_pos_uniformMeasure_real_abs_sub_integral_gt_mul_card_le hC hε
  refine ⟨c, hc, fun n _ _ f hf ↦ ?_⟩
  simpa [Fintype.card_fin] using htail f hf

end LemmaHitAndConcentration

end LatinSquare

end Papers.arxiv_2610_20008
