module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyue Liu, Taihei Oki, Chao Xu, "Proximity
   Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases", arXiv:2610.32798,
   https://arxiv.org/abs/2610.32798v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.GroupLabeling
public import Papers.arxiv_2610_32798.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Proximity Theorem for Minimum-Cost Group-Labeled Matroid Bases

This module formalizes Section 1 (`Introduction` / `Techniques`) and Section 3 (`Proximity
Theorem`) of Siyue Liu, Taihei Oki, and Chao Xu, *Proximity Theorem and FPT Algorithm for Minimum
Group-labeled Matroid Bases* (`arXiv:2610.32798v1`) under standard Lean axioms.

Given a finite matroid `M : Matroid α`, an additive abelian group `G` (without finiteness or
decidable equality assumptions unless explicitly stated), a group labeling `ℓ : α → G`, and a real
cost function `c : α → ℝ`, we formalize:

## Main declarations

- `baseLabels_eq_baseLabelSet`, `colorClass_eq_colorFiber`, `colorPreimage_eq_biUnion_colorClass`,
  `schrijver_seymour`, `schrijverSeymourConjectureOn_iff_baseLabels`,
  `schrijverSeymourConjectureOn_iff_ediv`, `schrijverSeymourConjectureOn_zmod_prime`: Section 1
  bridges to the Schrijver–Seymour prime-order theorem and general abelian group conjecture.
- `filteredColorClass`, `exists_min_cost_filteredColorClass_eq`, `exists_monotone_cost_enumeration`,
  `prefixBase`, `suffixBase`, `strictSuffixBase`, `contractChain`, `colorClassChain`,
  `filteredChain`, `filteredChainAux`, `labelChain`, `closureLabels`: Section 3.1 cost-filtered
  color classes, monotone enumerations, and contraction-chain definitions.
- `unique_add_rep_contractChain`, `labelChain_step_subset`, `ncard_labelChain_step_ge`,
  `rk_filteredChain_sub_le`, `weighted_counting`, `unweighted_counting`: unique additive
  representation, Kemperman–Scherk step inequality, rank reduction, and counting theorems.
- `circuit_argmax_inter_nonempty`, `indep_colorClass_of_block`, `mem_closure_colorClassChain_iff`,
  `rk_colorClassChain_sub_eq`, `weighted_counting_block`: Section 3.2 block-matroid color
  counting theorem (`r + 1 ≤ |ℓ_{≤ c(B)}(M)|`).
- `proximity`, `proximity_finset`, `unweighted_proximity`, `proximity_target_label`,
  `unweighted_proximity_target_label`: Section 3.3 proximity theorems and target-label corollaries.
- `sharpnessMatroid`, `le_baseDist_of_isAvoidingBase_sharpnessMatroid`,
  `proximity_sharpness_witness`, `proximity_sharpness_three_two`: rank-`r` partition matroid
  witness establishing non-vacuity and exact sharpness `d(A₀, B) = |F| = k` for all `k ≤ r`.

## Source correspondence

In `main.tex` (`\label{sec:introduction}` lines 224–319 and
`\label{sec:proximity}` lines 548–781):

- Theorem 1 (`\label{thm:proximity}`, lines 230–232, 756–780) and corollaries (lines 202, 234,
  274): `proximity`, `proximity_finset`, `unweighted_proximity`, `proximity_target_label`,
  `unweighted_proximity_target_label`.
- Sharpness construction on rank-`r` partition matroids over `ℤ` (line 234): `sharpnessBlocks`,
  `pairwiseDisjoint_sharpnessBlocks`, `sharpnessMatroid`, `instFiniteSharpnessMatroid`,
  `sharpnessBaseFalse`, `sharpnessBaseTrue`, `sharpnessBaseThreshold`, `sharpnessLabel`,
  `sharpnessForbidden`, `sharpnessMatroid_isBase_iff`, `sharpnessMatroid_rank`,
  `setSum_sharpnessLabel_eq_baseDist`, `isMinCostBase_sharpnessBaseFalse`,
  `isAvoidingBase_sharpnessBaseTrue`, `isMinCostAvoidingBase_sharpnessBaseThreshold`,
  `ncard_sharpnessForbidden`, `le_baseDist_of_isAvoidingBase_sharpnessMatroid`,
  `baseDist_sharpnessBaseThreshold_eq`, `proximity_sharpness_witness`,
  `proximity_sharpness_three_two`.
- Theorem 2 (`\label{thm:schrijvver_Seymour}`, lines 257–259) and Conjecture 3
  (`\label{conj:schrijver_seymour}`, lines 271–273): `baseLabels_eq_baseLabelSet`,
  `colorClass_eq_colorFiber`, `colorPreimage_eq_biUnion_colorClass`, `schrijver_seymour`,
  `schrijverSeymourConjectureOn_iff_baseLabels`, `schrijverSeymourConjectureOn_iff_ediv`,
  `schrijverSeymourConjectureOn_zmod_prime`.
- Theorem 4 (`\label{thm:weighted-counting}`, lines 307–310, 601–645), Section 3.1
  (`\label{sec:coloful-bases}`, lines 559–571), Lemma 9 (`\label{lemma:unique}`, lines 576–592),
  `\eqref{eq:S-H}` (line 616), `\eqref{eq:rank-reduction}` (line 624), and Corollary 10
  (`\label{cor:unweighted-counting}`, lines 647–649): `filteredColorClass`, `prefixBase`,
  `suffixBase`, `strictSuffixBase`, `contractChain`, `colorClassChain`, `filteredChain`,
  `filteredChainAux`, `labelChain`, `closureLabels` (with `_def`/membership APIs),
  `exists_min_cost_filteredColorClass_eq`, `exists_monotone_cost_enumeration`, `labelChain_zero`,
  `labelChain_last`, `closureLabels_subset_labelImage`, `closureLabels_finite`,
  `unique_add_rep_contractChain`, `labelChain_step_subset`, `ncard_labelChain_step_ge`,
  `ncard_boundedCostBaseLabels_ge_sum_closureLabels`, `rk_filteredChain_sub_le`,
  `weighted_counting`, `unweighted_counting`.
- Lemmas 11–13 (`\label{lemma:circuit-max-cost}`, lines 667–706), `\eqref{eq:rank-diff}` (line
  720), and Theorem 14
  (`\label{thm:weighted-counting-block}`, lines 713–751): `circuit_argmax_inter_nonempty`,
  `indep_colorClass_of_block`, `mem_closure_colorClassChain_iff`, `rk_colorClassChain_sub_eq`,
  `weighted_counting_block` (`Disjoint A B` enters only via `|M.E| = |A| + |B| = 2r`).

## Formalization Notes

None in Section 1 or Section 3. Defining `filteredColorClass` via `∀ b ∈ B, c e ≤ c b` agrees
with `c e ≤ min_{b ∈ B} c b` for nonempty `B` (`exists_min_cost_filteredColorClass_eq`) and avoids
`ℝ`-infimum totalization when `B = ∅`. In Corollary 10, `"the
ℓ(B)-base"` means the unique `ℓ(B)`-base (`IsUniqueLabelBase M ℓ B`), and the unused parameter `c`
does not appear in the conclusion.
-/

@[expose] public section

open Set Function Matroid
open scoped Pointwise

namespace Papers.arxiv_2610_32798

/-! ### 1. Schrijver–Seymour Theorem and Conjecture Bridges -/

/-- Agreement between the paper-level base-label set `baseLabels M ℓ` and `M.baseLabelSet ℓ`. -/
theorem baseLabels_eq_baseLabelSet {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) :
    baseLabels M ℓ = M.baseLabelSet ℓ := by
  ext g; rw [mem_baseLabels_iff, Matroid.mem_baseLabelSet_iff]; simp only [setSum_def]

/-- Agreement between the paper-level color class `colorClass M ℓ g` and `M.colorFiber ℓ g`. -/
theorem colorClass_eq_colorFiber {α G : Type*} (M : Matroid α) (ℓ : α → G) (g : G) :
    colorClass M ℓ g = M.colorFiber ℓ g := by
  ext e; rw [mem_colorClass_iff, Matroid.mem_colorFiber_iff]

/-- Every color preimage `M.colorPreimage ℓ S` decomposes as the union of `colorClass M ℓ g` over
`g ∈ S`. -/
theorem colorPreimage_eq_biUnion_colorClass {α G : Type*} (M : Matroid α) (ℓ : α → G)
    (S : Set G) : M.colorPreimage ℓ S = ⋃ g ∈ S, colorClass M ℓ g := by
  ext e; simp only [Matroid.mem_colorPreimage_iff, mem_iUnion, mem_colorClass_iff]
  exact ⟨fun ⟨he, hS⟩ ↦ ⟨ℓ e, hS, he, rfl⟩, fun ⟨_, hS, he, hℓ⟩ ↦ ⟨he, hℓ.symm ▸ hS⟩⟩

/-- **Schrijver–Seymour Theorem for Prime Cyclic Groups**: for any finite matroid `M`, prime `p`,
and group labeling `ℓ : α → ZMod p`, the number of distinct base labels in `baseLabels M ℓ` is at
least `min(p, ∑_{g ∈ ZMod p} r(E_g) - r(E) + 1)`. -/
theorem schrijver_seymour {α : Type*} (M : Matroid α) [M.Finite] {p : ℕ} [Fact p.Prime]
    (ℓ : α → ZMod p) :
    min (p : ℤ) ((∑ g : ZMod p, (M.rk (colorClass M ℓ g) : ℤ)) - (M.rk M.E : ℤ) + 1) ≤
      ((baseLabels M ℓ).ncard : ℤ) := by
  have hsum : (∑ g : ZMod p, (M.rk (colorClass M ℓ g) : ℤ)) =
      ∑ g : ZMod p, (M.rk (M.colorFiber ℓ g) : ℤ) :=
    Finset.sum_congr rfl fun g _ ↦ by rw [colorClass_eq_colorFiber]
  rw [hsum, baseLabels_eq_baseLabelSet]; exact M.schrijver_seymour_zmod_prime ℓ

/-- Equivalence between `M.SchrijverSeymourConjectureOn ℓ` and the stabilizer-quotient lower bound
expressed directly in terms of `baseLabels M ℓ` and coset color classes. -/
theorem schrijverSeymourConjectureOn_iff_baseLabels {α G : Type*} [AddCommGroup G]
    (M : Matroid α) (ℓ : α → G) :
    M.SchrijverSeymourConjectureOn ℓ ↔
      let H := Matroid.setAddStabilizer (baseLabels M ℓ)
      (Nat.card H : ℤ) *
        min ((∑ᶠ Q : G ⧸ H,
            (M.rk (⋃ g ∈ {x : G | (x : G ⧸ H) = Q}, colorClass M ℓ g) : ℤ)) -
          (M.rk M.E : ℤ) + 1)
          (Nat.card (G ⧸ H) : ℤ) ≤
        ((baseLabels M ℓ).ncard : ℤ) := by
  rw [Matroid.schrijverSeymourConjectureOn_iff, ← baseLabels_eq_baseLabelSet]
  simp_rw [← colorPreimage_eq_biUnion_colorClass]

/-- Equivalence between `M.SchrijverSeymourConjectureOn ℓ` on a finite abelian group `G` and the
coset-rank formulation with quotient cardinality `(Nat.card G : ℤ) / (Nat.card H : ℤ)`. -/
theorem schrijverSeymourConjectureOn_iff_ediv {α G : Type*} [AddCommGroup G] [Finite G]
    (M : Matroid α) (ℓ : α → G) :
    M.SchrijverSeymourConjectureOn ℓ ↔
      let H := Matroid.setAddStabilizer (baseLabels M ℓ)
      (Nat.card H : ℤ) *
        min ((∑ᶠ Q : G ⧸ H,
            (M.rk (⋃ g ∈ {x : G | (x : G ⧸ H) = Q}, colorClass M ℓ g) : ℤ)) -
          (M.rk M.E : ℤ) + 1)
          ((Nat.card G : ℤ) / (Nat.card H : ℤ)) ≤
        ((baseLabels M ℓ).ncard : ℤ) := by
  rw [schrijverSeymourConjectureOn_iff_baseLabels]; dsimp only
  rw [Matroid.natCard_quotient_eq_ediv]

/-- Over a prime cyclic group `ZMod p`, `M.SchrijverSeymourConjectureOn ℓ` holds unconditionally
for every finite matroid `M`. -/
theorem schrijverSeymourConjectureOn_zmod_prime {α : Type*} (M : Matroid α) [M.Finite] {p : ℕ}
    [Fact p.Prime] (ℓ : α → ZMod p) : M.SchrijverSeymourConjectureOn ℓ :=
  Matroid.schrijverSeymourConjectureOn_zmod_prime M ℓ

/-! ### 2. Counting Colors in General Matroids -/

/-- Cost-filtered color class `R_h = {e ∈ M.E | ℓ e = h ∧ ∀ b ∈ B, c e ≤ c b}` consisting of
ground-set elements of label `h` whose cost does not exceed that of any element in `B`. -/
def filteredColorClass {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    (B : Set α) (h : G) : Set α := {e ∈ M.E | ℓ e = h ∧ ∀ b ∈ B, c e ≤ c b}

/-- Unfolded definition of `filteredColorClass`. -/
theorem filteredColorClass_def {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    (B : Set α) (h : G) :
    filteredColorClass M ℓ c B h = {e ∈ M.E | ℓ e = h ∧ ∀ b ∈ B, c e ≤ c b} := rfl

/-- Membership characterization for `filteredColorClass M ℓ c B h`. -/
@[simp, grind =]
theorem mem_filteredColorClass_iff {α G : Type*} {M : Matroid α} {ℓ : α → G} {c : α → ℝ}
    {B : Set α} {h : G} {e : α} :
    e ∈ filteredColorClass M ℓ c B h ↔ e ∈ M.E ∧ ℓ e = h ∧ ∀ b ∈ B, c e ≤ c b := Iff.rfl

/-- Every cost-filtered color class `filteredColorClass M ℓ c B h` is contained in
`colorClass M ℓ h`. -/
theorem filteredColorClass_subset_colorClass {α G : Type*} (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (B : Set α) (h : G) : filteredColorClass M ℓ c B h ⊆ colorClass M ℓ h :=
  fun _ he ↦ mem_colorClass_iff.mpr ⟨he.1, he.2.1⟩

/-- Every cost-filtered color class is contained in `M.E`. -/
theorem filteredColorClass_subset_ground {α G : Type*} (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (B : Set α) (h : G) : filteredColorClass M ℓ c B h ⊆ M.E :=
  (filteredColorClass_subset_colorClass M ℓ c B h).trans (colorClass_subset_ground M ℓ h)

/-- Filtering by the empty set imposes no cost bound, recovering `colorClass M ℓ h`. -/
@[simp] theorem filteredColorClass_empty {α G : Type*} (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (h : G) : filteredColorClass M ℓ c ∅ h = colorClass M ℓ h := by ext e; simp

/-- When `B` is finite and nonempty, there exists a minimum-cost element `b₀ ∈ B` such that
`filteredColorClass M ℓ c B h = {e ∈ M.E | ℓ e = h ∧ c e ≤ c b₀}` for every `h : G`. -/
theorem exists_min_cost_filteredColorClass_eq {α G : Type*} (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) {B : Set α} (hBfin : B.Finite) (hBne : B.Nonempty) :
    ∃ b₀ ∈ B, (∀ b ∈ B, c b₀ ≤ c b) ∧
      ∀ h : G, filteredColorClass M ℓ c B h = {e ∈ M.E | ℓ e = h ∧ c e ≤ c b₀} := by
  classical
  obtain ⟨b₀, hb₀s, hmin⟩ :=
    Finset.exists_min_image hBfin.toFinset c (hBfin.toFinset_nonempty.mpr hBne)
  have hb₀ : b₀ ∈ B := hBfin.mem_toFinset.mp hb₀s
  have hmin' : ∀ b ∈ B, c b₀ ≤ c b := fun b hb ↦ hmin b (hBfin.mem_toFinset.mpr hb)
  refine ⟨b₀, hb₀, hmin', fun h ↦ Set.ext fun e ↦ ?_⟩
  simp only [mem_filteredColorClass_iff, mem_ofPred_eq]
  exact ⟨fun ⟨heE, heℓ, hall⟩ ↦ ⟨heE, heℓ, hall b₀ hb₀⟩,
    fun ⟨heE, heℓ, hle⟩ ↦ ⟨heE, heℓ, fun b hb ↦ hle.trans (hmin' b hb)⟩⟩

/-- Every finite set `B : Set α` of cardinality `r` admits an injective enumeration `b : Fin r ↪ α`
with `Set.range b = B` and nondecreasing cost `Monotone (c ∘ b)`. -/
theorem exists_monotone_cost_enumeration {α : Type*} (c : α → ℝ) {B : Set α} {r : ℕ}
    (hB : B.Finite) (hr : B.ncard = r) :
    ∃ b : Fin r ↪ α, Set.range b = B ∧ Monotone (c ∘ b) := by
  classical
  let _ : Fintype B := hB.fintype
  have hcard : Fintype.card B = r := by
    have hc : B.ncard = Fintype.card B := (ncard_eq_toFinset_card B hB).trans (by simp)
    omega
  let e₀ : Fin r ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin r → ℝ := fun k ↦ c (e₀ k).1
  let σ : Equiv.Perm (Fin r) := Tuple.sort f
  let e : Fin r ≃ B := σ.trans e₀
  refine ⟨e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩, ?_, Tuple.monotone_sort f⟩
  ext x; simp only [mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- Prefix subset `B_{<i} = b '' {k : Fin r | k.val < i.val}` of an enumeration `b : Fin r ↪ α` for
`i : Fin (r + 1)`. -/
def prefixBase {α : Type*} {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) : Set α :=
  b '' {k : Fin r | k.val < i.val}

/-- Unfolded definition of `prefixBase`. -/
theorem prefixBase_def {α : Type*} {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    prefixBase b i = b '' {k : Fin r | k.val < i.val} := rfl

/-- Membership characterization for `prefixBase b i`. -/
@[simp, grind =]
theorem mem_prefixBase_iff {α : Type*} {r : ℕ} {b : Fin r ↪ α} {i : Fin (r + 1)} {x : α} :
    x ∈ prefixBase b i ↔ ∃ k : Fin r, k.val < i.val ∧ b k = x := by simp [prefixBase_def]

/-- Suffix subset `B_{≥i} = Set.range b \ prefixBase b i` of an enumeration `b : Fin r ↪ α` for
`i : Fin (r + 1)`. -/
def suffixBase {α : Type*} {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) : Set α :=
  Set.range b \ prefixBase b i

/-- Unfolded definition of `suffixBase`. -/
theorem suffixBase_def {α : Type*} {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    suffixBase b i = Set.range b \ prefixBase b i := rfl

/-- Membership characterization for `suffixBase b i`. -/
@[simp, grind =]
theorem mem_suffixBase_iff {α : Type*} {r : ℕ} {b : Fin r ↪ α} {i : Fin (r + 1)} {x : α} :
    x ∈ suffixBase b i ↔ ∃ k : Fin r, i.val ≤ k.val ∧ b k = x := by
  simp only [suffixBase_def, mem_sdiff, mem_range, mem_prefixBase_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, hnot⟩
    exact ⟨k, Nat.le_of_not_lt fun hlt ↦ hnot ⟨k, hlt, rfl⟩, rfl⟩
  · rintro ⟨k, hle, rfl⟩
    refine ⟨⟨k, rfl⟩, fun ⟨m, hlt, hbm⟩ ↦ ?_⟩
    have hmk : m = k := b.injective hbm; omega

/-- Strict suffix subset `B_{>j} = suffixBase b j.castSucc \ {b j}` for `j : Fin r`. -/
def strictSuffixBase {α : Type*} {r : ℕ} (b : Fin r ↪ α) (j : Fin r) : Set α :=
  suffixBase b j.castSucc \ {b j}

/-- Unfolded definition of `strictSuffixBase`. -/
theorem strictSuffixBase_def {α : Type*} {r : ℕ} (b : Fin r ↪ α) (j : Fin r) :
    strictSuffixBase b j = suffixBase b j.castSucc \ {b j} := rfl

/-- Membership characterization for `strictSuffixBase b j`. -/
@[simp, grind =]
theorem mem_strictSuffixBase_iff {α : Type*} {r : ℕ} {b : Fin r ↪ α} {j : Fin r} {x : α} :
    x ∈ strictSuffixBase b j ↔ ∃ k : Fin r, j.val < k.val ∧ b k = x := by
  simp only [strictSuffixBase_def, mem_sdiff, mem_suffixBase_iff, Fin.val_castSucc,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, hle, rfl⟩, hne⟩
    exact ⟨k, Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne (fun h ↦ hne (congr_arg b h))).symm, rfl⟩
  · rintro ⟨k, hlt, rfl⟩
    refine ⟨⟨k, hlt.le, rfl⟩, fun hbk ↦ ?_⟩
    have hkj : k = j := b.injective hbk; omega

private theorem prefixBase_zero {α : Type*} {r : ℕ} (b : Fin r ↪ α) : prefixBase b 0 = ∅ := by
  ext x; simp

private theorem prefixBase_last {α : Type*} {r : ℕ} (b : Fin r ↪ α) :
    prefixBase b (Fin.last r) = Set.range b := by
  ext x; simp only [mem_prefixBase_iff, Fin.val_last, mem_range]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, k.isLt, hk⟩⟩

private theorem prefixBase_succ {α : Type*} {r : ℕ} (b : Fin r ↪ α) (j : Fin r) :
    prefixBase b j.succ = insert (b j) (prefixBase b j.castSucc) := by
  ext x; simp only [mem_prefixBase_iff, Fin.val_succ, mem_insert_iff, Fin.val_castSucc]
  refine ⟨fun ⟨k, hlt, hk⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim
    (fun h ↦ Or.inr ⟨k, h, hk⟩) (fun h ↦ Or.inl (hk ▸ congr_arg b (Fin.ext h))), ?_⟩
  rintro (rfl | ⟨k, hlt, hk⟩)
  · exact ⟨j, Nat.lt_succ_self _, rfl⟩
  · exact ⟨k, Nat.lt_succ_of_lt hlt, hk⟩

private theorem notMem_prefixBase_castSucc {α : Type*} {r : ℕ} (b : Fin r ↪ α) (j : Fin r) :
    b j ∉ prefixBase b j.castSucc := fun ⟨_, hlt, hbk⟩ ↦
  (Fin.val_castSucc j ▸ hlt).ne (congr_arg Fin.val (b.injective hbk))

private theorem suffixBase_zero {α : Type*} {r : ℕ} (b : Fin r ↪ α) :
    suffixBase b 0 = Set.range b := by rw [suffixBase_def, prefixBase_zero, sdiff_empty]

private theorem suffixBase_last {α : Type*} {r : ℕ} (b : Fin r ↪ α) :
    suffixBase b (Fin.last r) = ∅ := by rw [suffixBase_def, prefixBase_last, sdiff_self]

private theorem strictSuffixBase_eq_suffixBase_succ {α : Type*} {r : ℕ} (b : Fin r ↪ α)
    (j : Fin r) : strictSuffixBase b j = suffixBase b j.succ := by
  ext x; simp only [mem_strictSuffixBase_iff, mem_suffixBase_iff, Fin.val_succ]
  exact ⟨fun ⟨k, hlt, hk⟩ ↦ ⟨k, Nat.succ_le_of_lt hlt, hk⟩,
    fun ⟨k, hle, hk⟩ ↦ ⟨k, Nat.lt_of_succ_le hle, hk⟩⟩

private theorem notMem_strictSuffixBase {α : Type*} {r : ℕ} (b : Fin r ↪ α) (j : Fin r) :
    b j ∉ strictSuffixBase b j := fun h ↦ h.2 rfl

private theorem suffixBase_castSucc_eq_insert {α : Type*} {r : ℕ} (b : Fin r ↪ α) (j : Fin r) :
    suffixBase b j.castSucc = insert (b j) (strictSuffixBase b j) := by
  rw [strictSuffixBase_def, insert_sdiff_singleton,
    insert_eq_of_mem (mem_suffixBase_iff.mpr ⟨j, le_rfl, rfl⟩)]

private theorem prefixBase_finite {α : Type*} {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    (prefixBase b i).Finite := (Set.toFinite _).image b

private theorem suffixBase_finite {α : Type*} {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    (suffixBase b i).Finite := (Set.finite_range b).sdiff

private theorem prefixBase_subset_range {α : Type*} {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    prefixBase b i ⊆ Set.range b := image_subset_range b _

/-- Contracted matroid `M_i = M ／ prefixBase b i` at step `i : Fin (r + 1)`. -/
def contractChain {α : Type*} (M : Matroid α) {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    Matroid α := M ／ prefixBase b i

/-- Unfolded definition of `contractChain`. -/
theorem contractChain_def {α : Type*} (M : Matroid α) {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    contractChain M b i = M ／ prefixBase b i := rfl

private theorem contractChain_rankFinite {α : Type*} {M : Matroid α} [RankFinite M] {r : ℕ}
    (b : Fin r ↪ α) (i : Fin (r + 1)) : (contractChain M b i).RankFinite := by
  rw [contractChain_def]; infer_instance

private theorem contractChain_finite {α : Type*} {M : Matroid α} [M.Finite] {r : ℕ}
    (b : Fin r ↪ α) (i : Fin (r + 1)) : (contractChain M b i).Finite :=
  ⟨M.set_finite _ (M.contract_ground_subset_ground _)⟩

/-- Residual color class `E_h^i = colorClass M ℓ h \ prefixBase b i` at step `i : Fin (r + 1)`. -/
def colorClassChain {α G : Type*} (M : Matroid α) (ℓ : α → G) {r : ℕ} (b : Fin r ↪ α)
    (i : Fin (r + 1)) (h : G) : Set α := colorClass M ℓ h \ prefixBase b i

/-- Unfolded definition of `colorClassChain`. -/
theorem colorClassChain_def {α G : Type*} (M : Matroid α) (ℓ : α → G) {r : ℕ} (b : Fin r ↪ α)
    (i : Fin (r + 1)) (h : G) :
    colorClassChain M ℓ b i h = colorClass M ℓ h \ prefixBase b i := rfl

/-- Membership characterization for `colorClassChain M ℓ b i h`. -/
@[simp, grind =]
theorem mem_colorClassChain_iff {α G : Type*} {M : Matroid α} {ℓ : α → G} {r : ℕ}
    {b : Fin r ↪ α} {i : Fin (r + 1)} {h : G} {e : α} :
    e ∈ colorClassChain M ℓ b i h ↔ e ∈ colorClass M ℓ h ∧ e ∉ prefixBase b i := Iff.rfl

/-- Cost-filtered residual color class `R_h^j = {e ∈ colorClassChain M ℓ b j.castSucc h |
c e ≤ c (b j)}` at step `j : Fin r`. -/
def filteredChain {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ) {r : ℕ}
    (b : Fin r ↪ α) (j : Fin r) (h : G) : Set α :=
  {e ∈ colorClassChain M ℓ b j.castSucc h | c e ≤ c (b j)}

/-- Unfolded definition of `filteredChain`. -/
theorem filteredChain_def {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ) {r : ℕ}
    (b : Fin r ↪ α) (j : Fin r) (h : G) :
    filteredChain M ℓ c b j h = {e ∈ colorClassChain M ℓ b j.castSucc h | c e ≤ c (b j)} := rfl

/-- Membership characterization for `filteredChain M ℓ c b j h`. -/
@[simp, grind =]
theorem mem_filteredChain_iff {α G : Type*} {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {r : ℕ}
    {b : Fin r ↪ α} {j : Fin r} {h : G} {e : α} :
    e ∈ filteredChain M ℓ c b j h ↔
      e ∈ colorClassChain M ℓ b j.castSucc h ∧ c e ≤ c (b j) := Iff.rfl

/-- Extended cost-filtered chain on `Fin (r + 1)` agreeing with `filteredChain M ℓ c b j h` at
`j.castSucc` and setting the terminal slice at `Fin.last r` to
`colorClassChain M ℓ b (Fin.last r) h`. -/
def filteredChainAux {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ) {r : ℕ}
    (b : Fin r ↪ α) (i : Fin (r + 1)) (h : G) : Set α :=
  Fin.lastCases (colorClassChain M ℓ b (Fin.last r) h) (fun j ↦ filteredChain M ℓ c b j h) i

/-- Unfolded definition of `filteredChainAux`. -/
theorem filteredChainAux_def {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ) {r : ℕ}
    (b : Fin r ↪ α) (i : Fin (r + 1)) (h : G) :
    filteredChainAux M ℓ c b i h =
      Fin.lastCases (colorClassChain M ℓ b (Fin.last r) h)
        (fun j ↦ filteredChain M ℓ c b j h) i := rfl

/-- At `j.castSucc`, `filteredChainAux` evaluates to `filteredChain M ℓ c b j h`. -/
@[simp] theorem filteredChainAux_castSucc {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    {r : ℕ} (b : Fin r ↪ α) (j : Fin r) (h : G) :
    filteredChainAux M ℓ c b j.castSucc h = filteredChain M ℓ c b j h := by
  simp [filteredChainAux_def]

/-- At `Fin.last r`, `filteredChainAux` evaluates to `colorClassChain M ℓ b (Fin.last r) h`. -/
@[simp] theorem filteredChainAux_last {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    {r : ℕ} (b : Fin r ↪ α) (h : G) :
    filteredChainAux M ℓ c b (Fin.last r) h = colorClassChain M ℓ b (Fin.last r) h := by
  simp [filteredChainAux_def]

/-- At index `0`, `filteredChainAux` coincides with `filteredColorClass M ℓ c B h` for any
cost-sorted enumeration `b : Fin r ↪ α` of `B`. -/
theorem filteredChainAux_zero {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    {B : Set α} {r : ℕ} (b : Fin r ↪ α) (hb : Set.range b = B) (hmono : Monotone (c ∘ b))
    (h : G) : filteredChainAux M ℓ c b 0 h = filteredColorClass M ℓ c B h := by
  cases r with
  | zero =>
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, filteredChainAux_last, colorClassChain_def,
      prefixBase_last, hb, show B = ∅ from hb ▸ Set.range_eq_empty b, sdiff_empty,
      filteredColorClass_empty]
  | succ n =>
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, filteredChainAux_castSucc]
    ext e
    simp only [mem_filteredChain_iff, mem_colorClassChain_iff, mem_colorClass_iff,
      Fin.castSucc_zero, prefixBase_zero, mem_empty_iff_false, not_false_eq_true, and_true,
      mem_filteredColorClass_iff, ← hb, mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun ⟨⟨heE, heℓ⟩, hle⟩ ↦ ⟨heE, heℓ, fun k ↦ hle.trans (hmono (Fin.zero_le k))⟩,
      fun ⟨heE, heℓ, hall⟩ ↦ ⟨⟨heE, heℓ⟩, hall 0⟩⟩

/-- Attainable bounded-cost base-label set `S_i = ℓ_{≤ c(B_{≥i})}(M_i)` along the contraction
chain. -/
noncomputable def labelChain {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) : Set G :=
  boundedCostBaseLabels (contractChain M b i) ℓ c (setSum c (suffixBase b i))

/-- Unfolded definition of `labelChain`. -/
theorem labelChain_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    {r : ℕ} (b : Fin r ↪ α) (i : Fin (r + 1)) :
    labelChain M ℓ c b i =
      boundedCostBaseLabels (contractChain M b i) ℓ c (setSum c (suffixBase b i)) := rfl

/-- At `i = 0`, `labelChain M ℓ c b 0` equals `boundedCostBaseLabels M ℓ c (setSum c B)` whenever
`Set.range b = B`. -/
theorem labelChain_zero {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    {B : Set α} {r : ℕ} (b : Fin r ↪ α) (hb : Set.range b = B) :
    labelChain M ℓ c b 0 = boundedCostBaseLabels M ℓ c (setSum c B) := by
  rw [labelChain_def, contractChain_def, prefixBase_zero, contract_empty, suffixBase_zero, hb]

private theorem contractChain_isBase_suffixBase {α : Type*} {M : Matroid α} {B : Set α} {r : ℕ}
    (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) (i : Fin (r + 1)) :
    (contractChain M b i).IsBase (suffixBase b i) := by
  have hpref := hB.indep.subset ((prefixBase_subset_range b i).trans_eq hb)
  rw [contractChain_def, hpref.contract_isBase_iff, suffixBase_def, hb,
    sdiff_union_of_subset ((prefixBase_subset_range b i).trans_eq hb)]
  exact ⟨hB, disjoint_sdiff_left⟩

private theorem contractChain_last_isBase_iff {α : Type*} {M : Matroid α} {B : Set α} {r : ℕ}
    (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) {A : Set α} :
    (contractChain M b (Fin.last r)).IsBase A ↔ A = ∅ := by
  rw [contractChain_def, prefixBase_last, hb, hB.indep.contract_isBase_iff]
  refine ⟨fun ⟨hAB, hdj⟩ ↦ (disjoint_of_subset_right
      (subset_union_left.trans_eq (hB.eq_of_subset_isBase hAB subset_union_right).symm)
      hdj).eq_bot_of_self, fun hA ↦ ⟨by rw [hA, empty_union]; exact hB, by simp [hA]⟩⟩

/-- At `Fin.last r`, `labelChain M ℓ c b (Fin.last r)` equals `{0}` for any base `B` with
`Set.range b = B`. -/
theorem labelChain_last {α G : Type*} [AddCommMonoid G] {M : Matroid α} (ℓ : α → G) (c : α → ℝ)
    {B : Set α} {r : ℕ} (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) :
    labelChain M ℓ c b (Fin.last r) = {0} := by
  ext g; rw [labelChain_def, suffixBase_last, setSum_empty, mem_boundedCostBaseLabels_iff,
    mem_singleton_iff]
  simp only [contractChain_last_isBase_iff hB b hb, exists_eq_left, setSum_empty, le_refl,
    true_and, eq_comm]

/-- Closure-label set `H_j = {h : G | b j ∈ (contractChain M b j.castSucc).closure
(filteredChain M ℓ c b j h)}` at step `j : Fin r`. -/
def closureLabels {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ) {r : ℕ}
    (b : Fin r ↪ α) (j : Fin r) : Set G :=
  {h : G | b j ∈ (contractChain M b j.castSucc).closure (filteredChain M ℓ c b j h)}

/-- Unfolded definition of `closureLabels`. -/
theorem closureLabels_def {α G : Type*} (M : Matroid α) (ℓ : α → G) (c : α → ℝ) {r : ℕ}
    (b : Fin r ↪ α) (j : Fin r) :
    closureLabels M ℓ c b j =
      {h : G | b j ∈ (contractChain M b j.castSucc).closure (filteredChain M ℓ c b j h)} := rfl

/-- Membership characterization for `closureLabels M ℓ c b j`. -/
@[simp, grind =]
theorem mem_closureLabels_iff {α G : Type*} {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {r : ℕ}
    {b : Fin r ↪ α} {j : Fin r} {h : G} :
    h ∈ closureLabels M ℓ c b j ↔
      b j ∈ (contractChain M b j.castSucc).closure (filteredChain M ℓ c b j h) := Iff.rfl

private theorem contractChain_succ_eq {α : Type*} (M : Matroid α) {r : ℕ} (b : Fin r ↪ α)
    (j : Fin r) : contractChain M b j.succ = (contractChain M b j.castSucc) ／ {b j} := by
  rw [contractChain_def, contractChain_def, prefixBase_succ, ← singleton_union, union_comm,
    contract_contract]

private theorem contractChain_indep_singleton {α : Type*} {M : Matroid α} {B : Set α} {r : ℕ}
    (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) (j : Fin r) :
    (contractChain M b j.castSucc).Indep {b j} := by
  have hpref := hB.indep.subset ((prefixBase_subset_range b j.castSucc).trans_eq hb)
  rw [contractChain_def, hpref.contract_indep_iff, singleton_union, ← prefixBase_succ]
  exact ⟨disjoint_singleton_left.mpr (notMem_prefixBase_castSucc b j),
    hB.indep.subset ((prefixBase_subset_range b j.succ).trans_eq hb)⟩

private theorem mem_closureLabels_self {α G : Type*} {M : Matroid α} (ℓ : α → G) (c : α → ℝ)
    {B : Set α} {r : ℕ} (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) (j : Fin r) :
    ℓ (b j) ∈ closureLabels M ℓ c b j := by
  have hbjE : b j ∈ M.E := hB.subset_ground (hb ▸ mem_range_self j)
  exact (contractChain M b j.castSucc).mem_closure_of_mem'
    (mem_filteredChain_iff.mpr ⟨⟨mem_colorClass_iff.mpr ⟨hbjE, rfl⟩,
      notMem_prefixBase_castSucc b j⟩, le_rfl⟩) ⟨hbjE, notMem_prefixBase_castSucc b j⟩

/-- Every label in `closureLabels M ℓ c b j` occurs as the label of some ground-set element of `M`
(even when `G` is infinite), because `b j` is a nonloop in `contractChain M b j.castSucc` and hence
cannot lie in the closure of the empty set. -/
theorem closureLabels_subset_labelImage {α G : Type*} {M : Matroid α} (ℓ : α → G) (c : α → ℝ)
    {B : Set α} {r : ℕ} (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) (j : Fin r) :
    closureLabels M ℓ c b j ⊆ labelImage ℓ M.E := by
  intro h hh; rw [mem_closureLabels_iff] at hh
  have hind := contractChain_indep_singleton hB b hb j
  have hne : (filteredChain M ℓ c b j h).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp] at hh
    exact hind.not_dep ((contractChain M b j.castSucc).singleton_dep.mpr hh)
  obtain ⟨e, ⟨⟨heC, _⟩, _⟩⟩ := hne
  exact mem_labelImage_iff.mpr ⟨e, (mem_colorClass_iff.mp heC).1, (mem_colorClass_iff.mp heC).2⟩

/-- On a finite matroid `M`, `closureLabels M ℓ c b j` is finite for any (possibly infinite)
label type `G`. -/
theorem closureLabels_finite {α G : Type*} {M : Matroid α} [M.Finite] (ℓ : α → G) (c : α → ℝ)
    {B : Set α} {r : ℕ} (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) (j : Fin r) :
    (closureLabels M ℓ c b j).Finite :=
  (labelImage_finite ℓ M.ground_finite).subset (closureLabels_subset_labelImage ℓ c hB b hb j)

private theorem exists_contractChain_base_insert {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} [RankFinite M] (ℓ : α → G) (c : α → ℝ) {B : Set α} {r : ℕ}
    (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) (j : Fin r)
    {s h : G} (hs : s ∈ labelChain M ℓ c b j.succ) (hh : h ∈ closureLabels M ℓ c b j) :
    ∃ A e, (contractChain M b j.succ).IsBase A ∧ b j ∉ A ∧
      setSum c A ≤ setSum c (strictSuffixBase b j) ∧ setSum ℓ A = s ∧
      e ∈ filteredChain M ℓ c b j h ∧ e ∉ A ∧
      (contractChain M b j.castSucc).IsBase (insert e A) ∧
      setSum ℓ (insert e A) = s + h ∧
      setSum c (insert e A) ≤ setSum c (suffixBase b j.castSucc) := by
  let Mj := contractChain M b j.castSucc
  have hMj_rf : Mj.RankFinite := contractChain_rankFinite b j.castSucc
  obtain ⟨A, hA_succ, hcA, hℓA⟩ := mem_boundedCostBaseLabels_iff.mp hs
  rw [← strictSuffixBase_eq_suffixBase_succ] at hcA
  have hbj_ind : Mj.Indep {b j} := contractChain_indep_singleton hB b hb j
  have hbj_E : b j ∈ Mj.E := hbj_ind.subset_ground (mem_singleton _)
  have hA_succ' : (Mj ／ {b j}).IsBase A := by rwa [← contractChain_succ_eq]
  obtain ⟨hAb_union, hdj_bj⟩ := hbj_ind.contract_isBase_iff.mp hA_succ'
  have hbj_notA : b j ∉ A := disjoint_singleton_right.mp hdj_bj
  have hAb : Mj.IsBase (insert (b j) A) := by simpa [union_singleton] using hAb_union
  have hA_fin : A.Finite := hAb.finite.subset (subset_insert _ _)
  have hnot_sub : ¬ filteredChain M ℓ c b j h ⊆ Mj.closure A := fun hsub ↦
    ((hAb.indep.subset (subset_insert (b j) A)).notMem_closure_iff_of_notMem hbj_notA hbj_E).mpr
      hAb.indep ((Mj.closure_subset_closure_of_subset_closure hsub) hh)
  obtain ⟨e, heR, he_ncl⟩ := not_subset.mp hnot_sub
  obtain ⟨⟨heC, he_not_pref⟩, hce⟩ := mem_filteredChain_iff.mp heR
  obtain ⟨heE, heℓ⟩ := mem_colorClass_iff.mp heC
  have heMj : e ∈ Mj.E := ⟨heE, he_not_pref⟩
  have he_notA : e ∉ A := fun heA ↦ he_ncl (Mj.mem_closure_of_mem' heA heMj)
  have hins_sdiff : insert (b j) A \ {b j} = A := by
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxb⟩ ↦ hx.resolve_left hxb, fun hx ↦ ⟨Or.inr hx, fun hxb ↦ hbj_notA (hxb ▸ hx)⟩⟩
  have he_base : Mj.IsBase (insert e A) := by
    rw [← hins_sdiff]
    exact hAb.exchange_base_of_notMem_closure (mem_insert (b j) A) (hins_sdiff.symm ▸ he_ncl) heMj
  have hℓ_ins : setSum ℓ (insert e A) = s + h := by
    rw [setSum_insert ℓ hA_fin he_notA, heℓ, hℓA, add_comm]
  have hc_ins : setSum c (insert e A) ≤ setSum c (suffixBase b j.castSucc) := by
    have hss_fin : (strictSuffixBase b j).Finite := (suffixBase_finite b j.castSucc).sdiff
    have hsuf := congr_arg (setSum c) (suffixBase_castSucc_eq_insert b j)
    rw [setSum_insert c hss_fin (notMem_strictSuffixBase b j)] at hsuf
    rw [setSum_insert c hA_fin he_notA, hsuf]; exact add_le_add hce hcA
  exact ⟨A, e, hA_succ, hbj_notA, hcA, hℓA, heR, he_notA, he_base, hℓ_ins, hc_ins⟩

/-- Unique additive representation along the contraction chain: when `B` is the unique minimum-cost
`ℓ(B)`-base of `M` and `b : Fin r ↪ α` enumerates `B`, for every `j : Fin r` the suffix label sum
`setSum ℓ (suffixBase b j.castSucc)` has unique representation
`setSum ℓ (strictSuffixBase b j) + ℓ (b j)` in
`labelChain M ℓ c b j.succ + closureLabels M ℓ c b j`. -/
theorem unique_add_rep_contractChain {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    [RankFinite M] (ℓ : α → G) (c : α → ℝ) {B : Set α} {r : ℕ}
    (hB : IsUniqueMinCostLabelBase M ℓ c B) (b : Fin r ↪ α) (hb : Set.range b = B)
    (j : Fin r) :
    setSum ℓ (strictSuffixBase b j) ∈ labelChain M ℓ c b j.succ ∧
      ℓ (b j) ∈ closureLabels M ℓ c b j ∧
      setSum ℓ (strictSuffixBase b j) + ℓ (b j) = setSum ℓ (suffixBase b j.castSucc) ∧
      ∀ s ∈ labelChain M ℓ c b j.succ, ∀ h ∈ closureLabels M ℓ c b j,
        s + h = setSum ℓ (suffixBase b j.castSucc) →
          s = setSum ℓ (strictSuffixBase b j) ∧ h = ℓ (b j) := by
  obtain ⟨hB_base, hB_uniq⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB
  have hMj_rf : (contractChain M b j.castSucc).RankFinite := contractChain_rankFinite b j.castSucc
  have hs₀ : setSum ℓ (strictSuffixBase b j) ∈ labelChain M ℓ c b j.succ := by
    rw [strictSuffixBase_eq_suffixBase_succ, labelChain_def, mem_boundedCostBaseLabels_iff]
    exact ⟨suffixBase b j.succ, contractChain_isBase_suffixBase hB_base b hb j.succ, le_rfl, rfl⟩
  have hsum₀ : setSum ℓ (strictSuffixBase b j) + ℓ (b j) =
      setSum ℓ (suffixBase b j.castSucc) := by
    have hss_fin : (strictSuffixBase b j).Finite := (suffixBase_finite b j.castSucc).sdiff
    have hsuf := congr_arg (setSum ℓ) (suffixBase_castSucc_eq_insert b j)
    rw [setSum_insert ℓ hss_fin (notMem_strictSuffixBase b j)] at hsuf; rw [hsuf, add_comm]
  refine ⟨hs₀, mem_closureLabels_self ℓ c hB_base b hb j, hsum₀, fun s hs h hh hsh ↦ ?_⟩
  obtain ⟨A, e, _, hbj_notA, _, hℓA, heR, _, he_base, hℓ_ins, hc_ins⟩ :=
    exists_contractChain_base_insert ℓ c hB_base b hb j hs hh
  let P := prefixBase b j.castSucc
  have hP_sub : P ⊆ B := (prefixBase_subset_range b j.castSucc).trans_eq hb
  have hP_fin : P.Finite := prefixBase_finite b j.castSucc
  obtain ⟨hB'_base, hdj_P⟩ := (hB_base.indep.subset hP_sub).contract_isBase_iff.mp he_base
  have hB_split : suffixBase b j.castSucc ∪ P = B := by
    rw [suffixBase_def, hb, sdiff_union_of_subset hP_sub]
  have hℓB' : setSum ℓ (insert e A ∪ P) = setSum ℓ B := by
    rw [setSum_union_disjoint ℓ he_base.finite hP_fin hdj_P, hℓ_ins, hsh, ← hB_split,
      setSum_union_disjoint ℓ (suffixBase_finite b j.castSucc) hP_fin disjoint_sdiff_left]
  have hcB' : setSum c (insert e A ∪ P) ≤ setSum c B := by
    rw [setSum_union_disjoint c he_base.finite hP_fin hdj_P, ← hB_split,
      setSum_union_disjoint c (suffixBase_finite b j.castSucc) hP_fin disjoint_sdiff_left]
    exact add_le_add_left hc_ins _
  have hins_eq : insert e A = suffixBase b j.castSucc := by
    have hsdiff : (insert e A ∪ P) \ P = B \ P := congr_arg (· \ P) (hB_uniq _ hB'_base hℓB' hcB')
    rwa [union_sdiff_cancel_right hdj_P.inter_eq.subset, ← hb, ← suffixBase_def] at hsdiff
  have hebj : e = b j := (mem_insert_iff.mp (hins_eq ▸
    (suffixBase_castSucc_eq_insert b j).symm ▸ mem_insert _ _)).elim Eq.symm
      (fun hA ↦ (hbj_notA hA).elim)
  subst hebj
  have hA_eq : A = strictSuffixBase b j := by
    have hsdiff := congr_arg (· \ {b j}) hins_eq
    rwa [insert_sdiff_self_of_notMem hbj_notA, ← strictSuffixBase_def] at hsdiff
  exact ⟨hℓA.symm.trans (congr_arg (setSum ℓ) hA_eq),
    (mem_colorClass_iff.mp (mem_filteredChain_iff.mp heR).1.1).2.symm⟩

/-- Pointwise sumset inclusion `S_{j+1} + H_j ⊆ S_j` along the contraction chain. -/
theorem labelChain_step_subset {α G : Type*} [AddCommMonoid G] {M : Matroid α} [RankFinite M]
    (ℓ : α → G) (c : α → ℝ) {B : Set α} {r : ℕ} (hB : M.IsBase B) (b : Fin r ↪ α)
    (hb : Set.range b = B) (j : Fin r) :
    labelChain M ℓ c b j.succ + closureLabels M ℓ c b j ⊆ labelChain M ℓ c b j.castSucc := by
  rintro _ ⟨s, hs, h, hh, rfl⟩
  obtain ⟨A, e, _, _, _, _, _, _, he_base, hℓ_ins, hc_ins⟩ :=
    exists_contractChain_base_insert ℓ c hB b hb j hs hh
  exact mem_boundedCostBaseLabels_iff.mpr ⟨insert e A, he_base, hc_ins, hℓ_ins⟩

/-- Stepwise Kemperman–Scherk cardinality inequality `|S_{j+1}| + |H_j| - 1 ≤ |S_j|` when `B` is
the unique minimum-cost `ℓ(B)`-base of a finite matroid `M`. -/
theorem ncard_labelChain_step_ge {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {B : Set α} {r : ℕ}
    (hB : IsUniqueMinCostLabelBase M ℓ c B) (b : Fin r ↪ α) (hb : Set.range b = B)
    (j : Fin r) :
    (labelChain M ℓ c b j.succ).ncard + (closureLabels M ℓ c b j).ncard - 1 ≤
      (labelChain M ℓ c b j.castSucc).ncard := by
  obtain ⟨hB_base, -⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB
  obtain ⟨hs₀, hh₀, hsum₀, huniq⟩ := unique_add_rep_contractChain ℓ c hB b hb j
  have hS₁ : (labelChain M ℓ c b j.succ).Finite :=
    @boundedCostBaseLabels_finite _ _ _ _ (contractChain_finite b j.succ) ℓ c _
  have hS₀ : (labelChain M ℓ c b j.castSucc).Finite :=
    @boundedCostBaseLabels_finite _ _ _ _ (contractChain_finite b j.castSucc) ℓ c _
  exact (kemperman_scherk_of_unique_add hS₁ (closureLabels_finite ℓ c hB_base b hb j)
    hs₀ hh₀ hsum₀ huniq).trans (ncard_le_ncard (labelChain_step_subset ℓ c hB_base b hb j) hS₀)

private theorem sum_fin_castSucc_sub_succ {r : ℕ} (f : Fin (r + 1) → ℤ) :
    ∑ j : Fin r, (f j.castSucc - f j.succ) = f 0 - f (Fin.last r) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; have hprev := ih (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last] at hprev ⊢
    rw [hprev]; exact sub_add_sub_cancel _ _ _

/-- Telescoping Kemperman–Scherk lower bound across the full contraction chain:
`∑_{j} |H_j| - r + 1 ≤ |ℓ_{≤ c(B)}(M)|`. -/
theorem ncard_boundedCostBaseLabels_ge_sum_closureLabels {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] (ℓ : α → G) (c : α → ℝ) {B : Set α} {r : ℕ}
    (hB : IsUniqueMinCostLabelBase M ℓ c B) (b : Fin r ↪ α) (hb : Set.range b = B) :
    (∑ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ)) - (r : ℤ) + 1 ≤
      ((boundedCostBaseLabels M ℓ c (setSum c B)).ncard : ℤ) := by
  obtain ⟨hB_base, -⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB
  let f : Fin (r + 1) → ℤ := fun i ↦ ((labelChain M ℓ c b i).ncard : ℤ)
  have hstep : ∀ j : Fin r,
      ((closureLabels M ℓ c b j).ncard : ℤ) - 1 ≤ f j.castSucc - f j.succ := fun j ↦ by
    have hle := ncard_labelChain_step_ge ℓ c hB b hb j
    have hne : (closureLabels M ℓ c b j).Nonempty :=
      ⟨ℓ (b j), mem_closureLabels_self ℓ c hB_base b hb j⟩
    have hH_pos := hne.ncard_pos (closureLabels_finite ℓ c hB_base b hb j)
    dsimp [f]; omega
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hstep j
  have hsum_sub : (∑ j : Fin r, (((closureLabels M ℓ c b j).ncard : ℤ) - 1)) =
      (∑ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ)) - (r : ℤ) := by
    simp [Finset.sum_sub_distrib]
  rw [sum_fin_castSucc_sub_succ f, show f 0 = ((boundedCostBaseLabels M ℓ c (setSum c B)).ncard : ℤ)
      from by simp [f, labelChain_zero M ℓ c b hb],
    show f (Fin.last r) = 1 from by simp [f, labelChain_last ℓ c hB_base b hb], hsum_sub] at hsum_le
  omega

/-- Single-step rank reduction `r_j(R_h^j) - r_{j+1}(R_h^{j+1}) ≤ 1_{h ∈ H_j}` along a
cost-monotone enumeration `b : Fin r ↪ α` of `B`. -/
theorem rk_filteredChain_sub_le {α G : Type*} {M : Matroid α} [RankFinite M]
    (ℓ : α → G) (c : α → ℝ) {B : Set α} {r : ℕ} (hB : M.IsBase B)
    (b : Fin r ↪ α) (hb : Set.range b = B) (hmono : Monotone (c ∘ b))
    (j : Fin r) (h : G) [Decidable (h ∈ closureLabels M ℓ c b j)] :
    ((contractChain M b j.castSucc).rk (filteredChainAux M ℓ c b j.castSucc h) : ℤ) -
        ((contractChain M b j.succ).rk (filteredChainAux M ℓ c b j.succ h) : ℤ) ≤
      if h ∈ closureLabels M ℓ c b j then 1 else 0 := by
  let Mj := contractChain M b j.castSucc
  have hMj_rf : Mj.RankFinite := contractChain_rankFinite b j.castSucc
  have hbj_ind : Mj.Indep {b j} := contractChain_indep_singleton hB b hb j
  have hrk_bj : Mj.rk {b j} = 1 := by rw [hbj_ind.rk_eq_ncard, ncard_singleton]
  have hinc : insert (b j) (filteredChain M ℓ c b j h) ⊆
      insert (b j) (filteredChainAux M ℓ c b j.succ h) := by
    intro x hx; rcases mem_insert_iff.mp hx with rfl | hxR
    · exact mem_insert _ _
    classical
    by_cases hxbj : x = b j
    · exact hxbj ▸ mem_insert _ _
    refine mem_insert_of_mem _ ?_
    obtain ⟨⟨hxC, hx_npref⟩, hcx⟩ := mem_filteredChain_iff.mp hxR
    have hx_chain_succ : x ∈ colorClassChain M ℓ b j.succ h := by
      rw [mem_colorClassChain_iff, prefixBase_succ, mem_insert_iff, not_or]
      exact ⟨hxC, hxbj, hx_npref⟩
    by_cases hj : j.val + 1 < r
    · let k : Fin r := ⟨j.val + 1, hj⟩
      have hsucc_eq : j.succ = k.castSucc := Fin.ext rfl
      rw [hsucc_eq, filteredChainAux_castSucc, mem_filteredChain_iff, ← hsucc_eq]
      exact ⟨hx_chain_succ, hcx.trans (hmono (Nat.le_succ j.val))⟩
    · have hsucc_last : j.succ = Fin.last r := by
        apply Fin.ext; simp only [Fin.val_succ, Fin.val_last]; have := j.isLt; omega
      rw [hsucc_last, filteredChainAux_last]; exact hsucc_last ▸ hx_chain_succ
  have hcrk : (contractChain M b j.succ).rk (filteredChainAux M ℓ c b j.succ h) + 1 =
      Mj.rk (insert (b j) (filteredChainAux M ℓ c b j.succ h)) := by
    rw [contractChain_succ_eq]
    simpa [Mj, hrk_bj, union_singleton] using
      Mj.contract_rk_add_rk_eq {b j} (filteredChainAux M ℓ c b j.succ h)
  have hmono_rk := Mj.rk_mono hinc
  have hle1 := Mj.rk_mono (subset_insert (b j) (filteredChain M ℓ c b j h))
  have hcl_iff : h ∈ closureLabels M ℓ c b j ↔
      Mj.rk (insert (b j) (filteredChain M ℓ c b j h)) = Mj.rk (filteredChain M ℓ c b j h) :=
    Mj.mem_closure_iff_rk_insert_eq (Mj.isRkFinite_set _) (hbj_ind.subset_ground (mem_singleton _))
  rw [filteredChainAux_castSucc]
  change (Mj.rk (filteredChain M ℓ c b j h) : ℤ) -
      ((contractChain M b j.succ).rk (filteredChainAux M ℓ c b j.succ h) : ℤ) ≤
    if h ∈ closureLabels M ℓ c b j then 1 else 0
  split_ifs with hh
  · have heq := hcl_iff.mp hh; omega
  · have hne := mt hcl_iff.mpr hh; omega

private theorem contractChain_last_rk_eq_zero {α : Type*} {M : Matroid α}
    {B : Set α} {r : ℕ} (hB : M.IsBase B) (b : Fin r ↪ α) (hb : Set.range b = B) (X : Set α) :
    (contractChain M b (Fin.last r)).rk X = 0 := by
  have hempty : (contractChain M b (Fin.last r)).IsBase ∅ :=
    (contractChain_last_isBase_iff hB b hb).mpr rfl
  have _ : (contractChain M b (Fin.last r)).RankFinite := hempty.rankFinite_of_finite finite_empty
  have hrank : (contractChain M b (Fin.last r)).rank = 0 := by
    rw [← hempty.ncard_eq_rank, ncard_empty]
  have hle := (contractChain M b (Fin.last r)).rk_le_rank X; omega

/-- **Weighted Base-Color Counting Theorem**: if `B` is the unique minimum-cost `ℓ(B)`-base of a
finite matroid `M`, then the number of distinct labels attained by bases of cost at most
`setSum c B` satisfies
`∑ᶠ h, r(R_h) - r(M.E) + 1 ≤ |ℓ_{≤ c(B)}(M)|`, where `R_h = filteredColorClass M ℓ c B h`. -/
theorem weighted_counting {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {B : Set α} (hB : IsUniqueMinCostLabelBase M ℓ c B) :
    (∑ᶠ h : G, (M.rk (filteredColorClass M ℓ c B h) : ℤ)) - (M.rk M.E : ℤ) + 1 ≤
      ((boundedCostBaseLabels M ℓ c (setSum c B)).ncard : ℤ) := by
  classical
  obtain ⟨hB_base, -⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB; let r := M.rank
  obtain ⟨b, hb, hmono⟩ := exists_monotone_cost_enumeration c
    (M.set_finite B hB_base.subset_ground) hB_base.ncard_eq_rank
  have hL_fin : (labelImage ℓ M.E).Finite := labelImage_finite ℓ M.ground_finite
  let Lf : Finset G := hL_fin.toFinset
  have hfinsum : (∑ᶠ h : G, (M.rk (filteredColorClass M ℓ c B h) : ℤ)) =
      ∑ h ∈ Lf, (M.rk (filteredColorClass M ℓ c B h) : ℤ) := by
    refine finsum_eq_sum_of_support_subset _ fun h hh ↦ hL_fin.mem_toFinset.mpr ?_
    by_contra hnotL
    have hemp : filteredColorClass M ℓ c B h = ∅ := by
      ext e; simp only [mem_filteredColorClass_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun heE heℓ _ ↦ hnotL (mem_labelImage_iff.mpr ⟨e, heE, heℓ⟩)
    exact Function.mem_support.mp hh (by rw [hemp, M.rk_empty, Nat.cast_zero])
  have hH_count : ∀ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ) =
      ∑ h ∈ Lf, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 := fun j ↦ by
    have hHj_fin := closureLabels_finite ℓ c hB_base b hb j
    have hfilter : Lf.filter (· ∈ closureLabels M ℓ c b j) = hHj_fin.toFinset := by
      ext h; simp only [Finset.mem_filter, hHj_fin.mem_toFinset]
      exact ⟨And.right,
        fun hh ↦ ⟨hL_fin.mem_toFinset.mpr (closureLabels_subset_labelImage ℓ c hB_base b hb j hh),
          hh⟩⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ncard_eq_toFinset_card _ hHj_fin]
  have htel_h : ∀ h : G, (M.rk (filteredColorClass M ℓ c B h) : ℤ) ≤
      ∑ j : Fin r, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 := fun h ↦ by
    let g : Fin (r + 1) → ℤ :=
      fun i ↦ ((contractChain M b i).rk (filteredChainAux M ℓ c b i h) : ℤ)
    have hg0 : g 0 = (M.rk (filteredColorClass M ℓ c B h) : ℤ) := by
      simp [g, contractChain_def, prefixBase_zero, filteredChainAux_zero M ℓ c b hb hmono h]
    have hglast : g (Fin.last r) = 0 := by
      dsimp [g]; rw [contractChain_last_rk_eq_zero hB_base b hb]; rfl
    calc (M.rk (filteredColorClass M ℓ c B h) : ℤ)
        = g 0 - g (Fin.last r) := by rw [hg0, hglast, sub_zero]
      _ = ∑ j : Fin r, (g j.castSucc - g j.succ) := (sum_fin_castSucc_sub_succ g).symm
      _ ≤ ∑ j : Fin r, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 :=
            Finset.sum_le_sum fun j _ ↦ rk_filteredChain_sub_le ℓ c hB_base b hb hmono j h
  have hsum_rk_le : (∑ᶠ h : G, (M.rk (filteredColorClass M ℓ c B h) : ℤ)) ≤
      ∑ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ) := by
    rw [hfinsum]
    calc (∑ h ∈ Lf, (M.rk (filteredColorClass M ℓ c B h) : ℤ))
        ≤ ∑ h ∈ Lf, ∑ j : Fin r, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 :=
            Finset.sum_le_sum fun h _ ↦ htel_h h
      _ = ∑ j : Fin r, ∑ h ∈ Lf, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ) :=
            Finset.sum_congr rfl fun j _ ↦ (hH_count j).symm
  have hrkE : (M.rk M.E : ℤ) = (r : ℤ) := congr_arg Nat.cast M.rk_ground
  calc (∑ᶠ h : G, (M.rk (filteredColorClass M ℓ c B h) : ℤ)) - (M.rk M.E : ℤ) + 1
      ≤ (∑ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ)) - (r : ℤ) + 1 := by
        rw [hrkE]; exact add_le_add (sub_le_sub hsum_rk_le le_rfl) le_rfl
    _ ≤ ((boundedCostBaseLabels M ℓ c (setSum c B)).ncard : ℤ) :=
        ncard_boundedCostBaseLabels_ge_sum_closureLabels ℓ c hB b hb

/-- **Unweighted Base-Color Counting Corollary**: if `B` is the unique `ℓ(B)`-base of a finite
matroid `M`, then `(∑ᶠ h, r(E_h)) - r(M.E) + 1 ≤ |baseLabels M ℓ|`. -/
theorem unweighted_counting {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) {B : Set α} (hB : IsUniqueLabelBase M ℓ B) :
    (∑ᶠ h : G, (M.rk (colorClass M ℓ h) : ℤ)) - (M.rk M.E : ℤ) + 1 ≤
      ((baseLabels M ℓ).ncard : ℤ) := by
  have hmain := weighted_counting M ℓ 0 (isUniqueMinCostLabelBase_zero_iff.mpr hB)
  have hR : ∀ h : G, filteredColorClass M ℓ 0 B h = colorClass M ℓ h := fun _ ↦ by ext; simp
  have hS : boundedCostBaseLabels M ℓ 0 (setSum (0 : α → ℝ) B) = baseLabels M ℓ := by
    ext g; rw [mem_boundedCostBaseLabels_iff, mem_baseLabels_iff]
    refine exists_congr fun B' ↦ ⟨fun ⟨hB', _, hg⟩ ↦ ⟨hB', hg⟩, fun ⟨hB', hg⟩ ↦ ⟨hB', ?_, hg⟩⟩
    change setSum (fun _ ↦ (0 : ℝ)) B' ≤ setSum (fun _ ↦ (0 : ℝ)) B
    simp only [setSum_zero, le_rfl]
  simp_rw [hR] at hmain; rwa [hS] at hmain

/-! ### 3. Counting Colors in Block Matroids -/

/-- Circuit maximum-cost intersection lemma: when `A ∪ B = M.E` and `A` is a minimum-cost base of a
finite matroid `M`, every circuit `C` of `M` contains at least one `C`-maximum-cost element lying
in `B`. -/
theorem circuit_argmax_inter_nonempty {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ)
    {A B C : Set α} (hunion : A ∪ B = M.E) (hA : IsMinCostBase M c A) (hC : M.IsCircuit C) :
    ({e ∈ C | ∀ x ∈ C, c x ≤ c e} ∩ B).Nonempty := by
  classical
  obtain ⟨hA_base, hA_min⟩ := isMinCostBase_iff.mp hA
  have hC_fin : C.Finite := M.set_finite C hC.subset_ground
  obtain ⟨a, has, hmax⟩ :=
    Finset.exists_max_image hC_fin.toFinset c (hC_fin.toFinset_nonempty.mpr hC.nonempty)
  have haC : a ∈ C := hC_fin.mem_toFinset.mp has
  have hmax' : ∀ x ∈ C, c x ≤ c a := fun x hx ↦ hmax x (hC_fin.mem_toFinset.mpr hx)
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have ha_notB : a ∉ B := fun haB ↦ by
    have hmem : a ∈ {e ∈ C | ∀ x ∈ C, c x ≤ c e} ∩ B := ⟨⟨haC, hmax'⟩, haB⟩; rwa [hemp] at hmem
  have haA : a ∈ A := (hunion.symm ▸ hC.subset_ground haC).elim id fun hB ↦ (ha_notB hB).elim
  obtain ⟨b, ⟨hbC, hb_notA⟩, hA'_base⟩ :=
    exists_isBase_exchange_of_isCircuit hA_base hC ⟨haA, haC⟩
  have hbB : b ∈ B := (hunion.symm ▸ hC.subset_ground hbC).elim (fun hA ↦ (hb_notA hA).elim) id
  have hb_not_max : ¬ ∀ x ∈ C, c x ≤ c b := fun hall ↦ by
    have hmem : b ∈ {e ∈ C | ∀ x ∈ C, c x ≤ c e} ∩ B := ⟨⟨hbC, hall⟩, hbB⟩; rwa [hemp] at hmem
  push Not at hb_not_max; obtain ⟨x₀, hx₀C, hcb_lt⟩ := hb_not_max
  have hcA' : setSum c (insert b (A \ {a})) < setSum c A := by
    rw [setSum_insert_sdiff_singleton c (M.set_finite A hA_base.subset_ground) haA hb_notA]
    exact add_lt_of_lt_sub_right (sub_lt_sub_left (hcb_lt.trans_le (hmax' x₀ hx₀C)) _)
  exact hcA'.not_ge (hA_min _ hA'_base)

/-- Color-class independence in block matroids: when `A ∪ B = M.E`, `A` is a minimum-cost base of
`M`, and `B` is the unique minimum-cost `ℓ(B)`-base of `M`, every color class `colorClass M ℓ h` is
independent in `M`. -/
theorem indep_colorClass_of_block {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {A B : Set α} (hunion : A ∪ B = M.E)
    (hA : IsMinCostBase M c A) (hB : IsUniqueMinCostLabelBase M ℓ c B) (h : G) :
    M.Indep (colorClass M ℓ h) := by
  obtain ⟨hB_base, hB_uniq⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB
  have hB_fin : B.Finite := M.set_finite B hB_base.subset_ground
  by_contra hnot_ind
  obtain ⟨C, hCEh, hC⟩ :=
    ((not_indep_iff (colorClass_subset_ground M ℓ h)).mp hnot_ind).exists_isCircuit_subset
  obtain ⟨b, ⟨hbC, hbmax⟩, hbB⟩ := circuit_argmax_inter_nonempty M c hunion hA hC
  obtain ⟨a, ⟨haC, ha_notB⟩, hB'_base⟩ :=
    exists_isBase_exchange_of_isCircuit hB_base hC ⟨hbB, hbC⟩
  have hℓB' : setSum ℓ (insert a (B \ {b})) = setSum ℓ B := by
    rw [setSum_insert_sdiff_singleton ℓ hB_fin hbB ha_notB,
      (mem_colorClass_iff.mp (hCEh haC)).2, (mem_colorClass_iff.mp (hCEh hbC)).2, sub_add_cancel]
  have hcB' : setSum c (insert a (B \ {b})) ≤ setSum c B := by
    rw [setSum_insert_sdiff_singleton c hB_fin hbB ha_notB]
    exact add_le_of_le_sub_right (sub_le_sub_left (hbmax a haC) _)
  exact ha_notB (hB_uniq _ hB'_base hℓB' hcB' ▸ mem_insert a _)

/-- Closure equivalence along the contraction chain in block matroids: under `A ∪ B = M.E`,
`IsMinCostBase M c A`, `IsUniqueMinCostLabelBase M ℓ c B`, and a cost-monotone enumeration
`b : Fin r ↪ α` of `B`, an element `b j` lies in the `M_j`-closure of `colorClassChain M ℓ b
j.castSucc h` if and only if it lies in the `M_j`-closure of `filteredChain M ℓ c b j h`. -/
theorem mem_closure_colorClassChain_iff {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {A B : Set α} {r : ℕ} (b : Fin r ↪ α) (hb : Set.range b = B)
    (hmono : Monotone (c ∘ b)) (hunion : A ∪ B = M.E)
    (hA : IsMinCostBase M c A) (hB : IsUniqueMinCostLabelBase M ℓ c B)
    (j : Fin r) (h : G) :
    b j ∈ (contractChain M b j.castSucc).closure (colorClassChain M ℓ b j.castSucc h) ↔
      b j ∈ (contractChain M b j.castSucc).closure (filteredChain M ℓ c b j h) := by
  let Mj := contractChain M b j.castSucc
  refine ⟨fun hbcl ↦ ?_,
    fun hbcl ↦ Mj.closure_subset_closure (fun _ he ↦ (mem_filteredChain_iff.mp he).1) hbcl⟩
  obtain ⟨hB_base, hB_uniq⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB
  have hB_fin : B.Finite := M.set_finite B hB_base.subset_ground
  have hbj_ind : Mj.Indep {b j} := contractChain_indep_singleton hB_base b hb j
  by_cases hbj_in : b j ∈ colorClassChain M ℓ b j.castSucc h
  · exact Mj.mem_closure_of_mem' (mem_filteredChain_iff.mpr ⟨hbj_in, le_rfl⟩)
      (hbj_ind.subset_ground (mem_singleton _))
  obtain ⟨C, hC_sub, hC, hbjC⟩ := exists_isCircuit_of_mem_closure hbcl hbj_in
  have hle_bj : ∀ z ∈ C, c z ≤ c (b j) := by
    intro z₀ hz₀C; by_contra! hlt_z₀
    let I₀ := prefixBase b j.castSucc
    have hI₀_sub : I₀ ⊆ B := (prefixBase_subset_range b j.castSucc).trans_eq hb
    have hI₀_ind : M.Indep I₀ := hB_base.indep.subset hI₀_sub
    obtain ⟨C', hC'_sub, hC'⟩ := ((hI₀_ind.contract_dep_iff.mp hC.dep).2).exists_isCircuit_subset
    have hCC' : C ⊆ C' := fun x hxC ↦ by
      by_contra hx_notC'
      have hCx_ind_M := (hI₀_ind.contract_indep_iff.mp (hC.sdiff_singleton_isBasis hxC).indep).2
      exact hC'.not_indep (hCx_ind_M.subset fun y hyC' ↦
        (hC'_sub hyC').elim (fun hyC ↦ Or.inl ⟨hyC, fun hyx ↦ hx_notC' (hyx ▸ hyC')⟩) Or.inr)
    obtain ⟨e, ⟨heC', hemax⟩, heB⟩ := circuit_argmax_inter_nonempty M c hunion hA hC'
    have hcbj_lt_ce : c (b j) < c e := hlt_z₀.trans_le (hemax z₀ (hCC' hz₀C))
    have he_notI₀ : e ∉ I₀ := fun heI₀ ↦ by
      obtain ⟨k, hkj, hbk⟩ := mem_prefixBase_iff.mp heI₀
      exact (hbk ▸ hcbj_lt_ce).not_ge (hmono (le_of_lt hkj))
    have he_chain : e ∈ colorClassChain M ℓ b j.castSucc h :=
      (hC_sub ((hC'_sub heC').resolve_right he_notI₀)).resolve_left
        (fun hEq ↦ hcbj_lt_ce.ne (congr_arg c hEq.symm))
    obtain ⟨e', ⟨he'C', he'_notB⟩, hB'_base⟩ :=
      exists_isBase_exchange_of_isCircuit hB_base hC' ⟨heB, heC'⟩
    have he'_chain : e' ∈ colorClassChain M ℓ b j.castSucc h :=
      (hC_sub ((hC'_sub he'C').resolve_right (fun hI₀ ↦ he'_notB (hI₀_sub hI₀)))).resolve_left
        (fun hEq ↦ he'_notB (hEq ▸ (hb ▸ mem_range_self j)))
    have hℓB' : setSum ℓ (insert e' (B \ {e})) = setSum ℓ B := by
      rw [setSum_insert_sdiff_singleton ℓ hB_fin heB he'_notB,
        (mem_colorClass_iff.mp (mem_colorClassChain_iff.mp he'_chain).1).2,
        (mem_colorClass_iff.mp (mem_colorClassChain_iff.mp he_chain).1).2, sub_add_cancel]
    have hcB' : setSum c (insert e' (B \ {e})) ≤ setSum c B := by
      rw [setSum_insert_sdiff_singleton c hB_fin heB he'_notB]
      exact add_le_of_le_sub_right (sub_le_sub_left (hemax e' he'C') _)
    exact he'_notB (hB_uniq _ hB'_base hℓB' hcB' ▸ mem_insert e' _)
  have hCsdiff_sub : C \ {b j} ⊆ filteredChain M ℓ c b j h :=
    fun z hz ↦ mem_filteredChain_iff.mpr ⟨(hC_sub hz.1).resolve_left hz.2, hle_bj z hz.1⟩
  exact Mj.closure_subset_closure hCsdiff_sub (hC.mem_closure_sdiff_singleton_of_mem hbjC)

/-- Exact rank difference identity `r_j(E_h^j) - r_{j+1}(E_h^{j+1}) = 1_{h ∈ H_j}` along the
contraction chain in a block matroid. -/
theorem rk_colorClassChain_sub_eq {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {A B : Set α} {r : ℕ} (b : Fin r ↪ α) (hb : Set.range b = B)
    (hmono : Monotone (c ∘ b)) (hunion : A ∪ B = M.E)
    (hA : IsMinCostBase M c A) (hB : IsUniqueMinCostLabelBase M ℓ c B)
    (j : Fin r) (h : G) [Decidable (h ∈ closureLabels M ℓ c b j)] :
    ((contractChain M b j.castSucc).rk (colorClassChain M ℓ b j.castSucc h) : ℤ) -
        ((contractChain M b j.succ).rk (colorClassChain M ℓ b j.succ h) : ℤ) =
      if h ∈ closureLabels M ℓ c b j then 1 else 0 := by
  obtain ⟨hB_base, -⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB
  let Mj := contractChain M b j.castSucc
  have hMj_rf : Mj.RankFinite := contractChain_rankFinite b j.castSucc
  have hbj_ind : Mj.Indep {b j} := contractChain_indep_singleton hB_base b hb j
  have hrk_bj : Mj.rk {b j} = 1 := by rw [hbj_ind.rk_eq_ncard, ncard_singleton]
  have hunion_eq : colorClassChain M ℓ b j.succ h ∪ {b j} =
      insert (b j) (colorClassChain M ℓ b j.castSucc h) := by
    ext x; simp only [mem_union, mem_colorClassChain_iff, prefixBase_succ, mem_insert_iff,
      mem_singleton_iff]
    refine ⟨fun hx ↦ hx.elim (fun ⟨hxC, hnot⟩ ↦ Or.inr ⟨hxC, fun hpref ↦ hnot (Or.inr hpref)⟩)
      Or.inl, ?_⟩
    rintro (rfl | ⟨hxC, hnpref⟩)
    · exact Or.inr rfl
    · exact (em (x = b j)).elim Or.inr fun hne ↦ Or.inl ⟨hxC, not_or.mpr ⟨hne, hnpref⟩⟩
  have hcrk : (contractChain M b j.succ).rk (colorClassChain M ℓ b j.succ h) + 1 =
      Mj.rk (insert (b j) (colorClassChain M ℓ b j.castSucc h)) := by
    rw [contractChain_succ_eq]
    simpa [Mj, hrk_bj, hunion_eq] using
      Mj.contract_rk_add_rk_eq {b j} (colorClassChain M ℓ b j.succ h)
  have hle1 := Mj.rk_mono (subset_insert (b j) (colorClassChain M ℓ b j.castSucc h))
  have hle2 := Mj.rk_insert_le (Mj.isRkFinite_set (colorClassChain M ℓ b j.castSucc h)) (b j)
  have hcl_iff : h ∈ closureLabels M ℓ c b j ↔
      Mj.rk (insert (b j) (colorClassChain M ℓ b j.castSucc h)) =
        Mj.rk (colorClassChain M ℓ b j.castSucc h) := by
    rw [mem_closureLabels_iff,
      ← mem_closure_colorClassChain_iff M ℓ c b hb hmono hunion hA hB j h]
    exact Mj.mem_closure_iff_rk_insert_eq (Mj.isRkFinite_set _)
      (hbj_ind.subset_ground (mem_singleton _))
  change (Mj.rk (colorClassChain M ℓ b j.castSucc h) : ℤ) -
      ((contractChain M b j.succ).rk (colorClassChain M ℓ b j.succ h) : ℤ) =
    if h ∈ closureLabels M ℓ c b j then 1 else 0
  split_ifs with hh
  · have heq := hcl_iff.mp hh; omega
  · have hne := mt hcl_iff.mpr hh; omega

private theorem sum_ncard_biUnion_disjoint {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite)
    (hdj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdj_a : Disjoint (f a) (⋃ i ∈ s, f i) := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ has (h ▸ hi))
    rw [Finset.set_biUnion_insert, ncard_union_eq hdj_a (hfin a (Finset.mem_insert_self a s))
      (s.finite_toSet.biUnion fun i hi ↦ hfin_s i hi), Finset.sum_insert has,
      ih hfin_s (fun i hi j hj hij ↦
        hdj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- **Weighted Base-Color Counting Theorem in Block Matroids**: if a finite matroid `M` is
partitioned into two disjoint bases `A` and `B` (`Disjoint A B`, `A ∪ B = M.E`) where `A` is a
minimum-cost base and `B` is the unique minimum-cost `ℓ(B)`-base, then
`M.rank + 1 ≤ (boundedCostBaseLabels M ℓ c (setSum c B)).ncard`. -/
theorem weighted_counting_block {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {A B : Set α} (hdisj : Disjoint A B) (hunion : A ∪ B = M.E)
    (hA : IsMinCostBase M c A) (hB : IsUniqueMinCostLabelBase M ℓ c B) :
    M.rank + 1 ≤ (boundedCostBaseLabels M ℓ c (setSum c B)).ncard := by
  classical
  obtain ⟨hA_base, -⟩ := isMinCostBase_iff.mp hA
  obtain ⟨hB_base, -⟩ := isUniqueMinCostLabelBase_iff_forall_le.mp hB; let r := M.rank
  have hA_fin := M.set_finite A hA_base.subset_ground
  have hB_fin := M.set_finite B hB_base.subset_ground
  obtain ⟨b, hb, hmono⟩ := exists_monotone_cost_enumeration c hB_fin hB_base.ncard_eq_rank
  have hL_fin : (labelImage ℓ M.E).Finite := labelImage_finite ℓ M.ground_finite
  let Lf : Finset G := hL_fin.toFinset
  have hH_count : ∀ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ) =
      ∑ h ∈ Lf, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 := fun j ↦ by
    have hHj_fin := closureLabels_finite ℓ c hB_base b hb j
    have hfilter : Lf.filter (· ∈ closureLabels M ℓ c b j) = hHj_fin.toFinset := by
      ext h; simp only [Finset.mem_filter, hHj_fin.mem_toFinset]
      exact ⟨And.right,
        fun hh ↦ ⟨hL_fin.mem_toFinset.mpr (closureLabels_subset_labelImage ℓ c hB_base b hb j hh),
          hh⟩⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ncard_eq_toFinset_card _ hHj_fin]
  have htel_h : ∀ h : G, ((colorClass M ℓ h).ncard : ℤ) =
      ∑ j : Fin r, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 := fun h ↦ by
    let g : Fin (r + 1) → ℤ :=
      fun i ↦ ((contractChain M b i).rk (colorClassChain M ℓ b i h) : ℤ)
    have hind_h := indep_colorClass_of_block M ℓ c hunion hA hB h
    have hg0 : g 0 = ((colorClass M ℓ h).ncard : ℤ) := by
      dsimp [g]; rw [contractChain_def, prefixBase_zero, contract_empty, colorClassChain_def,
        prefixBase_zero, sdiff_empty, hind_h.rk_eq_ncard]
    have hglast : g (Fin.last r) = 0 := by
      dsimp [g]; rw [contractChain_last_rk_eq_zero hB_base b hb]; rfl
    calc ((colorClass M ℓ h).ncard : ℤ)
        = g 0 - g (Fin.last r) := by rw [hg0, hglast, sub_zero]
      _ = ∑ j : Fin r, (g j.castSucc - g j.succ) := (sum_fin_castSucc_sub_succ g).symm
      _ = ∑ j : Fin r, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦
              rk_colorClassChain_sub_eq M ℓ c b hb hmono hunion hA hB j h
  have hbiUnion_E : (⋃ h ∈ Lf, colorClass M ℓ h) = M.E := by
    ext e; simp only [mem_iUnion, mem_colorClass_iff]
    exact ⟨fun ⟨_, _, heE, _⟩ ↦ heE,
      fun heE ↦ ⟨ℓ e, hL_fin.mem_toFinset.mpr ⟨e, heE, rfl⟩, heE, rfl⟩⟩
  have hsum_color : ∑ h ∈ Lf, (colorClass M ℓ h).ncard = 2 * r := by
    rw [← sum_ncard_biUnion_disjoint Lf (colorClass M ℓ)
      (fun h _ ↦ colorClass_finite M ℓ h) (fun h₁ _ h₂ _ hne ↦ disjoint_colorClass M ℓ hne),
      hbiUnion_E, ← hunion, ncard_union_eq hdisj hA_fin hB_fin, hA_base.ncard_eq_rank,
      hB_base.ncard_eq_rank, two_mul]
  have hsum_H : ∑ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ) = 2 * (r : ℤ) := by
    calc (∑ j : Fin r, ((closureLabels M ℓ c b j).ncard : ℤ))
        = ∑ j : Fin r, ∑ h ∈ Lf, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ hH_count j
      _ = ∑ h ∈ Lf, ∑ j : Fin r, if h ∈ closureLabels M ℓ c b j then (1 : ℤ) else 0 :=
            Finset.sum_comm
      _ = ∑ h ∈ Lf, ((colorClass M ℓ h).ncard : ℤ) :=
            Finset.sum_congr rfl fun h _ ↦ (htel_h h).symm
      _ = ((∑ h ∈ Lf, (colorClass M ℓ h).ncard : ℕ) : ℤ) := by simp_rw [← Nat.cast_sum]
      _ = 2 * (r : ℤ) := by rw [hsum_color]; push_cast; rfl
  have hks := ncard_boundedCostBaseLabels_ge_sum_closureLabels ℓ c hB b hb
  rw [hsum_H] at hks; change r + 1 ≤ (boundedCostBaseLabels M ℓ c (setSum c B)).ncard; omega

/-! ### 4. Proof of the Proximity Theorem and Target-Label Corollaries -/

/-- **Weighted Proximity Theorem**: for any finite matroid `M`, finite forbidden label set
`F : Set G` in an additive commutative group `G`, labeling `ℓ : α → G`, cost function `c : α → ℝ`,
and minimum-cost base `A` of `M`, if an `F`-avoiding base of `M` exists, then there exists a
minimum-cost `F`-avoiding base `B` of `M` within exchange distance `baseDist A B ≤ F.ncard`. -/
theorem proximity {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    {F : Set G} (hF : F.Finite) (ℓ : α → G) (c : α → ℝ) {A : Set α}
    (hA : IsMinCostBase M c A) (hex : ∃ B₀, IsAvoidingBase M ℓ F B₀) :
    ∃ B, IsMinCostAvoidingBase M ℓ c F B ∧ baseDist A B ≤ F.ncard := by
  classical
  obtain ⟨B₁, hB₁⟩ := exists_isMinCostAvoidingBase M ℓ c F hex
  have hS_fin : {B : Set α | IsMinCostAvoidingBase M ℓ c F B}.Finite :=
    M.ground_finite.finite_subsets.subset fun B hB ↦
      (isAvoidingBase_iff.mp (isMinCostAvoidingBase_iff.mp hB).1).1.subset_ground
  obtain ⟨B, hBs, hdist_min⟩ :=
    Finset.exists_min_image hS_fin.toFinset (baseDist A) ⟨B₁, hS_fin.mem_toFinset.mpr hB₁⟩
  have hB_opt : IsMinCostAvoidingBase M ℓ c F B := hS_fin.mem_toFinset.mp hBs
  have hB_dist : ∀ B₂, IsMinCostAvoidingBase M ℓ c F B₂ → baseDist A B ≤ baseDist A B₂ :=
    fun B₂ hB₂ ↦ hdist_min B₂ (hS_fin.mem_toFinset.mpr hB₂)
  refine ⟨B, hB_opt, ?_⟩
  obtain ⟨hA_base, hA_min⟩ := isMinCostBase_iff.mp hA
  obtain ⟨hB_av, hB_min⟩ := isMinCostAvoidingBase_iff.mp hB_opt
  obtain ⟨hB_base, hB_notF⟩ := isAvoidingBase_iff.mp hB_av
  let J := A ∩ B; let A' := A \ B; let B' := B \ A
  let _ : (M ↾ (A ∪ B)).Finite :=
    ⟨M.set_finite (A ∪ B) (union_subset hA_base.subset_ground hB_base.subset_ground)⟩
  let N : Matroid α := (M ↾ (A ∪ B)) ／ J
  have hJ_fin : J.Finite := M.set_finite J (inter_subset_left.trans hA_base.subset_ground)
  have hA'_fin : A'.Finite := M.set_finite A' (sdiff_subset.trans hA_base.subset_ground)
  have hB'_fin : B'.Finite := M.set_finite B' (sdiff_subset.trans hB_base.subset_ground)
  have hN_union : A' ∪ B' = N.E := by
    change (A \ B) ∪ (B \ A) = ((M ↾ (A ∪ B)) ／ (A ∩ B)).E
    rw [contract_ground, restrict_ground_eq]; ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]
    tauto
  have hA'_N : N.IsBase A' :=
    (restrict_union_contract_inter_isBase_iff hA_base hB_base).mpr
      ⟨subset_union_left, by rwa [sdiff_union_inter]⟩
  have hB'_N : N.IsBase B' :=
    (restrict_union_contract_inter_isBase_iff hA_base hB_base).mpr
      ⟨subset_union_right, by rwa [inter_comm, sdiff_union_inter]⟩
  have hA'_min : IsMinCostBase N c A' := by
    rw [isMinCostBase_iff]; refine ⟨hA'_N, fun D hD_N ↦ ?_⟩
    obtain ⟨hD_sub, hDJ_base⟩ := (restrict_union_contract_inter_isBase_iff hA_base hB_base).mp hD_N
    have hdj_DJ : Disjoint D J := disjoint_left.mpr fun x hxD hxJ ↦
      (hD_sub hxD).elim (fun h ↦ h.2 hxJ.2) (fun h ↦ h.2 hxJ.1)
    have hle := hA_min (D ∪ J) hDJ_base
    have hdj_A'J : Disjoint A' J := disjoint_of_subset_right inter_subset_right disjoint_sdiff_left
    rw [← sdiff_union_inter A B, setSum_union_disjoint c hA'_fin hJ_fin hdj_A'J,
      setSum_union_disjoint c ((hA'_fin.union hB'_fin).subset hD_sub) hJ_fin hdj_DJ] at hle
    exact le_of_add_le_add_right hle
  let F' : Set G := (fun x ↦ x - setSum ℓ J) '' F
  have hF'_fin : F'.Finite := hF.image _
  have hF'_card : F'.ncard = F.ncard := ncard_image_of_injective F sub_left_injective
  have hmem_F'_iff : ∀ g : G, g ∈ F' ↔ g + setSum ℓ J ∈ F := fun g ↦ by
    simp only [F', mem_image]
    exact ⟨fun ⟨x, hxF, hxg⟩ ↦ by rwa [← hxg, sub_add_cancel],
      fun hgF ↦ ⟨g + setSum ℓ J, hgF, add_sub_cancel_right g _⟩⟩
  have hdj_B'J : Disjoint B' J := disjoint_of_subset_right inter_subset_left disjoint_sdiff_left
  have hB_split : B' ∪ J = B := by
    change (B \ A) ∪ (A ∩ B) = B; rw [inter_comm]; exact sdiff_union_inter B A
  have hB'_av : IsAvoidingBase N ℓ F' B' := by
    rw [isAvoidingBase_iff, hmem_F'_iff, ← setSum_union_disjoint ℓ hB'_fin hJ_fin hdj_B'J, hB_split]
    exact ⟨hB'_N, hB_notF⟩
  have hB'_uniq_F' : IsUniqueMinCostAvoidingBase N ℓ c F' B' := by
    rw [isUniqueMinCostAvoidingBase_iff_forall_le]; refine ⟨hB'_av, fun D hD_av hcD ↦ ?_⟩
    obtain ⟨hD_N, hD_notF'⟩ := isAvoidingBase_iff.mp hD_av
    obtain ⟨hD_sub, hDJ_base⟩ := (restrict_union_contract_inter_isBase_iff hA_base hB_base).mp hD_N
    have hdj_DJ : Disjoint D J := disjoint_left.mpr fun x hxD hxJ ↦
      (hD_sub hxD).elim (fun h ↦ h.2 hxJ.2) (fun h ↦ h.2 hxJ.1)
    have hD_fin : D.Finite := (hA'_fin.union hB'_fin).subset hD_sub
    have hDJ_notF : setSum ℓ (D ∪ J) ∉ F := by
      rw [setSum_union_disjoint ℓ hD_fin hJ_fin hdj_DJ, ← hmem_F'_iff]; exact hD_notF'
    have hcDJ : setSum c (D ∪ J) ≤ setSum c B := by
      rw [← hB_split, setSum_union_disjoint c hD_fin hJ_fin hdj_DJ,
        setSum_union_disjoint c hB'_fin hJ_fin hdj_B'J]
      exact add_le_add (le_of_eq_of_le rfl hcD) le_rfl
    have hdist_le : baseDist A B ≤ baseDist A (D ∪ J) := hB_dist (D ∪ J) <|
      isMinCostAvoidingBase_iff.mpr
        ⟨isAvoidingBase_iff.mpr ⟨hDJ_base, hDJ_notF⟩, fun B₃ hB₃ ↦ hcDJ.trans (hB_min B₃ hB₃)⟩
    have hsdiff_eq : A \ (D ∪ J) = A' \ D := by
      ext x; simp only [A', J, mem_sdiff, mem_union, mem_inter_iff]; tauto
    rw [baseDist_def, baseDist_def, hsdiff_eq] at hdist_le
    have hdj_A'D : Disjoint A' D :=
      sdiff_eq_left.mp (eq_of_subset_of_ncard_le sdiff_subset hdist_le hA'_fin)
    exact hD_N.eq_of_subset_isBase hB'_N fun x hxD ↦
      (hD_sub hxD).elim (fun hxA' ↦ (hdj_A'D.le_bot ⟨hxA', hxD⟩).elim) id
  have hblock := weighted_counting_block N ℓ c disjoint_sdiff_sdiff hN_union hA'_min
    hB'_uniq_F'.isUniqueMinCostLabelBase
  have hsub_F' : boundedCostBaseLabels N ℓ c (setSum c B') ⊆ insert (setSum ℓ B') F' := by
    rintro g ⟨D, hD_N, hcD, rfl⟩
    by_cases hgF' : setSum ℓ D ∈ F'
    · exact mem_insert_of_mem _ hgF'
    · have hD_eq : D = B' := (isUniqueMinCostAvoidingBase_iff_forall_le.mp hB'_uniq_F').2 D
        (isAvoidingBase_iff.mpr ⟨hD_N, hgF'⟩) hcD
      exact hD_eq ▸ mem_insert _ _
  have hcard_upper : (boundedCostBaseLabels N ℓ c (setSum c B')).ncard ≤ F.ncard + 1 :=
    (ncard_le_ncard hsub_F' (hF'_fin.insert _)).trans
      ((ncard_insert_le _ _).trans_eq (by rw [hF'_card]))
  have hrank_N : N.rank = baseDist A B := by rw [← hA'_N.ncard_eq_rank, baseDist_def]
  change N.rank + 1 ≤ (boundedCostBaseLabels N ℓ c (setSum c B')).ncard at hblock; omega

/-- `Finset` specialization of the **Weighted Proximity Theorem**: if an `(F : Set G)`-avoiding
base of `M` exists, then every minimum-cost base `A` of `M` has a minimum-cost `F`-avoiding base
`B` within distance `baseDist A B ≤ F.card`. -/
theorem proximity_finset {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (F : Finset G) (ℓ : α → G) (c : α → ℝ) {A : Set α}
    (hA : IsMinCostBase M c A) (hex : ∃ B₀, IsAvoidingBase M ℓ (F : Set G) B₀) :
    ∃ B, IsMinCostAvoidingBase M ℓ c (F : Set G) B ∧ baseDist A B ≤ F.card := by
  obtain ⟨B, hB, hdist⟩ := proximity M F.finite_toSet ℓ c hA hex
  rw [ncard_coe_finset] at hdist; exact ⟨B, hB, hdist⟩

/-- **Unweighted Proximity Theorem**: for any finite matroid `M`, finite forbidden set `F : Set G`,
and base `A` of `M`, if an `F`-avoiding base of `M` exists, then there exists an `F`-avoiding base
`B` of `M` with `baseDist A B ≤ F.ncard`. -/
theorem unweighted_proximity {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    {F : Set G} (hF : F.Finite) (ℓ : α → G) {A : Set α}
    (hA : M.IsBase A) (hex : ∃ B₀, IsAvoidingBase M ℓ F B₀) :
    ∃ B, IsAvoidingBase M ℓ F B ∧ baseDist A B ≤ F.ncard := by
  have hA0 : IsMinCostBase M 0 A := isMinCostBase_iff.mpr ⟨hA, fun A' _ ↦ by
    change setSum (fun _ ↦ (0 : ℝ)) A ≤ setSum (fun _ ↦ (0 : ℝ)) A'
    simp only [setSum_zero, le_rfl]⟩
  obtain ⟨B, hB, hdist⟩ := proximity M hF ℓ 0 hA0 hex
  exact ⟨B, (isMinCostAvoidingBase_iff.mp hB).1, hdist⟩

/-- **Weighted Target-Label Proximity Corollary** (Liu–Xu conjecture in full weighted generality):
over a finite abelian group `G`, for every attainable target label `g : G` and every minimum-cost
base `A` of `M`, there exists a minimum-cost `g`-base `B` of `M` satisfying
`baseDist A B ≤ Nat.card G - 1`. -/
theorem proximity_target_label {α G : Type*} [AddCommGroup G] [Finite G]
    (M : Matroid α) [M.Finite] (ℓ : α → G) (c : α → ℝ) (g : G) {A : Set α}
    (hA : IsMinCostBase M c A) (hex : ∃ B₀, IsLabelBase M ℓ g B₀) :
    ∃ B, IsMinCostLabelBase M ℓ c g B ∧ baseDist A B ≤ Nat.card G - 1 := by
  let F : Set G := ({g} : Set G)ᶜ
  have hav_iff : ∀ B' : Set α, IsAvoidingBase M ℓ F B' ↔ IsLabelBase M ℓ g B' := fun B' ↦ by
    simp [F, isAvoidingBase_iff, isLabelBase_iff]
  have hmin_iff : ∀ B' : Set α,
      IsMinCostAvoidingBase M ℓ c F B' ↔ IsMinCostLabelBase M ℓ c g B' := fun B' ↦ by
    simp only [isMinCostAvoidingBase_iff, isMinCostLabelBase_iff, hav_iff]
  obtain ⟨B₀, hB₀⟩ := hex
  obtain ⟨B, hB, hdist⟩ := proximity M (Set.toFinite F) ℓ c hA ⟨B₀, (hav_iff B₀).mpr hB₀⟩
  have hF_card : F.ncard = Nat.card G - 1 := by
    have h1 := ncard_sdiff_singleton_add_one (mem_univ g) Set.finite_univ
    rw [ncard_univ, ← compl_eq_univ_sdiff] at h1; change F.ncard + 1 = Nat.card G at h1; omega
  rw [hF_card] at hdist; exact ⟨B, (hmin_iff B).mp hB, hdist⟩

/-- **Unweighted Target-Label Proximity Corollary** (Liu–Xu): over a finite abelian group `G`, for
every attainable target label `g : G` and every base `A` of `M`, there exists a `g`-base `B` of `M`
satisfying `baseDist A B ≤ Nat.card G - 1`. -/
theorem unweighted_proximity_target_label {α G : Type*} [AddCommGroup G] [Finite G]
    (M : Matroid α) [M.Finite] (ℓ : α → G) (g : G) {A : Set α}
    (hA : M.IsBase A) (hex : ∃ B₀, IsLabelBase M ℓ g B₀) :
    ∃ B, IsLabelBase M ℓ g B ∧ baseDist A B ≤ Nat.card G - 1 := by
  have hA0 : IsMinCostBase M 0 A := isMinCostBase_iff.mpr ⟨hA, fun A' _ ↦ by
    change setSum (fun _ ↦ (0 : ℝ)) A ≤ setSum (fun _ ↦ (0 : ℝ)) A'
    simp only [setSum_zero, le_rfl]⟩
  obtain ⟨B, hB, hdist⟩ := proximity_target_label M ℓ 0 g hA0 hex
  exact ⟨B, (isMinCostLabelBase_iff.mp hB).1, hdist⟩

/-! ### 5. Sharpness and Non-Vacuity Witness on Rank-`r` Partition Matroids -/

/-- Two-element partition blocks `P_i = {(i, false), (i, true)}` on `Fin r × Bool`. -/
def sharpnessBlocks (r : ℕ) (i : Fin r) : Set (Fin r × Bool) := {p | p.1 = i}

/-- The blocks `sharpnessBlocks r` are pairwise disjoint across `Fin r`. -/
theorem pairwiseDisjoint_sharpnessBlocks (r : ℕ) : Pairwise (Disjoint on sharpnessBlocks r) :=
  fun _ _ hij ↦ disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)

/-- Rank-`r` unit-capacity partition matroid on `Fin r × Bool` with blocks
`{(i, false), (i, true)}`. -/
def sharpnessMatroid (r : ℕ) : Matroid (Fin r × Bool) :=
  Matroid.partitionMatroid Set.univ (sharpnessBlocks r) (fun _ ↦ 1)
    (pairwiseDisjoint_sharpnessBlocks r)

/-- For every `r : ℕ`, `sharpnessMatroid r` is a finite matroid. -/
instance instFiniteSharpnessMatroid (r : ℕ) : (sharpnessMatroid r).Finite := ⟨Set.toFinite _⟩

/-- Reference base `A₀ = {(i, false) | i : Fin r}` of `sharpnessMatroid r`. -/
def sharpnessBaseFalse (r : ℕ) : Set (Fin r × Bool) := {p | p.2 = false}

/-- All-ones base `B_all = {(i, true) | i : Fin r}` of `sharpnessMatroid r`. -/
def sharpnessBaseTrue (r : ℕ) : Set (Fin r × Bool) := {p | p.2 = true}

/-- Threshold base choosing `(i, true)` on the first `k` coordinates and `(i, false)` on the
remaining `r - k` coordinates. -/
def sharpnessBaseThreshold (r k : ℕ) : Set (Fin r × Bool) :=
  {p | (p.1.val < k ∧ p.2 = true) ∨ (k ≤ p.1.val ∧ p.2 = false)}

/-- Zero-one `ℤ`-labeling `(i, false) ↦ 0`, `(i, true) ↦ 1` on `Fin r × Bool`. -/
def sharpnessLabel (r : ℕ) (p : Fin r × Bool) : ℤ := if p.2 = true then 1 else 0

/-- Forbidden label set `F = {0, 1, ..., k - 1} ⊆ ℤ` of cardinality `k`. -/
def sharpnessForbidden (k : ℕ) : Set ℤ :=
  (((Finset.range k).image Nat.cast : Finset ℤ) : Set ℤ)

/-- Characterization of bases of `sharpnessMatroid r`: a subset `B` is a base if and only if it
picks exactly one element `(i, b)` from each block `i : Fin r`. -/
theorem sharpnessMatroid_isBase_iff (r : ℕ) {B : Set (Fin r × Bool)} :
    (sharpnessMatroid r).IsBase B ↔ ∀ i : Fin r, ∃! b : Bool, (i, b) ∈ B := by
  have hcov : (Set.univ : Set (Fin r × Bool)) ⊆ ⋃ i : Fin r, sharpnessBlocks r i :=
    fun p _ ↦ mem_iUnion.mpr ⟨p.1, rfl⟩
  have hind_iff : ∀ I : Set (Fin r × Bool),
      (sharpnessMatroid r).Indep I ↔ ∀ i : Fin r, (I ∩ sharpnessBlocks r i).encard ≤ 1 := fun I ↦ by
    rw [sharpnessMatroid, Matroid.partitionMatroid_indep_iff_of_subset hcov, Nat.cast_one]
    exact ⟨And.right, fun h ↦ ⟨subset_univ I, h⟩⟩
  rw [isBase_iff_maximal_indep, maximal_subset_iff, hind_iff]
  constructor
  · rintro ⟨hcap, hmax⟩ i
    have huniq : ∀ b₁ b₂ : Bool, (i, b₁) ∈ B → (i, b₂) ∈ B → b₁ = b₂ := fun b₁ b₂ hb₁ hb₂ ↦
      (Prod.mk.inj ((encard_le_one_iff.mp (hcap i)) (i, b₁) (i, b₂) ⟨hb₁, rfl⟩ ⟨hb₂, rfl⟩)).2
    have hex : ∃ b : Bool, (i, b) ∈ B := by
      by_contra! hno
      have hins_ind : (sharpnessMatroid r).Indep (insert (i, false) B) := by
        rw [hind_iff]; intro j; by_cases hji : j = i
        · have heq : insert (i, false) B ∩ sharpnessBlocks r j = {(i, false)} := by
            ext ⟨m, b⟩; simp only [sharpnessBlocks, mem_inter_iff, mem_insert_iff, Prod.mk.injEq,
              mem_ofPred_eq, mem_singleton_iff]
            exact ⟨fun ⟨hmb, hmj⟩ ↦ hmb.elim id fun hbB ↦ (hno b (hji ▸ hmj ▸ hbB)).elim,
              fun h ↦ ⟨Or.inl h, h.1.trans hji.symm⟩⟩
          rw [heq, encard_singleton]
        · have heq : insert (i, false) B ∩ sharpnessBlocks r j = B ∩ sharpnessBlocks r j := by
            ext ⟨m, b⟩; simp only [sharpnessBlocks, mem_inter_iff, mem_insert_iff,
              Prod.mk.injEq, mem_ofPred_eq]
            exact ⟨fun ⟨hmb, hmj⟩ ↦ ⟨hmb.resolve_left fun h ↦ hji (hmj.symm.trans h.1), hmj⟩,
              fun ⟨hbB, hmj⟩ ↦ ⟨Or.inr hbB, hmj⟩⟩
          rw [heq]; exact hcap j
      exact hno false (hmax hins_ind (subset_insert (i, false) B) ▸ mem_insert (i, false) B)
    obtain ⟨b₀, hb₀⟩ := hex; exact ⟨b₀, hb₀, fun b hb ↦ huniq b b₀ hb hb₀⟩
  · intro hall
    have hcap : ∀ i : Fin r, (B ∩ sharpnessBlocks r i).encard ≤ 1 := fun i ↦ by
      rw [encard_le_one_iff]; rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ⟨hb₁, hi₁⟩ ⟨hb₂, hi₂⟩
      change i₁ = i at hi₁; change i₂ = i at hi₂; subst hi₁; subst hi₂
      obtain ⟨b₀, _, huniq⟩ := hall i₂
      exact Prod.ext rfl ((huniq b₁ hb₁).trans (huniq b₂ hb₂).symm)
    refine ⟨hcap, fun J hJ hBJ ↦ Set.Subset.antisymm hBJ ?_⟩
    rw [hind_iff] at hJ; rintro ⟨i, b⟩ hibJ; obtain ⟨b₀, hb₀B, _⟩ := hall i
    exact (encard_le_one_iff.mp (hJ i)) (i, b) (i, b₀) ⟨hibJ, rfl⟩ ⟨hBJ hb₀B, rfl⟩ ▸ hb₀B

/-- The rank of `sharpnessMatroid r` equals `r`. -/
theorem sharpnessMatroid_rank (r : ℕ) : (sharpnessMatroid r).rank = r := by
  have hA₀ : (sharpnessMatroid r).IsBase (sharpnessBaseFalse r) :=
    (sharpnessMatroid_isBase_iff r).mpr fun i ↦ ⟨false, rfl, fun _ hb ↦ hb⟩
  have hEq : sharpnessBaseFalse r = (fun i : Fin r ↦ (i, false)) '' Set.univ := by
    ext ⟨i, b⟩; simp only [sharpnessBaseFalse, mem_ofPred_eq, mem_image, mem_univ,
      true_and, Prod.mk.injEq]
    exact ⟨fun hb ↦ ⟨i, rfl, hb.symm⟩, fun ⟨_, _, hb⟩ ↦ hb.symm⟩
  rw [← hA₀.ncard_eq_rank, hEq, ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    ncard_univ, Nat.card_fin]

/-- For every base `B` of `sharpnessMatroid r`, its `ℤ`-label sum `setSum (sharpnessLabel r) B`
equals the exchange distance `(baseDist (sharpnessBaseFalse r) B : ℤ)`. -/
theorem setSum_sharpnessLabel_eq_baseDist (r : ℕ) {B : Set (Fin r × Bool)}
    (hB : (sharpnessMatroid r).IsBase B) :
    setSum (sharpnessLabel r) B = (baseDist (sharpnessBaseFalse r) B : ℤ) := by
  have hall := (sharpnessMatroid_isBase_iff r).mp hB
  let TB : Set (Fin r) := {i : Fin r | (i, true) ∈ B}
  have hfalse_iff : ∀ i : Fin r, (i, false) ∉ B ↔ i ∈ TB := fun i ↦ by
    obtain ⟨b₀, hb₀, huniq⟩ := hall i; cases b₀ with
    | false => exact ⟨fun h ↦ (h hb₀).elim, fun htrue _ ↦ Bool.noConfusion (huniq true htrue)⟩
    | true => exact ⟨fun _ ↦ hb₀, fun _ hfalse ↦ Bool.noConfusion (huniq false hfalse)⟩
  have hsdiff_eq : sharpnessBaseFalse r \ B = (fun i : Fin r ↦ (i, false)) '' TB := by
    ext ⟨i, b⟩; simp only [sharpnessBaseFalse, mem_sdiff, mem_ofPred_eq, mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hb, hnotB⟩ ↦ ⟨i, (hfalse_iff i).mp (hb ▸ hnotB), rfl, hb.symm⟩,
      fun ⟨j, hjTB, hji, hbf⟩ ↦ ⟨hbf.symm, hji ▸ hbf ▸ (hfalse_iff j).mpr hjTB⟩⟩
  have hdist_eq : baseDist (sharpnessBaseFalse r) B = TB.ncard := by
    rw [baseDist_def, hsdiff_eq, ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
  let Btrue : Set (Fin r × Bool) := {p ∈ B | p.2 = true}
  let Bfalse : Set (Fin r × Bool) := {p ∈ B | p.2 = false}
  have hB_union : B = Btrue ∪ Bfalse := by ext ⟨i, b⟩; cases b <;> simp [Btrue, Bfalse]
  have hdj : Disjoint Btrue Bfalse :=
    disjoint_left.mpr fun _ ht hf ↦ Bool.noConfusion (ht.2.symm.trans hf.2)
  have hBtrue_eq : Btrue = (fun i : Fin r ↦ (i, true)) '' TB := by
    ext ⟨i, b⟩; simp only [Btrue, TB, mem_ofPred_eq, mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hbB, hbt⟩ ↦ ⟨i, hbt ▸ hbB, rfl, hbt.symm⟩,
      fun ⟨j, hjB, hji, hbt⟩ ↦ ⟨hji ▸ hbt ▸ hjB, hbt.symm⟩⟩
  have hsum_false : setSum (sharpnessLabel r) Bfalse = 0 :=
    setSum_eq_zero_of_forall_eq_zero fun p hp ↦ by simp [sharpnessLabel, hp.2]
  have hsum_true : setSum (sharpnessLabel r) Btrue = (TB.ncard : ℤ) := by
    classical
    have hTB_fin : TB.Finite := Set.toFinite TB
    have hinj_t : Function.Injective (fun i : Fin r ↦ (i, true)) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hBtrue_eq, setSum_image _ hinj_t.injOn, setSum_eq_sum_toFinset _ hTB_fin]
    simp only [sharpnessLabel, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one,
      ncard_eq_toFinset_card _ hTB_fin]
  rw [hdist_eq, hB_union, setSum_union_disjoint _ (Set.toFinite _) (Set.toFinite _) hdj,
    hsum_true, hsum_false, add_zero]

/-- `sharpnessBaseFalse r` is a minimum-cost base of `sharpnessMatroid r` under zero cost. -/
theorem isMinCostBase_sharpnessBaseFalse (r : ℕ) :
    IsMinCostBase (sharpnessMatroid r) 0 (sharpnessBaseFalse r) :=
  isMinCostBase_iff.mpr ⟨(sharpnessMatroid_isBase_iff r).mpr fun i ↦ ⟨false, rfl, fun _ hb ↦ hb⟩,
    fun A' _ ↦ by
      change setSum (fun _ ↦ (0 : ℝ)) (sharpnessBaseFalse r) ≤ setSum (fun _ ↦ (0 : ℝ)) A'
      simp only [setSum_zero, le_rfl]⟩

/-- Whenever `k ≤ r`, `sharpnessBaseTrue r` is a `sharpnessForbidden k`-avoiding base of
`sharpnessMatroid r`. -/
theorem isAvoidingBase_sharpnessBaseTrue {r k : ℕ} (hkr : k ≤ r) :
    IsAvoidingBase (sharpnessMatroid r) (sharpnessLabel r) (sharpnessForbidden k)
      (sharpnessBaseTrue r) := by
  have hbase : (sharpnessMatroid r).IsBase (sharpnessBaseTrue r) :=
    (sharpnessMatroid_isBase_iff r).mpr fun i ↦ ⟨true, rfl, fun _ hb ↦ hb⟩
  have hsdiff : sharpnessBaseFalse r \ sharpnessBaseTrue r = sharpnessBaseFalse r := by
    ext ⟨i, b⟩; cases b <;> simp [sharpnessBaseFalse, sharpnessBaseTrue]
  have hdist : baseDist (sharpnessBaseFalse r) (sharpnessBaseTrue r) = r := by
    have hA₀ := (isMinCostBase_iff.mp (isMinCostBase_sharpnessBaseFalse r)).1
    rw [baseDist_def, hsdiff, hA₀.ncard_eq_rank, sharpnessMatroid_rank]
  rw [isAvoidingBase_iff, setSum_sharpnessLabel_eq_baseDist r hbase, hdist]
  refine ⟨hbase, ?_⟩
  simp only [sharpnessForbidden, Finset.mem_coe, Finset.mem_image, Finset.mem_range, not_exists,
    not_and]
  intro m hm hmr; omega

/-- Whenever `k ≤ r`, `sharpnessBaseThreshold r k` has exchange distance `k` from
`sharpnessBaseFalse r`. -/
theorem baseDist_sharpnessBaseThreshold_eq {r k : ℕ} (hkr : k ≤ r) :
    baseDist (sharpnessBaseFalse r) (sharpnessBaseThreshold r k) = k := by
  let f : Fin k → Fin r × Bool := fun j ↦ ⟨⟨j.val, j.isLt.trans_le hkr⟩, false⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Fin.ext (Fin.mk.inj (Prod.mk.inj h).1)
  have hsdiff : sharpnessBaseFalse r \ sharpnessBaseThreshold r k = Set.range f := by
    ext ⟨i, b⟩; simp only [sharpnessBaseFalse, sharpnessBaseThreshold, f, mem_sdiff, mem_ofPred_eq,
      mem_range, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨rfl, hnot⟩
      exact ⟨⟨i.val, Nat.lt_of_not_ge fun hge ↦ hnot (Or.inr ⟨hge, rfl⟩)⟩, rfl, rfl⟩
    · rintro ⟨j, _, rfl⟩; refine ⟨rfl, ?_⟩
      rintro (⟨_, htf⟩ | ⟨hge, _⟩)
      · exact Bool.noConfusion htf
      · omega
  rw [baseDist_def, hsdiff, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

/-- Whenever `k ≤ r`, `sharpnessBaseThreshold r k` is a minimum-cost `sharpnessForbidden k`-avoiding
base of `sharpnessMatroid r` under zero cost. -/
theorem isMinCostAvoidingBase_sharpnessBaseThreshold {r k : ℕ} (hkr : k ≤ r) :
    IsMinCostAvoidingBase (sharpnessMatroid r) (sharpnessLabel r) 0 (sharpnessForbidden k)
      (sharpnessBaseThreshold r k) := by
  have hbase : (sharpnessMatroid r).IsBase (sharpnessBaseThreshold r k) := by
    rw [sharpnessMatroid_isBase_iff]; intro i; by_cases hik : i.val < k
    · exact ⟨true, Or.inl ⟨hik, rfl⟩,
        fun b hb ↦ hb.elim And.right fun ⟨hge, _⟩ ↦ (not_lt_of_ge hge hik).elim⟩
    · exact ⟨false, Or.inr ⟨Nat.le_of_not_lt hik, rfl⟩,
        fun b hb ↦ hb.elim (fun ⟨hlt, _⟩ ↦ (hik hlt).elim) And.right⟩
  have hnotF : setSum (sharpnessLabel r) (sharpnessBaseThreshold r k) ∉ sharpnessForbidden k := by
    rw [setSum_sharpnessLabel_eq_baseDist r hbase, baseDist_sharpnessBaseThreshold_eq hkr]
    simp only [sharpnessForbidden, Finset.mem_coe, Finset.mem_image, Finset.mem_range, not_exists,
      not_and]
    intro m hm hmk; omega
  rw [isMinCostAvoidingBase_iff]; refine ⟨isAvoidingBase_iff.mpr ⟨hbase, hnotF⟩, fun B' _ ↦ ?_⟩
  change setSum (fun _ ↦ (0 : ℝ)) (sharpnessBaseThreshold r k) ≤ setSum (fun _ ↦ (0 : ℝ)) B'
  simp only [setSum_zero, le_rfl]

/-- The forbidden set `sharpnessForbidden k` is finite and has cardinality `k`. -/
@[simp] theorem ncard_sharpnessForbidden (k : ℕ) : (sharpnessForbidden k).ncard = k := by
  rw [sharpnessForbidden, ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range]

/-- **Sharpness Lower Bound**: for every `sharpnessForbidden k`-avoiding base `B` of
`sharpnessMatroid r`, `k ≤ baseDist (sharpnessBaseFalse r) B`. -/
theorem le_baseDist_of_isAvoidingBase_sharpnessMatroid {r k : ℕ} {B : Set (Fin r × Bool)}
    (hB : IsAvoidingBase (sharpnessMatroid r) (sharpnessLabel r) (sharpnessForbidden k) B) :
    k ≤ baseDist (sharpnessBaseFalse r) B := by
  obtain ⟨hbase, hnotF⟩ := isAvoidingBase_iff.mp hB
  rw [setSum_sharpnessLabel_eq_baseDist r hbase] at hnotF
  by_contra! hlt; apply hnotF
  simp only [sharpnessForbidden, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
  exact ⟨baseDist (sharpnessBaseFalse r) B, hlt, rfl⟩

/-- Combined non-vacuity and exact-sharpness witness for the **Proximity Theorem**: for any `r : ℕ`
and `k ≤ r`, `(sharpnessMatroid r, sharpnessLabel r, 0, sharpnessForbidden k)` satisfies all
hypotheses of `proximity`, every `F`-avoiding base has distance at least `k = F.ncard` from
`sharpnessBaseFalse r`, and `sharpnessBaseThreshold r k` attains distance `k` with equality. -/
theorem proximity_sharpness_witness {r k : ℕ} (hkr : k ≤ r) :
    IsMinCostBase (sharpnessMatroid r) 0 (sharpnessBaseFalse r) ∧
      (sharpnessForbidden k).Finite ∧ (sharpnessForbidden k).ncard = k ∧
      IsMinCostAvoidingBase (sharpnessMatroid r) (sharpnessLabel r) 0 (sharpnessForbidden k)
        (sharpnessBaseThreshold r k) ∧
      baseDist (sharpnessBaseFalse r) (sharpnessBaseThreshold r k) =
        (sharpnessForbidden k).ncard ∧
      ∀ B, IsAvoidingBase (sharpnessMatroid r) (sharpnessLabel r) (sharpnessForbidden k) B →
        (sharpnessForbidden k).ncard ≤ baseDist (sharpnessBaseFalse r) B := by
  refine ⟨isMinCostBase_sharpnessBaseFalse r, Finset.finite_toSet _,
    ncard_sharpnessForbidden k, isMinCostAvoidingBase_sharpnessBaseThreshold hkr, ?_, ?_⟩
  · rw [baseDist_sharpnessBaseThreshold_eq hkr, ncard_sharpnessForbidden]
  · intro B hB; rw [ncard_sharpnessForbidden]
    exact le_baseDist_of_isAvoidingBase_sharpnessMatroid hB

/-- Concrete rank-`3`, `|F| = 2` sharpness instance witnessing non-vacuous attainment
`baseDist = 2` in the Proximity Theorem. -/
theorem proximity_sharpness_three_two :
    IsMinCostBase (sharpnessMatroid 3) 0 (sharpnessBaseFalse 3) ∧
      IsAvoidingBase (sharpnessMatroid 3) (sharpnessLabel 3) (sharpnessForbidden 2)
        (sharpnessBaseTrue 3) ∧
      (sharpnessForbidden 2).ncard = 2 ∧
      ∀ B, IsAvoidingBase (sharpnessMatroid 3) (sharpnessLabel 3) (sharpnessForbidden 2) B →
        2 ≤ baseDist (sharpnessBaseFalse 3) B :=
  ⟨isMinCostBase_sharpnessBaseFalse 3, isAvoidingBase_sharpnessBaseTrue (by decide : 2 ≤ 3),
    ncard_sharpnessForbidden 2, fun _ hB ↦ le_baseDist_of_isAvoidingBase_sharpnessMatroid hB⟩

end Papers.arxiv_2610_32798
