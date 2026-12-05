module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chang, Hong Liu, Miao Liu, "A sharp
   $p$-biased product bound for $r$-cross-intersecting families", arXiv:2606.15618 (v1),
   https://arxiv.org/abs/2606.15618v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15618.ExtremalProduct
public import Papers.arxiv_2606_15618.ProductStability
public import Mathlib.Order.LiminfLimsup

import PaperLib.Combinatorics.SetFamily.Sperner
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SetFamily.Shadow

/-!
# Biased-to-Uniform Product Bounds and Stability for Cross-Intersecting Families

This module formalizes the biased-to-uniform consequences in Section 5.1 of `arXiv:2606.15618v1`,
deriving the asymptotic Frankl–Tokushige uniform product bound and uniform star stability directly
from the $p$-biased product bound (`prod_pBiasedMeasure_le_pow`) and $p$-biased product stability
theorem (`prod_pBiasedMeasure_stability`):

1. **Uniform $1$-stars (`uniformStarFinset`)**: the $k$-uniform principal star
   $\mathcal{S}_j^{(k)} = \{A \in \binom{X}{k} \mid j \in A\}$, its cardinality
   $\binom{|X| - 1}{k - 1}$, and its uniform density $k / |X|$.
2. **Local LYM up-closure bridge**: normalized-density monotonicity across slices of the upper
   closure (`card_div_choose_le_upperClosure_slice`) and the $p$-biased lower bound
   `(|\mathcal{A}| / \binom{|X|}{k}) \mu_p(\{A \mid |A| \ge k\}) \le \mu_p(\mathcal{A}^\uparrow)$
   (`pBiasedMeasure_upperClosure_ge_of_sized`).
3. **Asymptotic uniform product bound (`uniform_prod_limsup_le`)**: for $r \ge 2$ and
   $k(n) / n \to \alpha \in (0, (r - 1)/r)$, any $r$-cross-intersecting $k(n)$-uniform tuple
   satisfies $\limsup_{n \to \infty} \prod_{i=1}^r \frac{|\mathcal{A}_i|}{\binom{n}{k}} \le
   \alpha^r$.
4. **Uniform stability (`uniform_prod_stability`)**: for $r \ge 3$ and
   $0 < a < b < (r - 1)/r$ with $a \le k(n)/n \le b$, any $r$-cross-intersecting $k(n)$-uniform
   tuple with product at least $(1 - \delta(n))(k(n)/n)^r$ ($\delta(n) \to 0$) satisfies
   $|\mathcal{A}_i \triangle \mathcal{S}_j^{(k)}| / \binom{n - 1}{k - 1} \le \varepsilon$
   eventually for some common coordinate $j \in \mathrm{Fin}\, n$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_15618.uniformStarFinset`,
  `Papers.arxiv_2606_15618.card_uniformStarFinset`,
  `Papers.arxiv_2606_15618.card_uniformStarFinset_div`
- `Papers.arxiv_2606_15618.card_div_choose_le_upperClosure_slice`,
  `Papers.arxiv_2606_15618.pBiasedMeasure_upperClosure_ge_of_sized`
- `Papers.arxiv_2606_15618.uniform_prod_limsup_le`
- `Papers.arxiv_2606_15618.uniform_prod_stability`

## Source correspondence

`cross-int-Jun12.tex` (`arXiv:2606.15618v1`), Section 5.1:

- Uniform $1$-star $\mathcal{S}_j^{(k)}$, lines 762–763: `uniformStarFinset`,
  `card_uniformStarFinset`, `card_uniformStarFinset_div`.
- Corollary 5.1 (`\label{cor:uniform-product}`, lines 765–811): `uniform_prod_limsup_le`.
- Corollary 5.2 (`\label{cor:uniform-stability}`, lines 813–903): `uniform_prod_stability`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_15618

open BooleanFunction
open scoped symmDiff

/-! ### 1. Uniform $1$-stars -/

/-- The $k$-uniform $1$-star $\mathcal{S}_j^{(k)} := \{A \in \binom{X}{k} \mid j \in A\}$ centered
at coordinate $j \in X$. -/
def uniformStarFinset {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (j : X) :
    Finset (Finset X) :=
  (Finset.univ.powersetCard k).filter (fun A ↦ j ∈ A)

/-- Definitional unfolding of `uniformStarFinset`. -/
theorem uniformStarFinset_def {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (j : X) :
    uniformStarFinset k j = (Finset.univ.powersetCard k).filter (fun A ↦ j ∈ A) := by rfl

/-- Membership characterization for `uniformStarFinset`. -/
@[simp, grind =]
theorem mem_uniformStarFinset_iff {X : Type*} [Fintype X] [DecidableEq X]
    {k : ℕ} {j : X} {A : Finset X} :
    A ∈ uniformStarFinset k j ↔ A.card = k ∧ j ∈ A := by
  simp [uniformStarFinset]

/-- Every uniform $1$-star `uniformStarFinset k j` is $k$-uniform. -/
theorem isSized_uniformStarFinset {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (j : X) :
    (uniformStarFinset k j : Set (Finset X)).Sized k :=
  fun _ hA ↦ (mem_uniformStarFinset_iff.mp hA).1

/-- Exact cardinality of the uniform $1$-star:
$|\mathcal{S}_j^{(k)}| = \binom{|X| - 1}{k - 1}$ for $1 \le k$. -/
theorem card_uniformStarFinset {X : Type*} [Fintype X] [DecidableEq X]
    {k : ℕ} (hk : 1 ≤ k) (j : X) :
    (uniformStarFinset k j).card = (Fintype.card X - 1).choose (k - 1) := by
  have hSub : ((Finset.univ.erase j).powersetCard (k - 1)).card =
      (Fintype.card X - 1).choose (k - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  rw [← hSub]
  refine Finset.card_bij (fun A _ ↦ A.erase j) (fun A hA ↦ ?_)
    (fun A₁ h₁ A₂ h₂ hEq ↦ ?_) (fun B hB ↦ ?_)
  · rw [mem_uniformStarFinset_iff] at hA
    rw [Finset.mem_powersetCard, Finset.subset_erase]
    exact ⟨⟨Finset.subset_univ _, Finset.notMem_erase j A⟩,
      by rw [Finset.card_erase_of_mem hA.2, hA.1]⟩
  · rw [mem_uniformStarFinset_iff] at h₁ h₂
    rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hEq]
  · rw [Finset.mem_powersetCard, Finset.subset_erase] at hB
    refine ⟨insert j B, ?_, Finset.erase_insert hB.1.2⟩
    rw [mem_uniformStarFinset_iff]
    exact ⟨by rw [Finset.card_insert_of_notMem hB.1.2, hB.2]; omega, Finset.mem_insert_self j B⟩

/-- Uniform density of a uniform $1$-star:
$|\mathcal{S}_j^{(k)}| / \binom{|X|}{k} = k / |X|$ for $1 \le k \le |X|$. -/
theorem card_uniformStarFinset_div {X : Type*} [Fintype X] [DecidableEq X]
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card X) (j : X) :
    ((uniformStarFinset k j).card : ℝ) / ((Fintype.card X).choose k : ℝ) =
      (k : ℝ) / (Fintype.card X : ℝ) := by
  rw [card_uniformStarFinset hk1]
  have hn1 : 1 ≤ Fintype.card X := hk1.trans hk2
  have hNat : Fintype.card X * (Fintype.card X - 1).choose (k - 1) =
      (Fintype.card X).choose k * k := by
    simpa [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hk1] using
      Nat.add_one_mul_choose_eq (Fintype.card X - 1) (k - 1)
  have hReal : (Fintype.card X : ℝ) * ((Fintype.card X - 1).choose (k - 1) : ℝ) =
      ((Fintype.card X).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hNat
  have hChoosePos : (0 : ℝ) < ((Fintype.card X).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk2)
  have hCardPos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hn1
  rw [div_eq_div_iff hChoosePos.ne' hCardPos.ne']
  linarith

/-! ### 2. Local LYM up-closure bridge -/

private lemma upShadow_upperClosure_slice_subset {X : Type*} [Fintype X] [DecidableEq X]
    (𝒜 : Finset (Finset X)) (l : ℕ) :
    Finset.upShadow ((Finset.univ.powersetCard l).filter (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B)) ⊆
      (Finset.univ.powersetCard (l + 1)).filter (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B) := by
  intro T hT
  obtain ⟨S, hS, a, haS, rfl⟩ := Finset.mem_upShadow_iff.mp hT
  rw [Finset.mem_filter, Finset.mem_powersetCard_univ] at hS ⊢
  exact ⟨by rw [Finset.card_insert_of_notMem haS, hS.1],
    hS.2.imp fun A ⟨hA, hAS⟩ ↦ ⟨hA, hAS.trans (Finset.subset_insert a S)⟩⟩

private lemma upperClosure_slice_self {X : Type*} [Fintype X] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {k : ℕ} (h𝒜 : (𝒜 : Set (Finset X)).Sized k) :
    (Finset.univ.powersetCard k).filter (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B) = 𝒜 := by
  ext B
  rw [Finset.mem_filter, Finset.mem_powersetCard_univ]
  exact ⟨fun ⟨hB, A, hA, hAB⟩ ↦
      Finset.eq_of_subset_of_card_le hAB (by rw [hB, h𝒜 hA]) ▸ hA,
    fun hB ↦ ⟨h𝒜 hB, B, hB, Finset.Subset.rfl⟩⟩

private lemma card_div_choose_le_upperClosure_slice_add {X : Type*} [Fintype X] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {k : ℕ} (h𝒜 : (𝒜 : Set (Finset X)).Sized k) :
    ∀ d : ℕ, k + d ≤ Fintype.card X →
      (𝒜.card : ℝ) / ((Fintype.card X).choose k : ℝ) ≤
        (((Finset.univ.powersetCard (k + d)).filter
          (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B)).card : ℝ) / ((Fintype.card X).choose (k + d) : ℝ)
  | 0, _ => by simp [upperClosure_slice_self h𝒜]
  | d + 1, hd => by
      have hkdl : k + d < Fintype.card X := by omega
      have ih := card_div_choose_le_upperClosure_slice_add h𝒜 d hkdl.le
      set 𝒮 := (Finset.univ.powersetCard (k + d)).filter (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B)
      have h𝒮 : (𝒮 : Set (Finset X)).Sized (k + d) := fun B hB ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard_univ] at hB
        exact hB.1
      have hLYM := Finset.local_lubell_yamamoto_meshalkin_upShadow_div (𝕜 := ℝ) hkdl h𝒮
      have hCard : ((Finset.upShadow 𝒮).card : ℝ) ≤
          (((Finset.univ.powersetCard (k + d + 1)).filter
            (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (upShadow_upperClosure_slice_subset 𝒜 (k + d)))
      have hChoosePos : (0 : ℝ) < ((Fintype.card X).choose (k + d + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hd)
      have hMono : ((Finset.upShadow 𝒮).card : ℝ) / ((Fintype.card X).choose (k + d + 1) : ℝ) ≤
          (((Finset.univ.powersetCard (k + (d + 1))).filter
            (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B)).card : ℝ) /
            ((Fintype.card X).choose (k + (d + 1)) : ℝ) := by
        simpa [add_assoc] using div_le_div_of_nonneg_right hCard hChoosePos.le
      exact ih.trans (hLYM.trans hMono)

/-- **Local LYM density propagation for up-closures**: for a $k$-uniform family $\mathcal{A}$
and $k \le \ell \le |X|$, the $\ell$-th slice of $\mathcal{A}^\uparrow$ has density at least
$|\mathcal{A}| / \binom{|X|}{k}$. -/
theorem card_div_choose_le_upperClosure_slice {X : Type*} [Fintype X]
    {𝒜 : Finset (Finset X)} {k l : ℕ}
    (h𝒜 : (𝒜 : Set (Finset X)).Sized k) (hkl : k ≤ l) (hl : l ≤ Fintype.card X)
    [DecidablePred (· ∈ (_root_.upperClosure (𝒜 : Set (Finset X)) : Set (Finset X)))] :
    (𝒜.card : ℝ) / ((Fintype.card X).choose k : ℝ) ≤
      (((Finset.univ.powersetCard l).filter
        (· ∈ (_root_.upperClosure (𝒜 : Set (Finset X)) : Set (Finset X)))).card : ℝ) /
        ((Fintype.card X).choose l : ℝ) := by
  classical
  have hFilt : (Finset.univ.powersetCard l).filter (fun B ↦ ∃ A ∈ 𝒜, A ⊆ B) =
      (Finset.univ.powersetCard l).filter
        (· ∈ (_root_.upperClosure (𝒜 : Set (Finset X)) : Set (Finset X))) := by
    ext B; simp [mem_upperClosure]
  rw [← hFilt]
  simpa [Nat.add_sub_cancel' hkl] using
    card_div_choose_le_upperClosure_slice_add h𝒜 (l - k) (by omega)

/-- **$p$-biased lower bound via local LYM**: for $p \in [0, 1]$ and any $k$-uniform family
$\mathcal{A}$,
$$\frac{|\mathcal{A}|}{\binom{|X|}{k}} \, \mu_p(\{A \mid |A| \ge k\}) \le
\mu_p(\mathcal{A}^\uparrow).$$ -/
theorem pBiasedMeasure_upperClosure_ge_of_sized {X : Type*} [Fintype X]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {𝒜 : Finset (Finset X)} {k : ℕ}
    (h𝒜 : (𝒜 : Set (Finset X)).Sized k) :
    (𝒜.card : ℝ) / ((Fintype.card X).choose k : ℝ) *
        pBiasedMeasure p {A : Finset X | k ≤ A.card} ≤
      pBiasedMeasure p (_root_.upperClosure (𝒜 : Set (Finset X)) : Set (Finset X)) := by
  classical
  set n : ℕ := Fintype.card X
  set 𝒢 : Set (Finset X) := (_root_.upperClosure (𝒜 : Set (Finset X)) : Set (Finset X))
  let layerW : ℕ → ℝ := fun l ↦ p ^ l * (1 - p) ^ (n - l)
  have hLayerNonneg : ∀ l, 0 ≤ layerW l := fun l ↦
    mul_nonneg (pow_nonneg hp.1 l) (pow_nonneg (sub_nonneg.mpr hp.2) (n - l))
  have hDecomp : ∀ (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)],
      pBiasedMeasure p ℱ = ∑ l ∈ Finset.range (n + 1),
        (((Finset.univ.powersetCard l).filter (· ∈ ℱ)).card : ℝ) * layerW l := by
    intro ℱ _
    rw [pBiasedMeasure_def, ← Finset.sum_fiberwise_of_maps_to (fun A _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hFilt : (Finset.univ : Finset (Finset X)).filter (fun A ↦ A.card = l) =
        Finset.univ.powersetCard l := by ext A; simp
    have hTerm : ∀ A ∈ Finset.univ.powersetCard l,
        (if A ∈ ℱ then pBiasedWeight p A else 0) = if A ∈ ℱ then layerW l else 0 := by
      intro A hA
      by_cases hMem : A ∈ ℱ <;>
        simp [hMem, pBiasedWeight_def, layerW, n, Finset.mem_powersetCard_univ.mp hA]
    rw [hFilt, Finset.sum_congr rfl hTerm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hTail : pBiasedMeasure p {A : Finset X | k ≤ A.card} =
      ∑ l ∈ Finset.range (n + 1), if k ≤ l then (n.choose l : ℝ) * layerW l else 0 := by
    rw [hDecomp {A : Finset X | k ≤ A.card}]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hkl : k ≤ l
    · have hEq : (Finset.univ.powersetCard l).filter (· ∈ {A : Finset X | k ≤ A.card}) =
          Finset.univ.powersetCard l := by
        ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard_univ, Set.mem_ofPred_eq,
          and_iff_left_iff_imp]; intro hA; omega
      simp only [hkl, ↓reduceIte, hEq, Finset.card_powersetCard, Finset.card_univ]; rfl
    · have hEmpty : (Finset.univ.powersetCard l).filter (· ∈ {A : Finset X | k ≤ A.card}) =
          ∅ := by
        ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard_univ, Set.mem_ofPred_eq,
          Finset.notMem_empty, iff_false, not_and]; intro hA; omega
      simp only [hkl, ↓reduceIte, hEmpty, Finset.card_empty, Nat.cast_zero, zero_mul]
  rw [hTail, hDecomp 𝒢, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  by_cases hkl : k ≤ l
  · simp only [hkl, ↓reduceIte]
    have hChoosePos : (0 : ℝ) < (n.choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hln)
    have hMul := mul_le_mul_of_nonneg_right
      (card_div_choose_le_upperClosure_slice h𝒜 hkl hln) hChoosePos.le
    rw [div_mul_cancel₀ _ hChoosePos.ne'] at hMul
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMul (hLayerNonneg l)
  · simp only [hkl, ↓reduceIte, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hLayerNonneg l)

/-! ### 3. Chebyshev binomial lower-tail limits -/

/-- Complement identity $\mu_p(\{A \mid |A| \ge k\}) = 1 - \mu_p(\{A \mid |A| < k\})$. -/
theorem pBiasedMeasure_card_ge_eq_one_sub {X : Type*} [Fintype X] (p : ℝ) (k : ℕ) :
    pBiasedMeasure p {A : Finset X | k ≤ A.card} =
      1 - pBiasedMeasure p {A : Finset X | A.card < k} := by
  have hEq : {A : Finset X | k ≤ A.card} = ({A : Finset X | A.card < k})ᶜ := by
    ext A; simp [not_lt]
  rw [hEq, pBiasedMeasure_compl]

private lemma tendsto_pBiasedMeasure_card_ge_one {k : ℕ → ℕ} {α p : ℝ}
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds α))
    (hαp : α < p) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun n ↦ pBiasedMeasure p {A : Finset (Fin n) | k n ≤ A.card})
      Filter.atTop (nhds 1) := by
  set δ : ℝ := (p - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hkEv : ∀ᶠ n in Filter.atTop, (k n : ℝ) / (n : ℝ) < p - δ :=
    hk.eventually (gt_mem_nhds (by dsimp [δ]; linarith))
  set C : ℝ := p * (1 - p) / δ ^ 2
  have hUpper : Filter.Tendsto (fun n : ℕ ↦ C * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  have hLowerTend : Filter.Tendsto
      (fun n ↦ pBiasedMeasure p {A : Finset (Fin n) | A.card < k n})
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Filter.Eventually.of_forall fun n ↦ pBiasedMeasure_nonneg hp _) ?_
    filter_upwards [hkEv, Filter.eventually_ge_atTop 1] with n hkn hn
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hMul := (div_lt_iff₀ hnPos).mp hkn
    have hCheb := pBiasedMeasure_card_lt_le (X := Fin n) hp (by rw [Fintype.card_fin]; nlinarith)
    rw [Fintype.card_fin] at hCheb
    have hSq : (δ * (n : ℝ)) ^ 2 ≤ ((n : ℝ) * p - (k n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hNumNonneg : 0 ≤ (n : ℝ) * p * (1 - p) :=
      mul_nonneg (mul_nonneg hnPos.le hp.1) (sub_nonneg.mpr hp.2)
    calc
      pBiasedMeasure p {A : Finset (Fin n) | A.card < k n}
          ≤ (n : ℝ) * p * (1 - p) / ((n : ℝ) * p - (k n : ℝ)) ^ 2 := hCheb
      _ ≤ (n : ℝ) * p * (1 - p) / (δ * (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hNumNonneg (by positivity) hSq
      _ = C * (1 / (n : ℝ)) := by dsimp [C]; field_simp [hnPos.ne', hδ.ne']
  simp_rw [pBiasedMeasure_card_ge_eq_one_sub]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hLowerTend

private lemma rpow_neg_one_third_cube {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = (n : ℝ)⁻¹ := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
  norm_num
  exact Real.rpow_neg_one (n : ℝ)

private lemma two_lt_mul_rpow_neg_one_third {n : ℕ} (hn : 3 ≤ n) :
    2 < (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hCube : ((n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = (n : ℝ) ^ 2 := by
    rw [mul_pow, rpow_neg_one_third_cube hn1]; field_simp [hnPos.ne']
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h8 : (2 : ℝ) ^ 3 < ((n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 := by rw [hCube]; nlinarith
  by_contra hLe; push Not at hLe
  linarith [pow_le_pow_left₀ (mul_nonneg hnPos.le (Real.rpow_nonneg hnPos.le _)) hLe 3]

private lemma pBiasedMeasure_card_lt_cubeRoot_le {n k : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpEq : p = (k : ℝ) / (n : ℝ) + (n : ℝ) ^ (-(1 / 3 : ℝ))) :
    pBiasedMeasure p {A : Finset (Fin n) | A.card < k} ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hxPos : 0 < x := Real.rpow_pos_of_pos hnPos _
  have hGap : (n : ℝ) * p - (k : ℝ) = (n : ℝ) * x := by
    rw [hpEq]; field_simp [hnPos.ne']; ring
  have hCheb := pBiasedMeasure_card_lt_le (X := Fin n) hp
    (by rw [Fintype.card_fin]; linarith [mul_pos hnPos hxPos])
  rw [Fintype.card_fin, hGap] at hCheb
  have hNum : (n : ℝ) * p * (1 - p) ≤ (n : ℝ) :=
    mul_assoc (n : ℝ) p (1 - p) ▸ mul_le_of_le_one_right hnPos.le (by nlinarith [hp.1, hp.2])
  have hDenPos : 0 < ((n : ℝ) * x) ^ 2 := by positivity
  have hxCube : x ^ 3 = (n : ℝ)⁻¹ := rpow_neg_one_third_cube hn
  have hAlg : (n : ℝ) / ((n : ℝ) * x) ^ 2 = x :=
    (div_eq_iff hDenPos.ne').mpr (by
      rw [show x * ((n : ℝ) * x) ^ 2 = (n : ℝ) ^ 2 * x ^ 3 by ring, hxCube]
      field_simp [hnPos.ne'])
  exact hCheb.trans ((div_le_div_of_nonneg_right hNum hDenPos.le).trans_eq hAlg)

private lemma card_subtype_ne {X : Type*} [Fintype X] [DecidableEq X] (j : X) :
    Fintype.card {x : X // x ≠ j} = Fintype.card X - 1 := by
  have hj1 : Fintype.card {x : X // x = j} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  have h := (Fintype.card_subtype_compl (fun x : X ↦ x = j)).trans (by rw [hj1])
  have hPos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨j⟩
  have hY : Fintype.card {x : X // x ≠ j} = Fintype.card {x : X // ¬ x = j} := rfl
  omega

private lemma pBiasedMeasure_card_lt_cubeRoot_sub_one_le {n k : ℕ} (hn : 3 ≤ n) (j : Fin n)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpEq : p = (k : ℝ) / (n : ℝ) + (n : ℝ) ^ (-(1 / 3 : ℝ))) :
    pBiasedMeasure p {A : Finset {x : Fin n // x ≠ j} | A.card < k} ≤
      4 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set Y := {x : Fin n // x ≠ j}
  have hYCard : (Fintype.card Y : ℝ) = (n : ℝ) - 1 := by
    rw [card_subtype_ne j, Fintype.card_fin, Nat.cast_sub hn1, Nat.cast_one]
  set x : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hxPos : 0 < x := Real.rpow_pos_of_pos hnPos _
  have hTwo : 2 < (n : ℝ) * x := two_lt_mul_rpow_neg_one_third hn
  have hGapEq : (Fintype.card Y : ℝ) * p - (k : ℝ) = (n : ℝ) * x - p := by
    rw [hYCard, hpEq]; field_simp [hnPos.ne']; ring
  have hGapLower : (1 / 2 : ℝ) * ((n : ℝ) * x) ≤ (Fintype.card Y : ℝ) * p - (k : ℝ) := by
    rw [hGapEq]; linarith [hp.2]
  have hHalfPos : 0 < (1 / 2 : ℝ) * ((n : ℝ) * x) := by positivity
  have hCheb := pBiasedMeasure_card_lt_le (X := Y) hp (by linarith : (k : ℝ) < _ * p)
  have hNum : (Fintype.card Y : ℝ) * p * (1 - p) ≤ (n : ℝ) := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith [hp.1, hp.2])).trans
      (by linarith [hYCard])
  have hDenPos : 0 < ((1 / 2 : ℝ) * ((n : ℝ) * x)) ^ 2 := by positivity
  have hxCube : x ^ 3 = (n : ℝ)⁻¹ := rpow_neg_one_third_cube hn1
  have hAlg : (n : ℝ) / ((1 / 2 : ℝ) * ((n : ℝ) * x)) ^ 2 = 4 * x :=
    (div_eq_iff hDenPos.ne').mpr (by
      rw [show 4 * x * ((1 / 2 : ℝ) * ((n : ℝ) * x)) ^ 2 = (n : ℝ) ^ 2 * x ^ 3 by ring]
      rw [hxCube]; field_simp [hnPos.ne'])
  exact hCheb.trans ((div_le_div₀ hnPos.le hNum hDenPos
    (pow_le_pow_left₀ hHalfPos.le hGapLower 2)).trans_eq hAlg)

/-! ### 4. Asymptotic uniform product bound -/

/-- **Asymptotic uniform product bound**: for $r \ge 2$ and $k(n) / n \to \alpha \in (0,
(r - 1)/r)$, every sequence of $r$-cross-intersecting $k(n)$-uniform tuples
$\mathcal{A}_1, \dots, \mathcal{A}_r \subseteq \binom{\mathrm{Fin}\, n}{k(n)}$ satisfies
$$\limsup_{n \to \infty} \prod_{i=1}^r \frac{|\mathcal{A}_i|}{\binom{n}{k(n)}} \le \alpha^r.$$ -/
theorem uniform_prod_limsup_le {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < criticalBias r) {k : ℕ → ℕ}
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds α))
    (𝒜 : ∀ n : ℕ, Fin r → Finset (Finset (Fin n)))
    (hSize : ∀ n i, (𝒜 n i : Set (Finset (Fin n))).Sized (k n))
    (hCross : ∀ n, Set.IsCrossIntersectingTuple (fun i ↦ (𝒜 n i : Set (Finset (Fin n))))) :
    Filter.limsup (fun n ↦ ∏ i : Fin r, ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ))
      Filter.atTop ≤ α ^ r := by
  let f : ℕ → ℝ := fun n ↦ ∏ i : Fin r, ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ)
  have hCob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦
      Finset.prod_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hBd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := by
    refine Filter.isBoundedUnder_of ⟨1, fun n ↦ ?_⟩
    have hFactor : ∀ i : Fin r, ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ) ≤ 1 := fun i ↦ by
      have hSub : 𝒜 n i ⊆ Finset.univ.powersetCard (k n) :=
        fun A hA ↦ Finset.mem_powersetCard_univ.mpr (hSize n i hA)
      have hCard : (𝒜 n i).card ≤ n.choose (k n) := by
        simpa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card hSub
      exact div_le_one_of_le₀ (Nat.cast_le.mpr hCard) (Nat.cast_nonneg _)
    dsimp only [f]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun i _ ↦ hFactor i)).trans_eq (by simp)
  refine (Filter.limsup_le_iff' hCob hBd).mpr fun y hy ↦ ?_
  have hyPos : 0 < y := (pow_pos hα0 r).trans hy
  obtain ⟨δ, hδPos, hδBall⟩ := Metric.continuousAt_iff.mp
    ((continuous_pow r).continuousAt (x := α)) (y - α ^ r) (sub_pos.mpr hy)
  set p : ℝ := min ((α + criticalBias r) / 2) (α + δ / 2)
  have hαp : α < p := lt_min (by linarith) (by linarith)
  have hpCrit : p < criticalBias r := (min_le_left _ _).trans_lt (by linarith)
  have hp0 : 0 < p := hα0.trans hαp
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp0.le, (hpCrit.trans (criticalBias_lt_one (by omega))).le⟩
  have hpy : p ^ r < y := by
    have hDist : dist p α < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hαp)]
      linarith [min_le_right ((α + criticalBias r) / 2) (α + δ / 2)]
    have hVal := hδBall hDist
    rw [Real.dist_eq] at hVal
    linarith [(abs_lt.mp hVal).2]
  have hTpow : Filter.Tendsto
      (fun n ↦ (pBiasedMeasure p {A : Finset (Fin n) | k n ≤ A.card}) ^ r)
      Filter.atTop (nhds 1) := by
    simpa [one_pow] using (tendsto_pBiasedMeasure_card_ge_one hk hαp hpIcc).pow r
  have hTEv : ∀ᶠ n in Filter.atTop,
      p ^ r / y < (pBiasedMeasure p {A : Finset (Fin n) | k n ≤ A.card}) ^ r :=
    hTpow.eventually (lt_mem_nhds ((div_lt_one hyPos).mpr hpy))
  filter_upwards [hTEv] with n hTn
  set T : ℝ := pBiasedMeasure p {A : Finset (Fin n) | k n ≤ A.card}
  have hTNonneg : 0 ≤ T := pBiasedMeasure_nonneg hpIcc _
  have hTPowPos : 0 < T ^ r := (div_nonneg (pow_nonneg hp0.le r) hyPos.le).trans_lt hTn
  let 𝒢 : Fin r → Set (Finset (Fin n)) :=
    fun i ↦ (_root_.upperClosure (𝒜 n i : Set (Finset (Fin n))) : Set (Finset (Fin n)))
  have hEach : ∀ i : Fin r,
      ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ) * T ≤ pBiasedMeasure p (𝒢 i) := fun i ↦ by
    simpa [Fintype.card_fin] using pBiasedMeasure_upperClosure_ge_of_sized hpIcc (hSize n i)
  have hProdBound : T ^ r * f n ≤ p ^ r := by
    calc
      T ^ r * f n = ∏ i : Fin r, (((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ) * T) := by
          dsimp [f]; rw [show T ^ r = ∏ _i : Fin r, T by simp [Finset.prod_const], mul_comm,
            ← Finset.prod_mul_distrib]
      _ ≤ ∏ i : Fin r, pBiasedMeasure p (𝒢 i) := Finset.prod_le_prod₀
          (fun i _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hTNonneg)
          (fun i _ ↦ hEach i)
      _ ≤ p ^ r := prod_pBiasedMeasure_le_pow hr hp0.le hpCrit.le (hCross n).upperClosure
  exact (lt_of_mul_lt_mul_left (hProdBound.trans_lt ((div_lt_iff₀ hyPos).mp hTn)) hTPowPos.le).le

/-! ### 5. Uniform stability -/

private lemma one_sub_mul_mul_one_add_pow_le_one (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - (k : ℝ) * x) * (1 + x) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hStep : (1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x) ≤ 1 - (k : ℝ) * x := by
      push_cast; nlinarith [sq_nonneg x]
    have hMul := mul_le_mul_of_nonneg_right hStep (pow_nonneg (by linarith : 0 ≤ 1 + x) k)
    rw [pow_succ', ← mul_assoc]; exact hMul.trans ih

private lemma choose_sub_one_div_choose {n k : ℕ} (hkn : k < n) :
    ((n - 1).choose k : ℝ) / (n.choose k : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnk : 1 ≤ n - k := by omega
  have hNat : n * (n - 1).choose k = n.choose k * (n - k) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (n - k - 1)
    rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hnk, Nat.choose_symm hkn.le,
      show n - k - 1 = n - 1 - k by omega, Nat.choose_symm (by omega : k ≤ n - 1)] at h
    exact h
  have hReal : (n : ℝ) * ((n - 1).choose k : ℝ) = (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    have hCast : ((n * (n - 1).choose k : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
      exact_mod_cast hNat
    push_cast [hkn.le] at hCast; exact hCast
  have hChoosePos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [show (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) by field_simp [hnPos.ne'],
    div_eq_div_iff hChoosePos.ne' hnPos.ne']
  linarith

private lemma sliceZero_sdiff_uniformStar_bound {n k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (𝒜 : Finset (Finset (Fin n)))
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k) (j : Fin n) :
    (1 - p) * (((𝒜 \ uniformStarFinset k j).card : ℝ) / ((n - 1).choose k : ℝ)) *
        pBiasedMeasure p {B : Finset {x : Fin n // x ≠ j} | k ≤ B.card} ≤
      pBiasedMeasure p
        ((_root_.upperClosure (𝒜 : Set (Finset (Fin n))) : Set (Finset (Fin n))) ∆
          principalStar j) := by
  let Y := {x : Fin n // x ≠ j}
  let emb : Y ↪ Fin n := Function.Embedding.subtype (· ≠ j)
  let ℬ := 𝒜 \ uniformStarFinset k j
  let ℬ' : Finset (Finset Y) := (Finset.univ.powersetCard k).filter (fun B ↦ B.map emb ∈ ℬ)
  have hℬ'Sized : (ℬ' : Set (Finset Y)).Sized k := fun B hB ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard_univ] at hB; exact hB.1
  have hCardEq : ℬ'.card = ℬ.card := by
    refine Finset.card_bij (fun B _ ↦ B.map emb) (fun B hB ↦ (Finset.mem_filter.mp hB).2)
      (fun _ _ _ _ hEq ↦ Finset.map_injective emb hEq) (fun A hA ↦ ?_)
    obtain ⟨hA𝒜, hAStar⟩ := Finset.mem_sdiff.mp hA
    have hjNot : j ∉ A := fun hj ↦ hAStar (mem_uniformStarFinset_iff.mpr ⟨h𝒜 hA𝒜, hj⟩)
    let B : Finset Y := A.subtype (· ≠ j)
    have hMap : B.map emb = A := by
      ext x; rw [Finset.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (Finset.mem_subtype.mp hy),
        fun hx ↦ ⟨⟨x, fun hEq ↦ hjNot (hEq ▸ hx)⟩, Finset.mem_subtype.mpr hx, rfl⟩⟩
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr ?_, ?_⟩, hMap⟩
    · rw [← Finset.card_map emb, hMap, h𝒜 hA𝒜]
    · rw [hMap]; exact hA
  have hYCard : Fintype.card Y = n - 1 := by rw [card_subtype_ne j, Fintype.card_fin]
  have hLYM := pBiasedMeasure_upperClosure_ge_of_sized (X := Y) hp hℬ'Sized
  rw [hCardEq, hYCard] at hLYM
  let 𝒢 : Set (Finset (Fin n)) :=
    (_root_.upperClosure (𝒜 : Set (Finset (Fin n))) : Set (Finset (Fin n)))
  have hSubSlice : (_root_.upperClosure (ℬ' : Set (Finset Y)) : Set (Finset Y)) ⊆
      sliceZero j 𝒢 := fun C hC ↦ by
    obtain ⟨B, hB, hBC⟩ := mem_upperClosure.mp hC
    exact mem_sliceZero_iff.mpr (mem_upperClosure.mpr
      ⟨B.map emb, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB).2).1,
        Finset.map_subset_map.mpr hBC⟩)
  have hDropOne : (1 - p) * pBiasedMeasure p (sliceZero j 𝒢) ≤
      pBiasedMeasure p (𝒢 ∆ principalStar j) := by
    rw [pBiasedMeasure_symmDiff_principalStar_eq_slice]
    linarith [mul_nonneg hp.1 (sub_nonneg.mpr (pBiasedMeasure_le_one hp (sliceOne j 𝒢)))]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hLYM.trans (pBiasedMeasure_mono hp hSubSlice))
    (sub_nonneg.mpr hp.2)).trans hDropOne

private lemma uniform_stability_final_bound {r : ℕ} (hr : 1 ≤ r) {a αn δn d0 b0 m0 u δ' ε : ℝ}
    (ha0 : 0 < a) (haLe : a ≤ αn) (hBal : d0 + m0 = αn + b0)
    (hProd : (1 - δn) * αn ≤ d0 * (1 + u) ^ (r - 1)) (hbLe : b0 ≤ u * αn)
    (hδ'Nonneg : 0 ≤ δ') (hδ'Le : δ' ≤ 1) (hδnLe : δn ≤ δ') (huNonneg : 0 ≤ u)
    (hTotal : ((r : ℝ) + 1) * u + δ' ≤ ε) :
    b0 + m0 ≤ ε * αn := by
  have hαnPos : 0 < αn := ha0.trans_le haLe
  have hOnePlusUPos : 0 < (1 + u) ^ (r - 1) := pow_pos (by linarith) (r - 1)
  have hBern := one_sub_mul_mul_one_add_pow_le_one (r - 1) huNonneg
  have hQuad : 1 - δ' - ((r - 1 : ℕ) : ℝ) * u ≤ (1 - δ') * (1 - ((r - 1 : ℕ) : ℝ) * u) := by
    nlinarith [mul_nonneg hδ'Nonneg (mul_nonneg (Nat.cast_nonneg (r - 1)) huNonneg)]
  have hStep3 : (1 - δ' - ((r - 1 : ℕ) : ℝ) * u) * (1 + u) ^ (r - 1) ≤ 1 - δ' := by
    have h1 := mul_le_mul_of_nonneg_right hQuad hOnePlusUPos.le
    have h2 := mul_le_mul_of_nonneg_left hBern (sub_nonneg.mpr hδ'Le)
    linarith [show (1 - δ') * (1 - ((r - 1 : ℕ) : ℝ) * u) * (1 + u) ^ (r - 1) =
      (1 - δ') * ((1 - ((r - 1 : ℕ) : ℝ) * u) * (1 + u) ^ (r - 1)) by ring]
  have h4 : ((1 - δ' - ((r - 1 : ℕ) : ℝ) * u) * αn) * (1 + u) ^ (r - 1) ≤
      d0 * (1 + u) ^ (r - 1) := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hStep3 hαnPos.le).trans
      ((mul_le_mul_of_nonneg_right (by linarith) hαnPos.le).trans hProd)
  have hLowerD := le_of_mul_le_mul_right h4 hOnePlusUPos
  have hrSubEq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simp [Nat.cast_sub hr]
  rw [hrSubEq] at hLowerD
  have hLowerD' : αn - d0 ≤ (((r : ℝ) - 1) * u + δ') * αn := by linarith [hLowerD]
  have hmEq : b0 + m0 = 2 * b0 + (αn - d0) := by linarith
  have hSumBM : b0 + m0 ≤ (((r : ℝ) + 1) * u + δ') * αn := by
    rw [hmEq]
    linarith [hbLe, hLowerD', show (((r : ℝ) + 1) * u + δ') * αn =
      2 * (u * αn) + (((r : ℝ) - 1) * u + δ') * αn by ring]
  exact hSumBM.trans (mul_le_mul_of_nonneg_right hTotal hαnPos.le)

/-- **Uniform stability**: for $r \ge 3$ and $0 < a < b < (r - 1)/r$ with
$a \le k(n)/n \le b$, if an $r$-cross-intersecting tuple
$\mathcal{A}_1, \dots, \mathcal{A}_r \subseteq \binom{\mathrm{Fin}\, n}{k(n)}$ satisfies
$\prod_{i=1}^r \frac{|\mathcal{A}_i|}{\binom{n}{k(n)}} \ge (1 - \delta(n)) (k(n)/n)^r$ with
$\delta(n) \to 0$, then for every $\varepsilon > 0$ and all sufficiently large $n$, there exists
$j \in \mathrm{Fin}\, n$ such that
$|\mathcal{A}_i \triangle \mathcal{S}_j^{(k(n))}| / \binom{n - 1}{k(n) - 1} \le \varepsilon$ for
all $i \in \mathrm{Fin}\, r$. -/
theorem uniform_prod_stability {r : ℕ} (hr : 3 ≤ r) {a b : ℝ} (ha0 : 0 < a)
    (hab : a < b) (hb : b < criticalBias r) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, a ≤ (k n : ℝ) / (n : ℝ) ∧ (k n : ℝ) / (n : ℝ) ≤ b)
    (𝒜 : ∀ n : ℕ, Fin r → Finset (Finset (Fin n)))
    (hSize : ∀ n i, (𝒜 n i : Set (Finset (Fin n))).Sized (k n))
    (hCross : ∀ n, Set.IsCrossIntersectingTuple (fun i ↦ (𝒜 n i : Set (Finset (Fin n)))))
    {δ : ℕ → ℝ} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hProd : ∀ᶠ n in Filter.atTop,
      (1 - δ n) * ((k n : ℝ) / (n : ℝ)) ^ r ≤
        ∏ i : Fin r, ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∃ j : Fin n, ∀ i : Fin r,
      ((symmDiff (𝒜 n i) (uniformStarFinset (k n) j)).card : ℝ) /
        ((n - 1).choose (k n - 1) : ℝ) ≤ ε := by
  intro ε hε
  set pHi : ℝ := (b + criticalBias r) / 2
  have hbPhi : b < pHi := by dsimp [pHi]; linarith
  have hpHiCrit : pHi < criticalBias r := by dsimp [pHi]; linarith
  have hpHiLtOne : pHi < 1 := hpHiCrit.trans (criticalBias_lt_one (by omega))
  have hOneSubPhiPos : 0 < 1 - pHi := sub_pos.mpr hpHiLtOne
  have hCstabPos : 0 < productStabilityConst r := productStabilityConst_pos hr
  set M : ℝ := 2 * productStabilityConst r / (1 - pHi)
  have hMPos : 0 < M := by positivity
  set η : ℝ := min (productStabilityEps r) (a * ε / (2 * ((r : ℝ) + 1) * M))
  have hηPos : 0 < η := lt_min (productStabilityEps_pos hr) (by positivity)
  have hηBound : (M * η / a) * ((r : ℝ) + 1) ≤ ε / 2 := by
    have h1 : M * η ≤ a * ε / (2 * ((r : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hMPos.le).trans_eq
        (by field_simp [hMPos.ne'])
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 ha0.le)
      (by positivity)).trans_eq (by field_simp [ha0.ne'])
  have hxTend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hxSmall : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ min (pHi - b) (min a (1 / 8)) :=
    hxTend.eventually (ge_mem_nhds (lt_min (sub_pos.mpr hbPhi) (lt_min ha0 (by norm_num))))
  have hδSmall : ∀ᶠ n : ℕ in Filter.atTop, max (δ n) 0 ≤ min (1 / 2) (ε / 2) := by
    have hMaxTend : Filter.Tendsto (fun n ↦ max (δ n) 0) Filter.atTop (nhds 0) := by
      simpa using hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
    exact hMaxTend.eventually (ge_mem_nhds (lt_min (by norm_num) (by positivity)))
  have hTAll : ∀ᶠ n : ℕ in Filter.atTop,
      1 - η ≤ (1 - (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ r * (1 - δ n) *
        (1 - (n : ℝ) ^ (-(1 / 3 : ℝ)) / a) ^ r := by
    have hProdTend : Filter.Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ r *
        (1 - δ n) * (1 - (n : ℝ) ^ (-(1 / 3 : ℝ)) / a) ^ r) Filter.atTop (nhds 1) := by
      simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hxTend).pow r).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (hxTend.div_const a)).pow r)
    exact hProdTend.eventually (le_mem_nhds (sub_lt_self 1 hηPos))
  filter_upwards [hk, hProd, hxSmall, hδSmall, hTAll, Filter.eventually_ge_atTop 3] with
    n ⟨haLe, hbLe⟩ hProdN hxN hδN hCoeffN hn3
  have hn1 : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set αn : ℝ := (k n : ℝ) / (n : ℝ)
  set x : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))
  set pn : ℝ := αn + x
  have hxNonneg : 0 ≤ x := Real.rpow_nonneg hnPos.le _
  have hxa : x ≤ a := hxN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxEighth : x ≤ 1 / 8 := hxN.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpnPos : 0 < pn := by linarith
  have hpnPhi : pn ≤ pHi := by linarith [hxN.trans (min_le_left _ _)]
  have hpnCrit : pn ≤ criticalBias r := hpnPhi.trans hpHiCrit.le
  have hpnIcc : pn ∈ Set.Icc (0 : ℝ) 1 := ⟨hpnPos.le, (hpnPhi.trans_lt hpHiLtOne).le⟩
  have hαnLtOne : αn < 1 := hbLe.trans_lt (hb.trans (criticalBias_lt_one (by omega)))
  have hαnMul : αn * (n : ℝ) = (k n : ℝ) := by dsimp [αn]; field_simp [hnPos.ne']
  have hknPos : 0 < k n := Nat.cast_pos.mp (hαnMul ▸ mul_pos (ha0.trans_le haLe) hnPos)
  have hknLt : k n < n := Nat.cast_lt.mp (by
    have h := mul_lt_mul_of_pos_right hαnLtOne hnPos
    rwa [one_mul, hαnMul] at h)
  let T : ℝ := pBiasedMeasure pn {A : Finset (Fin n) | k n ≤ A.card}
  have hTLower : 1 - x ≤ T := by
    rw [show T = 1 - pBiasedMeasure pn {A : Finset (Fin n) | A.card < k n} from
      pBiasedMeasure_card_ge_eq_one_sub pn (k n)]
    linarith [pBiasedMeasure_card_lt_cubeRoot_le hn1 hpnIcc rfl]
  have hOneSubXNonneg : 0 ≤ 1 - x := by linarith [hxEighth]
  have hTNonneg : 0 ≤ T := hOneSubXNonneg.trans hTLower
  have hRatio : 1 - x / a ≤ αn / pn := by
    have hNe : αn + x ≠ 0 := hpnPos.ne'
    have hEq : αn / pn = 1 - x / pn := by dsimp [pn]; field_simp [hNe]; ring
    rw [hEq]; linarith [div_le_div_of_nonneg_left hxNonneg ha0 (by linarith : a ≤ pn)]
  have hOneSubXaNonneg : 0 ≤ 1 - x / a := sub_nonneg.mpr ((div_le_one ha0).mpr hxa)
  have hAlphaPow : (1 - x / a) ^ r * pn ^ r ≤ αn ^ r :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hOneSubXaNonneg hRatio r)
      (pow_nonneg hpnPos.le r)).trans_eq
        (by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero r hpnPos.ne')])
  let 𝒢 : Fin r → Set (Finset (Fin n)) :=
    fun i ↦ (_root_.upperClosure (𝒜 n i : Set (Finset (Fin n))) : Set (Finset (Fin n)))
  have hEach : ∀ i : Fin r,
      ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ) * T ≤ pBiasedMeasure pn (𝒢 i) := fun i ↦ by
    simpa [Fintype.card_fin] using pBiasedMeasure_upperClosure_ge_of_sized hpnIcc (hSize n i)
  have hδPos1 : 0 ≤ 1 - δ n := by
    linarith [(le_max_left (δ n) 0).trans (hδN.trans (min_le_left _ _))]
  have hTProd : T ^ r * ∏ i : Fin r, ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ) ≤
      ∏ i : Fin r, pBiasedMeasure pn (𝒢 i) := by
    rw [show T ^ r = ∏ _i : Fin r, T by simp [Finset.prod_const], mul_comm,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun _ _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hTNonneg)
      (fun i _ ↦ hEach i)
  have hAlphaProd : (1 - η) * pn ^ r ≤ T ^ r * ((1 - δ n) * αn ^ r) := by
    have h1 : (1 - η) * pn ^ r ≤ (1 - x) ^ r * ((1 - δ n) * ((1 - x / a) ^ r * pn ^ r)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hCoeffN (pow_nonneg hpnPos.le r)
    refine h1.trans (mul_le_mul (pow_le_pow_left₀ hOneSubXNonneg hTLower r)
      (mul_le_mul_of_nonneg_left hAlphaPow hδPos1)
      (mul_nonneg hδPos1 (mul_nonneg (pow_nonneg hOneSubXaNonneg r) (pow_nonneg hpnPos.le r)))
      (pow_nonneg hTNonneg r))
  have hProdStabHyp : (1 - η) * pn ^ r ≤ ∏ i : Fin r, pBiasedMeasure pn (𝒢 i) :=
    hAlphaProd.trans ((mul_le_mul_of_nonneg_left hProdN (pow_nonneg hTNonneg r)).trans hTProd)
  obtain ⟨j, hj⟩ := prod_pBiasedMeasure_stability hr hpnPos hpnCrit hηPos (min_le_left _ _)
    (hCross n).upperClosure hProdStabHyp
  refine ⟨j, fun i₀ ↦ ?_⟩
  let d : Fin r → ℝ := fun i ↦ ((𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ)
  let bFam : Fin r → ℝ :=
    fun i ↦ ((𝒜 n i \ uniformStarFinset (k n) j).card : ℝ) / (n.choose (k n) : ℝ)
  let mFam : Fin r → ℝ :=
    fun i ↦ ((uniformStarFinset (k n) j \ 𝒜 n i).card : ℝ) / (n.choose (k n) : ℝ)
  have hChooseNPos : (0 : ℝ) < (n.choose (k n) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hknLt.le)
  have hStarDens : ((uniformStarFinset (k n) j).card : ℝ) / (n.choose (k n) : ℝ) = αn := by
    simpa [Fintype.card_fin, αn] using
      card_uniformStarFinset_div (X := Fin n) hknPos (by simpa using hknLt.le) j
  have hbBound : ∀ i : Fin r, bFam i ≤ M * η := fun i ↦ by
    have hTSub : (1 / 2 : ℝ) ≤
        pBiasedMeasure pn {B : Finset {x : Fin n // x ≠ j} | k n ≤ B.card} := by
      rw [pBiasedMeasure_card_ge_eq_one_sub pn (k n)]
      linarith [pBiasedMeasure_card_lt_cubeRoot_sub_one_le hn3 j hpnIcc rfl, hxEighth]
    have hOneSubAlphaPos : 0 < 1 - αn := sub_pos.mpr hαnLtOne
    have hChooseSubPos : (0 : ℝ) < ((n - 1).choose (k n) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hDivEq : ((𝒜 n i \ uniformStarFinset (k n) j).card : ℝ) / ((n - 1).choose (k n) : ℝ) =
        bFam i / (1 - αn) := by
      dsimp [bFam]; rw [← choose_sub_one_div_choose hknLt]
      field_simp [hChooseSubPos.ne', hChooseNPos.ne']
    have hbNonneg : 0 ≤ bFam i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hbLeDiv : bFam i ≤ bFam i / (1 - αn) :=
      (le_div_iff₀ hOneSubAlphaPos).mpr (mul_le_of_le_one_right hbNonneg (by linarith))
    have hLower : (1 - pHi) * bFam i * (1 / 2 : ℝ) ≤
        pBiasedMeasure pn (𝒢 i ∆ principalStar j) := by
      have h1 : (1 - pHi) * bFam i * (1 / 2 : ℝ) ≤ (1 - pn) * (bFam i / (1 - αn)) *
          pBiasedMeasure pn {B : Finset {x : Fin n // x ≠ j} | k n ≤ B.card} :=
        mul_le_mul (mul_le_mul (by linarith) hbLeDiv hbNonneg (sub_nonneg.mpr hpnIcc.2))
          hTSub (by norm_num) (mul_nonneg (sub_nonneg.mpr hpnIcc.2)
            (div_nonneg hbNonneg hOneSubAlphaPos.le))
      rw [← hDivEq] at h1
      exact h1.trans (sliceZero_sdiff_uniformStar_bound hpnIcc (𝒜 n i) (hSize n i) j)
    have hUpper : pBiasedMeasure pn (𝒢 i ∆ principalStar j) ≤ productStabilityConst r * 1 * η :=
      (hj i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpnIcc.2 hCstabPos.le) hηPos.le)
    have hHalfPos : 0 < (1 - pHi) / 2 := by linarith
    have hDiv : bFam i ≤ (productStabilityConst r * η) / ((1 - pHi) / 2) :=
      (le_div_iff₀' hHalfPos).mpr (by linarith [hLower, hUpper])
    exact hDiv.trans_eq (by dsimp [M]; field_simp [hOneSubPhiPos.ne'])
  have hBal : ∀ i : Fin r, d i + mFam i = αn + bFam i := fun i ↦ by
    have hS1 := Finset.card_inter_add_card_sdiff (𝒜 n i) (uniformStarFinset (k n) j)
    have hS2 := Finset.card_inter_add_card_sdiff (uniformStarFinset (k n) j) (𝒜 n i)
    rw [Finset.inter_comm] at hS2
    have hRealEq : ((𝒜 n i).card : ℝ) + ((uniformStarFinset (k n) j \ 𝒜 n i).card : ℝ) =
        ((uniformStarFinset (k n) j).card : ℝ) +
          ((𝒜 n i \ uniformStarFinset (k n) j).card : ℝ) := by exact_mod_cast (by omega :
      (𝒜 n i).card + (uniformStarFinset (k n) j \ 𝒜 n i).card =
        (uniformStarFinset (k n) j).card + (𝒜 n i \ uniformStarFinset (k n) j).card)
    dsimp [d, mFam, bFam]; rw [← add_div, ← hStarDens, ← add_div, hRealEq]
  have hαnPos : 0 < αn := ha0.trans_le haLe
  set u : ℝ := M * η / a
  have hMη : M * η ≤ u * αn := by
    have hu : u * αn = (M * η) * (αn / a) := by dsimp [u]; ring
    rw [hu]
    exact le_mul_of_one_le_right (mul_nonneg hMPos.le hηPos.le) ((one_le_div ha0).mpr haLe)
  have hdProdOther : (∏ i ∈ Finset.univ.erase i₀, d i) ≤ αn ^ (r - 1) * (1 + u) ^ (r - 1) := by
    have hStep : ∀ i ∈ Finset.univ.erase i₀, d i ≤ αn * (1 + u) := fun i _ ↦ by
      have hmNonneg : 0 ≤ mFam i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith [hBal i, hbBound i]
    exact (Finset.prod_le_prod₀
      (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hStep).trans_eq (by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, mul_pow])
  have hCancelPow : (1 - δ n) * αn ≤ d i₀ * (1 + u) ^ (r - 1) := by
    have hd0 : 0 ≤ d i₀ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hSplit : (1 - δ n) * αn ^ r ≤ d i₀ * (αn ^ (r - 1) * (1 + u) ^ (r - 1)) :=
      (hProdN.trans_eq (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀)).symm).trans
        (mul_le_mul_of_nonneg_left hdProdOther hd0)
    have hrEq : r = (r - 1) + 1 := by omega
    have hPow : αn * αn ^ (r - 1) = αn ^ r := by conv_rhs => rw [hrEq, pow_succ']
    have h1 : ((1 - δ n) * αn) * αn ^ (r - 1) ≤ (d i₀ * (1 + u) ^ (r - 1)) * αn ^ (r - 1) := by
      rw [mul_assoc (1 - δ n), hPow, mul_assoc (d i₀), mul_comm ((1 + u) ^ (r - 1))]
      exact hSplit
    exact le_of_mul_le_mul_right h1 (pow_pos hαnPos (r - 1))
  have hbLeU : bFam i₀ ≤ u * αn := (hbBound i₀).trans hMη
  have hTotal : ((r : ℝ) + 1) * u + max (δ n) 0 ≤ ε := by
    have hu : ((r : ℝ) + 1) * u = (M * η / a) * ((r : ℝ) + 1) := by dsimp [u]; ring
    linarith [hηBound, hδN.trans (min_le_right _ _), hu]
  have hSumBM : bFam i₀ + mFam i₀ ≤ ε * αn :=
    uniform_stability_final_bound (by omega) ha0 haLe (hBal i₀) hCancelPow hbLeU
      (le_max_right _ _) ((hδN.trans (min_le_left _ _)).trans (by norm_num))
      (le_max_left _ _) (by positivity) hTotal
  have hRatioFinal : ((symmDiff (𝒜 n i₀) (uniformStarFinset (k n) j)).card : ℝ) /
      ((n - 1).choose (k n - 1) : ℝ) = (bFam i₀ + mFam i₀) / αn := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add,
      show ((n - 1).choose (k n - 1) : ℝ) = ((uniformStarFinset (k n) j).card : ℝ) by
        rw [card_uniformStarFinset hknPos j, Fintype.card_fin]]
    dsimp [bFam, mFam]; rw [← add_div, ← hStarDens]; field_simp [hChooseNPos.ne', hαnPos.ne']
  rwa [hRatioFinal, div_le_iff₀ hαnPos]

end Papers.arxiv_2606_15618
