module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.PermIntersecting
import Mathlib.Tactic.Positivity

/-!
# Paper Preliminaries: Bounds on $|\mathcal{A}_k|$, Graph Relabelings, and Spread Links

Formalizes the Section 2 foundation lemmas of
`permutations_paper_57.tex` (`arXiv:2605.26051v1`) on top of the
canonical permutation-family carriers in `PaperLib.Combinatorics.SetFamily.PermIntersecting`
and spread-family infrastructure in `PaperLib.Combinatorics.SetFamily.SpreadApproximation`:

1. **Lower and asymptotic bounds on $|\mathcal{A}_k|$**: exact integer
   inclusion-exclusion lower bound (`choose_mul_factorial_le_card_akPermFamily_add`), real lower
   bound (`card_akPermFamily_ge`), and asymptotic ratio limit (`tendsto_card_akPermFamily_div`).
2. **Star, link, and weak-spread bounds on perfect-matching subfamilies**:
`card_starAt_le_factorial_sub`,
   `card_linkAt_le_factorial_sub`, `maxDegreeAt_perfectMatchingGraphs`,
   `isWeaklySpread_perfectMatchingGraphs`, the graph realization `akGraphFamily`, and two-sided
   relabeling of arbitrary $(t + 2k)$-element partial permutations
   (`exists_translateFamily_of_isPartialPerm`).
3. **$(r, t)$-spreadness and greedy spread-link extraction**: `IsRTSpread`, its bridge to
`Finset.IsWeaklySpread`, and
   extracting an $r$-spread link from an inclusion-maximal heavy superset
   (`isRSpread_linkAt_of_maximal`, `exists_superset_linkAt_isRSpread`).

## Main declarations

- `Papers.arxiv_2605_26051.choose_mul_factorial_le_card_akPermFamily_add`,
  `Papers.arxiv_2605_26051.card_akPermFamily_ge`,
  `Papers.arxiv_2605_26051.tendsto_card_akPermFamily_div`
- `Papers.arxiv_2605_26051.card_starAt_le_factorial_sub`,
  `Papers.arxiv_2605_26051.card_linkAt_le_factorial_sub`,
  `Papers.arxiv_2605_26051.maxDegreeAt_perfectMatchingGraphs`,
  `Papers.arxiv_2605_26051.isWeaklySpread_perfectMatchingGraphs`
- `Papers.arxiv_2605_26051.akGraphFamily`, `Papers.arxiv_2605_26051.card_akGraphFamily`,
  `Papers.arxiv_2605_26051.akGraphFamily_subset_perfectMatchingGraphs`,
  `Papers.arxiv_2605_26051.isTIntersecting_akGraphFamily`,
  `Papers.arxiv_2605_26051.exists_translateFamily_of_isPartialPerm`
- `Papers.arxiv_2605_26051.IsRTSpread`, `Papers.arxiv_2605_26051.isWeaklySpread_of_isRTSpread`,
  `Papers.arxiv_2605_26051.isRSpread_linkAt_of_maximal`,
  `Papers.arxiv_2605_26051.exists_superset_linkAt_isRSpread`

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):

- `\label{conj:main}`: `Equiv.Perm.PermTIntersectingConjecture` (imported from
  `PaperLib.Combinatorics.SetFamily.PermIntersecting`).
- `\label{subsec:notation}`: `card_starAt_le_factorial_sub`, `card_linkAt_le_factorial_sub`,
  `maxDegreeAt_perfectMatchingGraphs`, `isWeaklySpread_perfectMatchingGraphs`,
  `exists_translateFamily_of_isPartialPerm`.
- `\label{lem:bound_A_k}`: `Equiv.Perm.card_akPermFamily_le`,
  `choose_mul_factorial_le_card_akPermFamily_add`, `card_akPermFamily_ge`,
  `tendsto_card_akPermFamily_div`.
- `\label{subsec:spread}`: `Finset.IsRSpread`, `IsRTSpread`, `isWeaklySpread_of_isRTSpread`.
- `\label{obs:finding_spread}`: `isRSpread_linkAt_of_maximal`,
  `exists_superset_linkAt_isRSpread`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26051

open Equiv.Perm Finset

/-! ### 1. Lower and asymptotic cardinality bounds on `𝒜_k` -/

section AkBounds

private def equivPermComplLocal {α : Type*} [DecidableEq α] (D : Finset α) :
    {σ : Equiv.Perm α // ∀ i ∈ D, σ i = i} ≃ Equiv.Perm {i : α // i ∉ D} where
  toFun τ :=
    have hFix : ∀ i ∈ D, τ.1 i = i := τ.2
    have hFixI : ∀ i ∈ D, τ.1⁻¹ i = i := fun i hi ↦ (inv_eq_iff_eq).mpr (hFix i hi).symm
    ⟨fun x ↦ ⟨τ.1 x.1, fun hM ↦ x.2 (τ.1.injective (hFix (τ.1 x.1) hM) ▸ hM)⟩,
     fun x ↦ ⟨τ.1⁻¹ x.1, fun hM ↦ x.2 (τ.1⁻¹.injective (hFixI (τ.1⁻¹ x.1) hM) ▸ hM)⟩,
     fun x ↦ Subtype.ext (τ.1.symm_apply_apply x.1),
     fun x ↦ Subtype.ext (τ.1.apply_symm_apply x.1)⟩
  invFun ρ :=
    ⟨⟨fun i ↦ if hi : i ∈ D then i else (ρ ⟨i, hi⟩).1,
      fun i ↦ if hi : i ∈ D then i else (ρ.symm ⟨i, hi⟩).1,
      fun i ↦ by
        by_cases hi : i ∈ D
        · simp only [hi, ↓reduceDIte]
        · have hρ : (ρ ⟨i, hi⟩).1 ∉ D := (ρ ⟨i, hi⟩).2
          simp only [hi, hρ, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply],
      fun i ↦ by
        by_cases hi : i ∈ D
        · simp only [hi, ↓reduceDIte]
        · have hρ : (ρ.symm ⟨i, hi⟩).1 ∉ D := (ρ.symm ⟨i, hi⟩).2
          simp only [hi, hρ, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]⟩,
     fun i hi ↦ by simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]⟩
  left_inv τ := by
    ext i
    by_cases hi : i ∈ D
    · change (if hi' : i ∈ D then i else _) = τ.1 i
      simp only [hi, ↓reduceDIte]
      exact (τ.2 i hi).symm
    · change (if hi' : i ∈ D then i else _) = τ.1 i
      simp only [hi, ↓reduceDIte]
      rfl
  right_inv ρ := by
    ext ⟨i, hi⟩
    change (if hi' : i ∈ D then i else _) = (ρ ⟨i, hi⟩).1
    simp only [hi, ↓reduceDIte]

private lemma card_perm_fix {α : Type*} [Fintype α] [DecidableEq α] (D : Finset α)
    [DecidablePred fun σ : Equiv.Perm α ↦ ∀ i ∈ D, σ i = i] :
    (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ i ∈ D, σ i = i).card =
      (Fintype.card α - D.card).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (equivPermComplLocal D), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe]

private lemma card_filter_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  have hImg :
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).image Fin.val = Finset.range m := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi,
      fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
  have hinj : Set.InjOn Fin.val
      ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m : Finset (Fin n)) : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  rw [← Finset.card_image_of_injOn hinj, hImg, Finset.card_range]

private lemma sum_card_fix_powersetCard (n t k r : ℕ) (htk : t + 2 * k ≤ n) :
    (t + 2 * k).choose r * (n - r).factorial =
      ∑ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card.choose r := by
  let T₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k
  have hT₀ : T₀.card = t + 2 * k := card_filter_lt n (t + 2 * k) htk
  have hLHS : (t + 2 * k).choose r * (n - r).factorial =
      ∑ S ∈ T₀.powersetCard r,
        ∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ S, σ i = i then 1 else 0 := by
    calc (t + 2 * k).choose r * (n - r).factorial
        = ∑ _S ∈ T₀.powersetCard r, (n - r).factorial := by
          rw [Finset.sum_const, Finset.card_powersetCard, hT₀, smul_eq_mul]
      _ = ∑ S ∈ T₀.powersetCard r,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ i = i).card :=
          Finset.sum_congr rfl fun S hS ↦ by
            rw [card_perm_fix, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
      _ = ∑ S ∈ T₀.powersetCard r,
            ∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ S, σ i = i then 1 else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.card_filter]
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i
  have hEq : (T₀.powersetCard r).filter (fun S ↦ ∀ i ∈ S, σ i = i) = F.powersetCard r := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨hST₀, hSr⟩, hfix⟩ ↦ ⟨fun i hi ↦ ?_, hSr⟩,
      fun ⟨hSF, hSr⟩ ↦ ⟨⟨fun i hi ↦ ?_, hSr⟩, fun i hi ↦ (Finset.mem_filter.mp (hSF hi)).2.2⟩⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hST₀ hi)).2, hfix i hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hSF hi)).2.1⟩
  rw [← Finset.card_filter, hEq, Finset.card_powersetCard]

/-- Integer inclusion-exclusion lower bound for `|𝒜_k|`: for `t + 2 * k ≤ n`,
`(t + 2 * k).choose k * (n - t - k)! ≤ (akPermFamily n t k).card +
  k * (t + 2 * k).choose k * (n - t - k - 1)!`. -/
theorem choose_mul_factorial_le_card_akPermFamily_add {n t k : ℕ} (h : t + 2 * k ≤ n) :
    (t + 2 * k).choose k * (n - t - k).factorial ≤
      (akPermFamily n t k).card + k * (t + 2 * k).choose k * (n - t - k - 1).factorial := by
  have hS1 := sum_card_fix_powersetCard n t k (t + k) h
  have hS2 := sum_card_fix_powersetCard n t k (t + k + 1) h
  have hId : (t + k + 1) * (t + 2 * k).choose (t + k + 1) = k * (t + 2 * k).choose k := by
    rw [mul_comm, Nat.choose_succ_right_eq, show t + 2 * k - (t + k) = k by omega,
      ← Nat.choose_symm (by omega : t + k ≤ t + 2 * k),
      show t + 2 * k - (t + k) = k by omega, mul_comm]
  have hSub1 : n - (t + k) = n - t - k := Nat.sub_add_eq n t k
  have hSub2 : n - (t + k + 1) = n - t - k - 1 := by omega
  have hPointwise : ∀ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card.choose (t + k) ≤
        (if σ ∈ akPermFamily n t k then 1 else 0) +
          (t + k + 1) *
            (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card.choose
              (t + k + 1) := by
    intro σ
    set j := (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card
    by_cases hlt : j < t + k
    · rw [Nat.choose_eq_zero_of_lt hlt]
      exact Nat.zero_le _
    · by_cases heq : j = t + k
      · have hmem : σ ∈ akPermFamily n t k := mem_akPermFamily_iff.mpr (by omega)
        simp [heq, hmem]
      · have hge : t + k + 1 ≤ j := by omega
        have hIdj : (t + k + 1) * j.choose (t + k + 1) = (j - (t + k)) * j.choose (t + k) := by
          rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
        have hj1 : 1 ≤ j - (t + k) := by omega
        calc j.choose (t + k) = 1 * j.choose (t + k) := (one_mul _).symm
          _ ≤ (j - (t + k)) * j.choose (t + k) := Nat.mul_le_mul_right _ hj1
          _ = (t + k + 1) * j.choose (t + k + 1) := hIdj.symm
          _ ≤ (if σ ∈ akPermFamily n t k then 1 else 0) + (t + k + 1) * j.choose (t + k + 1) :=
              Nat.le_add_left _ _
  have hSum := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) ↦
    hPointwise σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hS1, ← hS2, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
    ← Nat.choose_symm (by omega : t + k ≤ t + 2 * k),
    show t + 2 * k - (t + k) = k by omega, hSub1, hSub2] at hSum
  calc (t + 2 * k).choose k * (n - t - k).factorial
      ≤ (akPermFamily n t k).card +
          (t + k + 1) * ((t + 2 * k).choose (t + k + 1) * (n - t - k - 1).factorial) := hSum
    _ = (akPermFamily n t k).card +
          ((t + k + 1) * (t + 2 * k).choose (t + k + 1)) * (n - t - k - 1).factorial := by ring
    _ = (akPermFamily n t k).card + k * (t + 2 * k).choose k * (n - t - k - 1).factorial := by
          rw [hId]

/-- Quantitative real lower bound for `|𝒜_k|`: for `t + 2 * k ≤ n` and `t + k < n`,
`(1 - k / (n - t - k)) * ((t + 2 * k).choose k * (n - t - k)!) ≤ |𝒜_k|`. -/
theorem card_akPermFamily_ge {n t k : ℕ} (h : t + 2 * k ≤ n) (hlt : t + k < n) :
    (1 - (k : ℝ) / ((n - t - k : ℕ) : ℝ)) *
        (((t + 2 * k).choose k * (n - t - k).factorial : ℕ) : ℝ) ≤
      ((akPermFamily n t k).card : ℝ) := by
  have hNat : ((t + 2 * k).choose k * (n - t - k).factorial : ℝ) ≤
      ((akPermFamily n t k).card : ℝ) +
        (k : ℝ) * ((t + 2 * k).choose k : ℝ) * ((n - t - k - 1).factorial : ℝ) := by
    exact_mod_cast choose_mul_factorial_le_card_akPermFamily_add h
  have hPos : (0 : ℝ) < ((n - t - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t - k)
  have hFac : ((n - t - k).factorial : ℝ) =
      ((n - t - k : ℕ) : ℝ) * ((n - t - k - 1).factorial : ℝ) := by
    have hEq : n - t - k = (n - t - k - 1) + 1 := by omega
    have hSubCast : ((n - t - k - 1 : ℕ) : ℝ) + 1 = ((n - t - k : ℕ) : ℝ) := by
      exact_mod_cast hEq.symm
    conv_lhs => rw [hEq, Nat.factorial_succ]
    push_cast
    rw [hSubCast]
  have hDiv : (k : ℝ) / ((n - t - k : ℕ) : ℝ) *
      (((t + 2 * k).choose k * (n - t - k).factorial : ℕ) : ℝ) =
      (k : ℝ) * ((t + 2 * k).choose k : ℝ) * ((n - t - k - 1).factorial : ℝ) := by
    push_cast
    rw [hFac]
    field_simp
  rw [sub_mul, one_mul, hDiv]
  push_cast at hNat ⊢
  linarith

/-- Asymptotic form of `|𝒜_k|`: if `t + 2 * k ≤ n`, `t + k < n`, and `k = o(n - t - k)` along
a filter `l`, then `|𝒜_k| / ((t + 2 * k).choose k * (n - t - k)!) → 1` along `l`. -/
theorem tendsto_card_akPermFamily_div {ι : Type*} {l : Filter ι} {n t k : ι → ℕ}
    (hle : ∀ᶠ i in l, t i + 2 * k i ≤ n i)
    (hlt : ∀ᶠ i in l, t i + k i < n i)
    (ho : Filter.Tendsto (fun i ↦ (k i : ℝ) / ((n i - t i - k i : ℕ) : ℝ)) l (nhds 0)) :
    Filter.Tendsto
      (fun i ↦ ((akPermFamily (n i) (t i) (k i)).card : ℝ) /
        (((t i + 2 * k i).choose (k i) * (n i - t i - k i).factorial : ℕ) : ℝ))
      l (nhds 1) := by
  have hLow : (fun i ↦ 1 - (k i : ℝ) / ((n i - t i - k i : ℕ) : ℝ)) ≤ᶠ[l]
      (fun i ↦ ((akPermFamily (n i) (t i) (k i)).card : ℝ) /
        (((t i + 2 * k i).choose (k i) * (n i - t i - k i).factorial : ℕ) : ℝ)) := by
    filter_upwards [hle, hlt] with i hi1 hi2
    have hMpos : (0 : ℝ) < (((t i + 2 * k i).choose (k i) * (n i - t i - k i).factorial : ℕ) :
        ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)
    exact (le_div_iff₀ hMpos).mpr (card_akPermFamily_ge hi1 hi2)
  have hHigh : (fun i ↦ ((akPermFamily (n i) (t i) (k i)).card : ℝ) /
      (((t i + 2 * k i).choose (k i) * (n i - t i - k i).factorial : ℕ) : ℝ)) ≤ᶠ[l]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards with i
    have hMpos : (0 : ℝ) < (((t i + 2 * k i).choose (k i) * (n i - t i - k i).factorial : ℕ) :
        ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)
    exact (div_le_one hMpos).mpr (by exact_mod_cast card_akPermFamily_le (n i) (t i) (k i))
  have hTendLow : Filter.Tendsto (fun i ↦ 1 - (k i : ℝ) / ((n i - t i - k i : ℕ) : ℝ)) l
      (nhds 1) := by
    simpa using tendsto_const_nhds.sub ho
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hTendLow tendsto_const_nhds hLow hHigh

end AkBounds

/-! ### 2. Star/link bounds, weak spreadness, and relabeling -/

section PartialPermGraphs

/-- For any subfamily `ℱ ⊆ BooleanFunction.perfectMatchingGraphs n` and
`X : Finset (Fin n × Fin n)`, `(ℱ.starAt X).card ≤ (n - X.card)!`. -/
theorem card_starAt_le_factorial_sub {n : ℕ} {ℱ : Finset (Finset (Fin n × Fin n))}
    (hℱ : ℱ ⊆ BooleanFunction.perfectMatchingGraphs n) (X : Finset (Fin n × Fin n)) :
    (ℱ.starAt X).card ≤ (n - X.card).factorial :=
  (card_le_card (starAt_mono hℱ X)).trans (card_starAt_perfectMatchingGraphs_le X)

/-- For any subfamily `ℱ ⊆ BooleanFunction.perfectMatchingGraphs n` and
`X : Finset (Fin n × Fin n)`, `(ℱ.linkAt X).card ≤ (n - X.card)!`. -/
theorem card_linkAt_le_factorial_sub {n : ℕ} {ℱ : Finset (Finset (Fin n × Fin n))}
    (hℱ : ℱ ⊆ BooleanFunction.perfectMatchingGraphs n) (X : Finset (Fin n × Fin n)) :
    (ℱ.linkAt X).card ≤ (n - X.card).factorial := by
  rw [card_linkAt]
  exact card_starAt_le_factorial_sub hℱ X

/-- For `t ≤ n`, the maximum `t`-degree of `BooleanFunction.perfectMatchingGraphs n` is
`(n - t)!`. -/
theorem maxDegreeAt_perfectMatchingGraphs {n t : ℕ} (ht : t ≤ n) :
    (BooleanFunction.perfectMatchingGraphs n).maxDegreeAt t = (n - t).factorial := by
  refine le_antisymm
    (maxDegreeAt_le_iff.mpr fun X hX ↦ hX ▸ card_starAt_perfectMatchingGraphs_le X) ?_
  let I₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t
  let X₀ : Finset (Fin n × Fin n) := I₀.image (fun i ↦ (i, i))
  have hX₀_card : #X₀ = t := by
    rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    exact card_filter_lt n t ht
  have hX₀_pp : X₀.IsPartialPerm n := isPartialPerm_iff.mpr ⟨1, fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact BooleanFunction.mem_permGraph_iff.mpr rfl⟩
  calc (n - t).factorial
      = #((BooleanFunction.perfectMatchingGraphs n).starAt X₀) := by
          rw [card_starAt_perfectMatchingGraphs_eq hX₀_pp, hX₀_card]
    _ ≤ (BooleanFunction.perfectMatchingGraphs n).maxDegreeAt t :=
          card_starAt_le_maxDegreeAt _ hX₀_card

/-- For `t < n`, `BooleanFunction.perfectMatchingGraphs n` is weakly `((n - t) / e, t)`-spread. -/
theorem isWeaklySpread_perfectMatchingGraphs {n t : ℕ} (ht : t < n) :
    (BooleanFunction.perfectMatchingGraphs n).IsWeaklySpread
      (((n - t : ℕ) : ℝ) / Real.exp 1) t := by
  set m : ℕ := n - t
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hR_pos : 0 < (m : ℝ) / Real.exp 1 := div_pos hm_pos (Real.exp_pos 1)
  refine ⟨hR_pos, fun U hU ↦ ?_⟩
  rw [maxDegreeAt_perfectMatchingGraphs ht.le]
  by_cases hUn : #U ≤ n
  · set s : ℕ := #U - t
    have hsm : s ≤ m := by omega
    have hsp := (BooleanFunction.isSpreadFamily_perfectMatchingGraphs hm1).2.2
    let I₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < s
    let W₀ : Finset (Fin m × Fin m) := I₀.image (fun i ↦ (i, i))
    have hW₀_card : #W₀ = s := by
      rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      exact card_filter_lt m s hsm
    have hW₀_pp : W₀.IsPartialPerm m := isPartialPerm_iff.mpr ⟨1, fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact BooleanFunction.mem_permGraph_iff.mpr rfl⟩
    have hstar_m : #((BooleanFunction.perfectMatchingGraphs m).starAt W₀) = (m - s).factorial := by
      rw [card_starAt_perfectMatchingGraphs_eq hW₀_pp, hW₀_card]
    have hineq := hsp W₀
    rw [← starAt_def, hstar_m, hW₀_card, BooleanFunction.card_perfectMatchingGraphs] at hineq
    have hsub_eq : n - #U = m - s := by omega
    calc (#((BooleanFunction.perfectMatchingGraphs n).starAt U) : ℝ)
        ≤ ((n - #U).factorial : ℝ) := by exact_mod_cast card_starAt_perfectMatchingGraphs_le U
      _ = ((m - s).factorial : ℝ) := by rw [hsub_eq]
      _ ≤ (Real.exp 1 / (m : ℝ)) ^ s * (m.factorial : ℝ) := hineq
      _ = ((m : ℝ) / Real.exp 1)⁻¹ ^ (#U - t) * ((n - t).factorial : ℝ) := by rw [inv_div]
  · have hnot : ¬ U.IsPartialPerm n := fun hpp ↦ hUn (card_le_of_isPartialPerm hpp)
    rw [card_starAt_perfectMatchingGraphs_eq_zero hnot, Nat.cast_zero]
    positivity

/-- The graph-family realization of `Equiv.Perm.akPermFamily n t k` in
`BooleanFunction.perfectMatchingGraphs n`. -/
def akGraphFamily (n t k : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Equiv.Perm.akPermFamily n t k).image (BooleanFunction.permGraph n)

/-- Definitional unfolding of `akGraphFamily`. -/
theorem akGraphFamily_def (n t k : ℕ) :
    akGraphFamily n t k =
      (Equiv.Perm.akPermFamily n t k).image (BooleanFunction.permGraph n) := by rfl

@[simp, grind =]
theorem mem_akGraphFamily_iff {n t k : ℕ} {A : Finset (Fin n × Fin n)} :
    A ∈ akGraphFamily n t k ↔
      ∃ σ ∈ Equiv.Perm.akPermFamily n t k, BooleanFunction.permGraph n σ = A := by
  simp [akGraphFamily_def]

/-- `akGraphFamily n t k` has the same cardinality as `Equiv.Perm.akPermFamily n t k`. -/
theorem card_akGraphFamily (n t k : ℕ) :
    (akGraphFamily n t k).card = (Equiv.Perm.akPermFamily n t k).card := by
  rw [akGraphFamily_def]
  exact card_image_of_injective _ (BooleanFunction.permGraph_injective n)

/-- Every member of `akGraphFamily n t k` is a bipartite perfect matching graph. -/
theorem akGraphFamily_subset_perfectMatchingGraphs (n t k : ℕ) :
    akGraphFamily n t k ⊆ BooleanFunction.perfectMatchingGraphs n := by
  intro A hA
  obtain ⟨σ, _, rfl⟩ := mem_akGraphFamily_iff.mp hA
  exact BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩

/-- The graph-family realization `akGraphFamily n t k` is `t`-intersecting. -/
theorem isTIntersecting_akGraphFamily (n t k : ℕ) :
    ((akGraphFamily n t k : Finset (Finset (Fin n × Fin n))) :
      Set (Finset (Fin n × Fin n))).IsTIntersecting t := by
  rw [akGraphFamily_def, ← Equiv.Perm.isPermTIntersecting_iff_isTIntersecting_permGraph]
  exact Equiv.Perm.isPermTIntersecting_akPermFamily n t k

/-- Relabeling lemma: any partial permutation `T` of size `t + 2 * k` can be mapped by a two-sided
permutation translation so that intersecting `T` in at least `t + k` elements corresponds exactly
to membership in `Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)`. -/
theorem exists_translateFamily_of_isPartialPerm {n t k : ℕ} {T : Finset (Fin n × Fin n)}
    (hT : T.IsPartialPerm n) (hcard : T.card = t + 2 * k) :
    ∃ σ τ : Equiv.Perm (Fin n), ∀ π : Equiv.Perm (Fin n),
      t + k ≤ (BooleanFunction.permGraph n π ∩ T).card ↔
        π ∈ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k) := by
  classical
  have hle : t + 2 * k ≤ n := hcard ▸ card_le_of_isPartialPerm hT
  obtain ⟨ρ, hρ⟩ := isPartialPerm_iff.mp hT
  let D : Finset (Fin n) := T.image Prod.fst
  have hDcard : D.card = t + 2 * k := by
    rw [← hcard]
    exact card_image_of_injOn fun x hx y hy hEq ↦
      Prod.ext hEq (by rw [← BooleanFunction.mem_permGraph_iff.mp (hρ hx),
        ← BooleanFunction.mem_permGraph_iff.mp (hρ hy), hEq])
  let I₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < t + 2 * k
  have hI₀card : I₀.card = t + 2 * k := card_filter_lt n (t + 2 * k) hle
  have hC1 : Fintype.card {j : Fin n // j ∈ I₀} = Fintype.card {i : Fin n // i ∈ D} := by
    rw [Fintype.card_coe, Fintype.card_coe, hI₀card, hDcard]
  have hC2 : Fintype.card {j : Fin n // j ∉ I₀} = Fintype.card {i : Fin n // i ∉ D} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hI₀card, hDcard]
  let e₁ : {j : Fin n // j ∈ I₀} ≃ {i : Fin n // i ∈ D} := Fintype.equivOfCardEq hC1
  let e₂ : {j : Fin n // j ∉ I₀} ≃ {i : Fin n // i ∉ D} := Fintype.equivOfCardEq hC2
  let τ₀ : Equiv.Perm (Fin n) :=
    ⟨fun j ↦ if hj : j ∈ I₀ then (e₁ ⟨j, hj⟩).1 else (e₂ ⟨j, hj⟩).1,
     fun i ↦ if hi : i ∈ D then (e₁.symm ⟨i, hi⟩).1 else (e₂.symm ⟨i, hi⟩).1,
     fun j ↦ by
       by_cases hj : j ∈ I₀
       · simp [hj, (e₁ ⟨j, hj⟩).2]
       · simp [hj, (e₂ ⟨j, hj⟩).2],
     fun i ↦ by
       by_cases hi : i ∈ D
       · simp [hi, (e₁.symm ⟨i, hi⟩).2]
       · simp [hi, (e₂.symm ⟨i, hi⟩).2]⟩
  have hτ₀_mem : ∀ j : Fin n, τ₀ j ∈ D ↔ (j : ℕ) < t + 2 * k := fun j ↦ by
    by_cases hj : j ∈ I₀
    · have hj' : (j : ℕ) < t + 2 * k := (mem_filter.mp hj).2
      have hmem : (e₁ ⟨j, hj⟩).1 ∈ D := (e₁ ⟨j, hj⟩).2
      simp [τ₀, hj, hj', hmem]
    · have hj' : ¬ (j : ℕ) < t + 2 * k := fun h ↦ hj (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hnot : (e₂ ⟨j, hj⟩).1 ∉ D := (e₂ ⟨j, hj⟩).2
      simp [τ₀, hj, hj', hnot]
  refine ⟨ρ * τ₀, τ₀⁻¹, fun π ↦ ?_⟩
  rw [Equiv.Perm.mem_translateFamily_iff, Equiv.Perm.mem_akPermFamily_iff]
  have hCardEq : (BooleanFunction.permGraph n π ∩ T).card =
      (Finset.univ.filter fun j : Fin n ↦
        (j : ℕ) < t + 2 * k ∧ ((ρ * τ₀)⁻¹ * π * (τ₀⁻¹)⁻¹) j = j).card := by
    symm
    refine card_nbij' (fun j ↦ (τ₀ j, ρ (τ₀ j))) (fun x ↦ τ₀⁻¹ x.1) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjlt, hjfix⟩ := (mem_filter.mp (mem_coe.mp hj)).2
      have hτD : τ₀ j ∈ D := (hτ₀_mem j).2 hjlt
      obtain ⟨x, hxT, hx1⟩ := mem_image.mp hτD
      have hx2 : ρ (τ₀ j) = x.2 := hx1 ▸ BooleanFunction.mem_permGraph_iff.mp (hρ hxT)
      have hTmem : (τ₀ j, ρ (τ₀ j)) ∈ T := by
        convert hxT using 1
        exact Prod.ext hx1.symm hx2
      have hπeq : π (τ₀ j) = ρ (τ₀ j) := by
        have h1 : τ₀⁻¹ (ρ⁻¹ (π (τ₀ j))) = j := by
          simpa [Equiv.Perm.mul_apply, mul_inv_rev] using hjfix
        have h2 : ρ⁻¹ (π (τ₀ j)) = τ₀ j := by
          simpa using congrArg τ₀ h1
        simpa using congrArg ρ h2
      exact mem_coe.mpr (mem_inter.mpr ⟨BooleanFunction.mem_permGraph_iff.mpr hπeq, hTmem⟩)
    · intro x hx
      obtain ⟨hxπ, hxT⟩ := mem_inter.mp (mem_coe.mp hx)
      have hx1D : x.1 ∈ D := mem_image.mpr ⟨x, hxT, rfl⟩
      have hlt : (τ₀⁻¹ x.1 : ℕ) < t + 2 * k := (hτ₀_mem (τ₀⁻¹ x.1)).1 (by simpa using hx1D)
      have hπ : π x.1 = x.2 := BooleanFunction.mem_permGraph_iff.mp hxπ
      have hρx : ρ x.1 = x.2 := BooleanFunction.mem_permGraph_iff.mp (hρ hxT)
      have hfix : ((ρ * τ₀)⁻¹ * π * (τ₀⁻¹)⁻¹) (τ₀⁻¹ x.1) = τ₀⁻¹ x.1 := by
        simp [Equiv.Perm.mul_apply, mul_inv_rev, hπ, ← hρx]
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hlt, hfix⟩)
    · intro j _; simp
    · intro x hx
      obtain ⟨_, hxT⟩ := mem_inter.mp (mem_coe.mp hx)
      have hρx : ρ x.1 = x.2 := BooleanFunction.mem_permGraph_iff.mp (hρ hxT)
      exact Prod.ext (by simp) (by simp [hρx])
  rw [hCardEq]

end PartialPermGraphs

/-! ### 3. `(r, t)`-spreadness and maximal spread-link extraction -/

section FindingSpread

/-- A finite set family `ℱ` on a ground type `α` is `(r, t)`-spread (`r > 0`) if for every
`t`-element subset `T` whose link `ℱ.linkAt T` is nonempty, `ℱ.linkAt T` is `r`-spread (so
`|ℱ[T ∪ S]| ≤ r⁻¹ ^ |S| * |ℱ[T]|` for all `T` with `|T| = t` and all disjoint `S`). -/
def IsRTSpread {α : Type*} [DecidableEq α] (r : ℝ) (t : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  0 < r ∧ ∀ T : Finset α, #T = t → (ℱ.linkAt T).Nonempty → (ℱ.linkAt T).IsRSpread r

/-- Definitional unfolding of `IsRTSpread`. -/
theorem isRTSpread_def {α : Type*} [DecidableEq α] (r : ℝ) (t : ℕ) (ℱ : Finset (Finset α)) :
    IsRTSpread r t ℱ =
      (0 < r ∧ ∀ T : Finset α, #T = t → (ℱ.linkAt T).Nonempty → (ℱ.linkAt T).IsRSpread r) := by
  rfl

@[simp, grind =]
theorem isRTSpread_iff {α : Type*} [DecidableEq α] {r : ℝ} {t : ℕ} {ℱ : Finset (Finset α)} :
    IsRTSpread r t ℱ ↔
      0 < r ∧ ∀ T : Finset α, #T = t → (ℱ.linkAt T).Nonempty → (ℱ.linkAt T).IsRSpread r := by
  rfl

/-- Every `(r, t)`-spread family on a finite ground type is weakly `(r, t)`-spread. -/
theorem isWeaklySpread_of_isRTSpread {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℝ} {t : ℕ} {ℱ : Finset (Finset α)} (h : IsRTSpread r t ℱ) :
    ℱ.IsWeaklySpread r t := by
  have hr : 0 < r := h.1
  refine ⟨hr, fun U hU ↦ ?_⟩
  obtain ⟨T, hTU, hTcard⟩ := exists_subset_card_eq hU
  by_cases hne : (ℱ.linkAt T).Nonempty
  · have hsp := (h.2 T hTcard hne).2.2 (U \ T)
    have hdisj : Disjoint T (U \ T) := disjoint_sdiff_self_right
    have hunion : T ∪ (U \ T) = U := union_sdiff_of_subset hTU
    have hcard_diff : #(U \ T) = #U - t := by rw [card_sdiff_of_subset hTU, hTcard]
    rw [card_starAt_linkAt_of_disjoint ℱ hdisj, hunion, card_linkAt, hcard_diff] at hsp
    exact hsp.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_starAt_le_maxDegreeAt ℱ hTcard) (by positivity))
  · have hstarT : #(ℱ.starAt T) = 0 := by
      rw [← card_linkAt]; exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hstarU : #(ℱ.starAt U) = 0 :=
      Nat.le_zero.mp ((card_le_card (starAt_anti ℱ hTU)).trans_eq hstarT)
    rw [hstarU, Nat.cast_zero]
    positivity

private lemma isRSpread_linkAt_of_rel_maximal {α : Type*} [DecidableEq α] {r : ℝ} (hr : 0 < r)
    {ℱ : Finset (Finset α)} {X₀ X : Finset α} (hX₀X : X₀ ⊆ X)
    (hne : (ℱ.starAt X).Nonempty)
    (hle : r⁻¹ ^ (#X - #X₀) * (#(ℱ.starAt X₀) : ℝ) ≤ (#(ℱ.starAt X) : ℝ))
    (hmax : ∀ Y : Finset α, X ⊂ Y → Y ⊆ ℱ.biUnion id ∪ X →
      (#(ℱ.starAt Y) : ℝ) < r⁻¹ ^ (#Y - #X₀) * (#(ℱ.starAt X₀) : ℝ)) :
    (ℱ.linkAt X).IsRSpread r := by
  refine ⟨hr, card_pos.mp (by rw [card_linkAt]; exact hne.card_pos), fun Z ↦ ?_⟩
  by_cases hZ : Z = ∅
  · subst hZ; simp
  · by_cases hdisj : Disjoint X Z
    · have hlt : #X < #(X ∪ Z) := by
        rw [card_union_of_disjoint hdisj]
        exact Nat.lt_add_of_pos_right (nonempty_iff_ne_empty.mpr hZ).card_pos
      have hssub : X ⊂ X ∪ Z := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun h ↦ by
        rw [← h] at hlt; exact lt_irrefl _ hlt⟩
      have hle_XZ : (#(ℱ.starAt (X ∪ Z)) : ℝ) ≤
          r⁻¹ ^ (#(X ∪ Z) - #X₀) * (#(ℱ.starAt X₀) : ℝ) := by
        by_cases hsubU : X ∪ Z ⊆ ℱ.biUnion id ∪ X
        · exact (hmax (X ∪ Z) hssub hsubU).le
        · have hemp : ℱ.starAt (X ∪ Z) = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦
            hsubU ((mem_starAt.mp hA).2.trans fun _x hx ↦
              mem_union_left X (mem_biUnion.mpr ⟨A, (mem_starAt.mp hA).1, hx⟩))
          rw [hemp, card_empty, Nat.cast_zero]
          positivity
      have hcard_eq : #(X ∪ Z) - #X₀ = #Z + (#X - #X₀) := by
        have h1 := card_union_of_disjoint hdisj
        have h2 := card_le_card hX₀X
        omega
      rw [card_starAt_linkAt_of_disjoint ℱ hdisj, card_linkAt]
      calc (#(ℱ.starAt (X ∪ Z)) : ℝ)
          ≤ r⁻¹ ^ (#(X ∪ Z) - #X₀) * (#(ℱ.starAt X₀) : ℝ) := hle_XZ
        _ = r⁻¹ ^ #Z * (r⁻¹ ^ (#X - #X₀) * (#(ℱ.starAt X₀) : ℝ)) := by
            rw [hcard_eq, pow_add]; ring
        _ ≤ r⁻¹ ^ #Z * (#(ℱ.starAt X) : ℝ) :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg (inv_nonneg.mpr hr.le) #Z)
    · have hemp : (ℱ.linkAt X).starAt Z = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hdisj ((disjoint_of_mem_linkAt (mem_starAt.mp hP).1).symm.mono_right (mem_starAt.mp hP).2)
      rw [hemp, card_empty, Nat.cast_zero]
      positivity

/-- If `X` is inclusion-maximal among heavy supersets (meaning `r⁻¹ ^ #X * #ℱ ≤ #(ℱ.linkAt X)`
and every proper superset `Y ⊃ X` in `ℱ.biUnion id ∪ X` has `#(ℱ.linkAt Y) < r⁻¹ ^ #Y * #ℱ`),
then `ℱ.linkAt X` is `r`-spread. -/
theorem isRSpread_linkAt_of_maximal {α : Type*} [DecidableEq α] {r : ℝ} (hr : 0 < r)
    {ℱ : Finset (Finset α)} {X : Finset α}
    (hne : (ℱ.starAt X).Nonempty)
    (hle : r⁻¹ ^ #X * (#ℱ : ℝ) ≤ (#(ℱ.linkAt X) : ℝ))
    (hmax : ∀ Y : Finset α, X ⊂ Y → Y ⊆ ℱ.biUnion id ∪ X →
      (#(ℱ.linkAt Y) : ℝ) < r⁻¹ ^ #Y * (#ℱ : ℝ)) :
    (ℱ.linkAt X).IsRSpread r := by
  refine isRSpread_linkAt_of_rel_maximal hr (empty_subset X) hne ?_ ?_
  · simpa [card_linkAt] using hle
  · intro Y hXY hYU
    simpa [card_linkAt] using hmax Y hXY hYU

/-- Given `X₀` with `(ℱ.starAt X₀).Nonempty` and `0 < r`, there exists a superset `Y ⊇ X₀`
in `ℱ.biUnion id ∪ X₀` such that `ℱ.linkAt Y` is `r`-spread, `(ℱ.starAt Y).Nonempty`, and
`r⁻¹ ^ (#Y - #X₀) * #(ℱ.starAt X₀) ≤ #(ℱ.starAt Y)`. -/
theorem exists_superset_linkAt_isRSpread {α : Type*} [DecidableEq α] {r : ℝ} (hr : 0 < r)
    {ℱ : Finset (Finset α)} {X₀ : Finset α} (hne : (ℱ.starAt X₀).Nonempty) :
    ∃ Y : Finset α, X₀ ⊆ Y ∧ Y ⊆ ℱ.biUnion id ∪ X₀ ∧ (ℱ.linkAt Y).IsRSpread r ∧
      r⁻¹ ^ (#Y - #X₀) * (#(ℱ.starAt X₀) : ℝ) ≤ (#(ℱ.starAt Y) : ℝ) ∧
      (ℱ.starAt Y).Nonempty := by
  let U : Finset α := ℱ.biUnion id ∪ X₀
  let 𝒞 : Finset (Finset α) :=
    U.powerset.filter fun Y ↦
      X₀ ⊆ Y ∧ r⁻¹ ^ (#Y - #X₀) * (#(ℱ.starAt X₀) : ℝ) ≤ (#(ℱ.starAt Y) : ℝ)
  have hX₀mem : X₀ ∈ 𝒞 := by
    refine mem_filter.mpr ⟨mem_powerset.mpr subset_union_right, Subset.rfl, ?_⟩
    simp
  obtain ⟨Y, hYmem, hYmax⟩ := exists_max_image 𝒞 Finset.card ⟨X₀, hX₀mem⟩
  obtain ⟨hYU_pow, hX₀Y, hYheavy⟩ := mem_filter.mp hYmem
  have hYU : Y ⊆ U := mem_powerset.mp hYU_pow
  have hYstar_ne : (ℱ.starAt Y).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have h0 : r⁻¹ ^ (#Y - #X₀) * (#(ℱ.starAt X₀) : ℝ) ≤ 0 := by simpa [hemp] using hYheavy
    have hX₀pos : (0 : ℝ) < (#(ℱ.starAt X₀) : ℝ) := by exact_mod_cast hne.card_pos
    have hpos : 0 < r⁻¹ ^ (#Y - #X₀) * (#(ℱ.starAt X₀) : ℝ) :=
      mul_pos (pow_pos (inv_pos.mpr hr) _) hX₀pos
    linarith
  have hmax : ∀ Z : Finset α, Y ⊂ Z → Z ⊆ ℱ.biUnion id ∪ Y →
      (#(ℱ.starAt Z) : ℝ) < r⁻¹ ^ (#Z - #X₀) * (#(ℱ.starAt X₀) : ℝ) := by
    intro Z hYZ hZYU
    have hZU : Z ⊆ U := hZYU.trans (union_subset subset_union_left hYU)
    have hlt : #Y < #Z := card_lt_card hYZ
    have hnot : Z ∉ 𝒞 := fun hm ↦ not_lt_of_ge (hYmax Z hm) hlt
    simp only [𝒞, mem_filter, mem_powerset, hZU, true_and, hX₀Y.trans hYZ.subset, not_le] at hnot
    exact hnot
  exact ⟨Y, hX₀Y, hYU, isRSpread_linkAt_of_rel_maximal hr hX₀Y hYstar_ne hYheavy hmax,
    hYheavy, hYstar_ne⟩

end FindingSpread

end Papers.arxiv_2605_26051

end
