module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames
public import Papers.arxiv_2608_04924.Balancing
public import Papers.arxiv_2608_04924.SliceRank

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Subgame Block Rank Dichotomy, `LemmaSubgameAdd`, and `CorollaryNonZero`

Formalizes item 4 of `RemarkR` (including the repaired dichotomy for nonzero-slice blocks),
the subgame convex-combination lemma (`LemmaSubgameAdd`), and the positive-entry perturbation
theorem (`CorollaryNonZero`) from Section 3 of Jan Draisma, Linda Hoyer, and Irem Portakal,
*"On the dimensions of correlated equilibrium polytopes of generic games"* (`arXiv:2608.04924`,
CC BY 4.0).

## Main declarations

- `Papers.arxiv_2608_04924.subtensor`:
  restriction of a tensor `p` to a subgame block $\prod_i M^{(i)}_{a_i}$.
- `Papers.arxiv_2608_04924.remarkR_four_zero_of_slice_eq_zero`,
  `Papers.arxiv_2608_04924.remarkR_four_cases`,
  `Papers.arxiv_2608_04924.subtensor_eq_zero_of_exists_zero`:
  formalization of `RemarkR` item 4: vanishing when a slice in the block vanishes, and the
  rank-1 positive / identically-zero dichotomy when all slices in the block are nonzero.
- `Papers.arxiv_2608_04924.lemmaSubgameAdd`, `Papers.arxiv_2608_04924.lemmaSubgameAdd_Ioo`:
  adjoining a correlated equilibrium of a nonzero-slice block subgame to a balanced `p ∈ P_G`
  (`LemmaSubgameAdd`).
- `Papers.arxiv_2608_04924.corollaryNonZero`:
  arbitrarily small perturbation yielding an everywhere-positive `p' ∈ P_{G'}` with
  `r(p') ≥ r(p)` (`CorollaryNonZero`).

## Source correspondence

In `arXiv_version.tex`:
- Section 3 (`\label{RemarkR}` item 4, lines 481–492): `subtensor`,
  `remarkR_four_zero_of_slice_eq_zero`, `remarkR_four_cases`.
- Section 3 (`\label{LemmaSubgameAdd}`, lines 494–518): `lemmaSubgameAdd_Ioo`,
  `lemmaSubgameAdd`.
- Section 3 (`\label{CorollaryNonZero}`, lines 520–547): `corollaryNonZero`.

## Formalization Notes

- In `arXiv_version.tex` lines 483–490 (`\label{RemarkR}` item 4), the paper claims that if no
  slice in $M^{(i)}_{a_i}$ vanishes then the sub-block $\tilde{p}$ is a positive rank-1 tensor
  $y^{(1)} \otimes \dots \otimes y^{(n)}$. As shown by the paper's own $3 \times 3$ point $p$ in
  `Example 3.4` (line 324), $\tilde{p}$ can still be identically zero even when every slice
  $p_{-i,k}$ is nonzero. We prove the corrected dichotomy (`remarkR_four_cases`): either
  $\tilde{p} = 0$, or every entry of $\tilde{p}$ is strictly positive and $\tilde{p}$ factors as
  a positive rank-1 tensor; this suffices for `corollaryNonZero`
  (`subtensor_eq_zero_of_exists_zero`).
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators

section SubgameBlockAndNonZero

/-- Sub-block tensor $\tilde{p} = (p_{j_1, \dots, j_n})_{j_i \in T_i}$ on `∀ j, ↥(T j)`. -/
def subtensor {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    (p : (∀ j, S j) → ℝ) : (∀ j, ↥(T j)) → ℝ :=
  fun a ↦ p (fun j ↦ (a j).1)

theorem subtensor_def {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    (p : (∀ j, S j) → ℝ) :
    subtensor T p = fun a ↦ p (fun j ↦ (a j).1) := by
  rfl

@[simp]
theorem subtensor_apply {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    (p : (∀ j, S j) → ℝ) (a : ∀ j, ↥(T j)) :
    subtensor T p a = p (fun j ↦ (a j).1) := by
  rfl

theorem subtensor_nonneg {ι : Type*} {S : ι → Type*} (T : ∀ i, Finset (S i))
    {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) (a : ∀ j, ↥(T j)) :
    0 ≤ subtensor T p a :=
  hp _

theorem zero_notMem_nonzeroSliceRange {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) (i : ι) :
    (0 : OtherStrategies S i → ℝ) ∉ nonzeroSliceRange p i := by
  rw [mem_nonzeroSliceRange_iff]
  rintro ⟨k, hk, hk0⟩
  exact hk ((sliceCond_eq_zero_iff hp).mp hk0)

/-- **Remark (`RemarkR`, item 4, vanishing case)**: if some slice in a block `sliceFiber p i (w i)`
is zero, then the sub-block tensor `subtensor` vanishes identically. -/
theorem remarkR_four_zero_of_slice_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a)
    (w : ∀ i, OtherStrategies S i → ℝ)
    (hzero : ∃ i, ∃ k ∈ sliceFiber p i (w i), tensorSlice p i k = 0) :
    subtensor (fun i ↦ sliceFiber p i (w i)) p = 0 := by
  obtain ⟨i, k, hk_mem, hk0⟩ := hzero
  have hwi : w i = 0 := by
    rw [← mem_sliceFiber_iff.mp hk_mem, sliceCond_of_slice_eq_zero hk0]
  ext a
  rw [subtensor_apply, Pi.zero_apply]
  have hai : (a i).1 ∈ sliceFiber p i (w i) := (a i).2
  have hai_cond : sliceCond p i (a i).1 = 0 := (mem_sliceFiber_iff.mp hai).trans hwi
  have hai_slice : tensorSlice p i (a i).1 = 0 := (sliceCond_eq_zero_iff hp).mp hai_cond
  let rest : OtherStrategies S i := fun j ↦ (a j.1).1
  have hca : combineAction i (a i).1 rest = fun j ↦ (a j).1 := by
    ext j
    by_cases hji : j = i
    · rcases hji with rfl; simp
    · simp [combineAction_ne, rest, hji]
  have hev := congr_fun hai_slice rest
  rwa [tensorSlice_apply, hca] at hev

/-- **Remark (`RemarkR`, item 4, corrected dichotomy)**: if every slice in each block
`sliceFiber p i (w i)` is nonzero, then either the sub-block tensor vanishes identically or every
entry of the sub-block tensor is strictly positive and it factors as a positive rank-1 tensor. -/
theorem remarkR_four_cases {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a)
    (w : ∀ i, OtherStrategies S i → ℝ)
    (hnz : ∀ i, ∀ k ∈ sliceFiber p i (w i), tensorSlice p i k ≠ 0) :
    subtensor (fun i ↦ sliceFiber p i (w i)) p = 0 ∨
      ((∀ a, 0 < subtensor (fun i ↦ sliceFiber p i (w i)) p a) ∧
        ∃ y : ∀ i, ↥(sliceFiber p i (w i)) → ℝ,
          (∀ i k, 0 < y i k) ∧ subtensor (fun i ↦ sliceFiber p i (w i)) p = productTensor y) := by
  classical
  let T := fun i ↦ sliceFiber p i (w i)
  by_cases hzero : subtensor T p = 0
  · exact Or.inl hzero
  · right
    have hex : ∃ a₀ : ∀ j, ↥(T j), subtensor T p a₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hzero (funext hall)
    obtain ⟨a₀, ha₀_ne⟩ := hex
    have ha₀_pos : 0 < subtensor T p a₀ :=
      lt_of_le_of_ne (subtensor_nonneg T hp a₀) ha₀_ne.symm
    let lam (i : ι) (k : ↥(T i)) : ℝ := ∑ b : OtherStrategies S i, tensorSlice p i k.1 b
    have hlam_pos : ∀ i (k : ↥(T i)), 0 < lam i k := fun i k ↦
      (sum_tensorSlice_pos_iff hp i k.1).mpr (hnz i k.1 k.2)
    have hslice_rel : ∀ i (k : ↥(T i)) (b : OtherStrategies S i),
        lam i (a₀ i) * p (combineAction i k.1 b) =
          lam i k * p (combineAction i (a₀ i).1 b) := by
      intro i k b
      have hk_cond : sliceCond p i k.1 = w i := mem_sliceFiber_iff.mp k.2
      have ha_cond : sliceCond p i (a₀ i).1 = w i := mem_sliceFiber_iff.mp (a₀ i).2
      have h1 := congr_fun (sum_slice_smul_sliceCond hp i k.1) b
      have h2 := congr_fun (sum_slice_smul_sliceCond hp i (a₀ i).1) b
      rw [hk_cond, Pi.smul_apply, smul_eq_mul, tensorSlice_apply] at h1
      rw [ha_cond, Pi.smul_apply, smul_eq_mul, tensorSlice_apply] at h2
      change lam i k * w i b = p (combineAction i k.1 b) at h1
      change lam i (a₀ i) * w i b = p (combineAction i (a₀ i).1 b) at h2
      rw [← h1, ← h2]
      ring
    have hrel : ∀ (a : ∀ j, ↥(T j)) (s : Finset ι),
        let mix : ∀ j, S j := fun j ↦ if j ∈ s then (a j).1 else (a₀ j).1
        (∏ i ∈ s, lam i (a₀ i)) * p mix = (∏ i ∈ s, lam i (a i)) * subtensor T p a₀ := by
      intro a s
      induction s using Finset.induction_on with
      | empty => simp [subtensor_apply]
      | @insert i s hi ih =>
        dsimp only at ih ⊢
        let b : ∀ j, S j := fun j ↦ if j ∈ s then (a j).1 else (a₀ j).1
        let b' : ∀ j, S j := fun j ↦ if j ∈ insert i s then (a j).1 else (a₀ j).1
        let rest : OtherStrategies S i := fun j ↦ b j.1
        have hcb : combineAction i (a₀ i).1 rest = b := by
          ext j
          by_cases hji : j = i
          · rcases hji with rfl; simp [b, hi]
          · simp [combineAction_ne, rest, hji]
        have hcb' : combineAction i (a i).1 rest = b' := by
          ext j
          by_cases hji : j = i
          · rcases hji with rfl; simp [b']
          · simp [combineAction_ne, rest, b, b', hji]
        have hstep : lam i (a₀ i) * p b' = lam i (a i) * p b := by
          simpa [hcb, hcb'] using hslice_rel i (a i) rest
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        calc (lam i (a₀ i) * ∏ j ∈ s, lam j (a₀ j)) * p b'
            = (∏ j ∈ s, lam j (a₀ j)) * (lam i (a₀ i) * p b') := by ring
          _ = (∏ j ∈ s, lam j (a₀ j)) * (lam i (a i) * p b) := by rw [hstep]
          _ = lam i (a i) * ((∏ j ∈ s, lam j (a₀ j)) * p b) := by ring
          _ = lam i (a i) * ((∏ j ∈ s, lam j (a j)) * subtensor T p a₀) := by rw [ih]
          _ = (lam i (a i) * ∏ j ∈ s, lam j (a j)) * subtensor T p a₀ := by ring
    have hall : ∀ a : ∀ j, ↥(T j),
        (∏ i, lam i (a₀ i)) * subtensor T p a = (∏ i, lam i (a i)) * subtensor T p a₀ := by
      intro a
      simpa [subtensor_apply] using hrel a Finset.univ
    have hprod_pos : ∀ a : ∀ j, ↥(T j), 0 < ∏ i, lam i (a i) := fun a ↦
      Finset.prod_pos fun i _ ↦ hlam_pos i (a i)
    have hpos : ∀ a : ∀ j, ↥(T j), 0 < subtensor T p a := by
      intro a
      have heq := hall a
      have hrhs : 0 < (∏ i, lam i (a i)) * subtensor T p a₀ := mul_pos (hprod_pos a) ha₀_pos
      nlinarith [hprod_pos a₀]
    let i₀ : ι := Classical.arbitrary ι
    let y : ∀ i, ↥(T i) → ℝ := fun i k ↦
      (if i = i₀ then subtensor T p a₀ else 1) * (lam i k / lam i (a₀ i))
    refine ⟨hpos, y, fun i k ↦ ?_, funext fun a ↦ ?_⟩
    · refine mul_pos ?_ (div_pos (hlam_pos i k) (hlam_pos i (a₀ i)))
      split_ifs
      · exact ha₀_pos
      · exact zero_lt_one
    · rw [productTensor_apply]
      have hscale :
          (∏ i : ι, (if i = i₀ then subtensor T p a₀ else 1)) = subtensor T p a₀ := by
        simp
      have hratio :
          (∏ i : ι, lam i (a i) / lam i (a₀ i)) =
            (∏ i : ι, lam i (a i)) / ∏ i : ι, lam i (a₀ i) := by
        rw [Finset.prod_div_distrib]
      calc subtensor T p a
          = ((∏ i, lam i (a i)) * subtensor T p a₀) / ∏ i, lam i (a₀ i) := by
            rw [← hall a, mul_div_cancel_left₀ _ (hprod_pos a₀).ne']
        _ = subtensor T p a₀ * ((∏ i, lam i (a i)) / ∏ i, lam i (a₀ i)) := by ring
        _ = (∏ i : ι, (if i = i₀ then subtensor T p a₀ else 1)) *
              ∏ i : ι, lam i (a i) / lam i (a₀ i) := by rw [hscale, hratio]
        _ = ∏ i : ι, y i (a i) := by rw [← Finset.prod_mul_distrib]

/-- If all slices in a block are nonzero and at least one entry vanishes, the whole block
vanishes identically. -/
theorem subtensor_eq_zero_of_exists_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a)
    (w : ∀ i, OtherStrategies S i → ℝ)
    (hnz : ∀ i, ∀ k ∈ sliceFiber p i (w i), tensorSlice p i k ≠ 0)
    (hex : ∃ a, subtensor (fun i ↦ sliceFiber p i (w i)) p a = 0) :
    subtensor (fun i ↦ sliceFiber p i (w i)) p = 0 := by
  rcases remarkR_four_cases hp w hnz with h0 | ⟨hpos, _⟩
  · exact h0
  · obtain ⟨a, ha⟩ := hex
    exact absurd ha (hpos a).ne'

/-- **Lemma (`LemmaSubgameAdd`, interval form)**: adjoining any correlated equilibrium `q_sub` of
a nonzero-slice block subgame `sliceFiber p j (w j)` to a balanced `p ∈ P_G` preserves `P_G` for
all sufficiently small convex weights `ε ∈ (0, ε₀)`. -/
theorem lemmaSubgameAdd_Ioo {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X : ι → (∀ j, S j) → ℝ}
    {p : (∀ j, S j) → ℝ} (hp_bal : IsBalanced X p)
    (w : ∀ i, OtherStrategies S i → ℝ) (hw : ∀ i, w i ∈ nonzeroSliceRange p i)
    {q_sub : (∀ j, ↥(sliceFiber p j (w j))) → ℝ}
    (hq_sub : q_sub ∈ correlatedPolytope (subgamePayoff (fun j ↦ sliceFiber p j (w j)) X)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      (1 - ε) • p + ε • extendSubgameWeights (fun j ↦ sliceFiber p j (w j)) q_sub ∈
        correlatedPolytope X := by
  let T := fun j ↦ sliceFiber p j (w j)
  let q := extendSubgameWeights T q_sub
  have hp_mem : p ∈ correlatedPolytope X := (isBalanced_def X p ▸ hp_bal).1
  have hp_nn : ∀ a, 0 ≤ p a :=
    (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp_mem).1).1
  have hq_mem : q ∈ simplexWeights (∀ j, S j) :=
    (extendSubgameWeights_mem_simplexWeights_iff T).mpr (mem_correlatedPolytope_iff.mp hq_sub).1
  have hw_nz : ∀ i, w i ≠ 0 := fun i heq ↦
    zero_notMem_nonzeroSliceRange hp_nn i (heq ▸ hw i)
  have hT_nz : ∀ i, ∀ k ∈ T i, tensorSlice p i k ≠ 0 := by
    intro i k hk hz
    have hcond : sliceCond p i k = 0 := sliceCond_of_slice_eq_zero hz
    exact hw_nz i ((mem_sliceFiber_iff.mp hk).symm.trans hcond)
  let c_fun (i : ι) (k l : S i) : ℝ :=
    let hp_val := incentiveForm X i k l (tensorSlice p i k)
    let hq_val := incentiveForm X i k l (tensorSlice q i k)
    if 0 < hp_val ∧ hq_val < 0 then hp_val / (hp_val - hq_val) else 1
  have hc_pos : ∀ i (k l : S i), 0 < c_fun i k l := by
    intro i k l
    dsimp [c_fun]
    split_ifs with h
    · exact div_pos h.1 (by linarith [h.1, h.2])
    · exact zero_lt_one
  have hc_le : ∀ i (k l : S i), c_fun i k l ≤ 1 := by
    intro i k l
    dsimp [c_fun]
    split_ifs with h
    · rw [div_le_one (by linarith [h.1, h.2])]
      linarith [h.2]
    · exact le_rfl
  let idx := Σ i : ι, S i × S i
  let ε₀ : ℝ :=
    if h : (Finset.univ : Finset idx).Nonempty then
      min 1 ((Finset.univ : Finset idx).inf' h fun c ↦ c_fun c.1 c.2.1 c.2.2)
    else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro c _; exact hc_pos c.1 c.2.1 c.2.2
    · exact zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := by
    dsimp [ε₀]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε ↦ ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 hε₀_le
  have hpq_mem : (1 - ε) • p + ε • q ∈ simplexWeights (∀ j, S j) :=
    (convex_simplexWeights (∀ j, S j)) (mem_correlatedPolytope_iff.mp hp_mem).1 hq_mem
      (sub_nonneg.mpr hε1.le) hε.1.le (by ring)
  rw [mem_correlatedPolytope_iff]
  refine ⟨hpq_mem, fun i k l ↦ ?_⟩
  have hlin : incentiveForm X i k l (tensorSlice ((1 - ε) • p + ε • q) i k) =
      (1 - ε) * incentiveForm X i k l (tensorSlice p i k) +
        ε * incentiveForm X i k l (tensorSlice q i k) := by
    rw [tensorSlice_add, tensorSlice_smul, tensorSlice_smul, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  rw [hlin]
  by_cases hk : k ∈ T i
  · by_cases hl : l ∈ T i
    · have hp_ge : 0 ≤ incentiveForm X i k l (tensorSlice p i k) :=
        (mem_correlatedPolytope_iff.mp hp_mem).2 i k l
      have hq_ge : 0 ≤ incentiveForm X i k l (tensorSlice q i k) := by
        have hsub := (mem_correlatedPolytope_iff.mp hq_sub).2 i ⟨k, hk⟩ ⟨l, hl⟩
        dsimp [q]
        rw [incentiveForm_extendSubgameWeights_mem T X q_sub (k := ⟨k, hk⟩) (l := ⟨l, hl⟩)]
        exact hsub
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) hp_ge) (mul_nonneg hε.1.le hq_ge)
    · have hcond_ne : sliceCond p i k ≠ sliceCond p i l := fun heq ↦
        hl (mem_sliceFiber_iff.mpr ((mem_sliceFiber_iff.mp hk) ▸ heq.symm))
      have hp_pos : 0 < incentiveForm X i k l (tensorSlice p i k) :=
        (isBalanced_iff_incentive_pos hp_mem).mp hp_bal i k l (hT_nz i k hk) hcond_ne
      by_cases hq_nn : 0 ≤ incentiveForm X i k l (tensorSlice q i k)
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) hp_pos.le) (mul_nonneg hε.1.le hq_nn)
      · push Not at hq_nn
        have hε_le : ε < c_fun i k l := by
          have hc_min : ε₀ ≤ c_fun i k l := by
            dsimp [ε₀]
            split_ifs with hne
            · exact (min_le_right _ _).trans
                (Finset.inf'_le (fun c : idx ↦ c_fun c.1 c.2.1 c.2.2)
                  (Finset.mem_univ (⟨i, k, l⟩ : idx)))
            · exact absurd ⟨⟨i, k, l⟩, Finset.mem_univ _⟩ hne
          exact lt_of_lt_of_le hε.2 hc_min
        have hcf : c_fun i k l = incentiveForm X i k l (tensorSlice p i k) /
            (incentiveForm X i k l (tensorSlice p i k) -
              incentiveForm X i k l (tensorSlice q i k)) := by
          dsimp [c_fun]
          simp only [hp_pos, hq_nn, and_self, ↓reduceIte]
        rw [hcf] at hε_le
        have hden : 0 < incentiveForm X i k l (tensorSlice p i k) -
            incentiveForm X i k l (tensorSlice q i k) := by linarith
        have hmul := (lt_div_iff₀ hden).mp hε_le
        linarith
  · have hq0 : incentiveForm X i k l (tensorSlice q i k) = 0 :=
      incentiveForm_extendSubgameWeights_not_mem T X q_sub hk l
    have hp_ge : 0 ≤ incentiveForm X i k l (tensorSlice p i k) :=
      (mem_correlatedPolytope_iff.mp hp_mem).2 i k l
    rw [hq0, mul_zero, add_zero]
    exact mul_nonneg (sub_nonneg.mpr hε1.le) hp_ge

/-- **Lemma (`LemmaSubgameAdd`)**: adjoining any correlated equilibrium `q_sub` of a nonzero-slice
block subgame `sliceFiber p j (w j)` to a balanced `p ∈ P_G` gives `(1 - ε) • p + ε • q ∈ P_G`
for some `ε ∈ (0, 1)`. -/
theorem lemmaSubgameAdd {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X : ι → (∀ j, S j) → ℝ}
    {p : (∀ j, S j) → ℝ} (hp_bal : IsBalanced X p)
    (w : ∀ i, OtherStrategies S i → ℝ) (hw : ∀ i, w i ∈ nonzeroSliceRange p i)
    {q_sub : (∀ j, ↥(sliceFiber p j (w j))) → ℝ}
    (hq_sub : q_sub ∈ correlatedPolytope (subgamePayoff (fun j ↦ sliceFiber p j (w j)) X)) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      (1 - ε) • p + ε • extendSubgameWeights (fun j ↦ sliceFiber p j (w j)) q_sub ∈
        correlatedPolytope X := by
  obtain ⟨ε₀, hε₀_pos, _, hIoo⟩ := lemmaSubgameAdd_Ioo hp_bal w hw hq_sub
  refine ⟨ε₀ / 2, ⟨by linarith, by linarith⟩, hIoo (ε₀ / 2) ⟨by linarith, by linarith⟩⟩

/-- **Corollary (`CorollaryNonZero`)**: if `p ∈ P_G` has all slices `p_{-i,k} ≠ 0`, then there
exist payoffs `X'` arbitrarily close to `X` and `p' ∈ P_{G'}` with every entry strictly positive
and `r(p') ≥ r(p)`. -/
theorem corollaryNonZero {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) {p : (∀ j, S j) → ℝ}
    (hp : p ∈ correlatedPolytope X) (hslice : ∀ i (k : S i), tensorSlice p i k ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X' : ι → (∀ j, S j) → ℝ, dist X' X < ε ∧
      ∃ p' ∈ correlatedPolytope X', (∀ a, 0 < p' a) ∧ sliceRank p ≤ sliceRank p' := by
  classical
  have : ∀ i, DecidableEq (S i) := fun i ↦ Classical.decEq (S i)
  have hmain : ∀ m : ℕ, ∀ (X : ι → (∀ j, S j) → ℝ) (p : (∀ j, S j) → ℝ) (ε : ℝ),
      0 < ε → p ∈ correlatedPolytope X → (∀ i (k : S i), tensorSlice p i k ≠ 0) →
      (Finset.univ.filter fun a : ∀ j, S j ↦ p a = 0).card = m →
      ∃ X' : ι → (∀ j, S j) → ℝ, dist X' X < ε ∧
        ∃ p' ∈ correlatedPolytope X', (∀ a, 0 < p' a) ∧ sliceRank p ≤ sliceRank p' := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro X₀ p₀ ε₀ hε₀ hp₀ hslice₀ hcard
      have hp₀_mem := mem_correlatedPolytope_iff.mp hp₀
      have hp₀_nn : ∀ a, 0 ≤ p₀ a := (mem_simplexWeights_iff.mp hp₀_mem.1).1
      rcases isEmpty_or_nonempty ι with _ | _
      · have hpos : ∀ a : ∀ j, S j, 0 < p₀ a := fun a ↦ by
          have : Subsingleton (∀ j, S j) := inferInstance
          have h1 : p₀ a = 1 := by
            rw [← Fintype.sum_subsingleton p₀ a]
            exact (mem_simplexWeights_iff.mp hp₀_mem.1).2
          linarith
        exact ⟨X₀, by simpa using hε₀, p₀, hp₀, hpos, le_rfl⟩
      · by_cases hpos : ∀ a, 0 < p₀ a
        · exact ⟨X₀, by simpa using hε₀, p₀, hp₀, hpos, le_rfl⟩
        · push Not at hpos
          obtain ⟨a₀, ha₀_le⟩ := hpos
          have ha₀_0 : p₀ a₀ = 0 := le_antisymm ha₀_le (hp₀_nn a₀)
          obtain ⟨Y, hY_dist, hp₀_Y, hp₀_bal⟩ :=
            propositionBalancing X₀ hp₀ (by positivity : 0 < ε₀ / 2)
          let w : ∀ i, OtherStrategies S i → ℝ := fun i ↦ sliceCond p₀ i (a₀ i)
          let T : ∀ i, Finset (S i) := fun i ↦ sliceFiber p₀ i (w i)
          have hw : ∀ i, w i ∈ nonzeroSliceRange p₀ i := fun i ↦
            mem_nonzeroSliceRange_iff.mpr ⟨a₀ i, hslice₀ i (a₀ i), rfl⟩
          have ha₀_T : ∀ i, a₀ i ∈ T i := fun i ↦ mem_sliceFiber_self p₀ i (a₀ i)
          have hsub_zero : subtensor T p₀ = 0 :=
            subtensor_eq_zero_of_exists_zero hp₀_nn w (fun i k _ ↦ hslice₀ i k)
              ⟨fun i ↦ ⟨a₀ i, ha₀_T i⟩, by simpa [subtensor_apply] using ha₀_0⟩
          have : ∀ i, Nonempty ↥(T i) := fun i ↦ ⟨⟨a₀ i, ha₀_T i⟩⟩
          obtain ⟨q_sub, hq_sub⟩ := nonempty_correlatedPolytope (subgamePayoff T Y)
          let q := extendSubgameWeights T q_sub
          have hq_mem : q ∈ simplexWeights (∀ j, S j) :=
            (extendSubgameWeights_mem_simplexWeights_iff T).mpr
              (mem_correlatedPolytope_iff.mp hq_sub).1
          obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁⟩ := lemmaSubgameAdd_Ioo hp₀_bal w hw hq_sub
          obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hδ₂⟩ := remarkR_three hp₀_mem.1 hq_mem
          let δ : ℝ := (min δ₁ δ₂) / 2
          have hδ_pos : 0 < δ := by positivity
          have hδ_lt1 : δ < δ₁ := by
            have := min_le_left δ₁ δ₂
            dsimp [δ]
            linarith
          have hδ_lt2 : δ < δ₂ := by
            have := min_le_right δ₁ δ₂
            dsimp [δ]
            linarith
          have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_lt1 hδ₁_le
          let p_mid : (∀ j, S j) → ℝ := (1 - δ) • p₀ + δ • q
          have hp_mid_Y : p_mid ∈ correlatedPolytope Y := hδ₁ δ ⟨hδ_pos, hδ_lt1⟩
          have hrk_mid : sliceRank p₀ ≤ sliceRank p_mid := (hδ₂ δ ⟨hδ_pos, hδ_lt2⟩).2
          have hslice_mid : ∀ i (k : S i), tensorSlice p_mid i k ≠ 0 := by
            intro i k hk_eq
            have hq_nn : ∀ a, 0 ≤ q a := (mem_simplexWeights_iff.mp hq_mem).1
            apply hslice₀ i k
            ext b
            have hev := congr_fun hk_eq b
            simp only [p_mid, tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply] at hev
            have h1 : 0 ≤ (1 - δ) * tensorSlice p₀ i k b :=
              mul_nonneg (sub_nonneg.mpr hδ_lt_one.le) (tensorSlice_nonneg hp₀_nn i k b)
            have h2 : 0 ≤ δ * tensorSlice q i k b :=
              mul_nonneg hδ_pos.le (tensorSlice_nonneg hq_nn i k b)
            have hzero1 : (1 - δ) * tensorSlice p₀ i k b = 0 := by linarith
            exact (mul_eq_zero.mp hzero1).resolve_left (sub_ne_zero.mpr hδ_lt_one.ne')
          have hq_pos_ex : ∃ b : ∀ j, ↥(T j), 0 < q_sub b := by
            have hq'_mem := mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq_sub).1
            by_contra hno
            push Not at hno
            have h0 : ∀ b, q_sub b = 0 := fun b ↦ le_antisymm (hno b) (hq'_mem.1 b)
            have hs := hq'_mem.2
            simp [h0] at hs
          obtain ⟨b₀, hb₀_pos⟩ := hq_pos_ex
          let a₁ : ∀ j, S j := fun j ↦ (b₀ j).1
          have ha₁_p0 : p₀ a₁ = 0 := by
            have := congr_fun hsub_zero b₀
            simpa [subtensor_apply, a₁] using this
          have ha₁_pmid : 0 < p_mid a₁ := by
            have hq_a1 : q a₁ = q_sub b₀ :=
              extendSubgameWeights_apply_mem T q_sub fun j ↦ (b₀ j).2
            simp only [p_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha₁_p0, mul_zero,
              zero_add, hq_a1]
            exact mul_pos hδ_pos hb₀_pos
          have hsub_filt : (Finset.univ.filter fun a : ∀ j, S j ↦ p_mid a = 0) ⊂
              (Finset.univ.filter fun a : ∀ j, S j ↦ p₀ a = 0) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁_p0⟩, fun hmem ↦ ?_⟩
              have ha1_0 := (Finset.mem_filter.mp hmem).2
              linarith
            · intro a ha
              rw [Finset.mem_filter] at ha ⊢
              refine ⟨Finset.mem_univ a, ?_⟩
              by_contra ha_ne
              have ha_pos : 0 < p₀ a := lt_of_le_of_ne (hp₀_nn a) (Ne.symm ha_ne)
              have hq_nn : 0 ≤ q a := (mem_simplexWeights_iff.mp hq_mem).1 a
              have hpm_pos : 0 < p_mid a := by
                simp only [p_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                nlinarith [sub_pos.mpr hδ_lt_one, hδ_pos]
              linarith [ha.2]
          have hcard_lt : (Finset.univ.filter fun a : ∀ j, S j ↦ p_mid a = 0).card < m := by
            rw [← hcard]
            exact Finset.card_lt_card hsub_filt
          obtain ⟨X', hX'_dist, p', hp', hpos', hrk'⟩ :=
            ih _ hcard_lt Y p_mid (ε₀ / 2) (by positivity) hp_mid_Y hslice_mid rfl
          refine ⟨X', lt_of_le_of_lt (dist_triangle X' Y X₀) (by linarith), p', hp', hpos',
            hrk_mid.trans hrk'⟩
  exact hmain _ X p ε hε hp hslice rfl

end SubgameBlockAndNonZero

end Papers.arxiv_2608_04924

end
