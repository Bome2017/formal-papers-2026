module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Papers.arxiv_2602_19989.OneShotBlockSeq
public import Papers.arxiv_2602_19989.OneShotDepGraph
public import Papers.arxiv_2602_19989.OneShotIntervalSlicing
public import Papers.arxiv_2602_19989.OneShotPermUtils
public import Papers.arxiv_2602_19989.OneShotSingleModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Type II Interval Anti-Concentration Bounds for the One-Shot Model

Proves the Type II zero-sum probability bounds for individual proper subintervals in both the
multi-block (`2 ≤ s`) and single-block (`s = 1`) regimes (`arXiv:2602.19989v1`, Section 2.3):

1. **Multi-block Type II bound (`oneShot_typeII_prob_le`, `2 ≤ s`)**: if `(l, r)` intersects some
   quarter block `idx` in `K ≤ cnt ≤ q - K` elements, then conditioning on all coordinates except
   the unique coordinate controlling `idx` (`.head`, `.tail`, or `.permPair r_p`) yields
   `P(intervalZeroEvent) ≤ 2 / choose q K ≤ 2 * (2 * K / q) ^ K`.
2. **Single-block bound (`oneShotSingle_prob_le`, `s = 1`)**: for any proper nonempty subinterval
   `(l, r)`, either deterministic acceptability/sequencing exclusions force zero probability, or
   `K < cnt < m - K` and permutation anti-concentration on `singleGoodSupport` yields
   `P(sum = 0) ≤ 2 / choose m K ≤ 2 * (2 * K / m) ^ K`.

## Main declarations

* `Papers.arxiv_2602_19989.oneShot_typeII_prob_le`: Type II anti-concentration bound for `2 ≤ s`.
* `Papers.arxiv_2602_19989.oneShotSingle_prob_le`: single-block zero-sum probability bound for
  `s = 1`.

## Source correspondence

* Section 2.3 of `new.tex`
  (`arXiv:2602.19989v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. General Fiber Conditioning and Arithmetic Utilities -/

private lemma two_div_choose_le_two_mul_pow {n K : ℕ} (hK1 : 1 ≤ K) (hKn : 4 * K ≤ n) :
    2 / (Nat.choose n K : ℝ) ≤ 2 * (2 * (K : ℝ) / (n : ℝ)) ^ K := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos : (0 : ℝ) < ((n : ℝ) / (2 * (K : ℝ))) ^ K := by positivity
  have hchoose_ge : ((n : ℝ) / (2 * (K : ℝ))) ^ K ≤ (Nat.choose n K : ℝ) :=
    choose_ge_div_pow hK1 hKn
  calc
    2 / (Nat.choose n K : ℝ)
      ≤ 2 / (((n : ℝ) / (2 * (K : ℝ))) ^ K) :=
        div_le_div_of_nonneg_left (by norm_num) hpow_pos hchoose_ge
    _ = 2 * (((n : ℝ) / (2 * (K : ℝ))) ^ K)⁻¹ := div_eq_mul_inv _ _
    _ = 2 * (((n : ℝ) / (2 * (K : ℝ)))⁻¹) ^ K := by rw [← inv_pow]
    _ = 2 * (2 * (K : ℝ) / (n : ℝ)) ^ K := by rw [inv_div]

private def updateCoord {V : Type*} [DecidableEq V] {β : V → Type*} (v₀ : V)
    (ω_other : ∀ u : {v : V // v ≠ v₀}, β u.1) (c : β v₀) : ∀ v : V, β v :=
  fun v ↦ if hv : v = v₀ then hv ▸ c else ω_other ⟨v, hv⟩

private lemma updateCoord_self {V : Type*} [DecidableEq V] {β : V → Type*} (v₀ : V)
    (ω_other : ∀ u : {v : V // v ≠ v₀}, β u.1) (c : β v₀) :
    updateCoord v₀ ω_other c v₀ = c := by
  dsimp only [updateCoord]
  rw [dite_eq_left rfl]

private lemma updateCoord_ne {V : Type*} [DecidableEq V] {β : V → Type*} (v₀ : V)
    (ω_other : ∀ u : {v : V // v ≠ v₀}, β u.1) (c : β v₀) {v : V} (hv : v ≠ v₀) :
    updateCoord v₀ ω_other c v = ω_other ⟨v, hv⟩ := by
  dsimp only [updateCoord]
  rw [dite_eq_right hv]

private lemma card_filter_piFinset_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {β : V → Type*}
    (S : ∀ v, Finset (β v)) (P : (∀ v, β v) → Prop) [DecidablePred P]
    (v₀ : V) (M : ℕ)
    (hfiber : ∀ ω_other ∈ Fintype.piFinset (fun u : {v : V // v ≠ v₀} ↦ S u.1),
      #((S v₀).filter (fun c ↦ P (updateCoord v₀ ω_other c))) * M ≤ 2 * #(S v₀)) :
    #((Fintype.piFinset S).filter P) * M ≤ 2 * ∏ v : V, #(S v) := by
  classical
  let V' := {v : V // v ≠ v₀}
  let S_other : Finset (∀ u : V', β u.1) := Fintype.piFinset (fun u : V' ↦ S u.1)
  let Fib : (∀ u : V', β u.1) → Finset (β v₀) := fun ω_other ↦
    (S v₀).filter (fun c ↦ P (updateCoord v₀ ω_other c))
  have hmk_eq : ∀ (ω : ∀ v : V, β v), updateCoord v₀ (fun u : V' ↦ ω u.1) (ω v₀) = ω := by
    intro ω
    funext v
    by_cases hv : v = v₀
    · rw [hv, updateCoord_self]
    · exact updateCoord_ne v₀ _ _ hv
  have hBad_le : #((Fintype.piFinset S).filter P) ≤ ∑ ω_other ∈ S_other, #(Fib ω_other) := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun ω ↦ (⟨fun u : V' ↦ ω u.1, ω v₀⟩ : Σ _ : (∀ u : V', β u.1), β v₀))
      (fun ω hω ↦ ?_) (fun ω₁ _ ω₂ _ hEq ↦ ?_)
    · have hm := Finset.mem_filter.mp hω
      have hpi := Fintype.mem_piFinset.mp hm.1
      refine Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun u ↦ hpi u.1,
        Finset.mem_filter.mpr ⟨hpi v₀, ?_⟩⟩
      change P (updateCoord v₀ (fun u : V' ↦ ω u.1) (ω v₀))
      rw [hmk_eq ω]
      exact hm.2
    · have hfst : (fun u : V' ↦ ω₁ u.1) = (fun u : V' ↦ ω₂ u.1) := congrArg Sigma.fst hEq
      have hsnd : ω₁ v₀ = ω₂ v₀ := congrArg Sigma.snd hEq
      funext v
      by_cases hv : v = v₀
      · subst hv; exact hsnd
      · exact congrFun hfst ⟨v, hv⟩
  have hprod_card : ∏ v : V, #(S v) = #S_other * #(S v₀) := by
    rw [← Fintype.card_piFinset, ← Finset.card_product]
    refine Finset.card_bij
      (fun ω _ ↦ (fun u : V' ↦ ω u.1, ω v₀))
      (fun ω hω ↦ Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun u ↦ (Fintype.mem_piFinset.mp hω) u.1,
          (Fintype.mem_piFinset.mp hω) v₀⟩)
      (fun ω₁ _ ω₂ _ hEq ↦ by
        have hfst := (Prod.mk.inj hEq).1
        have hsnd := (Prod.mk.inj hEq).2
        funext v
        by_cases hv : v = v₀
        · subst hv; exact hsnd
        · exact congrFun hfst ⟨v, hv⟩)
      (fun p hp ↦ ?_)
    have hp_mem := Finset.mem_product.mp hp
    have hp1 := Fintype.mem_piFinset.mp hp_mem.1
    refine ⟨updateCoord v₀ p.1 p.2, Fintype.mem_piFinset.mpr fun v ↦ ?_, ?_⟩
    · by_cases hv : v = v₀
      · subst hv
        rw [updateCoord_self]
        exact hp_mem.2
      · rw [updateCoord_ne _ _ _ hv]
        exact hp1 ⟨v, hv⟩
    · exact Prod.ext (funext fun u ↦ updateCoord_ne v₀ p.1 p.2 u.2)
        (updateCoord_self v₀ p.1 p.2)
  calc
    #((Fintype.piFinset S).filter P) * M
      ≤ (∑ ω_other ∈ S_other, #(Fib ω_other)) * M := Nat.mul_le_mul_right M hBad_le
    _ = ∑ ω_other ∈ S_other, #(Fib ω_other) * M := Finset.sum_mul _ _ _
    _ ≤ ∑ _ω_other ∈ S_other, 2 * #(S v₀) :=
        Finset.sum_le_sum fun ω_other hω ↦ hfiber ω_other hω
    _ = #S_other * (2 * #(S v₀)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (#S_other * #(S v₀)) := by
        rw [← mul_assoc, mul_comm #S_other 2, mul_assoc]
    _ = 2 * ∏ v : V, #(S v) := by rw [hprod_card]

private lemma card_filter_lt_eq {m q : ℕ} (hqm : q ≤ m) :
    #(Finset.univ.filter (fun j : Fin m ↦ j.1 < q)) = q := by
  conv_rhs => rw [← Fintype.card_fin q]
  refine Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin q → ℕ) h))
    (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hqm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)

private lemma card_filter_three_mul_le_eq {m q : ℕ} (hq : m = 4 * q) :
    #(Finset.univ.filter (fun j : Fin m ↦ 3 * q ≤ j.1)) = q := by
  conv_rhs => rw [← Fintype.card_fin q]
  refine Finset.card_bij (fun j hj ↦ ⟨j.1 - 3 * q, by
      have hm := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ h₁ j₂ h₂ hEq ↦ by
      have hm₁ := (Finset.mem_filter.mp h₁).2
      have hm₂ := (Finset.mem_filter.mp h₂).2
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun k _ ↦ ⟨⟨3 * q + k.1, by have := k.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)

/-! ### 2. Multi-Block Type II Probability Bound (`2 ≤ s`) -/

private lemma card_filter_le_of_inj {α β : Type*}
    {A : Finset α} {B : Finset β} (f : α → β) (hf : Function.Injective f)
    (hmap : ∀ a ∈ A, f a ∈ B) : #A ≤ #B :=
  Finset.card_le_card_of_injOn f hmap (fun _ _ _ _ h ↦ hf h)

private lemma head_raw_down_inj {G : Type*} {s m M : ℕ} {D : Fin s → Finset G} :
    Function.Injective (fun c : CoordVal D m M .head ↦ c.raw.down) := by
  rintro ⟨⟨r₁⟩⟩ ⟨⟨r₂⟩⟩ hEq
  cases hEq
  rfl

private lemma tail_raw_down_inj {G : Type*} {s m M : ℕ} {D : Fin s → Finset G} :
    Function.Injective (fun c : CoordVal D m M .tail ↦ c.raw.down) := by
  rintro ⟨⟨r₁⟩⟩ ⟨⟨r₂⟩⟩ hEq
  cases hEq
  rfl

private lemma permPair_raw_down_inj {G : Type*} {s m M : ℕ} {D : Fin s → Finset G}
    (r : Fin (2 * s - 1)) :
    Function.Injective (fun c : CoordVal D m M (.permPair r) ↦ c.raw.down) := by
  rintro ⟨⟨r₁⟩⟩ ⟨⟨r₂⟩⟩ hEq
  cases hEq
  rfl

private lemma singleVal_raw_inj {m : ℕ} : Function.Injective (@SingleVal.raw m) := by
  rintro ⟨r₁⟩ ⟨r₂⟩ hEq
  cases hEq
  rfl

private lemma sum_block_eq_neg_of_intervalSum_zero {G : Type*} [AddCommGroup G]
    {m_p M q m_n : ℕ} {p : Fin m_p → G} {t : Fin M → Fin q → G} {n : Fin m_n → G}
    {l r : ℕ} (idx : Fin M)
    (hzero : revConcatBlocksIntervalSum p t n l r = 0) :
    (∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
      -((∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦
          l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r), p i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
          l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r), n j) +
        ∑ idx' ∈ Finset.univ.erase idx, ∑ k ∈ intervalSliceFinset m_p q l r idx', t idx' k) := by
  rw [revConcatBlocksIntervalSum_decomp,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)] at hzero
  refine add_eq_zero_iff_eq_neg.mp ?_
  calc
    (∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) + (_ + _ + _)
      = _ + ((∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) + _) + _ := by abel
    _ = 0 := hzero

private lemma sum_pair_blocks_eq_neg_of_intervalSum_zero {G : Type*} [AddCommGroup G]
    {m_p M q m_n : ℕ} {p : Fin m_p → G} {t : Fin M → Fin q → G} {n : Fin m_n → G}
    {l r : ℕ} {idxA idxB : Fin M} (hAB : idxB ≠ idxA)
    (hzero : revConcatBlocksIntervalSum p t n l r = 0) :
    (∑ k ∈ intervalSliceFinset m_p q l r idxA, t idxA k) +
        (∑ k ∈ intervalSliceFinset m_p q l r idxB, t idxB k) =
      -((∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦
          l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r), p i) +
        (∑ idx' ∈ (Finset.univ.erase idxA).erase idxB,
          ∑ k ∈ intervalSliceFinset m_p q l r idx', t idx' k) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
          l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r), n j)) := by
  rw [revConcatBlocksIntervalSum_decomp,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idxA),
    ← Finset.add_sum_erase (Finset.univ.erase idxA) _
      (Finset.mem_erase.mpr ⟨hAB, Finset.mem_univ idxB⟩)] at hzero
  refine add_eq_zero_iff_eq_neg.mp ?_
  calc
    ((∑ k ∈ intervalSliceFinset m_p q l r idxA, t idxA k) +
          (∑ k ∈ intervalSliceFinset m_p q l r idxB, t idxB k)) + (_ + _ + _)
      = _ + ((∑ k ∈ intervalSliceFinset m_p q l r idxA, t idxA k) +
          ((∑ k ∈ intervalSliceFinset m_p q l r idxB, t idxB k) + _)) + _ := by abel
    _ = 0 := hzero

private lemma typeII_fiber_head_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (hKq : 4 * K ≤ q) (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hhead_card : Nat.factorial m ≤ 2 * #(headSupport hq (by omega) e₀ p n δ K))
    {l r : ℕ} {idx : Fin (4 * s)} (h0 : idx.1 = 0)
    (ω_other : ∀ u : {v : OneShotCoord s // v ≠ .head},
      CoordVal D m (oneShotPairMod q) u.1) :
    #((oneShotSupport hq hs e₀ e_last p n δ K .head).filter (fun c ↦
        revConcatBlocksIntervalSum p
          (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq
            (updateCoord .head ω_other c)) n l r = 0)) *
        Nat.choose q (intervalSliceCount m_p q l r idx) ≤
      2 * #(oneShotSupport hq hs e₀ e_last p n δ K .head) := by
  classical
  let S := oneShotSupport hq hs e₀ e_last p n δ K
  let mkSample := updateCoord (OneShotCoord.head : OneShotCoord s) ω_other
  let I : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < q)
  have hI_card : #I = q := card_filter_lt_eq (by omega)
  let S_sub : Finset (Fin m) :=
    (intervalSliceFinset m_p q l r idx).image (fun k : Fin q ↦ ⟨k.1, by omega⟩)
  have hSI : S_sub ⊆ I := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
  have hinj_k : Function.Injective (fun k : Fin q ↦ (⟨k.1, by omega⟩ : Fin m)) :=
    fun k₁ k₂ hEq ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) hEq)
  have hS_card : #S_sub = intervalSliceCount m_p q l r idx := by
    rw [Finset.card_image_of_injective _ hinj_k, card_intervalSliceFinset_eq]
  let cP := ∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦
    l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r), p i
  let cN := ∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
    l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r), n j
  let target : ({j : Fin m // j ∉ I} → Fin m) → G := fun f ↦
    if h : ∃ π₁ : Equiv.Perm (Fin m), (fun j : {j : Fin m // j ∉ I} ↦ π₁ j.1) = f then
      (let π₁ := Classical.choose h;
       -(cP + cN + ∑ idx' ∈ Finset.univ.erase idx,
         ∑ k ∈ intervalSliceFinset m_p q l r idx',
           oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample ⟨⟨π₁⟩⟩) idx' k))
    else 0
  let Fib := (S .head).filter (fun c ↦
    revConcatBlocksIntervalSum p
      (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c)) n l r = 0)
  let PermBad := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    ∑ j ∈ S_sub, (e₀ (π j)).1 = target (fun j ↦ π j.1))
  have hFib_le : #Fib ≤ #PermBad := by
    refine card_filter_le_of_inj (fun c ↦ c.raw.down) head_raw_down_inj fun c hc ↦ ?_
    let π := c.raw.down
    have hex : ∃ π₁ : Equiv.Perm (Fin m),
        (fun j : {j : Fin m // j ∉ I} ↦ π₁ j.1) = (fun j : {j : Fin m // j ∉ I} ↦ π j.1) :=
      ⟨π, rfl⟩
    let π₁ := Classical.choose hex
    have hπ₁ := Classical.choose_spec hex
    have htarget_eq : target (fun j ↦ π j.1) =
        -(cP + cN + ∑ idx' ∈ Finset.univ.erase idx,
          ∑ k ∈ intervalSliceFinset m_p q l r idx',
            oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idx' k) := by
      dsimp only [target]
      rw [dite_eq_left hex]
      congr 2
      refine Finset.sum_congr rfl fun idx' hidx' ↦ ?_
      have hidx'_val : idx'.1 ≠ 0 :=
        fun h ↦ (Finset.mem_erase.mp hidx').1 (Fin.ext (h.trans h0.symm))
      have heq_other : ∀ v, v ≠ .head → mkSample ⟨⟨π₁⟩⟩ v = mkSample c v := fun v hv ↦ by
        dsimp only [mkSample]; rw [updateCoord_ne _ _ _ hv, updateCoord_ne _ _ _ hv]
      have heq_head : ∀ j : Fin m, q ≤ j.1 →
          (mkSample ⟨⟨π₁⟩⟩ .head).raw.down j = (mkSample c .head).raw.down j := fun j hj ↦ by
        have hj_not : j ∉ I := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact hj
        have hmk1 : mkSample ⟨⟨π₁⟩⟩ .head = ⟨⟨π₁⟩⟩ := by
          dsimp only [mkSample]; rw [updateCoord_self]
        have hmk2 : mkSample c .head = c := by
          dsimp only [mkSample]; rw [updateCoord_self]
        rw [hmk1, hmk2]
        exact congrFun hπ₁ ⟨j, hj_not⟩
      rw [oneShotBlockSeq_eq_of_eqOn_compl_quarterZero hq hs hD_card hD_diss
        e₀ e_last hKq hidx'_val heq_other heq_head]
    have hidx_sum : ∑ j ∈ S_sub, (e₀ (π j)).1 =
        ∑ k ∈ intervalSliceFinset m_p q l r idx,
          oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idx k := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj_k h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show idx = ⟨0, by omega⟩ from Fin.ext h0, oneShotBlockSeq_zero_apply]
      have hmk : mkSample c .head = c := by dsimp only [mkSample]; rw [updateCoord_self]
      rw [hmk]
    have hsum_neg := sum_block_eq_neg_of_intervalSum_zero idx (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_sum.trans (hsum_neg.trans htarget_eq.symm)⟩
  have hPerm_bound :=
    card_perm_fiber_subset_sum_eq_le (hD_diss ⟨0, by omega⟩) e₀ I S_sub hSI target
  rw [hI_card, hS_card] at hPerm_bound
  have hS_head : #(S .head) = #(headSupport hq (by omega) e₀ p n δ K) :=
    congrArg Finset.card (oneShotSupport_head_eq hq hs e₀ e_last p n δ K)
  rw [hS_head]
  exact ((Nat.mul_le_mul_right _ hFib_le).trans hPerm_bound).trans hhead_card

private lemma typeII_fiber_tail_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (hKq : 4 * K ≤ q) (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (htail_card : Nat.factorial m ≤ 2 * #(tailSupport hq (by omega) e_last p n δ K))
    {l r : ℕ} {idx : Fin (4 * s)} (htop : idx.1 = 4 * s - 1)
    (ω_other : ∀ u : {v : OneShotCoord s // v ≠ .tail},
      CoordVal D m (oneShotPairMod q) u.1) :
    #((oneShotSupport hq hs e₀ e_last p n δ K .tail).filter (fun c ↦
        revConcatBlocksIntervalSum p
          (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq
            (updateCoord .tail ω_other c)) n l r = 0)) *
        Nat.choose q (intervalSliceCount m_p q l r idx) ≤
      2 * #(oneShotSupport hq hs e₀ e_last p n δ K .tail) := by
  classical
  let S := oneShotSupport hq hs e₀ e_last p n δ K
  let mkSample := updateCoord (OneShotCoord.tail : OneShotCoord s) ω_other
  let I : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ 3 * q ≤ j.1)
  have hI_card : #I = q := card_filter_three_mul_le_eq hq
  let S_sub : Finset (Fin m) :=
    (intervalSliceFinset m_p q l r idx).image (fun k : Fin q ↦ ⟨3 * q + k.1, by omega⟩)
  have hSI : S_sub ⊆ I := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
  have hinj_k : Function.Injective (fun k : Fin q ↦ (⟨3 * q + k.1, by omega⟩ : Fin m)) :=
    fun k₁ k₂ hEq ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin m → ℕ) hEq
      dsimp only at hv
      omega)
  have hS_card : #S_sub = intervalSliceCount m_p q l r idx := by
    rw [Finset.card_image_of_injective _ hinj_k, card_intervalSliceFinset_eq]
  let cP := ∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦
    l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r), p i
  let cN := ∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
    l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r), n j
  let target : ({j : Fin m // j ∉ I} → Fin m) → G := fun f ↦
    if h : ∃ π₁ : Equiv.Perm (Fin m), (fun j : {j : Fin m // j ∉ I} ↦ π₁ j.1) = f then
      (let π₁ := Classical.choose h;
       -(cP + cN + ∑ idx' ∈ Finset.univ.erase idx,
         ∑ k ∈ intervalSliceFinset m_p q l r idx',
           oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample ⟨⟨π₁⟩⟩) idx' k))
    else 0
  let Fib := (S .tail).filter (fun c ↦
    revConcatBlocksIntervalSum p
      (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c)) n l r = 0)
  let PermBad := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    ∑ j ∈ S_sub, (e_last (π j)).1 = target (fun j ↦ π j.1))
  have hFib_le : #Fib ≤ #PermBad := by
    refine card_filter_le_of_inj (fun c ↦ c.raw.down) tail_raw_down_inj fun c hc ↦ ?_
    let π := c.raw.down
    have hex : ∃ π₁ : Equiv.Perm (Fin m),
        (fun j : {j : Fin m // j ∉ I} ↦ π₁ j.1) = (fun j : {j : Fin m // j ∉ I} ↦ π j.1) :=
      ⟨π, rfl⟩
    let π₁ := Classical.choose hex
    have hπ₁ := Classical.choose_spec hex
    have htarget_eq : target (fun j ↦ π j.1) =
        -(cP + cN + ∑ idx' ∈ Finset.univ.erase idx,
          ∑ k ∈ intervalSliceFinset m_p q l r idx',
            oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idx' k) := by
      dsimp only [target]
      rw [dite_eq_left hex]
      congr 2
      refine Finset.sum_congr rfl fun idx' hidx' ↦ ?_
      have hidx'_val : idx'.1 ≠ 4 * s - 1 :=
        fun h ↦ (Finset.mem_erase.mp hidx').1 (Fin.ext (h.trans htop.symm))
      have heq_other : ∀ v, v ≠ .tail → mkSample ⟨⟨π₁⟩⟩ v = mkSample c v := fun v hv ↦ by
        dsimp only [mkSample]; rw [updateCoord_ne _ _ _ hv, updateCoord_ne _ _ _ hv]
      have heq_tail : ∀ j : Fin m, j.1 < 3 * q →
          (mkSample ⟨⟨π₁⟩⟩ .tail).raw.down j = (mkSample c .tail).raw.down j := fun j hj ↦ by
        have hj_not : j ∉ I := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hj
        have hmk1 : mkSample ⟨⟨π₁⟩⟩ .tail = ⟨⟨π₁⟩⟩ := by
          dsimp only [mkSample]; rw [updateCoord_self]
        have hmk2 : mkSample c .tail = c := by
          dsimp only [mkSample]; rw [updateCoord_self]
        rw [hmk1, hmk2]
        exact congrFun hπ₁ ⟨j, hj_not⟩
      rw [oneShotBlockSeq_eq_of_eqOn_compl_quarterThree hq hs hD_card hD_diss
        e₀ e_last hKq hidx'_val heq_other heq_tail]
    have hidx_sum : ∑ j ∈ S_sub, (e_last (π j)).1 =
        ∑ k ∈ intervalSliceFinset m_p q l r idx,
          oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idx k := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj_k h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show idx = ⟨4 * s - 1, by omega⟩ from Fin.ext htop, oneShotBlockSeq_last_apply]
      have hmk : mkSample c .tail = c := by dsimp only [mkSample]; rw [updateCoord_self]
      rw [hmk]
    have hsum_neg := sum_block_eq_neg_of_intervalSum_zero idx (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_sum.trans (hsum_neg.trans htarget_eq.symm)⟩
  have hPerm_bound :=
    card_perm_fiber_subset_sum_eq_le (hD_diss ⟨s - 1, by omega⟩) e_last I S_sub hSI target
  rw [hI_card, hS_card] at hPerm_bound
  have hS_tail : #(S .tail) = #(tailSupport hq (by omega) e_last p n δ K) :=
    congrArg Finset.card (oneShotSupport_tail_eq hq hs e₀ e_last p n δ K)
  rw [hS_tail]
  exact ((Nat.mul_le_mul_right _ hFib_le).trans hPerm_bound).trans htail_card

private lemma typeII_fiber_permPair_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (hKq : 4 * K ≤ q) (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    {l r : ℕ} {idx : Fin (4 * s)} (h0 : idx.1 ≠ 0) (htop : idx.1 ≠ 4 * s - 1)
    (ω_other : ∀ u : {v : OneShotCoord s //
        v ≠ .permPair ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩},
      CoordVal D m (oneShotPairMod q) u.1) :
    #((oneShotSupport hq hs e₀ e_last p n δ K
          (.permPair ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩)).filter (fun c ↦
        revConcatBlocksIntervalSum p
          (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq
            (updateCoord (.permPair ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩) ω_other c))
          n l r = 0)) *
        Nat.choose q (intervalSliceCount m_p q l r idx) ≤
      2 * #(oneShotSupport hq hs e₀ e_last p n δ K
        (.permPair ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩)) := by
  classical
  let r_p : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
  let S := oneShotSupport hq hs e₀ e_last p n δ K
  let mkSample := updateCoord (OneShotCoord.permPair r_p) ω_other
  let idxA : Fin (4 * s) := ⟨2 * r_p.1 + 1, by have := r_p.2; omega⟩
  let idxB : Fin (4 * s) := ⟨2 * r_p.1 + 2, by have := r_p.2; omega⟩
  have hAB : idxB ≠ idxA := fun h ↦ by
    have hv := Fin.ext_iff.mp h
    dsimp only [idxA, idxB] at hv
    omega
  let c₀ : CoordVal D m (oneShotPairMod q) (.permPair r_p) :=
    ⟨ULift.up ⟨0, oneShotPairMod_pos q⟩⟩
  let ω₀ := mkSample c₀
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  let T_A := oneShotBlockSet hq hs hD4 e₀ e_last ω₀ idxA
  let T_B := oneShotBlockSet hq hs hD4 e₀ e_last ω₀ idxB
  have hA : #T_A = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω₀ idxA
  have hB : #T_B = q := card_oneShotBlockSet hq hs hD_card e₀ e_last ω₀ idxB
  have hTA : AddDissociated (T_A : Set G) := (hD_diss (blockOfIdx idxA)).subset
    (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω₀ idxA))
  have hTB : AddDissociated (T_B : Set G) := (hD_diss (blockOfIdx idxB)).subset
    (Finset.coe_subset.mpr (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω₀ idxB))
  have hTA_eq : ∀ c, oneShotBlockSet hq hs hD4 e₀ e_last (mkSample c) idxA = T_A := fun c ↦
    oneShotBlockSet_eq_of_eq hq hs hD4 e₀ e_last idxA (by
      have hne_c : coordOfBlock hs (blockOfIdx idxA) ≠ .permPair r_p :=
        coordOfBlock_ne_permPair hs _ r_p
      dsimp only [ω₀, mkSample]
      rw [updateCoord_ne _ _ _ hne_c, updateCoord_ne _ _ _ hne_c])
  have hTB_eq : ∀ c, oneShotBlockSet hq hs hD4 e₀ e_last (mkSample c) idxB = T_B := fun c ↦
    oneShotBlockSet_eq_of_eq hq hs hD4 e₀ e_last idxB (by
      have hne_c : coordOfBlock hs (blockOfIdx idxB) ≠ .permPair r_p :=
        coordOfBlock_ne_permPair hs _ r_p
      dsimp only [ω₀, mkSample]
      rw [updateCoord_ne _ _ _ hne_c, updateCoord_ne _ _ _ hne_c])
  have hseq_A : ∀ c,
      oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idxA =
        (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq c.raw.down).1 := fun c ↦ by
    rw [oneShotBlockSeq_pair_fst hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) r_p]
    have hmk : (mkSample c (.permPair r_p)).raw.down = c.raw.down := by
      dsimp only [mkSample]
      rw [updateCoord_self]
    exact congrArg Prod.fst
      (pairedBlockOrderings_congr (hTA_eq c) (hTB_eq c) _ hA _ hB _ hTA _ hTB hKq hmk)
  have hseq_B : ∀ c,
      oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idxB =
        (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq c.raw.down).2 := fun c ↦ by
    rw [oneShotBlockSeq_pair_snd hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) r_p]
    have hmk : (mkSample c (.permPair r_p)).raw.down = c.raw.down := by
      dsimp only [mkSample]
      rw [updateCoord_self]
    exact congrArg Prod.snd
      (pairedBlockOrderings_congr (hTA_eq c) (hTB_eq c) _ hA _ hB _ hTA _ hTB hKq hmk)
  let S₁ := intervalSliceFinset m_p q l r idxA
  let S₂ := intervalSliceFinset m_p q l r idxB
  let restIdx := (Finset.univ.erase idxA).erase idxB
  let cP := ∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦
    l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r), p i
  let cN := ∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
    l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r), n j
  let c_rest := ∑ idx' ∈ restIdx, ∑ k ∈ intervalSliceFinset m_p q l r idx',
    oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω₀ idx' k
  let target : G := -(cP + c_rest + cN)
  let Fib := (S (.permPair r_p)).filter (fun c ↦
    revConcatBlocksIntervalSum p
      (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c)) n l r = 0)
  let PairBad := Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
    ∑ i ∈ S₁, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).1 i +
      ∑ j ∈ S₂, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).2 j = target)
  have hFib_le : #Fib ≤ #PairBad := by
    refine card_filter_le_of_inj (fun c ↦ c.raw.down) (permPair_raw_down_inj r_p) fun c hc ↦ ?_
    have hsum_neg := sum_pair_blocks_eq_neg_of_intervalSum_zero hAB (Finset.mem_filter.mp hc).2
    have hA_eq : ∑ k ∈ S₁, oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idxA k =
        ∑ i ∈ S₁, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq c.raw.down).1 i := by
      simp_rw [hseq_A c]
    have hB_eq : ∑ k ∈ S₂, oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idxB k =
        ∑ j ∈ S₂, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq c.raw.down).2 j := by
      simp_rw [hseq_B c]
    have hrest_eq : (∑ idx' ∈ restIdx, ∑ k ∈ intervalSliceFinset m_p q l r idx',
          oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq (mkSample c) idx' k) = c_rest := by
      refine Finset.sum_congr rfl fun idx' hidx' ↦ ?_
      have h1 := Finset.mem_erase.mp hidx'
      have h2 := Finset.mem_erase.mp h1.2
      have hneB : idx'.1 ≠ 2 * r_p.1 + 2 := fun h ↦ h1.1 (Fin.ext h)
      have hneA : idx'.1 ≠ 2 * r_p.1 + 1 := fun h ↦ h2.1 (Fin.ext h)
      have heq_coord : ∀ v, v ≠ .permPair r_p → mkSample c v = ω₀ v := fun v hv ↦ by
        dsimp only [ω₀, mkSample]
        rw [updateCoord_ne _ _ _ hv, updateCoord_ne _ _ _ hv]
      rw [oneShotBlockSeq_eq_of_eqOn_ne_permPair hq hs hD_card hD_diss e₀ e_last
        hKq r_p hneA hneB heq_coord]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hA_eq, ← hB_eq, hsum_neg, hrest_eq]
  have hpair := card_pairedBlockOrderings_pair_sum_eq_le hKq hA hB hTA hTB S₁ S₂ target
  have hS_univ : S (.permPair r_p) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (mem_oneShotSupport_permPair_iff hq hs e₀ e_last p n δ K r_p)
  have hS_card : #(S (.permPair r_p)) = oneShotPairMod q := by
    rw [hS_univ, Finset.card_univ]
    have heq : Fintype.card (CoordVal D m (oneShotPairMod q) (.permPair r_p)) =
        Fintype.card (Fin (oneShotPairMod q)) :=
      Fintype.card_congr
        { toFun := fun c ↦ c.raw.down
          invFun := fun u ↦ ⟨ULift.up u⟩
          left_inv := fun ⟨⟨_⟩⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_fin]
  rw [hS_card]
  have hidx_or : idx = idxA ∨ idx = idxB := by
    have := idx.2
    have hcases : idx.1 = 2 * r_p.1 + 1 ∨ idx.1 = 2 * r_p.1 + 2 := by
      dsimp only [r_p]
      omega
    rcases hcases with h1 | h2
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext h2)
  rcases hidx_or with hidxA | hidxB
  · have hcnt : intervalSliceCount m_p q l r idx = #S₁ := by
      rw [hidxA, card_intervalSliceFinset_eq]
    rw [hcnt]
    exact (Nat.mul_le_mul_right _ hFib_le).trans hpair.1
  · have hcnt : intervalSliceCount m_p q l r idx = #S₂ := by
      rw [hidxB, card_intervalSliceFinset_eq]
    rw [hcnt]
    exact (Nat.mul_le_mul_right _ hFib_le).trans hpair.2

/-- **Type II interval anti-concentration bound (`2 ≤ s`)**: for any Type II interval `(l, r)`,
the probability that the realized one-shot interval sum vanishes is at most
`2 / Nat.choose q K ≤ 2 * (2 * K / q) ^ K`. -/
theorem oneShot_typeII_prob_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hhead_card : Nat.factorial m ≤ 2 * #(headSupport hq (by omega) e₀ p n δ K))
    (htail_card : Nat.factorial m ≤ 2 * #(tailSupport hq (by omega) e_last p n δ K))
    (hne : ∀ v : OneShotCoord s, (oneShotSupport hq hs e₀ e_last p n δ K v).Nonempty)
    {l r : ℕ} (htype2 : IsTypeIIInterval m_p (4 * s) q K l r) :
    (oneShotMeasure hq hs e₀ e_last p n δ K).real
        (intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
      2 / (Nat.choose q K : ℝ) ∧
    (oneShotMeasure hq hs e₀ e_last p n δ K).real
        (intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
      2 * (2 * (K : ℝ) / (q : ℝ)) ^ K := by
  classical
  have hbound1 :
      (oneShotMeasure hq hs e₀ e_last p n δ K).real
          (intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
        2 / (Nat.choose q K : ℝ) := by
    let S := oneShotSupport hq hs e₀ e_last p n δ K
    let P : (∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) → Prop :=
      fun ω ↦ revConcatBlocksIntervalSum p
        (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n l r = 0
    rw [oneShotMeasure_def, intervalZeroEvent_def]
    change (MeasureTheory.Measure.pi (fun v ↦
      ProbabilityTheory.uniformOn (S v : Set (CoordVal D m (oneShotPairMod q) v)))).real
        {ω | P ω} ≤ 2 / (Nat.choose q K : ℝ)
    rw [measureReal_pi_uniformOn_eq_card_div S hne P]
    obtain ⟨idx, hcnt_ge, hcnt_le⟩ := htype2
    have hchoose_le : Nat.choose q K ≤ Nat.choose q (intervalSliceCount m_p q l r idx) :=
      choose_le_choose_of_le_sub hcnt_ge hcnt_le
    have hnat_cnt :
        #((Fintype.piFinset S).filter P) * Nat.choose q (intervalSliceCount m_p q l r idx) ≤
          2 * ∏ v : OneShotCoord s, #(S v) := by
      by_cases h0 : idx.1 = 0
      · exact card_filter_piFinset_mul_le S P .head _ fun ω_other _ ↦
          typeII_fiber_head_le hq hs hD_card hD_diss e₀ e_last hKq p n δ hhead_card h0 ω_other
      · by_cases htop : idx.1 = 4 * s - 1
        · exact card_filter_piFinset_mul_le S P .tail _ fun ω_other _ ↦
            typeII_fiber_tail_le hq hs hD_card hD_diss e₀ e_last hKq p n δ htail_card htop ω_other
        · let r_p : Fin (2 * s - 1) := ⟨(idx.1 - 1) / 2, by have := idx.2; omega⟩
          exact card_filter_piFinset_mul_le S P (.permPair r_p) _ fun ω_other _ ↦
            typeII_fiber_permPair_le hq hs hD_card hD_diss e₀ e_last hKq p n δ h0 htop ω_other
    have hnat :
        #((Fintype.piFinset S).filter P) * Nat.choose q K ≤
          2 * ∏ v : OneShotCoord s, #(S v) :=
      (Nat.mul_le_mul_left _ hchoose_le).trans hnat_cnt
    have hprod_pos : (0 : ℝ) < ∏ v : OneShotCoord s, (#(S v) : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_pos.mpr (Finset.prod_pos fun v _ ↦ (hne v).card_pos)
    have hchoose_pos : (0 : ℝ) < (Nat.choose q K : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hreal : (#((Fintype.piFinset S).filter P) : ℝ) * (Nat.choose q K : ℝ) ≤
        2 * (∏ v : OneShotCoord s, (#(S v) : ℝ)) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hprod_pos hchoose_pos]
    exact hreal
  exact ⟨hbound1, hbound1.trans (two_div_choose_le_two_mul_pow hK1 (by omega))⟩

/-! ### 3. Single-Block Probability Bound (`s = 1`) -/

/-- **Single-block zero-sum probability bound (`s = 1`)**: for every proper nonempty subinterval
`(l, r)` in the `s = 1` model, the probability that its sum vanishes is at most
`2 / Nat.choose m K ≤ 2 * (2 * K / m) ^ K`. -/
theorem oneShotSingle_prob_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K m_p m_n t_weak : ℕ} (hq : m = 4 * q) (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D₀ : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (hδ_def : δ = ∑ d ∈ D₀, d)
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (hsupp_card : Nat.factorial m ≤ 2 * #(singleGoodSupport hq e₀ p n δ K))
    (hsupp_ne : (singleGoodSupport hq e₀ p n δ K).Nonempty)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < m_p + 1 * m + m_n)
    (hlen : r - l + 1 < m_p + 1 * m + m_n) (ht : r - l + 1 ≤ t_weak) :
    (singleMeasure hq e₀ p n δ K).real
        {c : SingleVal m |
          revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0} ≤
      2 / (Nat.choose m K : ℝ) ∧
    (singleMeasure hq e₀ p n δ K).real
        {c : SingleVal m |
          revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0} ≤
      2 * (2 * (K : ℝ) / (m : ℝ)) ^ K := by
  classical
  let E : Set (SingleVal m) :=
    {c : SingleVal m |
      revConcatBlocksIntervalSum p (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0}
  let cnt := intervalSliceCount m_p m l r (0 : Fin 1)
  have hbound1 : (singleMeasure hq e₀ p n δ K).real E ≤ 2 / (Nat.choose m K : ℝ) := by
    by_cases hdet : cnt = 0 ∨ cnt = m ∨ (m_p ≤ l ∧ r < m_p + m) ∨ cnt ≤ K ∨ m - K ≤ cnt
    · rw [singleMeasure_def, MeasureTheory.measureReal_def]
      let E_fin : Finset (SingleVal m) := Finset.univ.filter (fun c ↦ c ∈ E)
      have hE_eq : (E_fin : Set (SingleVal m)) = E := by
        ext c
        simp [E_fin]
      rw [← hE_eq, ProbabilityTheory.uniformOn_apply_finset]
      have hinter : singleGoodSupport hq e₀ p n δ K ∩ E_fin = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rcases Finset.mem_inter.mp hc with ⟨hc_supp, hc_E⟩
        have hcE := (Finset.mem_filter.mp hc_E).2
        exact oneShotSeqSingle_deterministic_ne_zero hq hK1 hKq hD₀ e₀ hδ_def hseq c
          hc_supp hlr hr hlen ht hdet hcE
      rw [hinter, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, ENNReal.toReal_zero]
      positivity
    · have hcnt_ge : K ≤ cnt := by omega
      have hcnt_le : cnt ≤ m - K := by omega
      have hchoose_le : Nat.choose m K ≤ Nat.choose m cnt :=
        choose_le_choose_of_le_sub hcnt_ge hcnt_le
      have hcard_univ : #(Finset.univ : Finset (SingleVal m)) = Nat.factorial m := by
        rw [Finset.card_univ]
        have heq : Fintype.card (SingleVal m) = Fintype.card (Equiv.Perm (Fin m)) :=
          Fintype.card_congr
            { toFun := SingleVal.raw
              invFun := SingleVal.mk
              left_inv := fun ⟨_⟩ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [heq, Fintype.card_perm, Fintype.card_fin]
      have hratio_le :
          (singleMeasure hq e₀ p n δ K).real E ≤
            2 * (ProbabilityTheory.uniformOn (Set.univ : Set (SingleVal m)) E).toReal := by
        rw [singleMeasure_def, MeasureTheory.measureReal_def]
        have h1 := uniformOn_subset_toReal_le (Finset.subset_univ _) hsupp_ne 2 (by
          rw [hcard_univ]
          exact_mod_cast hsupp_card) E
        simpa only [Finset.coe_univ] using h1
      let E_fin : Finset (SingleVal m) := Finset.univ.filter (fun c ↦ c ∈ E)
      have hE_eq : (E_fin : Set (SingleVal m)) = E := by
        ext c
        simp [E_fin]
      have hunif_univ :
          (ProbabilityTheory.uniformOn (Set.univ : Set (SingleVal m)) E).toReal =
            (#E_fin : ℝ) / (Nat.factorial m : ℝ) := by
        rw [← Finset.coe_univ, ← hE_eq, ProbabilityTheory.uniformOn_apply_finset,
          ENNReal.toReal_div, Finset.univ_inter, hcard_univ, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast]
      let cP := ∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦
        l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r), p i
      let cN := ∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
        l ≤ m_p + 1 * m + j.1 ∧ m_p + 1 * m + j.1 ≤ r), n j
      let S := intervalSliceFinset m_p m l r (0 : Fin 1)
      let PermBad := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        ∑ j ∈ S, (e₀ (π j)).1 = -(cP + cN))
      have hE_le_Perm : #E_fin ≤ #PermBad := by
        refine card_filter_le_of_inj SingleVal.raw singleVal_raw_inj fun c hc ↦ ?_
        have hcE : revConcatBlocksIntervalSum p
            (fun (_ : Fin 1) j ↦ (e₀ (c.raw j)).1) n l r = 0 := (Finset.mem_filter.mp hc).2
        rw [revConcatBlocksIntervalSum_decomp, Fin.sum_univ_one] at hcE
        have hadd0 : (∑ j ∈ S, (e₀ (c.raw j)).1) + (cP + cN) = 0 := by
          calc
            (∑ j ∈ S, (e₀ (c.raw j)).1) + (cP + cN)
              = cP + (∑ j ∈ S, (e₀ (c.raw j)).1) + cN := by abel
            _ = 0 := hcE
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_eq_zero_iff_eq_neg.mp hadd0⟩
      have hPerm_bound := card_perm_subset_sum_eq_le hD₀ e₀ S (-(cP + cN))
      rw [card_intervalSliceFinset_eq] at hPerm_bound
      have hE_mul_le : #E_fin * Nat.choose m K ≤ Nat.factorial m :=
        (Nat.mul_le_mul_left _ hchoose_le).trans
          ((Nat.mul_le_mul_right _ hE_le_Perm).trans hPerm_bound)
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hchoose_pos : (0 : ℝ) < (Nat.choose m K : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hreal_le : (#E_fin : ℝ) / (Nat.factorial m : ℝ) ≤ 1 / (Nat.choose m K : ℝ) := by
        rw [div_le_div_iff₀ hfac_pos hchoose_pos, one_mul]
        exact_mod_cast hE_mul_le
      calc
        (singleMeasure hq e₀ p n δ K).real E
          ≤ 2 * (ProbabilityTheory.uniformOn (Set.univ : Set (SingleVal m)) E).toReal :=
            hratio_le
        _ = 2 * ((#E_fin : ℝ) / (Nat.factorial m : ℝ)) := by rw [hunif_univ]
        _ ≤ 2 * (1 / (Nat.choose m K : ℝ)) := mul_le_mul_of_nonneg_left hreal_le (by norm_num)
        _ = 2 / (Nat.choose m K : ℝ) := by rw [mul_one_div]
  exact ⟨hbound1, hbound1.trans (two_div_choose_le_two_mul_pow hK1 (by omega))⟩

end Papers.arxiv_2602_19989
