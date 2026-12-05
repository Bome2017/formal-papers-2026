module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00898.TabulationCore
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-Slice Conditioning for Simple Tabulation Hashing

This module splits a `(c + 1)`-character simple tabulation seed across a chosen coordinate `i`
and establishes conditional Chernoff and Hoeffding concentration bounds over the resulting
mutually independent slice loads. These bounds power both parts of the Pătraşcu–Thorup
concentration theorem (`thm:tab-chernoff`) in `TabulationHashing.lean`.

## Main definitions

* `Papers.arxiv_2603_00898.splitTabSeed`: equivalence splitting `SimpleTabSeed (c + 1) α w`
  at coordinate `i` into `SimpleTabSeed c α w × (α → Fin (2 ^ w))`.

## Main results

* `Papers.arxiv_2603_00898.tabProb_le_of_split`: conditioning inequality across coordinate `i`.
* `Papers.arxiv_2603_00898.simpleTab_cond_chernoff`: sharp conditional upper and lower
  Chernoff bounds for query-determined bin loads on slices avoiding `q i`.
* `Papers.arxiv_2603_00898.simpleTab_cond_fixedBin_hoeffding`: conditional Hoeffding bound
  for fixed-bin loads with per-slice range bounds `Δ a`.
* `Papers.arxiv_2603_00898.simpleTab_cond_fixedBin_chernoff`: conditional Chernoff bounds
  for fixed-bin loads with uniform max-slice bound `M`.
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability Cslib.BitString MeasureTheory
open scoped BigOperators ENNReal

private theorem bitString_add_add_right {w : ℕ} (a b : Cslib.BitString w) : (a + b) + b = a := by
  funext k
  change Bool.xor (Bool.xor (a k) (b k)) (b k) = a k
  cases a k <;> cases b k <;> rfl

private theorem eq_of_removeNth_eq {c : ℕ} {α : Type*} (i : Fin (c + 1))
    {x₁ x₂ : Fin (c + 1) → α} (hi : x₁ i = x₂ i) (hrem : i.removeNth x₁ = i.removeNth x₂) :
    x₁ = x₂ := by
  funext j
  by_cases hj : j = i
  · subst hj; exact hi
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hrem k

private theorem sum_card_filter_eq_card {γ β δ : Type*} [Fintype β] [DecidableEq δ]
    (S : Finset γ) (f : γ → δ) (g : β → δ) (hg : Function.Injective g)
    (hcover : ∀ x ∈ S, ∃ b, g b = f x) :
    ∑ b : β, (S.filter fun x => f x = g b).card = S.card := by
  classical
  have h1 : S = Finset.univ.biUnion (fun b : β => S.filter fun x => f x = g b) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hx => let ⟨b, hb⟩ := hcover x hx; ⟨b, hx, hb.symm⟩, fun ⟨_, hx, _⟩ => hx⟩
  conv_rhs => rw [h1]
  rw [Finset.card_biUnion]
  intro b₁ _ b₂ _ hne
  exact Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
    hne (hg ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))

/-- Split a `(c + 1)`-character table `T` at coordinate `i : Fin (c + 1)` into the remaining
`c`-character table `T_{-i}` and the `i`-th table `T i`. -/
def splitTabSeed {c w : ℕ} {α : Type*} (i : Fin (c + 1)) :
    SimpleTabSeed (c + 1) α w ≃ SimpleTabSeed c α w × (α → Fin (2 ^ w)) where
  toFun T := (fun j => T (i.succAbove j), T i)
  invFun p := i.insertNth p.2 p.1
  left_inv T := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp
  right_inv p := by
    ext j a
    · simp
    · simp

/-- Decompose `simpleTabHash` across coordinate `i`: `h(x) = h_{-i}(x_{-i}) ⊕ T_i[x_i]`. -/
theorem simpleTabHash_split {c w : ℕ} {α : Type*} (i : Fin (c + 1))
    (T' : SimpleTabSeed c α w) (t : α → Fin (2 ^ w)) (x : Fin (c + 1) → α) :
    (equivFin w).symm (simpleTabHash ((splitTabSeed i).symm (T', t)) x) =
      (equivFin w).symm (simpleTabHash T' (i.removeNth x)) +
        (equivFin w).symm (t (x i)) := by
  simp only [simpleTabHash_eq_eval, simpleTabEval, Equiv.symm_apply_apply, splitTabSeed,
    Equiv.coe_fn_symm_mk]
  rw [Fin.sum_univ_succAbove _ i, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.removeNth]
  · simp

/-- Coordinate-split equality criterion for `simpleTabHash`. -/
private theorem simpleTabHash_split_eq_iff {c w : ℕ} {α : Type*} (i : Fin (c + 1))
    (T' : SimpleTabSeed c α w) (t : α → Fin (2 ^ w)) (x : Fin (c + 1) → α) (b : Fin (2 ^ w)) :
    simpleTabHash ((splitTabSeed i).symm (T', t)) x = b ↔
      simpleTabHash T' (i.removeNth x) =
        equivFin w ((equivFin w).symm b + (equivFin w).symm (t (x i))) := by
  constructor
  · intro h
    apply (equivFin w).symm.injective
    rw [Equiv.symm_apply_apply, ← h, simpleTabHash_split, bitString_add_add_right]
  · intro h
    apply (equivFin w).symm.injective
    rw [simpleTabHash_split]
    have h' := congrArg (equivFin w).symm h
    rw [Equiv.symm_apply_apply] at h'
    rw [h', bitString_add_add_right]

/-- Conditioning helper: if for every `T'` outside a bad set `Bad` of `c`-tables, the slice
`t ↦ (T', t)` satisfies `Pr_t[E (T', t)] ≤ bound` (with `0 ≤ bound`), then
`tabProb E ≤ tabProb Bad + bound`. -/
theorem tabProb_le_of_split {c w : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (i : Fin (c + 1))
    {E : Set (SimpleTabSeed (c + 1) α w)} {Bad : Set (SimpleTabSeed c α w)} {bound : ℝ}
    (hbound : 0 ≤ bound)
    (hcond : ∀ T' : SimpleTabSeed c α w, T' ∉ Bad →
      ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
        {t | (splitTabSeed i).symm (T', t) ∈ E}).toReal ≤ bound) :
    tabProb E ≤ tabProb Bad + bound := by
  classical
  have hE_eq : tabProb E =
      (∑ T' : SimpleTabSeed c α w,
        ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
          {t | (splitTabSeed i).symm (T', t) ∈ E}).toReal) /
      (Fintype.card (SimpleTabSeed c α w) : ℝ) := by
    have hE_card : tabProb E =
        ((Finset.univ.filter fun T : SimpleTabSeed (c + 1) α w => T ∈ E).card : ℝ) /
        (Fintype.card (SimpleTabSeed (c + 1) α w) : ℝ) := tabProb_eq_card_div (· ∈ E)
    rw [hE_card]
    have hbij : (Finset.univ.filter fun T : SimpleTabSeed (c + 1) α w => T ∈ E).card =
        ∑ T' : SimpleTabSeed c α w,
          (Finset.univ.filter fun t : α → Fin (2 ^ w) =>
            (splitTabSeed i).symm (T', t) ∈ E).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun T _ => ⟨(splitTabSeed i T).1, (splitTabSeed i T).2⟩) ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter] at hT
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hT.2
      · intro T₁ _ T₂ _ h
        apply (splitTabSeed i).injective
        rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
        exact Prod.ext h1 (eq_of_heq h2)
      · intro ⟨T', t⟩ h
        rw [Finset.mem_sigma, Finset.mem_filter] at h
        refine ⟨(splitTabSeed i).symm (T', t),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩, ?_⟩
        simp
    rw [hbij, Fintype.card_congr (splitTabSeed i), Fintype.card_prod]
    have hterm : ∀ T' : SimpleTabSeed c α w,
        ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
          {t | (splitTabSeed i).symm (T', t) ∈ E}).toReal =
        ((Finset.univ.filter fun t : α → Fin (2 ^ w) =>
          (splitTabSeed i).symm (T', t) ∈ E).card : ℝ) /
        (Fintype.card (α → Fin (2 ^ w)) : ℝ) := by
      intro T'
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_indicator_eq_sum_filter]
      have hfilt : Finset.univ.filter (· ∈ {t | (splitTabSeed i).symm (T', t) ∈ E}) =
          Finset.univ.filter (fun t => (splitTabSeed i).symm (T', t) ∈ E) := by ext t; simp
      rw [hfilt]
      simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
    simp_rw [hterm, ← Finset.sum_div, div_div, Nat.cast_sum, Nat.cast_mul, mul_comm]
  rw [hE_eq]
  have hBad_eq : tabProb Bad =
      ((Finset.univ.filter fun T' : SimpleTabSeed c α w => T' ∈ Bad).card : ℝ) /
      (Fintype.card (SimpleTabSeed c α w) : ℝ) := tabProb_eq_card_div (· ∈ Bad)
  rw [hBad_eq]
  have hden_pos : (0 : ℝ) < (Fintype.card (SimpleTabSeed c α w) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := SimpleTabSeed c α w)
  have hsum_le : ∑ T' : SimpleTabSeed c α w,
      ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
        {t | (splitTabSeed i).symm (T', t) ∈ E}).toReal ≤
      ((Finset.univ.filter fun T' : SimpleTabSeed c α w => T' ∈ Bad).card : ℝ) +
        (Fintype.card (SimpleTabSeed c α w) : ℝ) * bound := by
    calc ∑ T' : SimpleTabSeed c α w, _
        ≤ ∑ T' : SimpleTabSeed c α w, ((if T' ∈ Bad then (1 : ℝ) else 0) + bound) :=
          Finset.sum_le_sum fun T' _ => by
            by_cases hB : T' ∈ Bad
            · rw [ite_eq_left hB]
              have h1 : (PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
                  {t | (splitTabSeed i).symm (T', t) ∈ E} ≤ 1 :=
                (OuterMeasure.mono _ (Set.subset_univ _)).trans_eq
                  ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
              have hle1 : ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
                  {t | (splitTabSeed i).symm (T', t) ∈ E}).toReal ≤ 1 := by
                simpa using (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
                  ENNReal.one_ne_top).mpr h1
              linarith
            · rw [ite_eq_right hB, zero_add]
              exact hcond T' hB
      _ = ((Finset.univ.filter fun T' : SimpleTabSeed c α w => T' ∈ Bad).card : ℝ) +
            (Fintype.card (SimpleTabSeed c α w) : ℝ) * bound := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp [Finset.sum_boole]
  rw [div_le_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
  linarith

/-- Conditional slice Chernoff bounds (upper and lower) for keys avoiding `q i` in coordinate `i`.
When `T'` is fixed such that every slice `G_a = {x_{-i} | x ∈ S, x i = a}` (`a ≠ q i`) has max
bin load at most `M ≥ 1` under `T'`, varying `t = T i` uniformly (conditioned on `t (q i)`) makes
the slice loads mutually independent in `[0, M]`, yielding sharp Chernoff bounds. -/
theorem simpleTab_cond_chernoff {c w M : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hM : 1 ≤ M) (i : Fin (c + 1)) (S : Finset (Fin (c + 1) → α))
    (q : Fin (c + 1) → α) (hqS : ∀ x ∈ S, x i ≠ q i)
    (binOf : Fin (2 ^ w) → Fin (2 ^ w)) (T' : SimpleTabSeed c α w)
    (hload : ∀ a : α, a ≠ q i → ∀ b : Fin (2 ^ w),
      simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth) b ≤ M)
    {dev : ℝ} (hdev : 0 ≤ dev) (hSne : 0 < S.card) :
    let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
      {t | μ + dev ≤ (queryLoad ((splitTabSeed i).symm (T', t)) S q binOf : ℝ)}).toReal ≤
        Real.exp (-chernoffPhi μ dev / (M : ℝ)) ∧
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
      {t | (queryLoad ((splitTabSeed i).symm (T', t)) S q binOf : ℝ) ≤ μ - dev}).toReal ≤
        Real.exp (-dev ^ 2 / (2 * (M : ℝ) * μ)) := by
  intro μ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.mpr hSne) hm_pos
  let α' := {a : α // a ≠ q i}
  let eTab : (α → Fin (2 ^ w)) ≃ Fin (2 ^ w) × (α' → Fin (2 ^ w)) :=
    { toFun := fun t => (t (q i), fun a => t a.1)
      invFun := fun p a => if h : a = q i then p.1 else p.2 ⟨a, h⟩
      left_inv := fun t => by funext a; by_cases h : a = q i <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i a; simp [a.2] }
  let sliceLoad (v : Fin (2 ^ w)) (a : α') (u : Fin (2 ^ w)) : ℕ :=
    let target := equivFin w ((equivFin w).symm
      (binOf (equivFin w ((equivFin w).symm (simpleTabHash T' (i.removeNth q)) +
        (equivFin w).symm v))) + (equivFin w).symm u)
    simpleTabLoad T' ((S.filter fun x => x i = a.1).image i.removeNth) target
  have hq_decomp : ∀ (v : Fin (2 ^ w)) (t' : α' → Fin (2 ^ w)),
      queryLoad ((splitTabSeed i).symm (T', eTab.symm (v, t'))) S q binOf =
        ∑ a : α', sliceLoad v a (t' a) := by
    intro v t'
    let t := eTab.symm (v, t')
    have ht_q : t (q i) = v := by simp [t, eTab]
    have ht_ne : ∀ a : α', t a.1 = t' a := fun a => by simp [t, eTab, a.2]
    let b₀ := binOf (simpleTabHash ((splitTabSeed i).symm (T', t)) q)
    have hb₀ : b₀ = binOf (equivFin w
        ((equivFin w).symm (simpleTabHash T' (i.removeNth q)) + (equivFin w).symm v)) := by
      dsimp only [b₀]
      congr 1
      apply (equivFin w).symm.injective
      rw [Equiv.symm_apply_apply, simpleTabHash_split, ht_q]
    rw [queryLoad_eq_simpleTabLoad, simpleTabLoad_eq_card_filter]
    have hpart : S.filter (fun x => simpleTabHash ((splitTabSeed i).symm (T', t)) x = b₀) =
        Finset.univ.biUnion (fun a : α' =>
          (S.filter fun x => x i = a.1).filter fun x =>
            simpleTabHash ((splitTabSeed i).symm (T', t)) x = b₀) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hxS, hhash⟩
        exact ⟨⟨x i, hqS x hxS⟩, ⟨hxS, rfl⟩, hhash⟩
      · rintro ⟨_, ⟨hxS, _⟩, hhash⟩
        exact ⟨hxS, hhash⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [sliceLoad]
      rw [simpleTabLoad_eq_card_filter, ← hb₀]
      have hinj : Set.InjOn i.removeNth
          ((S.filter fun x => x i = a.1) : Set (Fin (c + 1) → α)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        exact eq_of_removeNth_eq i
          ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq
      rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      have hxi : x i = a.1 := hx.2
      rw [simpleTabHash_split_eq_iff, hxi, ht_ne a]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
      exact hne (Subtype.ext (h1.symm.trans h2))
  have hmean_fixed : ∀ v : Fin (2 ^ w),
      ∑ a : α', ∑ u : Fin (2 ^ w),
        (PMF.uniformOfFintype (Fin (2 ^ w)) u).toReal * ((sliceLoad v a u : ℝ) / (M : ℝ)) =
      μ / (M : ℝ) := by
    intro v
    have heach_a : ∀ a : α',
        ∑ u : Fin (2 ^ w),
          (PMF.uniformOfFintype (Fin (2 ^ w)) u).toReal * ((sliceLoad v a u : ℝ) / (M : ℝ)) =
        ((S.filter fun x => x i = a.1).card : ℝ) / (((2 ^ w : ℕ) : ℝ) * (M : ℝ)) := by
      intro a
      let base := (equivFin w).symm
        (binOf (equivFin w ((equivFin w).symm (simpleTabHash T' (i.removeNth q)) +
          (equivFin w).symm v)))
      let shift : Fin (2 ^ w) ≃ Fin (2 ^ w) :=
        { toFun := fun u => equivFin w (base + (equivFin w).symm u)
          invFun := fun u => equivFin w (base + (equivFin w).symm u)
          left_inv := fun u => by simp
          right_inv := fun u => by simp }
      have hsum_load : ∑ u : Fin (2 ^ w), sliceLoad v a u =
          (S.filter fun x => x i = a.1).card := by
        have h1 : ∑ u : Fin (2 ^ w), sliceLoad v a u =
            ∑ b : Fin (2 ^ w),
              simpleTabLoad T' ((S.filter fun x => x i = a.1).image i.removeNth) b :=
          Fintype.sum_equiv shift _ _ fun _ => rfl
        rw [h1]
        have h2 : ∑ b : Fin (2 ^ w),
            simpleTabLoad T' ((S.filter fun x => x i = a.1).image i.removeNth) b =
            ((S.filter fun x => x i = a.1).image i.removeNth).card :=
          sum_simpleTabLoad T' _
        rw [h2]
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq =>
          eq_of_removeNth_eq i
            ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_div]
      have hsum_r : (∑ u : Fin (2 ^ w), (sliceLoad v a u : ℝ)) =
          ((S.filter fun x => x i = a.1).card : ℝ) := by exact_mod_cast hsum_load
      rw [hsum_r]
      ring
    simp_rw [heach_a, ← Finset.sum_div]
    have hsum_S : ∑ a : α', (S.filter fun x => x i = a.1).card = S.card :=
      sum_card_filter_eq_card S (fun x => x i) Subtype.val Subtype.val_injective fun x hx =>
        ⟨⟨x i, hqS x hx⟩, rfl⟩
    have hsum_Sr : (∑ a : α', ((S.filter fun x => x i = a.1).card : ℝ)) = (S.card : ℝ) := by
      exact_mod_cast hsum_S
    rw [hsum_Sr]
    dsimp only [μ]
    ring
  have havg : ∀ (P : (α → Fin (2 ^ w)) → Prop) (B : ℝ),
      (∀ v : Fin (2 ^ w),
        ((Cslib.Probability.PMF.pi
            (fun _ : α' => PMF.uniformOfFintype (Fin (2 ^ w)))).toOuterMeasure
          {t' | P (eTab.symm (v, t'))}).toReal ≤ B) →
      ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure {t | P t}).toReal ≤ B := by
    classical
    intro P B hv
    have hlhs : ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure {t | P t}).toReal =
        (∑ v : Fin (2 ^ w),
          ((Cslib.Probability.PMF.pi
              (fun _ : α' => PMF.uniformOfFintype (Fin (2 ^ w)))).toOuterMeasure
            {t' | P (eTab.symm (v, t'))}).toReal) / ((2 ^ w : ℕ) : ℝ) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_indicator_eq_sum_filter]
      have hfilt : Finset.univ.filter (· ∈ {t | P t}) = Finset.univ.filter P := by ext t; simp
      rw [hfilt]
      simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_inv]
      have hcard_bij : (Finset.univ.filter P).card =
          ∑ v : Fin (2 ^ w), (Finset.univ.filter fun t' : α' → Fin (2 ^ w) =>
            P (eTab.symm (v, t'))).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun t _ => ⟨(eTab t).1, (eTab t).2⟩) ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_filter] at ht
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simpa using ht.2
        · intro t₁ _ t₂ _ h
          apply eTab.injective
          rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
          exact Prod.ext h1 (eq_of_heq h2)
        · intro ⟨v, t'⟩ h
          rw [Finset.mem_sigma, Finset.mem_filter] at h
          refine ⟨eTab.symm (v, t'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩, by simp⟩
      have hpi_eq : ∀ v : Fin (2 ^ w),
          ((Cslib.Probability.PMF.pi
              (fun _ : α' => PMF.uniformOfFintype (Fin (2 ^ w)))).toOuterMeasure
            {t' | P (eTab.symm (v, t'))}).toReal =
          ((Finset.univ.filter fun t' : α' → Fin (2 ^ w) => P (eTab.symm (v, t'))).card : ℝ) /
          (Fintype.card (α' → Fin (2 ^ w)) : ℝ) := by
        intro v
        rw [Cslib.Probability.PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply, tsum_fintype,
          Finset.sum_indicator_eq_sum_filter]
        have hf2 : Finset.univ.filter (· ∈ {t' | P (eTab.symm (v, t'))}) =
            Finset.univ.filter (fun t' => P (eTab.symm (v, t'))) := by ext t'; simp
        rw [hf2]
        simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
      simp_rw [hpi_eq, ← Finset.sum_div, div_div, hcard_bij, Fintype.card_congr eTab,
        Fintype.card_prod, Fintype.card_fin, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, mul_comm]
    rw [hlhs, div_le_iff₀ hm_pos]
    calc ∑ v : Fin (2 ^ w), _ ≤ ∑ _v : Fin (2 ^ w), B := Finset.sum_le_sum fun v _ => hv v
      _ = B * ((2 ^ w : ℕ) : ℝ) := by simp [mul_comm]
  constructor
  · refine havg _ _ fun v => ?_
    let score : α' → Fin (2 ^ w) → ℝ := fun a u => (sliceLoad v a u : ℝ) / (M : ℝ)
    have hscore : ∀ a u, u ∈ (PMF.uniformOfFintype (Fin (2 ^ w))).support →
        score a u ∈ Set.Icc 0 1 := by
      intro a u _
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hM_pos]
      exact_mod_cast hload a.1 a.2 _
    have hchern := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log
      (fun _ : α' => PMF.uniformOfFintype (Fin (2 ^ w))) score hscore
      (μ := μ / (M : ℝ)) (δ := dev / μ) (le_of_eq (hmean_fixed v)) (div_nonneg hdev hμ_pos.le)
    have hev : {t' | μ + dev ≤
          (queryLoad ((splitTabSeed i).symm (T', eTab.symm (v, t'))) S q binOf : ℝ)} =
        {t' | (1 + dev / μ) * (μ / (M : ℝ)) ≤ ∑ a : α', score a (t' a)} := by
      ext t'
      simp only [Set.mem_ofPred_eq, hq_decomp v t', Nat.cast_sum, score, ← Finset.sum_div]
      have h1 : (1 + dev / μ) * (μ / (M : ℝ)) = (μ + dev) / (M : ℝ) := by field_simp
      rw [h1, div_le_div_iff_of_pos_right hM_pos]
    rw [hev]
    refine hchern.trans_eq (congrArg Real.exp ?_)
    rw [chernoffPhi_eq]
    field_simp
    ring
  · refine havg _ _ fun v => ?_
    let score : α' → Fin (2 ^ w) → ℝ := fun a u => (sliceLoad v a u : ℝ) / (M : ℝ)
    have hscore : ∀ a u, u ∈ (PMF.uniformOfFintype (Fin (2 ^ w))).support →
        score a u ∈ Set.Icc 0 1 := by
      intro a u _
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hM_pos]
      exact_mod_cast hload a.1 a.2 _
    have hchern := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun _ : α' => PMF.uniformOfFintype (Fin (2 ^ w))) score hscore
      (μ := μ / (M : ℝ)) (δ := dev / μ) (le_of_eq (hmean_fixed v).symm) (div_nonneg hdev hμ_pos.le)
    have hev : {t' | (queryLoad ((splitTabSeed i).symm (T', eTab.symm (v, t'))) S q binOf : ℝ) ≤
          μ - dev} =
        {t' | ∑ a : α', score a (t' a) ≤ (1 - dev / μ) * (μ / (M : ℝ))} := by
      ext t'
      simp only [Set.mem_ofPred_eq, hq_decomp v t', Nat.cast_sum, score, ← Finset.sum_div]
      have h1 : (1 - dev / μ) * (μ / (M : ℝ)) = (μ - dev) / (M : ℝ) := by field_simp
      rw [h1, div_le_div_iff_of_pos_right hM_pos]
    rw [hev]
    refine hchern.trans_eq (congrArg Real.exp ?_)
    field_simp

/-- Conditional slice Hoeffding bound for a fixed bin `b` (no query ball), used in the
inductive proof of Part 2 of Pătraşcu–Thorup (`main.tex:379`). -/
theorem simpleTab_cond_fixedBin_hoeffding {c w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (i : Fin (c + 1)) (S : Finset (Fin (c + 1) → α)) (b : Fin (2 ^ w))
    (T' : SimpleTabSeed c α w) (Δ : α → ℝ)
    (hΔ : ∀ a : α, ∀ y : Fin (2 ^ w),
      |(simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth) y : ℝ) -
        ((S.filter fun x => x i = a).card : ℝ) / ((2 ^ w : ℕ) : ℝ)| ≤ Δ a)
    {dev : ℝ} (hdev : 0 ≤ dev) :
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
      {t | dev ≤ |(simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ) -
        (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)|}).toReal ≤
      2 * Real.exp (-2 * dev ^ 2 / ∑ a : α, (2 * Δ a) ^ 2) := by
  let score : α → Fin (2 ^ w) → ℝ := fun a u =>
    (simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth)
      (equivFin w ((equivFin w).symm b + (equivFin w).symm u)) : ℝ)
  have hload_eq : ∀ t : α → Fin (2 ^ w),
      (simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ) = ∑ a : α, score a (t a) := by
    intro t
    dsimp only [score]
    norm_cast
    simp_rw [simpleTabLoad_eq_card_filter]
    have hpart : S.filter (fun x => simpleTabHash ((splitTabSeed i).symm (T', t)) x = b) =
        Finset.univ.biUnion (fun a : α =>
          (S.filter fun x => x i = a).filter fun x =>
            simpleTabHash ((splitTabSeed i).symm (T', t)) x = b) := by
      ext x; simp
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hinj : Set.InjOn i.removeNth ((S.filter fun x => x i = a) : Set (Fin (c + 1) → α)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        exact eq_of_removeNth_eq i
          ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq
      rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      have hxi : x i = a := hx.2
      rw [simpleTabHash_split_eq_iff, hxi]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2)
  have hmean : ∑ y : α → Fin (2 ^ w),
      (Cslib.Probability.PMF.pi (fun _ : α => PMF.uniformOfFintype (Fin (2 ^ w))) y).toReal *
        (∑ a : α, score a (y a)) =
      (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ) := by
    rw [Cslib.Probability.PMF.sum_pi_mul_sum]
    have heach : ∀ a : α,
        ∑ u : Fin (2 ^ w), (PMF.uniformOfFintype (Fin (2 ^ w)) u).toReal * score a u =
          ((S.filter fun x => x i = a).card : ℝ) / ((2 ^ w : ℕ) : ℝ) := by
      intro a
      let shift : Fin (2 ^ w) ≃ Fin (2 ^ w) :=
        { toFun := fun u => equivFin w ((equivFin w).symm b + (equivFin w).symm u)
          invFun := fun u => equivFin w ((equivFin w).symm b + (equivFin w).symm u)
          left_inv := fun u => by simp
          right_inv := fun u => by simp }
      have hsum_load : ∑ u : Fin (2 ^ w), score a u =
          ((S.filter fun x => x i = a).card : ℝ) := by
        have h1 : ∑ u : Fin (2 ^ w), score a u =
            ∑ y : Fin (2 ^ w),
              (simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth) y : ℝ) :=
          Fintype.sum_equiv shift _ _ fun _ => rfl
        rw [h1]
        norm_cast
        rw [sum_simpleTabLoad]
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq =>
          eq_of_removeNth_eq i
            ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin, ← Finset.mul_sum, hsum_load, div_eq_inv_mul]
    simp_rw [heach, ← Finset.sum_div]
    have hsum_S : ∑ a : α, (S.filter fun x => x i = a).card = S.card :=
      sum_card_filter_eq_card S (fun x => x i) id Function.injective_id fun x _ => ⟨x i, rfl⟩
    have hsum_Sr : (∑ a : α, ((S.filter fun x => x i = a).card : ℝ)) = (S.card : ℝ) := by
      exact_mod_cast hsum_S
    rw [hsum_Sr]
  have hbd : HasBoundedDifferences (fun t : α → Fin (2 ^ w) => ∑ a : α, score a (t a))
      (fun a => 2 * Δ a) := by
    refine hasBoundedDifferences_sum fun a u₁ u₂ => ?_
    set μa := ((S.filter fun x => x i = a).card : ℝ) / ((2 ^ w : ℕ) : ℝ)
    have h1 := hΔ a (equivFin w ((equivFin w).symm b + (equivFin w).symm u₁))
    have h2 := hΔ a (equivFin w ((equivFin w).symm b + (equivFin w).symm u₂))
    have htri : |score a u₁ - score a u₂| ≤ |score a u₁ - μa| + |score a u₂ - μa| := by
      calc |score a u₁ - score a u₂|
          = |(score a u₁ - μa) - (score a u₂ - μa)| := by ring_nf
        _ ≤ |score a u₁ - μa| + |score a u₂ - μa| := abs_sub _ _
    linarith
  have hmc := hbd.pi_abs_sub_mean_ge (fun _ : α => PMF.uniformOfFintype (Fin (2 ^ w))) hdev
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at hmc hmean
  have hev : {t : α → Fin (2 ^ w) | dev ≤ |(simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ) -
      (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)|} =
      {t | dev ≤ |∑ a : α, score a (t a) -
        ∑ y, (PMF.uniformOfFintype (α → Fin (2 ^ w)) y).toReal *
          ∑ a : α, score a (y a)|} := by
    ext t
    simp only [Set.mem_ofPred_eq, hload_eq t, hmean]
  rw [hev]
  exact hmc

/-- Conditional slice Chernoff bounds for a fixed bin `b` (no query ball), when every slice
has load at most `M ≥ 1` under `T'`. -/
theorem simpleTab_cond_fixedBin_chernoff {c w M : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hM : 1 ≤ M) (i : Fin (c + 1)) (S : Finset (Fin (c + 1) → α)) (b : Fin (2 ^ w))
    (T' : SimpleTabSeed c α w)
    (hload : ∀ a : α, ∀ y : Fin (2 ^ w),
      simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth) y ≤ M)
    {dev : ℝ} (hdev : 0 ≤ dev) (hSne : 0 < S.card) :
    let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
      {t | μ + dev ≤ (simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ)}).toReal ≤
        Real.exp (-dev ^ 2 / ((M : ℝ) * (2 * μ + dev))) ∧
    ((PMF.uniformOfFintype (α → Fin (2 ^ w))).toOuterMeasure
      {t | (simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ) ≤ μ - dev}).toReal ≤
        Real.exp (-dev ^ 2 / (2 * (M : ℝ) * μ)) := by
  intro μ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.mpr hSne) hm_pos
  let score : α → Fin (2 ^ w) → ℝ := fun a u =>
    (simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth)
      (equivFin w ((equivFin w).symm b + (equivFin w).symm u)) : ℝ) / (M : ℝ)
  have hscore : ∀ a u, u ∈ (PMF.uniformOfFintype (Fin (2 ^ w))).support →
      score a u ∈ Set.Icc 0 1 := fun a u _ =>
    ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hload a _)⟩
  have hload_eq : ∀ t : α → Fin (2 ^ w),
      (simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ) / (M : ℝ) =
        ∑ a : α, score a (t a) := by
    intro t
    simp only [score, ← Finset.sum_div]
    congr 1
    norm_cast
    simp_rw [simpleTabLoad_eq_card_filter]
    have hpart : S.filter (fun x => simpleTabHash ((splitTabSeed i).symm (T', t)) x = b) =
        Finset.univ.biUnion (fun a : α =>
          (S.filter fun x => x i = a).filter fun x =>
            simpleTabHash ((splitTabSeed i).symm (T', t)) x = b) := by
      ext x; simp
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hinj : Set.InjOn i.removeNth ((S.filter fun x => x i = a) : Set (Fin (c + 1) → α)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        exact eq_of_removeNth_eq i
          ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq
      rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1; ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      have hxi : x i = a := hx.2
      rw [simpleTabHash_split_eq_iff, hxi]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2)
  have hmean : ∑ a : α, ∑ u : Fin (2 ^ w),
      (PMF.uniformOfFintype (Fin (2 ^ w)) u).toReal * score a u = μ / (M : ℝ) := by
    have heach : ∀ a : α,
        ∑ u : Fin (2 ^ w), (PMF.uniformOfFintype (Fin (2 ^ w)) u).toReal * score a u =
          ((S.filter fun x => x i = a).card : ℝ) / (((2 ^ w : ℕ) : ℝ) * (M : ℝ)) := by
      intro a
      let shift : Fin (2 ^ w) ≃ Fin (2 ^ w) :=
        { toFun := fun u => equivFin w ((equivFin w).symm b + (equivFin w).symm u)
          invFun := fun u => equivFin w ((equivFin w).symm b + (equivFin w).symm u)
          left_inv := fun u => by simp
          right_inv := fun u => by simp }
      have hsum_load : ∑ u : Fin (2 ^ w),
          (simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth)
            (shift u) : ℝ) = ((S.filter fun x => x i = a).card : ℝ) := by
        rw [Fintype.sum_equiv shift _
          (fun y => (simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth) y : ℝ))
          fun _ => rfl]
        norm_cast
        rw [sum_simpleTabLoad]
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq =>
          eq_of_removeNth_eq i
            ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq
      simp only [score, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_div]
      change (((2 ^ w : ℕ) : ℝ)⁻¹ * ((∑ u : Fin (2 ^ w),
        (simpleTabLoad T' ((S.filter fun x => x i = a).image i.removeNth) (shift u) : ℝ)) /
        (M : ℝ))) = _
      rw [hsum_load]
      ring
    simp_rw [heach, ← Finset.sum_div]
    have hsum_S : ∑ a : α, (S.filter fun x => x i = a).card = S.card :=
      sum_card_filter_eq_card S (fun x => x i) id Function.injective_id fun x _ => ⟨x i, rfl⟩
    have hsum_Sr : (∑ a : α, ((S.filter fun x => x i = a).card : ℝ)) = (S.card : ℝ) := by
      exact_mod_cast hsum_S
    rw [hsum_Sr]; dsimp only [μ]; ring
  constructor
  · have hc := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (fun _ : α => PMF.uniformOfFintype (Fin (2 ^ w))) score hscore
      (μ := μ / (M : ℝ)) (δ := dev / μ) (le_of_eq hmean) (div_nonneg hdev hμ_pos.le)
    rw [Cslib.Probability.PMF.pi_uniformOfFintype] at hc
    have hev : {t | μ + dev ≤ (simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ)} =
        {t | (1 + dev / μ) * (μ / (M : ℝ)) ≤ ∑ a : α, score a (t a)} := by
      ext t
      simp only [Set.mem_ofPred_eq, ← hload_eq t]
      have h1 : (1 + dev / μ) * (μ / (M : ℝ)) = (μ + dev) / (M : ℝ) := by field_simp
      rw [h1, div_le_div_iff_of_pos_right hM_pos]
    rw [hev]
    refine hc.trans_eq (congrArg Real.exp ?_)
    have hden : (0 : ℝ) < 2 * μ + dev := by linarith
    have hden2 : (0 : ℝ) < 2 + dev / μ := by positivity
    field_simp
  · have hc := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun _ : α => PMF.uniformOfFintype (Fin (2 ^ w))) score hscore
      (μ := μ / (M : ℝ)) (δ := dev / μ) (le_of_eq hmean.symm) (div_nonneg hdev hμ_pos.le)
    rw [Cslib.Probability.PMF.pi_uniformOfFintype] at hc
    have hev : {t | (simpleTabLoad ((splitTabSeed i).symm (T', t)) S b : ℝ) ≤ μ - dev} =
        {t | ∑ a : α, score a (t a) ≤ (1 - dev / μ) * (μ / (M : ℝ))} := by
      ext t
      simp only [Set.mem_ofPred_eq, ← hload_eq t]
      have h1 : (1 - dev / μ) * (μ / (M : ℝ)) = (μ - dev) / (M : ℝ) := by field_simp
      rw [h1, div_le_div_iff_of_pos_right hM_pos]
    rw [hev]
    refine hc.trans_eq (congrArg Real.exp ?_)
    field_simp

end Papers.arxiv_2603_00898
