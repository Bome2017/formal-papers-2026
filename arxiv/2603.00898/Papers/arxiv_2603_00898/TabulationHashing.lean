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

public import Papers.arxiv_2603_00898.TabulationCond
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pătraşcu–Thorup Concentration Bounds for Simple Tabulation Hashing, Part 1 (Section 2.3.2)

This module gives an unconditional proof under standard Lean axioms of Part 1 of **Theorem 2.5**
(`thm:tab-chernoff`, `main.tex:368-378`) of Hutton and Melrod, *High Probability Work Efficient
Parallel Algorithms* (`arXiv:2603.00898`), establishing the Pătraşcu–Thorup Chernoff-type
concentration bounds for `c`-character simple tabulation hashing into `m = 2 ^ w ≥ n^{1 - 1/(2c)}`
bins (Part 2 for `m ≤ n^{1 - 1/(2c)}` is proved in `TabulationManyBalls.lean`):

* `patrascu_thorup_small_delta` (`eq:tab-pt-1`, `main.tex:371`):
  `Pr[|X_q - μ| > δ μ] < 2 exp(-Ω(δ^2 μ)) + m^{-γ}` for `δ ∈ (0, 1]`.
* `patrascu_thorup_large_delta` (`eq:tab-pt-2`, `main.tex:375`):
  `Pr[X_q > (1 + δ) μ] < (1 + δ)^{-Ω((1 + δ) μ)} + m^{-γ}` for `δ ≥ δ₀ > 0`.
* `patrascu_thorup_fixed_bin`: fixed-bin specialization obtained by lifting `α` to `Option α`.

## Main results

* `Papers.arxiv_2603_00898.patrascu_thorup_small_delta` (`thm:tab-chernoff`, `eq:tab-pt-1`).
* `Papers.arxiv_2603_00898.patrascu_thorup_large_delta` (`thm:tab-chernoff`, `eq:tab-pt-2`).
* `Papers.arxiv_2603_00898.patrascu_thorup_fixed_bin`.
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability Cslib.BitString MeasureTheory
open scoped BigOperators ENNReal

universe u

/-! ### Private Auxiliary Lemmas -/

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

private theorem tabProb_empty {c w : ℕ} {α : Type*} [Fintype α] :
    tabProb (c := c) (w := w) (α := α) ∅ = 0 := by
  classical
  have h : (∅ : Set (SimpleTabSeed c α w)) = {T | False} := by ext; simp
  rw [h, tabProb_eq_card_div]
  simp

private theorem tabProb_union_le {c w : ℕ} {α : Type*} [Fintype α]
    (E₁ E₂ : Set (SimpleTabSeed c α w)) :
    tabProb (E₁ ∪ E₂) ≤ tabProb E₁ + tabProb E₂ := by
  classical
  have hcover : E₁ ∪ E₂ ⊆ ⋃ b ∈ ({true, false} : Finset Bool), if b then E₁ else E₂ := by
    intro T hT
    rcases hT with h1 | h2
    · exact Set.mem_iUnion₂.mpr ⟨true, by simp, by simpa using h1⟩
    · exact Set.mem_iUnion₂.mpr ⟨false, by simp, by simpa using h2⟩
  have h1 := (tabProb_mono hcover).trans (tabProb_biUnion_le ({true, false} : Finset Bool)
    fun b => if b then E₁ else E₂)
  simpa using h1

/-- Reverse coordinate conditioning: averaging over the `i`-th lookup table `t : α → Fin (2 ^ w)`
when every fixed `t` yields a bound `≤ B` over `T' : SimpleTabSeed c α w`. -/
private theorem tabProb_le_of_split_right {c w : ℕ} {α : Type*} [Fintype α]
    (i : Fin (c + 1)) {E : Set (SimpleTabSeed (c + 1) α w)} {B : ℝ}
    (hcond : ∀ t : α → Fin (2 ^ w),
      tabProb {T' : SimpleTabSeed c α w | (splitTabSeed i).symm (T', t) ∈ E} ≤ B) :
    tabProb E ≤ B := by
  classical
  have hEset : E = {T | T ∈ E} := by ext; simp
  rw [hEset, tabProb_eq_card_div (· ∈ E)]
  have hbij : (Finset.univ.filter fun T : SimpleTabSeed (c + 1) α w => T ∈ E).card =
      ∑ t : α → Fin (2 ^ w),
        (Finset.univ.filter fun T' : SimpleTabSeed c α w =>
          (splitTabSeed i).symm (T', t) ∈ E).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun T _ => ⟨(splitTabSeed i T).2, (splitTabSeed i T).1⟩) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter] at hT
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hT.2
    · intro T₁ _ T₂ _ h
      apply (splitTabSeed i).injective
      rcases Sigma.mk.inj_iff.mp h with ⟨h2, h1⟩
      exact Prod.ext (eq_of_heq h1) h2
    · intro ⟨t, T'⟩ h
      rw [Finset.mem_sigma, Finset.mem_filter] at h
      exact ⟨(splitTabSeed i).symm (T', t),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩, by simp⟩
  have hden_t : (0 : ℝ) < (Fintype.card (α → Fin (2 ^ w)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α → Fin (2 ^ w))
  have hden_T : (0 : ℝ) < (Fintype.card (SimpleTabSeed c α w) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := SimpleTabSeed c α w)
  rw [hbij, Fintype.card_congr (splitTabSeed i), Fintype.card_prod, Nat.cast_sum, Nat.cast_mul,
    ← div_div, Finset.sum_div]
  rw [div_le_iff₀ hden_t]
  calc ∑ t : α → Fin (2 ^ w),
        ((Finset.univ.filter fun T' : SimpleTabSeed c α w =>
          (splitTabSeed i).symm (T', t) ∈ E).card : ℝ) /
        (Fintype.card (SimpleTabSeed c α w) : ℝ)
      = ∑ t : α → Fin (2 ^ w),
          tabProb {T' : SimpleTabSeed c α w | (splitTabSeed i).symm (T', t) ∈ E} :=
        Finset.sum_congr rfl fun t _ => (tabProb_eq_card_div _).symm
    _ ≤ ∑ _t : α → Fin (2 ^ w), B := Finset.sum_le_sum fun t _ => hcond t
    _ = B * (Fintype.card (α → Fin (2 ^ w)) : ℝ) := by simp [mul_comm]

/-- Exact Markov bound for `queryLoad`: when `q ∉ S` and `δ > 0`,
`Pr[queryLoad T S q binOf > (1 + δ) μ] ≤ (1 + δ)⁻¹`. -/
private theorem queryLoad_markov_le {c w : ℕ} {α : Type*} [Fintype α]
    {S : Finset (Fin c → α)} {q : Fin c → α} (hq : q ∉ S)
    (binOf : Fin (2 ^ w) → Fin (2 ^ w)) (hSne : 0 < S.card) {δ : ℝ} (hδ : 0 < δ) :
    let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
    tabProb {T : SimpleTabSeed c α w | (1 + δ) * μ < (queryLoad T S q binOf : ℝ)} ≤
      (1 + δ)⁻¹ := by
  classical
  intro μ
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.mpr hSne) hm_pos
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hden_pos : (0 : ℝ) < (Fintype.card (SimpleTabSeed c α w) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := SimpleTabSeed c α w)
  have heach_x : ∀ x ∈ S,
      (Finset.univ.filter fun T : SimpleTabSeed c α w =>
        simpleTabHash T x = binOf (simpleTabHash T q)).card * (2 ^ w) =
      Fintype.card (SimpleTabSeed c α w) := by
    intro x hxS
    have hxq : x ≠ q := fun h => hq (h ▸ hxS)
    have hex : ∃ i : Fin c, x i ≠ q i := by
      by_contra hall
      push Not at hall
      exact hxq (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let Rest := {p : Fin c × α // p ≠ (i₀, x i₀)} → Fin (2 ^ w)
    let eSingle : SimpleTabSeed c α w ≃ Fin (2 ^ w) × Rest :=
      { toFun := fun T => (T i₀ (x i₀), fun p => T p.1.1 p.1.2)
        invFun := fun p j a =>
          if h : (j, a) = (i₀, x i₀) then p.1 else p.2 ⟨(j, a), h⟩
        left_inv := fun T => by
          funext j a
          by_cases h : (j, a) = (i₀, x i₀)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
          · simp [h]
        right_inv := fun p => by
          ext
          · simp
          · rename_i r; simp [r.2] }
    have hq_indep : ∀ (v₁ v₂ : Fin (2 ^ w)) (r : Rest),
        simpleTabHash (eSingle.symm (v₁, r)) q = simpleTabHash (eSingle.symm (v₂, r)) q := by
      intro v₁ v₂ r
      simp only [simpleTabHash_eq_eval, simpleTabEval]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : ¬(j = i₀ ∧ q j = x i₀) := by
        rintro ⟨rfl, hval⟩
        exact hi₀ hval.symm
      simp [eSingle, hne]
    have hx_decomp : ∀ (v : Fin (2 ^ w)) (r : Rest),
        (equivFin w).symm (simpleTabHash (eSingle.symm (v, r)) x) =
          (equivFin w).symm v +
            ∑ j ∈ Finset.univ.erase i₀, (equivFin w).symm (eSingle.symm (0, r) j (x j)) := by
      intro v r
      simp only [simpleTabHash_eq_eval, simpleTabEval, Equiv.symm_apply_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      · simp [eSingle]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : ¬(j = i₀ ∧ x j = x i₀) := fun ⟨h1, _⟩ =>
          (Finset.mem_erase.mp hj).1 h1
        simp [eSingle, hne]
    have hcard_eq : (Finset.univ.filter fun T : SimpleTabSeed c α w =>
        simpleTabHash T x = binOf (simpleTabHash T q)).card = Fintype.card Rest := by
      refine Finset.card_bij (fun T _ => (eSingle T).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := (Finset.mem_filter.mp hT₁).2
        have h2 := (Finset.mem_filter.mp hT₂).2
        apply eSingle.injective
        refine Prod.ext ?_ heq
        have h1' : simpleTabHash (eSingle.symm ((eSingle T₁).1, (eSingle T₁).2)) x =
            binOf (simpleTabHash (eSingle.symm ((eSingle T₁).1, (eSingle T₁).2)) q) := by
          simpa using h1
        have h2' : simpleTabHash (eSingle.symm ((eSingle T₂).1, (eSingle T₁).2)) x =
            binOf (simpleTabHash (eSingle.symm ((eSingle T₂).1, (eSingle T₁).2)) q) := by
          simpa [heq] using h2
        rw [hq_indep (eSingle T₂).1 (eSingle T₁).1] at h2'
        have heqx := h1'.trans h2'.symm
        have hsym := congrArg (equivFin w).symm heqx
        rw [hx_decomp, hx_decomp] at hsym
        exact (equivFin w).symm.injective (add_right_cancel hsym)
      · intro r _
        let target := binOf (simpleTabHash (eSingle.symm (0, r)) q)
        let other := ∑ j ∈ Finset.univ.erase i₀, (equivFin w).symm (eSingle.symm (0, r) j (x j))
        let v := equivFin w ((equivFin w).symm target + other)
        refine ⟨eSingle.symm (v, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [hq_indep v 0 r]
        apply (equivFin w).symm.injective
        rw [hx_decomp v r]
        dsimp only [v, target, other]
        rw [Equiv.symm_apply_apply, bitString_add_add_right]
    rw [hcard_eq, Fintype.card_congr eSingle, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hsum_load : (∑ T : SimpleTabSeed c α w, (queryLoad T S q binOf : ℝ)) =
      μ * (Fintype.card (SimpleTabSeed c α w) : ℝ) := by
    have hnat : (∑ T : SimpleTabSeed c α w, queryLoad T S q binOf) * (2 ^ w) =
        S.card * Fintype.card (SimpleTabSeed c α w) := by
      have hswap : ∑ T : SimpleTabSeed c α w, queryLoad T S q binOf =
          ∑ x ∈ S, (Finset.univ.filter fun T : SimpleTabSeed c α w =>
            simpleTabHash T x = binOf (simpleTabHash T q)).card := by
        simp only [queryLoad_eq_simpleTabLoad, simpleTabLoad_eq_card_filter, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.sum_mul, Finset.sum_congr rfl heach_x, Finset.sum_const, smul_eq_mul]
    have hreal : (∑ T : SimpleTabSeed c α w, (queryLoad T S q binOf : ℝ)) * ((2 ^ w : ℕ) : ℝ) =
        (S.card : ℝ) * (Fintype.card (SimpleTabSeed c α w) : ℝ) := by exact_mod_cast hnat
    dsimp only [μ]
    rw [div_mul_eq_mul_div, eq_div_iff hm_pos.ne']
    exact hreal
  rw [tabProb_eq_card_div]
  have hmark : ((1 + δ) * μ) *
      ((Finset.univ.filter fun T : SimpleTabSeed c α w =>
        (1 + δ) * μ < (queryLoad T S q binOf : ℝ)).card : ℝ) ≤
      ∑ T : SimpleTabSeed c α w, (queryLoad T S q binOf : ℝ) := by
    calc ((1 + δ) * μ) *
          ((Finset.univ.filter fun T : SimpleTabSeed c α w =>
            (1 + δ) * μ < (queryLoad T S q binOf : ℝ)).card : ℝ)
        = ∑ _T ∈ Finset.univ.filter (fun T : SimpleTabSeed c α w =>
            (1 + δ) * μ < (queryLoad T S q binOf : ℝ)), ((1 + δ) * μ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ T ∈ Finset.univ.filter (fun T : SimpleTabSeed c α w =>
            (1 + δ) * μ < (queryLoad T S q binOf : ℝ)), (queryLoad T S q binOf : ℝ) :=
          Finset.sum_le_sum fun T hT => le_of_lt (Finset.mem_filter.mp hT).2
      _ ≤ ∑ T : SimpleTabSeed c α w, (queryLoad T S q binOf : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun T => Nat.cast_nonneg _
  rw [hsum_load] at hmark
  rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ h1δ_pos]
  have hcancel : μ * (Fintype.card (SimpleTabSeed c α w) : ℝ) =
      μ * (Fintype.card (SimpleTabSeed c α w) : ℝ) := rfl
  nlinarith

/-! ### Part 1 Induction (`m ≥ n^{1 - 1/(2c)}`) -/

/-- Base case `c = 1` for `queryLoad`: exact Chernoff bounds with `0` error term. -/
private theorem tabProb_queryLoad_base_one {w : ℕ} {α : Type*} [Fintype α]
    {S : Finset (Fin 1 → α)} {q : Fin 1 → α} (hq : q ∉ S)
    (binOf : Fin (2 ^ w) → Fin (2 ^ w)) (hSne : 0 < S.card) {dev : ℝ} (hdev : 0 ≤ dev) :
    let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
    tabProb {T : SimpleTabSeed 1 α w | μ + dev ≤ (queryLoad T S q binOf : ℝ)} ≤
      Real.exp (-chernoffPhi μ dev) ∧
    tabProb {T : SimpleTabSeed 1 α w | (queryLoad T S q binOf : ℝ) ≤ μ - dev} ≤
      Real.exp (-dev ^ 2 / (2 * μ)) := by
  classical
  intro μ
  have hqS : ∀ x ∈ S, x 0 ≠ q 0 := by
    intro x hx h0
    apply hq
    have hxeq : x = q := funext fun j => by fin_cases j; exact h0
    exact hxeq ▸ hx
  have hload : ∀ (T' : SimpleTabSeed 0 α w) (a : α), a ≠ q 0 → ∀ b : Fin (2 ^ w),
      simpleTabLoad T' ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth) b ≤ 1 := by
    intro T' a _ b
    calc simpleTabLoad T' ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth) b
        ≤ ((S.filter fun x => x 0 = a).image (0 : Fin 1).removeNth).card :=
          Finset.card_filter_le _ _
      _ ≤ Fintype.card (Fin 0 → α) := Finset.card_le_univ _
      _ = 1 := by simp
  constructor
  · have h := tabProb_le_of_split (0 : Fin 1)
      (E := {T : SimpleTabSeed 1 α w | μ + dev ≤ (queryLoad T S q binOf : ℝ)})
      (Bad := ∅) (bound := Real.exp (-chernoffPhi μ dev)) (Real.exp_pos _).le fun T' _ => by
      have hc := (simpleTab_cond_chernoff (M := 1) le_rfl (0 : Fin 1) S q hqS binOf T'
        (hload T') hdev hSne).1
      rw [Nat.cast_one, div_one] at hc
      exact hc
    rw [tabProb_empty (c := 0)] at h
    linarith
  · have h := tabProb_le_of_split (0 : Fin 1)
      (E := {T : SimpleTabSeed 1 α w | (queryLoad T S q binOf : ℝ) ≤ μ - dev})
      (Bad := ∅) (bound := Real.exp (-dev ^ 2 / (2 * μ))) (Real.exp_pos _).le fun T' _ => by
      have hc := (simpleTab_cond_chernoff (M := 1) le_rfl (0 : Fin 1) S q hqS binOf T'
        (hload T') hdev hSne).2
      rw [Nat.cast_one, mul_one] at hc
      exact hc
    rw [tabProb_empty (c := 0)] at h
    linarith

/-- Reduction step for keys agreeing with `q` at coordinate `i`: reduces `(c + 1)` characters to
`c` characters by conditioning on `T i`. -/
private theorem tabProb_queryLoad_sameCoord {c w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (i : Fin (c + 1)) {Q : Finset (Fin (c + 1) → α)} {q : Fin (c + 1) → α}
    (hQ : ∀ x ∈ Q, x i = q i) (binOf : Fin (2 ^ w) → Fin (2 ^ w))
    {P : ℕ → Prop} {B : ℝ}
    (hIH : ∀ binOf' : Fin (2 ^ w) → Fin (2 ^ w),
      tabProb {T' : SimpleTabSeed c α w |
        P (queryLoad T' (Q.image i.removeNth) (i.removeNth q) binOf')} ≤ B) :
    tabProb {T : SimpleTabSeed (c + 1) α w | P (queryLoad T Q q binOf)} ≤ B := by
  refine tabProb_le_of_split_right i fun t => ?_
  let v := t (q i)
  let binOf' : Fin (2 ^ w) → Fin (2 ^ w) := fun u =>
    equivFin w ((equivFin w).symm
      (binOf (equivFin w ((equivFin w).symm u + (equivFin w).symm v))) + (equivFin w).symm v)
  have hload_eq : ∀ T' : SimpleTabSeed c α w,
      queryLoad ((splitTabSeed i).symm (T', t)) Q q binOf =
        queryLoad T' (Q.image i.removeNth) (i.removeNth q) binOf' := by
    intro T'
    simp_rw [queryLoad_eq_simpleTabLoad, simpleTabLoad_eq_card_filter]
    have hinj : Set.InjOn i.removeNth (Q : Set (Fin (c + 1) → α)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      exact eq_of_removeNth_eq i ((hQ x₁ hx₁).trans (hQ x₂ hx₂).symm) heq
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun hx => ?_
    have hxi : x i = q i := hQ x hx
    have hq_val : simpleTabHash ((splitTabSeed i).symm (T', t)) q =
        equivFin w
          ((equivFin w).symm (simpleTabHash T' (i.removeNth q)) + (equivFin w).symm v) := by
      apply (equivFin w).symm.injective
      rw [Equiv.symm_apply_apply, simpleTabHash_split]
    rw [hq_val]
    constructor
    · intro h
      apply (equivFin w).symm.injective
      dsimp only [binOf']
      rw [Equiv.symm_apply_apply, ← h, simpleTabHash_split, hxi, bitString_add_add_right]
    · intro h
      apply (equivFin w).symm.injective
      rw [simpleTabHash_split, hxi]
      have h' := congrArg (equivFin w).symm h
      dsimp only [binOf'] at h'
      rw [Equiv.symm_apply_apply] at h'
      rw [h', bitString_add_add_right]
  have hev : {T' : SimpleTabSeed c α w | (splitTabSeed i).symm (T', t) ∈
        {T | P (queryLoad T Q q binOf)}} =
      {T' : SimpleTabSeed c α w |
        P (queryLoad T' (Q.image i.removeNth) (i.removeNth q) binOf')} := by
    ext T'
    simp [hload_eq T']
  rw [hev]
  exact hIH binOf'

/-- Slice-conditioning step for keys avoiding `q i` at coordinate `i` when every slice has size
at most `(2 ^ w) ^ (1 - ε)` and `|R| ≤ (2 ^ w) ^ 2`. -/
private theorem tabProb_queryLoad_avoidCoord {c w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (i : Fin (c + 1)) {R : Finset (Fin (c + 1) → α)} {q : Fin (c + 1) → α}
    (hqR : ∀ x ∈ R, x i ≠ q i) (binOf : Fin (2 ^ w) → Fin (2 ^ w)) (hRne : 0 < R.card)
    {ε γ_A : ℝ} (hε : 0 < ε)
    (hslice : ∀ a : α, a ≠ q i →
      ((R.filter fun x => x i = a).card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ (1 - ε))
    (hR_le : (R.card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ 2) {dev : ℝ} (hdev : 0 ≤ dev) :
    let r := Nat.ceil ((γ_A + 3) / ε)
    let M := max 1 (r ^ c)
    let μ : ℝ := (R.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
    tabProb {T : SimpleTabSeed (c + 1) α w | μ + dev ≤ (queryLoad T R q binOf : ℝ)} ≤
      Real.exp (-chernoffPhi μ dev / (M : ℝ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ_A) ∧
    tabProb {T : SimpleTabSeed (c + 1) α w | (queryLoad T R q binOf : ℝ) ≤ μ - dev} ≤
      Real.exp (-dev ^ 2 / (2 * (M : ℝ) * μ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ_A) := by
  classical
  intro r M μ
  have hM : 1 ≤ M := le_max_left _ _
  let Bad : Set (SimpleTabSeed c α w) :=
    ⋃ a ∈ R.image (· i), {T' | ∃ b : Fin (2 ^ w),
      r ^ c < simpleTabLoad T' ((R.filter fun x => x i = a).image i.removeNth) b}
  have hBad : tabProb Bad ≤ ((2 ^ w : ℕ) : ℝ) ^ (-γ_A) := by
    have hunion := tabProb_biUnion_le (R.image (· i)) fun a =>
      {T' : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w),
        r ^ c < simpleTabLoad T' ((R.filter fun x => x i = a).image i.removeNth) b}
    have heach : ∀ a ∈ R.image (· i),
        tabProb {T' : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w),
          r ^ c < simpleTabLoad T' ((R.filter fun x => x i = a).image i.removeNth) b} ≤
        ((2 ^ w : ℕ) : ℝ) ^ (-(γ_A + 2)) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hxR, rfl⟩
      have hcard : (((R.filter fun y => y i = x i).image i.removeNth).card : ℝ) ≤
          ((2 ^ w : ℕ) : ℝ) ^ (1 - ε) := by
        have hle : ((R.filter fun y => y i = x i).image i.removeNth).card ≤
            (R.filter fun y => y i = x i).card := Finset.card_image_le
        exact le_trans (by exact_mod_cast hle) (hslice (x i) (hqR x hxR))
      have hsmall := simpleTab_smallSet_maxLoad (c := c) (w := w) (α := α)
        (γ := γ_A + 2) hε hcard
      have hr_eq : Nat.ceil ((γ_A + 2 + 1) / ε) = r := by
        dsimp only [r]; congr 2; ring
      simpa [hr_eq] using hsmall
    have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
    have himg_le : ((R.image (· i)).card : ℝ) ≤ (R.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    calc tabProb Bad
        ≤ ∑ a ∈ R.image (· i), tabProb {T' : SimpleTabSeed c α w | ∃ b : Fin (2 ^ w),
            r ^ c < simpleTabLoad T' ((R.filter fun x => x i = a).image i.removeNth) b} := hunion
      _ ≤ ∑ _a ∈ R.image (· i), ((2 ^ w : ℕ) : ℝ) ^ (-(γ_A + 2)) := Finset.sum_le_sum heach
      _ = ((R.image (· i)).card : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-(γ_A + 2)) := by simp
      _ ≤ ((2 ^ w : ℕ) : ℝ) ^ 2 * ((2 ^ w : ℕ) : ℝ) ^ (-(γ_A + 2)) :=
          mul_le_mul_of_nonneg_right (himg_le.trans hR_le) (by positivity)
      _ = ((2 ^ w : ℕ) : ℝ) ^ (-γ_A) := by
          rw [← Real.rpow_natCast ((2 ^ w : ℕ) : ℝ) 2, ← Real.rpow_add hm_pos]
          congr 1; push_cast; ring
  have hload_of_not_bad : ∀ T' : SimpleTabSeed c α w, T' ∉ Bad →
      ∀ a : α, a ≠ q i → ∀ b : Fin (2 ^ w),
        simpleTabLoad T' ((R.filter fun x => x i = a).image i.removeNth) b ≤ M := by
    intro T' hT' a _ b
    by_cases ha : a ∈ R.image (· i)
    · have hnot : ¬(∃ b' : Fin (2 ^ w),
          r ^ c < simpleTabLoad T' ((R.filter fun x => x i = a).image i.removeNth) b') :=
        fun h => hT' (Set.mem_iUnion₂.mpr ⟨a, ha, h⟩)
      push Not at hnot
      exact (hnot b).trans (le_max_right _ _)
    · have hempty : R.filter (fun x => x i = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx heq
        exact ha (Finset.mem_image.mpr ⟨x, hx, heq⟩)
      simp [hempty]
  constructor
  · have h := tabProb_le_of_split i
      (E := {T : SimpleTabSeed (c + 1) α w | μ + dev ≤ (queryLoad T R q binOf : ℝ)})
      (Bad := Bad) (bound := Real.exp (-chernoffPhi μ dev / (M : ℝ)))
      (Real.exp_pos _).le fun T' hT' =>
      (simpleTab_cond_chernoff hM i R q hqR binOf T' (hload_of_not_bad T' hT') hdev hRne).1
    linarith
  · have h := tabProb_le_of_split i
      (E := {T : SimpleTabSeed (c + 1) α w | (queryLoad T R q binOf : ℝ) ≤ μ - dev})
      (Bad := Bad) (bound := Real.exp (-dev ^ 2 / (2 * (M : ℝ) * μ)))
      (Real.exp_pos _).le fun T' hT' =>
      (simpleTab_cond_chernoff hM i R q hqR binOf T' (hload_of_not_bad T' hT') hdev hRne).2
    linarith

/-- Heavy/light decomposition of a key set `S ⊆ Fin c' → α` (`c' ≥ 2`) relative to a query key `q`:
partitions `S` into `2 * (c' + 1)` disjoint subsets `Qp p` (agreeing with `q` at `coordOf p`)
and `Rp p` (differing from `q` at `coordOf p`) such that every character slice of `Qp p` or `Rp p`
at `coordOf p` has size at most `(2 ^ w) ^ (1 - ε)` where `ε = 1 / (8 c')`. -/
private theorem heavy_light_decomp {c' w : ℕ} (hc' : 2 ≤ c') (hw : 0 < w)
    {α : Type*} [DecidableEq α]
    (S : Finset (Fin c' → α)) (q : Fin c' → α) (binOf : Fin (2 ^ w) → Fin (2 ^ w))
    (hm_cond : (S.card : ℝ) ^ (1 - 1 / (2 * (c' : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ)) :
    let ε : ℝ := 1 / (8 * (c' : ℝ))
    let D : ℝ := ((2 ^ w : ℕ) : ℝ) ^ (1 - ε)
    ∃ (coordOf : Fin (c' + 1) → Fin c') (Qp Rp : Fin (c' + 1) → Finset (Fin c' → α)),
      (∀ p, Qp p ⊆ S ∧ Rp p ⊆ S) ∧
      (∀ p, ∀ x ∈ Qp p, x (coordOf p) = q (coordOf p)) ∧
      (∀ p, ∀ x ∈ Rp p, x (coordOf p) ≠ q (coordOf p)) ∧
      (∀ p, ((Qp p).card : ℝ) ≤ D) ∧
      (∀ p a, (((Rp p).filter fun x => x (coordOf p) = a).card : ℝ) ≤ D) ∧
      (S.card = ∑ p : Fin (c' + 1), ((Qp p).card + (Rp p).card)) ∧
      (∀ T : SimpleTabSeed c' α w,
        queryLoad T S q binOf =
          ∑ p : Fin (c' + 1), (queryLoad T (Qp p) q binOf + queryLoad T (Rp p) q binOf)) := by
  classical
  intro ε D
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hm_ge_two : (2 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ w := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    exact_mod_cast this
  have hm_ge_one : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by linarith
  have hc'_ge2 : (2 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hm_pos _
  have hS_pow : (S.card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) := by
    have hinv : (1 - 1 / (2 * (c' : ℝ))) * ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) = 1 := by
      have h1 : (2 * (c' : ℝ)) ≠ 0 := by linarith
      have h2 : (2 * (c' : ℝ) - 1) ≠ 0 := by linarith
      field_simp
    have hexp_pos2 : 0 ≤ (2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    calc (S.card : ℝ)
        = ((S.card : ℝ) ^ (1 - 1 / (2 * (c' : ℝ)))) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), hinv, Real.rpow_one]
      _ ≤ ((2 ^ w : ℕ) : ℝ) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) :=
          Real.rpow_le_rpow (by positivity) hm_cond hexp_pos2
  let isHeavy (i : Fin c') (a : α) : Prop := D < ((S.filter fun x => x i = a).card : ℝ)
  let pieceIdx (x : Fin c' → α) : Fin (c' + 1) :=
    if h : ∃ i : Fin c', ¬isHeavy i (x i) then (Classical.choose h).succ else 0
  let piece (p : Fin (c' + 1)) : Finset (Fin c' → α) := S.filter fun x => pieceIdx x = p
  let coordOf (p : Fin (c' + 1)) : Fin c' := Fin.cases ⟨0, by omega⟩ (fun i => i) p
  let Qp (p : Fin (c' + 1)) : Finset (Fin c' → α) :=
    (piece p).filter fun x => x (coordOf p) = q (coordOf p)
  let Rp (p : Fin (c' + 1)) : Finset (Fin c' → α) :=
    (piece p).filter fun x => x (coordOf p) ≠ q (coordOf p)
  have hpiece0_le : ((piece 0).card : ℝ) ≤ D := by
    let H (i : Fin c') : Finset α := (S.image (· i)).filter fun a => isHeavy i a
    have hH_le : ∀ i : Fin c', ((H i).card : ℝ) * D ≤ (S.card : ℝ) := by
      intro i
      calc ((H i).card : ℝ) * D
          = ∑ _a ∈ H i, D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ H i, ((S.filter fun x => x i = a).card : ℝ) :=
            Finset.sum_le_sum fun a ha => le_of_lt (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a ∈ S.image (· i), ((S.filter fun x => x i = a).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Nat.cast_nonneg _
        _ = (S.card : ℝ) := by
            norm_cast
            have hpart : S = (S.image (· i)).biUnion fun a : α => S.filter fun x => x i = a := by
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun hx => ⟨x i, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
            conv_rhs => rw [hpart]
            rw [Finset.card_biUnion]
            intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hsub0 : piece 0 ⊆ Fintype.piFinset H := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, ?_⟩
      have hp0 := (Finset.mem_filter.mp hx).2
      by_contra hnh
      have hex : ∃ j : Fin c', ¬isHeavy j (x j) := ⟨i, hnh⟩
      have : pieceIdx x = (Classical.choose hex).succ := by simp [pieceIdx, hex]
      rw [this] at hp0
      exact Fin.succ_ne_zero _ hp0
    have hcard0 : ((piece 0).card : ℝ) ≤ ((S.card : ℝ) / D) ^ c' := by
      have hle_prod : (piece 0).card ≤ ∏ i : Fin c', (H i).card :=
        (Finset.card_le_card hsub0).trans_eq (Fintype.card_piFinset _)
      have hle_r : ((piece 0).card : ℝ) ≤ ∏ i : Fin c', ((H i).card : ℝ) := by
        exact_mod_cast hle_prod
      calc ((piece 0).card : ℝ)
          ≤ ∏ i : Fin c', ((H i).card : ℝ) := hle_r
        _ ≤ ∏ _i : Fin c', ((S.card : ℝ) / D) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
              (le_div_iff₀ hD_pos).mpr (hH_le i)
        _ = ((S.card : ℝ) / D) ^ c' := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hratio : (S.card : ℝ) / D ≤
        ((2 ^ w : ℕ) : ℝ) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) - (1 - ε)) := by
      rw [div_le_iff₀ hD_pos]
      dsimp only [D]
      rw [← Real.rpow_add hm_pos]
      have hcancel : (2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) - (1 - ε) + (1 - ε) =
          (2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) := by ring
      rw [hcancel]
      exact hS_pow
    have hexp_bound : ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) - (1 - ε)) * (c' : ℝ) ≤ 1 - ε := by
      have h2 : (c' : ℝ) / (2 * (c' : ℝ) - 1) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; linarith
      have h3 : ε * (c' : ℝ) = 1 / 8 := by
        dsimp only [ε]
        rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) (by norm_num)]
        ring
      have h4 : ε ≤ 1 / 16 := by
        dsimp only [ε]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have halg : ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) - (1 - ε)) * (c' : ℝ) =
          (c' : ℝ) / (2 * (c' : ℝ) - 1) + ε * (c' : ℝ) := by
        have : (2 * (c' : ℝ) - 1) ≠ 0 := by linarith
        field_simp; ring
      linarith
    calc ((piece 0).card : ℝ)
        ≤ ((S.card : ℝ) / D) ^ c' := hcard0
      _ ≤ (((2 ^ w : ℕ) : ℝ) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) - (1 - ε))) ^ c' :=
          pow_le_pow_left₀ (by positivity) hratio _
      _ = ((2 ^ w : ℕ) : ℝ) ^ (((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) - (1 - ε)) * (c' : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      _ ≤ D := Real.rpow_le_rpow_of_exponent_le hm_ge_one hexp_bound
  have hpiece_slice : ∀ (p : Fin (c' + 1)) (a : α),
      (((piece p).filter fun x => x (coordOf p) = a).card : ℝ) ≤ D := by
    intro p a
    refine Fin.cases ?_ ?_ p
    · calc (((piece 0).filter fun x => x (coordOf 0) = a).card : ℝ)
          ≤ ((piece 0).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ D := hpiece0_le
    · intro i
      by_cases hne : ((piece i.succ).filter fun x => x (coordOf i.succ) = a).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx_piece := (Finset.mem_filter.mp hx₀).1
        have hx_a : x₀ i = a := by simpa [coordOf] using (Finset.mem_filter.mp hx₀).2
        have hp_eq := (Finset.mem_filter.mp hx_piece).2
        have hnot_heavy : ¬isHeavy i a := by
          by_cases hex : ∃ j : Fin c', ¬isHeavy j (x₀ j)
          · have hfind : pieceIdx x₀ = (Classical.choose hex).succ := by simp [pieceIdx, hex]
            rw [hfind] at hp_eq
            have hi_eq : Classical.choose hex = i := Fin.succ_injective _ hp_eq
            have hspec := Classical.choose_spec hex
            rw [hi_eq, hx_a] at hspec
            exact hspec
          · have h0 : pieceIdx x₀ = 0 := by simp [pieceIdx, hex]
            rw [h0] at hp_eq
            exact (Fin.succ_ne_zero i hp_eq.symm).elim
        have hle_D : ((S.filter fun x => x i = a).card : ℝ) ≤ D := not_lt.mp hnot_heavy
        have hsub : (piece i.succ).filter (fun x => x (coordOf i.succ) = a) ⊆
            S.filter (fun x => x i = a) := by
          intro x hx
          refine Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, ?_⟩
          simpa [coordOf] using (Finset.mem_filter.mp hx).2
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hle_D
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [hD_pos.le]
  refine ⟨coordOf, Qp, Rp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)⟩
  · intro p x hx; exact (Finset.mem_filter.mp hx).2
  · intro p x hx; exact (Finset.mem_filter.mp hx).2
  · intro p; exact hpiece_slice p (q (coordOf p))
  · intro p a
    exact le_trans (by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _))) (hpiece_slice p a)
  · have hS_part : S = Finset.univ.biUnion piece := by ext x; simp [piece]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (c' + 1))) piece := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    conv_lhs => rw [hS_part]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Finset.card_filter_add_card_filter_not (s := piece p)
      (p := fun x => x (coordOf p) = q (coordOf p))).symm
  · intro T
    have hS_part : S.filter (fun x => simpleTabHash T x = binOf (simpleTabHash T q)) =
        Finset.univ.biUnion fun p =>
          (piece p).filter (fun x => simpleTabHash T x = binOf (simpleTabHash T q)) := by
      ext x; simp [piece]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (c' + 1)))
        (fun p => (piece p).filter (fun x => simpleTabHash T x = binOf (simpleTabHash T q))) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2)
    simp_rw [queryLoad_eq_simpleTabLoad, simpleTabLoad_eq_card_filter]
    rw [hS_part, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsplit := (Finset.card_filter_add_card_filter_not
      (s := (piece p).filter (fun x => simpleTabHash T x = binOf (simpleTabHash T q)))
      (p := fun x => x (coordOf p) = q (coordOf p))).symm
    convert hsplit using 3
    · ext x; simp [Qp]; tauto
    · ext x; simp [Rp]; tauto

/-- Core inductive theorem for Part 1 of Pătraşcu–Thorup (`thm:tab-chernoff`):
for every `c ≥ 1` and `γ > 0`, there exist constants `C_err ≥ 1` and `K > 0` (independent of
`w, α, S, q, binOf, dev`) such that whenever `|S|^{1 - 1/(2c)} ≤ 2^w`, both the sharp upper tail
(`chernoffPhi`) and Gaussian lower tail hold up to additive error `(2^w)^(-γ)`. -/
private theorem simpleTab_queryLoad_tail_ind (c : ℕ) (hc : 1 ≤ c) :
    ∀ γ : ℝ, 0 < γ →
    ∃ (C_err K : ℝ), 1 ≤ C_err ∧ 0 < K ∧
      ∀ {w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (S : Finset (Fin c → α)) (q : Fin c → α) (_hq : q ∉ S)
        (binOf : Fin (2 ^ w) → Fin (2 ^ w)),
        (S.card : ℝ) ^ (1 - 1 / (2 * (c : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) →
        0 < S.card →
        ∀ {dev : ℝ}, 0 ≤ dev →
        let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
        tabProb {T : SimpleTabSeed c α w | μ + dev ≤ (queryLoad T S q binOf : ℝ)} ≤
          C_err * Real.exp (-K * chernoffPhi μ dev) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) ∧
        tabProb {T : SimpleTabSeed c α w | (queryLoad T S q binOf : ℝ) ≤ μ - dev} ≤
          C_err * Real.exp (-K * dev ^ 2 / (2 * μ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
  induction c with
  | zero => omega
  | succ c_prev ih =>
    cases c_prev with
    | zero =>
      intro γ _
      refine ⟨1, 1, le_rfl, zero_lt_one, ?_⟩
      intro w α _ _ S q hq binOf _ hSne dev hdev μ
      have hbase := tabProb_queryLoad_base_one hq binOf hSne hdev
      have hm_nonneg : (0 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by positivity
      constructor
      · dsimp only [μ]
        have h1 := hbase.1
        rw [one_mul, neg_one_mul]
        exact h1.trans (le_add_of_nonneg_right hm_nonneg)
      · dsimp only [μ]
        have h2 := hbase.2
        rw [one_mul, neg_one_mul]
        exact h2.trans (le_add_of_nonneg_right hm_nonneg)
    | succ k =>
      -- `c' = k + 2 ≥ 2`, `c_ih = k + 1 ≥ 1`
      let c_ih : ℕ := k + 1
      let c' : ℕ := k + 2
      intro γ hγ
      let L : ℕ := 2 * (c' + 1)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      have hL_ge_one : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      let γ' : ℝ := γ + (Nat.clog 2 L : ℝ)
      have hγ'_pos : 0 < γ' := by positivity
      obtain ⟨C_ih, K_ih, hC_ih, hK_ih, hIH⟩ := ih (by omega : 1 ≤ c_ih) γ' hγ'_pos
      let ε : ℝ := 1 / (8 * (c' : ℝ))
      have hε_pos : 0 < ε := by positivity
      let r : ℕ := Nat.ceil ((γ' + 3) / ε)
      let M : ℕ := max 1 (r ^ c_ih)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
      let C_err : ℝ := (L : ℝ) * C_ih
      let K : ℝ := min (K_ih / (L : ℝ) ^ 2) (1 / ((M : ℝ) * (L : ℝ) ^ 2))
      have hC_ge : 1 ≤ C_err := by
        dsimp only [C_err]; nlinarith
      have hK_pos : 0 < K := lt_min (by positivity) (by positivity)
      refine ⟨C_err, K, hC_ge, hK_pos, ?_⟩
      intro w α _ _ S q hq binOf hm_cond hSne dev hdev μ
      have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
      have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.mpr hSne) hm_pos
      -- Handle `w = 0` (`m = 1`) trivially since `1^(-γ) = 1 ≥ tabProb`
      rcases Nat.eq_zero_or_pos w with rfl | hw_pos
      · have h1 : ((2 ^ 0 : ℕ) : ℝ) ^ (-γ) = 1 := by simp
        constructor
        · calc tabProb _ ≤ 1 := tabProb_le_one _
            _ ≤ C_err * Real.exp (-K * chernoffPhi μ dev) + ((2 ^ 0 : ℕ) : ℝ) ^ (-γ) := by
              rw [h1]
              linarith [mul_pos (by linarith : (0 : ℝ) < C_err)
                (Real.exp_pos (-K * chernoffPhi μ dev))]
        · calc tabProb _ ≤ 1 := tabProb_le_one _
            _ ≤ C_err * Real.exp (-K * dev ^ 2 / (2 * μ)) + ((2 ^ 0 : ℕ) : ℝ) ^ (-γ) := by
              rw [h1]
              linarith [mul_pos (by linarith : (0 : ℝ) < C_err)
                (Real.exp_pos (-K * dev ^ 2 / (2 * μ)))]
      -- Handle `dev = 0` trivially since `C_err * exp 0 ≥ 1 ≥ tabProb`
      rcases eq_or_lt_of_le hdev with rfl | hdev_pos
      · constructor
        · have hphi0 : chernoffPhi μ 0 = 0 := chernoffPhi_zero μ
          calc tabProb _ ≤ 1 := tabProb_le_one _
            _ ≤ C_err * Real.exp (-K * chernoffPhi μ 0) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
              rw [hphi0, mul_zero, Real.exp_zero,
                mul_one]; linarith [Real.rpow_pos_of_pos hm_pos (-γ)]
        · calc tabProb _ ≤ 1 := tabProb_le_one _
            _ ≤ C_err * Real.exp (-K * 0 ^ 2 / (2 * μ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
              simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero, mul_one]
              linarith [Real.rpow_pos_of_pos hm_pos (-γ)]
      -- Now `w ≥ 1` (`m ≥ 2`) and `dev > 0`.
      have hm_ge_two : (2 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
        have : 2 ≤ 2 ^ w := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw_pos
        exact_mod_cast this
      have hm_ge_one : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by linarith
      have hL_err : (L : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-γ') ≤ ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
        have hclog : (L : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ (Nat.clog 2 L : ℝ) := by
          have h1 : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by norm_num) L
          have h2 : (2 : ℝ) ^ (Nat.clog 2 L : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ (Nat.clog 2 L : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hm_ge_two (Nat.cast_nonneg _)
          calc (L : ℝ) ≤ ((2 ^ Nat.clog 2 L : ℕ) : ℝ) := by exact_mod_cast h1
            _ = (2 : ℝ) ^ (Nat.clog 2 L : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]; norm_num
            _ ≤ ((2 ^ w : ℕ) : ℝ) ^ (Nat.clog 2 L : ℝ) := h2
        calc (L : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-γ')
            ≤ ((2 ^ w : ℕ) : ℝ) ^ (Nat.clog 2 L : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-γ') :=
              mul_le_mul_of_nonneg_right hclog (by positivity)
          _ = ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
              rw [← Real.rpow_add hm_pos]; congr 1; dsimp only [γ']; ring
      -- Upper bound `|S| ≤ m^(2c'/(2c'-1)) ≤ m^2`
      have hS_pow : (S.card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) := by
        have hc'_ge2 : (2 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast (by omega : 2 ≤ c')
        have hexp_pos : 0 < 1 - 1 / (2 * (c' : ℝ)) := by
          have : 1 / (2 * (c' : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
          linarith
        have hinv : (1 - 1 / (2 * (c' : ℝ))) * ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) = 1 := by
          have h1 : (2 * (c' : ℝ)) ≠ 0 := by linarith
          have h2 : (2 * (c' : ℝ) - 1) ≠ 0 := by linarith
          field_simp
        have hexp_pos2 : 0 ≤ (2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) :=
          div_nonneg (by linarith) (by linarith)
        calc (S.card : ℝ)
            = ((S.card : ℝ) ^ (1 - 1 / (2 * (c' : ℝ)))) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) -
              1)) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), hinv, Real.rpow_one]
          _ ≤ ((2 ^ w : ℕ) : ℝ) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) :=
              Real.rpow_le_rpow (by positivity) hm_cond hexp_pos2
      have hS_le_m2 : (S.card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ 2 := by
        have hc'_ge2 : (2 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast (by omega : 2 ≤ c')
        have hexp_le : (2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1) ≤ (2 : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; linarith
        calc (S.card : ℝ)
            ≤ ((2 ^ w : ℕ) : ℝ) ^ ((2 * (c' : ℝ)) / (2 * (c' : ℝ) - 1)) := hS_pow
          _ ≤ ((2 ^ w : ℕ) : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge_one hexp_le
          _ = ((2 ^ w : ℕ) : ℝ) ^ 2 := by rw [← Real.rpow_natCast]; norm_num
      -- Heavy/light partition of `S` into `2(c' + 1)` disjoint subsets `Qp p`, `Rp p`
      let D : ℝ := ((2 ^ w : ℕ) : ℝ) ^ (1 - ε)
      obtain ⟨coordOf, Qp, Rp, hsub_QR, hQp_eq, hRp_ne, hQp_card_le, hRp_slice_le,
        hcard_sum, hload_sum⟩ :=
        heavy_light_decomp (by omega : 2 ≤ c') hw_pos S q binOf hm_cond
      -- Rate comparison helpers for any nonempty subset `P ⊆ S`
      have hrate_upper : ∀ {P : Finset (Fin c' → α)}, P ⊆ S → 0 < P.card →
          let μP : ℝ := (P.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
          chernoffPhi μ dev / (L : ℝ) ^ 2 ≤ chernoffPhi μP (dev / (L : ℝ)) := by
        intro P hPS hPne μP
        have hμP_pos : 0 < μP := div_pos (Nat.cast_pos.mpr hPne) hm_pos
        have hμP_le : μP ≤ μ := div_le_div_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card hPS) hm_pos.le
        exact (chernoffPhi_div_ge hμ_pos hdev hL_ge_one).trans
          (chernoffPhi_anti_left hμP_pos hμP_le (div_nonneg hdev hL_pos.le))
      have hrate_lower : ∀ {P : Finset (Fin c' → α)}, P ⊆ S → 0 < P.card →
          let μP : ℝ := (P.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
          dev ^ 2 / (2 * (L : ℝ) ^ 2 * μ) ≤ (dev / (L : ℝ)) ^ 2 / (2 * μP) := by
        intro P hPS hPne μP
        have hμP_pos : 0 < μP := div_pos (Nat.cast_pos.mpr hPne) hm_pos
        have hμP_le : μP ≤ μ := div_le_div_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card hPS) hm_pos.le
        rw [div_pow, div_div]
        exact div_le_div_of_nonneg_left (sq_nonneg dev) (by positivity) (by nlinarith)
      -- Per-piece upper & lower tail bounds for `Qp p` and `Rp p`
      have hQp_bound : ∀ p : Fin (c' + 1),
          let μQ : ℝ := ((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ)
          tabProb {T : SimpleTabSeed c' α w |
            μQ + dev / (L : ℝ) ≤ (queryLoad T (Qp p) q binOf : ℝ)} ≤
            C_ih * Real.exp (-K * chernoffPhi μ dev) + ((2 ^ w : ℕ) : ℝ) ^ (-γ') ∧
          tabProb {T : SimpleTabSeed c' α w |
            (queryLoad T (Qp p) q binOf : ℝ) ≤ μQ - dev / (L : ℝ)} ≤
            C_ih * Real.exp (-K * dev ^ 2 / (2 * μ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ') := by
        intro p μQ
        rcases Nat.eq_zero_or_pos (Qp p).card with h0 | hpos
        · have hempty : Qp p = ∅ := Finset.card_eq_zero.mp h0
          have hμ0 : μQ = 0 := by simp [μQ, h0]
          have hU : {T : SimpleTabSeed c' α w |
              μQ + dev / (L : ℝ) ≤ (queryLoad T (Qp p) q binOf : ℝ)} = ∅ := by
            ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
              hempty, queryLoad_empty, Nat.cast_zero, hμ0, zero_add]
            exact div_pos hdev_pos hL_pos
          have hLo : {T : SimpleTabSeed c' α w |
              (queryLoad T (Qp p) q binOf : ℝ) ≤ μQ - dev / (L : ℝ)} = ∅ := by
            ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
              hempty, queryLoad_empty, Nat.cast_zero, hμ0, zero_sub]
            exact neg_lt_zero.mpr (div_pos hdev_pos hL_pos)
          rw [hU, hLo, tabProb_empty]
          exact ⟨by positivity, by positivity⟩
        · have hQsub : Qp p ⊆ S := (hsub_QR p).1
          have hqQ : q ∉ Qp p := fun h => hq (hQsub h)
          have hQcoord : ∀ x ∈ Qp p, x (coordOf p) = q (coordOf p) := hQp_eq p
          have hQcard_le : ((Qp p).card : ℝ) ≤ D := hQp_card_le p
          have hinj : Set.InjOn (coordOf p).removeNth (Qp p : Set (Fin c' → α)) := by
            intro x₁ hx₁ x₂ hx₂ heq
            exact eq_of_removeNth_eq (coordOf p) ((hQcoord x₁ hx₁).trans (hQcoord x₂ hx₂).symm) heq
          let Q' := (Qp p).image (coordOf p).removeNth
          let q' := (coordOf p).removeNth q
          have hQ'_card : Q'.card = (Qp p).card := Finset.card_image_of_injOn hinj
          have hq'_not : q' ∉ Q' := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
            exact hqQ (eq_of_removeNth_eq (coordOf p) (hQcoord x hx) heq ▸ hx)
          have hQ'_cond : (Q'.card : ℝ) ^ (1 - 1 / (2 * (c_ih : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) := by
            have hle1 : 1 - 1 / (2 * (c_ih : ℝ)) ≤ 1 := by
              have : 0 ≤ 1 / (2 * (c_ih : ℝ)) := by positivity
              linarith
            have hle_m : (Q'.card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
              rw [hQ'_card]
              exact hQcard_le.trans
                ((Real.rpow_le_rpow_of_exponent_le hm_ge_one (by linarith)).trans_eq
                  (Real.rpow_one _))
            have hQ'_ge1 : (1 : ℝ) ≤ (Q'.card : ℝ) := by
              rw [hQ'_card]; exact_mod_cast hpos
            calc (Q'.card : ℝ) ^ (1 - 1 / (2 * (c_ih : ℝ)))
                ≤ (Q'.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ'_ge1 hle1
              _ = (Q'.card : ℝ) := Real.rpow_one _
              _ ≤ ((2 ^ w : ℕ) : ℝ) := hle_m
          have hQ'_pos : 0 < Q'.card := hQ'_card ▸ hpos
          have hK_le : K ≤ K_ih / (L : ℝ) ^ 2 := min_le_left _ _
          constructor
          · refine (tabProb_queryLoad_sameCoord (coordOf p) hQcoord binOf
              (P := fun v : ℕ => μQ + dev / (L : ℝ) ≤ (v : ℝ))
              fun binOf' => by
                have h := (hIH Q' q' hq'_not binOf' hQ'_cond hQ'_pos
                  (div_nonneg hdev hL_pos.le)).1
                rwa [hQ'_card] at h).trans ?_
            rw [add_le_add_iff_right]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
            have hr := hrate_upper hQsub hpos
            have hphi_nn := chernoffPhi_nonneg hμ_pos hdev
            have h1 : K * chernoffPhi μ dev ≤ K_ih * (chernoffPhi μ dev / (L : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_right hK_le hphi_nn
              linarith [show (K_ih / (L : ℝ) ^ 2) * chernoffPhi μ dev =
                K_ih * (chernoffPhi μ dev / (L : ℝ) ^ 2) by ring]
            have h2 : K_ih * (chernoffPhi μ dev / (L : ℝ) ^ 2) ≤
                K_ih * chernoffPhi μQ (dev / (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hr hK_ih.le
            linarith
          · refine (tabProb_queryLoad_sameCoord (coordOf p) hQcoord binOf
              (P := fun v : ℕ => (v : ℝ) ≤ μQ - dev / (L : ℝ))
              fun binOf' => by
                have h := (hIH Q' q' hq'_not binOf' hQ'_cond hQ'_pos
                  (div_nonneg hdev hL_pos.le)).2
                rwa [hQ'_card] at h).trans ?_
            rw [add_le_add_iff_right]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
            have hr := hrate_lower hQsub hpos
            have h1 : K * dev ^ 2 / (2 * μ) ≤ K_ih * (dev ^ 2 / (2 * (L : ℝ) ^ 2 * μ)) := by
              have hnn : 0 ≤ dev ^ 2 / (2 * μ) := by positivity
              have := mul_le_mul_of_nonneg_right hK_le hnn
              have halg1 : K * (dev ^ 2 / (2 * μ)) = K * dev ^ 2 / (2 * μ) := by ring
              have halg2 : (K_ih / (L : ℝ) ^ 2) * (dev ^ 2 / (2 * μ)) =
                  K_ih * (dev ^ 2 / (2 * (L : ℝ) ^ 2 * μ)) := by ring
              linarith
            have h2 : K_ih * (dev ^ 2 / (2 * (L : ℝ) ^ 2 * μ)) ≤
                K_ih * ((dev / (L : ℝ)) ^ 2 / (2 * μQ)) :=
              mul_le_mul_of_nonneg_left hr hK_ih.le
            have halg3 : -K_ih * (dev / (L : ℝ)) ^ 2 / (2 * μQ) =
                -(K_ih * ((dev / (L : ℝ)) ^ 2 / (2 * μQ))) := by ring
            have halg4 : -K * dev ^ 2 / (2 * μ) = -(K * dev ^ 2 / (2 * μ)) := by ring
            dsimp only [μQ] at h2 halg3
            linarith
      have hRp_bound : ∀ p : Fin (c' + 1),
          let μR : ℝ := ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ)
          tabProb {T : SimpleTabSeed c' α w |
            μR + dev / (L : ℝ) ≤ (queryLoad T (Rp p) q binOf : ℝ)} ≤
            C_ih * Real.exp (-K * chernoffPhi μ dev) + ((2 ^ w : ℕ) : ℝ) ^ (-γ') ∧
          tabProb {T : SimpleTabSeed c' α w |
            (queryLoad T (Rp p) q binOf : ℝ) ≤ μR - dev / (L : ℝ)} ≤
            C_ih * Real.exp (-K * dev ^ 2 / (2 * μ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ') := by
        intro p μR
        rcases Nat.eq_zero_or_pos (Rp p).card with h0 | hpos
        · have hempty : Rp p = ∅ := Finset.card_eq_zero.mp h0
          have hμ0 : μR = 0 := by simp [μR, h0]
          have hU : {T : SimpleTabSeed c' α w |
              μR + dev / (L : ℝ) ≤ (queryLoad T (Rp p) q binOf : ℝ)} = ∅ := by
            ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
              hempty, queryLoad_empty, Nat.cast_zero, hμ0, zero_add]
            exact div_pos hdev_pos hL_pos
          have hLo : {T : SimpleTabSeed c' α w |
              (queryLoad T (Rp p) q binOf : ℝ) ≤ μR - dev / (L : ℝ)} = ∅ := by
            ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
              hempty, queryLoad_empty, Nat.cast_zero, hμ0, zero_sub]
            exact neg_lt_zero.mpr (div_pos hdev_pos hL_pos)
          rw [hU, hLo, tabProb_empty]
          exact ⟨by positivity, by positivity⟩
        · have hRsub : Rp p ⊆ S := (hsub_QR p).2
          have hqR : ∀ x ∈ Rp p, x (coordOf p) ≠ q (coordOf p) := hRp_ne p
          have hsliceR : ∀ a : α, a ≠ q (coordOf p) →
              (((Rp p).filter fun x => x (coordOf p) = a).card : ℝ) ≤ D := fun a _ =>
            hRp_slice_le p a
          have hR_le : ((Rp p).card : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ 2 :=
            le_trans (by exact_mod_cast Finset.card_le_card hRsub) hS_le_m2
          have havoid := tabProb_queryLoad_avoidCoord (coordOf p) hqR binOf hpos
            hε_pos (γ_A := γ') hsliceR hR_le (div_nonneg hdev hL_pos.le)
          have hK_le : K ≤ 1 / ((M : ℝ) * (L : ℝ) ^ 2) := min_le_right _ _
          constructor
          · refine havoid.1.trans ?_
            rw [add_le_add_iff_right]
            have hr := hrate_upper hRsub hpos
            have hexp : Real.exp (-chernoffPhi μR (dev / (L : ℝ)) / (M : ℝ)) ≤
                Real.exp (-K * chernoffPhi μ dev) := by
              refine Real.exp_le_exp.mpr ?_
              have hphi_nn := chernoffPhi_nonneg hμ_pos hdev
              have h1 : K * chernoffPhi μ dev ≤
                  (chernoffPhi μ dev / (L : ℝ) ^ 2) / (M : ℝ) := by
                have := mul_le_mul_of_nonneg_right hK_le hphi_nn
                have halg : (1 / ((M : ℝ) * (L : ℝ) ^ 2)) * chernoffPhi μ dev =
                    (chernoffPhi μ dev / (L : ℝ) ^ 2) / (M : ℝ) := by ring
                linarith
              have h2 : (chernoffPhi μ dev / (L : ℝ) ^ 2) / (M : ℝ) ≤
                  chernoffPhi μR (dev / (L : ℝ)) / (M : ℝ) :=
                div_le_div_of_nonneg_right hr hM_pos.le
              rw [neg_div]
              linarith
            calc Real.exp (-chernoffPhi μR (dev / (L : ℝ)) / (M : ℝ))
                ≤ 1 * Real.exp (-K * chernoffPhi μ dev) := by simpa using hexp
              _ ≤ C_ih * Real.exp (-K * chernoffPhi μ dev) :=
                mul_le_mul_of_nonneg_right hC_ih (Real.exp_pos _).le
          · refine havoid.2.trans ?_
            rw [add_le_add_iff_right]
            have hr := hrate_lower hRsub hpos
            have hexp : Real.exp (-(dev / (L : ℝ)) ^ 2 / (2 * (M : ℝ) * μR)) ≤
                Real.exp (-K * dev ^ 2 / (2 * μ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hnn : 0 ≤ dev ^ 2 / (2 * μ) := by positivity
              have h1 : K * dev ^ 2 / (2 * μ) ≤
                  (dev ^ 2 / (2 * (L : ℝ) ^ 2 * μ)) / (M : ℝ) := by
                have := mul_le_mul_of_nonneg_right hK_le hnn
                have halg1 : K * (dev ^ 2 / (2 * μ)) = K * dev ^ 2 / (2 * μ) := by ring
                have halg2 : (1 / ((M : ℝ) * (L : ℝ) ^ 2)) * (dev ^ 2 / (2 * μ)) =
                    (dev ^ 2 / (2 * (L : ℝ) ^ 2 * μ)) / (M : ℝ) := by ring
                linarith
              have h2 : (dev ^ 2 / (2 * (L : ℝ) ^ 2 * μ)) / (M : ℝ) ≤
                  ((dev / (L : ℝ)) ^ 2 / (2 * μR)) / (M : ℝ) :=
                div_le_div_of_nonneg_right hr hM_pos.le
              have halg3 : -(dev / (L : ℝ)) ^ 2 / (2 * (M : ℝ) * μR) =
                  -(((dev / (L : ℝ)) ^ 2 / (2 * μR)) / (M : ℝ)) := by ring
              have halg4 : -K * dev ^ 2 / (2 * μ) = -(K * dev ^ 2 / (2 * μ)) := by ring
              linarith
            calc Real.exp (-(dev / (L : ℝ)) ^ 2 / (2 * (M : ℝ) * μR))
                ≤ 1 * Real.exp (-K * dev ^ 2 / (2 * μ)) := by simpa using hexp
              _ ≤ C_ih * Real.exp (-K * dev ^ 2 / (2 * μ)) :=
                mul_le_mul_of_nonneg_right hC_ih (Real.exp_pos _).le
      -- Combine via union bound over the `c' + 1` pairs `(Qp p, Rp p)`
      have hμ_sum : μ = ∑ p : Fin (c' + 1),
          (((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ)) := by
        dsimp only [μ]
        rw [hcard_sum, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_add, add_div]
      constructor
      · have hcover : {T : SimpleTabSeed c' α w | μ + dev ≤ (queryLoad T S q binOf : ℝ)} ⊆
            ⋃ p ∈ (Finset.univ : Finset (Fin (c' + 1))),
              ({T | ((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ) ≤
                  (queryLoad T (Qp p) q binOf : ℝ)} ∪
               {T | ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ) ≤
                  (queryLoad T (Rp p) q binOf : ℝ)}) := by
          intro T hT
          by_contra hnot
          simp only [Set.mem_iUnion₂, Finset.mem_univ, Set.mem_union,
            Set.mem_ofPred_eq, not_exists, not_or, not_le] at hnot
          have hlt : (queryLoad T S q binOf : ℝ) < μ + dev := by
            rw [hload_sum T, Nat.cast_sum, hμ_sum]
            have hsum_lt : ∑ p : Fin (c' + 1),
                ((queryLoad T (Qp p) q binOf : ℝ) + (queryLoad T (Rp p) q binOf : ℝ)) <
                ∑ p : Fin (c' + 1),
                  ((((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ)) +
                   (((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ))) := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => ?_
              linarith [(hnot p trivial).1, (hnot p trivial).2]
            have hrhs : ∑ p : Fin (c' + 1),
                ((((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ)) +
                 (((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ))) =
                (∑ p : Fin (c' + 1),
                  (((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) +
                   ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ))) + dev := by
              have hre : ∀ p : Fin (c' + 1),
                  (((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ)) +
                  (((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ)) =
                  (((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) +
                   ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ)) + 2 * (dev / (L : ℝ)) := fun _ => by ring
              simp_rw [hre, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              congr 1
              have hL_eq : (L : ℝ) = 2 * ((c' + 1 : ℕ) : ℝ) := by
                dsimp only [L]; push_cast; ring
              rw [hL_eq]; field_simp
            rw [hrhs] at hsum_lt
            simpa only [Nat.cast_add] using hsum_lt
          linarith [Set.mem_ofPred_eq.mp hT]
        calc tabProb {T | μ + dev ≤ (queryLoad T S q binOf : ℝ)}
            ≤ ∑ p : Fin (c' + 1), tabProb
                ({T | ((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ) ≤
                    (queryLoad T (Qp p) q binOf : ℝ)} ∪
                 {T | ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) + dev / (L : ℝ) ≤
                    (queryLoad T (Rp p) q binOf : ℝ)}) :=
              (tabProb_mono hcover).trans (tabProb_biUnion_le Finset.univ _)
          _ ≤ ∑ p : Fin (c' + 1),
                (2 * (C_ih * Real.exp (-K * chernoffPhi μ dev) + ((2 ^ w : ℕ) : ℝ) ^ (-γ'))) :=
              Finset.sum_le_sum fun p _ =>
                (tabProb_union_le _ _).trans (by linarith [(hQp_bound p).1, (hRp_bound p).1])
          _ = C_err * Real.exp (-K * chernoffPhi μ dev) + (L : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-γ') := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hL_eq : (L : ℝ) = 2 * ((c' + 1 : ℕ) : ℝ) := by dsimp only [L]; push_cast; ring
              dsimp only [C_err]; rw [hL_eq]; ring
          _ ≤ C_err * Real.exp (-K * chernoffPhi μ dev) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by linarith
      · have hcover : {T : SimpleTabSeed c' α w | (queryLoad T S q binOf : ℝ) ≤ μ - dev} ⊆
            ⋃ p ∈ (Finset.univ : Finset (Fin (c' + 1))),
              ({T | (queryLoad T (Qp p) q binOf : ℝ) ≤
                  ((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)} ∪
               {T | (queryLoad T (Rp p) q binOf : ℝ) ≤
                  ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)}) := by
          intro T hT
          by_contra hnot
          simp only [Set.mem_iUnion₂, Finset.mem_univ, Set.mem_union,
            Set.mem_ofPred_eq, not_exists, not_or, not_le] at hnot
          have hgt : μ - dev < (queryLoad T S q binOf : ℝ) := by
            rw [hload_sum T, Nat.cast_sum, hμ_sum]
            have hsum_gt : ∑ p : Fin (c' + 1),
                  ((((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)) +
                   (((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ))) <
                ∑ p : Fin (c' + 1),
                  ((queryLoad T (Qp p) q binOf : ℝ) + (queryLoad T (Rp p) q binOf : ℝ)) := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => ?_
              linarith [(hnot p trivial).1, (hnot p trivial).2]
            have hlhs : ∑ p : Fin (c' + 1),
                ((((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)) +
                 (((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ))) =
                (∑ p : Fin (c' + 1),
                  (((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) +
                   ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ))) - dev := by
              have hre : ∀ p : Fin (c' + 1),
                  (((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)) +
                  (((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)) =
                  (((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) +
                   ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ)) - 2 * (dev / (L : ℝ)) := fun _ => by ring
              simp_rw [hre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              congr 1
              have hL_eq : (L : ℝ) = 2 * ((c' + 1 : ℕ) : ℝ) := by
                dsimp only [L]; push_cast; ring
              rw [hL_eq]; field_simp
            rw [hlhs] at hsum_gt
            simpa only [Nat.cast_add] using hsum_gt
          linarith [Set.mem_ofPred_eq.mp hT]
        calc tabProb {T | (queryLoad T S q binOf : ℝ) ≤ μ - dev}
            ≤ ∑ p : Fin (c' + 1), tabProb
                ({T | (queryLoad T (Qp p) q binOf : ℝ) ≤
                    ((Qp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)} ∪
                 {T | (queryLoad T (Rp p) q binOf : ℝ) ≤
                    ((Rp p).card : ℝ) / ((2 ^ w : ℕ) : ℝ) - dev / (L : ℝ)}) :=
              (tabProb_mono hcover).trans (tabProb_biUnion_le Finset.univ _)
          _ ≤ ∑ p : Fin (c' + 1),
                (2 * (C_ih * Real.exp (-K * dev ^ 2 / (2 * μ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ'))) :=
              Finset.sum_le_sum fun p _ =>
                (tabProb_union_le _ _).trans (by linarith [(hQp_bound p).2, (hRp_bound p).2])
          _ = C_err * Real.exp (-K * dev ^ 2 / (2 * μ)) + (L : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-γ') := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hL_eq : (L : ℝ) = 2 * ((c' + 1 : ℕ) : ℝ) := by dsimp only [L]; push_cast; ring
              dsimp only [C_err]; rw [hL_eq]; ring
          _ ≤ C_err * Real.exp (-K * dev ^ 2 / (2 * μ)) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by linarith

/-! ### Theorem 2.5 (`thm:tab-chernoff`), Part 1 (`eq:tab-pt-1`, `eq:tab-pt-2`) -/

/-- **Theorem 2.5 (`thm:tab-chernoff`, Eq. `eq:tab-pt-1`, `main.tex:371`)**:
For `c`-character simple tabulation hashing into `m = 2 ^ w` bins with `m ≥ n^{1 - 1/(2c)}` and
any constant `γ > 0`, there exists `K > 0` (depending only on `c` and `γ`) such that for any
query ball `q ∉ S`, any `binOf`, and any `δ ∈ (0, 1]`,
`Pr[|X_q - μ| > δ μ] < 2 exp(-K δ^2 μ) + m^{-γ}`. -/
theorem patrascu_thorup_small_delta {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (S : Finset (Fin c → α)) (q : Fin c → α) (_hq : q ∉ S)
        (binOf : Fin (2 ^ w) → Fin (2 ^ w)),
        (S.card : ℝ) ^ (1 - 1 / (2 * (c : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
        tabProb {T : SimpleTabSeed c α w | |(queryLoad T S q binOf : ℝ) - μ| > δ * μ} <
          2 * Real.exp (-K * δ ^ 2 * μ) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
  obtain ⟨C_err, K₀, hC_err, hK₀, hInd⟩ :=
    simpleTab_queryLoad_tail_ind.{u} c hc (γ + 1) (by linarith)
  let K₁ : ℝ := K₀ / 3
  have hK₁_pos : 0 < K₁ := by positivity
  let K : ℝ := K₁ * Real.log 2 / (Real.log 2 + Real.log (2 * C_err))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogC : 0 < Real.log (2 * C_err) := Real.log_pos (by linarith)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, ?_⟩
  intro w α _ _ S q hq binOf hm_cond δ hδ0 hδ1 μ
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  -- Empty `S` case: `queryLoad = 0 = μ`, event is empty.
  rcases Nat.eq_zero_or_pos S.card with h0 | hSne
  · have hempty : S = ∅ := Finset.card_eq_zero.mp h0
    have hE : {T : SimpleTabSeed c α w | |(queryLoad T S q binOf : ℝ) - μ| > δ * μ} = ∅ := by
      ext T; simp [hempty, μ]
    rw [hE, tabProb_empty]; positivity
  have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.mpr hSne) hm_pos
  -- If `K δ^2 μ ≤ log 2`, then `2 exp(-K δ^2 μ) ≥ 1 ≥ tabProb`, and `m^(-γ) > 0` gives strict `<`.
  by_cases hsmall : K * δ ^ 2 * μ ≤ Real.log 2
  · have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-K * δ ^ 2 * μ) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]]
      exact Real.exp_le_exp.mpr (by linarith)
    calc tabProb _ ≤ 1 := tabProb_le_one _
      _ < 2 * Real.exp (-K * δ ^ 2 * μ) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
        linarith [Real.rpow_pos_of_pos hm_pos (-γ)]
  · -- Large exponent: `K δ^2 μ > log 2` ⇒ `2 C_err exp(-K₁ δ^2 μ) < exp(-K δ^2 μ)`.
    push Not at hsmall
    rcases Nat.eq_zero_or_pos w with rfl | hw_pos
    · have h1 : ((2 ^ 0 : ℕ) : ℝ) ^ (-γ) = 1 := by simp
      calc tabProb _ ≤ 1 := tabProb_le_one _
        _ < 2 * Real.exp (-K * δ ^ 2 * μ) + ((2 ^ 0 : ℕ) : ℝ) ^ (-γ) := by
          rw [h1]; linarith [Real.exp_pos (-K * δ ^ 2 * μ)]
    have hm_ge2 : (2 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
      have : 2 ≤ 2 ^ w := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw_pos
      exact_mod_cast this
    have hsplit : {T : SimpleTabSeed c α w | |(queryLoad T S q binOf : ℝ) - μ| > δ * μ} ⊆
        {T | μ + δ * μ ≤ (queryLoad T S q binOf : ℝ)} ∪
        {T | (queryLoad T S q binOf : ℝ) ≤ μ - δ * μ} := by
      intro T hT
      have habs : δ * μ < |(queryLoad T S q binOf : ℝ) - μ| := hT
      rcases lt_abs.mp habs with h1 | h2
      · exact Or.inl (by change μ + δ * μ ≤ _; linarith)
      · exact Or.inr (by change _ ≤ μ - δ * μ; linarith)
    have htail := hInd S q hq binOf hm_cond hSne (dev := δ * μ) (by positivity)
    have hphi_ge : δ ^ 2 * μ / 3 ≤ chernoffPhi μ (δ * μ) := by
      have hq := sq_div_two_mul_add_le_chernoffPhi hμ_pos (by positivity : 0 ≤ δ * μ)
      have hstep : δ ^ 2 * μ / 3 ≤ (δ * μ) ^ 2 / (2 * μ + δ * μ) := by
        rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]
        nlinarith [sq_nonneg δ]
      exact hstep.trans hq
    have hupper_exp : Real.exp (-K₀ * chernoffPhi μ (δ * μ)) ≤ Real.exp (-K₁ * δ ^ 2 * μ) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [K₁]; nlinarith
    have hlower_exp : Real.exp (-K₀ * (δ * μ) ^ 2 / (2 * μ)) ≤ Real.exp (-K₁ * δ ^ 2 * μ) := by
      refine Real.exp_le_exp.mpr ?_
      have halg : -K₀ * (δ * μ) ^ 2 / (2 * μ) = -(K₀ / 2) * δ ^ 2 * μ := by field_simp
      rw [halg]; dsimp only [K₁]; nlinarith [sq_nonneg δ]
    have hcomb : tabProb {T | |(queryLoad T S q binOf : ℝ) - μ| > δ * μ} ≤
        2 * C_err * Real.exp (-K₁ * δ ^ 2 * μ) + 2 * ((2 ^ w : ℕ) : ℝ) ^ (-(γ + 1)) := by
      have h1 := (tabProb_mono hsplit).trans (tabProb_union_le _ _)
      linarith [htail.1, htail.2, mul_le_mul_of_nonneg_left hupper_exp (by linarith : 0 ≤ C_err),
        mul_le_mul_of_nonneg_left hlower_exp (by linarith : 0 ≤ C_err)]
    have herr_le : 2 * ((2 ^ w : ℕ) : ℝ) ^ (-(γ + 1)) ≤ ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
      calc 2 * ((2 ^ w : ℕ) : ℝ) ^ (-(γ + 1))
          ≤ ((2 ^ w : ℕ) : ℝ) ^ (1 : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ (-(γ + 1)) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hm_ge2 (by positivity)
        _ = ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
            rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hexp_lt : 2 * C_err * Real.exp (-K₁ * δ ^ 2 * μ) < 2 * Real.exp (-K * δ ^ 2 * μ) := by
      have hdiff : Real.log (2 * C_err) < (K₁ - K) * δ ^ 2 * μ := by
        have hratio : (K₁ - K) / K = Real.log (2 * C_err) / Real.log 2 := by
          dsimp only [K]
          have hd : Real.log 2 + Real.log (2 * C_err) ≠ 0 := by linarith
          field_simp; ring
        have hmul := mul_lt_mul_of_pos_left hsmall (show 0 < (K₁ -
          K) / K by rw [hratio]; positivity)
        have hlhs : (K₁ - K) / K * Real.log 2 = Real.log (2 * C_err) := by
          rw [hratio, div_mul_cancel₀ _ hlog2.ne']
        have hrhs : (K₁ - K) / K * (K * δ ^ 2 * μ) = (K₁ - K) * δ ^ 2 * μ := by
          field_simp
        linarith
      calc 2 * C_err * Real.exp (-K₁ * δ ^ 2 * μ)
          = Real.exp (Real.log (2 * C_err) - K₁ * δ ^ 2 * μ) := by
            rw [Real.exp_sub, Real.exp_log (by linarith),
              show -K₁ * δ ^ 2 * μ = -(K₁ * δ ^ 2 * μ) by ring, Real.exp_neg, div_eq_mul_inv]
        _ < Real.exp (-K * δ ^ 2 * μ) := Real.exp_lt_exp.mpr (by linarith)
        _ < 2 * Real.exp (-K * δ ^ 2 * μ) := by linarith [Real.exp_pos (-K * δ ^ 2 * μ)]
    linarith

/-- **Theorem 2.5 (`thm:tab-chernoff`, Eq. `eq:tab-pt-2`, `main.tex:375`)**:
For `c`-character simple tabulation hashing into `m = 2 ^ w` bins with `m ≥ n^{1 - 1/(2c)}` and
any constants `γ > 0`, `δ₀ > 0`, there exists `K > 0` (depending only on `c, γ, δ₀`) such that
for every `q ∉ S`, every `binOf`, and every `δ ≥ δ₀`,
`Pr[X_q > (1 + δ) μ] < (1 + δ)^{-K (1 + δ) μ} + m^{-γ}`. -/
theorem patrascu_thorup_large_delta {c : ℕ} (hc : 1 ≤ c) {γ δ₀ : ℝ} (hγ : 0 < γ) (hδ₀ : 0 < δ₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (S : Finset (Fin c → α)) (q : Fin c → α) (_hq : q ∉ S)
        (binOf : Fin (2 ^ w) → Fin (2 ^ w)),
        (S.card : ℝ) ^ (1 - 1 / (2 * (c : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) →
        ∀ {δ : ℝ}, δ₀ ≤ δ →
        let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
        tabProb {T : SimpleTabSeed c α w | (1 + δ) * μ < (queryLoad T S q binOf : ℝ)} <
          (1 + δ) ^ (-K * (1 + δ) * μ) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
  obtain ⟨C_err, K₀, hC_err, hK₀, hInd⟩ :=
    simpleTab_queryLoad_tail_ind.{u} c hc (γ + 1) (by linarith)
  let c₀ : ℝ := δ₀ / (2 + 2 * δ₀)
  have hc₀_pos : 0 < c₀ := by positivity
  let K₂ : ℝ := K₀ * c₀
  have hK₂_pos : 0 < K₂ := mul_pos hK₀ hc₀_pos
  have hlogδ₀ : 0 < Real.log (1 + δ₀) := Real.log_pos (by linarith)
  let M₀ : ℝ := max 1 (2 * Real.log C_err / (K₂ * Real.log (1 + δ₀)))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := min (K₂ / 2) (1 / M₀)
  have hK_pos : 0 < K := lt_min (by positivity) (by positivity)
  refine ⟨K, hK_pos, ?_⟩
  intro w α _ _ S q hq binOf hm_cond δ hδ μ
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ₀ hδ
  have h1δ_gt1 : 1 < 1 + δ := by linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hm_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  -- Empty `S` case
  rcases Nat.eq_zero_or_pos S.card with h0 | hSne
  · have hempty : S = ∅ := Finset.card_eq_zero.mp h0
    have hE : {T : SimpleTabSeed c α w | (1 + δ) * μ < (queryLoad T S q binOf : ℝ)} = ∅ := by
      ext T; simp [hempty, μ]
    rw [hE, tabProb_empty]; positivity
  have hμ_pos : 0 < μ := div_pos (Nat.cast_pos.mpr hSne) hm_pos
  let A : ℝ := (1 + δ) * μ * Real.log (1 + δ)
  have hlogδ_ge : Real.log (1 + δ₀) ≤ Real.log (1 + δ) :=
    Real.log_le_log (by linarith) (by linarith)
  by_cases hbig : Real.log C_err ≤ (K₂ / 2) * A
  · -- Case 1: `C_err` absorbed by `exp(-(K₂/2) A)`
    rcases Nat.eq_zero_or_pos w with rfl | hw_pos
    · have h1 : ((2 ^ 0 : ℕ) : ℝ) ^ (-γ) = 1 := by simp
      calc tabProb _ ≤ 1 := tabProb_le_one _
        _ < (1 + δ) ^ (-K * (1 + δ) * μ) + ((2 ^ 0 : ℕ) : ℝ) ^ (-γ) := by
          rw [h1]; linarith [Real.rpow_pos_of_pos h1δ_pos (-K * (1 + δ) * μ)]
    have hm_ge2 : (2 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
      have : 2 ≤ 2 ^ w := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw_pos
      exact_mod_cast this
    have hsub : {T : SimpleTabSeed c α w | (1 + δ) * μ < (queryLoad T S q binOf : ℝ)} ⊆
        {T | μ + δ * μ ≤ (queryLoad T S q binOf : ℝ)} := fun T hT => by
      have : (1 + δ) * μ < (queryLoad T S q binOf : ℝ) := hT
      change μ + δ * μ ≤ _
      linarith
    have htail := (tabProb_mono hsub).trans
      (hInd S q hq binOf hm_cond hSne (dev := δ * μ) (by positivity)).1
    have hphi := chernoffPhi_ge_mul_log hμ_pos hδ₀ hδ
    have hexp_le : C_err * Real.exp (-K₀ * chernoffPhi μ (δ * μ)) ≤
        (1 + δ) ^ (-K * (1 + δ) * μ) := by
      have h1 : K₂ * A ≤ K₀ * chernoffPhi μ (δ * μ) := by
        dsimp only [K₂, A, c₀]; nlinarith
      have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (Real.log_nonneg h1δ_gt1.le)
      have h2 : K * A ≤ (K₂ / 2) * A :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hA_nn
      calc C_err * Real.exp (-K₀ * chernoffPhi μ (δ * μ))
          = Real.exp (Real.log C_err - K₀ * chernoffPhi μ (δ * μ)) := by
            rw [Real.exp_sub, Real.exp_log (by linarith),
              show -K₀ * chernoffPhi μ (δ * μ) = -(K₀ * chernoffPhi μ (δ * μ)) by ring,
              Real.exp_neg, div_eq_mul_inv]
        _ ≤ Real.exp (-K * A) := Real.exp_le_exp.mpr (by linarith)
        _ = (1 + δ) ^ (-K * (1 + δ) * μ) := by
            rw [Real.rpow_def_of_pos h1δ_pos]; congr 1; dsimp only [A]; ring
    have herr_lt : ((2 ^ w : ℕ) : ℝ) ^ (-(γ + 1)) < ((2 ^ w : ℕ) : ℝ) ^ (-γ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith
  · -- Case 2: small `(1 + δ) μ < M₀`, closed unconditionally by Markov's inequality!
    push Not at hbig
    have hprod_lt : (1 + δ) * μ < M₀ := by
      have h1 : (1 + δ) * μ * Real.log (1 + δ₀) ≤ A :=
        mul_le_mul_of_nonneg_left hlogδ_ge (by positivity)
      have h2 : (K₂ / 2) * ((1 + δ) * μ * Real.log (1 + δ₀)) < Real.log C_err := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K₂ / 2)
        linarith
      have h3 : (1 + δ) * μ < 2 * Real.log C_err / (K₂ * Real.log (1 + δ₀)) := by
        rw [lt_div_iff₀ (mul_pos hK₂_pos hlogδ₀)]
        linarith
      exact lt_of_lt_of_le h3 (le_max_right _ _)
    have hKprod : K * (1 + δ) * μ ≤ 1 := by
      have hK_le : K ≤ 1 / M₀ := min_le_right _ _
      calc K * (1 + δ) * μ = K * ((1 + δ) * μ) := by ring
        _ ≤ (1 / M₀) * M₀ := mul_le_mul hK_le hprod_lt.le (by positivity) (by positivity)
        _ = 1 := one_div_mul_cancel hM₀_pos.ne'
    have hmark := queryLoad_markov_le hq binOf hSne hδ_pos
    have hpow_ge : (1 + δ)⁻¹ ≤ (1 + δ) ^ (-K * (1 + δ) * μ) := by
      rw [← Real.rpow_neg_one (1 + δ)]
      exact Real.rpow_le_rpow_of_exponent_le h1δ_gt1.le (by linarith)
    linarith [Real.rpow_pos_of_pos hm_pos (-γ)]

/-- **Fixed-bin specialization of Theorem 2.5 (`eq:tab-pt-2`)**:
for any fixed bin `b : Fin (2 ^ w)` (without requiring an auxiliary query key `q ∉ S`),
if `|S|^{1 - 1/(2c)} ≤ 2^w`, then
`Pr[simpleTabLoad T S b > (1 + δ) μ] < (1 + δ)^{-K (1+δ) μ} + m^{-γ}`. -/
theorem patrascu_thorup_fixed_bin {c : ℕ} (hc : 1 ≤ c) {γ δ₀ : ℝ} (hγ : 0 < γ) (hδ₀ : 0 < δ₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {w : ℕ} {α : Type u} [Fintype α] [DecidableEq α]
        (S : Finset (Fin c → α)) (b : Fin (2 ^ w)),
        (S.card : ℝ) ^ (1 - 1 / (2 * (c : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) →
        ∀ {δ : ℝ}, δ₀ ≤ δ →
        let μ : ℝ := (S.card : ℝ) / ((2 ^ w : ℕ) : ℝ)
        tabProb {T : SimpleTabSeed c α w | (1 + δ) * μ < (simpleTabLoad T S b : ℝ)} <
          (1 + δ) ^ (-K * (1 + δ) * μ) + ((2 ^ w : ℕ) : ℝ) ^ (-γ) := by
  obtain ⟨K, hK, hPT⟩ := patrascu_thorup_large_delta.{u} hc hγ hδ₀
  refine ⟨K, hK, ?_⟩
  intro w α _ _ S b hm_cond δ hδ μ
  -- Lift `α` to `Option α` and choose query `q = fun _ => none ∉ lift(S)`.
  let liftKey : (Fin c → α) → (Fin c → Option α) := fun x j => some (x j)
  have hlift_inj : Function.Injective liftKey := fun x₁ x₂ h =>
    funext fun j => Option.some.inj (congrFun h j)
  let S' : Finset (Fin c → Option α) := S.image liftKey
  let q : Fin c → Option α := fun _ => none
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective _ hlift_inj
  have hq_not : q ∉ S' := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
    have h0 := congrFun hx ⟨0, hc⟩
    exact Option.some_ne_none _ h0
  have hhm' : (S'.card : ℝ) ^ (1 - 1 / (2 * (c : ℝ))) ≤ ((2 ^ w : ℕ) : ℝ) := by
    rwa [hS'_card]
  have hPT_inst := hPT S' q hq_not (fun _ => b) hhm' hδ
  -- Relate `tabProb` on `SimpleTabSeed c α w` to `SimpleTabSeed c (Option α) w`
  let eOpt : SimpleTabSeed c (Option α) w ≃ SimpleTabSeed c α w × (Fin c → Fin (2 ^ w)) :=
    { toFun := fun T => (fun j a => T j (some a), fun j => T j none)
      invFun := fun p j o => Option.casesOn o (p.2 j) (p.1 j)
      left_inv := fun T => by funext j o; cases o <;> rfl
      right_inv := fun p => by ext j a <;> rfl }
  have hload_eq : ∀ (T : SimpleTabSeed c α w) (z : Fin c → Fin (2 ^ w)),
      queryLoad (eOpt.symm (T, z)) S' q (fun _ => b) = simpleTabLoad T S b := by
    intro T z
    simp_rw [queryLoad_eq_simpleTabLoad, simpleTabLoad_eq_card_filter]
    rw [Finset.filter_image, Finset.card_image_of_injective _ hlift_inj]
    congr 1
  have hprob_eq : tabProb {T : SimpleTabSeed c α w | (1 + δ) * μ < (simpleTabLoad T S b : ℝ)} =
      tabProb {T : SimpleTabSeed c (Option α) w |
        (1 + δ) * ((S'.card : ℝ) / ((2 ^ w : ℕ) : ℝ)) <
          (queryLoad T S' q (fun _ => b) : ℝ)} := by
    classical
    rw [tabProb_eq_card_div, tabProb_eq_card_div]
    have hcard_eq : (Finset.univ.filter fun T : SimpleTabSeed c (Option α) w =>
          (1 + δ) * ((S'.card : ℝ) / ((2 ^ w : ℕ) : ℝ)) <
            (queryLoad T S' q (fun _ => b) : ℝ)).card =
        (Finset.univ.filter fun T : SimpleTabSeed c α w =>
          (1 + δ) * μ < (simpleTabLoad T S b : ℝ)).card *
          Fintype.card (Fin c → Fin (2 ^ w)) := by
      have hprod : (Finset.univ.filter fun T : SimpleTabSeed c (Option α) w =>
            (1 + δ) * ((S'.card : ℝ) / ((2 ^ w : ℕ) : ℝ)) <
              (queryLoad T S' q (fun _ => b) : ℝ)).card =
          ((Finset.univ.filter fun T : SimpleTabSeed c α w =>
            (1 + δ) * μ < (simpleTabLoad T S b : ℝ)) ×ˢ
            (Finset.univ : Finset (Fin c → Fin (2 ^ w)))).card := by
        refine Finset.card_bij (fun T _ => eOpt T) ?_ (fun _ _ _ _ h => eOpt.injective h) ?_
        · intro T hT
          rw [Finset.mem_filter] at hT
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_univ _⟩
          have h1 : queryLoad (eOpt.symm (eOpt T)) S' q (fun _ => b) =
              simpleTabLoad (eOpt T).1 S b := hload_eq (eOpt T).1 (eOpt T).2
          rw [Equiv.symm_apply_apply] at h1
          simpa [hS'_card, μ, h1] using hT.2
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
          refine ⟨eOpt.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            eOpt.apply_symm_apply p⟩
          rw [hload_eq p.1 p.2, hS'_card]
          exact (Finset.mem_filter.mp hp1).2
      rw [hprod, Finset.card_product, Finset.card_univ]
    rw [hcard_eq, Fintype.card_congr eOpt, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    have hpos : (Fintype.card (Fin c → Fin (2 ^ w)) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := Fin c → Fin (2 ^ w))).ne'
    rw [mul_div_mul_right _ _ hpos]
  rw [hprob_eq]
  simpa [hS'_card, μ] using hPT_inst

end Papers.arxiv_2603_00898
