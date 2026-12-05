module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.SketchApprox
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Probability.PairwiseIndependentHash.Retention
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Density
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Note Counterexamples for Section 3.2 (`thm:sketch`)

This module contains the formal counterexamples documenting two mathematical discrepancies in the
literal statement and proof of Theorem 3.2 (`thm:sketch`, `main.tex:605-632`) of `arXiv:2601.09489`
(whose sharp repaired theorem is proved in `Papers.arxiv_2601_09489.SketchApprox`):

1. **Birthday-paradox counterexample (`thm_sketch_birthday_counterexample`)**:
   The proof of Theorem 3.2 (`main.tex:625-626`) claims that with `M = O(1 / ε)` counters per
   level, no counter reaches `r^2 - r` at levels `2^ℓ > O(ε n_Q)`. Because counters are integer-
   valued, two non-long users (each contributing `1 = r^2 - r - 1` for `r = 2, k = 4`) collide by
   the birthday paradox as soon as the expected number of users at level `ℓ` exceeds `Θ(√M)`, i.e.,
   at `2^ℓ = Θ(√ε · n_Q) ≫ ε n_Q`. We prove under standard Lean axioms that for every constant
   `C > 0` and every `δ ∈ (0, 1)`, there is an explicit `r = 2, k = 4` instance with
   `n_{Q,k} = n_{Q,k}^- = 0` where even median-boosted Algorithm 4 exceeds `3 n_{Q,k}^- + C ε n_Q`
   with probability at least `1 - δ`.
2. **Boundary counterexample at `r = 1` (`thm_sketch_r_eq_one_counterexample`)**:
   When `r = 1`, Algorithm 4's threshold `r^2 - r = 0` is trivially satisfied by zero counters, so
   Algorithm 4 outputs `2 ^ L` even on the all-zero instance (`n_{Q,k} = n_{Q,k}^- = n_Q = 0`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib Cslib.Probability
open scoped BigOperators

/-- Birthday-paradox collision bound: for any `A : Finset α` and `M ≥ 1`, the fraction of
functions `f : α → Fin M` that are injective on `A` is at most
`exp (- #A * (#A - 1) / (2 * M))` (and `0` if `#A > M`). -/
private theorem dens_injOn_le_exp {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) {M : ℕ} (hM : 1 ≤ M) :
    (dens {f : α → Fin M | Set.InjOn f (A : Set α)} : ℝ) ≤
      Real.exp (-((A.card : ℝ) * ((A.card : ℝ) - 1) / (2 * (M : ℝ)))) := by
  classical
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hcount : ∀ S : Finset α,
      ((univ.filter fun f : α → Fin M => Set.InjOn f (S : Set α)).card : ℝ) ≤
        (Fintype.card (α → Fin M) : ℝ) *
          Real.exp (-((S.card : ℝ) * ((S.card : ℝ) - 1) / (2 * (M : ℝ)))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [coe_empty, Set.injOn_empty, filter_true, card_univ, card_empty, Nat.cast_zero,
        zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one, le_refl]
    | insert a S ha ih =>
      have hcard_step : (univ.filter fun f : α → Fin M =>
            Set.InjOn f (insert a S : Set α)).card * M =
          (univ.filter fun f : α → Fin M => Set.InjOn f (S : Set α)).card * (M - S.card) := by
        let lhsSet := (univ.filter fun g : α → Fin M => Set.InjOn g (insert a S : Set α)) ×ˢ
            (univ : Finset (Fin M))
        let rhsSet := (univ.filter fun f : α → Fin M => Set.InjOn f (S : Set α)).sigma
            fun f => (univ : Finset (Fin M)) \ S.image f
        have hbij : lhsSet.card = rhsSet.card := by
          refine Finset.card_bij
            (fun p _ => ⟨Function.update p.1 a p.2, p.1 a⟩)
            (fun p hp => by
              have hg := (mem_filter.mp (mem_product.mp hp).1).2
              refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
              · intro x hx y hy hxy
                have hxa : x ≠ a := fun h => ha (h ▸ hx)
                have hya : y ≠ a := fun h => ha (h ▸ hy)
                simp only [Function.update_of_ne hxa, Function.update_of_ne hya] at hxy
                exact hg (Set.mem_insert_of_mem a hx) (Set.mem_insert_of_mem a hy) hxy
              · intro hmem
                obtain ⟨x, hx, hfx⟩ := mem_image.mp hmem
                dsimp only at hfx
                have hxa : x ≠ a := fun h => ha (h ▸ hx)
                rw [Function.update_of_ne hxa] at hfx
                exact hxa (hg (Set.mem_insert_of_mem a hx) (Set.mem_insert a S) hfx))
            (fun p₁ _ p₂ _ heq => by
              have h1 : Function.update p₁.1 a p₁.2 = Function.update p₂.1 a p₂.2 :=
                congrArg Sigma.fst heq
              have h2 : p₁.1 a = p₂.1 a := by
                have := congrArg Sigma.snd heq
                simpa using this
              have hf : p₁.1 = p₂.1 := funext fun x => by
                by_cases hx : x = a
                · subst hx; exact h2
                · have := congrFun h1 x
                  simpa only [Function.update_of_ne hx] using this
              have hy : p₁.2 = p₂.2 := by
                have := congrFun h1 a
                simpa only [Function.update_self] using this
              exact Prod.ext hf hy)
            (fun q hq => by
              obtain ⟨hfS, hyNot⟩ := mem_sigma.mp hq
              have hf := (mem_filter.mp hfS).2
              have hnotImg : q.2 ∉ S.image q.1 := (mem_sdiff.mp hyNot).2
              refine ⟨(Function.update q.1 a q.2, q.1 a), ?_, ?_⟩
              · refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
                intro x hx y hy hxy
                dsimp only at hxy
                rcases Set.mem_insert_iff.mp hx with hxa | hxS <;>
                  rcases Set.mem_insert_iff.mp hy with hya | hyS
                · exact hxa.trans hya.symm
                · have hya_ne : y ≠ a := fun h => ha (h ▸ hyS)
                  rw [hxa, Function.update_self, Function.update_of_ne hya_ne] at hxy
                  exact absurd (mem_image.mpr ⟨y, hyS, hxy.symm⟩) hnotImg
                · have hxa_ne : x ≠ a := fun h => ha (h ▸ hxS)
                  rw [hya, Function.update_self, Function.update_of_ne hxa_ne] at hxy
                  exact absurd (mem_image.mpr ⟨x, hxS, hxy⟩) hnotImg
                · have hxa_ne : x ≠ a := fun h => ha (h ▸ hxS)
                  have hya_ne : y ≠ a := fun h => ha (h ▸ hyS)
                  rw [Function.update_of_ne hxa_ne, Function.update_of_ne hya_ne] at hxy
                  exact hf hxS hyS hxy
              · refine Sigma.ext (funext fun x => ?_) (by simp)
                by_cases hx : x = a
                · subst hx; simp
                · simp [hx])
        have hlhs : lhsSet.card =
            (univ.filter fun g : α → Fin M => Set.InjOn g (insert a S : Set α)).card * M := by
          simp [lhsSet, card_product]
        have hrhs : rhsSet.card =
            (univ.filter fun f : α → Fin M => Set.InjOn f (S : Set α)).card * (M - S.card) := by
          rw [card_sigma]
          have hterm : ∀ f ∈ univ.filter (fun f : α → Fin M => Set.InjOn f (S : Set α)),
              ((univ : Finset (Fin M)) \ S.image f).card = M - S.card := by
            intro f hf
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_image_of_injOn (mem_filter.mp hf).2]
          rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
        rw [← hlhs, ← hrhs, hbij]
      by_cases hSM : S.card ≤ M
      · have hstepR : ((univ.filter fun f : α → Fin M =>
            Set.InjOn f (insert a S : Set α)).card : ℝ) =
            ((univ.filter fun f : α → Fin M => Set.InjOn f (S : Set α)).card : ℝ) *
              (1 - (S.card : ℝ) / M) := by
          have hc : ((univ.filter fun f : α → Fin M =>
              Set.InjOn f (insert a S : Set α)).card : ℝ) * M =
              ((univ.filter fun f : α → Fin M => Set.InjOn f (S : Set α)).card : ℝ) *
                ((M : ℝ) - S.card) := by
            have := congrArg (Nat.cast (R := ℝ)) hcard_step
            rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hSM] at this
          field_simp [hMpos.ne']
          linarith
        simp_rw [coe_insert]
        rw [hstepR, card_insert_of_notMem ha]
        have h1exp : 1 - (S.card : ℝ) / M ≤ Real.exp (-((S.card : ℝ) / M)) := by
          have := Real.add_one_le_exp (-((S.card : ℝ) / M))
          linarith
        have hnn : 0 ≤ 1 - (S.card : ℝ) / M := by
          rw [sub_nonneg, div_le_one hMpos]
          exact_mod_cast hSM
        calc _ ≤ ((Fintype.card (α → Fin M) : ℝ) *
                Real.exp (-((S.card : ℝ) * ((S.card : ℝ) - 1) / (2 * M)))) *
                Real.exp (-((S.card : ℝ) / M)) :=
              mul_le_mul ih h1exp hnn (by positivity)
          _ = (Fintype.card (α → Fin M) : ℝ) *
                Real.exp (-(((S.card + 1 : ℕ) : ℝ) * (((S.card + 1 : ℕ) : ℝ) - 1) / (2 * M))) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              field_simp [hMpos.ne']
              ring
      · have h0 : M - S.card = 0 := by omega
        rw [h0, mul_zero] at hcard_step
        have hcard0 : (univ.filter fun f : α → Fin M =>
            Set.InjOn f (insert a S : Set α)).card = 0 :=
          (Nat.mul_eq_zero.mp hcard_step).resolve_right (by omega)
        simp_rw [coe_insert]
        rw [hcard0, Nat.cast_zero]
        positivity
  rw [nnratCast_dens, div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := α → Fin M)))]
  exact (hcount A).trans_eq (mul_comm _ _)

/-- Explicit counterexample instance for parameter `s`: `2 ^ (2 * s + 10)` users, `2` regions,
where every user spends time `1` in region `0` and `0` in region `1`. -/
private def birthdayInst (s : ℕ) : CLAVInstance (2 ^ (2 * s + 10)) 2 where
  time _ j := if j.val = 0 then 1 else 0
  time_nonneg _ j := by split_ifs <;> norm_num

/-- Lifting a single-level event density from `Fin n → Fin M` to `Fin (L + 1) → (Fin n → Fin M)`. -/
private theorem card_pi_single_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [DecidableEq α] (ℓ : ι) (G : Finset α) :
    (univ.filter fun f : ι → α => f ℓ ∈ G).card * Fintype.card α =
      G.card * Fintype.card (ι → α) := by
  classical
  have hpi : (univ.filter fun f : ι → α => f ℓ ∈ G) =
      Fintype.piFinset fun ℓ' : ι => if ℓ' = ℓ then G else univ := by
    ext f
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    constructor
    · intro h ℓ'
      split_ifs with h'
      · subst h'; exact h
      · exact mem_univ _
    · intro h
      simpa using h ℓ
  rw [hpi, Fintype.card_piFinset]
  have hprod_eval : (∏ ℓ' : ι, (if ℓ' = ℓ then G else univ).card) =
      G.card * (∏ _ℓ' ∈ univ.erase ℓ, Fintype.card α) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ ℓ)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun ℓ' hℓ' => ?_
    simp only [(mem_erase.mp hℓ').1, ↓reduceIte, card_univ]
  have htot : Fintype.card α * (∏ _ℓ' ∈ univ.erase ℓ, Fintype.card α) = Fintype.card (ι → α) := by
    rw [Finset.mul_prod_erase univ (fun _ : ι => Fintype.card α) (mem_univ ℓ),
      Finset.prod_const, card_univ, Fintype.card_fun]
  rw [hprod_eval, mul_assoc, mul_comm (∏ _ ∈ univ.erase ℓ, _), htot]

/-- Core single-copy birthday-paradox collision event: for any `s ≥ 2`, on `birthdayInst s` with
`r = 2`, `k = 4`, `M = 4 ^ s` counters, and `L = 2 * s + 10`, at least `2 / 3` of all uniform
hash pairs `(h, g)` produce `sketchEstimate ≥ 2 ^ (s + 6)`. -/
private theorem birthdayInst_single_copy_ge (s : ℕ) (hs2 : 2 ≤ s) :
    let L : ℕ := 2 * s + 10
    let M : ℕ := 4 ^ s
    let Ω1 := (Fin (2 ^ L) → Fin (2 ^ L)) × (Fin (L + 1) → (Fin (2 ^ L) → Fin M))
    let good1 : Finset Ω1 := univ.filter fun θ =>
      (2 : ℝ) ^ (s + 6) ≤ (birthdayInst s).sketchEstimate 2 4 θ.1 θ.2 univ
    2 * Fintype.card Ω1 ≤ 3 * good1.card := by
  classical
  intro L M Ω1 good1
  have : Nonempty (Fin M) := ⟨⟨0, pow_pos (by decide) s⟩⟩
  let ℓ : Fin (L + 1) := ⟨s + 6, by omega⟩
  have hℓ_lt : ℓ.val < L := by change s + 6 < 2 * s + 10; omega
  let Aof : (Fin (2 ^ L) → Fin (2 ^ L)) → Finset (Fin (2 ^ L)) :=
    fun hf => univ.filter fun u => tailZeros L (hf u) = ℓ.val
  have hcoll_implies : ∀ (hf : Fin (2 ^ L) → Fin (2 ^ L))
      (gf : Fin (L + 1) → (Fin (2 ^ L) → Fin M)),
      ¬ Set.InjOn (gf ℓ) (Aof hf : Set (Fin (2 ^ L))) →
      (2 : ℝ) ^ (s + 6) ≤ (birthdayInst s).sketchEstimate 2 4 hf gf univ := by
    intro hf gf hnotInj
    rw [Set.InjOn] at hnotInj
    push Not at hnotInj
    obtain ⟨u, hu, v, hv, heqg, hne⟩ := hnotInj
    have hu' : tailZeros L (hf u) = ℓ.val := (mem_filter.mp hu).2
    have hv' : tailZeros L (hf v) = ℓ.val := (mem_filter.mp hv).2
    have hcnt : 2 ^ 2 - 2 ≤ (birthdayInst s).mergedSketch 2 4 hf gf univ ℓ (gf ℓ u) := by
      rw [CLAVInstance.mergedSketch_eq, Fin.sum_univ_two, CLAVInstance.regionSketch_eq,
        CLAVInstance.regionSketch_eq]
      have hc0 : (birthdayInst s).scaledContrib 2 4 u 0 = 1 := by
        rw [CLAVInstance.scaledContrib_eq]
        norm_num [birthdayInst]
      have hc0v : (birthdayInst s).scaledContrib 2 4 v 0 = 1 := by
        rw [CLAVInstance.scaledContrib_eq]
        norm_num [birthdayInst]
      have hpair : ({u, v} : Finset (Fin (2 ^ L))) ⊆
          univ.filter fun i => tailZeros L (hf i) = ℓ.val ∧ gf ℓ i = gf ℓ u := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_univ _, hu', rfl⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_univ _, hv', heqg.symm⟩
      have hsum2 : 2 ≤ ∑ i ∈ univ.filter (fun i =>
            tailZeros L (hf i) = ℓ.val ∧ gf ℓ i = gf ℓ u),
          (birthdayInst s).scaledContrib 2 4 i 0 := by
        calc 2 = (birthdayInst s).scaledContrib 2 4 u 0 +
              (birthdayInst s).scaledContrib 2 4 v 0 := by rw [hc0, hc0v]
          _ = ∑ i ∈ ({u, v} : Finset _), (birthdayInst s).scaledContrib 2 4 i 0 := by
              rw [sum_pair hne]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => Nat.zero_le _
      have hmin0 : 2 ≤ min (2 ^ 2) (∑ i ∈ univ.filter (fun i =>
            tailZeros L (hf i) = ℓ.val ∧ gf ℓ i = gf ℓ u),
          (birthdayInst s).scaledContrib 2 4 i 0) :=
        le_min (by norm_num) hsum2
      refine le_min (by norm_num) ?_
      exact (by norm_num : 2 ^ 2 - 2 ≤ 2).trans
        (le_trans (by convert hmin0) (Nat.le_add_right _ _))
    exact (birthdayInst s).two_pow_le_sketchEstimate_of_mergedSketch hf gf hcnt
  -- Step B: By Chebyshev on `h`, `Aof hf` has size `≥ 4 * 2 ^ s` on at least `3 / 4` of `hf`
  let goodH : Finset (Fin (2 ^ L) → Fin (2 ^ L)) :=
    univ.filter fun hf => 4 * 2 ^ s ≤ (Aof hf).card
  have hgoodH : (3 / 4 : ℝ) ≤ (dens goodH : ℝ) := by
    have hh2 : IsPairwiseIndependentHash (id : (Fin (2 ^ L) → Fin (2 ^ L)) →
        Fin (2 ^ L) → Fin (2 ^ L)) :=
      (isKWiseIndependentHash_id 2).isPairwiseIndependentHash le_rfl
    have hmean_eq : ((univ : Finset (Fin (2 ^ L))).card : ℝ) *
        (((tailEqSet L ℓ.val).card : ℝ) / Fintype.card (Fin (2 ^ L))) = 8 * (2 : ℝ) ^ s := by
      rw [card_tailEqSet_div hℓ_lt, card_univ, Fintype.card_fin]
      have hL_split : (2 : ℝ) ^ L = (8 * (2 : ℝ) ^ s) * (2 : ℝ) ^ (ℓ.val + 1) := by
        change (2 : ℝ) ^ (2 * s + 10) = 8 * (2 : ℝ) ^ s * (2 : ℝ) ^ (s + 6 + 1)
        have h1 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        rw [h1, ← pow_add, ← pow_add]
        congr 1
        omega
      push_cast
      rw [hL_split]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ.val + 1) := by positivity
      field_simp [hpos.ne']
    have hcheb := hh2.dens_two_mul_card_filter_apply_mem_lt_le (𝕜 := ℝ)
      (univ : Finset (Fin (2 ^ L))) (tailEqSet L ℓ.val) (by rw [hmean_eq]; positivity)
    rw [hmean_eq] at hcheb
    have hcomp : goodHᶜ ⊆ univ.filter fun hf : Fin (2 ^ L) → Fin (2 ^ L) =>
        2 * (#{x ∈ (univ : Finset (Fin (2 ^ L))) | hf x ∈ tailEqSet L ℓ.val} : ℝ) <
          8 * (2 : ℝ) ^ s := by
      intro hf hhf
      simp only [goodH, Aof, mem_compl, mem_filter, mem_univ, true_and, not_le] at hhf ⊢
      have heq : #{x ∈ (univ : Finset (Fin (2 ^ L))) | hf x ∈ tailEqSet L ℓ.val} =
          #{u : Fin (2 ^ L) | tailZeros L (hf u) = ℓ.val} := by
        congr 1; ext u; simp [mem_tailEqSet_iff]
      rw [heq]
      have hltR : ((#{u : Fin (2 ^ L) | tailZeros L (hf u) = ℓ.val} : ℕ) : ℝ) <
          4 * (2 : ℝ) ^ s := by exact_mod_cast hhf
      linarith
    have hbadH : (dens goodHᶜ : ℝ) ≤ 1 / 4 := by
      have h1 : (dens goodHᶜ : ℝ) ≤ 4 / (8 * (2 : ℝ) ^ s) :=
        (by exact_mod_cast dens_le_dens hcomp : (dens goodHᶜ : ℝ) ≤ _).trans hcheb
      have h2s : (4 : ℝ) ≤ (2 : ℝ) ^ s := by
        exact_mod_cast (show 2 ^ 2 ≤ 2 ^ s from Nat.pow_le_pow_right (by decide) hs2)
      have h2 : 4 / (8 * (2 : ℝ) ^ s) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact h1.trans h2
    have htotH : (dens goodH : ℝ) + (dens goodHᶜ : ℝ) = 1 := by
      rw [nnratCast_dens, nnratCast_dens, ← add_div]
      have hc : (goodH.card : ℝ) + (goodHᶜ.card : ℝ) =
          Fintype.card (Fin (2 ^ L) → Fin (2 ^ L)) := by
        exact_mod_cast card_add_card_compl goodH
      rw [hc, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    linarith
  -- Step C: For each `hf ∈ goodH`, at least `9 / 10` of `gf` have a collision on `Aof hf`
  have hcoll_per_h : ∀ hf ∈ goodH,
      (9 / 10 : ℝ) * Fintype.card (Fin (L + 1) → (Fin (2 ^ L) → Fin M)) ≤
        ((univ.filter fun gf : Fin (L + 1) → (Fin (2 ^ L) → Fin M) =>
          ¬ Set.InjOn (gf ℓ) (Aof hf : Set (Fin (2 ^ L)))).card : ℝ) := by
    intro hf hhf
    have hK : 4 * 2 ^ s ≤ (Aof hf).card := (mem_filter.mp hhf).2
    have hM1 : 1 ≤ M := pow_pos (by decide : 0 < 4) s
    have hinj := dens_injOn_le_exp (Aof hf) hM1
    have hexp_le : Real.exp (-(((Aof hf).card : ℝ) * (((Aof hf).card : ℝ) - 1) / (2 * M))) ≤
        1 / 10 := by
      have hK_ge16 : (16 : ℝ) ≤ ((Aof hf).card : ℝ) := by
        have : 16 ≤ 4 * 2 ^ s := by
          have : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs2
          omega
        exact_mod_cast this.trans hK
      have hKR : 4 * (2 : ℝ) ^ s ≤ ((Aof hf).card : ℝ) := by exact_mod_cast hK
      have hM_eq : (M : ℝ) = ((2 : ℝ) ^ s) ^ 2 := by
        change ((4 ^ s : ℕ) : ℝ) = ((2 : ℝ) ^ s) ^ 2
        push_cast
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 s, pow_mul]
      have harg : (4 : ℝ) ≤ ((Aof hf).card : ℝ) * (((Aof hf).card : ℝ) - 1) / (2 * M) := by
        rw [le_div_iff₀ (by positivity), hM_eq]
        have hK2 : 16 * ((2 : ℝ) ^ s) ^ 2 ≤ ((Aof hf).card : ℝ) ^ 2 := by
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
          nlinarith only [hKR, h2nn]
        nlinarith only [hK_ge16, hK2]
      have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 10 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he4 : (16 : ℝ) ≤ Real.exp 4 := by
          have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
        rw [Real.exp_neg]
        calc (Real.exp 4)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he4
          _ ≤ 1 / 10 := by norm_num
      exact (Real.exp_le_exp.mpr (neg_le_neg harg)).trans hexp4
    let Gbad : Finset (Fin (2 ^ L) → Fin M) :=
      univ.filter fun g0 => Set.InjOn g0 (Aof hf : Set (Fin (2 ^ L)))
    let FallBad : Finset (Fin (L + 1) → (Fin (2 ^ L) → Fin M)) :=
      univ.filter fun gf => gf ℓ ∈ Gbad
    have hFall_card := card_pi_single_coord ℓ Gbad
    have hFall_dens : (dens FallBad : ℝ) ≤ 1 / 10 := by
      have h1 : (dens FallBad : ℝ) = (dens Gbad : ℝ) := by
        rw [nnratCast_dens, nnratCast_dens]
        have hp1 : (0 : ℝ) < Fintype.card (Fin (L + 1) → (Fin (2 ^ L) → Fin M)) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hp2 : (0 : ℝ) < Fintype.card (Fin (2 ^ L) → Fin M) :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [div_eq_div_iff hp1.ne' hp2.ne']
        exact_mod_cast hFall_card
      rw [h1]
      exact hinj.trans hexp_le
    have hcompG : FallBadᶜ = univ.filter fun gf : Fin (L + 1) → (Fin (2 ^ L) → Fin M) =>
        ¬ Set.InjOn (gf ℓ) (Aof hf : Set (Fin (2 ^ L))) := by
      ext gf; simp [FallBad, Gbad]
    rw [← hcompG]
    have hc : (FallBadᶜ.card : ℝ) + (FallBad.card : ℝ) =
        Fintype.card (Fin (L + 1) → (Fin (2 ^ L) → Fin M)) := by
      exact_mod_cast card_compl_add_card FallBad
    rw [nnratCast_dens, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hFall_dens
    linarith
  -- Step D: Combine Step B and Step C: `(3 / 4) * (9 / 10) = 27 / 40 > 2 / 3`
  have hcard_good1 : (27 / 40 : ℝ) * Fintype.card Ω1 ≤ (good1.card : ℝ) := by
    let mapped := (goodH.sigma fun hf =>
        univ.filter fun gf : Fin (L + 1) → (Fin (2 ^ L) → Fin M) =>
          ¬ Set.InjOn (gf ℓ) (Aof hf : Set (Fin (2 ^ L)))).map
      ⟨fun p => (p.1, p.2), fun p q h => by
        cases p; cases q
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl⟩
    have hsub_sigma : mapped ⊆ good1 := by
      intro θ hθ
      obtain ⟨⟨hf, gf⟩, hmem, rfl⟩ := mem_map.mp hθ
      have hgf := (mem_filter.mp (mem_sigma.mp hmem).2).2
      exact mem_filter.mpr ⟨mem_univ _, hcoll_implies hf gf hgf⟩
    have h1 : ∑ hf ∈ goodH,
        ((univ.filter fun gf : Fin (L + 1) → (Fin (2 ^ L) → Fin M) =>
          ¬ Set.InjOn (gf ℓ) (Aof hf : Set (Fin (2 ^ L)))).card : ℝ) ≤ (good1.card : ℝ) := by
      have := card_le_card hsub_sigma
      rw [card_map, card_sigma] at this
      exact_mod_cast this
    have h2 : (goodH.card : ℝ) *
        ((9 / 10 : ℝ) * Fintype.card (Fin (L + 1) → (Fin (2 ^ L) → Fin M))) ≤
        (good1.card : ℝ) := by
      calc _ = ∑ _hf ∈ goodH,
            ((9 / 10 : ℝ) * Fintype.card (Fin (L + 1) → (Fin (2 ^ L) → Fin M))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := (sum_le_sum hcoll_per_h).trans h1
    rw [nnratCast_dens, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hgoodH
    have hΩ1_eq : (Fintype.card Ω1 : ℝ) =
        Fintype.card (Fin (2 ^ L) → Fin (2 ^ L)) *
          Fintype.card (Fin (L + 1) → (Fin (2 ^ L) → Fin M)) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    rw [hΩ1_eq]
    nlinarith [mul_le_mul_of_nonneg_right hgoodH
      (by positivity :
        (0 : ℝ) ≤ (9 / 10 : ℝ) * Fintype.card (Fin (L + 1) → (Fin (2 ^ L) → Fin M)))]
  exact_mod_cast (by linarith : (2 : ℝ) * Fintype.card Ω1 ≤ 3 * good1.card)

/-- **Formalization Note Counterexample 1 (Birthday-Paradox Refutation of Literal `thm:sketch`)**:
For ANY claimed constant `C > 0` in the `O(ε n_Q)` additive error bound of Theorem 3.2
(`main.tex:608`) and ANY confidence `δ ∈ (0, 1)`, there exist valid parameters (`r = 2`,
`k = 4 ≥ r^2`, `ε = 1 / M` with `M = 4 ^ s` counters per level, `n = 2 ^ L` users), an explicit
`CLAVInstance n 2` with `n_{Q,k} = n_{Q,k}^- = 0`, and standard 2-wise independent uniform hash
families (`id` on `Fin n → Fin (2 ^ L)` and `Fin n → Fin M`) such that even after median boosting
over ANY `2 t` independent repetitions with `(8 / 9) ^ t ≤ δ`, the median-boosted Algorithm 4
output exceeds `3 n_{Q,k}^- + C ε n_Q` with probability at least `1 - δ`. -/
theorem thm_sketch_birthday_counterexample (C : ℝ) {δ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ (s : ℕ), ∃ (inst : CLAVInstance (2 ^ (2 * s + 10)) 2),
      let M : ℕ := 4 ^ s
      let L : ℕ := 2 * s + 10
      let ε : ℝ := (M : ℝ)⁻¹
      let Q : Finset (Fin 2) := univ
      let h : (Fin (2 ^ L) → Fin (2 ^ L)) → Fin (2 ^ L) → Fin (2 ^ L) := id
      let g : (Fin (2 ^ L) → Fin M) → Fin (2 ^ L) → Fin M := id
      0 < ε ∧ ε < 1 ∧
      IsPairwiseIndependentHash h ∧ IsPairwiseIndependentHash g ∧
      inst.clavCount Q 4 = 0 ∧
      inst.clavCount Q (4 * (1 - 1 / (2 : ℝ))) = 0 ∧
      inst.queryDistinctUsers Q = 2 ^ L ∧
      ∀ (t : ℕ), (8 / 9 : ℝ) ^ t ≤ δ →
        1 - δ ≤ (dens {ω : Fin (2 * t) →
          (Fin (2 ^ L) → Fin (2 ^ L)) × (Fin (L + 1) → (Fin (2 ^ L) → Fin M)) |
          3 * (inst.clavCount Q (4 * (1 - 1 / (2 : ℝ))) : ℝ) +
            C * ε * (inst.queryDistinctUsers Q : ℝ) <
            inst.medianSketchEstimate 2 4 h g Q t ω} : ℝ) := by
  classical
  set s : ℕ := max 2 (Nat.ceil (max 0 (16 * C)) + 1) with hs_def
  have hs2 : 2 ≤ s := le_max_left _ _
  have hsC : 16 * C < (2 : ℝ) ^ s := by
    have h1 : 16 * C ≤ (Nat.ceil (max 0 (16 * C)) : ℝ) :=
      (le_max_right 0 (16 * C)).trans (Nat.le_ceil _)
    have h2 : Nat.ceil (max 0 (16 * C)) + 1 ≤ s := le_max_right _ _
    have h3 : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self (n := s)
    have h2R : (Nat.ceil (max 0 (16 * C)) : ℝ) + 1 ≤ s := by exact_mod_cast h2
    linarith
  clear_value s
  have hclav4 : (birthdayInst s).clavCount univ 4 = 0 := by
    rw [(birthdayInst s).clavCount_eq_card_qualifyingUsers, card_eq_zero]
    ext i
    simp only [CLAVInstance.mem_qualifyingUsers_iff, notMem_empty, iff_false, not_le]
    rw [(birthdayInst s).aggTime_eq_sum, Fin.sum_univ_two]
    norm_num [birthdayInst]
  have hclav2 : (birthdayInst s).clavCount univ (4 * (1 - 1 / (2 : ℝ))) = 0 := by
    rw [(birthdayInst s).clavCount_eq_card_qualifyingUsers, card_eq_zero]
    ext i
    simp only [CLAVInstance.mem_qualifyingUsers_iff, notMem_empty, iff_false, not_le]
    rw [(birthdayInst s).aggTime_eq_sum, Fin.sum_univ_two]
    norm_num [birthdayInst]
  have hqdu : (birthdayInst s).queryDistinctUsers univ = 2 ^ (2 * s + 10) := by
    rw [(birthdayInst s).queryDistinctUsers_eq_card_queryUsers]
    have hall : (birthdayInst s).queryUsers univ = univ := by
      ext i
      simp only [CLAVInstance.mem_queryUsers_iff, mem_univ, true_and, iff_true]
      exact ⟨0, by norm_num [birthdayInst]⟩
    rw [hall, card_univ, Fintype.card_fin]
  have : Nonempty (Fin (4 ^ s)) := ⟨⟨0, pow_pos (by decide) s⟩⟩
  refine ⟨s, birthdayInst s, ?_, ?_, ?_, ?_, hclav4, hclav2, hqdu, ?_⟩
  · have hMpos : 0 < 4 ^ s := pow_pos (by decide) s
    positivity
  · have hMgt1 : (1 : ℝ) < ((4 ^ s : ℕ) : ℝ) := by
      have : 1 < 4 ^ s := by
        calc 1 < 4 ^ 2 := by decide
          _ ≤ 4 ^ s := Nat.pow_le_pow_right (by decide) hs2
      exact_mod_cast this
    exact inv_lt_one_of_one_lt₀ hMgt1
  · exact (isKWiseIndependentHash_id (X := Fin (2 ^ (2 * s + 10)))
      (Y := Fin (2 ^ (2 * s + 10))) 2).isPairwiseIndependentHash le_rfl
  · exact (isKWiseIndependentHash_id (X := Fin (2 ^ (2 * s + 10)))
      (Y := Fin (4 ^ s)) 2).isPairwiseIndependentHash le_rfl
  · intro t ht
    set L : ℕ := 2 * s + 10
    set M : ℕ := 4 ^ s
    have hB_lt : 3 * ((birthdayInst s).clavCount univ (4 * (1 - 1 / (2 : ℝ))) : ℝ) +
        C * ((M : ℝ)⁻¹) * ((birthdayInst s).queryDistinctUsers univ : ℝ) < (2 : ℝ) ^ (s + 6) := by
      rw [hclav2, hqdu, Nat.cast_zero, mul_zero, zero_add]
      have hM_eq : (M : ℝ) = (2 : ℝ) ^ (2 * s) := by
        change ((4 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ (2 * s)
        push_cast
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have hL_eq : ((2 ^ (2 * s + 10) : ℕ) : ℝ) = 1024 * (2 : ℝ) ^ (2 * s) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
        norm_num
        ring
      have hℓ_eq : (2 : ℝ) ^ (s + 6) = 64 * (2 : ℝ) ^ s := by
        rw [pow_add]
        norm_num
        ring
      rw [hM_eq, hL_eq, hℓ_eq]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
      have hsimp : C * ((2 : ℝ) ^ (2 * s))⁻¹ * (1024 * (2 : ℝ) ^ (2 * s)) = 1024 * C := by
        field_simp [h2pos.ne']
      linarith
    let Ω1 := (Fin (2 ^ L) → Fin (2 ^ L)) × (Fin (L + 1) → (Fin (2 ^ L) → Fin M))
    let good1 : Finset Ω1 := univ.filter fun θ =>
      (2 : ℝ) ^ (s + 6) ≤ (birthdayInst s).sketchEstimate 2 4 θ.1 θ.2 univ
    have hgood1 : 2 * Fintype.card Ω1 ≤ 3 * good1.card := birthdayInst_single_copy_ge s hs2
    have hmaj := Cslib.card_filter_card_filter_le_le good1 hgood1 t
    let goodMed : Finset (Fin (2 * t) → Ω1) := univ.filter fun ω =>
      3 * ((birthdayInst s).clavCount univ (4 * (1 - 1 / (2 : ℝ))) : ℝ) +
        C * ((M : ℝ)⁻¹) * ((birthdayInst s).queryDistinctUsers univ : ℝ) <
        (birthdayInst s).medianSketchEstimate 2 4 id id univ t ω
    have hcompl_sub : goodMedᶜ ⊆ univ.filter fun ω : Fin (2 * t) → Ω1 =>
        (univ.filter fun c => ω c ∈ good1).card ≤ t := by
      intro ω hω
      simp only [goodMed, mem_compl, mem_filter, mem_univ, true_and, not_lt] at hω ⊢
      by_contra! hgt
      have hge := Cslib.le_median
        (v := fun c => (birthdayInst s).sketchEstimate 2 4 (ω c).1 (ω c).2 univ)
        (a := (2 : ℝ) ^ (s + 6)) (by
          rw [Fintype.card_fin]
          simpa [good1] using (by omega : 2 * t < 2 * (univ.filter fun c => ω c ∈ good1).card))
      rw [CLAVInstance.medianSketchEstimate_eq] at hω
      simp only [id_eq] at hω
      linarith
    have hbad_dens : (dens goodMedᶜ : ℝ) ≤ (8 / 9 : ℝ) ^ t := by
      have h1 : (dens goodMedᶜ : ℝ) ≤
          (dens (univ.filter fun ω : Fin (2 * t) → Ω1 =>
            (univ.filter fun c => ω c ∈ good1).card ≤ t) : ℝ) := by
        exact_mod_cast dens_le_dens hcompl_sub
      refine h1.trans ?_
      rw [nnratCast_dens, Fintype.card_fun, Fintype.card_fin, div_pow,
        div_le_div_iff₀ (Nat.cast_pos.mpr (pow_pos Fintype.card_pos _)) (by positivity)]
      exact_mod_cast (by linarith :
        (univ.filter fun ω : Fin (2 * t) → Ω1 =>
          (univ.filter fun c => ω c ∈ good1).card ≤ t).card * 9 ^ t ≤
        8 ^ t * Fintype.card Ω1 ^ (2 * t))
    have htot : (dens goodMed : ℝ) + (dens goodMedᶜ : ℝ) = 1 := by
      rw [nnratCast_dens, nnratCast_dens, ← add_div]
      have hc : (goodMed.card : ℝ) + (goodMedᶜ.card : ℝ) = Fintype.card (Fin (2 * t) → Ω1) := by
        exact_mod_cast card_add_card_compl goodMed
      rw [hc, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    change 1 - δ ≤ (dens goodMed : ℝ)
    linarith

/-- **Formalization Note Counterexample 2 (`r = 1` degenerate threshold `r^2 - r = 0`)**:
When `r = 1`, Algorithm 4's threshold `r^2 - r = 0` is satisfied by every zero counter, so even on
the all-zero CLAV instance (`n_{Q,k} = n_{Q,k}^- = n_Q = 0`), Algorithm 4 returns `2 ^ L` for
every hash function pair `(h, g)`. -/
theorem thm_sketch_r_eq_one_counterexample (L M : ℕ) (hM : 1 ≤ M) (k : ℝ) :
    let inst : CLAVInstance (2 ^ L) 1 := ⟨fun _ _ => 0, fun _ _ => le_rfl⟩
    ∀ (h : Fin (2 ^ L) → Fin (2 ^ L)) (g : Fin (L + 1) → Fin (2 ^ L) → Fin M),
      inst.clavCount univ k = (if k ≤ 0 then 2 ^ L else 0) ∧
      inst.queryDistinctUsers univ = 0 ∧
      inst.sketchEstimate 1 k h g univ = (2 : ℝ) ^ L := by
  classical
  intro inst h g
  refine ⟨?_, ?_, ?_⟩
  · rw [inst.clavCount_eq_card_qualifyingUsers]
    split_ifs with hk
    · have hall : inst.qualifyingUsers univ k = univ := by
        ext i; simp [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.aggTime_eq_sum, inst, hk]
      rw [hall, card_univ, Fintype.card_fin]
    · have hemp : inst.qualifyingUsers univ k = ∅ := by
        ext i; simp [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.aggTime_eq_sum, inst, hk]
      rw [hemp, card_empty]
  · rw [inst.queryDistinctUsers_eq_card_queryUsers, card_eq_zero]
    ext i
    simp [CLAVInstance.mem_queryUsers_iff, inst]
  · refine le_antisymm (inst.sketchEstimate_le_two_pow 1 k h g univ) ?_
    have hge := inst.two_pow_le_sketchEstimate_of_mergedSketch (Q := univ) (r := 1) (k := k) h g
      (ℓ := Fin.last L) (b := ⟨0, hM⟩) (by norm_num)
    simpa [Fin.val_last] using hge

end Papers.arxiv_2601_09489
