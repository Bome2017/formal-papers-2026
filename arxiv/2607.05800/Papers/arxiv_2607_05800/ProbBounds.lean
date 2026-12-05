module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.ArithModel
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Randomness Probability, Expectation, Resampling, and Binary Search

This module provides the probability, expected-cost, resampling, Las Vegas, and adaptive
binary-search lemmas over finite uniform randomness spaces `Ω` used by the randomized linear
algebra routines in `arXiv:2607.05800`:

- `failProb`, `successProb`, `expectedCost`, union bounds, product pullbacks, and good/bad event
  cost splitting (`expectedCost_split`);
- `cappedResample` (zero-error preservation, geometric failure decay `η ^ R`, false-positive union
  bound `R * δ`, and uniform expected cost `C / (1 - η)` independent of the cap `R`);
- `lasVegasExpectedCost` (unbounded geometric series bound `C / (1 - η)` via
  `tsum_geometric_of_lt_one`);
- `binarySearchRankM` (adaptive `Nat.log 2 m + 1`-step binary search over `0..m` with
  independent randomness slots and exact union bound along the true trajectory).
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM BigOperators

/-! ### Finite-randomness probability and expected cost -/

/-- Fraction of random outcomes in a finite nonempty space `Ω` where predicate `P` fails. -/
noncomputable def failProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((@Finset.filter _ (fun ω : Ω => ¬ P ω) (fun ω => Classical.propDecidable (¬ P ω))
    Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Fraction of random outcomes in `Ω` where predicate `P` holds. -/
noncomputable def successProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((@Finset.filter _ (fun ω : Ω => P ω) (fun ω => Classical.propDecidable (P ω))
    Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Explicit card-over-card formula for `failProb` under any `DecidablePred`. -/
theorem failProb_eq_card_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    failProb P = ((Finset.univ.filter fun ω => ¬ P ω).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold failProb
  congr 1; apply congrArg Nat.cast; apply congrArg Finset.card
  ext ω; simp

/-- Explicit card-over-card formula for `successProb` under any `DecidablePred`. -/
theorem successProb_eq_card_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    successProb P = ((Finset.univ.filter fun ω => P ω).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold successProb
  congr 1; apply congrArg Nat.cast; apply congrArg Finset.card
  ext ω; simp

private theorem failProb_eq_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    failProb P = ((Finset.univ.filter fun ω : Ω => ¬ P ω).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold failProb
  congr 1; apply congrArg Nat.cast; apply congrArg Finset.card
  ext ω; simp

private theorem successProb_eq_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    successProb P = ((Finset.univ.filter fun ω : Ω => P ω).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold successProb
  congr 1; apply congrArg Nat.cast; apply congrArg Finset.card
  ext ω; simp

/-- `successProb P = failProb (fun x => ¬ P x)`. -/
theorem successProb_eq_failProb_not {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    successProb P = failProb (fun x => ¬ P x) := by
  classical
  rw [successProb_eq_div, failProb_eq_div]
  congr 1; apply congrArg Nat.cast; apply congrArg Finset.card
  ext ω; simp

/-- Expected weighted query cost of a randomized `FreeM Q` algorithm over finite uniform `Ω`. -/
noncomputable def expectedCost {Ω : Type*} [Fintype Ω] {Q : Type → Type*} {α : Type}
    (alg : Ω → FreeM Q α) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) : ℝ :=
  (∑ ω : Ω, (((alg ω).cost oracle weight : ℕ) : ℝ)) / (Fintype.card Ω : ℝ)

/-- `failProb P` is nonnegative. -/
theorem failProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ failProb P := by
  classical
  unfold failProb
  positivity

/-- `successProb P` is nonnegative. -/
theorem successProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ successProb P := by
  classical
  unfold successProb
  positivity

/-- `successProb P + failProb P = 1` on any nonempty finite space `Ω`. -/
theorem successProb_add_failProb {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    successProb P + failProb P = 1 := by
  classical
  rw [successProb_eq_div, failProb_eq_div]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [← add_div]
  have hcard : (Finset.univ.filter fun ω : Ω => P ω).card +
      (Finset.univ.filter fun ω : Ω => ¬ P ω).card = Fintype.card Ω := by
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) P
  have hcast : ((Finset.univ.filter fun ω : Ω => P ω).card : ℝ) +
      ((Finset.univ.filter fun ω : Ω => ¬ P ω).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hcard
  rw [hcast, div_self hpos.ne']

/-- `failProb P ≤ 1` on any nonempty finite space `Ω`. -/
theorem failProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    failProb P ≤ 1 := by
  linarith [successProb_nonneg P, successProb_add_failProb P]

/-- `successProb P = 1 - failProb P`. -/
theorem successProb_eq_one_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    successProb P = 1 - failProb P := by
  linarith [successProb_add_failProb P]

/-- Monotonicity: if `P ω → Q ω` everywhere, then `failProb Q ≤ failProb P`. -/
theorem failProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    failProb Q ≤ failProb P := by
  classical
  unfold failProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact fun hp => hω (h ω hp)

/-- Union bound for two events. -/
theorem failProb_and_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    failProb (fun ω => P ω ∧ Q ω) ≤ failProb P + failProb Q := by
  classical
  rw [failProb_eq_div, failProb_eq_div, failProb_eq_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun ω : Ω => ¬ (P ω ∧ Q ω)) ⊆
      (Finset.univ.filter fun ω : Ω => ¬ P ω) ∪ (Finset.univ.filter fun ω : Ω => ¬ Q ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, Finset.mem_union] at hω ⊢
    exact hω
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Union bound over a finite index set `s`. -/
theorem failProb_forall_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (P : ι → Ω → Prop) :
    failProb (fun ω => ∀ i ∈ s, P i ω) ≤ ∑ i ∈ s, failProb (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty]
      unfold failProb
      simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have heq : (fun ω => ∀ i ∈ insert a t, P i ω) =
          (fun ω => P a ω ∧ ∀ i ∈ t, P i ω) := by
        funext ω
        simp only [Finset.mem_insert, forall_eq_or_imp]
      rw [heq]
      exact (failProb_and_le (P a) (fun ω => ∀ i ∈ t, P i ω)).trans (add_le_add le_rfl ih)

/-- Pulling back an event along the first projection of a product space preserves `failProb`. -/
theorem failProb_prod_left {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (P : Ω₁ → Prop) :
    failProb (fun ω : Ω₁ × Ω₂ => P ω.1) = failProb P := by
  classical
  rw [failProb_eq_div, failProb_eq_div]
  have hfilt : (Finset.univ.filter fun ω : Ω₁ × Ω₂ => ¬ P ω.1) =
      (Finset.univ.filter fun ω₁ : Ω₁ => ¬ P ω₁) ×ˢ (Finset.univ : Finset Ω₂) := by
    ext ⟨a, b⟩
    simp
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hpos : (Fintype.card Ω₂ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Ω₂)).ne'
  push_cast
  exact mul_div_mul_right _ _ hpos

/-- Pulling back an event along the second projection of a product space preserves `failProb`. -/
theorem failProb_prod_right {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁]
    (P : Ω₂ → Prop) :
    failProb (fun ω : Ω₁ × Ω₂ => P ω.2) = failProb P := by
  classical
  rw [failProb_eq_div, failProb_eq_div]
  have hfilt : (Finset.univ.filter fun ω : Ω₁ × Ω₂ => ¬ P ω.2) =
      (Finset.univ : Finset Ω₁) ×ˢ (Finset.univ.filter fun ω₂ : Ω₂ => ¬ P ω₂) := by
    ext ⟨a, b⟩
    simp
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hpos : (Fintype.card Ω₁ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Ω₁)).ne'
  push_cast
  exact mul_div_mul_left _ _ hpos

/-- `expectedCost` is nonnegative. -/
theorem expectedCost_nonneg {Ω : Type*} [Fintype Ω] {Q : Type → Type*} {α : Type}
    (alg : Ω → FreeM Q α) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) :
    0 ≤ expectedCost alg oracle weight := by
  unfold expectedCost
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg (Fintype.card Ω))

/-- Pointwise cost bound implies expected cost bound. -/
theorem expectedCost_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {Q : Type → Type*} {α : Type}
    (alg : Ω → FreeM Q α) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (B : ℝ)
    (hB : ∀ ω, (((alg ω).cost oracle weight : ℕ) : ℝ) ≤ B) :
    expectedCost alg oracle weight ≤ B := by
  unfold expectedCost
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [div_le_iff₀ hpos]
  calc ∑ ω : Ω, (((alg ω).cost oracle weight : ℕ) : ℝ)
      ≤ ∑ _ω : Ω, B := Finset.sum_le_sum fun ω _ => hB ω
    _ = B * (Fintype.card Ω : ℝ) := by simp [mul_comm]

/-- Split expected cost by a good event `G`: if cost is `≤ C_good` on `G` and `≤ C_bad`
everywhere, then `expectedCost ≤ C_good + failProb G * C_bad`. -/
theorem expectedCost_split {Ω : Type*} [Fintype Ω] [Nonempty Ω] {Q : Type → Type*} {α : Type}
    (alg : Ω → FreeM Q α) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (G : Ω → Prop) (C_good C_bad : ℝ)
    (hCg : 0 ≤ C_good) (hgood : ∀ ω, G ω → (((alg ω).cost oracle weight : ℕ) : ℝ) ≤ C_good)
    (hbad : ∀ ω, (((alg ω).cost oracle weight : ℕ) : ℝ) ≤ C_bad) :
    expectedCost alg oracle weight ≤ C_good + failProb G * C_bad := by
  classical
  rw [failProb_eq_div]
  unfold expectedCost
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [div_le_iff₀ hpos]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Ω)) G]
  have h1 : ∑ ω ∈ Finset.univ.filter G, (((alg ω).cost oracle weight : ℕ) : ℝ) ≤
      ((Finset.univ.filter G).card : ℝ) * C_good := by
    calc _ ≤ ∑ _ω ∈ Finset.univ.filter G, C_good :=
          Finset.sum_le_sum fun ω hω => hgood ω (Finset.mem_filter.mp hω).2
      _ = ((Finset.univ.filter G).card : ℝ) * C_good := by simp
  have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ G ω), (((alg ω).cost oracle weight : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun ω => ¬ G ω).card : ℝ) * C_bad := by
    calc _ ≤ ∑ _ω ∈ Finset.univ.filter (fun ω => ¬ G ω), C_bad :=
          Finset.sum_le_sum fun ω _ => hbad ω
      _ = ((Finset.univ.filter fun ω => ¬ G ω).card : ℝ) * C_bad := by simp
  have hcard : ((Finset.univ.filter G).card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _)
  have h1' : ((Finset.univ.filter G).card : ℝ) * C_good ≤ C_good * (Fintype.card Ω : ℝ) := by
    nlinarith
  have hmul : (C_good + ((Finset.univ.filter fun ω => ¬ G ω).card : ℝ) / (Fintype.card Ω : ℝ) *
      C_bad) * (Fintype.card Ω : ℝ) =
      C_good * (Fintype.card Ω : ℝ) + ((Finset.univ.filter fun ω => ¬ G ω).card : ℝ) * C_bad := by
    field_simp [hpos.ne']
  rw [hmul]
  linarith

/-- Linearity of `expectedCost` over sequential monadic composition on a shared sample space. -/
theorem expectedCost_bind {Ω : Type*} [Fintype Ω] {Q : Type → Type*} {α β : Type}
    (alg₁ : Ω → FreeM Q α) (alg₂ : Ω → α → FreeM Q β)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ) :
    expectedCost (fun ω => alg₁ ω >>= alg₂ ω) oracle weight =
      expectedCost alg₁ oracle weight +
        expectedCost (fun ω => alg₂ ω ((alg₁ ω).eval oracle)) oracle weight := by
  unfold expectedCost
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [cost_bind, Nat.cast_add]

/-- Pulling back a randomized algorithm along `Prod.fst` preserves `expectedCost`. -/
theorem expectedCost_prod_left {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    {Q : Type → Type*} {α : Type}
    (alg : Ω₁ → FreeM Q α) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) :
    expectedCost (fun ω : Ω₁ × Ω₂ => alg ω.1) oracle weight =
      expectedCost alg oracle weight := by
  unfold expectedCost
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm (Fintype.card Ω₂ : ℝ)]
  have hpos : (Fintype.card Ω₂ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Ω₂)).ne'
  push_cast
  exact mul_div_mul_right _ _ hpos

/-- Pulling back a randomized algorithm along `Prod.snd` preserves `expectedCost`. -/
theorem expectedCost_prod_right {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁]
    {Q : Type → Type*} {α : Type}
    (alg : Ω₂ → FreeM Q α) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) :
    expectedCost (fun ω : Ω₁ × Ω₂ => alg ω.2) oracle weight =
      expectedCost alg oracle weight := by
  unfold expectedCost
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card Ω₁ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Ω₁)).ne'
  push_cast
  exact mul_div_mul_left _ _ hpos

/-! ### Capped geometric resampling and unbounded Las Vegas expected cost -/

/-- Run up to `R` independent trials of `trial : Ω → FreeM Q (Option α)`, stopping at the first
`some x` result. -/
def cappedResample {Ω : Type*} {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) : (R : ℕ) → (Fin R → Ω) → FreeM Q (Option α)
  | 0, _ => pure none
  | R + 1, ω => do
      match ← trial (ω 0) with
      | some x => pure (some x)
      | none => cappedResample trial R (Fin.tail ω)

/-- Zero-error soundness preservation: if every `some x` output of `trial` satisfies `P x`, so does
`cappedResample trial R`. -/
theorem cappedResample_sound {Ω : Type*} {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) (oracle : {ι : Type} → Q ι → ι)
    (P : α → Prop)
    (hsound : ∀ ω x, (trial ω).eval oracle = some x → P x) :
    ∀ (R : ℕ) (ω : Fin R → Ω) (x : α),
      (cappedResample trial R ω).eval oracle = some x → P x
  | 0, _, _, h => by simp [cappedResample] at h
  | R + 1, ω, x, h => by
      simp only [cappedResample, eval_bind] at h
      cases ht : (trial (ω 0)).eval oracle with
      | none =>
          rw [ht] at h
          exact cappedResample_sound trial oracle P hsound R (Fin.tail ω) x h
      | some y =>
          rw [ht] at h
          simp only [eval_pure, Option.some.injEq] at h
          subst h
          exact hsound (ω 0) y ht

private def finSuccFunEquiv {Ω : Type*} (R : ℕ) : (Fin (R + 1) → Ω) ≃ Ω × (Fin R → Ω) where
  toFun ω := (ω 0, Fin.tail ω)
  invFun p := Fin.cons p.1 p.2
  left_inv ω := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by ext <;> rfl

/-- Failure probability of `cappedResample trial R` decays geometrically as `η ^ R`. -/
theorem cappedResample_failProb_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) (oracle : {ι : Type} → Q ι → ι) {η : ℝ}
    (hη : failProb (fun ω => ((trial ω).eval oracle).isSome) ≤ η) :
    ∀ R : ℕ,
      failProb (fun ω : Fin R → Ω => ((cappedResample trial R ω).eval oracle).isSome) ≤ η ^ R
  | 0 => by
      simp only [pow_zero]
      exact failProb_le_one _
  | R + 1 => by
      classical
      have hη0 : 0 ≤ η := (failProb_nonneg _).trans hη
      have ih := cappedResample_failProb_le trial oracle hη R
      have hcard_eq : (Finset.univ.filter fun ω : Fin (R + 1) → Ω =>
          ¬ ((cappedResample trial (R + 1) ω).eval oracle).isSome).card =
          (Finset.univ.filter fun ω₀ : Ω => ¬ ((trial ω₀).eval oracle).isSome).card *
          (Finset.univ.filter fun ω' : Fin R → Ω =>
            ¬ ((cappedResample trial R ω').eval oracle).isSome).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun ω _ => finSuccFunEquiv R ω) ?_ ?_ ?_
        · intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            finSuccFunEquiv, Equiv.coe_fn_mk] at hω ⊢
          simp only [cappedResample, eval_bind] at hω
          cases ht : (trial (ω 0)).eval oracle with
          | some y =>
              rw [ht] at hω; simp at hω
          | none =>
              rw [ht] at hω
              exact ⟨by simp, hω⟩
        · intro a _ b _ hab
          exact (finSuccFunEquiv R).injective hab
        · intro p hp
          refine ⟨(finSuccFunEquiv R).symm p, ?_, (finSuccFunEquiv R).apply_symm_apply p⟩
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp only [cappedResample, eval_bind, finSuccFunEquiv, Equiv.coe_fn_symm_mk,
            Fin.cons_zero, Fin.tail_cons]
          cases ht : (trial p.1).eval oracle with
          | some y =>
              have := hp.1
              simp [ht] at this
          | none =>
              exact hp.2
      rw [failProb_eq_div] at hη ih ⊢
      rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, pow_succ']
      rw [Fintype.card_fun, Fintype.card_fin] at ih
      push_cast at ih ⊢
      rw [mul_div_mul_comm, pow_succ']
      exact mul_le_mul hη ih (by positivity) hη0

/-- False-positive union bound: if one trial returns `isSome` with probability at most `δ`, then
`cappedResample trial R` returns `isSome` with probability at most `R * δ`. -/
theorem cappedResample_acceptProb_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) (oracle : {ι : Type} → Q ι → ι) {δ : ℝ}
    (hδ : successProb (fun ω => ((trial ω).eval oracle).isSome) ≤ δ) :
    ∀ R : ℕ,
      successProb (fun ω : Fin R → Ω => ((cappedResample trial R ω).eval oracle).isSome) ≤
        (R : ℝ) * δ := by
  intro R
  have hsub : ∀ ω : Fin R → Ω,
      ((cappedResample trial R ω).eval oracle).isSome →
        ∃ i : Fin R, ((trial (ω i)).eval oracle).isSome := by
    induction R with
    | zero => intro ω h; simp [cappedResample] at h
    | succ R ih =>
        intro ω h
        simp only [cappedResample, eval_bind] at h
        cases ht : (trial (ω 0)).eval oracle with
        | some y => exact ⟨0, by simp [ht]⟩
        | none =>
            rw [ht] at h
            obtain ⟨i, hi⟩ := ih (Fin.tail ω) h
            exact ⟨i.succ, hi⟩
  have hfail := failProb_forall_le (Ω := Fin R → Ω) Finset.univ
    (fun (i : Fin R) (ω : Fin R → Ω) => ¬ ((trial (ω i)).eval oracle).isSome)
  rw [successProb_eq_failProb_not]
  have hmono : failProb (fun ω : Fin R → Ω =>
      ¬ ((cappedResample trial R ω).eval oracle).isSome) ≤
      failProb (fun ω : Fin R → Ω =>
        ∀ i ∈ (Finset.univ : Finset (Fin R)), ¬ ((trial (ω i)).eval oracle).isSome) := by
    apply failProb_mono
    intro ω hall hsome
    obtain ⟨i, hi⟩ := hsub ω hsome
    exact hall i (Finset.mem_univ i) hi
  refine hmono.trans (hfail.trans ?_)
  have heach : ∀ i : Fin R,
      failProb (fun ω : Fin R → Ω => ¬ ((trial (ω i)).eval oracle).isSome) ≤ δ := by
    intro i
    rw [← successProb_eq_failProb_not]
    have hproj : successProb (fun ω : Fin R → Ω => ((trial (ω i)).eval oracle).isSome) =
        successProb (fun ω₀ : Ω => ((trial ω₀).eval oracle).isSome) := by
      classical
      rw [successProb_eq_div, successProb_eq_div]
      let e : (Fin R → Ω) ≃ Ω × ({j : Fin R // j ≠ i} → Ω) :=
        { toFun := fun ω => (ω i, fun j => ω j.1)
          invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
          left_inv := fun ω => by funext j; by_cases h : j = i <;> simp [h]
          right_inv := fun ⟨a, b⟩ => by
            ext
            · simp
            · rename_i j; simp [j.2] }
      have hcard : (Finset.univ.filter fun ω : Fin R → Ω =>
          ((trial (ω i)).eval oracle).isSome).card =
          (Finset.univ.filter fun ω₀ : Ω => ((trial ω₀).eval oracle).isSome).card *
          Fintype.card ({j : Fin R // j ≠ i} → Ω) := by
        rw [← Finset.card_univ, ← Finset.card_product]
        refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
        · intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, e,
            Equiv.coe_fn_mk] at hω ⊢
          exact ⟨hω, trivial⟩
        · intro a _ b _ hab; exact e.injective hab
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simpa [e] using hp.1
      have htot : Fintype.card (Fin R → Ω) =
          Fintype.card Ω * Fintype.card ({j : Fin R // j ≠ i} → Ω) := by
        simpa [Fintype.card_prod] using Fintype.card_congr e
      rw [hcard, htot]
      have hpos : (Fintype.card ({j : Fin R // j ≠ i} → Ω) : ℝ) ≠ 0 := by
        have : Nonempty ({j : Fin R // j ≠ i} → Ω) := ⟨fun _ => Classical.arbitrary Ω⟩
        exact_mod_cast (Fintype.card_pos (α := {j : Fin R // j ≠ i} → Ω)).ne'
      push_cast
      exact mul_div_mul_right _ _ hpos
    rw [hproj]
    exact hδ
  calc ∑ i : Fin R, failProb (fun ω : Fin R → Ω => ¬ ((trial (ω i)).eval oracle).isSome)
      ≤ ∑ _i : Fin R, δ := Finset.sum_le_sum fun i _ => heach i
    _ = (R : ℝ) * δ := by simp

/-- Expected cost of `cappedResample trial R` is bounded uniformly by `C / (1 - η)` independent of
the cap `R`, whenever one trial has expected cost `≤ C` and failure probability `≤ η < 1`. -/
theorem cappedResample_expectedCost_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) {C η : ℝ}
    (hC : expectedCost trial oracle weight ≤ C)
    (hη : failProb (fun ω => ((trial ω).eval oracle).isSome) ≤ η) (hη1 : η < 1) :
    ∀ R : ℕ, expectedCost (cappedResample trial R) oracle weight ≤ C / (1 - η) := by
  have hC0 : 0 ≤ C := (expectedCost_nonneg trial oracle weight).trans hC
  have hη0 : 0 ≤ η := (failProb_nonneg _).trans hη
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  intro R
  induction R with
  | zero =>
      have hz : expectedCost (cappedResample trial 0) oracle weight = 0 := by
        unfold expectedCost cappedResample
        simp
      rw [hz]
      exact div_nonneg hC0 h1m.le
  | succ R ih =>
      classical
      have hstep : expectedCost (cappedResample trial (R + 1)) oracle weight =
          expectedCost trial oracle weight +
            failProb (fun ω => ((trial ω).eval oracle).isSome) *
              expectedCost (cappedResample trial R) oracle weight := by
        unfold expectedCost
        rw [failProb_eq_div]
        have hsum : ∑ ω : Fin (R + 1) → Ω,
            (((cappedResample trial (R + 1) ω).cost oracle weight : ℕ) : ℝ) =
            ∑ p : Ω × (Fin R → Ω),
              ((((trial p.1).cost oracle weight : ℕ) : ℝ) +
                if ((trial p.1).eval oracle).isSome then 0
                else (((cappedResample trial R p.2).cost oracle weight : ℕ) : ℝ)) := by
          refine Fintype.sum_equiv (finSuccFunEquiv R) _ _ fun ω => ?_
          simp only [cappedResample, cost_bind, finSuccFunEquiv, Equiv.coe_fn_mk, Nat.cast_add]
          congr 1
          rcases Option.eq_none_or_eq_some ((trial (ω 0)).eval oracle) with h | ⟨x, h⟩ <;>
            simp [h]
        rw [hsum, Fintype.sum_prod_type]
        simp_rw [Finset.sum_add_distrib]
        have hcardR : (Fintype.card (Fin (R + 1) → Ω) : ℝ) =
            (Fintype.card Ω : ℝ) * (Fintype.card (Fin R → Ω) : ℝ) := by
          have := Fintype.card_congr (finSuccFunEquiv (Ω := Ω) R)
          rw [Fintype.card_prod] at this
          exact_mod_cast this
        have hpos2 : (Fintype.card (Fin R → Ω) : ℝ) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := Fin R → Ω)).ne'
        have hpart1 : (∑ a : Ω, ∑ _b : Fin R → Ω, (((trial a).cost oracle weight : ℕ) : ℝ)) =
            (∑ a : Ω, (((trial a).cost oracle weight : ℕ) : ℝ)) *
              (Fintype.card (Fin R → Ω) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul, mul_comm]
        have hpart2 : (∑ a : Ω, ∑ b : Fin R → Ω,
              if ((trial a).eval oracle).isSome then (0 : ℝ)
              else (((cappedResample trial R b).cost oracle weight : ℕ) : ℝ)) =
            ((Finset.univ.filter fun a : Ω => ¬ ((trial a).eval oracle).isSome).card : ℝ) *
              (∑ b : Fin R → Ω, (((cappedResample trial R b).cost oracle weight : ℕ) : ℝ)) := by
          trans ∑ a : Ω, if ((trial a).eval oracle).isSome then (0 : ℝ)
              else ∑ b : Fin R → Ω, (((cappedResample trial R b).cost oracle weight : ℕ) : ℝ)
          · refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> simp
          · rw [← Finset.sum_filter_not_add_sum_filter (Finset.univ : Finset Ω)
              (fun a => ((trial a).eval oracle).isSome)]
            have h0 : ∑ a ∈ Finset.univ.filter (fun a => ((trial a).eval oracle).isSome),
                (if ((trial a).eval oracle).isSome then (0 : ℝ)
                else ∑ b : Fin R → Ω,
                  (((cappedResample trial R b).cost oracle weight : ℕ) : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              rw [ite_eq_left (Finset.mem_filter.mp ha).2]
            rw [h0, add_zero]
            trans ∑ _a ∈ Finset.univ.filter (fun a => ¬ ((trial a).eval oracle).isSome),
                ∑ b : Fin R → Ω, (((cappedResample trial R b).cost oracle weight : ℕ) : ℝ)
            · refine Finset.sum_congr rfl fun a ha => ?_
              rw [ite_eq_right (Finset.mem_filter.mp ha).2]
            · simp
        rw [hpart1, hpart2, hcardR, add_div, mul_div_mul_right _ _ hpos2, mul_div_mul_comm]
      rw [hstep]
      have hmul : failProb (fun ω => ((trial ω).eval oracle).isSome) *
          expectedCost (cappedResample trial R) oracle weight ≤ η * (C / (1 - η)) :=
        mul_le_mul hη ih (expectedCost_nonneg _ _ _) hη0
      have hident : C + η * (C / (1 - η)) = C / (1 - η) := by
        field_simp [h1m.ne']
        ring
      linarith

/-- Expected cost of unbounded geometric resampling of a verified Las Vegas trial:
`∑'_{k=0}^∞ (failProb)^k * expectedCost(trial)`. -/
noncomputable def lasVegasExpectedCost {Ω : Type*} [Fintype Ω]
    {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) : ℝ :=
  ∑' k : ℕ, (failProb (fun ω => ((trial ω).eval oracle).isSome)) ^ k *
    expectedCost trial oracle weight

/-- Unbounded Las Vegas geometric resampling terminates with probability `1` and has expected cost
at most `C / (1 - η)` whenever `expectedCost trial ≤ C` and `failProb ≤ η < 1`. -/
theorem lasVegasExpectedCost_le {Ω : Type*} [Fintype Ω]
    {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) {C η : ℝ}
    (hC : expectedCost trial oracle weight ≤ C)
    (hη : failProb (fun ω => ((trial ω).eval oracle).isSome) ≤ η) (hη1 : η < 1) :
    lasVegasExpectedCost trial oracle weight ≤ C / (1 - η) := by
  set p := failProb (fun ω => ((trial ω).eval oracle).isSome)
  have hp0 : 0 ≤ p := failProb_nonneg _
  have hp1 : p < 1 := lt_of_le_of_lt hη hη1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  unfold lasVegasExpectedCost
  rw [tsum_mul_right, tsum_geometric_of_lt_one hp0 hp1]
  have hinv : (1 - p)⁻¹ ≤ (1 - η)⁻¹ := by
    rw [inv_le_inv₀ h1p h1η]
    linarith
  have hC0 : 0 ≤ C := (expectedCost_nonneg _ _ _).trans hC
  calc (1 - p)⁻¹ * expectedCost trial oracle weight
      ≤ (1 - η)⁻¹ * C := mul_le_mul hinv hC (expectedCost_nonneg _ _ _) (inv_nonneg.mpr h1η.le)
    _ = C / (1 - η) := by ring

/-! ### Adaptive binary search over `0..m` with independent oracle randomness -/

/-- Recursive binary search loop maintaining invariant `lo ≤ target ≤ hi`, consuming `steps`
independent randomness slots to invoke `test r ω` for the predicate `r ≤ target`. -/
def binarySearchLoop {Ω : Type*} {Q : Type → Type*}
    (test : ℕ → Ω → FreeM Q Bool) :
    (steps : ℕ) → ℕ → ℕ → (Fin steps → Ω) → FreeM Q ℕ
  | 0, lo, _, _ => pure lo
  | steps + 1, lo, hi, ω =>
      if lo < hi then do
        let mid := (lo + hi + 1) / 2
        let ok ← test mid (ω 0)
        if ok then
          binarySearchLoop test steps mid hi (Fin.tail ω)
        else
          binarySearchLoop test steps lo (mid - 1) (Fin.tail ω)
      else
        pure lo

/-- Deterministic midpoint queried at step `j` along the true-answer trajectory for `target`. -/
def binarySearchTrace (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi => (lo + hi + 1) / 2
  | j + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi + 1) / 2
        if mid ≤ target then
          binarySearchTrace target j mid hi
        else
          binarySearchTrace target j lo (mid - 1)
      else
        lo

/-- Deterministic active flag: whether step `j` still has `lo < hi` along the true trajectory. -/
def binarySearchActive (target : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, lo, hi => lo < hi
  | j + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi + 1) / 2
        if mid ≤ target then
          binarySearchActive target j mid hi
        else
          binarySearchActive target j lo (mid - 1)
      else
        False

/-- If every active step `j` along the deterministic true trajectory gets the exact answer
`decide (r_j ≤ target)`, and `hi - lo < 2 ^ steps`, then `binarySearchLoop` returns `target`. -/
theorem eval_binarySearchLoop_eq {Ω : Type*} {Q : Type → Type*}
    (test : ℕ → Ω → FreeM Q Bool) (oracle : {ι : Type} → Q ι → ι)
    (target : ℕ) :
    ∀ (steps lo hi : ℕ) (ω : Fin steps → Ω),
      lo ≤ target → target ≤ hi → hi - lo < 2 ^ steps →
      (∀ j : Fin steps, binarySearchActive target j.1 lo hi →
        (test (binarySearchTrace target j.1 lo hi) (ω j)).eval oracle =
          decide (binarySearchTrace target j.1 lo hi ≤ target)) →
      (binarySearchLoop test steps lo hi ω).eval oracle = target
  | 0, lo, hi, _, hlo, hhi, hspan, _ => by
      simp only [pow_zero] at hspan
      simp only [binarySearchLoop, eval_pure]
      omega
  | steps + 1, lo, hi, ω, hlo, hhi, hspan, hgood => by
      by_cases hlt : lo < hi
      · simp only [binarySearchLoop, ite_eq_left hlt, eval_bind]
        set mid := (lo + hi + 1) / 2 with hmid_def
        have hact0 : binarySearchActive target 0 lo hi := hlt
        have h0 := hgood 0 hact0
        simp only [Fin.val_zero, binarySearchTrace, ← hmid_def] at h0
        rw [h0]
        by_cases hmid : mid ≤ target
        · simp only [decide_eq_true hmid, ↓reduceIte]
          apply eval_binarySearchLoop_eq test oracle target steps mid hi (Fin.tail ω) hmid hhi
          · rw [pow_succ'] at hspan; omega
          · intro j hj
            have hact : binarySearchActive target j.succ.1 lo hi := by
              simpa only [Fin.val_succ, binarySearchActive, ite_eq_left hlt, ← hmid_def,
                ite_eq_left hmid] using hj
            have htr : binarySearchTrace target j.succ.1 lo hi =
                binarySearchTrace target j.1 mid hi := by
              simp only [Fin.val_succ, binarySearchTrace, ite_eq_left hlt, ← hmid_def,
                ite_eq_left hmid]
            simpa only [htr, Fin.tail] using hgood j.succ hact
        · simp only [decide_eq_false hmid, Bool.false_eq_true, ↓reduceIte]
          apply eval_binarySearchLoop_eq test oracle target steps lo (mid - 1) (Fin.tail ω) hlo
            (by omega)
          · rw [pow_succ'] at hspan; omega
          · intro j hj
            have hact : binarySearchActive target j.succ.1 lo hi := by
              simpa only [Fin.val_succ, binarySearchActive, ite_eq_left hlt, ← hmid_def,
                ite_eq_right hmid] using hj
            have htr : binarySearchTrace target j.succ.1 lo hi =
                binarySearchTrace target j.1 lo (mid - 1) := by
              simp only [Fin.val_succ, binarySearchTrace, ite_eq_left hlt, ← hmid_def,
                ite_eq_right hmid]
            simpa only [htr, Fin.tail] using hgood j.succ hact
      · simp only [binarySearchLoop, ite_eq_right hlt, eval_pure]
        omega

/-- Every queried value along `binarySearchTrace` lies in `[lo + 1, hi]` whenever active. -/
theorem binarySearchTrace_bounds (target : ℕ) :
    ∀ (j lo hi : ℕ), binarySearchActive target j lo hi →
      lo < binarySearchTrace target j lo hi ∧ binarySearchTrace target j lo hi ≤ hi
  | 0, lo, hi, hact => by
      simp only [binarySearchActive] at hact
      simp only [binarySearchTrace]
      omega
  | j + 1, lo, hi, hact => by
      by_cases hlt : lo < hi
      · simp only [binarySearchActive, ite_eq_left hlt] at hact
        simp only [binarySearchTrace, ite_eq_left hlt]
        set mid := (lo + hi + 1) / 2
        by_cases hmid : mid ≤ target
        · simp only [ite_eq_left hmid] at hact ⊢
          have ⟨h1, h2⟩ := binarySearchTrace_bounds target j mid hi hact
          omega
        · simp only [ite_eq_right hmid] at hact ⊢
          have ⟨h1, h2⟩ := binarySearchTrace_bounds target j lo (mid - 1) hact
          omega
      · simp only [binarySearchActive, ite_eq_right hlt] at hact

/-- Worst-case cost of `binarySearchLoop` is at most `steps * C_step` whenever every query
`test r ω` with `lo < r ≤ hi` has cost at most `C_step`. -/
theorem cost_binarySearchLoop_le {Ω : Type*} {Q : Type → Type*}
    (test : ℕ → Ω → FreeM Q Bool) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (C_step : ℕ) :
    ∀ (steps lo hi : ℕ) (ω : Fin steps → Ω),
      (∀ r ω₀, lo < r → r ≤ hi → (test r ω₀).cost oracle weight ≤ C_step) →
      (binarySearchLoop test steps lo hi ω).cost oracle weight ≤ steps * C_step
  | 0, _, _, _, _ => by simp [binarySearchLoop]
  | steps + 1, lo, hi, ω, hcost => by
      by_cases hlt : lo < hi
      · simp only [binarySearchLoop, ite_eq_left hlt, cost_bind]
        set mid := (lo + hi + 1) / 2
        have h1 : (test mid (ω 0)).cost oracle weight ≤ C_step :=
          hcost mid (ω 0) (by omega) (by omega)
        cases ((test mid (ω 0)).eval oracle) with
        | true =>
            have h2 := cost_binarySearchLoop_le test oracle weight C_step steps mid hi (Fin.tail ω)
              (fun r ω₀ hlo hhi => hcost r ω₀ (by omega) hhi)
            simp only [ite_true]
            rw [Nat.succ_mul]
            omega
        | false =>
            have h2 := cost_binarySearchLoop_le test oracle weight C_step steps lo (mid - 1)
              (Fin.tail ω) (fun r ω₀ hlo hhi => hcost r ω₀ hlo (by omega))
            simp only [Bool.false_eq_true, ite_false]
            rw [Nat.succ_mul]
            omega
      · simp only [binarySearchLoop, ite_eq_right hlt, cost_pure]
        exact Nat.zero_le _

/-- Worst-case real-valued cost bound for `cappedResample`: if every single trial costs at most
`B ≥ 0`, then `cappedResample trial R` costs at most `R * B`. -/
theorem cost_cappedResample_real_le {Ω : Type*} {Q : Type → Type*} {α : Type}
    (trial : Ω → FreeM Q (Option α)) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (htrial : ∀ ω, (((trial ω).cost oracle weight : ℕ) : ℝ) ≤ B) :
    ∀ (R : ℕ) (ω : Fin R → Ω),
      (((cappedResample trial R ω).cost oracle weight : ℕ) : ℝ) ≤ (R : ℝ) * B
  | 0, _ => by simp [cappedResample]
  | R + 1, ω => by
      simp only [cappedResample, cost_bind]
      have h1 := htrial (ω 0)
      cases (trial (ω 0)).eval oracle with
      | some _ =>
          simp only [cost_pure, add_zero]
          have hR1 : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le R)
          nlinarith
      | none =>
          have h2 := cost_cappedResample_real_le trial oracle weight hB htrial R (Fin.tail ω)
          push_cast
          linarith

/-- Adaptive binary search over `0..m` using `Nat.log 2 m + 1` steps. -/
def binarySearchRankM {Ω : Type*} {Q : Type → Type*}
    (test : ℕ → Ω → FreeM Q Bool) (m : ℕ)
    (ω : Fin (Nat.log 2 m + 1) → Ω) : FreeM Q ℕ :=
  binarySearchLoop test (Nat.log 2 m + 1) 0 m ω

/-- Worst-case real-valued cost bound for `binarySearchRankM`: if every predicate query on
`1 ≤ r ≤ m` costs at most `B ≥ 0`, then `binarySearchRankM` costs at most
`(Nat.log 2 m + 1) * B`. -/
theorem cost_binarySearchRankM_real_le {Ω : Type*} {Q : Type → Type*}
    (test : ℕ → Ω → FreeM Q Bool) (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (htest : ∀ r ω₀, 1 ≤ r → r ≤ m → (((test r ω₀).cost oracle weight : ℕ) : ℝ) ≤ B)
    (ω : Fin (Nat.log 2 m + 1) → Ω) :
    (((binarySearchRankM test m ω).cost oracle weight : ℕ) : ℝ) ≤
      ((Nat.log 2 m + 1 : ℕ) : ℝ) * B := by
  have hloop : ∀ (steps lo hi : ℕ) (rs : Fin steps → Ω),
      hi ≤ m →
      (((binarySearchLoop test steps lo hi rs).cost oracle weight : ℕ) : ℝ) ≤
        (steps : ℝ) * B := by
    intro steps
    induction steps with
    | zero => intro lo hi rs _; simp [binarySearchLoop]
    | succ steps ih =>
        intro lo hi rs hhi
        by_cases hlt : lo < hi
        · simp only [binarySearchLoop, ite_eq_left hlt, cost_bind]
          set mid := (lo + hi + 1) / 2
          have h1 := htest mid (rs 0) (by omega) (by omega)
          cases (test mid (rs 0)).eval oracle with
          | true =>
              simp only [ite_true]
              have h2 := ih mid hi (Fin.tail rs) hhi
              push_cast; linarith
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              have h2 := ih lo (mid - 1) (Fin.tail rs) (by omega)
              push_cast; linarith
        · simp only [binarySearchLoop, ite_eq_right hlt, cost_pure, Nat.cast_zero]
          positivity
  exact hloop (Nat.log 2 m + 1) 0 m ω le_rfl

/-- Failure probability of `binarySearchRankM` is at most `(Nat.log 2 m + 1) * η` when every
single predicate test `test r` (`1 ≤ r ≤ m`) has error probability at most `η`. -/
theorem failProb_binarySearchRankM_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Q : Type → Type*}
    (test : ℕ → Ω → FreeM Q Bool) (oracle : {ι : Type} → Q ι → ι)
    (m target : ℕ) (htarget : target ≤ m) {η : ℝ} (hη0 : 0 ≤ η)
    (hstep : ∀ r, 1 ≤ r → r ≤ m →
      failProb (fun ω₀ : Ω => (test r ω₀).eval oracle = decide (r ≤ target)) ≤ η) :
    failProb (fun ω : Fin (Nat.log 2 m + 1) → Ω =>
        (binarySearchRankM test m ω).eval oracle = target) ≤
      ((Nat.log 2 m + 1 : ℕ) : ℝ) * η := by
  set K := Nat.log 2 m + 1
  have hspan : m - 0 < 2 ^ K := by
    rw [Nat.sub_zero]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hmono : failProb (fun ω : Fin K → Ω =>
      (binarySearchRankM test m ω).eval oracle = target) ≤
      failProb (fun ω : Fin K → Ω =>
        ∀ j ∈ (Finset.univ : Finset (Fin K)),
          binarySearchActive target j.1 0 m →
            (test (binarySearchTrace target j.1 0 m) (ω j)).eval oracle =
              decide (binarySearchTrace target j.1 0 m ≤ target)) := by
    apply failProb_mono
    intro ω hgood
    exact eval_binarySearchLoop_eq test oracle target K 0 m ω (Nat.zero_le _) htarget hspan
      fun j hj => hgood j (Finset.mem_univ j) hj
  refine hmono.trans ((failProb_forall_le Finset.univ _).trans ?_)
  have heach : ∀ j : Fin K,
      failProb (fun ω : Fin K → Ω =>
        binarySearchActive target j.1 0 m →
          (test (binarySearchTrace target j.1 0 m) (ω j)).eval oracle =
            decide (binarySearchTrace target j.1 0 m ≤ target)) ≤ η := by
    intro j
    by_cases hact : binarySearchActive target j.1 0 m
    · have ⟨hlo, hhi⟩ := binarySearchTrace_bounds target j.1 0 m hact
      have hproj : failProb (fun ω : Fin K → Ω =>
          binarySearchActive target j.1 0 m →
            (test (binarySearchTrace target j.1 0 m) (ω j)).eval oracle =
              decide (binarySearchTrace target j.1 0 m ≤ target)) =
          failProb (fun ω₀ : Ω =>
            (test (binarySearchTrace target j.1 0 m) ω₀).eval oracle =
              decide (binarySearchTrace target j.1 0 m ≤ target)) := by
        classical
        rw [failProb_eq_div, failProb_eq_div]
        let e : (Fin K → Ω) ≃ Ω × ({i : Fin K // i ≠ j} → Ω) :=
          { toFun := fun ω => (ω j, fun i => ω i.1)
            invFun := fun p i => if h : i = j then p.1 else p.2 ⟨i, h⟩
            left_inv := fun ω => by funext i; by_cases h : i = j <;> simp [h]
            right_inv := fun ⟨a, b⟩ => by
              ext
              · simp
              · rename_i i; simp [i.2] }
        have hcard : (Finset.univ.filter fun ω : Fin K → Ω =>
            ¬ (binarySearchActive target j.1 0 m →
              (test (binarySearchTrace target j.1 0 m) (ω j)).eval oracle =
                decide (binarySearchTrace target j.1 0 m ≤ target))).card =
            (Finset.univ.filter fun ω₀ : Ω =>
              ¬ ((test (binarySearchTrace target j.1 0 m) ω₀).eval oracle =
                decide (binarySearchTrace target j.1 0 m ≤ target))).card *
            Fintype.card ({i : Fin K // i ≠ j} → Ω) := by
          rw [← Finset.card_univ, ← Finset.card_product]
          refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
          · intro ω hω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, e,
              Equiv.coe_fn_mk, hact, true_implies] at hω ⊢
            exact ⟨hω, trivial⟩
          · intro a _ b _ hab; exact e.injective hab
          · intro p hp
            refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
              hact, true_implies] at hp ⊢
            simpa [e] using hp.1
        have htot : Fintype.card (Fin K → Ω) =
            Fintype.card Ω * Fintype.card ({i : Fin K // i ≠ j} → Ω) := by
          simpa [Fintype.card_prod] using Fintype.card_congr e
        rw [hcard, htot]
        have hpos : (Fintype.card ({i : Fin K // i ≠ j} → Ω) : ℝ) ≠ 0 := by
          have : Nonempty ({i : Fin K // i ≠ j} → Ω) := ⟨fun _ => Classical.arbitrary Ω⟩
          exact_mod_cast (Fintype.card_pos (α := {i : Fin K // i ≠ j} → Ω)).ne'
        push_cast
        exact mul_div_mul_right _ _ hpos
      rw [hproj]
      exact hstep _ (by omega) hhi
    · have h0 : failProb (fun ω : Fin K → Ω =>
          binarySearchActive target j.1 0 m →
            (test (binarySearchTrace target j.1 0 m) (ω j)).eval oracle =
              decide (binarySearchTrace target j.1 0 m ≤ target)) = 0 := by
        classical
        rw [failProb_eq_div]
        have hempty : (Finset.univ.filter fun ω : Fin K → Ω =>
            ¬ (binarySearchActive target j.1 0 m →
              (test (binarySearchTrace target j.1 0 m) (ω j)).eval oracle =
                decide (binarySearchTrace target j.1 0 m ≤ target))) = ∅ := by
          ext ω
          simp [hact]
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [h0]
      exact hη0
  calc ∑ j : Fin K, failProb (fun ω : Fin K → Ω =>
        binarySearchActive target j.1 0 m →
          (test (binarySearchTrace target j.1 0 m) (ω j)).eval oracle =
            decide (binarySearchTrace target j.1 0 m ≤ target))
      ≤ ∑ _j : Fin K, η := Finset.sum_le_sum fun j _ => heach j
    _ = (K : ℝ) * η := by simp

end Papers.arxiv_2607_05800
