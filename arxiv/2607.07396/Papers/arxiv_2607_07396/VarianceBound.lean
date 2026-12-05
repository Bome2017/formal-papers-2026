module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07396.Protocol
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap-Majority Variance Bounds and Binomial Tail Asymptotics

Formalizes Ingredient #1 of *Gap-Majority Lemmas in Communication Complexity*
(`arXiv:2607.07396`): any protocol computing `GapMAJ_n ∘ f^n` with probability `0.99` over a
balanced product distribution `μ^n` has observer's variance at most `0.99 n`, together with
the Gaussian binomial-sum asymptotic from Appendix A.

## Main results

* `Papers.arxiv_2607_07396.gapmaj_then_low_variance_general`: bounded-round observer's variance
  bound `Φ̄_obs(π @ f^{+n}) ≤ 0.99 n` for any gap threshold `c ∈ [0, 1/20]` and all `n : ℕ`.
* `Papers.arxiv_2607_07396.gapmaj_then_low_variance`: Lemma 3.2
  (`lem:gapmaj_then_low_variance`, `3x1_GapMAJ_pf_sketch.tex:20-23`, `A-gapmaj_var_lb.tex:8-53`).
* `Papers.arxiv_2607_07396.gapmaj_then_low_variance_1way`: Lemma 3.5
  (`lem:gapmaj_then_low_variance_1way`, `3x2-GapMAJ_Rd_pf_sketch.tex:20-22`).
* `Papers.arxiv_2607_07396.tailgaussian_asymptotic`: Fact A.1 (`fact:tailgaussian`,
  `A-gapmaj_var_lb.tex:57-59`).
-/

public section

namespace Papers.arxiv_2607_07396

open Finset Filter Topology Asymptotics Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section RademacherMoments

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Under `prodPMF μ n`, any function of coordinate `i` times a function of coordinates `≠ i`
splits into the product of expectations; in particular, when coordinate `i` has zero mean, the
expectation vanishes. -/
private theorem pmfExpect_prodPMF_coord_mul_eq_zero {n : ℕ} (μ : PMF (X × Y))
    (g : X → Y → ℝ) (hg : pmfExpect μ (fun xy ↦ g xy.1 xy.2) = 0)
    (i : Fin n) (h : ((Fin n → X) × (Fin n → Y)) → ℝ)
    (hindep : ∀ (x x' : Fin n → X) (y y' : Fin n → Y),
      (∀ j ≠ i, x j = x' j ∧ y j = y' j) → h (x, y) = h (x', y')) :
    pmfExpect (prodPMF μ n) (fun xy ↦ g (xy.1 i) (xy.2 i) * h xy) = 0 := by
  classical
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod : prodPMF μ n = (pi (fun _ : Fin n ↦ μ)).map e := rfl
  rw [hprod, pmfExpect_map]
  have hsplit : pi (fun _ : Fin n ↦ μ) =
      μ.bind fun v ↦ pi (Function.update (fun _ : Fin n ↦ μ) i (PMF.pure v)) :=
    (pi_bind_update (fun _ : Fin n ↦ μ) i).symm
  rw [hsplit, pmfExpect_bind]
  -- Pick a fixed arbitrary `v₀` to evaluate `h` independent of coordinate `i`.
  obtain ⟨v₀, _⟩ := μ.support_nonempty
  set H : ℝ := pmfExpect (pi (Function.update (fun _ : Fin n ↦ μ) i (PMF.pure v₀)))
      (fun f ↦ h (e f))
  have hconst (v : X × Y) :
      pmfExpect (pi (Function.update (fun _ : Fin n ↦ μ) i (PMF.pure v)))
        (fun f ↦ g ((e f).1 i) ((e f).2 i) * h (e f)) = g v.1 v.2 * H := by
    have hmap : pi (Function.update (fun _ : Fin n ↦ μ) i (PMF.pure v)) =
        (pi (Function.update (fun _ : Fin n ↦ μ) i (PMF.pure v₀))).map
          (fun f ↦ Function.update f i v) := by
      ext f
      rw [PMF.map_apply]
      by_cases hfi : f i = v
      · rw [tsum_eq_single (Function.update f i v₀)]
        · have hup : Function.update (Function.update f i v₀) i v = f := by
            funext j; by_cases hj : j = i <;> simp [hj, hfi]
          rw [ite_eq_left hup.symm, pi_apply, pi_apply,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [Function.update_self, hfi, PMF.pure_apply_self, one_mul]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hne]
        · intro f' hf'
          by_cases heq : f = Function.update f' i v
          · rw [ite_eq_left heq, pi_apply]
            have hne0 : f' i ≠ v₀ := by
              intro hi0
              apply hf'
              funext j
              by_cases hj : j = i
              · subst hj; simp [hi0]
              · have := congrFun heq j; simp [hj] at this; simp [hj, this]
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (by simp [Function.update_self, PMF.pure_apply, hne0])
          · exact ite_eq_right heq
      · rw [pi_apply, Finset.prod_eq_zero (Finset.mem_univ i)
            (by simp [Function.update_self, PMF.pure_apply, hfi])]
        symm
        exact tsum_eq_zero_iff.mpr fun f' ↦ by
          rw [ite_eq_right]
          intro heq
          exact hfi (by rw [heq, Function.update_self])
    rw [hmap, pmfExpect_map]
    have heq : ∀ f : Fin n → X × Y,
        g ((e (Function.update f i v)).1 i) ((e (Function.update f i v)).2 i) *
          h (e (Function.update f i v)) = g v.1 v.2 * h (e f) := by
      intro f
      have h1 : (e (Function.update f i v)).1 i = v.1 := by simp [e]
      have h2 : (e (Function.update f i v)).2 i = v.2 := by simp [e]
      have h3 : h (e (Function.update f i v)) = h (e f) :=
        hindep _ _ _ _ fun j hj ↦ by simp [hj]
      rw [h1, h2, h3]
    simp_rw [heq, pmfExpect_const_mul]
    rfl
  simp_rw [hconst, ← mul_assoc, ← Finset.sum_mul]
  rw [← pmfExpect_eq_sum, hg, zero_mul]

/-- Second moment of `sumFold f` under a balanced product distribution `μ^n`: `E[(f^{+n})²] = n`. -/
theorem pmfExpect_sumFold_sq {n : ℕ} (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0) :
    pmfExpect (prodPMF μ n) (fun xy ↦ (sumFold f xy.1 xy.2) ^ 2) = n := by
  have hexpand : ∀ xy : (Fin n → X) × (Fin n → Y),
      (sumFold f xy.1 xy.2) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, sign (f (xy.1 i) (xy.2 i)) * sign (f (xy.1 j) (xy.2 j)) := by
    intro xy
    rw [sumFold_eq_sum, sq, Finset.sum_mul_sum]
  simp_rw [hexpand, pmfExpect_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (i : Fin n) :
      ∑ xy, (prodPMF μ n xy).toReal *
          ∑ j : Fin n, sign (f (xy.1 i) (xy.2 i)) * sign (f (xy.1 j) (xy.2 j)) = 1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have h1 : ∀ xy : (Fin n → X) × (Fin n → Y),
          sign (f (xy.1 i) (xy.2 i)) * sign (f (xy.1 i) (xy.2 i)) = 1 := fun xy ↦ by
        rw [← sq, sign_sq]
      simp_rw [h1, mul_one]
      exact sum_toReal _
    · intro j _ hji
      rw [← pmfExpect_eq_sum]
      exact pmfExpect_prodPMF_coord_mul_eq_zero μ (fun x y ↦ sign (f x y)) hbal i
        (fun xy ↦ sign (f (xy.1 j) (xy.2 j))) fun x x' y y' h ↦ by
          dsimp only
          have := h j hji
          rw [this.1, this.2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [Finset.mul_sum] at hinner
  simp_rw [hinner]
  simp

/-- Fourth-moment bound for `sumFold f` under a balanced product distribution `μ^n`:
`E[(f^{+n})⁴] ≤ 3 n²`. -/
theorem pmfExpect_sumFold_pow_four_le {n : ℕ} (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0) :
    pmfExpect (prodPMF μ n) (fun xy ↦ (sumFold f xy.1 xy.2) ^ 4) ≤ 3 * (n : ℝ) ^ 2 := by
  classical
  have hexpand : ∀ xy : (Fin n → X) × (Fin n → Y),
      (sumFold f xy.1 xy.2) ^ 4 =
        ∑ q : Fin n × Fin n × Fin n × Fin n,
          sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
            sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2)) := by
    intro xy
    have h4 : (sumFold f xy.1 xy.2) ^ 4 =
        ((sumFold f xy.1 xy.2 * sumFold f xy.1 xy.2) * sumFold f xy.1 xy.2) *
          sumFold f xy.1 xy.2 := by ring
    rw [h4, sumFold_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [pmfExpect_eq_sum]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  let paired (q : Fin n × Fin n × Fin n × Fin n) : Prop :=
    (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨
    (q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2) ∨
    (q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1)
  have hterm (q : Fin n × Fin n × Fin n × Fin n) :
      ∑ xy, (prodPMF μ n xy).toReal *
        (sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
          sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) ≤
      if paired q then 1 else 0 := by
    rw [← pmfExpect_eq_sum]
    by_cases hp : paired q
    · rw [ite_eq_left hp]
      have h1 : ∀ xy : (Fin n → X) × (Fin n → Y),
          sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
            sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) *
            sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2)) ≤ 1 := by
        intro xy
        have hle := le_abs_self
          (sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
            sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2)))
        simp only [abs_mul, abs_sign, mul_one] at hle
        exact hle
      exact (pmfExpect_mono (prodPMF μ n) h1).trans_eq (pmfExpect_const _ 1)
    · rw [ite_eq_right hp]
      have huniq : (q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2) ∨
          (q.2.1 ≠ q.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2) ∨
          (q.2.2.1 ≠ q.1 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2) ∨
          (q.2.2.2 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧ q.2.2.2 ≠ q.2.2.1) := by
        rcases q with ⟨i, j, k, l⟩
        simp only [paired] at hp
        grind
      have hzero :
          pmfExpect (prodPMF μ n) (fun xy ↦
            sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
              sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) *
              sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) = 0 := by
        rcases huniq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have heq : (fun xy : (Fin n → X) × (Fin n → Y) ↦
              sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
                sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) =
              fun xy ↦ sign (f (xy.1 q.1) (xy.2 q.1)) *
                (sign (f (xy.1 q.2.1) (xy.2 q.2.1)) * sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) *
                  sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) := funext fun _ ↦ by ring
          rw [heq]
          exact pmfExpect_prodPMF_coord_mul_eq_zero μ (fun x y ↦ sign (f x y)) hbal q.1 _
            fun x x' y y' h ↦ by
              dsimp only
              rw [(h _ h1.symm).1, (h _ h1.symm).2, (h _ h2.symm).1, (h _ h2.symm).2,
                (h _ h3.symm).1, (h _ h3.symm).2]
        · have heq : (fun xy : (Fin n → X) × (Fin n → Y) ↦
              sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
                sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) =
              fun xy ↦ sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
                (sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) *
                  sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) := funext fun _ ↦ by ring
          rw [heq]
          exact pmfExpect_prodPMF_coord_mul_eq_zero μ (fun x y ↦ sign (f x y)) hbal q.2.1 _
            fun x x' y y' h ↦ by
              dsimp only
              rw [(h _ h1.symm).1, (h _ h1.symm).2, (h _ h2.symm).1, (h _ h2.symm).2,
                (h _ h3.symm).1, (h _ h3.symm).2]
        · have heq : (fun xy : (Fin n → X) × (Fin n → Y) ↦
              sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
                sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) =
              fun xy ↦ sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) *
                (sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
                  sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) := funext fun _ ↦ by ring
          rw [heq]
          exact pmfExpect_prodPMF_coord_mul_eq_zero μ (fun x y ↦ sign (f x y)) hbal q.2.2.1 _
            fun x x' y y' h ↦ by
              dsimp only
              rw [(h _ h1.symm).1, (h _ h1.symm).2, (h _ h2.symm).1, (h _ h2.symm).2,
                (h _ h3.symm).1, (h _ h3.symm).2]
        · have heq : (fun xy : (Fin n → X) × (Fin n → Y) ↦
              sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
                sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2))) =
              fun xy ↦ sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2)) *
                (sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
                  sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1))) := funext fun _ ↦ by ring
          rw [heq]
          exact pmfExpect_prodPMF_coord_mul_eq_zero μ (fun x y ↦ sign (f x y)) hbal q.2.2.2 _
            fun x x' y y' h ↦ by
              dsimp only
              rw [(h _ h1.symm).1, (h _ h1.symm).2, (h _ h2.symm).1, (h _ h2.symm).2,
                (h _ h3.symm).1, (h _ h3.symm).2]
      exact hzero.le
  calc ∑ q : Fin n × Fin n × Fin n × Fin n, ∑ xy, (prodPMF μ n xy).toReal *
        (sign (f (xy.1 q.1) (xy.2 q.1)) * sign (f (xy.1 q.2.1) (xy.2 q.2.1)) *
          sign (f (xy.1 q.2.2.1) (xy.2 q.2.2.1)) * sign (f (xy.1 q.2.2.2) (xy.2 q.2.2.2)))
      ≤ ∑ q : Fin n × Fin n × Fin n × Fin n, (if paired q then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun q _ ↦ hterm q
    _ = ((Finset.univ.filter paired).card : ℝ) := by simp
    _ ≤ 3 * (n : ℝ) ^ 2 := by
        let s1 : Finset (Fin n × Fin n × Fin n × Fin n) :=
          (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ (ab.1, ab.1, ab.2, ab.2)
        let s2 : Finset (Fin n × Fin n × Fin n × Fin n) :=
          (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ (ab.1, ab.2, ab.1, ab.2)
        let s3 : Finset (Fin n × Fin n × Fin n × Fin n) :=
          (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ (ab.1, ab.2, ab.2, ab.1)
        have hsub : Finset.univ.filter paired ⊆ s1 ∪ (s2 ∪ s3) := by
          intro ⟨i, j, k, l⟩ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, paired] at h
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, s1, s2, s3]
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨(i, k), rfl⟩
          · right; left; exact ⟨(i, j), rfl⟩
          · right; right; exact ⟨(i, j), rfl⟩
        have hcard : (Finset.univ.filter paired).card ≤ 3 * n ^ 2 := by
          calc (Finset.univ.filter paired).card
              ≤ (s1 ∪ (s2 ∪ s3)).card := Finset.card_le_card hsub
            _ ≤ s1.card + (s2 ∪ s3).card := Finset.card_union_le _ _
            _ ≤ s1.card + (s2.card + s3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card +
                ((Finset.univ : Finset (Fin n × Fin n)).card +
                  (Finset.univ : Finset (Fin n × Fin n)).card) :=
                Nat.add_le_add Finset.card_image_le
                  (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
            _ = 3 * n ^ 2 := by simp [sq]; ring
        exact_mod_cast hcard

/-- Khintchine `L¹` lower bound for balanced Rademacher sums:
`√(n / 3) ≤ E[|f^{+n}(X, Y)|]` for every `n : ℕ`. -/
theorem pmfExpect_abs_sumFold_ge {n : ℕ} (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0) :
    Real.sqrt ((n : ℝ) / 3) ≤ pmfExpect (prodPMF μ n) (fun xy ↦ |sumFold f xy.1 xy.2|) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pmfExpect_nonneg]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set S : (Fin n → X) × (Fin n → Y) → ℝ := fun xy ↦ sumFold f xy.1 xy.2
  have h2 : pmfExpect (prodPMF μ n) (fun xy ↦ (S xy) ^ 2) = n := pmfExpect_sumFold_sq f μ hbal
  have h4 : pmfExpect (prodPMF μ n) (fun xy ↦ (S xy) ^ 4) ≤ 3 * (n : ℝ) ^ 2 :=
    pmfExpect_sumFold_pow_four_le f μ hbal
  have hcs1 := pmfExpect_mul_sq_le (prodPMF μ n)
    (fun xy ↦ Real.sqrt |S xy|) (fun xy ↦ Real.sqrt |S xy| * |S xy|)
  have hcs1_L : pmfExpect (prodPMF μ n) (fun xy ↦ Real.sqrt |S xy| * (Real.sqrt |S xy| * |S xy|)) =
      pmfExpect (prodPMF μ n) (fun xy ↦ (S xy) ^ 2) := by
    refine pmfExpect_congr_on_support _ fun xy _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
  have hcs1_R1 : pmfExpect (prodPMF μ n) (fun xy ↦ (Real.sqrt |S xy|) ^ 2) =
      pmfExpect (prodPMF μ n) (fun xy ↦ |S xy|) :=
    pmfExpect_congr_on_support _ fun xy _ ↦ Real.sq_sqrt (abs_nonneg _)
  have hcs1_R2 : pmfExpect (prodPMF μ n) (fun xy ↦ (Real.sqrt |S xy| * |S xy|) ^ 2) =
      pmfExpect (prodPMF μ n) (fun xy ↦ |S xy| ^ 3) := by
    refine pmfExpect_congr_on_support _ fun xy _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  rw [hcs1_L, hcs1_R1, hcs1_R2, h2] at hcs1
  have hcs2 := pmfExpect_mul_sq_le (prodPMF μ n) (fun xy ↦ |S xy|) (fun xy ↦ (S xy) ^ 2)
  have hcs2_L : pmfExpect (prodPMF μ n) (fun xy ↦ |S xy| * (S xy) ^ 2) =
      pmfExpect (prodPMF μ n) (fun xy ↦ |S xy| ^ 3) := by
    refine pmfExpect_congr_on_support _ fun xy _ ↦ ?_
    rw [← sq_abs (S xy)]; ring
  have hcs2_R1 : pmfExpect (prodPMF μ n) (fun xy ↦ |S xy| ^ 2) = n := by
    simpa only [sq_abs] using h2
  have hcs2_R2 : pmfExpect (prodPMF μ n) (fun xy ↦ ((S xy) ^ 2) ^ 2) =
      pmfExpect (prodPMF μ n) (fun xy ↦ (S xy) ^ 4) :=
    pmfExpect_congr_on_support _ fun _ _ ↦ by ring
  rw [hcs2_L, hcs2_R1, hcs2_R2] at hcs2
  set E1 := pmfExpect (prodPMF μ n) (fun xy ↦ |S xy|)
  set E3 := pmfExpect (prodPMF μ n) (fun xy ↦ |S xy| ^ 3)
  have hE1_nonneg : 0 ≤ E1 := pmfExpect_nonneg _ fun _ ↦ abs_nonneg _
  have hE3_nonneg : 0 ≤ E3 := pmfExpect_nonneg _ fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hE3_sq : E3 ^ 2 ≤ 3 * (n : ℝ) ^ 3 := by
    calc E3 ^ 2 ≤ (n : ℝ) * pmfExpect (prodPMF μ n) (fun xy ↦ (S xy) ^ 4) := hcs2
      _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h4 hnR.le
      _ = 3 * (n : ℝ) ^ 3 := by ring
  have hpow4 : ((n : ℝ) ^ 2) ^ 2 ≤ E1 ^ 2 * (3 * (n : ℝ) ^ 3) := by
    calc ((n : ℝ) ^ 2) ^ 2 ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
      _ = E1 ^ 2 * E3 ^ 2 := mul_pow E1 E3 2
      _ ≤ E1 ^ 2 * (3 * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hE3_sq (sq_nonneg _)
  have hdiv : (n : ℝ) / 3 ≤ E1 ^ 2 := by
    have hpos3 : (0 : ℝ) < 3 * (n : ℝ) ^ 3 := by positivity
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨hE1_nonneg, hdiv⟩

/-- **Generalized Gap-Majority Variance Bound**: for any gap threshold `c ∈ [0, 1/20]` and any
`n : ℕ`, any protocol `π` solving `GapMAJ_n^{(c)} ∘ f^n` with probability at least `0.99` over
a balanced product distribution `μ^n` satisfies `Φ̄_obs(π @ f^{+n}) ≤ 0.99 n`. -/
theorem gapmaj_then_low_variance_general {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 20)
    (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) Bool)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (GapMajRel f c)) :
    π.obsVarRound (prodPMF μ n) (sumFold f) ≤ (99 / 100 : ℝ) * n := by
  classical
  set ν := π.fullLaw (prodPMF μ n)
  set S : π.Outcome → ℝ := fun ω ↦ sumFold f ω.1 ω.2.1
  set A : π.Outcome → ℝ := fun ω ↦ sign (π.outOf ω)
  -- Step 1: Drop `(M, R)` to condition only on output `A`.
  have hdrop : π.obsVarRound (prodPMF μ n) (sumFold f) ≤ condVarMap ν π.outOf S :=
    condVarMap_le_of_comp ν (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω)) π.outOf
      (fun t ↦ t.2.2) (fun _ _ ↦ rfl) S
  -- Step 2: Compute `E[S^2] = n` and `E[|S|] ≥ √(n / 3)`.
  have hS2 : pmfExpect ν (fun ω ↦ (S ω) ^ 2) = n := by
    have hmap := pmfExpect_map ν (fun ω ↦ (ω.1, ω.2.1)) (fun xy ↦ (sumFold f xy.1 xy.2) ^ 2)
    rw [CommProtocol.map_inputs_fullLaw] at hmap
    exact hmap.symm.trans (pmfExpect_sumFold_sq f μ hbal)
  have hS1 : Real.sqrt ((n : ℝ) / 3) ≤ pmfExpect ν (fun ω ↦ |S ω|) := by
    have hmap := pmfExpect_map ν (fun ω ↦ (ω.1, ω.2.1)) (fun xy ↦ |sumFold f xy.1 xy.2|)
    rw [CommProtocol.map_inputs_fullLaw] at hmap
    exact (pmfExpect_abs_sumFold_ge f μ hbal).trans hmap.le
  -- Step 3: Relate `E[A * S]` to `E[|S|]` and error probability `≤ 1/100`.
  have herr : π.errorProb (prodPMF μ n) (GapMajRel f c) ≤ 1 / 100 := by
    have := π.errorProb_add_successProb (prodPMF μ n) (GapMajRel f c)
    linarith
  let errInd : π.Outcome → ℝ := fun ω ↦ if ¬GapMajRel f c ω.1 ω.2.1 (π.outOf ω) then 1 else 0
  have hpt (ω : π.Outcome) : |S ω| - 2 * |S ω| * errInd ω - 2 * c * Real.sqrt n ≤ A ω * S ω := by
    dsimp only [errInd, A, S]
    by_cases hgap : GapMajRel f c ω.1 ω.2.1 (π.outOf ω)
    · rw [ite_eq_right (not_not.mpr hgap), mul_zero, sub_zero]
      rcases hgap with ⟨hpos, hneg⟩
      by_cases hge : c * Real.sqrt n ≤ sumFold f ω.1 ω.2.1
      · rw [hpos hge, sign_true, one_mul, abs_of_nonneg (le_trans (by positivity) hge)]
        have : 0 ≤ 2 * c * Real.sqrt n := by positivity
        linarith
      · by_cases hle : sumFold f ω.1 ω.2.1 ≤ -(c * Real.sqrt n)
        · rw [hneg hle, sign_false, neg_one_mul, abs_of_nonpos (le_trans hle (by
            have : 0 ≤ c * Real.sqrt n := by positivity
            linarith))]
          have : 0 ≤ 2 * c * Real.sqrt n := by positivity
          linarith
        · push Not at hge hle
          have habs : |sumFold f ω.1 ω.2.1| ≤ c * Real.sqrt n :=
            abs_le.mpr ⟨hle.le, hge.le⟩
          have hsign : -|sumFold f ω.1 ω.2.1| ≤ sign (π.outOf ω) * sumFold f ω.1 ω.2.1 := by
            cases π.outOf ω <;> simp [neg_le] <;>
              linarith [neg_abs_le (sumFold f ω.1 ω.2.1), le_abs_self (sumFold f ω.1 ω.2.1)]
          linarith
    · rw [ite_eq_left hgap, mul_one]
      have hsign : -|sumFold f ω.1 ω.2.1| ≤ sign (π.outOf ω) * sumFold f ω.1 ω.2.1 := by
        cases π.outOf ω <;> simp <;>
          linarith [neg_abs_le (sumFold f ω.1 ω.2.1), le_abs_self (sumFold f ω.1 ω.2.1)]
      have : 0 ≤ 2 * c * Real.sqrt n := by positivity
      linarith
  have hEerr2 : pmfExpect ν (fun ω ↦ (errInd ω) ^ 2) ≤ 1 / 100 := by
    have hsq : ∀ ω, (errInd ω) ^ 2 = errInd ω := fun ω ↦ by
      dsimp only [errInd]; split_ifs <;> norm_num
    simp_rw [hsq]
    have heq : pmfExpect ν errInd = π.errorProb (prodPMF μ n) (GapMajRel f c) := by
      rw [CommProtocol.errorProb_eq_toOuterMeasure, toOuterMeasure_toReal_eq_sum_ite,
        pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [errInd]
      by_cases h : ¬GapMajRel f c ω.1 ω.2.1 (π.outOf ω) <;> simp [h, ν]
    rw [heq]
    exact herr
  have hcsErr : pmfExpect ν (fun ω ↦ |S ω| * errInd ω) ≤ (1 / 10 : ℝ) * Real.sqrt n := by
    have hcs := pmfExpect_mul_sq_le ν (fun ω ↦ |S ω|) errInd
    have hSsq : pmfExpect ν (fun ω ↦ |S ω| ^ 2) = n := by simpa only [sq_abs] using hS2
    rw [hSsq] at hcs
    have hprod : (n : ℝ) * pmfExpect ν (fun ω ↦ (errInd ω) ^ 2) ≤ (1 / 100 : ℝ) * n := by
      have := mul_le_mul_of_nonneg_left hEerr2 (Nat.cast_nonneg n)
      linarith
    have hsqle : (pmfExpect ν (fun ω ↦ |S ω| * errInd ω)) ^ 2 ≤
        ((1 / 10 : ℝ) * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    exact le_of_sq_le_sq hsqle (by positivity)
  have hAS : (27 / 100 : ℝ) * Real.sqrt n ≤ pmfExpect ν (fun ω ↦ A ω * S ω) := by
    have hexp := pmfExpect_mono ν hpt
    rw [pmfExpect_sub, pmfExpect_sub, pmfExpect_const,
      show (fun ω ↦ 2 * |S ω| * errInd ω) = fun ω ↦ 2 * (|S ω| * errInd ω) from
        funext fun _ ↦ by ring,
      pmfExpect_const_mul] at hexp
    have hsqrt3 : (57 / 100 : ℝ) * Real.sqrt n ≤ Real.sqrt ((n : ℝ) / 3) := by
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      have h3 : (57 / 100 : ℝ) ≤ 1 / Real.sqrt 3 := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsq : ((57 / 100 : ℝ) * Real.sqrt 3) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq hsq zero_le_one
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg n)
      rw [one_div_mul_eq_div] at hmul
      exact hmul
    have hc_le : 2 * c * Real.sqrt n ≤ (1 / 10 : ℝ) * Real.sqrt n := by
      have := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg n)
      linarith
    linarith
  -- Step 4: Cauchy-Schwarz on `A` gives `E_A[E[S | A]^2] ≥ (E[A * S])^2 ≥ 0.01 n`.
  have hEA : (pmfExpect ν (fun ω ↦ A ω * S ω)) ^ 2 ≤
      ∑ b : Bool, ((ν.map π.outOf) b).toReal *
        (pmfExpect (conditionalSnd (ν.map fun ω ↦ (π.outOf ω, ω)) b) S) ^ 2 := by
    have hAS_eq : pmfExpect ν (fun ω ↦ A ω * S ω) =
        pmfExpect (ν.map π.outOf)
          (fun b ↦ sign b * pmfExpect (conditionalSnd (ν.map fun ω ↦ (π.outOf ω, ω)) b) S) := by
      have h1 := pmfExpect_map ν (fun ω ↦ (π.outOf ω, ω)) (fun p ↦ sign p.1 * S p.2)
      rw [pmfExpect_eq_sum_conditionalSnd, map_fst_map_prodMk] at h1
      dsimp only at h1
      rw [← h1, pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pmfExpect_const_mul]
    rw [hAS_eq]
    have hcs := sq_pmfExpect_le_pmfExpect_sq (ν.map π.outOf)
      (fun b ↦ sign b * pmfExpect (conditionalSnd (ν.map fun ω ↦ (π.outOf ω, ω)) b) S)
    refine hcs.trans_eq ?_
    rw [pmfExpect_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow, sign_sq, one_mul]
  have hsqAS : (1 / 100 : ℝ) * n ≤
      ∑ b : Bool, ((ν.map π.outOf) b).toReal *
        (pmfExpect (conditionalSnd (ν.map fun ω ↦ (π.outOf ω, ω)) b) S) ^ 2 := by
    have h0 : ((27 / 100 : ℝ) * Real.sqrt n) ^ 2 ≤ (pmfExpect ν (fun ω ↦ A ω * S ω)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hAS 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [condVarMap_eq_sub, hS2] at hdrop
  linarith

/-- **Lemma 3.2 (`lem:gapmaj_then_low_variance`, `3x1_GapMAJ_pf_sketch.tex:20-23`,
`A-gapmaj_var_lb.tex:8-53`)**: any observer-output protocol computing `GapMAJ_n ∘ f^n` with
probability `0.99` over a balanced product distribution `μ^n` satisfies
`Φ_obs(π @ f^{+n}) ≤ 0.99 n`. -/
theorem gapmaj_then_low_variance {n : ℕ} (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) Bool) (hobs : π.IsObsOutput)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (GapMajRel f (1 / 100))) :
    π.obsVar (prodPMF μ n) (sumFold f) ≤ (99 / 100 : ℝ) * n := by
  rw [π.obsVar_eq_obsVarRound_of_isObsOutput hobs]
  exact gapmaj_then_low_variance_general (by norm_num) (by norm_num) f μ hbal π hcorr

/-- **Lemma 3.5 (`lem:gapmaj_then_low_variance_1way`, `3x2-GapMAJ_Rd_pf_sketch.tex:20-22`)**:
bounded-round version of Lemma 3.2 (`Φ̄_obs(π @ f^{+n}) ≤ 0.99 n`). -/
theorem gapmaj_then_low_variance_1way {n : ℕ} (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) Bool)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (GapMajRel f (1 / 100))) :
    π.obsVarRound (prodPMF μ n) (sumFold f) ≤ (99 / 100 : ℝ) * n :=
  gapmaj_then_low_variance_general (by norm_num) (by norm_num) f μ hbal π hcorr

end RademacherMoments

section TailGaussian

/-- Exact telescoping identity for weighted binomial coefficients:
`(2 k - n) * C(n, k) = n * (C(n - 1, k - 1) - C(n - 1, k))` for `1 ≤ k`, `1 ≤ n`. -/
private theorem two_mul_sub_mul_choose (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((2 * (k : ℝ) - n) * (n.choose k : ℝ)) =
      (n : ℝ) * (((n - 1).choose (k - 1) : ℝ) - ((n - 1).choose k : ℝ)) := by
  cases n with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      have h1nat : (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
        by_cases hjm : j ≤ m
        · have hA := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m + 1 by omega)
          have hB := Nat.choose_mul_factorial_mul_factorial hjm
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, Nat.factorial_succ j, Nat.factorial_succ m] at hA
          have hfac_pos : 0 < j.factorial * (m - j).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          have hmul : ((j + 1) * (m + 1).choose (j + 1)) * (j.factorial * (m - j).factorial) =
              ((m + 1) * m.choose j) * (j.factorial * (m - j).factorial) := by
            calc ((j + 1) * (m + 1).choose (j + 1)) * (j.factorial * (m - j).factorial)
                = (m + 1).choose (j + 1) * ((j + 1) * j.factorial) * (m - j).factorial := by ring
              _ = (m + 1) * m.factorial := hA
              _ = (m + 1) * (m.choose j * j.factorial * (m - j).factorial) := by rw [hB]
              _ = ((m + 1) * m.choose j) * (j.factorial * (m - j).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
          simp
      have h1 : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by exact_mod_cast h1nat
      have h2 : ((m + 1).choose (j + 1) : ℝ) = (m.choose j : ℝ) + (m.choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m j
      push_cast at h1 h2 ⊢
      nlinarith

/-- Telescoping closed form for `∑ i ∈ range (K + 1), C(n, n/2 + i) * i`. -/
private theorem sum_choose_mul_index_eq (n K : ℕ) (hn : 2 ≤ n) :
    2 * ∑ i ∈ Finset.range (K + 1), (n.choose (n / 2 + i) : ℝ) * (i : ℝ) =
      (n : ℝ) * (((n - 1).choose (n / 2) : ℝ) - ((n - 1).choose (n / 2 + K) : ℝ)) +
        if n % 2 = 1 then
          ∑ i ∈ Finset.range (K + 1), (n.choose (n / 2 + i) : ℝ) - (n.choose (n / 2) : ℝ)
        else 0 := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hk1 : 1 ≤ n / 2 + (K + 1) := by omega
    have hstep := two_mul_sub_mul_choose n (n / 2 + (K + 1)) (by omega) hk1
    have hsub : n / 2 + (K + 1) - 1 = n / 2 + K := by omega
    rw [hsub] at hstep
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte, Finset.sum_range_succ]
      have hn_eq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n = 2 * (n / 2) + 1 by omega)
      push_cast at hstep ⊢
      nlinarith
    · simp only [hodd, ↓reduceIte]
      have hn_eq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show n = 2 * (n / 2) by omega)
      push_cast at hstep ⊢
      nlinarith

/-- Elementary quadratic bound for the symmetric binary entropy expansion:
`|(1 + u) log (1 + u) + (1 - u) log (1 - u) - u²| ≤ 2 u⁴` for `|u| ≤ 1/2`. -/
private theorem abs_symm_entropy_sub_sq_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2| ≤ 2 * u ^ 4 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
  have hg_even : g (-u) = g u := by
    dsimp only [g]
    rw [show 1 + -u = 1 - u by ring, show 1 - -u = 1 + u by ring]
    ring
  suffices hpos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g t ∧ g t ≤ 2 * t ^ 4 by
    by_cases h0 : 0 ≤ u
    · have ht := hpos u ⟨h0, (abs_le.mp hu).2⟩
      rw [abs_of_nonneg ht.1]; exact ht.2
    · push Not at h0
      have ht := hpos (-u) ⟨by linarith, by linarith [(abs_le.mp hu).1]⟩
      have heq : g u = g (-u) := hg_even.symm
      rw [show (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 = g u from rfl,
        heq, abs_of_nonneg ht.1]
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      linarith [ht.2]
  intro t ht
  have hderiv_g : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (Real.log (1 + x) - Real.log (1 - x) - 2 * x) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun s ↦ (1 + s) * Real.log (1 + s)) (Real.log (1 + x) + 1) x := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by simpa using (hasDerivAt_id x).const_add 1
      have hb : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + x)) x := by
        simpa using ha.log h1
      convert ha.mul hb using 1
      field_simp [h1]
    have hd2 : HasDerivAt (fun s ↦ (1 - s) * Real.log (1 - s)) (-Real.log (1 - x) - 1) x := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hb : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - x)) x := by
        simpa using ha.log h2
      convert ha.mul hb using 1
      field_simp [h2]
      ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hd1.add hd2).sub hd3 using 1
    ring
  let g' : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hderiv_g' : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g' (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    convert (hd1.sub hd2).sub hd3 using 1
    field_simp [h1, h2, h12]
    ring
  have hg'_bounds : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g' x ∧ g' x ≤ 8 * x ^ 3 := by
    intro x hx
    constructor
    · have hmono : MonotoneOn g' (Set.Icc 0 (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun y hy ↦ (hderiv_g' y hy).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hderiv_g' y (interior_subset hy)).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by
            have hy' := interior_subset hy
            rw [(hderiv_g' y hy').deriv]
            have : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
            positivity)
      have h0 : g' 0 = 0 := by simp [g']
      exact h0 ▸ hmono ⟨le_rfl, by norm_num⟩ hx hx.1
    · have hmono : MonotoneOn (fun y ↦ 8 * y ^ 3 - g' y) (Set.Icc 0 (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun y hy ↦ ((continuous_const.mul (continuous_pow 3)).continuousAt.sub
            (hderiv_g' y hy).continuousAt).continuousWithinAt)
          (fun y hy ↦ (((hasDerivAt_pow 3 y).const_mul 8).sub
            (hderiv_g' y (interior_subset hy))).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by
            have hy' := interior_subset hy
            have hd : HasDerivAt (fun y ↦ 8 * y ^ 3 - g' y)
                (24 * y ^ 2 - 2 * y ^ 2 / (1 - y ^ 2)) y := by
              convert ((hasDerivAt_pow 3 y).const_mul 8).sub (hderiv_g' y hy') using 1
              ring
            rw [hd.deriv]
            have hden : 3 / 4 ≤ 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
            have hpos : 0 < 1 - y ^ 2 := by linarith
            rw [sub_nonneg, div_le_iff₀ hpos]
            nlinarith [sq_nonneg y])
      have h0 : (8 * (0 : ℝ) ^ 3 - g' 0) = 0 := by simp [g']
      have hle := hmono ⟨le_rfl, by norm_num⟩ hx hx.1
      dsimp only at hle
      linarith
  constructor
  · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun y hy ↦ (hderiv_g y hy).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hderiv_g y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          have hy' := interior_subset hy
          rw [(hderiv_g y hy').deriv]
          exact (hg'_bounds y hy').1)
    have h0 : g 0 = 0 := by simp [g]
    exact h0 ▸ hmono ⟨le_rfl, by norm_num⟩ ht ht.1
  · have hmono : MonotoneOn (fun y ↦ 2 * y ^ 4 - g y) (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun y hy ↦ ((continuous_const.mul (continuous_pow 4)).continuousAt.sub
          (hderiv_g y hy).continuousAt).continuousWithinAt)
        (fun y hy ↦ (((hasDerivAt_pow 4 y).const_mul 2).sub
          (hderiv_g y (interior_subset hy))).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          have hy' := interior_subset hy
          have hd : HasDerivAt (fun y ↦ 2 * y ^ 4 - g y) (8 * y ^ 3 - g' y) y := by
            convert ((hasDerivAt_pow 4 y).const_mul 2).sub (hderiv_g y hy') using 1
            ring
          rw [hd.deriv]
          linarith [(hg'_bounds y hy').2])
    have h0 : (2 * (0 : ℝ) ^ 4 - g 0) = 0 := by simp [g]
    have hle := hmono ⟨le_rfl, by norm_num⟩ ht ht.1
    dsimp only at hle
    linarith

/-- Local De Moivre–Laplace asymptotic for a single binomial coefficient:
for any `c ≥ 0`, `√n * C(n - 1, n / 2 + ⌊c √n⌋) / 2^n → exp(-2 c²) / √(2 π)`. -/
private theorem tendsto_binomial_gaussian {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt n * ((n - 1).choose (n / 2 + Nat.floor (c * Real.sqrt n)) : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 (Real.exp (-2 * c ^ 2) / Real.sqrt (2 * Real.pi))) := by
  let N : ℕ → ℕ := fun n ↦ n - 1
  let A : ℕ → ℕ := fun n ↦ n / 2 + Nat.floor (c * Real.sqrt n)
  let B : ℕ → ℕ := fun n ↦ N n - A n
  -- Eventually `A n ≥ 1`, `B n ≥ 1`, `A n + B n = N n`, and `|u n| ≤ 1/2`.
  have hEv : ∀ᶠ n : ℕ in atTop,
      10 ≤ n ∧ 1 ≤ A n ∧ 1 ≤ B n ∧ A n + B n = N n ∧
        |((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)| ≤ 1 / 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ (c * Real.sqrt n + 2) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ c / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsum : Tendsto (fun n : ℕ ↦ c / Real.sqrt n + 2 / (n : ℝ)) atTop (𝓝 (0 + 0)) :=
        h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
      field_simp [hnR.ne', (Real.sqrt_pos.mpr hnR).ne']
      nlinarith
    filter_upwards [eventually_ge_atTop 10,
        hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
      with n hn hlt
    have hnR : (0 : ℝ) < n := by positivity
    have hfl : (Nat.floor (c * Real.sqrt n) : ℝ) ≤ c * Real.sqrt n :=
      Nat.floor_le (by positivity)
    have hbound : (Nat.floor (c * Real.sqrt n) : ℝ) + 2 < (n : ℝ) / 8 := by
      have := (div_lt_iff₀ hnR).mp hlt
      linarith
    have hflNat : Nat.floor (c * Real.sqrt n) + 2 < n / 4 := by
      have : ((Nat.floor (c * Real.sqrt n) + 2 : ℕ) : ℝ) < (n : ℝ) / 8 := by
        push_cast; exact hbound
      have : 8 * (Nat.floor (c * Real.sqrt n) + 2) < n := by
        exact_mod_cast (by linarith : (8 : ℝ) * ((Nat.floor (c * Real.sqrt n) + 2 : ℕ) : ℝ) < n)
      omega
    have hA1 : 1 ≤ A n := by dsimp only [A]; omega
    have hAN : A n < N n := by dsimp only [A, N]; omega
    have hB1 : 1 ≤ B n := by dsimp only [B]; omega
    have hAB : A n + B n = N n := Nat.add_sub_of_le hAN.le
    refine ⟨hn, hA1, hB1, hAB, ?_⟩
    have hNpos : (0 : ℝ) < N n := by dsimp only [N]; exact_mod_cast (show 0 < n - 1 by omega)
    rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    have hdiff : |(A n : ℝ) - (B n : ℝ)| ≤ 2 * (Nat.floor (c * Real.sqrt n) : ℝ) + 2 := by
      have hAeq : (A n : ℝ) = ((n / 2 : ℕ) : ℝ) + (Nat.floor (c * Real.sqrt n) : ℝ) := by
        dsimp only [A]; push_cast; rfl
      have hBeq : (B n : ℝ) = (N n : ℝ) - (A n : ℝ) := by
        have : (A n : ℝ) + (B n : ℝ) = (N n : ℝ) := by exact_mod_cast hAB
        linarith
      have hNeq : (N n : ℝ) = (n : ℝ) - 1 := by dsimp only [N]; rw [Nat.cast_sub (by omega)]; simp
      have hdiv2_lo : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n / 2) + 1 := by omega
        have hR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have hdiv2_hi : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor (c * Real.sqrt n))]
    have hNlo : (n : ℝ) / 2 ≤ (N n : ℝ) := by
      have : (N n : ℝ) = (n : ℝ) - 1 := by dsimp only [N]; rw [Nat.cast_sub (by omega)]; simp
      have : (10 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  -- Step 1: `A n / N n → 1/2`, `B n / N n → 1/2`, `A n → ∞`, `B n → ∞`, `N n → ∞`.
  have hN_atTop : Tendsto N atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by dsimp only [N]; omega⟩
  have hA_atTop : Tendsto A atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by dsimp only [A]; omega⟩
  have hB_atTop : Tendsto B atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hEv
    refine ⟨max n₀ (4 * b + 4), fun n hn ↦ ?_⟩
    obtain ⟨hn10, _, _, hAB, hu⟩ := hn₀ n (le_of_max_le_left hn)
    have hNpos : (0 : ℝ) < N n := by dsimp only [N]; exact_mod_cast (show 0 < n - 1 by omega)
    have hule := (div_le_iff₀ hNpos).mp (abs_le.mp hu).2
    have hAB' : (A n : ℝ) + (B n : ℝ) = (N n : ℝ) := by exact_mod_cast hAB
    have hBge : (N n : ℝ) / 4 ≤ (B n : ℝ) := by linarith
    have hNge : (4 * (b : ℝ)) ≤ (N n : ℝ) := by
      have : 4 * b + 4 ≤ n := le_of_max_le_right hn
      dsimp only [N]
      exact_mod_cast (show 4 * b ≤ n - 1 by omega)
    exact_mod_cast (by linarith : (b : ℝ) ≤ B n)
  -- Step 2: `√n * u n → 2 c` where `u n = (A n - B n) / N n`.
  have hu_scaled : Tendsto (fun n : ℕ ↦ Real.sqrt n * (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)))
      atTop (𝓝 (2 * c)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * c * ((n : ℝ) / (N n : ℝ))) atTop (𝓝 (2 * c)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (N n : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at hsub
        have hinv := hsub.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
        dsimp only
        have hnR : (0 : ℝ) < n := by positivity
        have hNeq : (N n : ℝ) = (n : ℝ) - 1 := by dsimp only [N]; rw [Nat.cast_sub (by omega)]; simp
        rw [hNeq]
        field_simp [hnR.ne']
      simpa using hdiv.const_mul (2 * c)
    have herr : Tendsto (fun n : ℕ ↦ 4 * Real.sqrt n / (N n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ 8 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' (eventually_atTop.mpr ⟨2, fun n hn ↦ by
        have : (0 : ℝ) < N n := by dsimp only [N]; exact_mod_cast (show 0 < n - 1 by omega)
        positivity⟩) (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) h0
      have hnR : (0 : ℝ) < n := by positivity
      have hNpos : (0 : ℝ) < N n := by dsimp only [N]; exact_mod_cast (show 0 < n - 1 by omega)
      have hNlo : (n : ℝ) / 2 ≤ N n := by
        have : (N n : ℝ) = (n : ℝ) - 1 := by dsimp only [N]; rw [Nat.cast_sub (by omega)]; simp
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_le_div_iff₀ hNpos (Real.sqrt_pos.mpr hnR)]
      nlinarith [Real.mul_self_sqrt hnR.le]
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        Real.sqrt n * (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) - 2 * c * ((n : ℝ) / (N n : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [hEv] with n ⟨hn10, _, _, hAB, _⟩
      rw [Real.norm_eq_abs]
      have hNpos : (0 : ℝ) < N n := by dsimp only [N]; exact_mod_cast (show 0 < n - 1 by omega)
      have hAB' : (A n : ℝ) + (B n : ℝ) = (N n : ℝ) := by exact_mod_cast hAB
      have hAeq : (A n : ℝ) = ((n / 2 : ℕ) : ℝ) + (Nat.floor (c * Real.sqrt n) : ℝ) := by
        dsimp only [A]; push_cast; rfl
      have hNeq : (N n : ℝ) = (n : ℝ) - 1 := by dsimp only [N]; rw [Nat.cast_sub (by omega)]; simp
      have hdiv2_lo : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n / 2) + 1 := by omega
        have hR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have hdiv2_hi : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
      have hfl_lo : c * Real.sqrt n - 1 ≤ (Nat.floor (c * Real.sqrt n) : ℝ) := by
        linarith [Nat.lt_floor_add_one (c * Real.sqrt n)]
      have hfl_hi : (Nat.floor (c * Real.sqrt n) : ℝ) ≤ c * Real.sqrt n :=
        Nat.floor_le (by positivity)
      have hrew : Real.sqrt n * (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) -
            2 * c * ((n : ℝ) / (N n : ℝ)) =
          Real.sqrt n * (((A n : ℝ) - (B n : ℝ)) - 2 * c * Real.sqrt n) / (N n : ℝ) := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        field_simp [hNpos.ne']
        nlinarith
      rw [hrew, abs_div, abs_of_pos hNpos, abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      have habs : |((A n : ℝ) - (B n : ℝ)) - 2 * c * Real.sqrt n| ≤ 4 := by
        rw [abs_le]
        constructor <;> linarith
      have := mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg n)
      linarith
    simpa using hdiff_zero.add h1
  -- Step 3: `u n → 0` and `(N n) * u n ^ 2 / 2 → 2 c ^ 2`, `(N n) * u n ^ 4 → 0`.
  have hu_zero : Tendsto (fun n : ℕ ↦ ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hmul := hu_scaled.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    field_simp [hsq]
  have hNu2 : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) ^ 2 / 2)
      atTop (𝓝 (2 * c ^ 2)) := by
    have hNdiv : Tendsto (fun n : ℕ ↦ (N n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      refine hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hNeq : (N n : ℝ) = (n : ℝ) - 1 := by dsimp only [N]; rw [Nat.cast_sub hn]; simp
      rw [hNeq]; field_simp [hnR.ne']
    have hlim := ((hNdiv.mul (hu_scaled.pow 2)).div_const 2)
    have hval : (1 * (2 * c) ^ 2) / 2 = 2 * c ^ 2 := by ring
    rw [hval] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_pow, Real.sq_sqrt hnR.le]
    field_simp [hnR.ne']
  have hNu4 : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) ^ 4)
      atTop (𝓝 0) := by
    have hlim := (hNu2.const_mul 2).mul (hu_zero.pow 2)
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by ring⟩)
  -- Step 4: Exponential factor `(N/2)^N / (A^A * B^B) → exp(-2 c²)`.
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-((N n : ℝ) / 2) *
        ((1 + ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) *
            Real.log (1 + ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) +
          (1 - ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) *
            Real.log (1 - ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)))))
      atTop (𝓝 (Real.exp (-2 * c ^ 2))) := by
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    have hdiff : Tendsto (fun n : ℕ ↦
        -((N n : ℝ) / 2) *
          ((1 + ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) *
              Real.log (1 + ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) +
            (1 - ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) *
              Real.log (1 - ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ))) +
        (N n : ℝ) * (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) ^ 2 / 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hNu4
      filter_upwards [hEv] with n ⟨hn10, _, _, _, hu⟩
      rw [Real.norm_eq_abs]
      set u := ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)
      have hrew : -((N n : ℝ) / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) +
          (N n : ℝ) * u ^ 2 / 2 =
          -((N n : ℝ) / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2) := by
        ring
      rw [hrew, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      calc (N n : ℝ) / 2 * |(1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2|
          ≤ (N n : ℝ) / 2 * (2 * u ^ 4) :=
            mul_le_mul_of_nonneg_left (abs_symm_entropy_sub_sq_le hu) (by positivity)
        _ = (N n : ℝ) * u ^ 4 := by ring
    have htot := hdiff.sub hNu2
    simpa [sub_eq_add_neg] using htot
  -- Step 5: Combine with Stirling's sequence `stirlingSeq k → √π`.
  have hstirling : Tendsto (fun n : ℕ ↦
      Stirling.stirlingSeq (N n) / (Stirling.stirlingSeq (A n) * Stirling.stirlingSeq (B n)))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hN_atTop
    have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hA_atTop
    have h3 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hB_atTop
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq := h1.div (h2.mul h3) (mul_ne_zero hpi hpi)
    have heq : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) =
        1 / Real.sqrt Real.pi := by
      field_simp [hpi]
    rwa [heq] at hq
  have hsqrt_fac : Tendsto (fun n : ℕ ↦
      Real.sqrt n * Real.sqrt ((N n : ℝ) / (2 * (A n : ℝ) * (B n : ℝ))) / 2)
      atTop (𝓝 (1 / Real.sqrt 2)) := by
    have hinner : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (N n : ℝ) / (2 * (A n : ℝ) * (B n : ℝ)) / 4) atTop (𝓝 (1 / 2)) := by
      have hNdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (N n : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at hsub
        have hinv := hsub.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
        dsimp only
        have hnR : (0 : ℝ) < n := by positivity
        have hNeq : (N n : ℝ) = (n : ℝ) - 1 := by dsimp only [N]; rw [Nat.cast_sub (by omega)]; simp
        rw [hNeq]; field_simp [hnR.ne']
      have hden : Tendsto (fun n : ℕ ↦ 1 - (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) ^ 2)
          atTop (𝓝 (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (hu_zero.pow 2)
      simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hden
      have hq := (hNdiv.div hden one_ne_zero).div_const 2
      have hv : (1 : ℝ) / 1 / 2 = 1 / 2 := by norm_num
      rw [hv] at hq
      refine hq.congr' ?_
      filter_upwards [hEv] with n ⟨hn10, hA1, hB1, hAB, hu⟩
      dsimp only [Pi.div_apply]
      have hNpos : (0 : ℝ) < N n := by dsimp only [N]; exact_mod_cast (show 0 < n - 1 by omega)
      have hApos : (0 : ℝ) < A n := by exact_mod_cast hA1
      have hBpos : (0 : ℝ) < B n := by exact_mod_cast hB1
      have hAB' : (A n : ℝ) + (B n : ℝ) = (N n : ℝ) := by exact_mod_cast hAB
      have hden_eq :
          1 - (((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) ^ 2 =
            4 * (A n : ℝ) * (B n : ℝ) / (N n : ℝ) ^ 2 := by
        field_simp [hNpos.ne']
        nlinarith [hAB']
      rw [hden_eq]
      field_simp [hNpos.ne', hApos.ne', hBpos.ne']
    have hsq := (Real.continuous_sqrt.continuousAt.tendsto.comp hinner)
    have heq : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [heq] at hsq
    refine hsq.congr' ?_
    filter_upwards [hEv] with n ⟨hn10, hA1, hB1, _, _⟩
    dsimp only [Function.comp_apply]
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hN0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ A n := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ B n := Nat.cast_nonneg _
    rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      show (n : ℝ) * (N n : ℝ) / (2 * (A n : ℝ) * (B n : ℝ)) =
        (n : ℝ) * ((N n : ℝ) / (2 * (A n : ℝ) * (B n : ℝ))) by ring,
      Real.sqrt_mul hnR]
  -- Combine all three factors.
  have hprod_lim := (hstirling.mul hsqrt_fac).mul hexp_lim
  have hlim_val : (1 / Real.sqrt Real.pi) * (1 / Real.sqrt 2) * Real.exp (-2 * c ^ 2) =
      Real.exp (-2 * c ^ 2) / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul zero_le_two]
    ring
  rw [hlim_val] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [hEv] with n ⟨hn10, hA1, hB1, hAB, _⟩
  have hNpos : (0 : ℝ) < N n := by dsimp only [N]; exact_mod_cast (show 0 < n - 1 by omega)
  have hApos : (0 : ℝ) < A n := by exact_mod_cast hA1
  have hBpos : (0 : ℝ) < B n := by exact_mod_cast hB1
  have hAB' : (A n : ℝ) + (B n : ℝ) = (N n : ℝ) := by exact_mod_cast hAB
  -- Express `C(N, A)` via `stirlingSeq`: `k! = stirlingSeq k * √(2 k) * (k / e)^k`.
  have hfac (k : ℕ) (hk : 1 ≤ k) :
      (k.factorial : ℝ) =
        Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hst : Stirling.stirlingSeq k =
        (k.factorial : ℝ) / (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := rfl
    have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [hst, mul_assoc, div_mul_cancel₀ _ hden]
  have hchoose : ((N n).choose (A n) : ℝ) =
      ((N n).factorial : ℝ) / (((A n).factorial : ℝ) * ((B n).factorial : ℝ)) := by
    have hnat : (N n).choose (A n) * ((A n).factorial * (B n).factorial) = (N n).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show A n ≤ N n by omega)
      simpa [B, mul_assoc] using this
    have hreal : ((N n).choose (A n) : ℝ) * (((A n).factorial : ℝ) * ((B n).factorial : ℝ)) =
        ((N n).factorial : ℝ) := by exact_mod_cast hnat
    have hden : ((A n).factorial : ℝ) * ((B n).factorial : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden hreal
  -- Identify the exponential factor with `(N / 2)^N / (A^A * B^B)`.
  have hexp_eq :
      Real.exp (-((N n : ℝ) / 2) *
        ((1 + ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) *
            Real.log (1 + ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) +
          (1 - ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)) *
            Real.log (1 - ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ)))) =
      ((N n : ℝ) ^ (N n) / ((A n : ℝ) ^ (A n) * (B n : ℝ) ^ (B n))) / (2 : ℝ) ^ (N n) := by
    have h1u : 1 + ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ) = 2 * (A n : ℝ) / (N n : ℝ) := by
      field_simp [hNpos.ne']; linarith
    have h1mu : 1 - ((A n : ℝ) - (B n : ℝ)) / (N n : ℝ) = 2 * (B n : ℝ) / (N n : ℝ) := by
      field_simp [hNpos.ne']; linarith
    rw [h1u, h1mu]
    have harg :
        -((N n : ℝ) / 2) *
          (2 * (A n : ℝ) / (N n : ℝ) * Real.log (2 * (A n : ℝ) / (N n : ℝ)) +
            2 * (B n : ℝ) / (N n : ℝ) * Real.log (2 * (B n : ℝ) / (N n : ℝ))) =
        (N n : ℝ) * Real.log (N n : ℝ) - (A n : ℝ) * Real.log (A n : ℝ) -
          (B n : ℝ) * Real.log (B n : ℝ) - (N n : ℝ) * Real.log 2 := by
      rw [Real.log_div (by positivity) hNpos.ne', Real.log_div (by positivity) hNpos.ne',
        Real.log_mul two_ne_zero hApos.ne', Real.log_mul two_ne_zero hBpos.ne']
      field_simp [hNpos.ne']
      rw [← hAB']
      ring
    rw [harg, Real.exp_sub, Real.exp_sub, Real.exp_sub]
    have hpow (x : ℝ) (hx : 0 < x) (k : ℕ) : Real.exp ((k : ℝ) * Real.log x) = x ^ k := by
      rw [Real.exp_nat_mul, Real.exp_log hx]
    rw [hpow _ hNpos, hpow _ hApos, hpow _ hBpos, hpow _ two_pos]
    field_simp
  rw [hchoose, hfac (N n) (by omega), hfac (A n) hA1, hfac (B n) hB1, hexp_eq]
  have hepow : (Real.exp 1) ^ (N n) = (Real.exp 1) ^ (A n) * (Real.exp 1) ^ (B n) := by
    rw [← pow_add, hAB]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (N n) := by
    have : n = N n + 1 := by dsimp only [N]; omega
    conv_lhs => rw [this, pow_succ']
  have hsq_id :
      Real.sqrt (2 * (N n : ℝ)) / (Real.sqrt (2 * (A n : ℝ)) * Real.sqrt (2 * (B n : ℝ))) =
      Real.sqrt ((N n : ℝ) / (2 * (A n : ℝ) * (B n : ℝ))) := by
    have hden_pos : 0 < Real.sqrt (2 * (A n : ℝ)) * Real.sqrt (2 * (B n : ℝ)) := by positivity
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hApos.ne', hBpos.ne']
  rw [div_pow, div_pow, div_pow, hepow, h2pow]
  have hne1 : Stirling.stirlingSeq (A n) ≠ 0 := by
    have h := (Stirling.stirlingSeq'_pos (A n - 1)).ne'
    simpa [Nat.sub_add_cancel hA1] using h
  have hne2 : Stirling.stirlingSeq (B n) ≠ 0 := by
    have h := (Stirling.stirlingSeq'_pos (B n - 1)).ne'
    simpa [Nat.sub_add_cancel hB1] using h
  have hne3 : (Real.exp 1) ^ (A n) ≠ 0 := by positivity
  have hne4 : (Real.exp 1) ^ (B n) ≠ 0 := by positivity
  have hne5 : (A n : ℝ) ^ (A n) ≠ 0 := by positivity
  have hne6 : (B n : ℝ) ^ (B n) ≠ 0 := by positivity
  have hne7 : (2 : ℝ) ^ (N n) ≠ 0 := by positivity
  have hne8 : Real.sqrt (2 * (A n : ℝ)) ≠ 0 := by positivity
  have hne9 : Real.sqrt (2 * (B n : ℝ)) ≠ 0 := by positivity
  calc Stirling.stirlingSeq (N n) / (Stirling.stirlingSeq (A n) * Stirling.stirlingSeq (B n)) *
        (Real.sqrt n * Real.sqrt ((N n : ℝ) / (2 * (A n : ℝ) * (B n : ℝ))) / 2) *
        ((N n : ℝ) ^ (N n) / ((A n : ℝ) ^ (A n) * (B n : ℝ) ^ (B n)) / (2 : ℝ) ^ (N n))
      = Stirling.stirlingSeq (N n) / (Stirling.stirlingSeq (A n) * Stirling.stirlingSeq (B n)) *
        (Real.sqrt n * (Real.sqrt (2 * (N n : ℝ)) /
          (Real.sqrt (2 * (A n : ℝ)) * Real.sqrt (2 * (B n : ℝ)))) / 2) *
        ((N n : ℝ) ^ (N n) / ((A n : ℝ) ^ (A n) * (B n : ℝ) ^ (B n)) / (2 : ℝ) ^ (N n)) := by
          rw [hsq_id]
    _ = Real.sqrt n * (Stirling.stirlingSeq (N n) * Real.sqrt (2 * (N n : ℝ)) *
          ((N n : ℝ) ^ (N n) / ((Real.exp 1) ^ (A n) * (Real.exp 1) ^ (B n))) /
          (Stirling.stirlingSeq (A n) * Real.sqrt (2 * (A n : ℝ)) *
            ((A n : ℝ) ^ (A n) / (Real.exp 1) ^ (A n)) *
            (Stirling.stirlingSeq (B n) * Real.sqrt (2 * (B n : ℝ)) *
              ((B n : ℝ) ^ (B n) / (Real.exp 1) ^ (B n))))) / (2 * (2 : ℝ) ^ (N n)) := by
          field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9]

/-- **Fact A.1 (`fact:tailgaussian`, `A-gapmaj_var_lb.tex:57-59`)**:
for any constant `c > 0`,
`∑_{i = 0}^{⌊c √n⌋} C(n, ⌊n/2⌋ + i) · i = 2^n √(n / (8 π)) (1 - exp(-2 c²)) + o(2^n √n)`. -/
theorem tailgaussian_asymptotic {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦
      (∑ i ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1),
        (n.choose (n / 2 + i) : ℝ) * (i : ℝ)) -
      (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) / (8 * Real.pi)) * (1 - Real.exp (-2 * c ^ 2))) =o[atTop]
    (fun n : ℕ ↦ (2 : ℝ) ^ n * Real.sqrt n) := by
  rw [Asymptotics.isLittleO_iff_tendsto' (eventually_atTop.mpr ⟨1, fun n hn h0 ↦ by
    have : (0 : ℝ) < (2 : ℝ) ^ n * Real.sqrt n := by positivity
    exact absurd h0 this.ne'⟩)]
  have h0 := tendsto_binomial_gaussian (c := 0) le_rfl
  have hc' := tendsto_binomial_gaussian (c := c) hc.le
  simp only [sq, mul_zero, zero_mul, Real.exp_zero, Nat.floor_zero, add_zero] at h0
  have hsub : Tendsto (fun n : ℕ ↦
      ((Real.sqrt n * ((n - 1).choose (n / 2) : ℝ) / (2 : ℝ) ^ n -
        Real.sqrt n * ((n - 1).choose (n / 2 + Nat.floor (c * Real.sqrt n)) : ℝ) /
          (2 : ℝ) ^ n) / 2))
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi) -
        Real.exp (-2 * c ^ 2) / Real.sqrt (2 * Real.pi)) / 2)) :=
    (h0.sub hc').div_const 2
  have hpar : Tendsto (fun n : ℕ ↦
      (if n % 2 = 1 then
        ∑ i ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1), (n.choose (n / 2 + i) : ℝ) -
          (n.choose (n / 2) : ℝ)
      else 0) / (2 * ((2 : ℝ) ^ n * Real.sqrt n))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * Real.sqrt n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hinv
    · refine div_nonneg ?_ (by positivity)
      split_ifs
      · have h0mem : 0 ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1) :=
          Finset.mem_range.mpr (Nat.succ_pos _)
        have hle := Finset.single_le_sum (f := fun i ↦ (n.choose (n / 2 + i) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) h0mem
        simpa using sub_nonneg.mpr hle
      · exact le_rfl
    · have hden : 0 < 2 * ((2 : ℝ) ^ n * Real.sqrt n) := by positivity
      have hnum : (if n % 2 = 1 then
          ∑ i ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1), (n.choose (n / 2 + i) : ℝ) -
            (n.choose (n / 2) : ℝ)
        else 0) ≤ (2 : ℝ) ^ n := by
        split_ifs
        · have hsub1 : ∑ i ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1),
              (n.choose (n / 2 + i) : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) := by
            have hle_sum : ∑ i ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1),
                (n.choose (n / 2 + i) : ℝ) ≤
                ∑ k ∈ (Finset.range (Nat.floor (c * Real.sqrt n) + 1)).image (fun i ↦ n / 2 + i),
                  (n.choose k : ℝ) := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
            refine hle_sum.trans ?_
            have hsplit_img :
                ∑ k ∈ (Finset.range (Nat.floor (c * Real.sqrt n) + 1)).image (fun i ↦ n / 2 + i),
                  (n.choose k : ℝ) =
                ∑ k ∈ ((Finset.range (Nat.floor (c * Real.sqrt n) + 1)).image
                    (fun i ↦ n / 2 + i)).filter (· < n + 1),
                  (n.choose k : ℝ) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk_in hkf ↦ ?_
              simp only [Finset.mem_filter, not_and, not_lt] at hkf
              have hgt : n < k := by
                have := hkf hk_in
                omega
              exact_mod_cast Nat.choose_eq_zero_of_lt hgt
            rw [hsplit_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
          have h2n : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          linarith [Nat.cast_nonneg (α := ℝ) (n.choose (n / 2))]
        · positivity
      calc _ ≤ (2 : ℝ) ^ n / (2 * ((2 : ℝ) ^ n * Real.sqrt n)) :=
            div_le_div_of_nonneg_right hnum hden.le
        _ = 1 / (2 * Real.sqrt n) := by
            have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2pos]
  have hconst :
      (1 / Real.sqrt (2 * Real.pi) - Real.exp (-2 * c ^ 2) / Real.sqrt (2 * Real.pi)) / 2 -
      Real.sqrt (1 / (8 * Real.pi)) * (1 - Real.exp (-2 * c ^ 2)) = 0 := by
    have h8 : Real.sqrt (1 / (8 * Real.pi)) = 1 / (2 * Real.sqrt (2 * Real.pi)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        show (8 * Real.pi : ℝ) = 2 ^ 2 * (2 * Real.pi) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    rw [h8]
    ring
  have htot := (hsub.add hpar).sub_const
    (Real.sqrt (1 / (8 * Real.pi)) * (1 - Real.exp (-2 * c ^ 2)))
  rw [add_zero, hconst] at htot
  refine htot.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  dsimp only
  have htel := sum_choose_mul_index_eq n (Nat.floor (c * Real.sqrt n)) hn
  have htel' :
      ∑ i ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1),
        (n.choose (n / 2 + i) : ℝ) * (i : ℝ) =
      ((n : ℝ) * (((n - 1).choose (n / 2) : ℝ) -
          ((n - 1).choose (n / 2 + Nat.floor (c * Real.sqrt n)) : ℝ)) +
        if n % 2 = 1 then
          ∑ i ∈ Finset.range (Nat.floor (c * Real.sqrt n) + 1), (n.choose (n / 2 + i) : ℝ) -
            (n.choose (n / 2) : ℝ)
        else 0) / 2 := by
    linarith [htel]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq8 : Real.sqrt ((n : ℝ) / (8 * Real.pi)) =
      Real.sqrt n * Real.sqrt (1 / (8 * Real.pi)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n), mul_one_div]
  rw [htel', hsq8]
  field_simp [h2n, hsqn]
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

end TailGaussian

end Papers.arxiv_2607_07396
