module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2026_22.Defs
import Papers.lipics_ccc_2026_22.WalkMoments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chain-Balance of Interval Set Systems and Fréchet Distance of Random Walks (Section 4)

This module formalizes Section 4 of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`),
entirely under standard Lean axioms (`0` megatheorems, `0` external axioms).

## Main results

* `lemma21_discrepancy_le_frechet` (Lemma 21): upper-bounds the probability that a random
  balanced partition admits a `k`-balanced chain in `ℐ_{n, 1}` by
  `2 n^{3/2} · max_{r < n} ℙ_W[d_F(X_r, Y_{n-r}) ≤ k]` (and hence `O(n^{5/2})` times the
  maximum over `r ≤ n`).
* `lemma22_frechet_random_walks` (Lemma 22): for two independent random walks `X, Y` of total
  length `n`, `ℙ_W[d_F(X, Y) < n^{1/4 - ε}] ≤ exp(-c₁ · min{n^{1/4 - ε}, n^{4ε}})`.
* `theorem23_intervals_not_avg_balanced` (Theorem 23 / Theorem 8): there exists `c > 0` such that
  for all sufficiently large even `n`, `ℐ_{n, 1}` is not an `(ε, k)`-balanced-chain set system for
  `ε > 2 ^ (-c * n ^ (1 / 5))` and `k < n ^ (1 / 5)`.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset

/-! ### 1. Lemma 21: Discrepancy of `ℐ_{n, 1}` and Fréchet Distance -/

section Lemma21

/-- Elementary central binomial lower bound: `16^b ≤ 4 b · C(2b, b)^2` for `b ≥ 1`. -/
private theorem four_mul_cb_sq_ge {b : ℕ} (hb : 1 ≤ b) :
    16 ^ b ≤ 4 * b * (2 * b).choose b ^ 2 := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos b)
    have hrec : (b + 1) * (2 * (b + 1)).choose (b + 1) = 2 * (2 * b + 1) * (2 * b).choose b := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ b
    have hsq : (b + 1) ^ 2 * (2 * (b + 1)).choose (b + 1) ^ 2 =
        4 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2 := by
      have := congrArg (· ^ 2) hrec
      nlinarith
    calc (b + 1) * 16 ^ (b + 1)
        = 16 * (b + 1) * 16 ^ b := by rw [pow_succ]; ring
      _ ≤ 16 * (b + 1) * (4 * b * (2 * b).choose b ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 64 * b * (b + 1) * (2 * b).choose b ^ 2 := by ring
      _ ≤ 16 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4 * (4 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2) := by ring
      _ = 4 * ((b + 1) ^ 2 * (2 * (b + 1)).choose (b + 1) ^ 2) := by rw [hsq]
      _ = (b + 1) * (4 * (b + 1) * (2 * (b + 1)).choose (b + 1) ^ 2) := by ring

/-- Split `f : Fin n → Bool` at position `r ≤ n` into a leftward walk of length `r` and a negated
rightward walk of length `n - r`. -/
private def splitWalk {n : ℕ} (r : ℕ) (hr : r ≤ n) :
    (Fin n → Bool) ≃ (Fin r → Bool) × (Fin (n - r) → Bool) where
  toFun f := (fun j => f ⟨r - 1 - j.val, by omega⟩, fun j => !(f ⟨r + j.val, by omega⟩))
  invFun p i := if h : i.val < r then p.1 ⟨r - 1 - i.val, by omega⟩
    else !(p.2 ⟨i.val - r, by omega⟩)
  left_inv f := by
    funext i
    by_cases h : i.val < r
    · simp only [h, ↓reduceDIte]
      congr 1; ext; simp; omega
    · simp only [h, ↓reduceDIte, Bool.not_not]
      congr 1; ext; simp; omega
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have h : r - 1 - j.val < r := by omega
      dsimp only
      simp only [h, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (show r - 1 - (r - 1 - j.val) = j.val by omega))
    · have h : ¬ r + j.val < r := by omega
      dsimp only
      simp only [h, ↓reduceDIte, Bool.not_not]
      exact congrArg p.2 (Fin.ext (show r + j.val - r = j.val by omega))

/-- Nonempty interval of `Fin n` is `[min', max' + 1)`. -/
private theorem isInterval_eq_Icc_of_nonempty {n : ℕ} {S : Finset (Fin n)}
    (hI : IsInterval S) (hne : S.Nonempty) :
    ∀ x : Fin n, x ∈ S ↔ (S.min' hne).val ≤ x.val ∧ x.val ≤ (S.max' hne).val := by
  obtain ⟨a, b, hab⟩ := hI
  have hmin_mem := S.min'_mem hne
  have hmax_mem := S.max'_mem hne
  have hmin_ab := (hab (S.min' hne)).mp hmin_mem
  have hmax_ab := (hab (S.max' hne)).mp hmax_mem
  intro x
  constructor
  · intro hx
    exact ⟨S.min'_le x hx, S.le_max' x hx⟩
  · rintro ⟨h1, h2⟩
    exact (hab x).mpr ⟨le_trans hmin_ab.1 h1, lt_of_le_of_lt h2 hmax_ab.2⟩

/-- Cardinality of a nonempty interval is `max' - min' + 1`. -/
private theorem card_eq_max_sub_min_add_one {n : ℕ} {S : Finset (Fin n)}
    (hI : IsInterval S) (hne : S.Nonempty) :
    S.card = (S.max' hne).val - (S.min' hne).val + 1 := by
  have hiff := isInterval_eq_Icc_of_nonempty hI hne
  set lo := (S.min' hne).val
  set hi := (S.max' hne).val
  have hle : lo ≤ hi := S.min'_le _ (S.max'_mem hne)
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (hi - lo + 1))))
    (fun x hx => ⟨x.val - lo, by have := (hiff x).mp hx; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 := (hiff x₁).mp hx₁
      have h2 := (hiff x₂).mp hx₂
      have hv : x₁.val - lo = x₂.val - lo := congrArg Fin.val heq
      exact Fin.ext (by omega))
    (fun y _ => ⟨⟨lo + y.val, by have := (S.max' hne).isLt; have := y.isLt; omega⟩,
      (hiff _).mpr ⟨by simp, by simp; have := y.isLt; omega⟩, by ext; simp⟩)).trans
    (Finset.card_fin _)

/-- If `C` is a `k`-balanced maximal chain in `ℐ_{n, 1}` starting at `C 1 = {⟨r, _⟩}`, then
`splitWalk r f` has Fréchet distance at most `k`. -/
private theorem frechetDist_splitWalk_le_of_chain {n : ℕ} (hn : 1 ≤ n) {f : Fin n → Bool}
    {k : ℝ} {C : Fin (Fintype.card (Fin n) + 1) → Finset (Fin n)}
    (hC : IsMaximalChain (intervalSetSystem n 1) C)
    (hbal : ∀ i, |(partSum f (C i) : ℝ)| ≤ k)
    {r : Fin n} (hC1 : C ⟨1, by simp; omega⟩ = {r}) :
    frechetDist
      (fun i : Fin (r.val + 1) => (walk (splitWalk r.val (le_of_lt r.isLt) f).1 i : ℝ))
      (fun j : Fin (n - r.val + 1) => (walk (splitWalk r.val (le_of_lt r.isLt) f).2 j : ℝ)) ≤
        k := by
  have hne : ∀ t : Fin (n + 1), 1 ≤ t.val →
      (C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩).Nonempty := by
    intro t ht
    rw [← Finset.card_pos, hC.2.1]; dsimp only; omega
  have hInt : ∀ t : Fin (n + 1),
      IsInterval (C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩) := fun t =>
    mem_intervalSetSystem_one.mp (hC.1 ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩)
  have hr_mem : ∀ t : Fin (n + 1), (ht : 1 ≤ t.val) →
      r ∈ C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩ := by
    intro t ht
    have hsub : C ⟨1, by simp; omega⟩ ⊆ C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩ :=
      hC.2.2 _ _ (by change 1 ≤ t.val; exact ht)
    exact hsub (by rw [hC1]; simp)
  have hmin_le : ∀ t : Fin (n + 1), (ht : 1 ≤ t.val) →
      ((C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩).min' (hne t ht)).val ≤ r.val :=
    fun t ht => Finset.min'_le _ r (hr_mem t ht)
  have hmax_ge : ∀ t : Fin (n + 1), (ht : 1 ≤ t.val) →
      r.val ≤ ((C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩).max' (hne t ht)).val :=
    fun t ht => Finset.le_max' _ r (hr_mem t ht)
  have hcard_t : ∀ t : Fin (n + 1), (ht : 1 ≤ t.val) →
      ((C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩).max' (hne t ht)).val -
      ((C ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩).min' (hne t ht)).val + 1 = t.val := by
    intro t ht
    have h1 := card_eq_max_sub_min_add_one (hInt t) (hne t ht)
    have h2 := hC.2.1 ⟨t.val, by rw [Fintype.card_fin]; exact t.isLt⟩
    dsimp only at h2
    omega
  -- Define `α : Fin (r + (n - r) + 1) → Fin (r + 1)` and `β : Fin (r + (n - r) + 1) → Fin (n - r +
  -- 1)`.
  have hrn : r.val + (n - r.val) = n := Nat.add_sub_of_le (le_of_lt r.isLt)
  let α : Fin (r.val + (n - r.val) + 1) → Fin (r.val + 1) := fun t =>
    if ht : 1 ≤ t.val then
      ⟨r.val - ((C ⟨t.val, by rw [Fintype.card_fin]; omega⟩).min' (hne ⟨t.val, by omega⟩ ht)).val,
        by omega⟩
    else 0
  let β : Fin (r.val + (n - r.val) + 1) → Fin (n - r.val + 1) := fun t =>
    if ht : 1 ≤ t.val then
      ⟨((C ⟨t.val, by rw [Fintype.card_fin]; omega⟩).max' (hne ⟨t.val, by omega⟩ ht)).val -
        r.val + 1, by
        have := ((C ⟨t.val, by rw [Fintype.card_fin]; omega⟩).max' (hne ⟨t.val, by omega⟩ ht)).isLt
        omega⟩
    else 0
  have hsum_αβ : ∀ t : Fin (r.val + (n - r.val) + 1), (α t).val + (β t).val = t.val := by
    intro t
    by_cases ht : 1 ≤ t.val
    · simp only [α, β, ht, ↓reduceDIte, Fin.val_mk]
      have h1 := hmin_le ⟨t.val, by omega⟩ ht
      have h2 := hmax_ge ⟨t.val, by omega⟩ ht
      have h3 := hcard_t ⟨t.val, by omega⟩ ht
      dsimp only at h1 h2 h3
      omega
    · simp only [α, β, ht, ↓reduceDIte, Fin.val_zero]; omega
  let π : FrechetAlignment r.val (n - r.val) :=
    { α := α
      β := β
      α_zero := by simp [α]
      β_zero := by simp [β]
      α_last := by
        have h1 : 1 ≤ r.val + (n - r.val) := by omega
        ext
        simp only [α, Fin.val_last, h1, ↓reduceDIte, Fin.val_mk]
        have hlast_eq : C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩ = Finset.univ := by
          have : (⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩ :
              Fin (Fintype.card (Fin n) + 1)) = Fin.last (Fintype.card (Fin n)) := by
            ext; simp [hrn]
          rw [this]; exact hC.last_eq_univ
        have hmin0 : ((C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩).min'
            (hne ⟨r.val + (n - r.val), by omega⟩ h1)).val = 0 := by
          have h0mem : (⟨0, by omega⟩ : Fin n) ∈
              C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩ := by
            rw [hlast_eq]; exact Finset.mem_univ _
          have hle := Finset.min'_le _ _ h0mem
          exact Nat.eq_zero_of_le_zero hle
        rw [hmin0]; simp
      β_last := by
        have h1 : 1 ≤ r.val + (n - r.val) := by omega
        ext
        simp only [β, Fin.val_last, h1, ↓reduceDIte, Fin.val_mk]
        have hlast_eq : C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩ = Finset.univ := by
          have : (⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩ :
              Fin (Fintype.card (Fin n) + 1)) = Fin.last (Fintype.card (Fin n)) := by
            ext; simp [hrn]
          rw [this]; exact hC.last_eq_univ
        have hmaxN : ((C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩).max'
            (hne ⟨r.val + (n - r.val), by omega⟩ h1)).val = n - 1 := by
          have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈
              C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩ := by
            rw [hlast_eq]; exact Finset.mem_univ _
          have hge : n - 1 ≤ ((C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩).max'
              (hne ⟨r.val + (n - r.val), by omega⟩ h1)).val :=
            Finset.le_max' _ _ hmem
          have hlt := ((C ⟨r.val + (n - r.val), by rw [Fintype.card_fin]; omega⟩).max'
            (hne ⟨r.val + (n - r.val), by omega⟩ h1)).isLt
          omega
        rw [hmaxN]; omega
      step := fun t => by
        have hs1 := hsum_αβ t.castSucc
        have hs2 := hsum_αβ t.succ
        have hα_le : (α t.castSucc).val ≤ (α t.succ).val := by
          by_cases ht : 1 ≤ t.val
          · have ht1 : 1 ≤ t.castSucc.val := ht
            have ht2 : 1 ≤ t.succ.val := Nat.succ_pos _
            simp only [α, ht1, ht2, ↓reduceDIte, Fin.val_mk]
            have hsub : C ⟨t.castSucc.val, by rw [Fintype.card_fin]; omega⟩ ⊆
                C ⟨t.succ.val, by rw [Fintype.card_fin]; omega⟩ :=
              hC.2.2 _ _ (by change t.val ≤ t.val + 1; omega)
            have hmin_ge : ((C ⟨t.succ.val, by rw [Fintype.card_fin]; omega⟩).min'
                (hne ⟨t.succ.val, by omega⟩ ht2)).val ≤
                ((C ⟨t.castSucc.val, by rw [Fintype.card_fin]; omega⟩).min'
                  (hne ⟨t.castSucc.val, by omega⟩ ht1)).val :=
              Finset.min'_le _ _ (hsub (Finset.min'_mem _ _))
            omega
          · have ht0 : ¬ 1 ≤ t.castSucc.val := ht
            simp only [α, ht0, ↓reduceDIte, Fin.val_zero]; exact Nat.zero_le _
        have hβ_le : (β t.castSucc).val ≤ (β t.succ).val := by
          by_cases ht : 1 ≤ t.val
          · have ht1 : 1 ≤ t.castSucc.val := ht
            have ht2 : 1 ≤ t.succ.val := Nat.succ_pos _
            simp only [β, ht1, ht2, ↓reduceDIte, Fin.val_mk]
            have hsub : C ⟨t.castSucc.val, by rw [Fintype.card_fin]; omega⟩ ⊆
                C ⟨t.succ.val, by rw [Fintype.card_fin]; omega⟩ :=
              hC.2.2 _ _ (by change t.val ≤ t.val + 1; omega)
            have hmax_le : ((C ⟨t.castSucc.val, by rw [Fintype.card_fin]; omega⟩).max'
                (hne ⟨t.castSucc.val, by omega⟩ ht1)).val ≤
                ((C ⟨t.succ.val, by rw [Fintype.card_fin]; omega⟩).max'
                  (hne ⟨t.succ.val, by omega⟩ ht2)).val :=
              Finset.le_max' _ _ (hsub (Finset.max'_mem _ _))
            omega
          · have ht0 : ¬ 1 ≤ t.castSucc.val := ht
            simp only [β, ht0, ↓reduceDIte, Fin.val_zero]; exact Nat.zero_le _
        simp only [Fin.val_castSucc, Fin.val_succ] at hs1 hs2
        omega }
  rw [frechetDist_le_iff]
  refine ⟨π, fun t => ?_⟩
  set g := (splitWalk r.val (le_of_lt r.isLt) f).1
  set h := (splitWalk r.val (le_of_lt r.isLt) f).2
  have hdiff_eq : walk g (π.α t) - walk h (π.β t) = partSum f (C ⟨t.val, by simp; omega⟩) := by
    by_cases ht : 1 ≤ t.val
    · have hα_eq : (π.α t).val =
          r.val - ((C ⟨t.val, by simp; omega⟩).min' (hne ⟨t.val, by omega⟩ ht)).val := by
        simp [π, α, ht]
      have hβ_eq : (π.β t).val =
          ((C ⟨t.val, by simp; omega⟩).max' (hne ⟨t.val, by omega⟩ ht)).val - r.val + 1 := by
        simp [π, β, ht]
      set S := C ⟨t.val, by simp; omega⟩
      have hSiff := isInterval_eq_Icc_of_nonempty (hInt ⟨t.val, by omega⟩) (hne ⟨t.val,
        by omega⟩ ht)
      have hmin := hmin_le ⟨t.val, by omega⟩ ht
      have hmax := hmax_ge ⟨t.val, by omega⟩ ht
      dsimp only at hSiff hmin hmax
      let SL : Finset (Fin n) := S.filter fun x => x.val < r.val
      let SR : Finset (Fin n) := S.filter fun x => r.val ≤ x.val
      have hdisj : Disjoint SL SR := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hunion : SL ∪ SR = S := by
        ext x; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hx
          rcases lt_or_ge x.val r.val with hlt | hge
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr ⟨hx, hge⟩
      have hwalk_g : walk g (π.α t) = partSum f SL := by
        rw [walk_eq_sum, partSum_eq_sum, ← Finset.sum_filter]
        refine Finset.sum_bij
          (fun j hj => ⟨r.val - 1 - j.val, by omega⟩)
          (fun j hj => by
            have hjlt := (Finset.mem_filter.mp hj).2
            rw [hα_eq] at hjlt
            refine Finset.mem_filter.mpr ⟨(hSiff _).mpr ⟨by simp; omega, by simp; omega⟩,
              by simp; omega⟩)
          (fun j₁ _ j₂ _ heq => by
            have hv : r.val - 1 - j₁.val = r.val - 1 - j₂.val := congrArg Fin.val heq
            exact Fin.ext (by omega))
          (fun x hx => by
            have hxS := (hSiff x).mp (Finset.mem_filter.mp hx).1
            have hxr := (Finset.mem_filter.mp hx).2
            refine ⟨⟨r.val - 1 - x.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hα_eq]; simp; omega⟩,
              Fin.ext (by simp; omega)⟩)
          (fun _ _ => rfl)
      have hwalk_h : walk h (π.β t) = -partSum f SR := by
        rw [walk_eq_sum, partSum_eq_sum, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij
          (fun j hj => ⟨r.val + j.val, by omega⟩)
          (fun j hj => by
            have hjlt := (Finset.mem_filter.mp hj).2
            rw [hβ_eq] at hjlt
            refine Finset.mem_filter.mpr ⟨(hSiff _).mpr ⟨by simp; omega, by simp; omega⟩,
              Nat.le_add_right _ _⟩)
          (fun j₁ _ j₂ _ heq => by
            have hv : r.val + j₁.val = r.val + j₂.val := congrArg Fin.val heq
            exact Fin.ext (by omega))
          (fun x hx => by
            have hxS := (hSiff x).mp (Finset.mem_filter.mp hx).1
            have hxr := (Finset.mem_filter.mp hx).2
            refine ⟨⟨x.val - r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hβ_eq]; simp; omega⟩,
              Fin.ext (by simp; omega)⟩)
          (fun j _ => by
            have hneg : ∀ b : Bool, signVal (!b) = -signVal b := fun b => by cases b <;> rfl
            exact hneg (f ⟨r.val + j.val, by omega⟩))
      rw [hwalk_g, hwalk_h, sub_neg_eq_add, ← partSum_union hdisj, hunion]
    · have ht0 : t.val = 0 := by omega
      have hC0 : C ⟨t.val, by simp; omega⟩ = ∅ := by
        have : (⟨t.val, by simp; omega⟩ : Fin (Fintype.card (Fin n) + 1)) = 0 := Fin.ext ht0
        rw [this]; exact hC.zero_eq_empty
      have hα0 : π.α t = 0 := by simp [π, α, ht]
      have hβ0 : π.β t = 0 := by simp [π, β, ht]
      rw [hα0, hβ0, hC0, walk_zero, walk_zero, sub_self, partSum_empty]
  have hcast : ((walk g (π.α t) : ℝ) - (walk h (π.β t) : ℝ)) =
      (partSum f (C ⟨t.val, by simp; omega⟩) : ℝ) := by
    exact_mod_cast hdiff_eq
  rw [hcast]
  exact hbal ⟨t.val, by simp; omega⟩

/-- **Lemma 21 (Discrepancy and Fréchet distance)**: for every even `n ≥ 2` and every `k : ℝ`,
the probability that a uniformly random balanced partition admits a `k`-balanced chain in
`ℐ_{n, 1}` is at most `2 n^{3/2}` times the maximum over `r < n` of the Fréchet-distance
probability `ℙ_W[d_F(X_r, Y_{n-r}) ≤ k]`. -/
theorem lemma21_discrepancy_le_frechet {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (k : ℝ) :
    balancedProb (Fin n) (fun f => HasBalancedChainReal (intervalSetSystem n 1) f k) ≤
      2 * (n : ℝ) ^ ((3 : ℝ) / 2) *
        ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r =>
          pairWalkProb r.val (n - r.val) fun g h =>
            frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k) := by
  classical
  set M := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r =>
    pairWalkProb r.val (n - r.val) fun g h =>
      frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k
  let ev (r : Fin n) : Finset (Fin n → Bool) :=
    Finset.univ.filter fun f =>
      frechetDist
        (fun i => (walk (splitWalk r.val (le_of_lt r.isLt) f).1 i : ℝ))
        (fun j => (walk (splitWalk r.val (le_of_lt r.isLt) f).2 j : ℝ)) ≤ k
  have hsub : (balancedPartitions (Fin n)).filter
        (fun f => HasBalancedChainReal (intervalSetSystem n 1) f k) ⊆
      Finset.univ.biUnion ev := by
    intro f hf
    obtain ⟨C, hC, hbal⟩ := (Finset.mem_filter.mp hf).2
    have hcard1 : (C ⟨1, by simp; omega⟩).card = 1 := hC.2.1 ⟨1, by simp; omega⟩
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
    rw [Finset.mem_biUnion]
    exact ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ f,
      frechetDist_splitWalk_le_of_chain (by omega) hC hbal hr⟩⟩
  have hev_card : ∀ r : Fin n, ((ev r).card : ℝ) ≤ (2 : ℝ) ^ n * M := by
    intro r
    let e := splitWalk r.val (le_of_lt r.isLt)
    have hbij : (ev r).card =
        (Finset.univ.filter fun p : (Fin r.val → Bool) × (Fin (n - r.val) → Bool) =>
          frechetDist (fun i => (walk p.1 i : ℝ)) (fun j => (walk p.2 j : ℝ)) ≤ k).card := by
      refine Finset.card_bij (fun f _ => e f)
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
        (fun f₁ _ f₂ _ h => e.injective h)
        (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change frechetDist (fun i => (walk (e (e.symm p)).1 i : ℝ))
            (fun j => (walk (e (e.symm p)).2 j : ℝ)) ≤ k
          rw [e.apply_symm_apply]
          exact (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
    have hprob := pairWalkProb_eq_div r.val (n - r.val)
      (fun g h => frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k)
    have hpow : (2 : ℝ) ^ r.val * (2 : ℝ) ^ (n - r.val) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt r.isLt)]
    have hleM : pairWalkProb r.val (n - r.val)
        (fun g h => frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k) ≤ M :=
      Finset.le_sup' (f := fun r : Fin n => pairWalkProb r.val (n - r.val) fun g h =>
        frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k) (Finset.mem_univ r)
    rw [hprob, hpow, ← hbij] at hleM
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hleM
    linarith
  have hnum_le : (((balancedPartitions (Fin n)).filter
        (fun f => HasBalancedChainReal (intervalSetSystem n 1) f k)).card : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ n * M := by
    calc _ ≤ ((Finset.univ.biUnion ev).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ r : Fin n, ((ev r).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin n, ((2 : ℝ) ^ n * M) := Finset.sum_le_sum fun r _ => hev_card r
      _ = (n : ℝ) * (2 : ℝ) ^ n * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Lower bound `|balancedPartitions (Fin n)| ≥ 2^n / (2 √n)`.
  have hden_ge : (2 : ℝ) ^ n / (2 * Real.sqrt (n : ℝ)) ≤
    ((balancedPartitions (Fin n)).card : ℝ) := by
    obtain ⟨m, hm⟩ := heven
    have hm1 : 1 ≤ m := by omega
    have hn2m : n = 2 * m := by omega
    rw [card_balancedPartitions_of_even (by rw [Fintype.card_fin]; exact ⟨m, hm⟩),
      Fintype.card_fin, hn2m, Nat.mul_div_right _ zero_lt_two]
    have hcb : (16 : ℝ) ^ m ≤ 4 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
      exact_mod_cast four_mul_cb_sq_ge hm1
    have hsq : ((2 : ℝ) ^ (2 * m)) ^ 2 ≤
        (2 * Real.sqrt ((2 * m : ℕ) : ℝ) * ((2 * m).choose m : ℝ)) ^ 2 := by
      have hlhs : ((2 : ℝ) ^ (2 * m)) ^ 2 = (16 : ℝ) ^ m := by
        rw [← pow_mul, show 2 * m * 2 = 4 * m by ring, pow_mul]; norm_num
      rw [hlhs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; nlinarith [sq_nonneg ((2 * m).choose m : ℝ)]
    have hle : (2 : ℝ) ^ (2 * m) ≤ 2 * Real.sqrt ((2 * m : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
      have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by positivity
      have hpos2 : (0 : ℝ) ≤ 2 * Real.sqrt ((2 * m : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
        positivity
      nlinarith
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [balancedProb_eq_div]
  have hden_pos : (0 : ℝ) < (balancedPartitions (Fin n)).card := by
    exact_mod_cast (balancedPartitions_nonempty_of_even (X :=
      Fin n) (by simpa using heven)).card_pos
  have hpow32 : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.sqrt_eq_rpow]
    conv_lhs => lhs; rw [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
    rw [← Real.rpow_add hn_pos]; norm_num
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ pairWalkProb (⟨0, by omega⟩ : Fin n).val (n - (⟨0, by omega⟩ : Fin n).val)
        (fun g h => frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k) := by
      rw [pairWalkProb_eq_div]; positivity
    exact h0.trans (Finset.le_sup' (f := fun r : Fin n => pairWalkProb r.val (n - r.val) fun g h =>
      frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k)
      (Finset.mem_univ ⟨0, by omega⟩))
  calc (((balancedPartitions (Fin n)).filter
          (fun f => HasBalancedChainReal (intervalSetSystem n 1) f k)).card : ℝ) /
        ((balancedPartitions (Fin n)).card : ℝ)
      ≤ ((n : ℝ) * (2 : ℝ) ^ n * M) / ((2 : ℝ) ^ n / (2 * Real.sqrt (n : ℝ))) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) * M := by field_simp
    _ = 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * M := by rw [hpow32]

end Lemma21

/-! ### 2. Lemma 22 and Theorem 23 / Theorem 8 -/

section Lemma22

/-- Conditional Fréchet-distance bound given `k` large-displacement blocks in `g`. -/
private theorem walkProb_frechet_lt_of_goodBlocks {l r n_bound L M k Δ : ℕ}
    (hML : M * L ≤ l) (hr_le : r ≤ n_bound) (hn_pos : 0 < n_bound)
    (g : Fin l → Bool)
    (hg : k ≤ (Finset.univ.filter fun j : Fin M =>
      4 * Δ ≤ (partSum (fun u : Fin L => g ⟨j.val * L + u.val, by
        have := j.isLt; have := u.isLt
        have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
        nlinarith⟩) Finset.univ).natAbs).card) :
    walkProb r (fun h =>
      frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)) ≤
      Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n_bound : ℝ)) := by
  classical
  obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hg
  let emb : Fin k ↪o Fin M := G.orderEmbOfFin hGcard
  let τ : Fin (2 * k) → Fin (l + 1) := fun m =>
    let j := emb ⟨m.val / 2, by omega⟩
    if Even m.val then ⟨j.val * L, by
      have := j.isLt; have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
      nlinarith⟩
    else ⟨(j.val + 1) * L, by
      have := j.isLt; have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
      nlinarith⟩
  have hτ_mono : Monotone τ := by
    intro m₁ m₂ hle
    change (τ m₁).val ≤ (τ m₂).val
    by_cases hq : m₁.val / 2 = m₂.val / 2
    · have hemb : emb ⟨m₁.val / 2, by omega⟩ = emb ⟨m₂.val / 2, by omega⟩ := by
        congr 1; exact Fin.ext hq
      simp only [τ, hemb]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · nlinarith
      · exfalso; obtain ⟨a, ha⟩ := h2; obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp h1
        have : m₁.val ≤ m₂.val := hle; omega
      · exact le_rfl
    · have hlt : (⟨m₁.val / 2, by omega⟩ : Fin k) < ⟨m₂.val / 2, by omega⟩ := by
        change m₁.val / 2 < m₂.val / 2; have : m₁.val ≤ m₂.val := hle; omega
      have hemb_lt : (emb ⟨m₁.val / 2, by omega⟩).val < (emb ⟨m₂.val / 2, by omega⟩).val :=
        emb.strictMono hlt
      simp only [τ]
      split_ifs <;> nlinarith
  let c : Fin (2 * k) → ℤ := fun m => walk g (τ m)
  have hsep : ∀ j : Fin k, 4 * (Δ : ℝ) ≤
      |((c ⟨2 * j.val + 1, by omega⟩ : ℝ) - (c ⟨2 * j.val, by omega⟩ : ℝ))| := by
    intro j
    have hmem := hGsub (Finset.orderEmbOfFin_mem G hGcard j)
    have hblk := (Finset.mem_filter.mp hmem).2
    have hj_div : (⟨2 * j.val / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
    have hj_div1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
    have h1 : τ ⟨2 * j.val, by omega⟩ = ⟨(emb j).val * L, by
        have := (emb j).isLt; have : ((emb j).val + 1) * L ≤ M * L :=
          Nat.mul_le_mul_right L (by omega)
        nlinarith⟩ := by
      ext; dsimp only [τ]
      simp only [show Even (2 * j.val) from ⟨j.val, by omega⟩, ↓reduceIte, Fin.val_mk]
      rw [hj_div]
    have h2 : τ ⟨2 * j.val + 1, by omega⟩ = ⟨((emb j).val + 1) * L, by
        have := (emb j).isLt; have : ((emb j).val + 1) * L ≤ M * L :=
          Nat.mul_le_mul_right L (by omega)
        nlinarith⟩ := by
      ext; dsimp only [τ]
      simp only [show ¬ Even (2 * j.val + 1) from by rintro ⟨m, hm⟩; omega, ↓reduceIte, Fin.val_mk]
      rw [hj_div1]
    have hdiff : c ⟨2 * j.val + 1, by omega⟩ - c ⟨2 * j.val, by omega⟩ =
        partSum (fun u : Fin L => g ⟨(emb j).val * L + u.val, by
          have := (emb j).isLt; have := u.isLt
          have : ((emb j).val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
          nlinarith⟩) Finset.univ := by
      simp only [c, h1, h2]
      rw [walk_eq_sum, walk_eq_sum, partSum_eq_sum, ← Finset.sum_sub_distrib]
      have hfilt : (∑ x : Fin l,
          ((if x.val < ((emb j).val + 1) * L then signVal (g x) else 0) -
           (if x.val < (emb j).val * L then signVal (g x) else 0))) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin l =>
            (emb j).val * L ≤ x.val ∧ x.val < ((emb j).val + 1) * L), signVal (g x) := by
        have hmul : (emb j).val * L + L = ((emb j).val + 1) * L := by ring
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1' : x.val < ((emb j).val + 1) * L <;>
          by_cases h2' : x.val < (emb j).val * L <;>
          simp [h1', h2']
        omega
      rw [hfilt]
      refine Finset.sum_bij
        (fun x hx => ⟨x.val - (emb j).val * L, by
          have hmemx := (Finset.mem_filter.mp hx).2
          have hmul : (emb j).val * L + L = ((emb j).val + 1) * L := by ring
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ heq => by
          have h1' := (Finset.mem_filter.mp hx₁).2
          have h2' := (Finset.mem_filter.mp hx₂).2
          have hv : x₁.val - (emb j).val * L = x₂.val - (emb j).val * L := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun u _ => ⟨⟨(emb j).val * L + u.val, by
            have := (emb j).isLt; have := u.isLt
            have : ((emb j).val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
            nlinarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp; nlinarith [u.isLt]⟩,
          Fin.ext (by simp)⟩)
        (fun x hx => by
          have h1' := (Finset.mem_filter.mp hx).2
          congr 2; ext; simp; omega)
    have hcast : ((c ⟨2 * j.val + 1, by omega⟩ : ℝ) - (c ⟨2 * j.val, by omega⟩ : ℝ)) =
        ((c ⟨2 * j.val + 1, by omega⟩ - c ⟨2 * j.val, by omega⟩ : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, hdiff, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hblk
  set θ : ℝ := 2 * (k : ℝ) * (Δ : ℝ) / (n_bound : ℝ)
  have hθ : 0 ≤ θ := by positivity
  have hpot := walkProb_reachesTargets_le c Δ hsep hθ r 0 0
  have hmono : walkProb r (fun h =>
        frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)) ≤
      walkProb r (fun h => ReachesTargets c Δ r h 0 0) := by
    rw [walkProb_eq_div, walkProb_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun h hh => by
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_univ _, reachesTargets_of_frechetDist_lt τ hτ_mono hh.2⟩
  refine hmono.trans (hpot.trans ?_)
  rw [potentialPsi_zero_zero, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hr_leR : (r : ℝ) ≤ (n_bound : ℝ) := by exact_mod_cast hr_le
  have h1 : (r : ℝ) * θ ^ 2 / 2 ≤ (n_bound : ℝ) * θ ^ 2 / 2 := by gcongr
  have hn0 : (n_bound : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have h2 : (n_bound : ℝ) * θ ^ 2 / 2 + -2 * (Δ : ℝ) * θ * (k : ℝ) =
      -2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n_bound : ℝ) := by
    simp only [θ]; field_simp; ring
  linarith

/-- Asymmetric version of Lemma 22 when `n / 2 ≤ l ≤ n`. -/
private theorem frechet_random_walks_ge_half :
    ∃ (c₁ : ℝ) (N₀ : ℕ), 0 < c₁ ∧
      ∀ (n l : ℕ) (ε : ℝ), N₀ ≤ n → n / 2 ≤ l → l ≤ n →
        0 < ε → ε < 1 / 4 →
        pairWalkProb l (n - l) (fun g h =>
            frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) <
              (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ≤
          Real.exp (-c₁ * min ((n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ((n : ℝ) ^ (4 * ε))) := by
  -- Constants: with `c₁ = 1 / 10^10` and `N₀ = 2 ^ 68`, `B = n^(1/2 + 2ε) / 10^9 ≥ 16`,
  -- so both terms are `≤ exp(-B)` and `2 exp(-B) ≤ exp(-B/2) ≤ exp(-c₁ min{n^(1/4-ε), n^(4ε)})`.
  refine ⟨1 / 10 ^ 10, 2 ^ 68, by norm_num, ?_⟩
  intro n l ε hn hl_ge hl_le hε0 hε4
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1 ≤ 2 ^ 68) hn)
  set Δ : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 4 - ε))
  have hΔ_ge : (n : ℝ) ^ ((1 : ℝ) / 4 - ε) ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ_pos : 1 ≤ Δ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [h0, Nat.cast_zero] at hΔ_ge
    linarith [Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4 - ε)])
  have hΔ_le : (Δ : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4 - ε) := by
    have h1 : (Δ : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4 - ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - ε) := Real.one_le_rpow hn1 (by linarith)
    linarith
  set L : ℕ := 32 * Δ ^ 2
  set M : ℕ := l / L
  set r : ℕ := n - l
  have hML : M * L ≤ l := Nat.div_mul_le_self l L
  -- Lower bound `M ≥ n / (256 * Δ^2) ≥ (1 / 1024) * n^(1/2 + 2ε)`.
  have hΔ2_le : (Δ : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) := by
    have h1 : (Δ : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le 2
    have h2 : (2 * (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ^ 2 = 4 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) := by
      rw [mul_pow]
      conv_lhs => rhs; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num; congr 2; ring
    linarith
  have hn_half_ge : (2 ^ 34 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : ((2 : ℝ) ^ 34) ^ 2 ≤ (n : ℝ) := by
      rw [← pow_mul]; exact_mod_cast hn
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    simpa [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hpow
  have hM_lb_Δ : (n : ℝ) / (256 * (Δ : ℝ) ^ 2) ≤ (M : ℝ) := by
    have hL_pos : (0 : ℝ) < L := by positivity
    have hlt : (l : ℝ) / (L : ℝ) - 1 < (M : ℝ) := by
      have h1 : l < (M + 1) * L := by
        have := Nat.lt_mul_div_succ l (show 0 < L by positivity)
        rw [mul_comm] at this; exact this
      have h2 : (l : ℝ) < ((M : ℝ) + 1) * (L : ℝ) := by exact_mod_cast h1
      have h3 : (l : ℝ) / (L : ℝ) < (M : ℝ) + 1 := (div_lt_iff₀ hL_pos).mpr h2
      linarith
    have hl_half : (n : ℝ) / 3 ≤ (l : ℝ) := by
      have h1 : n ≤ 2 * l + 1 := by omega
      have h2 : (n : ℝ) ≤ 2 * (l : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 6 ≤ 2 ^ 68) hn)
      linarith
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (256 * (Δ : ℝ) ^ 2) := by
      rw [one_le_div (by positivity)]
      have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith [hΔ2_le, hpow, hn_half_ge, hsq]
    have hL_eq : (L : ℝ) = 32 * (Δ : ℝ) ^ 2 := by simp [L]
    have hdiv : (n : ℝ) / (96 * (Δ : ℝ) ^ 2) ≤ (l : ℝ) / (L : ℝ) := by
      rw [hL_eq]
      calc (n : ℝ) / (96 * (Δ : ℝ) ^ 2) = ((n : ℝ) / 3) / (32 * (Δ : ℝ) ^ 2) := by ring
        _ ≤ (l : ℝ) / (32 * (Δ : ℝ) ^ 2) := div_le_div_of_nonneg_right hl_half (by positivity)
    have hdiff : (n : ℝ) / (256 * (Δ : ℝ) ^ 2) + (n : ℝ) / (256 * (Δ : ℝ) ^ 2) ≤
        (n : ℝ) / (96 * (Δ : ℝ) ^ 2) := by
      have hΔ2pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
      have : (n : ℝ) / (96 * (Δ : ℝ) ^ 2) - 2 * ((n : ℝ) / (256 * (Δ : ℝ) ^ 2)) =
          (n : ℝ) * (1 / 96 - 1 / 128) / (Δ : ℝ) ^ 2 := by ring
      have : 0 ≤ (n : ℝ) * (1 / 96 - 1 / 128) / (Δ : ℝ) ^ 2 := by positivity
      linarith
    linarith
  have hM_lb_pow : (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) / 1024 ≤ (M : ℝ) := by
    have hprod : (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) / 1024 ≤ (n : ℝ) / (256 * (Δ : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) * (256 * (Δ : ℝ) ^ 2)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) * (256 * (4 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε))) := by
            gcongr
        _ = ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε)) * 1024 := by ring
        _ = (n : ℝ) * 1024 := by rw [hprod]
    exact h1.trans hM_lb_Δ
  -- Define good walks `g`: at least `k := M / 24` blocks of length `L` have `|displacement| ≥ 4 Δ`.
  let blockP (w : Fin L → Bool) : Prop := 4 * Δ ≤ (partSum w Finset.univ).natAbs
  let goodBlocks (g : Fin l → Bool) : Finset (Fin M) :=
    Finset.univ.filter fun j : Fin M =>
      blockP (fun u : Fin L => g ⟨j.val * L + u.val, by
        have := j.isLt; have := u.isLt
        have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
        nlinarith⟩)
  set k := M / 24
  have hk_lb : (M : ℝ) / 48 ≤ (k : ℝ) := by
    have hM48 : (48 : ℝ) ≤ (M : ℝ) := by
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      linarith [hM_lb_pow, hn_half_ge, h1]
    have h1 : (M : ℝ) < 24 * ((k : ℝ) + 1) := by
      have hnat : M < 24 * (k + 1) := by omega
      exact_mod_cast hnat
    linarith
  -- Step 1: Probability `g` has fewer than `k` good blocks is at most `exp(-M / 288)`.
  have hbad_g : walkProb l (fun g => (goodBlocks g).card < k) ≤ Real.exp (-(M : ℝ) / 288) :=
    walkProb_few_good_blocks_le hML blockP (walkProb_block_large_ge Δ hΔ_pos)
  -- Step 2: For any fixed good `g` (`k ≤ (goodBlocks g).card`), probability over `h` that
  -- `frechetDist (walk g) (walk h) < Δ` is at most `exp(-2 k² Δ² / n)`.
  have hcond_h : ∀ g : Fin l → Bool, k ≤ (goodBlocks g).card →
      walkProb r (fun h =>
        frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)) ≤
        Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) :=
    fun g hg => walkProb_frechet_lt_of_goodBlocks hML (Nat.sub_le n l)
      (lt_of_lt_of_le (by decide : 0 < 2 ^ 68) hn) g hg
  -- Step 3: Law of total probability over `g : Fin l → Bool` and `h : Fin r → Bool`.
  have htotal : pairWalkProb l r (fun g h =>
        frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) <
          (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ≤
      Real.exp (-(M : ℝ) / 288) + Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) := by
    rw [pairWalkProb_eq_div]
    -- Count pairs `(g, h)` by summing over `g`.
    let badPair : Finset ((Fin l → Bool) × (Fin r → Bool)) :=
      Finset.univ.filter fun p =>
        frechetDist (fun i => (walk p.1 i : ℝ)) (fun j => (walk p.2 j : ℝ)) < (Δ : ℝ)
    have hsub_Δ : (Finset.univ.filter fun p : (Fin l → Bool) × (Fin r → Bool) =>
          frechetDist (fun i => (walk p.1 i : ℝ)) (fun j => (walk p.2 j : ℝ)) <
            (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ⊆ badPair := fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le hp.2 hΔ_ge⟩
    have hfiber_sum : (badPair.card : ℝ) / ((2 : ℝ) ^ l * (2 : ℝ) ^ r) =
        (∑ g : Fin l → Bool, walkProb r (fun h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ))) /
          (2 : ℝ) ^ l := by
      have hcard_eq : badPair.card = ∑ g : Fin l → Bool,
          (Finset.univ.filter fun h : Fin r → Bool =>
            frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)).card := by
        simp only [badPair, Finset.card_filter, Fintype.sum_prod_type]
      rw [hcard_eq, Nat.cast_sum, mul_comm ((2 : ℝ) ^ l) ((2 : ℝ) ^ r), ← div_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun g _ => (walkProb_eq_div r _).symm
    let goodG : Finset (Fin l → Bool) := Finset.univ.filter fun g => k ≤ (goodBlocks g).card
    have hsplit : ∑ g : Fin l → Bool, walkProb r (fun h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)) =
        (∑ g ∈ goodG, walkProb r (fun h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ))) +
        (∑ g ∈ goodGᶜ, walkProb r (fun h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ))) :=
      (Finset.sum_add_sum_compl goodG _).symm
    have hgood_sum : ∑ g ∈ goodG, walkProb r (fun h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)) ≤
        (2 : ℝ) ^ l * Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) := by
      calc _ ≤ ∑ _g ∈ goodG, Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) :=
            Finset.sum_le_sum fun g hg => hcond_h g (Finset.mem_filter.mp hg).2
        _ = (goodG.card : ℝ) * Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ l * Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact_mod_cast (Finset.card_le_univ goodG).trans_eq (by simp)
    have hbad_sum : ∑ g ∈ goodGᶜ, walkProb r (fun h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)) ≤
        (2 : ℝ) ^ l * Real.exp (-(M : ℝ) / 288) := by
      have hcompl_eq : goodGᶜ = Finset.univ.filter fun g : Fin l →
        Bool => (goodBlocks g).card < k := by
        ext g; simp [goodG]
      have hbad_card : ((goodGᶜ).card : ℝ) ≤ (2 : ℝ) ^ l * Real.exp (-(M : ℝ) / 288) := by
        rw [hcompl_eq]
        rw [walkProb_eq_div] at hbad_g
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ l)).mp hbad_g
        linarith
      calc _ ≤ ∑ _g ∈ goodGᶜ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [walkProb_eq_div, div_le_one (by positivity)]
            exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
        _ = ((goodGᶜ).card : ℝ) := by simp
        _ ≤ (2 : ℝ) ^ l * Real.exp (-(M : ℝ) / 288) := hbad_card
    calc (((Finset.univ.filter fun p : (Fin l → Bool) × (Fin r → Bool) =>
            frechetDist (fun i => (walk p.1 i : ℝ)) (fun j => (walk p.2 j : ℝ)) <
              (n : ℝ) ^ ((1 : ℝ) / 4 - ε)).card : ℝ) / ((2 : ℝ) ^ l * (2 : ℝ) ^ r))
        ≤ (badPair.card : ℝ) / ((2 : ℝ) ^ l * (2 : ℝ) ^ r) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_Δ) (by positivity)
      _ = (∑ g : Fin l → Bool, walkProb r (fun h =>
            frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ))) /
            (2 : ℝ) ^ l := hfiber_sum
      _ ≤ ((2 : ℝ) ^ l * Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) +
            (2 : ℝ) ^ l * Real.exp (-(M : ℝ) / 288)) / (2 : ℝ) ^ l := by
          rw [hsplit]
          exact div_le_div_of_nonneg_right (add_le_add hgood_sum hbad_sum) (by positivity)
      _ = Real.exp (-(M : ℝ) / 288) + Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) := by
          have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
          field_simp; ring
  -- Step 4: Compare both exponents against `B = n^(1/2 + 2ε) / 10^9 ≥ 16`.
  set B : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) / 10 ^ 9
  have hB_ge16 : (16 : ℝ) ≤ B := by
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    simp only [B]
    have h234 : (16 : ℝ) * 10 ^ 9 ≤ (2 : ℝ) ^ 34 := by norm_num
    linarith
  have hM_ge_B : B ≤ (M : ℝ) / 288 := by
    simp only [B]; linarith [hM_lb_pow]
  have hk_ge_B : B ≤ 2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ) := by
    have hprod : (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hkΔ : (n : ℝ) / (12288 * (Δ : ℝ)) ≤ (k : ℝ) * (Δ : ℝ) := by
      have h1 : (n : ℝ) / (256 * (Δ : ℝ) ^ 2) / 48 ≤ (k : ℝ) := by linarith [hM_lb_Δ, hk_lb]
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Δ)
      refine le_trans (le_of_eq ?_) h2
      have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hsq : ((n : ℝ) / (12288 * (Δ : ℝ))) ^ 2 ≤ ((k : ℝ) * (Δ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hkΔ 2
    have hdiv_n : 2 * (n : ℝ) / (12288 ^ 2 * (Δ : ℝ) ^ 2) ≤
      2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ) := by
      have h1 : 2 * ((n : ℝ) / (12288 * (Δ : ℝ))) ^ 2 / (n : ℝ) ≤
          2 * ((k : ℝ) * (Δ : ℝ)) ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      refine le_trans (le_of_eq ?_) (by simpa [mul_pow, mul_assoc] using h1)
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
      field_simp
    refine le_trans ?_ hdiv_n
    simp only [B]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) * (12288 ^ 2 * (Δ : ℝ) ^ 2)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 2 +
          2 * ε) * (12288 ^ 2 * (4 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε))) := by
          gcongr
      _ = (4 * 12288 ^ 2) *
          ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε)) := by ring
      _ = (4 * 12288 ^ 2) * (n : ℝ) := by rw [hprod]
      _ ≤ 2 * (n : ℝ) * 10 ^ 9 := by nlinarith
  have hmin_le : min ((n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ((n : ℝ) ^ (4 * ε)) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) := by
    exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hk_neg : -2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ) ≤ -B := by
    have : -2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ) =
        -(2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) := by ring
    linarith
  calc pairWalkProb l r (fun g h =>
        frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) <
          (n : ℝ) ^ ((1 : ℝ) / 4 - ε))
      ≤ Real.exp (-(M : ℝ) / 288) + Real.exp (-2 * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 / (n : ℝ)) := htotal
    _ ≤ Real.exp (-B) + Real.exp (-B) :=
        add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr hk_neg)
    _ = Real.exp (Real.log 2 - B) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]; ring
    _ ≤ Real.exp (-(B / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (-(1 / 10 ^ 10) * min ((n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ((n : ℝ) ^ (4 * ε))) := by
        refine Real.exp_le_exp.mpr ?_
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * ε) := Real.rpow_nonneg hn_pos.le _
        simp only [B]; linarith

/-- **Lemma 22 (Fréchet distance of two independent random walks)**: there exist universal
constants `c₁ > 0` and `N₀ : ℕ` such that for every `n ≥ N₀`, every `l ≤ n`, and every
`ε ∈ (0, 1/4)` (with `(2/3) ln n ≤ n^{1/4 - ε}`), independent random walks `(X, Y)` of lengths
`l` and `n - l` satisfy `ℙ_W[d_F(X, Y) < n^{1/4 - ε}] ≤ exp(-c₁ min{n^{1/4 - ε}, n^{4ε}})`. -/
theorem lemma22_frechet_random_walks :
    ∃ (c₁ : ℝ) (N₀ : ℕ), 0 < c₁ ∧
      ∀ (n l : ℕ) (ε : ℝ), N₀ ≤ n → l ≤ n → 0 < ε → ε < 1 / 4 →
        (2 / 3 : ℝ) * Real.log n ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - ε) →
        pairWalkProb l (n - l) (fun g h =>
            frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) <
              (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ≤
          Real.exp (-c₁ * min ((n : ℝ) ^ ((1 : ℝ) / 4 - ε)) ((n : ℝ) ^ (4 * ε))) := by
  obtain ⟨c₁, N₀, hc₁, hmain⟩ := frechet_random_walks_ge_half
  refine ⟨c₁, N₀, hc₁, fun n l ε hn hl hε0 hε4 _ => ?_⟩
  by_cases hge : n / 2 ≤ l
  · exact hmain n l ε hn hge hl hε0 hε4
  · -- Swap `l` and `n - l` using `frechetDist_symm`.
    have hge' : n / 2 ≤ n - l := by omega
    have hsym : pairWalkProb l (n - l) (fun g h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) <
            (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) =
        pairWalkProb (n - l) (n - (n - l)) (fun g h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) <
            (n : ℝ) ^ ((1 : ℝ) / 4 - ε)) := by
      classical
      have hll : n - (n - l) = l := Nat.sub_sub_self hl
      rw [hll, pairWalkProb_eq_div, pairWalkProb_eq_div, mul_comm ((2 : ℝ) ^ l)]
      congr 2
      refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq => ⟨(q.2, q.1), ?_, rfl⟩)
      · rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, by rw [frechetDist_symm]; exact hp.2⟩
      · rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, by rw [frechetDist_symm]; exact hq.2⟩
    rw [hsym]
    exact hmain n (n - l) ε hn hge' (Nat.sub_le n l) hε0 hε4

end Lemma22

/-! ### 3. Theorem 23 (Theorem 8): `ℐ_{n, 1}` Is Not `(2^{-c n^{1/5}}, n^{1/5})`-Balanced-Chain -/

/-- **Theorem 23 (Theorem 8)**: There exist universal constants `c > 0` and `N₀ : ℕ` such that for
every even `n ≥ N₀`, every `ε > 2 ^ (-c * n ^ (1 / 5))`, and every `k < n ^ (1 / 5)`, the
1-interval set system `ℐ_{n, 1}` is not an `(ε, k)`-balanced-chain set system. -/
theorem theorem23_intervals_not_avg_balanced :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (n : ℕ) (ε k : ℝ), N₀ ≤ n → Even n →
        (2 : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 5)) < ε →
        k < (n : ℝ) ^ ((1 : ℝ) / 5) →
        ¬ IsAvgBalancedChain ε k (intervalSetSystem n 1) := by
  obtain ⟨c₁, N₀, hc₁, hlem22⟩ := lemma22_frechet_random_walks
  -- Plug `ε' = 1 / 20` into Lemma 22: `1 / 4 - 1 / 20 = 1 / 5 = 4 * (1 / 20)`.
  let c : ℝ := c₁ / (4 * Real.log 2)
  have hc_pos : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  -- Pick `N₁` large enough so `(2/3) log n ≤ n^(1/5)` and `2 n^(3/2) ≤ exp((c₁/2) n^(1/5))`.
  let N₁ : ℕ := max N₀ (max 2 (Nat.ceil ((80 / c₁) ^ 20) + 2 ^ 40))
  refine ⟨c, N₁, hc_pos, fun n ε k hn heven hε hk havg => ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_le : (2 / 3 : ℝ) * Real.log n ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    -- `log n = 5 * log(n^(1/5)) ≤ 5 * (n^(1/5) - 1)`? Wait: we need `(2/3) * log n ≤ n^(1/5)`!
    -- Use `log(n^(1/10)) ≤ n^(1/10)`, so `log n ≤ 10 * n^(1/10)`, and `n^(1/10) ≥ 16` for `n ≥
    -- 2^40`!
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 10 : ℝ))
    rw [Real.log_rpow hn_pos] at h1
    have h10 : (16 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h240 : (16 : ℝ) ^ 10 ≤ (n : ℝ) := by
        have h1' : 2 ^ 40 ≤ n := le_trans (le_trans (by omega) (le_max_right _ _))
          (le_trans (le_max_right _ _) hn)
        have : (16 : ℕ) ^ 10 = 2 ^ 40 := by decide
        exact_mod_cast (this ▸ h1')
      have hpow := Real.rpow_le_rpow (by positivity) h240 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow; exact hpow
    have hsq : (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 10 : ℝ)]
  have h21 := lemma21_discrepancy_le_frechet heven hn2 k
  have hsup_le : ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r =>
      pairWalkProb r.val (n - r.val) fun g h =>
        frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k) ≤
      Real.exp (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
    refine Finset.sup'_le _ _ fun r _ => ?_
    have hmono : pairWalkProb r.val (n - r.val) (fun g h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) ≤ k) ≤
        pairWalkProb r.val (n - r.val) (fun g h =>
          frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) <
            (n : ℝ) ^ ((1 : ℝ) / 4 - (1 / 20 : ℝ))) := by
      classical
      rw [pairWalkProb_eq_div, pairWalkProb_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_card fun p hp => by
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, lt_of_le_of_lt hp.2 ?_⟩
        rw [show (1 : ℝ) / 4 - (1 / 20 : ℝ) = (1 : ℝ) / 5 by norm_num]; exact hk
    have h22 := hlem22 n r.val (1 / 20) hn_N₀ (le_of_lt r.isLt) (by norm_num) (by norm_num)
      (by rw [show (1 : ℝ) / 4 - (1 / 20 : ℝ) = (1 : ℝ) / 5 by norm_num]; exact hlog_le)
    have heq22 : min ((n : ℝ) ^ ((1 : ℝ) / 4 - (1 / 20 : ℝ))) ((n : ℝ) ^ (4 * (1 / 20 : ℝ))) =
        (n : ℝ) ^ ((1 : ℝ) / 5) := by norm_num
    rw [heq22] at h22
    exact hmono.trans h22
  have hprob_le : balancedProb (Fin n) (fun f => HasBalancedChainReal (intervalSetSystem n 1) f k) ≤
      2 * (n : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) :=
    h21.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
  -- Show `2 n^(3/2) ≤ exp((c₁ / 2) * n^(1/5))`, hence `prob ≤ exp(-(c₁ / 2) * n^(1/5)) < 2^(-c
  -- n^(1/5)) < ε`.
  have h2n_le : 2 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ Real.exp ((c₁ / 2) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    -- `log(2 n^(3/2)) = log 2 + (3/2) log n ≤ 2 * log n ≤ 2 * (20 * n^(1/20)) = 40 * n^(1/20)`.
    -- Need `40 * n^(1/20) ≤ (c₁ / 2) * n^(1/5)`, i.e. `80 / c₁ ≤ n^(3/20)` (true since `n ≥
    -- (80/c₁)^20`)!
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 20 : ℝ))
    rw [Real.log_rpow hn_pos] at h1
    have hn20 : 80 / c₁ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have hceil : (80 / c₁) ^ 20 ≤ (n : ℝ) := by
        have h1' : Nat.ceil ((80 / c₁) ^ 20) ≤ n :=
          le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1')
      have hpow := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow; exact hpow
    have hn20_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hn1 (by norm_num)
    have hpow_split : (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) ≤
      (n : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hlog_lhs : Real.log (2 * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (c₁ / 2) * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos]
      have hlogn_le : Real.log n ≤ 20 * (n : ℝ) ^ ((1 : ℝ) / 20) := by linarith
      have h40 : 40 * (n : ℝ) ^ ((1 : ℝ) / 20) ≤
        (c₁ / 2) * ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20)) := by
        have h80 : 80 ≤ c₁ * (n : ℝ) ^ ((1 : ℝ) / 20) := by linarith [(div_le_iff₀ hc₁).mp hn20]
        nlinarith [Real.rpow_nonneg hn_pos.le (1 / 20 : ℝ)]
      have h50 : (c₁ / 2) * ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20)) ≤
          (c₁ / 2) * (n : ℝ) ^ ((1 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_left hpow_split (by positivity)
      linarith
    calc 2 * (n : ℝ) ^ ((3 : ℝ) / 2)
        = Real.exp (Real.log (2 * (n : ℝ) ^ ((3 : ℝ) / 2))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((c₁ / 2) * (n : ℝ) ^ ((1 : ℝ) / 5)) := Real.exp_le_exp.mpr hlog_lhs
  have h2pow_eq : (2 : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 5)) =
      Real.exp (-(c₁ / 4) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    simp only [c]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  have hfinal : balancedProb (Fin n) (fun f => HasBalancedChainReal (intervalSetSystem n 1) f k) ≤
      (2 : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
    calc _ ≤ Real.exp ((c₁ / 2) * (n : ℝ) ^ ((1 : ℝ) / 5)) *
              Real.exp (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) :=
            hprob_le.trans (mul_le_mul_of_nonneg_right h2n_le (Real.exp_pos _).le)
      _ = Real.exp (-(c₁ / 2) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(c₁ / 4) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
            refine Real.exp_le_exp.mpr ?_
            have : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hn_pos.le _
            nlinarith
      _ = (2 : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 5)) := h2pow_eq.symm
  have havg' : ε ≤
    balancedProb (Fin n) (fun f => HasBalancedChainReal (intervalSetSystem n 1) f k) := havg
  linarith

end Papers.lipics_ccc_2026_22
