module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.Models
public import CslibFrontier.Probability.Product

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Demand-OR Singleton Recovery and Exact Uniform Random-Neighbour Sampling

Formalizes Sections 5.1 and 5.2 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `or-query-ub.tex:35-164`):

- `demand_or_singleton_primitive` (Lemma `clm:demand-or-query-recover-one-neighbour`):
  exact nonadaptive singleton detection and recovery in `1 + 2 ⌈log₂ n⌉` Demand-OR queries.
- `demand_or_rand_neighbour` (Lemma `lemma:demand-or-query-rand-neighbour`):
  one-round randomised Demand-OR random-neighbour sampler with exact conditional uniformity,
  zero false positives, and detectable failure probability at most `δ` in
  `O(log² n · (1 + log(1/δ)))` queries.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Probability.PMF

/-! ### Reusable Bernoulli PMF and product-expectation helpers -/

/-- Bernoulli distribution on `Bool` with parameter `p ∈ [0, 1]`, returning `true` with
probability `p` and `false` with probability `1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- Pointwise evaluation of `bernoulliPMF`. -/
@[simp] theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by
  simp [bernoulliPMF]

/-- `toReal` evaluation of `bernoulliPMF`. -/
theorem bernoulliPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernoulliPMF p hp0 hp1 b).toReal = if b then p else 1 - p := by
  rw [bernoulliPMF_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal hp0
  · exact ENNReal.toReal_ofReal (by linarith)

/-- Expectation of a product of coordinate functions under a finite product `PMF.pi`. -/
theorem pmfExpect_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) :
    pmfExpect (pi p) (fun ω ↦ ∏ i : ι, f i (ω i)) = ∏ i : ι, pmfExpect (p i) (f i) := by
  rw [pmfExpect_eq_sum]
  have hterm : ∀ ω : ∀ i, α i,
      ((pi p) ω).toReal * ∏ i : ι, f i (ω i) = ∏ i : ι, ((p i (ω i)).toReal * f i (ω i)) := by
    intro ω
    rw [pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i a ↦ (p i a).toReal * f i a)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pmfExpect_eq_sum]

/-- Empty-set probability is zero for a `PMF` on a finite type. -/
theorem pmfProb_empty {Ω : Type*} [Finite Ω] (p : PMF Ω) : pmfProb p ∅ = 0 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [pmfProb_eq_sum]
  simp

/-- Pushforward event probability under `PMF.map` on finite types. -/
theorem pmfProb_map {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂] (p : PMF Ω₁) (f : Ω₁ → Ω₂)
    (E : Set Ω₂) : pmfProb (p.map f) E = pmfProb p (f ⁻¹' E) := by
  classical
  let _ : Fintype Ω₁ := Fintype.ofFinite Ω₁
  let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  rw [pmfProb_eq_sum, pmfProb_eq_sum]
  have hterm : ∀ y : Ω₂,
      (if y ∈ E then ((p.map f) y).toReal else 0) =
      ∑ x : Ω₁, if y = f x ∧ y ∈ E then (p x).toReal else 0 := by
    intro y
    by_cases hy : y ∈ E
    · simp only [hy, ↓reduceIte, and_true, PMF.map_apply, tsum_fintype]
      rw [ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    · simp only [hy, ↓reduceIte, and_false, Finset.sum_const_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (f x)]
  · simp only [true_and, Set.mem_preimage]
  · intro y _ hy; simp [hy]
  · simp

/-- Finite union bound over a `Finset` for `pmfProb`. -/
theorem pmfProb_biUnion_le {Ω ι : Type*} [Finite Ω] (p : PMF Ω) (s : Finset ι)
    (E : ι → Set Ω) :
    pmfProb p (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, pmfProb p (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    rw [pmfProb_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (pmfProb_union_le p (E a) (⋃ i ∈ s, E i)).trans (add_le_add le_rfl ih)

/-- Pointwise congruence for `pmfExpect`. -/
theorem pmfExpect_congr_fun {Ω : Type*} [Fintype Ω] (p : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω = g ω) : pmfExpect p f = pmfExpect p g := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ by rw [h ω]

/-- Equivariance of `pmfProb` under a measure-preserving bijection `e : Ω ≃ Ω`. -/
theorem pmfProb_equiv {Ω : Type*} [Finite Ω] (p : PMF Ω) (e : Ω ≃ Ω)
    (hp : ∀ ω, p (e ω) = p ω) (E F : Set Ω) (hEF : ∀ ω, e ω ∈ F ↔ ω ∈ E) :
    pmfProb p F = pmfProb p E := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [pmfProb_eq_sum, pmfProb_eq_sum]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hp ω, hEF ω]

/-! ### Section 5.1: Exact Nonadaptive Singleton Primitive -/

/-- Outcome of the exact nonadaptive singleton detection and recovery primitive. -/
inductive SingletonOutcome (n : ℕ) where
  | empty : SingletonOutcome n
  | single (v : Fin n) : SingletonOutcome n
  | multi : SingletonOutcome n
  deriving DecidableEq

/-- Query budget `1 + 2 ⌈log₂ n⌉` for the singleton primitive. -/
def singletonQueryCount (n : ℕ) : ℕ := 1 + 2 * Nat.clog 2 n

/-- Unfolding equation for `singletonQueryCount`. -/
@[simp] theorem singletonQueryCount_eq (n : ℕ) :
    singletonQueryCount n = 1 + 2 * Nat.clog 2 n := by rfl

/-- The deterministic list of `1 + 2 ⌈log₂ n⌉` Demand-OR queries for `(u, S)`. -/
def singletonQueries {n : ℕ} (u : Fin n) (S : Finset (Fin n)) : List (DemandORQuery n) :=
  ⟨u, S⟩ ::
    ((List.finRange (Nat.clog 2 n)).flatMap fun i ↦
      [⟨u, S.filter fun v ↦ !v.1.testBit i.1⟩, ⟨u, S.filter fun v ↦ v.1.testBit i.1⟩])

/-- Length of `singletonQueries` is `singletonQueryCount n`. -/
theorem singletonQueries_length {n : ℕ} (u : Fin n) (S : Finset (Fin n)) :
    (singletonQueries u S).length = singletonQueryCount n := by
  simp only [singletonQueries, singletonQueryCount, List.length_cons, List.length_flatMap,
    List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_finRange]
  omega

/-- Pure postprocessing of the `1 + 2 d` boolean answers of `singletonQueries`. -/
def decodeSingletonAnswers {n : ℕ} (ans : Fin (singletonQueryCount n) → Bool) :
    SingletonOutcome n :=
  if ans ⟨0, by simp [singletonQueryCount]⟩ = false then
    .empty
  else
    let d := Nat.clog 2 n
    let uniqueBits : Bool :=
      (List.finRange d).all fun i ↦
        ans ⟨1 + 2 * i.1, by simp [singletonQueryCount]; omega⟩ !=
          ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩
    if uniqueBits then
      match (List.finRange n).find? fun v ↦
          (List.finRange d).all fun i ↦
            v.1.testBit i.1 == ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩ with
      | some v => .single v
      | none => .multi
    else
      .multi

/-- Helper: indexing into `flatMap` of 2-element lists over `List.finRange d`. -/
private lemma flatMap_pair_getElem {α : Type*} (d : ℕ) (f₀ f₁ : Fin d → α) (i : Fin d) :
    (((List.finRange d).flatMap fun j ↦ [f₀ j, f₁ j])[2 * i.1]'(by
      simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul, List.length_finRange]
      omega) = f₀ i) ∧
    (((List.finRange d).flatMap fun j ↦ [f₀ j, f₁ j])[2 * i.1 + 1]'(by
      simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul, List.length_finRange]
      omega) = f₁ i) := by
  have hgen : ∀ (m : ℕ) (g₀ g₁ : Fin m → α) (k : Fin m),
      (((List.finRange m).flatMap fun j ↦ [g₀ j, g₁ j])[2 * k.1]'(by
        simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul, List.length_finRange]
        omega) = g₀ k) ∧
      (((List.finRange m).flatMap fun j ↦ [g₀ j, g₁ j])[2 * k.1 + 1]'(by
        simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul, List.length_finRange]
        omega) = g₁ k) := by
    intro m
    induction m with
    | zero => intro _ _ k; exact Fin.elim0 k
    | succ m ih =>
      intro g₀ g₁ k
      have heq : (List.finRange (m + 1)).flatMap (fun j ↦ [g₀ j, g₁ j]) =
          ((List.finRange m).flatMap fun j ↦ [g₀ j.castSucc, g₁ j.castSucc]) ++
            [g₀ (Fin.last m), g₁ (Fin.last m)] := by
        simp only [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.flatMap_map]
      have hlen : ((List.finRange m).flatMap fun j ↦ [g₀ j.castSucc, g₁ j.castSucc]).length =
          2 * m := by
        simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul, List.length_finRange]
        omega
      have hget : ∀ {l₁ l₂ : List α} (h : l₁ = l₂) {idx : ℕ} (hi : idx < l₁.length),
          l₁[idx]'hi = l₂[idx]'(h ▸ hi) := by
        rintro _ _ rfl _ _; rfl
      by_cases hkm : k.1 < m
      · let k' : Fin m := ⟨k.1, hkm⟩
        have hk_eq : k'.castSucc = k := Fin.ext rfl
        have hih := ih (fun j ↦ g₀ j.castSucc) (fun j ↦ g₁ j.castSucc) k'
        constructor
        · rw [hget heq, List.getElem_append_left (by omega)]
          exact hih.1.trans (congrArg g₀ hk_eq)
        · rw [hget heq, List.getElem_append_left (by omega)]
          exact hih.2.trans (congrArg g₁ hk_eq)
      · have hk_eq : k = Fin.last m := Fin.ext (by simp; omega)
        subst hk_eq
        constructor
        · rw [hget heq, List.getElem_append_right (by simp [hlen])]
          simp [hlen]
        · rw [hget heq, List.getElem_append_right (by simp [hlen])]
          simp [hlen]
  exact hgen d f₀ f₁ i

/-- Exactness of `decodeSingletonAnswers` applied to Demand-OR answers on `singletonQueries`. -/
theorem decodeSingletonAnswers_spec {n : ℕ} (G : BipartiteGraph n) (u : Fin n)
    (S : Finset (Fin n)) :
    let ans : Fin (singletonQueryCount n) → Bool := fun idx ↦
      demOR G ((singletonQueries u S)[idx.1]'(by
        rw [singletonQueries_length]; exact idx.isLt))
    let out := decodeSingletonAnswers ans
    (out = .empty ↔ (leftNeighborsIn G S u).card = 0) ∧
    (∀ v : Fin n, out = .single v ↔ leftNeighborsIn G S u = {v}) ∧
    (out = .multi ↔ 2 ≤ (leftNeighborsIn G S u).card) := by
  classical
  set d := Nat.clog 2 n
  set N := leftNeighborsIn G S u
  set ans : Fin (singletonQueryCount n) → Bool := fun idx ↦
    demOR G ((singletonQueries u S)[idx.1]'(by
      rw [singletonQueries_length]; exact idx.isLt))
  have hans0 : ans ⟨0, by simp [singletonQueryCount]⟩ = true ↔ N.Nonempty := by
    simp only [ans, singletonQueries, List.getElem_cons_zero, demOR_eq_true_iff,
      Finset.Nonempty, N, mem_leftNeighborsIn]
  have hans_bit0 : ∀ i : Fin d,
      ans ⟨1 + 2 * i.1, by simp [singletonQueryCount]; omega⟩ = true ↔
        ∃ v ∈ N, v.1.testBit i.1 = false := by
    intro i
    have hget : (singletonQueries u S)[1 + 2 * i.1]'(by
        rw [singletonQueries_length]; simp [singletonQueryCount]; omega) =
        ⟨u, S.filter fun v ↦ !v.1.testBit i.1⟩ := by
      have h1 : 1 + 2 * i.1 = (2 * i.1) + 1 := by omega
      simp only [singletonQueries, h1, List.getElem_cons_succ]
      exact (flatMap_pair_getElem d
        (fun j ↦ DemandORQuery.mk u (S.filter fun v ↦ !v.1.testBit j.1))
        (fun j ↦ DemandORQuery.mk u (S.filter fun v ↦ v.1.testBit j.1)) i).1
    dsimp only [ans]
    rw [hget, demOR_eq_true_iff]
    constructor
    · rintro ⟨v, hv, huv⟩
      rw [Finset.mem_filter] at hv
      exact ⟨v, mem_leftNeighborsIn.mpr ⟨hv.1, huv⟩, by simpa using hv.2⟩
    · rintro ⟨v, hv, hbit⟩
      rw [mem_leftNeighborsIn] at hv
      exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, by simp [hbit]⟩, hv.2⟩
  have hans_bit1 : ∀ i : Fin d,
      ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩ = true ↔
        ∃ v ∈ N, v.1.testBit i.1 = true := by
    intro i
    have hget : (singletonQueries u S)[1 + 2 * i.1 + 1]'(by
        rw [singletonQueries_length]; simp [singletonQueryCount]; omega) =
        ⟨u, S.filter fun v ↦ v.1.testBit i.1⟩ := by
      have h1 : 1 + 2 * i.1 + 1 = (2 * i.1 + 1) + 1 := by omega
      simp only [singletonQueries, h1, List.getElem_cons_succ]
      exact (flatMap_pair_getElem d
        (fun j ↦ DemandORQuery.mk u (S.filter fun v ↦ !v.1.testBit j.1))
        (fun j ↦ DemandORQuery.mk u (S.filter fun v ↦ v.1.testBit j.1)) i).2
    dsimp only [ans]
    rw [hget, demOR_eq_true_iff]
    constructor
    · rintro ⟨v, hv, huv⟩
      rw [Finset.mem_filter] at hv
      exact ⟨v, mem_leftNeighborsIn.mpr ⟨hv.1, huv⟩, hv.2⟩
    · rintro ⟨v, hv, hbit⟩
      rw [mem_leftNeighborsIn] at hv
      exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, hbit⟩, hv.2⟩
  -- Key bit-uniqueness lemma: distinct vertices in `Fin n` differ on some bit `< d`.
  have hbit_inj : ∀ v w : Fin n, (∀ i : Fin d, v.1.testBit i.1 = w.1.testBit i.1) → v = w := by
    intro v w hbits
    have hn_le : n ≤ 2 ^ d := Nat.le_pow_clog (by omega : 1 < 2) n
    ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hid : i < d
    · exact hbits ⟨i, hid⟩
    · have hpow : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le v.isLt (hn_le.trans hpow)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w.isLt (hn_le.trans hpow))]
  -- Classify the 3 mutually exclusive cases of `N.card`.
  have hcase0 : N.card = 0 → decodeSingletonAnswers ans = .empty := by
    intro h0
    have hnot : ¬ N.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact not_not.mpr (Finset.card_eq_zero.mp h0)
    have hf : ans ⟨0, by simp [singletonQueryCount]⟩ = false := by
      cases hb : ans ⟨0, by simp [singletonQueryCount]⟩
      · rfl
      · exact absurd (hans0.mp hb) hnot
    simp [decodeSingletonAnswers, hf]
  have hcase1 : ∀ v : Fin n, N = {v} → decodeSingletonAnswers ans = .single v := by
    intro v hNv
    have hne : N.Nonempty := ⟨v, by simp [hNv]⟩
    have ht : ans ⟨0, by simp [singletonQueryCount]⟩ = true := hans0.mpr hne
    have hbit0_eq : ∀ i : Fin d,
        ans ⟨1 + 2 * i.1, by simp [singletonQueryCount]; omega⟩ = !v.1.testBit i.1 := by
      intro i
      cases hb : v.1.testBit i.1
      · simp only [Bool.not_false]
        exact (hans_bit0 i).mpr ⟨v, by simp [hNv], hb⟩
      · simp only [Bool.not_true]
        cases ha : ans ⟨1 + 2 * i.1, by simp [singletonQueryCount]; omega⟩
        · rfl
        · rcases (hans_bit0 i).mp ha with ⟨w, hw, hwb⟩
          rw [hNv, Finset.mem_singleton] at hw
          subst hw; simp [hb] at hwb
    have hbit1_eq : ∀ i : Fin d,
        ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩ = v.1.testBit i.1 := by
      intro i
      cases hb : v.1.testBit i.1
      · cases ha : ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩
        · rfl
        · rcases (hans_bit1 i).mp ha with ⟨w, hw, hwb⟩
          rw [hNv, Finset.mem_singleton] at hw
          subst hw; simp [hb] at hwb
      · exact (hans_bit1 i).mpr ⟨v, by simp [hNv], hb⟩
    have huniq : ((List.finRange d).all fun i ↦
        ans ⟨1 + 2 * i.1, by simp [singletonQueryCount]; omega⟩ !=
          ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩) = true := by
      rw [List.all_eq_true]
      intro i _
      have h0i := hbit0_eq i
      have h1i := hbit1_eq i
      simp only [h0i, h1i]
      cases v.1.testBit i.1 <;> rfl
    have hpred : ∀ w : Fin n,
        ((List.finRange d).all fun i ↦
          w.1.testBit i.1 == ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩) = true ↔
        w = v := by
      intro w
      rw [List.all_eq_true]
      constructor
      · intro hall
        exact hbit_inj w v fun i ↦ by
          have hi := hall i (List.mem_finRange i)
          rw [hbit1_eq i, beq_iff_eq] at hi
          exact hi
      · rintro rfl i _
        rw [hbit1_eq i, beq_self_eq_true]
    have hfind : ((List.finRange n).find? fun w ↦
        (List.finRange d).all fun i ↦
          w.1.testBit i.1 == ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩) =
        some v := by
      cases hres : (List.finRange n).find? fun w ↦
          (List.finRange d).all fun i ↦
            w.1.testBit i.1 == ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩ with
      | none =>
        have hfalse := List.find?_eq_none.mp hres v (List.mem_finRange v)
        have htrue := (hpred v).mpr rfl
        exact absurd htrue hfalse
      | some w =>
        have hw := List.find?_some hres
        rw [(hpred w).mp hw]
    unfold decodeSingletonAnswers
    simp only [ht, Bool.true_eq_false, ↓reduceIte, d] at huniq hfind ⊢
    rw [huniq]
    simp only [↓reduceIte, hfind]
  have hcase2 : 2 ≤ N.card → decodeSingletonAnswers ans = .multi := by
    intro h2
    have hne : N.Nonempty := Finset.card_pos.mp (by omega)
    have ht : ans ⟨0, by simp [singletonQueryCount]⟩ = true := hans0.mpr hne
    obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
    have hdiff : ∃ i : Fin d, v₁.1.testBit i.1 ≠ v₂.1.testBit i.1 := by
      by_contra hall
      push Not at hall
      exact hne12 (hbit_inj v₁ v₂ hall)
    rcases hdiff with ⟨i₀, hi₀⟩
    have hboth0 : ans ⟨1 + 2 * i₀.1, by simp [singletonQueryCount]; omega⟩ = true := by
      rw [hans_bit0 i₀]
      cases h1 : v₁.1.testBit i₀.1
      · exact ⟨v₁, hv₁, h1⟩
      · cases h2' : v₂.1.testBit i₀.1
        · exact ⟨v₂, hv₂, h2'⟩
        · exact absurd (h1.trans h2'.symm) hi₀
    have hboth1 : ans ⟨1 + 2 * i₀.1 + 1, by simp [singletonQueryCount]; omega⟩ = true := by
      rw [hans_bit1 i₀]
      cases h1 : v₁.1.testBit i₀.1
      · cases h2' : v₂.1.testBit i₀.1
        · exact absurd (h1.trans h2'.symm) hi₀
        · exact ⟨v₂, hv₂, h2'⟩
      · exact ⟨v₁, hv₁, h1⟩
    have hnotuniq : ((List.finRange d).all fun i ↦
        ans ⟨1 + 2 * i.1, by simp [singletonQueryCount]; omega⟩ !=
          ans ⟨1 + 2 * i.1 + 1, by simp [singletonQueryCount]; omega⟩) = false := by
      rw [List.all_eq_false]
      exact ⟨i₀, List.mem_finRange i₀, by simp [hboth0, hboth1]⟩
    unfold decodeSingletonAnswers
    simp only [ht, Bool.true_eq_false, ↓reduceIte, d] at hnotuniq ⊢
    rw [hnotuniq]
    simp
  -- Deduce all three biconditionals from the three exhaustive cases.
  refine ⟨⟨fun he ↦ ?_, hcase0⟩, fun v ↦ ⟨fun hs ↦ ?_, hcase1 v⟩, ⟨fun hm ↦ ?_, hcase2⟩⟩
  · by_contra hne0
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hne0) with h1 | h2
    · obtain ⟨v, hNv⟩ := Finset.card_eq_one.mp h1.symm
      rw [hcase1 v hNv] at he; cases he
    · rw [hcase2 (by omega)] at he; cases he
  · by_cases h0 : N.card = 0
    · rw [hcase0 h0] at hs; cases hs
    · rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr h0) with h1 | h2
      · obtain ⟨w, hNw⟩ := Finset.card_eq_one.mp h1.symm
        rw [hcase1 w hNw] at hs
        cases hs; exact hNw
      · rw [hcase2 (by omega)] at hs; cases hs
  · by_contra hlt2
    rcases (by omega : N.card = 0 ∨ N.card = 1) with h0 | h1
    · rw [hcase0 h0] at hm; cases hm
    · obtain ⟨v, hNv⟩ := Finset.card_eq_one.mp h1
      rw [hcase1 v hNv] at hm; cases hm

/-- **Lemma `clm:demand-or-query-recover-one-neighbour`** (`or-query-ub.tex:38`):
For any `u ∈ L` and `S ⊆ R`, there is a 1-round deterministic Demand-OR algorithm using
`1 + 2 ⌈log₂ n⌉` queries that exactly distinguishes `|N(u) ∩ S| = 0`, `|N(u) ∩ S| = 1`, and
`|N(u) ∩ S| ≥ 2`, recovering the unique neighbour in the singleton case. -/
def singletonAlg {n : ℕ} (u : Fin n) (S : Finset (Fin n)) :
    DetDemandORAlg n (SingletonOutcome n) 1 (singletonQueryCount n) :=
  DetDemandORAlg.step (singletonQueries u S) (le_of_eq (singletonQueries_length u S)) fun ans ↦
    DetDemandORAlg.done (decodeSingletonAnswers fun idx ↦
      ans ⟨idx.1, by rw [singletonQueries_length]; exact idx.isLt⟩)

/-- Exact correctness of `singletonAlg` (Lemma `clm:demand-or-query-recover-one-neighbour`). -/
theorem demand_or_singleton_primitive {n : ℕ} (u : Fin n) (S : Finset (Fin n))
    (G : BipartiteGraph n) :
    ((singletonAlg u S).eval G = .empty ↔ (leftNeighborsIn G S u).card = 0) ∧
    (∀ v : Fin n, (singletonAlg u S).eval G = .single v ↔ leftNeighborsIn G S u = {v}) ∧
    ((singletonAlg u S).eval G = .multi ↔ 2 ≤ (leftNeighborsIn G S u).card) := by
  have heval : (singletonAlg u S).eval G =
      decodeSingletonAnswers (fun idx ↦ demOR G ((singletonQueries u S)[idx.1]'(by
        rw [singletonQueries_length]; exact idx.isLt))) := by
    simp [singletonAlg, DetDemandORAlg.eval_step, DetDemandORAlg.eval_done]
  rw [heval]
  exact decodeSingletonAnswers_spec G u S

/-! ### Section 5.2: Exact Uniform Random-Neighbour Sampling with Detectable Failure -/

/-- Outcome of the one-round Demand-OR random-neighbour sampler. -/
inductive SampleOutcome (n : ℕ) where
  | noNbr : SampleOutcome n
  | nbr (v : Fin n) : SampleOutcome n
  | fail : SampleOutcome n
  deriving DecidableEq

/-- Number of repetitions per scale `T(δ) = max 1 ⌈8 log(1 / δ)⌉₊`. -/
noncomputable def samplerTrials (δ : ℝ) : ℕ := max 1 ⌈8 * Real.log (1 / δ)⌉₊

/-- Query count of one call to the Demand-OR random-neighbour sampler:
`1 + (d + 1) * T * (1 + 2 d)` where `d = ⌈log₂ n⌉` and `T = samplerTrials δ`. -/
noncomputable def samplerQueryCount (n : ℕ) (T : ℕ) : ℕ :=
  1 + (Nat.clog 2 n + 1) * T * singletonQueryCount n

/-- Random tape for one call to the Demand-OR random-neighbour sampler: independent indicators
for each scale `j ∈ {0, ..., d}`, trial `t ∈ {0, ..., T - 1}`, and right vertex `v ∈ Fin n`. -/
abbrev SamplerTape (n T : ℕ) : Type := Fin (Nat.clog 2 n + 1) × Fin T × Fin n → Bool

/-- Product distribution on `SamplerTape n T`: coordinate `(j, t, v)` is `true` with probability
`2^{-j}`. -/
noncomputable def samplerDist (n T : ℕ) : PMF (SamplerTape n T) :=
  pi fun p : Fin (Nat.clog 2 n + 1) × Fin T × Fin n ↦
    bernoulliPMF (((2 : ℝ) ^ p.1.1)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

/-- Lexicographic list of all `(j, t)` scale-trial pairs. -/
def scaleTrialPairs (n T : ℕ) : List (Fin (Nat.clog 2 n + 1) × Fin T) :=
  (List.finRange (Nat.clog 2 n + 1)).flatMap fun j ↦ (List.finRange T).map fun t ↦ (j, t)

/-- Length of `scaleTrialPairs n T`. -/
theorem scaleTrialPairs_length (n T : ℕ) :
    (scaleTrialPairs n T).length = (Nat.clog 2 n + 1) * T := by
  simp only [scaleTrialPairs, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- The 1-round list of Demand-OR queries issued by the sampler for fixed tape `ω`. -/
def samplerQueries {n T : ℕ} (u : Fin n) (S : Finset (Fin n)) (ω : SamplerTape n T) :
    List (DemandORQuery n) :=
  ⟨u, S⟩ ::
    ((scaleTrialPairs n T).flatMap fun jt ↦
      singletonQueries u (S.filter fun v ↦ ω (jt.1, jt.2, v) = true))

/-- Length of `samplerQueries` equals `samplerQueryCount n T`. -/
theorem samplerQueries_length {n T : ℕ} (u : Fin n) (S : Finset (Fin n)) (ω : SamplerTape n T) :
    (samplerQueries u S ω).length = samplerQueryCount n T := by
  simp only [samplerQueries, samplerQueryCount, List.length_cons, List.length_flatMap]
  have hmap : ((scaleTrialPairs n T).map fun jt ↦
      (singletonQueries u (S.filter fun v ↦ ω (jt.1, jt.2, v) = true)).length) =
      List.replicate ((Nat.clog 2 n + 1) * T) (singletonQueryCount n) := by
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, scaleTrialPairs_length], fun x hx ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨jt, _, rfl⟩
    exact singletonQueries_length _ _
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

/-- Helper: extracting the `k`-th slice of a `flatMap` of fixed-length `m` lists. -/
private lemma flatMap_fixed_getElem {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hflen : ∀ a ∈ l, (f a).length = m) (idx : Fin l.length) (off : Fin m) :
    (l.flatMap f)[idx.1 * m + off.1]'(by
      have hlen : (l.flatMap f).length = l.length * m := by
        rw [List.length_flatMap]
        have hm : l.map (fun a ↦ (f a).length) = List.replicate l.length m :=
          List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hflen a ha⟩
        rw [hm, List.sum_replicate, smul_eq_mul]
      rw [hlen]
      have : idx.1 * m + off.1 < (idx.1 + 1) * m := by nlinarith [off.isLt]
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right m idx.isLt)) =
    (f (l[idx.1]'idx.isLt))[off.1]'(by
      rw [hflen _ (List.getElem_mem idx.isLt)]; exact off.isLt) := by
  induction l with
  | nil => exact Fin.elim0 idx
  | cons a l ih =>
    have ha_len : (f a).length = m := hflen a (List.mem_cons_self)
    have hcons : ((a :: l).flatMap f) = f a ++ l.flatMap f := rfl
    have hget : ∀ {l₁ l₂ : List β} (h : l₁ = l₂) {k : ℕ} (hk : k < l₁.length),
        l₁[k]'hk = l₂[k]'(h ▸ hk) := by rintro _ _ rfl _ _; rfl
    rcases idx with ⟨idx_val, hidx_lt⟩
    cases idx_val with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [hget hcons, List.getElem_append_left (by rw [ha_len]; exact off.isLt)]
      simp only [List.getElem_cons_zero]
    | succ r =>
      have hr : r < l.length := by simp only [List.length_cons] at hidx_lt; omega
      have hge : (f a).length ≤ (r + 1) * m + off.1 := by
        rw [ha_len, Nat.succ_mul]; omega
      rw [hget hcons, List.getElem_append_right hge]
      have hsub : (r + 1) * m + off.1 - (f a).length = r * m + off.1 := by
        rw [ha_len, Nat.succ_mul]; omega
      simp only [hsub, List.getElem_cons_succ]
      exact ih (fun b hb ↦ hflen b (List.mem_cons_of_mem a hb)) ⟨r, hr⟩

/-- Index bound `1 + i * singletonQueryCount n + off < samplerQueryCount n T`. -/
private lemma samplerIdx_lt {n T i off : ℕ} (hi : i < (scaleTrialPairs n T).length)
    (hoff : off < singletonQueryCount n) :
    1 + i * singletonQueryCount n + off < samplerQueryCount n T := by
  have hlen : (scaleTrialPairs n T).length = (Nat.clog 2 n + 1) * T := scaleTrialPairs_length n T
  have hi' : i < (Nat.clog 2 n + 1) * T := hlen ▸ hi
  have h1 : i * singletonQueryCount n + off < (i + 1) * singletonQueryCount n := by
    rw [Nat.succ_mul]; omega
  have h2 : (i + 1) * singletonQueryCount n ≤
      ((Nat.clog 2 n + 1) * T) * singletonQueryCount n :=
    Nat.mul_le_mul_right _ hi'
  unfold samplerQueryCount
  omega

/-- Deterministic 1-round Demand-OR sampler for a fixed random tape `ω`. -/
noncomputable def orSamplerDetAlg {n T : ℕ} (u : Fin n) (S : Finset (Fin n))
    (ω : SamplerTape n T) :
    DetDemandORAlg n (SampleOutcome n) 1 (samplerQueryCount n T) :=
  DetDemandORAlg.step (samplerQueries u S ω) (le_of_eq (samplerQueries_length u S ω)) fun ans ↦
    let q0 : Bool := ans ⟨0, by rw [samplerQueries_length]; simp [samplerQueryCount]⟩
    if q0 = false then
      DetDemandORAlg.done .noNbr
    else
      let trials := scaleTrialPairs n T
      let decoded : List (SingletonOutcome n) :=
        (List.finRange trials.length).map fun idx ↦
          decodeSingletonAnswers fun off ↦
            ans ⟨1 + idx.1 * singletonQueryCount n + off.1,
              (samplerQueries_length u S ω).symm ▸ samplerIdx_lt idx.isLt off.isLt⟩
      match decoded.findSome? (fun o ↦ match o with | .single v => some v | _ => none) with
      | some v => DetDemandORAlg.done (.nbr v)
      | none => DetDemandORAlg.done .fail

/-- The randomised 1-round Demand-OR random-neighbour sampler
(`Algorithm alg:rand-neighbour-demand-or`). -/
noncomputable def orSamplerAlg {n : ℕ} (u : Fin n) (S : Finset (Fin n)) (T : ℕ) :
    RandDemandORAlg n 1 (samplerQueryCount n T) (SamplerTape n T) (SampleOutcome n) where
  dist := samplerDist n T
  alg := orSamplerDetAlg u S

/-- Pure combinatorial description of the sampler output on graph `G` and tape `ω`. -/
noncomputable def samplerEvalPure {n T : ℕ} (G : BipartiteGraph n) (u : Fin n)
    (S : Finset (Fin n)) (ω : SamplerTape n T) : SampleOutcome n :=
  if (leftNeighborsIn G S u).card = 0 then
    .noNbr
  else
    let res := (scaleTrialPairs n T).findSome? fun jt ↦
      let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
      if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none
    match res with
    | some v => .nbr v
    | none => .fail

/-- Exact equivalence between the Demand-OR sampler execution `(orSamplerDetAlg u S ω).eval G` and
the pure combinatorial function `samplerEvalPure G u S ω`. -/
theorem orSamplerDetAlg_eval_eq_pure {n T : ℕ} (G : BipartiteGraph n) (u : Fin n)
    (S : Finset (Fin n)) (ω : SamplerTape n T) :
    (orSamplerDetAlg u S ω).eval G = samplerEvalPure G u S ω := by
  classical
  unfold orSamplerDetAlg samplerEvalPure
  rw [DetDemandORAlg.eval_step]
  simp only [Fin.getElem_fin]
  set q0 := demOR G ((samplerQueries u S ω)[0]'(by
    rw [samplerQueries_length]; simp [samplerQueryCount]))
  have hq0_eq : q0 = false ↔ (leftNeighborsIn G S u).card = 0 := by
    have h0 : (samplerQueries u S ω)[0]'(by
        rw [samplerQueries_length]; simp [samplerQueryCount]) = ⟨u, S⟩ := rfl
    dsimp only [q0]; rw [h0]
    cases hb : demOR G ⟨u, S⟩
    · simp only [true_iff]
      by_contra hne0
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      rw [mem_leftNeighborsIn] at hv
      have ht : demOR G ⟨u, S⟩ = true := demOR_eq_true_iff.mpr ⟨v, hv.1, hv.2⟩
      rw [hb] at ht; cases ht
    · simp only [Bool.true_eq_false, false_iff]
      obtain ⟨v, hvS, huv⟩ := demOR_eq_true_iff.mp hb
      exact (Finset.card_pos.mpr ⟨v, mem_leftNeighborsIn.mpr ⟨hvS, huv⟩⟩).ne'
  by_cases h0 : (leftNeighborsIn G S u).card = 0
  · have hq0 : q0 = false := hq0_eq.mpr h0
    change DetDemandORAlg.eval G
      (if q0 = false then DetDemandORAlg.done (SampleOutcome.noNbr (n := n)) else _) = _
    simp only [hq0, ↓reduceIte, h0, DetDemandORAlg.eval_done]
  · have hq0 : q0 = true := by
      cases hb : q0
      · exact absurd (hq0_eq.mp hb) h0
      · rfl
    simp only [h0, ↓reduceIte]
    -- Show the `findSome?` over `finRange trials.length` matches `findSome?` over `trials`.
    set trials := scaleTrialPairs n T
    have hmap_eq :
        ((List.finRange trials.length).map fun idx ↦
          (match decodeSingletonAnswers fun off ↦
            demOR G ((samplerQueries u S ω)[1 + idx.1 * singletonQueryCount n + off.1]'(
              (samplerQueries_length u S ω).symm ▸ samplerIdx_lt idx.isLt off.isLt)) with
          | .single v => some v
          | _ => none)) =
        trials.map fun jt ↦
          let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
          if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      set jt := trials[i]'(by simpa using hi₁)
      set S' := S.filter fun v ↦ ω (jt.1, jt.2, v) = true
      have hfn : (fun off : Fin (singletonQueryCount n) ↦
          demOR G ((samplerQueries u S ω)[1 + i * singletonQueryCount n + off.1]'(
            (samplerQueries_length u S ω).symm ▸ samplerIdx_lt (by simpa using hi₁) off.isLt))) =
          (fun off : Fin (singletonQueryCount n) ↦
            demOR G ((singletonQueries u S')[off.1]'(by
              rw [singletonQueries_length]; exact off.isLt))) := by
        funext off
        congr 1
        have h1 : 1 + i * singletonQueryCount n + off.1 =
            (i * singletonQueryCount n + off.1) + 1 := by omega
        simp only [samplerQueries, h1, List.getElem_cons_succ]
        exact flatMap_fixed_getElem trials
          (fun p ↦ singletonQueries u (S.filter fun v ↦ ω (p.1, p.2, v) = true))
          (singletonQueryCount n) (fun p _ ↦ singletonQueries_length u _)
          ⟨i, by simpa using hi₁⟩ off
      rw [hfn]
      have hspec := decodeSingletonAnswers_spec G u S'
      set out := decodeSingletonAnswers fun off ↦
        demOR G ((singletonQueries u S')[off.1]'(by
          rw [singletonQueries_length]; exact off.isLt))
      set sub := leftNeighborsIn G S' u
      by_cases hsub1 : sub.card = 1
      · simp only [hsub1, ↓reduceDIte]
        have hv : sub = {(Finset.card_eq_one.mp hsub1).choose} :=
          (Finset.card_eq_one.mp hsub1).choose_spec
        have hout : out = .single (Finset.card_eq_one.mp hsub1).choose := (hspec.2.1 _).mpr hv
        rw [hout]
      · simp only [hsub1, ↓reduceDIte]
        cases hout : out with
        | empty => rfl
        | multi => rfl
        | single v =>
          exfalso
          have hv : sub = {v} := (hspec.2.1 v).mp hout
          exact hsub1 (by rw [hv, Finset.card_singleton])
    have hfs : ∀ {α β : Type} (l : List α) (f : α → Option β),
        l.findSome? f = (l.map f).findSome? id := by
      intro α β l f
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.findSome?_cons, List.map_cons, id_eq]
        cases f a <;> simp [ih]
    have hlhs :
        (((List.finRange trials.length).map fun idx ↦
            decodeSingletonAnswers fun off ↦
              demOR G ((samplerQueries u S ω)[1 + idx.1 * singletonQueryCount n + off.1]'(
                (samplerQueries_length u S ω).symm ▸
                  samplerIdx_lt idx.isLt off.isLt))).findSome? fun o ↦
          match o with | .single v => some v | _ => none) =
        (trials.findSome? fun jt ↦
          let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
          if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none) := by
      rw [hfs _ (fun o : SingletonOutcome n ↦
        match o with | .single v => some v | _ => none), List.map_map, hfs trials]
      exact congrArg (·.findSome? id) hmap_eq
    change DetDemandORAlg.eval G
      (if q0 = false then DetDemandORAlg.done (SampleOutcome.noNbr (n := n)) else _) = _
    simp only [hq0, Bool.true_eq_false, ↓reduceIte]
    rw [hlhs]
    cases (trials.findSome? fun jt ↦
        let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
        if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none) with
    | none => exact DetDemandORAlg.eval_done _ _
    | some v => exact DetDemandORAlg.eval_done _ _

/-- Every returned neighbour from `samplerEvalPure` is a genuine neighbour of `u` in `S`. -/
theorem samplerEvalPure_nbr_mem {n T : ℕ} (G : BipartiteGraph n) (u : Fin n)
    (S : Finset (Fin n)) (ω : SamplerTape n T) {v : Fin n}
    (h : samplerEvalPure G u S ω = .nbr v) : v ∈ leftNeighborsIn G S u := by
  classical
  unfold samplerEvalPure at h
  by_cases h0 : (leftNeighborsIn G S u).card = 0
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    generalize hres : ((scaleTrialPairs n T).findSome? fun jt ↦
        let sub := leftNeighborsIn G (S.filter fun w ↦ ω (jt.1, jt.2, w) = true) u
        if h1 : sub.card = 1 then some (Finset.card_eq_one.mp h1).choose else none) = res at h
    cases res with
    | none => cases h
    | some w =>
      have hvw : w = v := by injection h
      subst hvw
      obtain ⟨jt, _, hjt⟩ := List.exists_of_findSome?_eq_some hres
      dsimp only at hjt
      set sub := leftNeighborsIn G (S.filter fun x ↦ ω (jt.1, jt.2, x) = true) u
      by_cases h1 : sub.card = 1
      · simp only [h1, ↓reduceDIte] at hjt
        set c := (Finset.card_eq_one.mp h1).choose
        have hw_eq : c = w := Option.some.inj hjt
        have hch : sub = {c} := (Finset.card_eq_one.mp h1).choose_spec
        have hw_mem : w ∈ sub := by
          rw [← hw_eq, hch]
          exact Finset.mem_singleton_self c
        rw [mem_leftNeighborsIn] at hw_mem ⊢
        exact ⟨(Finset.mem_filter.mp hw_mem.1).1, hw_mem.2⟩
      · simp only [h1, ↓reduceDIte] at hjt; cases hjt

/-- Exact uniformity of `samplerEvalPure`: any two neighbours `v₁, v₂ ∈ N(u) ∩ S` are returned
with the exact same probability under `samplerDist n T`. -/
theorem samplerEvalPure_uniform {n T : ℕ} (G : BipartiteGraph n) (u : Fin n)
    (S : Finset (Fin n)) {v₁ v₂ : Fin n}
    (hv₁ : v₁ ∈ leftNeighborsIn G S u) (hv₂ : v₂ ∈ leftNeighborsIn G S u) :
    pmfProb (samplerDist n T) {ω | samplerEvalPure G u S ω = .nbr v₁} =
      pmfProb (samplerDist n T) {ω | samplerEvalPure G u S ω = .nbr v₂} := by
  classical
  let sw : Equiv.Perm (Fin n) := Equiv.swap v₁ v₂
  let e : SamplerTape n T ≃ SamplerTape n T :=
    { toFun := fun ω p ↦ ω (p.1, p.2.1, sw p.2.2)
      invFun := fun ω p ↦ ω (p.1, p.2.1, sw p.2.2)
      left_inv := fun ω ↦ by funext ⟨j, t, v⟩; simp [sw]
      right_inv := fun ω ↦ by funext ⟨j, t, v⟩; simp [sw] }
  -- `e` preserves `samplerDist n T` because the probability of `(j, t, v)` depends only on `j`.
  have hpres : ∀ ω, samplerDist n T (e ω) = samplerDist n T ω := by
    intro ω
    simp only [samplerDist, pi_apply]
    let ep : (Fin (Nat.clog 2 n + 1) × Fin T × Fin n) ≃
        (Fin (Nat.clog 2 n + 1) × Fin T × Fin n) :=
      { toFun := fun p ↦ (p.1, p.2.1, sw p.2.2)
        invFun := fun p ↦ (p.1, p.2.1, sw p.2.2)
        left_inv := fun ⟨j, t, v⟩ ↦ by simp [sw]
        right_inv := fun ⟨j, t, v⟩ ↦ by simp [sw] }
    exact Equiv.prod_comp ep fun p ↦
      bernoulliPMF (((2 : ℝ) ^ p.1.1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (ω p)
  -- Swapping `v₁` and `v₂` maps each trial's neighbourhood via `sw`.
  have hsub_map : ∀ (ω : SamplerTape n T) (jt : Fin (Nat.clog 2 n + 1) × Fin T),
      leftNeighborsIn G (S.filter fun v ↦ (e ω) (jt.1, jt.2, v) = true) u =
        (leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u).image sw := by
    intro ω jt
    ext v
    simp only [mem_leftNeighborsIn, Finset.mem_filter, Finset.mem_image, e]
    constructor
    · rintro ⟨⟨hvS, hω⟩, huv⟩
      refine ⟨sw v, ⟨⟨?_, hω⟩, ?_⟩, by simp [sw]⟩
      · by_cases h1 : v = v₁
        · subst h1; simpa [sw] using (mem_leftNeighborsIn.mp hv₂).1
        · by_cases h2 : v = v₂
          · subst h2; simpa [sw] using (mem_leftNeighborsIn.mp hv₁).1
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hvS
      · by_cases h1 : v = v₁
        · subst h1; simpa [sw] using (mem_leftNeighborsIn.mp hv₂).2
        · by_cases h2 : v = v₂
          · subst h2; simpa [sw] using (mem_leftNeighborsIn.mp hv₁).2
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using huv
    · rintro ⟨w, ⟨⟨hwS, hω⟩, huw⟩, rfl⟩
      refine ⟨⟨?_, by simpa [sw] using hω⟩, ?_⟩
      · by_cases h1 : w = v₁
        · subst h1; simpa [sw] using (mem_leftNeighborsIn.mp hv₂).1
        · by_cases h2 : w = v₂
          · subst h2; simpa [sw] using (mem_leftNeighborsIn.mp hv₁).1
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hwS
      · by_cases h1 : w = v₁
        · subst h1; simpa [sw] using (mem_leftNeighborsIn.mp hv₂).2
        · by_cases h2 : w = v₂
          · subst h2; simpa [sw] using (mem_leftNeighborsIn.mp hv₁).2
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using huw
  -- Equivariance of `samplerEvalPure`: `samplerEvalPure (e ω) = .nbr (sw v)` whenever `= .nbr v`.
  have hequiv : ∀ ω : SamplerTape n T,
      samplerEvalPure G u S (e ω) = .nbr v₁ ↔ samplerEvalPure G u S ω = .nbr v₂ := by
    intro ω
    have hne0 : (leftNeighborsIn G S u).card ≠ 0 := (Finset.card_pos.mpr ⟨v₁, hv₁⟩).ne'
    unfold samplerEvalPure
    simp only [hne0, ↓reduceIte]
    have hstep : ∀ jt : Fin (Nat.clog 2 n + 1) × Fin T,
        (let sub := leftNeighborsIn G (S.filter fun v ↦ (e ω) (jt.1, jt.2, v) = true) u
         if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none) =
        Option.map sw
          (let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
           if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none) := by
      intro jt
      dsimp only
      set sub₀ := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
      have hmap_jt : leftNeighborsIn G (S.filter fun v ↦ (e ω) (jt.1, jt.2, v) = true) u =
          sub₀.image sw := hsub_map ω jt
      have hcard_eq : (sub₀.image sw).card = sub₀.card :=
        Finset.card_image_of_injective sub₀ sw.injective
      by_cases h1 : sub₀.card = 1
      · have h1' : (leftNeighborsIn G (S.filter fun v ↦ (e ω) (jt.1, jt.2, v) = true) u).card =
            1 := by rw [hmap_jt, hcard_eq]; exact h1
        simp only [h1, h1', ↓reduceDIte, Option.map_some, Option.some.injEq]
        have hch1 := (Finset.card_eq_one.mp h1).choose_spec
        set c₂ := (Finset.card_eq_one.mp h1').choose
        have hch2 : leftNeighborsIn G (S.filter fun v ↦ (e ω) (jt.1, jt.2, v) = true) u = {c₂} :=
          (Finset.card_eq_one.mp h1').choose_spec
        rw [hmap_jt, hch1, Finset.image_singleton] at hch2
        exact Finset.singleton_injective hch2.symm
      · have h1' : (leftNeighborsIn G (S.filter fun v ↦ (e ω) (jt.1, jt.2, v) = true) u).card ≠
            1 := by rw [hmap_jt, hcard_eq]; exact h1
        simp only [h1, h1', ↓reduceDIte, Option.map_none]
    have hfind : ∀ (l : List (Fin (Nat.clog 2 n + 1) × Fin T))
        (f g : Fin (Nat.clog 2 n + 1) × Fin T → Option (Fin n)),
        (∀ x, f x = Option.map sw (g x)) → l.findSome? f = Option.map sw (l.findSome? g) := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.findSome?_cons, hfg a]
        cases g a <;> simp [ih]
    rw [hfind (scaleTrialPairs n T) _ _ hstep]
    cases (scaleTrialPairs n T).findSome? (fun jt ↦
        let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
        if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none) with
    | none => simp
    | some w =>
      simp only [Option.map_some, SampleOutcome.nbr.injEq]
      constructor
      · intro h; rw [← sw.symm_apply_apply w, h]; simp [sw]
      · rintro rfl; simp [sw]
  exact pmfProb_equiv (samplerDist n T) e hpres _ _ hequiv

/-- Failure probability bound for `samplerEvalPure`: if `N(u) ∩ S` is nonempty and
`T ≥ ⌈8 log(1 / δ)⌉₊`, then `Pr[samplerEvalPure = .fail] ≤ δ`. -/
theorem samplerEvalPure_fail_le {n T : ℕ} (G : BipartiteGraph n) (u : Fin n)
    (S : Finset (Fin n)) (hne : (leftNeighborsIn G S u).Nonempty)
    {δ : ℝ} (hδ0 : 0 < δ) (hT : 8 * Real.log (1 / δ) ≤ (T : ℝ)) :
    pmfProb (samplerDist n T) {ω | samplerEvalPure G u S ω = .fail} ≤ δ := by
  classical
  set N := leftNeighborsIn G S u
  set s := N.card
  have hs1 : 1 ≤ s := Finset.card_pos.mpr hne
  have hsn : s ≤ n := (Finset.card_le_univ N).trans (by simp)
  set j₀ : Fin (Nat.clog 2 n + 1) :=
    ⟨Nat.clog 2 s, Nat.lt_succ_of_le (Nat.clog_mono_right 2 hsn)⟩
  set K : ℕ := 2 ^ j₀.1
  set p : ℝ := ((2 : ℝ) ^ j₀.1)⁻¹
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  -- If `samplerEvalPure = .fail`, then no trial at scale `j₀` isolates a unique vertex of `N`.
  have hsub : {ω : SamplerTape n T | samplerEvalPure G u S ω = .fail} ⊆
      {ω : SamplerTape n T |
        ∀ t : Fin T, (N.filter fun v ↦ ω (j₀, t, v) = true).card ≠ 1} := by
    intro ω hfail t hcard1
    have hne0 : (leftNeighborsIn G S u).card ≠ 0 := (Finset.card_pos.mpr hne).ne'
    unfold samplerEvalPure at hfail
    simp only [hne0, ↓reduceIte] at hfail
    change (match (scaleTrialPairs n T).findSome? fun jt ↦
        let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
        if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none with
      | some v => SampleOutcome.nbr v
      | none => SampleOutcome.fail) = SampleOutcome.fail at hfail
    generalize hres : ((scaleTrialPairs n T).findSome? fun jt ↦
        let sub := leftNeighborsIn G (S.filter fun v ↦ ω (jt.1, jt.2, v) = true) u
        if h : sub.card = 1 then some (Finset.card_eq_one.mp h).choose else none) = res at hfail
    cases res with
    | some v => cases hfail
    | none =>
      have hmem : (j₀, t) ∈ scaleTrialPairs n T := by
        simp only [scaleTrialPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨j₀, t, rfl⟩
      have hfs_none : ∀ {α β : Type} (l : List α) (f : α → Option β),
          l.findSome? f = none → ∀ a ∈ l, f a = none := by
        intro α β l f
        induction l with
        | nil => intro _ _ ha; cases ha
        | cons x xs ih =>
          intro h a ha
          simp only [List.findSome?_cons] at h
          cases hx : f x with
          | some _ => rw [hx] at h; cases h
          | none =>
            rw [hx] at h
            rcases List.mem_cons.mp ha with rfl | hmem_xs
            · exact hx
            · exact ih h a hmem_xs
      have hnone := hfs_none _ _ hres (j₀, t) hmem
      have hsub_eq : leftNeighborsIn G (S.filter fun v ↦ ω (j₀, t, v) = true) u =
          N.filter fun v ↦ ω (j₀, t, v) = true := by
        ext v; simp only [mem_leftNeighborsIn, Finset.mem_filter, N]; tauto
      dsimp only at hnone
      have hcard1' : (leftNeighborsIn G (S.filter fun v ↦ ω (j₀, t, v) = true) u).card = 1 := by
        rw [hsub_eq]; exact hcard1
      simp only [hcard1', ↓reduceDIte] at hnone
      cases hnone
  let idxType := Fin (Nat.clog 2 n + 1) × Fin T
  let fiberPMF : idxType → PMF (Fin n → Bool) := fun jt ↦
    pi fun _ : Fin n ↦ bernoulliPMF (((2 : ℝ) ^ jt.1.1)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  let curryEquiv : SamplerTape n T ≃ (∀ _ : idxType, Fin n → Bool) :=
    { toFun := fun ω jt v ↦ ω (jt.1, jt.2, v)
      invFun := fun f p ↦ f (p.1, p.2.1) p.2.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdist_eq : ∀ ω : SamplerTape n T,
      samplerDist n T ω = pi fiberPMF (curryEquiv ω) := by
    intro ω
    simp only [samplerDist, fiberPMF, pi_apply, curryEquiv]
    let pe : (Fin (Nat.clog 2 n + 1) × Fin T × Fin n) ≃ idxType × Fin n :=
      Equiv.prodAssoc _ _ _ |>.symm
    rw [← Equiv.prod_comp pe.symm, Fintype.prod_prod_type]
    rfl
  have hprob_prod :
      pmfProb (samplerDist n T)
        {ω | ∀ t : Fin T, (N.filter fun v ↦ ω (j₀, t, v) = true).card ≠ 1} =
      ∏ t : Fin T, pmfProb (fiberPMF (j₀, t))
        {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card ≠ 1} := by
    rw [pmfProb_eq_expect, pmfExpect_eq_sum]
    simp_rw [hdist_eq]
    rw [← Equiv.sum_comp curryEquiv.symm]
    have hfactor : ∀ f : ∀ _ : idxType, Fin n → Bool,
        (if ∀ t : Fin T, (N.filter fun v ↦ f (j₀, t) v = true).card ≠ 1 then (1 : ℝ) else 0) =
        ∏ jt : idxType,
          if jt.1 = j₀ then
            (if (N.filter fun v ↦ f jt v = true).card ≠ 1 then (1 : ℝ) else 0)
          else 1 := by
      intro f
      by_cases hall : ∀ t : Fin T, (N.filter fun v ↦ f (j₀, t) v = true).card ≠ 1
      · trans (1 : ℝ)
        · simp [hall]
        symm
        refine Finset.prod_eq_one fun jt _ ↦ ?_
        by_cases hj : jt.1 = j₀
        · have hne1 : (N.filter fun v ↦ f jt v = true).card ≠ 1 := by
            have hjt : jt = (j₀, jt.2) := Prod.ext hj rfl
            rw [hjt]
            exact hall jt.2
          simp [hj, hne1]
        · simp [hj]
      · trans (0 : ℝ)
        · simp [hall]
        push Not at hall
        rcases hall with ⟨t₀, ht₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (j₀, t₀)) ?_
        simp [ht₀]
    have hrewrite :
        (∑ f : ∀ _ : idxType, Fin n → Bool,
          (pi fiberPMF f).toReal *
            if ∀ t : Fin T, (N.filter fun v ↦ f (j₀, t) v = true).card ≠ 1 then (1 : ℝ) else 0) =
        pmfExpect (pi fiberPMF) (fun f ↦
          ∏ jt : idxType,
            if jt.1 = j₀ then
              (if (N.filter fun v ↦ f jt v = true).card ≠ 1 then (1 : ℝ) else 0)
            else 1) := by
      rw [pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun f _ ↦ by rw [hfactor f]
    simp only [curryEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Set.mem_ofPred_eq]
    rw [hrewrite, pmfExpect_pi_prod fiberPMF (fun jt x ↦
      if jt.1 = j₀ then (if (N.filter fun v ↦ x v = true).card ≠ 1 then (1 : ℝ) else 0) else 1)]
    rw [Fintype.prod_prod_type]
    have hother : ∀ j : Fin (Nat.clog 2 n + 1), j ≠ j₀ →
        (∏ t : Fin T, pmfExpect (fiberPMF (j, t)) (fun x ↦
          if j = j₀ then (if (N.filter fun v ↦ x v = true).card ≠ 1 then (1 : ℝ) else 0) else 1)) =
        1 := by
      intro j hj
      refine Finset.prod_eq_one fun t _ ↦ ?_
      simp [hj, pmfExpect_const]
    rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ hother j hj) (by simp)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [pmfProb_eq_expect]
  -- Single-trial isolation probability: `Pr[(N.filter f).card = 1] = s * p * (1 - p)^(s - 1)`.
  have hsingle : ∀ t : Fin T,
      pmfProb (fiberPMF (j₀, t))
        {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card ≠ 1} ≤ 7 / 8 := by
    intro t
    have hcompl :
        pmfProb (fiberPMF (j₀, t))
          {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card ≠ 1} =
        1 - pmfProb (fiberPMF (j₀, t))
          {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card = 1} := by
      have heq : {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card ≠ 1} =
          {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card = 1}ᶜ := by
        ext f; simp
      rw [heq, pmfProb_compl]
    rw [hcompl]
    -- `Pr[card = 1] = ∑ v ∈ N, Pr[N.filter f = {v}] = s * p * (1 - p)^(s - 1)`.
    have hisol :
        pmfProb (fiberPMF (j₀, t))
          {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card = 1} =
        (s : ℝ) * p * (1 - p) ^ (s - 1) := by
      rw [pmfProb_eq_expect]
      simp only [Set.mem_ofPred_eq]
      have hind : ∀ f : Fin n → Bool,
          (if (N.filter fun v ↦ f v = true).card = 1 then (1 : ℝ) else 0) =
          ∑ v ∈ N, ∏ w : Fin n,
            if w ∈ N then (if w = v then (if f w = true then (1 : ℝ) else 0)
                           else (if f w = false then (1 : ℝ) else 0))
            else 1 := by
        intro f
        have hterm_eq : ∀ v ∈ N,
            (∏ w : Fin n,
              if w ∈ N then (if w = v then (if f w = true then (1 : ℝ) else 0)
                             else (if f w = false then (1 : ℝ) else 0))
              else 1) =
            if N.filter (fun w ↦ f w = true) = {v} then (1 : ℝ) else 0 := by
          intro v hvN
          by_cases hfv : N.filter (fun w ↦ f w = true) = {v}
          · simp only [hfv, ↓reduceIte]
            refine Finset.prod_eq_one fun w _ ↦ ?_
            by_cases hwN : w ∈ N
            · simp only [hwN, ↓reduceIte]
              by_cases hwv : w = v
              · subst hwv
                have hmem : w ∈ N.filter (fun x ↦ f x = true) := by
                  rw [hfv]; exact Finset.mem_singleton_self _
                have hwt : f w = true := (Finset.mem_filter.mp hmem).2
                simp only [↓reduceIte, hwt]
              · have hnot : w ∉ N.filter (fun x ↦ f x = true) := by rw [hfv]; simp [hwv]
                have hwf : f w = false := by
                  cases hfw : f w
                  · rfl
                  · exfalso; exact hnot (Finset.mem_filter.mpr ⟨hwN, hfw⟩)
                simp only [hwv, ↓reduceIte, hwf]
            · simp only [hwN, ↓reduceIte]
          · simp only [hfv, ↓reduceIte]
            by_cases hfv_t : f v = true
            · have hne_sub : ∃ w ∈ N, w ≠ v ∧ f w = true := by
                by_contra hno
                push Not at hno
                apply hfv
                ext w
                simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨hwN, hfw⟩
                  by_contra hne
                  exact hno w hwN hne hfw
                · rintro rfl; exact ⟨hvN, hfv_t⟩
              rcases hne_sub with ⟨w, hwN, hwv, hfw⟩
              refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
              simp [hwN, hwv, hfw]
            · refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
              simp [hvN, hfv_t]
        rw [Finset.sum_congr rfl hterm_eq]
        by_cases h1 : (N.filter fun v ↦ f v = true).card = 1
        · simp only [h1, ↓reduceIte]
          obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h1
          have hv₀N : v₀ ∈ N := by
            have : v₀ ∈ N.filter (fun v ↦ f v = true) := by rw [hv₀]; simp
            exact (Finset.mem_filter.mp this).1
          rw [Finset.sum_eq_single v₀]
          · simp [hv₀]
          · intro w _ hne
            have : ({v₀} : Finset (Fin n)) ≠ {w} := fun h ↦
              hne (Finset.singleton_injective h).symm
            simp [hv₀, this]
          · intro h; exact absurd hv₀N h
        · simp only [h1, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hne : N.filter (fun w ↦ f w = true) ≠ {v} := fun heq ↦
            h1 (by rw [heq, Finset.card_singleton])
          simp [hne]
      rw [pmfExpect_congr_fun _ hind]
      -- Swap `pmfExpect` and `∑ v ∈ N`, then apply `pmfExpect_pi_prod`.
      have hswap : ∀ {ι : Type} (A : Finset ι) (g : ι → (Fin n → Bool) → ℝ),
          pmfExpect (fiberPMF (j₀, t)) (fun f ↦ ∑ a ∈ A, g a f) =
          ∑ a ∈ A, pmfExpect (fiberPMF (j₀, t)) (g a) := by
        intro ι A g
        simp only [pmfExpect_eq_sum, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap N (fun v f ↦ ∏ w : Fin n,
        if w ∈ N then (if w = v then (if f w = true then (1 : ℝ) else 0)
                       else (if f w = false then (1 : ℝ) else 0))
        else 1)]
      have heach : ∀ v ∈ N,
          pmfExpect (fiberPMF (j₀, t)) (fun f ↦ ∏ w : Fin n,
            if w ∈ N then (if w = v then (if f w = true then (1 : ℝ) else 0)
                           else (if f w = false then (1 : ℝ) else 0))
            else 1) = p * (1 - p) ^ (s - 1) := by
        intro v hvN
        dsimp only [fiberPMF]
        rw [pmfExpect_pi_prod (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1) (fun w b ↦
          if w ∈ N then (if w = v then (if b = true then (1 : ℝ) else 0)
                         else (if b = false then (1 : ℝ) else 0))
          else 1)]
        have hfactor_w : ∀ w : Fin n,
            pmfExpect (bernoulliPMF p hp0 hp1)
              (fun b : Bool ↦
                if w ∈ N then (if w = v then (if b = true then (1 : ℝ) else 0)
                               else (if b = false then (1 : ℝ) else 0))
                else 1) =
            if w ∈ N then (if w = v then p else 1 - p) else 1 := by
          intro w
          split_ifs with hwN hwv
          · rw [pmfExpect_eq_sum, Fintype.sum_bool]
            simp only [bernoulliPMF_toReal, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
              add_zero]
          · rw [pmfExpect_eq_sum, Fintype.sum_bool]
            simp only [bernoulliPMF_toReal, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
              mul_one, mul_zero, zero_add]
          · rw [pmfExpect_const]
        simp_rw [hfactor_w]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        have hfilt : (Finset.univ.filter fun w : Fin n ↦ w ∈ N) = N := by ext w; simp
        rw [hfilt, ← Finset.mul_prod_erase N _ hvN]
        simp only [↓reduceIte]
        have herase : ∏ w ∈ N.erase v, (if w = v then p else 1 - p) = (1 - p) ^ (s - 1) := by
          have hcongr : ∏ w ∈ N.erase v, (if w = v then p else 1 - p) =
              ∏ _w ∈ N.erase v, (1 - p) :=
            Finset.prod_congr rfl fun w hw ↦ by
              have hne : w ≠ v := (Finset.mem_erase.mp hw).1
              simp [hne]
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hvN]
        rw [herase]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    -- Show `1 / 8 ≤ s * p * (1 - p)^(s - 1)`.
    have hisol_ge : (1 / 8 : ℝ) ≤ (s : ℝ) * p * (1 - p) ^ (s - 1) := by
      rcases Nat.eq_or_lt_of_le hs1 with hs_eq1 | hs_ge2
      · have hj0 : j₀.1 = 0 := by simp [j₀, ← hs_eq1]
        have hp_eq1 : p = 1 := by simp [p, hj0]
        rw [← hs_eq1, hp_eq1]; norm_num
      · have hs2 : 2 ≤ s := hs_ge2
        have hK_ge : s ≤ K := Nat.le_pow_clog (by omega : 1 < 2) s
        have hj0_pos : 1 ≤ j₀.1 := by
          by_contra h0
          have hj0' : j₀.1 = 0 := by omega
          have hK1 : K = 1 := by simp [K, hj0']
          omega
        have hK_lt : K < 2 * s := by
          have hj0_eq : j₀.1 = Nat.clog 2 s := rfl
          have hprev : 2 ^ (j₀.1 - 1) < s :=
            (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega)
          have hpow : K = 2 * 2 ^ (j₀.1 - 1) := by
            dsimp only [K]
            rw [← pow_succ', Nat.sub_add_cancel hj0_pos]
          omega
        have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
        have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
        have hp_eq : p = 1 / (K : ℝ) := by
          dsimp only [p, K]; push_cast; rw [one_div]
        have hsp_ge : (1 / 2 : ℝ) ≤ (s : ℝ) * p := by
          rw [hp_eq, mul_one_div, div_le_div_iff₀ (by norm_num) hK_pos]
          have : (K : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hK_lt.le
          linarith
        have h1mp_ge : (1 / 4 : ℝ) ≤ (1 - p) ^ (s - 1) := by
          have hbase_le : 1 - 1 / (s : ℝ) ≤ 1 - p := by
            rw [hp_eq]
            have : 1 / (K : ℝ) ≤ 1 / (s : ℝ) :=
              one_div_le_one_div_of_le hs_pos (by exact_mod_cast hK_ge)
            linarith
          have hbase_nn : 0 ≤ 1 - 1 / (s : ℝ) := by
            have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
            have : 1 / (s : ℝ) ≤ 1 := div_le_one_of_le₀ this hs_pos.le
            linarith
          have hbase_le1 : 1 - 1 / (s : ℝ) ≤ 1 := by
            have : 0 ≤ 1 / (s : ℝ) := by positivity
            linarith
          have hpow1 : (1 - 1 / (s : ℝ)) ^ s ≤ (1 - 1 / (s : ℝ)) ^ (s - 1) :=
            pow_le_pow_of_le_one hbase_nn hbase_le1 (Nat.sub_le s 1)
          have hpow2 : (1 - 1 / (s : ℝ)) ^ (s - 1) ≤ (1 - p) ^ (s - 1) :=
            pow_le_pow_left₀ hbase_nn hbase_le (s - 1)
          have hfourth : (1 / 4 : ℝ) ≤ (1 - 1 / (s : ℝ)) ^ (s : ℝ) :=
            one_fourth_le_one_sub_inv_rpow (by exact_mod_cast hs2)
          rw [Real.rpow_natCast] at hfourth
          exact hfourth.trans (hpow1.trans hpow2)
        have h1mp_nn : 0 ≤ (1 - p) ^ (s - 1) := pow_nonneg (by linarith) _
        nlinarith
    linarith
  calc
    pmfProb (samplerDist n T) {ω | samplerEvalPure G u S ω = .fail}
        ≤ pmfProb (samplerDist n T)
            {ω | ∀ t : Fin T, (N.filter fun v ↦ ω (j₀, t, v) = true).card ≠ 1} :=
          pmfProb_mono _ hsub
    _ = ∏ t : Fin T, pmfProb (fiberPMF (j₀, t))
          {f : Fin n → Bool | (N.filter fun v ↦ f v = true).card ≠ 1} := hprob_prod
    _ ≤ ∏ _t : Fin T, (7 / 8 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ ↦ pmfProb_nonneg _ _) (fun t _ ↦ hsingle t)
    _ = (7 / 8 : ℝ) ^ T := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Real.exp (-(1 / 8 : ℝ))) ^ T :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]) T
    _ = Real.exp (-(T : ℝ) / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- **Lemma `lemma:demand-or-query-rand-neighbour`** (`or-query-ub.tex:79`):
For `n ≥ 2` and `0 < δ < 1`, there is a 1-round randomised Demand-OR procedure using at most
`28 * (Real.log n / Real.log 2 + 2) ^ 2 * (1 + Real.log (1 / δ))` queries such that on input
`(u, S)`:
1. if `N(u) ∩ S = ∅`, it returns `.noNbr` with probability `1`;
2. every returned `.nbr v` satisfies `v ∈ N(u) ∩ S`;
3. if `N(u) ∩ S` is nonempty, the failure probability is at most `δ`;
4. any two neighbours `v₁, v₂ ∈ N(u) ∩ S` are returned with the exact same probability. -/
theorem demand_or_rand_neighbour {n : ℕ} (hn : 2 ≤ n) (u : Fin n) (S : Finset (Fin n))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let T := samplerTrials δ
    let alg := orSamplerAlg u S T
    ((samplerQueryCount n T : ℝ) ≤
        28 * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 * (1 + Real.log (1 / δ))) ∧
    (∀ G : BipartiteGraph n,
      (leftNeighborsIn G S u = ∅ →
        pmfProb alg.dist {ω | (alg.alg ω).eval G = .noNbr} = 1) ∧
      (∀ (ω : SamplerTape n T) (v : Fin n),
        (alg.alg ω).eval G = .nbr v → v ∈ leftNeighborsIn G S u) ∧
      ((leftNeighborsIn G S u).Nonempty →
        pmfProb alg.dist {ω | (alg.alg ω).eval G = .fail} ≤ δ) ∧
      (∀ v₁ v₂ : Fin n, v₁ ∈ leftNeighborsIn G S u → v₂ ∈ leftNeighborsIn G S u →
        pmfProb alg.dist {ω | (alg.alg ω).eval G = .nbr v₁} =
          pmfProb alg.dist {ω | (alg.alg ω).eval G = .nbr v₂})) := by
  set T := samplerTrials δ
  constructor
  · -- Bound `samplerQueryCount n T = 1 + (d + 1) * T * (1 + 2 d)`.
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd_le : (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
      have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
          (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le
      have hnat : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at this
      have h1 : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog
      linarith
    have hlog_inv_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hT_le : (T : ℝ) ≤ 8 * (1 + Real.log (1 / δ)) := by
      dsimp only [T, samplerTrials]
      have hceil : (⌈8 * Real.log (1 / δ)⌉₊ : ℝ) ≤ 8 * Real.log (1 / δ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hmax : ((max 1 ⌈8 * Real.log (1 / δ)⌉₊ : ℕ) : ℝ) =
          max (1 : ℝ) (⌈8 * Real.log (1 / δ)⌉₊ : ℝ) := by exact_mod_cast Nat.cast_max 1 _
      rw [hmax]
      exact max_le (by linarith) (by linarith)
    set L : ℝ := Real.log (n : ℝ) / Real.log 2 + 2
    have hL_ge2 : 2 ≤ L := by
      have : 0 ≤ Real.log (n : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlog2_pos.le
      dsimp only [L]; linarith
    have hd1_le : (Nat.clog 2 n : ℝ) + 1 ≤ L := by dsimp only [L]; linarith
    have h12d_le : 1 + 2 * (Nat.clog 2 n : ℝ) ≤ 2 * L := by dsimp only [L]; linarith
    have hprod_le : ((Nat.clog 2 n : ℝ) + 1) * (1 + 2 * (Nat.clog 2 n : ℝ)) ≤ 2 * L ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]
    have hcast : (samplerQueryCount n T : ℝ) =
        1 + ((Nat.clog 2 n : ℝ) + 1) * (T : ℝ) * (1 + 2 * (Nat.clog 2 n : ℝ)) := by
      simp [samplerQueryCount, singletonQueryCount]
    rw [hcast]
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have hmid : ((Nat.clog 2 n : ℝ) + 1) * (T : ℝ) * (1 + 2 * (Nat.clog 2 n : ℝ)) ≤
        (2 * L ^ 2) * (8 * (1 + Real.log (1 / δ))) := by
      have h1 : ((Nat.clog 2 n : ℝ) + 1) * (T : ℝ) * (1 + 2 * (Nat.clog 2 n : ℝ)) =
          (((Nat.clog 2 n : ℝ) + 1) * (1 + 2 * (Nat.clog 2 n : ℝ))) * (T : ℝ) := by ring
      rw [h1]
      exact mul_le_mul hprod_le hT_le hT_nn (by positivity)
    have h1_le : (1 : ℝ) ≤ L ^ 2 * (1 + Real.log (1 / δ)) := by nlinarith
    nlinarith
  · intro G
    have heval : ∀ ω : SamplerTape n T,
        ((orSamplerAlg u S T).alg ω).eval G = samplerEvalPure G u S ω := fun ω ↦
      orSamplerDetAlg_eval_eq_pure G u S ω
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hempty
      have hall : ∀ ω, ((orSamplerAlg u S T).alg ω).eval G = .noNbr := by
        intro ω
        rw [heval ω]
        unfold samplerEvalPure
        simp [hempty]
      rw [pmfProb_eq_expect]
      simp [hall, pmfExpect_const]
    · intro ω v hv
      rw [heval ω] at hv
      exact samplerEvalPure_nbr_mem G u S ω hv
    · intro hne
      have hT : 8 * Real.log (1 / δ) ≤ (T : ℝ) := by
        have h1 : (⌈8 * Real.log (1 / δ)⌉₊ : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast le_max_right 1 ⌈8 * Real.log (1 / δ)⌉₊
        exact (Nat.le_ceil _).trans h1
      have hset : {ω | ((orSamplerAlg u S T).alg ω).eval G = .fail} =
          {ω | samplerEvalPure G u S ω = .fail} := by ext ω; simp [heval]
      rw [hset]
      exact samplerEvalPure_fail_le G u S hne hδ0 hT
    · intro v₁ v₂ hv₁ hv₂
      have hset1 : {ω | ((orSamplerAlg u S T).alg ω).eval G = .nbr v₁} =
          {ω | samplerEvalPure G u S ω = .nbr v₁} := by ext ω; simp [heval]
      have hset2 : {ω | ((orSamplerAlg u S T).alg ω).eval G = .nbr v₂} =
          {ω | samplerEvalPure G u S ω = .nbr v₂} := by ext ω; simp [heval]
      rw [hset1, hset2]
      exact samplerEvalPure_uniform G u S hv₁ hv₂

/-- If `N(u) ∩ S` is nonempty, `samplerEvalPure` never returns `.noNbr`. -/
theorem samplerEvalPure_ne_noNbr_of_nonempty {n T : ℕ} (G : BipartiteGraph n) (u : Fin n)
    (S : Finset (Fin n)) (ω : SamplerTape n T) (hne : (leftNeighborsIn G S u).Nonempty) :
    samplerEvalPure G u S ω ≠ .noNbr := by
  unfold samplerEvalPure
  have hne0 : (leftNeighborsIn G S u).card ≠ 0 := (Finset.card_pos.mpr hne).ne'
  simp only [hne0, ↓reduceIte]
  cases hfind : (scaleTrialPairs n T).findSome? _ <;> simp

/-- `samplerQueryCount n T` is always at least `1`. -/
theorem one_le_samplerQueryCount (n T : ℕ) : 1 ≤ samplerQueryCount n T := by
  unfold samplerQueryCount; omega

/-- `samplerTrials δ` is always at least `8 * log (1 / δ)`. -/
theorem eight_mul_log_le_samplerTrials (δ : ℝ) :
    8 * Real.log (1 / δ) ≤ (samplerTrials δ : ℝ) := by
  unfold samplerTrials
  have h1 : (⌈8 * Real.log (1 / δ)⌉₊ : ℝ) ≤ ((max 1 ⌈8 * Real.log (1 / δ)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 ⌈8 * Real.log (1 / δ)⌉₊
  exact (Nat.le_ceil _).trans h1

end Papers.arxiv_2610_18777
