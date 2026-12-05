module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, Robert Modderman, "Path
   Abstraction for Markov Reward Models", arXiv:2608.25139, https://arxiv.org/abs/2608.25139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25139.MarkovRewardModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-!
# Boundary State Sets, Submatrix Contraction, and Neumann Series

State-partition sets (`I`, `O`, `U`, `U₁`, `K_A`), the restricted transition matrix `T` on
reaching states `U`, combinatorial walk-sum formulas for `T^k`, uniform row-sum contraction and
geometric decay of `T^k`, the Neumann series `Q = (1 - T)⁻¹ = ∑' k, T^k`, and unconditional
absolute summability of expected-reward series over `(red(A)⁻¹(x))_⊥` for Hartmanns and Modderman,
"Path Abstraction for Markov Reward Models" (`arXiv:2608.25139`).

## Main definitions

* `MarkovChain.inputStates`, `MarkovChain.outputStates`, `MarkovChain.reachingStates`,
  `MarkovChain.oneStepReachingStates`, `MarkovChain.keptStates`: the sets `I`, `O`, `U`, `U₁`,
  and `S \ (A \ I)`.
* `MarkovChain.reachingFinset`, `MarkovChain.oneStepReachingFinset`: finite-set views of `U` and
  `U₁` supplying canonical `Fintype` instances for matrix indexing.
* `MarkovChain.subTransMatrix`: the restricted matrix `T ∈ ℝ^{U × U}`.
* `MarkovChain.fundamentalMatrix`: the matrix `Q = (1 - T)⁻¹ ∈ ℝ^{U × U}`.

## Main results

* `MarkovChain.pow_subTransMatrix_succ_apply`: combinatorial walk-sum formula for `(T^(k+1))(u, v)`.
* `MarkovChain.exists_geom_bound_subTransMatrix`: geometric decay `∑ v, (T^n)(u, v) ≤ C · q^n`
  with `0 < q < 1`.
* `MarkovChain.isUnit_one_sub_subTransMatrix` and `MarkovChain.hasSum_pow_fundamentalMatrix`:
  invertibility of `1 - T` and the Neumann series `HasSum (fun k ↦ T ^ k) Q`.
* `MRM.summable_prob_mul_abs_reward_prefixMin_redPreimage`: unconditional absolute summability of
  `∑' y ∈ (red(A)⁻¹(x))_⊥, P(y) · |R(y)|` for every `x` with `|x| ≥ 2`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_25139

section StateSets

variable {S : Type*} [Fintype S]

/-- Input states `I = inp(M, A) = { s ∈ A | s = s₀ ∨ P((S \ A) s) > 0 }`. -/
def MarkovChain.inputStates (M : MarkovChain S) (A : Set S) : Set S :=
  {s ∈ A | s = M.init ∨ 0 < M.probMass (letterLang Aᶜ * {[s]})}

/-- Output states `O = { s ∈ S \ A | P(A s) > 0 }`. -/
def MarkovChain.outputStates (M : MarkovChain S) (A : Set S) : Set S :=
  {s ∈ Aᶜ | 0 < M.probMass (letterLang A * {[s]})}

/-- Reaching states `U = { r ∈ A | P(r A* O) > 0 }`. -/
def MarkovChain.reachingStates (M : MarkovChain S) (A : Set S) : Set S :=
  {r ∈ A | 0 < M.probMass ({[r]} * (letterLang A)∗ * letterLang (M.outputStates A))}

/-- One-step reaching states `U₁ = { r ∈ A | P(r O) > 0 }`. -/
def MarkovChain.oneStepReachingStates (M : MarkovChain S) (A : Set S) : Set S :=
  {r ∈ A | 0 < M.probMass ({[r]} * letterLang (M.outputStates A))}

/-- Retained states `S \ (A \ inp(M, A))`. -/
def MarkovChain.keptStates (M : MarkovChain S) (A : Set S) : Set S :=
  (A \ M.inputStates A)ᶜ

/-- `Finset` view of `reachingStates M A` for canonical matrix indexing. -/
noncomputable def MarkovChain.reachingFinset (M : MarkovChain S) (A : Set S) : Finset S :=
  (Set.toFinite (M.reachingStates A)).toFinset

/-- `Finset` view of `oneStepReachingStates M A`. -/
noncomputable def MarkovChain.oneStepReachingFinset (M : MarkovChain S) (A : Set S) : Finset S :=
  (Set.toFinite (M.oneStepReachingStates A)).toFinset

@[simp]
theorem MarkovChain.mem_reachingFinset (M : MarkovChain S) (A : Set S) {s : S} :
    s ∈ M.reachingFinset A ↔ s ∈ M.reachingStates A := by
  simp [reachingFinset]

@[simp]
theorem MarkovChain.mem_oneStepReachingFinset (M : MarkovChain S) (A : Set S) {s : S} :
    s ∈ M.oneStepReachingFinset A ↔ s ∈ M.oneStepReachingStates A := by
  simp [oneStepReachingFinset]

theorem MarkovChain.inputStates_subset (M : MarkovChain S) (A : Set S) :
    M.inputStates A ⊆ A := fun _ h ↦ h.1

theorem MarkovChain.outputStates_subset_compl (M : MarkovChain S) (A : Set S) :
    M.outputStates A ⊆ Aᶜ := fun _ h ↦ h.1

theorem MarkovChain.reachingStates_subset (M : MarkovChain S) (A : Set S) :
    M.reachingStates A ⊆ A := fun _ h ↦ h.1

theorem MarkovChain.oneStepReachingStates_subset (M : MarkovChain S) (A : Set S) :
    M.oneStepReachingStates A ⊆ A := fun _ h ↦ h.1

theorem MarkovChain.mem_keptStates_iff (M : MarkovChain S) (A : Set S) {s : S} :
    s ∈ M.keptStates A ↔ s ∉ A ∨ s ∈ M.inputStates A := by
  simp only [keptStates, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
  exact imp_iff_not_or

theorem MarkovChain.mem_inputStates_iff (M : MarkovChain S) (A : Set S) {s : S} :
    s ∈ M.inputStates A ↔ s ∈ A ∧ (s = M.init ∨ ∃ r ∉ A, 0 < M.prob [r, s]) := by
  simp only [inputStates, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  refine or_congr_right ?_
  rw [M.probMass_pair_left]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have h0 : ∑ r : S, Aᶜ.indicator (fun r ↦ M.prob [r, s]) r = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        by_cases hr : r ∈ A
        · simp [Set.indicator, hr]
        · have hle := hall r hr
          have hge := M.prob_nonneg [r, s]
          simp [Set.indicator, hr, le_antisymm hle hge]
    linarith
  · rintro ⟨r, hr, hpos⟩
    calc 0 < Aᶜ.indicator (fun r ↦ M.prob [r, s]) r := by simpa [Set.indicator, hr] using hpos
      _ ≤ ∑ x : S, Aᶜ.indicator (fun x ↦ M.prob [x, s]) x :=
        Finset.single_le_sum (fun x _ ↦ by
          by_cases hx : x ∈ A <;> simp [Set.indicator, hx, M.prob_nonneg])
          (Finset.mem_univ r)

theorem MarkovChain.mem_outputStates_iff (M : MarkovChain S) (A : Set S) {s : S} :
    s ∈ M.outputStates A ↔ s ∉ A ∧ ∃ r ∈ A, 0 < M.prob [r, s] := by
  simp only [outputStates, Set.mem_ofPred_eq, Set.mem_compl_iff, and_congr_right_iff]
  intro _
  rw [M.probMass_pair_left]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have h0 : ∑ r : S, A.indicator (fun r ↦ M.prob [r, s]) r = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        by_cases hr : r ∈ A
        · have hle := hall r hr
          have hge := M.prob_nonneg [r, s]
          simp [Set.indicator, hr, le_antisymm hle hge]
        · simp [Set.indicator, hr]
    linarith
  · rintro ⟨r, hr, hpos⟩
    calc 0 < A.indicator (fun r ↦ M.prob [r, s]) r := by simpa [Set.indicator, hr] using hpos
      _ ≤ ∑ x : S, A.indicator (fun x ↦ M.prob [x, s]) x :=
        Finset.single_le_sum (fun x _ ↦ by
          by_cases hx : x ∈ A <;> simp [Set.indicator, hx, M.prob_nonneg])
          (Finset.mem_univ r)

theorem MarkovChain.mem_reachingStates_iff (M : MarkovChain S) (A : Set S) {r : S} :
    r ∈ M.reachingStates A ↔
      r ∈ A ∧ ∃ u : List S, (∀ a ∈ u, a ∈ A) ∧ ∃ t ∉ A, 0 < M.prob (r :: u ++ [t]) := by
  simp only [reachingStates, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hrA
  rw [M.probMass_pos_iff, prefixMin_eq_self_of_isPrefixFree
    (isPrefixFree_singleton_kstar_letterLang (M.outputStates_subset_compl A))]
  constructor
  · rintro ⟨w, hw, hpos⟩
    rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, u, hu, rfl⟩, _, ht, rfl⟩
    have h1' : _ = [r] := h1
    subst h1'
    rcases mem_letterLang.mp ht with ⟨t, htO, rfl⟩
    exact ⟨u, mem_kstar_letterLang.mp hu, t, htO.1, by simpa [List.append_assoc] using hpos⟩
  · rintro ⟨u, huA, t, htA, hpos⟩
    have htO : t ∈ M.outputStates A := by
      rw [M.mem_outputStates_iff]
      refine ⟨htA, ?_⟩
      cases hrev : r :: u using List.reverseRecOn with
      | nil => simp at hrev
      | append_singleton v b =>
        have hbA : b ∈ A := by
          have hbmem : b ∈ r :: u := by rw [hrev]; exact List.mem_append_right _ List.mem_cons_self
          rcases List.mem_cons.mp hbmem with rfl | hbu
          · exact hrA
          · exact huA b hbu
        have hinfix : [b, t] <:+: (r :: u) ++ [t] := by
          refine ⟨v, [], ?_⟩
          rw [List.append_nil, hrev, List.append_assoc]
          rfl
        exact ⟨b, hbA, M.prob_pos_of_infix hpos hinfix (by simp)⟩
    refine ⟨[r] ++ u ++ [t], ?_, by simpa [List.append_assoc] using hpos⟩
    exact ⟨[r] ++ u, ⟨[r], rfl, u, mem_kstar_letterLang.mpr huA, rfl⟩,
      [t], mem_letterLang.mpr ⟨t, htO, rfl⟩, rfl⟩

theorem MarkovChain.mem_oneStepReachingStates_iff (M : MarkovChain S) (A : Set S) {r : S} :
    r ∈ M.oneStepReachingStates A ↔ r ∈ A ∧ ∃ t ∈ M.outputStates A, 0 < M.prob [r, t] := by
  simp only [oneStepReachingStates, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  rw [M.probMass_pair_right]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have h0 : ∑ t : S, (M.outputStates A).indicator (fun t ↦ M.prob [r, t]) t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        by_cases ht : t ∈ M.outputStates A
        · have hle := hall t ht
          have hge := M.prob_nonneg [r, t]
          simp [Set.indicator, ht, le_antisymm hle hge]
        · simp [Set.indicator, ht]
    linarith
  · rintro ⟨t, ht, hpos⟩
    calc 0 < (M.outputStates A).indicator (fun t ↦ M.prob [r, t]) t := by
          simpa [Set.indicator, ht] using hpos
      _ ≤ ∑ x : S, (M.outputStates A).indicator (fun x ↦ M.prob [r, x]) x :=
        Finset.single_le_sum (fun x _ ↦ by
          by_cases hx : x ∈ M.outputStates A <;> simp [Set.indicator, hx, M.prob_nonneg])
          (Finset.mem_univ t)

/-- `U₁ ⊆ U`. -/
theorem MarkovChain.oneStepReachingStates_subset_reachingStates (M : MarkovChain S) (A : Set S) :
    M.oneStepReachingStates A ⊆ M.reachingStates A := by
  intro r hr
  rcases (M.mem_oneStepReachingStates_iff A).mp hr with ⟨hrA, t, htO, hpos⟩
  exact (M.mem_reachingStates_iff A).mpr ⟨hrA, [], by simp, t, htO.1, hpos⟩

/-- Every state visited along a positive-probability path in `s A* t` (`s ∈ A, t ∉ A`) belongs to
`U = reachingStates M A`, and `t ∈ outputStates M A`. -/
theorem MarkovChain.mem_reachingStates_of_pos_path (M : MarkovChain S) {A : Set S}
    {s t : S} {u : List S} (hs : s ∈ A) (ht : t ∉ A) (hu : ∀ a ∈ u, a ∈ A)
    (hpos : 0 < M.prob (s :: u ++ [t])) :
    s ∈ M.reachingStates A ∧ t ∈ M.outputStates A ∧ ∀ a ∈ u, a ∈ M.reachingStates A := by
  have hsU : s ∈ M.reachingStates A := (M.mem_reachingStates_iff A).mpr ⟨hs, u, hu, t, ht, hpos⟩
  have htO : t ∈ M.outputStates A := by
    rw [M.mem_outputStates_iff]
    refine ⟨ht, ?_⟩
    cases hrev : s :: u using List.reverseRecOn with
    | nil => simp at hrev
    | append_singleton v b =>
      have hbA : b ∈ A := by
        have hbmem : b ∈ s :: u := by rw [hrev]; exact List.mem_append_right _ List.mem_cons_self
        rcases List.mem_cons.mp hbmem with rfl | hbu
        · exact hs
        · exact hu b hbu
      have hinfix : [b, t] <:+: (s :: u) ++ [t] := by
        refine ⟨v, [], ?_⟩
        rw [List.append_nil, hrev, List.append_assoc]
        rfl
      exact ⟨b, hbA, M.prob_pos_of_infix hpos hinfix (by simp)⟩
  refine ⟨hsU, htO, fun a ha ↦ ?_⟩
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
  have hinfix : a :: q ++ [t] <:+: s :: (p ++ a :: q) ++ [t] :=
    ⟨s :: p, [], by simp [List.append_assoc]⟩
  have hpos_suf : 0 < M.prob (a :: q ++ [t]) :=
    M.prob_pos_of_infix hpos hinfix (by simp)
  exact (M.mem_reachingStates_iff A).mpr
    ⟨hu a (List.mem_append_right _ List.mem_cons_self), q,
      fun b hb ↦ hu b (List.mem_append_right _ (List.mem_cons_of_mem a hb)), t, ht, hpos_suf⟩

end StateSets

section SubmatrixAndNeumann

variable {S : Type*} [Fintype S]

/-- The restricted transition matrix `T ∈ ℝ^{U × U}` with `T(u, v) = P(uv)`. -/
noncomputable def MarkovChain.subTransMatrix (M : MarkovChain S) (A : Set S) :
    Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ :=
  fun u v ↦ M.prob [u.1, v.1]

@[simp]
theorem MarkovChain.subTransMatrix_apply (M : MarkovChain S) (A : Set S)
    (u v : M.reachingFinset A) :
    M.subTransMatrix A u v = M.prob [u.1, v.1] := by
  rw [subTransMatrix]

theorem MarkovChain.subTransMatrix_nonneg (M : MarkovChain S) (A : Set S)
    (u v : M.reachingFinset A) :
    0 ≤ M.subTransMatrix A u v :=
  M.prob_nonneg [u.1, v.1]

theorem MarkovChain.sum_subTransMatrix_le_one (M : MarkovChain S) (A : Set S)
    (u : M.reachingFinset A) :
    ∑ v : M.reachingFinset A, M.subTransMatrix A u v ≤ 1 := by
  calc ∑ v : M.reachingFinset A, M.subTransMatrix A u v
      = ∑ v ∈ M.reachingFinset A, M.prob [u.1, v] := by
        symm
        exact Finset.sum_subtype (M.reachingFinset A) (fun _ ↦ Iff.rfl) (fun v ↦ M.prob [u.1, v])
    _ ≤ ∑ v : S, M.prob [u.1, v] :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ ↦ M.prob_nonneg [u.1, v]
    _ ≤ 1 := M.sum_prob_pair_le_one u.1

theorem MarkovChain.pow_subTransMatrix_nonneg [DecidableEq S] (M : MarkovChain S) (A : Set S) :
    ∀ (k : ℕ) (u v : M.reachingFinset A), 0 ≤ (M.subTransMatrix A ^ k) u v
  | 0, u, v => by
    by_cases h : u = v <;> simp [h]
  | k + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (M.pow_subTransMatrix_nonneg A k u w) (M.subTransMatrix_nonneg A w v)

theorem MarkovChain.rowSum_pow_subTransMatrix_succ_le [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (k : ℕ) (u : M.reachingFinset A) :
    ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ (k + 1)) u v ≤
      ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ k) u v := by
  calc ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ (k + 1)) u v
      = ∑ w : M.reachingFinset A,
          (M.subTransMatrix A ^ k) u w * ∑ v : M.reachingFinset A, M.subTransMatrix A w v := by
        simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ w : M.reachingFinset A, (M.subTransMatrix A ^ k) u w * 1 :=
        Finset.sum_le_sum fun w _ ↦
          mul_le_mul_of_nonneg_left (M.sum_subTransMatrix_le_one A w)
            (M.pow_subTransMatrix_nonneg A k u w)
    _ = ∑ w : M.reachingFinset A, (M.subTransMatrix A ^ k) u w := by simp

theorem MarkovChain.rowSum_pow_subTransMatrix_antitone [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (u : M.reachingFinset A) :
    Antitone (fun k : ℕ ↦ ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ k) u v) :=
  antitone_nat_of_succ_le fun k ↦ M.rowSum_pow_subTransMatrix_succ_le A k u

/-- Combinatorial walk-sum formula: `(T^(k+1))(u, v)` equals the sum of `P(u w₁ ... w_k v)` over
all `k`-tuples `w₁, ..., w_k ∈ U`. -/
theorem MarkovChain.pow_subTransMatrix_succ_apply [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (k : ℕ) (u v : M.reachingFinset A) :
    (M.subTransMatrix A ^ (k + 1)) u v =
      ∑ f : Fin k → M.reachingFinset A,
        M.prob (u.1 :: (List.ofFn (fun i ↦ (f i).1)) ++ [v.1]) := by
  induction k generalizing v with
  | zero =>
    rw [pow_one, subTransMatrix_apply]
    simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, subTransMatrix_apply, Finset.sum_mul]
    have hmul :
        ∀ (w : M.reachingFinset A) (f : Fin k → M.reachingFinset A),
          M.prob (u.1 :: List.ofFn (fun i ↦ (f i).1) ++ [w.1]) * M.prob [w.1, v.1] =
            M.prob (u.1 :: (List.ofFn (fun i ↦ (f i).1) ++ [w.1]) ++ [v.1]) := by
      intro w f
      simpa [List.append_assoc] using
        (M.prob_append_singleton (u.1 :: List.ofFn (fun i ↦ (f i).1)) w.1 v.1).symm
    simp_rw [hmul]
    rw [← Fintype.sum_prod_type']
    let e : (M.reachingFinset A) × (Fin k → M.reachingFinset A) ≃
        (Fin (k + 1) → M.reachingFinset A) :=
      Fin.snocEquiv (fun _ ↦ M.reachingFinset A)
    refine Fintype.sum_equiv e _ _ fun ⟨w, f⟩ ↦ ?_
    congr 2
    have hfn : List.ofFn (fun i : Fin (k + 1) ↦ (e (w, f) i).1) =
        List.ofFn (fun i : Fin k ↦ (f i).1) ++ [w.1] := by
      rw [List.ofFn_succ']
      simp [e]
    rw [hfn]

/-- Combinatorial sum over words of length `k + 2` in `u U^k v` equals `(T^(k+1))(u, v)`. -/
theorem MarkovChain.tsum_pow_word_eq_pow_subTransMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (k : ℕ) (u v : M.reachingFinset A) :
    (∑' w : {w : List S // w ∈ ({[u.1]} : Language S) *
        (letterLang (M.reachingStates A)) ^ k * {[v.1]}}, M.prob w.1) =
      (M.subTransMatrix A ^ (k + 1)) u v := by
  rw [M.pow_subTransMatrix_succ_apply A k u v]
  let e : (Fin k → M.reachingFinset A) ≃
      {w : List S // w ∈ ({[u.1]} : Language S) *
        (letterLang (M.reachingStates A)) ^ k * {[v.1]}} :=
    Equiv.ofBijective
      (fun f ↦ ⟨u.1 :: List.ofFn (fun i ↦ (f i).1) ++ [v.1], by
        refine Language.mem_mul.mpr ⟨[u.1] ++ List.ofFn (fun i ↦ (f i).1),
          Language.mem_mul.mpr ⟨[u.1], rfl, List.ofFn (fun i ↦ (f i).1), ?_, rfl⟩,
          [v.1], rfl, rfl⟩
        rw [mem_pow_letterLang]
        refine ⟨List.length_ofFn, fun a ha ↦ ?_⟩
        rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        exact (M.mem_reachingFinset A).mp (f i).2⟩)
      (by
        constructor
        · intro f₁ f₂ h
          simp only [Subtype.mk.injEq, List.cons_append, List.cons.injEq, true_and] at h
          have hof : List.ofFn (fun i ↦ (f₁ i).1) = List.ofFn (fun i ↦ (f₂ i).1) :=
            List.append_cancel_right h
          funext i
          apply Subtype.ext
          have hi := congrArg (fun l : List S ↦ l[i.1]?) hof
          simpa using hi
        · rintro ⟨w, hw⟩
          rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, mid, hmid, rfl⟩, _, h2, rfl⟩
          have h1' : _ = [u.1] := h1
          have h2' : _ = [v.1] := h2
          subst h1' h2'
          rcases mem_pow_letterLang.mp hmid with ⟨hlen, hmem⟩
          refine ⟨fun i ↦ ⟨mid[i.1]'(hlen.symm ▸ i.2),
            (M.mem_reachingFinset A).mpr (hmem _ (List.getElem_mem _))⟩, ?_⟩
          apply Subtype.ext
          have hof : List.ofFn (fun i : Fin k ↦ mid[i.1]'(hlen.symm ▸ i.2)) = mid := by
            apply List.ext_getElem (by simp [hlen])
            intro n hn₁ hn₂
            simp
          simp [hof])
  rw [← e.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp [e]

/-- Total probability over all words of fixed length `k + 1` starting at `s` is at most `1`. -/
private theorem sum_prob_all_words_le_one (M : MarkovChain S) (s : S) (k : ℕ) :
    ∑ f : Fin k → S, M.prob (s :: List.ofFn f) ≤ 1 := by
  induction k generalizing s with
  | zero => simp [M.prob_singleton]
  | succ k ih =>
    let e : S × (Fin k → S) ≃ (Fin (k + 1) → S) := Fin.consEquiv (fun _ ↦ S)
    rw [← Fintype.sum_equiv e (fun p ↦ M.prob (s :: List.ofFn (e p)))
      (fun f ↦ M.prob (s :: List.ofFn f)) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    calc ∑ t : S, ∑ f : Fin k → S, M.prob (s :: List.ofFn (e (t, f)))
        = ∑ t : S, M.prob [s, t] * ∑ f : Fin k → S, M.prob (t :: List.ofFn f) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have hof : List.ofFn (e (t, f)) = t :: List.ofFn f := by
            rw [List.ofFn_succ]; rfl
          rw [hof, M.prob_cons_cons]
      _ ≤ ∑ t : S, M.prob [s, t] * 1 :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (ih t) (M.prob_nonneg [s, t])
      _ = ∑ t : S, M.prob [s, t] := by simp
      _ ≤ 1 := M.sum_prob_pair_le_one s

/-- Every state `u ∈ U` has a positive power `p > 0` where the `u`-th row sum of `T^p` is strictly
less than `1`. -/
theorem MarkovChain.exists_pow_rowSum_subTransMatrix_lt_one [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (u : M.reachingFinset A) :
    ∃ p : ℕ, 0 < p ∧ ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ p) u v < 1 := by
  obtain ⟨_, mid, _, t, htA, hpos⟩ :=
    (M.mem_reachingStates_iff A).mp ((M.mem_reachingFinset A).mp u.2)
  refine ⟨mid.length + 1, Nat.succ_pos _, ?_⟩
  simp_rw [M.pow_subTransMatrix_succ_apply A mid.length u]
  let g₀ : Fin (mid.length + 1) → S :=
    Fin.snoc (fun i : Fin mid.length ↦ mid[i.1]) t
  have hg₀_ofFn : List.ofFn g₀ = mid ++ [t] := by
    rw [List.ofFn_succ']
    have h1 : List.ofFn (fun i : Fin mid.length ↦ mid[i.1]) = mid :=
      List.ext_getElem (by simp) fun n hn₁ hn₂ ↦ by simp
    simp [g₀, h1]
  have hg₀_pos : 0 < M.prob (u.1 :: List.ofFn g₀) := by
    rw [hg₀_ofFn]
    exact hpos
  let emb : (M.reachingFinset A) × (Fin mid.length → M.reachingFinset A) ↪
      (Fin (mid.length + 1) → S) :=
    ⟨fun p ↦ Fin.snoc (fun i ↦ (p.2 i).1) p.1.1, by
      rintro ⟨v₁, f₁⟩ ⟨v₂, f₂⟩ h
      have hv : v₁.1 = v₂.1 := by
        have := congrFun h (Fin.last mid.length)
        simpa using this
      have hf : f₁ = f₂ := by
        funext i
        apply Subtype.ext
        have := congrFun h i.castSucc
        simpa using this
      exact Prod.ext (Subtype.ext hv) hf⟩
  have hsum_eq :
      ∑ v : M.reachingFinset A, ∑ f : Fin mid.length → M.reachingFinset A,
          M.prob (u.1 :: List.ofFn (fun i ↦ (f i).1) ++ [v.1]) =
        ∑ g ∈ Finset.univ.map emb, M.prob (u.1 :: List.ofFn g) := by
    rw [← Fintype.sum_prod_type', Finset.sum_map]
    refine Finset.sum_congr rfl fun ⟨v, f⟩ _ ↦ ?_
    have hof : List.ofFn (emb (v, f)) = List.ofFn (fun i ↦ (f i).1) ++ [v.1] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      change List.ofFn (fun i : Fin mid.length ↦
          Fin.snoc (α := fun _ ↦ S) (fun j ↦ (f j).1) v.1 i.castSucc) ++
          [Fin.snoc (α := fun _ ↦ S) (fun j ↦ (f j).1) v.1 (Fin.last mid.length)] = _
      simp
    rw [hof]
    rfl
  have hg₀_not_mem : g₀ ∉ Finset.univ.map emb := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨⟨v, f⟩, _, hv⟩
    have hlast := congrFun hv (Fin.last mid.length)
    change Fin.snoc (α := fun _ ↦ S) (fun i ↦ (f i).1) v.1 (Fin.last mid.length) =
      Fin.snoc (α := fun _ ↦ S) (fun i : Fin mid.length ↦ mid[i.1]) t (Fin.last mid.length) at hlast
    simp only [Fin.snoc_last] at hlast
    have hvA : v.1 ∈ A := M.reachingStates_subset A ((M.mem_reachingFinset A).mp v.2)
    exact htA (hlast ▸ hvA)
  rw [hsum_eq]
  have hle_all :
      M.prob (u.1 :: List.ofFn g₀) + ∑ g ∈ Finset.univ.map emb, M.prob (u.1 :: List.ofFn g) ≤
        ∑ g : Fin (mid.length + 1) → S, M.prob (u.1 :: List.ofFn g) := by
    rw [← Finset.sum_insert (f := fun g ↦ M.prob (u.1 :: List.ofFn g)) hg₀_not_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun g _ _ ↦ M.prob_nonneg _
  linarith [sum_prob_all_words_le_one M u.1 (mid.length + 1)]

/-- Uniform geometric row-sum contraction for `T = subTransMatrix M A`: there exist `C > 0` and
`0 < q < 1` such that `∑ v, (T^n)(u, v) ≤ C · q^n` for all `n : ℕ` and `u ∈ U`. -/
theorem MarkovChain.exists_geom_bound_subTransMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) :
    ∃ C > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ (n : ℕ) (u : M.reachingFinset A),
        ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ n) u v ≤ C * q ^ n := by
  by_cases hne : (Finset.univ : Finset (M.reachingFinset A)).Nonempty
  · choose p _ hp_lt using M.exists_pow_rowSum_subTransMatrix_lt_one A
    let P : ℕ := max 1 (Finset.univ.sup p)
    have hP_pos : 0 < P := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hP_lt : ∀ u : M.reachingFinset A,
        ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ P) u v < 1 := by
      intro u
      have hle : p u ≤ P := (Finset.le_sup (Finset.mem_univ u)).trans (le_max_right _ _)
      exact (M.rowSum_pow_subTransMatrix_antitone A u hle).trans_lt (hp_lt u)
    let α : ℝ := Finset.univ.sup' hne fun u ↦ ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ P) u v
    have hα_lt : α < 1 := (Finset.sup'_lt_iff hne).mpr fun u _ ↦ hP_lt u
    have hα_le : ∀ u : M.reachingFinset A,
        ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ P) u v ≤ α :=
      fun u ↦ Finset.le_sup' (f := fun u ↦ ∑ v, (M.subTransMatrix A ^ P) u v) (Finset.mem_univ u)
    let β : ℝ := max α (1 / 2)
    have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hβ_lt : β < 1 := max_lt hα_lt (by norm_num)
    have hrow_P : ∀ u : M.reachingFinset A,
        ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ P) u v ≤ β :=
      fun u ↦ (hα_le u).trans (le_max_left _ _)
    have hrow_mulP : ∀ (m : ℕ) (u : M.reachingFinset A),
        ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ (m * P)) u v ≤ β ^ m := by
      intro m
      induction m with
      | zero =>
        intro u
        simp [Matrix.one_apply]
      | succ m ih =>
        intro u
        rw [Nat.succ_mul, pow_add]
        calc ∑ v : M.reachingFinset A,
              (M.subTransMatrix A ^ (m * P) * M.subTransMatrix A ^ P) u v
            = ∑ w : M.reachingFinset A, (M.subTransMatrix A ^ (m * P)) u w *
                ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ P) w v := by
              simp_rw [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_comm
          _ ≤ ∑ w : M.reachingFinset A, (M.subTransMatrix A ^ (m * P)) u w * β :=
              Finset.sum_le_sum fun w _ ↦
                mul_le_mul_of_nonneg_left (hrow_P w) (M.pow_subTransMatrix_nonneg A (m * P) u w)
          _ = (∑ w : M.reachingFinset A, (M.subTransMatrix A ^ (m * P)) u w) * β := by
              rw [Finset.sum_mul]
          _ ≤ β ^ m * β := mul_le_mul_of_nonneg_right (ih u) hβ_pos.le
          _ = β ^ (m + 1) := by rw [pow_succ]
    let q : ℝ := β ^ ((P : ℝ)⁻¹)
    have hP_real_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hβ_pos _
    have hq_lt : q < 1 := Real.rpow_lt_one hβ_pos.le hβ_lt (inv_pos.mpr hP_real_pos)
    have hq_pow : q ^ P = β := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le,
        inv_mul_cancel₀ hP_real_pos.ne', Real.rpow_one]
    refine ⟨β⁻¹, inv_pos.mpr hβ_pos, q, hq_pos, hq_lt, fun n u ↦ ?_⟩
    have hdiv_le : n / P * P ≤ n := Nat.div_mul_le_self n P
    have hle_div : n ≤ (n / P + 1) * P := by
      have hlt : n < (n / P + 1) * P := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (n / P) P]
        have h1 := Nat.div_add_mod n P
        have h2 := Nat.mod_lt n hP_pos
        omega
      exact hlt.le
    have hβ_pow : β * β ^ (n / P) ≤ q ^ n := by
      calc β * β ^ (n / P) = β ^ (n / P + 1) := by rw [pow_succ']
        _ = (q ^ P) ^ (n / P + 1) := by rw [hq_pow]
        _ = q ^ ((n / P + 1) * P) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ q ^ n := pow_le_pow_of_le_one hq_pos.le hq_lt.le hle_div
    calc ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ n) u v
        ≤ ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ (n / P * P)) u v :=
          M.rowSum_pow_subTransMatrix_antitone A u hdiv_le
      _ ≤ β ^ (n / P) := hrow_mulP (n / P) u
      _ = β⁻¹ * (β * β ^ (n / P)) := by field_simp [hβ_pos.ne']
      _ ≤ β⁻¹ * q ^ n := mul_le_mul_of_nonneg_left hβ_pow (inv_nonneg.mpr hβ_pos.le)
  · refine ⟨1, zero_lt_one, 1 / 2, by norm_num, by norm_num, fun _ u ↦ ?_⟩
    exact absurd ⟨u, Finset.mem_univ u⟩ hne

/-- The powers `T^k` of `subTransMatrix M A` are summable in the matrix topology. -/
theorem MarkovChain.summable_pow_subTransMatrix [DecidableEq S] (M : MarkovChain S) (A : Set S) :
    Summable (fun k : ℕ ↦ M.subTransMatrix A ^ k) := by
  obtain ⟨C, _, q, hq0, hq1, hbound⟩ := M.exists_geom_bound_subTransMatrix A
  refine Pi.summable.mpr fun u ↦ Pi.summable.mpr fun v ↦
    Summable.of_nonneg_of_le (fun k ↦ M.pow_subTransMatrix_nonneg A k u v) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left C)
  exact (Finset.single_le_sum (fun w _ ↦ M.pow_subTransMatrix_nonneg A k u w)
    (Finset.mem_univ v)).trans (hbound k u)

/-- Entrywise summability of `(T^k)(u, v)`. -/
theorem MarkovChain.summable_pow_subTransMatrix_apply [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (u v : M.reachingFinset A) :
    Summable (fun k : ℕ ↦ (M.subTransMatrix A ^ k) u v) :=
  Pi.summable.mp (Pi.summable.mp (M.summable_pow_subTransMatrix A) u) v

/-- `T^k → 0` as `k → ∞`. -/
theorem MarkovChain.tendsto_pow_subTransMatrix_zero [DecidableEq S]
    (M : MarkovChain S) (A : Set S) :
    Filter.Tendsto (fun k : ℕ ↦ M.subTransMatrix A ^ k) Filter.atTop (nhds 0) :=
  (M.summable_pow_subTransMatrix A).tendsto_atTop_zero

/-- The matrix `1 - T` is invertible. -/
theorem MarkovChain.isUnit_one_sub_subTransMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) :
    IsUnit ((1 : Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ) - M.subTransMatrix A) := by
  have hsum := M.summable_pow_subTransMatrix A
  exact ⟨⟨1 - M.subTransMatrix A, ∑' k : ℕ, M.subTransMatrix A ^ k,
    hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- The fundamental matrix `Q = (1 - T)⁻¹ ∈ ℝ^{U × U}`. -/
noncomputable def MarkovChain.fundamentalMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) :
    Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ :=
  (1 - M.subTransMatrix A)⁻¹

/-- Neumann series `HasSum (fun k ↦ T^k) Q` (`Q = 1 + T + T^2 + …`). -/
theorem MarkovChain.hasSum_pow_fundamentalMatrix [DecidableEq S]
    (M : MarkovChain S) (A : Set S) :
    HasSum (fun k : ℕ ↦ M.subTransMatrix A ^ k) (M.fundamentalMatrix A) := by
  have hsum := M.summable_pow_subTransMatrix A
  rw [fundamentalMatrix, Matrix.inv_eq_right_inv hsum.one_sub_mul_tsum_pow]
  exact hsum.hasSum

/-- Characterization of `Q = (1 - T)⁻¹` by a right inverse of `1 - T`. -/
theorem MarkovChain.fundamentalMatrix_eq_of_right_inv [DecidableEq S]
    (M : MarkovChain S) (A : Set S)
    (Q₀ : Matrix (M.reachingFinset A) (M.reachingFinset A) ℝ)
    (hinv : (1 - M.subTransMatrix A) * Q₀ = 1) :
    M.fundamentalMatrix A = Q₀ := by
  rw [fundamentalMatrix, Matrix.inv_eq_right_inv hinv]

/-- Entrywise Neumann series `Q(u, v) = ∑' k, (T^k)(u, v)`. -/
theorem MarkovChain.fundamentalMatrix_apply_eq_tsum [DecidableEq S]
    (M : MarkovChain S) (A : Set S) (u v : M.reachingFinset A) :
    M.fundamentalMatrix A u v = ∑' k : ℕ, (M.subTransMatrix A ^ k) u v :=
  (Pi.hasSum.mp (Pi.hasSum.mp (M.hasSum_pow_fundamentalMatrix A) u) v).tsum_eq.symm

end SubmatrixAndNeumann

section RewardSummability

variable {S : Type*} [Fintype S]

/-- For `s ∈ A` and `t ∉ A`, `P(y) · |y|` is summable over `s A* t`. -/
theorem MarkovChain.summable_prob_mul_length_kstar (M : MarkovChain S) (A : Set S)
    {s t : S} (hs : s ∈ A) (ht : t ∉ A) :
    Summable (fun y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}} ↦
      M.prob y.1 * (y.1.length : ℝ)) := by
  classical
  by_cases hsU : s ∈ M.reachingStates A
  · let sU : M.reachingFinset A := ⟨s, (M.mem_reachingFinset A).mpr hsU⟩
    obtain ⟨C, _, q, hq0, hq1, hbound⟩ := M.exists_geom_bound_subTransMatrix A
    have hgeom : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (C * q ^ n)) := by
      have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
          (by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1)
      have h2 : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq0.le hq1
      have h3 : Summable (fun n : ℕ ↦ ((n : ℝ) * q ^ n + 2 * q ^ n) * C) :=
        (h1.add (h2.mul_left 2)).mul_right C
      refine h3.congr fun n ↦ ?_
      push_cast
      ring
    let e : (n : ℕ) × (Fin n → {a : S // a ∈ A}) ≃
        {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}} :=
      Equiv.ofBijective
        (fun p ↦ ⟨s :: List.ofFn (fun i ↦ (p.2 i).1) ++ [t],
          Language.mem_mul.mpr ⟨[s] ++ List.ofFn (fun i ↦ (p.2 i).1),
            Language.mem_mul.mpr ⟨[s], rfl, List.ofFn (fun i ↦ (p.2 i).1),
              mem_kstar_letterLang.mpr fun a ha ↦ by
                rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact (p.2 i).2, rfl⟩,
            [t], rfl, rfl⟩⟩)
        (by
          constructor
          · rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
            simp only [Subtype.mk.injEq, List.cons_append, List.cons.injEq, true_and] at h
            have hof : List.ofFn (fun i ↦ (f₁ i).1) = List.ofFn (fun i ↦ (f₂ i).1) :=
              List.append_cancel_right h
            have hn : n₁ = n₂ := by
              have := congrArg List.length hof
              simpa using this
            subst hn
            refine Sigma.ext rfl (heq_of_eq ?_)
            funext i
            apply Subtype.ext
            have hi := congrArg (fun l : List S ↦ l[i.1]?) hof
            simpa using hi
          · rintro ⟨w, hw⟩
            rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, mid, hmid, rfl⟩, _, h2, rfl⟩
            have h1' : _ = [s] := h1
            have h2' : _ = [t] := h2
            subst h1' h2'
            have hmidA := mem_kstar_letterLang.mp hmid
            refine ⟨⟨mid.length, fun i ↦ ⟨mid[i.1], hmidA _ (List.getElem_mem _)⟩⟩, ?_⟩
            apply Subtype.ext
            have hof : List.ofFn (fun i : Fin mid.length ↦ mid[i.1]) = mid :=
              List.ext_getElem (by simp) fun n hn₁ hn₂ ↦ by simp
            simp [hof])
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun p ↦
      mul_nonneg (M.prob_nonneg _) (Nat.cast_nonneg _))).mpr ?_
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦
      mul_nonneg (M.prob_nonneg _) (Nat.cast_nonneg _)) (fun n ↦ ?_) hgeom
    rw [tsum_fintype]
    have hlen : ∀ f : Fin n → {a : S // a ∈ A},
        (e ⟨n, f⟩).1 = s :: List.ofFn (fun i ↦ (f i).1) ++ [t] := fun f ↦ by
      simp [e]
    simp only [hlen, List.length_append, List.length_cons, List.length_ofFn, List.length_nil]
    have hnat : n + 1 + (0 + 1) = n + 2 := by omega
    rw [hnat, ← Finset.sum_mul, mul_comm _ (((n + 2 : ℕ) : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hbound_n :
        ∑ f : Fin n → {a : S // a ∈ A}, M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t]) ≤
          ∑ v : M.reachingFinset A, (M.subTransMatrix A ^ n) sU v := by
      cases n with
      | zero =>
        simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have huniq : ∑ f : Fin 0 → {a : S // a ∈ A},
            M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t]) = M.prob [s, t] := by
          simp
        rw [huniq]
        exact M.prob_le_one [s, t]
      | succ m =>
        have hU_only :
            ∑ f : Fin (m + 1) → {a : S // a ∈ A},
                M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t]) =
              ∑ f : Fin (m + 1) → M.reachingFinset A,
                M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t]) := by
          let emb : (Fin (m + 1) → M.reachingFinset A) ↪ (Fin (m + 1) → {a : S // a ∈ A}) :=
            ⟨fun f i ↦ ⟨(f i).1, M.reachingStates_subset A ((M.mem_reachingFinset A).mp (f i).2)⟩,
              fun f₁ f₂ h ↦ by
                funext i
                apply Subtype.ext
                exact congrArg (Subtype.val : {a : S // a ∈ A} → S) (congrFun h i)⟩
          have hmap :
              ∑ f ∈ Finset.univ.map emb, M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t]) =
                ∑ f : Fin (m + 1) → M.reachingFinset A,
                  M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t]) := by
            rw [Finset.sum_map]
            rfl
          rw [← hmap]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf_not ↦ ?_
          by_contra hne0
          have hpos : 0 < M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t]) :=
            lt_of_le_of_ne (M.prob_nonneg _) (Ne.symm hne0)
          have hreach := (M.mem_reachingStates_of_pos_path hs ht
            (fun a ha ↦ by rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact (f i).2) hpos).2.2
          refine hf_not (Finset.mem_map.mpr ⟨fun i ↦ ⟨(f i).1,
            (M.mem_reachingFinset A).mpr (hreach (f i).1 (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩,
            Finset.mem_univ _, ?_⟩)
          funext i
          rfl
        rw [hU_only]
        let e' : (M.reachingFinset A) × (Fin m → M.reachingFinset A) ≃
            (Fin (m + 1) → M.reachingFinset A) :=
          Fin.snocEquiv (fun _ ↦ M.reachingFinset A)
        rw [← Fintype.sum_equiv e'
          (fun p ↦ M.prob (s :: List.ofFn (fun i ↦ (e' p i).1) ++ [t]))
          (fun f ↦ M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [t])) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [M.pow_subTransMatrix_succ_apply A m sU v]
        refine Finset.sum_le_sum fun f _ ↦ ?_
        have hof : List.ofFn (fun i : Fin (m + 1) ↦ (e' (v, f) i).1) =
            List.ofFn (fun i : Fin m ↦ (f i).1) ++ [v.1] := by
          rw [List.ofFn_succ']
          simp [e']
        rw [hof]
        have hsplit :
            M.prob (s :: (List.ofFn (fun i ↦ (f i).1) ++ [v.1]) ++ [t]) =
              M.prob (s :: List.ofFn (fun i ↦ (f i).1) ++ [v.1]) * M.prob [v.1, t] := by
          simpa [List.append_assoc] using
            M.prob_append_singleton (s :: List.ofFn (fun i ↦ (f i).1)) v.1 t
        rw [hsplit]
        exact mul_le_of_le_one_right (M.prob_nonneg _) (M.prob_le_one [v.1, t])
    exact hbound_n.trans (hbound n sU)
  · have hzero : ∀ y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}},
        M.prob y.1 * (y.1.length : ℝ) = 0 := by
      rintro ⟨w, hw⟩
      rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, u, hu, rfl⟩, _, h2, rfl⟩
      have h1' : _ = [s] := h1
      have h2' : _ = [t] := h2
      subst h1' h2'
      have h0 : M.prob ([s] ++ u ++ [t]) = 0 := by
        by_contra hne
        have hpos : 0 < M.prob (s :: u ++ [t]) :=
          lt_of_le_of_ne (M.prob_nonneg _) (Ne.symm hne)
        exact hsU ((M.mem_reachingStates_iff A).mpr
          ⟨hs, u, mem_kstar_letterLang.mp hu, t, ht, hpos⟩)
      rw [h0, zero_mul]
    simp_rw [hzero]
    exact summable_zero

/-- Summability of `P(y) · |y|` over `(red(A)⁻¹([a, b]))_⊥` for any pair `[a, b]`. -/
private theorem summable_prob_mul_length_pair (M : MarkovChain S) (A : Set S) (a b : S) :
    Summable (fun y : {w : List S // w ∈ prefixMin (redPreimage A {[a, b]})} ↦
      M.prob y.1 * (y.1.length : ℝ)) := by
  by_cases ha : a ∈ A
  · by_cases hb : b ∈ A
    · rw [(prefixMin_redPreimage_pair A a b).1 ⟨ha, hb⟩]
      have _ : IsEmpty {w : List S // w ∈ (0 : Language S)} := ⟨fun x ↦ x.2⟩
      exact Summable.of_finite
    · rw [(prefixMin_redPreimage_pair A a b).2.1 ⟨ha, hb⟩]
      exact M.summable_prob_mul_length_kstar A ha hb
  · by_cases hb : b ∈ A
    · rw [(prefixMin_redPreimage_pair A a b).2.2.1 ⟨ha, hb⟩]
      let _ : Unique {w : List S // w ∈ ({[a, b]} : Language S)} :=
        ⟨⟨⟨[a, b], rfl⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext hw⟩
      exact Summable.of_finite
    · rw [(prefixMin_redPreimage_pair A a b).2.2.2 ⟨ha, hb⟩]
      let _ : Unique {w : List S // w ∈ ({[a, b]} : Language S)} :=
        ⟨⟨⟨[a, b], rfl⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext hw⟩
      exact Summable.of_finite

/-- Unconditional summability of `P(y) · |y|` over `(red(A)⁻¹(x))_⊥` for every `x` with
`2 ≤ |x|`. -/
theorem MarkovChain.summable_prob_mul_length_prefixMin_redPreimage
    (M : MarkovChain S) (A : Set S) :
    ∀ (x : List S), 2 ≤ x.length →
      Summable (fun y : {w : List S // w ∈ prefixMin (redPreimage A {x})} ↦
        M.prob y.1 * (y.1.length : ℝ)) := by
  intro x hx
  induction x using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton x' b ih =>
    cases x' using List.reverseRecOn with
    | nil => simp at hx
    | append_singleton x'' a =>
      cases x'' with
      | nil => exact summable_prob_mul_length_pair M A a b
      | cons c x''' =>
        have hih1 := ih (by simp)
        have hih2 := summable_prob_mul_length_pair M A a b
        have hEq : (c :: x''') ++ [a] ++ [b] = (c :: x''') ++ a :: [b] := by
          simp [List.append_assoc]
        rw [hEq, ← (pathConcatEquiv A (c :: x''') [b] a).summable_iff]
        have hprob1 := M.summable_prob_prefixMin (redPreimage A {(c :: x''') ++ [a]})
        have hprob2 := M.summable_prob_prefixMin (redPreimage A {[a, b]})
        have hsum_add : Summable (fun p :
            {u : List S // u ∈ prefixMin (redPreimage A {(c :: x''') ++ [a]})} ×
              {v : List S // v ∈ prefixMin (redPreimage A {[a, b]})} ↦
            (M.prob p.1.1 * (p.1.1.length : ℝ)) * M.prob p.2.1 +
              M.prob p.1.1 * (M.prob p.2.1 * (p.2.1.length : ℝ))) :=
          (hih1.mul_of_nonneg hprob2 (fun _ ↦ mul_nonneg (M.prob_nonneg _) (Nat.cast_nonneg _))
            (fun _ ↦ M.prob_nonneg _)).add
            (hprob1.mul_of_nonneg hih2 (fun _ ↦ M.prob_nonneg _)
              (fun _ ↦ mul_nonneg (M.prob_nonneg _) (Nat.cast_nonneg _)))
        refine Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (M.prob_nonneg _) (Nat.cast_nonneg _)) (fun ⟨u, v⟩ ↦ ?_) hsum_add
        simp only [Function.comp_apply, pathConcatEquiv_apply]
        obtain ⟨u', _, _, h1, hu'⟩ := prefixMin_redPreimage_le_right A (c :: x''') a u.2
        have h1' : _ = [a] := h1
        subst h1'
        obtain ⟨_, h2, v', _, hv'⟩ := prefixMin_redPreimage_le_left A a [b] v.2
        have h2' : _ = [a] := h2
        subst h2'
        have hueq : u.1 = u' ++ [a] := hu'.symm
        have hveq : v.1 = a :: v' := by simpa using hv'.symm
        have hpmul : M.prob (u.1 ++ v.1.tail) = M.prob u.1 * M.prob v.1 := by
          rw [hueq, hveq, List.tail_cons, List.append_assoc]
          exact M.prob_mul u' v' a
        have hlen_le : ((u.1 ++ v.1.tail).length : ℝ) ≤ (u.1.length : ℝ) + (v.1.length : ℝ) := by
          norm_cast
          rw [List.length_append, List.length_tail]
          omega
        rw [hpmul]
        calc M.prob u.1 * M.prob v.1 * ((u.1 ++ v.1.tail).length : ℝ)
            ≤ M.prob u.1 * M.prob v.1 * ((u.1.length : ℝ) + (v.1.length : ℝ)) :=
              mul_le_mul_of_nonneg_left hlen_le
                (mul_nonneg (M.prob_nonneg _) (M.prob_nonneg _))
          _ = M.prob u.1 * (u.1.length : ℝ) * M.prob v.1 +
                M.prob u.1 * (M.prob v.1 * (v.1.length : ℝ)) := by ring

/-- Unconditional absolute summability of `P(y) · R(y)` over `(red(A)⁻¹(x))_⊥` for every `x` with
`2 ≤ |x|`. -/
theorem MRM.summable_prob_mul_abs_reward_prefixMin_redPreimage (ℳ : MRM S) (A : Set S)
    {x : List S} (hx : 2 ≤ x.length) :
    Summable (fun y : {w : List S // w ∈ prefixMin (redPreimage A {x})} ↦
      |ℳ.prob y.1 * ℳ.reward y.1|) := by
  have hlen := (ℳ.toMarkovChain.summable_prob_mul_length_prefixMin_redPreimage A x hx).mul_right
    ℳ.maxAbsReward
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_) hlen
  rw [abs_mul, abs_of_nonneg (ℳ.prob_nonneg y.1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (ℳ.abs_reward_le_length_mul_maxAbsReward y.1)
    (ℳ.prob_nonneg y.1)

/-- Unconditional summability of `P(y) · R(y)` over `(red(A)⁻¹(x))_⊥` for every `x` with
`2 ≤ |x|`. -/
theorem MRM.summable_prob_mul_reward_prefixMin_redPreimage (ℳ : MRM S) (A : Set S)
    {x : List S} (hx : 2 ≤ x.length) :
    Summable (fun y : {w : List S // w ∈ prefixMin (redPreimage A {x})} ↦
      ℳ.prob y.1 * ℳ.reward y.1) :=
  (ℳ.summable_prob_mul_abs_reward_prefixMin_redPreimage A hx).of_abs

end RewardSummability

end Papers.arxiv_2608_25139
