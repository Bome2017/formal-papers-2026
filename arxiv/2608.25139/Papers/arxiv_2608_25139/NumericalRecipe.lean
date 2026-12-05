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

public import Papers.arxiv_2608_25139.ExpectedVisits

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith

/-!
# Expected Visits and the Numerical Recipe Theorem

Formalization of Lemmas 3–4 and Theorem 5 (Section 5, "Numerical Recipe") of Hartmanns and
Modderman, "Path Abstraction for Markov Reward Models" (`arXiv:2608.25139`).

## Main definitions

* `MarkovChain.evt`, `MarkovChain.evtLen`: expected number of visits `evt_{ij}` and
  length-stratified `evt_{ij}^{(l)}`.

## Main results

* `MarkovChain.evt_eq_tsum_evtLen`: length stratification `evt_{ij} = ∑_{l=1}^∞ evt_{ij}^{(l)}`.
* `MRM.prob_mul_reward_pathAbstr_eq_sum_evt`: Lemma 3, expressing
  `P'(st) R'(st)` as `∑_{i ∈ U, j ∈ U ∪ {t}} evt_{ij} · R(ij)`.
* `MarkovChain.evtLen_eq_sum_probMass`, `MarkovChain.evt_eq_sum_probMass_of_mem_reaching`,
  `MarkovChain.evt_eq_prob_add_probMass_of_eq_target`, `MarkovChain.evt_eq_tsum_of_ne_target`,
  and `MarkovChain.evt_eq_cases`: Lemma 4.
* `MRM.prob_mul_reward_pathAbstr_eq_matrix_formula` and
  `MRM.prob_mul_reward_pathAbstr_eq_matrix_formula_filtered`: Theorem 5, the full linear-algebra
  formula for `P'(st) R'(st)`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_25139

section FactorHelpers

variable {S : Type*}

/-- Helper equivalence for length-`(l + 1)` words containing `[i, j]` at index `a < l`. -/
private theorem mem_allLetters_pair_iff {l a : ℕ} (ha : a < l) {y : List S}
    (hlen : y.length = l + 1) (i j : S) :
    y ∈ (allLetters : Language S) ^ a * {[i, j]} * (allLetters : Language S) ^ (l - a - 1) ↔
      [i, j] <+: y.drop a := by
  rw [mem_allLetters_mul_pair_mul_allLetters]
  constructor
  · rintro ⟨p, q, hplen, _, rfl⟩
    refine ⟨q, ?_⟩
    rw [List.append_assoc, ← hplen, List.drop_left]
  · rintro ⟨q, hq⟩
    have htake : (y.take a).length = a := List.length_take_of_le (by omega)
    have hqlen : q.length = l - a - 1 := by
      have h1 := congrArg List.length hq
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop,
        hlen] at h1
      omega
    refine ⟨y.take a, q, htake, hqlen, ?_⟩
    rw [List.append_assoc, hq, List.take_append_drop]

/-- For `t ∉ U` and `y ∈ s U* t` (`s ∈ U`), `|y|_{it}` is `1` iff `y` ends with `[i, t]`,
and `0` otherwise. -/
private theorem factorOcc_target_pair {U : Set S} {s t i : S} (hs : s ∈ U) (ht : t ∉ U)
    {u : List S} (hu : ∀ a ∈ u, a ∈ U) :
    factorOcc ([s] ++ u ++ [t]) [i, t] =
      by classical exact if ([s] ++ u).getLast? = some i then 1 else 0 := by
  classical
  have hlast_t : ∀ a ∈ [s] ++ u, a ≠ t := fun a ha hat ↦ by
    subst hat
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | h
    · exact ht hs
    · exact ht (hu a h)
  rw [factorOcc_pair_eq_card_range]
  have hlen : ([s] ++ u ++ [t]).length - 1 = u.length + 1 := by simp
  rw [hlen]
  have hdrop_iff : ∀ k < u.length + 1,
      [i, t] <+: ([s] ++ u ++ [t]).drop k ↔ k = u.length ∧ ([s] ++ u).getLast? = some i := by
    intro k hk
    constructor
    · rintro ⟨q, hq⟩
      have hlen_q : q.length = u.length - k := by
        have h1 := congrArg List.length hq
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop] at h1
        omega
      by_cases hku : k = u.length
      · subst hku
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hq0
        refine ⟨rfl, ?_⟩
        cases hrev : [s] ++ u using List.reverseRecOn with
        | nil => simp at hrev
        | append_singleton v b =>
          have hvlen : v.length = u.length := by
            have := congrArg List.length hrev
            simp at this
            omega
          rw [hrev, List.append_assoc, ← hvlen, List.drop_left] at hq
          have hbi : b = i := (List.cons.inj hq).1.symm
          rw [hbi, List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
      · exfalso
        have hlt : k + 1 < ([s] ++ u).length := by simp; omega
        have ht_in : ([s] ++ u)[k + 1]? = some t := by
          have h1 := List.getElem?_append_left (l₁ := [s] ++ u) (l₂ := [t]) hlt
          have h2 : ([s] ++ u ++ [t])[k + 1]? = (([s] ++ u ++ [t]).drop k)[1]? := by
            rw [List.getElem?_drop]
          rw [← h1, h2, ← hq]
          rfl
        exact hlast_t t (List.mem_of_getElem? ht_in) rfl
    · rintro ⟨rfl, hlast⟩
      refine ⟨[], ?_⟩
      cases hrev : [s] ++ u using List.reverseRecOn with
      | nil => simp at hrev
      | append_singleton v b =>
        have hvlen : v.length = u.length := by
          have := congrArg List.length hrev
          simp at this
          omega
        have hbi : b = i := by
          rw [hrev, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
          exact Option.some.inj hlast
        rw [hbi, List.append_assoc, ← hvlen, List.drop_left]
        rfl
  have hfilt :
      (Finset.range (u.length + 1)).filter (fun k ↦ [i, t] <+: ([s] ++ u ++ [t]).drop k) =
        if ([s] ++ u).getLast? = some i then {u.length} else ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs with hlast
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hpre⟩; exact ((hdrop_iff k hk).mp hpre).1
      · rintro rfl
        exact ⟨Nat.lt_succ_self _, (hdrop_iff u.length (Nat.lt_succ_self _)).mpr ⟨rfl, hlast⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hk hpre
      exact hlast ((hdrop_iff k hk).mp hpre).2
  rw [hfilt]
  split_ifs <;> simp

end FactorHelpers

section ExpectedVisits

variable {S : Type*} [Fintype S]

/-- Expected number of visits `evt_{ij} = ∑_{y ∈ s U* t} P(y) · |y|_{ij}`. -/
noncomputable def MarkovChain.evt (M : MarkovChain S) (A : Set S) (s t i j : S) : ℝ :=
  ∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang (M.reachingStates A))∗ * {[t]}},
    M.prob y.1 * (factorOcc y.1 [i, j] : ℝ)

/-- Length-stratified expected visits `evt_{ij}^{(l)} = ∑_{y ∈ s U^{l-1} t} P(y) · |y|_{ij}`. -/
noncomputable def MarkovChain.evtLen (M : MarkovChain S) (A : Set S) (s t i j : S) (l : ℕ) : ℝ :=
  ∑' y : {w : List S // w ∈ ({[s]} : Language S) *
    (letterLang (M.reachingStates A)) ^ (l - 1) * {[t]}},
    M.prob y.1 * (factorOcc y.1 [i, j] : ℝ)

/-- Summability of `P(y) · |y|_{ij}` over `s U* t` for `s ∈ A`, `t ∉ A`. -/
theorem MarkovChain.summable_prob_mul_factorOcc_reaching (M : MarkovChain S) (A : Set S)
    {s t : S} (hs : s ∈ A) (ht : t ∉ A) (i j : S) :
    Summable (fun y : {w : List S // w ∈ ({[s]} : Language S) *
      (letterLang (M.reachingStates A))∗ * {[t]}} ↦
      M.prob y.1 * (factorOcc y.1 [i, j] : ℝ)) := by
  have hlen_A := M.summable_prob_mul_length_kstar A hs ht
  let emb : {w : List S // w ∈ ({[s]} : Language S) *
        (letterLang (M.reachingStates A))∗ * {[t]}} →
      {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}} :=
    fun y ↦ ⟨y.1, by
      obtain ⟨u, hu, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp y.2
      exact mem_singleton_mul_kstar_mul_singleton.mpr
        ⟨u, fun a ha ↦ M.reachingStates_subset A (hu a ha), heq⟩⟩
  have hinj : Function.Injective emb := fun y₁ y₂ h ↦ by
    cases y₁; cases y₂
    simp only [emb, Subtype.mk.injEq] at h
    exact Subtype.ext h
  have hlen_U := hlen_A.comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (M.prob_nonneg _) (Nat.cast_nonneg _))
    (fun y ↦ ?_) hlen_U
  change M.prob y.1 * (factorOcc y.1 [i, j] : ℝ) ≤ M.prob y.1 * (y.1.length : ℝ)
  refine mul_le_mul_of_nonneg_left ?_ (M.prob_nonneg y.1)
  norm_cast
  classical
  rw [factorOcc_pair_eq_card_range]
  exact (Finset.card_filter_le _ _).trans (by simp only [Finset.card_range]; exact Nat.sub_le _ _)

/-- Length stratification `evt_{ij} = ∑_{l=1}^∞ evt_{ij}^{(l)}`. -/
theorem MarkovChain.evt_eq_tsum_evtLen (M : MarkovChain S) (A : Set S)
    {s t : S} (hs : s ∈ A) (ht : t ∉ A) (i j : S) :
    M.evt A s t i j = ∑' l : ℕ, M.evtLen A s t i j (l + 1) := by
  set U := M.reachingStates A
  rw [MarkovChain.evt]
  have hlen_eq : ∀ l : ℕ, M.evtLen A s t i j (l + 1) =
      ∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}},
        M.prob y.1 * (factorOcc y.1 [i, j] : ℝ) := fun l ↦ by
    rw [MarkovChain.evtLen]
    rfl
  simp_rw [hlen_eq]
  have hsum : Summable (fun p : (l : ℕ) ×
      {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}} ↦
      M.prob p.2.1 * (factorOcc p.2.1 [i, j] : ℝ)) :=
    ((M.summable_prob_mul_factorOcc_reaching A hs ht i j).comp_injective
      (kstarLenEquiv U s t).injective).congr fun ⟨k, w⟩ ↦ by
        simp only [Function.comp_apply, kstarLenEquiv_val]
  have hfib : ∀ l : ℕ,
      Summable (fun y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}} ↦
        M.prob y.1 * (factorOcc y.1 [i, j] : ℝ)) := fun l ↦ by
    have : Finite {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}} := by
      let f : (Fin l → S) → List S := fun g ↦ [s] ++ List.ofFn g ++ [t]
      have hfin :
          ({w : List S | w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}}).Finite := by
        refine (Set.finite_range f).subset fun w hw ↦ ?_
        obtain ⟨mid, hml, _, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw
        refine ⟨fun k ↦ mid[k.1]'(hml.symm ▸ k.2), ?_⟩
        have hof : List.ofFn (fun k : Fin l ↦ mid[k.1]'(hml.symm ▸ k.2)) = mid :=
          List.ext_getElem (by simp [hml]) fun n _ _ ↦ by simp
        simp [f, hof]
      exact hfin.to_subtype
    exact Summable.of_finite
  calc ∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}},
          M.prob y.1 * (factorOcc y.1 [i, j] : ℝ)
      = ∑' p : (l : ℕ) × {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}},
          M.prob (kstarLenEquiv U s t p).1 * (factorOcc (kstarLenEquiv U s t p).1 [i, j] : ℝ) :=
        ((kstarLenEquiv U s t).tsum_eq
          (fun y ↦ M.prob y.1 * (factorOcc y.1 [i, j] : ℝ))).symm
    _ = ∑' p : (l : ℕ) × {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}},
          M.prob p.2.1 * (factorOcc p.2.1 [i, j] : ℝ) :=
        tsum_congr fun ⟨k, w⟩ ↦ by rw [kstarLenEquiv_val]
    _ = ∑' l : ℕ, ∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U) ^ l * {[t]}},
          M.prob y.1 * (factorOcc y.1 [i, j] : ℝ) := hsum.tsum_sigma' hfib

/-- **Lemma 3**: for `s ∈ I ∩ U`, `t ∈ O`,
and `P'(st) > 0`, `P'(st) R'(st) = ∑_{i ∈ U, j ∈ U ∪ {t}} evt_{ij} · R(ij)`. -/
theorem MRM.prob_mul_reward_pathAbstr_eq_sum_evt [DecidableEq S] (ℳ : MRM S) (A : Set S)
    {s t : S} (hs : s ∈ ℳ.toMarkovChain.inputStates A ∩ ℳ.toMarkovChain.reachingStates A)
    (ht : t ∈ ℳ.toMarkovChain.outputStates A)
    (hpos : 0 < (ℳ.pathAbstr A).prob [s, t]) :
    (ℳ.pathAbstr A).prob [s, t] * (ℳ.pathAbstr A).reward [s, t] =
      ∑ i ∈ ℳ.toMarkovChain.reachingFinset A,
        ∑ j ∈ insert t (ℳ.toMarkovChain.reachingFinset A),
          ℳ.toMarkovChain.evt A s t i j * ℳ.reward [i, j] := by
  set M := ℳ.toMarkovChain
  set U := M.reachingStates A
  have hsA : s ∈ A := M.inputStates_subset A hs.1
  have htA : t ∉ A := M.outputStates_subset_compl A ht
  have htU : t ∉ U := fun h ↦ htA (M.reachingStates_subset A h)
  rw [ℳ.pathAbstr_reward_pair_of_input_output A hs ht hpos, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul]
  have hU_eq :
      (∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t]}},
          ℳ.prob y.1 * ℳ.reward y.1) =
        ∑' y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}},
          ℳ.prob y.1 * ℳ.reward y.1 := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun y ↦ ⟨y.1.1, by
        obtain ⟨u, hu, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp y.1.2
        exact mem_singleton_mul_kstar_mul_singleton.mpr
          ⟨u, fun a ha ↦ M.reachingStates_subset A (hu a ha), heq⟩⟩)
      (fun y₁ y₂ h ↦ by
        cases y₁; cases y₂
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext (Subtype.ext h)) ?_ (fun _ ↦ rfl)
    rintro ⟨w, hw⟩ hne
    simp only [Function.mem_support, ne_eq] at hne
    have hpos_w : 0 < ℳ.prob w :=
      lt_of_le_of_ne (ℳ.prob_nonneg w) fun h0 ↦ hne (by rw [← h0, zero_mul])
    obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
    have hreach := (M.mem_reachingStates_of_pos_path hsA htA hu
      (by simpa [List.append_assoc] using hpos_w)).2.2
    exact ⟨⟨⟨[s] ++ u ++ [t], mem_singleton_mul_kstar_mul_singleton.mpr ⟨u, hreach, rfl⟩⟩, hne⟩,
      rfl⟩
  rw [hU_eq]
  have hrew : ∀ y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}},
      ℳ.prob y.1 * ℳ.reward y.1 =
        ∑ i ∈ M.reachingFinset A, ∑ j ∈ insert t (M.reachingFinset A),
          ℳ.prob y.1 * (factorOcc y.1 [i, j] : ℝ) * ℳ.reward [i, j] := by
    rintro ⟨w, hw⟩
    dsimp only
    by_cases hpw : 0 < ℳ.prob w
    · rw [ℳ.reward_eq_sum_factorOcc hpw, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      obtain ⟨u, huU, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
      have hocc0 : ∀ i j : S, (i ∉ M.reachingFinset A ∨ j ∉ insert t (M.reachingFinset A)) →
          factorOcc ([s] ++ u ++ [t]) [i, j] = 0 := by
        intro i j hnot
        by_contra hne
        obtain ⟨p, q, hpq⟩ := (factorOcc_pos_iff_isInfix _ _).mp (Nat.pos_of_ne_zero hne)
        have hmem_all : ∀ a ∈ [s] ++ u ++ [t], a ∈ U ∨ a = t := by
          intro a ha
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with (rfl | ha) | rfl
          · exact Or.inl hs.2
          · exact Or.inl (huU a ha)
          · exact Or.inr rfl
        have hj_mem : j ∈ [s] ++ u ++ [t] := by rw [← hpq]; simp
        have hi_mem : i ∈ [s] ++ u ++ [t] := by rw [← hpq]; simp
        rcases hnot with hi | hj
        · have hi_notU : i ∉ U := fun h ↦ hi ((M.mem_reachingFinset A).mpr h)
          have hit : i = t := (hmem_all i hi_mem).resolve_left hi_notU
          rw [hit] at hpq
          have hplen : p.length < ([s] ++ u).length := by
            have h1 := congrArg List.length hpq
            simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
            omega
          have ht_in : ([s] ++ u)[p.length]? = some t := by
            have h1 := List.getElem?_append_left (l₁ := [s] ++ u) (l₂ := [t]) hplen
            rw [← h1, ← hpq, List.append_assoc, List.getElem?_append_right le_rfl]
            simp
          have ht_mem : t ∈ [s] ++ u := List.mem_of_getElem? ht_in
          simp only [List.mem_append, List.mem_singleton] at ht_mem
          rcases ht_mem with rfl | h
          · exact htU hs.2
          · exact htU (huU t h)
        · rcases hmem_all j hj_mem with hjU | rfl
          · exact hj (Finset.mem_insert_of_mem ((M.mem_reachingFinset A).mpr hjU))
          · exact hj (Finset.mem_insert_self _ _)
      symm
      calc ∑ i ∈ M.reachingFinset A, ∑ j ∈ insert t (M.reachingFinset A),
              ℳ.prob ([s] ++ u ++ [t]) * (factorOcc ([s] ++ u ++ [t]) [i, j] : ℝ) * ℳ.reward [i, j]
          = ∑ i ∈ M.reachingFinset A, ∑ j : S,
              ℳ.prob ([s] ++ u ++ [t]) * (factorOcc ([s] ++ u ++ [t]) [i, j] : ℝ) *
                ℳ.reward [i, j] := by
            refine Finset.sum_congr rfl fun i _ ↦
              Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
            rw [hocc0 i j (Or.inr hj)]
            simp
        _ = ∑ i : S, ∑ j : S,
              ℳ.prob ([s] ++ u ++ [t]) * (factorOcc ([s] ++ u ++ [t]) [i, j] : ℝ) *
                ℳ.reward [i, j] := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
              Finset.sum_eq_zero fun j _ ↦ ?_
            rw [hocc0 i j (Or.inl hi)]
            simp
    · have h0 : ℳ.prob w = 0 := le_antisymm (not_lt.mp hpw) (ℳ.prob_nonneg w)
      simp [h0]
  simp_rw [hrew]
  have hsum_ij : ∀ i j : S,
      Summable (fun y : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}} ↦
        ℳ.prob y.1 * (factorOcc y.1 [i, j] : ℝ) * ℳ.reward [i, j]) := fun i j ↦
    (M.summable_prob_mul_factorOcc_reaching A hsA htA i j).mul_right (ℳ.reward [i, j])
  rw [Summable.tsum_finsetSum fun i _ ↦
    (hasSum_sum fun j _ ↦ (hsum_ij i j).hasSum).summable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Summable.tsum_finsetSum fun j _ ↦ hsum_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_right, MarkovChain.evt]

/-- **Lemma 4 (Part 1)**:
for every `l ≥ 1`, `evt_{ij}^{(l)} = ∑_{a=0}^{l-1} P(s U^{l-1} t ∩ S^a ij S^{l-a-1})`. -/
theorem MarkovChain.evtLen_eq_sum_probMass (M : MarkovChain S) (A : Set S)
    (s t i j : S) {l : ℕ} (hl : 1 ≤ l) :
    M.evtLen A s t i j l =
      ∑ a ∈ Finset.range l,
        M.probMass
          (({[s]} * (letterLang (M.reachingStates A)) ^ (l - 1) * {[t]}) ⊓
            (allLetters ^ a * {[i, j]} * allLetters ^ (l - a - 1))) := by
  classical
  set U := M.reachingStates A
  set L : Language S := {[s]} * (letterLang U) ^ (l - 1) * {[t]}
  have hL_len : ∀ w ∈ L, w.length = l + 1 := by
    intro w hw
    obtain ⟨mid, hml, _, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw
    simp [hml]; omega
  have hL_fin : ({w : List S | w ∈ L}).Finite := by
    let f : (Fin (l - 1) → S) → List S := fun g ↦ [s] ++ List.ofFn g ++ [t]
    refine (Set.finite_range f).subset fun w hw ↦ ?_
    obtain ⟨mid, hml, _, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw
    refine ⟨fun k ↦ mid[k.1]'(hml.symm ▸ k.2), ?_⟩
    have hof : List.ofFn (fun k : Fin (l - 1) ↦ mid[k.1]'(hml.symm ▸ k.2)) = mid :=
      List.ext_getElem (by simp [hml]) fun n _ _ ↦ by simp
    simp [f, hof]
  let _ : Fintype {w : List S // w ∈ L} := hL_fin.fintype
  rw [MarkovChain.evtLen, tsum_fintype]
  have hocc : ∀ y : {w : List S // w ∈ L},
      M.prob y.1 * (factorOcc y.1 [i, j] : ℝ) =
        ∑ a ∈ Finset.range l, if [i, j] <+: y.1.drop a then M.prob y.1 else 0 := by
    intro y
    rw [factorOcc_pair_eq_card_range, hL_len y.1 y.2, Nat.add_sub_cancel,
      Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hocc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hal : a < l := Finset.mem_range.mp ha
  set La : Language S := L ⊓ (allLetters ^ a * {[i, j]} * allLetters ^ (l - a - 1))
  have hLa_pf : InformationTheory.IsPrefixFree La :=
    isPrefixFree_of_length_eq (l + 1) fun w hw ↦ hL_len w hw.1
  rw [M.probMass_eq_tsum_of_isPrefixFree hLa_pf]
  have hLa_fin : ({w : List S | w ∈ La}).Finite := hL_fin.subset fun _ hw ↦ hw.1
  let _ : Fintype {w : List S // w ∈ La} := hLa_fin.fintype
  rw [tsum_fintype, ← Finset.sum_filter]
  let e : {y : {w : List S // w ∈ L} // [i, j] <+: y.1.drop a} ≃ {w : List S // w ∈ La} :=
    Equiv.ofBijective
      (fun y ↦ ⟨y.1.1, y.1.2, (mem_allLetters_pair_iff hal (hL_len y.1.1 y.1.2) i j).mpr y.2⟩)
      (by
        constructor
        · rintro ⟨⟨w₁, _⟩, _⟩ ⟨⟨w₂, _⟩, _⟩ h
          cases h
          rfl
        · rintro ⟨w, hwL, hwa⟩
          exact ⟨⟨⟨w, hwL⟩, (mem_allLetters_pair_iff hal (hL_len w hwL) i j).mp hwa⟩, rfl⟩)
  rw [Finset.sum_subtype
      (Finset.univ.filter (fun y : {w : List S // w ∈ L} ↦ [i, j] <+: y.1.drop a))
      (p := fun y : {w : List S // w ∈ L} ↦ [i, j] <+: y.1.drop a) (fun _ ↦ by simp)]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Step-peeling identity (`main.tex:928`) for `t ∈ O`, `k ≥ 0`, `a ≤ k`. -/
private theorem probMass_peel_target (M : MarkovChain S) (A : Set S)
    {s t i j : S} (ht : t ∈ M.outputStates A) (k a : ℕ) :
    M.probMass
        (({[s]} * (letterLang (M.reachingStates A)) ^ (k + 1) * {[t]}) ⊓
          (allLetters ^ a * {[i, j]} * allLetters ^ (k - a + 1))) =
      ∑ r ∈ M.oneStepReachingFinset A,
        M.probMass
            (({[s]} * (letterLang (M.reachingStates A)) ^ k * {[r]}) ⊓
              (allLetters ^ a * {[i, j]} * allLetters ^ (k - a))) * M.prob [r, t] := by
  classical
  set U := M.reachingStates A
  set L : Language S :=
    ({[s]} * (letterLang U) ^ (k + 1) * {[t]}) ⊓
      (allLetters ^ a * {[i, j]} * allLetters ^ (k - a + 1))
  have hL_len : ∀ w ∈ L, w.length = k + 3 := by
    intro w hw
    obtain ⟨mid, hml, _, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw.1
    simp [hml]
  have hL_pf : InformationTheory.IsPrefixFree L := isPrefixFree_of_length_eq (k + 3) hL_len
  rw [M.probMass_eq_tsum_of_isPrefixFree hL_pf]
  let Lr : S → Language S := fun r ↦
    ({[s]} * (letterLang U) ^ k * {[r]}) ⊓
      (allLetters ^ a * {[i, j]} * allLetters ^ (k - a))
  have hLr_len : ∀ r w, w ∈ Lr r → w.length = k + 2 := by
    intro r w hw
    obtain ⟨mid, hml, _, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw.1
    simp [hml]
  have hLr_pf : ∀ r, InformationTheory.IsPrefixFree (Lr r) := fun r ↦
    isPrefixFree_of_length_eq (k + 2) (hLr_len r)
  have hLr_fin : ∀ r, ({w : List S | w ∈ Lr r}).Finite := fun r ↦ by
    let f : (Fin k → S) → List S := fun g ↦ [s] ++ List.ofFn g ++ [r]
    refine (Set.finite_range f).subset fun w hw ↦ ?_
    obtain ⟨mid, hml, _, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw.1
    refine ⟨fun m ↦ mid[m.1]'(hml.symm ▸ m.2), ?_⟩
    have hof : List.ofFn (fun m : Fin k ↦ mid[m.1]'(hml.symm ▸ m.2)) = mid :=
      List.ext_getElem (by simp [hml]) fun n _ _ ↦ by simp
    simp [f, hof]
  let e : (r : M.reachingFinset A) × {w : List S // w ∈ Lr r.1} ≃ {w : List S // w ∈ L} :=
    Equiv.ofBijective
      (fun p ↦ ⟨p.2.1 ++ [t], by
        rcases p with ⟨r, ⟨w, hw₁, hw₂⟩⟩
        constructor
        · obtain ⟨mid, hml, hmm, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw₁
          refine mem_singleton_mul_pow_mul_singleton.mpr ⟨mid ++ [r.1], by simp [hml],
            fun c hc ↦ ?_, by simp [List.append_assoc]⟩
          rcases List.mem_append.mp hc with h | h
          · exact hmm c h
          · rcases List.mem_singleton.mp h with rfl; exact (M.mem_reachingFinset A).mp r.2
        · obtain ⟨p, q, hplen, hqlen, rfl⟩ := mem_allLetters_mul_pair_mul_allLetters.mp hw₂
          exact mem_allLetters_mul_pair_mul_allLetters.mpr
            ⟨p, q ++ [t], hplen, by simp [hqlen], by simp [List.append_assoc]⟩⟩)
      (by
        constructor
        · rintro ⟨r₁, ⟨w₁, hw₁⟩⟩ ⟨r₂, ⟨w₂, hw₂⟩⟩ h
          simp only [Subtype.mk.injEq] at h
          have hw : w₁ = w₂ := List.append_cancel_right h
          subst hw
          obtain ⟨_, _, _, heq₁⟩ := mem_singleton_mul_pow_mul_singleton.mp hw₁.1
          obtain ⟨_, _, _, heq₂⟩ := mem_singleton_mul_pow_mul_singleton.mp hw₂.1
          have hr : [r₁.1] = [r₂.1] := List.append_inj_right' (heq₁.symm.trans heq₂) rfl
          have hr' : r₁ = r₂ := Subtype.ext (List.cons.inj hr).1
          subst hr'
          rfl
        · rintro ⟨w, hw₁, hw₂⟩
          obtain ⟨mid, hml, hmm, rfl⟩ := mem_singleton_mul_pow_mul_singleton.mp hw₁
          cases mid using List.reverseRecOn with
          | nil => simp at hml
          | append_singleton mid' r =>
            have hrU : r ∈ U := hmm r (by simp)
            have hw'₁ : [s] ++ mid' ++ [r] ∈ {[s]} * (letterLang U) ^ k * {[r]} :=
              mem_singleton_mul_pow_mul_singleton.mpr
                ⟨mid', by simp at hml; omega, fun c hc ↦ hmm c (by simp [hc]), rfl⟩
            have hw'₂ : [s] ++ mid' ++ [r] ∈
                (allLetters : Language S) ^ a * {[i, j]} * (allLetters : Language S) ^ (k - a) := by
              obtain ⟨p, q, hplen, hqlen, heq⟩ := mem_allLetters_mul_pair_mul_allLetters.mp hw₂
              cases q using List.reverseRecOn with
              | nil => simp at hqlen
              | append_singleton q' c =>
                have heq' : (p ++ [i, j] ++ q') ++ [c] = ([s] ++ mid' ++ [r]) ++ [t] := by
                  simpa [List.append_assoc] using heq.symm
                have hw_eq : p ++ [i, j] ++ q' = [s] ++ mid' ++ [r] :=
                  List.append_inj_left' heq' rfl
                exact mem_allLetters_mul_pair_mul_allLetters.mpr
                  ⟨p, q', hplen, by simp at hqlen; omega, hw_eq.symm⟩
            refine ⟨⟨⟨r, (M.mem_reachingFinset A).mpr hrU⟩,
              ⟨[s] ++ mid' ++ [r], hw'₁, hw'₂⟩⟩, ?_⟩
            apply Subtype.ext
            simp [List.append_assoc])
  have : ∀ r : M.reachingFinset A, Finite {w : List S // w ∈ Lr r.1} :=
    fun r ↦ (hLr_fin r.1).to_subtype
  have : Finite ((r : M.reachingFinset A) × {w : List S // w ∈ Lr r.1}) := inferInstance
  have hsig : Summable (fun p : (r : M.reachingFinset A) × {w : List S // w ∈ Lr r.1} ↦
      M.prob (e p).1) := Summable.of_finite
  rw [← e.tsum_eq, hsig.tsum_sigma' (fun _ ↦ Summable.of_finite), tsum_fintype]
  have hterm : ∀ r : M.reachingFinset A,
      (∑' w : {w : List S // w ∈ Lr r.1}, M.prob (e ⟨r, w⟩).1) =
        M.probMass (Lr r.1) * M.prob [r.1, t] := by
    intro r
    rw [M.probMass_eq_tsum_of_isPrefixFree (hLr_pf r.1), ← tsum_mul_right]
    refine tsum_congr fun ⟨w, hw₁, _⟩ ↦ ?_
    change M.prob (w ++ [t]) = M.prob w * M.prob [r.1, t]
    obtain ⟨mid, _, _, heq⟩ := mem_singleton_mul_pow_mul_singleton.mp hw₁
    rw [heq]
    simpa [List.append_assoc] using M.prob_append_singleton ([s] ++ mid) r.1 t
  simp_rw [hterm]
  rw [← Finset.sum_subtype (M.reachingFinset A) (fun _ ↦ Iff.rfl)
    (fun r ↦ M.probMass (Lr r) * M.prob [r, t])]
  symm
  refine Finset.sum_subset (fun r hr ↦ (M.mem_reachingFinset A).mpr
    (M.oneStepReachingStates_subset_reachingStates A ((M.mem_oneStepReachingFinset A).mp hr))) ?_
  intro r hrU hrU1
  have hrA : r ∈ A := M.reachingStates_subset A ((M.mem_reachingFinset A).mp hrU)
  have h0 : M.prob [r, t] = 0 := by
    by_contra hne
    have hpos : 0 < M.prob [r, t] := lt_of_le_of_ne (M.prob_nonneg [r, t]) (Ne.symm hne)
    exact hrU1 ((M.mem_oneStepReachingFinset A).mpr
      ((M.mem_oneStepReachingStates_iff A).mpr ⟨hrA, t, ht, hpos⟩))
  rw [h0, mul_zero]

/-- **Lemma 4 (Part 2, Case 1)**: for `s ∈ U`, `t ∈ O`, and
`i, j ∈ U`, `evt_{ij} = ∑_{r ∈ U₁} ∑'_{a} ∑'_{b} P(s U^{a+b} r ∩ S^a ij S^b) P(rt)`. -/
theorem MarkovChain.evt_eq_sum_probMass_of_mem_reaching
    (M : MarkovChain S) (A : Set S) {s t i j : S}
    (hs : s ∈ M.reachingStates A) (ht : t ∈ M.outputStates A)
    (hi : i ∈ M.reachingStates A) (hj : j ∈ M.reachingStates A) :
    M.evt A s t i j =
      ∑ r ∈ M.oneStepReachingFinset A,
        ∑' a : ℕ, ∑' b : ℕ,
          M.probMass
            (({[s]} * (letterLang (M.reachingStates A)) ^ (a + b) * {[r]}) ⊓
              (allLetters ^ a * {[i, j]} * allLetters ^ b)) * M.prob [r, t] := by
  classical
  set U := M.reachingStates A
  have hsA : s ∈ A := M.reachingStates_subset A hs
  have htA : t ∉ A := M.outputStates_subset_compl A ht
  have hjA : j ∈ A := M.reachingStates_subset A hj
  have hjt : j ≠ t := fun h ↦ htA (h ▸ hjA)
  let sU : M.reachingFinset A := ⟨s, (M.mem_reachingFinset A).mpr hs⟩
  let iU : M.reachingFinset A := ⟨i, (M.mem_reachingFinset A).mpr hi⟩
  let jU : M.reachingFinset A := ⟨j, (M.mem_reachingFinset A).mpr hj⟩
  rw [M.evt_eq_tsum_evtLen A hsA htA i j]
  have hevt1 : M.evtLen A s t i j 1 = 0 := by
    rw [M.evtLen_eq_sum_probMass A s t i j (by omega)]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, one_mul]
    rw [M.probMass_eq_zero_iff]
    intro w hw
    have hwL := prefixMin_le _ hw
    have h1 : w = [s, t] := by
      rcases Language.mem_mul.mp hwL.1 with ⟨u, hu, v, hv, rfl⟩
      have hu' : u = [s] := hu
      have hv' : v = [t] := hv
      subst hu' hv'
      rfl
    have h2 : w = [i, j] := hwL.2
    exact absurd (List.cons.inj (List.cons.inj (h1.symm.trans h2)).2).1.symm hjt
  have hterm : ∀ k : ℕ, M.evtLen A s t i j (k + 2) =
      ∑ r ∈ M.oneStepReachingFinset A, ∑ a ∈ Finset.range (k + 1),
        M.probMass
          (({[s]} * (letterLang U) ^ k * {[r]}) ⊓
            (allLetters ^ a * {[i, j]} * allLetters ^ (k - a))) * M.prob [r, t] := by
    intro k
    rw [M.evtLen_eq_sum_probMass A s t i j (by omega), Finset.sum_range_succ,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - (k + 1) - 1 = 0 by omega]
    have hlast : M.probMass
        (({[s]} * (letterLang U) ^ (k + 1) * {[t]}) ⊓
          (allLetters ^ (k + 1) * {[i, j]} * allLetters ^ 0)) = 0 := by
      rw [M.probMass_eq_zero_iff]
      intro w hw
      have hwL := prefixMin_le _ hw
      obtain ⟨mid, _, _, heq1⟩ := mem_singleton_mul_pow_mul_singleton.mp hwL.1
      obtain ⟨p, q, _, hqlen, heq2⟩ := mem_allLetters_mul_pair_mul_allLetters.mp hwL.2
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero hqlen
      subst hq0
      have hlast1 : w.getLast? = some t := by
        rw [heq1, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      have hlast2 : w.getLast? = some j := by
        rw [heq2, List.append_nil, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      exact absurd (Option.some.inj (hlast2.symm.trans hlast1)) hjt
    rw [hlast, add_zero]
    have hpeel : ∀ a ∈ Finset.range (k + 1),
        M.probMass (({[s]} * (letterLang U) ^ (k + 1) * {[t]}) ⊓
            (allLetters ^ a * {[i, j]} * allLetters ^ (k + 2 - a - 1))) =
          ∑ r ∈ M.oneStepReachingFinset A,
            M.probMass (({[s]} * (letterLang U) ^ k * {[r]}) ⊓
              (allLetters ^ a * {[i, j]} * allLetters ^ (k - a))) * M.prob [r, t] := by
      intro a ha
      have hal : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show k + 2 - a - 1 = k - a + 1 by omega]
      exact probMass_peel_target M A ht k a
    rw [Finset.sum_congr rfl hpeel, Finset.sum_comm]
  have hconv : ∀ (r : S) (hr : r ∈ M.oneStepReachingFinset A) (k : ℕ),
      (∑ a ∈ Finset.range (k + 1),
          M.probMass (({[s]} * (letterLang U) ^ k * {[r]}) ⊓
            (allLetters ^ a * {[i, j]} * allLetters ^ (k - a))) * M.prob [r, t]) =
        (∑ a ∈ Finset.range (k + 1),
          (M.subTransMatrix A ^ a) sU iU *
            (M.subTransMatrix A ^ (k - a)) jU (M.oneStepToReaching A ⟨r, hr⟩)) *
          (M.prob [i, j] * M.prob [r, t]) := by
    intro r hr k
    set rU := M.oneStepToReaching A ⟨r, hr⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hal : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hpm := M.probMass_inter_eq_pow_mul_singleTransMatrix_mul_pow A a (k - a) sU rU iU jU
    rw [Nat.add_sub_of_le hal, M.mul_singleTransMatrix_mul_apply A _ _ iU jU sU rU,
      M.oneStepToReaching_val] at hpm
    dsimp only [sU, iU, jU] at hpm
    rw [hpm]
    ring
  have hsum_r : ∀ r ∈ M.oneStepReachingFinset A,
      Summable (fun k : ℕ ↦ ∑ a ∈ Finset.range (k + 1),
        M.probMass (({[s]} * (letterLang U) ^ k * {[r]}) ⊓
          (allLetters ^ a * {[i, j]} * allLetters ^ (k - a))) * M.prob [r, t]) := by
    intro r hr
    set rU := M.oneStepToReaching A ⟨r, hr⟩
    simp_rw [hconv r hr]
    let f₁ : ℕ → ℝ := fun a ↦ (M.subTransMatrix A ^ a) sU iU
    let f₂ : ℕ → ℝ := fun b ↦ (M.subTransMatrix A ^ b) jU rU
    have hs1 : Summable f₁ := M.summable_pow_subTransMatrix_apply A sU iU
    have hs2 : Summable f₂ := M.summable_pow_subTransMatrix_apply A jU rU
    have hprod : Summable (fun p : ℕ × ℕ ↦ f₁ p.1 * f₂ p.2) :=
      hs1.mul_of_nonneg hs2 (fun _ ↦ M.pow_subTransMatrix_nonneg A _ _ _)
        (fun _ ↦ M.pow_subTransMatrix_nonneg A _ _ _)
    have hsum_range : Summable (fun k : ℕ ↦ ∑ a ∈ Finset.range (k + 1), f₁ a * f₂ (k - a)) :=
      summable_sum_mul_range_of_summable_mul hprod
    exact hsum_range.mul_right (M.prob [i, j] * M.prob [r, t])
  have hsum_shift : Summable (fun k : ℕ ↦ M.evtLen A s t i j (k + 2)) := by
    simp_rw [hterm]
    exact (hasSum_sum fun r hr ↦ (hsum_r r hr).hasSum).summable
  have hsum_len : Summable (fun l : ℕ ↦ M.evtLen A s t i j (l + 1)) :=
    (summable_nat_add_iff 1).mp hsum_shift
  rw [hsum_len.tsum_eq_zero_add, hevt1, zero_add]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum hsum_r]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  set rU := M.oneStepToReaching A ⟨r, hr⟩
  let f₁ : ℕ → ℝ := fun a ↦ (M.subTransMatrix A ^ a) sU iU
  let f₂ : ℕ → ℝ := fun b ↦ (M.subTransMatrix A ^ b) jU rU
  have hs1 : Summable f₁ := M.summable_pow_subTransMatrix_apply A sU iU
  have hs2 : Summable f₂ := M.summable_pow_subTransMatrix_apply A jU rU
  have hprod : Summable (fun p : ℕ × ℕ ↦ f₁ p.1 * f₂ p.2) :=
    hs1.mul_of_nonneg hs2 (fun _ ↦ M.pow_subTransMatrix_nonneg A _ _ _)
      (fun _ ↦ M.pow_subTransMatrix_nonneg A _ _ _)
  have hconv' :
      (∑' k : ℕ, ∑ a ∈ Finset.range (k + 1),
          M.probMass (({[s]} * (letterLang U) ^ k * {[r]}) ⊓
            (allLetters ^ a * {[i, j]} * allLetters ^ (k - a))) * M.prob [r, t]) =
        (∑' a : ℕ, f₁ a) * (∑' b : ℕ, f₂ b) * (M.prob [i, j] * M.prob [r, t]) := by
    simp_rw [hconv r hr, tsum_mul_right]
    congr 1
    exact (hs1.tsum_mul_tsum_eq_tsum_sum_range hs2 hprod).symm
  rw [hconv']
  have hrhs_term : ∀ a b : ℕ,
      M.probMass (({[s]} * (letterLang U) ^ (a + b) * {[r]}) ⊓
          (allLetters ^ a * {[i, j]} * allLetters ^ b)) * M.prob [r, t] =
        (M.subTransMatrix A ^ a) sU iU *
          ((M.subTransMatrix A ^ b) jU rU * (M.prob [i, j] * M.prob [r, t])) := by
    intro a b
    have hpm := M.probMass_inter_eq_pow_mul_singleTransMatrix_mul_pow A a b sU rU iU jU
    rw [M.mul_singleTransMatrix_mul_apply A _ _ iU jU sU rU, M.oneStepToReaching_val] at hpm
    dsimp only [sU, iU, jU] at hpm
    rw [hpm]
    ring
  simp_rw [hrhs_term, tsum_mul_left, tsum_mul_right]
  ring

/-- **Lemma 4 (Part 2, Case 2)**: for `s ∈ U`, `t ∈ O`,
`evt_{st} = P(st) + P(s U* st)`. -/
theorem MarkovChain.evt_eq_prob_add_probMass_of_eq_target (M : MarkovChain S) (A : Set S)
    {s t : S} (hs : s ∈ M.reachingStates A) (ht : t ∈ M.outputStates A) :
    M.evt A s t s t =
      M.prob [s, t] + M.probMass ({[s]} * (letterLang (M.reachingStates A))∗ * {[s, t]}) := by
  classical
  set U := M.reachingStates A
  have htA : t ∉ A := M.outputStates_subset_compl A ht
  have htU : t ∉ U := fun h ↦ htA (M.reachingStates_subset A h)
  have hL_pf := isPrefixFree_singleton_kstar_pair hs htU
  rw [MarkovChain.evt, M.probMass_eq_tsum_of_isPrefixFree hL_pf]
  let e : Option {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[s, t]}} →
      {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}} := fun x ↦
    match x with
    | none => ⟨[s, t], mem_singleton_mul_kstar_mul_singleton.mpr ⟨[], by simp, rfl⟩⟩
    | some ⟨w, hw⟩ => ⟨w, by
        rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, m, hm, rfl⟩, _, h2, rfl⟩
        have h1' : _ = [s] := h1
        have h2' : _ = [s, t] := h2
        subst h1' h2'
        refine mem_singleton_mul_kstar_mul_singleton.mpr ⟨m ++ [s], fun a ha ↦ ?_,
          by simp [List.append_assoc]⟩
        rcases List.mem_append.mp ha with h | h
        · exact mem_kstar_letterLang.mp hm a h
        · rcases List.mem_singleton.mp h with rfl; exact hs⟩
  have hopt := tsum_option_eq
    (f := fun x : Option {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[s, t]}} ↦
      match x with | none => M.prob [s, t] | some w => M.prob w.1)
    (M.summable_prob_of_isPrefixFree hL_pf)
  dsimp only at hopt
  rw [← hopt]
  refine tsum_eq_tsum_of_ne_zero_bij (fun x ↦ e x.1) ?_ ?_ ?_
  · rintro ⟨x₁, _⟩ ⟨x₂, _⟩ h
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some w₂ =>
        rcases w₂ with ⟨w₂, hw₂⟩
        simp only [e, Subtype.mk.injEq] at h
        rcases Language.mem_mul.mp hw₂ with ⟨_, ⟨_, h1, m, _, rfl⟩, _, h2, rfl⟩
        have h1' : _ = [s] := h1
        have h2' : _ = [s, t] := h2
        subst h1' h2'
        have hlen := congrArg List.length h
        simp at hlen
    | some w₁ =>
      cases x₂ with
      | none =>
        rcases w₁ with ⟨w₁, hw₁⟩
        simp only [e, Subtype.mk.injEq] at h
        rcases Language.mem_mul.mp hw₁ with ⟨_, ⟨_, h1, m, _, rfl⟩, _, h2, rfl⟩
        have h1' : _ = [s] := h1
        have h2' : _ = [s, t] := h2
        subst h1' h2'
        have hlen := congrArg List.length h
        simp at hlen
      | some w₂ =>
        simp only [e, Subtype.mk.injEq] at h
        exact Subtype.ext (congrArg some (Subtype.ext h))
  · rintro ⟨w, hw⟩ hne
    simp only [Function.mem_support, ne_eq] at hne
    obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
    have hocc := factorOcc_target_pair hs htU hu (i := s)
    cases u using List.reverseRecOn with
    | nil =>
      have hpne : M.prob [s, t] ≠ 0 := fun h0 ↦ hne (by simp [h0])
      exact ⟨⟨none, hpne⟩, by apply Subtype.ext; rfl⟩
    | append_singleton u' r =>
      have hlast : ([s] ++ (u' ++ [r])).getLast? = some r := by
        rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      rw [hlast] at hocc
      have hrs : r = s := by
        by_contra hne_rs
        have h0 : factorOcc ([s] ++ (u' ++ [r]) ++ [t]) [s, t] = 0 := by
          rw [hocc]; simp [hne_rs]
        exact hne (by rw [h0]; simp)
      subst r
      have hu' : u' ∈ (letterLang U)∗ :=
        mem_kstar_letterLang.mpr fun a ha ↦ hu a (by simp [ha])
      have hw_mem : [s] ++ (u' ++ [s]) ++ [t] ∈ ({[s]} : Language S) * (letterLang U)∗ * {[s, t]} :=
        Language.mem_mul.mpr ⟨[s] ++ u',
          Language.mem_mul.mpr ⟨[s], rfl, u', hu', rfl⟩, [s, t], rfl, by simp [List.append_assoc]⟩
      have hpne : M.prob ([s] ++ (u' ++ [s]) ++ [t]) ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
      exact ⟨⟨some ⟨_, hw_mem⟩, hpne⟩, rfl⟩
  · rintro ⟨x, _⟩
    cases x with
    | none =>
      have hocc : factorOcc [s, t] [s, t] = 1 := by
        have h := factorOcc_target_pair hs htU (u := []) (by simp) (i := s)
        simpa using h
      simp [e, hocc]
    | some w =>
      rcases w with ⟨w, hw⟩
      rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, u, hu, rfl⟩, _, h2, rfl⟩
      have h1' : _ = [s] := h1
      have h2' : _ = [s, t] := h2
      subst h1' h2'
      have hocc : factorOcc ([s] ++ u ++ [s, t]) [s, t] = 1 := by
        have hu' : ∀ a ∈ u ++ [s], a ∈ U := fun a ha ↦ by
          rcases List.mem_append.mp ha with h | h
          · exact mem_kstar_letterLang.mp hu a h
          · rcases List.mem_singleton.mp h with rfl; exact hs
        have h := factorOcc_target_pair hs htU hu' (i := s)
        have hlast : ([s] ++ (u ++ [s])).getLast? = some s := by
          rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        rw [hlast] at h
        simpa [List.append_assoc] using h
      change M.prob ([s] ++ u ++ [s, t]) * (factorOcc ([s] ++ u ++ [s, t]) [s, t] : ℝ) =
        M.prob ([s] ++ u ++ [s, t])
      rw [hocc, Nat.cast_one, mul_one]

/-- **Lemma 4 (Part 2, Case 3)**: for `s, i ∈ U`, `i ≠ s`,
`t ∈ O`, `evt_{it} = ∑_{y ∈ s U* i} P(y) P(it)`. -/
theorem MarkovChain.evt_eq_tsum_of_ne_target (M : MarkovChain S) (A : Set S)
    {s t i : S} (hs : s ∈ M.reachingStates A) (ht : t ∈ M.outputStates A)
    (hi : i ∈ M.reachingStates A) (his : i ≠ s) :
    M.evt A s t i t =
      ∑' y : {w : List S // w ∈ ({[s]} : Language S) *
        (letterLang (M.reachingStates A))∗ * {[i]}}, M.prob y.1 * M.prob [i, t] := by
  classical
  set U := M.reachingStates A
  have htA : t ∉ A := M.outputStates_subset_compl A ht
  have htU : t ∉ U := fun h ↦ htA (M.reachingStates_subset A h)
  rw [MarkovChain.evt]
  let f : {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[i]}} →
      {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[t]}} := fun y ↦
    ⟨y.1 ++ [t], by
      obtain ⟨u, hu, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp y.2
      refine mem_singleton_mul_kstar_mul_singleton.mpr ⟨u ++ [i], fun a ha ↦ ?_,
        by simp [heq, List.append_assoc]⟩
      rcases List.mem_append.mp ha with h | h
      · exact hu a h
      · rcases List.mem_singleton.mp h with rfl; exact hi⟩
  refine tsum_eq_tsum_of_ne_zero_bij (fun y ↦ f y.1) ?_ ?_ ?_
  · rintro ⟨y₁, _⟩ ⟨y₂, _⟩ h
    simp only [f, Subtype.mk.injEq] at h
    exact Subtype.ext (Subtype.ext (List.append_cancel_right h))
  · rintro ⟨w, hw⟩ hne
    simp only [Function.mem_support, ne_eq] at hne
    obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hw
    have hocc := factorOcc_target_pair hs htU hu (i := i)
    cases u using List.reverseRecOn with
    | nil =>
      have h0 : factorOcc ([s] ++ [] ++ [t]) [i, t] = 0 := by
        rw [hocc]; simp [his.symm]
      exact absurd (by rw [h0]; simp) hne
    | append_singleton u' r =>
      have hlast : ([s] ++ (u' ++ [r])).getLast? = some r := by
        rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      rw [hlast] at hocc
      have hri : r = i := by
        by_contra hne_ri
        have h0 : factorOcc ([s] ++ (u' ++ [r]) ++ [t]) [i, t] = 0 := by
          rw [hocc]; simp [hne_ri]
        exact hne (by rw [h0]; simp)
      subst hri
      have hy_mem : [s] ++ u' ++ [r] ∈ ({[s]} : Language S) * (letterLang U)∗ * {[r]} :=
        mem_singleton_mul_kstar_mul_singleton.mpr ⟨u', fun a ha ↦ hu a (by simp [ha]), rfl⟩
      have hmul :
          M.prob (([s] ++ u' ++ [r]) ++ [t]) = M.prob ([s] ++ u' ++ [r]) * M.prob [r, t] := by
        simpa [List.append_assoc] using M.prob_append_singleton ([s] ++ u') r t
      have hpne : M.prob ([s] ++ u' ++ [r]) * M.prob [r, t] ≠ 0 := by
        intro h0
        have hw0 : M.prob ([s] ++ (u' ++ [r]) ++ [t]) = 0 := by
          have : [s] ++ (u' ++ [r]) ++ [t] = ([s] ++ u' ++ [r]) ++ [t] := by
            simp [List.append_assoc]
          rw [this, hmul, h0]
        exact hne (by rw [hw0, zero_mul])
      refine ⟨⟨⟨[s] ++ u' ++ [r], hy_mem⟩, hpne⟩, ?_⟩
      apply Subtype.ext
      simp [f, List.append_assoc]
  · rintro ⟨⟨y, hy⟩, _⟩
    obtain ⟨u, hu, rfl⟩ := mem_singleton_mul_kstar_mul_singleton.mp hy
    have hmul : M.prob (([s] ++ u ++ [i]) ++ [t]) = M.prob ([s] ++ u ++ [i]) * M.prob [i, t] := by
      simpa [List.append_assoc] using M.prob_append_singleton ([s] ++ u) i t
    have hocc : factorOcc (([s] ++ u ++ [i]) ++ [t]) [i, t] = 1 := by
      have hu' : ∀ a ∈ u ++ [i], a ∈ U := fun a ha ↦ by
        rcases List.mem_append.mp ha with h | h
        · exact hu a h
        · rcases List.mem_singleton.mp h with rfl; exact hi
      have h := factorOcc_target_pair hs htU hu' (i := i)
      have hlast : ([s] ++ (u ++ [i])).getLast? = some i := by
        rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      rw [hlast] at h
      simpa [List.append_assoc] using h
    change M.prob (([s] ++ u ++ [i]) ++ [t]) *
        (factorOcc (([s] ++ u ++ [i]) ++ [t]) [i, t] : ℝ) =
      M.prob ([s] ++ u ++ [i]) * M.prob [i, t]
    rw [hmul, hocc, Nat.cast_one, mul_one]

/-- **Lemma 4 (Part 2, combined)**: piecewise formula for `evt_{ij}` across all `i ∈ U`,
`j ∈ U ∪ {t}`. -/
theorem MarkovChain.evt_eq_cases (M : MarkovChain S) (A : Set S)
    {s t i j : S} (hs : s ∈ M.reachingStates A) (ht : t ∈ M.outputStates A)
    (hi : i ∈ M.reachingStates A) (hj : j ∈ insert t (M.reachingStates A)) :
    M.evt A s t i j =
      by classical exact (
        if j ∈ M.reachingStates A then
          ∑ r ∈ M.oneStepReachingFinset A,
            ∑' a : ℕ, ∑' b : ℕ,
              M.probMass (({[s]} * (letterLang (M.reachingStates A)) ^ (a + b) * {[r]}) ⊓
                (allLetters ^ a * {[i, j]} * allLetters ^ b)) * M.prob [r, t]
        else if i = s then
          M.prob [s, t] + M.probMass ({[s]} * (letterLang (M.reachingStates A))∗ * {[s, t]})
        else
          ∑' y : {w : List S // w ∈ ({[s]} : Language S) *
            (letterLang (M.reachingStates A))∗ * {[i]}}, M.prob y.1 * M.prob [i, t]) := by
  classical
  split_ifs with hjU his
  · exact M.evt_eq_sum_probMass_of_mem_reaching A hs ht hi hjU
  · have hjt : j = t := (Set.mem_insert_iff.mp hj).resolve_right hjU
    subst his hjt
    exact M.evt_eq_prob_add_probMass_of_eq_target A hs ht
  · have hjt : j = t := (Set.mem_insert_iff.mp hj).resolve_right hjU
    subst hjt
    exact M.evt_eq_tsum_of_ne_target A hs ht hi his

end ExpectedVisits

section MainNumericalTheorem

variable {S : Type*} [Fintype S]

/-- **Theorem 5**: linear-algebra
formula computing `P'(st) R'(st)` via `Q = (1 - T)⁻¹` and `T_{ij}`. -/
theorem MRM.prob_mul_reward_pathAbstr_eq_matrix_formula [DecidableEq S] (ℳ : MRM S) (A : Set S)
    {s t : S} (hs : s ∈ ℳ.toMarkovChain.inputStates A ∩ ℳ.toMarkovChain.reachingStates A)
    (ht : t ∈ ℳ.toMarkovChain.outputStates A)
    (hpos : 0 < (ℳ.pathAbstr A).prob [s, t]) :
    let M := ℳ.toMarkovChain
    let Q := M.fundamentalMatrix A
    let sU : M.reachingFinset A := ⟨s, (M.mem_reachingFinset A).mpr hs.2⟩
    (ℳ.pathAbstr A).prob [s, t] * (ℳ.pathAbstr A).reward [s, t] =
      (∑ r : M.oneStepReachingFinset A,
        ∑ i : M.reachingFinset A,
          ∑ j : M.reachingFinset A,
            (Q * M.singleTransMatrix A i j * Q) sU (M.oneStepToReaching A r) *
              M.prob [r.1, t] * ℳ.reward [i.1, j.1]) +
      Q sU sU * M.prob [s, t] * ℳ.reward [s, t] +
      ∑ i ∈ (Finset.univ : Finset (M.reachingFinset A)).erase sU,
        (Q - 1) sU i * M.prob [i.1, t] * ℳ.reward [i.1, t] := by
  dsimp only
  set M := ℳ.toMarkovChain
  set U := M.reachingStates A
  set Q := M.fundamentalMatrix A
  set sU : M.reachingFinset A := ⟨s, (M.mem_reachingFinset A).mpr hs.2⟩
  have htA : t ∉ A := M.outputStates_subset_compl A ht
  have htU : t ∉ M.reachingFinset A := fun h ↦
    htA (M.reachingStates_subset A ((M.mem_reachingFinset A).mp h))
  rw [ℳ.prob_mul_reward_pathAbstr_eq_sum_evt A hs ht hpos]
  have hsplit_j :
      (∑ i ∈ M.reachingFinset A, ∑ j ∈ insert t (M.reachingFinset A),
          M.evt A s t i j * ℳ.reward [i, j]) =
        (∑ i ∈ M.reachingFinset A, ∑ j ∈ M.reachingFinset A, M.evt A s t i j * ℳ.reward [i, j]) +
          ∑ i ∈ M.reachingFinset A, M.evt A s t i t * ℳ.reward [i, t] := by
    simp_rw [Finset.sum_insert htU, Finset.sum_add_distrib]
    rw [add_comm]
  rw [hsplit_j]
  have hpart1 :
      (∑ i ∈ M.reachingFinset A, ∑ j ∈ M.reachingFinset A, M.evt A s t i j * ℳ.reward [i, j]) =
        ∑ r : M.oneStepReachingFinset A,
          ∑ i : M.reachingFinset A,
            ∑ j : M.reachingFinset A,
              (Q * M.singleTransMatrix A i j * Q) sU (M.oneStepToReaching A r) *
                M.prob [r.1, t] * ℳ.reward [i.1, j.1] := by
    have hsub1 :
        (∑ i ∈ M.reachingFinset A, ∑ j ∈ M.reachingFinset A, M.evt A s t i j * ℳ.reward [i, j]) =
          ∑ i : M.reachingFinset A, ∑ j : M.reachingFinset A,
            M.evt A s t i.1 j.1 * ℳ.reward [i.1, j.1] :=
      (Finset.sum_subtype (M.reachingFinset A) (fun _ ↦ Iff.rfl)
        (fun i ↦ ∑ j ∈ M.reachingFinset A, M.evt A s t i j * ℳ.reward [i, j])).trans
        (Finset.sum_congr rfl fun i _ ↦
          Finset.sum_subtype (M.reachingFinset A) (fun _ ↦ Iff.rfl)
            (fun j ↦ M.evt A s t i.1 j * ℳ.reward [i.1, j]))
    rw [hsub1]
    have hij : ∀ i j : M.reachingFinset A,
        M.evt A s t i.1 j.1 * ℳ.reward [i.1, j.1] =
          ∑ r : M.oneStepReachingFinset A,
            (Q * M.singleTransMatrix A i j * Q) sU (M.oneStepToReaching A r) *
              M.prob [r.1, t] * ℳ.reward [i.1, j.1] := by
      intro i j
      rw [M.evt_eq_sum_probMass_of_mem_reaching A hs.2 ht
        ((M.mem_reachingFinset A).mp i.2) ((M.mem_reachingFinset A).mp j.2),
        Finset.sum_subtype (M.oneStepReachingFinset A) (fun _ ↦ Iff.rfl),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      simp_rw [tsum_mul_right]
      rw [M.fundamentalMatrix_mul_singleTransMatrix_mul_fundamentalMatrix_apply A sU
        (M.oneStepToReaching A r) i j, M.oneStepToReaching_val]
    simp_rw [hij]
    calc ∑ i : M.reachingFinset A, ∑ j : M.reachingFinset A, ∑ r : M.oneStepReachingFinset A,
            (Q * M.singleTransMatrix A i j * Q) sU (M.oneStepToReaching A r) *
              M.prob [r.1, t] * ℳ.reward [i.1, j.1]
        = ∑ i : M.reachingFinset A, ∑ r : M.oneStepReachingFinset A, ∑ j : M.reachingFinset A,
            (Q * M.singleTransMatrix A i j * Q) sU (M.oneStepToReaching A r) *
              M.prob [r.1, t] * ℳ.reward [i.1, j.1] :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : M.oneStepReachingFinset A, ∑ i : M.reachingFinset A, ∑ j : M.reachingFinset A,
            (Q * M.singleTransMatrix A i j * Q) sU (M.oneStepToReaching A r) *
              M.prob [r.1, t] * ℳ.reward [i.1, j.1] := Finset.sum_comm
  have hpart23 :
      (∑ i ∈ M.reachingFinset A, M.evt A s t i t * ℳ.reward [i, t]) =
        Q sU sU * M.prob [s, t] * ℳ.reward [s, t] +
          ∑ i ∈ (Finset.univ : Finset (M.reachingFinset A)).erase sU,
            (Q - 1) sU i * M.prob [i.1, t] * ℳ.reward [i.1, t] := by
    rw [Finset.sum_subtype (M.reachingFinset A) (fun _ ↦ Iff.rfl)
      (fun i ↦ M.evt A s t i t * ℳ.reward [i, t])]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sU)]
    congr 1
    · congr 1
      dsimp only [Q]
      rw [M.evt_eq_prob_add_probMass_of_eq_target A hs.2 ht,
        M.fundamentalMatrix_diag_apply A sU, add_mul, one_mul]
      congr 1
      have htU' : t ∉ U := fun h ↦ htA (M.reachingStates_subset A h)
      have hL_pf := isPrefixFree_singleton_kstar_pair hs.2 htU'
      rw [M.probMass_eq_tsum_of_isPrefixFree hL_pf, ← tsum_mul_right]
      let e : {y : List S // y ∈ ({[s]} : Language S) * (letterLang U)∗ * {[s]}} ≃
          {w : List S // w ∈ ({[s]} : Language S) * (letterLang U)∗ * {[s, t]}} :=
        Equiv.ofBijective
          (fun y ↦ ⟨y.1 ++ [t], by
            obtain ⟨u, hu, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp y.2
            exact Language.mem_mul.mpr ⟨[s] ++ u,
              Language.mem_mul.mpr ⟨[s], rfl, u, mem_kstar_letterLang.mpr hu, rfl⟩,
              [s, t], rfl, by simp [heq, List.append_assoc]⟩⟩)
          (by
            constructor
            · rintro ⟨y₁, _⟩ ⟨y₂, _⟩ h
              simp only [Subtype.mk.injEq] at h
              exact Subtype.ext (List.append_cancel_right h)
            · rintro ⟨w, hw⟩
              rcases Language.mem_mul.mp hw with ⟨_, ⟨_, h1, u, hu, rfl⟩, _, h2, rfl⟩
              have h1' : _ = [s] := h1
              have h2' : _ = [s, t] := h2
              subst h1' h2'
              refine ⟨⟨[s] ++ u ++ [s],
                mem_singleton_mul_kstar_mul_singleton.mpr
                  ⟨u, mem_kstar_letterLang.mp hu, rfl⟩⟩, ?_⟩
              apply Subtype.ext
              simp [List.append_assoc])
      rw [← e.tsum_eq]
      refine tsum_congr fun ⟨y, hy⟩ ↦ ?_
      change M.prob (y ++ [t]) = M.prob y * M.prob [s, t]
      obtain ⟨u, _, heq⟩ := mem_singleton_mul_kstar_mul_singleton.mp hy
      rw [heq]
      simpa [List.append_assoc] using M.prob_append_singleton ([s] ++ u) s t
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : i.1 ≠ s := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
      dsimp only [Q]
      rw [M.evt_eq_tsum_of_ne_target A hs.2 ht ((M.mem_reachingFinset A).mp i.2) his,
        tsum_mul_right, M.fundamentalMatrix_sub_one_apply A sU i]
  rw [hpart1, hpart23, add_assoc]

/-- Filtered version of **Theorem 5**,
matching the `R(ij) ≠ 0` and `R(it) ≠ 0` summation filters written in the paper. -/
theorem MRM.prob_mul_reward_pathAbstr_eq_matrix_formula_filtered [DecidableEq S]
    (ℳ : MRM S) (A : Set S) {s t : S}
    (hs : s ∈ ℳ.toMarkovChain.inputStates A ∩ ℳ.toMarkovChain.reachingStates A)
    (ht : t ∈ ℳ.toMarkovChain.outputStates A)
    (hpos : 0 < (ℳ.pathAbstr A).prob [s, t])
    [DecidablePred (fun p : ℳ.toMarkovChain.reachingFinset A × ℳ.toMarkovChain.reachingFinset A ↦
      ℳ.reward [p.1.1, p.2.1] ≠ 0)]
    [DecidablePred (fun i : ℳ.toMarkovChain.reachingFinset A ↦ ℳ.reward [i.1, t] ≠ 0)] :
    let M := ℳ.toMarkovChain
    let Q := M.fundamentalMatrix A
    let sU : M.reachingFinset A := ⟨s, (M.mem_reachingFinset A).mpr hs.2⟩
    (ℳ.pathAbstr A).prob [s, t] * (ℳ.pathAbstr A).reward [s, t] =
      (∑ r : M.oneStepReachingFinset A,
        ∑ p ∈ (Finset.univ : Finset (M.reachingFinset A × M.reachingFinset A)).filter
            (fun p ↦ ℳ.reward [p.1.1, p.2.1] ≠ 0),
          (Q * M.singleTransMatrix A p.1 p.2 * Q) sU (M.oneStepToReaching A r) *
            M.prob [r.1, t] * ℳ.reward [p.1.1, p.2.1]) +
      Q sU sU * M.prob [s, t] * ℳ.reward [s, t] +
      ∑ i ∈ ((Finset.univ : Finset (M.reachingFinset A)).erase sU).filter
          (fun i ↦ ℳ.reward [i.1, t] ≠ 0),
        (Q - 1) sU i * M.prob [i.1, t] * ℳ.reward [i.1, t] := by
  dsimp only
  rw [ℳ.prob_mul_reward_pathAbstr_eq_matrix_formula A hs ht hpos]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_filter_of_ne fun p _ hne ↦ ?_
    intro h0
    exact hne (by simp [h0])
  · symm
    refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
    intro h0
    exact hne (by simp [h0])

end MainNumericalTheorem

end Papers.arxiv_2608_25139
