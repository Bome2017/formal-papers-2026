module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roderich Wallrath, "Transformer-Based Flow Shop
Scheduling Using MILP-Generated Training Data", arXiv:2608.29690 (v1),
https://arxiv.org/abs/2608.29690v1. Original paper copyright (c) 2026 Roderich Wallrath, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_29690.DecisionSpaceComplexity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Prefix Space Lower Bounds, Evaluation Budgets, and Amortized Runtime Analysis

Formalization of the constrained-decoding prefix space, constructive first-machine prefix lower
bounds, candidate-evaluation budgets, and amortized wall-clock break-even analyses from
Sections 3.2, 4.1, 4.2, 4.3, and 5 of Roderich Wallrath, *Transformer-Based Flow Shop Scheduling
Using MILP-Generated Training Data* (`arXiv:2608.29690v1`).

## Main declarations

All declarations reside in the `Papers.arxiv_2608_29690` namespace:

- **Prefix space and first-machine lower bounds**: `IsValidPoolPrefix`, `IsJobCappedPoolPrefix`,
  `validPoolPrefixes`, `cappedPoolPrefixes`, `cappedPoolPrefixes_eq_validPoolPrefixes_of_le`,
  `prefixLowerBound`, `nodup_job_machine_of_isValidPoolPrefix`, `firstMachinePrefixList`,
  `firstMachinePrefixList_mem_validPoolPrefixes`, `firstMachinePrefixList_injective`,
  `firstMachinePrefixEmbedding`, `firstMachineCappedPrefixEmbedding`,
  `factorial_sub_dvd_factorial`, `prefixLowerBound_le_card_validPoolPrefixes`,
  `prefixLowerBound_le_card_cappedPoolPrefixes`, `prefixLowerBound_study_example`,
  `prefixLowerBound_study_example_bounds`.
- **Evaluation budgets and amortized runtime analysis**: `gaCandidateEvaluations`,
  `gaCandidateEvaluations_study`, `cumulativeRuntime`, `breakEvenInstances`,
  `cumulativeRuntime_le_iff_breakEven`, `cumulativeRuntime_lt_iff_breakEven`,
  `cumulativeRuntime_le_iff_ceil_le`, `cumulativeRuntime_gt_of_no_saving`,
  `studyOfflineSecondsUnrounded`, `studyOfflineSecondsRoundedDays`,
  `study_label_generation_days_bounds`, `breakEven_unrounded_milp_bounds`,
  `breakEven_unrounded_ig_bounds`, `breakEven_roundedDays_milp_bounds`,
  `breakEven_roundedDays_ig_bounds`, `study_milp_amortization_regimes`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.29690v1`):
- Section 3.2: constrained-decoding prefix validity.
- Section 4.1: candidate-evaluation budget $B = 1600$ and GA count.
- Section 4.2 (*Problem complexity*): prefix space lower bound $S_{\mathrm{prefix}} \ge
  \frac{N_{\mathrm{pool}}!}{(N_{\mathrm{pool}} - t_p)!} |W|^{t_p}$ and benchmark evaluation
  $20! / 14! \cdot 3^6 \approx 2.03 \times 10^{10}$.
- Section 4.3 (`\label{sec:results}`, *Amortized runtime analysis*) and Section 5 (*Conclusion*):
  cumulative wall-clock amortization and break-even instance counts against MILP and IG.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29690

/-! ### 1. Constrained-decoding prefix space and first-machine lower-bound injections -/

section PrefixSpace

/-- Constrained-decoding validity predicate for an operation-token prefix `xs` over `Fin N_pool`,
`Fin M`, and `Fin W`: at each position `i`, the machine index equals the number of earlier
occurrences of `(xs[i.val]).1` in `xs.take i.val` and the worker belongs to `elig (xs[i.val]).1`. -/
def IsValidPoolPrefix {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (xs : List (OpToken N_pool M W)) : Prop :=
  ∀ i : Fin xs.length,
    (xs[i.val]).2.1.val = ((xs.take i.val).map Prod.fst).count (xs[i.val]).1 ∧
      (xs[i.val]).2.2 ∈ elig (xs[i.val]).1

lemma isValidPoolPrefix_def {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (xs : List (OpToken N_pool M W)) :
    IsValidPoolPrefix elig xs ↔
      ∀ i : Fin xs.length,
        (xs[i.val]).2.1.val = ((xs.take i.val).map Prod.fst).count (xs[i.val]).1 ∧
          (xs[i.val]).2.2 ∈ elig (xs[i.val]).1 := Iff.rfl

@[simp, grind =]
lemma isValidPoolPrefix_iff {N_pool M W : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {xs : List (OpToken N_pool M W)} :
    IsValidPoolPrefix elig xs ↔
      ∀ i : Fin xs.length,
        (xs[i.val]).2.1.val = ((xs.take i.val).map Prod.fst).count (xs[i.val]).1 ∧
          (xs[i.val]).2.2 ∈ elig (xs[i.val]).1 := Iff.rfl

/-- Decidability of `IsValidPoolPrefix`. -/
instance instDecidableIsValidPoolPrefix {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (xs : List (OpToken N_pool M W)) : Decidable (IsValidPoolPrefix elig xs) := by
  unfold IsValidPoolPrefix; infer_instance

/-- Constrained-decoding prefix validity with at most `N` distinct opened jobs. -/
def IsJobCappedPoolPrefix {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N : ℕ) (xs : List (OpToken N_pool M W)) : Prop :=
  IsValidPoolPrefix elig xs ∧ (xs.map Prod.fst).toFinset.card ≤ N

lemma isJobCappedPoolPrefix_def {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N : ℕ) (xs : List (OpToken N_pool M W)) :
    IsJobCappedPoolPrefix elig N xs ↔
      IsValidPoolPrefix elig xs ∧ (xs.map Prod.fst).toFinset.card ≤ N := Iff.rfl

@[simp, grind =]
lemma isJobCappedPoolPrefix_iff {N_pool M W N : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {xs : List (OpToken N_pool M W)} :
    IsJobCappedPoolPrefix elig N xs ↔
      IsValidPoolPrefix elig xs ∧ (xs.map Prod.fst).toFinset.card ≤ N := Iff.rfl

/-- Decidability of `IsJobCappedPoolPrefix`. -/
instance instDecidableIsJobCappedPoolPrefix {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N : ℕ) (xs : List (OpToken N_pool M W)) : Decidable (IsJobCappedPoolPrefix elig N xs) := by
  unfold IsJobCappedPoolPrefix; infer_instance

private lemma machine_ne_of_lt_of_isValidPoolPrefix {N_pool M W : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    (hxs : IsValidPoolPrefix elig xs) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < xs.length) (hk₂ : k₂ < xs.length) (hlt : k₁ < k₂)
    (hj : (xs[k₁]).1 = (xs[k₂]).1) :
    (xs[k₁]).2.1 ≠ (xs[k₂]).2.1 := by
  intro hk
  have h₁ := (hxs ⟨k₁, hk₁⟩).1
  have h₂ := (hxs ⟨k₂, hk₂⟩).1
  have hsplit : xs.take k₂ = xs.take (k₁ + 1) ++
      (xs.drop (k₁ + 1)).take (k₂ - (k₁ + 1)) := by
    rw [← List.take_add]; congr 1; omega
  have hsucc : xs.take (k₁ + 1) = xs.take k₁ ++ [xs[k₁]] :=
    List.take_succ_eq_append_getElem hk₁
  have hcnt :
      ((xs.take k₁).map Prod.fst).count (xs[k₁]).1 + 1 ≤
        ((xs.take k₂).map Prod.fst).count (xs[k₁]).1 := by
    rw [hsplit, hsucc, List.map_append, List.map_append, List.count_append, List.count_append]
    simp
  have hkval : (xs[k₁]).2.1.val = (xs[k₂]).2.1.val := congr_arg Fin.val hk
  dsimp at h₁ h₂
  rw [h₁, h₂, ← hj] at hkval
  omega

/-- Every valid pool prefix assigns distinct `(job, machine)` pairs to distinct positions. -/
theorem nodup_job_machine_of_isValidPoolPrefix {N_pool M W : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    (hxs : IsValidPoolPrefix elig xs) :
    (xs.map (fun tok ↦ (tok.1, tok.2.1))).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i₁ i₂ heq
  simp only [List.get_eq_getElem, List.getElem_map] at heq
  obtain ⟨hj, hk⟩ := Prod.mk.inj heq
  have hi₁ : i₁.val < xs.length := by simpa using i₁.isLt
  have hi₂ : i₂.val < xs.length := by simpa using i₂.isLt
  rcases lt_trichotomy i₁.val i₂.val with hlt | hval | hgt
  · exact False.elim (machine_ne_of_lt_of_isValidPoolPrefix hxs hi₁ hi₂ hlt hj hk)
  · exact Fin.ext hval
  · exact False.elim (machine_ne_of_lt_of_isValidPoolPrefix hxs hi₂ hi₁ hgt hj.symm hk.symm)

/-- Finite set of all valid constrained-decoding prefixes of length `t_p` over `Fin N_pool`,
`Fin M`, and worker-eligibility profile `elig`. -/
def validPoolPrefixes (N_pool M : ℕ) {W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (t_p : ℕ) : Finset (List (OpToken N_pool M W)) :=
  ((Finset.univ : Finset (Fin t_p → OpToken N_pool M W)).map
    ⟨List.ofFn, List.ofFn_injective⟩).filter (IsValidPoolPrefix elig)

lemma validPoolPrefixes_def (N_pool M : ℕ) {W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (t_p : ℕ) :
    validPoolPrefixes N_pool M elig t_p =
      ((Finset.univ : Finset (Fin t_p → OpToken N_pool M W)).map
        ⟨List.ofFn, List.ofFn_injective⟩).filter (IsValidPoolPrefix elig) := rfl

@[simp, grind =]
lemma mem_validPoolPrefixes {N_pool M W t_p : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {xs : List (OpToken N_pool M W)} :
    xs ∈ validPoolPrefixes N_pool M elig t_p ↔
      xs.length = t_p ∧ IsValidPoolPrefix elig xs := by
  rw [validPoolPrefixes, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hvalid⟩
    exact ⟨List.length_ofFn, hvalid⟩
  · rintro ⟨hlen, hvalid⟩
    refine ⟨⟨fun i ↦ xs[i.val]'(by omega), Finset.mem_univ _, ?_⟩, hvalid⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro n hn₁ hn₂; simp

/-- Finite set of all valid length-`t_p` prefixes containing at most `N` distinct jobs. -/
def cappedPoolPrefixes (N_pool M : ℕ) {W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N t_p : ℕ) : Finset (List (OpToken N_pool M W)) :=
  (validPoolPrefixes N_pool M elig t_p).filter (fun xs ↦ (xs.map Prod.fst).toFinset.card ≤ N)

lemma cappedPoolPrefixes_def (N_pool M : ℕ) {W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N t_p : ℕ) :
    cappedPoolPrefixes N_pool M elig N t_p =
      (validPoolPrefixes N_pool M elig t_p).filter
        (fun xs ↦ (xs.map Prod.fst).toFinset.card ≤ N) := rfl

@[simp, grind =]
lemma mem_cappedPoolPrefixes {N_pool M W N t_p : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {xs : List (OpToken N_pool M W)} :
    xs ∈ cappedPoolPrefixes N_pool M elig N t_p ↔
      xs.length = t_p ∧ IsJobCappedPoolPrefix elig N xs := by
  rw [cappedPoolPrefixes, Finset.mem_filter, mem_validPoolPrefixes, isJobCappedPoolPrefix_def,
    and_assoc]

/-- When `t_p ≤ N`, every length-`t_p` prefix has at most `N` distinct jobs, so
`cappedPoolPrefixes` coincides with `validPoolPrefixes`. -/
theorem cappedPoolPrefixes_eq_validPoolPrefixes_of_le {N_pool M W N t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (htN : t_p ≤ N) :
    cappedPoolPrefixes N_pool M elig N t_p = validPoolPrefixes N_pool M elig t_p := by
  ext xs
  simp only [mem_cappedPoolPrefixes, mem_validPoolPrefixes, isJobCappedPoolPrefix_def]
  refine ⟨fun ⟨hlen, hval, _⟩ ↦ ⟨hlen, hval⟩, fun ⟨hlen, hval⟩ ↦ ⟨hlen, hval, ?_⟩⟩
  calc
    (xs.map Prod.fst).toFinset.card ≤ (xs.map Prod.fst).length := List.toFinset_card_le _
    _ = xs.length := List.length_map _
    _ = t_p := hlen
    _ ≤ N := htN

/-- First-machine prefix lower-bound formula `(N_pool! / (N_pool - t_p)!) * w_min ^ t_p`. -/
def prefixLowerBound (N_pool w_min t_p : ℕ) : ℕ :=
  (Nat.factorial N_pool / Nat.factorial (N_pool - t_p)) * w_min ^ t_p

lemma prefixLowerBound_def (N_pool w_min t_p : ℕ) :
    prefixLowerBound N_pool w_min t_p =
      (Nat.factorial N_pool / Nat.factorial (N_pool - t_p)) * w_min ^ t_p := rfl

/-- Exact divisibility `(N_pool - t_p)! ∣ N_pool!`. -/
theorem factorial_sub_dvd_factorial (N_pool t_p : ℕ) :
    Nat.factorial (N_pool - t_p) ∣ Nat.factorial N_pool :=
  Nat.factorial_dvd_factorial (Nat.sub_le N_pool t_p)

/-- Length-`t_p` first-machine token list built from an injection `Fin t_p ↪ Fin N_pool` and a
worker-index map `Fin t_p → Fin w_min` using the canonical order embedding of `elig j`. -/
def firstMachinePrefixList {N_pool M W w_min t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card)
    (ew : (Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) : List (OpToken N_pool M W) :=
  List.ofFn fun r : Fin t_p ↦
    (ew.1 r, ⟨0, hM⟩, (elig (ew.1 r)).orderEmbOfFin rfl (Fin.castLE (helig (ew.1 r)) (ew.2 r)))

lemma firstMachinePrefixList_def {N_pool M W w_min t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card)
    (ew : (Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) :
    firstMachinePrefixList elig hM helig ew =
      List.ofFn fun r : Fin t_p ↦
        (ew.1 r, ⟨0, hM⟩,
          (elig (ew.1 r)).orderEmbOfFin rfl (Fin.castLE (helig (ew.1 r)) (ew.2 r))) := rfl

/-- Every `firstMachinePrefixList` belongs to `validPoolPrefixes N_pool M elig t_p`. -/
lemma firstMachinePrefixList_mem_validPoolPrefixes {N_pool M W w_min t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card)
    (ew : (Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) :
    firstMachinePrefixList elig hM helig ew ∈ validPoolPrefixes N_pool M elig t_p := by
  rw [mem_validPoolPrefixes]
  refine ⟨by simp [firstMachinePrefixList_def], ?_⟩
  intro i
  have hi : i.val < t_p := by simpa [firstMachinePrefixList_def] using i.isLt
  let r : Fin t_p := ⟨i.val, hi⟩
  have hget : (firstMachinePrefixList elig hM helig ew)[i.val] =
      (ew.1 r, ⟨0, hM⟩,
        (elig (ew.1 r)).orderEmbOfFin rfl (Fin.castLE (helig (ew.1 r)) (ew.2 r))) := by
    simp [firstMachinePrefixList_def, r]
  rw [hget]
  refine ⟨?_, Finset.orderEmbOfFin_mem (elig (ew.1 r)) rfl _⟩
  symm
  rw [List.count_eq_zero, List.mem_map]
  rintro ⟨tok, htok, hfst⟩
  rw [List.mem_iff_getElem] at htok
  obtain ⟨k, hk, htok_eq⟩ := htok
  have hk_lt_i : k < i.val := by
    rw [List.length_take] at hk
    omega
  have hk_lt_tp : k < t_p := lt_trans hk_lt_i hi
  have htok_val : tok = (firstMachinePrefixList elig hM helig ew)[k]'(by
      rw [firstMachinePrefixList_def, List.length_ofFn]; exact hk_lt_tp) := by
    rw [← htok_eq, List.getElem_take]
  have hinj_eq : ew.1 ⟨k, hk_lt_tp⟩ = ew.1 r := by
    simpa [firstMachinePrefixList_def, htok_val] using hfst
  have hk_eq : k = i.val := congr_arg Fin.val (ew.1.injective hinj_eq)
  omega

/-- Injectivity of `firstMachinePrefixList elig hM helig`. -/
lemma firstMachinePrefixList_injective {N_pool M W w_min t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card) :
    Function.Injective (firstMachinePrefixList (w_min := w_min) (t_p := t_p) elig hM helig) := by
  rintro ⟨e₁, w₁⟩ ⟨e₂, w₂⟩ heq
  have hfn := List.ofFn_injective (by simpa [firstMachinePrefixList_def] using heq)
  have he : e₁ = e₂ := DFunLike.ext _ _ fun r ↦ congr_arg Prod.fst (congr_fun hfn r)
  subst he
  refine Prod.ext rfl (funext fun r ↦ ?_)
  have hw := congr_arg (fun tok : OpToken N_pool M W ↦ tok.2.2) (congr_fun hfn r)
  dsimp at hw
  have hcast := ((elig (e₁ r)).orderEmbOfFin rfl).injective hw
  exact Fin.ext (by simpa using congr_arg Fin.val hcast)

/-- Explicit canonical injection from `(Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)` into
`validPoolPrefixes N_pool M elig t_p`. -/
def firstMachinePrefixEmbedding {N_pool M W w_min t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card) :
    ((Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) ↪
      validPoolPrefixes N_pool M elig t_p where
  toFun ew := ⟨firstMachinePrefixList elig hM helig ew,
    firstMachinePrefixList_mem_validPoolPrefixes elig hM helig ew⟩
  inj' _ _ h := firstMachinePrefixList_injective elig hM helig (congr_arg Subtype.val h)

@[simp]
lemma firstMachinePrefixEmbedding_apply_coe {N_pool M W w_min t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card)
    (ew : (Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) :
    ((firstMachinePrefixEmbedding elig hM helig ew : validPoolPrefixes N_pool M elig t_p) :
      List (OpToken N_pool M W)) = firstMachinePrefixList elig hM helig ew := rfl

/-- Explicit canonical injection from `(Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)` into the
`N`-job-capped prefix set `cappedPoolPrefixes N_pool M elig N t_p` when `t_p ≤ N`. -/
def firstMachineCappedPrefixEmbedding {N_pool M W w_min N t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M) (htN : t_p ≤ N)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card) :
    ((Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) ↪
      cappedPoolPrefixes N_pool M elig N t_p where
  toFun ew :=
    ⟨firstMachinePrefixList elig hM helig ew, by
      rw [cappedPoolPrefixes_eq_validPoolPrefixes_of_le elig htN]
      exact firstMachinePrefixList_mem_validPoolPrefixes elig hM helig ew⟩
  inj' _ _ h := firstMachinePrefixList_injective elig hM helig (congr_arg Subtype.val h)

@[simp]
lemma firstMachineCappedPrefixEmbedding_apply_coe {N_pool M W w_min N t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M) (htN : t_p ≤ N)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card)
    (ew : (Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) :
    ((firstMachineCappedPrefixEmbedding elig hM htN helig ew :
        cappedPoolPrefixes N_pool M elig N t_p) :
      List (OpToken N_pool M W)) = firstMachinePrefixList elig hM helig ew := rfl

/-- First-machine lower bound `(N_pool! / (N_pool - t_p)!) * w_min ^ t_p ≤
(validPoolPrefixes N_pool M elig t_p).card` when `0 < M`, `t_p ≤ N_pool`, and
`∀ j, w_min ≤ (elig j).card`. -/
theorem prefixLowerBound_le_card_validPoolPrefixes {N_pool M W w_min t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M) (htp : t_p ≤ N_pool)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card) :
    (Nat.factorial N_pool / Nat.factorial (N_pool - t_p)) * w_min ^ t_p ≤
      (validPoolPrefixes N_pool M elig t_p).card := by
  have hcard :
      Fintype.card ((Fin t_p ↪ Fin N_pool) × (Fin t_p → Fin w_min)) =
        (Nat.factorial N_pool / Nat.factorial (N_pool - t_p)) * w_min ^ t_p := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_div htp]
  rw [← hcard, ← Fintype.card_coe]
  exact Fintype.card_le_of_embedding (firstMachinePrefixEmbedding elig hM helig)

/-- First-machine lower bound on `cappedPoolPrefixes N_pool M elig N t_p` when `0 < M`,
`t_p ≤ N`, `t_p ≤ N_pool`, and `∀ j, w_min ≤ (elig j).card`. -/
theorem prefixLowerBound_le_card_cappedPoolPrefixes {N_pool M W w_min N t_p : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (hM : 0 < M) (htN : t_p ≤ N) (htp : t_p ≤ N_pool)
    (helig : ∀ j : Fin N_pool, w_min ≤ (elig j).card) :
    prefixLowerBound N_pool w_min t_p ≤ (cappedPoolPrefixes N_pool M elig N t_p).card := by
  rw [prefixLowerBound_def, cappedPoolPrefixes_eq_validPoolPrefixes_of_le elig htN]
  exact prefixLowerBound_le_card_validPoolPrefixes elig hM htp helig

/-- Exact evaluation `(20! / (20 - 6)!) * 3 ^ 6 = 20344348800` at `(N_pool, w_min, t_p) =
(20, 3, 6)`. -/
theorem prefixLowerBound_study_example :
    prefixLowerBound 20 3 6 = 20344348800 ∧
      (Nat.factorial 20 / Nat.factorial (20 - 6)) * 3 ^ 6 = 20344348800 := by
  rw [prefixLowerBound_def]
  constructor <;> norm_num [Nat.factorial]

/-- Scientific bounds `2.03 × 10 ^ 10 < 20344348800 < 2.04 × 10 ^ 10` (`≈ 2.03 × 10 ^ 10`). -/
theorem prefixLowerBound_study_example_bounds :
    203 * 10 ^ 8 < (Nat.factorial 20 / Nat.factorial (20 - 6)) * 3 ^ 6 ∧
      (Nat.factorial 20 / Nat.factorial (20 - 6)) * 3 ^ 6 < 204 * 10 ^ 8 ∧
      2025 * 10 ^ 7 < prefixLowerBound 20 3 6 ∧
      prefixLowerBound 20 3 6 < 2035 * 10 ^ 7 := by
  rw [prefixLowerBound_study_example.1, prefixLowerBound_study_example.2]
  norm_num

end PrefixSpace

/-! ### 2. Evaluation budgets and amortized runtime break-even analysis -/

section RuntimeAndBudgets

/-- Total candidate schedules `popSize * (1 + numGenerations)` evaluated by a genetic algorithm
across its initial population and `numGenerations` offspring generations. -/
def gaCandidateEvaluations (popSize numGenerations : ℕ) : ℕ :=
  popSize * (1 + numGenerations)

lemma gaCandidateEvaluations_def (popSize numGenerations : ℕ) :
    gaCandidateEvaluations popSize numGenerations = popSize * (1 + numGenerations) := rfl

@[simp, grind =]
lemma gaCandidateEvaluations_zero (popSize : ℕ) :
    gaCandidateEvaluations popSize 0 = popSize := by simp [gaCandidateEvaluations]

@[simp, grind =]
lemma gaCandidateEvaluations_succ (popSize g : ℕ) :
    gaCandidateEvaluations popSize (g + 1) = gaCandidateEvaluations popSize g + popSize := by
  simp [gaCandidateEvaluations, Nat.mul_add]; ring

/-- In the study (`popSize = 40`, `numGenerations = 39`), the GA evaluates `1600` schedules. -/
theorem gaCandidateEvaluations_study : gaCandidateEvaluations 40 39 = 1600 := by
  norm_num [gaCandidateEvaluations]

/-- Cumulative runtime `offlineCost + n * perInstanceTime` over `n` solved instances. -/
def cumulativeRuntime (offlineCost perInstanceTime : ℝ) (n : ℕ) : ℝ :=
  offlineCost + (n : ℝ) * perInstanceTime

lemma cumulativeRuntime_def (offlineCost perInstanceTime : ℝ) (n : ℕ) :
    cumulativeRuntime offlineCost perInstanceTime n =
      offlineCost + (n : ℝ) * perInstanceTime := rfl

@[simp, grind =]
lemma cumulativeRuntime_zero (offlineCost perInstanceTime : ℝ) :
    cumulativeRuntime offlineCost perInstanceTime 0 = offlineCost := by simp [cumulativeRuntime]

@[simp, grind =]
lemma cumulativeRuntime_succ (offlineCost perInstanceTime : ℝ) (n : ℕ) :
    cumulativeRuntime offlineCost perInstanceTime (n + 1) =
      cumulativeRuntime offlineCost perInstanceTime n + perInstanceTime := by
  simp [cumulativeRuntime]; ring

/-- Continuous break-even instance count `offlineCost / (baselineTime - modelTime)`. -/
noncomputable def breakEvenInstances (offlineCost baselineTime modelTime : ℝ) : ℝ :=
  offlineCost / (baselineTime - modelTime)

lemma breakEvenInstances_def (offlineCost baselineTime modelTime : ℝ) :
    breakEvenInstances offlineCost baselineTime modelTime =
      offlineCost / (baselineTime - modelTime) := rfl

/-- Guarded weak break-even characterization when `modelTime < baselineTime`. -/
theorem cumulativeRuntime_le_iff_breakEven {offlineCost baselineTime modelTime : ℝ}
    (hsave : modelTime < baselineTime) (n : ℕ) :
    cumulativeRuntime offlineCost modelTime n ≤ cumulativeRuntime 0 baselineTime n ↔
      breakEvenInstances offlineCost baselineTime modelTime ≤ (n : ℝ) := by
  have hdiff : 0 < baselineTime - modelTime := sub_pos.mpr hsave
  rw [cumulativeRuntime_def, cumulativeRuntime_def, breakEvenInstances_def, zero_add,
    div_le_iff₀ hdiff]
  constructor <;> intro h <;> linarith

/-- Guarded strict break-even characterization when `modelTime < baselineTime`. -/
theorem cumulativeRuntime_lt_iff_breakEven {offlineCost baselineTime modelTime : ℝ}
    (hsave : modelTime < baselineTime) (n : ℕ) :
    cumulativeRuntime offlineCost modelTime n < cumulativeRuntime 0 baselineTime n ↔
      breakEvenInstances offlineCost baselineTime modelTime < (n : ℝ) := by
  have hdiff : 0 < baselineTime - modelTime := sub_pos.mpr hsave
  rw [cumulativeRuntime_def, cumulativeRuntime_def, breakEvenInstances_def, zero_add,
    div_lt_iff₀ hdiff]
  constructor <;> intro h <;> linarith

/-- Guarded integer ceiling break-even characterization when `0 ≤ offlineCost` and
`modelTime < baselineTime`. -/
theorem cumulativeRuntime_le_iff_ceil_le {offlineCost baselineTime modelTime : ℝ}
    (hoff : 0 ≤ offlineCost) (hsave : modelTime < baselineTime) (n : ℕ) :
    cumulativeRuntime offlineCost modelTime n ≤ cumulativeRuntime 0 baselineTime n ↔
      0 ≤ breakEvenInstances offlineCost baselineTime modelTime ∧
        Nat.ceil (breakEvenInstances offlineCost baselineTime modelTime) ≤ n := by
  have hnonneg : 0 ≤ breakEvenInstances offlineCost baselineTime modelTime :=
    div_nonneg hoff (sub_nonneg.mpr hsave.le)
  rw [cumulativeRuntime_le_iff_breakEven hsave, Nat.ceil_le]
  exact ⟨fun h ↦ ⟨hnonneg, h⟩, fun h ↦ h.2⟩

/-- When `0 < offlineCost` and `baselineTime ≤ modelTime`, cumulative runtime never breaks even. -/
theorem cumulativeRuntime_gt_of_no_saving {offlineCost baselineTime modelTime : ℝ}
    (hoff : 0 < offlineCost) (hnosave : baselineTime ≤ modelTime) (n : ℕ) :
    cumulativeRuntime 0 baselineTime n < cumulativeRuntime offlineCost modelTime n := by
  rw [cumulativeRuntime_def, cumulativeRuntime_def, zero_add]
  have hmul : (n : ℝ) * baselineTime ≤ (n : ℝ) * modelTime :=
    mul_le_mul_of_nonneg_left hnosave (Nat.cast_nonneg n)
  linarith

/-- Unrounded 64-core offline wall-clock time (`40000` CPU-hours `/ 64` cores `+ 3` days, in s). -/
noncomputable def studyOfflineSecondsUnrounded : ℝ :=
  (40000 * 3600 : ℝ) / 64 + 3 * 86400

/-- Rounded integer-day offline wall-clock time (`(26 + 3) * 86400` seconds). -/
def studyOfflineSecondsRoundedDays : ℝ :=
  (26 + 3) * 86400

@[simp, grind =]
theorem studyOfflineSecondsUnrounded_eq : studyOfflineSecondsUnrounded = 2509200 := by
  unfold studyOfflineSecondsUnrounded; norm_num

@[simp, grind =]
theorem studyOfflineSecondsRoundedDays_eq : studyOfflineSecondsRoundedDays = 2505600 := by
  unfold studyOfflineSecondsRoundedDays; norm_num

/-- On 64 cores, `40000` CPU-hours equals `625 / 24` days (`26 < 625 / 24 < 27`). -/
theorem study_label_generation_days_bounds :
    (40000 : ℝ) / (64 * 24) = 625 / 24 ∧
      26 < (40000 : ℝ) / (64 * 24) ∧ (40000 : ℝ) / (64 * 24) < 27 := by norm_num

/-- Unrounded 64-core break-even bounds against MILP (`386` s saving): `6500 < 2509200 / 386 < 6501`
and `Nat.ceil (2509200 / 386) = 6501`. -/
theorem breakEven_unrounded_milp_bounds {baselineTime modelTime : ℝ}
    (hsave : baselineTime - modelTime = 386) :
    breakEvenInstances studyOfflineSecondsUnrounded baselineTime modelTime =
        (2509200 : ℝ) / 386 ∧
      6500 < (2509200 : ℝ) / 386 ∧ (2509200 : ℝ) / 386 < 6501 ∧
      Nat.ceil ((2509200 : ℝ) / 386) = 6501 := by
  rw [breakEvenInstances_def, studyOfflineSecondsUnrounded_eq, hsave]
  refine ⟨rfl, by norm_num, by norm_num, ?_⟩
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- Unrounded 64-core break-even bounds against IG (`138` s saving): `18182 < 2509200 / 138 < 18183`
and `Nat.ceil (2509200 / 138) = 18183`. -/
theorem breakEven_unrounded_ig_bounds {baselineTime modelTime : ℝ}
    (hsave : baselineTime - modelTime = 138) :
    breakEvenInstances studyOfflineSecondsUnrounded baselineTime modelTime =
        (2509200 : ℝ) / 138 ∧
      18182 < (2509200 : ℝ) / 138 ∧ (2509200 : ℝ) / 138 < 18183 ∧
      Nat.ceil ((2509200 : ℝ) / 138) = 18183 := by
  rw [breakEvenInstances_def, studyOfflineSecondsUnrounded_eq, hsave]
  refine ⟨rfl, by norm_num, by norm_num, ?_⟩
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- Rounded integer-day break-even bounds against MILP (`386` s saving):
`6491 < 2505600 / 386 < 6492` and `Nat.ceil (2505600 / 386) = 6492`. -/
theorem breakEven_roundedDays_milp_bounds {baselineTime modelTime : ℝ}
    (hsave : baselineTime - modelTime = 386) :
    breakEvenInstances studyOfflineSecondsRoundedDays baselineTime modelTime =
        (2505600 : ℝ) / 386 ∧
      6491 < (2505600 : ℝ) / 386 ∧ (2505600 : ℝ) / 386 < 6492 ∧
      Nat.ceil ((2505600 : ℝ) / 386) = 6492 := by
  rw [breakEvenInstances_def, studyOfflineSecondsRoundedDays_eq, hsave]
  refine ⟨rfl, by norm_num, by norm_num, ?_⟩
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- Rounded integer-day break-even bounds against IG (`138` s saving):
`18156 < 2505600 / 138 < 18157` and `Nat.ceil (2505600 / 138) = 18157`. -/
theorem breakEven_roundedDays_ig_bounds {baselineTime modelTime : ℝ}
    (hsave : baselineTime - modelTime = 138) :
    breakEvenInstances studyOfflineSecondsRoundedDays baselineTime modelTime =
        (2505600 : ℝ) / 138 ∧
      18156 < (2505600 : ℝ) / 138 ∧ (2505600 : ℝ) / 138 < 18157 ∧
      Nat.ceil ((2505600 : ℝ) / 138) = 18157 := by
  rw [breakEvenInstances_def, studyOfflineSecondsRoundedDays_eq, hsave]
  refine ⟨rfl, by norm_num, by norm_num, ?_⟩
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- Under both offline wall-clock conventions (`2509200` s and `2505600` s) with `386` s saving per
instance against MILP, `n = 6800` strictly amortizes the offline cost whereas `n = 6490` has not yet
broken even. -/
theorem study_milp_amortization_regimes {baselineTime modelTime : ℝ}
    (hsave : baselineTime - modelTime = 386) :
    cumulativeRuntime studyOfflineSecondsUnrounded modelTime 6800 <
        cumulativeRuntime 0 baselineTime 6800 ∧
      cumulativeRuntime studyOfflineSecondsRoundedDays modelTime 6800 <
        cumulativeRuntime 0 baselineTime 6800 ∧
      cumulativeRuntime 0 baselineTime 6490 <
        cumulativeRuntime studyOfflineSecondsUnrounded modelTime 6490 ∧
      cumulativeRuntime 0 baselineTime 6490 <
        cumulativeRuntime studyOfflineSecondsRoundedDays modelTime 6490 := by
  simp only [cumulativeRuntime_def, studyOfflineSecondsUnrounded_eq,
    studyOfflineSecondsRoundedDays_eq, zero_add]
  push_cast
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end RuntimeAndBudgets

end Papers.arxiv_2608_29690
