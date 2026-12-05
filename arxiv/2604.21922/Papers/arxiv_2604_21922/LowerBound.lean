module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amatya Sharma, Santhoshini Velusamy,
   "Characterizing Streaming Decidability of CSPs via Non-Redundancy", arXiv:2604.21922,
   https://arxiv.org/abs/2604.21922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2604_21922.Defs
public import Papers.arxiv_2604_21922.OneWayIndex
public import Papers.arxiv_2604_21922.UpperBound

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence Class Theorem and Randomized Streaming Lower Bound for General CSPs

This module formalizes Section 4.1 (`main.tex:609-666`) of `arXiv:2604.21922`, together with the
full combined **Theorem `thm:main`** (`main.tex:90-96`) and the lower-bound half of the Remark on
exact sparsification and streaming enumeration (`main.tex:509-518`).

## Main definitions

* `Papers.arxiv_2604_21922.cspImplies`: the binary relation `ℰ` on `(Fin n → ZMod q)` where
  `(a, b) ∈ ℰ` iff every instance of `CSP(Γ)` satisfied by `a` is also satisfied by `b`.
* `Papers.arxiv_2604_21922.shiftConstraint`, `Papers.arxiv_2604_21922.shiftInst`: the shift
  operator `τ_Δ` on general constraints and instances.

## Main results

* `Papers.arxiv_2604_21922.cspImplies_equivalence`: **Theorem `thm:equiv-lit`** (first claim,
  `main.tex:626-645`): `ℰ` is an equivalence relation on `(Fin n → ZMod q)`.
* `Papers.arxiv_2604_21922.exists_isolating_instance`: **Theorem `thm:equiv-lit`** (second
  claim, `main.tex:629, 646`): for every `a`, there exists an instance `P_a` with
  `Sat(P_a) = [a]_ℰ`.
* `Papers.arxiv_2604_21922.main_lower_bound_concrete`,
  `Papers.arxiv_2604_21922.main_lower_bound_one_third`,
  `Papers.arxiv_2604_21922.main_lower_bound_not_littleO`: **Theorem `thm:main` (b)**
  (`main.tex:94, 659-666`).
* `Papers.arxiv_2604_21922.main_theorem`: full combined **Theorem `thm:main`**.
* `Papers.arxiv_2604_21922.exact_sparsification_lower_bound_one_third`,
  `Papers.arxiv_2604_21922.streaming_enumeration_lower_bound_one_third`: Remark
  (`main.tex:509-518`).
-/

public section

namespace Papers.arxiv_2604_21922

open Cslib Cslib.Probability Cslib.Streaming Finset

/-! ### The assignment implication relation `ℰ` and shift operator `τ_Δ` -/

/-- The binary relation `ℰ` on `(Fin n → ZMod q)` (`main.tex:611, 627`): `(a, b) ∈ ℰ` iff every
instance of `CSP(Γ)` on `n` variables satisfied by `a` is also satisfied by `b`. -/
def cspImplies {q k : ℕ} (Γ : Language q k) (n : ℕ) (a b : Fin n → ZMod q) : Prop :=
  ∀ I : Finset (LangConstraint Γ n), satisfiesInst a I → satisfiesInst b I

/-- `cspImplies Γ n a b` is equivalent to preserving satisfaction of single constraints. -/
theorem cspImplies_iff_forall_constraint {q k n : ℕ} {Γ : Language q k}
    {a b : Fin n → ZMod q} :
    cspImplies Γ n a b ↔
      ∀ c : LangConstraint Γ n, satisfiesConstraint a c → satisfiesConstraint b c := by
  constructor
  · intro h c hac
    have hsing : satisfiesInst a ({c} : Finset (LangConstraint Γ n)) := by
      intro d hd; rwa [mem_singleton.1 hd]
    exact h {c} hsing c (mem_singleton_self c)
  · intro h I ha c hc
    exact h c (ha c hc)

/-- The shift operator `τ_Δ` on a single constraint (`main.tex:634-636`). -/
def shiftConstraint {q k n : ℕ} {Γ : Language q k} (Δ : Fin n → ZMod q)
    (c : LangConstraint Γ n) : LangConstraint Γ n where
  rel := c.rel
  scope := c.scope
  shift j := c.shift j + Δ (c.scope j)

/-- Shifting by `Δ₁` then `Δ₂` equals shifting by `Δ₁ + Δ₂`. -/
theorem shiftConstraint_shiftConstraint {q k n : ℕ} {Γ : Language q k}
    (Δ₁ Δ₂ : Fin n → ZMod q) (c : LangConstraint Γ n) :
    shiftConstraint Δ₂ (shiftConstraint Δ₁ c) = shiftConstraint (Δ₁ + Δ₂) c := by
  ext j
  · rfl
  · rfl
  · simp [shiftConstraint, add_assoc]

/-- Shifting by `0` is the identity. -/
theorem shiftConstraint_zero {q k n : ℕ} {Γ : Language q k} (c : LangConstraint Γ n) :
    shiftConstraint (0 : Fin n → ZMod q) c = c := by
  ext j
  · rfl
  · rfl
  · simp [shiftConstraint]

/-- `z` satisfies `τ_Δ(c)` iff `z + Δ` satisfies `c` (`main.tex:640`). -/
theorem satisfiesConstraint_shiftConstraint {q k n : ℕ} {Γ : Language q k}
    (Δ z : Fin n → ZMod q) (c : LangConstraint Γ n) :
    satisfiesConstraint z (shiftConstraint Δ c) ↔ satisfiesConstraint (z + Δ) c := by
  have hfun : (fun j => z (c.scope j) + (c.shift j + Δ (c.scope j))) =
      (fun j => (z + Δ) (c.scope j) + c.shift j) := by
    funext j
    simp only [Pi.add_apply]
    abel
  simp only [satisfiesConstraint_iff, shiftConstraint, hfun]

/-- The shift operator `τ_Δ` extended constraint-wise to instances (`main.tex:638`). -/
def shiftInst {q k n : ℕ} {Γ : Language q k} (Δ : Fin n → ZMod q)
    (I : Finset (LangConstraint Γ n)) : Finset (LangConstraint Γ n) :=
  I.image (shiftConstraint Δ)

theorem shiftInst_shiftInst {q k n : ℕ} {Γ : Language q k} (Δ₁ Δ₂ : Fin n → ZMod q)
    (I : Finset (LangConstraint Γ n)) :
    shiftInst Δ₂ (shiftInst Δ₁ I) = shiftInst (Δ₁ + Δ₂) I := by
  simp only [shiftInst, Finset.image_image]
  refine Finset.image_congr fun c _ => ?_
  exact shiftConstraint_shiftConstraint Δ₁ Δ₂ c

theorem shiftInst_zero {q k n : ℕ} {Γ : Language q k} (I : Finset (LangConstraint Γ n)) :
    shiftInst (0 : Fin n → ZMod q) I = I := by
  ext c
  simp only [shiftInst, mem_image]
  exact ⟨fun ⟨d, hd, h⟩ => by rwa [← h, shiftConstraint_zero],
    fun hc => ⟨c, hc, shiftConstraint_zero c⟩⟩

theorem shiftInst_injective {q k n : ℕ} {Γ : Language q k} (Δ : Fin n → ZMod q) :
    Function.Injective (shiftInst (Γ := Γ) (n := n) Δ) := by
  intro I₁ I₂ h
  have := congrArg (shiftInst (-Δ)) h
  simpa [shiftInst_shiftInst, add_neg_cancel, shiftInst_zero] using this

/-- `z` satisfies `τ_Δ(I)` iff `z + Δ` satisfies `I` (`main.tex:640`). -/
theorem satisfiesInst_shiftInst {q k n : ℕ} {Γ : Language q k}
    (Δ z : Fin n → ZMod q) (I : Finset (LangConstraint Γ n)) :
    satisfiesInst z (shiftInst Δ I) ↔ satisfiesInst (z + Δ) I := by
  simp only [satisfiesInst_iff, shiftInst, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, satisfiesConstraint_shiftConstraint]

/-! ### Theorem `thm:equiv-lit`: Equivalence Class Theorem (`main.tex:626-648`) -/

/-- **Theorem `thm:equiv-lit` (Part 1, `main.tex:626-645`)**: for every `n : ℕ` and constraint
language `Γ` of `k`-ary relations over `ZMod q`, the relation `cspImplies Γ n` is an equivalence
relation on `Fin n → ZMod q`. -/
theorem cspImplies_equivalence {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    Equivalence (cspImplies Γ n) := by
  refine ⟨fun _ _ h => h, ?_, fun hab hbc I ha => hbc I (hab I ha)⟩
  intro a b hab
  let S_a : Finset (Finset (LangConstraint Γ n)) := univ.filter fun I => satisfiesInst a I
  let S_b : Finset (Finset (LangConstraint Γ n)) := univ.filter fun I => satisfiesInst b I
  let Δ : Fin n → ZMod q := a - b
  have hmaps : S_a.image (shiftInst Δ) = S_b := by
    ext J
    simp only [mem_image, mem_filter, mem_univ, true_and, S_a, S_b]
    constructor
    · rintro ⟨I, haI, rfl⟩
      rw [satisfiesInst_shiftInst]
      simpa [Δ, add_sub_cancel] using haI
    · intro hbJ
      refine ⟨shiftInst (-Δ) J, ?_, ?_⟩
      · rw [satisfiesInst_shiftInst]
        have hba : a + -Δ = b := by simp [Δ]
        rwa [hba]
      · rw [shiftInst_shiftInst, neg_add_cancel, shiftInst_zero]
  have hcard : S_a.card = S_b.card := by
    rw [← hmaps, card_image_of_injective _ (shiftInst_injective Δ)]
  have hsub : S_a ⊆ S_b := by
    intro I hI
    exact mem_filter.2 ⟨mem_univ _, hab I (mem_filter.1 hI).2⟩
  have heq : S_a = S_b := Finset.eq_of_subset_of_card_le hsub hcard.ge
  intro I hbI
  have hmem : I ∈ S_a := heq ▸ mem_filter.2 ⟨mem_univ _, hbI⟩
  exact (mem_filter.1 hmem).2

/-- **Theorem `thm:equiv-lit` (Part 2, `main.tex:629, 646`)**: for every assignment `a`, there
exists an instance `P_a` of `CSP(Γ)` whose satisfying set is precisely the `ℰ`-equivalence class
of `a`. -/
theorem exists_isolating_instance {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ)
    (a : Fin n → ZMod q) :
    ∃ P : Finset (LangConstraint Γ n),
      ∀ b : Fin n → ZMod q, b ∈ satSet P ↔ cspImplies Γ n a b := by
  classical
  let outside : Finset (Fin n → ZMod q) := univ.filter fun u => ¬ cspImplies Γ n a u
  have hex : ∀ u ∈ outside,
      ∃ J : Finset (LangConstraint Γ n), satisfiesInst a J ∧ ¬ satisfiesInst u J := by
    intro u hu
    have hnot : ¬ cspImplies Γ n a u := (mem_filter.1 hu).2
    unfold cspImplies at hnot
    push Not at hnot
    exact hnot
  let J : (u : Fin n → ZMod q) → Finset (LangConstraint Γ n) := fun u =>
    if h : u ∈ outside then (hex u h).choose else ∅
  let P : Finset (LangConstraint Γ n) := outside.biUnion J
  have haP : satisfiesInst a P := by
    intro c hc
    obtain ⟨u, hu, hcu⟩ := mem_biUnion.1 hc
    simp only [J, dite_eq_left hu] at hcu
    exact (hex u hu).choose_spec.1 c hcu
  refine ⟨P, fun c => ?_⟩
  simp only [mem_satSet]
  constructor
  · intro hcP
    by_contra hnot
    have hcout : c ∈ outside := mem_filter.2 ⟨mem_univ _, hnot⟩
    have hJsub : J c ⊆ P := subset_biUnion_of_mem J hcout
    have hcJ : satisfiesInst c (J c) := fun d hd => hcP d (hJsub hd)
    simp only [J, dite_eq_left hcout] at hcJ
    exact (hex c hcout).choose_spec.2 hcJ
  · intro hac
    exact hac P haP

/-! ### Theorem `thm:main` (b): Randomized Streaming Lower Bound (`main.tex:94, 659-666`) -/

/-- **Theorem `thm:main` (b), concrete error `ε ≤ 1 / 2` (`main.tex:659-666`)**: any randomized
single-pass streaming algorithm deciding satisfiability of `CSP(Γ)` on streams of length at most
`nrd Γ n + Fintype.card (LangConstraint Γ n)` with error at most `ε ≤ 1 / 2` and using at most
`b` bits of space on prefixes of length at most `nrd Γ n` satisfies
`(1 - Real.binEntropy ε / Real.log 2) * nrd Γ n ≤ b`. -/
theorem main_lower_bound_concrete {σ : Type*} {q k n b : ℕ} [NeZero q] (Γ : Language q k)
    {ε : ℝ} (hε : ε ≤ 1 / 2)
    (μ : Randomized σ (LangConstraint Γ n) Bool)
    (hsol : μ.Solves ε (streamSatRel Γ n) (nrd Γ n + Fintype.card (LangConstraint Γ n)))
    (hspace : μ.SpaceLE (nrd Γ n) b) :
    (1 - Real.binEntropy ε / Real.log 2) * (nrd Γ n : ℝ) ≤ (b : ℝ) := by
  classical
  set m := nrd Γ n
  obtain ⟨I, hI_nr, hI_card⟩ := exists_nonRedundant_card_eq_nrd Γ n
  let e : Fin m ≃ I := (I.equivFinOfCardEq hI_card).symm
  have hwit : ∀ i : Fin m, ∃ a : Fin n → ZMod q, IsWitness I (e i).1 a := fun i =>
    (nonRedundant_iff_forall_exists_witness.1 hI_nr) (e i).1 (e i).2
  let a : Fin m → (Fin n → ZMod q) := fun i => (hwit i).choose
  let P : Fin m → Finset (LangConstraint Γ n) := fun i =>
    (exists_isolating_instance Γ n (a i)).choose
  have hP_spec (i : Fin m) : ∀ c : Fin n → ZMod q, c ∈ satSet (P i) ↔ cspImplies Γ n (a i) c :=
    (exists_isolating_instance Γ n (a i)).choose_spec
  let u : BitString m → List (LangConstraint Γ n) := fun x =>
    (List.finRange m).filterMap fun j => if x j then some (e j).1 else none
  let v : Fin m → List (LangConstraint Γ n) := fun i => (P i).toList
  have hu_len (x : BitString m) : (u x).length ≤ m := by
    calc (u x).length ≤ (List.finRange m).length := List.length_filterMap_le _ _
      _ = m := List.length_finRange
  have hv_len (i : Fin m) : (v i).length ≤ Fintype.card (LangConstraint Γ n) := by
    rw [Finset.length_toList]
    exact card_le_univ (P i)
  have hu_mem (x : BitString m) (c : LangConstraint Γ n) :
      c ∈ (u x).toFinset ↔ ∃ j : Fin m, x j = true ∧ (e j).1 = c := by
    simp only [u, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hxj : x j = true
      · simp only [hxj, ↓reduceIte, Option.some.injEq] at hj
        exact ⟨j, hxj, hj⟩
      · simp [hxj] at hj
    · rintro ⟨j, hxj, rfl⟩
      exact ⟨j, by simp [hxj]⟩
  have hred (x : BitString m) (i : Fin m) :
      (!decide (Satisfiable (u x ++ v i).toFinset)) = x i := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hunsat
      by_contra hxi
      have hxif : x i = false := Bool.eq_false_iff.2 hxi
      apply hunsat
      refine ⟨a i, ?_⟩
      intro c hc
      rw [List.toFinset_append, mem_union] at hc
      rcases hc with hcu | hcv
      · obtain ⟨j, hxj, rfl⟩ := (hu_mem x c).1 hcu
        have hji : j ≠ i := fun h => by rw [h, hxif] at hxj; exact Bool.false_ne_true hxj
        have hne : (e j).1 ≠ (e i).1 := fun h => hji (e.injective (Subtype.ext h))
        exact (hwit i).choose_spec.1 (e j).1 (mem_erase.2 ⟨hne, (e j).2⟩)
      · have hcP : c ∈ P i := by simpa [v] using hcv
        have haP : a i ∈ satSet (P i) :=
          (hP_spec i (a i)).2 ((cspImplies_equivalence Γ n).refl (a i))
        exact (mem_satSet.1 haP) c hcP
    · intro hxi ⟨c, hc⟩
      have hcP : satisfiesInst c (P i) := fun d hd =>
        hc d (by rw [List.toFinset_append, mem_union]; exact Or.inr (by simpa [v] using hd))
      have hequiv : cspImplies Γ n (a i) c := (hP_spec i c).1 (mem_satSet.2 hcP)
      have hsymm : cspImplies Γ n c (a i) := (cspImplies_equivalence Γ n).symm hequiv
      have hci : satisfiesConstraint c (e i).1 :=
        hc (e i).1 (by
          rw [List.toFinset_append, mem_union]
          exact Or.inl ((hu_mem x (e i).1).2 ⟨i, hxi, rfl⟩))
      have hai : satisfiesConstraint (a i) (e i).1 :=
        (cspImplies_iff_forall_constraint.1 hsymm) (e i).1 hci
      exact (hwit i).choose_spec.2 hai
  refine randomizedStreaming_index_lower_bound hε μ hspace u v hu_len Bool.not fun x i => ?_
  have hlen : (u x ++ v i).length ≤ m + Fintype.card (LangConstraint Γ n) := by
    rw [List.length_append]
    exact Nat.add_le_add (hu_len x) (hv_len i)
  refine le_trans ?_ (hsol (u x ++ v i) hlen)
  unfold Randomized.errorProb
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (μ.toOuterMeasure.mono fun A hA => ?_)
  rw [Set.mem_ofPred_eq] at hA ⊢
  intro hsat
  exact hA (by rw [hsat, hred x i])

/-- **Theorem `thm:main` (b), error `1 / 3` (`main.tex:94, 659-666`)**: `NRD_n(Γ) ≤ 15 * b`. -/
theorem main_lower_bound_one_third {σ : Type*} {q k n b : ℕ} [NeZero q] (Γ : Language q k)
    (μ : Randomized σ (LangConstraint Γ n) Bool)
    (hsol : μ.Solves (1 / 3) (streamSatRel Γ n) (nrd Γ n + Fintype.card (LangConstraint Γ n)))
    (hspace : μ.SpaceLE (nrd Γ n) b) :
    nrd Γ n ≤ 15 * b := by
  have h1 := main_lower_bound_concrete Γ (by norm_num) μ hsol hspace
  have h2 := one_fifteenth_le_one_sub_binEntropy_one_third
  have h3 : (nrd Γ n : ℝ) / 15 ≤ (b : ℝ) := by
    calc (nrd Γ n : ℝ) / 15 = (1 / 15 : ℝ) * (nrd Γ n : ℝ) := by ring
      _ ≤ (1 - Real.binEntropy (1 / 3) / Real.log 2) * (nrd Γ n : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ (b : ℝ) := h1
  have h4 : (nrd Γ n : ℝ) ≤ (15 * b : ℕ) := by push_cast; linarith
  exact_mod_cast h4

/-- **Theorem `thm:main` (b), asymptotic `o(NRD_n(Γ))` impossibility (`main.tex:94`)**: for any
non-trivial constraint language `Γ`, no family of randomized streaming algorithms decides
satisfiability of `CSP(Γ)` with error at most `1 / 3` in `o(NRD_n(Γ))` space. -/
theorem main_lower_bound_not_littleO {q k : ℕ} [NeZero q] {Γ : Language q k}
    (hΓ : Γ.NonTrivial) (σ : ℕ → Type*) (b : ℕ → ℕ)
    (halg : ∀ n, ∃ μ : Randomized (σ n) (LangConstraint Γ n) Bool,
      μ.Solves (1 / 3) (streamSatRel Γ n) (nrd Γ n + Fintype.card (LangConstraint Γ n)) ∧
        μ.SpaceLE (nrd Γ n) (b n)) :
    ¬ ((fun n : ℕ => (b n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (nrd Γ n : ℝ))) := by
  intro ho
  have hk : 0 < k := Language.arity_pos_of_nonTrivial hΓ
  have hev := (Asymptotics.isLittleO_iff.mp ho) (show (0 : ℝ) < 1 / 15 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n := max N k
  obtain ⟨μ, hsol, hspace⟩ := halg n
  have hub := hN n (le_max_left N k)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hub
  have hnrd_pos : 0 < nrd Γ n := by
    have hdiv : n / k ≤ nrd Γ n := div_le_nrd_of_nonTrivial hΓ n
    have h1 : 1 ≤ n / k := (Nat.one_le_div_iff hk).2 (le_max_right N k)
    omega
  have hnrd_pos_real : (0 : ℝ) < (nrd Γ n : ℝ) := by exact_mod_cast hnrd_pos
  have hstrict := one_fifteenth_lt_one_sub_binEntropy_one_third
  have hlb := main_lower_bound_concrete Γ (by norm_num) μ hsol hspace
  nlinarith

/-- **Theorem `thm:main` (Main result, `main.tex:90-96`)**: complete characterization of the
single-pass streaming satisfiability complexity of `CSP(Γ)` via `NRD_n(Γ)`:
(a) deterministic streaming algorithm in `O_{q,k}(NRD_n(Γ) log n)` space;
(b) no randomized streaming algorithm in `o(NRD_n(Γ))` space (with concrete bound
`NRD_n(Γ) ≤ 15 * b` for error `1 / 3`). -/
theorem main_theorem {q k : ℕ} [NeZero q] {Γ : Language q k} (hΓ : Γ.NonTrivial) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ b : ℕ, (b : ℝ) ≤ C * (nrd Γ n : ℝ) * Real.log n ∧
        (∀ s : List (LangConstraint Γ n), streamSatRel Γ n s ((greedySatAlg Γ n).run s)) ∧
        (∀ L : ℕ, (greedySatAlg Γ n).SpaceLE L b)) ∧
    (∀ (σ : ℕ → Type*) (b : ℕ → ℕ),
      (∀ n, ∃ μ : Randomized (σ n) (LangConstraint Γ n) Bool,
        μ.Solves (1 / 3) (streamSatRel Γ n) (nrd Γ n + Fintype.card (LangConstraint Γ n)) ∧
          μ.SpaceLE (nrd Γ n) (b n)) →
      ¬ ((fun n : ℕ => (b n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (nrd Γ n : ℝ)))) :=
  ⟨main_upper_bound Γ, fun σ b halg => main_lower_bound_not_littleO hΓ σ b halg⟩

/-! ### Lower bounds for exact sparsification and streaming enumeration (`main.tex:509-518`) -/

/-- **Remark (`main.tex:509-518`) — Exact sparsification lower bound**: any randomized single-pass
streaming exact sparsification algorithm with error `≤ 1 / 3` requires `NRD_n(Γ) ≤ 15 * b` bits. -/
theorem exact_sparsification_lower_bound_one_third {σ : Type*} {q k n b : ℕ} [NeZero q]
    (Γ : Language q k)
    (μ : Randomized σ (LangConstraint Γ n) (Finset (LangConstraint Γ n)))
    (hsol : μ.Solves (1 / 3) (streamExactSparsifierRel Γ n)
      (nrd Γ n + Fintype.card (LangConstraint Γ n)))
    (hspace : μ.SpaceLE (nrd Γ n) b) :
    nrd Γ n ≤ 15 * b := by
  let post : Finset (LangConstraint Γ n) → Bool := fun J => decide (Satisfiable J)
  have hspace' : μ.SpaceLE (([] : List (LangConstraint Γ n)).length + nrd Γ n) b := by
    rw [List.length_nil, Nat.zero_add]; exact hspace
  refine main_lower_bound_one_third Γ (μ.map fun A => A.reduce [] id post) (fun s hs => ?_)
    (Randomized.SpaceLE.map_reduce [] hspace' id post)
  refine (μ.errorProb_map_reduce_le [] id post s fun J hJ => ?_).trans
    (hsol ([] ++ s.map id) (by rw [List.nil_append, List.map_id]; exact hs))
  rw [List.nil_append, List.map_id] at hJ
  change decide (Satisfiable J) = decide (Satisfiable s.toFinset)
  simp only [satisfiable_iff_satSet_nonempty, hJ.2]

/-- **Remark (`main.tex:509-518`) — Streaming enumeration lower bound**: any randomized single-pass
streaming enumeration algorithm with error `≤ 1 / 3` requires `NRD_n(Γ) ≤ 15 * b` bits. -/
theorem streaming_enumeration_lower_bound_one_third {σ : Type*} {q k n b : ℕ} [NeZero q]
    (Γ : Language q k)
    (μ : Randomized σ (LangConstraint Γ n) (Finset (Fin n → ZMod q)))
    (hsol : μ.Solves (1 / 3) (streamEnumRel Γ n)
      (nrd Γ n + Fintype.card (LangConstraint Γ n)))
    (hspace : μ.SpaceLE (nrd Γ n) b) :
    nrd Γ n ≤ 15 * b := by
  let post : Finset (Fin n → ZMod q) → Bool := fun S => decide S.Nonempty
  have hspace' : μ.SpaceLE (([] : List (LangConstraint Γ n)).length + nrd Γ n) b := by
    rw [List.length_nil, Nat.zero_add]; exact hspace
  refine main_lower_bound_one_third Γ (μ.map fun A => A.reduce [] id post) (fun s hs => ?_)
    (Randomized.SpaceLE.map_reduce [] hspace' id post)
  refine (μ.errorProb_map_reduce_le [] id post s fun S hS => ?_).trans
    (hsol ([] ++ s.map id) (by rw [List.nil_append, List.map_id]; exact hs))
  rw [List.nil_append, List.map_id] at hS
  have hS' : S = satSet s.toFinset := hS
  change decide S.Nonempty = decide (Satisfiable s.toFinset)
  simp only [satisfiable_iff_satSet_nonempty, hS']

end Papers.arxiv_2604_21922
