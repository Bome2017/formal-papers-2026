module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2601_11755.Defs
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Support `PMF` Expectation Helpers and Buchbinder–Feldman–Naor–Schwartz Lemma 2.2

This module provides expectation and event-probability algebra for `PMF (Finset α)` supported on
`P.ground.powerset`, together with a self-contained proof of Lemma 2.2 of
Buchbinder–Feldman–Naor–Schwartz (SODA 2014) cited in `main.tex:702, 1095`.

## Main definitions

* `Papers.arxiv_2601_11755.pmfProb`: probability of a decidable event over `P.ground.powerset`.
* `Papers.arxiv_2601_11755.SupportedInGround`: support containment inside `P.ground.powerset`.

## Main results

* `Papers.arxiv_2601_11755.pmfExpect_bind`, `Papers.arxiv_2601_11755.pmfExpect_map_fin`:
  expectation identities for monadic composition and finite uniform sampling.
* `Papers.arxiv_2601_11755.buchbinder_lemma_2_2`,
  `Papers.arxiv_2601_11755.buchbinder_lemma_2_2_union`:
  `(1 - q) * f OPT ≤ E[f (S ∪ OPT)]` whenever every `x ∈ P.ground` satisfies `P(x ∈ S) ≤ q`.
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Submodular

/-! ## Finite-support `PMF` expectation and probability helpers -/

section PMFHelpers

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Event probability under `μ : PMF (Finset α)` summed over `P.ground.powerset`. -/
noncomputable def pmfProb (P : DisjointPartition α ι) (μ : PMF (Finset α))
    (E : Finset α → Prop) [DecidablePred E] : ℝ :=
  pmfExpect P μ (fun S => if E S then 1 else 0)

theorem pmfProb_eq (P : DisjointPartition α ι) (μ : PMF (Finset α))
    (E : Finset α → Prop) [DecidablePred E] :
    pmfProb P μ E = pmfExpect P μ (fun S => if E S then 1 else 0) := by rfl

/-- Predicate stating that `μ` is supported inside `P.ground.powerset`. -/
structure SupportedInGround (P : DisjointPartition α ι) (μ : PMF (Finset α)) : Prop where
  /-- Every set in the support of `μ` is a subset of `P.ground`. -/
  subset : ∀ S ∈ μ.support, S ⊆ P.ground

theorem pmf_apply_eq_zero_of_not_mem_powerset {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    (hμ : SupportedInGround P μ) {S : Finset α} (hS : S ∉ P.ground.powerset) :
    μ S = 0 := by
  by_contra hne
  exact hS (Finset.mem_powerset.mpr (hμ.subset S (Function.mem_support.mpr hne)))

theorem sum_pmf_toReal_eq_one {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    (hμ : SupportedInGround P μ) :
    ∑ S ∈ P.ground.powerset, (μ S).toReal = 1 := by
  have htsum : ∑' S : Finset α, μ S = 1 := μ.tsum_coe
  have hfin : ∑ S ∈ P.ground.powerset, μ S = 1 := by
    rw [← htsum]
    symm
    exact tsum_eq_sum fun S hS => pmf_apply_eq_zero_of_not_mem_powerset hμ hS
  have hne : ∀ S ∈ P.ground.powerset, μ S ≠ ⊤ := fun S _ => μ.apply_ne_top S
  rw [← ENNReal.toReal_sum hne, hfin]
  simp

theorem pmfExpect_pure (P : DisjointPartition α ι) {S : Finset α} (hS : S ⊆ P.ground)
    (g : Finset α → ℝ) :
    pmfExpect P (PMF.pure S) g = g S := by
  rw [pmfExpect_eq, Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [PMF.pure_apply, hTS]
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr hS) hnot

theorem pmfExpect_const {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    (hμ : SupportedInGround P μ) (c : ℝ) :
    pmfExpect P μ (fun _ => c) = c := by
  rw [pmfExpect_eq, ← Finset.sum_mul, sum_pmf_toReal_eq_one hμ, one_mul]

theorem pmfExpect_add (P : DisjointPartition α ι) (μ : PMF (Finset α)) (g h : Finset α → ℝ) :
    pmfExpect P μ (fun S => g S + h S) = pmfExpect P μ g + pmfExpect P μ h := by
  simp only [pmfExpect_eq, mul_add]
  exact Finset.sum_add_distrib

theorem pmfExpect_sub (P : DisjointPartition α ι) (μ : PMF (Finset α)) (g h : Finset α → ℝ) :
    pmfExpect P μ (fun S => g S - h S) = pmfExpect P μ g - pmfExpect P μ h := by
  rw [pmfExpect_eq, pmfExpect_eq, pmfExpect_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem pmfExpect_const_mul (P : DisjointPartition α ι) (μ : PMF (Finset α)) (c : ℝ)
    (g : Finset α → ℝ) :
    pmfExpect P μ (fun S => c * g S) = c * pmfExpect P μ g := by
  simp only [pmfExpect_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem pmfExpect_sum {β : Type*} (P : DisjointPartition α ι) (μ : PMF (Finset α))
    (I : Finset β) (g : β → Finset α → ℝ) :
    pmfExpect P μ (fun S => ∑ i ∈ I, g i S) = ∑ i ∈ I, pmfExpect P μ (g i) := by
  simp only [pmfExpect_eq, Finset.mul_sum]
  exact Finset.sum_comm

theorem pmfExpect_mono {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    {g h : Finset α → ℝ} (hgh : ∀ S ∈ P.ground.powerset, g S ≤ h S) :
    pmfExpect P μ g ≤ pmfExpect P μ h := by
  simp only [pmfExpect_eq]
  refine Finset.sum_le_sum fun S hS => ?_
  exact mul_le_mul_of_nonneg_left (hgh S hS) ENNReal.toReal_nonneg

theorem pmfExpect_mono_on_support {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    {g h : Finset α → ℝ} (hgh : ∀ S ∈ μ.support, g S ≤ h S) :
    pmfExpect P μ g ≤ pmfExpect P μ h := by
  simp only [pmfExpect_eq]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (hgh S hS) ENNReal.toReal_nonneg
  · have h0 : μ S = 0 := by simpa [Function.mem_support] using hS
    simp [h0]

theorem supportedInGround_bind {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    {K : Finset α → PMF (Finset α)}
    (hK : ∀ S ∈ μ.support, SupportedInGround P (K S)) :
    SupportedInGround P (μ.bind K) := by
  refine ⟨fun T hT => ?_⟩
  rw [PMF.mem_support_bind_iff] at hT
  obtain ⟨S, hS, hTS⟩ := hT
  exact (hK S hS).subset T hTS

theorem pmfExpect_bind {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    {K : Finset α → PMF (Finset α)} (hμ : SupportedInGround P μ)
    (g : Finset α → ℝ) :
    pmfExpect P (μ.bind K) g = pmfExpect P μ (fun S => pmfExpect P (K S) g) := by
  simp only [pmfExpect_eq]
  have hbind : ∀ T ∈ P.ground.powerset,
      ((μ.bind K) T).toReal =
        ∑ S ∈ P.ground.powerset, (μ S).toReal * (K S T).toReal := by
    intro T _
    rw [PMF.bind_apply]
    have htsum : (∑' S : Finset α, μ S * K S T) = ∑ S ∈ P.ground.powerset, μ S * K S T := by
      refine tsum_eq_sum fun S hS => ?_
      rw [pmf_apply_eq_zero_of_not_mem_powerset hμ hS, zero_mul]
    rw [htsum, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun S _ => ENNReal.toReal_mul
    · intro S _
      exact ENNReal.mul_ne_top (μ.apply_ne_top S) ((K S).apply_ne_top T)
  calc ∑ T ∈ P.ground.powerset, ((μ.bind K) T).toReal * g T
      = ∑ T ∈ P.ground.powerset,
          (∑ S ∈ P.ground.powerset, (μ S).toReal * (K S T).toReal) * g T :=
        Finset.sum_congr rfl fun T hT => by rw [hbind T hT]
    _ = ∑ T ∈ P.ground.powerset,
          ∑ S ∈ P.ground.powerset, (μ S).toReal * ((K S T).toReal * g T) :=
        Finset.sum_congr rfl fun T _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ S ∈ P.ground.powerset,
          ∑ T ∈ P.ground.powerset, (μ S).toReal * ((K S T).toReal * g T) :=
        Finset.sum_comm
    _ = ∑ S ∈ P.ground.powerset,
          (μ S).toReal * ∑ T ∈ P.ground.powerset, (K S T).toReal * g T :=
        Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm

theorem pmfExpect_map_fin {m : ℕ} [NeZero m] {P : DisjointPartition α ι}
    (f_map : Fin m → Finset α) (hf_map : ∀ i, f_map i ⊆ P.ground) (g : Finset α → ℝ) :
    pmfExpect P ((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map f_map) g =
      (1 / (m : ℝ)) * ∑ i : Fin m, g (f_map i) := by
  have hmap_apply : ∀ T ∈ P.ground.powerset,
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map f_map) T).toReal =
        ∑ i : Fin m, if T = f_map i then (1 / (m : ℝ)) else 0 := by
    intro T _
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : T = f_map i
      · simp [h, Cslib.Probability.PMF.uniformOfFintype_apply]
      · simp [h]
    · intro i _
      by_cases h : T = f_map i
      · simp [h, NeZero.ne m]
      · simp [h]
  rw [pmfExpect_eq]
  calc ∑ T ∈ P.ground.powerset,
        (((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map f_map) T).toReal * g T
      = ∑ T ∈ P.ground.powerset,
          (∑ i : Fin m, if T = f_map i then (1 / (m : ℝ)) else 0) * g T :=
        Finset.sum_congr rfl fun T hT => by rw [hmap_apply T hT]
    _ = ∑ T ∈ P.ground.powerset,
          ∑ i : Fin m, (if T = f_map i then (1 / (m : ℝ)) * g T else 0) :=
        Finset.sum_congr rfl fun T _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i : Fin m,
          ∑ T ∈ P.ground.powerset, (if T = f_map i then (1 / (m : ℝ)) * g T else 0) :=
        Finset.sum_comm
    _ = ∑ i : Fin m, (1 / (m : ℝ)) * g (f_map i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single (f_map i)]
          · simp
          · intro T _ hT; simp [hT]
          · intro hnot; exact absurd (Finset.mem_powerset.mpr (hf_map i)) hnot
    _ = (1 / (m : ℝ)) * ∑ i : Fin m, g (f_map i) := (Finset.mul_sum _ _ _).symm

theorem pmfProb_nonneg (P : DisjointPartition α ι) (μ : PMF (Finset α))
    (E : Finset α → Prop) [DecidablePred E] :
    0 ≤ pmfProb P μ E := by
  rw [pmfProb_eq, pmfExpect_eq]
  refine Finset.sum_nonneg fun S _ => ?_
  split_ifs <;> positivity

theorem pmfProb_le_one {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    (hμ : SupportedInGround P μ) (E : Finset α → Prop) [DecidablePred E] :
    pmfProb P μ E ≤ 1 := by
  calc pmfProb P μ E
      = pmfExpect P μ (fun S => if E S then 1 else 0) := pmfProb_eq P μ E
    _ ≤ pmfExpect P μ (fun _ => 1) := pmfExpect_mono fun S _ => by split_ifs <;> norm_num
    _ = 1 := pmfExpect_const hμ 1

theorem pmfProb_mono {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    {E₁ E₂ : Finset α → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (himp : ∀ S ∈ μ.support, E₁ S → E₂ S) :
    pmfProb P μ E₁ ≤ pmfProb P μ E₂ := by
  rw [pmfProb_eq, pmfProb_eq]
  refine pmfExpect_mono_on_support fun S hS => ?_
  by_cases h1 : E₁ S
  · simp [h1, himp S hS h1]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> norm_num

theorem pmfProb_compl {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    (hμ : SupportedInGround P μ) (E : Finset α → Prop) [DecidablePred E] :
    pmfProb P μ (fun S => ¬ E S) = 1 - pmfProb P μ E := by
  have hsum : pmfProb P μ E + pmfProb P μ (fun S => ¬ E S) = 1 := by
    rw [pmfProb_eq, pmfProb_eq, ← pmfExpect_add]
    have heq : (fun S => (if E S then (1 : ℝ) else 0) + (if ¬ E S then 1 else 0)) =
        fun _ => 1 := by
      funext S
      by_cases h : E S <;> simp [h]
    rw [heq, pmfExpect_const hμ]
  linarith

theorem pmfProb_bind {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    {K : Finset α → PMF (Finset α)} (hμ : SupportedInGround P μ)
    (E : Finset α → Prop) [DecidablePred E] :
    pmfProb P (μ.bind K) E = pmfExpect P μ (fun S => pmfProb P (K S) E) :=
  pmfExpect_bind hμ _

/-- Markov's inequality for finite-support `PMF (Finset α)`: if `Z S ≥ 0` on `μ.support`, then
`c * P(Z S ≥ c) ≤ E[Z]`. -/
theorem pmfProb_markov {P : DisjointPartition α ι} {μ : PMF (Finset α)}
    {Z : Finset α → ℝ} (hZ : ∀ S ∈ μ.support, 0 ≤ Z S) (c : ℝ) :
    c * pmfProb P μ (fun S => c ≤ Z S) ≤ pmfExpect P μ Z := by
  rw [pmfProb_eq, ← pmfExpect_const_mul]
  refine pmfExpect_mono_on_support fun S hS => ?_
  by_cases h : c ≤ Z S
  · simp [h]
  · simp [h, hZ S hS]

end PMFHelpers

/-! ## Buchbinder–Feldman–Naor–Schwartz (2014) Lemma 2.2 -/

section BuchbinderLemma

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- **Buchbinder–Feldman–Naor–Schwartz (2014) Lemma 2.2** (cited at `main.tex:702, 1095`):
For any submodular function `f : Finset α → ℝ` that is nonnegative on subsets of `P.ground`,
and any distribution `μ` supported on `P.ground.powerset` such that every `x ∈ P.ground` appears
with probability at most `q` (`0 ≤ q`), we have `(1 - q) * f ∅ ≤ pmfExpect P μ f`. -/
theorem buchbinder_lemma_2_2 {P : DisjointPartition α ι} {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {μ : PMF (Finset α)} (hμ : SupportedInGround P μ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ x ∈ P.ground, pmfProb P μ (fun S => x ∈ S) ≤ q) :
    (1 - q) * f ∅ ≤ pmfExpect P μ f := by
  classical
  let prob : α → ℝ := fun x => pmfProb P μ (fun S => x ∈ S)
  let le_prob : α → α → Bool := fun a b => decide (prob b ≤ prob a)
  let L : List α := P.ground.toList.mergeSort le_prob
  have hperm : L.Perm P.ground.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList P.ground)
  have hmem_L : ∀ x, x ∈ L ↔ x ∈ P.ground := fun x => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted : L.Pairwise (fun a b => le_prob a b = true) :=
    List.pairwise_mergeSort
      (by
        intro a b c hab hbc
        simp only [le_prob, decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (by
        intro a b
        simp only [le_prob, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (prob b) (prob a)) _
  let pref : ℕ → Finset α := fun k => (L.take k).toFinset
  have hpref_sub : ∀ k, pref k ⊆ P.ground := fun k x hx => by
    have hxL : x ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp hx)
    exact (hmem_L x).mp hxL
  have hpref_zero : pref 0 = ∅ := by simp [pref]
  have hpref_len : pref L.length = P.ground := by
    ext x
    simp [pref, hmem_L]
  have hpref_succ : ∀ k (hk : k < L.length),
      pref (k + 1) = insert L[k] (pref k) ∧ L[k] ∉ pref k := by
    intro k hk
    have htake : L.take (k + 1) = L.take k ++ [L[k]] := List.take_succ_eq_append_getElem hk
    refine ⟨?_, ?_⟩
    · ext x
      simp only [pref, htake, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
      tauto
    · intro hmem
      have hmem' : L[k] ∈ L.take k := List.mem_toFinset.mp hmem
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem'
      rw [List.length_take, Nat.min_eq_left hk.le] at hj
      rw [List.getElem_take] at hjeq
      have hjk : j = k := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨j, hj.trans hk⟩) (a₂ := ⟨k, hk⟩) hjeq |> Fin.mk.inj
      omega
  have hpoint : ∀ S ∈ P.ground.powerset,
      ∑ k ∈ Finset.range L.length,
        (if h : k < L.length then
          (if L[k] ∈ S then (1 : ℝ) else 0) * (f (pref (k + 1)) - f (pref k))
        else 0) ≤ f S - f ∅ := by
    intro S hS_pow
    have hS : S ⊆ P.ground := Finset.mem_powerset.mp hS_pow
    have htele : ∀ m ≤ L.length,
        ∑ k ∈ Finset.range m,
          (if h : k < L.length then
            (if L[k] ∈ S then (1 : ℝ) else 0) * (f (pref (k + 1)) - f (pref k))
          else 0) ≤ f (S ∩ pref m) - f ∅ := by
      intro m hm
      induction m with
      | zero => simp [hpref_zero]
      | succ m ih =>
        have hmlt : m < L.length := Nat.lt_of_succ_le hm
        rw [Finset.sum_range_succ]
        simp only [hmlt, ↓reduceDIte]
        have hih := ih hmlt.le
        obtain ⟨hins, hnot⟩ := hpref_succ m hmlt
        by_cases hmemS : L[m] ∈ S
        · have hinter : S ∩ pref (m + 1) = insert L[m] (S ∩ pref m) := by
            rw [hins]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, rfl | hx⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxS, hx⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hmemS, Or.inl rfl⟩
              · exact ⟨h1, Or.inr h2⟩
          have hsub_le := hf.marginalGain_le L[m] (Finset.inter_subset_right (s₁ := S)) hnot
          dsimp only [marginalGain] at hsub_le
          rw [hinter, hins]
          simp only [hmemS, ↓reduceIte, one_mul]
          linarith
        · have hinter : S ∩ pref (m + 1) = S ∩ pref m := by
            rw [hins]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, rfl | hx⟩
              · exact absurd hxS hmemS
              · exact ⟨hxS, hx⟩
            · rintro ⟨h1, h2⟩
              exact ⟨h1, Or.inr h2⟩
          rw [hinter]
          simp only [hmemS, ↓reduceIte, zero_mul, add_zero]
          exact hih
    have hfinal := htele L.length le_rfl
    rwa [hpref_len, Finset.inter_eq_left.mpr hS] at hfinal
  have hexp_le := pmfExpect_mono (μ := μ) hpoint
  rw [pmfExpect_sub, pmfExpect_const hμ, pmfExpect_sum] at hexp_le
  let p_seq : ℕ → ℝ := fun k => if h : k < L.length then prob L[k] else 0
  have hlhs_eq :
      (∑ k ∈ Finset.range L.length,
        pmfExpect P μ (fun S =>
          if h : k < L.length then
            (if L[k] ∈ S then (1 : ℝ) else 0) * (f (pref (k + 1)) - f (pref k))
          else 0)) =
        ∑ k ∈ Finset.range L.length, p_seq k * (f (pref (k + 1)) - f (pref k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < L.length := Finset.mem_range.mp hk
    simp only [hklt, ↓reduceDIte, p_seq]
    have hcomm :
        (fun S : Finset α =>
          (if L[k] ∈ S then (1 : ℝ) else 0) * (f (pref (k + 1)) - f (pref k))) =
        (fun S : Finset α =>
          (f (pref (k + 1)) - f (pref k)) * (if L[k] ∈ S then (1 : ℝ) else 0)) := by
      funext S; ring
    rw [hcomm, pmfExpect_const_mul]
    dsimp only [prob]
    rw [pmfProb_eq]
    ring
  rw [hlhs_eq] at hexp_le
  have hsbp :
      ∑ k ∈ Finset.range L.length, p_seq k * (f (pref (k + 1)) - f (pref k)) =
        (p_seq L.length * f (pref L.length) - p_seq 0 * f (pref 0)) +
          ∑ k ∈ Finset.range L.length, (p_seq k - p_seq (k + 1)) * f (pref (k + 1)) := by
    rw [← Finset.sum_range_sub (fun k => p_seq k * f (pref k)) L.length, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hnonneg_tail :
      0 ≤ ∑ k ∈ Finset.range L.length, (p_seq k - p_seq (k + 1)) * f (pref (k + 1)) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hklt : k < L.length := Finset.mem_range.mp hk
    have hfpos : 0 ≤ f (pref (k + 1)) := hf_nonneg _ (hpref_sub (k + 1))
    have hdiff : 0 ≤ p_seq k - p_seq (k + 1) := by
      dsimp only [p_seq]
      simp only [hklt, ↓reduceDIte]
      by_cases hsucc : k + 1 < L.length
      · simp only [hsucc, ↓reduceDIte]
        have hp := List.pairwise_iff_getElem.mp hsorted k (k + 1) hklt hsucc (Nat.lt_succ_self k)
        simp only [le_prob, decide_eq_true_eq] at hp
        linarith
      · simp only [hsucc, ↓reduceDIte]
        have hprob0 : 0 ≤ prob L[k] := pmfProb_nonneg P μ _
        linarith
    exact mul_nonneg hdiff hfpos
  have hp_len : p_seq L.length = 0 := by simp [p_seq]
  have hp_zero : p_seq 0 ≤ q := by
    by_cases h0 : 0 < L.length
    · simp only [p_seq, h0, ↓reduceDIte]
      exact hq L[0] ((hmem_L L[0]).mp (List.getElem_mem h0))
    · simp only [p_seq, h0, ↓reduceDIte]
      exact hq0
  rw [hsbp, hp_len, zero_mul, zero_sub, hpref_zero] at hexp_le
  have hf0 : 0 ≤ f ∅ := hf_nonneg ∅ (Finset.empty_subset _)
  nlinarith

/-- Union form of **Buchbinder–Feldman–Naor–Schwartz (2014) Lemma 2.2** (`main.tex:702-705,
1095-1098`): if `OPT ⊆ P.ground` and every `x ∈ P.ground` appears in `S ~ μ` with probability
at most `q`, then `(1 - q) * f OPT ≤ E[f (S ∪ OPT)]`. -/
theorem buchbinder_lemma_2_2_union {P : DisjointPartition α ι} {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {μ : PMF (Finset α)} (hμ : SupportedInGround P μ)
    {OPT : Finset α} (hOPT : OPT ⊆ P.ground)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ x ∈ P.ground, pmfProb P μ (fun S => x ∈ S) ≤ q) :
    (1 - q) * f OPT ≤ pmfExpect P μ (fun S => f (S ∪ OPT)) := by
  have hsub : IsSubmodular (fun S => f (OPT ∪ S)) := isSubmodular_union_left hf OPT
  have hnn : ∀ S ⊆ P.ground, 0 ≤ f (OPT ∪ S) := fun S hS =>
    hf_nonneg (OPT ∪ S) (Finset.union_subset hOPT hS)
  have h := buchbinder_lemma_2_2 hsub hnn hμ hq0 hq
  simpa only [Finset.union_empty, Finset.empty_union, Finset.union_comm OPT] using h

end BuchbinderLemma

end Papers.arxiv_2601_11755
