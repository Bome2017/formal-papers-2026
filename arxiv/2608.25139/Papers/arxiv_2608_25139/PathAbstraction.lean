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

public import Papers.arxiv_2608_25139.Submatrix

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Path Abstraction, Well-Definedness, and Monotonic Absorption

Formalization of Sections 3 ("Path Abstraction") and 4 ("Correctness Properties") of Hartmanns
and Modderman, "Path Abstraction for Markov Reward Models" (`arXiv:2608.25139`), including
self-contained proofs of the underlying Markov-chain results cited from Hartmanns–Modderman (2025).

## Main definitions

* `abstrProb`, `MarkovChain.pathAbstr`: path abstraction for Markov chains.
* `abstrReward`, `MRM.pathAbstr`: path abstraction for Markov reward models.
* `MarkovChain.IsIsolated`: isolated states (Remark after Theorem 4).

## Main results

* `abstrProb_isMarkovChain`: well-definedness of Markov chain path abstraction.
* `pathAbstr_well_defined`: Theorem 3, proving that `abstr(A, ℳ)`
  satisfies all MRM axioms.
* `probMass_redPreimage_eq_zero_of_not_kept`: Lemma 1.
* `MarkovChain.pathAbstr_monab`: monotonic absorption for Markov chains.
* `MRM.pathAbstr_monab`: Theorem 4, proving
  `abstr(B, abstr(A, ℳ)) = abstr(B, ℳ)` for all `A ⊆ B ⊆ S`.
* `MRM.pathAbstr_insert_isolated`: invariance of path abstraction under adding/removing isolated
  states (Remark after Theorem 4).
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_25139

section PathAbstractionDefs

variable {S : Type*} [Fintype S]

/-- Path-abstracted transition probability function `P'`. -/
noncomputable def abstrProb (M : MarkovChain S) (A : Set S) (x : List S) : ℝ :=
  by classical exact
    if x.length = 1 then 1
    else if 2 ≤ x.length ∧ x ∈ (letterLang (M.keptStates A))∗ then
      M.probMass (redPreimage A {x})
    else 0

/-- Path-abstracted reward function `R'`. -/
noncomputable def abstrReward (ℳ : MRM S) (A : Set S) (x : List S) : ℝ :=
  by classical exact
    if 1 < x.length ∧ 0 < abstrProb ℳ.toMarkovChain A x then
      (abstrProb ℳ.toMarkovChain A x)⁻¹ *
        ∑' y : {w : List S // w ∈ prefixMin (redPreimage A {x})}, ℳ.prob y.1 * ℳ.reward y.1
    else 0

@[simp]
theorem abstrProb_nil (M : MarkovChain S) (A : Set S) : abstrProb M A [] = 0 := by
  rw [abstrProb]
  simp

@[simp]
theorem abstrProb_singleton (M : MarkovChain S) (A : Set S) (s : S) :
    abstrProb M A [s] = 1 := by
  rw [abstrProb]
  simp

theorem abstrProb_of_kept (M : MarkovChain S) (A : Set S) {x : List S}
    (h2 : 2 ≤ x.length) (hkept : x ∈ (letterLang (M.keptStates A))∗) :
    abstrProb M A x = M.probMass (redPreimage A {x}) := by
  rw [abstrProb]
  have hne1 : x.length ≠ 1 := by omega
  simp only [hne1, ↓reduceIte, h2, hkept, and_self]

theorem abstrProb_of_not_kept (M : MarkovChain S) (A : Set S) {x : List S}
    (h2 : 2 ≤ x.length) (hnot : x ∉ (letterLang (M.keptStates A))∗) :
    abstrProb M A x = 0 := by
  rw [abstrProb]
  have hne1 : x.length ≠ 1 := by omega
  simp only [hne1, ↓reduceIte, h2, hnot, and_false]

theorem abstrProb_nonneg (M : MarkovChain S) (A : Set S) (x : List S) :
    0 ≤ abstrProb M A x := by
  rw [abstrProb]
  split_ifs
  · exact zero_le_one
  · exact M.probMass_nonneg _
  · exact le_rfl

theorem abstrProb_le_one (M : MarkovChain S) (A : Set S) (x : List S) :
    abstrProb M A x ≤ 1 := by
  rw [abstrProb]
  split_ifs with h1 h2
  · exact le_rfl
  · cases x with
    | nil => simp at h2
    | cons s t =>
      refine M.probMass_le_one_of_startsWith s fun w hw ↦ ?_
      obtain ⟨_, h1', v, _, hv⟩ := prefixMin_redPreimage_le_left A s t hw
      have h1'' : _ = [s] := h1'
      subst h1''
      have hweq : w = s :: v := by simpa using hv.symm
      simp [hweq]
  · exact zero_le_one

theorem kept_of_abstrProb_pos {M : MarkovChain S} {A : Set S} {x : List S}
    (h2 : 2 ≤ x.length) (hpos : 0 < abstrProb M A x) :
    x ∈ (letterLang (M.keptStates A))∗ := by
  by_contra hnot
  rw [abstrProb_of_not_kept M A h2 hnot] at hpos
  exact lt_irrefl 0 hpos

theorem abstrReward_of_pos (ℳ : MRM S) (A : Set S) {x : List S}
    (h1 : 1 < x.length) (hpos : 0 < abstrProb ℳ.toMarkovChain A x) :
    abstrReward ℳ A x =
      (abstrProb ℳ.toMarkovChain A x)⁻¹ *
        ∑' y : {w : List S // w ∈ prefixMin (redPreimage A {x})}, ℳ.prob y.1 * ℳ.reward y.1 := by
  rw [abstrReward]
  simp only [h1, hpos, and_self, ↓reduceIte]

theorem abstrReward_of_not_pos (ℳ : MRM S) (A : Set S) {x : List S}
    (h : ¬(1 < x.length ∧ 0 < abstrProb ℳ.toMarkovChain A x)) :
    abstrReward ℳ A x = 0 := by
  rw [abstrReward]
  simp only [h, ↓reduceIte]

@[simp]
theorem abstrReward_singleton (ℳ : MRM S) (A : Set S) (s : S) :
    abstrReward ℳ A [s] = 0 :=
  abstrReward_of_not_pos ℳ A (by simp)

theorem abstrReward_of_prob_eq_zero (ℳ : MRM S) (A : Set S) {x : List S}
    (h0 : abstrProb ℳ.toMarkovChain A x = 0) :
    abstrReward ℳ A x = 0 :=
  abstrReward_of_not_pos ℳ A (by simp [h0])

theorem abstrProb_mul_abstrReward (ℳ : MRM S) (A : Set S) {x : List S}
    (h2 : 2 ≤ x.length) (hkept : x ∈ (letterLang (ℳ.toMarkovChain.keptStates A))∗) :
    abstrProb ℳ.toMarkovChain A x * abstrReward ℳ A x =
      ∑' y : {w : List S // w ∈ prefixMin (redPreimage A {x})}, ℳ.prob y.1 * ℳ.reward y.1 := by
  by_cases hpos : 0 < abstrProb ℳ.toMarkovChain A x
  · rw [abstrReward_of_pos ℳ A (by omega) hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · have h0 : abstrProb ℳ.toMarkovChain A x = 0 :=
      le_antisymm (not_lt.mp hpos) (abstrProb_nonneg _ _ _)
    rw [h0, zero_mul]
    rw [abstrProb_of_kept ℳ.toMarkovChain A h2 hkept] at h0
    have hall := (ℳ.toMarkovChain.probMass_eq_zero_iff (redPreimage A {x})).mp h0
    have hz : ∀ y : {w : List S // w ∈ prefixMin (redPreimage A {x})},
        ℳ.prob y.1 * ℳ.reward y.1 = 0 := fun y ↦ by rw [hall y.1 y.2, zero_mul]
    simp_rw [hz]
    exact tsum_zero.symm

end PathAbstractionDefs

section WellDefinedness

variable {S : Type*} [Fintype S]

/-- Row-substochasticity of `abstrProb M A` on 2-state sequences. -/
theorem sum_abstrProb_pair_le_one (M : MarkovChain S) (A : Set S) (s : S) :
    ∑ t : S, abstrProb M A [s, t] ≤ 1 := by
  classical
  by_cases hsK : s ∈ M.keptStates A
  · by_cases hsA : s ∈ A
    · have hterm : ∀ t : S, abstrProb M A [s, t] =
          if t ∉ A then M.probMass ({[s]} * (letterLang A)∗ * {[t]}) else 0 := by
        intro t
        by_cases htA : t ∈ A
        · simp only [htA, not_true_eq_false, ↓reduceIte]
          by_cases htK : t ∈ M.keptStates A
          · rw [abstrProb_of_kept M A (by simp) (mem_kstar_letterLang.mpr fun a ha ↦ by
              rcases List.mem_cons.mp ha with rfl | ha
              · exact hsK
              · rcases List.mem_singleton.mp ha with rfl; exact htK)]
            rw [M.probMass_eq_tsum, (prefixMin_redPreimage_pair A s t).1 ⟨hsA, htA⟩]
            have hz : ∀ y : {w : List S // w ∈ (0 : Language S)}, M.prob y.1 = 0 := fun y ↦ y.2.elim
            simp_rw [hz]
            exact tsum_zero
          · rw [abstrProb_of_not_kept M A (by simp) (fun h ↦ htK (mem_kstar_letterLang.mp h t
              (by simp)))]
        · have htK : t ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl htA)
          simp only [htA, not_false_eq_true, ↓reduceIte]
          rw [abstrProb_of_kept M A (by simp) (mem_kstar_letterLang.mpr fun a ha ↦ by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hsK
            · rcases List.mem_singleton.mp ha with rfl; exact htK)]
          rw [M.probMass_eq_tsum, (prefixMin_redPreimage_pair A s t).2.1 ⟨hsA, htA⟩,
            M.probMass_eq_tsum_of_isPrefixFree (L := {[s]} * (letterLang A)∗ * {[t]})
              (isPrefixFree_singleton_kstar_singleton htA)]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      let L : Language S := {[s]} * (letterLang A)∗ * letterLang Aᶜ
      have hL_pf : InformationTheory.IsPrefixFree L :=
        isPrefixFree_singleton_kstar_letterLang (Set.Subset.rfl : Aᶜ ⊆ Aᶜ)
      have hL_le : M.probMass L ≤ 1 := by
        refine M.probMass_le_one_of_startsWith s fun w hw ↦ ?_
        have hwL := prefixMin_le L hw
        rcases Language.mem_mul.mp hwL with ⟨_, ⟨_, h1, _, _, rfl⟩, _, _, rfl⟩
        have h1' : _ = [s] := h1
        subst h1'
        rfl
      let e : (t : {t : S // t ∉ A}) ×
          {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t.1]}} ≃
          {w : List S // w ∈ L} :=
        Equiv.ofBijective
          (fun p ↦ ⟨p.2.1, by
            rcases Language.mem_mul.mp p.2.2 with ⟨u, hu, v, hv, huv⟩
            have hv' : v = [p.1.1] := hv
            subst hv'
            exact Language.mem_mul.mpr ⟨u, hu, [p.1.1], mem_letterLang.mpr ⟨p.1.1, p.1.2, rfl⟩,
              huv⟩⟩)
          (by
            constructor
            · rintro ⟨⟨t₁, _⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨t₂, _⟩, ⟨w₂, hw₂⟩⟩ h
              simp only [Subtype.mk.injEq] at h
              subst h
              rcases Language.mem_mul.mp hw₁ with ⟨u₁, _, _, h1, heq1⟩
              rcases Language.mem_mul.mp hw₂ with ⟨u₂, _, _, h2, heq2⟩
              have h1' : _ = [t₁] := h1
              have h2' : _ = [t₂] := h2
              subst h1' h2'
              have ht12 : [t₁] = [t₂] := List.append_inj_right' (heq1.trans heq2.symm) rfl
              cases ht12
              rfl
            · rintro ⟨w, hw⟩
              rcases Language.mem_mul.mp hw with ⟨u, hu, v, hv, rfl⟩
              rcases mem_letterLang.mp hv with ⟨t, ht, rfl⟩
              exact ⟨⟨⟨t, ht⟩, ⟨u ++ [t], Language.mem_mul.mpr ⟨u, hu, [t], rfl, rfl⟩⟩⟩, rfl⟩)
      have hsum_L : ∑ t ∈ Finset.univ.filter (fun t : S ↦ t ∉ A),
          M.probMass ({[s]} * (letterLang A)∗ * {[t]}) = M.probMass L := by
        have he_val : ∀ (t : {t : S // t ∉ A})
            (w : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t.1]}}),
            (e ⟨t, w⟩).1 = w.1 := fun _ _ ↦ rfl
        have hsum_e : Summable (fun p : (t : {t : S // t ∉ A}) ×
            {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t.1]}} ↦
            M.prob (e p).1) :=
          (M.summable_prob_of_isPrefixFree hL_pf).comp_injective e.injective
        calc ∑ t ∈ Finset.univ.filter (fun t : S ↦ t ∉ A),
                M.probMass ({[s]} * (letterLang A)∗ * {[t]})
            = ∑ t : {t : S // t ∉ A}, M.probMass ({[s]} * (letterLang A)∗ * {[t.1]}) := by
              rw [Finset.sum_subtype (Finset.univ.filter (fun t : S ↦ t ∉ A))
                (p := fun t ↦ t ∉ A) (fun x ↦ by simp)]
          _ = ∑ t : {t : S // t ∉ A},
                ∑' w : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t.1]}},
                  M.prob (e ⟨t, w⟩).1 := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [M.probMass_eq_tsum_of_isPrefixFree (L := {[s]} * (letterLang A)∗ * {[t.1]})
                (isPrefixFree_singleton_kstar_singleton t.2)]
              exact tsum_congr fun w ↦ (congrArg M.prob (he_val t w)).symm
          _ = ∑' t : {t : S // t ∉ A},
                ∑' w : {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t.1]}},
                  M.prob (e ⟨t, w⟩).1 := (tsum_fintype _).symm
          _ = ∑' p : (t : {t : S // t ∉ A}) ×
                {w : List S // w ∈ ({[s]} : Language S) * (letterLang A)∗ * {[t.1]}},
                  M.prob (e p).1 :=
              (hsum_e.tsum_sigma' (fun t ↦
                (M.summable_prob_of_isPrefixFree
                  (isPrefixFree_singleton_kstar_singleton t.2)).congr
                  (fun w ↦ by rw [he_val]))).symm
          _ = ∑' w : {w : List S // w ∈ L}, M.prob w.1 := e.tsum_eq (fun w ↦ M.prob w.1)
          _ = M.probMass L := (M.probMass_eq_tsum_of_isPrefixFree (L := L) hL_pf).symm
      linarith
    · calc ∑ t : S, abstrProb M A [s, t]
          ≤ ∑ t : S, M.prob [s, t] := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            by_cases htK : t ∈ M.keptStates A
            · rw [abstrProb_of_kept M A (by simp) (mem_kstar_letterLang.mpr fun a ha ↦ by
                rcases List.mem_cons.mp ha with rfl | ha
                · exact hsK
                · rcases List.mem_singleton.mp ha with rfl; exact htK)]
              have hpm : prefixMin (redPreimage A {[s, t]}) = {[s, t]} := by
                by_cases htA : t ∈ A
                · exact (prefixMin_redPreimage_pair A s t).2.2.1 ⟨hsA, htA⟩
                · exact (prefixMin_redPreimage_pair A s t).2.2.2 ⟨hsA, htA⟩
              have heq : M.probMass (redPreimage A {[s, t]}) = M.prob [s, t] := by
                rw [M.probMass_eq_tsum, hpm, ← prefixMin_singleton [s, t], ← M.probMass_eq_tsum,
                  M.probMass_singleton]
              exact heq.le
            · rw [abstrProb_of_not_kept M A (by simp) (fun h ↦ htK (mem_kstar_letterLang.mp h t
                (by simp)))]
              exact M.prob_nonneg [s, t]
        _ ≤ 1 := M.sum_prob_pair_le_one s
  · have hz : ∀ t : S, abstrProb M A [s, t] = 0 := fun t ↦
      abstrProb_of_not_kept M A (by simp) (fun h ↦ hsK (mem_kstar_letterLang.mp h s (by simp)))
    simp [hz]

/-- Multiplicativity of `abstrProb M A`: `P'(xsy) = P'(xs) P'(sy)`. -/
theorem abstrProb_mul (M : MarkovChain S) (A : Set S) (x y : List S) (s : S) :
    abstrProb M A (x ++ s :: y) = abstrProb M A (x ++ [s]) * abstrProb M A (s :: y) := by
  cases x with
  | nil => simp
  | cons a x' =>
    cases y with
    | nil => simp
    | cons b y' =>
      have hlen_all : 2 ≤ ((a :: x') ++ s :: b :: y').length := by simp; omega
      have hlen_l : 2 ≤ ((a :: x') ++ [s]).length := by simp
      have hlen_r : 2 ≤ (s :: b :: y').length := by simp
      have hkept_iff :
          ((a :: x') ++ s :: b :: y') ∈ (letterLang (M.keptStates A))∗ ↔
            ((a :: x') ++ [s]) ∈ (letterLang (M.keptStates A))∗ ∧
              (s :: b :: y') ∈ (letterLang (M.keptStates A))∗ := by
        simp only [mem_kstar_letterLang, List.mem_append, List.mem_cons]
        constructor
        · intro h
          refine ⟨fun c hc ↦ h c ?_, fun c hc ↦ h c ?_⟩
          · rcases hc with hc | hc
            · exact Or.inl hc
            · rcases hc with rfl | hnil
              · exact Or.inr (Or.inl rfl)
              · exact absurd hnil (List.not_mem_nil)
          · exact Or.inr hc
        · rintro ⟨hl, hr⟩ c hc
          rcases hc with hc | hc
          · exact hl c (Or.inl hc)
          · exact hr c hc
      by_cases hkept : ((a :: x') ++ s :: b :: y') ∈ (letterLang (M.keptStates A))∗
      · obtain ⟨hkl, hkr⟩ := hkept_iff.mp hkept
        rw [abstrProb_of_kept M A hlen_all hkept, abstrProb_of_kept M A hlen_l hkl,
          abstrProb_of_kept M A hlen_r hkr, M.probMass_eq_tsum, M.probMass_eq_tsum,
          M.probMass_eq_tsum]
        rw [← (pathConcatEquiv A (a :: x') (b :: y') s).tsum_eq]
        have hfactor : ∀ p :
            {u : List S // u ∈ prefixMin (redPreimage A {(a :: x') ++ [s]})} ×
              {v : List S // v ∈ prefixMin (redPreimage A {s :: b :: y'})},
            M.prob (pathConcatEquiv A (a :: x') (b :: y') s p).1 =
              M.prob p.1.1 * M.prob p.2.1 := by
          rintro ⟨u, v⟩
          rw [pathConcatEquiv_apply]
          obtain ⟨u', _, _, h1, hu'⟩ := prefixMin_redPreimage_le_right A (a :: x') s u.2
          have h1' : _ = [s] := h1
          subst h1'
          obtain ⟨_, h2, v', _, hv'⟩ := prefixMin_redPreimage_le_left A s (b :: y') v.2
          have h2' : _ = [s] := h2
          subst h2'
          have hueq : u.1 = u' ++ [s] := hu'.symm
          have hveq : v.1 = s :: v' := by simpa using hv'.symm
          rw [hueq, hveq, List.tail_cons, List.append_assoc]
          exact M.prob_mul u' v' s
        simp_rw [hfactor]
        have h1 := M.summable_prob_prefixMin (redPreimage A {(a :: x') ++ [s]})
        have h2 := M.summable_prob_prefixMin (redPreimage A {s :: b :: y'})
        exact (h1.tsum_mul_tsum h2
          (h1.mul_of_nonneg h2 (fun _ ↦ M.prob_nonneg _) (fun _ ↦ M.prob_nonneg _))).symm
      · rw [abstrProb_of_not_kept M A hlen_all hkept]
        by_cases hkl : ((a :: x') ++ [s]) ∈ (letterLang (M.keptStates A))∗
        · have hkr : (s :: b :: y') ∉ (letterLang (M.keptStates A))∗ :=
            fun hkr ↦ hkept (hkept_iff.mpr ⟨hkl, hkr⟩)
          rw [abstrProb_of_not_kept M A hlen_r hkr, mul_zero]
        · rw [abstrProb_of_not_kept M A hlen_l hkl, zero_mul]

/-- Well-definedness of Markov chain path abstraction ([HM25, Lemma 2]). -/
theorem abstrProb_isMarkovChain (M : MarkovChain S) (A : Set S) :
    abstrProb M A [] = 0 ∧
    (∀ x, 0 ≤ abstrProb M A x) ∧
    (∀ x, abstrProb M A x ≤ 1) ∧
    (∀ s, abstrProb M A [s] = 1) ∧
    (∀ s, ∑ t : S, abstrProb M A [s, t] ≤ 1) ∧
    (∀ (x y : List S) (s : S),
      abstrProb M A (x ++ s :: y) = abstrProb M A (x ++ [s]) * abstrProb M A (s :: y)) :=
  ⟨abstrProb_nil M A, abstrProb_nonneg M A, abstrProb_le_one M A, abstrProb_singleton M A,
    sum_abstrProb_pair_le_one M A, abstrProb_mul M A⟩

/-- The path-abstracted Markov chain `abstr(A, M)`. -/
noncomputable def MarkovChain.pathAbstr (M : MarkovChain S) (A : Set S) : MarkovChain S where
  init := M.init
  prob := abstrProb M A
  prob_nil := abstrProb_nil M A
  prob_nonneg := abstrProb_nonneg M A
  prob_le_one := abstrProb_le_one M A
  prob_singleton := abstrProb_singleton M A
  sum_prob_pair_le_one := sum_abstrProb_pair_le_one M A
  prob_mul := abstrProb_mul M A

@[simp]
theorem MarkovChain.pathAbstr_init (M : MarkovChain S) (A : Set S) :
    (M.pathAbstr A).init = M.init := by
  rw [pathAbstr]

@[simp]
theorem MarkovChain.pathAbstr_prob (M : MarkovChain S) (A : Set S) (x : List S) :
    (M.pathAbstr A).prob x = abstrProb M A x := by
  rw [pathAbstr]

/-- **Theorem 3**: for any MRM `ℳ` and `A ⊆ S`, the path-abstracted
probability and reward functions `(abstrProb M A, abstrReward ℳ A)` satisfy all axioms of an MRM. -/
theorem pathAbstr_well_defined (ℳ : MRM S) (A : Set S) :
    (∀ s, abstrReward ℳ A [s] = 0) ∧
    (∀ x, abstrProb ℳ.toMarkovChain A x = 0 → abstrReward ℳ A x = 0) ∧
    (∀ (x y : List S) (s : S), 0 < abstrProb ℳ.toMarkovChain A (x ++ s :: y) →
      abstrReward ℳ A (x ++ s :: y) =
        abstrReward ℳ A (x ++ [s]) + abstrReward ℳ A (s :: y)) := by
  refine ⟨abstrReward_singleton ℳ A, fun _ h0 ↦ abstrReward_of_prob_eq_zero ℳ A h0, ?_⟩
  intro x y s hpos
  cases x with
  | nil => simp
  | cons a x' =>
    cases y with
    | nil => simp
    | cons b y' =>
      set M := ℳ.toMarkovChain
      have hlen_all : 2 ≤ ((a :: x') ++ s :: b :: y').length := by simp; omega
      have hlen_l : 2 ≤ ((a :: x') ++ [s]).length := by simp
      have hlen_r : 2 ≤ (s :: b :: y').length := by simp
      have hmul : abstrProb M A ((a :: x') ++ s :: b :: y') =
          abstrProb M A ((a :: x') ++ [s]) * abstrProb M A (s :: b :: y') :=
        abstrProb_mul M A (a :: x') (b :: y') s
      have hpos_l : 0 < abstrProb M A ((a :: x') ++ [s]) :=
        pos_of_mul_pos_left (hmul ▸ hpos) (abstrProb_nonneg M A _)
      have hpos_r : 0 < abstrProb M A (s :: b :: y') :=
        pos_of_mul_pos_right (hmul ▸ hpos) (abstrProb_nonneg M A _)
      have hkept_l := kept_of_abstrProb_pos hlen_l hpos_l
      have hkept_r := kept_of_abstrProb_pos hlen_r hpos_r
      have hPl : abstrProb M A ((a :: x') ++ [s]) =
          ∑' u : {w : List S // w ∈ prefixMin (redPreimage A {(a :: x') ++ [s]})}, ℳ.prob u.1 := by
        rw [abstrProb_of_kept M A hlen_l hkept_l, M.probMass_eq_tsum]
      have hPr : abstrProb M A (s :: b :: y') =
          ∑' v : {w : List S // w ∈ prefixMin (redPreimage A {s :: b :: y'})}, ℳ.prob v.1 := by
        rw [abstrProb_of_kept M A hlen_r hkept_r, M.probMass_eq_tsum]
      rw [abstrReward_of_pos ℳ A (by omega) hpos,
        ← (pathConcatEquiv A (a :: x') (b :: y') s).tsum_eq]
      have hsplit : ∀ p :
          {u : List S // u ∈ prefixMin (redPreimage A {(a :: x') ++ [s]})} ×
            {v : List S // v ∈ prefixMin (redPreimage A {s :: b :: y'})},
          ℳ.prob (pathConcatEquiv A (a :: x') (b :: y') s p).1 *
              ℳ.reward (pathConcatEquiv A (a :: x') (b :: y') s p).1 =
            (ℳ.prob p.1.1 * ℳ.reward p.1.1) * ℳ.prob p.2.1 +
              ℳ.prob p.1.1 * (ℳ.prob p.2.1 * ℳ.reward p.2.1) := by
        rintro ⟨u, v⟩
        rw [pathConcatEquiv_apply]
        obtain ⟨u', _, _, h1, hu'⟩ := prefixMin_redPreimage_le_right A (a :: x') s u.2
        have h1' : _ = [s] := h1
        subst h1'
        obtain ⟨_, h2, v', _, hv'⟩ := prefixMin_redPreimage_le_left A s (b :: y') v.2
        have h2' : _ = [s] := h2
        subst h2'
        have hueq : u.1 = u' ++ [s] := hu'.symm
        have hveq : v.1 = s :: v' := by simpa using hv'.symm
        have hpmul : ℳ.prob (u.1 ++ v.1.tail) = ℳ.prob u.1 * ℳ.prob v.1 := by
          rw [hueq, hveq, List.tail_cons, List.append_assoc]
          exact ℳ.prob_mul u' v' s
        by_cases hpuv : 0 < ℳ.prob (u.1 ++ v.1.tail)
        · have hradd : ℳ.reward (u.1 ++ v.1.tail) = ℳ.reward u.1 + ℳ.reward v.1 := by
            rw [hueq, hveq, List.tail_cons, List.append_assoc] at hpuv ⊢
            exact ℳ.reward_add u' v' s hpuv
          rw [hpmul, hradd]
          ring
        · have h0 : ℳ.prob (u.1 ++ v.1.tail) = 0 :=
            le_antisymm (not_lt.mp hpuv) (ℳ.prob_nonneg _)
          rw [h0, zero_mul]
          rw [h0] at hpmul
          rcases mul_eq_zero.mp hpmul.symm with hpu | hpv
          · simp [hpu]
          · simp [hpv]
      simp_rw [hsplit]
      have hs_pl := M.summable_prob_prefixMin (redPreimage A {(a :: x') ++ [s]})
      have hs_pr := M.summable_prob_prefixMin (redPreimage A {s :: b :: y'})
      have hs_rl := ℳ.summable_prob_mul_reward_prefixMin_redPreimage A hlen_l
      have hs_rr := ℳ.summable_prob_mul_reward_prefixMin_redPreimage A hlen_r
      have hs_abs_rl := ℳ.summable_prob_mul_abs_reward_prefixMin_redPreimage A hlen_l
      have hs_abs_rr := ℳ.summable_prob_mul_abs_reward_prefixMin_redPreimage A hlen_r
      have hs_prod1 : Summable (fun p :
          {u : List S // u ∈ prefixMin (redPreimage A {(a :: x') ++ [s]})} ×
            {v : List S // v ∈ prefixMin (redPreimage A {s :: b :: y'})} ↦
          (ℳ.prob p.1.1 * ℳ.reward p.1.1) * ℳ.prob p.2.1) := by
        refine Summable.of_abs ?_
        have hnn := hs_abs_rl.mul_of_nonneg hs_pr (fun _ ↦ abs_nonneg _) (fun _ ↦ ℳ.prob_nonneg _)
        exact hnn.congr fun p ↦ by
          symm
          rw [abs_mul, abs_of_nonneg (ℳ.prob_nonneg p.2.1)]
      have hs_prod2 : Summable (fun p :
          {u : List S // u ∈ prefixMin (redPreimage A {(a :: x') ++ [s]})} ×
            {v : List S // v ∈ prefixMin (redPreimage A {s :: b :: y'})} ↦
          ℳ.prob p.1.1 * (ℳ.prob p.2.1 * ℳ.reward p.2.1)) := by
        refine Summable.of_abs ?_
        have hnn := hs_pl.mul_of_nonneg hs_abs_rr (fun _ ↦ ℳ.prob_nonneg _) (fun _ ↦ abs_nonneg _)
        exact hnn.congr fun p ↦ by
          symm
          rw [abs_mul, abs_of_nonneg (ℳ.prob_nonneg p.1.1)]
      rw [Summable.tsum_add hs_prod1 hs_prod2,
        ← hs_rl.tsum_mul_tsum hs_pr hs_prod1, ← hs_pl.tsum_mul_tsum hs_rr hs_prod2,
        ← hPl, ← hPr, hmul,
        abstrReward_of_pos ℳ A (by omega) hpos_l, abstrReward_of_pos ℳ A (by omega) hpos_r]
      dsimp only [M] at hpos_l hpos_r ⊢
      field_simp [hpos_l.ne', hpos_r.ne']

/-- The path-abstracted Markov reward model `abstr(A, ℳ)`. -/
noncomputable def MRM.pathAbstr (ℳ : MRM S) (A : Set S) : MRM S where
  toMarkovChain := ℳ.toMarkovChain.pathAbstr A
  reward := abstrReward ℳ A
  reward_singleton := (pathAbstr_well_defined ℳ A).1
  reward_of_prob_eq_zero := (pathAbstr_well_defined ℳ A).2.1
  reward_add := (pathAbstr_well_defined ℳ A).2.2

@[simp]
theorem MRM.pathAbstr_toMarkovChain (ℳ : MRM S) (A : Set S) :
    (ℳ.pathAbstr A).toMarkovChain = ℳ.toMarkovChain.pathAbstr A := by
  rw [pathAbstr]

theorem MRM.pathAbstr_prob (ℳ : MRM S) (A : Set S) (x : List S) :
    (ℳ.pathAbstr A).prob x = abstrProb ℳ.toMarkovChain A x := by
  rw [pathAbstr]; rfl

@[simp]
theorem MRM.pathAbstr_reward (ℳ : MRM S) (A : Set S) (x : List S) :
    (ℳ.pathAbstr A).reward x = abstrReward ℳ A x := by
  rw [pathAbstr]

end WellDefinedness

section MonotonicAbsorption

variable {S : Type*} [Fintype S]

/-- **Lemma 1**: if `A ⊆ B ⊆ S`, `x ∈ (S \ (B \ inp(M, B)))*`,
`y ∈ (red(B)⁻¹(x))_⊥`, `red(A, y) = y`, and `y ∉ (S \ (A \ inp(M, A)))*`, then
`P(red(A)⁻¹(y)) = 0`. -/
theorem probMass_redPreimage_eq_zero_of_not_kept (M : MarkovChain S) {A B : Set S} (hAB : A ⊆ B)
    {x y : List S} (hx : x ∈ (letterLang (M.keptStates B))∗)
    (hy : y ∈ prefixMin (redPreimage B {x})) (hred : red A y = y)
    (hnot : y ∉ (letterLang (M.keptStates A))∗) :
    M.probMass (redPreimage A {y}) = 0 := by
  rw [mem_kstar_letterLang] at hx hnot
  push Not at hnot
  rcases hnot with ⟨q, hqy, hqnotK⟩
  have hqA : q ∈ A := by
    by_contra h
    exact hqnotK ((M.mem_keptStates_iff A).mpr (Or.inl h))
  have hqnotI : q ∉ M.inputStates A := fun h ↦
    hqnotK ((M.mem_keptStates_iff A).mpr (Or.inr h))
  obtain ⟨y₁, y₂, rfl⟩ := List.append_of_mem hqy
  cases y₁ using List.reverseRecOn with
  | nil =>
    exfalso
    have hhd : x.head? = some q := by
      have h1 : red B (q :: y₂) = x := mem_redPreimage_singleton.mp (mem_prefixMin.mp hy).1
      rw [← h1, head?_red]
      rfl
    have hqx : q ∈ x := List.mem_of_head? hhd
    have hqKB : q ∈ M.keptStates B := hx q hqx
    have hqIB : q ∈ M.inputStates B := by
      rcases (M.mem_keptStates_iff B).mp hqKB with h | h
      · exact absurd (hAB hqA) h
      · exact h
    rcases (M.mem_inputStates_iff B).mp hqIB with ⟨_, hinit | ⟨r, hrB, hpos⟩⟩
    · exact hqnotI ((M.mem_inputStates_iff A).mpr ⟨hqA, Or.inl hinit⟩)
    · exact hqnotI ((M.mem_inputStates_iff A).mpr ⟨hqA, Or.inr ⟨r, fun hrA ↦ hrB (hAB hrA), hpos⟩⟩)
  | append_singleton y₀ p =>
    have hpA : p ∉ A := by
      intro hpA
      have hno := (red_eq_self_iff A (y₀ ++ [p] ++ q :: y₂)).mp hred y₀ p q y₂
        (by simp [List.append_assoc])
      exact hno ⟨hpA, hqA⟩
    have hpq0 : M.prob [p, q] = 0 := by
      by_contra hne
      have hpos : 0 < M.prob [p, q] := lt_of_le_of_ne (M.prob_nonneg [p, q]) (Ne.symm hne)
      exact hqnotI ((M.mem_inputStates_iff A).mpr ⟨hqA, Or.inr ⟨p, hpA, hpos⟩⟩)
    rw [M.probMass_eq_zero_iff]
    intro z hz
    have heq1 : y₀ ++ [p] ++ q :: y₂ = y₀ ++ p :: q :: y₂ := by simp [List.append_assoc]
    rw [heq1, ← pathConcat_prefixMin_redPreimage A y₀ (q :: y₂) p] at hz
    rcases mem_pathConcat.mp hz with ⟨u, hu, v, hv, rfl⟩
    have hv_eq : p :: q :: y₂ = [p] ++ q :: y₂ := rfl
    rw [hv_eq, ← pathConcat_prefixMin_redPreimage A [p] y₂ q] at hv
    rcases mem_pathConcat.mp hv with ⟨w₁, hw₁, w₂, _, rfl⟩
    change w₁ ∈ prefixMin (redPreimage A {[p, q]}) at hw₁
    rw [(prefixMin_redPreimage_pair A p q).2.2.1 ⟨hpA, hqA⟩] at hw₁
    have hw₁' : w₁ = [p, q] := hw₁
    subst hw₁'
    obtain ⟨u', _, _, h1, hu'⟩ := prefixMin_redPreimage_le_right A y₀ p hu
    have h1' : _ = [p] := h1
    subst h1'
    have hueq : u = u' ++ [p] := hu'.symm
    have hinfix : [p, q] <:+: u ++ ([p, q] ++ w₂.tail).tail := by
      refine ⟨u', w₂.tail, ?_⟩
      simp [hueq, List.append_assoc]
    exact M.prob_eq_zero_of_infix_eq_zero hinfix (by simp) hpq0

/-- Input states of `B` are preserved by abstracting over a subset `A ⊆ B`. -/
theorem inputStates_pathAbstr_of_subset (M : MarkovChain S) {A B : Set S} (hAB : A ⊆ B) :
    (M.pathAbstr A).inputStates B = M.inputStates B := by
  ext s
  rw [(M.pathAbstr A).mem_inputStates_iff B, M.mem_inputStates_iff B, M.pathAbstr_init A]
  refine and_congr_right fun _ ↦ or_congr_right (exists_congr fun r ↦ and_congr_right fun hrB ↦ ?_)
  have hrA : r ∉ A := fun h ↦ hrB (hAB h)
  have hrK : r ∈ M.keptStates A := (M.mem_keptStates_iff A).mpr (Or.inl hrA)
  by_cases hsK : s ∈ M.keptStates A
  · have hEq : (M.pathAbstr A).prob [r, s] = M.prob [r, s] := by
      rw [M.pathAbstr_prob, abstrProb_of_kept M A (by simp) (mem_kstar_letterLang.mpr fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hrK
        · rcases List.mem_singleton.mp ha with rfl; exact hsK)]
      have hpm : prefixMin (redPreimage A {[r, s]}) = {[r, s]} := by
        by_cases hsA : s ∈ A
        · exact (prefixMin_redPreimage_pair A r s).2.2.1 ⟨hrA, hsA⟩
        · exact (prefixMin_redPreimage_pair A r s).2.2.2 ⟨hrA, hsA⟩
      rw [M.probMass_eq_tsum, hpm, ← prefixMin_singleton [r, s], ← M.probMass_eq_tsum,
        M.probMass_singleton]
    rw [hEq]
  · have hsA : s ∈ A := by
      by_contra h; exact hsK ((M.mem_keptStates_iff A).mpr (Or.inl h))
    have hsnotI : s ∉ M.inputStates A := fun h ↦ hsK ((M.mem_keptStates_iff A).mpr (Or.inr h))
    have h0_old : ¬(0 < M.prob [r, s]) := fun hpos ↦
      hsnotI ((M.mem_inputStates_iff A).mpr ⟨hsA, Or.inr ⟨r, hrA, hpos⟩⟩)
    have h0_new : (M.pathAbstr A).prob [r, s] = 0 := by
      rw [M.pathAbstr_prob]
      exact abstrProb_of_not_kept M A (by simp)
        (fun h ↦ hsK (mem_kstar_letterLang.mp h s (by simp)))
    rw [h0_new]
    simp [h0_old]

/-- Retained states of `B` are preserved by abstracting over a subset `A ⊆ B`. -/
theorem keptStates_pathAbstr_of_subset (M : MarkovChain S) {A B : Set S} (hAB : A ⊆ B) :
    (M.pathAbstr A).keptStates B = M.keptStates B := by
  ext s
  rw [(M.pathAbstr A).mem_keptStates_iff B, M.mem_keptStates_iff B,
    inputStates_pathAbstr_of_subset M hAB]

/-- Monotonic absorption for Markov chains ([HM25, Thm. 3]): for `A ⊆ B ⊆ S`,
`abstr(B, abstr(A, M)) = abstr(B, M)`. -/
theorem MarkovChain.pathAbstr_monab (M : MarkovChain S) {A B : Set S} (hAB : A ⊆ B) :
    (M.pathAbstr A).pathAbstr B = M.pathAbstr B := by
  ext x
  · rfl
  · change abstrProb (M.pathAbstr A) B x = abstrProb M B x
    have hkeptB := keptStates_pathAbstr_of_subset M hAB
    by_cases hlen1 : x.length = 1
    · rcases List.length_eq_one_iff.mp hlen1 with ⟨s, rfl⟩
      simp
    · by_cases hlen2 : 2 ≤ x.length
      · by_cases hkept : x ∈ (letterLang (M.keptStates B))∗
        · rw [abstrProb_of_kept (M.pathAbstr A) B hlen2 (hkeptB.symm ▸ hkept),
            abstrProb_of_kept M B hlen2 hkept, (M.pathAbstr A).probMass_eq_tsum,
            M.probMass_eq_tsum]
          have hsum_sig : Summable (fun p :
              (y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y}) ×
                {z : List S // z ∈ prefixMin (redPreimage A {y.1})} ↦
              M.prob (redUnionEquiv hAB x p).1) :=
            (M.summable_prob_prefixMin (redPreimage B {x})).comp_injective
              (redUnionEquiv hAB x).injective
          have hfiber : ∀ y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
              (∑' z : {z : List S // z ∈ prefixMin (redPreimage A {y.1})},
                M.prob (redUnionEquiv hAB x ⟨y, z⟩).1) = (M.pathAbstr A).prob y.1 := by
            intro y
            simp_rw [redUnionEquiv_apply]
            have hylen : 2 ≤ y.1.length := by
              have hredB : red B y.1 = x := mem_redPreimage_singleton.mp (mem_prefixMin.mp y.2.1).1
              have hle := red_length_le B y.1
              rw [hredB] at hle
              omega
            rw [M.pathAbstr_prob]
            by_cases hyK : y.1 ∈ (letterLang (M.keptStates A))∗
            · rw [abstrProb_of_kept M A hylen hyK, M.probMass_eq_tsum]
            · rw [abstrProb_of_not_kept M A hylen hyK, ← M.probMass_eq_tsum]
              exact probMass_redPreimage_eq_zero_of_not_kept M hAB hkept y.2.1 y.2.2 hyK
          have hrhs :
              (∑' w : {w : List S // w ∈ prefixMin (redPreimage B {x})}, M.prob w.1) =
                ∑' y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
                  (M.pathAbstr A).prob y.1 := by
            calc ∑' w : {w : List S // w ∈ prefixMin (redPreimage B {x})}, M.prob w.1
                = ∑' p : (y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y}) ×
                      {z : List S // z ∈ prefixMin (redPreimage A {y.1})},
                    M.prob (redUnionEquiv hAB x p).1 :=
                  ((redUnionEquiv hAB x).tsum_eq (fun w ↦ M.prob w.1)).symm
              _ = ∑' y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
                    ∑' z : {z : List S // z ∈ prefixMin (redPreimage A {y.1})},
                      M.prob (redUnionEquiv hAB x ⟨y, z⟩).1 :=
                  hsum_sig.tsum_sigma' (fun y ↦
                    (M.summable_prob_prefixMin (redPreimage A {y.1})).congr fun z ↦ by
                      simp [redUnionEquiv_apply])
              _ = ∑' y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
                    (M.pathAbstr A).prob y.1 := tsum_congr hfiber
          rw [hrhs]
          let inc : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y} →
              {y : List S // y ∈ prefixMin (redPreimage B {x})} :=
            fun y ↦ ⟨y.1, y.2.1⟩
          refine tsum_eq_tsum_of_ne_zero_bij (fun y ↦ inc y.1)
            (fun y₁ y₂ h ↦ by
              cases y₁; cases y₂
              simp only [inc, Subtype.mk.injEq] at h
              exact Subtype.ext (Subtype.ext h)) ?_ (fun _ ↦ rfl)
          rintro ⟨y, hy⟩ hne
          simp only [Function.mem_support, ne_eq] at hne
          have hylen : 2 ≤ y.length := by
            have hredB : red B y = x := mem_redPreimage_singleton.mp (mem_prefixMin.mp hy).1
            have hle := red_length_le B y
            rw [hredB] at hle
            omega
          have hredA : red A y = y := by
            by_contra hneA
            have hemp : redPreimage A {y} = 0 := by
              ext w
              rw [mem_redPreimage_singleton]
              change red A w = y ↔ False
              simp only [iff_false]
              intro hw
              exact hneA (by rw [← hw, red_idem])
            have h0 : (M.pathAbstr A).prob y = 0 := by
              rw [M.pathAbstr_prob]
              by_cases hyK : y ∈ (letterLang (M.keptStates A))∗
              · rw [abstrProb_of_kept M A hylen hyK, hemp, M.probMass_zero]
              · exact abstrProb_of_not_kept M A hylen hyK
            exact hne h0
          exact ⟨⟨⟨y, hy, hredA⟩, hne⟩, rfl⟩
        · rw [abstrProb_of_not_kept (M.pathAbstr A) B hlen2 (hkeptB.symm ▸ hkept),
            abstrProb_of_not_kept M B hlen2 hkept]
      · have hxnil : x = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxnil
        simp

/-- **Theorem 4**: for any MRM `ℳ` and `A ⊆ B ⊆ S`, path abstraction
satisfies the monotonic absorption property `abstr(B, abstr(A, ℳ)) = abstr(B, ℳ)`. -/
theorem MRM.pathAbstr_monab (ℳ : MRM S) {A B : Set S} (hAB : A ⊆ B) :
    (ℳ.pathAbstr A).pathAbstr B = ℳ.pathAbstr B := by
  have hmc : ((ℳ.pathAbstr A).pathAbstr B).toMarkovChain = (ℳ.pathAbstr B).toMarkovChain :=
    ℳ.toMarkovChain.pathAbstr_monab hAB
  refine MRM.ext (congrArg MarkovChain.init hmc) (congrArg MarkovChain.prob hmc)
    (funext fun x ↦ ?_)
  set M := ℳ.toMarkovChain
  have hP_eq : abstrProb (ℳ.pathAbstr A).toMarkovChain B x = abstrProb M B x :=
    congrFun (congrArg MarkovChain.prob hmc) x
  by_cases hcond : 1 < x.length ∧ 0 < abstrProb M B x
  · rcases hcond with ⟨h1, hposB⟩
    have h2 : 2 ≤ x.length := h1
    have hkeptB : x ∈ (letterLang (M.keptStates B))∗ := kept_of_abstrProb_pos h2 hposB
    have hkeptB' : x ∈ (letterLang ((ℳ.pathAbstr A).toMarkovChain.keptStates B))∗ := by
      rwa [ℳ.pathAbstr_toMarkovChain A, keptStates_pathAbstr_of_subset M hAB]
    suffices hmul_eq :
        abstrProb (ℳ.pathAbstr A).toMarkovChain B x * abstrReward (ℳ.pathAbstr A) B x =
          abstrProb M B x * abstrReward ℳ B x by
      rw [hP_eq] at hmul_eq
      exact mul_left_cancel₀ hposB.ne' hmul_eq
    rw [abstrProb_mul_abstrReward (ℳ.pathAbstr A) B h2 hkeptB',
      abstrProb_mul_abstrReward ℳ B h2 hkeptB]
    have hsum_sig : Summable (fun p :
        (y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y}) ×
          {z : List S // z ∈ prefixMin (redPreimage A {y.1})} ↦
        ℳ.prob (redUnionEquiv hAB x p).1 * ℳ.reward (redUnionEquiv hAB x p).1) :=
      (ℳ.summable_prob_mul_reward_prefixMin_redPreimage B h2).comp_injective
        (redUnionEquiv hAB x).injective
    have hylen_of : ∀ y : List S, y ∈ prefixMin (redPreimage B {x}) → 2 ≤ y.length := by
      intro y hy
      have hredB : red B y = x := mem_redPreimage_singleton.mp (mem_prefixMin.mp hy).1
      have hle := red_length_le B y
      rw [hredB] at hle
      omega
    have hfiber : ∀ y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
        (∑' z : {z : List S // z ∈ prefixMin (redPreimage A {y.1})},
          ℳ.prob (redUnionEquiv hAB x ⟨y, z⟩).1 * ℳ.reward (redUnionEquiv hAB x ⟨y, z⟩).1) =
          (ℳ.pathAbstr A).prob y.1 * (ℳ.pathAbstr A).reward y.1 := by
      intro y
      simp_rw [redUnionEquiv_apply]
      have hylen := hylen_of y.1 y.2.1
      rw [ℳ.pathAbstr_prob, ℳ.pathAbstr_reward]
      by_cases hyK : y.1 ∈ (letterLang (M.keptStates A))∗
      · exact (abstrProb_mul_abstrReward ℳ A hylen hyK).symm
      · rw [abstrProb_of_not_kept M A hylen hyK, zero_mul]
        have hz0 := probMass_redPreimage_eq_zero_of_not_kept M hAB hkeptB y.2.1 y.2.2 hyK
        have hall := (M.probMass_eq_zero_iff (redPreimage A {y.1})).mp hz0
        have hz : ∀ z : {z : List S // z ∈ prefixMin (redPreimage A {y.1})},
            ℳ.prob z.1 * ℳ.reward z.1 = 0 := fun z ↦ by rw [hall z.1 z.2, zero_mul]
        simp_rw [hz]
        exact tsum_zero
    have hrhs :
        (∑' y : {w : List S // w ∈ prefixMin (redPreimage B {x})},
          ℳ.prob y.1 * ℳ.reward y.1) =
          ∑' y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
            (ℳ.pathAbstr A).prob y.1 * (ℳ.pathAbstr A).reward y.1 := by
      calc ∑' y : {w : List S // w ∈ prefixMin (redPreimage B {x})}, ℳ.prob y.1 * ℳ.reward y.1
          = ∑' p : (y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y}) ×
                {z : List S // z ∈ prefixMin (redPreimage A {y.1})},
              ℳ.prob (redUnionEquiv hAB x p).1 * ℳ.reward (redUnionEquiv hAB x p).1 :=
            ((redUnionEquiv hAB x).tsum_eq (fun y ↦ ℳ.prob y.1 * ℳ.reward y.1)).symm
        _ = ∑' y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
              ∑' z : {z : List S // z ∈ prefixMin (redPreimage A {y.1})},
                ℳ.prob (redUnionEquiv hAB x ⟨y, z⟩).1 * ℳ.reward (redUnionEquiv hAB x ⟨y, z⟩).1 :=
            hsum_sig.tsum_sigma' (fun y ↦
              (ℳ.summable_prob_mul_reward_prefixMin_redPreimage A (hylen_of y.1 y.2.1)).congr
                fun z ↦ by simp [redUnionEquiv_apply])
        _ = ∑' y : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y},
              (ℳ.pathAbstr A).prob y.1 * (ℳ.pathAbstr A).reward y.1 := tsum_congr hfiber
    rw [hrhs]
    let inc : {y : List S // y ∈ prefixMin (redPreimage B {x}) ∧ red A y = y} →
        {y : List S // y ∈ prefixMin (redPreimage B {x})} :=
      fun y ↦ ⟨y.1, y.2.1⟩
    refine tsum_eq_tsum_of_ne_zero_bij (fun y ↦ inc y.1)
      (fun y₁ y₂ h ↦ by
        cases y₁; cases y₂
        simp only [inc, Subtype.mk.injEq] at h
        exact Subtype.ext (Subtype.ext h)) ?_ (fun _ ↦ rfl)
    rintro ⟨y, hy⟩ hne
    simp only [Function.mem_support, ne_eq] at hne
    have hylen := hylen_of y hy
    have hredA : red A y = y := by
      by_contra hneA
      have hemp : redPreimage A {y} = 0 := by
        ext w
        rw [mem_redPreimage_singleton]
        change red A w = y ↔ False
        simp only [iff_false]
        intro hw
        exact hneA (by rw [← hw, red_idem])
      have h0 : (ℳ.pathAbstr A).prob y = 0 := by
        rw [ℳ.pathAbstr_prob]
        by_cases hyK : y ∈ (letterLang (M.keptStates A))∗
        · rw [abstrProb_of_kept M A hylen hyK, hemp, M.probMass_zero]
        · exact abstrProb_of_not_kept M A hylen hyK
      exact hne (by rw [h0, zero_mul])
    exact ⟨⟨⟨y, hy, hredA⟩, hne⟩, rfl⟩
  · change abstrReward (ℳ.pathAbstr A) B x = abstrReward ℳ B x
    have hcond' : ¬(1 < x.length ∧ 0 < abstrProb (ℳ.pathAbstr A).toMarkovChain B x) := by
      rwa [hP_eq]
    rw [abstrReward_of_not_pos (ℳ.pathAbstr A) B hcond', abstrReward_of_not_pos ℳ B hcond]

end MonotonicAbsorption

section IsolatedStates

variable {S : Type*} [Fintype S]

/-- A state `s` is isolated if all incoming and outgoing transitions have probability `0`
(Remark after Theorem 4). -/
def MarkovChain.IsIsolated (M : MarkovChain S) (s : S) : Prop :=
  ∀ r : S, M.prob [r, s] = 0 ∧ M.prob [s, r] = 0

theorem MarkovChain.isIsolated_iff (M : MarkovChain S) (s : S) :
    M.IsIsolated s ↔ ∀ r : S, M.prob [r, s] = 0 ∧ M.prob [s, r] = 0 := Iff.rfl

private theorem MarkovChain.prob_eq_zero_of_mem_isolated (M : MarkovChain S) {s : S}
    (hs : M.IsIsolated s) {w : List S} (h2 : 2 ≤ w.length) (hmem : s ∈ w) :
    M.prob w = 0 := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
  cases p using List.reverseRecOn with
  | nil =>
    cases q with
    | nil => simp at h2
    | cons r q' =>
      exact M.prob_eq_zero_of_infix_eq_zero ⟨[], q', rfl⟩ (by simp) (hs r).2
  | append_singleton p' r =>
    have hinfix : [r, s] <:+: (p' ++ [r]) ++ s :: q :=
      ⟨p', q, by simp [List.append_assoc]⟩
    exact M.prob_eq_zero_of_infix_eq_zero hinfix (by simp) (hs r).1

/-- Adding or removing an isolated state `s` from the abstraction set `A` has no effect on
`abstr(A, ℳ)` (Remark after Theorem 4). -/
theorem MRM.pathAbstr_insert_isolated (ℳ : MRM S) (A : Set S) {s : S}
    (hs : ℳ.toMarkovChain.IsIsolated s) :
    ℳ.pathAbstr (insert s A) = ℳ.pathAbstr A := by
  set M := ℳ.toMarkovChain
  have hI : ∀ r : S, r ≠ s → (r ∈ M.inputStates (insert s A) ↔ r ∈ M.inputStates A) := by
    intro r hrs
    rw [M.mem_inputStates_iff, M.mem_inputStates_iff]
    simp only [Set.mem_insert_iff, hrs, false_or]
    refine and_congr_right fun _ ↦ or_congr_right ?_
    constructor
    · rintro ⟨u, hu, hpos⟩
      exact ⟨u, fun huA ↦ hu (Or.inr huA), hpos⟩
    · rintro ⟨u, huA, hpos⟩
      have hus : u ≠ s := fun h ↦ by subst h; linarith [(hs r).2]
      exact ⟨u, fun hu ↦ hu.elim hus huA, hpos⟩
  have hK : ∀ r : S, r ≠ s → (r ∈ M.keptStates (insert s A) ↔ r ∈ M.keptStates A) := by
    intro r hrs
    rw [M.mem_keptStates_iff, M.mem_keptStates_iff]
    simp [Set.mem_insert_iff, hrs, hI r hrs]
  have hmem_pm : ∀ (x w : List S), 2 ≤ x.length → s ∉ w →
      (w ∈ prefixMin (redPreimage (insert s A) {x}) ↔ w ∈ prefixMin (redPreimage A {x})) := by
    intro x w _ hns
    constructor
    · intro hw
      have h1 : red A w = x := by
        rw [← red_insert_eq_of_not_mem hns]
        exact mem_redPreimage_singleton.mp (mem_prefixMin.mp hw).1
      refine mem_prefixMin.mpr ⟨mem_redPreimage_singleton.mpr h1, fun u hu hur ↦ ?_⟩
      have hnsu : s ∉ u :=
        fun hmem ↦ hns ((isStrictPrefix_iff_prefix_length_lt.mp hu).1.subset hmem)
      have h2 : red (insert s A) u = x := by
        rw [red_insert_eq_of_not_mem hnsu]
        exact mem_redPreimage_singleton.mp hur
      exact (mem_prefixMin.mp hw).2 u hu (mem_redPreimage_singleton.mpr h2)
    · intro hw
      have h1 : red (insert s A) w = x := by
        rw [red_insert_eq_of_not_mem hns]
        exact mem_redPreimage_singleton.mp (mem_prefixMin.mp hw).1
      refine mem_prefixMin.mpr ⟨mem_redPreimage_singleton.mpr h1, fun u hu hur ↦ ?_⟩
      have hnsu : s ∉ u :=
        fun hmem ↦ hns ((isStrictPrefix_iff_prefix_length_lt.mp hu).1.subset hmem)
      have h2 : red A u = x := by
        rw [← red_insert_eq_of_not_mem hnsu]
        exact mem_redPreimage_singleton.mp hur
      exact (mem_prefixMin.mp hw).2 u hu (mem_redPreimage_singleton.mpr h2)
  have hprob_eq : ∀ x : List S, abstrProb M (insert s A) x = abstrProb M A x := by
    intro x
    by_cases h1 : x.length = 1
    · rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩; simp
    · by_cases h2 : 2 ≤ x.length
      · by_cases hsx : s ∈ x
        · have hzero : ∀ B : Set S, M.probMass (redPreimage B {x}) = 0 := fun B ↦ by
            rw [M.probMass_eq_zero_iff]
            intro w hw
            have hred : red B w = x := mem_redPreimage_singleton.mp (mem_prefixMin.mp hw).1
            have hw2 : 2 ≤ w.length := by have := red_length_le B w; rw [hred] at this; omega
            have hsw : s ∈ w := mem_of_mem_red B w (hred.symm ▸ hsx)
            exact M.prob_eq_zero_of_mem_isolated hs hw2 hsw
          have h1' : abstrProb M (insert s A) x = 0 := by
            by_cases hk : x ∈ (letterLang (M.keptStates (insert s A)))∗
            · rw [abstrProb_of_kept M (insert s A) h2 hk, hzero]
            · exact abstrProb_of_not_kept M (insert s A) h2 hk
          have h2' : abstrProb M A x = 0 := by
            by_cases hk : x ∈ (letterLang (M.keptStates A))∗
            · rw [abstrProb_of_kept M A h2 hk, hzero]
            · exact abstrProb_of_not_kept M A h2 hk
          rw [h1', h2']
        · have hk_iff : x ∈ (letterLang (M.keptStates (insert s A)))∗ ↔
              x ∈ (letterLang (M.keptStates A))∗ := by
            simp only [mem_kstar_letterLang]
            exact forall₂_congr fun r hr ↦ hK r (fun h ↦ hsx (h ▸ hr))
          by_cases hk : x ∈ (letterLang (M.keptStates A))∗
          · rw [abstrProb_of_kept M (insert s A) h2 (hk_iff.mpr hk),
              abstrProb_of_kept M A h2 hk, M.probMass_eq_tsum, M.probMass_eq_tsum]
            refine tsum_eq_tsum_of_ne_zero_bij
              (fun w ↦ ⟨w.1.1, by
                have hne : M.prob w.1.1 ≠ 0 := w.2
                have hred : red A w.1.1 = x :=
                  mem_redPreimage_singleton.mp (mem_prefixMin.mp w.1.2).1
                have hw2 : 2 ≤ w.1.1.length := by
                  have := red_length_le A w.1.1; rw [hred] at this; omega
                have hns : s ∉ w.1.1 := fun hmem ↦
                  hne (M.prob_eq_zero_of_mem_isolated hs hw2 hmem)
                exact (hmem_pm x w.1.1 h2 hns).mpr w.1.2⟩)
              (fun w₁ w₂ h ↦ by
                cases w₁; cases w₂
                simp only [Subtype.mk.injEq] at h
                exact Subtype.ext (Subtype.ext h)) ?_ (fun _ ↦ rfl)
            rintro ⟨w, hw⟩ hne
            simp only [Function.mem_support, ne_eq] at hne
            have hred : red (insert s A) w = x :=
              mem_redPreimage_singleton.mp (mem_prefixMin.mp hw).1
            have hw2 : 2 ≤ w.length := by
              have := red_length_le (insert s A) w; rw [hred] at this; omega
            have hns : s ∉ w := fun hmem ↦ hne (M.prob_eq_zero_of_mem_isolated hs hw2 hmem)
            exact ⟨⟨⟨w, (hmem_pm x w h2 hns).mp hw⟩, hne⟩, rfl⟩
          · rw [abstrProb_of_not_kept M (insert s A) h2 (fun h ↦ hk (hk_iff.mp h)),
              abstrProb_of_not_kept M A h2 hk]
      · have hxnil : x = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxnil; simp
  refine MRM.ext rfl (funext hprob_eq) (funext fun x ↦ ?_)
  change abstrReward ℳ (insert s A) x = abstrReward ℳ A x
  by_cases hcond : 1 < x.length ∧ 0 < abstrProb M A x
  · rcases hcond with ⟨h1, hpos⟩
    have h2 : 2 ≤ x.length := h1
    have hpos' : 0 < abstrProb M (insert s A) x := (hprob_eq x).symm ▸ hpos
    rw [abstrReward_of_pos ℳ (insert s A) h1 hpos', abstrReward_of_pos ℳ A h1 hpos, hprob_eq x]
    congr 1
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun w ↦ ⟨w.1.1, by
        have hne : ℳ.prob w.1.1 * ℳ.reward w.1.1 ≠ 0 := w.2
        have hred : red A w.1.1 = x :=
          mem_redPreimage_singleton.mp (mem_prefixMin.mp w.1.2).1
        have hw2 : 2 ≤ w.1.1.length := by
          have := red_length_le A w.1.1; rw [hred] at this; omega
        have hns : s ∉ w.1.1 := fun hmem ↦
          hne (by rw [M.prob_eq_zero_of_mem_isolated hs hw2 hmem, zero_mul])
        exact (hmem_pm x w.1.1 h2 hns).mpr w.1.2⟩)
      (fun w₁ w₂ h ↦ by
        cases w₁; cases w₂
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext (Subtype.ext h)) ?_ (fun _ ↦ rfl)
    rintro ⟨w, hw⟩ hne
    simp only [Function.mem_support, ne_eq] at hne
    have hred : red (insert s A) w = x :=
      mem_redPreimage_singleton.mp (mem_prefixMin.mp hw).1
    have hw2 : 2 ≤ w.length := by
      have := red_length_le (insert s A) w; rw [hred] at this; omega
    have hns : s ∉ w := fun hmem ↦
      hne (by rw [M.prob_eq_zero_of_mem_isolated hs hw2 hmem, zero_mul])
    exact ⟨⟨⟨w, (hmem_pm x w h2 hns).mp hw⟩, hne⟩, rfl⟩
  · have hcond' : ¬(1 < x.length ∧ 0 < abstrProb M (insert s A) x) := by rwa [hprob_eq x]
    rw [abstrReward_of_not_pos ℳ (insert s A) hcond', abstrReward_of_not_pos ℳ A hcond]

end IsolatedStates

end Papers.arxiv_2608_25139
