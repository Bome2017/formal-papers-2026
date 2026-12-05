module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2610_36790.AnalyticEstimates
public import Papers.arxiv_2610_36790.InverseRangeDecomp

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.GeneratingFunction

/-!
# Hyperbolic and Trigonometric Generating Functions of the Inverse Range

This module establishes the closed-form hyperbolic and trigonometric generating functions of the
inverse range `S_k` and inverse range blocks `B_n = S_{k_n} - S_{k_{n-1}}` of a once-reinforced
random walk on `ℤ` with reinforcement parameter `c > 0`, together with the explicit excursion
independence and geometric mass formulas.

Starting from the stopped hyperbolic and trigonometric martingales of a simple symmetric random
walk on `ℤ` up to its hitting time `τ_i` of `{-1, i - 1}`, we apply monotone and dominated
convergence to evaluate `𝔼[(sech θ)^{1 + τ_i}]` and `𝔼[(sec θ)^{1 + τ_i}]`, combine these with
the compound geometric excursion representation on `orrwExcursionMeasure c`, and factor over
independent increments `T_i = S_{i+1} - S_i`.

## Main declarations

* `Papers.arxiv_2610_36790.excursionY_pmf`,
  `Papers.arxiv_2610_36790.iIndepFun_excursionY_sum_excursionTau`:
  explicit geometric probability mass function of `Y_i` and joint mutual independence of the full
  family `(Y_i, τ_i^{(j)})`.
* `Papers.arxiv_2610_36790.phiGenFun`, `Papers.arxiv_2610_36790.psiGenFun`:
  hyperbolic and trigonometric generating functions `Φ_k(θ)` and `Ψ_k(θ)` of `S_k`.
* `Papers.arxiv_2610_36790.ssrwCoshMartingale`,
  `Papers.arxiv_2610_36790.ssrwCosMartingale`,
  `Papers.arxiv_2610_36790.integral_stopped_ssrwCoshMartingale`,
  `Papers.arxiv_2610_36790.integral_stopped_ssrwCosMartingale`,
  `Papers.arxiv_2610_36790.integral_sech_one_add_ssrwExitTime`,
  `Papers.arxiv_2610_36790.integrable_sec_one_add_ssrwExitTime`,
  `Papers.arxiv_2610_36790.integral_sec_one_add_ssrwExitTime`:
  stopped martingale identities and hitting-time generating functions for simple symmetric random
  walk.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.integrable_sech_pow_invRange`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.phiGenFun_eq`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.integrable_sec_pow_invRange`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.psiGenFun_eq`:
  hyperbolic and trigonometric inverse range generating function identities.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.integrable_sech_pow_invRange_sub`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.integral_sech_pow_invRange_sub`:
  hyperbolic block generating function over `[a, b)`.
* `Papers.arxiv_2610_36790.integral_sech_one_add_ssrwExitTime_two_mul`,
  `Papers.arxiv_2610_36790.integral_sec_one_add_ssrwExitTime_two_mul`:
  even-span simple symmetric random walk exit-time generating functions.

## Source correspondence

* Section 2, Lemma 2.1, Lemma 2.2 (`\label{lem-2.2}`,
  Equations `\eqref{2.3}`, `\eqref{2.4}`, `\eqref{2.7}`, `\eqref{2.8}`, `\eqref{2.8-a}`, and
  `\eqref{2.9}`–`\eqref{2.12}`), and Section 4.3 (`\label{sec-4.3}`, Equation `\eqref{4.2-a}` and
  Lemma 4.4 `\label{lem-4.4}`) of `arXiv:2610.36790v1`, proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Excursion joint independence and generating function definitions -/

section ExcursionAndDefs

private lemma orrwBoundaryProb_facts {c : ℝ} (hc : 0 < c) :
    (orrwBoundaryProb c : ℝ) = 1 / (1 + c) ∧
      orrwBoundaryProb c ≠ 0 ∧
      1 - (orrwBoundaryProb c : ℝ) = c / (1 + c) := by
  have hp_coe : (orrwBoundaryProb c : ℝ) = 1 / (1 + c) := coe_orrwBoundaryProb hc
  refine ⟨hp_coe, fun h0 ↦ ?_, ?_⟩
  · have hzero : (orrwBoundaryProb c : ℝ) = 0 := by rw [h0]; rfl
    linarith [hp_coe, show (0 : ℝ) < 1 / (1 + c) by positivity]
  · rw [hp_coe]
    have hc1 : 1 + c ≠ 0 := by linarith
    field_simp; ring

/-- Probability mass function of the shifted geometric boundary trial count `excursionY i` under
`orrwExcursionMeasure c` for `c > 0`. -/
theorem excursionY_pmf {c : ℝ} (hc : 0 < c) (i m : ℕ) :
    (orrwExcursionMeasure c).real {ξ | excursionY i ξ = m} =
      1 / (1 + c) * (c / (1 + c)) ^ m := by
  rcases orrwBoundaryProb_facts hc with ⟨hp_coe, hp_ne, h1p⟩
  have hpre : {ξ | excursionY i ξ = m} = excursionY i ⁻¹' {m} := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply (measurable_excursionY i) (measurableSet_singleton m),
    (hasLaw_excursionY hc i).map_eq, geometricMeasure_singleton hp_ne m, h1p, hp_coe,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

private lemma excursionMeasure_preimage_inl (c : ℝ) (i : ℕ) (U : Set ℕ) :
    (orrwExcursionMeasure c) (excursionY i ⁻¹' U) =
      geometricMeasure (orrwBoundaryProb c) U := by
  have hmp : MeasurePreserving (excursionY i) (orrwExcursionMeasure c)
      (geometricMeasure (orrwBoundaryProb c)) := by
    have h1 : excursionY i = Prod.fst ∘ fun ξ ↦ ξ i := funext fun ξ ↦ excursionY_def i ξ
    rw [h1, orrwExcursionMeasure_def]
    exact measurePreserving_fst.comp (measurePreserving_eval_infinitePi _ i)
  exact hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet

private lemma excursionMeasure_preimage_inr (c : ℝ) (i j : ℕ) (U : Set ℕ) :
    (orrwExcursionMeasure c) (excursionTau i j ⁻¹' U) =
      ssrwMeasure (ssrwExitTime i ⁻¹' U) := by
  have hmU : MeasurableSet U := MeasurableSet.of_discrete
  rw [← Measure.map_apply (measurable_excursionTau i j) hmU, (hasLaw_excursionTau c i j).map_eq,
    Measure.map_apply (measurable_ssrwExitTime i) hmU]

/-- Joint mutual independence of the entire family `(excursionY i, excursionTau i j)` indexed by
`ℕ ⊕ (ℕ × ℕ)` under `orrwExcursionMeasure c`. -/
theorem iIndepFun_excursionY_sum_excursionTau (c : ℝ) :
    iIndepFun (fun idx : ℕ ⊕ (ℕ × ℕ) ↦
      Sum.elim excursionY (fun p ↦ excursionTau p.1 p.2) idx) (orrwExcursionMeasure c) := by
  classical
  let F : ℕ ⊕ (ℕ × ℕ) → (ℕ → ℕ × (ℕ → ℕ → Bool)) → ℕ :=
    fun idx ↦ Sum.elim excursionY (fun p ↦ excursionTau p.1 p.2) idx
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _hs
  let I : Finset ℕ := S.image (Sum.elim id Prod.fst)
  let J : ℕ → Finset ℕ := fun i ↦
    (S.image (Sum.elim (fun _ ↦ 0) Prod.snd)).filter (fun j ↦ Sum.inr (i, j) ∈ S)
  let A : ℕ → Set ℕ := fun i ↦ if Sum.inl i ∈ S then s (Sum.inl i) else Set.univ
  let B : ℕ → ℕ → Set (ℕ → Bool) := fun i j ↦
    if Sum.inr (i, j) ∈ S then ssrwExitTime i ⁻¹' s (Sum.inr (i, j)) else Set.univ
  let T : ℕ → Set (ℕ × (ℕ → ℕ → Bool)) := fun i ↦ A i ×ˢ Set.pi (J i) (B i)
  have hI_inl : ∀ {i : ℕ}, Sum.inl i ∈ S → i ∈ I :=
    fun hi ↦ Finset.mem_image.mpr ⟨Sum.inl _, hi, rfl⟩
  have hIJ_inr : ∀ {i j : ℕ}, Sum.inr (i, j) ∈ S → i ∈ I ∧ j ∈ J i := fun {i j} hij ↦
    ⟨Finset.mem_image.mpr ⟨Sum.inr (i, j), hij, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Sum.inr (i, j), hij, rfl⟩, hij⟩⟩
  have hset : (⋂ idx ∈ S, F idx ⁻¹' s idx) = Set.pi I T := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, T, Set.mem_prod]
    refine ⟨fun h i _ ↦ ⟨?_, fun j hj ↦ ?_⟩, fun h idx hidx ↦ ?_⟩
    · dsimp only [A]; split_ifs with hinl
      · simpa [F, excursionY_def] using h (Sum.inl i) hinl
      · exact Set.mem_univ _
    · have hinr := (Finset.mem_filter.mp hj).2
      dsimp only [B]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinr hn]
      simpa [F, excursionTau_def] using h (Sum.inr (i, j)) hinr
    · rcases idx with i | ⟨i, j⟩
      · have hA := (h i (hI_inl hidx)).1
        dsimp only [A] at hA; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hidx hn] at hA
        simpa [F, excursionY_def] using hA
      · rcases hIJ_inr hidx with ⟨hi, hj⟩
        have hB := (h i hi).2 j hj
        dsimp only [B] at hB; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hidx hn] at hB
        simpa [F, excursionTau_def] using hB
  have hB_meas : ∀ i j, MeasurableSet (B i j) := fun i j ↦ by
    dsimp only [B]; split_ifs
    · exact measurable_ssrwExitTime i MeasurableSet.of_discrete
    · exact MeasurableSet.univ
  have hT_meas : ∀ i ∈ I, MeasurableSet (T i) := fun i _ ↦
    MeasurableSet.of_discrete.prod (MeasurableSet.pi (J i).countable_toSet fun j _ ↦ hB_meas i j)
  let fibS : ℕ → Finset (ℕ ⊕ (ℕ × ℕ)) := fun i ↦
    (if Sum.inl i ∈ S then {Sum.inl i} else ∅) ∪ (J i).image (fun j ↦ Sum.inr (i, j))
  have hS_eq : S = I.biUnion fibS := by
    ext idx
    simp only [Finset.mem_biUnion, fibS, Finset.mem_union, Finset.mem_image]
    rcases idx with i | ⟨i, j⟩
    · refine ⟨fun hi ↦ ⟨i, hI_inl hi, Or.inl (by simp [hi])⟩, ?_⟩
      rintro ⟨i', _, h1 | ⟨_, _, h2⟩⟩
      · split_ifs at h1 with hin <;> simp_all
      · cases h2
    · refine ⟨fun hij ↦ ⟨i, (hIJ_inr hij).1, Or.inr ⟨j, (hIJ_inr hij).2, rfl⟩⟩, ?_⟩
      rintro ⟨i', _, h1 | ⟨j', hj', h2⟩⟩
      · split_ifs at h1 <;> simp at h1
      · cases h2; exact (Finset.mem_filter.mp hj').2
  have hfib_disj : (I : Set ℕ).PairwiseDisjoint fibS := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ hne ?_
    simp only [fibS, Finset.mem_union, Finset.mem_image] at h1 h2
    rcases h1 with h1 | ⟨_, _, rfl⟩ <;> rcases h2 with h2 | ⟨_, _, h2⟩
    · split_ifs at h1 h2 <;> simp_all
    · split_ifs at h1 <;> simp_all
    · split_ifs at h2 <;> simp_all
    · cases h2; rfl
  rw [hset, show (orrwExcursionMeasure c) (Set.pi I T) =
      ∏ i ∈ I, ((geometricMeasure (orrwBoundaryProb c)).prod
        (Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure)) (T i) by
      rw [orrwExcursionMeasure_def, Measure.infinitePi_pi _ hT_meas],
    hS_eq, Finset.prod_biUnion hfib_disj]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdisj_in : Disjoint (if Sum.inl i ∈ S then ({Sum.inl i} : Finset (ℕ ⊕ (ℕ × ℕ))) else ∅)
      ((J i).image (fun j ↦ Sum.inr (i, j))) := by
    refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    split_ifs at h1 <;> simp at h1
  rw [Finset.prod_union hdisj_in, Finset.prod_image (fun _ _ _ _ h ↦ by cases h; rfl)]
  dsimp only [T]
  rw [Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ ↦ hB_meas i j)]
  congr 1
  · dsimp only [A]; split_ifs <;> simp [excursionMeasure_preimage_inl]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hinr := (Finset.mem_filter.mp hj).2
    dsimp only [B]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinr hn]
    simp [excursionMeasure_preimage_inr]

/-- Hyperbolic generating function `∫ ω, (cosh θ)⁻¹ ^ S_k(ω) ∂P` of the inverse range at level
`k`. -/
noncomputable def phiGenFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ) (θ : ℝ) : ℝ :=
  ∫ ω, (Real.cosh θ)⁻¹ ^ invRange X k ω ∂P

/-- Trigonometric generating function `∫ ω, (cos θ)⁻¹ ^ S_k(ω) ∂P` of the inverse range at level
`k`. -/
noncomputable def psiGenFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ) (θ : ℝ) : ℝ :=
  ∫ ω, (Real.cos θ)⁻¹ ^ invRange X k ω ∂P

theorem phiGenFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ) (θ : ℝ) :
    phiGenFun P X k θ = ∫ ω, (Real.cosh θ)⁻¹ ^ invRange X k ω ∂P := by rfl

theorem psiGenFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ) (θ : ℝ) :
    psiGenFun P X k θ = ∫ ω, (Real.cos θ)⁻¹ ^ invRange X k ω ∂P := by rfl

end ExcursionAndDefs

/-! ### 2. SSRW exit-time martingales and hitting-time generating functions -/

section SSRWMartingales

/-- Hyperbolic martingale `(cosh θ)⁻¹ ^ n * cosh (θ * (Z_n - (i - 2) / 2))` associated with the
simple symmetric random walk `ssrwWalk`. -/
noncomputable def ssrwCoshMartingale (i : ℕ) (θ : ℝ) (n : ℕ) (b : ℕ → Bool) : ℝ :=
  (Real.cosh θ)⁻¹ ^ n * Real.cosh (θ * ((ssrwWalk b n : ℝ) - ((i : ℝ) - 2) / 2))

/-- Trigonometric martingale `(cos θ)⁻¹ ^ n * cos (θ * (Z_n - (i - 2) / 2))` associated with the
simple symmetric random walk `ssrwWalk`. -/
noncomputable def ssrwCosMartingale (i : ℕ) (θ : ℝ) (n : ℕ) (b : ℕ → Bool) : ℝ :=
  (Real.cos θ)⁻¹ ^ n * Real.cos (θ * ((ssrwWalk b n : ℝ) - ((i : ℝ) - 2) / 2))

theorem ssrwCoshMartingale_def (i : ℕ) (θ : ℝ) (n : ℕ) (b : ℕ → Bool) :
    ssrwCoshMartingale i θ n b =
      (Real.cosh θ)⁻¹ ^ n * Real.cosh (θ * ((ssrwWalk b n : ℝ) - ((i : ℝ) - 2) / 2)) := by rfl

theorem ssrwCosMartingale_def (i : ℕ) (θ : ℝ) (n : ℕ) (b : ℕ → Bool) :
    ssrwCosMartingale i θ n b =
      (Real.cos θ)⁻¹ ^ n * Real.cos (θ * ((ssrwWalk b n : ℝ) - ((i : ℝ) - 2) / 2)) := by rfl

private noncomputable def truncExit (i n : ℕ) (b : ℕ → Bool) : ℕ :=
  sInf ({n} ∪ {m : ℕ | m < n ∧ (ssrwWalk b m = -1 ∨ ssrwWalk b m = (i : ℤ) - 1)})

private lemma truncExit_le (i n : ℕ) (b : ℕ → Bool) : truncExit i n b ≤ n :=
  Nat.sInf_le (Or.inl rfl)

private lemma truncExit_mem (i n : ℕ) (b : ℕ → Bool) :
    truncExit i n b = n ∨
      (truncExit i n b < n ∧
        (ssrwWalk b (truncExit i n b) = -1 ∨ ssrwWalk b (truncExit i n b) = (i : ℤ) - 1)) :=
  Nat.sInf_mem (s := {n} ∪ {m : ℕ | m < n ∧ (ssrwWalk b m = -1 ∨ ssrwWalk b m = (i : ℤ) - 1)})
    ⟨n, Or.inl rfl⟩

private lemma truncExit_not_hit_before (i n : ℕ) (b : ℕ → Bool) {j : ℕ}
    (hj : j < truncExit i n b) :
    ssrwWalk b j ≠ -1 ∧ ssrwWalk b j ≠ (i : ℤ) - 1 := by
  have hjn : j < n := hj.trans_le (truncExit_le i n b)
  exact not_or.mp fun hhit ↦ Nat.not_lt.mpr (Nat.sInf_le (Or.inr ⟨hjn, hhit⟩)) hj

private lemma ssrwWalk_congr {b₁ b₂ : ℕ → Bool} {m : ℕ} (h : ∀ s < m, b₁ s = b₂ s) :
    ssrwWalk b₁ m = ssrwWalk b₂ m := by
  rw [ssrwWalk_def, ssrwWalk_def]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [h s (Finset.mem_range.mp hs)]

private lemma truncExit_congr (i n : ℕ) {b₁ b₂ : ℕ → Bool} (h : ∀ s < n, b₁ s = b₂ s) :
    truncExit i n b₁ = truncExit i n b₂ := by
  dsimp only [truncExit]
  congr 1; ext m
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact or_congr_right (and_congr_right fun hmn ↦ by
    rw [ssrwWalk_congr fun s hs ↦ h s (hs.trans hmn)])

private lemma truncExit_succ (i n : ℕ) (b : ℕ → Bool) :
    truncExit i (n + 1) b =
      if truncExit i n b = n ∧ ¬ (ssrwWalk b n = -1 ∨ ssrwWalk b n = (i : ℤ) - 1) then n + 1
      else truncExit i n b := by
  split_ifs with hact
  · rcases hact with ⟨htn, hnhit⟩
    refine le_antisymm (truncExit_le i (n + 1) b) (le_csInf ⟨n + 1, Or.inl rfl⟩ ?_)
    rintro m (rfl | ⟨hmn1, hhit⟩)
    · exact le_rfl
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn1) with rfl | hmn
      · exact absurd hhit hnhit
      · have hle : truncExit i n b ≤ m := Nat.sInf_le (Or.inr ⟨hmn, hhit⟩)
        omega
  · rcases truncExit_mem i n b with htn | ⟨htlt, hhit⟩
    · have hhit : ssrwWalk b n = -1 ∨ ssrwWalk b n = (i : ℤ) - 1 := by tauto
      rw [htn]
      refine le_antisymm (Nat.sInf_le (Or.inr ⟨Nat.lt_succ_self n, hhit⟩))
        (le_csInf ⟨n + 1, Or.inl rfl⟩ ?_)
      rintro m (rfl | ⟨hmn1, hhit'⟩)
      · omega
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn1) with rfl | hmn
        · exact le_rfl
        · have hle : truncExit i n b ≤ m := Nat.sInf_le (Or.inr ⟨hmn, hhit'⟩)
          omega
    · refine le_antisymm (Nat.sInf_le (Or.inr ⟨htlt.trans (Nat.lt_succ_self n), hhit⟩))
        (le_csInf ⟨n + 1, Or.inl rfl⟩ ?_)
      rintro m (rfl | ⟨_, hhit'⟩)
      · omega
      · rcases le_or_gt n m with hnm | hmn
        · omega
        · exact Nat.sInf_le (Or.inr ⟨hmn, hhit'⟩)

private lemma ae_min_ssrwExitTime_eq_truncExit {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    ∀ᵐ b ∂ssrwMeasure, min (ssrwExitTime i b) n = truncExit i n b := by
  filter_upwards [ssrwExitTime_finite_ae hi] with b hwit
  let H : Set ℕ := {t : ℕ | ssrwWalk b t = -1 ∨ ssrwWalk b t = (i : ℤ) - 1}
  have hmem : ssrwExitTime i b ∈ H := by
    rw [ssrwExitTime_def]
    exact Nat.sInf_mem (s := H) hwit
  rcases lt_or_ge (ssrwExitTime i b) n with hlt | hge
  · rw [min_eq_left hlt.le]
    refine le_antisymm (le_csInf ⟨n, Or.inl rfl⟩ ?_) (Nat.sInf_le (Or.inr ⟨hlt, hmem⟩))
    rintro m (rfl | ⟨_, hmH⟩)
    · exact hlt.le
    · rw [ssrwExitTime_def]; exact Nat.sInf_le hmH
  · rw [min_eq_right hge]
    refine le_antisymm (le_csInf ⟨n, Or.inl rfl⟩ ?_) (truncExit_le i n b)
    rintro m (rfl | ⟨hmn, hmH⟩)
    · exact le_rfl
    · have hle : ssrwExitTime i b ≤ m := by rw [ssrwExitTime_def]; exact Nat.sInf_le hmH
      omega

private lemma ssrwWalk_truncExit_bounds {i : ℕ} (hi : 1 ≤ i) (n : ℕ) (b : ℕ → Bool) :
    -1 ≤ ssrwWalk b (truncExit i n b) ∧ ssrwWalk b (truncExit i n b) ≤ (i : ℤ) - 1 := by
  have hstay : ∀ j < truncExit i n b, 0 ≤ ssrwWalk b j ∧ ssrwWalk b j ≤ (i : ℤ) - 2 := by
    intro j hj
    induction j with
    | zero =>
      have h0 := truncExit_not_hit_before i n b hj
      rw [ssrwWalk_zero] at h0 ⊢; omega
    | succ j ih =>
      have hprev := ih (Nat.lt_of_succ_lt hj)
      have hcur := truncExit_not_hit_before i n b hj
      have hstep : ssrwWalk b (j + 1) = ssrwWalk b j + 1 ∨
          ssrwWalk b (j + 1) = ssrwWalk b j - 1 := by
        rw [ssrwWalk_succ]; cases b j <;> simp; omega
      omega
  rcases eq_or_ne (truncExit i n b) 0 with ht0 | htpos
  · rw [ht0, ssrwWalk_zero]; omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero htpos
    have hm_stay := hstay m (by omega)
    have hstep : ssrwWalk b (m + 1) = ssrwWalk b m + 1 ∨
        ssrwWalk b (m + 1) = ssrwWalk b m - 1 := by
      rw [ssrwWalk_succ]; cases b m <;> simp; omega
    rw [hm]; omega

private lemma indepFun_prefix_coord_ssrwMeasure (n : ℕ) :
    IndepFun (fun b (k : Fin n) ↦ b k.1) (fun b : ℕ → Bool ↦ b n) ssrwMeasure := by
  have hind : iIndepFun (fun k (b : ℕ → Bool) ↦ b k) ssrwMeasure := by
    rw [ssrwMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (v : Bool) ↦ v) fun _ ↦ measurable_id
  have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  have hST := hind.indepFun_finset (Finset.range n) {n} hdisj fun _ ↦ measurable_pi_apply _
  exact hST.comp
    (measurable_pi_iff.mpr fun k : Fin n ↦
      measurable_pi_apply (a := ⟨k.1, Finset.mem_range.mpr k.2⟩))
    (measurable_pi_apply (a := ⟨n, Finset.mem_singleton_self n⟩))

private def extendFinPrefix {n : ℕ} (u : Fin n → Bool) (v : Bool) (k : ℕ) : Bool :=
  if hk : k < n then u ⟨k, hk⟩ else if k = n then v else false

private lemma extendFinPrefix_lt {n : ℕ} (u : Fin n → Bool) (v : Bool) {k : ℕ} (hk : k < n) :
    extendFinPrefix u v k = u ⟨k, hk⟩ := by simp [extendFinPrefix, hk]

private lemma extendFinPrefix_eq {n : ℕ} (u : Fin n → Bool) (v : Bool) :
    extendFinPrefix u v n = v := by simp [extendFinPrefix]

private lemma integral_step_ssrwStepMeasure (f : Bool → ℝ) :
    ∫ v : Bool, f v ∂ssrwStepMeasure = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ssrwStepMeasure_real_singleton, smul_eq_mul]
  ring

private lemma integral_stopped_martingale_aux {i : ℕ} (hi : 1 ≤ i) {r θ : ℝ} {g : ℝ → ℝ}
    (hg_even : ∀ x : ℝ, g (-x) = g x)
    (hg_step : ∀ x : ℝ, r * ((g (x + θ) + g (x - θ)) / 2) = g x) (n : ℕ) :
    ∫ b, r ^ (min (ssrwExitTime i b) n) *
        g (θ * ((ssrwWalk b (min (ssrwExitTime i b) n) : ℝ) - ((i : ℝ) - 2) / 2))
        ∂ssrwMeasure =
      g ((i : ℝ) * θ / 2 - θ) := by
  let a : ℝ := ((i : ℝ) - 2) / 2
  let M : ℕ → (ℕ → Bool) → ℝ := fun m b ↦
    r ^ (truncExit i m b) * g (θ * ((ssrwWalk b (truncExit i m b) : ℝ) - a))
  have hae : (fun b ↦ r ^ (min (ssrwExitTime i b) n) *
      g (θ * ((ssrwWalk b (min (ssrwExitTime i b) n) : ℝ) - a))) =ᵐ[ssrwMeasure] M n := by
    filter_upwards [ae_min_ssrwExitTime_eq_truncExit hi n] with b hb
    dsimp only [M]; rw [hb]
  rw [integral_congr_ae hae]
  suffices hM : ∀ k : ℕ, ∫ b, M k b ∂ssrwMeasure = g ((i : ℝ) * θ / 2 - θ) from hM n
  intro k
  induction k with
  | zero =>
    have hM0 : ∀ b, M 0 b = g ((i : ℝ) * θ / 2 - θ) := fun b ↦ by
      have ht0 : truncExit i 0 b = 0 := Nat.eq_zero_of_le_zero (truncExit_le i 0 b)
      dsimp only [M, a]
      rw [ht0, pow_zero, one_mul, ssrwWalk_zero, Int.cast_zero,
        show θ * ((0 : ℝ) - ((i : ℝ) - 2) / 2) = -((i : ℝ) * θ / 2 - θ) by ring, hg_even]
    simp [hM0]
  | succ m ih =>
    let pref : (ℕ → Bool) → (Fin m → Bool) := fun b j ↦ b j.1
    let fm : (Fin m → Bool) → ℝ := fun u ↦ M m (extendFinPrefix u false)
    let Φ : (Fin m → Bool) × Bool → ℝ := fun p ↦ M (m + 1) (extendFinPrefix p.1 p.2)
    have hpref_meas : Measurable pref :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
    have hMm_eq : ∀ b, M m b = fm (pref b) := fun b ↦ by
      dsimp only [fm, M]
      have ht := truncExit_congr i m fun s hs ↦ (extendFinPrefix_lt (pref b) false hs).symm
      have hw := ssrwWalk_congr fun s hs ↦
        (extendFinPrefix_lt (pref b) false (hs.trans_le (truncExit_le i m b))).symm
      rw [← ht, ← hw]
    have hMm1_eq : ∀ b, M (m + 1) b = Φ (pref b, b m) := fun b ↦ by
      dsimp only [Φ, M]
      have hlt1 : ∀ s < m + 1, b s = extendFinPrefix (pref b) (b m) s := fun s hs ↦ by
        by_cases hsm : s = m
        · rw [hsm, extendFinPrefix_eq]
        · exact (extendFinPrefix_lt (pref b) (b m) (by omega)).symm
      have ht := truncExit_congr i (m + 1) hlt1
      have hw := ssrwWalk_congr fun s hs ↦ hlt1 s (hs.trans_le (truncExit_le i (m + 1) b))
      rw [← ht, ← hw]
    have hpair_meas : Measurable (fun b : ℕ → Bool ↦ (pref b, b m)) :=
      hpref_meas.prodMk (measurable_pi_apply m)
    have hmap_coord : ssrwMeasure.map (fun b : ℕ → Bool ↦ b m) = ssrwStepMeasure := by
      rw [ssrwMeasure_def]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ssrwStepMeasure) m).map_eq
    have hmap_pair : ssrwMeasure.map (fun b : ℕ → Bool ↦ (pref b, b m)) =
        (ssrwMeasure.map pref).prod ssrwStepMeasure := by
      rw [← hmap_coord]
      exact (indepFun_prefix_coord_ssrwMeasure m).map_prod_eq_prod_map_map
        hpref_meas.aemeasurable (measurable_pi_apply m).aemeasurable
    have hcond : ∀ u : Fin m → Bool, ∫ v : Bool, Φ (u, v) ∂ssrwStepMeasure = fm u := by
      intro u
      rw [integral_step_ssrwStepMeasure]
      let b₀ := extendFinPrefix u false
      have ht_eq : ∀ v : Bool, truncExit i m (extendFinPrefix u v) = truncExit i m b₀ :=
        fun v ↦ truncExit_congr i m fun s hs ↦ by
          dsimp only [b₀]
          rw [extendFinPrefix_lt u v hs, extendFinPrefix_lt u false hs]
      have hw_le : ∀ v : Bool, ∀ j ≤ m,
          ssrwWalk (extendFinPrefix u v) j = ssrwWalk b₀ j := fun v j hj ↦
        ssrwWalk_congr fun s hs ↦ by
          dsimp only [b₀]
          rw [extendFinPrefix_lt u v (hs.trans_le hj),
            extendFinPrefix_lt u false (hs.trans_le hj)]
      have hΦ_val : ∀ v : Bool, Φ (u, v) =
          if truncExit i m b₀ = m ∧ ¬ (ssrwWalk b₀ m = -1 ∨ ssrwWalk b₀ m = (i : ℤ) - 1) then
            r ^ (m + 1) * g (θ * ((ssrwWalk (extendFinPrefix u v) (m + 1) : ℝ) - a))
          else fm u := fun v ↦ by
        dsimp only [Φ, fm, M]
        change r ^ truncExit i (m + 1) (extendFinPrefix u v) *
            g (θ * ((ssrwWalk (extendFinPrefix u v)
              (truncExit i (m + 1) (extendFinPrefix u v)) : ℝ) - a)) =
          if truncExit i m b₀ = m ∧ ¬ (ssrwWalk b₀ m = -1 ∨ ssrwWalk b₀ m = (i : ℤ) - 1) then
            r ^ (m + 1) * g (θ * ((ssrwWalk (extendFinPrefix u v) (m + 1) : ℝ) - a))
          else r ^ truncExit i m b₀ * g (θ * ((ssrwWalk b₀ (truncExit i m b₀) : ℝ) - a))
        rw [truncExit_succ i m (extendFinPrefix u v), ht_eq v, hw_le v m le_rfl]
        split_ifs with hact
        · rfl
        · rw [hw_le v (truncExit i m b₀) (truncExit_le i m b₀)]
      rw [hΦ_val true, hΦ_val false]
      split_ifs with hact
      · have hwt : ssrwWalk (extendFinPrefix u true) (m + 1) = ssrwWalk b₀ m + 1 := by
          rw [ssrwWalk_succ, hw_le true m le_rfl, extendFinPrefix_eq]; simp
        have hwf : ssrwWalk (extendFinPrefix u false) (m + 1) = ssrwWalk b₀ m - 1 := by
          rw [ssrwWalk_succ, hw_le false m le_rfl, extendFinPrefix_eq]; simp; ring
        dsimp only [fm, M]
        change (r ^ (m + 1) * g (θ * ((ssrwWalk (extendFinPrefix u true) (m + 1) : ℝ) - a)) +
              r ^ (m + 1) * g (θ * ((ssrwWalk (extendFinPrefix u false) (m + 1) : ℝ) - a))) / 2 =
            r ^ truncExit i m b₀ * g (θ * ((ssrwWalk b₀ (truncExit i m b₀) : ℝ) - a))
        rw [hact.1, hwt, hwf, Int.cast_add, Int.cast_one, Int.cast_sub, Int.cast_one,
          show θ * ((ssrwWalk b₀ m : ℝ) + 1 - a) = θ * ((ssrwWalk b₀ m : ℝ) - a) + θ by ring,
          show θ * ((ssrwWalk b₀ m : ℝ) - 1 - a) = θ * ((ssrwWalk b₀ m : ℝ) - a) - θ by ring]
        calc (r ^ (m + 1) * g (θ * ((ssrwWalk b₀ m : ℝ) - a) + θ) +
              r ^ (m + 1) * g (θ * ((ssrwWalk b₀ m : ℝ) - a) - θ)) / 2
            = r ^ m * (r * ((g (θ * ((ssrwWalk b₀ m : ℝ) - a) + θ) +
                g (θ * ((ssrwWalk b₀ m : ℝ) - a) - θ)) / 2)) := by rw [pow_succ]; ring
          _ = r ^ m * g (θ * ((ssrwWalk b₀ m : ℝ) - a)) := by rw [hg_step]
      · ring
    have h_isProb_pref : IsProbabilityMeasure (ssrwMeasure.map pref) :=
      ⟨by rw [Measure.map_apply hpref_meas MeasurableSet.univ]; simp⟩
    have hΦ_int : Integrable Φ ((ssrwMeasure.map pref).prod ssrwStepMeasure) :=
      Integrable.of_finite
    calc ∫ b, M (m + 1) b ∂ssrwMeasure
        = ∫ p, Φ p ∂(ssrwMeasure.map (fun b : ℕ → Bool ↦ (pref b, b m))) := by
            simp_rw [hMm1_eq]
            rw [integral_map hpair_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      _ = ∫ u, ∫ v, Φ (u, v) ∂ssrwStepMeasure ∂(ssrwMeasure.map pref) := by
            rw [hmap_pair, integral_prod Φ hΦ_int]
      _ = ∫ u, fm u ∂(ssrwMeasure.map pref) := by simp_rw [hcond]
      _ = ∫ b, M m b ∂ssrwMeasure := by
            simp_rw [hMm_eq]
            rw [integral_map hpref_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      _ = g ((i : ℝ) * θ / 2 - θ) := ih

/-- Stopped expectation identity for the hyperbolic simple symmetric random walk martingale at
`min (ssrwExitTime i b) n` for `i ≥ 1`. -/
theorem integral_stopped_ssrwCoshMartingale {i : ℕ} (hi : 1 ≤ i) (θ : ℝ) (n : ℕ) :
    ∫ b, ssrwCoshMartingale i θ (min (ssrwExitTime i b) n) b ∂ssrwMeasure =
      Real.cosh ((i : ℝ) * θ / 2 - θ) := by
  simp_rw [ssrwCoshMartingale_def]
  refine integral_stopped_martingale_aux hi Real.cosh_neg (fun x ↦ ?_) n
  have hsum : Real.cosh (x + θ) + Real.cosh (x - θ) = 2 * Real.cosh x * Real.cosh θ := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  rw [hsum]
  field_simp [(Real.cosh_pos θ).ne']

/-- Stopped expectation identity for the trigonometric simple symmetric random walk martingale at
`min (ssrwExitTime i b) n` for `i ≥ 1` and `θ ∈ (0, π / 2)`. -/
theorem integral_stopped_ssrwCosMartingale {i : ℕ} (hi : 1 ≤ i) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 2) (n : ℕ) :
    ∫ b, ssrwCosMartingale i θ (min (ssrwExitTime i b) n) b ∂ssrwMeasure =
      Real.cos ((i : ℝ) * θ / 2 - θ) := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], hθ1⟩
  simp_rw [ssrwCosMartingale_def]
  refine integral_stopped_martingale_aux hi Real.cos_neg (fun x ↦ ?_) n
  have hsum : Real.cos (x + θ) + Real.cos (x - θ) = 2 * Real.cos x * Real.cos θ := by
    rw [Real.cos_add, Real.cos_sub]; ring
  rw [hsum]
  field_simp [hcos_pos.ne']

private lemma abs_centered_ssrwWalk_truncExit_le {i : ℕ} (hi : 1 ≤ i) (n : ℕ) (b : ℕ → Bool) :
    |(ssrwWalk b (truncExit i n b) : ℝ) - ((i : ℝ) - 2) / 2| ≤ (i : ℝ) / 2 := by
  rcases ssrwWalk_truncExit_bounds hi n b with ⟨hlo, hhi⟩
  have hlo' : (-1 : ℝ) ≤ (ssrwWalk b (truncExit i n b) : ℝ) := by exact_mod_cast hlo
  have hhi' : (ssrwWalk b (truncExit i n b) : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast hhi
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma ae_abs_centered_ssrwExitTime {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ b ∂ssrwMeasure,
      |(ssrwWalk b (ssrwExitTime i b) : ℝ) - ((i : ℝ) - 2) / 2| = (i : ℝ) / 2 := by
  filter_upwards [ssrwExitTime_finite_ae hi] with b hwit
  let H : Set ℕ := {t : ℕ | ssrwWalk b t = -1 ∨ ssrwWalk b t = (i : ℤ) - 1}
  have hhit : ssrwWalk b (ssrwExitTime i b) = -1 ∨
      ssrwWalk b (ssrwExitTime i b) = (i : ℤ) - 1 := by
    rw [ssrwExitTime_def]
    exact Nat.sInf_mem (s := H) hwit
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) / 2 := by positivity
  rcases hhit with h1 | h2
  · rw [h1, Int.cast_neg, Int.cast_one,
      show (-1 : ℝ) - ((i : ℝ) - 2) / 2 = -((i : ℝ) / 2) by ring, abs_neg, abs_of_nonneg hi_nn]
  · rw [h2, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      show ((i : ℝ) - 1) - ((i : ℝ) - 2) / 2 = (i : ℝ) / 2 by ring, abs_of_nonneg hi_nn]

private lemma one_le_cosh_local (x : ℝ) : 1 ≤ Real.cosh x := by
  have hdiff : Real.cosh x - 1 = (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by
    rw [Real.cosh_eq]
    field_simp [(Real.exp_pos x).ne']
    have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [hexp]
  have hnn : 0 ≤ (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by positivity
  linarith

private lemma abs_inv_cosh_le_one (x : ℝ) : |(Real.cosh x)⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos x))]
  exact inv_le_one_of_one_le₀ (one_le_cosh_local x)

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  rw [← Real.cosh_abs x]
  have hdiff : Real.cosh y - Real.cosh |x| =
      (Real.exp y - Real.exp |x|) * (1 - Real.exp (-(y + |x|))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp y * Real.exp (-(y + |x|)) = Real.exp (-|x|) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp |x| * Real.exp (-(y + |x|)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [h1, h2]
  have he1 : 0 ≤ Real.exp y - Real.exp |x| := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
  have he2 : 0 ≤ 1 - Real.exp (-(y + |x|)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x]))
  linarith [div_nonneg (mul_nonneg he1 he2) (by norm_num : (0 : ℝ) ≤ 2)]

private lemma measurable_stopped_walk (i n : ℕ) :
    Measurable (fun b : ℕ → Bool ↦ ssrwWalk b (min (ssrwExitTime i b) n)) := by
  have hm_min : Measurable (fun b ↦ min (ssrwExitTime i b) n) :=
    (measurable_ssrwExitTime i).min measurable_const
  apply measurable_to_countable'
  intro z
  have hpre : (fun b ↦ ssrwWalk b (min (ssrwExitTime i b) n)) ⁻¹' {z} =
      ⋃ m ∈ Finset.range (n + 1),
        {b | min (ssrwExitTime i b) n = m} ∩ {b | ssrwWalk b m = z} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨min (ssrwExitTime i b) n, Nat.lt_succ_of_le (min_le_right _ _), rfl, hz⟩,
      fun ⟨m, _, hm, hz⟩ ↦ hm ▸ hz⟩
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    (hm_min (measurableSet_singleton m)).inter (measurable_ssrwWalk m (measurableSet_singleton z))

/-- Hyperbolic generating function of `1 + ssrwExitTime i` for `i ≥ 1` and `θ > 0`. -/
theorem integral_sech_one_add_ssrwExitTime {i : ℕ} (hi : 1 ≤ i) {θ : ℝ} (hθ : 0 < θ) :
    ∫ b, (Real.cosh θ)⁻¹ ^ (1 + ssrwExitTime i b) ∂ssrwMeasure =
      1 - Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2) := by
  have hsech_le : (Real.cosh θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh_local θ)
  have hsech_nn : 0 ≤ (Real.cosh θ)⁻¹ := inv_nonneg.mpr (Real.cosh_pos θ).le
  let F : ℕ → (ℕ → Bool) → ℝ := fun n b ↦ ssrwCoshMartingale i θ (min (ssrwExitTime i b) n) b
  let f : (ℕ → Bool) → ℝ := fun b ↦ ssrwCoshMartingale i θ (ssrwExitTime i b) b
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ by
    dsimp only [F]; simp_rw [ssrwCoshMartingale_def]
    exact (((measurable_ssrwExitTime i).min measurable_const).const_pow _).mul
      (Real.continuous_cosh.measurable.comp
        (measurable_const.mul ((Measurable.of_discrete.comp (measurable_stopped_walk i n)).sub
          measurable_const)))
  have hbound : ∀ n : ℕ, ∀ᵐ b ∂ssrwMeasure, ‖F n b‖ ≤ Real.cosh ((i : ℝ) * θ / 2) := by
    intro n
    filter_upwards [ae_min_ssrwExitTime_eq_truncExit hi n] with b hb
    dsimp only [F]
    rw [ssrwCoshMartingale_def, hb, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg hsech_nn _) (Real.cosh_pos _).le)]
    have hpow_le : (Real.cosh θ)⁻¹ ^ truncExit i n b ≤ 1 := pow_le_one₀ hsech_nn hsech_le
    have harg_le : |θ * ((ssrwWalk b (truncExit i n b) : ℝ) - ((i : ℝ) - 2) / 2)| ≤
        (i : ℝ) * θ / 2 := by
      rw [abs_mul, abs_of_pos hθ]
      calc θ * |(ssrwWalk b (truncExit i n b) : ℝ) - ((i : ℝ) - 2) / 2|
          ≤ θ * ((i : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (abs_centered_ssrwWalk_truncExit_le hi n b) hθ.le
        _ = (i : ℝ) * θ / 2 := by ring
    calc (Real.cosh θ)⁻¹ ^ truncExit i n b *
          Real.cosh (θ * ((ssrwWalk b (truncExit i n b) : ℝ) - ((i : ℝ) - 2) / 2))
        ≤ 1 * Real.cosh ((i : ℝ) * θ / 2) :=
          mul_le_mul hpow_le (cosh_le_cosh_of_abs_le harg_le) (Real.cosh_pos _).le zero_le_one
      _ = Real.cosh ((i : ℝ) * θ / 2) := one_mul _
  have htend : ∀ᵐ b ∂ssrwMeasure, Tendsto (fun n ↦ F n b) atTop (𝓝 (f b)) :=
    Filter.Eventually.of_forall fun b ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop (ssrwExitTime i b)] with n hn
      dsimp only [F, f]; rw [min_eq_left hn]
  have hdct := tendsto_integral_of_dominated_convergence
    (fun _ ↦ Real.cosh ((i : ℝ) * θ / 2)) (fun n ↦ (hF_meas n).aestronglyMeasurable)
    (integrable_const _) hbound htend
  have hconst_tend : Tendsto (fun n ↦ ∫ b, F n b ∂ssrwMeasure) atTop
      (𝓝 (Real.cosh ((i : ℝ) * θ / 2 - θ))) := by
    simp_rw [F, integral_stopped_ssrwCoshMartingale hi θ]
    exact tendsto_const_nhds
  have hf_int_eq : ∫ b, f b ∂ssrwMeasure = Real.cosh ((i : ℝ) * θ / 2 - θ) :=
    tendsto_nhds_unique hdct hconst_tend
  have hf_ae : f =ᵐ[ssrwMeasure] fun b ↦
      Real.cosh ((i : ℝ) * θ / 2) * (Real.cosh θ)⁻¹ ^ ssrwExitTime i b := by
    filter_upwards [ae_abs_centered_ssrwExitTime hi] with b habs
    dsimp only [f]
    rw [ssrwCoshMartingale_def, ← Real.cosh_abs (θ * _), abs_mul, abs_of_pos hθ, habs,
      show θ * ((i : ℝ) / 2) = (i : ℝ) * θ / 2 by ring, mul_comm]
  rw [integral_congr_ae hf_ae, integral_const_mul] at hf_int_eq
  have htau_int : ∫ b, (Real.cosh θ)⁻¹ ^ ssrwExitTime i b ∂ssrwMeasure =
      Real.cosh ((i : ℝ) * θ / 2 - θ) / Real.cosh ((i : ℝ) * θ / 2) := by
    rw [eq_div_iff (Real.cosh_pos _).ne', mul_comm]; exact hf_int_eq
  simp_rw [pow_add, pow_one]
  rw [integral_const_mul, htau_int, Real.cosh_sub, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos θ).ne', (Real.cosh_pos ((i : ℝ) * θ / 2)).ne']

private lemma sec_ssrwExitTime_int_and_val {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2)) :
    Integrable (fun b ↦ (Real.cos θ)⁻¹ ^ ssrwExitTime i b) ssrwMeasure ∧
      ∫ b, (Real.cos θ)⁻¹ ^ (1 + ssrwExitTime i b) ∂ssrwMeasure =
        1 + Real.tan θ * Real.tan ((i : ℝ) * θ / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pik : θ < Real.pi / (k : ℝ) := (lt_min_iff.mp hθ1).1
  have hθ_pi2 : θ < Real.pi / 2 := (lt_min_iff.mp hθ1).2
  have hiθ_lt : (i : ℝ) * θ / 2 < Real.pi / 2 := by
    have hkθ : θ * (k : ℝ) < Real.pi := (lt_div_iff₀ hk_pos).mp hθ_pik
    have hik_r : (i : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hik
    nlinarith
  have hcos_θ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_pi2⟩
  have hcos_i_pos : 0 < Real.cos ((i : ℝ) * θ / 2) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < (i : ℝ) * θ / 2 by positivity], hiθ_lt⟩
  have hsec_ge_one : 1 ≤ (Real.cos θ)⁻¹ := (one_le_inv₀ hcos_θ_pos).mpr (Real.cos_le_one θ)
  let g : ℕ → (ℕ → Bool) → ℝ := fun n b ↦ (Real.cos θ)⁻¹ ^ min (ssrwExitTime i b) n
  let F : ℕ → (ℕ → Bool) → ℝ := fun n b ↦ ssrwCosMartingale i θ (min (ssrwExitTime i b) n) b
  let f : (ℕ → Bool) → ℝ := fun b ↦ ssrwCosMartingale i θ (ssrwExitTime i b) b
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
    ((measurable_ssrwExitTime i).min measurable_const).const_pow _
  have hg_int : ∀ n : ℕ, Integrable (g n) ssrwMeasure := fun n ↦ by
    refine (integrable_const ((Real.cos θ)⁻¹ ^ n)).mono' (hg_meas n).aestronglyMeasurable ?_
    filter_upwards with b
    dsimp only [g]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ hsec_ge_one (min_le_right _ _)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ by
    dsimp only [F]; simp_rw [ssrwCosMartingale_def]
    exact (hg_meas n).mul (Real.continuous_cos.measurable.comp
      (measurable_const.mul ((Measurable.of_discrete.comp (measurable_stopped_walk i n)).sub
        measurable_const)))
  have hF_int : ∀ n : ℕ, Integrable (F n) ssrwMeasure := fun n ↦ by
    refine (hg_int n).mono' (hF_meas n).aestronglyMeasurable ?_
    filter_upwards with b
    dsimp only [F]
    rw [ssrwCosMartingale_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ g n b by dsimp only [g]; positivity)]
    exact mul_le_of_le_one_right (by dsimp only [g]; positivity) (Real.abs_cos_le_one _)
  have hg_bound : ∀ n : ℕ,
      ∫ b, g n b ∂ssrwMeasure ≤
        Real.cos ((i : ℝ) * θ / 2 - θ) / Real.cos ((i : ℝ) * θ / 2) := by
    intro n
    have hae_le : (fun b ↦ Real.cos ((i : ℝ) * θ / 2) * g n b) ≤ᵐ[ssrwMeasure] F n := by
      filter_upwards [ae_min_ssrwExitTime_eq_truncExit hi n] with b hb
      dsimp only [g, F]
      rw [ssrwCosMartingale_def, hb, mul_comm (Real.cos ((i : ℝ) * θ / 2))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.cos_abs (θ * _)]
      have habs_le : |θ * ((ssrwWalk b (truncExit i n b) : ℝ) - ((i : ℝ) - 2) / 2)| ≤
          (i : ℝ) * θ / 2 := by
        rw [abs_mul, abs_of_pos hθ0]
        calc θ * |(ssrwWalk b (truncExit i n b) : ℝ) - ((i : ℝ) - 2) / 2|
            ≤ θ * ((i : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (abs_centered_ssrwWalk_truncExit_le hi n b) hθ0.le
          _ = (i : ℝ) * θ / 2 := by ring
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_le
    have hint_le := integral_mono_ae ((hg_int n).const_mul _) (hF_int n) hae_le
    rw [integral_const_mul, integral_stopped_ssrwCosMartingale hi hθ0 hθ_pi2 n] at hint_le
    rwa [le_div_iff₀ hcos_i_pos, mul_comm]
  have htau_int : Integrable (fun b ↦ (Real.cos θ)⁻¹ ^ ssrwExitTime i b) ssrwMeasure := by
    let ge : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun n b ↦ ENNReal.ofReal (g n b)
    have hge_mono : Monotone ge := fun m n hmn b ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hsec_ge_one (min_le_min_left _ hmn))
    have hge_sup : ∀ b, (⨆ n : ℕ, ge n b) =
        ENNReal.ofReal ((Real.cos θ)⁻¹ ^ ssrwExitTime i b) := fun b ↦ by
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_right₀ hsec_ge_one (min_le_left _ _))) ?_
      calc ENNReal.ofReal ((Real.cos θ)⁻¹ ^ ssrwExitTime i b)
          = ge (ssrwExitTime i b) b := by simp [ge, g]
        _ ≤ ⨆ n : ℕ, ge n b := le_iSup (fun n ↦ ge n b) (ssrwExitTime i b)
    have hlint : ∫⁻ b, ENNReal.ofReal ((Real.cos θ)⁻¹ ^ ssrwExitTime i b) ∂ssrwMeasure < ⊤ := by
      simp_rw [← hge_sup]
      rw [lintegral_iSup (fun n ↦ (hg_meas n).ennreal_ofReal) hge_mono]
      refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
        (ENNReal.ofReal_lt_top (r := Real.cos ((i : ℝ) * θ / 2 - θ) / Real.cos ((i : ℝ) * θ / 2)))
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n)
        (Filter.Eventually.of_forall fun b ↦ by dsimp only [g]; positivity)]
      exact ENNReal.ofReal_le_ofReal (hg_bound n)
    refine ⟨((measurable_ssrwExitTime i).const_pow _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [fun b ↦ Real.eNorm_eq_ofReal (show 0 ≤ (Real.cos θ)⁻¹ ^ ssrwExitTime i b by
      positivity)]
    exact hlint
  refine ⟨htau_int, ?_⟩
  have hbound : ∀ n : ℕ, ∀ᵐ b ∂ssrwMeasure, ‖F n b‖ ≤ (Real.cos θ)⁻¹ ^ ssrwExitTime i b := by
    intro n; filter_upwards with b
    dsimp only [F]
    rw [ssrwCosMartingale_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (pow_le_pow_right₀ hsec_ge_one (min_le_left _ _))
  have htend : ∀ᵐ b ∂ssrwMeasure, Tendsto (fun n ↦ F n b) atTop (𝓝 (f b)) :=
    Filter.Eventually.of_forall fun b ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop (ssrwExitTime i b)] with n hn
      dsimp only [F, f]; rw [min_eq_left hn]
  have hdct := tendsto_integral_of_dominated_convergence
    (fun b ↦ (Real.cos θ)⁻¹ ^ ssrwExitTime i b) (fun n ↦ (hF_meas n).aestronglyMeasurable)
    htau_int hbound htend
  have hconst_tend : Tendsto (fun n ↦ ∫ b, F n b ∂ssrwMeasure) atTop
      (𝓝 (Real.cos ((i : ℝ) * θ / 2 - θ))) := by
    simp_rw [F, integral_stopped_ssrwCosMartingale hi hθ0 hθ_pi2]
    exact tendsto_const_nhds
  have hf_int_eq : ∫ b, f b ∂ssrwMeasure = Real.cos ((i : ℝ) * θ / 2 - θ) :=
    tendsto_nhds_unique hdct hconst_tend
  have hf_ae : f =ᵐ[ssrwMeasure] fun b ↦
      Real.cos ((i : ℝ) * θ / 2) * (Real.cos θ)⁻¹ ^ ssrwExitTime i b := by
    filter_upwards [ae_abs_centered_ssrwExitTime hi] with b habs
    dsimp only [f]
    rw [ssrwCosMartingale_def, ← Real.cos_abs (θ * _), abs_mul, abs_of_pos hθ0, habs,
      show θ * ((i : ℝ) / 2) = (i : ℝ) * θ / 2 by ring, mul_comm]
  rw [integral_congr_ae hf_ae, integral_const_mul] at hf_int_eq
  have htau_val : ∫ b, (Real.cos θ)⁻¹ ^ ssrwExitTime i b ∂ssrwMeasure =
      Real.cos ((i : ℝ) * θ / 2 - θ) / Real.cos ((i : ℝ) * θ / 2) := by
    rw [eq_div_iff hcos_i_pos.ne', mul_comm]; exact hf_int_eq
  simp_rw [pow_add, pow_one]
  rw [integral_const_mul, htau_val, Real.cos_sub, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp [hcos_θ_pos.ne', hcos_i_pos.ne']

/-- Integrability of `(cos θ)⁻¹ ^ (1 + ssrwExitTime i b)` under `ssrwMeasure` for `1 ≤ i < k` and
`0 < θ < min (π / k, π / 2)`. -/
theorem integrable_sec_one_add_ssrwExitTime {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2)) :
    Integrable (fun b ↦ (Real.cos θ)⁻¹ ^ (1 + ssrwExitTime i b)) ssrwMeasure := by
  simp_rw [pow_add, pow_one]
  exact (sec_ssrwExitTime_int_and_val hi hik hθ0 hθ1).1.const_mul _

/-- Trigonometric generating function of `1 + ssrwExitTime i` for `1 ≤ i < k` and
`0 < θ < min (π / k, π / 2)`. -/
theorem integral_sec_one_add_ssrwExitTime {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2)) :
    ∫ b, (Real.cos θ)⁻¹ ^ (1 + ssrwExitTime i b) ∂ssrwMeasure =
      1 + Real.tan θ * Real.tan ((i : ℝ) * θ / 2) :=
  (sec_ssrwExitTime_int_and_val hi hik hθ0 hθ1).2

end SSRWMartingales

/-! ### 3. Compound geometric generating functions, inverse range products, and blocks -/

section CompoundGeometricAndProducts

/-- Integrability of `z ^ excursionY i` under `orrwExcursionMeasure c` for `c > 0` and
`|(c / (1 + c)) * z| < 1`. -/
theorem integrable_pow_excursionY {c z : ℝ} (hc : 0 < c) (i : ℕ)
    (hz : |(c / (1 + c)) * z| < 1) :
    Integrable (fun ξ ↦ z ^ excursionY i ξ) (orrwExcursionMeasure c) := by
  rcases orrwBoundaryProb_facts hc with ⟨_, hp_ne, h1p⟩
  have hgeom_int : Integrable (fun n : ℕ ↦ z ^ n) (geometricMeasure (orrwBoundaryProb c)) := by
    rw [TauCeti.Probability.integrable_pow_geometricMeasure_iff hp_ne, h1p]; exact hz
  exact (integrable_map_measure (measurable_id.const_pow z).aestronglyMeasurable
    (measurable_excursionY i).aemeasurable).mp ((hasLaw_excursionY hc i).map_eq.symm ▸ hgeom_int)

/-- Probability-generating function of `excursionY i` under `orrwExcursionMeasure c` for `c > 0`
and `|(c / (1 + c)) * z| < 1`. -/
theorem integral_pow_excursionY {c z : ℝ} (hc : 0 < c) (i : ℕ)
    (hz : |(c / (1 + c)) * z| < 1) :
    ∫ ξ, z ^ excursionY i ξ ∂(orrwExcursionMeasure c) = 1 / (1 + c - c * z) := by
  rcases orrwBoundaryProb_facts hc with ⟨hp_coe, hp_ne, h1p⟩
  have hpgf := TauCeti.Probability.HasLaw.pgf_eq (hasLaw_excursionY hc i) z
  rw [TauCeti.Probability.pgf_def] at hpgf
  rw [hpgf, TauCeti.Probability.pgf_geometricMeasure hp_ne (by rwa [h1p]), h1p, hp_coe]
  have hc1 : 1 + c ≠ 0 := by linarith
  have hden : 1 + c - c * z ≠ 0 := by
    have hlt : (c / (1 + c)) * z < 1 := lt_of_abs_lt hz
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)] at hlt
    linarith
  field_simp

private lemma iIndepFun_integrable_prod {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} (hind : iIndepFun Y μ)
    (hmeas : ∀ j, Measurable (Y j)) (s : Finset ι)
    (hint : ∀ j ∈ s, Integrable (Y j) μ) :
    Integrable (fun ω ↦ ∏ j ∈ s, Y j ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hind_as : IndepFun (Y a) (fun ω ↦ ∏ j ∈ s, Y j ω) μ := by
      have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
      have hst := hind.indepFun_finset {a} s hdisj hmeas
      have h1 : Y a = (fun f : ({a} : Finset ι) → ℝ ↦ f ⟨a, Finset.mem_singleton_self a⟩) ∘
          (fun ω (x : ({a} : Finset ι)) ↦ Y x.1 ω) := rfl
      have h2 : (fun ω ↦ ∏ j ∈ s, Y j ω) =
          (fun f : s → ℝ ↦ ∏ x : s, f x) ∘ (fun ω (x : s) ↦ Y x.1 ω) := by
        ext ω; exact (Finset.prod_coe_sort s fun j ↦ Y j ω).symm
      rw [h1, h2]
      exact hst.comp (measurable_pi_apply _)
        (Finset.measurable_prod Finset.univ fun x _ ↦ measurable_pi_apply x)
    exact hind_as.integrable_mul (hint a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

private lemma excursion_compound_lintegral {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (i : ℕ)
    (htau : Integrable (fun b ↦ r ^ (1 + ssrwExitTime i b)) ssrwMeasure)
    (hz : (c / (1 + c)) * (∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1) :
    ∫⁻ ξ, ENNReal.ofReal (r ^ excursionRep i ξ) ∂(orrwExcursionMeasure c) =
      ENNReal.ofReal (r / (1 + c - c * ∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure)) := by
  let z : ℝ := ∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure
  have hz_nn : 0 ≤ z := integral_nonneg fun _ ↦ by positivity
  have hz_abs : |(c / (1 + c)) * z| < 1 := by rwa [abs_of_nonneg (by positivity)]
  let μg : Measure ℕ := geometricMeasure (orrwBoundaryProb c)
  let σ : Measure (ℕ → ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ ssrwMeasure
  let G : ℕ × (ℕ → ℕ → Bool) → ℝ := fun q ↦
    r ^ (1 + ∑ j ∈ Finset.range q.1, (1 + ssrwExitTime i (q.2 j)))
  have hG_meas : Measurable G := by
    have hsum : Measurable (fun q : ℕ × (ℕ → ℕ → Bool) ↦
        ∑ j ∈ Finset.range q.1, (1 + ssrwExitTime i (q.2 j))) := by
      apply measurable_to_countable'
      intro m
      have hpre : (fun q : ℕ × (ℕ → ℕ → Bool) ↦
            ∑ j ∈ Finset.range q.1, (1 + ssrwExitTime i (q.2 j))) ⁻¹' {m} =
          ⋃ y : ℕ, ({y} : Set ℕ) ×ˢ
            {u | ∑ j ∈ Finset.range y, (1 + ssrwExitTime i (u j)) = m} := by ext q; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun y ↦ (measurableSet_singleton y).prod
        ((Finset.measurable_sum (Finset.range y) fun j _ ↦
          measurable_const.add ((measurable_ssrwExitTime i).comp (measurable_pi_apply j)))
          (measurableSet_singleton m))
    exact (measurable_const.add hsum).const_pow r
  have hmp : MeasurePreserving (fun ξ : ℕ → ℕ × (ℕ → ℕ → Bool) ↦ ξ i)
      (orrwExcursionMeasure c) (μg.prod σ) := by
    rw [orrwExcursionMeasure_def]; exact measurePreserving_eval_infinitePi _ i
  have hcomp : ∀ ξ, ENNReal.ofReal (r ^ excursionRep i ξ) = ENNReal.ofReal (G (ξ i)) := fun ξ ↦ by
    simp [G, excursionRep_def, excursionY_def, excursionTau_def]
  simp_rw [hcomp]
  rw [hmp.lintegral_comp hG_meas.ennreal_ofReal,
    lintegral_prod _ hG_meas.ennreal_ofReal.aemeasurable]
  have hσ_indep : iIndepFun (fun j (u : ℕ → ℕ → Bool) ↦ 1 + ssrwExitTime i (u j)) σ :=
    iIndepFun_infinitePi fun _ ↦ measurable_const.add (measurable_ssrwExitTime i)
  have hσ_factor_int : ∀ j : ℕ, Integrable (fun u : ℕ → ℕ → Bool ↦
      r ^ (1 + ssrwExitTime i (u j))) σ := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ssrwMeasure) j).integrable_comp_of_integrable
      (g := fun b ↦ r ^ (1 + ssrwExitTime i b)) htau
  have hσ_factor_val : ∀ j : ℕ, ∫ u, r ^ (1 + ssrwExitTime i (u j)) ∂σ = z := fun j ↦ by
    dsimp only [z]
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ssrwMeasure) j).map_eq,
      integral_map (measurable_pi_apply j).aemeasurable
        ((measurable_const.add (measurable_ssrwExitTime i)).const_pow r).aestronglyMeasurable]
  have hinner : ∀ y : ℕ,
      ∫⁻ u, ENNReal.ofReal (G (y, u)) ∂σ = ENNReal.ofReal (r * z ^ y) := fun y ↦ by
    have hGy_int : Integrable (fun u ↦ G (y, u)) σ := by
      have heq : (fun u ↦ G (y, u)) = fun u ↦
          r * ∏ j ∈ Finset.range y, r ^ (1 + ssrwExitTime i (u j)) := by
        ext u; dsimp only [G]; rw [pow_add, pow_one, Finset.prod_pow_eq_pow_sum]
      rw [heq]
      exact (iIndepFun_integrable_prod
        (hσ_indep.comp (fun _ n ↦ r ^ n) fun _ ↦ measurable_id.const_pow r)
        (fun j ↦ (measurable_const.add ((measurable_ssrwExitTime i).comp
          (measurable_pi_apply j))).const_pow r)
        (Finset.range y) (fun j _ ↦ hσ_factor_int j)).const_mul r
    have hGy_val : ∫ u, G (y, u) ∂σ = r * z ^ y := by
      have heq : (fun u ↦ G (y, u)) = fun u ↦
          r * r ^ (∑ j ∈ Finset.range y, (1 + ssrwExitTime i (u j))) := by
        ext u; dsimp only [G]; rw [pow_add, pow_one]
      rw [heq, integral_const_mul]
      have hpgf := TauCeti.Probability.iIndepFun.pgf_sum hσ_indep (Finset.range y) r
        fun j _ ↦ hσ_factor_int j
      simp only [TauCeti.Probability.pgf_def, Finset.sum_apply] at hpgf
      rw [hpgf]; simp [hσ_factor_val]
    rw [← ofReal_integral_eq_lintegral_ofReal hGy_int
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [G]; positivity), hGy_val]
  simp_rw [hinner]
  have hlawY := (hasLaw_excursionY hc i).map_eq
  have hY_int : Integrable (fun y : ℕ ↦ r * z ^ y) μg := by
    dsimp only [μg]
    rw [← hlawY, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_excursionY i).aemeasurable]
    exact (integrable_pow_excursionY hc i hz_abs).const_mul r
  have hY_val : ∫ y : ℕ, r * z ^ y ∂μg = r / (1 + c - c * z) := by
    dsimp only [μg]
    rw [← hlawY, integral_map (measurable_excursionY i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
      integral_const_mul, integral_pow_excursionY hc i hz_abs, mul_one_div]
  rw [← ofReal_integral_eq_lintegral_ofReal hY_int
    (Filter.Eventually.of_forall fun _ ↦ by positivity), hY_val]

/-- Integrability of `r ^ excursionRep i` under `orrwExcursionMeasure c` when `c > 0`, `r > 0`,
and `(c / (1 + c)) * 𝔼[r ^ (1 + τ_i)] < 1`. -/
theorem integrable_pow_excursionRep {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (i : ℕ)
    (htau : Integrable (fun b ↦ r ^ (1 + ssrwExitTime i b)) ssrwMeasure)
    (hz : (c / (1 + c)) * (∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1) :
    Integrable (fun ξ ↦ r ^ excursionRep i ξ) (orrwExcursionMeasure c) := by
  refine ⟨((measurable_excursionRep i).const_pow r).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [fun ξ ↦ Real.eNorm_eq_ofReal (show 0 ≤ r ^ excursionRep i ξ by positivity)]
  rw [excursion_compound_lintegral hc hr i htau hz]
  exact ENNReal.ofReal_lt_top

/-- Compound geometric generating function `𝔼[r ^ excursionRep i] = r / (1 + c - c * z)` under
`orrwExcursionMeasure c`. -/
theorem integral_pow_excursionRep {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (i : ℕ)
    (htau : Integrable (fun b ↦ r ^ (1 + ssrwExitTime i b)) ssrwMeasure)
    (hz : (c / (1 + c)) * (∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1) :
    ∫ ξ, r ^ excursionRep i ξ ∂(orrwExcursionMeasure c) =
      r / (1 + c - c * ∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    ((measurable_excursionRep i).const_pow r).aestronglyMeasurable,
    excursion_compound_lintegral hc hr i htau hz]
  have hden_pos : 0 < 1 + c - c * ∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure := by
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)] at hz; linarith
  exact ENNReal.toReal_ofReal (div_pos hr hden_pos).le

/-- Integrability of `r ^ rangeIncrement X i` under `P` for an ORRW when `r > 0` and
`(c / (1 + c)) * 𝔼[r ^ (1 + τ_i)] < 1`. -/
theorem IsOnceReinforcedWalk.integrable_pow_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c r : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) (hr : 0 < r)
    (htau : Integrable (fun b ↦ r ^ (1 + ssrwExitTime i b)) ssrwMeasure)
    (hz : (c / (1 + c)) * (∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1) :
    Integrable (fun ω ↦ r ^ rangeIncrement X i ω) P :=
  ((hX.identDistrib_rangeIncrement hi).comp (measurable_id.const_pow r)).integrable_iff.mpr
    (integrable_pow_excursionRep hX.pos_param hr i htau hz)

/-- Expectation of `r ^ rangeIncrement X i` under `P` for an ORRW when `r > 0` and
`(c / (1 + c)) * 𝔼[r ^ (1 + τ_i)] < 1`. -/
theorem IsOnceReinforcedWalk.integral_pow_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c r : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) (hr : 0 < r)
    (htau : Integrable (fun b ↦ r ^ (1 + ssrwExitTime i b)) ssrwMeasure)
    (hz : (c / (1 + c)) * (∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1) :
    ∫ ω, r ^ rangeIncrement X i ω ∂P =
      r / (1 + c - c * ∫ b, r ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) :=
  ((hX.identDistrib_rangeIncrement hi).comp (measurable_id.const_pow r)).integral_eq.trans
    (integral_pow_excursionRep hX.pos_param hr i htau hz)

private lemma tanh_pos_of_pos_local {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_pos ?_ (Real.cosh_pos x)
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

/-- Integrability of `(cosh θ)⁻¹ ^ rangeIncrement X i` under `P`. -/
theorem IsOnceReinforcedWalk.integrable_sech_pow_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    (i : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (Real.cosh θ)⁻¹ ^ rangeIncrement X i ω) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact TauCeti.Probability.integrable_pow_of_abs_le_one
    (measurable_rangeIncrement hX.measurable_walk i).aemeasurable (abs_inv_cosh_le_one θ)

/-- Closed-form hyperbolic generating function of a single inverse range increment
`rangeIncrement X i` for `i ≥ 1` and `θ > 0`. -/
theorem IsOnceReinforcedWalk.integral_sech_pow_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, (Real.cosh θ)⁻¹ ^ rangeIncrement X i ω ∂P =
      (Real.cosh θ)⁻¹ / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)) := by
  have htau_int : Integrable (fun b ↦ (Real.cosh θ)⁻¹ ^ (1 + ssrwExitTime i b)) ssrwMeasure :=
    TauCeti.Probability.integrable_pow_of_abs_le_one
      (measurable_const.add (measurable_ssrwExitTime i)).aemeasurable (abs_inv_cosh_le_one θ)
  have ht1 : 0 < Real.tanh θ := tanh_pos_of_pos_local hθ
  have ht2 : 0 < Real.tanh ((i : ℝ) * θ / 2) := tanh_pos_of_pos_local (by positivity)
  have hz_lt : (c / (1 + c)) *
      (∫ b, (Real.cosh θ)⁻¹ ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1 := by
    rw [integral_sech_one_add_ssrwExitTime hi hθ, div_mul_eq_mul_div,
      div_lt_one (by linarith [hX.pos_param])]
    nlinarith [hX.pos_param, mul_pos ht1 ht2]
  rw [hX.integral_pow_rangeIncrement hi (inv_pos.mpr (Real.cosh_pos θ)) htau_int hz_lt,
    integral_sech_one_add_ssrwExitTime hi hθ]
  congr 1; ring

/-- Integrability of `(cos θ)⁻¹ ^ rangeIncrement X i` under `P` for `1 ≤ i < k`,
`0 < θ < min (π / k, π / 2)`, and `c * tan θ * tan (i θ / 2) < 1`. -/
theorem IsOnceReinforcedWalk.integrable_sec_pow_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2))
    (htan : c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2) < 1) :
    Integrable (fun ω ↦ (Real.cos θ)⁻¹ ^ rangeIncrement X i ω) P := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], (lt_min_iff.mp hθ1).2⟩
  have hz_lt : (c / (1 + c)) *
      (∫ b, (Real.cos θ)⁻¹ ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1 := by
    rw [integral_sec_one_add_ssrwExitTime hi hik hθ0 hθ1, div_mul_eq_mul_div,
      div_lt_one (by linarith [hX.pos_param])]
    linarith
  exact hX.integrable_pow_rangeIncrement hi (inv_pos.mpr hcos_pos)
    (integrable_sec_one_add_ssrwExitTime hi hik hθ0 hθ1) hz_lt

/-- Closed-form trigonometric generating function of a single inverse range increment
`rangeIncrement X i` for `1 ≤ i < k`, `0 < θ < min (π / k, π / 2)`, and
`c * tan θ * tan (i θ / 2) < 1`. -/
theorem IsOnceReinforcedWalk.integral_sec_pow_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2))
    (htan : c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2) < 1) :
    ∫ ω, (Real.cos θ)⁻¹ ^ rangeIncrement X i ω ∂P =
      (Real.cos θ)⁻¹ / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2)) := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ0], (lt_min_iff.mp hθ1).2⟩
  have hz_lt : (c / (1 + c)) *
      (∫ b, (Real.cos θ)⁻¹ ^ (1 + ssrwExitTime i b) ∂ssrwMeasure) < 1 := by
    rw [integral_sec_one_add_ssrwExitTime hi hik hθ0 hθ1, div_mul_eq_mul_div,
      div_lt_one (by linarith [hX.pos_param])]
    linarith
  rw [hX.integral_pow_rangeIncrement hi (inv_pos.mpr hcos_pos)
      (integrable_sec_one_add_ssrwExitTime hi hik hθ0 hθ1) hz_lt,
    integral_sec_one_add_ssrwExitTime hi hik hθ0 hθ1]
  congr 1; ring

private lemma integrable_and_integral_pow_sum_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {a b : ℕ} (ha : 1 ≤ a) (r : ℝ)
    (hint : ∀ i ∈ Finset.Ico a b, Integrable (fun ω ↦ r ^ rangeIncrement X i ω) P) :
    Integrable (fun ω ↦ r ^ (∑ i ∈ Finset.Ico a b, rangeIncrement X i ω)) P ∧
      ∫ ω, r ^ (∑ i ∈ Finset.Ico a b, rangeIncrement X i ω) ∂P =
        ∏ i ∈ Finset.Ico a b, ∫ ω, r ^ rangeIncrement X i ω ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let emb : {i : ℕ // i ∈ Finset.Ico a b} ↪ {i : ℕ // 1 ≤ i} :=
    ⟨fun x ↦ ⟨x.1, ha.trans (Finset.mem_Ico.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset {i : ℕ // 1 ≤ i} := (Finset.Ico a b).attach.map emb
  have hsum_eq : ∀ ω, (∑ i ∈ Finset.Ico a b, rangeIncrement X i ω) =
      ∑ idx ∈ S, rangeIncrement X idx.1 ω := fun ω ↦ by
    dsimp only [S]; rw [Finset.sum_map]
    exact (Finset.sum_attach (Finset.Ico a b) fun i ↦ rangeIncrement X i ω).symm
  have hprod_eq : (∏ i ∈ Finset.Ico a b, ∫ ω, r ^ rangeIncrement X i ω ∂P) =
      ∏ idx ∈ S, ∫ ω, r ^ rangeIncrement X idx.1 ω ∂P := by
    dsimp only [S]; rw [Finset.prod_map]
    exact (Finset.prod_attach (Finset.Ico a b) fun i ↦ ∫ ω, r ^ rangeIncrement X i ω ∂P).symm
  have hint_S : ∀ idx ∈ S, Integrable (fun ω ↦ r ^ rangeIncrement X idx.1 ω) P := by
    intro idx hidx
    rcases Finset.mem_map.mp hidx with ⟨⟨i, hi⟩, _, rfl⟩
    exact hint i hi
  refine ⟨?_, ?_⟩
  · simp_rw [hsum_eq, ← Finset.prod_pow_eq_pow_sum]
    exact iIndepFun_integrable_prod
      (hX.iIndepFun_rangeIncrement.comp (fun _ n ↦ r ^ n) fun _ ↦ measurable_id.const_pow r)
      (fun idx ↦ (measurable_rangeIncrement hX.measurable_walk idx.1).const_pow r) S hint_S
  · simp_rw [hsum_eq]
    have hpgf := TauCeti.Probability.iIndepFun.pgf_sum hX.iIndepFun_rangeIncrement S r hint_S
    simp only [TauCeti.Probability.pgf_def, Finset.sum_apply] at hpgf
    rw [hpgf, hprod_eq]

/-- Integrability of `(cosh θ)⁻¹ ^ invRange X k ω` under `P`. -/
theorem IsOnceReinforcedWalk.integrable_sech_pow_invRange {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    (k : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (Real.cosh θ)⁻¹ ^ invRange X k ω) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact TauCeti.Probability.integrable_pow_of_abs_le_one
    (measurable_invRange hX.measurable_walk k).aemeasurable (abs_inv_cosh_le_one θ)

/-- Closed-form hyperbolic generating function of the inverse range `invRange X k` for `k ≥ 1` and
`θ > 0`. -/
theorem IsOnceReinforcedWalk.phiGenFun_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    phiGenFun P X k θ = phiClosedProd c k θ := by
  rw [phiGenFun_def]
  have hae : (fun ω ↦ (Real.cosh θ)⁻¹ ^ invRange X k ω) =ᵐ[P]
      fun ω ↦ (Real.cosh θ)⁻¹ *
        (Real.cosh θ)⁻¹ ^ (∑ i ∈ Finset.Ico 1 k, rangeIncrement X i ω) := by
    filter_upwards [hX.ae_invRange_eq_one_add_sum] with ω hω
    rw [hω k hk, pow_add, pow_one]
  rw [integral_congr_ae hae, integral_const_mul,
    (integrable_and_integral_pow_sum_Ico hX le_rfl (Real.cosh θ)⁻¹
      fun i _ ↦ hX.integrable_sech_pow_rangeIncrement i θ).2]
  have hprod : ∏ i ∈ Finset.Ico 1 k, ∫ ω, (Real.cosh θ)⁻¹ ^ rangeIncrement X i ω ∂P =
      ∏ i ∈ Finset.Ico 1 k,
        ((Real.cosh θ)⁻¹ * (1 / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)))) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hX.integral_sech_pow_rangeIncrement (Finset.mem_Ico.mp hi).1 hθ, div_eq_mul_one_div]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hk, phiClosedProd_def]

private lemma tan_i_lt_one_of_km1 {c θ : ℝ} (hc : 0 < c) {i k : ℕ} (hik : i < k)
    (hθ0 : 0 < θ) (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2))
    (htan : c * Real.tan θ * Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) < 1) :
    c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2) < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_le i |>.trans_lt hik)
  have hkθ : θ * (k : ℝ) < Real.pi := (lt_div_iff₀ hk_pos).mp (lt_min_iff.mp hθ1).1
  have hkm1_lt : ((k - 1 : ℕ) : ℝ) * θ / 2 < Real.pi / 2 := by
    have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    nlinarith
  have hi_le : (i : ℝ) * θ / 2 ≤ ((k - 1 : ℕ) : ℝ) * θ / 2 := by
    have hle : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith
  have htan_mono : Real.tan ((i : ℝ) * θ / 2) ≤ Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ (i : ℝ) * θ / 2 by positivity],
        hi_le.trans_lt hkm1_lt⟩
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * θ / 2 by positivity],
        hkm1_lt⟩
      hi_le
  have htanθ_pos : 0 < Real.tan θ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 (lt_min_iff.mp hθ1).2
  exact (mul_le_mul_of_nonneg_left htan_mono (by positivity)).trans_lt htan

/-- Integrability of `(cos θ)⁻¹ ^ invRange X k ω` under `P` in the admissible trigonometric
parameter regime. -/
theorem IsOnceReinforcedWalk.integrable_sec_pow_invRange {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2))
    (htan : c * Real.tan θ * Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) < 1) :
    Integrable (fun ω ↦ (Real.cos θ)⁻¹ ^ invRange X k ω) P := by
  have hsum_int := (integrable_and_integral_pow_sum_Ico hX le_rfl (Real.cos θ)⁻¹
    fun i hi ↦ hX.integrable_sec_pow_rangeIncrement (Finset.mem_Ico.mp hi).1
      (Finset.mem_Ico.mp hi).2 hθ0 hθ1
      (tan_i_lt_one_of_km1 hX.pos_param (Finset.mem_Ico.mp hi).2 hθ0 hθ1 htan)).1.const_mul
    (Real.cos θ)⁻¹
  refine hsum_int.congr ?_
  filter_upwards [hX.ae_invRange_eq_one_add_sum] with ω hω
  rw [hω k hk, pow_add, pow_one]

/-- Closed-form trigonometric generating function of the inverse range `invRange X k` in the
admissible trigonometric parameter regime. -/
theorem IsOnceReinforcedWalk.psiGenFun_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2))
    (htan : c * Real.tan θ * Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) < 1) :
    psiGenFun P X k θ = psiClosedProd c k θ := by
  rw [psiGenFun_def]
  have hae : (fun ω ↦ (Real.cos θ)⁻¹ ^ invRange X k ω) =ᵐ[P]
      fun ω ↦ (Real.cos θ)⁻¹ *
        (Real.cos θ)⁻¹ ^ (∑ i ∈ Finset.Ico 1 k, rangeIncrement X i ω) := by
    filter_upwards [hX.ae_invRange_eq_one_add_sum] with ω hω
    rw [hω k hk, pow_add, pow_one]
  rw [integral_congr_ae hae, integral_const_mul,
    (integrable_and_integral_pow_sum_Ico hX le_rfl (Real.cos θ)⁻¹
      fun i hi ↦ hX.integrable_sec_pow_rangeIncrement (Finset.mem_Ico.mp hi).1
        (Finset.mem_Ico.mp hi).2 hθ0 hθ1
        (tan_i_lt_one_of_km1 hX.pos_param (Finset.mem_Ico.mp hi).2 hθ0 hθ1 htan)).2]
  have hprod : ∏ i ∈ Finset.Ico 1 k, ∫ ω, (Real.cos θ)⁻¹ ^ rangeIncrement X i ω ∂P =
      ∏ i ∈ Finset.Ico 1 k,
        ((Real.cos θ)⁻¹ * (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2)))) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hX.integral_sec_pow_rangeIncrement (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
      hθ0 hθ1 (tan_i_lt_one_of_km1 hX.pos_param (Finset.mem_Ico.mp hi).2 hθ0 hθ1 htan),
      div_eq_mul_one_div]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hk, psiClosedProd_def]

/-- Almost surely, for `1 ≤ a ≤ b`, the inverse range block `invRange X b ω - invRange X a ω`
equals `∑ i ∈ Finset.Ico a b, rangeIncrement X i ω`. -/
theorem IsOnceReinforcedWalk.ae_invRange_sub_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, invRange X b ω - invRange X a ω = ∑ i ∈ Finset.Ico a b, rangeIncrement X i ω := by
  filter_upwards [hX.ae_invRange_eq_one_add_sum] with ω hω
  rw [hω a ha, hω b (ha.trans hab),
    ← Finset.sum_Ico_consecutive (fun i ↦ rangeIncrement X i ω) ha hab]
  omega

/-- Integrability of `(cosh θ)⁻¹ ^ (invRange X b ω - invRange X a ω)` under `P`. -/
theorem IsOnceReinforcedWalk.integrable_sech_pow_invRange_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    (a b : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (Real.cosh θ)⁻¹ ^ (invRange X b ω - invRange X a ω)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact TauCeti.Probability.integrable_pow_of_abs_le_one
    ((measurable_invRange hX.measurable_walk b).sub
      (measurable_invRange hX.measurable_walk a)).aemeasurable (abs_inv_cosh_le_one θ)

/-- Closed-form hyperbolic generating function of the inverse range block
`invRange X b ω - invRange X a ω` for `1 ≤ a ≤ b` and `θ > 0`. -/
theorem IsOnceReinforcedWalk.integral_sech_pow_invRange_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, (Real.cosh θ)⁻¹ ^ (invRange X b ω - invRange X a ω) ∂P =
      phiBlockClosedProd c a b θ := by
  have hae : (fun ω ↦ (Real.cosh θ)⁻¹ ^ (invRange X b ω - invRange X a ω)) =ᵐ[P]
      fun ω ↦ (Real.cosh θ)⁻¹ ^ (∑ i ∈ Finset.Ico a b, rangeIncrement X i ω) := by
    filter_upwards [hX.ae_invRange_sub_eq_sum ha hab] with ω hω
    rw [hω]
  rw [integral_congr_ae hae,
    (integrable_and_integral_pow_sum_Ico hX ha (Real.cosh θ)⁻¹
      fun i _ ↦ hX.integrable_sech_pow_rangeIncrement i θ).2]
  have hprod : ∏ i ∈ Finset.Ico a b, ∫ ω, (Real.cosh θ)⁻¹ ^ rangeIncrement X i ω ∂P =
      ∏ i ∈ Finset.Ico a b,
        ((Real.cosh θ)⁻¹ * (1 / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)))) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hX.integral_sech_pow_rangeIncrement (ha.trans (Finset.mem_Ico.mp hi).1) hθ,
      div_eq_mul_one_div]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, phiBlockClosedProd_def]

/-- Doubling the excursion span from `j` to `2 * j` replaces `tanh (j * θ / 2)` by `tanh (j * θ)`
in the hyperbolic SSRW exit-time generating function. -/
theorem integral_sech_one_add_ssrwExitTime_two_mul {j : ℕ} (hj : 1 ≤ j) {θ : ℝ} (hθ : 0 < θ) :
    ∫ b, (Real.cosh θ)⁻¹ ^ (1 + ssrwExitTime (2 * j) b) ∂ssrwMeasure =
      1 - Real.tanh θ * Real.tanh ((j : ℝ) * θ) := by
  rw [integral_sech_one_add_ssrwExitTime (by omega : 1 ≤ 2 * j) hθ]
  congr 2; push_cast; ring

/-- Doubling the excursion span from `j` to `2 * j` replaces `tan (j * θ / 2)` by `tan (j * θ)`
in the trigonometric SSRW exit-time generating function. -/
theorem integral_sec_one_add_ssrwExitTime_two_mul {j k : ℕ} (hj : 1 ≤ j) (hjk : 2 * j < k)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2)) :
    ∫ b, (Real.cos θ)⁻¹ ^ (1 + ssrwExitTime (2 * j) b) ∂ssrwMeasure =
      1 + Real.tan θ * Real.tan ((j : ℝ) * θ) := by
  rw [integral_sec_one_add_ssrwExitTime (by omega : 1 ≤ 2 * j) hjk hθ0 hθ1]
  congr 2; push_cast; ring

end CompoundGeometricAndProducts

end Papers.arxiv_2610_36790
