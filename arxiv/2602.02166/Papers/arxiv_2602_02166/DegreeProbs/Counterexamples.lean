module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.DegreeProbs.FactOne

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Papers.arxiv_2602_02166.DegreeProbs
import Papers.arxiv_2602_02166.Expansion.BasicSubgraphs
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sharpness Counterexamples for `Lemma AB+` (`k ≥ 2`)

This module constructs explicit vertex-exchangeable random graph sequences satisfying all standing
assumptions of `Lemma AB+` (`arXiv:2602.02166`, Section 3.1) for which equations `(2025-09-04)` and
`(2025-06-21_6+r+r)` fail at `k = 2` when the `0 < liminf κ` or `0 < liminf κ_a` lower bound is
omitted.

## Main declarations

* `not_tendsto_probReal_activeCommCount_eq_without_liminf_pos`
* `not_tendsto_probReal_minDegActiveCommCount_eq_without_liminf_pos`

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 3.1 (`Lemma \ref{AB+}`, equations `\ref{2025-09-04}` and `\ref{2025-06-21_6+r+r}` at
  `k = 2`): `not_tendsto_probReal_activeCommCount_eq_without_liminf_pos`,
  `not_tendsto_probReal_minDegActiveCommCount_eq_without_liminf_pos`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2602_02166

section SharpnessCounterexamples

private lemma card_filter_val_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < r).card = r := by
  let f : Fin r ↪ Fin n := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hr⟩, fun a b h ↦ by
    ext; exact Fin.mk.inj h⟩
  have himg : Finset.univ.filter (fun v : Fin n ↦ (v : ℕ) < r) = Finset.univ.map f := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def cliqueSubgraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u : ℕ) < r ∧ (v : ℕ) < r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma nonIsolatedCount_bot {V : Type*} [Fintype V] :
    nonIsolatedCount (⊥ : SimpleGraph V) = 0 := by
  rw [nonIsolatedCount_def, Finset.card_eq_zero, nonIsolatedVerts_def, Finset.filter_eq_empty_iff]
  intro v _; rw [not_lt, Nat.le_zero, vertDeg_eq_zero_iff]; intro w; exact id

private lemma measurable_permTop {n : ℕ} {β : Type*} [MeasurableSpace β]
    (f : Equiv.Perm (Fin n) → β) : @Measurable (Equiv.Perm (Fin n)) β ⊤ _ f :=
  fun _ _ ↦ trivial

private lemma cliqueSubgraph_vertDeg_lt {n r : ℕ} (hr : r ≤ n) {u : Fin n} (hu : (u : ℕ) < r) :
    vertDeg (cliqueSubgraph n r) u = r - 1 := by
  classical
  rw [vertDeg_def]
  have hset : (cliqueSubgraph n r).neighborSet u =
      ↑((Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < r).erase u) := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_erase, ne_eq,
      Finset.mem_filter, Finset.mem_univ, true_and, cliqueSubgraph]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨Ne.symm h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨Ne.symm h1, hu, h3⟩⟩
  have hu_mem : u ∈ Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < r := by simpa using hu
  have hcard : (Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < r).card = r :=
    card_filter_val_lt hr
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem hu_mem, hcard]

private lemma cliqueSubgraph_vertDeg_ge {n r : ℕ} {u : Fin n} (hu : r ≤ (u : ℕ)) :
    vertDeg (cliqueSubgraph n r) u = 0 := by
  rw [vertDeg_eq_zero_iff]; intro w h; exact absurd h.2.1 (by omega)

private lemma nonIsolatedCount_cliqueSubgraph {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    nonIsolatedCount (cliqueSubgraph n r) = r := by
  have hset : nonIsolatedVerts (cliqueSubgraph n r) =
      Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < r := by
    ext u; simp only [mem_nonIsolatedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hge; push Not at hge
      rw [cliqueSubgraph_vertDeg_ge hge] at h; exact Nat.lt_irrefl 0 h
    · intro hu; rw [cliqueSubgraph_vertDeg_lt hrn hu]; omega
  rw [nonIsolatedCount_def, hset, card_filter_val_lt hrn]

private lemma degCount_cliqueSubgraph_eq {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    degCount (cliqueSubgraph n r) (r - 1) = r := by
  have hset : degVerts (cliqueSubgraph n r) (r - 1) =
      Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < r := by
    ext u; simp only [mem_degVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hge; push Not at hge
      rw [cliqueSubgraph_vertDeg_ge hge] at h; omega
    · intro hu; exact cliqueSubgraph_vertDeg_lt hrn hu
  rw [degCount_def, hset, card_filter_val_lt hrn]

private lemma degCount_cliqueSubgraph_ne_zero {n r a : ℕ} (hrn : r ≤ n)
    (ha : 1 ≤ a) (hne : r - 1 ≠ a) :
    degCount (cliqueSubgraph n r) a = 0 := by
  rw [degCount_def, Finset.card_eq_zero, degVerts_def, Finset.filter_eq_empty_iff]
  intro u _; by_cases hu : (u : ℕ) < r
  · rw [cliqueSubgraph_vertDeg_lt hrn hu]; exact hne
  · rw [cliqueSubgraph_vertDeg_ge (by omega)]; omega

private lemma identDistrib_comap_permPi {n m : ℕ} (F : Fin m → SimpleGraph (Fin n))
    (i : Fin m) (π : Equiv.Perm (Fin n)) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    IdentDistrib (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ((F i).comap (ω i)).comap π)
      (fun ω : Fin m → Equiv.Perm (Fin n) ↦ (F i).comap (ω i))
      (Measure.pi fun _ : Fin m ↦ permUniformMeasure n)
      (Measure.pi fun _ : Fin m ↦ permUniformMeasure n) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : IsProbabilityMeasure (permUniformMeasure n) := permUniformMeasure_isProb n
  have hmeas_eval : Measurable (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ω i) := measurable_pi_apply i
  have hm1 : Measurable (fun σ : Equiv.Perm (Fin n) ↦ ((F i).comap σ).comap π) :=
    measurable_permTop _
  have hm2 : Measurable (fun σ : Equiv.Perm (Fin n) ↦ (F i).comap σ) :=
    measurable_permTop _
  have hmeas1 : Measurable (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ((F i).comap (ω i)).comap π) :=
    hm1.comp hmeas_eval
  have hmeas2 : Measurable (fun ω : Fin m → Equiv.Perm (Fin n) ↦ (F i).comap (ω i)) :=
    hm2.comp hmeas_eval
  refine ⟨hmeas1.aemeasurable, hmeas2.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas1 hA, Measure.map_apply hmeas2 hA]
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ permUniformMeasure n) i
  have hpre1 : (fun ω : Fin m → Equiv.Perm (Fin n) ↦ ((F i).comap (ω i)).comap π) ⁻¹' A =
      (fun ω ↦ ω i) ⁻¹' ((Equiv.mulRight π) ⁻¹' {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) := by
    ext ω; rfl
  have hpre2 : (fun ω : Fin m → Equiv.Perm (Fin n) ↦ (F i).comap (ω i)) ⁻¹' A =
      (fun ω ↦ ω i) ⁻¹' {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A} := rfl
  have hms : ∀ s : Set (Equiv.Perm (Fin n)), MeasurableSet s := fun _ ↦
    (by change True; trivial : @MeasurableSet _ ⊤ _)
  rw [hpre1, hpre2, hmp.measure_preimage (hms _).nullMeasurableSet,
    hmp.measure_preimage (hms _).nullMeasurableSet]
  have hmul : permUniformMeasure n
      ((Equiv.mulRight π) ⁻¹' {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) =
      permUniformMeasure n {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A} := by
    have hr := congrArg ENNReal.ofReal (by
      rw [permUniformMeasure_real_apply, permUniformMeasure_real_apply]
      have hcard : Nat.card ↥((Equiv.mulRight π) ⁻¹'
            {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) =
          Nat.card ↥{σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A} :=
        Nat.card_congr ((Equiv.mulRight π).subtypeEquiv fun _ ↦ Iff.rfl)
      rw [hcard] :
      (permUniformMeasure n).real ((Equiv.mulRight π) ⁻¹'
        {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A}) =
        (permUniformMeasure n).real {σ : Equiv.Perm (Fin n) | (F i).comap σ ∈ A})
    simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hr
  exact hmul

private lemma asymp_mul_nat_log (c : ℕ) :
    let n : ℕ → ℕ := fun N ↦ N + c + 2
    let m : ℕ → ℕ := fun N ↦ (N + c + 2) * (Nat.log 2 (N + c + 2) + 1)
    Tendsto n atTop atTop ∧
      (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2) ∧
      (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)) := by
  intro n m
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by dsimp only [n]; omega⟩
  have hlog_atTop : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨Real.log 2, Eventually.of_forall fun N ↦ ?_⟩
    have hn_ge : 1 ≤ n N := by dsimp only [n]; omega
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n N) := Real.log_nonneg (by exact_mod_cast hn_ge)
    have hpow : (n N : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n N) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n N)
    have hlog_lt : Real.log (n N) < ((Nat.log 2 (n N) : ℝ) + 1) * Real.log 2 := by
      have h1 := Real.log_lt_log hn_pos hpow
      simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using h1
    have hle : (n N : ℝ) * Real.log (n N) ≤ Real.log 2 * (m N : ℝ) := by
      have hm_eq : (m N : ℝ) = (n N : ℝ) * ((Nat.log 2 (n N) : ℝ) + 1) := by
        dsimp only [m, n]; push_cast; ring
      rw [hm_eq]; nlinarith [hn_pos]
    simpa [Real.norm_of_nonneg (mul_nonneg hn_pos.le hlog_nn),
      Real.norm_of_nonneg (Nat.cast_nonneg (m N))] using hle
  have hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2) := by
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [hn.eventually_ge_atTop 4,
      (hlog_atTop.atTop_div_const hlog2_pos).eventually_ge_atTop 1,
      hlog_atTop.eventually_gt_atTop (2 / (Real.log 2 * ε))] with N hNn hlog1 hlogB
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
    have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
    have hpow_le : ((2 : ℝ) ^ Nat.log 2 (n N)) ≤ (n N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n N ≠ 0)
    have hnatlog_le : (Nat.log 2 (n N) : ℝ) ≤ Real.log (n N) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have h1 := Real.log_le_log (by positivity) hpow_le
      simpa [Real.log_pow] using h1
    have h1_le : (1 : ℝ) ≤ Real.log (n N) / Real.log 2 := hlog1
    have hm_le : (m N : ℝ) ≤ (n N : ℝ) * (2 * (Real.log (n N) / Real.log 2)) := by
      have hm_eq : (m N : ℝ) = (n N : ℝ) * ((Nat.log 2 (n N) : ℝ) + 1) := by
        dsimp only [m, n]; push_cast; ring
      rw [hm_eq]; nlinarith
    have h2_lt : 2 / Real.log 2 < ε * Real.log (n N) := by
      rw [div_lt_iff₀ hlog2_pos]
      have h2 := (div_lt_iff₀ (mul_pos hlog2_pos hε)).mp hlogB
      nlinarith
    have hfin : (m N : ℝ) ≤ ε * ((n N : ℝ) * Real.log (n N) ^ 2) := by
      calc (m N : ℝ) ≤ (n N : ℝ) * (2 / Real.log 2 * Real.log (n N)) := by
            refine hm_le.trans_eq ?_; ring
        _ ≤ (n N : ℝ) * ((ε * Real.log (n N)) * Real.log (n N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_lt.le hlog_pos.le) hn_pos.le
        _ = ε * ((n N : ℝ) * Real.log (n N) ^ 2) := by ring
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg (m N)),
      Real.norm_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg (Real.log (n N))))] using hfin
  exact ⟨hn, hm_upper, hm_lower⟩

/-- **Sharpness counterexample for `P{d'(u) = 2}` without `0 < liminf κ`**: there exist
independent vertex-exchangeable random graphs on `Fin (n N)` with `n → ∞`, `m = o(n log^2 n)`,
`n log n = O(m)`, and `E[X_{i_*}^2] = O(1)` for which `P{d'(u) = 2}` is identically `0` while
`(κ^2 / 2!) (m / n)^2 exp(-(m / n) κ) > 0`, so the `(1 + o(1))` asymptotic formula fails. -/
theorem not_tendsto_probReal_activeCommCount_eq_without_liminf_pos :
    ∃ (n m : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N))
      (P : ∀ N, Measure (Ω N)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))) (u : ∀ N, Fin (n N)),
      Tendsto n atTop atTop ∧
      (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2) ∧
      (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)) ∧
      (∀ N, iIndepFun (G N) (P N)) ∧
      (∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
        IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)) ∧
      ¬ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
        (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 2} =
          (kappaVal (n N) (m N) (P N) (G N) ^ 2 / (Nat.factorial 2 : ℝ)) *
            ((m N : ℝ) / (n N : ℝ)) ^ 2 *
            Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
              (1 + err N) := by
  let n : ℕ → ℕ := fun N ↦ N + 2
  let m : ℕ → ℕ := fun N ↦ (N + 2) * (Nat.log 2 (N + 2) + 1)
  let _ (k : ℕ) : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  let _ (k : ℕ) : IsProbabilityMeasure (permUniformMeasure k) := permUniformMeasure_isProb k
  let Ω : ℕ → Type := fun N ↦ Fin (m N) → Equiv.Perm (Fin (n N))
  let P : ∀ N, Measure (Ω N) := fun N ↦ Measure.pi fun _ ↦ permUniformMeasure (n N)
  let F : ∀ N, Fin (m N) → SimpleGraph (Fin (n N)) :=
    fun N i ↦ if i.1 = 0 then cliqueSubgraph (n N) 2 else ⊥
  let G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N)) :=
    fun N i ω ↦ (F N i).comap (ω i)
  let u : ∀ N, Fin (n N) := fun N ↦ ⟨0, by positivity⟩
  obtain ⟨hn, hm_upper, hm_lower⟩ := asymp_mul_nat_log 0
  have hIndep : ∀ N, iIndepFun (G N) (P N) := fun N ↦
    iIndepFun_pi (X := fun (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))) ↦ (F N i).comap σ)
      fun i ↦ Measurable.aemeasurable (measurable_permTop _)
  have hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N) :=
    fun N i π ↦ identDistrib_comap_permPi (F N) i π
  have hm_pos : ∀ N, 0 < m N := fun N ↦ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h2_le_n : ∀ N, 2 ≤ n N := fun N ↦ by dsimp only [n]; omega
  have hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)) := by
    refine ⟨4, eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
    rw [secondMomentVal_def]
    have hterm : ∀ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤ 4 := by
      intro i
      have heq : ∀ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 =
          (nonIsolatedCount (F N i) : ℝ) ^ 2 := fun ω ↦ by
        dsimp only [G]; rw [nonIsolatedCount_comap]
      simp_rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp only [F]
      split_ifs
      · rw [nonIsolatedCount_cliqueSubgraph le_rfl (h2_le_n N)]; norm_num
      · rw [nonIsolatedCount_bot]; norm_num
    calc (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N)
        ≤ (m N : ℝ)⁻¹ * ∑ _ : Fin (m N), (4 : ℝ) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 4 := by
          have hm0 : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
          simp [nsmul_eq_mul, hm0]
  refine ⟨n, m, Ω, inferInstance, P, inferInstance, G, u, hn, hm_upper, hm_lower, hIndep,
    hSymm, hX2, ?_⟩
  rintro ⟨err, herr, hEv⟩
  have hκ_eq : ∀ N, (m N : ℝ) * kappaVal (n N) (m N) (P N) (G N) = 2 := by
    intro N
    rw [← sum_integral_nonIsolatedCount_eq (Nat.succ_le_of_lt (hm_pos N))]
    have hm0 : 0 < m N := hm_pos N
    let i0 : Fin (m N) := ⟨0, hm0⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 : ∫ ω, (nonIsolatedCount (G N i0 ω) : ℝ) ∂(P N) = 2 := by
      have heq : ∀ ω, (nonIsolatedCount (G N i0 ω) : ℝ) = 2 := fun ω ↦ by
        dsimp only [G, i0, F]
        simp only [↓reduceIte, nonIsolatedCount_comap]
        exact_mod_cast nonIsolatedCount_cliqueSubgraph le_rfl (h2_le_n N)
      simp_rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hrest : ∑ i ∈ Finset.univ.erase i0, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have heq : ∀ ω, (nonIsolatedCount (G N i ω) : ℝ) = 0 := fun ω ↦ by
        dsimp only [G, F]; simp only [hne, ↓reduceIte, nonIsolatedCount_comap, nonIsolatedCount_bot]
        norm_cast
      simp_rw [heq, integral_const, smul_eq_mul, mul_zero]
    rw [h0, hrest, add_zero]
  have hLHS : ∀ N, (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 2} = 0 := by
    intro N
    have hemp : {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hact
      have hle : activeCommCount (fun i ↦ G N i ω) (u N) ≤ 1 := by
        rw [activeCommCount_def]
        have hsub : (Finset.univ.filter fun i : Fin (m N) ↦ 0 < vertDeg (G N i ω) (u N)) ⊆
            {⟨0, hm_pos N⟩} := by
          intro i hi; rw [Finset.mem_singleton]
          have hpos := (Finset.mem_filter.mp hi).2
          by_contra hne
          have h1 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          have hbot : G N i ω = ⊥ := by
            dsimp only [G, F]; simp only [h1, ↓reduceIte, SimpleGraph.comap_bot]
          have h0 : vertDeg (G N i ω) (u N) = 0 := by
            rw [hbot, vertDeg_eq_zero_iff]; intro w; simp
          omega
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    rw [hemp, measureReal_empty]
  have hcontra : ∀ᶠ N in atTop, 1 + err N = 0 := by
    filter_upwards [hEv] with N hN
    rw [hLHS N] at hN
    have hpos : 0 < (kappaVal (n N) (m N) (P N) (G N) ^ 2 / (Nat.factorial 2 : ℝ)) *
        ((m N : ℝ) / (n N : ℝ)) ^ 2 *
        Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) := by
      have hm_r : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
      have hn_r : (0 : ℝ) < (n N : ℝ) := by positivity
      have hκ_pos : 0 < kappaVal (n N) (m N) (P N) (G N) := by
        have := hκ_eq N; nlinarith [show (0 : ℝ) < (m N : ℝ) by positivity]
      positivity
    exact (mul_eq_zero.mp hN.symm).resolve_left hpos.ne'
  have herr_neg1 : Tendsto err atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (hcontra.mono fun N hN ↦ by linarith)
  exact absurd (tendsto_nhds_unique herr herr_neg1) (by norm_num)

/-- **Sharpness counterexample for `P{d'_*(u) = d'(u) = 2}` without `0 < liminf κ_a`**: even when
`0 < liminf κ`, there exist independent vertex-exchangeable random graphs on `Fin (n N)` with
`n → ∞`, `m = o(n log^2 n)`, `n log n = O(m)`, and `E[X_{i_*}^2] = O(1)` for which
`P{d'_*(u) = d'(u) = 2} = 0` while `(κ_a^2 / 2!) (m / n)^2 exp(-(m / n) κ) > 0`. -/
theorem not_tendsto_probReal_minDegActiveCommCount_eq_without_liminf_pos {a : ℕ} (ha : 1 ≤ a) :
    ∃ (n m : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N))
      (P : ∀ N, Measure (Ω N)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))) (u : ∀ N, Fin (n N)),
      Tendsto n atTop atTop ∧
      (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2) ∧
      (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)) ∧
      (∀ N, iIndepFun (G N) (P N)) ∧
      (∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
        IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)) ∧
      0 < Filter.liminf (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) atTop ∧
      ¬ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
        (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = 2 ∧
            activeCommCount (fun i ↦ G N i ω) (u N) = 2} =
          (kappaDegVal (n N) (m N) (P N) (G N) a ^ 2 / (Nat.factorial 2 : ℝ)) *
            ((m N : ℝ) / (n N : ℝ)) ^ 2 *
            Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
              (1 + err N) := by
  let n : ℕ → ℕ := fun N ↦ N + a + 2
  let m : ℕ → ℕ := fun N ↦ (N + a + 2) * (Nat.log 2 (N + a + 2) + 1)
  let _ (k : ℕ) : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  let _ (k : ℕ) : IsProbabilityMeasure (permUniformMeasure k) := permUniformMeasure_isProb k
  let Ω : ℕ → Type := fun N ↦ Fin (m N) → Equiv.Perm (Fin (n N))
  let P : ∀ N, Measure (Ω N) := fun N ↦ Measure.pi fun _ ↦ permUniformMeasure (n N)
  let F : ∀ N, Fin (m N) → SimpleGraph (Fin (n N)) :=
    fun N i ↦ if i.1 = 0 then cliqueSubgraph (n N) (a + 1) else cliqueSubgraph (n N) (a + 2)
  let G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N)) :=
    fun N i ω ↦ (F N i).comap (ω i)
  let u : ∀ N, Fin (n N) := fun N ↦ ⟨0, by positivity⟩
  obtain ⟨hn, hm_upper, hm_lower⟩ := asymp_mul_nat_log a
  have hIndep : ∀ N, iIndepFun (G N) (P N) := fun N ↦
    iIndepFun_pi (X := fun (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))) ↦ (F N i).comap σ)
      fun i ↦ Measurable.aemeasurable (measurable_permTop _)
  have hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N) :=
    fun N i π ↦ identDistrib_comap_permPi (F N) i π
  have hm_pos : ∀ N, 0 < m N := fun N ↦ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have ha1_le : ∀ N, a + 1 ≤ n N := fun N ↦ by dsimp only [n]; omega
  have ha2_le : ∀ N, a + 2 ≤ n N := fun N ↦ by dsimp only [n]; omega
  have hX_pt : ∀ N (i : Fin (m N)) (ω : Ω N),
      (nonIsolatedCount (G N i ω) : ℝ) ≤ (a + 2 : ℝ) ∧
      ((a + 1 : ℝ) ≤ (nonIsolatedCount (G N i ω) : ℝ)) := fun N i ω ↦ by
    dsimp only [G, F]; rw [nonIsolatedCount_comap]
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte, nonIsolatedCount_cliqueSubgraph (by omega) (ha1_le N)]
      push_cast; exact ⟨by linarith, le_rfl⟩
    · simp only [hi, ↓reduceIte, nonIsolatedCount_cliqueSubgraph (by omega) (ha2_le N)]
      push_cast; exact ⟨le_rfl, by linarith⟩
  have hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)) := by
    refine ⟨((a + 2 : ℝ) ^ 2), eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
    rw [secondMomentVal_def]
    have hterm : ∀ i : Fin (m N),
        ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤ (a + 2 : ℝ) ^ 2 := fun i ↦ by
      have hi1 := integrable_of_aemeasurable_simpleGraph
        ((hSymm N i (Equiv.refl _)).aemeasurable_snd) fun H ↦ (nonIsolatedCount H : ℝ) ^ 2
      exact (integral_mono hi1 (integrable_const ((a + 2 : ℝ) ^ 2)) fun ω ↦
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hX_pt N i ω).1 2).trans_eq
        (by simp [integral_const, probReal_univ])
    calc (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N)
        ≤ (m N : ℝ)⁻¹ * ∑ _ : Fin (m N), ((a + 2 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (a + 2 : ℝ) ^ 2 := by
          have hm0 : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
          simp [nsmul_eq_mul, hm0]
  have hκ_pos_lim : 0 < Filter.liminf (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) atTop := by
    have hge : ∀ N, (a + 1 : ℝ) ≤ kappaVal (n N) (m N) (P N) (G N) := fun N ↦ by
      rw [kappaVal_def]
      have hterm : ∀ i : Fin (m N),
          (a + 1 : ℝ) ≤ ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) := fun i ↦ by
        have hi1 := integrable_of_aemeasurable_simpleGraph
          ((hSymm N i (Equiv.refl _)).aemeasurable_snd) fun H ↦ (nonIsolatedCount H : ℝ)
        exact (by simp [integral_const, probReal_univ] :
          (a + 1 : ℝ) = ∫ _ : Ω N, (a + 1 : ℝ) ∂(P N)).trans_le
          (integral_mono (integrable_const _) hi1 fun ω ↦ (hX_pt N i ω).2)
      have hm0 : (m N : ℝ) ≠ 0 := by exact_mod_cast (hm_pos N).ne'
      calc (a + 1 : ℝ) = (m N : ℝ)⁻¹ * ∑ _ : Fin (m N), (a + 1 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm0]
        _ ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) := by
      obtain ⟨C, hC⟩ := hX2
      refine ⟨Real.sqrt (max C 0), eventually_map.mpr ((eventually_map.mp hC).mono fun N hN ↦ ?_)⟩
      exact (kappaVal_le_sqrt_secondMomentVal fun i ↦
        (hSymm N i (Equiv.refl _)).aemeasurable_snd).trans
        (Real.sqrt_le_sqrt (hN.trans (le_max_left _ _)))
    exact (by positivity : (0 : ℝ) < a + 1).trans_le
      (Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall hge))
  refine ⟨n, m, Ω, inferInstance, P, inferInstance, G, u, hn, hm_upper, hm_lower, hIndep,
    hSymm, hX2, hκ_pos_lim, ?_⟩
  rintro ⟨err, herr, hEv⟩
  have hκa_eq : ∀ N, (m N : ℝ) * kappaDegVal (n N) (m N) (P N) (G N) a = (a + 1 : ℝ) := by
    intro N
    rw [← sum_integral_degCount_eq (Nat.succ_le_of_lt (hm_pos N))]
    let i0 : Fin (m N) := ⟨0, hm_pos N⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 : ∫ ω, (degCount (G N i0 ω) a : ℝ) ∂(P N) = (a + 1 : ℝ) := by
      have heq : ∀ ω, (degCount (G N i0 ω) a : ℝ) = (a + 1 : ℝ) := fun ω ↦ by
        dsimp only [G, i0, F]
        simp only [↓reduceIte, degCount_comap]
        exact_mod_cast degCount_cliqueSubgraph_eq (r := a + 1) (by omega) (ha1_le N)
      simp_rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hrest : ∑ i ∈ Finset.univ.erase i0, ∫ ω, (degCount (G N i ω) a : ℝ) ∂(P N) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have heq : ∀ ω, (degCount (G N i ω) a : ℝ) = 0 := fun ω ↦ by
        dsimp only [G, F]
        simp only [hne, ↓reduceIte, degCount_comap]
        exact_mod_cast degCount_cliqueSubgraph_ne_zero (r := a + 2) (ha2_le N) ha (by omega)
      simp_rw [heq, integral_const, smul_eq_mul, mul_zero]
    rw [h0, hrest, add_zero]
  have hLHS : ∀ N, (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = 2 ∧
      activeCommCount (fun i ↦ G N i ω) (u N) = 2} = 0 := by
    intro N
    have hemp : {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = 2 ∧
        activeCommCount (fun i ↦ G N i ω) (u N) = 2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hmin, _⟩
      have hle : minDegActiveCommCount (fun i ↦ G N i ω) a (u N) ≤ 1 := by
        rw [minDegActiveCommCount_def]
        have hsub : (Finset.univ.filter fun i : Fin (m N) ↦ vertDeg (G N i ω) (u N) = a) ⊆
            {⟨0, hm_pos N⟩} := by
          intro i hi; rw [Finset.mem_singleton]
          have hdeg := (Finset.mem_filter.mp hi).2
          by_contra hne
          have h1 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          have heq : G N i ω = (cliqueSubgraph (n N) (a + 2)).comap (ω i) := by
            dsimp only [G, F]; simp only [h1, ↓reduceIte]
          rw [heq, vertDeg_comap] at hdeg
          by_cases hu : ((ω i) (u N) : ℕ) < a + 2
          · rw [cliqueSubgraph_vertDeg_lt (ha2_le N) hu] at hdeg; omega
          · rw [cliqueSubgraph_vertDeg_ge (by omega)] at hdeg; omega
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    rw [hemp, measureReal_empty]
  have hcontra : ∀ᶠ N in atTop, 1 + err N = 0 := by
    filter_upwards [hEv] with N hN
    rw [hLHS N] at hN
    have hpos : 0 < (kappaDegVal (n N) (m N) (P N) (G N) a ^ 2 / (Nat.factorial 2 : ℝ)) *
        ((m N : ℝ) / (n N : ℝ)) ^ 2 *
        Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) := by
      have hm_r : 0 < (m N : ℝ) := by positivity
      have hκa_pos : 0 < kappaDegVal (n N) (m N) (P N) (G N) a := by
        have := hκa_eq N; nlinarith
      positivity
    exact (mul_eq_zero.mp hN.symm).resolve_left hpos.ne'
  have herr_neg1 : Tendsto err atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (hcontra.mono fun N hN ↦ by linarith)
  exact absurd (tendsto_nhds_unique herr herr_neg1) (by norm_num)

end SharpnessCounterexamples

end Papers.arxiv_2602_02166

end
