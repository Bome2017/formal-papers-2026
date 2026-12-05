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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.ActiveDegree.Concentration
public import Papers.arxiv_2602_02166.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Active Community Degrees, Blossoms, and Minimal Degree (`Lemma \ref{L1}` and `Corollary 1`)

This module re-exports the active-community degree concentration lemma (`Lemma \ref{L1}`) from
`ActiveDegree.Concentration`, proves deterministic blossom minimal-degree bounds, and establishes
the blossom and minimal-degree threshold (`Corollary 1`) from Section 2.3 of
Mindaugas Bloznelis, *On the strength of connectedness of unions of random graphs*
(`arXiv:2602.02166`).

## Main declarations

* **Deterministic blossom bounds**: `le_minDeg_of_blossom_and_minDeg`,
  `minDeg_unionGraph_eq_of_NStarCount_pos`.
* **Minimal degree and blossom corollary (`Corollary 1`, `\ref{col2}`)**: `corollary2_of_lambda`,
  `corollary2`.
* **Re-exported concentration results**: `lemmaL1`, `lemmaL1_of_asymp`,
  `tendsto_probReal_NStarCount_gt_of_lambda_atTop`, `tendsto_probReal_hasCommonPairGeThree`,
  `tendsto_probReal_NPrimeCount_pos`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 2.3 (`Lemma \ref{L1}`, `\ref{condition_X^2}`, `\ref{2026-01-14}`):
  re-exported from `ActiveDegree.Concentration`.
* Section 2.3 (`Corollary 1`, `\ref{2026-01-14+2}`): `corollary2_of_lambda`,
  `corollary2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Deterministic Blossom Minimal-Degree Bounds -/

section DeterministicHelpers

/-- If `1 ≤ n`, every vertex is active in at least `k` communities, no vertex active in
`k ≤ r ≤ 2 * k` communities shares two active communities with another vertex, no pair of distinct
vertices shares three active communities, and every non-isolated community vertex has degree `≥ a`,
then `k * a ≤ minDeg (unionGraph G)`. -/
theorem le_minDeg_of_blossom_and_minDeg {n m a k : ℕ} (hn : 1 ≤ n)
    {G : Fin m → SimpleGraph (Fin n)} (hN : ∀ r < k, NCount G r = 0)
    (hNp : ∀ r, k ≤ r → r ≤ 2 * k → NPrimeCount G r = 0) (hA : ¬ HasCommonPairGeThree G)
    (hmin : ∀ i v, 0 < vertDeg (G i) v → a ≤ vertDeg (G i) v) :
    k * a ≤ minDeg (unionGraph G) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [le_minDeg_iff]
  intro w
  have hkw : k ≤ activeCommCount G w := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < NCount G (activeCommCount G w) := by
      rw [NCount_def, Finset.card_pos]
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩
    have h0 := hN (activeCommCount G w) hlt
    omega
  rcases le_or_gt (activeCommCount G w) (2 * k) with hle | hgt
  · obtain ⟨I, hIc, hB⟩ := blossom_of_NPrimeCount_eq_zero (hNp _ hkw hle) rfl
    have hsum : ∑ i ∈ I, a ≤ ∑ i ∈ I, vertDeg (G i) w := by
      refine Finset.sum_le_sum fun i hi ↦ hmin i w ?_
      exact mem_nonIsolatedVerts.mp ((isBlossom_iff.mp hB).1 i hi)
    rw [Finset.sum_const, smul_eq_mul, hIc] at hsum
    exact ((Nat.mul_le_mul_right a hkw).trans hsum).trans
      (sum_vertDeg_le_vertDeg_unionGraph_of_isBlossom hB)
  · have hpair : ∀ u ∈ (unionGraph G).neighborFinset w, commonActiveCommCount G w u ≤ 2 := by
      intro u hu
      have huw : w ≠ u := (unionGraph G).ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
      by_contra h3; push Not at h3
      exact hA (hasCommonPairGeThree_iff.mpr ⟨w, u, huw, h3⟩)
    have hupper : ∑ u ∈ (unionGraph G).neighborFinset w, commonActiveCommCount G w u ≤
        2 * vertDeg (unionGraph G) w := by
      calc ∑ u ∈ (unionGraph G).neighborFinset w, commonActiveCommCount G w u
          ≤ ∑ _ ∈ (unionGraph G).neighborFinset w, 2 := Finset.sum_le_sum hpair
        _ = ((unionGraph G).neighborFinset w).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * vertDeg (unionGraph G) w := by
            rw [mul_comm, vertDeg_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    let Iw : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < vertDeg (G i) w
    have hIw_card : Iw.card = activeCommCount G w := by rw [activeCommCount_def]
    have hswap : ∑ u ∈ (unionGraph G).neighborFinset w, commonActiveCommCount G w u =
        ∑ i : Fin m, ∑ u ∈ (unionGraph G).neighborFinset w,
          if 0 < vertDeg (G i) w ∧ 0 < vertDeg (G i) u then 1 else 0 := by
      simp_rw [commonActiveCommCount_def, Finset.card_filter]
      exact Finset.sum_comm
    have hterm : ∀ i ∈ Iw, vertDeg (G i) w ≤
        ∑ u ∈ (unionGraph G).neighborFinset w,
          if 0 < vertDeg (G i) w ∧ 0 < vertDeg (G i) u then 1 else 0 := fun i hi ↦ by
      have hiw : 0 < vertDeg (G i) w := (Finset.mem_filter.mp hi).2
      have hcard : vertDeg (G i) w = ((G i).neighborFinset w).card := by
        rw [vertDeg_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      calc vertDeg (G i) w
          = ((G i).neighborFinset w).card := hcard
        _ = ∑ _ ∈ (G i).neighborFinset w, 1 := by simp
        _ = ∑ u ∈ (G i).neighborFinset w,
              if 0 < vertDeg (G i) w ∧ 0 < vertDeg (G i) u then 1 else 0 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hadj : (G i).Adj u w := ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).symm
            have hiu : 0 < vertDeg (G i) u := vertDeg_pos_iff.mpr ⟨w, hadj⟩
            simp [hiw, hiu]
        _ ≤ ∑ u ∈ (unionGraph G).neighborFinset w,
              if 0 < vertDeg (G i) w ∧ 0 < vertDeg (G i) u then 1 else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
            rw [SimpleGraph.mem_neighborFinset] at hu ⊢
            exact le_unionGraph G i hu
    have hlower : 2 * (k * a) ≤
        ∑ u ∈ (unionGraph G).neighborFinset w, commonActiveCommCount G w u := by
      rw [hswap]
      calc 2 * (k * a) = (2 * k) * a := by ring
        _ ≤ Iw.card * a := Nat.mul_le_mul_right a (by omega)
        _ = ∑ _ ∈ Iw, a := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ Iw, vertDeg (G i) w := Finset.sum_le_sum fun i hi ↦
              hmin i w (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i ∈ Iw, ∑ u ∈ (unionGraph G).neighborFinset w,
              if 0 < vertDeg (G i) w ∧ 0 < vertDeg (G i) u then 1 else 0 := Finset.sum_le_sum hterm
        _ ≤ ∑ i : Fin m, ∑ u ∈ (unionGraph G).neighborFinset w,
              if 0 < vertDeg (G i) w ∧ 0 < vertDeg (G i) u then 1 else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    omega

/-- Under the hypotheses of `le_minDeg_of_blossom_and_minDeg`, if additionally `1 ≤ a` and
`1 ≤ NStarCount G a k`, then `minDeg (unionGraph G) = k * a`. -/
theorem minDeg_unionGraph_eq_of_NStarCount_pos {n m a k : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    {G : Fin m → SimpleGraph (Fin n)} (hN : ∀ r < k, NCount G r = 0)
    (hNp : ∀ r, k ≤ r → r ≤ 2 * k → NPrimeCount G r = 0) (hA : ¬ HasCommonPairGeThree G)
    (hmin : ∀ i v, 0 < vertDeg (G i) v → a ≤ vertDeg (G i) v) (hstar : 1 ≤ NStarCount G a k) :
    minDeg (unionGraph G) = k * a := by
  have hge := le_minDeg_of_blossom_and_minDeg hn hN hNp hA hmin
  rw [NStarCount_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos] at hstar
  obtain ⟨v, hv⟩ := hstar
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hdeg := vertDeg_unionGraph_eq_of_isBlossom ha hv.2 hv.1 (hNp k le_rfl (by omega))
  have hle : minDeg (unionGraph G) ≤ k * a := hdeg ▸ minDeg_le_vertDeg (unionGraph G) v
  exact le_antisymm hle hge

end DeterministicHelpers

/-! ### 2. Minimal Degree and Blossom Threshold -/

section Corollary2

private lemma measureReal_biUnion_finset_le {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset α) (E : α → Set Ω) :
    P.real (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, P.real (E x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma probReal_exists_bad_vertDeg_eq_zero {n m a : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    (hκ_zero : ∀ t, 1 ≤ t → t < a → kappaDegVal n m P G t = 0) :
    P.real {ω | ¬ ∀ i v, 0 < vertDeg (G i ω) v → a ≤ vertDeg (G i ω) v} = 0 := by
  let Bad : Set Ω := {ω | ¬ ∀ i v, 0 < vertDeg (G i ω) v → a ≤ vertDeg (G i ω) v}
  have hsub : Bad ⊆ ⋃ t ∈ Finset.Ico 1 a, ⋃ i ∈ (Finset.univ : Finset (Fin m)),
      {ω | 1 ≤ degCount (G i ω) t} := by
    intro ω hω
    dsimp only [Bad] at hω; rw [Set.mem_ofPred_eq] at hω; push Not at hω
    obtain ⟨i, v, hpos, hlt⟩ := hω
    refine Set.mem_iUnion₂.mpr ⟨vertDeg (G i ω) v, Finset.mem_Ico.mpr ⟨hpos, hlt⟩,
      Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
    rw [Set.mem_ofPred_eq, degCount_def, Finset.one_le_card]
    exact ⟨v, mem_degVerts.mpr rfl⟩
  have hzero : ∀ t ∈ Finset.Ico 1 a, ∀ i : Fin m,
      P.real {ω | 1 ≤ degCount (G i ω) t} = 0 := fun t ht i ↦ by
    obtain ⟨ht1, hta⟩ := Finset.mem_Ico.mp ht
    have hκ0 := hκ_zero t ht1 hta
    rw [kappaDegVal_def] at hκ0
    have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < m))
    have hsum0 : ∑ j : Fin m, ∫ ω, (degCount (G j ω) t : ℝ) ∂P = 0 :=
      (mul_eq_zero.mp hκ0).resolve_left hm_pos.ne'
    have hint0 : ∫ ω, (degCount (G i ω) t : ℝ) ∂P = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦
        Nat.cast_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hle := probReal_ge_one_le_integral_nat
      (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (degCount H t : ℝ))
      (nullMeasurableSet_pi_simpleGraph hG fun g ↦ 1 ≤ degCount (g i) t)
    rw [hint0] at hle
    exact le_antisymm hle measureReal_nonneg
  refine le_antisymm ?_ measureReal_nonneg
  calc P.real Bad
      ≤ P.real (⋃ t ∈ Finset.Ico 1 a, ⋃ i ∈ (Finset.univ : Finset (Fin m)),
          {ω | 1 ≤ degCount (G i ω) t}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ t ∈ Finset.Ico 1 a, P.real (⋃ i ∈ (Finset.univ : Finset (Fin m)),
          {ω | 1 ≤ degCount (G i ω) t}) := measureReal_biUnion_finset_le P _ _
    _ ≤ ∑ t ∈ Finset.Ico 1 a, ∑ i ∈ (Finset.univ : Finset (Fin m)),
          P.real {ω | 1 ≤ degCount (G i ω) t} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le P _ _
    _ = 0 := Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun i _ ↦ hzero t ht i

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ x ∈ s, f x N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Minimal-degree and blossom threshold formulated in terms of the `λ_n(r)` regime: if
`λ_n(r) → -∞` for `0 ≤ r < k` and `λ_n(r) → +∞` for `r ≥ k` (together with `1 ≤ a`,
`n → ∞`, `m = o(n * (log n)^2)`, `m / n → ∞`, `E[X_{i_*}^2] = O(1)`, `0 < liminf κ_a`, and
`κ_t = 0` for `1 ≤ t < a`), then whp:
1. `N_r = 0` for all `0 ≤ r < k`;
2. for every fixed `r ≥ k`, `N_{*r} → ∞` and every vertex with `d'(v) = r` is the center of an
   `r`-blossom;
3. `minDeg (unionGraph G) = k * a`. -/
theorem corollary2_of_lambda {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a k : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ᶠ N in atTop, ∀ t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hlam_bot : ∀ r < k, Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) r) atTop atBot)
    (hlam_top : ∀ r, k ≤ r → Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) r) atTop atTop) :
    ((∀ r < k, Tendsto (fun N ↦ (P N).real {ω | NCount (G N · ω) r = 0}) atTop (𝓝 1)) ∧
      Tendsto (fun N ↦ (P N).real {ω | ∀ r < k, NCount (G N · ω) r = 0}) atTop (𝓝 1)) ∧
    (∀ r, k ≤ r →
      (∀ M : ℝ, Tendsto (fun N ↦ (P N).real {ω | M < (NStarCount (G N · ω) a r : ℝ)})
        atTop (𝓝 1)) ∧
      Tendsto (fun N ↦ (P N).real {ω | ∀ v : Fin (n N), activeCommCount (G N · ω) v = r →
        ∃ I : Finset (Fin (m N)), I.card = r ∧ IsBlossom (G N · ω) v I}) atTop (𝓝 1)) ∧
    Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = k * a}) atTop (𝓝 1) := by
  have hL1 := lemmaL1 ha hn hm_upper hm_div hIndep hSymm hX2 hκa
  have hN_zero : ∀ r < k,
      Tendsto (fun N ↦ (P N).real {ω | 1 ≤ NCount (G N · ω) r}) atTop (𝓝 0) :=
    fun r hr ↦ ((hL1 r).2.2.1 (hlam_bot r hr)).2.2.1
  have hN_all_bad : Tendsto (fun N ↦ (P N).real
      (⋃ r ∈ Finset.range k, {ω | 1 ≤ NCount (G N · ω) r})) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_finset_sum_zero (Finset.range k) _ fun r hr ↦ hN_zero r (Finset.mem_range.mp hr))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ measureReal_biUnion_finset_le (P N) _ _)
  have hi1 : ∀ r < k, Tendsto (fun N ↦ (P N).real {ω | NCount (G N · ω) r = 0}) atTop (𝓝 1) := by
    intro r hr
    have heq (N : ℕ) : (P N).real {ω | NCount (G N · ω) r = 0} =
        1 - (P N).real {ω | 1 ≤ NCount (G N · ω) r} := by
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      have hnull := nullMeasurableSet_pi_simpleGraph hG (fun g ↦ 1 ≤ NCount g r)
      rw [show {ω | NCount (G N · ω) r = 0} = {ω | 1 ≤ NCount (G N · ω) r}ᶜ by ext ω; simp,
        measureReal_compl₀ hnull, probReal_univ]
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hN_zero r hr)
  have hi2 : Tendsto (fun N ↦ (P N).real {ω | ∀ r < k, NCount (G N · ω) r = 0}) atTop (𝓝 1) := by
    have heq (N : ℕ) : (P N).real {ω | ∀ r < k, NCount (G N · ω) r = 0} =
        1 - (P N).real (⋃ r ∈ Finset.range k, {ω | 1 ≤ NCount (G N · ω) r}) := by
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      have hnull := nullMeasurableSet_pi_simpleGraph hG
        (fun g ↦ ∃ r ∈ Finset.range k, 1 ≤ NCount g r)
      have hset : (⋃ r ∈ Finset.range k, {ω | 1 ≤ NCount (G N · ω) r}) =
          {ω | ∃ r ∈ Finset.range k, 1 ≤ NCount (G N · ω) r} := by
        ext ω; simp
      rw [show {ω | ∀ r < k, NCount (G N · ω) r = 0} =
          (⋃ r ∈ Finset.range k, {ω | 1 ≤ NCount (G N · ω) r})ᶜ by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
            Set.mem_ofPred_eq, not_exists, not_le]
          exact ⟨fun h r hr ↦ by have := h r hr; omega,
            fun h r hr ↦ by have := h r hr; omega⟩]
      rw [hset, measureReal_compl₀ hnull, probReal_univ]
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hN_all_bad
  have hii : ∀ r, k ≤ r →
      (∀ M : ℝ, Tendsto (fun N ↦ (P N).real {ω | M < (NStarCount (G N · ω) a r : ℝ)})
        atTop (𝓝 1)) ∧
      Tendsto (fun N ↦ (P N).real {ω | ∀ v : Fin (n N), activeCommCount (G N · ω) v = r →
        ∃ I : Finset (Fin (m N)), I.card = r ∧ IsBlossom (G N · ω) v I}) atTop (𝓝 1) := by
    intro r hr
    refine ⟨fun M ↦ tendsto_probReal_NStarCount_gt_of_lambda_atTop ha hn hm_upper hm_div hIndep
        hSymm hX2 hκa (hlam_top r hr) M, ?_⟩
    have hNp0 : Tendsto (fun N ↦ (P N).real {ω | NPrimeCount (G N · ω) r = 0}) atTop (𝓝 1) := by
      have heq (N : ℕ) : (P N).real {ω | NPrimeCount (G N · ω) r = 0} =
          1 - (P N).real {ω | 1 ≤ NPrimeCount (G N · ω) r} := by
        have hG : ∀ i, AEMeasurable (G N i) (P N) :=
          fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
        have hnull := nullMeasurableSet_pi_simpleGraph hG (fun g ↦ 1 ≤ NPrimeCount g r)
        rw [show {ω | NPrimeCount (G N · ω) r = 0} = {ω | 1 ≤ NPrimeCount (G N · ω) r}ᶜ by
            ext ω; simp,
          measureReal_compl₀ hnull, probReal_univ]
      simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hL1 r).2.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hNp0 tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    refine Eventually.of_forall fun N ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P N) _)
    rw [Set.mem_ofPred_eq] at hω ⊢
    intro v hv
    exact blossom_of_NPrimeCount_eq_zero hω hv
  have hiii : Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = k * a})
      atTop (𝓝 1) := by
    have hA_zero : Tendsto (fun N ↦ (P N).real {ω | HasCommonPairGeThree (G N · ω)})
        atTop (𝓝 0) := (hL1 k).1
    have hNp_all : Tendsto (fun N ↦ (P N).real
        (⋃ r ∈ Finset.Icc k (2 * k), {ω | 1 ≤ NPrimeCount (G N · ω) r})) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_finset_sum_zero (Finset.Icc k (2 * k)) _ fun r _ ↦ (hL1 r).2.1)
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun N ↦ measureReal_biUnion_finset_le (P N) _ _)
    have hstar0 : Tendsto (fun N ↦ (P N).real {ω | NStarCount (G N · ω) a k = 0})
        atTop (𝓝 0) := by
      have heq (N : ℕ) : (P N).real {ω | NStarCount (G N · ω) a k = 0} =
          1 - (P N).real {ω | 1 ≤ NStarCount (G N · ω) a k} := by
        have hG : ∀ i, AEMeasurable (G N i) (P N) :=
          fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
        have hnull := nullMeasurableSet_pi_simpleGraph hG (fun g ↦ 1 ≤ NStarCount g a k)
        rw [show {ω | NStarCount (G N · ω) a k = 0} = {ω | 1 ≤ NStarCount (G N · ω) a k}ᶜ by
            ext ω; simp,
          measureReal_compl₀ hnull, probReal_univ]
      simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((hL1 k).2.2.2 (hlam_top k le_rfl)).2.2.2
    have hbad_sum : Tendsto (fun N ↦
        (P N).real (⋃ r ∈ Finset.range k, {ω | 1 ≤ NCount (G N · ω) r}) +
        (P N).real (⋃ r ∈ Finset.Icc k (2 * k), {ω | 1 ≤ NPrimeCount (G N · ω) r}) +
        (P N).real {ω | HasCommonPairGeThree (G N · ω)} +
        (P N).real {ω | NStarCount (G N · ω) a k = 0}) atTop (𝓝 0) := by
      simpa using ((hN_all_bad.add hNp_all).add hA_zero).add hstar0
    have hneq_zero : Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) ≠ k * a})
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad_sum
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hn.eventually_ge_atTop 1, hm_div.eventually_gt_atTop 0, hκ_zero] with
        N hNn hmn hκ0
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      have hm1 : 1 ≤ m N := by
        by_contra hlt
        have hm0 : m N = 0 := by omega
        simp [hm0] at hmn
      have hbad_deg : (P N).real
          {ω | ¬ ∀ i v, 0 < vertDeg (G N i ω) v → a ≤ vertDeg (G N i ω) v} = 0 :=
        probReal_exists_bad_vertDeg_eq_zero hm1 hG hκ0
      have hsub : {ω | minDeg (unionGraph (G N · ω)) ≠ k * a} ⊆
          (⋃ r ∈ Finset.range k, {ω | 1 ≤ NCount (G N · ω) r}) ∪
          ((⋃ r ∈ Finset.Icc k (2 * k), {ω | 1 ≤ NPrimeCount (G N · ω) r}) ∪
          ({ω | HasCommonPairGeThree (G N · ω)} ∪
          ({ω | ¬ ∀ i v, 0 < vertDeg (G N i ω) v → a ≤ vertDeg (G N i ω) v} ∪
            {ω | NStarCount (G N · ω) a k = 0}))) := by
        intro ω hneq
        rw [Set.mem_ofPred_eq] at hneq
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Finset.mem_Icc,
          Set.mem_ofPred_eq, not_or, not_exists, not_le, not_not, Nat.lt_one_iff] at hnot
        rcases hnot with ⟨hN0, hNp0, hA0, hmin0, hstar_ne⟩
        exact hneq (minDeg_unionGraph_eq_of_NStarCount_pos hNn ha hN0
          (fun r hr1 hr2 ↦ hNp0 r ⟨hr1, hr2⟩) hA0 hmin0 (Nat.pos_of_ne_zero hstar_ne))
      calc (P N).real {ω | minDeg (unionGraph (G N · ω)) ≠ k * a}
          ≤ (P N).real _ := measureReal_mono hsub (measure_ne_top (P N) _)
        _ ≤ (P N).real (⋃ r ∈ Finset.range k, {ω | 1 ≤ NCount (G N · ω) r}) +
              ((P N).real (⋃ r ∈ Finset.Icc k (2 * k), {ω | 1 ≤ NPrimeCount (G N · ω) r}) +
              ((P N).real {ω | HasCommonPairGeThree (G N · ω)} +
              ((P N).real {ω | ¬ ∀ i v, 0 < vertDeg (G N i ω) v → a ≤ vertDeg (G N i ω) v} +
                (P N).real {ω | NStarCount (G N · ω) a k = 0}))) :=
            (measureReal_union_le _ _).trans (add_le_add_right ((measureReal_union_le _ _).trans
              (add_le_add_right ((measureReal_union_le _ _).trans (add_le_add_right
                (measureReal_union_le _ _) _)) _)) _)
        _ = _ := by rw [hbad_deg, zero_add]; ring
    have heq (N : ℕ) : (P N).real {ω | minDeg (unionGraph (G N · ω)) = k * a} =
        1 - (P N).real {ω | minDeg (unionGraph (G N · ω)) ≠ k * a} := by
      have hG : ∀ i, AEMeasurable (G N i) (P N) :=
        fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
      have hnull := nullMeasurableSet_pi_simpleGraph hG
        (fun g ↦ minDeg (unionGraph g) ≠ k * a)
      rw [show {ω | minDeg (unionGraph (G N · ω)) = k * a} =
          {ω | minDeg (unionGraph (G N · ω)) ≠ k * a}ᶜ by ext ω; simp,
        measureReal_compl₀ hnull, probReal_univ]
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hneq_zero
  exact ⟨⟨hi1, hi2⟩, hii, hiii⟩

/-- **Minimal degree and blossom threshold**: for integers `1 ≤ a` and `1 ≤ k`, under `n → ∞`,
independence, vertex-exchangeability, `0 < liminf κ_a`, `κ_t = 0` for `1 ≤ t < a`,
`E[X_{i_*}^2] = O(1)`, and `ln n + (k - 1) ln ln n ≺ κ (m / n) ≺ ln n + k ln ln n`, the
following hold with high probability:
1. `N_r = 0` for all `0 ≤ r ≤ k - 1`;
2. for every fixed `r ≥ k`, `N_{*r} → ∞` and each vertex `v` with `d'(v) = r` is the center of an
   `r`-blossom;
3. `minDeg (unionGraph G) = k * a`. -/
theorem corollary2 {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hn : Tendsto n atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (hκ_zero : ∀ N t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0)
    (hκm_lower : Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
      (Real.log (n N) + ((k : ℝ) - 1) * Real.log (Real.log (n N)))) atTop atTop)
    (hκm_upper : Tendsto (fun N ↦ (Real.log (n N) + (k : ℝ) * Real.log (Real.log (n N))) -
      kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop) :
    ((∀ r < k, Tendsto (fun N ↦ (P N).real {ω | NCount (G N · ω) r = 0}) atTop (𝓝 1)) ∧
      Tendsto (fun N ↦ (P N).real {ω | ∀ r < k, NCount (G N · ω) r = 0}) atTop (𝓝 1)) ∧
    (∀ r, k ≤ r →
      (∀ M : ℝ, Tendsto (fun N ↦ (P N).real {ω | M < (NStarCount (G N · ω) a r : ℝ)})
        atTop (𝓝 1)) ∧
      Tendsto (fun N ↦ (P N).real {ω | ∀ v : Fin (n N), activeCommCount (G N · ω) v = r →
        ∃ I : Finset (Fin (m N)), I.card = r ∧ IsBlossom (G N · ω) v I}) atTop (𝓝 1)) ∧
    Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = k * a}) atTop (𝓝 1) := by
  obtain ⟨c, Cκ, hc_pos, hCκ_pos, hκ_bounds⟩ := exists_pos_eventually_lt_kappaVal ha hSymm hX2 hκa
  have hL_top : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hLL_top : Tendsto (fun N ↦ Real.log (Real.log (n N))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hLL_div : Tendsto (fun N ↦ Real.log (Real.log (n N)) / Real.log (n N)) atTop (𝓝 0) := by
    have h1 : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
      isLittleO_log_rpow_atTop zero_lt_one
    simpa only [Real.rpow_one, Function.comp_def] using h1.tendsto_div_nhds_zero.comp hL_top
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdiv_lt : ∀ᶠ N in atTop,
      Real.log (Real.log (n N)) / Real.log (n N) < (k : ℝ)⁻¹ :=
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hLL_div (k : ℝ)⁻¹
      (inv_pos.mpr hk_pos))).mono fun _ hN ↦
      (abs_lt.mp (by simpa only [Real.dist_eq, sub_zero] using hN)).2
  have hwin : ∀ᶠ N in atTop,
      (1 / 2 : ℝ) * Real.log (n N) ≤ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) ∧
      kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) ≤ 2 * Real.log (n N) ∧
      (1 / (2 * Cκ)) * Real.log (n N) ≤ (m N : ℝ) / n N ∧
      (m N : ℝ) / n N ≤ (2 / c) * Real.log (n N) ∧
      0 ≤ Real.log (Real.log (n N)) ∧ 1 < Real.log (n N) := by
    filter_upwards [hκ_bounds, hL_top.eventually_gt_atTop 1, hLL_top.eventually_ge_atTop 0,
      hκm_lower.eventually_ge_atTop 0, hκm_upper.eventually_ge_atTop 0, hdiv_lt] with
      N hκ hL1 hLL0 hlow hupp hdiv
    have hk_le : (k : ℝ) * Real.log (Real.log (n N)) ≤ Real.log (n N) := by
      have := (div_lt_iff₀ (zero_lt_one.trans hL1)).mp hdiv
      have := mul_lt_mul_of_pos_left this hk_pos
      rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at this
      linarith
    have hlow' : (1 / 2 : ℝ) * Real.log (n N) ≤
        kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) := by
      have : (0 : ℝ) ≤ ((k : ℝ) - 1) * Real.log (Real.log (n N)) := mul_nonneg hk1_nn hLL0
      linarith
    have hupp' : kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) ≤ 2 * Real.log (n N) := by
      linarith
    have hκ_pos : 0 < kappaVal (n N) (m N) (P N) (G N) := hc_pos.trans_le (hκ.1.trans hκ.2.1)
    have hmn_low : (1 / (2 * Cκ)) * Real.log (n N) ≤ (m N : ℝ) / n N := by
      calc (1 / (2 * Cκ)) * Real.log (n N)
          = ((1 / 2 : ℝ) * Real.log (n N)) / Cκ := by ring
        _ ≤ ((1 / 2 : ℝ) * Real.log (n N)) / kappaVal (n N) (m N) (P N) (G N) :=
            div_le_div_of_nonneg_left (by linarith) hκ_pos hκ.2.2
        _ ≤ (kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) /
              kappaVal (n N) (m N) (P N) (G N) :=
            div_le_div_of_nonneg_right hlow' hκ_pos.le
        _ = (m N : ℝ) / n N := by field_simp [hκ_pos.ne']
    have hmn_upp : (m N : ℝ) / n N ≤ (2 / c) * Real.log (n N) := by
      calc (m N : ℝ) / n N
          = (kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) /
              kappaVal (n N) (m N) (P N) (G N) := by field_simp [hκ_pos.ne']
        _ ≤ (2 * Real.log (n N)) / kappaVal (n N) (m N) (P N) (G N) :=
            div_le_div_of_nonneg_right hupp' hκ_pos.le
        _ ≤ (2 * Real.log (n N)) / c :=
            div_le_div_of_nonneg_left (by linarith) hc_pos (hκ.1.trans hκ.2.1)
        _ = (2 / c) * Real.log (n N) := by ring
    exact ⟨hlow', hupp', hmn_low, hmn_upp, hLL0, hL1⟩
  have hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop := by
    refine tendsto_atTop_mono' atTop (hwin.mono fun N hN ↦ hN.2.2.1) ?_
    exact hL_top.const_mul_atTop (by positivity)
  have hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2) := by
    have hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨2 / c, ?_⟩
      filter_upwards [hwin, hn.eventually_ge_atTop 1] with N hN hNn
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hmul := mul_le_mul_of_nonneg_right hN.2.2.2.1 hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
      have hlog_nn : 0 ≤ Real.log (n N) := (zero_lt_one.trans hN.2.2.2.2.2).le
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg hn_pos.le
        hlog_nn)]
      linarith
    refine hmO.trans_isLittleO ((Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_)
    · filter_upwards [hn.eventually_ge_atTop 2] with N hNn hzero
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
      exact absurd hzero (by positivity)
    · have hlog_top : Tendsto (fun N ↦ (Real.log (n N))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hL_top
      refine hlog_top.congr' ?_
      filter_upwards [hn.eventually_ge_atTop 2] with N hNn
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
      field_simp [hn_pos.ne', hlog_pos.ne']
  have hlog_ratio : ∀ᶠ N in atTop,
      Real.log (1 / (2 * Cκ)) ≤ Real.log ((m N : ℝ) / n N) - Real.log (Real.log (n N)) ∧
      Real.log ((m N : ℝ) / n N) - Real.log (Real.log (n N)) ≤ Real.log (2 / c) := by
    filter_upwards [hwin] with N hN
    have hL_pos : 0 < Real.log (n N) := zero_lt_one.trans hN.2.2.2.2.2
    have hmn_pos : 0 < (m N : ℝ) / n N :=
      lt_of_lt_of_le (mul_pos (by positivity) hL_pos) hN.2.2.1
    rw [← Real.log_div hmn_pos.ne' hL_pos.ne']
    have hrat_low : 1 / (2 * Cκ) ≤ ((m N : ℝ) / n N) / Real.log (n N) :=
      (le_div_iff₀ hL_pos).mpr hN.2.2.1
    have hrat_upp : ((m N : ℝ) / n N) / Real.log (n N) ≤ 2 / c :=
      (div_le_iff₀ hL_pos).mpr hN.2.2.2.1
    exact ⟨Real.log_le_log (by positivity) hrat_low,
      Real.log_le_log (div_pos hmn_pos hL_pos) hrat_upp⟩
  have hlam_bot : ∀ r < k, Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) r) atTop atBot := by
    intro r hr
    have hupp : Tendsto (fun N ↦
        -(kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
          (Real.log (n N) + ((k : ℝ) - 1) * Real.log (Real.log (n N)))) +
          (r : ℝ) * Real.log (2 / c)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hκm_lower).atBot_add tendsto_const_nhds
    refine tendsto_atBot_mono' atTop ?_ hupp
    filter_upwards [hwin, hlog_ratio] with N hN hrat
    have hrk : (r : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : r ≤ k - 1)
    have hdiff_LL : (r : ℝ) * Real.log (Real.log (n N)) ≤
        ((k : ℝ) - 1) * Real.log (Real.log (n N)) :=
      mul_le_mul_of_nonneg_right hrk hN.2.2.2.2.1
    have hdiff_rat : (r : ℝ) * (Real.log ((m N : ℝ) / n N) - Real.log (Real.log (n N))) ≤
        (r : ℝ) * Real.log (2 / c) :=
      mul_le_mul_of_nonneg_left hrat.2 (Nat.cast_nonneg r)
    rw [lambdaVal_def, mul_comm ((m N : ℝ) / n N)]
    linarith
  have hlam_top : ∀ r, k ≤ r →
      Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) r) atTop atTop := by
    intro r hr
    have hlow : Tendsto (fun N ↦
        (Real.log (n N) + (k : ℝ) * Real.log (Real.log (n N)) -
          kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) +
          (r : ℝ) * Real.log (1 / (2 * Cκ))) atTop atTop :=
      hκm_upper.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hwin, hlog_ratio] with N hN hrat
    have hkr : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiff_LL : (k : ℝ) * Real.log (Real.log (n N)) ≤
        (r : ℝ) * Real.log (Real.log (n N)) :=
      mul_le_mul_of_nonneg_right hkr hN.2.2.2.2.1
    have hdiff_rat : (r : ℝ) * Real.log (1 / (2 * Cκ)) ≤
        (r : ℝ) * (Real.log ((m N : ℝ) / n N) - Real.log (Real.log (n N))) :=
      mul_le_mul_of_nonneg_left hrat.1 (Nat.cast_nonneg r)
    rw [lambdaVal_def, mul_comm ((m N : ℝ) / n N)]
    linarith
  exact corollary2_of_lambda ha hn hm_upper hm_div hIndep hSymm hX2 hκa
    (Eventually.of_forall hκ_zero) hlam_bot hlam_top

end Corollary2

end Papers.arxiv_2602_02166

end
