module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Jimbo, Tomomi Matsui, "Approximating
   the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games",
   arXiv:2603.22843, https://arxiv.org/abs/2603.22843. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2603_22843.Decomposition
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monte Carlo FPRAS for the Shapley Value of MCST-Saving Games

This module formalizes Algorithms 1 and 2 and all probabilistic guarantees of Section 4
(`main.tex:838-1718`) of Jimbo–Matsui (`arXiv:2603.22843`), building directly on
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge` (Hoeffding's inequality) and
`Cslib.Probability.PMF.pi_uniformOfFintype`.

## Main definitions

* `Papers.arxiv_2603_22843.samplePermDist`: uniform product distribution over `M` i.i.d.
  player orderings `Fin M → (Fin (card N) ≃ N)`.
* `Papers.arxiv_2603_22843.algo1Estimator`: the Monte Carlo Shapley estimator `ϕ^A` of
  **Algorithm 1** (`algo1`, `main.tex:888-905`).
* `Papers.arxiv_2603_22843.algo2LayerEstimator`: the per-layer estimator `ϕ^[A][h]` of
  **Algorithm 2** (`algo2`, `main.tex:1360-1385`).

## Main results

* `Papers.arxiv_2603_22843.lemma_unbiasedness`: **Lemma 4.2** (`Lemma:Unbiasedness`,
  `main.tex:916-937`) — `𝔼[ϕ^A_i] = ϕ_i`.
* `Papers.arxiv_2603_22843.lemma_marginal_mem_Icc`: **Lemma 4.3** (`Lemma:LB-UB`,
  `main.tex:1030-1046`) — `Merg(π, i) ∈ [0, n - 1]` for 0–1 weighted complete graphs.
* `Papers.arxiv_2603_22843.theorem_fpras_zeroOne_single` and
  `Papers.arxiv_2603_22843.theorem_fpras_zeroOne_all`: **Theorem 4.4** (`Theorem:FPRAS-01`,
  `main.tex:1049-1084`).
* `Papers.arxiv_2603_22843.algo1Estimator_eq_sum_algo2`: equivalence of Algorithm 1 and
  Algorithm 2 outputs (`main.tex:1330-1331`, `main.tex:1457-1479`).
* `Papers.arxiv_2603_22843.theorem_fpras_nonneg_single` and
  `Papers.arxiv_2603_22843.theorem_fpras_nonneg_all`: **Theorem 4.7**
  (`Theorem:FPRAS-non-neg`, `main.tex:1388-1424`).
-/

public section

namespace Papers.arxiv_2603_22843

open Cslib.GameTheory SimpleGraph

/-! ### Sampling distribution, Algorithm 1, Algorithm 2, and Lemma 4.2 -/

/-- Uniform distribution on `M`-tuples of i.i.d. uniformly random player permutations
`(π^(1), …, π^(M)) ∈ Π_N^M` (`main.tex:899-902`). -/
noncomputable def samplePermDist (N : Type*) [Fintype N] [DecidableEq N] (M : ℕ) :
    PMF (Fin M → (Fin (Fintype.card N) ≃ N)) :=
  let _ : Nonempty (Fin M → (Fin (Fintype.card N) ≃ N)) :=
    ⟨fun _ => (Fintype.equivFin N).symm⟩
  Cslib.Probability.PMF.uniformOfFintype (Fin M → (Fin (Fintype.card N) ≃ N))

/-- `samplePermDist N M` is the `M`-fold independent product of the uniform distribution on
player permutations `Fin (card N) ≃ N`. -/
theorem samplePermDist_eq_pi (N : Type*) [Fintype N] [DecidableEq N] (M : ℕ) :
    let _ : Nonempty (Fin (Fintype.card N) ≃ N) := ⟨(Fintype.equivFin N).symm⟩
    samplePermDist N M =
      Cslib.Probability.PMF.pi
        (fun _ : Fin M => Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N)) := by
  let _ : Nonempty (Fin (Fintype.card N) ≃ N) := ⟨(Fintype.equivFin N).symm⟩
  exact (Cslib.Probability.PMF.pi_uniformOfFintype
    (ι := Fin M) (α := fun _ => Fin (Fintype.card N) ≃ N)).symm

/-- Output `ϕ^A_i = (1 / M) ∑_{m=1}^M Merg(π^(m), i)` of **Algorithm 1** (`algo1`,
`main.tex:888-905`) on sampled permutations `ω : Fin M → (Fin (card N) ≃ N)`. -/
noncomputable def algo1Estimator {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (M : ℕ)
    (ω : Fin M → (Fin (Fintype.card N) ≃ N)) (i : N) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, marginalContribution (mcstSavingGame w) (ω m) i

/-- Per-layer output `ϕ^[A][h]_i = (1 / M) ∑_{m=1}^M Merg^[h](π^(m), i)` of **Algorithm 2**
(`algo2`, `main.tex:1360-1385`) on the `h`-th 0–1 threshold layer. -/
noncomputable def algo2LayerEstimator {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (M : ℕ) (h : Fin (numPosWeights w))
    (ω : Fin M → (Fin (Fintype.card N) ≃ N)) (i : N) : ℝ :=
  algo1Estimator (thresholdWeight w h) M ω i

/-- Expectation of `marginalContribution` under a single uniformly random player ordering equals
the Shapley value. -/
private theorem expect_single_marginal {N : Type*} [Fintype N] [DecidableEq N]
    (G : CooperativeGame N) (i : N) :
    let _ : Nonempty (Fin (Fintype.card N) ≃ N) := ⟨(Fintype.equivFin N).symm⟩
    ∑ π : Fin (Fintype.card N) ≃ N,
      (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N) π).toReal *
        marginalContribution G π i = coopShapleyValue G i := by
  let _ : Nonempty (Fin (Fintype.card N) ≃ N) := ⟨(Fintype.equivFin N).symm⟩
  have hcard : Fintype.card (Fin (Fintype.card N) ≃ N) = (Fintype.card N).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFin N).symm, Fintype.card_fin]
  have hprob : ∀ π : Fin (Fintype.card N) ≃ N,
      (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N) π).toReal =
        ((Fintype.card N).factorial : ℝ)⁻¹ := by
    intro π
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcard]
  simp_rw [hprob, ← Finset.mul_sum]
  exact (coopShapleyValue_eq_perm_avg G i).symm

/-- **Lemma 4.2** (`Lemma:Unbiasedness`, `main.tex:916-937`): for any weighted complete graph,
positive sample size `M`, and player `i ∈ N`, the Algorithm 1 estimator is unbiased:
`𝔼[ϕ^A_i] = ϕ_i`. -/
theorem lemma_unbiasedness {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) {M : ℕ} (hM : 0 < M) (i : N) :
    ∑ ω : Fin M → (Fin (Fintype.card N) ≃ N),
      (samplePermDist N M ω).toReal * algo1Estimator w M ω i =
        coopShapleyValue (mcstSavingGame w) i := by
  let _ : Nonempty (Fin (Fintype.card N) ≃ N) := ⟨(Fintype.equivFin N).symm⟩
  rw [samplePermDist_eq_pi N M]
  simp only [algo1Estimator]
  have hpull :
      ∑ ω : Fin M → (Fin (Fintype.card N) ≃ N),
        (Cslib.Probability.PMF.pi
          (fun _ : Fin M =>
            Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N)) ω).toReal *
          ((1 / (M : ℝ)) * ∑ m : Fin M, marginalContribution (mcstSavingGame w) (ω m) i) =
      (1 / (M : ℝ)) *
        ∑ ω : Fin M → (Fin (Fintype.card N) ≃ N),
          (Cslib.Probability.PMF.pi
            (fun _ : Fin M =>
              Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N)) ω).toReal *
            ∑ m : Fin M, marginalContribution (mcstSavingGame w) (ω m) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have hsum := Cslib.Probability.PMF.sum_pi_mul_sum
    (p := fun _ : Fin M =>
      Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N))
    (score := fun _ π => marginalContribution (mcstSavingGame w) π i)
  rw [hpull, hsum]
  simp_rw [expect_single_marginal]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  field_simp [hMpos.ne']

/-- **Algorithm 1 / Algorithm 2 decomposition identity** (`main.tex:1330-1331`,
`main.tex:1457-1479`): `ϕ^A_i = ∑_{h=1}^H (γ_h - γ_{h-1}) ϕ^[A][h]_i`. -/
theorem algo1Estimator_eq_sum_algo2 {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) (M : ℕ)
    (ω : Fin M → (Fin (Fintype.card N) ≃ N)) (i : N) :
    algo1Estimator w M ω i =
      ∑ h : Fin (numPosWeights w), weightDiff w h * algo2LayerEstimator w M h ω i := by
  simp only [algo1Estimator, algo2LayerEstimator]
  simp_rw [marginalContribution_eq_sum_threshold hw]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum]
  ring

/-! ### Lemma 4.3 (`Lemma:LB-UB`): 0–1 marginal contribution bounds -/

/-- For a 0–1 weighted complete graph, `mcstCost w S` is a natural number at most `S.card`. -/
private theorem mcstCost_zeroOne_isNat_and_le_card {N : Type*}
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) (S : Finset N) :
    ∃ k : ℕ, mcstCost w S = (k : ℝ) ∧ k ≤ S.card := by
  classical
  obtain ⟨T, hMST, hEq⟩ := exists_isMST_coalition w S
  have h01 : ∀ e ∈ T.edgeFinset,
      coalitionWeight w S e = 0 ∨ coalitionWeight w S e = 1 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := (T.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne
      have hne' : coalitionEmb S u ≠ coalitionEmb S v := (coalitionEmb S).injective.ne hne
      have hnd : ¬ (s(coalitionEmb S u, coalitionEmb S v) : Sym2 (Option N)).IsDiag := by
        simpa [Sym2.mk_isDiag_iff] using hne'
      simpa [coalitionWeight_mk] using isZeroOneWeight_iff.mp hw _ hnd
  let ones : Finset (Sym2 (CoalitionVert S)) :=
    T.edgeFinset.filter (fun e => coalitionWeight w S e = 1)
  refine ⟨ones.card, ?_, ?_⟩
  · rw [← hEq, edgeWeightSum_eq_sum_edgeFinset]
    have hite : ∀ e ∈ T.edgeFinset,
        coalitionWeight w S e = if coalitionWeight w S e = 1 then 1 else 0 := by
      intro e he
      rcases h01 e he with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · calc ones.card ≤ T.edgeFinset.card := Finset.card_filter_le _ _
      _ = S.card := by
        have h1 := hMST.1.2.card_edgeFinset
        rw [card_coalitionVert] at h1
        omega

/-- **Lemma 4.3** (`Lemma:LB-UB`, `main.tex:1030-1046`): in a simple MCST-saving game defined
by a 0–1 weighted complete graph, for every permutation `π ∈ Π_N` and player `i ∈ N`,
`Merg(π, i) ∈ [0, n - 1]`. -/
theorem lemma_marginal_mem_Icc {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w)
    (π : Fin (Fintype.card N) ≃ N) (i : N) :
    marginalContribution (mcstSavingGame w) π i ∈ Set.Icc 0 ((Fintype.card N : ℝ) - 1) := by
  classical
  set S := orderPredecessors π i
  have hiS : i ∉ S := not_mem_orderPredecessors π i
  have hScard : S.card ≤ Fintype.card N - 1 := by
    have hsub : S ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hx), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hle
  have hn1 : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨i⟩
  have hScardR : (S.card : ℝ) ≤ (Fintype.card N : ℝ) - 1 := by
    have hcast : ((Fintype.card N - 1 : ℕ) : ℝ) = (Fintype.card N : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hScard
  refine ⟨?_, ?_⟩
  · rw [marginalContribution_eq]
    exact mcstSavingGame_marginal_nonneg w S i
  · rw [marginalContribution_eq, mcstSavingGame_val_eq, mcstSavingGame_val_eq,
      Finset.sum_insert hiS]
    have hmerg :
        (w s(none, some i) + ∑ j ∈ S, w s(none, some j) - mcstCost w (insert i S)) -
          ((∑ j ∈ S, w s(none, some j)) - mcstCost w S) =
        w s(none, some i) + mcstCost w S - mcstCost w (insert i S) := by ring
    rw [hmerg]
    obtain ⟨k₁, hk₁_eq, hk₁_le⟩ := mcstCost_zeroOne_isNat_and_le_card hw S
    obtain ⟨k₂, hk₂_eq, _⟩ := mcstCost_zeroOne_isNat_and_le_card hw (insert i S)
    have hwi_le : w s(none, some i) ≤ 1 := hw.le_one (by simp [Sym2.mk_isDiag_iff])
    have hcS_le : mcstCost w S ≤ (Fintype.card N : ℝ) - 1 := by
      rw [hk₁_eq]
      have : (k₁ : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hk₁_le
      linarith
    rcases Nat.eq_zero_or_pos k₂ with hk₂_zero | hk₂_pos
    · have hcins_zero : mcstCost w (insert i S) = 0 := by
        rw [hk₂_eq, hk₂_zero, Nat.cast_zero]
      rw [hcins_zero, sub_zero]
      rcases hw.root i with hwi0 | hwi1
      · linarith
      · -- Since `mcstCost w (insert i S) = 0` and `w(r, i) = 1`, `r` has a weight-0
        -- neighbor in `S`.
        rcases S.eq_empty_or_nonempty with hSemp | hSne
        · rw [hSemp, Finset.insert_empty, mcstCost_singleton, hwi1] at hcins_zero
          norm_num at hcins_zero
        · obtain ⟨T, hMST, hEq⟩ := exists_isMST_coalition w (insert i S)
          rw [hcins_zero] at hEq
          have hall0 : ∀ e ∈ T.edgeFinset, coalitionWeight w (insert i S) e = 0 := by
            rw [edgeWeightSum_eq_sum_edgeFinset] at hEq
            have hnn : ∀ e ∈ T.edgeFinset, 0 ≤ coalitionWeight w (insert i S) e := by
              intro e he
              induction e using Sym2.ind with
              | _ u v =>
                have hne : u ≠ v := (T.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne
                have hne' : coalitionEmb (insert i S) u ≠ coalitionEmb (insert i S) v :=
                  (coalitionEmb _).injective.ne hne
                simpa [coalitionWeight_mk] using
                  isNonnegWeight_iff.mp hw.isNonnegWeight
                    s(coalitionEmb (insert i S) u, coalitionEmb (insert i S) v)
                    (by simpa [Sym2.mk_isDiag_iff] using hne')
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hEq
          obtain ⟨x, hxS⟩ := hSne
          obtain ⟨p⟩ := hMST.1.2.connected none (some ⟨x, Finset.mem_insert_of_mem hxS⟩)
          cases p with
          | @cons _ v _ hadj _ =>
            have hv0 : coalitionWeight w (insert i S) s(none, v) = 0 :=
              hall0 _ (mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadj))
            cases v with
            | none => exact absurd rfl hadj.ne
            | some jx =>
              rw [coalitionWeight_mk, coalitionEmb_none, coalitionEmb_some] at hv0
              have hj_ne_i : jx.1 ≠ i := by
                intro h
                rw [h, hwi1] at hv0
                norm_num at hv0
              have hjS : jx.1 ∈ S := by
                rcases Finset.mem_insert.mp jx.2 with hji | hjS
                · exact absurd hji hj_ne_i
                · exact hjS
              have hstar : mcstCost w S ≤ (S.card : ℝ) - 1 := by
                calc mcstCost w S
                    ≤ ∑ k ∈ S, w s(none, some k) := mcstCost_le_sum_root w S
                  _ = w s(none, some jx.1) + ∑ k ∈ S.erase jx.1, w s(none, some k) :=
                      (Finset.add_sum_erase S (fun k => w s(none, some k)) hjS).symm
                  _ = ∑ k ∈ S.erase jx.1, w s(none, some k) := by rw [hv0, zero_add]
                  _ ≤ ∑ _k ∈ S.erase jx.1, (1 : ℝ) :=
                      Finset.sum_le_sum fun k _ => hw.le_one (by simp [Sym2.mk_isDiag_iff])
                  _ = ((S.erase jx.1).card : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                  _ = (S.card : ℝ) - 1 := by
                      rw [Finset.card_erase_of_mem hjS,
                        Nat.cast_sub (Finset.card_pos.mpr ⟨jx.1, hjS⟩), Nat.cast_one]
              linarith
    · have hcins_ge1 : (1 : ℝ) ≤ mcstCost w (insert i S) := by
        rw [hk₂_eq]
        exact_mod_cast hk₂_pos
      linarith

/-! ### Reusable finite-PMF Hoeffding and union-bound lemmas -/

/-- Finite union bound for `PMF.toOuterMeasure` in `ℝ` on a finite sample space. -/
private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} [Finite α] (p : PMF α)
    (s : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  have := Fintype.ofFinite α
  classical
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ ⋃ i ∈ s, E i
  · rw [ite_eq_left ha]
    obtain ⟨i, hi, haE⟩ := Set.mem_iUnion₂.mp ha
    have hsingle : (if a ∈ E i then (p a).toReal else 0) ≤
        ∑ j ∈ s, if a ∈ E j then (p a).toReal else 0 :=
      Finset.single_le_sum (f := fun j => if a ∈ E j then (p a).toReal else 0)
        (fun j _ => by split_ifs <;> positivity) hi
    rwa [ite_eq_left haE] at hsingle
  · rw [ite_eq_right ha]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

/-- The total outer measure of `Set.univ` under any PMF is `1` in `ℝ`. -/
private theorem toOuterMeasure_univ_toReal {α : Type*} (p : PMF α) :
    (p.toOuterMeasure Set.univ).toReal = 1 := by
  have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p Set.univ
  have hemp : p.toOuterMeasure ∅ = 0 := p.toOuterMeasure.empty
  rw [Set.compl_univ, hemp, ENNReal.toReal_zero, add_zero] at h
  exact h

/-- Core Hoeffding tail bound for a single non-null player in a 0–1 weighted complete graph
(`main.tex:1087-1139`). -/
private theorem hoeffding_zeroOne_rel_tail {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) {i : N}
    (hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 0 < M) :
    ((samplePermDist N M).toOuterMeasure
      {ω | ε ≤ |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
        coopShapleyValue (mcstSavingGame w) i}).toReal ≤
      2 * Real.exp
        (-2 * (M : ℝ) * ε ^ 2 /
          ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4)) := by
  let _ : Nonempty (Fin (Fintype.card N) ≃ N) := ⟨(Fintype.equivFin N).symm⟩
  have hn2 : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by
    exact_mod_cast two_le_card_of_not_isNullPlayer hnonnull
  set n : ℝ := (Fintype.card N : ℝ)
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hϕ_lb : 1 / (n * (n - 1)) ≤ coopShapleyValue (mcstSavingGame w) i :=
    cor_shapley_lb_of_not_null hw hnonnull
  have hϕ_pos : 0 < coopShapleyValue (mcstSavingGame w) i := lt_of_lt_of_le (by positivity) hϕ_lb
  set t : ℝ := ε / (n * (n - 1))
  have ht_pos : 0 < t := by positivity
  have hsub :
      {ω : Fin M → (Fin (Fintype.card N) ≃ N) |
        ε ≤ |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i} ⊆
      {ω : Fin M → (Fin (Fintype.card N) ≃ N) |
        (M : ℝ) * t ≤
          |(∑ m : Fin M, marginalContribution (mcstSavingGame w) (ω m) i) -
            ∑ _m : Fin M, ∑ π : Fin (Fintype.card N) ≃ N,
              (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N) π).toReal *
                marginalContribution (mcstSavingGame w) π i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : ε * coopShapleyValue (mcstSavingGame w) i ≤
        |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| :=
      (le_div_iff₀ hϕ_pos).mp hω
    have h2 : t ≤ |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| := by
      have ht_le : t ≤ ε * coopShapleyValue (mcstSavingGame w) i := by
        calc t = ε * (1 / (n * (n - 1))) := by simp only [t, mul_one_div]
          _ ≤ ε * coopShapleyValue (mcstSavingGame w) i :=
            mul_le_mul_of_nonneg_left hϕ_lb hε.le
      exact ht_le.trans h1
    have hmean :
        (∑ _m : Fin M, ∑ π : Fin (Fintype.card N) ≃ N,
          (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N) π).toReal *
            marginalContribution (mcstSavingGame w) π i) =
          (M : ℝ) * coopShapleyValue (mcstSavingGame w) i := by
      simp_rw [expect_single_marginal]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hmean]
    have hscale :
        (∑ m : Fin M, marginalContribution (mcstSavingGame w) (ω m) i) -
          (M : ℝ) * coopShapleyValue (mcstSavingGame w) i =
        (M : ℝ) * (algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i) := by
      simp only [algo1Estimator]
      field_simp [hM_pos.ne']
    rw [hscale, abs_mul, abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_left h2 hM_pos.le
  have hmono :
      ((samplePermDist N M).toOuterMeasure
        {ω | ε ≤ |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i}).toReal ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | (M : ℝ) * t ≤
          |(∑ m : Fin M, marginalContribution (mcstSavingGame w) (ω m) i) -
            ∑ _m : Fin M, ∑ π : Fin (Fintype.card N) ≃ N,
              (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N) π).toReal *
                marginalContribution (mcstSavingGame w) π i|}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((samplePermDist N M).toOuterMeasure.mono hsub)
  have hhoeff :=
    Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
      (p := fun _ : Fin M => Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card N) ≃ N))
      (score := fun _ π => marginalContribution (mcstSavingGame w) π i)
      (bound := n - 1) (ε := (M : ℝ) * t) hn1_pos.le
      (fun _ π _ => lemma_marginal_mem_Icc hw π i) (by positivity)
  rw [← samplePermDist_eq_pi N M] at hhoeff
  refine hmono.trans (hhoeff.trans_eq ?_)
  congr 2
  rw [Fintype.card_fin]
  simp only [t]
  field_simp [hM_pos.ne', hn_pos.ne', hn1_pos.ne']

/-- Exponential algebraic helper: if `M ≥ n^2 * (n - 1)^4 * ln(2 * C / δ) / (2 * ε^2)`
with `C ≥ 1`, `n ≥ 2`, `ε > 0`, `0 < δ < 1`, then `0 < M` and
`2 * exp(-2 * M * ε^2 / (n^2 * (n - 1)^4)) ≤ δ / C`. -/
private theorem sample_size_exp_bound {n ε δ C : ℝ} {M : ℕ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 1 ≤ C)
    (hM_ge : n ^ 2 * (n - 1) ^ 4 * Real.log (2 * C / δ) / (2 * ε ^ 2) ≤ (M : ℝ)) :
    0 < M ∧ 2 * Real.exp (-2 * (M : ℝ) * ε ^ 2 / (n ^ 2 * (n - 1) ^ 4)) ≤ δ / C := by
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hC_pos : 0 < C := by linarith
  have hratio : 1 < 2 * C / δ := by
    rw [one_lt_div hδ0]
    linarith
  have hlog_pos : 0 < Real.log (2 * C / δ) := Real.log_pos hratio
  have hdenom_pos : 0 < n ^ 2 * (n - 1) ^ 4 := by positivity
  have hrhs_pos : 0 < n ^ 2 * (n - 1) ^ 4 * Real.log (2 * C / δ) / (2 * ε ^ 2) := by positivity
  have hM_posR : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hrhs_pos hM_ge
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_posR
  refine ⟨hM_pos, ?_⟩
  have hexp_le :
      -2 * (M : ℝ) * ε ^ 2 / (n ^ 2 * (n - 1) ^ 4) ≤ -Real.log (2 * C / δ) := by
    have hmul : n ^ 2 * (n - 1) ^ 4 * Real.log (2 * C / δ) ≤ (M : ℝ) * (2 * ε ^ 2) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε ^ 2)).mp hM_ge
    rw [div_le_iff₀ hdenom_pos]
    linarith
  have h2 : 2 * Real.exp (-2 * (M : ℝ) * ε ^ 2 / (n ^ 2 * (n - 1) ^ 4)) ≤
      2 * Real.exp (-Real.log (2 * C / δ)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  have h3 : 2 * Real.exp (-Real.log (2 * C / δ)) = δ / C := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * C / δ)]
    field_simp [hC_pos.ne', hδ0.ne']
  exact h2.trans_eq h3

/-! ### Theorem 4.4 (`Theorem:FPRAS-01`): 0–1 weighted complete graph -/

/-- **Theorem 4.4 (1)** (`Theorem:FPRAS-01`, `main.tex:1049-1068`):
for a simple MCST-saving game on a 0–1 weighted complete graph, a non-null player `i ∈ N`,
`ε > 0`, `0 < δ < 1`, and `M ≥ n^2 (n - 1)^4 ln(2 / δ) / (2 ε^2)`, Algorithm 1 satisfies
`Pr[|ϕ^A_i - ϕ_i| / ϕ_i < ε] ≥ 1 - δ`. -/
theorem theorem_fpras_zeroOne_single {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w) {i : N}
    (hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 / δ)) / (2 * ε ^ 2) ≤ (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i < ε}).toReal := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by
    exact_mod_cast two_le_card_of_not_isNullPlayer hnonnull
  have hM' : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 * 1 / δ)) / (2 * ε ^ 2) ≤ (M : ℝ) := by
    simpa [mul_one] using hM
  obtain ⟨hM_pos, hexp⟩ := sample_size_exp_bound hn2 hε hδ0 hδ1 le_rfl hM'
  have htail := (hoeffding_zeroOne_rel_tail hw hnonnull hε hM_pos).trans hexp
  rw [div_one] at htail
  have hcompl :
      ({ω : Fin M → (Fin (Fintype.card N) ≃ N) |
        |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i < ε})ᶜ =
      {ω | ε ≤ |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
        coopShapleyValue (mcstSavingGame w) i} := by
    ext ω; simp [not_lt]
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePermDist N M)
    {ω | |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
      coopShapleyValue (mcstSavingGame w) i < ε}
  rw [hcompl] at hsum1
  linarith

/-- **Theorem 4.4 (2)** (`Theorem:FPRAS-01`, `main.tex:1071-1084`):
for a simple MCST-saving game on a 0–1 weighted complete graph satisfying Assumption 4.1
(every player is non-null), `ε > 0`, `0 < δ < 1`, and
`M ≥ n^2 (n - 1)^4 ln(2n / δ) / (2 ε^2)`, Algorithm 1 satisfies
`Pr[∀ i ∈ N, |ϕ^A_i - ϕ_i| / ϕ_i < ε] ≥ 1 - δ`. -/
theorem theorem_fpras_zeroOne_all {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsZeroOneWeight w)
    (hnonnull : ∀ i : N, ¬ IsNullPlayer (mcstSavingGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 * (Fintype.card N : ℝ) / δ)) / (2 * ε ^ 2) ≤ (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i < ε}).toReal := by
  rcases isEmpty_or_nonempty N with hEmp | hNe
  · have huniv :
        {ω : Fin M → (Fin (Fintype.card N) ≃ N) |
          ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
            coopShapleyValue (mcstSavingGame w) i < ε} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i
      exact hEmp.elim i
    rw [huniv, toOuterMeasure_univ_toReal]
    linarith
  · obtain ⟨i₀⟩ := hNe
    have hn2 : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by
      exact_mod_cast two_le_card_of_not_isNullPlayer (hnonnull i₀)
    have hn1 : (1 : ℝ) ≤ (Fintype.card N : ℝ) := by linarith
    obtain ⟨hM_pos, hexp⟩ := sample_size_exp_bound hn2 hε hδ0 hδ1 hn1 hM
    let bad : N → Set (Fin M → (Fin (Fintype.card N) ≃ N)) := fun i =>
      {ω | ε ≤ |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
        coopShapleyValue (mcstSavingGame w) i}
    have hcompl :
        ({ω : Fin M → (Fin (Fintype.card N) ≃ N) |
          ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
            coopShapleyValue (mcstSavingGame w) i < ε})ᶜ =
        ⋃ i ∈ (Finset.univ : Finset N), bad i := by
      ext ω
      simp [bad]
    have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePermDist N M)
      {ω | ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
        coopShapleyValue (mcstSavingGame w) i < ε}
    rw [hcompl] at hsum1
    have hunion :
        ((samplePermDist N M).toOuterMeasure (⋃ i ∈ (Finset.univ : Finset N), bad i)).toReal ≤
          δ := by
      calc ((samplePermDist N M).toOuterMeasure (⋃ i ∈ (Finset.univ : Finset N), bad i)).toReal
          ≤ ∑ i ∈ (Finset.univ : Finset N),
              ((samplePermDist N M).toOuterMeasure (bad i)).toReal :=
            toOuterMeasure_biUnion_toReal_le _ _ _
        _ ≤ ∑ _i ∈ (Finset.univ : Finset N), (δ / (Fintype.card N : ℝ)) :=
            Finset.sum_le_sum fun i _ =>
              (hoeffding_zeroOne_rel_tail hw (hnonnull i) hε hM_pos).trans hexp
        _ = (Fintype.card N : ℝ) * (δ / (Fintype.card N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = δ := mul_div_cancel₀ δ (by linarith)
    linarith

/-! ### Theorem 4.7 (`Theorem:FPRAS-non-neg`): non-negatively weighted complete graph -/

/-- If `h ∉ activeLayers w i`, then `ϕ^[h]_i = 0` and `algo2LayerEstimator w M h ω i = 0`. -/
private theorem algo2LayerEstimator_eq_zero_of_not_mem {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (M : ℕ) {h : Fin (numPosWeights w)}
    {i : N} (hnot : h ∉ activeLayers w i) (ω : Fin M → (Fin (Fintype.card N) ≃ N)) :
    coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i = 0 ∧
      algo2LayerEstimator w M h ω i = 0 := by
  have hzero : coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i = 0 := by
    by_contra hne
    exact hnot (mem_activeLayers_iff.mpr hne)
  have hnull : IsNullPlayer (mcstSavingGame (thresholdWeight w h)) i :=
    (lemma_null_iff_shapley_eq_zero (thresholdWeight w h) i).mpr hzero
  refine ⟨hzero, ?_⟩
  simp only [algo2LayerEstimator, algo1Estimator]
  have hsum0 :
      ∑ m : Fin M, marginalContribution (mcstSavingGame (thresholdWeight w h)) (ω m) i = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [marginalContribution_eq, hnull _ (not_mem_orderPredecessors (ω m) i), sub_self]
  rw [hsum0, mul_zero]

/-- Deterministic weighted-average transfer (`main.tex:1492-1558`): if every active layer
`h ∈ ℋ_i` satisfies relative error `< ε`, then the full estimator `ϕ^A_i` also satisfies
relative error `< ε`. -/
private theorem rel_error_lt_of_forall_activeLayers {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) (M : ℕ)
    {i : N} (hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i)
    {ε : ℝ} {ω : Fin M → (Fin (Fintype.card N) ≃ N)}
    (hgood : ∀ h ∈ activeLayers w i,
      |algo2LayerEstimator w M h ω i -
        coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i| /
      coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i < ε) :
    |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
      coopShapleyValue (mcstSavingGame w) i < ε := by
  have hϕ_pos : 0 < coopShapleyValue (mcstSavingGame w) i :=
    lt_of_le_of_ne (mcstSavingGame_shapleyValue_nonneg w i)
      (Ne.symm (mt (lemma_null_iff_shapley_eq_zero w i).mpr hnonnull))
  rw [div_lt_iff₀ hϕ_pos]
  rw [algo1Estimator_eq_sum_algo2 hw M ω i, cor_decomp_shapley hw i, ← Finset.sum_sub_distrib]
  have hdiff_eq :
      ∑ h : Fin (numPosWeights w),
        (weightDiff w h * algo2LayerEstimator w M h ω i -
          weightDiff w h * coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i) =
      ∑ h ∈ activeLayers w i,
        weightDiff w h *
          (algo2LayerEstimator w M h ω i -
            coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (activeLayers w i))]
    · refine Finset.sum_congr rfl fun h _ => ?_; ring
    · intro h _ hnot
      obtain ⟨h0, ha0⟩ := algo2LayerEstimator_eq_zero_of_not_mem M hnot ω
      rw [h0, ha0, mul_zero, sub_self]
  have hϕ_eq :
      ∑ h : Fin (numPosWeights w),
        weightDiff w h * coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i =
      ∑ h ∈ activeLayers w i,
        weightDiff w h * coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i := by
    rw [← Finset.sum_subset (Finset.subset_univ (activeLayers w i))]
    intro h _ hnot
    obtain ⟨h0, _⟩ := algo2LayerEstimator_eq_zero_of_not_mem M hnot ω
    rw [h0, mul_zero]
  rw [hdiff_eq, hϕ_eq, Finset.mul_sum]
  have habs :
      |∑ h ∈ activeLayers w i,
          weightDiff w h *
            (algo2LayerEstimator w M h ω i -
              coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i)| ≤
      ∑ h ∈ activeLayers w i,
        weightDiff w h *
          |algo2LayerEstimator w M h ω i -
            coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i| := by
    calc |∑ h ∈ activeLayers w i,
            weightDiff w h *
              (algo2LayerEstimator w M h ω i -
                coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i)|
        ≤ ∑ h ∈ activeLayers w i,
            |weightDiff w h *
              (algo2LayerEstimator w M h ω i -
                coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h ∈ activeLayers w i,
            weightDiff w h *
              |algo2LayerEstimator w M h ω i -
                coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i| := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [abs_mul, abs_of_pos (weightDiff_pos w h)]
  have hlt :
      ∑ h ∈ activeLayers w i,
        weightDiff w h *
          |algo2LayerEstimator w M h ω i -
            coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i| <
      ∑ h ∈ activeLayers w i,
        ε * (weightDiff w h * coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i) := by
    refine Finset.sum_lt_sum_of_nonempty (activeLayers_nonempty_of_not_isNullPlayer hw hnonnull) ?_
    intro h hh
    have hne : coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i ≠ 0 :=
      mem_activeLayers_iff.mp hh
    have hϕh_pos : 0 < coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i :=
      lt_of_le_of_ne (mcstSavingGame_shapleyValue_nonneg _ i) hne.symm
    have hlt_h :
        |algo2LayerEstimator w M h ω i -
          coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i| <
        ε * coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i :=
      (div_lt_iff₀ hϕh_pos).mp (hgood h hh)
    have hmul := mul_lt_mul_of_pos_left hlt_h (weightDiff_pos w h)
    linarith
  exact lt_of_le_of_lt habs hlt

/-- **Theorem 4.7 (1)** (`Theorem:FPRAS-non-neg`, `main.tex:1388-1408`):
for an MCST-saving game defined by a non-negatively weighted complete graph, a non-null player
`i ∈ N`, `ε > 0`, `0 < δ < 1`, and `M ≥ n^2 (n - 1)^4 ln(2H / δ) / (2 ε^2)` (where
`H = numPosWeights w`), Algorithm 1 / Algorithm 2 satisfies
`Pr[|ϕ^A_i - ϕ_i| / ϕ_i < ε] ≥ 1 - δ`. -/
theorem theorem_fpras_nonneg_single {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) {i : N}
    (hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 * (numPosWeights w : ℝ) / δ)) / (2 * ε ^ 2) ≤ (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i < ε}).toReal := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by
    exact_mod_cast two_le_card_of_not_isNullPlayer hnonnull
  have hH1 : (1 : ℝ) ≤ (numPosWeights w : ℝ) := by
    exact_mod_cast one_le_numPosWeights_of_not_isNullPlayer hw hnonnull
  obtain ⟨hM_pos, hexp⟩ := sample_size_exp_bound hn2 hε hδ0 hδ1 hH1 hM
  let badH : Fin (numPosWeights w) → Set (Fin M → (Fin (Fintype.card N) ≃ N)) := fun h =>
    {ω | ε ≤ |algo2LayerEstimator w M h ω i -
      coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i| /
      coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i}
  have hsub :
      ({ω : Fin M → (Fin (Fintype.card N) ≃ N) |
        |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i < ε})ᶜ ⊆
      ⋃ h ∈ activeLayers w i, badH h := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, badH, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact hω (rel_error_lt_of_forall_activeLayers hw M hnonnull hnot)
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePermDist N M)
    {ω | |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
      coopShapleyValue (mcstSavingGame w) i < ε}
  have hcompl_le :
      ((samplePermDist N M).toOuterMeasure
        ({ω | |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i < ε})ᶜ).toReal ≤ δ := by
    calc ((samplePermDist N M).toOuterMeasure _).toReal
        ≤ ((samplePermDist N M).toOuterMeasure (⋃ h ∈ activeLayers w i, badH h)).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ((samplePermDist N M).toOuterMeasure.mono hsub)
      _ ≤ ∑ h ∈ activeLayers w i, ((samplePermDist N M).toOuterMeasure (badH h)).toReal :=
          toOuterMeasure_biUnion_toReal_le _ _ _
      _ ≤ ∑ _h ∈ activeLayers w i, (δ / (numPosWeights w : ℝ)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hne : coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i ≠ 0 :=
            mem_activeLayers_iff.mp hh
          have hnn_h : ¬ IsNullPlayer (mcstSavingGame (thresholdWeight w h)) i :=
            mt (lemma_null_iff_shapley_eq_zero _ i).mp hne
          exact (hoeffding_zeroOne_rel_tail (thresholdWeight_isZeroOne w h) hnn_h hε hM_pos).trans
            hexp
      _ = ((activeLayers w i).card : ℝ) * (δ / (numPosWeights w : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (numPosWeights w : ℝ) * (δ / (numPosWeights w : ℝ)) := by
          have hle : ((activeLayers w i).card : ℝ) ≤ (numPosWeights w : ℝ) := by
            have hc : (activeLayers w i).card ≤ Fintype.card (Fin (numPosWeights w)) :=
              Finset.card_le_univ _
            rw [Fintype.card_fin] at hc
            exact_mod_cast hc
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = δ := mul_div_cancel₀ δ (by linarith)
  linarith

/-- **Theorem 4.7 (2)** (`Theorem:FPRAS-non-neg`, `main.tex:1411-1424`):
for an MCST-saving game defined by a non-negatively weighted complete graph satisfying
Assumption 4.1 (every player is non-null), `ε > 0`, `0 < δ < 1`, and
`M ≥ n^2 (n - 1)^4 ln(2nH / δ) / (2 ε^2)`, Algorithm 1 / Algorithm 2 satisfies
`Pr[∀ i ∈ N, |ϕ^A_i - ϕ_i| / ϕ_i < ε] ≥ 1 - δ`. -/
theorem theorem_fpras_nonneg_all {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w)
    (hnonnull : ∀ i : N, ¬ IsNullPlayer (mcstSavingGame w) i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℕ}
    (hM : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
      Real.log (2 * (Fintype.card N : ℝ) * (numPosWeights w : ℝ) / δ)) / (2 * ε ^ 2) ≤
      (M : ℝ)) :
    1 - δ ≤
      ((samplePermDist N M).toOuterMeasure
        {ω | ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
          coopShapleyValue (mcstSavingGame w) i < ε}).toReal := by
  rcases isEmpty_or_nonempty N with hEmp | hNe
  · have huniv :
        {ω : Fin M → (Fin (Fintype.card N) ≃ N) |
          ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
            coopShapleyValue (mcstSavingGame w) i < ε} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i
      exact hEmp.elim i
    rw [huniv, toOuterMeasure_univ_toReal]
    linarith
  · obtain ⟨i₀⟩ := hNe
    have hn2 : (2 : ℝ) ≤ (Fintype.card N : ℝ) := by
      exact_mod_cast two_le_card_of_not_isNullPlayer (hnonnull i₀)
    have hH1 : (1 : ℝ) ≤ (numPosWeights w : ℝ) := by
      exact_mod_cast one_le_numPosWeights_of_not_isNullPlayer hw (hnonnull i₀)
    have hC1 : (1 : ℝ) ≤ (Fintype.card N : ℝ) * (numPosWeights w : ℝ) := by nlinarith
    have hM' : ((Fintype.card N : ℝ) ^ 2 * ((Fintype.card N : ℝ) - 1) ^ 4 *
        Real.log (2 * ((Fintype.card N : ℝ) * (numPosWeights w : ℝ)) / δ)) / (2 * ε ^ 2) ≤
        (M : ℝ) := by
      simpa [mul_assoc] using hM
    obtain ⟨hM_pos, hexp⟩ := sample_size_exp_bound hn2 hε hδ0 hδ1 hC1 hM'
    let badIH : N → Fin (numPosWeights w) → Set (Fin M → (Fin (Fintype.card N) ≃ N)) :=
      fun i h =>
        {ω | ε ≤ |algo2LayerEstimator w M h ω i -
          coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i| /
          coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i}
    have hsub :
        ({ω : Fin M → (Fin (Fintype.card N) ≃ N) |
          ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
            coopShapleyValue (mcstSavingGame w) i < ε})ᶜ ⊆
        ⋃ i ∈ (Finset.univ : Finset N), ⋃ h ∈ activeLayers w i, badIH i h := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_iUnion, badIH, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      exact hω fun i =>
        rel_error_lt_of_forall_activeLayers hw M (hnonnull i)
          (fun h hh => hnot i (Finset.mem_univ i) h hh)
    have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePermDist N M)
      {ω | ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
        coopShapleyValue (mcstSavingGame w) i < ε}
    have hcompl_le :
        ((samplePermDist N M).toOuterMeasure
          ({ω | ∀ i : N, |algo1Estimator w M ω i - coopShapleyValue (mcstSavingGame w) i| /
            coopShapleyValue (mcstSavingGame w) i < ε})ᶜ).toReal ≤ δ := by
      calc ((samplePermDist N M).toOuterMeasure _).toReal
          ≤ ((samplePermDist N M).toOuterMeasure
              (⋃ i ∈ (Finset.univ : Finset N), ⋃ h ∈ activeLayers w i, badIH i h)).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              ((samplePermDist N M).toOuterMeasure.mono hsub)
        _ ≤ ∑ i ∈ (Finset.univ : Finset N),
              ((samplePermDist N M).toOuterMeasure (⋃ h ∈ activeLayers w i, badIH i h)).toReal :=
            toOuterMeasure_biUnion_toReal_le _ _ _
        _ ≤ ∑ i ∈ (Finset.univ : Finset N),
              ∑ h ∈ activeLayers w i, ((samplePermDist N M).toOuterMeasure (badIH i h)).toReal :=
            Finset.sum_le_sum fun i _ => toOuterMeasure_biUnion_toReal_le _ _ _
        _ ≤ ∑ i ∈ (Finset.univ : Finset N),
              ∑ _h ∈ activeLayers w i,
                (δ / ((Fintype.card N : ℝ) * (numPosWeights w : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h hh => ?_
            have hne : coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i ≠ 0 :=
              mem_activeLayers_iff.mp hh
            have hnn_h : ¬ IsNullPlayer (mcstSavingGame (thresholdWeight w h)) i :=
              mt (lemma_null_iff_shapley_eq_zero _ i).mp hne
            exact (hoeffding_zeroOne_rel_tail (thresholdWeight_isZeroOne w h) hnn_h hε hM_pos).trans
              hexp
        _ ≤ ∑ _i ∈ (Finset.univ : Finset N),
              (numPosWeights w : ℝ) *
                (δ / ((Fintype.card N : ℝ) * (numPosWeights w : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle : ((activeLayers w i).card : ℝ) ≤ (numPosWeights w : ℝ) := by
              have hc : (activeLayers w i).card ≤ Fintype.card (Fin (numPosWeights w)) :=
                Finset.card_le_univ _
              rw [Fintype.card_fin] at hc
              exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (Fintype.card N : ℝ) *
              ((numPosWeights w : ℝ) *
                (δ / ((Fintype.card N : ℝ) * (numPosWeights w : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = δ := by
            have hn_ne : (Fintype.card N : ℝ) ≠ 0 := by linarith
            have hH_ne : (numPosWeights w : ℝ) ≠ 0 := by linarith
            field_simp [hn_ne, hH_ne]
    linarith

end Papers.arxiv_2603_22843
