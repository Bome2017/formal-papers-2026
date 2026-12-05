module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13588.HomogeneousLocal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic

/-!
# Heterogeneous Local-Information Achievability and Escape Concentration

Formalizes heterogeneous local-information achievability for tandem BECs: `hetVMax`, `hetVMin`,
`hetExtEps`, `hetMeanTime`, `hetTau`, `hetKappa`, `hetKappa_sep_gt`, `hetEscapeEvent_prob_le`,
`repaired_prop_colli_het`, `localErrorProb_bitSep_het_le`, `le_infoVelocity_local_het_poly`,
`le_infoVelocity_local_het_const`, and the literal-denominator counterexamples
`eventually_not_literal_prop_colli_het` and `not_literal_prop_colli_het`.

Corresponds to `arXiv_v1/app_achieve_het_wo_GSI.tex` in
`arXiv:2604.13588v1`. Uses `repairedEventA` and repairs eq. `\eqref{eq: suffi_cond_het}` by
applying `max(1 / v_min - 1, 1)^2` to the entire denominator.
-/

public section

namespace Papers.arxiv_2604_13588

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Extreme Link Velocities and Cumulative Mean Traversal Time -/

/-- Maximum single-hop non-erasure probability `v_{\max} = 1 - \inf_{i ≥ 0} ε_i`. -/
noncomputable def hetVMax (ε : ℕ → ℝ) : ℝ := 1 - ⨅ i : ℕ, ε i

/-- Unfolding equation for `hetVMax`. -/
theorem hetVMax_def (ε : ℕ → ℝ) : hetVMax ε = 1 - ⨅ i : ℕ, ε i := by rfl

/-- Minimum single-hop non-erasure probability `v_{\min} = 1 - \sup_{i ≥ 0} ε_i`. -/
noncomputable def hetVMin (ε : ℕ → ℝ) : ℝ := 1 - ⨆ i : ℕ, ε i

/-- Unfolding equation for `hetVMin`. -/
theorem hetVMin_def (ε : ℕ → ℝ) : hetVMin ε = 1 - ⨆ i : ℕ, ε i := by rfl

@[simp] theorem hetVMax_const (p : ℝ) : hetVMax (fun _ ↦ p) = 1 - p := by
  rw [hetVMax_def, ciInf_const]

@[simp] theorem hetVMin_const (p : ℝ) : hetVMin (fun _ ↦ p) = 1 - p := by
  rw [hetVMin_def, ciSup_const]

private theorem bddBelow_range_of_assumption {ε : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ) : BddBelow (Set.range ε) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact (hε.pos_and_lt_one i).1.le⟩

private theorem bddAbove_range_of_assumption {ε : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ) : BddAbove (Set.range ε) := by
  obtain ⟨b, _, hbi⟩ := hε.exists_bound; exact ⟨b, by rintro _ ⟨i, rfl⟩; exact hbi i⟩

/-- Strict positivity `0 < hetVMin ε` under `AssumptionErasureProb`. -/
theorem hetVMin_pos {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) : 0 < hetVMin ε := by
  obtain ⟨b, _, hbi⟩ := hε.exists_bound; rw [hetVMin_def]; linarith [ciSup_le hbi]

/-- Pointwise lower bound `hetVMin ε ≤ 1 - ε i` under `AssumptionErasureProb`. -/
theorem hetVMin_le_one_sub {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) (i : ℕ) :
    hetVMin ε ≤ 1 - ε i := by
  rw [hetVMin_def]; linarith [le_ciSup (bddAbove_range_of_assumption hε) i]

/-- Pointwise upper bound `1 - ε i ≤ hetVMax ε` under `AssumptionErasureProb`. -/
theorem one_sub_le_hetVMax {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) (i : ℕ) :
    1 - ε i ≤ hetVMax ε := by
  rw [hetVMax_def]; linarith [ciInf_le (bddBelow_range_of_assumption hε) i]

/-- Ordering `hetVMin ε ≤ hetVMax ε` under `AssumptionErasureProb`. -/
theorem hetVMin_le_hetVMax {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) :
    hetVMin ε ≤ hetVMax ε := (hetVMin_le_one_sub hε 0).trans (one_sub_le_hetVMax hε 0)

/-- Upper bound `hetVMax ε ≤ 1` under `AssumptionErasureProb`. -/
theorem hetVMax_le_one {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) : hetVMax ε ≤ 1 := by
  rw [hetVMax_def]; linarith [le_ciInf fun i ↦ (hε.pos_and_lt_one i).1.le]

/-- Upper bound `hetVMin ε ≤ 1` under `AssumptionErasureProb`. -/
theorem hetVMin_le_one {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) : hetVMin ε ≤ 1 :=
  (hetVMin_le_hetVMax hε).trans (hetVMax_le_one hε)

/-- Extended erasure probability sequence equal to `ε i` on physical hops `i < k` and
`1 - hetVMin ε` on virtual hops `i ≥ k`. -/
noncomputable def hetExtEps (ε : ℕ → ℝ) (k i : ℕ) : ℝ := if i < k then ε i else 1 - hetVMin ε

/-- Unfolding equation for `hetExtEps`. -/
theorem hetExtEps_def (ε : ℕ → ℝ) (k i : ℕ) :
    hetExtEps ε k i = if i < k then ε i else 1 - hetVMin ε := by rfl

/-- Exact match between `1 - hetExtEps ε k i` and `waveFrontStepProb ε k (hetVMin ε) i`. -/
theorem one_sub_hetExtEps_eq_waveFrontStepProb (ε : ℕ → ℝ) (k i : ℕ) :
    1 - hetExtEps ε k i = waveFrontStepProb ε k (hetVMin ε) i := by
  rw [hetExtEps_def, waveFrontStepProb_def]; split_ifs <;> ring

private theorem hetVMin_le_one_sub_hetExtEps {ε : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ) (k i : ℕ) :
    hetVMin ε ≤ 1 - hetExtEps ε k i ∧ 1 - hetExtEps ε k i ≤ hetVMax ε := by
  rw [hetExtEps_def]; split_ifs
  · exact ⟨hetVMin_le_one_sub hε i, one_sub_le_hetVMax hε i⟩
  · exact ⟨by linarith, by linarith [hetVMin_le_hetVMax hε]⟩

/-- Cumulative expected traversal time `T(i) = ∑_{ℓ=0}^{i-1} 1 / (1 - hetExtEps ε k ℓ)`. -/
noncomputable def hetMeanTime (ε : ℕ → ℝ) (k i : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range i, 1 / (1 - hetExtEps ε k ℓ)

/-- Unfolding equation for `hetMeanTime`. -/
theorem hetMeanTime_def (ε : ℕ → ℝ) (k i : ℕ) :
    hetMeanTime ε k i = ∑ ℓ ∈ Finset.range i, 1 / (1 - hetExtEps ε k ℓ) := by rfl

@[simp] theorem hetMeanTime_zero (ε : ℕ → ℝ) (k : ℕ) : hetMeanTime ε k 0 = 0 := by
  rw [hetMeanTime_def, Finset.range_zero, Finset.sum_empty]

theorem hetMeanTime_succ (ε : ℕ → ℝ) (k i : ℕ) :
    hetMeanTime ε k (i + 1) = hetMeanTime ε k i + 1 / (1 - hetExtEps ε k i) := by
  rw [hetMeanTime_def, hetMeanTime_def, Finset.sum_range_succ]

/-- For `i ≤ k`, `hetMeanTime ε k i` coincides with `∑_{ℓ=0}^{i-1} 1 / (1 - ε ℓ)`. -/
theorem hetMeanTime_eq_sum_of_le (ε : ℕ → ℝ) {k i : ℕ} (hi : i ≤ k) :
    hetMeanTime ε k i = ∑ ℓ ∈ Finset.range i, 1 / (1 - ε ℓ) :=
  Finset.sum_congr rfl fun _ hℓ ↦ by
    rw [hetExtEps_def, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hℓ; omega)]

/-- Beyond hop `k`, `hetMeanTime` grows linearly with slope `1 / hetVMin ε`. -/
theorem hetMeanTime_of_ge (ε : ℕ → ℝ) {k i : ℕ} (hi : k ≤ i) :
    hetMeanTime ε k i = hetMeanTime ε k k + ((i - k : ℕ) : ℝ) / hetVMin ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← add_assoc, hetMeanTime_succ, ih (Nat.le_add_right k m), hetExtEps_def,
        ite_eq_right_iff.mpr (by omega), Nat.cast_succ]; ring

private theorem hetMeanTime_sub_bounds_of_le {ε : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ) (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) / hetVMax ε ≤ hetMeanTime ε k b - hetMeanTime ε k a ∧
      hetMeanTime ε k b - hetMeanTime ε k a ≤ ((b - a : ℕ) : ℝ) / hetVMin ε := by
  have hvmin : 0 < hetVMin ε := hetVMin_pos hε
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
      obtain ⟨ih_lo, ih_hi⟩ := ih (Nat.le_add_right a m)
      obtain ⟨hlo, hhi⟩ := hetVMin_le_one_sub_hetExtEps hε k (a + m)
      rw [← add_assoc, hetMeanTime_succ, Nat.cast_succ, add_div, add_div]
      exact ⟨by linarith [one_div_le_one_div_of_le (lt_of_lt_of_le hvmin hlo) hhi],
        by linarith [one_div_le_one_div_of_le hvmin hlo]⟩

private theorem hetMeanTime_abs_sub_le {ε : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ) (k a b : ℕ) :
    |(b : ℝ) - (a : ℝ)| / hetVMax ε ≤ |hetMeanTime ε k b - hetMeanTime ε k a| := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [abs_sub_comm] using this b a (le_of_not_ge hab)
  have hvmax : 0 < hetVMax ε := lt_of_lt_of_le (hetVMin_pos hε) (hetVMin_le_hetVMax hε)
  have hlo := (hetMeanTime_sub_bounds_of_le hε k hab).1
  rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)),
    abs_of_nonneg ((div_nonneg (Nat.cast_nonneg _) hvmax.le).trans hlo), ← Nat.cast_sub hab]

private theorem hetMeanTime_mono {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) (k : ℕ) :
    Monotone (hetMeanTime ε k) := fun a b hab ↦
  have hvmax : 0 < hetVMax ε := lt_of_lt_of_le (hetVMin_pos hε) (hetVMin_le_hetVMax hε)
  by linarith [(hetMeanTime_sub_bounds_of_le hε k hab).1,
    div_nonneg (Nat.cast_nonneg (α := ℝ) (b - a)) hvmax.le]

private theorem le_hetMeanTime_self {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ)
    (k i : ℕ) : (i : ℝ) ≤ hetMeanTime ε k i := by
  have hvmax : 0 < hetVMax ε := lt_of_lt_of_le (hetVMin_pos hε) (hetVMin_le_hetVMax hε)
  have hlo := (hetMeanTime_sub_bounds_of_le hε k (Nat.zero_le i)).1
  rw [Nat.sub_zero, hetMeanTime_zero, sub_zero] at hlo
  exact ((le_div_iff₀ hvmax).mpr
    (by nlinarith [hetVMax_le_one hε, Nat.cast_nonneg (α := ℝ) i])).trans hlo

/-! ### Heterogeneous Decoding Schedule and Flow Location -/

/-- Heterogeneous bit-separation decoding time `τ_j = ⌈T(k) + (1 / 4) * L⌉₊ + j * L`. -/
noncomputable def hetTau (ε : ℕ → ℝ) (L k j : ℕ) : ℕ :=
  Nat.ceil (hetMeanTime ε k k + (1 / 4 : ℝ) * (L : ℝ)) + j * L

/-- Unfolding equation for `hetTau`. -/
theorem hetTau_def (ε : ℕ → ℝ) (L k j : ℕ) :
    hetTau ε L k j = Nat.ceil (hetMeanTime ε k k + (1 / 4 : ℝ) * (L : ℝ)) + j * L := by rfl

/-- Exact invariance of `hetTau ε L k j - j * L` with respect to bit index `j`. -/
theorem hetTau_sub_mul (ε : ℕ → ℝ) (L k j : ℕ) :
    hetTau ε L k j - j * L = Nat.ceil (hetMeanTime ε k k + (1 / 4 : ℝ) * (L : ℝ)) := by
  rw [hetTau_def, Nat.add_sub_cancel]

/-- Lower bound `j * L ≤ hetTau ε L k j`. -/
theorem mul_le_hetTau (ε : ℕ → ℝ) (L k j : ℕ) : j * L ≤ hetTau ε L k j := by
  rw [hetTau_def]; exact Nat.le_add_left _ _

/-- Strict lower bound `j * L < hetTau ε L k j` when `0 < L` and `AssumptionErasureProb` holds. -/
theorem mul_lt_hetTau {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ)
    {L : ℕ} (hL : 0 < L) (k j : ℕ) : j * L < hetTau ε L k j := by
  rw [hetTau_def]
  have hT0 : 0 ≤ hetMeanTime ε k k := (Nat.cast_nonneg k).trans (le_hetMeanTime_self hε k k)
  have hc_pos : 0 < Nat.ceil (hetMeanTime ε k k + (1 / 4 : ℝ) * (L : ℝ)) :=
    Nat.ceil_pos.mpr (by positivity)
  omega

/-- Monotonicity of `hetTau ε L k` in the bit index `j`. -/
theorem hetTau_mono (ε : ℕ → ℝ) (L k : ℕ) : Monotone (hetTau ε L k) := fun _ _ hj ↦ by
  rw [hetTau_def, hetTau_def]; exact Nat.add_le_add_left (Nat.mul_le_mul_right L hj) _

/-- Deterministic flow location `κ_{j, n} = sup {i ∈ ℕ | T(i) ≤ n - j * L}`. -/
noncomputable def hetKappa (ε : ℕ → ℝ) (L k j n : ℕ) : ℕ :=
  sSup {i : ℕ | hetMeanTime ε k i ≤ (n : ℝ) - ((j * L : ℕ) : ℝ)}

/-- Unfolding equation for `hetKappa`. -/
theorem hetKappa_def (ε : ℕ → ℝ) (L k j n : ℕ) :
    hetKappa ε L k j n = sSup {i : ℕ | hetMeanTime ε k i ≤ (n : ℝ) - ((j * L : ℕ) : ℝ)} := by rfl

private theorem hetKappa_set_bddAbove {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ)
    (L k j n : ℕ) : BddAbove {i : ℕ | hetMeanTime ε k i ≤ (n : ℝ) - ((j * L : ℕ) : ℝ)} :=
  ⟨n, fun i hi ↦ by
    exact_mod_cast
      ((le_hetMeanTime_self hε k i).trans hi).trans (sub_le_self _ (Nat.cast_nonneg _))⟩

/-- Upper and lower traversal-time sandwich for `hetKappa`:
`T(κ_{j, n}) ≤ n - j * L < T(κ_{j, n} + 1)`. -/
theorem hetMeanTime_hetKappa_bounds {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ)
    (L k : ℕ) {j n : ℕ} (hjl : j * L ≤ n) :
    hetMeanTime ε k (hetKappa ε L k j n) ≤ (n : ℝ) - ((j * L : ℕ) : ℝ) ∧
      (n : ℝ) - ((j * L : ℕ) : ℝ) < hetMeanTime ε k (hetKappa ε L k j n + 1) := by
  let S := {i : ℕ | hetMeanTime ε k i ≤ (n : ℝ) - ((j * L : ℕ) : ℝ)}
  have h0 : 0 ∈ S := by
    change hetMeanTime ε k 0 ≤ _; rw [hetMeanTime_zero]; exact sub_nonneg.mpr (Nat.cast_le.mpr hjl)
  have hbdd : BddAbove S := hetKappa_set_bddAbove hε L k j n
  have hmem : hetKappa ε L k j n ∈ S := by
    rw [hetKappa_def]; change sSup S ∈ S; by_contra hnot
    have hne0 : sSup S ≠ 0 := fun hz ↦ hnot (hz ▸ h0)
    have hle_pred : sSup S ≤ sSup S - 1 := csSup_le ⟨0, h0⟩ fun i hi ↦ by
      have := le_csSup hbdd hi; have : i ≠ sSup S := fun e ↦ hnot (e ▸ hi); omega
    omega
  exact ⟨hmem, lt_of_not_ge fun hsucc ↦ by
    have hle := le_csSup hbdd hsucc; rw [← hetKappa_def] at hle; omega⟩

/-- Threshold characterization `i ≤ hetKappa ε L k j n ↔ T(i) ≤ n - j * L` for `j * L ≤ n`. -/
theorem le_hetKappa_iff {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ)
    (L k : ℕ) {j n : ℕ} (hjl : j * L ≤ n) (i : ℕ) :
    i ≤ hetKappa ε L k j n ↔ hetMeanTime ε k i ≤ (n : ℝ) - ((j * L : ℕ) : ℝ) :=
  ⟨fun hi ↦ (hetMeanTime_mono hε k hi).trans (hetMeanTime_hetKappa_bounds hε L k hjl).1,
   fun hi ↦ by rw [hetKappa_def]; exact le_csSup (hetKappa_set_bddAbove hε L k j n) hi⟩

/-- Separation of consecutive flow locations `κ_{j, n}` and `κ_{j - 1, n}` for sufficiently large
`k` (uniformly over `m`, `j ≥ 1`, and `n > j * sepLen c δ_sep k`). -/
theorem hetKappa_sep_gt {ε : ℕ → ℝ} {ζ c δ_sep : ℝ} (hε : AssumptionErasureProb ε ζ)
    (hc : 0 < c) (hδ : 0 < δ_sep) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ 1, ∀ n > j * sepLen c δ_sep k,
      (1 / 2 : ℝ) * hetVMin ε * (sepLen c δ_sep k : ℝ) <
        |(hetKappa ε (sepLen c δ_sep k) k j n : ℝ) -
          (hetKappa ε (sepLen c δ_sep k) k (j - 1) n : ℝ)| := by
  have hvmin : 0 < hetVMin ε := hetVMin_pos hε
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_sepLen_atTop hc (by linarith : -(1 / 2 : ℝ) < δ_sep)).eventually_gt_atTop
      (2 / hetVMin ε))
  refine ⟨K₀, fun k hk j hj n hn ↦ ?_⟩; let L := sepLen c δ_sep k
  have hL_gt : 2 / hetVMin ε < (L : ℝ) := hK₀ k hk
  have hjl0 : (j - 1) * L ≤ n := (Nat.mul_le_mul_right L (Nat.sub_le j 1)).trans hn.le
  set κ₁ := hetKappa ε L k j n; set κ₀ := hetKappa ε L k (j - 1) n
  have hκ_le : κ₁ ≤ κ₀ := (le_hetKappa_iff hε L k hjl0 _).mpr <| by
    have : (((j - 1) * L : ℕ) : ℝ) ≤ ((j * L : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right L (Nat.sub_le j 1))
    linarith [(hetMeanTime_hetKappa_bounds hε L k hn.le).1]
  have hb1 := (hetMeanTime_hetKappa_bounds hε L k hn.le).1
  have hb0 := (hetMeanTime_hetKappa_bounds hε L k hjl0).2
  have hstep0 : hetMeanTime ε k (κ₀ + 1) ≤ hetMeanTime ε k κ₀ + 1 / hetVMin ε := by
    rw [hetMeanTime_succ]
    linarith [one_div_le_one_div_of_le hvmin (hetVMin_le_one_sub_hetExtEps hε k κ₀).1]
  have hdiff_L : ((j * L : ℕ) : ℝ) - (((j - 1) * L : ℕ) : ℝ) = (L : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one]; ring
  have hmul_gt := mul_lt_mul_of_pos_left (lt_of_lt_of_le
    (by linarith : (L : ℝ) - 1 / hetVMin ε < hetMeanTime ε k κ₀ - hetMeanTime ε k κ₁)
    (hetMeanTime_sub_bounds_of_le hε k hκ_le).2) hvmin
  rw [mul_sub, mul_one_div_cancel hvmin.ne', mul_div_cancel₀ _ hvmin.ne', Nat.cast_sub hκ_le]
    at hmul_gt
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hκ_le))]
  rw [div_lt_iff₀ hvmin] at hL_gt; linarith

/-! ### Heterogeneous Escape Event and Time-Warped Martingale Concentration -/

/-- Heterogeneous wave-front escape event `\mcal{E}_j`: existence of `n` in `(j * L, τ_j]` where
`|I_{j, n} - κ_{j, n}| ≥ (1 / 4) * hetVMin ε * L`. -/
def hetEscapeEvent (ε : ℕ → ℝ) (k t L j : ℕ) : Set (CoupledLinkSpace k t) :=
  {ω | ∃ n, j * L < n ∧ n ≤ hetTau ε L k j ∧
    (1 / 4 : ℝ) * hetVMin ε * (L : ℝ) ≤
      |(coupledWaveFront k t L ω j n : ℝ) - (hetKappa ε L k j n : ℝ)|}

/-- Unfolding equation for `hetEscapeEvent`. -/
theorem hetEscapeEvent_def (ε : ℕ → ℝ) (k t L j : ℕ) :
    hetEscapeEvent ε k t L j =
      {ω | ∃ n, j * L < n ∧ n ≤ hetTau ε L k j ∧
        (1 / 4 : ℝ) * hetVMin ε * (L : ℝ) ≤
          |(coupledWaveFront k t L ω j n : ℝ) - (hetKappa ε L k j n : ℝ)|} := by rfl

@[simp]
theorem mem_hetEscapeEvent_iff {ε : ℕ → ℝ} {k t L j : ℕ} {ω : CoupledLinkSpace k t} :
    ω ∈ hetEscapeEvent ε k t L j ↔
      ∃ n, j * L < n ∧ n ≤ hetTau ε L k j ∧
        (1 / 4 : ℝ) * hetVMin ε * (L : ℝ) ≤
          |(coupledWaveFront k t L ω j n : ℝ) - (hetKappa ε L k j n : ℝ)| := by rfl

/-- Deterministic sufficiency of non-escape in the heterogeneous regime: for all sufficiently
large `k` (uniformly in `m` and `t`), if no bit `j < m` escapes up to `hetTau`, then
`repairedEventA` holds for all `j < m`. -/
theorem exists_iInter_compl_hetEscapeEvent_subset_repairedEventA {ε : ℕ → ℝ} {ζ c δ_sep : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hc : 0 < c) (hδ : 0 < δ_sep) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ (m t : ℕ), 0 < k →
      (⋂ j : Fin m, (hetEscapeEvent ε k t (sepLen c δ_sep k) j.1)ᶜ) ⊆
        ⋂ j : Fin m, repairedEventA m k t (sepLen c δ_sep k)
          (fun r ↦ hetTau ε (sepLen c δ_sep k) k r.1) j := by
  have hvmin : 0 < hetVMin ε := hetVMin_pos hε
  obtain ⟨K₁, hK₁⟩ := hetKappa_sep_gt hε hc hδ
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_sepLen_atTop hc (by linarith : -(1 / 2 : ℝ) < δ_sep)).eventually_ge_atTop 2)
  refine ⟨max K₁ K₂, fun k hk m t hk_pos ω hω ↦ ?_⟩; let L := sepLen c δ_sep k
  have hkK₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := hK₂ k ((le_max_right K₁ K₂).trans hk)
  rw [Set.mem_iInter] at hω ⊢
  have hnoesc : ∀ (r : Fin m) (n : ℕ), r.1 * L < n → n ≤ hetTau ε L k r.1 →
      |(coupledWaveFront k t L ω r.1 n : ℝ) - (hetKappa ε L k r.1 n : ℝ)| <
        (1 / 4 : ℝ) * hetVMin ε * (L : ℝ) := fun r n hlo hhi ↦ by
    have hnot := hω r; rw [Set.mem_compl_iff, mem_hetEscapeEvent_iff] at hnot
    push Not at hnot; exact hnot n hlo hhi
  intro j; rw [mem_repairedEventA_iff]; set τj := hetTau ε L k j.1
  have hTk0 : 0 ≤ hetMeanTime ε k k := (Nat.cast_nonneg k).trans (le_hetMeanTime_self hε k k)
  refine ⟨fun hnext ↦ ?_, ?_⟩
  · let j' : Fin m := ⟨j.1 + 1, hnext⟩
    have hτ_mono : τj ≤ hetTau ε L k j'.1 := hetTau_mono ε L k (Nat.le_succ j.1)
    refine ⟨fun n hn_lo hn_hi ↦ ?_, ?_⟩
    · have hj_lo : j.1 * L < n := lt_of_le_of_lt (Nat.mul_le_mul_right L (Nat.le_succ j.1)) hn_lo
      have hsep := hK₁ k hkK₁ (j.1 + 1) (Nat.le_add_left 1 j.1) n hn_lo
      rw [Nat.add_sub_cancel] at hsep
      have hκ_le : hetKappa ε L k (j.1 + 1) n ≤ hetKappa ε L k j.1 n :=
        (le_hetKappa_iff hε L k hj_lo.le _).mpr <| by
          have : ((j.1 * L : ℕ) : ℝ) ≤ (((j.1 + 1) * L : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.mul_le_mul_right L (Nat.le_succ j.1))
          linarith [(hetMeanTime_hetKappa_bounds hε L k hn_lo.le).1]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hκ_le))] at hsep
      exact_mod_cast (by linarith [(abs_lt.mp (hnoesc j n hj_lo hn_hi.le)).1,
        (abs_lt.mp (hnoesc j' n hn_lo (hn_hi.le.trans hτ_mono))).2] :
        (coupledWaveFront k t L ω (j.1 + 1) n : ℝ) < (coupledWaveFront k t L ω j.1 n : ℝ))
    · by_cases hle_jl : τj ≤ (j.1 + 1) * L
      · rw [coupledWaveFront_eq_zero_of_le k t L ω (j.1 + 1) τj hle_jl]; exact hk_pos
      · have hgt_jl : (j.1 + 1) * L < τj := Nat.lt_of_not_ge hle_jl
        have hbd_j' := (abs_lt.mp (hnoesc j' τj hgt_jl hτ_mono)).2
        set κ' := hetKappa ε L k (j.1 + 1) τj
        have hτ_ub : (τj : ℝ) - (((j.1 + 1) * L : ℕ) : ℝ) <
            hetMeanTime ε k k - (3 / 4 : ℝ) * (L : ℝ) + 1 := by
          have := Nat.ceil_lt_add_one (by positivity : 0 ≤ hetMeanTime ε k k + 1 / 4 * (L : ℝ))
          rw [show (τj : ℝ) = (Nat.ceil (hetMeanTime ε k k + 1 / 4 * (L : ℝ)) : ℝ) +
              (j.1 : ℝ) * (L : ℝ) by dsimp [τj]; rw [hetTau_def]; push_cast; ring,
            show (((j.1 + 1) * L : ℕ) : ℝ) = ((j.1 : ℝ) + 1) * (L : ℝ) by push_cast; ring]
          linarith
        have hκ'_le_k : κ' ≤ k := by
          by_contra hgt_k; push Not at hgt_k
          linarith [(le_hetKappa_iff hε L k hgt_jl.le k).mp hgt_k.le]
        have hmul_gt := mul_lt_mul_of_pos_left
          (by linarith [(hetMeanTime_hetKappa_bounds hε L k hgt_jl.le).1,
            (hetMeanTime_sub_bounds_of_le hε k hκ'_le_k).2] :
            (3 / 4 : ℝ) * (L : ℝ) - 1 < ((k - κ' : ℕ) : ℝ) / hetVMin ε) hvmin
        rw [mul_div_cancel₀ _ hvmin.ne', Nat.cast_sub hκ'_le_k] at hmul_gt
        exact_mod_cast (by nlinarith : (coupledWaveFront k t L ω (j.1 + 1) τj : ℝ) < (k : ℝ))
  · have hjl_lt := mul_lt_hetTau hε (sepLen_pos hc δ_sep hk_pos) k j.1
    have hbd_j := (abs_lt.mp (hnoesc j τj hjl_lt le_rfl)).1
    set κ := hetKappa ε L k j.1 τj
    have hτ_lb : hetMeanTime ε k k + (1 / 4 : ℝ) * (L : ℝ) ≤ (τj : ℝ) - ((j.1 * L : ℕ) : ℝ) := by
      rw [show (τj : ℝ) - ((j.1 * L : ℕ) : ℝ) =
        (Nat.ceil (hetMeanTime ε k k + (1 / 4 : ℝ) * (L : ℝ)) : ℝ) by
        dsimp [τj]; rw [hetTau_def]; push_cast; ring]
      exact Nat.le_ceil _
    have hk_le_κ : k ≤ κ := (le_hetKappa_iff hε L k hjl_lt.le _).mpr
      (by linarith [(by positivity : 0 ≤ (1 / 4 : ℝ) * (L : ℝ))])
    have hT_ge := hetMeanTime_of_ge ε (Nat.le_succ_of_le hk_le_κ)
    rw [Nat.succ_sub hk_le_κ, Nat.cast_succ, Nat.cast_sub hk_le_κ] at hT_ge
    have hmul_lt := mul_lt_mul_of_pos_left (by
      linarith [(hetMeanTime_hetKappa_bounds hε L k hjl_lt.le).2] :
      (1 / 4 : ℝ) * (L : ℝ) < ((κ : ℝ) - (k : ℝ) + 1) / hetVMin ε) hvmin
    rw [mul_div_cancel₀ _ hvmin.ne'] at hmul_lt
    by_contra hlt_nat; push Not at hlt_nat
    have : (coupledWaveFront k t L ω j.1 τj : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt_nat
    linarith

private theorem hetEscapeEvent_prob_le_with_const {ε : ℕ → ℝ} {ζ α : ℝ}
    (hε : AssumptionErasureProb ε ζ) {k t L j : ℕ}
    (hα0 : 0 < α) (hL_α : 1 / hetVMin ε ≤ (1 / 4 - α) * (hetVMin ε / hetVMax ε) * (L : ℝ))
    (hL_pos : 0 < L) (hτ : hetTau ε L k j ≤ t) :
    (coupledLinkMeasure k t ε (hetVMin ε)).real (hetEscapeEvent ε k t L j) ≤
      2 * Real.exp (-(((α * (hetVMin ε / hetVMax ε)) * (L : ℝ)) ^ 2) /
        (2 * ((hetTau ε L k j - j * L : ℕ) : ℝ) * max (1 / hetVMin ε - 1) 1 ^ 2)) := by
  have hvmin : 0 < hetVMin ε := hetVMin_pos hε
  have hvmax : 0 < hetVMax ε := lt_of_lt_of_le hvmin (hetVMin_le_hetVMax hε)
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  let N := hetTau ε L k j - j * L; let M := max (1 / hetVMin ε - 1) 1
  have haz := waveFrontMartingale_max_abs_ge_le k t L j N ε (hetVMin ε) (hetMeanTime ε k)
    (d := 1) (M := M) (V := (N : ℝ) * M ^ 2) (r := (α * (hetVMin ε / hetVMax ε)) * (L : ℝ))
    (fun i _ ↦ ⟨(hε.pos_and_lt_one i).1.le, (hε.pos_and_lt_one i).2.le⟩)
    ⟨hvmin.le, hetVMin_le_one hε⟩ (hetMeanTime_zero ε k)
    (fun i ↦ by
      rw [hetMeanTime_succ, add_sub_cancel_left, ← one_sub_hetExtEps_eq_waveFrontStepProb]
      exact mul_one_div_cancel (lt_of_lt_of_le hvmin (hetVMin_le_one_sub_hetExtEps hε k i).1).ne')
    (fun i ↦ ⟨by
      rw [hetMeanTime_succ, add_sub_cancel_left]
      obtain ⟨hlo, hhi⟩ := hetVMin_le_one_sub_hetExtEps hε k i
      have hge1 := one_le_one_div (lt_of_lt_of_le hvmin hlo) (hhi.trans (hetVMax_le_one hε))
      rw [abs_of_nonneg (by linarith)]
      exact (sub_le_sub_right (one_div_le_one_div_of_le hvmin hlo) 1).trans (le_max_left _ _),
      by rw [abs_neg, abs_one]; exact le_max_right _ _⟩)
    (by have := mul_le_hetTau ε L k j; omega) le_rfl (by positivity)
  rw [show 2 * ((N : ℝ) * M ^ 2) = 2 * (N : ℝ) * M ^ 2 by ring] at haz
  refine (measureReal_mono ?_).trans haz
  rintro ω ⟨n, hn_lo, hn_hi, hge⟩
  refine ⟨n - j * L, Nat.sub_le_sub_right hn_hi (j * L), ?_⟩
  rw [Nat.add_sub_of_le hn_lo.le, mul_one, Nat.cast_sub hn_lo.le]
  set I := coupledWaveFront k t L ω j n; set κ := hetKappa ε L k j n
  have hlip := hetMeanTime_abs_sub_le hε k κ I
  have hdiv_ge := div_le_div_of_nonneg_right hge hvmax.le
  rw [show (1 / 4 : ℝ) * hetVMin ε * (L : ℝ) / hetVMax ε =
    (1 / 4 : ℝ) * (hetVMin ε / hetVMax ε) * (L : ℝ) by ring] at hdiv_ge
  obtain ⟨hb_lo, hb_hi⟩ := hetMeanTime_hetKappa_bounds hε L k hn_lo.le
  have hstep_κ : hetMeanTime ε k (κ + 1) ≤ hetMeanTime ε k κ + 1 / hetVMin ε := by
    rw [hetMeanTime_succ]
    linarith [one_div_le_one_div_of_le hvmin (hetVMin_le_one_sub_hetExtEps hε k κ).1]
  have hκ_close : |((n : ℝ) - ((j * L : ℕ) : ℝ)) - hetMeanTime ε k κ| ≤ 1 / hetVMin ε := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith [abs_sub_le (hetMeanTime ε k I) ((n : ℝ) - ((j * L : ℕ) : ℝ)) (hetMeanTime ε k κ)]

/-- Maximal Azuma–Hoeffding upper bound on the heterogeneous wave-front escape probability for all
sufficiently large `k` (uniformly in `m`, `t`, and `j`). -/
theorem hetEscapeEvent_prob_le {ε : ℕ → ℝ} {ζ c δ_sep : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hc : 0 < c) (hδ : 0 < δ_sep) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ (t j : ℕ), 0 < k →
      hetTau ε (sepLen c δ_sep k) k j ≤ t →
      (coupledLinkMeasure k t ε (hetVMin ε)).real
        (hetEscapeEvent ε k t (sepLen c δ_sep k) j) ≤
        2 * Real.exp (-(((hetVMin ε / (5 * hetVMax ε)) * (sepLen c δ_sep k : ℝ)) ^ 2) /
          (2 * ((hetTau ε (sepLen c δ_sep k) k j - j * sepLen c δ_sep k : ℕ) : ℝ) *
            max (1 / hetVMin ε - 1) 1 ^ 2)) := by
  have hvmin : 0 < hetVMin ε := hetVMin_pos hε
  have hvmax : 0 < hetVMax ε := lt_of_lt_of_le hvmin (hetVMin_le_hetVMax hε)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_sepLen_atTop hc (by linarith : -(1 / 2 : ℝ) < δ_sep)).eventually_ge_atTop
      ((20 * hetVMax ε) / (hetVMin ε ^ 2)))
  refine ⟨K₀, fun k hk t j hk_pos hτ ↦ ?_⟩
  have hL_cond : 1 / hetVMin ε ≤
      (1 / 4 - (1 / 5 : ℝ)) * (hetVMin ε / hetVMax ε) * (sepLen c δ_sep k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (hK₀ k hk)
      (by positivity : 0 ≤ (1 / 20 : ℝ) * (hetVMin ε / hetVMax ε))
    have hlhs : (1 / 20 : ℝ) * (hetVMin ε / hetVMax ε) * ((20 * hetVMax ε) / (hetVMin ε ^ 2)) =
        1 / hetVMin ε := by field_simp [hvmin.ne', hvmax.ne']
    nlinarith
  have h := hetEscapeEvent_prob_le_with_const hε (α := 1 / 5) (by norm_num) hL_cond
    (sepLen_pos hc δ_sep hk_pos) hτ
  rwa [show (1 / 5 : ℝ) * (hetVMin ε / hetVMax ε) = hetVMin ε / (5 * hetVMax ε) by ring] at h

/-! ### Repaired Heterogeneous Non-Collision Bound and Velocity Achievability -/

/-- Repaired heterogeneous non-collision probability lower bound (retaining
`max(1 / hetVMin ε - 1, 1)^2` on the full denominator, uniformly in `m` and `t` for `k ≥ K₀`). -/
theorem repaired_prop_colli_het {ε : ℕ → ℝ} {ζ c δ_sep : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hc : 0 < c) (hδ : 0 < δ_sep) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ (m t : ℕ), 0 < k →
      (∀ j : Fin m, hetTau ε (sepLen c δ_sep k) k j.1 ≤ t) →
      1 - 2 * (m : ℝ) * Real.exp
          (-(((c ^ 2 / 50) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) * (k : ℝ) ^ (2 * δ_sep)) /
            (max (1 / hetVMin ε - 1) 1 ^ 2 *
              (1 + (c / 4) * hetVMin ε * (k : ℝ) ^ (δ_sep - 1 / 2)))) ≤
        (coupledLinkMeasure k t ε (hetVMin ε)).real
          (⋂ j : Fin m, repairedEventA m k t (sepLen c δ_sep k)
            (fun r ↦ hetTau ε (sepLen c δ_sep k) k r.1) j) := by
  have hvmin : 0 < hetVMin ε := hetVMin_pos hε
  have hvmax : 0 < hetVMax ε := lt_of_lt_of_le hvmin (hetVMin_le_hetVMax hε)
  obtain ⟨K₁, hK₁⟩ := exists_iInter_compl_hetEscapeEvent_subset_repairedEventA hε hc hδ
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_sepLen_atTop hc (by linarith : -(1 / 2 : ℝ) < δ_sep)).eventually_ge_atTop
      ((40 * hetVMax ε) / (hetVMin ε ^ 2)))
  refine ⟨max (max K₁ K₂) 4, fun k hk m t hk_pos hτ ↦ ?_⟩
  have hkK₁ : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkK₂ : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  let L := sepLen c δ_sep k; let P := coupledLinkMeasure k t ε (hetVMin ε)
  let M := max (1 / hetVMin ε - 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hub := measureReal_mono (μ := P) (hK₁ k hkK₁ m t hk_pos)
  have hunion := measureReal_iInter_compl_ge_one_sub_sum P
    (fun j : Fin m ↦ hetEscapeEvent ε k t L j.1)
  have hL_cond : 1 / hetVMin ε ≤ (1 / 4 - (9 / 40 : ℝ)) * (hetVMin ε / hetVMax ε) * (L : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (hK₂ k hkK₂)
      (by positivity : 0 ≤ (1 / 40 : ℝ) * (hetVMin ε / hetVMax ε))
    have hlhs : (1 / 40 : ℝ) * (hetVMin ε / hetVMax ε) * ((40 * hetVMax ε) / (hetVMin ε ^ 2)) =
        1 / hetVMin ε := by field_simp [hvmin.ne', hvmax.ne']
    nlinarith
  set u₀ := c * (k : ℝ) ^ ((1 / 2 : ℝ) + δ_sep)
  let target := (((c ^ 2 / 50) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) * (k : ℝ) ^ (2 * δ_sep)) /
    (M ^ 2 * (1 + (c / 4) * hetVMin ε * (k : ℝ) ^ (δ_sep - 1 / 2)))
  have hterm : ∀ j : Fin m,
      P.real (hetEscapeEvent ε k t L j.1) ≤ 2 * Real.exp (-target) := fun j ↦ by
    refine (hetEscapeEvent_prob_le_with_const hε (α := 9 / 40) (by norm_num) hL_cond
      (sepLen_pos hc δ_sep hk_pos) (hτ j)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [neg_div]; refine neg_le_neg ?_; let N := hetTau ε L k j.1 - j.1 * L
    have hN_ub : (N : ℝ) ≤ (81 / 64 : ℝ) * ((k : ℝ) / hetVMin ε + (1 / 4 : ℝ) * (L : ℝ)) := by
      have hT_ub : hetMeanTime ε k k ≤ (k : ℝ) / hetVMin ε := by
        simpa using (hetMeanTime_sub_bounds_of_le hε k (Nat.zero_le k)).2
      have hTk0 : 0 ≤ hetMeanTime ε k k := (Nat.cast_nonneg k).trans (le_hetMeanTime_self hε k k)
      have hceil : (N : ℝ) ≤ hetMeanTime ε k k + (1 / 4 : ℝ) * (L : ℝ) + 1 := by
        dsimp [N]; rw [hetTau_sub_mul]
        exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ hetMeanTime ε k k + 1 / 4 * (L : ℝ))).le
      have : (4 : ℝ) ≤ (k : ℝ) / hetVMin ε := by
        rw [le_div_iff₀ hvmin]; have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        nlinarith [hetVMin_le_one hε]
      linarith [Nat.cast_nonneg (α := ℝ) L]
    have hden_L_pos : 0 < (k : ℝ) / hetVMin ε + (1 / 4 : ℝ) * (L : ℝ) := by positivity
    have hL_pos := sepLen_pos hc δ_sep hk_pos
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have hTk0 : 0 ≤ hetMeanTime ε k k := (Nat.cast_nonneg k).trans (le_hetMeanTime_self hε k k)
      dsimp [N]; rw [hetTau_sub_mul]; exact_mod_cast Nat.ceil_pos.mpr (by positivity)
    have hdivN := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ ((9 / 40 : ℝ) * (hetVMin ε / hetVMax ε) * (L : ℝ)) ^ 2)
      (by positivity : 0 < 2 * (N : ℝ) * M ^ 2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_ub zero_le_two) (sq_nonneg M))
    rw [show (((9 / 40 : ℝ) * (hetVMin ε / hetVMax ε) * (L : ℝ)) ^ 2) /
        (2 * ((81 / 64 : ℝ) * ((k : ℝ) / hetVMin ε + (1 / 4 : ℝ) * (L : ℝ))) * M ^ 2) =
        (((hetVMin ε / hetVMax ε) ^ 2 / 50) *
          ((L : ℝ) ^ 2 / ((k : ℝ) / hetVMin ε + (1 / 4 : ℝ) * (L : ℝ)))) / M ^ 2 by
      field_simp [hden_L_pos.ne', hM_pos.ne']; ring] at hdivN
    have hstep2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_div_linear_mono
      (A := (k : ℝ) / hetVMin ε) (B := 1 / 4) (div_pos hk_rpos hvmin) (by positivity)
      (mul_pos hc (Real.rpow_pos_of_pos hk_rpos _)).le (le_sepLen c δ_sep k))
      (by positivity : 0 ≤ (hetVMin ε / hetVMax ε) ^ 2 / 50)) (sq_nonneg M)
    have hd_pos : 0 < 1 + (c / 4) * hetVMin ε * (k : ℝ) ^ (δ_sep - 1 / 2) := by
      have := Real.rpow_pos_of_pos hk_rpos (δ_sep - 1 / 2); positivity
    rw [show (((hetVMin ε / hetVMax ε) ^ 2 / 50) *
        (u₀ ^ 2 / ((k : ℝ) / hetVMin ε + (1 / 4 : ℝ) * u₀))) / M ^ 2 = target by
      dsimp [target, u₀]
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_rpos.le,
        show ((1 / 2 : ℝ) + δ_sep) * ((2 : ℕ) : ℝ) = 1 + 2 * δ_sep by push_cast; ring,
        Real.rpow_add hk_rpos, Real.rpow_one,
        show (1 / 2 : ℝ) + δ_sep = (δ_sep - 1 / 2) + 1 by ring,
        Real.rpow_add_one hk_rpos.ne', mul_comm ((k : ℝ) ^ (δ_sep - 1 / 2)) (k : ℝ)]
      field_simp [hvmin.ne', hvmax.ne', hk_rpos.ne', hd_pos.ne', hM_pos.ne']] at hstep2
    exact hstep2.trans hdivN
  have hsum_le : ∑ j : Fin m, P.real (hetEscapeEvent ε k t L j.1) ≤
      2 * (m : ℝ) * Real.exp (-target) :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  rw [show -(((c ^ 2 / 50) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) * (k : ℝ) ^ (2 * δ_sep)) /
      (M ^ 2 * (1 + (c / 4) * hetVMin ε * (k : ℝ) ^ (δ_sep - 1 / 2))) = -target from neg_div _ _]
  linarith

/-- Block decoding error probability bound for `bitSepPolicy` over a heterogeneous tandem under
`AssumptionErasureProb` (uniformly in `m` and `t` for `k ≥ K₀`). -/
theorem localErrorProb_bitSep_het_le {ε : ℕ → ℝ} {ζ c δ_sep : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hc : 0 < c) (hδ : 0 < δ_sep) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ (m t : ℕ) (hk : 0 < k),
      (∀ j : Fin m, hetTau ε (sepLen c δ_sep k) k j.1 ≤ t) →
      localErrorProb m k t hk ε
          (bitSepPolicy m k t (sepLen c δ_sep k)
            (fun j ↦ hetTau ε (sepLen c δ_sep k) k j.1)) ≤
        2 * (m : ℝ) * Real.exp
          (-(((c ^ 2 / 50) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) * (k : ℝ) ^ (2 * δ_sep)) /
            (max (1 / hetVMin ε - 1) 1 ^ 2 *
              (1 + (c / 4) * hetVMin ε * (k : ℝ) ^ (δ_sep - 1 / 2)))) := by
  obtain ⟨K₀, hK₀⟩ := repaired_prop_colli_het hε hc hδ
  refine ⟨K₀, fun k hk m t hk_pos hτ ↦ ?_⟩
  linarith [hK₀ k hk m t hk_pos hτ, localErrorProb_bitSepPolicy_le_compl_repairedEventA hk_pos
    (sepLen_pos hc δ_sep hk_pos) (fun j ↦ hetTau ε (sepLen c δ_sep k) k j.1) hτ ε (hetVMin ε)]

/-- Heterogeneous local information-velocity achievability `1 / ζ ≤ infoVelocity false m ε ξ`
across `0 ≤ ρ < 1 / 2` under `IsPolyMsgScaling m ρ`, `AssumptionErasureProb ε ζ`, and
`(1 / k^{1 - 2ρ}) log(1 / ξ_k) → 0`. -/
theorem le_infoVelocity_local_het_poly {m : ℕ → ℕ} {ρ ζ : ℝ} {ε ξ : ℕ → ℝ}
    (hm : IsPolyMsgScaling m ρ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ < 1 / 2)
    (hε : AssumptionErasureProb ε ζ)
    (hξ0 : ∀ᶠ k : ℕ in atTop, 0 < ξ k) (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k))
      atTop (𝓝 0)) :
    1 / ζ ≤ infoVelocity false m ε ξ := by
  have hv_pos : 0 < 1 / ζ := one_div_pos.mpr hε.pos
  have hvmin : 0 < hetVMin ε := hetVMin_pos hε
  have hvmax : 0 < hetVMax ε := lt_of_lt_of_le hvmin (hetVMin_le_hetVMax hε)
  have hξ_half : ∀ᶠ k : ℕ in atTop, ξ k ≤ 1 / 2 :=
    (hξ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  obtain ⟨h1m, _, c₂, _, hc₂, hm_bd⟩ := isPolyMsgScaling_iff m ρ |>.mp hm
  refine le_infoVelocity_of_eventually_minDelay_le false
    (Filter.Eventually.of_forall h1m) (fun i ↦ (hε.pos_and_lt_one i).2) hξ0 hξ_half ?_
  intro u hu; let u' : ℝ := max u ((1 / ζ) / 2)
  have hu'_pos : 0 < u' := lt_of_lt_of_le (half_pos hv_pos) (le_max_right _ _)
  have hinv_gap : 0 < 1 / u' - ζ := by
    have h := one_div_lt_one_div_of_lt hu'_pos (max_lt hu (half_lt_self hv_pos))
    rw [one_div_one_div] at h; exact sub_pos.mpr h
  let δ_sep : ℝ := 1 / 2 - ρ; let c : ℝ := ((1 / u' - ζ) / 3) / c₂
  have hc_pos : 0 < c := div_pos (by linarith) hc₂
  obtain ⟨K₀, hK₀⟩ := localErrorProb_bitSep_het_le hε hc_pos (sub_pos.mpr hρ_half)
  let τ : ℕ → ℕ := fun k ↦ hetTau ε (sepLen c δ_sep k) k (m k - 1)
  have htail := eventually_two_mul_exp_div_lt_of_log_tendsto (m := m) (ρ := ρ) (c₂ := c₂)
    (A := (c ^ 2 / 50) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) (D₀ := max (1 / hetVMin ε - 1) 1 ^ 2)
    (B := (c / 4) * hetVMin ε) hρ0 hρ_half hc₂ (by positivity) (by positivity)
    (by positivity) (hm_bd.mono fun _ h ↦ h.2) hξ0 hξ_log
  have hcesaro_ev : ∀ᶠ k : ℕ in atTop,
      (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, 1 / (1 - ε i) ≤ ζ + (1 / u' - ζ) / 3 :=
    (hε.tendsto_cesaro.eventually (gt_mem_nhds (by linarith))).mono fun _ hk ↦ hk.le
  have hrem_ev : ∀ᶠ k : ℕ in atTop, 1 / (k : ℝ) + c₂ * (k : ℝ) ^ (ρ - 1) ≤ (1 / u' - ζ) / 3 :=
    ((by simpa using tendsto_one_div_atTop_nhds_zero_nat.add (tendsto_const_nhds.mul
      (((tendsto_rpow_neg_atTop (by linarith : 0 < -(ρ - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by simp)) :
      Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) + c₂ * (k : ℝ) ^ (ρ - 1)) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by linarith))).mono fun _ hk ↦ hk.le
  refine ⟨τ, (htail.and (eventually_ge_atTop K₀)).mono fun k ⟨hktail, hk_ge⟩ hk ↦
    minDelay_false_le_of_lt hk ((hK₀ k hk_ge (m k) (τ k) hk
      (fun j ↦ hetTau_mono ε (sepLen c δ_sep k) k (Nat.le_sub_one_of_lt j.2))).trans_lt
      (by simpa only [δ_sep, ← mul_assoc] using hktail)), ?_⟩
  refine (((hm_bd.and hcesaro_ev).and hrem_ev).and (eventually_ge_atTop 1)).mono
    fun k ⟨⟨⟨⟨_, hmk_ub⟩, hkces⟩, hkrem⟩, hk1⟩ ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hτ_pos : (0 : ℝ) < (τ k : ℝ) := Nat.cast_pos.mpr
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (mul_lt_hetTau hε (sepLen_pos hc_pos δ_sep hk1) k _))
  have hτ_ub : (τ k : ℝ) ≤ hetMeanTime ε k k + 1 +
      (((m k - 1 : ℕ) : ℝ) + 1 / 4) * (sepLen c δ_sep k : ℝ) := by
    have hTk0 : 0 ≤ hetMeanTime ε k k := (Nat.cast_nonneg k).trans (le_hetMeanTime_self hε k k)
    have hceil := (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ hetMeanTime ε k k + (1 / 4 : ℝ) * (sepLen c δ_sep k : ℝ))).le
    rw [show (τ k : ℝ) = (Nat.ceil (hetMeanTime ε k k + 1 / 4 * (sepLen c δ_sep k : ℝ)) : ℝ) +
      ((m k - 1 : ℕ) : ℝ) * (sepLen c δ_sep k : ℝ) by dsimp [τ]; rw [hetTau_def]; push_cast; ring]
    linarith
  have hm_sub_le : (((m k - 1 : ℕ) : ℝ) + 1 / 4) ≤ c₂ * (k : ℝ) ^ ρ := by
    rw [Nat.cast_sub (h1m k), Nat.cast_one]; linarith
  have hsep_ub : (sepLen c δ_sep k : ℝ) ≤ c * (k : ℝ) ^ (1 - ρ) + 1 := by
    simpa only [show (1 / 2 : ℝ) + δ_sep = 1 - ρ by dsimp [δ_sep]; ring] using
      (sepLen_lt_add_one hc_pos.le δ_sep k).le
  have hprod_ub : (((m k - 1 : ℕ) : ℝ) + 1 / 4) * (sepLen c δ_sep k : ℝ) ≤
      c₂ * c * (k : ℝ) + c₂ * (k : ℝ) ^ ρ := by
    have hrp : (k : ℝ) ^ ρ * (k : ℝ) ^ (1 - ρ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, show ρ + (1 - ρ) = (1 : ℝ) by ring, Real.rpow_one]
    have hmul := mul_le_mul hm_sub_le hsep_ub (Nat.cast_nonneg _) (by positivity)
    rw [show (c₂ * (k : ℝ) ^ ρ) * (c * (k : ℝ) ^ (1 - ρ) + 1) =
      c₂ * c * ((k : ℝ) ^ ρ * (k : ℝ) ^ (1 - ρ)) + c₂ * (k : ℝ) ^ ρ by ring, hrp] at hmul
    exact hmul
  have hc₂c : c₂ * c = (1 / u' - ζ) / 3 := by dsimp [c]; exact mul_div_cancel₀ _ hc₂.ne'
  have hT_div : hetMeanTime ε k k / (k : ℝ) ≤ ζ + (1 / u' - ζ) / 3 := by
    rw [hetMeanTime_eq_sum_of_le ε le_rfl]; rwa [one_div_mul_eq_div] at hkces
  have hrp_div : (c₂ * (k : ℝ) ^ ρ) / (k : ℝ) = c₂ * (k : ℝ) ^ (ρ - 1) := by
    rw [show (k : ℝ) ^ ρ = (k : ℝ) ^ (ρ - 1) * (k : ℝ) by
      rw [← Real.rpow_add_one hk_pos.ne']; ring_nf]; field_simp [hk_pos.ne']
  have hdiv := div_le_div_of_nonneg_right
    (by linarith : (τ k : ℝ) ≤ hetMeanTime ε k k + 1 + c₂ * c * (k : ℝ) + c₂ * (k : ℝ) ^ ρ)
    hk_pos.le
  rw [show (hetMeanTime ε k k + 1 + c₂ * c * (k : ℝ) + c₂ * (k : ℝ) ^ ρ) / (k : ℝ) =
      hetMeanTime ε k k / (k : ℝ) + 1 / (k : ℝ) + c₂ * c + (c₂ * (k : ℝ) ^ ρ) / (k : ℝ) by
    field_simp [hk_pos.ne'], hrp_div, hc₂c] at hdiv
  have htau_div : (τ k : ℝ) / (k : ℝ) ≤ 1 / u' := by linarith
  rw [div_le_div_iff₀ hk_pos hu'_pos, one_mul] at htau_div
  exact (le_max_left _ _).trans ((le_div_iff₀ hτ_pos).mpr (by linarith))

/-- Heterogeneous local information-velocity achievability
`1 / ζ ≤ infoVelocity false (fun _ ↦ m₀) ε ξ` in the constant message-size regime `1 ≤ m₀`. -/
theorem le_infoVelocity_local_het_const {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {ζ : ℝ} {ε ξ : ℕ → ℝ}
    (hε : AssumptionErasureProb ε ζ)
    (hξ0 : ∀ᶠ k : ℕ in atTop, 0 < ξ k) (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    1 / ζ ≤ infoVelocity false (fun _ ↦ m₀) ε ξ := by
  have hm_poly : IsPolyMsgScaling (fun _ ↦ m₀) 0 := by
    rw [isPolyMsgScaling_iff]
    refine ⟨fun _ ↦ hm₀, 1, (m₀ : ℝ), zero_lt_one, by exact_mod_cast hm₀,
      Filter.Eventually.of_forall fun _ ↦ ?_⟩
    simp only [Real.rpow_zero, mul_one]; exact ⟨by exact_mod_cast hm₀, le_rfl⟩
  exact le_infoVelocity_local_het_poly hm_poly le_rfl (by norm_num) hε hξ0 hξ_tend
    (hξ_log.congr' ((eventually_ge_atTop 1).mono fun _ _ ↦ by simp))

/-! ### Counterexample to Literal Exponent Denominator in Heterogeneous Non-Collision Bound -/

private theorem coupledWaveFront_le_time (k t L : ℕ) (ω : CoupledLinkSpace k t) (j n : ℕ) :
    coupledWaveFront k t L ω j n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => exact (coupledWaveFront_succ_le k t L ω j n).trans (Nat.add_le_add_right ih 1)

private theorem measureReal_mem_finset_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℕ) (A : Finset ℕ) :
    μ.real {ω | X ω ∈ A} = ∑ s ∈ A, μ.real {ω | X ω = s} := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
      have hd : Disjoint {ω | X ω = a} {ω | X ω ∈ B} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ ha ((h1 : X ω = a) ▸ h2)
      rw [show {ω | X ω ∈ insert a B} = {ω | X ω = a} ∪ {ω | X ω ∈ B} by ext ω; simp,
        measureReal_union hd MeasurableSet.of_discrete, Finset.sum_insert ha, ih]

private theorem integral_ind_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℕ) (s : ℕ) :
    ∫ ω, (if X ω = s then (1 : ℝ) else 0) ∂μ = μ.real {ω | X ω = s} := by
  rw [show (fun ω ↦ if X ω = s then (1 : ℝ) else 0) =
      Set.indicator {ω | X ω = s} (fun _ ↦ (1 : ℝ)) by ext ω; by_cases h : X ω = s <;> simp [h],
    integral_indicator_const 1 MeasurableSet.of_discrete, smul_eq_mul, mul_one]

private theorem homWaveFront_prob_eq_choose (k t L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {m : ℕ}, m ≤ t → ∀ s : ℕ,
      (coupledLinkMeasure k t (fun _ ↦ 1 - p) p).real {ω | coupledWaveFront k t L ω 0 m = s} =
        (Nat.choose m s : ℝ) * p ^ s * (1 - p) ^ (m - s) := by
  let P := coupledLinkMeasure k t (fun _ ↦ 1 - p) p
  intro m; induction m with
  | zero => intro _ s; cases s with | zero => simp [measureReal_def] | succ s => simp
  | succ m ih =>
      intro hmt s'; have hm_lt : m < t := Nat.lt_of_succ_le hmt
      let g : ℕ → ℝ := fun i ↦ if i = s' then 1 else 0
      have heq := (martingale_waveFrontMartingale k t L 0 (fun _ ↦ 1 - p) p g
        (fun _ _ ↦ ⟨by linarith, by linarith⟩) ⟨hp0, hp1⟩).setIntegral_eq
        (Nat.le_succ m) MeasurableSet.univ
      simp only [Measure.restrict_univ] at heq
      have hcongr : (fun ω ↦ waveFrontMartingale k t L 0 (fun _ ↦ 1 - p) p g (m + 1) ω) =
          fun ω ↦ (waveFrontMartingale k t L 0 (fun _ ↦ 1 - p) p g m ω +
            g (coupledWaveFront k t L ω 0 (m + 1))) -
            ((1 - p) * g (coupledWaveFront k t L ω 0 m) +
              p * g (coupledWaveFront k t L ω 0 m + 1)) := by
        ext ω; rw [waveFrontMartingale_succ_of_lt k t L 0 (fun _ ↦ 1 - p) p g (by omega) ω]
        have : waveFrontStepProb (fun _ ↦ 1 - p) k p (coupledWaveFront k t L ω 0 m) = p := by
          rw [waveFrontStepProb_def]; split_ifs <;> ring
        simp only [zero_mul, zero_add, this]; ring
      rw [hcongr, integral_sub Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul] at heq
      rw [← integral_ind_eq_measureReal P (fun ω ↦ coupledWaveFront k t L ω 0 (m + 1)) s',
        show ∫ ω, g (coupledWaveFront k t L ω 0 (m + 1)) ∂P =
          (1 - p) * (∫ ω, g (coupledWaveFront k t L ω 0 m) ∂P) +
            p * (∫ ω, g (coupledWaveFront k t L ω 0 m + 1) ∂P) by linarith]
      dsimp only [g]; rw [integral_ind_eq_measureReal, integral_ind_eq_measureReal]
      cases s' with
      | zero =>
          rw [show {ω : CoupledLinkSpace k t | coupledWaveFront k t L ω 0 m + 1 = 0} = ∅ by
            ext ω; simp, measureReal_empty, mul_zero, add_zero, ih hm_lt.le 0]; simp [pow_succ']
      | succ s =>
          rw [show {ω : CoupledLinkSpace k t | coupledWaveFront k t L ω 0 m + 1 = s + 1} =
              {ω | coupledWaveFront k t L ω 0 m = s} by ext ω; simp,
            ih hm_lt.le (s + 1), ih hm_lt.le s]
          rcases lt_trichotomy m s with hlt_ms | rfl | hgt_ms
          · rw [Nat.choose_eq_zero_of_lt (by omega : m < s + 1), Nat.choose_eq_zero_of_lt hlt_ms,
              Nat.choose_eq_zero_of_lt (by omega : m + 1 < s + 1)]; simp
          · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.choose_self, Nat.choose_self,
              Nat.sub_self, Nat.sub_self]; simp [pow_succ]; ring
          · rw [Nat.succ_sub_succ_eq_sub, show m - s = (m - (s + 1)) + 1 by omega, pow_succ',
              Nat.choose_succ_succ m s]; push_cast; ring

private theorem pow_mul_exp_tilt_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) :
    b ^ n * Real.exp ((n : ℝ) * ((a - b) / a)) ≤ a ^ n := by
  have hba : (b / a) ^ n ≤ Real.exp ((n : ℝ) * ((b - a) / a)) := by
    rw [Real.exp_nat_mul]; refine pow_le_pow_left₀ (by positivity) ?_ n
    simpa [show (b - a) / a + 1 = b / a by field_simp [ha.ne']; ring] using
      Real.add_one_le_exp ((b - a) / a)
  rw [div_pow, div_le_iff₀ (pow_pos ha n)] at hba
  have hmul := mul_le_mul_of_nonneg_right hba (Real.exp_pos ((n : ℝ) * ((a - b) / a))).le
  rwa [mul_right_comm, ← Real.exp_add,
    show (n : ℝ) * ((b - a) / a) + (n : ℝ) * ((a - b) / a) = 0 by ring,
    Real.exp_zero, one_mul] at hmul

private theorem binom_term_tilt_ge {N s : ℕ} (hs : s ≤ N) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (Nat.choose N s : ℝ) * q ^ s * (1 - q) ^ (N - s) *
        Real.exp (((p - q) / (p * (1 - p))) * ((s : ℝ) - (N : ℝ) * p)) ≤
      (Nat.choose N s : ℝ) * p ^ s * (1 - p) ^ (N - s) := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1 := pow_mul_exp_tilt_le hp0 hq0.le s
  have h2 := pow_mul_exp_tilt_le hp1_pos (sub_nonneg.mpr hq1.le) (N - s)
  rw [show (1 - p - (1 - q)) / (1 - p) = -((p - q) / (1 - p)) by ring, mul_neg] at h2
  have hexp_id : (s : ℝ) * ((p - q) / p) + (-(((N - s : ℕ) : ℝ) * ((p - q) / (1 - p)))) =
      ((p - q) / (p * (1 - p))) * ((s : ℝ) - (N : ℝ) * p) := by
    rw [Nat.cast_sub hs]; field_simp [hp0.ne', hp1_pos.ne']; ring
  rw [show (Nat.choose N s : ℝ) * q ^ s * (1 - q) ^ (N - s) *
      Real.exp (((p - q) / (p * (1 - p))) * ((s : ℝ) - (N : ℝ) * p)) =
      (Nat.choose N s : ℝ) * ((q ^ s * Real.exp ((s : ℝ) * ((p - q) / p))) *
        ((1 - q) ^ (N - s) * Real.exp (-(((N - s : ℕ) : ℝ) * ((p - q) / (1 - p)))))) by
      rw [← hexp_id, Real.exp_add]; ring]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem het_literal_tail_lb {k L N : ℕ} {y : ℝ} (hN_pos : 0 < (N : ℝ))
    (hy_pos : 0 < y) (hy4 : y ^ 4 = (k : ℝ)) (hN_lb : 10 * (k : ℝ) ≤ (N : ℝ))
    (hN_ub : (N : ℝ) ≤ 10 * (k : ℝ) + (1 / 4 : ℝ) * y ^ 3 + 2)
    (hsqrtN : Real.sqrt (N : ℝ) ≤ 4 * y ^ 2) (hkq4 : 6000 ≤ y) :
    (1 / 2 : ℝ) * Real.exp (-(1 / 1000 : ℝ) * y ^ 2) ≤
      (coupledLinkMeasure k N (fun _ ↦ (9 / 10 : ℝ)) (1 / 10)).real
        {ω | coupledWaveFront k N L ω 0 N < k} := by
  let p : ℝ := 1 / 10; let q : ℝ := ((k : ℝ) - 4 * Real.sqrt (N : ℝ)) / (N : ℝ)
  have hy2_ge : y ^ 2 ≤ y ^ 3 := by nlinarith
  have hq_pos : 0 < q := div_pos (by rw [← hy4]; nlinarith [Real.sqrt_nonneg (N : ℝ)]) hN_pos
  have hp_sub_q_pos : 0 < p - q := by
    have := Real.sqrt_pos.mpr hN_pos; dsimp [p, q]; rw [sub_pos, div_lt_iff₀ hN_pos]; linarith
  have hq_lt1 : q < 1 := by dsimp [p] at hp_sub_q_pos; linarith
  let Q := coupledLinkMeasure k N (fun _ ↦ 1 - q) q
  let S_good : Finset ℕ := (Finset.range (N + 1)).filter
    (fun s ↦ |(s : ℝ) - (N : ℝ) * q| < 3 * Real.sqrt (N : ℝ))
  have hNq : (N : ℝ) * q = (k : ℝ) - 4 * Real.sqrt (N : ℝ) := mul_div_cancel₀ _ hN_pos.ne'
  have hQ_good : 1 / 2 ≤ ∑ s ∈ S_good, Q.real {ω | coupledWaveFront k N L ω 0 N = s} := by
    rw [← measureReal_mem_finset_eq_sum Q (fun ω ↦ coupledWaveFront k N L ω 0 N) S_good,
      show {ω : CoupledLinkSpace k N | coupledWaveFront k N L ω 0 N ∈ S_good} =
        {ω | 3 * Real.sqrt (N : ℝ) ≤ |(coupledWaveFront k N L ω 0 N : ℝ) - (N : ℝ) * q|}ᶜ by
        ext ω; simp only [S_good, Finset.mem_filter, Finset.mem_range, Set.mem_compl_iff, not_le,
          Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_succ_of_le (coupledWaveFront_le_time k N L ω 0 N), h⟩⟩,
      measureReal_compl MeasurableSet.of_discrete,
      show Q.real Set.univ = 1 by simp [measureReal_def]]
    have haz := waveFrontMartingale_max_abs_ge_le k N L 0 N (fun _ ↦ 1 - q) q
      (fun i ↦ (i : ℝ)) (d := q) (M := 1) (V := (N : ℝ)) (r := 3 * Real.sqrt (N : ℝ))
      (fun _ _ ↦ ⟨by linarith, by linarith⟩) ⟨hq_pos.le, hq_lt1.le⟩ (by simp)
      (fun i ↦ by rw [waveFrontStepProb_def]; split_ifs <;> push_cast <;> ring)
      (fun i ↦ ⟨by have : ((i + 1 : ℕ) : ℝ) - (i : ℝ) - q = 1 - q := by push_cast; ring
                   rw [this, abs_of_pos (by linarith)]; linarith,
                by rw [abs_neg, abs_of_pos hq_pos]; exact hq_lt1.le⟩)
      (by omega) (by simp) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hN_pos))
    have hexp92 : 2 * Real.exp (-(3 * Real.sqrt (N : ℝ)) ^ 2 / (2 * (N : ℝ))) ≤ 1 / 2 := by
      rw [show -(3 * Real.sqrt (N : ℝ)) ^ 2 / (2 * (N : ℝ)) = -(9 / 2 : ℝ) by
        rw [neg_div, mul_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']; norm_num,
        Real.exp_neg]
      have : (Real.exp (9 / 2))⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (9 / 2 : ℝ)])
      linarith
    have hsub : {ω : CoupledLinkSpace k N |
        3 * Real.sqrt (N : ℝ) ≤ |(coupledWaveFront k N L ω 0 N : ℝ) - (N : ℝ) * q|} ⊆
        {ω | ∃ m ≤ N, 3 * Real.sqrt (N : ℝ) ≤
          |(coupledWaveFront k N L ω 0 (0 * L + m) : ℝ) - (m : ℝ) * q|} :=
      fun ω hω ↦ ⟨N, le_rfl, by simpa using hω⟩
    linarith [(measureReal_mono hsub).trans (haz.trans hexp92)]
  refine le_trans ?_ (measureReal_mono (s₁ := {ω | coupledWaveFront k N L ω 0 N ∈ S_good})
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, S_good, Finset.mem_filter, Finset.mem_range] at hω
      have := (abs_lt.mp hω.2).2; have := Real.sqrt_pos.mpr hN_pos
      exact_mod_cast (by linarith : (coupledWaveFront k N L ω 0 N : ℝ) < (k : ℝ)))
  rw [measureReal_mem_finset_eq_sum _ _ S_good,
    show coupledLinkMeasure k N (fun _ ↦ (9 / 10 : ℝ)) (1 / 10) =
      coupledLinkMeasure k N (fun _ ↦ 1 - p) p by dsimp [p]; norm_num]
  refine (mul_le_mul_of_nonneg_right hQ_good (Real.exp_pos _).le).trans_eq (Finset.sum_mul _ _ _)
    |>.trans (Finset.sum_le_sum fun s hs ↦ ?_)
  simp only [S_good, Finset.mem_filter, Finset.mem_range] at hs
  rw [homWaveFront_prob_eq_choose k N L hq_pos.le hq_lt1.le le_rfl s,
    homWaveFront_prob_eq_choose k N L (by dsimp [p]; norm_num) (by dsimp [p]; norm_num) le_rfl s]
  refine le_trans ?_ (binom_term_tilt_ge (Nat.lt_succ_iff.mp hs.1) (by dsimp [p]; norm_num)
    (by dsimp [p]; norm_num) hq_pos hq_lt1)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hNp_k : (N : ℝ) * p - (k : ℝ) ≤ (1 / 40 : ℝ) * y ^ 3 + 1 / 5 := by dsimp [p]; linarith
  have hpq_ub : p - q ≤ (3 / 1000 : ℝ) / y := by
    have hNpq : (N : ℝ) * (p - q) ≤ (3 / 100 : ℝ) * y ^ 3 := by
      have : 16 * y ^ 2 + 1 / 5 ≤ (1 / 200 : ℝ) * y ^ 3 := by nlinarith
      linarith [show (N : ℝ) * (p - q) = ((N : ℝ) * p - (k : ℝ)) + 4 * Real.sqrt (N : ℝ) by
        rw [mul_sub, hNq]; ring]
    rw [le_div_iff₀ hy_pos]
    nlinarith [mul_le_mul_of_nonneg_right (by rwa [hy4] : 10 * y ^ 4 ≤ (N : ℝ)) hp_sub_q_pos.le]
  have hNp_s : (N : ℝ) * p - (s : ℝ) ≤ (3 / 100 : ℝ) * y ^ 3 := by
    have := (abs_lt.mp hs.2).1; have : 28 * y ^ 2 + 1 / 5 ≤ 1 / 200 * y ^ 3 := by nlinarith
    linarith
  rw [show p * (1 - p) = 9 / 100 by dsimp [p]; norm_num]
  have hdiv_ub : (p - q) / (9 / 100 : ℝ) ≤ (1 / 30 : ℝ) / y := by
    have h := div_le_div_of_nonneg_right hpq_ub (by norm_num : (0 : ℝ) ≤ 9 / 100)
    rwa [show ((3 / 1000 : ℝ) / y) / (9 / 100 : ℝ) = (1 / 30 : ℝ) / y by
      field_simp [hy_pos.ne']; ring] at h
  by_cases hsign : 0 ≤ (N : ℝ) * p - (s : ℝ)
  · have hmul := mul_le_mul hdiv_ub hNp_s hsign (by positivity)
    rw [show ((1 / 30 : ℝ) / y) * ((3 / 100 : ℝ) * y ^ 3) = (1 / 1000 : ℝ) * y ^ 2 by
      field_simp [hy_pos.ne']; ring] at hmul; linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hp_sub_q_pos.le (by norm_num : (0 : ℝ) ≤ 9 / 100)) (le_of_not_ge hsign),
      (by positivity : (0 : ℝ) ≤ (1 / 1000 : ℝ) * y ^ 2)]

/-- On valid parameters (`ε_i = 9 / 10`, `ζ = 10`, `m = 1`, `c = 1`, `δ_sep = 1 / 4`), the literal
exponent denominator `1 + (c / 4) v_min max(1 / v_min - 1, 1)^2 k^{δ_sep - 1/2}` (missing the
leading `max(1 / v_min - 1, 1)^2` factor on `1`) fails for all sufficiently large `k`. -/
theorem eventually_not_literal_prop_colli_het :
    ∀ᶠ k : ℕ in atTop,
      let ε : ℕ → ℝ := fun _ ↦ 9 / 10
      let m : ℕ := 1; let c : ℝ := 1; let δ_sep : ℝ := 1 / 4
      let L : ℕ := sepLen c δ_sep k; let τ : Fin m → ℕ := fun r ↦ hetTau ε L k r.1
      let t : ℕ := hetTau ε L k 0
      0 < k ∧ AssumptionErasureProb ε 10 ∧ 0 < c ∧ 0 < δ_sep ∧ (∀ j : Fin m, τ j ≤ t) ∧
        ¬ (1 - 2 * (m : ℝ) * Real.exp
              (-(((c ^ 2 / 50) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) * (k : ℝ) ^ (2 * δ_sep)) /
                (1 + (c / 4) * hetVMin ε * max (1 / hetVMin ε - 1) 1 ^ 2 *
                  (k : ℝ) ^ (δ_sep - 1 / 2))) ≤
            (coupledLinkMeasure k t ε (hetVMin ε)).real
              (⋂ j : Fin m, repairedEventA m k t L τ j)) := by
  have hassump : AssumptionErasureProb (fun _ ↦ (9 / 10 : ℝ)) 10 := by
    have h := assumptionErasureProb_const (ε := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have htend_q4 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hpref := eventually_poly_mul_exp_neg_rpow_le_one (C := (8 : ℝ)) (ρ := 0)
    (α := (1 / 2000 : ℝ)) (β := (1 / 2 : ℝ)) (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ((htend_q4.eventually_ge_atTop 6000).and hpref).mono fun k ⟨hkq4, hk_pref⟩ ↦ ?_
  dsimp only; let ε : ℕ → ℝ := fun _ ↦ 9 / 10; let L := sepLen 1 (1 / 4) k; let N := hetTau ε L k 0
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; norm_num at hkq4
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hvmin_eq : hetVMin ε = 1 / 10 := by dsimp [ε]; rw [hetVMin_const]; norm_num
  have hvmax_eq : hetVMax ε = 1 / 10 := by dsimp [ε]; rw [hetVMax_const]; norm_num
  refine ⟨hk_pos, hassump, zero_lt_one, by norm_num, fun j ↦ by rw [show j.1 = 0 by omega], ?_⟩
  set y := (k : ℝ) ^ (1 / 4 : ℝ); have hy_pos : 0 < y := Real.rpow_pos_of_pos hk_rpos _
  have hy2 : y ^ 2 = (k : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_rpos.le]; norm_num
  have hy3 : y ^ 3 = (k : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_rpos.le]; norm_num
  have hy4 : y ^ 4 = (k : ℝ) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_rpos.le]; norm_num
  have hTk : hetMeanTime ε k k = 10 * (k : ℝ) := by
    rw [hetMeanTime_eq_sum_of_le ε le_rfl]; simp [ε]; ring
  have hL_ub : (L : ℝ) < y ^ 3 + 1 := by
    simpa only [one_mul, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num, ← hy3] using
      sepLen_lt_add_one (c := 1) zero_le_one (1 / 4) k
  have hN_eq : N = Nat.ceil (10 * (k : ℝ) + (1 / 4 : ℝ) * (L : ℝ)) := by
    dsimp [N]; rw [hetTau_def, hTk, zero_mul, add_zero]
  have hN_lb : 10 * (k : ℝ) ≤ (N : ℝ) := by
    rw [hN_eq]; exact le_trans (le_add_of_nonneg_right (by positivity)) (Nat.le_ceil _)
  have hN_ub : (N : ℝ) ≤ 10 * (k : ℝ) + (1 / 4 : ℝ) * y ^ 3 + 2 := by
    rw [hN_eq]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * (k : ℝ) + 1 / 4 * (L : ℝ))]
  have hsqrtN_ub : Real.sqrt (N : ℝ) ≤ 4 * y ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * y ^ 2)]
    rw [← hy4] at hN_ub; exact Real.sqrt_le_sqrt (by nlinarith [pow_nonneg hy_pos.le 3])
  have htail := het_literal_tail_lb (L := L) (by linarith) hy_pos hy4 hN_lb hN_ub hsqrtN_ub hkq4
  have hcompl_eq : 1 - (coupledLinkMeasure k N ε (hetVMin ε)).real
      (⋂ j : Fin 1, repairedEventA 1 k N L (fun r ↦ hetTau ε L k r.1) j) =
      (coupledLinkMeasure k N ε (hetVMin ε)).real {ω | coupledWaveFront k N L ω 0 N < k} := by
    rw [← show (coupledLinkMeasure k N ε (hetVMin ε)).real Set.univ = 1 by simp [measureReal_def],
      ← measureReal_compl MeasurableSet.of_discrete]
    congr 1; ext ω
    simp only [Set.mem_compl_iff, Set.mem_iInter, mem_repairedEventA_iff, Set.mem_ofPred_eq]
    refine ⟨fun hnot ↦ by_contra fun hge ↦ hnot fun j ↦ ?_,
      fun hlt hall ↦ Nat.not_le_of_gt hlt (hall ⟨0, Nat.one_pos⟩).2⟩
    rw [show j.1 = 0 by omega]; exact ⟨fun hlt ↦ absurd hlt (by omega), Nat.le_of_not_lt hge⟩
  rw [← hvmin_eq, ← hcompl_eq] at htail
  have hlit_ub : 2 * (1 : ℝ) * Real.exp
        (-(((1 ^ 2 / 50 : ℝ) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) * (k : ℝ) ^ (2 * (1 / 4 : ℝ))) /
          (1 + (1 / 4 : ℝ) * hetVMin ε * max (1 / hetVMin ε - 1) 1 ^ 2 *
            (k : ℝ) ^ ((1 / 4 : ℝ) - 1 / 2))) ≤ 2 * Real.exp (-(3 / 2000 : ℝ) * y ^ 2) := by
    rw [hvmin_eq, hvmax_eq, show max (1 / (1 / 10 : ℝ) - 1) 1 ^ 2 = (81 : ℝ) by norm_num,
      show (1 ^ 2 / 50 : ℝ) * ((1 / 10 : ℝ) ^ 3 / (1 / 10 : ℝ) ^ 2) = 1 / 500 by norm_num,
      show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4 : ℝ) by norm_num, ← hy2,
      Real.rpow_neg hk_rpos.le (1 / 4), mul_one, neg_div, neg_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg_iff.mpr ?_)) zero_le_two
    have hy_inv_le : y⁻¹ ≤ 1 / 6000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hkq4
    have hden_le : 1 + (1 / 4 : ℝ) * (1 / 10 : ℝ) * 81 * y⁻¹ ≤ 4 / 3 := by linarith
    simpa only [show ((1 / 500 : ℝ) * y ^ 2) / (4 / 3 : ℝ) = (3 / 2000 : ℝ) * y ^ 2 by ring] using
      div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 / 500 : ℝ) * y ^ 2) (by positivity) hden_le
  intro hcontra
  have hmul_exp := mul_le_mul_of_nonneg_right
    (by linarith : (1 / 2 : ℝ) * Real.exp (-(1 / 1000 : ℝ) * y ^ 2) ≤
      2 * Real.exp (-(3 / 2000 : ℝ) * y ^ 2))
    (Real.exp_pos ((1 / 1000 : ℝ) * y ^ 2)).le
  rw [mul_assoc, ← Real.exp_add, show -(1 / 1000 : ℝ) * y ^ 2 + 1 / 1000 * y ^ 2 = 0 by ring,
    Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add,
    show -(3 / 2000 : ℝ) * y ^ 2 + (1 / 1000 : ℝ) * y ^ 2 = -(1 / 2000 : ℝ) * y ^ 2 by ring,
    hy2] at hmul_exp
  simp only [Real.rpow_zero, mul_one, neg_mul] at hk_pref hmul_exp
  linarith

/-- Concrete existence of valid tandem parameters refuting the literal denominator in
`arXiv:2604.13588v1` eq. `\eqref{eq: suffi_cond_het}`. -/
theorem not_literal_prop_colli_het :
    ∃ (ε : ℕ → ℝ) (ζ c δ_sep : ℝ),
      AssumptionErasureProb ε ζ ∧ 0 < c ∧ 0 < δ_sep ∧
      ∀ K₀ : ℕ, ∃ (k m t : ℕ), K₀ ≤ k ∧ 0 < k ∧ 1 ≤ m ∧
        (∀ j : Fin m, hetTau ε (sepLen c δ_sep k) k j.1 ≤ t) ∧
        ¬ (1 - 2 * (m : ℝ) * Real.exp
              (-(((c ^ 2 / 50) * (hetVMin ε ^ 3 / hetVMax ε ^ 2)) * (k : ℝ) ^ (2 * δ_sep)) /
                (1 + (c / 4) * hetVMin ε * max (1 / hetVMin ε - 1) 1 ^ 2 *
                  (k : ℝ) ^ (δ_sep - 1 / 2))) ≤
            (coupledLinkMeasure k t ε (hetVMin ε)).real
              (⋂ j : Fin m, repairedEventA m k t (sepLen c δ_sep k)
                (fun r ↦ hetTau ε (sepLen c δ_sep k) k r.1) j)) := by
  have hassump : AssumptionErasureProb (fun _ ↦ (9 / 10 : ℝ)) 10 := by
    have h := assumptionErasureProb_const (ε := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h; exact h
  refine ⟨fun _ ↦ 9 / 10, 10, 1, 1 / 4, hassump, zero_lt_one, by norm_num, fun K₀ ↦ ?_⟩
  obtain ⟨k, ⟨hk_pos, _, _, _, hτ, hnot⟩, hkK₀⟩ :=
    (eventually_not_literal_prop_colli_het.and (eventually_ge_atTop K₀)).exists
  exact ⟨k, 1, hetTau (fun _ ↦ 9 / 10) (sepLen 1 (1 / 4) k) k 0, hkK₀, hk_pos, le_rfl, hτ, hnot⟩

end Papers.arxiv_2604_13588
