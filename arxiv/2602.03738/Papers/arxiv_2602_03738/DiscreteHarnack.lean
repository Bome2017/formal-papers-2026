module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.AdjointEvolution

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Harnack Lower Bound and Adjoint Balance Identity

Proves the uniform Harnack lower bound $p_i(t) \ge \frac{1}{N (N + 1)^N}$ for the backward-in-time
adjoint Markov flow constructed in `AdjointEvolution.lean`, and derives the exact weighted opinion
balance identity across any sub-cluster boundary $K \subseteq S$.

## Main declarations

- `exists_adjointWeights_and_balance`: existence of nonnegative unit-sum adjoint weights
  $p \colon [a, b] \to K \to \mathbb{R}$ bounded below by $\frac{1}{N(N+1)^N}$ and satisfying
  the exact cross-boundary balance identity for any subset $S \supseteq K$.

## Source correspondence

- Supports Theorem 3.1 (`Thm: Exp, logistic weight dynamics`, `main.tex:255-302`) without extra
  integrability assumptions by tracking positive adjoint weights on evolving sub-clusters.
-/

open Filter MeasureTheory Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2602_03738

section

private lemma adjoint_harnack_lower_bound {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    (K : Finset (Fin N)) (hK : K.Nonempty) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {q : ℝ → Fin N → ℝ}
    (hq0 : ∀ u ∈ K, q 0 u = (1 : ℝ) / K.card)
    (hqd : ∀ τ ∈ Set.Icc 0 (b - a),
      HasDerivWithinAt q (adjointVF φ x w K a b τ (q τ)) (Set.Icc 0 (b - a)) τ)
    (hqnn : ∀ τ ∈ Set.Icc 0 (b - a), ∀ u ∈ K, 0 ≤ q τ u) :
    ∀ τ ∈ Set.Icc 0 (b - a), ∀ u ∈ K,
      1 / ((N : ℝ) * ((N : ℝ) + 1) ^ N) ≤ q τ u := by
  classical
  let ℱ : Finset (Finset (Fin N)) := K.powerset.filter Finset.Nonempty
  have hℱ_ne : ℱ.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self K, hK⟩⟩
  let fI : Finset (Fin N) → ℝ → ℝ := fun I τ ↦
    ((N : ℝ) + 1) ^ (K.card - I.card) * ∑ i ∈ I, q τ i
  let Ψ : ℝ → ℝ := fun τ ↦ ℱ.inf' hℱ_ne (fun I ↦ fI I τ)
  have hcoord : ∀ τ ∈ Set.Icc 0 (b - a), ∀ u : Fin N,
      HasDerivWithinAt (fun s ↦ q s u) (adjointVF φ x w K a b τ (q τ) u)
        (Set.Icc 0 (b - a)) τ := fun τ hτ u ↦ hasDerivWithinAt_coord (hqd τ hτ) u
  have hcont_Ψ : ContinuousOn Ψ (Set.Icc 0 (b - a)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc 0 (b - a)).domRestrict Ψ =
        fun τ : Set.Icc 0 (b - a) ↦ ℱ.inf' hℱ_ne (fun I ↦ fI I τ.1) := rfl
    rw [heq]
    refine Continuous.finset_inf'_apply hℱ_ne fun I _ ↦ ?_
    refine continuous_const.mul (continuous_sum I _ fun i _ ↦ ?_)
    exact continuousOn_iff_continuous_domRestrict.mp fun s hs ↦
      (hcoord s hs i).continuousWithinAt
  have hliminf : ∀ s ∈ Set.Ico 0 (b - a), ∀ r : ℝ, 0 < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (-Ψ z - -Ψ s) < r := by
    intro s hs r hr
    have hs_mem : s ∈ Set.Icc 0 (b - a) := ⟨hs.1, hs.2.le⟩
    obtain ⟨z, _, hz_gt, hz_tendsto⟩ := exists_seq_strictAnti_tendsto s
    have hz_nhds : Tendsto z atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto
        (Eventually.of_forall hz_gt)
    have hz_mem : ∀ᶠ k in atTop, z k ∈ Set.Icc 0 (b - a) := by
      have hlt : ∀ᶠ k in atTop, z k < b - a := hz_tendsto.eventually (Iio_mem_nhds hs.2)
      filter_upwards [hlt] with k hk
      exact ⟨hs.1.trans (le_of_lt (hz_gt k)), le_of_lt hk⟩
    have h_all : ∀ k : ℕ, ∃ I ∈ ℱ, Ψ (z k) = fI I (z k) := fun k ↦ by
      obtain ⟨I, hI, hIeq⟩ := Finset.exists_mem_eq_inf' hℱ_ne (fun I ↦ fI I (z k))
      exact ⟨I, hI, hIeq⟩
    choose idx hidxF hidx using h_all
    obtain ⟨I₀, hI₀⟩ := Finite.exists_infinite_fiber idx
    have hfreq_idx : ∃ᶠ k in atTop, idx k = I₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hI₀)
    have hI₀F : I₀ ∈ ℱ := by
      obtain ⟨k, hk⟩ := hfreq_idx.exists
      rw [← hk]; exact hidxF k
    obtain ⟨hI₀K_mem, _⟩ := Finset.mem_filter.mp hI₀F
    have hI₀K : I₀ ⊆ K := Finset.mem_powerset.mp hI₀K_mem
    have hΨ_tendsto : Tendsto (fun k ↦ Ψ (z k)) atTop (𝓝 (Ψ s)) :=
      (hcont_Ψ.continuousWithinAt hs_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto hz_mem)
    have hfI_cont : ContinuousOn (fI I₀) (Set.Icc 0 (b - a)) :=
      continuousOn_const.mul (continuousOn_sum I₀ _ _ fun i _ τ hτ ↦
        (hcoord τ hτ i).continuousWithinAt)
    have hfI_tendsto : Tendsto (fun k ↦ fI I₀ (z k)) atTop (𝓝 (fI I₀ s)) :=
      (hfI_cont.continuousWithinAt hs_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto hz_mem)
    have hI₀_min : fI I₀ s = Ψ s :=
      tendsto_nhds_unique_of_frequently_eq hfI_tendsto hΨ_tendsto
        (hfreq_idx.mono fun k hk ↦ by rw [hidx k, hk])
    have hd_nonneg : 0 ≤ ∑ i ∈ I₀, adjointVF φ x w K a b s (q s) i := by
      have hsplit : ∑ i ∈ I₀, adjointVF φ x w K a b s (q s) i =
          (∑ i ∈ I₀, ∑ j ∈ I₀, adjointRate φ x w a b s i j *
            (q s j / degree (w (adjointTime a b s)) j -
             q s i / degree (w (adjointTime a b s)) i)) +
          ∑ i ∈ I₀, ∑ j ∈ K \ I₀, adjointRate φ x w a b s i j *
            (q s j / degree (w (adjointTime a b s)) j -
             q s i / degree (w (adjointTime a b s)) i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [adjointVF_def]
        simp only [hI₀K hi, ↓reduceIte]
        rw [← Finset.sum_sdiff (s₁ := I₀) (s₂ := K) hI₀K, add_comm]
      have hdiag0 : ∑ i ∈ I₀, ∑ j ∈ I₀, adjointRate φ x w a b s i j *
          (q s j / degree (w (adjointTime a b s)) j -
           q s i / degree (w (adjointTime a b s)) i) = 0 := by
        set M : Fin N → Fin N → ℝ := fun i j ↦ adjointRate φ x w a b s i j *
          (q s j / degree (w (adjointTime a b s)) j -
           q s i / degree (w (adjointTime a b s)) i)
        have hskew : ∀ i j : Fin N, M i j + M j i = 0 := fun i j ↦ by
          dsimp [M]; rw [adjointRate_symm hstd htraj hw_symm ha hab s i j]; ring
        have h2 : (∑ i ∈ I₀, ∑ j ∈ I₀, M i j) + (∑ i ∈ I₀, ∑ j ∈ I₀, M i j) = 0 := by
          conv_rhs => rw [← Finset.sum_eq_zero (s := I₀) fun i _ ↦ Finset.sum_eq_zero (s := I₀)
            fun j _ ↦ hskew i j]
          conv_lhs =>
            rhs
            rw [Finset.sum_comm]
          simp_rw [← Finset.sum_add_distrib]
        linarith
      rw [hsplit, hdiag0, zero_add]
      refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hjK : j ∈ K := (Finset.mem_sdiff.mp hj).1
      have hj_not : j ∉ I₀ := (Finset.mem_sdiff.mp hj).2
      have hrate_nn : 0 ≤ adjointRate φ x w a b s i j :=
        (adjointRate_mem_Icc hstd htraj ha hab s i j).1
      refine mul_nonneg hrate_nn ?_
      have hins_mem : insert j I₀ ∈ ℱ := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hjK, hI₀K⟩),
          Finset.insert_nonempty j I₀⟩
      have hΨ_le : fI I₀ s ≤ fI (insert j I₀) s := by
        rw [hI₀_min]
        exact Finset.inf'_le (fun I ↦ fI I s) hins_mem
      have hcard_ins : (insert j I₀).card = I₀.card + 1 := Finset.card_insert_of_notMem hj_not
      have hcard_lt : I₀.card < K.card := by
        have hss : I₀ ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨hI₀K, fun h ↦ hj_not (h ▸ hjK)⟩
        exact Finset.card_lt_card hss
      have hsum_ins : ∑ a ∈ insert j I₀, q s a = q s j + ∑ a ∈ I₀, q s a :=
        Finset.sum_insert hj_not
      have hpow_eq : K.card - I₀.card = (K.card - (I₀.card + 1)) + 1 := by omega
      have hpow_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ (K.card - (I₀.card + 1)) := by positivity
      have hcomp_sum : ((N : ℝ) + 1) * ∑ a ∈ I₀, q s a ≤ q s j + ∑ a ∈ I₀, q s a := by
        dsimp [fI] at hΨ_le
        rw [hcard_ins, hsum_ins, hpow_eq, pow_succ] at hΨ_le
        have hΨ_le' :
            ((N : ℝ) + 1) ^ (K.card - (I₀.card + 1)) * (((N : ℝ) + 1) * ∑ a ∈ I₀, q s a) ≤
            ((N : ℝ) + 1) ^ (K.card - (I₀.card + 1)) * (q s j + ∑ a ∈ I₀, q s a) := by
          linarith
        exact le_of_mul_le_mul_left hΨ_le' hpow_pos
      have hN_mul : (N : ℝ) * ∑ a ∈ I₀, q s a ≤ q s j := by linarith
      have hqi_le_sum : q s i ≤ ∑ a ∈ I₀, q s a :=
        Finset.single_le_sum (fun a haI ↦ hqnn s hs_mem a (hI₀K haI)) hi
      have hs0 : 0 ≤ adjointTime a b s := ha.trans (adjointTime_mem_Icc hab s).1
      have hdi : 1 ≤ degree (w (adjointTime a b s)) i :=
        degree_ge_one (htraj.weight_mem_box _ hs0) (htraj.diag_eq_one _ hs0) i
      have hdj : degree (w (adjointTime a b s)) j ≤ (N : ℝ) :=
        degree_le_card (htraj.weight_mem_box _ hs0) j
      have hdj_pos : 0 < degree (w (adjointTime a b s)) j :=
        degree_pos (htraj.weight_mem_box _ hs0) (htraj.diag_eq_one _ hs0) j
      have hqi_nn : 0 ≤ q s i := hqnn s hs_mem i (hI₀K hi)
      have hleft : q s i / degree (w (adjointTime a b s)) i ≤ ∑ a ∈ I₀, q s a :=
        (div_le_self hqi_nn hdi).trans hqi_le_sum
      have hright : ∑ a ∈ I₀, q s a ≤ q s j / degree (w (adjointTime a b s)) j := by
        rw [le_div_iff₀ hdj_pos]
        have hsum_nn : 0 ≤ ∑ a ∈ I₀, q s a :=
          Finset.sum_nonneg fun a haI ↦ hqnn s hs_mem a (hI₀K haI)
        exact (mul_le_mul_of_nonneg_left hdj hsum_nn).trans (by linarith)
      exact sub_nonneg.mpr (hleft.trans hright)
    have hderiv_fI : HasDerivWithinAt (fun r ↦ -fI I₀ r)
        (-(((N : ℝ) + 1) ^ (K.card - I₀.card) *
          ∑ i ∈ I₀, adjointVF φ x w K a b s (q s) i)) (Set.Ioi s) s := by
      have hd1 : HasDerivWithinAt (fun r ↦ ∑ i ∈ I₀, q r i)
          (∑ i ∈ I₀, adjointVF φ x w K a b s (q s) i) (Set.Ioi s) s := by
        have hsum := hasDerivWithinAt_sum I₀ (fun i r ↦ q r i)
          (fun i r ↦ adjointVF φ x w K a b r (q r) i) (Set.Icc 0 (b - a)) s
          fun i _ ↦ hcoord s hs_mem i
        exact hsum.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ioi_of_Icc hs.1 hs.2)
      exact (hd1.const_mul (((N : ℝ) + 1) ^ (K.card - I₀.card))).neg
    have hslopes : Tendsto (fun k ↦ (z k - s)⁻¹ * (-fI I₀ (z k) - -fI I₀ s)) atTop
        (𝓝 (-(((N : ℝ) + 1) ^ (K.card - I₀.card) *
          ∑ i ∈ I₀, adjointVF φ x w K a b s (q s) i))) :=
      tendsto_slope_of_hasDerivWithinAt_Ioi hderiv_fI hz_gt hz_tendsto
    have hd_neg_np : -(((N : ℝ) + 1) ^ (K.card - I₀.card) *
        ∑ i ∈ I₀, adjointVF φ x w K a b s (q s) i) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (by positivity) hd_nonneg)
    have hev_lt : ∀ᶠ k in atTop, (z k - s)⁻¹ * (-fI I₀ (z k) - -fI I₀ s) < r :=
      hslopes.eventually (Iio_mem_nhds (lt_of_le_of_lt hd_neg_np hr))
    have hfreq_u : ∃ᶠ k in atTop, (z k - s)⁻¹ * (-Ψ (z k) - -Ψ s) < r := by
      refine (hfreq_idx.and_eventually hev_lt).mono fun k ⟨hk, hlt⟩ ↦ ?_
      rw [hidx k, hk, ← hI₀_min]
      exact hlt
    exact hz_nhds.frequently hfreq_u
  intro τ hτ u hu
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun _ ↦ (0 : ℝ)) (δ := -Ψ 0) (K := 0) (ε := 0)
    (hcont_Ψ.neg.mono (Set.Icc_subset_Icc_right hτ.2))
    (fun s hs r hr ↦ hliminf s ⟨hs.1, hs.2.trans_le hτ.2⟩ r hr)
    le_rfl (fun _ _ ↦ by simp only [zero_mul, add_zero, le_rfl]) τ ⟨hτ.1, le_rfl⟩
  have hΨ_le : Ψ 0 ≤ Ψ τ := by
    have hzero : gronwallBound (-Ψ 0) 0 0 (τ - 0) = -Ψ 0 := by
      rw [gronwallBound_K0]; dsimp only; ring
    have hgron' : -Ψ τ ≤ gronwallBound (-Ψ 0) 0 0 (τ - 0) := hgron
    rw [hzero] at hgron'
    linarith
  have hΨ0_lb : 1 / (K.card : ℝ) ≤ Ψ 0 := by
    refine Finset.le_inf' hℱ_ne _ fun I hI ↦ ?_
    obtain ⟨hIK_mem, hI_ne⟩ := Finset.mem_filter.mp hI
    have hIK : I ⊆ K := Finset.mem_powerset.mp hIK_mem
    have hpow : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (K.card - I.card) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hsum0 : ∑ i ∈ I, q 0 i = (I.card : ℝ) / K.card := by
      calc ∑ i ∈ I, q 0 i = ∑ _i ∈ I, ((1 : ℝ) / K.card) :=
            Finset.sum_congr rfl fun i hi ↦ hq0 i (hIK hi)
        _ = (I.card : ℝ) / K.card := by simp [div_eq_mul_inv]
    have hI_ge_one : (1 : ℝ) ≤ I.card := by exact_mod_cast hI_ne.card_pos
    have hcard_pos : (0 : ℝ) < K.card := by exact_mod_cast hK.card_pos
    have hfrac : 1 / (K.card : ℝ) ≤ ∑ i ∈ I, q 0 i := by
      rw [hsum0]
      exact div_le_div_of_nonneg_right hI_ge_one hcard_pos.le
    dsimp [fI]
    calc 1 / (K.card : ℝ) = 1 * (1 / (K.card : ℝ)) := (one_mul _).symm
      _ ≤ ((N : ℝ) + 1) ^ (K.card - I.card) * ∑ i ∈ I, q 0 i :=
          mul_le_mul hpow hfrac (by positivity) (by positivity)
  have hmem_sing : ({u} : Finset (Fin N)) ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu), Finset.singleton_nonempty u⟩
  have hΨτ_ub : Ψ τ ≤ ((N : ℝ) + 1) ^ (K.card - 1) * q τ u := by
    have hle := Finset.inf'_le (fun I ↦ fI I τ) hmem_sing
    simpa [fI] using hle
  have hK_le_N : (K.card : ℝ) ≤ N := by
    calc (K.card : ℝ) ≤ (Fintype.card (Fin N) : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ K)
      _ = N := by simp
  have hpow_le : ((N : ℝ) + 1) ^ (K.card - 1) ≤ ((N : ℝ) + 1) ^ N :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
      ((Nat.sub_le _ _).trans (by simpa using Finset.card_le_univ K))
  have hK_pos : (0 : ℝ) < K.card := mod_cast hK.card_pos
  have hden_pos : 0 < (K.card : ℝ) * ((N : ℝ) + 1) ^ (K.card - 1) := by positivity
  have hden_le : (K.card : ℝ) * ((N : ℝ) + 1) ^ (K.card - 1) ≤ (N : ℝ) * ((N : ℝ) + 1) ^ N :=
    mul_le_mul hK_le_N hpow_le (by positivity) (Nat.cast_nonneg N)
  have hlb_step : 1 / ((K.card : ℝ) * ((N : ℝ) + 1) ^ (K.card - 1)) ≤ q τ u := by
    rw [div_le_iff₀' hden_pos]
    calc (1 : ℝ) = (K.card : ℝ) * (1 / (K.card : ℝ)) := by field_simp [hK_pos.ne']
      _ ≤ (K.card : ℝ) * Ψ τ := by gcongr; linarith
      _ ≤ (K.card : ℝ) * (((N : ℝ) + 1) ^ (K.card - 1) * q τ u) := by gcongr
      _ = ((K.card : ℝ) * ((N : ℝ) + 1) ^ (K.card - 1)) * q τ u := by ring
  exact (div_le_div_of_nonneg_left zero_le_one hden_pos hden_le).trans hlb_step

/-- Existence of backward-in-time nonnegative unit-sum adjoint weights $p \colon [a, b] \to
K \to \mathbb{R}$ bounded uniformly below by $\frac{1}{N (N + 1)^N}$ and satisfying the exact
cross-boundary weighted opinion balance identity on $[a, b]$ for any $K \subseteq S$. -/
public theorem exists_adjointWeights_and_balance {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    {S K : Finset (Fin N)} (hK : K.Nonempty) (hKS : K ⊆ S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ p : ℝ → Fin N → ℝ,
      (∀ t ∈ Set.Icc a b, ∑ i ∈ K, p t i = 1) ∧
      (∀ t ∈ Set.Icc a b, ∀ i ∈ K,
        1 / ((N : ℝ) * ((N : ℝ) + 1) ^ N) ≤ p t i ∧ p t i ≤ 1) ∧
      (∀ i ∈ K, ContinuousOn (fun t ↦ p t i) (Set.Icc a b)) ∧
      (∑ i ∈ K, (p b i * x b i - p a i * x a i) =
        ∫ t in a..b, ∑ i ∈ K, (p t i / degree (w t) i) *
          ((∑ j ∈ S \ K, w t i j * φ (x t j - x t i) * (x t j - x t i)) +
           ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i))) := by
  obtain ⟨q, hq0, hqd, hqnn, hqsum, _⟩ := adjoint_global_exists hstd htraj hw_symm K hK ha hab
  have hqlb := adjoint_harnack_lower_bound hstd htraj hw_symm K hK ha hab
    (fun u hu ↦ by rw [hq0 u]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h) hqd hqnn
  let p : ℝ → Fin N → ℝ := fun t u ↦ q (b - t) u
  have hp_sum : ∀ t ∈ Set.Icc a b, ∑ i ∈ K, p t i = 1 := fun t ht ↦
    hqsum (b - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hp_bd : ∀ t ∈ Set.Icc a b, ∀ i ∈ K,
      1 / ((N : ℝ) * ((N : ℝ) + 1) ^ N) ≤ p t i ∧ p t i ≤ 1 := by
    intro t ht i hi
    have hτ : b - t ∈ Set.Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    refine ⟨hqlb (b - t) hτ i hi, ?_⟩
    calc q (b - t) i ≤ ∑ u ∈ K, q (b - t) u :=
          Finset.single_le_sum (fun u hu ↦ hqnn (b - t) hτ u hu) hi
      _ = 1 := hqsum (b - t) hτ
  have hmaps : Set.MapsTo (fun t ↦ b - t) (Set.Icc a b) (Set.Icc 0 (b - a)) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hp_deriv : ∀ t ∈ Set.Icc a b, ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ p s i)
        (-adjointVF φ x w K a b (b - t) (p t) i) (Set.Icc a b) t := by
    intro t ht i
    have hsub : HasDerivWithinAt (fun s ↦ b - s) (-1) (Set.Icc a b) t :=
      ((hasDerivAt_id t).const_sub b).hasDerivWithinAt
    have hq_i : HasDerivWithinAt (fun τ ↦ q τ i)
        (adjointVF φ x w K a b (b - t) (q (b - t)) i) (Set.Icc 0 (b - a)) (b - t) :=
      hasDerivWithinAt_coord (hqd (b - t) (hmaps ht)) i
    have hcomp := hq_i.comp t hsub hmaps
    simpa [p, mul_neg_one, Function.comp_def] using hcomp
  let F : ℝ → ℝ := fun t ↦ ∑ i ∈ K, p t i * x t i
  let G : ℝ → ℝ := fun t ↦ ∑ i ∈ K, (p t i / degree (w t) i) *
    ((∑ j ∈ S \ K, w t i j * φ (x t j - x t i) * (x t j - x t i)) +
     ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i))
  have hF_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F (G t) (Set.Icc a b) t := by
    intro t ht
    have hτ : b - t ∈ Set.Icc 0 (b - a) := hmaps ht
    have htime : adjointTime a b (b - t) = t := by
      rw [adjointTime_eq_sub hτ]; ring
    have ht0 : 0 ≤ t := ha.trans ht.1
    have hterm : ∀ i ∈ K, HasDerivWithinAt (fun s ↦ p s i * x s i)
        ((-adjointVF φ x w K a b (b - t) (p t) i) * x t i +
          p t i * ((1 / degree (w t) i) *
            ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i))) (Set.Icc a b) t :=
      fun i _ ↦ (hp_deriv t ht i).mul (htraj.hasDerivAt_opinion_sum_univ ht0 i).hasDerivWithinAt
    have hsum := hasDerivWithinAt_sum K (fun i s ↦ p s i * x s i)
      (fun i s ↦ (-adjointVF φ x w K a b (b - s) (p s) i) * x s i +
        p s i * ((1 / degree (w s) i) *
          ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i)))
      (Set.Icc a b) t hterm
    have halg : ∑ i ∈ K, ((-adjointVF φ x w K a b (b - t) (p t) i) * x t i +
          p t i * ((1 / degree (w t) i) *
            ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i))) = G t := by
      have hterm1 : ∑ i ∈ K, (-adjointVF φ x w K a b (b - t) (p t) i) * x t i =
          -∑ i ∈ K, (p t i / degree (w t) i) *
            ∑ j ∈ K, w t i j * φ (x t j - x t i) * (x t j - x t i) := by
        have hrew1 : ∀ i ∈ K, (-adjointVF φ x w K a b (b - t) (p t) i) * x t i =
            -(∑ j ∈ K, adjointRate φ x w a b (b - t) i j *
              (p t j / degree (w t) j - p t i / degree (w t) i) * x t i) := by
          intro i hi
          rw [adjointVF_def]
          simp only [hi, ↓reduceIte, htime, neg_mul, Finset.sum_mul]
        rw [Finset.sum_congr rfl hrew1, Finset.sum_neg_distrib]
        congr 1
        have hswap : ∑ i ∈ K, ∑ j ∈ K, adjointRate φ x w a b (b - t) i j *
            (p t j / degree (w t) j) * x t i =
            ∑ i ∈ K, ∑ j ∈ K, adjointRate φ x w a b (b - t) i j *
              (p t i / degree (w t) i) * x t j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [adjointRate_symm hstd htraj hw_symm ha hab (b - t) i j]
        have hsplit1 : ∑ i ∈ K, ∑ j ∈ K, adjointRate φ x w a b (b - t) i j *
            (p t j / degree (w t) j - p t i / degree (w t) i) * x t i =
            (∑ i ∈ K, ∑ j ∈ K, adjointRate φ x w a b (b - t) i j *
              (p t j / degree (w t) j) * x t i) -
            ∑ i ∈ K, ∑ j ∈ K, adjointRate φ x w a b (b - t) i j *
              (p t i / degree (w t) i) * x t i := by
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
        rw [hsplit1, hswap, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [adjointRate_def, htime]
        ring
      have hterm2 : ∑ i ∈ K, p t i * ((1 / degree (w t) i) *
            ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)) =
          (∑ i ∈ K, (p t i / degree (w t) i) *
            ∑ j ∈ K, w t i j * φ (x t j - x t i) * (x t j - x t i)) + G t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsplit_univ : ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i) =
            (∑ j ∈ S, w t i j * φ (x t j - x t i) * (x t j - x t i)) +
            ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i) := by
          rw [← Finset.sum_add_sum_compl S]
        have hsplit_S : ∑ j ∈ S, w t i j * φ (x t j - x t i) * (x t j - x t i) =
            (∑ j ∈ K, w t i j * φ (x t j - x t i) * (x t j - x t i)) +
            ∑ j ∈ S \ K, w t i j * φ (x t j - x t i) * (x t j - x t i) := by
          rw [← Finset.sum_sdiff (s₁ := K) (s₂ := S) hKS, add_comm]
        rw [hsplit_univ, hsplit_S]
        ring
      rw [Finset.sum_add_distrib, hterm1, hterm2]
      ring
    simpa only [F, halg] using hsum
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun t ht ↦ (hF_deriv t ht).continuousWithinAt
  have hp_cont : ∀ i ∈ K, ContinuousOn (fun t ↦ p t i) (Set.Icc a b) :=
    fun i _ t ht ↦ (hp_deriv t ht i).continuousWithinAt
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    obtain ⟨Lφ, hLφ⟩ := hstd.phi_lipschitz
    have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
    have hx_cont : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) (Set.Icc a b) :=
      fun i ↦ (htraj.continuousOn_opinion i).mono fun _ h ↦ ha.trans h.1
    have hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Set.Icc a b) :=
      fun i j ↦ (htraj.continuousOn_weight i j).mono fun _ h ↦ ha.trans h.1
    have hdeg_cont : ∀ i : Fin N, ContinuousOn (fun t ↦ degree (w t) i) (Set.Icc a b) :=
      fun i ↦ by
        have heq : (fun t ↦ degree (w t) i) = fun t ↦ ∑ j : Fin N, w t i j := by
          ext t; rw [degree_eq_sum]
        rw [heq]
        exact continuousOn_sum Finset.univ _ _ fun j _ ↦ hw_cont i j
    have hdeg_ne : ∀ i : Fin N, ∀ t ∈ Set.Icc a b, degree (w t) i ≠ 0 := fun i t ht ↦
      ne_of_gt (degree_pos (htraj.weight_mem_box t (ha.trans ht.1))
        (htraj.diag_eq_one t (ha.trans ht.1)) i)
    refine continuousOn_sum K _ _ fun i hi ↦ ?_
    have hφ_edge : ∀ j : Fin N, ContinuousOn (fun t ↦ φ (x t j - x t i)) (Set.Icc a b) :=
      fun j ↦ hφ_cont.comp ((hx_cont j).sub (hx_cont i))
        fun t ht ↦ htraj.opinion_diff_mem_Icc (ha.trans ht.1) i j
    have hpair : ∀ j : Fin N, ContinuousOn
        (fun t ↦ w t i j * φ (x t j - x t i) * (x t j - x t i)) (Set.Icc a b) := fun j ↦
      ((hw_cont i j).mul (hφ_edge j)).mul ((hx_cont j).sub (hx_cont i))
    exact ((hp_cont i hi).div (hdeg_cont i) (hdeg_ne i)).mul
      ((continuousOn_sum (S \ K) _ _ fun j _ ↦ hpair j).add
        (continuousOn_sum Sᶜ _ _ fun q _ ↦ hpair q))
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hF_cont
    (fun t ht ↦ (hF_deriv t ⟨ht.1.le, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_Ioi_of_Icc ht.1.le ht.2))
    (hG_cont.intervalIntegrable_of_Icc hab)
  refine ⟨p, hp_sum, hp_bd, hp_cont, ?_⟩
  have hF_sub : ∑ i ∈ K, (p b i * x b i - p a i * x a i) = F b - F a := by
    simp only [F, Finset.sum_sub_distrib]
  rw [hF_sub, ← hint]

/-- Quantitative Harnack cross-boundary weight-integral bound on $[a, b]$: whenever $S \setminus K$
maintains a uniform opinion gap `gap > 0` above $K$, the integrated cross-boundary edge weights
between $K$ and $S \setminus K$ are controlled by the endpoint spread and external dissipation. -/
public theorem adjoint_cross_weight_integral_le {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    {S K : Finset (Fin N)} (hK : K.Nonempty) (hKS : K ⊆ S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {gap M_lo M_hi : ℝ} (hgap_pos : 0 < gap)
    (hgap : ∀ t ∈ Set.Icc a b, ∀ i ∈ K, ∀ j ∈ S \ K, gap ≤ x t j - x t i)
    (hlo : ∀ i ∈ K, M_lo ≤ x a i) (hhi : ∀ i ∈ K, x b i ≤ M_hi) :
    ((1 / ((N : ℝ) * ((N : ℝ) + 1) ^ N)) * c * gap / (N : ℝ)) *
      (∫ t in a..b, ∑ i ∈ K, ∑ j ∈ S \ K, w t i j) ≤
      (M_hi - M_lo) + ∫ t in a..b, 2 * ∑ i ∈ S, ∑ q ∈ Sᶜ, w t i q := by
  obtain ⟨p, hp_sum, hp_bd, hp_cont, hbal⟩ :=
    exists_adjointWeights_and_balance hstd htraj hw_symm hK hKS ha hab
  let αN : ℝ := 1 / ((N : ℝ) * ((N : ℝ) + 1) ^ N)
  have hαN_pos : 0 < αN := by
    obtain ⟨i₀, _⟩ := hK
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i₀)
    positivity
  let R : ℝ → ℝ := fun t ↦ 2 * ∑ i ∈ S, ∑ q ∈ Sᶜ, w t i q
  let W : ℝ → ℝ := fun t ↦ ∑ i ∈ K, ∑ j ∈ S \ K, w t i j
  let G₁ : ℝ → ℝ := fun t ↦ ∑ i ∈ K, (p t i / degree (w t) i) *
    ∑ j ∈ S \ K, w t i j * φ (x t j - x t i) * (x t j - x t i)
  let G₂ : ℝ → ℝ := fun t ↦ ∑ i ∈ K, (p t i / degree (w t) i) *
    ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i)
  have hLHS : ∑ i ∈ K, (p b i * x b i - p a i * x a i) ≤ M_hi - M_lo := by
    have hb_le : ∑ i ∈ K, p b i * x b i ≤ M_hi := by
      calc ∑ i ∈ K, p b i * x b i ≤ ∑ i ∈ K, p b i * M_hi := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul_of_nonneg_left (hhi i hi)
              (by linarith [(hp_bd b ⟨hab, le_rfl⟩ i hi).1])
        _ = (∑ i ∈ K, p b i) * M_hi := (Finset.sum_mul _ _ _).symm
        _ = M_hi := by rw [hp_sum b ⟨hab, le_rfl⟩, one_mul]
    have ha_ge : M_lo ≤ ∑ i ∈ K, p a i * x a i := by
      calc M_lo = (∑ i ∈ K, p a i) * M_lo := by rw [hp_sum a ⟨le_rfl, hab⟩, one_mul]
        _ = ∑ i ∈ K, p a i * M_lo := Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ K, p a i * x a i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul_of_nonneg_left (hlo i hi)
              (by linarith [(hp_bd a ⟨le_rfl, hab⟩ i hi).1])
    rw [Finset.sum_sub_distrib]
    linarith
  have hG₁_lb : ∀ t ∈ Set.Icc a b, (αN * c * gap / (N : ℝ)) * W t ≤ G₁ t := by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    dsimp [G₁, W]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hp_lb : αN ≤ p t i := (hp_bd t ht i hi).1
    have hdeg_le : degree (w t) i ≤ (N : ℝ) := degree_le_card (htraj.weight_mem_box t ht0) i
    have hdeg_pos : 0 < degree (w t) i :=
      degree_pos (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) i
    have hcoef : αN / (N : ℝ) ≤ p t i / degree (w t) i :=
      div_le_div₀ (by linarith) hp_lb hdeg_pos hdeg_le
    have hw_nn : 0 ≤ w t i j := (htraj.weight_mem_box t ht0 i j).1
    have hφ_lb : c ≤ φ (x t j - x t i) :=
      (hφ _ (htraj.opinion_diff_mem_Icc ht0 i j)).le
    have hterm : c * gap * w t i j ≤ w t i j * φ (x t j - x t i) * (x t j - x t i) := by
      calc c * gap * w t i j = w t i j * c * gap := by ring
        _ ≤ w t i j * φ (x t j - x t i) * (x t j - x t i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφ_lb hw_nn) (hgap t ht i hi j hj)
              hgap_pos.le (mul_nonneg hw_nn (le_trans hc.le hφ_lb))
    calc (αN * c * gap / (N : ℝ)) * w t i j
        = (αN / (N : ℝ)) * (c * gap * w t i j) := by ring
      _ ≤ (p t i / degree (w t) i) * (w t i j * φ (x t j - x t i) * (x t j - x t i)) :=
          mul_le_mul hcoef hterm (by positivity) (div_nonneg (by linarith) hdeg_pos.le)
  have hG₂_lb : ∀ t ∈ Set.Icc a b, -R t ≤ G₂ t := by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    dsimp [G₂]
    have habs : |∑ i ∈ K, (p t i / degree (w t) i) *
        ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i)| ≤ R t := by
      calc |∑ i ∈ K, (p t i / degree (w t) i) *
              ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i)|
          ≤ ∑ i ∈ K, |(p t i / degree (w t) i) *
              ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ K, 2 * ∑ q ∈ Sᶜ, w t i q := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hdeg_ge : 1 ≤ degree (w t) i :=
              degree_ge_one (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) i
            have hdeg_pos : 0 < degree (w t) i := by linarith
            have hp_le : p t i ≤ 1 := (hp_bd t ht i hi).2
            have hp_nn : 0 ≤ p t i := by linarith [(hp_bd t ht i hi).1]
            have hfrac : p t i / degree (w t) i ≤ 1 := by rw [div_le_one hdeg_pos]; linarith
            rw [abs_mul, abs_of_nonneg (div_nonneg hp_nn hdeg_pos.le)]
            calc (p t i / degree (w t) i) *
                  |∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i)|
                ≤ 1 * ∑ q ∈ Sᶜ, |w t i q * φ (x t q - x t i) * (x t q - x t i)| :=
                  mul_le_mul hfrac (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
              _ ≤ ∑ q ∈ Sᶜ, 2 * w t i q := by
                  rw [one_mul]
                  refine Finset.sum_le_sum fun q _ ↦ ?_
                  have hw := htraj.weight_mem_box t ht0 i q
                  have hφr := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht0 i q)
                  have hd := htraj.opinion_diff_mem_Icc ht0 i q
                  rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφr.1]
                  have hdiff : |x t q - x t i| ≤ 2 := abs_le.mpr ⟨hd.1, hd.2⟩
                  calc w t i q * φ (x t q - x t i) * |x t q - x t i|
                      ≤ (w t i q * 1) * 2 :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hφr.2 hw.1) hdiff (abs_nonneg _)
                          (mul_nonneg hw.1 zero_le_one)
                    _ = 2 * w t i q := by ring
              _ = 2 * ∑ q ∈ Sᶜ, w t i q := by rw [← Finset.mul_sum]
        _ ≤ R t := by
            dsimp [R]
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hKS
              fun i _ _ ↦ Finset.sum_nonneg fun q _ ↦ (htraj.weight_mem_box t ht0 i q).1)
              zero_le_two
    linarith [(abs_le.mp habs).1]
  obtain ⟨Lφ, hLφ⟩ := hstd.phi_lipschitz
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
  have hx_cont : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) (Set.Icc a b) :=
    fun i ↦ (htraj.continuousOn_opinion i).mono fun _ h ↦ ha.trans h.1
  have hw_cont : ∀ i j : Fin N, ContinuousOn (fun t ↦ w t i j) (Set.Icc a b) :=
    fun i j ↦ (htraj.continuousOn_weight i j).mono fun _ h ↦ ha.trans h.1
  have hdeg_cont : ∀ i : Fin N, ContinuousOn (fun t ↦ degree (w t) i) (Set.Icc a b) := fun i ↦ by
    have heq : (fun t ↦ degree (w t) i) = fun t ↦ ∑ j : Fin N, w t i j := by
      ext t; rw [degree_eq_sum]
    rw [heq]
    exact continuousOn_sum Finset.univ _ _ fun j _ ↦ hw_cont i j
  have hdeg_ne : ∀ i : Fin N, ∀ t ∈ Set.Icc a b, degree (w t) i ≠ 0 := fun i t ht ↦
    ne_of_gt (degree_pos (htraj.weight_mem_box t (ha.trans ht.1))
      (htraj.diag_eq_one t (ha.trans ht.1)) i)
  have hpair : ∀ i j : Fin N, ContinuousOn
      (fun t ↦ w t i j * φ (x t j - x t i) * (x t j - x t i)) (Set.Icc a b) := fun i j ↦
    ((hw_cont i j).mul (hφ_cont.comp ((hx_cont j).sub (hx_cont i))
      fun t ht ↦ htraj.opinion_diff_mem_Icc (ha.trans ht.1) i j)).mul
      ((hx_cont j).sub (hx_cont i))
  have hG₁_cont : ContinuousOn G₁ (Set.Icc a b) := continuousOn_sum K _ _ fun i hi ↦
    ((hp_cont i hi).div (hdeg_cont i) (hdeg_ne i)).mul
      (continuousOn_sum (S \ K) _ _ fun j _ ↦ hpair i j)
  have hG₂_cont : ContinuousOn G₂ (Set.Icc a b) := continuousOn_sum K _ _ fun i hi ↦
    ((hp_cont i hi).div (hdeg_cont i) (hdeg_ne i)).mul
      (continuousOn_sum Sᶜ _ _ fun q _ ↦ hpair i q)
  have hW_cont : ContinuousOn W (Set.Icc a b) :=
    continuousOn_sum K _ _ fun i _ ↦ continuousOn_sum (S \ K) _ _ fun j _ ↦ hw_cont i j
  have hR_cont : ContinuousOn R (Set.Icc a b) :=
    continuousOn_const.mul (continuousOn_sum S _ _ fun i _ ↦
      continuousOn_sum Sᶜ _ _ fun q _ ↦ hw_cont i q)
  have hsum_eq : (fun t ↦ ∑ i ∈ K, (p t i / degree (w t) i) *
      ((∑ j ∈ S \ K, w t i j * φ (x t j - x t i) * (x t j - x t i)) +
       ∑ q ∈ Sᶜ, w t i q * φ (x t q - x t i) * (x t q - x t i))) = fun t ↦ G₁ t + G₂ t := by
    ext t
    dsimp [G₁, G₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_eq, intervalIntegral.integral_add (hG₁_cont.intervalIntegrable_of_Icc hab)
    (hG₂_cont.intervalIntegrable_of_Icc hab)] at hbal
  have h1 : (αN * c * gap / (N : ℝ)) * ∫ t in a..b, W t ≤ ∫ t in a..b, G₁ t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab
      ((continuousOn_const.mul hW_cont).intervalIntegrable_of_Icc hab)
      (hG₁_cont.intervalIntegrable_of_Icc hab) hG₁_lb
  have h2 : -∫ t in a..b, R t ≤ ∫ t in a..b, G₂ t := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hab
      (hR_cont.neg.intervalIntegrable_of_Icc hab)
      (hG₂_cont.intervalIntegrable_of_Icc hab) hG₂_lb
  linarith

end

end Papers.arxiv_2602_03738
