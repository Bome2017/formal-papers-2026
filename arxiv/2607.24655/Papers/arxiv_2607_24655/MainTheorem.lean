module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fornal, Yu-Chen Sun, "On the problem of
   large gcd for disjoint residue classes", arXiv:2607.24655, https://arxiv.org/abs/2607.24655.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.DisjointCongruence
public import Papers.arxiv_2607_24655.Defs
public import Papers.arxiv_2607_24655.SieveMultiMoment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2607_24655.SievePartition
import Papers.arxiv_2607_24655.WeightedEstimate

/-!
# Main Theorems: Large GCD Lower Bound and Disjoint Moduli Corollaries

This module completes the formalization of Jan Fornal and Yu-Chen Sun's paper
*On the problem of large gcd for disjoint residue classes* (`arXiv:2607.24655`):

- `Papers.arxiv_2607_24655.card_sievePartition_le_one_add`: asymptotic
  `exp((1 + o(1)) (log log d)^{5/2})` partition class-count bound.
- `Papers.arxiv_2607_24655.gcd_lower_bound`: unconditional lower bound
  `max_{i < j} gcd(m_i, m_j) ≫ k * exp(-(2 + o(1)) * sqrt(log k / log log k))`.
- `Papers.arxiv_2607_24655.gcd_lower_bound_rpow`: subpolynomial corollary
  `max_{i < j} gcd(m_i, m_j) ≥ k ^ (1 - o(1))`.
- `Papers.arxiv_2607_24655.disjoint_moduli_gcd_corollary`: unconditional corollary for any
  family `Q_x ⊆ [1, x] ∩ ℕ` of disjoint moduli of size `x * L(x) ^ (-1 + o(1))`, producing
  distinct `q = g * u`, `q' = g * v` with `gcd(u, v) = 1`, `g ≥ x * L(x) ^ (-1 + o(1))`, and
  `max u v ≤ L(x) ^ (1 + o(1))`.
- `Papers.arxiv_2607_24655.exists_extremal_disjoint_moduli_family` and
  `Papers.arxiv_2607_24655.disjoint_moduli_extremal_corollary`: specialization to extremal
  families with `|Q_x| = f(x)` conditional on `Int.CongruenceClass.ErdosSteinAsymptoticConjecture`.

## Source correspondence

From `final_draft.tex` (`arXiv:2607.24655`, 2026-07-27 source):
- Theorem 1.1: `gcd_lower_bound`, `gcd_lower_bound_rpow`.
- Section 1 Corollary: `disjoint_moduli_gcd_corollary`, `exists_extremal_disjoint_moduli_family`,
  `disjoint_moduli_extremal_corollary`.
- Section 3 class-count lemma (`\eqref{eq:multiscale-class}`): `card_sievePartition_le_one_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24655

open Filter
open scoped Topology

section ElementaryMonotonicity

private lemma div_log_le_div_log {u₁ u₂ : ℝ} (hu₁ : Real.exp 1 ≤ u₁) (hle : u₁ ≤ u₂) :
    u₁ / Real.log u₁ ≤ u₂ / Real.log u₂ := by
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le (Real.exp_pos 1) hu₁
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hle
  have hlog₁ : 1 ≤ Real.log u₁ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu₁
  have hlog₂ : 1 ≤ Real.log u₂ := le_trans hlog₁ (Real.log_le_log hu₁_pos hle)
  have hlog_div : Real.log (u₂ / u₁) ≤ u₂ / u₁ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu₂_pos hu₁_pos)
  have hmul_div : u₁ * Real.log (u₂ / u₁) ≤ u₂ - u₁ := by
    have h := mul_le_mul_of_nonneg_left hlog_div hu₁_pos.le
    have heq : u₁ * (u₂ / u₁ - 1) = u₂ - u₁ := by
      field_simp [hu₁_pos.ne']
    exact h.trans_eq heq
  have hlog_eq : Real.log u₂ = Real.log u₁ + Real.log (u₂ / u₁) := by
    rw [Real.log_div hu₂_pos.ne' hu₁_pos.ne']
    ring
  have hdiff : u₂ - u₁ ≤ (u₂ - u₁) * Real.log u₁ :=
    le_mul_of_one_le_right (sub_nonneg.mpr hle) hlog₁
  have hcross : u₁ * Real.log u₂ ≤ u₂ * Real.log u₁ := by
    calc
      u₁ * Real.log u₂ = u₁ * Real.log u₁ + u₁ * Real.log (u₂ / u₁) := by
        rw [hlog_eq, mul_add]
      _ ≤ u₁ * Real.log u₁ + (u₂ - u₁) := add_le_add_right hmul_div _
      _ ≤ u₁ * Real.log u₁ + (u₂ - u₁) * Real.log u₁ := add_le_add_right hdiff _
      _ = u₂ * Real.log u₁ := by ring
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr hcross

private lemma sqrt_log_div_log_log_mono {x₁ x₂ : ℝ} (hx₁ : Real.exp (Real.exp 1) ≤ x₁)
    (hle : x₁ ≤ x₂) :
    Real.sqrt (Real.log x₁ / Real.log (Real.log x₁)) ≤
      Real.sqrt (Real.log x₂ / Real.log (Real.log x₂)) := by
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (Real.exp_pos _) hx₁
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hle
  have hlog₁ : Real.exp 1 ≤ Real.log x₁ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx₁
  have hlog_le : Real.log x₁ ≤ Real.log x₂ := Real.log_le_log hx₁_pos hle
  exact Real.sqrt_le_sqrt (div_log_le_div_log hlog₁ hlog_le)

private lemma tendsto_log_log_div_sqrt_atTop :
    Tendsto (fun d : ℕ ↦ Real.log (Real.log d) / Real.sqrt (Real.log d / Real.log (Real.log d)))
      atTop (𝓝 0) := by
  have hu_atTop : Tendsto (fun d : ℕ ↦ Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_expr : ∀ᶠ u : ℝ in atTop,
      u ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) = u / Real.sqrt (Real.exp u / u) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hsqrt_exp : Real.sqrt (Real.exp u) = Real.exp ((1 / 2 : ℝ) * u) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1
      ring
    rw [Real.sqrt_div (Real.exp_pos u).le, hsqrt_exp, Real.sqrt_eq_rpow, div_div_eq_mul_div,
      eq_div_iff (Real.exp_pos _).ne']
    have hpow : u ^ (3 / 2 : ℝ) = u * u ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one]
    have hexp1 : Real.exp (-(1 / 2 : ℝ) * u) * Real.exp ((1 / 2 : ℝ) * u) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      u ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) * Real.exp ((1 / 2 : ℝ) * u)
          = (u * u ^ (1 / 2 : ℝ)) * (Real.exp (-(1 / 2 : ℝ) * u) * Real.exp ((1 / 2 : ℝ) * u)) :=
        by rw [hpow]; ring
      _ = u * u ^ (1 / 2 : ℝ) := by rw [hexp1, mul_one]
  have hlim : Tendsto (fun u : ℝ ↦ u / Real.sqrt (Real.exp u / u)) atTop (𝓝 0) :=
    Tendsto.congr' h_expr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) (1 / 2)
      (by norm_num))
  refine (hlim.comp hu_atTop).congr' ?_
  filter_upwards [hu_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with d hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := by
    by_contra hle
    have h0 : Real.log (d : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Real.log_natCast_nonneg d)
    rw [h0, Real.log_zero] at hd
    linarith
  simp only [Function.comp_apply, Real.exp_log hlogd_pos]

private lemma tendsto_sSup_tail_zero {δ : ℕ → ℝ} (hnn : ∀ m : ℕ, 0 ≤ δ m)
    (htend : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ sSup (δ '' Set.Ici N)) atTop (𝓝 0) := by
  have hbdd_global : ∃ B : ℝ, ∀ m : ℕ, δ m ≤ B := by
    rcases (htend.eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))).exists_forall_of_atTop
      with ⟨M, hM⟩
    let S := (Finset.range M).image δ
    refine ⟨max 1 (if h : S.Nonempty then S.max' h else 0), fun m ↦ ?_⟩
    by_cases hm : m < M
    · have hmS : δ m ∈ S := Finset.mem_image_of_mem δ (Finset.mem_range.mpr hm)
      split_ifs with hne
      · exact le_trans (Finset.le_max' S _ hmS) (le_max_right _ _)
      · exact absurd ⟨δ m, hmS⟩ hne
    · exact le_trans (hM m (not_lt.mp hm)) (le_max_left _ _)
  rcases hbdd_global with ⟨B, hB⟩
  rw [Metric.tendsto_atTop]
  intro r hr
  rcases (htend.eventually
        (eventually_lt_nhds (by linarith : (0 : ℝ) < r / 2))).exists_forall_of_atTop
    with ⟨M, hM⟩
  refine ⟨M, fun N hN ↦ ?_⟩
  have hne : (δ '' Set.Ici N).Nonempty := ⟨δ N, Set.mem_image_of_mem δ (Set.mem_Ici.mpr le_rfl)⟩
  have hbdd : BddAbove (δ '' Set.Ici N) := ⟨B, by rintro y ⟨m, _, rfl⟩; exact hB m⟩
  have hle_half : sSup (δ '' Set.Ici N) ≤ r / 2 :=
    csSup_le hne (by rintro y ⟨m, hm, rfl⟩; exact (hM m (le_trans hN hm)).le)
  have hnonneg : 0 ≤ sSup (δ '' Set.Ici N) :=
    le_trans (hnn N) (le_csSup hbdd (Set.mem_image_of_mem δ (Set.mem_Ici.mpr le_rfl)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

private lemma bddAbove_image_Ici_of_tendsto {δ : ℕ → ℝ} (htend : Tendsto δ atTop (𝓝 0))
    (N : ℕ) : BddAbove (δ '' Set.Ici N) := by
  rcases (htend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))).exists_forall_of_atTop
    with ⟨M, hM⟩
  let S := (Finset.range M).image δ
  refine ⟨max 1 (if h : S.Nonempty then S.max' h else 0), ?_⟩
  rintro _ ⟨m, _, rfl⟩
  by_cases hm : m < M
  · have hmS : δ m ∈ S := Finset.mem_image_of_mem δ (Finset.mem_range.mpr hm)
    split_ifs with hne
    · exact le_trans (Finset.le_max' S _ hmS) (le_max_right _ _)
    · exact absurd ⟨δ m, hmS⟩ hne
  · exact le_trans (hM m (not_lt.mp hm)) (le_max_left _ _)

end ElementaryMonotonicity

section SectionThreeComplement

/-- Asymptotic `(1 + o(1))` form of the partition class count bound (`card_sievePartition_le`). -/
theorem card_sievePartition_le_one_add :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ((sievePartition d).card : ℝ) ≤
        Real.exp ((1 + ε d) * (Real.log (Real.log d)) ^ (5 / 2 : ℝ)) := by
  let ε : ℕ → ℝ := fun d ↦ (Real.log (Real.log d)) ^ (-(1 / 2 : ℝ))
  have hu_atTop : Tendsto (fun d : ℕ ↦ Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨ε, (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hu_atTop, ?_⟩
  filter_upwards [card_sievePartition_le, hu_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with d hcard hu
  have hexp :
      (Real.log (Real.log d)) ^ 2 + (Real.log (Real.log d)) ^ (5 / 2 : ℝ) =
        (1 + ε d) * (Real.log (Real.log d)) ^ (5 / 2 : ℝ) := by
    dsimp only [ε]
    rw [add_mul, one_mul, add_comm, ← Real.rpow_add hu,
      show -(1 / 2 : ℝ) + 5 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← Real.exp_add, hexp] at hcard
  exact hcard

end SectionThreeComplement

section MainTheoremProof

private lemma card_le_poly_maxPairwiseGcd {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hk : 2 ≤ k) (hpos : ∀ i : Fin k, 0 < (f i).modulus)
    (hdisj : Pairwise fun i j ↦ (f i).Disjoint (f j)) :
    (k : ℝ) ≤ (10 / Real.log 2) * (maxPairwiseGcd f : ℝ) ^ 2 * Real.log (maxPairwiseGcd f : ℝ) := by
  set d := maxPairwiseGcd f
  have hd2 : 2 ≤ d := two_le_maxPairwiseGcd hk hpos hdisj
  have hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d :=
    fun v₁ v₂ hne ↦ gcd_le_maxPairwiseGcd f hne
  let I : Finset ℕ := Finset.Icc 1 d
  let C : ℕ → Finset ℕ := fun m ↦ {m}
  have hpw : (I : Set ℕ).PairwiseDisjoint C := fun x _ y _ hne ↦ by
    simpa [C] using hne
  have hcov : I.biUnion C = Finset.Icc 1 d := by
    ext m
    simp [I, C]
  have hsumk : ∑ m ∈ I, partitionKi f d (C m) = (k : ℝ) :=
    sum_partitionKi_eq_card f (by omega) I C hpw hcov
  have hterm : ∀ m ∈ I, partitionKi f d (C m) ≤ (10 / Real.log 2) * (d : ℝ) * Real.log (d : ℝ) := by
    intro m hm
    have hmIcc := Finset.mem_Icc.mp hm
    have hCi : C m ⊆ Finset.Icc 1 d := fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]
      exact hm
    have hbound := weighted_partition_bound_explicit f hpos hdisj hd2 hgcd hCi
    have hTi : partitionTi d (C m) ≤ 1 := partitionTi_singleton_le_one hmIcc.1 hmIcc.2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    calc
      partitionKi f d (C m)
          ≤ (10 / Real.log 2) * (d : ℝ) * partitionTi d (C m) * Real.log (d : ℝ) := hbound
      _ ≤ (10 / Real.log 2) * (d : ℝ) * 1 * Real.log (d : ℝ) := by gcongr
      _ = (10 / Real.log 2) * (d : ℝ) * Real.log (d : ℝ) := by ring
  calc
    (k : ℝ) = ∑ m ∈ I, partitionKi f d (C m) := hsumk.symm
    _ ≤ ∑ _m ∈ I, (10 / Real.log 2) * (d : ℝ) * Real.log (d : ℝ) := Finset.sum_le_sum hterm
    _ = (I.card : ℝ) * ((10 / Real.log 2) * (d : ℝ) * Real.log (d : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (10 / Real.log 2) * (d : ℝ) ^ 2 * Real.log (d : ℝ) := by
        have hIcard : I.card = d := by simp [I]
        rw [hIcard]
        ring

private lemma card_le_sieve_maxPairwiseGcd {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ i : Fin k, 0 < (f i).modulus)
    (hdisj : Pairwise fun i j ↦ (f i).Disjoint (f j)) {P : Finset (Finset ℕ)}
    (hP_disj : (P : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP_cov : P.biUnion id = Finset.Icc 1 (maxPairwiseGcd f))
    {e₁ e₂ : ℝ}
    (hP_card : (P.card : ℝ) < Real.exp (e₁ * Real.sqrt (Real.log (maxPairwiseGcd f : ℝ) /
      Real.log (Real.log (maxPairwiseGcd f : ℝ)))))
    (hP_Ti : ∀ C ∈ P, partitionTi (maxPairwiseGcd f) C ≤
      Real.exp ((2 + e₂) * Real.sqrt (Real.log (maxPairwiseGcd f : ℝ) /
        Real.log (Real.log (maxPairwiseGcd f : ℝ)))))
    (hd16 : 16 ≤ maxPairwiseGcd f) :
    (k : ℝ) ≤ (10 / Real.log 2) * (maxPairwiseGcd f : ℝ) *
      Real.exp ((2 + |e₁| + |e₂| +
        Real.log (Real.log (maxPairwiseGcd f : ℝ)) /
          Real.sqrt (Real.log (maxPairwiseGcd f : ℝ) /
            Real.log (Real.log (maxPairwiseGcd f : ℝ)))) *
        Real.sqrt (Real.log (maxPairwiseGcd f : ℝ) /
          Real.log (Real.log (maxPairwiseGcd f : ℝ)))) := by
  set d := maxPairwiseGcd f
  have hd2 : 2 ≤ d := by omega
  have hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d :=
    fun v₁ v₂ hne ↦ gcd_le_maxPairwiseGcd f hne
  have hsumk : ∑ C ∈ P, partitionKi f d C = (k : ℝ) :=
    sum_partitionKi_eq_card f (by omega) P id hP_disj hP_cov
  set S : ℝ := Real.sqrt (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
  have he4 : Real.exp (Real.exp 1) < 16 := by
    have he1 : Real.exp 1 < 2.75 := by
      have := Real.exp_one_lt_d9
      linarith
    have hlog16 : Real.exp 1 < Real.log 16 := by
      have h24 : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [h24, Real.log_pow, Nat.cast_ofNat]
      have hl2 := Real.log_two_gt_d9
      linarith
    exact (Real.exp_lt_exp.mpr hlog16).trans_eq (Real.exp_log (by norm_num))
  have hd_gt_ee : Real.exp (Real.exp 1) < (d : ℝ) :=
    lt_of_lt_of_le he4 (by exact_mod_cast hd16)
  have hlogd_gt_e : Real.exp 1 < Real.log (d : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hd_gt_ee
  have hllogd_gt_one : 1 < Real.log (Real.log (d : ℝ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlogd_gt_e
  have hS_pos : 0 < S :=
    Real.sqrt_pos.mpr (div_pos (lt_trans (Real.exp_pos 1) hlogd_gt_e) (by linarith))
  have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans (Real.exp_pos 1) hlogd_gt_e
  have hlogd_eq : Real.log (d : ℝ) =
      Real.exp ((Real.log (Real.log (d : ℝ)) / S) * S) := by
    rw [div_mul_cancel₀ _ hS_pos.ne', Real.exp_log hlogd_pos]
  have hterm : ∀ C ∈ P, partitionKi f d C ≤
      (10 / Real.log 2) * (d : ℝ) * Real.exp ((2 + e₂) * S) * Real.log (d : ℝ) := by
    intro C hC
    have hCIcc : C ⊆ Finset.Icc 1 d := hP_cov ▸ Finset.subset_biUnion_of_mem id hC
    have hbound := weighted_partition_bound_explicit f hpos hdisj hd2 hgcd hCIcc
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hTi := hP_Ti C hC
    calc
      partitionKi f d C ≤ (10 / Real.log 2) * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) := hbound
      _ ≤ (10 / Real.log 2) * (d : ℝ) * Real.exp ((2 + e₂) * S) * Real.log (d : ℝ) := by gcongr
  have hsum_le : (k : ℝ) ≤ (P.card : ℝ) *
      ((10 / Real.log 2) * (d : ℝ) * Real.exp ((2 + e₂) * S) * Real.log (d : ℝ)) := by
    rw [← hsumk]
    calc
      ∑ C ∈ P, partitionKi f d C ≤
          ∑ _C ∈ P, (10 / Real.log 2) * (d : ℝ) * Real.exp ((2 + e₂) * S) * Real.log (d : ℝ) :=
        Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod_nonneg : 0 ≤ (10 / Real.log 2) * (d : ℝ) * Real.exp ((2 + e₂) * S) *
      Real.log (d : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hstep1 : (k : ℝ) ≤ Real.exp (e₁ * S) *
      ((10 / Real.log 2) * (d : ℝ) * Real.exp ((2 + e₂) * S) * Real.log (d : ℝ)) :=
    hsum_le.trans (mul_le_mul_of_nonneg_right hP_card.le hprod_nonneg)
  have hlogd_le_exp : Real.exp (e₁ * S) * Real.exp ((2 + e₂) * S) * Real.log (d : ℝ) ≤
      Real.exp ((2 + |e₁| + |e₂| + Real.log (Real.log (d : ℝ)) / S) * S) := by
    conv_lhs => rw [hlogd_eq]
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have he₁ : e₁ ≤ |e₁| := le_abs_self e₁
    have he₂ : e₂ ≤ |e₂| := le_abs_self e₂
    nlinarith [hS_pos.le]
  calc
    (k : ℝ) ≤ (10 / Real.log 2) * (d : ℝ) *
        (Real.exp (e₁ * S) * Real.exp ((2 + e₂) * S) * Real.log (d : ℝ)) := by
      linarith [hstep1]
    _ ≤ (10 / Real.log 2) * (d : ℝ) *
        Real.exp ((2 + |e₁| + |e₂| + Real.log (Real.log (d : ℝ)) / S) * S) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact mul_le_mul_of_nonneg_left hlogd_le_exp (by positivity)

/-- For any family of `k ≥ 2` pairwise disjoint congruence classes `a_i (mod m_i)` with positive
moduli, `max_{i < j} gcd(m_i, m_j) ≫ k * exp(-(2 + o(1)) * sqrt(log k / log log k))`. -/
theorem gcd_lower_bound :
    ∃ c > (0 : ℝ), ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ f : Fin k → Int.CongruenceClass,
        (∀ i : Fin k, 0 < (f i).modulus) →
        Pairwise (fun i j ↦ (f i).Disjoint (f j)) →
        c * (k : ℝ) *
            Real.exp (-(2 + ε k) * Real.sqrt (Real.log k / Real.log (Real.log k))) ≤
          (maxPairwiseGcd f : ℝ) := by
  obtain ⟨ε₁, ε₂, hε₁, hε₂, hsieve⟩ := sieve_theoretic_partition
  let ε₃ : ℕ → ℝ := fun d ↦
    Real.log (Real.log d) / Real.sqrt (Real.log d / Real.log (Real.log d))
  have hε₃ : Tendsto ε₃ atTop (𝓝 0) := tendsto_log_log_div_sqrt_atTop
  let δ : ℕ → ℝ := fun d ↦ |ε₁ d| + |ε₂ d| + |ε₃ d|
  have hδ_nn : ∀ d : ℕ, 0 ≤ δ d := fun d ↦ by dsimp only [δ]; positivity
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have t1 : Tendsto (fun d ↦ |ε₁ d|) atTop (𝓝 0) := by simpa using hε₁.abs
    have t2 : Tendsto (fun d ↦ |ε₂ d|) atTop (𝓝 0) := by simpa using hε₂.abs
    have t3 : Tendsto (fun d ↦ |ε₃ d|) atTop (𝓝 0) := by simpa using hε₃.abs
    simpa [δ] using (t1.add t2).add t3
  let lowerD : ℕ → ℕ := fun k ↦ ⌊(k : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hlowerD_tend : Tendsto lowerD atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  let tailSup : ℕ → ℝ := fun N ↦ sSup (δ '' Set.Ici N)
  have htail_tend : Tendsto tailSup atTop (𝓝 0) := tendsto_sSup_tail_zero hδ_nn hδ_tend
  let ε : ℕ → ℝ := fun k ↦ tailSup (lowerD k)
  have hε_tend : Tendsto ε atTop (𝓝 0) := htail_tend.comp hlowerD_tend
  have hε_nn : ∀ k : ℕ, 0 ≤ ε k := fun k ↦ by
    dsimp only [ε, tailSup]
    exact le_trans (hδ_nn (lowerD k))
      (le_csSup (bddAbove_image_Ici_of_tendsto hδ_tend (lowerD k))
        ⟨lowerD k, Set.mem_Ici.mpr le_rfl, rfl⟩)
  rcases hsieve.exists_forall_of_atTop with ⟨D₀, hD₀⟩
  let D₁ : ℕ := max D₀ 16
  have hpoly_small : ∀ᶠ k : ℕ in atTop,
      (10 / Real.log 2) * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * Real.log ((k : ℝ) ^ (1 / 3 : ℝ)) <
        (k : ℝ) := by
    have hlog_o := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have hmul_tend : Tendsto (fun x : ℝ ↦
        (10 / Real.log 2) * (x ^ (1 / 3 : ℝ)) ^ 2 * Real.log (x ^ (1 / 3 : ℝ)) / x)
        atTop (𝓝 0) := by
      have h_id : ∀ᶠ x : ℝ in atTop,
          (10 / Real.log 2) * (x ^ (1 / 3 : ℝ)) ^ 2 * Real.log (x ^ (1 / 3 : ℝ)) / x =
            (10 / (3 * Real.log 2)) * (Real.log x / x ^ (1 / 3 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.log_rpow hx]
        have hxpow : (x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (1 / 3 : ℝ) = x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
          norm_num
        have hx30 : x ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        calc
          (10 / Real.log 2) * (x ^ (1 / 3 : ℝ)) ^ 2 * ((1 / 3 : ℝ) * Real.log x) / x
              = (10 / Real.log 2) * (x ^ (1 / 3 : ℝ)) ^ 2 * ((1 / 3 : ℝ) * Real.log x) /
                  ((x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (1 / 3 : ℝ)) := by rw [hxpow]
          _ = (10 / (3 * Real.log 2)) * (Real.log x / x ^ (1 / 3 : ℝ)) := by
              field_simp [hx30]
      refine Tendsto.congr' (h_id.mono fun _ h ↦ h.symm) ?_
      simpa using (hlog_o.tendsto_div_nhds_zero).const_mul (10 / (3 * Real.log 2))
    have hev := (hmul_tend.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with k hk hkpos
    dsimp only [Function.comp_apply] at hk
    exact (div_lt_one hkpos).mp hk
  have hlowerD_big : ∀ᶠ k : ℕ in atTop, D₁ ≤ lowerD k :=
    hlowerD_tend.eventually (eventually_ge_atTop D₁)
  have hpoly_all : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ≥ 16 ∧ D₁ ≤ lowerD k ∧
        (10 / Real.log 2) * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * Real.log ((k : ℝ) ^ (1 / 3 : ℝ)) <
          (k : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16 : ℝ)),
      hlowerD_big, hpoly_small] with k hk16 hD hkpoly
    exact ⟨hk16, hD, hkpoly⟩
  rcases hpoly_all.exists_forall_of_atTop with ⟨K₀, hK₀⟩
  let c₀ : ℝ := Real.log 2 / 10
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc₀_lt_one : c₀ < 1 := by
    have hlog2_lt : Real.log 2 < 1 := by
      have : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
    dsimp only [c₀]
    linarith
  let Kmax : ℕ := max K₀ 2
  let c : ℝ := min c₀ (2 / (Kmax : ℝ))
  have hc_pos : 0 < c := lt_min hc₀_pos (div_pos (by norm_num) (by positivity))
  refine ⟨c, hc_pos, ε, hε_tend, fun {k} hk f hpos hdisj ↦ ?_⟩
  set d := maxPairwiseGcd f
  by_cases hk_lt : k < K₀
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast two_le_maxPairwiseGcd hk hpos hdisj
    have hexp_le : Real.exp (-(2 + ε k) * Real.sqrt (Real.log k / Real.log (Real.log k))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ 2 + ε k := by linarith [hε_nn k]
      have h2 : 0 ≤ Real.sqrt (Real.log k / Real.log (Real.log k)) := Real.sqrt_nonneg _
      nlinarith
    have hck : c * (k : ℝ) ≤ 2 := by
      have hk_le : (k : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast (le_trans hk_lt.le (le_max_left _ _))
      have hKmax_pos : (0 : ℝ) < (Kmax : ℝ) := by exact_mod_cast (by omega : 0 < Kmax)
      calc
        c * (k : ℝ) ≤ (2 / (Kmax : ℝ)) * (Kmax : ℝ) :=
          mul_le_mul (min_le_right _ _) hk_le (Nat.cast_nonneg k) (by positivity)
        _ = 2 := div_mul_cancel₀ _ hKmax_pos.ne'
    calc
      c * (k : ℝ) * Real.exp (-(2 + ε k) * Real.sqrt (Real.log k / Real.log (Real.log k)))
          ≤ (c * (k : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 2 := by linarith
      _ ≤ (d : ℝ) := hd2
  · have hk_ge : K₀ ≤ k := not_lt.mp hk_lt
    obtain ⟨hk16, hD₁_le, hkpoly⟩ := hK₀ k hk_ge
    by_cases hdk : k < d
    · have hexp_le :
          Real.exp (-(2 + ε k) * Real.sqrt (Real.log k / Real.log (Real.log k))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ 2 + ε k := by linarith [hε_nn k]
        have h2 : 0 ≤ Real.sqrt (Real.log k / Real.log (Real.log k)) := Real.sqrt_nonneg _
        nlinarith
      have hck : c * (k : ℝ) ≤ (k : ℝ) := by
        have hc_le_one : c ≤ 1 := le_trans (min_le_left _ _) hc₀_lt_one.le
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      calc
        c * (k : ℝ) * Real.exp (-(2 + ε k) * Real.sqrt (Real.log k / Real.log (Real.log k)))
            ≤ (c * (k : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ (k : ℝ) := by linarith
        _ ≤ (d : ℝ) := by exact_mod_cast hdk.le
    · have hdk_le : d ≤ k := not_lt.mp hdk
      have hd_ge_lower : lowerD k ≤ d := by
        by_contra hlt_low
        have hd_lt : (d : ℝ) ≤ (k : ℝ) ^ (1 / 3 : ℝ) := by
          have h1 : d ≤ ⌊(k : ℝ) ^ (1 / 3 : ℝ)⌋₊ := (not_le.mp hlt_low).le
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
        have hd2 : 2 ≤ d := two_le_maxPairwiseGcd hk hpos hdisj
        have hlog_le : Real.log (d : ℝ) ≤ Real.log ((k : ℝ) ^ (1 / 3 : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) hd_lt
        have hpoly := card_le_poly_maxPairwiseGcd f hk hpos hdisj
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hbound : (k : ℝ) ≤
            (10 / Real.log 2) * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * Real.log ((k : ℝ) ^ (1 / 3 : ℝ)) := by
          calc
            (k : ℝ) ≤ (10 / Real.log 2) * (d : ℝ) ^ 2 * Real.log (d : ℝ) := hpoly
            _ ≤ (10 / Real.log 2) * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
                Real.log ((k : ℝ) ^ (1 / 3 : ℝ)) := by
              have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              have hlogd_nn : 0 ≤ Real.log (d : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
              gcongr
        linarith
      have hd_ge_D₁ : D₁ ≤ d := le_trans hD₁_le hd_ge_lower
      have hd_ge_D₀ : D₀ ≤ d := le_trans (le_max_left _ _) hd_ge_D₁
      have hd16 : 16 ≤ d := le_trans (le_max_right _ _) hd_ge_D₁
      obtain ⟨P, _, hP_disj, hP_cov, hP_card, hP_Ti⟩ := hD₀ d hd_ge_D₀
      have hsieve_bd :=
        card_le_sieve_maxPairwiseGcd f hpos hdisj hP_disj hP_cov hP_card hP_Ti hd16
      have hδ_le : δ d ≤ ε k := by
        dsimp only [ε, tailSup]
        exact le_csSup (bddAbove_image_Ici_of_tendsto hδ_tend (lowerD k))
          ⟨d, hd_ge_lower, rfl⟩
      have hδ_expand : |ε₁ d| + |ε₂ d| + ε₃ d ≤ δ d := by
        dsimp only [δ]
        linarith [le_abs_self (ε₃ d)]
      have he4 : Real.exp (Real.exp 1) < 16 := by
        have hlog16 : Real.exp 1 < Real.log 16 := by
          have h24 : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [h24, Real.log_pow, Nat.cast_ofNat]
          have := Real.exp_one_lt_d9
          have := Real.log_two_gt_d9
          linarith
        exact (Real.exp_lt_exp.mpr hlog16).trans_eq (Real.exp_log (by norm_num))
      have hd_ee : Real.exp (Real.exp 1) ≤ (d : ℝ) :=
        he4.le.trans (by exact_mod_cast hd16)
      have hS_mono : Real.sqrt (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
          Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) :=
        sqrt_log_div_log_log_mono hd_ee (by exact_mod_cast hdk_le)
      have hS_d_nn : 0 ≤ Real.sqrt (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) :=
        Real.sqrt_nonneg _
      have hexp_mono :
          Real.exp ((2 + |ε₁ d| + |ε₂ d| + ε₃ d) *
              Real.sqrt (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) ≤
            Real.exp ((2 + ε k) * Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 2 + |ε₁ d| + |ε₂ d| + ε₃ d ≤ 2 + ε k := by linarith
        have h2 : 0 ≤ 2 + ε k := by linarith [hε_nn k]
        exact mul_le_mul h1 hS_mono hS_d_nn h2
      have hk_upper : (k : ℝ) ≤ (10 / Real.log 2) * (d : ℝ) *
          Real.exp ((2 + ε k) * Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) := by
        refine hsieve_bd.trans ?_
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      have hinv : c₀ * (k : ℝ) *
          Real.exp (-(2 + ε k) * Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) ≤
          (d : ℝ) := by
        set E := (2 + ε k) * Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
        have hE_eq :
            -(2 + ε k) * Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) = -E := by
          ring
        rw [hE_eq, Real.exp_neg]
        have hEpos : 0 < Real.exp E := Real.exp_pos E
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hc0_inv : c₀ * (10 / Real.log 2) = 1 := by
          dsimp only [c₀]
          field_simp [hlog2.ne']
        calc
          c₀ * (k : ℝ) * (Real.exp E)⁻¹
              ≤ c₀ * ((10 / Real.log 2) * (d : ℝ) * Real.exp E) * (Real.exp E)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_upper hc₀_pos.le) (inv_nonneg.mpr hEpos.le)
          _ = (c₀ * (10 / Real.log 2)) * (d : ℝ) * (Real.exp E * (Real.exp E)⁻¹) := by ring
          _ = (d : ℝ) := by rw [hc0_inv, mul_inv_cancel₀ hEpos.ne', one_mul, mul_one]
      have hc_le : c ≤ c₀ := min_le_left _ _
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg k)) (Real.exp_pos _).le) hinv

/-- Subpolynomial consequence of `gcd_lower_bound`: `max_{i < j} gcd(m_i, m_j) ≥ k ^ (1 - o(1))`. -/
theorem gcd_lower_bound_rpow :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ f : Fin k → Int.CongruenceClass,
        (∀ i : Fin k, 0 < (f i).modulus) →
        Pairwise (fun i j ↦ (f i).Disjoint (f j)) →
        (k : ℝ) ^ (1 - ε k) ≤ (maxPairwiseGcd f : ℝ) := by
  obtain ⟨c, hc_pos, ε₀, hε₀, hmain⟩ := gcd_lower_bound
  let c' : ℝ := min c 1
  have hc'_pos : 0 < c' := lt_min hc_pos zero_lt_one
  have hc'_le_one : c' ≤ 1 := min_le_right _ _
  let ε : ℕ → ℝ := fun k ↦
    ((-Real.log c') + (2 + |ε₀ k|) * Real.sqrt (Real.log k / Real.log (Real.log k))) /
      Real.log k
  have hlog_tend : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ (-Real.log c') / Real.log (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_tend
    have hu_atTop : Tendsto (fun k : ℕ ↦ Real.log (Real.log k)) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog_tend
    have hsqrt_div :
        Tendsto (fun k : ℕ ↦
            Real.sqrt (Real.log k / Real.log (Real.log k)) / Real.log k)
          atTop (𝓝 0) := by
      have h_eq : ∀ᶠ k : ℕ in atTop,
          Real.sqrt (Real.log k / Real.log (Real.log k)) / Real.log k =
            (Real.log k * Real.log (Real.log k)) ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [hu_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          hlog_tend.eventually (eventually_gt_atTop (0 : ℝ))] with k hll hk
        rw [Real.sqrt_div hk.le, div_div, Real.rpow_neg (mul_pos hk hll).le, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul hk.le, inv_eq_one_div]
        field_simp [(Real.sqrt_pos.mpr hk).ne', (Real.sqrt_pos.mpr hll).ne']
        rw [Real.sq_sqrt hk.le]
      refine Tendsto.congr' (h_eq.mono fun k hk ↦ hk.symm) ?_
      have hprod : Tendsto (fun k : ℕ ↦ Real.log k * Real.log (Real.log k)) atTop atTop :=
        hlog_tend.atTop_mul_atTop₀ hu_atTop
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hprod
    have ht2 : Tendsto (fun k : ℕ ↦
        (2 + |ε₀ k|) * (Real.sqrt (Real.log k / Real.log (Real.log k)) / Real.log k))
        atTop (𝓝 0) := by
      have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).add hε₀.abs).mul hsqrt_div
      simpa using h2
    have ht12 : Tendsto (fun k : ℕ ↦
        (-Real.log c') / Real.log (k : ℝ) +
          (2 + |ε₀ k|) * (Real.sqrt (Real.log k / Real.log (Real.log k)) / Real.log k))
        atTop (𝓝 0) := by
      simpa using ht1.add ht2
    refine ht12.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [ε]
    ring
  refine ⟨ε, hε_tend, fun {k} hk f hpos hdisj ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlogc'_le : Real.log c' ≤ 0 := Real.log_nonpos hc'_pos.le hc'_le_one
  have hεk_nn : 0 ≤ ε k := by
    dsimp only [ε]
    exact div_nonneg (add_nonneg (neg_nonneg.mpr hlogc'_le)
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))) hlogk_pos.le
  have hpow_le : (k : ℝ) ^ (1 - ε k) ≤
      c' * (k : ℝ) *
        Real.exp (-(2 + ε₀ k) * Real.sqrt (Real.log k / Real.log (Real.log k))) := by
    have hexp_eq : (k : ℝ) ^ (1 - ε k) =
        c' * (k : ℝ) *
          Real.exp (-(2 + |ε₀ k|) * Real.sqrt (Real.log k / Real.log (Real.log k))) := by
      rw [Real.rpow_def_of_pos hk_pos, show Real.log (k : ℝ) * (1 - ε k) =
        Real.log c' + Real.log (k : ℝ) +
          -(2 + |ε₀ k|) * Real.sqrt (Real.log k / Real.log (Real.log k)) by
          dsimp only [ε]
          field_simp [hlogk_pos.ne']
          ring,
        Real.exp_add, Real.exp_add, Real.exp_log hc'_pos, Real.exp_log hk_pos]
    rw [hexp_eq]
    have hmul_le : -(2 + |ε₀ k|) * Real.sqrt (Real.log k / Real.log (Real.log k)) ≤
        -(2 + ε₀ k) * Real.sqrt (Real.log k / Real.log (Real.log k)) := by
      have h1 : ε₀ k ≤ |ε₀ k| := le_abs_self (ε₀ k)
      have h2 : 0 ≤ Real.sqrt (Real.log k / Real.log (Real.log k)) := Real.sqrt_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) (by positivity)
  have hmain_bd := hmain hk f hpos hdisj
  have hc'_le : c' ≤ c := min_le_left _ _
  have hmain_c' : c' * (k : ℝ) *
      Real.exp (-(2 + ε₀ k) * Real.sqrt (Real.log k / Real.log (Real.log k))) ≤
      (maxPairwiseGcd f : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'_le hk_pos.le)
      (Real.exp_pos _).le) hmain_bd
  exact hpow_le.trans hmain_c'

end MainTheoremProof

section CorollaryProofs

private lemma tendsto_sqrt_log_log_div_log :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log (Real.log x) / Real.log x)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    have hlo := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    simpa [Real.rpow_one] using hlo
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
    h0.comp Real.tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log (Real.log x) / Real.log x))
      atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h1
  simpa [Real.sqrt_zero] using h2

/-- Disjoint moduli gcd corollary: for any family `Q_x ⊆ [1, x] ∩ ℕ` of disjoint moduli of size
`|Q_x| = x * L(x) ^ (-1 + o(1))`, the maximum pairwise gcd is at least `x * L(x) ^ (-1 + o(1))`,
and there exist distinct `q = g * u`, `q' = g * v` in `Q_x` with `gcd(u, v) = 1`,
`g ≥ x * L(x) ^ (-1 + o(1))`, and `max u v ≤ L(x) ^ (1 + o(1))`. -/
theorem disjoint_moduli_gcd_corollary (Q : ℝ → Finset ℕ)
    (hQ_sub : ∀ᶠ x : ℝ in atTop, Q x ⊆ Finset.Icc 1 ⌊x⌋₊)
    (hQ_disj : ∀ᶠ x : ℝ in atTop, Int.CongruenceClass.IsDisjointModuliSet (Q x))
    (hQ_card : ∃ ε₀ : ℝ → ℝ, Tendsto ε₀ atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop,
        ((Q x).card : ℝ) = x * (Int.CongruenceClass.erdosSteinScale x) ^ (-1 + ε₀ x)) :
    ∃ ε₁ ε₂ : ℝ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧ Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop,
        x * (Int.CongruenceClass.erdosSteinScale x) ^ (-1 + ε₁ x) ≤
          ((((Q x ×ˢ Q x).filter fun p ↦ p.1 ≠ p.2).sup
            (fun p ↦ Nat.gcd p.1 p.2) : ℕ) : ℝ) ∧
        ∃ q ∈ Q x, ∃ q' ∈ Q x, q ≠ q' ∧ ∃ g u v : ℕ,
          0 < g ∧ 0 < u ∧ 0 < v ∧
          q = g * u ∧ q' = g * v ∧ Nat.Coprime u v ∧
          x * (Int.CongruenceClass.erdosSteinScale x) ^ (-1 + ε₁ x) ≤ (g : ℝ) ∧
          ((max u v : ℕ) : ℝ) ≤ (Int.CongruenceClass.erdosSteinScale x) ^ (1 + ε₂ x) := by
  obtain ⟨ε₀, hε₀, hcard⟩ := hQ_card
  obtain ⟨c, hc_pos, εgcd, hεgcd, hgcd_lb⟩ := gcd_lower_bound
  let L : ℝ → ℝ := Int.CongruenceClass.erdosSteinScale
  have hk_lb : ∀ᶠ x : ℝ in atTop, x ^ (1 / 2 : ℝ) ≤ ((Q x).card : ℝ) := by
    have hprod_tend : Tendsto (fun x : ℝ ↦
        (-1 + ε₀ x) * Real.sqrt (Real.log (Real.log x) / Real.log x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ -1 + ε₀ x) atTop (𝓝 (-1)) := by
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add hε₀
      simpa using h1.mul tendsto_sqrt_log_log_div_log
    have hev_half : ∀ᶠ x : ℝ in atTop,
        -(1 / 2 : ℝ) ≤ (-1 + ε₀ x) * Real.sqrt (Real.log (Real.log x) / Real.log x) :=
      hprod_tend.eventually (eventually_ge_nhds (by norm_num : -(1 / 2 : ℝ) < 0))
    filter_upwards [hcard, hev_half,
      eventually_gt_atTop (Real.exp (Real.exp 1))] with x hcx hhalf hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
    have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hlogx_gt_e : Real.exp 1 < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
    have hlogx_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1) hlogx_gt_e
    have hllogx_pos : 0 < Real.log (Real.log x) := Real.log_pos (lt_trans he1 hlogx_gt_e)
    have hlogL : Real.log (L x) = Real.log x * Real.sqrt (Real.log (Real.log x) / Real.log x) := by
      dsimp only [L]
      rw [Int.CongruenceClass.log_erdosSteinScale, Real.sqrt_div hllogx_pos.le,
        Real.sqrt_mul hlogx_pos.le]
      field_simp [(Real.sqrt_pos.mpr hlogx_pos).ne']
      rw [Real.sq_sqrt hlogx_pos.le]
    rw [hcx, Real.rpow_def_of_pos hx_pos,
      Real.rpow_def_of_pos (Int.CongruenceClass.erdosSteinScale_pos x)]
    conv_rhs => lhs; rw [← Real.exp_log hx_pos]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hlogL]
    have h1 : (1 / 2 : ℝ) * Real.log x ≤
        Real.log x + Real.log x * Real.sqrt (Real.log (Real.log x) / Real.log x) * (-1 + ε₀ x) := by
      nlinarith
    linarith
  have hk_atTop : Tendsto (fun x : ℝ ↦ (Q x).card) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hev := hk_lb.and ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (eventually_ge_atTop (N : ℝ)))
    rcases hev.exists_forall_of_atTop with ⟨X, hX⟩
    refine ⟨X, fun x hx ↦ ?_⟩
    exact_mod_cast (hX x hx).2.trans (hX x hx).1
  let η₁ : ℝ → ℝ := fun x ↦
    ε₀ x + (Real.log c - (2 + |εgcd (Q x).card|) *
      Real.sqrt (2 * Real.log x / Real.log (Real.log x))) /
      Real.log (L x)
  have hlogL_tend : Tendsto (fun x : ℝ ↦ Real.log (L x)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x * Real.log (Real.log x)) atTop atTop :=
      Real.tendsto_log_atTop.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    refine (Real.tendsto_sqrt_atTop.comp h1).congr' (Eventually.of_forall fun x ↦ ?_)
    dsimp only [L, Function.comp_apply]
    exact (Int.CongruenceClass.log_erdosSteinScale x).symm
  have hratio_tend :
      Tendsto (fun x : ℝ ↦
          Real.sqrt (2 * Real.log x / Real.log (Real.log x)) / Real.log (L x))
        atTop (𝓝 0) := by
    have h_eq : ∀ᶠ x : ℝ in atTop,
        Real.sqrt (2 * Real.log x / Real.log (Real.log x)) / Real.log (L x) =
          Real.sqrt 2 / Real.log (Real.log x) := by
      filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with x hx
      have he1 : (1 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hlogx_gt_e : Real.exp 1 < Real.log x := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
      have hlogx_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1) hlogx_gt_e
      have hllogx_pos : 0 < Real.log (Real.log x) := Real.log_pos (lt_trans he1 hlogx_gt_e)
      dsimp only [L]
      rw [Int.CongruenceClass.log_erdosSteinScale, Real.sqrt_mul hlogx_pos.le,
        Real.sqrt_div (mul_nonneg (by norm_num) hlogx_pos.le),
        Real.sqrt_mul (by norm_num)]
      field_simp [(Real.sqrt_pos.mpr hlogx_pos).ne', (Real.sqrt_pos.mpr hllogx_pos).ne']
      rw [Real.sq_sqrt hllogx_pos.le]
    refine Tendsto.congr' (h_eq.mono fun x hx ↦ hx.symm) ?_
    exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hη₁_tend : Tendsto η₁ atTop (𝓝 0) := by
    have hc_term : Tendsto (fun x : ℝ ↦ Real.log c / Real.log (L x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogL_tend
    have hcoeff : Tendsto (fun x : ℝ ↦ 2 + |εgcd (Q x).card|) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hεgcd.comp hk_atTop).abs
    have hmain_term : Tendsto (fun x : ℝ ↦
        (2 + |εgcd (Q x).card|) *
          (Real.sqrt (2 * Real.log x / Real.log (Real.log x)) / Real.log (L x)))
        atTop (𝓝 0) := by
      simpa using hcoeff.mul hratio_tend
    have had : Tendsto (fun x : ℝ ↦
        ε₀ x + (Real.log c / Real.log (L x) -
          (2 + |εgcd (Q x).card|) *
            (Real.sqrt (2 * Real.log x / Real.log (Real.log x)) / Real.log (L x))))
        atTop (𝓝 0) := by
      simpa using hε₀.add (hc_term.sub hmain_term)
    refine had.congr' (Eventually.of_forall fun x ↦ ?_)
    dsimp only [η₁]
    ring
  let η₂ : ℝ → ℝ := fun x ↦ -η₁ x
  have hη₂_tend : Tendsto η₂ atTop (𝓝 0) := by simpa using hη₁_tend.neg
  refine ⟨η₁, η₂, hη₁_tend, hη₂_tend, ?_⟩
  have hlog_log_large : ∀ᶠ x : ℝ in atTop,
      Real.log 2 ≤ Real.log (Real.log x) / 2 ∧
        Real.exp 1 < x ^ (1 / 2 : ℝ) := by
    have h1 := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (2 * Real.log 2))
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (eventually_gt_atTop (Real.exp 1))
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1
    exact ⟨by linarith, hx2⟩
  filter_upwards [hQ_sub, hQ_disj, hcard, hk_lb, hk_atTop.eventually (eventually_ge_atTop 2),
    hlog_log_large, eventually_gt_atTop (Real.exp (Real.exp 1))]
    with x hsub hdisj hcx hklb hk2 hll_large hx
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
  have hL_pos : 0 < L x := Int.CongruenceClass.erdosSteinScale_pos x
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlogx_gt_e : Real.exp 1 < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  have hlogx_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1) hlogx_gt_e
  have hllogx_pos : 0 < Real.log (Real.log x) := Real.log_pos (lt_trans he1 hlogx_gt_e)
  set k := (Q x).card
  have hk_le_x : (k : ℝ) ≤ x := by
    have hle_fl : k ≤ ⌊x⌋₊ := by
      calc
        k = (Q x).card := rfl
        _ ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_le_card hsub
        _ = ⌊x⌋₊ := by simp
    exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le hx_pos.le)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log x := Real.log_le_log hk_pos hk_le_x
  have hlogk_lb : Real.log x / 2 ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hklb
    rw [Real.log_rpow hx_pos] at h
    linarith
  have hlogk_gt_one : 1 < Real.log (k : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hll_large.2
    rw [Real.log_exp, Real.log_rpow hx_pos] at h1
    linarith
  have hllogk_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlogk_gt_one
  have hllogk_lb : Real.log (Real.log x) / 2 ≤ Real.log (Real.log (k : ℝ)) := by
    have h := Real.log_le_log (div_pos hlogx_pos (by norm_num)) hlogk_lb
    rw [Real.log_div hlogx_pos.ne' (by norm_num)] at h
    linarith [hll_large.1]
  have hsqrt_k_le : Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ≤
      Real.sqrt (2 * Real.log x / Real.log (Real.log x)) := by
    refine Real.sqrt_le_sqrt ?_
    calc
      Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))
          ≤ Real.log x / (Real.log (Real.log x) / 2) :=
        div_le_div₀ hlogx_pos.le hlogk_le (div_pos hllogx_pos (by norm_num)) hllogk_lb
      _ = 2 * Real.log x / Real.log (Real.log x) := by ring
  obtain ⟨hQpos, a, ha_disj⟩ := (Int.CongruenceClass.isDisjointModuliSet_iff (Q x)).mp hdisj
  let e : Fin k ≃o Q x := (Q x).orderIsoOfFin rfl
  let f : Fin k → Int.CongruenceClass := fun i ↦ ⟨a (e i).1, (e i).1⟩
  have hf_pos : ∀ i : Fin k, 0 < (f i).modulus := fun i ↦ hQpos (e i).1 (e i).2
  have hf_disj : Pairwise fun i j ↦ (f i).Disjoint (f j) := by
    intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    exact ha_disj (e i).2 (e i).2 |> fun _ ↦ ha_disj (e i).2 (e j).2 hne
  have hlow := hgcd_lb hk2 f hf_pos hf_disj
  let pairs := (Q x ×ˢ Q x).filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := by
    let q₀ := (e ⟨0, by omega⟩).1
    let q₁ := (e ⟨1, by omega⟩).1
    refine ⟨(q₀, q₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e _).2, (e _).2⟩, ?_⟩⟩
    intro heq
    have h01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ := e.injective (Subtype.ext heq)
    simp at h01
  have hmax_le_sup : maxPairwiseGcd f ≤ pairs.sup (fun p ↦ Nat.gcd p.1 p.2) := by
    rw [maxPairwiseGcd_def]
    refine Finset.sup_le fun ⟨i, j⟩ hij ↦ ?_
    have hij' : i < j := (Finset.mem_filter.mp hij).2
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij'.ne (e.injective (Subtype.ext h))
    exact Finset.le_sup (f := fun p : ℕ × ℕ ↦ Nat.gcd p.1 p.2) (b := ((e i).1, (e j).1))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e i).2, (e j).2⟩, hne⟩)
  obtain ⟨⟨q, q'⟩, hqq'_mem, hsup_eq⟩ :=
    Finset.exists_mem_eq_sup pairs hpairs_ne (fun p ↦ Nat.gcd p.1 p.2)
  rcases Finset.mem_filter.mp hqq'_mem with ⟨hqq'_prod, hqq'_ne⟩
  rcases Finset.mem_product.mp hqq'_prod with ⟨hqQ, hq'Q⟩
  set g : ℕ := Nat.gcd q q'
  have hg_sup : pairs.sup (fun p ↦ Nat.gcd p.1 p.2) = g := hsup_eq
  have hx_bound : x * (L x) ^ (-1 + η₁ x) ≤ (g : ℝ) := by
    have hlogL_pos : 0 < Real.log (L x) := by
      dsimp only [L]
      rw [Int.CongruenceClass.log_erdosSteinScale]
      exact Real.sqrt_pos.mpr (mul_pos hlogx_pos hllogx_pos)
    have hpow_eq : x * (L x) ^ (-1 + η₁ x) =
        c * (k : ℝ) *
          Real.exp (-(2 + |εgcd k|) * Real.sqrt (2 * Real.log x / Real.log (Real.log x))) := by
      rw [hcx]
      have hL1 : (L x) ^ (-1 + η₁ x) =
          (L x) ^ (-1 + ε₀ x) * c *
            Real.exp (-(2 + |εgcd k|) * Real.sqrt (2 * Real.log x / Real.log (Real.log x))) := by
        rw [Real.rpow_def_of_pos hL_pos, Real.rpow_def_of_pos hL_pos]
        have hexp_alg :
            Real.log (L x) * (-1 + η₁ x) =
              Real.log (L x) * (-1 + ε₀ x) + Real.log c +
                -(2 + |εgcd k|) * Real.sqrt (2 * Real.log x / Real.log (Real.log x)) := by
          dsimp only [η₁]
          field_simp [hlogL_pos.ne']
          ring
        rw [hexp_alg, Real.exp_add, Real.exp_add, Real.exp_log hc_pos]
      rw [hL1]
      ring
    have hexp_le :
        Real.exp (-(2 + |εgcd k|) * Real.sqrt (2 * Real.log x / Real.log (Real.log x))) ≤
          Real.exp (-(2 + εgcd k) *
            Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul1 : (2 + εgcd k) * Real.sqrt (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ≤
          (2 + |εgcd k|) * Real.sqrt (2 * Real.log x / Real.log (Real.log x)) :=
        mul_le_mul (by linarith [le_abs_self (εgcd k)]) hsqrt_k_le (Real.sqrt_nonneg _)
          (by positivity)
      linarith
    have hstep1 : x * (L x) ^ (-1 + η₁ x) ≤ (maxPairwiseGcd f : ℝ) := by
      rw [hpow_eq]
      exact le_trans
        (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hc_pos.le hk_pos.le)) hlow
    have hstep2 : (maxPairwiseGcd f : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast (hmax_le_sup.trans_eq hg_sup)
    exact hstep1.trans hstep2
  have hqIcc := Finset.mem_Icc.mp (hsub hqQ)
  have hq'Icc := Finset.mem_Icc.mp (hsub hq'Q)
  have hq_pos : 0 < q := hqIcc.1
  have hq'_pos : 0 < q' := hq'Icc.1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q' hq_pos
  let u : ℕ := q / g
  let v : ℕ := q' / g
  have hqu : q = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q q')).symm
  have hqv : q' = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q q')).symm
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q q')) hg_pos
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hq'_pos (Nat.gcd_dvd_right q q')) hg_pos
  have huv_cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmax_uv_le : ((max u v : ℕ) : ℝ) ≤ (L x) ^ (1 + η₂ x) := by
    have hg_real_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hq_le_x : (q : ℝ) ≤ x := (Nat.cast_le.mpr hqIcc.2).trans (Nat.floor_le hx_pos.le)
    have hq'_le_x : (q' : ℝ) ≤ x := (Nat.cast_le.mpr hq'Icc.2).trans (Nat.floor_le hx_pos.le)
    have hguv_le : (g : ℝ) * ((max u v : ℕ) : ℝ) ≤ x := by
      have hmax_eq : g * max u v = max q q' := by
        rw [hqu, hqv, Nat.mul_max_mul_left]
      have hnat_eq : ((g * max u v : ℕ) : ℝ) = ((max q q' : ℕ) : ℝ) := by
        exact_mod_cast hmax_eq
      rw [← Nat.cast_mul, hnat_eq]
      rcases le_total q q' with hle | hle
      · simpa [max_eq_right hle] using hq'_le_x
      · simpa [max_eq_left hle] using hq_le_x
    have hdiv_g : ((max u v : ℕ) : ℝ) ≤ x / (g : ℝ) := (le_div_iff₀' hg_real_pos).mpr hguv_le
    have hxL_pos : 0 < x * (L x) ^ (-1 + η₁ x) := mul_pos hx_pos (Real.rpow_pos_of_pos hL_pos _)
    have hdiv_xL : x / (g : ℝ) ≤ x / (x * (L x) ^ (-1 + η₁ x)) :=
      div_le_div_of_nonneg_left hx_pos.le hxL_pos hx_bound
    have hrpow_eq : x / (x * (L x) ^ (-1 + η₁ x)) = (L x) ^ (1 + η₂ x) := by
      rw [div_mul_eq_div_div, div_self hx_pos.ne', one_div, ← Real.rpow_neg hL_pos.le]
      congr 1
      dsimp only [η₂]
      ring
    exact hdiv_g.trans (hdiv_xL.trans_eq hrpow_eq)
  refine ⟨hg_sup ▸ hx_bound, q, hqQ, q', hq'Q, hqq'_ne, g, u, v, hg_pos, hu_pos, hv_pos, hqu, hqv,
    huv_cop, hx_bound, hmax_uv_le⟩

/-- Unconditional existence of an extremal disjoint moduli family `Q_x ⊆ [2, ⌊x⌋₊]` attaining
`|Q_x| = f(x)` for every `x : ℝ`. -/
theorem exists_extremal_disjoint_moduli_family :
    ∃ Q : ℝ → Finset ℕ,
      (∀ x : ℝ, Q x ⊆ Finset.Icc 2 ⌊x⌋₊) ∧
      (∀ x : ℝ, Int.CongruenceClass.IsDisjointModuliSet (Q x)) ∧
      (∀ x : ℝ, (Q x).card = Int.CongruenceClass.erdosSteinMaxCount x) := by
  classical
  have hex : ∀ x : ℝ, ∃ Q ⊆ Finset.Icc 2 ⌊x⌋₊,
      Int.CongruenceClass.IsDisjointModuliSet Q ∧
        Q.card = Int.CongruenceClass.erdosSteinMaxCount x :=
    Int.CongruenceClass.exists_isDisjointModuliSet_card_eq_erdosSteinMaxCount
  refine ⟨fun x ↦ Classical.choose (hex x), fun x ↦ (Classical.choose_spec (hex x)).1,
    fun x ↦ (Classical.choose_spec (hex x)).2.1,
    fun x ↦ (Classical.choose_spec (hex x)).2.2⟩

/-- Specialization of `disjoint_moduli_gcd_corollary` to any extremal family with `|Q_x| = f(x)`,
conditional on `Int.CongruenceClass.ErdosSteinAsymptoticConjecture`. -/
theorem disjoint_moduli_extremal_corollary
    (hES : Int.CongruenceClass.ErdosSteinAsymptoticConjecture)
    (Q : ℝ → Finset ℕ)
    (hQ_sub : ∀ᶠ x : ℝ in atTop, Q x ⊆ Finset.Icc 1 ⌊x⌋₊)
    (hQ_disj : ∀ᶠ x : ℝ in atTop, Int.CongruenceClass.IsDisjointModuliSet (Q x))
    (hQ_card : ∀ᶠ x : ℝ in atTop, (Q x).card = Int.CongruenceClass.erdosSteinMaxCount x) :
    ∃ ε₁ ε₂ : ℝ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧ Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop,
        x * (Int.CongruenceClass.erdosSteinScale x) ^ (-1 + ε₁ x) ≤
          ((((Q x ×ˢ Q x).filter fun p ↦ p.1 ≠ p.2).sup
            (fun p ↦ Nat.gcd p.1 p.2) : ℕ) : ℝ) ∧
        ∃ q ∈ Q x, ∃ q' ∈ Q x, q ≠ q' ∧ ∃ g u v : ℕ,
          0 < g ∧ 0 < u ∧ 0 < v ∧
          q = g * u ∧ q' = g * v ∧ Nat.Coprime u v ∧
          x * (Int.CongruenceClass.erdosSteinScale x) ^ (-1 + ε₁ x) ≤ (g : ℝ) ∧
          ((max u v : ℕ) : ℝ) ≤ (Int.CongruenceClass.erdosSteinScale x) ^ (1 + ε₂ x) := by
  obtain ⟨ε₀, hε₀, hES_asymp⟩ := (Int.CongruenceClass.erdosSteinAsymptoticConjecture_iff).mp hES
  have hQ_asymp : ∃ ε₀ : ℝ → ℝ, Tendsto ε₀ atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop,
        ((Q x).card : ℝ) = x * (Int.CongruenceClass.erdosSteinScale x) ^ (-1 + ε₀ x) := by
    refine ⟨ε₀, hε₀, ?_⟩
    filter_upwards [hQ_card, hES_asymp] with x hcx hfx
    rw [hcx, hfx]
  exact disjoint_moduli_gcd_corollary Q hQ_sub hQ_disj hQ_asymp

end CorollaryProofs

end Papers.arxiv_2607_24655
