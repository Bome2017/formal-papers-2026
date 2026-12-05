module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Asymptotics
import Papers.arxiv_2609_35548.SonoPositivity
import Mathlib.Data.Nat.Nth

/-!
# Sono's Positivity Criterion for $E_2$-Number Clusters

This module formalizes Section 3, Proposition 3.1 (`prop:sono-criterion`, `eq:sono-positive`) of
Genheng Zhao, *A note on large clusters of $E_2$-numbers* (`arXiv:2609.35548`):

1. $L^2(\mathbb{R}^k)$ membership of the zero-extension `SemiprimeSieve.extendSimplex F` for
   functions `F` continuous on the simplex $\mathcal{R}_k$ (and in particular smooth profiles).
2. Preservation of the strict positivity condition
   $\mathcal{E}_{k,\eta}(F) - \frac{\rho\theta}{2} I_k(F) > 0$ under a sufficiently small support
   loss $\delta > 0$, replacing $\theta$ by $\theta' = \theta - 2\delta$ via the continuity of
   $\theta' \mapsto \mathcal{E}_{k,\eta,\theta'}(F)$ (`continuousAt_sonoFunctionalE_theta`).
3. Deduction of a bounded $E_2$-cluster of size $\rho + 1$ inside a translate $n + \mathcal{H}$
   with $N \le n < 2N$ whenever $S(N, \rho) > 0$, using nonnegativity of the Maynard--Selberg
   weights and the $\{0, 1\}$-valuedness of Sono's sifted minorant $\beta_{N,\eta}$.
4. Proposition 3.1 (`sono_positivity_criterion` and `clusterGapLimInf_le_tupleDiam_of_sono_pos`):
   under $\mathrm{BV}[\theta, \mathcal{P}]$ and $\mathrm{BV}[\theta, E_2]$, positivity of
   $\mathcal{E}_{k,\eta}(F) - \frac{\rho\theta}{2} I_k(F)$ implies $S(N, \rho) > 0$ for all
   sufficiently large $N$ (with a suitable auxiliary loss $\delta > 0$ and $W$-trick residue
   $\nu_0$), and hence $H_\rho(E_2) \le \mathrm{diam}(\mathcal{H})$.

The $L^2$ membership, $\delta$-perturbation, and cluster-extraction lemmas rely only on standard
Lean axioms; `sono_positivity_criterion` and `clusterGapLimInf_le_tupleDiam_of_sono_pos` use
Sono's sieve asymptotic evaluation `PaperLib.SemiprimeSieve.sono_sieve_asymptotic` via
`PaperLib.SemiprimeSieve.eventually_sonoSieveSum_pos`.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2609_35548

/-! ### $L^2$ membership on the simplex and small-loss positivity perturbation -/

/-- If `F` is continuous on the compact simplex $\mathcal{R}_k$, then its zero-extension
`SemiprimeSieve.extendSimplex F` belongs to $L^2(\mathbb{R}^k)$. -/
theorem memLp_extendSimplex_of_continuousOn {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : ContinuousOn F (SemiprimeSieve.simplexRk k)) :
    MemLp (SemiprimeSieve.extendSimplex F) 2 volume := by
  rw [memLp_extendSimplex_iff]
  have : Fact (volume (SemiprimeSieve.simplexRk k) < ∞) :=
    ⟨(isCompact_simplexRk k).measure_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_simplexRk k).exists_bound_of_continuousOn hF
  refine MemLp.of_bound (hF.aestronglyMeasurable (measurableSet_simplexRk k)) C ?_
  exact (ae_restrict_mem (measurableSet_simplexRk k)).mono hC

/-- If `F` is smooth on $\mathbb{R}^k$, then its zero-extension `SemiprimeSieve.extendSimplex F`
belongs to $L^2(\mathbb{R}^k)$. -/
theorem memLp_extendSimplex_of_contDiff {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    MemLp (SemiprimeSieve.extendSimplex F) 2 volume :=
  memLp_extendSimplex_of_continuousOn hF.continuous.continuousOn

/-- If `F` vanishes outside $\mathcal{R}_k$, then `SemiprimeSieve.extendSimplex F` coincides with
`F`. -/
theorem extendSimplex_eq_self_of_supp {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF_supp : ∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0) :
    SemiprimeSieve.extendSimplex F = F := by
  ext u
  by_cases hu : u ∈ SemiprimeSieve.simplexRk k
  · exact SemiprimeSieve.extendSimplex_of_mem F hu
  · rw [SemiprimeSieve.extendSimplex_of_notMem F hu, hF_supp u hu]

/-- If `F` is smooth and supported on $\mathcal{R}_k$, then `F` belongs to $L^2(\mathbb{R}^k)$. -/
theorem memLp_of_contDiff_of_supp {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0) :
    MemLp F 2 volume := by
  rw [← extendSimplex_eq_self_of_supp hF_supp]
  exact memLp_extendSimplex_of_contDiff hF_smooth

/-- Continuity of $\theta' \mapsto \mathcal{E}_{k,\eta,\theta'}(F)$ preserves the strict
inequality $\mathcal{E}_{k,\eta,\theta}(F) - \frac{\rho\theta}{2} I_k(F) > 0$ after subtracting a
sufficiently small support loss $2\delta > 0$. -/
theorem exists_delta_sonoFunctionalE_sub_pos {k : ℕ} {θ η : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2))
    (ρ : ℕ) {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume)
    (hpos : 0 < SemiprimeSieve.sonoFunctionalE k θ η F -
      ((ρ : ℝ) * θ / 2) * SemiprimeSieve.sonoIntegralI k F) :
    ∃ δ : ℝ, 0 < δ ∧ δ < θ / 2 ∧ η < min (1 / 4) (θ / 2 - δ) ∧
      0 < SemiprimeSieve.sonoFunctionalE k (θ - 2 * δ) η F -
        ((ρ : ℝ) * (θ - 2 * δ) / 2) * SemiprimeSieve.sonoIntegralI k F := by
  have hη_quarter : η < 1 / 4 := lt_of_lt_of_le hη₁ (min_le_left _ _)
  have hηθ : η < θ / 2 := lt_of_lt_of_le hη₁ (min_le_right _ _)
  have hθ₂ : θ < 2 := lt_of_le_of_lt hθ₁ one_lt_two
  let g : ℝ → ℝ := fun θ' ↦
    SemiprimeSieve.sonoFunctionalE k θ' η F -
      ((ρ : ℝ) * θ' / 2) * SemiprimeSieve.sonoIntegralI k F
  have hcontE : ContinuousAt (fun θ' ↦ SemiprimeSieve.sonoFunctionalE k θ' η F) θ :=
    continuousAt_sonoFunctionalE_theta hη₀ hηθ hθ₂ hF
  have hcont_lin : ContinuousAt
      (fun θ' ↦ ((ρ : ℝ) * θ' / 2) * SemiprimeSieve.sonoIntegralI k F) θ := by
    fun_prop
  have hcont_g : ContinuousAt g θ := hcontE.sub hcont_lin
  have hevent : ∀ᶠ θ' in 𝓝 θ, 0 < g θ' := hcont_g.eventually (Ioi_mem_nhds hpos)
  obtain ⟨ε, hε₀, hε⟩ := Metric.mem_nhds_iff.mp hevent
  let δ : ℝ := min (ε / 4) (min (θ / 4) ((θ / 2 - η) / 2))
  have hδ₀ : 0 < δ := by
    have h1 : 0 < ε / 4 := by positivity
    have h2 : 0 < θ / 4 := by positivity
    have h3 : 0 < (θ / 2 - η) / 2 := by linarith
    exact lt_min h1 (lt_min h2 h3)
  have hδ_quart : δ ≤ θ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₁ : δ < θ / 2 := lt_of_le_of_lt hδ_quart (by linarith)
  have hδ_eta : δ ≤ (θ / 2 - η) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη_del : η < θ / 2 - δ := by linarith
  have hdist : dist (θ - 2 * δ) θ < ε := by
    rw [Real.dist_eq, show (θ - 2 * δ) - θ = -(2 * δ) by ring, abs_neg,
      abs_of_pos (mul_pos two_pos hδ₀)]
    have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
    linarith
  exact ⟨δ, hδ₀, hδ₁, lt_min hη_quarter hη_del, hε hdist⟩

/-! ### Cluster extraction from positivity of $S(N, \rho)$ -/

/-- Positivity of Sono's sifted cluster sum `SemiprimeSieve.sonoSieveSum` implies the existence of
an $E_2$-cluster of $\rho + 1$ consecutive $E_2$-numbers within distance `tupleDiam h`, starting
at an index `i₀` with `nthSemiprimeDistinct i₀ ≥ N - max_j |h_j|`. -/
theorem exists_cluster_of_sonoSieveSum_pos {k : ℕ} {h : Fin k → ℤ}
    (hh : SemiprimeSieve.IsAdmissibleTuple h) {θ η δ : ℝ} {ν₀ : ℤ} {ρ N : ℕ}
    {F : (Fin k → ℝ) → ℝ}
    (hS : 0 < SemiprimeSieve.sonoSieveSum h θ η δ ν₀ ρ N F) :
    ∃ i₀ : ℕ,
      N - (Finset.univ.sup fun j : Fin k ↦ (h j).natAbs) ≤
          SemiprimeSieve.nthSemiprimeDistinct i₀ ∧
        SemiprimeSieve.nthSemiprimeDistinct (i₀ + ρ) -
            SemiprimeSieve.nthSemiprimeDistinct i₀ ≤
          SemiprimeSieve.tupleDiam h := by
  classical
  rw [SemiprimeSieve.sonoSieveSum_def] at hS
  let S : Finset ℕ := (Finset.Ico N (2 * N)).filter
    (fun n : ℕ ↦ (n : ℤ) ≡ ν₀ [ZMOD (SemiprimeSieve.wTrickModulus N : ℤ)])
  have hex_n : ∃ n ∈ S,
      0 < ((∑ m : Fin k, SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m)) - (ρ : ℝ)) *
        SemiprimeSieve.maynardWeight h ((N : ℝ) ^ (θ / 2 - δ))
          (SemiprimeSieve.wTrickModulus N) F n := by
    by_contra! hle
    exact not_lt_of_ge (Finset.sum_nonpos hle) hS
  obtain ⟨n, hnS, hterm_pos⟩ := hex_n
  have hn_ge : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnS).1).1
  have hw_nn : 0 ≤ SemiprimeSieve.maynardWeight h ((N : ℝ) ^ (θ / 2 - δ))
      (SemiprimeSieve.wTrickModulus N) F n :=
    SemiprimeSieve.maynardWeight_nonneg _ _ _ _ _
  have hsum_gt : (ρ : ℝ) < ∑ m : Fin k, SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m) := by
    by_contra! hle
    have hmul_le : ((∑ m : Fin k, SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m)) - (ρ : ℝ)) *
        SemiprimeSieve.maynardWeight h ((N : ℝ) ^ (θ / 2 - δ))
          (SemiprimeSieve.wTrickModulus N) F n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hw_nn
    exact not_lt_of_ge hmul_le hterm_pos
  let T : Finset (Fin k) :=
    Finset.univ.filter fun m : Fin k ↦ 0 < SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m)
  have hT_props : ∀ m ∈ T,
      SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m) = 1 ∧
        0 ≤ (n : ℤ) + h m ∧
        SemiprimeSieve.IsSonoMinorantNumber N η ((n : ℤ) + h m).toNat := by
    intro m hm
    have hm_pos : 0 < SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m) :=
      (Finset.mem_filter.mp hm).2
    rcases SemiprimeSieve.sonoMinorantInt_eq_one_or_zero N η ((n : ℤ) + h m) with
        ⟨h1, h0, hmin⟩ | h0
    · exact ⟨h1, h0, hmin⟩
    · linarith
  have hsum_eq :
      ∑ m : Fin k, SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m) = (T.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun m : Fin k ↦ 0 < SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m))]
    have hpos_sum :
        ∑ m ∈ T, SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m) = (T.card : ℝ) := by
      calc ∑ m ∈ T, SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m)
          = ∑ _m ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun m hm ↦ (hT_props m hm).1
        _ = (T.card : ℝ) := by simp
    have hzero_sum : ∑ m ∈ Finset.univ.filter
        (fun m : Fin k ↦ ¬ 0 < SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m)),
        SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hnot : ¬ 0 < SemiprimeSieve.sonoMinorantInt N η ((n : ℤ) + h m) :=
        (Finset.mem_filter.mp hm).2
      exact le_antisymm (not_lt.mp hnot) (SemiprimeSieve.sonoMinorantInt_nonneg _ _ _)
    rw [hpos_sum, hzero_sum, add_zero]
  rw [hsum_eq] at hsum_gt
  have hT_card : ρ + 1 ≤ T.card := by
    have hlt : ρ < T.card := Nat.cast_lt.mp hsum_gt
    omega
  let idx : Fin k → ℕ :=
    fun m ↦ Nat.count SemiprimeSieve.IsSemiprimeDistinct ((n : ℤ) + h m).toNat
  have hidx_val :
      ∀ m ∈ T, (SemiprimeSieve.nthSemiprimeDistinct (idx m) : ℤ) = (n : ℤ) + h m := by
    intro m hm
    obtain ⟨_, h0, hmin⟩ := hT_props m hm
    have he2 : SemiprimeSieve.IsSemiprimeDistinct ((n : ℤ) + h m).toNat :=
      hmin.isSemiprimeDistinct
    have hnth : SemiprimeSieve.nthSemiprimeDistinct (idx m) = ((n : ℤ) + h m).toNat := by
      rw [SemiprimeSieve.nthSemiprimeDistinct_def]
      exact Nat.nth_count he2
    rw [hnth, Int.toNat_of_nonneg h0]
  have hidx_inj : Set.InjOn idx (T : Set (Fin k)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hq : (SemiprimeSieve.nthSemiprimeDistinct (idx m₁) : ℤ) =
        (SemiprimeSieve.nthSemiprimeDistinct (idx m₂) : ℤ) :=
      congrArg (fun j ↦ (SemiprimeSieve.nthSemiprimeDistinct j : ℤ)) heq
    rw [hidx_val m₁ hm₁, hidx_val m₂ hm₂] at hq
    exact ((SemiprimeSieve.isAdmissibleTuple_iff h).mp hh).1 (add_left_cancel hq)
  let J : Finset ℕ := T.image idx
  have hJ_card : ρ + 1 ≤ J.card := by
    rw [Finset.card_image_of_injOn hidx_inj]
    exact hT_card
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  let i₀ : ℕ := J.min' hJ_ne
  let i₁ : ℕ := J.max' hJ_ne
  have hi₀_mem : i₀ ∈ J := Finset.min'_mem J hJ_ne
  have hi₁_mem : i₁ ∈ J := Finset.max'_mem J hJ_ne
  have hi₀_le_i₁ : i₀ ≤ i₁ := Finset.min'_le J i₁ hi₁_mem
  have hJ_sub : J ⊆ Finset.Icc i₀ i₁ := fun x hx ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le J x hx, Finset.le_max' J x hx⟩
  have hIcc_card : J.card ≤ i₁ + 1 - i₀ := by
    have hc := Finset.card_le_card hJ_sub
    simpa [Nat.card_Icc] using hc
  have hi_gap : i₀ + ρ ≤ i₁ := by omega
  obtain ⟨m₀, hm₀, hm₀_idx⟩ := Finset.mem_image.mp hi₀_mem
  obtain ⟨m₁, hm₁, hm₁_idx⟩ := Finset.mem_image.mp hi₁_mem
  have hq₀ : (SemiprimeSieve.nthSemiprimeDistinct i₀ : ℤ) = (n : ℤ) + h m₀ := by
    rw [← hm₀_idx]
    exact hidx_val m₀ hm₀
  have hq₁ : (SemiprimeSieve.nthSemiprimeDistinct i₁ : ℤ) = (n : ℤ) + h m₁ := by
    rw [← hm₁_idx]
    exact hidx_val m₁ hm₁
  refine ⟨i₀, ?_, ?_⟩
  · have hsup : (h m₀).natAbs ≤ Finset.univ.sup fun j : Fin k ↦ (h j).natAbs :=
      Finset.le_sup (f := fun j : Fin k ↦ (h j).natAbs) (Finset.mem_univ m₀)
    have hneg_abs : -((h m₀).natAbs : ℤ) ≤ h m₀ := by
      rcases Int.natAbs_eq (h m₀) with h_eq | h_eq <;> omega
    have hN_int : (N : ℤ) ≤ (SemiprimeSieve.nthSemiprimeDistinct i₀ : ℤ) +
        ((Finset.univ.sup fun j : Fin k ↦ (h j).natAbs : ℕ) : ℤ) := by
      have h1 : (N : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn_ge
      have h2 : ((h m₀).natAbs : ℤ) ≤
          ((Finset.univ.sup fun j : Fin k ↦ (h j).natAbs : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hsup
      linarith
    have hN_nat : N ≤ SemiprimeSieve.nthSemiprimeDistinct i₀ +
        Finset.univ.sup fun j : Fin k ↦ (h j).natAbs := by
      exact_mod_cast hN_int
    omega
  · have hmono := SemiprimeSieve.nthSemiprimeDistinct_strictMono.monotone
    have hle₁ : SemiprimeSieve.nthSemiprimeDistinct (i₀ + ρ) ≤
        SemiprimeSieve.nthSemiprimeDistinct i₁ := hmono hi_gap
    have hle₀ : SemiprimeSieve.nthSemiprimeDistinct i₀ ≤
        SemiprimeSieve.nthSemiprimeDistinct i₁ := hmono hi₀_le_i₁
    have hdiff_nat : SemiprimeSieve.nthSemiprimeDistinct (i₀ + ρ) -
          SemiprimeSieve.nthSemiprimeDistinct i₀ ≤
        SemiprimeSieve.nthSemiprimeDistinct i₁ - SemiprimeSieve.nthSemiprimeDistinct i₀ := by
      omega
    have hdiff_int : ((SemiprimeSieve.nthSemiprimeDistinct i₁ -
          SemiprimeSieve.nthSemiprimeDistinct i₀ : ℕ) : ℤ) = h m₁ - h m₀ := by
      rw [Int.ofNat_sub hle₀, hq₁, hq₀]
      ring
    have hdiam_le : ((SemiprimeSieve.nthSemiprimeDistinct i₁ -
          SemiprimeSieve.nthSemiprimeDistinct i₀ : ℕ) : ℤ) ≤
        (SemiprimeSieve.tupleDiam h : ℤ) := by
      rw [hdiff_int]
      have h1 : h m₁ - h m₀ ≤ ((h m₁ - h m₀).natAbs : ℤ) := Int.le_natAbs
      have h2 : ((h m₁ - h m₀).natAbs : ℤ) ≤ (SemiprimeSieve.tupleDiam h : ℤ) :=
        Int.ofNat_le.mpr (SemiprimeSieve.natAbs_sub_le_tupleDiam h m₁ m₀)
      exact h1.trans h2
    have hdiam_nat : SemiprimeSieve.nthSemiprimeDistinct i₁ -
        SemiprimeSieve.nthSemiprimeDistinct i₀ ≤ SemiprimeSieve.tupleDiam h := by
      exact_mod_cast hdiam_le
    exact hdiff_nat.trans hdiam_nat

/-! ### Proposition 3.1 (`prop:sono-criterion`, `eq:sono-positive`) -/

/-- **Proposition 3.1** (`prop:sono-criterion`, `eq:sono-positive`): under
$\mathrm{BV}[\theta, \mathcal{P}]$ and $\mathrm{BV}[\theta, E_2]$ with $0 < \theta \le 1$,
if $0 < \eta < \min\{1/4, \theta/2\}$ and $F$ is smooth and supported on $\mathcal{R}_k$ with
$\mathcal{E}_{k,\eta}(F) - \frac{\rho\theta}{2} I_k(F) > 0$, then there exists an auxiliary loss
$\delta > 0$ and a $W$-trick coprime residue choice $\nu_0$ such that $S(N, \rho) > 0$ for all
sufficiently large $N$, and consequently $H_\rho(E_2) \le \mathrm{diam}(\mathcal{H})$. -/
theorem sono_positivity_criterion
    {k : ℕ} (hk : 2 ≤ k) {h : Fin k → ℤ} (hh : SemiprimeSieve.IsAdmissibleTuple h)
    {θ η : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbvP : SemiprimeSieve.BombieriVinogradovPrimes θ)
    (hbvE : SemiprimeSieve.BombieriVinogradovSemiprime θ)
    (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2))
    (ρ : ℕ) {F : (Fin k → ℝ) → ℝ}
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0)
    (hpos : 0 < SemiprimeSieve.sonoFunctionalE k θ η F -
      ((ρ : ℝ) * θ / 2) * SemiprimeSieve.sonoIntegralI k F) :
    (∃ δ : ℝ, 0 < δ ∧ δ < θ / 2 ∧ η < min (1 / 4) (θ / 2 - δ) ∧
      ∃ ν₀ : ℕ → ℤ,
        (∀ N m, IsCoprime (ν₀ N + h m) (SemiprimeSieve.wTrickModulus N : ℤ)) ∧
        ∀ᶠ N : ℕ in Filter.atTop,
          0 < SemiprimeSieve.sonoSieveSum h θ η δ (ν₀ N) ρ N F) ∧
      SemiprimeSieve.clusterGapLimInf ρ ≤ (SemiprimeSieve.tupleDiam h : ENNReal) := by
  have hF_lp : MemLp (SemiprimeSieve.extendSimplex F) 2 volume :=
    memLp_extendSimplex_of_contDiff hF_smooth
  obtain ⟨δ, hδ₀, hδ₁, hη_del, hpos_del⟩ :=
    exists_delta_sonoFunctionalE_sub_pos hθ₀ hθ₁ hη₀ hη₁ ρ hF_lp hpos
  let ν₀ : ℕ → ℤ := fun N ↦ Classical.choose (hh.exists_coprime_wTrickModulus N)
  have hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (SemiprimeSieve.wTrickModulus N : ℤ) :=
    fun N m ↦ Classical.choose_spec (hh.exists_coprime_wTrickModulus N) m
  have hevent : ∀ᶠ N : ℕ in Filter.atTop,
      0 < SemiprimeSieve.sonoSieveSum h θ η δ (ν₀ N) ρ N F :=
    PaperLib.SemiprimeSieve.eventually_sonoSieveSum_pos hk hh hθ₀ hθ₁ hbvP hbvE hδ₀ hδ₁ hη₀
      hη_del ρ hF_smooth hF_supp hν₀ hpos_del
  refine ⟨⟨δ, hδ₀, hδ₁, hη_del, ν₀, hν₀, hevent⟩, ?_⟩
  rw [SemiprimeSieve.clusterGapLimInf_def]
  refine Filter.liminf_le_of_frequently_le' ?_
  rw [Filter.frequently_atTop]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hevent
  intro M
  let H : ℕ := Finset.univ.sup fun j : Fin k ↦ (h j).natAbs
  let N : ℕ := max N₀ (SemiprimeSieve.nthSemiprimeDistinct M + H)
  have hS_pos : 0 < SemiprimeSieve.sonoSieveSum h θ η δ (ν₀ N) ρ N F :=
    hN₀ N (le_max_left _ _)
  obtain ⟨i₀, hi₀_ge, hi₀_gap⟩ := exists_cluster_of_sonoSieveSum_pos hh hS_pos
  have hM_le_q :
      SemiprimeSieve.nthSemiprimeDistinct M ≤ SemiprimeSieve.nthSemiprimeDistinct i₀ := by
    have hMH : SemiprimeSieve.nthSemiprimeDistinct M + H ≤ N := le_max_right _ _
    dsimp only [H] at hMH
    omega
  have hM_le : M ≤ i₀ :=
    SemiprimeSieve.nthSemiprimeDistinct_strictMono.le_iff_le.mp hM_le_q
  exact ⟨i₀, hM_le, Nat.cast_le.mpr hi₀_gap⟩

/-- Direct cluster-gap corollary of Proposition 3.1 (`prop:sono-criterion`): positivity of
$\mathcal{E}_{k,\eta}(F) - \frac{\rho\theta}{2} I_k(F)$ implies
$H_\rho(E_2) \le \mathrm{diam}(\mathcal{H})$. -/
theorem clusterGapLimInf_le_tupleDiam_of_sono_pos
    {k : ℕ} (hk : 2 ≤ k) {h : Fin k → ℤ} (hh : SemiprimeSieve.IsAdmissibleTuple h)
    {θ η : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbvP : SemiprimeSieve.BombieriVinogradovPrimes θ)
    (hbvE : SemiprimeSieve.BombieriVinogradovSemiprime θ)
    (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2))
    (ρ : ℕ) {F : (Fin k → ℝ) → ℝ}
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0)
    (hpos : 0 < SemiprimeSieve.sonoFunctionalE k θ η F -
      ((ρ : ℝ) * θ / 2) * SemiprimeSieve.sonoIntegralI k F) :
    SemiprimeSieve.clusterGapLimInf ρ ≤ (SemiprimeSieve.tupleDiam h : ENNReal) :=
  (sono_positivity_criterion hk hh hθ₀ hθ₁ hbvP hbvE hη₀ hη₁ ρ hF_smooth hF_supp hpos).2

end Papers.arxiv_2609_35548
