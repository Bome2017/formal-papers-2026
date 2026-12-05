module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamdi Joudeh, Vincent Y. F. Tan, "On the
   Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity",
   arXiv:2610.05791 (v1), https://arxiv.org/abs/2610.05791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05791.Criterion

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section II-A & II-B: Dual Domain, Joint-Distribution Simplex, and Lemma 3

Formalizes Section II-A and the remaining results of Section II-B, including `\label{eq:C_inf}`,
joint-distribution convexity and
compactness, attainability of the minima defining $K_{\mathrm{DK}}(R)$ and $K_{\mathrm{O}}(R)$,
and Lemma 3 of Hamdi Joudeh and
Vincent Y. F. Tan, *"On the Tightness of Omura's Strong Converse Exponent and Critical Rates Above
Capacity"* (`arXiv:2610.05791v1`).

## Main declarations and results

- Section II-A & II-B (Dual domain and order-infinity Rényi capacity limit):
  - `Papers.arxiv_2610_05791.max_zero_eq_sSup_Icc`,
    `Papers.arxiv_2610_05791.dueckKornerObjReal_eq_sSup_dual`:
    dual representation of $|R - I(P, V)|^+$ and of the Dueck–Körner objective.
  - `Papers.arxiv_2610_05791.neg_renyiCapacityInf_le_gallagerE0_neg_one`,
    `Papers.arxiv_2610_05791.gallagerE0_neg_one_of_forall_ne_zero`,
    `Papers.arxiv_2610_05791.sInf_gallagerE0_neg_one`,
    `Papers.arxiv_2610_05791.sInf_condKLDivReal_sub_channelMutualInfoNat`
    (`\label{eq:inner_min}` at $\rho = -1$ and `\label{eq:C_inf}`):
    $\min_{P, V} \{ D(V \Vert W \mid P) - I(P, V) \} = \min_P E_0(-1, P) = -C_\infty(W)$.
  - `Papers.arxiv_2610_05791.endpointLine_le_arimotoExponent`:
    $K_\infty(R) \le K_{\mathrm{A}}(R)$.
- Joint-distribution representation, compactness, and convexity:
  - `Papers.arxiv_2610_05791.jointTable`, `Papers.arxiv_2610_05791.jointTableMutualInfo`,
    `Papers.arxiv_2610_05791.jointTableCondKLDiv`,
    `Papers.arxiv_2610_05791.absContJointTableSet`,
    `Papers.arxiv_2610_05791.mlJointTableSet`.
  - `Papers.arxiv_2610_05791.exists_dueckKornerObjReal_eq_dueckKornerExponent`,
    `Papers.arxiv_2610_05791.exists_mem_omuraFeasibleSet_condKLDivReal_eq_omuraExponent`:
    attainment of the minima defining $K_{\mathrm{DK}}(R)$ and $K_{\mathrm{O}}(R)$.
  - `Papers.arxiv_2610_05791.exists_convex_comb_pair_of_isCondAbsCont`:
    joint-distribution convex combination $(P_t, V_t)$ with segment convexity of
    $D(V \Vert W \mid P) - I(P, V)$ and intermediate
    value property for $I(P_t, V_t)$.
- Section II-B, Lemma 3:
  - `Papers.arxiv_2610_05791.image_jointTable_mlMinimizerSet`,
    `Papers.arxiv_2610_05791.convex_mlJointTableSet`,
    `Papers.arxiv_2610_05791.isCompact_mlJointTableSet`:
    viewed as a set of joint distributions $P \times V$, $\mathcal{M}$ is convex and compact.
  - `exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_lowerCriticalRate`,
    `exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_upperThresholdRate`,
    `Papers.arxiv_2610_05791.image_channelMutualInfoNat_mlMinimizerSet`:
    $R_\star$ and $R^\star$ are attained on $\mathcal{M}$ and
    $\{ I(P, V) : (P, V) \in \mathcal{M} \} = [R_\star, R^\star]$.
  - `Papers.arxiv_2610_05791.renyiCapacityInf_le_lowerCriticalRate`,
    `Papers.arxiv_2610_05791.lowerCriticalRate_le_upperThresholdRate`,
    `Papers.arxiv_2610_05791.upperThresholdRate_le_min_log_card_entropy`,
    `Papers.arxiv_2610_05791.interval_rate_bounds`:
    $C_\infty(W) \le R_\star \le R^\star \le \min\{\log |\mathcal{X}|, H(Q^\star)\}$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_05791

variable {X Y : Type*}

/-! ### Section II-A & II-B: Dual representation and order-infinity Rényi capacity limit -/

/-- For every real number $t$, $|t|^+ = \max(0, t) = \sup_{\rho \in [-1, 0]} (-\rho t)$
(Section II-A, line 256). -/
theorem max_zero_eq_sSup_Icc (t : ℝ) :
    max 0 t = sSup ((fun ρ : ℝ ↦ -ρ * t) '' Set.Icc (-1) 0) := by
  have hbound : ∀ ρ ∈ Set.Icc (-1 : ℝ) 0, -ρ * t ≤ max 0 t := by
    intro ρ hρ
    rcases le_total 0 t with ht | ht
    · have h1 : -ρ * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith [hρ.1]) ht
      exact h1.trans (by rw [one_mul]; exact le_max_right 0 t)
    · have h1 : -ρ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hρ.2]) ht
      exact h1.trans (le_max_left 0 t)
  apply le_antisymm
  · refine max_le ?_ ?_
    · refine le_csSup ⟨max 0 t, ?_⟩ ⟨0, ⟨by norm_num, le_rfl⟩, by ring⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hbound ρ hρ
    · refine le_csSup ⟨max 0 t, ?_⟩ ⟨-1, ⟨le_rfl, by norm_num⟩, by ring⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hbound ρ hρ
  · refine csSup_le ⟨0, ⟨0, ⟨by norm_num, le_rfl⟩, by ring⟩⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hbound ρ hρ

/-- **Section II-A pointwise dual identity** (`\label{eq:dual_minmax}`, `main.tex:252`):
for every pair $(P, V)$ and rate $R$,
$$D(V \Vert W \mid P) + |R - I(P, V)|^+ =
\sup_{\rho \in [-1, 0]} \big\{ D(V \Vert W \mid P) + \rho (I(P, V) - R) \big\}.$$ -/
theorem dueckKornerObjReal_eq_sSup_dual [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) (P : PMF X) (V : DiscreteChannel X Y) :
    dueckKornerObjReal W R P V =
      sSup ((fun ρ : ℝ ↦ condKLDivReal P V W + ρ * (channelMutualInfoNat P V - R)) ''
        Set.Icc (-1) 0) := by
  rw [dueckKornerObjReal_def]
  have hbound : ∀ ρ ∈ Set.Icc (-1 : ℝ) 0,
      condKLDivReal P V W + ρ * (channelMutualInfoNat P V - R) ≤
        condKLDivReal P V W + max 0 (R - channelMutualInfoNat P V) := by
    intro ρ hρ
    have h1 : ρ * (channelMutualInfoNat P V - R) = -ρ * (R - channelMutualInfoNat P V) := by ring
    rw [h1]
    rcases le_total 0 (R - channelMutualInfoNat P V) with ht | ht
    · have h2 : -ρ * (R - channelMutualInfoNat P V) ≤ 1 * (R - channelMutualInfoNat P V) :=
        mul_le_mul_of_nonneg_right (by linarith [hρ.1]) ht
      linarith [le_max_right 0 (R - channelMutualInfoNat P V)]
    · have h2 : -ρ * (R - channelMutualInfoNat P V) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hρ.2]) ht
      linarith [le_max_left 0 (R - channelMutualInfoNat P V)]
  apply le_antisymm
  · rcases le_total 0 (R - channelMutualInfoNat P V) with ht | ht
    · rw [max_eq_right ht]
      refine le_csSup ⟨condKLDivReal P V W + max 0 (R - channelMutualInfoNat P V), ?_⟩
        ⟨-1, ⟨le_rfl, by norm_num⟩, by ring⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hbound ρ hρ
    · rw [max_eq_left ht]
      refine le_csSup ⟨condKLDivReal P V W + max 0 (R - channelMutualInfoNat P V), ?_⟩
        ⟨0, ⟨by norm_num, le_rfl⟩, by ring⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hbound ρ hρ
  · refine csSup_le ⟨condKLDivReal P V W, ⟨0, ⟨by norm_num, le_rfl⟩, by ring⟩⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hbound ρ hρ

/-- For every input distribution `P : PMF X`, `-renyiCapacityInf W ≤ gallagerE0 W (-1) P`
(Section II-B, lines 307–310). -/
theorem neg_renyiCapacityInf_le_gallagerE0_neg_one [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (P : PMF X) :
    -renyiCapacityInf W ≤ gallagerE0 W (-1) P := by
  rw [gallagerE0_def, renyiCapacityInf_def]
  simp only [↓reduceIte, neg_le_neg_iff]
  have hpos : 0 < ∑ y : Y, (⨆ x : {x : X // P x ≠ 0}, W x.1 y).toReal := by
    obtain ⟨x₀, hx₀⟩ := P.support_nonempty
    have h1 : 1 ≤ ∑ y : Y, (⨆ x : {x : X // P x ≠ 0}, W x.1 y).toReal := by
      rw [← PMF.sum_toReal_eq_one (W x₀)]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have htop : (⨆ x : {x : X // P x ≠ 0}, W x.1 y) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x ↦ PMF.coe_le_one (W x.1) y)
      exact ENNReal.toReal_mono htop
        (le_iSup (fun x : {x : X // P x ≠ 0} ↦ W x.1 y) ⟨x₀, hx₀⟩)
    exact lt_of_lt_of_le zero_lt_one h1
  refine Real.log_le_log hpos ?_
  rw [sumColMax_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [colMax_def]
  have htop : (⨆ x : X, W x y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x ↦ PMF.coe_le_one (W x) y)
  exact ENNReal.toReal_mono htop (iSup_le fun x ↦ le_iSup (fun x' : X ↦ W x' y) x.1)

/-- For any input distribution `P : PMF X` with full support (`∀ x, P x ≠ 0`),
$E_0(-1, P) = -C_\infty(W)$ (Section II-B, lines 307–312). -/
theorem gallagerE0_neg_one_of_forall_ne_zero [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {P : PMF X} (hP : ∀ x : X, P x ≠ 0) :
    gallagerE0 W (-1) P = -renyiCapacityInf W := by
  rw [gallagerE0_def, renyiCapacityInf_def, sumColMax_def]
  simp only [↓reduceIte]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [colMax_def]
  congr 1
  exact le_antisymm
    (iSup_le fun x ↦ le_iSup (fun x' : X ↦ W x' y) x.1)
    (iSup_le fun x ↦ le_iSup (fun x' : {x : X // P x ≠ 0} ↦ W x'.1 y) ⟨x, hP x⟩)

/-- **Order-$\infty$ Rényi capacity identity** (`\label{eq:C_inf}`, `main.tex:310`):
$\min_P E_0(-1, P) = -C_\infty(W) = -\log \sum_y \max_x W(y \mid x)$. -/
theorem sInf_gallagerE0_neg_one [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    sInf (Set.range (gallagerE0 W (-1))) = -renyiCapacityInf W := by
  have hunif : ∀ x : X, PMF.uniformFintype X x ≠ 0 := by
    intro x
    rw [PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  apply le_antisymm
  · refine csInf_le ⟨-renyiCapacityInf W, ?_⟩
      ⟨PMF.uniformFintype X, gallagerE0_neg_one_of_forall_ne_zero W hunif⟩
    rintro _ ⟨P, rfl⟩
    exact neg_renyiCapacityInf_le_gallagerE0_neg_one W P
  · refine le_csInf ⟨_, ⟨PMF.uniformFintype X, rfl⟩⟩ ?_
    rintro _ ⟨P, rfl⟩
    exact neg_renyiCapacityInf_le_gallagerE0_neg_one W P

/-- **Inner minimization at $\rho = -1$** (`\label{eq:inner_min}`, `main.tex:263, 363`):
$$\inf_{(P, V) : P \times V \ll P \times W} \{ D(V \Vert W \mid P) - I(P, V) \} =
\min_P E_0(-1, P) = -C_\infty(W).$$ -/
theorem sInf_condKLDivReal_sub_channelMutualInfoNat [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    sInf ((fun PV : PMF X × DiscreteChannel X Y ↦
        condKLDivReal PV.1 PV.2 W - channelMutualInfoNat PV.1 PV.2) ''
      {PV | IsCondAbsCont PV.1 PV.2 W}) = -renyiCapacityInf W := by
  obtain ⟨⟨P₀, V₀⟩, hPV₀⟩ := mlMinimizerSet_nonempty W
  have hA₀ : IsCondAbsCont P₀ V₀ W := isCondAbsCont_of_mem_mlMinimizerSet hPV₀
  have hEq₀ : condKLDivReal P₀ V₀ W - channelMutualInfoNat P₀ V₀ = -renyiCapacityInf W :=
    (condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff hA₀).mpr hPV₀
  apply le_antisymm
  · refine csInf_le ⟨-renyiCapacityInf W, ?_⟩ ⟨(P₀, V₀), hA₀, hEq₀⟩
    rintro _ ⟨⟨P, V⟩, hA, rfl⟩
    exact neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat hA
  · refine le_csInf ⟨_, ⟨(P₀, V₀), hA₀, rfl⟩⟩ ?_
    rintro _ ⟨⟨P, V⟩, hA, rfl⟩
    exact neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat hA

/-- Evaluated at a pure input distribution `PMF.pure x₀`, Gallager's function vanishes for all
$\rho \in [-1, 0]$: $E_0(\rho, \delta_{x_0}) = 0$. -/
theorem gallagerE0_pure [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 0) (x₀ : X) :
    gallagerE0 W ρ (PMF.pure x₀) = 0 := by
  classical
  rw [gallagerE0_def]
  split_ifs with hρ1
  · have hsum : (∑ y : Y, (⨆ x : {x : X // PMF.pure x₀ x ≠ 0}, W x.1 y).toReal) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun y _ ↦ ?_) (PMF.sum_toReal_eq_one (W x₀))
      congr 1
      refine le_antisymm (iSup_le fun x ↦ ?_) ?_
      · have hx : x.1 = x₀ := by
          have hne := x.2
          rw [PMF.pure_apply] at hne
          by_contra hne'
          simp [hne'] at hne
        rw [hx]
      · exact le_iSup (fun x : {x : X // PMF.pure x₀ x ≠ 0} ↦ W x.1 y)
          ⟨x₀, by simp [PMF.pure_apply]⟩
    rw [hsum, Real.log_one, neg_zero]
  · have h1ρ : 0 < 1 + ρ :=
      lt_of_le_of_ne (by linarith [hρ.1]) (Ne.symm (by intro h; apply hρ1; linarith))
    have hsum :
        (∑ y : Y,
          (∑ x : X, (PMF.pure x₀ x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun y _ ↦ ?_) (PMF.sum_toReal_eq_one (W x₀))
      rw [Finset.sum_eq_single x₀]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel h1ρ.ne', Real.rpow_one]
      · intro x _ hx
        simp [PMF.pure_apply, hx]
      · intro habs
        exact False.elim (habs (Finset.mem_univ x₀))
    rw [hsum, Real.log_one, neg_zero]

/-- For every $\rho \in [-1, 0]$ and every input distribution `P : PMF X`,
$-C_\infty(W) \le E_0(\rho, P)$. -/
theorem neg_renyiCapacityInf_le_gallagerE0 [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 0) (P : PMF X) :
    -renyiCapacityInf W ≤ gallagerE0 W ρ P := by
  by_cases hρ1 : ρ = -1
  · subst hρ1
    exact neg_renyiCapacityInf_le_gallagerE0_neg_one W P
  · have h1ρ : 0 < 1 + ρ :=
      lt_of_le_of_ne (by linarith [hρ.1]) (Ne.symm (by intro h; apply hρ1; linarith))
    rw [gallagerE0_def, renyiCapacityInf_def]
    simp only [hρ1, ↓reduceIte, neg_le_neg_iff]
    have hsum_pos :
        0 < ∑ y : Y, (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
      obtain ⟨x₀, hx₀⟩ := P.support_nonempty
      obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
      have hPx₀ : 0 < (P x₀).toReal := ENNReal.toReal_pos hx₀ (P.apply_ne_top x₀)
      have hWy₀ : 0 < (W x₀ y₀).toReal := ENNReal.toReal_pos hy₀ ((W x₀).apply_ne_top y₀)
      have hinner : 0 < ∑ x : X, (P x).toReal * (W x y₀).toReal ^ (1 / (1 + ρ)) :=
        lt_of_lt_of_le (mul_pos hPx₀ (Real.rpow_pos_of_pos hWy₀ _))
          (Finset.single_le_sum
            (f := fun x : X ↦ (P x).toReal * (W x y₀).toReal ^ (1 / (1 + ρ)))
            (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (Real.rpow_nonneg ENNReal.toReal_nonneg _))
            (Finset.mem_univ x₀))
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hinner _)
        (Finset.single_le_sum
          (f := fun y : Y ↦
            (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))
          (fun y _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun x _ ↦
              mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)) _)
          (Finset.mem_univ y₀))
    refine Real.log_le_log hsum_pos ?_
    rw [sumColMax_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hinner_le :
        ∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ)) ≤
          (colMax W y) ^ (1 / (1 + ρ)) := by
      calc
        ∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))
          ≤ ∑ x : X, (P x).toReal * (colMax W y) ^ (1 / (1 + ρ)) := by
              refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              exact Real.rpow_le_rpow ENNReal.toReal_nonneg
                (toReal_apply_le_colMax W x y) (one_div_nonneg.mpr h1ρ.le)
        _ = (colMax W y) ^ (1 / (1 + ρ)) := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one P, one_mul]
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      hinner_le h1ρ.le
    rwa [← Real.rpow_mul (colMax_nonneg W y), one_div_mul_cancel h1ρ.ne', Real.rpow_one] at hpow

/-- The endpoint line $K_\infty(R) = R - C_\infty(W)$ is a lower bound on Arimoto's strong converse
exponent $K_{\mathrm{A}}(R)$ (Section II-A, Eqs. (12)–(13)). -/
theorem endpointLine_le_arimotoExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    endpointLine W R ≤ arimotoExponent W R := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [arimotoExponent_def, endpointLine_def]
  have hbdd : BddAbove
      ((fun ρ : ℝ ↦ -ρ * R + sInf (Set.range (gallagerE0 W ρ))) '' Set.Icc (-1) 0) := by
    refine ⟨|R|, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    have hρR : -ρ * R ≤ |R| := by
      have h1 : |-ρ| ≤ 1 := by
        rw [abs_neg, abs_of_nonpos hρ.2]
        linarith [hρ.1]
      calc
        -ρ * R ≤ |-ρ * R| := le_abs_self _
        _ = |-ρ| * |R| := abs_mul _ _
        _ ≤ 1 * |R| := mul_le_mul_of_nonneg_right h1 (abs_nonneg R)
        _ = |R| := one_mul _
    have hsInf_le : sInf (Set.range (gallagerE0 W ρ)) ≤ 0 := by
      rw [← gallagerE0_pure W hρ x₀]
      exact csInf_le ⟨-renyiCapacityInf W, by
        rintro _ ⟨P, rfl⟩
        exact neg_renyiCapacityInf_le_gallagerE0 W hρ P⟩ ⟨PMF.pure x₀, rfl⟩
    linarith
  have hmem : R - renyiCapacityInf W ∈
      ((fun ρ : ℝ ↦ -ρ * R + sInf (Set.range (gallagerE0 W ρ))) '' Set.Icc (-1) 0) := by
    refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
    dsimp only
    rw [sInf_gallagerE0_neg_one]
    ring
  exact le_csSup hbdd hmem

/-! ### Joint-distribution table simplex, continuous functionals, and compactness -/

/-- Real joint probability table $J(x, y) := P(x) V(y \mid x)$ of an input distribution `P : PMF X`
and channel `V : DiscreteChannel X Y`. -/
def jointTable (P : PMF X) (V : DiscreteChannel X Y) : X × Y → ℝ :=
  fun p ↦ (P p.1).toReal * (V p.1 p.2).toReal

/-- Definitional unfolding of `jointTable`. -/
lemma jointTable_def (P : PMF X) (V : DiscreteChannel X Y) :
    jointTable P V = fun p ↦ (P p.1).toReal * (V p.1 p.2).toReal := by rfl

/-- Evaluation of `jointTable P V p`. -/
@[simp, grind =]
theorem jointTable_apply (P : PMF X) (V : DiscreteChannel X Y) (p : X × Y) :
    jointTable P V p = (P p.1).toReal * (V p.1 p.2).toReal := by rfl

/-- Every entry of `jointTable P V` is nonnegative. -/
theorem jointTable_nonneg (P : PMF X) (V : DiscreteChannel X Y) (p : X × Y) :
    0 ≤ jointTable P V p :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Row sum of `jointTable P V` at input `x` equals `(P x).toReal`. -/
theorem sum_snd_jointTable [Fintype Y]
    (P : PMF X) (V : DiscreteChannel X Y) (x : X) :
    (∑ y : Y, jointTable P V (x, y)) = (P x).toReal := by
  simp_rw [jointTable_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Column sum of `jointTable P V` at output `y` equals `(channelOutputPMF P V y).toReal`. -/
theorem sum_fst_jointTable [Fintype X]
    (P : PMF X) (V : DiscreteChannel X Y) (y : Y) :
    (∑ x : X, jointTable P V (x, y)) = (channelOutputPMF P V y).toReal := by
  rw [toReal_channelOutputPMF_apply]
  rfl

/-- Total sum of `jointTable P V` over `X × Y` equals $1$. -/
theorem sum_jointTable [Fintype X] [Fintype Y]
    (P : PMF X) (V : DiscreteChannel X Y) :
    (∑ p : X × Y, jointTable P V p) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_snd_jointTable, PMF.sum_toReal_eq_one]

/-- Mutual information functional $I_{\mathrm{joint}}(J) = H(J_X) + H(J_Y) - H(J)$ on joint tables
`J : X × Y → ℝ`. -/
def jointTableMutualInfo [Fintype X] [Fintype Y] (J : X × Y → ℝ) : ℝ :=
  (∑ x : X, Real.negMulLog (∑ y : Y, J (x, y))) +
    (∑ y : Y, Real.negMulLog (∑ x : X, J (x, y))) -
    (∑ p : X × Y, Real.negMulLog (J p))

/-- Definitional unfolding of `jointTableMutualInfo`. -/
lemma jointTableMutualInfo_def [Fintype X] [Fintype Y] (J : X × Y → ℝ) :
    jointTableMutualInfo J =
      (∑ x : X, Real.negMulLog (∑ y : Y, J (x, y))) +
        (∑ y : Y, Real.negMulLog (∑ x : X, J (x, y))) -
        (∑ p : X × Y, Real.negMulLog (J p)) := by rfl

/-- `jointTableMutualInfo` evaluated on `jointTable P V` equals `channelMutualInfoNat P V`. -/
@[simp]
theorem jointTableMutualInfo_jointTable [Fintype X] [Fintype Y]
    (P : PMF X) (V : DiscreteChannel X Y) :
    jointTableMutualInfo (jointTable P V) = channelMutualInfoNat P V := by
  rw [channelMutualInfoNat_eq_pmfMutualInfo_channelJointPMF,
    PaperLib.InformationTheory.pmfMutualInfo_def,
    map_fst_channelJointPMF, map_snd_channelJointPMF, jointTableMutualInfo_def,
    pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [sum_snd_jointTable, sum_fst_jointTable, channelJointPMF_apply, ENNReal.toReal_mul]
  rfl

/-- `jointTableMutualInfo` is continuous on `X × Y → ℝ`. -/
theorem continuous_jointTableMutualInfo [Fintype X] [Fintype Y] :
    Continuous (jointTableMutualInfo (X := X) (Y := Y)) := by
  unfold jointTableMutualInfo
  fun_prop

/-- Conditional KL divergence functional
$D_{\mathrm{joint}}(J \Vert W) = H(J_X) - H(J) - \sum_{x, y} J(x, y) \log W(y \mid x)$ on joint
tables `J : X × Y → ℝ`. -/
def jointTableCondKLDiv [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (J : X × Y → ℝ) : ℝ :=
  (∑ x : X, Real.negMulLog (∑ y : Y, J (x, y))) -
    (∑ p : X × Y, Real.negMulLog (J p)) -
    (∑ x : X, ∑ y : Y, J (x, y) * Real.log (W x y).toReal)

/-- Definitional unfolding of `jointTableCondKLDiv`. -/
lemma jointTableCondKLDiv_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (J : X × Y → ℝ) :
    jointTableCondKLDiv W J =
      (∑ x : X, Real.negMulLog (∑ y : Y, J (x, y))) -
        (∑ p : X × Y, Real.negMulLog (J p)) -
        (∑ x : X, ∑ y : Y, J (x, y) * Real.log (W x y).toReal) := by rfl

/-- When `IsCondAbsCont P V W` holds, `jointTableCondKLDiv W (jointTable P V)` equals
`condKLDivReal P V W`. -/
theorem jointTableCondKLDiv_jointTable [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    jointTableCondKLDiv W (jointTable P V) = condKLDivReal P V W := by
  have hjoint := pmfShannonEntropyReal_channelJointPMF P V
  rw [condKLDivReal_eq_neg_sum_entropy_sub h, jointTableCondKLDiv_def]
  have hHP : (∑ x : X, Real.negMulLog (∑ y : Y, jointTable P V (x, y))) =
      pmfShannonEntropyReal P := by
    simp_rw [sum_snd_jointTable, pmfShannonEntropyReal_def]
  have hHJ : (∑ p : X × Y, Real.negMulLog (jointTable P V p)) =
      pmfShannonEntropyReal (channelJointPMF P V) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul]
    rfl
  rw [hHP, hHJ, hjoint]
  simp_rw [jointTable_apply]
  ring

/-- `jointTableCondKLDiv W` is continuous on `X × Y → ℝ`. -/
theorem continuous_jointTableCondKLDiv [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    Continuous (jointTableCondKLDiv W) := by
  unfold jointTableCondKLDiv
  fun_prop

/-- Exact difference identity on joint tables (analogous to `\label{eq:g_expression}`,
`main.tex:347`):
$$D_{\mathrm{joint}}(J \Vert W) - I_{\mathrm{joint}}(J) =
-\sum_{y \in \mathcal{Y}} \mathrm{negMulLog}\Big(\sum_{x \in \mathcal{X}} J(x, y)\Big) -
\sum_{x, y} J(x, y) \log W(y \mid x).$$ -/
theorem jointTableCondKLDiv_sub_jointTableMutualInfo [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (J : X × Y → ℝ) :
    jointTableCondKLDiv W J - jointTableMutualInfo J =
      -(∑ y : Y, Real.negMulLog (∑ x : X, J (x, y))) -
        (∑ x : X, ∑ y : Y, J (x, y) * Real.log (W x y).toReal) := by
  rw [jointTableCondKLDiv_def, jointTableMutualInfo_def]
  ring

/-- **Joint convexity of $D_{\mathrm{joint}}(J \Vert W) - I_{\mathrm{joint}}(J)$**
(Section II-B, `main.tex:363`, and Section III):
for any two nonnegative joint tables `J₀, J₁ : X × Y → ℝ` and any $t \in [0, 1]$,
$$D_{\mathrm{joint}}((1 - t) J_0 + t J_1 \Vert W) - I_{\mathrm{joint}}((1 - t) J_0 + t J_1) \le
(1 - t) (D_{\mathrm{joint}}(J_0 \Vert W) - I_{\mathrm{joint}}(J_0)) +
t (D_{\mathrm{joint}}(J_1 \Vert W) - I_{\mathrm{joint}}(J_1)).$$ -/
theorem jointTableCondKLDiv_sub_jointTableMutualInfo_convex_comb_le
    [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {J₀ J₁ : X × Y → ℝ}
    (hJ₀ : ∀ p, 0 ≤ J₀ p) (hJ₁ : ∀ p, 0 ≤ J₁ p)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    jointTableCondKLDiv W (fun p ↦ (1 - t) * J₀ p + t * J₁ p) -
        jointTableMutualInfo (fun p ↦ (1 - t) * J₀ p + t * J₁ p) ≤
      (1 - t) * (jointTableCondKLDiv W J₀ - jointTableMutualInfo J₀) +
        t * (jointTableCondKLDiv W J₁ - jointTableMutualInfo J₁) := by
  simp_rw [jointTableCondKLDiv_sub_jointTableMutualInfo]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1t_add : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hent :
      (1 - t) * (∑ y : Y, Real.negMulLog (∑ x : X, J₀ (x, y))) +
        t * (∑ y : Y, Real.negMulLog (∑ x : X, J₁ (x, y))) ≤
      ∑ y : Y, Real.negMulLog (∑ x : X, ((1 - t) * J₀ (x, y) + t * J₁ (x, y))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hsum_eq :
        (∑ x : X, ((1 - t) * J₀ (x, y) + t * J₁ (x, y))) =
          (1 - t) * (∑ x : X, J₀ (x, y)) + t * (∑ x : X, J₁ (x, y)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_eq]
    exact Real.concaveOn_negMulLog.2
      (Finset.sum_nonneg fun x _ ↦ hJ₀ (x, y))
      (Finset.sum_nonneg fun x _ ↦ hJ₁ (x, y))
      h1t ht0 h1t_add
  have hlin :
      (∑ x : X, ∑ y : Y,
        ((1 - t) * J₀ (x, y) + t * J₁ (x, y)) * Real.log (W x y).toReal) =
      (1 - t) * (∑ x : X, ∑ y : Y, J₀ (x, y) * Real.log (W x y).toReal) +
        t * (∑ x : X, ∑ y : Y, J₁ (x, y) * Real.log (W x y).toReal) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Polyhedron of valid joint probability tables $J : X \times Y \to \mathbb{R}$ that are
conditionally absolutely continuous with respect to `W` ($W(y \mid x) = 0 \Rightarrow
J(x, y) = 0$). -/
def absContJointTableSet [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) : Set (X × Y → ℝ) :=
  {J | (∀ p, 0 ≤ J p) ∧ (∑ p : X × Y, J p = 1) ∧
    ∀ x y, W x y = 0 → J (x, y) = 0}

/-- Definitional unfolding of `absContJointTableSet`. -/
lemma absContJointTableSet_def [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    absContJointTableSet W =
      {J | (∀ p, 0 ≤ J p) ∧ (∑ p : X × Y, J p = 1) ∧
        ∀ x y, W x y = 0 → J (x, y) = 0} := by rfl

/-- Membership in `absContJointTableSet W`. -/
@[simp, grind =]
theorem mem_absContJointTableSet_iff [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {J : X × Y → ℝ} :
    J ∈ absContJointTableSet W ↔
      (∀ p, 0 ≤ J p) ∧ (∑ p : X × Y, J p = 1) ∧
        ∀ x y, W x y = 0 → J (x, y) = 0 := by rfl

/-- If `IsCondAbsCont P V W` holds, then `jointTable P V ∈ absContJointTableSet W`. -/
theorem jointTable_mem_absContJointTableSet [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y} (h : IsCondAbsCont P V W) :
    jointTable P V ∈ absContJointTableSet W := by
  rw [mem_absContJointTableSet_iff]
  refine ⟨jointTable_nonneg P V, sum_jointTable P V, fun x y hW0 ↦ ?_⟩
  rw [jointTable_apply]
  by_cases hPx : P x = 0
  · simp [hPx]
  · have hVy : V x y = 0 := by
      by_contra hVy
      exact isCondAbsCont_iff.mp h x y hPx hVy hW0
    simp [hVy]

/-- Every joint table `J` with nonnegative entries and total sum $1$ is the `jointTable` of an
explicit pair `(P, V) : PMF X × DiscreteChannel X Y`; if moreover $W(y \mid x) = 0 \Rightarrow
J(x, y) = 0$, then `(P, V)` satisfies `IsCondAbsCont P V W`. -/
theorem exists_pair_of_jointTable [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {J : X × Y → ℝ}
    (hJ_nn : ∀ p, 0 ≤ J p) (hJ_sum : ∑ p : X × Y, J p = 1) :
    ∃ (P : PMF X) (V : DiscreteChannel X Y),
      jointTable P V = J ∧
        ((∀ x y, W x y = 0 → J (x, y) = 0) → IsCondAbsCont P V W) := by
  have hrow_nn : ∀ x : X, 0 ≤ ∑ y : Y, J (x, y) :=
    fun x ↦ Finset.sum_nonneg fun y _ ↦ hJ_nn (x, y)
  have hP_sum : ∑ x : X, ENNReal.ofReal (∑ y : Y, J (x, y)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hrow_nn x), ← Fintype.sum_prod_type,
      hJ_sum, ENNReal.ofReal_one]
  let P : PMF X := PMF.ofFintype (fun x : X ↦ ENNReal.ofReal (∑ y : Y, J (x, y))) hP_sum
  have hP_toReal : ∀ x : X, (P x).toReal = ∑ y : Y, J (x, y) := fun x ↦
    ENNReal.toReal_ofReal (hrow_nn x)
  have hV_sum : ∀ (x : X), (∑ y : Y, J (x, y) ≠ 0) →
      ∑ y : Y, ENNReal.ofReal (J (x, y) / ∑ y' : Y, J (x, y')) = 1 := fun x hx ↦ by
    have hpos : 0 < ∑ y : Y, J (x, y) := lt_of_le_of_ne (hrow_nn x) (Ne.symm hx)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (hJ_nn (x, y)) hpos.le),
      ← Finset.sum_div, div_self hx, ENNReal.ofReal_one]
  let V : DiscreteChannel X Y := fun x ↦
    @dite (PMF Y) (∑ y : Y, J (x, y) ≠ 0) (Classical.propDecidable _)
      (fun hx ↦ PMF.ofFintype
        (fun y : Y ↦ ENNReal.ofReal (J (x, y) / ∑ y' : Y, J (x, y')))
        (hV_sum x hx))
      (fun _ ↦ W x)
  have hJV : jointTable P V = J := by
    funext ⟨x, y⟩
    rw [jointTable_apply, hP_toReal x]
    dsimp only [V]
    split_ifs with hx
    · have hpos : 0 < ∑ y' : Y, J (x, y') := lt_of_le_of_ne (hrow_nn x) (Ne.symm hx)
      change (∑ y' : Y, J (x, y')) *
        (ENNReal.ofReal (J (x, y) / ∑ y' : Y, J (x, y'))).toReal = J (x, y)
      rw [ENNReal.toReal_ofReal (div_nonneg (hJ_nn (x, y)) hpos.le),
        mul_div_cancel₀ _ hx]
    · push Not at hx
      have hJxy0 : J (x, y) = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun y' _ ↦ hJ_nn (x, y')) (Finset.mem_univ y)).trans_eq hx)
          (hJ_nn (x, y))
      rw [hx, hJxy0, zero_mul]
  refine ⟨P, V, hJV, fun hW ↦ isCondAbsCont_iff.mpr fun x y hPx hVy ↦ ?_⟩
  have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
  have hVpos : 0 < (V x y).toReal := ENNReal.toReal_pos hVy ((V x).apply_ne_top y)
  have hJpos : 0 < J (x, y) := by
    rw [← hJV, jointTable_apply]
    exact mul_pos hPpos hVpos
  intro hW0
  exact hJpos.ne' (hW x y hW0)

/-- The image of `{PV | IsCondAbsCont PV.1 PV.2 W}` under `jointTable` is
`absContJointTableSet W`. -/
theorem image_jointTable_isCondAbsCont [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (fun PV : PMF X × DiscreteChannel X Y ↦ jointTable PV.1 PV.2) ''
        {PV | IsCondAbsCont PV.1 PV.2 W} =
      absContJointTableSet W := by
  ext J
  constructor
  · rintro ⟨⟨P, V⟩, hA, rfl⟩
    exact jointTable_mem_absContJointTableSet hA
  · intro hJ
    rw [mem_absContJointTableSet_iff] at hJ
    obtain ⟨P, V, hJV, hA⟩ := exists_pair_of_jointTable W hJ.1 hJ.2.1
    exact ⟨(P, V), hA hJ.2.2, hJV⟩

/-- `absContJointTableSet W` is convex in `X × Y → ℝ`. -/
theorem convex_absContJointTableSet [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    Convex ℝ (absContJointTableSet W) := by
  intro J₀ hJ₀ J₁ hJ₁ a b ha hb hab
  rw [mem_absContJointTableSet_iff] at hJ₀ hJ₁ ⊢
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hJ₀.1 p)) (mul_nonneg hb (hJ₁.1 p)), ?_, ?_⟩
  · simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hJ₀.2.1, hJ₁.2.1, mul_one, hab]
  · intro x y hW0
    simp [hJ₀.2.2 x y hW0, hJ₁.2.2 x y hW0]

/-- `absContJointTableSet W` is compact in `X × Y → ℝ`. -/
theorem isCompact_absContJointTableSet [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    IsCompact (absContJointTableSet W) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : X × Y ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : absContJointTableSet W ⊆ Set.pi Set.univ fun _ : X × Y ↦ Set.Icc (0 : ℝ) 1 := by
    intro J hJ p _
    rw [mem_absContJointTableSet_iff] at hJ
    refine ⟨hJ.1 p, ?_⟩
    rw [← hJ.2.1]
    exact Finset.single_le_sum (fun q _ ↦ hJ.1 q) (Finset.mem_univ p)
  have hclosed : IsClosed (absContJointTableSet W) := by
    rw [absContJointTableSet_def]
    have h1 : IsClosed {J : X × Y → ℝ | ∀ p, 0 ≤ J p} := by
      have heq : {J : X × Y → ℝ | ∀ p, 0 ≤ J p} = ⋂ p : X × Y, {J | 0 ≤ J p} := by
        ext J; simp
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {J : X × Y → ℝ | ∑ p : X × Y, J p = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {J : X × Y → ℝ | ∀ x y, W x y = 0 → J (x, y) = 0} := by
      have heq : {J : X × Y → ℝ | ∀ x y, W x y = 0 → J (x, y) = 0} =
          ⋂ (x : X) (y : Y) (_ : W x y = 0), {J | J (x, y) = 0} := by
        ext J; simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply (x, y)) continuous_const
    exact h1.inter (h2.inter h3)
  exact hcube.of_isClosed_subset hclosed hsub

/-- When `X` is nonempty, `absContJointTableSet W` is nonempty. -/
theorem absContJointTableSet_nonempty [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (absContJointTableSet W).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨jointTable (PMF.pure x₀) W,
    jointTable_mem_absContJointTableSet (isCondAbsCont_self (PMF.pure x₀) W)⟩

/-- **Attainment of the minimum in $K_{\mathrm{DK}}(R)$** (Section II, proof of Lemma 1, line 191,
and Section III, proof of Theorem 1(c), line 441):
for every rate $R$, there exists a pair $(P_0, V_0)$ with `IsCondAbsCont P₀ V₀ W` that attains the
minimum defining `dueckKornerExponent W R`:
$$D(V_0 \Vert W \mid P_0) + |R - I(P_0, V_0)|^+ = K_{\mathrm{DK}}(R).$$ -/
theorem exists_dueckKornerObjReal_eq_dueckKornerExponent
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    ∃ (P₀ : PMF X) (V₀ : DiscreteChannel X Y),
      IsCondAbsCont P₀ V₀ W ∧ dueckKornerObjReal W R P₀ V₀ = dueckKornerExponent W R := by
  let f : (X × Y → ℝ) → ℝ := fun J ↦
    jointTableCondKLDiv W J + max 0 (R - jointTableMutualInfo J)
  have hf_cont : Continuous f :=
    (continuous_jointTableCondKLDiv W).add
      (continuous_const.max (continuous_const.sub continuous_jointTableMutualInfo))
  obtain ⟨J₀, hJ₀_mem, hJ₀_min⟩ :=
    (isCompact_absContJointTableSet W).exists_isMinOn
      (absContJointTableSet_nonempty W) hf_cont.continuousOn
  rw [← image_jointTable_isCondAbsCont W] at hJ₀_mem
  rcases hJ₀_mem with ⟨⟨P₀, V₀⟩, hA₀, hJV₀⟩
  dsimp only at hA₀ hJV₀
  have hf₀ : f J₀ = dueckKornerObjReal W R P₀ V₀ := by
    dsimp only [f]
    rw [← hJV₀, jointTableCondKLDiv_jointTable hA₀, jointTableMutualInfo_jointTable,
      dueckKornerObjReal_def]
  refine ⟨P₀, V₀, hA₀, le_antisymm ?_ (dueckKornerExponent_le_dueckKornerObjReal R hA₀)⟩
  rw [← EReal.coe_le_coe_iff, coe_dueckKornerExponent]
  refine le_iInf fun PV ↦ ?_
  by_cases hA : IsCondAbsCont PV.1 PV.2 W
  · rw [dueckKornerObj_of_isCondAbsCont hA, EReal.coe_le_coe_iff, ← hf₀]
    have hmem : jointTable PV.1 PV.2 ∈ absContJointTableSet W :=
      jointTable_mem_absContJointTableSet hA
    have hle : f J₀ ≤ f (jointTable PV.1 PV.2) := hJ₀_min hmem
    dsimp only [f] at hle
    rwa [jointTableCondKLDiv_jointTable hA, jointTableMutualInfo_jointTable,
      ← dueckKornerObjReal_def] at hle
  · rw [dueckKornerObj_of_not_isCondAbsCont hA]
    exact le_top

/-- **Attainment of the minimum in $K_{\mathrm{O}}(R)$** (Section II, proof of Lemma 1, line 210):
whenever $K_{\mathrm{O}}(R) \ne \top$, there exists a feasible pair $(P_0, V_0) \in
\mathrm{omuraFeasibleSet}\;R$ with `IsCondAbsCont P₀ V₀ W` such that
$D(V_0 \Vert W \mid P_0) = K_{\mathrm{O}}(R)$. -/
theorem exists_mem_omuraFeasibleSet_condKLDivReal_eq_omuraExponent
    [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (h : omuraExponent W R ≠ ⊤) :
    ∃ (P₀ : PMF X) (V₀ : DiscreteChannel X Y),
      (P₀, V₀) ∈ omuraFeasibleSet R ∧ IsCondAbsCont P₀ V₀ W ∧
        (condKLDivReal P₀ V₀ W : EReal) = omuraExponent W R ∧
        condKLDivReal P₀ V₀ W = omuraExponentReal W R := by
  let S : Set (X × Y → ℝ) :=
    absContJointTableSet W ∩ {J | R ≤ jointTableMutualInfo J}
  have hS_compact : IsCompact S :=
    (isCompact_absContJointTableSet W).inter_right
      (isClosed_le continuous_const continuous_jointTableMutualInfo)
  have hS_ne : S.Nonempty := by
    by_contra hEmpty
    apply h
    rw [omuraExponent_def, iInf_eq_top]
    intro PV
    rw [iInf_eq_top]
    intro hPV
    by_contra hne
    have hA : IsCondAbsCont PV.1 PV.2 W := condKLDiv_ne_top_iff.mp hne
    apply hEmpty
    refine ⟨jointTable PV.1 PV.2, jointTable_mem_absContJointTableSet hA, ?_⟩
    change R ≤ jointTableMutualInfo (jointTable PV.1 PV.2)
    rw [jointTableMutualInfo_jointTable]
    exact mem_omuraFeasibleSet_iff.mp hPV
  obtain ⟨J₀, ⟨hJ₀_abs, hJ₀_R⟩, hJ₀_min⟩ :=
    hS_compact.exists_isMinOn hS_ne (continuous_jointTableCondKLDiv W).continuousOn
  rw [← image_jointTable_isCondAbsCont W] at hJ₀_abs
  rcases hJ₀_abs with ⟨⟨P₀, V₀⟩, hA₀, hJV₀⟩
  dsimp only at hA₀ hJV₀
  have hPV₀_R : R ≤ channelMutualInfoNat P₀ V₀ := by
    rw [← jointTableMutualInfo_jointTable, hJV₀]
    exact hJ₀_R
  have hPV₀_feas : (P₀, V₀) ∈ omuraFeasibleSet R :=
    mem_omuraFeasibleSet_iff.mpr hPV₀_R
  have hEq : (condKLDivReal P₀ V₀ W : EReal) = omuraExponent W R := by
    refine le_antisymm ?_ (omuraExponent_le_condKLDivReal W hPV₀_R hA₀)
    rw [omuraExponent_def]
    refine le_iInf₂ fun PV hPV ↦ ?_
    by_cases hA : IsCondAbsCont PV.1 PV.2 W
    · rw [condKLDiv_of_isCondAbsCont hA, EReal.coe_le_coe_iff]
      have hmem : jointTable PV.1 PV.2 ∈ S := by
        refine ⟨jointTable_mem_absContJointTableSet hA, ?_⟩
        change R ≤ jointTableMutualInfo (jointTable PV.1 PV.2)
        rw [jointTableMutualInfo_jointTable]
        exact mem_omuraFeasibleSet_iff.mp hPV
      have hle : jointTableCondKLDiv W J₀ ≤ jointTableCondKLDiv W (jointTable PV.1 PV.2) :=
        hJ₀_min hmem
      rwa [← hJV₀, jointTableCondKLDiv_jointTable hA₀,
        jointTableCondKLDiv_jointTable hA] at hle
    · rw [condKLDiv_of_not_isCondAbsCont hA]
      exact le_top
  refine ⟨P₀, V₀, hPV₀_feas, hA₀, hEq, ?_⟩
  rw [omuraExponentReal_def, ← hEq, EReal.toReal_coe]

/-- **Segment intermediate-value and convexity lemma** (Section III, proof of Theorem 1(c),
`main.tex:446-459`):
given two pairs $(P_0, V_0)$ and $(P_1, V_1)$ with `IsCondAbsCont P₀ V₀ W` and
`IsCondAbsCont P₁ V₁ W` and a rate $R$ satisfying $I(P_0, V_0) \le R \le I(P_1, V_1)$, there exists
$t \in [0, 1]$ and a pair $(P_t, V_t)$ with joint distribution
$P_t \times V_t = (1 - t) (P_0 \times V_0) + t (P_1 \times V_1)$ such that
`IsCondAbsCont P_t V_t W`, $I(P_t, V_t) = R$, and
$$D(V_t \Vert W \mid P_t) - I(P_t, V_t) \le
(1 - t) \big(D(V_0 \Vert W \mid P_0) - I(P_0, V_0)\big) +
t \big(D(V_1 \Vert W \mid P_1) - I(P_1, V_1)\big).$$ -/
theorem exists_convex_comb_pair_of_isCondAbsCont
    [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {P₀ P₁ : PMF X} {V₀ V₁ : DiscreteChannel X Y}
    (hA₀ : IsCondAbsCont P₀ V₀ W) (hA₁ : IsCondAbsCont P₁ V₁ W)
    {R : ℝ} (hR₀ : channelMutualInfoNat P₀ V₀ ≤ R) (hR₁ : R ≤ channelMutualInfoNat P₁ V₁) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ (Pₜ : PMF X) (Vₜ : DiscreteChannel X Y),
      jointTable Pₜ Vₜ = (fun p ↦ (1 - t) * jointTable P₀ V₀ p + t * jointTable P₁ V₁ p) ∧
      IsCondAbsCont Pₜ Vₜ W ∧
      channelMutualInfoNat Pₜ Vₜ = R ∧
      condKLDivReal Pₜ Vₜ W - channelMutualInfoNat Pₜ Vₜ ≤
        (1 - t) * (condKLDivReal P₀ V₀ W - channelMutualInfoNat P₀ V₀) +
          t * (condKLDivReal P₁ V₁ W - channelMutualInfoNat P₁ V₁) := by
  let seg : ℝ → (X × Y → ℝ) := fun t p ↦
    (1 - t) * jointTable P₀ V₀ p + t * jointTable P₁ V₁ p
  have hseg_cont : Continuous seg := by
    refine continuous_pi fun p ↦ ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hMI_cont : Continuous (fun t : ℝ ↦ jointTableMutualInfo (seg t)) :=
    continuous_jointTableMutualInfo.comp hseg_cont
  have hseg0 : seg 0 = jointTable P₀ V₀ := by
    ext p; dsimp [seg]; ring
  have hseg1 : seg 1 = jointTable P₁ V₁ := by
    ext p; dsimp [seg]; ring
  have hR_mem : R ∈ Set.Icc (jointTableMutualInfo (seg 0)) (jointTableMutualInfo (seg 1)) := by
    rw [hseg0, hseg1, jointTableMutualInfo_jointTable, jointTableMutualInfo_jointTable]
    exact ⟨hR₀, hR₁⟩
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc zero_le_one hMI_cont.continuousOn hR_mem
  dsimp only at ht_eq
  have hseg_t_mem : seg t ∈ absContJointTableSet W :=
    convex_absContJointTableSet W
      (jointTable_mem_absContJointTableSet hA₀)
      (jointTable_mem_absContJointTableSet hA₁)
      (sub_nonneg.mpr ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
  rw [← image_jointTable_isCondAbsCont W] at hseg_t_mem
  rcases hseg_t_mem with ⟨⟨Pₜ, Vₜ⟩, hAₜ, hJVₜ⟩
  dsimp only at hAₜ hJVₜ
  refine ⟨t, ht_mem, Pₜ, Vₜ, hJVₜ, hAₜ, ?_, ?_⟩
  · rw [← jointTableMutualInfo_jointTable, hJVₜ, ht_eq]
  · rw [← jointTableCondKLDiv_jointTable hAₜ, ← jointTableMutualInfo_jointTable Pₜ Vₜ, hJVₜ,
      ← jointTableCondKLDiv_jointTable hA₀, ← jointTableMutualInfo_jointTable P₀ V₀,
      ← jointTableCondKLDiv_jointTable hA₁, ← jointTableMutualInfo_jointTable P₁ V₁]
    exact jointTableCondKLDiv_sub_jointTableMutualInfo_convex_comb_le W
      (jointTable_nonneg P₀ V₀) (jointTable_nonneg P₁ V₁) ht_mem.1 ht_mem.2

/-! ### Section II-B: Lemma 3 -/

/-- Set of joint probability tables $J : X \times Y \to \mathbb{R}$ corresponding to pairs
$(P, V) \in \mathcal{M}$:
$$\mathcal{M}_{\mathrm{joint}}(W) :=
\Big\{ J : \mathcal{X} \times \mathcal{Y} \to \mathbb{R} \;\Big|\;
(\forall x y,\; 0 \le J(x, y)) \wedge
\Big(\forall y,\; \sum_x J(x, y) = Q^\star(y)\Big) \wedge
\Big(\forall x y,\; y \notin \mathcal{Y}_x \Rightarrow J(x, y) = 0\Big) \Big\}.$$ -/
def mlJointTableSet [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : Set (X × Y → ℝ) :=
  {J | (∀ p, 0 ≤ J p) ∧
    (∀ y : Y, (∑ x : X, J (x, y)) = (optimalOutputPMF W y).toReal) ∧
    ∀ x y, y ∉ mlOutputs W x → J (x, y) = 0}

/-- Definitional unfolding of `mlJointTableSet`. -/
lemma mlJointTableSet_def [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    mlJointTableSet W =
      {J | (∀ p, 0 ≤ J p) ∧
        (∀ y : Y, (∑ x : X, J (x, y)) = (optimalOutputPMF W y).toReal) ∧
        ∀ x y, y ∉ mlOutputs W x → J (x, y) = 0} := by rfl

/-- Membership in `mlJointTableSet W`. -/
@[simp, grind =]
theorem mem_mlJointTableSet_iff [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {J : X × Y → ℝ} :
    J ∈ mlJointTableSet W ↔
      (∀ p, 0 ≤ J p) ∧
        (∀ y : Y, (∑ x : X, J (x, y)) = (optimalOutputPMF W y).toReal) ∧
        ∀ x y, y ∉ mlOutputs W x → J (x, y) = 0 := by rfl

/-- Every `J ∈ mlJointTableSet W` has total sum $\sum_{x, y} J(x, y) = 1$. -/
theorem sum_eq_one_of_mem_mlJointTableSet [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {J : X × Y → ℝ} (hJ : J ∈ mlJointTableSet W) :
    ∑ p : X × Y, J p = 1 := by
  rw [mem_mlJointTableSet_iff] at hJ
  rw [Fintype.sum_prod_type_right]
  simp_rw [hJ.2.1, PMF.sum_toReal_eq_one]

/-- Every `J ∈ mlJointTableSet W` belongs to `absContJointTableSet W`. -/
theorem mlJointTableSet_subset_absContJointTableSet [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    mlJointTableSet W ⊆ absContJointTableSet W := by
  intro J hJ
  rw [mem_absContJointTableSet_iff]
  refine ⟨hJ.1, sum_eq_one_of_mem_mlJointTableSet hJ, fun x y hW0 ↦ ?_⟩
  by_cases hy : y ∈ mlOutputs W x
  · rw [mem_mlOutputs_iff, hW0, ENNReal.toReal_zero] at hy
    have hQ0 : (optimalOutputPMF W y).toReal = 0 := by
      rw [toReal_optimalOutputPMF_apply, ← hy, mul_zero]
    have hsum0 : ∑ x' : X, J (x', y) = 0 := by
      rw [hJ.2.1 y, hQ0]
    exact le_antisymm
      ((Finset.single_le_sum (fun x' _ ↦ hJ.1 (x', y)) (Finset.mem_univ x)).trans_eq hsum0)
      (hJ.1 (x, y))
  · exact hJ.2.2 x y hy

/-- A pair `(P, V)` belongs to `mlMinimizerSet W` if and only if its joint table `jointTable P V`
belongs to `mlJointTableSet W`. -/
theorem jointTable_mem_mlJointTableSet_iff [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {P : PMF X} {V : DiscreteChannel X Y} :
    jointTable P V ∈ mlJointTableSet W ↔ (P, V) ∈ mlMinimizerSet W := by
  rw [mem_mlJointTableSet_iff, mem_mlMinimizerSet_iff]
  refine ⟨fun ⟨_, hQ, hsupp⟩ ↦ ⟨?_, ?_⟩, fun ⟨hQ, hsupp⟩ ↦ ⟨jointTable_nonneg P V, ?_, ?_⟩⟩
  · ext y
    have h1 := hQ y
    rw [sum_fst_jointTable] at h1
    exact (ENNReal.toReal_eq_toReal_iff'
      ((channelOutputPMF P V).apply_ne_top y) ((optimalOutputPMF W).apply_ne_top y)).mp h1
  · intro x y hpos
    by_contra hy
    have h0 := hsupp x y hy
    rw [jointTable_apply] at h0
    linarith
  · intro y
    rw [sum_fst_jointTable, hQ]
  · intro x y hy
    by_contra hne
    have hpos : 0 < (P x).toReal * (V x y).toReal :=
      lt_of_le_of_ne (jointTable_nonneg P V (x, y)) (Ne.symm hne)
    exact hy (hsupp x y hpos)

/-- The image of `mlMinimizerSet W` under `jointTable` is `mlJointTableSet W`. -/
theorem image_jointTable_mlMinimizerSet [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (fun PV : PMF X × DiscreteChannel X Y ↦ jointTable PV.1 PV.2) '' mlMinimizerSet W =
      mlJointTableSet W := by
  ext J
  constructor
  · rintro ⟨⟨P, V⟩, hPV, rfl⟩
    exact jointTable_mem_mlJointTableSet_iff.mpr hPV
  · intro hJ
    have hAbs := mlJointTableSet_subset_absContJointTableSet W hJ
    rw [← image_jointTable_isCondAbsCont W] at hAbs
    rcases hAbs with ⟨⟨P, V⟩, _, hJV⟩
    dsimp only at hJV
    refine ⟨(P, V), ?_, hJV⟩
    rw [← jointTable_mem_mlJointTableSet_iff, hJV]
    exact hJ

/-- **Lemma 3 (Convexity of $\mathcal{M}$)** (`\label{lem:interval}`, line 371):
viewed as a set of joint distributions $P \times V$, $\mathcal{M}$ (`mlJointTableSet W`) is
convex. -/
theorem convex_mlJointTableSet [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    Convex ℝ (mlJointTableSet W) := by
  intro J₀ hJ₀ J₁ hJ₁ a b ha hb hab
  rw [mem_mlJointTableSet_iff] at hJ₀ hJ₁ ⊢
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hJ₀.1 p)) (mul_nonneg hb (hJ₁.1 p)), ?_, ?_⟩
  · intro y
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hJ₀.2.1 y, hJ₁.2.1 y, ← add_mul, hab, one_mul]
  · intro x y hy
    simp [hJ₀.2.2 x y hy, hJ₁.2.2 x y hy]

/-- **Lemma 3 (Compactness of $\mathcal{M}$)** (`\label{lem:interval}`, line 371):
viewed as a set of joint distributions $P \times V$, $\mathcal{M}$ (`mlJointTableSet W`) is
compact. -/
theorem isCompact_mlJointTableSet [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    IsCompact (mlJointTableSet W) := by
  have hclosed : IsClosed (mlJointTableSet W) := by
    rw [mlJointTableSet_def]
    have h1 : IsClosed {J : X × Y → ℝ | ∀ p, 0 ≤ J p} := by
      have heq : {J : X × Y → ℝ | ∀ p, 0 ≤ J p} = ⋂ p : X × Y, {J | 0 ≤ J p} := by
        ext J; simp
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {J : X × Y → ℝ |
        ∀ y : Y, (∑ x : X, J (x, y)) = (optimalOutputPMF W y).toReal} := by
      have heq : {J : X × Y → ℝ | ∀ y : Y, (∑ x : X, J (x, y)) = (optimalOutputPMF W y).toReal} =
          ⋂ y : Y, {J | (∑ x : X, J (x, y)) = (optimalOutputPMF W y).toReal} := by
        ext J; simp
      rw [heq]
      exact isClosed_iInter fun y ↦
        isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {J : X × Y → ℝ | ∀ x y, y ∉ mlOutputs W x → J (x, y) = 0} := by
      have heq : {J : X × Y → ℝ | ∀ x y, y ∉ mlOutputs W x → J (x, y) = 0} =
          ⋂ (x : X) (y : Y) (_ : y ∉ mlOutputs W x), {J | J (x, y) = 0} := by
        ext J; simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply (x, y)) continuous_const
    exact h1.inter (h2.inter h3)
  exact (isCompact_absContJointTableSet W).of_isClosed_subset hclosed
    (mlJointTableSet_subset_absContJointTableSet W)

/-- `mlJointTableSet W` is nonempty. -/
theorem mlJointTableSet_nonempty [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (mlJointTableSet W).Nonempty := by
  rw [← image_jointTable_mlMinimizerSet W]
  exact (mlMinimizerSet_nonempty W).image _

/-- Every pair $(P, V) \in \mathcal{M}$ satisfies $R_\star \le I(P, V) \le R^\star$. -/
theorem lowerCriticalRate_le_channelMutualInfoNat_and_le_upperThresholdRate
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {P : PMF X} {V : DiscreteChannel X Y}
    (h : (P, V) ∈ mlMinimizerSet W) :
    lowerCriticalRate W ≤ channelMutualInfoNat P V ∧
      channelMutualInfoNat P V ≤ upperThresholdRate W := by
  rw [lowerCriticalRate_def, upperThresholdRate_def]
  refine ⟨csInf_le ⟨0, ?_⟩ ⟨(P, V), h, rfl⟩,
    le_csSup ⟨Real.log (Fintype.card X), ?_⟩ ⟨(P, V), h, rfl⟩⟩
  · rintro _ ⟨PV, -, rfl⟩
    exact channelMutualInfoNat_nonneg PV.1 PV.2
  · rintro _ ⟨PV, -, rfl⟩
    exact channelMutualInfoNat_le_log_card_left PV.1 PV.2

/-- **Lemma 3 (Attainment of $R_\star$)**:
there exists $(P_\star, V_\star) \in \mathcal{M}$ such that
$I(P_\star, V_\star) = R_\star$. -/
theorem exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_lowerCriticalRate
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ∃ (P : PMF X) (V : DiscreteChannel X Y),
      (P, V) ∈ mlMinimizerSet W ∧ channelMutualInfoNat P V = lowerCriticalRate W := by
  obtain ⟨J₀, hJ₀_mem, hJ₀_min⟩ :=
    (isCompact_mlJointTableSet W).exists_isMinOn
      (mlJointTableSet_nonempty W) continuous_jointTableMutualInfo.continuousOn
  rw [← image_jointTable_mlMinimizerSet W] at hJ₀_mem
  rcases hJ₀_mem with ⟨⟨P₀, V₀⟩, hPV₀, hJV₀⟩
  dsimp only at hJV₀
  refine ⟨P₀, V₀, hPV₀, le_antisymm ?_
    (lowerCriticalRate_le_channelMutualInfoNat_and_le_upperThresholdRate hPV₀).1⟩
  rw [lowerCriticalRate_def]
  refine le_csInf ((mlMinimizerSet_nonempty W).image _) ?_
  rintro _ ⟨⟨P, V⟩, hPV, rfl⟩
  have hJ : jointTable P V ∈ mlJointTableSet W := jointTable_mem_mlJointTableSet_iff.mpr hPV
  have hle : jointTableMutualInfo J₀ ≤ jointTableMutualInfo (jointTable P V) := hJ₀_min hJ
  rwa [← hJV₀, jointTableMutualInfo_jointTable, jointTableMutualInfo_jointTable] at hle

/-- **Lemma 3 (Attainment of $R^\star$)**:
there exists $(P^\star, V^\star) \in \mathcal{M}$ such that
$I(P^\star, V^\star) = R^\star$. -/
theorem exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_upperThresholdRate
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ∃ (P : PMF X) (V : DiscreteChannel X Y),
      (P, V) ∈ mlMinimizerSet W ∧ channelMutualInfoNat P V = upperThresholdRate W := by
  obtain ⟨J₁, hJ₁_mem, hJ₁_max⟩ :=
    (isCompact_mlJointTableSet W).exists_isMaxOn
      (mlJointTableSet_nonempty W) continuous_jointTableMutualInfo.continuousOn
  rw [← image_jointTable_mlMinimizerSet W] at hJ₁_mem
  rcases hJ₁_mem with ⟨⟨P₁, V₁⟩, hPV₁, hJV₁⟩
  dsimp only at hJV₁
  refine ⟨P₁, V₁, hPV₁, le_antisymm
    (lowerCriticalRate_le_channelMutualInfoNat_and_le_upperThresholdRate hPV₁).2 ?_⟩
  rw [upperThresholdRate_def]
  refine csSup_le ((mlMinimizerSet_nonempty W).image _) ?_
  rintro _ ⟨⟨P, V⟩, hPV, rfl⟩
  have hJ : jointTable P V ∈ mlJointTableSet W := jointTable_mem_mlJointTableSet_iff.mpr hPV
  have hle : jointTableMutualInfo (jointTable P V) ≤ jointTableMutualInfo J₁ := hJ₁_max hJ
  rwa [← hJV₁, jointTableMutualInfo_jointTable, jointTableMutualInfo_jointTable] at hle

/-- **Lemma 3 (Rate bounds $C_\infty(W) \le R_\star$)** (`\label{lem:interval}`, line 377):
$C_\infty(W) \le R_\star$. -/
theorem renyiCapacityInf_le_lowerCriticalRate
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    renyiCapacityInf W ≤ lowerCriticalRate W := by
  obtain ⟨P, V, hPV, hEq⟩ := exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_lowerCriticalRate W
  rw [← hEq,
    channelMutualInfoNat_eq_condKLDivReal_add_renyiCapacityInf_of_mem_mlMinimizerSet hPV]
  linarith [condKLDivReal_nonneg (isCondAbsCont_of_mem_mlMinimizerSet hPV)]

/-- **Lemma 3 (Rate bounds $R_\star \le R^\star$)** (`\label{lem:interval}`, line 377):
$R_\star \le R^\star$. -/
theorem lowerCriticalRate_le_upperThresholdRate
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    lowerCriticalRate W ≤ upperThresholdRate W := by
  obtain ⟨⟨P, V⟩, hPV⟩ := mlMinimizerSet_nonempty W
  have h := lowerCriticalRate_le_channelMutualInfoNat_and_le_upperThresholdRate hPV
  exact le_trans h.1 h.2

/-- **Lemma 3 (Rate bounds $R^\star \le \min\{\log |\mathcal{X}|, H(Q^\star)\}$)**
(`\label{lem:interval}`, line 377):
$R^\star \le \min\{\log |\mathcal{X}|, H(Q^\star)\}$. -/
theorem upperThresholdRate_le_min_log_card_entropy
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    upperThresholdRate W ≤
      min (Real.log (Fintype.card X : ℝ)) (pmfShannonEntropyReal (optimalOutputPMF W)) := by
  obtain ⟨P, V, hPV, hEq⟩ := exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_upperThresholdRate W
  rw [← hEq]
  refine le_min (channelMutualInfoNat_le_log_card_left P V) ?_
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, (mem_mlMinimizerSet_iff.mp hPV).1]
  have hcond_nn : 0 ≤ ∑ x : X, (P x).toReal * pmfShannonEntropyReal (V x) :=
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg (V x))
  linarith

/-- **Lemma 3 (Combined chain of rate inequalities)** (`\label{lem:interval}`, line 377):
$$C_\infty(W) \le R_\star \le R^\star \le \min\{\log |\mathcal{X}|, H(Q^\star)\}.$$ -/
theorem interval_rate_bounds
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    renyiCapacityInf W ≤ lowerCriticalRate W ∧
      lowerCriticalRate W ≤ upperThresholdRate W ∧
      upperThresholdRate W ≤
        min (Real.log (Fintype.card X : ℝ)) (pmfShannonEntropyReal (optimalOutputPMF W)) :=
  ⟨renyiCapacityInf_le_lowerCriticalRate W,
    lowerCriticalRate_le_upperThresholdRate W,
    upperThresholdRate_le_min_log_card_entropy W⟩

/-- **Lemma 3 (Interval image $\{ I(P, V) : (P, V) \in \mathcal{M} \} = [R_\star, R^\star]$)**
(`\label{lem:interval}`, line 371):
the image of $\mathcal{M}$ under the mutual information functional $I(\cdot, \cdot)$ is the closed
interval $[R_\star, R^\star]$. -/
theorem image_channelMutualInfoNat_mlMinimizerSet
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (fun PV : PMF X × DiscreteChannel X Y ↦ channelMutualInfoNat PV.1 PV.2) '' mlMinimizerSet W =
      Set.Icc (lowerCriticalRate W) (upperThresholdRate W) := by
  ext R
  constructor
  · rintro ⟨⟨P, V⟩, hPV, rfl⟩
    exact lowerCriticalRate_le_channelMutualInfoNat_and_le_upperThresholdRate hPV
  · intro hR
    obtain ⟨P₀, V₀, hPV₀, hI₀⟩ :=
      exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_lowerCriticalRate W
    obtain ⟨P₁, V₁, hPV₁, hI₁⟩ :=
      exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_upperThresholdRate W
    let seg : ℝ → (X × Y → ℝ) := fun t p ↦
      (1 - t) * jointTable P₀ V₀ p + t * jointTable P₁ V₁ p
    have hseg_cont : Continuous seg :=
      continuous_pi fun p ↦
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
    have hMI_cont : Continuous (fun t : ℝ ↦ jointTableMutualInfo (seg t)) :=
      continuous_jointTableMutualInfo.comp hseg_cont
    have hseg0 : seg 0 = jointTable P₀ V₀ := by
      ext p; dsimp [seg]; ring
    have hseg1 : seg 1 = jointTable P₁ V₁ := by
      ext p; dsimp [seg]; ring
    have hR_mem : R ∈ Set.Icc (jointTableMutualInfo (seg 0)) (jointTableMutualInfo (seg 1)) := by
      rw [hseg0, hseg1, jointTableMutualInfo_jointTable, jointTableMutualInfo_jointTable,
        hI₀, hI₁]
      exact hR
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc zero_le_one hMI_cont.continuousOn hR_mem
    dsimp only at ht_eq
    have hseg_t : seg t ∈ mlJointTableSet W :=
      convex_mlJointTableSet W
        (jointTable_mem_mlJointTableSet_iff.mpr hPV₀)
        (jointTable_mem_mlJointTableSet_iff.mpr hPV₁)
        (sub_nonneg.mpr ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
    rw [← image_jointTable_mlMinimizerSet W] at hseg_t
    rcases hseg_t with ⟨⟨Pₜ, Vₜ⟩, hPVₜ, hJVₜ⟩
    dsimp only at hJVₜ
    refine ⟨(Pₜ, Vₜ), hPVₜ, ?_⟩
    dsimp only
    rw [← jointTableMutualInfo_jointTable, hJVₜ, ht_eq]

/-- Membership characterization for the interval $[R_\star, R^\star]$:
$R \in [R_\star, R^\star]$ if and only if there exists $(P, V) \in \mathcal{M}$ with
$I(P, V) = R$. -/
theorem mem_Icc_lowerCriticalRate_upperThresholdRate_iff
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} :
    R ∈ Set.Icc (lowerCriticalRate W) (upperThresholdRate W) ↔
      ∃ (P : PMF X) (V : DiscreteChannel X Y),
        (P, V) ∈ mlMinimizerSet W ∧ channelMutualInfoNat P V = R := by
  rw [← image_channelMutualInfoNat_mlMinimizerSet W]
  simp [Prod.exists]

/-- Existence of $(P, V) \in \mathcal{M}$ with $I(P, V) \le R$ holds if and only if
$R_\star \le R$ (used in the proof of Theorem 1(a), line 431). -/
theorem exists_mem_mlMinimizerSet_channelMutualInfoNat_le_iff
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} :
    (∃ (P : PMF X) (V : DiscreteChannel X Y),
      (P, V) ∈ mlMinimizerSet W ∧ channelMutualInfoNat P V ≤ R) ↔
      lowerCriticalRate W ≤ R := by
  constructor
  · rintro ⟨P, V, hPV, hle⟩
    exact le_trans (lowerCriticalRate_le_channelMutualInfoNat_and_le_upperThresholdRate hPV).1 hle
  · intro hR
    obtain ⟨P, V, hPV, hEq⟩ :=
      exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_lowerCriticalRate W
    exact ⟨P, V, hPV, hEq.le.trans hR⟩

end Papers.arxiv_2610_05791
