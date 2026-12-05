module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2606_11992.Defs
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Probability.UniformOn
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.Inequalities
import Papers.arxiv_2606_11992.RandomModels
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Auxiliary Combinatorial and Hypergeometric Lemmas for Lemma 3.3

This module provides internal helper definitions and lemmas used by
`Papers.«arxiv-2606.11992».SmallProperties` to prove Lemma 3.3 of arXiv:2606.11992v1:
* Probability intersection (`whp_and`), finite-set measure decomposition, parameter choice for `ξ`,
  and binomial/exponential tail comparison lemmas.
* Monotonicity of maximum degree and `SMALL(H)`, and bounded-length cycle/path edge-set
  witnesses in balanced bipartite graphs.
* Two-stage edge-ordering conditioning (`splitOrderEvent`, `goodSubsetsM`) and hypergeometric
  counting bounds for one or two low-degree vertices (`card_goodSubsetsM_one_le`,
  `card_goodSubsetsM_two_le`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Probability, Parameter Selection, and Binomial Helpers -/

section ProbAndBinomialHelpers

lemma uniformOn_apply_finite {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {s t : Set α} (hs : s.Finite) (hs_meas : MeasurableSet s) :
    ProbabilityTheory.uniformOn s t = (s ∩ t).encard / s.encard := by
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply hs_meas,
    Measure.count_apply_finite _ hs, Measure.count_apply_finite _ (hs.inter_of_left _),
    div_eq_mul_inv, mul_comm, hs.encard_eq_coe_toFinset_card,
    (hs.inter_of_left _).encard_eq_coe_toFinset_card]
  rfl

lemma measureReal_coe_finset_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (S : Finset α) :
    μ.real (S : Set α) = ∑ x ∈ S, μ.real {x} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      measureReal_union (μ := μ) (Set.disjoint_singleton_left.mpr ha)
        (Set.toFinite (s : Set α)).measurableSet,
      Finset.sum_insert ha, ih]

lemma whp_and {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {E₁ E₂ : ∀ n, Set (Ω n)} (hE₂ : ∀ n, MeasurableSet (E₂ n))
    (h₁ : Whp μ E₁) (h₂ : Whp μ E₂) :
    Whp μ (fun n ↦ E₁ n ∩ E₂ n) := by
  have hlim : Tendsto (fun n ↦ (μ n).real (E₁ n) + (μ n).real (E₂ n) - 1) atTop (nhds 1) := by
    have h := (h₁.add h₂).sub_const (1 : ℝ)
    norm_num at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards with n
  have hunion := measureReal_union_le (μ := μ n) (E₁ n) (E₂ n)
  have hadd := measureReal_union_add_inter (μ := μ n) (s := E₁ n) (t := E₂ n) (hE₂ n)
  have huniv : (μ n).real (E₁ n ∪ E₂ n) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  linarith

lemma exists_xi_bound {ε : ℝ} (hε0 : 0 < ε) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      ξ ≤ 1 / 4 ∧ ξ * Real.log (2 * Real.exp 1 / ξ) ≤ ε / 8 := by
  let c : ℝ := Real.sqrt (2 * Real.exp 1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let ξ₀ : ℝ := min (1 / 4) ((ε / (16 * c)) ^ 2)
  refine ⟨ξ₀, lt_min (by norm_num) (sq_pos_of_pos (by positivity)), fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ξ := hξ.1
  have hξ_lt : ξ < ξ₀ := hξ.2
  have hξ_quarter : ξ ≤ 1 / 4 := hξ_lt.le.trans (min_le_left _ _)
  have hξ_sq : ξ ≤ (ε / (16 * c)) ^ 2 := hξ_lt.le.trans (min_le_right _ _)
  have hsqrt_le : Real.sqrt ξ ≤ ε / (16 * c) := by
    have h1 := Real.sqrt_le_sqrt hξ_sq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hratio_pos : 0 < 2 * Real.exp 1 / ξ := by positivity
  have hlog_le : Real.log (2 * Real.exp 1 / ξ) ≤ 2 * Real.sqrt (2 * Real.exp 1 / ξ) := by
    have hsq : Real.log (2 * Real.exp 1 / ξ) =
        2 * Real.log (Real.sqrt (2 * Real.exp 1 / ξ)) := by
      calc
        Real.log (2 * Real.exp 1 / ξ)
            = Real.log (Real.sqrt (2 * Real.exp 1 / ξ) ^ (2 : ℕ)) := by
              rw [Real.sq_sqrt hratio_pos.le]
        _ = 2 * Real.log (Real.sqrt (2 * Real.exp 1 / ξ)) := by rw [Real.log_pow]; norm_num
    have hlin := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hratio_pos)
    linarith
  have hsqrt_prod : ξ * Real.sqrt (2 * Real.exp 1 / ξ) = c * Real.sqrt ξ := by
    rw [Real.sqrt_div (by positivity)]
    have hξ_eq : ξ = Real.sqrt ξ * Real.sqrt ξ := (Real.mul_self_sqrt hξ_pos.le).symm
    have hsqrt_ne : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ_pos).ne'
    calc
      ξ * (c / Real.sqrt ξ) = (Real.sqrt ξ * Real.sqrt ξ) * (c / Real.sqrt ξ) := by rw [← hξ_eq]
      _ = c * Real.sqrt ξ := by field_simp [hsqrt_ne]
  refine ⟨hξ_quarter, ?_⟩
  calc
    ξ * Real.log (2 * Real.exp 1 / ξ)
        ≤ ξ * (2 * Real.sqrt (2 * Real.exp 1 / ξ)) :=
          mul_le_mul_of_nonneg_left hlog_le hξ_pos.le
    _ = 2 * (c * Real.sqrt ξ) := by rw [← hsqrt_prod]; ring
    _ ≤ 2 * (c * (ε / (16 * c))) := by gcongr
    _ = ε / 8 := by field_simp [hc_pos.ne']; ring

lemma binomial_real_Iic_step_lower (p : unitInterval) (m k : ℕ) :
    (1 - (p : ℝ)) * (Bin(m, p)).real (Set.Iic k) ≤ (Bin(m + 1, p)).real (Set.Iic k) ∧
      (Bin(m + 1, p)).real (Set.Iic k) ≤ (Bin(m, p)).real (Set.Iic k) := by
  let w : ℕ → ℕ → ℝ := fun n j ↦ (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hq0 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hw_nn : ∀ n j, 0 ≤ w n j := fun n j ↦ by dsimp only [w]; positivity
  rw [binomial_real_Iic_eq_sum (m + 1), binomial_real_Iic_eq_sum m, Nat.range_succ_eq_Iic]
  rcases eq_or_ne k 0 with rfl | hk_pos
  · have hIic0 : (Finset.Iic 0 : Finset ℕ) = {0} := by decide
    rw [hIic0, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero, pow_succ]
    refine ⟨?_, ?_⟩
    · nlinarith [pow_nonneg hq0 m]
    · nlinarith [pow_nonneg hq0 m]
  · have hsplit : ∀ j ∈ Finset.Iic k,
        w (m + 1) j = (1 - (p : ℝ)) * w m j +
          (if 1 ≤ j then (p : ℝ) * w m (j - 1) else 0) := by
      intro j _
      rcases j with _ | j'
      · simp [w, pow_succ]
        ring
      · simp only [Nat.le_add_left 1 j', ↓reduceIte, Nat.add_sub_cancel]
        dsimp only [w]
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ',
          show m + 1 - (j' + 1) = m - j' by omega]
        by_cases hjm : m < j'
        · rw [Nat.choose_eq_zero_of_lt hjm, Nat.choose_eq_zero_of_lt (by omega : m < j' + 1)]
          simp
        · push Not at hjm
          by_cases hjm_eq : j' = m
          · subst hjm_eq
            rw [Nat.choose_eq_zero_of_lt (by omega : j' < j' + 1)]
            simp
          · have hsub : m - j' = (m - (j' + 1)) + 1 := by omega
            rw [hsub, pow_succ']
            ring
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Iic k, (if 1 ≤ j then (p : ℝ) * w m (j - 1) else 0) :=
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    have hsum_j1 : ∑ j ∈ Finset.Iic k, (if 1 ≤ j then (p : ℝ) * w m (j - 1) else 0) ≤
        (p : ℝ) * ∑ i ∈ Finset.Iic k, w m i := by
      have hbij : ∑ j ∈ Finset.Iic k, (if 1 ≤ j then (p : ℝ) * w m (j - 1) else 0) =
          ∑ i ∈ Finset.Iic (k - 1), (p : ℝ) * w m i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun j ↦ j - 1)
          (fun j hj ↦ Finset.mem_Iic.mpr (by
            have := Finset.mem_Iic.mp (Finset.mem_filter.mp hj).1; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            dsimp only at h
            have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega)
          (fun i hi ↦ ⟨i + 1, Finset.mem_filter.mpr
            ⟨Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp hi; omega), by omega⟩,
            by dsimp only; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr (by omega))
          (fun i _ _ ↦ hw_nn m i)) hp0
    have heq : ∑ j ∈ Finset.Iic k, w (m + 1) j =
        (1 - (p : ℝ)) * ∑ j ∈ Finset.Iic k, w m j +
          ∑ j ∈ Finset.Iic k, (if 1 ≤ j then (p : ℝ) * w m (j - 1) else 0) := by
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [heq]
    refine ⟨by linarith, by linarith [show (1 - (p : ℝ)) * ∑ j ∈ Finset.Iic k, w m j +
      (p : ℝ) * ∑ j ∈ Finset.Iic k, w m j = ∑ j ∈ Finset.Iic k, w m j by ring]⟩

lemma binomial_real_Iic_anti (p : unitInterval) (k : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    (Bin(d₂, p)).real (Set.Iic k) ≤ (Bin(d₁, p)).real (Set.Iic k) := by
  induction hd with
  | refl => exact le_rfl
  | @step m _ ih => exact (binomial_real_Iic_step_lower p m k).2.trans ih

lemma binomial_real_Iic_pred_le_two_mul (p : unitInterval) (hp_half : (p : ℝ) ≤ 1 / 2)
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (Bin(d - 1, p)).real (Set.Iic k) ≤ 2 * (Bin(d, p)).real (Set.Iic k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one]
  have hstep := (binomial_real_Iic_step_lower p m k).1
  have hnonneg : 0 ≤ (Bin(m, p)).real (Set.Iic k) := measureReal_nonneg
  nlinarith

lemma exp_neg_mul_le_exp_mul_one_sub_pow {p : ℝ} (hp_half : p ≤ 1 / 2)
    (k : ℕ) (hquad : 2 * p ^ 2 * (k : ℝ) ≤ 1) :
    Real.exp (-p * (k : ℝ)) ≤ Real.exp 1 * (1 - p) ^ k := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 ≤ (1 - p) * Real.exp (p + 2 * p ^ 2) := by
    have hexp := Real.add_one_le_exp (p + 2 * p ^ 2)
    have hpoly : 1 ≤ (1 - p) * (p + 2 * p ^ 2 + 1) := by nlinarith [sq_nonneg p]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp hq0)
  have hstep : Real.exp (-p) ≤ (1 - p) * Real.exp (2 * p ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-p)).le
    have hcancel : Real.exp (-p) * ((1 - p) * Real.exp (p + 2 * p ^ 2)) =
        (1 - p) * Real.exp (2 * p ^ 2) := by
      calc
        Real.exp (-p) * ((1 - p) * Real.exp (p + 2 * p ^ 2))
            = (1 - p) * (Real.exp (-p) * Real.exp (p + 2 * p ^ 2)) := by ring
        _ = (1 - p) * Real.exp (-p + (p + 2 * p ^ 2)) := by rw [← Real.exp_add]
        _ = (1 - p) * Real.exp (2 * p ^ 2) := by ring_nf
    linarith
  calc
    Real.exp (-p * (k : ℝ))
        = (Real.exp (-p)) ^ k := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ ((1 - p) * Real.exp (2 * p ^ 2)) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hstep k
    _ = (1 - p) ^ k * Real.exp (2 * p ^ 2 * (k : ℝ)) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    _ ≤ (1 - p) ^ k * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (pow_nonneg hq0 k)
    _ = Real.exp 1 * (1 - p) ^ k := mul_comm _ _

lemma choose_ratio_le_div_pow {a b d : ℕ} (hab : a ≤ b) (hb_pos : 1 ≤ b) (hda : d ≤ a) :
    (a.choose d : ℝ) / (b.choose d : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hda' : d ≤ a := by omega
    have hdb' : d ≤ b := hda'.trans hab
    have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hch_b_pos : (0 : ℝ) < (b.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdb')
    have hch_b1_pos : (0 : ℝ) < (b.choose (d + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hstep_a_nat : a.choose (d + 1) * (d + 1) = a.choose d * (a - d) := by
      have := Nat.choose_succ_right_eq a d; omega
    have hstep_b_nat : b.choose (d + 1) * (d + 1) = b.choose d * (b - d) := by
      have := Nat.choose_succ_right_eq b d; omega
    have hstep_a : (a.choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) =
        (a.choose d : ℝ) * ((a - d : ℕ) : ℝ) := by exact_mod_cast hstep_a_nat
    have hstep_b : (b.choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) =
        (b.choose d : ℝ) * ((b - d : ℕ) : ℝ) := by exact_mod_cast hstep_b_nat
    have hbd_pos : (0 : ℝ) < ((b - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have hratio : ((a - d : ℕ) : ℝ) / ((b - d : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
      rw [div_le_div_iff₀ hbd_pos hb_rpos, Nat.cast_sub hda', Nat.cast_sub hdb']
      have ha_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      have hd_r : (d : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hda'
      nlinarith
    have hrec : (a.choose (d + 1) : ℝ) / (b.choose (d + 1) : ℝ) =
        ((a.choose d : ℝ) / (b.choose d : ℝ)) * (((a - d : ℕ) : ℝ) / ((b - d : ℕ) : ℝ)) := by
      rw [div_mul_div_comm, div_eq_div_iff hch_b1_pos.ne' (mul_ne_zero hch_b_pos.ne' hbd_pos.ne')]
      have h1 : (a.choose (d + 1) : ℝ) * ((b.choose d : ℝ) * ((b - d : ℕ) : ℝ)) *
          ((d + 1 : ℕ) : ℝ) =
          (a.choose d : ℝ) * ((a - d : ℕ) : ℝ) * (b.choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        calc
          (a.choose (d + 1) : ℝ) * ((b.choose d : ℝ) * ((b - d : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ)
              = ((a.choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ)) *
                  ((b.choose d : ℝ) * ((b - d : ℕ) : ℝ)) := by ring
          _ = ((a.choose d : ℝ) * ((a - d : ℕ) : ℝ)) *
                ((b.choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ)) := by rw [hstep_a, hstep_b]
          _ = (a.choose d : ℝ) * ((a - d : ℕ) : ℝ) * (b.choose (d + 1) : ℝ) *
                ((d + 1 : ℕ) : ℝ) := by ring
      exact mul_right_cancel₀ hd1_pos.ne' h1
    rw [hrec, pow_succ]
    exact mul_le_mul (ih hda') hratio (by positivity) (by positivity)

end ProbAndBinomialHelpers

/-! ### 2. Graph Monotonicity and Bounded-Length Cycle/Path Tuples -/

section GraphHelpers

variable {V : Type*}

lemma cycle_mapLe_isCycle {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) {u : V}
    {c : H₁.Walk u u} (hc : c.IsCycle) :
    (c.mapLe h).IsCycle ∧ (c.mapLe h).length = c.length :=
  ⟨hc.map (f := SimpleGraph.Hom.ofLE h) Function.injective_id, c.length_mapLe h⟩

lemma path_mapLe_isPath {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) {u v : V}
    {p : H₁.Walk u v} (hp : p.IsPath) :
    (p.mapLe h).IsPath ∧ (p.mapLe h).length = p.length :=
  ⟨hp.map (f := SimpleGraph.Hom.ofLE h) Function.injective_id, p.length_mapLe h⟩

lemma edgeFin_fromEdgeSet_of_subset [Fintype V] {G : SimpleGraph V} {R : Finset (Sym2 V)}
    (hRG : R ⊆ edgeFin G) : edgeFin (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) = R := by
  ext e; simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hRG he))⟩⟩

lemma fromEdgeSet_edgeFin_processGraph [Fintype V] (G : SimpleGraph V)
    (σ : Equiv.Perm (edgeFin G)) (t : ℕ) :
    SimpleGraph.fromEdgeSet (edgeFin (processGraph G σ t) : Set (Sym2 V)) =
      processGraph G σ t := by
  ext u v; rw [fromEdgeSet_adj]
  refine ⟨fun ⟨he, _⟩ ↦ ?_, fun hadj ↦ ⟨?_, (processGraph G σ t).ne_of_adj hadj⟩⟩
  · have hmem : s(u, v) ∈ edgeFin (processGraph G σ t) := Finset.mem_coe.mp he
    rwa [mem_edgeFin_iff, mem_edgeSet] at hmem
  · exact Finset.mem_coe.mpr (mem_edgeFin_iff.mpr hadj)

lemma mem_edgeFin_processGraph_iff [Fintype V] (G : SimpleGraph V)
    (σ : Equiv.Perm (edgeFin G)) (t : ℕ) (e : Sym2 V) :
    e ∈ edgeFin (processGraph G σ t) ↔
      ∃ (i : Fin (edgeCount G)), i.val < t ∧ (σ ((edgeFinEquiv G).symm i) : Sym2 V) = e := by
  rw [mem_edgeFin_iff, processGraph_def, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun ⟨i, hit, he⟩ ↦ ⟨⟨i, hit, he⟩, ?_⟩⟩
  rw [← he]; exact G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (Subtype.coe_prop _))

lemma deg_mono [Fintype V] {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) (v : V) :
    deg H₁ v ≤ deg H₂ v := by
  classical
  rw [deg_eq_degree, deg_eq_degree]
  exact H₁.degree_le_of_le h

lemma maxDeg_mono [Fintype V] {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) :
    maxDeg H₁ ≤ maxDeg H₂ := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v, _, hv⟩ :=
      Finset.exists_max_image Finset.univ (fun v ↦ H₁.degree v) Finset.univ_nonempty
    have h1 : H₁.maxDegree ≤ H₁.degree v := by
      unfold SimpleGraph.maxDegree
      have hmax : (Finset.univ.image fun w ↦ H₁.degree w).max ≤ (H₁.degree v : WithBot ℕ) := by
        rw [Finset.max_le_iff]; intro d hd
        rcases Finset.mem_image.mp hd with ⟨w, _, rfl⟩
        exact WithBot.coe_le_coe.mpr (hv w (Finset.mem_univ w))
      cases hm : (Finset.univ.image fun w ↦ H₁.degree w).max with
      | bot => simp
      | coe n => rw [hm] at hmax; exact WithBot.coe_le_coe.mp hmax
    have h2 : H₁.degree v ≤ H₂.degree v := H₁.degree_le_of_le h
    have h3 : H₂.degree v ≤ H₂.maxDegree := H₂.degree_le_maxDegree v
    change H₁.maxDegree ≤ H₂.maxDegree; omega
  · rw [not_nonempty_iff] at hne; simp [maxDeg_eq_maxDegree, SimpleGraph.maxDegree]

lemma smallVertices_anti [Fintype V] {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) (ξ : ℝ) (n : ℕ) :
    smallVertices H₂ ξ n ⊆ smallVertices H₁ ξ n := by
  intro v hv; rw [mem_smallVertices_iff] at hv ⊢
  have hd : (deg H₁ v : ℝ) ≤ (deg H₂ v : ℝ) := by exact_mod_cast deg_mono h v
  linarith

lemma antitone_maxDeg_bound [Fintype V] (n : ℕ) :
    Antitone (fun H : SimpleGraph V ↦ (maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ)) := by
  intro H₁ H₂ h h2
  have hm : (maxDeg H₁ : ℝ) ≤ (maxDeg H₂ : ℝ) := by exact_mod_cast maxDeg_mono h
  linarith

lemma monotone_smallVertices_card_bound [Fintype V] (ε ξ : ℝ) (n : ℕ) :
    Monotone (fun H : SimpleGraph V ↦ (#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2)) := by
  intro H₁ H₂ h h1
  have hc : (#(smallVertices H₂ ξ n) : ℝ) ≤ (#(smallVertices H₁ ξ n) : ℝ) := by
    exact_mod_cast Finset.card_le_card (smallVertices_anti h ξ n)
  linarith

/-- Candidate 4-cycle edge set determined by four vertices `(u, x₁, x₂, x₃)`. -/
def cycle4Edges [DecidableEq V] (t : V × V × V × V) : Finset (Sym2 V) :=
  {s(t.1, t.2.1), s(t.2.1, t.2.2.1), s(t.2.2.1, t.2.2.2), s(t.2.2.2, t.1)}

lemma exists_cycle4Tuple_of_isCycle_le_four [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {A B : Finset V} {n : ℕ} (hbal : IsBalancedBipartite G A B n)
    (hHG : H ≤ G) {u : V} (c : H.Walk u u) (hc : c.IsCycle) (hlen : c.length ≤ 4) :
    ∃ t : V × V × V × V, t.1 = u ∧ #(cycle4Edges t) = 4 ∧ cycle4Edges t ⊆ edgeFin H := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  rcases c with _ | ⟨h01, q1⟩
  · simp at h3
  · rename_i x₁; rcases q1 with _ | ⟨h12, q2⟩
    · simp at h3
    · rename_i x₂; rcases q2 with _ | ⟨h23, q3⟩
      · simp at h3
      · rename_i x₃; rcases q3 with _ | ⟨h30, q4⟩
        · exfalso
          have hdisj := hbal.1.disjoint
          rcases Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ u) with huA | huB
          · have hx₁B : x₁ ∈ B := hbal.1.mem_of_mem_adj huA (hHG h01)
            have hx₂A : x₂ ∈ A := hbal.1.mem_of_mem_adj' hx₁B (hHG h12).symm
            rcases hbal.1.mem_of_adj (hHG h23) with ⟨_, huB⟩ | ⟨hx₂B, _⟩
            · exact Set.disjoint_left.mp hdisj huA huB
            · exact Set.disjoint_left.mp hdisj hx₂A hx₂B
          · have hx₁A : x₁ ∈ A := hbal.1.mem_of_mem_adj' huB (hHG h01).symm
            have hx₂B : x₂ ∈ B := hbal.1.mem_of_mem_adj hx₁A (hHG h12)
            rcases hbal.1.mem_of_adj (hHG h23) with ⟨hx₂A, _⟩ | ⟨_, huA⟩
            · exact Set.disjoint_left.mp hdisj hx₂A hx₂B
            · exact Set.disjoint_left.mp hdisj huA huB
        · cases q4 with
          | nil =>
            refine ⟨(u, x₁, x₂, x₃), rfl, ?_, ?_⟩
            · have hnodup : [s(u, x₁), s(x₁, x₂), s(x₂, x₃), s(x₃, u)].Nodup :=
                hc.isTrail.edges_nodup
              simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
                not_false_eq_true, List.nodup_nil, and_true] at hnodup
              rcases hnodup with ⟨⟨hne12, hne13, hne14⟩, ⟨hne23, hne24⟩, hne34⟩
              simp only [cycle4Edges]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [*]
            · intro e he; simp only [cycle4Edges, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl <;> exact mem_edgeFin_iff.mpr ‹_›
          | cons _ _ => simp only [Walk.length_cons] at hlen; omega

/-- Candidate edge set of a length-1 path from `u` to `v`. -/
def path1Edges (u v : V) : Finset (Sym2 V) := {s(u, v)}

/-- Candidate edge set of a length-2 path `u - x₁ - v`. -/
def path2Edges [DecidableEq V] (u x₁ v : V) : Finset (Sym2 V) := {s(u, x₁), s(x₁, v)}

/-- Candidate edge set of a length-3 path `u - x₁ - x₂ - v`. -/
def path3Edges [DecidableEq V] (u x₁ x₂ v : V) : Finset (Sym2 V) :=
  {s(u, x₁), s(x₁, x₂), s(x₂, v)}

/-- Candidate edge set of a length-4 path `u - x₁ - x₂ - x₃ - v`. -/
def path4Edges [DecidableEq V] (u x₁ x₂ x₃ v : V) : Finset (Sym2 V) :=
  {s(u, x₁), s(x₁, x₂), s(x₂, x₃), s(x₃, v)}

lemma exists_pathTuple_of_isPath_le_four [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (p : H.Walk u v) (hp : p.IsPath) (hlen : p.length ≤ 4) :
    (#(path1Edges u v) = 1 ∧ path1Edges u v ⊆ edgeFin H) ∨
    (∃ x₁ : V, #(path2Edges u x₁ v) = 2 ∧ path2Edges u x₁ v ⊆ edgeFin H) ∨
    (∃ x₁ x₂ : V, #(path3Edges u x₁ x₂ v) = 3 ∧ path3Edges u x₁ x₂ v ⊆ edgeFin H) ∨
    (∃ x₁ x₂ x₃ : V, #(path4Edges u x₁ x₂ x₃ v) = 4 ∧ path4Edges u x₁ x₂ x₃ v ⊆ edgeFin H) := by
  rcases p with _ | ⟨h01, q1⟩
  · exact (huv rfl).elim
  · rename_i x₁; rcases q1 with _ | ⟨h12, q2⟩
    · left; exact ⟨Finset.card_singleton _, fun e he ↦ by
        rw [Finset.mem_singleton.mp he]; exact mem_edgeFin_iff.mpr h01⟩
    · rename_i x₂; rcases q2 with _ | ⟨h23, q3⟩
      · right; left
        have hnodup : [s(u, x₁), s(x₁, v)].Nodup := hp.isTrail.edges_nodup
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true] at hnodup
        refine ⟨x₁, Finset.card_pair hnodup, fun e he ↦ ?_⟩
        simp only [path2Edges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact mem_edgeFin_iff.mpr ‹_›
      · rename_i x₃; rcases q3 with _ | ⟨h3v, q4⟩
        · right; right; left
          have hnodup : [s(u, x₁), s(x₁, x₂), s(x₂, v)].Nodup := hp.isTrail.edges_nodup
          simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true] at hnodup
          rcases hnodup with ⟨⟨hne12, hne13⟩, hne23⟩
          refine ⟨x₁, x₂, ?_, fun e he ↦ ?_⟩
          · simp only [path3Edges]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_singleton] <;> simp [*]
          · simp only [path3Edges, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> exact mem_edgeFin_iff.mpr ‹_›
        · cases q4 with
          | nil =>
            right; right; right
            have hnodup : [s(u, x₁), s(x₁, x₂), s(x₂, x₃), s(x₃, v)].Nodup :=
              hp.isTrail.edges_nodup
            simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_true] at hnodup
            rcases hnodup with ⟨⟨hne12, hne13, hne14⟩, ⟨hne23, hne24⟩, hne34⟩
            refine ⟨x₁, x₂, x₃, ?_, fun e he ↦ ?_⟩
            · simp only [path4Edges]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [*]
            · simp only [path4Edges, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl <;> exact mem_edgeFin_iff.mpr ‹_›
          | cons _ _ => simp only [Walk.length_cons] at hlen; omega

end GraphHelpers

/-! ### 3. Edge-Order Conditioning and Hypergeometric Counting Helpers -/

section EdgeOrderHypergeometric

lemma card_powersetCard_filter_superset {α : Type*} [DecidableEq α]
    (U S : Finset α) (hSU : S ⊆ U) {i : ℕ} (hSi : #S ≤ i) :
    #((U.powersetCard i).filter fun A ↦ S ⊆ A) = (#U - #S).choose (i - #S) := by
  rw [← Finset.card_sdiff_of_subset hSU, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ ↦ A \ S) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hA_pc, hSA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAU, hAi⟩ := Finset.mem_powersetCard.mp hA_pc
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset_sdiff hAU (Finset.Subset.refl _),
      by rw [Finset.card_sdiff_of_subset hSA, hAi]⟩
  · intro A₁ h₁ A₂ h₂ heq
    have hS₁ := (Finset.mem_filter.mp h₁).2
    have hS₂ := (Finset.mem_filter.mp h₂).2
    rw [← Finset.sdiff_union_of_subset hS₁, ← Finset.sdiff_union_of_subset hS₂, heq]
  · intro B hB
    obtain ⟨hBU, hBi⟩ := Finset.mem_powersetCard.mp hB
    have hdisj : Disjoint B S := Finset.disjoint_sdiff.symm.mono_left hBU
    refine ⟨B ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (hBU.trans Finset.sdiff_subset) hSU,
        by rw [Finset.card_union_of_disjoint hdisj, hBi]; omega⟩,
      Finset.subset_union_right⟩,
      Finset.union_sdiff_cancel_right hdisj⟩

lemma card_powersetCard_filter_superset_le {α : Type*} [DecidableEq α]
    (U S : Finset α) (hSU : S ⊆ U) (k : ℕ) :
    #((U.powersetCard k).filter fun A ↦ S ⊆ A) ≤ (#U - #S).choose (k - #S) := by
  by_cases hSk : #S ≤ k
  · exact (card_powersetCard_filter_superset U S hSU hSk).le
  · have hemp : (U.powersetCard k).filter (fun A ↦ S ⊆ A) = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
        iff_false, not_and]
      rintro ⟨_, hAk⟩ hSA
      exact hSk ((Finset.card_le_card hSA).trans_eq hAk)
    simp [hemp]

/-- Candidate `m₁`-edge subsets of `E(G)` compatible with `(E₀, S₀)` and `Q`. -/
noncomputable def goodSubsetsM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m₁ : ℕ)
    (E₀ S₀ : Finset (Sym2 V)) (Q : SimpleGraph V → Prop) : Finset (Finset (Sym2 V)) := by
  classical
  exact ((edgeFin G).powersetCard m₁).filter fun R ↦
    S₀ ⊆ R ∧ Disjoint (E₀ \ S₀) R ∧ Q (SimpleGraph.fromEdgeSet (R : Set (Sym2 V)))

lemma mem_goodSubsetsM_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m₁ : ℕ}
    {E₀ S₀ R : Finset (Sym2 V)} {Q : SimpleGraph V → Prop} :
    R ∈ goodSubsetsM G m₁ E₀ S₀ Q ↔
      R ⊆ edgeFin G ∧ #R = m₁ ∧ S₀ ⊆ R ∧ Disjoint (E₀ \ S₀) R ∧
        Q (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) := by
  classical
  simp only [goodSubsetsM, Finset.mem_filter, Finset.mem_powersetCard]
  tauto

/-- Edge-ordering event where `S₀ ⊆ E(G_{m₁})`, `E₀ \ S₀` is disjoint from `E(G_{m₁})` and
contained in `E(G_{m₂})`, and `Q(G_{m₁})` holds. -/
def splitOrderEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m₁ m₂ : ℕ)
    (E₀ S₀ : Finset (Sym2 V)) (Q : SimpleGraph V → Prop) :
    Set (Equiv.Perm (edgeFin G)) :=
  {σ | S₀ ⊆ edgeFin (processGraph G σ m₁) ∧
    Disjoint (E₀ \ S₀) (edgeFin (processGraph G σ m₁)) ∧
    (E₀ \ S₀) ⊆ edgeFin (processGraph G σ m₂) ∧
    Q (processGraph G σ m₁)}

lemma edgeOrderMeasure_splitOrderEvent_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂M : m₂ ≤ edgeCount G)
    {E₀ S₀ : Finset (Sym2 V)} (hE₀G : E₀ ⊆ edgeFin G)
    (Q : SimpleGraph V → Prop) :
    (edgeOrderMeasure G).real (splitOrderEvent G m₁ m₂ E₀ S₀ Q) ≤
      if #(E₀ \ S₀) ≤ m₂ - m₁ then
        (#(goodSubsetsM G m₁ E₀ S₀ Q) : ℝ) / ((edgeCount G).choose m₁ : ℝ) *
          (((m₂ - m₁).choose #(E₀ \ S₀) : ℝ) / ((edgeCount G - m₁).choose #(E₀ \ S₀) : ℝ))
      else 0 := by
  classical
  let M : ℕ := edgeCount G
  let d : ℕ := #(E₀ \ S₀)
  let k : ℕ := m₂ - m₁
  let remSize : ℕ := M - m₁
  have hm₁M : m₁ ≤ M := hm₁₂.trans hm₂M
  split_ifs with hd_le
  · let : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤
    let evFin : Finset (Equiv.Perm (edgeFin G)) :=
      (Set.toFinite (splitOrderEvent G m₁ m₂ E₀ S₀ Q)).toFinset
    have hev_prob : (edgeOrderMeasure G).real (splitOrderEvent G m₁ m₂ E₀ S₀ Q) =
        (#evFin : ℝ) / (M.factorial : ℝ) := by
      have hev_eq : (Set.univ : Set (Equiv.Perm (edgeFin G))) ∩
          splitOrderEvent G m₁ m₂ E₀ S₀ Q = (evFin : Set (Equiv.Perm (edgeFin G))) := by
        ext σ; simp [evFin]
      have huniv_enc : (Set.univ : Set (Equiv.Perm (edgeFin G))).encard = (M.factorial : ℕ∞) := by
        rw [(Set.toFinite Set.univ).encard_eq_coe_toFinset_card, Set.Finite.toFinset_univ,
          Finset.card_univ, Fintype.card_perm, Fintype.card_coe]
        simp [M, edgeCount_def]
      rw [edgeOrderMeasure_def, measureReal_def,
        uniformOn_apply_finite (Set.toFinite _) MeasurableSet.univ, ENNReal.toReal_div,
        hev_eq, Set.encard_coe_eq_coe_finsetCard, huniv_enc]
      simp
    let eG : edgeFin G ≃ Fin M := edgeFinEquiv G
    have hD_sub : E₀ \ S₀ ⊆ edgeFin G := Finset.sdiff_subset.trans hE₀G
    let B₁ : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 < m₁
    have hB₁_card : #B₁ = m₁ := by
      rw [← Fintype.card_fin m₁]
      refine Finset.card_bij (fun (i : Fin M) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m₁))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hm₁M⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    let eB₁ : ↥B₁ ≃ Fin m₁ := Finset.equivFinOfCardEq hB₁_card
    let Param := (R : ↥(goodSubsetsM G m₁ E₀ S₀ Q)) ×
      ↥((Finset.Ico m₁ m₂).powersetCard d) × (Fin m₁ ≃ ↥R.1) ×
      (Fin d ≃ ↥(E₀ \ S₀)) × (Fin (remSize - d) ≃ ↥((edgeFin G \ R.1) \ (E₀ \ S₀)))
    let mkB₂ : ↥((Finset.Ico m₁ m₂).powersetCard d) → Finset (Fin M) :=
      fun J ↦ Finset.univ.filter fun i : Fin M ↦ i.1 ∈ J.1
    have hB₂_card : ∀ J : ↥((Finset.Ico m₁ m₂).powersetCard d), #(mkB₂ J) = d := by
      intro J
      obtain ⟨hJ_sub, hJ_card⟩ := Finset.mem_powersetCard.mp J.2
      rw [← hJ_card]
      refine Finset.card_bij (fun (i : Fin M) _ ↦ i.1)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp (hJ_sub hx)).2 hm₂M⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have hB₁₂_disj : ∀ J : ↥((Finset.Ico m₁ m₂).powersetCard d), Disjoint B₁ (mkB₂ J) := by
      intro J; rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 : i.1 < m₁ := (Finset.mem_filter.mp hi1).2
      have h2 : i.1 ∈ J.1 := (Finset.mem_filter.mp hi2).2
      have h3 := (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp J.2).1 h2)).1
      omega
    let mkB₃ : ↥((Finset.Ico m₁ m₂).powersetCard d) → Finset (Fin M) :=
      fun J ↦ Finset.univ \ (B₁ ∪ mkB₂ J)
    have hB₃_card : ∀ J : ↥((Finset.Ico m₁ m₂).powersetCard d), #(mkB₃ J) = remSize - d := by
      intro J; dsimp only [mkB₃]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint (hB₁₂_disj J), hB₁_card, hB₂_card J]
      dsimp only [remSize]; omega
    let mkPerm : Param → Equiv.Perm (edgeFin G) := fun ⟨R, J, f₁, f₂, f₃⟩ ↦
      have hR_sub : R.1 ⊆ edgeFin G := (mem_goodSubsetsM_iff.mp R.2).1
      have hR_disj : Disjoint (E₀ \ S₀) R.1 := (mem_goodSubsetsM_iff.mp R.2).2.2.2.1
      let eB₂ : ↥(mkB₂ J) ≃ Fin d := Finset.equivFinOfCardEq (hB₂_card J)
      let eB₃ : ↥(mkB₃ J) ≃ Fin (remSize - d) := Finset.equivFinOfCardEq (hB₃_card J)
      let g : Fin M → edgeFin G := fun i ↦
        if h1 : i ∈ B₁ then ⟨(f₁ (eB₁ ⟨i, h1⟩)).1, hR_sub (f₁ (eB₁ ⟨i, h1⟩)).2⟩
        else if h2 : i ∈ mkB₂ J then ⟨(f₂ (eB₂ ⟨i, h2⟩)).1, hD_sub (f₂ (eB₂ ⟨i, h2⟩)).2⟩
        else
          have h3 : i ∈ mkB₃ J := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ i, by simp [Finset.mem_union, h1, h2]⟩
          ⟨(f₃ (eB₃ ⟨i, h3⟩)).1,
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (f₃ (eB₃ ⟨i, h3⟩)).2).1).1⟩
      have hg_inj : Function.Injective g := by
        intro i j hij; dsimp only [g] at hij
        split_ifs at hij with hi1 hj1 hj2 hi2
        · exact Subtype.ext_iff.mp (eB₁.injective (f₁.injective (Subtype.ext (Subtype.mk.inj hij))))
        · exact (Finset.disjoint_left.mp hR_disj (f₂ (eB₂ ⟨j, hj2⟩)).2
            (Subtype.mk.inj hij ▸ (f₁ (eB₁ ⟨i, hi1⟩)).2)).elim
        · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (f₃ (eB₃ _)).2).1).2
            (Subtype.mk.inj hij ▸ (f₁ (eB₁ ⟨i, hi1⟩)).2)).elim
        · exact (Finset.disjoint_left.mp hR_disj (f₂ (eB₂ ⟨i, hi2⟩)).2
            (Subtype.mk.inj hij.symm ▸ (f₁ (eB₁ ⟨j, ‹j ∈ B₁›⟩)).2)).elim
        · exact Subtype.ext_iff.mp (eB₂.injective (f₂.injective (Subtype.ext (Subtype.mk.inj hij))))
        · exact ((Finset.mem_sdiff.mp (f₃ (eB₃ _)).2).2
            (Subtype.mk.inj hij ▸ (f₂ (eB₂ ⟨i, hi2⟩)).2)).elim
        · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (f₃ (eB₃ _)).2).1).2
            (Subtype.mk.inj hij.symm ▸ (f₁ (eB₁ ⟨j, ‹j ∈ B₁›⟩)).2)).elim
        · exact ((Finset.mem_sdiff.mp (f₃ (eB₃ _)).2).2
            (Subtype.mk.inj hij.symm ▸ (f₂ (eB₂ ⟨j, ‹j ∈ mkB₂ J›⟩)).2)).elim
        · exact Subtype.ext_iff.mp (eB₃.injective (f₃.injective (Subtype.ext (Subtype.mk.inj hij))))
      eG.trans (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_coe]; rfl⟩))
    have hsurj : ∀ σ ∈ evFin, ∃ p : Param, mkPerm p = σ := by
      intro σ hσ
      obtain ⟨hS₀_sub, hdisj_D, hsub_D2, hQ₁⟩ := (Set.Finite.mem_toFinset _).mp hσ
      let R_set : Finset (Sym2 V) := edgeFin (processGraph G σ m₁)
      have hR_sub : R_set ⊆ edgeFin G := edgeFin_mono (processGraph_le G σ m₁)
      have hR_card : #R_set = m₁ := edgeCount_processGraph G σ hm₁M
      have hR_good : R_set ∈ goodSubsetsM G m₁ E₀ S₀ Q := by
        rw [mem_goodSubsetsM_iff]
        refine ⟨hR_sub, hR_card, hS₀_sub, hdisj_D, ?_⟩
        rwa [fromEdgeSet_edgeFin_processGraph]
      let R : ↥(goodSubsetsM G m₁ E₀ S₀ Q) := ⟨R_set, hR_good⟩
      let B₂_σ : Finset (Fin M) :=
        Finset.univ.filter fun i : Fin M ↦ (σ (eG.symm i) : Sym2 V) ∈ E₀ \ S₀
      have hB₂_σ_Ico : ∀ i ∈ B₂_σ, i.1 ∈ Finset.Ico m₁ m₂ := by
        intro i hi
        have hiD : (σ (eG.symm i) : Sym2 V) ∈ E₀ \ S₀ := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Ico]; refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          exact Finset.disjoint_left.mp hdisj_D hiD
            ((mem_edgeFin_processGraph_iff G σ m₁ _).mpr ⟨i, hlt, rfl⟩)
        · obtain ⟨i', hi'2, heq⟩ := (mem_edgeFin_processGraph_iff G σ m₂ _).mp (hsub_D2 hiD)
          have hi_eq : i' = i := eG.symm.injective (σ.injective (Subtype.ext heq))
          rwa [← hi_eq]
      have hB₂_σ_card : #B₂_σ = d := by
        dsimp only [d]
        refine Finset.card_bij (fun (i : Fin M) _ ↦ (σ (eG.symm i) : Sym2 V))
          (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ eG.symm.injective (σ.injective (Subtype.ext h)))
          (fun e he ↦ ?_)
        obtain ⟨i, _, rfl⟩ := (mem_edgeFin_processGraph_iff G σ m₂ e).mp (hsub_D2 he)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      let J_set : Finset ℕ := B₂_σ.image Fin.val
      have hJ_mem : J_set ∈ (Finset.Ico m₁ m₂).powersetCard d := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by rw [Finset.card_image_of_injective _ Fin.val_injective, hB₂_σ_card]⟩
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hB₂_σ_Ico i hi
      let J : ↥((Finset.Ico m₁ m₂).powersetCard d) := ⟨J_set, hJ_mem⟩
      have hB₂_eq : mkB₂ J = B₂_σ := by
        ext i; simp only [mkB₂, J, J_set, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact ⟨fun ⟨i', hi', hval⟩ ↦ (Fin.ext hval) ▸ hi', fun hi ↦ ⟨i, hi, rfl⟩⟩
      let φ₁ : ↥B₁ → ↥R.1 := fun i ↦ ⟨(σ (eG.symm i.1) : Sym2 V),
        (mem_edgeFin_processGraph_iff G σ m₁ _).mpr ⟨i.1, (Finset.mem_filter.mp i.2).2, rfl⟩⟩
      let f₁ : Fin m₁ ≃ ↥R.1 := eB₁.symm.trans (Equiv.ofBijective φ₁
        ((Fintype.bijective_iff_injective_and_card φ₁).mpr ⟨fun _ _ h ↦
          Subtype.ext (eG.symm.injective (σ.injective (Subtype.ext (Subtype.mk.inj h)))),
          by simp [hB₁_card, hR_card, R]⟩))
      let eB₂ : ↥(mkB₂ J) ≃ Fin d := Finset.equivFinOfCardEq (hB₂_card J)
      let φ₂ : ↥(mkB₂ J) → ↥(E₀ \ S₀) := fun i ↦
        have hi_B₂ : i.1 ∈ B₂_σ := hB₂_eq ▸ i.2
        ⟨(σ (eG.symm i.1) : Sym2 V), (Finset.mem_filter.mp hi_B₂).2⟩
      let f₂ : Fin d ≃ ↥(E₀ \ S₀) := eB₂.symm.trans (Equiv.ofBijective φ₂
        ((Fintype.bijective_iff_injective_and_card φ₂).mpr ⟨fun _ _ h ↦
          Subtype.ext (eG.symm.injective (σ.injective (Subtype.ext (Subtype.mk.inj h)))),
          by rw [Fintype.card_coe (mkB₂ J), Fintype.card_coe (E₀ \ S₀), hB₂_card J]⟩))
      let eB₃ : ↥(mkB₃ J) ≃ Fin (remSize - d) := Finset.equivFinOfCardEq (hB₃_card J)
      let φ₃ : ↥(mkB₃ J) → ↥((edgeFin G \ R.1) \ (E₀ \ S₀)) := fun i ↦
        have hnot12 := (Finset.mem_sdiff.mp i.2).2
        have hnotR : (σ (eG.symm i.1) : Sym2 V) ∉ R_set := by
          intro hiR; obtain ⟨i', hi'1, heq⟩ := (mem_edgeFin_processGraph_iff G σ m₁ _).mp hiR
          have hi_eq : i' = i.1 := eG.symm.injective (σ.injective (Subtype.ext heq))
          exact hnot12 (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq ▸ hi'1⟩))
        have hnotD : (σ (eG.symm i.1) : Sym2 V) ∉ E₀ \ S₀ := fun hiD ↦
          hnot12 (Finset.mem_union_right _
            (hB₂_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiD⟩))
        ⟨(σ (eG.symm i.1) : Sym2 V),
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Subtype.coe_prop _, hnotR⟩, hnotD⟩⟩
      have hOut_card : #((edgeFin G \ R.1) \ (E₀ \ S₀)) = remSize - d := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_sdiff.mpr ⟨hD_sub, hdisj_D⟩),
          Finset.card_sdiff_of_subset hR_sub]
        dsimp only [remSize, M, d, R]; rw [edgeCount_def, hR_card]
      let f₃ : Fin (remSize - d) ≃ ↥((edgeFin G \ R.1) \ (E₀ \ S₀)) := eB₃.symm.trans
        (Equiv.ofBijective φ₃ ((Fintype.bijective_iff_injective_and_card φ₃).mpr ⟨fun _ _ h ↦
          Subtype.ext (eG.symm.injective (σ.injective (Subtype.ext (Subtype.mk.inj h)))),
          by rw [Fintype.card_coe (mkB₃ J), Fintype.card_coe ((edgeFin G \ R.1) \ (E₀ \ S₀)),
            hB₃_card J, hOut_card]⟩))
      refine ⟨⟨R, J, f₁, f₂, f₃⟩, Equiv.ext fun e ↦ Subtype.ext ?_⟩
      dsimp only [mkPerm]
      rw [Equiv.trans_apply, Equiv.ofBijective_apply]
      set i := eG e; have he_eq : eG.symm i = e := eG.symm_apply_apply e
      split_ifs with h1 h2
      · simp [f₁, φ₁, he_eq]
      · simp [f₂, eB₂, φ₂, he_eq]
      · simp [f₃, eB₃, φ₃, he_eq]
    have hcard_fin_equiv : ∀ (S : Finset (Sym2 V)) {a : ℕ},
        #S = a → Fintype.card (Fin a ≃ ↥S) = a.factorial := by
      intro S a h
      have hcard : Fintype.card ↥S = a := (Fintype.card_coe S).trans h
      rw [Fintype.card_congr
        (Equiv.equivCongr (Equiv.refl (Fin a)) (Fintype.equivFinOfCardEq hcard)),
        Fintype.card_perm, Fintype.card_fin]
    have hcard_le : #evFin ≤ #(goodSubsetsM G m₁ E₀ S₀ Q) * m₁.factorial *
        (k.choose d * d.factorial * (remSize - d).factorial) := by
      have hsub_img : evFin ⊆ Finset.univ.image mkPerm := fun σ hσ ↦ by
        obtain ⟨p, rfl⟩ := hsurj σ hσ; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      calc
        #evFin ≤ #(Finset.univ.image mkPerm) := Finset.card_le_card hsub_img
        _ ≤ #(Finset.univ : Finset Param) := Finset.card_image_le
        _ = Fintype.card Param := Finset.card_univ
        _ = #(goodSubsetsM G m₁ E₀ S₀ Q) *
              (k.choose d * (m₁.factorial * (d.factorial * (remSize - d).factorial))) := by
              simp only [Param, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
                Finset.card_powersetCard, Nat.card_Ico]
              rw [hcard_fin_equiv (E₀ \ S₀) rfl]
              have hsum : ∀ R : ↥(goodSubsetsM G m₁ E₀ S₀ Q),
                  (m₂ - m₁).choose d *
                    (Fintype.card (Fin m₁ ≃ ↥R.1) *
                      ((#(E₀ \ S₀)).factorial *
                        Fintype.card (Fin (remSize - d) ≃ ↥((edgeFin G \ R.1) \ (E₀ \ S₀))))) =
                  k.choose d * (m₁.factorial * (d.factorial * (remSize - d).factorial)) := by
                intro R
                have h1 : Fintype.card (Fin m₁ ≃ ↥R.1) = m₁.factorial :=
                  hcard_fin_equiv R.1 (mem_goodSubsetsM_iff.mp R.2).2.1
                have h3 : Fintype.card (Fin (remSize - d) ≃ ↥((edgeFin G \ R.1) \ (E₀ \ S₀))) =
                    (remSize - d).factorial := by
                  refine hcard_fin_equiv ((edgeFin G \ R.1) \ (E₀ \ S₀)) ?_
                  rw [Finset.card_sdiff_of_subset
                    (Finset.subset_sdiff.mpr ⟨hD_sub, (mem_goodSubsetsM_iff.mp R.2).2.2.2.1⟩),
                    Finset.card_sdiff_of_subset (mem_goodSubsetsM_iff.mp R.2).1,
                    (mem_goodSubsetsM_iff.mp R.2).2.1]
                  dsimp only [remSize, M, d]; rw [edgeCount_def]
                rw [h1, h3]
              simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        _ = #(goodSubsetsM G m₁ E₀ S₀ Q) * m₁.factorial *
              (k.choose d * d.factorial * (remSize - d).factorial) := by ring
    have hdk_rem : d ≤ remSize := hd_le.trans (by dsimp only [k, remSize]; omega)
    have hfact1_r : (m₁.factorial : ℝ) * (remSize.factorial : ℝ) * (M.choose m₁ : ℝ) =
        (M.factorial : ℝ) := by
      exact_mod_cast (by have := Nat.choose_mul_factorial_mul_factorial hm₁M
                         dsimp only [remSize]; linarith :
        m₁.factorial * remSize.factorial * M.choose m₁ = M.factorial)
    have hfact2_r : (d.factorial : ℝ) * ((remSize - d).factorial : ℝ) * (remSize.choose d : ℝ) =
        (remSize.factorial : ℝ) := by
      exact_mod_cast (by have := Nat.choose_mul_factorial_mul_factorial hdk_rem; linarith :
        d.factorial * (remSize - d).factorial * remSize.choose d = remSize.factorial)
    have hM_fac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have hch1_pos : (0 : ℝ) < (M.choose m₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm₁M)
    have hch2_pos : (0 : ℝ) < (remSize.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdk_rem)
    rw [hev_prob]
    calc
      (#evFin : ℝ) / (M.factorial : ℝ)
          ≤ ((#(goodSubsetsM G m₁ E₀ S₀ Q) : ℝ) * (m₁.factorial : ℝ) *
              ((k.choose d : ℝ) * (d.factorial : ℝ) * ((remSize - d).factorial : ℝ))) /
              (M.factorial : ℝ) := by gcongr; exact_mod_cast hcard_le
      _ = (#(goodSubsetsM G m₁ E₀ S₀ Q) : ℝ) / (M.choose m₁ : ℝ) *
            ((k.choose d : ℝ) / (remSize.choose d : ℝ)) := by
            rw [div_mul_div_comm, div_eq_iff hM_fac_pos.ne', ← hfact1_r, ← hfact2_r]
            field_simp [hch1_pos.ne', hch2_pos.ne']
  · have hemp : splitOrderEvent G m₁ m₂ E₀ S₀ Q = ∅ := by
      ext σ; simp only [splitOrderEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hdisj, hsub2, _⟩
      have hsub_diff : E₀ \ S₀ ⊆
          edgeFin (processGraph G σ m₂) \ edgeFin (processGraph G σ m₁) := fun e he ↦
        Finset.mem_sdiff.mpr ⟨hsub2 he, Finset.disjoint_left.mp hdisj he⟩
      have hcard_diff : #(edgeFin (processGraph G σ m₂) \ edgeFin (processGraph G σ m₁)) =
          m₂ - m₁ := by
        rw [Finset.card_sdiff_of_subset (edgeFin_mono (processGraph_mono G σ hm₁₂))]
        change edgeCount (processGraph G σ m₂) - edgeCount (processGraph G σ m₁) = m₂ - m₁
        rw [edgeCount_processGraph G σ hm₂M, edgeCount_processGraph G σ hm₁M]
      exact hd_le ((Finset.card_le_card hsub_diff).trans_eq hcard_diff)
    rw [hemp, measureReal_empty]

/-- Hypergeometric counting bound on `goodSubsetsM` for one low-degree vertex `u`. -/
lemma card_goodSubsetsM_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m₁ t : ℕ)
    {E₀ S₀ : Finset (Sym2 V)} (hE₀G : E₀ ⊆ edgeFin G) (hS₀E₀ : S₀ ⊆ E₀) (u : V) :
    let Iu := (edgeFin G).filter fun e ↦ u ∈ e
    let s₁ := #(S₀ ∩ Iu)
    let s₂ := #(S₀ \ Iu)
    #(goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t)) ≤
      ∑ i ∈ Finset.Icc s₁ t,
        (deg G u - s₁).choose (i - s₁) * (edgeCount G - deg G u - s₂).choose (m₁ - i - s₂) := by
  intro Iu_raw s₁ s₂
  obtain ⟨Iu, hIu_def⟩ : ∃ Iu, Iu_raw = Iu := ⟨_, rfl⟩
  let Ou : Finset (Sym2 V) := edgeFin G \ Iu
  have hIu_sub : Iu ⊆ edgeFin G := by rw [← hIu_def]; exact Finset.filter_subset _ _
  have hIu_card : #Iu = deg G u := by
    rw [← hIu_def]; convert card_incidentEdges_eq_deg G u
  have hOu_card : #Ou = edgeCount G - deg G u := by
    rw [Finset.card_sdiff_of_subset hIu_sub, edgeCount_def, hIu_card]
  let S₁ : Finset (Sym2 V) := S₀ ∩ Iu
  let S₂ : Finset (Sym2 V) := S₀ \ Iu
  have hS₀G : S₀ ⊆ edgeFin G := hS₀E₀.trans hE₀G
  have hS₁_sub : S₁ ⊆ Iu := Finset.inter_subset_right
  have hS₂_sub : S₂ ⊆ Ou := Finset.sdiff_subset_sdiff hS₀G (Finset.Subset.refl _)
  have hs₁_card : #S₁ = s₁ := by dsimp only [S₁, s₁]; rw [hIu_def]
  have hs₂_card : #S₂ = s₂ := by dsimp only [S₂, s₂]; rw [hIu_def]
  let pairFn : Finset (Sym2 V) → Finset (Sym2 V) × Finset (Sym2 V) := fun R ↦ (R ∩ Iu, R \ Iu)
  have hpair_inj : Set.InjOn pairFn
      (goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t) : Set (Finset (Sym2 V))) := by
    intro R₁ _ R₂ _ h
    rw [← Finset.sdiff_union_inter R₁ Iu, ← Finset.sdiff_union_inter R₂ Iu,
      (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  let target : Finset (Finset (Sym2 V) × Finset (Sym2 V)) :=
    (Finset.Icc s₁ t).biUnion fun i ↦
      ((Iu.powersetCard i).filter fun A ↦ S₁ ⊆ A) ×ˢ
        ((Ou.powersetCard (m₁ - i)).filter fun B ↦ S₂ ⊆ B)
  have hmaps : ∀ R ∈ goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t), pairFn R ∈ target := by
    intro R hR
    obtain ⟨hRG, hRcard, hS₀R, _, hdegu⟩ := mem_goodSubsetsM_iff.mp hR
    have hH_fin : edgeFin (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) = R :=
      edgeFin_fromEdgeSet_of_subset hRG
    have hdeg_eq : #(R ∩ Iu) = deg (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) u := by
      rw [← card_incidentEdges_eq_deg, hH_fin, ← hIu_def]; congr 1; ext e
      simp only [Iu_raw, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨heR, _, hue⟩ ↦ ⟨heR, hue⟩, fun ⟨heR, hue⟩ ↦ ⟨heR, hRG heR, hue⟩⟩
    have hi_le_t : #(R ∩ Iu) ≤ t := hdeg_eq ▸ hdegu
    have hs₁_sub_R : S₁ ⊆ R ∩ Iu := Finset.inter_subset_inter_right hS₀R
    have hs₂_sub_R : S₂ ⊆ R \ Iu := Finset.sdiff_subset_sdiff hS₀R (Finset.Subset.refl _)
    have hdiff_card : #(R \ Iu) = m₁ - #(R ∩ Iu) := by
      have h := Finset.card_inter_add_card_sdiff R Iu; omega
    rw [Finset.mem_biUnion]
    exact ⟨#(R ∩ Iu), Finset.mem_Icc.mpr ⟨hs₁_card ▸ Finset.card_le_card hs₁_sub_R, hi_le_t⟩,
      Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
          hs₁_sub_R⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff hRG (Finset.Subset.refl _), hdiff_card⟩, hs₂_sub_R⟩⟩⟩
  calc
    #(goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t))
        = #((goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t)).image pairFn) :=
          (Finset.card_image_of_injOn hpair_inj).symm
    _ ≤ #target := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ ≤ ∑ i ∈ Finset.Icc s₁ t,
          #(((Iu.powersetCard i).filter fun A ↦ S₁ ⊆ A) ×ˢ
            ((Ou.powersetCard (m₁ - i)).filter fun B ↦ S₂ ⊆ B)) := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc s₁ t,
          (deg G u - s₁).choose (i - s₁) * (edgeCount G - deg G u - s₂).choose (m₁ - i - s₂) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.card_product, ← hOu_card, ← hIu_card, ← hs₁_card, ← hs₂_card]
          exact Nat.mul_le_mul (card_powersetCard_filter_superset_le Iu S₁ hS₁_sub i)
            (card_powersetCard_filter_superset_le Ou S₂ hS₂_sub (m₁ - i))

/-- Hypergeometric counting bound on `goodSubsetsM` for two distinct low-degree vertices `u ≠ v`. -/
lemma card_goodSubsetsM_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m₁ t : ℕ)
    {E₀ S₀ : Finset (Sym2 V)} (hE₀G : E₀ ⊆ edgeFin G) (hS₀E₀ : S₀ ⊆ E₀) {u v : V} :
    let Iu := (edgeFin G).filter fun e ↦ u ∈ e
    let Iv := (edgeFin G).filter fun e ↦ v ∈ e
    let Iv' := Iv \ Iu
    let s₁ := #(S₀ ∩ Iu)
    let s₂ := #(S₀ ∩ Iv')
    let s₃ := #(S₀ \ (Iu ∪ Iv'))
    #(goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t ∧ deg H v ≤ t)) ≤
      ∑ i ∈ Finset.Icc s₁ t, ∑ j ∈ Finset.Icc s₂ t,
        (deg G u - s₁).choose (i - s₁) * (#Iv' - s₂).choose (j - s₂) *
          (edgeCount G - deg G u - #Iv' - s₃).choose (m₁ - i - j - s₃) := by
  intro Iu_raw Iv_raw Iv'_raw s₁ s₂ s₃
  obtain ⟨Iu, hIu_def⟩ : ∃ Iu, Iu_raw = Iu := ⟨_, rfl⟩
  obtain ⟨Iv, hIv_def⟩ : ∃ Iv, Iv_raw = Iv := ⟨_, rfl⟩
  obtain ⟨Iv', hIv'_def⟩ : ∃ Iv', Iv'_raw = Iv' := ⟨_, rfl⟩
  have hIv'_eq : Iv' = Iv \ Iu := by rw [← hIv'_def, ← hIv_def, ← hIu_def]
  let Ouv : Finset (Sym2 V) := edgeFin G \ (Iu ∪ Iv')
  have hIu_card : #Iu = deg G u := by
    rw [← hIu_def]; convert card_incidentEdges_eq_deg G u
  have hIu_sub : Iu ⊆ edgeFin G := by rw [← hIu_def]; exact Finset.filter_subset _ _
  have hIv_sub : Iv ⊆ edgeFin G := by rw [← hIv_def]; exact Finset.filter_subset _ _
  have hIv'_sub : Iv' ⊆ edgeFin G := by rw [hIv'_eq]; exact Finset.sdiff_subset.trans hIv_sub
  have hdisj_uv : Disjoint Iu Iv' := by rw [hIv'_eq]; exact Finset.disjoint_sdiff
  have hOuv_card : #Ouv = edgeCount G - deg G u - #Iv' := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hIu_sub hIv'_sub),
      Finset.card_union_of_disjoint hdisj_uv, edgeCount_def, hIu_card]; omega
  let S₁ : Finset (Sym2 V) := S₀ ∩ Iu
  let S₂ : Finset (Sym2 V) := S₀ ∩ Iv'
  let S₃ : Finset (Sym2 V) := S₀ \ (Iu ∪ Iv')
  have hS₀G : S₀ ⊆ edgeFin G := hS₀E₀.trans hE₀G
  have hS₁_sub : S₁ ⊆ Iu := Finset.inter_subset_right
  have hS₂_sub : S₂ ⊆ Iv' := Finset.inter_subset_right
  have hS₃_sub : S₃ ⊆ Ouv := Finset.sdiff_subset_sdiff hS₀G (Finset.Subset.refl _)
  have hs₁_card : #S₁ = s₁ := by dsimp only [S₁, s₁]; rw [hIu_def]
  have hs₂_card : #S₂ = s₂ := by dsimp only [S₂, s₂]; rw [hIv'_def]
  have hs₃_card : #S₃ = s₃ := by dsimp only [S₃, s₃]; rw [hIu_def, hIv'_def]
  let tripleFn : Finset (Sym2 V) →
      Finset (Sym2 V) × Finset (Sym2 V) × Finset (Sym2 V) :=
    fun R ↦ (R ∩ Iu, R ∩ Iv', R \ (Iu ∪ Iv'))
  have htriple_inj : Set.InjOn tripleFn
      (goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t ∧ deg H v ≤ t) :
        Set (Finset (Sym2 V))) := by
    intro R₁ _ R₂ _ h
    have h12_1 : R₁ ∩ (Iu ∪ Iv') = (R₁ ∩ Iu) ∪ (R₁ ∩ Iv') := Finset.inter_union_distrib_left ..
    have h12_2 : R₂ ∩ (Iu ∪ Iv') = (R₂ ∩ Iu) ∪ (R₂ ∩ Iv') := Finset.inter_union_distrib_left ..
    rw [← Finset.sdiff_union_inter R₁ (Iu ∪ Iv'), ← Finset.sdiff_union_inter R₂ (Iu ∪ Iv'),
      h12_1, h12_2, (Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1,
      (Prod.mk.inj (Prod.mk.inj h).2).2]
  let idxSet : Finset (ℕ × ℕ) := Finset.Icc s₁ t ×ˢ Finset.Icc s₂ t
  let target : Finset (Finset (Sym2 V) × Finset (Sym2 V) × Finset (Sym2 V)) :=
    idxSet.biUnion fun p ↦
      ((Iu.powersetCard p.1).filter fun A ↦ S₁ ⊆ A) ×ˢ
        (((Iv'.powersetCard p.2).filter fun B ↦ S₂ ⊆ B) ×ˢ
          ((Ouv.powersetCard (m₁ - p.1 - p.2)).filter fun C ↦ S₃ ⊆ C))
  have hmaps : ∀ R ∈ goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t ∧ deg H v ≤ t),
      tripleFn R ∈ target := by
    intro R hR
    obtain ⟨hRG, hRcard, hS₀R, _, hdegu, hdegv⟩ := mem_goodSubsetsM_iff.mp hR
    have hH_fin : edgeFin (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) = R :=
      edgeFin_fromEdgeSet_of_subset hRG
    have hdegu_eq : #(R ∩ Iu) = deg (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) u := by
      rw [← card_incidentEdges_eq_deg, hH_fin, ← hIu_def]; congr 1; ext e
      simp only [Iu_raw, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨heR, _, hue⟩ ↦ ⟨heR, hue⟩, fun ⟨heR, hue⟩ ↦ ⟨heR, hRG heR, hue⟩⟩
    have hdegv_eq : #(R ∩ Iv) = deg (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) v := by
      rw [← card_incidentEdges_eq_deg, hH_fin, ← hIv_def]; congr 1; ext e
      simp only [Iv_raw, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨heR, _, hve⟩ ↦ ⟨heR, hve⟩, fun ⟨heR, hve⟩ ↦ ⟨heR, hRG heR, hve⟩⟩
    have hj_le_t : #(R ∩ Iv') ≤ t := by
      have hsub_iv : R ∩ Iv' ⊆ R ∩ Iv := by
        rw [hIv'_eq]; exact Finset.inter_subset_inter_left Finset.sdiff_subset
      exact (Finset.card_le_card hsub_iv).trans (hdegv_eq ▸ hdegv)
    have hs₁_sub_R : S₁ ⊆ R ∩ Iu := Finset.inter_subset_inter_right hS₀R
    have hs₂_sub_R : S₂ ⊆ R ∩ Iv' := Finset.inter_subset_inter_right hS₀R
    have hs₃_sub_R : S₃ ⊆ R \ (Iu ∪ Iv') := Finset.sdiff_subset_sdiff hS₀R (Finset.Subset.refl _)
    have hdisj_R : Disjoint (R ∩ Iu) (R ∩ Iv') :=
      hdisj_uv.mono Finset.inter_subset_right Finset.inter_subset_right
    have hdiff_card : #(R \ (Iu ∪ Iv')) = m₁ - #(R ∩ Iu) - #(R ∩ Iv') := by
      have h1 := Finset.card_inter_add_card_sdiff R (Iu ∪ Iv')
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj_R, hRcard] at h1
      omega
    rw [Finset.mem_biUnion]
    exact ⟨(#(R ∩ Iu), #(R ∩ Iv')),
      Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hs₁_card ▸ Finset.card_le_card hs₁_sub_R, hdegu_eq ▸ hdegu⟩,
         Finset.mem_Icc.mpr ⟨hs₂_card ▸ Finset.card_le_card hs₂_sub_R, hj_le_t⟩⟩,
      Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
          hs₁_sub_R⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
            hs₂_sub_R⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff hRG (Finset.Subset.refl _), hdiff_card⟩,
            hs₃_sub_R⟩⟩⟩⟩
  calc
    #(goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t ∧ deg H v ≤ t))
        = #((goodSubsetsM G m₁ E₀ S₀ (fun H ↦ deg H u ≤ t ∧ deg H v ≤ t)).image tripleFn) :=
          (Finset.card_image_of_injOn htriple_inj).symm
    _ ≤ #target := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ ≤ ∑ p ∈ idxSet,
          #(((Iu.powersetCard p.1).filter fun A ↦ S₁ ⊆ A) ×ˢ
            (((Iv'.powersetCard p.2).filter fun B ↦ S₂ ⊆ B) ×ˢ
              ((Ouv.powersetCard (m₁ - p.1 - p.2)).filter fun C ↦ S₃ ⊆ C))) :=
          Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc s₁ t, ∑ j ∈ Finset.Icc s₂ t,
          (deg G u - s₁).choose (i - s₁) * (#Iv'_raw - s₂).choose (j - s₂) *
            (edgeCount G - deg G u - #Iv'_raw - s₃).choose (m₁ - i - j - s₃) := by
          rw [Finset.sum_product]
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Finset.card_product, Finset.card_product, hIv'_def,
            ← hOuv_card, ← hIu_card, ← hs₁_card, ← hs₂_card, ← hs₃_card, ← mul_assoc]
          exact Nat.mul_le_mul (Nat.mul_le_mul
            (card_powersetCard_filter_superset_le Iu S₁ hS₁_sub i)
            (card_powersetCard_filter_superset_le Iv' S₂ hS₂_sub j))
            (card_powersetCard_filter_superset_le Ouv S₃ hS₃_sub (m₁ - i - j))

end EdgeOrderHypergeometric

end Papers.arxiv_2606_11992
