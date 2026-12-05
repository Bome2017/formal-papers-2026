module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29564.DustRegime

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Connectivity Threshold, Hub Diameter Bounds, Subcritical Dust Regime, and Connectivity Regimes

This module formalizes stochastic domination of $\mathbb{G}_n(\alpha, \varepsilon)$ over the
Erdős–Rényi model, the supercritical connectivity threshold, hub-driven diameter-two bounds, the
subcritical dust regime (appearance of isolated vertices and disconnection with high probability),
and the full classification of connectivity and diameter regimes across $\alpha \in (0, 1]$ and
$\alpha > 1$ under standard Lean axioms.

## Main declarations

- **Stochastic domination, supercritical connectivity, and hub diameter bounds**:
  `Papers.arxiv_2610_29564.inhomogeneousRandomMeasure_real_mono_of_le_of_isUpperSet`,
  `Papers.arxiv_2610_29564.binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet`,
  `Papers.arxiv_2610_29564.tendsto_connected_of_mul_div_log_atTop`,
  `Papers.arxiv_2610_29564.tendsto_graphLaw_connected_of_mul_div_log_atTop`,
  `Papers.arxiv_2610_29564.coreHubs_nonempty_le_ediam_le_connected`,
  `Papers.arxiv_2610_29564.coreHubs_nonempty_le_diam_le_two_le_connected`,
  `Papers.arxiv_2610_29564.tendsto_coreHubs_nonempty_of_rpow_mul_atTop`,
  `Papers.arxiv_2610_29564.tendsto_ediam_le_two_of_rpow_mul_atTop`,
  `Papers.arxiv_2610_29564.tendsto_diam_le_two_of_rpow_mul_atTop`,
  `Papers.arxiv_2610_29564.tendsto_connected_of_rpow_mul_atTop`.
- **Subcritical dust regime**:
  `Papers.arxiv_2610_29564.one_le_isolatedCount_iff`,
  `Papers.arxiv_2610_29564.tendsto_isolatedCount_pos_of_rpow_mul_zero`,
  `Papers.arxiv_2610_29564.tendsto_not_connected_of_rpow_mul_zero`,
  `Papers.arxiv_2610_29564.tendsto_isolatedCount_pos_of_mul_div_log_zero`,
  `Papers.arxiv_2610_29564.tendsto_not_connected_of_mul_div_log_zero`,
  `Papers.arxiv_2610_29564.tendsto_isolatedCount_pos_of_subcritical`,
  `Papers.arxiv_2610_29564.tendsto_not_connected_of_subcritical`,
  `Papers.arxiv_2610_29564.tendsto_graphLaw_not_connected_of_subcritical`.
- **Connectivity and diameter regimes**:
  `Papers.arxiv_2610_29564.connectivity_regimes_le_one`,
  `Papers.arxiv_2610_29564.connectivity_regimes_gt_one`,
  `Papers.arxiv_2610_29564.connectivity_regimes`,
  `Papers.arxiv_2610_29564.connectivity_regimes_graphLaw`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.2.1 & Section 2.3, Theorem 2 (`\label{thm:dust and connectivity threshold}`,
  lines 611–630 & 1051–1059): `connectivity_regimes_le_one`, `connectivity_regimes_gt_one`,
  `connectivity_regimes`, `connectivity_regimes_graphLaw`.
- Section 2.1 (`\label{connectivityregime}`, lines 916–970):
  - Lemma 2.1 (`\label{connectivity1}`, lines 917–930):
    `inhomogeneousRandomMeasure_real_mono_of_le_of_isUpperSet`,
    `binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet`,
    `tendsto_connected_of_mul_div_log_atTop`, `tendsto_graphLaw_connected_of_mul_div_log_atTop`.
  - Proposition 2.2 (`\label{core_bounds}`, lines 933–957):
    `coreHubs_nonempty_le_ediam_le_connected`, `coreHubs_nonempty_le_diam_le_two_le_connected`.
  - Corollary 2.3 (`\label{conalpha}`, lines 959–969):
    `tendsto_coreHubs_nonempty_of_rpow_mul_atTop`, `tendsto_ediam_le_two_of_rpow_mul_atTop`,
    `tendsto_diam_le_two_of_rpow_mul_atTop`, `tendsto_connected_of_rpow_mul_atTop`.
- Section 2.2, Lemma 2.4 (`\label{dust}`, lines 993–1038):
  `tendsto_isolatedCount_pos_of_rpow_mul_zero`, `tendsto_not_connected_of_rpow_mul_zero`,
  `tendsto_isolatedCount_pos_of_mul_div_log_zero`, `tendsto_not_connected_of_mul_div_log_zero`,
  `tendsto_isolatedCount_pos_of_subcritical`, `tendsto_not_connected_of_subcritical`,
  `tendsto_graphLaw_not_connected_of_subcritical`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Measure ProbabilityTheory Real Set
open scoped ENNReal NNReal Finset ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Stochastic domination, supercritical connectivity, and hub diameter bounds -/

private lemma integrable_of_unit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2)

private noncomputable def unitSubComplement (p₀ p₁ : unitInterval) : unitInterval :=
  if h1 : (p₀ : ℝ) = 1 then 0
  else if hle : (p₀ : ℝ) ≤ (p₁ : ℝ) then
    ⟨((p₁ : ℝ) - (p₀ : ℝ)) / (1 - (p₀ : ℝ)),
      div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr p₀.2.2),
      (div_le_one (sub_pos.mpr (lt_of_le_of_ne p₀.2.2 h1))).mpr (by linarith [p₁.2.2])⟩
  else 0

private lemma one_sub_mul_unitSubComplement {p₀ p₁ : unitInterval} (hle : (p₀ : ℝ) ≤ (p₁ : ℝ)) :
    (1 - (p₀ : ℝ)) * (1 - (unitSubComplement p₀ p₁ : ℝ)) = 1 - (p₁ : ℝ) := by
  rw [unitSubComplement]
  by_cases h1 : (p₀ : ℝ) = 1
  · have hp1 : (p₁ : ℝ) = 1 := le_antisymm p₁.2.2 (h1 ▸ hle)
    simp [h1, hp1]
  · simp only [h1, ↓reduceDIte, hle]
    have hne : 1 - (p₀ : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp [hne]; ring

private noncomputable def nonDiagEdgeEquivBool (V : Type*) :
    SimpleGraph V ≃ ({e : Sym2 V // ¬ e.IsDiag} → Bool) where
  toFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  invFun b := SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ he : ¬ e.IsDiag, b ⟨e, he⟩ = true}
  left_inv G := by
    classical
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨⟨_, hb⟩, _⟩ ↦ of_decide_eq_true hb,
      fun h ↦ ⟨⟨Sym2.mk_isDiag_iff.not.mpr (G.ne_of_adj h), decide_eq_true h⟩, G.ne_of_adj h⟩⟩
  right_inv b := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    by_cases hb : b ⟨s(u, v), he⟩ = true
    · simp [hb, Sym2.mk_isDiag_iff.not.mp he]
    · simp [hb]

private lemma nonDiagEdgeEquivBool_sup {V : Type*} (G₁ G₂ : SimpleGraph V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    nonDiagEdgeEquivBool V (G₁ ⊔ G₂) e =
      (nonDiagEdgeEquivBool V G₁ e || nonDiagEdgeEquivBool V G₂ e) := by
  classical
  simp only [nonDiagEdgeEquivBool, Equiv.coe_fn_mk, SimpleGraph.edgeSet_sup, Set.mem_union]
  by_cases h1 : e.1 ∈ G₁.edgeSet <;> by_cases h2 : e.1 ∈ G₂.edgeSet <;> simp [h1, h2]

private lemma inhomogeneousWeight_eq_prod_nonDiag {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    SimpleGraph.inhomogeneousWeight p G =
      ∏ e : {e : Sym2 V // ¬ e.IsDiag},
        if nonDiagEdgeEquivBool V G e then (p e.1 : ℝ) else 1 - (p e.1 : ℝ) := by
  classical
  rw [SimpleGraph.inhomogeneousWeight_def]
  refine Finset.prod_bij (fun e he ↦ ⟨e, SimpleGraph.mem_nonDiagSym2Finset_iff.mp he⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e _ ↦ ⟨e.1, SimpleGraph.mem_nonDiagSym2Finset_iff.mpr e.2, rfl⟩) fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet <;> simp [nonDiagEdgeEquivBool, he]

private lemma map_sup_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    {p₀ p₁ : Sym2 V → unitInterval} (hle : ∀ e, ¬ e.IsDiag → (p₀ e : ℝ) ≤ (p₁ e : ℝ)) :
    ((SimpleGraph.inhomogeneousRandomMeasure V p₀).prod
        (SimpleGraph.inhomogeneousRandomMeasure V (fun e ↦ unitSubComplement (p₀ e) (p₁ e)))).map
        (fun GH : SimpleGraph V × SimpleGraph V ↦ GH.1 ⊔ GH.2) =
      SimpleGraph.inhomogeneousRandomMeasure V p₁ := by
  classical
  let q : Sym2 V → unitInterval := fun e ↦ unitSubComplement (p₀ e) (p₁ e)
  let μ₀ := SimpleGraph.inhomogeneousRandomMeasure V p₀
  let μq := SimpleGraph.inhomogeneousRandomMeasure V q
  have hm_sup : Measurable (fun GH : SimpleGraph V × SimpleGraph V ↦ GH.1 ⊔ GH.2) :=
    Measurable.of_discrete
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [Measure.map_apply hm_sup (measurableSet_singleton G),
    ← ENNReal.ofReal_toReal (measure_ne_top (μ₀.prod μq) _),
    SimpleGraph.inhomogeneousRandomMeasure_singleton]
  congr 1
  change (μ₀.prod μq).real {GH : SimpleGraph V × SimpleGraph V | GH.1 ⊔ GH.2 = G} =
    SimpleGraph.inhomogeneousWeight p₁ G
  rw [measureReal_def, Measure.prod_apply (Set.toFinite _).measurableSet, lintegral_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  have hinner : ∀ G₁ : SimpleGraph V,
      (μq (Prod.mk G₁ ⁻¹' {GH | GH.1 ⊔ GH.2 = G}) * μ₀ {G₁}).toReal =
        ∑ G₂ : SimpleGraph V, if G₁ ⊔ G₂ = G then
          SimpleGraph.inhomogeneousWeight p₀ G₁ * SimpleGraph.inhomogeneousWeight q G₂ else 0 := by
    intro G₁
    rw [mul_comm, ENNReal.toReal_mul, ← measureReal_def,
      SimpleGraph.inhomogeneousRandomMeasure_real_singleton,
      show Prod.mk G₁ ⁻¹' {GH : SimpleGraph V × SimpleGraph V | GH.1 ⊔ GH.2 = G} =
          ((Finset.univ.filter (fun G₂ ↦ G₁ ⊔ G₂ = G) : Finset (SimpleGraph V)) :
            Set (SimpleGraph V)) by ext G₂; simp,
      SimpleGraph.inhomogeneousRandomMeasure_apply_finset,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun G₂ _ ↦ ?_
    split_ifs with hG
    · rw [ENNReal.toReal_ofReal (SimpleGraph.inhomogeneousWeight_nonneg q G₂)]
    · rw [mul_zero]
  simp_rw [hinner]
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let φ : SimpleGraph V × SimpleGraph V ≃ (ι → Bool × Bool) :=
    (Equiv.prodCongr (nonDiagEdgeEquivBool V) (nonDiagEdgeEquivBool V)).trans
      { toFun := fun p e ↦ (p.1 e, p.2 e), invFun := fun b ↦ (fun e ↦ (b e).1, fun e ↦ (b e).2),
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  let gB : ι → Bool := nonDiagEdgeEquivBool V G
  let term : ι → Bool × Bool → ℝ := fun e x ↦
    if (x.1 || x.2) = gB e then
      (if x.1 then (p₀ e.1 : ℝ) else 1 - (p₀ e.1 : ℝ)) *
        (if x.2 then (q e.1 : ℝ) else 1 - (q e.1 : ℝ))
    else 0
  have hrew : (∑ G₁ : SimpleGraph V, ∑ G₂ : SimpleGraph V,
      if G₁ ⊔ G₂ = G then
        SimpleGraph.inhomogeneousWeight p₀ G₁ * SimpleGraph.inhomogeneousWeight q G₂ else 0) =
      ∑ b : ι → Bool × Bool, ∏ e : ι, term e (b e) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv φ _ (fun b ↦ ∏ e : ι, term e (b e)) fun ⟨G₁, G₂⟩ ↦ ?_
    have heq : G₁ ⊔ G₂ = G ↔ ∀ e : ι,
        (nonDiagEdgeEquivBool V G₁ e || nonDiagEdgeEquivBool V G₂ e) = gB e := by
      rw [← (nonDiagEdgeEquivBool V).injective.eq_iff, funext_iff]
      simp only [nonDiagEdgeEquivBool_sup, gB]
      exact Iff.rfl
    by_cases hG : G₁ ⊔ G₂ = G
    · simp only [hG, ↓reduceIte, inhomogeneousWeight_eq_prod_nonDiag, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ ↦ by simp [term, φ, heq.mp hG e]
    · obtain ⟨e₀, he₀⟩ : ∃ e : ι,
          (nonDiagEdgeEquivBool V G₁ e || nonDiagEdgeEquivBool V G₂ e) ≠ gB e := by
        by_contra hnone; push Not at hnone; exact hG (heq.mpr hnone)
      simp only [hG, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [term, φ, he₀])).symm
  rw [hrew, ← Fintype.prod_sum term, inhomogeneousWeight_eq_prod_nonDiag]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hq : (1 - (p₀ e.1 : ℝ)) * (1 - (q e.1 : ℝ)) = 1 - (p₁ e.1 : ℝ) :=
    one_sub_mul_unitSubComplement (hle e.1 e.2)
  change (∑ x : Bool × Bool, term e x) = _
  rw [Fintype.sum_prod_type]
  cases hge : nonDiagEdgeEquivBool V G e <;> simp [term, gB, hge] <;> linarith

/-- Stochastic domination for `SimpleGraph.inhomogeneousRandomMeasure`: if `p₀ e ≤ p₁ e` on all
non-diagonal pairs and `A` is an increasing graph event (`IsUpperSet A`), then
`(inhomogeneousRandomMeasure V p₀).real A ≤ (inhomogeneousRandomMeasure V p₁).real A`. -/
theorem inhomogeneousRandomMeasure_real_mono_of_le_of_isUpperSet {V : Type*} [Fintype V]
    {p₀ p₁ : Sym2 V → unitInterval} (hle : ∀ e, ¬ e.IsDiag → (p₀ e : ℝ) ≤ (p₁ e : ℝ))
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    (SimpleGraph.inhomogeneousRandomMeasure V p₀).real A ≤
      (SimpleGraph.inhomogeneousRandomMeasure V p₁).real A := by
  let q : Sym2 V → unitInterval := fun e ↦ unitSubComplement (p₀ e) (p₁ e)
  let μ := (SimpleGraph.inhomogeneousRandomMeasure V p₀).prod
    (SimpleGraph.inhomogeneousRandomMeasure V q)
  have hm_sup : Measurable (fun GH : SimpleGraph V × SimpleGraph V ↦ GH.1 ⊔ GH.2) :=
    Measurable.of_discrete
  rw [← map_sup_inhomogeneousRandomMeasure hle,
    map_measureReal_apply hm_sup (Set.toFinite A).measurableSet]
  have hfst : (SimpleGraph.inhomogeneousRandomMeasure V p₀).real A = μ.real (A ×ˢ Set.univ) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  rw [hfst]
  refine measureReal_mono (fun GH hGH ↦ ?_) (measure_ne_top _ _)
  exact hA (le_sup_left : GH.1 ≤ GH.1 ⊔ GH.2) hGH.1

/-- Stochastic domination of `SimpleGraph.inhomogeneousRandomMeasure V p` over `G(V, q)` for any
increasing graph event `IsUpperSet A` whenever `q ≤ p e` on all non-diagonal pairs. -/
theorem binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet {V : Type*} [Fintype V]
    {q : unitInterval} {p : Sym2 V → unitInterval}
    (hle : ∀ e, ¬ e.IsDiag → (q : ℝ) ≤ (p e : ℝ))
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    (SimpleGraph.binomialRandom V q).real A ≤
      (SimpleGraph.inhomogeneousRandomMeasure V p).real A := by
  rw [← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]
  exact inhomogeneousRandomMeasure_real_mono_of_le_of_isUpperSet hle hA

private lemma tendsto_connected_binomial_helper {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    let q : ℕ → unitInterval := fun n ↦
      ⟨max 0 (min (ε n) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    Tendsto (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (q n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (nhds 1) := by
  intro q
  refine SimpleGraph.tendsto_binomialRandom_real_connected_one ?_
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2n : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    rw [le_div_iff₀ hn_pos, Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have h4log : ∀ᶠ n : ℕ in atTop, 4 * Real.log (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    filter_upwards [hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      eventually_ge_atTop (2 : ℕ)] with n hlt hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2n : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have h4 : 4 * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
      have := (div_lt_iff₀ hn_pos).mp hlt; linarith
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  filter_upwards [hε_pos, h4log, hhalf,
    (hε_lim.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 4,
    eventually_ge_atTop (2 : ℕ)] with n hεn h4 hr h8 hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [show (q n : ℝ) = min (ε n) 1 from max_eq_right (le_min hεn.le zero_le_one)]
  rcases le_or_gt (ε n) 1 with hle | hlt
  · rw [min_eq_left hle]
    have hmul_sub : 4 ≤ ε n * ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by
      rw [show ε n * ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ) =
          (ε n * (n : ℝ) / Real.log (n : ℝ)) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) by
        field_simp [hn_pos.ne', hlog_pos.ne']]
      exact le_trans (by linarith) (mul_le_mul_of_nonneg_left hr (by positivity))
    exact (le_div_iff₀ hlog_pos).mp (by simpa [mul_comm (ε n)] using hmul_sub)
  · rw [min_eq_right hlt.le, mul_one]; exact h4

/-- If $\varepsilon_n > 0$ eventually and $\varepsilon_n n / \ln n \to \infty$, then
$\mathbb{G}_n(\alpha, \varepsilon_n)$ is connected with high probability. -/
theorem tendsto_connected_of_mul_div_log_atTop {α : ℝ} {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected})
      atTop (nhds 1) := by
  let q : ℕ → unitInterval := fun n ↦
    ⟨max 0 (min (ε n) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_connected_binomial_helper hε_pos hε_lim) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hε_pos] with n hεn
  have hm_conn : MeasurableSet {ω : SampleSpace n | ω.2.Connected} :=
    (Set.toFinite {G : SimpleGraph (Fin n) | G.Connected}).measurableSet.preimage measurable_snd
  rw [measureReal_modelLaw_eq_integral n α (ε n) hm_conn]
  have hae : ∀ᵐ w ∂weightLaw n α,
      (SimpleGraph.binomialRandom (Fin n) (q n)).real {G : SimpleGraph (Fin n) | G.Connected} ≤
        (graphKernel n (ε n) w).real {G : SimpleGraph (Fin n) | G.Connected} := by
    filter_upwards [ae_forall_one_le_weightLaw n α] with w hw
    rw [graphKernel_apply]
    refine binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet ?_
      (fun _ _ hle hG ↦ SimpleGraph.Connected.mono hle hG)
    intro e _; induction e using Sym2.ind with | _ i j =>
    rw [sym2EdgeProb_mk, coe_edgeProbUnit_of_nonneg hεn.le
      (zero_le_one.trans (hw i)) (zero_le_one.trans (hw j))]
    change max 0 (min (ε n) 1) ≤ min (ε n * w i * w j) 1
    rw [max_eq_right (le_min hεn.le zero_le_one)]
    exact min_le_min_right 1 (by nlinarith [one_le_mul_of_one_le_of_one_le (hw i) (hw j)])
  have hint : Integrable (fun w ↦
      (graphKernel n (ε n) w).real {G : SimpleGraph (Fin n) | G.Connected}) (weightLaw n α) :=
    integrable_of_unit _ (Kernel.measurable_kernel_prodMk_left hm_conn).ennreal_toReal
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  calc (SimpleGraph.binomialRandom (Fin n) (q n)).real {G : SimpleGraph (Fin n) | G.Connected}
      = ∫ _, (SimpleGraph.binomialRandom (Fin n) (q n)).real
          {G : SimpleGraph (Fin n) | G.Connected} ∂weightLaw n α := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ w, (graphKernel n (ε n) w).real {G : SimpleGraph (Fin n) | G.Connected}
          ∂weightLaw n α := integral_mono_ae (integrable_const _) hint hae

/-- Marginal `graphLaw` form of supercritical connectivity under
$\varepsilon_n n / \ln n \to \infty$. -/
theorem tendsto_graphLaw_connected_of_mul_div_log_atTop {α : ℝ} {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (nhds 1) := by
  have heq : ∀ n : ℕ, (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | G.Connected} =
      (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected} := fun n ↦ by
    rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl
  simp_rw [heq]; exact tendsto_connected_of_mul_div_log_atTop (α := α) hε_pos hε_lim

private lemma ediam_le_two_of_isUniversal {n : ℕ} {G : SimpleGraph (Fin n)} {i : Fin n}
    (hi : G.IsUniversal i) : G.ediam ≤ 2 := by
  refine iSup₂_le fun u v ↦ ?_
  by_cases huv : u = v; · subst huv; simp
  by_cases hui : u = i; · subst hui; exact SimpleGraph.edist_eq_one_iff_adj.mpr (hi huv) ▸ by decide
  by_cases hvi : v = i
  · subst hvi; exact SimpleGraph.edist_eq_one_iff_adj.mpr (hi (Ne.symm hui)).symm ▸ by decide
  exact G.edist_triangle.trans ((add_le_add
    (SimpleGraph.edist_eq_one_iff_adj.mpr (hi (Ne.symm hui)).symm).le
    (SimpleGraph.edist_eq_one_iff_adj.mpr (hi (Ne.symm hvi))).le).trans (by norm_num))

/-- For every fixed $n \ge 1$, $\alpha \in \mathbb{R}$, and $\varepsilon > 0$,
$\mathbb{P}(\mathcal{H}_\varepsilon \neq \emptyset) \le
\mathbb{P}(\mathrm{ediam}(\mathbb{G}_n(\alpha, \varepsilon)) \le 2) \le
\mathbb{P}(\mathbb{G}_n(\alpha, \varepsilon) \text{ is connected})$. -/
theorem coreHubs_nonempty_le_ediam_le_connected {n : ℕ} (hn : 1 ≤ n) {α ε : ℝ} (hε : 0 < ε) :
    (modelLaw n α ε).real {ω : SampleSpace n | (coreHubs n ε ω).Nonempty} ≤
        (modelLaw n α ε).real {ω : SampleSpace n | ω.2.ediam ≤ 2} ∧
      (modelLaw n α ε).real {ω : SampleSpace n | ω.2.ediam ≤ 2} ≤
        (modelLaw n α ε).real {ω : SampleSpace n | ω.2.Connected} := by
  refine ⟨?_, measureReal_mono (fun ω hω ↦
    ((ediam_le_two_iff_connected_and_diam_le_two hn ω.2).mp hω).1) (measure_ne_top _ _)⟩
  have hm_hub : MeasurableSet {ω : SampleSpace n | (coreHubs n ε ω).Nonempty} := by
    rw [show {ω : SampleSpace n | (coreHubs n ε ω).Nonempty} =
        ⋃ i : Fin n, {ω : SampleSpace n | ε⁻¹ ≤ ω.1 i} by ext ω; simp [Finset.Nonempty]]
    exact MeasurableSet.iUnion fun i ↦
      measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)
  have hm_ediam : MeasurableSet {ω : SampleSpace n | ω.2.ediam ≤ 2} :=
    (Set.toFinite {G : SimpleGraph (Fin n) | G.ediam ≤ 2}).measurableSet.preimage measurable_snd
  rw [measureReal_modelLaw_eq_integral n α ε hm_hub,
    measureReal_modelLaw_eq_integral n α ε hm_ediam]
  have hae : ∀ᵐ w ∂weightLaw n α,
      (graphKernel n ε w).real (Prod.mk w ⁻¹' {ω | (coreHubs n ε ω).Nonempty}) ≤
        (graphKernel n ε w).real (Prod.mk w ⁻¹' {ω | ω.2.ediam ≤ 2}) := by
    filter_upwards [ae_forall_one_le_weightLaw n α] with w hw
    by_cases hhub : ∃ i : Fin n, ε⁻¹ ≤ w i
    · obtain ⟨i, hi⟩ := hhub
      have haeG : ∀ᵐ G ∂graphKernel n ε w, G.ediam ≤ 2 := by
        rw [graphKernel_apply, SimpleGraph.ae_iff_inhomogeneousRandomMeasure]
        intro G hG
        refine ediam_le_two_of_isUniversal (i := i) fun j hji ↦ ?_
        have hprob : (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w s(i, j) : ℝ) = 1 := by
          rw [sym2EdgeProb_mk, coe_edgeProbUnit_of_nonneg hε.le
            (zero_le_one.trans (hw i)) (zero_le_one.trans (hw j))]
          have h1w : 1 ≤ ε * w i := by
            have := mul_le_mul_of_nonneg_left hi hε.le; rwa [mul_inv_cancel₀ hε.ne'] at this
          exact min_eq_right (by nlinarith [hw j])
        by_contra hnot
        have hlt := (SimpleGraph.inhomogeneousWeight_pos_iff.mp hG).2 s(i, j)
          (Sym2.mk_isDiag_iff.not.mpr hji) hnot
        linarith
      have h2 : (graphKernel n ε w).real (Prod.mk w ⁻¹' {ω | ω.2.ediam ≤ 2}) = 1 := by
        change (graphKernel n ε w).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2} = 1
        rw [measureReal_def, (mem_ae_iff_prob_eq_one (Set.toFinite _).measurableSet).mp haeG,
          ENNReal.toReal_one]
      exact measureReal_le_one.trans_eq h2.symm
    · rw [show Prod.mk w ⁻¹' {ω : SampleSpace n | (coreHubs n ε ω).Nonempty} = ∅ by
          ext G; simp [Finset.Nonempty, hhub], measureReal_empty]
      exact measureReal_nonneg
  exact integral_mono_ae
    (integrable_of_unit _ (Kernel.measurable_kernel_prodMk_left hm_hub).ennreal_toReal
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩))
    (integrable_of_unit _ (Kernel.measurable_kernel_prodMk_left hm_ediam).ennreal_toReal
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)) hae

/-- Guarded diameter form of the hub-connectivity bound for $n \ge 1$ and $\varepsilon > 0$,
replacing `ediam ≤ 2` by `ω.2.Connected ∧ ω.2.diam ≤ 2`. -/
theorem coreHubs_nonempty_le_diam_le_two_le_connected {n : ℕ} (hn : 1 ≤ n) {α ε : ℝ}
    (hε : 0 < ε) :
    (modelLaw n α ε).real {ω : SampleSpace n | (coreHubs n ε ω).Nonempty} ≤
        (modelLaw n α ε).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2} ∧
      (modelLaw n α ε).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2} ≤
        (modelLaw n α ε).real {ω : SampleSpace n | ω.2.Connected} := by
  have heq : {ω : SampleSpace n | ω.2.ediam ≤ 2} =
      {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2} := by
    ext ω; exact ediam_le_two_iff_connected_and_diam_le_two hn ω.2
  rw [← heq]; exact coreHubs_nonempty_le_ediam_le_connected hn (α := α) hε

/-- For $\alpha > 0$, if $\varepsilon_n > 0$ eventually and $\varepsilon_n^\alpha n \to \infty$,
then the hub set $\mathcal{H}_{\varepsilon_n}$ is nonempty with high probability. -/
theorem tendsto_coreHubs_nonempty_of_rpow_mul_atTop {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | (coreHubs n (ε n) ω).Nonempty})
      atTop (nhds 1) := by
  have hzero : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real {ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hε_lim))
    filter_upwards [hε_pos, eventually_ge_atTop (1 : ℕ)] with n hεn hn1
    rcases le_or_gt (ε n) 1 with hle | hgt
    · rw [modelLaw_real_card_coreHubs_eq_zero hα hεn hle]
      calc (1 - (ε n) ^ α) ^ n
          ≤ Real.exp (-((ε n) ^ α)) ^ n := pow_le_pow_left₀
            (sub_nonneg.mpr (Real.rpow_le_one hεn.le hle hα.le))
            (by linarith [Real.add_one_le_exp (-((ε n) ^ α))]) n
        _ = Real.exp (-((ε n) ^ α * (n : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    · rw [modelLaw_real_card_coreHubs_eq_zero_of_one_lt hn1 hgt]; exact (Real.exp_pos _).le
  have hcompl : ∀ n : ℕ,
      (modelLaw n α (ε n)).real {ω : SampleSpace n | (coreHubs n (ε n) ω).Nonempty} =
        1 - (modelLaw n α (ε n)).real {ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0} := by
    intro n
    have hm : MeasurableSet {ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0} :=
      (measurable_card_coreHubs n (ε n)) (measurableSet_singleton 0)
    have hset : {ω : SampleSpace n | (coreHubs n (ε n) ω).Nonempty} =
        ({ω : SampleSpace n | (coreHubs n (ε n) ω).card = 0})ᶜ := by
      ext ω; simp [Finset.nonempty_iff_ne_empty, Finset.card_eq_zero]
    rw [hset, measureReal_compl hm, probReal_univ]
  simp_rw [hcompl]; simpa using tendsto_const_nhds.sub hzero

/-- For $\alpha > 0$, if $\varepsilon_n > 0$ eventually and $\varepsilon_n^\alpha n \to \infty$,
then $\mathbb{P}(\mathrm{ediam}(\mathbb{G}_n(\alpha, \varepsilon_n)) \le 2) \to 1$. -/
theorem tendsto_ediam_le_two_of_rpow_mul_atTop {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.ediam ≤ 2})
      atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_coreHubs_nonempty_of_rpow_mul_atTop hα hε_pos hε_lim) tendsto_const_nhds
    (by filter_upwards [hε_pos, eventually_ge_atTop (1 : ℕ)] with n hεn hn1
        exact (coreHubs_nonempty_le_ediam_le_connected hn1 (α := α) hεn).1)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Guarded diameter form of the hub diameter-two convergence: for $\alpha > 0$, if
$\varepsilon_n > 0$ eventually and $\varepsilon_n^\alpha n \to \infty$, then
$\mathbb{P}(\mathbb{G}_n(\alpha, \varepsilon_n) \text{ is connected and }
\mathrm{diam}(\mathbb{G}_n(\alpha, \varepsilon_n)) \le 2) \to 1$. -/
theorem tendsto_diam_le_two_of_rpow_mul_atTop {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2})
      atTop (nhds 1) := by
  refine (tendsto_ediam_le_two_of_rpow_mul_atTop hα hε_pos hε_lim).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  congr 1; ext ω; exact ediam_le_two_iff_connected_and_diam_le_two hn1 ω.2

/-- For $\alpha > 0$, if $\varepsilon_n > 0$ eventually and $\varepsilon_n^\alpha n \to \infty$,
then $\mathbb{G}_n(\alpha, \varepsilon_n)$ is connected with high probability. -/
theorem tendsto_connected_of_rpow_mul_atTop {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected})
      atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ediam_le_two_of_rpow_mul_atTop hα hε_pos hε_lim) tendsto_const_nhds
    (by filter_upwards [hε_pos, eventually_ge_atTop (1 : ℕ)] with n hεn hn1
        exact (coreHubs_nonempty_le_ediam_le_connected hn1 (α := α) hεn).2)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-! ### 2. Subcritical dust regime -/

/-- A sample `ω : SampleSpace n` satisfies `1 ≤ isolatedCount n ω` if and only if the graph `ω.2`
has at least one isolated vertex (`∃ i : Fin n, ∀ j : Fin n, ¬ ω.2.Adj i j`). -/
theorem one_le_isolatedCount_iff {n : ℕ} (ω : SampleSpace n) :
    1 ≤ isolatedCount n ω ↔ ∃ i : Fin n, ∀ j : Fin n, ¬ ω.2.Adj i j := by
  rw [isolatedCount_def, Finset.one_le_card]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  · have h0 : (ω.2.neighborSet i).ncard = 0 := by
      rw [← degreeRV_def]; exact (Finset.mem_filter.mp hi).2
    have hemp : ω.2.neighborSet i = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
    intro j hj; exact Set.notMem_empty j (hemp ▸ hj)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [degreeRV_def, Set.ncard_eq_zero (Set.toFinite _)]
    exact Set.eq_empty_iff_forall_notMem.mpr fun j ↦ hi j

private lemma not_connected_of_one_le_isolatedCount {n : ℕ} (hn : 2 ≤ n) {ω : SampleSpace n}
    (h : 1 ≤ isolatedCount n ω) : ¬ ω.2.Connected := by
  obtain ⟨i, hi⟩ := (one_le_isolatedCount_iff ω).mp h
  obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; simp [hi0] at this⟩
    · exact ⟨⟨0, by omega⟩, fun heq ↦ hi0 (congrArg Fin.val heq)⟩
  intro hconn
  obtain ⟨p⟩ := hconn i j
  cases p with
  | nil => exact hij rfl
  | @cons _ b _ hab _ => exact hi b hab

private lemma tendsto_not_connected_of_isolatedCount_pos {α : ℝ} {ε : ℕ → ℝ}
    (hiso : Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω}) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ¬ ω.2.Connected})
      atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hiso tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
        exact measureReal_mono (fun _ hω ↦ not_connected_of_one_le_isolatedCount hn2 hω)
          (measure_ne_top _ _))
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

private lemma tendsto_inv_log_natCast_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_paretoLaw_Iic_mul_log {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦
        (paretoLaw α).real (Iic (1 + (Real.log (n : ℝ))⁻¹)) * Real.log (n : ℝ))
      atTop (nhds α) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - (1 + x) ^ (-α)) α 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)) (p := -α)).const_sub 1
  have hnhds : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_log_natCast_zero, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact inv_ne_zero (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  refine (hd.tendsto_slope_zero.comp hnhds).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hh1 : 1 ≤ 1 + (Real.log (n : ℝ))⁻¹ := by linarith [inv_nonneg.mpr hlog_pos.le]
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, paretoLaw_real_Ioi hα hh1]
  simp only [Function.comp_def, add_zero, smul_eq_mul, inv_inv, Real.one_rpow]
  ring

private lemma tendsto_isolatedSmallCount_expectation_atTop {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (nhds 0))
    (heh_sub : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (∫ y, (edgeProbUnit (ε n) (1 + (Real.log (n : ℝ))⁻¹) y : ℝ) ∂paretoLaw α) /
          Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (isolatedSmallCount n (1 + (Real.log (n : ℝ))⁻¹) ω : ℝ)
          ∂generalModelLaw n α (edgeProbUnit (ε n)) (edgeProbUnit_symm (ε n))
            (measurable_uncurry_edgeProbUnit (ε n)))
      atTop atTop := by
  let h : ℕ → ℝ := fun n ↦ 1 + (Real.log (n : ℝ))⁻¹
  let eh : ℕ → ℝ := fun n ↦ ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α
  have heh_lim : Tendsto eh atTop (nhds 0) := tendsto_eh_edgeProbUnit_zero (α := α) hε_lim
  have h1eh_lim : Tendsto (fun n ↦ 1 - eh n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub heh_lim
  let q : ℕ → ℝ := fun n ↦ ((n : ℝ) * eh n / Real.log (n : ℝ)) / (1 - eh n)
  have hq_lim : Tendsto q atTop (nhds 0) :=
    zero_div (1 : ℝ) ▸ heh_sub.div h1eh_lim one_ne_zero
  have hL : Tendsto (fun n : ℕ ↦ (α / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hL
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    h1eh_lim.eventually (lt_mem_nhds zero_lt_one),
    hq_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_paretoLaw_Iic_mul_log hα).eventually (lt_mem_nhds (half_lt_self hα))]
    with n hn2 h1eh hq_lt hp_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have heh_nn : 0 ≤ eh n := integral_nonneg fun y ↦ (edgeProbUnit (ε n) (h n) y).2.1
  have h1eh_le1 : 1 - eh n ≤ 1 := by linarith
  have hpow_sub : (1 - eh n) ^ n ≤ (1 - eh n) ^ (n - 1) :=
    pow_le_pow_of_le_one h1eh.le h1eh_le1 (Nat.sub_le n 1)
  have hexp_le : Real.exp (-((n : ℝ) * (eh n / (1 - eh n)))) ≤ (1 - eh n) ^ n := by
    have hinv : (1 - eh n)⁻¹ ≤ Real.exp (eh n / (1 - eh n)) := by
      rw [show (1 - eh n)⁻¹ = eh n / (1 - eh n) + 1 by field_simp [h1eh.ne']; ring]
      exact Real.add_one_le_exp _
    have hpow_inv : ((1 - eh n) ^ n)⁻¹ ≤ Real.exp ((n : ℝ) * (eh n / (1 - eh n))) := by
      calc ((1 - eh n) ^ n)⁻¹ = ((1 - eh n)⁻¹) ^ n := by rw [inv_pow]
        _ ≤ (Real.exp (eh n / (1 - eh n))) ^ n := pow_le_pow_left₀ (by positivity) hinv n
        _ = Real.exp ((n : ℝ) * (eh n / (1 - eh n))) := by rw [← Real.exp_nat_mul]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (pow_pos h1eh n)).mpr hpow_inv
  have hq_le : (n : ℝ) * (eh n / (1 - eh n)) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have hrew : (n : ℝ) * (eh n / (1 - eh n)) = q n * Real.log (n : ℝ) := by
      dsimp only [q]; field_simp [hlog_pos.ne', h1eh.ne']
    rw [hrew]; nlinarith
  have hrpow_half : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 - eh n) ^ (n - 1) := by
    calc (n : ℝ) ^ (-(1 / 2 : ℝ))
        = Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ ≤ Real.exp (-((n : ℝ) * (eh n / (1 - eh n)))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1 - eh n) ^ n := hexp_le
      _ ≤ (1 - eh n) ^ (n - 1) := hpow_sub
  have hlog_le_rpow : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hp_ge : (α / 8) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (paretoLaw α).real (Iic (h n)) := by
    have hp1 : (α / 2) / Real.log (n : ℝ) ≤ (paretoLaw α).real (Iic (h n)) :=
      (div_le_iff₀ hlog_pos).mpr hp_gt.le
    have hp2 : (α / 2) / (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (α / 2) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le_rpow
    refine le_of_eq_of_le ?_ (hp2.trans hp1)
    rw [Real.rpow_neg hn_pos.le]
    field_simp [(Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)).ne']; ring
  have hbase := integral_isolatedSmallCount_ge (n := n) (α := α) (h := h n)
    (edgeProbUnit (ε n)) (edgeProbUnit_symm (ε n)) (edgeProbUnit_monotoneOn (ε n))
    (measurable_uncurry_edgeProbUnit (ε n))
  refine le_trans ?_ hbase
  calc (α / 8) * (n : ℝ) ^ (1 / 4 : ℝ)
      = (n : ℝ) * ((α / 8) * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hr : (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
              (n : ℝ) ^ (1 / 4 : ℝ) := by
            calc (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
                    rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 4 : ℝ) + -(1 / 2 : ℝ)) := by
                    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              _ = (n : ℝ) ^ (1 / 4 : ℝ) := by congr 1; norm_num
          rw [← hr]; ring
    _ ≤ (n : ℝ) * (paretoLaw α).real (Iic (h n)) * (1 - eh n) ^ (n - 1) := by
          have hmul1 : (n : ℝ) * ((α / 8) * (n : ℝ) ^ (-(1 / 4 : ℝ))) ≤
              (n : ℝ) * (paretoLaw α).real (Iic (h n)) :=
            mul_le_mul_of_nonneg_left hp_ge hn_pos.le
          exact mul_le_mul hmul1 hrpow_half (by positivity) (by positivity)

private lemma tendsto_isolatedCount_pos_of_dustPhi_and_eh {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (nhds 0))
    (heh_sub : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (∫ y, (edgeProbUnit (ε n) (1 + (Real.log (n : ℝ))⁻¹) y : ℝ) ∂paretoLaw α) /
          Real.log (n : ℝ)) atTop (nhds 0))
    (hphi_lim : Tendsto (dustPhi α (fun n ↦ edgeProbUnit (ε n))
        (fun n ↦ 1 + (Real.log (n : ℝ))⁻¹)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
      atTop (nhds 1) := by
  let g : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ))⁻¹
  have hsmall := tendsto_isolatedSmallCount_pos_of_dustPhi hα
    (fun n ↦ edgeProbUnit (ε n)) (fun n ↦ edgeProbUnit_symm (ε n))
    (fun n ↦ edgeProbUnit_monotoneOn (ε n)) (fun n ↦ measurable_uncurry_edgeProbUnit (ε n))
    (fun x _ y _ ↦ by
      have h0 : Tendsto (fun n ↦ ε n * x * y) atTop (nhds 0) := by
        simpa using (hε_lim.mul_const x).mul_const y
      have hc : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min t 1)) :=
        continuous_const.max (continuous_id.min continuous_const)
      simp_rw [coe_edgeProbUnit]
      simpa [Function.comp_def] using (hc.tendsto 0).comp h0)
    (g := g)
    (by filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
        exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
    tendsto_inv_log_natCast_zero
    (tendsto_isolatedSmallCount_expectation_atTop hα hε_lim heh_sub)
    hphi_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsmall tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards with n
  rw [← modelLaw_eq_generalModelLaw n α (ε n)]
  exact measureReal_mono
    (fun ω hω ↦ hω.trans (isolatedSmallCount_le_isolatedCount n (1 + g n) ω))
    (measure_ne_top _ _)

private lemma tendsto_mul_log_zero_of_pos {u : ℕ → ℝ} (hu_pos : ∀ᶠ n in atTop, 0 < u n)
    (hu_lim : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ u n * Real.log (u n)) atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun n : ℕ ↦ 2 * (u n) ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hu_lim)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [hu_pos, hu_lim.eventually (gt_mem_nhds zero_lt_one)] with n hun hu1
  have hlog_neg : Real.log (u n) < 0 := Real.log_neg hun hu1
  have h1 : (-1 / 2 : ℝ) * Real.log (u n) ≤ (u n) ^ (-(1 / 2 : ℝ)) - 1 := by
    rw [show (-1 / 2 : ℝ) * Real.log (u n) = Real.log ((u n) ^ (-(1 / 2 : ℝ))) by
      rw [Real.log_rpow hun]; ring]
    exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hun _)
  have h2 : -Real.log (u n) ≤ 2 * (u n) ^ (-(1 / 2 : ℝ)) := by linarith
  have h3 : u n * (-Real.log (u n)) ≤ 2 * (u n) ^ (1 / 2 : ℝ) := by
    calc u n * (-Real.log (u n))
        ≤ u n * (2 * (u n) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h2 hun.le
      _ = 2 * ((u n) ^ (1 : ℝ) * (u n) ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2 * (u n) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hun]; norm_num
  rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hun, abs_of_neg hlog_neg]
  exact h3

private lemma tendsto_neg_mul_log_mul_div_log_zero {v : ℕ → ℝ}
    (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_mul : Tendsto (fun n : ℕ ↦ v n * (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ -(v n) * Real.log (v n) * (n : ℝ) / Real.log (n : ℝ))
      atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n ↦ v n * (n : ℝ)
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := by
    filter_upwards [hv_pos, eventually_ge_atTop (1 : ℕ)] with n hvn hn1
    exact mul_pos hvn (Nat.cast_pos.mpr (by omega))
  have hulog := tendsto_mul_log_zero_of_pos hu_pos hv_mul
  have hrhs : Tendsto (fun n : ℕ ↦ -(u n * Real.log (u n)) * (Real.log (n : ℝ))⁻¹ + u n)
      atTop (nhds 0) := by
    simpa using (hulog.neg.mul tendsto_inv_log_natCast_zero).add hv_mul
  refine hrhs.congr' ?_
  filter_upwards [hv_pos, eventually_ge_atTop (2 : ℕ)] with n hvn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hv_eq : v n = u n / (n : ℝ) := by dsimp only [u]; field_simp [hn_pos.ne']
  have hlog_v : Real.log (v n) = Real.log (u n) - Real.log (n : ℝ) := by
    rw [hv_eq, Real.log_div (mul_pos hvn hn_pos).ne' hn_pos.ne']
  rw [hlog_v]; dsimp only [u]; field_simp [hlog_pos.ne']; ring

/-- For $\alpha \in (0, 1]$, if $\varepsilon_n > 0$ eventually and $\varepsilon_n^\alpha n \to 0$,
then $\mathbb{G}_n(\alpha, \varepsilon_n)$ contains at least one isolated vertex with high
probability ($\mathbb{P}(\mathcal{I} \ge 1) \to 1$). -/
theorem tendsto_isolatedCount_pos_of_rpow_mul_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_sub : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
      atTop (nhds 1) := by
  have hε_rpow_lim : Tendsto (fun n : ℕ ↦ (ε n) ^ α) atTop (nhds 0) := by
    have h0 := hε_sub.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine (by simpa using h0 :
        Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ) * (n : ℝ)⁻¹) atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    field_simp [hn0]
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα0
    have h0 := ((Real.continuous_rpow_const hinv_pos.le).tendsto 0).comp hε_rpow_lim
    refine (by simpa [Function.comp_def, Real.zero_rpow hinv_pos.ne'] using h0 :
        Tendsto (fun n : ℕ ↦ ((ε n) ^ α) ^ α⁻¹) atTop (nhds 0)).congr' ?_
    filter_upwards [hε_pos] with n hεn
    rw [← Real.rpow_mul hεn.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  let h : ℕ → ℝ := fun n ↦ 1 + (Real.log (n : ℝ))⁻¹
  have hh_lim : Tendsto h atTop (nhds 1) := by
    simpa [h] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_log_natCast_zero
  rcases lt_or_eq_of_le hα1 with hlt | rfl
  · have hphi_lim : Tendsto (dustPhi α (fun n ↦ edgeProbUnit (ε n)) h) atTop (nhds 0) := by
      have hrat := tendsto_dustPhi_div_of_lt_one hα0 hlt hε_pos hε_lim
      have hden : Tendsto (fun n : ℕ ↦ (2 / (2 - α)) * ((ε n) ^ α * (n : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := 2 / (2 - α))).mul hε_sub
      refine (by simpa using hrat.mul hden : Tendsto (fun n : ℕ ↦
          (dustPhi α (fun n ↦ edgeProbUnit (ε n)) h n / ((2 / (2 - α)) * (ε n) ^ α * (n : ℝ))) *
            ((2 / (2 - α)) * ((ε n) ^ α * (n : ℝ)))) atTop (nhds 0)).congr' ?_
      filter_upwards [hε_pos, eventually_ge_atTop (1 : ℕ)] with n hεn hn1
      have h2a : 2 - α ≠ 0 := by linarith
      have hA : (ε n) ^ α ≠ 0 := (Real.rpow_pos_of_pos hεn α).ne'
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
      field_simp [h2a, hA, hn0]
    have heh_sub : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) / Real.log (n : ℝ))
        atTop (nhds 0) := by
      let Ch : ℝ := 1 + (Real.log 2)⁻¹
      have hU : Tendsto (fun n : ℕ ↦ (Ch ^ α / (1 - α)) * ((ε n) ^ α * (n : ℝ)) *
          (Real.log (n : ℝ))⁻¹) atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := Ch ^ α / (1 - α))).mul hε_sub).mul
          tendsto_inv_log_natCast_zero
      refine squeeze_zero' ?_ ?_ hU
      · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (integral_nonneg fun y ↦ (edgeProbUnit (ε n) (h n) y).2.1)) hlog_pos.le
      · filter_upwards [hε_pos,
          (hε_lim.mul hh_lim).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) * 1 < 1)),
          eventually_ge_atTop (2 : ℕ)] with n hεn heh1 hn2
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hh1 : 1 ≤ h n := by linarith [inv_nonneg.mpr hlog_pos.le]
        have hh_bd : h n ≤ Ch := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hinv : (Real.log (n : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ :=
            (inv_le_inv₀ hlog_pos hlog2).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
          dsimp only [h, Ch]; linarith
        have heh_eq : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α =
            (1 / (1 - α)) * (ε n * h n) ^ α + (α / (α - 1)) * (ε n * h n) := by
          rw [integral_edgeProbUnit_paretoLaw hα0 hεn hh1,
            ite_eq_right (not_lt.mpr heh1.le), ite_eq_right hlt.ne]
        have heh_le : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α ≤
            (Ch ^ α / (1 - α)) * (ε n) ^ α := by
          rw [heh_eq, Real.mul_rpow hεn.le (zero_le_one.trans hh1)]
          have hneg : (α / (α - 1)) * (ε n * h n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonneg_of_nonpos hα0.le (by linarith)) (mul_nonneg hεn.le (by linarith))
          have hrp : (h n) ^ α ≤ Ch ^ α := Real.rpow_le_rpow (by linarith) hh_bd hα0.le
          have hpos : (1 / (1 - α)) * ((ε n) ^ α * (h n) ^ α) ≤
              (1 / (1 - α)) * ((ε n) ^ α * Ch ^ α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hεn.le α))
              (div_nonneg zero_le_one (by linarith))
          linarith [show (1 / (1 - α)) * ((ε n) ^ α * Ch ^ α) =
            (Ch ^ α / (1 - α)) * (ε n) ^ α by ring]
        calc (n : ℝ) * (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) / Real.log (n : ℝ)
            ≤ (n : ℝ) * ((Ch ^ α / (1 - α)) * (ε n) ^ α) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heh_le (Nat.cast_nonneg _))
                hlog_pos.le
          _ = (Ch ^ α / (1 - α)) * ((ε n) ^ α * (n : ℝ)) * (Real.log (n : ℝ))⁻¹ := by
              rw [div_eq_mul_inv]; ring
    exact tendsto_isolatedCount_pos_of_dustPhi_and_eh hα0 hε_lim heh_sub hphi_lim
  · have hε_mul : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ)) atTop (nhds 0) := by
      refine hε_sub.congr' ?_
      filter_upwards [hε_pos] with n hεn; rw [Real.rpow_one]
    have hphi_lim : Tendsto (dustPhi 1 (fun n ↦ edgeProbUnit (ε n)) h) atTop (nhds 0) := by
      have hrat := tendsto_dustPhi_div_of_eq_one hε_pos hε_lim
      have hlog_term := tendsto_neg_mul_log_mul_div_log_zero hε_pos hε_mul
      let D : ℕ → ℝ := fun n ↦
        2 * ε n * (n : ℝ) - 2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ)
      have hD_lim : Tendsto D atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ 2 * (ε n * (n : ℝ)) +
            2 * (-(ε n) * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ))) atTop (nhds 0) := by
          simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hε_mul).add
            ((tendsto_const_nhds (x := (2 : ℝ))).mul hlog_term)
        exact h1.congr (fun n ↦ by dsimp only [D]; ring)
      refine (by simpa using hrat.mul hD_lim :
          Tendsto (fun n : ℕ ↦ (dustPhi 1 (fun n ↦ edgeProbUnit (ε n)) h n / D n) * D n)
            atTop (nhds 0)).congr' ?_
      filter_upwards [hε_pos, hε_lim.eventually (gt_mem_nhds zero_lt_one),
        eventually_ge_atTop (2 : ℕ)] with n hεn hε1 hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_neg : Real.log (ε n) < 0 := Real.log_neg hεn hε1
      have hD_pos : 0 < D n := by
        have hle0 : 2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_neg.le) hn_pos.le) hlog_pos.le
        have hpos1 : 0 < 2 * ε n * (n : ℝ) := by positivity
        dsimp only [D]; linarith
      exact div_mul_cancel₀ _ hD_pos.ne'
    have heh_sub : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw 1) / Real.log (n : ℝ))
        atTop (nhds 0) := by
      let v : ℕ → ℝ := fun n ↦ ε n * h n
      have hv_pos : ∀ᶠ n in atTop, 0 < v n := by
        filter_upwards [hε_pos, eventually_ge_atTop (2 : ℕ)] with n hεn hn2
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        exact mul_pos hεn (by dsimp only [h]; linarith [inv_pos.mpr hlog_pos])
      have hv_mul : Tendsto (fun n : ℕ ↦ v n * (n : ℝ)) atTop (nhds 0) := by
        refine (by simpa using hε_mul.mul hh_lim :
            Tendsto (fun n : ℕ ↦ (ε n * (n : ℝ)) * h n) atTop (nhds 0)).congr fun n ↦ by
          dsimp only [v]; ring
      have hv_log := tendsto_neg_mul_log_mul_div_log_zero hv_pos hv_mul
      have htot : Tendsto (fun n : ℕ ↦
          -(v n) * Real.log (v n) * (n : ℝ) / Real.log (n : ℝ) +
            (v n * (n : ℝ)) * (Real.log (n : ℝ))⁻¹) atTop (nhds 0) := by
        simpa using hv_log.add (hv_mul.mul tendsto_inv_log_natCast_zero)
      refine htot.congr' ?_
      filter_upwards [hε_pos,
        (hε_lim.mul hh_lim).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) * 1 < 1)),
        eventually_ge_atTop (2 : ℕ)] with n hεn heh1 hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hh1 : 1 ≤ h n := by dsimp only [h]; linarith [inv_nonneg.mpr hlog_pos.le]
      rw [integral_edgeProbUnit_paretoLaw zero_lt_one hεn hh1,
        ite_eq_right (not_lt.mpr heh1.le), ite_eq_left rfl]
      dsimp only [v]; field_simp [hlog_pos.ne']
    exact tendsto_isolatedCount_pos_of_dustPhi_and_eh zero_lt_one hε_lim heh_sub hphi_lim

/-- For $\alpha \in (0, 1]$, if $\varepsilon_n > 0$ eventually and $\varepsilon_n^\alpha n \to 0$,
then $\mathbb{G}_n(\alpha, \varepsilon_n)$ is disconnected with high probability. -/
theorem tendsto_not_connected_of_rpow_mul_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_sub : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ¬ ω.2.Connected})
      atTop (nhds 1) :=
  tendsto_not_connected_of_isolatedCount_pos
    (tendsto_isolatedCount_pos_of_rpow_mul_zero hα0 hα1 hε_pos hε_sub)

/-- For $\alpha > 1$, if $\varepsilon_n > 0$ eventually and $\varepsilon_n n / \ln n \to 0$, then
$\mathbb{G}_n(\alpha, \varepsilon_n)$ contains at least one isolated vertex with high probability
($\mathbb{P}(\mathcal{I} \ge 1) \to 1$). -/
theorem tendsto_isolatedCount_pos_of_mul_div_log_zero {α : ℝ} (hα : 1 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_sub : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
      atTop (nhds 1) := by
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    refine (by simpa using hε_sub.mul hlog : Tendsto (fun n : ℕ ↦
        (ε n * (n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hln0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    field_simp [hn0, hln0]
  let h : ℕ → ℝ := fun n ↦ 1 + (Real.log (n : ℝ))⁻¹
  have hh_lim : Tendsto h atTop (nhds 1) := by
    simpa [h] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_log_natCast_zero
  have hphi_lim : Tendsto (dustPhi α (fun n ↦ edgeProbUnit (ε n)) h) atTop (nhds 0) := by
    have hrat := tendsto_dustPhi_div_of_one_lt hα hε_pos hε_sub
    have hden : Tendsto (fun n : ℕ ↦ 2 * (α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * (α / (α - 1)))).mul hε_sub
    refine (by simpa using hrat.mul hden : Tendsto (fun n : ℕ ↦
        (dustPhi α (fun n ↦ edgeProbUnit (ε n)) h n /
          (2 * (α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ)))) *
          (2 * (α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ)))) atTop (nhds 0)).congr' ?_
    filter_upwards [hε_pos, eventually_ge_atTop (2 : ℕ)] with n hεn hn2
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hln0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hα0 : α ≠ 0 := by linarith
    have hα1 : α - 1 ≠ 0 := by linarith
    have hden_ne : 2 * (α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hα0 hα1))
        (div_ne_zero (mul_ne_zero hεn.ne' hn0) hln0)
    exact div_mul_cancel₀ _ hden_ne
  have heh_sub : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    let Ch : ℝ := 1 + (Real.log 2)⁻¹
    have hU : Tendsto (fun n : ℕ ↦ (Ch * α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Ch * α / (α - 1))).mul hε_sub
    refine squeeze_zero' ?_ ?_ hU
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun y ↦ (edgeProbUnit (ε n) (h n) y).2.1)) hlog_pos.le
    · filter_upwards [hε_pos,
        (hε_lim.mul hh_lim).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) * 1 < 1)),
        eventually_ge_atTop (2 : ℕ)] with n hεn heh1 hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hh1 : 1 ≤ h n := by dsimp only [h]; linarith [inv_nonneg.mpr hlog_pos.le]
      have hh_bd : h n ≤ Ch := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hinv : (Real.log (n : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ :=
          (inv_le_inv₀ hlog_pos hlog2).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
        dsimp only [h, Ch]; linarith
      have heh_eq : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α =
          (1 / (1 - α)) * (ε n * h n) ^ α + (α / (α - 1)) * (ε n * h n) := by
        rw [integral_edgeProbUnit_paretoLaw (zero_lt_one.trans hα) hεn hh1,
          ite_eq_right (not_lt.mpr heh1.le), ite_eq_right hα.ne']
      have heh_le : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α ≤
          (Ch * α / (α - 1)) * ε n := by
        rw [heh_eq]
        have hneg : (1 / (1 - α)) * (ε n * h n) ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
          (Real.rpow_nonneg (mul_nonneg hεn.le (by linarith)) α)
        have hpos : (α / (α - 1)) * (ε n * h n) ≤ (α / (α - 1)) * (ε n * Ch) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_bd hεn.le)
            (div_nonneg (by linarith) (by linarith))
        linarith [show (α / (α - 1)) * (ε n * Ch) = (Ch * α / (α - 1)) * ε n by ring]
      calc (n : ℝ) * (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) / Real.log (n : ℝ)
          ≤ (n : ℝ) * ((Ch * α / (α - 1)) * ε n) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heh_le (Nat.cast_nonneg _))
              hlog_pos.le
        _ = (Ch * α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ)) := by ring
  exact tendsto_isolatedCount_pos_of_dustPhi_and_eh (zero_lt_one.trans hα) hε_lim heh_sub hphi_lim

/-- For $\alpha > 1$, if $\varepsilon_n > 0$ eventually and $\varepsilon_n n / \ln n \to 0$, then
$\mathbb{G}_n(\alpha, \varepsilon_n)$ is disconnected with high probability. -/
theorem tendsto_not_connected_of_mul_div_log_zero {α : ℝ} (hα : 1 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_sub : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ¬ ω.2.Connected})
      atTop (nhds 1) :=
  tendsto_not_connected_of_isolatedCount_pos
    (tendsto_isolatedCount_pos_of_mul_div_log_zero hα hε_pos hε_sub)

/-- Unified subcritical dust regime: for $\alpha > 0$ and $\varepsilon_n > 0$ eventually, if either
($\alpha \le 1$ and $\varepsilon_n^\alpha n \to 0$) or
($\alpha > 1$ and $\varepsilon_n n / \ln n \to 0$), then $\mathbb{P}(\mathcal{I} \ge 1) \to 1$. -/
theorem tendsto_isolatedCount_pos_of_subcritical {α : ℝ} (hα : 0 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hsub : (α ≤ 1 ∧ Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0)) ∨
      (1 < α ∧ Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0))) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
      atTop (nhds 1) := by
  rcases hsub with ⟨hα1, hlim⟩ | ⟨hα1, hlim⟩
  · exact tendsto_isolatedCount_pos_of_rpow_mul_zero hα hα1 hε_pos hlim
  · exact tendsto_isolatedCount_pos_of_mul_div_log_zero hα1 hε_pos hlim

/-- Unified subcritical disconnection: for $\alpha > 0$ and $\varepsilon_n > 0$ eventually, if
either ($\alpha \le 1$ and $\varepsilon_n^\alpha n \to 0$) or
($\alpha > 1$ and $\varepsilon_n n / \ln n \to 0$), then $\mathbb{G}_n(\alpha, \varepsilon_n)$ is
disconnected with high probability. -/
theorem tendsto_not_connected_of_subcritical {α : ℝ} (hα : 0 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hsub : (α ≤ 1 ∧ Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0)) ∨
      (1 < α ∧ Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0))) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ¬ ω.2.Connected})
      atTop (nhds 1) :=
  tendsto_not_connected_of_isolatedCount_pos
    (tendsto_isolatedCount_pos_of_subcritical hα hε_pos hsub)

/-- Marginal `graphLaw` form of unified subcritical disconnection. -/
theorem tendsto_graphLaw_not_connected_of_subcritical {α : ℝ} (hα : 0 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hsub : (α ≤ 1 ∧ Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0)) ∨
      (1 < α ∧ Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0))) :
    Tendsto (fun n : ℕ ↦ (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected})
      atTop (nhds 1) := by
  have heq : ∀ n : ℕ, (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected} =
      (modelLaw n α (ε n)).real {ω : SampleSpace n | ¬ ω.2.Connected} := fun n ↦ by
    rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl
  simp_rw [heq]; exact tendsto_not_connected_of_subcritical hα hε_pos hsub

/-! ### 3. Connectivity and diameter regimes across $\alpha \in (0, 1]$ and $\alpha > 1$ -/

/-- Connectivity and diameter regimes for $\alpha \in (0, 1]$ and $\varepsilon_n > 0$ eventually:
- if $\varepsilon_n^\alpha n \to 0$, then $\mathbb{P}(\mathcal{I} \ge 1) \to 1$;
- if $\varepsilon_n^\alpha n \to \infty$, then both
  $\mathbb{P}(\mathrm{ediam}(\mathbb{G}_n(\alpha, \varepsilon_n)) \le 2) \to 1$ and
  $\mathbb{P}(\mathbb{G}_n(\alpha, \varepsilon_n) \text{ is connected and }
  \mathrm{diam}(\mathbb{G}_n(\alpha, \varepsilon_n)) \le 2) \to 1$. -/
theorem connectivity_regimes_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) :
    (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0) →
      Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
        atTop (nhds 1)) ∧
    (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop →
      Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.ediam ≤ 2})
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2})
        atTop (nhds 1)) :=
  ⟨fun hsub ↦ tendsto_isolatedCount_pos_of_rpow_mul_zero hα0 hα1 hε_pos hsub,
   fun hsup ↦ ⟨tendsto_ediam_le_two_of_rpow_mul_atTop hα0 hε_pos hsup,
     tendsto_diam_le_two_of_rpow_mul_atTop hα0 hε_pos hsup⟩⟩

/-- Connectivity and diameter regimes for $\alpha > 1$ and $\varepsilon_n > 0$ eventually:
- if $\varepsilon_n n / \ln n \to 0$, then $\mathbb{P}(\mathcal{I} \ge 1) \to 1$;
- if $\varepsilon_n n / \ln n \to \infty$, then
  $\mathbb{P}(\mathbb{G}_n(\alpha, \varepsilon_n) \text{ is connected}) \to 1$;
- if $\varepsilon_n^\alpha n \to \infty$, then both
  $\mathbb{P}(\mathrm{ediam}(\mathbb{G}_n(\alpha, \varepsilon_n)) \le 2) \to 1$ and
  $\mathbb{P}(\mathbb{G}_n(\alpha, \varepsilon_n) \text{ is connected and }
  \mathrm{diam}(\mathbb{G}_n(\alpha, \varepsilon_n)) \le 2) \to 1$. -/
theorem connectivity_regimes_gt_one {α : ℝ} (hα : 1 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) :
    (Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) →
      Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
        atTop (nhds 1)) ∧
    (Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop atTop →
      Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected})
        atTop (nhds 1)) ∧
    (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop →
      Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.ediam ≤ 2})
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2})
        atTop (nhds 1)) :=
  ⟨fun hsub ↦ tendsto_isolatedCount_pos_of_mul_div_log_zero hα hε_pos hsub,
   fun hconn ↦ tendsto_connected_of_mul_div_log_atTop (α := α) hε_pos hconn,
   fun hdiam ↦ ⟨tendsto_ediam_le_two_of_rpow_mul_atTop (zero_lt_one.trans hα) hε_pos hdiam,
     tendsto_diam_le_two_of_rpow_mul_atTop (zero_lt_one.trans hα) hε_pos hdiam⟩⟩

/-- Combined connectivity and diameter threshold regimes for $\mathbb{G}_n(\alpha, \varepsilon_n)$
for all $\alpha > 0$ and $\varepsilon_n > 0$ eventually, covering both $\alpha \in (0, 1]$ and
$\alpha > 1$. -/
theorem connectivity_regimes {α : ℝ} (hα : 0 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) :
    (α ≤ 1 →
      (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦
          (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
          atTop (nhds 1)) ∧
      (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop →
        Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.ediam ≤ 2})
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦
          (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2})
          atTop (nhds 1))) ∧
    (1 < α →
      (Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦
          (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω})
          atTop (nhds 1)) ∧
      (Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop atTop →
        Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected})
          atTop (nhds 1)) ∧
      (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop →
        Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.ediam ≤ 2})
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦
          (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2})
          atTop (nhds 1))) :=
  ⟨fun hα1 ↦ connectivity_regimes_le_one hα hα1 hε_pos,
   fun hα1 ↦ connectivity_regimes_gt_one hα1 hε_pos⟩

/-- Marginal `graphLaw` form of the combined connectivity and diameter threshold regimes for
$\mathbb{G}_n(\alpha, \varepsilon_n)$ on `SimpleGraph (Fin n)`. -/
theorem connectivity_regimes_graphLaw {α : ℝ} (hα : 0 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) :
    (α ≤ 1 →
      (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦ (graphLaw n α (ε n)).real
          {G : SimpleGraph (Fin n) | ∃ i : Fin n, ∀ j : Fin n, ¬ G.Adj i j})
          atTop (nhds 1)) ∧
      (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop →
        Tendsto (fun n : ℕ ↦
          (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2})
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ (graphLaw n α (ε n)).real
          {G : SimpleGraph (Fin n) | G.Connected ∧ G.diam ≤ 2})
          atTop (nhds 1))) ∧
    (1 < α →
      (Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦ (graphLaw n α (ε n)).real
          {G : SimpleGraph (Fin n) | ∃ i : Fin n, ∀ j : Fin n, ¬ G.Adj i j})
          atTop (nhds 1)) ∧
      (Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop atTop →
        Tendsto (fun n : ℕ ↦
          (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | G.Connected})
          atTop (nhds 1)) ∧
      (Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ)) atTop atTop →
        Tendsto (fun n : ℕ ↦
          (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2})
          atTop (nhds 1) ∧
        Tendsto (fun n : ℕ ↦ (graphLaw n α (ε n)).real
          {G : SimpleGraph (Fin n) | G.Connected ∧ G.diam ≤ 2})
          atTop (nhds 1))) := by
  have heq_iso : ∀ n : ℕ, (graphLaw n α (ε n)).real
      {G : SimpleGraph (Fin n) | ∃ i : Fin n, ∀ j : Fin n, ¬ G.Adj i j} =
      (modelLaw n α (ε n)).real {ω : SampleSpace n | 1 ≤ isolatedCount n ω} := fun n ↦ by
    rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]
    congr 1; ext ω; exact (one_le_isolatedCount_iff ω).symm
  have heq_ediam : ∀ n : ℕ,
      (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | G.ediam ≤ 2} =
      (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.ediam ≤ 2} := fun n ↦ by
    rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl
  have heq_diam : ∀ n : ℕ,
      (graphLaw n α (ε n)).real {G : SimpleGraph (Fin n) | G.Connected ∧ G.diam ≤ 2} =
      (modelLaw n α (ε n)).real {ω : SampleSpace n | ω.2.Connected ∧ ω.2.diam ≤ 2} := fun n ↦ by
    rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl
  simp_rw [heq_iso, heq_ediam, heq_diam]
  obtain ⟨hle1, hgt1⟩ := connectivity_regimes hα hε_pos
  exact ⟨hle1, fun h1 ↦ ⟨(hgt1 h1).1,
    fun hconn ↦ tendsto_graphLaw_connected_of_mul_div_log_atTop (α := α) hε_pos hconn,
    (hgt1 h1).2.2⟩⟩

end Papers.arxiv_2610_29564
