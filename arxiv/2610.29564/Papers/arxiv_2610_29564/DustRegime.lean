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

public import Papers.arxiv_2610_29564.Model

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2610_29564.ExpectedDegree
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Small-Weight Dust Regime, Conditional Moments, and Table 1 Asymptotics

This module formalizes the general small-weight isolated-vertex second-moment framework, the
conditional edge-probability moment formulas, and the asymptotic leading terms of the second-moment
exponent $\phi_n$ across all three tail regimes $\alpha \in (0, 1)$, $\alpha = 1$, and $\alpha > 1$
for $\mathbb{G}_n(\alpha, \varepsilon)$ under standard Lean axioms.

## Main declarations

- **Small-weight observables and general dust-regime framework**:
  `Papers.arxiv_2610_29564.smallVertices`,
  `Papers.arxiv_2610_29564.isolatedSmallCount`,
  `Papers.arxiv_2610_29564.dustPhi`,
  `Papers.arxiv_2610_29564.tendsto_smallVertices_nonempty`,
  `Papers.arxiv_2610_29564.integral_isolatedSmallCount_ge`,
  `Papers.arxiv_2610_29564.exists_second_moment_ratio_isolatedSmallCount_le`,
  `Papers.arxiv_2610_29564.tendsto_isolatedSmallCount_pos_of_dustPhi`.
- **Conditional edge-probability moments and monotonicity**:
  `Papers.arxiv_2610_29564.integral_rpow_edgeProbUnit_paretoLaw`,
  `Papers.arxiv_2610_29564.integral_edgeProbUnit_paretoLaw`,
  `Papers.arxiv_2610_29564.integral_sq_edgeProbUnit_paretoLaw`,
  `Papers.arxiv_2610_29564.edgeProbUnit_monotoneOn`,
  `Papers.arxiv_2610_29564.tendsto_eh_edgeProbUnit_zero`.
- **Asymptotics of $\phi_n$**:
  `Papers.arxiv_2610_29564.tendsto_dustPhi_div_of_lt_one`,
  `Papers.arxiv_2610_29564.tendsto_dustPhi_div_of_eq_one`,
  `Papers.arxiv_2610_29564.dustPhi_eq_one_subcritical_lower_bound`,
  `Papers.arxiv_2610_29564.tendsto_dustPhi_div_of_one_lt`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 2.2 (`\label{dustregime}`, eq. `\eqref{A}`, lines 978–990) & Appendix A.1
  (`\label{modelfirstpropoerties}`, Lemma A.1 `\label{norma2}`, lines 2048–2054):
  `integral_rpow_edgeProbUnit_paretoLaw`, `integral_edgeProbUnit_paretoLaw`,
  `integral_sq_edgeProbUnit_paretoLaw`.
- Appendix A.3 (`\label{isolated_vertices_with_small_weight}`, lines 2185–2396):
  - Definition A.4 (`\label{S}`, lines 2188–2198): `smallVertices`, `isolatedSmallCount`.
  - Non-emptiness of $\mathcal{S}_h$ (lines 978 & 2216–2220): `tendsto_smallVertices_nonempty`.
  - Eq. `\eqref{I}` (line 2226): `integral_isolatedSmallCount_ge`.
  - Proposition A.5 (`\label{smallverticesmoments3}`, lines 2203–2212): `dustPhi`,
    `exists_second_moment_ratio_isolatedSmallCount_le`.
  - Lemma A.6 (`\label{smallverticesmoment2}`, lines 2250–2257):
    `tendsto_isolatedSmallCount_pos_of_dustPhi`.
  - Table 1 (`\label{table:asymptotics_phi_detailed}`, lines 2270–2396):
    `tendsto_dustPhi_div_of_lt_one`, `tendsto_dustPhi_div_of_eq_one`,
    `dustPhi_eq_one_subcritical_lower_bound`, `tendsto_dustPhi_div_of_one_lt`.

## Formalization Notes

In `Arxiv_version_FINAL.tex` (Section 2.2 proof of Lemma 2.4,
line 1013, and Table 1 caption, line 2389), the summary asymptotic $\phi_n \simeq 2\varepsilon_n n$
for $\alpha = 1$ omits the logarithmic term $-2\varepsilon_n \ln(\varepsilon_n) n / \ln n$ recorded
in the $\mathrm{Main}(\phi_n)$ row of Table 1 (line 2359). Under $\varepsilon_n n \to 0$ with
$\varepsilon_n > 0$, one eventually has $\varepsilon_n < 1/n$ and $-\ln \varepsilon_n / \ln n > 1$,
so $\phi_n \ge \frac{3}{2}(2\varepsilon_n n)$ eventually (`dustPhi_eq_one_subcritical_lower_bound`).
The exact expression $2\varepsilon_n n - 2\varepsilon_n \ln(\varepsilon_n) n / \ln n$ satisfies
$\phi_n / \mathrm{Main}(\phi_n) \to 1$ (`tendsto_dustPhi_div_of_eq_one`), and $\phi_n \to 0$ still
holds whenever $\varepsilon_n n \to 0$.
-/

@[expose] public section

open Filter MeasureTheory Measure ProbabilityTheory Real Set
open scoped ENNReal NNReal Finset ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. General dust-regime sufficient condition -/

private lemma integrable_of_unit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2)

/-- Set of small-weight vertices $\mathcal{S}_h = \{i \in [n] : W_i \le h\}$ on `SampleSpace n`. -/
noncomputable def smallVertices (n : ℕ) (h : ℝ) (ω : SampleSpace n) : Finset (Fin n) :=
  let _ := Classical.decPred (fun i : Fin n ↦ ω.1 i ≤ h)
  Finset.univ.filter (fun i : Fin n ↦ ω.1 i ≤ h)

/-- Definitional unfolding of `smallVertices`. -/
theorem smallVertices_def (n : ℕ) (h : ℝ) (ω : SampleSpace n) : smallVertices n h ω =
    @Finset.filter (Fin n) (fun i ↦ ω.1 i ≤ h) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `smallVertices`. -/
@[simp, grind =]
theorem mem_smallVertices_iff {n : ℕ} {h : ℝ} {ω : SampleSpace n} {i : Fin n} :
    i ∈ smallVertices n h ω ↔ ω.1 i ≤ h := by simp [smallVertices]

/-- Count $\mathcal{I}_h = |\{i \in [n] : W_i \le h \text{ and } D_n(i) = 0\}|$ of isolated
small-weight vertices on `SampleSpace n`. -/
noncomputable def isolatedSmallCount (n : ℕ) (h : ℝ) (ω : SampleSpace n) : ℕ :=
  let _ := Classical.decPred (fun i : Fin n ↦ ω.1 i ≤ h ∧ degreeRV n i ω = 0)
  (Finset.univ.filter (fun i : Fin n ↦ ω.1 i ≤ h ∧ degreeRV n i ω = 0)).card

/-- Definitional unfolding of `isolatedSmallCount`. -/
theorem isolatedSmallCount_def (n : ℕ) (h : ℝ) (ω : SampleSpace n) : isolatedSmallCount n h ω =
    (@Finset.filter (Fin n) (fun i ↦ ω.1 i ≤ h ∧ degreeRV n i ω = 0)
      (Classical.decPred _) Finset.univ).card := rfl

/-- `isolatedSmallCount n h` is measurable on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_isolatedSmallCount (n : ℕ) (h : ℝ) : Measurable (isolatedSmallCount n h) := by
  classical
  rw [show isolatedSmallCount n h = fun ω ↦ ∑ i : Fin n,
      ({ω' : SampleSpace n | ω'.1 i ≤ h ∧ degreeRV n i ω' = 0}).indicator (fun _ ↦ (1 : ℕ)) ω by
    ext ω; rw [isolatedSmallCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ω.1 i ≤ h ∧ degreeRV n i ω = 0 <;> simp [hi]]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_const (a := (1 : ℕ))).indicator
    ((measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const).inter
      ((measurable_degreeRV n i) (measurableSet_singleton 0)))

/-- Every isolated small-weight vertex is isolated: `isolatedSmallCount n h ω ≤ isolatedCount n ω`.
-/
theorem isolatedSmallCount_le_isolatedCount (n : ℕ) (h : ℝ) (ω : SampleSpace n) :
    isolatedSmallCount n h ω ≤ isolatedCount n ω := by
  classical
  rw [isolatedSmallCount_def, isolatedCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2

/-- Upper bound `isolatedSmallCount n h ω ≤ n`. -/
theorem isolatedSmallCount_le (n : ℕ) (h : ℝ) (ω : SampleSpace n) :
    isolatedSmallCount n h ω ≤ n := by
  rw [isolatedSmallCount_def]; convert (Finset.card_filter_le Finset.univ _).trans_eq
    (Finset.card_fin n)

/-- General dust-regime second-moment exponent $\phi_n$ for a kernel sequence
`f : ℕ → ℝ → ℝ → unitInterval` and weight cutoff `h : ℕ → ℝ`. -/
noncomputable def dustPhi (α : ℝ) (f : ℕ → ℝ → ℝ → unitInterval) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (-2 * (∫ y, (f n 1 y : ℝ) ∂paretoLaw α) + (∫ y, (f n 1 y : ℝ) ^ 2 ∂paretoLaw α) +
    2 * (∫ y, (f n (h n) y : ℝ) ∂paretoLaw α) / (1 - ∫ y, (f n (h n) y : ℝ) ∂paretoLaw α))

/-- Definitional unfolding of `dustPhi`. -/
theorem dustPhi_def (α : ℝ) (f : ℕ → ℝ → ℝ → unitInterval) (h : ℕ → ℝ) (n : ℕ) :
    dustPhi α f h n =
      (n : ℝ) * (-2 * (∫ y, (f n 1 y : ℝ) ∂paretoLaw α) +
        (∫ y, (f n 1 y : ℝ) ^ 2 ∂paretoLaw α) +
        2 * (∫ y, (f n (h n) y : ℝ) ∂paretoLaw α) /
          (1 - ∫ y, (f n (h n) y : ℝ) ∂paretoLaw α)) := rfl

private lemma measurable_general_edge_right (f : ℝ → ℝ → unitInterval)
    (hf_meas : Measurable (Function.uncurry f)) (x : ℝ) : Measurable (fun y : ℝ ↦ (f x y : ℝ)) :=
  measurable_subtype_coe.comp (hf_meas.comp ((measurable_const (a := x)).prodMk measurable_id))

private lemma measurable_general_edge_pair {n : ℕ} (f : ℝ → ℝ → unitInterval)
    (hf_meas : Measurable (Function.uncurry f)) (i j : Fin n) :
    Measurable (fun w : Fin n → ℝ ↦ (f (w i) (w j) : ℝ)) := by
  have h : (fun w : Fin n → ℝ ↦ (f (w i) (w j) : ℝ)) =
      Subtype.val ∘ Function.uncurry f ∘ (fun w : Fin n → ℝ ↦ (w i, w j)) := rfl
  rw [h]; exact measurable_subtype_coe.comp (hf_meas.comp ((measurable_pi_apply i).prodMk
    (measurable_pi_apply j)))

private lemma integrable_general_edge_right (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_meas : Measurable (Function.uncurry f)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (f x y : ℝ)) (paretoLaw α) :=
  integrable_of_unit _ (measurable_general_edge_right f hf_meas x) fun y ↦ (f x y).2

private lemma integrable_sq_general_edge_right (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_meas : Measurable (Function.uncurry f)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (f x y : ℝ) ^ 2) (paretoLaw α) :=
  integrable_of_unit _ ((measurable_general_edge_right f hf_meas x).pow_const 2) fun y ↦
    ⟨sq_nonneg _, pow_le_one₀ (f x y).2.1 (f x y).2.2⟩

private lemma monotone_apply_left {f : ℝ → ℝ → unitInterval}
    (hf_mono : MonotoneOn (Function.uncurry f) (Ici (1 : ℝ) ×ˢ Ici (1 : ℝ)))
    {x₁ x₂ y : ℝ} (hx₁ : 1 ≤ x₁) (hx : x₁ ≤ x₂) (hy : 1 ≤ y) : (f x₁ y : ℝ) ≤ (f x₂ y : ℝ) :=
  hf_mono (Set.mk_mem_prod hx₁ hy) (Set.mk_mem_prod (hx₁.trans hx) hy) ⟨hx, le_rfl⟩

private lemma degreeRV_eq_zero_iff_forall_not_adj {n : ℕ} (i : Fin n) (G : SimpleGraph (Fin n)) :
    degreeRV n i (0, G) = 0 ↔ ∀ j : Fin n, j ≠ i → ¬ G.Adj i j := by
  rw [degreeRV_def, Set.ncard_eq_zero (Set.toFinite _)]
  simp only [Set.ext_iff, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
  exact ⟨fun h j _ ↦ h j, fun h j hadj ↦ h j hadj.ne' hadj⟩

private noncomputable def isoSmallInd (n : ℕ) (h : ℝ) (i : Fin n) (ω : SampleSpace n) : ℝ :=
  if ω.1 i ≤ h ∧ degreeRV n i ω = 0 then 1 else 0

private lemma measurable_isoSmallInd (n : ℕ) (h : ℝ) (i : Fin n) :
    Measurable (isoSmallInd n h i) :=
  Measurable.ite ((measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
    measurable_const).inter ((measurable_degreeRV n i) (measurableSet_singleton 0)))
    measurable_const measurable_const

private lemma isoSmallInd_bounds (n : ℕ) (h : ℝ) (i : Fin n) (ω : SampleSpace n) :
    0 ≤ isoSmallInd n h i ω ∧ isoSmallInd n h i ω ≤ 1 := by
  dsimp [isoSmallInd]; split_ifs <;> norm_num

private lemma isolatedSmallCount_eq_sum_ind (n : ℕ) (h : ℝ) (ω : SampleSpace n) :
    (isolatedSmallCount n h ω : ℝ) = ∑ i : Fin n, isoSmallInd n h i ω := by
  classical
  rw [isolatedSmallCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp [isoSmallInd]; by_cases hi : ω.1 i ≤ h ∧ degreeRV n i ω = 0 <;> simp [hi]

private lemma isolatedSmallCount_integrable_and_sq (n : ℕ) (α h : ℝ)
    (f : ℝ → ℝ → unitInterval) (hf_symm : ∀ x y, f x y = f y x)
    (hf_meas : Measurable (Function.uncurry f)) :
    let μ := generalModelLaw n α f hf_symm hf_meas
    Integrable (fun ω : SampleSpace n ↦ (isolatedSmallCount n h ω : ℝ)) μ ∧
      Integrable (fun ω : SampleSpace n ↦ (isolatedSmallCount n h ω : ℝ) ^ 2) μ ∧
      MemLp (fun ω : SampleSpace n ↦ (isolatedSmallCount n h ω : ℝ)) 2 μ := by
  intro μ
  have hm : Measurable (fun ω : SampleSpace n ↦ (isolatedSmallCount n h ω : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_isolatedSmallCount n h)
  have h1 : Integrable (fun ω : SampleSpace n ↦ (isolatedSmallCount n h ω : ℝ)) μ :=
    Integrable.mono' (integrable_const (n : ℝ)) hm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast isolatedSmallCount_le n h ω)
  have h2 : Integrable (fun ω : SampleSpace n ↦ (isolatedSmallCount n h ω : ℝ) ^ 2) μ :=
    Integrable.mono' (integrable_const ((n : ℝ) ^ 2)) (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast isolatedSmallCount_le n h ω) 2)
  exact ⟨h1, h2, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h2⟩

private lemma inhomogeneousRandomMeasure_real_forall_notMem {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (B : Finset (Sym2 V)) (hB : ∀ e ∈ B, ¬ e.IsDiag) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | ∀ e ∈ B, e ∉ G.edgeSet} =
      ∏ e ∈ B, (1 - (p e : ℝ)) := by
  classical
  have hset : {G : SimpleGraph V | ∀ e ∈ B, e ∉ G.edgeSet} =
      {G : SimpleGraph V | (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
        ∀ e ∈ B, e ∉ G.edgeSet} := by ext G; simp
  rw [hset, measureReal_def, SimpleGraph.inhomogeneousRandomMeasure_cylinder _
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB (Finset.disjoint_empty_left B),
    Finset.prod_empty, one_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (p e).2.2)]

private lemma integrable_weightLaw_prod_unit {n : ℕ} (α : ℝ) (φ : Fin n → ℝ → ℝ)
    (hm : ∀ k, Measurable (φ k)) (hb : ∀ k x, 0 ≤ φ k x ∧ φ k x ≤ 1) :
    Integrable (fun w : Fin n → ℝ ↦ ∏ k : Fin n, φ k (w k)) (weightLaw n α) :=
  integrable_of_unit _ (Finset.measurable_prod _ fun k _ ↦ (hm k).comp (measurable_pi_apply k))
    fun w ↦ ⟨Finset.prod_nonneg fun k _ ↦ (hb k (w k)).1,
      Finset.prod_le_one₀ (fun k _ ↦ (hb k (w k)).1) (fun k _ ↦ (hb k (w k)).2)⟩

private lemma integral_ite_le_paretoLaw (α h : ℝ) :
    (∫ x, (if x ≤ h then (1 : ℝ) else 0) ∂paretoLaw α) = (paretoLaw α).real (Iic h) := by
  rw [show (fun x : ℝ ↦ if x ≤ h then (1 : ℝ) else 0) = (Iic h).indicator 1 by
      ext x; by_cases hx : x ≤ h <;> simp [hx], integral_indicator_one measurableSet_Iic]

private lemma injOn_sym2_mk {n : ℕ} (i : Fin n) {S : Finset (Fin n)} (hi : i ∉ S) :
    Set.InjOn (fun j : Fin n ↦ s(i, j)) (S : Set (Fin n)) :=
  fun _ hj₁ _ _ heq ↦ (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) fun h ↦ (hi (h.2 ▸ hj₁)).elim

private lemma not_isDiag_image_mk {n : ℕ} (i : Fin n) {S : Finset (Fin n)} (hi : i ∉ S) :
    ∀ e ∈ S.image (fun j ↦ s(i, j)), ¬ e.IsDiag := fun _ he ↦ by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hi (h ▸ hj)

/-- Finite-$n$ lower bound on $\mathbb{E}[\mathcal{I}_h]$:
$\mathbb{E}[\mathcal{I}_h] \ge n \, \mathbb{P}(W \le h) \, (1 - \mathbb{E}_h[p_{12}])^{n - 1}$. -/
theorem integral_isolatedSmallCount_ge {n : ℕ} {α h : ℝ}
    (f : ℝ → ℝ → unitInterval) (hf_symm : ∀ x y, f x y = f y x)
    (hf_mono : MonotoneOn (Function.uncurry f) (Ici (1 : ℝ) ×ˢ Ici (1 : ℝ)))
    (hf_meas : Measurable (Function.uncurry f)) :
    (n : ℝ) * (paretoLaw α).real (Iic h) *
        (1 - ∫ y, (f h y : ℝ) ∂paretoLaw α) ^ (n - 1) ≤
      ∫ ω, (isolatedSmallCount n h ω : ℝ) ∂generalModelLaw n α f hf_symm hf_meas := by
  classical
  let μ := generalModelLaw n α f hf_symm hf_meas
  have hint_Z : ∀ i : Fin n, Integrable (isoSmallInd n h i) μ := fun i ↦
    integrable_of_unit _ (measurable_isoSmallInd n h i) (isoSmallInd_bounds n h i)
  rw [show (fun ω : SampleSpace n ↦ (isolatedSmallCount n h ω : ℝ)) =
      fun ω ↦ ∑ i : Fin n, isoSmallInd n h i ω from funext (isolatedSmallCount_eq_sum_ind n h),
    integral_finsetSum _ fun i _ ↦ hint_Z i]
  have hterm : ∀ i : Fin n, (paretoLaw α).real (Iic h) *
      (1 - ∫ y, (f h y : ℝ) ∂paretoLaw α) ^ (n - 1) ≤ ∫ ω, isoSmallInd n h i ω ∂μ := by
    intro i; rw [integral_generalModelLaw n α f hf_symm hf_meas (hint_Z i)]
    let E := (Finset.univ : Finset (Fin n)).erase i
    have hinner : ∀ w : Fin n → ℝ,
        (∫ G, isoSmallInd n h i (w, G) ∂SimpleGraph.inhomogeneousRandomMeasure (Fin n)
          (sym2EdgeProb f hf_symm w)) =
          (if w i ≤ h then (1 : ℝ) else 0) * ∏ j ∈ E, (1 - (f (w i) (w j) : ℝ)) := by
      intro w; by_cases hwi : w i ≤ h
      · simp only [hwi, ↓reduceIte, one_mul, isoSmallInd, true_and]
        let B : Finset (Sym2 (Fin n)) := E.image (fun j ↦ s(i, j))
        have hset : {G : SimpleGraph (Fin n) | degreeRV n i (w, G) = 0} =
            {G : SimpleGraph (Fin n) | ∀ e ∈ B, e ∉ G.edgeSet} := by
          ext G; simp only [Set.mem_ofPred_eq, B, Finset.forall_mem_image, SimpleGraph.mem_edgeSet]
          rw [show degreeRV n i (w, G) = degreeRV n i (0, G) from rfl,
            degreeRV_eq_zero_iff_forall_not_adj]
          exact ⟨fun h j hj ↦ h j (Finset.mem_erase.mp hj).1,
            fun h j hji ↦ h (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)⟩
        rw [show (fun G : SimpleGraph (Fin n) ↦ if degreeRV n i (w, G) = 0 then (1 : ℝ) else 0) =
            ({G : SimpleGraph (Fin n) | degreeRV n i (w, G) = 0}).indicator 1 by
          ext G; by_cases hd : degreeRV n i (w, G) = 0 <;> simp [hd],
          integral_indicator_one (Set.toFinite _).measurableSet, hset,
          inhomogeneousRandomMeasure_real_forall_notMem _ B
            (not_isDiag_image_mk i (Finset.notMem_erase i _)),
          Finset.prod_image (fun j₁ hj₁ j₂ hj₂ heq ↦
            injOn_sym2_mk i (Finset.notMem_erase i _) hj₁ hj₂ heq)]; rfl
      · simp [isoSmallInd, hwi]
    simp_rw [hinner]
    let ψ : Fin n → ℝ → ℝ := fun k x ↦ if k = i then (if x ≤ h then 1 else 0) else 1 - (f h x : ℝ)
    have hlow_ae : ∀ᵐ w ∂weightLaw n α, ∏ k : Fin n, ψ k (w k) ≤
        (if w i ≤ h then (1 : ℝ) else 0) * ∏ j ∈ E, (1 - (f (w i) (w j) : ℝ)) := by
      filter_upwards [ae_forall_one_le_weightLaw n α] with w hw
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ψ k (w k)) (Finset.mem_univ i)]
      have hp : ∏ j ∈ E, ψ j (w j) = ∏ j ∈ E, (1 - (f h (w j) : ℝ)) :=
        Finset.prod_congr rfl fun j hj ↦ by dsimp [ψ]; rw [ite_eq_right (Finset.mem_erase.mp hj).1]
      simp only [ψ, ↓reduceIte]; rw [hp]
      by_cases hwi : w i ≤ h
      · simp only [hwi, ↓reduceIte, one_mul]
        exact Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (f h (w j)).2.2) fun j _ ↦
          sub_le_sub_left (monotone_apply_left hf_mono (hw i) hwi (hw j)) 1
      · simp [hwi]
    have hint_lhs : Integrable (fun w : Fin n → ℝ ↦ ∏ k : Fin n, ψ k (w k)) (weightLaw n α) :=
      integrable_weightLaw_prod_unit α ψ
        (fun k ↦ by by_cases hk : k = i <;> simp only [ψ, hk, ↓reduceIte]
                    · exact Measurable.ite measurableSet_Iic measurable_const measurable_const
                    · exact measurable_const.sub (measurable_general_edge_right f hf_meas h))
        (fun k x ↦ by
          by_cases hk : k = i
          · simp [ψ, hk]; split_ifs <;> norm_num
          · simp [ψ, hk, sub_nonneg.mpr (f h x).2.2, sub_le_self 1 (f h x).2.1])
    have hint_rhs : Integrable (fun w : Fin n → ℝ ↦
        (if w i ≤ h then (1 : ℝ) else 0) * ∏ j ∈ E, (1 - (f (w i) (w j) : ℝ))) (weightLaw n α) :=
      integrable_of_unit _ ((Measurable.ite (measurableSet_le (measurable_pi_apply i)
          measurable_const) measurable_const measurable_const).mul
        (Finset.measurable_prod _ fun j _ ↦ measurable_const.sub
          (measurable_general_edge_pair f hf_meas i j))) fun w ↦ by
        have hp0 := Finset.prod_nonneg fun j (_ : j ∈ E) ↦ sub_nonneg.mpr (f (w i) (w j)).2.2
        have hp1 := Finset.prod_le_one₀ (fun j (_ : j ∈ E) ↦ sub_nonneg.mpr (f (w i) (w j)).2.2)
          (fun j _ ↦ sub_le_self 1 (f (w i) (w j)).2.1)
        by_cases hwi : w i ≤ h <;> simp [hwi, hp0, hp1]
    have heval_lhs : (∫ w, ∏ k : Fin n, ψ k (w k) ∂weightLaw n α) =
        (paretoLaw α).real (Iic h) * (1 - ∫ y, (f h y : ℝ) ∂paretoLaw α) ^ (n - 1) := by
      rw [weightLaw_def, integral_fintype_prod_eq_prod (f := ψ),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ x, ψ k x ∂paretoLaw α) (Finset.mem_univ i)]
      congr 1
      · simpa [ψ] using integral_ite_le_paretoLaw α h
      · rw [Finset.prod_congr rfl fun j hj ↦ by
            simp only [ψ, (Finset.mem_erase.mp hj).1, ↓reduceIte]
            rw [integral_sub (integrable_const 1) (integrable_general_edge_right α f hf_meas h),
              integral_const, probReal_univ, one_smul],
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    exact heval_lhs ▸ integral_mono_ae hint_lhs hint_rhs hlow_ae
  calc (n : ℝ) * (paretoLaw α).real (Iic h) * (1 - ∫ y, (f h y : ℝ) ∂paretoLaw α) ^ (n - 1)
      = ∑ _i : Fin n, (paretoLaw α).real (Iic h) *
          (1 - ∫ y, (f h y : ℝ) ∂paretoLaw α) ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ i : Fin n, ∫ ω, isoSmallInd n h i ω ∂μ := Finset.sum_le_sum fun i _ ↦ hterm i

private lemma integral_one_sub_sq_general (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_meas : Measurable (Function.uncurry f)) :
    ∫ x, (1 - (f 1 x : ℝ)) ^ 2 ∂paretoLaw α =
      1 - 2 * (∫ y, (f 1 y : ℝ) ∂paretoLaw α) + ∫ y, (f 1 y : ℝ) ^ 2 ∂paretoLaw α := by
  have h1 : Integrable (fun x : ℝ ↦ (1 : ℝ) - 2 * (f 1 x : ℝ)) (paretoLaw α) :=
    (integrable_const 1).sub ((integrable_general_edge_right α f hf_meas 1).const_mul 2)
  calc ∫ x, (1 - (f 1 x : ℝ)) ^ 2 ∂paretoLaw α
      = ∫ x, ((1 : ℝ) - 2 * (f 1 x : ℝ)) + (f 1 x : ℝ) ^ 2 ∂paretoLaw α :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = (∫ x, (1 : ℝ) - 2 * (f 1 x : ℝ) ∂paretoLaw α) + ∫ x, (f 1 x : ℝ) ^ 2 ∂paretoLaw α :=
        integral_add h1 (integrable_sq_general_edge_right α f hf_meas 1)
    _ = 1 - 2 * (∫ y, (f 1 y : ℝ) ∂paretoLaw α) + ∫ y, (f 1 y : ℝ) ^ 2 ∂paretoLaw α := by
        rw [integral_sub (integrable_const 1)
            ((integrable_general_edge_right α f hf_meas 1).const_mul 2),
          integral_const, probReal_univ, one_smul, integral_const_mul]

private lemma integral_sq_isolatedSmallCount_le {n : ℕ} {α h : ℝ}
    (f : ℝ → ℝ → unitInterval) (hf_symm : ∀ x y, f x y = f y x)
    (hf_mono : MonotoneOn (Function.uncurry f) (Ici (1 : ℝ) ×ˢ Ici (1 : ℝ)))
    (hf_meas : Measurable (Function.uncurry f)) :
    let μ := generalModelLaw n α f hf_symm hf_meas
    let e1 := ∫ y, (f 1 y : ℝ) ∂paretoLaw α
    let e1sq := ∫ y, (f 1 y : ℝ) ^ 2 ∂paretoLaw α
    (∫ ω, (isolatedSmallCount n h ω : ℝ) ^ 2 ∂μ) ≤
      (∫ ω, (isolatedSmallCount n h ω : ℝ) ∂μ) +
        (n : ℝ) ^ 2 * ((paretoLaw α).real (Iic h)) ^ 2 * (1 - 2 * e1 + e1sq) ^ (n - 2) := by
  classical
  intro μ e1 e1sq
  have hint_ZZ : ∀ p : Fin n × Fin n,
      Integrable (fun ω ↦ isoSmallInd n h p.1 ω * isoSmallInd n h p.2 ω) μ := fun p ↦
    integrable_of_unit _ ((measurable_isoSmallInd n h p.1).mul (measurable_isoSmallInd n h p.2))
      fun ω ↦ ⟨mul_nonneg (isoSmallInd_bounds n h p.1 ω).1 (isoSmallInd_bounds n h p.2 ω).1,
        (mul_le_of_le_one_left (isoSmallInd_bounds n h p.2 ω).1
          (isoSmallInd_bounds n h p.1 ω).2).trans (isoSmallInd_bounds n h p.2 ω).2⟩
  let P_off : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hsq_decomp : ∀ ω : SampleSpace n, (isolatedSmallCount n h ω : ℝ) ^ 2 =
      (isolatedSmallCount n h ω : ℝ) +
        ∑ p ∈ P_off, isoSmallInd n h p.1 ω * isoSmallInd n h p.2 ω := by
    intro ω
    rw [isolatedSmallCount_eq_sum_ind, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
        (fun p ↦ p.1 ≠ p.2)]
    have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2),
        isoSmallInd n h p.1 ω * isoSmallInd n h p.2 ω) = ∑ i : Fin n, isoSmallInd n h i ω :=
      Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq ((not_not.mp (Finset.mem_filter.mp hp₁).2).symm.trans
          (heq.trans (not_not.mp (Finset.mem_filter.mp hp₂).2))))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr rfl⟩, rfl⟩)
        (fun p hp ↦ by
          have he : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
          simp only [← he, isoSmallInd]; split_ifs <;> norm_num)
    rw [hdiag, add_comm]
  have h_off_bound : ∀ p ∈ P_off,
      ∫ ω, isoSmallInd n h p.1 ω * isoSmallInd n h p.2 ω ∂μ ≤
        ((paretoLaw α).real (Iic h)) ^ 2 * (1 - 2 * e1 + e1sq) ^ (n - 2) := by
    intro ⟨i, j⟩ hp
    have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    rw [integral_generalModelLaw n α f hf_symm hf_meas (hint_ZZ (i, j))]
    let Eij : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hiE : i ∉ Eij := fun h ↦ Finset.notMem_erase i _ (Finset.mem_erase.mp h).2
    have hjE : j ∉ Eij := Finset.notMem_erase j _
    have hcardEij : Eij.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.sub_sub]
    have hinner : ∀ w : Fin n → ℝ,
        (∫ G, isoSmallInd n h i (w, G) * isoSmallInd n h j (w, G)
          ∂SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sym2EdgeProb f hf_symm w)) ≤
          (if w i ≤ h then (1 : ℝ) else 0) * (if w j ≤ h then (1 : ℝ) else 0) *
            ∏ k ∈ Eij, (1 - (f (w i) (w k) : ℝ)) * (1 - (f (w j) (w k) : ℝ)) := by
      intro w; by_cases hwi : w i ≤ h <;> by_cases hwj : w j ≤ h
      · simp only [hwi, hwj, ↓reduceIte, one_mul]
        let S : Set (SimpleGraph (Fin n)) :=
          {G : SimpleGraph (Fin n) | degreeRV n i (w, G) = 0 ∧ degreeRV n j (w, G) = 0}
        rw [show (fun G : SimpleGraph (Fin n) ↦
              isoSmallInd n h i (w, G) * isoSmallInd n h j (w, G)) = S.indicator 1 by
            ext G; dsimp [isoSmallInd, S]
            by_cases hi : degreeRV n i (w, G) = 0 <;> by_cases hj : degreeRV n j (w, G) = 0 <;>
              simp [hwi, hwj, hi, hj],
          integral_indicator_one (Set.toFinite _).measurableSet]
        let B₁ := Eij.image (fun k ↦ s(i, k)); let B₂ := Eij.image (fun k ↦ s(j, k))
        have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
          exact (Sym2.eq_iff.mp heq).elim (fun h ↦ hij h.1.symm)
            fun h ↦ (Finset.mem_erase.mp hk₁).1 h.1.symm
        have hST : S ⊆ {G : SimpleGraph (Fin n) | ∀ e ∈ B₁ ∪ B₂, e ∉ G.edgeSet} :=
          fun G ⟨hi, hj⟩ e he hadj ↦ by
            rw [show degreeRV n i (w, G) = degreeRV n i (0, G) from rfl,
              degreeRV_eq_zero_iff_forall_not_adj] at hi
            rw [show degreeRV n j (w, G) = degreeRV n j (0, G) from rfl,
              degreeRV_eq_zero_iff_forall_not_adj] at hj
            rcases Finset.mem_union.mp he with h1 | h2
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1; exact hi k (fun h ↦ hiE (h ▸ hk)) hadj
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2; exact hj k (fun h ↦ hjE (h ▸ hk)) hadj
        refine (measureReal_mono hST (measure_ne_top _ _)).trans_eq ?_
        rw [inhomogeneousRandomMeasure_real_forall_notMem _ (B₁ ∪ B₂) fun _ he ↦
            (Finset.mem_union.mp he).elim (not_isDiag_image_mk i hiE _)
              (not_isDiag_image_mk j hjE _), Finset.prod_union hdisj,
          Finset.prod_image (fun k₁ hk₁ k₂ hk₂ heq ↦ injOn_sym2_mk i hiE hk₁ hk₂ heq),
          Finset.prod_image (fun k₁ hk₁ k₂ hk₂ heq ↦ injOn_sym2_mk j hjE hk₁ hk₂ heq),
          ← Finset.prod_mul_distrib]; rfl
      all_goals simp [isoSmallInd, hwi, hwj]
    let φ : Fin n → ℝ → ℝ := fun k x ↦
      if k = i ∨ k = j then (if x ≤ h then 1 else 0) else (1 - (f 1 x : ℝ)) ^ 2
    have hupper_ae : ∀ᵐ w ∂weightLaw n α,
        (if w i ≤ h then (1 : ℝ) else 0) * (if w j ≤ h then (1 : ℝ) else 0) *
            (∏ k ∈ Eij, (1 - (f (w i) (w k) : ℝ)) * (1 - (f (w j) (w k) : ℝ))) ≤
          ∏ k : Fin n, φ k (w k) := by
      filter_upwards [ae_forall_one_le_weightLaw n α] with w hw
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ φ k (w k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ φ k (w k)) hj_mem, ← mul_assoc]
      have hp : ∏ k ∈ Eij, φ k (w k) = ∏ k ∈ Eij, (1 - (f 1 (w k) : ℝ)) ^ 2 :=
        Finset.prod_congr rfl fun k hk ↦ by
          dsimp [φ]
          exact ite_eq_right (not_or.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            (Finset.mem_erase.mp hk).1⟩)
      simp only [φ, true_or, or_true, ↓reduceIte]; rw [hp]
      by_cases hwi : w i ≤ h <;> by_cases hwj : w j ≤ h
      · simp only [hwi, hwj, ↓reduceIte, one_mul]
        refine Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (sub_nonneg.mpr (f (w i) (w k)).2.2)
          (sub_nonneg.mpr (f (w j) (w k)).2.2)) fun k _ ↦ ?_
        rw [sq]
        exact mul_le_mul (sub_le_sub_left (monotone_apply_left hf_mono le_rfl (hw i) (hw k)) 1)
          (sub_le_sub_left (monotone_apply_left hf_mono le_rfl (hw j) (hw k)) 1)
          (sub_nonneg.mpr (f (w j) (w k)).2.2) (sub_nonneg.mpr (f 1 (w k)).2.2)
      all_goals simp [hwi, hwj]
    have hm_L : Measurable (fun w : Fin n → ℝ ↦
        ∫ G, isoSmallInd n h i (w, G) * isoSmallInd n h j (w, G)
          ∂generalGraphKernel n f hf_symm hf_meas w) :=
      (((measurable_isoSmallInd n h i).mul
        (measurable_isoSmallInd n h j)).stronglyMeasurable.integral_kernel_prod_right).measurable
    have hint_L : Integrable (fun w : Fin n → ℝ ↦
        ∫ G, isoSmallInd n h i (w, G) * isoSmallInd n h j (w, G)
          ∂SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sym2EdgeProb f hf_symm w))
        (weightLaw n α) :=
      integrable_of_unit _ hm_L fun w ↦
        ⟨integral_nonneg fun G ↦ mul_nonneg (isoSmallInd_bounds n h i (w, G)).1
            (isoSmallInd_bounds n h j (w, G)).1,
          (integral_mono Integrable.of_finite (integrable_const 1) fun G ↦
            (mul_le_of_le_one_left (isoSmallInd_bounds n h j (w, G)).1
              (isoSmallInd_bounds n h i (w, G)).2).trans
              (isoSmallInd_bounds n h j (w, G)).2).trans_eq (by simp)⟩
    have hint_R : Integrable (fun w : Fin n → ℝ ↦ ∏ k : Fin n, φ k (w k)) (weightLaw n α) :=
      integrable_weightLaw_prod_unit α φ
        (fun k ↦ by
          by_cases hk : k = i ∨ k = j <;> simp only [φ, hk, ↓reduceIte]
          · exact Measurable.ite measurableSet_Iic measurable_const measurable_const
          · exact (measurable_const.sub (measurable_general_edge_right f hf_meas 1)).pow_const 2)
        (fun k x ↦ by
          by_cases hk : k = i ∨ k = j
          · simp [φ, hk]; split_ifs <;> norm_num
          · simp only [φ, hk, ↓reduceIte]
            exact ⟨sq_nonneg _, pow_le_one₀ (sub_nonneg.mpr (f 1 x).2.2)
              (sub_le_self 1 (f 1 x).2.1)⟩)
    have heval_R : (∫ w, ∏ k : Fin n, φ k (w k) ∂weightLaw n α) =
        ((paretoLaw α).real (Iic h)) ^ 2 * (1 - 2 * e1 + e1sq) ^ (n - 2) := by
      rw [weightLaw_def, integral_fintype_prod_eq_prod (f := φ),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ x, φ k x ∂paretoLaw α) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ ∫ x, φ k x ∂paretoLaw α)
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc,
        show (∫ x, φ i x ∂paretoLaw α) = (paretoLaw α).real (Iic h) by
          simpa [φ] using integral_ite_le_paretoLaw α h,
        show (∫ x, φ j x ∂paretoLaw α) = (paretoLaw α).real (Iic h) by
          simpa [φ] using integral_ite_le_paretoLaw α h, ← sq,
        Finset.prod_congr rfl fun k hk ↦ by
          simp only [φ, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            (Finset.mem_erase.mp hk).1, or_self, ↓reduceIte]
          exact integral_one_sub_sq_general α f hf_meas,
        Finset.prod_const, hcardEij]
    exact (integral_mono_ae hint_L hint_R (hupper_ae.mono fun w hw ↦ (hinner w).trans hw)).trans_eq
      heval_R
  have hint_all := isolatedSmallCount_integrable_and_sq n α h f hf_symm hf_meas
  have hcard_le : (P_off.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n)) (fun p ↦ p.1 ≠ p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    simpa [Nat.cast_mul, sq] using (show (P_off.card : ℝ) ≤ ((n * n : ℕ) : ℝ) by exact_mod_cast h1)
  have h0 : 0 ≤ 1 - 2 * e1 + e1sq := by
    rw [← integral_one_sub_sq_general α f hf_meas]; exact integral_nonneg fun x ↦ sq_nonneg _
  calc ∫ ω, (isolatedSmallCount n h ω : ℝ) ^ 2 ∂μ
      = (∫ ω, (isolatedSmallCount n h ω : ℝ) ∂μ) +
          ∑ p ∈ P_off, ∫ ω, isoSmallInd n h p.1 ω * isoSmallInd n h p.2 ω ∂μ := by
        rw [← integral_finsetSum _ fun p _ ↦ hint_ZZ p,
          ← integral_add hint_all.1 (integrable_finsetSum _ fun p _ ↦ hint_ZZ p)]
        exact integral_congr_ae (ae_of_all _ hsq_decomp)
    _ ≤ (∫ ω, (isolatedSmallCount n h ω : ℝ) ∂μ) +
          (P_off.card : ℝ) * (((paretoLaw α).real (Iic h)) ^ 2 *
            (1 - 2 * e1 + e1sq) ^ (n - 2)) := by
        gcongr
        exact (Finset.sum_le_sum h_off_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (∫ ω, (isolatedSmallCount n h ω : ℝ) ∂μ) +
          (n : ℝ) ^ 2 * ((paretoLaw α).real (Iic h)) ^ 2 * (1 - 2 * e1 + e1sq) ^ (n - 2) := by
        nlinarith [mul_nonneg (sq_nonneg ((paretoLaw α).real (Iic h))) (pow_nonneg h0 (n - 2))]

private lemma tendsto_eh_zero_of_monotone {α : ℝ}
    (f : ℕ → ℝ → ℝ → unitInterval)
    (hf_mono : ∀ n, MonotoneOn (Function.uncurry (f n)) (Ici (1 : ℝ) ×ˢ Ici (1 : ℝ)))
    (hf_meas : ∀ n, Measurable (Function.uncurry (f n)))
    (hf_lim : ∀ x ≥ (1 : ℝ), ∀ y ≥ (1 : ℝ), Tendsto (fun n ↦ (f n x y : ℝ)) atTop (nhds 0))
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n in atTop, 0 < g n) (hg_lim : Tendsto g atTop (nhds 0)) :
    Tendsto (fun n ↦ ∫ y, (f n (1 + g n) y : ℝ) ∂paretoLaw α) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ y, (f n 1 y : ℝ) ∂paretoLaw α) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ y, (f n 1 y : ℝ) ^ 2 ∂paretoLaw α) atTop (nhds 0) := by
  have h2_lim : Tendsto (fun n ↦ ∫ y, (f n 2 y : ℝ) ∂paretoLaw α) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ _y, (0 : ℝ) ∂paretoLaw α by simp]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_general_edge_right (f n) (hf_meas n) 2).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (f n 2 y).2.1]; exact (f n 2 y).2.2)
      (by filter_upwards [ae_one_le_paretoLaw α] with y hy; exact hf_lim 2 (by norm_num) y hy)
  have heh_lim : Tendsto (fun n ↦ ∫ y, (f n (1 + g n) y : ℝ) ∂paretoLaw α) atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun y ↦ (f n _ y).2.1)
      (by filter_upwards [hg_pos, hg_lim.eventually (gt_mem_nhds zero_lt_one)] with n hgn hg1
          refine integral_mono_ae (integrable_general_edge_right α (f n) (hf_meas n) (1 + g n))
            (integrable_general_edge_right α (f n) (hf_meas n) 2) ?_
          filter_upwards [ae_one_le_paretoLaw α] with y hy
          exact monotone_apply_left (hf_mono n) (by linarith) (by linarith [hg1]) hy) h2_lim
  have he1_lim : Tendsto (fun n ↦ ∫ y, (f n 1 y : ℝ) ∂paretoLaw α) atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun y ↦ (f n 1 y).2.1)
      (by filter_upwards [hg_pos] with n _
          refine integral_mono_ae (integrable_general_edge_right α (f n) (hf_meas n) 1)
            (integrable_general_edge_right α (f n) (hf_meas n) (1 + g n)) ?_
          filter_upwards [ae_one_le_paretoLaw α] with y hy
          exact monotone_apply_left (hf_mono n) le_rfl (by linarith) hy) heh_lim
  exact ⟨heh_lim, he1_lim,
    squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun y ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ integral_mono
        (integrable_sq_general_edge_right α (f n) (hf_meas n) 1)
        (integrable_general_edge_right α (f n) (hf_meas n) 1) fun y ↦ by
        rw [sq]; exact mul_le_of_le_one_right (f n 1 y).2.1 (f n 1 y).2.2) he1_lim⟩

private lemma paretoLaw_real_Iic_pos {α x : ℝ} (hα : 0 < α) (hx : 1 < x) :
    0 < (paretoLaw α).real (Iic x) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, paretoLaw_real_Ioi hα hx.le]
  linarith [Real.rpow_lt_one_of_one_lt_of_neg hx (neg_lt_zero.mpr hα)]

/-- Under symmetric measurable kernels `f n`, if $\alpha > 0$, $g_n > 0$ eventually, $g_n \to 0$,
and $g_n n \to \infty$, then the small-weight vertex set $\mathcal{S}_{1 + g_n}$ is nonempty with
high probability. -/
theorem tendsto_smallVertices_nonempty {α : ℝ} (hα : 0 < α)
    (f : ℕ → ℝ → ℝ → unitInterval)
    (hf_symm : ∀ n x y, f n x y = f n y x)
    (hf_meas : ∀ n, Measurable (Function.uncurry (f n)))
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n in atTop, 0 < g n) (hg_lim : Tendsto g atTop (nhds 0))
    (hg_mul : Tendsto (fun n : ℕ ↦ g n * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (generalModelLaw n α (f n) (hf_symm n) (hf_meas n)).real
      {ω : SampleSpace n | (smallVertices n (1 + g n) ω).Nonempty}) atTop (nhds 1) := by
  have hlog_slope : Tendsto (fun n : ℕ ↦ Real.log (1 + g n) / g n) atTop (nhds 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    have hnhds : Tendsto g atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hg_lim, hg_pos.mono fun _ h ↦ h.ne'⟩
    refine (hd.tendsto_slope_zero.comp hnhds).congr' ?_
    filter_upwards with n
    simp [div_eq_inv_mul]
  have hempty : Tendsto (fun n : ℕ ↦ (generalModelLaw n α (f n) (hf_symm n) (hf_meas n)).real
      {ω : SampleSpace n | ¬ (smallVertices n (1 + g n) ω).Nonempty}) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hg_mul.const_mul_atTop (half_pos hα))))
    filter_upwards [hg_pos, hlog_slope.eventually (lt_mem_nhds one_half_lt_one)] with n hgn hsl
    have hf_fst :
        (generalModelLaw n α (f n) (hf_symm n) (hf_meas n)).map Prod.fst = weightLaw n α := by
      rw [generalModelLaw_def]; exact Measure.fst_compProd _ _
    have hset : {ω : SampleSpace n | ¬ (smallVertices n (1 + g n) ω).Nonempty} =
        Prod.fst ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Ioi (1 + g n)) := by
      ext ω; simp [Finset.Nonempty]
    rw [hset, ← map_measureReal_apply measurable_fst
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
      hf_fst, weightLaw_def, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, paretoLaw_real_Ioi hα (by linarith),
      Real.rpow_def_of_pos (by linarith : 0 < 1 + g n), ← Real.exp_nat_mul]
    dsimp only [Function.comp_apply]
    refine Real.exp_le_exp.mpr ?_
    have hge : g n / 2 ≤ Real.log (1 + g n) := by
      have := (lt_div_iff₀ hgn).mp hsl; linarith
    have hmul := mul_le_mul_of_nonneg_left hge (mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n))
    linarith [show α * (n : ℝ) * (g n / 2) = α / 2 * (g n * (n : ℝ)) by ring,
      show α * (n : ℝ) * Real.log (1 + g n) = (n : ℝ) * (Real.log (1 + g n) * α) by ring]
  have hcompl : ∀ n : ℕ, (generalModelLaw n α (f n) (hf_symm n) (hf_meas n)).real
      {ω : SampleSpace n | (smallVertices n (1 + g n) ω).Nonempty} =
      1 - (generalModelLaw n α (f n) (hf_symm n) (hf_meas n)).real
        {ω : SampleSpace n | ¬ (smallVertices n (1 + g n) ω).Nonempty} := fun n ↦ by
    have hm : MeasurableSet {ω : SampleSpace n | ¬ (smallVertices n (1 + g n) ω).Nonempty} := by
      rw [show {ω : SampleSpace n | ¬ (smallVertices n (1 + g n) ω).Nonempty} =
          ⋂ i : Fin n, {ω | 1 + g n < ω.1 i} by ext ω; simp [Finset.Nonempty]]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)
    rw [show {ω : SampleSpace n | (smallVertices n (1 + g n) ω).Nonempty} =
        ({ω : SampleSpace n | ¬ (smallVertices n (1 + g n) ω).Nonempty})ᶜ by
          ext ω; exact not_not.symm,
      measureReal_compl hm, probReal_univ]
  simp_rw [hcompl]; simpa using tendsto_const_nhds.sub hempty

private lemma dustPhi_exp_bound {n : ℕ} (hn2 : 2 ≤ n) {e1 e1sq eh : ℝ}
    (h1eh : 0 < 1 - eh) (hden : 0 < 1 - 2 * e1 + e1sq) :
    (1 - 2 * e1 + e1sq) ^ (n - 2) / (1 - eh) ^ (2 * (n - 1)) ≤
      ((1 - eh) ^ 2 / (1 - 2 * e1 + e1sq) ^ 2) *
        Real.exp ((n : ℝ) * (-2 * e1 + e1sq + 2 * eh / (1 - eh))) := by
  set den := 1 - 2 * e1 + e1sq
  have hrew : den ^ (n - 2) / (1 - eh) ^ (2 * (n - 1)) =
      ((1 - eh) ^ 2 / den ^ 2) * (den ^ n / (1 - eh) ^ (2 * n)) := by
    have h1 : den ^ n = den ^ (n - 2) * den ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hn2]
    have h2 : (1 - eh) ^ (2 * n) = (1 - eh) ^ (2 * (n - 1)) * (1 - eh) ^ 2 := by
      rw [← pow_add, show 2 * (n - 1) + 2 = 2 * n by omega]
    rw [h1, h2]; field_simp [hden.ne', h1eh.ne']
  have hexp1 : den ^ n ≤ Real.exp ((n : ℝ) * (-2 * e1 + e1sq)) := by
    calc den ^ n ≤ (Real.exp (-2 * e1 + e1sq)) ^ n :=
          pow_le_pow_left₀ hden.le (by linarith [Real.add_one_le_exp (-2 * e1 + e1sq)]) n
      _ = Real.exp ((n : ℝ) * (-2 * e1 + e1sq)) := by rw [← Real.exp_nat_mul]
  have hexp2 : ((1 - eh) ^ (2 * n))⁻¹ ≤ Real.exp ((n : ℝ) * (2 * eh / (1 - eh))) := by
    have hinv : (1 - eh)⁻¹ ≤ Real.exp (eh / (1 - eh)) := by
      rw [show (1 - eh)⁻¹ = eh / (1 - eh) + 1 by field_simp [h1eh.ne']; ring]
      exact Real.add_one_le_exp _
    calc ((1 - eh) ^ (2 * n))⁻¹ = ((1 - eh)⁻¹) ^ (2 * n) := by rw [inv_pow]
      _ ≤ (Real.exp (eh / (1 - eh))) ^ (2 * n) := pow_le_pow_left₀ (by positivity) hinv _
      _ = Real.exp ((n : ℝ) * (2 * eh / (1 - eh))) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_eq_mul_inv]
  calc den ^ n * ((1 - eh) ^ (2 * n))⁻¹
      ≤ Real.exp ((n : ℝ) * (-2 * e1 + e1sq)) * Real.exp ((n : ℝ) * (2 * eh / (1 - eh))) :=
        mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * (-2 * e1 + e1sq + 2 * eh / (1 - eh))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- General second-moment ratio bound for $\mathcal{I}_h$ under symmetric, nondecreasing kernels
$f_n \to 0$ on $[1, \infty)^2$ and cutoff $h(n) = 1 + g(n)$ with $g(n) \to 0^+$. -/
theorem exists_second_moment_ratio_isolatedSmallCount_le {α : ℝ} (hα : 0 < α)
    (f : ℕ → ℝ → ℝ → unitInterval)
    (hf_symm : ∀ n x y, f n x y = f n y x)
    (hf_mono : ∀ n, MonotoneOn (Function.uncurry (f n)) (Ici (1 : ℝ) ×ˢ Ici (1 : ℝ)))
    (hf_meas : ∀ n, Measurable (Function.uncurry (f n)))
    (hf_lim : ∀ x ≥ (1 : ℝ), ∀ y ≥ (1 : ℝ), Tendsto (fun n ↦ (f n x y : ℝ)) atTop (nhds 0))
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n in atTop, 0 < g n) (hg_lim : Tendsto g atTop (nhds 0)) :
    let h : ℕ → ℝ := fun n ↦ 1 + g n
    (∀ᶠ n in atTop, 0 < ∫ ω, (isolatedSmallCount n (h n) ω : ℝ)
      ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        (∫ ω, (isolatedSmallCount n (h n) ω : ℝ) ^ 2
          ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)) /
        (∫ ω, (isolatedSmallCount n (h n) ω : ℝ)
          ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)) ^ 2 ≤
          1 / (∫ ω, (isolatedSmallCount n (h n) ω : ℝ)
            ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)) +
          (1 + r n) * Real.exp (dustPhi α f h n) := by
  intro h
  obtain ⟨heh_lim, he1_lim, he1sq_lim⟩ :=
    tendsto_eh_zero_of_monotone (α := α) f hf_mono hf_meas hf_lim hg_pos hg_lim
  let e1 : ℕ → ℝ := fun n ↦ ∫ y, (f n 1 y : ℝ) ∂paretoLaw α
  let e1sq : ℕ → ℝ := fun n ↦ ∫ y, (f n 1 y : ℝ) ^ 2 ∂paretoLaw α
  let eh : ℕ → ℝ := fun n ↦ ∫ y, (f n (h n) y : ℝ) ∂paretoLaw α
  let den : ℕ → ℝ := fun n ↦ 1 - 2 * e1 n + e1sq n
  have hden_lim : Tendsto den atTop (nhds 1) := by
    simpa [den] using (tendsto_const_nhds.sub (he1_lim.const_mul 2)).add he1sq_lim
  have h1eh_lim : Tendsto (fun n ↦ 1 - eh n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub heh_lim
  have hpos_M : ∀ᶠ n in atTop, 0 < ∫ ω, (isolatedSmallCount n (h n) ω : ℝ)
      ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n) := by
    filter_upwards [hg_pos, h1eh_lim.eventually (lt_mem_nhds zero_lt_one),
      eventually_ge_atTop (1 : ℕ)] with n hgn h1eh hn1
    have hge := integral_isolatedSmallCount_ge (n := n) (α := α) (h := h n)
      (f n) (hf_symm n) (hf_mono n) (hf_meas n)
    exact (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega))
      (paretoLaw_real_Iic_pos hα (by linarith [hgn] : 1 < h n))) (pow_pos h1eh _)).trans_le hge
  refine ⟨hpos_M, fun n ↦ (1 - eh n) ^ 2 / (den n) ^ 2 - 1, ?_, ?_⟩
  · simpa using ((h1eh_lim.pow 2).div (hden_lim.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [hg_pos, hpos_M, h1eh_lim.eventually (lt_mem_nhds zero_lt_one),
      hden_lim.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop (2 : ℕ)]
      with n hgn hMn h1eh hden_pos hn2
    set M := ∫ ω, (isolatedSmallCount n (h n) ω : ℝ)
      ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)
    set M₂ := ∫ ω, (isolatedSmallCount n (h n) ω : ℝ) ^ 2
      ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)
    have hp_pos := paretoLaw_real_Iic_pos hα (by linarith [hgn] : 1 < h n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge := integral_isolatedSmallCount_ge (n := n) (α := α) (h := h n)
      (f n) (hf_symm n) (hf_mono n) (hf_meas n)
    have hM2_le := integral_sq_isolatedSmallCount_le (n := n) (α := α) (h := h n)
      (f n) (hf_symm n) (hf_mono n) (hf_meas n)
    have hlow_pos : 0 < (n : ℝ) * (paretoLaw α).real (Iic (h n)) * (1 - eh n) ^ (n - 1) :=
      mul_pos (mul_pos hn_pos hp_pos) (pow_pos h1eh _)
    have hfrac : M₂ / M ^ 2 ≤ 1 / M + (den n) ^ (n - 2) / (1 - eh n) ^ (2 * (n - 1)) := by
      have h1 : M₂ / M ^ 2 ≤ 1 / M +
          ((n : ℝ) ^ 2 * ((paretoLaw α).real (Iic (h n))) ^ 2 * (den n) ^ (n - 2)) / M ^ 2 := by
        calc M₂ / M ^ 2
            ≤ (M + (n : ℝ) ^ 2 * ((paretoLaw α).real (Iic (h n))) ^ 2 * (den n) ^ (n - 2)) /
                M ^ 2 := div_le_div_of_nonneg_right hM2_le (sq_nonneg _)
          _ = 1 / M + _ := by rw [add_div]; congr 1; field_simp [hMn.ne']
      refine h1.trans (add_le_add_right ((div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hden_pos.le _))
        (sq_pos_of_pos hlow_pos) (pow_le_pow_left₀ hlow_pos.le hM_ge 2)).trans_eq ?_) _)
      rw [mul_pow, mul_pow, ← pow_mul (1 - eh n) (n - 1) 2, mul_comm (n - 1) 2]
      field_simp [hn_pos.ne', hp_pos.ne', h1eh.ne']
    rw [show 1 + ((1 - eh n) ^ 2 / (den n) ^ 2 - 1) = (1 - eh n) ^ 2 / (den n) ^ 2 by ring,
      dustPhi_def]
    exact hfrac.trans (add_le_add_right (dustPhi_exp_bound hn2 h1eh hden_pos) _)

/-- Under symmetric, nondecreasing kernels $f_n \to 0$ on $[1, \infty)^2$ and cutoff
$h(n) = 1 + g(n)$ with $g(n) \to 0^+$, if $\alpha > 0$, $\mathbb{E}[\mathcal{I}_h] \to \infty$,
and $\phi_n \to 0$, then $\mathbb{P}(\mathcal{I}_h \ge 1) \to 1$. -/
theorem tendsto_isolatedSmallCount_pos_of_dustPhi {α : ℝ} (hα : 0 < α)
    (f : ℕ → ℝ → ℝ → unitInterval)
    (hf_symm : ∀ n x y, f n x y = f n y x)
    (hf_mono : ∀ n, MonotoneOn (Function.uncurry (f n)) (Ici (1 : ℝ) ×ˢ Ici (1 : ℝ)))
    (hf_meas : ∀ n, Measurable (Function.uncurry (f n)))
    (hf_lim : ∀ x ≥ (1 : ℝ), ∀ y ≥ (1 : ℝ), Tendsto (fun n ↦ (f n x y : ℝ)) atTop (nhds 0))
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n in atTop, 0 < g n) (hg_lim : Tendsto g atTop (nhds 0))
    (hE_lim : Tendsto (fun n ↦ ∫ ω, (isolatedSmallCount n (1 + g n) ω : ℝ)
      ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)) atTop atTop)
    (hphi_lim : Tendsto (dustPhi α f (fun n ↦ 1 + g n)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (generalModelLaw n α (f n) (hf_symm n) (hf_meas n)).real
      {ω : SampleSpace n | 1 ≤ isolatedSmallCount n (1 + g n) ω}) atTop (nhds 1) := by
  let h : ℕ → ℝ := fun n ↦ 1 + g n
  obtain ⟨hpos_M, r, hr_lim, hr_bound⟩ := exists_second_moment_ratio_isolatedSmallCount_le
    hα f hf_symm hf_mono hf_meas hf_lim hg_pos hg_lim
  let U : ℕ → ℝ := fun n ↦ 1 / (∫ ω, (isolatedSmallCount n (h n) ω : ℝ)
      ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n)) + (1 + r n) * Real.exp (dustPhi α f h n)
  have hU_lim : Tendsto U atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (∫ ω, (isolatedSmallCount n (h n) ω : ℝ)
        ∂generalModelLaw n α (f n) (hf_symm n) (hf_meas n))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hE_lim
    have h2 : Tendsto (fun n ↦ (1 + r n) * Real.exp (dustPhi α f h n)) atTop
        (nhds ((1 + 0) * Real.exp 0)) :=
      (tendsto_const_nhds.add hr_lim).mul (Real.continuous_exp.tendsto 0 |>.comp hphi_lim)
    simpa [U] using hinv.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hU_lim.inv₀ one_ne_zero)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hpos_M, hr_bound, hU_lim.eventually (lt_mem_nhds zero_lt_one)]
    with n hMn hrat hUpos
  set μ := generalModelLaw n α (f n) (hf_symm n) (hf_meas n)
  set Z : SampleSpace n → ℝ := fun ω ↦ (isolatedSmallCount n (h n) ω : ℝ)
  have hLp := (isolatedSmallCount_integrable_and_sq n α (h n) (f n) (hf_symm n) (hf_meas n)).2.2
  have hpz := ProbabilityTheory.paley_zygmund_pos hLp (ae_of_all _ fun ω ↦ Nat.cast_nonneg _) hMn
  rw [show {ω : SampleSpace n | 0 < Z ω} = {ω : SampleSpace n | 1 ≤ isolatedSmallCount n (h n) ω}
      by ext ω; simp [Z, Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero]] at hpz
  have hM2_pos : 0 < ∫ ω, Z ω ^ 2 ∂μ := ProbabilityTheory.integral_sq_pos_of_integral_pos hLp hMn
  have hrat_inv : (U n)⁻¹ ≤ (∫ ω, Z ω ∂μ) ^ 2 / ∫ ω, Z ω ^ 2 ∂μ := by
    rw [show (∫ ω, Z ω ∂μ) ^ 2 / ∫ ω, Z ω ^ 2 ∂μ =
        ((∫ ω, Z ω ^ 2 ∂μ) / (∫ ω, Z ω ∂μ) ^ 2)⁻¹ by field_simp [hM2_pos.ne', hMn.ne']]
    exact (inv_le_inv₀ hUpos (div_pos hM2_pos (sq_pos_of_pos hMn))).mpr hrat
  exact hrat_inv.trans hpz

/-! ### 2. Conditional edge-probability moments -/

/-- Explicit conditional $m$-th moment $\mathbb{E}_x[p_{12}^m]$ for $\alpha > 0$, $\varepsilon > 0$,
$x \ge 1$, and $m > 0$:
- if $1 < \varepsilon x$, then $\mathbb{E}_x[p_{12}^m] = 1$;
- if $\varepsilon x \le 1$ and $\alpha \neq m$, then
  $\mathbb{E}_x[p_{12}^m] = \frac{m}{m - \alpha}(\varepsilon x)^\alpha +
    \frac{\alpha}{\alpha - m}(\varepsilon x)^m$;
- if $\varepsilon x \le 1$ and $\alpha = m$, then
  $\mathbb{E}_x[p_{12}^m] = -(\varepsilon x)^m \ln((\varepsilon x)^m) + (\varepsilon x)^m$. -/
theorem integral_rpow_edgeProbUnit_paretoLaw {α ε x m : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hx : 1 ≤ x) (hm : 0 < m) :
    ∫ y, (edgeProbUnit ε x y : ℝ) ^ m ∂paretoLaw α =
      if 1 < ε * x then 1
      else if α = m then -((ε * x) ^ m) * Real.log ((ε * x) ^ m) + (ε * x) ^ m
      else (m / (m - α)) * (ε * x) ^ α + (α / (α - m)) * (ε * x) ^ m := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [← condEdgeProbMoment_def, condEdgeProbMoment_eq hα hε hx0 hm]
  by_cases hgt : 1 < ε * x
  · have hn : ¬ x ≤ 1 / ε := fun h ↦ hgt.not_ge ((le_div_iff₀' hε).mp h)
    rw [ite_eq_left hgt, ite_eq_right hn]
  · have hle : x ≤ 1 / ε := (le_div_iff₀' hε).mpr (not_lt.mp hgt)
    rw [ite_eq_right hgt, ite_eq_left hle]
    by_cases hαm : α = m
    · rw [ite_eq_left hαm, ite_eq_right (not_not.mpr hαm)]
    · rw [ite_eq_right hαm, ite_eq_left hαm]

/-- Conditional expectation $\mathbb{E}_x[p_{12}]$ for $\alpha > 0$, $\varepsilon > 0$, and
$x \ge 1$. -/
theorem integral_edgeProbUnit_paretoLaw {α ε x : ℝ} (hα : 0 < α) (hε : 0 < ε) (hx : 1 ≤ x) :
    ∫ y, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α =
      if 1 < ε * x then 1
      else if α = 1 then -(ε * x) * Real.log (ε * x) + ε * x
      else (1 / (1 - α)) * (ε * x) ^ α + (α / (α - 1)) * (ε * x) := by
  simpa [Real.rpow_one] using integral_rpow_edgeProbUnit_paretoLaw hα hε hx zero_lt_one

/-- Conditional second moment $\mathbb{E}_x[p_{12}^2]$ for $\alpha > 0$, $\varepsilon > 0$, and
$x \ge 1$. -/
theorem integral_sq_edgeProbUnit_paretoLaw {α ε x : ℝ} (hα : 0 < α) (hε : 0 < ε) (hx : 1 ≤ x) :
    ∫ y, (edgeProbUnit ε x y : ℝ) ^ 2 ∂paretoLaw α =
      if 1 < ε * x then 1
      else if α = 2 then -((ε * x) ^ 2) * Real.log ((ε * x) ^ 2) + (ε * x) ^ 2
      else (2 / (2 - α)) * (ε * x) ^ α + (α / (α - 2)) * (ε * x) ^ 2 := by
  simpa [Real.rpow_two] using
    integral_rpow_edgeProbUnit_paretoLaw hα hε hx (by norm_num : (0 : ℝ) < 2)

/-! ### 3. Asymptotics of $\phi_n$ -/

private lemma tendsto_inv_log_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_one_add_inv_log_one :
    Tendsto (fun n : ℕ ↦ 1 + (Real.log (n : ℝ))⁻¹) atTop (nhds 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_log_zero

private lemma tendsto_rpow_one_add_inv_log (r : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + (Real.log (n : ℝ))⁻¹) ^ r) atTop (nhds 1) := by
  simpa [Function.comp_def] using
    ((Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto).comp
      tendsto_one_add_inv_log_one

private lemma tendsto_rpow_one_add_inv_log_sub_div (r : ℝ) :
    Tendsto (fun n : ℕ ↦ ((1 + (Real.log (n : ℝ))⁻¹) ^ r - 1) / (Real.log (n : ℝ))⁻¹)
      atTop (nhds r) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)) (p := r)
  have hnhds : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_log_zero, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact inv_ne_zero (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  refine (hderiv.tendsto_slope_zero.comp hnhds).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp only [Function.comp_def, zero_add, smul_eq_mul, div_eq_inv_mul, add_zero, Real.one_rpow]

/-- Monotonicity of `Function.uncurry (edgeProbUnit ε)` on $[1, \infty) \times [1, \infty)$. -/
theorem edgeProbUnit_monotoneOn (ε : ℝ) :
    MonotoneOn (Function.uncurry (edgeProbUnit ε)) (Ici (1 : ℝ) ×ˢ Ici (1 : ℝ)) := by
  intro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ hle
  change (edgeProbUnit ε x₁ y₁ : ℝ) ≤ (edgeProbUnit ε x₂ y₂ : ℝ)
  rcases le_or_gt 0 ε with hε | hε
  · rw [coe_edgeProbUnit_of_nonneg hε (zero_le_one.trans hx₁.1) (zero_le_one.trans hx₁.2),
      coe_edgeProbUnit_of_nonneg hε (zero_le_one.trans hx₂.1) (zero_le_one.trans hx₂.2)]
    exact min_le_min_right 1 (mul_le_mul (mul_le_mul_of_nonneg_left hle.1 hε) hle.2
      (zero_le_one.trans hx₁.2) (mul_nonneg hε (zero_le_one.trans hx₂.1)))
  · have h1 : ε * x₁ * y₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hε.le (zero_le_one.trans hx₁.1)) (zero_le_one.trans hx₁.2)
    have h2 : ε * x₂ * y₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hε.le (zero_le_one.trans hx₂.1)) (zero_le_one.trans hx₂.2)
    rw [coe_edgeProbUnit, coe_edgeProbUnit,
      max_eq_left (min_le_of_left_le h1), max_eq_left (min_le_of_left_le h2)]

/-- Whenever $\varepsilon_n \to 0$, the conditional edge-probability expectation at
$h(n) = 1 + (\ln n)^{-1}$ tends to $0$. -/
theorem tendsto_eh_edgeProbUnit_zero {α : ℝ} {ε : ℕ → ℝ}
    (hε_lim : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n ↦ ∫ y, (edgeProbUnit (ε n) (1 + (Real.log (n : ℝ))⁻¹) y : ℝ) ∂paretoLaw α)
      atTop (nhds 0) :=
  (tendsto_eh_zero_of_monotone (α := α) (fun n ↦ edgeProbUnit (ε n))
    (fun n ↦ edgeProbUnit_monotoneOn (ε n)) (fun n ↦ measurable_uncurry_edgeProbUnit (ε n))
    (fun x _ y _ ↦ by
      have h0 : Tendsto (fun n ↦ ε n * x * y) atTop (nhds 0) := by
        simpa using (hε_lim.mul_const x).mul_const y
      have hc : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min t 1)) :=
        continuous_const.max (continuous_id.min continuous_const)
      simp_rw [coe_edgeProbUnit]
      simpa [Function.comp_def] using (hc.tendsto 0).comp h0)
    (by filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
        exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
    tendsto_inv_log_zero).1

/-- For $0 < \alpha < 1$, $\varepsilon_n > 0$ eventually, and $\varepsilon_n \to 0$,
$\phi_n / \left(\frac{2}{2 - \alpha} \varepsilon_n^\alpha n\right) \to 1$ at
$h(n) = 1 + (\ln n)^{-1}$. -/
theorem tendsto_dustPhi_div_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (nhds 0)) :
    let h : ℕ → ℝ := fun n ↦ 1 + (Real.log (n : ℝ))⁻¹
    Tendsto (fun n : ℕ ↦ dustPhi α (fun n ↦ edgeProbUnit (ε n)) h n /
        ((2 / (2 - α)) * (ε n) ^ α * (n : ℝ))) atTop (nhds 1) := by
  intro h
  have hh_lim := tendsto_one_add_inv_log_one
  have heps_1a : Tendsto (fun n ↦ (ε n) ^ (1 - α)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hα1).ne'] using
      ((Real.continuous_rpow_const (sub_nonneg.mpr hα1.le)).tendsto 0).comp hε_lim
  have heps_2a : Tendsto (fun n ↦ (ε n) ^ (2 - α)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.zero_rpow (by linarith : (2 - α) ≠ 0)] using
      ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 - α)).tendsto 0).comp hε_lim
  have heh_full := tendsto_eh_edgeProbUnit_zero (α := α) hε_lim
  let g1 : ℕ → ℝ := fun n ↦ 1 / (1 - α) + (α / (α - 1)) * (ε n) ^ (1 - α)
  let g2 : ℕ → ℝ := fun n ↦ 2 / (2 - α) + (α / (α - 2)) * (ε n) ^ (2 - α)
  let gh : ℕ → ℝ := fun n ↦ (1 / (1 - α)) * (h n) ^ α + (α / (α - 1)) * (ε n) ^ (1 - α) * h n
  have hg1 : Tendsto g1 atTop (nhds (1 / (1 - α))) := by
    simpa [g1] using (tendsto_const_nhds (x := 1 / (1 - α))).add
      ((tendsto_const_nhds (x := α / (α - 1))).mul heps_1a)
  have hg2 : Tendsto g2 atTop (nhds (2 / (2 - α))) := by
    simpa [g2] using (tendsto_const_nhds (x := 2 / (2 - α))).add
      ((tendsto_const_nhds (x := α / (α - 2))).mul heps_2a)
  have hgh : Tendsto gh atTop (nhds (1 / (1 - α))) := by
    have ha : Tendsto (fun n ↦ (1 / (1 - α)) * (h n) ^ α) atTop (nhds (1 / (1 - α))) := by
      simpa using (tendsto_const_nhds (x := 1 / (1 - α))).mul (tendsto_rpow_one_add_inv_log α)
    have hb : Tendsto (fun n ↦ (α / (α - 1)) * (ε n) ^ (1 - α) * h n) atTop (nhds 0) := by
      simpa [h] using ((tendsto_const_nhds (x := α / (α - 1))).mul heps_1a).mul hh_lim
    simpa [gh] using ha.add hb
  have hrhs_lim : Tendsto (fun n : ℕ ↦ ((2 - α) / 2) * (-2 * g1 n + g2 n +
      2 * gh n / (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α))) atTop (nhds 1) := by
    have h2a : 2 - α ≠ 0 := by linarith
    have h1a : 1 - α ≠ 0 := by linarith
    have hdiv := ((tendsto_const_nhds (x := (2 : ℝ))).mul hgh).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_full) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have htot := (tendsto_const_nhds (x := (2 - α) / 2)).mul
      ((((tendsto_const_nhds (x := (-2 : ℝ))).mul hg1).add hg2).add hdiv)
    have hres : ((2 - α) / 2) * (-2 * (1 / (1 - α)) + 2 / (2 - α) +
        2 * (1 / (1 - α)) / (1 - 0)) = 1 := by field_simp [h2a, h1a]; ring
    rw [hres] at htot; exact htot
  refine hrhs_lim.congr' ?_
  filter_upwards [hε_pos,
    (hε_lim.mul hh_lim).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) * 1 < 1)),
    ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_full).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0)),
    eventually_ge_atTop (2 : ℕ)] with n hεn heh1 h1eh hn2
  have hh1 : 1 ≤ h n := by
    have : 0 ≤ (Real.log (n : ℝ))⁻¹ :=
      inv_nonneg.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    linarith
  have he1_le : ε n * 1 ≤ 1 := by nlinarith
  have he1_eq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ∂paretoLaw α = (ε n) ^ α * g1 n := by
    rw [integral_edgeProbUnit_paretoLaw hα0 hεn le_rfl,
      ite_eq_right (not_lt.mpr he1_le), ite_eq_right hα1.ne, mul_one]
    have hpow : ε n = (ε n) ^ α * (ε n) ^ (1 - α) := by rw [← Real.rpow_add hεn]; simp
    dsimp only [g1]; conv_lhs => rhs; rw [hpow]
    ring
  have heh_eq : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α = (ε n) ^ α * gh n := by
    rw [integral_edgeProbUnit_paretoLaw hα0 hεn hh1,
      ite_eq_right (not_lt.mpr heh1.le), ite_eq_right hα1.ne,
      Real.mul_rpow hεn.le (zero_le_one.trans hh1)]
    have hpow : ε n = (ε n) ^ α * (ε n) ^ (1 - α) := by rw [← Real.rpow_add hεn]; simp
    dsimp only [gh]
    rw [show ε n * h n = (ε n) ^ α * ((ε n) ^ (1 - α) * h n) by rw [← mul_assoc, ← hpow]]
    ring
  have he1sq_eq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw α = (ε n) ^ α * g2 n := by
    rw [integral_sq_edgeProbUnit_paretoLaw hα0 hεn le_rfl,
      ite_eq_right (not_lt.mpr he1_le), ite_eq_right (by linarith : α ≠ 2), mul_one]
    have hpow : (ε n) ^ 2 = (ε n) ^ α * (ε n) ^ (2 - α) := by
      rw [← Real.rpow_add hεn, show α + (2 - α) = (2 : ℝ) by ring, Real.rpow_two]
    dsimp only [g2]; conv_lhs => rhs; rw [hpow]
    ring
  have h1eh_ne : 1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α ≠ 0 := by
    simpa [h] using h1eh.ne'
  rw [dustPhi_def, he1_eq, he1sq_eq]
  rw [show 2 * (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) /
      (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) =
      2 * ((ε n) ^ α * gh n) / (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) by
    rw [heh_eq]]
  have h2a : 2 - α ≠ 0 := by linarith
  have hA : (ε n) ^ α ≠ 0 := (Real.rpow_pos_of_pos hεn α).ne'
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  field_simp [h2a, hA, hn0, h1eh_ne]

private lemma neg_log_le_inv_mul_rpow_neg {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    -Real.log x ≤ x ^ (-p) / p := by
  have h1 : (-p) * Real.log x ≤ x ^ (-p) - 1 := by
    rw [← Real.log_rpow hx (-p)]; exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-p))
  rw [le_div_iff₀ hp]; linarith

/-- For $\alpha = 1$, $\varepsilon_n > 0$ eventually, and $\varepsilon_n \to 0$,
$\phi_n / (2 \varepsilon_n n - 2 \varepsilon_n \ln(\varepsilon_n) n / \ln n) \to 1$ at
$h(n) = 1 + (\ln n)^{-1}$. -/
theorem tendsto_dustPhi_div_of_eq_one {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (nhds 0)) :
    let h : ℕ → ℝ := fun n ↦ 1 + (Real.log (n : ℝ))⁻¹
    Tendsto (fun n : ℕ ↦ dustPhi 1 (fun n ↦ edgeProbUnit (ε n)) h n /
        (2 * ε n * (n : ℝ) - 2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds 1) := by
  intro h
  have hh_lim := tendsto_one_add_inv_log_one
  have heh_full := tendsto_eh_edgeProbUnit_zero (α := 1) hε_lim
  let U : ℕ → ℝ := fun n ↦ (h n - 1) + ε n / 2 + h n * Real.log (h n) +
    (h n) ^ 2 * ((ε n) ^ (1 / 2 : ℝ) + 4 * (ε n) ^ (1 / 4 : ℝ)) ^ 2 /
      (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw 1)
  have hU_lim : Tendsto U atTop (nhds 0) := by
    have hlogh : Tendsto (fun n ↦ h n * Real.log (h n)) atTop (nhds 0) := by
      simpa [Real.log_one] using hh_lim.mul (hh_lim.log one_ne_zero)
    have hr1 : Tendsto (fun n ↦ (ε n) ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hε_lim
    have hr2 : Tendsto (fun n ↦ (ε n) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0).comp hε_lim
    have h4 := (((hh_lim.pow 2).mul ((hr1.add ((tendsto_const_nhds (x := (4 : ℝ))).mul hr2)).pow
      2)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_full) (by norm_num : (1 : ℝ) - 0 ≠ 0))
    simpa [U, h] using (((hh_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
      (hε_lim.div_const 2)).add hlogh).add h4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hU_lim
  filter_upwards [hε_pos, hε_lim.eventually (gt_mem_nhds zero_lt_one),
    (hε_lim.mul hh_lim).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) * 1 < 1)),
    ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_full).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0)),
    eventually_ge_atTop (2 : ℕ)] with n hεn hε1 heh1 h1eh hn2
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hh1 : 1 ≤ h n := by linarith [inv_nonneg.mpr hlogn.le]
  have he1_le : ε n * 1 ≤ 1 := by linarith
  have he1_eq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ∂paretoLaw 1 =
      -(ε n) * Real.log (ε n) + ε n := by
    rw [integral_edgeProbUnit_paretoLaw zero_lt_one hεn le_rfl,
      ite_eq_right (not_lt.mpr he1_le), ite_eq_left rfl, mul_one]
  have heh_eq : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw 1 =
      -(ε n * h n) * Real.log (ε n * h n) + ε n * h n := by
    rw [integral_edgeProbUnit_paretoLaw zero_lt_one hεn hh1,
      ite_eq_right (not_lt.mpr heh1.le), ite_eq_left rfl]
  have he1sq_eq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw 1 = 2 * ε n - (ε n) ^ 2 := by
    rw [integral_sq_edgeProbUnit_paretoLaw zero_lt_one hεn le_rfl,
      ite_eq_right (not_lt.mpr he1_le), ite_eq_right (by norm_num : (1 : ℝ) ≠ 2), mul_one,
      Real.rpow_one]; ring
  set eh := ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw 1
  have h1eh_ne : 1 - eh ≠ 0 := by simpa [eh, h] using h1eh.ne'
  set D0 := 2 * ε n - 2 * ε n * Real.log (ε n) / Real.log (n : ℝ)
  have hD0_ge : 2 * ε n ≤ D0 := by
    have hlogε : Real.log (ε n) < 0 := Real.log_neg hεn hε1
    have hle0 : 2 * ε n * Real.log (ε n) / Real.log (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlogε.le)
        hlogn.le
    dsimp only [D0]; linarith
  have hD0_pos : 0 < D0 := (by positivity : 0 < 2 * ε n).trans_le hD0_ge
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hlog_mul : Real.log (ε n * h n) = Real.log (ε n) + Real.log (h n) :=
    Real.log_mul hεn.ne' (by linarith)
  set D_full := 2 * ε n * (n : ℝ) - 2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ)
  have hD_eq : D_full = (n : ℝ) * D0 := by dsimp only [D_full, D0]; ring
  have hnum : (n : ℝ) * (-2 * (-(ε n) * Real.log (ε n) + ε n) + (2 * ε n - (ε n) ^ 2) +
      2 * eh / (1 - eh)) - (n : ℝ) * D0 =
      (n : ℝ) * (2 * ε n * (h n - 1) - (ε n) ^ 2 - 2 * ε n * h n * Real.log (h n) +
        2 * eh ^ 2 / (1 - eh)) := by
    have heh' : eh = -(ε n * h n) * (Real.log (ε n) + Real.log (h n)) + ε n * h n := by
      rw [heh_eq, hlog_mul]
    rw [show 2 * eh / (1 - eh) = 2 * eh + 2 * eh ^ 2 / (1 - eh) by field_simp [h1eh_ne]; ring]
    nth_rw 1 [heh']
    dsimp only [D0, h]; field_simp [hlogn.ne']; ring
  have hdiff : dustPhi 1 (fun n ↦ edgeProbUnit (ε n)) h n / D_full - 1 =
      (2 * ε n * (h n - 1) - (ε n) ^ 2 - 2 * ε n * h n * Real.log (h n) +
        2 * eh ^ 2 / (1 - eh)) / D0 := by
    rw [dustPhi_def, he1_eq, he1sq_eq]
    change (n : ℝ) * (-2 * (-(ε n) * Real.log (ε n) + ε n) + (2 * ε n - (ε n) ^ 2) +
        2 * eh / (1 - eh)) / D_full - 1 = _
    rw [hD_eq, div_sub_one (mul_ne_zero hn0 hD0_pos.ne'), hnum, mul_div_mul_left _ _ hn0]
  rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hD0_pos]
  have h1 : |2 * ε n * (h n - 1) - (ε n) ^ 2 - 2 * ε n * h n * Real.log (h n) +
      2 * eh ^ 2 / (1 - eh)| / D0 ≤ (2 * ε n * (h n - 1) + (ε n) ^ 2 +
      2 * ε n * (h n * Real.log (h n)) + 2 * eh ^ 2 / (1 - eh)) / (2 * ε n) := by
    have ha : 0 ≤ 2 * ε n * (h n - 1) := by nlinarith
    have hb : 0 ≤ (ε n) ^ 2 := sq_nonneg _
    have hc : 0 ≤ 2 * ε n * (h n * Real.log (h n)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (Real.log_nonneg hh1))
    have hd : 0 ≤ 2 * eh ^ 2 / (1 - eh) := div_nonneg (by positivity) h1eh.le
    have htri : |2 * ε n * (h n - 1) - (ε n) ^ 2 - 2 * ε n * h n * Real.log (h n) +
        2 * eh ^ 2 / (1 - eh)| ≤ 2 * ε n * (h n - 1) + (ε n) ^ 2 +
        2 * ε n * (h n * Real.log (h n)) + 2 * eh ^ 2 / (1 - eh) := by
      have hsub1 : |2 * ε n * (h n - 1) - (ε n) ^ 2| ≤ 2 * ε n * (h n - 1) + (ε n) ^ 2 :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
      have hsub2 : |2 * ε n * (h n - 1) - (ε n) ^ 2 - 2 * ε n * h n * Real.log (h n)| ≤
          2 * ε n * (h n - 1) + (ε n) ^ 2 + 2 * ε n * (h n * Real.log (h n)) :=
        (abs_sub _ _).trans (by
          rw [show 2 * ε n * h n * Real.log (h n) = 2 * ε n * (h n * Real.log (h n)) by ring,
            abs_of_nonneg hc]; linarith)
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hd]; linarith)
    exact (div_le_div_of_nonneg_right htri hD0_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity) hD0_ge)
  have heh_bd : eh ^ 2 / ε n ≤
      (h n) ^ 2 * ((ε n) ^ (1 / 2 : ℝ) + 4 * (ε n) ^ (1 / 4 : ℝ)) ^ 2 := by
    have heh_nn : 0 ≤ eh := integral_nonneg fun y ↦ (edgeProbUnit (ε n) (h n) y).2.1
    have hlog_bd := neg_log_le_inv_mul_rpow_neg (mul_pos hεn (by linarith : 0 < h n))
      (by norm_num : (0 : ℝ) < 1 / 4)
    have hrpow_le : (ε n * h n) ^ (-(1 / 4 : ℝ)) ≤ (ε n) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hεn (le_mul_of_one_le_right hεn.le hh1) (by norm_num)
    have heh_up : eh ≤ h n * (ε n + 4 * (ε n) ^ (3 / 4 : ℝ)) := by
      have hr : ε n * (ε n) ^ (-(1 / 4 : ℝ)) = (ε n) ^ (3 / 4 : ℝ) := by
        calc ε n * (ε n) ^ (-(1 / 4 : ℝ))
            = (ε n) ^ (1 : ℝ) * (ε n) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
          _ = (ε n) ^ (1 + -(1 / 4 : ℝ)) := (Real.rpow_add hεn _ _).symm
          _ = (ε n) ^ (3 / 4 : ℝ) := by congr 1; norm_num
      have hεh_nn : 0 ≤ ε n * h n := mul_nonneg hεn.le (by linarith)
      rw [heh_eq]
      calc -(ε n * h n) * Real.log (ε n * h n) + ε n * h n
          = (ε n * h n) * (-Real.log (ε n * h n)) + ε n * h n := by ring
        _ ≤ (ε n * h n) * ((ε n * h n) ^ (-(1 / 4 : ℝ)) / (1 / 4)) + ε n * h n :=
            add_le_add (mul_le_mul_of_nonneg_left hlog_bd hεh_nn) le_rfl
        _ = (ε n * h n) * (4 * (ε n * h n) ^ (-(1 / 4 : ℝ))) + ε n * h n := by ring
        _ ≤ (ε n * h n) * (4 * (ε n) ^ (-(1 / 4 : ℝ))) + ε n * h n :=
            add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_le (by norm_num : (0 : ℝ) ≤ 4)) hεh_nn) le_rfl
        _ = h n * (ε n + 4 * (ε n * (ε n) ^ (-(1 / 4 : ℝ)))) := by ring
        _ = h n * (ε n + 4 * (ε n) ^ (3 / 4 : ℝ)) := by rw [hr]
    have hsq := pow_le_pow_left₀ heh_nn heh_up 2
    have hdiv := div_le_div_of_nonneg_right hsq hεn.le
    refine hdiv.trans_eq ?_
    have h12 : (ε n) ^ (1 / 2 : ℝ) * (ε n) ^ (1 / 2 : ℝ) = ε n := by
      rw [← Real.rpow_add hεn]; norm_num
    have h34 : (ε n) ^ (3 / 4 : ℝ) = (ε n) ^ (1 / 2 : ℝ) * (ε n) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hεn]; congr 1; norm_num
    have halg : ∀ a b c q : ℝ, a = b * b → c = b * q →
        (a + 4 * c) ^ 2 = a * (b + 4 * q) ^ 2 := fun a b c q ha hc ↦ by subst ha hc; ring
    rw [mul_pow, halg _ _ _ _ h12.symm h34]; field_simp [hεn.ne']
  refine h1.trans ?_
  calc (2 * ε n * (h n - 1) + (ε n) ^ 2 + 2 * ε n * (h n * Real.log (h n)) +
          2 * eh ^ 2 / (1 - eh)) / (2 * ε n)
      = (h n - 1) + ε n / 2 + h n * Real.log (h n) + (eh ^ 2 / ε n) / (1 - eh) := by
          field_simp [hεn.ne', h1eh_ne]
    _ ≤ U n := by dsimp only [U]; gcongr

/-- When $\alpha = 1$, $\varepsilon_n > 0$ eventually, and $\varepsilon_n n \to 0$, $\phi_n$ is
eventually at least $\frac{3}{2} (2 \varepsilon_n n)$ at $h(n) = 1 + (\ln n)^{-1}$. -/
theorem dustPhi_eq_one_subcritical_lower_bound {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_mul : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n in atTop, (3 / 2 : ℝ) * (2 * ε n * (n : ℝ)) ≤
      dustPhi 1 (fun n ↦ edgeProbUnit (ε n)) (fun n ↦ 1 + (Real.log (n : ℝ))⁻¹) n := by
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (ε n * (n : ℝ)) * (n : ℝ)⁻¹) atTop (nhds (0 * 0)) :=
      hε_mul.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine (by simpa using h0 :
        Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) * (n : ℝ)⁻¹) atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    field_simp [hn0]
  have hratio := tendsto_dustPhi_div_of_eq_one hε_pos hε_lim
  filter_upwards [hε_pos, hε_mul.eventually (gt_mem_nhds zero_lt_one),
    hratio.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
    eventually_ge_atTop (2 : ℕ)] with n hεn hmul1 hrat hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (ε n) ≤ -Real.log (n : ℝ) := by
    rw [← Real.log_inv]
    have hinv : ε n ≤ (n : ℝ)⁻¹ := le_of_lt (((lt_div_iff₀ hn_pos).mpr
      (by simpa [mul_comm] using hmul1)).trans_eq (one_div (n : ℝ)))
    exact Real.log_le_log hεn hinv
  have hden_ge : 4 * ε n * (n : ℝ) ≤
      2 * ε n * (n : ℝ) - 2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ) := by
    have hdiv : 1 ≤ -Real.log (ε n) / Real.log (n : ℝ) := (one_le_div hlogn).mpr (by linarith)
    have h2 : 2 * ε n * (n : ℝ) ≤ -(2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * ε n * (n : ℝ))
      linarith [show 2 * ε n * (n : ℝ) * (-Real.log (ε n) / Real.log (n : ℝ)) =
        -(2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ)) by ring]
    linarith
  have hden_pos : 0 < 2 * ε n * (n : ℝ) -
      2 * ε n * Real.log (ε n) * (n : ℝ) / Real.log (n : ℝ) :=
    (by positivity : 0 < 4 * ε n * (n : ℝ)).trans_le hden_ge
  have hmul := (le_div_iff₀ hden_pos).mp hrat.le
  linarith

private lemma tendsto_rpow_mul_log_zero {ε : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_sub : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (ε n) ^ r * Real.log (n : ℝ)) atTop (nhds 0) := by
  have hp : 0 < r / (r + 1) := div_pos hr (by linarith)
  have hlog : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ (r / (r + 1))) ^ (r + 1))
      atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.zero_rpow (by linarith : r + 1 ≠ 0)] using
      ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ r + 1)).tendsto 0).comp h0
  have h1 : Tendsto (fun n : ℕ ↦ (ε n * (n : ℝ) / Real.log (n : ℝ)) ^ r *
      (Real.log (n : ℝ) / (n : ℝ) ^ (r / (r + 1))) ^ (r + 1)) atTop (nhds 0) := by
    have hr0 := ((Real.continuous_rpow_const hr.le).tendsto 0).comp hε_sub
    simpa [Function.comp_def, Real.zero_rpow hr.ne'] using hr0.mul hlog
  refine h1.congr' ?_
  filter_upwards [hε_pos, eventually_ge_atTop (2 : ℕ)] with n hεn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.div_rpow (by positivity) hlog_pos.le,
    Real.mul_rpow hεn.le hn_pos.le,
    Real.div_rpow hlog_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
    show r / (r + 1) * (r + 1) = r by field_simp [show r + 1 ≠ 0 by linarith]]
  have hnr : (n : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hn_pos r).ne'
  have hlr : (Real.log (n : ℝ)) ^ r ≠ 0 := (Real.rpow_pos_of_pos hlog_pos r).ne'
  have hl1 : (Real.log (n : ℝ)) ^ (r + 1) = (Real.log (n : ℝ)) ^ r * Real.log (n : ℝ) := by
    rw [Real.rpow_add hlog_pos, Real.rpow_one]
  rw [hl1]; field_simp [hnr, hlr]

/-- For $\alpha > 1$, $\varepsilon_n > 0$ eventually, and $\varepsilon_n n / \ln n \to 0$,
$\phi_n / \left(\frac{2\alpha}{\alpha - 1} \frac{\varepsilon_n n}{\ln n}\right) \to 1$ at
$h(n) = 1 + (\ln n)^{-1}$. -/
theorem tendsto_dustPhi_div_of_one_lt {α : ℝ} (hα : 1 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_sub : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    let h : ℕ → ℝ := fun n ↦ 1 + (Real.log (n : ℝ))⁻¹
    Tendsto (fun n : ℕ ↦ dustPhi α (fun n ↦ edgeProbUnit (ε n)) h n /
        (2 * (α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ)))) atTop (nhds 1) := by
  intro h
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    refine (by simpa using hε_sub.mul hlog : Tendsto (fun n : ℕ ↦
        (ε n * (n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0)).congr'
      ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hln0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    field_simp [hn0, hln0]
  have hh_lim := tendsto_one_add_inv_log_one
  have heh_full := tendsto_eh_edgeProbUnit_zero (α := α) hε_lim
  let T1 : ℕ → ℝ := fun n ↦
    1 - α⁻¹ * (ε n) ^ (α - 1) * (((h n) ^ α - 1) / (Real.log (n : ℝ))⁻¹)
  let T2 : ℕ → ℝ := fun n ↦ ((α - 1) / (2 * α)) * (Real.log (n : ℝ) / ε n) *
    ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw α
  let T3 : ℕ → ℝ := fun n ↦ ((α - 1) / (2 * α)) * (Real.log (n : ℝ) / ε n) *
    (2 * (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) ^ 2 /
      (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α))
  have hT1 : Tendsto T1 atTop (nhds 1) := by
    have he := ((Real.continuous_rpow_const (sub_pos.mpr hα).le).tendsto 0).comp hε_lim
    simpa [T1, Function.comp_def, Real.zero_rpow (sub_pos.mpr hα).ne'] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := α⁻¹)).mul he).mul (tendsto_rpow_one_add_inv_log_sub_div α))
  have hT2 : Tendsto T2 atTop (nhds 0) := by
    have hnn : ∀ᶠ n in atTop, 0 ≤ T2 n := by
      filter_upwards [hε_pos, eventually_ge_atTop (2 : ℕ)] with n hεn hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity))
        (div_nonneg hlog_pos.le hεn.le)) (integral_nonneg fun _ ↦ sq_nonneg _)
    rcases lt_trichotomy α 2 with hα2 | rfl | hα2
    · have hU1 : Tendsto (fun n ↦ ((α - 1) / (2 * α)) * (2 / (2 - α)) *
          ((ε n) ^ (α - 1) * Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := ((α - 1) / (2 * α)) * (2 / (2 - α)))).mul
          (tendsto_rpow_mul_log_zero (sub_pos.mpr hα) hε_pos hε_sub)
      refine squeeze_zero' hnn ?_ hU1
      filter_upwards [hε_pos, hε_lim.eventually (gt_mem_nhds zero_lt_one),
        eventually_ge_atTop (2 : ℕ)] with n hεn hε1 hn2
      have he1_le : ε n * 1 ≤ 1 := by linarith
      have he1sq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw α =
          (2 / (2 - α)) * (ε n) ^ α + (α / (α - 2)) * (ε n) ^ 2 := by
        rw [integral_sq_edgeProbUnit_paretoLaw (zero_lt_one.trans hα) hεn le_rfl,
          ite_eq_right (not_lt.mpr he1_le), ite_eq_right hα2.ne, mul_one]
      have hbd : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw α ≤
          (2 / (2 - α)) * (ε n) ^ α := by
        rw [he1sq]; linarith [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos
          (by positivity) (by linarith : α - 2 ≤ 0)) (sq_nonneg (ε n))]
      have hpow : (ε n) ^ α = ε n * (ε n) ^ (α - 1) := by
        calc (ε n) ^ α = (ε n) ^ (1 + (α - 1)) := by congr 1; ring
          _ = (ε n) ^ (1 : ℝ) * (ε n) ^ (α - 1) := Real.rpow_add hεn _ _
          _ = ε n * (ε n) ^ (α - 1) := by rw [Real.rpow_one]
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      calc T2 n ≤ ((α - 1) / (2 * α)) * (Real.log (n : ℝ) / ε n) *
              ((2 / (2 - α)) * (ε n * (ε n) ^ (α - 1))) := by
            rw [← hpow]; dsimp only [T2]
            exact mul_le_mul_of_nonneg_left hbd (mul_nonneg (div_nonneg (by linarith)
              (by positivity)) (div_nonneg hlog_pos.le hεn.le))
        _ = ((α - 1) / (2 * α)) * (2 / (2 - α)) * ((ε n) ^ (α - 1) * Real.log (n : ℝ)) := by
            field_simp [hεn.ne']
    · have hU : Tendsto (fun n ↦ (1 / 4 : ℝ) * (4 * ((ε n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) +
          ((ε n) ^ (1 : ℝ) * Real.log (n : ℝ)))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
          (((tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_rpow_mul_log_zero
            (by norm_num : (0 : ℝ) < 1 / 2) hε_pos hε_sub)).add
            (tendsto_rpow_mul_log_zero zero_lt_one hε_pos hε_sub))
      refine squeeze_zero' hnn ?_ hU
      filter_upwards [hε_pos, hε_lim.eventually (gt_mem_nhds zero_lt_one),
        eventually_ge_atTop (2 : ℕ)] with n hεn hε1 hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have he1sq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw 2 =
          -((ε n) ^ 2) * Real.log ((ε n) ^ 2) + (ε n) ^ 2 := by
        rw [integral_sq_edgeProbUnit_paretoLaw (by norm_num) hεn le_rfl,
          ite_eq_right (not_lt.mpr (by linarith : ε n * 1 ≤ 1)), ite_eq_left rfl, mul_one]
      have hbd : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw 2 ≤
          4 * ε n * (ε n) ^ (1 / 2 : ℝ) + (ε n) ^ 2 := by
        have hlg := neg_log_le_inv_mul_rpow_neg hεn (by norm_num : (0 : ℝ) < 1 / 2)
        have h12 : (ε n) ^ 2 * (ε n) ^ (-(1 / 2 : ℝ)) = ε n * (ε n) ^ (1 / 2 : ℝ) := by
          calc (ε n) ^ 2 * (ε n) ^ (-(1 / 2 : ℝ))
              = (ε n) ^ (2 : ℝ) * (ε n) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_two]
            _ = (ε n) ^ (1 + 1 / 2 : ℝ) := by rw [← Real.rpow_add hεn]; congr 1; norm_num
            _ = ε n * (ε n) ^ (1 / 2 : ℝ) := by rw [Real.rpow_add hεn, Real.rpow_one]
        rw [he1sq, Real.log_pow, show -(ε n) ^ 2 * ((2 : ℕ) * Real.log (ε n)) + (ε n) ^ 2 =
            2 * (ε n) ^ 2 * (-Real.log (ε n)) + (ε n) ^ 2 by push_cast; ring]
        calc 2 * (ε n) ^ 2 * (-Real.log (ε n)) + (ε n) ^ 2
            ≤ 2 * (ε n) ^ 2 * ((ε n) ^ (-(1 / 2 : ℝ)) / (1 / 2)) + (ε n) ^ 2 := by gcongr
          _ = 4 * ((ε n) ^ 2 * (ε n) ^ (-(1 / 2 : ℝ))) + (ε n) ^ 2 := by ring
          _ = 4 * ε n * (ε n) ^ (1 / 2 : ℝ) + (ε n) ^ 2 := by rw [h12]; ring
      calc T2 n ≤ ((2 - 1) / (2 * 2)) * (Real.log (n : ℝ) / ε n) *
              (4 * ε n * (ε n) ^ (1 / 2 : ℝ) + (ε n) ^ 2) := by
            dsimp only [T2]; exact mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (1 / 4 : ℝ) * (4 * ((ε n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) +
              ((ε n) ^ (1 : ℝ) * Real.log (n : ℝ))) := by
            rw [Real.rpow_one]; field_simp [hεn.ne']; ring
    · have hU2 : Tendsto (fun n ↦ ((α - 1) / (2 * α)) * (α / (α - 2)) *
          ((ε n) ^ (1 : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := ((α - 1) / (2 * α)) * (α / (α - 2)))).mul
          (tendsto_rpow_mul_log_zero zero_lt_one hε_pos hε_sub)
      refine squeeze_zero' hnn ?_ hU2
      filter_upwards [hε_pos, hε_lim.eventually (gt_mem_nhds zero_lt_one),
        eventually_ge_atTop (2 : ℕ)] with n hεn hε1 hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have he1sq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw α =
          (2 / (2 - α)) * (ε n) ^ α + (α / (α - 2)) * (ε n) ^ 2 := by
        rw [integral_sq_edgeProbUnit_paretoLaw (zero_lt_one.trans hα) hεn le_rfl,
          ite_eq_right (not_lt.mpr (by linarith : ε n * 1 ≤ 1)), ite_eq_right hα2.ne', mul_one]
      have hbd : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw α ≤
          (α / (α - 2)) * (ε n) ^ 2 := by
        rw [he1sq]
        linarith [mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonneg_of_nonpos zero_le_two (by linarith : 2 - α ≤ 0))
          (Real.rpow_nonneg hεn.le α)]
      calc T2 n ≤ ((α - 1) / (2 * α)) * (Real.log (n : ℝ) / ε n) * ((α / (α - 2)) * (ε n) ^ 2) := by
            dsimp only [T2]
            exact mul_le_mul_of_nonneg_left hbd (mul_nonneg (div_nonneg (by linarith)
              (by positivity)) (div_nonneg hlog_pos.le hεn.le))
        _ = ((α - 1) / (2 * α)) * (α / (α - 2)) * ((ε n) ^ (1 : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.rpow_one]; field_simp [hεn.ne']
  have hT3 : Tendsto T3 atTop (nhds 0) := by
    let Ch : ℝ := 1 + (Real.log 2)⁻¹
    have hU : Tendsto (fun n ↦ (2 * ((α - 1) / (2 * α)) * (Ch * α / (α - 1)) ^ 2) *
        ((ε n) ^ (1 : ℝ) * Real.log (n : ℝ)) /
        (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α)) atTop (nhds 0) := by
      have heh_h : Tendsto (fun n ↦ ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α)
          atTop (nhds 0) := heh_full
      have hnum := (tendsto_const_nhds (x := 2 * ((α - 1) / (2 * α)) * (Ch * α / (α - 1)) ^ 2)).mul
        (tendsto_rpow_mul_log_zero zero_lt_one hε_pos hε_sub)
      have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_h).inv₀
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      simpa [div_eq_mul_inv] using hnum.mul hinv
    refine squeeze_zero' ?_ ?_ hU
    · filter_upwards [hε_pos, ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_full).eventually
          (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0)), eventually_ge_atTop (2 : ℕ)]
        with n hεn h1eh hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity))
        (div_nonneg hlog_pos.le hεn.le)) (div_nonneg (by positivity) h1eh.le)
    · filter_upwards [hε_pos,
        (hε_lim.mul hh_lim).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) * 1 < 1)),
        ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_full).eventually
          (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0)), eventually_ge_atTop (2 : ℕ)]
        with n hεn heh1 h1eh hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hh1 : 1 ≤ h n := by linarith [inv_nonneg.mpr hlog_pos.le]
      have hh_bd : h n ≤ Ch := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hle : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
        have hinv : (Real.log (n : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ := (inv_le_inv₀ hlog_pos hlog2).mpr hle
        dsimp only [h, Ch]; linarith
      have heh_eq : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α =
          (1 / (1 - α)) * (ε n * h n) ^ α + (α / (α - 1)) * (ε n * h n) := by
        rw [integral_edgeProbUnit_paretoLaw (zero_lt_one.trans hα) hεn hh1,
          ite_eq_right (not_lt.mpr heh1.le), ite_eq_right hα.ne']
      have heh_bd : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α ≤
          (Ch * α / (α - 1)) * ε n := by
        rw [heh_eq]
        have hneg : (1 / (1 - α)) * (ε n * h n) ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
          (Real.rpow_nonneg (mul_nonneg hεn.le (by linarith)) α)
        have hpos : (α / (α - 1)) * (ε n * h n) ≤ (α / (α - 1)) * (ε n * Ch) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_bd hεn.le)
            (div_nonneg (by linarith) (by linarith))
        linarith [show (α / (α - 1)) * (ε n * Ch) = (Ch * α / (α - 1)) * ε n by ring]
      have heh_nn : 0 ≤ ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α :=
        integral_nonneg fun _ ↦ (edgeProbUnit _ _ _).2.1
      have hsq : (∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) ^ 2 ≤
          ((Ch * α / (α - 1)) * ε n) ^ 2 := pow_le_pow_left₀ heh_nn heh_bd 2
      have h1eh' : 0 < 1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α := by
        simpa [h] using h1eh
      calc T3 n ≤ ((α - 1) / (2 * α)) * (Real.log (n : ℝ) / ε n) *
              (2 * ((Ch * α / (α - 1)) * ε n) ^ 2 /
                (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α)) := by
            dsimp only [T3]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) h1eh'.le)
              (mul_nonneg (div_nonneg (by linarith) (by positivity))
                (div_nonneg hlog_pos.le hεn.le))
        _ = (2 * ((α - 1) / (2 * α)) * (Ch * α / (α - 1)) ^ 2) *
              ((ε n) ^ (1 : ℝ) * Real.log (n : ℝ)) /
              (1 - ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α) := by
            rw [Real.rpow_one]; field_simp [hεn.ne', h1eh'.ne']
  refine (by simpa using (hT1.add hT2).add hT3 :
      Tendsto (fun n ↦ T1 n + T2 n + T3 n) atTop (nhds 1)).congr' ?_
  filter_upwards [hε_pos, hε_lim.eventually (gt_mem_nhds zero_lt_one),
    (hε_lim.mul hh_lim).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) * 1 < 1)),
    ((tendsto_const_nhds (x := (1 : ℝ))).sub heh_full).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0)),
    eventually_ge_atTop (2 : ℕ)] with n hεn hε1 heh1 h1eh hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hh1 : 1 ≤ h n := by linarith [inv_nonneg.mpr hlog_pos.le]
  have he1_eq : ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ∂paretoLaw α =
      (1 / (1 - α)) * (ε n) ^ α + (α / (α - 1)) * ε n := by
    rw [integral_edgeProbUnit_paretoLaw (zero_lt_one.trans hα) hεn le_rfl,
      ite_eq_right (not_lt.mpr (by linarith : ε n * 1 ≤ 1)), ite_eq_right hα.ne', mul_one]
  have heh_eq : ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α =
      (1 / (1 - α)) * (ε n * h n) ^ α + (α / (α - 1)) * (ε n * h n) := by
    rw [integral_edgeProbUnit_paretoLaw (zero_lt_one.trans hα) hεn hh1,
      ite_eq_right (not_lt.mpr heh1.le), ite_eq_right hα.ne']
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hα1ne : α - 1 ≠ 0 := by linarith
  have h1αne : 1 - α ≠ 0 := by linarith
  have hα0 : α ≠ 0 := by linarith
  have hpow_mul : (ε n * h n) ^ α = (ε n) ^ α * (h n) ^ α :=
    Real.mul_rpow hεn.le (zero_le_one.trans hh1)
  have hpow_sub : (ε n) ^ α = ε n * (ε n) ^ (α - 1) := by
    calc (ε n) ^ α = (ε n) ^ (1 + (α - 1)) := by congr 1; ring
      _ = (ε n) ^ (1 : ℝ) * (ε n) ^ (α - 1) := Real.rpow_add hεn _ _
      _ = ε n * (ε n) ^ (α - 1) := by rw [Real.rpow_one]
  dsimp only [T1, T2, T3]
  set E1 := ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ∂paretoLaw α
  set E2 := ∫ y, (edgeProbUnit (ε n) 1 y : ℝ) ^ 2 ∂paretoLaw α
  set Eh := ∫ y, (edgeProbUnit (ε n) (h n) y : ℝ) ∂paretoLaw α
  have h1eh' : 1 - Eh ≠ 0 := by simpa [Eh, h] using h1eh.ne'
  have hdiff_eq : 2 * Eh / (1 - Eh) - 2 * E1 =
      2 * (Eh - E1) + 2 * Eh ^ 2 / (1 - Eh) := by field_simp [h1eh']; ring
  have hsub_eq : Eh - E1 = (1 / (1 - α)) * (ε n) ^ α * ((h n) ^ α - 1) +
      (α / (α - 1)) * ε n * (h n - 1) := by
    rw [heh_eq, he1_eq, hpow_mul]; ring
  have hlin : (α - 1) / (2 * α) * (Real.log (n : ℝ) / ε n) *
      (2 * ((1 / (1 - α)) * (ε n) ^ α * ((h n) ^ α - 1) +
        (α / (α - 1)) * ε n * (h n - 1))) =
      1 - α⁻¹ * (ε n) ^ (α - 1) * (((h n) ^ α - 1) / (Real.log (n : ℝ))⁻¹) := by
    rw [hpow_sub]
    have hlogne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
    have hinv : h n - 1 = (Real.log (n : ℝ))⁻¹ := by dsimp only [h]; ring
    rw [hinv]
    field_simp [hlogne, hεn.ne', hα1ne, h1αne, hα0]; ring
  rw [show dustPhi α (fun n ↦ edgeProbUnit (ε n)) h n /
      (2 * (α / (α - 1)) * (ε n * (n : ℝ) / Real.log (n : ℝ))) =
      ((α - 1) / (2 * α)) * (Real.log (n : ℝ) / ε n) *
        (-2 * E1 + E2 + 2 * Eh / (1 - Eh)) by
    rw [dustPhi_def]; dsimp only [E1, E2, Eh]
    field_simp [hn0, hlog_pos.ne', hεn.ne', hα1ne, hα0, h1eh']]
  rw [show -2 * E1 + E2 + 2 * Eh / (1 - Eh) =
      (2 * Eh / (1 - Eh) - 2 * E1) + E2 by ring, hdiff_eq, hsub_eq, mul_add, mul_add, hlin]
  ring

end Papers.arxiv_2610_29564
