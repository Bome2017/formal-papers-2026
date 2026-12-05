module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Papers.arxiv_2609_28503.CanonicalKernels
public import Papers.arxiv_2609_28503.CircleToLineCountStability
public import Papers.arxiv_2609_28503.CircleToLineDeletion
public import Papers.arxiv_2609_28503.KernelEstimates
public import Papers.arxiv_2609_28503.PeriodicEnsemble
public import Papers.arxiv_2609_28503.UnrootedLimits

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Passage from the Circle to the Line: Operator Convergence

Formalization of Section 6.2 of Yan Ru Pei,
"Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases"
(`arXiv:2609.28503v1`), under standard Lean axioms. Finite-circle Gibbs invariance and the
Canonical Gibbs Property are completed
in `CircleInvariance.lean` and `CanonicalGibbs.lean`.

## Main Declarations

- `finiteInsideEnergy`, `finiteInsideLaw`, `finiteCanonicalKernel`: finite-circle inside energy
  $E_{N,k}(x;\eta_N)$, inside Gibbs law, and finite-circle canonical
  resampling kernel $\gamma_{N,\Lambda}$.
- `abs_finiteInsideEnergy_sub_canonicalEnergy_le`: deterministic uniform energy error bound.
- `abs_integral_gibbs_sub_le_of_energy_bound`: exponential-tilt total variation bound.
- `tendsto_sup_abs_add_dirac_of_tendsto`: uniform replacement continuity.
- `tendsto_l1_finiteCanonicalKernel_integral`: $L^1$ operator convergence
  $\gamma_{N,\Lambda} F(\xi_N) \to \gamma_\Lambda F(\xi)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory ProbabilityTheory Set
open CountingMeasure (dirac)
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

/-! ### 1. Finite-Circle Inside Energy, Inside Law, and Kernel -/

/-- Finite-circle inside energy
$E_{N,k}(x; W) = \sum_{i < j} [g_N(x_i - x_j) - g_N(0)] + \sum_{i=1}^k W(x_i)$. -/
def finiteInsideEnergy (a : ℝ) (N k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, ∑ j : Fin k,
    if i < j then periodicKernel a N (x i - x j) - periodicKernel a N 0 else 0) +
    ∑ i : Fin k, W (x i)

theorem finiteInsideEnergy_def (a : ℝ) (N k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) :
    finiteInsideEnergy a N k W x =
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j then periodicKernel a N (x i - x j) - periodicKernel a N 0 else 0) +
        ∑ i : Fin k, W (x i) := by rfl

private lemma cont_periodicPairTerm {a : ℝ} (ha0 : 0 < a) (N k : ℕ) (i j : Fin k) :
    Continuous fun x : Fin k → ℝ ↦
      if i < j then periodicKernel a N (x i - x j) - periodicKernel a N 0 else 0 := by
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact ((continuous_periodicKernel ha0 N).comp
      ((continuous_apply i).sub (continuous_apply j))).sub continuous_const
  · simp only [h, ↓reduceIte, continuous_const]

theorem continuousOn_finiteInsideEnergy {a b c : ℝ} (ha0 : 0 < a) (N k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) :
    ContinuousOn (finiteInsideEnergy a N k W) (Set.univ.pi (fun _ : Fin k ↦ Icc b c)) :=
  (funext (finiteInsideEnergy_def a N k W)) ▸
    ((continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _
      fun j _ ↦ cont_periodicPairTerm ha0 N k i j).continuousOn.add
        (continuousOn_finsetSum _ fun i _ ↦
          hW.comp (continuous_apply i).continuousOn fun _ hx ↦ hx i (mem_univ i)))

/-- Unnormalized finite-circle Boltzmann weight $\exp(-\beta E_{N,k}(x; W))$. -/
def finiteInsideWeight (a β : ℝ) (N k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  Real.exp (-β * finiteInsideEnergy a N k W x)

theorem finiteInsideWeight_def (a β : ℝ) (N k : ℕ) (W : ℝ → ℝ) (x : Fin k → ℝ) :
    finiteInsideWeight a β N k W x = Real.exp (-β * finiteInsideEnergy a N k W x) := by rfl

/-- Finite-circle inside partition function
$Z_{N,\Lambda,k}(W) = \int_{\Lambda^k} e^{-\beta E}\,dx$. -/
def finitePartitionFn (a β b c : ℝ) (N k : ℕ) (W : ℝ → ℝ) : ℝ :=
  ∫ x in canonicalBox b c k, finiteInsideWeight a β N k W x

theorem finitePartitionFn_def (a β b c : ℝ) (N k : ℕ) (W : ℝ → ℝ) :
    finitePartitionFn a β b c N k W =
      ∫ x in canonicalBox b c k, finiteInsideWeight a β N k W x := by rfl

private lemma finiteInsideEnergy_ind {a b c : ℝ} {N k : ℕ} {W : ℝ → ℝ} {x : Fin k → ℝ}
    (hx : x ∈ canonicalBox b c k) :
    finiteInsideEnergy a N k ((Icc b c).indicator W) x = finiteInsideEnergy a N k W x := by
  rw [finiteInsideEnergy_def, finiteInsideEnergy_def, Finset.sum_congr rfl fun i _ ↦
    indicator_of_mem (Ioo_subset_Icc_self (mem_canonicalBox.mp hx i)) W]

private lemma finiteInsideWeight_ind {a β b c : ℝ} {N k : ℕ} {W : ℝ → ℝ} {x : Fin k → ℝ}
    (hx : x ∈ canonicalBox b c k) :
    finiteInsideWeight a β N k ((Icc b c).indicator W) x =
      finiteInsideWeight a β N k W x := by
  simp only [finiteInsideWeight_def, finiteInsideEnergy_ind hx]

theorem integrableOn_finiteInsideWeight (a β b c : ℝ) (ha0 : 0 < a) (N k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) :
    IntegrableOn (finiteInsideWeight a β N k W) (canonicalBox b c k) :=
  ((Real.continuous_exp.continuousOn.comp (continuousOn_const.mul
    (continuousOn_finiteInsideEnergy ha0 N k hW)) (mapsTo_univ _ _)).congr fun x _ ↦
      (finiteInsideWeight_def a β N k W x).symm).integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) |>.mono_set
    fun _ hx i _ ↦ Ioo_subset_Icc_self (mem_canonicalBox.mp hx i)

theorem finitePartitionFn_pos {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c) (N k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) : 0 < finitePartitionFn a β b c N k W := by
  rw [finitePartitionFn_def, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦
      finiteInsideWeight_def a β N k W _ ▸ (Real.exp_pos _).le)
    (integrableOn_finiteInsideWeight a β b c ha0 N k hW), show Function.support
      (finiteInsideWeight a β N k W) = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦ by
      rw [Function.mem_support, finiteInsideWeight_def]; exact (Real.exp_pos _).ne',
    univ_inter, volume_canonicalBox hbc.le k, ENNReal.ofReal_pos]
  exact pow_pos (sub_pos.mpr hbc) k

/-- Normalized finite-circle inside Gibbs law on $\Lambda^k$ for an arbitrary potential $W$. -/
def finiteGibbsInsideLaw (a β b c : ℝ) (N k : ℕ) (W : ℝ → ℝ) : Measure (Fin k → ℝ) :=
  (volume.restrict (canonicalBox b c k)).withDensity fun x ↦
    ENNReal.ofReal (finiteInsideWeight a β N k ((Icc b c).indicator W) x /
      finitePartitionFn a β b c N k W)

theorem finiteGibbsInsideLaw_def (a β b c : ℝ) (N k : ℕ) (W : ℝ → ℝ) :
    finiteGibbsInsideLaw a β b c N k W = (volume.restrict (canonicalBox b c k)).withDensity
      (fun x ↦ ENNReal.ofReal (finiteInsideWeight a β N k ((Icc b c).indicator W) x /
        finitePartitionFn a β b c N k W)) := by rfl

private lemma measurable_finiteInsideEnergy {a : ℝ} (ha0 : 0 < a) (N k : ℕ) {W : ℝ → ℝ}
    (hW : Measurable W) : Measurable (finiteInsideEnergy a N k W) := by
  rw [funext (finiteInsideEnergy_def a N k W)]
  exact (Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (cont_periodicPairTerm ha0 N k i j).measurable).add
      (Finset.measurable_sum _ fun i _ ↦ hW.comp (measurable_pi_apply i))

private lemma measurable_finiteInsideWeight {a β : ℝ} (ha0 : 0 < a) (N k : ℕ) {W : ℝ → ℝ}
    (hW : Measurable W) : Measurable (finiteInsideWeight a β N k W) := by
  rw [funext (finiteInsideWeight_def a β N k W)]
  exact Real.measurable_exp.comp (measurable_const.mul (measurable_finiteInsideEnergy ha0 N k hW))

private lemma finiteGibbsLaw_aux {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c) (N k : ℕ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Icc b c)) :
    IsProbabilityMeasure (finiteGibbsInsideLaw a β b c N k W) ∧
      ∀ f : (Fin k → ℝ) → ℝ, ∫ x, f x ∂(finiteGibbsInsideLaw a β b c N k W) =
        (finitePartitionFn a β b c N k W)⁻¹ *
          ∫ x in canonicalBox b c k, finiteInsideWeight a β N k W x * f x := by
  let Z := finitePartitionFn a β b c N k W
  have hZ := finitePartitionFn_pos (β := β) ha0 hbc N k hW
  have hW_meas : Measurable ((Icc b c).indicator W) :=
    (show (Icc b c).indicator W = (Icc b c).piecewise W 0 by
      ext; simp [Set.piecewise, Set.indicator]) ▸
      hW.measurable_piecewise continuousOn_const measurableSet_Icc
  have hZ_eq : finitePartitionFn a β b c N k W =
      ∫ x in canonicalBox b c k,
        Real.exp (-β * finiteInsideEnergy a N k ((Icc b c).indicator W) x) :=
    setIntegral_congr_fun (measurableSet_canonicalBox b c k) fun _ hx ↦
      (finiteInsideWeight_ind hx).symm
  have hint : IntegrableOn
      (fun x ↦ Real.exp (-β * finiteInsideEnergy a N k ((Icc b c).indicator W) x))
      (canonicalBox b c k) :=
    (integrableOn_finiteInsideWeight a β b c ha0 N k hW).congr_fun
      (fun _ hx ↦ (finiteInsideWeight_ind hx).symm) (measurableSet_canonicalBox b c k)
  obtain ⟨hp, hi⟩ := gibbsLaw_prob_and_integral
    (measurable_finiteInsideEnergy ha0 N k hW_meas) β Z hZ_eq hZ hint
  refine ⟨hp, fun f ↦ (hi f).trans ?_⟩
  congr 1
  exact setIntegral_congr_fun (measurableSet_canonicalBox b c k) fun x hx ↦ by
    rw [← finiteInsideWeight_def, finiteInsideWeight_ind hx]

theorem isProbabilityMeasure_finiteGibbsInsideLaw {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c)
    (N k : ℕ) {W : ℝ → ℝ} (hW : ContinuousOn W (Icc b c)) :
    IsProbabilityMeasure (finiteGibbsInsideLaw a β b c N k W) :=
  (finiteGibbsLaw_aux ha0 hbc N k hW).1

theorem integral_finiteGibbsInsideLaw {a β b c : ℝ} (ha0 : 0 < a) (hbc : b < c) (N k : ℕ)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Icc b c)) (f : (Fin k → ℝ) → ℝ) :
    ∫ x, f x ∂(finiteGibbsInsideLaw a β b c N k W) = (finitePartitionFn a β b c N k W)⁻¹ *
      ∫ x in canonicalBox b c k, finiteInsideWeight a β N k W x * f x :=
  (finiteGibbsLaw_aux ha0 hbc N k hW).2 f

/-- Finite-circle inside Gibbs law on $\Lambda^k$ for configuration $\xi$. -/
def finiteInsideLaw (a β b c x₀ : ℝ) (N k : ℕ) (ξ : CountingMeasure ℝ) : Measure (Fin k → ℝ) :=
  finiteGibbsInsideLaw a β b c N k (finiteExteriorPotential a N b c x₀ ξ)

theorem finiteInsideLaw_def (a β b c x₀ : ℝ) (N k : ℕ) (ξ : CountingMeasure ℝ) :
    finiteInsideLaw a β b c x₀ N k ξ =
      finiteGibbsInsideLaw a β b c N k (finiteExteriorPotential a N b c x₀ ξ) := by rfl

theorem isProbabilityMeasure_finiteInsideLaw {a β b c x₀ : ℝ} (ha0 : 0 < a) (hbc : b < c)
    (N k : ℕ) (ξ : CountingMeasure ℝ) :
    IsProbabilityMeasure (finiteInsideLaw a β b c x₀ N k ξ) :=
  isProbabilityMeasure_finiteGibbsInsideLaw ha0 hbc N k
    (continuous_finiteExteriorPotential ha0 N b c x₀ ξ).continuousOn

theorem integral_finiteInsideLaw {a β b c x₀ : ℝ} (ha0 : 0 < a) (hbc : b < c) (N k : ℕ)
    (ξ : CountingMeasure ℝ) (f : (Fin k → ℝ) → ℝ) :
    ∫ x, f x ∂(finiteInsideLaw a β b c x₀ N k ξ) =
      (finitePartitionFn a β b c N k (finiteExteriorPotential a N b c x₀ ξ))⁻¹ *
        ∫ x in canonicalBox b c k,
          finiteInsideWeight a β N k (finiteExteriorPotential a N b c x₀ ξ) x * f x :=
  integral_finiteGibbsInsideLaw ha0 hbc N k
    (continuous_finiteExteriorPotential ha0 N b c x₀ ξ).continuousOn f

/-- Finite-circle canonical resampling operator $\gamma_{N,\Lambda}$ acting on
`CountingMeasure ℝ` via `resampleMap`. -/
def finiteCanonicalKernel (a β b c x₀ : ℝ) (N : ℕ) (ξ : CountingMeasure ℝ) :
    Measure (CountingMeasure ℝ) :=
  let k := ξ.countNat (Ioo b c)
  if k = 0 then Measure.dirac (ξ.restrict (Ioo b c)ᶜ)
  else (finiteInsideLaw a β b c x₀ N k ξ).map (resampleMap b c k ξ)

theorem finiteCanonicalKernel_def (a β b c x₀ : ℝ) (N : ℕ) (ξ : CountingMeasure ℝ) :
    finiteCanonicalKernel a β b c x₀ N ξ =
      let k := ξ.countNat (Ioo b c)
      if k = 0 then Measure.dirac (ξ.restrict (Ioo b c)ᶜ)
      else (finiteInsideLaw a β b c x₀ N k ξ).map (resampleMap b c k ξ) := by rfl

private lemma finiteLaw_zero_map {a β b c x₀ : ℝ} (hbc : b ≤ c) (N : ℕ) (ξ : CountingMeasure ℝ) :
    (finiteInsideLaw a β b c x₀ N 0 ξ).map (resampleMap b c 0 ξ) =
      Measure.dirac (ξ.restrict (Ioo b c)ᶜ) := by
  have hbox : canonicalBox b c 0 = Set.univ := by ext x; simp [canonicalBox_def]
  have hZ0 : finitePartitionFn a β b c N 0 (finiteExteriorPotential a N b c x₀ ξ) = 1 := by
    rw [finitePartitionFn_def, setIntegral_congr_fun (measurableSet_canonicalBox b c 0)
      (g := fun _ ↦ 1) fun _ _ ↦ by rw [finiteInsideWeight_def, finiteInsideEnergy_def]; simp,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_canonicalBox hbc 0]; simp
  rw [show resampleMap b c 0 ξ = fun _ ↦ ξ.restrict (Ioo b c)ᶜ from funext fun _ ↦ by
      rw [resampleMap_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero],
    finiteInsideLaw_def, finiteGibbsInsideLaw_def, hZ0,
    show (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal (finiteInsideWeight a β N 0 ((Icc b c).indicator
      (finiteExteriorPotential a N b c x₀ ξ)) x / 1)) = 1 from
      funext fun _ ↦ by rw [finiteInsideWeight_def, finiteInsideEnergy_def]; simp,
    hbox, Measure.restrict_univ, withDensity_one, Measure.map_const, ← hbox,
    volume_canonicalBox hbc 0]; simp

theorem finiteCanonicalKernel_apply_eq_map {a β b c x₀ : ℝ} (hbc : b < c) (N : ℕ)
    (ξ : CountingMeasure ℝ) :
    finiteCanonicalKernel a β b c x₀ N ξ =
      (finiteInsideLaw a β b c x₀ N (ξ.countNat (Ioo b c)) ξ).map
        (resampleMap b c (ξ.countNat (Ioo b c)) ξ) := by
  rw [finiteCanonicalKernel_def]; dsimp only; split_ifs with hk
  exacts [hk ▸ (finiteLaw_zero_map hbc.le N ξ).symm, rfl]

theorem isProbabilityMeasure_finiteCanonicalKernel {a β b c x₀ : ℝ} (ha0 : 0 < a) (hbc : b < c)
    (N : ℕ) (ξ : CountingMeasure ℝ) :
    IsProbabilityMeasure (finiteCanonicalKernel a β b c x₀ N ξ) := by
  have := isProbabilityMeasure_finiteInsideLaw (β := β) (x₀ := x₀) ha0 hbc N
    (ξ.countNat (Ioo b c)) ξ
  rw [finiteCanonicalKernel_apply_eq_map hbc]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_resampleMap b c (ξ.countNat (Ioo b c))).comp
      measurable_prodMk_left).aemeasurable).mpr inferInstance

theorem integral_finiteCanonicalKernel {a β b c x₀ : ℝ} (ha0 : 0 < a) (hbc : b < c) (N : ℕ)
    (ξ : CountingMeasure ℝ) {F : CountingMeasure ℝ → ℝ} (hF : Measurable F) :
    ∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ N ξ) =
      (finitePartitionFn a β b c N (ξ.countNat (Ioo b c))
        (finiteExteriorPotential a N b c x₀ ξ))⁻¹ *
        ∫ x in canonicalBox b c (ξ.countNat (Ioo b c)),
          finiteInsideWeight a β N (ξ.countNat (Ioo b c))
            (finiteExteriorPotential a N b c x₀ ξ) x *
          F (resampleMap b c (ξ.countNat (Ioo b c)) ξ x) := by
  have hm : Measurable (resampleMap b c (ξ.countNat (Ioo b c)) ξ) :=
    (measurable_resampleMap b c (ξ.countNat (Ioo b c))).comp measurable_prodMk_left
  rw [finiteCanonicalKernel_apply_eq_map hbc,
    integral_map hm.aemeasurable hF.stronglyMeasurable.aestronglyMeasurable,
    integral_finiteInsideLaw ha0 hbc]

private lemma measurable_finiteExteriorPotential_apply {a : ℝ} (ha0 : 0 < a) (N : ℕ)
    (b c x₀ x : ℝ) :
    Measurable fun η : CountingMeasure ℝ ↦ finiteExteriorPotential a N b c x₀ η x := by
  classical
  let R₀ : ℝ := (N : ℝ) / 2 + 1
  let J : Set ℝ := Icc (-R₀) R₀
  let t (n : ℕ) (z : ℝ) : ℝ :=
    max 0 (min 1 ((n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) + 1)) *
      max 0 (min 1 ((n + 1 : ℝ) * (((N : ℝ) / 2) - z))) *
      (1 - max 0 (min 1 ((n + 1 : ℝ) * (z - b))) *
        max 0 (min 1 ((n + 1 : ℝ) * (c - z))))
  have ht_cont (n : ℕ) : Continuous (t n) := by dsimp [t]; fun_prop
  have ht_Icc (n : ℕ) (z : ℝ) : t n z ∈ Icc 0 1 := by
    have h01 (u : ℝ) : max 0 (min 1 u) ∈ Icc 0 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have h1 := h01 ((n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) + 1)
    have h2 := h01 ((n + 1 : ℝ) * (((N : ℝ) / 2) - z))
    have h3 := h01 ((n + 1 : ℝ) * (z - b))
    have h4 := h01 ((n + 1 : ℝ) * (c - z))
    have h34_nn : 0 ≤ 1 - max 0 (min 1 ((n + 1 : ℝ) * (z - b))) *
        max 0 (min 1 ((n + 1 : ℝ) * (c - z))) :=
      sub_nonneg.mpr ((mul_le_mul h3.2 h4.2 h4.1 zero_le_one).trans_eq (mul_one 1))
    have h12 : max 0 (min 1 ((n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) + 1)) *
        max 0 (min 1 ((n + 1 : ℝ) * (((N : ℝ) / 2) - z))) ≤ 1 :=
      (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)
    have h34 : 1 - max 0 (min 1 ((n + 1 : ℝ) * (z - b))) *
        max 0 (min 1 ((n + 1 : ℝ) * (c - z))) ≤ 1 :=
      sub_le_self 1 (mul_nonneg h3.1 h4.1)
    dsimp [t]
    exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h34_nn,
      (mul_le_mul h12 h34 h34_nn zero_le_one).trans_eq (mul_one 1)⟩
  have htJ (n : ℕ) (z : ℝ) (hz : z ∉ J) : t n z = 0 := by
    dsimp only [J] at hz
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with h1 | h2
    · have hle : (n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) + 1 ≤ 0 := by
        have hz_lt : z - (-((N : ℝ) / 2)) < -1 := by dsimp only [R₀] at h1; linarith
        nlinarith [show (1 : ℝ) ≤ (n + 1 : ℝ) by exact_mod_cast Nat.succ_pos n]
      dsimp only [t]
      rw [max_eq_left (min_le_of_right_le hle), zero_mul, zero_mul]
    · have hle : (n + 1 : ℝ) * (((N : ℝ) / 2) - z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by dsimp only [R₀] at h2; linarith)
      dsimp only [t]
      rw [max_eq_left (min_le_of_right_le hle), mul_zero, zero_mul]
  have hdp_cont : Continuous fun z ↦ deltaPeriodic a N x x₀ z := by
    simp_rw [deltaPeriodic_def]
    exact ((continuous_periodicKernel ha0 N).comp (continuous_const.sub continuous_id)).sub
      ((continuous_periodicKernel ha0 N).comp (continuous_const.sub continuous_id))
  let f : ℕ → C_c(ℝ, ℝ) := fun n ↦
    ⟨⟨fun z ↦ t n z * deltaPeriodic a N x x₀ z, (ht_cont n).mul hdp_cont⟩,
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact J) fun z hz ↦
        not_not.mp (mt (htJ n z) hz)).mul_right⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact J).exists_bound_of_continuousOn hdp_cont.continuousOn
  refine measurable_of_tendsto_metrizable (f := fun n (η : CountingMeasure ℝ) ↦ ∫ z, f n z
    ∂(η : Measure ℝ)) (fun n ↦ (CountingMeasure.continuous_integral (f n)).measurable)
    (tendsto_pi_nhds.mpr fun η ↦ ?_)
  rw [finiteExteriorPotential_def,
    ← integral_indicator ((measurableSet_symmCell N).diff measurableSet_Ioo)]
  refine tendsto_integral_of_dominated_convergence (J.indicator fun _ ↦ max C 1)
    (fun n ↦ (f n).continuous.aestronglyMeasurable)
    ((integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
  · by_cases hz : z ∈ J
    · rw [indicator_of_mem hz, Real.norm_eq_abs]; change |t n z * deltaPeriodic a N x x₀ z| ≤ _
      rw [abs_mul, abs_of_nonneg (ht_Icc n z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ht_Icc n z).2).trans
        ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left C 1))
    · rw [indicator_of_notMem hz]; simp [f, htJ n z hz]
  · by_cases hz : z ∈ symmCell N \ Ioo b c
    · rw [indicator_of_mem hz]
      rw [Set.mem_sdiff, mem_symmCell] at hz
      rcases hz with ⟨⟨hz1, hz2⟩, hz_not⟩
      have h1 : ∀ᶠ n : ℕ in atTop,
          max 0 (min 1 ((n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) + 1)) = 1 := by
        refine Eventually.of_forall fun n ↦ ?_
        have hge : 1 ≤ (n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) + 1 := by
          have : 0 ≤ (n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hz1)
          linarith
        rw [min_eq_left hge, max_eq_right zero_le_one]
      have h2 : ∀ᶠ n : ℕ in atTop, max 0 (min 1 ((n + 1 : ℝ) * (((N : ℝ) / 2) - z))) = 1 := by
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / (((N : ℝ) / 2) - z))
        refine eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
        have hle1 : 1 ≤ (n + 1 : ℝ) * (((N : ℝ) / 2) - z) :=
          (div_lt_iff₀ (sub_pos.mpr hz2)).mp (hM.trans_le
            (by exact_mod_cast hn.trans (Nat.le_succ _))) |>.le
        rw [min_eq_left hle1, max_eq_right zero_le_one]
      have h3 : ∀ᶠ n : ℕ in atTop, max 0 (min 1 ((n + 1 : ℝ) * (z - b))) *
          max 0 (min 1 ((n + 1 : ℝ) * (c - z))) = 0 := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz_not
        refine Eventually.of_forall fun n ↦ ?_
        rcases hz_not with hzb | hzc
        · have hle : (n + 1 : ℝ) * (z - b) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          rw [max_eq_left (min_le_of_right_le hle), zero_mul]
        · have hle : (n + 1 : ℝ) * (c - z) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          rw [max_eq_left (min_le_of_right_le hle), mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
      change deltaPeriodic a N x x₀ z = t n z * deltaPeriodic a N x x₀ z
      dsimp [t]; rw [hn1, hn2, hn3]; ring
    · rw [indicator_of_notMem hz]
      rw [Set.mem_sdiff, not_and_or] at hz
      rcases hz with hz_out | hz_in
      · rw [symmCell_def, mem_Ico, not_and_or, not_le, not_lt] at hz_out
        rcases hz_out with hlt | hge
        · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (-((N : ℝ) / 2) - z))
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩)
          have h1 : 1 ≤ (n + 1 : ℝ) * (-((N : ℝ) / 2) - z) :=
            (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hM.trans_le
              (by exact_mod_cast hn.trans (Nat.le_succ _))) |>.le
          have hle : (n + 1 : ℝ) * (z - (-((N : ℝ) / 2))) + 1 ≤ 0 := by linarith
          change (0 : ℝ) = t n z * deltaPeriodic a N x x₀ z
          dsimp [t]; rw [max_eq_left (min_le_of_right_le hle)]; ring
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
          have hle : (n + 1 : ℝ) * (((N : ℝ) / 2) - z) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          change (0 : ℝ) = t n z * deltaPeriodic a N x x₀ z
          dsimp [t]; rw [max_eq_left (min_le_of_right_le hle)]; ring
      · rw [not_not, mem_Ioo] at hz_in
        obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / (z - b))
        obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / (c - z))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max M₁ M₂, fun n hn ↦ ?_⟩)
        have hle1 : 1 ≤ (n + 1 : ℝ) * (z - b) :=
          (div_lt_iff₀ (sub_pos.mpr hz_in.1)).mp (hM₁.trans_le
            (by exact_mod_cast (le_max_left M₁ M₂).trans (hn.trans (Nat.le_succ _)))) |>.le
        have hle2 : 1 ≤ (n + 1 : ℝ) * (c - z) :=
          (div_lt_iff₀ (sub_pos.mpr hz_in.2)).mp (hM₂.trans_le
            (by exact_mod_cast (le_max_right M₁ M₂).trans (hn.trans (Nat.le_succ _)))) |>.le
        change (0 : ℝ) = t n z * deltaPeriodic a N x x₀ z
        dsimp [t]; rw [min_eq_left hle1, max_eq_right zero_le_one,
          min_eq_left hle2, max_eq_right zero_le_one]; ring

private lemma measurable_uncurry_finiteExteriorPotential {a : ℝ} (ha0 : 0 < a) (N : ℕ)
    (b c x₀ : ℝ) :
    Measurable fun p : CountingMeasure ℝ × ℝ ↦ finiteExteriorPotential a N b c x₀ p.1 p.2 := by
  let P := finiteExteriorPotential a N b c x₀
  let app (k : ℕ) (x : ℝ) : ℝ := (⌊(2 : ℝ) ^ k * x⌋ : ℝ) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k (p : CountingMeasure ℝ × ℝ) ↦
    P p.1 (app k p.2)) (fun k s hs ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨η, x⟩ ↦ ?_)
  · rw [show (fun p : CountingMeasure ℝ × ℝ ↦ P p.1 (app k p.2)) ⁻¹' s = ⋃ n : ℤ,
        {η | P η ((n : ℝ) / (2 : ℝ) ^ k) ∈ s} ×ˢ {x : ℝ | ⌊(2 : ℝ) ^ k * x⌋ = n} by
      ext ⟨η, x⟩; simp [app]]
    exact .iUnion fun n ↦ (measurable_finiteExteriorPotential_apply ha0 N b c x₀ _ hs).prod
      ((Int.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton n))
  · refine (continuous_finiteExteriorPotential ha0 N b c x₀ η).continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)))
    let y := (2 : ℝ) ^ k * x; have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [Real.norm_eq_abs, show app k x - x = ((⌊y⌋ : ℝ) - y) / (2 : ℝ) ^ k by
      dsimp [app, y]; field_simp [h2.ne'], abs_div, abs_of_pos h2, one_div]
    exact (div_le_div_of_nonneg_right (b := 1) (abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y],
      by linarith [Int.floor_le y]⟩) h2.le).trans_eq (by rw [one_div, inv_pow])

private lemma measurable_nat_index {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → ℕ} (hg : Measurable g) {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) :
    Measurable fun a ↦ f (g a) a := fun s hs ↦ by
  rw [show (fun a ↦ f (g a) a) ⁻¹' s = ⋃ k : ℕ, {a | g a = k} ∩ {a | f k a ∈ s} by ext a; simp]
  exact .iUnion fun k ↦ (hg (measurableSet_singleton k)).inter (hf k hs)

private noncomputable def finiteSectorMeas (a β b c x₀ : ℝ) (N k : ℕ) (η : CountingMeasure ℝ) :
    Measure (CountingMeasure ℝ) :=
  (finiteInsideLaw a β b c x₀ N k η).map (fun x ↦ η + ∑ i : Fin k, dirac (x i))

private lemma measurable_finiteSectorMeas {a β b c x₀ : ℝ} (ha0 : 0 < a) (hbc : b < c)
    (N k : ℕ) : Measurable (finiteSectorMeas a β b c x₀ N k) := by
  let κ : ProbabilityTheory.Kernel (CountingMeasure ℝ) (Fin k → ℝ) :=
    ProbabilityTheory.Kernel.const _ (volume.restrict (canonicalBox b c k))
  let W := finiteExteriorPotential a N b c x₀
  let Z η := ENNReal.ofReal (finitePartitionFn a β b c N k (W η))
  let w (p : CountingMeasure ℝ × (Fin k → ℝ)) :=
    ENNReal.ofReal (finiteInsideWeight a β N k (W p.1) p.2)
  have hw : Measurable w := by
    simp_rw [w, finiteInsideWeight_def, finiteInsideEnergy_def]
    exact (Real.measurable_exp.comp (measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ (cont_periodicPairTerm ha0 N k i j).measurable.comp
        measurable_snd).add (Finset.measurable_sum _ fun i _ ↦
      (measurable_uncurry_finiteExteriorPotential ha0 N b c x₀).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))))).ennreal_ofReal
  have hZ : Measurable Z := (funext fun η ↦ by
    dsimp only [Z]; rw [ProbabilityTheory.Kernel.const_apply, finitePartitionFn_def,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_finiteInsideWeight a β b c ha0 N k
        (continuous_finiteExteriorPotential ha0 N b c x₀ η).continuousOn)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] :
    Z = fun η ↦ ∫⁻ x, w (η, x) ∂κ η) ▸ Measurable.lintegral_kernel_prod_right' hw
  have hdirac_cont : Continuous (dirac : ℝ → CountingMeasure ℝ) :=
    continuous_iff_continuousAt.mpr fun x ↦ CountingMeasure.tendsto_iff_forall_integral_tendsto.mpr
      fun f ↦ by simpa [CountingMeasure.toMeasure_dirac] using f.continuous.tendsto x
  let addFn (p : CountingMeasure ℝ × (Fin k → ℝ)) := p.1 + ∑ i : Fin k, dirac (p.2 i)
  have hadd : Measurable addFn := measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
    hdirac_cont.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  rw [show (fun η ↦ finiteSectorMeas a β b c x₀ N k η s) = fun η ↦ (Z η)⁻¹ *
      ∫⁻ x, w (η, x) * s.indicator 1 (addFn (η, x)) ∂κ η from funext fun η ↦ by
    have hadd_η : Measurable fun x ↦ addFn (η, x) := hadd.comp measurable_prodMk_left
    have hZ_pos := finitePartitionFn_pos (β := β) ha0 hbc N k
      (continuous_finiteExteriorPotential ha0 N b c x₀ η).continuousOn
    have hW_meas : Measurable ((Icc b c).indicator (W η)) :=
      (show (Icc b c).indicator (W η) = (Icc b c).piecewise (W η) 0 by
        ext; simp [Set.piecewise, Set.indicator]) ▸
        (continuous_finiteExteriorPotential ha0 N b c x₀ η).continuousOn.measurable_piecewise
          continuousOn_const measurableSet_Icc
    rw [finiteSectorMeas, Measure.map_apply hadd_η hs, ← lintegral_indicator_one (hadd_η hs),
      finiteInsideLaw_def, finiteGibbsInsideLaw_def,
      lintegral_withDensity_eq_lintegral_mul _
        (((measurable_finiteInsideWeight ha0 N k hW_meas).div_const _).ennreal_ofReal)
        (measurable_one.indicator (hadd_η hs))]
    dsimp only [Pi.mul_apply, κ, ProbabilityTheory.Kernel.const_apply, Z]
    rw [setLIntegral_congr_fun (measurableSet_canonicalBox b c k)
      (g := fun x ↦ (ENNReal.ofReal (finitePartitionFn a β b c N k (W η)))⁻¹ *
        (w (η, x) * s.indicator 1 (addFn (η, x)))) fun x hx ↦ by
        dsimp only [w, W]
        rw [finiteInsideWeight_ind hx, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
          ENNReal.ofReal_inv_of_pos hZ_pos, mul_assoc]
        rfl,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ_pos).ne')]]
  exact hZ.inv.mul (Measurable.lintegral_kernel_prod_right'
    (hw.mul ((measurable_one.indicator hs).comp hadd)))

theorem measurable_finiteCanonicalKernel {a β b c x₀ : ℝ} (ha0 : 0 < a) (hbc : b < c) (N : ℕ) :
    Measurable (finiteCanonicalKernel a β b c x₀ N) := by
  have heq : finiteCanonicalKernel a β b c x₀ N = fun ξ ↦
      finiteSectorMeas a β b c x₀ N (ξ.countNat (Ioo b c)) (ξ.restrict (Ioo b c)ᶜ) := by
    funext ξ
    rw [finiteCanonicalKernel_apply_eq_map hbc, finiteSectorMeas, finiteInsideLaw_def,
      finiteInsideLaw_def, funext (resampleMap_def b c _ ξ)]
    congr 2
    funext x
    simp only [finiteExteriorPotential_eq_setIntegral_restrict_compl,
      CountingMeasure.toMeasure_restrict, Measure.restrict_restrict measurableSet_Ioo.compl,
      inter_self]
  rw [heq]
  exact measurable_nat_index (CountingMeasure.measurable_countNat measurableSet_Ioo) fun k ↦
    (measurable_finiteSectorMeas ha0 hbc N k).comp
      (CountingMeasure.measurable_restrict measurableSet_Ioo.compl)

/-! ### 2. Energy Convergence, TV Bound, Replacement Continuity, and $L^1$ Operator Limit -/

private lemma sum_fin_lt_one (k : ℕ) :
    (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ℝ) else 0) =
      (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    have hlast : ∀ i : Fin n, ¬ (Fin.last n < i.castSucc) := fun i ↦
      not_lt.mpr (Fin.le_last i.castSucc)
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, lt_irrefl, hlast, ↓reduceIte,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      add_zero, ih]
    push_cast
    ring

/-- Deterministic uniform energy difference bound between $E_{N,k}$ and $E_{\Lambda,k}$ on
$[b, c]^k$. -/
theorem abs_finiteInsideEnergy_sub_canonicalEnergy_le {a b c R δ_W : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hsub : Ioo b c ⊆ Icc (-R) R) (hbc : b < c) {N : ℕ}
    (hLN : 8 * R ≤ (N : ℝ)) (k : ℕ) {W_N W : ℝ → ℝ}
    (hW : ∀ y ∈ Icc b c, |W_N y - W y| ≤ δ_W) {x : Fin k → ℝ}
    (hx : ∀ i : Fin k, x i ∈ Icc b c) :
    |finiteInsideEnergy a N k W_N x - canonicalEnergy a k W x| ≤
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * (kernelBoundConst a * (2 * R) ^ 2 * (N : ℝ) ^ (a - 2)) +
        (k : ℝ) * δ_W := by
  have hmid : (b + c) / 2 ∈ Ioo b c := ⟨by linarith, by linarith⟩
  have hR_pos : 0 < R := by
    have h1 := hsub (show (3 * b + c) / 4 ∈ Ioo b c from ⟨by linarith, by linarith⟩)
    have h2 := hsub (show (b + 3 * c) / 4 ∈ Ioo b c from ⟨by linarith, by linarith⟩)
    linarith [h1.1, h2.2]
  have h2R_pos : 0 < 2 * R := by positivity
  have h4_2R : 4 * (2 * R) ≤ (N : ℝ) := by linarith
  have hIcc_sub : Icc b c ⊆ Icc (-R) R := by
    intro y hy
    have hb : -R ≤ b := by
      by_contra hlt; push Not at hlt
      let z := min ((b + c) / 2) ((-R + b) / 2)
      have hz : z ∈ Ioo b c := ⟨lt_min hmid.1 (by linarith), min_lt_of_left_lt hmid.2⟩
      have := (hsub hz).1
      have : z ≤ (-R + b) / 2 := min_le_right _ _
      linarith
    have hc : c ≤ R := by
      by_contra hlt; push Not at hlt
      let z := max ((b + c) / 2) ((c + R) / 2)
      have hz : z ∈ Ioo b c := ⟨lt_max_of_lt_left hmid.1, max_lt hmid.2 (by linarith)⟩
      have := (hsub hz).2
      have : (c + R) / 2 ≤ z := le_max_right _ _
      linarith
    exact ⟨hb.trans hy.1, hy.2.trans hc⟩
  let C_ker : ℝ := kernelBoundConst a * (2 * R) ^ 2 * (N : ℝ) ^ (a - 2)
  have hC_nn : 0 ≤ C_ker := by
    have := kernelBoundConst_pos (a := a); dsimp [C_ker]; positivity
  rw [finiteInsideEnergy_def, canonicalEnergy_def, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin k, |(∑ j : Fin k, if i < j then
            periodicKernel a N (x i - x j) - periodicKernel a N 0 else 0) -
          ∑ j : Fin k, if i < j then lineKernel a (x i - x j) else 0|
        ≤ ∑ i : Fin k, ∑ j : Fin k, (if i < j then (1 : ℝ) else 0) * C_ker := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte, one_mul]
            have hxi := hIcc_sub (hx i)
            have hxj := hIcc_sub (hx j)
            have hdiff : |x i - x j| ≤ 2 * R := abs_le.mpr ⟨by linarith [hxi.1, hxj.2],
              by linarith [hxi.2, hxj.1]⟩
            exact periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 h2R_pos h4_2R hdiff
          · simp [hij]
      _ = ((k : ℝ) * ((k : ℝ) - 1) / 2) * C_ker := by
          simp_rw [← Finset.sum_mul, sum_fin_lt_one]
  · rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      hW (x i) (hx i)).trans_eq (by simp))

/-- Exponential-tilt total variation / expectation comparison for two Gibbs densities on the same
domain. -/
theorem abs_integral_gibbs_sub_le_of_energy_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {E' E : α → ℝ}
    {β δ M_f : ℝ} (hδ : 0 ≤ δ) (hMf : 0 ≤ M_f)
    (hE_diff : ∀ x ∈ S, |E' x - E x| ≤ δ)
    {Z' Z : ℝ} (hZ' : Z' = ∫ x in S, Real.exp (-β * E' x) ∂μ)
    (hZ : Z = ∫ x in S, Real.exp (-β * E x) ∂μ)
    (hZ'_pos : 0 < Z') (hZ_pos : 0 < Z)
    (hint' : IntegrableOn (fun x ↦ Real.exp (-β * E' x)) S μ)
    (hint : IntegrableOn (fun x ↦ Real.exp (-β * E x)) S μ)
    {f : α → ℝ} (hf_meas : AEStronglyMeasurable f (μ.restrict S))
    (hf_bd : ∀ x ∈ S, |f x| ≤ M_f) :
    |Z'⁻¹ * ∫ x in S, Real.exp (-β * E' x) * f x ∂μ -
        Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ| ≤
      2 * M_f * min 1 (Real.exp (2 * |β| * δ) - 1) := by
  let u : ℝ := |β| * δ
  have hu : 0 ≤ u := mul_nonneg (abs_nonneg β) hδ
  have hw_ratio : ∀ x ∈ S,
      Real.exp (-u) * Real.exp (-β * E x) ≤ Real.exp (-β * E' x) ∧
        Real.exp (-β * E' x) ≤ Real.exp u * Real.exp (-β * E x) := by
    intro x hx
    have habs : |-β * E' x - -β * E x| ≤ u := by
      rw [show -β * E' x - -β * E x = (-β) * (E' x - E x) by ring, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (hE_diff x hx) (abs_nonneg β)
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  have hZ_lo : Real.exp (-u) * Z ≤ Z' := by
    rw [hZ, hZ', ← integral_const_mul]
    exact setIntegral_mono_on (hint.const_mul _) hint' hS fun x hx ↦ (hw_ratio x hx).1
  have hZ_hi : Z' ≤ Real.exp u * Z := by
    rw [hZ, hZ', ← integral_const_mul]
    exact setIntegral_mono_on hint' (hint.const_mul _) hS fun x hx ↦ (hw_ratio x hx).2
  have hdens_diff : ∀ x ∈ S,
      |Real.exp (-β * E' x) / Z' - Real.exp (-β * E x) / Z| ≤
        (Real.exp (2 * u) - 1) * (Real.exp (-β * E x) / Z) := by
    intro x hx
    have hwx_pos : 0 < Real.exp (-β * E x) := Real.exp_pos _
    have hdiv_pos : 0 < Real.exp (-β * E x) / Z := div_pos hwx_pos hZ_pos
    have hhi : Real.exp (-β * E' x) / Z' ≤ Real.exp (2 * u) * (Real.exp (-β * E x) / Z) := by
      rw [div_le_iff₀ hZ'_pos]
      calc Real.exp (-β * E' x) ≤ Real.exp u * Real.exp (-β * E x) := (hw_ratio x hx).2
        _ = (Real.exp (2 * u) * (Real.exp (-β * E x) / Z)) * (Real.exp (-u) * Z) := by
            rw [show 2 * u = u + u by ring, Real.exp_add, Real.exp_neg]
            field_simp [hZ_pos.ne', (Real.exp_pos u).ne']
        _ ≤ (Real.exp (2 * u) * (Real.exp (-β * E x) / Z)) * Z' :=
            mul_le_mul_of_nonneg_left hZ_lo (by positivity)
    have hlo : Real.exp (-(2 * u)) * (Real.exp (-β * E x) / Z) ≤ Real.exp (-β * E' x) / Z' := by
      rw [le_div_iff₀ hZ'_pos]
      calc (Real.exp (-(2 * u)) * (Real.exp (-β * E x) / Z)) * Z'
          ≤ (Real.exp (-(2 * u)) * (Real.exp (-β * E x) / Z)) * (Real.exp u * Z) :=
              mul_le_mul_of_nonneg_left hZ_hi (by positivity)
        _ = Real.exp (-u) * Real.exp (-β * E x) := by
              rw [show -(2 * u) = -u + -u by ring, Real.exp_add]
              field_simp [hZ_pos.ne']
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp (-β * E' x) := (hw_ratio x hx).1
    have h1_sub : 1 - Real.exp (-(2 * u)) ≤ Real.exp (2 * u) - 1 := by
      have hexp_ge : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by positivity)
      have hprod : Real.exp (-(2 * u)) * Real.exp (2 * u) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(2 * u))]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  have hsingle (W_fn : α → ℝ) (Z_val : ℝ) (hZ_eq : Z_val = ∫ x in S, W_fn x ∂μ)
      (hZ_p : 0 < Z_val) (hW_nn : ∀ x, 0 ≤ W_fn x) (hW_int : IntegrableOn W_fn S μ) :
      |Z_val⁻¹ * ∫ x in S, W_fn x * f x ∂μ| ≤ M_f := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_p), inv_mul_le_iff₀ hZ_p, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h_int_norm : IntegrableOn (fun x ↦ W_fn x * M_f) S μ := hW_int.mul_const M_f
    have hWf_int : IntegrableOn (fun x ↦ W_fn x * f x) S μ :=
      (hW_int.bdd_mul hf_meas (ae_restrict_of_forall_mem hS fun x hx ↦
        Real.norm_eq_abs _ ▸ hf_bd x hx)).congr (ae_of_all _ fun x ↦ mul_comm _ _)
    refine (setIntegral_mono_on hWf_int.norm h_int_norm hS fun x hx ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn x)]
      exact mul_le_mul_of_nonneg_left (hf_bd x hx) (hW_nn x)
    · rw [integral_mul_const, ← hZ_eq, mul_comm]
  have hbd_two :
      |Z'⁻¹ * ∫ x in S, Real.exp (-β * E' x) * f x ∂μ -
        Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ| ≤ 2 * M_f := by
    have h1 := hsingle (fun x ↦ Real.exp (-β * E' x)) Z' hZ' hZ'_pos
      (fun _ ↦ (Real.exp_pos _).le) hint'
    have h2 := hsingle (fun x ↦ Real.exp (-β * E x)) Z hZ hZ_pos
      (fun _ ↦ (Real.exp_pos _).le) hint
    linarith [abs_sub (Z'⁻¹ * ∫ x in S, Real.exp (-β * E' x) * f x ∂μ)
      (Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ)]
  have hbd_exp :
      |Z'⁻¹ * ∫ x in S, Real.exp (-β * E' x) * f x ∂μ -
        Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ| ≤
        2 * M_f * (Real.exp (2 * u) - 1) := by
    have hint'_f : IntegrableOn (fun x ↦ Real.exp (-β * E' x) * f x) S μ :=
      (hint'.bdd_mul hf_meas (ae_restrict_of_forall_mem hS fun x hx ↦
        Real.norm_eq_abs _ ▸ hf_bd x hx)).congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hint_f : IntegrableOn (fun x ↦ Real.exp (-β * E x) * f x) S μ :=
      (hint.bdd_mul hf_meas (ae_restrict_of_forall_mem hS fun x hx ↦
        Real.norm_eq_abs _ ▸ hf_bd x hx)).congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hrew :
        Z'⁻¹ * ∫ x in S, Real.exp (-β * E' x) * f x ∂μ -
          Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ =
        ∫ x in S, (Real.exp (-β * E' x) / Z' - Real.exp (-β * E x) / Z) * f x ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hint'_f.const_mul _) (hint_f.const_mul _)]
      refine setIntegral_congr_fun hS fun x _ ↦ ?_
      ring
    rw [hrew, ← Real.norm_eq_abs]
    have hmaj_int : IntegrableOn (fun x ↦
        (Real.exp (2 * u) - 1) * M_f * (Real.exp (-β * E x) / Z)) S μ :=
      (hint.div_const Z).const_mul _
    have hlhs_int : IntegrableOn (fun x ↦
        (Real.exp (-β * E' x) / Z' - Real.exp (-β * E x) / Z) * f x) S μ :=
      (((hint'.div_const Z').sub (hint.div_const Z)).bdd_mul hf_meas
        (ae_restrict_of_forall_mem hS fun x hx ↦ Real.norm_eq_abs _ ▸ hf_bd x hx)).congr
          (ae_of_all _ fun x ↦ mul_comm _ _)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hlhs_int.norm hmaj_int hS fun x hx ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_mul]
      calc |Real.exp (-β * E' x) / Z' - Real.exp (-β * E x) / Z| * |f x|
          ≤ ((Real.exp (2 * u) - 1) * (Real.exp (-β * E x) / Z)) * M_f :=
            mul_le_mul (hdens_diff x hx) (hf_bd x hx) (abs_nonneg _)
              (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity))
        _ = (Real.exp (2 * u) - 1) * M_f * (Real.exp (-β * E x) / Z) := by ring
    · rw [integral_const_mul, integral_div, ← hZ, div_self hZ_pos.ne', mul_one]
      have hexp_nn : 0 ≤ Real.exp (2 * u) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
      nlinarith [hMf]
  have hmin :
      |Z'⁻¹ * ∫ x in S, Real.exp (-β * E' x) * f x ∂μ -
        Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ| ≤
        min (2 * M_f) (2 * M_f * (Real.exp (2 * u) - 1)) :=
    le_min hbd_two hbd_exp
  rw [show min (2 * M_f) (2 * M_f * (Real.exp (2 * u) - 1)) =
      min (2 * M_f * 1) (2 * M_f * (Real.exp (2 * u) - 1)) by rw [mul_one],
    ← mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * M_f),
    show 2 * u = 2 * |β| * δ by dsimp [u]; ring] at hmin
  exact hmin

/-- Local replacement continuity: if `η_seq n → η` vaguely
in `CountingMeasure ℝ` and `F` is continuous, then `F (η_seq n + ∑ i, δ_{x_i})` converges to
`F (η + ∑ i, δ_{x_i})` uniformly for `x ∈ [b, c]^k`. -/
theorem tendsto_sup_abs_add_dirac_of_tendsto {η_seq : ℕ → CountingMeasure ℝ}
    {η : CountingMeasure ℝ} (hη : Tendsto η_seq atTop (𝓝 η))
    {F : CountingMeasure ℝ → ℝ} (hF : Continuous F) (b c : ℝ) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Fin k → ℝ, (∀ i, x i ∈ Icc b c) →
      |F (η_seq n + ∑ i : Fin k, dirac (x i)) - F (η + ∑ i : Fin k, dirac (x i))| ≤ ε := by
  classical
  intro ε hε
  let K_box : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Icc b c)
  have hK_box : IsCompact K_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdirac_cont : Continuous (dirac : ℝ → CountingMeasure ℝ) :=
    continuous_iff_continuousAt.mpr fun x ↦ CountingMeasure.tendsto_iff_forall_integral_tendsto.mpr
      fun f ↦ by simpa [CountingMeasure.toMeasure_dirac] using f.continuous.tendsto x
  let G : CountingMeasure ℝ × (Fin k → ℝ) → ℝ :=
    fun p ↦ F (p.1 + ∑ i : Fin k, dirac (p.2 i))
  have hG_cont : Continuous G := hF.comp (continuous_fst.add
    (continuous_finsetSum _ fun i _ ↦ hdirac_cont.comp ((continuous_apply i).comp continuous_snd)))
  have hpt : ∀ x ∈ K_box, ∃ U ∈ 𝓝 η, ∃ V ∈ 𝓝 x,
      ∀ η' ∈ U, ∀ y ∈ V, |G (η', y) - G (η, y)| < ε := by
    intro x _
    have hpre : (fun p : CountingMeasure ℝ × (Fin k → ℝ) ↦ |G p - G (η, x)|) ⁻¹' Iio (ε / 2) ∈
        𝓝 (η, x) :=
      ((hG_cont.sub continuous_const).abs.continuousAt (x := (η, x))).preimage_mem_nhds
        (Iio_mem_nhds (by dsimp only [G]; simp [half_pos hε]))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U, hU, V, hV, hUV⟩ := hpre
    refine ⟨U, hU, V, hV, fun η' hη' y hy ↦ ?_⟩
    have h1 : |G (η', y) - G (η, x)| < ε / 2 := hUV ⟨hη', hy⟩
    have h2 : |G (η, y) - G (η, x)| < ε / 2 := hUV ⟨mem_of_mem_nhds hU, hy⟩
    have := abs_sub (G (η', y) - G (η, x)) (G (η, y) - G (η, x))
    rw [sub_sub_sub_cancel_right] at this
    linarith
  choose U hU V hV hUV using fun x (hx : x ∈ K_box) ↦ hpt x hx
  obtain ⟨s, hsK, hs⟩ := hK_box.elim_nhds_subcover
    (fun x ↦ if hx : x ∈ K_box then V x hx else Set.univ) (fun x hx ↦ by simp [hx, hV x hx])
  let U_all : Set (CountingMeasure ℝ) := ⋂ x ∈ s, if hx : x ∈ K_box then U x hx else Set.univ
  have hU_all : U_all ∈ 𝓝 η :=
    (biInter_finset_mem s).mpr fun x _ ↦ by
      by_cases hx : x ∈ K_box
      · simp [hx, hU x hx]
      · simp [hx]
  filter_upwards [hη hU_all] with n hn x hx
  have hx_cov := hs (fun i _ ↦ hx i)
  simp only [mem_iUnion, exists_prop] at hx_cov
  obtain ⟨x₀, hx₀s, hyV⟩ := hx_cov
  have hx₀K : x₀ ∈ K_box := hsK x₀ hx₀s
  simp only [hx₀K, ↓reduceDIte] at hyV
  have hnU : η_seq n ∈ U x₀ hx₀K := by
    have h1 := mem_iInter₂.mp hn x₀ hx₀s
    simpa [hx₀K] using h1
  exact (hUV x₀ hx₀K (η_seq n) hnU x hyV).le

/-- $L^1$ operator convergence $\gamma_{N_n, \Lambda} F(\xi_n) \to \gamma_\Lambda F(\xi)$ along a
joint Skorokhod coupling. -/
theorem tendsto_l1_finiteCanonicalKernel_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a β b c x₀ K c_tail : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c) (hK : 0 ≤ K) (hc : 0 < c_tail)
    {N_seq : ℕ → ℕ} (hN_seq : Tendsto N_seq atTop atTop)
    {U_seq : ℕ → Ω → ℝ} (hU_meas : ∀ n, Measurable (U_seq n)) (hU_mem : ∀ n ω, U_seq n ω ∈ Icc 0 1)
    {q_seq : ℕ → ℤ → Ω → ℝ} (hq_meas : ∀ n j, Measurable (q_seq n j))
    (hq_sq : ∀ n j, Integrable (fun ω ↦ (q_seq n j ω) ^ 2) P)
    (hq_bd : ∀ n j, ∫ ω, (q_seq n j ω) ^ 2 ∂P ≤ K)
    (hq_per : ∀ n, ∀ᵐ ω ∂P, ∀ j : ℤ, q_seq n (j + (N_seq n : ℤ)) ω = q_seq n j ω)
    {ξ_seq : ℕ → Ω → CountingMeasure ℝ} (hξ_seq_meas : ∀ n, Measurable (ξ_seq n))
    (hξ_seq_match : ∀ n, ∀ᵐ ω ∂P,
      ξ_seq n ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U_seq n ω + q_seq n j ω))
    {U : Ω → ℝ} (hU : Measurable U) (hU_lim_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_tail : ∀ j : ℤ, ∀ t ≥ 0, P.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c_tail * t))
    {ξ : Ω → CountingMeasure ℝ} (hξ_meas : Measurable ξ)
    (hξ_match : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hU_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U_seq n ω) atTop (𝓝 (U ω)))
    (hq_tendsto : ∀ j : ℤ, ∀ᵐ ω ∂P, Tendsto (fun n ↦ q_seq n j ω) atTop (𝓝 (q j ω)))
    (hξ_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ξ_seq n ω) atTop (𝓝 (ξ ω)))
    (hb_ne : ∀ᵐ ω ∂P, (ξ ω : Measure ℝ) {b} = 0)
    (hc_ne : ∀ᵐ ω ∂P, (ξ ω : Measure ℝ) {c} = 0)
    {F : CountingMeasure ℝ → ℝ} (hF_cont : Continuous F) {C_F : ℝ}
    (hF_bd : ∀ ω, |F ω| ≤ C_F) :
    Tendsto (fun n ↦ ∫ ω,
        |(∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω))) -
          (∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc (ξ ω)))| ∂P)
      atTop (𝓝 0) := by
  have hCF_nn : 0 ≤ C_F := (abs_nonneg (F 0)).trans (hF_bd 0)
  let R : ℝ := max (max |b| |c|) |x₀| + 1
  have hR_pos : 0 < R := by positivity
  have hsub : Ioo b c ⊆ Icc (-R) R := fun y hy ↦ by
    have hb : -R ≤ b := by
      linarith [(abs_le.mp ((le_max_left |b| |c|).trans (le_max_left _ |x₀|))).1]
    have hc : c ≤ R := by
      linarith [(abs_le.mp ((le_max_right |b| |c|).trans (le_max_left _ |x₀|))).2]
    exact ⟨hb.trans hy.1.le, hy.2.le.trans hc⟩
  have hIcc_sub : Icc b c ⊆ Icc (-R) R := fun y hy ↦ by
    have hb : -R ≤ b := by
      linarith [(abs_le.mp ((le_max_left |b| |c|).trans (le_max_left _ |x₀|))).1]
    have hc : c ≤ R := by
      linarith [(abs_le.mp ((le_max_right |b| |c|).trans (le_max_left _ |x₀|))).2]
    exact ⟨hb.trans hy.1, hy.2.trans hc⟩
  have hx₀_mem : x₀ ∈ Icc (-R) R := by
    have h1 := abs_le.mp (le_max_right (max |b| |c|) |x₀|)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hae_del := ae_deletedLinePotential_eq_canonicalExteriorPotential
    (x₀ := x₀) ha0 ha1 hbc hc (Eventually.of_forall hU_lim_mem) hq_tail
  have hae_cnt := ae_count_stability hξ_tendsto hbc hb_ne hc_ne
  let Δ : ℕ → Ω → ℝ := fun n ω ↦
    |(∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω))) -
      (∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc (ξ ω)))|
  have hΔ_bd : ∀ n ω, Δ n ω ≤ 2 * C_F := fun n ω ↦ by
    have _ := isProbabilityMeasure_finiteCanonicalKernel (β := β) (x₀ := x₀) ha0 hbc
      (N_seq n) (ξ_seq n ω)
    have h1 : |∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω))| ≤ C_F := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
        abs_nonneg _) (integrable_const C_F) (ae_of_all _ hF_bd)).trans_eq ?_)
      simp
    have h2 : |∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc (ξ ω))| ≤ C_F := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
        abs_nonneg _) (integrable_const C_F) (ae_of_all _ hF_bd)).trans_eq ?_)
      simp
    have := abs_sub (∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω)))
      (∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc (ξ ω)))
    linarith
  have hΔ_meas : ∀ n, Measurable (Δ n) := fun n ↦ by
    let κ : ProbabilityTheory.Kernel (CountingMeasure ℝ) (CountingMeasure ℝ) :=
      ⟨finiteCanonicalKernel a β b c x₀ (N_seq n),
        measurable_finiteCanonicalKernel ha0 hbc (N_seq n)⟩
    have hm1 : Measurable fun η : CountingMeasure ℝ ↦
        ∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) η) :=
      hF_cont.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable
    have hm2 : Measurable fun η : CountingMeasure ℝ ↦
        ∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc η) :=
      hF_cont.stronglyMeasurable.integral_kernel.measurable
    exact continuous_abs.measurable.comp ((hm1.comp (hξ_seq_meas n)).sub (hm2.comp hξ_meas))
  have hΔ_int : ∀ n, Integrable (Δ n) P := fun n ↦
    (integrable_const (2 * C_F)).mono' (hΔ_meas n).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hΔ_bd n ω)
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp_rw [Real.dist_eq, sub_zero]
  by_cases hCF0 : C_F = 0
  · refine Eventually.of_forall fun n ↦ ?_
    have h0 : ∫ ω, Δ n ω ∂P = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
      have hle := hΔ_bd n ω; rw [hCF0, mul_zero] at hle
      exact le_antisymm hle (abs_nonneg _)
    change |∫ ω, Δ n ω ∂P| < ε
    rw [h0, abs_zero]; exact hε
  have hq_lim_mom : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P ∧ ∫ ω, (q j ω) ^ 2 ∂P ≤ K :=
    fun j ↦ integrable_sq_and_bound_of_ae_tendsto hK (fun n ↦ hq_meas n j) (fun n ↦ hq_sq n j)
      (fun n ↦ hq_bd n j) (hq j) (hq_tendsto j)
  have hae_sum := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_lim_mem
    hq (fun j ↦ (hq_lim_mom j).1) (fun j ↦ (hq_lim_mom j).2)
  have hCF_pos : 0 < C_F := lt_of_le_of_ne hCF_nn (Ne.symm hCF0)
  let δ_prob : ℝ := ε / (12 * C_F)
  have hδ_prob_pos : 0 < δ_prob := by positivity
  have ht_cnt : Tendsto (fun m : ℕ ↦ P.real {ω | m < (ξ ω).countNat (Ioo b c)}) atTop (𝓝 0) := by
    let s : ℕ → Set Ω := fun m ↦ {ω | m < (ξ ω).countNat (Ioo b c)}
    have hs_meas : ∀ m, MeasurableSet (s m) := fun m ↦
      (measurableSet_Ioi (a := m)).preimage
        ((CountingMeasure.measurable_countNat measurableSet_Ioo).comp hξ_meas)
    have hs_anti : Antitone s := fun m n hmn ω hω ↦ lt_of_le_of_lt hmn hω
    have hinter : ⋂ m : ℕ, s m = ∅ := by
      ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, not_lt, s,
        mem_ofPred_eq]
      exact ⟨(ξ ω).countNat (Ioo b c), le_rfl⟩
    have ht := tendsto_measure_iInter_atTop (fun m ↦ (hs_meas m).nullMeasurableSet) hs_anti
      ⟨0, measure_ne_top P _⟩
    rw [hinter, measure_empty] at ht
    exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).congr fun m ↦
      (Measure.real_def P (s m)).symm
  obtain ⟨m, hm_prob⟩ := (Metric.tendsto_nhds.mp ht_cnt δ_prob hδ_prob_pos).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hm_prob
  let m₁ : ℕ := max m 1
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
  let δ_E : ℝ := Real.log (1 + ε / (8 * C_F)) / (2 * (|β| + 1))
  have hpos_div : 0 < ε / (8 * C_F) := div_pos hε (by positivity)
  have hδ_E_pos : 0 < δ_E := div_pos (Real.log_pos (by linarith)) (by positivity)
  let η_W : ℝ := δ_E / (2 * (m₁ : ℝ))
  have hη_W_pos : 0 < η_W := by positivity
  have hN_8R : ∀ᶠ n in atTop, 8 * R ≤ (N_seq n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN_seq).eventually (eventually_ge_atTop (8 * R))
  have hN_ker : ∀ᶠ n in atTop,
      ((m₁ : ℝ) * ((m₁ : ℝ) - 1) / 2) *
        (kernelBoundConst a * (2 * R) ^ 2 * (N_seq n : ℝ) ^ (a - 2)) ≤ δ_E / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ ((m₁ : ℝ) * ((m₁ : ℝ) - 1) / 2) *
        (kernelBoundConst a * (2 * R) ^ 2 * (N_seq n : ℝ) ^ (a - 2))) atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ ↦ (N_seq n : ℝ) ^ (a - 2)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 2))).comp
          (tendsto_natCast_atTop_atTop.comp hN_seq)).congr fun n ↦ by
            dsimp [Function.comp_def]; rw [neg_neg]
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hp)
    exact (Metric.tendsto_nhds.mp ht (δ_E / 2) (half_pos hδ_E_pos)).mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have := kernelBoundConst_pos (a := a)
        have hm1 : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast le_max_right m 1
        have : 0 ≤ (m₁ : ℝ) - 1 := by linarith
        positivity)] at hn
      exact hn.le
  have hW_prob := tendsto_inProb_rectSupNorm_deletedPotential ha0 ha1 hR_pos.le hK hsub hN_seq
    hU_meas hU_mem hq_meas hq_sq hq_bd hU hU_lim_mem hq hU_tendsto hq_tendsto
    ((hξ_match.and hb_ne).mono fun ω ⟨h1, h2⟩ ↦ h1 ▸ h2)
    ((hξ_match.and hc_ne).mono fun ω ⟨h1, h2⟩ ↦ h1 ▸ h2)
    η_W hη_W_pos
  have hW_ev : ∀ᶠ n in atTop, P.real {ω | η_W < rectSupNorm R (fun x x' ↦
      deletedPeriodicPotential a (N_seq n) (U_seq n ω) (q_seq n · ω) b c x x' -
        deletedLinePotential a (U ω) (q · ω) b c x x')} < δ_prob := by
    filter_upwards [(Metric.tendsto_nhds.mp hW_prob) δ_prob hδ_prob_pos] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  let E_stab : ℕ → Set Ω := fun n ↦
    {ω | ¬ ((ξ_seq n ω).countNat (Ioo b c) = (ξ ω).countNat (Ioo b c) ∧
      ∀ x : Fin ((ξ ω).countNat (Ioo b c)) → ℝ, (∀ i, x i ∈ Icc b c) →
        |F (resampleMap b c ((ξ ω).countNat (Ioo b c)) (ξ_seq n ω) x) -
          F (resampleMap b c ((ξ ω).countNat (Ioo b c)) (ξ ω) x)| ≤ ε / 4)}
  have hae_stab : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E_stab n := by
    filter_upwards [hae_cnt] with ω ⟨hk_ev, hres_lim⟩
    have hrep := tendsto_sup_abs_add_dirac_of_tendsto hres_lim hF_cont b c
      ((ξ ω).countNat (Ioo b c)) (ε / 4) (by positivity)
    filter_upwards [hk_ev, hrep] with n hkn hrepn
    simp only [E_stab, mem_ofPred_eq, not_not]
    refine ⟨hkn, fun x hx ↦ ?_⟩
    simpa [resampleMap_def] using hrepn x hx
  let ratClamp : ℝ → ℝ := fun r ↦ max b (min c r)
  have hratClamp_mem : ∀ r : ℝ, ratClamp r ∈ Icc b c := fun r ↦
    ⟨le_max_left _ _, max_le hbc.le (min_le_left _ _)⟩
  have hratClamp_dist : ∀ y ∈ Icc b c, ∀ r : ℝ, |y - ratClamp r| ≤ |y - r| := by
    intro y hy r
    dsimp [ratClamp]
    rw [abs_le]
    rcases le_total c r with hcr | hcr
    · rw [min_eq_left hcr, max_eq_right hbc.le]
      have h1 := (abs_le.mp (le_refl |y - r|)).1
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rw [min_eq_right hcr]
      rcases le_total b r with hbr | hbr
      · rw [max_eq_right hbr]
        exact abs_le.mp le_rfl
      · rw [max_eq_left hbr]
        have h2 := (abs_le.mp (le_refl |y - r|)).2
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hstab_prob : Tendsto (fun n ↦ P.real (E_stab n)) atTop (𝓝 0) := by
    have hEm : ∀ n, MeasurableSet (E_stab n) := fun n ↦ by
      let cntN := (CountingMeasure.measurable_countNat (measurableSet_Ioo (a := b) (b := c))).comp
        (hξ_seq_meas n)
      let cnt := (CountingMeasure.measurable_countNat (measurableSet_Ioo (a := b) (b := c))).comp
        hξ_meas
      have hcnt_eq : MeasurableSet {ω | (ξ_seq n ω).countNat (Ioo b c) =
          (ξ ω).countNat (Ioo b c)} :=
        measurableSet_eq_fun cntN cnt
      let sub_k (k : ℕ) : Set Ω := {ω | ∀ x : Fin k → ℝ, (∀ i, x i ∈ Icc b c) →
        |F (resampleMap b c k (ξ_seq n ω) x) - F (resampleMap b c k (ξ ω) x)| ≤ ε / 4}
      have hsub_m (k : ℕ) : MeasurableSet (sub_k k) := by
        let G_k (ω : Ω) (x : Fin k → ℝ) : ℝ :=
          |F (resampleMap b c k (ξ_seq n ω) x) - F (resampleMap b c k (ξ ω) x)|
        have hG_cont (ω : Ω) : Continuous (G_k ω) := by
          have hdirac_c : Continuous (dirac : ℝ → CountingMeasure ℝ) :=
            continuous_iff_continuousAt.mpr fun x ↦
              CountingMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
                simpa [CountingMeasure.toMeasure_dirac] using f.continuous.tendsto x
          dsimp [G_k]; simp_rw [resampleMap_def]
          exact ((hF_cont.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
            hdirac_c.comp (continuous_apply i)))).sub (hF_cont.comp (continuous_const.add
              (continuous_finsetSum _ fun i _ ↦ hdirac_c.comp (continuous_apply i))))).abs
        have hG_meas (x : Fin k → ℝ) : Measurable (fun ω ↦ G_k ω x) := by
          dsimp [G_k]
          exact continuous_abs.measurable.comp
            ((hF_cont.measurable.comp ((measurable_resampleMap b c k).comp
              ((hξ_seq_meas n).prodMk measurable_const))).sub (hF_cont.measurable.comp
              ((measurable_resampleMap b c k).comp (hξ_meas.prodMk measurable_const))))
        have h_eq : sub_k k = ⋂ q : Fin k → ℚ,
            {ω | G_k ω (fun i ↦ ratClamp (q i)) ≤ ε / 4} := by
          ext ω; simp only [sub_k, mem_ofPred_eq, mem_iInter]
          refine ⟨fun h q ↦ h _ fun i ↦ hratClamp_mem (q i), fun h x hx ↦ ?_⟩
          refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp (hG_cont ω).continuousAt δ hδ
          have hq_ex : ∀ i : Fin k, ∃ q : ℚ, |x i - (q : ℝ)| < ρ := fun i ↦ by
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - ρ < x i + ρ by linarith)
            exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          choose q hq using hq_ex
          have hdist : dist (fun i ↦ ratClamp (q i)) x < ρ := by
            rw [dist_pi_lt_iff hρ]; intro i
            rw [Real.dist_eq, abs_sub_comm]
            exact (hratClamp_dist (x i) (hx i) (q i)).trans_lt (hq i)
          have hG_d := Real.dist_eq _ _ ▸ hball hdist
          have hG_q := h q
          change G_k ω x ≤ ε / 4 + δ
          linarith [(abs_lt.mp hG_d).1]
        rw [h_eq]
        exact .iInter fun q ↦ measurableSet_le (hG_meas _) measurable_const
      have hrew : (E_stab n)ᶜ =
          {ω | (ξ_seq n ω).countNat (Ioo b c) = (ξ ω).countNat (Ioo b c)} ∩
            ⋃ k : ℕ, ({ω | (ξ ω).countNat (Ioo b c) = k} ∩ sub_k k) := by
        ext ω; simp only [E_stab, mem_compl_iff, mem_ofPred_eq, not_not, mem_inter_iff,
          mem_iUnion, sub_k]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (ξ ω).countNat (Ioo b c), rfl, h2⟩, ?_⟩
        rintro ⟨h1, k, rfl, h2⟩; exact ⟨h1, h2⟩
      rw [← compl_compl (E_stab n), hrew]
      exact (hcnt_eq.inter (.iUnion fun k ↦
        (cnt (measurableSet_singleton k)).inter (hsub_m k))).compl
    have ht := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω ↦ (E_stab n).indicator (fun _ ↦ (1 : ℝ)) ω) (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((integrable_indicator_iff (hEm n)).mpr
        (integrableOn_const (measure_ne_top P _))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
        exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω)
      (hae_stab.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun n hn ↦
        (indicator_of_notMem hn (fun _ ↦ (1 : ℝ))).symm))
    rw [integral_zero] at ht
    exact ht.congr fun n ↦ integral_indicator_one (hEm n)
  have hstab_ev : ∀ᶠ n in atTop, P.real (E_stab n) < δ_prob := by
    filter_upwards [(Metric.tendsto_nhds.mp hstab_prob) δ_prob hδ_prob_pos] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  filter_upwards [hN_8R, hN_ker, hW_ev, hstab_ev] with n h8R hker hWn hstabn
  let E_W : Set Ω := {ω | η_W < rectSupNorm R (fun x x' ↦
    deletedPeriodicPotential a (N_seq n) (U_seq n ω) (q_seq n · ω) b c x x' -
      deletedLinePotential a (U ω) (q · ω) b c x x')}
  let E_cnt : Set Ω := {ω | m < (ξ ω).countNat (Ioo b c)}
  let Ω_good : Set Ω :=
    {ω | ((ξ_seq n ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U_seq n ω + q_seq n j ω) ∧
          ∀ j : ℤ, q_seq n (j + (N_seq n : ℤ)) ω = q_seq n j ω) ∧
        (ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) ∧
          ∀ x ∈ Icc b c, deletedLinePotential a (U ω) (q · ω) b c x x₀ =
            canonicalExteriorPotential a b c x₀
              ((matchingMeasure (fun k : ℤ ↦ (k : ℝ) + U ω + q k ω)).restrict (Ioo b c)ᶜ) x)) ∧
      Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω))}
  have hΩ_good : P Ω_goodᶜ = 0 :=
    ae_iff.mp ((((hξ_seq_match n).and (hq_per n)).and (hξ_match.and hae_del)).and
      (hae_sum.mono fun ω hω ↦ hω R hR_pos.le))
  have hN_ge1 : 1 ≤ N_seq n := by
    have h1R : (1 : ℝ) ≤ (N_seq n : ℝ) := by
      have hR1 : (1 : ℝ) ≤ R := by
        dsimp [R]
        linarith [le_trans (abs_nonneg b) ((le_max_left |b| |c|).trans (le_max_left _ |x₀|))]
      linarith
    exact_mod_cast h1R
  have hsub_bad : {ω | ε / 2 < Δ n ω} ⊆ E_cnt ∪ E_W ∪ E_stab n ∪ Ω_goodᶜ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hω_good : ω ∈ Ω_good := not_not.mp h4
    have hcnt_le : (ξ ω).countNat (Ioo b c) ≤ m := not_lt.mp h1
    have hW_le : rectSupNorm R (fun x x' ↦
        deletedPeriodicPotential a (N_seq n) (U_seq n ω) (q_seq n · ω) b c x x' -
          deletedLinePotential a (U ω) (q · ω) b c x x') ≤ η_W := not_lt.mp h2
    obtain ⟨hk_eq, hrep_bd⟩ := not_not.mp h3
    set k : ℕ := (ξ ω).countNat (Ioo b c)
    have hk_le_m1 : (k : ℝ) ≤ (m₁ : ℝ) := by
      have : k ≤ m₁ := hcnt_le.trans (le_max_left m 1)
      exact_mod_cast this
    let W_N := finiteExteriorPotential a (N_seq n) b c x₀ (ξ_seq n ω)
    let W := canonicalExteriorPotential a b c x₀ ((ξ ω).restrict (Ioo b c)ᶜ)
    have hW_pt : ∀ y ∈ Icc b c, |W_N y - W y| ≤ η_W := by
      intro y hy
      have hWN_eq : W_N y = deletedPeriodicPotential a (N_seq n) (U_seq n ω) (q_seq n · ω)
          b c y x₀ := by
        dsimp [W_N]; rw [hω_good.1.1.1]
        exact finiteExteriorPotential_eq_deletedPeriodicPotential a hN_ge1 (U_seq n ω)
          hω_good.1.1.2 b c x₀ y
      have hW_eq : W y = deletedLinePotential a (U ω) (q · ω) b c y x₀ := by
        dsimp [W]; rw [hω_good.1.2.1]; exact (hω_good.1.2.2 y hy).symm
      rw [hWN_eq, hW_eq]
      have hcont_diff : ContinuousOn (fun p : ℝ × ℝ ↦
          deletedPeriodicPotential a (N_seq n) (U_seq n ω) (q_seq n · ω) b c p.1 p.2 -
            deletedLinePotential a (U ω) (q · ω) b c p.1 p.2)
          (Icc (-R) R ×ˢ Icc (-R) R) :=
        (continuous_deletedPeriodicPotential ha0 (N_seq n) (U_seq n ω) (q_seq n · ω)
          b c).continuousOn.sub
          (continuousOn_deletedLinePotential_of_summable ha0 (U ω) (q · ω) b c hω_good.2)
      exact (abs_le_rectSupNorm hcont_diff (hIcc_sub hy) hx₀_mem).trans hW_le
    have hE_bd : ∀ x ∈ canonicalBox b c k,
        |finiteInsideEnergy a (N_seq n) k W_N x - canonicalEnergy a k W x| ≤ δ_E := by
      intro x hx
      have hx_Icc : ∀ i : Fin k, x i ∈ Icc b c :=
        fun i ↦ Ioo_subset_Icc_self (mem_canonicalBox.mp hx i)
      have h1 := abs_finiteInsideEnergy_sub_canonicalEnergy_le ha0 ha1 hsub hbc h8R k hW_pt hx_Icc
      have hker_nn : 0 ≤ kernelBoundConst a * (2 * R) ^ 2 * (N_seq n : ℝ) ^ (a - 2) := by
        have := kernelBoundConst_pos (a := a); positivity
      have hk1 : ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤ ((m₁ : ℝ) * ((m₁ : ℝ) - 1) / 2) := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · rw [hk0]; simp only [CharP.cast_eq_zero, zero_sub, mul_neg]
          have hm1 : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast le_max_right m 1
          have hm1_sub : 0 ≤ (m₁ : ℝ) - 1 := by linarith
          have hm1_nn : (0 : ℝ) ≤ (m₁ : ℝ) := by positivity
          have hnum : (0 : ℝ) ≤ (m₁ : ℝ) * ((m₁ : ℝ) - 1) := mul_nonneg hm1_nn hm1_sub
          linarith
        · have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          have : 0 ≤ (k : ℝ) - 1 := by linarith
          nlinarith
      have hterm1 : ((k : ℝ) * ((k : ℝ) - 1) / 2) *
          (kernelBoundConst a * (2 * R) ^ 2 * (N_seq n : ℝ) ^ (a - 2)) ≤ δ_E / 2 :=
        (mul_le_mul_of_nonneg_right hk1 hker_nn).trans hker
      have hterm2 : (k : ℝ) * η_W ≤ δ_E / 2 := by
        calc (k : ℝ) * η_W ≤ (m₁ : ℝ) * η_W := mul_le_mul_of_nonneg_right hk_le_m1 hη_W_pos.le
          _ = δ_E / 2 := by dsimp [η_W]; field_simp [hm₁_pos.ne']
      linarith
    have _ := isProbabilityMeasure_finiteInsideLaw (β := β) (x₀ :=
      x₀) ha0 hbc (N_seq n) k (ξ_seq n ω)
    let f_seq : (Fin k → ℝ) → ℝ := fun x ↦ F (resampleMap b c k (ξ_seq n ω) x)
    let f_lim : (Fin k → ℝ) → ℝ := fun x ↦ F (resampleMap b c k (ξ ω) x)
    have hf_seq_m : Measurable f_seq := hF_cont.measurable.comp
      ((measurable_resampleMap b c k).comp measurable_prodMk_left)
    have hf_lim_m : Measurable f_lim := hF_cont.measurable.comp
      ((measurable_resampleMap b c k).comp measurable_prodMk_left)
    have htermA :
        |(∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω))) -
          (∫ x, f_lim x ∂(finiteInsideLaw a β b c x₀ (N_seq n) k (ξ_seq n ω)))| ≤ ε / 4 := by
      have hm_res : Measurable (resampleMap b c ((ξ_seq n ω).countNat (Ioo b c)) (ξ_seq n ω)) :=
        (measurable_resampleMap b c _).comp measurable_prodMk_left
      rw [finiteCanonicalKernel_apply_eq_map hbc,
        integral_map hm_res.aemeasurable hF_cont.measurable.aestronglyMeasurable]
      have heq_k :
          (∫ x, F (resampleMap b c ((ξ_seq n ω).countNat (Ioo b c)) (ξ_seq n ω) x)
            ∂(finiteInsideLaw a β b c x₀ (N_seq n) ((ξ_seq n ω).countNat (Ioo b c)) (ξ_seq n ω))) =
          ∫ x, f_seq x ∂(finiteInsideLaw a β b c x₀ (N_seq n) k (ξ_seq n ω)) := by
        generalize (ξ_seq n ω).countNat (Ioo b c) = k' at hk_eq ⊢
        subst hk_eq
        rfl
      rw [heq_k, ← integral_sub
        (Integrable.of_bound hf_seq_m.aestronglyMeasurable C_F (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact hF_bd _))
        (Integrable.of_bound hf_lim_m.aestronglyMeasurable C_F (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact hF_bd _))]
      refine (abs_integral_le_integral_abs).trans ?_
      have hae_box : ∀ᵐ x ∂(finiteInsideLaw a β b c x₀ (N_seq n) k (ξ_seq n ω)),
          x ∈ canonicalBox b c k := by
        rw [finiteInsideLaw_def, finiteGibbsInsideLaw_def, ae_withDensity_iff
          (((measurable_finiteInsideWeight ha0 (N_seq n) k (by
            have hW_m : Measurable ((Icc b c).indicator W_N) :=
              (show (Icc b c).indicator W_N = (Icc b c).piecewise W_N 0 by
                ext; simp [Set.piecewise, Set.indicator]) ▸
                (continuous_finiteExteriorPotential ha0 (N_seq n) b c x₀
                  (ξ_seq n ω)).continuousOn.measurable_piecewise
                  continuousOn_const measurableSet_Icc
            exact hW_m)).div_const _).ennreal_ofReal)]
        filter_upwards [ae_restrict_mem (measurableSet_canonicalBox b c k)] with x hx _; exact hx
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const (ε / 4))
        (hae_box.mono fun x hx ↦ hrep_bd x (fun i ↦ Ioo_subset_Icc_self
          (mem_canonicalBox.mp hx i)))).trans_eq ?_
      simp
    have htermB :
        |(∫ x, f_lim x ∂(finiteInsideLaw a β b c x₀ (N_seq n) k (ξ_seq n ω))) -
          (∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc (ξ ω)))| ≤ ε / 4 := by
      rw [integral_finiteInsideLaw ha0 hbc,
        integral_canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc (ξ ω) hF_cont.measurable]
      have heq_rhs :
          (canonicalPartitionFn a β b c ((ξ ω).countNat (Ioo b c))
            (canonicalExteriorPotential a b c x₀ ((ξ ω).restrict (Ioo b c)ᶜ)))⁻¹ *
            ∫ x in canonicalBox b c ((ξ ω).countNat (Ioo b c)),
              canonicalInsideWeight a β ((ξ ω).countNat (Ioo b c))
                (canonicalExteriorPotential a b c x₀ ((ξ ω).restrict (Ioo b c)ᶜ)) x *
              F (resampleMap b c ((ξ ω).countNat (Ioo b c)) (ξ ω) x) =
          (canonicalPartitionFn a β b c k W)⁻¹ *
            ∫ x in canonicalBox b c k, canonicalInsideWeight a β k W x * f_lim x := rfl
      rw [heq_rhs]
      simp_rw [finiteInsideWeight_def, canonicalInsideWeight_def]
      change |((finitePartitionFn a β b c (N_seq n) k W_N)⁻¹ *
          ∫ x in canonicalBox b c k,
            Real.exp (-β * finiteInsideEnergy a (N_seq n) k W_N x) * f_lim x) -
        ((canonicalPartitionFn a β b c k W)⁻¹ *
          ∫ x in canonicalBox b c k, Real.exp (-β * canonicalEnergy a k W x) * f_lim x)| ≤ ε / 4
      have hW_N_cont : ContinuousOn W_N (Icc b c) :=
        (continuous_finiteExteriorPotential ha0 (N_seq n) b c x₀ (ξ_seq n ω)).continuousOn
      have hW_cont : ContinuousOn W (Icc b c) :=
        continuousOn_canonicalExteriorPotential ha0 ha1 hbc ((ξ ω).restrict (Ioo b c)ᶜ)
      have hZ'_eq : finitePartitionFn a β b c (N_seq n) k W_N =
          ∫ x in canonicalBox b c k, Real.exp (-β * finiteInsideEnergy a (N_seq n) k W_N x) := by
        rw [finitePartitionFn_def]; simp_rw [finiteInsideWeight_def]
      have hZ_eq : canonicalPartitionFn a β b c k W =
          ∫ x in canonicalBox b c k, Real.exp (-β * canonicalEnergy a k W x) := by
        rw [canonicalPartitionFn_def]; simp_rw [canonicalInsideWeight_def]
      have hint'_eq : IntegrableOn
          (fun x ↦ Real.exp (-β * finiteInsideEnergy a (N_seq n) k W_N x))
          (canonicalBox b c k) := by
        simpa only [← funext (finiteInsideWeight_def a β (N_seq n) k W_N)] using
          integrableOn_finiteInsideWeight a β b c ha0 (N_seq n) k hW_N_cont
      have hint_eq : IntegrableOn (fun x ↦ Real.exp (-β * canonicalEnergy a k W x))
          (canonicalBox b c k) := by
        simpa only [← funext (canonicalInsideWeight_def a β k W)] using
          integrableOn_canonicalInsideWeight a β b c ha0 k hW_cont
      have htv := abs_integral_gibbs_sub_le_of_energy_bound (measurableSet_canonicalBox b c k)
        hδ_E_pos.le hCF_nn hE_bd hZ'_eq hZ_eq
        (finitePartitionFn_pos ha0 hbc (N_seq n) k hW_N_cont)
        (canonicalPartitionFn_pos ha0 hbc k hW_cont)
        hint'_eq hint_eq hf_lim_m.aestronglyMeasurable (fun x _ ↦ hF_bd _)
      have hexp_le : Real.exp (2 * |β| * δ_E) - 1 ≤ ε / (8 * C_F) := by
        have hmul : 2 * |β| * δ_E ≤ Real.log (1 + ε / (8 * C_F)) := by
          dsimp [δ_E]
          have hlog_nn : 0 ≤ Real.log (1 + ε / (8 * C_F)) := Real.log_nonneg (by linarith)
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg β]
        linarith [Real.exp_le_exp.mpr hmul, Real.exp_log (by linarith : 0 < 1 + ε / (8 * C_F))]
      have hmin_le : min 1 (Real.exp (2 * |β| * δ_E) - 1) ≤ ε / (8 * C_F) :=
        (min_le_right _ _).trans hexp_le
      calc _ ≤ 2 * C_F * min 1 (Real.exp (2 * |β| * δ_E) - 1) := htv
        _ ≤ 2 * C_F * (ε / (8 * C_F)) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = ε / 4 := by field_simp [hCF_pos.ne']; norm_num
    have hΔ_le : Δ n ω ≤ ε / 2 := by
      dsimp [Δ]
      have htri := abs_sub_le
        (∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ (N_seq n) (ξ_seq n ω)))
        (∫ x, f_lim x ∂(finiteInsideLaw a β b c x₀ (N_seq n) k (ξ_seq n ω)))
        (∫ ω', F ω' ∂(canonicalGibbsKernel a β b c x₀ ha0 ha1 hbc (ξ ω)))
      linarith
    have hω_lt : ε / 2 < Δ n ω := hω
    linarith
  have hbad_prob : P.real {ω | ε / 2 < Δ n ω} < 3 * δ_prob := by
    have hΩ_real : P.real Ω_goodᶜ = 0 := by rw [Measure.real_def, hΩ_good, ENNReal.toReal_zero]
    have u1 := measureReal_union_le (μ := P) (E_cnt ∪ E_W ∪ E_stab n) Ω_goodᶜ
    have u2 := measureReal_union_le (μ := P) (E_cnt ∪ E_W) (E_stab n)
    have u3 := measureReal_union_le (μ := P) E_cnt E_W
    exact (measureReal_mono hsub_bad).trans_lt (by linarith)
  let B : Set Ω := {ω | ε / 2 < Δ n ω}
  have hB_meas : MeasurableSet B := (measurableSet_Ioi (a := ε / 2)).preimage (hΔ_meas n)
  have hsplit : ∫ ω, Δ n ω ∂P = (∫ ω in B, Δ n ω ∂P) + (∫ ω in Bᶜ, Δ n ω ∂P) :=
    (integral_add_compl hB_meas (hΔ_int n)).symm
  have hB_int : ∫ ω in B, Δ n ω ∂P ≤ (2 * C_F) * P.real B := by
    refine (setIntegral_mono_on (hΔ_int n).integrableOn (integrableOn_const (measure_ne_top P B))
      hB_meas fun ω _ ↦ hΔ_bd n ω).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hBc_int : ∫ ω in Bᶜ, Δ n ω ∂P ≤ ε / 2 := by
    refine (setIntegral_mono_on (hΔ_int n).integrableOn (integrableOn_const (measure_ne_top P Bᶜ))
      hB_meas.compl fun ω hω ↦ not_lt.mp hω).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hP1 : P.real Bᶜ ≤ 1 := by
      rw [Measure.real_def, ← ENNReal.toReal_one, ← measure_univ (μ := P)]
      exact ENNReal.toReal_mono (measure_ne_top P univ) (measure_mono (subset_univ Bᶜ))
    exact mul_le_of_le_one_left (by positivity) hP1
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), hsplit]
  have hmul_bad : (2 * C_F) * P.real B < ε / 2 := by
    have hlt1 : (2 * C_F) * P.real B < (2 * C_F) * (3 * δ_prob) :=
      mul_lt_mul_of_pos_left hbad_prob (by positivity)
    have heq1 : (2 * C_F) * (3 * δ_prob) = ε / 2 := by
      dsimp [δ_prob]; field_simp [hCF_pos.ne']
      norm_num
    linarith
  linarith

end Papers.arxiv_2609_28503
