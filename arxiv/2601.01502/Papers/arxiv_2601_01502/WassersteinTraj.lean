module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Product
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Sequential 1-Wasserstein Markov Chain Trajectory Coupling

Sequential `1`-Wasserstein trajectory coupling bounds comparing a `T`-step Markov chain law on
`PiLp 1` and `PiLp 2` against the `T`-fold i.i.d. stationary product law, along with
subsampling and Kantorovich–Rubinstein expectation difference bounds.

## Main declarations

* `Papers.arxiv_2601_01502.wassersteinEDist_pow_le`: multi-step `1`-Wasserstein contraction
  for Markov kernel powers.
* `Papers.arxiv_2601_01502.markovChainLaw_map_subsample`: arithmetic subsampling of a
  homogeneous Markov chain.
* `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_stationary`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_comp`: sequential `1`-Wasserstein
  trajectory coupling bounds on `PiLp 1`.
* `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_lp2`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_stationary_lp2`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_comp_lp2`: trajectory coupling bounds
  transported to `PiLp 2`.
* `Papers.arxiv_2601_01502.abs_integral_sub_integral_le_of_lipschitzWith`: Kantorovich–Rubinstein
  expectation difference bound for `K`-Lipschitz observables.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2601_01502

section WassersteinTrajectory

private lemma hasFiniteMoment_one_iff_lintegral {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] (x : Ξ) (ν : Measure Ξ) [IsFiniteMeasure ν] :
    TauCeti.HasFiniteMoment 1 ν ↔ ∫⁻ y, edist x y ∂ν ≠ ∞ := by
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using
    TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top x ν

private lemma measurable_edist_from {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] (x : Ξ) :
    Measurable (fun y : Ξ ↦ edist x y) :=
  measurable_edist.comp (measurable_const.prodMk measurable_id)

private lemma integrable_dist_of_hasFiniteMoment {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ) (x₀ : Ξ) :
    Integrable (fun y ↦ dist x₀ y) μ := by
  simpa only [dist_comm x₀] using memLp_one_iff_integrable.1
    (memLp_dist_iff_memLp_edist.2 (hμ.memLp (measurable_edist_from x₀).aestronglyMeasurable))

private lemma integrable_dist_point {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] (π : Measure Ξ) [IsFiniteMeasure π] {x₀ : Ξ}
    (hx₀ : Integrable (fun y ↦ dist x₀ y) π) (x : Ξ) :
    Integrable (fun y ↦ dist x y) π := by
  refine (hx₀.add (integrable_const (dist x x₀))).mono'
    (continuous_const.dist continuous_id).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg dist_nonneg, Pi.add_apply, add_comm]; exact dist_triangle x x₀ y

private lemma hasFiniteMoment_comp_of_contraction {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] {θ : ℝ}
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hMom : ∀ x, TauCeti.HasFiniteMoment 1 (κ x))
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.HasFiniteMoment 1 (κ ∘ₘ ν) := by
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero ν
  obtain ⟨a, ha⟩ := TauCeti.hasFiniteMoment_def.mp (hMom x₀)
  have : StandardBorelSpace Ξ := inferInstance
  have ha' : TauCeti.wassersteinEDist 1 (Measure.dirac a) (κ x₀) ≠ ∞ :=
    (TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist a (κ x₀)).1 ha
  have hx₀' : ∫⁻ u, edist x₀ u ∂ν ≠ ∞ := (hasFiniteMoment_one_iff_lintegral x₀ ν).1 hν
  refine (hasFiniteMoment_one_iff_lintegral a (κ ∘ₘ ν)).2 (ne_of_lt ?_)
  change ∫⁻ z, edist a z ∂(ν.bind κ) < ∞
  rw [Measure.lintegral_bind κ.aemeasurable (measurable_edist_from a).aemeasurable]
  have hpt : ∀ u : Ξ, ∫⁻ z, edist a z ∂(κ u) ≤
      TauCeti.wassersteinEDist 1 (Measure.dirac a) (κ x₀) + ENNReal.ofReal θ * edist x₀ u := by
    intro u
    have hdir : ∫⁻ z, edist a z ∂(κ u) = TauCeti.wassersteinEDist 1 (Measure.dirac a) (κ u) := by
      rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
        eLpNorm_one_eq_lintegral_eNorm (measurable_edist_from a).aestronglyMeasurable]
      simp [eNorm_eq_self]
    rw [hdir]
    exact (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl (Measure.dirac a) (κ x₀)
      (κ u)).trans (add_le_add le_rfl (hκ x₀ u))
  calc ∫⁻ u, (∫⁻ z, edist a z ∂(κ u)) ∂ν
      ≤ ∫⁻ u, (TauCeti.wassersteinEDist 1 (Measure.dirac a) (κ x₀) +
          ENNReal.ofReal θ * edist x₀ u) ∂ν := lintegral_mono hpt
    _ = TauCeti.wassersteinEDist 1 (Measure.dirac a) (κ x₀) * ν Set.univ +
          ENNReal.ofReal θ * ∫⁻ u, edist x₀ u ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul _ (measurable_edist_from x₀)]
    _ < ∞ := by
        rw [measure_univ, mul_one]
        exact ENNReal.add_lt_top.2 ⟨ha'.lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top hx₀'.lt_top⟩

private lemma hasFiniteMoment_pow_comp {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] {θ : ℝ}
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hMom : ∀ x, TauCeti.HasFiniteMoment 1 (κ x))
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) (k : ℕ) :
    TauCeti.HasFiniteMoment 1 ((κ ^ k : Kernel Ξ Ξ) ∘ₘ ν) := by
  induction k with
  | zero => simpa [pow_zero, Kernel.one_def] using hν
  | succ k ih =>
    have hpow : (κ ^ (k + 1) : Kernel Ξ Ξ) = κ ∘ₖ (κ ^ k : Kernel Ξ Ξ) := pow_succ' κ k
    rw [hpow, ← Measure.comp_assoc]
    exact hasFiniteMoment_comp_of_contraction κ hκ hMom _ ih

/-- Multi-step `1`-Wasserstein contraction for powers of a Markov kernel. -/
theorem wassersteinEDist_pow_le {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] {θ : ℝ} (hθ : 0 ≤ θ)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hMom : ∀ x, TauCeti.HasFiniteMoment 1 (κ x)) (k : ℕ) (x y : Ξ) :
    TauCeti.wassersteinEDist 1 ((κ ^ k : Kernel Ξ Ξ) x) ((κ ^ k : Kernel Ξ Ξ) y) ≤
      ENNReal.ofReal (θ ^ k) * edist x y := by
  have : StandardBorelSpace Ξ := inferInstance
  induction k with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Kernel.id_apply, pow_zero, ENNReal.ofReal_one,
      one_mul, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]
  | succ k ih =>
    have hmk : ∀ z, TauCeti.HasFiniteMoment 1 ((κ ^ (k + 1) : Kernel Ξ Ξ) z) := fun z ↦ by
      rw [← Measure.dirac_bind (κ ^ (k + 1) : Kernel Ξ Ξ).measurable]
      exact hasFiniteMoment_pow_comp κ hκ hMom (Measure.dirac z)
        (TauCeti.hasFiniteMoment_dirac 1 z) (k + 1)
    have hmkx := hmk x; have hmky := hmk y
    have hpow : (κ ^ (k + 1) : Kernel Ξ Ξ) = κ ∘ₖ (κ ^ k : Kernel Ξ Ξ) := pow_succ' κ k
    rw [hpow] at hmkx hmky ⊢; simp_rw [Kernel.comp_apply] at hmkx hmky ⊢
    let θnn : ℝ≥0 := ⟨θ, hθ⟩
    have hco : (θnn : ℝ≥0∞) = ENNReal.ofReal θ := (ENNReal.ofReal_eq_coe_nnreal hθ).symm
    have hcomp := TauCeti.wassersteinEDist_comp_le_mul (p := 1) le_rfl ENNReal.one_ne_top
      hmkx hmky (fun u v ↦ by rw [hco]; exact hκ u v)
    calc TauCeti.wassersteinEDist 1 (κ ∘ₘ (κ ^ k : Kernel Ξ Ξ) x) (κ ∘ₘ (κ ^ k : Kernel Ξ Ξ) y)
        ≤ θnn * TauCeti.wassersteinEDist 1 ((κ ^ k : Kernel Ξ Ξ) x)
            ((κ ^ k : Kernel Ξ Ξ) y) := hcomp
      _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal (θ ^ k) * edist x y) := by rw [hco]; gcongr
      _ = ENNReal.ofReal (θ ^ (k + 1)) * edist x y := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hθ, pow_succ']

/-- Subsampling a homogeneous Markov chain at arithmetic times `s + i * τ` yields a
homogeneous Markov chain with initial law `(P ^ s) ∘ₘ ν₀` and transition kernel `P ^ τ`. -/
theorem markovChainLaw_map_subsample {Ξ : Type*} [MeasurableSpace Ξ]
    (ν₀ : Measure Ξ) [IsProbabilityMeasure ν₀] (P : Kernel Ξ Ξ) [IsMarkovKernel P]
    (s τ : ℕ) :
    (TauCeti.Probability.markovChainLaw ν₀ P).map (fun x (i : ℕ) ↦ x (s + i * τ)) =
      TauCeti.Probability.markovChainLaw ((P ^ s : Kernel Ξ Ξ) ∘ₘ ν₀) (P ^ τ : Kernel Ξ Ξ) := by
  have hlaw : ProbabilityTheory.HasLaw (fun (x : ℕ → Ξ) (i : ℕ) ↦ x (s + i * τ))
      (TauCeti.Probability.markovChainLaw ((P ^ s : Kernel Ξ Ξ) ∘ₘ ν₀) (P ^ τ : Kernel Ξ Ξ))
      (TauCeti.Probability.markovChainLaw ν₀ P) := by
    refine (TauCeti.Probability.hasLaw_markovChainLaw_iff
      (ν := (P ^ s : Kernel Ξ Ξ) ∘ₘ ν₀) (κ := (P ^ τ : Kernel Ξ Ξ))
      (μ := TauCeti.Probability.markovChainLaw ν₀ P)
      (X := fun i (x : ℕ → Ξ) ↦ x (s + i * τ))
      (fun i ↦ (measurable_pi_apply _).aemeasurable)).2 ⟨?_, ?_⟩
    · simpa using Measure.markovChainLaw_map_eval ν₀ P s
    · intro n
      let m := s + n * τ
      have hidx : ∀ i : Fin (n + 1), s + i.1 * τ < m + 1 := fun i ↦ Nat.lt_succ_of_le
        (Nat.add_le_add_left (Nat.mul_le_mul_right τ (Nat.le_of_lt_succ i.isLt)) s)
      let g : (Fin (m + 1) → Ξ) → (Fin (n + 1) → Ξ) := fun w i ↦ w ⟨s + i.1 * τ, hidx i⟩
      let h : (ℕ → Ξ) → Ξ := fun z ↦ z τ
      have hg : Measurable g := by fun_prop
      have hh : Measurable h := measurable_pi_apply τ
      have hmap := congrArg (fun ρ : Measure ((Fin (m + 1) → Ξ) × (ℕ → Ξ)) ↦
        ρ.map (Prod.map g h)) (Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν₀ P m)
      have hL : ((TauCeti.Probability.markovChainLaw ν₀ P).map
            (fun x ↦ ((fun j : Fin (m + 1) ↦ x j.1), (TauCeti.Probability.shift Ξ)^[m] x))).map
            (Prod.map g h) =
          (TauCeti.Probability.markovChainLaw ν₀ P).map
            (fun x ↦ ((fun i : Fin (n + 1) ↦ x (s + i.1 * τ)), x (s + (n + 1) * τ))) := by
        rw [Measure.map_map (hg.prodMap hh) ((measurable_pi_iff.2 fun j ↦
          measurable_pi_apply j.1).prodMk (TauCeti.Probability.measurable_shift_iterate m))]
        congr 1; funext x; ext
        · simp [g]
        · simp only [Function.comp_apply, Prod.map_snd, h, TauCeti.Probability.shift_iterate_apply]
          congr 1; dsimp [m]; ring
      have hK1 : (P.markovChainKernel.comap (fun w : Fin (m + 1) → Ξ ↦ w (Fin.last m))
            (measurable_pi_apply _)).map h =
          ((P ^ τ : Kernel Ξ Ξ).comap (fun v : Fin (n + 1) → Ξ ↦ v (Fin.last n))
            (measurable_pi_apply (Fin.last n))).comap g hg := by
        ext1 w
        rw [Kernel.map_apply _ hh, Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply,
          ← Kernel.map_apply _ hh, Kernel.markovChainKernel_map_eval]
        have hlast : (Fin.last m : Fin (m + 1)) =
            ⟨s + (Fin.last n).1 * τ, hidx (Fin.last n)⟩ := by ext; simp [m]
        simp [g, hlast]
      have hPre : ((TauCeti.Probability.markovChainLaw ν₀ P).map
            (fun x (j : Fin (m + 1)) ↦ x j.1)).map g =
          TauCeti.Probability.prefixLaw (TauCeti.Probability.markovChainLaw ν₀ P)
            (fun i x ↦ x (s + i * τ)) (n + 1) := by
        rw [Measure.map_map hg (by fun_prop), TauCeti.Probability.prefixLaw_def,
          TauCeti.Probability.blockLaw_def]; rfl
      rw [hL, show Prod.map g h = (Prod.map g (id : Ξ → Ξ)) ∘ (Prod.map id h) from rfl,
        ← Measure.map_map (hg.prodMap measurable_id) (measurable_id.prodMap hh),
        ← Measure.compProd_map hh, hK1, Measure.map_prodMap_compProd_comap _ _ hg, hPre] at hmap
      exact hmap
  exact hlaw.map_eq

private def splitLpEquiv (Ξ : Type*) [MeasurableSpace Ξ] (T : ℕ) :
    PiLp 1 (fun _ : Fin (T + 1) ↦ Ξ) ≃ᵐ WithLp 1 (Ξ × PiLp 1 (fun _ : Fin T ↦ Ξ)) where
  toFun w := WithLp.toLp 1 (w 0, WithLp.toLp 1 (fun i : Fin T ↦ w i.succ))
  invFun q := WithLp.toLp 1 (Fin.cases (WithLp.ofLp q).1 (fun i : Fin T ↦ (WithLp.ofLp q).2 i))
  left_inv w := by apply PiLp.ext; intro j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  right_inv q := by apply WithLp.ofLp_injective 1; ext <;> simp
  measurable_toFun := (WithLp.measurable_toLp 1 _).comp
    (((measurable_pi_apply (0 : Fin (T + 1))).comp (WithLp.measurable_ofLp 1 _)).prodMk
      ((WithLp.measurable_toLp 1 _).comp (measurable_pi_iff.2 fun i ↦
        (measurable_pi_apply i.succ).comp (WithLp.measurable_ofLp 1 _))))
  measurable_invFun := (WithLp.measurable_toLp 1 _).comp (measurable_pi_iff.2 fun j ↦
    Fin.cases (measurable_fst.comp (WithLp.measurable_ofLp 1 _))
      (fun i ↦ (measurable_pi_apply i).comp
        ((WithLp.measurable_ofLp 1 _).comp (measurable_snd.comp (WithLp.measurable_ofLp 1 _)))) j)

private lemma isometry_splitLpEquiv {Ξ : Type*} [PseudoEMetricSpace Ξ] [MeasurableSpace Ξ]
    (T : ℕ) : Isometry (splitLpEquiv Ξ T) := by
  intro u v
  have h1 : edist (splitLpEquiv Ξ T u) (splitLpEquiv Ξ T v) =
      edist (u 0) (v 0) + edist (WithLp.toLp 1 (fun i : Fin T ↦ u i.succ))
        (WithLp.toLp 1 (fun i : Fin T ↦ v i.succ)) := by
    simpa [splitLpEquiv] using TauCeti.edist_toLp_rpow (p := 1) (by simp)
      (u 0, WithLp.toLp 1 (fun i : Fin T ↦ u i.succ))
      (v 0, WithLp.toLp 1 (fun i : Fin T ↦ v i.succ))
  have h2 : edist (WithLp.toLp 1 (fun i : Fin T ↦ u i.succ))
      (WithLp.toLp 1 (fun i : Fin T ↦ v i.succ)) = ∑ i : Fin T, edist (u i.succ) (v i.succ) := by
    rw [PiLp.edist_eq_sum (p := 1) (by simp)]; simp
  have h3 : edist u v = ∑ j : Fin (T + 1), edist (u j) (v j) := by
    rw [PiLp.edist_eq_sum (p := 1) (by simp)]; simp
  rw [h1, h2, h3, Fin.sum_univ_succ]

private def markovLpLaw {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) (κ : Kernel Ξ Ξ)
    [IsMarkovKernel κ] (T : ℕ) : Measure (PiLp 1 (fun _ : Fin T ↦ Ξ)) :=
  (TauCeti.Probability.markovChainLaw ν κ).map
    (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1))

private def iidLpLaw {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) (T : ℕ) :
    Measure (PiLp 1 (fun _ : Fin T ↦ Ξ)) :=
  (Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)

private instance {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] (T : ℕ) : IsProbabilityMeasure (markovLpLaw ν κ T) := by
  rw [markovLpLaw]; infer_instance

private instance {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (T : ℕ) : IsProbabilityMeasure (iidLpLaw π T) := by
  rw [iidLpLaw]; infer_instance

private def stepTrajKernel {Ξ : Type*} [MeasurableSpace Ξ] (κ : Kernel Ξ Ξ)
    [IsMarkovKernel κ] (T : ℕ) : Kernel Ξ (PiLp 1 (fun _ : Fin T ↦ Ξ)) :=
  (κ.markovChainKernel ∘ₖ κ).map (fun z : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ z i.1))

private instance {Ξ : Type*} [MeasurableSpace Ξ] (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (T : ℕ) : IsMarkovKernel (stepTrajKernel κ T) := by
  rw [stepTrajKernel]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma stepTrajKernel_apply {Ξ : Type*} [MeasurableSpace Ξ] (κ : Kernel Ξ Ξ)
    [IsMarkovKernel κ] (T : ℕ) (x : Ξ) : stepTrajKernel κ T x = markovLpLaw (κ x) κ T := by
  rw [stepTrajKernel, Kernel.map_apply _ (by fun_prop), Kernel.comp_apply,
    ← Measure.markovChainLaw_eq_comp]; rfl

private def markovSplitKernel {Ξ : Type*} [MeasurableSpace Ξ] (κ : Kernel Ξ Ξ)
    [IsMarkovKernel κ] (T : ℕ) : Kernel Ξ (WithLp 1 (Ξ × PiLp 1 (fun _ : Fin T ↦ Ξ))) :=
  (Kernel.id ×ₖ stepTrajKernel κ T).map (WithLp.toLp 1)

private instance {Ξ : Type*} [MeasurableSpace Ξ] (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (T : ℕ) : IsMarkovKernel (markovSplitKernel κ T) := by
  rw [markovSplitKernel]; exact Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 1 _)

private def iidSplitKernel {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) (T : ℕ) :
    Kernel Ξ (WithLp 1 (Ξ × PiLp 1 (fun _ : Fin T ↦ Ξ))) :=
  (Kernel.id ×ₖ Kernel.const Ξ (iidLpLaw π T)).map (WithLp.toLp 1)

private instance {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (T : ℕ) : IsMarkovKernel (iidSplitKernel π T) := by
  rw [iidSplitKernel]; exact Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 1 _)

private lemma iidSplitKernel_comp {Ξ : Type*} [MeasurableSpace Ξ] (ν π : Measure Ξ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] (T : ℕ) :
    iidSplitKernel π T ∘ₘ ν = (ν.prod (iidLpLaw π T)).map (WithLp.toLp 1) := by
  rw [iidSplitKernel, ← Measure.map_comp _ _ (WithLp.measurable_toLp 1 _),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

private lemma map_splitLpEquiv_markovLpLaw {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] (ν : Measure Ξ) (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] (T : ℕ) :
    (markovLpLaw ν κ (T + 1)).map (splitLpEquiv Ξ T) = markovSplitKernel κ T ∘ₘ ν := by
  have hL : (markovLpLaw ν κ (T + 1)).map (splitLpEquiv Ξ T) =
      ((TauCeti.Probability.markovChainLaw ν κ).map
        (fun x : ℕ → Ξ ↦ (x 0, WithLp.toLp 1 (fun i : Fin T ↦ x (i.1 + 1))))).map
        (WithLp.toLp 1) := by
    rw [markovLpLaw, Measure.map_map (splitLpEquiv Ξ T).measurable (by fun_prop),
      Measure.map_map (WithLp.measurable_toLp 1 _) (by fun_prop)]; rfl
  have hR : markovSplitKernel κ T ∘ₘ ν =
      ((Kernel.id ×ₖ stepTrajKernel κ T) ∘ₘ ν).map (WithLp.toLp 1) := by
    rw [markovSplitKernel, ← Measure.map_comp _ _ (WithLp.measurable_toLp 1 _)]
  rw [hL, hR]; congr 1
  let φ : (ℕ → Ξ) → Ξ × PiLp 1 (fun _ : Fin T ↦ Ξ) :=
    fun x ↦ (x 0, WithLp.toLp 1 (fun i : Fin T ↦ x (i.1 + 1)))
  have hφ : Measurable φ := by fun_prop
  ext S hS
  rw [Measure.map_apply hφ hS, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hS.preimage hφ) (Kernel.aemeasurable _),
    Measure.bind_apply hS (Kernel.aemeasurable _)]
  refine lintegral_congr fun y ↦ ?_
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply hS,
    lintegral_dirac' _ (measurable_measure_prodMk_left hS),
    Kernel.markovChainKernel_apply, ← Measure.map_apply hφ hS]
  have hae : φ =ᵐ[TauCeti.Probability.markovChainLaw (Measure.dirac y) κ]
      fun x : ℕ → Ξ ↦
        (y, WithLp.toLp 1 (fun i : Fin T ↦ (TauCeti.Probability.shift Ξ x) i.1)) := by
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ y] with x hx
    simp [φ, hx]
  rw [Measure.map_congr hae,
    show (fun x : ℕ → Ξ ↦
        (y, WithLp.toLp 1 (fun i : Fin T ↦ (TauCeti.Probability.shift Ξ x) i.1))) =
      (fun z : ℕ → Ξ ↦ (y, WithLp.toLp 1 (fun i : Fin T ↦ z i.1))) ∘
        TauCeti.Probability.shift Ξ from rfl,
    ← Measure.map_map (by fun_prop) TauCeti.Probability.measurable_shift]
  have hshift : (TauCeti.Probability.markovChainLaw (Measure.dirac y) κ).map
      (TauCeti.Probability.shift Ξ) = TauCeti.Probability.markovChainLaw (κ y) κ := by
    simpa only [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] using
      Measure.markovChainLaw_map_shift_iterate (Measure.dirac y) κ 1
  rw [hshift, Measure.map_apply (by fun_prop) hS, stepTrajKernel_apply, markovLpLaw,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]; rfl

private lemma map_splitLpEquiv_iidLpLaw {Ξ : Type*} [MeasurableSpace Ξ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (T : ℕ) :
    (iidLpLaw π (T + 1)).map (splitLpEquiv Ξ T) = iidSplitKernel π T ∘ₘ π := by
  rw [iidSplitKernel_comp, iidLpLaw, Measure.map_map (splitLpEquiv Ξ T).measurable
    (WithLp.measurable_toLp 1 _)]
  have hpi := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ π) 0).map_eq
  have hfun : (splitLpEquiv Ξ T ∘ WithLp.toLp 1) =
      (WithLp.toLp 1) ∘ (Prod.map id (WithLp.toLp 1)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) 0) := rfl
  rw [hfun, ← Measure.map_map (WithLp.measurable_toLp 1 _)
      ((measurable_id.prodMap (WithLp.measurable_toLp 1 _)).comp (MeasurableEquiv.measurable _)),
    ← Measure.map_map (measurable_id.prodMap (WithLp.measurable_toLp 1 _))
      (MeasurableEquiv.measurable _),
    hpi, ← Measure.map_prod_map π (Measure.pi fun _ : Fin T ↦ π) measurable_id
      (WithLp.measurable_toLp 1 _), Measure.map_id]; rfl

private lemma hasFiniteMoment_map_toLp_of_eval {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] {T : ℕ}
    (μ₀ : Measure (Fin T → Ξ)) [IsProbabilityMeasure μ₀] (a : Ξ)
    (hcoord : ∀ i : Fin T, TauCeti.HasFiniteMoment 1 (μ₀.map (fun w ↦ w i))) :
    TauCeti.HasFiniteMoment 1 (μ₀.map (WithLp.toLp 1)) := by
  let x₀ : PiLp 1 (fun _ : Fin T ↦ Ξ) := WithLp.toLp 1 fun _ ↦ a
  refine (hasFiniteMoment_one_iff_lintegral x₀ (μ₀.map (WithLp.toLp 1))).2 (ne_of_lt ?_)
  have hsum : (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ edist x₀ w) =
      fun w ↦ ∑ i : Fin T, edist a (w i) := by
    funext w; rw [PiLp.edist_eq_sum (p := 1) (by simp)]; simp [x₀]
  have heval : ∀ i : Fin T, Measurable (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ w i) := fun i ↦
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 1 _)
  rw [hsum, lintegral_finsetSum Finset.univ
    (f := fun (i : Fin T) (w : PiLp 1 (fun _ : Fin T ↦ Ξ)) ↦ edist a (w i))
    fun i _ ↦ (measurable_edist_from a).comp (heval i)]
  refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
  rw [← lintegral_map (measurable_edist_from a) (heval i),
    Measure.map_map (heval i) (WithLp.measurable_toLp 1 _)]
  exact lt_top_iff_ne_top.2 ((hasFiniteMoment_one_iff_lintegral a _).1 (hcoord i))

private lemma hasFiniteMoment_markovLpLaw {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] {θ : ℝ}
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hMom : ∀ x, TauCeti.HasFiniteMoment 1 (κ x))
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) (T : ℕ) :
    TauCeti.HasFiniteMoment 1 (markovLpLaw ν κ T) := by
  obtain ⟨a⟩ := Measure.nonempty_of_neZero ν
  have hpre : markovLpLaw ν κ T =
      ((TauCeti.Probability.markovChainLaw ν κ).map (fun x (i : Fin T) ↦ x i.1)).map
        (WithLp.toLp 1) := by
    rw [markovLpLaw, Measure.map_map (WithLp.measurable_toLp 1 _) (by fun_prop)]; rfl
  rw [hpre]
  refine hasFiniteMoment_map_toLp_of_eval _ a fun i ↦ ?_
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  simpa only [Function.comp_def, Measure.markovChainLaw_map_eval] using
    hasFiniteMoment_pow_comp κ hκ hMom ν hν i.1

private lemma hasFiniteMoment_iidLpLaw {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ : TauCeti.HasFiniteMoment 1 π) (T : ℕ) :
    TauCeti.HasFiniteMoment 1 (iidLpLaw π T) := by
  obtain ⟨a⟩ := Measure.nonempty_of_neZero π
  refine hasFiniteMoment_map_toLp_of_eval _ a fun i ↦ ?_
  rwa [(measurePreserving_eval (fun _ : Fin T ↦ π) i).map_eq]

private lemma hasFiniteMoment_of_integrable_dist_prod {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π)) :
    TauCeti.HasFiniteMoment 1 π := by
  obtain ⟨x₀, hx₀⟩ := ((integrable_prod_iff hΔ.aestronglyMeasurable).mp hΔ).1.exists
  exact TauCeti.hasFiniteMoment_def.mpr ⟨x₀, memLp_dist_iff_memLp_edist.1
    (memLp_one_iff_integrable.2 (by simpa only [dist_comm] using hx₀))⟩

private lemma forall_hasFiniteMoment_kernel_of_stationary {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hπ_mom : TauCeti.HasFiniteMoment 1 π) (x : Ξ) :
    TauCeti.HasFiniteMoment 1 (κ x) := by
  have : StandardBorelSpace Ξ := inferInstance
  obtain ⟨a⟩ := Measure.nonempty_of_neZero π
  have hπ_mom' : TauCeti.HasFiniteMoment 1 (κ ∘ₘ π) := by rwa [hπ_stat]
  have ha' : ∫⁻ z : Ξ, edist a z ∂(κ ∘ₘ π) < ∞ :=
    ((hasFiniteMoment_one_iff_lintegral a (κ ∘ₘ π)).1 hπ_mom').lt_top
  change ∫⁻ z : Ξ, edist a z ∂(π.bind κ) < ∞ at ha'
  rw [Measure.lintegral_bind κ.aemeasurable (measurable_edist_from a).aemeasurable] at ha'
  obtain ⟨y₀, hy₀⟩ := (ae_lt_top (measurable_edist_from a).lintegral_kernel ha'.ne).exists
  have hmy₀ := (hasFiniteMoment_one_iff_lintegral a (κ y₀)).2 hy₀.ne
  have hW : TauCeti.wassersteinEDist 1 (κ y₀) (κ x) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top y₀ x)) (hκ y₀ x)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hmy₀).2 hW

private lemma wassersteinEDist_dirac_eq_ofReal_integral {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ : TauCeti.HasFiniteMoment 1 π) (x : Ξ) :
    TauCeti.wassersteinEDist 1 (Measure.dirac x) π = ENNReal.ofReal (∫ y, dist x y ∂π) := by
  have hx_int := integrable_dist_of_hasFiniteMoment π hπ x
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_one_eq_lintegral_eNorm (measurable_edist_from x).aestronglyMeasurable]
  simp_rw [eNorm_eq_self, edist_dist]
  exact (ofReal_integral_eq_lintegral_ofReal hx_int (.of_forall fun _ ↦ dist_nonneg)).symm

private lemma wassersteinEDist_comp_stationary_le {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (hπ_stat : κ ∘ₘ π = π) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hπ_mom : TauCeti.HasFiniteMoment 1 π)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν)
    (hκν : TauCeti.HasFiniteMoment 1 (κ ∘ₘ ν)) :
    (TauCeti.wassersteinEDist 1 (κ ∘ₘ ν) π).toReal ≤
      θ * (TauCeti.wassersteinEDist 1 ν π).toReal := by
  have : StandardBorelSpace Ξ := inferInstance
  let θnn : ℝ≥0 := ⟨θ, hθ0⟩
  have hco : (θnn : ℝ≥0∞) = ENNReal.ofReal θ := (ENNReal.ofReal_eq_coe_nnreal hθ0).symm
  have hπ_mom' : TauCeti.HasFiniteMoment 1 (κ ∘ₘ π) := by rwa [hπ_stat]
  have hcomp := TauCeti.wassersteinEDist_comp_le_mul (p := 1) le_rfl ENNReal.one_ne_top
    hκν hπ_mom' (fun u v ↦ by rw [hco]; exact hκ u v)
  rw [hπ_stat] at hcomp
  have hW_ne_top : TauCeti.wassersteinEDist 1 ν π ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hπ_mom).1 hν
  rw [hco, ← ENNReal.ofReal_toReal hW_ne_top, ← ENNReal.ofReal_mul hθ0] at hcomp
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp
  rwa [ENNReal.toReal_ofReal (mul_nonneg hθ0 ENNReal.toReal_nonneg)] at h1

private lemma integrable_integral_dist_right {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
    (ν₁ π : Measure Ξ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure π]
    (hν₁ : TauCeti.HasFiniteMoment 1 ν₁) (hπ : TauCeti.HasFiniteMoment 1 π) :
    Integrable (fun x : Ξ ↦ ∫ y, dist x y ∂π) ν₁ := by
  let g : Ξ → ℝ := fun x ↦ ∫ y, dist x y ∂π
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero π
  have hx₀_int := integrable_dist_of_hasFiniteMoment π hπ x₀
  have hx₀_nu_int : Integrable (fun x ↦ dist x x₀) ν₁ := by
    simpa only [dist_comm] using integrable_dist_of_hasFiniteMoment ν₁ hν₁ x₀
  refine (hx₀_nu_int.add (integrable_const (∫ y, dist x₀ y ∂π))).mono'
    (continuous_fst.dist continuous_snd).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ dist_nonneg)]
  have hx_int := integrable_dist_point π hx₀_int x
  calc g x = ∫ y, dist x y ∂π := rfl
    _ ≤ ∫ y, (dist x x₀ + dist x₀ y) ∂π :=
        integral_mono hx_int ((integrable_const _).add hx₀_int) fun y ↦ dist_triangle x x₀ y
    _ = dist x x₀ + ∫ y, dist x₀ y ∂π := by
        rw [integral_add (integrable_const _) hx₀_int, integral_const, probReal_univ, one_smul]

private lemma integral_integral_dist_le_wasserstein_add_spread {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (ν₁ π : Measure Ξ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure π]
    (hν₁ : TauCeti.HasFiniteMoment 1 ν₁) (hπ : TauCeti.HasFiniteMoment 1 π)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π)) :
    ∫ x, (∫ y, dist x y ∂π) ∂ν₁ ≤
      (TauCeti.wassersteinEDist 1 ν₁ π).toReal + ∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π) := by
  have : PolishSpace Ξ := PolishSpace.mk
  have : StandardBorelSpace Ξ := inferInstance
  obtain ⟨γ, hγc, hγe⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top ν₁ π ⟨ν₁.prod π, TauCeti.isCoupling_prod ν₁ π⟩
  have : IsProbabilityMeasure γ := hγc.isProbabilityMeasure
  have hW_ne_top : TauCeti.wassersteinEDist 1 ν₁ π ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hπ).1 hν₁
  have hγ_int : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) γ := by
    refine ⟨(continuous_fst.dist continuous_snd).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ z : Ξ × Ξ, ‖dist z.1 z.2‖ₑ ∂γ) = TauCeti.wassersteinEDist 1 ν₁ π := by
      rw [← hγe, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      simp [edist_dist, Real.eNorm_eq_ofReal dist_nonneg]
    rw [heq]; exact hW_ne_top.lt_top
  have hγ_val : ∫ z : Ξ × Ξ, dist z.1 z.2 ∂γ = (TauCeti.wassersteinEDist 1 ν₁ π).toReal := by
    have h1 : ENNReal.ofReal (∫ z : Ξ × Ξ, dist z.1 z.2 ∂γ) =
        TauCeti.wassersteinEDist 1 ν₁ π := by
      rw [ofReal_integral_eq_lintegral_ofReal hγ_int (.of_forall fun _ ↦ dist_nonneg), ← hγe,
        eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      simp [edist_dist]
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ dist_nonneg)]
  let g : Ξ → ℝ := fun x ↦ ∫ y, dist x y ∂π
  have hg_sm : StronglyMeasurable g :=
    (continuous_fst.dist continuous_snd).stronglyMeasurable.integral_prod_right
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero π
  have hx₀_int := integrable_dist_of_hasFiniteMoment π hπ x₀
  have hg_fst_int : Integrable (fun z : Ξ × Ξ ↦ g z.1) γ :=
    (integrable_map_measure hg_sm.aestronglyMeasurable measurable_fst.aemeasurable).1
      (by rw [hγc.measurePreserving_fst.map_eq]; exact integrable_integral_dist_right ν₁ π hν₁ hπ)
  have hg_snd_int : Integrable (fun z : Ξ × Ξ ↦ g z.2) γ := by
    have hg_pi_int : Integrable g π := ((integrable_prod_iff hΔ.aestronglyMeasurable).mp hΔ).2.congr
      (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ Real.norm_of_nonneg dist_nonneg))
    exact (integrable_map_measure hg_sm.aestronglyMeasurable measurable_snd.aemeasurable).1
      (by rwa [hγc.measurePreserving_snd.map_eq])
  have hg_pt : ∀ z : Ξ × Ξ, g z.1 ≤ dist z.1 z.2 + g z.2 := fun z ↦ by
    have hz1 := integrable_dist_point π hx₀_int z.1
    have hz2 := integrable_dist_point π hx₀_int z.2
    calc g z.1 = ∫ y, dist z.1 y ∂π := rfl
      _ ≤ ∫ y, (dist z.1 z.2 + dist z.2 y) ∂π :=
          integral_mono hz1 ((integrable_const _).add hz2) fun y ↦ dist_triangle z.1 z.2 y
      _ = dist z.1 z.2 + g z.2 := by
          rw [integral_add (integrable_const _) hz2, integral_const, probReal_univ, one_smul]
  have hsnd : ∫ z : Ξ × Ξ, g z.2 ∂γ = ∫ x', g x' ∂π := by
    rw [← hγc.measurePreserving_snd.map_eq,
      integral_map measurable_snd.aemeasurable hg_sm.aestronglyMeasurable]
  conv_lhs => rw [← hγc.measurePreserving_fst.map_eq,
    integral_map measurable_fst.aemeasurable hg_sm.aestronglyMeasurable]
  calc ∫ z : Ξ × Ξ, g z.1 ∂γ
      ≤ ∫ z : Ξ × Ξ, (dist z.1 z.2 + g z.2) ∂γ :=
        integral_mono hg_fst_int (hγ_int.add hg_snd_int) hg_pt
    _ = (∫ z : Ξ × Ξ, dist z.1 z.2 ∂γ) + ∫ z : Ξ × Ξ, g z.2 ∂γ :=
        integral_add hγ_int hg_snd_int
    _ = (TauCeti.wassersteinEDist 1 ν₁ π).toReal + ∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π) := by
        rw [hγ_val, hsnd, integral_prod _ hΔ]

private def geomCoeffA (θ : ℝ) (T : ℕ) : ℝ := ∑ k ∈ Finset.range T, θ ^ k

private def geomCoeffB (θ : ℝ) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (T - 1), ((T - 1 - k : ℕ) : ℝ) * θ ^ (k + 1)

private lemma geomCoeffA_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (T : ℕ) : 0 ≤ geomCoeffA θ T :=
  Finset.sum_nonneg fun k _ ↦ pow_nonneg hθ k

private lemma geomCoeffA_succ (θ : ℝ) (T : ℕ) :
    1 + θ * geomCoeffA θ T = geomCoeffA θ (T + 1) := by
  rw [geomCoeffA, geomCoeffA, Finset.sum_range_succ']
  simp [Finset.mul_sum, pow_succ', add_comm]

private lemma geomCoeffB_succ (θ : ℝ) (T : ℕ) :
    θ * geomCoeffA θ T + geomCoeffB θ T = geomCoeffB θ (T + 1) := by
  cases T with
  | zero => simp [geomCoeffA, geomCoeffB]
  | succ n =>
    simp only [geomCoeffA, geomCoeffB, Nat.add_sub_cancel]
    rw [Finset.mul_sum, Finset.sum_range_succ (fun k ↦ θ * θ ^ k),
      Finset.sum_range_succ (fun k ↦ ((n + 1 - k : ℕ) : ℝ) * θ ^ (k + 1))]
    have hsplit : ∑ k ∈ Finset.range n, ((n + 1 - k : ℕ) : ℝ) * θ ^ (k + 1) =
        ∑ k ∈ Finset.range n, (θ * θ ^ k + ((n - k : ℕ) : ℝ) * θ ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.1 hk
      have hcast : ((n + 1 - k : ℕ) : ℝ) = 1 + ((n - k : ℕ) : ℝ) := by
        have hnat : n + 1 - k = 1 + (n - k) := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hcast, add_mul, one_mul, pow_succ']
    rw [hsplit, Finset.sum_add_distrib]; simp [pow_succ']; ring

private lemma geomCoeffA_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (T : ℕ) :
    geomCoeffA θ T ≤ 1 / (1 - θ) := by
  rw [le_div_iff₀ (sub_pos.2 hθ1), geomCoeffA, geom_sum_mul_neg]; linarith [pow_nonneg hθ0 T]

private lemma geomCoeffB_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (T : ℕ) :
    geomCoeffB θ T ≤ ((T - 1 : ℕ) : ℝ) * θ / (1 - θ) := by
  have hle : geomCoeffB θ T ≤ ((T - 1 : ℕ) : ℝ) * θ * geomCoeffA θ (T - 1) := by
    rw [geomCoeffB, geomCoeffA, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < T - 1 := Finset.mem_range.1 hk
    have hsub : ((T - 1 - k : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.sub_le (T - 1) k)
    rw [pow_succ]
    calc ((T - 1 - k : ℕ) : ℝ) * (θ ^ k * θ)
        ≤ ((T - 1 : ℕ) : ℝ) * (θ ^ k * θ) :=
          mul_le_mul_of_nonneg_right hsub (mul_nonneg (pow_nonneg hθ0 k) hθ0)
      _ = ((T - 1 : ℕ) : ℝ) * θ * θ ^ k := by ring
  calc geomCoeffB θ T ≤ ((T - 1 : ℕ) : ℝ) * θ * geomCoeffA θ (T - 1) := hle
    _ ≤ ((T - 1 : ℕ) : ℝ) * θ * (1 / (1 - θ)) :=
        mul_le_mul_of_nonneg_left (geomCoeffA_le hθ0 hθ1 (T - 1)) (by positivity)
    _ = ((T - 1 : ℕ) : ℝ) * θ / (1 - θ) := by ring

private lemma wassersteinEDist_markovLpLaw_le_geom {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (hπ_mom : TauCeti.HasFiniteMoment 1 π)
    (hMom : ∀ x, TauCeti.HasFiniteMoment 1 (κ x))
    (T : ℕ) (ν₁ : Measure Ξ) [IsProbabilityMeasure ν₁] (hν₁ : TauCeti.HasFiniteMoment 1 ν₁) :
    TauCeti.wassersteinEDist 1 (markovLpLaw ν₁ κ T) (iidLpLaw π T) ≤
      ENNReal.ofReal ((TauCeti.wassersteinEDist 1 ν₁ π).toReal * geomCoeffA θ T +
        (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * geomCoeffB θ T) := by
  let Δπ := ∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)
  induction T generalizing ν₁ with
  | zero =>
    have h0 : TauCeti.wassersteinEDist 1 (markovLpLaw ν₁ κ 0) (iidLpLaw π 0) = 0 := by
      refine le_antisymm ?_ bot_le
      refine (TauCeti.wassersteinEDist_le
        (TauCeti.isCoupling_prod (markovLpLaw ν₁ κ 0) (iidLpLaw π 0)) 1).trans_eq ?_
      rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      have hzero : (fun z : PiLp 1 (fun _ : Fin 0 ↦ Ξ) × PiLp 1 (fun _ : Fin 0 ↦ Ξ) ↦
          ‖edist z.1 z.2‖ₑ) = fun _ ↦ 0 := by
        funext z; have heq : z.1 = z.2 := PiLp.ext fun i ↦ Fin.elim0 i
        rw [heq, edist_self, eNorm_zero]
      rw [hzero, lintegral_zero]
    rw [h0]; exact bot_le
  | succ T ih =>
    have : PolishSpace (PiLp 1 (fun _ : Fin T ↦ Ξ)) := PolishSpace.mk
    have : StandardBorelSpace (PiLp 1 (fun _ : Fin T ↦ Ξ)) := inferInstance
    have : PolishSpace (WithLp 1 (Ξ × PiLp 1 (fun _ : Fin T ↦ Ξ))) := PolishSpace.mk
    have : StandardBorelSpace (WithLp 1 (Ξ × PiLp 1 (fun _ : Fin T ↦ Ξ))) := inferInstance
    have hIso : TauCeti.wassersteinEDist 1 (markovLpLaw ν₁ κ (T + 1)) (iidLpLaw π (T + 1)) =
        TauCeti.wassersteinEDist 1 ((markovLpLaw ν₁ κ (T + 1)).map (splitLpEquiv Ξ T))
          ((iidLpLaw π (T + 1)).map (splitLpEquiv Ξ T)) :=
      (TauCeti.wassersteinEDist_map_eq (splitLpEquiv Ξ T).measurableEmbedding
        (isometry_splitLpEquiv T) _ _).symm
    rw [hIso, map_splitLpEquiv_markovLpLaw, map_splitLpEquiv_iidLpLaw]
    have hm1 : TauCeti.HasFiniteMoment 1 (markovSplitKernel κ T ∘ₘ ν₁) := by
      rw [← map_splitLpEquiv_markovLpLaw]
      exact (TauCeti.hasFiniteMoment_map_iff (isometry_splitLpEquiv T)).2
        (hasFiniteMoment_markovLpLaw κ hκ hMom ν₁ hν₁ (T + 1))
    have hm2 : TauCeti.HasFiniteMoment 1 (iidSplitKernel π T ∘ₘ ν₁) := by
      rw [iidSplitKernel_comp, TauCeti.hasFiniteMoment_map_toLp_prod_iff ENNReal.one_ne_top
        measurable_edist measurable_edist]
      exact ⟨hν₁, hasFiniteMoment_iidLpLaw π hπ_mom T⟩
    have htri := TauCeti.wassersteinEDist_triangle
      (X := WithLp 1 (Ξ × PiLp 1 (fun _ : Fin T ↦ Ξ))) measurable_edist le_rfl
      (markovSplitKernel κ T ∘ₘ ν₁) (iidSplitKernel π T ∘ₘ ν₁) (iidSplitKernel π T ∘ₘ π)
    have hterm2 : TauCeti.wassersteinEDist 1 (iidSplitKernel π T ∘ₘ ν₁)
        (iidSplitKernel π T ∘ₘ π) = TauCeti.wassersteinEDist 1 ν₁ π := by
      rw [iidSplitKernel_comp, iidSplitKernel_comp]
      exact TauCeti.wassersteinEDist_map_toLp_prod_right (p := 1) ENNReal.one_ne_top
        (measurable_edist (α := Ξ)) (measurable_edist (α := PiLp 1 (fun _ : Fin T ↦ Ξ)))
    have hW_ne_top : TauCeti.wassersteinEDist 1 ν₁ π ≠ ∞ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hπ_mom).1 hν₁
    let g : Ξ × Ξ → ℝ≥0∞ := fun z ↦
      TauCeti.wassersteinEDist 1 (markovLpLaw (κ z.1) κ T) (iidLpLaw π T)
    have hg_meas : Measurable g := by
      let iidPM : ProbabilityMeasure (PiLp 1 (fun _ : Fin T ↦ Ξ)) := ⟨iidLpLaw π T, inferInstance⟩
      have h1 :
          (fun x : Ξ ↦ TauCeti.wassersteinEDist 1 (markovLpLaw (κ x) κ T) (iidLpLaw π T)) =
          (fun p : ProbabilityMeasure (PiLp 1 (fun _ : Fin T ↦ Ξ)) ×
              ProbabilityMeasure (PiLp 1 (fun _ : Fin T ↦ Ξ)) ↦
            TauCeti.wassersteinEDist 1 p.1.toMeasure p.2.toMeasure) ∘
          (fun x : Ξ ↦ ((stepTrajKernel κ T).probabilityMeasure x, iidPM)) := by
        funext x; simp [stepTrajKernel_apply, iidPM]
      have hg1 : Measurable (fun x : Ξ ↦
          TauCeti.wassersteinEDist 1 (markovLpLaw (κ x) κ T) (iidLpLaw π T)) := by
        rw [h1]; exact (TauCeti.measurable_wassersteinEDist 1).comp
          ((stepTrajKernel κ T).measurable_probabilityMeasure.prodMk measurable_const)
      exact hg1.comp measurable_fst
    let gm : Ξ → Ξ × Ξ := fun x ↦ (x, id x)
    have hgm : Measurable gm := measurable_id.prodMk measurable_id
    have hgp : TauCeti.graphPlan id ν₁ = ν₁.map gm := TauCeti.graphPlan_def id ν₁
    have hdiag_ae : ∀ᵐ z : Ξ × Ξ ∂(TauCeti.graphPlan id ν₁), z.1 = z.2 := by
      have hset : {a : Ξ × Ξ | ¬a.1 = a.2} = (Set.diagonal Ξ)ᶜ := rfl
      have hpre : gm ⁻¹' (Set.diagonal Ξ)ᶜ = ∅ := by ext x; simp [gm]
      rw [ae_iff, hset, hgp, Measure.map_apply hgm measurableSet_diagonal.compl, hpre,
        measure_empty]
    have hpt_diag : ∀ᵐ z ∂(TauCeti.graphPlan id ν₁),
        TauCeti.wassersteinEDist 1 (markovSplitKernel κ T z.1) (iidSplitKernel π T z.2) ≤ g z := by
      filter_upwards [hdiag_ae] with z hz
      rw [← hz, markovSplitKernel, iidSplitKernel,
        Kernel.map_apply _ (WithLp.measurable_toLp 1 _),
        Kernel.map_apply _ (WithLp.measurable_toLp 1 _),
        Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
        stepTrajKernel_apply]
      exact (TauCeti.wassersteinEDist_map_toLp_prod_left (p := 1) ENNReal.one_ne_top
        (measurable_edist (α := Ξ)) (measurable_edist (α := PiLp 1 (fun _ : Fin T ↦ Ξ)))).le
    have hterm1 : TauCeti.wassersteinEDist 1 (markovSplitKernel κ T ∘ₘ ν₁)
        (iidSplitKernel π T ∘ₘ ν₁) ≤
        ∫⁻ x : Ξ, TauCeti.wassersteinEDist 1 (markovLpLaw (κ x) κ T) (iidLpLaw π T) ∂ν₁ := by
      refine (TauCeti.wassersteinEDist_comp_le_eLpNorm (p := 1) le_rfl ENNReal.one_ne_top
        hm1 hm2 (TauCeti.isCoupling_graphPlan_id ν₁) hpt_diag).trans_eq ?_
      rw [hgp, eLpNorm_map_measure (hg_meas.aestronglyMeasurable (μ := ν₁.map gm)) hgm.aemeasurable,
        eLpNorm_one_eq_lintegral_eNorm (hg_meas.comp hgm).aestronglyMeasurable]
      simp [g, gm]
    have hih_x : ∀ x : Ξ,
        TauCeti.wassersteinEDist 1 (markovLpLaw (κ x) κ T) (iidLpLaw π T) ≤
          ENNReal.ofReal (θ * geomCoeffA θ T * (∫ y, dist x y ∂π) + Δπ * geomCoeffB θ T) := by
      intro x
      have hWkx_real : (TauCeti.wassersteinEDist 1 (κ x) π).toReal ≤ θ * ∫ y, dist x y ∂π := by
        have hcomp := wassersteinEDist_comp_stationary_le κ π hπ_stat hθ0 hκ hπ_mom
          (Measure.dirac x) (TauCeti.hasFiniteMoment_dirac 1 x)
          (by simpa [Measure.dirac_bind κ.measurable] using hMom x)
        rwa [Measure.dirac_bind κ.measurable,
          wassersteinEDist_dirac_eq_ofReal_integral π hπ_mom x,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ dist_nonneg)] at hcomp
      refine (ih (κ x) (hMom x)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hA_nn : 0 ≤ geomCoeffA θ T := geomCoeffA_nonneg hθ0 T
      nlinarith
    have hint_x :
        ∫⁻ x : Ξ, TauCeti.wassersteinEDist 1 (markovLpLaw (κ x) κ T) (iidLpLaw π T) ∂ν₁ ≤
          ENNReal.ofReal (θ * geomCoeffA θ T * ((TauCeti.wassersteinEDist 1 ν₁ π).toReal + Δπ) +
            Δπ * geomCoeffB θ T) := by
      have hint_g := integrable_integral_dist_right ν₁ π hν₁ hπ_mom
      have hg_nu_int : Integrable (fun x : Ξ ↦
          θ * geomCoeffA θ T * (∫ y, dist x y ∂π) + Δπ * geomCoeffB θ T) ν₁ :=
        (hint_g.const_mul _).add (integrable_const _)
      have hB_nn : 0 ≤ geomCoeffB θ T :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _)
      have hΔ_nn : 0 ≤ Δπ := integral_nonneg fun _ ↦ dist_nonneg
      have hA_nn : 0 ≤ geomCoeffA θ T := geomCoeffA_nonneg hθ0 T
      calc ∫⁻ x : Ξ, TauCeti.wassersteinEDist 1 (markovLpLaw (κ x) κ T) (iidLpLaw π T) ∂ν₁
          ≤ ∫⁻ x : Ξ, ENNReal.ofReal
              (θ * geomCoeffA θ T * (∫ y, dist x y ∂π) + Δπ * geomCoeffB θ T) ∂ν₁ :=
            lintegral_mono hih_x
        _ = ENNReal.ofReal (∫ x : Ξ,
              (θ * geomCoeffA θ T * (∫ y, dist x y ∂π) + Δπ * geomCoeffB θ T) ∂ν₁) := by
            refine (ofReal_integral_eq_lintegral_ofReal hg_nu_int (.of_forall fun x ↦ ?_)).symm
            have hint_y : 0 ≤ ∫ y, dist x y ∂π := integral_nonneg fun _ ↦ dist_nonneg
            positivity
        _ ≤ ENNReal.ofReal (θ * geomCoeffA θ T * ((TauCeti.wassersteinEDist 1 ν₁ π).toReal + Δπ) +
              Δπ * geomCoeffB θ T) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add (hint_g.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
            have hspread := integral_integral_dist_le_wasserstein_add_spread ν₁ π hν₁ hπ_mom hΔ
            gcongr
    have hB_nn : 0 ≤ geomCoeffB θ T :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _)
    have hΔ_nn : 0 ≤ Δπ := integral_nonneg fun _ ↦ dist_nonneg
    have hA_nn : 0 ≤ geomCoeffA θ T := geomCoeffA_nonneg hθ0 T
    calc TauCeti.wassersteinEDist 1 (markovSplitKernel κ T ∘ₘ ν₁) (iidSplitKernel π T ∘ₘ π)
        ≤ TauCeti.wassersteinEDist 1 (markovSplitKernel κ T ∘ₘ ν₁) (iidSplitKernel π T ∘ₘ ν₁) +
            TauCeti.wassersteinEDist 1 (iidSplitKernel π T ∘ₘ ν₁) (iidSplitKernel π T ∘ₘ π) := htri
      _ ≤ ENNReal.ofReal (θ * geomCoeffA θ T * ((TauCeti.wassersteinEDist 1 ν₁ π).toReal + Δπ) +
            Δπ * geomCoeffB θ T) + ENNReal.ofReal (TauCeti.wassersteinEDist 1 ν₁ π).toReal := by
          conv_lhs => rw [hterm2, ← ENNReal.ofReal_toReal hW_ne_top]
          exact add_le_add (hterm1.trans hint_x) le_rfl
      _ = ENNReal.ofReal ((TauCeti.wassersteinEDist 1 ν₁ π).toReal * geomCoeffA θ (T + 1) +
            Δπ * geomCoeffB θ (T + 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
          congr 1; rw [← geomCoeffA_succ θ T, ← geomCoeffB_succ θ T]; ring

/-- Sequential `1`-Wasserstein trajectory coupling bound on `PiLp 1 (fun _ : Fin T ↦ Ξ)`
between a `T`-step Markov chain started from `ν₁` and the `T`-fold i.i.d. stationary product
law `π^{\otimes T}`. -/
theorem wasserstein_markov_traj_bound {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (ν₁ : Measure Ξ) [IsProbabilityMeasure ν₁] (hν₁ : TauCeti.HasFiniteMoment 1 ν₁)
    (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw ν₁ κ).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)) ≤
      ENNReal.ofReal (((TauCeti.wassersteinEDist 1 ν₁ π).toReal +
        ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ) / (1 - θ)) := by
  have hπ_mom := hasFiniteMoment_of_integrable_dist_prod π hΔ
  have hMom := forall_hasFiniteMoment_kernel_of_stationary κ π hπ_stat hκ hπ_mom
  refine (wassersteinEDist_markovLpLaw_le_geom κ π hπ_stat hθ0 hκ hΔ hπ_mom hMom
    T ν₁ hν₁).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < 1 - θ := sub_pos.2 hθ1
  have hΔ_nn : 0 ≤ ∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π) := integral_nonneg fun _ ↦ dist_nonneg
  have h1_le : (TauCeti.wassersteinEDist 1 ν₁ π).toReal * geomCoeffA θ T ≤
      (TauCeti.wassersteinEDist 1 ν₁ π).toReal / (1 - θ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (geomCoeffA_le hθ0 hθ1 T) ENNReal.toReal_nonneg
  have h2_le : (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * geomCoeffB θ T ≤
      ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ / (1 - θ) := by
    calc (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * geomCoeffB θ T
        ≤ (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * (((T - 1 : ℕ) : ℝ) * θ / (1 - θ)) :=
          mul_le_mul_of_nonneg_left (geomCoeffB_le hθ0 hθ1 T) hΔ_nn
      _ = ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ / (1 - θ) := by ring
  calc (TauCeti.wassersteinEDist 1 ν₁ π).toReal * geomCoeffA θ T +
        (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * geomCoeffB θ T
      ≤ (TauCeti.wassersteinEDist 1 ν₁ π).toReal / (1 - θ) +
          ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ / (1 - θ) :=
        add_le_add h1_le h2_le
    _ = ((TauCeti.wassersteinEDist 1 ν₁ π).toReal +
          ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ) / (1 - θ) := by ring

/-- Stationary specialization (`ν₁ = π`) of `wasserstein_markov_traj_bound`. -/
theorem wasserstein_markov_traj_bound_stationary {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw π κ).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)) ≤
      ENNReal.ofReal ((T : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ / (1 - θ)) := by
  have hbase := wasserstein_markov_traj_bound κ π hπ_stat hθ0 hθ1 hκ hΔ π
    (hasFiniteMoment_of_integrable_dist_prod π hΔ) T
  rw [TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, zero_add] at hbase
  refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < 1 - θ := sub_pos.2 hθ1
  have hΔ_nn : 0 ≤ ∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π) := integral_nonneg fun _ ↦ dist_nonneg
  have hT_le : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Nat.sub_le T 1)
  gcongr

/-- Burned-in specialization (`ν₁ = κ ∘ₘ ν₀`) of `wasserstein_markov_traj_bound`. -/
theorem wasserstein_markov_traj_bound_comp {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (ν₀ : Measure Ξ) [IsProbabilityMeasure ν₀] (hν₀ : TauCeti.HasFiniteMoment 1 ν₀)
    (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw (κ ∘ₘ ν₀) κ).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)) ≤
      ENNReal.ofReal (((TauCeti.wassersteinEDist 1 ν₀ π).toReal +
        ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π))) * θ / (1 - θ)) := by
  have hπ_mom := hasFiniteMoment_of_integrable_dist_prod π hΔ
  have hMom := forall_hasFiniteMoment_kernel_of_stationary κ π hπ_stat hκ hπ_mom
  have hν₁ := hasFiniteMoment_comp_of_contraction κ hκ hMom ν₀ hν₀
  refine (wasserstein_markov_traj_bound κ π hπ_stat hθ0 hθ1 hκ hΔ (κ ∘ₘ ν₀) hν₁ T).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hW_real := wassersteinEDist_comp_stationary_le κ π hπ_stat hθ0 hκ hπ_mom ν₀ hν₀ hν₁
  have h1 : 0 < 1 - θ := sub_pos.2 hθ1
  calc ((TauCeti.wassersteinEDist 1 (κ ∘ₘ ν₀) π).toReal +
          ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ) / (1 - θ)
      ≤ (θ * (TauCeti.wassersteinEDist 1 ν₀ π).toReal +
          ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ) / (1 - θ) := by gcongr
    _ = ((TauCeti.wassersteinEDist 1 ν₀ π).toReal +
          ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π))) * θ / (1 - θ) := by ring

private lemma sum_rpow_two_le_sum_rpow_two {ι : Type*} (s : Finset ι) (d : ι → ℝ≥0∞) :
    ∑ i ∈ s, d i ^ (2 : ℝ) ≤ (∑ i ∈ s, d i) ^ (2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (add_le_add le_rfl ih).trans ?_
    simp only [ENNReal.rpow_two]; rw [add_sq]
    exact add_le_add (le_add_of_le_of_nonneg le_rfl bot_le) le_rfl

private lemma lipschitzWith_lp1ToLp2 {Ξ : Type*} [PseudoEMetricSpace Ξ] (T : ℕ) :
    LipschitzWith 1 (fun w : PiLp 1 (fun _ : Fin T ↦ Ξ) ↦ WithLp.toLp 2 (WithLp.ofLp w)) := by
  rw [LipschitzWith]; intro u v
  rw [ENNReal.coe_one, one_mul, PiLp.edist_eq_sum (p := 2) (by norm_num),
    PiLp.edist_eq_sum (p := 1) (by simp)]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one, ENNReal.toReal_ofNat]
  calc (∑ i : Fin T, edist (u i) (v i) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
      ≤ ((∑ i : Fin T, edist (u i) (v i)) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow (sum_rpow_two_le_sum_rpow_two Finset.univ _) (by norm_num)
    _ = ∑ i : Fin T, edist (u i) (v i) := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]

private lemma wassersteinEDist_lp2_le_lp1 {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ]
    (μ : Measure (ℕ → Ξ)) [IsProbabilityMeasure μ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (T : ℕ) :
    TauCeti.wassersteinEDist 1
        (μ.map (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 2)) ≤
      TauCeti.wassersteinEDist 1
        (μ.map (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)) := by
  let f : PiLp 1 (fun _ : Fin T ↦ Ξ) → PiLp 2 (fun _ : Fin T ↦ Ξ) :=
    fun w ↦ WithLp.toLp 2 (WithLp.ofLp w)
  have hf_meas : Measurable f := (WithLp.measurable_toLp 2 _).comp (WithLp.measurable_ofLp 1 _)
  have h1 : μ.map (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x i.1)) =
      (μ.map (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1))).map f := by
    rw [Measure.map_map hf_meas (by fun_prop)]; rfl
  have h2 : (Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 2) =
      ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1)).map f := by
    rw [Measure.map_map hf_meas (WithLp.measurable_toLp 1 _)]; rfl
  rw [h1, h2]
  have hmap := TauCeti.wassersteinEDist_map_le_mul (p := 1)
    (measurable_edist (α := PiLp 2 (fun _ : Fin T ↦ Ξ))) hf_meas (lipschitzWith_lp1ToLp2 T)
    (μ.map (fun x : ℕ → Ξ ↦ WithLp.toLp 1 (fun i : Fin T ↦ x i.1)))
    ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 1))
  rwa [ENNReal.coe_one, one_mul] at hmap

/-- Sequential `1`-Wasserstein trajectory coupling bound on `PiLp 2 (fun _ : Fin T ↦ Ξ)`
between a `T`-step Markov chain started from `ν₁` and the `T`-fold i.i.d. stationary product
law `π^{\otimes T}`. -/
theorem wasserstein_markov_traj_bound_lp2 {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (ν₁ : Measure Ξ) [IsProbabilityMeasure ν₁] (hν₁ : TauCeti.HasFiniteMoment 1 ν₁)
    (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw ν₁ κ).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 2)) ≤
      ENNReal.ofReal (((TauCeti.wassersteinEDist 1 ν₁ π).toReal +
        ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ) / (1 - θ)) :=
  (wassersteinEDist_lp2_le_lp1 _ π T).trans
    (wasserstein_markov_traj_bound κ π hπ_stat hθ0 hθ1 hκ hΔ ν₁ hν₁ T)

/-- Stationary specialization (`ν₁ = π`) of `wasserstein_markov_traj_bound_lp2`. -/
theorem wasserstein_markov_traj_bound_stationary_lp2 {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw π κ).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 2)) ≤
      ENNReal.ofReal ((T : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π)) * θ / (1 - θ)) :=
  (wassersteinEDist_lp2_le_lp1 _ π T).trans
    (wasserstein_markov_traj_bound_stationary κ π hπ_stat hθ0 hθ1 hκ hΔ T)

/-- Burned-in specialization (`ν₁ = κ ∘ₘ ν₀`) of `wasserstein_markov_traj_bound_lp2`. -/
theorem wasserstein_markov_traj_bound_comp_lp2 {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [SecondCountableTopology Ξ] [CompleteSpace Ξ]
    (κ : Kernel Ξ Ξ) [IsMarkovKernel κ]
    (π : Measure Ξ) [IsProbabilityMeasure π] (hπ_stat : κ ∘ₘ π = π)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ ENNReal.ofReal θ * edist x y)
    (hΔ : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2) (π.prod π))
    (ν₀ : Measure Ξ) [IsProbabilityMeasure ν₀] (hν₀ : TauCeti.HasFiniteMoment 1 ν₀)
    (T : ℕ) :
    TauCeti.wassersteinEDist 1
        ((TauCeti.Probability.markovChainLaw (κ ∘ₘ ν₀) κ).map
          (fun x : ℕ → Ξ ↦ WithLp.toLp 2 (fun i : Fin T ↦ x i.1)))
        ((Measure.pi (fun _ : Fin T ↦ π)).map (WithLp.toLp 2)) ≤
      ENNReal.ofReal (((TauCeti.wassersteinEDist 1 ν₀ π).toReal +
        ((T - 1 : ℕ) : ℝ) * (∫ z : Ξ × Ξ, dist z.1 z.2 ∂(π.prod π))) * θ / (1 - θ)) :=
  (wassersteinEDist_lp2_le_lp1 _ π T).trans
    (wasserstein_markov_traj_bound_comp κ π hπ_stat hθ0 hθ1 hκ hΔ ν₀ hν₀ T)

/-- Kantorovich–Rubinstein expectation difference bound for a `K`-Lipschitz real function under
a `1`-Wasserstein bound `TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal B`. -/
theorem abs_integral_sub_integral_le_of_lipschitzWith {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : X → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h)
    (hμ : Integrable h μ) (hν : Integrable h ν) {B : ℝ} (hB : 0 ≤ B)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal B) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ (K : ℝ) * B := by
  by_cases hK : K = 0
  · subst hK
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ν]
    · have hEq : h = fun _ ↦ h x₀ := funext fun x ↦ by simpa using hh.dist_le_mul x x₀
      rw [hEq, integral_const, integral_const, probReal_univ, probReal_univ, one_smul, sub_self,
        abs_zero, NNReal.coe_zero, zero_mul]
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    have h1_pos : LipschitzWith 1 (fun x ↦ (K : ℝ)⁻¹ * h x) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK_pos),
        ← Real.dist_eq, inv_mul_le_iff₀ hK_pos]
      exact hh.dist_le_mul x y
    have h1_neg : LipschitzWith 1 (fun x ↦ (K : ℝ)⁻¹ * (-h x)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK_pos),
        neg_sub_neg, ← Real.dist_eq, inv_mul_le_iff₀ hK_pos, dist_comm x y]
      exact hh.dist_le_mul y x
    have hkr_pos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one h1_pos
      (hμ.const_mul _) (hν.const_mul _)
    have hkr_neg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one h1_neg
      (hμ.neg.const_mul _) (hν.neg.const_mul _)
    simp only [integral_const_mul, integral_neg, ← mul_sub] at hkr_pos hkr_neg
    have hle1 : (K : ℝ)⁻¹ * (∫ x, h x ∂μ - ∫ x, h x ∂ν) ≤ B := by
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkr_pos.trans hW)
      rw [ENNReal.toReal_ofReal hB] at h'
      by_cases hs : 0 ≤ (K : ℝ)⁻¹ * (∫ x, h x ∂μ - ∫ x, h x ∂ν)
      · rwa [ENNReal.toReal_ofReal hs] at h'
      · linarith [le_of_not_ge hs]
    have hle2 : (K : ℝ)⁻¹ * (-(∫ x, h x ∂μ - ∫ x, h x ∂ν)) ≤ B := by
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkr_neg.trans hW)
      rw [ENNReal.toReal_ofReal hB, show -∫ x, h x ∂μ - -∫ x, h x ∂ν =
        -(∫ x, h x ∂μ - ∫ x, h x ∂ν) from by ring] at h'
      by_cases hs : 0 ≤ (K : ℝ)⁻¹ * (-(∫ x, h x ∂μ - ∫ x, h x ∂ν))
      · rwa [ENNReal.toReal_ofReal hs] at h'
      · linarith [le_of_not_ge hs]
    rw [abs_le]; constructor
    · linarith [(inv_mul_le_iff₀' hK_pos).1 hle2]
    · exact ((inv_mul_le_iff₀' hK_pos).1 hle1).trans_eq (mul_comm _ _)

end WassersteinTrajectory

end Papers.arxiv_2601_01502
