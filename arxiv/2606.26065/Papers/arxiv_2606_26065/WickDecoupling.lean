module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Independence.CondExp

/-!
# Banach-Valued Order-Two Gaussian Decoupling and Orthonormal Isonormal Laws

Formalizes the Banach-valued order-two Gaussian decoupling inequality for Wick squares
(`\label{lem:wick-decoupling}`, `\eqref{eq:wick-decoupling}`) of `arXiv:2606.26065`
("Localized Centered Second-Chaos Operators"), together with joint Gaussian law identities for
linear combinations and orthonormal evaluations of isonormal Gaussian processes.

## Main declarations

* `Papers.arxiv_2606_26065.hasLaw_linear_pi_gaussianReal`: law of a finite linear
  combination of i.i.d. standard Gaussian coordinates.
* `Papers.arxiv_2606_26065.map_eq_of_linear_gaussianReal`: equality of pushforward laws on a
  separable Banach space via centered Gaussian dual marginals.
* `Papers.arxiv_2606_26065.hasLaw_decoupled_gaussians`: orthogonal rotation of independent
  standard Gaussian vectors `(G, G')` into `((G + G') / √2, (G - G') / √2)`.
* `Papers.arxiv_2606_26065.eLpNorm_wickSquare_le_decoupled`: Banach-valued order-two Gaussian
  decoupling inequality for Wick squares (`\label{lem:wick-decoupling}`,
  `\eqref{eq:wick-decoupling}`).
* `Papers.arxiv_2606_26065.isIsonormalProcess_hasLaw_pi_of_orthonormal`: joint standard product
  Gaussian law of an isonormal process evaluated along a finite orthonormal family.

## Source correspondence

Formalizes Lemma `\label{lem:wick-decoupling}` (`\eqref{eq:wick-decoupling}`) of Section 2.1 in
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_26065

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

private lemma decoupled_polarization_identity (a b a' b' : ℝ) :
    ((a + a') / √2) * ((b - b') / √2) + ((b + b') / √2) * ((a - a') / √2) =
      a * b - a' * b' := by
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  calc ((a + a') / √2) * ((b - b') / √2) + ((b + b') / √2) * ((a - a') / √2)
      = ((a + a') * (b - b') + (b + b') * (a - a')) / (√2 ^ 2) := by ring
    _ = (2 * (a * b - a' * b')) / 2 := by rw [hsq]; ring
    _ = a * b - a' * b' := by ring

private lemma hasLaw_prod_of_iIndepFun_sum_elim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {G G' : Fin m → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim G G') P)
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) P)
    (hG' : ∀ i, HasLaw (G' i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (fun i ↦ G i ω, fun i ↦ G' i ω)) (γ[Fin m].prod γ[Fin m]) P := by
  have hall : HasLaw (fun ω k ↦ Sum.elim G G' k ω)
      (Measure.pi fun _ : Fin m ⊕ Fin m ↦ gaussianReal 0 1) P :=
    hindep.hasLaw_pi (Sum.rec hG hG')
  exact (MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Fin m ⊕ Fin m ↦ (gaussianReal 0 1 : Measure ℝ))).hasLaw.fun_comp hall

/-- A finite linear combination of i.i.d. standard Gaussian coordinates has centered Gaussian law
with variance `∑ i, ‖c i‖₊ ^ 2`. -/
lemma hasLaw_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    HasLaw (fun z : ι → ℝ ↦ ∑ i : ι, c i * z i)
      (gaussianReal 0 (∑ i : ι, ‖c i‖₊ ^ 2)) γ[ι] := by
  let hc : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have hlaw := (isIsonormalProcess_pi_gaussianReal ι).hasLaw hc
  have hnorm : ‖hc‖₊ ^ 2 = ∑ i : ι, ‖c i‖₊ ^ 2 := by
    apply NNReal.coe_injective
    push_cast
    rw [EuclideanSpace.norm_sq_eq]
  rw [hnorm] at hlaw
  exact hlaw

/-- Two measurable maps into a separable real Banach space have equal pushforward laws if every
continuous linear functional maps both to the same centered Gaussian distribution. -/
lemma map_eq_of_linear_gaussianReal {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → E} {g : β → E} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ L : StrongDual ℝ E, ∃ v : ℝ≥0,
      HasLaw (fun a ↦ L (f a)) (gaussianReal 0 v) μ ∧
      HasLaw (fun b ↦ L (g b)) (gaussianReal 0 v) ν) :
    μ.map f = ν.map g := by
  apply Measure.ext_of_charFunDual
  ext L
  obtain ⟨v, h1, h2⟩ := h L
  let φ : ℝ → ℂ := fun y ↦ Complex.exp ((y : ℂ) * Complex.I)
  have hφ : Measurable φ := by fun_prop
  simp only [charFunDual_apply]
  rw [← integral_map L.continuous.measurable.aemeasurable hφ.aestronglyMeasurable,
    ← integral_map L.continuous.measurable.aemeasurable hφ.aestronglyMeasurable,
    Measure.map_map L.continuous.measurable hf, Measure.map_map L.continuous.measurable hg]
  change (∫ y, φ y ∂(μ.map fun a ↦ L (f a))) = ∫ y, φ y ∂(ν.map fun b ↦ L (g b))
  rw [h1.map_eq, h2.map_eq]

/-- Orthogonal rotation of two independent standard Gaussian vectors `(G, G')` into independent
standard Gaussian vectors `((G + G') / √2, (G - G') / √2)`. -/
lemma hasLaw_decoupled_gaussians {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {G G' : Fin m → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim G G') P)
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) P)
    (hG' : ∀ i, HasLaw (G' i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (fun i ↦ (G i ω + G' i ω) / √2, fun i ↦ (G i ω - G' i ω) / √2))
      (γ[Fin m].prod γ[Fin m]) P := by
  classical
  have hall : HasLaw (fun ω k ↦ Sum.elim G G' k ω) γ[Fin m ⊕ Fin m] P :=
    hindep.hasLaw_pi (Sum.rec hG hG')
  let T : (Fin m ⊕ Fin m → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) := fun z ↦
    (fun i ↦ (z (Sum.inl i) + z (Sum.inr i)) / √2,
     fun i ↦ (z (Sum.inl i) - z (Sum.inr i)) / √2)
  have hT_meas : Measurable T :=
    (Measurable.of_eval fun i ↦
      ((measurable_pi_apply (Sum.inl i)).add (measurable_pi_apply (Sum.inr i))).div_const _).prodMk
    (Measurable.of_eval fun i ↦
      ((measurable_pi_apply (Sum.inl i)).sub (measurable_pi_apply (Sum.inr i))).div_const _)
  have hT_law : HasLaw T (γ[Fin m].prod γ[Fin m]) γ[Fin m ⊕ Fin m] := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    rw [← Measure.map_id (μ := γ[Fin m].prod γ[Fin m])]
    refine map_eq_of_linear_gaussianReal hT_meas measurable_id fun L ↦ ?_
    let a : Fin m → ℝ := fun i ↦ L (Pi.single i 1, 0)
    let b : Fin m → ℝ := fun i ↦ L (0, Pi.single i 1)
    have hL_eval (uv : (Fin m → ℝ) × (Fin m → ℝ)) :
        L uv = ∑ i : Fin m, a i * uv.1 i + ∑ i : Fin m, b i * uv.2 i := by
      have hdecomp : uv = (∑ i : Fin m, (uv.1 i • Pi.single i 1, (0 : Fin m → ℝ))) +
          ∑ i : Fin m, ((0 : Fin m → ℝ), uv.2 i • Pi.single i 1) := by
        ext : 1 <;> (ext i; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · have hsm : (uv.1 i • Pi.single i 1, (0 : Fin m → ℝ)) =
            uv.1 i • (Pi.single i 1, (0 : Fin m → ℝ)) := by ext <;> simp
        rw [hsm, map_smul, smul_eq_mul, mul_comm]
      · have hsm : ((0 : Fin m → ℝ), uv.2 i • Pi.single i 1) =
            uv.2 i • ((0 : Fin m → ℝ), Pi.single i 1) := by ext <;> simp
        rw [hsm, map_smul, smul_eq_mul, mul_comm]
    let c : Fin m ⊕ Fin m → ℝ :=
      Sum.elim (fun i ↦ (a i + b i) / √2) (fun i ↦ (a i - b i) / √2)
    have hvar : (∑ k : Fin m ⊕ Fin m, ‖c k‖₊ ^ 2) =
        ∑ k : Fin m ⊕ Fin m, ‖Sum.elim a b k‖₊ ^ 2 := by
      apply NNReal.coe_injective; push_cast
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
      have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      calc ((a i + b i) / √2) ^ 2 + ((a i - b i) / √2) ^ 2
          = ((a i + b i) ^ 2 + (a i - b i) ^ 2) / (√2 ^ 2) := by ring
        _ = (2 * (a i ^ 2 + b i ^ 2)) / 2 := by rw [hsq]; ring
        _ = a i ^ 2 + b i ^ 2 := by ring
    refine ⟨∑ k : Fin m ⊕ Fin m, ‖Sum.elim a b k‖₊ ^ 2, ?_, ?_⟩
    · rw [← hvar]
      refine (hasLaw_linear_pi_gaussianReal c).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [hL_eval (T z)]
      dsimp only [T, c]
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
    · have hemp := (MeasureTheory.measurePreserving_sumPiEquivProdPi
        (fun _ : Fin m ⊕ Fin m ↦ (gaussianReal 0 1 : Measure ℝ))).symm
      refine ((hasLaw_linear_pi_gaussianReal (Sum.elim a b)).fun_comp hemp.hasLaw).congr
        (Filter.Eventually.of_forall fun uv ↦ ?_)
      simp [hL_eval, Fintype.sum_sum_type, MeasurableEquiv.sumPiEquivProdPi]
  exact hT_law.fun_comp hall

private lemma integral_pi_gaussianReal_coord_mul {m : ℕ} [DecidableEq (Fin m)] (i j : Fin m) :
    ∫ y : Fin m → ℝ, y i * y j ∂γ[Fin m] = if i = j then 1 else 0 := by
  have hiso := isIsonormalProcess_pi_gaussianReal (Fin m)
  let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hmul : (fun y : Fin m → ℝ ↦ y i * y j) =
      fun y ↦ piGaussianLinearObservable (Fin m) ei y *
        piGaussianLinearObservable (Fin m) ej y := by
    ext y; simp [ei, ej, PiLp.single_apply]
  rw [hmul, hiso.integral_mul ei ej]
  simp only [ei, ej, EuclideanSpace.inner_single_left, PiLp.single_apply, conj_trivial, one_mul]

/-- **Banach-valued order-two Gaussian decoupling for Wick squares** (`\label{lem:wick-decoupling}`,
`\eqref{eq:wick-decoupling}`): if `B` is a real Banach space, `(G_i)` and `(G'_i)` are i.i.d.
standard real Gaussians, and `g_i = (G_i + G'_i) / √2`, `h_j = (G_j - G'_j) / √2`, then for every
`1 ≤ p < ∞`,
`‖∑_{i,j} (G_i G_j - δ_{ij}) x_{ij}‖_{L^p(Ω; B)} ≤ 2 ‖∑_{i,j} g_i h_j x_{ij}‖_{L^p(Ω; B)}`. -/
theorem eLpNorm_wickSquare_le_decoupled {B Ω : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (x : Fin m → Fin m → B) (G G' : Fin m → Ω → ℝ)
    (hG_meas : ∀ i, Measurable (G i)) (hG'_meas : ∀ i, Measurable (G' i))
    (hindep : iIndepFun (Sum.elim G G') P)
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) P)
    (hG' : ∀ i, HasLaw (G' i) (gaussianReal 0 1) P)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i : Fin m, ∑ j : Fin m,
        (G i ω * G j ω - if i = j then 1 else 0) • x i j) (ENNReal.ofReal p) P ≤
      2 * eLpNorm (fun ω ↦ ∑ i : Fin m, ∑ j : Fin m,
        (((G i ω + G' i ω) / √2) * ((G j ω - G' j ω) / √2)) • x i j)
        (ENNReal.ofReal p) P := by
  classical
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let g : Fin m → Ω → ℝ := fun i ω ↦ (G i ω + G' i ω) / √2
  let h : Fin m → Ω → ℝ := fun j ω ↦ (G j ω - G' j ω) / √2
  let X : Ω → (Fin m → ℝ) := fun ω i ↦ G i ω
  let Y : Ω → (Fin m → ℝ) := fun ω i ↦ G' i ω
  have hX_meas : Measurable X := Measurable.of_eval hG_meas
  have hY_meas : Measurable Y := Measurable.of_eval hG'_meas
  have hindXY : IndepFun X Y P :=
    (indepFun_iff_hasLaw_prodMk_prod ((hindep.precomp Sum.inl_injective).hasLaw_pi hG)
      ((hindep.precomp Sum.inr_injective).hasLaw_pi hG')).2
      (hasLaw_prod_of_iIndepFun_sum_elim hindep hG hG')
  let f : (Fin m → ℝ) × (Fin m → ℝ) → B := fun uv ↦
    ∑ i : Fin m, ∑ j : Fin m, (uv.1 i * uv.1 j - uv.2 i * uv.2 j) • x i j
  have hf_meas : StronglyMeasurable f :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (((continuous_apply i).comp continuous_fst |>.mul
          ((continuous_apply j).comp continuous_fst)).sub
          (((continuous_apply i).comp continuous_snd).mul
            ((continuous_apply j).comp continuous_snd))).stronglyMeasurable.smul_const (x i j)
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        ((((hG i).memLp (memLp_id_gaussianReal' 2 (by simp))).integrable_mul
          ((hG j).memLp (memLp_id_gaussianReal' 2 (by simp)))).sub
          (((hG' i).memLp (memLp_id_gaussianReal' 2 (by simp))).integrable_mul
            ((hG' j).memLp (memLp_id_gaussianReal' 2 (by simp))))).smul_const (x i j)
  have hce : P[fun ω ↦ f (X ω, Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ∫ y, f (X ω, y) ∂(P.map Y) :=
    TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hX_meas.comap_le
      (comap_measurable X) hY_meas hindXY.symm hf_meas hf_int
  have hmapY : P.map Y = γ[Fin m] := ((hindep.precomp Sum.inr_injective).hasLaw_pi hG').map_eq
  have hint_slice (u : Fin m → ℝ) :
      ∫ y, f (u, y) ∂γ[Fin m] =
        ∑ i : Fin m, ∑ j : Fin m, (u i * u j - if i = j then 1 else 0) • x i j := by
    have hmul_int (i j : Fin m) : Integrable (fun y : Fin m → ℝ ↦ y i * y j) γ[Fin m] :=
      ((isIsonormalProcess_pi_gaussianReal (Fin m)).integrable_mul
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).congr
        (Filter.Eventually.of_forall fun y ↦ by simp [PiLp.single_apply])
    have hterm_int (i j : Fin m) :
        Integrable (fun y : Fin m → ℝ ↦ (u i * u j - y i * y j) • x i j) γ[Fin m] :=
      ((integrable_const _).sub (hmul_int i j)).smul_const (x i j)
    dsimp only [f]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, integral_sub (integrable_const _) (hmul_int i j),
      integral_const, probReal_univ, one_smul, integral_pi_gaussianReal_coord_mul]
  have hae_wick : (fun ω ↦ ∑ i : Fin m, ∑ j : Fin m,
      (G i ω * G j ω - if i = j then 1 else 0) • x i j) =ᵐ[P]
      P[fun ω ↦ f (X ω, Y ω) | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [hce] with ω hω; rw [hω, hmapY, hint_slice]
  let D₁ : Ω → B := fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (g i ω * h j ω) • x i j
  let D₂ : Ω → B := fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (h i ω * g j ω) • x i j
  have hf_eq_sum : (fun ω ↦ f (X ω, Y ω)) = D₁ + D₂ := by
    ext ω; simp only [f, D₁, D₂, Pi.add_apply, X, Y, g, h]
    calc ∑ i : Fin m, ∑ j : Fin m, (G i ω * G j ω - G' i ω * G' j ω) • x i j
        = ∑ i : Fin m, ∑ j : Fin m,
            (((G i ω + G' i ω) / √2) * ((G j ω - G' j ω) / √2) +
              ((G j ω + G' j ω) / √2) * ((G i ω - G' i ω) / √2)) • x i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [decoupled_polarization_identity]
      _ = D₁ ω + D₂ ω := by
          simp_rw [D₁, D₂, g, h, add_smul, Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm]
  have hgh_law := hasLaw_decoupled_gaussians hindep hG hG'
  have hhg_law :
      HasLaw (fun ω ↦ (fun i ↦ h i ω, fun i ↦ g i ω)) (γ[Fin m].prod γ[Fin m]) P :=
    (Measure.measurePreserving_swap (μ := γ[Fin m]) (ν := γ[Fin m])).hasLaw.fun_comp hgh_law
  let Φ : (Fin m → ℝ) × (Fin m → ℝ) → B := fun uv ↦
    ∑ i : Fin m, ∑ j : Fin m, (uv.1 i * uv.2 j) • x i j
  have hΦ_meas : StronglyMeasurable Φ :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (((continuous_apply i).comp continuous_fst).mul
          ((continuous_apply j).comp continuous_snd)).stronglyMeasurable.smul_const (x i j)
  have hD2 : eLpNorm D₂ (ENNReal.ofReal p) P =
      eLpNorm Φ (ENNReal.ofReal p) (γ[Fin m].prod γ[Fin m]) := by
    rw [← hhg_law.map_eq, eLpNorm_map_measure hΦ_meas.aestronglyMeasurable hhg_law.aemeasurable]
    rfl
  have hD1 : eLpNorm D₁ (ENNReal.ofReal p) P =
      eLpNorm Φ (ENNReal.ofReal p) (γ[Fin m].prod γ[Fin m]) := by
    rw [← hgh_law.map_eq, eLpNorm_map_measure hΦ_meas.aestronglyMeasurable hgh_law.aemeasurable]
    rfl
  have hD_eq : eLpNorm D₂ (ENNReal.ofReal p) P = eLpNorm D₁ (ENNReal.ofReal p) P :=
    hD2.trans hD1.symm
  calc eLpNorm (fun ω ↦ ∑ i : Fin m, ∑ j : Fin m,
          (G i ω * G j ω - if i = j then 1 else 0) • x i j) (ENNReal.ofReal p) P
      = eLpNorm (P[fun ω ↦ f (X ω, Y ω) | MeasurableSpace.comap X inferInstance])
          (ENNReal.ofReal p) P := eLpNorm_congr_ae hae_wick
    _ ≤ eLpNorm (fun ω ↦ f (X ω, Y ω)) (ENNReal.ofReal p) P :=
        eLpNorm_condExp_le_eLpNorm (fun ω ↦ f (X ω, Y ω)) hp1
    _ = eLpNorm (D₁ + D₂) (ENNReal.ofReal p) P := by rw [hf_eq_sum]
    _ ≤ eLpNorm D₁ (ENNReal.ofReal p) P + eLpNorm D₂ (ENNReal.ofReal p) P := eLpNorm_add_le hp1
    _ = 2 * eLpNorm D₁ (ENNReal.ofReal p) P := by rw [hD_eq, two_mul]

/-- The joint law of `W` evaluated along a finite orthonormal system is `γ[ι]`. -/
lemma isIsonormalProcess_hasLaw_pi_of_orthonormal {H Ω ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    [Fintype ι] {e : ι → H} (he : Orthonormal ℝ e) :
    HasLaw (fun ω (i : ι) ↦ W (e i) ω) γ[ι] P := by
  classical
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmeas : Measurable (fun ω (i : ι) ↦ W (e i) ω) :=
    Measurable.of_eval fun i ↦ hW.measurable (e i)
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [← Measure.map_id (μ := γ[ι])]
  refine map_eq_of_linear_gaussianReal hmeas measurable_id fun L ↦ ?_
  let c : ι → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eval (z : ι → ℝ) : L z = ∑ i : ι, c i * z i := by
    have hdecomp : z = ∑ i : ι, z i • Pi.single i 1 := by ext i; simp [Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hLW : (fun ω ↦ L (fun i ↦ W (e i) ω)) = W (∑ i : ι, c i • e i) := by
    ext ω; rw [hL_eval, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hnorm : ‖∑ i : ι, c i • e i‖₊ ^ 2 = ∑ i : ι, ‖c i‖₊ ^ 2 := by
    apply NNReal.coe_injective; push_cast
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [inner_smul_left, inner_smul_right, he.2 hji, mul_zero, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he.1 i]
    simp [Real.norm_eq_abs, sq_abs]; ring
  refine ⟨∑ i : ι, ‖c i‖₊ ^ 2, ?_,
    (hasLaw_linear_pi_gaussianReal c).congr (Filter.Eventually.of_forall hL_eval)⟩
  rw [hLW, ← hnorm]; exact hW.hasLaw (∑ i : ι, c i • e i)

end Papers.arxiv_2606_26065
